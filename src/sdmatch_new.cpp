// -*- mode:c++; indent-tabs-mode:nil; c-basic-offset:3; fill-column:88 -*-

// SD -- square dance caller's helper.
//
//    Copyright (C) 2026  William B. Ackerman.
//
//    This file is part of "Sd".
//
//    ===================================================================
//
//    If you received this file with express permission from the licensor
//    to modify and redistribute it under the terms of the Creative
//    Commons CC BY-NC-SA 3.0 license, then that license applies.  See
//    http://creativecommons.org/licenses/by-nc-sa/3.0/
//
//    ===================================================================
//
//    Otherwise, the GNU General Public License applies.
//
//    Sd is free software; you can redistribute it and/or modify it
//    under the terms of the GNU General Public License as published by
//    the Free Software Foundation; either version 3 of the License, or
//    (at your option) any later version.
//
//    Sd is distributed in the hope that it will be useful, but WITHOUT
//    ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
//    or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public
//    License for more details.
//
//    You should have received a copy of the GNU General Public License,
//    in the file COPYING.txt, along with Sd.  See
//    http://www.gnu.org/licenses/
//
//    ===================================================================

/* Clean-sheet, self-contained Prefix Trie + 2D Memoized Span Chart command
   matcher (`class NewParser`).

   Each `NewParser` owns its flat trie pools (`PoolStorage`), persistent
   `MatcherTrieBank`, per-query `ChartWorkspace`, and returned
   `modifier_block` arenas, with zero static/global mutable state in this file
   and zero direct references to `Sd` globals.  The temporary single-trie
   `BuildScratch` buffer lives only during `initialize()` and is freed as soon
   as initialization returns, and `~NewParser()` releases all memory.

   File organization:
     1. Utilities, types, and flat trie storage
     2. Pattern expansion and vocabulary trie compilers
     3. Span chart, AST, channels, and completion aggregation
     4. Trie walker and cursor hooks
     5. Compositional call grammar (brackets, two-call, concepts, sequences)
     6. Public `NewParser` interface and tree helpers
*/

#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <algorithm>
#include <deque>
#include <string>
#include <unordered_set>
#include <vector>

#include "sd.h"
#include "sdmatch_new.h"

namespace {

// =========================================================================
// 1. Utilities, types, and flat trie storage
// =========================================================================

call_conc_option_state empty_call_opts()
{
   call_conc_option_state opts;
   opts.initialize();
   return opts;
}

int count_modifier_nodes(const modifier_block *node)
{
   if (!node) return 0;
   return 1 + count_modifier_nodes(node->packed_next_conc_or_subcall) +
          count_modifier_nodes(node->packed_secondary_subcall);
}

struct PendingCloneLinks {
   int next_idx;
   int sec_idx;
};

int clone_modifier_node_idx(
   const modifier_block *node,
   std::vector<modifier_block> &storage,
   std::vector<PendingCloneLinks> &links)
{
   if (!node) return -1;
   int idx = storage.size();
   storage.push_back(*node);
   storage[idx].gc_ptr = nullptr;
   storage[idx].packed_next_conc_or_subcall = nullptr;
   storage[idx].packed_secondary_subcall = nullptr;
   links.push_back(PendingCloneLinks{-1, -1});
   int next_idx =
      clone_modifier_node_idx(node->packed_next_conc_or_subcall, storage, links);
   int sec_idx =
      clone_modifier_node_idx(node->packed_secondary_subcall, storage, links);
   links[idx].next_idx = next_idx;
   links[idx].sec_idx = sec_idx;
   return idx;
}

char ascii_lower(char c)
{
   return (c >= 'A' && c <= 'Z') ? (c + ('a' - 'A')) : c;
}

using FatalFn = void (*)(const char *);

[[noreturn]] void parser_fatal(FatalFn fn, const char *msg)
{
   if (fn) fn(msg);
   exit(2);
}

uint32_t sat_add(uint32_t a, uint32_t b)
{
   if (a > UINT32_MAX - b) return UINT32_MAX;
   return a + b;
}

std::string common_prefix(const std::string &a, const std::string &b)
{
   int n = std::min(a.size(), b.size());
   int i = 0;
   while (i < n && a[i] == b[i]) i++;
   return a.substr(0, i);
}

void merge_yield_pair(
   uint8_t &best_y,
   uint8_t &best_cnt,
   uint8_t cand_y,
   uint8_t cand_cnt)
{
   if (cand_cnt == 0) return;
   if (cand_y < best_y) {
      best_y = cand_y;
      best_cnt = (cand_cnt > 2) ? 2 : cand_cnt;
   }
   else if (cand_y == best_y) {
      int sum = best_cnt + cand_cnt;
      best_cnt = (sum > 2) ? 2 : sum;
   }
}

enum WildcardKind : uint8_t {
   WC_NONE = 0,
   WC_SELECTOR_6,
   WC_SELECTOR_k,
   WC_SELECTOR_K,
   WC_SELECTOR_V,
   WC_DIRECTION,
   WC_TAGGER_0,
   WC_TAGGER_1,
   WC_TAGGER_2,
   WC_TAGGER_3,
   WC_CIRCCER,
   WC_CARDINAL,
   WC_ORDINAL,
   WC_FRACTION,
   WC_ODD_FRACTION,
   WC_SUBCALL_0,
   WC_SUBCALL_T,
   WC_SUBCALL_m,
   WC_NUM_SEP,
   WC_COUNT
};

struct PatTok {
   WildcardKind wc;
   char ch;

   static PatTok make_char(char c) { return PatTok{WC_NONE, c}; }
   static PatTok make_wild(WildcardKind w) { return PatTok{w, '\0'}; }
   bool is_wildcard() const { return wc != WC_NONE; }
};

struct RankKey {
   uint8_t section;
   uint8_t variant;
   uint16_t order;

   RankKey(uint8_t sec = 0, uint16_t ord = 0, uint8_t var = 0) :
      section(sec), variant(var), order(ord)
   {}

   static constexpr uint8_t SPLICE_SECTION = 254;
   static RankKey max_sentinel() { return RankKey(255, UINT16_MAX, 255); }
   static RankKey splice_marker(uint16_t sidx)
   {
      return RankKey(SPLICE_SECTION, sidx, 0);
   }
   bool is_splice_marker() const { return section == SPLICE_SECTION; }
   RankKey base() const { return RankKey(section, order, 0); }
   RankKey variant_only() const { return RankKey(0, 0, variant); }
   RankKey with_section(uint8_t sec) const { return RankKey(sec, order, variant); }

   bool operator==(const RankKey &o) const
   {
      return section == o.section && order == o.order && variant == o.variant;
   }
   bool operator!=(const RankKey &o) const { return !(*this == o); }
   bool operator<(const RankKey &o) const
   {
      if (section != o.section) return section < o.section;
      if (order != o.order) return order < o.order;
      return variant < o.variant;
   }
   bool operator>(const RankKey &o) const { return o < *this; }
};
static_assert(sizeof(RankKey) == 4, "RankKey must be 4 bytes");

using RankVec = std::vector<RankKey>;

enum WrapperCode : uint8_t {
   WRAP_NONE = 0,
   WRAP_CROSS = 1,
   WRAP_MAGIC = 2,
   WRAP_GRAND = 3,
   WRAP_INTLK = 4,
   WRAP_LEFT = 5,
   WRAP_COUNT = 6
};

struct CompiledItem {
   call_with_name *call_ptr;
   const concept_descriptor *concept_ptr;
   RankKey rank_key;
   int32_t index;
   uint32_t menu_mask;
   uims_reply_kind kind;
   direction_kind where;
   selector_kind who;
   uint16_t tagger;
   uint16_t circcer;
   int16_t prebound_num;
   int8_t star_turn_option;
   uint8_t init_yield;
   bool indent;
   bool is_alias;
   bool parse_direct;
   uint8_t num_wrappers;
   WrapperCode wrappers[4];

   CompiledItem() :
      call_ptr(nullptr),
      concept_ptr(nullptr),
      rank_key(),
      index(0),
      menu_mask(0xFFFFFFFFU),
      kind(ui_special_concept),
      where(direction_uninitialized),
      who(selector_uninitialized),
      tagger(0),
      circcer(0),
      prebound_num(-1),
      star_turn_option(0),
      init_yield(0),
      indent(false),
      is_alias(false),
      parse_direct(true),
      num_wrappers(0),
      wrappers{WRAP_NONE, WRAP_NONE, WRAP_NONE, WRAP_NONE}
   {}

   void push_wrapper(WrapperCode wc, FatalFn fn)
   {
      if (num_wrappers >= 4) {
         parser_fatal(fn, "New parser wrapper count overflow");
      }
      wrappers[num_wrappers++] = wc;
   }
};

constexpr uint16_t NO_ITEM_IDX = UINT16_MAX;
constexpr uint16_t NO_ALIAS_SUM_IDX = UINT16_MAX;
constexpr uint32_t NO_AST = UINT32_MAX;

struct TrieEdge {
   uint32_t child;
   WildcardKind wc;
   char ch;
};

struct NodeSummary;
struct TrieNode;

struct PoolStorage {
   std::vector<TrieNode> node_pool;
   std::vector<CompiledItem> item_pool;
   std::vector<TrieEdge> edge_pool;
   std::vector<uint16_t> exact_pool;
   std::vector<NodeSummary> alias_sum_pool;
   FatalFn fatal_fn;

   PoolStorage() : fatal_fn(nullptr) {}
};

struct NodeSummary {
   uint16_t exact_count;
   uint16_t proper_count;
   uint16_t best_exact_idx;
   uint16_t best_partial_idx;
   uint16_t best_overall_idx;
   uint8_t exact_min_yield;
   uint8_t exact_min_yield_count;
   uint8_t proper_min_yield;
   uint8_t proper_min_yield_count;
   bool space_ok;
   bool ends_at_leaf;

   void clear()
   {
      exact_count = 0;
      proper_count = 0;
      best_exact_idx = NO_ITEM_IDX;
      best_partial_idx = NO_ITEM_IDX;
      best_overall_idx = NO_ITEM_IDX;
      exact_min_yield = 255;
      exact_min_yield_count = 0;
      proper_min_yield = 255;
      proper_min_yield_count = 0;
      space_ok = false;
      ends_at_leaf = false;
   }

   uint32_t total_count() const
   {
      return exact_count + proper_count;
   }

   uint8_t min_yield() const
   {
      return (exact_min_yield <= proper_min_yield)
             ? exact_min_yield
             : proper_min_yield;
   }

   uint8_t min_yield_count() const
   {
      uint8_t y = exact_min_yield;
      uint8_t cnt = exact_min_yield_count;
      merge_yield_pair(y, cnt, proper_min_yield, proper_min_yield_count);
      return cnt;
   }

   bool operator==(const NodeSummary &o) const
   {
      return exact_count == o.exact_count &&
             proper_count == o.proper_count &&
             best_exact_idx == o.best_exact_idx &&
             best_partial_idx == o.best_partial_idx &&
             best_overall_idx == o.best_overall_idx &&
             exact_min_yield == o.exact_min_yield &&
             exact_min_yield_count == o.exact_min_yield_count &&
             proper_min_yield == o.proper_min_yield &&
             proper_min_yield_count == o.proper_min_yield_count &&
             space_ok == o.space_ok &&
             ends_at_leaf == o.ends_at_leaf;
   }

   bool operator!=(const NodeSummary &o) const { return !(*this == o); }
};

struct TrieNode {
   uint32_t edge_offset;
   uint32_t exact_offset;
   uint32_t canon_mask;
   uint32_t all_mask;
   uint16_t num_exact_items;
   uint16_t alias_sum_idx;
   uint8_t num_char_edges;
   uint8_t num_wild_edges;
   NodeSummary canon;

   uint32_t total_edges() const
   {
      return num_char_edges + num_wild_edges;
   }
   const TrieEdge &edge(const PoolStorage &p, uint32_t i) const
   {
      return p.edge_pool[edge_offset + i];
   }
   char char_edge_ch(const PoolStorage &p, uint32_t i) const
   {
      return p.edge_pool[edge_offset + i].ch;
   }
   uint32_t char_edge_child(const PoolStorage &p, uint32_t i) const
   {
      return p.edge_pool[edge_offset + i].child;
   }
   WildcardKind wild_edge_wc(const PoolStorage &p, uint32_t i) const
   {
      return p.edge_pool[edge_offset + num_char_edges + i].wc;
   }
   uint32_t wild_edge_child(const PoolStorage &p, uint32_t i) const
   {
      return p.edge_pool[edge_offset + num_char_edges + i].child;
   }
   uint16_t exact_item_idx(const PoolStorage &p, uint32_t i) const
   {
      return p.exact_pool[exact_offset + i];
   }
   const NodeSummary &all_sum(const PoolStorage &p) const
   {
      return (alias_sum_idx == NO_ALIAS_SUM_IDX)
             ? canon
             : p.alias_sum_pool[alias_sum_idx];
   }
};

struct PrefixTrie {
   const PoolStorage *pools;
   uint32_t root_node;
   uint32_t items_base;

   PrefixTrie() : pools(nullptr), root_node(0), items_base(0) {}

   void clear()
   {
      pools = nullptr;
      root_node = 0;
      items_base = 0;
   }

   const PoolStorage &pool() const { return *pools; }
   const TrieNode &node(uint32_t idx) const
   {
      return pools->node_pool[root_node + idx];
   }
   bool empty() const
   {
      return !pools || node(0).all_sum(*pools).total_count() == 0;
   }
   const CompiledItem &item(uint32_t idx) const
   {
      return pools->item_pool[items_base + idx];
   }
};

enum TwoCallConnKind : uint8_t {
   TCC_LITERALS = 0,
   TCC_WHILE_THE_OPP,
   TCC_GROUP_USE,
   TCC_GROUP_DELAY,
   TCC_GROUP_INTERRUPT
};

struct ConnLiteralAlt {
   const char *text;
   bool is_silent;
};

struct TwoCallSpec {
   const concept_descriptor *concept_ptr;
   RankKey conc_rank_key;
   uint8_t base_yield;
   TwoCallConnKind conn_kind;
   bool concentric;
   bool has_fixed_sel1;
   selector_kind fixed_sel1;
   bool is_committed_prefix;
   std::vector<ConnLiteralAlt> lit_alts;

   void clear()
   {
      concept_ptr = nullptr;
      conc_rank_key = RankKey();
      base_yield = 1;
      conn_kind = TCC_LITERALS;
      concentric = false;
      has_fixed_sel1 = false;
      fixed_sel1 = selector_uninitialized;
      is_committed_prefix = true;
      lit_alts.clear();
   }

   void add_lit_alt(const char *t, bool sil)
   {
      lit_alts.push_back(ConnLiteralAlt{t, sil});
   }
};

struct TwoCallBank {
   std::vector<TwoCallSpec> specs;
   PrefixTrie prefix_trie;
   PrefixTrie use_conn_trie;
   PrefixTrie delay_conn_trie;
   PrefixTrie interrupt_conn_trie;
   PrefixTrie postfix_ri_conn_trie;

   void clear()
   {
      specs.clear();
      prefix_trie.clear();
      use_conn_trie.clear();
      delay_conn_trie.clear();
      interrupt_conn_trie.clear();
      postfix_ri_conn_trie.clear();
   }

   int push_spec(const TwoCallSpec &sp)
   {
      int idx = specs.size();
      specs.push_back(sp);
      return idx;
   }
};

struct MatcherTrieBank {
   PrefixTrie startup_trie;
   PrefixTrie resolve_trie;
   PrefixTrie command_trie;
   PrefixTrie selector_menu_trie;
   PrefixTrie inline_selector_tries[4];
   PrefixTrie direction_tries[3];
   PrefixTrie cardinal_trie;
   PrefixTrie cardinal_1digit_trie;
   PrefixTrie ordinal_trie;
   PrefixTrie fraction_trie;
   PrefixTrie odd_fraction_trie;
   PrefixTrie tagger_tries[NUM_TAGGER_CLASSES];
   PrefixTrie inline_circcer_trie;
   PrefixTrie popup_circcer_trie;
   PrefixTrie level_concept_trie;
   PrefixTrie all_concept_trie;
   PrefixTrie level_pd_concept_trie;
   PrefixTrie all_pd_concept_trie;
   PrefixTrie call_trie;
   PrefixTrie postfix_repeat_trie;
   TwoCallBank level_two_call;
   TwoCallBank all_two_call;

   const concept_descriptor *conc_sequential;
   const concept_descriptor *conc_sequential_cont;
   const concept_descriptor *wrapper_descs[WRAP_COUNT];
   const selector_item *selector_list;

   int call_menu_counts[call_list_extent];
   int direction_counts[3];
   int tagger_counts[NUM_TAGGER_CLASSES];
   int circcer_count;
   int all_concept_count;
   int level_concept_count;
   int num_startups;
   int num_resolves;
   int num_commands;
   int num_selector_menu;
   int startup_heads_idx;
   int startup_sides_idx;

   void reset()
   {
      startup_trie.clear();
      resolve_trie.clear();
      command_trie.clear();
      selector_menu_trie.clear();
      for (int i = 0; i < 4; i++) inline_selector_tries[i].clear();
      for (int i = 0; i < 3; i++) {
         direction_tries[i].clear();
         direction_counts[i] = 0;
      }
      cardinal_trie.clear();
      cardinal_1digit_trie.clear();
      ordinal_trie.clear();
      fraction_trie.clear();
      odd_fraction_trie.clear();
      for (int i = 0; i < NUM_TAGGER_CLASSES; i++) {
         tagger_tries[i].clear();
         tagger_counts[i] = 0;
      }
      inline_circcer_trie.clear();
      popup_circcer_trie.clear();
      level_concept_trie.clear();
      all_concept_trie.clear();
      level_pd_concept_trie.clear();
      all_pd_concept_trie.clear();
      call_trie.clear();
      postfix_repeat_trie.clear();
      for (int i = 0; i < call_list_extent; i++) {
         call_menu_counts[i] = 0;
      }
      level_two_call.clear();
      all_two_call.clear();
      conc_sequential = nullptr;
      conc_sequential_cont = nullptr;
      for (int i = 0; i < WRAP_COUNT; i++) wrapper_descs[i] = nullptr;
      selector_list = nullptr;
      circcer_count = 0;
      all_concept_count = 0;
      level_concept_count = 0;
      num_startups = 0;
      num_resolves = 0;
      num_commands = 0;
      num_selector_menu = 0;
      startup_heads_idx = -1;
      startup_sides_idx = -1;
   }
};

struct WildcardInfo {
   WildcardKind kind;
   const char *placeholder;
   const char *escapes;
};

static const WildcardInfo kWildcardInfo[WC_COUNT] = {
   {WC_NONE,         "",            ""},
   {WC_SELECTOR_6,   "<ANYONE>",    "6"},
   {WC_SELECTOR_k,   "<ANYONE>",    "k"},
   {WC_SELECTOR_K,   "<ANYONE>",    "K"},
   {WC_SELECTOR_V,   "<ANYONE>",    "V"},
   {WC_DIRECTION,    "<DIRECTION>", "h"},
   {WC_TAGGER_0,     "<ATC>",       "v"},
   {WC_TAGGER_1,     "<ATC>",       "w"},
   {WC_TAGGER_2,     "<ATC>",       "x"},
   {WC_TAGGER_3,     "<ATC>",       "y"},
   {WC_CIRCCER,      "<ANYCIRC>",   "N"},
   {WC_CARDINAL,     "<N>",         "9"},
   {WC_ORDINAL,      "<Nth>",       "u"},
   {WC_FRACTION,     "<N/4>",       "abB"},
   {WC_ODD_FRACTION, "<N/4>",       "D"},
   {WC_SUBCALL_0,    "<ANYTHING>",  "0"},
   {WC_SUBCALL_T,    "<ANYTHING>",  "T"},
   {WC_SUBCALL_m,    "<ANYTHING>",  "m"},
   {WC_NUM_SEP,      "-",           ""}
};

const char *wildcard_placeholder(WildcardKind wc)
{
   return (wc < WC_COUNT) ? kWildcardInfo[wc].placeholder : "";
}

std::string edge_label(const TrieEdge &e)
{
   return (e.wc != WC_NONE)
          ? std::string(wildcard_placeholder(e.wc))
          : std::string(1, e.ch);
}

bool is_wildcard_escape(char code, WildcardKind &out_wc)
{
   for (const WildcardInfo &wi : kWildcardInfo) {
      if (wi.kind != WC_NONE && ::strchr(wi.escapes, code)) {
         out_wc = wi.kind;
         return true;
      }
   }
   return false;
}

bool node_has_items(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask = 0)
{
   const TrieNode &u = trie.node(node_idx);
   if (menu_mask == 0) {
      const NodeSummary &ns = include_alias ? u.all_sum(trie.pool()) : u.canon;
      return ns.total_count() > 0;
   }
   return (((include_alias ? u.all_mask : u.canon_mask) & menu_mask) != 0);
}

bool node_has_exact(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask = 0)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   if (menu_mask == 0) {
      const NodeSummary &ns = include_alias ? u.all_sum(p) : u.canon;
      return ns.exact_count > 0;
   }
   uint32_t nex = u.num_exact_items;
   for (uint32_t i = 0; i < nex; i++) {
      const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
      if (!include_alias && it.is_alias) continue;
      if ((it.menu_mask & menu_mask) != 0) return true;
   }
   return false;
}

bool has_space_across_punct(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask,
   int depth)
{
   if (depth > 8) return false;
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   uint32_t nw = u.num_wild_edges;
   for (uint32_t i = 0; i < nw; i++) {
      if (u.wild_edge_wc(p, i) == WC_NUM_SEP &&
          node_has_items(trie, u.wild_edge_child(p, i), include_alias, menu_mask)) {
         return true;
      }
   }
   uint32_t nc = u.num_char_edges;
   for (uint32_t i = 0; i < nc; i++) {
      uint32_t ch = u.char_edge_child(p, i);
      if (!node_has_items(trie, ch, include_alias, menu_mask)) continue;
      char c = u.char_edge_ch(p, i);
      if (c == ' ' || c == '-') return true;
      if ((c == ',' || c == '\'') &&
          has_space_across_punct(trie, ch, include_alias, menu_mask, depth + 1)) {
         return true;
      }
   }
   return false;
}

NodeSummary summarize_node_impl(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask,
   bool need_space_ok);

// Summary of the items reachable from node_idx.  menu_mask == 0 returns the
// precomputed summary; otherwise only items whose menu_mask intersects it count.
// With need_space_ok == false, space_ok is unspecified (not computed).
NodeSummary get_node_summary(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask = 0,
   bool need_space_ok = true)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   const NodeSummary &base = include_alias ? u.all_sum(p) : u.canon;
   if (menu_mask == 0) return base;
   if (((include_alias ? u.all_mask : u.canon_mask) & menu_mask) == 0) {
      NodeSummary empty;
      empty.clear();
      return empty;
   }
   if (base.total_count() <= 1) return base;
   return summarize_node_impl(trie, node_idx, include_alias, menu_mask, need_space_ok);
}

// Computes a node's summary from its own exact items and its children's
// summaries (precomputed ones at build time, filtered ones for a menu_mask).
NodeSummary summarize_node_impl(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask,
   bool need_space_ok)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   NodeSummary out;
   out.clear();
   uint32_t exact_cnt = 0;
   uint32_t proper_cnt = 0;

   // Lower yield wins; ties go to the higher (prefer_max) or lower rank_key.
   auto better = [&](uint16_t cand, uint16_t best, bool prefer_max) {
      if (best == NO_ITEM_IDX) return true;
      const CompiledItem &c = trie.item(cand);
      const CompiledItem &b = trie.item(best);
      if (c.init_yield != b.init_yield) return c.init_yield < b.init_yield;
      return prefer_max ? (c.rank_key > b.rank_key) : (c.rank_key < b.rank_key);
   };

   uint32_t nex = u.num_exact_items;
   for (uint32_t i = 0; i < nex; i++) {
      uint16_t item_idx = u.exact_item_idx(p, i);
      const CompiledItem &it = trie.item(item_idx);
      if (!include_alias && it.is_alias) continue;
      if (menu_mask != 0 && (it.menu_mask & menu_mask) == 0) continue;
      if (exact_cnt < 0xFFFFU) exact_cnt++;
      merge_yield_pair(
         out.exact_min_yield, out.exact_min_yield_count, it.init_yield, 1);
      if (better(item_idx, out.best_exact_idx, true)) out.best_exact_idx = item_idx;
      if (better(item_idx, out.best_overall_idx, false))
         out.best_overall_idx = item_idx;
   }

   uint32_t proper_children = 0;
   bool last_child_ends_at_leaf = false;
   auto fold_child = [&](uint32_t ch_idx) {
      NodeSummary cs =
         get_node_summary(trie, ch_idx, include_alias, menu_mask, false);
      uint32_t c_tot = cs.total_count();
      if (c_tot == 0) return;
      proper_children++;
      last_child_ends_at_leaf = cs.ends_at_leaf;
      proper_cnt += c_tot;
      if (proper_cnt > 0xFFFFU) proper_cnt = 0xFFFFU;
      merge_yield_pair(
         out.proper_min_yield, out.proper_min_yield_count,
         cs.min_yield(), cs.min_yield_count());
      uint16_t c_ov = cs.best_overall_idx;
      if (c_ov == NO_ITEM_IDX) return;
      if (better(c_ov, out.best_partial_idx, false)) out.best_partial_idx = c_ov;
      if (better(c_ov, out.best_overall_idx, false)) out.best_overall_idx = c_ov;
   };

   uint32_t ne = u.total_edges();
   for (uint32_t i = 0; i < ne; i++) fold_child(u.edge(p, i).child);

   out.exact_count = exact_cnt;
   out.proper_count = proper_cnt;
   out.space_ok =
      need_space_ok &&
      has_space_across_punct(trie, node_idx, include_alias, menu_mask, 0);
   out.ends_at_leaf = (exact_cnt > 0 && proper_cnt == 0) ||
                      (exact_cnt == 0 && proper_cnt > 0 &&
                       proper_children == 1 && last_child_ends_at_leaf);
   return out;
}

std::string compute_total_lcp(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask = 0);

std::string compute_proper_lcp(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask = 0)
{
   const PoolStorage &p = trie.pool();
   std::string out;
   uint32_t cur = node_idx;
   for (;;) {
      const TrieNode &u = trie.node(cur);
      uint32_t ne = u.total_edges();
      uint32_t live_cnt = 0;
      uint32_t single_child = 0;
      std::string single_lbl;
      char first_byte = '\0';

      for (uint32_t i = 0; i < ne; i++) {
         const TrieEdge &e = u.edge(p, i);
         if (!node_has_items(trie, e.child, include_alias, menu_mask)) continue;
         const char *ph = (e.wc != WC_NONE) ? wildcard_placeholder(e.wc) : nullptr;
         char fb = ph ? ph[0] : e.ch;
         if (live_cnt == 0) {
            first_byte = fb;
            single_child = e.child;
            single_lbl = ph ? std::string(ph) : std::string(1, fb);
         }
         else if (fb != first_byte) {
            return out;
         }
         live_cnt++;
      }

      if (live_cnt == 0) break;
      if (live_cnt == 1) {
         out += single_lbl;
         if (node_has_exact(trie, single_child, include_alias, menu_mask))
            break;
         cur = single_child;
         continue;
      }

      bool first = true;
      std::string shared;
      for (uint32_t i = 0; i < ne; i++) {
         const TrieEdge &e = u.edge(p, i);
         if (!node_has_items(trie, e.child, include_alias, menu_mask)) continue;
         std::string cand =
            edge_label(e) +
            compute_total_lcp(trie, e.child, include_alias, menu_mask);
         shared = first ? cand : common_prefix(shared, cand);
         first = false;
         if (shared.empty()) break;
      }
      out += shared;
      break;
   }
   return out;
}

std::string compute_total_lcp(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   uint32_t menu_mask)
{
   if (node_has_exact(trie, node_idx, include_alias, menu_mask))
      return std::string();
   return compute_proper_lcp(trie, node_idx, include_alias, menu_mask);
}

// =========================================================================
// 2. Pattern expansion and vocabulary trie compilers
// =========================================================================

constexpr int MAX_PAT_TOKS = 512;

struct BuildNode {
   std::vector<TrieEdge> char_edges;
   std::vector<TrieEdge> wild_edges;
   std::vector<uint16_t> exact_items;
};

struct BuildScratch {
   std::vector<BuildNode> nodes;
   std::vector<CompiledItem> items;
   FatalFn fatal_fn;

   BuildScratch() : fatal_fn(nullptr) {}
};

void bld_begin(BuildScratch &sc)
{
   sc.nodes.clear();
   sc.items.clear();
   sc.nodes.push_back(BuildNode());
}

uint32_t bld_find_or_add_edge(
   BuildScratch &sc,
   uint32_t u,
   WildcardKind wc,
   char ch)
{
   bool is_wild = (wc != WC_NONE);
   std::vector<TrieEdge> &vec =
      is_wild ? sc.nodes[u].wild_edges : sc.nodes[u].char_edges;
   for (const TrieEdge &e : vec) {
      if (e.wc == wc && e.ch == ch) return e.child;
   }
   if (vec.size() >= 255U) {
      parser_fatal(
         sc.fatal_fn, is_wild ? "New parser wild degree overflow"
                              : "New parser char degree overflow");
   }
   uint32_t child = sc.nodes.size();
   sc.nodes.push_back(BuildNode());
   std::vector<TrieEdge> &dst =
      is_wild ? sc.nodes[u].wild_edges : sc.nodes[u].char_edges;
   dst.push_back(TrieEdge{child, wc, ch});
   return child;
}

void bld_add_entry(
   BuildScratch &sc,
   const CompiledItem &item,
   const PatTok *toks,
   uint32_t ntoks)
{
   if (sc.items.size() >= NO_ITEM_IDX) {
      parser_fatal(sc.fatal_fn, "New parser item pool overflow");
   }
   uint16_t item_idx = sc.items.size();
   sc.items.push_back(item);
   uint32_t cur = 0;
   for (uint32_t i = 0; i < ntoks; i++) {
      const PatTok &tok = toks[i];
      if (tok.is_wildcard()) {
         cur = bld_find_or_add_edge(sc, cur, tok.wc, '\0');
      }
      else {
         cur = bld_find_or_add_edge(sc, cur, WC_NONE, ascii_lower(tok.ch));
      }
   }
   if (sc.nodes[cur].exact_items.size() >= 0xFFFFU) {
      parser_fatal(sc.fatal_fn, "New parser exact item count overflow");
   }
   sc.nodes[cur].exact_items.push_back(item_idx);
}

void push_pat_char(
   PatTok *out,
   int &out_len,
   char c,
   FatalFn fn)
{
   // Collapse duplicate spaces left by skipped blocks or @e@f.
   if (c == ' ' && out_len > 0 &&
       !out[out_len - 1].is_wildcard() && out[out_len - 1].ch == ' ') {
      return;
   }
   if (out_len >= MAX_PAT_TOKS) {
      parser_fatal(fn, "New parser pattern token overflow");
   }
   out[out_len++] = PatTok::make_char(c);
}

void push_literal_text(
   PatTok *out,
   int &out_len,
   const char *txt,
   FatalFn fn)
{
   for (const char *p = txt; *p; p++) push_pat_char(out, out_len, *p, fn);
}

void finalize_num_sep_tokens(PatTok *toks, int ntoks)
{
   for (int i = 1; i + 1 < ntoks; i++) {
      if (!toks[i].is_wildcard() && toks[i].ch == '-' &&
          toks[i - 1].wc == WC_CARDINAL &&
          toks[i + 1].wc == WC_CARDINAL) {
         toks[i] = PatTok::make_wild(WC_NUM_SEP);
      }
   }
}

bool preceded_by_space_a(const PatTok *toks, int ntoks)
{
   if (ntoks < 2) return false;
   const PatTok &t1 = toks[ntoks - 2];
   const PatTok &t2 = toks[ntoks - 1];
   return !t1.is_wildcard() && t1.ch == ' ' &&
          !t2.is_wildcard() && ascii_lower(t2.ch) == 'a';
}

struct CompileContext {
   BuildScratch *sc;
   uint8_t section;
   uint32_t item_idx;
   uint32_t variant_idx;
   bool strip_op_block;
   bool expand_escapes;
};

void expand_pattern_dfs(
   CompileContext &ctx,
   const char *pat,
   PatTok *toks,
   int &toks_len,
   CompiledItem &cur_item)
{
   auto branch = [&](const CompiledItem &it, const char *txt) {
      int mark = toks_len;
      CompiledItem next_item = it;
      if (txt && *txt) push_literal_text(toks, toks_len, txt, ctx.sc->fatal_fn);
      expand_pattern_dfs(ctx, pat, toks, toks_len, next_item);
      toks_len = mark;
   };

   while (*pat) {
      if (!ctx.expand_escapes || *pat != '@') {
         push_pat_char(toks, toks_len, *pat++, ctx.sc->fatal_fn);
         continue;
      }

      char code = pat[1];
      if (!code) break;
      pat += 2;

      WildcardKind wc = WC_NONE;
      if (is_wildcard_escape(code, wc)) {
         if (toks_len >= MAX_PAT_TOKS) {
            parser_fatal(ctx.sc->fatal_fn, "New parser pattern token overflow");
         }
         toks[toks_len++] = PatTok::make_wild(wc);
         continue;
      }

      if (code == '7' || code == 'n' || (code == 'O' && ctx.strip_op_block)) {
         while (*pat && *pat != '@') pat++;
         if (*pat == '@') {
            pat++;
            if (*pat) pat++;
         }
         continue;
      }

      if (code == 'S') {
         static const char *const star_strs[4] = {
            ", don't turn the star",
            ", turn the star 1/4",
            ", turn the star 1/2",
            ", turn the star 3/4"
         };
         static const int8_t star_vals[4] = {-1, 1, 2, 3};
         for (int k = 0; k < 4; k++) {
            CompiledItem mod = cur_item;
            mod.star_turn_option = star_vals[k];
            mod.indent = true;
            branch(mod, star_strs[k]);
         }
         branch(cur_item, "");
         return;
      }

      if (code == 'C' || code == 'M' || code == 'G' || code == 'I') {
         const char *mod_txt = "";
         WrapperCode wr = WRAP_NONE;
         if (code == 'C') { mod_txt = " cross"; wr = WRAP_CROSS; }
         else if (code == 'M') { mod_txt = " magic"; wr = WRAP_MAGIC; }
         else if (code == 'G') { mod_txt = " grand"; wr = WRAP_GRAND; }
         else {
            mod_txt = preceded_by_space_a(toks, toks_len)
                      ? "n interlocked" : " interlocked";
            wr = WRAP_INTLK;
         }
         CompiledItem mod = cur_item;
         mod.push_wrapper(wr, ctx.sc->fatal_fn);
         mod.indent = true;
         branch(mod, mod_txt);
         branch(cur_item, "");
         return;
      }

      if (code == 'j' || code == 'J' || code == 'Q' || code == 'E' || code == 'e') {
         char inner_buf[256];
         int inner_len = 0;
         while (*pat && *pat != '@') {
            if (inner_len >= 255) {
               parser_fatal(ctx.sc->fatal_fn, "New parser escape inner text overflow");
            }
            inner_buf[inner_len++] = *pat++;
         }
         inner_buf[inner_len] = '\0';
         if (*pat == '@') {
            pat++;
            if (*pat) pat++;
         }
         WrapperCode wr = WRAP_LEFT;
         if (code == 'j') wr = WRAP_CROSS;
         else if (code == 'J') wr = WRAP_MAGIC;
         else if (code == 'Q') wr = WRAP_GRAND;
         else if (code == 'E') wr = WRAP_INTLK;

         CompiledItem mod = cur_item;
         mod.push_wrapper(wr, ctx.sc->fatal_fn);
         mod.indent = true;
         branch(mod, (code == 'e') ? "left" : inner_buf);
         branch(cur_item, (code == 'e') ? inner_buf : "");
         return;
      }

      // Remaining single-char markers (@1..@5, @O, @P, @p..@t, @f) are no-ops.
   }

   PatTok final_toks[MAX_PAT_TOKS];
   if (toks_len > 0) {
      ::memcpy(final_toks, toks, toks_len * sizeof(PatTok));
   }
   finalize_num_sep_tokens(final_toks, toks_len);
   uint32_t vidx = ctx.variant_idx++;
   if (vidx >= 255U || ctx.item_idx >= UINT16_MAX) {
      parser_fatal(ctx.sc->fatal_fn, "New parser rank key overflow");
   }
   CompiledItem leaf_item = cur_item;
   leaf_item.rank_key = RankKey(ctx.section, ctx.item_idx, vidx);
   bld_add_entry(*ctx.sc, leaf_item, final_toks, toks_len);
}

void compile_pattern_into_trie(
   BuildScratch &sc,
   const CompiledItem &item,
   const char *pat,
   uint8_t section,
   uint32_t item_idx,
   bool expand_escapes,
   bool strip_op_block)
{
   if (!pat) return;
   CompileContext ctx;
   ctx.sc = &sc;
   ctx.section = section;
   ctx.item_idx = item_idx;
   ctx.variant_idx = 0;
   ctx.strip_op_block = strip_op_block;
   ctx.expand_escapes = expand_escapes;

   PatTok toks[MAX_PAT_TOKS];
   int toks_len = 0;
   CompiledItem cur = item;
   expand_pattern_dfs(ctx, pat, toks, toks_len, cur);
}

bool compute_node_dfs_bld(
   PoolStorage &pools,
   PrefixTrie &t,
   uint32_t u_rel)
{
   bool has_al = false;
   uint32_t c_mask = 0;
   uint32_t a_mask = 0;
   const TrieNode &u = t.node(u_rel);
   uint32_t nex = u.num_exact_items;
   for (uint32_t i = 0; i < nex; i++) {
      const CompiledItem &it = t.item(u.exact_item_idx(pools, i));
      a_mask |= it.menu_mask;
      if (it.is_alias) has_al = true;
      else c_mask |= it.menu_mask;
   }

   uint32_t ne = u.total_edges();
   for (uint32_t i = 0; i < ne; i++) {
      uint32_t ch = u.edge(pools, i).child;
      if (compute_node_dfs_bld(pools, t, ch)) has_al = true;
      c_mask |= t.node(ch).canon_mask;
      a_mask |= t.node(ch).all_mask;
   }

   TrieNode &u_mut = pools.node_pool[t.root_node + u_rel];
   u_mut.canon_mask = c_mask;
   u_mut.all_mask = a_mask;
   u_mut.canon = summarize_node_impl(t, u_rel, false, 0, true);
   if (has_al) {
      NodeSummary asym = summarize_node_impl(t, u_rel, true, 0, true);
      if (asym != u_mut.canon) {
         uint32_t ai = pools.alias_sum_pool.size();
         if (ai >= NO_ALIAS_SUM_IDX) {
            parser_fatal(pools.fatal_fn, "New parser alias summary pool overflow");
         }
         pools.alias_sum_pool.push_back(asym);
         u_mut.alias_sum_idx = ai;
      }
   }
   return has_al;
}

void bld_finish_into(BuildScratch &sc, PoolStorage &pools, PrefixTrie &t)
{
   t.clear();
   uint32_t n_nodes = sc.nodes.size();
   uint32_t n_items = sc.items.size();
   uint32_t prev_nodes = pools.node_pool.size();
   if (prev_nodes > UINT32_MAX - n_nodes) {
      parser_fatal(pools.fatal_fn, "New parser node pool overflow");
   }
   if (n_items >= NO_ITEM_IDX) {
      parser_fatal(pools.fatal_fn, "New parser item pool overflow");
   }

   t.pools = &pools;
   t.root_node = prev_nodes;
   pools.node_pool.resize(prev_nodes + n_nodes);

   t.items_base = pools.item_pool.size();
   if (t.items_base > UINT32_MAX - n_items) {
      parser_fatal(pools.fatal_fn, "New parser item pool overflow");
   }
   if (n_items > 0) {
      pools.item_pool.insert(
         pools.item_pool.end(), sc.items.begin(), sc.items.end());
   }

   for (uint32_t u_rel = 0; u_rel < n_nodes; u_rel++) {
      const BuildNode &bn = sc.nodes[u_rel];
      TrieNode &dst = pools.node_pool[t.root_node + u_rel];
      uint32_t tot_e = bn.char_edges.size() + bn.wild_edges.size();
      if (tot_e == 0U) {
         dst.edge_offset = 0U;
      }
      else {
         uint32_t start_e = pools.edge_pool.size();
         if (start_e > UINT32_MAX - tot_e) {
            parser_fatal(pools.fatal_fn, "New parser edge pool overflow");
         }
         pools.edge_pool.insert(
            pools.edge_pool.end(), bn.char_edges.begin(), bn.char_edges.end());
         pools.edge_pool.insert(
            pools.edge_pool.end(), bn.wild_edges.begin(), bn.wild_edges.end());
         dst.edge_offset = start_e;
      }

      dst.canon_mask = 0U;
      dst.all_mask = 0U;
      dst.num_char_edges = bn.char_edges.size();
      dst.num_wild_edges = bn.wild_edges.size();
      dst.alias_sum_idx = NO_ALIAS_SUM_IDX;

      uint32_t nex = bn.exact_items.size();
      if (nex == 0U) {
         dst.exact_offset = 0U;
      }
      else {
         uint32_t start_ex = pools.exact_pool.size();
         if (start_ex > UINT32_MAX - nex) {
            parser_fatal(pools.fatal_fn, "New parser exact item pool overflow");
         }
         pools.exact_pool.insert(
            pools.exact_pool.end(), bn.exact_items.begin(), bn.exact_items.end());
         dst.exact_offset = start_ex;
      }
      dst.num_exact_items = nex;
      dst.canon.clear();
   }

   compute_node_dfs_bld(pools, t, 0);
}

bool cieq_ascii(const char *a, const char *b)
{
   if (!a || !b) return false;
   while (*a && *b) {
      if (ascii_lower(*a) != ascii_lower(*b)) return false;
      a++;
      b++;
   }
   return *a == '\0' && *b == '\0';
}

bool is_call_allowed(const NewParserVocab &vocab, const call_with_name *c)
{
   if (!c) return false;
   return c->the_defn.level <= vocab.target_level &&
          (!vocab.no_c3x || c->the_defn.level != l_c3x);
}

uint32_t find_tagger_id_by_name(
   const NewParserVocab &vocab,
   const char *name)
{
   if (!vocab.tagger_calls || !vocab.number_of_taggers) return 0;
   for (uint32_t iu = 0; iu < vocab.number_of_taggers[0]; iu++) {
      call_with_name *c = vocab.tagger_calls[0][iu];
      if (!is_call_allowed(vocab, c)) continue;
      if (cieq_ascii(c->name, name)) return iu + 1;
   }
   return 0;
}

void add_concept_aliases(
   BuildScratch &sc,
   const NewParserVocab &vocab,
   const std::vector<int> &clist,
   bool only_parse_direct = false)
{
   struct ConcAliasSpec {
      const char *canonical;
      const char *alias_pat;
   };

   static const ConcAliasSpec specs[] = {
      {"CROSS OVER", "crossover"},
      {"OUT ROLL", "outroll"},
      {"ZOOM ROLL", "zoomroll"}
   };

   uint32_t alias_seq = clist.size();

   for (const ConcAliasSpec &sp : specs) {
      for (int cidx : clist) {
         const concept_descriptor *c = &vocab.concept_descriptors[cidx];
         bool is_pd = (c->concparseflags & CONCPARSE_PARSE_DIRECT) != 0;
         if (only_parse_direct && !is_pd) continue;
         if (!cieq_ascii(c->name, sp.canonical)) continue;

         CompiledItem item;
         item.kind = ui_concept_select;
         item.concept_ptr = c;
         item.init_yield = (c->concparseflags & CONCPARSE_YIELD_IF_AMB) ? 1 : 0;
         item.is_alias = true;
         item.parse_direct = is_pd;
         compile_pattern_into_trie(
            sc, item, sp.alias_pat, 1, alias_seq++, true, false);
         break;
      }
   }
}

void build_direction_tries(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   static const int limits[3] = {
      direction_zigzag - 1,
      direction_the_music - 1,
      direction_ENUM_EXTENT - 1
   };
   struct DirAliasSpec {
      direction_kind dir;
      const char *alias_name;
   };
   static const DirAliasSpec dalias[] = {
      {direction_zigzag, "zigzag"},
      {direction_zagzig, "zagzig"},
      {direction_zigzig, "zigzig"},
      {direction_zagzag, "zagzag"}
   };

   for (int ti = 0; ti < 3; ti++) {
      bld_begin(sc);
      int limit = limits[ti];
      if (limit >= direction_ENUM_EXTENT) limit = direction_ENUM_EXTENT - 1;

      int dir_cnt = 0;
      for (int i = 1; i <= limit; i++) {
         if (!vocab.direction_names || !vocab.direction_names[i].name) continue;
         dir_cnt++;
         CompiledItem item;
         item.kind = ui_special_concept;
         item.index = i - 1;
         item.where = static_cast<direction_kind>(i);
         compile_pattern_into_trie(
            sc, item, vocab.direction_names[i].name,
            0, i - 1, false, false);
      }
      bank.direction_counts[ti] = dir_cnt;

      uint32_t alias_seq = limit + 1;
      for (const DirAliasSpec &da : dalias) {
         int idx = da.dir;
         if (idx <= limit && vocab.direction_names &&
             vocab.direction_names[idx].name) {
            CompiledItem item;
            item.kind = ui_special_concept;
            item.index = idx - 1;
            item.where = da.dir;
            item.is_alias = true;
            compile_pattern_into_trie(
               sc, item, da.alias_name,
               0, alias_seq++, false, false);
         }
      }
      bld_finish_into(sc, pools, bank.direction_tries[ti]);
   }
}

void build_selector_tries(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   bank.selector_list = vocab.selector_list;
   if (!vocab.selector_list) return;
   for (int s = 0; s < 4; s++) {
      bld_begin(sc);
      int end_idx = (s == 2) ? selector_INVISIBLE_START : selector_SOME_START;
      for (int i = 1; i < end_idx; i++) {
         if (s == 3 &&
             (i == selector_centers ||
              i == selector_ends ||
              i == selector_outsides)) {
            continue;
         }
         Cstring pat = (s == 1)
                       ? vocab.selector_list[i].sing_name
                       : vocab.selector_list[i].name;
         CompiledItem item;
         item.kind = ui_special_concept;
         item.index = i;
         item.who = static_cast<selector_kind>(i);
         compile_pattern_into_trie(
            sc, item, pat, 0, i, true, false);
      }
      bld_finish_into(sc, pools, bank.inline_selector_tries[s]);
   }
}

void build_number_and_fraction_tries(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   auto build_num = [&](PrefixTrie &dst, const Cstring *arr, bool one_digit) {
      bld_begin(sc);
      for (int i = 0; i < NUM_CARDINALS; i++) {
         if (!arr || !arr[i]) continue;
         if (one_digit &&
             (arr[i][0] < '0' || arr[i][0] > '9' || arr[i][1] != '\0')) {
            continue;
         }
         CompiledItem item;
         item.kind = ui_special_concept;
         item.index = i;
         compile_pattern_into_trie(sc, item, arr[i], 0, i, false, false);
      }
      bld_finish_into(sc, pools, dst);
   };
   build_num(bank.cardinal_trie, vocab.cardinals, false);
   build_num(bank.cardinal_1digit_trie, vocab.cardinals, true);
   build_num(bank.ordinal_trie, vocab.ordinals, false);

   struct FracSpec {
      const char *text;
      int32_t val;
   };
   static const FracSpec all_fracs[] = {
      {"0/4", 0}, {"1/4", 1}, {"2/4", 2}, {"3/4", 3}, {"4/4", 4}, {"5/4", 5},
      {"quarter", 1}, {"half", 2}, {"1/2", 2}, {"three quarter", 3}, {"full", 4}
   };
   static const FracSpec odd_fracs[] = {
      {"1/4", 1}, {"3/4", 3}, {"5/4", 5}, {"quarter", 1}, {"three quarter", 3}
   };
   auto build_frac = [&](PrefixTrie &dst, const FracSpec *arr, int n) {
      bld_begin(sc);
      for (int i = 0; i < n; i++) {
         CompiledItem item;
         item.kind = ui_special_concept;
         item.index = arr[i].val;
         compile_pattern_into_trie(sc, item, arr[i].text, 0, i, false, false);
      }
      bld_finish_into(sc, pools, dst);
   };
   build_frac(bank.fraction_trie, all_fracs, sizeof(all_fracs) / sizeof(all_fracs[0]));
   build_frac(
      bank.odd_fraction_trie, odd_fracs, sizeof(odd_fracs) / sizeof(odd_fracs[0]));
}

void build_flat_menu_tries(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   struct MenuSpec {
      PrefixTrie *trie;
      const Cstring *arr;
      int len;
      uims_reply_kind kind;
   };
   int sel_len = selector_INVISIBLE_START - 1;
   MenuSpec menus[] = {
      {&bank.startup_trie, vocab.startup_commands,
       vocab.num_startup_commands, ui_start_select},
      {&bank.resolve_trie, vocab.resolve_command_strings,
       vocab.number_of_resolve_commands, ui_resolve_select},
      {&bank.command_trie, vocab.command_commands,
       vocab.num_command_commands, ui_command_select},
      {&bank.selector_menu_trie, vocab.selector_menu_list,
       vocab.selector_menu_list ? sel_len : 0, ui_special_concept}
   };

   bank.num_startups = vocab.num_startup_commands;
   bank.num_resolves = vocab.number_of_resolve_commands;
   bank.num_commands = vocab.num_command_commands;
   bank.num_selector_menu = vocab.selector_menu_list ? sel_len : 0;
   bank.startup_heads_idx = -1;
   bank.startup_sides_idx = -1;

   for (const MenuSpec &ms : menus) {
      bld_begin(sc);
      uint8_t sec = (ms.kind == ui_command_select) ? 2 : 0;
      for (int i = 0; i < ms.len; i++) {
         if (!ms.arr || !ms.arr[i]) continue;
         CompiledItem item;
         item.kind = ms.kind;
         item.index = i;
         compile_pattern_into_trie(sc, item, ms.arr[i], sec, i, false, false);
         if (ms.kind == ui_start_select && vocab.startup_command_values) {
            if (vocab.startup_command_values[i] == start_select_heads_start) {
               bank.startup_heads_idx = i;
            }
            else if (vocab.startup_command_values[i] == start_select_sides_start) {
               bank.startup_sides_idx = i;
            }
         }
      }
      bld_finish_into(sc, pools, *ms.trie);
   }
}

void build_tagger_and_circcer_tries(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   for (int tc = 0; tc < NUM_TAGGER_CLASSES; tc++) {
      bld_begin(sc);
      uint32_t cnt = 0;
      uint32_t total_tc =
         (vocab.number_of_taggers && vocab.tagger_calls)
         ? vocab.number_of_taggers[tc] : 0U;
      for (uint32_t iu = 0; iu < total_tc; iu++) {
         call_with_name *c = vocab.tagger_calls[tc][iu];
         if (!is_call_allowed(vocab, c)) continue;
         CompiledItem item;
         item.kind = ui_special_concept;
         uint32_t tag_val = (tc << 5) + iu + 1;
         if (tag_val > UINT16_MAX) {
            parser_fatal(pools.fatal_fn, "New parser tagger index overflow");
         }
         item.tagger = tag_val;
         compile_pattern_into_trie(
            sc, item, c->name, 0, cnt++, true, false);
      }
      bank.tagger_counts[tc] = cnt;
      bld_finish_into(sc, pools, bank.tagger_tries[tc]);
   }

   uint32_t circ_cnt = 0;
   for (int pass = 0; pass < 2; pass++) {
      bld_begin(sc);
      bool is_inline = (pass == 0);
      uint32_t total_circ = vocab.circcer_calls ? vocab.number_of_circcers : 0U;
      uint32_t ridx = 0;
      for (uint32_t iu = 0; iu < total_circ; iu++) {
         call_with_name *c = vocab.circcer_calls[iu].the_circcer;
         if (!is_call_allowed(vocab, c)) continue;
         const char *name = c->name;
         CompiledItem item;
         item.kind = ui_special_concept;
         if (iu + 1 > UINT16_MAX) {
            parser_fatal(pools.fatal_fn, "New parser circcer index overflow");
         }
         item.circcer = iu + 1;
         compile_pattern_into_trie(
            sc, item, name, 0, ridx++, true, is_inline);

         if (cieq_ascii(name, "cross over@O circulate@P")) {
            CompiledItem alias_it = item;
            alias_it.is_alias = true;
            compile_pattern_into_trie(
               sc, alias_it,
               is_inline ? "crossover" : "crossover@O circulate@P",
               0, total_circ + 1, !is_inline, false);
         }
         else if (cieq_ascii(name, "zoom roll@O circulate@P")) {
            CompiledItem alias_it = item;
            alias_it.is_alias = true;
            compile_pattern_into_trie(
               sc, alias_it,
               is_inline ? "zoomroll" : "zoomroll@O circulate@P",
               0, total_circ + 2, !is_inline, false);
         }
      }
      if (pass == 0) circ_cnt = ridx;
      bld_finish_into(
         sc, pools, is_inline ? bank.inline_circcer_trie : bank.popup_circcer_trie);
   }
   bank.circcer_count = circ_cnt;
}

void build_concept_trie_from_list(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   PrefixTrie &t,
   const std::vector<int> &clist,
   bool only_parse_direct = false)
{
   bld_begin(sc);
   for (int i = 0, n = clist.size(); i < n; i++) {
      const concept_descriptor *c = &vocab.concept_descriptors[clist[i]];
      bool is_pd = (c->concparseflags & CONCPARSE_PARSE_DIRECT) != 0;
      if (only_parse_direct && !is_pd) continue;
      CompiledItem item;
      item.kind = ui_concept_select;
      item.concept_ptr = c;
      item.init_yield = (c->concparseflags & CONCPARSE_YIELD_IF_AMB) ? 1 : 0;
      item.parse_direct = is_pd;
      compile_pattern_into_trie(sc, item, c->name, 1, i, true, false);
   }
   add_concept_aliases(sc, vocab, clist, only_parse_direct);
   bld_finish_into(sc, pools, t);
}

void build_postfix_repeat_trie(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank,
   const std::vector<int> &clist)
{
   bld_begin(sc);
   uint32_t seq = 0;
   for (int cidx : clist) {
      const concept_descriptor *c = &vocab.concept_descriptors[cidx];
      bool is_repeat =
         (c->kind == concept_n_times_const && (c->arg2 == 2 || c->arg2 == 3)) ||
         (c->kind == concept_n_times && c->arg1 == 1);
      if (!is_repeat) continue;
      CompiledItem item;
      item.kind = ui_concept_select;
      item.concept_ptr = c;
      item.init_yield = 1;
      compile_pattern_into_trie(sc, item, c->name, 1, seq++, true, false);
   }
   bld_finish_into(sc, pools, bank.postfix_repeat_trie);
}

void add_two_call_prefix(
   BuildScratch &sc,
   TwoCallBank &bank,
   int32_t spec_idx,
   const char *pat,
   uint32_t rank_idx,
   bool is_silent)
{
   CompiledItem item;
   item.kind = ui_concept_select;
   item.index = spec_idx;
   item.concept_ptr = bank.specs[spec_idx].concept_ptr;
   item.init_yield = bank.specs[spec_idx].base_yield;
   item.is_alias = is_silent;
   compile_pattern_into_trie(sc, item, pat, 1, rank_idx, true, false);
}

struct DeferredGroupPat {
   uint8_t bank_kind;
   const concept_descriptor *c;
   uint32_t rank_idx;
   std::string pat;
   bool is_silent;
};

void build_two_call_bank(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   TwoCallBank &bank,
   const std::vector<int> &clist)
{
   bank.clear();
   int use_group_spec = -1;
   int delay_group_spec = -1;
   int interrupt_group_spec = -1;
   std::vector<DeferredGroupPat> grp_pats;

   auto queue_grp_pat = [&](uint8_t bk, const concept_descriptor *c,
                            uint32_t ridx, const std::string &pat,
                            bool sil) {
      grp_pats.push_back(DeferredGroupPat{bk, c, ridx, pat, sil});
   };

   bld_begin(sc);

   auto ensure_group_spec = [&](TwoCallConnKind kind, const char *prefix,
                                bool silent, const concept_descriptor *c,
                                uint32_t ridx, int &slot) {
      if (slot < 0) {
         TwoCallSpec sp;
         sp.clear();
         sp.concept_ptr = c;
         sp.conc_rank_key = RankKey(1, ridx);
         sp.base_yield = 1;
         sp.conn_kind = kind;
         sp.is_committed_prefix = true;
         slot = bank.push_spec(sp);
         add_two_call_prefix(sc, bank, slot, prefix, ridx, silent);
      }
   };

   auto make_lower_prefix = [](const char *name, char *buf, int cap) {
      int k = 0;
      for (const char *p = name; *p && k + 2 < cap; p++) {
         buf[k++] = ascii_lower(*p);
      }
      buf[k++] = ' ';
      buf[k] = '\0';
   };

   auto add_lit_two_call = [&](TwoCallSpec &sp, const char *prefix, uint32_t ridx,
                               bool silent_pfx, const char *c0,
                               const char *c1 = nullptr,
                               const char *c2 = nullptr,
                               const char *c3 = nullptr,
                               const char *c4 = nullptr) {
      const char *alts[5] = {c0, c1, c2, c3, c4};
      for (int a = 0; a < 5 && alts[a]; a++) {
         sp.add_lit_alt(alts[a], (a > 0) || silent_pfx);
      }
      int idx = bank.push_spec(sp);
      add_two_call_prefix(sc, bank, idx, prefix, ridx, silent_pfx);
   };

   auto add_use_for_part = [&](TwoCallSpec &sp, const concept_descriptor *c,
                               uint32_t ridx, const std::string &part) {
      ensure_group_spec(TCC_GROUP_USE, "use ", false, c, ridx, use_group_spec);
      std::string base = " for " + part;
      static const char *const sfx[5] = {": ", " : ", " of ", ", ", " "};
      for (int k = 0; k < 5; k++) {
         queue_grp_pat(0, c, ridx, base + sfx[k], k > 0);
      }
      std::string pfx = "use for " + part + " ";
      add_lit_two_call(
         sp, pfx.c_str(), ridx, true, ": ", " : ", ", ", " of ", " in ");
   };

   for (int i = 0, n = clist.size(); i < n; i++) {
      const concept_descriptor *c = &vocab.concept_descriptors[clist[i]];
      if (!(vocab.concept_kinds[c->kind].concept_prop & CONCPROP__SECOND_CALL)) {
         continue;
      }
      if (c->kind == concept_sequential) continue;

      uint32_t ridx = i;
      TwoCallSpec sp;
      sp.clear();
      sp.concept_ptr = c;
      sp.conc_rank_key = RankKey(1, ridx);
      sp.base_yield = 1;

      if (c->kind == concept_trace || c->kind == concept_checkpoint) {
         char pfx[128];
         make_lower_prefix(c->name, pfx, sizeof(pfx));
         add_lit_two_call(sp, pfx, ridx, false, " by ");
      }
      else if (c->kind == concept_centers_and_ends) {
         const char *pfx = "centers ";
         selector_kind fsel = selector_centers;
         if (c->arg1 == selector_center6) {
            pfx = "center 6 ";
            fsel = selector_center6;
         }
         else if (c->arg1 == selector_center2) {
            pfx = "center 2 ";
            fsel = selector_center2;
         }
         sp.conn_kind = TCC_WHILE_THE_OPP;
         sp.concentric = (c->arg2 != 0);
         sp.has_fixed_sel1 = true;
         sp.fixed_sel1 = fsel;
         sp.is_committed_prefix = false;
         int idx = bank.push_spec(sp);
         add_two_call_prefix(sc, bank, idx, pfx, ridx, false);
      }
      else if (c->kind == concept_some_vs_others) {
         if (c->arg1 == selective_key_own) {
            add_lit_two_call(sp, "own the @6, ", ridx, false, " by ");
         }
         else {
            sp.conn_kind = TCC_WHILE_THE_OPP;
            sp.is_committed_prefix = false;
            if (c->arg1 == selective_key_plain) sp.base_yield = 2;
            int idx = bank.push_spec(sp);
            if (c->arg1 == selective_key_plain) {
               add_two_call_prefix(sc, bank, idx, "@6 ", ridx, false);
            }
            else if (c->arg1 == selective_key_disc_dist) {
               add_two_call_prefix(
                  sc, bank, idx, "@6 disconnected ", ridx, false);
            }
            else if (c->arg1 == selective_key_dyp) {
               add_two_call_prefix(
                  sc, bank, idx, "@6 do your part ", ridx, false);
               TwoCallSpec dyp_sp = sp;
               dyp_sp.is_committed_prefix = true;
               int dyp_idx = bank.push_spec(dyp_sp);
               add_two_call_prefix(
                  sc, bank, dyp_idx, "do your part, @6 ", ridx, true);
            }
         }
      }
      else if (c->kind == concept_on_your_own) {
         add_lit_two_call(sp, "on your own ", ridx, false, " and ");
      }
      else if (c->kind == concept_interlace) {
         add_lit_two_call(sp, "interlace ", ridx, false, " with ");
      }
      else if (c->kind == concept_sandwich) {
         add_lit_two_call(sp, "sandwich ", ridx, false, " around ");
      }
      else if (c->kind == concept_special_sequential_4num) {
         add_lit_two_call(sp, "@9/@9 and @9/@9 ", ridx, false, " and ", " by ");
      }
      else if (c->kind == concept_special_sequential_num) {
         add_use_for_part(sp, c, ridx, "the @u part");
      }
      else if (c->kind == concept_special_sequential) {
         if (c->arg1 == part_key_use) {
            ensure_group_spec(
               TCC_GROUP_USE, "use ", false, c, ridx, use_group_spec);
            queue_grp_pat(0, c, ridx, " in ", false);
         }
         else if (c->arg1 == part_key_use_last_part) {
            add_use_for_part(sp, c, ridx, "the last part");
         }
         else if (c->arg1 == part_key_follow_by || c->arg1 == part_key_precede_by) {
            char pfx[128];
            make_lower_prefix(c->name, pfx, sizeof(pfx));
            add_lit_two_call(
               sp, pfx, ridx, false, ", ", ": ", " : ",
               cieq_ascii(c->name, "ADD") ? " to " : " by ");
         }
         else if (c->arg1 == part_key_start_with) {
            add_lit_two_call(
               sp, "start with ", ridx, false, " : ", ": ", ", ", " in ");
         }
         else if (c->arg1 == part_key_half_and_half) {
            add_lit_two_call(sp, "half and half ", ridx, false, " and ", " by ");
         }
      }
      else if (c->kind == concept_replace_nth_part ||
               c->kind == concept_replace_last_part ||
               c->kind == concept_interrupt_at_fraction) {
         struct ReplaceInterruptSpec {
            concept_kind kind;
            bool check_arg1;
            uint32_t arg1;
            bool is_interrupt;
            const char *what;
            bool has_ing_alias;
         };
         static const ReplaceInterruptSpec ri_specs[] = {
            {concept_replace_nth_part, true, 8, false, "the @u part", false},
            {concept_replace_last_part, true, 0, false, "the last part", false},
            {concept_replace_nth_part, true, 9, true, "after the @u part", true},
            {concept_replace_last_part, true, 1, true, "before the last part", false},
            {concept_interrupt_at_fraction, false, 0, true, "after @9/@9", false}
         };

         sp.add_lit_alt(" with ", false);
         sp.add_lit_alt(" with a ", true);
         int idx = bank.push_spec(sp);

         int prev_delay = delay_group_spec;
         ensure_group_spec(
            TCC_GROUP_DELAY, "delay: ", true, c, ridx, delay_group_spec);
         if (prev_delay < 0) {
            add_two_call_prefix(
               sc, bank, delay_group_spec, "delay ", ridx, true);
         }

         for (const ReplaceInterruptSpec &rs : ri_specs) {
            if (c->kind != rs.kind || (rs.check_arg1 && c->arg1 != rs.arg1)) {
               continue;
            }
            std::string verb_what =
               std::string(rs.is_interrupt ? "interrupt " : "replace ") + rs.what;
            add_two_call_prefix(
               sc, bank, idx, (verb_what + " of ").c_str(), ridx, false);
            if (rs.has_ing_alias) {
               std::string ing = std::string("interrupting ") + rs.what + " of ";
               add_two_call_prefix(sc, bank, idx, ing.c_str(), ridx, true);
            }
            add_two_call_prefix(
               sc, bank, idx, (verb_what + " ").c_str(), ridx, true);
            if (rs.is_interrupt) {
               ensure_group_spec(
                  TCC_GROUP_INTERRUPT, "interrupt ", true, c, ridx,
                  interrupt_group_spec);
               std::string iw = std::string(" ") + rs.what + " with ";
               queue_grp_pat(2, c, ridx, iw, false);
               queue_grp_pat(2, c, ridx, iw + "a ", true);
            }
            std::string dw = " but " + verb_what + " with ";
            queue_grp_pat(1, c, ridx, dw, false);
            queue_grp_pat(1, c, ridx, dw + "a ", true);
            queue_grp_pat(3, c, ridx, dw, false);
            queue_grp_pat(3, c, ridx, dw + "a ", true);
            std::string cw = ", " + verb_what + " with ";
            queue_grp_pat(3, c, ridx, cw, false);
            queue_grp_pat(3, c, ridx, cw + "a ", true);
            break;
         }
      }
   }

   bld_finish_into(sc, pools, bank.prefix_trie);

   // Postfix replace/interrupt yield must exceed UNBRACKETED_SUBCALL_PENALTY (3)
   // so built-in calls like "turn the star 3/4, interrupt after 1/2 with ..."
   // win over postfix modifiers even when entered without brackets.
   constexpr uint8_t POSTFIX_RI_YIELD = 4;
   PrefixTrie *conn_tries[4] = {
      &bank.use_conn_trie, &bank.delay_conn_trie,
      &bank.interrupt_conn_trie, &bank.postfix_ri_conn_trie
   };
   for (int bk = 0; bk < 4; bk++) {
      bld_begin(sc);
      for (const DeferredGroupPat &gp : grp_pats) {
         if (gp.bank_kind != bk) continue;
         CompiledItem item;
         item.kind = ui_concept_select;
         item.index = 0;
         item.concept_ptr = gp.c;
         item.init_yield = (bk == 3) ? POSTFIX_RI_YIELD : 1;
         item.is_alias = gp.is_silent;
         compile_pattern_into_trie(
            sc, item, gp.pat.c_str(), 1, gp.rank_idx, true, false);
      }
      bld_finish_into(sc, pools, *conn_tries[bk]);
   }
}

void build_call_trie(
   BuildScratch &sc,
   PoolStorage &pools,
   const NewParserVocab &vocab,
   MatcherTrieBank &bank)
{
   static_assert(call_list_extent <= 32, "call_list_extent must fit in uint32_t");
   // TODO: Move silent spelling aliases out of these hardcoded C++ tables into
   // `sd_calls.txt` / `mkcalls` / `sd_calls.dat` (and concept/direction tables).
   // Today `sd_calls.txt` only has `alias <tag>` (`schema_alias`) for visible
   // call synonyms, which appear in menus and `-write_list`, print their own
   // alias text, affect completion LCP, and cannot prebind wildcard options.
   struct CallAliasSpec {
      const char *canonical;
      const char *alias_pat;
      int prebound_num;
      const char *prebound_tagger_name;
   };

   static const CallAliasSpec specs[] = {
      {"eight chain @9", "eight chain thru", 8, nullptr},
      {"eight chain @9", "8 chain thru", 8, nullptr},
      {"eight chain @9", "8 chain @9", -1, nullptr},
      {"eight chain @9-1/2", "8 chain @9-1/2", -1, nullptr},
      {"eight chain @9, new centers to a wave",
       "8 chain @9, new centers to a wave", -1, nullptr},
      {"ah so", "ahso", -1, nullptr},
      {"cross over@O circulate@P", "crossover@O circulate@P", -1, nullptr},
      {"cross roll", "crossroll", -1, nullptr},
      {"cross roll to a wave", "crossroll to a wave", -1, nullptr},
      {"cross town roll", "crosstown roll", -1, nullptr},
      {"flutter wheel", "flutterwheel", -1, nullptr},
      {"in style", "instyle", -1, nullptr},
      {"@v eroo", "inverteroo", -1, "invert"},
      {"@v eroo but @m", "inverteroo but @m", -1, "invert"},
      {"prefer the @6 out roll circulate",
       "prefer the @6 outroll circulate", -1, nullptr},
      {"quick @2step@3", "quickstep", -1, nullptr},
      {"quick wrap", "quickwrap", -1, nullptr},
      {"short cut", "shortcut", -1, nullptr},
      {"slim down", "slimdown", -1, nullptr},
      {"sock it to me", "sockit to me", -1, nullptr},
      {"sock it to the wave", "sockit to the wave", -1, nullptr},
      {"sock it to the diamond", "sockit to the diamond", -1, nullptr},
      {"straight fire", "straightfire", -1, nullptr},
      {"@v eroo", "trackeroo", -1, "track"},
      {"@v eroo but @m", "trackeroo but @m", -1, "track"},
      {"turn away", "turnaway", -1, nullptr},
      {"zag zag", "zagzag", -1, nullptr},
      {"zag zig", "zagzig", -1, nullptr},
      {"zig zag", "zigzag", -1, nullptr},
      {"zoom roll@O circulate@P", "zoomroll@O circulate@P", -1, nullptr},
      {"zoom roll to a wave", "zoomroll to a wave", -1, nullptr},
      {"zoom roll to a diamond", "zoomroll to a diamond", -1, nullptr}
   };
   std::vector<call_with_name *> any_calls;
   if (vocab.main_call_lists && vocab.number_of_calls &&
       vocab.main_call_lists[call_list_any]) {
      int raw_n_any = vocab.number_of_calls[call_list_any];
      any_calls.reserve(raw_n_any);
      for (int i = 0; i < raw_n_any; i++) {
         call_with_name *c = vocab.main_call_lists[call_list_any][i];
         if (is_call_allowed(vocab, c)) any_calls.push_back(c);
      }
   }
   int n_any = any_calls.size();
   std::vector<uint32_t> call_masks(n_any, 1U << call_list_any);
   bank.call_menu_counts[call_list_any] = n_any;

   for (int cl = 0; cl < call_list_extent; cl++) {
      if (cl == call_list_any) continue;
      uint32_t seq = 0;
      if (cl != call_list_none && cl != call_list_empty &&
          vocab.main_call_lists && vocab.number_of_calls &&
          vocab.main_call_lists[cl]) {
         int num_calls = vocab.number_of_calls[cl];
         int any_cursor = 0;
         for (int i = 0; i < num_calls; i++) {
            call_with_name *c = vocab.main_call_lists[cl][i];
            if (!is_call_allowed(vocab, c)) continue;
            while (any_cursor < n_any && any_calls[any_cursor] != c) {
               any_cursor++;
            }
            if (any_cursor == n_any) {
               for (any_cursor = 0; any_cursor < n_any; any_cursor++) {
                  if (any_calls[any_cursor] == c) break;
               }
            }
            if (any_cursor == n_any) {
               parser_fatal(
                  pools.fatal_fn, "New parser call pointer missing in any list");
            }
            call_masks[any_cursor++] |= (1U << cl);
            seq++;
         }
      }
      bank.call_menu_counts[cl] = seq;
   }

   bld_begin(sc);
   for (int ai = 0; ai < n_any; ai++) {
      call_with_name *c = any_calls[ai];
      CompiledItem item;
      item.kind = ui_call_select;
      item.call_ptr = c;
      item.menu_mask = call_masks[ai];
      item.init_yield =
         (c->the_defn.callflags1 & CFLAG1_YIELD_IF_AMBIGUOUS) ? 1 : 0;
      compile_pattern_into_trie(sc, item, c->name, 0, ai, true, false);
   }

   uint32_t invert_tagger = find_tagger_id_by_name(vocab, "invert");
   uint32_t track_tagger = find_tagger_id_by_name(vocab, "track");
   uint32_t alias_seq = n_any;
   for (const CallAliasSpec &sp : specs) {
      uint32_t tag_val = 0;
      if (sp.prebound_tagger_name) {
         if (cieq_ascii(sp.prebound_tagger_name, "invert")) tag_val = invert_tagger;
         else if (cieq_ascii(sp.prebound_tagger_name, "track")) tag_val = track_tagger;
         if (tag_val == 0) continue;
      }
      uint32_t covered = 0;
      for (int ai = 0; ai < n_any; ai++) {
         call_with_name *c = any_calls[ai];
         if (!cieq_ascii(c->name, sp.canonical)) continue;
         uint32_t extra = call_masks[ai] & ~covered;
         if (extra == 0) continue;
         covered |= extra;
         CompiledItem item;
         item.kind = ui_call_select;
         item.call_ptr = c;
         item.menu_mask = extra;
         item.is_alias = true;
         item.init_yield =
            (c->the_defn.callflags1 & CFLAG1_YIELD_IF_AMBIGUOUS) ? 1 : 0;
         if (sp.prebound_num >= 0) item.prebound_num = sp.prebound_num;
         if (tag_val > UINT16_MAX) {
            parser_fatal(pools.fatal_fn, "New parser tagger index overflow");
         }
         if (tag_val != 0) item.tagger = tag_val;
         compile_pattern_into_trie(
            sc, item, sp.alias_pat, 0, alias_seq++, true, false);
      }
   }
   bld_finish_into(sc, pools, bank.call_trie);
}

bool is_tagger_wildcard(WildcardKind wc)
{
   switch (wc) {
   case WC_TAGGER_0:
   case WC_TAGGER_1:
   case WC_TAGGER_2:
   case WC_TAGGER_3:
      return true;
   default:
      return false;
   }
}

int direction_trie_slot(int max_dir)
{
   if (max_dir < direction_zigzag) return 0;
   if (max_dir < direction_the_music) return 1;
   return 2;
}

const PrefixTrie *get_subtrie_for_wildcard(
   const MatcherTrieBank &bank,
   int max_dir,
   WildcardKind wc,
   bool single_digit_only)
{
   switch (wc) {
   case WC_SELECTOR_6: return &bank.inline_selector_tries[0];
   case WC_SELECTOR_k: return &bank.inline_selector_tries[1];
   case WC_SELECTOR_K: return &bank.inline_selector_tries[2];
   case WC_SELECTOR_V: return &bank.inline_selector_tries[3];
   case WC_TAGGER_0:   return &bank.tagger_tries[0];
   case WC_TAGGER_1:   return &bank.tagger_tries[1];
   case WC_TAGGER_2:   return &bank.tagger_tries[2];
   case WC_TAGGER_3:   return &bank.tagger_tries[3];
   case WC_DIRECTION:  return &bank.direction_tries[direction_trie_slot(max_dir)];
   case WC_CIRCCER: return &bank.inline_circcer_trie;
   case WC_CARDINAL:
      return single_digit_only ? &bank.cardinal_1digit_trie : &bank.cardinal_trie;
   case WC_ORDINAL: return &bank.ordinal_trie;
   case WC_FRACTION: return &bank.fraction_trie;
   case WC_ODD_FRACTION: return &bank.odd_fraction_trie;
   default: return nullptr;
   }
}

void merge_options_for_wildcard(
   WildcardKind wc,
   int who_depth,
   const CompiledItem &sub_item,
   const call_conc_option_state &sub_opts,
   call_conc_option_state &opts)
{
   switch (wc) {
   case WC_SELECTOR_6:
   case WC_SELECTOR_k:
   case WC_SELECTOR_K:
   case WC_SELECTOR_V:
      if (who_depth < 2) {
         opts.who.who[who_depth] = sub_item.who;
         if (sub_opts.who.who_stack_ptr > 1 && who_depth + 1 < 2) {
            opts.who.who[who_depth + 1] = sub_opts.who.who[1];
            opts.who.who_stack_ptr = 2;
         }
         else if (opts.who.who_stack_ptr < who_depth + 1) {
            opts.who.who_stack_ptr = who_depth + 1;
         }
      }
      break;
   case WC_DIRECTION:
      if (opts.where == direction_uninitialized)
         opts.where = sub_item.where;
      break;
   case WC_TAGGER_0:
   case WC_TAGGER_1:
   case WC_TAGGER_2:
   case WC_TAGGER_3:
      if (opts.tagger == 0) {
         opts.tagger = sub_item.tagger;
         for (int i = 0;
              i < sub_opts.who.who_stack_ptr && i < who_list::who_stack_size;
              i++) {
            opts.who.who[i] = sub_opts.who.who[i];
         }
         if (sub_opts.who.who_stack_ptr > opts.who.who_stack_ptr)
            opts.who.who_stack_ptr = sub_opts.who.who_stack_ptr;
      }
      break;
   case WC_CIRCCER:
      if (opts.circcer == 0)
         opts.circcer = sub_item.circcer;
      break;
   case WC_CARDINAL:
   case WC_ORDINAL:
   case WC_FRACTION:
   case WC_ODD_FRACTION:
      if (opts.howmanynumbers < 5) {
         uint32_t shift = opts.howmanynumbers * BITS_PER_NUMBER_FIELD;
         uint32_t val = sub_item.index;
         opts.number_fields =
            (opts.number_fields & ~(NUMBER_FIELD_MASK << shift)) |
            ((val & NUMBER_FIELD_MASK) << shift);
         opts.howmanynumbers++;
      }
      break;
   default:
      break;
   }
}

void merge_prebound_into_opts(
   const CompiledItem &it,
   call_conc_option_state &opts)
{
   direction_kind w = it.where;
   if (w != direction_uninitialized && opts.where == direction_uninitialized) {
      opts.where = w;
   }
   uint32_t tag = it.tagger;
   if (tag != 0 && opts.tagger == 0) opts.tagger = tag;
   uint32_t circ = it.circcer;
   if (circ != 0 && opts.circcer == 0) opts.circcer = circ;
   int star = it.star_turn_option;
   if (star != 0) opts.star_turn_option = star;
   if (it.prebound_num >= 0 && opts.howmanynumbers < 5) {
      uint32_t shift = opts.howmanynumbers * BITS_PER_NUMBER_FIELD;
      uint32_t val = it.prebound_num;
      opts.number_fields =
         (opts.number_fields & ~(NUMBER_FIELD_MASK << shift)) |
         ((val & NUMBER_FIELD_MASK) << shift);
      opts.howmanynumbers++;
   }
}

// =========================================================================
// 3. Span chart, AST, channels, and completion aggregation
// =========================================================================
//
// Matches are tracked in three channels so new syntax and silent spelling
// aliases never interfere with legacy Tab/Space completion:
//   CH_CANON   - Legacy canonical syntax (visible in menus, Tab, Space, '?').
//   CH_UNBRACK - New-syntax parses (unbracketed subcalls, inline two-call
//                concepts, parenthesized/bracketed groups, ';', postfix
//                'twice'/'thrice'/'<N> times').
//                Used when CH_CANON has no match, when Enter beats CH_CANON
//                on yield, or to permit trailing Space after an exact match.
//   CH_SILENT  - Spelling aliases ("ahso", "zigzag", comma separators, etc.).
//                Accepted on Enter or when no canonical match exists, never
//                polluting canonical completion LCPs or '?' listings.
//
// Yield tie-breaking:
//   Every parse carries a small non-negative yield depth (0 = preferred).
//   Items flagged YIELD_IF_AMBIGUOUS start at 1; subcalls/concepts add 1;
//   unbracketed subcalls add UNBRACKETED_SUBCALL_PENALTY.  Lower yield wins.
//   Equal-yield exact ties in new syntax keep up to MAX_EXACT_TIES ASTs so
//   NewParser::match() can lazily disambiguate them via verify_tree().

constexpr uint8_t UNBRACKETED_SUBCALL_PENALTY = 3;
constexpr int MAX_EXACT_TIES = 8;

static const uint16_t NO_SPAN = 0xFFFFU;

struct TextSpan {
   uint16_t begin = NO_SPAN;
   uint16_t end = NO_SPAN;

   bool valid() const { return begin != NO_SPAN && end != NO_SPAN; }

   static TextSpan from(int sb, int se)
   {
      TextSpan sp;
      if (sb >= 0 && se >= 0 && sb < NO_SPAN && se < NO_SPAN) {
         sp.begin = sb;
         sp.end = se;
      }
      return sp;
   }
};

struct AstNode {
   uims_reply_kind kind;
   int32_t index;
   call_with_name *call_ptr;
   const concept_descriptor *concept_ptr;
   call_conc_option_state opts;
   uint32_t next_ast;
   uint32_t sec_ast;
   bool indent;
   bool is_inline_wrapper = false;
   bool is_postfix_concept = false;
   bool is_bare_seq = false;
   int32_t splice_frame_idx = -1;
   TextSpan span;
   RankKey rank_key;
};

enum ChannelKind : uint8_t {
   CH_CANON = 0,
   CH_UNBRACK = 1,
   CH_SILENT = 2,
   CH_COUNT = 3
};

static const ChannelKind kAllChannels[CH_COUNT] = {
   CH_CANON, CH_UNBRACK, CH_SILENT
};

ChannelKind combine_channel_silent_first(ChannelKind a, ChannelKind b)
{
   if (a == CH_SILENT || b == CH_SILENT) return CH_SILENT;
   if (a == CH_UNBRACK || b == CH_UNBRACK) return CH_UNBRACK;
   return CH_CANON;
}

ChannelKind combine_new_syntax_channel(ChannelKind a, ChannelKind b)
{
   return (a == CH_SILENT || b == CH_SILENT) ? CH_SILENT : CH_UNBRACK;
}

// Best (lowest-yield) exact parse(s) seen so far, with tie ASTs.
struct BestExact {
   uint8_t exact_min_yield;
   bool uses_new_syntax;
   bool indent;
   uint8_t num_ties;
   uint32_t primary_ast;
   uint32_t tie_asts[MAX_EXACT_TIES];

   BestExact() { clear(); }
   void clear()
   {
      exact_min_yield = 255;
      uses_new_syntax = false;
      indent = false;
      num_ties = 0;
      primary_ast = NO_AST;
   }
   bool valid() const { return num_ties > 0; }
};

// Completed parses of one span (all ending at the same position).
struct SpanChannelSummary : public BestExact {
   uint32_t exact_count;
   uint8_t min_yield_count;

   SpanChannelSummary() { clear(); }
   void clear()
   {
      BestExact::clear();
      exact_count = 0;
      min_yield_count = 0;
   }
   bool has_best() const { return exact_count > 0; }
};

struct SpanOutcome {
   int end_pos;
   bool is_sequential;
   SpanChannelSummary ch[CH_COUNT];
};

struct ChartExtAgg {
   uint32_t exact_count;
   uint32_t proper_count;
   uint32_t total_count;
   uint8_t min_yield;
   uint8_t min_yield_count;

   BestExact best_exact;

   bool has_best_partial;
   uint8_t best_partial_yield;
   uint8_t best_partial_yield_count;
   bool best_partial_indent;
   uint32_t best_partial_ast;

   std::string lcp;
   std::string proper_lcp;
   bool space_ok;
   bool ends_at_leaf;

   ChartExtAgg() { clear(); }

   void clear()
   {
      exact_count = 0;
      proper_count = 0;
      total_count = 0;
      min_yield = 255;
      min_yield_count = 0;
      best_exact.clear();
      has_best_partial = false;
      best_partial_yield = 255;
      best_partial_yield_count = 0;
      best_partial_indent = false;
      best_partial_ast = NO_AST;
      lcp.clear();
      proper_lcp.clear();
      space_ok = false;
      ends_at_leaf = false;
   }

   // Representative AST for completion: best partial parse, else best exact.
   uint32_t rep_ast() const
   {
      return has_best_partial ? best_partial_ast : best_exact.primary_ast;
   }
   bool rep_indent() const
   {
      return has_best_partial ? best_partial_indent : best_exact.indent;
   }

   void add_lcp_candidate(const std::string &s)
   {
      if (total_count == 0) {
         lcp = s;
      }
      else {
         lcp = common_prefix(lcp, s);
      }
   }

   void add_proper_lcp_candidate(const std::string &s)
   {
      if (proper_count == 0) {
         proper_lcp = s;
      }
      else {
         proper_lcp = common_prefix(proper_lcp, s);
      }
   }
};

struct ShowChartItem {
   RankVec sort_key;
   bool indent;
   bool is_alias;
   bool is_parse_direct;
   bool ends_at_call;
   bool from_call;
   bool is_bare_seq;
   uint32_t ast_idx;
   std::string full_ext;

   ShowChartItem() :
      indent(false),
      is_alias(false),
      is_parse_direct(false),
      ends_at_call(false),
      from_call(false),
      is_bare_seq(false),
      ast_idx(NO_AST)
   {}
};

struct ShowLists {
   std::vector<ShowChartItem> canon;
   std::vector<ShowChartItem> silent;

   void clear()
   {
      canon.clear();
      silent.clear();
   }
   void push(const ShowChartItem &sc, bool as_silent)
   {
      (as_silent ? silent : canon).push_back(sc);
   }
   void append(const ShowLists &src)
   {
      canon.insert(canon.end(), src.canon.begin(), src.canon.end());
      silent.insert(silent.end(), src.silent.begin(), src.silent.end());
   }
   template <typename Fn>
   void for_each(Fn &&fn) const
   {
      for (const ShowChartItem &sc : canon) fn(sc, false);
      for (const ShowChartItem &sc : silent) fn(sc, true);
   }
   template <typename Fn>
   void for_each_mut(Fn &&fn)
   {
      for (ShowChartItem &sc : canon) fn(sc, false);
      for (ShowChartItem &sc : silent) fn(sc, true);
   }
};

struct ShowSpliceFrame {
   std::vector<ShowChartItem> inner;
};

// Chart nonterminals (memoized per start position in input):
//   NT_CALL_SEQ       ::= NT_CALL_MOD (';' NT_CALL_SEQ)?
//   NT_CALL_MOD       ::= NT_CALL_EXPR PostfixReplaceInterrupt*
//   NT_CALL_EXPR      ::= NT_CORE_CALL
//                       | <parse-direct concept> NT_CALL_EXPR
//                         (PostfixSubcall+ PostfixRepeat?)?
//   NT_CORE_CALL      ::= NT_SIMPLE_CALL
//                       | '(' NT_CALL_SEQ ')' PostfixOps
//                       | '[' NT_CALL_SEQ ']' PostfixRepeat?
//                       | <two-call concept>
//   NT_SIMPLE_CALL    ::= <call trie> PostfixOps
//   PostfixOps        ::= PostfixRepeat? (PostfixSubcall+ PostfixRepeat?)?
//   PostfixSubcall    ::= <leading @0/@T call suffix>
//   PostfixRepeat     ::= 'twice' | 'thrice' | <N> 'times'
//   NT_TOP_CONCEPT_SEQ::= <any concept> (NT_TOP_CONCEPT_SEQ)?
//   NT_WORK_ALL_TAIL  ::= <parse-direct concept>+ 'all' NT_CALL_EXPR
enum ChartNT : uint8_t {
   NT_CALL_SEQ = 0,
   NT_CALL_MOD,
   NT_CALL_EXPR,
   NT_CORE_CALL,
   NT_SIMPLE_CALL,
   NT_TOP_CONCEPT_SEQ,
   NT_WORK_ALL_TAIL,
   NT_COUNT
};

struct SpanEntry {
   uint32_t gen_id;
   bool computed;
   bool in_progress;
   std::vector<SpanOutcome> outcomes;
   ChartExtAgg ext[CH_COUNT];
   ShowLists shows;

   SpanEntry() : gen_id(0), computed(false), in_progress(false) {}

   bool has_outcome_at(int pos) const
   {
      for (const SpanOutcome &o : outcomes) {
         if (o.end_pos == pos) return true;
      }
      return false;
   }

   void reset_for_gen(uint32_t g)
   {
      gen_id = g;
      computed = false;
      in_progress = false;
      outcomes.clear();
      for (int k = 0; k < CH_COUNT; k++) ext[k].clear();
      shows.clear();
   }
};

struct ChartWorkspace {
   FatalFn fatal_fn;
   const MatcherTrieBank *bank;
   const char *user;
   int user_len;
   int call_menu;
   bool showing;
   bool can_cache_completed;
   bool for_space;
   bool allow_all_concepts;
   bool two_couple_calling;
   int max_direction_kind;
   uint32_t cur_gen;
   std::vector<AstNode> ast_nodes;
   std::vector<ShowSpliceFrame> show_splices;
   std::vector<SpanEntry> spans[NT_COUNT];

   ChartWorkspace() :
      fatal_fn(nullptr),
      bank(nullptr),
      user(""),
      user_len(0),
      call_menu(0),
      showing(false),
      can_cache_completed(false),
      for_space(false),
      allow_all_concepts(false),
      two_couple_calling(false),
      max_direction_kind(0),
      cur_gen(0)
   {}

   void begin(
      FatalFn fatal,
      const MatcherTrieBank *b,
      const char *u,
      int ulen,
      int menu,
      bool show,
      bool cache_comp,
      bool space_key,
      bool allow_all,
      bool two_couple,
      int max_dir)
   {
      fatal_fn = fatal;
      bank = b;
      user = u ? u : "";
      user_len = ulen;
      call_menu = menu;
      showing = show;
      can_cache_completed = cache_comp;
      for_space = space_key;
      allow_all_concepts = allow_all;
      two_couple_calling = two_couple;
      max_direction_kind = max_dir;
      cur_gen++;
      if (cur_gen == 0) {
         cur_gen = 1;
         for (int nt = 0; nt < NT_COUNT; nt++) spans[nt].clear();
      }
      ast_nodes.clear();
      show_splices.clear();
      for (int nt = 0; nt < NT_COUNT; nt++) {
         int cur_sz = spans[nt].size();
         if (cur_sz <= user_len) {
            spans[nt].resize(user_len + 1);
         }
      }
   }

   SpanEntry &slot(ChartNT nt, int start)
   {
      SpanEntry &se = spans[nt][start];
      if (se.gen_id != cur_gen) se.reset_for_gen(cur_gen);
      return se;
   }

   uint32_t alloc_ast(const AstNode &n)
   {
      uint32_t idx = ast_nodes.size();
      ast_nodes.push_back(n);
      return idx;
   }

   void set_ast_span(uint32_t ast_idx, TextSpan span)
   {
      if (!span.valid()) return;
      uint32_t cur = ast_idx;
      while (cur != NO_AST) {
         ast_nodes[cur].span = span;
         if (!ast_nodes[cur].is_inline_wrapper) break;
         cur = ast_nodes[cur].next_ast;
      }
   }

   uint32_t make_wrap(
      const concept_descriptor *c,
      const call_conc_option_state &opts,
      uint32_t next_idx,
      uint32_t sec_idx,
      bool ind,
      RankKey rk,
      TextSpan span = {},
      bool inline_wrap = false,
      bool postfix_conc = false)
   {
      AstNode n;
      n.kind = ui_concept_select;
      n.index = 0;
      n.call_ptr = nullptr;
      n.concept_ptr = c;
      n.opts = opts;
      n.next_ast = next_idx;
      n.sec_ast = sec_idx;
      n.indent = ind;
      n.is_inline_wrapper = inline_wrap;
      n.is_postfix_concept = postfix_conc;
      n.span = span;
      n.rank_key = rk;
      return alloc_ast(n);
   }

   uint32_t build_item_ast(
      const CompiledItem &it,
      const call_conc_option_state &opts,
      uint32_t next_sub,
      uint32_t sec_sub,
      bool is_popup = false,
      TextSpan span = {})
   {
      AstNode leaf;
      uims_reply_kind k = it.kind;
      leaf.kind = k;
      leaf.index = it.index;
      leaf.call_ptr = it.call_ptr;
      leaf.concept_ptr = it.concept_ptr;
      leaf.opts = opts;
      if (k == ui_call_select || k == ui_concept_select ||
          (k == ui_special_concept &&
           (!is_popup || it.tagger != 0 || it.circcer != 0))) {
         merge_prebound_into_opts(it, leaf.opts);
      }
      else if (is_popup) {
         leaf.opts.initialize();
      }
      leaf.next_ast = next_sub;
      leaf.sec_ast = sec_sub;
      leaf.indent = it.indent;
      leaf.span = span;
      leaf.rank_key = it.rank_key;

      uint32_t cur = alloc_ast(leaf);
      for (int w = it.num_wrappers - 1; w >= 0; w--) {
         WrapperCode wc = it.wrappers[w];
         const concept_descriptor *wd =
            (wc < WRAP_COUNT && bank) ? bank->wrapper_descs[wc] : nullptr;
         cur = make_wrap(
            wd, empty_call_opts(), cur, NO_AST,
            it.indent, it.rank_key, span, true);
      }
      return cur;
   }
};

bool opts_equal(
   const call_conc_option_state &a,
   const call_conc_option_state &b)
{
   if (a.where != b.where ||
       a.tagger != b.tagger ||
       a.circcer != b.circcer ||
       a.number_fields != b.number_fields ||
       a.howmanynumbers != b.howmanynumbers ||
       a.star_turn_option != b.star_turn_option) {
      return false;
   }
   for (int i = 0; i < who_list::who_stack_size; i++) {
      if (a.who.who[i] != b.who.who[i]) return false;
   }
   return true;
}

bool ast_node_same_payload(const AstNode &na, const AstNode &nb)
{
   if (na.kind != nb.kind) return false;
   if (na.kind == ui_call_select) {
      if (na.call_ptr != nb.call_ptr) return false;
   }
   else if (na.kind == ui_concept_select) {
      if (na.concept_ptr != nb.concept_ptr) return false;
   }
   else if (na.index != nb.index) {
      return false;
   }
   return opts_equal(na.opts, nb.opts);
}

bool ast_trees_equal(const ChartWorkspace &ws, uint32_t a, uint32_t b)
{
   if (a == b) return true;
   if (a == NO_AST || b == NO_AST) return false;
   const AstNode &na = ws.ast_nodes[a];
   const AstNode &nb = ws.ast_nodes[b];
   return ast_node_same_payload(na, nb) &&
          ast_trees_equal(ws, na.next_ast, nb.next_ast) &&
          ast_trees_equal(ws, na.sec_ast, nb.sec_ast);
}

int compare_ast_rank_seq(const ChartWorkspace &ws, uint32_t a, uint32_t b)
{
   // Pre-order comparison of rank keys: node, then next chain, then secondary.
   if (a == b) return 0;
   if (a == NO_AST) return -1;
   if (b == NO_AST) return 1;
   const AstNode &na = ws.ast_nodes[a];
   const AstNode &nb = ws.ast_nodes[b];
   if (na.rank_key != nb.rank_key) return (na.rank_key < nb.rank_key) ? -1 : 1;
   int c = compare_ast_rank_seq(ws, na.next_ast, nb.next_ast);
   return c ? c : compare_ast_rank_seq(ws, na.sec_ast, nb.sec_ast);
}

modifier_block *materialize_ast_node(
   const ChartWorkspace &ws,
   uint32_t idx,
   std::deque<modifier_block> &arena)
{
   if (idx == NO_AST) return nullptr;
   const AstNode &src = ws.ast_nodes[idx];
   modifier_block mb;
   mb.kind = src.kind;
   mb.index = src.index;
   mb.call_ptr = src.call_ptr;
   mb.concept_ptr = src.concept_ptr;
   mb.call_conc_options = src.opts;
   mb.packed_next_conc_or_subcall = materialize_ast_node(ws, src.next_ast, arena);
   mb.packed_secondary_subcall = materialize_ast_node(ws, src.sec_ast, arena);
   mb.gc_ptr = nullptr;
   arena.push_back(mb);
   return &arena.back();
}

void materialize_ast_to_result(
   const ChartWorkspace &ws,
   uint32_t root_idx,
   std::deque<modifier_block> &arena,
   match_result &out_result)
{
   arena.clear();
   if (root_idx == NO_AST) {
      out_result.valid = false;
      return;
   }
   out_result.match = *materialize_ast_node(ws, root_idx, arena);
   out_result.indent = ws.ast_nodes[root_idx].indent;
   out_result.valid = true;
}

uint32_t clone_ast_subtree_with_leaf_sec(
   ChartWorkspace &ws,
   uint32_t node_idx,
   uint32_t new_next,
   uint32_t new_sec,
   bool inherit_indent)
{
   if (node_idx == NO_AST) return NO_AST;
   AstNode copy = ws.ast_nodes[node_idx];
   if (copy.next_ast != NO_AST) {
      copy.next_ast = clone_ast_subtree_with_leaf_sec(
         ws, copy.next_ast, new_next, new_sec, false);
   }
   else {
      if (new_next != NO_AST) copy.next_ast = new_next;
      if (new_sec != NO_AST) copy.sec_ast = new_sec;
   }
   if (inherit_indent) copy.indent = true;
   return ws.alloc_ast(copy);
}

uint32_t sat_mul_u32(uint32_t a, uint32_t b)
{
   if (a == 0 || b == 0) return 0;
   uint64_t p = a;
   p *= b;
   return (p > UINT32_MAX) ? UINT32_MAX : p;
}

uint8_t add_yield(int a, int b)
{
   int s = a + b;
   if (s <= 0) return 0;
   return (s > 250) ? 250 : static_cast<uint8_t>(s);
}

uint8_t mul_tie_cnt(uint8_t a, uint8_t b)
{
   int p = a * b;
   return (p > 2) ? 2 : p;
}

void merge_best_exact(
   const ChartWorkspace &ws,
   BestExact &dst,
   const BestExact &src)
{
   if (!src.valid()) return;
   if (!dst.valid() || src.exact_min_yield < dst.exact_min_yield) {
      dst = src;
      return;
   }
   if (src.exact_min_yield != dst.exact_min_yield) return;
   bool src_ranks_higher =
      compare_ast_rank_seq(ws, src.primary_ast, dst.primary_ast) > 0;
   if (!dst.uses_new_syntax && !src.uses_new_syntax) {
      // Old syntax: keep only the highest-ranked parse (legacy behavior).
      if (src_ranks_higher) {
         dst.primary_ast = src.primary_ast;
         dst.indent = src.indent;
         dst.tie_asts[0] = src.primary_ast;
         dst.num_ties = 1;
      }
      return;
   }
   // New syntax: keep distinct tied parses for verify_tree() disambiguation.
   dst.uses_new_syntax = true;
   if (src_ranks_higher) {
      dst.primary_ast = src.primary_ast;
      dst.indent = src.indent;
   }
   for (uint8_t i = 0; i < src.num_ties; i++) {
      uint32_t cand = src.tie_asts[i];
      if (cand == NO_AST) continue;
      bool dup = false;
      for (uint8_t j = 0; j < dst.num_ties && !dup; j++) {
         dup = ast_trees_equal(ws, dst.tie_asts[j], cand);
      }
      if (!dup && dst.num_ties < MAX_EXACT_TIES) dst.tie_asts[dst.num_ties++] = cand;
   }
}

void merge_span_summary(
   const ChartWorkspace &ws,
   SpanChannelSummary &dst,
   const SpanChannelSummary &src)
{
   if (!src.has_best()) return;
   if (!dst.has_best()) {
      dst = src;
      return;
   }
   uint8_t y = dst.exact_min_yield;
   merge_yield_pair(y, dst.min_yield_count, src.exact_min_yield, src.min_yield_count);
   dst.exact_count = sat_add(dst.exact_count, src.exact_count);
   merge_best_exact(ws, dst, src);
}

// Summary for a span whose (single) best parse is ast, at yield y.
SpanChannelSummary single_summary(uint32_t ast, uint8_t y, bool uses_new, bool ind)
{
   SpanChannelSummary s;
   s.exact_min_yield = y;
   s.min_yield_count = 1;
   s.exact_count = 1;
   s.uses_new_syntax = uses_new;
   s.indent = ind;
   s.primary_ast = ast;
   s.tie_asts[0] = ast;
   s.num_ties = 1;
   return s;
}

// Wraps every parse in a with concept c (at yield y), keeping a's counts.
SpanChannelSummary wrap_summary(
   ChartWorkspace &ws,
   const concept_descriptor *c,
   const call_conc_option_state &opts,
   RankKey rank,
   const SpanChannelSummary &a,
   uint8_t y,
   bool ind,
   bool uses_new,
   TextSpan span = {},
   bool postfix_conc = false)
{
   SpanChannelSummary ns = a;
   ns.exact_min_yield = y;
   ns.uses_new_syntax = uses_new;
   ns.indent = ind;
   ns.primary_ast = ws.make_wrap(
      c, opts, a.primary_ast, NO_AST, ind, rank, span, false, postfix_conc);
   for (uint8_t t = 0; t < a.num_ties; t++) {
      ns.tie_asts[t] = ws.make_wrap(
         c, opts, a.tie_asts[t], NO_AST, ind, rank, span, false, postfix_conc);
   }
   return ns;
}

// Two-subcall concept c applied to every pair of parses (l, r).
SpanChannelSummary pair_summary(
   ChartWorkspace &ws,
   const concept_descriptor *c,
   const call_conc_option_state &opts,
   RankKey rank,
   const SpanChannelSummary &l,
   const SpanChannelSummary &r,
   uint8_t y_add,
   TextSpan span = {})
{
   SpanChannelSummary ns;
   ns.exact_min_yield =
      add_yield(y_add, add_yield(l.exact_min_yield, r.exact_min_yield));
   ns.min_yield_count = mul_tie_cnt(l.min_yield_count, r.min_yield_count);
   ns.exact_count = sat_mul_u32(l.exact_count, r.exact_count);
   ns.uses_new_syntax = true;
   ns.indent = l.indent || r.indent;
   ns.primary_ast = ws.make_wrap(
      c, opts, l.primary_ast, r.primary_ast, ns.indent, rank, span);
   for (uint8_t i = 0; i < l.num_ties && ns.num_ties < MAX_EXACT_TIES; i++) {
      for (uint8_t j = 0; j < r.num_ties && ns.num_ties < MAX_EXACT_TIES; j++) {
         ns.tie_asts[ns.num_ties++] = ws.make_wrap(
            c, opts, l.tie_asts[i], r.tie_asts[j], ns.indent, rank, span);
      }
   }
   return ns;
}

SpanOutcome *find_or_add_outcome(
   std::vector<SpanOutcome> &list,
   int end_pos,
   bool is_sequential)
{
   for (SpanOutcome &o : list) {
      if (o.end_pos == end_pos && o.is_sequential == is_sequential) {
         return &o;
      }
   }
   SpanOutcome o;
   o.end_pos = end_pos;
   o.is_sequential = is_sequential;
   for (int k = 0; k < CH_COUNT; k++) o.ch[k].clear();
   list.push_back(o);
   return &list.back();
}

void add_completed_outcome(
   const ChartWorkspace &ws,
   std::vector<SpanOutcome> &list,
   ChannelKind ch,
   int end_pos,
   bool is_sequential,
   const SpanChannelSummary &s)
{
   if (!s.has_best()) return;
   SpanOutcome *o = find_or_add_outcome(list, end_pos, is_sequential);
   merge_span_summary(ws, o->ch[ch], s);
}

void merge_outcomes_into(
   const ChartWorkspace &ws,
   std::vector<SpanOutcome> &dst,
   const std::vector<SpanOutcome> &src,
   bool preserve_sequential = true)
{
   for (const SpanOutcome &o : src) {
      bool seq = preserve_sequential ? o.is_sequential : false;
      for (ChannelKind ch : kAllChannels) {
         if (o.ch[ch].has_best()) {
            add_completed_outcome(ws, dst, ch, o.end_pos, seq, o.ch[ch]);
         }
      }
   }
}

void ext_record_exact(
   const ChartWorkspace &ws,
   ChartExtAgg &agg,
   uint32_t ast_idx,
   uint8_t y,
   bool uses_new,
   bool ind)
{
   if (ast_idx == NO_AST) return;
   agg.add_lcp_candidate(std::string());
   agg.exact_count = sat_add(agg.exact_count, 1);
   agg.total_count = sat_add(agg.total_count, 1);
   merge_yield_pair(agg.min_yield, agg.min_yield_count, y, 1);
   agg.ends_at_leaf = false;
   merge_best_exact(ws, agg.best_exact, single_summary(ast_idx, y, uses_new, ind));
}

void ext_record_exact_summary(
   const ChartWorkspace &ws,
   ChartExtAgg &agg,
   const SpanChannelSummary &s)
{
   if (!s.has_best()) return;
   for (uint8_t i = 0; i < s.num_ties; i++) {
      ext_record_exact(
         ws, agg, s.tie_asts[i], s.exact_min_yield, s.uses_new_syntax, s.indent);
   }
   if (s.exact_count > s.num_ties) {
      uint32_t extra = s.exact_count - s.num_ties;
      agg.exact_count = sat_add(agg.exact_count, extra);
      agg.total_count = sat_add(agg.total_count, extra);
   }
   if (s.min_yield_count > s.num_ties) {
      merge_yield_pair(agg.min_yield, agg.min_yield_count, s.exact_min_yield,
                       s.min_yield_count - s.num_ties);
   }
}

void ext_record_proper(
   const ChartWorkspace &ws,
   ChartExtAgg &agg,
   uint32_t cnt,
   uint8_t y,
   uint8_t y_cnt,
   uint32_t rep_ast,
   bool ind,
   const std::string &ext,
   bool sp_ok,
   bool leaf)
{
   if (cnt == 0) return;
   bool prev_had_proper = (agg.proper_count > 0);
   bool prev_leaf = agg.ends_at_leaf;
   bool same_proper = prev_had_proper && (agg.proper_lcp == ext);
   agg.add_lcp_candidate(ext);
   agg.add_proper_lcp_candidate(ext);
   agg.proper_count = sat_add(agg.proper_count, cnt);
   agg.total_count = sat_add(agg.total_count, cnt);
   merge_yield_pair(agg.min_yield, agg.min_yield_count, y, y_cnt);
   if (sp_ok) agg.space_ok = true;
   agg.ends_at_leaf =
      (agg.exact_count == 0) &&
      (prev_had_proper ? (prev_leaf && leaf && same_proper) : leaf);

   bool had_bp = agg.has_best_partial;
   uint8_t prev_py = agg.best_partial_yield;
   merge_yield_pair(agg.best_partial_yield, agg.best_partial_yield_count, y, y_cnt);
   if (rep_ast != NO_AST &&
       (!had_bp ||
        y < prev_py ||
        (y == prev_py &&
         compare_ast_rank_seq(ws, rep_ast, agg.best_partial_ast) < 0))) {
      agg.has_best_partial = true;
      agg.best_partial_indent = ind;
      agg.best_partial_ast = rep_ast;
   }
}

void ext_merge_from(
   const ChartWorkspace &ws,
   ChartExtAgg &dst,
   const ChartExtAgg &src)
{
   if (src.total_count == 0) return;
   uint8_t orig_min_y = dst.min_yield;
   uint8_t orig_min_yc = dst.min_yield_count;

   if (src.exact_count > 0) {
      dst.add_lcp_candidate(std::string());
      dst.exact_count = sat_add(dst.exact_count, src.exact_count);
      dst.total_count = sat_add(dst.total_count, src.exact_count);
      dst.ends_at_leaf = false;
      merge_best_exact(ws, dst.best_exact, src.best_exact);
   }
   if (src.proper_count > 0) {
      ext_record_proper(
         ws, dst, src.proper_count, src.best_partial_yield,
         src.best_partial_yield_count,
         src.has_best_partial ? src.best_partial_ast : NO_AST,
         src.best_partial_indent, src.proper_lcp, src.space_ok,
         src.ends_at_leaf);
   }
   if (src.space_ok) dst.space_ok = true;

   dst.min_yield = orig_min_y;
   dst.min_yield_count = orig_min_yc;
   merge_yield_pair(
      dst.min_yield, dst.min_yield_count, src.min_yield, src.min_yield_count);
}

// Arbitrate CH_CANON vs. CH_UNBRACK so extended syntax never clobbers canonical
// Tab/Enter completions when both collapse into one outer channel.
ChartExtAgg arbitrate_canon_unbrack(
   const ChartWorkspace &ws,
   const ChartExtAgg &col_canon,
   const ChartExtAgg &col_unbrack,
   bool can_cache_completed,
   int user_bracket_depth = 0)
{
   ChartExtAgg active = col_canon;
   const BestExact &canon_best = col_canon.best_exact;
   const BestExact &unbrack_best = col_unbrack.best_exact;
   if (col_unbrack.total_count > 0) {
      if (col_canon.total_count == 0 ||
          (!can_cache_completed &&
           unbrack_best.valid() &&
           (!canon_best.valid() ||
            unbrack_best.exact_min_yield < canon_best.exact_min_yield ||
            (canon_best.uses_new_syntax &&
             unbrack_best.exact_min_yield == canon_best.exact_min_yield)))) {
         ext_merge_from(ws, active, col_unbrack);
      }
      else if (active.lcp.empty() && col_unbrack.space_ok &&
               col_unbrack.proper_count > 0 && user_bracket_depth <= 0) {
         active.space_ok = true;
         active.total_count = sat_add(active.total_count, col_unbrack.proper_count);
      }
   }
   return active;
}

template <typename Fn>
void for_each_collapsed_child_ext(
   const ChartWorkspace &ws,
   const SpanEntry &child,
   ChannelKind base_out_ch,
   Fn &&fn)
{
   ChartExtAgg main_ext = arbitrate_canon_unbrack(
      ws, child.ext[CH_CANON], child.ext[CH_UNBRACK], ws.can_cache_completed);
   if (main_ext.total_count > 0) fn(main_ext, base_out_ch);
   if (child.ext[CH_SILENT].total_count > 0) fn(child.ext[CH_SILENT], CH_SILENT);
}

void merge_span_entry_into(
   const ChartWorkspace &ws,
   SpanEntry &dst,
   const SpanEntry &src,
   bool preserve_sequential = true)
{
   merge_outcomes_into(ws, dst.outcomes, src.outcomes, preserve_sequential);
   for (int k = 0; k < CH_COUNT; k++) {
      ext_merge_from(ws, dst.ext[k], src.ext[k]);
   }
   if (ws.showing) {
      dst.shows.append(src.shows);
   }
}

void add_node_summary_to_ext(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool include_alias,
   const call_conc_option_state &opts,
   const std::string &prefix_ext,
   uint8_t yield_scale,
   uint8_t yield_add,
   bool is_popup,
   ChartExtAgg &agg,
   uint32_t menu_mask = 0)
{
   NodeSummary ns = get_node_summary(trie, node_idx, include_alias, menu_mask);
   uint32_t tot_cnt = ns.total_count();
   if (tot_cnt == 0) return;

   auto scale_y = [&](uint8_t y) -> uint8_t {
      return add_yield(yield_add, y * yield_scale);
   };
   auto item_ast = [&](uint16_t idx, bool &ind) -> uint32_t {
      if (idx == NO_ITEM_IDX) return NO_AST;
      const CompiledItem &it = trie.item(idx);
      ind = it.indent;
      return ws.build_item_ast(it, opts, NO_AST, NO_AST, is_popup);
   };

   // Mid-word (non-empty prefix_ext): everything below is a proper extension.
   if (!prefix_ext.empty()) {
      bool rep_ind = false;
      uint32_t rep = item_ast(ns.best_overall_idx, rep_ind);
      ext_record_proper(
         ws, agg, tot_cnt, scale_y(ns.min_yield()), ns.min_yield_count(),
         rep, rep_ind,
         prefix_ext + compute_total_lcp(trie, node_idx, include_alias, menu_mask),
         prefix_ext[0] == ' ' || prefix_ext[0] == '-',
         tot_cnt == 1 && ns.ends_at_leaf);
      return;
   }

   uint32_t ex_cnt = ns.exact_count;
   if (ex_cnt > 0 && ns.best_exact_idx != NO_ITEM_IDX) {
      bool ex_ind = false;
      uint32_t ex_ast = item_ast(ns.best_exact_idx, ex_ind);
      uint8_t ey = scale_y(ns.exact_min_yield);
      ext_record_exact(ws, agg, ex_ast, ey, false, ex_ind);
      if (ex_cnt > 1) {
         agg.exact_count = sat_add(agg.exact_count, ex_cnt - 1);
         agg.total_count = sat_add(agg.total_count, ex_cnt - 1);
      }
      if (ns.exact_min_yield_count > 1) {
         merge_yield_pair(
            agg.min_yield, agg.min_yield_count, ey,
            ns.exact_min_yield_count - 1);
      }
      if (ns.space_ok) agg.space_ok = true;
   }

   if (ns.proper_count > 0) {
      bool rep_ind = false;
      uint32_t rep = item_ast(ns.best_partial_idx, rep_ind);
      ext_record_proper(
         ws, agg, ns.proper_count, scale_y(ns.proper_min_yield),
         ns.proper_min_yield_count, rep, rep_ind,
         compute_proper_lcp(trie, node_idx, include_alias, menu_mask),
         ns.space_ok, ex_cnt == 0 && ns.proper_count == 1 && ns.ends_at_leaf);
   }
}

bool matches_ers_prefix(const char *user)
{
   if (!user[0]) return true;
   if (user[0] != ' ') return false;
   if (!user[1]) return true;
   if (user[1] != 'e') return false;
   if (!user[2]) return true;
   if (user[2] != 'r') return false;
   if (!user[3]) return true;
   if (user[3] != 's' && user[3] != '\'') return false;
   return true;
}

bool show_cand_less(const ShowChartItem &a, const ShowChartItem &b)
{
   int n = std::min(a.sort_key.size(), b.sort_key.size());
   for (int i = 0; i < n; i++) {
      if (a.sort_key[i] != b.sort_key[i]) return a.sort_key[i] < b.sort_key[i];
   }
   if (a.sort_key.size() != b.sort_key.size())
      return a.sort_key.size() < b.sort_key.size();
   return a.full_ext < b.full_ext;
}

// '?' listing sort keys reproduce legacy display order: each outer item
// contributes [rank.base(), <wildcard sub-ranks...>, <inner keys...>,
// rank.variant_only()], so escape variants stay grouped after wildcard
// expansions of the same base call/concept.
void wrap_show_sort_key(
   ShowChartItem &sc,
   RankKey outer_rank,
   const RankVec *outer_sub_ranks)
{
   RankVec old_key;
   old_key.swap(sc.sort_key);
   sc.sort_key.push_back(outer_rank.base());
   if (outer_sub_ranks) {
      sc.sort_key.insert(
         sc.sort_key.end(), outer_sub_ranks->begin(), outer_sub_ranks->end());
   }
   if (!old_key.empty()) {
      sc.sort_key.push_back(old_key[0].with_section(sc.ends_at_call ? 1 : 0));
      sc.sort_key.insert(
         sc.sort_key.end(), old_key.begin() + 1, old_key.end());
   }
   sc.sort_key.push_back(outer_rank.variant_only());
}

struct SubExactMatch {
   uint32_t item_idx;
   int end_pos;
   int matched_len;
   call_conc_option_state sub_opts;
   bool used_silent;
   RankKey sub_rank;
};

struct SubPartialNode {
   bool used_silent;
   std::string partial_ext;
   RankVec sub_ranks;
   const CompiledItem *sub_item;
   call_conc_option_state sub_opts;
   uint32_t proper_count;
   bool space_ok;
   bool ends_at_leaf;
};

void collect_showing_subtree(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   const call_conc_option_state &opts,
   bool used_silent,
   const RankVec &sub_ranks,
   const std::string &cur_ext,
   bool is_popup,
   bool is_concept_trie,
   ShowLists &out,
   uint32_t menu_mask = 0,
   bool force_silent = false)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   if (menu_mask != 0 && (u.all_mask & menu_mask) == 0) return;

   uint32_t nex = u.num_exact_items;
   for (uint32_t i = 0; i < nex; i++) {
      const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
      if (menu_mask != 0 && (it.menu_mask & menu_mask) == 0) continue;
      ShowChartItem sc;
      sc.sort_key.push_back(it.rank_key.base());
      sc.sort_key.insert(sc.sort_key.end(), sub_ranks.begin(), sub_ranks.end());
      if (is_concept_trie && it.parse_direct && cur_ext.empty()) {
         sc.sort_key.push_back(RankKey::max_sentinel());
      }
      sc.sort_key.push_back(it.rank_key.variant_only());
      sc.indent = it.indent;
      sc.is_alias = it.is_alias || used_silent || force_silent;
      sc.is_parse_direct = it.parse_direct;
      uims_reply_kind ik = it.kind;
      sc.ends_at_call = (ik == ui_call_select);
      sc.from_call = (ik == ui_call_select || ik == ui_command_select);
      sc.ast_idx =
         ws.build_item_ast(it, opts, NO_AST, NO_AST, is_popup);
      sc.full_ext = cur_ext;
      out.push(sc, sc.is_alias);
   }

   uint32_t ne = u.total_edges();
   for (uint32_t i = 0; i < ne; i++) {
      const TrieEdge &e = u.edge(p, i);
      collect_showing_subtree(
         ws, trie, e.child, opts, used_silent, sub_ranks,
         cur_ext + edge_label(e), is_popup, is_concept_trie,
         out, menu_mask, force_silent);
   }
}

void collect_subtrie_showing_partials(
   const PrefixTrie &trie,
   uint32_t node_idx,
   const call_conc_option_state &opts,
   bool used_silent,
   const RankVec &sub_ranks,
   const std::string &cur_ext,
   std::vector<SubPartialNode> &out,
   bool include_root_exacts = true)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   if (include_root_exacts) {
      uint32_t nex = u.num_exact_items;
      for (uint32_t i = 0; i < nex; i++) {
         const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
         RankVec sr = sub_ranks;
         sr.push_back(it.rank_key);
         out.push_back(SubPartialNode{
            it.is_alias || used_silent, cur_ext, sr, &it, opts, 1, false, true});
      }
   }
   uint32_t ne = u.total_edges();
   for (uint32_t i = 0; i < ne; i++) {
      const TrieEdge &e = u.edge(p, i);
      if (e.wc != WC_NONE) {
         RankVec nr = sub_ranks;
         nr.push_back(RankKey::max_sentinel());
         collect_subtrie_showing_partials(
            trie, e.child, opts, used_silent, nr,
            cur_ext + wildcard_placeholder(e.wc), out);
      }
      else {
         collect_subtrie_showing_partials(
            trie, e.child, opts, used_silent, sub_ranks,
            cur_ext + e.ch, out);
      }
   }
}

struct ChartParseCollectors {
   ChartExtAgg ext[CH_COUNT];
   ShowLists shows;
};

// =========================================================================
// 4. Trie walker and cursor hooks
// =========================================================================

struct TrieCursorHooks {
   virtual ~TrieCursorHooks() {}
   virtual void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const std::string &prefix_ext) = 0;
   virtual void on_exact_before_end(
      const PrefixTrie &,
      uint32_t,
      int,
      const call_conc_option_state &,
      bool,
      const RankVec &)
   {}
   virtual void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) = 0;
   virtual bool allow_subcall() const { return false; }
   virtual bool allow_trailing_comma_ext() const { return true; }
   virtual bool allow_wildcard(WildcardKind) const { return true; }
   virtual bool collect_showing() const { return false; }
   virtual uint32_t item_menu_mask() const { return 0U; }
   virtual void on_subcall(
      const PrefixTrie &,
      const TrieEdge &,
      uint32_t,
      int,
      const call_conc_option_state &,
      bool,
      const RankVec &)
   {}
};

void walk_trie_with_hooks(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   int pos,
   const call_conc_option_state &opts,
   bool used_silent,
   int prev_num_len,
   bool req_single_digit,
   const RankVec &sub_ranks,
   TrieCursorHooks &hooks,
   int who_depth = -1);

void walk_trie(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   int start,
   const call_conc_option_state &opts,
   TrieCursorHooks &hooks,
   bool used_silent = false,
   int who_depth = -1)
{
   RankVec empty_ranks;
   walk_trie_with_hooks(
      ws, trie, 0, start, opts, used_silent, 0, false,
      empty_ranks, hooks, who_depth);
}

void walk_after_subcall_T(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t child_idx,
   int pos,
   const call_conc_option_state &opts,
   bool used_silent,
   const RankVec &sub_ranks,
   TrieCursorHooks &hooks)
{
   if (pos == ws.user_len || matches_ers_prefix(&ws.user[pos])) {
      static const char *const ers = " er's";
      int ei = 0;
      int ep = pos;
      while (ers[ei] && ep < ws.user_len) {
         if (ws.user[ep] == ers[ei]) {
            ep++;
            ei++;
         }
         else if (ers[ei] == '\'') {
            ei++;
         }
         else {
            return;
         }
      }
      if (ep == ws.user_len && ers[ei] != '\0') {
         hooks.on_pos_at_end(
            trie, child_idx, opts, used_silent, sub_ranks,
            std::string(&ers[ei]));
      }
      else {
         walk_trie_with_hooks(
            ws, trie, child_idx, ep, opts,
            used_silent, 0, false, sub_ranks, hooks);
      }
   }
   else {
      walk_trie_with_hooks(
         ws, trie, child_idx, pos, opts,
         used_silent, 0, false, sub_ranks, hooks);
   }
}

struct SubtrieCollectHooks : public TrieCursorHooks {
   ChartWorkspace &ws;
   int start_pos;
   bool showing;
   std::vector<SubExactMatch> &exacts;
   std::vector<SubPartialNode> &partials;

   SubtrieCollectHooks(
      ChartWorkspace &w,
      int sp,
      bool sh,
      std::vector<SubExactMatch> &ex,
      std::vector<SubPartialNode> &pt) :
      ws(w), start_pos(sp), showing(sh), exacts(ex), partials(pt)
   {}

   bool allow_trailing_comma_ext() const override { return false; }
   bool allow_wildcard(WildcardKind wc) const override
   {
      return wc == WC_SELECTOR_6 || wc == WC_SELECTOR_k;
   }
   bool collect_showing() const override { return showing; }

   void push_exacts(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent)
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      uint32_t nex = u.num_exact_items;
      for (uint32_t i = 0; i < nex; i++) {
         uint32_t ex_idx = u.exact_item_idx(p, i);
         const CompiledItem &it = trie.item(ex_idx);
         SubExactMatch em;
         em.item_idx = ex_idx;
         em.end_pos = end_pos;
         em.matched_len = end_pos - start_pos;
         em.sub_opts = opts;
         em.used_silent = used_silent || it.is_alias;
         em.sub_rank = it.rank_key;
         exacts.push_back(em);
      }
   }

   void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &,
      const std::string &prefix_ext) override
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      RankVec empty_sr;

      if (!prefix_ext.empty()) {
         if (showing) {
            collect_subtrie_showing_partials(
               trie, node_idx, opts, used_silent, empty_sr,
               prefix_ext, partials);
         }
         else {
            const NodeSummary &cns = used_silent ? u.all_sum(p) : u.canon;
            if (cns.total_count() > 0) {
               uint16_t bov = cns.best_overall_idx;
               const CompiledItem *ci =
                  (bov != NO_ITEM_IDX) ? &trie.item(bov) : nullptr;
               partials.push_back(SubPartialNode{
                  used_silent,
                  prefix_ext + compute_total_lcp(trie, node_idx, used_silent),
                  empty_sr, ci, opts, cns.total_count(), false,
                  cns.ends_at_leaf});
            }
         }
         return;
      }

      push_exacts(trie, node_idx, ws.user_len, opts, used_silent);

      if (showing) {
         collect_subtrie_showing_partials(
            trie, node_idx, opts, used_silent, empty_sr,
            std::string(), partials, false);
         return;
      }

      const NodeSummary &cu = u.canon;
      const NodeSummary &au = u.all_sum(p);
      auto push_proper = [&](const NodeSummary &ns, bool sil) {
         uint16_t bpt = ns.best_partial_idx;
         const CompiledItem *si =
            (bpt != NO_ITEM_IDX) ? &trie.item(bpt) : nullptr;
         partials.push_back(SubPartialNode{
            sil, compute_proper_lcp(trie, node_idx, sil), empty_sr, si, opts,
            ns.proper_count, ns.space_ok, ns.ends_at_leaf});
      };
      if (used_silent) {
         if (au.proper_count > 0) push_proper(au, true);
      }
      else if (cu.proper_count > 0) {
         push_proper(cu, false);
      }
      else if (cu.total_count() == 0 && au.proper_count > 0) {
         push_proper(au, true);
      }
   }

   void on_exact_before_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &) override
   {
      push_exacts(trie, node_idx, end_pos, opts, used_silent);
   }

   void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) override
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &cn = trie.node(e.child);
      bool child_sil = sp.used_silent || (cn.canon.total_count() == 0);
      if (showing) {
         collect_subtrie_showing_partials(
            trie, e.child, next_opts, child_sil, next_ranks,
            sp.partial_ext, partials);
         return;
      }
      const NodeSummary &cns = child_sil ? cn.all_sum(p) : cn.canon;
      if (sp.proper_count == 0 || cns.total_count() == 0) return;
      uint32_t cnt = sat_mul_u32(sp.proper_count, cns.total_count());
      std::string ext =
         sp.ends_at_leaf
         ? (sp.partial_ext + compute_total_lcp(trie, e.child, child_sil))
         : sp.partial_ext;
      uint16_t bov = cns.best_overall_idx;
      const CompiledItem *ci =
         (bov != NO_ITEM_IDX) ? &trie.item(bov) : nullptr;
      RankVec empty_sr;
      partials.push_back(SubPartialNode{
         child_sil, ext, empty_sr, ci, next_opts, cnt,
         sp.space_ok, sp.ends_at_leaf && cns.ends_at_leaf});
   }
};

void walk_subtrie_collect(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   int pos,
   int who_depth,
   const call_conc_option_state &opts,
   bool used_silent,
   bool showing,
   std::vector<SubExactMatch> &exacts,
   std::vector<SubPartialNode> &partials)
{
   SubtrieCollectHooks shooks(ws, pos, showing, exacts, partials);
   walk_trie(ws, trie, pos, opts, shooks, used_silent, who_depth);
}

void step_num_sep_edge(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   const TrieEdge &e,
   int pos,
   const call_conc_option_state &opts,
   bool used_silent,
   int prev_num_len,
   const RankVec &sub_ranks,
   TrieCursorHooks &hooks,
   int who_depth)
{
   char uch = ws.user[pos];
   uint32_t mask = hooks.item_menu_mask();
   if (uch == '-' || uch == ' ') {
      walk_trie_with_hooks(
         ws, trie, e.child, pos + 1, opts,
         used_silent, 0, false, sub_ranks, hooks, who_depth);
   }
   else if (uch == ',') {
      if (pos + 1 == ws.user_len) {
         if (node_has_items(trie, e.child, true, mask)) {
            hooks.on_pos_at_end(trie, e.child, opts, true, sub_ranks, " ");
         }
      }
      else {
         int next_pos = (ws.user[pos + 1] == ' ') ? (pos + 2) : (pos + 1);
         walk_trie_with_hooks(
            ws, trie, e.child, next_pos, opts,
            true, 0, false, sub_ranks, hooks, who_depth);
      }
   }
   else if (prev_num_len == 1 && uch >= '0' && uch <= '9') {
      walk_trie_with_hooks(
         ws, trie, e.child, pos, opts,
         true, 0, true, sub_ranks, hooks, who_depth);
   }
}

void try_match_placeholder_edge(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   const TrieEdge &e,
   int pos,
   const call_conc_option_state &opts,
   bool used_silent,
   const RankVec &sub_ranks,
   TrieCursorHooks &hooks,
   int who_depth)
{
   const char *ph = wildcard_placeholder(e.wc);
   int k = 1;
   while (ph[k] && pos + k < ws.user_len) {
      if (ascii_lower(ws.user[pos + k]) != ascii_lower(ph[k])) return;
      k++;
   }
   RankVec ph_ranks = sub_ranks;
   if (ws.showing) ph_ranks.push_back(RankKey::max_sentinel());
   if (pos + k == ws.user_len && ph[k] != '\0') {
      std::string rem = &ph[k];
      if (e.wc == WC_SUBCALL_T) rem += " er's";
      hooks.on_pos_at_end(trie, e.child, opts, used_silent, ph_ranks, rem);
   }
   else if (e.wc == WC_SUBCALL_T) {
      walk_after_subcall_T(
         ws, trie, e.child, pos + k, opts, used_silent, ph_ranks, hooks);
   }
   else {
      walk_trie_with_hooks(
         ws, trie, e.child, pos + k, opts,
         used_silent, 0, false, ph_ranks, hooks, who_depth);
   }
}

void walk_trie_with_hooks(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   int pos,
   const call_conc_option_state &opts,
   bool used_silent,
   int prev_num_len,
   bool req_single_digit,
   const RankVec &sub_ranks,
   TrieCursorHooks &hooks,
   int who_depth)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   uint32_t mask = hooks.item_menu_mask();
   if (mask != 0 && (u.all_mask & mask) == 0) return;
   if (!used_silent && !node_has_items(trie, node_idx, false, mask)) {
      used_silent = true;
   }

   if (pos >= ws.user_len) {
      hooks.on_pos_at_end(trie, node_idx, opts, used_silent, sub_ranks, "");
      return;
   }

   if (u.num_exact_items > 0) {
      hooks.on_exact_before_end(trie, node_idx, pos, opts, used_silent, sub_ranks);
   }

   char uch = ws.user[pos];
   char lch = ascii_lower(uch);

   uint32_t nc = u.num_char_edges;
   for (uint32_t i = 0; i < nc; i++) {
      uint32_t child = u.char_edge_child(p, i);
      if (mask != 0 && (trie.node(child).all_mask & mask) == 0) continue;
      char ech = u.char_edge_ch(p, i);
      if (lch == ech || (uch == ' ' && ech == '-')) {
         walk_trie_with_hooks(
            ws, trie, child, pos + 1, opts,
            used_silent, prev_num_len, false, sub_ranks, hooks, who_depth);
      }
      if ((ech == '\'' || ech == ',') && uch != ech) {
         walk_trie_with_hooks(
            ws, trie, child, pos, opts,
            used_silent, prev_num_len, req_single_digit, sub_ranks,
            hooks, who_depth);
      }
      if ((ech == ' ' || ech == '-') && uch == ',') {
         if (pos + 1 == ws.user_len) {
            if (hooks.allow_trailing_comma_ext()) {
               hooks.on_pos_at_end(
                  trie, child, opts, true, sub_ranks, std::string(1, ech));
            }
         }
         else {
            int next_pos = (ws.user[pos + 1] == ' ') ? (pos + 2) : (pos + 1);
            walk_trie_with_hooks(
               ws, trie, child, next_pos, opts,
               true, prev_num_len, false, sub_ranks, hooks, who_depth);
         }
      }
   }

   uint32_t nw = u.num_wild_edges;
   for (uint32_t i = 0; i < nw; i++) {
      const TrieEdge &e = u.edge(p, u.num_char_edges + i);
      WildcardKind wc = e.wc;
      if (!hooks.allow_wildcard(wc)) continue;
      if (mask != 0 && (trie.node(e.child).all_mask & mask) == 0) continue;

      if (wc == WC_NUM_SEP) {
         step_num_sep_edge(
            ws, trie, e, pos, opts, used_silent, prev_num_len,
            sub_ranks, hooks, who_depth);
         continue;
      }

      if (uch == '<') {
         try_match_placeholder_edge(
            ws, trie, e, pos, opts, used_silent, sub_ranks, hooks, who_depth);
      }

      if ((wc == WC_SUBCALL_0 || wc == WC_SUBCALL_T || wc == WC_SUBCALL_m) &&
          hooks.allow_subcall()) {
         hooks.on_subcall(trie, e, node_idx, pos, opts, used_silent, sub_ranks);
         continue;
      }

      if (who_depth + 1 >= 2) continue;

      const PrefixTrie *sub = get_subtrie_for_wildcard(
         *ws.bank, ws.max_direction_kind, wc, req_single_digit);
      if (!sub) continue;

      std::vector<SubExactMatch> exacts;
      std::vector<SubPartialNode> partials;
      int next_who = is_tagger_wildcard(wc) ? -1 : (who_depth + 1);
      bool sub_show = (who_depth < 0) ? ws.showing : hooks.collect_showing();
      walk_subtrie_collect(
         ws, *sub, pos, next_who,
         opts, used_silent, sub_show, exacts, partials);

      for (const SubExactMatch &em : exacts) {
         call_conc_option_state next_opts = opts;
         merge_options_for_wildcard(
            wc, who_depth + 1, sub->item(em.item_idx), em.sub_opts, next_opts);
         int next_prev_len = (wc == WC_CARDINAL) ? em.matched_len : 0;
         RankVec next_ranks = sub_ranks;
         if (sub_show) next_ranks.push_back(em.sub_rank);
         walk_trie_with_hooks(
            ws, trie, e.child, em.end_pos, next_opts,
            em.used_silent, next_prev_len, false, next_ranks, hooks, who_depth);
      }

      if (!partials.empty() && !req_single_digit) {
         for (const SubPartialNode &sp : partials) {
            call_conc_option_state next_opts = opts;
            if (sp.sub_item) {
               merge_options_for_wildcard(
                  wc, who_depth + 1, *sp.sub_item, sp.sub_opts, next_opts);
            }
            RankVec next_ranks = sub_ranks;
            if (sub_show) {
               next_ranks.insert(
                  next_ranks.end(), sp.sub_ranks.begin(), sp.sub_ranks.end());
            }
            hooks.on_subtrie_partial(trie, e, sp, next_opts, next_ranks);
         }
      }
   }
}

struct CallEmitSpec {
   uint8_t yield_scale = 1;
   uint8_t yield_add = 0;
   uint32_t next_sub_ast = NO_AST;
   uint32_t sec_sub_ast = NO_AST;
   bool uses_new_syntax = false;
   bool is_popup = false;
   bool force_show_silent = false;
   ChannelKind channel_mode = CH_CANON;
   uint32_t count_mult = 1;
   uint8_t tie_mult = 1;
   uint32_t menu_mask = 0;
   int start_pos = -1;
};

void add_subtrie_partial_to_ext(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   const TrieEdge &e,
   const SubPartialNode &sp,
   const call_conc_option_state &opts_when_multi,
   const call_conc_option_state &next_opts,
   const CallEmitSpec &spec,
   ChartExtAgg ext_arr[CH_COUNT],
   bool allow_leaf = true)
{
   bool child_sil =
      sp.used_silent || !node_has_items(trie, e.child, false, spec.menu_mask);
   NodeSummary cns =
      get_node_summary(trie, e.child, child_sil, spec.menu_mask, false);
   if (sp.proper_count == 0 || cns.total_count() == 0) return;

   uint32_t cnt = sat_mul_u32(sp.proper_count, cns.total_count());
   std::string ext =
      sp.ends_at_leaf
      ? (sp.partial_ext +
         compute_total_lcp(trie, e.child, child_sil, spec.menu_mask))
      : sp.partial_ext;
   uint32_t rep = NO_AST;
   bool rep_ind = false;
   uint16_t bov = cns.best_overall_idx;
   if (bov != NO_ITEM_IDX) {
      const CompiledItem &ri = trie.item(bov);
      const call_conc_option_state &use_opts =
         (sp.proper_count == 1 && sp.sub_item) ? next_opts : opts_when_multi;
      rep = ws.build_item_ast(
         ri, use_opts, spec.next_sub_ast, spec.sec_sub_ast, spec.is_popup);
      rep_ind = ri.indent;
   }
   uint8_t y = add_yield(spec.yield_add, cns.min_yield() * spec.yield_scale);
   bool leaf = allow_leaf && sp.ends_at_leaf && cns.ends_at_leaf;
   ChannelKind tgt_ch = combine_channel_silent_first(
      spec.channel_mode, child_sil ? CH_SILENT : CH_CANON);
   ext_record_proper(
      ws, ext_arr[tgt_ch], cnt, y,
      mul_tie_cnt(cns.min_yield_count(), spec.tie_mult),
      rep, rep_ind, ext, sp.space_ok, leaf);
}

void emit_node_summary_to_channels(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   const call_conc_option_state &opts,
   bool used_silent,
   const std::string &prefix_ext,
   const CallEmitSpec &spec,
   ChartExtAgg ext_arr[CH_COUNT])
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   NodeSummary cu = get_node_summary(trie, node_idx, false, spec.menu_mask, false);
   NodeSummary au = get_node_summary(trie, node_idx, true, spec.menu_mask, false);
   ChartExtAgg &c_target = ext_arr[spec.channel_mode];
   ChartExtAgg &s_target = ext_arr[CH_SILENT];

   auto emit_one = [&](bool inc_alias, ChartExtAgg &dst) {
      ChartExtAgg tmp;
      add_node_summary_to_ext(
         ws, trie, node_idx, inc_alias, opts, prefix_ext,
         spec.yield_scale, spec.yield_add, spec.is_popup, tmp, spec.menu_mask);
      if (spec.next_sub_ast != NO_AST || spec.sec_sub_ast != NO_AST) {
         if (tmp.best_exact.primary_ast != NO_AST) {
            tmp.best_exact.primary_ast = clone_ast_subtree_with_leaf_sec(
               ws, tmp.best_exact.primary_ast, spec.next_sub_ast,
               spec.sec_sub_ast, false);
            tmp.best_exact.tie_asts[0] = tmp.best_exact.primary_ast;
         }
         if (tmp.best_partial_ast != NO_AST) {
            tmp.best_partial_ast = clone_ast_subtree_with_leaf_sec(
               ws, tmp.best_partial_ast, spec.next_sub_ast,
               spec.sec_sub_ast, false);
         }
      }
      if (spec.count_mult > 1) {
         tmp.exact_count = sat_mul_u32(tmp.exact_count, spec.count_mult);
         tmp.proper_count = sat_mul_u32(tmp.proper_count, spec.count_mult);
         tmp.total_count = sat_add(tmp.exact_count, tmp.proper_count);
      }
      if (spec.tie_mult > 1) {
         tmp.min_yield_count = mul_tie_cnt(tmp.min_yield_count, spec.tie_mult);
         tmp.best_partial_yield_count =
            mul_tie_cnt(tmp.best_partial_yield_count, spec.tie_mult);
      }
      if (spec.uses_new_syntax && tmp.best_exact.valid()) {
         tmp.best_exact.uses_new_syntax = true;
      }
      ext_merge_from(ws, dst, tmp);
   };

   if (!used_silent) {
      if (cu.total_count() > 0) emit_one(false, c_target);
      if (cu.total_count() == 0 && au.total_count() > 0) {
         emit_one(true, s_target);
      }
      else if (au.exact_count > cu.exact_count) {
         uint32_t nex = u.num_exact_items;
         for (uint32_t i = 0; i < nex; i++) {
            const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
            if (!it.is_alias) continue;
            if (spec.menu_mask != 0 && (it.menu_mask & spec.menu_mask) == 0) continue;
            uint32_t ast = ws.build_item_ast(
               it, opts, spec.next_sub_ast, spec.sec_sub_ast, spec.is_popup);
            uint8_t y = add_yield(spec.yield_add, it.init_yield * spec.yield_scale);
            if (!prefix_ext.empty()) {
               ext_record_proper(
                  ws, s_target, spec.count_mult, y, spec.tie_mult, ast,
                  it.indent, prefix_ext, false, false);
            }
            else {
               ext_record_exact(
                  ws, s_target, ast, y, spec.uses_new_syntax, it.indent);
               if (spec.tie_mult > 1) {
                  merge_yield_pair(
                     s_target.min_yield, s_target.min_yield_count, y,
                     spec.tie_mult - 1);
               }
               if (spec.count_mult > 1) {
                  s_target.exact_count =
                     sat_add(s_target.exact_count, spec.count_mult - 1);
                  s_target.total_count =
                     sat_add(s_target.total_count, spec.count_mult - 1);
               }
            }
         }
      }
   }
   else if (au.total_count() > 0) {
      emit_one(true, s_target);
   }
}

struct MenuTrieHooks : public TrieCursorHooks {
   ChartWorkspace &ws;
   bool is_popup;
   bool is_concept;
   ChartExtAgg ext[CH_COUNT];
   ShowLists shows;

   MenuTrieHooks(ChartWorkspace &w, bool pop, bool conc) :
      ws(w), is_popup(pop), is_concept(conc)
   {}

   void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const std::string &prefix_ext) override
   {
      if (ws.showing) {
         collect_showing_subtree(
            ws, trie, node_idx, opts, used_silent, sub_ranks, prefix_ext,
            is_popup, is_concept, shows);
         return;
      }
      CallEmitSpec spec;
      spec.is_popup = is_popup;
      emit_node_summary_to_channels(
         ws, trie, node_idx, opts, used_silent, prefix_ext, spec, ext);
   }

   void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) override
   {
      if (ws.showing) {
         collect_showing_subtree(
            ws, trie, e.child, next_opts, sp.used_silent, next_ranks,
            sp.partial_ext, is_popup, is_concept, shows);
         return;
      }
      CallEmitSpec spec;
      spec.is_popup = is_popup;
      add_subtrie_partial_to_ext(
         ws, trie, e, sp, next_opts, next_opts, spec, ext);
   }
};

// =========================================================================
// 5. Compositional call grammar
// =========================================================================

const SpanEntry &eval_span(ChartWorkspace &ws, ChartNT nt, int start);

bool match_word_sep_at(
   const char *user,
   int pos,
   int user_len,
   int &out_next,
   bool &out_used_comma,
   bool &out_ended_at_comma)
{
   out_used_comma = false;
   out_ended_at_comma = false;
   if (pos >= user_len) return false;
   if (user[pos] == ' ') {
      out_next = pos + 1;
      return true;
   }
   if (user[pos] == ',') {
      out_used_comma = true;
      if (pos + 1 == user_len) {
         out_ended_at_comma = true;
         out_next = pos + 1;
         return true;
      }
      out_next = (user[pos + 1] == ' ') ? (pos + 2) : (pos + 1);
      return true;
   }
   return false;
}

bool match_literal_ci(
   const char *user,
   int pos,
   int user_len,
   const char *lit,
   int &out_end,
   std::string &out_rem_ext)
{
   int p = pos;
   const char *lp = lit;
   while (*lp && p < user_len) {
      if (ascii_lower(user[p]) != ascii_lower(*lp)) return false;
      p++;
      lp++;
   }
   out_end = p;
   if (*lp == '\0') {
      out_rem_ext.clear();
      return true;
   }
   out_rem_ext = lp;
   return true;
}

bool is_valid_opposite_selector(
   const ChartWorkspace &ws,
   selector_kind sel1,
   selector_kind sel2)
{
   if (!ws.bank || !ws.bank->selector_list ||
       sel1 == selector_uninitialized || sel2 == selector_uninitialized) {
      return false;
   }
   const selector_item *sel_list = ws.bank->selector_list;
   selector_kind opp = sel_list[sel1].opposite;
   if (ws.two_couple_calling) {
      switch (opp) {
      case selector_outer6: opp = selector_ends; break;
      case selector_farsix: opp = selector_fartwo; break;
      case selector_nearsix: opp = selector_neartwo; break;
      case selector_farfive: opp = selector_farthest1; break;
      case selector_nearfive: opp = selector_nearest1; break;
      default: break;
      }
   }
   return sel2 == opp ||
          sel2 == sel_list[sel1].opposite ||
          sel_list[sel2].opposite == sel1;
}

const TwoCallBank &active_two_call_bank(const ChartWorkspace &ws)
{
   return ws.allow_all_concepts
          ? ws.bank->all_two_call
          : ws.bank->level_two_call;
}

const PrefixTrie &active_concept_trie(const ChartWorkspace &ws)
{
   return ws.allow_all_concepts
          ? ws.bank->all_concept_trie
          : ws.bank->level_concept_trie;
}

const PrefixTrie &active_pd_concept_trie(const ChartWorkspace &ws)
{
   return ws.allow_all_concepts
          ? ws.bank->all_pd_concept_trie
          : ws.bank->level_pd_concept_trie;
}

bool check_sel_all_after_work(const ChartWorkspace &ws, uint32_t ast)
{
   uint32_t cur = ast;
   for (int depth = 0; depth < 5 && cur != NO_AST; depth++) {
      const AstNode &an = ws.ast_nodes[cur];
      if (an.kind == ui_call_select) {
         return an.opts.who.who[0] == selector_all;
      }
      if (an.kind != ui_concept_select) return false;
      if (an.opts.who.who[0] == selector_all) return true;
      cur = an.next_ast;
   }
   return false;
}

struct ConceptWrap {
   const concept_descriptor *concept_ptr;
   call_conc_option_state opts;
   RankKey rank;
   uint8_t base_yield;
   bool indent;
   ChannelKind prefix_ch;
   int start_pos = -1;
};

void wrap_outcomes_with_concept(
   ChartWorkspace &ws,
   const ConceptWrap &w,
   const std::vector<SpanOutcome> &child_outcomes,
   std::vector<SpanOutcome> &dst_outcomes,
   uint8_t extra_yield_if_sel_all = 0,
   SpanEntry *dst_se_for_exact = nullptr)
{
   for (const SpanOutcome &co : child_outcomes) {
      for (ChannelKind cch : kAllChannels) {
         const SpanChannelSummary &cs = co.ch[cch];
         if (!cs.has_best()) continue;

         uint8_t extra = (extra_yield_if_sel_all > 0 &&
                          check_sel_all_after_work(ws, cs.primary_ast))
                         ? extra_yield_if_sel_all
                         : 0;
         SpanChannelSummary ns = wrap_summary(
            ws, w.concept_ptr, w.opts, w.rank, cs,
            add_yield(w.base_yield, add_yield(cs.exact_min_yield, extra)),
            w.indent || cs.indent, cs.uses_new_syntax,
            TextSpan::from(w.start_pos, co.end_pos));
         ChannelKind out_ch = combine_channel_silent_first(cch, w.prefix_ch);
         add_completed_outcome(
            ws, dst_outcomes, out_ch, co.end_pos, co.is_sequential, ns);
         if (dst_se_for_exact && !ws.showing && co.end_pos == ws.user_len) {
            ext_record_exact_summary(ws, dst_se_for_exact->ext[out_ch], ns);
         }
      }
   }
}

void append_wrapped_shows(
   ChartWorkspace &ws,
   const ConceptWrap &w,
   const ShowLists &src,
   ShowLists &dst,
   const std::string &sep_prefix,
   const RankVec *conc_sub_ranks)
{
   src.for_each([&](ShowChartItem sc, bool src_sil) {
      bool fs = src_sil || (w.prefix_ch == CH_SILENT);
      TextSpan sp = (sep_prefix.empty() && sc.full_ext.empty())
                    ? TextSpan::from(w.start_pos, ws.user_len)
                    : TextSpan();
      sc.ast_idx = ws.make_wrap(
         w.concept_ptr, w.opts, sc.ast_idx, NO_AST, w.indent, w.rank, sp);
      sc.indent = w.indent;
      sc.is_alias = sc.is_alias || fs;
      wrap_show_sort_key(sc, w.rank, conc_sub_ranks);
      sc.full_ext = sep_prefix + sc.full_ext;
      dst.push(sc, fs);
   });
}

void wrap_exts_with_concept(
   ChartWorkspace &ws,
   const ConceptWrap &w,
   const SpanEntry &child,
   SpanEntry &dst,
   const std::string &sep_prefix = "",
   const RankVec *conc_sub_ranks = nullptr)
{
   auto apply_one = [&](const ChartExtAgg &ce, ChannelKind out_ch) {
      if (ce.total_count == 0) return;
      ChartExtAgg &target = dst.ext[out_ch];

      uint32_t rep = NO_AST;
      bool rep_ind = w.indent;
      if (ce.rep_ast() != NO_AST) {
         rep_ind = w.indent || ce.rep_indent();
         rep = ws.make_wrap(
            w.concept_ptr, w.opts, ce.rep_ast(), NO_AST, rep_ind, w.rank);
      }
      if (sep_prefix.empty()) {
         if (ce.space_ok) target.space_ok = true;
         if (ce.proper_count == 0) return;
         uint8_t y = add_yield(w.base_yield, ce.best_partial_yield);
         bool leaf = (ce.exact_count == 0 && ce.ends_at_leaf);
         ext_record_proper(
            ws, target, ce.proper_count, y, ce.best_partial_yield_count, rep,
            rep_ind, ce.proper_lcp, ce.space_ok, leaf);
      }
      else {
         std::string ext = sep_prefix + ce.lcp;
         bool sp = (sep_prefix[0] == ' ' || sep_prefix[0] == '-');
         uint8_t y = add_yield(w.base_yield, ce.min_yield);
         ext_record_proper(
            ws, target, ce.total_count, y, ce.min_yield_count, rep, rep_ind,
            ext, sp, false);
      }
   };

   if (w.prefix_ch == CH_CANON) {
      for (ChannelKind cch : kAllChannels) {
         apply_one(child.ext[cch], cch);
      }
   }
   else {
      for_each_collapsed_child_ext(ws, child, w.prefix_ch, apply_one);
   }

   if (ws.showing) {
      append_wrapped_shows(
         ws, w, child.shows, dst.shows, sep_prefix, conc_sub_ranks);
   }
}

void collect_call_exact_items_at_node(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   uint32_t node_idx,
   int end_pos,
   const call_conc_option_state &opts,
   bool used_silent,
   const CallEmitSpec &spec,
   std::vector<SpanOutcome> &dst_outcomes)
{
   const PoolStorage &p = trie.pool();
   const TrieNode &u = trie.node(node_idx);
   uint32_t nex = u.num_exact_items;
   for (uint32_t i = 0; i < nex; i++) {
      const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
      if (spec.menu_mask != 0 && (it.menu_mask & spec.menu_mask) == 0) continue;
      ChannelKind ch = combine_channel_silent_first(
         spec.channel_mode, (it.is_alias || used_silent) ? CH_SILENT : CH_CANON);
      uint32_t ast = ws.build_item_ast(
         it, opts, spec.next_sub_ast, spec.sec_sub_ast, false,
         TextSpan::from(spec.start_pos, end_pos));
      uint8_t y = add_yield(spec.yield_add, it.init_yield * spec.yield_scale);
      SpanChannelSummary s = single_summary(
         ast, y, spec.uses_new_syntax, it.indent);
      if (spec.count_mult > 1) s.exact_count = spec.count_mult;
      if (spec.tie_mult > 1) s.min_yield_count = spec.tie_mult;
      add_completed_outcome(ws, dst_outcomes, ch, end_pos, false, s);
   }
}

struct BaseCallTrieHooks : public TrieCursorHooks {
   ChartWorkspace &ws;
   CallEmitSpec spec;
   SpanEntry &se;

   BaseCallTrieHooks(ChartWorkspace &w, const CallEmitSpec &sp, SpanEntry &out) :
      ws(w), spec(sp), se(out)
   {}

   uint32_t item_menu_mask() const override { return spec.menu_mask; }

   uint32_t build_subcall_ast(
      const CompiledItem &it,
      const call_conc_option_state &opts,
      WildcardKind wc,
      uint32_t sub_ast) const
   {
      uint32_t nns = (wc == WC_SUBCALL_m) ? spec.next_sub_ast : sub_ast;
      uint32_t nss = (wc == WC_SUBCALL_m) ? sub_ast : spec.sec_sub_ast;
      return ws.build_item_ast(it, opts, nns, nss);
   }

   // Outer-call AST for a completion, built from cns's representative item.
   uint32_t rep_subcall_ast(
      const PrefixTrie &trie,
      const NodeSummary &cns,
      const call_conc_option_state &opts,
      WildcardKind wc,
      uint32_t sub_ast,
      bool &rep_ind) const
   {
      rep_ind = false;
      if (cns.best_overall_idx == NO_ITEM_IDX) return NO_AST;
      const CompiledItem &ri = trie.item(cns.best_overall_idx);
      rep_ind = ri.indent;
      return build_subcall_ast(ri, opts, wc, sub_ast);
   }

   void emit_collected_shows(ShowLists &tmp, bool stamp_exact_span)
   {
      tmp.for_each_mut([&](ShowChartItem &sc, bool as_sil) {
         if (spec.next_sub_ast != NO_AST || spec.sec_sub_ast != NO_AST) {
            sc.ast_idx = clone_ast_subtree_with_leaf_sec(
               ws, sc.ast_idx, spec.next_sub_ast, spec.sec_sub_ast, false);
         }
         if (stamp_exact_span && sc.full_ext.empty()) {
            ws.set_ast_span(
               sc.ast_idx, TextSpan::from(spec.start_pos, ws.user_len));
         }
         se.shows.push(sc, as_sil);
      });
   }

   void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const std::string &prefix_ext) override
   {
      if (ws.showing) {
         if (prefix_ext.empty()) {
            collect_call_exact_items_at_node(
               ws, trie, node_idx, ws.user_len, opts, used_silent,
               spec, se.outcomes);
         }
         ShowLists tmp;
         collect_showing_subtree(
            ws, trie, node_idx, opts, used_silent, sub_ranks, prefix_ext,
            false, false, tmp, spec.menu_mask,
            spec.force_show_silent || spec.channel_mode == CH_SILENT);
         emit_collected_shows(tmp, true);
         return;
      }

      if (prefix_ext.empty()) {
         collect_call_exact_items_at_node(
            ws, trie, node_idx, ws.user_len, opts, used_silent,
            spec, se.outcomes);
      }

      emit_node_summary_to_channels(
         ws, trie, node_idx, opts, used_silent, prefix_ext, spec, se.ext);
   }

   void on_exact_before_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &) override
   {
      collect_call_exact_items_at_node(
         ws, trie, node_idx, end_pos, opts, used_silent, spec, se.outcomes);
   }

   void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) override
   {
      if (ws.showing) {
         ShowLists tmp;
         collect_showing_subtree(
            ws, trie, e.child, next_opts, sp.used_silent, next_ranks,
            sp.partial_ext, false, false, tmp, spec.menu_mask,
            spec.force_show_silent || spec.channel_mode == CH_SILENT);
         emit_collected_shows(tmp, false);
         return;
      }
      SubPartialNode sp2 = sp;
      sp2.proper_count = sat_mul_u32(sp.proper_count, spec.count_mult);
      add_subtrie_partial_to_ext(
         ws, trie, e, sp2, next_opts, next_opts, spec, se.ext);
   }

   bool allow_subcall() const override { return true; }

   // Lazily record inner-subcall x outer-template '?'/'!' candidates via
   // ShowSpliceFrame placeholders instead of materializing an O(M^d) Cartesian
   // product in SpanEntry::shows on multiple unclosed subcalls ("[[[p?").
   void emit_spliced_subcall_shows(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const NodeSummary &cns,
      const ShowLists &inner_shows,
      const std::string &outer_pre,
      bool force_all_silent,
      bool require_nonempty_inner)
   {
      if (cns.total_count() == 0) return;
      WildcardKind wc = e.wc;
      bool base_sil =
         force_all_silent || used_silent ||
         spec.force_show_silent || spec.channel_mode == CH_SILENT;

      std::vector<ShowChartItem> in_canon;
      std::vector<ShowChartItem> in_silent;
      uint16_t bov = cns.best_overall_idx;

      inner_shows.for_each([&](const ShowChartItem &isc, bool in_sil) {
         if (require_nonempty_inner && isc.full_ext.empty()) return;
         if (!isc.ends_at_call) {
            if (!isc.is_parse_direct || bov == NO_ITEM_IDX) return;
            const CompiledItem &rep_it = trie.item(bov);
            ShowChartItem out_sc = isc;
            if (!require_nonempty_inner) {
               wrap_show_sort_key(out_sc, rep_it.rank_key, &sub_ranks);
            }
            out_sc.indent = rep_it.indent;
            out_sc.is_alias = base_sil || in_sil || isc.is_alias;
            out_sc.ends_at_call = false;
            out_sc.from_call = true;
            out_sc.ast_idx = build_subcall_ast(rep_it, opts, wc, isc.ast_idx);
            se.shows.push(out_sc, out_sc.is_alias);
            return;
         }
         ShowChartItem copy = isc;
         if (!copy.sort_key.empty()) {
            copy.sort_key[0] = copy.sort_key[0].with_section(1);
         }
         bool as_sil = base_sil || in_sil || copy.is_alias;
         copy.is_alias = as_sil;
         (as_sil ? in_silent : in_canon).push_back(std::move(copy));
      });

      if (in_canon.empty() && in_silent.empty()) return;

      ShowLists outer;
      RankVec empty_sr;
      collect_showing_subtree(
         ws, trie, e.child, opts, used_silent, empty_sr, outer_pre,
         false, false, outer, spec.menu_mask, base_sil);

      auto push_frame = [&](std::vector<ShowChartItem> &items, bool frame_sil) {
         if (items.empty() || ws.show_splices.size() >= UINT16_MAX) return;
         std::stable_sort(items.begin(), items.end(), show_cand_less);
         uint16_t sidx = ws.show_splices.size();
         ShowSpliceFrame frame;
         frame.inner.swap(items);
         ws.show_splices.push_back(std::move(frame));

         AstNode ph;
         ph.splice_frame_idx = sidx;
         uint32_t ph_ast = ws.alloc_ast(ph);

         outer.for_each([&](const ShowChartItem &osc, bool out_sil) {
            ShowChartItem out_sc = osc;
            uint32_t nns = (wc == WC_SUBCALL_m) ? spec.next_sub_ast : ph_ast;
            uint32_t nss = (wc == WC_SUBCALL_m) ? ph_ast : spec.sec_sub_ast;
            out_sc.ast_idx = clone_ast_subtree_with_leaf_sec(
               ws, out_sc.ast_idx, nns, nss, false);
            out_sc.sort_key.clear();
            if (!osc.sort_key.empty()) {
               out_sc.sort_key.push_back(osc.sort_key[0]);
            }
            out_sc.sort_key.insert(
               out_sc.sort_key.end(), sub_ranks.begin(), sub_ranks.end());
            out_sc.sort_key.push_back(RankKey::splice_marker(sidx));
            if (osc.sort_key.size() > 1) {
               out_sc.sort_key.insert(
                  out_sc.sort_key.end(), osc.sort_key.begin() + 1,
                  osc.sort_key.end());
            }
            out_sc.is_alias =
               out_sc.is_alias || frame_sil || out_sil || base_sil;
            out_sc.from_call = true;
            se.shows.push(out_sc, out_sc.is_alias);
         });
      };

      push_frame(in_canon, false);
      push_frame(in_silent, true);
   }

   void handle_bracketed_subcall_showing(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const NodeSummary &cns,
      const SpanEntry &inner)
   {
      std::string pre = (e.wc == WC_SUBCALL_T) ? "] er's" : "]";
      emit_spliced_subcall_shows(
         trie, e, opts, used_silent, sub_ranks, cns, inner.shows,
         pre, false, false);
   }

   void handle_bracketed_subcall(
      const PrefixTrie &trie,
      const TrieEdge &e,
      int pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const NodeSummary &cns)
   {
      WildcardKind wc = e.wc;
      int in_p = pos + 1;
      while (in_p < ws.user_len && ws.user[in_p] == ' ') in_p++;
      const SpanEntry &inner = eval_span(ws, NT_CALL_SEQ, in_p);
      if (cns.total_count() == 0) return;

      for (const SpanOutcome &io : inner.outcomes) {
         int ep = io.end_pos;
         while (ep < ws.user_len && ws.user[ep] == ' ') ep++;
         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = io.ch[cch];
            if (!cs.has_best()) continue;
            if (ep < ws.user_len && ws.user[ep] == ']') {
               for (uint8_t t = 0; t < cs.num_ties && t < MAX_EXACT_TIES; t++) {
                  CallEmitSpec cont = spec;
                  cont.yield_add = add_yield(spec.yield_add, cs.exact_min_yield);
                  cont.next_sub_ast =
                     (wc == WC_SUBCALL_m) ? spec.next_sub_ast : cs.tie_asts[t];
                  cont.sec_sub_ast =
                     (wc == WC_SUBCALL_m) ? cs.tie_asts[t] : spec.sec_sub_ast;
                  cont.uses_new_syntax =
                     spec.uses_new_syntax || cs.uses_new_syntax;
                  cont.force_show_silent =
                     spec.force_show_silent || (cch != CH_CANON) || (t > 0);
                  cont.channel_mode =
                     combine_channel_silent_first(spec.channel_mode, cch);
                  cont.count_mult =
                     (t == 0) ? sat_mul_u32(spec.count_mult, cs.exact_count) : 1;
                  cont.tie_mult =
                     (t == 0) ? mul_tie_cnt(spec.tie_mult, cs.min_yield_count) : 1;
                  BaseCallTrieHooks cont_hooks(ws, cont, se);
                  if (wc == WC_SUBCALL_T) {
                     walk_after_subcall_T(
                        ws, trie, e.child, ep + 1, opts,
                        used_silent, sub_ranks, cont_hooks);
                  }
                  else {
                     walk_trie_with_hooks(
                        ws, trie, e.child, ep + 1, opts,
                        used_silent, 0, false, sub_ranks, cont_hooks);
                  }
               }
            }
            else if (ep == ws.user_len && !ws.showing) {
               // When Space is pressed right after a complete inner call,
               // allow a space before ']' or ';' rather than forcing ']'.
               bool wait_sp = ws.for_space && (ep == io.end_pos);
               std::string ext;
               if (!wait_sp) {
                  std::string tlcp =
                     compute_total_lcp(trie, e.child, used_silent, spec.menu_mask);
                  ext = "]";
                  ext += (wc == WC_SUBCALL_T)
                         ? common_prefix(" er's" + tlcp, tlcp)
                         : tlcp;
               }
               bool rep_ind = false;
               uint32_t rep = rep_subcall_ast(
                  trie, cns, opts, wc, cs.primary_ast, rep_ind);
               uint32_t cnt = sat_mul_u32(
                  spec.count_mult, sat_mul_u32(cs.exact_count, cns.total_count()));
               if (wait_sp && cnt < 2) cnt = 2;
               uint8_t y = add_yield(
                  spec.yield_add,
                  add_yield(cs.exact_min_yield, cns.min_yield() * spec.yield_scale));
               ChannelKind base_ch =
                  used_silent ? CH_SILENT : spec.channel_mode;
               ChannelKind tgt_ch =
                  combine_channel_silent_first(base_ch, cch);
               ext_record_proper(
                  ws, se.ext[tgt_ch], cnt, y,
                  mul_tie_cnt(spec.tie_mult,
                              mul_tie_cnt(cs.min_yield_count,
                                          cns.min_yield_count())),
                  rep, rep_ind, ext, wait_sp || cns.space_ok,
                  !wait_sp && (wc != WC_SUBCALL_T) && cns.ends_at_leaf);
            }
         }
      }

      if (ws.showing) {
         handle_bracketed_subcall_showing(
            trie, e, opts, used_silent, sub_ranks, cns, inner);
         return;
      }

      bool has_exact_here = inner.has_outcome_at(ws.user_len);
      for (ChannelKind cch : kAllChannels) {
         const ChartExtAgg &ie = inner.ext[cch];
         if (ie.proper_count == 0) continue;
         std::string ext = ie.proper_lcp;
         bool out_leaf = false;
         if (!has_exact_here && ie.exact_count == 0 && ie.ends_at_leaf) {
            std::string tlcp =
               compute_total_lcp(trie, e.child, used_silent, spec.menu_mask);
            ext += "]";
            if (wc == WC_SUBCALL_T) {
               ext += common_prefix(" er's" + tlcp, tlcp);
            }
            else {
               ext += tlcp;
               out_leaf = cns.ends_at_leaf;
            }
         }
         bool rep_ind = false;
         uint32_t rep = rep_subcall_ast(trie, cns, opts, wc, ie.rep_ast(), rep_ind);
         uint32_t cnt = sat_mul_u32(
            spec.count_mult, sat_mul_u32(ie.proper_count, cns.total_count()));
         uint8_t y = add_yield(
            spec.yield_add,
            add_yield(ie.best_partial_yield, cns.min_yield() * spec.yield_scale));
         ChannelKind base_ch = used_silent ? CH_SILENT : spec.channel_mode;
         ChannelKind tgt_ch = combine_channel_silent_first(base_ch, cch);
         ext_record_proper(
            ws, se.ext[tgt_ch], cnt, y,
            mul_tie_cnt(spec.tie_mult,
                        mul_tie_cnt(ie.best_partial_yield_count,
                                    cns.min_yield_count())),
            rep, rep_ind, ext,
            (in_p == ws.user_len && ext.empty()) || ie.space_ok, out_leaf);
      }
   }

   void handle_unbracketed_trailing(
      const PrefixTrie &trie,
      const TrieEdge &e,
      int pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks)
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &cn = trie.node(e.child);
      WildcardKind wc = e.wc;
      uint32_t cnex = cn.num_exact_items;
      const CompiledItem *rep_it = nullptr;
      uint32_t match_cnt = 0;
      for (uint32_t i = 0; i < cnex; i++) {
         const CompiledItem &it = trie.item(cn.exact_item_idx(p, i));
         if (!used_silent && it.is_alias) continue;
         if (spec.menu_mask != 0 && (it.menu_mask & spec.menu_mask) == 0) continue;
         match_cnt++;
         if (!rep_it || it.init_yield < rep_it->init_yield ||
             (it.init_yield == rep_it->init_yield &&
              it.rank_key > rep_it->rank_key)) {
            rep_it = &it;
         }
      }

      const SpanEntry &sub_ce = eval_span(ws, NT_CALL_EXPR, pos);
      for (const SpanOutcome &so : sub_ce.outcomes) {
         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = so.ch[cch];
            if (!cs.has_best()) continue;
            for (uint32_t i = 0; i < cnex; i++) {
               const CompiledItem &it = trie.item(cn.exact_item_idx(p, i));
               if (spec.menu_mask != 0 && (it.menu_mask & spec.menu_mask) == 0)
                  continue;
               ChannelKind out_ch = combine_new_syntax_channel(
                  (used_silent || it.is_alias) ? CH_SILENT : spec.channel_mode,
                  cch);
               uint8_t y = add_yield(
                  add_yield(spec.yield_add, UNBRACKETED_SUBCALL_PENALTY),
                  add_yield(it.init_yield * spec.yield_scale, cs.exact_min_yield));
               SpanChannelSummary merged_cs;
               merged_cs.clear();
               for (uint8_t t = 0; t < cs.num_ties && t < MAX_EXACT_TIES; t++) {
                  uint32_t ast =
                     build_subcall_ast(it, opts, wc, cs.tie_asts[t]);
                  ws.set_ast_span(ast, TextSpan::from(spec.start_pos, so.end_pos));
                  SpanChannelSummary one = single_summary(
                     ast, y, true, it.indent || cs.indent);
                  merge_span_summary(ws, merged_cs, one);
               }
               merged_cs.exact_count = sat_mul_u32(spec.count_mult, cs.exact_count);
               merged_cs.min_yield_count = mul_tie_cnt(
                  spec.tie_mult,
                  std::max(merged_cs.min_yield_count, cs.min_yield_count));
               if (!ws.showing && so.end_pos == ws.user_len) {
                  ext_record_exact_summary(ws, se.ext[out_ch], merged_cs);
               }
               add_completed_outcome(
                  ws, se.outcomes, out_ch, so.end_pos, false, merged_cs);
            }
         }
      }

      if (ws.showing) {
         sub_ce.shows.for_each([&](const ShowChartItem &isc, bool) {
            if (!isc.ends_at_call && !isc.is_parse_direct) return;
            for (uint32_t i = 0; i < cnex; i++) {
               const CompiledItem &it = trie.item(cn.exact_item_idx(p, i));
               if (spec.menu_mask != 0 && (it.menu_mask & spec.menu_mask) == 0)
                  continue;
               ShowChartItem out_sc = isc;
               wrap_show_sort_key(out_sc, it.rank_key, &sub_ranks);
               out_sc.indent = it.indent || isc.indent;
               out_sc.is_alias = true;
               out_sc.from_call = true;
               out_sc.ast_idx = build_subcall_ast(it, opts, wc, isc.ast_idx);
               if (isc.full_ext.empty()) {
                  ws.set_ast_span(
                     out_sc.ast_idx, TextSpan::from(spec.start_pos, ws.user_len));
               }
               se.shows.push(out_sc, true);
            }
         });
         return;
      }

      if (!rep_it) return;
      ChannelKind base_out_ch = combine_new_syntax_channel(
         used_silent ? CH_SILENT : spec.channel_mode, CH_CANON);
      for_each_collapsed_child_ext(
         ws, sub_ce, base_out_ch,
         [&](const ChartExtAgg &ce, ChannelKind out_ch) {
            if (ce.space_ok) se.ext[out_ch].space_ok = true;
            if (ce.proper_count == 0) return;
            uint32_t rep =
               (ce.rep_ast() != NO_AST)
               ? build_subcall_ast(*rep_it, opts, wc, ce.rep_ast())
               : NO_AST;
            uint8_t y = add_yield(
               add_yield(spec.yield_add, UNBRACKETED_SUBCALL_PENALTY),
               add_yield(rep_it->init_yield * spec.yield_scale,
                         ce.best_partial_yield));
            ext_record_proper(
               ws, se.ext[out_ch],
               sat_mul_u32(
                  spec.count_mult, sat_mul_u32(match_cnt, ce.proper_count)),
               y, mul_tie_cnt(spec.tie_mult, ce.best_partial_yield_count), rep,
               rep_it->indent, ce.proper_lcp, ce.space_ok, false);
         });
   }

   void handle_unbracketed_infix(
      const PrefixTrie &trie,
      const TrieEdge &e,
      int pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const NodeSummary &cns)
   {
      WildcardKind wc = e.wc;
      const SpanEntry &sub_sc = eval_span(ws, NT_SIMPLE_CALL, pos);

      for (const SpanOutcome &so : sub_sc.outcomes) {
         if (so.end_pos == ws.user_len) {
            if (ws.showing) {
               ShowLists tail_shows;
               RankVec empty_sr;
               collect_showing_subtree(
                  ws, trie, e.child, opts, used_silent, empty_sr, "",
                  false, false, tail_shows, spec.menu_mask, true);
               tail_shows.for_each([&](const ShowChartItem &tsc, bool) {
                  if (tsc.full_ext.empty()) return;
                  for (ChannelKind cch : kAllChannels) {
                     const SpanChannelSummary &cs = so.ch[cch];
                     if (!cs.has_best()) continue;
                     ShowChartItem out_sc = tsc;
                     uint32_t nns =
                        (wc == WC_SUBCALL_m) ? spec.next_sub_ast : cs.primary_ast;
                     uint32_t nss =
                        (wc == WC_SUBCALL_m) ? cs.primary_ast : spec.sec_sub_ast;
                     out_sc.ast_idx = clone_ast_subtree_with_leaf_sec(
                        ws, out_sc.ast_idx, nns, nss, false);
                     out_sc.is_alias = true;
                     out_sc.from_call = true;
                     se.shows.push(out_sc, true);
                  }
               });
               continue;
            }
            uint16_t bp =
               (cns.best_partial_idx != NO_ITEM_IDX)
               ? cns.best_partial_idx
               : cns.best_overall_idx;
            if (cns.proper_count > 0 && bp != NO_ITEM_IDX) {
               const CompiledItem &ri = trie.item(bp);
               std::string plcp =
                  compute_proper_lcp(trie, e.child, used_silent, spec.menu_mask);
               for (ChannelKind cch : kAllChannels) {
                  const SpanChannelSummary &cs = so.ch[cch];
                  if (!cs.has_best()) continue;
                  ChannelKind out_ch = combine_new_syntax_channel(
                     used_silent ? CH_SILENT : spec.channel_mode, cch);
                  uint32_t rep =
                     build_subcall_ast(ri, opts, wc, cs.primary_ast);
                  uint8_t y = add_yield(
                     add_yield(spec.yield_add, UNBRACKETED_SUBCALL_PENALTY),
                     add_yield(
                        cs.exact_min_yield,
                        cns.proper_min_yield * spec.yield_scale));
                  uint32_t cnt = sat_mul_u32(
                     spec.count_mult,
                     sat_mul_u32(cs.exact_count, cns.proper_count));
                  uint8_t y_cnt = mul_tie_cnt(
                     spec.tie_mult,
                     mul_tie_cnt(cs.min_yield_count,
                                 cns.proper_min_yield_count));
                  ext_record_proper(
                     ws, se.ext[out_ch], cnt, y, y_cnt, rep,
                     ri.indent || cs.indent, plcp, cns.space_ok, false);
               }
            }
            continue;
         }
         if (so.end_pos > ws.user_len) continue;
         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = so.ch[cch];
            if (!cs.has_best()) continue;
            ChannelKind out_ch = combine_new_syntax_channel(
               used_silent ? CH_SILENT : spec.channel_mode, cch);
            for (uint8_t t = 0; t < cs.num_ties && t < MAX_EXACT_TIES; t++) {
               uint32_t sub_ast = cs.tie_asts[t];
               CallEmitSpec inf = spec;
               inf.yield_add = add_yield(
                  add_yield(spec.yield_add, UNBRACKETED_SUBCALL_PENALTY),
                  cs.exact_min_yield);
               inf.next_sub_ast =
                  (wc == WC_SUBCALL_m) ? spec.next_sub_ast : sub_ast;
               inf.sec_sub_ast =
                  (wc == WC_SUBCALL_m) ? sub_ast : spec.sec_sub_ast;
               inf.uses_new_syntax = true;
               inf.force_show_silent = true;
               inf.channel_mode = out_ch;
               inf.count_mult =
                  (t == 0) ? sat_mul_u32(spec.count_mult, cs.exact_count) : 1;
               inf.tie_mult =
                  (t == 0) ? mul_tie_cnt(spec.tie_mult, cs.min_yield_count) : 1;
               BaseCallTrieHooks inf_hooks(ws, inf, se);
               walk_trie_with_hooks(
                  ws, trie, e.child, so.end_pos, opts,
                  used_silent, 0, false, sub_ranks, inf_hooks);
            }
         }
      }

      if (ws.showing) {
         emit_spliced_subcall_shows(
            trie, e, opts, used_silent, sub_ranks, cns, sub_sc.shows,
            "", true, true);
         return;
      }

      if (cns.total_count() > 0) {
         ChannelKind base_out_ch = combine_new_syntax_channel(
            used_silent ? CH_SILENT : spec.channel_mode, CH_CANON);
         for_each_collapsed_child_ext(
            ws, sub_sc, base_out_ch,
            [&](const ChartExtAgg &ce, ChannelKind out_ch) {
               if (ce.proper_count == 0) return;
               std::string ext = ce.proper_lcp;
               if (ce.ends_at_leaf) {
                  ext += compute_total_lcp(
                     trie, e.child, used_silent, spec.menu_mask);
               }
               bool rep_ind = false;
               uint32_t rep =
                  (ce.rep_ast() != NO_AST)
                  ? rep_subcall_ast(trie, cns, opts, wc, ce.rep_ast(), rep_ind)
                  : NO_AST;
               uint8_t y = add_yield(
                  add_yield(spec.yield_add, UNBRACKETED_SUBCALL_PENALTY),
                  add_yield(ce.best_partial_yield,
                            cns.min_yield() * spec.yield_scale));
               ext_record_proper(
                  ws, se.ext[out_ch],
                  sat_mul_u32(spec.count_mult,
                              sat_mul_u32(ce.proper_count, cns.total_count())),
                  y,
                  mul_tie_cnt(spec.tie_mult,
                              mul_tie_cnt(ce.best_partial_yield_count,
                                          cns.min_yield_count())),
                  rep, rep_ind, ext, ce.space_ok, false);
            });
      }
   }

   void on_subcall(
      const PrefixTrie &trie,
      const TrieEdge &e,
      uint32_t parent_node_idx,
      int pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks) override
   {
      const TrieNode &cn = trie.node(e.child);
      NodeSummary cns =
         get_node_summary(trie, e.child, used_silent, spec.menu_mask, true);

      if (ws.user[pos] == '[') {
         handle_bracketed_subcall(trie, e, pos, opts, used_silent, sub_ranks, cns);
         return;
      }

      // Unbracketed subcall (#91 trailing CallExpr / #159 #4 infix SimpleCall)
      if (ws.user[pos] != '<' && parent_node_idx != 0) {
         if (e.wc != WC_SUBCALL_0 && e.wc != WC_SUBCALL_m) return;
         if (cn.num_exact_items > 0) {
            handle_unbracketed_trailing(
               trie, e, pos, opts, used_silent, sub_ranks);
         }
         if (cn.total_edges() > 0) {
            handle_unbracketed_infix(
               trie, e, pos, opts, used_silent, sub_ranks, cns);
         }
      }
   }
};

// "?" listing entry for a completed construct ("twice", groups, ...).
void push_call_show(
   SpanEntry &se,
   RankKey rank,
   uint32_t ast,
   bool indent,
   bool silent,
   const std::string &ext = "")
{
   ShowChartItem sc;
   sc.sort_key.push_back(rank.base());
   sc.indent = indent;
   sc.is_alias = silent;
   sc.ends_at_call = true;
   sc.from_call = true;
   sc.ast_idx = ast;
   sc.full_ext = ext;
   se.shows.push(sc, silent);
}

// Incomplete items reachable from a trie node (used by repeat/connector/prefix tries).
struct NodePartial {
   const CompiledItem *item;   // representative item
   uint32_t count;
   uint8_t min_yield;
   uint8_t y_count;
   std::string ext;
   bool space_ok;
   bool ends_at_leaf;
};

bool describe_node_partial(
   const PrefixTrie &trie,
   uint32_t node_idx,
   bool used_silent,
   const std::string &prefix,
   bool proper_only,
   bool append_lcp,
   uint32_t cnt_mul,
   NodePartial &out)
{
   const TrieNode &u = trie.node(node_idx);
   const NodeSummary &ns = used_silent ? u.all_sum(trie.pool()) : u.canon;
   out.count = sat_mul_u32(cnt_mul, proper_only ? ns.proper_count : ns.total_count());
   uint16_t idx = proper_only ? ns.best_partial_idx : ns.best_overall_idx;
   if (out.count == 0 || idx == NO_ITEM_IDX) return false;
   out.item = &trie.item(idx);
   out.min_yield = proper_only ? ns.proper_min_yield : ns.min_yield();
   out.y_count = proper_only ? ns.proper_min_yield_count : ns.min_yield_count();
   out.ext = prefix;
   if (append_lcp) {
      out.ext += proper_only ? compute_proper_lcp(trie, node_idx, used_silent)
                             : compute_total_lcp(trie, node_idx, used_silent);
   }
   out.space_ok = (!prefix.empty())
                  ? (prefix[0] == ' ' || prefix[0] == '-')
                  : ((!out.ext.empty() && out.ext[0] == ' ') ||
                     (out.ext.empty() && ns.space_ok));
   out.ends_at_leaf =
      append_lcp &&
      (proper_only ? (ns.exact_count == 0 && ns.ends_at_leaf) : ns.ends_at_leaf);
   return true;
}

struct SimpleTrieHooks : public TrieCursorHooks {
   ChartWorkspace &ws;

   explicit SimpleTrieHooks(ChartWorkspace &w) : ws(w) {}

   virtual bool allow_exact_at_end() const { return true; }
   virtual bool collect_shows_on_partial() const { return true; }

   virtual void on_exact_item(
      const CompiledItem &,
      int,
      const call_conc_option_state &,
      bool,
      bool)
   {}

   virtual void on_partial_shows(
      const ShowLists &,
      const call_conc_option_state &)
   {}

   virtual void on_node_partial(
      const NodePartial &,
      const call_conc_option_state &,
      bool) = 0;

   void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const std::string &prefix_ext) override
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      uint32_t nex = u.num_exact_items;
      bool exact_node = allow_exact_at_end() && prefix_ext.empty() && nex > 0;
      if (exact_node) {
         for (uint32_t i = 0; i < nex; i++) {
            on_exact_item(
               trie.item(u.exact_item_idx(p, i)), ws.user_len, opts,
               used_silent, true);
         }
      }

      if (ws.showing) {
         if (collect_shows_on_partial()) {
            ShowLists local_shows;
            collect_showing_subtree(
               ws, trie, node_idx, opts, used_silent, sub_ranks, prefix_ext,
               false, false, local_shows);
            on_partial_shows(local_shows, opts);
         }
         return;
      }

      bool had_canon_space = false;
      NodePartial np;
      if (describe_node_partial(
             trie, node_idx, used_silent, prefix_ext, exact_node, true, 1,
             np)) {
         had_canon_space = np.space_ok;
         on_node_partial(np, opts, used_silent);
      }
      if (!used_silent && ws.for_space && prefix_ext.empty() &&
          !had_canon_space && u.all_sum(p).space_ok) {
         NodePartial snp;
         if (describe_node_partial(
                trie, node_idx, true, prefix_ext, exact_node, true, 1, snp) &&
             snp.space_ok) {
            on_node_partial(snp, opts, true);
         }
      }
   }

   void on_exact_before_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &) override
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      uint32_t nex = u.num_exact_items;
      for (uint32_t i = 0; i < nex; i++) {
         on_exact_item(
            trie.item(u.exact_item_idx(p, i)), end_pos, opts, used_silent,
            false);
      }
   }

   void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) override
   {
      if (ws.showing) {
         if (collect_shows_on_partial()) {
            ShowLists local_shows;
            collect_showing_subtree(
               ws, trie, e.child, next_opts, sp.used_silent, next_ranks,
               sp.partial_ext, false, false, local_shows);
            on_partial_shows(local_shows, next_opts);
         }
         return;
      }

      NodePartial np;
      if (describe_node_partial(
             trie, e.child, sp.used_silent, sp.partial_ext, false,
             sp.ends_at_leaf, sp.proper_count, np)) {
         np.space_ok = sp.space_ok;
         on_node_partial(np, next_opts, sp.used_silent);
      }
   }
};

struct PostfixRepeatHooks : public SimpleTrieHooks {
   int start_pos;
   const SpanOutcome &base_outcome;
   SpanEntry &se;
   std::vector<SpanOutcome> &extra_outcomes;

   PostfixRepeatHooks(
      ChartWorkspace &w,
      int sp,
      const SpanOutcome &o,
      SpanEntry &out,
      std::vector<SpanOutcome> &extra) :
      SimpleTrieHooks(w),
      start_pos(sp),
      base_outcome(o),
      se(out),
      extra_outcomes(extra)
   {}

   void on_exact_item(
      const CompiledItem &it,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      bool at_end) override
   {
      bool record_ext = at_end && !ws.showing;
      for (ChannelKind cch : kAllChannels) {
         const SpanChannelSummary &cs = base_outcome.ch[cch];
         if (!cs.has_best()) continue;
         ChannelKind out_ch = combine_new_syntax_channel(
            (used_silent || it.is_alias) ? CH_SILENT : CH_CANON, cch);
         uint8_t y = add_yield(cs.exact_min_yield, it.init_yield);
         SpanChannelSummary ns = wrap_summary(
            ws, it.concept_ptr, opts, it.rank_key, cs, y, cs.indent, true,
            TextSpan::from(start_pos, end_pos), true);
         add_completed_outcome(ws, extra_outcomes, out_ch, end_pos, false, ns);
         if (record_ext) {
            ext_record_exact_summary(ws, se.ext[out_ch], ns);
         }
      }
   }

   void on_partial_shows(
      const ShowLists &local_shows,
      const call_conc_option_state &) override
   {
      local_shows.for_each([&](const ShowChartItem &src, bool) {
         bool is_exact = src.full_ext.empty();
         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = base_outcome.ch[cch];
            if (!cs.has_best()) continue;
            for (uint8_t t = 0; t < cs.num_ties && t < MAX_EXACT_TIES; t++) {
               ShowChartItem sc = src;
               sc.ast_idx = clone_ast_subtree_with_leaf_sec(
                  ws, src.ast_idx, cs.tie_asts[t], NO_AST, false);
               ws.ast_nodes[sc.ast_idx].is_postfix_concept = true;
               if (is_exact) {
                  ws.set_ast_span(
                     sc.ast_idx, TextSpan::from(start_pos, ws.user_len));
               }
               sc.indent = cs.indent;
               sc.ends_at_call = true;
               sc.from_call = true;
               sc.is_alias = true;
               se.shows.push(sc, true);
            }
         }
      });
   }

   void on_node_partial(
      const NodePartial &np,
      const call_conc_option_state &opts,
      bool used_silent) override
   {
      for (ChannelKind cch : kAllChannels) {
         const SpanChannelSummary &cs = base_outcome.ch[cch];
         if (!cs.has_best()) continue;
         ChannelKind out_ch = combine_new_syntax_channel(
            used_silent ? CH_SILENT : CH_CANON, cch);
         uint32_t wrapped = ws.make_wrap(
            np.item->concept_ptr, opts, cs.primary_ast, NO_AST, cs.indent,
            np.item->rank_key, TextSpan(), false, true);
         uint8_t y = add_yield(cs.exact_min_yield, np.min_yield);
         ext_record_proper(
            ws, se.ext[out_ch], np.count, y, np.y_count,
            wrapped, cs.indent, np.ext, np.space_ok, np.ends_at_leaf);
      }
   }
};

void apply_postfix_repeat(ChartWorkspace &ws, int start, SpanEntry &se)
{
   const PrefixTrie &trie = ws.bank->postfix_repeat_trie;
   if (!trie.pools || se.outcomes.empty()) return;

   const NodeSummary &rns = trie.node(0).canon;
   if (rns.proper_count == 0 || rns.best_overall_idx == NO_ITEM_IDX) return;
   const CompiledItem &rep_it = trie.item(rns.best_overall_idx);

   call_conc_option_state empty_opts = empty_call_opts();
   std::vector<SpanOutcome> extra_outcomes;

   for (const SpanOutcome &o : se.outcomes) {
      int p = o.end_pos;
      if (p <= start) continue;

      int next_p = p;
      bool used_comma = false;
      bool ended_comma = false;
      if (p < ws.user_len &&
          (!match_word_sep_at(ws.user, p, ws.user_len, next_p, used_comma,
                              ended_comma) ||
           ended_comma)) {
         continue;
      }

      if (next_p == ws.user_len) {
         // Input ends right after the call (or its separator): allow a
         // trailing space / postfix repeat without listing them on '?'.
         if (ws.showing) continue;
         std::string rem = (p == ws.user_len) ? std::string(" ") : std::string();
         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = o.ch[cch];
            if (!cs.has_best()) continue;
            uint32_t wrapped = ws.make_wrap(
               rep_it.concept_ptr, empty_opts, cs.primary_ast, NO_AST, cs.indent,
               rep_it.rank_key, TextSpan(), false, true);
            uint8_t y = add_yield(cs.exact_min_yield, rns.min_yield());
            ext_record_proper(
               ws, se.ext[CH_SILENT], rns.proper_count, y,
               rns.min_yield_count(), wrapped, cs.indent, rem,
               p == ws.user_len, false);
         }
         continue;
      }

      PostfixRepeatHooks hooks(ws, start, o, se, extra_outcomes);
      walk_trie(ws, trie, next_p, empty_opts, hooks, used_comma);
   }

   merge_outcomes_into(ws, se.outcomes, extra_outcomes, false);
}

bool has_postfix_subcall_sep(const char *user, int start, int user_len)
{
   for (int i = start; i < user_len; i++) {
      if (user[i] == ' ' || user[i] == '-' || user[i] == ',') return true;
   }
   return false;
}

uint32_t active_call_menu_mask(const ChartWorkspace &ws, bool use_cur, bool &empty_menu)
{
   empty_menu = false;
   if (!use_cur) return 0U;
   if (ws.call_menu == call_list_none || ws.call_menu == call_list_empty) {
      empty_menu = true;
      return 0U;
   }
   if (ws.call_menu > call_list_any && ws.call_menu < call_list_extent) {
      return (1U << ws.call_menu);
   }
   return 0U;
}

// Match unbracketed leading-@0/@T calls ("circulate and roll", "swing thru
// the boat", etc.) as a postfix pass on already-parsed base outcomes so root
// WC_SUBCALL_0/WC_SUBCALL_T edges never trigger left recursion.
void apply_postfix_subcall_step(
   ChartWorkspace &ws,
   int start,
   uint32_t menu_mask,
   const std::vector<SpanOutcome> &seeds,
   SpanEntry &out_se)
{
   if (seeds.empty()) return;
   const PrefixTrie &trie = ws.bank->call_trie;
   const PoolStorage &pool = trie.pool();
   const TrieNode &root = trie.node(0);
   if (root.num_wild_edges == 0) return;

   call_conc_option_state empty_opts = empty_call_opts();
   RankVec empty_sr;

   for (const SpanOutcome &o : seeds) {
      int p = o.end_pos;
      if (p <= start || p >= ws.user_len) continue;
      char ch = ws.user[p];
      if (ch != ' ' && ch != ',' && ch != '-') continue;
      if (ws.showing && p + 1 == ws.user_len && (ch == ' ' || ch == ',')) {
         continue;
      }

      for (uint32_t wi = 0; wi < root.num_wild_edges; wi++) {
         const TrieEdge &e = root.edge(pool, root.num_char_edges + wi);
         if (e.wc != WC_SUBCALL_0 && e.wc != WC_SUBCALL_T) continue;
         if (e.wc == WC_SUBCALL_T && ch == '-') continue;
         if (menu_mask != 0 && (trie.node(e.child).all_mask & menu_mask) == 0) {
            continue;
         }

         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &cs = o.ch[cch];
            if (!cs.has_best()) continue;
            for (uint8_t t = 0; t < cs.num_ties && t < MAX_EXACT_TIES; t++) {
               CallEmitSpec ps;
               ps.yield_scale = 1;
               ps.yield_add =
                  add_yield(cs.exact_min_yield, UNBRACKETED_SUBCALL_PENALTY);
               ps.next_sub_ast = cs.tie_asts[t];
               ps.uses_new_syntax = true;
               ps.force_show_silent = true;
               ps.channel_mode = combine_new_syntax_channel(CH_CANON, cch);
               ps.count_mult = (t == 0) ? cs.exact_count : 1;
               ps.tie_mult = (t == 0) ? cs.min_yield_count : 1;
               ps.menu_mask = menu_mask;
               ps.start_pos = start;
               BaseCallTrieHooks phooks(ws, ps, out_se);
               if (e.wc == WC_SUBCALL_T) {
                  walk_after_subcall_T(
                     ws, trie, e.child, p, empty_opts, false, empty_sr, phooks);
               }
               else {
                  walk_trie_with_hooks(
                     ws, trie, e.child, p, empty_opts, false, 0, false,
                     empty_sr, phooks);
               }
            }
         }
      }
   }
}

void apply_postfix_subcalls(
   ChartWorkspace &ws,
   int start,
   uint32_t menu_mask,
   const std::vector<SpanOutcome> &initial_seeds,
   SpanEntry &dst_se)
{
   if (initial_seeds.empty() ||
       !has_postfix_subcall_sep(ws.user, start, ws.user_len)) {
      return;
   }
   SpanEntry sub_se;
   std::vector<SpanOutcome> frontier = initial_seeds;
   while (!frontier.empty()) {
      SpanEntry step;
      apply_postfix_subcall_step(ws, start, menu_mask, frontier, step);
      merge_span_entry_into(ws, sub_se, step, false);
      if (step.outcomes.empty()) break;
      frontier.swap(step.outcomes);
   }
   if (!sub_se.outcomes.empty()) {
      apply_postfix_repeat(ws, start, sub_se);
   }
   merge_span_entry_into(ws, dst_se, sub_se, false);
}

void apply_top_postfix_subcalls(
   ChartWorkspace &ws,
   int start,
   const std::vector<SpanOutcome> &seeds,
   SpanEntry &dst_se)
{
   if (seeds.empty()) return;
   bool empty_menu = false;
   uint32_t menu_mask =
      active_call_menu_mask(ws, start == 0 && ws.call_menu >= 0, empty_menu);
   if (!empty_menu) {
      apply_postfix_subcalls(ws, start, menu_mask, seeds, dst_se);
   }
}

void eval_simple_call_impl(ChartWorkspace &ws, int start, bool use_cur, SpanEntry &se)
{
   bool empty_menu = false;
   uint32_t menu_mask = active_call_menu_mask(ws, use_cur, empty_menu);
   if (empty_menu) return;

   CallEmitSpec spec;
   spec.yield_scale = use_cur ? 1 : 2;
   spec.menu_mask = menu_mask;
   spec.start_pos = start;
   BaseCallTrieHooks hooks(ws, spec, se);
   walk_trie(ws, ws.bank->call_trie, start, empty_call_opts(), hooks);

   apply_postfix_repeat(ws, start, se);

   if (has_postfix_subcall_sep(ws.user, start, ws.user_len)) {
      SpanEntry any_se;
      const std::vector<SpanOutcome> *seeds = &se.outcomes;
      if (use_cur) {
         CallEmitSpec any_spec;
         any_spec.yield_scale = 2;
         any_spec.start_pos = start;
         BaseCallTrieHooks any_hooks(ws, any_spec, any_se);
         walk_trie(ws, ws.bank->call_trie, start, empty_call_opts(), any_hooks);
         apply_postfix_repeat(ws, start, any_se);
         seeds = &any_se.outcomes;
      }
      apply_postfix_subcalls(ws, start, menu_mask, *seeds, se);
   }
}

void eval_delimited_group(
   ChartWorkspace &ws,
   int start,
   bool allow_single_bracket,
   bool apply_post_ops,
   SpanEntry &se)
{
   if (start >= ws.user_len) return;
   char open_ch = ws.user[start];
   if (open_ch != '(' && open_ch != '[') return;
   char close_ch = (open_ch == '(') ? ')' : ']';
   bool is_full_group = (open_ch == '(') || allow_single_bracket;

   int inner_start = start + 1;
   while (inner_start < ws.user_len && ws.user[inner_start] == ' ') inner_start++;

   const SpanEntry &inner = eval_span(ws, NT_CALL_SEQ, inner_start);
   std::vector<SpanOutcome> group_outcomes;

   if (ws.showing) {
      inner.shows.for_each([&](ShowChartItem sc, bool) {
         if (!is_full_group && !sc.is_bare_seq) return;
         sc.full_ext += close_ch;
         sc.is_bare_seq = false;
         sc.from_call = true;
         sc.is_alias = true;
         se.shows.push(sc, true);
      });
   }
   else {
      bool has_ex = inner.has_outcome_at(ws.user_len);
      for (ChannelKind cch : kAllChannels) {
         const ChartExtAgg &ie = inner.ext[cch];
         if (ie.total_count == 0) continue;
         ChannelKind tgt_ch =
            (open_ch == '(')
            ? cch
            : combine_new_syntax_channel(cch, CH_CANON);
         if (is_full_group && ie.space_ok) se.ext[tgt_ch].space_ok = true;
         if (ie.proper_count == 0) continue;
         bool out_leaf =
            is_full_group && !has_ex && ie.exact_count == 0 && ie.ends_at_leaf;
         std::string ext = ie.proper_lcp;
         if (out_leaf) ext += close_ch;
         uint32_t rep = ie.rep_ast();
         if (rep != NO_AST && ws.ast_nodes[rep].is_bare_seq) {
            AstNode copy = ws.ast_nodes[rep];
            copy.is_bare_seq = false;
            rep = ws.alloc_ast(copy);
         }
         ext_record_proper(
            ws, se.ext[tgt_ch], ie.proper_count, ie.best_partial_yield,
            ie.best_partial_yield_count, rep, ie.rep_indent(), ext,
            (is_full_group && inner_start == ws.user_len && ext.empty()) ||
               ie.space_ok,
            out_leaf);
      }
   }

   for (const SpanOutcome &io : inner.outcomes) {
      int q = io.end_pos;
      while (q < ws.user_len && ws.user[q] == ' ') q++;

      if (q == ws.user_len) {
         if ((is_full_group || io.is_sequential) && !ws.showing) {
            bool wait_sp = ws.for_space && (q == io.end_pos);
            for (ChannelKind cch : kAllChannels) {
               const SpanChannelSummary &cs = io.ch[cch];
               if (!cs.has_best()) continue;
               ChannelKind tgt_ch =
                  (open_ch == '(')
                  ? cch
                  : combine_new_syntax_channel(cch, CH_CANON);
               ext_record_proper(
                  ws, se.ext[tgt_ch], wait_sp ? 2 : 1, cs.exact_min_yield, 1,
                  cs.primary_ast, cs.indent,
                  wait_sp ? std::string() : std::string(1, close_ch), true,
                  !wait_sp);
            }
         }
         continue;
      }

      if (ws.user[q] != close_ch) continue;
      int after = q + 1;

      if (!is_full_group && !io.is_sequential) {
         bool has_post_op = false;
         int probe = after;
         while (probe < ws.user_len && ws.user[probe] == ' ') probe++;
         if (probe < ws.user_len &&
             (ws.user[probe] == ';' ||
              ws.user[probe] == ',' ||
              (probe > after &&
               (ascii_lower(ws.user[probe]) == 't' ||
                (ws.user[probe] >= '0' && ws.user[probe] <= '9') ||
                ws.user[probe] == '<')))) {
            has_post_op = true;
         }
         if (!has_post_op) continue;
      }

      TextSpan grp_span = TextSpan::from(start, after);
      bool out_seq = apply_post_ops && io.is_sequential;
      for (ChannelKind cch : kAllChannels) {
         const SpanChannelSummary &cs = io.ch[cch];
         if (!cs.has_best()) continue;
         ChannelKind out_ch = combine_new_syntax_channel(cch, CH_CANON);
         SpanChannelSummary gs = cs;
         gs.uses_new_syntax = true;
         for (uint8_t t = 0; t < gs.num_ties; t++) {
            AstNode copy = ws.ast_nodes[gs.tie_asts[t]];
            copy.span = grp_span;
            copy.is_bare_seq = false;
            gs.tie_asts[t] = ws.alloc_ast(copy);
         }
         gs.primary_ast = gs.tie_asts[0];
         add_completed_outcome(
            ws, apply_post_ops ? group_outcomes : se.outcomes,
            out_ch, after, out_seq, gs);
         if (after == ws.user_len) {
            if (ws.showing) {
               if (is_full_group || io.is_sequential) {
                  for (uint8_t t = 0; t < gs.num_ties; t++) {
                     uint32_t ast = gs.tie_asts[t];
                     push_call_show(
                        se, ws.ast_nodes[ast].rank_key, ast, gs.indent, true);
                  }
               }
            }
            else {
               ext_record_exact_summary(ws, se.ext[out_ch], gs);
            }
         }
      }
   }

   if (apply_post_ops && !group_outcomes.empty()) {
      SpanEntry tmp;
      tmp.outcomes.swap(group_outcomes);
      apply_postfix_repeat(ws, start, tmp);
      if (open_ch == '(') {
         apply_top_postfix_subcalls(ws, start, tmp.outcomes, tmp);
      }
      merge_span_entry_into(ws, se, tmp, false);
   }
}

void eval_paren_group(ChartWorkspace &ws, int start, SpanEntry &se)
{
   eval_delimited_group(ws, start, false, true, se);
}

// Evaluate an arm of an inline two-call concept: NT_CALL_EXPR plus optional
// '[' NT_CALL_SEQ ']' (including single-call bracketed arms like
// "interlace [swing thru] with [circulate]").
void eval_two_call_arm(
   ChartWorkspace &ws,
   int pos,
   SpanEntry &arm)
{
   const SpanEntry &ce = eval_span(ws, NT_CALL_EXPR, pos);
   merge_span_entry_into(ws, arm, ce, false);

   if (pos < ws.user_len && ws.user[pos] == '[') {
      eval_delimited_group(ws, pos, true, false, arm);
   }
}

void push_two_call_conn_show(
   ChartWorkspace &ws,
   const concept_descriptor *cptr,
   const call_conc_option_state &conc_opts,
   RankKey conc_rank,
   const SpanChannelSummary &c1,
   const std::string &ext_prefix,
   SpanEntry &se)
{
   for (uint8_t t = 0; t < c1.num_ties && t < MAX_EXACT_TIES; t++) {
      ShowChartItem sc;
      sc.sort_key.push_back(conc_rank.base());
      sc.ast_idx = ws.make_wrap(
         cptr, conc_opts, c1.tie_asts[t], NO_AST, c1.indent, conc_rank);
      sc.indent = c1.indent;
      sc.is_alias = true;
      sc.from_call = true;
      sc.ends_at_call = true;
      sc.full_ext = ext_prefix + "<ANYTHING>";
      se.shows.push(sc, true);
   }
}

void combine_two_call_arms(
   ChartWorkspace &ws,
   const concept_descriptor *cptr,
   const call_conc_option_state &conc_opts,
   RankKey conc_rank,
   uint8_t base_yield,
   ChannelKind mid_ch,
   const SpanChannelSummary &c1,
   int start_pos,
   int c2_start,
   SpanEntry &se)
{
   SpanEntry arm2;
   eval_two_call_arm(ws, c2_start, arm2);

   for (const SpanOutcome &o : arm2.outcomes) {
      for (ChannelKind cch : kAllChannels) {
         const SpanChannelSummary &c2 = o.ch[cch];
         if (!c2.has_best()) continue;
         ChannelKind out_ch = combine_new_syntax_channel(mid_ch, cch);
         SpanChannelSummary ns = pair_summary(
            ws, cptr, conc_opts, conc_rank, c1, c2, base_yield,
            TextSpan::from(start_pos, o.end_pos));
         add_completed_outcome(ws, se.outcomes, out_ch, o.end_pos, false, ns);
         if (o.end_pos == ws.user_len && !ws.showing) {
            ext_record_exact_summary(ws, se.ext[out_ch], ns);
         }
      }
   }

   if (ws.showing) {
      arm2.shows.for_each([&](const ShowChartItem &sc2, bool) {
         if (!sc2.ends_at_call && !sc2.is_parse_direct) return;
         for (uint8_t t = 0; t < c1.num_ties && t < MAX_EXACT_TIES; t++) {
            ShowChartItem out_sc = sc2;
            TextSpan sp = sc2.full_ext.empty()
                          ? TextSpan::from(start_pos, ws.user_len)
                          : TextSpan();
            out_sc.ast_idx = ws.make_wrap(
               cptr, conc_opts, c1.tie_asts[t], sc2.ast_idx,
               c1.indent || sc2.indent, conc_rank, sp);
            out_sc.indent = c1.indent || sc2.indent;
            out_sc.is_alias = true;
            out_sc.from_call = true;
            se.shows.push(out_sc, true);
         }
      });
      return;
   }

   ChannelKind base_out_ch = combine_new_syntax_channel(mid_ch, CH_CANON);
   for_each_collapsed_child_ext(
      ws, arm2, base_out_ch,
      [&](const ChartExtAgg &ce, ChannelKind out_ch) {
         ChartExtAgg &tgt = se.ext[out_ch];
         if (ce.space_ok) tgt.space_ok = true;
         if (ce.proper_count == 0) return;
         uint32_t rep =
            (ce.rep_ast() != NO_AST)
            ? ws.make_wrap(cptr, conc_opts, c1.primary_ast, ce.rep_ast(),
                           c1.indent, conc_rank)
            : NO_AST;
         ext_record_proper(
            ws, tgt, sat_mul_u32(c1.exact_count, ce.proper_count),
            add_yield(base_yield,
                      add_yield(c1.exact_min_yield, ce.best_partial_yield)),
            ce.best_partial_yield_count, rep, c1.indent, ce.proper_lcp,
            ce.space_ok, ce.exact_count == 0 && ce.ends_at_leaf);
      });
}

struct GroupConnHooks : public SimpleTrieHooks {
   int start_pos;
   const SpanChannelSummary &c1;
   ChannelKind prefix_ch;
   SpanEntry &se;

   GroupConnHooks(
      ChartWorkspace &w,
      int sp,
      const SpanChannelSummary &s1,
      ChannelKind pch,
      SpanEntry &out) :
      SimpleTrieHooks(w), start_pos(sp), c1(s1), prefix_ch(pch), se(out)
   {}

   void on_exact_item(
      const CompiledItem &it,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      bool) override
   {
      ChannelKind ch = combine_new_syntax_channel(
         (used_silent || it.is_alias) ? CH_SILENT : CH_CANON, prefix_ch);
      combine_two_call_arms(
         ws, it.concept_ptr, opts, it.rank_key, it.init_yield, ch, c1,
         start_pos, end_pos, se);
   }

   void on_partial_shows(
      const ShowLists &local_shows,
      const call_conc_option_state &opts) override
   {
      for (const ShowChartItem &src : local_shows.canon) {
         if (src.full_ext.empty()) continue;
         push_two_call_conn_show(
            ws, ws.ast_nodes[src.ast_idx].concept_ptr, opts,
            ws.ast_nodes[src.ast_idx].rank_key, c1, src.full_ext, se);
      }
   }

   void on_node_partial(
      const NodePartial &np,
      const call_conc_option_state &opts,
      bool used_silent) override
   {
      uint32_t rep = ws.make_wrap(
         np.item->concept_ptr, opts, c1.primary_ast, NO_AST,
         c1.indent, np.item->rank_key);
      ChannelKind tgt_ch = combine_new_syntax_channel(
         used_silent ? CH_SILENT : CH_CANON, prefix_ch);
      ext_record_proper(
         ws, se.ext[tgt_ch], np.count,
         add_yield(np.item->init_yield, c1.exact_min_yield), np.y_count,
         rep, c1.indent, np.ext, np.space_ok, false);
   }
};

void match_while_the_opp(
   ChartWorkspace &ws,
   const TwoCallSpec &spec,
   const call_conc_option_state &prefix_opts,
   ChannelKind mid_ch,
   const SpanChannelSummary &c1,
   int start_pos,
   int conn_pos,
   SpanEntry &se)
{
   selector_kind sel1 = spec.has_fixed_sel1 ? spec.fixed_sel1 : prefix_opts.who.who[0];
   bool silent_until_word = !spec.is_committed_prefix;

   auto add_conn_partial = [&](ChannelKind ch, const std::string &ext,
                               bool sp_ok, bool typed_word) {
      if (ws.showing) {
         if (typed_word || spec.is_committed_prefix) {
            push_two_call_conn_show(
               ws, spec.concept_ptr, prefix_opts, spec.conc_rank_key,
               c1, ext, se);
         }
         return;
      }
      ChannelKind out_ch =
         (ch == CH_SILENT || (silent_until_word && !typed_word))
         ? CH_SILENT : CH_UNBRACK;
      uint32_t rep = ws.make_wrap(
         spec.concept_ptr, prefix_opts, c1.primary_ast, NO_AST,
         c1.indent, spec.conc_rank_key);
      ext_record_proper(
         ws, se.ext[out_ch], 1, add_yield(spec.base_yield, c1.exact_min_yield),
         1, rep, c1.indent, ext, sp_ok, false);
   };

   if (conn_pos == ws.user_len) {
      add_conn_partial(mid_ch, " while the ", true, false);
      return;
   }

   const char *tail = spec.concentric ? " concentric " : " ";
   auto match_tail = [&](int ep, ChannelKind sch) {
      if (ep == ws.user_len) {
         add_conn_partial(sch, std::string(tail), true, true);
         return;
      }
      int p_after_tail = -1;
      std::string rem_tail;
      if (!match_literal_ci(
             ws.user, ep, ws.user_len, tail, p_after_tail, rem_tail)) {
         return;
      }
      if (!rem_tail.empty()) {
         add_conn_partial(sch, rem_tail, rem_tail[0] == ' ', true);
      }
      else {
         combine_two_call_arms(
            ws, spec.concept_ptr, prefix_opts, spec.conc_rank_key,
            spec.base_yield, sch, c1, start_pos, p_after_tail, se);
      }
   };

   static const char *const w_forms[2] = {" while the ", ", while the "};
   for (int fi = 0; fi < 2; fi++) {
      int p_after_w = -1;
      std::string rem_w;
      if (!match_literal_ci(ws.user, conn_pos, ws.user_len, w_forms[fi],
                            p_after_w, rem_w)) {
         continue;
      }
      ChannelKind wch = combine_new_syntax_channel(
         (fi == 1) ? CH_SILENT : CH_CANON, mid_ch);
      if (!rem_w.empty()) {
         bool typed_word = (fi == 1) || (p_after_w - conn_pos > 1);
         add_conn_partial(wch, rem_w, rem_w[0] == ' ', typed_word);
         continue;
      }

      auto try_opp_word = [&](const char *word) {
         int ep = -1;
         std::string rem;
         if (!match_literal_ci(
                ws.user, p_after_w, ws.user_len, word, ep, rem)) {
            return;
         }
         if (!rem.empty()) {
            std::string ext = rem + tail;
            add_conn_partial(wch, ext, ext[0] == ' ', true);
         }
         else {
            match_tail(ep, wch);
         }
      };

      try_opp_word("others");
      if (ws.bank && ws.bank->selector_list) {
         for (int si = 1; si < selector_SOME_START; si++) {
            selector_kind s2 = static_cast<selector_kind>(si);
            if (is_valid_opposite_selector(ws, sel1, s2)) {
               try_opp_word(ws.bank->selector_list[si].name);
            }
         }
      }
   }
}

void eval_two_call_conn(
   ChartWorkspace &ws,
   const TwoCallBank &bank,
   const TwoCallSpec &spec,
   const call_conc_option_state &prefix_opts,
   ChannelKind prefix_ch,
   const SpanChannelSummary &c1,
   int start_pos,
   int conn_pos,
   SpanEntry &se)
{
   if (spec.conn_kind == TCC_WHILE_THE_OPP) {
      match_while_the_opp(
         ws, spec, prefix_opts, prefix_ch, c1, start_pos, conn_pos, se);
      return;
   }

   if (spec.conn_kind == TCC_GROUP_USE ||
       spec.conn_kind == TCC_GROUP_DELAY ||
       spec.conn_kind == TCC_GROUP_INTERRUPT) {
      const PrefixTrie *ct = &bank.use_conn_trie;
      if (spec.conn_kind == TCC_GROUP_DELAY) ct = &bank.delay_conn_trie;
      else if (spec.conn_kind == TCC_GROUP_INTERRUPT) ct = &bank.interrupt_conn_trie;

      GroupConnHooks chooks(ws, start_pos, c1, prefix_ch, se);
      walk_trie(ws, *ct, conn_pos, prefix_opts, chooks);
      return;
   }

   for (const ConnLiteralAlt &alt : spec.lit_alts) {
      ChannelKind ach =
         (alt.is_silent || prefix_ch == CH_SILENT) ? CH_SILENT : prefix_ch;
      int end_c = -1;
      std::string rem_c;
      if (!match_literal_ci(ws.user, conn_pos, ws.user_len, alt.text, end_c, rem_c))
         continue;
      if (!rem_c.empty()) {
         if (ws.showing) {
            if (!alt.is_silent && (end_c > conn_pos || spec.is_committed_prefix)) {
               push_two_call_conn_show(
                  ws, spec.concept_ptr, prefix_opts, spec.conc_rank_key,
                  c1, rem_c, se);
            }
            continue;
         }
         uint32_t rep = ws.make_wrap(
            spec.concept_ptr, prefix_opts, c1.primary_ast, NO_AST,
            c1.indent, spec.conc_rank_key);
         ChannelKind tgt_ch = combine_new_syntax_channel(ach, CH_CANON);
         bool sp = (rem_c[0] == ' ');
         ext_record_proper(
            ws, se.ext[tgt_ch], 1, add_yield(spec.base_yield, c1.exact_min_yield),
            1, rep, c1.indent, rem_c, sp, false);
         continue;
      }
      combine_two_call_arms(
         ws, spec.concept_ptr, prefix_opts, spec.conc_rank_key, spec.base_yield,
         ach, c1, start_pos, end_c, se);
   }
}

struct TwoCallPrefixHooks : public SimpleTrieHooks {
   const TwoCallBank &bank;
   int start_pos;
   SpanEntry &se;

   TwoCallPrefixHooks(
      ChartWorkspace &w,
      const TwoCallBank &b,
      int sp,
      SpanEntry &out) :
      SimpleTrieHooks(w), bank(b), start_pos(sp), se(out)
   {}

   bool allow_exact_at_end() const override { return false; }
   bool collect_shows_on_partial() const override { return false; }

   // Only committed prefixes (unambiguously two-call) offer completions; use
   // NO_AST so incomplete prefixes are never accepted as complete on Enter.
   void on_node_partial(
      const NodePartial &np,
      const call_conc_option_state &,
      bool used_silent) override
   {
      if (!bank.specs[np.item->index].is_committed_prefix) return;
      ext_record_proper(
         ws, se.ext[used_silent ? CH_SILENT : CH_UNBRACK], np.count,
         np.item->init_yield, np.y_count, NO_AST, false, np.ext,
         np.space_ok, false);
   }

   void on_exact_before_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &) override
   {
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      SpanEntry c1_span;
      eval_two_call_arm(ws, end_pos, c1_span);

      uint32_t nex = u.num_exact_items;
      for (uint32_t i = 0; i < nex; i++) {
         const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
         const TwoCallSpec &spec = bank.specs[it.index];
         ChannelKind pch = (used_silent || it.is_alias) ? CH_SILENT : CH_UNBRACK;

         for (const SpanOutcome &o1 : c1_span.outcomes) {
            for (ChannelKind cch : kAllChannels) {
               if (!o1.ch[cch].has_best()) continue;
               ChannelKind mch = combine_new_syntax_channel(pch, cch);
               eval_two_call_conn(
                  ws, bank, spec, opts, mch, o1.ch[cch], start_pos, o1.end_pos, se);
            }
         }

         if (!ws.showing && spec.is_committed_prefix) {
            for_each_collapsed_child_ext(
               ws, c1_span, pch,
               [&](const ChartExtAgg &c1e, ChannelKind mch) {
                  if (c1e.proper_count == 0) return;
                  uint32_t rep =
                     (c1e.rep_ast() != NO_AST)
                     ? ws.make_wrap(spec.concept_ptr, opts, c1e.rep_ast(),
                                    NO_AST, false, spec.conc_rank_key)
                     : NO_AST;
                  ext_record_proper(
                     ws, se.ext[mch], c1e.proper_count,
                     add_yield(spec.base_yield, c1e.best_partial_yield),
                     c1e.best_partial_yield_count, rep, false,
                     c1e.proper_lcp, c1e.space_ok, false);
               });
         }
         else if (ws.showing && spec.is_committed_prefix) {
            c1_span.shows.for_each([&](const ShowChartItem &sc1, bool) {
               if (sc1.full_ext.empty()) return;
               ShowChartItem out_sc = sc1;
               out_sc.ast_idx = ws.make_wrap(
                  spec.concept_ptr, opts, sc1.ast_idx, NO_AST,
                  sc1.indent, spec.conc_rank_key);
               out_sc.is_alias = true;
               out_sc.from_call = true;
               se.shows.push(out_sc, true);
            });
         }
      }
   }
};

void eval_two_call_inline(ChartWorkspace &ws, int start, SpanEntry &se)
{
   const TwoCallBank &bank = active_two_call_bank(ws);
   TwoCallPrefixHooks hooks(ws, bank, start, se);
   walk_trie(ws, bank.prefix_trie, start, empty_call_opts(), hooks);
}

enum ConceptParseMode : uint8_t {
   CM_CALL_EXPR = 0,
   CM_STANDALONE,
   CM_WORK_ALL_TAIL
};

struct ConceptExprHooks : public TrieCursorHooks {
   ChartWorkspace &ws;
   SpanEntry &se;
   int start_pos;
   ConceptParseMode mode;

   ConceptExprHooks(
      ChartWorkspace &w,
      SpanEntry &out,
      int sp,
      ConceptParseMode m) :
      ws(w), se(out), start_pos(sp), mode(m)
   {}

   void on_pos_at_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks,
      const std::string &prefix_ext) override
   {
      if (mode == CM_WORK_ALL_TAIL) return;
      bool standalone_mode = (mode == CM_STANDALONE);
      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      uint32_t nex = u.num_exact_items;
      if (ws.showing) {
         collect_showing_subtree(
            ws, trie, node_idx, opts, used_silent, sub_ranks, prefix_ext,
            false, true, se.shows);
         if (prefix_ext.empty() && ws.user_len > start_pos) {
            ChartNT next_nt =
               standalone_mode ? NT_TOP_CONCEPT_SEQ : NT_CALL_EXPR;
            const SpanEntry *next_sp = nullptr;
            for (uint32_t i = 0; i < nex; i++) {
               const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
               if (!it.parse_direct) continue;
               if (!next_sp) next_sp = &eval_span(ws, next_nt, ws.user_len);
               ChannelKind pch =
                  (used_silent || it.is_alias) ? CH_SILENT : CH_CANON;
               ConceptWrap w{
                  it.concept_ptr, opts, it.rank_key, 1, it.indent, pch, start_pos
               };
               wrap_exts_with_concept(ws, w, *next_sp, se, " ", &sub_ranks);
            }
         }
         return;
      }

      const NodeSummary &cu = u.canon;
      const NodeSummary &au = u.all_sum(p);
      bool exact_node = (prefix_ext.empty());
      uint8_t y_add = standalone_mode ? 0 : 1;

      auto emit_proper_only = [&](const NodeSummary &cns, bool inc_alias,
                                  ChartExtAgg &tgt) {
         if (cns.proper_count == 0) return;
         uint32_t rep = NO_AST;
         bool rep_ind = false;
         uint16_t bpt = cns.best_partial_idx;
         if (bpt != NO_ITEM_IDX) {
            const CompiledItem &it = trie.item(bpt);
            rep = ws.build_item_ast(it, opts, NO_AST, NO_AST);
            rep_ind = it.indent;
         }
         ext_record_proper(
            ws, tgt, cns.proper_count, add_yield(y_add, cns.proper_min_yield),
            cns.proper_min_yield_count, rep, rep_ind,
            compute_proper_lcp(trie, node_idx, inc_alias), cns.space_ok, false);
      };

      if (standalone_mode) {
         if (exact_node) {
            for (uint32_t i = 0; i < nex; i++) {
               const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
               uint32_t ast =
                  ws.build_item_ast(it, opts, NO_AST, NO_AST);
               ChannelKind ch =
                  (used_silent || it.is_alias) ? CH_SILENT : CH_CANON;
               SpanChannelSummary s = single_summary(
                  ast, it.init_yield, false, it.indent);
               add_completed_outcome(
                  ws, se.outcomes, ch, ws.user_len, false, s);
            }
         }
         CallEmitSpec cspec;
         emit_node_summary_to_channels(
            ws, trie, node_idx, opts, used_silent, prefix_ext, cspec, se.ext);
         return;
      }

      if (!exact_node) {
         CallEmitSpec cspec;
         cspec.yield_add = 1;
         emit_node_summary_to_channels(
            ws, trie, node_idx, opts, used_silent, prefix_ext, cspec, se.ext);
         return;
      }

      if (!used_silent && cu.proper_count > 0) {
         emit_proper_only(cu, false, se.ext[CH_CANON]);
      }
      if ((used_silent || cu.total_count() == 0) && au.proper_count > 0) {
         emit_proper_only(au, true, se.ext[CH_SILENT]);
      }

      bool emitted_ch[CH_COUNT] = {};
      for (uint32_t i = 0; i < nex; i++) {
         const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
         if (!it.parse_direct) continue;
         ChannelKind ch = (used_silent || it.is_alias) ? CH_SILENT : CH_CANON;
         if (emitted_ch[ch]) continue;
         if (!emit_post_concept_space(it, opts, ch)) break;
         emitted_ch[ch] = true;
      }
   }

   bool emit_post_concept_space(
      const CompiledItem &it,
      const call_conc_option_state &opts,
      ChannelKind dst_ch)
   {
      const ChartExtAgg &nac =
         eval_span(ws, NT_CALL_EXPR, ws.user_len).ext[CH_CANON];
      if (nac.total_count == 0) return false;
      uint32_t rep = ws.make_wrap(
         it.concept_ptr, opts, nac.best_partial_ast, NO_AST,
         it.indent, it.rank_key);
      ext_record_proper(
         ws, se.ext[dst_ch], nac.total_count,
         add_yield(1 + it.init_yield, nac.min_yield),
         nac.min_yield_count, rep, it.indent, std::string(" "), true, false);
      return true;
   }

   void handle_work_all_tail(
      const ConceptWrap &w,
      int next_p,
      bool used_comma)
   {
      int all_end = -1;
      std::string all_rem;
      if (match_literal_ci(
             ws.user, next_p, ws.user_len, "all", all_end, all_rem)) {
         if (!all_rem.empty() || all_end == ws.user_len) {
            if (!ws.showing && used_comma) {
               uint32_t rep = ws.make_wrap(
                  w.concept_ptr, w.opts, NO_AST, NO_AST, w.indent, w.rank);
               ext_record_proper(
                  ws, se.ext[CH_SILENT], 1, add_yield(w.base_yield, 1), 1, rep,
                  w.indent, all_rem + " ", all_rem.empty(), false);
            }
         }
         else {
            int after_all = -1;
            bool c2 = false, ec2 = false;
            if (match_word_sep_at(
                   ws.user, all_end, ws.user_len, after_all, c2, ec2) &&
                !ec2) {
               const SpanEntry &ch = eval_span(ws, NT_CALL_EXPR, after_all);
               wrap_outcomes_with_concept(ws, w, ch.outcomes, se.outcomes);
               wrap_exts_with_concept(ws, w, ch, se);
            }
         }
      }
      if (next_p < ws.user_len) {
         const SpanEntry &wt = eval_span(ws, NT_WORK_ALL_TAIL, next_p);
         wrap_outcomes_with_concept(ws, w, wt.outcomes, se.outcomes);
         wrap_exts_with_concept(ws, w, wt, se);
      }
   }

   void on_exact_before_end(
      const PrefixTrie &trie,
      uint32_t node_idx,
      int end_pos,
      const call_conc_option_state &opts,
      bool used_silent,
      const RankVec &sub_ranks) override
   {
      int next_p = -1;
      bool used_comma = false;
      bool ended_comma = false;
      if (!match_word_sep_at(
             ws.user, end_pos, ws.user_len, next_p, used_comma, ended_comma))
         return;
      if (mode != CM_CALL_EXPR && ended_comma) return;

      const PoolStorage &p = trie.pool();
      const TrieNode &u = trie.node(node_idx);
      uint32_t nex = u.num_exact_items;
      for (uint32_t i = 0; i < nex; i++) {
         const CompiledItem &it = trie.item(u.exact_item_idx(p, i));
         if (!it.parse_direct) continue;
         const concept_descriptor *cptr = it.concept_ptr;
         uint8_t wy = 1 + it.init_yield;

         if (mode == CM_WORK_ALL_TAIL) {
            ConceptWrap w{cptr, opts, it.rank_key, wy, it.indent, CH_SILENT, start_pos};
            handle_work_all_tail(w, next_p, used_comma);
            continue;
         }

         ChannelKind pch =
            (used_silent || used_comma || it.is_alias) ? CH_SILENT : CH_CANON;

         if (ended_comma) {
            if (!ws.showing) {
               emit_post_concept_space(it, opts, CH_SILENT);
            }
            continue;
         }

         ChartNT child_nt =
            (mode == CM_STANDALONE) ? NT_TOP_CONCEPT_SEQ : NT_CALL_EXPR;
         const SpanEntry &child = eval_span(ws, child_nt, next_p);
         bool is_work =
            (mode == CM_CALL_EXPR) &&
            cptr->kind == concept_so_and_so_only &&
            cptr->arg1 == selective_key_work_concept;
         ConceptWrap w{cptr, opts, it.rank_key, wy, it.indent, pch, start_pos};
         wrap_outcomes_with_concept(
            ws, w, child.outcomes, se.outcomes, is_work ? 1 : 0, &se);
         wrap_exts_with_concept(ws, w, child, se, "", &sub_ranks);

         if (is_work) {
            const SpanEntry &wt = eval_span(ws, NT_WORK_ALL_TAIL, next_p);
            ConceptWrap sw = w;
            sw.prefix_ch = CH_SILENT;
            wrap_outcomes_with_concept(ws, sw, wt.outcomes, se.outcomes, 0, &se);
            wrap_exts_with_concept(ws, sw, wt, se, "", &sub_ranks);
         }
      }
   }

   void on_subtrie_partial(
      const PrefixTrie &trie,
      const TrieEdge &e,
      const SubPartialNode &sp,
      const call_conc_option_state &next_opts,
      const RankVec &next_ranks) override
   {
      if (mode == CM_WORK_ALL_TAIL) return;
      if (ws.showing) {
         collect_showing_subtree(
            ws, trie, e.child, next_opts, sp.used_silent, next_ranks,
            sp.partial_ext, false, true, se.shows);
         return;
      }
      CallEmitSpec spec;
      spec.yield_add = (mode == CM_STANDALONE) ? 0 : 1;
      add_subtrie_partial_to_ext(
         ws, trie, e, sp, next_opts, next_opts, spec, se.ext,
         mode == CM_STANDALONE);
   }
};

void walk_concepts(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   int start,
   ConceptParseMode mode,
   SpanEntry &se)
{
   ConceptExprHooks chooks(ws, se, start, mode);
   walk_trie(ws, trie, start, empty_call_opts(), chooks);
}

void eval_call_expr(ChartWorkspace &ws, int start)
{
   SpanEntry &se = ws.slot(NT_CALL_EXPR, start);

   const SpanEntry &core = eval_span(ws, NT_CORE_CALL, start);
   merge_span_entry_into(ws, se, core, true);

   if (start >= ws.user_len && ws.showing) {
      MenuTrieHooks mhooks(ws, false, true);
      walk_trie(ws, active_pd_concept_trie(ws), start, empty_call_opts(), mhooks);
      se.shows.append(mhooks.shows);
      return;
   }

   SpanEntry conc_se;
   walk_concepts(ws, active_pd_concept_trie(ws), start, CM_CALL_EXPR, conc_se);
   apply_top_postfix_subcalls(ws, start, conc_se.outcomes, conc_se);
   merge_span_entry_into(ws, se, conc_se, false);
}

void eval_call_mod(ChartWorkspace &ws, int start)
{
   SpanEntry &se = ws.slot(NT_CALL_MOD, start);

   const SpanEntry &expr = eval_span(ws, NT_CALL_EXPR, start);
   merge_span_entry_into(ws, se, expr, false);

   const TwoCallBank &bank = active_two_call_bank(ws);
   if (bank.postfix_ri_conn_trie.empty() || start >= ws.user_len) return;

   std::vector<SpanOutcome> frontier = expr.outcomes;
   while (!frontier.empty()) {
      SpanEntry step;
      for (const SpanOutcome &o : frontier) {
         int p = o.end_pos;
         if (p <= start || p >= ws.user_len) continue;
         int conn_pos = -1;
         if (ws.user[p] == ',') {
            conn_pos = p;
         }
         else if (ws.user[p] == ' ') {
            int q = p;
            while (q < ws.user_len && ws.user[q] == ' ') q++;
            if (q < ws.user_len && ascii_lower(ws.user[q]) == 'b') {
               conn_pos = q - 1;
            }
         }
         if (conn_pos < 0) continue;

         for (ChannelKind cch : kAllChannels) {
            const SpanChannelSummary &c1 = o.ch[cch];
            if (!c1.has_best()) continue;
            ChannelKind pch = combine_new_syntax_channel(CH_CANON, cch);
            GroupConnHooks chooks(ws, start, c1, pch, step);
            walk_trie(
               ws, bank.postfix_ri_conn_trie, conn_pos, empty_call_opts(),
               chooks);
         }
      }
      merge_span_entry_into(ws, se, step, false);
      if (step.outcomes.empty()) break;
      frontier.swap(step.outcomes);
   }
}

uint32_t retag_seq_root_as_cont(ChartWorkspace &ws, uint32_t ast_idx)
{
   if (ast_idx == NO_AST || !ws.bank->conc_sequential_cont) return ast_idx;
   AstNode copy = ws.ast_nodes[ast_idx];
   if (copy.kind != ui_concept_select ||
       copy.concept_ptr != ws.bank->conc_sequential) {
      return ast_idx;
   }
   copy.concept_ptr = ws.bank->conc_sequential_cont;
   return ws.alloc_ast(copy);
}

SpanChannelSummary retag_seq_summary_as_cont(
   ChartWorkspace &ws,
   const SpanChannelSummary &s)
{
   SpanChannelSummary out = s;
   out.primary_ast = retag_seq_root_as_cont(ws, s.primary_ast);
   for (uint8_t t = 0; t < s.num_ties; t++) {
      out.tie_asts[t] = retag_seq_root_as_cont(ws, s.tie_asts[t]);
   }
   return out;
}

void eval_call_seq(ChartWorkspace &ws, int start)
{
   SpanEntry &se = ws.slot(NT_CALL_SEQ, start);

   const SpanEntry &expr = eval_span(ws, NT_CALL_MOD, start);
   merge_span_entry_into(ws, se, expr, false);

   if (!ws.bank->conc_sequential || start >= ws.user_len) return;
   const concept_descriptor *c_seq = ws.bank->conc_sequential;
   call_conc_option_state empty_opts = empty_call_opts();
   RankKey seq_rank(1, 0, 2);

   for (const SpanOutcome &lo : expr.outcomes) {
      int p = lo.end_pos;
      if (p <= start) continue;

      int q = p;
      while (q < ws.user_len && ws.user[q] == ' ') q++;

      if (q == ws.user_len) {
         if (ws.showing) continue;
         for (int k = 0; k < CH_COUNT; k++) {
            const SpanChannelSummary &lc = lo.ch[k];
            if (!lc.has_best()) continue;
            uint32_t wrapped = ws.make_wrap(
               c_seq, empty_opts, lc.primary_ast, NO_AST,
               lc.indent, seq_rank);
            ext_record_proper(
               ws, se.ext[CH_SILENT], 1, add_yield(lc.exact_min_yield, 1), 1,
               wrapped, lc.indent,
               (q == p) ? std::string(" ; ") : std::string("; "),
               (q == p), false);
         }
         continue;
      }

      if (ws.user[q] != ';') continue;
      q++;
      bool trailing_space_after_semi = (q < ws.user_len && ws.user[q] == ' ');
      while (q < ws.user_len && ws.user[q] == ' ') q++;

      const SpanEntry &right = eval_span(ws, NT_CALL_SEQ, q);
      for (const SpanOutcome &ro : right.outcomes) {
         for (ChannelKind lch : kAllChannels) {
            const SpanChannelSummary &lc = lo.ch[lch];
            if (!lc.has_best()) continue;
            for (ChannelKind rch : kAllChannels) {
               const SpanChannelSummary &rc = ro.ch[rch];
               if (!rc.has_best()) continue;
               ChannelKind out_ch = combine_new_syntax_channel(lch, rch);
               SpanChannelSummary rc_use =
                  ro.is_sequential ? retag_seq_summary_as_cont(ws, rc) : rc;
               SpanChannelSummary ns = pair_summary(
                  ws, c_seq, empty_opts, seq_rank, lc, rc_use, 1,
                  TextSpan::from(start, ro.end_pos));
               for (uint8_t t = 0; t < ns.num_ties; t++) {
                  ws.ast_nodes[ns.tie_asts[t]].is_bare_seq = true;
               }
               add_completed_outcome(ws, se.outcomes, out_ch, ro.end_pos, true, ns);
               if (ro.end_pos == ws.user_len && !ws.showing) {
                  ext_record_exact_summary(ws, se.ext[out_ch], ns);
               }
            }
         }
      }

      std::string lead = (q == ws.user_len && !trailing_space_after_semi)
                         ? std::string(" ")
                         : std::string();
      if (!ws.showing) {
         bool sp = !lead.empty();
         for (ChannelKind lch : kAllChannels) {
            const SpanChannelSummary &lc = lo.ch[lch];
            if (!lc.has_best()) continue;
            ChannelKind base_out_ch = combine_new_syntax_channel(lch, CH_CANON);
            for_each_collapsed_child_ext(
               ws, right, base_out_ch,
               [&](const ChartExtAgg &re, ChannelKind out_ch) {
                  ChartExtAgg &tgt = se.ext[out_ch];
                  if (re.space_ok) tgt.space_ok = true;
                  if (re.proper_count == 0) return;
                  uint32_t r_rep = re.rep_ast();
                  uint32_t rep = NO_AST;
                  if (r_rep != NO_AST) {
                     if (ws.ast_nodes[r_rep].is_bare_seq) {
                        r_rep = retag_seq_root_as_cont(ws, r_rep);
                     }
                     rep = ws.make_wrap(
                        c_seq, empty_opts, lc.primary_ast, r_rep, lc.indent,
                        seq_rank);
                     ws.ast_nodes[rep].is_bare_seq = true;
                  }
                  ext_record_proper(
                     ws, tgt, sat_mul_u32(lc.exact_count, re.proper_count),
                     add_yield(
                        1, add_yield(lc.exact_min_yield, re.best_partial_yield)),
                     mul_tie_cnt(lc.min_yield_count, re.best_partial_yield_count),
                     rep, lc.indent, lead + re.proper_lcp, sp || re.space_ok,
                     re.exact_count == 0 && re.ends_at_leaf);
               });
         }
      }
      else {
         for (ChannelKind lch : kAllChannels) {
            const SpanChannelSummary &lc = lo.ch[lch];
            if (!lc.has_best()) continue;
            right.shows.for_each([&](const ShowChartItem &src, bool r_sil) {
               bool to_sil = r_sil || (lch != CH_CANON);
               TextSpan sp = (lead.empty() && src.full_ext.empty())
                             ? TextSpan::from(start, ws.user_len)
                             : TextSpan();
               uint32_t r_ast = src.is_bare_seq
                                ? retag_seq_root_as_cont(ws, src.ast_idx)
                                : src.ast_idx;
               for (uint8_t t = 0; t < lc.num_ties && t < MAX_EXACT_TIES; t++) {
                  ShowChartItem sc = src;
                  sc.ast_idx = ws.make_wrap(
                     c_seq, empty_opts, lc.tie_asts[t], r_ast,
                     lc.indent || sc.indent, seq_rank, sp);
                  ws.ast_nodes[sc.ast_idx].is_bare_seq = true;
                  sc.is_bare_seq = true;
                  sc.from_call = true;
                  sc.full_ext = lead + sc.full_ext;
                  if (to_sil) sc.is_alias = true;
                  se.shows.push(sc, to_sil);
               }
            });
         }
      }
   }
}

const SpanEntry &eval_span(ChartWorkspace &ws, ChartNT nt, int start)
{
   SpanEntry &se = ws.slot(nt, start);
   if (se.computed) return se;
   if (se.in_progress) {
      parser_fatal(ws.fatal_fn, "New parser span cycle");
   }
   se.in_progress = true;

   switch (nt) {
   case NT_CALL_SEQ:
      eval_call_seq(ws, start);
      break;
   case NT_CALL_MOD:
      eval_call_mod(ws, start);
      break;
   case NT_CALL_EXPR:
      eval_call_expr(ws, start);
      break;
   case NT_CORE_CALL:
      eval_simple_call_impl(ws, start, start == 0 && ws.call_menu >= 0, se);
      eval_paren_group(ws, start, se);
      eval_two_call_inline(ws, start, se);
      break;
   case NT_SIMPLE_CALL:
      eval_simple_call_impl(ws, start, false, se);
      break;
   case NT_TOP_CONCEPT_SEQ:
      walk_concepts(ws, active_concept_trie(ws), start, CM_STANDALONE, se);
      break;
   case NT_WORK_ALL_TAIL:
      if (start < ws.user_len) {
         walk_concepts(ws, active_pd_concept_trie(ws), start, CM_WORK_ALL_TAIL, se);
      }
      break;
   default:
      break;
   }

   se.in_progress = false;
   se.computed = true;
   return se;
}

void walk_startup_prefix_call(
   ChartWorkspace &ws,
   const char *kw,
   int kw_len,
   int startup_idx,
   ChartParseCollectors &col)
{
   if (startup_idx < 0) return;

   int check_len = (ws.user_len < kw_len) ? ws.user_len : kw_len;
   for (int i = 0; i < check_len; i++) {
      if (ascii_lower(ws.user[i]) != ascii_lower(kw[i])) return;
   }

   auto make_st_node = [&](uint32_t inner_idx, bool allow_empty) -> uint32_t {
      if (!allow_empty && inner_idx == NO_AST) return NO_AST;
      AstNode st;
      st.kind = ui_start_select;
      st.index = startup_idx;
      st.call_ptr = nullptr;
      st.opts.initialize();
      if (inner_idx != NO_AST &&
          ws.ast_nodes[inner_idx].is_bare_seq &&
          ws.ast_nodes[inner_idx].kind == ui_concept_select &&
          ws.ast_nodes[inner_idx].concept_ptr &&
          ws.ast_nodes[inner_idx].concept_ptr->kind == concept_sequential &&
          ws.ast_nodes[inner_idx].sec_ast != NO_AST) {
         st.concept_ptr = ws.ast_nodes[inner_idx].concept_ptr;
         st.next_ast = ws.ast_nodes[inner_idx].next_ast;
         st.sec_ast = ws.ast_nodes[inner_idx].sec_ast;
      }
      else {
         st.concept_ptr = nullptr;
         st.next_ast = inner_idx;
         st.sec_ast = NO_AST;
      }
      st.indent = (inner_idx != NO_AST) && ws.ast_nodes[inner_idx].indent;
      st.span = TextSpan::from(0, ws.user_len);
      st.rank_key = RankKey(0, startup_idx, 1);
      return ws.alloc_ast(st);
   };

   // "heads"/"sides" typed (partly) with nothing after: offer "<kw> <ANYTHING>".
   auto emit_stub = [&](bool silent, const std::string &rest, bool sp_ok) {
      if (ws.showing) {
         ShowChartItem sc;
         sc.sort_key.push_back(RankKey(0, startup_idx, 0));
         sc.is_alias = silent;
         sc.ast_idx = make_st_node(NO_AST, true);
         sc.full_ext = rest + "<ANYTHING>";
         col.shows.push(sc, silent);
      }
      else {
         ext_record_proper(
            ws, col.ext[silent ? CH_SILENT : CH_UNBRACK], 1, 1, 1, NO_AST,
            false, rest, sp_ok, false);
      }
   };

   if (ws.user_len <= kw_len) {
      emit_stub(false, std::string(&kw[ws.user_len]) + " ", ws.user_len == kw_len);
      return;
   }

   int sub_pos = -1;
   bool prefix_silent = false;
   if (ws.user[kw_len] == ' ') {
      sub_pos = kw_len + 1;
   }
   else if (ws.user[kw_len] == ',') {
      if (kw_len + 1 == ws.user_len) {
         emit_stub(true, " ", true);
         return;
      }
      sub_pos = (ws.user[kw_len + 1] == ' ') ? (kw_len + 2) : (kw_len + 1);
      prefix_silent = true;
   }
   else {
      return;
   }

   bool saved_two_couple = ws.two_couple_calling;
   ws.two_couple_calling = false;
   const SpanEntry &seq = eval_span(ws, NT_CALL_SEQ, sub_pos);
   ws.two_couple_calling = saved_two_couple;

   if (ws.showing) {
      seq.shows.for_each([&](ShowChartItem sc, bool src_sil) {
         bool to_sil = src_sil || prefix_silent;
         sc.ast_idx = make_st_node(sc.ast_idx, false);
         if (!sc.sort_key.empty()) {
            sc.sort_key[0] = sc.sort_key[0].with_section(1);
         }
         if (to_sil) sc.is_alias = true;
         col.shows.push(sc, to_sil);
      });
      return;
   }

   ChannelKind base_out_ch = prefix_silent ? CH_SILENT : CH_UNBRACK;
   for_each_collapsed_child_ext(
      ws, seq, base_out_ch,
      [&](const ChartExtAgg &src, ChannelKind dst_ch) {
         ChartExtAgg &dst = col.ext[dst_ch];
         if (src.best_exact.valid()) {
            uint8_t ey = add_yield(1, src.best_exact.exact_min_yield);
            for (uint8_t t = 0; t < src.best_exact.num_ties; t++) {
               uint32_t ast = make_st_node(src.best_exact.tie_asts[t], false);
               ext_record_exact(
                  ws, dst, ast, ey, true, src.best_exact.indent);
            }
            if (src.exact_count > src.best_exact.num_ties) {
               uint32_t ex = src.exact_count - src.best_exact.num_ties;
               dst.exact_count = sat_add(dst.exact_count, ex);
               dst.total_count = sat_add(dst.total_count, ex);
            }
            if (src.exact_count == src.total_count &&
                src.min_yield_count > src.best_exact.num_ties) {
               merge_yield_pair(
                  dst.min_yield, dst.min_yield_count, ey,
                  src.min_yield_count - src.best_exact.num_ties);
            }
         }
         if (src.space_ok) dst.space_ok = true;
         if (src.proper_count > 0) {
            uint32_t rep = make_st_node(src.best_partial_ast, false);
            ext_record_proper(
               ws, dst, src.proper_count, add_yield(1, src.best_partial_yield),
               src.best_partial_yield_count, rep, src.best_partial_indent,
               src.proper_lcp, src.space_ok, false);
         }
      });
}

struct SpecialMenuInfo {
   const PrefixTrie *trie;
   int empty_count;
};

SpecialMenuInfo lookup_special_menu(
   const MatcherTrieBank &bank,
   int which_commands,
   int eff_max_dir)
{
   if (which_commands >= e_np_taggers &&
       which_commands < e_np_taggers + NUM_TAGGER_CLASSES) {
      int tc = which_commands - e_np_taggers;
      return {&bank.tagger_tries[tc], bank.tagger_counts[tc]};
   }
   switch (which_commands) {
   case e_np_circcer:
      return {&bank.popup_circcer_trie, bank.circcer_count};
   case e_np_directions: {
      int slot = direction_trie_slot(eff_max_dir);
      return {&bank.direction_tries[slot], bank.direction_counts[slot]};
   }
   case e_np_number:
      return {&bank.cardinal_trie, NUM_CARDINALS};
   case e_np_selectors:
      return {&bank.selector_menu_trie, bank.num_selector_menu};
   case e_np_startup_commands: {
      int extra = (bank.startup_heads_idx >= 0 ? 1 : 0) +
                  (bank.startup_sides_idx >= 0 ? 1 : 0);
      return {&bank.startup_trie, bank.num_startups + extra};
   }
   case e_np_resolve_commands:
      return {&bank.resolve_trie, bank.num_resolves};
   default:
      return {nullptr, 0};
   }
}

void run_menu_trie_into_col(
   ChartWorkspace &ws,
   const PrefixTrie &trie,
   bool is_popup,
   ChartParseCollectors &col)
{
   MenuTrieHooks mhooks(ws, is_popup, false);
   walk_trie(ws, trie, 0, empty_call_opts(), mhooks);
   ext_merge_from(ws, col.ext[CH_CANON], mhooks.ext[CH_CANON]);
   ext_merge_from(ws, col.ext[CH_SILENT], mhooks.ext[CH_SILENT]);
   if (ws.showing) col.shows.append(mhooks.shows);
}

bool is_popup_menu(int which_commands)
{
   return which_commands <= e_np_selectors;
}

void run_query_for_menu(
   ChartWorkspace &ws,
   int which_commands,
   ChartParseCollectors &col)
{
   if (which_commands >= 0) {
      const SpanEntry &seq = eval_span(ws, NT_CALL_SEQ, 0);
      for (int k = 0; k < CH_COUNT; k++) {
         ext_merge_from(ws, col.ext[k], seq.ext[k]);
      }
      if (ws.showing) {
         seq.shows.for_each([&](const ShowChartItem &sc, bool as_sil) {
            if (sc.from_call) col.shows.push(sc, as_sil);
         });
      }

      if (ws.user_len > 0 || ws.showing) {
         const SpanEntry &top_c = eval_span(ws, NT_TOP_CONCEPT_SEQ, 0);
         ext_merge_from(ws, col.ext[CH_CANON], top_c.ext[CH_CANON]);
         ext_merge_from(ws, col.ext[CH_SILENT], top_c.ext[CH_SILENT]);
         if (ws.showing) col.shows.append(top_c.shows);
      }

      run_menu_trie_into_col(ws, ws.bank->command_trie, false, col);
      return;
   }

   SpecialMenuInfo sm =
      lookup_special_menu(*ws.bank, which_commands, ws.max_direction_kind);
   if (sm.trie) {
      run_menu_trie_into_col(
         ws, *sm.trie, is_popup_menu(which_commands), col);
   }

   if (which_commands == e_np_startup_commands) {
      walk_startup_prefix_call(ws, "heads", 5, ws.bank->startup_heads_idx, col);
      walk_startup_prefix_call(ws, "sides", 5, ws.bank->startup_sides_idx, col);
   }
}

void filter_silent_shows_against_canon(
   ShowLists &shows,
   std::vector<ShowChartItem> &combined)
{
   combined.clear();
   if (!shows.canon.empty()) {
      combined.swap(shows.canon);
   }
   else {
      combined.swap(shows.silent);
   }
   std::sort(combined.begin(), combined.end(), show_cand_less);
}

uint32_t skip_inline_wrappers(const ChartWorkspace &ws, uint32_t ast_idx)
{
   while (ast_idx != NO_AST && ws.ast_nodes[ast_idx].is_inline_wrapper) {
      ast_idx = ws.ast_nodes[ast_idx].next_ast;
   }
   return ast_idx;
}

bool ast_is_compound(const ChartWorkspace &ws, uint32_t ast_idx)
{
   ast_idx = skip_inline_wrappers(ws, ast_idx);
   if (ast_idx == NO_AST) return false;
   const AstNode &an = ws.ast_nodes[ast_idx];
   return an.kind == ui_concept_select ||
          an.next_ast != NO_AST ||
          an.sec_ast != NO_AST;
}

bool trim_user_span(const char *user, int &b, int &e)
{
   while (b < e && user[b] == ' ') b++;
   while (e > b && user[e - 1] == ' ') e--;
   return b < e;
}

bool trimmed_ast_span(
   const ChartWorkspace &ws,
   uint32_t ast_idx,
   int &b,
   int &e)
{
   if (ast_idx == NO_AST) return false;
   const TextSpan &sp = ws.ast_nodes[ast_idx].span;
   if (!sp.valid() || sp.begin >= sp.end || sp.end > ws.user_len) return false;
   b = sp.begin;
   e = sp.end;
   return trim_user_span(ws.user, b, e);
}

bool span_is_balanced_group(const char *user, int lb, int re)
{
   char open_ch = user[lb];
   if (open_ch != '(' && open_ch != '[') return false;
   char close_ch = (open_ch == '(') ? ')' : ']';
   if (user[re] != close_ch) return false;
   int depth = 0;
   for (int i = lb; i <= re; i++) {
      if (user[i] == open_ch) depth++;
      else if (user[i] == close_ch) depth--;
      if (depth == 0 && i < re) return false;
   }
   return depth == 0;
}

bool already_enclosed_span(const char *user, int user_len, int b, int e)
{
   if (b < e && span_is_balanced_group(user, b, e - 1)) return true;
   int lb = b - 1;
   while (lb >= 0 && user[lb] == ' ') lb--;
   int re = e;
   while (re < user_len && user[re] == ' ') re++;
   return lb >= 0 && re < user_len && span_is_balanced_group(user, lb, re);
}

bool ast_is_postfix_concept(const ChartWorkspace &ws, uint32_t ast_idx)
{
   ast_idx = skip_inline_wrappers(ws, ast_idx);
   return ast_idx != NO_AST && ws.ast_nodes[ast_idx].is_postfix_concept;
}

bool ast_is_prefix_concept(const ChartWorkspace &ws, uint32_t ast_idx)
{
   ast_idx = skip_inline_wrappers(ws, ast_idx);
   if (ast_idx == NO_AST) return false;
   const AstNode &an = ws.ast_nodes[ast_idx];
   return an.kind == ui_concept_select &&
          an.next_ast != NO_AST &&
          an.sec_ast == NO_AST &&
          !an.is_postfix_concept;
}

bool same_ast_head(
   const ChartWorkspace &ws,
   uint32_t a,
   uint32_t b)
{
   const AstNode &na = ws.ast_nodes[a];
   const AstNode &nb = ws.ast_nodes[b];
   return na.is_postfix_concept == nb.is_postfix_concept &&
          ast_node_same_payload(na, nb);
}

// Check whether `pref_ast` (headed by >= 1 prefix concepts) wraps the same
// leading-subcall outer structure as `other_ast` (whose prefix/selector moved
// inside the leading subcall).
bool outer_prefix_lifts_same_call(
   const ChartWorkspace &ws,
   uint32_t pref_ast,
   uint32_t other_ast)
{
   uint32_t inner = pref_ast;
   while (ast_is_prefix_concept(ws, inner)) {
      inner = skip_inline_wrappers(ws, ws.ast_nodes[inner].next_ast);
   }
   other_ast = skip_inline_wrappers(ws, other_ast);
   if (inner == NO_AST || other_ast == NO_AST) return false;

   while (ast_is_postfix_concept(ws, inner) &&
          ast_is_postfix_concept(ws, other_ast) &&
          same_ast_head(ws, inner, other_ast)) {
      inner = skip_inline_wrappers(ws, ws.ast_nodes[inner].next_ast);
      other_ast = skip_inline_wrappers(ws, ws.ast_nodes[other_ast].next_ast);
      if (inner == NO_AST || other_ast == NO_AST) return false;
   }

   const AstNode &ni = ws.ast_nodes[inner];
   const AstNode &no = ws.ast_nodes[other_ast];
   return ni.kind == ui_call_select &&
          no.kind == ui_call_select &&
          ni.call_ptr == no.call_ptr &&
          ni.next_ast != NO_AST &&
          no.next_ast != NO_AST &&
          opts_equal(ni.opts, no.opts) &&
          ast_trees_equal(ws, ni.sec_ast, no.sec_ast);
}

// Compare two equal-yield parses for prefix-concept scope preference:
// returns +1 if `a` gives prefix concepts wider (outer) scope over the same
// leading-subcall call(s) than `b`, -1 if `b` is wider, and 0 if equal or
// structurally incomparable.
int compare_ast_prefix_scope(
   const ChartWorkspace &ws,
   uint32_t a,
   uint32_t b)
{
   a = skip_inline_wrappers(ws, a);
   b = skip_inline_wrappers(ws, b);
   if (a == b || a == NO_AST || b == NO_AST) return 0;

   if (same_ast_head(ws, a, b)) {
      const AstNode &na = ws.ast_nodes[a];
      const AstNode &nb = ws.ast_nodes[b];
      int c1 = compare_ast_prefix_scope(ws, na.next_ast, nb.next_ast);
      int c2 = compare_ast_prefix_scope(ws, na.sec_ast, nb.sec_ast);
      if ((c1 > 0 && c2 >= 0) || (c1 >= 0 && c2 > 0)) return 1;
      if ((c1 < 0 && c2 <= 0) || (c1 <= 0 && c2 < 0)) return -1;
      return 0;
   }

   bool pa = ast_is_prefix_concept(ws, a);
   bool pb = ast_is_prefix_concept(ws, b);
   if (pa && !pb && outer_prefix_lifts_same_call(ws, a, b)) return 1;
   if (pb && !pa && outer_prefix_lifts_same_call(ws, b, a)) return -1;
   if (pa && pb) {
      // Deeper prefix-concept stack (e.g. "grand as couples circulate and roll"
      // with 2 outer concepts vs 1 outer + 1 inner) over the same outer call.
      int da = 0, db = 0;
      uint32_t ca = a, cb = b;
      while (ast_is_prefix_concept(ws, ca)) {
         da++;
         ca = skip_inline_wrappers(ws, ws.ast_nodes[ca].next_ast);
      }
      while (ast_is_prefix_concept(ws, cb)) {
         db++;
         cb = skip_inline_wrappers(ws, ws.ast_nodes[cb].next_ast);
      }
      if (da > db && outer_prefix_lifts_same_call(ws, a, cb)) return 1;
      if (db > da && outer_prefix_lifts_same_call(ws, b, ca)) return -1;
   }
   return 0;
}

void collect_paren_spans(
   const ChartWorkspace &ws,
   uint32_t ast_idx,
   std::vector<TextSpan> &out)
{
   ast_idx = skip_inline_wrappers(ws, ast_idx);
   if (ast_idx == NO_AST) return;
   const AstNode &an = ws.ast_nodes[ast_idx];

   int pb = 0, pe = 0;
   bool has_p = trimmed_ast_span(ws, ast_idx, pb, pe);

   auto maybe_wrap = [&](uint32_t child_idx) {
      uint32_t c = skip_inline_wrappers(ws, child_idx);
      int cb = 0, ce = 0;
      if (!trimmed_ast_span(ws, c, cb, ce)) return;
      if (has_p && cb == pb && ce == pe) return;
      if (already_enclosed_span(ws.user, ws.user_len, cb, ce)) return;
      TextSpan sp = TextSpan::from(cb, ce);
      if (!sp.valid()) return;
      for (const TextSpan &prev : out) {
         if (prev.begin == sp.begin && prev.end == sp.end) return;
      }
      out.push_back(sp);
   };

   if (an.kind == ui_call_select) {
      if (an.next_ast != NO_AST && ast_is_compound(ws, an.next_ast)) {
         maybe_wrap(an.next_ast);
      }
      if (an.sec_ast != NO_AST && ast_is_compound(ws, an.sec_ast)) {
         maybe_wrap(an.sec_ast);
      }
   }
   else if (an.kind == ui_concept_select) {
      if (an.next_ast != NO_AST && an.sec_ast != NO_AST) {
         if (!an.concept_ptr || an.concept_ptr->kind != concept_sequential) {
            if (ast_is_compound(ws, an.next_ast)) maybe_wrap(an.next_ast);
            if (ast_is_compound(ws, an.sec_ast)) maybe_wrap(an.sec_ast);
         }
      }
      else if (an.next_ast != NO_AST) {
         uint32_t c = skip_inline_wrappers(ws, an.next_ast);
         bool need = ast_is_compound(ws, c) &&
                     (ast_is_postfix_concept(ws, ast_idx) ||
                      !ast_is_prefix_concept(ws, c));
         if (need) maybe_wrap(c);
      }
   }

   collect_paren_spans(ws, an.next_ast, out);
   collect_paren_spans(ws, an.sec_ast, out);
}

std::string format_ast_with_parens(const ChartWorkspace &ws, uint32_t ast_idx)
{
   if (ast_idx == NO_AST) return "";
   std::vector<TextSpan> spans;
   collect_paren_spans(ws, ast_idx, spans);

   int rb = 0;
   int re = ws.user_len;
   if (!trim_user_span(ws.user, rb, re)) return "";

   std::string out;
   out.reserve((re - rb) + spans.size() * 2);
   for (int i = rb; i <= re; i++) {
      for (const TextSpan &ps : spans) {
         if (ps.end == i) out.push_back(')');
      }
      if (i < re) {
         for (const TextSpan &ps : spans) {
            if (ps.begin == i) out.push_back('(');
         }
         out.push_back(ws.user[i]);
      }
   }
   return out;
}

bool is_exact_alias_show(const ShowChartItem &sc)
{
   return sc.full_ext.empty() && sc.is_alias && sc.ast_idx != NO_AST;
}

bool has_multiple_distinct_exact_shows(
   const ChartWorkspace &ws,
   const std::vector<ShowChartItem> &cands)
{
   std::string first_grp;
   bool have_first = false;
   for (const ShowChartItem &sc : cands) {
      if (!is_exact_alias_show(sc)) continue;
      std::string grp = format_ast_with_parens(ws, sc.ast_idx);
      if (grp.empty()) continue;
      if (!have_first) {
         first_grp = grp;
         have_first = true;
      }
      else if (grp != first_grp) {
         return true;
      }
   }
   return false;
}

uint32_t substitute_ast_placeholder(
   ChartWorkspace &ws,
   uint32_t node_idx,
   int32_t sidx,
   uint32_t replacement)
{
   if (node_idx == NO_AST) return NO_AST;
   const AstNode &n = ws.ast_nodes[node_idx];
   if (n.splice_frame_idx == sidx) return replacement;
   uint32_t nn = substitute_ast_placeholder(ws, n.next_ast, sidx, replacement);
   uint32_t ns = substitute_ast_placeholder(ws, n.sec_ast, sidx, replacement);
   if (nn == n.next_ast && ns == n.sec_ast) return node_idx;
   AstNode copy = n;
   copy.next_ast = nn;
   copy.sec_ast = ns;
   return ws.alloc_ast(copy);
}

int find_first_splice_pos(const RankVec &sk)
{
   int n = sk.size();
   for (int i = 0; i < n; i++) {
      if (sk[i].is_splice_marker()) return i;
   }
   return -1;
}

bool same_sort_prefix(
   const RankVec &a,
   const RankVec &b,
   int inclusive_end)
{
   if (static_cast<int>(a.size()) <= inclusive_end ||
       static_cast<int>(b.size()) <= inclusive_end) {
      return false;
   }
   for (int i = 0; i <= inclusive_end; i++) {
      if (a[i] != b[i]) return false;
   }
   return true;
}

void emit_showing_candidates(
   ChartWorkspace &ws,
   const NewParserQuery &query,
   ShowLists &shows,
   std::deque<modifier_block> &arena,
   NewParserCallbacks *callbacks,
   NewParserOutput &out)
{
   std::vector<ShowChartItem> cands;
   filter_silent_shows_against_canon(shows, cands);
   bool annotate_exact = has_multiple_distinct_exact_shows(ws, cands);
   if (annotate_exact) {
      // Partition exact alias candidates to the front and topologically sort
      // them by compare_ast_prefix_scope() (wider prefix-concept scope first),
      // preserving relative order among incomparable parses.
      std::vector<ShowChartItem> exacts;
      std::vector<ShowChartItem> rest;
      for (ShowChartItem &sc : cands) {
         if (is_exact_alias_show(sc)) exacts.push_back(std::move(sc));
         else rest.push_back(std::move(sc));
      }
      int ne = exacts.size();
      std::vector<bool> used(ne, false);
      cands.clear();
      for (int step = 0; step < ne; step++) {
         int pick = -1;
         for (int i = 0; i < ne; i++) {
            if (used[i]) continue;
            bool dominated = false;
            for (int j = 0; j < ne; j++) {
               if (!used[j] && j != i &&
                   compare_ast_prefix_scope(
                      ws, exacts[j].ast_idx, exacts[i].ast_idx) > 0) {
                  dominated = true;
                  break;
               }
            }
            if (!dominated) {
               pick = i;
               break;
            }
         }
         if (pick < 0) {
            for (int i = 0; i < ne; i++) {
               if (!used[i]) { pick = i; break; }
            }
         }
         used[pick] = true;
         cands.push_back(std::move(exacts[pick]));
      }
      for (ShowChartItem &sc : rest) cands.push_back(std::move(sc));
   }

   std::vector<std::string> seen_exact_groups;
   std::unordered_set<std::string> seen_partial_aliases;

   auto emit_leaf = [&](const ShowChartItem &sc) -> bool {
      bool is_exact = sc.full_ext.empty();
      bool replace_input = false;
      bool pre_verified = false;
      std::string disp_ext = sc.full_ext;

      materialize_ast_to_result(ws, sc.ast_idx, arena, out.final_result);
      out.final_result.exact = is_exact;
      out.final_result.indent = sc.indent;

      if (is_exact_alias_show(sc)) {
         std::string grp = format_ast_with_parens(ws, sc.ast_idx);
         if (!grp.empty()) {
            for (const std::string &prev : seen_exact_groups) {
               if (prev == grp) return true;
            }
            if (query.verify && callbacks &&
                out.final_result.match.kind != ui_command_select) {
               if (!callbacks->verify_tree(&out.final_result.match)) return true;
               pre_verified = true;
            }
            seen_exact_groups.push_back(grp);
            if (annotate_exact) {
               disp_ext = grp;
               replace_input = true;
            }
         }
      }
      else if (sc.is_alias && !is_exact) {
         std::string key;
         key.reserve(disp_ext.size() + 1);
         key.push_back(sc.indent ? '\x01' : '\x00');
         key.append(disp_ext);
         if (seen_partial_aliases.find(key) != seen_partial_aliases.end()) {
            return true;
         }
         if (query.verify && callbacks &&
             out.final_result.match.kind != ui_command_select) {
            if (!callbacks->verify_tree(&out.final_result.match)) return true;
            pre_verified = true;
         }
         seen_partial_aliases.insert(std::move(key));
      }

      out.match_count++;
      if (out.final_result.exact) out.exact_count++;

      if (callbacks) {
         if (!callbacks->on_show_candidate(
                out.final_result, disp_ext.c_str(),
                out.match_count, out.exact_count, replace_input,
                pre_verified)) {
            return false;
         }
      }
      return true;
   };

   auto stream_slice = [&](auto &self,
                           const std::vector<ShowChartItem> &slice) -> bool {
      int n = slice.size();
      int b = 0;
      while (b < n) {
         int pos = find_first_splice_pos(slice[b].sort_key);
         if (pos < 0) {
            if (!emit_leaf(slice[b])) return false;
            b++;
            continue;
         }
         uint16_t sidx = slice[b].sort_key[pos].order;
         int g_end = b + 1;
         while (g_end < n &&
                same_sort_prefix(slice[b].sort_key, slice[g_end].sort_key, pos)) {
            g_end++;
         }
         const std::vector<ShowChartItem> &in_vec = ws.show_splices[sidx].inner;
         int ni = in_vec.size();
         int ib = 0;
         while (ib < ni) {
            int ie = ib + 1;
            while (ie < ni && in_vec[ib].sort_key == in_vec[ie].sort_key) ie++;

            uint32_t ast_mark = ws.ast_nodes.size();
            std::vector<ShowChartItem> expanded;
            expanded.reserve((ie - ib) * (g_end - b));
            for (int ii = ib; ii < ie; ii++) {
               const ShowChartItem &isc = in_vec[ii];
               for (int oi = b; oi < g_end; oi++) {
                  ShowChartItem item = slice[oi];
                  item.ast_idx = substitute_ast_placeholder(
                     ws, item.ast_idx, sidx, isc.ast_idx);
                  item.full_ext = isc.full_ext + item.full_ext;
                  item.is_alias = item.is_alias || isc.is_alias;
                  RankVec nk;
                  nk.reserve(item.sort_key.size() + isc.sort_key.size());
                  nk.insert(nk.end(), item.sort_key.begin(),
                            item.sort_key.begin() + pos);
                  nk.insert(nk.end(), isc.sort_key.begin(), isc.sort_key.end());
                  nk.insert(nk.end(), item.sort_key.begin() + pos + 1,
                            item.sort_key.end());
                  item.sort_key.swap(nk);
                  expanded.push_back(std::move(item));
               }
            }
            if (expanded.size() > 1) {
               std::sort(expanded.begin(), expanded.end(), show_cand_less);
            }
            bool cont = self(self, expanded);
            ws.ast_nodes.resize(ast_mark);
            if (!cont) return false;
            ib = ie;
         }
         b = g_end;
      }
      return true;
   };

   stream_slice(stream_slice, cands);
}

// Arbitrate CH_CANON, CH_UNBRACK, and CH_SILENT into the active match result:
// canonical matches always win for Tab/Space completion; new syntax and silent
// aliases take over when canonical has no match, when Enter beats canonical on
// yield, or to allow a trailing space after an exact canonical match.
ChartExtAgg select_active_channel(
   const ChartWorkspace &ws,
   const ChartParseCollectors &col,
   bool can_cache_completed,
   int user_bracket_depth)
{
   ChartExtAgg active = arbitrate_canon_unbrack(
      ws, col.ext[CH_CANON], col.ext[CH_UNBRACK],
      can_cache_completed, user_bracket_depth);
   const ChartExtAgg &col_silent = col.ext[CH_SILENT];

   if (active.total_count == 0 ||
       (!can_cache_completed &&
        ((active.exact_count == 0 && col_silent.exact_count > 0) ||
         (col_silent.best_exact.valid() && active.best_exact.valid() &&
          col_silent.best_exact.exact_min_yield <
             active.best_exact.exact_min_yield)))) {
      ext_merge_from(ws, active, col_silent);
   }
   else if (col_silent.space_ok &&
            ((active.exact_count > 0 && user_bracket_depth <= 0) ||
             (ws.for_space && active.exact_count == 0 && !active.space_ok &&
              (active.proper_lcp.empty() ||
               active.proper_lcp[0] == ':' ||
               active.proper_lcp[0] == ',')))) {
      if (ws.for_space && active.exact_count == 0 && !active.proper_lcp.empty()) {
         active.lcp.clear();
         active.proper_lcp.clear();
      }
      active.space_ok = true;
      active.total_count = sat_add(active.total_count, col_silent.proper_count);
   }

   return active;
}

void resolve_exact_tie(
   const ChartWorkspace &ws,
   const BestExact &best,
   const NewParserQuery &query,
   std::deque<modifier_block> &arena,
   NewParserCallbacks *callbacks,
   NewParserOutput &out)
{
   uint32_t chosen_ast = best.primary_ast;
   int tie_count = 1;

   if (best.num_ties > 1 &&
       (!query.only_extension || !query.can_cache_completed)) {
      uint32_t legal[MAX_EXACT_TIES];
      int n_legal = 0;

      for (uint8_t t = 0; t < best.num_ties && t < MAX_EXACT_TIES; t++) {
         uint32_t cand = best.tie_asts[t];
         if (callbacks) {
            materialize_ast_to_result(ws, cand, arena, out.final_result);
            if (!callbacks->verify_tree(&out.final_result.match)) continue;
         }
         legal[n_legal++] = cand;
      }

      int max_cnt = 0;
      uint32_t max_ast = NO_AST;
      for (int i = 0; i < n_legal; i++) {
         bool dominated = false;
         for (int j = 0; j < n_legal; j++) {
            if (i != j &&
                compare_ast_prefix_scope(ws, legal[j], legal[i]) > 0) {
               dominated = true;
               break;
            }
         }
         if (!dominated) {
            if (max_cnt == 0) max_ast = legal[i];
            max_cnt++;
         }
      }

      if (max_cnt >= 1) {
         chosen_ast = max_ast;
         tie_count = max_cnt;
      }
   }

   materialize_ast_to_result(ws, chosen_ast, arena, out.final_result);
   out.final_result.exact = true;
   out.min_yield_exact_count = tie_count;
}

int default_max_direction_kind_for_level(dance_level lvl)
{
   if (lvl < zig_zag_level) return direction_zigzag - 1;
   if (lvl < face_the_music_level) return direction_the_music - 1;
   return direction_ENUM_EXTENT - 1;
}

int compute_empty_menu_count(
   const MatcherTrieBank &bank,
   int which_commands,
   bool allow_all,
   int eff_max_dir)
{
   if (which_commands >= 0 && which_commands < call_list_extent) {
      int conc_cnt = allow_all
                     ? bank.all_concept_count
                     : bank.level_concept_count;
      return bank.call_menu_counts[which_commands] + conc_cnt + bank.num_commands;
   }
   return lookup_special_menu(bank, which_commands, eff_max_dir).empty_count;
}

}   // namespace

// =========================================================================
// 6. Public NewParser interface and tree helpers
// =========================================================================


void snapshot_modifier_tree(
   const modifier_block *root,
   std::vector<modifier_block> &storage)
{
   storage.clear();
   if (!root) return;
   int total = count_modifier_nodes(root);
   storage.reserve(total);
   std::vector<PendingCloneLinks> links;
   links.reserve(total);
   clone_modifier_node_idx(root, storage, links);
   int n = storage.size();
   for (int i = 0; i < n; i++) {
      storage[i].packed_next_conc_or_subcall =
         (links[i].next_idx >= 0) ? &storage[links[i].next_idx] : nullptr;
      storage[i].packed_secondary_subcall =
         (links[i].sec_idx >= 0) ? &storage[links[i].sec_idx] : nullptr;
   }
}


bool compare_modifier_trees(const modifier_block *a, const modifier_block *b)
{
   if (a == b) return true;
   if (!a || !b) return false;
   if (a->kind != b->kind) return false;

   if (a->kind == ui_call_select) {
      if (a->call_ptr != b->call_ptr) return false;
   }
   else if (a->kind == ui_concept_select) {
      if (a->concept_ptr != b->concept_ptr) return false;
   }
   else if (a->index != b->index) {
      return false;
   }

   return opts_equal(a->call_conc_options, b->call_conc_options) &&
          compare_modifier_trees(a->packed_next_conc_or_subcall,
                                 b->packed_next_conc_or_subcall) &&
          compare_modifier_trees(a->packed_secondary_subcall,
                                 b->packed_secondary_subcall);
}


struct NewParser::Impl {
   PoolStorage pools;
   MatcherTrieBank bank;
   dance_level level;
   int default_max_dir;
   bool initialized;
   ChartWorkspace ws;
   std::deque<modifier_block> top_ast_arena;
   std::deque<modifier_block> popup_ast_arena;

   Impl() :
      level(l_nonexistent_concept),
      default_max_dir(direction_ENUM_EXTENT - 1),
      initialized(false)
   {}
};


NewParser::NewParser() : m_impl(nullptr) {}


NewParser::~NewParser()
{
   delete m_impl;
   m_impl = nullptr;
}


NewParser::NewParser(NewParser &&other) noexcept : m_impl(other.m_impl)
{
   other.m_impl = nullptr;
}


NewParser &NewParser::operator=(NewParser &&other) noexcept
{
   if (this != &other) {
      delete m_impl;
      m_impl = other.m_impl;
      other.m_impl = nullptr;
   }
   return *this;
}


void NewParser::reset()
{
   delete m_impl;
   m_impl = nullptr;
}


bool NewParser::is_initialized() const
{
   return m_impl != nullptr && m_impl->initialized;
}


dance_level NewParser::target_level() const
{
   return m_impl ? m_impl->level : l_nonexistent_concept;
}


int NewParser::default_max_direction_kind() const
{
   return m_impl ? m_impl->default_max_dir : (direction_ENUM_EXTENT - 1);
}


NewParser::MemoryStats NewParser::memory_stats() const
{
   MemoryStats st;
   ::memset(&st, 0, sizeof(st));
   if (!m_impl || !m_impl->initialized) return st;
   const PoolStorage &p = m_impl->pools;
   st.num_nodes = p.node_pool.size();
   st.num_items = p.item_pool.size();
   st.num_edges = p.edge_pool.size();
   st.num_exact_refs = p.exact_pool.size();
   st.num_alias_summaries = p.alias_sum_pool.size();
   st.active_trie_bytes =
      p.node_pool.size() * sizeof(TrieNode) +
      p.item_pool.size() * sizeof(CompiledItem) +
      p.edge_pool.size() * sizeof(TrieEdge) +
      p.exact_pool.size() * sizeof(uint16_t) +
      p.alias_sum_pool.size() * sizeof(NodeSummary);
   st.reserved_trie_bytes =
      p.node_pool.capacity() * sizeof(TrieNode) +
      p.item_pool.capacity() * sizeof(CompiledItem) +
      p.edge_pool.capacity() * sizeof(TrieEdge) +
      p.exact_pool.capacity() * sizeof(uint16_t) +
      p.alias_sum_pool.capacity() * sizeof(NodeSummary);
   return st;
}


void NewParser::initialize(const NewParserVocab &vocab)
{
   reset();
   m_impl = new Impl();
   PoolStorage &pools = m_impl->pools;
   MatcherTrieBank &bank = m_impl->bank;
   pools.fatal_fn = vocab.fatal_error_fn;
   m_impl->level = vocab.target_level;
   m_impl->default_max_dir = default_max_direction_kind_for_level(vocab.target_level);
   bank.reset();

   int n_any = 0;
   if (vocab.main_call_lists && vocab.number_of_calls &&
       vocab.main_call_lists[call_list_any]) {
      int total_any = vocab.number_of_calls[call_list_any];
      for (int i = 0; i < total_any; i++) {
         if (is_call_allowed(vocab, vocab.main_call_lists[call_list_any][i])) {
            n_any++;
         }
      }
   }

   // Pre-reserve flat pool vectors from empirical C4X vocabulary densities so
   // initialize() performs a single allocation per pool without overshoot.
   constexpr int kBaseReserveNodes = 31000;
   constexpr int kNodesPerCall = 20;
   constexpr int kMaxReserveNodes = 56000;
   constexpr int kBaseReserveItems = 3600;
   constexpr int kItemsPerCall = 2;
   constexpr int kMaxReserveItems = 6400;
   constexpr int kBaseReserveAliases = 400;
   constexpr int kMaxReserveAliases = 1200;

   int est_nodes =
      std::min(kMaxReserveNodes, kBaseReserveNodes + n_any * kNodesPerCall);
   int est_items =
      std::min(kMaxReserveItems, kBaseReserveItems + n_any * kItemsPerCall);
   pools.node_pool.reserve(est_nodes);
   pools.item_pool.reserve(est_items);
   pools.edge_pool.reserve(est_nodes);
   pools.exact_pool.reserve(est_items);
   pools.alias_sum_pool.reserve(
      std::min(kMaxReserveAliases, kBaseReserveAliases + n_any / 2));

   if (vocab.concept_descriptors && vocab.useful_concept_indices) {
      bank.wrapper_descs[WRAP_NONE] = nullptr;
      bank.wrapper_descs[WRAP_CROSS] =
         &vocab.concept_descriptors[vocab.useful_concept_indices[UC_cross]];
      bank.wrapper_descs[WRAP_MAGIC] =
         &vocab.concept_descriptors[vocab.useful_concept_indices[UC_magic]];
      bank.wrapper_descs[WRAP_GRAND] =
         &vocab.concept_descriptors[vocab.useful_concept_indices[UC_grand]];
      bank.wrapper_descs[WRAP_INTLK] =
         &vocab.concept_descriptors[vocab.useful_concept_indices[UC_intlk]];
      bank.wrapper_descs[WRAP_LEFT] =
         &vocab.concept_descriptors[vocab.useful_concept_indices[UC_left]];
   }

   std::vector<int> all_cl;
   std::vector<int> lvl_cl;
   if (vocab.concept_descriptors) {
      concept_kind end_marker = vocab.diagnostic_mode
                                ? marker_end_of_list
                                : concept_diagnose;
      for (int i = 0; ; i++) {
         const concept_descriptor *c = &vocab.concept_descriptors[i];
         if (c->kind == end_marker) break;
         all_cl.push_back(i);
         if (c->level <= vocab.target_level) {
            lvl_cl.push_back(i);
         }
         if (c->kind == concept_sequential && !bank.conc_sequential) {
            bank.conc_sequential = c;
         }
      }
   }
   bank.conc_sequential_cont = vocab.concept_sequential_cont;
   bank.all_concept_count = all_cl.size();
   bank.level_concept_count = lvl_cl.size();

   BuildScratch sc;
   sc.fatal_fn = vocab.fatal_error_fn;
   build_selector_tries(sc, pools, vocab, bank);
   build_number_and_fraction_tries(sc, pools, vocab, bank);
   build_direction_tries(sc, pools, vocab, bank);
   build_flat_menu_tries(sc, pools, vocab, bank);
   build_tagger_and_circcer_tries(sc, pools, vocab, bank);
   build_concept_trie_from_list(
      sc, pools, vocab, bank.level_concept_trie, lvl_cl);
   build_concept_trie_from_list(
      sc, pools, vocab, bank.level_pd_concept_trie, lvl_cl, true);
   build_call_trie(sc, pools, vocab, bank);
   build_postfix_repeat_trie(sc, pools, vocab, bank, all_cl);
   build_two_call_bank(sc, pools, vocab, bank.level_two_call, lvl_cl);
   if (all_cl.size() == lvl_cl.size()) {
      bank.all_concept_trie = bank.level_concept_trie;
      bank.all_pd_concept_trie = bank.level_pd_concept_trie;
      bank.all_two_call = bank.level_two_call;
   }
   else {
      build_concept_trie_from_list(
         sc, pools, vocab, bank.all_concept_trie, all_cl);
      build_concept_trie_from_list(
         sc, pools, vocab, bank.all_pd_concept_trie, all_cl, true);
      build_two_call_bank(sc, pools, vocab, bank.all_two_call, all_cl);
   }
   m_impl->initialized = true;
}


int NewParser::match(
   const NewParserQuery &query,
   NewParserOutput &out,
   NewParserCallbacks *callbacks)
{
   out.match_count = 0;
   out.exact_count = 0;
   out.yielding_matches = 0;
   out.min_yield_exact_count = 0;
   out.lowest_yield_depth = 9999;
   out.user_bracket_depth = 0;
   out.extended_bracket_depth = 0;
   out.space_ok = false;
   out.echo_stuff[0] = '\0';

   out.final_result.valid = false;
   out.final_result.exact = false;
   out.final_result.indent = false;
   out.final_result.match.kind = ui_call_select;
   out.final_result.match.index = 0;
   out.final_result.match.call_ptr = nullptr;
   out.final_result.match.concept_ptr = nullptr;
   out.final_result.match.packed_next_conc_or_subcall = nullptr;
   out.final_result.match.packed_secondary_subcall = nullptr;
   out.final_result.match.call_conc_options.initialize();

   if (!m_impl || !m_impl->initialized) return 0;

   const char *user = query.user_input ? query.user_input : "";
   int user_len = ::strlen(user);
   for (int i = 0; i < user_len; i++) {
      if (user[i] == '[') out.user_bracket_depth++;
      else if (user[i] == ']') out.user_bracket_depth--;
   }

   int eff_max_dir = (query.max_direction_kind > 0)
                     ? std::min(query.max_direction_kind,
                                direction_ENUM_EXTENT - 1)
                     : m_impl->default_max_dir;

   if (user_len == 0 && !query.showing) {
      out.match_count = compute_empty_menu_count(
         m_impl->bank, query.which_commands, query.allowing_all_concepts,
         eff_max_dir);
      return out.match_count;
   }

   ChartWorkspace &ws = m_impl->ws;
   ws.begin(
      m_impl->pools.fatal_fn, &m_impl->bank, user, user_len, query.which_commands,
      query.showing, query.can_cache_completed, query.for_space,
      query.allowing_all_concepts, query.two_couple_calling, eff_max_dir);

   ChartParseCollectors col;
   run_query_for_menu(ws, query.which_commands, col);

   std::deque<modifier_block> &arena =
      is_popup_menu(query.which_commands)
      ? m_impl->popup_ast_arena
      : m_impl->top_ast_arena;

   if (query.showing) {
      emit_showing_candidates(ws, query, col.shows, arena, callbacks, out);
      return out.match_count;
   }

   ChartExtAgg active = select_active_channel(
      ws, col, query.can_cache_completed, out.user_bracket_depth);
   if (active.total_count == 0) return 0;

   const uint32_t max_int = INT_MAX;
   out.match_count = (active.total_count > max_int) ? INT_MAX : active.total_count;
   out.exact_count = (active.exact_count > max_int) ? INT_MAX : active.exact_count;
   out.space_ok = active.space_ok;

   if (!active.lcp.empty()) {
      int elen = active.lcp.size();
      if (elen > INPUT_TEXTLINE_SIZE) elen = INPUT_TEXTLINE_SIZE;
      ::memcpy(out.echo_stuff, active.lcp.c_str(), elen);
      out.echo_stuff[elen] = '\0';
      for (int i = 0; i < elen; i++) {
         if (out.echo_stuff[i] == '[') out.extended_bracket_depth++;
         else if (out.echo_stuff[i] == ']') out.extended_bracket_depth--;
      }
   }

   out.lowest_yield_depth = active.min_yield;
   out.yielding_matches =
      (active.min_yield_count == 1 && active.total_count > 0)
      ? ((active.total_count - 1 > max_int) ? INT_MAX : active.total_count - 1)
      : 0;

   if (active.best_exact.valid()) {
      resolve_exact_tie(ws, active.best_exact, query, arena, callbacks, out);
   }
   else if (active.has_best_partial) {
      materialize_ast_to_result(
         ws, active.best_partial_ast, arena, out.final_result);
      out.final_result.exact = false;
      out.final_result.indent = active.best_partial_indent;
   }

   return out.match_count;
}
