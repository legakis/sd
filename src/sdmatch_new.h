// -*- mode:c++; indent-tabs-mode:nil; c-basic-offset:3; fill-column:88 -*-

#ifndef SDMATCH_NEW_H
#define SDMATCH_NEW_H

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

// Note: Callers must include "sd.h" before this header (following the
// convention of mapcachefile.h and sdprint.h).

#include <stdint.h>
#include <vector>

// Negative menu codes accepted by `NewParserQuery::which_commands`.
// These match `matcher_class::e_match_*` without coupling `NewParser` to
// `sdmatch.h`.
enum NewParserMenuKind {
   e_np_startup_commands = -1,
   e_np_resolve_commands = -2,
   e_np_selectors        = -3,
   e_np_directions       = -4,
   e_np_taggers          = -8,   // 4 classes: -8 .. -5 (NUM_TAGGER_CLASSES).
   e_np_circcer          = -9,
   e_np_number           = -10
};

// Self-contained RAII command parser vocabulary, query/result structs, and
// multi-instance API.
//
// Usage & Multi-Level Design:
//   Each `NewParser` owns its own packed trie pools, build scratch (freed at
//   the end of `initialize()`), per-query 2D chart workspaces, and returned
//   `modifier_block` arenas, with zero static/global mutable state inside
//   `sdmatch_new.cpp`. Multiple `NewParser` objects -- including instances at
//   different `dance_level`s created via `make_session_new_parser_vocab(lvl)`
//   from a loaded C4X/`all` session -- may coexist and run syntactic parses
//   concurrently, and `~NewParser()` releases all memory cleanly.
//
// Remaining Caveats (When Legacy `Sd` Globals Are Left Unchanged):
//   1. Setup-specific call menus (`call_list_1x8` .. `call_list_qtag`) for
//      calls with higher-level `modifier_level` clauses: Filtering a C4X
//      database by `call->the_defn.level <= target_level` is exact on
//      `call_list_any`, concepts, taggers, circcers, and directions. However,
//      if a lower-level call has an extra higher-level alternate definition
//      clause (`modifier_level` in `sdinit.cpp` / `sdbasic.cpp`), `open_session`
//      at C4X may have included that call in a formation sub-menu where only
//      that higher-level clause works.
//   2. Engine-backed call verification (`NewParserCallbacks::verify_tree`):
//      Pure syntax parsing, Tab/Space completion, `!` unverified listings,
//      and AST construction are completely isolated and safe across
//      independent instances. Only `?` verified listings and rare equal-yield
//      exact-tie disambiguation invoke `callbacks->verify_tree()`, which calls
//      `Sd`'s single-instance choreography engine (`configuration::history`,
//      `parse_state`, `calling_level`). Pass `callbacks == nullptr` for pure
//      syntactic parsing with zero engine state touched.

//   3. Multi-call sequences (`a ; b ; c`): `Sd`'s `concept_sequential` is binary
//      (`fraction_info(2)`), so 3+ calls nest right-associatively as
//      `seq(a, seq(b, c))`. Whole-call concepts (`stable`, `as couples`, etc.)
//      work for any length, but fractional/part-based concepts (`1/3`,
//      `initially`, `finally`) see 2 parts rather than N. True N-part sequences
//      require extending `Sd`'s engine (`modifier_block`, `parse_block`,
//      `do_concept_sequential`, and `sdutil.cpp`).

struct NewParserVocab {
   dance_level target_level;
   bool no_c3x;
   bool diagnostic_mode;

   call_with_name **const *main_call_lists;
   const int *number_of_calls;
   call_with_name **const *tagger_calls;
   const uint32_t *number_of_taggers;
   const circcer_object *circcer_calls;
   uint32_t number_of_circcers;

   const concept_descriptor *concept_descriptors;
   const concept_table_item *concept_kinds;
   const int *useful_concept_indices;

   const selector_item *selector_list;
   const Cstring *selector_menu_list;
   const direction_item *direction_names;
   const Cstring *cardinals;
   const Cstring *ordinals;

   const Cstring *startup_commands;
   const start_select_kind *startup_command_values;
   int num_startup_commands;
   const Cstring *resolve_command_strings;
   int number_of_resolve_commands;
   const Cstring *command_commands;
   int num_command_commands;

   void (*fatal_error_fn)(const char *msg);
};

struct NewParserQuery {
   const char *user_input;
   int which_commands;
   bool showing;
   bool verify;
   bool only_extension;
   // True for Tab/Space completion; false when evaluating Enter/disambiguation.
   bool can_cache_completed;
   bool for_space;
   bool allowing_all_concepts;
   bool two_couple_calling;
   int max_direction_kind;

   NewParserQuery() :
      user_input(""),
      which_commands(0),
      showing(false),
      verify(false),
      only_extension(true),
      can_cache_completed(false),
      for_space(false),
      allowing_all_concepts(false),
      two_couple_calling(false),
      max_direction_kind(0)
   {}
};

struct NewParserOutput {
   int match_count;
   int exact_count;
   int yielding_matches;
   int min_yield_exact_count;
   int lowest_yield_depth;
   int user_bracket_depth;
   int extended_bracket_depth;
   bool space_ok;
   char echo_stuff[INPUT_TEXTLINE_SIZE + 1];
   match_result final_result;
};

struct SDLIB_API NewParserCallbacks {
   virtual ~NewParserCallbacks() {}
   virtual bool verify_tree(const modifier_block *tree) = 0;
   virtual bool on_show_candidate(
      const match_result &cand_result,
      const char *full_extension,
      int match_count_so_far,
      int exact_count_so_far,
      bool replace_input = false,
      bool pre_verified = false) = 0;
};

class SDLIB_API NewParser {
public:
   struct MemoryStats {
      uint32_t num_nodes;
      uint32_t num_items;
      uint32_t num_edges;
      uint32_t num_exact_refs;
      uint32_t num_alias_summaries;
      uint64_t active_trie_bytes;
      uint64_t reserved_trie_bytes;
   };

   NewParser();
   ~NewParser();
   NewParser(const NewParser &) = delete;
   NewParser &operator=(const NewParser &) = delete;
   NewParser(NewParser &&other) noexcept;
   NewParser &operator=(NewParser &&other) noexcept;

   void initialize(const NewParserVocab &vocab);
   void reset();
   bool is_initialized() const;
   dance_level target_level() const;
   int default_max_direction_kind() const;
   MemoryStats memory_stats() const;

   int match(
      const NewParserQuery &query,
      NewParserOutput &out,
      NewParserCallbacks *callbacks = nullptr);

private:
   struct Impl;
   Impl *m_impl;
};

extern SDLIB_API NewParserVocab make_session_new_parser_vocab(
   dance_level level = calling_level);

extern bool compare_modifier_trees(const modifier_block *a, const modifier_block *b);
extern void snapshot_modifier_tree(
   const modifier_block *root,
   std::vector<modifier_block> &storage);

#endif   /* SDMATCH_NEW_H */
