# Winning Probability Spectra of Balanced Nontransitive Triples of Dice with a Fixed Number of Faces

Jin Xu · [Preprint v2](https://doi.org/10.5281/zenodo.25635100) · [ORCID](https://orcid.org/0009-0006-3097-0405)

This MIT-licensed snapshot collects the unmodified declaration and proof
bodies of all 29 modules of the v2 archive in one Lean module. It follows
the same dependency order as the standalone statements. This lets Lean
share its generated pattern matchers identically in both compilation units.
Each named section in Solution corresponds to the original file of that
name. The project uses Lean 4.37.1 and Std. Run `lake build Solution` for
the proofs. The comparator checks all 218 public theorems, including the
auxiliary lemmas. The separate [Challenge](Challenge.lean) has only Std
as an import. Its placeholders mark the statements to compare. They are
absent from the [Solution](Solution.lean) and all its dependencies.

A word records the owner of each label in increasing order. The cyclic
win counts are counts of ordered pairs in that word. Integer inequalities
encode the floors involving the golden ratio. The article map also points
to the examples and supplementary results in the reproduction package.

All 29 Lean sources and 218 theorem statements are unchanged from
[v1](https://doi.org/10.5281/zenodo.25633480). Challenge and Solution
retain the module labels and exact bytes of the
[v1 proof snapshot](https://github.com/XenoAmess/dice-spectra-palomar/tree/5cc2961e6669eae80105e52feff55b24ecbcbd52).

OpenAI Codex was used extensively for the mathematical arguments, writing,
proofs, scripts and preparation of these statements. The metadata describes
the formalization and its scope. A preflight is separate from registration.

## Article map

| ID | Source | Statement | Declarations in the Dice namespace |
| --- | --- | --- | --- |
| T1 | Theorem 1, Proposition 11 and equation (16) | Equal-size endpoint and maximin | `maximin`, `endpoint_spec`, `test_iff`, `feasible_iff`, `prefix_threshold`, `maximum_minimum`, `endpoint_feasible` |
| T2 | Theorem 1, proof in Section 3 | Equal-size spectrum and nonemptiness | `spectrum_iff`, `nonempty_iff`, `spectrum_add_two`, `spectrum_three`, `spectrum_four`, `spectrum_small_empty`, `spectrum_nonempty`, `box_lift`, `sum_lift`, `lower_lift`, `upper_lift`, `lower_zero`, `upper_zero`, `spectrum_six`, `length_two`, `wins_cat`, `scan_spec`, `equal_scores`, `test_iff`, `feasible_iff`, `feasible_mono`, `maximin`, `endpoint_spec`, `spectrum_six_iff` |
| T3 | Theorem 3, first part, and Lemma 6 | Fixed first two scores, interval for the third | `two_scores`, `interpolate`, `fibre_interval`, `scores_iff`, `complement`, `Transfer.cross`, `Transfer.boxCons`, `Transfer.gap_balance`, `Transfer.hi_down`, `Transfer.lo_down`, `Transfer.lo_hi`, `Transfer.lower_upper`, `Transfer.raise_one`, `Transfer.drop_one`, `Transfer.gap_zero`, `Transfer.lower_sum`, `Transfer.mono_second`, `Transfer.raise_sum`, `sum_bound`, `one_sided`, `dominated`, `down_closed` |
| T4 | Theorem 3, second part, and Lemma 7 | Coordinatewise dominance and uniform sharpness of the quarter bound | `central_pair`, `down_closed`, `dominated`, `one_sided`, `best_one_sided`, `Transfer.lower_sum`, `Transfer.raise_sum`, `sharp_constant`, `sharp_family`, `sum_copies`, `flat_spec`, `flat_lower`, `four_product`, `quarter_bound`, `quarter_sharp` |
| T5 | Theorem 4, equations (3) and (5) | Unequal-size probability grid and endpoint | `Lattice.strict_iff`, `Lattice.endpoint_iff`, `Lattice.at_iff`, `Lattice.spectrum_iff`, `Lattice.rate_iff`, `Lattice.pos`, `Lattice.transfer_ratio`, `Lattice.equal_ratios`, `Lattice.strict_half`, `Lattice.bounds`, `Lattice.greatest_iff`, `Lattice.exact_score` |
| T6 | Sections 1–2, definitions of scores and encoding | Word and ordered-pair semantics | `encoding`, `word_length`, `labels_length`, `wins_pairs`, `all_pairs`, `scattered_pairs`, `displayed_words`, `labels_ge`, `add_min`, `below_all` |
| T7 | Section 2, equation (4) and Lemma 5 | Exact comparison intervals for fixed slot multisets | `extract_slots`, `Construct.fixed_iff`, `Construct.at_slots`, `Construct.interval`, `slots_realize`, `Construct.positions_length`, `Construct.perm_sum`, `Construct.sum_succ`, `Construct.positions_scores`, `Construct.insert_same`, `Construct.insert_other`, `Construct.cut`, `Construct.row_bounds`, `Construct.bounds`, `Construct.seed`, `Construct.add_wins`, `Construct.positions_box`, `Construct.add_low_c`, `Construct.positions_bounds` |
| T8 | Proposition 11 and equations (14)–(16) | Prefix recurrence, reversal, recovery, endpoint table, word size and operation bound | `best_spec`, `scores_reverse`, `scores_best_iff`, `table_bound`, `row_complement`, `complement`, `diagonal_bound`, `reached_step`, `lt_maximum`, `lt_guard`, `lt_extend`, `wins_snoc`, `reverse_count`, `Trace.fits_iff`, `Trace.first_iff`, `Trace.recover_spec`, `Trace.endpoint_table`, `Work.cell_charge`, `Work.cell_sound`, `Work.stored`, `Work.word_bits`, `Work.grid_index`, `Work.grid_test`, `Work.bill_bound`, `Work.total`, `best_one_sided`, `prefix_threshold` |
| T9 | Section 6 and Table 1, six-faced entry | Six-sided obstruction and full spectrum | `six_obstruction`, `six_infeasible`, `spectrum_six`, `spectrum_six_iff`, `six_rounding`, `slotsDP_six_22`, `two_steps`, `rect`, `line_sum`, `six_indices` |
| S1 | Theorem 3, sharpness proof in Section 3 | Exact one-faced middle interval used in the sharpness example | `singleton_middle`, `binary_lower`, `quarter_sharp`, `lo_binary`, `lo_binary_one`, `sharp_family` |
| S2 | Table 1 and REPRODUCE.md, Gap recurrence | Slot recurrence and boundary checks for three through eight faces | `slotsDP_iff`, `bracket`, `example_three`, `example_four`, `example_five`, `example_six`, `example_seven`, `example_eight`, `recurrences_agree`, `someLe_iff`, `strip_length`, `strip_sum`, `strip_box`, `sum_le_box`, `strip_bound`, `hi_zero`, `hi_succ`, `strip_upper`, `upper_bound`, `pad_length`, `strip_pad`, `pad_box`, `zeros_box`, `slotsDP_six_22`, `six_rounding` |
| T10 | REPRODUCE.md, The family with face counts 4, 6 and c | Exact spectrum for (4,6,c), all positive c | `family_bound`, `family_witness`, `family_iff`, `upper_cons`, `slopes` |
| T11 | Theorem 2, Section 4, Lemma 8, equations (1), (6)–(8) | Quadratic golden bound and integer band for the endpoint | `golden_exists`, `Golden.top`, `feasible_chord`, `chord_area`, `feasible_golden`, `square_lower`, `endpoint_band`, `excess`, `rectangle_sum`, `triple_cost`, `pair_cost`, `pick_points`, `falling`, `third_cost`, `feasible_cover`, `taller`, `column_area`, `diagram_iff`, `average_chord`, `no_chord_above` |
| T12 | Theorem 2, Sections 4.1 and 5.1–5.3, Lemmas 9–10, equations (9)–(13) | Exact criterion for attaining precisely the lower end of that band, including n = 15 | `feasible_cover`, `shape_sorted`, `split_impossible`, `diagonal_excludes`, `fifteen_cover`, `small_excludes`, `beats_floor`, `plateau_iff`, `endpoint_fifteen`, `endpoint_dvd`, `fifteen_cap`, `small_census`, `point_lines`, `count_lines`, `integral_cut`, `split_limit`, `line_totals`, `count_step`, `short_chord`, `end_chord`, `chord_height`, `small_left`, `rectangle`, `narrow_cases`, `fifteen_line`, `allTo_get`, `small_ok`, `sorted_excluded` |
| T13 | Theorem 2, Section 5.4 | Arbitrarily large n with a loss of at least n/4 grid positions and arbitrarily large n with no loss | `pell_large`, `gap_sequence`, `zero_sequence`, `linear_gap`, `zero_gap`, `pell_pair`, `gap_witness` |
