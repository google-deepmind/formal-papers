module

public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.TuringDegree

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Data.PFun.Basic

/-!
# Unbounded Halting Runs, Use Functional, and Universal Use Program

This module develops the pure-computability unbounded halting and use semantics of single-oracle
programs (`TauCeti.Oracle.Single.Code`), establishing canonical partial-oracle answer tables,
unbounded halting runs, the partial use functional, the unbounded use principle, and a universal
use program computing `evalUse` uniformly across all total oracles.

## Main definitions

- `PaperLib.Oracle.Single.Code.partAnswers`: canonical `Option`-valued answer table of a partial
  oracle `O : ℕ →. ℕ`, bridging total functions `(O : ℕ →. ℕ)` and set oracles `A.oracle`.
- `PaperLib.Oracle.Single.Code.evalHalt`: unbounded halting computation `Part Halt` relative to a
  partial oracle `O : ℕ →. ℕ`.
- `PaperLib.Oracle.Single.Code.evalUse`: partial oracle use functional `Part ℕ` relative to
  `O : ℕ →. ℕ`.
- `PaperLib.Oracle.Single.Code.universalUse`: single oracle program computing `evalUse` uniformly
  across all total oracles.

## Main results

- `PaperLib.Oracle.Single.Code.map_output_evalHalt`,
  `PaperLib.Oracle.Single.Code.dom_evalHalt_iff`,
  `PaperLib.Oracle.Single.Code.dom_evalUse_iff`: output recovery and domain equivalences between
  `evalHalt`, `evalUse`, and `eval`.
- `PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use`,
  `PaperLib.Oracle.Single.Code.mem_evalHalt_of_forall_lt_use`,
  `PaperLib.Oracle.Single.Code.mem_evalHalt_of_eqOn`,
  `PaperLib.Oracle.Single.Code.eval_eq_and_evalUse_eq_of_eqOn`,
  `PaperLib.Oracle.Single.Code.le_of_mem_evalUse_of_evaln_isSome`: unbounded use principles under
  partial oracle extension, prefix agreement below the recorded use, and fuel upper bounds.
- `PaperLib.Oracle.Single.Code.exists_universalUse`,
  `PaperLib.Oracle.Single.Code.eval_universalUse`,
  `PaperLib.Oracle.Single.Code.recursiveIn₂_evalUse`,
  `PaperLib.Oracle.Single.Code.computableIn_use_of_dom`: uniform computability of the use
  functional relative to every total oracle.

## References

- [A. M. Turing, *Systems of Logic Based on Ordinals*][turing_1939] (Proc. London Math. Soc., 1939,
  DOI: 10.1112/plms/s2-45.1.161).
- [S. C. Kleene and E. L. Post, *The Upper Semi-Lattice of Degrees of Recursive
  Unsolvability*][kleene_post_1954] (Ann. of Math., 1954, DOI: 10.2307/1969708).
- [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (Springer-Verlag, 1987,
  DOI: 10.1007/978-3-662-02460-7).
- [P. Odifreddi, *Classical Recursion Theory*][odifreddi1989] (Elsevier, 1989,
  ISBN: 9780444872951).
- [R. I. Soare, *Turing Computability: Theory and Applications*][soare_2016] (Springer-Verlag,
  2016, DOI: 10.1007/978-3-642-31933-4).
-/

public section

open Encodable Denumerable Primrec

namespace PaperLib.Oracle.Single.Code

open TauCeti.Oracle.Single TauCeti.Oracle.Single.Code

/-! ### Partial-oracle answer tables, halting runs, and unbounded use -/

section EvalHaltUse

/-- Canonical `Option`-valued answer table of a partial oracle `O : ℕ →. ℕ`: returns
`some ((O z).get h)` when `O z` is defined (`h : (O z).Dom`) and `none` otherwise. -/
noncomputable def partAnswers (O : ℕ →. ℕ) (z : ℕ) : Option ℕ :=
  @Decidable.byCases (O z).Dom (Option ℕ) (Classical.propDecidable _)
    (fun h ↦ some ((O z).get h)) (fun _ ↦ none)

/-- Definitional expansion of `partAnswers`. -/
theorem partAnswers_def (O : ℕ →. ℕ) (z : ℕ) :
    partAnswers O z = @Decidable.byCases (O z).Dom (Option ℕ) (Classical.propDecidable _)
      (fun h ↦ some ((O z).get h)) (fun _ ↦ none) := by rfl

/-- At a defined oracle address `z`, `partAnswers O z` supplies `some ((O z).get h)`. -/
theorem partAnswers_eq_some_get {O : ℕ →. ℕ} {z : ℕ} (h : (O z).Dom) :
    partAnswers O z = some ((O z).get h) := by
  rw [partAnswers_def]
  cases Classical.propDecidable (O z).Dom with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

/-- `partAnswers O z` equals `some y` if and only if `y ∈ O z`. -/
@[simp, grind =]
theorem partAnswers_eq_some_iff {O : ℕ →. ℕ} {z y : ℕ} :
    partAnswers O z = some y ↔ y ∈ O z := by
  rw [partAnswers_def]
  cases Classical.propDecidable (O z).Dom with
  | isTrue h => simp [Decidable.byCases, Part.get_eq_iff_mem]
  | isFalse h =>
    simp only [Decidable.byCases, reduceCtorEq, false_iff]
    exact fun hy ↦ h (Part.dom_iff_mem.2 ⟨y, hy⟩)

/-- `partAnswers O z` equals `none` if and only if `O z` is undefined. -/
@[simp, grind =]
theorem partAnswers_eq_none_iff {O : ℕ →. ℕ} {z : ℕ} :
    partAnswers O z = none ↔ ¬ (O z).Dom := by
  rw [partAnswers_def]
  cases Classical.propDecidable (O z).Dom with
  | isTrue h => simp [Decidable.byCases, h]
  | isFalse h => simp [Decidable.byCases, h]

/-- `partAnswers O z` is defined (`isSome`) if and only if `(O z).Dom`. -/
@[simp, grind =]
theorem isSome_partAnswers_iff {O : ℕ →. ℕ} {z : ℕ} :
    (partAnswers O z).isSome ↔ (O z).Dom := by
  rw [← Option.ne_none_iff_isSome, Ne, partAnswers_eq_none_iff, not_not]

/-- For a total oracle `O : ℕ → ℕ`, `partAnswers` supplies `some (O z)` at every address. -/
@[simp]
theorem partAnswers_coe (O : ℕ → ℕ) :
    partAnswers (O : ℕ →. ℕ) = fun z ↦ some (O z) := by
  funext z; exact Option.ext fun y ↦ by simp [eq_comm (a := O z)]

/-- For a set oracle `A.oracle`, `partAnswers` agrees with `setAnswers A`. -/
@[simp]
theorem partAnswers_oracle (A : Set ℕ) :
    partAnswers A.oracle = setAnswers A := by
  funext z; exact Option.ext fun y ↦ by simp [eq_comm (a := A.indicator 1 z)]

/-- The nowhere-defined oracle has answer table `fun _ ↦ none`. -/
@[simp]
theorem partAnswers_none :
    partAnswers (fun _ ↦ Part.none) = fun _ ↦ none := by
  funext z; exact partAnswers_eq_none_iff.2 Part.not_none_dom

/-- Two partial oracles have equal answer tables on `S` if and only if they agree on `S`. -/
theorem eqOn_partAnswers_iff {O₁ O₂ : ℕ →. ℕ} {S : Set ℕ} :
    Set.EqOn (partAnswers O₁) (partAnswers O₂) S ↔ ∀ z ∈ S, O₁ z = O₂ z := by
  refine forall₂_congr fun z _ ↦ ?_
  rw [Option.ext_iff, Part.ext_iff]
  simp only [partAnswers_eq_some_iff]

/-- Mapping a partial oracle to its answer table is injective. -/
theorem partAnswers_injective : Function.Injective partAnswers := by
  intro O₁ O₂ h; funext z
  exact (eqOn_partAnswers_iff (S := Set.univ)).1 (h ▸ Set.eqOn_refl _ _) z trivial

/-- Two partial oracles have equal canonical answer tables if and only if they are equal. -/
@[simp]
theorem partAnswers_inj {O₁ O₂ : ℕ →. ℕ} :
    partAnswers O₁ = partAnswers O₂ ↔ O₁ = O₂ :=
  partAnswers_injective.eq_iff

/-- Unbounded halting evaluation of program `c` on input `n` relative to partial oracle `O`:
returns the unique `d : Halt` (output and use) produced by `evaln (partAnswers O) k c n` at any
sufficiently large fuel `k`. -/
noncomputable def evalHalt (O : ℕ →. ℕ) (c : Code) (n : ℕ) : Part Halt where
  Dom := ∃ d k, evaln (partAnswers O) k c n = some d
  get h := h.choose

/-- Definitional expansion of `evalHalt`. -/
theorem evalHalt_def (O : ℕ →. ℕ) (c : Code) (n : ℕ) :
    evalHalt O c n = ⟨∃ d k, evaln (partAnswers O) k c n = some d, fun h ↦ h.choose⟩ := by rfl

/-- Unbounded use of program `c` on input `n` relative to partial oracle `O`: one more than the
largest oracle address queried by a halting computation, or `0` if no query is made, and undefined
when `eval O c n` diverges. -/
noncomputable def evalUse (O : ℕ →. ℕ) (c : Code) (n : ℕ) : Part ℕ :=
  (evalHalt O c n).map Halt.use

/-- Definitional expansion of `evalUse`. -/
theorem evalUse_def (O : ℕ →. ℕ) (c : Code) (n : ℕ) :
    evalUse O c n = (evalHalt O c n).map Halt.use := by rfl

/-- A halting record `d` belongs to `evalHalt O c n` if and only if bounded evaluation
`evaln (partAnswers O) k c n` returns `some d` at some fuel `k`. -/
@[grind =]
theorem mem_evalHalt_iff {O : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt} :
    d ∈ evalHalt O c n ↔ ∃ k, evaln (partAnswers O) k c n = some d := by
  rw [evalHalt_def, Part.mem_mk_iff]
  refine ⟨fun ⟨h, hget⟩ ↦ hget ▸ h.choose_spec, ?_⟩
  · rintro ⟨k, hk⟩
    have hdom : ∃ d' k', evaln (partAnswers O) k' c n = some d' := ⟨d, k, hk⟩
    obtain ⟨k', hk'⟩ := hdom.choose_spec
    exact ⟨hdom, evaln_unique hk' hk⟩

/-- Characterization of `evalHalt` relative to a total oracle `O : ℕ → ℕ`. -/
theorem mem_evalHalt_coe_iff {O : ℕ → ℕ} {c : Code} {n : ℕ} {d : Halt} :
    d ∈ evalHalt (O : ℕ →. ℕ) c n ↔ ∃ k, evaln (fun z ↦ some (O z)) k c n = some d := by
  simp [mem_evalHalt_iff]

/-- Characterization of `evalHalt` relative to a set oracle `A.oracle`. -/
theorem mem_evalHalt_oracle_iff {A : Set ℕ} {c : Code} {n : ℕ} {d : Halt} :
    d ∈ evalHalt A.oracle c n ↔ ∃ k, evaln (setAnswers A) k c n = some d := by
  simp [mem_evalHalt_iff]

/-- Membership in `evalUse` is the `Halt.use` projection of `evalHalt`. -/
theorem mem_evalUse_iff {O : ℕ →. ℕ} {c : Code} {n u : ℕ} :
    u ∈ evalUse O c n ↔ ∃ d ∈ evalHalt O c n, d.use = u := by
  rw [evalUse_def, Part.mem_map_iff]

/-- Membership in `evalUse` in terms of bounded evaluation `evaln`. -/
theorem mem_evalUse_iff_exists_evaln {O : ℕ →. ℕ} {c : Code} {n u : ℕ} :
    u ∈ evalUse O c n ↔ ∃ k d, evaln (partAnswers O) k c n = some d ∧ d.use = u := by
  rw [mem_evalUse_iff]
  simp only [mem_evalHalt_iff]
  exact ⟨fun ⟨d, ⟨k, hk⟩, hu⟩ ↦ ⟨k, d, hk, hu⟩, fun ⟨k, d, hk, hu⟩ ↦ ⟨d, ⟨k, hk⟩, hu⟩⟩

/-- Projecting `evalHalt` to `Halt.output` recovers `eval`. -/
@[simp]
theorem map_output_evalHalt (O : ℕ →. ℕ) (c : Code) (n : ℕ) :
    (evalHalt O c n).map Halt.output = eval O c n := by
  ext y
  rw [Part.mem_map_iff, mem_eval_iff_exists_evaln (fun z w ↦ partAnswers_eq_some_iff)]
  simp only [mem_evalHalt_iff]
  exact ⟨fun ⟨d, ⟨k, hk⟩, hy⟩ ↦ ⟨k, d, hk, hy⟩, fun ⟨k, d, hk, hy⟩ ↦ ⟨d, ⟨k, hk⟩, hy⟩⟩

/-- The unbounded halting run `evalHalt O c n` is defined if and only if `eval O c n` is defined. -/
@[simp]
theorem dom_evalHalt_iff {O : ℕ →. ℕ} {c : Code} {n : ℕ} :
    (evalHalt O c n).Dom ↔ (eval O c n).Dom := by
  rw [← map_output_evalHalt O c n, Part.dom_iff_mem, Part.dom_iff_mem]
  simp only [Part.mem_map_iff]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d.output, d, hd, rfl⟩, fun ⟨_, d, hd, _⟩ ↦ ⟨d, hd⟩⟩

/-- The partial use functional `evalUse O c n` is defined if and only if `eval O c n` is defined. -/
@[simp]
theorem dom_evalUse_iff {O : ℕ →. ℕ} {c : Code} {n : ℕ} :
    (evalUse O c n).Dom ↔ (eval O c n).Dom := by
  rw [evalUse_def, Part.dom_iff_mem, ← dom_evalHalt_iff, Part.dom_iff_mem]
  simp only [Part.mem_map_iff]
  exact ⟨fun ⟨_, d, hd, _⟩ ↦ ⟨d, hd⟩, fun ⟨d, hd⟩ ↦ ⟨d.use, d, hd, rfl⟩⟩

/-- Every halting record in `evalHalt` has output in `eval`. -/
theorem output_mem_eval {O : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O c n) : d.output ∈ eval O c n := by
  rw [← map_output_evalHalt O c n]
  exact Part.mem_map Halt.output hd

/-- Every halting record in `evalHalt` has use in `evalUse`. -/
theorem use_mem_evalUse {O : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O c n) : d.use ∈ evalUse O c n :=
  mem_evalUse_iff.2 ⟨d, hd, rfl⟩

/-- A pair `⟨y, u⟩` belongs to `evalHalt O c n` if and only if `y ∈ eval O c n` and
`u ∈ evalUse O c n`. -/
theorem mk_mem_evalHalt_iff {O : ℕ →. ℕ} {c : Code} {n y u : ℕ} :
    (⟨y, u⟩ : Halt) ∈ evalHalt O c n ↔ y ∈ eval O c n ∧ u ∈ evalUse O c n := by
  refine ⟨fun hd ↦ ⟨output_mem_eval hd, use_mem_evalUse hd⟩, ?_⟩
  · rintro ⟨hy, hu⟩
    obtain ⟨d, hd, rfl⟩ := mem_evalUse_iff.1 hu
    obtain rfl : d.output = y := Part.mem_unique (output_mem_eval hd) hy
    exact hd

/-- When `eval O c n` converges, pairing its output and its use gives the unique halting record in
`evalHalt O c n`. -/
theorem mk_get_eval_mem_evalHalt {O : ℕ →. ℕ} {c : Code} {n : ℕ} (h : (eval O c n).Dom) :
    (⟨(eval O c n).get h, (evalUse O c n).get (dom_evalUse_iff.2 h)⟩ : Halt) ∈
      evalHalt O c n :=
  mk_mem_evalHalt_iff.2 ⟨Part.get_mem h, Part.get_mem (dom_evalUse_iff.2 h)⟩

/-- Evaluating `zero` halts immediately with output `0` and use `0`. -/
@[simp]
theorem evalHalt_zero (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O zero n = Part.some ⟨0, 0⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_some_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by
      cases k with | zero => simp at hk | succ k => exact (evaln_succ_zero_eq_some.1 hk).2,
    fun hd ↦ ⟨n + 1, evaln_succ_zero_eq_some.2 ⟨le_rfl, hd⟩⟩⟩

/-- Evaluating `succ` on `n` halts immediately with output `n + 1` and use `0`. -/
@[simp]
theorem evalHalt_succ (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O succ n = Part.some ⟨n + 1, 0⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_some_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by
      cases k with | zero => simp at hk | succ k => exact (evaln_succ_succ_eq_some.1 hk).2,
    fun hd ↦ ⟨n + 1, evaln_succ_succ_eq_some.2 ⟨le_rfl, hd⟩⟩⟩

/-- Evaluating `left` on `n` halts immediately with output `n.unpair.1` and use `0`. -/
@[simp]
theorem evalHalt_left (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O left n = Part.some ⟨n.unpair.1, 0⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_some_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by
      cases k with | zero => simp at hk | succ k => exact (evaln_succ_left_eq_some.1 hk).2,
    fun hd ↦ ⟨n + 1, evaln_succ_left_eq_some.2 ⟨le_rfl, hd⟩⟩⟩

/-- Evaluating `right` on `n` halts immediately with output `n.unpair.2` and use `0`. -/
@[simp]
theorem evalHalt_right (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O right n = Part.some ⟨n.unpair.2, 0⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_some_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by
      cases k with | zero => simp at hk | succ k => exact (evaln_succ_right_eq_some.1 hk).2,
    fun hd ↦ ⟨n + 1, evaln_succ_right_eq_some.2 ⟨le_rfl, hd⟩⟩⟩

/-- Evaluating `oracle` on `n` relative to `O` produces `(O n)` paired with use `n + 1`. -/
@[simp]
theorem evalHalt_oracle (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O oracle n = (O n).map fun y ↦ ⟨y, n + 1⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨-, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 hk
      exact ⟨y, partAnswers_eq_some_iff.1 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨n + 1, evaln_succ_oracle_eq_some.2 ⟨le_rfl, y, partAnswers_eq_some_iff.2 hy, rfl⟩⟩

/-- Evaluating `pair cf cg` on `n` pairs the subprogram outputs and takes the maximum of their
uses. -/
@[simp]
theorem evalHalt_pair (O : ℕ →. ℕ) (cf cg : Code) (n : ℕ) :
    evalHalt O (pair cf cg) n =
      (evalHalt O cf n).bind fun df ↦
        (evalHalt O cg n).map fun dg ↦ ⟨Nat.pair df.output dg.output, max df.use dg.use⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 hk
      exact ⟨df, ⟨k + 1, hdf⟩, dg, ⟨k + 1, hdg⟩, rfl⟩
  · rintro ⟨df, ⟨k₁, hdf⟩, dg, ⟨k₂, hdg⟩, rfl⟩
    have hn : n < k₁ := evaln_bound hdf
    exact ⟨max k₁ k₂ + 1, evaln_succ_pair_eq_some.2
      ⟨by omega, df, dg, evaln_mono (by omega) hdf, evaln_mono (by omega) hdg, rfl⟩⟩

/-- Evaluating `comp cf cg` on `n` feeds the output of `cg` into `cf` and takes the maximum of
their uses. -/
@[simp]
theorem evalHalt_comp (O : ℕ →. ℕ) (cf cg : Code) (n : ℕ) :
    evalHalt O (comp cf cg) n =
      (evalHalt O cg n).bind fun dg ↦
        (evalHalt O cf dg.output).map fun df ↦ ⟨df.output, max dg.use df.use⟩ := by
  ext d
  simp only [mem_evalHalt_iff, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 hk
      exact ⟨dg, ⟨k + 1, hdg⟩, df, ⟨k + 1, hdf⟩, rfl⟩
  · rintro ⟨dg, ⟨k₁, hdg⟩, df, ⟨k₂, hdf⟩, rfl⟩
    have hn : n < k₁ := evaln_bound hdg
    exact ⟨max k₁ k₂ + 1, evaln_succ_comp_eq_some.2
      ⟨by omega, dg, df, evaln_mono (by omega) hdg, evaln_mono (by omega) hdf, rfl⟩⟩

/-- The unbounded use of `zero` is `Part.some 0`. -/
@[simp]
theorem evalUse_zero (O : ℕ →. ℕ) (n : ℕ) : evalUse O zero n = Part.some 0 := by simp [evalUse_def]

/-- The unbounded use of `succ` is `Part.some 0`. -/
@[simp]
theorem evalUse_succ (O : ℕ →. ℕ) (n : ℕ) : evalUse O succ n = Part.some 0 := by simp [evalUse_def]

/-- The unbounded use of `left` is `Part.some 0`. -/
@[simp]
theorem evalUse_left (O : ℕ →. ℕ) (n : ℕ) : evalUse O left n = Part.some 0 := by simp [evalUse_def]

/-- The unbounded use of `right` is `Part.some 0`. -/
@[simp]
theorem evalUse_right (O : ℕ →. ℕ) (n : ℕ) :
    evalUse O right n = Part.some 0 := by simp [evalUse_def]

/-- The unbounded use of `oracle` on `n` is `n + 1` whenever `O n` is defined. -/
@[simp]
theorem evalUse_oracle (O : ℕ →. ℕ) (n : ℕ) :
    evalUse O oracle n = (O n).map fun _ ↦ n + 1 := by
  simp [evalUse_def, Part.map_map, Function.comp_def]

/-- The unbounded use of `pair cf cg` on `n` is the maximum of the uses of `cf` and `cg`. -/
@[simp]
theorem evalUse_pair (O : ℕ →. ℕ) (cf cg : Code) (n : ℕ) :
    evalUse O (pair cf cg) n = max <$> evalUse O cf n <*> evalUse O cg n := by
  simp [evalUse_def, Seq.seq, Part.map_eq_map, Part.bind_map, Part.map_bind, Part.map_map,
    Function.comp_def]

/-- The unbounded use of `comp cf cg` on `n` is the maximum of the use of `cg` on `n` and the use
of `cf` on the output of `cg`. -/
@[simp]
theorem evalUse_comp (O : ℕ →. ℕ) (cf cg : Code) (n : ℕ) :
    evalUse O (comp cf cg) n =
      (evalHalt O cg n).bind fun dg ↦ (evalUse O cf dg.output).map (max dg.use) := by
  simp [evalUse_def, Part.map_bind, Part.map_map, Function.comp_def]

end EvalHaltUse

/-! ### Unbounded use principle and the universal use program -/

section UnboundedUse

/-- **Bounded use principle under partial extension.** If `evaln σ k c n = some d` and every
defined answer of `σ` below `d.use` is preserved by `τ`, then `evaln τ k c n = some d`, even if
`τ` supplies additional answers at unqueried addresses below `d.use`. -/
theorem evaln_eq_some_of_forall_lt_use {σ τ : ℕ → Option ℕ} :
    ∀ {k : ℕ} {c : Code} {n : ℕ} {d : Halt},
      evaln σ k c n = some d →
      (∀ z < d.use, ∀ y, σ z = some y → τ z = some y) →
      evaln τ k c n = some d
  | 0, _, _, _, h, _ => by simp at h
  | k + 1, c, n, d, h, hστ => by
    induction c generalizing n d with
    | zero | succ | left | right =>
      simp only [evaln_succ_zero_eq_some, evaln_succ_succ_eq_some, evaln_succ_left_eq_some,
        evaln_succ_right_eq_some] at h ⊢
      exact h
    | oracle =>
      obtain ⟨hn, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 h
      exact evaln_succ_oracle_eq_some.2 ⟨hn, y, hστ n n.lt_succ_self y hy, rfl⟩
    | pair cf cg hf hg =>
      obtain ⟨hn, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      exact evaln_succ_pair_eq_some.2
        ⟨hn, df, dg,
          hf _ _ hdf fun z (hz : z < df.use) ↦ hστ z (hz.trans_le (le_max_left _ _)),
          hg _ _ hdg fun z (hz : z < dg.use) ↦ hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | comp cf cg hf hg =>
      obtain ⟨hn, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      exact evaln_succ_comp_eq_some.2
        ⟨hn, dg, df,
          hg _ _ hdg fun z (hz : z < dg.use) ↦ hστ z (hz.trans_le (le_max_left _ _)),
          hf _ _ hdf fun z (hz : z < df.use) ↦ hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | prec cf cg hf hg =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m := ⟨_, _, (Nat.pair_unpair n).symm⟩
      cases m with
      | zero =>
        obtain ⟨hn, h₀⟩ := evaln_succ_prec_zero_eq_some.1 h
        exact evaln_succ_prec_zero_eq_some.2 ⟨hn, hf _ _ h₀ hστ⟩
      | succ m =>
        obtain ⟨hn, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        exact evaln_succ_prec_succ_eq_some.2
          ⟨hn, di, d',
            evaln_eq_some_of_forall_lt_use hdi fun z (hz : z < di.use) ↦
              hστ z (hz.trans_le (le_max_left _ _)),
            hg _ _ hd' fun z (hz : z < d'.use) ↦ hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | rfind' cf hf =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m := ⟨_, _, (Nat.pair_unpair n).symm⟩
      obtain ⟨hn, dx, hdx, ⟨hx0, rfl⟩ | ⟨hx0, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact evaln_succ_rfind'_eq_some.2 ⟨hn, dx, hf _ _ hdx hστ, Or.inl ⟨hx0, rfl⟩⟩
      · exact evaln_succ_rfind'_eq_some.2
          ⟨hn, dx, hf _ _ hdx fun z (hz : z < dx.use) ↦ hστ z (hz.trans_le (le_max_left _ _)),
            Or.inr ⟨hx0, d',
              evaln_eq_some_of_forall_lt_use hd' fun z (hz : z < d'.use) ↦
                hστ z (hz.trans_le (le_max_right _ _)), rfl⟩⟩

/-- **Unbounded use principle under oracle extension.** If `d ∈ evalHalt O₁ c n` and every defined
value of `O₁` below `d.use` is also a value of `O₂`, then `d ∈ evalHalt O₂ c n`. -/
theorem mem_evalHalt_of_forall_lt_use {O₁ O₂ : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O₁ c n) (hO : ∀ z < d.use, ∀ y ∈ O₁ z, y ∈ O₂ z) :
    d ∈ evalHalt O₂ c n := by
  obtain ⟨k, hk⟩ := mem_evalHalt_iff.1 hd
  refine mem_evalHalt_iff.2 ⟨k, evaln_eq_some_of_forall_lt_use hk fun z hz y hy ↦ ?_⟩
  exact partAnswers_eq_some_iff.2 (hO z hz y (partAnswers_eq_some_iff.1 hy))

/-- **Unbounded use principle under prefix agreement.** If `d ∈ evalHalt O₁ c n` and `O₁` agrees
with `O₂` on `Set.Iio d.use`, then `d ∈ evalHalt O₂ c n`. -/
theorem mem_evalHalt_of_eqOn {O₁ O₂ : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O₁ c n) (hO : Set.EqOn O₁ O₂ (Set.Iio d.use)) :
    d ∈ evalHalt O₂ c n := by
  refine mem_evalHalt_of_forall_lt_use hd fun z hz y hy ↦ ?_
  have hz' : O₁ z = O₂ z := hO (Set.mem_Iio.2 hz)
  exact (Part.ext_iff.1 hz' y).1 hy

/-- If `d ∈ evalHalt O₁ c n` and `O₁` agrees with `O₂` below `d.use`, then `O₂` produces output
`d.output` and use `d.use`. -/
theorem eval_eq_and_evalUse_eq_of_eqOn {O₁ O₂ : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O₁ c n) (hO : Set.EqOn O₁ O₂ (Set.Iio d.use)) :
    eval O₂ c n = Part.some d.output ∧ evalUse O₂ c n = Part.some d.use := by
  have hd₂ : evalHalt O₂ c n = Part.some d := Part.eq_some_iff.2 (mem_evalHalt_of_eqOn hd hO)
  rw [← map_output_evalHalt, evalUse_def, hd₂]
  simp

/-- If `u ∈ evalUse O₁ c n` and `O₁` agrees with `O₂` below `u`, then `evalHalt` coincides for
`O₁` and `O₂` at `(c, n)`. -/
theorem evalHalt_eq_of_mem_evalUse_of_eqOn {O₁ O₂ : ℕ →. ℕ} {c : Code} {n u : ℕ}
    (hu : u ∈ evalUse O₁ c n) (hO : Set.EqOn O₁ O₂ (Set.Iio u)) :
    evalHalt O₁ c n = evalHalt O₂ c n := by
  obtain ⟨d, hd, rfl⟩ := mem_evalUse_iff.1 hu
  rw [Part.eq_some_iff.2 hd, Part.eq_some_iff.2 (mem_evalHalt_of_eqOn hd hO)]

/-- If `u ∈ evalUse O₁ c n` and `O₁` agrees with `O₂` below `u`, then
`eval O₁ c n = eval O₂ c n`. -/
theorem eval_eq_of_mem_evalUse_of_eqOn {O₁ O₂ : ℕ →. ℕ} {c : Code} {n u : ℕ}
    (hu : u ∈ evalUse O₁ c n) (hO : Set.EqOn O₁ O₂ (Set.Iio u)) :
    eval O₁ c n = eval O₂ c n := by
  rw [← map_output_evalHalt O₁ c n, ← map_output_evalHalt O₂ c n,
    evalHalt_eq_of_mem_evalUse_of_eqOn hu hO]

/-- A halting run with zero use succeeds unchanged relative to every partial oracle `O₂`. -/
theorem mem_evalHalt_of_use_eq_zero (O₂ : ℕ →. ℕ) {O₁ : ℕ →. ℕ} {c : Code} {n : ℕ} {d : Halt}
    (hd : d ∈ evalHalt O₁ c n) (huse : d.use = 0) :
    d ∈ evalHalt O₂ c n :=
  mem_evalHalt_of_eqOn hd fun z hz ↦ absurd (Set.mem_Iio.1 hz) (by omega)

/-- If `evaln (partAnswers O) k c x` succeeds at fuel `k`, every value of `evalUse O c x` is at
most `k`. -/
theorem le_of_mem_evalUse_of_evaln_isSome {O : ℕ →. ℕ} {k : ℕ} {c : Code} {x u : ℕ}
    (hk : (evaln (partAnswers O) k c x).isSome) (hu : u ∈ evalUse O c x) : u ≤ k := by
  obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨k', d, hd, rfl⟩ := mem_evalUse_iff_exists_evaln.1 hu
  obtain rfl : d = d₀ := evaln_unique hd hd₀
  exact evaln_use_le hd₀

private theorem exists_code_of_primrec_nat {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ O n, eval O c n = Part.some (g n) :=
  (exists_forall_eval_eq_of_partrec (Nat.Partrec.of_primrec (Primrec.nat_iff.1 hg))).imp
    fun _ h O n ↦ by simp [h O]

private theorem exists_code_prefix_answers :
    ∃ c : Code, ∀ (O : ℕ → ℕ) a k,
      eval (O : ℕ →. ℕ) c (Nat.pair a k) = Part.some (encode ((List.range k).map O)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2])) <|
    Primrec.encode.comp <| list_append.comp ((Primrec.ofNat _).comp (fst.comp Primrec.unpair))
      (list_cons.comp (snd.comp Primrec.unpair) (const []))
  refine ⟨prec zero (comp cs (pair (comp right right) (comp oracle (comp left right)))),
    fun O a k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eval_prec_succ, ih]
    simp [hcs, Seq.seq, List.range_succ]

private theorem exists_code_prefix_apply {g : ℕ × ℕ × List ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) n k,
      eval (O : ℕ →. ℕ) c (Nat.pair n k) = Part.some (g (n, k, (List.range k).map O)) := by
  obtain ⟨ca, hca⟩ := exists_code_prefix_answers
  obtain ⟨cg, hcg⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ g (m.unpair.1.unpair.1, m.unpair.1.unpair.2, ofNat (List ℕ) m.unpair.2)) <|
    hg.comp <| (fst.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))).pair <|
      (snd.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))).pair <|
        (Primrec.ofNat _).comp (snd.comp Primrec.unpair)
  refine ⟨comp cg (pair (pair left right) ca), fun O n k ↦ ?_⟩
  simp [hca, hcg, Seq.seq]

private def universalUseRun (p : ℕ × ℕ × List ℕ) : Option Halt :=
  evaln (fun z ↦ p.2.2[z]?) p.2.1 (ofNat Code p.1.unpair.1) p.1.unpair.2

private theorem primrec_universalUseRun : Primrec universalUseRun :=
  primrec_evaln_list.comp <| (snd.comp snd).pair <| (fst.comp snd).pair <|
    ((Primrec.ofNat _).comp (fst.comp (Primrec.unpair.comp fst))).pair
      (snd.comp (Primrec.unpair.comp fst))

/-- Existence of a single program computing `evalUse` uniformly across all total oracles. -/
theorem exists_universalUse :
    ∃ u : Code, ∀ (O : ℕ → ℕ) (e x : ℕ),
      eval (O : ℕ →. ℕ) u (Nat.pair e x) = evalUse (O : ℕ →. ℕ) (ofNat Code e) x := by
  obtain ⟨t, ht⟩ := exists_code_prefix_apply
    (g := fun p ↦ bif (universalUseRun p).isSome then 0 else 1)
    (Primrec.cond (option_isSome.comp primrec_universalUseRun) (const 0) (const 1))
  obtain ⟨r, hr⟩ := exists_code_prefix_apply
    (g := fun p ↦ ((universalUseRun p).map Halt.use).getD 0)
    (option_getD.comp (option_map primrec_universalUseRun (Halt.primrec_use.comp snd).to₂)
      (const 0))
  refine ⟨comp r (pair (pair left right) (comp (rfind' t) (pair (pair left right) zero))),
    fun O e x ↦ Part.ext fun u ↦ ?_⟩
  set R : ℕ → Option Halt :=
    fun k ↦ evaln (fun z ↦ ((List.range k).map O)[z]?) k (ofNat Code e) x with hR
  have hrun (k : ℕ) : universalUseRun (Nat.pair e x, k, (List.range k).map O) = R k := by
    simp only [universalUseRun, Nat.unpair_pair, hR]
  have hid : eval (O : ℕ →. ℕ) (pair left right) (Nat.pair e x) = Part.some (Nat.pair e x) := by
    simp
  have hsearch :
      eval (O : ℕ →. ℕ) (comp (rfind' t) (pair (pair left right) zero)) (Nat.pair e x) =
        Nat.rfind fun k ↦ Part.some (R k).isSome := by
    have hp : (fun k ↦ Part.some !decide (R k = none) : ℕ →. Bool) =
        fun k ↦ Part.some (R k).isSome :=
      funext fun k ↦ by cases R k <;> rfl
    simp [ht, hrun, hp, Part.map_id', -List.getElem?_map]
  have huse (k : ℕ) : eval (O : ℕ →. ℕ) r (Nat.pair (Nat.pair e x) k) =
      Part.some (((R k).map Halt.use).getD 0) := by
    rw [hr, hrun]
  rw [eval_comp]
  constructor
  · intro h
    obtain ⟨m, hm, hu⟩ := Part.mem_bind_iff.1 h
    obtain ⟨n, hn, k, hk, rfl⟩ := mem_eval_pair.1 hm
    rw [hid, Part.mem_some_iff] at hn
    subst hn
    obtain ⟨hk, -⟩ := Nat.mem_rfind.1 (hsearch ▸ hk)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (Part.mem_some_iff.1 hk).symm
    rw [huse, Part.mem_some_iff, hd] at hu
    have hd' : evaln (partAnswers (O : ℕ →. ℕ)) k (ofNat Code e) x = some d := by
      rwa [partAnswers_coe, ← evaln_range_map]
    exact mem_evalUse_iff.2 ⟨d, mem_evalHalt_iff.2 ⟨k, hd'⟩, hu.symm⟩
  · intro h
    obtain ⟨d, hdHalt, rfl⟩ := mem_evalUse_iff.1 h
    obtain ⟨k, hd'⟩ := mem_evalHalt_iff.1 hdHalt
    rw [partAnswers_coe] at hd'
    have hRk (m : ℕ) : R m = evaln (fun z ↦ some (O z)) m (ofNat Code e) x :=
      evaln_range_map O m (ofNat Code e) x
    have hd : R k = some d := (hRk k).trans hd'
    have hex : ∃ k, (R k).isSome := ⟨k, by simp [hd]⟩
    obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
    have hd₀' : evaln (fun z ↦ some (O z)) (Nat.find hex) (ofNat Code e) x = some d₀ :=
      (hRk (Nat.find hex)).symm.trans hd₀
    obtain rfl : d₀ = d := evaln_unique hd₀' hd'
    refine Part.mem_bind (mem_eval_pair.2 ⟨_, by rw [hid]; exact Part.mem_some _, _,
      hsearch ▸ Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec hex).symm, fun hj ↦
        Part.mem_some_iff.2 (by simpa using Nat.find_min hex hj)⟩, rfl⟩) ?_
    rw [huse, hd₀]
    simp

/-- A **universal use program**: relative to every total oracle `O : ℕ → ℕ`, on input
`Nat.pair e x` it searches for the least fuel `k` at which `evaln` of the program numbered `e`
succeeds against `O 0, …, O (k - 1)` and outputs the recorded use `Halt.use`. -/
noncomputable def universalUse : Code :=
  exists_universalUse.choose

/-- Definitional expansion of `universalUse`. -/
theorem universalUse_def : universalUse = exists_universalUse.choose := by rfl

/-- Relative to every total oracle `O : ℕ → ℕ`, `universalUse` computes `evalUse` of
`ofNat Code e` on `x` from `Nat.pair e x`. -/
@[simp]
theorem eval_universalUse (O : ℕ → ℕ) (e x : ℕ) :
    eval (O : ℕ →. ℕ) universalUse (Nat.pair e x) =
      evalUse (O : ℕ →. ℕ) (ofNat Code e) x :=
  exists_universalUse.choose_spec O e x

/-- Evaluating `universalUse` at `Nat.pair (encode c) x` computes `evalUse` of `c` at `x`. -/
theorem eval_universalUse_encode (O : ℕ → ℕ) (c : Code) (x : ℕ) :
    eval (O : ℕ →. ℕ) universalUse (Nat.pair (encode c) x) =
      evalUse (O : ℕ →. ℕ) c x := by simp

/-- Relative to every set oracle `A.oracle`, `universalUse` computes `evalUse A.oracle`. -/
theorem eval_universalUse_oracle (A : Set ℕ) (e x : ℕ) :
    eval A.oracle universalUse (Nat.pair e x) = evalUse A.oracle (ofNat Code e) x := by
  have hA : A.oracle = ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext A.oracle_apply
  rw [hA, eval_universalUse]

/-- **Use evaluation is recursive in a total oracle**, uniformly in the program and input. -/
theorem recursiveIn₂_evalUse (O : ℕ → ℕ) :
    RecursiveIn₂ {(O : ℕ →. ℕ)} (evalUse (O : ℕ →. ℕ)) := by
  refine (recursiveIn_eval _ universalUse).of_eq fun n ↦ ?_
  conv_lhs => rw [← Nat.pair_unpair n, eval_universalUse]
  simp [Part.map_id']

/-- For a fixed program `c` and total oracle `O`, `evalUse (O : ℕ →. ℕ) c` is recursive in `O`. -/
theorem recursiveIn_evalUse (O : ℕ → ℕ) (c : Code) :
    Nat.RecursiveIn {(O : ℕ →. ℕ)} (evalUse (O : ℕ →. ℕ) c) := by
  have hpair : Nat.Primrec fun x : ℕ ↦ Nat.pair (encode c) x :=
    Primrec.nat_iff.1 (Primrec₂.natPair.comp (Primrec.const (encode c)) Primrec.id)
  exact ((recursiveIn_eval (O : ℕ →. ℕ) universalUse).comp_primrec hpair).of_eq fun x ↦
    eval_universalUse_encode O c x

/-- If program `c` is total relative to a total oracle `O`, its use function is total `O`-computable
(`ComputableIn {(O : ℕ →. ℕ)}`). -/
theorem computableIn_use_of_dom {O : ℕ → ℕ} {c : Code}
    (hdom : ∀ x, (eval (O : ℕ →. ℕ) c x).Dom) :
    ComputableIn {(O : ℕ →. ℕ)}
      (fun x ↦ (evalUse (O : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (hdom x))) :=
  RecursiveIn.iff_nat.2 ((recursiveIn_evalUse O c).of_eq fun _ ↦ by simp)

/-- If program `c` is total relative to a set oracle `A.oracle`, its use function is total
`A.oracle`-computable (`ComputableIn {A.oracle}`). -/
theorem computableIn_use_oracle_of_dom {A : Set ℕ} {c : Code}
    (hdom : ∀ x, (eval A.oracle c x).Dom) :
    ComputableIn {A.oracle}
      (fun x ↦ (evalUse A.oracle c x).get (dom_evalUse_iff.2 (hdom x))) := by
  have hA : A.oracle = ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext A.oracle_apply
  have hdom' : ∀ x, (eval ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) c x).Dom := hA ▸ hdom
  simpa [← hA] using computableIn_use_of_dom hdom'

end UnboundedUse

end PaperLib.Oracle.Single.Code
