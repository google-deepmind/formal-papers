module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Helly's Selection Theorems and Infinite-Dimensional Counterexample

This module establishes Helly's first selection theorem for pointwise bounded sequences of monotone
or antitone real-valued functions on `ℝ` and on compact intervals `Set.Icc a b`, extends it to
functions of bounded Jordan variation taking values in any finite-dimensional real Banach space
(preserving the sharp `Filter.liminf` variation bound), and exhibits a canonical
infinite-dimensional counterexample in `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- `Monotone.exists_subseq_tendsto_of_pointwise_bound`,
  `Antitone.exists_subseq_tendsto_of_pointwise_bound`, `Monotone.exists_subseq_tendsto`,
  `Antitone.exists_subseq_tendsto`, `Monotone.exists_subseq_tendsto_of_mapsTo`,
  `Antitone.exists_subseq_tendsto_of_mapsTo`: whole-line Helly selection for monotone and antitone
  sequences.
- `MonotoneOn.exists_subseq_tendsto_Icc`, `AntitoneOn.exists_subseq_tendsto_Icc`,
  `MonotoneOn.exists_subseq_tendsto_Icc_of_mapsTo`,
  `AntitoneOn.exists_subseq_tendsto_Icc_of_mapsTo`: compact-interval Helly selection for monotone
  and antitone sequences.
- `BoundedVariationOn.exists_subseq_tendsto_univ`, `BoundedVariationOn.exists_subseq_tendsto_Icc`,
  `BoundedVariationOn.exists_nonconst_bounded_eVariationOn_Icc`: finite-dimensional Banach-space
  Helly selection on `Set.univ` and `Set.Icc a b`.
- `BoundedVariationOn.hellyHilbertCounterexample`,
  `BoundedVariationOn.not_exists_subseq_tendsto_hellyHilbertCounterexample_of_ne_zero`,
  `BoundedVariationOn.not_exists_subseq_tendsto_hellyHilbertCounterexample_Icc`:
  infinite-dimensional Hilbert-space counterexample in `lp (fun _ : ℕ ↦ ℝ) 2`.
-/

public section

open Set Filter
open scoped ENNReal NNReal Topology

/-! ### Helly's First Selection Theorem for Monotone and Antitone Sequences -/

section HellyMonotone

private theorem exists_subseq_tendsto_of_countable_abs_le {D : Set ℝ} (hD : D.Countable)
    {g : ℕ → ℝ → ℝ} {B : ℝ → ℝ} (hB : ∀ n, ∀ x ∈ D, |g n x| ≤ B x) :
    ∃ (ψ : ℕ → ℕ) (l : ℝ → ℝ), StrictMono ψ ∧
      ∀ x ∈ D, Tendsto (fun k ↦ g (ψ k) x) atTop (𝓝 (l x)) := by
  classical
  have : Countable D := hD.to_subtype
  let P : Set (D → ℝ) := Set.pi univ fun d : D ↦ Icc (-B d.val) (B d.val)
  have hP_seq : IsSeqCompact P := (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact
  have hmem : ∀ n, (fun d : D ↦ g n d.val) ∈ P := fun n d _ ↦ abs_le.mp (hB n d.val d.property)
  obtain ⟨l₀, -, ψ, hψ_mono, hψ_tendsto⟩ := hP_seq hmem
  refine ⟨ψ, fun x ↦ if hx : x ∈ D then l₀ ⟨x, hx⟩ else 0, hψ_mono, fun x hx ↦ ?_⟩
  dsimp only; rw [dite_eq_left hx]
  exact (tendsto_pi_nhds.mp hψ_tendsto) ⟨x, hx⟩

private theorem limsup_le_liminf_of_monotone_of_tendsto_rat {u : ℕ → ℝ → ℝ} {B : ℝ → ℝ}
    {l : ℝ → ℝ} (hmono : ∀ k, Monotone (u k)) (hB : ∀ k x, |u k x| ≤ B x)
    (hrat : ∀ x ∈ range (Rat.cast : ℚ → ℝ), Tendsto (fun k ↦ u k x) atTop (𝓝 (l x)))
    {x y : ℝ} (hxy : x < y) :
    limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k y) atTop := by
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  have hq_tendsto : Tendsto (fun k ↦ u k q) atTop (𝓝 (l q)) := hrat q ⟨q, rfl⟩
  have hsup_le : limsup (fun k ↦ u k x) atTop ≤ limsup (fun k ↦ u k q) atTop :=
    limsup_le_limsup (Eventually.of_forall fun k ↦ hmono k hxq.le)
      (isBoundedUnder_of ⟨-B x, fun k ↦ (abs_le.mp (hB k x)).1⟩).isCobounded_le
      (isBoundedUnder_of ⟨B q, fun k ↦ (abs_le.mp (hB k q)).2⟩)
  have hinf_le : liminf (fun k ↦ u k q) atTop ≤ liminf (fun k ↦ u k y) atTop :=
    liminf_le_liminf (Eventually.of_forall fun k ↦ hmono k hqy.le)
      (isBoundedUnder_of ⟨-B q, fun k ↦ (abs_le.mp (hB k q)).1⟩)
      (isBoundedUnder_of ⟨B y, fun k ↦ (abs_le.mp (hB k y)).2⟩).isCobounded_ge
  rw [hq_tendsto.limsup_eq] at hsup_le
  rw [hq_tendsto.liminf_eq] at hinf_le
  exact hsup_le.trans hinf_le

namespace Monotone

/-- **Whole-line Helly selection theorem for monotone sequences under pointwise boundedness**: if
`f : ℕ → ℝ → ℝ` is a sequence of globally monotone nondecreasing functions that is pointwise
bounded (`∀ x, ∃ M, ∀ n, |f n x| ≤ M`), then there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and a globally monotone nondecreasing function `g : ℝ → ℝ` such that
`f (φ k) x → g x` as `k → ∞` for every `x : ℝ`. -/
theorem exists_subseq_tendsto_of_pointwise_bound {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, Monotone (f n)) (hB : ∀ x, ∃ M, ∀ n, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ Monotone g ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  classical
  choose B hB using hB
  have hB' : ∀ n x, |f n x| ≤ B x := fun n x ↦ hB x n
  obtain ⟨ψ, l₀, hψ_mono, hl₀⟩ := exists_subseq_tendsto_of_countable_abs_le
    (countable_range (Rat.cast : ℚ → ℝ)) (fun n x _ ↦ hB' n x)
  let u : ℕ → ℝ → ℝ := fun k ↦ f (ψ k)
  have hu_mono : ∀ k, Monotone (u k) := fun k ↦ hmono (ψ k)
  have hu_B : ∀ k x, |u k x| ≤ B x := fun k x ↦ hB' (ψ k) x
  let S : Set ℝ := {x : ℝ | liminf (fun k ↦ u k x) atTop < limsup (fun k ↦ u k x) atTop}
  have hS_count : S.Countable := by
    have hxS : ∀ x : S, liminf (fun k ↦ u k x.val) atTop < limsup (fun k ↦ u k x.val) atTop :=
      fun x ↦ x.property
    let r : S → ℚ := fun x ↦ (exists_rat_btwn (hxS x)).choose
    have hr : ∀ x : S,
        liminf (fun k ↦ u k x.val) atTop < r x ∧ (r x : ℝ) < limsup (fun k ↦ u k x.val) atTop :=
      fun x ↦ (exists_rat_btwn (hxS x)).choose_spec
    have hstrict : StrictMono r := fun x y hxy ↦
      Rat.cast_lt.mp <| (hr x).2.trans <|
        (limsup_le_liminf_of_monotone_of_tendsto_rat hu_mono hu_B hl₀ hxy).trans_lt (hr y).1
    have : Countable S := hstrict.injective.countable
    exact to_countable S
  obtain ⟨χ, l₁, hχ_mono, hl₁⟩ := exists_subseq_tendsto_of_countable_abs_le hS_count
    (fun k x _ ↦ hu_B k x)
  let g : ℝ → ℝ := fun x ↦ if x ∈ S then l₁ x else liminf (fun k ↦ u k x) atTop
  have hconv : ∀ x : ℝ, Tendsto (fun k ↦ f (ψ (χ k)) x) atTop (𝓝 (g x)) := by
    intro x; dsimp [g]; split_ifs with hxS
    · exact hl₁ x hxS
    · have hle : limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k x) atTop := not_lt.mp hxS
      have hut : Tendsto (fun k ↦ u k x) atTop (𝓝 (liminf (fun k ↦ u k x) atTop)) :=
        tendsto_of_le_liminf_of_limsup_le le_rfl hle
          (isBoundedUnder_of ⟨B x, fun k ↦ (abs_le.mp (hu_B k x)).2⟩)
          (isBoundedUnder_of ⟨-B x, fun k ↦ (abs_le.mp (hu_B k x)).1⟩)
      exact hut.comp hχ_mono.tendsto_atTop
  refine ⟨ψ ∘ χ, g, hψ_mono.comp hχ_mono, fun x y hxy ↦ ?_, hconv⟩
  exact le_of_tendsto_of_tendsto (hconv x) (hconv y)
    (Eventually.of_forall fun k ↦ hmono (ψ (χ k)) hxy)

/-- **Whole-line Helly selection theorem for uniformly bounded monotone sequences**: if
`f : ℕ → ℝ → ℝ` is a sequence of globally monotone nondecreasing functions satisfying
`|f n x| ≤ M` for all `n` and `x`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ`
and a globally monotone nondecreasing function `g : ℝ → ℝ` with `|g x| ≤ M` everywhere such that
`f (φ k) x → g x` for every `x : ℝ`. -/
theorem exists_subseq_tendsto {f : ℕ → ℝ → ℝ} {M : ℝ}
    (hmono : ∀ n, Monotone (f n)) (hM : ∀ n x, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Monotone g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ :=
    exists_subseq_tendsto_of_pointwise_bound hmono fun x ↦ ⟨M, fun n ↦ hM n x⟩
  refine ⟨φ, g, hφ, hg, fun x ↦ ?_, hconv⟩
  exact _root_.le_of_tendsto (hconv x).abs (Eventually.of_forall fun k ↦ hM (φ k) x)

/-- **Whole-line Helly selection theorem for range-bounded monotone sequences**: if each `f n` is
monotone nondecreasing and maps `ℝ` into `Set.Icc c d`, then there exist a strictly increasing
subsequence `φ : ℕ → ℕ` and a monotone nondecreasing limit `g : ℝ → ℝ` mapping `ℝ` into
`Set.Icc c d` such that `f (φ k) x → g x` for every `x : ℝ`. -/
theorem exists_subseq_tendsto_of_mapsTo {c d : ℝ} {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, Monotone (f n)) (hmaps : ∀ n, MapsTo (f n) univ (Icc c d)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Monotone g ∧ MapsTo g univ (Icc c d) ∧
      ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := exists_subseq_tendsto_of_pointwise_bound hmono fun x ↦
    ⟨max |c| |d|, fun n ↦ abs_le_max_abs_abs (hmaps n (mem_univ x)).1 (hmaps n (mem_univ x)).2⟩
  refine ⟨φ, g, hφ, hg, fun x _ ↦ ?_, hconv⟩
  exact isClosed_Icc.mem_of_tendsto (hconv x)
    (Eventually.of_forall fun k ↦ hmaps (φ k) (mem_univ x))

end Monotone

namespace Antitone

/-- **Whole-line Helly selection theorem for antitone sequences under pointwise boundedness**: if
`f : ℕ → ℝ → ℝ` is a sequence of globally antitone functions that is pointwise bounded
(`∀ x, ∃ M, ∀ n, |f n x| ≤ M`), then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and
a globally antitone function `g : ℝ → ℝ` such that `f (φ k) x → g x` as `k → ∞` for every
`x : ℝ`. -/
theorem exists_subseq_tendsto_of_pointwise_bound {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, Antitone (f n)) (hB : ∀ x, ∃ M, ∀ n, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ Antitone g ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  have hB_neg : ∀ x, ∃ M, ∀ n, |-f n x| ≤ M := fun x ↦ by
    obtain ⟨M, hM⟩ := hB x; exact ⟨M, fun n ↦ by rw [abs_neg]; exact hM n⟩
  obtain ⟨φ, g, hφ, hg, hconv⟩ :=
    Monotone.exists_subseq_tendsto_of_pointwise_bound (fun n ↦ (hanti n).neg) hB_neg
  refine ⟨φ, fun x ↦ -g x, hφ, hg.neg, fun x ↦ ?_⟩
  simpa only [neg_neg] using (hconv x).neg

/-- **Whole-line Helly selection theorem for uniformly bounded antitone sequences**: if
`f : ℕ → ℝ → ℝ` is a sequence of globally antitone functions satisfying `|f n x| ≤ M` for all `n`
and `x`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a globally antitone
function `g : ℝ → ℝ` with `|g x| ≤ M` everywhere such that `f (φ k) x → g x` for every `x : ℝ`. -/
theorem exists_subseq_tendsto {f : ℕ → ℝ → ℝ} {M : ℝ}
    (hanti : ∀ n, Antitone (f n)) (hM : ∀ n x, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Antitone g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ :=
    exists_subseq_tendsto_of_pointwise_bound hanti fun x ↦ ⟨M, fun n ↦ hM n x⟩
  refine ⟨φ, g, hφ, hg, fun x ↦ ?_, hconv⟩
  exact _root_.le_of_tendsto (hconv x).abs (Eventually.of_forall fun k ↦ hM (φ k) x)

/-- **Whole-line Helly selection theorem for range-bounded antitone sequences**: if each `f n` is
antitone and maps `ℝ` into `Set.Icc c d`, then there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and an antitone limit `g : ℝ → ℝ` mapping `ℝ` into `Set.Icc c d` such that
`f (φ k) x → g x` for every `x : ℝ`. -/
theorem exists_subseq_tendsto_of_mapsTo {c d : ℝ} {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, Antitone (f n)) (hmaps : ∀ n, MapsTo (f n) univ (Icc c d)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Antitone g ∧ MapsTo g univ (Icc c d) ∧
      ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := exists_subseq_tendsto_of_pointwise_bound hanti fun x ↦
    ⟨max |c| |d|, fun n ↦ abs_le_max_abs_abs (hmaps n (mem_univ x)).1 (hmaps n (mem_univ x)).2⟩
  refine ⟨φ, g, hφ, hg, fun x _ ↦ ?_, hconv⟩
  exact isClosed_Icc.mem_of_tendsto (hconv x)
    (Eventually.of_forall fun k ↦ hmaps (φ k) (mem_univ x))

end Antitone

namespace MonotoneOn

/-- **Helly's selection theorem for monotone sequences on `Set.Icc a b`**: if `f : ℕ → ℝ → ℝ` is
monotone nondecreasing on `Set.Icc a b` and uniformly bounded in absolute value by `M` on
`Set.Icc a b`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a function
`g : ℝ → ℝ` monotone nondecreasing on `Set.Icc a b` with `|g x| ≤ M` on `Set.Icc a b` such that
`f (φ k) x → g x` for every `x ∈ Set.Icc a b` (for arbitrary `a, b : ℝ`, without assuming
`a ≤ b`). -/
theorem exists_subseq_tendsto_Icc {a b M : ℝ} {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Icc a b)) (hM : ∀ n, ∀ x ∈ Icc a b, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ MonotoneOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, |g x| ≤ M) ∧
      ∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba]
    exact ⟨id, 0, strictMono_id, fun _ hx ↦ hx.elim, by simp, by simp⟩
  · let cl : ℝ → ℝ := fun x ↦ max a (min b x)
    have hcl_mono : Monotone cl := fun _ _ hxy ↦ max_le_max_left a (min_le_min_left b hxy)
    have hcl_mem : ∀ x, cl x ∈ Icc a b := fun x ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hcl_id : ∀ x ∈ Icc a b, cl x = x := fun x hx ↦ by
      dsimp [cl]; rw [min_eq_right hx.2, max_eq_right hx.1]
    obtain ⟨φ, g, hφ, hg, hgM, hconv⟩ := Monotone.exists_subseq_tendsto
      (f := fun n x ↦ f n (cl x))
      (fun n x y hxy ↦ hmono n (hcl_mem x) (hcl_mem y) (hcl_mono hxy))
      (fun n x ↦ hM n (cl x) (hcl_mem x))
    refine ⟨φ, g, hφ, hg.monotoneOn _, fun x _ ↦ hgM x, fun x hx ↦ ?_⟩
    simpa only [hcl_id x hx] using hconv x

/-- **Helly's selection theorem for range-bounded monotone sequences on `Set.Icc a b`**: if each
`f n` is monotone nondecreasing on `Set.Icc a b` and maps `Set.Icc a b` into `Set.Icc c d`, then
there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a function `g : ℝ → ℝ` monotone
nondecreasing on `Set.Icc a b` mapping `Set.Icc a b` into `Set.Icc c d` such that
`f (φ k) x → g x` for every `x ∈ Set.Icc a b`. -/
theorem exists_subseq_tendsto_Icc_of_mapsTo {a b c d : ℝ} {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Icc a b)) (hmaps : ∀ n, MapsTo (f n) (Icc a b) (Icc c d)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ MonotoneOn g (Icc a b) ∧
      MapsTo g (Icc a b) (Icc c d) ∧
      ∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, -, hconv⟩ := exists_subseq_tendsto_Icc (M := max |c| |d|) hmono
    (fun n x hx ↦ abs_le_max_abs_abs (hmaps n hx).1 (hmaps n hx).2)
  refine ⟨φ, g, hφ, hg, fun x hx ↦ ?_, hconv⟩
  exact isClosed_Icc.mem_of_tendsto (hconv x hx) (Eventually.of_forall fun k ↦ hmaps (φ k) hx)

end MonotoneOn

namespace AntitoneOn

/-- **Helly's selection theorem for antitone sequences on `Set.Icc a b`**: if `f : ℕ → ℝ → ℝ` is
antitone on `Set.Icc a b` and uniformly bounded in absolute value by `M` on `Set.Icc a b`, then
there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a function `g : ℝ → ℝ` antitone on
`Set.Icc a b` with `|g x| ≤ M` on `Set.Icc a b` such that `f (φ k) x → g x` for every
`x ∈ Set.Icc a b`. -/
theorem exists_subseq_tendsto_Icc {a b M : ℝ} {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Icc a b)) (hM : ∀ n, ∀ x ∈ Icc a b, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ AntitoneOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, |g x| ≤ M) ∧
      ∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, hgM, hconv⟩ :=
    MonotoneOn.exists_subseq_tendsto_Icc (f := fun n x ↦ -f n x) (fun n ↦ (hanti n).neg)
      (fun n x hx ↦ by rw [abs_neg]; exact hM n x hx)
  refine ⟨φ, fun x ↦ -g x, hφ, hg.neg, fun x hx ↦ by rw [abs_neg]; exact hgM x hx, fun x hx ↦ ?_⟩
  simpa only [neg_neg] using (hconv x hx).neg

/-- **Helly's selection theorem for range-bounded antitone sequences on `Set.Icc a b`**: if each
`f n` is antitone on `Set.Icc a b` and maps `Set.Icc a b` into `Set.Icc c d`, then there exist a
strictly increasing subsequence `φ : ℕ → ℕ` and a function `g : ℝ → ℝ` antitone on `Set.Icc a b`
mapping `Set.Icc a b` into `Set.Icc c d` such that `f (φ k) x → g x` for every
`x ∈ Set.Icc a b`. -/
theorem exists_subseq_tendsto_Icc_of_mapsTo {a b c d : ℝ} {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Icc a b)) (hmaps : ∀ n, MapsTo (f n) (Icc a b) (Icc c d)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ AntitoneOn g (Icc a b) ∧
      MapsTo g (Icc a b) (Icc c d) ∧
      ∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, g, hφ, hg, -, hconv⟩ := exists_subseq_tendsto_Icc (M := max |c| |d|) hanti
    (fun n x hx ↦ abs_le_max_abs_abs (hmaps n hx).1 (hmaps n hx).2)
  refine ⟨φ, g, hφ, hg, fun x hx ↦ ?_, hconv⟩
  exact isClosed_Icc.mem_of_tendsto (hconv x hx) (Eventually.of_forall fun k ↦ hmaps (φ k) hx)

end AntitoneOn

end HellyMonotone

/-! ### Finite-Dimensional Banach-Space Helly Selection and Hilbert-Space Counterexample -/

namespace BoundedVariationOn

private theorem exists_subseq_tendsto_univ_real {f : ℕ → ℝ → ℝ} {x₀ M : ℝ} {V : ℝ≥0}
    (hM : ∀ n, |f n x₀| ≤ M) (hV : ∀ n, eVariationOn (f n) univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  have hbv : ∀ n, BoundedVariationOn (f n) univ :=
    fun n ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hV n)
  let q : ℕ → ℝ → ℝ := fun n ↦ variationOnFromTo (f n) univ x₀
  let p : ℕ → ℝ → ℝ := fun n ↦ q n + f n
  have hq_mono : ∀ n, Monotone (q n) := fun n ↦
    monotoneOn_univ.mp (variationOnFromTo.monotoneOn (hbv n).locallyBoundedVariationOn (mem_univ _))
  have hp_mono : ∀ n, Monotone (p n) := fun n ↦
    monotoneOn_univ.mp
      (variationOnFromTo.add_self_monotoneOn (hbv n).locallyBoundedVariationOn (mem_univ _))
  have htoReal : ∀ n, (eVariationOn (f n) univ).toReal ≤ V := fun n ↦
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hV n)).trans_eq (ENNReal.coe_toReal (r := V))
  have hq_B : ∀ n x, |q n x| ≤ (V : ℝ) := fun n x ↦
    (variationOnFromTo.abs_le_eVariationOn (hbv n)).trans (htoReal n)
  have hp_B : ∀ n x, |p n x| ≤ M + 2 * (V : ℝ) := fun n x ↦ by
    have hinc : |f n x - f n x₀| ≤ (V : ℝ) := by
      rw [← Real.dist_eq]
      exact ((hbv n).dist_le (mem_univ x) (mem_univ x₀)).trans (htoReal n)
    have hfx : |f n x| ≤ M + (V : ℝ) := by
      calc
        |f n x| = |(f n x - f n x₀) + f n x₀| := by ring_nf
        _ ≤ |f n x - f n x₀| + |f n x₀| := abs_add_le _ _
        _ ≤ (V : ℝ) + M := add_le_add hinc (hM n)
        _ = M + (V : ℝ) := add_comm _ _
    calc
      |q n x + f n x| ≤ |q n x| + |f n x| := abs_add_le _ _
      _ ≤ (V : ℝ) + (M + (V : ℝ)) := add_le_add (hq_B n x) hfx
      _ = M + 2 * (V : ℝ) := by ring
  obtain ⟨φ₁, p_lim, hφ₁, -, -, hp_conv⟩ := Monotone.exists_subseq_tendsto hp_mono hp_B
  obtain ⟨φ₂, q_lim, hφ₂, -, -, hq_conv⟩ := Monotone.exists_subseq_tendsto
    (f := fun k ↦ q (φ₁ k)) (fun k ↦ hq_mono (φ₁ k)) (fun k x ↦ hq_B (φ₁ k) x)
  refine ⟨φ₁ ∘ φ₂, p_lim - q_lim, hφ₁.comp hφ₂, fun x ↦ ?_⟩
  have hp_sub : Tendsto (fun k ↦ p (φ₁ (φ₂ k)) x) atTop (𝓝 (p_lim x)) :=
    (hp_conv x).comp hφ₂.tendsto_atTop
  simpa only [Function.comp_apply, Pi.sub_apply, p, Pi.add_apply, add_sub_cancel_left]
    using hp_sub.sub (hq_conv x)

private theorem exists_subseq_tendsto_univ_fin (d : ℕ) {f : ℕ → ℝ → Fin d → ℝ}
    {x₀ M : ℝ} {V : ℝ≥0} (hM : ∀ n i, |f n x₀ i| ≤ M)
    (hV : ∀ n i, eVariationOn (fun x ↦ f n x i) univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → Fin d → ℝ),
      StrictMono φ ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  induction d with
  | zero =>
      exact ⟨id, fun _ ↦ Fin.elim0, strictMono_id, fun _ ↦ tendsto_pi_nhds.mpr fun i ↦ i.elim0⟩
  | succ d ih =>
      obtain ⟨φ₁, g_init, hφ₁, hconv_init⟩ := ih
        (f := fun n x j ↦ f n x j.castSucc) (fun n j ↦ hM n j.castSucc) (fun n j ↦ hV n j.castSucc)
      obtain ⟨φ₂, g_last, hφ₂, hconv_last⟩ := exists_subseq_tendsto_univ_real
        (f := fun k x ↦ f (φ₁ k) x (Fin.last d))
        (fun k ↦ hM (φ₁ k) (Fin.last d)) (fun k ↦ hV (φ₁ k) (Fin.last d))
      refine ⟨φ₁ ∘ φ₂, fun x ↦ Fin.snoc (g_init x) (g_last x), hφ₁.comp hφ₂, fun x ↦ ?_⟩
      refine tendsto_pi_nhds.mpr (Fin.lastCases ?_ fun j ↦ ?_)
      · simpa only [Function.comp_apply, Fin.snoc_last] using hconv_last x
      · have hj := (tendsto_pi_nhds.mp (hconv_init x) j).comp hφ₂.tendsto_atTop
        simpa only [Function.comp_def, Fin.snoc_castSucc] using hj

/-- **Whole-line Helly selection theorem in finite-dimensional Banach spaces**: let `E` be a
finite-dimensional real normed vector space, and let `f : ℕ → ℝ → E` satisfy `‖f n x₀‖ ≤ M` at some
anchor `x₀ : ℝ` and `eVariationOn (f n) Set.univ ≤ V` for all `n : ℕ`. Then there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and a limit map `g : ℝ → E` of bounded variation on `Set.univ`
such that `f (φ k) x → g x` for every `x : ℝ`, with sharp variation bound
`eVariationOn g Set.univ ≤ Filter.liminf (fun k ↦ eVariationOn (f (φ k)) Set.univ) Filter.atTop`
and `eVariationOn g Set.univ ≤ V`. -/
theorem exists_subseq_tendsto_univ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℕ → ℝ → E} {x₀ M : ℝ} {V : ℝ≥0}
    (hM : ∀ n, ‖f n x₀‖ ≤ M) (hV : ∀ n, eVariationOn (f n) univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → E), StrictMono φ ∧ BoundedVariationOn g univ ∧
      (∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) ∧
      eVariationOn g univ ≤ Filter.liminf (fun k ↦ eVariationOn (f (φ k)) univ) atTop ∧
      eVariationOn g univ ≤ V := by
  let e : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ := (Module.finBasis ℝ E).equivFunL
  let eL : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ := e.toContinuousLinearMap
  let K : ℝ≥0 := ‖eL‖₊
  have hM_coord : ∀ n i, |e (f n x₀) i| ≤ (K : ℝ) * max M 0 := fun n i ↦ by
    calc
      |e (f n x₀) i| = ‖eL (f n x₀) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖eL (f n x₀)‖ := norm_le_pi_norm (eL (f n x₀)) i
      _ ≤ (K : ℝ) * ‖f n x₀‖ := eL.le_opNorm (f n x₀)
      _ ≤ (K : ℝ) * max M 0 := by gcongr; exact (hM n).trans (le_max_left M 0)
  have hV_coord : ∀ n i, eVariationOn (fun x ↦ e (f n x) i) univ ≤ K * V := fun n i ↦ by
    have hlip : LipschitzWith K (fun y : E ↦ e y i) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, ← Pi.sub_apply, ← map_sub, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm (eL (x - y)) i).trans
          ((eL.le_opNorm (x - y)).trans_eq (by rw [coe_nnNorm, dist_eq_norm]))
    have hcomp := hlip.lipschitzOnWith.comp_eVariationOn_le (g := f n) (mapsTo_univ (f n) univ)
    calc
      eVariationOn (fun x ↦ e (f n x) i) univ ≤ (K : ℝ≥0∞) * eVariationOn (f n) univ := by
        simpa only [Function.comp_def] using hcomp
      _ ≤ (K : ℝ≥0∞) * (V : ℝ≥0∞) := by gcongr; exact hV n
      _ = ↑(K * V) := (ENNReal.coe_mul K V).symm
  obtain ⟨φ, g₀, hφ, hconv₀⟩ := exists_subseq_tendsto_univ_fin (Module.finrank ℝ E)
    (f := fun n x ↦ e (f n x)) hM_coord hV_coord
  let g : ℝ → E := fun x ↦ e.symm (g₀ x)
  have hconv : ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := fun x ↦ by
    simpa only [Function.comp_def, g, e.symm_apply_apply] using
      (e.symm.continuous.tendsto (g₀ x)).comp (hconv₀ x)
  have hliminf : eVariationOn g univ ≤ Filter.liminf (fun k ↦ eVariationOn (f (φ k)) univ) atTop :=
    TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall fun _ ↦ le_rfl)
      fun x _ ↦ hconv x
  have hleV : eVariationOn g univ ≤ V :=
    (TauCeti.eVariationOn_le_liminf_of_eventually_le (u := fun _ ↦ (V : ℝ≥0∞))
      (Eventually.of_forall fun k ↦ hV (φ k)) (fun x _ ↦ hconv x)).trans_eq
        (liminf_const (V : ℝ≥0∞))
  exact ⟨φ, g, hφ, ne_top_of_le_ne_top ENNReal.coe_ne_top hleV, hconv, hliminf, hleV⟩

/-- **Compact-interval Helly selection theorem in finite-dimensional Banach spaces**: let `E` be a
finite-dimensional real normed vector space, let `a, b : ℝ` (without assuming `a ≤ b`), and let
`f : ℕ → ℝ → E` satisfy `‖f n a‖ ≤ M` and `eVariationOn (f n) (Set.Icc a b) ≤ V` for all `n : ℕ`.
Then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a limit map `g : ℝ → E` of
bounded variation on `Set.Icc a b` such that `f (φ k) x → g x` for every `x ∈ Set.Icc a b`, with
sharp variation bound
`eVariationOn g (Set.Icc a b) ≤`
`Filter.liminf (fun k ↦ eVariationOn (f (φ k)) (Set.Icc a b)) Filter.atTop`
and `eVariationOn g (Set.Icc a b) ≤ V`. -/
theorem exists_subseq_tendsto_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℕ → ℝ → E} {a b M : ℝ} {V : ℝ≥0}
    (hM : ∀ n, ‖f n a‖ ≤ M) (hV : ∀ n, eVariationOn (f n) (Icc a b) ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → E), StrictMono φ ∧ BoundedVariationOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) ∧
      eVariationOn g (Icc a b) ≤ Filter.liminf (fun k ↦ eVariationOn (f (φ k)) (Icc a b)) atTop ∧
      eVariationOn g (Icc a b) ≤ V := by
  rcases lt_or_ge b a with hba | hab
  · refine ⟨id, 0, strictMono_id, ?_, ?_, ?_, ?_⟩ <;> simp [Icc_eq_empty_of_lt hba]
  · let cl : ℝ → ℝ := fun x ↦ max a (min b x)
    have hcl_mono : Monotone cl := fun _ _ hxy ↦ max_le_max_left a (min_le_min_left b hxy)
    have hcl_maps : MapsTo cl univ (Icc a b) := fun x _ ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hcl_id : ∀ x ∈ Icc a b, cl x = x := fun x hx ↦ by
      dsimp [cl]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hM' : ∀ n, ‖f n (cl a)‖ ≤ M := by
      simpa only [hcl_id a (left_mem_Icc.mpr hab)] using hM
    have hV' : ∀ n, eVariationOn (fun x ↦ f n (cl x)) univ ≤ V := fun n ↦
      (eVariationOn.comp_le_of_monotoneOn (f n) cl (hcl_mono.monotoneOn univ) hcl_maps).trans (hV n)
    obtain ⟨φ, g, hφ, -, hconv_univ, -, -⟩ :=
      exists_subseq_tendsto_univ (f := fun n x ↦ f n (cl x)) hM' hV'
    have hconv : ∀ x ∈ Icc a b, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := fun x hx ↦ by
      simpa only [hcl_id x hx] using hconv_univ x
    have hliminf :
        eVariationOn g (Icc a b) ≤ Filter.liminf (fun k ↦ eVariationOn (f (φ k)) (Icc a b)) atTop :=
      TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall fun _ ↦ le_rfl) hconv
    have hleV : eVariationOn g (Icc a b) ≤ V :=
      (TauCeti.eVariationOn_le_liminf_of_eventually_le (u := fun _ ↦ (V : ℝ≥0∞))
        (Eventually.of_forall fun k ↦ hV (φ k)) hconv).trans_eq (liminf_const (V : ℝ≥0∞))
    exact ⟨φ, g, hφ, ne_top_of_le_ne_top ENNReal.coe_ne_top hleV, hconv, hliminf, hleV⟩

/-- Active non-vacuity witness on any nontrivial real normed space `E` and nondegenerate interval
`[a, b]` (`a < b`): there exists a sequence of non-constant paths `f : ℕ → ℝ → E` with uniformly
bounded anchor norms and uniformly bounded finite total variation on `Set.Icc a b`. -/
theorem exists_nonconst_bounded_eVariationOn_Icc (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {a b : ℝ} (hab : a < b) :
    ∃ (f : ℕ → ℝ → E) (M : ℝ) (V : ℝ≥0),
      (∀ n, f n a ≠ f n b) ∧ (∀ n, ‖f n a‖ ≤ M) ∧ ∀ n, eVariationOn (f n) (Icc a b) ≤ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : ℕ → ℝ → E := fun _ t ↦ (t - a) • v
  let V₀ : ℝ≥0 := ⟨(b - a) * ‖v‖, mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg v)⟩
  refine ⟨f, 0, V₀, fun _ h ↦ ?_, fun _ ↦ by simp [f], fun _ ↦ ?_⟩
  · simp only [f, sub_self, zero_smul] at h
    exact absurd (smul_eq_zero.mp h.symm) (not_or.mpr ⟨sub_ne_zero.mpr hab.ne', hv⟩)
  · have hlip : LipschitzWith ‖v‖₊ (fun t : ℝ ↦ (t - a) • v) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm]
      rw [show x - a - (y - a) = x - y by ring, mul_comm]
    calc
      eVariationOn (fun t : ℝ ↦ (t - a) • v) (Icc a b)
          ≤ (‖v‖₊ : ℝ≥0∞) * eVariationOn id (Icc a b) :=
        hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal ((b - a) * ‖v‖) := by
        rw [eVariationOn_id_Icc, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ← ENNReal.ofReal_mul (norm_nonneg v), mul_comm]
      _ = (V₀ : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg v))

/-! ### Infinite-Dimensional Hilbert-Space Counterexample in `ℓ²(ℕ; ℝ)` -/

/-- Canonical infinite-dimensional counterexample to Helly's selection theorem in the real Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2`: the linear ray `t ↦ t • e_n` along the `n`-th standard unit vector on
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def hellyHilbertCounterexample (n : ℕ) (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  t • lp.single 2 n (1 : ℝ)

/-- Unfolding identity for `BoundedVariationOn.hellyHilbertCounterexample`. -/
theorem hellyHilbertCounterexample_def (n : ℕ) (t : ℝ) :
    hellyHilbertCounterexample n t = t • lp.single 2 n (1 : ℝ) := by rfl

/-- Coordinate evaluation of `BoundedVariationOn.hellyHilbertCounterexample`. -/
@[simp, grind =]
theorem hellyHilbertCounterexample_apply (n : ℕ) (t : ℝ) (j : ℕ) :
    (hellyHilbertCounterexample n t : ℕ → ℝ) j = if j = n then t else 0 := by
  rw [hellyHilbertCounterexample_def, FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The `ℓ²(ℕ; ℝ)` norm of `hellyHilbertCounterexample n t` equals `|t|`. -/
@[simp, grind =]
theorem norm_hellyHilbertCounterexample (n : ℕ) (t : ℝ) :
    ‖hellyHilbertCounterexample n t‖ = |t| := by
  rw [hellyHilbertCounterexample_def, norm_smul, Real.norm_eq_abs,
    lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2), norm_one, mul_one]

/-- On `Set.Icc (0 : ℝ) 1`, every member of `hellyHilbertCounterexample` has norm at most `1`. -/
theorem norm_hellyHilbertCounterexample_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖hellyHilbertCounterexample n t‖ ≤ 1 := by
  rw [norm_hellyHilbertCounterexample, abs_of_nonneg ht.1]; exact ht.2

/-- For every `n : ℕ`, `hellyHilbertCounterexample n : ℝ → lp (fun _ : ℕ ↦ ℝ) 2` is an isometry. -/
theorem isometry_hellyHilbertCounterexample (n : ℕ) :
    Isometry (hellyHilbertCounterexample n) := by
  have heq : hellyHilbertCounterexample n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n := by
    ext t j; simp [Pi.single_apply]
  rw [heq]; exact lp.isometry_single n

/-- Each path `hellyHilbertCounterexample n` has exact total variation `1` on
`Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem eVariationOn_hellyHilbertCounterexample_Icc (n : ℕ) :
    eVariationOn (hellyHilbertCounterexample n) (Icc (0 : ℝ) 1) = 1 := by
  have hcomp := eVariationOn.comp_eq_of_edist_eq (g := hellyHilbertCounterexample n) (f := id)
    (s := Icc (0 : ℝ) 1) fun x _ y _ ↦ (isometry_hellyHilbertCounterexample n).edist_eq x y
  simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one] using hcomp

/-- Each path `hellyHilbertCounterexample n` has bounded variation on `Set.Icc (0 : ℝ) 1`. -/
theorem boundedVariationOn_hellyHilbertCounterexample_Icc (n : ℕ) :
    BoundedVariationOn (hellyHilbertCounterexample n) (Icc (0 : ℝ) 1) := by
  simp [BoundedVariationOn]

/-- At any nonzero time `t ≠ 0`, the sequence `n ↦ hellyHilbertCounterexample n t` admits no
convergent subsequence in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_exists_subseq_tendsto_hellyHilbertCounterexample_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ (φ : ℕ → ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2),
      StrictMono φ ∧ Tendsto (fun k ↦ hellyHilbertCounterexample (φ k) t) atTop (𝓝 y) := by
  rintro ⟨φ, y, hφ, hy⟩
  have hnorm : Tendsto (fun k ↦ ‖hellyHilbertCounterexample (φ k) t‖) atTop (𝓝 ‖y‖) := hy.norm
  simp only [norm_hellyHilbertCounterexample] at hnorm
  have hy_norm : ‖y‖ = |t| := tendsto_nhds_unique hnorm tendsto_const_nhds
  have hy_coord : ∀ j : ℕ, y j = 0 := fun j ↦ by
    have hj_cont : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x j) :=
      (lp.lipschitzWith_one_eval 2 j).continuous
    have hj_lim : Tendsto (fun k ↦ hellyHilbertCounterexample (φ k) t j) atTop (𝓝 (y j)) :=
      (hj_cont.tendsto y).comp hy
    have hj_zero : Tendsto (fun k ↦ hellyHilbertCounterexample (φ k) t j) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with k hk
      have hne : j ≠ φ k :=
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hk.trans (hφ.id_le k))).ne
      rw [hellyHilbertCounterexample_apply, ite_eq_right hne]
    exact tendsto_nhds_unique hj_lim hj_zero
  have hy_eq : y = 0 := lp.ext (funext hy_coord)
  rw [hy_eq, lp.norm_zero] at hy_norm
  exact absurd (abs_eq_zero.mp hy_norm.symm) ht

/-- **Failure of Helly's selection theorem in infinite-dimensional Hilbert spaces**: although
`hellyHilbertCounterexample n` is uniformly bounded by `1` and has constant total variation `1` on
`Set.Icc (0 : ℝ) 1`, no strictly increasing subsequence converges pointwise on
`Set.Icc (0 : ℝ) 1` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_exists_subseq_tendsto_hellyHilbertCounterexample_Icc :
    ¬ ∃ (φ : ℕ → ℕ) (g : ℝ → lp (fun _ : ℕ ↦ ℝ) 2), StrictMono φ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ hellyHilbertCounterexample (φ k) t) atTop (𝓝 (g t)) := by
  rintro ⟨φ, g, hφ, hconv⟩
  exact not_exists_subseq_tendsto_hellyHilbertCounterexample_of_ne_zero one_ne_zero
    ⟨φ, g 1, hφ, hconv 1 ⟨zero_le_one, le_rfl⟩⟩

end BoundedVariationOn
