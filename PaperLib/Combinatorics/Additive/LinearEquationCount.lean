module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import PaperLib.Combinatorics.Additive.LevMomentEstimates
import PaperLib.Combinatorics.Additive.LevSpectralBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Linear Equation Solution Counts and Lev's Exponential-Sum Bound in `ZMod p`

This module formalizes `ℓ`-variable homogeneous sum-count statistics `ZMod.tupleSumCount` over
finite subsets `A ⊆ ZMod k`, proves Lev's quantitative upper bound (`ZMod.tupleSumCount_le_lev`)
for prime moduli `p` and subsets of size `2 ≤ A.card`, derives its anticoncentration bound for
sums of independent `uniformOn A` random variables, and establishes exact combinatorial identities,
base cases, and hypothesis-sharpness counterexamples, all unconditionally under standard Lean
axioms:

1. **Exact tuple-sum identities and probability reduction
**:
   - Solution-count carrier `ZMod.tupleSumCount`, evaluation at `ℓ = 0` and `ℓ = 1`, trivial fiber
     upper bound `A.card ^ (ℓ - 1)`, exact fiber identity `A.card ^ (ℓ - 1)` when `A` contains all
     compensating differences `x - ∑ j, b j`, and full-group equidistribution
     `ZMod.tupleSumCount Finset.univ ℓ x = k ^ (ℓ - 1)` for `1 ≤ ℓ` and `[NeZero k]`.
   - Measure-theoretic bridge `ZMod.measureReal_sum_eq_tupleSumCount_div` identifying
     `P.real {ω | ∑ i, Y i ω = x}` with `tupleSumCount A ℓ x / A.card ^ ℓ` for mutually
     independent `uniformOn A` summands.
   - Lev's auxiliary factor `ZMod.levErrorTerm` together with nonnegativity and square-root
     rewriting (`ZMod.levErrorTerm_nonneg`, `ZMod.levErrorTerm_eq_div_sqrt`).
2. **Base cases and hypothesis-sharpness counterexamples
**:
   - Validity of Lev's bound for `A = Finset.univ` (`1 ≤ ℓ`, `[NeZero p]`) and for
     `ℓ = 1` (`[NeZero p]`) (`ZMod.tupleSumCount_univ_le_lev`, `ZMod.tupleSumCount_one_le_lev`).
   - Necessity of `2 ≤ A.card`: for prime `p = 5`, `A = {0}`, `ℓ = 36`, and `x = 0`,
     `tupleSumCount A 36 0 = 1` strictly exceeds Lev's right-hand side
     (`ZMod.not_tupleSumCount_le_lev_card_one`).
   - Necessity of primality of `p`: for composite `k = 4`, subgroup `A = {0, 2}` (`A.card = 2`),
     `ℓ = 36`, and `x = 0`, `tupleSumCount A 36 0 = 2 ^ 35` strictly exceeds Lev's right-hand side
     (`ZMod.not_tupleSumCount_le_lev_composite_four`).
3. **Lev's prime-field theorem and anticoncentration corollaries
**:
   - `ZMod.tupleSumCount_le_lev` (V. F. Lev 2001, *Duke Math. J.* 107(2), 239–263; V. F. Lev 1998,
     *J. Combin. Theory Ser. A* 83(2), 251–267), proved via discrete Fourier inversion,
     spectral-angle subadditivity, Cauchy–Davenport level-set bounds, and cosine moment estimates.
   - `ZMod.measureReal_iid_uniformOn_sum_eq_le_lev` and
     `ZMod.measureReal_iid_uniformOn_sum_eq_le_levErrorTerm`.

## Main declarations

* `ZMod.tupleSumCount`, `ZMod.tupleSumCount_def`, `ZMod.tupleSumCount_zero`,
  `ZMod.tupleSumCount_one`, `ZMod.tupleSumCount_le_pow_pred`,
  `ZMod.tupleSumCount_eq_pow_pred_of_sub_sum_mem`, `ZMod.tupleSumCount_univ`
* `ZMod.measureReal_sum_eq_tupleSumCount_div`
* `ZMod.levErrorTerm`, `ZMod.levErrorTerm_def`, `ZMod.levErrorTerm_nonneg`,
  `ZMod.levErrorTerm_eq_div_sqrt`
* `ZMod.tupleSumCount_univ_le_lev`, `ZMod.tupleSumCount_one_le_lev`,
  `ZMod.not_tupleSumCount_le_lev_card_one`, `ZMod.not_tupleSumCount_le_lev_composite_four`
* `ZMod.tupleSumCount_le_lev`
* `ZMod.measureReal_iid_uniformOn_sum_eq_le_lev`,
  `ZMod.measureReal_iid_uniformOn_sum_eq_le_levErrorTerm`

## References

* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ZMod

open PaperLib.ZMod

/-! ### 1. Tuple Sum Counts, Exact Fiber Identities, and Probability Bridge -/

/-- Number of `ℓ`-tuples `(a_0, ..., a_{ℓ - 1}) ∈ A ^ ℓ` in `ZMod k` whose sum equals `x`. -/
def tupleSumCount {k : ℕ} (A : Finset (ZMod k)) (ℓ : ℕ) (x : ZMod k) : ℕ :=
  ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x).card

theorem tupleSumCount_def {k : ℕ} (A : Finset (ZMod k)) (ℓ : ℕ) (x : ZMod k) :
    tupleSumCount A ℓ x =
      ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x).card := by
  rfl

@[simp]
theorem tupleSumCount_zero {k : ℕ} (A : Finset (ZMod k)) (x : ZMod k) :
    tupleSumCount A 0 x = if 0 = x then 1 else 0 := by
  rw [tupleSumCount]
  have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ A) = {Fin.elim0} := by
    ext a
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim a Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
  rw [hpi]
  split_ifs with hx
  · rw [Finset.filter_true_of_mem]
    · simp
    · intro a _
      simp [hx]
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro a _
      simp [hx]

/-- At `ℓ = 1`, `tupleSumCount A 1 x` equals the indicator of `x ∈ A`. -/
theorem tupleSumCount_one {k : ℕ} (A : Finset (ZMod k)) (x : ZMod k) :
    tupleSumCount A 1 x = if x ∈ A then 1 else 0 := by
  rw [tupleSumCount]
  split_ifs with hx
  · have hset : ((Fintype.piFinset fun _ : Fin 1 ↦ A).filter fun a ↦ ∑ i : Fin 1, a i = x) =
        {fun _ ↦ x} := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_one, Finset.mem_singleton]
      refine ⟨fun ⟨_, ha0⟩ ↦ funext fun i ↦ by simpa [Subsingleton.elim i 0] using ha0, ?_⟩
      rintro rfl
      exact ⟨fun _ ↦ hx, rfl⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [Fin.sum_univ_one]
    intro hax
    exact hx (hax ▸ ha 0)

/-- **Trivial fiber bound**: fixing the first `ℓ - 1` coordinates in `A` determines the final
coordinate uniquely in `ZMod k`, so `tupleSumCount A ℓ x ≤ A.card ^ (ℓ - 1)` for `1 ≤ ℓ`. -/
theorem tupleSumCount_le_pow_pred {k : ℕ} (A : Finset (ZMod k)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (x : ZMod k) :
    tupleSumCount A ℓ x ≤ A.card ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [tupleSumCount, Nat.add_sub_cancel]
  let S := (Fintype.piFinset fun _ : Fin (m + 1) ↦ A).filter fun a ↦ ∑ i : Fin (m + 1), a i = x
  let T := Fintype.piFinset fun _ : Fin m ↦ A
  have hmaps : ∀ a ∈ S, Fin.init a ∈ T := by
    intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
    rw [Fintype.mem_piFinset]
    intro j
    exact ha.1 j.castSucc
  have hinj : Set.InjOn (Fin.init : (Fin (m + 1) → ZMod k) → (Fin m → ZMod k)) S := by
    intro a₁ ha₁ a₂ ha₂ hinit
    rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
    have hsum₁ : (∑ j : Fin m, Fin.init a₁ j) + a₁ (Fin.last m) = x := by
      simpa [Fin.sum_univ_castSucc, Fin.init] using ha₁.2
    have hsum₂ : (∑ j : Fin m, Fin.init a₂ j) + a₂ (Fin.last m) = x := by
      simpa [Fin.sum_univ_castSucc, Fin.init] using ha₂.2
    have hlast : a₁ (Fin.last m) = a₂ (Fin.last m) := by
      rw [hinit] at hsum₁
      exact add_left_cancel (hsum₁.trans hsum₂.symm)
    rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, hinit, hlast]
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn Fin.init hmaps hinj
    _ = A.card ^ m := by simp [T]

/-- **Exact fiber identity**: if `x - ∑ j, b j ∈ A` whenever every entry of `b : Fin (ℓ - 1) →
ZMod k` lies in `A` (`1 ≤ ℓ`), then `tupleSumCount A ℓ x = A.card ^ (ℓ - 1)`. -/
theorem tupleSumCount_eq_pow_pred_of_sub_sum_mem {k : ℕ} {A : Finset (ZMod k)} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {x : ZMod k}
    (hclosed : ∀ b : Fin (ℓ - 1) → ZMod k, (∀ j, b j ∈ A) → x - ∑ j, b j ∈ A) :
    tupleSumCount A ℓ x = A.card ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [tupleSumCount]
  simp only [Nat.add_sub_cancel] at hclosed ⊢
  let S := (Fintype.piFinset fun _ : Fin (m + 1) ↦ A).filter fun a ↦ ∑ i : Fin (m + 1), a i = x
  let T := Fintype.piFinset fun _ : Fin m ↦ A
  have hbij : T.card = S.card := by
    refine Finset.card_bij (fun (b : Fin m → ZMod k) _ ↦ Fin.snoc b (x - ∑ j : Fin m, b j))
      ?_ ?_ ?_
    · intro b hb
      rw [Fintype.mem_piFinset] at hb
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hclosed b hb
        · intro j
          simpa using hb j
      · rw [Fin.sum_univ_castSucc]
        simp [add_sub_cancel]
    · intro b₁ _ b₂ _ hsnoc
      simpa only [Fin.init_snoc] using congrArg Fin.init hsnoc
    · intro a ha
      rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
      refine ⟨Fin.init a, Fintype.mem_piFinset.mpr fun j ↦ ha.1 j.castSucc, ?_⟩
      have hlast : x - ∑ j : Fin m, Fin.init a j = a (Fin.last m) := by
        rw [← ha.2, Fin.sum_univ_castSucc]
        simp [Fin.init]
      rw [hlast, Fin.snoc_init_self]
  calc
    S.card = T.card := hbij.symm
    _ = A.card ^ m := by simp [T]

/-- **Full-group equidistribution**: for `[NeZero k]` and `1 ≤ ℓ`, every residue `x : ZMod k` has
exact representation count `tupleSumCount Finset.univ ℓ x = k ^ (ℓ - 1)`. -/
theorem tupleSumCount_univ {k : ℕ} [NeZero k] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ZMod k) :
    tupleSumCount (Finset.univ : Finset (ZMod k)) ℓ x = k ^ (ℓ - 1) := by
  rw [tupleSumCount_eq_pow_pred_of_sub_sum_mem hℓ fun _ _ ↦ Finset.mem_univ _,
    Finset.card_univ, ZMod.card]

private lemma measure_preimage_singleton_of_map_uniformOn_zmod {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {P : Measure Ω} {Y : Ω → ZMod k} {A : Finset (ZMod k)}
    (hY : AEMeasurable Y P) (hmap : P.map Y = uniformOn (A : Set (ZMod k)))
    {a : ZMod k} (ha : a ∈ A) :
    P (Y ⁻¹' {a}) = (A.card : ℝ≥0∞)⁻¹ := by
  rw [← Measure.map_apply_of_aemeasurable hY (measurableSet_singleton a), hmap,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [ha]

private lemma ae_mem_of_map_uniformOn_zmod {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ZMod k} {A : Finset (ZMod k)} (hA : A.Nonempty) (hY : Measurable Y)
    (hmap : P.map Y = uniformOn (A : Set (ZMod k))) :
    ∀ᵐ ω ∂P, Y ω ∈ A := by
  rw [ae_iff]
  change P (Y ⁻¹' (A : Set (ZMod k)))ᶜ = 0
  rw [prob_compl_eq_one_sub (hY A.finite_toSet.measurableSet),
    ← Measure.map_apply hY A.finite_toSet.measurableSet, hmap,
    uniformOn_self A.finite_toSet (Finset.coe_nonempty.mpr hA), tsub_self]

/-- **Probability-to-counting reduction**: for mutually independent `P`-a.e. measurable random
variables `Y : Fin ℓ → Ω → ZMod k` on a probability space `(Ω, P)` with common marginal
`uniformOn A` on a nonempty finite set `A : Finset (ZMod k)`, the point mass at `x : ZMod k` is
`tupleSumCount A ℓ x / A.card ^ ℓ`. -/
theorem measureReal_sum_eq_tupleSumCount_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {A : Finset (ZMod k)} (hA : A.Nonempty)
    {ℓ : ℕ} {Y : Fin ℓ → Ω → ZMod k} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod k))) (x : ZMod k) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} =
      (tupleSumCount A ℓ x : ℝ) / (A.card : ℝ) ^ ℓ := by
  let Y' : Fin ℓ → Ω → ZMod k := fun i ↦ (hY i).mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) := fun i ↦ (hY i).measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i := fun i ↦ (hY i).ae_eq_mk
  have hind' : iIndepFun Y' P := hind.congr hY'_ae
  have hmap' : ∀ i, P.map (Y' i) = uniformOn (A : Set (ZMod k)) := fun i ↦ by
    rw [← Measure.map_congr (hY'_ae i), hmap i]
  have hall_eq : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, Y i ω = Y' i ω := ae_all_iff.mpr hY'_ae
  have hall_mem : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, Y' i ω ∈ A :=
    ae_all_iff.mpr fun i ↦ ae_mem_of_map_uniformOn_zmod hA (hY'_meas i) (hmap' i)
  let S : Finset (Fin ℓ → ZMod k) :=
    (Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x
  let cell : (Fin ℓ → ZMod k) → Set Ω :=
    fun a ↦ ⋂ i ∈ (Finset.univ : Finset (Fin ℓ)), Y' i ⁻¹' {a i}
  have hset_ae : ({ω | ∑ i : Fin ℓ, Y i ω = x} : Set Ω) =ᵐ[P] ⋃ a ∈ S, cell a := by
    filter_upwards [hall_eq, hall_mem] with ω hω_eq hω_mem
    simp only [Set.mem_iUnion, exists_prop, S, Finset.mem_filter,
      Fintype.mem_piFinset, cell, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hsum ↦ ⟨fun i ↦ Y' i ω, ⟨hω_mem, by simpa [← hω_eq] using hsum⟩, fun _ ↦ rfl⟩,
      ?_⟩
    rintro ⟨a, ⟨_, hsum⟩, ha⟩
    calc
      ∑ i : Fin ℓ, Y i ω = ∑ i : Fin ℓ, Y' i ω := Finset.sum_congr rfl fun i _ ↦ hω_eq i
      _ = ∑ i : Fin ℓ, a i := Finset.sum_congr rfl fun i _ ↦ ha i
      _ = x := hsum
  have hcell_meas : ∀ a : Fin ℓ → ZMod k, MeasurableSet (cell a) := fun a ↦
    Finset.measurableSet_biInter _ fun i _ ↦ (hY'_meas i) (measurableSet_singleton (a i))
  have hind_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind'
  have hcell_prob : ∀ a ∈ S, P (cell a) = ((A.card : ℝ≥0∞) ^ ℓ)⁻¹ := by
    intro a ha
    have haA : ∀ i, a i ∈ A := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1
    rw [hind_mul Finset.univ (sets := fun i ↦ {a i}) (fun i _ ↦ measurableSet_singleton (a i))]
    have hprod : ∏ i ∈ (Finset.univ : Finset (Fin ℓ)), P (Y' i ⁻¹' {a i}) =
        ∏ _i ∈ (Finset.univ : Finset (Fin ℓ)), (A.card : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦
        measure_preimage_singleton_of_map_uniformOn_zmod
          (hY'_meas i).aemeasurable (hmap' i) (haA i)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hdisj : (S : Set (Fin ℓ → ZMod k)).PairwiseDisjoint cell := by
    intro a₁ _ a₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (funext fun i ↦ ?_)
    simp only [cell, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage,
      Set.mem_singleton_iff] at h₁ h₂
    exact (h₁ i).symm.trans (h₂ i)
  have hmeas_eq : P {ω | ∑ i : Fin ℓ, Y i ω = x} =
      (S.card : ℝ≥0∞) * ((A.card : ℝ≥0∞) ^ ℓ)⁻¹ := by
    rw [measure_congr hset_ae, measure_biUnion_finset hdisj fun a _ ↦ hcell_meas a,
      Finset.sum_congr rfl hcell_prob, Finset.sum_const, nsmul_eq_mul]
  rw [Measure.real, hmeas_eq, ← tupleSumCount_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Lev's exponential-sum error factor
`√(8 / (π * ℓ)) * (1 + 2 * ℓ ^ (-1 / 2) + (3 / 4) ^ (ℓ / 2 + 3) * ℓ ^ (3 / 2))`. -/
noncomputable def levErrorTerm (ℓ : ℕ) : ℝ :=
  Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
    (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
      (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2))

theorem levErrorTerm_def (ℓ : ℕ) :
    levErrorTerm ℓ =
      Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
        (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
          (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  rfl

/-- `ZMod.levErrorTerm ℓ` is nonnegative for every `ℓ : ℕ`. -/
theorem levErrorTerm_nonneg (ℓ : ℕ) : 0 ≤ levErrorTerm ℓ := by
  rw [levErrorTerm_def]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h1 : 0 ≤ (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg ℓ) _
  have h2 : 0 ≤ (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) := Real.rpow_nonneg (by norm_num) _
  have h3 : 0 ≤ (ℓ : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg ℓ) _
  positivity

/-- Rewriting `(ℓ : ℝ) ^ (-1 / 2)` as `1 / √ℓ` in `ZMod.levErrorTerm` for `1 ≤ ℓ`. -/
theorem levErrorTerm_eq_div_sqrt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    levErrorTerm ℓ =
      Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
        (1 + 2 / Real.sqrt (ℓ : ℝ) +
          (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hpos : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hne : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ)).ne'
  rw [levErrorTerm_def, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]
  ring_nf

/-! ### 2. Unconditional Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

/-- **Unconditional full-group base case**: for any nonzero modulus `[NeZero p]` and any `1 ≤ ℓ`,
Lev's upper bound holds with equality in the main term `p ^ (ℓ - 1) = p ^ ℓ / p` when
`A = Finset.univ`. -/
theorem tupleSumCount_univ_le_lev {p : ℕ} [NeZero p] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ZMod p) :
    (tupleSumCount (Finset.univ : Finset (ZMod p)) ℓ x : ℝ) ≤
      ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ ℓ / (p : ℝ) +
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
          ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ (ℓ - 1) *
            (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [tupleSumCount_univ hℓ x, Finset.card_univ, ZMod.card, Nat.cast_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hp_pos.ne']
  have herr : 0 ≤ Real.sqrt (8 / (Real.pi * ((m + 1 : ℕ) : ℝ))) * (p : ℝ) ^ m *
      (1 + 2 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
        (3 / 4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 + 3) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hlev := levErrorTerm_nonneg (m + 1)
    rw [levErrorTerm_def] at hlev
    have hpow : 0 ≤ (p : ℝ) ^ m := pow_nonneg hp_pos.le m
    nlinarith
  linarith

/-- **Unconditional `ℓ = 1` base case**: for any nonzero modulus `[NeZero p]` and finite subset
`A : Finset (ZMod p)`, Lev's upper bound holds unconditionally at `ℓ = 1`. -/
theorem tupleSumCount_one_le_lev {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (x : ZMod p) :
    (tupleSumCount A 1 x : ℝ) ≤
      (A.card : ℝ) ^ 1 / (p : ℝ) +
        Real.sqrt (8 / (Real.pi * (1 : ℝ))) * (A.card : ℝ) ^ (1 - 1) *
          (1 + 2 * (1 : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((1 : ℝ) / 2 + 3) * (1 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hle_one : (tupleSumCount A 1 x : ℝ) ≤ 1 := by
    rw [tupleSumCount_one]
    split_ifs <;> norm_num
  have hpi : (1 : ℝ) ≤ 8 / Real.pi := by
    rw [one_le_div Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (8 / Real.pi) := by
    simpa using Real.sqrt_le_sqrt hpi
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hnonneg_div : 0 ≤ (A.card : ℝ) ^ 1 / (p : ℝ) :=
    div_nonneg (by positivity) hp_pos.le
  have hpow34 : 0 ≤ (3 / 4 : ℝ) ^ ((1 : ℝ) / 2 + 3) := Real.rpow_nonneg (by norm_num) _
  simp only [Nat.sub_self, pow_zero, mul_one, Real.one_rpow]
  nlinarith

private lemma levErrorTerm_thirty_six_lt_half : levErrorTerm 36 < 1 / 2 := by
  rw [levErrorTerm_def]
  have h36 : ((36 : ℕ) : ℝ) = (6 : ℝ) ^ (2 : ℝ) := by norm_num
  have hrpow1 : ((36 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 6 := by
    rw [h36, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hrpow2 : ((36 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 216 := by
    rw [h36, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hrpow3 : (3 / 4 : ℝ) ^ (((36 : ℕ) : ℝ) / 2 + 3) = (3 / 4 : ℝ) ^ (21 : ℕ) := by
    have hexp : ((36 : ℕ) : ℝ) / 2 + 3 = ((21 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hpi : (314 / 100 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d2]
  have hdiv_lt : 8 / (Real.pi * ((36 : ℕ) : ℝ)) < (267 / 1000 : ℝ) ^ 2 := by
    have hden_pos : 0 < Real.pi * ((36 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hsqrt_lt : Real.sqrt (8 / (Real.pi * ((36 : ℕ) : ℝ))) < 267 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 267 / 1000)]
    exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
  rw [hrpow1, hrpow2, hrpow3]
  have hpos_factor : 0 < (1 : ℝ) + 2 * (1 / 6) + (3 / 4 : ℝ) ^ (21 : ℕ) * 216 := by norm_num
  have hprod := mul_lt_mul_of_pos_right hsqrt_lt hpos_factor
  linarith [show (267 / 1000 : ℝ) * (1 + 2 * (1 / 6) + (3 / 4 : ℝ) ^ (21 : ℕ) * 216) < 1 / 2 by
    norm_num]

/-- **Necessity of `2 ≤ A.card`**: for prime `p = 5`, singleton `A = {0}` (`A.card = 1`),
`ℓ = 36`, and `x = 0`, Lev's inequality fails strictly (`RHS < 7 / 10 < 1 = LHS`). -/
theorem not_tupleSumCount_le_lev_card_one :
    let A : Finset (ZMod 5) := {0}
    Nat.Prime 5 ∧
      A.card = 1 ∧
      tupleSumCount A 36 0 = 1 ∧
      (A.card : ℝ) ^ 36 / (5 : ℝ) +
          Real.sqrt (8 / (Real.pi * (36 : ℝ))) * (A.card : ℝ) ^ (36 - 1) *
            (1 + 2 * (36 : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((36 : ℝ) / 2 + 3) * (36 : ℝ) ^ ((3 : ℝ) / 2)) <
        (tupleSumCount A 36 0 : ℝ) := by
  dsimp only
  let A : Finset (ZMod 5) := {0}
  have hcard : A.card = 1 := Finset.card_singleton 0
  have hcount : tupleSumCount A 36 0 = 1 := by
    rw [tupleSumCount_eq_pow_pred_of_sub_sum_mem (by omega : 1 ≤ 36), hcard, one_pow]
    intro b hb
    have hzero : ∑ j : Fin 35, b j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.mem_singleton.mp (hb j)
    simp [A, hzero]
  refine ⟨by decide, hcard, hcount, ?_⟩
  rw [hcard, hcount]
  have hlev := levErrorTerm_thirty_six_lt_half
  rw [levErrorTerm_def] at hlev
  push_cast at hlev ⊢
  linarith

/-- **Necessity of primality of `p`**: for composite modulus `k = 4`, coset-closed subset
`A = {0, 2}` (`2 ≤ A.card`), `ℓ = 36`, and `x = 0`, `tupleSumCount A 36 0 = 2 ^ 35` strictly
exceeds Lev's right-hand side. -/
theorem not_tupleSumCount_le_lev_composite_four :
    let A : Finset (ZMod 4) := {0, 2}
    ¬ Nat.Prime 4 ∧
      A.card = 2 ∧
      tupleSumCount A 36 0 = 2 ^ 35 ∧
      (A.card : ℝ) ^ 36 / (4 : ℝ) +
          Real.sqrt (8 / (Real.pi * (36 : ℝ))) * (A.card : ℝ) ^ (36 - 1) *
            (1 + 2 * (36 : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((36 : ℝ) / 2 + 3) * (36 : ℝ) ^ ((3 : ℝ) / 2)) <
        (tupleSumCount A 36 0 : ℝ) := by
  dsimp only
  let A : Finset (ZMod 4) := {0, 2}
  have hcard : A.card = 2 := by decide
  have hmem_iff : ∀ y : ZMod 4, y ∈ A ↔ 2 * y = 0 := by decide
  have hcount : tupleSumCount A 36 0 = 2 ^ 35 := by
    rw [tupleSumCount_eq_pow_pred_of_sub_sum_mem (by omega : 1 ≤ 36), hcard]
    intro b hb
    rw [hmem_iff, mul_sub, mul_zero, zero_sub, Finset.mul_sum]
    have hsum_zero : ∑ j : Fin 35, 2 * b j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (hmem_iff (b j)).mp (hb j)
    rw [hsum_zero, neg_zero]
  refine ⟨by decide, hcard, hcount, ?_⟩
  rw [hcard, hcount]
  have hlev := levErrorTerm_thirty_six_lt_half
  rw [levErrorTerm_def] at hlev
  push_cast at hlev ⊢
  nlinarith

/-! ### 3. Lev's Prime-Field Solution-Count Theorem and Probability Corollaries -/

private lemma tupleSumCount_fourier_inversion {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (ℓ : ℕ) (x : ZMod p) :
    (tupleSumCount A ℓ x : ℂ) =
      (1 / (p : ℂ)) *
        ∑ r : ZMod p, subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpow : ∀ r : ZMod p,
      subsetExpSum A r ^ ℓ =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ A),
          (ZMod.stdAddChar (r * ∑ i : Fin ℓ, a i) : ℂ) := by
    intro r
    rw [subsetExpSum_def]
    have hpi :
        (∑ a ∈ A, (ZMod.stdAddChar (r * a) : ℂ)) ^ ℓ =
          ∏ _i : Fin ℓ, (∑ a ∈ A, (ZMod.stdAddChar (r * a) : ℂ)) := by
      simp
    rw [hpi, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    symm
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, AddChar.map_add_eq_mul, ih]
  have hsum :
      ∑ r : ZMod p, subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ) =
        (tupleSumCount A ℓ x : ℂ) * (p : ℂ) := by
    calc
      ∑ r : ZMod p, subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)
          = ∑ r : ZMod p, ∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ A),
              (ZMod.stdAddChar (r * ((∑ i : Fin ℓ, a i) - x)) : ℂ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hpow r, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← AddChar.map_add_eq_mul]
            congr 1
            ring
      _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ A),
            ∑ r : ZMod p, (ZMod.stdAddChar (r * ((∑ i : Fin ℓ, a i) - x)) : ℂ) :=
          Finset.sum_comm
      _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ A),
            (if (∑ i : Fin ℓ, a i) = x then (p : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [sum_stdAddChar_mul_eq_ite, sub_eq_zero]
      _ = (tupleSumCount A ℓ x : ℂ) * (p : ℂ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            tupleSumCount_def]
  rw [hsum]
  field_simp [hp_ne]

private lemma tupleSumCount_le_main_plus_expSum {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (ℓ : ℕ) (x : ZMod p) :
    (tupleSumCount A ℓ x : ℝ) ≤
      (A.card : ℝ) ^ ℓ / (p : ℝ) +
        (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖subsetExpSum A r‖ ^ ℓ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hinv := congrArg Complex.re (tupleSumCount_fourier_inversion A ℓ x)
  rw [Complex.natCast_re] at hinv
  have hsplit :
      ∑ r : ZMod p, subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ) =
        ((A.card : ℂ) ^ ℓ) +
          ∑ r ∈ Finset.univ.erase (0 : ZMod p),
            subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp [subsetExpSum_zero]
  rw [hsplit, mul_add] at hinv
  have h1_re : ((1 / (p : ℂ)) * (A.card : ℂ) ^ ℓ).re = (A.card : ℝ) ^ ℓ / (p : ℝ) := by
    have hcoe : (1 / (p : ℂ)) * (A.card : ℂ) ^ ℓ = (((A.card : ℝ) ^ ℓ / (p : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcoe, Complex.ofReal_re]
  have h2_re :
      ((1 / (p : ℂ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p),
          subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)).re =
        (1 / (p : ℝ)) * (∑ r ∈ Finset.univ.erase (0 : ZMod p),
          subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)).re := by
    have hcoe : (1 / (p : ℂ)) = (((1 / (p : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hcoe, Complex.re_ofReal_mul]
  rw [Complex.add_re, h1_re, h2_re] at hinv
  have hre_le :
      (∑ r ∈ Finset.univ.erase (0 : ZMod p),
          subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)).re ≤
        ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖subsetExpSum A r‖ ^ ℓ := by
    calc
      (∑ r ∈ Finset.univ.erase (0 : ZMod p),
          subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)).re
          ≤ ‖∑ r ∈ Finset.univ.erase (0 : ZMod p),
              subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)‖ :=
            Complex.re_le_norm _
      _ ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod p),
            ‖subsetExpSum A r ^ ℓ * (ZMod.stdAddChar (-(r * x)) : ℂ)‖ :=
            norm_sum_le _ _
      _ = ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖subsetExpSum A r‖ ^ ℓ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  rw [hinv]
  gcongr

/-- **Lev's linear-equation solution-count bound in `ZMod p`**: for any prime `p`, any subset
`A : Finset (ZMod p)` of cardinality `2 ≤ A.card`, any summand count `1 ≤ ℓ`, and any target
`x : ZMod p`, the number of solutions `(a_0, ..., a_{ℓ - 1}) ∈ A ^ ℓ` to `∑ i, a_i = x` satisfies
`tupleSumCount A ℓ x ≤ |A| ^ ℓ / p + √(8 / (π * ℓ)) * |A| ^ (ℓ - 1) *
(1 + 2 * ℓ ^ (-1 / 2) + (3 / 4) ^ (ℓ / 2 + 3) * ℓ ^ (3 / 2))`.

Published literature: V. F. Lev (2001), "Linear equations over `𝔽_p` and moments of exponential
sums", *Duke Math. J.* 107(2), 239–263; V. F. Lev (1998), "On the Number of Solutions of a Linear
Equation over Finite Sets", *J. Combin. Theory Ser. A* 83(2), 251–267. -/
theorem tupleSumCount_le_lev
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : 2 ≤ A.card)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ZMod p) :
    (tupleSumCount A ℓ x : ℝ) ≤
      (A.card : ℝ) ^ ℓ / (p : ℝ) +
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (A.card : ℝ) ^ (ℓ - 1) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  by_cases h20 : ℓ ≤ 20
  · have htriv : (tupleSumCount A ℓ x : ℝ) ≤ (A.card : ℝ) ^ (ℓ - 1) := by
      exact_mod_cast tupleSumCount_le_pow_pred A hℓ x
    have hone := one_le_levErrorExpr_of_le_twenty hℓ h20
    have hmain_nn : 0 ≤ (A.card : ℝ) ^ ℓ / (p : ℝ) := by positivity
    have hpow_nn : 0 ≤ (A.card : ℝ) ^ (ℓ - 1) := by positivity
    have hmul : (A.card : ℝ) ^ (ℓ - 1) ≤
        Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (A.card : ℝ) ^ (ℓ - 1) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
      have h := mul_le_mul_of_nonneg_left hone hpow_nn
      linarith
    linarith
  · have h20' : 20 ≤ ℓ := by omega
    have hfour := tupleSumCount_le_main_plus_expSum A ℓ x
    have hmom := sum_norm_subsetExpSum_pow_le_levMomentSum hA h20'
    have herr := levMomentSum_le_levErrorExpr h20'
    have hpow_nn : 0 ≤ (A.card : ℝ) ^ (ℓ - 1) := by positivity
    have hcomb := mul_le_mul_of_nonneg_left herr hpow_nn
    have hrearr :
        (A.card : ℝ) ^ (ℓ - 1) *
            (Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
              (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
                (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2))) =
          Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) * (A.card : ℝ) ^ (ℓ - 1) *
            (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
              (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
      ring
    linarith

/-- **Lev's anticoncentration bound for i.i.d. uniform sums in `ZMod p`**: for prime `p`,
`A : Finset (ZMod p)` with `2 ≤ A.card`, `1 ≤ ℓ`, and mutually independent `P`-a.e. measurable
random variables `Y : Fin ℓ → Ω → ZMod p` on `(Ω, P)` with marginal `uniformOn A`, every
`x : ZMod p` satisfies
`P.real {ω | ∑ i, Y i ω = x} ≤ 1 / p + (1 / |A|) * √(8 / (π * ℓ)) *
(1 + 2 * ℓ ^ (-1 / 2) + (3 / 4) ^ (ℓ / 2 + 3) * ℓ ^ (3 / 2))`. -/
theorem measureReal_iid_uniformOn_sum_eq_le_lev
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : 2 ≤ A.card)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod p))) (x : ZMod p) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} ≤
      1 / (p : ℝ) +
        (1 / (A.card : ℝ)) * Real.sqrt (8 / (Real.pi * (ℓ : ℝ))) *
          (1 + 2 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) +
            (3 / 4 : ℝ) ^ ((ℓ : ℝ) / 2 + 3) * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [measureReal_sum_eq_tupleSumCount_div hA_nonempty hind hY hmap x]
  have hlev := tupleSumCount_le_lev hA hℓ x
  have hdiv := div_le_div_of_nonneg_right hlev (pow_nonneg hA_pos.le ℓ)
  refine hdiv.trans_eq ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp [hA_pos.ne', hp_pos.ne', pow_ne_zero m hA_pos.ne']

/-- Restated form of `ZMod.measureReal_iid_uniformOn_sum_eq_le_lev` in terms of
`ZMod.levErrorTerm`. -/
theorem measureReal_iid_uniformOn_sum_eq_le_levErrorTerm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : 2 ≤ A.card)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Y : Fin ℓ → Ω → ZMod p}
    (hind : iIndepFun Y P) (hY : ∀ i : Fin ℓ, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin ℓ, P.map (Y i) = uniformOn (A : Set (ZMod p))) (x : ZMod p) :
    P.real {ω | ∑ i : Fin ℓ, Y i ω = x} ≤
      1 / (p : ℝ) + (1 / (A.card : ℝ)) * levErrorTerm ℓ := by
  rw [levErrorTerm_def, ← mul_assoc]
  exact measureReal_iid_uniformOn_sum_eq_le_lev hA hℓ hind hY hmap x

end ZMod
