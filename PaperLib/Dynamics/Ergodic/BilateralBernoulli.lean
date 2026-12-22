module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Cylinder.Approximation
import TauCeti.MeasureTheory.Measure.ZeroOne
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bilateral Bernoulli Shifts, Total Ergodicity, and Past–Future Independence

This module develops two-sided Bernoulli shifts on `ℤ → α` equipped with the doubly infinite
i.i.d. product probability measure `Measure.infinitePi (fun _ : ℤ ↦ μ)`:

1. **Bilateral coordinate shift (`MeasureTheory.bilateralCoordShift`)**:
   the bimeasurable left shift `ω ↦ (k ↦ ω (k + 1))` on `ℤ → α` with inverse
   `ω ↦ (k ↦ ω (k - 1))`, together with its evaluation and iterate formulas.
2. **Measure preservation and total ergodicity**:
   both `bilateralCoordShift α`, its inverse, and all iterates preserve
   `Measure.infinitePi fun _ : ℤ ↦ μ`. Using finite-cylinder approximation and
   `TauCeti.MeasureTheory.measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul`, every
   positive iterate `(bilateralCoordShift α)^[m]` (`0 < m`) and its inverse iterate are proved
   ergodic (`MeasureTheory.ergodic_bilateralCoordShift_iterate`,
   `MeasureTheory.ergodic_bilateralCoordShift`). This yields almost-everywhere constancy of
   `m`-shift-invariant observables and forces `c =ᵐ 1 / 2` (in `ℝ` and `2⁻¹` in `ℝ≥0∞`) for any
   observable satisfying `c ∘ bilateralCoordShift α =ᵐ 1 - c`
   (`MeasureTheory.ae_eq_one_half_of_comp_bilateralCoordShift_eq_one_sub`,
   `MeasureTheory.ae_eq_inv_two_of_comp_bilateralCoordShift_eq_one_sub`).
3. **Past vs. nonnegative coordinate σ-algebras and one-sided projection**:
   `MeasureTheory.pastMeasurableSpace α` (coordinates `k < 0`) and
   `MeasureTheory.nonnegMeasurableSpace α` (coordinates `0 ≤ k`) are sub-σ-algebras of the
   product σ-algebra that are independent under `Measure.infinitePi fun _ : ℤ ↦ μ`
   (`MeasureTheory.indep_pastMeasurableSpace_nonnegMeasurableSpace`), giving Lebesgue and Bochner
   product-integral factorization (`MeasureTheory.lintegral_mul_of_measurable_past_nonneg`,
   `MeasureTheory.integral_mul_of_measurable_past_nonneg`). The one-sided projection
   `MeasureTheory.nonnegCoordProj α` restricts `ℤ → α` to `ℕ → α`, preserving
   `Measure.infinitePi` and intertwining `bilateralCoordShift α` with `TauCeti.Probability.shift α`,
   which yields total ergodicity of the one-sided Bernoulli shift by factor descent.
4. **Concrete witnesses**:
   positive witnesses for `unitInterval` (Lebesgue measure) and `Bool` (fair Bernoulli law), and
   negative witnesses for flipping and constant non-ergodic systems demonstrating the necessity of
   total (`m = 2`) ergodicity for the anti-invariant `1 / 2` theorem.

## Main declarations

- `MeasureTheory.bilateralCoordShift`, `MeasureTheory.bilateralCoordShift_def`,
  `MeasureTheory.bilateralCoordShift_symm_def`, `MeasureTheory.bilateralCoordShift_apply`,
  `MeasureTheory.bilateralCoordShift_symm_apply`,
  `MeasureTheory.bilateralCoordShift_iterate_apply`,
  `MeasureTheory.bilateralCoordShift_symm_iterate_apply`,
  `MeasureTheory.measurable_bilateralCoordShift`,
  `MeasureTheory.measurable_bilateralCoordShift_symm`.
- `MeasureTheory.measurePreserving_bilateralCoordShift`,
  `MeasureTheory.measurePreserving_bilateralCoordShift_symm`,
  `MeasureTheory.measurePreserving_bilateralCoordShift_iterate`,
  `MeasureTheory.measurePreserving_bilateralCoordShift_symm_iterate`,
  `MeasureTheory.ergodic_bilateralCoordShift_iterate`, `MeasureTheory.ergodic_bilateralCoordShift`,
  `MeasureTheory.ergodic_bilateralCoordShift_symm_iterate`,
  `MeasureTheory.ergodic_bilateralCoordShift_symm`,
  `MeasureTheory.ae_eq_const_of_ae_comp_bilateralCoordShift_iterate`,
  `MeasureTheory.ae_eq_const_of_ae_comp_bilateralCoordShift`,
  `MeasureTheory.ae_eq_one_half_of_comp_bilateralCoordShift_eq_one_sub`,
  `MeasureTheory.ae_eq_inv_two_of_comp_bilateralCoordShift_eq_one_sub`.
- `MeasureTheory.pastMeasurableSpace`, `MeasureTheory.pastMeasurableSpace_def`,
  `MeasureTheory.pastMeasurableSpace_le`, `MeasureTheory.nonnegMeasurableSpace`,
  `MeasureTheory.nonnegMeasurableSpace_def`, `MeasureTheory.nonnegMeasurableSpace_le`,
  `MeasureTheory.measurable_eval_pastMeasurableSpace`,
  `MeasureTheory.measurable_eval_nonnegMeasurableSpace`,
  `MeasureTheory.measurable_bilateralCoordShift_nonneg`,
  `MeasureTheory.measurable_bilateralCoordShift_symm_past`,
  `MeasureTheory.indep_pastMeasurableSpace_nonnegMeasurableSpace`,
  `MeasureTheory.indepFun_of_measurable_past_nonneg`,
  `MeasureTheory.lintegral_mul_of_measurable_past_nonneg`,
  `MeasureTheory.integral_mul_of_measurable_past_nonneg`,
  `MeasureTheory.nonnegCoordProj`, `MeasureTheory.nonnegCoordProj_def`,
  `MeasureTheory.nonnegCoordProj_apply`, `MeasureTheory.measurable_nonnegCoordProj`,
  `MeasureTheory.measurable_nonnegCoordProj_nonneg`,
  `MeasureTheory.nonnegMeasurableSpace_eq_comap_nonnegCoordProj`,
  `MeasureTheory.measurePreserving_nonnegCoordProj`,
  `MeasureTheory.nonnegCoordProj_bilateralCoordShift`,
  `MeasureTheory.semiconj_nonnegCoordProj_bilateralCoordShift`,
  `MeasureTheory.nonnegCoordProj_bilateralCoordShift_iterate`,
  `MeasureTheory.ergodic_shift_iterate_infinitePi_const`.
- `MeasureTheory.ergodic_bilateralCoordShift_iterate_unitInterval`,
  `MeasureTheory.indep_pastMeasurableSpace_nonnegMeasurableSpace_unitInterval`,
  `MeasureTheory.lintegral_indicator_past_nonneg_unitInterval`,
  `MeasureTheory.ergodic_bilateralCoordShift_iterate_bool`,
  `MeasureTheory.indep_pastMeasurableSpace_nonnegMeasurableSpace_bool`,
  `MeasureTheory.lintegral_indicator_past_nonneg_bool`,
  `MeasureTheory.not_ergodic_id_bernoulliBool`,
  `MeasureTheory.not_ergodic_not_iterate_two_bernoulliBool`,
  `MeasureTheory.not_ae_eq_one_half_not_bernoulliBool`,
  `MeasureTheory.not_ergodic_coordFlip_infinitePi_bool`,
  `MeasureTheory.not_ergodic_const_infinitePi_bool`.

## References

* Maximilian Engel, Guillermo Olicón-Méndez, Nathalie Unger, Stefanie Winkelmann,
  *Synchronization and random attractors for reaction jump processes*, arXiv:2207.00602 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### 1. Bilateral coordinate shift on `ℤ → α` -/

section BilateralShift

/-- The bilateral left coordinate shift `ω ↦ (k ↦ ω (k + 1))` on `ℤ → α`, bundled as a
measurable equivalence with inverse `ω ↦ (k ↦ ω (k - 1))`. -/
@[expose] def bilateralCoordShift (α : Type*) [MeasurableSpace α] : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun ω k := ω (k + 1)
  invFun ω k := ω (k - 1)
  left_inv ω := funext fun k ↦ by simp
  right_inv ω := funext fun k ↦ by simp
  measurable_toFun := Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  measurable_invFun := Measurable.of_eval fun k ↦ measurable_pi_apply (k - 1)

variable {α : Type*} [MeasurableSpace α]

/-- Definitional unfolding of the forward map of `MeasureTheory.bilateralCoordShift`. -/
theorem bilateralCoordShift_def :
    (bilateralCoordShift α : (ℤ → α) → (ℤ → α)) = fun ω k ↦ ω (k + 1) := rfl

/-- Definitional unfolding of the inverse map of `MeasureTheory.bilateralCoordShift`. -/
theorem bilateralCoordShift_symm_def :
    ((bilateralCoordShift α).symm : (ℤ → α) → (ℤ → α)) = fun ω k ↦ ω (k - 1) := rfl

/-- Pointwise evaluation of `MeasureTheory.bilateralCoordShift`. -/
@[simp, grind =]
theorem bilateralCoordShift_apply (ω : ℤ → α) (k : ℤ) :
    bilateralCoordShift α ω k = ω (k + 1) := rfl

/-- Pointwise evaluation of `(MeasureTheory.bilateralCoordShift α).symm`. -/
@[simp, grind =]
theorem bilateralCoordShift_symm_apply (ω : ℤ → α) (k : ℤ) :
    (bilateralCoordShift α).symm ω k = ω (k - 1) := rfl

/-- Forward `n`-fold iteration of `MeasureTheory.bilateralCoordShift` translates coordinates by
`+ n`. -/
@[simp, grind =]
theorem bilateralCoordShift_iterate_apply (n : ℕ) (ω : ℤ → α) (k : ℤ) :
    (bilateralCoordShift α)^[n] ω k = ω (k + n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, bilateralCoordShift_apply]
    exact congrArg ω (by omega)

/-- Backward `n`-fold iteration of `(MeasureTheory.bilateralCoordShift α).symm` translates
coordinates by `- n`. -/
@[simp, grind =]
theorem bilateralCoordShift_symm_iterate_apply (n : ℕ) (ω : ℤ → α) (k : ℤ) :
    ((bilateralCoordShift α).symm)^[n] ω k = ω (k - n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, bilateralCoordShift_symm_apply]
    exact congrArg ω (by omega)

/-- Measurability of `MeasureTheory.bilateralCoordShift`. -/
@[fun_prop]
theorem measurable_bilateralCoordShift : Measurable (bilateralCoordShift α) :=
  (bilateralCoordShift α).measurable

/-- Measurability of `(MeasureTheory.bilateralCoordShift α).symm`. -/
@[fun_prop]
theorem measurable_bilateralCoordShift_symm : Measurable (bilateralCoordShift α).symm :=
  (bilateralCoordShift α).symm.measurable

private def bilateralCoordShiftPow (m : ℕ) : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun := (bilateralCoordShift α)^[m]
  invFun := ((bilateralCoordShift α).symm)^[m]
  left_inv ω := funext fun k ↦ by simp
  right_inv ω := funext fun k ↦ by simp
  measurable_toFun := measurable_bilateralCoordShift.iterate m
  measurable_invFun := measurable_bilateralCoordShift_symm.iterate m

end BilateralShift

/-! ### 2. Measure preservation, total ergodicity, and anti-invariant dichotomy -/

section TotalErgodicity

variable {α : Type*} [MeasurableSpace α]

/-- `MeasureTheory.bilateralCoordShift` preserves the doubly infinite i.i.d. product measure
`Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem measurePreserving_bilateralCoordShift (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (bilateralCoordShift α)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  ⟨measurable_bilateralCoordShift,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) (add_left_injective 1)⟩

/-- `(MeasureTheory.bilateralCoordShift α).symm` preserves the doubly infinite i.i.d. product
measure `Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem measurePreserving_bilateralCoordShift_symm (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (bilateralCoordShift α).symm
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (measurePreserving_bilateralCoordShift μ).symm (bilateralCoordShift α)

/-- Every iterate `(MeasureTheory.bilateralCoordShift α)^[n]` preserves
`Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem measurePreserving_bilateralCoordShift_iterate (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) :
    MeasurePreserving ((bilateralCoordShift α)^[n])
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (measurePreserving_bilateralCoordShift μ).iterate n

/-- Every inverse iterate `((MeasureTheory.bilateralCoordShift α).symm)^[n]` preserves
`Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem measurePreserving_bilateralCoordShift_symm_iterate (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (((bilateralCoordShift α).symm)^[n])
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (measurePreserving_bilateralCoordShift_symm μ).iterate n

private lemma exists_disjoint_shift_finset {m : ℕ} (hm : 0 < m) (J : Finset ℤ) :
    ∃ K : ℕ, Disjoint J (J.image fun k ↦ k + ((m * K : ℕ) : ℤ)) := by
  by_cases hJ : J.Nonempty
  · refine ⟨(J.max' hJ - J.min' hJ).toNat + 1, Finset.disjoint_left.mpr fun x hxJ hxImg ↦ ?_⟩
    obtain ⟨k, hkJ, hxk⟩ := Finset.mem_image.mp hxImg
    have hmin_max : J.min' hJ ≤ J.max' hJ := J.min'_le _ (J.max'_mem hJ)
    have hk_ge : J.min' hJ ≤ k := J.min'_le k hkJ
    have hx_le : x ≤ J.max' hJ := J.le_max' x hxJ
    have hK_le : ((J.max' hJ - J.min' hJ).toNat + 1 : ℤ) ≤
        ((m * ((J.max' hJ - J.min' hJ).toNat + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left ((J.max' hJ - J.min' hJ).toNat + 1) hm
    have htoNat : ((J.max' hJ - J.min' hJ).toNat : ℤ) = J.max' hJ - J.min' hJ :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hmin_max)
    omega
  · refine ⟨0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    exact Finset.disjoint_empty_left _

/-- **Total ergodicity of the bilateral Bernoulli shift.** For every probability measure `μ` on
`α` and every positive integer `m > 0`, the `m`-th iterate `(bilateralCoordShift α)^[m]` is
ergodic with respect to the doubly infinite product measure `Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem ergodic_bilateralCoordShift_iterate (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) :
    Ergodic ((bilateralCoordShift α)^[m]) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  let P : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hmp : MeasurePreserving ((bilateralCoordShift α)^[m]) P P :=
    measurePreserving_bilateralCoordShift_iterate μ m
  refine Ergodic.of_preimage_eq hmp fun s hs hs_inv ↦ ?_
  have h01 : P s = 0 ∨ P s = 1 := by
    refine TauCeti.MeasureTheory.measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul ?_
    intro ε hε
    obtain ⟨J, S, hS, hJS⟩ :=
      TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt (ρ := P)
        hs.nullMeasurableSet (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨K, hdisj⟩ := exists_disjoint_shift_finset hm J
    let N : ℕ := m * K
    let t : Set (ℤ → α) := cylinder (α := fun _ : ℤ ↦ α) J S
    let t' : Set (ℤ → α) := ((bilateralCoordShift α)^[N]) ⁻¹' t
    have ht_meas : MeasurableSet t := MeasurableSet.cylinder (α := fun _ : ℤ ↦ α) J hS
    have hN_inv : ((bilateralCoordShift α)^[N]) ⁻¹' s = s := by
      rw [show N = m * K from rfl, iterate_mul]
      exact Function.IsFixedPt.preimage_iterate hs_inv K
    have ht'_symm : P (t' ∆ s) = P (t ∆ s) := by
      have hpre : t' ∆ s = ((bilateralCoordShift α)^[N]) ⁻¹' (t ∆ s) := by
        rw [Set.preimage_symmDiff, hN_inv]
      rw [hpre, (measurePreserving_bilateralCoordShift_iterate μ N).measure_preimage
        (ht_meas.nullMeasurableSet.symmDiff hs.nullMeasurableSet)]
    have hinter : P.real (t ∩ t') = P.real t * P.real t' := by
      let Z : ℤ → (ℤ → α) → α := fun k ω ↦ ω k
      have hindep : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
        hindep (fun k ↦ measurable_pi_apply k) (Finset.disjoint_coe.mpr hdisj)
      have ht_block : MeasurableSet[TauCeti.Probability.blockSigma Z ↑J] t := by
        rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
        exact ⟨S, hS, rfl⟩
      have ht'_block :
          MeasurableSet[TauCeti.Probability.blockSigma Z
            ↑(J.image fun k ↦ k + (N : ℤ))] t' := by
        have hmap : Measurable[TauCeti.Probability.blockSigma Z ↑(J.image fun k ↦ k + (N : ℤ))]
            (fun ω : ℤ → α ↦ fun i : J ↦ Z (i.val + (N : ℤ)) ω) :=
          @Measurable.of_eval _ _ _
            (TauCeti.Probability.blockSigma Z ↑(J.image fun k ↦ k + (N : ℤ))) _ _
            fun i ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ i.property))
        have hpre_t' : t' = (fun ω : ℤ → α ↦ fun i : J ↦ Z (i.val + (N : ℤ)) ω) ⁻¹' S := by
          ext ω
          simp [t', t, cylinder, Finset.restrict_def, Z]
        rw [hpre_t']
        exact hmap hS
      have hmul : P (t ∩ t') = P t * P t' := (Indep_iff _ _ P).mp hind t t' ht_block ht'_block
      simp only [Measure.real, hmul, ENNReal.toReal_mul]
    exact ⟨t, t', ENNReal.toReal_lt_of_lt_ofReal hJS,
      ENNReal.toReal_lt_of_lt_ofReal (ht'_symm ▸ hJS), hinter⟩
  rcases h01 with hzero | hone
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inr (ae_iff.mpr (by simpa using hzero)))
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((mem_ae_iff_prob_eq_one hs).2 hone))

/-- **Ergodicity of the bilateral Bernoulli shift.** For every probability measure `μ` on `α`,
`bilateralCoordShift α` is ergodic with respect to `Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem ergodic_bilateralCoordShift (μ : Measure α) [IsProbabilityMeasure μ] :
    Ergodic (bilateralCoordShift α) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  simpa only [iterate_one] using ergodic_bilateralCoordShift_iterate μ zero_lt_one

/-- Every positive inverse iterate `((bilateralCoordShift α).symm)^[m]` (`0 < m`) is ergodic with
respect to `Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem ergodic_bilateralCoordShift_symm_iterate (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) :
    Ergodic (((bilateralCoordShift α).symm)^[m]) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hpow : Ergodic (bilateralCoordShiftPow (α := α) m) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
    ergodic_bilateralCoordShift_iterate μ hm
  exact hpow.symm

/-- `(bilateralCoordShift α).symm` is ergodic with respect to
`Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem ergodic_bilateralCoordShift_symm (μ : Measure α) [IsProbabilityMeasure μ] :
    Ergodic (bilateralCoordShift α).symm (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (ergodic_bilateralCoordShift μ).symm

/-- **Almost-everywhere constancy under a positive iterate of the bilateral Bernoulli shift.** Any
almost-everywhere measurable function into a nonempty countably separated measurable space (such as
`ℝ` or `ℝ≥0∞`) that is almost everywhere invariant under `(bilateralCoordShift α)^[m]` (`0 < m`)
is almost everywhere constant. -/
theorem ae_eq_const_of_ae_comp_bilateralCoordShift_iterate {β : Type*} [MeasurableSpace β]
    [Nonempty β] [MeasurableSpace.CountablySeparated β]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {c : (ℤ → α) → β} (hc : AEMeasurable c (Measure.infinitePi fun _ : ℤ ↦ μ))
    (hinv : c ∘ (bilateralCoordShift α)^[m] =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] c) :
    ∃ c₀ : β, c =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] fun _ ↦ c₀ :=
  (ergodic_bilateralCoordShift_iterate μ hm).ae_eq_const_of_ae_eq_comp₀ hc.nullMeasurable hinv

/-- Any almost-everywhere measurable function into a nonempty countably separated measurable space
that is almost everywhere invariant under `bilateralCoordShift α` is almost everywhere constant. -/
theorem ae_eq_const_of_ae_comp_bilateralCoordShift {β : Type*} [MeasurableSpace β]
    [Nonempty β] [MeasurableSpace.CountablySeparated β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {c : (ℤ → α) → β} (hc : AEMeasurable c (Measure.infinitePi fun _ : ℤ ↦ μ))
    (hinv : c ∘ bilateralCoordShift α =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] c) :
    ∃ c₀ : β, c =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] fun _ ↦ c₀ :=
  (ergodic_bilateralCoordShift μ).ae_eq_const_of_ae_eq_comp₀ hc.nullMeasurable hinv

/-- **Anti-invariant `1 / 2` theorem (`ℝ`-valued).** If `c : (ℤ → α) → ℝ` is almost everywhere
measurable and satisfies `c (bilateralCoordShift α ω) = 1 - c ω` for almost every `ω` under
`Measure.infinitePi fun _ : ℤ ↦ μ`, then `c` equals `1 / 2` almost everywhere. -/
theorem ae_eq_one_half_of_comp_bilateralCoordShift_eq_one_sub (μ : Measure α)
    [IsProbabilityMeasure μ] {c : (ℤ → α) → ℝ}
    (hc : AEMeasurable c (Measure.infinitePi fun _ : ℤ ↦ μ))
    (hanti : (fun ω ↦ c (bilateralCoordShift α ω)) =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ]
      fun ω ↦ 1 - c ω) :
    c =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] fun _ ↦ (1 / 2 : ℝ) := by
  let P : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hmp := measurePreserving_bilateralCoordShift μ
  have hinv2 : c ∘ (bilateralCoordShift α)^[2] =ᵐ[P] c := by
    have hshift := hmp.quasiMeasurePreserving.ae_eq_comp hanti
    filter_upwards [hshift, hanti] with ω h1 h2
    change c (bilateralCoordShift α (bilateralCoordShift α ω)) = c ω
    dsimp only [comp_apply] at h1
    rw [h1]
    linarith
  obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_ae_comp_bilateralCoordShift_iterate μ (by norm_num) hc hinv2
  have hconst_shift := hmp.quasiMeasurePreserving.ae_eq_comp hc₀
  have hcomb : ∀ᵐ ω ∂P, c₀ = 1 - c₀ := by
    filter_upwards [hc₀, hconst_shift, hanti] with ω hω hωs hanti_ω
    dsimp only [comp_apply] at hω hωs hanti_ω
    linarith
  obtain ⟨_, hc₀_eq⟩ := hcomb.exists
  have hc₀_half : c₀ = 1 / 2 := by linarith
  exact hc₀_half ▸ hc₀

/-- **Anti-invariant `2⁻¹` theorem (`ℝ≥0∞`-valued).** If `c : (ℤ → α) → ℝ≥0∞` is almost
everywhere measurable and satisfies `c (bilateralCoordShift α ω) = 1 - c ω` for almost every `ω`
under `Measure.infinitePi fun _ : ℤ ↦ μ`, then `c` equals `2⁻¹` almost everywhere. -/
theorem ae_eq_inv_two_of_comp_bilateralCoordShift_eq_one_sub (μ : Measure α)
    [IsProbabilityMeasure μ] {c : (ℤ → α) → ℝ≥0∞}
    (hc : AEMeasurable c (Measure.infinitePi fun _ : ℤ ↦ μ))
    (hanti : (fun ω ↦ c (bilateralCoordShift α ω)) =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ]
      fun ω ↦ 1 - c ω) :
    c =ᵐ[Measure.infinitePi fun _ : ℤ ↦ μ] fun _ ↦ (2⁻¹ : ℝ≥0∞) := by
  let P : Measure (ℤ → α) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hmp := measurePreserving_bilateralCoordShift μ
  have hmp_symm := measurePreserving_bilateralCoordShift_symm μ
  have hle1 : ∀ᵐ ω ∂P, c ω ≤ 1 := by
    have hshift_le : ∀ᵐ ω ∂P, c (bilateralCoordShift α ω) ≤ 1 :=
      hanti.mono fun ω hω ↦ hω.le.trans tsub_le_self
    have hpull := hmp_symm.quasiMeasurePreserving.tendsto_ae.eventually hshift_le
    exact hpull.mono fun ω hω ↦ by simpa only [MeasurableEquiv.apply_symm_apply] using hω
  have hinv2 : c ∘ (bilateralCoordShift α)^[2] =ᵐ[P] c := by
    have hshift := hmp.quasiMeasurePreserving.ae_eq_comp hanti
    filter_upwards [hshift, hanti, hle1] with ω h1 h2 hle
    change c (bilateralCoordShift α (bilateralCoordShift α ω)) = c ω
    dsimp only [comp_apply] at h1
    rw [h1, h2]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
  obtain ⟨c₀, hc₀⟩ := ae_eq_const_of_ae_comp_bilateralCoordShift_iterate μ (by norm_num) hc hinv2
  have hconst_shift := hmp.quasiMeasurePreserving.ae_eq_comp hc₀
  have hcomb : ∀ᵐ ω ∂P, c₀ = 1 - c₀ ∧ c₀ ≤ 1 := by
    filter_upwards [hc₀, hconst_shift, hanti, hle1] with ω hω hωs hanti_ω hle
    dsimp only [comp_apply] at hω hωs hanti_ω
    refine ⟨?_, hω ▸ hle⟩
    calc c₀ = c (bilateralCoordShift α ω) := hωs.symm
      _ = 1 - c ω := hanti_ω
      _ = 1 - c₀ := by rw [hω]
  obtain ⟨_, hc₀_eq, hc₀_le⟩ := hcomb.exists
  have hc₀_half : c₀ = 2⁻¹ := by
    have hsum : c₀ + c₀ = 1 := by
      conv_lhs => lhs; rw [hc₀_eq]
      exact tsub_add_cancel_of_le hc₀_le
    have htwo : (2 : ℝ≥0∞) * c₀ = 1 := by rw [two_mul, hsum]
    calc c₀ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * c₀) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [htwo, mul_one]
  exact hc₀_half ▸ hc₀

end TotalErgodicity

/-! ### 3. Past vs. nonnegative coordinate σ-algebras and one-sided projection -/

section PastFuture

/-- The past coordinate σ-algebra on `ℤ → α`, generated by the negative coordinates `k < 0`. -/
@[implicit_reducible, expose]
def pastMeasurableSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace (ℤ → α) :=
  MeasurableSpace.comap (fun (ω : ℤ → α) (k : {k : ℤ // k < 0}) ↦ ω k.val) inferInstance

/-- The nonnegative coordinate σ-algebra on `ℤ → α`, generated by the coordinates `0 ≤ k`. -/
@[implicit_reducible, expose]
def nonnegMeasurableSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace (ℤ → α) :=
  MeasurableSpace.comap (fun (ω : ℤ → α) (k : {k : ℤ // 0 ≤ k}) ↦ ω k.val) inferInstance

variable {α : Type*} [MeasurableSpace α]

/-- Definitional unfolding of `MeasureTheory.pastMeasurableSpace`. -/
theorem pastMeasurableSpace_def :
    pastMeasurableSpace α =
      MeasurableSpace.comap (fun (ω : ℤ → α) (k : {k : ℤ // k < 0}) ↦ ω k.val) inferInstance := rfl

/-- Definitional unfolding of `MeasureTheory.nonnegMeasurableSpace`. -/
theorem nonnegMeasurableSpace_def :
    nonnegMeasurableSpace α =
      MeasurableSpace.comap (fun (ω : ℤ → α) (k : {k : ℤ // 0 ≤ k}) ↦ ω k.val) inferInstance := rfl

/-- `pastMeasurableSpace α` is a sub-σ-algebra of the product σ-algebra on `ℤ → α`. -/
theorem pastMeasurableSpace_le :
    pastMeasurableSpace α ≤ (inferInstance : MeasurableSpace (ℤ → α)) := by
  rw [pastMeasurableSpace_def]
  have hm : Measurable (fun (ω : ℤ → α) (k : {k : ℤ // k < 0}) ↦ ω k.val) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  exact hm.comap_le

/-- `nonnegMeasurableSpace α` is a sub-σ-algebra of the product σ-algebra on `ℤ → α`. -/
theorem nonnegMeasurableSpace_le :
    nonnegMeasurableSpace α ≤ (inferInstance : MeasurableSpace (ℤ → α)) := by
  rw [nonnegMeasurableSpace_def]
  have hm : Measurable (fun (ω : ℤ → α) (k : {k : ℤ // 0 ≤ k}) ↦ ω k.val) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  exact hm.comap_le

/-- Every coordinate evaluation at a negative index `k < 0` is measurable for
`pastMeasurableSpace α`. -/
theorem measurable_eval_pastMeasurableSpace {k : ℤ} (hk : k < 0) :
    Measurable[pastMeasurableSpace α] (fun ω : ℤ → α ↦ ω k) := by
  rw [pastMeasurableSpace_def]
  have hpi : Measurable (fun y : {i : ℤ // i < 0} → α ↦ y ⟨k, hk⟩) :=
    measurable_pi_apply (⟨k, hk⟩ : {i : ℤ // i < 0})
  have hcom : Measurable[MeasurableSpace.comap
      (fun (ω : ℤ → α) (i : {i : ℤ // i < 0}) ↦ ω i.val) inferInstance]
      (fun (ω : ℤ → α) (i : {i : ℤ // i < 0}) ↦ ω i.val) := comap_measurable _
  exact hpi.comp hcom

/-- Every coordinate evaluation at a nonnegative index `0 ≤ k` is measurable for
`nonnegMeasurableSpace α`. -/
theorem measurable_eval_nonnegMeasurableSpace {k : ℤ} (hk : 0 ≤ k) :
    Measurable[nonnegMeasurableSpace α] (fun ω : ℤ → α ↦ ω k) := by
  rw [nonnegMeasurableSpace_def]
  have hpi : Measurable (fun y : {i : ℤ // 0 ≤ i} → α ↦ y ⟨k, hk⟩) :=
    measurable_pi_apply (⟨k, hk⟩ : {i : ℤ // 0 ≤ i})
  have hcom : Measurable[MeasurableSpace.comap
      (fun (ω : ℤ → α) (i : {i : ℤ // 0 ≤ i}) ↦ ω i.val) inferInstance]
      (fun (ω : ℤ → α) (i : {i : ℤ // 0 ≤ i}) ↦ ω i.val) := comap_measurable _
  exact hpi.comp hcom

/-- `bilateralCoordShift α` is measurable with respect to `nonnegMeasurableSpace α` on both
domain and codomain. -/
theorem measurable_bilateralCoordShift_nonneg :
    Measurable[nonnegMeasurableSpace α, nonnegMeasurableSpace α] (bilateralCoordShift α) := by
  refine measurable_iff_comap_le.mpr ?_
  rw [nonnegMeasurableSpace_def, MeasurableSpace.comap_comp]
  let _ : MeasurableSpace (ℤ → α) := nonnegMeasurableSpace α
  exact (measurable_pi_iff.mpr fun k : {k : ℤ // 0 ≤ k} ↦
    measurable_eval_nonnegMeasurableSpace (k := k.val + 1) (by omega)).comap_le

/-- `(bilateralCoordShift α).symm` is measurable with respect to `pastMeasurableSpace α` on both
domain and codomain. -/
theorem measurable_bilateralCoordShift_symm_past :
    Measurable[pastMeasurableSpace α, pastMeasurableSpace α] (bilateralCoordShift α).symm := by
  refine measurable_iff_comap_le.mpr ?_
  rw [pastMeasurableSpace_def, MeasurableSpace.comap_comp]
  let _ : MeasurableSpace (ℤ → α) := pastMeasurableSpace α
  exact (measurable_pi_iff.mpr fun k : {k : ℤ // k < 0} ↦
    measurable_eval_pastMeasurableSpace (k := k.val - 1) (by omega)).comap_le

/-- Restriction of a two-sided sequence `ω : ℤ → α` to its nonnegative coordinates `ℕ → α`. -/
@[expose] def nonnegCoordProj (α : Type*) (ω : ℤ → α) (n : ℕ) : α := ω n

omit [MeasurableSpace α] in
/-- Definitional unfolding of `MeasureTheory.nonnegCoordProj`. -/
theorem nonnegCoordProj_def :
    nonnegCoordProj α = fun (ω : ℤ → α) (n : ℕ) ↦ ω n := rfl

omit [MeasurableSpace α] in
/-- Pointwise evaluation of `MeasureTheory.nonnegCoordProj`. -/
@[simp, grind =]
theorem nonnegCoordProj_apply (ω : ℤ → α) (n : ℕ) :
    nonnegCoordProj α ω n = ω n := rfl

/-- Measurability of `MeasureTheory.nonnegCoordProj` with respect to the product σ-algebras. -/
@[fun_prop]
theorem measurable_nonnegCoordProj : Measurable (nonnegCoordProj α) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n : ℤ)

/-- `MeasureTheory.nonnegCoordProj α` is measurable with respect to `nonnegMeasurableSpace α`. -/
theorem measurable_nonnegCoordProj_nonneg :
    Measurable[nonnegMeasurableSpace α] (nonnegCoordProj α) := by
  let _ : MeasurableSpace (ℤ → α) := nonnegMeasurableSpace α
  exact measurable_pi_iff.mpr fun n ↦ measurable_eval_nonnegMeasurableSpace (Int.natCast_nonneg n)

/-- `nonnegMeasurableSpace α` coincides with the σ-algebra generated by `nonnegCoordProj α`. -/
theorem nonnegMeasurableSpace_eq_comap_nonnegCoordProj :
    nonnegMeasurableSpace α = MeasurableSpace.comap (nonnegCoordProj α) inferInstance := by
  refine le_antisymm ?_ measurable_nonnegCoordProj_nonneg.comap_le
  rw [nonnegMeasurableSpace_def]
  have heq : (fun (ω : ℤ → α) (k : {k : ℤ // 0 ≤ k}) ↦ ω k.val) =
      fun ω k ↦ nonnegCoordProj α ω k.val.toNat := by
    ext ω k
    simp only [nonnegCoordProj_apply, Int.toNat_of_nonneg k.property]
  rw [heq]
  let _ : MeasurableSpace (ℤ → α) := MeasurableSpace.comap (nonnegCoordProj α) inferInstance
  exact (measurable_pi_iff.mpr fun k : {k : ℤ // 0 ≤ k} ↦
    (measurable_pi_apply k.val.toNat).comp (comap_measurable (nonnegCoordProj α))).comap_le

/-- **Past–future independence.** Under `Measure.infinitePi fun _ : ℤ ↦ μ`, the past coordinate
σ-algebra `pastMeasurableSpace α` (`k < 0`) and the nonnegative coordinate σ-algebra
`nonnegMeasurableSpace α` (`0 ≤ k`) are independent. -/
theorem indep_pastMeasurableSpace_nonnegMeasurableSpace (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ProbabilityTheory.Indep (pastMeasurableSpace α) (nonnegMeasurableSpace α)
      (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hdisj : Disjoint {k : ℤ | k < 0} {k : ℤ | 0 ≤ k} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
  exact (IndepFun_iff_Indep _ _ _).mp
    (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ μ) hdisj)

/-- Any observable measurable for `pastMeasurableSpace α` and any observable measurable for
`nonnegMeasurableSpace α` are independent under `Measure.infinitePi fun _ : ℤ ↦ μ`. -/
theorem indepFun_of_measurable_past_nonneg (μ : Measure α) [IsProbabilityMeasure μ]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {g : (ℤ → α) → β} {h : (ℤ → α) → γ}
    (hg : Measurable[pastMeasurableSpace α] g)
    (hh : Measurable[nonnegMeasurableSpace α] h) :
    ProbabilityTheory.IndepFun g h (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le (indep_pastMeasurableSpace_nonnegMeasurableSpace μ)
      hg.comap_le hh.comap_le)

/-- **Lebesgue product factorization for past and nonnegative observables.** Under
`Measure.infinitePi fun _ : ℤ ↦ μ`, the Lebesgue integral of a product `g * h` of a
`pastMeasurableSpace`-measurable and a `nonnegMeasurableSpace`-measurable `ℝ≥0∞`-observable
factors as the product of the integrals. -/
theorem lintegral_mul_of_measurable_past_nonneg (μ : Measure α) [IsProbabilityMeasure μ]
    {g h : (ℤ → α) → ℝ≥0∞}
    (hg : Measurable[pastMeasurableSpace α] g)
    (hh : Measurable[nonnegMeasurableSpace α] h) :
    ∫⁻ ω, g ω * h ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ) =
      (∫⁻ ω, g ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ)) *
        ∫⁻ ω, h ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ) :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    pastMeasurableSpace_le nonnegMeasurableSpace_le
    (indep_pastMeasurableSpace_nonnegMeasurableSpace μ) hg hh

/-- **Bochner product factorization for past and nonnegative real observables.** Under
`Measure.infinitePi fun _ : ℤ ↦ μ`, the Bochner integral of `g * h` factors for any
`pastMeasurableSpace`-measurable `g : (ℤ → α) → ℝ` and `nonnegMeasurableSpace`-measurable
`h : (ℤ → α) → ℝ`. -/
theorem integral_mul_of_measurable_past_nonneg (μ : Measure α) [IsProbabilityMeasure μ]
    {g h : (ℤ → α) → ℝ}
    (hg : Measurable[pastMeasurableSpace α] g)
    (hh : Measurable[nonnegMeasurableSpace α] h) :
    ∫ ω, g ω * h ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ) =
      (∫ ω, g ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ)) *
        ∫ ω, h ω ∂(Measure.infinitePi fun _ : ℤ ↦ μ) :=
  (indepFun_of_measurable_past_nonneg μ hg hh).integral_fun_mul_eq_mul_integral
    (hg.mono pastMeasurableSpace_le le_rfl).aestronglyMeasurable
    (hh.mono nonnegMeasurableSpace_le le_rfl).aestronglyMeasurable

/-- The one-sided projection `nonnegCoordProj α` is measure-preserving from the bilateral product
measure `Measure.infinitePi fun _ : ℤ ↦ μ` to the one-sided product measure
`Measure.infinitePi fun _ : ℕ ↦ μ`. -/
theorem measurePreserving_nonnegCoordProj (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (nonnegCoordProj α)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  ⟨measurable_nonnegCoordProj,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) Nat.cast_injective⟩

/-- `nonnegCoordProj α` intertwines `bilateralCoordShift α` with the one-sided shift
`TauCeti.Probability.shift α`. -/
theorem nonnegCoordProj_bilateralCoordShift (ω : ℤ → α) :
    nonnegCoordProj α (bilateralCoordShift α ω) =
      TauCeti.Probability.shift α (nonnegCoordProj α ω) := by
  ext n
  simp [nonnegCoordProj_apply, bilateralCoordShift_apply, TauCeti.Probability.shift_apply]

/-- `nonnegCoordProj α` is a semiconjugacy from `bilateralCoordShift α` to
`TauCeti.Probability.shift α`. -/
theorem semiconj_nonnegCoordProj_bilateralCoordShift :
    Semiconj (nonnegCoordProj α) (bilateralCoordShift α) (TauCeti.Probability.shift α) :=
  nonnegCoordProj_bilateralCoordShift

/-- Iterated intertwining between `(bilateralCoordShift α)^[n]` and
`(TauCeti.Probability.shift α)^[n]` along `nonnegCoordProj α`. -/
theorem nonnegCoordProj_bilateralCoordShift_iterate (n : ℕ) (ω : ℤ → α) :
    nonnegCoordProj α ((bilateralCoordShift α)^[n] ω) =
      (TauCeti.Probability.shift α)^[n] (nonnegCoordProj α ω) :=
  (semiconj_nonnegCoordProj_bilateralCoordShift.iterate_right n) ω

/-- **Total ergodicity of the one-sided Bernoulli shift via bilateral factor descent.** For every
probability measure `μ` on `α` and every `m > 0`, `(TauCeti.Probability.shift α)^[m]` is ergodic
with respect to `Measure.infinitePi fun _ : ℕ ↦ μ`. -/
theorem ergodic_shift_iterate_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) :
    Ergodic ((TauCeti.Probability.shift α)^[m]) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (measurePreserving_nonnegCoordProj μ).ergodic_of_ergodic_semiconj
    (ergodic_bilateralCoordShift_iterate μ hm)
    (TauCeti.Probability.measurable_shift.iterate m)
    (semiconj_nonnegCoordProj_bilateralCoordShift.iterate_right m)

end PastFuture

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

open scoped unitInterval

/-- **Positive witness (`unitInterval`).** Every positive iterate `(bilateralCoordShift I)^[m]`
(`0 < m`) is ergodic with respect to the doubly infinite Lebesgue product measure on `ℤ → I`. -/
theorem ergodic_bilateralCoordShift_iterate_unitInterval {m : ℕ} (hm : 0 < m) :
    Ergodic ((bilateralCoordShift I)^[m]) (Measure.infinitePi fun _ : ℤ ↦ (volume : Measure I)) :=
  ergodic_bilateralCoordShift_iterate (volume : Measure I) hm

/-- **Positive witness (`unitInterval`).** Under the doubly infinite Lebesgue product measure on
`ℤ → I`, `pastMeasurableSpace I` and `nonnegMeasurableSpace I` are independent. -/
theorem indep_pastMeasurableSpace_nonnegMeasurableSpace_unitInterval :
    ProbabilityTheory.Indep (pastMeasurableSpace I) (nonnegMeasurableSpace I)
      (Measure.infinitePi fun _ : ℤ ↦ (volume : Measure I)) :=
  indep_pastMeasurableSpace_nonnegMeasurableSpace (volume : Measure I)

/-- **Concrete `unitInterval` factorization witness.** For the past event `{ω | ω (-1) ≤ 1 / 2}`
and nonnegative event `{ω | ω 0 ≤ 1 / 2}`, the product of their indicator observables integrates
to `(4 : ℝ≥0∞)⁻¹` under the doubly infinite Lebesgue product measure. -/
theorem lintegral_indicator_past_nonneg_unitInterval :
    let P : Measure (ℤ → I) := Measure.infinitePi fun _ : ℤ ↦ (volume : Measure I)
    let half : I := ⟨1 / 2, by norm_num⟩
    let A : Set (ℤ → I) := {ω | ω (-1) ≤ half}
    let B : Set (ℤ → I) := {ω | ω 0 ≤ half}
    ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P =
      (4 : ℝ≥0∞)⁻¹ := by
  intro P half A B
  have hA_past : MeasurableSet[pastMeasurableSpace I] A :=
    measurable_eval_pastMeasurableSpace (by omega) measurableSet_Iic
  have hB_nonneg : MeasurableSet[nonnegMeasurableSpace I] B :=
    measurable_eval_nonnegMeasurableSpace (by omega) measurableSet_Iic
  have hg_meas : Measurable[pastMeasurableSpace I] (A.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hA_past
  have hh_meas : Measurable[nonnegMeasurableSpace I] (B.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hB_nonneg
  have hmul := lintegral_mul_of_measurable_past_nonneg (volume : Measure I) hg_meas hh_meas
  have h1 : ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P A := by
    rw [lintegral_indicator (pastMeasurableSpace_le _ hA_past), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
  have h2 : ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P B := by
    rw [lintegral_indicator (nonnegMeasurableSpace_le _ hB_nonneg), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
  have hPA : P A = 2⁻¹ := by
    have hpre : A = (fun ω : ℤ → I ↦ ω (-1)) ⁻¹' Set.Iic half := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (-1)) measurableSet_Iic,
      Measure.infinitePi_map_eval, unitInterval.volume_Iic]
    simp [half, ENNReal.ofReal_inv_of_pos]
  have hPB : P B = 2⁻¹ := by
    have hpre : B = (fun ω : ℤ → I ↦ ω 0) ⁻¹' Set.Iic half := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      Measure.infinitePi_map_eval, unitInterval.volume_Iic]
    simp [half, ENNReal.ofReal_inv_of_pos]
  rw [hmul, h1, h2, hPA, hPB, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma bernoulliBool_singleton_true :
    Ber(true, false, ⟨1 / 2, by norm_num⟩) {true} = 2⁻¹ := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (mem_singleton true) (by decide), ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (1 / 2) = 2⁻¹
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma bernoulliBool_singleton_false :
    Ber(true, false, ⟨1 / 2, by norm_num⟩) {false} = 2⁻¹ := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
    (by decide) (mem_singleton false), ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (1 - 1 / 2) = 2⁻¹
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **Positive witness (`Bool`).** Every positive iterate `(bilateralCoordShift Bool)^[m]`
(`0 < m`) is ergodic with respect to the fair binary product measure
`Measure.infinitePi fun _ : ℤ ↦ Ber(true, false, ⟨1 / 2, by norm_num⟩)`. -/
theorem ergodic_bilateralCoordShift_iterate_bool {m : ℕ} (hm : 0 < m) :
    Ergodic ((bilateralCoordShift Bool)^[m])
      (Measure.infinitePi fun _ : ℤ ↦ Ber(true, false, ⟨1 / 2, by norm_num⟩)) :=
  ergodic_bilateralCoordShift_iterate Ber(true, false, ⟨1 / 2, by norm_num⟩) hm

/-- **Positive witness (`Bool`).** Under the fair binary product measure on `ℤ → Bool`,
`pastMeasurableSpace Bool` and `nonnegMeasurableSpace Bool` are independent. -/
theorem indep_pastMeasurableSpace_nonnegMeasurableSpace_bool :
    ProbabilityTheory.Indep (pastMeasurableSpace Bool) (nonnegMeasurableSpace Bool)
      (Measure.infinitePi fun _ : ℤ ↦ Ber(true, false, ⟨1 / 2, by norm_num⟩)) :=
  indep_pastMeasurableSpace_nonnegMeasurableSpace Ber(true, false, ⟨1 / 2, by norm_num⟩)

/-- **Concrete `Bool` factorization witness.** Under the fair binary product measure on `ℤ → Bool`,
the indicators of `{ω | ω (-1) = true}` and `{ω | ω 0 = true}` have product integral `4⁻¹`. -/
theorem lintegral_indicator_past_nonneg_bool :
    let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
    let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ μ
    let A : Set (ℤ → Bool) := {ω | ω (-1) = true}
    let B : Set (ℤ → Bool) := {ω | ω 0 = true}
    ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P =
      (4 : ℝ≥0∞)⁻¹ := by
  intro μ P A B
  have hA_past : MeasurableSet[pastMeasurableSpace Bool] A :=
    measurable_eval_pastMeasurableSpace (by omega) (measurableSet_singleton true)
  have hB_nonneg : MeasurableSet[nonnegMeasurableSpace Bool] B :=
    measurable_eval_nonnegMeasurableSpace (by omega) (measurableSet_singleton true)
  have hg_meas : Measurable[pastMeasurableSpace Bool] (A.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hA_past
  have hh_meas : Measurable[nonnegMeasurableSpace Bool] (B.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hB_nonneg
  have hmul := lintegral_mul_of_measurable_past_nonneg μ hg_meas hh_meas
  have h1 : ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P A := by
    rw [lintegral_indicator (pastMeasurableSpace_le _ hA_past), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
  have h2 : ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P B := by
    rw [lintegral_indicator (nonnegMeasurableSpace_le _ hB_nonneg), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
  have hPA : P A = 2⁻¹ := by
    have hpre : A = (fun ω : ℤ → Bool ↦ ω (-1)) ⁻¹' {true} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (-1)) (measurableSet_singleton true),
      Measure.infinitePi_map_eval]
    exact bernoulliBool_singleton_true
  have hPB : P B = 2⁻¹ := by
    have hpre : B = (fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {true} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      Measure.infinitePi_map_eval]
    exact bernoulliBool_singleton_true
  rw [hmul, h1, h2, hPA, hPB, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- **Negative constant-orbit witness.** On `Bool` with fair Bernoulli measure
`Ber(true, false, ⟨1 / 2, by norm_num⟩)`, the identity map is measure-preserving yet not
ergodic. -/
theorem not_ergodic_id_bernoulliBool :
    ¬ Ergodic (id : Bool → Bool) Ber(true, false, ⟨1 / 2, by norm_num⟩) := by
  intro hErg
  have h01 := hErg.toPreErgodic.prob_eq_zero_or_one (s := {true})
    (measurableSet_singleton true).nullMeasurableSet (by simp)
  rw [bernoulliBool_singleton_true] at h01
  rcases h01 with h0 | h1
  · norm_num at h0
  · norm_num at h1

/-- **Negative flipping `m = 2` witness.** On `Bool` with fair Bernoulli measure, the flipping
map `Bool.not` is ergodic, yet its square `Bool.not^[2] = id` is not ergodic. -/
theorem not_ergodic_not_iterate_two_bernoulliBool :
    Ergodic Bool.not Ber(true, false, ⟨1 / 2, by norm_num⟩) ∧
      ¬ Ergodic (Bool.not^[2]) Ber(true, false, ⟨1 / 2, by norm_num⟩) := by
  let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
  have hmp : MeasurePreserving Bool.not μ μ := by
    refine ⟨measurable_id, ?_⟩
    rw [map_bernoulliMeasure]
    simp only [Bool.not_true, Bool.not_false]
    ext s hs
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · simp [μ, ht, hf]
    · simp only [μ, bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf,
        bernoulliMeasure_apply_of_notMem_of_mem _ hs hf ht, ENNReal.coe_inj]
      ext
      simp [unitInterval.coe_symm_eq]
      norm_num
    · simp only [μ, bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf,
        bernoulliMeasure_apply_of_mem_of_notMem _ hs hf ht, ENNReal.coe_inj]
      ext
      simp [unitInterval.coe_symm_eq]
      norm_num
    · simp [μ, ht, hf]
  have hErg : Ergodic Bool.not μ := by
    refine Ergodic.of_preimage_eq hmp fun s _ hs_inv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff]
    by_cases ht : true ∈ s
    · have hf : false ∈ s := by
        have hmem : false ∈ Bool.not ⁻¹' s := by simpa using ht
        rwa [hs_inv] at hmem
      left
      refine Eventually.of_forall fun b ↦ ?_
      cases b
      · exact hf
      · exact ht
    · have hf : false ∉ s := fun hmem ↦ by
        have hmem' : true ∈ Bool.not ⁻¹' s := by simpa using hmem
        rw [hs_inv] at hmem'
        exact ht hmem'
      right
      refine Eventually.of_forall fun b ↦ ?_
      cases b
      · exact hf
      · exact ht
  have h2 : Bool.not^[2] = id := funext fun b ↦ by cases b <;> rfl
  exact ⟨hErg, h2 ▸ not_ergodic_id_bernoulliBool⟩

/-- **Sharpness witness for the anti-invariant `1 / 2` theorem.** For the ergodic flipping map
`Bool.not` on `(Bool, Ber(true, false, ⟨1 / 2, by norm_num⟩))` (which fails `m = 2` ergodicity),
the measurable observable `c b := if b then 1 else 0` satisfies `c (Bool.not b) = 1 - c b`
everywhere, yet `c` is not almost everywhere equal to `1 / 2`. -/
theorem not_ae_eq_one_half_not_bernoulliBool :
    let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
    let c : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∀ b : Bool, c (Bool.not b) = 1 - c b) ∧ ¬ (c =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ)) := by
  intro μ c
  refine ⟨fun b ↦ by cases b <;> norm_num [c], fun hae ↦ ?_⟩
  have hpos : 0 < μ {true} := by
    rw [bernoulliBool_singleton_true]
    exact ENNReal.inv_pos.mpr (by norm_num)
  have hmem : ∃ b ∈ ({true} : Set Bool), c b = (1 / 2 : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hsub : ({true} : Set Bool) ⊆ {b | c b ≠ (1 / 2 : ℝ)} := fun b hb ↦ hnone b hb
    have hzero : μ {true} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    exact hpos.ne' hzero
  obtain ⟨b, hb, hcb⟩ := hmem
  rw [mem_singleton_iff] at hb
  subst hb
  norm_num [c] at hcb

/-- **Negative flipping witness on sequence space.** On `ℤ → Bool` with the fair Bernoulli product
measure, coordinatewise negation `ω ↦ (k ↦ !(ω k))` preserves the measure yet fails to be ergodic
because the parity event `{ω | ω 0 = ω 1}` is invariant and has measure `2⁻¹`. -/
theorem not_ergodic_coordFlip_infinitePi_bool :
    let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
    let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ μ
    ¬ Ergodic (fun (ω : ℤ → Bool) k ↦ !(ω k)) P := by
  intro μ P hErg
  let S : Set (ℤ → Bool) := {ω | ω 0 = ω 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hS_inv : (fun (ω : ℤ → Bool) k ↦ !(ω k)) ⁻¹' S = S := by
    ext ω
    simp [S]
  have h01 := hErg.toPreErgodic.prob_eq_zero_or_one hS_meas.nullMeasurableSet
    (by rw [hS_inv])
  have hP01 : P.map (fun ω : ℤ → Bool ↦ (ω 0, ω 1)) = μ.prod μ :=
    Measure.infinitePi_map_eval_prod (by norm_num : (0 : ℤ) ≠ 1)
  let D : Set (Bool × Bool) := {p | p.1 = p.2}
  have hD_meas : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hS_pre : S = (fun ω : ℤ → Bool ↦ (ω 0, ω 1)) ⁻¹' D := rfl
  have hPS : P S = 2⁻¹ := by
    have hpair : Measurable fun ω : ℤ → Bool ↦ (ω 0, ω 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    rw [hS_pre, ← Measure.map_apply hpair hD_meas, hP01, Measure.prod_apply hD_meas]
    have hsec : ∀ x : Bool, μ (Prod.mk x ⁻¹' D) = 2⁻¹ := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' D = {x} := by
        ext y
        simp [D, eq_comm]
      rw [hpre]
      cases x
      · exact bernoulliBool_singleton_false
      · exact bernoulliBool_singleton_true
    simp_rw [hsec, lintegral_const, measure_univ, mul_one]
  rw [hPS] at h01
  rcases h01 with h0 | h1
  · norm_num at h0
  · norm_num at h1

/-- **Negative constant-map witness on sequence space.** On `ℤ → Bool` with the fair Bernoulli
product measure, the constant map `fun _ _ ↦ true` fails to preserve the measure and is therefore
not ergodic. -/
theorem not_ergodic_const_infinitePi_bool :
    let μ : Measure Bool := Ber(true, false, ⟨1 / 2, by norm_num⟩)
    let P : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ μ
    ¬ Ergodic (fun _ : ℤ → Bool ↦ fun _ : ℤ ↦ true) P := by
  intro μ P hErg
  let A : Set (ℤ → Bool) := {ω | ω 0 = false}
  have hA_meas : MeasurableSet A := by
    change MeasurableSet ((fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {false})
    exact (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton false)
  have hmp := hErg.toMeasurePreserving.measure_preimage hA_meas.nullMeasurableSet
  have hpre : (fun _ : ℤ → Bool ↦ fun _ : ℤ ↦ true) ⁻¹' A = ∅ := by
    ext ω
    simp [A]
  have hPA : P A = 2⁻¹ := by
    have hpreA : A = (fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {false} := rfl
    rw [hpreA, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      Measure.infinitePi_map_eval]
    exact bernoulliBool_singleton_false
  rw [hpre, measure_empty, hPA] at hmp
  exact ENNReal.inv_ne_zero.mpr (by norm_num) hmp.symm

end Witnesses

end MeasureTheory
