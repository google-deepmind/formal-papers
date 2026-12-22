module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Semigroups.ComplexHilbertAdjoint
public import PaperLib.Analysis.Semigroups.GearhartPruss

import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Pseudo-Spectral Bound and the Prüss–Greiner–Gearhart–Herbst Theorem

This module defines the extended-real **pseudo-spectral bound**
`TauCeti.Semigroups.complexPseudoSpectralBound` of a complex unbounded operator `A : Z →ₗ.[ℂ] Z`,
establishes the half-line Plancherel identity (`integral_norm_sq_resolvent_complexGenerator_eq`) and
vertical resolvent `L²` estimates (`norm_sq_resolvent_complexGenerator_vertical_le`), proves
`s₀(A) ≤ ω₀(S)` on arbitrary complex Banach spaces
(`complexPseudoSpectralBound_complexGenerator_le_growthBound`), and proves the equality
`ω₀(S) = s₀(A)` on complex Hilbert spaces (`growthBound_eq_complexPseudoSpectralBound`, ABHN
Theorem 5.2.1).

## Main declarations

* `TauCeti.Semigroups.complexPseudoSpectralBound`: the extended-real pseudo-spectral bound
  `s₀(A) = inf {r ∈ ℝ | s(A) < r ∧ ∃ C > 0, ∀ z, r < z.re → ‖R(z, A)‖ ≤ C}`, with
  `complexPseudoSpectralBound_def`, `complexPseudoSpectralBound_le_of_bound`,
  `exists_resolvent_bound_of_complexPseudoSpectralBound_lt`,
  `complexSpectralBound_le_complexPseudoSpectralBound`, `complexPseudoSpectralBound_subScalar`, and
  `complexPseudoSpectralBound_subsingleton`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_norm_sq_resolvent_complexGenerator_eq`:
  exact Plancherel identity
  `∫ τ in Ioi 0, e^{-2 α τ} ‖S.realOperator τ x‖ ^ 2 = (2 π)⁻¹ ∫ s, ‖R(α + i s, A) x‖ ^ 2`
  whenever `(α : EReal) > S.growthBound`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_sq_resolvent_complexGenerator_vertical_le`:
  resolvent-identity bound on `‖R(r + i s, A) x‖` along `Re z = r` in terms of `‖R(σ + i s, A) x‖`
  for `σ > max ω₀ r`.
* `StronglyContinuousSemigroup.complexPseudoSpectralBound_complexGenerator_le_growthBound`:
  the general Banach-space inequality `s₀(A) ≤ ω₀(S)`.
* `StronglyContinuousSemigroup.growthBound_eq_complexPseudoSpectralBound`:
  on any complex Hilbert space `H`,
  `S.growthBound = complexPseudoSpectralBound (S.complexGenerator hS)`.
* Non-vacuity and sharpness witness: `TauCeti.Semigroups.complexPseudoSpectralBound_neg_one_id`,
  showing `s₀ = ω₀ = -1` for the damped semigroup `t ↦ e^{-t} id` on `ℂ`.

## References

* Filippo Dell'Oro, *A remark on the growth rate of operator semigroups under resolvent bounds*,
  arXiv:2505.12807 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap

namespace TauCeti.Semigroups

/-! ### Section 1: Extended-real pseudo-spectral bound -/

section PseudoSpectralBound

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The **pseudo-spectral bound** `s₀(A)` of a complex unbounded operator `A : Z →ₗ.[ℂ] Z`,
valued in `EReal`:
`s₀(A) = inf {r ∈ ℝ | s(A) < r ∧ ∃ C > 0, ∀ z : ℂ, r < z.re → ‖R(z, A)‖ ≤ C}`. -/
@[expose]
noncomputable def complexPseudoSpectralBound (A : Z →ₗ.[ℂ] Z) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r : ℝ | complexSpectralBound A < (r : EReal) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, r < z.re → ‖LinearPMap.resolvent A z‖ ≤ C})

/-- Definitional unfolding of `complexPseudoSpectralBound`. -/
theorem complexPseudoSpectralBound_def (A : Z →ₗ.[ℂ] Z) :
    complexPseudoSpectralBound A =
      sInf ((fun r : ℝ ↦ (r : EReal)) ''
        {r : ℝ | complexSpectralBound A < (r : EReal) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, r < z.re → ‖LinearPMap.resolvent A z‖ ≤ C}) :=
  rfl

/-- Upper bound on `complexPseudoSpectralBound A` from any uniform right-half-plane resolvent
estimate at `r` strictly above `complexSpectralBound A`. -/
theorem complexPseudoSpectralBound_le_of_bound {A : Z →ₗ.[ℂ] Z} {r C : ℝ}
    (hr : complexSpectralBound A < (r : EReal)) (hC : 0 < C)
    (hbound : ∀ z : ℂ, r < z.re → ‖LinearPMap.resolvent A z‖ ≤ C) :
    complexPseudoSpectralBound A ≤ (r : EReal) :=
  sInf_le ⟨r, ⟨hr, C, hC, hbound⟩, rfl⟩

/-- Every real `r` strictly above `complexPseudoSpectralBound A` satisfies
`complexSpectralBound A < r` and admits a uniform positive resolvent bound on `{z | r < z.re}`. -/
theorem exists_resolvent_bound_of_complexPseudoSpectralBound_lt {A : Z →ₗ.[ℂ] Z} {r : ℝ}
    (hr : complexPseudoSpectralBound A < (r : EReal)) :
    complexSpectralBound A < (r : EReal) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, r < z.re → ‖LinearPMap.resolvent A z‖ ≤ C := by
  obtain ⟨_, ⟨r', ⟨hr's, C, hC, hbound⟩, rfl⟩, hlt⟩ := sInf_lt_iff.mp hr
  have hr'r : r' < r := EReal.coe_lt_coe_iff.mp hlt
  refine ⟨hr's.trans (EReal.coe_lt_coe_iff.mpr hr'r), C, hC, fun z hz ↦ ?_⟩
  exact hbound z (hr'r.trans hz)

/-- The spectral bound never exceeds the pseudo-spectral bound: `s(A) ≤ s₀(A)`. -/
theorem complexSpectralBound_le_complexPseudoSpectralBound (A : Z →ₗ.[ℂ] Z) :
    complexSpectralBound A ≤ complexPseudoSpectralBound A := by
  rw [complexPseudoSpectralBound_def]
  refine le_sInf ?_
  rintro _ ⟨r, ⟨hrs, -⟩, rfl⟩
  exact hrs.le

/-- Subtracting a complex scalar shift `w • I` translates `complexPseudoSpectralBound A` by
`-w.re`. -/
@[simp]
theorem complexPseudoSpectralBound_subScalar (A : Z →ₗ.[ℂ] Z) (w : ℂ) :
    complexPseudoSpectralBound (LinearPMap.subScalar A w) =
      complexPseudoSpectralBound A - (w.re : EReal) := by
  have hle : ∀ (B : Z →ₗ.[ℂ] Z) (u : ℂ),
      complexPseudoSpectralBound (LinearPMap.subScalar B u) ≤
        complexPseudoSpectralBound B - (u.re : EReal) := fun B u ↦ by
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot u.re)) (.inl (EReal.coe_ne_top u.re)),
      complexPseudoSpectralBound_def]
    refine le_sInf ?_
    rintro _ ⟨r, ⟨hrs, C, hC, hbound⟩, rfl⟩
    have hrs' : complexSpectralBound (LinearPMap.subScalar B u) < ((r - u.re : ℝ) : EReal) := by
      rw [complexSpectralBound_subScalar, EReal.coe_sub]
      exact EReal.sub_lt_sub_of_lt_of_le hrs le_rfl (EReal.coe_ne_bot u.re)
        (EReal.coe_ne_top u.re)
    have hbound' : ∀ z : ℂ, r - u.re < z.re →
        ‖LinearPMap.resolvent (LinearPMap.subScalar B u) z‖ ≤ C := by
      intro z hz
      have hz_add : r < (z + u).re := by simp only [Complex.add_re]; linarith
      have hmem : z + u ∈ B.continuousResolventSet :=
        mem_continuousResolventSet_of_complexSpectralBound_lt
          (hrs.trans (EReal.coe_lt_coe_iff.mpr hz_add))
      rw [TauCeti.LinearPMap.resolvent_subScalar hmem]
      exact hbound (z + u) hz_add
    have hle_sub := complexPseudoSpectralBound_le_of_bound hrs' hC hbound'
    calc complexPseudoSpectralBound (LinearPMap.subScalar B u) + (u.re : EReal)
        ≤ ((r - u.re : ℝ) : EReal) + (u.re : EReal) := add_le_add_left hle_sub _
      _ = (r : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
  refine le_antisymm (hle A w) ?_
  have hback := hle (LinearPMap.subScalar A w) (-w)
  rw [LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero,
    Complex.neg_re, sub_eq_add_neg, ← EReal.coe_neg, neg_neg] at hback
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot w.re))
    (.inl (EReal.coe_ne_top w.re))).mpr hback

/-- On a subsingleton complex normed space, `complexPseudoSpectralBound A = ⊥`. -/
@[simp]
theorem complexPseudoSpectralBound_subsingleton [Subsingleton Z] (A : Z →ₗ.[ℂ] Z) :
    complexPseudoSpectralBound A = ⊥ := by
  have hspec : complexSpectralBound A = ⊥ := by
    rw [complexSpectralBound_eq_bot_iff, Set.eq_empty_iff_forall_notMem]
    intro z hz
    rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_continuousResolventSet_iff] at hz
    apply hz
    refine ⟨(0 : Z →L[ℂ] Z), ⟨fun _ ↦ by convert A.domain.zero_mem,
      fun y ↦ Subsingleton.elim _ y, fun x ↦ Subsingleton.elim _ (x : Z)⟩⟩
  rw [eq_bot_iff, le_bot_iff, EReal.eq_bot_iff_forall_lt]
  intro ω
  have hbound : complexPseudoSpectralBound A ≤ ((ω - 1 : ℝ) : EReal) :=
    complexPseudoSpectralBound_le_of_bound (by rw [hspec]; exact EReal.bot_lt_coe _)
      one_pos fun z _ ↦ by
        rw [Subsingleton.elim (LinearPMap.resolvent A z) 0, norm_zero]
        exact zero_le_one
  exact hbound.trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))

end PseudoSpectralBound

namespace StronglyContinuousSemigroup

/-! ### Section 2: General Banach inequality `s₀(A) ≤ ω₀(S)` -/

section BanachInequality

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- On any complex Banach space, the pseudo-spectral bound never exceeds the growth bound:
`s₀(A) ≤ ω₀(S)`. -/
theorem complexPseudoSpectralBound_complexGenerator_le_growthBound
    (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear) :
    complexPseudoSpectralBound (S.complexGenerator hS) ≤ S.growthBound := by
  rw [S.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  have hω : ω < r := EReal.coe_lt_coe_iff.mp hr
  have hr_spec : complexSpectralBound (S.complexGenerator hS) < (r : EReal) :=
    (S.complexSpectralBound_complexGenerator_le_growthBound hS).trans_lt
      ((S.growthBound_le_of_hasGrowthBound hb).trans_lt hr)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  refine complexPseudoSpectralBound_le_of_bound hr_spec (div_pos hM_pos (sub_pos.mpr hω))
    fun z hz ↦ ?_
  have hω_z : ω < z.re := hω.trans hz
  exact (S.norm_resolvent_complexGenerator_le hS hb hω_z).trans
    (div_le_div_of_nonneg_left hM_pos.le (sub_pos.mpr hω) (by linarith))

end BanachInequality

/-! ### Section 3: Bochner–Plancherel resolvent identity and vertical `L²` estimates -/

section PlancherelResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dampedOrbit_integrable_of_lt {S : StronglyContinuousSemigroup H} {ω M α : ℝ}
    (hb : S.HasGrowthBound ω M) (hα : ω < α) (x : H) :
    Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(α * s)) • S.realOperator s x) t) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(α * s)) • S.realOperator s x) t) volume := by
    refine Continuous.aestronglyMeasurable ?_ |>.indicator measurableSet_Ioi
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)
  have hdom_int : Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ (M * ‖x‖) * Real.exp ((-(α - ω)) * s)) t) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -(α - ω)) (by linarith) 0).const_mul (M * ‖x‖)
  refine hdom_int.mono' hmeas (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      neg_mul]
    have hst : ‖S.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb.bound t (Set.mem_Ioi.mp ht).le) (norm_nonneg x))
    calc Real.exp (-(α * t)) * ‖S.realOperator t x‖
        ≤ Real.exp (-(α * t)) * (M * Real.exp (ω * t) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hst (Real.exp_nonneg _)
      _ = (M * ‖x‖) * (Real.exp (-(α * t)) * Real.exp (ω * t)) := by ring
      _ = (M * ‖x‖) * Real.exp (-((α - ω) * t)) := by
          rw [← Real.exp_add]
          congr 2
          ring
  · simp [Set.indicator_of_notMem ht]

private lemma dampedOrbit_memLp_two_of_lt {S : StronglyContinuousSemigroup H} {ω M α : ℝ}
    (hb : S.HasGrowthBound ω M) (hα : ω < α) (x : H) :
    MemLp (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(α * s)) • S.realOperator s x) t) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ Real.exp (-(α * s)) • S.realOperator s x) t) volume := by
    refine Continuous.aestronglyMeasurable ?_ |>.indicator measurableSet_Ioi
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom_int : Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun s ↦ (M * ‖x‖) ^ 2 * Real.exp ((-2 * (α - ω)) * s)) t) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -2 * (α - ω)) (by linarith) 0).const_mul
      ((M * ‖x‖) ^ 2)
  refine hdom_int.mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hst : ‖S.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb.bound t (Set.mem_Ioi.mp ht).le) (norm_nonneg x))
    calc (Real.exp (-(α * t)) * ‖S.realOperator t x‖) ^ 2
        ≤ (Real.exp (-(α * t)) * (M * Real.exp (ω * t) * ‖x‖)) ^ 2 := by gcongr
      _ = (M * ‖x‖) ^ 2 * (Real.exp (-(α * t)) * Real.exp (ω * t)) ^ 2 := by ring
      _ = (M * ‖x‖) ^ 2 * Real.exp ((-2 * (α - ω)) * t) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]
          congr 2
          ring
  · simp [Set.indicator_of_notMem ht]

private lemma bochnerFourier_dampedOrbit_eq_of_lt (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω M α : ℝ} (hb : S.HasGrowthBound ω M) (hα : ω < α)
    (x : H) (s : ℝ) :
    bochnerFourier (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
        (fun τ ↦ Real.exp (-(α * τ)) • S.realOperator τ x) t) s =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        LinearPMap.resolvent (S.complexGenerator hS) ((α : ℂ) + (s : ℂ) * Complex.I) x := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
  congr 1
  have hz_re : ω < ((α : ℂ) + (s : ℂ) * Complex.I).re := by simpa using hα
  rw [S.resolvent_complexGenerator_apply hS hb hz_re x, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    rw [← algebraMap_smul ℂ (Real.exp (-(α * t))), Complex.coe_algebraMap, smul_smul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  · simp [Set.indicator_of_notMem ht]

/-- **Hilbert-space Plancherel identity for semigroup resolvents** (`\eqref{PLANCH}`):
for any `(α : EReal) > S.growthBound` and `x : H`,
`∫ τ in Ioi 0, e^{-2 α τ} ‖S(τ) x‖^2 dτ = (2π)⁻¹ ∫ s, ‖R(α + i s, A) x‖^2 ds`,
with `Integrable` membership on both sides. -/
theorem integral_norm_sq_resolvent_complexGenerator_eq (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {α : ℝ} (hα : S.growthBound < (α : EReal)) (x : H) :
    Integrable (fun s : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((α : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2)
        volume ∧
      IntegrableOn (fun τ : ℝ ↦ Real.exp ((-2 * α) * τ) * ‖S.realOperator τ x‖ ^ 2)
        (Set.Ioi (0 : ℝ)) volume ∧
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * α) * τ) * ‖S.realOperator τ x‖ ^ 2) =
        (2 * Real.pi)⁻¹ * ∫ s : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((α : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 := by
  have hω'_ex : ∃ ω' M, S.HasGrowthBound ω' M ∧ (ω' : EReal) < (α : EReal) := by
    rw [S.growthBound_def, sInf_lt_iff] at hα
    obtain ⟨_, ⟨ω', ⟨M, hb'⟩, rfl⟩, hlt'⟩ := hα
    exact ⟨ω', M, hb', hlt'⟩
  obtain ⟨ω', M, hb', hlt'⟩ := hω'_ex
  have hlt_real : ω' < α := EReal.coe_lt_coe_iff.mp hlt'
  let f : ℝ → H := fun τ ↦
    Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ Real.exp (-(α * u)) • S.realOperator u x) τ
  have hf_int : Integrable f volume := dampedOrbit_integrable_of_lt hb' hlt_real x
  have hf₂ : MemLp f 2 volume := dampedOrbit_memLp_two_of_lt hb' hlt_real x
  have hpl := hf_int.integral_norm_sq_bochnerFourier_eq hf₂
  have hFf_int : Integrable (fun s : ℝ ↦ ‖bochnerFourier f s‖ ^ 2) volume :=
    (hf_int.memLp_bochnerFourier_two hf₂).norm.integrable_sq
  have hLHS : (fun τ : ℝ ↦ ‖f τ‖ ^ 2) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun τ ↦ Real.exp ((-2 * α) * τ) * ‖S.realOperator τ x‖ ^ 2) := by
    ext τ
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem hτ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_pow]
      congr 1
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    · simp [f, Set.indicator_of_notMem hτ]
  have hf_sq_int : IntegrableOn
      (fun τ : ℝ ↦ Real.exp ((-2 * α) * τ) * ‖S.realOperator τ x‖ ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := hf₂.norm.integrable_sq
    rwa [hLHS, integrable_indicator_iff measurableSet_Ioi] at h1
  have hRHS : (fun s : ℝ ↦ ‖bochnerFourier f s‖ ^ 2) = fun s : ℝ ↦
      (2 * Real.pi)⁻¹ *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((α : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 := by
    ext s
    rw [bochnerFourier_dampedOrbit_eq_of_lt S hS hb' hlt_real x s, norm_smul, mul_pow]
    congr 1
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hpi _).le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hpi.le]
    have hexp : (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hres_int : Integrable (fun s : ℝ ↦
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((α : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2)
      volume := by
    rw [hRHS] at hFf_int
    have hmul := hFf_int.const_mul (2 * Real.pi)
    refine hmul.congr (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  refine ⟨hres_int, hf_sq_int, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← hLHS, ← hpl, hRHS, integral_const_mul]

/-- Resolvent-identity vertical line comparison: if `r, σ > s(A)` with `‖R(r + i s, A)‖ ≤ C`
and `σ > ω₀(S)`, then `s ↦ ‖R(r + i s, A) x‖ ^ 2` is integrable on `ℝ` with explicit `L²` bound
dominated by `(1 + |σ - r| * C) ^ 2` times the `L²` integral along `Re z = σ`. -/
theorem norm_sq_resolvent_complexGenerator_vertical_le (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {r σ C : ℝ}
    (hr : complexSpectralBound (S.complexGenerator hS) < (r : EReal))
    (hσ : S.growthBound < (σ : EReal))
    (hσ_spec : complexSpectralBound (S.complexGenerator hS) < (σ : EReal))
    (hC : 0 ≤ C)
    (hbound : ∀ s : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((r : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C)
    (x : H) :
    Integrable (fun s : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((r : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2)
        volume ∧
      (∫ s : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((r : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) ≤
        (1 + |σ - r| * C) ^ 2 * ∫ s : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((σ : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 := by
  let A := S.complexGenerator hS
  obtain ⟨hres_σ_int, -⟩ := S.integral_norm_sq_resolvent_complexGenerator_eq hS hσ x
  have hpoint : ∀ s : ℝ,
      ‖A.resolvent ((r : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 ≤
        (1 + |σ - r| * C) ^ 2 * ‖A.resolvent ((σ : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2 := by
    intro s
    set lam : ℂ := (r : ℂ) + (s : ℂ) * Complex.I
    set mu : ℂ := (σ : ℂ) + (s : ℂ) * Complex.I
    have hlam : lam ∈ A.continuousResolventSet :=
      mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa [lam] using hr)
    have hmu : mu ∈ A.continuousResolventSet :=
      mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa [mu] using hσ_spec)
    have hsub : mu - lam = ((σ - r : ℝ) : ℂ) := by
      dsimp only [lam, mu]
      push_cast
      ring
    have hrid := LinearPMap.resolvent_sub_resolvent_apply hlam hmu x
    have hnorm_sub : ‖mu - lam‖ = |σ - r| := by
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    have hR : A.resolvent lam x =
        A.resolvent mu x + (mu - lam) • A.resolvent lam (A.resolvent mu x) :=
      eq_add_of_sub_eq' hrid
    have hle_norm : ‖A.resolvent lam x‖ ≤ (1 + |σ - r| * C) * ‖A.resolvent mu x‖ := by
      have hC_pos : 0 ≤ C := hC
      calc ‖A.resolvent lam x‖
          ≤ ‖A.resolvent mu x‖ + ‖(mu - lam) • A.resolvent lam (A.resolvent mu x)‖ := by
            rw [hR]; exact norm_add_le _ _
        _ = ‖A.resolvent mu x‖ + |σ - r| * ‖A.resolvent lam (A.resolvent mu x)‖ := by
            rw [norm_smul, hnorm_sub]
        _ ≤ ‖A.resolvent mu x‖ + |σ - r| * (‖A.resolvent lam‖ * ‖A.resolvent mu x‖) := by
            gcongr; exact (A.resolvent lam).le_opNorm _
        _ ≤ ‖A.resolvent mu x‖ + |σ - r| * (C * ‖A.resolvent mu x‖) := by
            gcongr; exact hbound s
        _ = (1 + |σ - r| * C) * ‖A.resolvent mu x‖ := by ring
    calc ‖A.resolvent lam x‖ ^ 2
        ≤ ((1 + |σ - r| * C) * ‖A.resolvent mu x‖) ^ 2 := by gcongr
      _ = (1 + |σ - r| * C) ^ 2 * ‖A.resolvent mu x‖ ^ 2 := by ring
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      ‖A.resolvent ((r : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) volume := by
    have hcontOn : ContinuousOn A.resolvent A.continuousResolventSet :=
      (LinearPMap.analyticOnNhd_resolvent A).continuousOn
    have hcont : Continuous fun s : ℝ ↦ A.resolvent ((r : ℂ) + (s : ℂ) * Complex.I) :=
      hcontOn.comp_continuous (by fun_prop) fun s ↦
        mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa using hr)
    exact ((hcont.clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
  have hr_int : Integrable (fun s : ℝ ↦
      ‖A.resolvent ((r : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) volume := by
    refine (hres_σ_int.const_mul ((1 + |σ - r| * C) ^ 2)).mono' hmeas
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint s
  exact ⟨hr_int, (integral_mono hr_int (hres_σ_int.const_mul _) hpoint).trans_eq
    (integral_const_mul _ _)⟩

end PlancherelResolvent

/-! ### Section 4: Prüss–Greiner–Gearhart–Herbst theorem on complex Hilbert spaces -/

section PrussGreinerGearhartHerbst

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma resolvent_complexGenerator_pow_two_apply_real
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω₁ M₁ s : ℝ}
    (hb : S.HasGrowthBound ω₁ M₁) (hs : ω₁ < s) (x : H) :
    (LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) ^ 2) x =
      ∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-(s * t))) • S.realOperator t x := by
  have hpow2 :
      ((LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) ^ 2).restrictScalars ℝ) =
        ((LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ)).restrictScalars ℝ) ^ 2 := by
    ext y
    simp only [ContinuousLinearMap.coe_restrictScalars', pow_two,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hres0 : (LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ)).restrictScalars ℝ =
      S.resolvent hb s hs := by
    have hr := S.restrictScalars_resolvent_complexGenerator hS hb (lambda := (s : ℂ))
      (by simpa using hs)
    simpa [S.phaseShift_zero hS] using hr
  have happly0 : (LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) ^ 2) x =
      (S.resolvent hb s hs ^ (1 + 1)) x := by
    have hcon := congrArg (fun T : H →L[ℝ] H ↦ T x) hpow2
    simp only [ContinuousLinearMap.coe_restrictScalars', hres0] at hcon
    exact hcon
  rw [happly0, S.resolvent_pow_succ_apply hb 1 hs x]
  simp

private lemma differentiableOn_inner_resolvent_sq (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {s₀ : ℝ}
    (hs₀ : complexSpectralBound (S.complexGenerator hS) < (s₀ : EReal)) (x y : H) :
    DifferentiableOn ℂ (fun z : ℂ ↦
        ⟪y, (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2) x⟫_ℂ)
      {z : ℂ | s₀ < z.re} := by
  let A := S.complexGenerator hS
  have hsub : {z : ℂ | s₀ < z.re} ⊆ A.continuousResolventSet := fun z hz ↦
    mem_continuousResolventSet_of_complexSpectralBound_lt
      (hs₀.trans (EReal.coe_lt_coe_iff.mpr hz))
  have hdiff : DifferentiableOn ℂ A.resolvent {z : ℂ | s₀ < z.re} :=
    ((LinearPMap.analyticOnNhd_resolvent A).differentiableOn).mono hsub
  have hsq : DifferentiableOn ℂ (fun z : ℂ ↦ (A.resolvent z ^ 2) x) {z : ℂ | s₀ < z.re} := by
    have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ A.resolvent z * A.resolvent z)
        {z : ℂ | s₀ < z.re} := hdiff.mul hdiff
    have hev : DifferentiableOn ℂ (fun z : ℂ ↦ (A.resolvent z * A.resolvent z) x)
        {z : ℂ | s₀ < z.re} :=
      ((ContinuousLinearMap.apply ℂ H x).differentiable.comp_differentiableOn hmul)
    simpa only [pow_two] using hev
  exact (InnerProductSpace.toDual ℂ H y).differentiable.comp_differentiableOn hsq

omit [CompleteSpace H] in
private lemma norm_smul_resolvent_le_of_mem_domain {A : H →ₗ.[ℂ] H} {C : ℝ} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) (hR : ‖A.resolvent z‖ ≤ C) (x : A.domain) :
    ‖z‖ * ‖A.resolvent z (x : H)‖ ≤ ‖(x : H)‖ + C * ‖A x‖ := by
  have hzR : z • A.resolvent z (x : H) = (x : H) + A.resolvent z (A x) := by
    have h := LinearPMap.resolvent_smul_sub_apply hz x
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at h
    exact eq_add_of_sub_eq h
  have hop : ‖A.resolvent z (A x)‖ ≤ C * ‖A x‖ :=
    ((A.resolvent z).le_opNorm (A x)).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg (A x)))
  calc ‖z‖ * ‖A.resolvent z (x : H)‖
      = ‖z • A.resolvent z (x : H)‖ := (norm_smul z _).symm
    _ = ‖(x : H) + A.resolvent z (A x)‖ := by rw [hzR]
    _ ≤ ‖(x : H)‖ + ‖A.resolvent z (A x)‖ := norm_add_le _ _
    _ ≤ ‖(x : H)‖ + C * ‖A x‖ := add_le_add_right hop ‖(x : H)‖

private lemma hasHalfPlaneDecay_inner_resolvent_sq (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {σ₀ : ℝ}
    (hσ₀ : complexPseudoSpectralBound (S.complexGenerator hS) < (σ₀ : EReal))
    (x : (S.complexGenerator hS).domain)
    (y : ((S.complexGenerator hS)†).domain) :
    HasHalfPlaneDecay σ₀ 0 (fun z : ℂ ↦
      ⟪(y : H), (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2) (x : H)⟫_ℂ) := by
  let A := S.complexGenerator hS
  obtain ⟨hspec, C, hC, hbound⟩ := exists_resolvent_bound_of_complexPseudoSpectralBound_lt hσ₀
  refine ⟨differentiableOn_inner_resolvent_sq S hS hspec (x : H) (y : H), fun σ₁ hσ₁ ↦ ?_⟩
  let Bx : ℝ := ‖(x : H)‖ + C * ‖A x‖
  let By : ℝ := ‖(y : H)‖ + C * ‖(A†) y‖
  let C₀ : ℝ := max (4 * (C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖)) (4 * (Bx * By))
  refine ⟨C₀, le_trans (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
  have hz_gt : σ₀ < z.re := hσ₁.trans_le hz
  have hz_mem : z ∈ A.continuousResolventSet :=
    mem_continuousResolventSet_of_complexSpectralBound_lt
      (hspec.trans (EReal.coe_lt_coe_iff.mpr hz_gt))
  have hz_adj_mem : star z ∈ (A†).continuousResolventSet :=
    (S.mem_resolventSet_adjoint_complexGenerator_iff hS (star z)).mpr (by simpa using hz_mem)
  have hRz : ‖A.resolvent z‖ ≤ C := hbound z hz_gt
  have hRz_adj : ‖(A†).resolvent (star z)‖ ≤ C := by
    rw [S.norm_resolvent_adjoint_complexGenerator hS (by simpa using hz_mem), star_star]
    exact hRz
  have hF_eq : ⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ =
      ⟪(A†).resolvent (star z) (y : H), A.resolvent z (x : H)⟫_ℂ := by
    rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      S.resolvent_adjoint_complexGenerator hS (by simpa using hz_mem), star_star,
      ContinuousLinearMap.adjoint_inner_left]
  have hnorm_F : ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖ ≤
      ‖(A†).resolvent (star z) (y : H)‖ * ‖A.resolvent z (x : H)‖ := by
    rw [hF_eq]
    exact norm_inner_le_norm _ _
  by_cases h1 : ‖z‖ ≤ 1
  · have hF_le : ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖ ≤
        C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖ := by
      have hRy : ‖(A†).resolvent (star z) (y : H)‖ ≤ C * ‖(y : H)‖ :=
        (((A†).resolvent (star z)).le_opNorm (y : H)).trans
          (mul_le_mul_of_nonneg_right hRz_adj (norm_nonneg _))
      have hRx : ‖A.resolvent z (x : H)‖ ≤ C * ‖(x : H)‖ :=
        ((A.resolvent z).le_opNorm (x : H)).trans
          (mul_le_mul_of_nonneg_right hRz (norm_nonneg _))
      calc ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖
          ≤ ‖(A†).resolvent (star z) (y : H)‖ * ‖A.resolvent z (x : H)‖ := hnorm_F
        _ ≤ (C * ‖(y : H)‖) * (C * ‖(x : H)‖) :=
            mul_le_mul hRy hRx (norm_nonneg _) (by positivity)
        _ = C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖ := by ring
    have hden : (1 + ‖z‖) ^ (0 + 2) ≤ 4 := by
      have hz2 : 1 + ‖z‖ ≤ 2 := by linarith
      have hsq : (1 + ‖z‖) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hz2 2
      norm_num at hsq ⊢
      exact hsq
    calc ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖
        ≤ C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖ := hF_le
      _ ≤ 4 * (C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖) / (1 + ‖z‖) ^ (0 + 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc (C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖) * (1 + ‖z‖) ^ (0 + 2)
              ≤ (C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖) * 4 :=
                mul_le_mul_of_nonneg_left hden (by positivity)
            _ = 4 * (C ^ 2 * ‖(x : H)‖ * ‖(y : H)‖) := by ring
      _ ≤ C₀ / (1 + ‖z‖) ^ (0 + 2) := by gcongr; exact le_max_left _ _
  · push Not at h1
    have hx_b : ‖z‖ * ‖A.resolvent z (x : H)‖ ≤ Bx :=
      norm_smul_resolvent_le_of_mem_domain hz_mem hRz x
    have hy_b : ‖z‖ * ‖(A†).resolvent (star z) (y : H)‖ ≤ By := by
      have hy1 := norm_smul_resolvent_le_of_mem_domain hz_adj_mem hRz_adj y
      rwa [norm_star] at hy1
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans h1
    have hmul_b : ‖z‖ ^ 2 * ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖ ≤ Bx * By := by
      calc ‖z‖ ^ 2 * ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖
          ≤ ‖z‖ ^ 2 * (‖(A†).resolvent (star z) (y : H)‖ * ‖A.resolvent z (x : H)‖) := by
            gcongr
        _ = (‖z‖ * ‖(A†).resolvent (star z) (y : H)‖) *
              (‖z‖ * ‖A.resolvent z (x : H)‖) := by ring
        _ ≤ By * Bx := mul_le_mul hy_b hx_b (by positivity) (by positivity)
        _ = Bx * By := mul_comm _ _
    have hden : (1 + ‖z‖) ^ (0 + 2) ≤ 4 * ‖z‖ ^ 2 := by
      have hz2 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      have hsq : (1 + ‖z‖) ^ 2 ≤ (2 * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hz2 2
      norm_num at hsq ⊢
      linarith
    calc ‖⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ‖
        ≤ (Bx * By) / ‖z‖ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hz_pos)).mpr (by linarith)
      _ ≤ (4 * (Bx * By)) / (1 + ‖z‖) ^ (0 + 2) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hz_pos) (by positivity)]
          calc (Bx * By) * (1 + ‖z‖) ^ (0 + 2)
              ≤ (Bx * By) * (4 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hden (by positivity)
            _ = 4 * (Bx * By) * ‖z‖ ^ 2 := by ring
      _ ≤ C₀ / (1 + ‖z‖) ^ (0 + 2) := by gcongr; exact le_max_right _ _

private lemma integral_Ioi_exp_neg_mul_cexp_inner_eq
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {ω₁ M₁ s : ℝ}
    (hb : S.HasGrowthBound ω₁ M₁) (hs : ω₁ < s) (x y : H) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (t • ⟪y, S.realOperator t x⟫_ℂ)) =
      ⟪y, (LinearPMap.resolvent (S.complexGenerator hS) (s : ℂ) ^ 2) x⟫_ℂ := by
  rw [resolvent_complexGenerator_pow_two_apply_real S hS hb hs x]
  have hint_vec : IntegrableOn
      (fun t : ℝ ↦ (t * Real.exp (-(s * t))) • S.realOperator t x) (Set.Ioi (0 : ℝ)) := by
    simpa only [pow_one] using S.integrableOn_pow_mul_resolvent_integrand hb 1 s hs x
  have hcomm := (InnerProductSpace.toDual ℂ H y).integral_comp_comm hint_vec.integrable
  have hleft : (InnerProductSpace.toDual ℂ H y)
      (∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-(s * t))) • S.realOperator t x) =
      ⟪y, ∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-(s * t))) • S.realOperator t x⟫_ℂ := rfl
  rw [← hleft, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hcoe : (InnerProductSpace.toDual ℂ H y) ((t * Real.exp (-(s * t))) • S.realOperator t x) =
      ⟪y, (t * Real.exp (-(s * t))) • S.realOperator t x⟫_ℂ := rfl
  rw [hcoe, ← algebraMap_smul ℂ (t * Real.exp (-(s * t))), Complex.coe_algebraMap, inner_smul_right,
    Complex.real_smul]
  push_cast
  ring

private lemma inner_realOperator_eq_bromwich_on_domains
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {r : ℝ}
    (hr : complexPseudoSpectralBound (S.complexGenerator hS) < (r : EReal))
    (x : (S.complexGenerator hS).domain) (y : ((S.complexGenerator hS)†).domain)
    {t : ℝ} (ht : 0 < t) :
    t • ⟪(y : H), S.realOperator t (x : H)⟫_ℂ =
      bromwichHalfPlane r (fun z : ℂ ↦
        ⟪(y : H), (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2) (x : H)⟫_ℂ) t := by
  let A := S.complexGenerator hS
  let F : ℂ → ℂ := fun z ↦ ⟪(y : H), (A.resolvent z ^ 2) (x : H)⟫_ℂ
  let r₀ : ℝ := r - (1 : ℝ)
  have hmid : complexPseudoSpectralBound A < (r : EReal) := hr
  obtain ⟨r₁, hr₁_lt, hr₁_r⟩ : ∃ r₁ : ℝ, complexPseudoSpectralBound A < (r₁ : EReal) ∧ r₁ < r := by
    rcases eq_or_ne (complexPseudoSpectralBound A) ⊥ with hbot | hne_bot
    · exact ⟨r - 1, hbot ▸ EReal.bot_lt_coe _, sub_one_lt r⟩
    · have hne_top : complexPseudoSpectralBound A ≠ ⊤ :=
        (hr.trans (EReal.coe_lt_top r)).ne
      let c := (complexPseudoSpectralBound A).toReal
      have hc : (c : EReal) = complexPseudoSpectralBound A := EReal.coe_toReal hne_top hne_bot
      have hcr : c < r := EReal.coe_lt_coe_iff.mp (hc.symm ▸ hr)
      refine ⟨(c + r) / 2, ?_, by linarith⟩
      rw [← hc, EReal.coe_lt_coe_iff]
      linarith
  have hF_decay : HasHalfPlaneDecay r₁ 0 F :=
    hasHalfPlaneDecay_inner_resolvent_sq S hS hr₁_lt x y
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  let s₀ : ℝ := max (max r₁ ω₁) 0 + 1
  have hs₀_r₁ : r₁ < s₀ := by dsimp [s₀]; linarith [le_max_left r₁ ω₁, le_max_left (max r₁ ω₁) 0]
  have hs₀_ω₁ : ω₁ < s₀ := by dsimp [s₀]; linarith [le_max_right r₁ ω₁, le_max_left (max r₁ ω₁) 0]
  have hs₀_gt_r : r₁ < r := hr₁_r
  let f : ℝ → ℂ := fun u ↦ u • ⟪(y : H), S.realOperator u (x : H)⟫_ℂ
  let g : ℝ → ℂ := bromwichHalfPlane r F
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
    refine Continuous.continuousOn ?_
    exact continuous_id.smul ((continuous_const.inner (S.continuous_realOperator_apply (x : H))))
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) :=
    (continuous_bromwichHalfPlane hF_decay hr₁_r).continuousOn
  have hf_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₀ * u)) • f u) (Set.Ioi (0 : ℝ)) := by
    have hM_pos : 0 < M₁ := zero_lt_one.trans_le hb₁.one_le
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-(s₀ * u)) • f u)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).aestronglyMeasurable).smul
        (hf_cont.aestronglyMeasurable measurableSet_Ioi)
    have hdom : IntegrableOn (fun u : ℝ ↦
        (M₁ * ‖(x : H)‖ * ‖(y : H)‖) * (u ^ 1 * Real.exp (-((s₀ - ω₁) * u))))
        (Set.Ioi (0 : ℝ)) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (sub_pos.mpr hs₀_ω₁)).const_mul _
    refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    have hinner : ‖f u‖ ≤ u * (M₁ * Real.exp (ω₁ * u) * ‖(x : H)‖ * ‖(y : H)‖) := by
      dsimp only [f]
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      calc ‖⟪(y : H), S.realOperator u (x : H)⟫_ℂ‖
          ≤ ‖(y : H)‖ * ‖S.realOperator u (x : H)‖ := norm_inner_le_norm _ _
        _ ≤ ‖(y : H)‖ * (M₁ * Real.exp (ω₁ * u) * ‖(x : H)‖) := by
            gcongr
            exact ((S.realOperator u).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hb₁.bound u hu0.le) (norm_nonneg _))
        _ = M₁ * Real.exp (ω₁ * u) * ‖(x : H)‖ * ‖(y : H)‖ := by ring
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(s₀ * u)) * ‖f u‖
        ≤ Real.exp (-(s₀ * u)) * (u * (M₁ * Real.exp (ω₁ * u) * ‖(x : H)‖ * ‖(y : H)‖)) :=
          mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = (M₁ * ‖(x : H)‖ * ‖(y : H)‖) *
            (u ^ 1 * (Real.exp (-(s₀ * u)) * Real.exp (ω₁ * u))) := by ring
      _ = (M₁ * ‖(x : H)‖ * ‖(y : H)‖) * (u ^ 1 * Real.exp (-((s₀ - ω₁) * u))) := by
          rw [← Real.exp_add]
          congr 3
          ring
  have hg_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₀ * u)) • g u) (Set.Ioi (0 : ℝ)) := by
    have hce := (integrableOn_cexp_neg_mul_bromwichHalfPlane hF_decay hr₁_r (z := (s₀ : ℂ))
      (by simpa using hs₀_r₁)).mono_set Ioi_subset_Ici_self
    refine hce.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    change Complex.exp (-(s₀ : ℂ) * (u : ℂ)) * g u = Real.exp (-(s₀ * u)) • g u
    rw [show -(s₀ : ℂ) * (u : ℂ) = ((-(s₀ * u) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.real_smul]
  have hlap_eq : ∀ s : ℝ, s₀ ≤ s →
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • f u) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • g u := by
    intro s hs
    have hs_ω₁ : ω₁ < s := hs₀_ω₁.trans_le hs
    have hs_r₁ : r₁ < s := hs₀_r₁.trans_le hs
    have hLHS := integral_Ioi_exp_neg_mul_cexp_inner_eq S hS hb₁ hs_ω₁ (x : H) (y : H)
    have hRHS_0 := integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF_decay hr₁_r (z := (s : ℂ))
      (by simpa using hs_r₁)
    have hRHS_eq : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • g u) =
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (u : ℂ)) * g u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show -(s : ℂ) * (u : ℂ) = ((-(s * u) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.real_smul]
    rw [hRHS_eq, hRHS_0]
    exact hLHS
  have hf_re_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * (f u).re) (Set.Ioi (0 : ℝ)) := by
    have h := Complex.reCLM.integrableOn_comp hf_int
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]
  have hg_re_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * (g u).re) (Set.Ioi (0 : ℝ)) := by
    have h := Complex.reCLM.integrableOn_comp hg_int
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]
  have hf_im_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * (f u).im) (Set.Ioi (0 : ℝ)) := by
    have h := Complex.imCLM.integrableOn_comp hf_int
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul]
  have hg_im_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(s₀ * u)) * (g u).im) (Set.Ioi (0 : ℝ)) := by
    have h := Complex.imCLM.integrableOn_comp hg_int
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul]
  have hf_int_of : ∀ s : ℝ, s₀ ≤ s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • f u) (Set.Ioi (0 : ℝ)) := fun s hs ↦ by
    have hre_s := integrableOn_exp_neg_mul_of_le hf_re_int hs
    have him_s := integrableOn_exp_neg_mul_of_le hf_im_int hs
    refine (((Complex.ofRealCLM).integrableOn_comp hre_s).add
      (((Complex.I • Complex.ofRealCLM)).integrableOn_comp him_s)).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Pi.add_apply, Complex.ofRealCLM_apply,
      smul_apply, Complex.real_smul]
    apply Complex.ext <;> simp <;> ring
  have hg_int_of : ∀ s : ℝ, s₀ ≤ s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) • g u) (Set.Ioi (0 : ℝ)) := fun s hs ↦ by
    have hce := (integrableOn_cexp_neg_mul_bromwichHalfPlane hF_decay hr₁_r (z := (s : ℂ))
      (by simpa using (hs₀_r₁.trans_le hs))).mono_set Ioi_subset_Ici_self
    refine hce.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    change Complex.exp (-(s : ℂ) * (u : ℂ)) * g u = Real.exp (-(s * u)) • g u
    rw [show -(s : ℂ) * (u : ℂ) = ((-(s * u) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.real_smul]
  have hre := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_re.comp_continuousOn hf_cont)
    (Complex.continuous_re.comp_continuousOn hg_cont)
    hf_re_int hg_re_int
    (fun s hs ↦ by
      have hc1 := hf_int_of s hs
      have hc2 := hg_int_of s hs
      have hcomm1 := Complex.reCLM.integral_comp_comm hc1.integrable
      have hcomm2 := Complex.reCLM.integral_comp_comm hc2.integrable
      have hres := congrArg Complex.re (hlap_eq s hs)
      change Complex.reCLM (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • f u) =
        Complex.reCLM (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • g u) at hres
      rw [← hcomm1, ← hcomm2] at hres
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans
        (hres.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_))
      · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.real_smul,
          Complex.re_ofReal_mul]
      · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.real_smul,
          Complex.re_ofReal_mul])
  have him := eq_of_laplace_eq_of_continuousOn
    (Complex.continuous_im.comp_continuousOn hf_cont)
    (Complex.continuous_im.comp_continuousOn hg_cont)
    hf_im_int hg_im_int
    (fun s hs ↦ by
      have hc1 := hf_int_of s hs
      have hc2 := hg_int_of s hs
      have hcomm1 := Complex.imCLM.integral_comp_comm hc1.integrable
      have hcomm2 := Complex.imCLM.integral_comp_comm hc2.integrable
      have hres := congrArg Complex.im (hlap_eq s hs)
      change Complex.imCLM (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • f u) =
        Complex.imCLM (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) • g u) at hres
      rw [← hcomm1, ← hcomm2] at hres
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans
        (hres.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_))
      · simp only [Function.comp_apply, Complex.imCLM_apply, Complex.real_smul,
          Complex.im_ofReal_mul]
      · simp only [Function.comp_apply, Complex.imCLM_apply, Complex.real_smul,
          Complex.im_ofReal_mul])
  exact Complex.ext (hre ht) (him ht)

private lemma complexSpectralBound_adjoint_eq
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) :
    complexSpectralBound ((S.complexGenerator hS)†) =
      complexSpectralBound (S.complexGenerator hS) := by
  let A := S.complexGenerator hS
  refine le_antisymm ?_ ?_
  · rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearPMap.mem_spectrum_iff, S.mem_resolventSet_adjoint_complexGenerator_iff hS] at hz
    have hstar_spec : star z ∈ A.spectrum := (A.mem_spectrum_iff (star z)).mpr hz
    have hre := le_complexSpectralBound_of_mem_spectrum hstar_spec
    simpa using hre
  · rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearPMap.mem_spectrum_iff] at hz
    have hstar : star z ∉ (A†).continuousResolventSet := by
      rw [S.mem_resolventSet_adjoint_complexGenerator_iff hS, star_star]
      exact hz
    have hstar_spec : star z ∈ (A†).spectrum := ((A†).mem_spectrum_iff (star z)).mpr hstar
    have hre := le_complexSpectralBound_of_mem_spectrum hstar_spec
    simpa using hre

private lemma integral_Ioi_exp_neg_mul_norm_realOperator_sq_le
    (S : StronglyContinuousSemigroup H) {ω' M' σ : ℝ}
    (hb' : S.HasGrowthBound ω' M') (hω'σ : ω' < σ) (x : H) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2 ≤
      (M' ^ 2 / (2 * (σ - ω'))) * ‖x‖ ^ 2 := by
  have hint_sq : IntegrableOn
      (fun τ : ℝ ↦ Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
    have h2 := (dampedOrbit_memLp_two_of_lt hb' hω'σ x).norm.integrable_sq
    rw [show (fun τ : ℝ ↦ ‖Set.indicator (Set.Ioi (0 : ℝ))
        (fun u ↦ Real.exp (-(σ * u)) • S.realOperator u x) τ‖ ^ 2) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun τ ↦ Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2) from by
      ext τ
      by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hτ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
          mul_pow]
        congr 1
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      · simp [Set.indicator_of_notMem hτ]] at h2
    rwa [integrable_indicator_iff measurableSet_Ioi] at h2
  have hdom : IntegrableOn
      (fun τ : ℝ ↦ Real.exp ((-2 * (σ - ω')) * τ) * (M' * ‖x‖) ^ 2)
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (a := -2 * (σ - ω')) (by linarith) 0).mul_const _
  have hle_dom : ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2 ≤
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * (σ - ω')) * τ) * (M' * ‖x‖) ^ 2 := by
    refine setIntegral_mono_on hint_sq hdom measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := (Set.mem_Ioi.mp hτ).le
    have hnorm : ‖S.realOperator τ x‖ ≤ M' * Real.exp (ω' * τ) * ‖x‖ :=
      ((S.realOperator τ).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb'.bound τ hτ0) (norm_nonneg x))
    calc Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2
        ≤ Real.exp ((-2 * σ) * τ) * (M' * Real.exp (ω' * τ) * ‖x‖) ^ 2 := by
          gcongr
      _ = (Real.exp ((-2 * σ) * τ) * (Real.exp (ω' * τ)) ^ 2) * (M' * ‖x‖) ^ 2 := by ring
      _ = Real.exp ((-2 * (σ - ω')) * τ) * (M' * ‖x‖) ^ 2 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 2
          ring
  calc ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ x‖ ^ 2
      ≤ ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * (σ - ω')) * τ) * (M' * ‖x‖) ^ 2 := hle_dom
    _ = (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * (σ - ω')) * τ)) * (M' * ‖x‖) ^ 2 :=
        integral_mul_const _ _
    _ = (-Real.exp ((-2 * (σ - ω')) * 0) / (-2 * (σ - ω'))) * (M' * ‖x‖) ^ 2 := by
        rw [integral_exp_mul_Ioi (a := -2 * (σ - ω')) (by linarith) 0]
    _ = (M' ^ 2 / (2 * (σ - ω'))) * ‖x‖ ^ 2 := by
        rw [mul_zero, Real.exp_zero]
        have hpos : σ - ω' ≠ 0 := (sub_pos.mpr hω'σ).ne'
        field_simp [hpos]

private lemma norm_bromwich_inner_resolvent_sq_le
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {r₀ r₁ C σ ω' M' : ℝ}
    (hr₁_lt : complexPseudoSpectralBound (S.complexGenerator hS) < (r₁ : EReal))
    (hr₁_r₀ : r₁ < r₀)
    (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, r₁ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ C)
    (hb' : S.HasGrowthBound ω' M')
    (hω'σ : ω' < σ)
    (hr₀_lt_σ : r₀ < σ)
    (x y : H) (t : ℝ) :
    ‖bromwichHalfPlane r₀ (fun z : ℂ ↦
        ⟪y, (LinearPMap.resolvent (S.complexGenerator hS) z ^ 2) x⟫_ℂ) t‖ ≤
      (1 + |σ - r₀| * C) ^ 2 * (M' ^ 2 / (2 * (σ - ω'))) *
        Real.exp (r₀ * t) * ‖x‖ * ‖y‖ := by
  let A := S.complexGenerator hS
  let Sadj := S.complexHilbertAdjoint hS
  let hSadj := S.isComplexLinear_complexHilbertAdjoint hS
  let Aadj := Sadj.complexGenerator hSadj
  let B : ℝ := M' ^ 2 / (2 * (σ - ω'))
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hb'.one_le
  have hσω_pos : 0 < σ - ω' := sub_pos.mpr hω'σ
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hAadj_eq : Aadj = (A†) := S.complexGenerator_complexHilbertAdjoint hS
  have hb'_adj : Sadj.HasGrowthBound ω' M' := hb'.complexHilbertAdjoint (hS := hS)
  have hσ : S.growthBound < (σ : EReal) :=
    (S.growthBound_le_of_hasGrowthBound hb').trans_lt (EReal.coe_lt_coe_iff.mpr hω'σ)
  have hSadj_gb : Sadj.growthBound < (σ : EReal) := by
    rwa [growthBound_complexHilbertAdjoint]
  have hr₀_spec : complexSpectralBound A < (r₀ : EReal) :=
    (complexSpectralBound_le_complexPseudoSpectralBound A).trans_lt
      (hr₁_lt.trans (EReal.coe_lt_coe_iff.mpr hr₁_r₀))
  have hσ_spec : complexSpectralBound A < (σ : EReal) :=
    hr₀_spec.trans (EReal.coe_lt_coe_iff.mpr hr₀_lt_σ)
  have hr₀_spec_adj : complexSpectralBound Aadj < (r₀ : EReal) := by
    rwa [hAadj_eq, complexSpectralBound_adjoint_eq S hS]
  have hσ_spec_adj : complexSpectralBound Aadj < (σ : EReal) := by
    rwa [hAadj_eq, complexSpectralBound_adjoint_eq S hS]
  have hbound_S : ∀ s : ℝ, ‖A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C := fun s ↦
    hbound _ (by simpa using hr₁_r₀)
  have hbound_Sadj : ∀ s : ℝ, ‖Aadj.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C := fun s ↦ by
    have hmem : star ((r₀ : ℂ) + (s : ℂ) * Complex.I) ∈ A.continuousResolventSet :=
      mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa using hr₀_spec)
    rw [hAadj_eq, S.norm_resolvent_adjoint_complexGenerator hS hmem]
    exact hbound _ (by simpa using hr₁_r₀)
  obtain ⟨hf_int, hf_L2⟩ := S.norm_sq_resolvent_complexGenerator_vertical_le hS
    hr₀_spec hσ hσ_spec hC hbound_S x
  obtain ⟨hg₀_int, hg₀_L2⟩ := Sadj.norm_sq_resolvent_complexGenerator_vertical_le hSadj
    hr₀_spec_adj hSadj_gb hσ_spec_adj hC hbound_Sadj y
  let f : ℝ → ℝ := fun s ↦ ‖A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) x‖
  let g₀ : ℝ → ℝ := fun s ↦ ‖Aadj.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) y‖
  let g : ℝ → ℝ := fun s ↦ g₀ (-s)
  have hf_nn : 0 ≤ᵐ[volume] f := .of_forall fun _ ↦ norm_nonneg _
  have hg_nn : 0 ≤ᵐ[volume] g := .of_forall fun _ ↦ norm_nonneg _
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcontOn : ContinuousOn A.resolvent A.continuousResolventSet :=
      (LinearPMap.analyticOnNhd_resolvent A).continuousOn
    have hcont : Continuous fun s : ℝ ↦ A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) :=
      hcontOn.comp_continuous (by fun_prop) fun s ↦
        mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa using hr₀_spec)
    exact (hcont.clm_apply continuous_const).norm.aestronglyMeasurable
  have hg₀_meas : AEStronglyMeasurable g₀ volume := by
    have hcontOn : ContinuousOn Aadj.resolvent Aadj.continuousResolventSet :=
      (LinearPMap.analyticOnNhd_resolvent Aadj).continuousOn
    have hcont : Continuous fun s : ℝ ↦ Aadj.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) :=
      hcontOn.comp_continuous (by fun_prop) fun s ↦
        mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa using hr₀_spec_adj)
    exact (hcont.clm_apply continuous_const).norm.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    hg₀_meas.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hf_memLp : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas]
    refine hf_int.congr (.of_forall fun s ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hg₀_memLp : MemLp g₀ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg₀_meas]
    refine hg₀_int.congr (.of_forall fun s ↦ ?_)
    dsimp only [g₀]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hg_memLp : MemLp g 2 volume :=
    hg₀_memLp.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hprod_int : Integrable (fun s : ℝ ↦ f s * g s) volume := by
    have _ : ENNReal.HolderConjugate 2 2 :=
      ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
    exact hf_memLp.integrable_mul hg_memLp
  have hcs : ∫ s : ℝ, f s * g s ≤
      (∫ s : ℝ, f s ^ 2) ^ (1 / 2 : ℝ) * (∫ s : ℝ, g s ^ 2) ^ (1 / 2 : ℝ) := by
    have hpq : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    simpa only [Real.rpow_two] using
      MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn
        (h2 ▸ hf_memLp) (h2 ▸ hg_memLp)
  have hf_pl := S.integral_norm_sq_resolvent_complexGenerator_eq hS hσ x
  have hg_pl := Sadj.integral_norm_sq_resolvent_complexGenerator_eq hSadj hSadj_gb y
  have hS_sq_bound :
      (∫ s : ℝ, ‖A.resolvent ((σ : ℂ) + (s : ℂ) * Complex.I) x‖ ^ 2) ≤
        (2 * Real.pi) * (B * ‖x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (integral_Ioi_exp_neg_mul_norm_realOperator_sq_le S hb' hω'σ x)
      (by positivity : 0 ≤ 2 * Real.pi)
    rw [hf_pl.2.2, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
    exact hmul
  have hSadj_sq_bound :
      (∫ s : ℝ, ‖Aadj.resolvent ((σ : ℂ) + (s : ℂ) * Complex.I) y‖ ^ 2) ≤
        (2 * Real.pi) * (B * ‖y‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (integral_Ioi_exp_neg_mul_norm_realOperator_sq_le Sadj hb'_adj hω'σ y)
      (by positivity : 0 ≤ 2 * Real.pi)
    rw [hg_pl.2.2, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
    exact hmul
  let K₁ : ℝ := 1 + |σ - r₀| * C
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hf_sq_le : ∫ s : ℝ, f s ^ 2 ≤ K₁ ^ 2 * ((2 * Real.pi) * (B * ‖x‖ ^ 2)) :=
    hf_L2.trans (mul_le_mul_of_nonneg_left hS_sq_bound (sq_nonneg _))
  have hg_sq_le : ∫ s : ℝ, g s ^ 2 ≤ K₁ ^ 2 * ((2 * Real.pi) * (B * ‖y‖ ^ 2)) := by
    have hneg : (∫ s : ℝ, g s ^ 2) = ∫ s : ℝ, g₀ s ^ 2 :=
      integral_neg_eq_self (fun s ↦ g₀ s ^ 2) volume
    rw [hneg]
    exact hg₀_L2.trans (mul_le_mul_of_nonneg_left hSadj_sq_bound (sq_nonneg _))
  have hsq_half : ((2 * Real.pi * B) ^ (1 / 2 : ℝ)) ^ 2 = 2 * Real.pi * B := by
    rw [← Real.rpow_natCast _ 2]
    simp only [Nat.cast_ofNat]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi * B),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  have hf_sqrt : (∫ s : ℝ, f s ^ 2) ^ (1 / 2 : ℝ) ≤
      (K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖ := by
    have hrew : K₁ ^ 2 * ((2 * Real.pi) * (B * ‖x‖ ^ 2)) =
        ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_pow, hsq_half]
      ring
    rw [hrew] at hf_sq_le
    calc (∫ s : ℝ, f s ^ 2) ^ (1 / 2 : ℝ)
        ≤ (((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hf_sq_le (by norm_num)
      _ = (K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖ := by
          rw [← Real.rpow_natCast _ 2]
          simp only [Nat.cast_ofNat]
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one]
  have hg_sqrt : (∫ s : ℝ, g s ^ 2) ^ (1 / 2 : ℝ) ≤
      (K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖ := by
    have hrew : K₁ ^ 2 * ((2 * Real.pi) * (B * ‖y‖ ^ 2)) =
        ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖) ^ 2 := by
      rw [mul_pow, mul_pow, hsq_half]
      ring
    rw [hrew] at hg_sq_le
    calc (∫ s : ℝ, g s ^ 2) ^ (1 / 2 : ℝ)
        ≤ (((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hg_sq_le (by norm_num)
      _ = (K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖ := by
          rw [← Real.rpow_natCast _ 2]
          simp only [Nat.cast_ofNat]
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one]
  have hfg_le : ∫ s : ℝ, f s * g s ≤ (K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖ := by
    have hrhs : ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖) *
          ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖) =
        (K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖ := by
      calc ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖) *
            ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖)
          = K₁ ^ 2 * ((2 * Real.pi * B) ^ (1 / 2 : ℝ)) ^ 2 * ‖x‖ * ‖y‖ := by ring
        _ = (K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖ := by rw [hsq_half]
    calc ∫ s : ℝ, f s * g s
        ≤ (∫ s : ℝ, f s ^ 2) ^ (1 / 2 : ℝ) * (∫ s : ℝ, g s ^ 2) ^ (1 / 2 : ℝ) := hcs
      _ ≤ ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖x‖) *
            ((K₁ * (2 * Real.pi * B) ^ (1 / 2 : ℝ)) * ‖y‖) :=
          mul_le_mul hf_sqrt hg_sqrt
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) (by positivity)
      _ = (K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖ := hrhs
  have hpoint : ∀ s : ℝ,
      ‖Complex.exp (((r₀ : ℂ) + (s : ℂ) * Complex.I) * t) *
          ⟪y, (A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ ≤
        Real.exp (r₀ * t) * (f s * g s) := by
    intro s
    set z : ℂ := (r₀ : ℂ) + (s : ℂ) * Complex.I
    have hmem : star z ∈ A.continuousResolventSet :=
      mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa [z] using hr₀_spec)
    have hmem' : star (star z) ∈ A.continuousResolventSet := by
      rw [star_star]
      exact mem_continuousResolventSet_of_complexSpectralBound_lt (by simpa [z] using hr₀_spec)
    have hstar : star z = (r₀ : ℂ) + (-s : ℂ) * Complex.I := by
      dsimp only [z]
      apply Complex.ext <;> simp
    have hinner : ⟪y, (A.resolvent z ^ 2) x⟫_ℂ =
        ⟪Aadj.resolvent (star z) y, A.resolvent z x⟫_ℂ := by
      rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hAadj_eq, S.resolvent_adjoint_complexGenerator hS hmem', star_star,
        ContinuousLinearMap.adjoint_inner_left]
    have hexp_norm : ‖Complex.exp (z * t)‖ = Real.exp (r₀ * t) := by
      rw [Complex.norm_exp]
      simp [z]
    rw [norm_mul, hexp_norm, hinner]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ‖⟪Aadj.resolvent (star z) y, A.resolvent z x⟫_ℂ‖
        ≤ ‖Aadj.resolvent (star z) y‖ * ‖A.resolvent z x‖ := norm_inner_le_norm _ _
      _ = f s * g s := by
          dsimp only [f, g, g₀]
          rw [hstar, mul_comm]
          simp [z]
  have hint_norm : ‖∫ s : ℝ, Complex.exp (((r₀ : ℂ) + (s : ℂ) * Complex.I) * t) *
        ⟪y, (A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖ ≤
      Real.exp (r₀ * t) * ((K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖) := by
    calc ‖∫ s : ℝ, Complex.exp (((r₀ : ℂ) + (s : ℂ) * Complex.I) * t) *
            ⟪y, (A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖
        ≤ ∫ s : ℝ, Real.exp (r₀ * t) * (f s * g s) :=
          norm_integral_le_of_norm_le (hprod_int.const_mul _) (.of_forall hpoint)
      _ = Real.exp (r₀ * t) * ∫ s : ℝ, f s * g s := integral_const_mul _ _
      _ ≤ Real.exp (r₀ * t) * ((K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hfg_le (Real.exp_pos _).le
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  calc (2 * Real.pi)⁻¹ * ‖∫ s : ℝ, Complex.exp (((r₀ : ℂ) + (s : ℂ) * Complex.I) * t) *
          ⟪y, (A.resolvent ((r₀ : ℂ) + (s : ℂ) * Complex.I) ^ 2) x⟫_ℂ‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (r₀ * t) * ((K₁ ^ 2 * (2 * Real.pi * B)) * ‖x‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = K₁ ^ 2 * B * Real.exp (r₀ * t) * ‖x‖ * ‖y‖ := by
        field_simp [Real.pi_ne_zero]

private lemma growthBound_le_of_complexPseudoSpectralBound_lt_zero
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (hs₀ : complexPseudoSpectralBound (S.complexGenerator hS) < 0) :
    S.growthBound ≤ 0 := by
  let A := S.complexGenerator hS
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  have hr_pos : 0 < r := EReal.coe_pos.mp hr
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hr₁_lt : complexPseudoSpectralBound A < ((0 : ℝ) : EReal) := by
    simpa only [EReal.coe_zero] using hs₀
  have hr₀_lt : complexPseudoSpectralBound A < (r₀ : EReal) :=
    hr₁_lt.trans (EReal.coe_lt_coe_iff.mpr hr₀_pos)
  obtain ⟨_, C, hC, hbound⟩ := exists_resolvent_bound_of_complexPseudoSpectralBound_lt hr₁_lt
  obtain ⟨ω', M', hb'⟩ := S.existsGrowthBound
  let σ : ℝ := max ω' r₀ + 1
  have hω'σ : ω' < σ := by dsimp [σ]; linarith [le_max_left ω' r₀]
  have hr₀σ : r₀ < σ := by dsimp [σ]; linarith [le_max_right ω' r₀]
  let K₀ : ℝ := (1 + |σ - r₀| * C) ^ 2 * (M' ^ 2 / (2 * (σ - ω')))
  have hM'_pos : 0 < M' := zero_lt_one.trans_le hb'.one_le
  have hσω_pos : 0 < σ - ω' := sub_pos.mpr hω'σ
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hdom_bound : ∀ (t : ℝ), 1 ≤ t → ∀ (x : A.domain) (y : (A†).domain),
      ‖⟪(y : H), S.realOperator t (x : H)⟫_ℂ‖ ≤
        K₀ * Real.exp (r₀ * t) * ‖(x : H)‖ * ‖(y : H)‖ := by
    intro t ht x y
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have heq := inner_realOperator_eq_bromwich_on_domains S hS hr₀_lt x y ht_pos
    have hbr := norm_bromwich_inner_resolvent_sq_le S hS hr₁_lt hr₀_pos hC.le hbound hb'
      hω'σ hr₀σ (x : H) (y : H) t
    rw [← heq, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hbr
    have h1 : 1 * ‖⟪(y : H), S.realOperator t (x : H)⟫_ℂ‖ ≤
        t * ‖⟪(y : H), S.realOperator t (x : H)⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    linarith
  have hy_ext : ∀ (t : ℝ), 1 ≤ t → ∀ (x : A.domain) (y : H),
      ‖⟪y, S.realOperator t (x : H)⟫_ℂ‖ ≤ K₀ * Real.exp (r₀ * t) * ‖(x : H)‖ * ‖y‖ := by
    intro t ht x y
    let P : Set H := {w : H | ‖⟪w, S.realOperator t (x : H)⟫_ℂ‖ ≤
      K₀ * Real.exp (r₀ * t) * ‖(x : H)‖ * ‖w‖}
    have hP_closed : IsClosed P :=
      isClosed_le (continuous_id.inner continuous_const).norm
        (continuous_const.mul continuous_norm)
    have hsub : ((A†).domain : Set H) ⊆ P := fun w hw ↦ hdom_bound t ht x ⟨w, hw⟩
    exact hP_closed.closure_subset_iff.mpr hsub
      ((S.dense_adjoint_complexGenerator_domain hS).closure_eq ▸ Set.mem_univ y)
  have hxy_ext : ∀ (t : ℝ), 1 ≤ t → ∀ (x y : H),
      ‖⟪y, S.realOperator t x⟫_ℂ‖ ≤ K₀ * Real.exp (r₀ * t) * ‖x‖ * ‖y‖ := by
    intro t ht x y
    let Q : Set H := {u : H | ‖⟪y, S.realOperator t u⟫_ℂ‖ ≤
      K₀ * Real.exp (r₀ * t) * ‖u‖ * ‖y‖}
    have hQ_closed : IsClosed Q :=
      isClosed_le (continuous_const.inner (S.realOperator t).continuous).norm
        ((continuous_const.mul continuous_norm).mul continuous_const)
    have hdense_A : Dense (A.domain : Set H) := by
      change Dense ((S.complexGenerator hS).domain : Set H)
      rw [S.complexGenerator_domain hS]
      exact S.dense_complexDomain hS
    have hsub : (A.domain : Set H) ⊆ Q := fun u hu ↦ hy_ext t ht ⟨u, hu⟩ y
    exact hQ_closed.closure_subset_iff.mpr hsub (hdense_A.closure_eq ▸ Set.mem_univ x)
  have hop_norm : ∀ (t : ℝ), 1 ≤ t → ‖S.realOperator t‖ ≤ K₀ * Real.exp (r₀ * t) := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hself := hxy_ext t ht x (S.realOperator t x)
    have hself_norm : ‖⟪S.realOperator t x, S.realOperator t x⟫_ℂ‖ =
        ‖S.realOperator t x‖ ^ 2 := by
      have him : (⟪S.realOperator t x, S.realOperator t x⟫_ℂ).im = 0 :=
        @inner_self_im ℂ H _ _ _ (S.realOperator t x)
      have hre_eq : (⟪S.realOperator t x, S.realOperator t x⟫_ℂ).re =
          ‖S.realOperator t x‖ ^ 2 := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (S.realOperator t x))
      have hc : ⟪S.realOperator t x, S.realOperator t x⟫_ℂ =
          ((‖S.realOperator t x‖ ^ 2 : ℝ) : ℂ) := Complex.ext hre_eq him
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hself_norm] at hself
    rcases eq_or_lt_of_le (norm_nonneg (S.realOperator t x)) with h0 | hpos
    · rw [← h0]
      positivity
    · have hmul : ‖S.realOperator t x‖ * ‖S.realOperator t x‖ ≤
          (K₀ * Real.exp (r₀ * t) * ‖x‖) * ‖S.realOperator t x‖ := by
        simpa [sq] using hself
      exact le_of_mul_le_mul_right hmul hpos
  let t₀ : ℝ := max 1 (Real.log (max K₀ 1) / r₀)
  have ht₀_ge : 1 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge
  have hK₀_exp : K₀ ≤ Real.exp (r₀ * t₀) := by
    have hlog : Real.log (max K₀ 1) / r₀ ≤ t₀ := le_max_right _ _
    have hmul : Real.log (max K₀ 1) ≤ r₀ * t₀ := by
      simpa only [mul_comm t₀ r₀] using (div_le_iff₀ hr₀_pos).mp hlog
    calc K₀ ≤ max K₀ 1 := le_max_left _ _
      _ = Real.exp (Real.log (max K₀ 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (r₀ * t₀) := Real.exp_le_exp.mpr hmul
  have hfinal : ‖S.realOperator t₀‖ ≤ Real.exp (r * t₀) := by
    calc ‖S.realOperator t₀‖ ≤ K₀ * Real.exp (r₀ * t₀) := hop_norm t₀ ht₀_ge
      _ ≤ Real.exp (r₀ * t₀) * Real.exp (r₀ * t₀) :=
          mul_le_mul_of_nonneg_right hK₀_exp (Real.exp_pos _).le
      _ = Real.exp (r * t₀) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [r₀]
          ring
  exact S.growthBound_le_of_norm_realOperator_le_exp ht₀_pos hfinal

/-- **Prüss–Greiner–Gearhart–Herbst Theorem** (`\cite[Theorem 5.2.1]{BATTY}`):
on any complex Hilbert space `H`, the uniform growth bound of a complex-linear $C_0$-semigroup
coincides with the pseudo-spectral bound of its complex generator:
`ω₀(S) = s₀(A)`. -/
theorem growthBound_eq_complexPseudoSpectralBound
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) :
    S.growthBound = complexPseudoSpectralBound (S.complexGenerator hS) := by
  refine le_antisymm ?_ (S.complexPseudoSpectralBound_complexGenerator_le_growthBound hS)
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  have hshift :
      complexPseudoSpectralBound ((S.expShift r).complexGenerator (hS.expShift r)) < 0 := by
    rw [complexGenerator_expShift, complexPseudoSpectralBound_subScalar]
    simpa only [Complex.ofReal_re] using
      (EReal.sub_neg (.inr (EReal.coe_ne_top r)) (.inr (EReal.coe_ne_bot r))).mpr hr
  have hgb := growthBound_le_of_complexPseudoSpectralBound_lt_zero (S.expShift r)
    (hS.expShift r) hshift
  rw [growthBound_expShift] at hgb
  exact EReal.sub_nonpos.mp hgb

end PrussGreinerGearhartHerbst

end StronglyContinuousSemigroup

/-! ### Section 5: Nontrivial witness on `ℂ` -/

section Witness

/-- On `ℂ`, the damped scalar semigroup `t ↦ exp (-t) • id` has
`complexPseudoSpectralBound = -1 = growthBound`. -/
theorem complexPseudoSpectralBound_neg_one_id :
    let B : ℂ →L[ℂ] ℂ := (-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let S : StronglyContinuousSemigroup ℂ :=
      StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
    let hS : S.IsComplexLinear :=
      StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
        (A := (B : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) (by
          rw [StronglyContinuousSemigroup.ofBounded_generator]
          exact LinearPMap.ext (by ext; simp) (fun _ _ _ ↦ by simp))
    complexPseudoSpectralBound (S.complexGenerator hS) = (-1 : EReal) := by
  intro B S hS
  rw [← StronglyContinuousSemigroup.growthBound_eq_complexPseudoSpectralBound S hS]
  have heq : S = (StronglyContinuousSemigroup.id ℂ).expShift 1 := by
    refine StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun z ↦ ?_
    rw [StronglyContinuousSemigroup.ofBounded_apply_apply,
      StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.id_apply_apply]
    have h1 : (t : ℝ) • (B.restrictScalars ℝ) =
        (-(1 * (t : ℝ))) • (1 : ℂ →L[ℝ] ℂ) := by
      ext w
      simp [B, ContinuousLinearMap.one_def, Complex.real_smul]
    rw [h1, NormedSpace.exp_real_smul_one, ContinuousLinearMap.one_def]
    rfl
  rw [heq, StronglyContinuousSemigroup.growthBound_expShift,
    StronglyContinuousSemigroup.growthBound_id]
  simp

end Witness

end TauCeti.Semigroups

end
