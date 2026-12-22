module

public import PaperLib.Analysis.InnerProductSpace.OperatorMean.VigierParallelSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# The Weighted Operator Geometric Mean on Hilbert Spaces

This module defines the Kubo–Ando weighted operator geometric mean `A ♯_t B` (`t ∈ [0, 1]`) and
the symmetric geometric mean `A ♯ B = A ♯_{1/2} B` for bounded positive operators `A, B : E →L[𝕜] E`
on a complete Hilbert space `E` over `RCLike 𝕜` (`ℝ` or `ℂ`) under standard Lean axioms, and
develops its strong-operator integral representation, basic order/endpoint properties, and
functional-calculus identities.

## Main declarations

* **Definitions and totalized guards (`ContinuousLinearMap`)**:
  `invertibleWeightedGeometricMean`, `invertibleWeightedGeometricMean_def`,
  `weightedGeometricMean`, `opGeometricMean`, `opGeometricMean_def`,
  `weightedGeometricMean_of_not_nonneg_left`, `weightedGeometricMean_of_not_nonneg_right`,
  `weightedGeometricMean_of_not_mem_Icc`, `weightedGeometricMean_nonneg`,
  `isSelfAdjoint_weightedGeometricMean`, `opGeometricMean_nonneg`,
  `isSelfAdjoint_opGeometricMean`, `tendsto_weightedGeometricMean_nhdsGT`,
  `tendsto_weightedGeometricMean_add_smul_nhdsGT`.
* **Endpoint, symmetry, monotonicity, and integral representation**:
  `weightedGeometricMean_zero_weight`, `weightedGeometricMean_one_weight`,
  `weightedGeometricMean_self`, `opGeometricMean_self`, `weightedGeometricMean_comm`,
  `opGeometricMean_comm`, `weightedGeometricMean_mono`, `opGeometricMean_mono`,
  `le_weightedGeometricMean_of_le`, `weightedGeometricMean_le_of_le`,
  `re_inner_weightedGeometricMean_eq_integral`, `weightedGeometricMean_zero_left`,
  `weightedGeometricMean_zero_right`, `isStrictlyPositive_weightedGeometricMean`.
* **Parallel-sum integrand regularity**:
  `re_inner_sotParallelSum_smul_mono`, `re_inner_sotParallelSum_smul_scale`,
  `continuousOn_re_inner_sotParallelSum_smul`, `integrableOn_rpow_mul_re_inner_sotParallelSum`.
* **Functional-calculus identities and `TauCeti.geometricMean` bridge**:
  `weightedGeometricMean_eq_of_isStrictlyPositive`, `one_weightedGeometricMean`,
  `weightedGeometricMean_one`, `weightedGeometricMean_eq_rpow_comp_rpow_of_commute`,
  `opGeometricMean_eq_geometricMean_of_isStrictlyPositive`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProduct InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### Part A: Definitions and Real-Hilbert Functional-Calculus Infrastructure -/

section RealAlgHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma realAlgebra_eq_of_tower [hAlg : Algebra ℝ (E →L[𝕜] E)]
    [hTow : IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] : realAlgebra (𝕜 := 𝕜) (E := E) = hAlg :=
  Algebra.algebra_ext (realAlgebra (𝕜 := 𝕜) (E := E)) hAlg fun r ↦ by
    have h1 : @algebraMap ℝ (E →L[𝕜] E) _ _ (realAlgebra (𝕜 := 𝕜) (E := E)) r =
        algebraMap 𝕜 (E →L[𝕜] E) (algebraMap ℝ 𝕜 r) :=
      @IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E) _ _ _ _ _
        (realAlgebra (𝕜 := 𝕜) (E := E)) realIsScalarTower r
    have h2 : @algebraMap ℝ (E →L[𝕜] E) _ _ hAlg r =
        algebraMap 𝕜 (E →L[𝕜] E) (algebraMap ℝ 𝕜 r) :=
      IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E) r
    exact h1.trans h2.symm

section LocalRealAlg

attribute [local instance] realAlgebra realIsScalarTower

private def invWeightedMeanBody (t : ℝ) (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  CFC.sqrt A ∘L ((A.invSqrt ∘L B ∘L A.invSqrt) ^ t) ∘L CFC.sqrt A

end LocalRealAlg

/-- The invertible-formula weighted operator geometric mean
`A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}` using `ContinuousLinearMap.realAlgebra`, requiring no
ambient `[Algebra ℝ (E →L[𝕜] E)]` typeclass binder. -/
def invertibleWeightedGeometricMean (t : ℝ) (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  invWeightedMeanBody t A B

/-- Definitional equation for `invertibleWeightedGeometricMean` under any compatible
`Algebra ℝ (E →L[𝕜] E)` structure. -/
theorem invertibleWeightedGeometricMean_def [hAlg : Algebra ℝ (E →L[𝕜] E)]
    [hTow : IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (t : ℝ) (A B : E →L[𝕜] E) :
    invertibleWeightedGeometricMean t A B =
      CFC.sqrt A ∘L ((A.invSqrt ∘L B ∘L A.invSqrt) ^ t) ∘L CFC.sqrt A := by
  have hAlg_eq := realAlgebra_eq_of_tower (𝕜 := 𝕜) (E := E) (hAlg := hAlg) (hTow := hTow)
  subst hAlg_eq; have hTow_eq := Subsingleton.elim realIsScalarTower hTow; subst hTow_eq; rfl

/-- **Weighted operator geometric mean** `A ♯_t B` for `0 ≤ A`, `0 ≤ B`, and `t ∈ [0, 1]`,
defined as the `𝓝[>] (0 : ℝ)` strong-operator limit of
`invertibleWeightedGeometricMean t (A + ε • 1) (B + ε • 1)` (and `0` outside the cone/range). -/
@[irreducible]
def weightedGeometricMean (t : ℝ) (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  @ite _ (0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (Classical.epsilon fun L : E →L[𝕜] E ↦ ∀ x : E, Filter.Tendsto (fun ε : ℝ ↦
      invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) 0

/-- **Symmetric operator geometric mean** `A ♯ B = A ♯_{1/2} B`. -/
def opGeometricMean (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  weightedGeometricMean (2⁻¹ : ℝ) A B

/-- Definitional expansion of `opGeometricMean`. -/
theorem opGeometricMean_def (A B : E →L[𝕜] E) :
    opGeometricMean A B = weightedGeometricMean (2⁻¹ : ℝ) A B := by
  unfold opGeometricMean; rfl

/-- Outside the left positive cone, `weightedGeometricMean` vanishes by definition. -/
theorem weightedGeometricMean_of_not_nonneg_left (t : ℝ) {A : E →L[𝕜] E} (hA : ¬ 0 ≤ A)
    (B : E →L[𝕜] E) : weightedGeometricMean t A B = 0 := by
  unfold weightedGeometricMean; split_ifs with h; exacts [(hA h.1).elim, rfl]

/-- Outside the right positive cone, `weightedGeometricMean` vanishes by definition. -/
theorem weightedGeometricMean_of_not_nonneg_right (t : ℝ) (A : E →L[𝕜] E) {B : E →L[𝕜] E}
    (hB : ¬ 0 ≤ B) : weightedGeometricMean t A B = 0 := by
  unfold weightedGeometricMean; split_ifs with h; exacts [(hB h.2.1).elim, rfl]

/-- Outside the weight interval `[0, 1]`, `weightedGeometricMean` vanishes by definition. -/
theorem weightedGeometricMean_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1)
    (A B : E →L[𝕜] E) : weightedGeometricMean t A B = 0 := by
  unfold weightedGeometricMean; split_ifs with h; exacts [(ht h.2.2).elim, rfl]

end RealAlgHelpers

section RealHilbertAux

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma integral_rpowIntegrand₀₁_one_eq_pi_div_sin {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ t u 1 = Real.pi / Real.sin (Real.pi * t) := by
  have hcongr : Set.EqOn (fun u ↦ Real.rpowIntegrand₀₁ t u 1) (fun u ↦ u ^ (t - 1) / (u + 1))
      (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only; rw [Real.rpowIntegrand₀₁_eq_pow_div ht hu.le zero_le_one, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  simpa only [Real.one_rpow, one_mul] using TauCeti.integral_rpow_div_add t 1 ht.1 ht.2 zero_lt_one

private lemma cfc_rpowIntegrand₀₁_real_eq {t u : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u)
    {Z : X →L[ℝ] X} (hZ : 0 ≤ Z) :
    cfc (Real.rpowIntegrand₀₁ t u) Z = u ^ (t - 2) •
      (u • (1 : X →L[ℝ] X) - u ^ 2 • Ring.inverse (u • (1 : X →L[ℝ] X) + Z)) := by
  have hZsa := (nonneg_iff_isPositive.mp hZ).isSelfAdjoint
  have hden : ∀ x ∈ spectrum ℝ Z, u + x ≠ 0 := fun x hx ↦ by
    linarith [spectrum_nonneg_of_nonneg hZ hx]
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ (u + x)⁻¹) (spectrum ℝ Z) :=
    (continuousOn_const.add continuousOn_id).inv₀ hden
  have hinv_eq : cfc (fun x : ℝ ↦ (u + x)⁻¹) Z = Ring.inverse (u • (1 : X →L[ℝ] X) + Z) := by
    have hsum : cfc (fun x : ℝ ↦ u + x) Z = u • (1 : X →L[ℝ] X) + Z := by
      rw [cfc_add (R := ℝ) (f := fun _ ↦ u) (g := fun x ↦ x) (a := Z)
          continuousOn_const continuousOn_id, cfc_const u Z hZsa, cfc_id' ℝ Z hZsa]; rfl
    rw [← hsum]
    exact cfc_inv (fun x : ℝ ↦ u + x) Z hden (continuousOn_const.add continuousOn_id) hZsa
  have hfun : Set.EqOn (Real.rpowIntegrand₀₁ t u)
      (fun x : ℝ ↦ u ^ (t - 2) * (u - u ^ 2 * (u + x)⁻¹)) (spectrum ℝ Z) := fun x _ ↦ by
    rw [Real.rpowIntegrand₀₁_eq_sub ht.2.ne hu]
    have h1 : u ^ (t - 2) * u = u ^ (t - 1) := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    have h2 : u ^ (t - 2) * u ^ 2 = u ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]; congr 1; push_cast; ring
    rw [← h1, ← h2]; ring
  rw [cfc_congr hfun, cfc_const_mul (u ^ (t - 2)) (fun x : ℝ ↦ u - u ^ 2 * (u + x)⁻¹) Z
      (continuousOn_const.sub (continuousOn_const.mul hcont_inv)),
    cfc_sub (fun _ : ℝ ↦ u) (fun x : ℝ ↦ u ^ 2 * (u + x)⁻¹) Z continuousOn_const
      (continuousOn_const.mul hcont_inv),
    cfc_const u Z hZsa, cfc_const_mul (u ^ 2) (fun x : ℝ ↦ (u + x)⁻¹) Z hcont_inv, hinv_eq]; rfl

private lemma cfc_rpow_eq_integral_real {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {Z : X →L[ℝ] X} (hZ : 0 ≤ Z) :
    IntegrableOn (fun u : ℝ ↦ cfc (Real.rpowIntegrand₀₁ t u) Z) (Set.Ioi 0) ∧
      Z ^ t = (Real.sin (Real.pi * t) / Real.pi) •
        ∫ u in Set.Ioi (0 : ℝ), cfc (Real.rpowIntegrand₀₁ t u) Z := by
  have hZsa := (nonneg_iff_isPositive.mp hZ).isSelfAdjoint
  have hspec : spectrum ℝ Z ⊆ Set.Ici 0 := fun x hx ↦ spectrum_nonneg_of_nonneg hZ hx
  let maxr : ℝ := sSup (spectrum ℝ Z)
  have hcomp : IsCompact (spectrum ℝ Z) := spectrum.isCompact ℝ Z
  have hmaxr0 : 0 ≤ maxr := by
    by_cases hne : (spectrum ℝ Z).Nonempty
    · obtain ⟨x, hx⟩ := hne; exact (hspec hx).trans (le_csSup hcomp.bddAbove hx)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [maxr, hne]
  let f : ℝ → ℝ → ℝ := fun u x ↦ Real.rpowIntegrand₀₁ t u x
  let bound : ℝ → ℝ := fun u ↦ ‖f u maxr‖
  have hf := Real.continuousOn_rpowIntegrand₀₁_uncurry ht (spectrum ℝ Z) hspec
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ x ∈ spectrum ℝ Z, ‖f u x‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
    simp only [bound, f, Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg ht.1 hu.le (hspec hx)),
      Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg ht.1 hu.le hmaxr0)]
    exact Real.rpowIntegrand₀₁_monotoneOn ht hu.le (hspec hx) hmaxr0 (le_csSup hcomp.bddAbove hx)
  have hbound_int : HasFiniteIntegral bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [hasFiniteIntegral_norm_iff]; exact (Real.integrableOn_rpowIntegrand₀₁_Ioi ht hmaxr0).2
  have hconst_inv : (∫ u in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ t u 1)⁻¹ =
      Real.sin (Real.pi * t) / Real.pi := by
    rw [integral_rpowIntegrand₀₁_one_eq_pi_div_sin ht, inv_div]
  refine ⟨integrableOn_cfc measurableSet_Ioi f bound Z hf hbound hbound_int hZsa, ?_⟩
  rw [CFC.rpow_eq_cfc_real hZ]
  have hsin : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hEqOn : Set.EqOn (fun x : ℝ ↦ x ^ t)
      (fun x : ℝ ↦ (Real.sin (Real.pi * t) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), f u x)
      (spectrum ℝ Z) := fun x hx ↦ by
    dsimp only [f]; rw [Real.rpow_eq_const_mul_integral ht (hspec hx), hconst_inv]
  have hcont_int : ContinuousOn (fun x : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), f u x) (spectrum ℝ Z) :=
    ((continuousOn_const (c := Real.pi / Real.sin (Real.pi * t))).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr ht.1.le)).congr fun x hx ↦ by
      have h : x ^ t = (Real.sin (Real.pi * t) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), f u x :=
        hEqOn hx
      dsimp only [Pi.mul_apply, id_eq]
      symm
      rw [h]; field_simp [Real.pi_pos.ne', hsin.ne']
  rw [cfc_congr hEqOn, cfc_const_mul (Real.sin (Real.pi * t) / Real.pi) _ Z hcont_int,
    cfc_setIntegral measurableSet_Ioi f bound Z hf hbound hbound_int hZsa]

private lemma tendsto_nnrpow_real {ι : Type*} {l : Filter ι} {Z : ι → X →L[ℝ] X}
    {Z₀ : X →L[ℝ] X} (hZ : ∀ᶠ i in l, 0 ≤ Z i) (hZ₀ : 0 ≤ Z₀)
    (hlim : Filter.Tendsto Z l (nhds Z₀)) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun i ↦ Z i ^ t) l (nhds (Z₀ ^ t)) := by
  let tnn : ℝ≥0 := ⟨t, ht.le⟩
  have htnn : (0 : ℝ≥0) < tnn := by exact_mod_cast ht
  have hpow := ((CFC.continuousOn_nnrpow (A := X →L[ℝ] X) tnn Z₀ hZ₀).tendsto).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hZ)
  rw [Function.comp_def, CFC.nnrpow_eq_rpow htnn] at hpow
  exact hpow.congr' (hZ.mono fun _ _ ↦ CFC.nnrpow_eq_rpow htnn)

private lemma rpow_mul_of_commute_real {A B : X →L[ℝ] X}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hcomm : Commute A B) (t : ℝ) :
    (A * B) ^ t = A ^ t * B ^ t := by
  have hAB : IsStrictlyPositive (A * B) := by
    have hsqrt_comm : Commute (CFC.sqrt A) B := by
      rw [CFC.sqrt_eq_cfc]; exact hcomm.cfc_nnreal _
    have heq : A * B = CFC.sqrt A ∘L B ∘L CFC.sqrt A := by
      change A * B = CFC.sqrt A * (B * CFC.sqrt A)
      rw [← hsqrt_comm.eq, ← mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    exact IsStrictlyPositive.iff_of_unital.mpr ⟨heq ▸ by
      simpa only [adjoint_cfcSqrt, comp_zero, zero_comp] using
        conj_le_conj_of_le hB.nonneg (CFC.sqrt A), hA.isUnit.mul hB.isUnit⟩
  rw [CFC.rpow_eq_exp_smul_log (A * B) t hAB, CFC.rpow_eq_exp_smul_log A t hA,
    CFC.rpow_eq_exp_smul_log B t hB, CFC.log_mul_of_commute hcomm hA hB, smul_add]
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
  exact NormedSpace.exp_add_of_commute
    ((((hcomm.cfc_real Real.log).symm.cfc_real Real.log).symm.smul_left t).smul_right t)

end RealHilbertAux

section RCLikeRealAlgBridge

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma restrictScalars_nonneg_real {T : E →L[𝕜] E} (hT : 0 ≤ T) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 E
    0 ≤ T.restrictScalars ℝ := by
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  rw [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_restrictScalars_iff]
  refine ⟨(nonneg_iff_isPositive.mp hT).isSelfAdjoint, fun v ↦ ?_⟩
  simpa only [reApplyInnerSelf_apply, RCLike.re_to_real, coe_restrictScalars',
    real_inner_eq_re_inner 𝕜] using (nonneg_iff_isPositive.mp hT).re_inner_nonneg_left v

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma tendsto_rpow_of_tendsto_nonneg_alg {ι : Type*} {l : Filter ι} {Z : ι → E →L[𝕜] E}
    {Z₀ : E →L[𝕜] E} (hZ : ∀ᶠ i in l, 0 ≤ Z i) (hZ₀ : 0 ≤ Z₀)
    (hlim : Filter.Tendsto Z l (nhds Z₀)) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun i ↦ Z i ^ t) l (nhds (Z₀ ^ t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · refine tendsto_const_nhds.congr' (hZ.mono fun i hi ↦ ?_)
    dsimp only; rw [CFC.rpow_zero (Z i) hi, CFC.rpow_zero Z₀ hZ₀]
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  have hlim_r : Filter.Tendsto (fun i ↦ (Z i).restrictScalars ℝ) l
      (nhds (Z₀.restrictScalars ℝ)) := by
    simpa only [Function.comp_def, restrictScalarsStarAlgHom_apply] using
      (isometry_restrictScalarsStarAlgHom 𝕜 E).continuous.continuousAt.tendsto.comp hlim
  have hpow_r := tendsto_nnrpow_real (X := E)
    (hZ.mono fun _ hi ↦ restrictScalars_nonneg_real hi)
    (restrictScalars_nonneg_real hZ₀) hlim_r ht0
  have hpow_r' : Filter.Tendsto (fun i ↦ restrictScalarsStarAlgHom 𝕜 E (Z i ^ t)) l
      (nhds (restrictScalarsStarAlgHom 𝕜 E (Z₀ ^ t))) := by
    rw [← restrictScalars_rpow_of_nonneg Z₀ ht] at hpow_r
    simpa only [restrictScalarsStarAlgHom_apply] using
      hpow_r.congr' (hZ.mono fun _ hi ↦ (restrictScalars_rpow_of_nonneg (Z _) ht).symm)
  exact (isClosedEmbedding_restrictScalarsStarAlgHom 𝕜 E).isInducing.tendsto_nhds_iff.mpr hpow_r'

private lemma rpow_mul_of_commute_alg {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hcomm : Commute A B) (t : ℝ) :
    (A * B) ^ t = A ^ t * B ^ t := by
  have hAB : IsStrictlyPositive (A * B) := by
    have hsqrt_comm : Commute (CFC.sqrt A) B := by
      rw [CFC.sqrt_eq_cfc]; exact hcomm.cfc_nnreal _
    have heq : A * B = CFC.sqrt A ∘L B ∘L CFC.sqrt A := by
      change A * B = CFC.sqrt A * (B * CFC.sqrt A)
      rw [← hsqrt_comm.eq, ← mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    exact IsStrictlyPositive.iff_of_unital.mpr ⟨heq ▸ by
      simpa only [adjoint_cfcSqrt, comp_zero, zero_comp] using
        conj_le_conj_of_le hB.nonneg (CFC.sqrt A), hA.isUnit.mul hB.isUnit⟩
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  have hrpow_r {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) :
      (T ^ t).restrictScalars ℝ = (T.restrictScalars ℝ) ^ t := by
    rw [CFC.rpow_eq_cfc_real hT.nonneg,
      CFC.rpow_eq_cfc_real (restrictScalars_nonneg_real hT.nonneg)]
    exact restrictScalars_cfc (fun r : ℝ ↦ r ^ t) T
  have hsp_r (T : E →L[𝕜] E) (hT : IsStrictlyPositive T) :
      IsStrictlyPositive (T.restrictScalars ℝ) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨restrictScalars_nonneg_real hT.nonneg, by
      simpa only [restrictScalarsStarAlgHom_apply] using
        hT.isUnit.map (restrictScalarsStarAlgHom 𝕜 E)⟩
  have hcomm_r : Commute (A.restrictScalars ℝ) (B.restrictScalars ℝ) := by
    rw [← restrictScalarsStarAlgHom_apply A, ← restrictScalarsStarAlgHom_apply B]
    exact hcomm.map (restrictScalarsStarAlgHom 𝕜 E)
  refine (isClosedEmbedding_restrictScalarsStarAlgHom 𝕜 E).injective ?_
  rw [restrictScalarsStarAlgHom_apply, restrictScalarsStarAlgHom_apply, hrpow_r hAB,
    show (A * B).restrictScalars ℝ = A.restrictScalars ℝ * B.restrictScalars ℝ from rfl,
    rpow_mul_of_commute_real (X := E) (hsp_r A hA) (hsp_r B hB) hcomm_r t,
    ← hrpow_r hA, ← hrpow_r hB]; rfl

private lemma re_inner_rpow_conj_eq_integral_alg {Z : E →L[𝕜] E} (hZ : 0 ≤ Z)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : E)
    (hZinv : ∀ u : ℝ, 0 < u → IsUnit ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)) :
    RCLike.re ⟪(Z ^ t) y, y⟫_𝕜 = (Real.sin (Real.pi * t) / Real.pi) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (t - 2) * RCLike.re
        ⟪((u : 𝕜) • (1 : E →L[𝕜] E) -
          ((u ^ 2 : ℝ) : 𝕜) • Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)) y, y⟫_𝕜 := by
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  let _ := InnerProductSpace.rclikeToReal 𝕜 E
  have hZr : 0 ≤ Z.restrictScalars ℝ := restrictScalars_nonneg_real hZ
  have hZrpow : (Z ^ t).restrictScalars ℝ = (Z.restrictScalars ℝ) ^ t :=
    restrictScalars_rpow_of_nonneg Z ht.1.le
  obtain ⟨hint, hrpow_int⟩ := cfc_rpow_eq_integral_real (X := E) ht hZr
  let φ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E y)
  have hφ_apply (T : E →L[ℝ] E) : φ T = ⟪T y, y⟫_ℝ := by
    simp only [φ, comp_apply, apply_apply, innerSL_apply_apply, real_inner_comm]
  have hstep : RCLike.re ⟪(Z ^ t) y, y⟫_𝕜 = (Real.sin (Real.pi * t) / Real.pi) *
      ∫ u in Set.Ioi (0 : ℝ),
        ⟪cfc (Real.rpowIntegrand₀₁ t u) (Z.restrictScalars ℝ) y, y⟫_ℝ := by
    calc RCLike.re ⟪(Z ^ t) y, y⟫_𝕜
        = φ ((Z.restrictScalars ℝ) ^ t) := by
            rw [← hZrpow, hφ_apply, real_inner_eq_re_inner 𝕜]; rfl
      _ = (Real.sin (Real.pi * t) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
            ⟪cfc (Real.rpowIntegrand₀₁ t u) (Z.restrictScalars ℝ) y, y⟫_ℝ := by
            rw [hrpow_int, map_smul, smul_eq_mul, ← φ.integral_comp_comm hint]
            congr 1; exact integral_congr_ae (.of_forall fun u ↦ hφ_apply _)
  rw [hstep]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [cfc_rpowIntegrand₀₁_real_eq ht hu hZr]
  have hsmul_r (r : ℝ) (T : E →L[𝕜] E) :
      ((r : 𝕜) • T).restrictScalars ℝ = r • T.restrictScalars ℝ := by
    ext v; exact (RCLike.real_smul_eq_coe_smul r (T v)).symm
  have hinv_r : Ring.inverse (u • (1 : E →L[ℝ] E) + Z.restrictScalars ℝ) =
      (Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)).restrictScalars ℝ := by
    have huZ_r : u • (1 : E →L[ℝ] E) + Z.restrictScalars ℝ =
        ((u : 𝕜) • (1 : E →L[𝕜] E) + Z).restrictScalars ℝ := by
      change u • (1 : E →L[𝕜] E).restrictScalars ℝ + Z.restrictScalars ℝ = _
      rw [← hsmul_r]; rfl
    rw [huZ_r]
    have hmul := congrArg (restrictScalarsStarAlgHom 𝕜 E) (Ring.mul_inverse_cancel _ (hZinv u hu))
    rw [map_mul, map_one, restrictScalarsStarAlgHom_apply, restrictScalarsStarAlgHom_apply] at hmul
    have hunit : IsUnit (((u : 𝕜) • (1 : E →L[𝕜] E) + Z).restrictScalars ℝ) := by
      simpa only [restrictScalarsStarAlgHom_apply] using
        (hZinv u hu).map (restrictScalarsStarAlgHom 𝕜 E)
    calc Ring.inverse (((u : 𝕜) • (1 : E →L[𝕜] E) + Z).restrictScalars ℝ)
        = (Ring.inverse (((u : 𝕜) • (1 : E →L[𝕜] E) + Z).restrictScalars ℝ) *
            (((u : 𝕜) • (1 : E →L[𝕜] E) + Z).restrictScalars ℝ)) *
            ((Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)).restrictScalars ℝ) := by
            rw [mul_assoc, hmul, mul_one]
      _ = _ := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
  have hsub_r : u • (1 : E →L[ℝ] E) -
        u ^ 2 • Ring.inverse (u • (1 : E →L[ℝ] E) + Z.restrictScalars ℝ) =
      ((u : 𝕜) • (1 : E →L[𝕜] E) -
        ((u ^ 2 : ℝ) : 𝕜) • Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)).restrictScalars ℝ := by
    rw [hinv_r, ← hsmul_r]; change u • (1 : E →L[𝕜] E).restrictScalars ℝ - _ = _
    rw [← hsmul_r]; rfl
  rw [smul_apply, real_inner_smul_left, hsub_r, real_inner_eq_re_inner 𝕜]; rfl

end RCLikeRealAlgBridge

section SimpleHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma ofReal_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    0 ≤ (c : 𝕜) • A :=
  nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))

private lemma add_ofReal_smul_one_le {A : E →L[𝕜] E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    A + (ε₁ : 𝕜) • (1 : E →L[𝕜] E) ≤ A + (ε₂ : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [le_def, show (A + (ε₂ : 𝕜) • 1) - (A + (ε₁ : 𝕜) • 1) =
      ((ε₂ - ε₁ : ℝ) : 𝕜) • (1 : E →L[𝕜] E) by rw [RCLike.ofReal_sub, sub_smul]; abel]
  exact isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hε))

private lemma ofReal_smul_le_ofReal_smul {a b : ℝ} (hab : a ≤ b) {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    (a : 𝕜) • A ≤ (b : 𝕜) • A := by
  rw [le_def, show (b : 𝕜) • A - (a : 𝕜) • A = ((b - a : ℝ) : 𝕜) • A by
    rw [RCLike.ofReal_sub, sub_smul]]
  exact nonneg_iff_isPositive.mp (ofReal_smul_nonneg (sub_nonneg.mpr hab) hA)

private lemma ofReal_smul_le_of_le {c : ℝ} (hc : 0 ≤ c) {A B : E →L[𝕜] E} (hAB : A ≤ B) :
    (c : 𝕜) • A ≤ (c : 𝕜) • B := by
  rw [le_def, ← smul_sub]
  exact nonneg_iff_isPositive.mp (ofReal_smul_nonneg hc (nonneg_iff_isPositive.mpr (le_def.mp hAB)))

private lemma re_inner_ofReal_smul_aux (c : ℝ) (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪((c : 𝕜) • T) x, x⟫_𝕜 = c * RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]

private lemma tendsto_add_ofReal_smul_one_nhdsGT (A : E →L[𝕜] E) :
    Filter.Tendsto (fun ε : ℝ ↦ A + (ε : 𝕜) • (1 : E →L[𝕜] E))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
  have hcont : Continuous (fun ε : ℝ ↦ A + (ε : 𝕜) • (1 : E →L[𝕜] E)) := by fun_prop
  simpa only [ContinuousAt, RCLike.ofReal_zero, zero_smul, add_zero] using
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_apply_add_ofReal_smul_one_nhdsGT (A : E →L[𝕜] E) (x : E) :
    Filter.Tendsto (fun ε : ℝ ↦ (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x)) :=
  ((ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto).comp
    (tendsto_add_ofReal_smul_one_nhdsGT A)

end SimpleHelpers

section InternalCore

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

attribute [local instance] realAlgebra realIsScalarTower

private lemma isStrictlyPositive_ofReal_smul_one_aux {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive ((ε : 𝕜) • (1 : E →L[𝕜] E)) := by
  have hpos := (isPositive_one (𝕜 := 𝕜) (E := E)).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.le)
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hpos.isSelfAdjoint, ε, hε, fun x ↦ ?_⟩
  rw [smul_apply, one_apply_eq_self, inner_smul_right, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma isStrictlyPositive_add_ofReal_smul_one_aux {A : E →L[𝕜] E} (hA : 0 ≤ A) {ε : ℝ}
    (hε : 0 < ε) : IsStrictlyPositive (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) :=
  isStrictlyPositive_nonneg_add hA (isStrictlyPositive_ofReal_smul_one_aux hε)

private lemma isStrictlyPositive_ofReal_smul {c : ℝ} (hc : 0 < c) {A : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) : IsStrictlyPositive ((c : 𝕜) • A) := by
  obtain ⟨_, a, ha, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  refine isStrictlyPositive_iff_exists_coercive.mpr
    ⟨(nonneg_iff_isPositive.mp (ofReal_smul_nonneg hc.le hA.nonneg)).isSelfAdjoint,
      c * a, mul_pos hc ha, fun x ↦ ?_⟩
  rw [smul_apply, inner_smul_right, RCLike.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcoer x) hc.le

private abbrev PosEps := OrderDual {ε : ℝ // 0 < ε}

private instance instNonemptyPosEps : Nonempty PosEps := ⟨OrderDual.toDual ⟨1, one_pos⟩⟩

private instance instIsDirectedPosEps : IsDirected PosEps (· ≤ ·) := ⟨fun a b ↦
  ⟨OrderDual.toDual ⟨min (OrderDual.ofDual a).val (OrderDual.ofDual b).val,
    lt_min (OrderDual.ofDual a).property (OrderDual.ofDual b).property⟩,
    show min (OrderDual.ofDual a).val (OrderDual.ofDual b).val ≤ (OrderDual.ofDual a).val from
      min_le_left _ _,
    show min (OrderDual.ofDual a).val (OrderDual.ofDual b).val ≤ (OrderDual.ofDual b).val from
      min_le_right _ _⟩⟩

private lemma tendsto_posEps_of_nhdsGT {α : Type*} {f : ℝ → α} {l : Filter α}
    (hf : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) l) :
    Filter.Tendsto (fun i : PosEps ↦ f (OrderDual.ofDual i).val) Filter.atTop l := by
  rw [Filter.tendsto_def]; intro s hs
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hf hs)
  exact Filter.eventually_atTop.mpr ⟨OrderDual.toDual ⟨δ, hδ⟩,
    fun i hi ↦ hsub ⟨(OrderDual.ofDual i).property, hi⟩⟩

private lemma tendsto_sotParallelSum_nhdsGT_of_antitone_param {A B : ℝ → E →L[𝕜] E}
    {A₀ B₀ : E →L[𝕜] E} (hA : MonotoneOn A (Set.Ioi 0)) (hB : MonotoneOn B (Set.Ioi 0))
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hAA₀ : ∀ ε > 0, A₀ ≤ A ε) (hBB₀ : ∀ ε > 0, B₀ ≤ B ε)
    (hAlim : ∀ x : E, Filter.Tendsto (fun ε ↦ A ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A₀ x)))
    (hBlim : ∀ x : E, Filter.Tendsto (fun ε ↦ B ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (B₀ x)))
    (x : E) :
    Filter.Tendsto (fun ε : ℝ ↦ sotParallelSum (A ε) (B ε) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sotParallelSum A₀ B₀ x)) := by
  have hlim := sotParallelSum_tendsto_pointwise_of_antitone (ι := PosEps)
    (A := fun i ↦ A (OrderDual.ofDual i).val) (B := fun i ↦ B (OrderDual.ofDual i).val)
    (A₀ := A₀) (B₀ := B₀)
    (fun i j hij ↦ hA (OrderDual.ofDual j).property (OrderDual.ofDual i).property hij)
    (fun i j hij ↦ hB (OrderDual.ofDual j).property (OrderDual.ofDual i).property hij)
    hA₀ hB₀ (fun i ↦ hAA₀ _ (OrderDual.ofDual i).property)
    (fun i ↦ hBB₀ _ (OrderDual.ofDual i).property)
    (fun y ↦ tendsto_posEps_of_nhdsGT (hAlim y))
    (fun y ↦ tendsto_posEps_of_nhdsGT (hBlim y)) x
  rw [Filter.tendsto_def]; intro s hs
  obtain ⟨ε₀, hε₀⟩ := Filter.eventually_atTop.mp (hlim hs)
  exact Filter.mem_of_superset (Ioc_mem_nhdsGT (OrderDual.ofDual ε₀).property) fun ε hε ↦
    hε₀ (OrderDual.toDual ⟨ε, hε.1⟩) hε.2

private lemma tendsto_sotParallelSum_eps_smul_nhdsGT {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ sotParallelSum ((a : 𝕜) • (A + (ε : 𝕜) • 1)) ((b : 𝕜) • (B + (ε : 𝕜) • 1)) x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sotParallelSum ((a : 𝕜) • A) ((b : 𝕜) • B) x)) :=
  tendsto_sotParallelSum_nhdsGT_of_antitone_param
    (fun _ _ _ _ hle ↦ ofReal_smul_le_of_le ha (add_ofReal_smul_one_le hle))
    (fun _ _ _ _ hle ↦ ofReal_smul_le_of_le hb (add_ofReal_smul_one_le hle))
    (ofReal_smul_nonneg ha hA) (ofReal_smul_nonneg hb hB)
    (fun _ hε ↦ ofReal_smul_le_of_le ha
      (le_add_of_nonneg_right (isStrictlyPositive_ofReal_smul_one_aux hε).nonneg))
    (fun _ hε ↦ ofReal_smul_le_of_le hb
      (le_add_of_nonneg_right (isStrictlyPositive_ofReal_smul_one_aux hε).nonneg))
    (fun y ↦ by simpa only [smul_apply] using
      (tendsto_apply_add_ofReal_smul_one_nhdsGT A y).const_smul (a : 𝕜))
    (fun y ↦ by simpa only [smul_apply] using
      (tendsto_apply_add_ofReal_smul_one_nhdsGT B y).const_smul (b : 𝕜)) x

private lemma invSqrt_comp_nonneg_comp_invSqrt {A B : E →L[𝕜] E} (hB : 0 ≤ B) :
    0 ≤ A.invSqrt ∘L B ∘L A.invSqrt := by
  simpa only [adjoint_invSqrt, comp_zero, zero_comp] using conj_le_conj_of_le hB A.invSqrt

private lemma invertibleWeightedGeometricMean_nonneg_aux (t : ℝ) (A B : E →L[𝕜] E) :
    0 ≤ invertibleWeightedGeometricMean t A B := by
  rw [invertibleWeightedGeometricMean_def]
  simpa only [adjoint_cfcSqrt, comp_zero, zero_comp] using
    conj_le_conj_of_le (CFC.rpow_nonneg (a := A.invSqrt ∘L B ∘L A.invSqrt) (y := t)) (CFC.sqrt A)

private lemma invertibleWeightedGeometricMean_isSelfAdjoint_aux (t : ℝ) (A B : E →L[𝕜] E) :
    IsSelfAdjoint (invertibleWeightedGeometricMean t A B) :=
  (nonneg_iff_isPositive.mp (invertibleWeightedGeometricMean_nonneg_aux t A B)).isSelfAdjoint

private lemma invertibleWeightedGeometricMean_zero_aux {A B : E →L[𝕜] E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : invertibleWeightedGeometricMean 0 A B = A := by
  rw [invertibleWeightedGeometricMean_def, CFC.rpow_zero _ (invSqrt_comp_nonneg_comp_invSqrt hB),
    one_def, id_comp, cfcSqrt_comp_cfcSqrt hA]

private lemma invertibleWeightedGeometricMean_one_aux {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) : invertibleWeightedGeometricMean 1 A B = B := by
  rw [invertibleWeightedGeometricMean_def, CFC.rpow_one _ (invSqrt_comp_nonneg_comp_invSqrt hB)]
  simp only [comp_assoc, invSqrt_comp_cfcSqrt hA, one_def, comp_id]
  rw [← comp_assoc, cfcSqrt_comp_invSqrt hA, one_def, id_comp]

private lemma invertibleWeightedGeometricMean_self_aux {A : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (t : ℝ) : invertibleWeightedGeometricMean t A A = A := by
  rw [invertibleWeightedGeometricMean_def, invSqrt_comp_self_comp_invSqrt hA, CFC.one_rpow,
    one_def, id_comp, cfcSqrt_comp_cfcSqrt hA.nonneg]

private lemma conj_sqrt_sub_inv_eq_sotParallelSum {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : 0 ≤ B) {u : ℝ} (hu : 0 < u) :
    let Z : E →L[𝕜] E := A.invSqrt ∘L B ∘L A.invSqrt
    CFC.sqrt A ∘L ((u : 𝕜) • (1 : E →L[𝕜] E) -
        ((u ^ 2 : ℝ) : 𝕜) • Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)) ∘L CFC.sqrt A =
      sotParallelSum ((u : 𝕜) • A) B := by
  intro Z
  have huA := isStrictlyPositive_ofReal_smul hu hA
  have hZ_nn : 0 ≤ Z := invSqrt_comp_nonneg_comp_invSqrt hB
  have huZ := isStrictlyPositive_add_nonneg (isStrictlyPositive_ofReal_smul_one_aux hu) hZ_nn
  have huAB := isStrictlyPositive_add_nonneg huA hB
  have hmid : CFC.sqrt A ∘L ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) ∘L CFC.sqrt A = (u : 𝕜) • A + B := by
    rw [add_comp, comp_add, smul_comp, comp_smul, one_def, id_comp, cfcSqrt_comp_cfcSqrt hA.nonneg]
    congr 1; simp only [Z, comp_assoc, invSqrt_comp_cfcSqrt hA, one_def, comp_id]
    rw [← comp_assoc, cfcSqrt_comp_invSqrt hA, one_def, id_comp]
  have hinv_conj : CFC.sqrt A ∘L Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) ∘L CFC.sqrt A =
      A ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L A := by
    have hmul : ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) *
        (CFC.sqrt A ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L CFC.sqrt A) = 1 := by
      calc ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) *
            (CFC.sqrt A ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L CFC.sqrt A)
          = (A.invSqrt * CFC.sqrt A) * ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) *
              (CFC.sqrt A * Ring.inverse ((u : 𝕜) • A + B) * CFC.sqrt A) := by
              rw [mul_def A.invSqrt (CFC.sqrt A), invSqrt_comp_cfcSqrt hA, one_mul]; rfl
        _ = A.invSqrt * ((CFC.sqrt A * ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) * CFC.sqrt A) *
              Ring.inverse ((u : 𝕜) • A + B)) * CFC.sqrt A := by simp only [mul_assoc]
        _ = A.invSqrt * (((u : 𝕜) • A + B) * Ring.inverse ((u : 𝕜) • A + B)) * CFC.sqrt A := by
              rw [show CFC.sqrt A * ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) * CFC.sqrt A =
                CFC.sqrt A ∘L ((u : 𝕜) • 1 + Z) ∘L CFC.sqrt A from rfl, hmid]
        _ = 1 := by
              rw [Ring.mul_inverse_cancel _ huAB.isUnit, mul_one, mul_def A.invSqrt (CFC.sqrt A),
                invSqrt_comp_cfcSqrt hA]
    have hinv_Z : Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) =
        CFC.sqrt A ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L CFC.sqrt A := by
      calc Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)
          = (Ring.inverse ((u : 𝕜) • (1 : E →L[𝕜] E) + Z) * ((u : 𝕜) • (1 : E →L[𝕜] E) + Z)) *
              (CFC.sqrt A ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L CFC.sqrt A) := by
              rw [mul_assoc, hmul, mul_one]
        _ = _ := by rw [Ring.inverse_mul_cancel _ huZ.isUnit, one_mul]
    rw [hinv_Z]; simp only [comp_assoc, cfcSqrt_comp_cfcSqrt hA.nonneg]
    rw [← comp_assoc, cfcSqrt_comp_cfcSqrt hA.nonneg]
  have hpar : sotParallelSum ((u : 𝕜) • A) B =
      (u : 𝕜) • A - ((u : 𝕜) • A) ∘L Ring.inverse ((u : 𝕜) • A + B) ∘L ((u : 𝕜) • A) := by
    have htend_rhs : Filter.Tendsto
        (fun ε : ℝ ↦ (u : 𝕜) • A - ((u : 𝕜) • A) ∘L
          Ring.inverse ((u : 𝕜) • A + (B + (ε : 𝕜) • 1)) ∘L ((u : 𝕜) • A))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((u : 𝕜) • A - ((u : 𝕜) • A) ∘L
          Ring.inverse ((u : 𝕜) • A + B) ∘L ((u : 𝕜) • A))) := by
      have hinv_cont : ContinuousAt Ring.inverse ((u : 𝕜) • A + B) := by
        simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt huAB.isUnit.unit
      exact (continuous_const.sub (continuous_const.mul (continuous_id.mul
        continuous_const))).continuousAt.tendsto.comp
        (hinv_cont.tendsto.comp (tendsto_const_nhds.add (tendsto_add_ofReal_smul_one_nhdsGT B)))
    ext x
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have htend_gt := tendsto_sotParallelSum_nhdsGT_of_antitone_param
      (A := fun _ ↦ (u : 𝕜) • A) (B := fun ε ↦ B + (ε : 𝕜) • 1)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ hle ↦ add_ofReal_smul_one_le hle)
      huA.nonneg hB (fun _ _ ↦ le_rfl)
      (fun _ hε ↦ le_add_of_nonneg_right (isStrictlyPositive_ofReal_smul_one_aux hε).nonneg)
      (fun _ ↦ tendsto_const_nhds) (tendsto_apply_add_ofReal_smul_one_nhdsGT B) x
    refine tendsto_nhds_unique (htend_gt.congr' ?_)
      (((ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto).comp htend_rhs)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
    exact congrArg (· x) (sotParallelSum_eq_sub_comp_ringInverse_comp_of_isStrictlyPositive huA
      (isStrictlyPositive_add_ofReal_smul_one_aux hB hε))
  rw [sub_comp, comp_sub, smul_comp, comp_smul, smul_comp, comp_smul, hinv_conj,
    one_def, id_comp, cfcSqrt_comp_cfcSqrt hA.nonneg, hpar]
  congr 1
  simp only [← mul_def, smul_mul_assoc, mul_smul_comm, smul_smul, sq, RCLike.ofReal_mul]

private lemma re_inner_invertibleWeightedGeometricMean_eq_integral {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : E) :
    RCLike.re ⟪invertibleWeightedGeometricMean t A B x, x⟫_𝕜 =
      (Real.sin (Real.pi * t) / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜 := by
  let Z : E →L[𝕜] E := A.invSqrt ∘L B ∘L A.invSqrt
  have hZ : 0 ≤ Z := invSqrt_comp_nonneg_comp_invSqrt hB
  let y : E := CFC.sqrt A x
  rw [show RCLike.re ⟪invertibleWeightedGeometricMean t A B x, x⟫_𝕜 =
      RCLike.re ⟪(Z ^ t) y, y⟫_𝕜 by
    rw [invertibleWeightedGeometricMean_def, comp_apply, comp_apply, ← adjoint_inner_right,
      adjoint_cfcSqrt],
    re_inner_rpow_conj_eq_integral_alg hZ ht y fun u hu ↦
      (isStrictlyPositive_add_nonneg (isStrictlyPositive_ofReal_smul_one_aux hu) hZ).isUnit]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  dsimp only [y]; rw [← adjoint_inner_left (CFC.sqrt A), adjoint_cfcSqrt]
  congr 1
  simpa only [comp_apply] using congrArg (fun T : E →L[𝕜] E ↦ RCLike.re ⟪T x, x⟫_𝕜)
    (conj_sqrt_sub_inv_eq_sotParallelSum hA hB hu)

/-- Monotonicity of `u ↦ RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜` on `(0, ∞)`. -/
theorem re_inner_sotParallelSum_smul_mono {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    MonotoneOn (fun u : ℝ ↦ RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜) (Set.Ioi 0) :=
  fun _ hu₁ _ _ hle ↦ re_inner_le_of_le (sotParallelSum_mono (ofReal_smul_nonneg hu₁.le hA) hB
    (ofReal_smul_le_ofReal_smul hle hA) le_rfl) x

/-- Sublinear scaling of `u ↦ RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜` on `(0, ∞)`. -/
theorem re_inner_sotParallelSum_smul_scale {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : E) :
    RCLike.re ⟪sotParallelSum ((b : 𝕜) • A) B x, x⟫_𝕜 ≤
      (b / a) * RCLike.re ⟪sotParallelSum ((a : 𝕜) • A) B x, x⟫_𝕜 := by
  have hB_le : B ≤ ((b / a : ℝ) : 𝕜) • B := by
    simpa only [RCLike.ofReal_one, one_smul] using
      ofReal_smul_le_ofReal_smul ((one_le_div ha).mpr hab) hB
  have hpar_le : sotParallelSum ((b : 𝕜) • A) B ≤
      sotParallelSum (((b / a : ℝ) : 𝕜) • ((a : 𝕜) • A)) (((b / a : ℝ) : 𝕜) • B) := by
    rw [smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ b ha.ne']
    exact sotParallelSum_mono (ofReal_smul_nonneg (ha.le.trans hab) hA) hB le_rfl hB_le
  rw [sotParallelSum_smul_ofReal (div_nonneg (ha.le.trans hab) ha.le)
    (ofReal_smul_nonneg ha.le hA) hB] at hpar_le
  simpa only [re_inner_ofReal_smul_aux] using re_inner_le_of_le hpar_le x

/-- Continuity of `u ↦ RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜` on `(0, ∞)`. -/
theorem continuousOn_re_inner_sotParallelSum_smul {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x : E) :
    ContinuousOn (fun u : ℝ ↦ RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜) (Set.Ioi 0) := by
  intro u (hu : 0 < u); rw [Metric.continuousWithinAt_iff]; intro ε hε
  set g : ℝ → ℝ := fun r ↦ RCLike.re ⟪sotParallelSum ((r : 𝕜) • A) B x, x⟫_𝕜
  have hg0 : 0 ≤ g u :=
    (nonneg_iff_isPositive.mp (sotParallelSum_nonneg _ _)).re_inner_nonneg_left x
  set M : ℝ := g u + 1; have hM : 0 < M := by linarith
  refine ⟨min (u / 2) (ε * u / (2 * M)), lt_min (half_pos hu) (by positivity),
    fun v (hv : 0 < v) hdist ↦ ?_⟩
  have hv_lo : u / 2 < v := by
    have := lt_of_lt_of_le hdist (min_le_left _ _); rw [Real.dist_eq, abs_lt] at this; linarith
  have hd : |v - u| < ε * u / (2 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  rcases le_total u v with huv | hvu
  · have h1 := re_inner_sotParallelSum_smul_mono hA hB x hu hv huv
    have h2 := re_inner_sotParallelSum_smul_scale hA hB hu huv x
    have hdiv_lt : (v - u) / u < ε / (2 * M) := by
      rw [div_lt_iff₀ hu]
      linarith [(abs_lt.mp hd).2, show ε / (2 * M) * u = ε * u / (2 * M) by ring]
    have hdiff : (v / u - 1) * g u < ε := by
      calc (v / u - 1) * g u
          = ((v - u) / u) * g u := by rw [show v / u - 1 = (v - u) / u by field_simp [hu.ne']]
        _ ≤ ((v - u) / u) * M := mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (sub_nonneg.mpr huv) hu.le)
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hdiv_lt hM
        _ = ε / 2 := by field_simp [hM.ne']
        _ < ε := half_lt_self hε
    constructor <;> linarith
  · have h1 := re_inner_sotParallelSum_smul_mono hA hB x hv hu hvu
    have h2 := re_inner_sotParallelSum_smul_scale hA hB hv hvu x
    have hdiv_lt : (u - v) / v < ε / M := by
      rw [div_lt_iff₀ hv]
      have h1' : ε * u / (2 * M) = (ε / M) * (u / 2) := by field_simp [hM.ne']
      have h2' : (ε / M) * (u / 2) < (ε / M) * v := mul_lt_mul_of_pos_left hv_lo (by positivity)
      linarith [(abs_lt.mp hd).1]
    have hbound_v : g u - g v ≤ ((u - v) / v) * g v := by
      have hvu_eq : u / v - 1 = (u - v) / v := by field_simp [hv.ne']
      nlinarith [h2, hvu_eq]
    have hdiff : g u - g v < ε :=
      calc g u - g v ≤ ((u - v) / v) * g v := hbound_v
        _ ≤ ((u - v) / v) * M := mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (sub_nonneg.mpr hvu) hv.le)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hdiv_lt hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    constructor <;> linarith

/-- Integrability of `u ↦ u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜` on
`(0, ∞)` for `0 ≤ A`, `0 ≤ B`, and `t ∈ (0, 1)`. -/
theorem integrableOn_rpow_mul_re_inner_sotParallelSum {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : E) :
    IntegrableOn (fun u : ℝ ↦ u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜)
      (Set.Ioi 0) := by
  have hbound_int : IntegrableOn
      (fun u : ℝ ↦ u ^ (t - 2) * (min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2)) (Set.Ioi 0) := by
    have hcont2 : ContinuousOn (fun u : ℝ ↦ min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2) (Set.Ioi 0) :=
      (((continuous_id.mul continuous_const).min continuous_const).mul
        continuous_const).continuousOn
    have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ (t - 2) * (min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2))
        (Set.Ioc 0 1) := by
      refine IntegrableOn.congr_set_ae (t := Set.Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
      refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := t - 1) zero_lt_one).mpr
        (by linarith [ht.1])).const_mul (‖A‖ * ‖x‖ ^ 2)).mono'
        (((continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioo 0 1) ↦ Or.inl hu.1.ne').mul
          (hcont2.mono Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u (hu : u ∈ Set.Ioo 0 1)
      have hmin0 : 0 ≤ min (u * ‖A‖) ‖B‖ :=
        le_min (mul_nonneg hu.1.le (norm_nonneg _)) (norm_nonneg _)
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hu.1.le _) (mul_nonneg hmin0 (sq_nonneg _)))]
      calc u ^ (t - 2) * (min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2)
          ≤ u ^ (t - 2) * (u * ‖A‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
            (Real.rpow_nonneg hu.1.le _)
        _ = (‖A‖ * ‖x‖ ^ 2) * u ^ (t - 1) := by
            rw [show u ^ (t - 2) * (u * ‖A‖ * ‖x‖ ^ 2) = (‖A‖ * ‖x‖ ^ 2) * (u ^ (t - 2) * u) by
              ring, ← Real.rpow_add_one hu.1.ne']; congr 2; ring
    have hIoi : IntegrableOn (fun u : ℝ ↦ u ^ (t - 2) * (min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2))
        (Set.Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := t - 2) (by linarith [ht.2]) zero_lt_one).const_mul
        (‖B‖ * ‖x‖ ^ 2)).mono'
        (((continuousOn_id.rpow_const fun u (hu : 1 < u) ↦
            Or.inl (lt_trans zero_lt_one hu).ne').mul
          (hcont2.mono (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have hmin0 : 0 ≤ min (u * ‖A‖) ‖B‖ :=
        le_min (mul_nonneg hu0.le (norm_nonneg _)) (norm_nonneg _)
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (mul_nonneg hmin0 (sq_nonneg _)))]
      calc u ^ (t - 2) * (min (u * ‖A‖) ‖B‖ * ‖x‖ ^ 2)
          ≤ u ^ (t - 2) * (‖B‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
            (Real.rpow_nonneg hu0.le _)
        _ = (‖B‖ * ‖x‖ ^ 2) * u ^ (t - 2) := by ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi
  refine hbound_int.mono' (((continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦ Or.inl hu.ne').mul
    (continuousOn_re_inner_sotParallelSum_smul hA hB x)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
    ((nonneg_iff_isPositive.mp (sotParallelSum_nonneg _ _)).re_inner_nonneg_left x))]
  have hre_op (T : E →L[𝕜] E) : RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T‖ * ‖x‖ ^ 2 := by
    calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (le_opNorm T x) (norm_nonneg x)
      _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le _)
  rw [min_mul_of_nonneg _ _ (sq_nonneg ‖x‖)]
  refine le_min ?_ ((re_inner_le_of_le (sotParallelSum_le_right
    (ofReal_smul_nonneg hu.le hA) hB) x).trans (hre_op B))
  have h1 := re_inner_le_of_le (sotParallelSum_le_left (ofReal_smul_nonneg hu.le hA) hB) x
  rw [re_inner_ofReal_smul_aux] at h1; exact h1.trans (by nlinarith [hu.le, hre_op A])

private lemma invertibleWeightedGeometricMean_comm_aux {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    invertibleWeightedGeometricMean t A B = invertibleWeightedGeometricMean (1 - t) B A := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [sub_zero, invertibleWeightedGeometricMean_zero_aux hA.nonneg hB.nonneg,
      invertibleWeightedGeometricMean_one_aux hB hA.nonneg]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [sub_self, invertibleWeightedGeometricMean_one_aux hA hB.nonneg,
      invertibleWeightedGeometricMean_zero_aux hB.nonneg hA.nonneg]
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have h1t_oo : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht1, by linarith⟩
  refine eq_of_isSelfAdjoint_of_re_inner_eq
    (invertibleWeightedGeometricMean_isSelfAdjoint_aux t A B)
    (invertibleWeightedGeometricMean_isSelfAdjoint_aux (1 - t) B A) fun x ↦ ?_
  rw [re_inner_invertibleWeightedGeometricMean_eq_integral hA hB.nonneg ht_oo x,
    re_inner_invertibleWeightedGeometricMean_eq_integral hB hA.nonneg h1t_oo x,
    show Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) by
      rw [mul_sub, mul_one, Real.sin_pi_sub]]
  congr 1
  rw [← MeasureTheory.integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜)
    (p := (-1 : ℝ)) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  rw [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
  have hpar_eq : sotParallelSum (((v⁻¹ : ℝ) : 𝕜) • A) B =
      ((v⁻¹ : ℝ) : 𝕜) • sotParallelSum ((v : 𝕜) • B) A := by
    rw [sotParallelSum_comm ((v : 𝕜) • B) A, ← sotParallelSum_smul_ofReal (inv_nonneg.mpr hv.le)
      hA.nonneg (ofReal_smul_nonneg hv.le hB.nonneg), smul_smul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hv.ne', RCLike.ofReal_one, one_smul]
  rw [hpar_eq, re_inner_ofReal_smul_aux]
  have hpow : v ^ ((-1 : ℝ) - 1) * ((v⁻¹) ^ (t - 2) * v⁻¹) = v ^ (1 - t - 2) := by
    rw [Real.inv_rpow hv.le, ← Real.rpow_neg hv.le, ← Real.rpow_neg_one, ← Real.rpow_add hv,
      ← Real.rpow_add hv]; congr 1; ring
  rw [show v ^ ((-1 : ℝ) - 1) * ((v⁻¹) ^ (t - 2) *
        (v⁻¹ * RCLike.re ⟪sotParallelSum ((v : 𝕜) • B) A x, x⟫_𝕜)) =
      (v ^ ((-1 : ℝ) - 1) * ((v⁻¹) ^ (t - 2) * v⁻¹)) *
        RCLike.re ⟪sotParallelSum ((v : 𝕜) • B) A x, x⟫_𝕜 by ring, hpow]

private lemma invertibleWeightedGeometricMean_mono_aux {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : IsStrictlyPositive A₁) (hB₁ : 0 ≤ B₁) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    invertibleWeightedGeometricMean t A₁ B₁ ≤ invertibleWeightedGeometricMean t A₂ B₂ := by
  have hA₂ := isStrictlyPositive_of_le hA₁ hA; have hB₂ := hB₁.trans hB
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [invertibleWeightedGeometricMean_zero_aux hA₁.nonneg hB₁,
      invertibleWeightedGeometricMean_zero_aux hA₂.nonneg hB₂]; exact hA
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [invertibleWeightedGeometricMean_one_aux hA₁ hB₁,
      invertibleWeightedGeometricMean_one_aux hA₂ hB₂]; exact hB
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hsin : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
  refine le_of_isSelfAdjoint_of_re_inner_le
    (invertibleWeightedGeometricMean_isSelfAdjoint_aux t A₁ B₁)
    (invertibleWeightedGeometricMean_isSelfAdjoint_aux t A₂ B₂) fun x ↦ ?_
  rw [re_inner_invertibleWeightedGeometricMean_eq_integral hA₁ hB₁ ht_oo x,
    re_inner_invertibleWeightedGeometricMean_eq_integral hA₂ hB₂ ht_oo x]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_rpow_mul_re_inner_sotParallelSum hA₁.nonneg hB₁ ht_oo x)
    (integrableOn_rpow_mul_re_inner_sotParallelSum hA₂.nonneg hB₂ ht_oo x) measurableSet_Ioi
    fun u (hu : 0 < u) ↦ mul_le_mul_of_nonneg_left (re_inner_le_of_le
      (sotParallelSum_mono (ofReal_smul_nonneg hu.le hA₁.nonneg) hB₁
        (ofReal_smul_le_of_le hu.le hA) hB) x)
      (Real.rpow_nonneg hu.le _)) (by positivity)

private lemma weightedGeometricMean_spec {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSelfAdjoint (weightedGeometricMean t A B) ∧
      (∀ x : E, Filter.Tendsto
        (fun ε : ℝ ↦ invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedGeometricMean t A B x))) ∧
      (∀ ε : ℝ, 0 < ε → 0 ≤ weightedGeometricMean t A B ∧
        weightedGeometricMean t A B ≤
          invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1)) := by
  have hmono : MonotoneOn
      (fun ε : ℝ ↦ invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1))
      (Set.Ioi 0) := fun _ hε₁ _ _ hε ↦ invertibleWeightedGeometricMean_mono_aux
    (isStrictlyPositive_add_ofReal_smul_one_aux hA hε₁)
    (isStrictlyPositive_add_ofReal_smul_one_aux hB hε₁).nonneg
    (add_ofReal_smul_one_le hε) (add_ofReal_smul_one_le hε) ht
  obtain ⟨L, ⟨hLsa, hLlim, hLbounds⟩, _⟩ := exists_tendsto_pointwise_nhdsGT_of_monotoneOn hmono
    (IsSelfAdjoint.zero _) fun ε _ ↦ invertibleWeightedGeometricMean_nonneg_aux t _ _
  let Q : (E →L[𝕜] E) → Prop := fun M ↦ ∀ x : E, Filter.Tendsto
    (fun ε : ℝ ↦ invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (M x))
  have heps : Q (Classical.epsilon Q) := Classical.epsilon_spec ⟨L, hLlim⟩
  have hwg_eq : weightedGeometricMean t A B = L := by
    unfold weightedGeometricMean; split_ifs with h
    · ext x; have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique (heps x) (hLlim x)
    · exact (h ⟨hA, hB, ht⟩).elim
  rw [hwg_eq]; exact ⟨hLsa, hLlim, hLbounds⟩

/-- `weightedGeometricMean t A B` is unconditionally nonnegative. -/
@[simp]
theorem weightedGeometricMean_nonneg (t : ℝ) (A B : E →L[𝕜] E) :
    0 ≤ weightedGeometricMean t A B := by
  by_cases h : 0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1
  · exact ((weightedGeometricMean_spec h.1 h.2.1 h.2.2).2.2 1 one_pos).1
  · unfold weightedGeometricMean; split_ifs; exact le_rfl

/-- `weightedGeometricMean t A B` is unconditionally self-adjoint. -/
theorem isSelfAdjoint_weightedGeometricMean (t : ℝ) (A B : E →L[𝕜] E) :
    IsSelfAdjoint (weightedGeometricMean t A B) :=
  (nonneg_iff_isPositive.mp (weightedGeometricMean_nonneg t A B)).isSelfAdjoint

/-- `opGeometricMean A B` is unconditionally nonnegative. -/
@[simp]
theorem opGeometricMean_nonneg (A B : E →L[𝕜] E) : 0 ≤ opGeometricMean A B :=
  weightedGeometricMean_nonneg _ A B

/-- `opGeometricMean A B` is unconditionally self-adjoint. -/
theorem isSelfAdjoint_opGeometricMean (A B : E →L[𝕜] E) :
    IsSelfAdjoint (opGeometricMean A B) :=
  isSelfAdjoint_weightedGeometricMean _ A B

/-- For `0 ≤ A`, `0 ≤ B`, and `t ∈ [0, 1]`, the `ε`-regularized invertible geometric means
converge pointwise strongly (SOT) to `weightedGeometricMean t A B` as `ε → 0⁺`. -/
theorem tendsto_weightedGeometricMean_nhdsGT {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedGeometricMean t A B x)) :=
  (weightedGeometricMean_spec hA hB ht).2.1 x

private lemma weightedGeometricMean_eq_invertible {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    weightedGeometricMean t A B = invertibleWeightedGeometricMean t A B := by
  have hA_lim := tendsto_add_ofReal_smul_one_nhdsGT A
  have hB_lim := tendsto_add_ofReal_smul_one_nhdsGT B
  have hA_sa : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsSelfAdjoint (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
      (isStrictlyPositive_add_ofReal_smul_one_aux hA.nonneg hε).nonneg.isSelfAdjoint
  have hZ_lim := (tendsto_invSqrt_of_tendsto hA hA_sa hA_lim).mul
    (hB_lim.mul (tendsto_invSqrt_of_tendsto hA hA_sa hA_lim))
  have hZ_nn : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ invSqrt (A + (ε : 𝕜) • 1) ∘L (B + (ε : 𝕜) • 1) ∘L invSqrt (A + (ε : 𝕜) • 1) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun _ (hε : 0 < _) ↦
      invSqrt_comp_nonneg_comp_invSqrt (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg
  have hfull_lim : Filter.Tendsto
      (fun ε : ℝ ↦ invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (invertibleWeightedGeometricMean t A B)) := by
    simp_rw [invertibleWeightedGeometricMean_def]
    exact (tendsto_cfcSqrt_of_tendsto_of_isStrictlyPositive hA hA_sa hA_lim).mul
      ((tendsto_rpow_of_tendsto_nonneg_alg hZ_nn (invSqrt_comp_nonneg_comp_invSqrt hB) hZ_lim
        ht.1).mul (tendsto_cfcSqrt_of_tendsto_of_isStrictlyPositive hA hA_sa hA_lim))
  ext x; have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (tendsto_weightedGeometricMean_nhdsGT ht hA.nonneg hB x)
    (((ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto).comp hfull_lim)

/-- For `0 ≤ A`, `0 ≤ B`, and `t ∈ [0, 1]`, the `ε • 1`-shifted weighted geometric means converge
pointwise strongly (SOT) to `weightedGeometricMean t A B` as `ε → 0⁺`. -/
theorem tendsto_weightedGeometricMean_add_smul_nhdsGT {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ weightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedGeometricMean t A B x)) := by
  refine (tendsto_weightedGeometricMean_nhdsGT ht hA hB x).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
  exact congrArg (· x) (weightedGeometricMean_eq_invertible ht
    (isStrictlyPositive_add_ofReal_smul_one_aux hA hε)
    (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg).symm

/-! ### Part B: Algebraic Properties, Integral Formula, and Order Properties -/

private lemma weightedGeometricMean_eq_of_eventually_invertible {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B C : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heq : ∀ ε : ℝ, 0 < ε →
      invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) = C + (ε : 𝕜) • 1) :
    weightedGeometricMean t A B = C := by
  ext x; have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine tendsto_nhds_unique ((tendsto_weightedGeometricMean_nhdsGT ht hA hB x).congr' ?_)
    (tendsto_apply_add_ofReal_smul_one_nhdsGT C x)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
  exact congrArg (· x) (heq ε hε)

/-- At `t = 0`, `weightedGeometricMean 0 A B = A` for `0 ≤ A` and `0 ≤ B`. -/
@[simp]
theorem weightedGeometricMean_zero_weight {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedGeometricMean 0 A B = A :=
  weightedGeometricMean_eq_of_eventually_invertible ⟨le_rfl, zero_le_one⟩ hA hB fun _ hε ↦
    invertibleWeightedGeometricMean_zero_aux
      (isStrictlyPositive_add_ofReal_smul_one_aux hA hε).nonneg
      (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg

/-- At `t = 1`, `weightedGeometricMean 1 A B = B` for `0 ≤ A` and `0 ≤ B`. -/
@[simp]
theorem weightedGeometricMean_one_weight {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedGeometricMean 1 A B = B :=
  weightedGeometricMean_eq_of_eventually_invertible ⟨zero_le_one, le_rfl⟩ hA hB fun _ hε ↦
    invertibleWeightedGeometricMean_one_aux (isStrictlyPositive_add_ofReal_smul_one_aux hA hε)
      (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg

/-- Self-idempotence: `weightedGeometricMean t A A = A` for `0 ≤ A` and `t ∈ [0, 1]`. -/
@[simp]
theorem weightedGeometricMean_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A : E →L[𝕜] E}
    (hA : 0 ≤ A) : weightedGeometricMean t A A = A :=
  weightedGeometricMean_eq_of_eventually_invertible ht hA hA fun _ hε ↦
    invertibleWeightedGeometricMean_self_aux (isStrictlyPositive_add_ofReal_smul_one_aux hA hε) t

/-- Self-idempotence of `opGeometricMean`: `opGeometricMean A A = A` for `0 ≤ A`. -/
@[simp]
theorem opGeometricMean_self {A : E →L[𝕜] E} (hA : 0 ≤ A) : opGeometricMean A A = A :=
  weightedGeometricMean_self ⟨by norm_num, by norm_num⟩ hA

/-- Weight-reversal symmetry: `weightedGeometricMean t A B = weightedGeometricMean (1 - t) B A`,
holding unconditionally on `E →L[𝕜] E`. -/
theorem weightedGeometricMean_comm (t : ℝ) (A B : E →L[𝕜] E) :
    weightedGeometricMean t A B = weightedGeometricMean (1 - t) B A := by
  by_cases h : 0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1
  · have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h.2.2.2, sub_le_self _ h.2.2.1⟩
    ext x; have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine tendsto_nhds_unique
      ((tendsto_weightedGeometricMean_nhdsGT h.2.2 h.1 h.2.1 x).congr' ?_)
      (tendsto_weightedGeometricMean_nhdsGT h1t h.2.1 h.1 x)
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
    exact congrArg (· x) (invertibleWeightedGeometricMean_comm_aux
      (isStrictlyPositive_add_ofReal_smul_one_aux h.1 hε)
      (isStrictlyPositive_add_ofReal_smul_one_aux h.2.1 hε) h.2.2)
  · have h' : ¬ (0 ≤ B ∧ 0 ≤ A ∧ 1 - t ∈ Set.Icc (0 : ℝ) 1) := fun hba ↦ h
      ⟨hba.2.1, hba.1, by linarith [hba.2.2.2], by linarith [hba.2.2.1]⟩
    unfold weightedGeometricMean; split_ifs; rfl

/-- Symmetry of the unweighted geometric mean: `opGeometricMean A B = opGeometricMean B A`. -/
theorem opGeometricMean_comm (A B : E →L[𝕜] E) :
    opGeometricMean A B = opGeometricMean B A := by
  simpa only [opGeometricMean_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using
    weightedGeometricMean_comm (2⁻¹ : ℝ) A B

/-- Joint Loewner monotonicity of `weightedGeometricMean t` for `t ∈ [0, 1]`. -/
@[gcongr]
theorem weightedGeometricMean_mono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ B₁ B₂ : E →L[𝕜] E} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    weightedGeometricMean t A₁ B₁ ≤ weightedGeometricMean t A₂ B₂ := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto_pointwise ?_
    (tendsto_weightedGeometricMean_nhdsGT ht hA₁ hB₁)
    (tendsto_weightedGeometricMean_nhdsGT ht (hA₁.trans hA) (hB₁.trans hB))
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
  exact invertibleWeightedGeometricMean_mono_aux
    (isStrictlyPositive_add_ofReal_smul_one_aux hA₁ hε)
    (isStrictlyPositive_add_ofReal_smul_one_aux hB₁ hε).nonneg
    (add_le_add_left hA ((ε : 𝕜) • (1 : E →L[𝕜] E)))
    (add_le_add_left hB ((ε : 𝕜) • (1 : E →L[𝕜] E))) ht

/-- Joint Loewner monotonicity of `opGeometricMean`. -/
@[gcongr]
theorem opGeometricMean_mono {A₁ A₂ B₁ B₂ : E →L[𝕜] E} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : opGeometricMean A₁ B₁ ≤ opGeometricMean A₂ B₂ :=
  weightedGeometricMean_mono ⟨by norm_num, by norm_num⟩ hA₁ hB₁ hA hB

/-- Common lower-bound preservation: `X ≤ A` and `X ≤ B` imply `X ≤ weightedGeometricMean t A B`. -/
theorem le_weightedGeometricMean_of_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {X A B : E →L[𝕜] E} (hX : 0 ≤ X) (hXA : X ≤ A) (hXB : X ≤ B) :
    X ≤ weightedGeometricMean t A B :=
  (weightedGeometricMean_self ht hX).symm.trans_le
    (weightedGeometricMean_mono ht hX hX hXA hXB)

/-- Common upper-bound preservation: `A ≤ Y` and `B ≤ Y` imply `weightedGeometricMean t A B ≤ Y`. -/
theorem weightedGeometricMean_le_of_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B Y : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAY : A ≤ Y) (hBY : B ≤ Y) :
    weightedGeometricMean t A B ≤ Y :=
  (weightedGeometricMean_mono ht hA hB hAY hBY).trans_eq
    (weightedGeometricMean_self ht (hA.trans hAY))

/-- **Integral representation of the weighted geometric mean** via the parallel sum:
for `0 ≤ A`, `0 ≤ B`, `t ∈ (0, 1)`, and `x : E`,
`re ⟪(A ♯_t B) x, x⟫ = (sin (π * t) / π) * ∫ u in Ioi 0, u ^ (t - 2) * re ⟪((u • A) : B) x, x⟫`. -/
theorem re_inner_weightedGeometricMean_eq_integral {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    RCLike.re ⟪weightedGeometricMean t A B x, x⟫_𝕜 =
      (Real.sin (Real.pi * t) / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜 := by
  let f : ℕ → ℝ → ℝ := fun n u ↦ u ^ (t - 2) * RCLike.re
    ⟪sotParallelSum ((u : 𝕜) • (A + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1))
      (B + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1) x, x⟫_𝕜
  let bound : ℝ → ℝ := fun u ↦
    u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • (A + 1)) (B + 1) x, x⟫_𝕜
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    ((continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦ Or.inl hu.ne').mul
      (continuousOn_re_inner_sotParallelSum_smul
        (isStrictlyPositive_add_ofReal_smul_one_aux hA (by positivity)).nonneg
        (isStrictlyPositive_add_ofReal_smul_one_aux hB (by positivity)).nonneg x)
      ).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn bound (Set.Ioi 0)
    simpa only [bound, RCLike.ofReal_one, one_smul] using
      integrableOn_rpow_mul_re_inner_sotParallelSum (add_nonneg hA zero_le_one)
        (add_nonneg hB zero_le_one) ht x
  have hbound_le : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Set.Ioi 0), ‖f n u‖ ≤ bound u := by
    intro n; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hε : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
    have hε1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hfn_nn : 0 ≤ f n u := mul_nonneg (Real.rpow_nonneg hu.le _)
      ((nonneg_iff_isPositive.mp (sotParallelSum_nonneg _ _)).re_inner_nonneg_left x)
    rw [Real.norm_of_nonneg hfn_nn]
    have hA_le : A + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) ≤ A + 1 := by
      simpa only [RCLike.ofReal_one, one_smul] using add_ofReal_smul_one_le (A := A) hε1
    have hB_le : B + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) ≤ B + 1 := by
      simpa only [RCLike.ofReal_one, one_smul] using add_ofReal_smul_one_le (A := B) hε1
    exact mul_le_mul_of_nonneg_left (re_inner_le_of_le (sotParallelSum_mono
      (ofReal_smul_nonneg hu.le (isStrictlyPositive_add_ofReal_smul_one_aux hA hε).nonneg)
      (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg
      (ofReal_smul_le_of_le hu.le hA_le) hB_le) x) (Real.rpow_nonneg hu.le _)
  have hf_lim : ∀ᵐ u ∂volume.restrict (Set.Ioi 0), Filter.Tendsto (fun n ↦ f n u) Filter.atTop
      (nhds (u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hpar_t := tendsto_sotParallelSum_eps_smul_nhdsGT hu.le zero_le_one hA hB x
    simp only [RCLike.ofReal_one, one_smul] at hpar_t
    have htend : Filter.Tendsto (fun ε : ℝ ↦ u ^ (t - 2) * RCLike.re
          ⟪sotParallelSum ((u : 𝕜) • (A + (ε : 𝕜) • 1)) (B + (ε : 𝕜) • 1) x, x⟫_𝕜)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A) B x, x⟫_𝕜)) :=
      (RCLike.reCLM.continuous.continuousAt.tendsto.comp
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          hpar_t)).const_mul _
    exact htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)))
  have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence bound hf_meas hbound_int
    hbound_le hf_lim
  have hL_lim : Filter.Tendsto (fun n : ℕ ↦ RCLike.re ⟪invertibleWeightedGeometricMean t
      (A + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1)
      (B + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1) x, x⟫_𝕜)
      Filter.atTop (nhds (RCLike.re ⟪weightedGeometricMean t A B x, x⟫_𝕜)) := by
    have htend0 : Filter.Tendsto (fun ε : ℝ ↦ RCLike.re ⟪invertibleWeightedGeometricMean t
        (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) x, x⟫_𝕜)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re ⟪weightedGeometricMean t A B x, x⟫_𝕜)) :=
      RCLike.reCLM.continuous.continuousAt.tendsto.comp
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          (tendsto_weightedGeometricMean_nhdsGT ⟨ht.1.le, ht.2.le⟩ hA hB x))
    exact htend0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)))
  have hL_eq : ∀ n : ℕ, RCLike.re ⟪invertibleWeightedGeometricMean t
      (A + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1) (B + ((1 / (n + 1 : ℝ) : ℝ) : 𝕜) • 1) x, x⟫_𝕜 =
      (Real.sin (Real.pi * t) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), f n u := fun n ↦
    re_inner_invertibleWeightedGeometricMean_eq_integral
      (isStrictlyPositive_add_ofReal_smul_one_aux hA (by positivity))
      (isStrictlyPositive_add_ofReal_smul_one_aux hB (by positivity)).nonneg ht x
  exact tendsto_nhds_unique hL_lim ((hint_tend.const_mul _).congr fun n ↦ (hL_eq n).symm)

/-- At `A = 0` and `t ∈ (0, 1)`, `weightedGeometricMean t 0 B = 0` unconditionally. -/
theorem weightedGeometricMean_zero_left {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (B : E →L[𝕜] E) :
    weightedGeometricMean t (0 : E →L[𝕜] E) B = 0 := by
  by_cases hB : 0 ≤ B
  · refine eq_of_isSelfAdjoint_of_re_inner_eq (isSelfAdjoint_weightedGeometricMean t _ _)
      (IsSelfAdjoint.zero _) fun x ↦ ?_
    rw [re_inner_weightedGeometricMean_eq_integral ht le_rfl hB x]
    simp only [smul_zero, sotParallelSum_zero_left, zero_apply, inner_zero_left, map_zero,
      mul_zero, integral_zero]
  · exact weightedGeometricMean_of_not_nonneg_right t 0 hB

/-- At `B = 0` and `t ∈ (0, 1)`, `weightedGeometricMean t A 0 = 0` unconditionally. -/
theorem weightedGeometricMean_zero_right {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (A : E →L[𝕜] E) :
    weightedGeometricMean t A (0 : E →L[𝕜] E) = 0 := by
  rw [weightedGeometricMean_comm]
  exact weightedGeometricMean_zero_left ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩ A

/-- Strict positivity of `weightedGeometricMean t A B` when `A, B` are strictly positive. -/
theorem isStrictlyPositive_weightedGeometricMean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (weightedGeometricMean t A B) := by
  rw [weightedGeometricMean_eq_invertible ht hA hB.nonneg, invertibleWeightedGeometricMean_def]
  have hZ : IsStrictlyPositive (A.invSqrt ∘L B ∘L A.invSqrt) :=
    IsStrictlyPositive.iff_of_unital.mpr
      ⟨invSqrt_comp_nonneg_comp_invSqrt hB.nonneg,
        (isUnit_invSqrt hA).mul (hB.isUnit.mul (isUnit_invSqrt hA))⟩
  have hZt : IsStrictlyPositive ((A.invSqrt ∘L B ∘L A.invSqrt) ^ t) := hZ.rpow _ t
  exact IsStrictlyPositive.iff_of_unital.mpr
    ⟨invertibleWeightedGeometricMean_def (t := t) A B ▸
      invertibleWeightedGeometricMean_nonneg_aux t A B,
      (isUnit_cfcSqrt hA).mul (hZt.isUnit.mul (isUnit_cfcSqrt hA))⟩

private lemma weightedGeometricMean_eq_rpow_comp_rpow_of_commute_aux {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomm : Commute A B) :
    weightedGeometricMean t A B = (A ^ (1 - t)) ∘L (B ^ t) := by
  have hinv_lim : Filter.Tendsto (fun ε : ℝ ↦
      ((A + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ ((1 : ℝ) - t)) ∘L
        ((B + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A ^ (1 - t)) ∘L (B ^ t))) := by
    have hA_lim := tendsto_rpow_of_tendsto_nonneg_alg (Filter.mem_of_superset self_mem_nhdsWithin
        fun (_ : ℝ) (hε : _ ∈ Set.Ioi (0 : ℝ)) ↦
          (isStrictlyPositive_add_ofReal_smul_one_aux hA hε).nonneg)
      hA (tendsto_add_ofReal_smul_one_nhdsGT A) (sub_nonneg.mpr ht.2)
    have hB_lim := tendsto_rpow_of_tendsto_nonneg_alg (Filter.mem_of_superset self_mem_nhdsWithin
        fun (_ : ℝ) (hε : _ ∈ Set.Ioi (0 : ℝ)) ↦
          (isStrictlyPositive_add_ofReal_smul_one_aux hB hε).nonneg)
      hB (tendsto_add_ofReal_smul_one_nhdsGT B) ht.1
    exact hA_lim.mul hB_lim
  have hinv_eq : ∀ ε : ℝ, 0 < ε →
      invertibleWeightedGeometricMean t (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1) =
        ((A + (ε : 𝕜) • 1) ^ ((1 : ℝ) - t)) ∘L ((B + (ε : 𝕜) • 1) ^ t) := fun ε hε ↦ by
    have hAε := isStrictlyPositive_add_ofReal_smul_one_aux hA hε
    have hBε := isStrictlyPositive_add_ofReal_smul_one_aux hB hε
    have hcommε : Commute (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) (B + (ε : 𝕜) • 1) :=
      (hcomm.add_right ((Commute.one_right _).smul_right _)).add_left
        ((Commute.one_left _).smul_left _)
    have hinv_comm : Commute (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt (B + (ε : 𝕜) • 1) := by
      rw [invSqrt_def]; exact hcommε.cfc_real (fun r : ℝ ↦ (Real.sqrt r)⁻¹)
    have hrinv_comm : Commute (Ring.inverse (A + (ε : 𝕜) • (1 : E →L[𝕜] E)))
        (B + (ε : 𝕜) • 1) := by
      rw [CFC.inverse_eq_rpow_neg_one hAε, CFC.rpow_eq_cfc_real hAε.nonneg]
      exact hcommε.cfc_real _
    have hZ_eq : (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt ∘L (B + (ε : 𝕜) • 1) ∘L
        (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt =
        Ring.inverse (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) * (B + (ε : 𝕜) • 1) := by
      calc (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt ∘L (B + (ε : 𝕜) • 1) ∘L
            (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt
          = ((A + (ε : 𝕜) • 1).invSqrt * (B + (ε : 𝕜) • 1)) *
              (A + (ε : 𝕜) • 1).invSqrt := by rw [← mul_def, ← mul_def, mul_assoc]
        _ = ((B + (ε : 𝕜) • 1) * (A + (ε : 𝕜) • 1).invSqrt) *
              (A + (ε : 𝕜) • 1).invSqrt := by rw [hinv_comm.eq]
        _ = (B + (ε : 𝕜) • 1) * Ring.inverse (A + (ε : 𝕜) • 1) := by
            rw [mul_assoc, mul_def (A + (ε : 𝕜) • (1 : E →L[𝕜] E)).invSqrt _,
              invSqrt_comp_invSqrt_eq_inv hAε]
        _ = Ring.inverse (A + (ε : 𝕜) • 1) * (B + (ε : 𝕜) • 1) := hrinv_comm.eq.symm
    rw [invertibleWeightedGeometricMean_def, hZ_eq,
      rpow_mul_of_commute_alg hAε.ringInverse hBε hrinv_comm t]
    have hrpow_inv : (Ring.inverse (A + (ε : 𝕜) • (1 : E →L[𝕜] E))) ^ t =
        (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ (-t) := by
      obtain ⟨u, hu⟩ := hAε.isUnit
      have h1 : Ring.inverse (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) = (↑u⁻¹ : E →L[𝕜] E) := by
        rw [← hu, Ring.inverse_unit]
      have h2 : (0 : E →L[𝕜] E) ≤ (u : E →L[𝕜] E) := hu ▸ hAε.nonneg
      rw [h1, ← CFC.rpow_neg u t h2, hu]
    rw [hrpow_inv]
    have hsqrt_rpow : CFC.sqrt (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) =
        (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ ((1 : ℝ) / 2) := CFC.sqrt_eq_rpow
    have hcomm_rpow : Commute (CFC.sqrt (A + (ε : 𝕜) • (1 : E →L[𝕜] E)))
        ((B + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ t) := by
      rw [CFC.sqrt_eq_cfc, CFC.rpow_eq_cfc_real hBε.nonneg]
      exact ((hcommε.cfc_nnreal _).symm.cfc_real (fun r : ℝ ↦ r ^ t)).symm
    have hcomm_self : Commute ((A + (ε : 𝕜) • (1 : E →L[𝕜] E)) ^ (-t))
        (CFC.sqrt (A + (ε : 𝕜) • (1 : E →L[𝕜] E))) := by
      rw [CFC.rpow_eq_cfc_real hAε.nonneg, CFC.sqrt_eq_cfc]
      exact ((Commute.refl _).cfc_nnreal _).symm.cfc_real _
    let a := A + (ε : 𝕜) • (1 : E →L[𝕜] E)
    let b := B + (ε : 𝕜) • (1 : E →L[𝕜] E)
    calc CFC.sqrt a ∘L ((a ^ (-t)) * (b ^ t)) ∘L CFC.sqrt a
        = (CFC.sqrt a * (a ^ (-t) * b ^ t)) * CFC.sqrt a := rfl
      _ = (CFC.sqrt a * a ^ (-t)) * (b ^ t * CFC.sqrt a) := by simp only [mul_assoc]
      _ = (a ^ (-t) * CFC.sqrt a) * (CFC.sqrt a * b ^ t) := by
          rw [← hcomm_self.eq, ← hcomm_rpow.eq]
      _ = (a ^ (-t) * (CFC.sqrt a * CFC.sqrt a)) * b ^ t := by simp only [mul_assoc]
      _ = (a ^ (-t) * (a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2))) * b ^ t := by rw [hsqrt_rpow]
      _ = a ^ (-t + ((1 : ℝ) / 2 + (1 : ℝ) / 2)) * b ^ t := by
          rw [← CFC.rpow_add hAε.isUnit, ← CFC.rpow_add hAε.isUnit]
      _ = (a ^ ((1 : ℝ) - t)) ∘L (b ^ t) := by
          rw [show (-t + ((1 : ℝ) / 2 + (1 : ℝ) / 2) : ℝ) = 1 - t by ring]; rfl
  ext x; have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine tendsto_nhds_unique ((tendsto_weightedGeometricMean_nhdsGT ht hA hB x).congr' ?_)
    (((ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto).comp hinv_lim)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε (hε : 0 < ε)
  exact congrArg (· x) (hinv_eq ε hε)

private lemma weightedGeometricMean_eq_of_isStrictlyPositive_realAlg {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    weightedGeometricMean t A B =
      CFC.sqrt A ∘L ((A.invSqrt ∘L B ∘L A.invSqrt) ^ t) ∘L CFC.sqrt A := by
  rw [weightedGeometricMean_eq_invertible ht hA hB, invertibleWeightedGeometricMean_def]

end InternalCore

section RealAlgebraAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [hAlg : Algebra ℝ (E →L[𝕜] E)] [hTow : IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Invertible formula for `weightedGeometricMean`: when `IsStrictlyPositive A`, `0 ≤ B`, and
`t ∈ [0, 1]`,
`weightedGeometricMean t A B = CFC.sqrt A ∘L (A.invSqrt ∘L B ∘L A.invSqrt) ^ t ∘L CFC.sqrt A`. -/
theorem weightedGeometricMean_eq_of_isStrictlyPositive {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    weightedGeometricMean t A B =
      CFC.sqrt A ∘L ((A.invSqrt ∘L B ∘L A.invSqrt) ^ t) ∘L CFC.sqrt A := by
  have hAlg_eq := realAlgebra_eq_of_tower (𝕜 := 𝕜) (E := E) (hAlg := hAlg) (hTow := hTow)
  subst hAlg_eq; have hTow_eq := Subsingleton.elim realIsScalarTower hTow; subst hTow_eq
  exact weightedGeometricMean_eq_of_isStrictlyPositive_realAlg ht hA hB

/-- Left identity law: `weightedGeometricMean t 1 B = B ^ t` for `0 ≤ B` and `t ∈ [0, 1]`. -/
theorem one_weightedGeometricMean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {B : E →L[𝕜] E}
    (hB : 0 ≤ B) : weightedGeometricMean t (1 : E →L[𝕜] E) B = B ^ t := by
  have h1 : IsStrictlyPositive (1 : E →L[𝕜] E) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  rw [weightedGeometricMean_eq_of_isStrictlyPositive ht h1 hB, CFC.sqrt_one, invSqrt_one,
    one_def, id_comp, comp_id, id_comp, comp_id]

/-- Right identity law: `weightedGeometricMean t A 1 = A ^ (1 - t)` for `0 ≤ A` and `t ∈ [0, 1]`. -/
theorem weightedGeometricMean_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A : E →L[𝕜] E}
    (hA : 0 ≤ A) : weightedGeometricMean t A (1 : E →L[𝕜] E) = A ^ (1 - t) := by
  rw [weightedGeometricMean_comm]
  exact one_weightedGeometricMean ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ hA

/-- Commuting operators satisfy `weightedGeometricMean t A B = A ^ (1 - t) ∘L B ^ t`. -/
theorem weightedGeometricMean_eq_rpow_comp_rpow_of_commute {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (hcomm : Commute A B) :
    weightedGeometricMean t A B = (A ^ (1 - t)) ∘L (B ^ t) := by
  have hAlg_eq := realAlgebra_eq_of_tower (𝕜 := 𝕜) (E := E) (hAlg := hAlg) (hTow := hTow)
  subst hAlg_eq; have hTow_eq := Subsingleton.elim realIsScalarTower hTow; subst hTow_eq
  exact weightedGeometricMean_eq_rpow_comp_rpow_of_commute_aux ht hA hB hcomm

/-- Identification with `TauCeti.geometricMean`: whenever `IsStrictlyPositive A` and `0 ≤ B`,
`opGeometricMean A B = TauCeti.geometricMean A B`. -/
theorem opGeometricMean_eq_geometricMean_of_isStrictlyPositive {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    opGeometricMean A B = TauCeti.geometricMean A B := by
  rw [opGeometricMean_def, weightedGeometricMean_eq_of_isStrictlyPositive ⟨by norm_num, by norm_num⟩
      hA hB, TauCeti.geometricMean_eq_sqrt_mul_mul,
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← CFC.sqrt_eq_rpow,
    ← invSqrt_eq_ringInverse_cfcSqrt hA]
  simp only [mul_def, comp_assoc]

end RealAlgebraAPI

end ContinuousLinearMap
