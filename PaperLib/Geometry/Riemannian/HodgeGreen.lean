/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.SelfDual
public import PaperLib.Geometry.Riemannian.HodgeDecomposition

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Linear
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-! # Coclosed Forms, Global $L^2$-Inner Product, Hodge Projectors, and Hodge Green's Operator
On a compact Hausdorff boundaryless oriented smooth Riemannian manifold $(M, g, o)$ of dimension
$m = k + l$, this module establishes (under standard Lean axioms) coclosed forms and the global
$L^2$-inner product, (under standard Lean axioms) canonical Hodge projectors and the Hodge Green's
operator (with explicit potential formulas) parameterized by a Hodge splitting
$\mathcal{H}^p \sqcup B^p \sqcup B^*_p = \Omega^p$,
two unconditional `@[megatheorem_corollary]` headline theorems via
`TauCeti.hodgeDecomposition_sup_eq_top`, and (under standard Lean axioms) `Circle` witnesses.

## Main declarations
- Under standard Lean axioms, coclosed forms and $L^2$-inner product:
  `TauCeti.coclosedForms`,
  `TauCeti.closedFormsHodgeStarEquivCoclosedForms`, `TauCeti.SmoothForm.hodgeL2Inner`,
  `TauCeti.SmoothForm.hodgeL2Inner_comm`, `TauCeti.SmoothForm.hodgeL2Inner_hodgeStar`,
  `TauCeti.SmoothForm.hodgeL2Inner_self_nonneg`, `TauCeti.SmoothForm.hodgeL2Inner_self_eq_zero_iff`,
  `TauCeti.SmoothForm.hodgeL2Inner_self_pos`, `TauCeti.mem_harmonicForms_iff_closed_and_coclosed`,
  `TauCeti.SmoothForm.hodgeL2Inner_mextDerivₗ_left`,
  `TauCeti.SmoothForm.hodgeL2Inner_codifferential_left`,
  `TauCeti.SmoothForm.hodgeL2Inner_hodgeLaplacian_left`,
  `TauCeti.SmoothForm.hodgeL2Inner_hodgeLaplacian_self_eq_zero_iff`.
- standard Lean axioms Hodge projectors from a splitting:
  `TauCeti.hodgeDecompositionEquivOfSupEqTop`,
  `TauCeti.closedForms_eq_harmonicForms_sup_exactForms_of_sup_eq_top`, `TauCeti.hodgeHarmonicProj`,
  `TauCeti.hodgeExactProj`, `TauCeti.hodgeCoexactProj`, `TauCeti.hodgeNonharmonicProj`,
  `TauCeti.hodgeHarmonicProj_add_exact_add_coexact`,
  `TauCeti.coclosedForms_eq_harmonicForms_sup_coexactForms`,
  `TauCeti.isCompl_coclosedForms_exactForms`, `TauCeti.hodgeL2Inner_self_eq_sum_hodgeProj`,
  `TauCeti.hodgeStar_hodgeHarmonicProj`, `TauCeti.hodgeStar_hodgeExactProj`,
  `TauCeti.hodgeStar_hodgeCoexactProj`.
- standard Lean axioms Hodge Green's operator and potentials from a splitting:
  `TauCeti.range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge`,
  `TauCeti.isCompl_harmonicForms_range_hodgeLaplacian_of_hodge`, `TauCeti.hodgeLaplacianRangeEquiv`,
  `TauCeti.hodgeGreenOperator`, `TauCeti.hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj`,
  `TauCeti.hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj`,
  `TauCeti.hodgeGreenOperator_unique`, `TauCeti.hodgeGreenOperator_selfAdjoint`,
  `TauCeti.hodgeGreenOperator_nonneg`, `TauCeti.hodgeGreenOperator_inner_eq_zero_iff`,
  `TauCeti.hodgeStar_hodgeGreenOperator`, `TauCeti.mextDerivₗ_hodgeGreenOperator`,
  `TauCeti.codifferential_hodgeGreenOperator`,
  `TauCeti.hodgeExactProj_eq_mextDerivₗ_codifferential_hodgeGreenOperator`,
  `TauCeti.hodgeCoexactProj_eq_codifferential_mextDerivₗ_hodgeGreenOperator`,
  `TauCeti.hodgeExactProj_eq_mextDerivₗ_hodgeGreenOperator_codifferential`,
  `TauCeti.hodgeCoexactProj_eq_codifferential_hodgeGreenOperator_mextDerivₗ`.
- Compact boundaryless instantiation (`@[megatheorem_corollary]`):
  `TauCeti.hodgeProjectors_and_greenOperator_of_compact`.
- standard Lean axioms `Circle` witnesses: `TauCeti.hodgeL2Inner_circleVolumeForm_self_pos`,
  `TauCeti.hodgeL2Inner_circleConstOneForm_self_pos`,
  `TauCeti.hodgeL2Inner_circleVolumeForm_circleExactOneForm_eq_zero`,
  `TauCeti.circleVolumeForm_mem_coclosedForms`, `TauCeti.circleExactOneForm_notMem_coclosedForms`.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

private theorem neg_one_pow_sq_eq_one_green (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num

section GeneralManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-! ### 1. Under standard Lean axioms, coclosed forms and global `L²`-inner product -/

/-- The coclosed `k`-forms on an oriented smooth Riemannian manifold of dimension `m = k + l`:
all smooth `0`-forms in degree `0`, and `ker (d*)` in positive degree `k + 1`. -/
def coclosedForms (o : Manifold.Orientation I M (Fin m)) :
    ∀ {k l : ℕ}, k + l = m → Submodule ℝ (SmoothForm I M ℝ k)
  | 0, _, _ => ⊤
  | _ + 1, _, hkl => LinearMap.ker (SmoothForm.codifferential o hkl)

/-- Every smooth `0`-form is coclosed (`Z*_0(M) = ⊤`). -/
@[simp] theorem coclosedForms_zero (o : Manifold.Orientation I M (Fin m)) (hl : 0 + l = m) :
    coclosedForms o hl = ⊤ := by rfl

/-- In positive degree `k + 1`, coclosed forms are `ker (d*)`. -/
theorem coclosedForms_add_one (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    coclosedForms o hkl = LinearMap.ker (SmoothForm.codifferential o hkl) := by rfl

/-- Membership characterization for coclosed `(k + 1)`-forms: `α ∈ Z*_{k+1}(M) ↔ d* α = 0`. -/
@[simp, grind =] theorem mem_coclosedForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) :
    α ∈ coclosedForms o hkl ↔ SmoothForm.codifferential o hkl α = 0 := by
  rw [coclosedForms_add_one, LinearMap.mem_ker]

/-- Every coexact `k`-form is coclosed (`B*_k(M) ≤ Z*_k(M)`). -/
theorem coexactForms_le_coclosedForms (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    coexactForms o hkl ≤ coclosedForms o hkl := by
  rcases k with _ | k'
  · exact le_top
  · exact fun _ hα ↦ codifferential_eq_zero_of_mem_coexactForms o hkl hα

namespace SmoothForm

/-- The Hodge star maps closed `k`-forms to coclosed `l`-forms (`⋆_o α ∈ Z*_l ↔ α ∈ Z^k`). -/
@[grind =] theorem hodgeStar_mem_coclosedForms_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl α ∈ coclosedForms o hlk ↔ α ∈ closedForms I M k := by
  rcases l with _ | l'
  · rw [coclosedForms_zero]
    exact iff_of_true trivial
      (mem_closedForms_of_finrank_le I (by simpa [← hkl] using o.card_eq.symm.le) α)
  · rw [mem_coclosedForms, ← mem_closedForms_iff_codifferential_hodgeStar_eq_zero o hkl hlk α]

/-- The Hodge star maps coclosed `k`-forms to closed `l`-forms (`⋆_o α ∈ Z^l ↔ α ∈ Z*_k`). -/
@[grind =] theorem hodgeStar_mem_closedForms_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl α ∈ closedForms I M l ↔ α ∈ coclosedForms o hkl := by
  rcases k with _ | k'
  · rw [coclosedForms_zero]
    exact iff_of_true
      (mem_closedForms_of_finrank_le I (by simpa [← hkl] using o.card_eq.symm.le) _) trivial
  · rw [mem_coclosedForms, codifferential_eq_zero_iff_hodgeStar_mem_closedForms o hkl α]

end SmoothForm

/-- Bundled `ℝ`-linear isomorphism `Z^k(M) ≃ₗ[ℝ] Z*_l(M)` induced by the smooth Hodge star. -/
def closedFormsHodgeStarEquivCoclosedForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) : closedForms I M k ≃ₗ[ℝ] coclosedForms o hlk where
  toFun α := ⟨SmoothForm.hodgeStar o hkl α.val,
    (SmoothForm.hodgeStar_mem_coclosedForms_iff o hkl hlk α.val).2 α.property⟩
  invFun β := ⟨(-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val,
    Submodule.smul_mem _ _ ((SmoothForm.hodgeStar_mem_closedForms_iff o hlk β.val).2 β.property)⟩
  map_add' α₁ α₂ := Subtype.ext (map_add (SmoothForm.hodgeStar o hkl) α₁.val α₂.val)
  map_smul' c α := Subtype.ext (map_smul (SmoothForm.hodgeStar o hkl) c α.val)
  left_inv α := Subtype.ext <| by
    simp only [SmoothForm.hodgeStar_hodgeStar o hkl hlk, smul_smul, neg_one_pow_sq_eq_one_green,
      one_smul]
  right_inv β := Subtype.ext <| by
    simp only [map_smul, SmoothForm.hodgeStar_hodgeStar o hlk hkl, smul_smul, mul_comm l k,
      neg_one_pow_sq_eq_one_green, one_smul]

/-- Forward underlying-form formula for `closedFormsHodgeStarEquivCoclosedForms`. -/
@[simp, grind =] theorem coe_closedFormsHodgeStarEquivCoclosedForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α : closedForms I M k) :
    (closedFormsHodgeStarEquivCoclosedForms o hkl hlk α : SmoothForm I M ℝ l) =
      SmoothForm.hodgeStar o hkl α.val := by rfl

/-- Inverse underlying-form formula for `closedFormsHodgeStarEquivCoclosedForms`. -/
@[simp, grind =] theorem coe_closedFormsHodgeStarEquivCoclosedForms_symm
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (β : coclosedForms o hlk) :
    ((closedFormsHodgeStarEquivCoclosedForms o hkl hlk).symm β : SmoothForm I M ℝ k) =
      (-1 : ℝ) ^ (k * l) • SmoothForm.hodgeStar o hlk β.val := by rfl

section CompactInner

variable [CompactSpace M] (o : Manifold.Orientation I M (Fin m))

namespace SmoothForm

/-- The global `L²`-inner product of smooth `k`-forms on a compact oriented smooth Riemannian
manifold of dimension `m = k + l`: `⟨α, β⟩_{L²} = ∫_M ⟨α, β⟩ vol_o = ∫_M α ∧ ⋆_o β`. -/
def hodgeL2Inner (hkl : k + l = m) : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k →ₗ[ℝ] ℝ where
  toFun α :=
    { toFun := fun β ↦ integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
          TauCeti.riemannianVolumeForm o x)
      map_add' := fun β₁ β₂ ↦ by
        rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o α.val (β₁ + β₂).val,
          integralTopForm_inner_add_left o hkl β₁ β₂ α
            (.inr (by simp [compactlySupportedForms_eq_top])),
          RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o β₁.val α.val,
          RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o β₂.val α.val]
      map_smul' := fun c β ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o α.val (c • β).val,
          integralTopForm_inner_smul_left o c β α,
          RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o β.val α.val] }
  map_add' := fun α₁ α₂ ↦ LinearMap.ext fun β ↦
    integralTopForm_inner_add_left o hkl α₁ α₂ β (.inr (by simp [compactlySupportedForms_eq_top]))
  map_smul' := fun c α ↦ LinearMap.ext fun β ↦
    integralTopForm_inner_smul_left o c α β

/-- Evaluation formula for `SmoothForm.hodgeL2Inner`. -/
theorem hodgeL2Inner_apply (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl α β = integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        TauCeti.riemannianVolumeForm o x) := by rfl

/-- Wedge-star integral representation `⟨α, β⟩_{L²} = ∫_M α ∧ ⋆_o β`. -/
theorem hodgeL2Inner_eq_integralTopForm_wedge_hodgeStar (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl α β =
      integralTopForm o ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl
        (wedge α (hodgeStar o hkl β))) : RoughForm I M ℝ m) := by
  rw [hodgeL2Inner_apply, inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl α β]

/-- Symmetry of the global `L²`-inner product: `⟨α, β⟩_{L²} = ⟨β, α⟩_{L²}`. -/
theorem hodgeL2Inner_comm (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl α β = hodgeL2Inner o hkl β α :=
  RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o α.val β.val

/-- The smooth Hodge star is a global `L²`-isometry: `⟨⋆_o α, ⋆_o β⟩_{L²} = ⟨α, β⟩_{L²}`. -/
@[simp] theorem hodgeL2Inner_hodgeStar (hkl : k + l = m) (hlk : l + k = m)
    (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hlk (hodgeStar o hkl α) (hodgeStar o hkl β) = hodgeL2Inner o hkl α β := by
  rw [hodgeL2Inner_apply, hodgeL2Inner_apply]; congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [coe_hodgeStar, coe_hodgeStar, RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply,
    Orientation.alternatingFormInner_formHodgeStar]

private theorem hodgeL2Inner_self_eq_sum_dim_zero (o0 : Manifold.Orientation I M (Fin 0))
    [Fintype M] (α : SmoothForm I M ℝ 0) :
    hodgeL2Inner o0 (Nat.zero_add 0) α α =
      ∑ y : M, alternatingFormInner (TangentSpace I y) 0 (α.val y) (α.val y) := by
  classical
  have hmE : Module.finrank ℝ E = 0 := by simpa using o0.card_eq.symm
  have hsubE : Subsingleton E := Module.finrank_zero_iff.1 hmE
  have hsrc_eq (x : M) : (extChartAt I x).source = {x} := by
    ext y
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hy ↦ (extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _),
      fun h ↦ h.symm ▸ mem_extChartAt_source x⟩
  have hdiscM : DiscreteTopology M :=
    discreteTopology_iff_isOpen_singleton.2 fun x ↦ hsrc_eq x ▸ isOpen_extChartAt_source x
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [hodgeL2Inner_apply]
  let g : M → ℝ := fun x ↦
    (alternatingFormInner (TangentSpace I x) 0 (α.val x) (α.val x) •
      TauCeti.riemannianVolumeForm o0 x) 0
  let f : M → RoughForm I M ℝ 0 := fun y ↦
    RoughForm.ofFunction I (fun z ↦ if z = y then g y else 0)
  have hdecomp : (fun x ↦ alternatingFormInner (TangentSpace I x) 0 (α.val x) (α.val x) •
      TauCeti.riemannianVolumeForm o0 x) = ∑ y : M, f y := by
    funext x; ext v
    rw [Finset.sum_apply, sum_apply,
      Finset.sum_eq_single x
        (fun y _ hyx ↦ by simp [f, RoughForm.ofFunction_apply, Ne.symm hyx])
        (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
    have hv0 : v = 0 := Subsingleton.elim _ _
    simp [f, g, RoughForm.ofFunction_apply, hv0]
  let b0 : Module.Basis (Fin 0) ℝ E := Module.finBasisOfFinrankEq ℝ E hmE
  have hf_smooth (y : M) : IsSmoothForm I 0 (f y) := by
    rw [isSmoothForm_def, contMDiff_zero_iff]; exact continuous_of_discreteTopology
  have htsupp (y : M) : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ {y} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_discrete {y})
    by_contra hzy
    have hne : z ≠ y := by simpa only [Set.mem_singleton_iff] using hzy
    refine hz ?_; ext v; simp [f, RoughForm.ofFunction_apply, hne]; rfl
  have hf_int (y : M) (_ : y ∈ (Finset.univ : Finset M)) : IntegrableTopForm (f y) :=
    (hf_smooth y).integrableTopForm
      (isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) (htsupp y)) b0
  rw [hdecomp, integralTopForm_sum o0 f Finset.univ hf_int]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  obtain ⟨l_lift, rfl⟩ := o0.exists_lift
  have hsrc : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (f y) ⊆ (extChartAt I y).source :=
    (htsupp y).trans (Set.singleton_subset_iff.mpr (mem_extChartAt_source y))
  rw [integralTopForm_eq_chartIntegral l_lift (f y) (hf_int y (Finset.mem_univ y)) y hsrc,
    l_lift.chartIntegral_eq_integral (f y) b0 y]
  have ht (z : E) : z ∈ (extChartAt I y).target := by
    have h := mem_extChartAt_target (I := I) y
    rwa [Subsingleton.elim (extChartAt I y y) z] at h
  have hx_eq (z : E) : (extChartAt I y).symm z = y := by
    have hmap := (extChartAt I y).map_target (ht z)
    rwa [hsrc_eq y, Set.mem_singleton_iff] at hmap
  have hcoef (z : E) :
      (f y).signedInChartAt b0 y (fun w ↦ l_lift.signAt y w) z = (l_lift.signAt y y : ℝ) * g y := by
    rw [RoughForm.signedInChartAt_apply, dite_eq_left (ht z), RoughForm.inChartAt_ofFunction]
    simp only [hx_eq z, ite_true, ContinuousAlternatingMap.constOfIsEmpty_apply]
  simp_rw [hcoef]
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    Module.Basis.addHaar_eq_dirac, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ 0),
    ENNReal.toReal_one, one_smul]
  let _ := (Manifold.Orientation.mk l_lift).fact_finrank_tangentSpace y
  let c0 : Module.Basis (Fin 0) ℝ (TangentSpace I y) := b0
  have hsb := l_lift.signBasis_orientationAt b0 y
  have hgy : g y = alternatingFormInner (TangentSpace I y) 0 (α.val y) (α.val y) *
      (l_lift.orientationAt y).volumeForm c0 := by
    have hc0 : (0 : Fin 0 → TangentSpace I y) = c0 := Subsingleton.elim _ _
    simp only [g, smul_apply, smul_eq_mul,
      TauCeti.riemannianVolumeForm_apply, Manifold.Orientation.orientationAt_mk, hc0]
  have hprod : (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) *
      ((l_lift.signAt y y : ℝ) * g y) =
      alternatingFormInner (TangentSpace I y) 0 (α.val y) (α.val y) *
        ((Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) *
          (l_lift.orientationAt y).volumeForm c0) := by
    have hsb' : (Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) =
        (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) * (l_lift.signAt y y : ℝ) := by
      change (Orientation.signBasis (l_lift.orientationAt y) b0 : ℝ) = _
      rw [hsb, Units.val_mul, Int.cast_mul]
    rw [hgy, hsb']; ring
  rw [hprod]
  have hpos_one : (Orientation.signBasis (l_lift.orientationAt y) c0 : ℝ) *
      (l_lift.orientationAt y).volumeForm c0 = 1 := by
    rcases (l_lift.orientationAt y).eq_or_eq_neg_of_isEmpty with ho | ho
    · have hob : c0.orientation = l_lift.orientationAt y := by rw [c0.orientation_isEmpty, ho]
      rw [← hob, _root_.Orientation.signBasis_orientation, hob, ho, Orientation.volumeForm_zero_pos]
      simp
    · rw [ho, Orientation.signBasis_neg, Orientation.volumeForm_zero_neg,
        ← c0.orientation_isEmpty, _root_.Orientation.signBasis_orientation]
      simp
  rw [hpos_one, mul_one]

/-- Nonnegativity of `SmoothForm.hodgeL2Inner` in arbitrary dimension `m = k + l`. -/
theorem hodgeL2Inner_self_nonneg (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    0 ≤ hodgeL2Inner o hkl α α := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    have hsubE : Subsingleton E := Module.finrank_zero_iff.1 (by simpa using o.card_eq.symm)
    have hdiscM : DiscreteTopology M :=
      discreteTopology_iff_isOpen_singleton.2 fun x ↦ by
        have hsrc : (extChartAt I x).source = {x} := Set.ext fun y ↦
          ⟨fun hy ↦ (extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _),
            fun h ↦ h.symm ▸ mem_extChartAt_source x⟩
        exact hsrc ▸ isOpen_extChartAt_source x
    have _ : Finite M := Set.finite_univ_iff.1 isCompact_univ.finite_of_discrete
    let _ : Fintype M := Fintype.ofFinite M
    rw [hodgeL2Inner_self_eq_sum_dim_zero o α]
    exact Finset.sum_nonneg fun y _ ↦ alternatingFormInner_self_nonneg _
  · have _ : NeZero m := ⟨hm⟩
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val

/-- Positive-definiteness of `SmoothForm.hodgeL2Inner` in arbitrary dimension `m = k + l`:
`⟨α, α⟩_{L²} = 0 ↔ α = 0`. -/
theorem hodgeL2Inner_self_eq_zero_iff (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl α α = 0 ↔ α = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    have hsubE : Subsingleton E := Module.finrank_zero_iff.1 (by simpa using o.card_eq.symm)
    have hdiscM : DiscreteTopology M :=
      discreteTopology_iff_isOpen_singleton.2 fun x ↦ by
        have hsrc : (extChartAt I x).source = {x} := Set.ext fun y ↦
          ⟨fun hy ↦ (extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _),
            fun h ↦ h.symm ▸ mem_extChartAt_source x⟩
        exact hsrc ▸ isOpen_extChartAt_source x
    have _ : Finite M := Set.finite_univ_iff.1 isCompact_univ.finite_of_discrete
    let _ : Fintype M := Fintype.ofFinite M
    rw [hodgeL2Inner_self_eq_sum_dim_zero o α,
      Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ alternatingFormInner_self_nonneg _]
    refine ⟨fun h ↦ Subtype.ext <| funext fun y ↦
      alternatingFormInner_self_eq_zero.1 (h y (Finset.mem_univ y)),
      fun h y _ ↦ by rw [h]; exact alternatingFormInner_self_eq_zero.2 rfl⟩
  · have _ : NeZero m := ⟨hm⟩
    exact integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
      (by simp [compactlySupportedForms_eq_top])

/-- Strict positivity of `SmoothForm.hodgeL2Inner` on nonzero forms in arbitrary dimension
`m = k + l`. -/
theorem hodgeL2Inner_self_pos (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ≠ 0) :
    0 < hodgeL2Inner o hkl α α :=
  (hodgeL2Inner_self_nonneg o hkl α).lt_of_ne'
    ((hodgeL2Inner_self_eq_zero_iff o hkl α).not.mpr hα)

end SmoothForm

end CompactInner

section CompactBoundaryless

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation I M (Fin m))

/-- Every harmonic `k`-form on a compact Hausdorff boundaryless manifold is coclosed. -/
theorem harmonicForms_le_coclosedForms (hkl : k + l = m) :
    harmonicForms o hkl ≤ coclosedForms o hkl := by
  rcases k with _ | k'
  · exact le_top
  · exact fun _ hα ↦ codifferential_eq_zero_of_mem_harmonicForms o hkl hα

/-- Harmonic characterization: `α ∈ ℋ^k(M) ↔ α ∈ Z^k(M) ∧ α ∈ Z*_k(M)`. -/
theorem mem_harmonicForms_iff_closed_and_coclosed (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    α ∈ harmonicForms o hkl ↔ α ∈ closedForms I M k ∧ α ∈ coclosedForms o hkl := by
  rcases k with _ | k'
  · rw [coclosedForms_zero, harmonicForms_zero_eq_closedForms_harmonic o hkl]; simp
  · rw [mem_harmonicForms_add_one_iff o hkl α, mem_closedForms_iff_mextDerivₗ_eq_zero,
      mem_coclosedForms]

/-- Coclosed and exact `k`-forms intersect trivially (`Z*_k(M) ⊓ B^k(M) = ⊥`). -/
theorem disjoint_coclosedForms_exactForms (hkl : k + l = m) :
    Disjoint (coclosedForms o hkl) (exactForms I M k) := by
  rcases k with _ | k'
  · rw [exactForms_zero]; exact disjoint_bot_right
  · rw [Submodule.disjoint_def]
    exact fun _ hα hα' ↦ eq_zero_of_mem_exactForms_of_codifferential_eq_zero o hkl hα' hα

namespace SmoothForm

/-- Formal `L²`-adjointness of `d` and `d*`: `⟨d α, β⟩_{L²} = ⟨α, d* β⟩_{L²}`. -/
theorem hodgeL2Inner_mextDerivₗ_left (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ (k + 1)) :
    hodgeL2Inner o hkl (mextDerivₗ I k α) β = hodgeL2Inner o hkl' α (codifferential o hkl β) :=
  integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β
    (.inl (by simp [compactlySupportedForms_eq_top]))

/-- Formal `L²`-adjointness of `d*` and `d`: `⟨d* β, α⟩_{L²} = ⟨β, d α⟩_{L²}`. -/
theorem hodgeL2Inner_codifferential_left (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (β : SmoothForm I M ℝ (k + 1)) (α : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl' (codifferential o hkl β) α = hodgeL2Inner o hkl β (mextDerivₗ I k α) := by
  rw [hodgeL2Inner_comm, ← hodgeL2Inner_mextDerivₗ_left o hkl hkl' α β, hodgeL2Inner_comm]

/-- Formal `L²`-self-adjointness of the Hodge Laplacian: `⟨Δ α, β⟩_{L²} = ⟨α, Δ β⟩_{L²}`. -/
theorem hodgeL2Inner_hodgeLaplacian_left (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeLaplacian o hkl α) β =
      hodgeL2Inner o hkl α (hodgeLaplacian o hkl β) :=
  integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl α β
    (.inl (by simp [compactlySupportedForms_eq_top]))

/-- Nonnegativity of the Dirichlet energy: `0 ≤ ⟨Δ α, α⟩_{L²}`. -/
theorem hodgeL2Inner_hodgeLaplacian_self_nonneg (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    0 ≤ hodgeL2Inner o hkl (hodgeLaplacian o hkl α) α :=
  integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl (by simp [compactlySupportedForms_eq_top])

/-- Dirichlet energy vanishing criterion: `⟨Δ α, α⟩_{L²} = 0 ↔ α ∈ ℋ^k(M)`. -/
theorem hodgeL2Inner_hodgeLaplacian_self_eq_zero_iff (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeLaplacian o hkl α) α = 0 ↔ α ∈ harmonicForms o hkl := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [(mem_harmonicForms o hkl α).1 h, map_zero, LinearMap.zero_apply]⟩
  rcases k with _ | k' <;> rcases l with _ | l'
  · rw [mem_harmonicForms, hodgeLaplacian_zero_zero]
  · rw [hodgeLaplacian_zero_add_one o hkl (by omega),
      hodgeL2Inner_codifferential_left o (by omega) hkl, hodgeL2Inner_self_eq_zero_iff] at h
    exact (mem_harmonicForms_zero_iff o hkl α).2 h
  · rw [hodgeLaplacian_add_one_zero, hodgeL2Inner_mextDerivₗ_left o hkl (by omega),
      hodgeL2Inner_self_eq_zero_iff] at h
    rw [mem_harmonicForms, hodgeLaplacian_add_one_zero, h, map_zero]
  · have hkl' : k' + 1 + 1 + l' = m := by omega
    rw [hodgeLaplacian_add_one_add_one o hkl hkl', map_add, LinearMap.add_apply,
      hodgeL2Inner_codifferential_left o hkl' hkl, hodgeL2Inner_mextDerivₗ_left o hkl (by omega),
      add_eq_zero_iff_of_nonneg (hodgeL2Inner_self_nonneg o hkl' _)
        (hodgeL2Inner_self_nonneg o (by omega) _),
      hodgeL2Inner_self_eq_zero_iff, hodgeL2Inner_self_eq_zero_iff] at h
    exact (mem_harmonicForms_add_one_iff o hkl α).2 h

/-- Closed and coexact `k`-forms are `L²`-orthogonal (`Z^k ⊥ B*_k`). -/
theorem hodgeL2Inner_eq_zero_of_mem_closedForms_coexactForms (hkl : k + l = m)
    {α β : SmoothForm I M ℝ k} (hα : α ∈ closedForms I M k) (hβ : β ∈ coexactForms o hkl) :
    hodgeL2Inner o hkl α β = 0 := by
  rcases l with _ | l'
  · rw [coexactForms_zero, Submodule.mem_bot] at hβ; rw [hβ, map_zero]
  · obtain ⟨ψ, rfl⟩ := (mem_coexactForms_add_one o hkl β).1 hβ
    rw [← hodgeL2Inner_mextDerivₗ_left o (by omega : k + 1 + l' = m) hkl α ψ,
      (mem_closedForms_iff_mextDerivₗ_eq_zero I α).1 hα, map_zero, LinearMap.zero_apply]

/-- Exact and coclosed `k`-forms are `L²`-orthogonal (`B^k ⊥ Z*_k`). -/
theorem hodgeL2Inner_eq_zero_of_mem_exactForms_coclosedForms (hkl : k + l = m)
    {α β : SmoothForm I M ℝ k} (hα : α ∈ exactForms I M k) (hβ : β ∈ coclosedForms o hkl) :
    hodgeL2Inner o hkl α β = 0 := by
  rcases k with _ | k'
  · rw [exactForms_zero, Submodule.mem_bot] at hα; rw [hα, map_zero, LinearMap.zero_apply]
  · rw [exactForms_succ, LinearMap.mem_range] at hα; obtain ⟨ψ, rfl⟩ := hα
    rw [hodgeL2Inner_mextDerivₗ_left o hkl (by omega : k' + (l + 1) = m) ψ β,
      (mem_coclosedForms o hkl β).1 hβ, map_zero]

/-- Harmonic and exact `k`-forms are `L²`-orthogonal (`ℋ^k ⊥ B^k`). -/
theorem hodgeL2Inner_eq_zero_of_mem_harmonicForms_exactForms (hkl : k + l = m)
    {α β : SmoothForm I M ℝ k} (hα : α ∈ harmonicForms o hkl) (hβ : β ∈ exactForms I M k) :
    hodgeL2Inner o hkl α β = 0 := by
  rw [hodgeL2Inner_comm]
  exact hodgeL2Inner_eq_zero_of_mem_exactForms_coclosedForms o hkl hβ
    (harmonicForms_le_coclosedForms o hkl hα)

/-- Harmonic and coexact `k`-forms are `L²`-orthogonal (`ℋ^k ⊥ B*_k`). -/
theorem hodgeL2Inner_eq_zero_of_mem_harmonicForms_coexactForms (hkl : k + l = m)
    {α β : SmoothForm I M ℝ k} (hα : α ∈ harmonicForms o hkl) (hβ : β ∈ coexactForms o hkl) :
    hodgeL2Inner o hkl α β = 0 :=
  hodgeL2Inner_eq_zero_of_mem_closedForms_coexactForms o hkl
    (harmonicForms_le_closedForms o hkl hα) hβ

/-- Exact and coexact `k`-forms are `L²`-orthogonal (`B^k ⊥ B*_k`). -/
theorem hodgeL2Inner_eq_zero_of_mem_exactForms_coexactForms (hkl : k + l = m)
    {α β : SmoothForm I M ℝ k} (hα : α ∈ exactForms I M k) (hβ : β ∈ coexactForms o hkl) :
    hodgeL2Inner o hkl α β = 0 :=
  hodgeL2Inner_eq_zero_of_mem_closedForms_coexactForms o hkl (exactForms_le_closedForms I k hα) hβ

end SmoothForm

/-! ### 2. Under standard Lean axioms, canonical Hodge projectors from a Hodge splitting -/

open SmoothForm

section HodgeProjectors

/-- Under standard Lean axioms, linear addition map `(α, β, γ) ↦ α + β + γ` from `ℋ^k × B^k ×
B*_k` to `Ω^k`. -/
private def hodgeSumMapAux (hkl : k + l = m) :
    harmonicForms o hkl × exactForms I M k × coexactForms o hkl →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun p := p.1.val + p.2.1.val + p.2.2.val
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]

private theorem hodgeSumMapAux_injective (hkl : k + l = m) :
    Function.Injective (hodgeSumMapAux o hkl) := (injective_iff_map_eq_zero _).2 fun
  | ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩, hsum => by
    change α + β + γ = 0 at hsum
    have hγ0 : γ = 0 := Submodule.disjoint_def.1
      (disjoint_harmonicForms_sup_exactForms_coexactForms o hkl) γ
      (eq_neg_of_add_eq_zero_right hsum ▸ neg_mem (Submodule.add_mem_sup hα hβ)) hγ
    rw [hγ0, add_zero] at hsum
    have hα0 : α = 0 := Submodule.disjoint_def.1 (disjoint_harmonicForms_exactForms o hkl) α hα
      (eq_neg_of_add_eq_zero_left hsum ▸ neg_mem hβ)
    rw [hα0, zero_add] at hsum
    exact Prod.ext (Subtype.ext hα0) (Prod.ext (Subtype.ext hsum) (Subtype.ext hγ0))

omit [BoundarylessManifold I M] [T2Space M] in
private theorem hodgeL2Inner_proj_left_of_orth (hkl : k + l = m)
    (P Q : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k) (hsum : ∀ α, P α + Q α = α)
    (horth : ∀ α β, hodgeL2Inner o hkl (P α) (Q β) = 0) (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (P α) β = hodgeL2Inner o hkl α (P β) := by
  calc hodgeL2Inner o hkl (P α) β = hodgeL2Inner o hkl (P α) (P β + Q β) := by rw [hsum]
    _ = hodgeL2Inner o hkl (P α + Q α) (P β) := by
      rw [map_add, horth α β, add_zero, map_add, LinearMap.add_apply, hodgeL2Inner_comm o hkl (Q α),
        horth β α, add_zero]
    _ = hodgeL2Inner o hkl α (P β) := by rw [hsum]

variable (hkl : k + l = m)
  (hd : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
include hd

/-- standard Lean axioms `ℝ`-linear Hodge decomposition isomorphism
`ℋ^k(M) × B^k(M) × B*_k(M) ≃ₗ[ℝ] Ω^k(M)` induced by a splitting `ℋ^k ⊔ B^k ⊔ B*_k = ⊤`. -/
def hodgeDecompositionEquivOfSupEqTop :
    (harmonicForms o hkl × exactForms I M k × coexactForms o hkl) ≃ₗ[ℝ] SmoothForm I M ℝ k :=
  LinearEquiv.ofBijective (hodgeSumMapAux o hkl) ⟨hodgeSumMapAux_injective o hkl, fun η ↦ by
    rcases Submodule.mem_sup.1 (hd.symm ▸ Submodule.mem_top : η ∈ _) with ⟨u, hu, γ, hγ, rfl⟩
    rcases Submodule.mem_sup.1 hu with ⟨α, hα, β, hβ, rfl⟩
    exact ⟨(⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩), rfl⟩⟩

/-- Forward underlying-form formula for `hodgeDecompositionEquivOfSupEqTop`. -/
@[simp] theorem hodgeDecompositionEquivOfSupEqTop_apply
    (p : harmonicForms o hkl × exactForms I M k × coexactForms o hkl) :
    hodgeDecompositionEquivOfSupEqTop o hkl hd p = p.1.val + p.2.1.val + p.2.2.val := by rfl

/-- Under standard Lean axioms, closed-form splitting `Z^k(M) = ℋ^k(M) ⊔ B^k(M)` from `ℋ^k ⊔ B^k ⊔
B*_k = ⊤`. -/
theorem closedForms_eq_harmonicForms_sup_exactForms_of_sup_eq_top :
    closedForms I M k = harmonicForms o hkl ⊔ exactForms I M k := by
  have h := closedForms_inf_sup_coexactForms o hkl; rwa [hd, inf_top_eq] at h

/-- The canonical **harmonic projection** `H : Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `ℋ^k(M)`. -/
def hodgeHarmonicProj : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (harmonicForms o hkl).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
    (hodgeDecompositionEquivOfSupEqTop o hkl hd).symm.toLinearMap

/-- The canonical **exact projection** `P_ex : Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `B^k(M)`. -/
def hodgeExactProj : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (exactForms I M k).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    (hodgeDecompositionEquivOfSupEqTop o hkl hd).symm.toLinearMap

/-- The canonical **coexact projection** `P_coex : Ω^k(M) →ₗ[ℝ] Ω^k(M)` onto `B*_k(M)`. -/
def hodgeCoexactProj : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (coexactForms o hkl).subtype ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
    (hodgeDecompositionEquivOfSupEqTop o hkl hd).symm.toLinearMap

/-- Evaluation formula for `hodgeHarmonicProj`. -/
theorem hodgeHarmonicProj_apply (α : SmoothForm I M ℝ k) : hodgeHarmonicProj o hkl hd α =
    ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).1.val := by rfl

/-- Evaluation formula for `hodgeExactProj`. -/
theorem hodgeExactProj_apply (α : SmoothForm I M ℝ k) : hodgeExactProj o hkl hd α =
    ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).2.1.val := by rfl

/-- Evaluation formula for `hodgeCoexactProj`. -/
theorem hodgeCoexactProj_apply (α : SmoothForm I M ℝ k) : hodgeCoexactProj o hkl hd α =
    ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).2.2.val := by rfl

/-- Every smooth `k`-form decomposes as `H α + P_ex α + P_coex α = α`. -/
theorem hodgeHarmonicProj_add_exact_add_coexact (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd α + hodgeExactProj o hkl hd α + hodgeCoexactProj o hkl hd α = α := by
  exact (hodgeDecompositionEquivOfSupEqTop o hkl hd).apply_symm_apply α

/-- The image of `hodgeHarmonicProj` lies in `harmonicForms o hkl`. -/
theorem hodgeHarmonicProj_mem_harmonicForms (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd α ∈ harmonicForms o hkl :=
  ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).1.property

/-- The image of `hodgeExactProj` lies in `exactForms I M k`. -/
theorem hodgeExactProj_mem_exactForms (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd α ∈ exactForms I M k :=
  ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).2.1.property

/-- The image of `hodgeCoexactProj` lies in `coexactForms o hkl`. -/
theorem hodgeCoexactProj_mem_coexactForms (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd α ∈ coexactForms o hkl :=
  ((hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α).2.2.property

/-- The canonical projection `Ω^k(M) →ₗ[ℝ] B^k(M) ⊔ B*_k(M)` sending `α` to
`P_ex α + P_coex α = α - H α`. -/
def hodgeNonharmonicProj :
    SmoothForm I M ℝ k →ₗ[ℝ] ↥(exactForms I M k ⊔ coexactForms o hkl) :=
  LinearMap.codRestrict (exactForms I M k ⊔ coexactForms o hkl)
    (hodgeExactProj o hkl hd + hodgeCoexactProj o hkl hd) fun α ↦
    Submodule.add_mem_sup (hodgeExactProj_mem_exactForms o hkl hd α)
      (hodgeCoexactProj_mem_coexactForms o hkl hd α)

/-- Underlying-form formula for `hodgeNonharmonicProj`: `↑(P_⊥ α) = P_ex α + P_coex α`. -/
theorem coe_hodgeNonharmonicProj (α : SmoothForm I M ℝ k) :
    (hodgeNonharmonicProj o hkl hd α : SmoothForm I M ℝ k) =
      hodgeExactProj o hkl hd α + hodgeCoexactProj o hkl hd α := by rfl

private theorem hodgeProj_eq_of_decomp {α h μ ν : SmoothForm I M ℝ k}
    (hh : h ∈ harmonicForms o hkl) (hμ : μ ∈ exactForms I M k) (hν : ν ∈ coexactForms o hkl)
    (hsum : α = h + μ + ν) :
    hodgeHarmonicProj o hkl hd α = h ∧ hodgeExactProj o hkl hd α = μ ∧
      hodgeCoexactProj o hkl hd α = ν := by
  have hs : (hodgeDecompositionEquivOfSupEqTop o hkl hd).symm α = (⟨h, hh⟩, ⟨μ, hμ⟩, ⟨ν, hν⟩) :=
    (LinearEquiv.symm_apply_eq _).2 hsum
  simp only [hodgeHarmonicProj_apply, hodgeExactProj_apply, hodgeCoexactProj_apply, hs, and_self]

private theorem hodgeProj_of_harm {α : SmoothForm I M ℝ k} (h : α ∈ harmonicForms o hkl) :
    hodgeHarmonicProj o hkl hd α = α ∧ hodgeExactProj o hkl hd α = 0 ∧
      hodgeCoexactProj o hkl hd α = 0 :=
  hodgeProj_eq_of_decomp o hkl hd h (zero_mem _) (zero_mem _) (by rw [add_zero, add_zero])

private theorem hodgeProj_of_ex {α : SmoothForm I M ℝ k} (h : α ∈ exactForms I M k) :
    hodgeHarmonicProj o hkl hd α = 0 ∧ hodgeExactProj o hkl hd α = α ∧
      hodgeCoexactProj o hkl hd α = 0 :=
  hodgeProj_eq_of_decomp o hkl hd (zero_mem _) h (zero_mem _) (by rw [zero_add, add_zero])

private theorem hodgeProj_of_coex {α : SmoothForm I M ℝ k} (h : α ∈ coexactForms o hkl) :
    hodgeHarmonicProj o hkl hd α = 0 ∧ hodgeExactProj o hkl hd α = 0 ∧
      hodgeCoexactProj o hkl hd α = α :=
  hodgeProj_eq_of_decomp o hkl hd (zero_mem _) (zero_mem _) h (by rw [zero_add, zero_add])

/-- Idempotence of the harmonic projection: `H (H α) = H α`. -/
@[simp] theorem hodgeHarmonicProj_hodgeHarmonicProj (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd (hodgeHarmonicProj o hkl hd α) = hodgeHarmonicProj o hkl hd α :=
  (hodgeProj_of_harm o hkl hd (hodgeHarmonicProj_mem_harmonicForms o hkl hd α)).1

/-- Idempotence of the exact projection: `P_ex (P_ex α) = P_ex α`. -/
@[simp] theorem hodgeExactProj_hodgeExactProj (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd (hodgeExactProj o hkl hd α) = hodgeExactProj o hkl hd α :=
  (hodgeProj_of_ex o hkl hd (hodgeExactProj_mem_exactForms o hkl hd α)).2.1

/-- Idempotence of the coexact projection: `P_coex (P_coex α) = P_coex α`. -/
@[simp] theorem hodgeCoexactProj_hodgeCoexactProj (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd (hodgeCoexactProj o hkl hd α) = hodgeCoexactProj o hkl hd α :=
  (hodgeProj_of_coex o hkl hd (hodgeCoexactProj_mem_coexactForms o hkl hd α)).2.2

/-- Mutual annihilation `H (P_ex α) = 0`. -/
@[simp] theorem hodgeHarmonicProj_hodgeExactProj (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd (hodgeExactProj o hkl hd α) = 0 :=
  (hodgeProj_of_ex o hkl hd (hodgeExactProj_mem_exactForms o hkl hd α)).1

/-- Mutual annihilation `H (P_coex α) = 0`. -/
@[simp] theorem hodgeHarmonicProj_hodgeCoexactProj (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd (hodgeCoexactProj o hkl hd α) = 0 :=
  (hodgeProj_of_coex o hkl hd (hodgeCoexactProj_mem_coexactForms o hkl hd α)).1

/-- Mutual annihilation `P_ex (H α) = 0`. -/
@[simp] theorem hodgeExactProj_hodgeHarmonicProj (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd (hodgeHarmonicProj o hkl hd α) = 0 :=
  (hodgeProj_of_harm o hkl hd (hodgeHarmonicProj_mem_harmonicForms o hkl hd α)).2.1

/-- Mutual annihilation `P_ex (P_coex α) = 0`. -/
@[simp] theorem hodgeExactProj_hodgeCoexactProj (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd (hodgeCoexactProj o hkl hd α) = 0 :=
  (hodgeProj_of_coex o hkl hd (hodgeCoexactProj_mem_coexactForms o hkl hd α)).2.1

/-- Mutual annihilation `P_coex (H α) = 0`. -/
@[simp] theorem hodgeCoexactProj_hodgeHarmonicProj (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd (hodgeHarmonicProj o hkl hd α) = 0 :=
  (hodgeProj_of_harm o hkl hd (hodgeHarmonicProj_mem_harmonicForms o hkl hd α)).2.2

/-- Mutual annihilation `P_coex (P_ex α) = 0`. -/
@[simp] theorem hodgeCoexactProj_hodgeExactProj (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd (hodgeExactProj o hkl hd α) = 0 :=
  (hodgeProj_of_ex o hkl hd (hodgeExactProj_mem_exactForms o hkl hd α)).2.2

/-- Fixed-point characterization of `hodgeHarmonicProj`: `H α = α ↔ α ∈ ℋ^k(M)`. -/
theorem hodgeHarmonicProj_eq_self_iff (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl hd α = α ↔ α ∈ harmonicForms o hkl :=
  ⟨fun h ↦ h ▸ hodgeHarmonicProj_mem_harmonicForms o hkl hd α,
    fun h ↦ (hodgeProj_of_harm o hkl hd h).1⟩

/-- Fixed-point characterization of `hodgeExactProj`: `P_ex α = α ↔ α ∈ B^k(M)`. -/
theorem hodgeExactProj_eq_self_iff (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd α = α ↔ α ∈ exactForms I M k :=
  ⟨fun h ↦ h ▸ hodgeExactProj_mem_exactForms o hkl hd α, fun h ↦ (hodgeProj_of_ex o hkl hd h).2.1⟩

/-- Fixed-point characterization of `hodgeCoexactProj`: `P_coex α = α ↔ α ∈ B*_k(M)`. -/
theorem hodgeCoexactProj_eq_self_iff (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd α = α ↔ α ∈ coexactForms o hkl :=
  ⟨fun h ↦ h ▸ hodgeCoexactProj_mem_coexactForms o hkl hd α,
    fun h ↦ (hodgeProj_of_coex o hkl hd h).2.2⟩

/-- The range of `hodgeHarmonicProj` is `harmonicForms o hkl`. -/
@[simp] theorem range_hodgeHarmonicProj :
    LinearMap.range (hodgeHarmonicProj o hkl hd) = harmonicForms o hkl :=
  Submodule.ext fun α ↦ ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ hodgeHarmonicProj_mem_harmonicForms o hkl hd β,
    fun hα ↦ ⟨α, (hodgeHarmonicProj_eq_self_iff o hkl hd α).2 hα⟩⟩

/-- The range of `hodgeExactProj` is `exactForms I M k`. -/
@[simp] theorem range_hodgeExactProj :
    LinearMap.range (hodgeExactProj o hkl hd) = exactForms I M k :=
  Submodule.ext fun α ↦ ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ hodgeExactProj_mem_exactForms o hkl hd β,
    fun hα ↦ ⟨α, (hodgeExactProj_eq_self_iff o hkl hd α).2 hα⟩⟩

/-- The range of `hodgeCoexactProj` is `coexactForms o hkl`. -/
@[simp] theorem range_hodgeCoexactProj :
    LinearMap.range (hodgeCoexactProj o hkl hd) = coexactForms o hkl :=
  Submodule.ext fun α ↦ ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ hodgeCoexactProj_mem_coexactForms o hkl hd β,
    fun hα ↦ ⟨α, (hodgeCoexactProj_eq_self_iff o hkl hd α).2 hα⟩⟩

/-- The kernel of `hodgeHarmonicProj` is `B^k(M) ⊔ B*_k(M)`. -/
@[simp] theorem ker_hodgeHarmonicProj :
    LinearMap.ker (hodgeHarmonicProj o hkl hd) = exactForms I M k ⊔ coexactForms o hkl :=
  Submodule.ext fun α ↦ ⟨fun h0 ↦ by
    have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm; rw [h0, zero_add] at h
    exact h ▸ Submodule.add_mem_sup (hodgeExactProj_mem_exactForms o hkl hd α)
      (hodgeCoexactProj_mem_coexactForms o hkl hd α), fun hmem ↦ by
    rcases Submodule.mem_sup.1 hmem with ⟨μ, hμ, ν, hν, rfl⟩
    exact (hodgeProj_eq_of_decomp o hkl hd (zero_mem _) hμ hν (by rw [zero_add])).1⟩

/-- The kernel of `hodgeExactProj` is `ℋ^k(M) ⊔ B*_k(M)`. -/
@[simp] theorem ker_hodgeExactProj :
    LinearMap.ker (hodgeExactProj o hkl hd) = harmonicForms o hkl ⊔ coexactForms o hkl :=
  Submodule.ext fun α ↦ ⟨fun h0 ↦ by
    have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm; rw [h0, add_zero] at h
    exact h ▸ Submodule.add_mem_sup (hodgeHarmonicProj_mem_harmonicForms o hkl hd α)
      (hodgeCoexactProj_mem_coexactForms o hkl hd α), fun hmem ↦ by
    rcases Submodule.mem_sup.1 hmem with ⟨h, hh, ν, hν, rfl⟩
    exact (hodgeProj_eq_of_decomp o hkl hd hh (zero_mem _) hν (by rw [add_zero])).2.1⟩

/-- The kernel of `hodgeCoexactProj` is `ℋ^k(M) ⊔ B^k(M)`. -/
@[simp] theorem ker_hodgeCoexactProj :
    LinearMap.ker (hodgeCoexactProj o hkl hd) = harmonicForms o hkl ⊔ exactForms I M k :=
  Submodule.ext fun α ↦ ⟨fun h0 ↦ by
    have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm; rw [h0, add_zero] at h
    exact h ▸ Submodule.add_mem_sup (hodgeHarmonicProj_mem_harmonicForms o hkl hd α)
      (hodgeExactProj_mem_exactForms o hkl hd α), fun hmem ↦ by
    rcases Submodule.mem_sup.1 hmem with ⟨h, hh, μ, hμ, rfl⟩
    exact (hodgeProj_eq_of_decomp o hkl hd hh hμ (zero_mem _) (by rw [add_zero])).2.2⟩

/-- **Coclosed splitting**: `Z*_k(M) = ℋ^k(M) ⊔ B*_k(M)`. -/
theorem coclosedForms_eq_harmonicForms_sup_coexactForms :
    coclosedForms o hkl = harmonicForms o hkl ⊔ coexactForms o hkl :=
  le_antisymm (fun α hα ↦ ker_hodgeExactProj o hkl hd ▸ LinearMap.mem_ker.2 <|
    Submodule.disjoint_def.1 (disjoint_coclosedForms_exactForms o hkl) _
      ((show hodgeExactProj o hkl hd α =
          α - (hodgeHarmonicProj o hkl hd α + hodgeCoexactProj o hkl hd α) from
        eq_sub_of_add_eq (by
          (conv_rhs => rw [← hodgeHarmonicProj_add_exact_add_coexact o hkl hd α]); abel)) ▸
        sub_mem hα (add_mem
          (harmonicForms_le_coclosedForms o hkl (hodgeHarmonicProj_mem_harmonicForms o hkl hd α))
          (coexactForms_le_coclosedForms o hkl (hodgeCoexactProj_mem_coexactForms o hkl hd α))))
      (hodgeExactProj_mem_exactForms o hkl hd α))
    (sup_le (harmonicForms_le_coclosedForms o hkl) (coexactForms_le_coclosedForms o hkl))

/-- Coclosed and exact `k`-forms are complementary (`IsCompl Z*_k(M) B^k(M)`). -/
theorem isCompl_coclosedForms_exactForms : IsCompl (coclosedForms o hkl) (exactForms I M k) :=
  ⟨disjoint_coclosedForms_exactForms o hkl, codisjoint_iff.2 <| by
    rw [coclosedForms_eq_harmonicForms_sup_coexactForms o hkl hd]; rwa [sup_right_comm] at hd⟩

/-- Closedness criterion via `hodgeCoexactProj`: `P_coex α = 0 ↔ α ∈ Z^k(M)`. -/
theorem hodgeCoexactProj_eq_zero_iff_mem_closedForms (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl hd α = 0 ↔ α ∈ closedForms I M k := by
  rw [← LinearMap.mem_ker, ker_hodgeCoexactProj,
    ← closedForms_eq_harmonicForms_sup_exactForms_of_sup_eq_top o hkl hd]

/-- Every closed `k`-form decomposes as `α = H α + P_ex α`. -/
theorem eq_hodgeHarmonicProj_add_exactProj_of_mem_closedForms {α : SmoothForm I M ℝ k}
    (hα : α ∈ closedForms I M k) :
    α = hodgeHarmonicProj o hkl hd α + hodgeExactProj o hkl hd α := by
  have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm
  rwa [(hodgeCoexactProj_eq_zero_iff_mem_closedForms o hkl hd α).2 hα, add_zero] at h

/-- Coclosedness criterion via `hodgeExactProj`: `P_ex α = 0 ↔ α ∈ Z*_k(M)`. -/
theorem hodgeExactProj_eq_zero_iff_mem_coclosedForms (α : SmoothForm I M ℝ k) :
    hodgeExactProj o hkl hd α = 0 ↔ α ∈ coclosedForms o hkl := by
  rw [← LinearMap.mem_ker, ker_hodgeExactProj,
    ← coclosedForms_eq_harmonicForms_sup_coexactForms o hkl hd]

/-- Every coclosed `k`-form decomposes as `α = H α + P_coex α`. -/
theorem eq_hodgeHarmonicProj_add_coexactProj_of_mem_coclosedForms {α : SmoothForm I M ℝ k}
    (hα : α ∈ coclosedForms o hkl) :
    α = hodgeHarmonicProj o hkl hd α + hodgeCoexactProj o hkl hd α := by
  have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm
  rwa [(hodgeExactProj_eq_zero_iff_mem_coclosedForms o hkl hd α).2 hα, add_zero] at h

/-- When `ℋ^k(M) = ⊥`, the harmonic projection vanishes identically. -/
theorem hodgeHarmonicProj_eq_zero_of_harmonicForms_eq_bot (hbot : harmonicForms o hkl = ⊥) :
    hodgeHarmonicProj o hkl hd = 0 := LinearMap.ext fun α ↦
  (Submodule.mem_bot ℝ).1 (hbot ▸ hodgeHarmonicProj_mem_harmonicForms o hkl hd α)

/-- When `ℋ^k(M) = ⊥`, every `k`-form decomposes as `α = P_ex α + P_coex α`. -/
theorem eq_hodgeExactProj_add_coexactProj_of_harmonicForms_eq_bot (hbot : harmonicForms o hkl = ⊥)
    (α : SmoothForm I M ℝ k) : α = hodgeExactProj o hkl hd α + hodgeCoexactProj o hkl hd α := by
  have h := (hodgeHarmonicProj_add_exact_add_coexact o hkl hd α).symm
  rwa [hodgeHarmonicProj_eq_zero_of_harmonicForms_eq_bot o hkl hd hbot, LinearMap.zero_apply,
    zero_add] at h

/-- When `ℋ^k(M) = ⊥`, every closed `k`-form is exact (`Z^k(M) = B^k(M)`). -/
theorem closedForms_eq_exactForms_of_harmonicForms_eq_bot (hbot : harmonicForms o hkl = ⊥) :
    closedForms I M k = exactForms I M k := by
  rw [closedForms_eq_harmonicForms_sup_exactForms_of_sup_eq_top o hkl hd, hbot, bot_sup_eq]

/-- When `ℋ^k(M) = ⊥`, every coclosed `k`-form is coexact (`Z*_k(M) = B*_k(M)`). -/
theorem coclosedForms_eq_coexactForms_of_harmonicForms_eq_bot (hbot : harmonicForms o hkl = ⊥) :
    coclosedForms o hkl = coexactForms o hkl := by
  rw [coclosedForms_eq_harmonicForms_sup_coexactForms o hkl hd, hbot, bot_sup_eq]

/-- `L²`-self-adjointness of the harmonic projection `H`. -/
theorem hodgeL2Inner_hodgeHarmonicProj_left (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeHarmonicProj o hkl hd α) β =
      hodgeL2Inner o hkl α (hodgeHarmonicProj o hkl hd β) :=
  hodgeL2Inner_proj_left_of_orth o hkl _ (hodgeExactProj o hkl hd + hodgeCoexactProj o hkl hd)
    (fun _ ↦ by rw [LinearMap.add_apply, ← add_assoc, hodgeHarmonicProj_add_exact_add_coexact])
    (fun γ δ ↦ by
      have hh := hodgeHarmonicProj_mem_harmonicForms o hkl hd γ
      rw [LinearMap.add_apply, map_add, hodgeL2Inner_eq_zero_of_mem_harmonicForms_exactForms o hkl
        hh (hodgeExactProj_mem_exactForms o hkl hd δ),
        hodgeL2Inner_eq_zero_of_mem_harmonicForms_coexactForms o hkl hh
          (hodgeCoexactProj_mem_coexactForms o hkl hd δ), add_zero]) α β

/-- `L²`-self-adjointness of the exact projection `P_ex`. -/
theorem hodgeL2Inner_hodgeExactProj_left (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeExactProj o hkl hd α) β =
      hodgeL2Inner o hkl α (hodgeExactProj o hkl hd β) :=
  hodgeL2Inner_proj_left_of_orth o hkl _ (hodgeHarmonicProj o hkl hd + hodgeCoexactProj o hkl hd)
    (fun γ ↦ by
      rw [LinearMap.add_apply]
      (conv_rhs => rw [← hodgeHarmonicProj_add_exact_add_coexact o hkl hd γ]); abel)
    (fun γ δ ↦ hodgeL2Inner_eq_zero_of_mem_exactForms_coclosedForms o hkl
      (hodgeExactProj_mem_exactForms o hkl hd γ) (add_mem
        (harmonicForms_le_coclosedForms o hkl (hodgeHarmonicProj_mem_harmonicForms o hkl hd δ))
        (coexactForms_le_coclosedForms o hkl (hodgeCoexactProj_mem_coexactForms o hkl hd δ)))) α β

/-- `L²`-self-adjointness of the coexact projection `P_coex`. -/
theorem hodgeL2Inner_hodgeCoexactProj_left (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeCoexactProj o hkl hd α) β =
      hodgeL2Inner o hkl α (hodgeCoexactProj o hkl hd β) :=
  hodgeL2Inner_proj_left_of_orth o hkl _ (hodgeHarmonicProj o hkl hd + hodgeExactProj o hkl hd)
    (fun γ ↦ by
      rw [LinearMap.add_apply]
      (conv_rhs => rw [← hodgeHarmonicProj_add_exact_add_coexact o hkl hd γ]); abel)
    (fun γ δ ↦ (hodgeL2Inner_comm o hkl _ _).trans <|
      hodgeL2Inner_eq_zero_of_mem_closedForms_coexactForms o hkl (add_mem
        (harmonicForms_le_closedForms o hkl (hodgeHarmonicProj_mem_harmonicForms o hkl hd δ))
        (exactForms_le_closedForms I k (hodgeExactProj_mem_exactForms o hkl hd δ)))
        (hodgeCoexactProj_mem_coexactForms o hkl hd γ)) α β

/-- **Pythagorean `L²`-energy decomposition** of any smooth `k`-form via its Hodge projections. -/
theorem hodgeL2Inner_self_eq_sum_hodgeProj (α : SmoothForm I M ℝ k) : hodgeL2Inner o hkl α α =
    hodgeL2Inner o hkl (hodgeHarmonicProj o hkl hd α) (hodgeHarmonicProj o hkl hd α) +
      hodgeL2Inner o hkl (hodgeExactProj o hkl hd α) (hodgeExactProj o hkl hd α) +
      hodgeL2Inner o hkl (hodgeCoexactProj o hkl hd α) (hodgeCoexactProj o hkl hd α) := by
  have hh := hodgeHarmonicProj_mem_harmonicForms o hkl hd α
  have he := hodgeExactProj_mem_exactForms o hkl hd α
  have hc := hodgeCoexactProj_mem_coexactForms o hkl hd α
  conv_lhs => rw [← hodgeHarmonicProj_add_exact_add_coexact o hkl hd α]
  simp only [map_add, LinearMap.add_apply,
    hodgeL2Inner_eq_zero_of_mem_harmonicForms_exactForms o hkl hh he,
    hodgeL2Inner_eq_zero_of_mem_harmonicForms_coexactForms o hkl hh hc,
    hodgeL2Inner_eq_zero_of_mem_exactForms_coexactForms o hkl he hc,
    hodgeL2Inner_comm o hkl (hodgeExactProj o hkl hd α),
    hodgeL2Inner_comm o hkl (hodgeCoexactProj o hkl hd α), add_zero, zero_add]

end HodgeProjectors

/-! ### 3. Under standard Lean axioms, cross-degree intertwining, Hodge Green's operator, and
potential formulas -/

section HodgeGreenOperator

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
private theorem range_hodgeLaplacian_le_exactForms_sup_coexactForms_aux (hkl : k + l = m) :
    LinearMap.range (hodgeLaplacian o hkl) ≤ exactForms I M k ⊔ coexactForms o hkl := by
  rintro _ ⟨α, rfl⟩; rcases k with _ | k' <;> rcases l with _ | l'
  · rw [hodgeLaplacian_zero_zero]; exact zero_mem _
  · rw [hodgeLaplacian_zero_add_one o hkl (by omega)]
    exact Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩)
  · rw [hodgeLaplacian_add_one_zero]
    exact Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩)
  · rw [hodgeLaplacian_add_one_add_one o hkl (by omega)]
    exact add_mem (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩))
      (Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩))

private theorem disjoint_harmonicForms_exactForms_sup_coexactForms_aux (hkl : k + l = m) :
    Disjoint (harmonicForms o hkl) (exactForms I M k ⊔ coexactForms o hkl) :=
  Submodule.disjoint_def.2 fun α hα hα' ↦ by
    rcases Submodule.mem_sup.1 hα' with ⟨β, hβ, γ, hγ, hsum⟩
    have hγ0 := Submodule.disjoint_def.1 (disjoint_harmonicForms_sup_exactForms_coexactForms o hkl)
      γ ((show α - β = γ by rw [← hsum]; abel) ▸ sub_mem (Submodule.mem_sup_left hα)
        (Submodule.mem_sup_right hβ)) hγ
    rw [hγ0, add_zero] at hsum
    exact Submodule.disjoint_def.1 (disjoint_harmonicForms_exactForms o hkl) α hα (hsum ▸ hβ)

variable (hd : ∀ {p q : ℕ} (hpq : p + q = m),
  harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤)
include hd

private theorem hodgeStar_hodgeProj_aux (hkl : k + l = m) (hlk : l + k = m)
    (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hlk (hd hlk) (hodgeStar o hkl α) =
        hodgeStar o hkl (hodgeHarmonicProj o hkl (hd hkl) α) ∧
      hodgeExactProj o hlk (hd hlk) (hodgeStar o hkl α) =
        hodgeStar o hkl (hodgeCoexactProj o hkl (hd hkl) α) ∧
      hodgeCoexactProj o hlk (hd hlk) (hodgeStar o hkl α) =
        hodgeStar o hkl (hodgeExactProj o hkl (hd hkl) α) :=
  hodgeProj_eq_of_decomp o hlk (hd hlk)
    ((hodgeStar_mem_harmonicForms_iff o hkl hlk _).2
      (hodgeHarmonicProj_mem_harmonicForms o hkl _ α))
    (map_hodgeStar_coexactForms o hkl ▸ Submodule.mem_map_of_mem
      (hodgeCoexactProj_mem_coexactForms o hkl (hd hkl) α))
    (map_hodgeStar_exactForms o hkl hlk ▸ Submodule.mem_map_of_mem
      (hodgeExactProj_mem_exactForms o hkl (hd hkl) α)) <| by
    have h := congrArg (hodgeStar o hkl)
      (hodgeHarmonicProj_add_exact_add_coexact o hkl (hd hkl) α).symm
    rw [map_add, map_add] at h
    rw [h, add_assoc, add_comm (hodgeStar o hkl (hodgeExactProj o hkl (hd hkl) α)), ← add_assoc]

/-- The Hodge star commutes with the harmonic projection: `⋆_o (H α) = H (⋆_o α)`. -/
theorem hodgeStar_hodgeHarmonicProj (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl (hodgeHarmonicProj o hkl (hd hkl) α) =
      hodgeHarmonicProj o hlk (hd hlk) (hodgeStar o hkl α) :=
  (hodgeStar_hodgeProj_aux o hd hkl hlk α).1.symm

/-- The Hodge star maps the exact projection to the coexact projection. -/
theorem hodgeStar_hodgeExactProj (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl (hodgeExactProj o hkl (hd hkl) α) =
      hodgeCoexactProj o hlk (hd hlk) (hodgeStar o hkl α) :=
  (hodgeStar_hodgeProj_aux o hd hkl hlk α).2.2.symm

/-- The Hodge star maps the coexact projection to the exact projection. -/
theorem hodgeStar_hodgeCoexactProj (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl (hodgeCoexactProj o hkl (hd hkl) α) =
      hodgeExactProj o hlk (hd hlk) (hodgeStar o hkl α) :=
  (hodgeStar_hodgeProj_aux o hd hkl hlk α).2.1.symm

private theorem exactForms_le_range_hodgeLaplacian_of_hodge (hkl : k + l = m) :
    exactForms I M k ≤ LinearMap.range (hodgeLaplacian o hkl) := by
  rcases k with _ | k'
  · rw [exactForms_zero]; exact bot_le
  · intro η hη; rw [exactForms_succ, LinearMap.mem_range] at hη; obtain ⟨α, rfl⟩ := hη
    have hkl' : k' + (l + 1) = m := by omega
    obtain ⟨⟨⟨h, hh⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩, rfl⟩ :=
      (hodgeDecompositionEquivOfSupEqTop o hkl' (hd hkl')).surjective α
    obtain ⟨ψ, rfl⟩ := (mem_coexactForms_add_one o hkl' γ).1 hγ
    obtain ⟨⟨⟨h', hh'⟩, ⟨β', hβ'⟩, ⟨γ', hγ'⟩⟩, rfl⟩ :=
      (hodgeDecompositionEquivOfSupEqTop o hkl (hd hkl)).surjective ψ
    refine ⟨β', ?_⟩
    simp only [hodgeDecompositionEquivOfSupEqTop_apply, map_add,
      (mem_closedForms_iff_mextDerivₗ_eq_zero I h).1 (harmonicForms_le_closedForms o hkl' hh),
      (mem_closedForms_iff_mextDerivₗ_eq_zero I β).1 (exactForms_le_closedForms I k' hβ),
      codifferential_eq_zero_of_mem_harmonicForms o hkl hh',
      codifferential_eq_zero_of_mem_coexactForms o hkl hγ', zero_add, add_zero]
    rcases l with _ | l'
    · rw [hodgeLaplacian_add_one_zero]
    · rw [hodgeLaplacian_add_one_add_one o hkl (by omega), (mem_closedForms_iff_mextDerivₗ_eq_zero
        I β').1 (exactForms_le_closedForms I (k' + 1) hβ'), map_zero, zero_add]

/-- standard Lean axioms **image of the Hodge Laplacian**: `im Δ = B^k(M) ⊔ B*_k(M)` under a
Hodge splitting in all degrees. -/
theorem range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge (hkl : k + l = m) :
    LinearMap.range (hodgeLaplacian o hkl) = exactForms I M k ⊔ coexactForms o hkl :=
  le_antisymm (range_hodgeLaplacian_le_exactForms_sup_coexactForms_aux o hkl)
    (sup_le (exactForms_le_range_hodgeLaplacian_of_hodge o hd hkl) fun η hη ↦ by
      have hlk : l + k = m := by omega
      rcases Submodule.mem_map.1 (map_hodgeStar_exactForms o hlk hkl ▸ hη) with ⟨φ, hφ, rfl⟩
      obtain ⟨ψ, rfl⟩ := exactForms_le_range_hodgeLaplacian_of_hodge o hd hlk hφ
      exact ⟨hodgeStar o hlk ψ, (hodgeStar_hodgeLaplacian o hlk hkl ψ).symm⟩)

/-- standard Lean axioms **Fredholm alternative**: `Ω^k(M) = ker Δ ⊕ im Δ` under a Hodge
splitting in all
degrees. -/
theorem isCompl_harmonicForms_range_hodgeLaplacian_of_hodge (hkl : k + l = m) :
    IsCompl (harmonicForms o hkl) (LinearMap.range (hodgeLaplacian o hkl)) :=
  range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge o hd hkl ▸
    ⟨disjoint_harmonicForms_exactForms_sup_coexactForms_aux o hkl,
      codisjoint_iff.2 (by rw [← sup_assoc]; exact hd hkl)⟩

private theorem hodgeLaplacian_nonharmonicProj (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeLaplacian o hkl (hodgeNonharmonicProj o hkl (hd hkl) α) = hodgeLaplacian o hkl α := by
  have heq : (hodgeNonharmonicProj o hkl (hd hkl) α : SmoothForm I M ℝ k) =
      α - hodgeHarmonicProj o hkl (hd hkl) α := eq_sub_of_add_eq' <| by
    rw [coe_hodgeNonharmonicProj, ← add_assoc]
    exact hodgeHarmonicProj_add_exact_add_coexact o hkl _ α
  rw [heq, map_sub, (mem_harmonicForms o hkl _).1 (hodgeHarmonicProj_mem_harmonicForms o hkl _ α),
    sub_zero]

/-- The Hodge Laplacian restricted to `im Δ = B^k(M) ⊔ B*_k(M)` is an `ℝ`-linear automorphism. -/
def hodgeLaplacianRangeEquiv (hkl : k + l = m) :
    ↥(exactForms I M k ⊔ coexactForms o hkl) ≃ₗ[ℝ] ↥(exactForms I M k ⊔ coexactForms o hkl) :=
  LinearEquiv.ofBijective ((hodgeLaplacian o hkl).restrict fun _ _ ↦
    range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge o hd hkl ▸
      LinearMap.mem_range_self _ _)
    ⟨fun ⟨α, hα⟩ ⟨β, hβ⟩ h ↦ Subtype.ext <| sub_eq_zero.1 <| Submodule.disjoint_def.1
      (disjoint_harmonicForms_exactForms_sup_coexactForms_aux o hkl) (α - β)
      ((mem_harmonicForms o hkl (α - β)).2 <| by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h)
      (Submodule.sub_mem _ hα hβ), fun ⟨η, hη⟩ ↦ by
      obtain ⟨φ, hφ⟩ := LinearMap.mem_range.1
        (range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge o hd hkl ▸ hη)
      exact ⟨hodgeNonharmonicProj o hkl (hd hkl) φ, Subtype.ext <|
        (hodgeLaplacian_nonharmonicProj o hd hkl φ).trans hφ⟩⟩

/-- Underlying-form formula for `hodgeLaplacianRangeEquiv`. -/
@[simp] theorem coe_hodgeLaplacianRangeEquiv (hkl : k + l = m)
    (α : ↥(exactForms I M k ⊔ coexactForms o hkl)) :
    (hodgeLaplacianRangeEquiv o hd hkl α : SmoothForm I M ℝ k) = hodgeLaplacian o hkl α.val := by
        rfl

/-- The canonical **Hodge Green's operator** `G : Ω^k(M) →ₗ[ℝ] Ω^k(M)`, vanishing on `ℋ^k(M)` and
inverting `Δ` on `im Δ = B^k(M) ⊔ B*_k(M)`. -/
def hodgeGreenOperator (hkl : k + l = m) : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  (exactForms I M k ⊔ coexactForms o hkl).subtype ∘ₗ
    (hodgeLaplacianRangeEquiv o hd hkl).symm.toLinearMap ∘ₗ hodgeNonharmonicProj o hkl (hd hkl)

/-- The image of `hodgeGreenOperator` lies in `B^k(M) ⊔ B*_k(M)`. -/
theorem hodgeGreenOperator_mem_exactForms_sup_coexactForms (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeGreenOperator o hd hkl α ∈ exactForms I M k ⊔ coexactForms o hkl :=
  ((hodgeLaplacianRangeEquiv o hd hkl).symm (hodgeNonharmonicProj o hkl (hd hkl) α)).property

/-- `hodgeGreenOperator` vanishes on every harmonic `k`-form. -/
theorem hodgeGreenOperator_of_mem_harmonicForms (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ harmonicForms o hkl) : hodgeGreenOperator o hd hkl α = 0 := by
  have h := hodgeProj_of_harm o hkl (hd hkl) hα
  have h0 : hodgeNonharmonicProj o hkl (hd hkl) α = 0 :=
    Subtype.ext (by rw [coe_hodgeNonharmonicProj, h.2.1, h.2.2, add_zero]; rfl)
  simp only [hodgeGreenOperator, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap,
    h0, LinearEquiv.map_zero, ZeroMemClass.coe_zero]

/-- The harmonic projection annihilates the range of `G`: `H (G α) = 0`. -/
@[simp] theorem hodgeHarmonicProj_hodgeGreenOperator (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeHarmonicProj o hkl (hd hkl) (hodgeGreenOperator o hd hkl α) = 0 :=
  LinearMap.mem_ker.1 <| ker_hodgeHarmonicProj o hkl (hd hkl) ▸
    hodgeGreenOperator_mem_exactForms_sup_coexactForms o hd hkl α

/-- `G` annihilates harmonic projections: `G (H α) = 0`. -/
@[simp] theorem hodgeGreenOperator_hodgeHarmonicProj (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeGreenOperator o hd hkl (hodgeHarmonicProj o hkl (hd hkl) α) = 0 :=
  hodgeGreenOperator_of_mem_harmonicForms o hd hkl (hodgeHarmonicProj_mem_harmonicForms o hkl _ α)

/-- Fundamental Green's identity: `Δ (G α) = P_ex α + P_coex α`. -/
theorem hodgeLaplacian_hodgeGreenOperator (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeLaplacian o hkl (hodgeGreenOperator o hd hkl α) =
      hodgeExactProj o hkl (hd hkl) α + hodgeCoexactProj o hkl (hd hkl) α :=
  congrArg Subtype.val
    ((hodgeLaplacianRangeEquiv o hd hkl).apply_symm_apply (hodgeNonharmonicProj o hkl (hd hkl) α))

/-- Fundamental Green's decomposition: `Δ (G α) + H α = α`. -/
theorem hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeLaplacian o hkl (hodgeGreenOperator o hd hkl α) + hodgeHarmonicProj o hkl (hd hkl) α =
      α := by
  rw [hodgeLaplacian_hodgeGreenOperator, add_comm, ← add_assoc,
    hodgeHarmonicProj_add_exact_add_coexact]

/-- Left inverse Green's identity: `G (Δ α) = P_ex α + P_coex α`. -/
theorem hodgeGreenOperator_hodgeLaplacian (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeGreenOperator o hd hkl (hodgeLaplacian o hkl α) =
      hodgeExactProj o hkl (hd hkl) α + hodgeCoexactProj o hkl (hd hkl) α := by
  have hto : hodgeNonharmonicProj o hkl (hd hkl) (hodgeLaplacian o hkl α) =
      hodgeLaplacianRangeEquiv o hd hkl (hodgeNonharmonicProj o hkl (hd hkl) α) := Subtype.ext <| by
    have h1 := hodgeHarmonicProj_add_exact_add_coexact o hkl (hd hkl) (hodgeLaplacian o hkl α)
    rw [show hodgeHarmonicProj o hkl (hd hkl) (hodgeLaplacian o hkl α) = 0 from
      (LinearMap.mem_ker.1 <| ker_hodgeHarmonicProj o hkl (hd hkl) ▸
        range_hodgeLaplacian_eq_exactForms_sup_coexactForms_of_hodge o hd hkl ▸
          LinearMap.mem_range_self _ _), zero_add] at h1
    rw [coe_hodgeNonharmonicProj, coe_hodgeLaplacianRangeEquiv, h1,
      hodgeLaplacian_nonharmonicProj o hd hkl α]
  simp only [hodgeGreenOperator, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap,
    hto, LinearEquiv.symm_apply_apply, coe_hodgeNonharmonicProj]

/-- Left Green's decomposition: `G (Δ α) + H α = α`. -/
theorem hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) :
    hodgeGreenOperator o hd hkl (hodgeLaplacian o hkl α) + hodgeHarmonicProj o hkl (hd hkl) α =
      α := by
  rw [hodgeGreenOperator_hodgeLaplacian, add_comm, ← add_assoc,
    hodgeHarmonicProj_add_exact_add_coexact]

/-- `G` commutes with the Hodge Laplacian: `G (Δ α) = Δ (G α)`. -/
theorem hodgeGreenOperator_hodgeLaplacian_eq_hodgeLaplacian_hodgeGreenOperator
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeGreenOperator o hd hkl (hodgeLaplacian o hkl α) =
      hodgeLaplacian o hkl (hodgeGreenOperator o hd hkl α) := by
  rw [hodgeGreenOperator_hodgeLaplacian, hodgeLaplacian_hodgeGreenOperator]

/-- **Uniqueness of the Hodge Green's operator**: any linear map `T` with `H ∘ T = 0` and
`Δ ∘ T + H = id` equals `hodgeGreenOperator o hd hkl`. -/
theorem hodgeGreenOperator_unique (hkl : k + l = m)
    (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k)
    (hHT : ∀ α, hodgeHarmonicProj o hkl (hd hkl) (T α) = 0)
    (hΔT : ∀ α, hodgeLaplacian o hkl (T α) + hodgeHarmonicProj o hkl (hd hkl) α = α) :
    T = hodgeGreenOperator o hd hkl := LinearMap.ext fun α ↦ by
  have h1 := hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj o hd hkl (T α)
  have h2 := congrArg (hodgeGreenOperator o hd hkl) (hΔT α)
  rw [hHT α, add_zero] at h1; rw [map_add, hodgeGreenOperator_hodgeHarmonicProj, add_zero] at h2
  exact h1.symm.trans h2

/-- The kernel of `hodgeGreenOperator` is `harmonicForms o hkl`. -/
@[simp] theorem ker_hodgeGreenOperator (hkl : k + l = m) :
    LinearMap.ker (hodgeGreenOperator o hd hkl) = harmonicForms o hkl :=
  Submodule.ext fun α ↦ ⟨fun h0 ↦ by
    have h := hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd hkl α
    rw [h0, map_zero, zero_add] at h; exact (hodgeHarmonicProj_eq_self_iff o hkl (hd hkl) α).1 h,
    hodgeGreenOperator_of_mem_harmonicForms o hd hkl⟩

/-- The range of `hodgeGreenOperator` is `B^k(M) ⊔ B*_k(M)`. -/
@[simp] theorem range_hodgeGreenOperator (hkl : k + l = m) :
    LinearMap.range (hodgeGreenOperator o hd hkl) = exactForms I M k ⊔ coexactForms o hkl :=
  Submodule.ext fun α ↦
    ⟨fun ⟨β, hβ⟩ ↦ hβ ▸ hodgeGreenOperator_mem_exactForms_sup_coexactForms o hd hkl β,
     fun hα ↦ ⟨hodgeLaplacian o hkl α, by
      have h := hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj o hd hkl α
      have h0 : hodgeHarmonicProj o hkl (hd hkl) α = 0 :=
        LinearMap.mem_ker.1 (ker_hodgeHarmonicProj o hkl (hd hkl) ▸ hα)
      rwa [h0, add_zero] at h⟩⟩

private theorem hodgeL2Inner_hodgeGreenOperator_eq_hodgeLaplacian (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k) : hodgeL2Inner o hkl (hodgeGreenOperator o hd hkl α) β =
      hodgeL2Inner o hkl (hodgeLaplacian o hkl (hodgeGreenOperator o hd hkl α))
        (hodgeGreenOperator o hd hkl β) := by
  conv_lhs => rw [← hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd hkl β]
  rw [map_add, ← hodgeL2Inner_hodgeHarmonicProj_left o hkl (hd hkl),
    hodgeHarmonicProj_hodgeGreenOperator, map_zero, LinearMap.zero_apply, add_zero,
    hodgeL2Inner_hodgeLaplacian_left]

/-- `L²`-self-adjointness of `G`: `⟨G α, β⟩_{L²} = ⟨α, G β⟩_{L²}`. -/
theorem hodgeGreenOperator_selfAdjoint (hkl : k + l = m) (α β : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeGreenOperator o hd hkl α) β =
      hodgeL2Inner o hkl α (hodgeGreenOperator o hd hkl β) := by
  rw [hodgeL2Inner_hodgeGreenOperator_eq_hodgeLaplacian o hd hkl α β, hodgeL2Inner_comm,
    ← hodgeL2Inner_hodgeLaplacian_left,
    ← hodgeL2Inner_hodgeGreenOperator_eq_hodgeLaplacian o hd hkl β α, hodgeL2Inner_comm]

/-- `L²`-nonnegativity of `G`: `0 ≤ ⟨G α, α⟩_{L²}`. -/
theorem hodgeGreenOperator_nonneg (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    0 ≤ hodgeL2Inner o hkl (hodgeGreenOperator o hd hkl α) α :=
  (hodgeL2Inner_hodgeGreenOperator_eq_hodgeLaplacian o hd hkl α α) ▸
    hodgeL2Inner_hodgeLaplacian_self_nonneg o hkl (hodgeGreenOperator o hd hkl α)

/-- Vanishing criterion for `⟨G α, α⟩_{L²}`: `⟨G α, α⟩_{L²} = 0 ↔ α ∈ ℋ^k(M)`. -/
theorem hodgeGreenOperator_inner_eq_zero_iff (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    hodgeL2Inner o hkl (hodgeGreenOperator o hd hkl α) α = 0 ↔ α ∈ harmonicForms o hkl := by
  rw [hodgeL2Inner_hodgeGreenOperator_eq_hodgeLaplacian,
    hodgeL2Inner_hodgeLaplacian_self_eq_zero_iff]
  exact ⟨fun hG ↦ ker_hodgeGreenOperator o hd hkl ▸ LinearMap.mem_ker.2 (Submodule.disjoint_def.1
    (disjoint_harmonicForms_exactForms_sup_coexactForms_aux o hkl) _ hG
    (hodgeGreenOperator_mem_exactForms_sup_coexactForms o hd hkl α)), fun hα ↦ by
    rw [hodgeGreenOperator_of_mem_harmonicForms o hd hkl hα]; exact zero_mem _⟩

private theorem comm_hodgeGreenOperator_of_comm_hodgeLaplacian {k₁ l₁ k₂ l₂ : ℕ}
    (hkl₁ : k₁ + l₁ = m) (hkl₂ : k₂ + l₂ = m) (L : SmoothForm I M ℝ k₁ →ₗ[ℝ] SmoothForm I M ℝ k₂)
    (hΔ : ∀ α, L (hodgeLaplacian o hkl₁ α) = hodgeLaplacian o hkl₂ (L α))
    (hHL : ∀ α, hodgeHarmonicProj o hkl₂ (hd hkl₂) (L (hodgeGreenOperator o hd hkl₁ α)) = 0)
    (hLH : ∀ α, hodgeGreenOperator o hd hkl₂ (L (hodgeHarmonicProj o hkl₁ (hd hkl₁) α)) = 0)
    (α : SmoothForm I M ℝ k₁) : L (hodgeGreenOperator o hd hkl₁ α) =
      hodgeGreenOperator o hd hkl₂ (L α) := by
  have h1 := congrArg (hodgeGreenOperator o hd hkl₂ ∘ L)
    (hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd hkl₁ α)
  simp only [Function.comp_apply, map_add, hΔ, hLH, add_zero] at h1
  have h2 := hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj o hd hkl₂
    (L (hodgeGreenOperator o hd hkl₁ α))
  rw [hHL, add_zero] at h2; exact h2.symm.trans h1

/-- `G` commutes with the Hodge star: `⋆_o (G α) = G (⋆_o α)`. -/
theorem hodgeStar_hodgeGreenOperator (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    hodgeStar o hkl (hodgeGreenOperator o hd hkl α) =
      hodgeGreenOperator o hd hlk (hodgeStar o hkl α) :=
  comm_hodgeGreenOperator_of_comm_hodgeLaplacian o hd hkl hlk (hodgeStar o hkl)
    (hodgeStar_hodgeLaplacian o hkl hlk)
    (fun _ ↦ by rw [← hodgeStar_hodgeHarmonicProj o hd hkl hlk,
      hodgeHarmonicProj_hodgeGreenOperator, map_zero])
    (fun _ ↦ by
      rw [hodgeStar_hodgeHarmonicProj o hd hkl hlk, hodgeGreenOperator_hodgeHarmonicProj]) α

/-- `G` commutes with the exterior derivative: `d (G α) = G (d α)`. -/
theorem mextDerivₗ_hodgeGreenOperator (hkl : k + (l + 1) = m) (hkl' : k + 1 + l = m)
    (α : SmoothForm I M ℝ k) : mextDerivₗ I k (hodgeGreenOperator o hd hkl α) =
      hodgeGreenOperator o hd hkl' (mextDerivₗ I k α) :=
  comm_hodgeGreenOperator_of_comm_hodgeLaplacian o hd hkl hkl' (mextDerivₗ I k)
    (fun β ↦ (hodgeLaplacian_mextDerivₗ o hkl' hkl β).symm)
    (fun _ ↦ LinearMap.mem_ker.1 <| ker_hodgeHarmonicProj o hkl' (hd hkl') ▸
      Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩))
    (fun γ ↦ by rw [(mem_closedForms_iff_mextDerivₗ_eq_zero I _).1
      (harmonicForms_le_closedForms o hkl (hodgeHarmonicProj_mem_harmonicForms o hkl _ γ)),
      map_zero]) α

/-- `G` commutes with the codifferential: `d* (G α) = G (d* α)`. -/
theorem codifferential_hodgeGreenOperator (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : SmoothForm I M ℝ (k + 1)) : codifferential o hkl (hodgeGreenOperator o hd hkl α) =
      hodgeGreenOperator o hd hkl' (codifferential o hkl α) :=
  comm_hodgeGreenOperator_of_comm_hodgeLaplacian o hd hkl hkl' (codifferential o hkl)
    (fun β ↦ (hodgeLaplacian_codifferential o hkl hkl' β).symm)
    (fun _ ↦ LinearMap.mem_ker.1 <| ker_hodgeHarmonicProj o hkl' (hd hkl') ▸
      Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl' _).2 ⟨_, rfl⟩))
    (fun γ ↦ by rw [codifferential_eq_zero_of_mem_harmonicForms o hkl
      (hodgeHarmonicProj_mem_harmonicForms o hkl _ γ), map_zero]) α

/-- Explicit exact-component potential formula: `P_ex α = d (d* (G α))`. -/
theorem hodgeExactProj_eq_mextDerivₗ_codifferential_hodgeGreenOperator
    (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) :
    hodgeExactProj o hkl (hd hkl) α =
      mextDerivₗ I k (codifferential o hkl (hodgeGreenOperator o hd hkl α)) := by
  have h := (hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd hkl α).symm
  have hh := hodgeHarmonicProj_mem_harmonicForms o hkl (hd hkl) α
  rcases l with _ | l'
  · rw [hodgeLaplacian_add_one_zero] at h
    exact (hodgeProj_eq_of_decomp o hkl _ hh (by rw [exactForms_succ]; exact ⟨_, rfl⟩)
      (zero_mem _) (h.trans (by abel))).2.1
  · rw [hodgeLaplacian_add_one_add_one o hkl (by omega)] at h
    exact (hodgeProj_eq_of_decomp o hkl _ hh (by rw [exactForms_succ]; exact ⟨_, rfl⟩)
      ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩) (h.trans (by abel))).2.1

/-- Explicit coexact-component potential formula: `P_coex α = d* (d (G α))`. -/
theorem hodgeCoexactProj_eq_codifferential_mextDerivₗ_hodgeGreenOperator
    (hkl : k + (l + 1) = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℝ k) :
    hodgeCoexactProj o hkl (hd hkl) α =
      codifferential o hkl' (mextDerivₗ I k (hodgeGreenOperator o hd hkl α)) := by
  have h := (hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd hkl α).symm
  have hh := hodgeHarmonicProj_mem_harmonicForms o hkl (hd hkl) α
  rcases k with _ | k'
  · rw [hodgeLaplacian_zero_add_one o hkl hkl'] at h
    exact (hodgeProj_eq_of_decomp o hkl _ hh (zero_mem _)
      ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩) (h.trans (by abel))).2.2
  · rw [hodgeLaplacian_add_one_add_one o hkl hkl'] at h
    exact (hodgeProj_eq_of_decomp o hkl _ hh
      (by rw [exactForms_succ]; exact ⟨codifferential o hkl (hodgeGreenOperator o hd hkl α), rfl⟩)
      ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩) (h.trans (by abel))).2.2

/-- Commuted exact-component potential formula: `P_ex α = d (G (d* α))`. -/
theorem hodgeExactProj_eq_mextDerivₗ_hodgeGreenOperator_codifferential (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (α : SmoothForm I M ℝ (k + 1)) : hodgeExactProj o hkl (hd hkl) α =
      mextDerivₗ I k (hodgeGreenOperator o hd hkl' (codifferential o hkl α)) := by
  rw [hodgeExactProj_eq_mextDerivₗ_codifferential_hodgeGreenOperator o hd hkl α,
    codifferential_hodgeGreenOperator o hd hkl hkl' α]

/-- Commuted coexact-component potential formula: `P_coex α = d* (G (d α))`. -/
theorem hodgeCoexactProj_eq_codifferential_hodgeGreenOperator_mextDerivₗ (hkl : k + (l + 1) = m)
    (hkl' : k + 1 + l = m) (α : SmoothForm I M ℝ k) : hodgeCoexactProj o hkl (hd hkl) α =
      codifferential o hkl' (hodgeGreenOperator o hd hkl' (mextDerivₗ I k α)) := by
  rw [hodgeCoexactProj_eq_codifferential_mextDerivₗ_hodgeGreenOperator o hd hkl hkl' α,
    mextDerivₗ_hodgeGreenOperator o hd hkl hkl' α]

end HodgeGreenOperator

/-! #### Compact boundaryless instantiation (`@[megatheorem_corollary]`) -/

/-- **Canonical Hodge projectors and Hodge Green's operator on a compact Hausdorff boundaryless
oriented Riemannian manifold**: existence and uniqueness of degree-indexed `H`, `P_ex`, `P_coex`,
and `G` satisfying all projector identities (`H + P_ex + P_coex = id`, idempotence, mutual
annihilation, `range`/`ker`, coclosed splitting `Z*_p = ℋ^p ⊔ B*_p`, `IsCompl Z*_p B^p`,
closed/coclosed and `ℋ^p = ⊥` reductions, `L²`-self-adjointness, Pythagorean energy,
`⋆`-intertwining) and all Hodge Green's operator identities (`H ∘ G = 0`, `G ∘ H = 0`,
`Δ ∘ G + H = id`, `G ∘ Δ + H = id`, `G ∘ Δ = Δ ∘ G`, uniqueness, `ker G = ℋ^p`,
`range G = B^p ⊔ B*_p`, `L²`-self-adjointness/nonnegativity/vanishing, commutation with
`⋆`, `d`, `d*`, and all four explicit Hodge potential formulas). -/
theorem hodgeProjectors_and_greenOperator_of_compact :
    ∃ H P_ex P_coex G : ∀ {p q : ℕ}, p + q = m → (SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ p),
      (∀ {p q} (hpq : p + q = m) (α : SmoothForm I M ℝ p),
        H hpq α + P_ex hpq α + P_coex hpq α = α ∧ H hpq α ∈ harmonicForms o hpq ∧
          P_ex hpq α ∈ exactForms I M p ∧ P_coex hpq α ∈ coexactForms o hpq ∧
          H hpq (H hpq α) = H hpq α ∧ P_ex hpq (P_ex hpq α) = P_ex hpq α ∧
          P_coex hpq (P_coex hpq α) = P_coex hpq α ∧ H hpq (P_ex hpq α) = 0 ∧
          H hpq (P_coex hpq α) = 0 ∧ P_ex hpq (H hpq α) = 0 ∧ P_ex hpq (P_coex hpq α) = 0 ∧
          P_coex hpq (H hpq α) = 0 ∧ P_coex hpq (P_ex hpq α) = 0 ∧
          H hpq (G hpq α) = 0 ∧ G hpq (H hpq α) = 0 ∧ hodgeLaplacian o hpq (G hpq α) + H hpq α = α ∧
          G hpq (hodgeLaplacian o hpq α) + H hpq α = α ∧
          G hpq (hodgeLaplacian o hpq α) = hodgeLaplacian o hpq (G hpq α)) ∧
      (∀ {p q} (hpq : p + q = m),
        LinearMap.range (H hpq) = harmonicForms o hpq ∧
          LinearMap.range (P_ex hpq) = exactForms I M p ∧
          LinearMap.range (P_coex hpq) = coexactForms o hpq ∧
          LinearMap.ker (H hpq) = exactForms I M p ⊔ coexactForms o hpq ∧
          LinearMap.ker (P_ex hpq) = harmonicForms o hpq ⊔ coexactForms o hpq ∧
          LinearMap.ker (P_coex hpq) = harmonicForms o hpq ⊔ exactForms I M p ∧
          coclosedForms o hpq = harmonicForms o hpq ⊔ coexactForms o hpq ∧
          IsCompl (coclosedForms o hpq) (exactForms I M p) ∧
          LinearMap.ker (G hpq) = harmonicForms o hpq ∧
          LinearMap.range (G hpq) = exactForms I M p ⊔ coexactForms o hpq) ∧
      (∀ {p q} (hpq : p + q = m) (α : SmoothForm I M ℝ p),
        (P_coex hpq α = 0 ↔ α ∈ closedForms I M p) ∧
          (α ∈ closedForms I M p → α = H hpq α + P_ex hpq α) ∧
          (P_ex hpq α = 0 ↔ α ∈ coclosedForms o hpq) ∧
          (α ∈ coclosedForms o hpq → α = H hpq α + P_coex hpq α)) ∧
      (∀ {p q} (hpq : p + q = m), harmonicForms o hpq = ⊥ →
        H hpq = 0 ∧ (∀ α, α = P_ex hpq α + P_coex hpq α) ∧
          closedForms I M p = exactForms I M p ∧ coclosedForms o hpq = coexactForms o hpq) ∧
      (∀ {p q} (hpq : p + q = m) (T : SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ p),
        (∀ α, H hpq (T α) = 0) → (∀ α, hodgeLaplacian o hpq (T α) + H hpq α = α) → T = G hpq) ∧
      (∀ {p q} (hpq : p + q = m) (α β : SmoothForm I M ℝ p),
        hodgeL2Inner o hpq (H hpq α) β = hodgeL2Inner o hpq α (H hpq β) ∧
          hodgeL2Inner o hpq (P_ex hpq α) β = hodgeL2Inner o hpq α (P_ex hpq β) ∧
          hodgeL2Inner o hpq (P_coex hpq α) β = hodgeL2Inner o hpq α (P_coex hpq β) ∧
          hodgeL2Inner o hpq α α = hodgeL2Inner o hpq (H hpq α) (H hpq α) +
            hodgeL2Inner o hpq (P_ex hpq α) (P_ex hpq α) +
            hodgeL2Inner o hpq (P_coex hpq α) (P_coex hpq α) ∧
          hodgeL2Inner o hpq (G hpq α) β = hodgeL2Inner o hpq α (G hpq β) ∧
          0 ≤ hodgeL2Inner o hpq (G hpq α) α ∧
          (hodgeL2Inner o hpq (G hpq α) α = 0 ↔ α ∈ harmonicForms o hpq)) ∧
      (∀ {p q} (hpq : p + q = m) (hqp : q + p = m) (α : SmoothForm I M ℝ p),
        hodgeStar o hpq (H hpq α) = H hqp (hodgeStar o hpq α) ∧
          hodgeStar o hpq (P_ex hpq α) = P_coex hqp (hodgeStar o hpq α) ∧
          hodgeStar o hpq (P_coex hpq α) = P_ex hqp (hodgeStar o hpq α) ∧
          hodgeStar o hpq (G hpq α) = G hqp (hodgeStar o hpq α)) ∧
      (∀ {p q} (hpq : p + (q + 1) = m) (hpq' : p + 1 + q = m) (α : SmoothForm I M ℝ p),
        mextDerivₗ I p (G hpq α) = G hpq' (mextDerivₗ I p α) ∧
          P_coex hpq α = codifferential o hpq' (mextDerivₗ I p (G hpq α)) ∧
          P_coex hpq α = codifferential o hpq' (G hpq' (mextDerivₗ I p α))) ∧
      (∀ {p q} (hpq : p + 1 + q = m) (hpq' : p + (q + 1) = m) (α : SmoothForm I M ℝ (p + 1)),
        codifferential o hpq (G hpq α) = G hpq' (codifferential o hpq α) ∧
          P_ex hpq α = mextDerivₗ I p (codifferential o hpq (G hpq α)) ∧
          P_ex hpq α = mextDerivₗ I p (G hpq' (codifferential o hpq α))) :=
  (fun (hd : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤) ↦
    ⟨fun h ↦ hodgeHarmonicProj o h (hd h), fun h ↦ hodgeExactProj o h (hd h),
     fun h ↦ hodgeCoexactProj o h (hd h), fun h ↦ hodgeGreenOperator o hd h,
     fun h α ↦ ⟨hodgeHarmonicProj_add_exact_add_coexact o h _ α,
       hodgeHarmonicProj_mem_harmonicForms o h _ α, hodgeExactProj_mem_exactForms o h _ α,
       hodgeCoexactProj_mem_coexactForms o h _ α, hodgeHarmonicProj_hodgeHarmonicProj o h _ α,
       hodgeExactProj_hodgeExactProj o h _ α, hodgeCoexactProj_hodgeCoexactProj o h _ α,
       hodgeHarmonicProj_hodgeExactProj o h _ α, hodgeHarmonicProj_hodgeCoexactProj o h _ α,
       hodgeExactProj_hodgeHarmonicProj o h _ α, hodgeExactProj_hodgeCoexactProj o h _ α,
       hodgeCoexactProj_hodgeHarmonicProj o h _ α, hodgeCoexactProj_hodgeExactProj o h _ α,
       hodgeHarmonicProj_hodgeGreenOperator o hd h α, hodgeGreenOperator_hodgeHarmonicProj o hd h α,
       hodgeLaplacian_hodgeGreenOperator_add_hodgeHarmonicProj o hd h α,
       hodgeGreenOperator_hodgeLaplacian_add_hodgeHarmonicProj o hd h α,
       hodgeGreenOperator_hodgeLaplacian_eq_hodgeLaplacian_hodgeGreenOperator o hd h α⟩,
     fun h ↦ ⟨range_hodgeHarmonicProj o h _, range_hodgeExactProj o h _,
       range_hodgeCoexactProj o h _, ker_hodgeHarmonicProj o h _, ker_hodgeExactProj o h _,
       ker_hodgeCoexactProj o h _, coclosedForms_eq_harmonicForms_sup_coexactForms o h (hd h),
       isCompl_coclosedForms_exactForms o h (hd h), ker_hodgeGreenOperator o hd h,
       range_hodgeGreenOperator o hd h⟩,
     fun h α ↦ ⟨hodgeCoexactProj_eq_zero_iff_mem_closedForms o h _ α,
       eq_hodgeHarmonicProj_add_exactProj_of_mem_closedForms o h _,
       hodgeExactProj_eq_zero_iff_mem_coclosedForms o h _ α,
       eq_hodgeHarmonicProj_add_coexactProj_of_mem_coclosedForms o h _⟩,
     fun h hb ↦ ⟨hodgeHarmonicProj_eq_zero_of_harmonicForms_eq_bot o h _ hb,
       eq_hodgeExactProj_add_coexactProj_of_harmonicForms_eq_bot o h _ hb,
       closedForms_eq_exactForms_of_harmonicForms_eq_bot o h (hd h) hb,
       coclosedForms_eq_coexactForms_of_harmonicForms_eq_bot o h (hd h) hb⟩,
     fun h ↦ hodgeGreenOperator_unique o hd h,
     fun h α β ↦ ⟨hodgeL2Inner_hodgeHarmonicProj_left o h _ α β,
       hodgeL2Inner_hodgeExactProj_left o h _ α β, hodgeL2Inner_hodgeCoexactProj_left o h _ α β,
       hodgeL2Inner_self_eq_sum_hodgeProj o h _ α, hodgeGreenOperator_selfAdjoint o hd h α β,
       hodgeGreenOperator_nonneg o hd h α, hodgeGreenOperator_inner_eq_zero_iff o hd h α⟩,
     fun h h' α ↦ ⟨hodgeStar_hodgeHarmonicProj o hd h h' α, hodgeStar_hodgeExactProj o hd h h' α,
       hodgeStar_hodgeCoexactProj o hd h h' α, hodgeStar_hodgeGreenOperator o hd h h' α⟩,
     fun h h' α ↦ ⟨mextDerivₗ_hodgeGreenOperator o hd h h' α,
       hodgeCoexactProj_eq_codifferential_mextDerivₗ_hodgeGreenOperator o hd h h' α,
       hodgeCoexactProj_eq_codifferential_hodgeGreenOperator_mextDerivₗ o hd h h' α⟩,
     fun h h' α ↦ ⟨codifferential_hodgeGreenOperator o hd h h' α,
       hodgeExactProj_eq_mextDerivₗ_codifferential_hodgeGreenOperator o hd h α,
       hodgeExactProj_eq_mextDerivₗ_hodgeGreenOperator_codifferential o hd h h' α⟩⟩)
    (fun hpq ↦ hodgeDecomposition_sup_eq_top o hpq)

end CompactBoundaryless

end GeneralManifold

/-! ### 4. standard Lean axioms `Circle` witness (`S¹ ⊆ ℂ`, `m = 1`) -/

section CircleWitness

attribute [local instance] finrank_real_complex_fact'

/-- Round Riemannian bundle on `Circle = Metric.sphere (0 : ℂ) 1`. -/
local instance instRiemannianBundleCircleHodgeGreen :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instRiemannianBundleSphere (E := ℂ) (n := 1)

/-- Analytic smoothness of the round Riemannian bundle on `Circle`. -/
local instance instIsContMDiffRiemannianBundleCircleHodgeGreen :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)

/-- standard Lean axioms `Circle` witness: strict `L²`-positivity of `vol_{S¹}`. -/
theorem hodgeL2Inner_circleVolumeForm_self_pos :
    0 < SmoothForm.hodgeL2Inner circleOrientation (Nat.add_zero 1)
      (SmoothForm.riemannianVolumeForm circleOrientation)
      (SmoothForm.riemannianVolumeForm circleOrientation) :=
  SmoothForm.hodgeL2Inner_self_pos circleOrientation (Nat.add_zero 1) circleVolumeForm_ne_zero

/-- standard Lean axioms `Circle` witness: strict `L²`-positivity of the constant `1` `0`-form.
-/
theorem hodgeL2Inner_circleConstOneForm_self_pos :
    0 < SmoothForm.hodgeL2Inner circleOrientation (Nat.zero_add 1)
      circleConstOneForm circleConstOneForm :=
  SmoothForm.hodgeL2Inner_self_pos circleOrientation (Nat.zero_add 1) circleConstOneForm_ne_zero

/-- standard Lean axioms `Circle` witness: `vol_{S¹}` is `L²`-orthogonal to `d(Re|_{S¹})`. -/
theorem hodgeL2Inner_circleVolumeForm_circleExactOneForm_eq_zero :
    SmoothForm.hodgeL2Inner circleOrientation (Nat.add_zero 1)
      (SmoothForm.riemannianVolumeForm circleOrientation) circleExactOneForm = 0 :=
  SmoothForm.hodgeL2Inner_eq_zero_of_mem_harmonicForms_exactForms circleOrientation
    (Nat.add_zero 1) circleVolumeForm_mem_harmonicForms circleExactOneForm_mem_exactForms

/-- standard Lean axioms `Circle` witness: `vol_{S¹}` is coclosed. -/
theorem circleVolumeForm_mem_coclosedForms :
    SmoothForm.riemannianVolumeForm circleOrientation ∈
      coclosedForms circleOrientation (Nat.add_zero 1) :=
  harmonicForms_le_coclosedForms circleOrientation (Nat.add_zero 1)
    circleVolumeForm_mem_harmonicForms

/-- standard Lean axioms `Circle` witness: the nonzero exact `1`-form `d(Re|_{S¹})` is not
coclosed. -/
theorem circleExactOneForm_notMem_coclosedForms :
    circleExactOneForm ∉ coclosedForms circleOrientation (Nat.add_zero 1) := fun h ↦
  circleExactOneForm_ne_zero
    (Submodule.disjoint_def.1 (disjoint_coclosedForms_exactForms circleOrientation (Nat.add_zero 1))
      circleExactOneForm h circleExactOneForm_mem_exactForms)

end CircleWitness

end TauCeti
