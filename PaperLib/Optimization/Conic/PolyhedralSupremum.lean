/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.IdealSupremum

/-!
# Polyhedral Dual-Independent Suprema, 2D Cone Classification, and Orthant Formulas

This module characterizes and constructs ideal-point suprema across three concrete
finite-dimensional regimes, together with sharpness and counterexample constructions demonstrating
necessity of the structural hypotheses. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Polyhedral cones with linearly independent dual generators**: `ProperCone.halfspaceCone`,
   bipolarity `ProperCone.eq_halfspaceCone_of_innerDual_eq_hull`, surjective analysis and
   continuous linear right inverses `ProperCone.surjective_inner_of_linearIndependent`,
   `ProperCone.exists_continuousLinearRightInverse_of_linearIndependent`, and explicit static and
   dynamic $L^1$ ideal-point suprema
   (`PointedCone.isVectorSup_rightInverse_sup_of_innerDual_eq_hull`,
   `PointedCone.exists_isVectorSup_of_innerDual_eq_hull`,
   `MeasureTheory.exists_lpIsVectorSup_rightInverse_of_innerDual_eq_hull`,
   `MeasureTheory.exists_lpIsVectorSup_of_innerDual_eq_hull`,
   `MeasureTheory.iInter_lpMeasCone_add_eq_of_innerDual_eq_hull`).
2. **Complete classification of 2D solid closed convex cones**:
   `ProperCone.fin2_isSolid_classification` and `ProperCone.fin2_isSolid_cases_pairwise_disjoint`
   (proving every solid proper cone in a 2D real inner product space is uniquely `⊤`, a closed
   halfspace, or an intersection of two linearly independent halfspaces) and unconditional
   bi-objective existence (`ProperCone.fin2_exists_vsup`, `MeasureTheory.fin2_exists_lpVsup`).
3. **Componentwise orthant suprema and $1$-Lipschitz stability**: `PointedCone.orthantVsup`,
   `MeasureTheory.lpOrthantVsup`, uniqueness (`PointedCone.isVectorSup_nonnegOrthant_iff`,
   `MeasureTheory.lpIsVectorSup_nonnegOrthant_iff`), and sharp constant-`1` stability
   (`PointedCone.norm_orthantVsup_sub_orthantVsup_le`,
   `MeasureTheory.norm_lpOrthantVsup_sub_lpOrthantVsup_le`).
4. **Non-existence and non-uniqueness witnesses**: the regular 8-ray polyhedral cone in `ℝ³`
   with empty supremum set (`ProperCone.eightRayCone`, `ProperCone.eightRayCone_isRegular`,
   `PointedCone.eightRayCone_no_vsup_witness`) and the planar halfspace non-uniqueness witness
   (`PointedCone.planarHalfspace_nonunique_vsup_witness`).

## Main definitions

* `ProperCone.halfspaceCone`: polyhedral halfspace intersection cone `{z | ∀ i, 0 ≤ ⟪b i, z⟫_ℝ}`.
* `PointedCone.orthantVsup`: coordinatewise ideal-point supremum in `EuclideanSpace ℝ ι`.
* `MeasureTheory.lpOrthantVsup`: dynamic $L^1$ coordinatewise ideal-point supremum.
* `ProperCone.eightRayGenerators`, `ProperCone.eightRayCone`: regular 8-ray cone in `ℝ³`.

## Main results

* `ProperCone.innerDual_hull_eq_halfspaceCone`,
  `ProperCone.eq_halfspaceCone_of_innerDual_eq_hull`,
  `ProperCone.surjective_inner_of_linearIndependent`,
  `ProperCone.exists_continuousLinearRightInverse_of_linearIndependent`.
* `PointedCone.isVectorSup_rightInverse_sup_of_innerDual_eq_hull`,
  `PointedCone.exists_isVectorSup_of_innerDual_eq_hull`,
  `PointedCone.iInter_add_eq_of_innerDual_eq_hull`,
  `MeasureTheory.exists_lpIsVectorSup_rightInverse_of_innerDual_eq_hull`,
  `MeasureTheory.exists_lpIsVectorSup_of_innerDual_eq_hull`,
  `MeasureTheory.iInter_lpMeasCone_add_eq_of_innerDual_eq_hull`.
* `ProperCone.fin2_isSolid_classification`, `ProperCone.fin2_isSolid_cases_pairwise_disjoint`,
  `ProperCone.fin2_exists_vsup`, `MeasureTheory.fin2_exists_lpVsup`.
* `PointedCone.isVectorSup_nonnegOrthant_iff`,
  `PointedCone.norm_orthantVsup_sub_orthantVsup_le`,
  `MeasureTheory.lpIsVectorSup_nonnegOrthant_iff`,
  `MeasureTheory.norm_lpOrthantVsup_sub_lpOrthantVsup_le`.
* `ProperCone.eightRayCone_isRegular`, `PointedCone.eightRayCone_no_vsup_witness`,
  `PointedCone.planarHalfspace_nonunique_vsup_witness`.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
* Igor Cialenco, Gabriela Kováčová, *Vector-valued robust stochastic control*, arXiv:2407.00266
  (2024) (source licensed under CC BY 4.0).

## Tags

polyhedral cone, dual independence, ideal-point supremum, orthant supremum, Lipschitz stability
-/

public section

open scoped Pointwise InnerProductSpace RealInnerProductSpace ENNReal NNReal

section FinsetSupMeas
open MeasureTheory

private lemma finset_sup'_insert_empty {Θ : Type*} [DecidableEq Θ] {a : Θ} {f : Θ → ℝ}
    (hs : (insert a (∅ : Finset Θ)).Nonempty) :
    (insert a (∅ : Finset Θ)).sup' hs f = f a := by
  simp

private lemma stronglyMeasurable_finset_sup' {Ω Θ : Type*} {m : MeasurableSpace Ω}
    {s : Finset Θ} (hs : s.Nonempty) {f : Θ → Ω → ℝ}
    (hf : ∀ θ, StronglyMeasurable[m] (f θ)) :
    StronglyMeasurable[m] (fun ω ↦ s.sup' hs (fun θ ↦ f θ ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s _ ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | hs'
    · simpa [finset_sup'_insert_empty hs] using hf a
    · have hfun : (fun ω ↦ (insert a s).sup' hs fun θ ↦ f θ ω) =
          fun ω ↦ max (f a ω) (s.sup' hs' fun θ ↦ f θ ω) :=
        funext fun ω ↦ Finset.sup'_insert hs' _
      rw [hfun]
      exact (continuous_max : Continuous (fun p : ℝ × ℝ ↦ max p.1 p.2)).comp_stronglyMeasurable
        ((hf a).prodMk (ih hs'))

private lemma aestronglyMeasurable_finset_sup' {Ω Θ : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset Θ} (hs : s.Nonempty) {f : Θ → Ω → ℝ}
    (hf : ∀ θ, AEStronglyMeasurable (f θ) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun θ ↦ f θ ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s _ ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | hs'
    · simpa [finset_sup'_insert_empty hs] using hf a
    · have hfun : (fun ω ↦ (insert a s).sup' hs fun θ ↦ f θ ω) =
          fun ω ↦ max (f a ω) (s.sup' hs' fun θ ↦ f θ ω) :=
        funext fun ω ↦ Finset.sup'_insert hs' _
      rw [hfun]
      exact (continuous_max : Continuous (fun p : ℝ × ℝ ↦ max p.1 p.2)).comp_aestronglyMeasurable
        ((hf a).prodMk (ih hs'))

end FinsetSupMeas

/-! ### Polyhedral cones with linearly independent dual generators -/

section PolyhedralDualIndep

namespace ProperCone
variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polyhedral halfspace intersection cone `{z : E | ∀ i, 0 ≤ ⟪b i, z⟫_ℝ}` generated by normal
vectors `b : κ → E`. -/
@[expose]
def halfspaceCone (b : κ → E) : ProperCone ℝ E where
  carrier := {z | ∀ i, 0 ≤ ⟪b i, z⟫_ℝ}
  add_mem' ha hb i := by rw [inner_add_right]; exact add_nonneg (ha i) (hb i)
  zero_mem' i := by rw [inner_zero_right]
  smul_mem' c {z} ha i := by
    change 0 ≤ ⟪b i, (c : ℝ) • z⟫_ℝ
    rw [inner_smul_right]
    exact mul_nonneg c.val_nonneg (ha i)
  isClosed' := by
    rw [show {z : E | ∀ i, 0 ≤ ⟪b i, z⟫_ℝ} = ⋂ i, {z : E | 0 ≤ ⟪b i, z⟫_ℝ} by ext z; simp]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage (Continuous.inner continuous_const continuous_id :
        Continuous fun z : E ↦ ⟪b i, z⟫_ℝ)

/-- Definitional carrier equality for `ProperCone.halfspaceCone`. -/
lemma halfspaceCone_def (b : κ → E) :
    (halfspaceCone b : Set E) = {z | ∀ i, 0 ≤ ⟪b i, z⟫_ℝ} := rfl

/-- Membership characterization for `ProperCone.halfspaceCone`. -/
@[simp, grind =]
lemma mem_halfspaceCone_iff {b : κ → E} {z : E} :
    z ∈ halfspaceCone b ↔ ∀ i, 0 ≤ ⟪b i, z⟫_ℝ := .rfl

/-- The inner dual of `PointedCone.hull ℝ (Set.range b)` is `ProperCone.halfspaceCone b`. -/
theorem innerDual_hull_eq_halfspaceCone [CompleteSpace E] [Finite κ] (b : κ → E) :
    ProperCone.innerDual (PointedCone.hull ℝ (Set.range b) : Set E) = halfspaceCone b := by
  classical
  let _ := Fintype.ofFinite κ
  ext z
  simp only [mem_innerDual, SetLike.mem_coe, mem_halfspaceCone_iff]
  refine ⟨fun hz i ↦ hz (PointedCone.subset_hull (Set.mem_range_self i)), fun hz y hy ↦ ?_⟩
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  change 0 ≤ ⟪∑ i, (c i : ℝ) • b i, z⟫_ℝ
  rw [sum_inner]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [real_inner_smul_left]; exact mul_nonneg (c i).val_nonneg (hz i)

/-- If `(ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b)`, then
`K = ProperCone.halfspaceCone b`. -/
theorem eq_halfspaceCone_of_innerDual_eq_hull [CompleteSpace E] [Finite κ]
    {K : ProperCone ℝ E} {b : κ → E}
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b)) :
    K = halfspaceCone b := by
  rw [← K.innerDual_innerDual, hdual, innerDual_hull_eq_halfspaceCone]

/-- Any finite linearly independent family `b : κ → E` admits a continuous linear right inverse
`R : (κ → ℝ) →L[ℝ] E` satisfying `⟪b i, R α⟫_ℝ = α i` for every `i : κ`. -/
theorem exists_continuousLinearRightInverse_of_linearIndependent [FiniteDimensional ℝ E]
    [Finite κ] {b : κ → E} (hb : LinearIndependent ℝ b) :
    ∃ R : (κ → ℝ) →L[ℝ] E, ∀ α i, ⟪b i, R α⟫_ℝ = α i := by
  classical
  let _ := Fintype.ofFinite κ
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range b)
  let B : Module.Basis κ ℝ W := Module.Basis.span hb
  let dualMap : (κ → ℝ) →ₗ[ℝ] E :=
    { toFun := fun α ↦ ((InnerProductSpace.toDual ℝ W).symm
        (LinearMap.toContinuousLinearMap (B.constr ℝ α : W →ₗ[ℝ] ℝ)) : E)
      map_add' := fun α β ↦ by simp only [map_add, Submodule.coe_add]
      map_smul' := fun r α ↦ by
        simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply] }
  refine ⟨dualMap.toContinuousLinearMap, fun α i ↦ ?_⟩
  change ⟪b i, dualMap α⟫_ℝ = α i
  let biW : W := ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hBi : B i = biW := Module.Basis.span_apply hb i
  rw [real_inner_comm]
  change ⟪((InnerProductSpace.toDual ℝ W).symm
      (LinearMap.toContinuousLinearMap (B.constr ℝ α : W →ₗ[ℝ] ℝ))), biW⟫_ℝ = α i
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap', ← hBi,
    Module.Basis.constr_basis]

/-- Any finite linearly independent family `b : κ → E` induces a surjective analysis map
`fun z i ↦ ⟪b i, z⟫_ℝ : E → (κ → ℝ)`. -/
theorem surjective_inner_of_linearIndependent [FiniteDimensional ℝ E] [Finite κ]
    {b : κ → E} (hb : LinearIndependent ℝ b) :
    Function.Surjective (fun z : E ↦ fun i : κ ↦ ⟪b i, z⟫_ℝ) := by
  obtain ⟨R, hR⟩ := exists_continuousLinearRightInverse_of_linearIndependent hb
  exact fun α ↦ ⟨R α, funext (hR α)⟩

end ProperCone

namespace PointedCone
variable {E κ Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Explicit static ideal-point supremum via a right inverse `R : (κ → ℝ) → E` satisfying
`⟪b i, R α⟫_ℝ = α i` whenever `ProperCone.innerDual (K : Set E) = hull ℝ (range b)`. -/
theorem isVectorSup_rightInverse_sup_of_innerDual_eq_hull [Finite κ] [Fintype Θ] [Nonempty Θ]
    {K : ProperCone ℝ E} {b : κ → E}
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    {R : (κ → ℝ) → E} (hR : ∀ α i, ⟪b i, R α⟫_ℝ = α i) (x : Θ → E) :
    K.toPointedCone.IsVectorSup x
      (R fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun θ ↦ ⟪b i, x θ⟫_ℝ) := by
  have hKeq : K = ProperCone.halfspaceCone b :=
    ProperCone.eq_halfspaceCone_of_innerDual_eq_hull hdual
  let α : κ → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun θ ↦ ⟪b i, x θ⟫_ℝ
  refine isVectorSup_iff.mpr ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
  · change R α - x θ ∈ K
    rw [hKeq, ProperCone.mem_halfspaceCone_iff]
    intro i
    rw [inner_sub_right, hR α i, sub_nonneg]
    exact Finset.le_sup' (fun θ ↦ ⟪b i, x θ⟫_ℝ) (Finset.mem_univ θ)
  · change A - R α ∈ K
    rw [hKeq, ProperCone.mem_halfspaceCone_iff]
    intro i
    rw [inner_sub_right, hR α i, sub_nonneg, Finset.sup'_le_iff]
    intro θ _
    have hθ : A - x θ ∈ K := hA θ
    rw [hKeq, ProperCone.mem_halfspaceCone_iff] at hθ
    have h0 := hθ i
    rwa [inner_sub_right, sub_nonneg] at h0

/-- Static ideal-point supremum existence whenever `ProperCone.innerDual (K : Set E)` is generated
by a finite linearly independent family `b : κ → E`. -/
theorem exists_isVectorSup_of_innerDual_eq_hull [Finite κ] [Finite Θ] [Nonempty Θ]
    {K : ProperCone ℝ E} {b : κ → E} (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (x : Θ → E) :
    ∃ V : E, K.toPointedCone.IsVectorSup x V := by
  classical
  let _ := Fintype.ofFinite Θ
  obtain ⟨R, hR⟩ := ProperCone.exists_continuousLinearRightInverse_of_linearIndependent hb
  exact ⟨_, isVectorSup_rightInverse_sup_of_innerDual_eq_hull hdual (R := R) hR x⟩

/-- Cone-intersection equality `{V} + K = ⋂ θ, ({x θ} + K)` when `innerDual K` is generated by
linearly independent normals `b`. -/
theorem iInter_add_eq_of_innerDual_eq_hull [Finite κ] [Finite Θ] [Nonempty Θ]
    {K : ProperCone ℝ E} {b : κ → E} (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (x : Θ → E) :
    ∃ V : E, (⋂ θ, ({x θ} + (K : Set E))) = {V} + (K : Set E) := by
  obtain ⟨V, hV⟩ := exists_isVectorSup_of_innerDual_eq_hull hb hdual x
  exact ⟨V, iInter_singleton_add_eq_of_isVectorSup hV⟩

end PointedCone

namespace MeasureTheory
variable {Ω E κ Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Explicit dynamic $L^1$ ideal-point supremum via continuous linear right inverse: if
`innerDual K = hull ℝ (range b)` and `R : (κ → ℝ) →L[ℝ] E` satisfies `⟪b i, R α⟫_ℝ = α i`, then
`V ω = R (fun i ↦ Finset.univ.sup' ... fun θ ↦ ⟪b i, X θ ω⟫_ℝ)` `P`-a.e. defines a dynamic
supremum `lpIsVectorSup m P (K : PointedCone ℝ E) X V`. -/
theorem exists_lpIsVectorSup_rightInverse_of_innerDual_eq_hull {m m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [Finite κ] [Fintype Θ] [Nonempty Θ] {K : ProperCone ℝ E} {b : κ → E}
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    {R : (κ → ℝ) →L[ℝ] E} (hR : ∀ α i, ⟪b i, R α⟫_ℝ = α i)
    (X : Θ → lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P,
      lpIsVectorSup m P (K : PointedCone ℝ E) X V ∧
      (((V : Lp E 1 P) : Ω → E) =ᵐ[P] fun ω ↦
        R fun i ↦ Finset.univ.sup' Finset.univ_nonempty
          fun θ ↦ ⟪b i, ((X θ : Lp E 1 P) : Ω → E) ω⟫_ℝ) := by
  classical
  let _ := Fintype.ofFinite κ
  let Rclm : (κ → ℝ) →L[ℝ] E := R.toLinearMap.toContinuousLinearMap
  have hKeq : K = ProperCone.halfspaceCone b :=
    ProperCone.eq_halfspaceCone_of_innerDual_eq_hull hdual
  -- Step 1: Select `m`-strongly measurable `L¹` representatives `xRep` and define `α` and `vRep`.
  have hx_aem : ∀ θ, AEStronglyMeasurable[m] ((X θ : Lp E 1 P) : Ω → E) P :=
    fun θ ↦ mem_lpMeas_iff_aestronglyMeasurable.mp (X θ).property
  let xRep : Θ → Ω → E := fun θ ↦ (hx_aem θ).mk ((X θ : Lp E 1 P) : Ω → E)
  have hx_sm : ∀ θ, StronglyMeasurable[m] (xRep θ) := fun θ ↦ (hx_aem θ).stronglyMeasurable_mk
  have hx_ae : ∀ θ, ((X θ : Lp E 1 P) : Ω → E) =ᵐ[P] xRep θ := fun θ ↦ (hx_aem θ).ae_eq_mk
  have hx_mem : ∀ θ, MemLp (xRep θ) 1 P := fun θ ↦ (Lp.memLp (X θ : Lp E 1 P)).ae_eq (hx_ae θ)
  let α : κ → Ω → ℝ := fun i ω ↦ Finset.univ.sup' Finset.univ_nonempty fun θ ↦ ⟪b i, xRep θ ω⟫_ℝ
  have hα_sm : ∀ i, StronglyMeasurable[m] (α i) := fun i ↦
    stronglyMeasurable_finset_sup' Finset.univ_nonempty fun θ ↦
      (continuous_const.inner continuous_id).comp_stronglyMeasurable (hx_sm θ)
  have hα_aem : ∀ i, AEStronglyMeasurable (α i) P := fun i ↦
    aestronglyMeasurable_finset_sup' Finset.univ_nonempty fun θ ↦
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable
        (hx_mem θ).aestronglyMeasurable
  let vRep : Ω → E := fun ω ↦ Rclm (fun i ↦ α i ω)
  have hv_sum : vRep = fun ω ↦ ∑ i : κ, (α i ω) • Rclm (Pi.single i (1 : ℝ)) := by
    ext ω
    have hlin : (fun i : κ ↦ α i ω) = ∑ i : κ, α i ω • (Pi.single i (1 : ℝ) : κ → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change Rclm (fun i : κ ↦ α i ω) = _
    rw [hlin, map_sum]
    simp_rw [map_smul]
  have hv_sm : StronglyMeasurable[m] vRep := by
    rw [hv_sum]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hα_sm i).smul stronglyMeasurable_const
  have hv_aem : AEStronglyMeasurable vRep P := by
    rw [hv_sum]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hα_aem i).smul aestronglyMeasurable_const
  -- Step 2: Dominate `‖vRep ω‖` by `C * ∑ θ, ‖xRep θ ω‖` to deduce `MemLp vRep 1 P`.
  have hbound_mem : MemLp (fun ω ↦ ∑ θ : Θ, ‖xRep θ ω‖) 1 P :=
    memLp_finsetSum Finset.univ fun θ _ ↦ (hx_mem θ).norm
  let C : ℝ := ‖Rclm‖ * ∑ i : κ, ‖b i‖
  have hv_mem : MemLp vRep 1 P := by
    refine hbound_mem.of_le_mul (c := C) hv_aem (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hα_le : ∀ i, |α i ω| ≤ ‖b i‖ * ∑ θ : Θ, ‖xRep θ ω‖ := by
      intro i
      obtain ⟨θ₀, _, hθ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun θ ↦ ⟪b i, xRep θ ω⟫_ℝ)
      have hterm : |⟪b i, xRep θ₀ ω⟫_ℝ| ≤ ‖b i‖ * ∑ θ : Θ, ‖xRep θ ω‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun θ _ ↦ norm_nonneg (xRep θ ω)) (Finset.mem_univ θ₀))
          (norm_nonneg _))
      change |α i ω| ≤ _
      dsimp [α]
      rwa [hθ₀]
    have hnorm_α : ‖fun i ↦ α i ω‖ ≤ (∑ i : κ, ‖b i‖) * ∑ θ : Θ, ‖xRep θ ω‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs]
      exact (hα_le i).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i))
        (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _))
    calc ‖vRep ω‖
        ≤ ‖Rclm‖ * ‖fun i ↦ α i ω‖ := Rclm.le_opNorm _
      _ ≤ ‖Rclm‖ * ((∑ i : κ, ‖b i‖) * ∑ θ : Θ, ‖xRep θ ω‖) := by gcongr
      _ = C * ‖∑ θ : Θ, ‖xRep θ ω‖‖ := by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _)]; dsimp [C]; ring
  -- Step 3: Package `V ∈ lpMeas E ℝ m 1 P` and verify the `lpIsVectorSup` and a.e. properties.
  let V : lpMeas E ℝ m 1 P :=
    ⟨hv_mem.toLp vRep, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨vRep, hv_sm, hv_mem.coeFn_toLp⟩⟩
  have hx_all : ∀ᵐ ω ∂P, ∀ θ : Θ, ((X θ : Lp E 1 P) : Ω → E) ω = xRep θ ω :=
    ae_all_iff.mpr hx_ae
  refine ⟨V, lpIsVectorSup_iff.mpr ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rw [lpConeLe_iff_ae]
    filter_upwards [hx_ae θ, hv_mem.coeFn_toLp] with ω hxω hvω
    have hV_eq : ((V : Lp E 1 P) : Ω → E) ω = vRep ω := hvω
    rw [hV_eq, hxω, PointedCone.coneLe_iff]
    change vRep ω - xRep θ ω ∈ K
    rw [hKeq, ProperCone.mem_halfspaceCone_iff]
    intro i
    rw [inner_sub_right, show vRep ω = R (fun j ↦ α j ω) from rfl, hR _ i, sub_nonneg]
    exact Finset.le_sup' (fun θ ↦ ⟪b i, xRep θ ω⟫_ℝ) (Finset.mem_univ θ)
  · rw [lpConeLe_iff_ae]
    have hA_all : ∀ᵐ ω ∂P, ∀ θ : Θ,
        PointedCone.ConeLe (K : PointedCone ℝ E)
          (((X θ : Lp E 1 P) : Ω → E) ω) (((A : Lp E 1 P) : Ω → E) ω) :=
      ae_all_iff.mpr fun θ ↦ lpConeLe_iff_ae.mp (hA θ)
    filter_upwards [hA_all, hx_all, hv_mem.coeFn_toLp] with ω hAω hxω hvω
    have hV_eq : ((V : Lp E 1 P) : Ω → E) ω = vRep ω := hvω
    rw [hV_eq, PointedCone.coneLe_iff]
    change ((A : Lp E 1 P) : Ω → E) ω - vRep ω ∈ K
    rw [hKeq, ProperCone.mem_halfspaceCone_iff]
    intro i
    rw [inner_sub_right, show vRep ω = R (fun j ↦ α j ω) from rfl, hR _ i, sub_nonneg,
      Finset.sup'_le_iff]
    intro θ _
    have hθ : ((A : Lp E 1 P) : Ω → E) ω - ((X θ : Lp E 1 P) : Ω → E) ω ∈ K := hAω θ
    rw [hKeq, ProperCone.mem_halfspaceCone_iff, hxω θ] at hθ
    have h0 := hθ i
    rwa [inner_sub_right, sub_nonneg] at h0
  · filter_upwards [hx_all, hv_mem.coeFn_toLp] with ω hxω hvω
    rw [hvω]
    change R (fun i ↦ α i ω) = _
    congr 1
    ext i
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun θ _ ↦ by rw [hxω θ]

/-- Dynamic $L^1$ ideal-point supremum existence whenever `ProperCone.innerDual (K : Set E)` is
generated by a finite linearly independent family `b : κ → E`. Note that `V ∈ lpMeas E ℝ m 1 P`
need not belong to `lpMeasCone m P K`. -/
theorem exists_lpIsVectorSup_of_innerDual_eq_hull {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    [Finite κ] [Finite Θ] [Nonempty Θ] {K : ProperCone ℝ E} {b : κ → E}
    (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (X : Θ → lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P, lpIsVectorSup m P (K : PointedCone ℝ E) X V := by
  classical
  let _ := Fintype.ofFinite Θ
  obtain ⟨R, hR⟩ := ProperCone.exists_continuousLinearRightInverse_of_linearIndependent hb
  obtain ⟨V, hV, _⟩ := exists_lpIsVectorSup_rightInverse_of_innerDual_eq_hull P hdual hR X
  exact ⟨V, hV⟩

/-- Dynamic cone-intersection equality `⋂ θ, ({X θ} + L(K)) = {V} + L(K)` when `innerDual K` is
generated by linearly independent normals `b`. -/
theorem iInter_lpMeasCone_add_eq_of_innerDual_eq_hull {m m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [Finite κ] [Finite Θ] [Nonempty Θ] {K : ProperCone ℝ E} {b : κ → E}
    (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (X : Θ → lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P,
      (⋂ θ, ({X θ} + (lpMeasCone m P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m 1 P)))) =
        {V} + (lpMeasCone m P (K : PointedCone ℝ E) : Set (lpMeas E ℝ m 1 P)) := by
  obtain ⟨V, hV⟩ := exists_lpIsVectorSup_of_innerDual_eq_hull P hb hdual X
  exact ⟨V, PointedCone.iInter_singleton_add_eq_of_isVectorSup hV⟩

end MeasureTheory

end PolyhedralDualIndep

/-! ### Complete 2D solid closed convex cone classification and bi-objective existence -/

section PlanarClassification

namespace ProperCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma range_fin_two {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext u
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_fin_one {b₀ : E} (hb₀ : b₀ ≠ 0) :
    LinearIndependent ℝ (fun _ : Fin 1 ↦ b₀) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have h0 : g 0 • b₀ = 0 := by simpa using hg
  exact (smul_eq_zero.mp h0).resolve_right hb₀

/-- **Classification of solid closed convex cones in 2D**: in any two-dimensional real inner
product space `E`, every solid proper cone `K` is either `⊤ = E`, a closed halfspace
`{z | 0 ≤ ⟪b₀, z⟫_ℝ}` (`b₀ ≠ 0`), or an intersection of two closed halfspaces generated by two
linearly independent normals `b₀, b₁`. -/
theorem fin2_isSolid_classification (hdim : Module.finrank ℝ E = 2) {K : ProperCone ℝ E}
    (hK : K.IsSolid) :
    (K = ⊤) ∨
      (∃ b₀ : E, b₀ ≠ 0 ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀} ∧
        (K : Set E) = {z : E | 0 ≤ ⟪b₀, z⟫_ℝ}) ∨
      (∃ b₀ b₁ : E, LinearIndependent ℝ ![b₀, b₁] ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀, b₁} ∧
        (K : Set E) = {z : E | 0 ≤ ⟪b₀, z⟫_ℝ ∧ 0 ≤ ⟪b₁, z⟫_ℝ}) := by
  let D := ProperCone.innerDual (K : Set E)
  by_cases hD : D = ⊥
  · left
    rw [← K.innerDual_innerDual, show (ProperCone.innerDual (K : Set E) : Set E) =
      ((⊥ : ProperCone ℝ E) : Set E) from congrArg SetLike.coe hD]
    ext z; simp
  · right
    -- Step 1: Fix an interior point `e ∈ interior K` and form the compact dual slice `H₁`.
    obtain ⟨e, he⟩ := hK
    have hpos : ∀ y ∈ D, y ≠ 0 → 0 < ⟪e, y⟫_ℝ :=
      fun y hy hy0 ↦ inner_pos_of_mem_interior_of_mem_innerDual he hy hy0
    obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
    have hD_pt : D.toPointedCone ≠ ⊥ := fun h ↦
      hD (ProperCone.toPointedCone_injective (h.trans ProperCone.toPointedCone_bot.symm))
    obtain ⟨y₁, hy₁, hy₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_pt
    have he0 : e ≠ 0 := fun h0 ↦ by
      have := hpos y₁ hy₁ hy₁0
      simp [h0] at this
    let H₁ : Set E := {y ∈ (D : Set E) | ⟪e, y⟫_ℝ = 1}
    have hy₁_pos : 0 < ⟪e, y₁⟫_ℝ := hpos y₁ hy₁ hy₁0
    have hH₁_ne : H₁.Nonempty := ⟨(⟪e, y₁⟫_ℝ)⁻¹ • y₁,
      ⟨D.smul_mem hy₁ (inv_pos.mpr hy₁_pos).le,
        by rw [inner_smul_right, inv_mul_cancel₀ hy₁_pos.ne']⟩⟩
    have hH₁_comp : IsCompact H₁ :=
      Metric.isCompact_of_isClosed_isBounded
        (D.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
        (isBounded_iff_forall_norm_le.mpr
          ⟨δ⁻¹, fun y hy ↦ by rw [← one_div, le_div_iff₀' hδ]; exact (hbound y hy.1).trans_eq hy.2⟩)
    -- Step 2: Construct an orthogonal partner `f` to `e` so `(⟪e, ·⟫, ⟪f, ·⟫)` separates points.
    let W : Submodule ℝ E := Submodule.span ℝ {e}
    have hW_rank : Module.finrank ℝ W = 1 := finrank_span_singleton he0
    have hWorth_rank : Module.finrank ℝ Wᗮ = 1 := by
      have hsum := W.finrank_add_finrank_orthogonal; omega
    have hWorth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hWorth_rank; norm_num at hWorth_rank
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWorth_ne
    have hef : ⟪e, f⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' W f).mp hfW e (Submodule.subset_span (Set.mem_singleton e))
    have href_span : Submodule.span ℝ {e, f} = ⊤ := by
      have hli : LinearIndependent ℝ ![e, f] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • e + g 1 • f = 0 := by simpa [Fin.sum_univ_two] using hg
        have h0e : ⟪e, g 0 • e + g 1 • f⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
        have h0f : ⟪f, g 0 • e + g 1 • f⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
        have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
        simp only [inner_add_right, inner_smul_right, hef, hfe, mul_zero, add_zero, zero_add,
          real_inner_self_eq_norm_sq] at h0e h0f
        have hg0 : g 0 = 0 :=
          (mul_eq_zero.mp h0e).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr he0))
        have hg1 : g 1 = 0 :=
          (mul_eq_zero.mp h0f).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0))
        fin_cases i <;> simp [hg0, hg1]
      rw [← range_fin_two e f]
      exact Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])
    have uniq_pair : ∀ y z : E, ⟪e, y⟫_ℝ = ⟪e, z⟫_ℝ → ⟪f, y⟫_ℝ = ⟪f, z⟫_ℝ → y = z := by
      intro y z hyze hyzf
      have horth : y - z ∈ (Submodule.span ℝ {e, f})ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
          inner_sub_right, hyze, hyzf]
        ring
      rw [href_span, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
      exact sub_eq_zero.mp horth
    -- Step 3: Optimize `⟪f, ·⟫` over the compact slice `H₁` and split on `ymin = ymax`.
    have hcont : ContinuousOn (fun y : E ↦ ⟪f, y⟫_ℝ) H₁ :=
      (continuous_const.inner continuous_id).continuousOn
    obtain ⟨ymin, hymin, hmin⟩ := hH₁_comp.exists_isMinOn hH₁_ne hcont
    obtain ⟨ymax, hymax, hmax⟩ := hH₁_comp.exists_isMaxOn hH₁_ne hcont
    by_cases heq : ymin = ymax
    · left
      have hdual_sgl : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {ymin} := by
        ext z
        simp only [SetLike.mem_coe, PointedCone.mem_hull_singleton]
        refine ⟨fun hz ↦ ?_, fun ⟨c, hc0, hc⟩ ↦ hc ▸ D.smul_mem hymin.1 hc0⟩
        by_cases hz0 : z = 0
        · exact ⟨0, le_rfl, by simp [hz0]⟩
        · have hz_pos : 0 < ⟪e, z⟫_ℝ := hpos z hz hz0
          let y' : E := (⟪e, z⟫_ℝ)⁻¹ • z
          have hy'H : y' ∈ H₁ := ⟨D.smul_mem hz (inv_pos.mpr hz_pos).le,
            by rw [inner_smul_right, inv_mul_cancel₀ hz_pos.ne']⟩
          have hy'_eq : y' = ymin := uniq_pair y' ymin (hy'H.2.trans hymin.2.symm)
            (le_antisymm ((hmax hy'H).trans_eq (congrArg (⟪f, ·⟫_ℝ) heq.symm)) (hmin hy'H))
          exact ⟨⟪e, z⟫_ℝ, hz_pos.le, by
            rw [← hy'_eq, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]⟩
      refine ⟨ymin, fun h0 ↦ by have h1 := hymin.2; simp [h0] at h1, hdual_sgl, ?_⟩
      let b : Fin 1 → E := fun _ ↦ ymin
      have hdual_r : (ProperCone.innerDual (K : Set E) : Set E) =
          PointedCone.hull ℝ (Set.range b) := by simpa [b, Set.range_const] using hdual_sgl
      rw [eq_halfspaceCone_of_innerDual_eq_hull hdual_r, halfspaceCone_def]
      ext z; simp [b]
    · right
      have hflt : ⟪f, ymin⟫_ℝ < ⟪f, ymax⟫_ℝ := lt_of_le_of_ne (hmin hymax) fun hfeq ↦
        heq (uniq_pair ymin ymax (hymin.2.trans hymax.2.symm) hfeq)
      have hli : LinearIndependent ℝ ![ymin, ymax] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • ymin + g 1 • ymax = 0 := by simpa [Fin.sum_univ_two] using hg
        have he0' : g 0 + g 1 = 0 := by
          have := congrArg (⟪e, ·⟫_ℝ) hsum
          simpa [inner_add_right, inner_smul_right, hymin.2, hymax.2] using this
        have hf0' : g 0 * (⟪f, ymin⟫_ℝ - ⟪f, ymax⟫_ℝ) = 0 := by
          have := congrArg (⟪f, ·⟫_ℝ) hsum
          rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right,
            show g 1 = -g 0 by linarith] at this
          linarith
        have hg0 : g 0 = 0 := (mul_eq_zero.mp hf0').resolve_right (sub_ne_zero.mpr hflt.ne)
        have hg1 : g 1 = 0 := by linarith
        fin_cases i <;> simp [hg0, hg1]
      have hdual_pair :
          (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {ymin, ymax} := by
        ext z
        simp only [SetLike.mem_coe]
        refine ⟨fun hz ↦ ?_, fun hz ↦ (Submodule.span_le.mpr (Set.pair_subset hymin.1 hymax.1)) hz⟩
        by_cases hz0 : z = 0
        · exact hz0 ▸ (PointedCone.hull ℝ ({ymin, ymax} : Set E)).zero_mem
        · have hz_pos : 0 < ⟪e, z⟫_ℝ := hpos z hz hz0
          let y' : E := (⟪e, z⟫_ℝ)⁻¹ • z
          have hy'H : y' ∈ H₁ := ⟨D.smul_mem hz (inv_pos.mpr hz_pos).le,
            by rw [inner_smul_right, inv_mul_cancel₀ hz_pos.ne']⟩
          let denom : ℝ := ⟪f, ymax⟫_ℝ - ⟪f, ymin⟫_ℝ
          have hdenom : 0 < denom := sub_pos.mpr hflt
          let t : ℝ := (⟪f, y'⟫_ℝ - ⟪f, ymin⟫_ℝ) / denom
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hmin hy'H)) hdenom.le
          have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right (hmax hy'H) _)
          let w : E := (1 - t) • ymin + t • ymax
          have hwe : ⟪e, w⟫_ℝ = 1 := by
            dsimp [w]
            rw [inner_add_right, inner_smul_right, inner_smul_right, hymin.2, hymax.2]; ring
          have hwf : ⟪f, w⟫_ℝ = ⟪f, y'⟫_ℝ := by
            dsimp [w]
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            dsimp [t, denom]
            field_simp [hdenom.ne']
            ring
          have hy'w : y' = w := uniq_pair y' w (hy'H.2.trans hwe.symm) hwf.symm
          have hzeq : z = (⟪e, z⟫_ℝ * (1 - t)) • ymin + (⟪e, z⟫_ℝ * t) • ymax := by
            calc z = ⟪e, z⟫_ℝ • y' := by
                  dsimp [y']; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
              _ = ⟪e, z⟫_ℝ • ((1 - t) • ymin + t • ymax) := by rw [hy'w]
              _ = (⟪e, z⟫_ℝ * (1 - t)) • ymin + (⟪e, z⟫_ℝ * t) • ymax := by
                  rw [smul_add, smul_smul, smul_smul]
          rw [hzeq]
          exact (PointedCone.hull _ _).add_mem
            ((PointedCone.hull _ _).smul_mem (mul_nonneg hz_pos.le (sub_nonneg.mpr ht1))
              (PointedCone.subset_hull (by simp)))
            ((PointedCone.hull _ _).smul_mem (mul_nonneg hz_pos.le ht0)
              (PointedCone.subset_hull (by simp)))
      refine ⟨ymin, ymax, hli, hdual_pair, ?_⟩
      have hdual_r : (ProperCone.innerDual (K : Set E) : Set E) =
          PointedCone.hull ℝ (Set.range ![ymin, ymax]) := by
        rw [range_fin_two ymin ymax]; exact hdual_pair
      rw [eq_halfspaceCone_of_innerDual_eq_hull hdual_r, halfspaceCone_def]
      ext z; simp [Fin.forall_fin_two]

/-- Mutual exclusivity of the three cases in `ProperCone.fin2_isSolid_classification`: no cone
`K : ProperCone ℝ E` can satisfy more than one of `K = ⊤`, 1-ray halfspace dual, or 2-ray linearly
independent dual. -/
theorem fin2_isSolid_cases_pairwise_disjoint {K : ProperCone ℝ E} :
    ¬ ((K = ⊤) ∧ ∃ b₀ : E, b₀ ≠ 0 ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀}) ∧
    ¬ ((K = ⊤) ∧ ∃ b₀ b₁ : E, LinearIndependent ℝ ![b₀, b₁] ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀, b₁}) ∧
    ¬ ((∃ b₀ : E, b₀ ≠ 0 ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀}) ∧
       (∃ b₀ b₁ : E, LinearIndependent ℝ ![b₀, b₁] ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀, b₁})) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, b₀, hb₀, hdual⟩
    have hbot : (ProperCone.innerDual ((⊤ : ProperCone ℝ E) : Set E) : Set E) = {(0 : E)} := by
      ext y; simp
    have hmem : b₀ ∈ ({(0 : E)} : Set E) := by
      rw [← hbot, hdual]
      exact PointedCone.subset_hull (Set.mem_singleton b₀)
    exact hb₀ (Set.mem_singleton_iff.mp hmem)
  · rintro ⟨rfl, b₀, b₁, hli, hdual⟩
    have hbot : (ProperCone.innerDual ((⊤ : ProperCone ℝ E) : Set E) : Set E) = {(0 : E)} := by
      ext y; simp
    have hmem : b₀ ∈ ({(0 : E)} : Set E) := by
      rw [← hbot, hdual]
      exact PointedCone.subset_hull (Set.mem_insert b₀ {b₁})
    exact hli.ne_zero 0 (Set.mem_singleton_iff.mp hmem)
  · rintro ⟨⟨c₀, _, hdual₁⟩, ⟨b₀, b₁, hli, hdual₂⟩⟩
    have hsub : {b₀, b₁} ⊆ (PointedCone.hull ℝ {c₀} : Set E) := by
      rw [← hdual₁, hdual₂]
      exact PointedCone.subset_hull
    obtain ⟨t₀, _, ht₀⟩ := PointedCone.mem_hull_singleton.mp (hsub (Set.mem_insert b₀ {b₁}))
    obtain ⟨t₁, _, ht₁⟩ := PointedCone.mem_hull_singleton.mp
      (hsub (Set.mem_insert_of_mem b₀ (Set.mem_singleton b₁)))
    have hdep : t₁ • b₀ + (-t₀) • b₁ = 0 := by
      rw [← ht₀, ← ht₁]
      module
    have hlin : ∑ i : Fin 2, ![t₁, -t₀] i • ![b₀, b₁] i = 0 := by
      simpa [Fin.sum_univ_two] using hdep
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![t₁, -t₀] hlin
    have ht₀0 : t₀ = 0 := by simpa using neg_eq_zero.mp (hcoeff 1)
    have hb₀0 : b₀ = 0 := by rw [← ht₀, ht₀0, zero_smul]
    exact hli.ne_zero 0 hb₀0

/-- **Bi-objective supremum existence in 2D**: every nonempty finite family `x : Θ → E` in a
2D real inner product space ordered by a solid proper cone `K` admits an ideal-point supremum. -/
theorem fin2_exists_vsup (hdim : Module.finrank ℝ E = 2) {K : ProperCone ℝ E} (hK : K.IsSolid)
    {Θ : Type*} [Finite Θ] [Nonempty Θ] (x : Θ → E) :
    ∃ V : E, K.toPointedCone.IsVectorSup x V := by
  rcases fin2_isSolid_classification hdim hK with
      rfl | ⟨b₀, hb₀, hdual, _⟩ | ⟨b₀, b₁, hli, hdual, _⟩
  · exact ⟨0, PointedCone.isVectorSup_iff.mpr ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  · exact PointedCone.exists_isVectorSup_of_innerDual_eq_hull (linearIndependent_fin_one hb₀)
      (by simpa [Set.range_const] using hdual) x
  · exact PointedCone.exists_isVectorSup_of_innerDual_eq_hull hli
      ((range_fin_two b₀ b₁).symm ▸ hdual) x

end ProperCone

namespace MeasureTheory

/-- **Dynamic bi-objective supremum existence in 2D**: every nonempty finite family
`X : Θ → lpMeas E ℝ m 1 P` in a 2D real inner product space ordered by a solid proper cone `K`
admits a dynamic ideal-point supremum in `lpMeas E ℝ m 1 P`. -/
theorem fin2_exists_lpVsup {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) {m m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) {K : ProperCone ℝ E} (hK : K.IsSolid) {Θ : Type*} [Finite Θ] [Nonempty Θ]
    (X : Θ → lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P, lpIsVectorSup m P (K : PointedCone ℝ E) X V := by
  rcases ProperCone.fin2_isSolid_classification hdim hK with
      rfl | ⟨b₀, hb₀, hdual, _⟩ | ⟨b₀, b₁, hli, hdual, _⟩
  · refine ⟨0, lpIsVectorSup_iff.mpr ⟨fun _ ↦ ?_, fun _ _ ↦ ?_⟩⟩ <;>
      · rw [lpConeLe_iff, mem_lpMeasCone_iff]
        exact Filter.Eventually.of_forall fun _ ↦ trivial
  · exact exists_lpIsVectorSup_of_innerDual_eq_hull P (ProperCone.linearIndependent_fin_one hb₀)
      (by simpa [Set.range_const] using hdual) X
  · exact exists_lpIsVectorSup_of_innerDual_eq_hull P hli
      ((ProperCone.range_fin_two b₀ b₁).symm ▸ hdual) X

end MeasureTheory

end PlanarClassification

/-! ### Componentwise orthant suprema, $1$-Lipschitz stability, and non-existence witnesses -/

section OrthantAndWitnesses

namespace PointedCone

/-- Coordinatewise ideal-point supremum of a nonempty finite family `x : Θ → EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def orthantVsup {ι Θ : Type*} [Finite Θ] [Nonempty Θ]
    (x : Θ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let _ := Fintype.ofFinite Θ
  WithLp.toLp 2 fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun θ ↦ (x θ).ofLp i

/-- Definitional formula for `PointedCone.orthantVsup`. -/
lemma orthantVsup_def {ι Θ : Type*} [Finite Θ] [Nonempty Θ] (x : Θ → EuclideanSpace ℝ ι) :
    orthantVsup x =
      let _ := Fintype.ofFinite Θ
      WithLp.toLp 2 fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun θ ↦ (x θ).ofLp i := rfl

/-- Every member lies coordinatewise below `PointedCone.orthantVsup`. -/
lemma apply_le_orthantVsup_apply {ι Θ : Type*} [Finite Θ] [Nonempty Θ]
    (x : Θ → EuclideanSpace ℝ ι) (θ : Θ) (i : ι) :
    (x θ).ofLp i ≤ (orthantVsup x).ofLp i := by
  let _ := Fintype.ofFinite Θ
  rw [orthantVsup_def, WithLp.ofLp_toLp]
  exact Finset.le_sup' (fun θ ↦ (x θ).ofLp i) (@Finset.mem_univ Θ (Fintype.ofFinite Θ) θ)

/-- Coordinatewise characterization of upper bounds for `PointedCone.orthantVsup`. -/
lemma orthantVsup_apply_le_iff {ι Θ : Type*} [Finite Θ] [Nonempty Θ]
    {x : Θ → EuclideanSpace ℝ ι} {i : ι} {c : ℝ} :
    (orthantVsup x).ofLp i ≤ c ↔ ∀ θ, (x θ).ofLp i ≤ c := by
  let _ := Fintype.ofFinite Θ
  rw [orthantVsup_def, WithLp.ofLp_toLp, Finset.sup'_le_iff]
  exact ⟨fun h θ ↦ h θ (@Finset.mem_univ Θ (Fintype.ofFinite Θ) θ), fun h θ _ ↦ h θ⟩

/-- Coordinate evaluation of `PointedCone.orthantVsup`. -/
@[simp]
lemma orthantVsup_apply {ι Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (x : Θ → EuclideanSpace ℝ ι) (i : ι) :
    (orthantVsup x).ofLp i = Finset.univ.sup' Finset.univ_nonempty fun θ ↦ (x θ).ofLp i :=
  le_antisymm
    (orthantVsup_apply_le_iff.mpr fun θ ↦ Finset.le_sup' (fun θ ↦ (x θ).ofLp i) (Finset.mem_univ θ))
    (Finset.sup'_le _ _ fun θ _ ↦ apply_le_orthantVsup_apply x θ i)

/-- In `EuclideanSpace ℝ ι` ordered by `ProperCone.nonnegOrthant ι`, `PointedCone.orthantVsup x`
is the unique ideal-point supremum of `x`. -/
theorem isVectorSup_nonnegOrthant_iff {ι Θ : Type*} [Finite Θ] [Nonempty Θ]
    {x : Θ → EuclideanSpace ℝ ι} {V : EuclideanSpace ℝ ι} :
    (ProperCone.nonnegOrthant ι).toPointedCone.IsVectorSup x V ↔ V = orthantVsup x := by
  have hsup : (ProperCone.nonnegOrthant ι).toPointedCone.IsVectorSup x (orthantVsup x) := by
    rw [isVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
    · rw [nonnegOrthant_coneLe_iff]
      intro i
      exact apply_le_orthantVsup_apply x θ i
    · rw [nonnegOrthant_coneLe_iff]
      intro i
      exact orthantVsup_apply_le_iff.mpr fun θ ↦ nonnegOrthant_coneLe_iff.mp (hA θ) i
  refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ hsup⟩
  ext i
  have ⟨h1, h2⟩ := isVectorSup_coneLe_and_coneLe hV hsup
  rw [nonnegOrthant_coneLe_iff] at h1 h2
  exact le_antisymm (h1 i) (h2 i)

/-- Sharp constant-`1` Lipschitz stability of `PointedCone.orthantVsup` in Euclidean `L²` norm:
`‖orthantVsup x - orthantVsup y‖ ≤ ∑ θ, ‖x θ - y θ‖`. -/
theorem norm_orthantVsup_sub_orthantVsup_le {ι Θ : Type*} [Fintype ι] [Fintype Θ] [Nonempty Θ]
    (x y : Θ → EuclideanSpace ℝ ι) :
    ‖orthantVsup x - orthantVsup y‖ ≤ ∑ θ : Θ, ‖x θ - y θ‖ := by
  classical
  -- Step 1: Bound each coordinate squared difference by the sum of squared differences over `Θ`.
  have hcoord : ∀ i : ι,
      ((orthantVsup x).ofLp i - (orthantVsup y).ofLp i) ^ 2 ≤
        ∑ θ : Θ, ((x θ).ofLp i - (y θ).ofLp i) ^ 2 := by
    intro i
    have hside : ∀ a b : Θ → EuclideanSpace ℝ ι,
        (orthantVsup b).ofLp i ≤ (orthantVsup a).ofLp i →
        ((orthantVsup a).ofLp i - (orthantVsup b).ofLp i) ^ 2 ≤
          ∑ θ : Θ, ((a θ).ofLp i - (b θ).ofLp i) ^ 2 := by
      intro a b hab
      obtain ⟨θ₀, _, hθ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun θ ↦ (a θ).ofLp i)
      have hdiff : (orthantVsup a).ofLp i - (orthantVsup b).ofLp i ≤
          (a θ₀).ofLp i - (b θ₀).ofLp i := by
        rw [orthantVsup_apply, hθ₀]
        exact sub_le_sub_left (apply_le_orthantVsup_apply b θ₀ i) _
      have hsq : ((orthantVsup a).ofLp i - (orthantVsup b).ofLp i) ^ 2 ≤
          ((a θ₀).ofLp i - (b θ₀).ofLp i) ^ 2 := by nlinarith [sub_nonneg.mpr hab]
      exact hsq.trans (Finset.single_le_sum
        (fun θ _ ↦ sq_nonneg ((a θ).ofLp i - (b θ).ofLp i)) (Finset.mem_univ θ₀))
    rcases le_total ((orthantVsup y).ofLp i) ((orthantVsup x).ofLp i) with hxy | hyx
    · exact hside x y hxy
    · have hle := hside y x hyx
      simpa only [sub_sq_comm] using hle
  -- Step 2: Sum over `i : ι`, swap summation order, and compare with `(∑ θ, ‖x θ - y θ‖) ^ 2`.
  have hsum_sq : ‖orthantVsup x - orthantVsup y‖ ^ 2 ≤ (∑ θ : Θ, ‖x θ - y θ‖) ^ 2 := by
    calc ‖orthantVsup x - orthantVsup y‖ ^ 2
        = ∑ i : ι, ((orthantVsup x).ofLp i - (orthantVsup y).ofLp i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : ι, ∑ θ : Θ, ((x θ).ofLp i - (y θ).ofLp i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ∑ θ : Θ, ‖x θ - y θ‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun θ _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      _ ≤ (∑ θ : Θ, ‖x θ - y θ‖) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_le_sum fun θ _ ↦ ?_
            simpa only [sq] using Finset.single_le_sum
              (fun η _ ↦ mul_nonneg (norm_nonneg (x θ - y θ)) (norm_nonneg (x η - y η)))
              (Finset.mem_univ θ)
  exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _) hsum_sq

end PointedCone

namespace MeasureTheory

/-- Existence of an `lpMeas` representative for the coordinatewise orthant supremum of a nonempty
finite family `X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P`. -/
theorem exists_lpMeas_orthantVsup {Ω ι Θ : Type*} [Fintype ι] [Finite Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P) :
    ∃ V : lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P,
      ((V : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) =ᵐ[P]
        fun ω ↦ PointedCone.orthantVsup fun θ ↦
          ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω := by
  classical
  let _ := Fintype.ofFinite Θ
  let hx_aem : ∀ θ, AEStronglyMeasurable[m] ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) :
      Ω → EuclideanSpace ℝ ι) P := fun θ ↦ mem_lpMeas_iff_aestronglyMeasurable.mp (X θ).property
  let xRep : Θ → Ω → EuclideanSpace ℝ ι := fun θ ↦ (hx_aem θ).mk _
  let vRep : Ω → EuclideanSpace ℝ ι := fun ω ↦ PointedCone.orthantVsup (fun θ ↦ xRep θ ω)
  have hx_sm : ∀ θ, StronglyMeasurable[m] (xRep θ) := fun θ ↦ (hx_aem θ).stronglyMeasurable_mk
  have hx_mem : ∀ θ, MemLp (xRep θ) 1 P := fun θ ↦
    (Lp.memLp (X θ : Lp (EuclideanSpace ℝ ι) 1 P)).ae_eq (hx_aem θ).ae_eq_mk
  have hv_sum : vRep = fun ω ↦
      ∑ i : ι, (Finset.univ.sup' Finset.univ_nonempty fun θ ↦ (xRep θ ω).ofLp i) •
        (EuclideanSpace.single i (1 : ℝ)) := by
    ext ω j
    simp [vRep, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.single_apply]
  have hv_sm : StronglyMeasurable[m] vRep := by
    rw [hv_sum]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine (stronglyMeasurable_finset_sup' Finset.univ_nonempty fun θ ↦ ?_).smul
      stronglyMeasurable_const
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_stronglyMeasurable (hx_sm θ)
  have hv_aem : AEStronglyMeasurable vRep P := by
    rw [hv_sum]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine (aestronglyMeasurable_finset_sup' Finset.univ_nonempty fun θ ↦ ?_).smul
      aestronglyMeasurable_const
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_aestronglyMeasurable
      (hx_mem θ).aestronglyMeasurable
  have hv_mem : MemLp vRep 1 P := by
    refine (memLp_finsetSum Finset.univ fun θ _ ↦ (hx_mem θ).norm).of_le_mul (c := 1) hv_aem
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 : PointedCone.orthantVsup (0 : Θ → EuclideanSpace ℝ ι) = 0 := by ext i; simp
    have hle := PointedCone.norm_orthantVsup_sub_orthantVsup_le (fun θ ↦ xRep θ ω) 0
    simp only [h0, sub_zero, Pi.zero_apply] at hle
    rwa [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _)]
  let V : lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P :=
    ⟨hv_mem.toLp vRep, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨vRep, hv_sm, hv_mem.coeFn_toLp⟩⟩
  refine ⟨V, ?_⟩
  have hVcoe : ((V : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) =ᵐ[P] vRep :=
    hv_mem.coeFn_toLp
  have hx_all : ∀ᵐ ω ∂P, ∀ θ : Θ,
      ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω = xRep θ ω :=
    ae_all_iff.mpr fun θ ↦ (hx_aem θ).ae_eq_mk
  filter_upwards [hVcoe, hx_all] with ω hVω hxω
  rw [hVω]
  exact congrArg PointedCone.orthantVsup (funext fun θ ↦ (hxω θ).symm)

/-- Dynamic coordinatewise ideal-point supremum `lpOrthantVsup P X` in
`lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P`. -/
@[expose]
noncomputable def lpOrthantVsup {Ω ι Θ : Type*} [Fintype ι] [Finite Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P) : lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P :=
  (exists_lpMeas_orthantVsup P X).choose

/-- Definitional formula for `MeasureTheory.lpOrthantVsup`. -/
lemma lpOrthantVsup_def {Ω ι Θ : Type*} [Fintype ι] [Finite Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P) :
    lpOrthantVsup P X = (exists_lpMeas_orthantVsup P X).choose := rfl

/-- Almost-everywhere coordinatewise formula for `MeasureTheory.lpOrthantVsup`. -/
theorem lpOrthantVsup_coeFn_ae {Ω ι Θ : Type*} [Fintype ι] [Finite Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P) :
    ((lpOrthantVsup P X : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) =ᵐ[P]
      fun ω ↦ PointedCone.orthantVsup fun θ ↦
        ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω :=
  (exists_lpMeas_orthantVsup P X).choose_spec

/-- In `lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P` ordered by `ProperCone.nonnegOrthant ι`,
`MeasureTheory.lpOrthantVsup P X` is the unique dynamic ideal-point supremum. -/
theorem lpIsVectorSup_nonnegOrthant_iff {Ω ι Θ : Type*} [Fintype ι] [Finite Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {X : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P} {V : lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P} :
    lpIsVectorSup m P (ProperCone.nonnegOrthant ι).toPointedCone X V ↔
      V = lpOrthantVsup P X := by
  have hsup :
      lpIsVectorSup m P (ProperCone.nonnegOrthant ι).toPointedCone X (lpOrthantVsup P X) := by
    rw [lpIsVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
    · rw [lpConeLe_nonnegOrthant_iff]
      filter_upwards [lpOrthantVsup_coeFn_ae P X] with ω hω i
      rw [hω]
      have hsup_ω := (PointedCone.isVectorSup_nonnegOrthant_iff
        (x := fun θ ↦ ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω)).mpr rfl
      exact (PointedCone.nonnegOrthant_coneLe_iff.mp (hsup_ω.1 θ)) i
    · rw [lpConeLe_nonnegOrthant_iff]
      have hA_all : ∀ᵐ ω ∂P, ∀ θ : Θ,
          ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) ω).ofLp ≤
            ((A : Lp (EuclideanSpace ℝ ι) 1 P) ω).ofLp := by
        let _ := Fintype.ofFinite Θ
        filter_upwards [ae_all_iff.mpr fun θ ↦ lpConeLe_nonnegOrthant_iff.mp (hA θ)] with ω hω
        intro θ; exact hω θ
      filter_upwards [lpOrthantVsup_coeFn_ae P X, hA_all] with ω hω hAω i
      rw [hω]
      have hsup_ω := (PointedCone.isVectorSup_nonnegOrthant_iff
        (x := fun θ ↦ ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω)).mpr rfl
      have hA_ω := hsup_ω.2 (((A : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω)
        fun θ ↦ PointedCone.nonnegOrthant_coneLe_iff.mpr (hAω θ)
      exact (PointedCone.nonnegOrthant_coneLe_iff.mp hA_ω) i
  refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ hsup⟩
  have hsal :
      ((ProperCone.nonnegOrthant ι).toPointedCone :
        ConvexCone ℝ (EuclideanSpace ℝ ι)).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant ι).isSalient
  have hsing := lpVsupSet_eq_singleton_of_salient hsal hsup
  have hmem : V ∈ lpVsupSet m P (ProperCone.nonnegOrthant ι).toPointedCone X := hV
  rw [hsing, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Sharp constant-`1` $L^1$-Lipschitz stability of `MeasureTheory.lpOrthantVsup`:
`‖(lpOrthantVsup P X : Lp _ 1 P) - (lpOrthantVsup P Y : Lp _ 1 P)‖ ≤ ∑ θ, ‖X θ - Y θ‖`. -/
theorem norm_lpOrthantVsup_sub_lpOrthantVsup_le {Ω ι Θ : Type*} [Fintype ι] [Fintype Θ] [Nonempty Θ]
    {m m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (X Y : Θ → lpMeas (EuclideanSpace ℝ ι) ℝ m 1 P) :
    ‖(lpOrthantVsup P X : Lp (EuclideanSpace ℝ ι) 1 P) -
        (lpOrthantVsup P Y : Lp (EuclideanSpace ℝ ι) 1 P)‖ ≤
      ∑ θ : Θ, ‖(X θ : Lp (EuclideanSpace ℝ ι) 1 P) - (Y θ : Lp (EuclideanSpace ℝ ι) 1 P)‖ := by
  classical
  let VX : Ω →₁[P] EuclideanSpace ℝ ι := (lpOrthantVsup P X : Lp (EuclideanSpace ℝ ι) 1 P)
  let VY : Ω →₁[P] EuclideanSpace ℝ ι := (lpOrthantVsup P Y : Lp (EuclideanSpace ℝ ι) 1 P)
  have hXY_ae : ∀ᵐ ω ∂P, ‖VX ω - VY ω‖ₑ ≤
      ∑ θ : Θ, ‖((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω -
        ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω‖ₑ := by
    filter_upwards [lpOrthantVsup_coeFn_ae P X, lpOrthantVsup_coeFn_ae P Y] with ω hX hY
    rw [hX, hY, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (PointedCone.norm_orthantVsup_sub_orthantVsup_le
      (fun θ ↦ ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω)
      (fun θ ↦ ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω))).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ norm_nonneg _]
    simp only [ofReal_norm]
  have hmeas : ∀ θ : Θ, AEMeasurable (fun ω ↦
      ‖((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω -
        ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω‖ₑ) P := fun θ ↦ by
    have hsub : AEStronglyMeasurable (fun ω ↦
        ((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω -
          ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω) P :=
      (Lp.aestronglyMeasurable (X θ : Lp (EuclideanSpace ℝ ι) 1 P)).sub
        (Lp.aestronglyMeasurable (Y θ : Lp (EuclideanSpace ℝ ι) 1 P))
    exact (continuous_eNorm.comp_aestronglyMeasurable hsub).aemeasurable
  have hofReal : ENNReal.ofReal ‖VX - VY‖ ≤
      ENNReal.ofReal (∑ θ : Θ, ‖(X θ : Lp (EuclideanSpace ℝ ι) 1 P) -
        (Y θ : Lp (EuclideanSpace ℝ ι) 1 P)‖) := by
    rw [L1.ofReal_norm_sub_eq_lintegral]
    calc ∫⁻ ω, ‖VX ω - VY ω‖ₑ ∂P
        ≤ ∫⁻ ω, ∑ θ : Θ, ‖((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω -
            ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω‖ₑ ∂P :=
            lintegral_mono_ae hXY_ae
      _ = ∑ θ : Θ, ∫⁻ ω, ‖((X θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω -
            ((Y θ : Lp (EuclideanSpace ℝ ι) 1 P) : Ω → EuclideanSpace ℝ ι) ω‖ₑ ∂P :=
            lintegral_finsetSum' _ fun θ _ ↦ hmeas θ
      _ = ∑ θ : Θ, ENNReal.ofReal
            ‖(X θ : Lp (EuclideanSpace ℝ ι) 1 P) - (Y θ : Lp (EuclideanSpace ℝ ι) 1 P)‖ :=
            Finset.sum_congr rfl fun θ _ ↦ (L1.ofReal_norm_sub_eq_lintegral _ _).symm
      _ = ENNReal.ofReal (∑ θ : Θ,
            ‖(X θ : Lp (EuclideanSpace ℝ ι) 1 P) - (Y θ : Lp (EuclideanSpace ℝ ι) 1 P)‖) :=
            (ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ norm_nonneg _).symm
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun θ _ ↦ norm_nonneg _)).mp hofReal

end MeasureTheory

namespace ProperCone

/-- The eight spanning rays in `ℝ³`: `(±1, 0, 1)`, `(0, ±1, 1)`, and `(±3/4, ±3/4, 1)`. -/
@[expose]
noncomputable def eightRayGenerators : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 1], !₂[-1, 0, 1], !₂[0, 1, 1], !₂[0, -1, 1],
    !₂[3 / 4, 3 / 4, 1], !₂[3 / 4, -3 / 4, 1], !₂[-3 / 4, 3 / 4, 1], !₂[-3 / 4, -3 / 4, 1]]

/-- Definitional equality for `ProperCone.eightRayGenerators`. -/
lemma eightRayGenerators_def :
    eightRayGenerators =
      ![!₂[1, 0, 1], !₂[-1, 0, 1], !₂[0, 1, 1], !₂[0, -1, 1],
        !₂[3 / 4, 3 / 4, 1], !₂[3 / 4, -3 / 4, 1],
        !₂[-3 / 4, 3 / 4, 1], !₂[-3 / 4, -3 / 4, 1]] := rfl

/-- Regular 8-ray polyhedral cone in `ℝ³` witnessing non-existence of ideal-point suprema. -/
@[expose]
noncomputable def eightRayCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ProperCone.fgSpan eightRayGenerators

/-- Definitional equality for `ProperCone.eightRayCone`. -/
lemma eightRayCone_def : eightRayCone = ProperCone.fgSpan eightRayGenerators := rfl

private lemma abs_sum_mul_le {ι : Type*} [Fintype ι] {lam f g : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hfg : ∀ j, |f j| ≤ g j) : |∑ j, lam j * f j| ≤ ∑ j, lam j * g j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hlam j)]
  exact mul_le_mul_of_nonneg_left (hfg j) (hlam j)

private lemma mem_eightRayCone_ineq {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ eightRayCone) :
    0 ≤ w.ofLp 2 ∧ |w.ofLp 0| ≤ w.ofLp 2 ∧ |w.ofLp 1| ≤ w.ofLp 2 ∧
      |3 * w.ofLp 0 + w.ofLp 1| ≤ 3 * w.ofLp 2 ∧
      |3 * w.ofLp 0 - w.ofLp 1| ≤ 3 * w.ofLp 2 := by
  rw [eightRayCone_def, ProperCone.mem_fgSpan_iff] at hw
  obtain ⟨lam, hlam, rfl⟩ := hw
  have hgen : ∀ j : Fin 8, 0 ≤ (eightRayGenerators j).ofLp 2 ∧
      |(eightRayGenerators j).ofLp 0| ≤ (eightRayGenerators j).ofLp 2 ∧
      |(eightRayGenerators j).ofLp 1| ≤ (eightRayGenerators j).ofLp 2 ∧
      |3 * (eightRayGenerators j).ofLp 0 + (eightRayGenerators j).ofLp 1| ≤
        3 * (eightRayGenerators j).ofLp 2 ∧
      |3 * (eightRayGenerators j).ofLp 0 - (eightRayGenerators j).ofLp 1| ≤
        3 * (eightRayGenerators j).ofLp 2 := by
    intro j; fin_cases j <;> simp [eightRayGenerators_def] <;> norm_num
  have hsum2 : (∑ j, lam j • eightRayGenerators j).ofLp 2 =
      ∑ j, lam j * (eightRayGenerators j).ofLp 2 := by simp [Finset.sum_apply]
  have hsum0 : (∑ j, lam j • eightRayGenerators j).ofLp 0 =
      ∑ j, lam j * (eightRayGenerators j).ofLp 0 := by simp [Finset.sum_apply]
  have hsum1 : (∑ j, lam j • eightRayGenerators j).ofLp 1 =
      ∑ j, lam j * (eightRayGenerators j).ofLp 1 := by simp [Finset.sum_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum2]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hgen j).1
  · rw [hsum0, hsum2]; exact abs_sum_mul_le hlam fun j ↦ (hgen j).2.1
  · rw [hsum1, hsum2]; exact abs_sum_mul_le hlam fun j ↦ (hgen j).2.2.1
  · rw [hsum0, hsum1, hsum2]
    have hlin : 3 * ∑ j, lam j * (eightRayGenerators j).ofLp 0 +
        ∑ j, lam j * (eightRayGenerators j).ofLp 1 =
        ∑ j, lam j * (3 * (eightRayGenerators j).ofLp 0 + (eightRayGenerators j).ofLp 1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, Finset.mul_sum]
    refine (abs_sum_mul_le hlam fun j ↦ (hgen j).2.2.2.1).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [hsum0, hsum1, hsum2]
    have hlin : 3 * ∑ j, lam j * (eightRayGenerators j).ofLp 0 -
        ∑ j, lam j * (eightRayGenerators j).ofLp 1 =
        ∑ j, lam j * (3 * (eightRayGenerators j).ofLp 0 - (eightRayGenerators j).ofLp 1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, Finset.mul_sum]
    refine (abs_sum_mul_le hlam fun j ↦ (hgen j).2.2.2.2).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `ProperCone.eightRayCone` is a regular (both salient and solid) proper cone in `ℝ³`. -/
theorem eightRayCone_isRegular : eightRayCone.IsRegular := by
  refine ⟨fun {w} hw hnw ↦ ?_, ⟨!₂[0, 0, 1], mem_interior.mpr ⟨Metric.ball !₂[0, 0, 1] (1 / 4),
    fun z hz ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩⟩
  · have h1 := (mem_eightRayCone_ineq hw).1
    have h2 := (mem_eightRayCone_ineq hnw).1
    rw [WithLp.ofLp_neg, Pi.neg_apply] at h2
    have hz2 : w.ofLp 2 = 0 := by linarith
    have hb0 := (mem_eightRayCone_ineq hw).2.1
    have hb1 := (mem_eightRayCone_ineq hw).2.2.1
    rw [hz2, abs_nonpos_iff] at hb0 hb1
    ext i; fin_cases i <;> simp [hb0, hb1, hz2]
  · change z ∈ eightRayCone
    rw [eightRayCone_def, ProperCone.mem_fgSpan_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h0 : |z.ofLp 0| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (z - !₂[0, 0, 1]) 0).trans_lt hz
      simpa [Real.norm_eq_abs] using h
    have h1 : |z.ofLp 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (z - !₂[0, 0, 1]) 1).trans_lt hz
      simpa [Real.norm_eq_abs] using h
    have h2 : |z.ofLp 2 - 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (z - !₂[0, 0, 1]) 2).trans_lt hz
      simpa [Real.norm_eq_abs] using h
    have hz2 : 3 / 4 < z.ofLp 2 := (abs_lt.mp h2).1 |> fun h ↦ by linarith
    let lam : Fin 8 → ℝ := ![z.ofLp 2 / 4 + z.ofLp 0 / 2, z.ofLp 2 / 4 - z.ofLp 0 / 2,
      z.ofLp 2 / 4 + z.ofLp 1 / 2, z.ofLp 2 / 4 - z.ofLp 1 / 2, 0, 0, 0, 0]
    refine ⟨lam, fun j ↦ ?_, ?_⟩
    · have ha0 := abs_lt.mp h0
      have ha1 := abs_lt.mp h1
      fin_cases j <;> simp [lam] <;> linarith
    · ext i; fin_cases i <;>
        simp [lam, eightRayGenerators_def, Fin.sum_univ_eight] <;> ring

end ProperCone

namespace PointedCone

/-- **3D 8-ray non-existence witness**: in `ℝ³` ordered by `ProperCone.eightRayCone`, the two-point
family `![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]]` admits no ideal-point supremum. -/
theorem eightRayCone_no_vsup_witness :
    ProperCone.eightRayCone.toPointedCone.vsupSet
      (![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 3)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro V hV
  rw [mem_vsupSet_iff, isVectorSup_iff] at hV
  -- Step 1: Lower bound `V.ofLp 2 ≥ 1 / 6` from `V ∈ C_8` and `V - y ∈ C_8`.
  have hV0 : V ∈ ProperCone.eightRayCone := by
    have h0 := hV.1 0
    rw [coneLe_iff] at h0
    have hzero : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by ext i; fin_cases i <;> simp
    simpa [hzero] using h0
  have hV1 : V - !₂[1 / 4, -1 / 4, 0] ∈ ProperCone.eightRayCone := by
    have h1 := hV.1 1
    rw [coneLe_iff] at h1
    simpa using h1
  have hb0 := (ProperCone.mem_eightRayCone_ineq hV0).2.2.2.2
  have hb1 := (ProperCone.mem_eightRayCone_ineq hV1).2.2.2.2
  have hlb : 3 * V.ofLp 0 - V.ofLp 1 ≤ 3 * V.ofLp 2 := (abs_le.mp hb0).2
  have hub : -(3 * (V.ofLp 0 - 1 / 4) - (V.ofLp 1 - (-1 / 4))) ≤ 3 * (V.ofLp 2 - 0) := by
    have hb1_l := (abs_le.mp hb1).1
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hb1_l
    linarith
  have hV2_ge : 1 / 6 ≤ V.ofLp 2 := by linarith [hlb, hub]
  -- Step 2: Pin `V = a₃ = (1/8, -1/8, 1/6)` by comparing against the common upper bound `a₃`.
  let a₃ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 8, -1 / 8, 1 / 6]
  have ha₃_ub : ∀ θ : Fin 2, ProperCone.eightRayCone.toPointedCone.ConeLe
      ((![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]] : Fin 2 → _) θ) a₃ := by
    intro θ
    fin_cases θ
    · rw [coneLe_iff]; change _ ∈ ProperCone.eightRayCone
      rw [ProperCone.eightRayCone_def, ProperCone.mem_fgSpan_iff]
      refine ⟨![0, 0, 0, 0, 0, 1 / 6, 0, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
      ext i; fin_cases i <;>
        simp [a₃, ProperCone.eightRayGenerators_def, Fin.sum_univ_eight] <;> norm_num
    · rw [coneLe_iff]; change _ ∈ ProperCone.eightRayCone
      rw [ProperCone.eightRayCone_def, ProperCone.mem_fgSpan_iff]
      refine ⟨![0, 0, 0, 0, 0, 0, 1 / 6, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
      ext i; fin_cases i <;>
        simp [a₃, ProperCone.eightRayGenerators_def, Fin.sum_univ_eight] <;> norm_num
  have hVa₃ : a₃ - V ∈ ProperCone.eightRayCone := hV.2 a₃ ha₃_ub
  have ha₃_ineq := ProperCone.mem_eightRayCone_ineq hVa₃
  have hsub2 : a₃.ofLp 2 - V.ofLp 2 = (a₃ - V).ofLp 2 := rfl
  have hsub0 : a₃.ofLp 0 - V.ofLp 0 = (a₃ - V).ofLp 0 := rfl
  have hsub1 : a₃.ofLp 1 - V.ofLp 1 = (a₃ - V).ofLp 1 := rfl
  have ha₃_2 : (a₃ - V).ofLp 2 = 0 := by
    have ha3_2_val : a₃.ofLp 2 = 1 / 6 := by simp [a₃]
    linarith [hV2_ge, ha₃_ineq.1, ha3_2_val, hsub2]
  have hVeq : V = a₃ := by
    have hb₀ := ha₃_ineq.2.1
    have hb₁ := ha₃_ineq.2.2.1
    rw [ha₃_2, abs_nonpos_iff] at hb₀ hb₁
    have hv0 : V.ofLp 0 = a₃.ofLp 0 := by linarith [hb₀, hsub0]
    have hv1 : V.ofLp 1 = a₃.ofLp 1 := by linarith [hb₁, hsub1]
    have hv2 : V.ofLp 2 = a₃.ofLp 2 := by linarith [ha₃_2, hsub2]
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  -- Step 3: Derive contradiction from the incompatible common upper bound `a₁ = (1/4, 0, 1/4)`.
  let a₁ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 4, 0, 1 / 4]
  have ha₁_ub : ∀ θ : Fin 2, ProperCone.eightRayCone.toPointedCone.ConeLe
      ((![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]] : Fin 2 → _) θ) a₁ := by
    intro θ
    fin_cases θ
    · rw [coneLe_iff]; change _ ∈ ProperCone.eightRayCone
      rw [ProperCone.eightRayCone_def, ProperCone.mem_fgSpan_iff]
      refine ⟨![1 / 4, 0, 0, 0, 0, 0, 0, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
      ext i; fin_cases i <;> simp [a₁, ProperCone.eightRayGenerators_def, Fin.sum_univ_eight]
    · rw [coneLe_iff]; change _ ∈ ProperCone.eightRayCone
      rw [ProperCone.eightRayCone_def, ProperCone.mem_fgSpan_iff]
      refine ⟨![0, 0, 1 / 4, 0, 0, 0, 0, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
      ext i; fin_cases i <;>
        simp [a₁, ProperCone.eightRayGenerators_def, Fin.sum_univ_eight]; norm_num
  have hVa₁ : a₁ - a₃ ∈ ProperCone.eightRayCone := hVeq ▸ hV.2 a₁ ha₁_ub
  have hbad := (abs_le.mp (ProperCone.mem_eightRayCone_ineq hVa₁).2.2.2.1).2
  simp [a₁, a₃] at hbad
  norm_num at hbad

/-- **Planar halfspace non-uniqueness witness**: in `ℝ²` ordered by `ProperCone.planarHalfspace`,
both `!₂[2, 0]` and `!₂[2, 7]` are distinct ideal-point suprema of `![!₂[1, 5], !₂[2, -3]]`. -/
theorem planarHalfspace_nonunique_vsup_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 5], !₂[2, -3]]
    !₂[2, 0] ∈ ProperCone.planarHalfspace.toPointedCone.vsupSet x ∧
      !₂[2, 7] ∈ ProperCone.planarHalfspace.toPointedCone.vsupSet x ∧
      (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 7] := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [mem_vsupSet_iff, isVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
    · fin_cases θ <;> simp [coneLe_iff, ProperCone.mem_planarHalfspace_iff]
    · have h1 := hA 1
      simpa [coneLe_iff, ProperCone.mem_planarHalfspace_iff] using h1
  · rw [mem_vsupSet_iff, isVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
    · fin_cases θ <;> simp [coneLe_iff, ProperCone.mem_planarHalfspace_iff]
    · have h1 := hA 1
      simpa [coneLe_iff, ProperCone.mem_planarHalfspace_iff] using h1
  · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    norm_num at h1

end PointedCone

end OrthantAndWitnesses
