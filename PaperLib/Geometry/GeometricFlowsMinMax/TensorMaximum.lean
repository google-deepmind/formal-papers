module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hamilton's Tensor Maximum Principle and 3D Ricci Pinching Preservation

This module establishes:
1. **Spatial minimum Laplacian for symmetric `(0, 2)`-tensors**
   (`bilinTensorLaplacian_nonneg_of_nonneg_of_apply_self_eq_zero`), via a smooth vector field `V`
   with `V x = v` and `∇V|_x = 0`.
2. **Continuous minimum Rayleigh quotient** (`minRayleigh`, `continuousOn_minRayleigh`).
3. **Hamilton's symmetric `(0, 2)`-tensor maximum principle** (`tensor_nonneg_of_perturbation_ineq`,
   `tensor_nonneg_of_null_eigenvector`) on compact boundaryless manifolds.
4. **Hamilton 1982, Theorem 9.4 (3D Ricci pinching preservation)**: along a smooth 3D Ricci flow
   with `R > 0`, any pinching `Ric ≥ ε R g` (`0 < ε ≤ 1 / 3`) is preserved
   (`IsSmoothRicciFlowOn.ricci_pinching_preserved_on_Ico`, `ricci_pinching_preserved`).
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module
  Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 2. Symmetric Bilinear Forms, Minimum Rayleigh Quotient, and Spatial Minimum Laplacian -/

section SpatialMinimumLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A symmetric positive-semidefinite bilinear form vanishing on `(v, v)` annihilates `v`. -/
theorem symm_apply_eq_zero_of_nonneg_of_apply_self_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ a b, B a b = B b a)
    (hnn : ∀ w, 0 ≤ B w w) {v : V} (hv : B v v = 0) (w : V) :
    B w v = 0 := by
  by_contra hne
  have hquad : ∀ s : ℝ, 0 ≤ 2 * s * B w v + s ^ 2 * B w w := fun s ↦ by
    have h := hnn (v + s • w)
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hv, hsymm v w] at h
    nlinarith
  by_cases hww : B w w = 0
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hquad 1; rw [hww] at this; linarith
    · have := hquad (-1); rw [hww] at this; linarith
  · have hww_pos : 0 < B w w := lt_of_le_of_ne (hnn w) (Ne.symm hww)
    have hq := hquad (-B w v / B w w)
    rw [show 2 * (-B w v / B w w) * B w v + (-B w v / B w w) ^ 2 * B w w =
        -(B w v) ^ 2 / B w w by field_simp [hww_pos.ne']; ring] at hq
    linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hne)) hww_pos]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Prescribed value and vanishing covariant derivative at a point**: for any `x : M` and
`v : TangentSpace I x`, there exists a smooth global vector field `V` with `V x = v` and
`∇V|_x = 0`. -/
theorem exists_contMDiff_section_eq_and_leviCivita_eq_zero (x : M) (v : TangentSpace I x) :
    ∃ V : Π y : M, TangentSpace I y, CMDiff ∞ (T% V) ∧ V x = v ∧
      leviCivitaConnection I M V x = 0 := by
  obtain ⟨V₀, hV₀, hV₀x⟩ := exists_contMDiff_section_eq I E ∞ v
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hS : ∀ i, ∃ S : Π y : M, TangentSpace I y, CMDiff ∞ (T% S) ∧ S x = b i :=
    fun i ↦ exists_contMDiff_section_eq I E ∞ (b i)
  choose S hS_sm hSx using hS
  have hf : ∀ i, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f x = 0 ∧
      mvfderiv I f x = -((innerSL ℝ (b i)).comp (leviCivitaConnection I M V₀ x)) := fun i ↦ by
    obtain ⟨f, hf_sm, -, -, hfx, hfd⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I)
      x (0 : ℝ) (-((innerSL ℝ (b i)).comp (leviCivitaConnection I M V₀ x))) Filter.univ_mem
    exact ⟨f, hf_sm, hfx, hfd⟩
  choose f hf_sm hfx hfd using hf
  let V : Π y : M, TangentSpace I y := fun y ↦ V₀ y + ∑ i, f i y • S i y
  have hV_sm : CMDiff ∞ (T% V) :=
    hV₀.add_section (ContMDiff.sum_section fun i _ ↦ (hf_sm i).smul_section (hS_sm i))
  have hVx : V x = v := by
    simp only [V, hV₀x, hfx, zero_smul, Finset.sum_const_zero, add_zero]
  have hcov : leviCivitaConnection I M V x = 0 := by
    ext u
    have hsum_sm : CMDiff ∞ (T% (fun y ↦ ∑ i, f i y • S i y)) :=
      ContMDiff.sum_section fun i _ ↦ (hf_sm i).smul_section (hS_sm i)
    have hadd := (leviCivitaConnection I M).isCovariantDerivativeOn.add
      (hV₀.mdifferentiableAt (by simp)) (hsum_sm.mdifferentiableAt (by simp)) (mem_univ x)
    have hsum_cov : ∀ (s : Finset (Fin (finrank ℝ (TangentSpace I x)))),
        leviCivitaConnection I M (fun y ↦ ∑ i ∈ s, f i y • S i y) x u =
          ∑ i ∈ s, (mvfderiv I (f i) x u • S i x +
            f i x • leviCivitaConnection I M (S i) x u) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
          ((leviCivitaConnection I M).isCovariantDerivativeOn.zero (mem_univ x))
      | insert i t hi ih =>
        have ht_sm : CMDiff ∞ (T% (fun y ↦ ∑ j ∈ t, f j y • S j y)) :=
          ContMDiff.sum_section fun j _ ↦ (hf_sm j).smul_section (hS_sm j)
        have hi_sm : CMDiff ∞ (T% (fun y ↦ f i y • S i y)) := (hf_sm i).smul_section (hS_sm i)
        have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
          ((leviCivitaConnection I M).isCovariantDerivativeOn.add
            (hi_sm.mdifferentiableAt (by simp)) (ht_sm.mdifferentiableAt (by simp)) (mem_univ x))
        have h2 := (leviCivitaConnection I M).isCovariantDerivativeOn.leibniz_apply
          ((hS_sm i).mdifferentiableAt (by simp)) ((hf_sm i).mdifferentiableAt (by simp)) u
          (mem_univ x)
        have hfun_eq : (fun y ↦ ∑ j ∈ insert i t, f j y • S j y) =
            (fun y ↦ f i y • S i y) + (fun y ↦ ∑ j ∈ t, f j y • S j y) :=
          funext fun y ↦ Finset.sum_insert hi
        rw [hfun_eq, h1, add_apply,
          show (fun y ↦ f i y • S i y) = f i • S i from rfl, h2, ih, Finset.sum_insert hi]
        abel
    have hV_u := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u) hadd
    simp only [add_apply, hsum_cov Finset.univ, hfx, zero_smul, add_zero, hfd, hSx,
      neg_apply, ContinuousLinearMap.comp_apply, neg_smul, Finset.sum_neg_distrib] at hV_u
    have hrepr : ∑ i, inner ℝ (b i) (leviCivitaConnection I M V₀ x u) • b i =
        leviCivitaConnection I M V₀ x u := b.sum_repr' _
    have hV_u' : leviCivitaConnection I M V x u =
        leviCivitaConnection I M V₀ x u +
          -∑ i, inner ℝ (b i) (leviCivitaConnection I M V₀ x u) • b i := hV_u
    rw [hV_u', hrepr, add_neg_cancel, zero_apply]
  exact ⟨V, hV_sm, hVx, hcov⟩

/-- **Spatial minimum Laplacian for symmetric `(0, 2)`-tensors**: if `S` is a smooth symmetric
positive-semidefinite `(0, 2)`-tensor on a boundaryless manifold `M` with `S x v v = 0`, then
`0 ≤ bilinTensorLaplacian I M S x v v`. -/
theorem bilinTensorLaplacian_nonneg_of_nonneg_of_apply_self_eq_zero [I.Boundaryless]
    {S : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S))
    (hsymm : ∀ y (a c : TangentSpace I y), S y a c = S y c a)
    (hnn : ∀ y (w : TangentSpace I y), 0 ≤ S y w w)
    {x : M} {v : TangentSpace I x} (hv : S x v v = 0) :
    0 ≤ bilinTensorLaplacian I M S x v v := by
  obtain ⟨V, hV, hVx, hcovV⟩ := exists_contMDiff_section_eq_and_leviCivita_eq_zero (I := I) x v
  let φ : M → ℝ := fun y ↦ S y (V y) (V y)
  have hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ := fun y ↦
    (contMDiffAt_totalSpace_iff.mp
      (((hS y).clm_bundle_apply (hV y)).clm_bundle_apply
        (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hV y))).2
  have hmin : IsLocalMin φ x := Eventually.of_forall fun y ↦ by
    change S x (V x) (V x) ≤ S y (V y) (V y); rw [hVx, hv]; exact hnn y (V y)
  have hlap_nn : 0 ≤ laplaceBeltrami I φ x :=
    laplaceBeltrami_nonneg_of_isLocalMin ((hφ_sm.of_le (m := 2) (by simp)) x)
      BoundarylessManifold.isInteriorPoint hmin
  have hnull : ∀ w : TangentSpace I x, S x w v = 0 :=
    symm_apply_eq_zero_of_nonneg_of_apply_self_eq_zero (S x) (hsymm x) (hnn x) hv
  have hlap_eq : laplaceBeltrami I φ x = bilinTensorLaplacian I M S x v v := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [laplaceBeltrami_eq_sum_hessian I φ x b, bilinTensorLaplacian_eq_sum I M S x b]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hhess := hessian_apply_eq_mvfderiv_sub x ((hφ_sm.of_le (m := 2) (by simp)) x) Y Y
      (hY.mdifferentiableAt (by simp))
    rw [hYx] at hhess
    have hfirst : (fun y ↦ mvfderiv I φ y (Y y)) = fun y ↦
        bilinTensorConn I M S y (Y y) (V y) (V y) +
          2 * S y (leviCivitaConnection I M V y (Y y)) (V y) := by
      funext y
      have hba := bilinTensorConn_apply I M ((hS y).mdifferentiableAt (by simp))
        (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) (Y y)
      rw [hsymm y (V y) (leviCivitaConnection I M V y (Y y))] at hba
      change mvfderiv I (fun z ↦ S z (V z) (V z)) y (Y y) = _; linarith
    have hba_x := bilinTensorConn_apply I M ((hS x).mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
      (leviCivitaConnection I M Y x (b i))
    rw [hVx, hcovV, zero_apply, map_zero, zero_apply, map_zero, sub_zero, sub_zero] at hba_x
    have hβ : CMDiff ∞ (bilinTensorSection I M (fun y ↦ bilinTensorConn I M S y (Y y))) :=
      (bilinTensorConn I M).contMDiff_apply hY hS
    have hterm1 : mvfderiv I (fun y ↦ bilinTensorConn I M S y (Y y) (V y) (V y)) x (b i) =
        bilinTensorConn I M (fun y ↦ bilinTensorConn I M S y (Y y)) x (b i) v v := by
      have h1 := bilinTensorConn_apply I M ((hβ x).mdifferentiableAt (by simp))
        (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) (b i)
      rw [hVx, hcovV, zero_apply, map_zero, zero_apply, map_zero] at h1; linarith
    have hWY : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M V y (Y y))) :=
      (leviCivitaConnection I M).contMDiff_apply hY hV
    have hterm2 : mvfderiv I (fun y ↦ 2 * S y (leviCivitaConnection I M V y (Y y)) (V y)) x
        (b i) = 0 := by
      have hsmul : (fun y ↦ 2 * S y (leviCivitaConnection I M V y (Y y)) (V y)) =
          (2 : ℝ) • fun y ↦ S y (leviCivitaConnection I M V y (Y y)) (V y) :=
        funext fun _ ↦ rfl
      rw [hsmul, mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h2 := bilinTensorConn_apply I M ((hS x).mdifferentiableAt (by simp))
        (hWY.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) (b i)
      rw [hVx, hcovV, zero_apply, map_zero, zero_apply, map_zero, zero_apply,
        hnull (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M V y (Y y)) x (b i))]
        at h2
      have hzero : mvfderiv I (fun y ↦ S y (leviCivitaConnection I M V y (Y y)) (V y)) x
          (b i) = 0 := by linarith
      rw [hzero, mul_zero]
    have hmd1 : MDiffAt (fun y ↦ bilinTensorConn I M S y (Y y) (V y) (V y)) x :=
      (contMDiffAt_totalSpace_iff.mp (((hβ x).clm_bundle_apply (hV x)).clm_bundle_apply
        (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hV x))).2.mdifferentiableAt (by simp)
    have hmd2 : MDiffAt (fun y ↦ 2 * S y (leviCivitaConnection I M V y (Y y)) (V y)) x :=
      (contMDiffAt_const.mul (contMDiffAt_totalSpace_iff.mp (((hS x).clm_bundle_apply (hWY x))
        |>.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hV x))).2
      ).mdifferentiableAt (by simp)
    have hadd_d := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i))
      (mvfderiv_fun_add hmd1 hmd2)
    simp only [add_apply] at hadd_d
    have hsec := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T v v)
      (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
        (leviCivitaConnection I M) hS x hY (b i))
    rw [hYx] at hsec
    simp only [sub_apply] at hsec
    rw [hhess, hfirst, hadd_d, hterm1, hterm2, add_zero, ← hba_x, hsec]
  linarith

end SpatialMinimumLaplacian

section MinRayleigh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Minimum Rayleigh quotient `inf { S(v, v) | g(v, v) = 1 }` of a bilinear form `S` with
respect to a Riemannian metric `g` on `TangentSpace I x`. -/
def minRayleigh
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  sInf ((fun v : TangentSpace I x ↦ S x v v) '' {v : TangentSpace I x | g.inner x v v = 1})

private theorem isCompact_unitSphere_metric (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    IsCompact {v : TangentSpace I x | g.inner x v v = 1} ∧
      {v : TangentSpace I x | g.inner x v v = 1}.Nonempty := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have heq : {v : TangentSpace I x | g.inner x v v = 1} =
      Metric.sphere (0 : TangentSpace I x) 1 := by
    ext v; simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    change ⟪v, v⟫_ℝ = 1 ↔ ‖v‖ = 1
    rw [real_inner_self_eq_norm_sq, sq_eq_one_iff]
    exact ⟨fun h ↦ h.elim id fun h' ↦ by linarith [norm_nonneg v], Or.inl⟩
  rw [heq]; refine ⟨isCompact_sphere 0 1, ?_⟩
  have hnt : Nontrivial (TangentSpace I x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_tangentSpace]; omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I x)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

/-- `minRayleigh` is attained by a `g`-unit vector when `1 ≤ finrank ℝ E`. -/
theorem exists_unit_apply_eq_minRayleigh (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    ∃ v : TangentSpace I x, g.inner x v v = 1 ∧ S x v v = minRayleigh g S x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hcomp, hne⟩ := isCompact_unitSphere_metric hdim g x
  have hcont : Continuous (fun v : TangentSpace I x ↦ S x v v) :=
    isBoundedBilinearMap_apply.continuous.comp ((S x).continuous.prodMk continuous_id)
  obtain ⟨v, hv, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨v, hv, le_antisymm ?_ (csInf_le (hcomp.image hcont).bddBelow ⟨v, hv, rfl⟩)⟩
  exact le_csInf (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw)

/-- `minRayleigh` of the zero bilinear form is `0`. -/
@[simp]
theorem minRayleigh_zero (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    minRayleigh g 0 x = 0 := by
  obtain ⟨v, _, hv⟩ := exists_unit_apply_eq_minRayleigh hdim g 0 x
  simpa using hv.symm

/-- `minRayleigh g S x ≤ S x v v` for every `g`-unit vector `v`. -/
theorem minRayleigh_le_apply (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    {v : TangentSpace I x} (hv : g.inner x v v = 1) :
    minRayleigh g S x ≤ S x v v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hcomp, _⟩ := isCompact_unitSphere_metric hdim g x
  have hcont : Continuous (fun w : TangentSpace I x ↦ S x w w) :=
    isBoundedBilinearMap_apply.continuous.comp ((S x).continuous.prodMk continuous_id)
  exact csInf_le (hcomp.image hcont).bddBelow ⟨v, hv, rfl⟩

/-- Scaling characterization: `minRayleigh g S x * g.inner x v v ≤ S x v v` for all `v`. -/
theorem minRayleigh_mul_inner_le (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (v : TangentSpace I x) :
    minRayleigh g S x * g.inner x v v ≤ S x v v := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < g.inner x v v := by
      change 0 < ⟪v, v⟫_ℝ; rw [real_inner_self_eq_norm_sq]; positivity
    let c : ℝ := (Real.sqrt (g.inner x v v))⁻¹
    have hunit : g.inner x (c • v) (c • v) = 1 := by
      simp only [map_smul, smul_apply, smul_eq_mul, c]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle := minRayleigh_le_apply hdim g S x hunit
    simp only [map_smul, smul_apply, smul_eq_mul, c] at hle
    have hc2 : (Real.sqrt (g.inner x v v))⁻¹ * ((Real.sqrt (g.inner x v v))⁻¹ * S x v v) =
        S x v v / g.inner x v v := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, div_eq_inv_mul]
    rw [hc2, le_div_iff₀ hpos] at hle; exact hle

/-- Positivity/nonnegativity equivalence for `minRayleigh`. -/
theorem minRayleigh_nonneg_iff (hdim : 1 ≤ finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    0 ≤ minRayleigh g S x ↔ ∀ v : TangentSpace I x, 0 ≤ S x v v := by
  constructor
  · intro h v
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    have hgv : 0 ≤ g.inner x v v := by
      change 0 ≤ ⟪v, v⟫_ℝ; rw [real_inner_self_eq_norm_sq]; positivity
    exact le_trans (mul_nonneg h hgv) (minRayleigh_mul_inner_le hdim g S x v)
  · intro h
    obtain ⟨v, _, hv⟩ := exists_unit_apply_eq_minRayleigh hdim g S x
    rw [← hv]; exact h v

omit [FiniteDimensional ℝ E] in
private theorem continuousWithinAt_sInf_quot {X : Type*} [TopologicalSpace X] {s : Set X}
    {q₀ : X} (hq₀ : q₀ ∈ s) {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {B G : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContinuousWithinAt B s q₀) (hG : ContinuousWithinAt G s q₀)
    (hG0 : ∀ u ∈ K, G q₀ u u ≠ 0)
    (hbd : ∀ q ∈ s, BddBelow ((fun u : E ↦ B q u u / G q u u) '' K)) :
    ContinuousWithinAt (fun q ↦ sInf ((fun u : E ↦ B q u u / G q u u) '' K)) s q₀ := by
  have hev {F : X → E →L[ℝ] E →L[ℝ] ℝ} (hF : ContinuousWithinAt F s q₀) (u : E) :
      ContinuousWithinAt (fun p : X × E ↦ F p.1 p.2 p.2) (s ×ˢ K) (q₀, u) := by
    have h1 : ContinuousWithinAt (fun p : X × E ↦ (F p.1, p.2)) (s ×ˢ K) (q₀, u) :=
      (hF.comp (s := s ×ˢ K) (f := Prod.fst) continuousWithinAt_fst
        (fun _ hp ↦ hp.1)).prodMk continuousWithinAt_snd
    have h2 : ContinuousWithinAt (fun p : X × E ↦ (F p.1 p.2, p.2)) (s ×ˢ K) (q₀, u) :=
      (isBoundedBilinearMap_apply.continuous.continuousAt.comp_continuousWithinAt h1).prodMk
        continuousWithinAt_snd
    exact isBoundedBilinearMap_apply.continuous.continuousAt.comp_continuousWithinAt h2
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have htube : ∀ u : E, ∃ Vq ∈ 𝓝[s] q₀, ∃ Vu ∈ 𝓝 u, u ∈ K →
      ∀ q ∈ Vq, ∀ w ∈ Vu ∩ K, |B q w w / G q w w - B q₀ w w / G q₀ w w| < ε / 2 := by
    intro u
    by_cases hu : u ∈ K
    · have hQ := (hev hB u).div (hev hG u) (hG0 u hu)
      have hmem : {p : X × E |
          |B p.1 p.2 p.2 / G p.1 p.2 p.2 - B q₀ u u / G q₀ u u| < ε / 4} ∈
          𝓝[s] q₀ ×ˢ 𝓝[K] u := by
        rw [← nhdsWithin_prod_eq]
        exact Filter.mem_of_superset
          (hQ (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 4)))
          fun p hp ↦ by
            change |B p.1 p.2 p.2 / G p.1 p.2 p.2 - B q₀ u u / G q₀ u u| < ε / 4
            simpa only [Set.mem_preimage, Pi.div_apply, Metric.mem_ball, Real.dist_eq] using hp
      obtain ⟨Vq, hVq, Vk, hVk, hsub_vk⟩ := Filter.mem_prod_iff.mp hmem
      obtain ⟨Vu, hVu, hVu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hVk
      refine ⟨Vq ∩ s, Filter.inter_mem hVq self_mem_nhdsWithin, Vu, hVu,
        fun _ q hq w hw ↦ ?_⟩
      have hwK : w ∈ Vk := hVu_sub ⟨hw.1, hw.2⟩
      have h1 : |B q w w / G q w w - B q₀ u u / G q₀ u u| < ε / 4 :=
        Set.mem_ofPred_eq.mp (hsub_vk (show (q, w) ∈ Vq ×ˢ Vk from ⟨hq.1, hwK⟩))
      have h2 : |B q₀ w w / G q₀ w w - B q₀ u u / G q₀ u u| < ε / 4 :=
        Set.mem_ofPred_eq.mp
          (hsub_vk (show (q₀, w) ∈ Vq ×ˢ Vk from ⟨mem_of_mem_nhdsWithin hq₀ hVq, hwK⟩))
      have htri := abs_sub_le (B q w w / G q w w)
        (B q₀ u u / G q₀ u u) (B q₀ w w / G q₀ w w)
      rw [abs_sub_comm (B q₀ u u / G q₀ u u)] at htri; linarith
    · exact ⟨s, self_mem_nhdsWithin, Set.univ, Filter.univ_mem, fun h ↦ (hu h).elim⟩
  choose Vq hVq Vu hVu hdiff using htube
  obtain ⟨F, hFK, hF_fin, hFcov⟩ := hK_comp.elim_finite_subcover_image
    (fun u _ ↦ isOpen_interior) fun u hu ↦
      mem_biUnion hu (mem_interior_iff_mem_nhds.mpr (hVu u))
  filter_upwards [Filter.inter_mem
    ((Filter.biInter_mem hF_fin).mpr fun u _ ↦ hVq u)
    self_mem_nhdsWithin] with q hq
  have hunif : ∀ w ∈ K, |B q w w / G q w w - B q₀ w w / G q₀ w w| < ε / 2 := by
    intro w hw; obtain ⟨u, huF, hwu⟩ := mem_iUnion₂.mp (hFcov hw)
    exact hdiff u (hFK huF) q (mem_iInter₂.mp hq.1 u huF) w ⟨interior_subset hwu, hw⟩
  have hle1 : sInf ((fun w ↦ B q w w / G q w w) '' K) - ε / 2 ≤
      sInf ((fun w ↦ B q₀ w w / G q₀ w w) '' K) :=
    le_csInf (hK_ne.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      linarith [csInf_le (hbd q hq.2) ⟨w, hw, rfl⟩, (abs_lt.mp (hunif w hw)).2])
  have hle2 : sInf ((fun w ↦ B q₀ w w / G q₀ w w) '' K) - ε / 2 ≤
      sInf ((fun w ↦ B q w w / G q w w) '' K) :=
    le_csInf (hK_ne.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      linarith [csInf_le (hbd q₀ hq₀) ⟨w, hw, rfl⟩, (abs_lt.mp (hunif w hw)).1])
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Joint continuity of `minRayleigh`** for continuous families of metrics and bilinear forms. -/
theorem continuousOn_minRayleigh (hdim : 1 ≤ finrank ℝ E) {s : Set ℝ}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {S : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ))
    (hS : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S q.1 q.2)) (s ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ minRayleigh (g q.1) (S q.1) q.2) (s ×ˢ Set.univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let e := trivializationAt E (TangentSpace I) x₀
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
  let U : Set M := e.baseSet ∩ eB.baseSet
  have hx₀U : x₀ ∈ U :=
    ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
  let K : Set E := Metric.sphere (0 : E) 1
  have hK_ne : K.Nonempty := by
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact ⟨‖u‖⁻¹ • u, by
      simp [K, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
  let G : (ℝ × M) → E →L[ℝ] E →L[ℝ] ℝ :=
    fun q ↦ (eB ⟨q.2, (g q.1).inner q.2⟩).2
  let B : (ℝ × M) → E →L[ℝ] E →L[ℝ] ℝ :=
    fun q ↦ (eB ⟨q.2, S q.1 q.2⟩).2
  have hG_cont : ContinuousWithinAt G (s ×ˢ U) (t₀, x₀) :=
    ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))).mp
      ((hg.mono (prod_mono subset_rfl (subset_univ _))) (t₀, x₀) ⟨ht₀, hx₀U⟩)).2
  have hB_cont : ContinuousWithinAt B (s ×ˢ U) (t₀, x₀) :=
    ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (S q.1 q.2))).mp
      ((hS.mono (prod_mono subset_rfl (subset_univ _))) (t₀, x₀) ⟨ht₀, hx₀U⟩)).2
  have hcoord (T : (ℝ × M) → Π y : M,
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      {q : ℝ × M} (hq : q.2 ∈ U) (u : E) :
      (eB ⟨q.2, T q q.2⟩).2 u u = T q q.2 (e.symmL ℝ q.2 u) (e.symmL ℝ q.2 u) := by
    let e₁ :=
      trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
    have hq₁ : q.2 ∈ e₁.baseSet := by
      have hsrc : TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          q.2 (T q q.2) ∈ eB.source := eB.mem_source.mpr hq.2
      exact (eB.mem_source.mp hsrc).2
    have step1 : (eB ⟨q.2, T q q.2⟩).2 u =
        e₁.continuousLinearMapAt ℝ q.2 (T q q.2 (e.symmL ℝ q.2 u)) := rfl
    rw [step1, e₁.continuousLinearMapAt_apply ℝ, e₁.linearMapAt_apply]
    simp only [hq₁, ↓reduceIte]
    change (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).continuousLinearMapAt ℝ q.2
      (T q q.2 (e.symmL ℝ q.2 u) (e.symmL ℝ q.2 u)) = _
    simp [Bundle.Trivial.eq_trivialization]
  have hsymm_ne : ∀ (y : M) (hy : y ∈ e.baseSet) (u : E), u ≠ 0 → e.symmL ℝ y u ≠ 0 :=
    fun y hy u hu0 h ↦ hu0 (by
      have h1 : e.symm y u = 0 := by rwa [e.symmL_apply hy] at h
      have h2 : (e ⟨y, e.symm y u⟩).2 = u := congrArg Prod.snd (e.apply_mk_symm hy u)
      rw [h1] at h2
      exact h2.symm.trans (map_zero (e.linearEquivAt ℝ y hy)))
  have hG_pos : ∀ {q : ℝ × M}, q.2 ∈ U → ∀ u ∈ K, 0 < G q u u := fun {q} hq u hu ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
    rw [hcoord (fun p ↦ (g p.1).inner) hq u]
    have hu0 : u ≠ 0 := by intro h; simp [K, h] at hu
    have hv0 : e.symmL ℝ q.2 u ≠ 0 := hsymm_ne q.2 hq.1 u hu0
    change 0 < ⟪e.symmL ℝ q.2 u, e.symmL ℝ q.2 u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; positivity
  have hset_eq : ∀ q : ℝ × M, q.2 ∈ U →
      (fun v : TangentSpace I q.2 ↦ S q.1 q.2 v v) ''
          {v | (g q.1).inner q.2 v v = 1} = (fun u : E ↦ B q u u / G q u u) '' K := by
    intro q hq
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 : (g q.1).inner q.2 v v = 1 := hv
      have hv0 : v ≠ 0 := fun h ↦ by
        rw [h, show (g q.1).inner q.2 0 0 = 0 from map_zero _] at hv1; norm_num at hv1
      let w : E := (e ⟨q.2, v⟩).2
      have hw0 : w ≠ 0 := fun h ↦ hv0 ((e.linearEquivAt ℝ q.2 hq.1).injective
        (by change w = (e.linearEquivAt ℝ q.2 hq.1) 0; rw [h, map_zero]))
      let u : E := ‖w‖⁻¹ • w
      refine ⟨u, by simp [K, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)], ?_⟩
      have hsym : e.symmL ℝ q.2 u = ‖w‖⁻¹ • v := by
        rw [map_smul, e.symmL_apply hq.1]; congr 1; exact e.symm_apply_apply_mk hq.1 v
      dsimp only
      rw [hcoord (fun p ↦ S p.1) hq u, hcoord (fun p ↦ (g p.1).inner) hq u, hsym]
      simp only [map_smul, smul_apply, smul_eq_mul, hv1, mul_one]
      have hnw : ‖w‖⁻¹ * ‖w‖⁻¹ ≠ 0 := mul_ne_zero
        (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) (inv_ne_zero (norm_ne_zero_iff.mpr hw0))
      field_simp [hnw]
    · rintro ⟨u, hu, rfl⟩
      have hpos := hG_pos hq u hu
      let c : ℝ := (Real.sqrt (G q u u))⁻¹
      let v : TangentSpace I q.2 := c • e.symmL ℝ q.2 u
      refine ⟨v, ?_, ?_⟩
      · change (g q.1).inner q.2 v v = 1
        simp only [v, map_smul, smul_apply, smul_eq_mul,
          ← hcoord (fun p ↦ (g p.1).inner) hq u, c]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      · dsimp only
        simp only [v, map_smul, smul_apply, smul_eq_mul, ← hcoord (fun p ↦ S p.1) hq u, c]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, div_eq_inv_mul]
  have hray_eq : ∀ q : ℝ × M, q.2 ∈ U →
      minRayleigh (g q.1) (S q.1) q.2 = sInf ((fun u : E ↦ B q u u / G q u u) '' K) :=
    fun q hq ↦ by rw [minRayleigh, hset_eq q hq]
  have hbd : ∀ q ∈ s ×ˢ U, BddBelow ((fun u : E ↦ B q u u / G q u u) '' K) := by
    intro p hp
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g p.1).toRiemannianMetric⟩
    obtain ⟨hcomp, _⟩ := isCompact_unitSphere_metric hdim (g p.1) p.2
    have hcont : Continuous (fun v : TangentSpace I p.2 ↦ S p.1 p.2 v v) :=
      isBoundedBilinearMap_apply.continuous.comp ((S p.1 p.2).continuous.prodMk continuous_id)
    rw [← hset_eq p hp.2]; exact (hcomp.image hcont).bddBelow
  have hinf_cont := continuousWithinAt_sInf_quot (s := s ×ˢ U) ⟨ht₀, hx₀U⟩
    (isCompact_sphere 0 1) hK_ne hB_cont hG_cont (fun u hu ↦ (hG_pos hx₀U u hu).ne') hbd
  refine (hinf_cont.congr (fun q hq ↦ hray_eq q hq.2) (hray_eq (t₀, x₀) hx₀U)
    ).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Set.univ ×ˢ U,
      isOpen_univ.prod (e.open_baseSet.inter eB.open_baseSet), ⟨mem_univ t₀, hx₀U⟩,
      fun q hq ↦ ⟨hq.2.1, hq.1.2⟩⟩)

end MinRayleigh

/-! ### 3. Hamilton's Symmetric `(0, 2)`-Tensor Maximum Principle -/

section TensorMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- Helper: if a function `f` is strictly positive on `[a, t₀)` and zero at `t₀`, then its
derivative within `[a, b]` at `t₀` is nonpositive. -/
private theorem derivWithin_nonpos_of_pos_on_Ico {a b t₀ d : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Ioc a b) (hd : HasDerivWithinAt f d (Icc a b) t₀)
    (hpos : ∀ t ∈ Ico a t₀, 0 < f t) (hf0 : f t₀ = 0) : d ≤ 0 := by
  have hIco_sub : Ico a t₀ ⊆ Icc a b := fun t ht ↦ ⟨ht.1, le_trans ht.2.le ht₀.2⟩
  have hdiff : Ico a t₀ \ {t₀} = Ico a t₀ :=
    Set.sdiff_singleton_eq_self (fun h ↦ lt_irrefl t₀ h.2)
  have hslope : Tendsto (slope f t₀) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono hIco_sub)).mono_left
      (nhdsWithin_le_iff.mpr (by rw [hdiff]; exact Ico_mem_nhdsLT ht₀.1))
  have hnonpos : ∀ᶠ t in 𝓝[<] t₀, slope f t₀ t ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT ht₀.1] with t ht
    rw [slope_def_field, hf0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (sub_nonpos.mpr ht.2.le)
  exact le_of_tendsto hslope hnonpos

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem continuousOn_bilin_add_smul {s : Set ℝ} {f : ℝ × M → ℝ}
    (S₁ S₂ : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hS₁ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2)) (s ×ˢ Set.univ))
    (hS₂ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₂ q.1 q.2)) (s ×ˢ Set.univ))
    (hf : ContinuousOn f (s ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2 + f q • S₂ q.1 q.2)) (s ×ˢ Set.univ) := by
  rintro ⟨t₁, x₁⟩ hq₁
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₁
  have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
  rw [continuousWithinAt_totalSpace]
  have h1 := ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2))).mp (hS₁ (t₁, x₁) hq₁)).2
  have h2 := ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₂ q.1 q.2))).mp (hS₂ (t₁, x₁) hq₁)).2
  refine ⟨continuousWithinAt_snd,
    (h1.add ((hf (t₁, x₁) hq₁).smul h2)).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod eB.open_baseSet).mem_nhds
      ⟨mem_univ t₁, hx₁⟩)] with q hq
    change (eB.linearEquivAt ℝ q.2 hq.2) (S₁ q.1 q.2 + f q • S₂ q.1 q.2) = _
    rw [map_add, map_smul]; rfl
  · change (eB.linearEquivAt ℝ x₁ hx₁)
      (S₁ t₁ x₁ + f (t₁, x₁) • S₂ t₁ x₁) = _
    rw [map_add, map_smul]; rfl

/-- **Hamilton's symmetric `(0, 2)`-tensor maximum principle (perturbation form)** on a compact
boundaryless manifold carrying a smooth time-varying Riemannian metric `g(t)`. -/
theorem tensor_nonneg_of_perturbation_ineq (hdim : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {T T_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {a b : ℝ} (_hab : a ≤ b)
    (hg_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (hg_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (g_t t x v w) (Icc a b) t)
    (hT_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (T q.1 q.2)) (Icc a b ×ˢ Set.univ))
    (hT_symm : ∀ t ∈ Icc a b, ∀ x (v w : TangentSpace I x), T t x v w = T t x w v)
    (hT_space : ∀ t ∈ Ioc a b,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      CMDiff ∞ (bilinTensorSection I M (T t)))
    (hT_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ T τ x v w) (T_t t x v w) (Icc a b) t)
    (hinit : ∀ x (v : TangentSpace I x), 0 ≤ T a x v v)
    (hpert : ∃ K : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Ioc a b, ∀ x : M, ∀ v : TangentSpace I x,
        (g t).inner x v v = 1 →
        (∀ y (w : TangentSpace I y),
          0 ≤ T t y w w + δ * Real.exp (K * (t - a)) * (g t).inner y w w) →
        T t x v v + δ * Real.exp (K * (t - a)) = 0 →
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        bilinTensorLaplacian I M (T t) x v v <
          T_t t x v v + δ * K * Real.exp (K * (t - a)) +
            δ * Real.exp (K * (t - a)) * g_t t x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x), 0 ≤ T t x v v := by
  obtain ⟨K, δ₀, hδ₀, hP⟩ := hpert
  have hstep : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      0 ≤ T t x v v + δ * Real.exp (K * (t - a)) * (g t).inner x v v := by
    intro δ hδ
    let φ : ℝ → ℝ := fun t ↦ δ * Real.exp (K * (t - a))
    let Sδ : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      fun t x ↦ T t x + φ t • (g t).inner x
    have hSδ_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (Sδ q.1 q.2)) (Icc a b ×ˢ Set.univ) :=
      continuousOn_bilin_add_smul T (fun t ↦ (g t).inner) hT_cont hg_cont
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn
    have hμ_cont := continuousOn_minRayleigh hdim hg_cont hSδ_cont
    have hpos_all : ∀ t ∈ Icc a b, ∀ x : M, 0 < minRayleigh (g t) (Sδ t) x := by
      by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hnot
      let Dom : Set (ℝ × M) := Icc a b ×ˢ Set.univ
      let Z : Set (ℝ × M) := Dom ∩ {q | minRayleigh (g q.1) (Sδ q.1) q.2 ≤ 0}
      let _ : CompactSpace Dom := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
      have hZ_comp : IsCompact Z := by
        rw [show Z = Subtype.val ''
            {q : Dom | minRayleigh (g q.val.1) (Sδ q.val.1) q.val.2 ≤ 0} from by
          ext q; simp [Z, and_comm]]
        exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hμ_cont)
          continuous_const).isCompact.image continuous_subtypeVal
      have hT_comp : IsCompact (Prod.fst '' Z) := hZ_comp.image continuous_fst
      have hT_ne : (Prod.fst '' Z).Nonempty :=
        ⟨t₁, ⟨(t₁, x₁), ⟨⟨ht₁, mem_univ x₁⟩, hx₁⟩, rfl⟩⟩
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hT_comp.exists_isMinOn hT_ne continuousOn_id
      obtain ⟨⟨t₀', x₀⟩, ⟨⟨ht₀_Icc, _⟩, hμ₀_le⟩, ht₀_eq⟩ := ht₀_mem
      dsimp only at ht₀_eq ht₀_Icc; subst ht₀_eq
      have ht₀_gt : a < t₀' := by
        rcases eq_or_lt_of_le ht₀_Icc.1 with heq | hlt
        · have ht_a : t₀' = a := heq.symm
          obtain ⟨v, hv, hmv⟩ :=
            exists_unit_apply_eq_minRayleigh hdim (g t₀') (Sδ t₀') x₀
          have hT0 : 0 ≤ T t₀' x₀ v v := by rw [ht_a]; exact hinit x₀ v
          have hpos0 : 0 < Sδ t₀' x₀ v v := by
            simp only [Sδ, φ, add_apply, smul_apply, smul_eq_mul, hv, mul_one]
            rw [ht_a, sub_self, mul_zero, Real.exp_zero, mul_one]
            linarith [hinit x₀ v, hδ.1]
          have hμ_le' : minRayleigh (g t₀') (Sδ t₀') x₀ ≤ 0 := hμ₀_le
          linarith
        · exact hlt
      have ht₀_Ioc : t₀' ∈ Ioc a b := ⟨ht₀_gt, ht₀_Icc.2⟩
      have hμ_pos_before : ∀ t ∈ Ico a t₀', ∀ x : M, 0 < minRayleigh (g t) (Sδ t) x := by
        intro t ht x; by_contra hle; push Not at hle
        have hmem : t ∈ Prod.fst '' Z :=
          ⟨(t, x), ⟨⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩, hle⟩, rfl⟩
        linarith [show t₀' ≤ t from ht₀_min hmem, ht.2]
      have hμ_nn_at : ∀ x : M, 0 ≤ minRayleigh (g t₀') (Sδ t₀') x := fun x ↦ by
        have hcont_t := (hμ_cont (t₀', x) ⟨ht₀_Icc, mem_univ x⟩).comp (s := Ico a t₀')
          (f := fun t ↦ (t, x)) (continuous_id.prodMk continuous_const).continuousWithinAt
          fun t ht ↦ ⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩
        have hne : (𝓝[Ico a t₀'] t₀').NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₀_gt]; infer_instance
        exact ge_of_tendsto hcont_t
          (eventually_nhdsWithin_of_forall fun t ht ↦ (hμ_pos_before t ht x).le)
      have hμ₀_eq : minRayleigh (g t₀') (Sδ t₀') x₀ = 0 :=
        le_antisymm hμ₀_le (hμ_nn_at x₀)
      obtain ⟨v₀, hv₀_unit, hv₀_eq⟩ :=
        exists_unit_apply_eq_minRayleigh hdim (g t₀') (Sδ t₀') x₀
      rw [hμ₀_eq] at hv₀_eq
      have hSδ_nn : ∀ y (w : TangentSpace I y),
          0 ≤ T t₀' y w w + δ * Real.exp (K * (t₀' - a)) * (g t₀').inner y w w :=
        fun y w ↦ by
          simpa only [Sδ, φ, add_apply, smul_apply, smul_eq_mul] using
            (minRayleigh_nonneg_iff hdim (g t₀') (Sδ t₀') y).mp (hμ_nn_at y) w
      have hv₀_zero : T t₀' x₀ v₀ v₀ + δ * Real.exp (K * (t₀' - a)) = 0 := by
        simpa only [Sδ, φ, add_apply, smul_apply, smul_eq_mul, hv₀_unit, mul_one] using hv₀_eq
      have hSδ_pos_before : ∀ t ∈ Ico a t₀', 0 < Sδ t x₀ v₀ v₀ := fun t ht ↦ by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        have hv0_ne : v₀ ≠ 0 := fun h ↦ by
          rw [h, show (g t₀').inner x₀ 0 0 = 0 from map_zero _] at hv₀_unit
          norm_num at hv₀_unit
        have hgv_pos : 0 < (g t).inner x₀ v₀ v₀ := by
          change 0 < ⟪v₀, v₀⟫_ℝ; rw [real_inner_self_eq_norm_sq]; positivity
        exact lt_of_lt_of_le (mul_pos (hμ_pos_before t ht x₀) hgv_pos)
          (minRayleigh_mul_inner_le hdim (g t) (Sδ t) x₀ v₀)
      have hφ_deriv : HasDerivAt φ (δ * K * Real.exp (K * (t₀' - a))) t₀' :=
        (((((hasDerivAt_id' t₀').sub_const a).const_mul K).exp).const_mul δ).congr_deriv
          (by ring)
      have hSδ_deriv : HasDerivWithinAt (fun τ ↦ Sδ τ x₀ v₀ v₀)
          (T_t t₀' x₀ v₀ v₀ + δ * K * Real.exp (K * (t₀' - a)) +
            δ * Real.exp (K * (t₀' - a)) * g_t t₀' x₀ v₀ v₀) (Icc a b) t₀' := by
        refine ((hT_time t₀' ht₀_Ioc x₀ v₀ v₀).add
          (hφ_deriv.hasDerivWithinAt.mul (hg_time t₀' ht₀_Ioc x₀ v₀ v₀))).congr_deriv ?_
        simp only [φ, hv₀_unit, mul_one]; ring
      have hdt_le := derivWithin_nonpos_of_pos_on_Ico ht₀_Ioc hSδ_deriv hSδ_pos_before hv₀_eq
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g t₀').toRiemannianMetric⟩
      let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
        fun _ ↦ innerSL ℝ
      have hSδ_def : Sδ t₀' = T t₀' + fun y ↦ φ t₀' • gsec y := by
        funext y; ext u w; simp only [Sδ, gsec, Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
        rfl
      have hg_sm : CMDiff ∞ (bilinTensorSection I M (fun y ↦ φ t₀' • gsec y)) :=
        (contMDiff_const (c := φ t₀')).smul_section (contMDiff_innerSL (I := I) (M := M))
      have hlap_Sδ : 0 ≤ bilinTensorLaplacian I M (Sδ t₀') x₀ v₀ v₀ :=
        bilinTensorLaplacian_nonneg_of_nonneg_of_apply_self_eq_zero
          (by rw [hSδ_def]; exact (hT_space t₀' ht₀_Ioc).add_section hg_sm)
          (fun y u w ↦ by
            simp only [Sδ, add_apply, smul_apply, smul_eq_mul, hT_symm t₀' ht₀_Icc y u w,
              (g t₀').symm y u w])
          (fun y w ↦ by
            simpa only [Sδ, φ, add_apply, smul_apply, smul_eq_mul] using hSδ_nn y w)
          hv₀_eq
      have hlap_eq : bilinTensorLaplacian I M (Sδ t₀') x₀ v₀ v₀ =
          bilinTensorLaplacian I M (T t₀') x₀ v₀ v₀ := by
        rw [hSδ_def, bilinTensorLaplacian_add (hT_space t₀' ht₀_Ioc) hg_sm,
          show (fun y ↦ φ t₀' • gsec y) = φ t₀' • gsec from rfl,
          bilinTensorLaplacian_smul_const, bilinTensorLaplacian_innerSL, mul_zero, add_zero]
      have hstrict := hP δ hδ t₀' ht₀_Ioc x₀ v₀ hv₀_unit hSδ_nn hv₀_zero
      dsimp only at hstrict; linarith
    intro t ht x v
    simpa only [Sδ, φ, add_apply, smul_apply, smul_eq_mul] using
      (minRayleigh_nonneg_iff hdim (g t) (Sδ t) x).mp (hpos_all t ht x).le v
  intro t ht x v
  by_contra hlt; push Not at hlt
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  have hgv : 0 ≤ (g t).inner x v v := by
    change 0 ≤ ⟪v, v⟫_ℝ; rw [real_inner_self_eq_norm_sq]; positivity
  by_cases hgv0 : (g t).inner x v v = 0
  · have h := hstep (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩ t ht x v
    rw [hgv0, mul_zero, add_zero] at h; linarith
  · have hgv_pos : 0 < (g t).inner x v v := lt_of_le_of_ne hgv (Ne.symm hgv0)
    have hexp_pos : 0 < Real.exp (K * (t - a)) := Real.exp_pos _
    let δ : ℝ :=
      min (δ₀ / 2) ((-T t x v v) / (2 * Real.exp (K * (t - a)) * (g t).inner x v v))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos (by linarith) (by positivity))
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    have hδ_le : δ * (Real.exp (K * (t - a)) * (g t).inner x v v) ≤ -T t x v v / 2 := by
      calc δ * (Real.exp (K * (t - a)) * (g t).inner x v v)
          ≤ ((-T t x v v) / (2 * Real.exp (K * (t - a)) * (g t).inner x v v)) *
              (Real.exp (K * (t - a)) * (g t).inner x v v) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = -T t x v v / 2 := by field_simp [hexp_pos.ne', hgv_pos.ne']
    have h := hstep δ ⟨hδ_pos, hδ_lt⟩ t ht x v
    linarith

/-- **Hamilton's symmetric `(0, 2)`-tensor maximum principle (classic reaction / null-eigenvector
form, Hamilton 1982 Theorem 9.1)**: if `∂_t T(v, v) ≥ (Δ T)(v, v) + N(t, x, T t x)(v, v)` where
`N` satisfies the null-eigenvector condition and a one-sided Lipschitz perturbation bound along
`g`, and `g_t` is bounded below along `g`, then `T(a) ≥ 0` implies `T(t) ≥ 0` on `[a, b]`. -/
theorem tensor_nonneg_of_null_eigenvector (hdim : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_t T T_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {N : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (hg_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (g_t t x v w) (Icc a b) t)
    (hgt_bound : ∃ B : ℝ, ∀ t ∈ Ioc a b, ∀ x (v : TangentSpace I x),
      (g t).inner x v v = 1 → -B ≤ g_t t x v v)
    (hT_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (T q.1 q.2)) (Icc a b ×ˢ Set.univ))
    (hT_symm : ∀ t ∈ Icc a b, ∀ x (v w : TangentSpace I x), T t x v w = T t x w v)
    (hT_space : ∀ t ∈ Ioc a b,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      CMDiff ∞ (bilinTensorSection I M (T t)))
    (hT_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ T τ x v w) (T_t t x v w) (Icc a b) t)
    (hinit : ∀ x (v : TangentSpace I x), 0 ≤ T a x v v)
    (hpde : ∀ t ∈ Ioc a b, ∀ x (v : TangentSpace I x),
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      bilinTensorLaplacian I M (T t) x v v + N t x (T t x) v v ≤ T_t t x v v)
    (hnull : ∀ t ∈ Ioc a b,
      ∀ x (S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x),
        (g t).inner x v v = 1 → (∀ w, 0 ≤ S w w) → S v v = 0 → 0 ≤ N t x S v v)
    (hLip : ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x (v : TangentSpace I x) (c : ℝ),
      0 < c → c ≤ 1 → (g t).inner x v v = 1 →
      (∀ w, 0 ≤ (T t x + c • (g t).inner x) w w) →
      (T t x + c • (g t).inner x) v v = 0 →
      N t x (T t x + c • (g t).inner x) v v - N t x (T t x) v v ≤ C * c) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x), 0 ≤ T t x v v := by
  obtain ⟨B, hB⟩ := hgt_bound; obtain ⟨C, hC⟩ := hLip
  let K : ℝ := max (C + B) 0 + 1
  have hK_gt : C + B < K := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hK_nn : 0 ≤ K := le_trans (le_max_right _ _) (by linarith)
  refine tensor_nonneg_of_perturbation_ineq hdim hab hg_cont hg_time hT_cont hT_symm hT_space
    hT_time hinit
    ⟨K, Real.exp (-(K * (b - a))), Real.exp_pos _, fun δ hδ t ht x v hv hnn hzero ↦ ?_⟩
  let c : ℝ := δ * Real.exp (K * (t - a))
  have hc_pos : 0 < c := mul_pos hδ.1 (Real.exp_pos _)
  have hc_le : c ≤ 1 := by
    calc c ≤ Real.exp (-(K * (b - a))) * Real.exp (K * (b - a)) :=
          mul_le_mul hδ.2.le (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK_nn))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hS_nn : ∀ w, 0 ≤ (T t x + c • (g t).inner x) w w := fun w ↦ by
    simpa only [c, add_apply, smul_apply, smul_eq_mul] using hnn x w
  have hS_zero : (T t x + c • (g t).inner x) v v = 0 := by
    simpa only [c, add_apply, smul_apply, smul_eq_mul, hv, mul_one] using hzero
  have hN_nn := hnull t ht x (T t x + c • (g t).inner x) v hv hS_nn hS_zero
  have hN_lip := hC t ht x v c hc_pos hc_le hv hS_nn hS_zero
  have hgt_b := hB t ht x v hv; have hpde_v := hpde t ht x v; dsimp only at hpde_v ⊢
  have hKc : (C + B) * c < K * c := mul_lt_mul_of_pos_right hK_gt hc_pos
  rw [show δ * K * Real.exp (K * (t - a)) = K * c by dsimp [c]; ring,
    show δ * Real.exp (K * (t - a)) * g_t t x v v = c * g_t t x v v from rfl]
  nlinarith

end TensorMaximumPrinciple

/-! ### 4. `Ico` Scalar Bounds and Hamilton 1982 Theorem 9.4 (3D Pinching Preservation) -/

section PinchingPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- **Riccati scalar curvature lower bound on `Ico a c`**: extends
`IsSmoothRicciFlowOn.scalarCurvature_ge_riccati` to half-open intervals `Ico a c` without requiring
openness at `a`. -/
theorem IsSmoothRicciFlowOn.scalarCurvature_ge_riccati_on_Ico (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hinit : ∀ x : M, m ≤ metricScalarCurvature (g a) x)
    (hden : 0 < 1 - (2 / (finrank ℝ E : ℝ)) * m * (b - a)) :
    ∀ t ∈ Icc a b, ∀ x : M,
      m / (1 - (2 / (finrank ℝ E : ℝ)) * m * (t - a)) ≤ metricScalarCurvature (g t) x := by
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  refine parabolic_lower_bound_riccati (g := g) (α := 2 / (finrank ℝ E : ℝ)) (c := m)
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (X := fun _ _ ↦ 0) hab (by positivity) hden
    ((continuousOn_metricScalarCurvature_Ico (lt_of_le_of_lt hab hbc) hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) subset_rfl))
    (fun t _ ↦ ?_) (fun t ht x ↦ ?_) hinit (fun t _ x ↦ ?_)
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    rw [show (fun y ↦ metricScalarCurvature (g t) y) =
        (leviCivitaConnection I M).scalarCurvature from
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
    exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
      ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hcs := scalarCurvature_sq_le_finrank_mul_ricciNormSq I M x
    have hquad : (2 / (finrank ℝ E : ℝ)) * (leviCivitaConnection I M).scalarCurvature x ^ 2 ≤
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; linarith
    dsimp only
    rw [show (fun y ↦ metricScalarCurvature (g t) y) =
          (leviCivitaConnection I M).scalarCurvature from
        funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
      metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
      inner_zero_left, add_zero]
    linarith

/-- Monotone lower bound for scalar curvature along Ricci flow on `Ico a c`. -/
theorem IsSmoothRicciFlowOn.scalarCurvature_ge_of_lower_bound_on_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hinit : ∀ x : M, m ≤ metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, m ≤ metricScalarCurvature (g t) x := by
  have h := parabolic_lower_bound_exp (g := g) (c := 0) (m := m)
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (X := fun _ _ ↦ 0) hab
    ((continuousOn_metricScalarCurvature_Ico (lt_of_le_of_lt hab hbc) hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) subset_rfl))
    (fun t _ ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
          (leviCivitaConnection I M).scalarCurvature from
        funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
      exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt)
    hinit (fun t _ x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      dsimp only
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
        inner_zero_left, add_zero, zero_mul, add_zero]
      linarith [bilinTensorNormSq_nonneg I M (ricciTensorCLM I M x)])
  intro t ht x; simpa only [zero_mul, Real.exp_zero, mul_one] using h t ht x

/-- Positive scalar curvature is preserved along Ricci flow on `Ico a c`. -/
theorem IsSmoothRicciFlowOn.scalarCurvature_pos_on_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hinit : ∀ x : M, 0 < metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, 0 < metricScalarCurvature (g t) x := fun t ht x ↦ by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g a).toRiemannianMetric⟩
  have ha_cont : Continuous (fun y ↦ metricScalarCurvature (g a) y) := by
    rw [show (fun y ↦ metricScalarCurvature (g a) y) =
        (leviCivitaConnection I M).scalarCurvature from
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g a) (fun _ _ _ ↦ rfl) y]
    exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).continuous
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ ha_cont.continuousOn
  exact lt_of_lt_of_le (hinit x_min)
    (hg.scalarCurvature_ge_of_lower_bound_on_Ico hab hbc (fun y ↦ hx_min (mem_univ y)) t ht x)

/-- Pure algebraic heart of Hamilton 1982 Theorem 9.4 (3D pinching preservation): when `v₀` is a
unit null eigenvector of `Ric - ε R g + c g`, the perturbed reaction term is strictly positive
provided `K ≥ R + 10` and `0 < c ≤ 1`. -/
private theorem pinching_reaction_3d_pos {ε R c μ ν τ K : ℝ}
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) (hR : 0 ≤ R) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hK : R + 10 ≤ K) (hsum : (ε * R - c) + μ + ν = R) :
    0 < (3 + 2 * ε) * R * (ε * R - c) - 6 * (ε * R - c) ^ 2 +
      (2 * (1 - ε) * ((ε * R - c) ^ 2 + μ ^ 2 + ν ^ 2 + 2 * τ ^ 2) - R ^ 2) +
      (K - 2 * (ε * R - c)) * c := by
  have hμν : ((1 - ε) * R + c) ^ 2 ≤ 2 * (μ ^ 2 + ν ^ 2) := by
    have h1 : μ + ν = (1 - ε) * R + c := by linear_combination hsum
    have hsq : (μ + ν) ^ 2 ≤ 2 * (μ ^ 2 + ν ^ 2) := by nlinarith [sq_nonneg (μ - ν)]
    rwa [h1] at hsq
  have h1e : 0 ≤ 1 - ε := by linarith
  have htau : 0 ≤ 2 * (1 - ε) * (2 * τ ^ 2) := by positivity
  refine lt_of_lt_of_le ?_ (show (3 + 2 * ε) * R * (ε * R - c) - 6 * (ε * R - c) ^ 2 +
      (2 * (1 - ε) * ((ε * R - c) ^ 2 + ((1 - ε) * R + c) ^ 2 / 2) - R ^ 2) +
      (K - 2 * (ε * R - c)) * c ≤ _ by nlinarith)
  have halg : (3 + 2 * ε) * R * (ε * R - c) - 6 * (ε * R - c) ^ 2 +
      (2 * (1 - ε) * ((ε * R - c) ^ 2 + ((1 - ε) * R + c) ^ 2 / 2) - R ^ 2) +
      (K - 2 * (ε * R - c)) * c =
      ε ^ 2 * (1 - 3 * ε) * R ^ 2 + (K + (-1 + 6 * ε ^ 2) * R - (1 + 3 * ε) * c) * c := by ring
  have hR2 : 0 ≤ ε ^ 2 * (1 - 3 * ε) * R ^ 2 := by
    have : 0 ≤ 1 - 3 * ε := by linarith
    positivity
  have hlin : 0 < K + (-1 + 6 * ε ^ 2) * R - (1 + 3 * ε) * c := by
    have : 0 ≤ 6 * ε ^ 2 * R := by positivity
    nlinarith
  linarith [mul_pos hlin hc0]

/-- Helper `(0, 2)`-tensor `(v, w) ↦ ∑_j Ric(v, e_j) Ric(w, e_j)` for a Riemannian metric. -/
private def ricciSqCLM [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  (LinearMap.toContinuousLinearMap.comp (LinearMap.mk₂ ℝ (fun v w ↦ ∑ j,
    (leviCivitaConnection I M).ricciTensor x v (b j) *
      (leviCivitaConnection I M).ricciTensor x w (b j))
    (fun v₁ v₂ w ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_add, add_mul])
    (fun c v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, mul_assoc])
    (fun v w₁ w₂ ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_add, mul_add])
    (fun c v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul]; ring))).toContinuousLinearMap

omit [I.Boundaryless] [CompactSpace M] in
private theorem ricciSqCLM_apply [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (x : M)
    (v w : TangentSpace I x) :
    ricciSqCLM (I := I) x v w =
      ∑ j, (leviCivitaConnection I M).ricciTensor x v
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) *
        (leviCivitaConnection I M).ricciTensor x w
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) := rfl

omit [I.Boundaryless] [CompactSpace M] in
private theorem pinching_perturbation_3d_at [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {ε c₀ K : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) {x : M}
    (hR_nn : 0 ≤ (leviCivitaConnection I M).scalarCurvature x)
    (hK : (leviCivitaConnection I M).scalarCurvature x + 10 ≤ K)
    {v : TangentSpace I x} (hv : inner ℝ v v = 1)
    (hRic_eig : ∀ w : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x w v =
        (ε * (leviCivitaConnection I M).scalarCurvature x - c₀) * inner ℝ w v) :
    let R := (leviCivitaConnection I M).scalarCurvature x
    0 < (3 + 2 * ε) * R * (leviCivitaConnection I M).ricciTensor x v v -
      6 * ricciSqCLM (I := I) x v v +
      (2 * (1 - ε) * bilinTensorNormSq I M (ricciTensorCLM I M x) - R ^ 2) +
      K * c₀ + c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v) := by
  dsimp only
  set R := (leviCivitaConnection I M).scalarCurvature x
  have hv_norm : ‖v‖ = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := hv
    rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at h1
    exact h1.elim id fun h ↦ by linarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let W := (ℝ ∙ v)ᗮ
  have hfin_W : finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv_ne, finrank_tangentSpace, hdim] at h1
    change 1 + finrank ℝ W = 3 at h1; omega
  let bW := stdOrthonormalBasis ℝ W
  let i0 : Fin (finrank ℝ W) := ⟨0, by rw [hfin_W]; decide⟩
  let i1 : Fin (finrank ℝ W) := ⟨1, by rw [hfin_W]; decide⟩
  let e₁ : TangentSpace I x := (bW i0 : TangentSpace I x)
  let e₂ : TangentSpace I x := (bW i1 : TangentSpace I x)
  have hve₁ : inner ℝ v e₁ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i0).property
  have hve₂ : inner ℝ v e₂ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i1).property
  have he₁e₂ : inner ℝ e₁ e₂ = 0 := bW.orthonormal.2 (by simp [Fin.ext_iff, i0, i1])
  let vec : Fin 3 → TangentSpace I x := ![v, e₁, e₂]
  have hvec_orth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vec, hv_norm, show ‖e₁‖ = 1 from bW.orthonormal.1 i0,
        show ‖e₂‖ = 1 from bW.orthonormal.1 i1, hve₁, hve₂, he₁e₂,
        show inner ℝ e₁ v = 0 from (real_inner_comm v e₁).trans hve₁,
        show inner ℝ e₂ v = 0 from (real_inner_comm v e₂).trans hve₂,
        show inner ℝ e₂ e₁ = 0 from (real_inner_comm e₁ e₂).trans he₁e₂]
  let b3 : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hvec_orth
      (hvec_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, finrank_tangentSpace, hdim])).ge
  have hb3_0 : b3 0 = v := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_1 : b3 1 = e₁ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_2 : b3 2 = e₂ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  let μ := (leviCivitaConnection I M).ricciTensor x e₁ e₁
  let ν := (leviCivitaConnection I M).ricciTensor x e₂ e₂
  let τ := (leviCivitaConnection I M).ricciTensor x e₁ e₂
  have hR_sum : (ε * R - c₀) + μ + ν = R := by
    have hsc := (leviCivitaConnection I M).scalarCurvature_eq_sum x b3
    rw [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, hRic_eig v, hv, mul_one] at hsc; exact hsc.symm
  have hsym := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x
  have hnorm_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      (ε * R - c₀) ^ 2 + μ ^ 2 + ν ^ 2 + 2 * τ ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b3]
    simp only [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, ricciTensorCLM_apply]
    rw [hRic_eig v, hRic_eig e₁, hRic_eig e₂, hsym v e₁, hsym v e₂, hRic_eig e₁,
      hRic_eig e₂, hsym e₂ e₁, real_inner_comm v e₁, real_inner_comm v e₂,
      hve₁, hve₂, hv]
    ring
  have hsq_eq : ricciSqCLM (I := I) x v v = (ε * R - c₀) ^ 2 := by
    rw [ricciSqCLM_apply]
    let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hterm (j : _) : (leviCivitaConnection I M).ricciTensor x v (b0 j) =
        (ε * R - c₀) * inner ℝ (b0 j) v := by rw [hsym, hRic_eig (b0 j)]
    change ∑ j, (leviCivitaConnection I M).ricciTensor x v (b0 j) *
      (leviCivitaConnection I M).ricciTensor x v (b0 j) = _
    simp_rw [hterm]
    have hsq : ∑ j, (ε * R - c₀) * inner ℝ (b0 j) v *
          ((ε * R - c₀) * inner ℝ (b0 j) v) =
        (ε * R - c₀) ^ 2 * ∑ j, inner ℝ (b0 j) v ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, b0.sum_sq_inner_right v, hv_norm, one_pow, mul_one]
  rw [hsq_eq, hnorm_eq, hRic_eig v, hv, mul_one]
  have hpos := pinching_reaction_3d_pos (τ := τ) hε0 hε3 hR_nn hc₀_pos hc₀_le hK hR_sum
  have hKeq : (K - 2 * (ε * R - c₀)) * c₀ = K * c₀ + c₀ * (-2 * (ε * R - c₀)) := by ring
  linarith

/-- **Hamilton 1982, Theorem 9.4 (3D Ricci pinching preservation on `Ico a c`)**:
on a compact boundaryless 3-manifold carrying a smooth Ricci flow on `Ico a c` with `R(a) > 0`,
if `Ric(a) ≥ ε R(a) g(a)` (`0 < ε ≤ 1 / 3`), then `Ric(t) ≥ ε R(t) g(t)` holds for all
`t ∈ Icc a b` (`b < c`). -/
theorem IsSmoothRicciFlowOn.ricci_pinching_preserved_on_Ico (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c ε : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hR0 : ∀ x : M, 0 < metricScalarCurvature (g a) x)
    (hpinch0 : ∀ x (v : TangentSpace I x),
      ε * metricScalarCurvature (g a) x * (g a).inner x v v ≤ metricRicciCLM (g a) x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      ε * metricScalarCurvature (g t) x * (g t).inner x v v ≤ metricRicciCLM (g t) x v v := by
  have hac : a < c := lt_of_le_of_lt hab hbc
  have hgU : IsSmoothRicciFlowOn g (Ioo a c) := hg.mono Ioo_subset_Ico_self
  have hR_pos := hg.scalarCurvature_pos_on_Ico hab hbc hR0
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc a b ×ˢ Set.univ) :=
    (continuousOn_metricScalarCurvature_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) subset_rfl)
  have hRic_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (metricRicciCLM (g q.1) q.2)) (Icc a b ×ˢ Set.univ) :=
    (continuousOn_metricRicciCLM_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) subset_rfl)
  have hg_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ) :=
    hg.smooth.continuousOn.mono (prod_mono (Icc_subset_Ico_right hbc) subset_rfl)
  have hR_bdd : ∃ R_max : ℝ, 0 ≤ R_max ∧ ∀ t ∈ Icc a b, ∀ x : M,
      metricScalarCurvature (g t) x ≤ R_max := by
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      have hcomp : IsCompact (Icc a b ×ˢ (Set.univ : Set M)) := isCompact_Icc.prod isCompact_univ
      obtain ⟨p_max, _, hp_max⟩ :=
        hcomp.exists_isMaxOn ⟨(a, x₀), ⟨⟨le_rfl, hab⟩, mem_univ x₀⟩⟩ hR_cont
      refine ⟨max (metricScalarCurvature (g p_max.1) p_max.2) 0, le_max_right _ _,
        fun t ht x ↦ le_trans ?_ (le_max_left _ _)⟩
      exact hp_max (show (t, x) ∈ Icc a b ×ˢ Set.univ from ⟨ht, mem_univ x⟩)
    · exact ⟨0, le_rfl, fun _ _ x ↦ (hM ⟨x⟩).elim⟩
  obtain ⟨R_max, hRmax_nn, hRmax⟩ := hR_bdd
  let T : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ metricRicciCLM (g t) x - (ε * metricScalarCurvature (g t) x) • (g t).inner x
  let g_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (-2 : ℝ) • metricRicciCLM (g t) x
  let T_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      let gx : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
      bilinTensorLaplacian I M (T t) x +
        ((3 + 2 * ε) * (leviCivitaConnection I M).scalarCurvature x) • ricciTensorCLM I M x -
        (6 : ℝ) • ricciSqCLM (I := I) x +
        (2 * (1 - ε) * bilinTensorNormSq I M (ricciTensorCLM I M x) -
          (leviCivitaConnection I M).scalarCurvature x ^ 2) • gx
  have hT_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (T q.1 q.2)) (Icc a b ×ˢ Set.univ) := by
    have h := continuousOn_bilin_add_smul (fun t ↦ metricRicciCLM (g t)) (fun t ↦ (g t).inner)
      hRic_cont hg_cont ((continuousOn_const (c := -ε)).mul hR_cont)
    refine h.congr fun q _ ↦ ?_
    simp only [T, TotalSpace.mk']; congr 1; ext v w; simp [sub_eq_add_neg]
  have hg_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (g_t t x v w) (Icc a b) t :=
    fun t ht x v w ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hd :=
        hg.hasDerivAt_inner ⟨ht.1.le, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x v w
      have heq : -2 * (leviCivitaConnection I M).ricciTensor x v w = g_t t x v w := by
        simp only [g_t, smul_apply, smul_eq_mul,
          metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
      rw [heq] at hd; exact hd.hasDerivWithinAt
  have hT_space_lap (t : ℝ) :
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      CMDiff ∞ (bilinTensorSection I M (T t)) ∧
        ∀ x (v w : TangentSpace I x),
          bilinTensorLaplacian I M (T t) x v w =
            bilinTensorLaplacian I M (ricciTensorCLM I M) x v w -
              ε * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x *
                inner ℝ v w := by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun _ ↦ innerSL ℝ
    let fR : M → ℝ := fun y ↦ ε * (leviCivitaConnection I M).scalarCurvature y
    have hfR : ContMDiff I 𝓘(ℝ) ∞ fR :=
      (contMDiff_const (c := ε)).mul (leviCivitaConnection I M).contMDiff_scalarCurvature
    have hTeq : T t = ricciTensorCLM I M - fun y ↦ fR y • gsec y := by
      funext y; ext u₁ u₂
      simp only [T, fR, gsec, Pi.sub_apply, sub_apply, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl),
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl)]; rfl
    have hsm : CMDiff ∞ (bilinTensorSection I M (fun y ↦ fR y • gsec y)) :=
      hfR.smul_section (contMDiff_innerSL (I := I) (M := M))
    refine ⟨?_, fun x v w ↦ ?_⟩
    · have hsub_eq : T t = ricciTensorCLM I M + (-1 : ℝ) • (fun y ↦ fR y • gsec y) := by
        rw [hTeq]; funext y; ext u₁ u₂; simp [sub_eq_add_neg]
      rw [hsub_eq]
      exact (contMDiff_ricciTensorCLM I M).add_section
        ((contMDiff_const (c := (-1 : ℝ))).smul_section hsm)
    · rw [hTeq, bilinTensorLaplacian_sub (contMDiff_ricciTensorCLM I M) hsm,
        bilinTensorLaplacian_smul_innerSL hfR,
        show fR = ε • (leviCivitaConnection I M).scalarCurvature from rfl,
        laplaceBeltrami_smul I ε
          (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))]
  have hT_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ T τ x v w) (T_t t x v w) (Icc a b) t := fun t ht x v w ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have htU : t ∈ Ioo a c := ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdRic_raw := hgU.hasDerivAt_ricciTensor_dim_three isOpen_Ioo htU (fun _ _ _ ↦ rfl)
      hdim x b v w
    have hdRic : HasDerivAt (fun τ ↦ metricRicciCLM (g τ) x v w)
        (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
          3 * (leviCivitaConnection I M).scalarCurvature x *
            (leviCivitaConnection I M).ricciTensor x v w -
          6 * ricciSqCLM (I := I) x v w +
          (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
            (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w) t :=
      hdRic_raw.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        metricRicciCLM_eq_toNondegenerateMetric (g τ) x v w)
    have hdR := hgU.hasDerivAt_scalarCurvature isOpen_Ioo htU (fun _ _ _ ↦ rfl) x
    have hdg := hg.hasDerivAt_inner ⟨ht.1.le, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x v w
    refine ((hdRic.sub ((hdR.const_mul ε).mul hdg)).congr_deriv ?_).hasDerivWithinAt
    have hgt_vw : (g t).inner x v w = inner ℝ v w := rfl
    have hRt : metricScalarCurvature (g t) x = (leviCivitaConnection I M).scalarCurvature x :=
      metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    have hlap := (hT_space_lap t).2 x v w
    have hT_eval : T_t t x v w =
        bilinTensorLaplacian I M (T t) x v w +
          (3 + 2 * ε) * (leviCivitaConnection I M).scalarCurvature x *
            (leviCivitaConnection I M).ricciTensor x v w -
          6 * ricciSqCLM (I := I) x v w +
          (2 * (1 - ε) * bilinTensorNormSq I M (ricciTensorCLM I M x) -
            (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w := by
      dsimp only [T_t]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply]; rfl
    rw [hT_eval, hgt_vw, hRt, hlap]; ring
  have hK_pert : ∀ δ ∈ Ioo 0 (Real.exp (-((R_max + 10) * (b - a)))),
      ∀ t ∈ Ioc a b, ∀ x : M, ∀ v : TangentSpace I x, (g t).inner x v v = 1 →
        (∀ y (w : TangentSpace I y),
          0 ≤ T t y w w + δ * Real.exp ((R_max + 10) * (t - a)) * (g t).inner y w w) →
        T t x v v + δ * Real.exp ((R_max + 10) * (t - a)) = 0 →
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        bilinTensorLaplacian I M (T t) x v v <
          T_t t x v v + δ * (R_max + 10) * Real.exp ((R_max + 10) * (t - a)) +
            δ * Real.exp ((R_max + 10) * (t - a)) * g_t t x v v := by
    intro δ hδ t ht x v hv hnn hzero
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let K : ℝ := R_max + 10
    let c₀ : ℝ := δ * Real.exp (K * (t - a))
    have hc₀_pos : 0 < c₀ := mul_pos hδ.1 (Real.exp_pos _)
    have hc₀_le : c₀ ≤ 1 := by
      have hexp_le : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith))
      calc c₀ ≤ Real.exp (-(K * (b - a))) * Real.exp (K * (b - a)) :=
            mul_le_mul hδ.2.le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hRt : metricScalarCurvature (g t) x = (leviCivitaConnection I M).scalarCurvature x :=
      metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    have hR_nn : 0 ≤ (leviCivitaConnection I M).scalarCurvature x :=
      hRt ▸ (hR_pos t ⟨ht.1.le, ht.2⟩ x).le
    have hK_ge : (leviCivitaConnection I M).scalarCurvature x + 10 ≤ K := by
      have := hRt ▸ hRmax t ⟨ht.1.le, ht.2⟩ x; dsimp [K]; linarith
    let S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      T t x + c₀ • (g t).inner x
    have hS_null : ∀ w, S w v = 0 :=
      symm_apply_eq_zero_of_nonneg_of_apply_self_eq_zero S
        (fun a₁ a₂ ↦ by
          simp only [S, T, add_apply, sub_apply, smul_apply, smul_eq_mul,
            metricRicciCLM_symm, (g t).symm])
        (fun w ↦ by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul] using hnn x w)
        (by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul, hv, mul_one] using hzero)
    have hRic_eig (w : TangentSpace I x) :
        (leviCivitaConnection I M).ricciTensor x w v =
          (ε * (leviCivitaConnection I M).scalarCurvature x - c₀) * inner ℝ w v := by
      have h0 := hS_null w
      simp only [S, T, add_apply, sub_apply, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply, hRt]
        at h0
      change (leviCivitaConnection I M).ricciTensor x w v -
        ε * (leviCivitaConnection I M).scalarCurvature x * inner ℝ w v +
        c₀ * inner ℝ w v = 0 at h0
      linarith
    have hpos :=
      pinching_perturbation_3d_at hdim hε0 hε3 hc₀_pos hc₀_le hR_nn hK_ge hv hRic_eig
    have hT_eval : T_t t x v v =
        bilinTensorLaplacian I M (T t) x v v +
          (3 + 2 * ε) * (leviCivitaConnection I M).scalarCurvature x *
            (leviCivitaConnection I M).ricciTensor x v v -
          6 * ricciSqCLM (I := I) x v v +
          (2 * (1 - ε) * bilinTensorNormSq I M (ricciTensorCLM I M x) -
            (leviCivitaConnection I M).scalarCurvature x ^ 2) := by
      have hvv : (innerSL ℝ :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v = 1 := hv
      dsimp only [T_t]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply]
      rw [hvv, mul_one]
    have hgt_eval : g_t t x v v = -2 * (leviCivitaConnection I M).ricciTensor x v v := by
      simp only [g_t, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
    have hK_term : δ * K * Real.exp (K * (t - a)) = K * c₀ := by dsimp [c₀]; ring
    rw [hT_eval, hgt_eval]
    change bilinTensorLaplacian I M (T t) x v v < _ + δ * K * Real.exp (K * (t - a)) +
      c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v)
    rw [hK_term]; linarith
  have hres := tensor_nonneg_of_perturbation_ineq (by omega) hab hg_cont hg_time hT_cont
    (fun t _ x v w ↦ by
      simp only [T, sub_apply, smul_apply, smul_eq_mul, metricRicciCLM_symm, (g t).symm])
    (fun t _ ↦ (hT_space_lap t).1) hT_time
    (fun x v ↦ by
      simp only [T, sub_apply, smul_apply, smul_eq_mul]; linarith [hpinch0 x v])
    ⟨R_max + 10, Real.exp (-((R_max + 10) * (b - a))), Real.exp_pos _, hK_pert⟩
  intro t ht x v
  have h := hres t ht x v; simp only [T, sub_apply, smul_apply, smul_eq_mul] at h; linarith

/-- **Hamilton 1982, Theorem 9.4 (open-interval wrapper)** for `IsSmoothRicciFlowOn g U` with
`IsOpen U` and `Icc a b ⊆ U`. -/
theorem IsSmoothRicciFlowOn.ricci_pinching_preserved (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {a b ε : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hR0 : ∀ x : M, 0 < metricScalarCurvature (g a) x)
    (hpinch0 : ∀ x (v : TangentSpace I x),
      ε * metricScalarCurvature (g a) x * (g a).inner x v v ≤ metricRicciCLM (g a) x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      ε * metricScalarCurvature (g t) x * (g t).inner x v v ≤ metricRicciCLM (g t) x v v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU b (hsub ⟨hab, le_rfl⟩)
  refine (hg.mono (s' := Ico a (b + δ)) fun t ht ↦ (le_or_gt t b).elim
    (fun hle ↦ hsub ⟨ht.1, hle⟩) fun hgt ↦ hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.2])))
    |>.ricci_pinching_preserved_on_Ico hdim hab (by linarith) hε0 hε3 hR0 hpinch0

end PinchingPreservation
end TauCeti.Manifold
