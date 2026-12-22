module

public import PaperLib.Geometry.BlaschkePetkantschin.ContainingAffineMeasure
public import PaperLib.Geometry.BlaschkePetkantschin.LinearIntersectionBP

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Affine Intersection Blaschke–Petkantschin Formula (Schneider–Weil Theorem 7.2.8)

This module establishes the transverse orthogonal-complement disintegration
`EuclideanSpace.AffineGrassmannian.lintegral_orthCompl_pair_eq_inter` and proves the binary affine
intersection Blaschke–Petkantschin formulas
`EuclideanSpace.AffineGrassmannian.lintegral_affine_inter_blaschke_petkantschin_disintegrated`,
`EuclideanSpace.AffineGrassmannian.lintegral_affine_inter_blaschke_petkantschin` (Schneider–Weil
2008, Theorem 7.2.8), and `EuclideanSpace.AffineGrassmannian.lintegral_binary_interAffine` under
standard Lean axioms.

## Main declarations

- `EuclideanSpace.AffineGrassmannian.lintegral_orthCompl_pair_eq_inter`
- `EuclideanSpace.AffineGrassmannian.lintegral_affine_inter_blaschke_petkantschin_disintegrated`
- `EuclideanSpace.AffineGrassmannian.lintegral_affine_inter_blaschke_petkantschin`
- `EuclideanSpace.AffineGrassmannian.lintegral_binary_interAffine`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Matrix Pointwise ProbabilityTheory

namespace EuclideanSpace

namespace AffineGrassmannian

private lemma finrank_orth_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at h
  omega

private def comapSubtypeLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A K : Submodule ℝ E} (hA : A ≤ K) :
    A.comap K.subtype ≃ₗᵢ[ℝ] A :=
  { toFun := fun x ↦ ⟨(x : K), x.property⟩
    invFun := fun y ↦ ⟨⟨(y : E), hA y.property⟩, y.property⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    norm_map' := fun _ ↦ rfl }

/-! ### 3. Affine Intersection Blaschke–Petkantschin Formula (Schneider–Weil Theorem 7.2.8) -/

section AffineIntersectionBP

private lemma normDet_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    f.adjoint.normDet = f.normDet := by
  let bE := stdOrthonormalBasis ℝ E
  let bF := (stdOrthonormalBasis ℝ F).reindex (finCongr h.symm)
  rw [f.adjoint.normDet_eq_norm_det_toMatrix bF bE, f.normDet_eq_norm_det_toMatrix bE bF,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, RCLike.star_def, conj_trivial]

private lemma exists_orthCompl_linearMap_volume_eq {n p₁ p₂ γ : ℕ} (hsum : p₁ + p₂ = n + γ)
    {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (hsup : L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤)
    {L₀ : Grassmannian n γ} (hL₀ : L₀.toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule) :
    ∃ φ : (L₁.toSubmoduleᗮ.comap L₀.toSubmoduleᗮ.subtype)ᗮ →ₗ[ℝ] L₂.toSubmoduleᗮ,
      (volume : Measure L₂.toSubmoduleᗮ) =
        ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.toSubmodule) •
          ((volume : Measure (L₁.toSubmoduleᗮ.comap L₀.toSubmoduleᗮ.subtype)ᗮ).map φ) ∧
      ∀ y, (φ y : EuclideanSpace ℝ (Fin n)) = L₂.toSubmoduleᗮ.starProjection y.val.val := by
  let E := L₀.toSubmoduleᗮ
  have h10 : L₁.toSubmoduleᗮ ≤ L₀.toSubmoduleᗮ := Submodule.orthogonal_le (hL₀ ▸ inf_le_left)
  have h20 : L₂.toSubmoduleᗮ ≤ L₀.toSubmoduleᗮ := Submodule.orthogonal_le (hL₀ ▸ inf_le_right)
  let A : Submodule ℝ E := L₁.toSubmoduleᗮ.comap L₀.toSubmoduleᗮ.subtype
  let B : Submodule ℝ E := L₂.toSubmoduleᗮ.comap L₀.toSubmoduleᗮ.subtype
  let e₁ : A ≃ₗᵢ[ℝ] L₁.toSubmoduleᗮ := comapSubtypeLinearIsometryEquiv h10
  let e₂ : B ≃ₗᵢ[ℝ] L₂.toSubmoduleᗮ := comapSubtypeLinearIsometryEquiv h20
  have hdim_A : Module.finrank ℝ A = n - p₁ := by
    rw [e₁.toLinearEquiv.finrank_eq, finrank_orth_eq, L₁.finrank_eq]
  have hdim_B : Module.finrank ℝ B = n - p₂ := by
    rw [e₂.toLinearEquiv.finrank_eq, finrank_orth_eq, L₂.finrank_eq]
  have hdim_E : Module.finrank ℝ E = n - γ := by
    rw [finrank_orth_eq, L₀.finrank_eq]
  have hp₁n : p₁ ≤ n := L₁.le_dim
  have hp₂n : p₂ ≤ n := L₂.le_dim
  have hγn : γ ≤ n := L₀.le_dim
  have hdim : Module.finrank ℝ A + Module.finrank ℝ B = Module.finrank ℝ E := by omega
  let S : B →ₗ[ℝ] Aᗮ := projOrthMap A B
  let T : Aᗮ →ₗ[ℝ] B := B.orthogonalProjectionOnto.toLinearMap ∘ₗ Aᗮ.subtype
  have hS_adj : S.adjoint = T := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun b ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    change ⟪projOrthMap A B b, y⟫_ℝ = ⟪b, B.orthogonalProjectionOnto y.val⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ⟪(projOrthMap A B b : E), (y : E)⟫_ℝ = ⟪(b : E), (y : E)⟫_ℝ
    have hsymm := Submodule.starProjection_isSymmetric Aᗮ b.val y.val
    simp only [ContinuousLinearMap.coe_coe] at hsymm
    rw [coe_projOrthMap_apply, hsymm, Submodule.starProjection_eq_self_iff.mpr y.property]
  have hS_normDet : S.normDet = subspaceDet B A := by
    have hcomp : S.adjoint ∘ₗ S =
        B.orthogonalProjectionOnto.toLinearMap ∘ₗ Aᗮ.starProjection.toLinearMap ∘ₗ B.subtype := by
      rw [hS_adj]; ext b; simp [T, S]
    have hsq := S.normDet_sq
    rw [hcomp] at hsq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← Real.sqrt_sq S.normDet_nonneg, hsq,
      subspaceDet_eq_of_le (by omega : Module.finrank ℝ B + Module.finrank ℝ A ≤
        Module.finrank ℝ E)]
  have hT_normDet : T.normDet = subspaceDet L₁.toSubmodule L₂.toSubmodule := by
    have hrank : Module.finrank ℝ B = Module.finrank ℝ Aᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal A; omega
    have hadj_nd : T.normDet = S.normDet := hS_adj ▸ normDet_adjoint S hrank
    have hdet_BA : subspaceDet B A = subspaceDet L₁.toSubmodule L₂.toSubmodule := by
      have hle := (subspaceDet_of_le h20 h10 (by
        rw [finrank_orth_eq, finrank_orth_eq, finrank_orth_eq, L₁.finrank_eq, L₂.finrank_eq,
          L₀.finrank_eq]; omega)).symm
      change subspaceDet B A = subspaceDet L₂.toSubmoduleᗮ L₁.toSubmoduleᗮ at hle
      rw [hle, subspaceDet_orthogonal, subspaceDet_comm]
    exact hadj_nd.trans (hS_normDet.trans hdet_BA)
  let φ : Aᗮ →ₗ[ℝ] L₂.toSubmoduleᗮ := e₂.toLinearIsometry.toLinearMap ∘ₗ T
  have hφ_normDet : φ.normDet = subspaceDet L₁.toSubmodule L₂.toSubmodule := by
    have hrank : Module.finrank ℝ Aᗮ = Module.finrank ℝ B := by
      have := Submodule.finrank_add_finrank_orthogonal A; omega
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ hrank, e₂.toLinearIsometry.normDet_eq_one,
      one_mul, hT_normDet]
  let c : ℝ := subspaceDet L₁.toSubmodule L₂.toSubmodule
  have hc_pos : 0 < c := by
    rw [subspaceDet_pos_iff_of_ge (by
      rw [finrank_euclideanSpace_fin, L₁.finrank_eq, L₂.finrank_eq]; omega)]
    exact codisjoint_iff.mpr hsup
  refine ⟨φ, ?_, fun y ↦ ?_⟩
  · let k := n - p₂
    have hkA : Module.finrank ℝ Aᗮ = k := by
      have := Submodule.finrank_add_finrank_orthogonal A; omega
    have hkL₂ : Module.finrank ℝ L₂.toSubmoduleᗮ = k := by
      rw [finrank_orth_eq, L₂.finrank_eq]
    let b₁ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] Aᗮ :=
      ((stdOrthonormalBasis ℝ Aᗮ).reindex (finCongr hkA)).repr.symm
    let b₂ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] L₂.toSubmoduleᗮ :=
      ((stdOrthonormalBasis ℝ L₂.toSubmoduleᗮ).reindex (finCongr hkL₂)).repr.symm
    let M : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      b₂.symm.toLinearIsometry.toLinearMap ∘ₗ φ ∘ₗ b₁.toLinearIsometry.toLinearMap
    have hdet_abs : |LinearMap.det M| = c := by
      rw [← LinearMap.normDet_eq_abs_det,
        LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [finrank_euclideanSpace_fin, hkL₂]),
        b₂.symm.toLinearIsometry.normDet_eq_one, one_mul,
        LinearMap.normDet_comp_of_finrank_eq _ _ (by rw [hkA, finrank_euclideanSpace_fin]),
        b₁.toLinearIsometry.normDet_eq_one, mul_one, hφ_normDet]
    have hdet_ne : LinearMap.det M ≠ 0 := fun h0 ↦ hc_pos.ne (by rw [← hdet_abs, h0, abs_zero])
    have hfactor : (φ : Aᗮ → L₂.toSubmoduleᗮ) = b₂ ∘ M ∘ b₁.symm := by
      funext y; simp [M]
    have hm_M : Measurable (M : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :=
      M.continuous_of_finiteDimensional.measurable
    rw [hfactor,
      ← Measure.map_map b₂.continuous.measurable (hm_M.comp b₁.symm.continuous.measurable),
      ← Measure.map_map hm_M b₁.symm.continuous.measurable,
      b₁.symm.measurePreserving.map_eq,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet_ne, abs_inv, hdet_abs,
      Measure.map_smul, b₂.measurePreserving.map_eq, smul_smul,
      ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul]
    exact b₂.continuous.measurable.aemeasurable
  · refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (φ y).property fun v hv ↦ ?_).symm
    let b : B := ⟨⟨v, h20 hv⟩, hv⟩
    have h0 := Submodule.starProjection_inner_eq_zero y.val (b : E) b.property
    have hcoe : (φ y : EuclideanSpace ℝ (Fin n)) = (B.starProjection y.val : E).val := by
      change ((B.orthogonalProjectionOnto y.val : B) : EuclideanSpace ℝ (Fin n)) = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hcoe]
    exact h0

/-- Transverse orthogonal-complement disintegration: for `L₁ : Grassmannian n p₁`,
`L₂ : Grassmannian n p₂`, `L₀ : Grassmannian n γ` with `p₁ + p₂ = n + γ`,
`L₁ ⊔ L₂ = ⊤`, and `L₀ = L₁ ⊓ L₂`, integrating over `L₁ᗮ × L₂ᗮ` equals `subspaceDet L₁ L₂`
times the integral over `t ∈ L₀ᗮ` of the orthogonal projections `(Π_{L₁ᗮ} t, Π_{L₂ᗮ} t)`. -/
theorem lintegral_orthCompl_pair_eq_inter {n p₁ p₂ γ : ℕ} (hsum : p₁ + p₂ = n + γ)
    {L₁ : Grassmannian n p₁} {L₂ : Grassmannian n p₂}
    (hsup : L₁.toSubmodule ⊔ L₂.toSubmodule = ⊤)
    {L₀ : Grassmannian n γ} (hL₀ : L₀.toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule)
    {Φ : L₁.toSubmoduleᗮ × L₂.toSubmoduleᗮ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x₁ : L₁.toSubmoduleᗮ, ∫⁻ x₂ : L₂.toSubmoduleᗮ, Φ (x₁, x₂) ∂volume ∂volume =
      ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.toSubmodule) *
        ∫⁻ t : L₀.toSubmoduleᗮ,
          Φ (⟨L₁.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩,
             ⟨L₂.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩)
          ∂volume := by
  let E := L₀.toSubmoduleᗮ
  have h10 : L₁.toSubmoduleᗮ ≤ L₀.toSubmoduleᗮ := Submodule.orthogonal_le (hL₀ ▸ inf_le_left)
  let A : Submodule ℝ E := L₁.toSubmoduleᗮ.comap L₀.toSubmoduleᗮ.subtype
  let e₁ : A ≃ₗᵢ[ℝ] L₁.toSubmoduleᗮ := comapSubtypeLinearIsometryEquiv h10
  obtain ⟨φ, hvol_L₂, hφ_coe⟩ := exists_orthCompl_linearMap_volume_eq hsum hsup hL₀
  let c : ℝ := subspaceDet L₁.toSubmodule L₂.toSubmodule
  have h_inner_a : ∀ a : A,
      (∫⁻ x₂ : L₂.toSubmoduleᗮ, Φ (e₁ a, x₂) ∂volume) =
      ENNReal.ofReal c * ∫⁻ y : Aᗮ,
        Φ (⟨L₁.toSubmoduleᗮ.starProjection (a.val.val + y.val.val),
              Submodule.starProjection_apply_mem _ _⟩,
           ⟨L₂.toSubmoduleᗮ.starProjection (a.val.val + y.val.val),
              Submodule.starProjection_apply_mem _ _⟩) ∂volume := fun a ↦ by
    let p_a : L₂.toSubmoduleᗮ :=
      ⟨L₂.toSubmoduleᗮ.starProjection a.val.val, Submodule.starProjection_apply_mem _ _⟩
    have hm_x₂ : Measurable fun x₂ : L₂.toSubmoduleᗮ ↦ Φ (e₁ a, p_a + x₂) :=
      hΦ.comp (measurable_const.prodMk (measurable_const_add p_a))
    rw [← map_add_left_eq_self (volume : Measure L₂.toSubmoduleᗮ) p_a,
      lintegral_map (f := fun x₂ : L₂.toSubmoduleᗮ ↦ Φ (e₁ a, x₂))
        (hΦ.comp (measurable_const.prodMk measurable_id))
        (measurable_const_add p_a)]
    conv_lhs => rw [hvol_L₂]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map hm_x₂ φ.continuous_of_finiteDimensional.measurable]
    congr 1; refine lintegral_congr fun y ↦ congrArg Φ (Prod.ext ?_ ?_)
    · apply Subtype.ext
      have hy1 : L₁.toSubmoduleᗮ.starProjection y.val.val = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        intro v hv
        let a_v : A := ⟨⟨v, h10 hv⟩, hv⟩
        exact (Submodule.mem_orthogonal A y.val).mp y.property a_v a_v.property
      have ha : a.val.val ∈ L₁.toSubmoduleᗮ := a.property
      change (a.val.val : EuclideanSpace ℝ (Fin n)) =
          L₁.toSubmoduleᗮ.starProjection (a.val.val + y.val.val)
      rw [map_add, (Submodule.starProjection_eq_self_iff (K := L₁.toSubmoduleᗮ)).mpr ha, hy1,
        add_zero]
    · apply Subtype.ext
      change (p_a + φ y : EuclideanSpace ℝ (Fin n)) =
          L₂.toSubmoduleᗮ.starProjection (a.val.val + y.val.val)
      rw [map_add, hφ_coe y]
  have hm_a : Measurable fun a : A ↦ ∫⁻ y : Aᗮ,
      Φ (⟨L₁.toSubmoduleᗮ.starProjection (a.val.val + y.val.val),
            Submodule.starProjection_apply_mem _ _⟩,
         ⟨L₂.toSubmoduleᗮ.starProjection (a.val.val + y.val.val),
            Submodule.starProjection_apply_mem _ _⟩) ∂volume := by
    have hm_pair : Measurable fun q : A × Aᗮ ↦
        Φ (⟨L₁.toSubmoduleᗮ.starProjection (q.1.val.val + q.2.val.val),
              Submodule.starProjection_apply_mem _ _⟩,
           ⟨L₂.toSubmoduleᗮ.starProjection (q.1.val.val + q.2.val.val),
              Submodule.starProjection_apply_mem _ _⟩) := by
      have hsum_c : Continuous fun q : A × Aᗮ ↦
          (q.1.val.val : EuclideanSpace ℝ (Fin n)) + q.2.val.val :=
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).add
          (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
      exact hΦ.comp
        (((L₁.toSubmoduleᗮ.starProjection.continuous.comp hsum_c).subtype_mk _).prodMk
         ((L₂.toSubmoduleᗮ.starProjection.continuous.comp hsum_c).subtype_mk _)).measurable
    exact hm_pair.lintegral_prod_right'
  have hm_x₁ : Measurable fun x₁ : L₁.toSubmoduleᗮ ↦
      ∫⁻ x₂ : L₂.toSubmoduleᗮ, Φ (x₁, x₂) ∂volume := hΦ.lintegral_prod_right'
  rw [← e₁.measurePreserving.map_eq, lintegral_map hm_x₁ e₁.continuous.measurable]
  simp_rw [h_inner_a]
  rw [lintegral_const_mul _ hm_a]
  congr 1
  have hm_t : Measurable fun t : E ↦
      Φ (⟨L₁.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩,
         ⟨L₂.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩) :=
    hΦ.comp (((L₁.toSubmoduleᗮ.starProjection.continuous.comp
      continuous_subtypeVal).subtype_mk _).prodMk
      ((L₂.toSubmoduleᗮ.starProjection.continuous.comp
      continuous_subtypeVal).subtype_mk _)).measurable
  rw [← A.orthogonalDecomposition.symm.measurePreserving.map_eq,
    lintegral_map hm_t A.orthogonalDecomposition.symm.continuous.measurable,
    ← (WithLp.volume_preserving_toLp A Aᗮ).map_eq,
    lintegral_map
      (f := fun z : WithLp 2 (A × Aᗮ) ↦
        Φ (⟨L₁.toSubmoduleᗮ.starProjection (A.orthogonalDecomposition.symm z).val,
              Submodule.starProjection_apply_mem _ _⟩,
           ⟨L₂.toSubmoduleᗮ.starProjection (A.orthogonalDecomposition.symm z).val,
              Submodule.starProjection_apply_mem _ _⟩))
      (hm_t.comp A.orthogonalDecomposition.symm.continuous.measurable)
      (WithLp.measurable_toLp 2 (A × Aᗮ)),
    Measure.volume_eq_prod]
  have hm_ab : Measurable fun q : A × Aᗮ ↦
      Φ (⟨L₁.toSubmoduleᗮ.starProjection (q.1.val.val + q.2.val.val),
            Submodule.starProjection_apply_mem _ _⟩,
         ⟨L₂.toSubmoduleᗮ.starProjection (q.1.val.val + q.2.val.val),
            Submodule.starProjection_apply_mem _ _⟩) := by
    have hsum_c : Continuous fun q : A × Aᗮ ↦
        (q.1.val.val : EuclideanSpace ℝ (Fin n)) + q.2.val.val :=
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).add
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
    exact hΦ.comp
      (((L₁.toSubmoduleᗮ.starProjection.continuous.comp hsum_c).subtype_mk _).prodMk
       ((L₂.toSubmoduleᗮ.starProjection.continuous.comp hsum_c).subtype_mk _)).measurable
  exact (lintegral_prod _ hm_ab.aemeasurable).symm

private lemma starProjection_eq_zero_iff_mem_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} {x : V} :
    W.starProjection x = 0 ↔ x ∈ Wᗮ := by
  refine ⟨fun h ↦ by simpa [h] using Submodule.sub_starProjection_mem_orthogonal (K := W) x,
    fun hx ↦ ?_⟩
  have h := Submodule.starProjection_eq_self_iff.mpr hx
  rwa [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
    sub_eq_self] at h

private lemma volume_closedBall_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : Module.finrank ℝ V = k) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure V) (Metric.closedBall 0 R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have hpre : e ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by ext x; simp
  rw [← e.measurePreserving.map_eq, Measure.map_apply e.continuous.measurable
    Metric.isClosed_closedBall.measurableSet, hpre, volume_closedBall_eq_ofReal k hR]

private lemma measurable_lintegral_subspace_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {W : α → Grassmannian n d} (hW : Measurable W) {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume := by
  let P : α × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (W p.1).starProjection p.2
  have hP : Measurable P := ContinuousLinearMap.measurable_apply₂.comp
    (((Grassmannian.measurable_starProjection n d).comp (hW.comp measurable_fst)).prodMk
      measurable_snd)
  let A : Set (α × EuclideanSpace ℝ (Fin n)) := {p | ‖p.2 - P p‖ ≤ 1}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub hP)) measurable_const
  let G : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A.indicator fun p ↦ F (p.1, P p)
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk hP)).indicator hA
  have heq : (fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume) =
      fun a ↦ ENNReal.ofReal (unitBallVolume (n - d))⁻¹ *
        ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume := by
    funext a; let L := W a
    let φ : EuclideanSpace ℝ (Fin n) → L.toSubmodule × L.toSubmoduleᗮ :=
      WithLp.ofLp ∘ L.toSubmodule.orthogonalDecomposition
    have hmp : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_ofLp L.toSubmodule L.toSubmoduleᗮ).comp
        L.toSubmodule.orthogonalDecomposition.measurePreserving
    let f1 : L.toSubmodule → ℝ≥0∞ := fun x ↦ F (a, x.val)
    let f2 : L.toSubmoduleᗮ → ℝ≥0∞ := (Metric.closedBall (0 : L.toSubmoduleᗮ) 1).indicator 1
    have hf1 : Measurable f1 := hF.comp (measurable_const.prodMk measurable_subtypeVal)
    have hf2 : Measurable f2 :=
      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hdec : ∀ z : EuclideanSpace ℝ (Fin n), G (a, z) = f1 (φ z).1 * f2 (φ z).2 := fun z ↦ by
      have hz : z = (φ z).1.val + (φ z).2.val := by simp [φ]
      have hpr : L.starProjection z = (φ z).1.val := by
        conv_lhs => rw [hz]
        rw [Grassmannian.starProjection_def, map_add,
          Submodule.starProjection_eq_self_iff.mpr (φ z).1.property,
          starProjection_eq_zero_iff_mem_orth.mpr (φ z).2.property, add_zero]
      have horth : z - L.starProjection z = (φ z).2.val := by rw [hpr]; exact sub_eq_of_eq_add' hz
      by_cases hmem : (φ z).2 ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) 1
      · have hA_mem : (a, z) ∈ A := by
          change ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f1, f2]
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact congrArg (fun x ↦ F (a, x)) hpr
      · have hA_nmem : (a, z) ∉ A := by
          change ¬ ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f2]
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hmem, mul_zero]
    have hpos := unitBallVolume_pos (n - d)
    have hrew : (∫⁻ z : EuclideanSpace ℝ (Fin n), f1 (φ z).1 * f2 (φ z).2 ∂volume) =
        ∫⁻ p : L.toSubmodule × L.toSubmoduleᗮ, f1 p.1 * f2 p.2 ∂(volume.map φ) :=
      (lintegral_map ((hf1.comp measurable_fst).mul (hf2.comp measurable_snd))
        hmp.measurable).symm
    have hprod : ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume =
        (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
      rw [lintegral_congr hdec, hrew, hmp.map_eq,
        lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
        volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) zero_le_one,
        one_pow, mul_one]
    rw [hprod, mul_comm (∫⁻ x : L.toSubmodule, f1 x ∂volume), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]; exact measurable_const.mul hG.lintegral_prod_right'

private lemma lintegral_containingProbMeasure_congr {n p : ℕ}
    {M₁ M₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hM : M₁ = M₂)
    (h₁ : Module.finrank ℝ M₁ ≤ p) (h₂ : Module.finrank ℝ M₂ ≤ p) (hp : p ≤ n)
    (f : Grassmannian n p → ℝ≥0∞) :
    (∫⁻ L : Grassmannian.Containing M₁ p, f L.val
        ∂Grassmannian.containingProbMeasure M₁ p h₁ hp) =
      ∫⁻ L : Grassmannian.Containing M₂ p, f L.val
        ∂Grassmannian.containingProbMeasure M₂ p h₂ hp := by
  subst hM; rfl

private lemma measurable_orthSlice_prob {n a b : ℕ} (ha : a ≤ n)
    (κ : Grassmannian n a → Measure (Grassmannian n b))
    [∀ M, IsProbabilityMeasure (κ M)]
    (hact : ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : Grassmannian n a),
      κ (Grassmannian.orthAct Q M) = (κ M).map (Grassmannian.orthAct Q)) :
    Measurable κ := by
  let M₀ := Grassmannian.stdCoord n a ha
  have hquot : Topology.IsQuotientMap
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q M₀) := by
    have hc : Continuous fun Q ↦ Grassmannian.orthAct Q M₀ :=
      (Grassmannian.continuous_orthAct n a).comp (continuous_id.prodMk continuous_const)
    exact hc.isClosedMap.isQuotientMap hc fun M ↦ Grassmannian.exists_orthAct_eq M₀ M
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    rfl isPiSystem_isOpen fun U hU ↦ ?_
  by_cases hU_univ : U = Set.univ
  · subst hU_univ; simp
  have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
  let g : ℕ → Grassmannian n b → ℝ≥0∞ :=
    fun k L ↦ ENNReal.ofReal (min 1 ((k : ℝ) * Metric.infDist L Uᶜ))
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)))
  have hg_mono : Monotone g := fun _ _ hij L ↦ ENNReal.ofReal_le_ofReal
    (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Metric.infDist_nonneg))
  have hg_sup : ∀ L : Grassmannian n b, (⨆ k : ℕ, g k L) = U.indicator 1 L := fun L ↦ by
    by_cases hL : L ∈ U
    · have hd_pos : 0 < Metric.infDist L Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp fun hc ↦ hc hL
      rw [Set.indicator_of_mem hL, Pi.one_apply]
      refine le_antisymm (iSup_le fun _ ↦
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (Metric.infDist L Uᶜ)⁻¹
      exact le_iSup_of_le k (by
        dsimp only [g]
        rw [min_eq_left ((inv_mul_cancel₀ hd_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right hk hd_pos.le)), ENNReal.ofReal_one])
    · simp [g, Set.indicator_of_notMem hL, Metric.infDist_zero_of_mem (show L ∈ Uᶜ from hL)]
  have heq : (fun M : Grassmannian n a ↦ κ M U) =
      fun M ↦ ⨆ k : ℕ, ∫⁻ L, g k L ∂κ M := by
    funext M; rw [← lintegral_iSup (fun k ↦ (hg_cont k).measurable) hg_mono]; simp_rw [hg_sup]
    exact (lintegral_indicator_one hU.measurableSet).symm
  rw [heq]; refine Measurable.iSup fun k ↦ Continuous.measurable (hquot.continuous_iff.mpr ?_)
  have hpull : ((fun M : Grassmannian n a ↦ ∫⁻ L, g k L ∂κ M) ∘
      fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q M₀) =
      fun Q ↦ ∫⁻ L, g k (Grassmannian.orthAct Q L) ∂κ M₀ := funext fun Q ↦ by
    have hmQ : Measurable (Grassmannian.orthAct Q : Grassmannian n b → Grassmannian n b) :=
      ((Grassmannian.continuous_orthAct n b).comp
        (continuous_const.prodMk continuous_id)).measurable
    rw [Function.comp_apply, hact Q M₀, lintegral_map (hg_cont k).measurable hmQ]
  rw [hpull, continuous_iff_continuousAt]; intro Q₀
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun Q ↦ (hg_cont k).measurable.comp
      ((Grassmannian.continuous_orthAct n b).comp
        (continuous_const.prodMk continuous_id)).measurable)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one)
    (by simp) (Filter.Eventually.of_forall fun _ ↦
      ((hg_cont k).comp ((Grassmannian.continuous_orthAct n b).comp
        (continuous_id.prodMk continuous_const))).continuousAt)

private def containingSliceMeasure (n γ p : ℕ) (hγp : γ ≤ p) (hp : p ≤ n)
    (M : Grassmannian n γ) : Measure (Grassmannian n p) :=
  (Grassmannian.containingProbMeasure M.toSubmodule p (M.finrank_eq.trans_le hγp) hp).map
    Subtype.val

private instance instIsProbabilityMeasureContainingSliceMeasure (n γ p : ℕ) (hγp : γ ≤ p)
    (hp : p ≤ n) (M : Grassmannian n γ) :
    IsProbabilityMeasure (containingSliceMeasure n γ p hγp hp M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

private lemma containingSliceMeasure_orthAct {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : Grassmannian n γ) :
    containingSliceMeasure n γ p hγp hp (Grassmannian.orthAct Q M) =
      (containingSliceMeasure n γ p hγp hp M).map (Grassmannian.orthAct Q) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hMp : Module.finrank ℝ M.toSubmodule ≤ p := M.finrank_eq.trans_le hγp
  have hQMp : Module.finrank ℝ (M.toSubmodule.map U.toLinearMap) ≤ p := by
    rw [LinearEquiv.finrank_map_eq, M.finrank_eq]; exact hγp
  have hcomm : (Subtype.val :
      Grassmannian.Containing (M.toSubmodule.map U.toLinearMap) p → Grassmannian n p) ∘
      Grassmannian.mapContaining U = Grassmannian.orthAct Q ∘ Subtype.val :=
    funext fun L ↦ Grassmannian.coe_mapContaining U L
  have hcongr : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hS : S = M.toSubmodule.map U.toLinearMap) (hSp : Module.finrank ℝ S ≤ p),
      (Grassmannian.containingProbMeasure S p hSp hp).map Subtype.val =
        (Grassmannian.containingProbMeasure (M.toSubmodule.map U.toLinearMap) p hQMp hp).map
          Subtype.val := by rintro _ rfl _; rfl
  have hmQ : Measurable (Grassmannian.orthAct Q : Grassmannian n p → Grassmannian n p) :=
    ((Grassmannian.continuous_orthAct n p).comp (continuous_const.prodMk continuous_id)).measurable
  rw [containingSliceMeasure, containingSliceMeasure,
    hcongr _ (Grassmannian.toSubmodule_orthAct Q M) _,
    ← (Grassmannian.measurePreserving_mapContaining U hMp hQMp hp).map_eq,
    Measure.map_map measurable_subtypeVal (by fun_prop), hcomm,
    ← Measure.map_map hmQ measurable_subtypeVal]

private lemma measurable_containingProbMeasure_lintegral {α : Type*} [MeasurableSpace α]
    {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n) {w : α → Grassmannian n γ} (hw : Measurable w)
    {Φ : α × Grassmannian n p → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun a : α ↦
      ∫⁻ L : Grassmannian.Containing (w a).toSubmodule p, Φ (a, L.val)
        ∂Grassmannian.containingProbMeasure (w a).toSubmodule p
          ((w a).finrank_eq.trans_le hγp) hp := by
  let κ : ProbabilityTheory.Kernel (Grassmannian n γ) (Grassmannian n p) :=
    ⟨containingSliceMeasure n γ p hγp hp,
      measurable_orthSlice_prob (hγp.trans hp) _ (containingSliceMeasure_orthAct hγp hp)⟩
  have hker : ProbabilityTheory.IsMarkovKernel (κ.comap w hw) :=
    ⟨fun _ ↦ by dsimp [κ, ProbabilityTheory.Kernel.comap]; infer_instance⟩
  have heq : (fun a : α ↦
      ∫⁻ L : Grassmannian.Containing (w a).toSubmodule p, Φ (a, L.val)
        ∂Grassmannian.containingProbMeasure (w a).toSubmodule p
          ((w a).finrank_eq.trans_le hγp) hp) =
      fun a ↦ ∫⁻ b : Grassmannian n p, Φ (a, b) ∂(κ.comap w hw) a := funext fun a ↦ by
    dsimp only [ProbabilityTheory.Kernel.comap_apply, κ, containingSliceMeasure]
    exact (lintegral_map (hΦ.comp (measurable_const.prodMk measurable_id))
      measurable_subtypeVal).symm
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap w hw) hΦ

private lemma subspaceDet_embedContaining {n p₁ p₂ : ℕ}
    {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrp₁ : Module.finrank ℝ M ≤ p₁) (hrp₂ : Module.finrank ℝ M ≤ p₂)
    (hsum : p₁ + p₂ = n + Module.finrank ℝ M)
    (e : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M)) ≃ₗᵢ[ℝ] Mᗮ)
    (W₁ : Grassmannian (n - Module.finrank ℝ M) (p₁ - Module.finrank ℝ M))
    (W₂ : Grassmannian (n - Module.finrank ℝ M) (p₂ - Module.finrank ℝ M)) :
    subspaceDet
        (Grassmannian.embedContaining e hrp₁ W₁).val.toSubmodule
        (Grassmannian.embedContaining e hrp₂ W₂).val.toSubmodule =
      subspaceDet W₁.toSubmodule W₂.toSubmodule := by
  let φ : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Mᗮ.subtype.comp e.toLinearIsometry.toLinearMap
  have hW₁' : W₁.toSubmodule.map φ ≤ Mᗮ := by rintro _ ⟨w, _, rfl⟩; exact (e w).property
  have hW₂' : W₂.toSubmodule.map φ ≤ Mᗮ := by rintro _ ⟨w, _, rfl⟩; exact (e w).property
  have hdim_map : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M))),
      Module.finrank ℝ (W.map φ) = Module.finrank ℝ W := fun W ↦ by
    have he : e.toLinearIsometry.toLinearMap = e.toLinearMap := rfl
    dsimp only [φ]
    rw [Submodule.map_comp, Submodule.finrank_map_subtype_eq, he,
      LinearEquiv.finrank_map_eq e.toLinearEquiv]
  have hdim_sum : Module.finrank ℝ Mᗮ ≤
      Module.finrank ℝ (W₁.toSubmodule.map φ) + Module.finrank ℝ (W₂.toSubmodule.map φ) := by
    rw [hdim_map, hdim_map, W₁.finrank_eq, W₂.finrank_eq, finrank_orth_eq]
    omega
  rw [Grassmannian.toSubmodule_embedContaining, Grassmannian.toSubmodule_embedContaining,
    subspaceDet_sup_of_le_orthogonal hW₁' hW₂' hdim_sum]
  have hcomap : ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M)))),
      (W.map φ).comap Mᗮ.subtype = W.map e.toLinearMap := fun W ↦ by
    ext y; simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hw_eq⟩ ↦ ⟨w, hw, Subtype.ext hw_eq⟩,
      fun ⟨w, hw, hw_eq⟩ ↦ ⟨w, hw, congrArg Subtype.val hw_eq⟩⟩
  rw [hcomap W₁.toSubmodule, hcomap W₂.toSubmodule, subspaceDet_map_linearIsometryEquiv]

private lemma sup_embedContaining_eq_top {n p₁ p₂ : ℕ}
    {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrp₁ : Module.finrank ℝ M ≤ p₁) (hrp₂ : Module.finrank ℝ M ≤ p₂)
    (e : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M)) ≃ₗᵢ[ℝ] Mᗮ)
    {W₁ : Grassmannian (n - Module.finrank ℝ M) (p₁ - Module.finrank ℝ M)}
    {W₂ : Grassmannian (n - Module.finrank ℝ M) (p₂ - Module.finrank ℝ M)}
    (hsup : W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤) :
    (Grassmannian.embedContaining e hrp₁ W₁).val.toSubmodule ⊔
      (Grassmannian.embedContaining e hrp₂ W₂).val.toSubmodule =
      ⊤ := by
  have hrange : LinearMap.range (Mᗮ.subtype.comp e.toLinearIsometry.toLinearMap) = Mᗮ := by
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨by rintro ⟨w, rfl⟩; exact (e w).property, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hsup' : W₁.toSubmodule.map (Mᗮ.subtype.comp e.toLinearIsometry.toLinearMap) ⊔
      W₂.toSubmodule.map (Mᗮ.subtype.comp e.toLinearIsometry.toLinearMap) = Mᗮ := by
    rw [← Submodule.map_sup, hsup, Submodule.map_top, hrange]
  rw [Grassmannian.toSubmodule_embedContaining, Grassmannian.toSubmodule_embedContaining,
    sup_assoc, sup_left_comm (W₁.toSubmodule.map _) M, ← sup_assoc, sup_idem, hsup',
    eq_top_iff]
  intro x _
  simpa using Submodule.add_mem_sup (Submodule.starProjection_apply_mem M x)
    (Submodule.sub_starProjection_mem_orthogonal (K := M) x)

private lemma ae_transverse_containingProbMeasure {n r p₁ p₂ : ℕ}
    {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hMr : Module.finrank ℝ M = r)
    (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) (hsum : p₁ + p₂ = n + r)
    (L₁ : Grassmannian.Containing M p₁) :
    ∀ᵐ L₂ : Grassmannian.Containing M p₂
        ∂Grassmannian.containingProbMeasure M p₂ (hMr.trans_le (by omega)) hp₂,
      L₁.val.toSubmodule ⊔ L₂.val.toSubmodule = ⊤ := by
  subst r
  set r := Module.finrank ℝ M
  have hrn : r ≤ n := by simpa [r, finrank_euclideanSpace_fin] using Submodule.finrank_le M
  have hrp₁ : r ≤ p₁ := by omega
  have hrp₂ : r ≤ p₂ := by omega
  have hsub₁ : p₁ - r ≤ n - r := by omega
  have hsub₂ : p₂ - r ≤ n - r := by omega
  let e : EuclideanSpace ℝ (Fin (n - r)) ≃ₗᵢ[ℝ] Mᗮ :=
    ((stdOrthonormalBasis ℝ Mᗮ).reindex (finCongr (finrank_orth_eq M))).repr.symm
  let W₁ : Grassmannian (n - r) (p₁ - r) := (Grassmannian.embedContaining e hrp₁).symm L₁
  have hae := Grassmannian.ae_transverse_probMeasure hsub₁ hsub₂ (by omega) W₁
  have hm_set : MeasurableSet
      {L₂ : Grassmannian.Containing M p₂ | L₁.val.toSubmodule ⊔ L₂.val.toSubmodule = ⊤} := by
    have heq : {L₂ : Grassmannian.Containing M p₂ | L₁.val.toSubmodule ⊔ L₂.val.toSubmodule = ⊤} =
        Subtype.val ⁻¹' (Prod.mk L₁.val ⁻¹'
          {x : Grassmannian n p₁ × Grassmannian n p₂ |
            x.1.toSubmodule ⊔ x.2.toSubmodule = ⊤}) := rfl
    rw [heq]
    exact measurable_subtypeVal (measurable_prodMk_left
      (Grassmannian.isOpen_transverse n p₁ p₂ (by omega)).measurableSet)
  rw [Grassmannian.containingProbMeasure_eq_map_embedContaining e hrp₂ hp₂ hsub₂,
    MeasureTheory.ae_map_iff
      (Grassmannian.embedContaining e hrp₂).continuous.measurable.aemeasurable
      hm_set]
  filter_upwards [hae] with W₂ hsup
  have hL₁_eq : L₁ = Grassmannian.embedContaining e hrp₁ W₁ :=
    ((Grassmannian.embedContaining e hrp₁).apply_symm_apply L₁).symm
  change L₁.val.toSubmodule ⊔ (Grassmannian.embedContaining e hrp₂ W₂).val.toSubmodule = ⊤
  rw [hL₁_eq]
  exact sup_embedContaining_eq_top hrp₁ hrp₂ e hsup

/-- **Disintegrated Affine Intersection Blaschke–Petkantschin Formula**:
for `1 ≤ n`, `p₁ ≤ n`, `p₂ ≤ n`, `n ≤ p₁ + p₂`, and Borel measurable
`g : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ → ℝ≥0∞`, disintegration over
`L₀ : Grassmannian n (p₁ + p₂ - n)`, `L₁ : Grassmannian.Containing L₀.toSubmodule p₁`,
`L₂ : Grassmannian.Containing L₀.toSubmodule p₂`, and `t : L₀.toSubmoduleᗮ`. -/
theorem lintegral_affine_inter_blaschke_petkantschin_disintegrated {n p₁ p₂ : ℕ}
    (hn : 1 ≤ n) (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) (hp : n ≤ p₁ + p₂)
    {g : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E₁ : AffineGrassmannian n p₁, ∫⁻ E₂ : AffineGrassmannian n p₂, g (E₁, E₂)
        ∂measure n p₂ hp₂ ∂measure n p₁ hp₁ =
      ENNReal.ofReal (bpInterConst n p₁ (p₁ + p₂ - n)) *
        ∫⁻ L₀ : Grassmannian n (p₁ + p₂ - n),
          ∫⁻ L₁ : Grassmannian.Containing L₀.toSubmodule p₁,
            (∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
              ∫⁻ t : L₀.toSubmoduleᗮ,
                g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) *
                  ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
                    (p₁ + p₂ - n + 1)) ∂volume
              ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
                (by rw [L₀.finrank_eq]; omega) hp₂)
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₁
              (by rw [L₀.finrank_eq]; omega) hp₁
          ∂Grassmannian.probMeasure n (p₁ + p₂ - n) (by omega) := by
  have hm_outer : Measurable fun E₁ : AffineGrassmannian n p₁ ↦
      ∫⁻ E₂ : AffineGrassmannian n p₂, g (E₁, E₂) ∂measure n p₂ hp₂ :=
    hg.lintegral_prod_right'
  rw [lintegral_measure hp₁ hm_outer]
  have hLHS_rew :
      (∫⁻ L₁ : Grassmannian n p₁,
        (∫⁻ x₁ : L₁.toSubmoduleᗮ,
          (∫⁻ E₂ : AffineGrassmannian n p₂, g (mkOfPoint L₁ x₁.val, E₂) ∂measure n p₂ hp₂)
          ∂volume) ∂Grassmannian.probMeasure n p₁ hp₁) =
      ∫⁻ L₁ : Grassmannian n p₁,
        ∫⁻ L₂ : Grassmannian n p₂,
          (∫⁻ x₁ : L₁.toSubmoduleᗮ, ∫⁻ x₂ : L₂.toSubmoduleᗮ,
            g (mkOfPoint L₁ x₁.val, mkOfPoint L₂ x₂.val) ∂volume ∂volume)
          ∂Grassmannian.probMeasure n p₂ hp₂ ∂Grassmannian.probMeasure n p₁ hp₁ := by
    refine lintegral_congr fun L₁ ↦ ?_
    have hinner_x₁ : ∀ x₁ : L₁.toSubmoduleᗮ,
        (∫⁻ E₂ : AffineGrassmannian n p₂, g (mkOfPoint L₁ x₁.val, E₂) ∂measure n p₂ hp₂) =
        ∫⁻ L₂ : Grassmannian n p₂,
          (∫⁻ x₂ : L₂.toSubmoduleᗮ, g (mkOfPoint L₁ x₁.val, mkOfPoint L₂ x₂.val) ∂volume)
          ∂Grassmannian.probMeasure n p₂ hp₂ := fun x₁ ↦
      lintegral_measure hp₂ (hg.comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner_x₁]
    have hm_pair : Measurable fun q : L₁.toSubmoduleᗮ × Grassmannian n p₂ ↦
        ∫⁻ x₂ : q.2.toSubmoduleᗮ, g (mkOfPoint L₁ q.1.val, mkOfPoint q.2 x₂.val) ∂volume :=
      measurable_lintegral_subspace_family
        (W := Grassmannian.orthComplEquiv hp₂ ∘ Prod.snd)
        ((Grassmannian.orthComplEquiv hp₂).continuous.measurable.comp measurable_snd)
        (hg.comp (((measurable_mkOfPoint n p₁).comp
          (measurable_const.prodMk (measurable_subtypeVal.comp
            (measurable_fst.comp measurable_fst)))).prodMk
          ((measurable_mkOfPoint n p₂).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    exact lintegral_lintegral_swap hm_pair.aemeasurable
  rw [hLHS_rew]
  let F : Grassmannian n p₁ × Grassmannian n p₂ → ℝ≥0∞ := fun q ↦
    ∫⁻ x₁ : q.1.toSubmoduleᗮ, ∫⁻ x₂ : q.2.toSubmoduleᗮ,
      g (mkOfPoint q.1 x₁.val, mkOfPoint q.2 x₂.val) ∂volume ∂volume
  have hF : Measurable F := by
    have hH : Measurable fun q : (Grassmannian n p₁ × Grassmannian n p₂) ×
        EuclideanSpace ℝ (Fin n) ↦
        ∫⁻ x₂ : q.1.2.toSubmoduleᗮ, g (mkOfPoint q.1.1 q.2, mkOfPoint q.1.2 x₂.val) ∂volume :=
      measurable_lintegral_subspace_family
        (W := Grassmannian.orthComplEquiv hp₂ ∘ Prod.snd ∘ Prod.fst)
        ((Grassmannian.orthComplEquiv hp₂).continuous.measurable.comp
          (measurable_snd.comp measurable_fst))
        (hg.comp (((measurable_mkOfPoint n p₁).comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_mkOfPoint n p₂).comp
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))))
    exact measurable_lintegral_subspace_family (W := Grassmannian.orthComplEquiv hp₁ ∘ Prod.fst)
      ((Grassmannian.orthComplEquiv hp₁).continuous.measurable.comp measurable_fst) hH
  rw [Grassmannian.lintegral_inter_blaschke_petkantschin hn hp₁ hp₂ hp hF]
  congr 1
  refine lintegral_congr fun L₀ ↦ lintegral_congr fun L₁ ↦ ?_
  have hae := ae_transverse_containingProbMeasure L₀.finrank_eq hp₁ hp₂ (by omega) L₁
  refine lintegral_congr_ae (hae.mono fun L₂ hsup ↦ ?_)
  have hL₀_eq : L₀.toSubmodule = L₁.val.toSubmodule ⊓ L₂.val.toSubmodule := by
    refine Submodule.eq_of_le_of_finrank_eq (le_inf L₁.property L₂.property) ?_
    have h := Submodule.finrank_sup_add_finrank_inf_eq L₁.val.toSubmodule L₂.val.toSubmodule
    rw [hsup, finrank_top, finrank_euclideanSpace_fin, L₁.val.finrank_eq, L₂.val.finrank_eq] at h
    rw [L₀.finrank_eq]
    omega
  let Φ₀ : L₁.val.toSubmoduleᗮ × L₂.val.toSubmoduleᗮ → ℝ≥0∞ :=
    fun p ↦ g (mkOfPoint L₁.val p.1.val, mkOfPoint L₂.val p.2.val)
  have hΦ₀ : Measurable Φ₀ :=
    hg.comp (((continuous_mkOfPoint n p₁).comp
      (continuous_const.prodMk continuous_subtypeVal)).prodMap
      ((continuous_mkOfPoint n p₂).comp
      (continuous_const.prodMk continuous_subtypeVal))).measurable
  dsimp only [F]
  rw [lintegral_orthCompl_pair_eq_inter (by omega) hsup hL₀_eq hΦ₀]
  have hcongr_t : ∀ t : L₀.toSubmoduleᗮ,
      Φ₀ (⟨L₁.val.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩,
          ⟨L₂.val.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ t.val⟩) =
      g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) := fun t ↦ by
    dsimp only [Φ₀]
    have h1 : mkOfPoint L₁.val (L₁.val.toSubmoduleᗮ.starProjection t.val) =
        mkOfPoint L₁.val t.val := by
      rw [mkOfPoint_eq_iff]; refine ⟨rfl, ?_⟩
      rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ t.val)]
    have h2 : mkOfPoint L₂.val (L₂.val.toSubmoduleᗮ.starProjection t.val) =
        mkOfPoint L₂.val t.val := by
      rw [mkOfPoint_eq_iff]; refine ⟨rfl, ?_⟩
      rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ t.val)]
    rw [h1, h2]
  simp_rw [hcongr_t]
  have hm_t : Measurable fun t : L₀.toSubmoduleᗮ ↦ g
      (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) :=
    hg.comp (((continuous_mkOfPoint n p₁).comp
      (continuous_const.prodMk continuous_subtypeVal)).prodMk
      ((continuous_mkOfPoint n p₂).comp
      (continuous_const.prodMk continuous_subtypeVal))).measurable
  rw [mul_right_comm, ← ENNReal.ofReal_mul (subspaceDet_nonneg _ _), ← pow_succ',
    mul_comm, ← lintegral_mul_const _ hm_t]

/-- **Affine Intersection Blaschke–Petkantschin Formula** (Schneider–Weil 2008, Theorem 7.2.8):
for `1 ≤ n`, `p₁ ≤ n`, `p₂ ≤ n`, `n ≤ p₁ + p₂`, and Borel measurable
`g : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ → ℝ≥0∞`, disintegration of
`measure n p₁ hp₁ × measure n p₂ hp₂` along `E ∈ AffineGrassmannian n (p₁ + p₂ - n)`. -/
theorem lintegral_affine_inter_blaschke_petkantschin {n p₁ p₂ : ℕ}
    (hn : 1 ≤ n) (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) (hp : n ≤ p₁ + p₂)
    {g : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E₁ : AffineGrassmannian n p₁, ∫⁻ E₂ : AffineGrassmannian n p₂, g (E₁, E₂)
        ∂measure n p₂ hp₂ ∂measure n p₁ hp₁ =
      ENNReal.ofReal (bpInterConst n p₁ (p₁ + p₂ - n)) *
        ∫⁻ E : AffineGrassmannian n (p₁ + p₂ - n),
          ∫⁻ E₁ : Containing E p₁,
            (∫⁻ E₂ : Containing E p₂,
              g (E₁.val, E₂.val) *
                ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
                  E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
              ∂containingMeasure E p₂ (by omega) hp₂)
            ∂containingMeasure E p₁ (by omega) hp₁
          ∂measure n (p₁ + p₂ - n) (by omega) := by
  rw [lintegral_affine_inter_blaschke_petkantschin_disintegrated hn hp₁ hp₂ hp hg]
  congr 1
  have hswap : ∀ L₀ : Grassmannian n (p₁ + p₂ - n),
      (∫⁻ L₁ : Grassmannian.Containing L₀.toSubmodule p₁,
        (∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
          ∫⁻ t : L₀.toSubmoduleᗮ,
            g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) *
              ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
                (p₁ + p₂ - n + 1)) ∂volume
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
            (by rw [L₀.finrank_eq]; omega) hp₂)
        ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₁
          (by rw [L₀.finrank_eq]; omega) hp₁) =
      ∫⁻ t : L₀.toSubmoduleᗮ,
        ∫⁻ L₁ : Grassmannian.Containing L₀.toSubmodule p₁,
          (∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
            g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) *
              ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
                (p₁ + p₂ - n + 1))
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
              (by rw [L₀.finrank_eq]; omega) hp₂)
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₁
            (by rw [L₀.finrank_eq]; omega) hp₁
        ∂volume := fun L₀ ↦ by
    have hinner_swap : ∀ L₁ : Grassmannian.Containing L₀.toSubmodule p₁,
        (∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
          ∫⁻ t : L₀.toSubmoduleᗮ,
            g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) *
              ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
                (p₁ + p₂ - n + 1)) ∂volume
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
            (by rw [L₀.finrank_eq]; omega) hp₂) =
        ∫⁻ t : L₀.toSubmoduleᗮ,
          ∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
            g (mkOfPoint L₁.val t.val, mkOfPoint L₂.val t.val) *
              ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
                (p₁ + p₂ - n + 1))
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
              (by rw [L₀.finrank_eq]; omega) hp₂
          ∂volume := fun L₁ ↦ by
      have hm_2t : Measurable fun q : Grassmannian.Containing L₀.toSubmodule p₂ × L₀.toSubmoduleᗮ ↦
          g (mkOfPoint L₁.val q.2.val, mkOfPoint q.1.val q.2.val) *
            ENNReal.ofReal (subspaceDet L₁.val.toSubmodule q.1.val.toSubmodule ^
              (p₁ + p₂ - n + 1)) :=
        (hg.comp (((continuous_mkOfPoint n p₁).comp
          (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))).prodMk
          ((continuous_mkOfPoint n p₂).comp
          ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_subtypeVal.comp continuous_snd)))).measurable).mul
          (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
            (measurable_const.prodMk (measurable_subtypeVal.comp measurable_fst))).pow_const
              _).ennreal_ofReal
      exact lintegral_lintegral_swap hm_2t.aemeasurable
    simp_rw [hinner_swap]
    have hm_1t : Measurable fun q : Grassmannian.Containing L₀.toSubmodule p₁ × L₀.toSubmoduleᗮ ↦
        ∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
          g (mkOfPoint q.1.val q.2.val, mkOfPoint L₂.val q.2.val) *
            ENNReal.ofReal (subspaceDet q.1.val.toSubmodule L₂.val.toSubmodule ^
              (p₁ + p₂ - n + 1))
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
            (by rw [L₀.finrank_eq]; omega) hp₂ := by
      let Ψ₂ : (Grassmannian.Containing L₀.toSubmodule p₁ × L₀.toSubmoduleᗮ) ×
          Grassmannian n p₂ → ℝ≥0∞ := fun p ↦
        g (mkOfPoint p.1.1.val p.1.2.val, mkOfPoint p.2 p.1.2.val) *
          ENNReal.ofReal (subspaceDet p.1.1.val.toSubmodule p.2.toSubmodule ^ (p₁ + p₂ - n + 1))
      have hΨ₂ : Measurable Ψ₂ :=
        (hg.comp (((measurable_mkOfPoint n p₁).comp
          ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))).prodMk
          ((measurable_mkOfPoint n p₂).comp
            (measurable_snd.prodMk (measurable_subtypeVal.comp
              (measurable_snd.comp measurable_fst)))))).mul
          (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
            ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
              measurable_snd)).pow_const _).ennreal_ofReal
      exact measurable_containingProbMeasure_lintegral (by omega : p₁ + p₂ - n ≤ p₂) hp₂
        (measurable_const (a := L₀)) hΨ₂
    exact lintegral_lintegral_swap hm_1t.aemeasurable
  simp_rw [hswap]
  let hE : AffineGrassmannian n (p₁ + p₂ - n) → ℝ≥0∞ := fun E ↦
    ∫⁻ E₁ : Containing E p₁,
      (∫⁻ E₂ : Containing E p₂,
        g (E₁.val, E₂.val) *
          ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
        ∂containingMeasure E p₂ (by omega) hp₂)
      ∂containingMeasure E p₁ (by omega) hp₁
  have hhE_rew : ∀ E : AffineGrassmannian n (p₁ + p₂ - n),
      hE E =
      ∫⁻ L₁ : Grassmannian.Containing E.directionGrassmannian.toSubmodule p₁,
        (∫⁻ L₂ : Grassmannian.Containing E.directionGrassmannian.toSubmodule p₂,
          g (mkOfPoint L₁.val E.orthBasepoint, mkOfPoint L₂.val E.orthBasepoint) *
            ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
              (p₁ + p₂ - n + 1))
          ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p₂
            (E.directionGrassmannian.finrank_eq.trans_le (by omega)) hp₂)
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p₁
          (E.directionGrassmannian.finrank_eq.trans_le (by omega)) hp₁ := fun E ↦ by
    have hm_E₁ : Measurable fun E₁ : Containing E p₁ ↦
        ∫⁻ E₂ : Containing E p₂,
          g (E₁.val, E₂.val) *
            ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
              E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
          ∂containingMeasure E p₂ (by omega) hp₂ :=
      ((hg.comp (measurable_subtypeVal.prodMap measurable_subtypeVal)).mul
        (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
          (((measurable_directionGrassmannian n p₁).comp measurable_subtypeVal).prodMap
            ((measurable_directionGrassmannian n p₂).comp measurable_subtypeVal))).pow_const
              _).ennreal_ofReal).lintegral_prod_right'
    dsimp only [hE]
    rw [lintegral_containingMeasure E p₁ (by omega) hp₁ hm_E₁]
    refine lintegral_congr fun L₁ ↦ ?_
    have hm_E₂ : Measurable fun E₂ : Containing E p₂ ↦
        g ((mkContainingEquiv E L₁).val, E₂.val) *
          ENNReal.ofReal (subspaceDet (mkContainingEquiv E L₁).val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1)) :=
      (hg.comp (measurable_const.prodMk measurable_subtypeVal)).mul
        (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
          (measurable_const.prodMk
            ((measurable_directionGrassmannian n p₂).comp measurable_subtypeVal))).pow_const
              _).ennreal_ofReal
    rw [lintegral_containingMeasure E p₂ (by omega) hp₂ hm_E₂]
    refine lintegral_congr fun L₂ ↦ ?_
    simp only [coe_mkContainingEquiv, directionGrassmannian_mkOfPoint]
  have hm_hE : Measurable hE := by
    change Measurable fun E ↦ hE E
    simp_rw [hhE_rew]
    let Ψ₂ : (AffineGrassmannian n (p₁ + p₂ - n) × Grassmannian n p₁) ×
        Grassmannian n p₂ → ℝ≥0∞ := fun p ↦
      g (mkOfPoint p.1.2 p.1.1.orthBasepoint, mkOfPoint p.2 p.1.1.orthBasepoint) *
        ENNReal.ofReal (subspaceDet p.1.2.toSubmodule p.2.toSubmodule ^ (p₁ + p₂ - n + 1))
    have hΨ₂ : Measurable Ψ₂ :=
      (hg.comp (((measurable_mkOfPoint n p₁).comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_orthBasepoint n _).comp (measurable_fst.comp measurable_fst)))).prodMk
        ((measurable_mkOfPoint n p₂).comp
          (measurable_snd.prodMk
            ((measurable_orthBasepoint n _).comp (measurable_fst.comp measurable_fst)))))).mul
        (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).pow_const
            _).ennreal_ofReal
    have hm_inner := measurable_containingProbMeasure_lintegral (by omega : p₁ + p₂ - n ≤ p₂) hp₂
      ((measurable_directionGrassmannian n _).comp measurable_fst) hΨ₂
    exact measurable_containingProbMeasure_lintegral (by omega : p₁ + p₂ - n ≤ p₁) hp₁
      (measurable_directionGrassmannian n _) hm_inner
  symm
  rw [lintegral_measure (by omega : p₁ + p₂ - n ≤ n) hm_hE]
  refine lintegral_congr fun L₀ ↦ lintegral_congr fun t ↦ ?_
  rw [hhE_rew (mkOfPoint L₀ t.val)]
  have ht : (mkOfPoint L₀ t.val).orthBasepoint = t.val := by
    rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr t.property]
  simp_rw [ht]
  have hL₀ : (mkOfPoint L₀ t.val).directionGrassmannian.toSubmodule = L₀.toSubmodule :=
    congrArg Grassmannian.toSubmodule (directionGrassmannian_mkOfPoint L₀ t.val)
  have hinner_congr : ∀ L₁ : Grassmannian n p₁,
      (∫⁻ L₂ : Grassmannian.Containing (mkOfPoint L₀ t.val).directionGrassmannian.toSubmodule p₂,
        g (mkOfPoint L₁ t.val, mkOfPoint L₂.val t.val) *
          ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.val.toSubmodule ^ (p₁ + p₂ - n + 1))
        ∂Grassmannian.containingProbMeasure
            (mkOfPoint L₀ t.val).directionGrassmannian.toSubmodule p₂
          ((mkOfPoint L₀ t.val).directionGrassmannian.finrank_eq.trans_le (by omega)) hp₂) =
      ∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
        g (mkOfPoint L₁ t.val, mkOfPoint L₂.val t.val) *
          ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.val.toSubmodule ^ (p₁ + p₂ - n + 1))
        ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
          (by rw [L₀.finrank_eq]; omega) hp₂ := fun L₁ ↦
    lintegral_containingProbMeasure_congr hL₀ _ _ hp₂
      (fun L₂ ↦ g (mkOfPoint L₁ t.val, mkOfPoint L₂ t.val) *
        ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.toSubmodule ^ (p₁ + p₂ - n + 1)))
  simp_rw [hinner_congr]
  exact lintegral_containingProbMeasure_congr hL₀ _ _ hp₁
    (fun L₁ ↦ ∫⁻ L₂ : Grassmannian.Containing L₀.toSubmodule p₂,
      g (mkOfPoint L₁ t.val, mkOfPoint L₂.val t.val) *
        ENNReal.ofReal (subspaceDet L₁.toSubmodule L₂.val.toSubmodule ^ (p₁ + p₂ - n + 1))
      ∂Grassmannian.containingProbMeasure L₀.toSubmodule p₂
        (by rw [L₀.finrank_eq]; omega) hp₂)

private lemma prod_sphereArea_sub_eq_div {N m : ℕ} (hm : m ≤ N) :
    (∏ i ∈ Finset.range m, sphereArea (N - i)) =
      (∏ j ∈ Finset.range N, sphereArea (j + 1)) /
        (∏ j ∈ Finset.range (N - m), sphereArea (j + 1)) := by
  let Ω : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, sphereArea (j + 1)
  have hΩ : ∀ k : ℕ, Ω k ≠ 0 := fun k ↦
    (Finset.prod_pos fun j _ ↦ sphereArea_pos (Nat.succ_pos j)).ne'
  induction m with
  | zero => simp [Ω, div_self (hΩ N)]
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    rw [Finset.prod_range_succ, ih hm']
    change (Ω N / Ω (N - m)) * sphereArea (N - m) = Ω N / Ω (N - (m + 1))
    have hsucc : Ω (N - m) = Ω (N - (m + 1)) * sphereArea (N - m) := by
      have heq : N - m = (N - (m + 1)) + 1 := by omega
      conv_lhs => rw [heq, show Ω ((N - (m + 1)) + 1) =
        Ω (N - (m + 1)) * sphereArea ((N - (m + 1)) + 1) from
        Finset.prod_range_succ (fun j ↦ sphereArea (j + 1)) (N - (m + 1))]
      rw [← heq]
    have hΩ_ne := hΩ (N - (m + 1))
    have hs_ne := sphereArea_ne_zero (by omega : 0 < N - m)
    rw [hsucc]; field_simp

private lemma bpInterConst_eq_one_of_eq_left {n p₂ : ℕ} (_hp₂ : p₂ ≤ n) :
    bpInterConst n n (n + p₂ - n) = 1 := by
  have hsub : n + p₂ - n = p₂ := by omega
  rw [hsub, bpInterConst_def, Nat.sub_self, bpSphereConst_zero, bpSphereConst_self,
    bpSphereConst_zero, mul_one, one_mul,
    mul_one_div_cancel (bpSphereConst_ne_zero n (n - p₂))]

private lemma bpInterConst_eq_one_of_eq_right {n p₁ : ℕ} (_hp₁ : p₁ ≤ n) :
    bpInterConst n p₁ (p₁ + n - n) = 1 := by
  have hsub : p₁ + n - n = p₁ := by omega
  rw [hsub, bpInterConst_def, Nat.sub_self, bpSphereConst_zero, bpSphereConst_self,
    bpSphereConst_zero, mul_one, mul_one,
    mul_one_div_cancel (bpSphereConst_ne_zero n (n - p₁))]

private lemma lintegral_containingProbMeasure_pair_subspaceDet {n r p₁ p₂ : ℕ}
    {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hMr : Module.finrank ℝ M = r)
    (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) (hsum : p₁ + p₂ = n + r) :
    (∫⁻ L₁ : Grassmannian.Containing M p₁,
      (∫⁻ L₂ : Grassmannian.Containing M p₂,
        ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^ (r + 1))
        ∂Grassmannian.containingProbMeasure M p₂ (hMr.trans_le (by omega)) hp₂)
      ∂Grassmannian.containingProbMeasure M p₁ (hMr.trans_le (by omega)) hp₁) =
    ∫⁻ W₁ : Grassmannian (n - r) (p₁ - r),
      (∫⁻ W₂ : Grassmannian (n - r) (p₂ - r),
        ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (r + 1))
        ∂Grassmannian.probMeasure (n - r) (p₂ - r) (by omega))
      ∂Grassmannian.probMeasure (n - r) (p₁ - r) (by omega) := by
  subst r
  have hrn : Module.finrank ℝ M ≤ n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le M
  have hrp₁ : Module.finrank ℝ M ≤ p₁ := by omega
  have hrp₂ : Module.finrank ℝ M ≤ p₂ := by omega
  have hsub₁ : p₁ - Module.finrank ℝ M ≤ n - Module.finrank ℝ M := by omega
  have hsub₂ : p₂ - Module.finrank ℝ M ≤ n - Module.finrank ℝ M := by omega
  let e : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ M)) ≃ₗᵢ[ℝ] Mᗮ :=
    ((stdOrthonormalBasis ℝ Mᗮ).reindex (finCongr (finrank_orth_eq M))).repr.symm
  rw [Grassmannian.containingProbMeasure_eq_map_embedContaining e hrp₁ hp₁ hsub₁]
  have hm_emb₁ : Measurable fun L₁ : Grassmannian.Containing M p₁ ↦
      ∫⁻ L₂ : Grassmannian.Containing M p₂,
        ENNReal.ofReal (subspaceDet L₁.val.toSubmodule L₂.val.toSubmodule ^
          (Module.finrank ℝ M + 1))
        ∂Grassmannian.containingProbMeasure M p₂ hrp₂ hp₂ :=
    measurable_containingProbMeasure_lintegral hrp₂ hp₂
      (measurable_const (a := (⟨M, rfl⟩ : Grassmannian n (Module.finrank ℝ M))))
      (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
        (measurable_subtypeVal.prodMap measurable_id)).pow_const _).ennreal_ofReal
  rw [lintegral_map hm_emb₁ (Grassmannian.embedContaining e hrp₁).continuous.measurable]
  have hinner_W₁ : ∀ W₁ : Grassmannian (n - Module.finrank ℝ M) (p₁ - Module.finrank ℝ M),
      (∫⁻ L₂ : Grassmannian.Containing M p₂,
        ENNReal.ofReal (subspaceDet (Grassmannian.embedContaining e hrp₁ W₁).val.toSubmodule
          L₂.val.toSubmodule ^ (Module.finrank ℝ M + 1))
        ∂Grassmannian.containingProbMeasure M p₂ hrp₂ hp₂) =
      ∫⁻ W₂ : Grassmannian (n - Module.finrank ℝ M) (p₂ - Module.finrank ℝ M),
        ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (Module.finrank ℝ M + 1))
        ∂Grassmannian.probMeasure (n - Module.finrank ℝ M) (p₂ - Module.finrank ℝ M)
          hsub₂ := fun W₁ ↦ by
    rw [Grassmannian.containingProbMeasure_eq_map_embedContaining e hrp₂ hp₂ hsub₂,
      lintegral_map
        (f := fun L₂ : Grassmannian.Containing M p₂ ↦
          ENNReal.ofReal (subspaceDet (Grassmannian.embedContaining e hrp₁ W₁).val.toSubmodule
            L₂.val.toSubmodule ^ (Module.finrank ℝ M + 1)))
        (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
          ((measurable_const (a := (Grassmannian.embedContaining e hrp₁ W₁).val)).prodMk
            measurable_subtypeVal)).pow_const _).ennreal_ofReal
        (Grassmannian.embedContaining e hrp₂).continuous.measurable]
    refine lintegral_congr fun W₂ ↦ ?_
    rw [subspaceDet_embedContaining hrp₁ hrp₂ hsum e W₁ W₂]
  simp_rw [hinner_W₁]

private lemma lintegral_containing_subspaceDet_succ {n p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) (hp : n ≤ p₁ + p₂)
    (E : AffineGrassmannian n (p₁ + p₂ - n)) :
    (∫⁻ E₁ : Containing E p₁,
      (∫⁻ E₂ : Containing E p₂,
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
          E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
        ∂containingMeasure E p₂ (by omega) hp₂)
      ∂containingMeasure E p₁ (by omega) hp₁) =
    ENNReal.ofReal (((sphereArea (n + 1) * sphereArea (p₁ + p₂ - n + 1)) /
        (sphereArea (p₁ + 1) * sphereArea (p₂ + 1))) /
      bpInterConst n p₁ (p₁ + p₂ - n)) := by
  have h1 : ∀ E₁ : Containing E p₁,
      (∫⁻ E₂ : Containing E p₂,
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
          E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
        ∂containingMeasure E p₂ (by omega) hp₂) =
      ∫⁻ L₂ : Grassmannian.Containing E.directionGrassmannian.toSubmodule p₂,
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule L₂.val.toSubmodule ^
          (p₁ + p₂ - n + 1))
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p₂
          (E.directionGrassmannian.finrank_eq.trans_le (by omega)) hp₂ := fun E₁ ↦ by
    have hm : Measurable fun E₂ : Containing E p₂ ↦
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
          E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1)) :=
      (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
        (measurable_const.prodMk
          ((measurable_directionGrassmannian n p₂).comp measurable_subtypeVal))).pow_const
            _).ennreal_ofReal
    rw [lintegral_containingMeasure E p₂ (by omega) hp₂ hm]
    refine lintegral_congr fun L₂ ↦ ?_
    rw [directionGrassmannian_mkContainingEquiv]
  simp_rw [h1]
  have hm_L₁ : Measurable fun E₁ : Containing E p₁ ↦
      ∫⁻ L₂ : Grassmannian.Containing E.directionGrassmannian.toSubmodule p₂,
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule L₂.val.toSubmodule ^
          (p₁ + p₂ - n + 1))
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p₂
          (E.directionGrassmannian.finrank_eq.trans_le (by omega)) hp₂ := by
    let Ψ : Containing E p₁ × Grassmannian n p₂ → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (subspaceDet q.1.val.directionGrassmannian.toSubmodule q.2.toSubmodule ^
        (p₁ + p₂ - n + 1))
    have hΨ : Measurable Ψ :=
      (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
        (((measurable_directionGrassmannian n p₁).comp measurable_subtypeVal).prodMap
          measurable_id)).pow_const _).ennreal_ofReal
    exact measurable_containingProbMeasure_lintegral (by omega : p₁ + p₂ - n ≤ p₂) hp₂
      (measurable_const (a := E.directionGrassmannian)) hΨ
  rw [lintegral_containingMeasure E p₁ (by omega) hp₁ hm_L₁]
  simp_rw [directionGrassmannian_mkContainingEquiv]
  rw [lintegral_containingProbMeasure_pair_subspaceDet E.directionGrassmannian.finrank_eq
    hp₁ hp₂ (by omega)]
  set r := p₁ + p₂ - n
  have hr_eq : r = p₁ + p₂ - n := rfl
  rcases Nat.eq_zero_or_pos (p₁ - r) with ha0 | ha1
  · have hp₂n : p₂ = n := by omega
    have hrp₁' : r = p₁ := by omega
    have hbot : ∀ W₁ : Grassmannian (n - r) (p₁ - r), W₁.toSubmodule = ⊥ := fun W₁ ↦
      Submodule.finrank_eq_zero.mp (W₁.finrank_eq.trans ha0)
    simp_rw [hbot, subspaceDet_bot_left, one_pow, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    have hconst1 : ((sphereArea (n + 1) * sphereArea (r + 1)) /
        (sphereArea (p₁ + 1) * sphereArea (p₂ + 1))) / bpInterConst n p₁ r = 1 := by
      have hbp : bpInterConst n p₁ r = 1 := by
        rw [show r = p₁ + n - n by omega]; exact bpInterConst_eq_one_of_eq_right hp₁
      rw [← hrp₁'] at hbp
      rw [hp₂n, ← hrp₁', hbp, div_one, mul_comm (sphereArea (n + 1)),
        div_self (mul_ne_zero (sphereArea_ne_zero (Nat.succ_pos r))
          (sphereArea_ne_zero (Nat.succ_pos n)))]
    rw [hconst1, ENNReal.ofReal_one]
  rcases Nat.eq_zero_or_pos (p₂ - r) with hb0 | hb1
  · have hp₁n : p₁ = n := by omega
    have hrp₂' : r = p₂ := by omega
    have hbot : ∀ W₂ : Grassmannian (n - r) (p₂ - r), W₂.toSubmodule = ⊥ := fun W₂ ↦
      Submodule.finrank_eq_zero.mp (W₂.finrank_eq.trans hb0)
    simp_rw [hbot, subspaceDet_bot_right, one_pow, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    have hconst1 : ((sphereArea (n + 1) * sphereArea (r + 1)) /
        (sphereArea (p₁ + 1) * sphereArea (p₂ + 1))) / bpInterConst n p₁ r = 1 := by
      have hbp : bpInterConst n p₁ r = 1 := by
        rw [hp₁n, show r = n + p₂ - n by omega]; exact bpInterConst_eq_one_of_eq_left hp₂
      rw [hp₁n] at hbp
      rw [hp₁n, ← hrp₂', hbp, div_one, mul_comm (sphereArea (n + 1)),
        div_self (mul_ne_zero (sphereArea_ne_zero (Nat.succ_pos r))
          (sphereArea_ne_zero (Nat.succ_pos n)))]
    rw [hconst1, ENNReal.ofReal_one]
  have hmom : ∀ W₁ : Grassmannian (n - r) (p₁ - r),
      (∫⁻ W₂ : Grassmannian (n - r) (p₂ - r),
        ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (r + 1))
        ∂Grassmannian.probMeasure (n - r) (p₂ - r) (by omega)) =
      ENNReal.ofReal (∏ i ∈ Finset.range ((n - r) - (p₁ - r)),
        Real.Gamma ((((n - r : ℕ) : ℝ) - i) / 2) *
          Real.Gamma ((((p₂ - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2) /
          (Real.Gamma ((((n - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2) *
            Real.Gamma ((((p₂ - r : ℕ) : ℝ) - i) / 2))) := fun W₁ ↦ by
    have h := lintegral_subspaceDet_rpow (n := n - r) (r := p₁ - r) (k := p₂ - r)
      ha1 (by omega) hb1 (by omega) (by omega) (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)) W₁
    simpa only [Real.rpow_natCast] using h
  rw [lintegral_congr hmom, lintegral_const, measure_univ, mul_one]
  congr 1
  have hrange_eq : (n - r) - (p₁ - r) = p₂ - r := by omega
  rw [hrange_eq]
  have hfac : ∀ i ∈ Finset.range (p₂ - r),
      Real.Gamma ((((n - r : ℕ) : ℝ) - i) / 2) *
        Real.Gamma ((((p₂ - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2) /
        (Real.Gamma ((((n - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2) *
          Real.Gamma ((((p₂ - r : ℕ) : ℝ) - i) / 2)) =
      (sphereArea (n - i + 1) * sphereArea (p₂ - r - i)) /
        (sphereArea (n - r - i) * sphereArea (p₂ - i + 1)) := fun i hi ↦ by
    have hi_lt : i < p₂ - r := Finset.mem_range.mp hi
    have hG_eq : ∀ m : ℕ, 0 < m →
        Real.Gamma ((m : ℝ) / 2) = 2 * Real.pi ^ ((m : ℝ) / 2) / sphereArea m := fun m hm ↦ by
      rw [sphereArea_def]
      have hG : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      field_simp
    have hri : r ≤ p₂ := by omega
    have hip : i ≤ p₂ := by omega
    have hrn : r ≤ n := by omega
    have hin : i ≤ n := by omega
    have h1 : (((n - r : ℕ) : ℝ) - i) / 2 = (((n - r - i : ℕ) : ℝ)) / 2 := by
      simp only [Nat.cast_sub hrn, Nat.cast_sub (by omega : i ≤ n - r)]
    have h2 : (((p₂ - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2 =
        (((p₂ - i + 1 : ℕ) : ℝ)) / 2 := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hri, Nat.cast_sub hip]; ring
    have h3 : (((n - r : ℕ) : ℝ) - i + ((r + 1 : ℕ) : ℝ)) / 2 =
        (((n - i + 1 : ℕ) : ℝ)) / 2 := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hrn, Nat.cast_sub hin]; ring
    have h4 : (((p₂ - r : ℕ) : ℝ) - i) / 2 = (((p₂ - r - i : ℕ) : ℝ)) / 2 := by
      simp only [Nat.cast_sub hri, Nat.cast_sub (by omega : i ≤ p₂ - r)]
    rw [h1, h2, h3, h4,
      hG_eq (n - r - i) (by omega), hG_eq (p₂ - i + 1) (by omega),
      hG_eq (n - i + 1) (by omega), hG_eq (p₂ - r - i) (by omega)]
    have hw1 : sphereArea (n - r - i) ≠ 0 := sphereArea_ne_zero (by omega)
    have hw2 : sphereArea (p₂ - i + 1) ≠ 0 := sphereArea_ne_zero (by omega)
    have hw3 : sphereArea (n - i + 1) ≠ 0 := sphereArea_ne_zero (by omega)
    have hw4 : sphereArea (p₂ - r - i) ≠ 0 := sphereArea_ne_zero (by omega)
    have hpi : Real.pi ^ (((n - r - i : ℕ) : ℝ) / 2) *
        Real.pi ^ (((p₂ - i + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) *
          Real.pi ^ (((p₂ - r - i : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
      congr 1
      have hcast : ((n - r - i : ℕ) : ℝ) + ((p₂ - i + 1 : ℕ) : ℝ) =
          ((n - i + 1 : ℕ) : ℝ) + ((p₂ - r - i : ℕ) : ℝ) := by
        exact_mod_cast (show (n - r - i) + (p₂ - i + 1) = (n - i + 1) + (p₂ - r - i) by omega)
      linarith
    have hp1 : Real.pi ^ (((n - r - i : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hp2 : Real.pi ^ (((p₂ - i + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hp3 : Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hp4 : Real.pi ^ (((p₂ - r - i : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    calc (2 * Real.pi ^ (((n - r - i : ℕ) : ℝ) / 2) / sphereArea (n - r - i)) *
          (2 * Real.pi ^ (((p₂ - i + 1 : ℕ) : ℝ) / 2) / sphereArea (p₂ - i + 1)) /
          ((2 * Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) / sphereArea (n - i + 1)) *
            (2 * Real.pi ^ (((p₂ - r - i : ℕ) : ℝ) / 2) / sphereArea (p₂ - r - i)))
        = (4 * (Real.pi ^ (((n - r - i : ℕ) : ℝ) / 2) *
            Real.pi ^ (((p₂ - i + 1 : ℕ) : ℝ) / 2))) /
          (4 * (Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) *
            Real.pi ^ (((p₂ - r - i : ℕ) : ℝ) / 2))) *
          ((sphereArea (n - i + 1) * sphereArea (p₂ - r - i)) /
            (sphereArea (n - r - i) * sphereArea (p₂ - i + 1))) := by
          field_simp
      _ = (sphereArea (n - i + 1) * sphereArea (p₂ - r - i)) /
            (sphereArea (n - r - i) * sphereArea (p₂ - i + 1)) := by
          rw [hpi, div_self (mul_ne_zero (by norm_num) (mul_ne_zero hp3 hp4)), one_mul]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have hshift : ∀ M : ℕ, p₂ - r ≤ M →
      (∏ i ∈ Finset.range (p₂ - r), sphereArea (M - i + 1)) =
      ∏ i ∈ Finset.range (p₂ - r), sphereArea ((M + 1) - i) := fun M hM ↦
    Finset.prod_congr rfl fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      congr 1; omega
  rw [hshift n (by omega), hshift p₂ (Nat.sub_le p₂ r),
    prod_sphereArea_sub_eq_div (by omega : p₂ - r ≤ n + 1),
    prod_sphereArea_sub_eq_div (by omega : p₂ - r ≤ p₂ - r),
    prod_sphereArea_sub_eq_div (by omega : p₂ - r ≤ n - r),
    prod_sphereArea_sub_eq_div (by omega : p₂ - r ≤ p₂ + 1),
    bpInterConst_eq_prod_sphereArea_div (by omega : r ≤ p₁) hp₁]
  have hs1 : (n + 1) - (p₂ - r) = p₁ + 1 := by omega
  have hs2 : (p₂ - r) - (p₂ - r) = 0 := by omega
  have hs3 : (n - r) - (p₂ - r) = p₁ - r := by omega
  have hs4 : (p₂ + 1) - (p₂ - r) = r + 1 := by omega
  have hs5 : n - p₁ = p₂ - r := by omega
  have hs6 : p₂ - r + r = p₂ := by omega
  rw [hs1, hs2, hs3, hs4, hs5, hs6, ← hr_eq]
  let Ω : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, sphereArea (j + 1)
  have hΩ : ∀ k : ℕ, Ω k ≠ 0 := fun k ↦
    (Finset.prod_pos fun j _ ↦ sphereArea_pos (Nat.succ_pos j)).ne'
  have hΩ_succ : ∀ k : ℕ, Ω (k + 1) = Ω k * sphereArea (k + 1) := fun k ↦
    Finset.prod_range_succ (fun j ↦ sphereArea (j + 1)) k
  change (Ω (n + 1) / Ω (p₁ + 1) * (Ω (p₂ - r) / Ω 0)) /
      (Ω (n - r) / Ω (p₁ - r) * (Ω (p₂ + 1) / Ω (r + 1))) =
    (sphereArea (n + 1) * sphereArea (r + 1) / (sphereArea (p₁ + 1) * sphereArea (p₂ + 1))) /
      (Ω (n - r) * Ω p₁ * Ω p₂ / (Ω n * Ω r * Ω (p₂ - r) * Ω (p₁ - r)))
  rw [hΩ_succ n, hΩ_succ r, hΩ_succ p₁, hΩ_succ p₂, show Ω 0 = 1 from Finset.prod_range_zero _,
    div_one]
  have h_a := hΩ n; have h_b := hΩ r; have h_c := hΩ p₁; have h_d := hΩ p₂
  have h_e := hΩ (n - r); have h_f := hΩ (p₂ - r); have h_g := hΩ (p₁ - r)
  have h_w1 := sphereArea_ne_zero (Nat.succ_pos n)
  have h_w2 := sphereArea_ne_zero (Nat.succ_pos r)
  have h_w3 := sphereArea_ne_zero (Nat.succ_pos p₁)
  have h_w4 := sphereArea_ne_zero (Nat.succ_pos p₂)
  field_simp

/-- **Binary Affine Intersection Pushforward Formula**:
for `1 ≤ n`, `p₁ ≤ n`, `p₂ ≤ n`, `n ≤ p₁ + p₂`, `r = p₁ + p₂ - n`, and Borel measurable
`f : AffineGrassmannian n r → ℝ≥0∞`, integrating `f (interAffine hr E₁ E₂)` against
`measure n p₁ hp₁ × measure n p₂ hp₂` equals
`((sphereArea (n + 1) * sphereArea (r + 1)) / (sphereArea (p₁ + 1) * sphereArea (p₂ + 1)))`
times `∫⁻ E, f E ∂measure n r hr`. -/
theorem lintegral_binary_interAffine {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : p₁ ≤ n)
    (hp₂ : p₂ ≤ n) (hp : n ≤ p₁ + p₂)
    {f : AffineGrassmannian n (p₁ + p₂ - n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E₁ : AffineGrassmannian n p₁, ∫⁻ E₂ : AffineGrassmannian n p₂,
        f (interAffine (by omega : p₁ + p₂ - n ≤ n) E₁ E₂)
        ∂measure n p₂ hp₂ ∂measure n p₁ hp₁ =
      ENNReal.ofReal ((sphereArea (n + 1) * sphereArea (p₁ + p₂ - n + 1)) /
          (sphereArea (p₁ + 1) * sphereArea (p₂ + 1))) *
        ∫⁻ E : AffineGrassmannian n (p₁ + p₂ - n),
          f E ∂measure n (p₁ + p₂ - n) (by omega) := by
  have hr : p₁ + p₂ - n ≤ n := by omega
  have hg : Measurable fun q : AffineGrassmannian n p₁ × AffineGrassmannian n p₂ ↦
      f (interAffine hr q.1 q.2) :=
    hf.comp (measurable_interAffine hr (by omega))
  rw [lintegral_affine_inter_blaschke_petkantschin hn hp₁ hp₂ hp hg]
  have hcongr : ∀ E : AffineGrassmannian n (p₁ + p₂ - n),
      (∫⁻ E₁ : Containing E p₁,
        (∫⁻ E₂ : Containing E p₂,
          f (interAffine hr E₁.val E₂.val) *
            ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
              E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
          ∂containingMeasure E p₂ (by omega) hp₂)
        ∂containingMeasure E p₁ (by omega) hp₁) =
      f E *
        ∫⁻ E₁ : Containing E p₁,
          (∫⁻ E₂ : Containing E p₂,
            ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
              E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
            ∂containingMeasure E p₂ (by omega) hp₂)
          ∂containingMeasure E p₁ (by omega) hp₁ := fun E ↦ by
    have hpt : ∀ (E₁ : Containing E p₁) (E₂ : Containing E p₂),
        f (interAffine hr E₁.val E₂.val) *
          ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1)) =
        f E *
          ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1)) := fun E₁ E₂ ↦ by
      by_cases hsup : E₁.val.toAffineSubspace.direction ⊔ E₂.val.toAffineSubspace.direction = ⊤
      · have hE_eq : interAffine hr E₁.val E₂.val = E := by
          apply SetLike.coe_injective
          rw [coe_interAffine_of_sup_eq_top hr (by omega) hsup]
          refine Set.Subset.antisymm ?_ (Set.subset_inter E₁.property E₂.property)
          have hsub_aff : E.toAffineSubspace ≤
              (interAffine hr E₁.val E₂.val).toAffineSubspace := fun y hy ↦ by
            change y ∈
              ((interAffine hr E₁.val E₂.val).toAffineSubspace : Set (EuclideanSpace ℝ (Fin n)))
            rw [EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace,
              coe_interAffine_of_sup_eq_top hr (by omega) hsup]
            exact Set.subset_inter E₁.property E₂.property hy
          have hdir_eq : (interAffine hr E₁.val E₂.val).toAffineSubspace.direction =
              E.toAffineSubspace.direction :=
            (Submodule.eq_of_le_of_finrank_eq
              (AffineSubspace.direction_le hsub_aff)
              (by rw [E.finrank_direction, (interAffine hr E₁.val E₂.val).finrank_direction])).symm
          intro y hy
          have hy' : y ∈ (interAffine hr E₁.val E₂.val : Set (EuclideanSpace ℝ (Fin n))) := by
            rw [coe_interAffine_of_sup_eq_top hr (by omega) hsup]; exact hy
          obtain ⟨x, hx⟩ := E.nonempty
          have hx' : x ∈ interAffine hr E₁.val E₂.val := hsub_aff hx
          have hdir_mem : y -ᵥ x ∈ E.toAffineSubspace.direction := by
            rw [← hdir_eq]; exact AffineSubspace.vsub_mem_direction hy' hx'
          simpa using AffineSubspace.vadd_mem_of_mem_direction hdir_mem hx
        rw [hE_eq]
      · have hdet0 : subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule = 0 := by
          rw [subspaceDet_eq_zero_iff_of_ge (by
            rw [finrank_euclideanSpace_fin, E₁.val.directionGrassmannian.finrank_eq,
              E₂.val.directionGrassmannian.finrank_eq]; exact hp)]
          simpa [toSubmodule_directionGrassmannian] using hsup
        rw [hdet0]
        simp
    simp_rw [hpt]
    have hm_inner : ∀ E₁ : Containing E p₁, Measurable fun E₂ : Containing E p₂ ↦
        ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
          E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1)) := fun E₁ ↦
      (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
        (measurable_const.prodMk
          ((measurable_directionGrassmannian n p₂).comp measurable_subtypeVal))).pow_const
            _).ennreal_ofReal
    have hm_outer : Measurable fun E₁ : Containing E p₁ ↦
        ∫⁻ E₂ : Containing E p₂,
          ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
          ∂containingMeasure E p₂ (by omega) hp₂ := by
      have h1 : ∀ E₁ : Containing E p₁,
          (∫⁻ E₂ : Containing E p₂,
            ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
              E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
            ∂containingMeasure E p₂ (by omega) hp₂) =
          ∫⁻ L₂ : Grassmannian.Containing E.directionGrassmannian.toSubmodule p₂,
            ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
                L₂.val.toSubmodule ^
              (p₁ + p₂ - n + 1))
            ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p₂
              (E.directionGrassmannian.finrank_eq.trans_le (by omega)) hp₂ := fun E₁ ↦ by
        rw [lintegral_containingMeasure E p₂ (by omega) hp₂ (hm_inner E₁)]
        exact lintegral_congr fun L₂ ↦ by rw [directionGrassmannian_mkContainingEquiv]
      simp_rw [h1]
      exact measurable_containingProbMeasure_lintegral (by omega : p₁ + p₂ - n ≤ p₂) hp₂
        (measurable_const (a := E.directionGrassmannian))
        (((measurable_subspaceDet_grassmannian n p₁ p₂).comp
          (((measurable_directionGrassmannian n p₁).comp measurable_subtypeVal).prodMap
            measurable_id)).pow_const _).ennreal_ofReal
    have hpull_in : ∀ E₁ : Containing E p₁,
        (∫⁻ E₂ : Containing E p₂,
          f E * ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
          ∂containingMeasure E p₂ (by omega) hp₂) =
        f E * ∫⁻ E₂ : Containing E p₂,
          ENNReal.ofReal (subspaceDet E₁.val.directionGrassmannian.toSubmodule
            E₂.val.directionGrassmannian.toSubmodule ^ (p₁ + p₂ - n + 1))
          ∂containingMeasure E p₂ (by omega) hp₂ := fun E₁ ↦
      lintegral_const_mul (f E) (hm_inner E₁)
    simp_rw [hpull_in]
    exact lintegral_const_mul (f E) hm_outer
  simp_rw [hcongr, lintegral_containing_subspaceDet_succ hp₁ hp₂ hp,
    lintegral_mul_const _ hf]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (bpInterConst_nonneg n p₁ (p₁ + p₂ - n)),
    mul_comm (∫⁻ E : AffineGrassmannian n (p₁ + p₂ - n),
      f E ∂measure n (p₁ + p₂ - n) (by omega))]
  congr 2
  rw [mul_comm]
  exact div_mul_cancel₀ _ (bpInterConst_ne_zero n p₁ (p₁ + p₂ - n))

end AffineIntersectionBP

end AffineGrassmannian

end EuclideanSpace

end

