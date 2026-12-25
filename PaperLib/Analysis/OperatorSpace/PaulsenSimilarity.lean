module

public import PaperLib.Analysis.OperatorSpace.SubalgebraClosure
public import PaperLib.Analysis.OperatorSpace.HaagerupPaulsenWittstock

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Algebra.Algebra.StrictPositivity

/-!
# Paulsen's Similarity Theorem for Completely Bounded Homomorphisms

This module proves **Paulsen's similarity theorem** (`[Paulsen02]`, Theorem 9.1) for completely
bounded unital algebra homomorphisms `θ : A →ₐ[ℂ] (H →L[ℂ] H)`:

1. **Similarity conjugation** (`AlgHom.conjCLM`, `AlgHom.continuous_conjCLM`): conjugating `θ` by
   an invertible operator `S : (H →L[ℂ] H)ˣ` via `a ↦ (↑S⁻¹) ∘L θ a ∘L (↑S)`.
2. **Reverse condition-number bound**
   (`AlgHom.ecbNorm_le_conditionNumber_of_similarity_isCompleteContraction`): if `θ.conjCLM S` is
   completely contractive, then `θ` is completely bounded with `‖θ‖_cb ≤ ‖S‖ * ‖S⁻¹‖`.
3. **Paulsen's similarity theorem** (`AlgHom.exists_similarity_isCompleteContraction_cstar`,
   `AlgHom.exists_similarity_isCompleteContraction`,
   `AlgHom.ecbNorm_toReal_eq_sInf_conditionNumber`): every continuous completely bounded unital
   homomorphism `θ : A →ₐ[ℂ] (H →L[ℂ] H)` on a subalgebra `A ≤ B` of a unital C⋆-algebra `B`
   (and in particular `A ≤ (K →L[ℂ] K)`) is similar via `S : (H →L[ℂ] H)ˣ` to a complete
   contraction `θ.conjCLM S` with `‖S‖ * ‖S⁻¹‖ ≤ ‖θ‖_cb`, yielding the infimum equality
   `‖θ‖_cb = inf {‖S‖ * ‖S⁻¹‖}`.
4. **Sharpness witness** (`AlgHom.exists_fin_two_upperTriangular_similarity_witness`): a concrete
   upper-triangular subalgebra homomorphism on `EuclideanSpace ℂ (Fin 2)` with `‖θ‖_cb = 2 > 1`
   and an explicit diagonal similarity achieving `‖S‖ * ‖S⁻¹‖ = 2`.

## Main declarations

* `AlgHom.conjCLM`, `AlgHom.conjCLM_def`, `AlgHom.conjCLM_apply`, `AlgHom.conjCLM_one`,
  `AlgHom.conjCLM_conjCLM`, `AlgHom.continuous_conjCLM`.
* `AlgHom.ecbNorm_le_conditionNumber_of_similarity_isCompleteContraction`.
* `AlgHom.exists_similarity_isCompleteContraction_cstar`,
  `AlgHom.exists_similarity_isCompleteContraction`,
  `AlgHom.ecbNorm_toReal_eq_sInf_conditionNumber`.
* `AlgHom.exists_fin_two_upperTriangular_similarity_witness`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

universe u v

namespace AlgHom

section SimilarityConjugation

variable {𝕜 A H : Type*} [NontriviallyNormedField 𝕜] [Semiring A] [Algebra 𝕜 A]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Similarity conjugation of a unital algebra homomorphism `θ : A →ₐ[𝕜] (H →L[𝕜] H)` by an
invertible operator `S : (H →L[𝕜] H)ˣ`, sending `a ↦ (↑S⁻¹ : H →L[𝕜] H) ∘L θ a ∘L (↑S)`. -/
@[expose] def conjCLM (θ : A →ₐ[𝕜] (H →L[𝕜] H)) (S : (H →L[𝕜] H)ˣ) : A →ₐ[𝕜] (H →L[𝕜] H) where
  toFun a := (↑S⁻¹ : H →L[𝕜] H).comp ((θ a).comp (↑S : H →L[𝕜] H))
  map_one' := by simp [← ContinuousLinearMap.mul_def]
  map_mul' a b := by
    ext v
    simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← mul_apply_eq_comp (↑S : H →L[𝕜] H) (↑S⁻¹ : H →L[𝕜] H), Units.mul_inv,
      one_apply_eq_self]
  map_zero' := by simp
  map_add' a b := by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  commutes' c := by
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, one_apply_eq_self,
      one_apply_eq_self, map_smul]
    rw [← mul_apply_eq_comp (↑S⁻¹ : H →L[𝕜] H) (↑S : H →L[𝕜] H), Units.inv_mul,
      one_apply_eq_self]

/-- Definitional unfolding of `AlgHom.conjCLM`. -/
theorem conjCLM_def (θ : A →ₐ[𝕜] (H →L[𝕜] H)) (S : (H →L[𝕜] H)ˣ) (a : A) :
    θ.conjCLM S a = (↑S⁻¹ : H →L[𝕜] H).comp ((θ a).comp (↑S : H →L[𝕜] H)) := rfl

/-- Pointwise evaluation of `AlgHom.conjCLM`. -/
@[simp, grind =] theorem conjCLM_apply (θ : A →ₐ[𝕜] (H →L[𝕜] H)) (S : (H →L[𝕜] H)ˣ) (a : A) :
    θ.conjCLM S a = (↑S⁻¹ : H →L[𝕜] H).comp ((θ a).comp (↑S : H →L[𝕜] H)) := rfl

/-- Conjugating by the identity unit leaves `θ` unchanged. -/
@[simp] theorem conjCLM_one (θ : A →ₐ[𝕜] (H →L[𝕜] H)) : θ.conjCLM 1 = θ := by
  ext a v; simp

/-- Successive similarity conjugations multiply the conjugating units. -/
theorem conjCLM_conjCLM (θ : A →ₐ[𝕜] (H →L[𝕜] H)) (S₁ S₂ : (H →L[𝕜] H)ˣ) :
    (θ.conjCLM S₁).conjCLM S₂ = θ.conjCLM (S₁ * S₂) := by
  ext a v; simp [ContinuousLinearMap.mul_def]

/-- Similarity conjugation preserves continuity of `θ : A →ₐ[𝕜] (H →L[𝕜] H)`. -/
@[fun_prop] theorem continuous_conjCLM [TopologicalSpace A] (θ : A →ₐ[𝕜] (H →L[𝕜] H))
    (S : (H →L[𝕜] H)ˣ) (hθ : Continuous θ) : Continuous (θ.conjCLM S) := by
  have hcont : Continuous fun T : H →L[𝕜] H ↦
      (↑S⁻¹ : H →L[𝕜] H) * T * (↑S : H →L[𝕜] H) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact hcont.comp hθ

end SimilarityConjugation

section ReverseBound

private noncomputable def sandwichCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P Q : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) where
  toFun T := P.comp (T.comp Q)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  cont := (continuous_const (y := P)).mul (continuous_id.mul continuous_const)

private lemma ecbNorm_sandwich_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P Q : H →L[ℂ] H) :
    (sandwichCLM P Q).ecbNorm ≤ (‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞) := by
  let L := sandwichCLM P Q
  refine iSup_le fun n ↦ ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    coe_nnNorm, coe_nnNorm, coe_nnNorm]
  rw [L.norm_opAmplify_le_iff (mul_nonneg (norm_nonneg P) (norm_nonneg Q))]
  intro X
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
  let diagP : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    ContinuousLinearMap.blockCLM (Matrix.diagonal fun _ : Fin n ↦ P)
  let diagQ : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    ContinuousLinearMap.blockCLM (Matrix.diagonal fun _ : Fin n ↦ Q)
  have hdiagP_apply (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) : diagP ξ i = P (ξ i) := by
    rw [ContinuousLinearMap.blockCLM_apply]
    have hterm : ∀ j : Fin n, (Matrix.diagonal (fun _ : Fin n ↦ P) i j) (ξ j) =
        if i = j then P (ξ j) else 0 := fun j ↦ by
      by_cases hij : i = j <;> simp [hij]
    simp [hterm]
  have hdiagQ_apply (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) : diagQ ξ i = Q (ξ i) := by
    rw [ContinuousLinearMap.blockCLM_apply]
    have hterm : ∀ j : Fin n, (Matrix.diagonal (fun _ : Fin n ↦ Q) i j) (ξ j) =
        if i = j then Q (ξ j) else 0 := fun j ↦ by
      by_cases hij : i = j <;> simp [hij]
    simp [hterm]
  have hdiagP : ‖diagP‖ ≤ ‖P‖ := by
    refine diagP.opNorm_le_bound (norm_nonneg P) fun ξ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiagP_apply, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg _))).mpr
      (P.le_opNorm (ξ i))
  have hdiagQ : ‖diagQ‖ ≤ ‖Q‖ := by
    refine diagQ.opNorm_le_bound (norm_nonneg Q) fun ξ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Q) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiagQ_apply, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Q) (norm_nonneg _))).mpr
      (Q.le_opNorm (ξ i))
  have hblk : ContinuousLinearMap.blockCLM (X.map L) =
      diagP.comp ((ContinuousLinearMap.blockCLM X).comp diagQ) := by
    ext ξ i
    simp [ContinuousLinearMap.blockCLM_apply, hdiagP_apply, hdiagQ_apply, L, sandwichCLM,
      map_sum]
  rw [hblk]
  calc ‖diagP.comp ((ContinuousLinearMap.blockCLM X).comp diagQ)‖
      ≤ ‖diagP‖ * ‖(ContinuousLinearMap.blockCLM X).comp diagQ‖ :=
        diagP.opNorm_comp_le _
    _ ≤ ‖diagP‖ * (‖ContinuousLinearMap.blockCLM X‖ * ‖diagQ‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.blockCLM X).opNorm_comp_le _)
          (norm_nonneg diagP)
    _ ≤ ‖P‖ * (‖ContinuousLinearMap.blockCLM X‖ * ‖Q‖) :=
        mul_le_mul hdiagP (mul_le_mul_of_nonneg_left hdiagQ (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg diagQ)) (norm_nonneg P)
    _ = ‖P‖ * ‖Q‖ * ‖ContinuousLinearMap.blockCLM X‖ := by ring

/-- **Reverse direction of Paulsen's similarity theorem**: if `θ.conjCLM S` is a complete
contraction for some invertible operator `S : (H →L[ℂ] H)ˣ`, then `θ` is completely bounded with
`‖θ‖_cb ≤ ‖S‖ * ‖S⁻¹‖`. -/
theorem ecbNorm_le_conditionNumber_of_similarity_isCompleteContraction
    {E : Type*} {H : Type*} [NormedRing E] [NormedAlgebra ℂ E] [OperatorSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Subalgebra ℂ E} (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (S : (H →L[ℂ] H)ˣ)
    (hcc : (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
      (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ) :
    (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ ∧
      (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal ≤
        ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ := by
  let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
  let θS : A →L[ℂ] (H →L[ℂ] H) :=
    ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap (θ.continuous_conjCLM S hθ)
  let P : H →L[ℂ] H := ↑S
  let Q : H →L[ℂ] H := ↑S⁻¹
  have hfac : θCLM = (sandwichCLM P Q).comp θS := by
    ext a v
    change θ a v = P (Q ((θ a) (P (Q v))))
    rw [← mul_apply_eq_comp P Q, show P * Q = 1 from Units.mul_inv S, one_apply_eq_self]
    congr 1
    rw [← mul_apply_eq_comp P Q, show P * Q = 1 from Units.mul_inv S, one_apply_eq_self]
  have hecb_le : θCLM.ecbNorm ≤ (‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞) := by
    rw [hfac]
    have hL_le : (sandwichCLM P Q).ecbNorm ≤ (‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞) :=
      ecbNorm_sandwich_le P Q
    have hθS_le : θS.ecbNorm ≤ 1 := hcc
    calc ((sandwichCLM P Q).comp θS).ecbNorm
        ≤ (sandwichCLM P Q).ecbNorm * θS.ecbNorm := ContinuousLinearMap.ecbNorm_comp_le _ _
      _ ≤ ((‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞)) * 1 := mul_le_mul' hL_le hθS_le
      _ = (‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞) := mul_one _
  have hcb : θCLM.IsCompletelyBounded ℂ :=
    hecb_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  refine ⟨hcb, ?_⟩
  have hne : ((‖P‖₊ : ℝ≥0∞) * (‖Q‖₊ : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm] using
    ENNReal.toReal_mono hne hecb_le

end ReverseBound

section ForwardSimilarity

private lemma norm_subalgebra_one_of_nontrivial {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormOneClass B] (A : Subalgebra ℂ B) : ‖(1 : A)‖ = 1 := by
  have h1 : (1 : A).val = (1 : B) := rfl
  change ‖(1 : A).val‖ = 1
  rw [h1]
  exact norm_one

private lemma exists_inv_sqrt_factorization {M₀ H : Type*}
    [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀] [CompleteSpace M₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : M₀ →L[ℂ] H) (W₂' : H →L[ℂ] M₀) (hLW₂' : L.comp W₂' = 1)
    {M : ℝ} (hM_pos : 0 < M) (hL_norm : ‖L‖ ≤ √M) (hW₂'_norm : ‖W₂'‖ ≤ √M) :
    ∃ (S_unit : (H →L[ℂ] H)ˣ) (U : H →L[ℂ] (LinearMap.ker L.toLinearMap)ᗮ),
      ‖(↑S_unit : H →L[ℂ] H)‖ * ‖(↑S_unit⁻¹ : H →L[ℂ] H)‖ ≤ M ∧
      (↑S_unit⁻¹ : H →L[ℂ] H).adjoint = ↑S_unit⁻¹ ∧
      U.adjoint.comp U = 1 ∧
      (∀ v : H, L ((LinearMap.ker L.toLinearMap)ᗮ.subtypeL (U v)) =
        (↑S_unit : H →L[ℂ] H) v) ∧
      (∀ (u : H) (m : M₀), ⟪((LinearMap.ker L.toLinearMap)ᗮ.subtypeL (U u)), m⟫_ℂ =
        ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, L m⟫_ℂ) := by
  let N : Submodule ℂ M₀ := LinearMap.ker L.toLinearMap
  have hN_closed : IsClosed (N : Set M₀) := L.isClosed_ker
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have : CompleteSpace Nᗮ := (Submodule.isClosed_orthogonal N).completeSpace_coe
  let S₀ : H →L[ℂ] Nᗮ := Nᗮ.orthogonalProjectionOnto.comp W₂'
  let L_perp : Nᗮ →L[ℂ] H := L.comp Nᗮ.subtypeL
  have hS₀_norm : ‖S₀‖ ≤ √M := by
    calc ‖S₀‖ ≤ ‖Nᗮ.orthogonalProjectionOnto‖ * ‖W₂'‖ :=
          Nᗮ.orthogonalProjectionOnto.opNorm_comp_le W₂'
      _ ≤ 1 * √M := mul_le_mul Nᗮ.orthogonalProjectionOnto_norm_le hW₂'_norm
          (norm_nonneg _) zero_le_one
      _ = √M := one_mul _
  have hL_perp_norm : ‖L_perp‖ ≤ √M := by
    calc ‖L_perp‖ ≤ ‖L‖ * ‖Nᗮ.subtypeL‖ := L.opNorm_comp_le Nᗮ.subtypeL
      _ ≤ √M * 1 := mul_le_mul hL_norm Nᗮ.norm_subtypeL_le (norm_nonneg _) (Real.sqrt_nonneg M)
      _ = √M := mul_one _
  have hL_starProj (m : M₀) : L (Nᗮ.starProjection m) = L m := by
    have hm : m - Nᗮ.starProjection m ∈ N := by
      have hm0 : m - Nᗮ.starProjection m ∈ Nᗮᗮ := Nᗮ.sub_starProjection_mem_orthogonal m
      rwa [N.orthogonal_orthogonal] at hm0
    have h0 : L (m - Nᗮ.starProjection m) = 0 := hm
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hL_perp_S₀ : L_perp.comp S₀ = 1 := by
    ext h
    change L (↑(Nᗮ.orthogonalProjectionOnto (W₂' h))) = h
    rw [← Submodule.starProjection_apply Nᗮ (W₂' h), hL_starProj]
    exact DFunLike.congr_fun hLW₂' h
  have hS₀_L_perp : S₀.comp L_perp = 1 := by
    ext1 y
    let d : M₀ := W₂' (L_perp y) - Nᗮ.subtypeL y
    have hd : d ∈ N := by
      change L (W₂' (L_perp y) - Nᗮ.subtypeL y) = 0
      rw [map_sub, ← ContinuousLinearMap.comp_apply L W₂' (L_perp y), hLW₂', one_apply_eq_self]
      exact sub_self _
    have hd_zero : Nᗮ.orthogonalProjectionOnto d = 0 := by
      rw [Nᗮ.orthogonalProjectionOnto_eq_zero_iff, N.orthogonal_orthogonal]
      exact hd
    have hsub : Nᗮ.orthogonalProjectionOnto (W₂' (L_perp y)) -
        Nᗮ.orthogonalProjectionOnto (Nᗮ.subtypeL y) = 0 := by
      simpa only [d, map_sub] using hd_zero
    rw [sub_eq_zero] at hsub
    change Nᗮ.orthogonalProjectionOnto (W₂' (L_perp y)) = y
    rw [hsub]
    exact Nᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y
  let Q : H →L[ℂ] H := S₀.adjoint.comp S₀
  let Q_inv : H →L[ℂ] H := L_perp.comp L_perp.adjoint
  have hQ_nonneg : 0 ≤ Q :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self S₀)
  have hS₀_adj_L_perp : S₀.adjoint.comp L_perp.adjoint = 1 := by
    ext1 v
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply L_perp S₀ u,
      hL_perp_S₀]
    simp
  have hL_perp_adj_S₀ : L_perp.adjoint.comp S₀.adjoint = 1 := by
    ext1 v
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply S₀ L_perp u,
      hS₀_L_perp]
    simp
  have hQ_mul_inv : Q * Q_inv = 1 := by
    rw [ContinuousLinearMap.mul_def]
    calc (S₀.adjoint.comp S₀).comp (L_perp.comp L_perp.adjoint)
        = S₀.adjoint.comp ((S₀.comp L_perp).comp L_perp.adjoint) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = S₀.adjoint.comp L_perp.adjoint := by rw [hS₀_L_perp]; ext v; simp
      _ = 1 := hS₀_adj_L_perp
  have hQ_inv_mul : Q_inv * Q = 1 := by
    rw [ContinuousLinearMap.mul_def]
    calc (L_perp.comp L_perp.adjoint).comp (S₀.adjoint.comp S₀)
        = L_perp.comp ((L_perp.adjoint.comp S₀.adjoint).comp S₀) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = L_perp.comp S₀ := by rw [hL_perp_adj_S₀]; ext v; simp
      _ = 1 := hL_perp_S₀
  let Q_unit : (H →L[ℂ] H)ˣ := ⟨Q, Q_inv, hQ_mul_inv, hQ_inv_mul⟩
  have hQ_sp : IsStrictlyPositive Q := ⟨hQ_nonneg, ⟨Q_unit, rfl⟩⟩
  let S₁ : H →L[ℂ] H := CFC.sqrt Q
  have hS₁_nonneg : 0 ≤ S₁ := CFC.sqrt_nonneg Q
  have hS₁_sq : S₁ * S₁ = Q := CFC.sqrt_mul_sqrt_self Q hQ_nonneg
  let S₁_inv : H →L[ℂ] H := Q ^ (-(1 / 2 : ℝ))
  have hS₁_inv_nonneg : 0 ≤ S₁_inv := CFC.rpow_nonneg
  have hS₁_mul_inv : S₁ * S₁_inv = 1 := by
    change CFC.sqrt Q * Q ^ (-(1 / 2 : ℝ)) = 1
    rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hQ_sp.isUnit]
    norm_num
    exact CFC.rpow_zero Q hQ_nonneg
  have hS₁_inv_mul : S₁_inv * S₁ = 1 := by
    change Q ^ (-(1 / 2 : ℝ)) * CFC.sqrt Q = 1
    rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hQ_sp.isUnit]
    norm_num
    exact CFC.rpow_zero Q hQ_nonneg
  let S_unit : (H →L[ℂ] H)ˣ := ⟨S₁_inv, S₁, hS₁_inv_mul, hS₁_mul_inv⟩
  have hS₁_norm : ‖S₁‖ ≤ √M := by
    refine (sq_le_sq₀ (norm_nonneg S₁) (Real.sqrt_nonneg M)).mp ?_
    rw [Real.sq_sqrt hM_pos.le]
    have hsq : ‖S₁‖ * ‖S₁‖ ≤ M := by
      calc ‖S₁‖ * ‖S₁‖ = ‖star S₁ * S₁‖ := by rw [CStarRing.norm_star_mul_self]
        _ = ‖S₁ * S₁‖ := by rw [hS₁_nonneg.isSelfAdjoint.star_eq]
        _ = ‖Q‖ := by rw [hS₁_sq]
        _ = ‖S₀‖ * ‖S₀‖ := ContinuousLinearMap.norm_adjoint_comp_self S₀
        _ ≤ √M * √M := mul_le_mul hS₀_norm hS₀_norm (norm_nonneg _) (Real.sqrt_nonneg M)
        _ = M := Real.mul_self_sqrt hM_pos.le
    simpa [sq] using hsq
  have hS₁_inv_sq : S₁_inv * S₁_inv = Q_inv := by
    calc S₁_inv * S₁_inv = S₁_inv * S₁_inv * (Q * Q_inv) := by rw [hQ_mul_inv, mul_one]
      _ = S₁_inv * (S₁_inv * (S₁ * S₁)) * Q_inv := by rw [← hS₁_sq]; simp only [mul_assoc]
      _ = Q_inv := by rw [← mul_assoc S₁_inv S₁ S₁, hS₁_inv_mul, one_mul, hS₁_inv_mul, one_mul]
  have hS₁_inv_norm : ‖S₁_inv‖ ≤ √M := by
    refine (sq_le_sq₀ (norm_nonneg S₁_inv) (Real.sqrt_nonneg M)).mp ?_
    rw [Real.sq_sqrt hM_pos.le]
    have hQinv_norm : ‖Q_inv‖ ≤ M := by
      calc ‖L_perp.comp L_perp.adjoint‖ ≤ ‖L_perp‖ * ‖L_perp.adjoint‖ :=
            L_perp.opNorm_comp_le L_perp.adjoint
        _ = ‖L_perp‖ * ‖L_perp‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ √M * √M := mul_le_mul hL_perp_norm hL_perp_norm (norm_nonneg _) (Real.sqrt_nonneg M)
        _ = M := Real.mul_self_sqrt hM_pos.le
    have hsq : ‖S₁_inv‖ * ‖S₁_inv‖ ≤ M := by
      calc ‖S₁_inv‖ * ‖S₁_inv‖ = ‖star S₁_inv * S₁_inv‖ := by rw [CStarRing.norm_star_mul_self]
        _ = ‖S₁_inv * S₁_inv‖ := by rw [hS₁_inv_nonneg.isSelfAdjoint.star_eq]
        _ = ‖Q_inv‖ := by rw [hS₁_inv_sq]
        _ ≤ M := hQinv_norm
    simpa [sq] using hsq
  have hS_cond : ‖(↑S_unit : H →L[ℂ] H)‖ * ‖(↑S_unit⁻¹ : H →L[ℂ] H)‖ ≤ M := by
    change ‖S₁_inv‖ * ‖S₁‖ ≤ M
    calc ‖S₁_inv‖ * ‖S₁‖ ≤ √M * √M :=
          mul_le_mul hS₁_inv_norm hS₁_norm (norm_nonneg _) (Real.sqrt_nonneg M)
      _ = M := Real.mul_self_sqrt hM_pos.le
  have hS₁_adj : (↑S_unit⁻¹ : H →L[ℂ] H).adjoint = ↑S_unit⁻¹ := by
    change S₁.adjoint = S₁
    rw [← ContinuousLinearMap.star_eq_adjoint, hS₁_nonneg.isSelfAdjoint.star_eq]
  let U : H →L[ℂ] Nᗮ := S₀.comp S₁_inv
  have hU_eq : ∀ u : H, U u = L_perp.adjoint (S₁ u) := fun u ↦ by
    have hS₁u : S₁ u = Q (S₁_inv u) := by
      symm
      rw [← hS₁_sq, ← mul_apply_eq_comp (S₁ * S₁) S₁_inv u, mul_assoc, hS₁_mul_inv, mul_one]
    change S₀ (S₁_inv u) = L_perp.adjoint (S₁ u)
    rw [hS₁u]
    change S₀ (S₁_inv u) = L_perp.adjoint (S₀.adjoint (S₀ (S₁_inv u)))
    rw [← ContinuousLinearMap.comp_apply L_perp.adjoint S₀.adjoint, hL_perp_adj_S₀,
      one_apply_eq_self]
  have hU_adj_U : U.adjoint.comp U = 1 := by
    ext v
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      one_apply_eq_self]
    have hS₁_inv_adj : S₁_inv.adjoint = S₁_inv := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hS₁_inv_nonneg.isSelfAdjoint.star_eq]
    calc ⟪U u, U v⟫_ℂ
        = ⟪S₀ (S₁_inv u), S₀ (S₁_inv v)⟫_ℂ := rfl
      _ = ⟪S₁_inv u, Q (S₁_inv v)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u, S₁_inv (Q (S₁_inv v))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right S₁_inv u (Q (S₁_inv v)), hS₁_inv_adj]
      _ = ⟪u, v⟫_ℂ := by
            rw [← mul_apply_eq_comp Q S₁_inv v, ← mul_apply_eq_comp S₁_inv (Q * S₁_inv) v,
              ← hS₁_sq]
            have hprod : S₁_inv * ((S₁ * S₁) * S₁_inv) = 1 := by
              rw [← mul_assoc S₁_inv (S₁ * S₁) S₁_inv, ← mul_assoc S₁_inv S₁ S₁,
                hS₁_inv_mul, one_mul, hS₁_mul_inv]
            rw [hprod, one_apply_eq_self]
  have hLU : ∀ v : H, L (Nᗮ.subtypeL (U v)) = (↑S_unit : H →L[ℂ] H) v := fun v ↦ by
    change L_perp (U v) = S₁_inv v
    change (L_perp.comp S₀) (S₁_inv v) = S₁_inv v
    rw [hL_perp_S₀, one_apply_eq_self]
  have hU_inner : ∀ (u : H) (m : M₀),
      ⟪Nᗮ.subtypeL (U u), m⟫_ℂ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, L m⟫_ℂ := fun u m ↦ by
    have hm : ⟪Nᗮ.subtypeL (U u), m⟫_ℂ = ⟪U u, Nᗮ.orthogonalProjectionOnto m⟫_ℂ := by
      have hproj : ⟪Nᗮ.subtypeL (U u), m - Nᗮ.starProjection m⟫_ℂ = 0 :=
        (Nᗮ.sub_starProjection_mem_orthogonal m) (Nᗮ.subtypeL (U u)) (U u).property
      have hsum : ⟪Nᗮ.subtypeL (U u), m⟫_ℂ = ⟪Nᗮ.subtypeL (U u), Nᗮ.starProjection m⟫_ℂ := by
        rw [← sub_eq_zero, ← inner_sub_right]; exact hproj
      rw [hsum, Submodule.starProjection_apply]
      rfl
    calc ⟪Nᗮ.subtypeL (U u), m⟫_ℂ
        = ⟪U u, Nᗮ.orthogonalProjectionOnto m⟫_ℂ := hm
      _ = ⟪L_perp.adjoint (S₁ u), Nᗮ.orthogonalProjectionOnto m⟫_ℂ := by rw [hU_eq]
      _ = ⟪S₁ u, L_perp (Nᗮ.orthogonalProjectionOnto m)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪S₁ u, L ↑(Nᗮ.orthogonalProjectionOnto m)⟫_ℂ := rfl
      _ = ⟪S₁ u, L (Nᗮ.starProjection m)⟫_ℂ := by rw [← Submodule.starProjection_apply Nᗮ m]
      _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, L m⟫_ℂ := by rw [hL_starProj]; rfl
  exact ⟨S_unit, U, hS_cond, hS₁_adj, hU_adj_U, hLU, hU_inner⟩

/-- **Paulsen's similarity theorem** (`[Paulsen02, Thm. 9.1]`, general C⋆-algebra ambient form):
every continuous completely bounded unital homomorphism `θ : A →ₐ[ℂ] (H →L[ℂ] H)` on a unital
subalgebra `A` of a unital C⋆-algebra `B` is similar via `S : (H →L[ℂ] H)ˣ` to a complete
contraction `θ.conjCLM S`, with condition number `‖S‖ * ‖S⁻¹‖ ≤ ‖θ‖_cb`. -/
theorem exists_similarity_isCompleteContraction_cstar {B : Type u} {H : Type v}
    [CStarAlgebra B] [OperatorSpace ℂ B] [CStarAlgebra.IsCStarOperatorSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ B) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (hcb : (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ) :
    ∃ S : (H →L[ℂ] H)ˣ,
      (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
        (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
        ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤
          (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal := by
  classical
  by_cases hH : Nontrivial H
  · let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
    have hB_nontriv : Nontrivial B := by
      refine nontrivial_iff.mpr ⟨1, 0, fun h10 ↦ ?_⟩
      have h10A : (1 : A) = 0 := Subtype.ext h10
      have h10H : (1 : H →L[ℂ] H) = 0 := by
        calc (1 : H →L[ℂ] H) = θ 1 := θ.map_one.symm
          _ = θ 0 := congrArg θ h10A
          _ = 0 := θ.map_zero
      exact one_ne_zero h10H
    let M : ℝ := θCLM.ecbNorm.toReal
    have hM_ge_one : 1 ≤ M := by
      have hnorm1 : ‖(1 : A)‖ = 1 := norm_subalgebra_one_of_nontrivial A
      have hθ1 : ‖θCLM 1‖ = 1 := by change ‖θ 1‖ = 1; rw [map_one, norm_one]
      have hle_op : 1 ≤ ‖θCLM‖ := by
        calc (1 : ℝ) = ‖θCLM 1‖ := hθ1.symm
          _ ≤ ‖θCLM‖ * ‖(1 : A)‖ := θCLM.le_opNorm 1
          _ = ‖θCLM‖ := by rw [hnorm1, mul_one]
      have hle_cb : ‖θCLM‖ ≤ M := by
        simpa only [ENNReal.coe_toReal, coe_nnNorm] using
          ENNReal.toReal_mono hcb.ne θCLM.nnnorm_le_ecbNorm
      exact hle_op.trans hle_cb
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
    let eA : A.toSubmodule →L[ℂ] A :=
      { toLinearMap :=
          { toFun := fun x ↦ ⟨x.val, x.property⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := continuous_subtypeVal.subtype_mk _ }
    have heA_cli : eA.IsCompleteLinearIsometry ℂ := fun m n x ↦ by
      rw [Subalgebra.matrixNorm_apply, Submodule.matrixNorm_apply]; rfl
    let φ : A.toSubmodule →L[ℂ] (H →L[ℂ] H) := (((M⁻¹ : ℝ) : ℂ) • θCLM).comp eA
    have hφ_cc : φ.IsCompleteContraction ℂ := by
      rw [ContinuousLinearMap.isCompleteContraction_iff]
      have hsc_ecb : (((M⁻¹ : ℝ) : ℂ) • θCLM).ecbNorm ≤ 1 := by
        rw [ContinuousLinearMap.ecbNorm_smul]
        have hnorm : (‖((M⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal M⁻¹ := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
        have hecb : θCLM.ecbNorm = ENNReal.ofReal M := (ENNReal.ofReal_toReal hcb.ne).symm
        rw [hnorm, hecb, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le),
          inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
      exact (ContinuousLinearMap.ecbNorm_comp_le _ _).trans
        (mul_le_one hsc_ecb ((ContinuousLinearMap.isCompleteContraction_iff _).mp
          heA_cli.isCompleteContraction))
    obtain ⟨K₀, _, _, _, π, V₁, V₂, hfac⟩ :=
      CStarAlgebra.exists_haagerup_paulsen_wittstock A.toSubmodule φ hφ_cc
    let W₁ : H →L[ℂ] K₀ := ((√M : ℝ) : ℂ) • V₁.toContinuousLinearMap
    let W₂ : H →L[ℂ] K₀ := ((√M : ℝ) : ℂ) • V₂.toContinuousLinearMap
    have hW₁_norm : ‖W₁‖ ≤ √M := by
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg M)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg M) V₁.norm_toContinuousLinearMap_le
    have hW₂_norm : ‖W₂‖ ≤ √M := by
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg M)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg M) V₂.norm_toContinuousLinearMap_le
    have hW₁_adj : W₁.adjoint = ((√M : ℝ) : ℂ) • V₁.toContinuousLinearMap.adjoint := by
      rw [show W₁ = ((√M : ℝ) : ℂ) • V₁.toContinuousLinearMap from rfl,
        LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply, RCLike.star_def, Complex.conj_ofReal]
    have hW_fac (a : A) : W₁.adjoint.comp ((π a.val).comp W₂) = θ a := by
      ext h
      have hfa := DFunLike.congr_fun (hfac ⟨a.val, a.property⟩) h
      have hφa : φ ⟨a.val, a.property⟩ h = ((M⁻¹ : ℝ) : ℂ) • θ a h := rfl
      rw [hφa] at hfa
      simp only [ContinuousLinearMap.comp_apply] at hfa ⊢
      rw [hW₁_adj, smul_apply,
        show W₂ h = ((√M : ℝ) : ℂ) • V₂.toContinuousLinearMap h from rfl,
        map_smul, map_smul, ← hfa, smul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hM_pos.le, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne',
        Complex.ofReal_one, one_smul]
    have hW₁W₂ : W₁.adjoint.comp W₂ = 1 := by
      ext h; simpa using DFunLike.congr_fun (hW_fac 1) h
    let S_gen : Set K₀ := {η : K₀ | ∃ (a : A) (h : H), π a.val (W₂ h) = η}
    let M_sub : Submodule ℂ K₀ := (Submodule.span ℂ S_gen).topologicalClosure
    have hM_closed : IsClosed (M_sub : Set K₀) := Submodule.isClosed_topologicalClosure _
    have hM_complete : CompleteSpace M_sub := hM_closed.completeSpace_coe
    have hW₂_mem (h : H) : W₂ h ∈ M_sub :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, h, by simp⟩)
    have hM_inv (a : A) (m : K₀) (hm : m ∈ M_sub) : π a.val m ∈ M_sub := by
      have hspan : (Submodule.span ℂ S_gen : Set K₀) ⊆ (π a.val) ⁻¹' (M_sub : Set K₀) := by
        change Submodule.span ℂ S_gen ≤ M_sub.comap (π a.val).toLinearMap
        rw [Submodule.span_le]
        rintro _ ⟨b, h, rfl⟩
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨a * b, h, by simp [map_mul]⟩)
      exact (closure_minimal hspan (hM_closed.preimage (π a.val).continuous)) hm
    have hL_intertwine (a : A) (m : K₀) (hm : m ∈ M_sub) :
        W₁.adjoint (π a.val m) = θ a (W₁.adjoint m) := by
      let g₁ : K₀ →L[ℂ] H := W₁.adjoint.comp (π a.val)
      let g₂ : K₀ →L[ℂ] H := (θ a).comp W₁.adjoint
      have hspan : (Submodule.span ℂ S_gen : Set K₀) ⊆ {x : K₀ | g₁ x = g₂ x} := by
        change Submodule.span ℂ S_gen ≤ LinearMap.eqLocus g₁.toLinearMap g₂.toLinearMap
        rw [Submodule.span_le]
        rintro _ ⟨b, h, rfl⟩
        change W₁.adjoint (π a.val (π b.val (W₂ h))) = θ a (W₁.adjoint (π b.val (W₂ h)))
        rw [← mul_apply_eq_comp, ← map_mul, ← Subalgebra.coe_mul]
        have h1 : W₁.adjoint (π (a * b).val (W₂ h)) = θ (a * b) h := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hW_fac (a * b)) h
        have h2 : W₁.adjoint (π b.val (W₂ h)) = θ b h := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hW_fac b) h
        rw [h1, h2, map_mul]; rfl
      exact (closure_minimal hspan (isClosed_eq g₁.continuous g₂.continuous)) hm
    let L : M_sub →L[ℂ] H := W₁.adjoint.comp M_sub.subtypeL
    have hL_norm : ‖L‖ ≤ √M := by
      calc ‖L‖ ≤ ‖W₁.adjoint‖ * ‖M_sub.subtypeL‖ := W₁.adjoint.opNorm_comp_le M_sub.subtypeL
        _ ≤ √M * 1 := mul_le_mul (by rw [LinearIsometryEquiv.norm_map]; exact hW₁_norm)
            M_sub.norm_subtypeL_le (norm_nonneg _) (Real.sqrt_nonneg M)
        _ = √M := mul_one _
    let W₂' : H →L[ℂ] M_sub := W₂.codRestrict M_sub hW₂_mem
    have hW₂'_norm : ‖W₂'‖ ≤ √M := by
      refine W₂'.opNorm_le_bound (Real.sqrt_nonneg M) fun h ↦ ?_
      change ‖W₂ h‖ ≤ √M * ‖h‖
      exact (W₂.le_opNorm h).trans (mul_le_mul_of_nonneg_right hW₂_norm (norm_nonneg h))
    have hLW₂' : L.comp W₂' = 1 := by
      ext h; exact DFunLike.congr_fun hW₁W₂ h
    obtain ⟨S_unit, U, hS_cond, hS₁_adj, hU_adj_U, hLU, hU_inner⟩ :=
      exists_inv_sqrt_factorization L W₂' hLW₂' hM_pos hL_norm hW₂'_norm
    let N : Submodule ℂ M_sub := LinearMap.ker L.toLinearMap
    let V : H →L[ℂ] K₀ := M_sub.subtypeL.comp (Nᗮ.subtypeL.comp U)
    have hV_adj_V : V.adjoint.comp V = 1 := by
      ext v
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        one_apply_eq_self]
      have hι : ⟪V u, V v⟫_ℂ = ⟪U u, U v⟫_ℂ := rfl
      rw [hι, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        hU_adj_U, one_apply_eq_self]
    have hconj_eq (a : A) :
        θ.conjCLM S_unit a = V.adjoint.comp ((π a.val).comp V) := by
      ext v
      refine ext_inner_left ℂ fun u ↦ ?_
      have hVv_mem : V v ∈ M_sub := (Nᗮ.subtypeL (U v)).property
      have hπVv_mem : π a.val (V v) ∈ M_sub := hM_inv a (V v) hVv_mem
      have hW₁adj_Vv : W₁.adjoint (V v) = (↑S_unit : H →L[ℂ] H) v := hLU v
      calc ⟪u, (θ.conjCLM S_unit a) v⟫_ℂ
          = ⟪u, (↑S_unit⁻¹ : H →L[ℂ] H) (θ a ((↑S_unit : H →L[ℂ] H) v))⟫_ℂ := rfl
        _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H).adjoint u, θ a ((↑S_unit : H →L[ℂ] H) v)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, θ a ((↑S_unit : H →L[ℂ] H) v)⟫_ℂ := by rw [hS₁_adj]
        _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, θ a (W₁.adjoint (V v))⟫_ℂ := by rw [hW₁adj_Vv]
        _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, W₁.adjoint (π a.val (V v))⟫_ℂ := by
              rw [hL_intertwine a (V v) hVv_mem]
        _ = ⟪(↑S_unit⁻¹ : H →L[ℂ] H) u, L ⟨π a.val (V v), hπVv_mem⟩⟫_ℂ := rfl
        _ = ⟪Nᗮ.subtypeL (U u), ⟨π a.val (V v), hπVv_mem⟩⟫_ℂ :=
              (hU_inner u ⟨π a.val (V v), hπVv_mem⟩).symm
        _ = ⟪V u, π a.val (V v)⟫_ℂ := rfl
        _ = ⟪u, (V.adjoint.comp ((π a.val).comp V)) v⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
              exact (ContinuousLinearMap.adjoint_inner_right V u ((π a.val) (V v))).symm
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    let Φ_CP : B →CP (H →L[ℂ] H) := CStarAlgebra.compressionCP π.toNonUnitalStarAlgHom V
    have hΦ1 : Φ_CP 1 = 1 := by
      change V.adjoint.comp ((π 1).comp V) = 1
      rw [map_one]
      have h1V : (1 : K₀ →L[ℂ] K₀).comp V = V := by ext; simp
      rw [h1V, hV_adj_V]
    have hΦ_cc : (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Φ_CP).IsCompleteContraction
      ℂ :=
      Φ_CP.isCompleteContraction_of_map_one hΦ1
    let θS : A →L[ℂ] (H →L[ℂ] H) :=
      ContinuousLinearMap.mk (θ.conjCLM S_unit).toLinearMap (θ.continuous_conjCLM S_unit hθ)
    have hθS_comp : θS = (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Φ_CP).comp A.valCLM
      := by
      ext a v
      exact DFunLike.congr_fun (hconj_eq a) v
    have hθS_cc : θS.IsCompleteContraction ℂ := by
      rw [hθS_comp, ContinuousLinearMap.isCompleteContraction_iff]
      exact (ContinuousLinearMap.ecbNorm_comp_le _ _).trans
        (mul_le_one ((ContinuousLinearMap.isCompleteContraction_iff _).mp hΦ_cc)
          ((ContinuousLinearMap.isCompleteContraction_iff _).mp
            A.isCompleteLinearIsometry_valCLM.isCompleteContraction))
    exact ⟨S_unit, hθS_cc, hS_cond⟩
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    refine ⟨1, ?_, ?_⟩
    · rw [ContinuousLinearMap.isCompleteContraction_iff]
      have h0 : ContinuousLinearMap.mk (θ.conjCLM 1).toLinearMap
          (θ.continuous_conjCLM 1 hθ) = 0 := by
        ext a v; exact Subsingleton.elim _ _
      rw [h0, ContinuousLinearMap.ecbNorm_zero]
      exact zero_le_one
    · have h10 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
      simp [h10, ENNReal.toReal_nonneg]

/-- **Paulsen's similarity theorem** (`[Paulsen02, Thm. 9.1]`, operator-subalgebra form):
every continuous completely bounded unital homomorphism `θ : A →ₐ[ℂ] (H →L[ℂ] H)` on a unital
subalgebra `A ≤ (K →L[ℂ] K)` is similar via `S : (H →L[ℂ] H)ˣ` to a complete contraction
`θ.conjCLM S` with `‖S‖ * ‖S⁻¹‖ ≤ ‖θ‖_cb`. -/
theorem exists_similarity_isCompleteContraction {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (hcb : (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ) :
    ∃ S : (H →L[ℂ] H)ˣ,
      (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
        (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
        ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ ≤
          (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal :=
  exists_similarity_isCompleteContraction_cstar A θ hθ hcb

/-- **Infimum characterization in Paulsen's similarity theorem**: for every continuous completely
bounded unital homomorphism `θ : A →ₐ[ℂ] (H →L[ℂ] H)` on `A ≤ (K →L[ℂ] K)`,
`‖θ‖_cb = inf {‖S‖ * ‖S⁻¹‖ : θ.conjCLM S is completely contractive}`. -/
theorem ecbNorm_toReal_eq_sInf_conditionNumber {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (hcb : (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ) :
    (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal =
      sInf {c : ℝ | ∃ S : (H →L[ℂ] H)ˣ,
        (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
          (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
        c = ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖} := by
  let S_set : Set ℝ := {c : ℝ | ∃ S : (H →L[ℂ] H)ˣ,
    (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
      (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
    c = ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖}
  have hbdd : BddBelow S_set := ⟨0, by
    rintro c ⟨S, _, rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  obtain ⟨S₀, hcc₀, hle₀⟩ := exists_similarity_isCompleteContraction A θ hθ hcb
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, S₀, hcc₀, rfl⟩ ?_
    rintro c ⟨S, hcc, rfl⟩
    exact (ecbNorm_le_conditionNumber_of_similarity_isCompleteContraction θ hθ S hcc).2
  · exact (csInf_le hbdd ⟨S₀, hcc₀, rfl⟩).trans hle₀

end ForwardSimilarity

section Witness

private def upperShiftFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)
    (Matrix.single 0 1 1)).toContinuousLinearMap

private lemma upperShiftFinTwo_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    upperShiftFinTwo v i = if i = 0 then v 1 else 0 := by
  change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) *ᵥ v.ofLp) i = _
  rw [Matrix.single_mulVec]; fin_cases i <;> simp

private lemma upperShiftFinTwo_mul_self : upperShiftFinTwo * upperShiftFinTwo = 0 := by
  ext v i
  rw [mul_apply_eq_comp, upperShiftFinTwo_apply, upperShiftFinTwo_apply]
  simp

private lemma norm_upperShiftFinTwo : ‖upperShiftFinTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, upperShiftFinTwo_apply]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_nonneg ‖v.ofLp 0‖]
  · let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hse₁ : ‖upperShiftFinTwo e₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      simp [e₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, upperShiftFinTwo_apply]
    simpa [he₁, hse₁] using upperShiftFinTwo.le_opNorm e₁

private def finTwoE₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1

private def finTwoE₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1

private lemma norm_finTwoE₀ : ‖finTwoE₀‖ = 1 := by simp [finTwoE₀]

private lemma norm_finTwoE₁ : ‖finTwoE₁‖ = 1 := by simp [finTwoE₁]

private lemma inner_finTwoE₀_E₁ : ⟪finTwoE₀, finTwoE₁⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [finTwoE₀, finTwoE₁]

private lemma upperShiftFinTwo_e₀ : upperShiftFinTwo finTwoE₀ = 0 := by
  ext i; rw [upperShiftFinTwo_apply]; simp [finTwoE₀]

private lemma upperShiftFinTwo_e₁ : upperShiftFinTwo finTwoE₁ = finTwoE₀ := by
  ext i; rw [upperShiftFinTwo_apply]; fin_cases i <;> simp [finTwoE₀, finTwoE₁]

private def finTwoA :
    Subalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  carrier := {T | ∃ a b : ℂ, T = a • 1 + b • upperShiftFinTwo}
  one_mem' := ⟨1, 0, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_smul]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    calc (a₁ • 1 + b₁ • upperShiftFinTwo) * (a₂ • 1 + b₂ • upperShiftFinTwo)
        = (a₁ * a₂) • 1 + (a₁ * b₂) • upperShiftFinTwo +
            (b₁ * a₂) • upperShiftFinTwo +
            (b₁ * b₂) • (upperShiftFinTwo * upperShiftFinTwo) := by
            simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]; abel
      _ = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • upperShiftFinTwo := by
          rw [upperShiftFinTwo_mul_self, smul_zero, add_zero, add_assoc, ← add_smul]
  algebraMap_mem' := fun c ↦ ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩

private lemma finTwoA_coord (T : finTwoA) :
    T.val = ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 + ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ • upperShiftFinTwo := by
  obtain ⟨a, b, hTab⟩ := T.property
  have h00 : ⟪finTwoE₀, (a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      b • upperShiftFinTwo) finTwoE₀⟫_ℂ = a := by
    simp [add_apply, smul_apply, upperShiftFinTwo_e₀, norm_finTwoE₀]
  have h01 : ⟪finTwoE₀, (a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      b • upperShiftFinTwo) finTwoE₁⟫_ℂ = b := by
    simp [add_apply, smul_apply, upperShiftFinTwo_e₁, inner_finTwoE₀_E₁, norm_finTwoE₀]
  rw [hTab, h00, h01]

private lemma finTwoA_coeff_unique {a₁ b₁ a₂ b₂ : ℂ}
    (heq : a₁ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        b₁ • upperShiftFinTwo =
      a₂ • 1 + b₂ • upperShiftFinTwo) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    ⟪finTwoE₀, T finTwoE₀⟫_ℂ) heq
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    ⟪finTwoE₀, T finTwoE₁⟫_ℂ) heq
  have heval0 (a b : ℂ) :
      ⟪finTwoE₀, (a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        b • upperShiftFinTwo) finTwoE₀⟫_ℂ = a := by
    rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, upperShiftFinTwo_e₀, smul_zero,
      add_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_finTwoE₀]
    norm_num
  have heval1 (a b : ℂ) :
      ⟪finTwoE₀, (a • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        b • upperShiftFinTwo) finTwoE₁⟫_ℂ = b := by
    rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, upperShiftFinTwo_e₁, inner_add_right,
      inner_smul_right, inner_smul_right, inner_finTwoE₀_E₁, inner_self_eq_norm_sq_to_K,
      norm_finTwoE₀]
    norm_num
  rw [heval0, heval0] at h0
  rw [heval1, heval1] at h1
  exact ⟨h0, h1⟩

private def finTwoTheta :
    finTwoA →ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun T := ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 +
      (2 * ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ) • upperShiftFinTwo
  map_one' := by simp [norm_finTwoE₀, inner_finTwoE₀_E₁]
  map_mul' T₁ T₂ := by
    obtain ⟨a₁, b₁, ha₁⟩ := T₁.property
    obtain ⟨a₂, b₂, ha₂⟩ := T₂.property
    have hc₁ := finTwoA_coeff_unique ((finTwoA_coord T₁).symm.trans ha₁)
    have hc₂ := finTwoA_coeff_unique ((finTwoA_coord T₂).symm.trans ha₂)
    have hmul_eq : (T₁ * T₂).val =
        (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • upperShiftFinTwo := by
      change T₁.val * T₂.val = _
      rw [ha₁, ha₂]
      calc (a₁ • 1 + b₁ • upperShiftFinTwo) * (a₂ • 1 + b₂ • upperShiftFinTwo)
          = (a₁ * a₂) • 1 + (a₁ * b₂) • upperShiftFinTwo +
              (b₁ * a₂) • upperShiftFinTwo +
              (b₁ * b₂) • (upperShiftFinTwo * upperShiftFinTwo) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]; abel
        _ = (a₁ * a₂) • 1 + (a₁ * b₂ + b₁ * a₂) • upperShiftFinTwo := by
            rw [upperShiftFinTwo_mul_self, smul_zero, add_zero, add_assoc, ← add_smul]
    have hcm := finTwoA_coeff_unique ((finTwoA_coord (T₁ * T₂)).symm.trans hmul_eq)
    rw [hcm.1, hcm.2, hc₁.1, hc₁.2, hc₂.1, hc₂.2]
    symm
    calc (a₁ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (2 * b₁) • upperShiftFinTwo) *
          (a₂ • 1 + (2 * b₂) • upperShiftFinTwo)
        = (a₁ * a₂) • 1 + (a₁ * (2 * b₂)) • upperShiftFinTwo +
            ((2 * b₁) * a₂) • upperShiftFinTwo +
            ((2 * b₁) * (2 * b₂)) • (upperShiftFinTwo * upperShiftFinTwo) := by
            simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]; abel
      _ = (a₁ * a₂) • 1 + (2 * (a₁ * b₂ + b₁ * a₂)) • upperShiftFinTwo := by
            rw [upperShiftFinTwo_mul_self, smul_zero, add_zero, add_assoc, ← add_smul]
            congr 2; ring
  map_zero' := by simp
  map_add' T₁ T₂ := by
    simp only [Subalgebra.coe_add, add_apply, inner_add_right, mul_add, add_smul]
    abel
  commutes' c := by simp [inner_finTwoE₀_E₁, norm_finTwoE₀, Algebra.algebraMap_eq_smul_one]

private lemma finTwoTheta_apply (T : finTwoA) :
    finTwoTheta T =
      ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 + (2 * ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ) • upperShiftFinTwo :=
  rfl

private lemma continuous_finTwoTheta : Continuous finTwoTheta := by
  have hcont₀ : Continuous fun T : finTwoA ↦ ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ :=
    (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ finTwoE₀).continuous.comp
      continuous_subtypeVal))
  have hcont₁ : Continuous fun T : finTwoA ↦ ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ :=
    (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ finTwoE₁).continuous.comp
      continuous_subtypeVal))
  exact (hcont₀.smul continuous_const).add ((continuous_const.mul hcont₁).smul continuous_const)

private def finTwoD : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)
    (Matrix.diagonal ![1, 2])).toContinuousLinearMap

private def finTwoDInv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)
    (Matrix.diagonal ![1, (1 / 2 : ℂ)])).toContinuousLinearMap

private lemma finTwoD_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoD v i = if i = 0 then v 0 else 2 * v 1 := by
  change (Matrix.diagonal ![1, (2 : ℂ)] *ᵥ v.ofLp) i = _
  rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp

private lemma finTwoDInv_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoDInv v i = if i = 0 then v 0 else (1 / 2 : ℂ) * v 1 := by
  change (Matrix.diagonal ![1, (1 / 2 : ℂ)] *ᵥ v.ofLp) i = _
  rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp

private lemma finTwoD_mul_inv : finTwoD * finTwoDInv = 1 := by
  ext v i
  rw [mul_apply_eq_comp, finTwoD_apply]
  change (if i = 0 then finTwoDInv v 0 else 2 * finTwoDInv v 1) =
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v i
  rw [finTwoDInv_apply, finTwoDInv_apply, one_apply_eq_self]
  fin_cases i <;> simp

private lemma finTwoDInv_mul : finTwoDInv * finTwoD = 1 := by
  ext v i
  rw [mul_apply_eq_comp, finTwoDInv_apply]
  change (if i = 0 then finTwoD v 0 else (1 / 2 : ℂ) * finTwoD v 1) =
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v i
  rw [finTwoD_apply, finTwoD_apply, one_apply_eq_self]
  fin_cases i <;> simp

private lemma norm_finTwoD : ‖finTwoD‖ = 2 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h0 : finTwoD v 0 = v 0 := by rw [finTwoD_apply]; simp
    have h1 : finTwoD v 1 = 2 * v 1 := by rw [finTwoD_apply]; simp
    rw [h0, h1, norm_mul, Complex.norm_ofNat]
    nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]
  · have hDe₁_eq : finTwoD finTwoE₁ = (2 : ℂ) • finTwoE₁ := by
      ext i; rw [finTwoD_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [finTwoE₁]
    have hDe₁ : ‖finTwoD finTwoE₁‖ = 2 := by
      rw [hDe₁_eq, norm_smul, Complex.norm_ofNat, norm_finTwoE₁, mul_one]
    simpa [norm_finTwoE₁, hDe₁] using finTwoD.le_opNorm finTwoE₁

private lemma norm_finTwoDInv : ‖finTwoDInv‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg (finTwoDInv v)) (norm_nonneg v)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : finTwoDInv v 0 = v 0 := by rw [finTwoDInv_apply]; simp
    have h1 : finTwoDInv v 1 = (1 / 2 : ℂ) * v 1 := by rw [finTwoDInv_apply]; simp
    rw [h0, h1, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    nlinarith [sq_nonneg ‖v.ofLp 1‖]
  · have hDe₀_eq : finTwoDInv finTwoE₀ = finTwoE₀ := by
      ext i; rw [finTwoDInv_apply]; fin_cases i <;> simp [finTwoE₀]
    have hDe₀ : ‖finTwoDInv finTwoE₀‖ = 1 := by rw [hDe₀_eq, norm_finTwoE₀]
    simpa [norm_finTwoE₀, hDe₀] using finTwoDInv.le_opNorm finTwoE₀

private lemma exists_fin_two_upperTriangular_similarity_witness_aux :
    ∃ (A : Subalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (θ : A →ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hθ : Continuous θ)
      (S : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ ∧
      1 < (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal ∧
      (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
        (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
      ‖(↑S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
          ‖(↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ =
        (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal := by
  let S_unit : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨finTwoDInv, finTwoD, finTwoDInv_mul, finTwoD_mul_inv⟩
  have hDSD : finTwoD * ((2 : ℂ) • upperShiftFinTwo) * finTwoDInv = upperShiftFinTwo := by
    ext v i
    rw [mul_apply_eq_comp, mul_apply_eq_comp, finTwoD_apply]
    change (if i = 0 then ((2 : ℂ) • upperShiftFinTwo) (finTwoDInv v) 0
      else 2 * ((2 : ℂ) • upperShiftFinTwo) (finTwoDInv v) 1) = upperShiftFinTwo v i
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, upperShiftFinTwo_apply, finTwoDInv_apply]
    fin_cases i <;> simp
  have hconj_val : ContinuousLinearMap.mk (finTwoTheta.conjCLM S_unit).toLinearMap
      (finTwoTheta.continuous_conjCLM S_unit continuous_finTwoTheta) = finTwoA.valCLM := by
    ext1 T; ext1 v
    have hD1D : finTwoD * (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        finTwoDInv = 1 := by
      rw [mul_one, finTwoD_mul_inv]
    have hconjT : finTwoD * (⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 +
        (2 * ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ) • upperShiftFinTwo) * finTwoDInv = T.val := by
      calc finTwoD * (⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 +
              (2 * ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ) • upperShiftFinTwo) * finTwoDInv
          = finTwoD * (⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • (1 : _)) * finTwoDInv +
              finTwoD * (⟪finTwoE₀, T.val finTwoE₁⟫_ℂ • ((2 : ℂ) • upperShiftFinTwo)) *
                finTwoDInv := by
              rw [mul_add, add_mul, mul_comm (2 : ℂ) ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ,
                mul_smul ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ (2 : ℂ)]
        _ = ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • (finTwoD * 1 * finTwoDInv) +
              ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ • (finTwoD * ((2 : ℂ) • upperShiftFinTwo) *
                finTwoDInv) := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = ⟪finTwoE₀, T.val finTwoE₀⟫_ℂ • 1 + ⟪finTwoE₀, T.val finTwoE₁⟫_ℂ • upperShiftFinTwo := by
              rw [hD1D, hDSD]
        _ = T.val := (finTwoA_coord T).symm
    change ((finTwoTheta.conjCLM S_unit) T) v = (finTwoA.valCLM T) v
    rw [AlgHom.conjCLM_apply]
    change (finTwoD * (finTwoTheta T) * finTwoDInv) v = T.val v
    rw [finTwoTheta_apply T, hconjT]
  have hcc : (ContinuousLinearMap.mk (finTwoTheta.conjCLM S_unit).toLinearMap
      (finTwoTheta.continuous_conjCLM S_unit continuous_finTwoTheta)).IsCompleteContraction ℂ := by
    rw [hconj_val]
    exact finTwoA.isCompleteLinearIsometry_valCLM.isCompleteContraction
  obtain ⟨hcb, hecb_le⟩ := ecbNorm_le_conditionNumber_of_similarity_isCompleteContraction
    finTwoTheta continuous_finTwoTheta S_unit hcc
  have hS_cond : ‖(↑S_unit : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ *
      ‖(↑S_unit⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 2 := by
    change ‖finTwoDInv‖ * ‖finTwoD‖ = 2
    rw [norm_finTwoDInv, norm_finTwoD]; norm_num
  have hS_mem : upperShiftFinTwo ∈ finTwoA := ⟨0, 1, by simp⟩
  have hθ_S : finTwoTheta ⟨upperShiftFinTwo, hS_mem⟩ = (2 : ℂ) • upperShiftFinTwo := by
    rw [finTwoTheta_apply, upperShiftFinTwo_e₀, upperShiftFinTwo_e₁, inner_zero_right]
    simp [norm_finTwoE₀]
  have htwo_le_ecb : (2 : ℝ) ≤
      (ContinuousLinearMap.mk finTwoTheta.toLinearMap continuous_finTwoTheta).ecbNorm.toReal := by
    let θCLM := ContinuousLinearMap.mk finTwoTheta.toLinearMap continuous_finTwoTheta
    have hnorm_S : ‖(⟨upperShiftFinTwo, hS_mem⟩ : finTwoA)‖ = 1 := norm_upperShiftFinTwo
    have hnorm_θS : ‖θCLM ⟨upperShiftFinTwo, hS_mem⟩‖ = 2 := by
      change ‖finTwoTheta ⟨upperShiftFinTwo, hS_mem⟩‖ = 2
      rw [hθ_S, norm_smul, Complex.norm_ofNat, norm_upperShiftFinTwo, mul_one]
    have hle_op : 2 ≤ ‖θCLM‖ := by
      calc (2 : ℝ) = ‖θCLM ⟨upperShiftFinTwo, hS_mem⟩‖ := hnorm_θS.symm
        _ ≤ ‖θCLM‖ * ‖(⟨upperShiftFinTwo, hS_mem⟩ : finTwoA)‖ := θCLM.le_opNorm _
        _ = ‖θCLM‖ := by rw [hnorm_S, mul_one]
    have hle_cb : ‖θCLM‖ ≤ θCLM.ecbNorm.toReal := by
      simpa only [ENNReal.coe_toReal, coe_nnNorm] using
        ENNReal.toReal_mono hcb.ne θCLM.nnnorm_le_ecbNorm
    exact hle_op.trans hle_cb
  have hecb_eq :
      (ContinuousLinearMap.mk finTwoTheta.toLinearMap continuous_finTwoTheta).ecbNorm.toReal = 2 :=
    le_antisymm (hecb_le.trans_eq hS_cond) htwo_le_ecb
  exact ⟨finTwoA, finTwoTheta, continuous_finTwoTheta, S_unit, inferInstance,
    hcb, by linarith, hcc, hS_cond.trans hecb_eq.symm⟩

/-- Concrete `[Nontrivial]` sharpness witness on `EuclideanSpace ℂ (Fin 2)`: on the upper-triangular
nilpotent subalgebra `ℂ · I + ℂ · S` (`S² = 0`), the continuous unital homomorphism
`θ(a I + b S) = a I + 2 b S` satisfies `1 < ‖θ‖_cb = 2`, and the diagonal similarity
`D = diag(1, 2)` conjugates `θ` to the canonical complete linear isometry `A ↪ B(ℂ²)` with exact
condition number `‖D⁻¹‖ * ‖D‖ = 2 = ‖θ‖_cb`. -/
theorem exists_fin_two_upperTriangular_similarity_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    ∃ (A : Subalgebra ℂ (H →L[ℂ] H)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
      (S : (H →L[ℂ] H)ˣ),
      Nontrivial H ∧
      (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ ∧
      1 < (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal ∧
      (ContinuousLinearMap.mk (θ.conjCLM S).toLinearMap
        (θ.continuous_conjCLM S hθ)).IsCompleteContraction ℂ ∧
      ‖(↑S : H →L[ℂ] H)‖ * ‖(↑S⁻¹ : H →L[ℂ] H)‖ =
        (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm.toReal :=
  exists_fin_two_upperTriangular_similarity_witness_aux

end Witness

end AlgHom

end
