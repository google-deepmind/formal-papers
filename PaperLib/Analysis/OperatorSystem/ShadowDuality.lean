module

public import PaperLib.Analysis.OperatorSystem.FreeDuality
public import PaperLib.Analysis.OperatorSystem.FreeShadow

/-!
# Duality Closure of Free Spectrahedral Shadows and Free Numerical Ranges

This module establishes the duality theory of coordinate free spectrahedral shadows
(`OperatorSystemOrder.IsFreeSpectrahedralShadow`) on `EuclideanSpace ℂ (Fin d)`:
- **Dual-shadow representation**: whenever `ProperCone.closedShadowCone MN hMN` is salient,
  `OperatorSystemOrder.freeDualShadow MN hMN hRegMN hSal` is itself a free spectrahedral shadow
  (`OperatorSystemOrder.isFreeSpectrahedralShadow_freeDualShadow`).
- **Salience-sharp characterization**: `Matrix.freeDualShadowSet MN` is the level family of a
  free spectrahedral shadow if and only if `ProperCone.closedShadowCone MN hMN` is salient.
- **Closure under free conic duality and free numerical ranges**: `C.freeDual` is a free
  spectrahedral shadow if and only if `C` is, and every coordinate free numerical range
  `OperatorSystemOrder.freeNumericalRange` is a free spectrahedral shadow.

## Main declarations

- `OperatorSystemOrder.isFreeSpectrahedralShadow_freeDualShadow`: representation of
  `freeDualShadow` as a coordinate free spectrahedral shadow.
- `OperatorSystemOrder.isFreeSpectrahedralShadow_freeDualShadow_iff_salient`: salience-sharp
  iff characterization for dual-shadow operator systems.
- `OperatorSystemOrder.IsFreeSpectrahedralShadow.freeDual`,
  `OperatorSystemOrder.isFreeSpectrahedralShadow_freeDual_iff`: invariance and iff
  characterization of free spectrahedral shadows under `OperatorSystemOrder.freeDual`.
- `OperatorSystemOrder.isFreeSpectrahedralShadow_freeNumericalRange`: every coordinate free
  numerical range is a free spectrahedral shadow.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix
  OperatorSystemOrder Topology

namespace OperatorSystemOrder

private lemma isRegular_comap_homeomorph {E F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    {K : ProperCone ℝ F} (hK : K.IsRegular) (e : E ≃L[ℝ] F) :
    (K.comap e.toContinuousLinearMap).IsRegular :=
  ⟨hK.isSalient.comap_of_injective e.injective, by
    rw [ProperCone.isSolid_iff]
    obtain ⟨u, hu⟩ := hK.isSolid
    refine ⟨e.symm u, ?_⟩
    have hpre : (K.comap e.toContinuousLinearMap : Set E) =
        e.toHomeomorph ⁻¹' (K : Set F) := rfl
    rw [hpre, ← Homeomorph.preimage_interior]
    simpa using hu⟩

private lemma im_sum_mul_hermitian_eq_zero {r : ℕ} {X P : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) (hP : P.IsHermitian) :
    (∑ a : Fin r, ∑ b : Fin r, X a b * P a b).im = 0 := by
  have hconj : star (∑ a : Fin r, ∑ b : Fin r, X a b * P a b) =
      ∑ a : Fin r, ∑ b : Fin r, X a b * P a b := by
    rw [star_sum]
    trans ∑ a : Fin r, ∑ b : Fin r, X b a * P b a
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hx : star (X a b) = X b a := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq b) a
      have hp : star (P a b) = P b a := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP.eq b) a
      rw [star_mul, hx, hp, mul_comm]
    · exact Finset.sum_comm
  exact Complex.conj_eq_iff_im.mp hconj

private lemma ofReal_re_sum_mul_hermitian {r : ℕ} {X P : Matrix (Fin r) (Fin r) ℂ}
    (hX : X.IsHermitian) (hP : P.IsHermitian) :
    (((∑ a : Fin r, ∑ b : Fin r, X a b * P a b).re : ℝ) : ℂ) =
      ∑ a : Fin r, ∑ b : Fin r, X a b * P a b := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, im_sum_mul_hermitian_eq_zero hX hP]

private def hermPairingLin {m r : ℕ} (P : Fin m → Matrix (Fin r) (Fin r) ℂ) :
    Matrix.HermFrobenius (Fin r) →ₗ[ℝ] (Fin m → ℝ) where
  toFun X i := (∑ a : Fin r, ∑ b : Fin r, X.toMatrix a b * P i a b).re
  map_add' X Y := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i
    simp [mul_assoc, ← Finset.mul_sum]

private lemma hermBlockAnnihilate {r : ℕ} {K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r))}
    {r' : ℕ} (V₀ : Matrix (Fin r) (Fin r') ℂ)
    (hVV_proj : ∀ x : Fin r → ℂ, V₀ *ᵥ (V₀ᴴ *ᵥ x) = (K₀ᗮ.starProjection (WithLp.toLp 2 x)).ofLp)
    {X : Matrix (Fin r) (Fin r) ℂ}
    (hker : ∀ z : EuclideanSpace ℂ (Fin r), z ∈ K₀ → X *ᵥ z.ofLp = 0) :
    X * (V₀ * V₀ᴴ) = X := Matrix.ext fun k l ↦ by
  have hdecomp := Submodule.starProjection_add_starProjection_orthogonal
    (K := K₀) (WithLp.toLp 2 (Pi.single l 1 : Fin r → ℂ))
  let z₀ := K₀.starProjection (WithLp.toLp 2 (Pi.single l 1 : Fin r → ℂ))
  have hz₀ : X *ᵥ z₀.ofLp = 0 := hker z₀ (Submodule.starProjection_apply_mem K₀ _)
  have hx_eq : (Pi.single l 1 : Fin r → ℂ) = z₀.ofLp + V₀ *ᵥ (V₀ᴴ *ᵥ Pi.single l 1) := by
    rw [hVV_proj]; exact (congrArg WithLp.ofLp hdecomp).symm
  have hmv : (X * (V₀ * V₀ᴴ)) *ᵥ (Pi.single l 1 : Fin r → ℂ) = X *ᵥ Pi.single l 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_rhs => rw [hx_eq, Matrix.mulVec_add, hz₀, zero_add]
  simpa [Matrix.mulVec_single_one] using congrFun hmv k

private lemma hermLiftCompress {r r' : ℕ} (V₀ : Matrix (Fin r) (Fin r') ℂ)
    {Ymat : Matrix (Fin r) (Fin r) ℂ} (hY_herm : Ymat.IsHermitian)
    (hR : Ymat * (V₀ * V₀ᴴ) = Ymat) :
    V₀ * (V₀ᴴ * Ymat * V₀) * V₀ᴴ = Ymat := by
  have hL : (V₀ * V₀ᴴ) * Ymat = Ymat := by
    have hct := congrArg Matrix.conjTranspose hR
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hY_herm.eq] at hct
  have hmul : V₀ * (V₀ᴴ * Ymat * V₀) * V₀ᴴ = ((V₀ * V₀ᴴ) * Ymat) * (V₀ * V₀ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, hL, hR]

private lemma exists_minKer_annihilator {e r : ℕ}
    (N : Fin e → Matrix (Fin r) (Fin r) ℂ) :
    let P₀ : Set (Matrix.HermFrobenius (Fin r)) :=
      {Y | Y.toMatrix.PosSemidef ∧ hermPairingLin N Y = 0}
    ∃ Ystar ∈ P₀, ∀ Y ∈ P₀,
      LinearMap.ker (Matrix.toEuclideanLin Ystar.toMatrix) ≤
        LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix) := by
  classical
  let P₀ : Set (Matrix.HermFrobenius (Fin r)) :=
    {Y | Y.toMatrix.PosSemidef ∧ hermPairingLin N Y = 0}
  let kerRank (Y : Matrix.HermFrobenius (Fin r)) : ℕ :=
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix))
  have h0_mem : (0 : Matrix.HermFrobenius (Fin r)) ∈ P₀ :=
    ⟨by simpa using Matrix.PosSemidef.zero, map_zero (hermPairingLin N)⟩
  have hS_ne : (kerRank '' P₀).Nonempty := ⟨kerRank 0, 0, h0_mem, rfl⟩
  obtain ⟨Ystar, hYstar_mem, hYstar_min⟩ := Nat.sInf_mem hS_ne
  refine ⟨Ystar, hYstar_mem, fun Y hY ↦ ?_⟩
  have hYstar_le : kerRank Ystar ≤ kerRank (Ystar + Y) := by
    rw [hYstar_min]
    exact Nat.sInf_le ⟨Ystar + Y,
      ⟨by rw [map_add]; exact hYstar_mem.1.add hY.1,
       by rw [map_add, hYstar_mem.2, hY.2, add_zero]⟩, rfl⟩
  let K₀ := LinearMap.ker (Matrix.toEuclideanLin Ystar.toMatrix)
  let K₁ := LinearMap.ker (Matrix.toEuclideanLin (Ystar + Y).toMatrix)
  have hquad0 (A B : Matrix (Fin r) (Fin r) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (z : EuclideanSpace ℂ (Fin r)) (hz : (A + B) *ᵥ z.ofLp = 0) : A *ᵥ z.ofLp = 0 := by
    have hq_sum : star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) + star z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hz, dotProduct_zero]
    have h1 := hA.dotProduct_mulVec_nonneg z.ofLp
    have h2 := hB.dotProduct_mulVec_nonneg z.ofLp
    have hq1 : star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = 0 := by
      refine Complex.ext ?_ (Complex.le_def.mp h1).2.symm
      have hr1 := (Complex.le_def.mp h1).1; have hr2 := (Complex.le_def.mp h2).1
      have hrs := congrArg Complex.re hq_sum
      rw [Complex.add_re, Complex.zero_re] at hrs
      rw [Complex.zero_re] at hr1 hr2 ⊢; linarith
    exact hA.dotProduct_mulVec_zero_iff.mp hq1
  have hK₁_sub : K₁ ≤ K₀ ∧ K₁ ≤ LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix) := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hz0 : (Ystar.toMatrix + Y.toMatrix) *ᵥ z.ofLp = 0 := by
        rw [Matrix.add_mulVec]
        simpa [map_add] using congrArg WithLp.ofLp hz
      change WithLp.toLp 2 (Ystar.toMatrix *ᵥ z.ofLp) = 0
      rw [hquad0 Ystar.toMatrix Y.toMatrix hYstar_mem.1 hY.1 z hz0]; rfl
    · have hz0 : (Y.toMatrix + Ystar.toMatrix) *ᵥ z.ofLp = 0 := by
        rw [add_comm, Matrix.add_mulVec]
        simpa [map_add] using congrArg WithLp.ofLp hz
      change WithLp.toLp 2 (Y.toMatrix *ᵥ z.ofLp) = 0
      rw [hquad0 Y.toMatrix Ystar.toMatrix hY.1 hYstar_mem.1 z hz0]; rfl
  have hfr_eq : Module.finrank ℂ K₁ = Module.finrank ℂ K₀ :=
    le_antisymm (Submodule.finrank_mono hK₁_sub.1) hYstar_le
  change K₀ ≤ LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix)
  rw [← Submodule.eq_of_le_of_finrank_eq hK₁_sub.1 hfr_eq]
  exact hK₁_sub.2

private def orthCompBasisMatrix {r : ℕ} (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    Matrix (Fin r) (Fin (Module.finrank ℂ K₀ᗮ)) ℂ :=
  let b := stdOrthonormalBasis ℂ K₀ᗮ
  Matrix.of fun k j ↦ ((b j : EuclideanSpace ℂ (Fin r)).ofLp k)

private lemma orthCompBasisMatrix_conjTranspose_mul_self {r : ℕ}
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (orthCompBasisMatrix K₀)ᴴ * orthCompBasisMatrix K₀ = 1 := by
  let b := stdOrthonormalBasis ℂ K₀ᗮ
  ext j₁ j₂
  simp only [orthCompBasisMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hinner : (∑ x : Fin r, star ((b j₁ : EuclideanSpace ℂ (Fin r)).ofLp x) *
      (b j₂ : EuclideanSpace ℂ (Fin r)).ofLp x) =
      ⟪(b j₁ : EuclideanSpace ℂ (Fin r)), (b j₂ : EuclideanSpace ℂ (Fin r))⟫_ℂ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  exact (Submodule.coe_inner K₀ᗮ (b j₁) (b j₂)).symm.trans
    (orthonormal_iff_ite.mp b.orthonormal j₁ j₂)

private lemma orthCompBasisMatrix_mul_conjTranspose_mulVec {r : ℕ}
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r))) (x : Fin r → ℂ) :
    orthCompBasisMatrix K₀ *ᵥ ((orthCompBasisMatrix K₀)ᴴ *ᵥ x) =
      (K₀ᗮ.starProjection (WithLp.toLp 2 x)).ofLp := by
  let b := stdOrthonormalBasis ℂ K₀ᗮ
  have hexp : K₀ᗮ.starProjection (WithLp.toLp 2 x) =
      ∑ j : Fin (Module.finrank ℂ K₀ᗮ),
        ⟪(b j : EuclideanSpace ℂ (Fin r)), WithLp.toLp 2 x⟫_ℂ •
          (b j : EuclideanSpace ℂ (Fin r)) := by
    rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hexp]; ext k
  simp only [orthCompBasisMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.conjTranspose_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma orthCompBasisMatrix_posDef_compress {r : ℕ}
    (Ystar : Matrix.HermFrobenius (Fin r)) (hY_psd : Ystar.toMatrix.PosSemidef) :
    let K₀ := LinearMap.ker (Matrix.toEuclideanLin Ystar.toMatrix)
    let V₀ := orthCompBasisMatrix K₀
    (V₀ᴴ * Ystar.toMatrix * V₀).PosDef := by
  classical
  intro K₀ V₀
  let b := stdOrthonormalBasis ℂ K₀ᗮ
  have hpsd := hY_psd.conjTranspose_mul_mul_same V₀
  refine hpsd.posDef_iff_mulVec_injective.mpr fun z₁ z₂ hz ↦ ?_
  have hz0 : (V₀ᴴ * Ystar.toMatrix * V₀) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, hz, sub_self]
  have hq0 : star (V₀ *ᵥ (z₁ - z₂)) ⬝ᵥ (Ystar.toMatrix *ᵥ (V₀ *ᵥ (z₁ - z₂))) = 0 := by
    have h1 : star (z₁ - z₂) ⬝ᵥ ((V₀ᴴ * Ystar.toMatrix * V₀) *ᵥ (z₁ - z₂)) = 0 := by
      rw [hz0, dotProduct_zero]
    simpa only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star] using h1
  have hker : WithLp.toLp 2 (V₀ *ᵥ (z₁ - z₂)) ∈ K₀ := by
    change WithLp.toLp 2 (Ystar.toMatrix *ᵥ (V₀ *ᵥ (z₁ - z₂))) = 0
    rw [hY_psd.dotProduct_mulVec_zero_iff.mp hq0]; rfl
  have horth : WithLp.toLp 2 (V₀ *ᵥ (z₁ - z₂)) ∈ K₀ᗮ := by
    have hspan : WithLp.toLp 2 (V₀ *ᵥ (z₁ - z₂)) =
        ∑ j : Fin (Module.finrank ℂ K₀ᗮ), (z₁ - z₂) j • (b j : EuclideanSpace ℂ (Fin r)) := by
      apply (WithLp.ext_iff 2).mpr; ext k
      simp [Matrix.mulVec, dotProduct, V₀, orthCompBasisMatrix, b, mul_comm]
    rw [hspan]
    exact Submodule.sum_mem K₀ᗮ fun j _ ↦ K₀ᗮ.smul_mem ((z₁ - z₂) j) (b j).prop
  have hv0 : V₀ *ᵥ (z₁ - z₂) = 0 := congrArg WithLp.ofLp
    ((Submodule.mem_bot ℂ).mp (K₀.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨hker, horth⟩))
  exact sub_eq_zero.mp <| by
    calc z₁ - z₂ = (V₀ᴴ * V₀) *ᵥ (z₁ - z₂) := by
          rw [orthCompBasisMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
      _ = V₀ᴴ *ᵥ (V₀ *ᵥ (z₁ - z₂)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]

private def hermLiftLin {r r' : ℕ} (V₀ : Matrix (Fin r) (Fin r') ℂ) :
    Matrix.HermFrobenius (Fin r') →ₗ[ℝ] Matrix.HermFrobenius (Fin r) where
  toFun Z := Matrix.HermFrobenius.ofIsHermitian (V₀ * Z.toMatrix * V₀ᴴ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Z.isHermitian_toMatrix.eq, Matrix.mul_assoc])
  map_add' Z₁ Z₂ := by
    ext a c
    change (V₀ * (Z₁.toMatrix + Z₂.toMatrix) * V₀ᴴ) a c =
      (V₀ * Z₁.toMatrix * V₀ᴴ + V₀ * Z₂.toMatrix * V₀ᴴ) a c
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Z := by
    ext a k
    change (V₀ * ((c : ℂ) • Z.toMatrix) * V₀ᴴ) a k = ((c : ℂ) • (V₀ * Z.toMatrix * V₀ᴴ)) a k
    rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma surj_shadowPairingM {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient)
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (hK₀_le : ∀ Y : Matrix.HermFrobenius (Fin r),
      Y.toMatrix.PosSemidef ∧ hermPairingLin (fun α ↦ MN (Fin.natAdd d α)) Y = 0 →
      K₀ ≤ LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix)) :
    let V₀ := orthCompBasisMatrix K₀
    let Htilde := LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp (hermLiftLin V₀))
    let TtildeM : Htilde →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((hermPairingLin fun i ↦ MN (Fin.castAdd e i)).comp ((hermLiftLin V₀).comp Htilde.subtype))
    Function.Surjective TtildeM := by
  intro V₀ Htilde TtildeM
  rw [← LinearMap.range_eq_top]
  let eqv1 : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
    (euclideanSelfAdjointEquiv d).symm.trans Matrix.hermOneContinuousLinearEquiv.symm
  let D₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
    (ProperCone.freeDualShadowCone MN hMN hRegMN 1).comap eqv1.toContinuousLinearMap
  have hD₁_sol : D₁.IsSolid := by
    rw [show D₁ = ProperCone.innerDual
        (ProperCone.closedShadowCone MN hMN : Set (EuclideanSpace ℝ (Fin d))) from
      levelOne_freeDualShadowCone_eq_innerDual MN hMN hRegMN]
    exact ProperCone.isSolid_innerDual_iff_isSalient.mpr hSal
  have hsub : (D₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ LinearMap.range TtildeM := by
    intro a ha
    have ha1 : eqv1 a ∈ Matrix.freeDualShadowSet MN 1 :=
      ProperCone.mem_freeDualShadowCone_iff.mp (ProperCone.mem_comap.mp ha)
    rw [mem_freeDualShadowSet_iff_exists_psd_block MN hMN hRegMN] at ha1
    obtain ⟨Q₁, hQ₁_psd, hQ₁M, hQ₁N⟩ := ha1
    let eqv0 : Fin r ≃ Fin 1 × Fin r :=
      { toFun k := (0, k), invFun := Prod.snd, left_inv _ := rfl,
        right_inv := fun ⟨p, _⟩ ↦ by fin_cases p; rfl }
    let Ymat : Matrix (Fin r) (Fin r) ℂ := Q₁.submatrix eqv0 eqv0
    have hY_psd : Ymat.PosSemidef := (Matrix.posSemidef_submatrix_equiv eqv0).mpr hQ₁_psd
    let Y := Matrix.HermFrobenius.ofIsHermitian Ymat hY_psd.isHermitian
    have hY_P₀ : Y.toMatrix.PosSemidef ∧
        hermPairingLin (fun α ↦ MN (Fin.natAdd d α)) Y = 0 :=
      ⟨hY_psd, funext fun α ↦ by
        change (∑ a : Fin r, ∑ b : Fin r, Q₁ (0, a) (0, b) * MN (Fin.natAdd d α) a b).re = 0
        rw [hQ₁N α 0 0, Complex.zero_re]⟩
    let Z := Matrix.HermFrobenius.ofIsHermitian (V₀ᴴ * Ymat * V₀)
      (hY_psd.conjTranspose_mul_mul_same V₀).isHermitian
    have hlift_Z : hermLiftLin V₀ Z = Y := by
      ext a₁ b₁
      have hR := hermBlockAnnihilate V₀ (orthCompBasisMatrix_mul_conjTranspose_mulVec K₀)
        fun z hz ↦ congrArg WithLp.ofLp (hK₀_le Y hY_P₀ hz)
      exact congrFun (congrFun (hermLiftCompress V₀ hY_psd.isHermitian hR) a₁) b₁
    have hZ_Htilde : Z ∈ Htilde := by
      change hermPairingLin (fun α ↦ MN (Fin.natAdd d α)) (hermLiftLin V₀ Z) = 0
      rw [hlift_Z, hY_P₀.2]
    refine ⟨⟨Z, hZ_Htilde⟩, (WithLp.ext_iff 2).mpr (funext fun i ↦ ?_)⟩
    change hermPairingLin (fun i ↦ MN (Fin.castAdd e i)) (hermLiftLin V₀ Z) i = a.ofLp i
    rw [hlift_Z]
    have hM_i := congrArg Complex.re (hQ₁M i 0 0)
    have ha_i : ((coordHermMatrixEquiv d 1 (eqv1 a) i : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re =
        a.ofLp i := by
      simp [eqv1]
    exact hM_i.symm.trans ha_i
  exact top_unique (hD₁_sol.span_eq_top ▸ Submodule.span_le.mpr hsub)

private lemma isRegular_shadowDualTuple {d r' : ℕ}
    (Htilde : Submodule ℝ (Matrix.HermFrobenius (Fin r')))
    (TtildeM : Htilde →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (Rvec : Fin d → Htilde) (hRvec : ∀ i : Fin d, TtildeM (Rvec i) = EuclideanSpace.single i 1)
    {e' : ℕ} (bK : Module.Basis (Fin e') ℝ (LinearMap.ker TtildeM))
    (Zstar : Matrix.HermFrobenius (Fin r')) (hZstar_mem : Zstar ∈ Htilde)
    (hZstar_pd : Zstar.toMatrix.PosDef) :
    let MN' : Fin (d + e') → Matrix (Fin r') (Fin r') ℂ :=
      Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)
    let hMN' : ∀ k, (MN' k).IsHermitian := fun k ↦ by
      obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
      · simpa [finSumFinEquiv_apply_left, MN', Fin.addCases_left] using
          (Rvec i).val.isHermitian_toMatrix
      · simpa [finSumFinEquiv_apply_right, MN', Fin.addCases_right] using
          (bK β).val.val.isHermitian_toMatrix
    (ProperCone.spectrahedralCone MN' hMN').IsRegular := by
  intro MN' hMN'
  have hTtilde_sum_Rvec (a_v : EuclideanSpace ℝ (Fin d)) :
      TtildeM (∑ i : Fin d, a_v.ofLp i • Rvec i) = a_v := by
    rw [map_sum]
    apply (WithLp.ext_iff 2).mpr; ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, hRvec, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro i _ hij
      have hs : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by
        simp [EuclideanSpace.single, hij.symm]
      rw [hs, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hlmi_mem (x : EuclideanSpace ℝ (Fin (d + e'))) :
      Matrix.lmiHermCLM MN' hMN' x ∈ Htilde := by
    have hexp : Matrix.lmiHermCLM MN' hMN' x =
        ∑ i : Fin d, x.ofLp (Fin.castAdd e' i) • (Rvec i).val +
        ∑ β : Fin e', x.ofLp (Fin.natAdd d β) • (bK β).val.val := by
      ext a₁ b₁
      rw [Matrix.toMatrix_lmiHermCLM, Fin.sum_univ_add]
      simp [MN']
    rw [hexp]
    exact Htilde.add_mem
      (Submodule.sum_mem Htilde fun i _ ↦ Htilde.smul_mem _ (Rvec i).property)
      (Submodule.sum_mem Htilde fun β _ ↦ Htilde.smul_mem _ (bK β).val.property)
  refine ⟨?_, ?_⟩
  · refine (ProperCone.isSalient_hermPsdCone (Fin r')).comap_of_injective fun x₁ x₂ hx ↦ ?_
    let dx := x₁ - x₂
    have hdx0 : Matrix.lmiHermCLM MN' hMN' dx = 0 := by rw [map_sub, hx, sub_self]
    have hlmi_Ttilde : TtildeM ⟨Matrix.lmiHermCLM MN' hMN' dx, hlmi_mem dx⟩ =
        WithLp.toLp 2 fun i : Fin d ↦ dx.ofLp (Fin.castAdd e' i) := by
      have hsub_eq : (⟨Matrix.lmiHermCLM MN' hMN' dx, hlmi_mem dx⟩ : Htilde) =
          ∑ i : Fin d, dx.ofLp (Fin.castAdd e' i) • Rvec i +
          ∑ β : Fin e', dx.ofLp (Fin.natAdd d β) • (bK β).val := by
        ext a₁ b₁
        change (Matrix.lmiHermCLM MN' hMN' dx).toMatrix a₁ b₁ = _
        rw [Matrix.toMatrix_lmiHermCLM, Fin.sum_univ_add]
        simp [MN']
      rw [hsub_eq, map_add]
      have hK0 : TtildeM (∑ β : Fin e', dx.ofLp (Fin.natAdd d β) • (bK β).val) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun β _ ↦ by rw [map_smul, (bK β).property, smul_zero]
      rw [hK0, add_zero]
      exact hTtilde_sum_Rvec (WithLp.toLp 2 fun i : Fin d ↦ dx.ofLp (Fin.castAdd e' i))
    have hproj0 : WithLp.toLp 2 (fun i : Fin d ↦ dx.ofLp (Fin.castAdd e' i)) = 0 := by
      rw [← hlmi_Ttilde]
      have hz : (⟨Matrix.lmiHermCLM MN' hMN' dx, hlmi_mem dx⟩ : Htilde) = 0 := Subtype.ext hdx0
      rw [hz, map_zero]
    have ha_zero (i : Fin d) : dx.ofLp (Fin.castAdd e' i) = 0 :=
      congrFun (congrArg WithLp.ofLp hproj0) i
    have hsum_bK : ∑ β : Fin e', dx.ofLp (Fin.natAdd d β) • bK β = 0 := by
      apply Subtype.ext; apply Subtype.ext; ext a₁ b₁
      have h0 := congrFun (congrFun (congrArg Matrix.HermFrobenius.toMatrix hdx0) a₁) b₁
      rw [Matrix.toMatrix_lmiHermCLM, Fin.sum_univ_add] at h0
      simpa [MN', ha_zero] using h0
    have hb_zero : ∀ β : Fin e', dx.ofLp (Fin.natAdd d β) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent _ hsum_bK
    refine sub_eq_zero.mp ((WithLp.ext_iff 2).mpr (funext fun k ↦ ?_))
    obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
    · exact ha_zero i
    · exact hb_zero β
  · rw [ProperCone.isSolid_iff]
    let Zs_H : Htilde := ⟨Zstar, hZstar_mem⟩
    let a_s : EuclideanSpace ℝ (Fin d) := TtildeM Zs_H
    let Z_rem : Htilde := Zs_H - ∑ i : Fin d, a_s.ofLp i • Rvec i
    have hZ_rem_ker : Z_rem ∈ LinearMap.ker TtildeM := by
      change TtildeM Z_rem = 0
      rw [map_sub, hTtilde_sum_Rvec, sub_self]
    let b_s := bK.repr ⟨Z_rem, hZ_rem_ker⟩
    let x_s : EuclideanSpace ℝ (Fin (d + e')) :=
      WithLp.toLp 2 (Fin.addCases a_s.ofLp fun β ↦ b_s β)
    have hx_s_eq : Matrix.lmiHermCLM MN' hMN' x_s = Zstar := by
      have hbK_sum : ∑ β : Fin e', b_s β • bK β = ⟨Z_rem, hZ_rem_ker⟩ := bK.sum_repr _
      have hval := congrArg (fun u : LinearMap.ker TtildeM ↦ u.val.val) hbK_sum
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      ext a₁ b₁
      rw [Matrix.toMatrix_lmiHermCLM, Fin.sum_univ_add]
      have hval' := congrFun (congrFun (congrArg Matrix.HermFrobenius.toMatrix hval) a₁) b₁
      simp only [Z_rem, Zs_H, AddSubgroupClass.coe_sub, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, map_sub, map_sum, map_smul, Matrix.sub_apply] at hval'
      simp only [Matrix.add_apply, Matrix.sum_apply, x_s, Fin.addCases_left, Fin.addCases_right,
        MN', Matrix.smul_apply, smul_eq_mul]
      have hval'' : (∑ β : Fin e', (b_s β : ℂ) * (bK β).val.val.toMatrix a₁ b₁) =
          Zstar.toMatrix a₁ b₁ -
            ∑ i : Fin d, (a_s.ofLp i : ℂ) * (Rvec i).val.toMatrix a₁ b₁ := by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul] using hval'
      rw [hval'', add_sub_cancel]
    refine ⟨x_s, mem_interior.mpr
      ⟨(Matrix.lmiHermCLM MN' hMN') ⁻¹'
          interior (ProperCone.hermPsdCone (Fin r') : Set (Matrix.HermFrobenius (Fin r'))),
        fun y hy ↦ (ProperCone.spectrahedralCone_def MN' hMN').symm ▸
          (interior_subset hy : Matrix.lmiHermCLM MN' hMN' y ∈ ProperCone.hermPsdCone (Fin r')),
        isOpen_interior.preimage (Matrix.lmiHermCLM MN' hMN').continuous, ?_⟩⟩
    change Matrix.lmiHermCLM MN' hMN' x_s ∈
      interior (ProperCone.hermPsdCone (Fin r') : Set (Matrix.HermFrobenius (Fin r')))
    rw [hx_s_eq, ProperCone.mem_interior_hermPsdCone_iff]
    exact hZstar_pd

private lemma psd_block_compress_eq {e r s : ℕ}
    (N : Fin e → Matrix (Fin r) (Fin r) ℂ)
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (hK₀_le : ∀ Y : Matrix.HermFrobenius (Fin r),
      Y.toMatrix.PosSemidef ∧ hermPairingLin N Y = 0 →
      K₀ ≤ LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix))
    {Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ} (hQ_psd : Q.PosSemidef)
    (hQN : ∀ (α : Fin e) (p q : Fin s),
      ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * N α a b = 0) :
    let V₀ := orthCompBasisMatrix K₀
    let IV : Matrix (Fin s × Fin r) (Fin s × Fin (Module.finrank ℂ K₀ᗮ)) ℂ :=
      (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ V₀
    let Qtilde := IVᴴ * Q * IV
    ∀ (p q : Fin s),
      V₀ * (Matrix.of fun j₁ j₂ ↦ Qtilde (p, j₁) (q, j₂)) * V₀ᴴ =
        Matrix.of fun a c ↦ Q (p, a) (q, c) := by
  intro V₀ IV Qtilde p q
  have hQ_ann (p₀ : Fin s) (z : EuclideanSpace ℂ (Fin r)) (hz : z ∈ K₀) :
      Q *ᵥ (fun qk : Fin s × Fin r ↦ if qk.1 = p₀ then z.ofLp qk.2 else 0) = 0 := by
    let Wp : Matrix (Fin s × Fin r) (Fin r) ℂ :=
      Matrix.of fun qk a ↦ if qk.1 = p₀ ∧ qk.2 = a then 1 else 0
    let Yp_mat : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a c ↦ Q (p₀, a) (p₀, c)
    have hYp_eq : Yp_mat = Wpᴴ * Q * Wp := by
      have hL (a' q' b') : (Wpᴴ * Q) a' (q', b') = Q (p₀, a') (q', b') := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wp, Matrix.of_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p₀]
        · rw [Finset.sum_eq_single a']
          · simp
          · intro x _ hne; simp [hne]
          · intro ha'; exact absurd (Finset.mem_univ a') ha'
        · intro q₁ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
        · intro hp'; exact absurd (Finset.mem_univ p₀) hp'
      ext a c
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hL]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single c]
        · simp [Yp_mat, Wp]
        · intro x _ hne; simp [Wp, hne]
        · intro hc'; exact absurd (Finset.mem_univ c) hc'
      · intro q₁ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Wp, hne]
      · intro hp'; exact absurd (Finset.mem_univ p₀) hp'
    have hYp_psd : Yp_mat.PosSemidef := hYp_eq ▸ hQ_psd.conjTranspose_mul_mul_same Wp
    let Yp := Matrix.HermFrobenius.ofIsHermitian Yp_mat hYp_psd.isHermitian
    have hYp_P₀ : Yp.toMatrix.PosSemidef ∧ hermPairingLin N Yp = 0 := ⟨hYp_psd, funext fun α ↦ by
      change (∑ a : Fin r, ∑ c : Fin r, Q (p₀, a) (p₀, c) * N α a c).re = 0
      rw [hQN α p₀ p₀, Complex.zero_re]⟩
    have hYp_z : Yp_mat *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp (hK₀_le Yp hYp_P₀ hz)
    let wz : Fin s × Fin r → ℂ := fun qk ↦ if qk.1 = p₀ then z.ofLp qk.2 else 0
    have hquad0 : star wz ⬝ᵥ (Q *ᵥ wz) = 0 := by
      have h1 : star wz ⬝ᵥ (Q *ᵥ wz) = star z.ofLp ⬝ᵥ (Yp_mat *ᵥ z.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, wz, Pi.star_apply,
          Yp_mat, Matrix.of_apply]
        rw [Finset.sum_eq_single p₀]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [ite_true]
          congr 1
          rw [Finset.sum_eq_single p₀]
          · simp
          · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq₁]
          · intro hp'; exact absurd (Finset.mem_univ p₀) hp'
        · intro q₁ _ hq₁
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq₁]
        · intro hp'; exact absurd (Finset.mem_univ p₀) hp'
      rw [h1, hYp_z, dotProduct_zero]
    exact hQ_psd.dotProduct_mulVec_zero_iff.mp hquad0
  have hQ_block_R (p₀ q₀ : Fin s) :
      (Matrix.of fun a c ↦ Q (p₀, a) (q₀, c)) * (V₀ * V₀ᴴ) =
        Matrix.of fun a c ↦ Q (p₀, a) (q₀, c) :=
    hermBlockAnnihilate V₀ (orthCompBasisMatrix_mul_conjTranspose_mulVec K₀)
      fun z hz ↦ funext fun a ↦ by
        have h0 := congrFun (hQ_ann q₀ z hz) (p₀, a)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h0 ⊢
        rw [Finset.sum_eq_single q₀] at h0
        · simpa [Matrix.of_apply] using h0
        · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq₁]
        · intro hq'; exact absurd (Finset.mem_univ q₀) hq'
  have hsub : (Matrix.of fun j₁ j₂ ↦ Qtilde (p, j₁) (q, j₂)) =
      V₀ᴴ * (Matrix.of fun a c ↦ Q (p, a) (q, c)) * V₀ := by
    have hL (p' j₁ q₁ b) : (IVᴴ * Q) (p', j₁) (q₁, b) =
        ∑ a : Fin r, star (V₀ a j₁) * Q (p', a) (q₁, b) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, IV,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p']
      · simp
      · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp₁]
      · intro hp'; exact absurd (Finset.mem_univ p') hp'
    ext j₁ j₂
    simp only [Qtilde, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, hL]
    rw [Finset.sum_eq_single q]
    · simp only [IV, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul,
        Finset.sum_mul, mul_assoc, Matrix.conjTranspose_apply]
    · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [IV, hq₁]
    · intro hq'; exact absurd (Finset.mem_univ q) hq'
  have hQ_block_L : (V₀ * V₀ᴴ) * (Matrix.of fun a c ↦ Q (p, a) (q, c)) =
      Matrix.of fun a c ↦ Q (p, a) (q, c) := by
    have hct := congrArg Matrix.conjTranspose (hQ_block_R q p)
    have hqp : (Matrix.of fun a c ↦ Q (q, a) (p, c))ᴴ =
        Matrix.of fun a c ↦ Q (p, a) (q, c) := by
      ext a c
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hQ_psd.isHermitian.eq (p, a)) (q, c)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hqp] at hct
  rw [hsub]
  calc V₀ * (V₀ᴴ * (Matrix.of fun a c ↦ Q (p, a) (q, c)) * V₀) * V₀ᴴ
      = ((V₀ * V₀ᴴ) * (Matrix.of fun a c ↦ Q (p, a) (q, c))) * (V₀ * V₀ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.of fun a c ↦ Q (p, a) (q, c) := by rw [hQ_block_L, hQ_block_R p q]

private lemma exists_lift_of_psd_block {d e r s : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (hK₀_le : ∀ Y : Matrix.HermFrobenius (Fin r),
      Y.toMatrix.PosSemidef ∧ hermPairingLin (fun α ↦ MN (Fin.natAdd d α)) Y = 0 →
      K₀ ≤ LinearMap.ker (Matrix.toEuclideanLin Y.toMatrix))
    (Rvec : Fin d → LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
      (hermLiftLin (orthCompBasisMatrix K₀))))
    {e' : ℕ}
    (bK : Module.Basis (Fin e') ℝ (LinearMap.ker (
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((hermPairingLin fun i ↦ MN (Fin.castAdd e i)).comp
          ((hermLiftLin (orthCompBasisMatrix K₀)).comp
            (LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
              (hermLiftLin (orthCompBasisMatrix K₀)))).subtype)))))
    (hRvec : ∀ i : Fin d,
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((hermPairingLin fun j ↦ MN (Fin.castAdd e j)).comp
          ((hermLiftLin (orthCompBasisMatrix K₀)).comp
            (LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
              (hermLiftLin (orthCompBasisMatrix K₀)))).subtype))) (Rvec i) =
        EuclideanSpace.single i 1)
    (hMN'_inj : Function.Injective (Matrix.lmiHermCLM
      (Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix))
      (fun k ↦ by
        obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
        · simpa [finSumFinEquiv_apply_left, Fin.addCases_left] using
            (Rvec i).val.isHermitian_toMatrix
        · simpa [finSumFinEquiv_apply_right, Fin.addCases_right] using
            (bK β).val.val.isHermitian_toMatrix)))
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ) (hQ_psd : Q.PosSemidef)
    (hQM : ∀ (i : Fin d) (p q : Fin s),
      (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q =
        ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.castAdd e i) a b)
    (hQN : ∀ (α : Fin e) (p q : Fin s),
      ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.natAdd d α) a b = 0) :
    let MN' : Fin (d + e') → Matrix (Fin (Module.finrank ℂ K₀ᗮ)) (Fin (Module.finrank ℂ K₀ᗮ)) ℂ :=
      Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)
    A ∈ Matrix.freeSpectrahedralShadowSet MN' s := by
  classical
  let r' := Module.finrank ℂ K₀ᗮ
  let V₀ := orthCompBasisMatrix K₀
  let M : Fin d → Matrix (Fin r) (Fin r) ℂ := fun i ↦ MN (Fin.castAdd e i)
  let N : Fin e → Matrix (Fin r) (Fin r) ℂ := fun α ↦ MN (Fin.natAdd d α)
  have hM : ∀ i, (M i).IsHermitian := fun i ↦ hMN (Fin.castAdd e i)
  let Htilde := LinearMap.ker ((hermPairingLin N).comp (hermLiftLin V₀))
  let TtildeM : Htilde →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((hermPairingLin M).comp ((hermLiftLin V₀).comp Htilde.subtype))
  let MN' : Fin (d + e') → Matrix (Fin r') (Fin r') ℂ :=
    Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)
  have hMN' : ∀ k, (MN' k).IsHermitian := fun k ↦ by
    obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [finSumFinEquiv_apply_left, MN', Fin.addCases_left] using
        (Rvec i).val.isHermitian_toMatrix
    · simpa [finSumFinEquiv_apply_right, MN', Fin.addCases_right] using
        (bK β).val.val.isHermitian_toMatrix
  let IV : Matrix (Fin s × Fin r) (Fin s × Fin r') ℂ :=
    (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ V₀
  let Qtilde : Matrix (Fin s × Fin r') (Fin s × Fin r') ℂ := IVᴴ * Q * IV
  have hQtilde_psd : Qtilde.PosSemidef := hQ_psd.conjTranspose_mul_mul_same IV
  have hQtilde_block (p q : Fin s) :
      V₀ * (Matrix.of fun j₁ j₂ ↦ Qtilde (p, j₁) (q, j₂)) * V₀ᴴ =
        Matrix.of fun a c ↦ Q (p, a) (q, c) :=
    psd_block_compress_eq N K₀ hK₀_le hQ_psd hQN p q
  let Bmat (p q : Fin s) : Matrix (Fin r') (Fin r') ℂ :=
    Matrix.of fun j₁ j₂ ↦ Qtilde (p, j₁) (q, j₂)
  have hBmat_ct (p q : Fin s) : (Bmat p q)ᴴ = Bmat q p := by
    ext j₁ j₂
    simpa [Bmat, Matrix.conjTranspose_apply] using
      congrFun (congrFun hQtilde_psd.isHermitian.eq (q, j₁)) (p, j₂)
  have hhalf_conj : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  let Zre (p q : Fin s) : Matrix.HermFrobenius (Fin r') :=
    Matrix.HermFrobenius.ofIsHermitian ((2⁻¹ : ℂ) • (Bmat p q + Bmat q p)) (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hhalf_conj,
        Matrix.conjTranspose_add, hBmat_ct, hBmat_ct, add_comm])
  let Zim (p q : Fin s) : Matrix.HermFrobenius (Fin r') :=
    Matrix.HermFrobenius.ofIsHermitian ((-(2⁻¹ : ℂ) * Complex.I) • (Bmat p q - Bmat q p)) (by
      have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
        simp [Complex.conj_I]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc, Matrix.conjTranspose_sub,
        hBmat_ct, hBmat_ct]
      ext j₁ j₂; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring)
  have hB_decomp (p q : Fin s) :
      Bmat p q = (Zre p q).toMatrix + Complex.I • (Zim p q).toMatrix := by
    ext j₁ j₂
    simp only [Zre, Zim, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      rw [mul_left_comm, Complex.I_mul_I]; ring
    calc Bmat p q j₁ j₂
        = (2⁻¹ : ℂ) * (Bmat p q j₁ j₂ + Bmat q p j₁ j₂) +
            (Complex.I * (-(2⁻¹ : ℂ) * Complex.I)) * (Bmat p q j₁ j₂ - Bmat q p j₁ j₂) := by
            rw [hI]; ring
      _ = _ := by ring
  have hZ_traceN (X : Matrix (Fin r') (Fin r') ℂ)
      (hX_sum : ∀ α : Fin e, ∑ a : Fin r, ∑ c : Fin r, (V₀ * X * V₀ᴴ) a c * N α a c = 0)
      (hXherm : X.IsHermitian) :
      Matrix.HermFrobenius.ofIsHermitian X hXherm ∈ Htilde := by
    ext α
    change (∑ a : Fin r, ∑ c : Fin r, (V₀ * X * V₀ᴴ) a c * N α a c).re = 0
    rw [hX_sum α, Complex.zero_re]
  have hBlock_N (p q : Fin s) (α : Fin e) :
      ∑ a : Fin r, ∑ c : Fin r, (V₀ * Bmat p q * V₀ᴴ) a c * N α a c = 0 := by
    rw [hQtilde_block p q]; exact hQN α p q
  have hZre_mem (p q : Fin s) : Zre p q ∈ Htilde :=
    hZ_traceN _ (fun α ↦ by
      have hlin : V₀ * ((2⁻¹ : ℂ) • (Bmat p q + Bmat q p)) * V₀ᴴ =
          (2⁻¹ : ℂ) • (V₀ * Bmat p q * V₀ᴴ + V₀ * Bmat q p * V₀ᴴ) := by
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      rw [hlin]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hBlock_N p q α, hBlock_N q p α]; ring) _
  have hZim_mem (p q : Fin s) : Zim p q ∈ Htilde :=
    hZ_traceN _ (fun α ↦ by
      have hlin : V₀ * ((-(2⁻¹ : ℂ) * Complex.I) • (Bmat p q - Bmat q p)) * V₀ᴴ =
          (-(2⁻¹ : ℂ) * Complex.I) • (V₀ * Bmat p q * V₀ᴴ - V₀ * Bmat q p * V₀ᴴ) := by
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hBlock_N p q α, hBlock_N q p α]; ring) _
  have hRvec' (i : Fin d) : TtildeM (Rvec i) = EuclideanSpace.single i 1 := hRvec i
  have hTtilde_sum_Rvec (a_v : EuclideanSpace ℝ (Fin d)) :
      TtildeM (∑ i : Fin d, a_v.ofLp i • Rvec i) = a_v := by
    rw [map_sum]
    apply (WithLp.ext_iff 2).mpr; ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, hRvec', WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hs : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by
        simp [EuclideanSpace.single, hij.symm]
      rw [hs, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let coordsH (Z : Htilde) : Fin (d + e') → ℝ :=
    let aZ := TtildeM Z
    let Zrem : Htilde := Z - ∑ i : Fin d, aZ.ofLp i • Rvec i
    have hZrem : Zrem ∈ LinearMap.ker TtildeM := by
      change TtildeM Zrem = 0
      rw [map_sub, hTtilde_sum_Rvec, sub_self]
    Fin.addCases aZ.ofLp fun β ↦ bK.repr ⟨Zrem, hZrem⟩ β
  have hcoordsH_sum (Z : Htilde) :
      ∑ k : Fin (d + e'), (coordsH Z k : ℂ) • MN' k = Z.val.toMatrix := by
    let aZ := TtildeM Z
    let Zrem : Htilde := Z - ∑ i : Fin d, aZ.ofLp i • Rvec i
    have hZrem : Zrem ∈ LinearMap.ker TtildeM := by
      change TtildeM Zrem = 0
      rw [map_sub, hTtilde_sum_Rvec, sub_self]
    have hbK_sum : ∑ β : Fin e', bK.repr ⟨Zrem, hZrem⟩ β • bK β = ⟨Zrem, hZrem⟩ :=
      bK.sum_repr _
    have hval := congrArg (fun u : LinearMap.ker TtildeM ↦ u.val.val.toMatrix) hbK_sum
    ext j₁ j₂
    rw [Fin.sum_univ_add]
    simp only [Matrix.add_apply, Matrix.sum_apply, coordsH, Fin.addCases_left,
      Fin.addCases_right, MN', Matrix.smul_apply, smul_eq_mul]
    have hval' := congrFun (congrFun hval j₁) j₂
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, Zrem,
      AddSubgroupClass.coe_sub, map_sub, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul] at hval'
    rw [hval', add_sub_cancel]
  have hZre_swap (p q : Fin s) :
      (⟨Zre q p, hZre_mem q p⟩ : Htilde) = ⟨Zre p q, hZre_mem p q⟩ := by
    apply Subtype.ext; ext j₁ j₂
    simp only [Zre, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.smul_apply,
      Matrix.add_apply]
    rw [add_comm]
  have hZim_swap (p q : Fin s) :
      (⟨Zim q p, hZim_mem q p⟩ : Htilde) = -⟨Zim p q, hZim_mem p q⟩ := by
    apply Subtype.ext; apply Matrix.HermFrobenius.toMatrix_injective
    rw [Submodule.coe_neg, map_neg]
    ext j₁ j₂
    simp only [Zim, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hcoordsH_neg (Z : Htilde) (k : Fin (d + e')) : coordsH (-Z) k = -coordsH Z k := by
    let xdiff : EuclideanSpace ℝ (Fin (d + e')) :=
      WithLp.toLp 2 fun l ↦ coordsH (-Z) l + coordsH Z l
    have hxdiff0 : Matrix.lmiHermCLM MN' hMN' xdiff = 0 := by
      ext j₁ j₂
      have h1 := congrFun (congrFun (hcoordsH_sum (-Z)) j₁) j₂
      have h2 := congrFun (congrFun (hcoordsH_sum Z) j₁) j₂
      rw [Matrix.toMatrix_lmiHermCLM]
      simp only [Matrix.sum_apply, xdiff, Complex.ofReal_add, add_smul, Matrix.add_apply,
        Finset.sum_add_distrib]
      have hsum12 := congrArg₂ (· + ·) h1 h2
      simp only [Matrix.sum_apply] at hsum12
      rw [hsum12, Submodule.coe_neg, map_neg, Matrix.neg_apply, neg_add_cancel]
      rfl
    have hx0 : xdiff = 0 := hMN'_inj (hxdiff0.trans (map_zero _).symm)
    have hk0 : coordsH (-Z) k + coordsH Z k = 0 := congrFun (congrArg WithLp.ofLp hx0) k
    linarith
  let F_AB : Fin (d + e') → selfAdjoint (Matrix (Fin s) (Fin s) ℂ) := fun k ↦
    ⟨Matrix.of fun p q ↦
        (coordsH ⟨Zre p q, hZre_mem p q⟩ k : ℂ) +
          Complex.I * (coordsH ⟨Zim p q, hZim_mem p q⟩ k : ℂ), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hZre_swap q p, hZim_swap q p,
        hcoordsH_neg, Complex.ofReal_neg, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      ring⟩
  let AB := (coordHermMatrixEquiv (d + e') s).symm F_AB
  have hAB_kron : (∑ k : Fin (d + e'),
      (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ MN' k) = Qtilde := by
    ext ⟨p, j₁⟩ ⟨q, j₂⟩
    simp only [AB, ContinuousLinearEquiv.apply_symm_apply, F_AB, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    have hre_k := congrFun (congrFun (hcoordsH_sum ⟨Zre p q, hZre_mem p q⟩) j₁) j₂
    have him_k := congrFun (congrFun (hcoordsH_sum ⟨Zim p q, hZim_mem p q⟩) j₁) j₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hre_k him_k
    rw [hre_k, him_k]
    have hbd := congrFun (congrFun (hB_decomp p q) j₁) j₂
    simpa [Bmat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hbd.symm
  refine Matrix.mem_freeSpectrahedralShadowSet_iff.mpr ⟨AB, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mem_freeSpectrahedralSet_iff, hAB_kron]; exact hQtilde_psd
  · ext p q
    simp only [AB, ContinuousLinearEquiv.apply_symm_apply, F_AB, Matrix.of_apply, coordsH,
      Fin.addCases_left]
    change (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q =
      (((∑ a : Fin r, ∑ c : Fin r, (hermLiftLin V₀ (Zre p q)).toMatrix a c * M i a c).re : ℝ) : ℂ) +
        Complex.I *
          (((∑ a : Fin r, ∑ c : Fin r,
            (hermLiftLin V₀ (Zim p q)).toMatrix a c * M i a c).re : ℝ) : ℂ)
    have hQblock_elem (a c : Fin r) : Q (p, a) (q, c) = (V₀ * Bmat p q * V₀ᴴ) a c :=
      (congrFun (congrFun (hQtilde_block p q) a) c).symm
    rw [ofReal_re_sum_mul_hermitian (hermLiftLin V₀ (Zre p q)).isHermitian_toMatrix (hM i),
      ofReal_re_sum_mul_hermitian (hermLiftLin V₀ (Zim p q)).isHermitian_toMatrix (hM i),
      hQM i p q]
    change ∑ a : Fin r, ∑ c : Fin r, Q (p, a) (q, c) * M i a c = _
    simp_rw [hQblock_elem, hB_decomp p q]
    simp only [hermLiftLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma exists_psd_block_of_lift {d e r s : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (K₀ : Submodule ℂ (EuclideanSpace ℂ (Fin r)))
    (Rvec : Fin d → LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
      (hermLiftLin (orthCompBasisMatrix K₀))))
    {e' : ℕ}
    (bK : Module.Basis (Fin e') ℝ
      (LinearMap.ker ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((hermPairingLin fun i ↦ MN (Fin.castAdd e i)).comp
          ((hermLiftLin (orthCompBasisMatrix K₀)).comp
            (LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
              (hermLiftLin (orthCompBasisMatrix K₀)))).subtype)))))
    (hRvec : ∀ i : Fin d,
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((hermPairingLin fun j ↦ MN (Fin.castAdd e j)).comp
          ((hermLiftLin (orthCompBasisMatrix K₀)).comp
            (LinearMap.ker ((hermPairingLin fun α ↦ MN (Fin.natAdd d α)).comp
              (hermLiftLin (orthCompBasisMatrix K₀)))).subtype))) (Rvec i) =
        EuclideanSpace.single i 1)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (hAsh : A ∈ Matrix.freeSpectrahedralShadowSet
      (Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)) s) :
    ∃ Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ,
      Q.PosSemidef ∧
      (∀ (i : Fin d) (p q : Fin s),
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q =
          ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.castAdd e i) a b) ∧
      (∀ (α : Fin e) (p q : Fin s),
        ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * MN (Fin.natAdd d α) a b = 0) := by
  let r' := Module.finrank ℂ K₀ᗮ
  let V₀ := orthCompBasisMatrix K₀
  let M : Fin d → Matrix (Fin r) (Fin r) ℂ := fun i ↦ MN (Fin.castAdd e i)
  let N : Fin e → Matrix (Fin r) (Fin r) ℂ := fun α ↦ MN (Fin.natAdd d α)
  have hM : ∀ i, (M i).IsHermitian := fun i ↦ hMN (Fin.castAdd e i)
  have hN : ∀ α, (N α).IsHermitian := fun α ↦ hMN (Fin.natAdd d α)
  let Htilde := LinearMap.ker ((hermPairingLin N).comp (hermLiftLin V₀))
  let TtildeM : Htilde →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((hermPairingLin M).comp ((hermLiftLin V₀).comp Htilde.subtype))
  let MN' : Fin (d + e') → Matrix (Fin r') (Fin r') ℂ :=
    Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)
  rw [Matrix.mem_freeSpectrahedralShadowSet_iff] at hAsh
  obtain ⟨AB, hAB, hAB_eq⟩ := hAsh
  rw [Matrix.mem_freeSpectrahedralSet_iff] at hAB
  let Qtilde : Matrix (Fin s × Fin r') (Fin s × Fin r') ℂ :=
    ∑ k : Fin (d + e'),
      (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ MN' k
  let IV : Matrix (Fin s × Fin r') (Fin s × Fin r) ℂ :=
    (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ V₀ᴴ
  let Q : Matrix (Fin s × Fin r) (Fin s × Fin r) ℂ := IVᴴ * Qtilde * IV
  have hQ_psd : Q.PosSemidef := hAB.conjTranspose_mul_mul_same IV
  have hQ_entry (p q : Fin s) (a c : Fin r) :
      Q (p, a) (q, c) =
        ∑ k : Fin (d + e'),
          (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
            (V₀ * MN' k * V₀ᴴ) a c := by
    have hIV_ct : IVᴴ = (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ V₀ := by
      ext ⟨p₁, a₁⟩ ⟨q₁, j₁⟩
      by_cases hpq : p₁ = q₁
      · subst hpq; simp [IV, Matrix.conjTranspose_apply]
      · simp [IV, hpq, Ne.symm hpq, Matrix.conjTranspose_apply]
    have hmul : Q = ∑ k : Fin (d + e'),
        (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
          (V₀ * MN' k * V₀ᴴ) := by
      dsimp only [Q, Qtilde]
      rw [hIV_ct, Matrix.rect_mul_sum, Matrix.rect_sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [IV]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hpair_Rvec (i i' : Fin d) :
      ∑ a : Fin r, ∑ c : Fin r, (V₀ * (Rvec i).val.toMatrix * V₀ᴴ) a c * M i' a c =
        if i = i' then 1 else 0 := by
    have hre : (∑ a : Fin r, ∑ c : Fin r, (V₀ * (Rvec i).val.toMatrix * V₀ᴴ) a c * M i' a c).re =
        (TtildeM (Rvec i)).ofLp i' := rfl
    have hL : V₀ * (Rvec i).val.toMatrix * V₀ᴴ = (hermLiftLin V₀ (Rvec i).val).toMatrix := rfl
    have hRvec_i : TtildeM (Rvec i) = EuclideanSpace.single i 1 := hRvec i
    rw [hL, ← ofReal_re_sum_mul_hermitian (hermLiftLin V₀ (Rvec i).val).isHermitian_toMatrix
        (hM i'),
      ← hL, hre, hRvec_i]
    by_cases hii : i = i'
    · subst hii; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hii, Ne.symm hii]
  have hpair_bK (β : Fin e') (i' : Fin d) :
      ∑ a : Fin r, ∑ c : Fin r, (V₀ * (bK β).val.val.toMatrix * V₀ᴴ) a c * M i' a c = 0 := by
    have hre : (∑ a : Fin r, ∑ c : Fin r,
        (V₀ * (bK β).val.val.toMatrix * V₀ᴴ) a c * M i' a c).re =
        (TtildeM (bK β).val).ofLp i' := rfl
    have hL : V₀ * (bK β).val.val.toMatrix * V₀ᴴ = (hermLiftLin V₀ (bK β).val.val).toMatrix := rfl
    have hbK_ker : TtildeM (bK β).val = 0 := (bK β).property
    rw [hL, ← ofReal_re_sum_mul_hermitian (hermLiftLin V₀ (bK β).val.val).isHermitian_toMatrix
        (hM i'),
      ← hL, hre, hbK_ker]
    simp
  have hpair_N (Z : Htilde) (α : Fin e) :
      ∑ a : Fin r, ∑ c : Fin r, (V₀ * Z.val.toMatrix * V₀ᴴ) a c * N α a c = 0 := by
    have hre : (∑ a : Fin r, ∑ c : Fin r, (V₀ * Z.val.toMatrix * V₀ᴴ) a c * N α a c).re =
        hermPairingLin N (hermLiftLin V₀ Z.val) α := rfl
    have hL : V₀ * Z.val.toMatrix * V₀ᴴ = (hermLiftLin V₀ Z.val).toMatrix := rfl
    have hZ2 : hermPairingLin N (hermLiftLin V₀ Z.val) = 0 := Z.property
    rw [hL, ← ofReal_re_sum_mul_hermitian (hermLiftLin V₀ Z.val).isHermitian_toMatrix (hN α),
      ← hL, hre, hZ2]
    simp
  refine ⟨Q, hQ_psd, fun i' p q ↦ ?_, fun α p q ↦ ?_⟩
  · have hsum_k : (∑ a : Fin r, ∑ c : Fin r, Q (p, a) (q, c) * M i' a c) =
        ∑ k : Fin (d + e'),
          (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
            (∑ a : Fin r, ∑ c : Fin r, (V₀ * MN' k * V₀ᴴ) a c * M i' a c) := by
      calc ∑ a : Fin r, ∑ c : Fin r, Q (p, a) (q, c) * M i' a c
          = ∑ a : Fin r, ∑ c : Fin r, ∑ k : Fin (d + e'),
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                ((V₀ * MN' k * V₀ᴴ) a c * M i' a c) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [hQ_entry p q a c, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        _ = ∑ a : Fin r, ∑ k : Fin (d + e'), ∑ c : Fin r,
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                ((V₀ * MN' k * V₀ᴴ) a c * M i' a c) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin (d + e'),
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                (∑ a : Fin r, ∑ c : Fin r, (V₀ * MN' k * V₀ᴴ) a c * M i' a c) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [← Finset.mul_sum]
    change (coordHermMatrixEquiv d s A i' : Matrix (Fin s) (Fin s) ℂ) p q =
      ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * M i' a b
    rw [hsum_k, Fin.sum_univ_add]
    have hright0 : (∑ β : Fin e',
        (coordHermMatrixEquiv (d + e') s AB (Fin.natAdd d β) : Matrix (Fin s) (Fin s) ℂ) p q *
          (∑ a : Fin r, ∑ c : Fin r, (V₀ * MN' (Fin.natAdd d β) * V₀ᴴ) a c * M i' a c)) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ by simp [MN', hpair_bK β i']
    rw [hright0, add_zero, Finset.sum_eq_single i']
    · simp [MN', hpair_Rvec i' i', hAB_eq i']
    · intro i _ hii; simp [MN', hpair_Rvec i i', hii]
    · intro hi'; exact absurd (Finset.mem_univ i') hi'
  · have hsum_k : (∑ a : Fin r, ∑ c : Fin r, Q (p, a) (q, c) * N α a c) =
        ∑ k : Fin (d + e'),
          (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
            (∑ a : Fin r, ∑ c : Fin r, (V₀ * MN' k * V₀ᴴ) a c * N α a c) := by
      calc ∑ a : Fin r, ∑ c : Fin r, Q (p, a) (q, c) * N α a c
          = ∑ a : Fin r, ∑ c : Fin r, ∑ k : Fin (d + e'),
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                ((V₀ * MN' k * V₀ᴴ) a c * N α a c) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [hQ_entry p q a c, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        _ = ∑ a : Fin r, ∑ k : Fin (d + e'), ∑ c : Fin r,
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                ((V₀ * MN' k * V₀ᴴ) a c * N α a c) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin (d + e'),
              (coordHermMatrixEquiv (d + e') s AB k : Matrix (Fin s) (Fin s) ℂ) p q *
                (∑ a : Fin r, ∑ c : Fin r, (V₀ * MN' k * V₀ᴴ) a c * N α a c) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [← Finset.mul_sum]
    change ∑ a : Fin r, ∑ b : Fin r, Q (p, a) (q, b) * N α a b = 0
    rw [hsum_k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
    · simp [finSumFinEquiv_apply_left, MN', hpair_N (Rvec i) α]
    · simp [finSumFinEquiv_apply_right, MN', hpair_N (bK β).val α]

/-- **Dual-shadow representation theorem**: whenever the closed level-one shadow
`ProperCone.closedShadowCone MN hMN` is salient, `freeDualShadow MN hMN hRegMN hSal` is itself a
free spectrahedral shadow. -/
theorem isFreeSpectrahedralShadow_freeDualShadow {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular)
    (hSal : (ProperCone.closedShadowCone MN hMN).IsSalient) :
    (freeDualShadow MN hMN hRegMN hSal).IsFreeSpectrahedralShadow := by
  classical
  let N : Fin e → Matrix (Fin r) (Fin r) ℂ := fun α ↦ MN (Fin.natAdd d α)
  let M : Fin d → Matrix (Fin r) (Fin r) ℂ := fun i ↦ MN (Fin.castAdd e i)
  obtain ⟨Ystar, hYstar_mem, hK₀_le⟩ := exists_minKer_annihilator N
  let K₀ := LinearMap.ker (Matrix.toEuclideanLin Ystar.toMatrix)
  let r' := Module.finrank ℂ K₀ᗮ
  let V₀ := orthCompBasisMatrix K₀
  let Htilde := LinearMap.ker ((hermPairingLin N).comp (hermLiftLin V₀))
  let TtildeM : Htilde →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((hermPairingLin M).comp ((hermLiftLin V₀).comp Htilde.subtype))
  let Zstar := Matrix.HermFrobenius.ofIsHermitian (V₀ᴴ * Ystar.toMatrix * V₀)
    (hYstar_mem.1.conjTranspose_mul_mul_same V₀).isHermitian
  have hlift_Zstar : hermLiftLin V₀ Zstar = Ystar := by
    ext a c
    have hR := hermBlockAnnihilate V₀ (orthCompBasisMatrix_mul_conjTranspose_mulVec K₀)
      fun z hz ↦ congrArg WithLp.ofLp hz
    exact congrFun (congrFun (hermLiftCompress V₀ Ystar.isHermitian_toMatrix hR) a) c
  have hZstar_mem : Zstar ∈ Htilde := by
    change hermPairingLin N (hermLiftLin V₀ Zstar) = 0
    rw [hlift_Zstar, hYstar_mem.2]
  have hZstar_pd : Zstar.toMatrix.PosDef := orthCompBasisMatrix_posDef_compress Ystar hYstar_mem.1
  have hTtildeM_surj := surj_shadowPairingM MN hMN hRegMN hSal K₀ hK₀_le
  choose Rvec hRvec using fun i : Fin d ↦ hTtildeM_surj (EuclideanSpace.single i 1)
  let KT : Submodule ℝ Htilde := LinearMap.ker TtildeM
  let _ : FiniteDimensional ℝ (Matrix.HermFrobenius (Fin r')) := inferInstance
  let _ : FiniteDimensional ℝ Htilde := inferInstance
  let _ : FiniteDimensional ℝ KT := inferInstance
  let e' : ℕ := Module.finrank ℝ KT
  let bK : Module.Basis (Fin e') ℝ KT := Module.finBasis ℝ KT
  let MN' : Fin (d + e') → Matrix (Fin r') (Fin r') ℂ :=
    Fin.addCases (fun i ↦ (Rvec i).val.toMatrix) (fun β ↦ (bK β).val.val.toMatrix)
  have hMN' : ∀ k, (MN' k).IsHermitian := fun k ↦ by
    obtain ⟨i | β, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [finSumFinEquiv_apply_left, MN', Fin.addCases_left] using
        (Rvec i).val.isHermitian_toMatrix
    · simpa [finSumFinEquiv_apply_right, MN', Fin.addCases_right] using
        (bK β).val.val.isHermitian_toMatrix
  have hRegMN' := isRegular_shadowDualTuple Htilde TtildeM Rvec hRvec bK Zstar hZstar_mem hZstar_pd
  have hMN'_inj : Function.Injective (Matrix.lmiHermCLM MN' hMN') := fun y₁ y₂ hy ↦ by
    have hpos : y₁ - y₂ ∈ ProperCone.spectrahedralCone MN' hMN' := by
      rw [ProperCone.spectrahedralCone_def, ProperCone.mem_comap, map_sub, hy, sub_self]
      exact (ProperCone.hermPsdCone (Fin r')).zero_mem
    have hneg : -(y₁ - y₂) ∈ ProperCone.spectrahedralCone MN' hMN' := by
      rw [ProperCone.spectrahedralCone_def, ProperCone.mem_comap, map_neg, map_sub, hy, sub_self,
        neg_zero]
      exact (ProperCone.hermPsdCone (Fin r')).zero_mem
    exact sub_eq_zero.mp (hRegMN'.isSalient hpos hneg)
  rw [isFreeSpectrahedralShadow_iff]
  refine ⟨e', r', MN', hMN', hRegMN', fun s ↦ Set.ext fun A ↦ ?_⟩
  rw [SetLike.mem_coe, mem_freeDualShadow_cone_iff,
    mem_freeDualShadowSet_iff_exists_psd_block MN hMN hRegMN]
  refine ⟨fun ⟨Q, hQ_psd, hQM, hQN⟩ ↦
      exists_lift_of_psd_block MN hMN K₀ hK₀_le Rvec bK hRvec hMN'_inj A Q hQ_psd hQM hQN,
    fun hAsh ↦ exists_psd_block_of_lift MN hMN K₀ Rvec bK hRvec A hAsh⟩

/-- **Salience-sharp shadow duality characterization**: for any regular Hermitian tuple
`MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ`, the levelwise free dual `Matrix.freeDualShadowSet MN`
is the cone family of a free spectrahedral shadow (or of any `OperatorSystemOrder`) if and only if
the closed level-one shadow `ProperCone.closedShadowCone MN hMN` is salient. -/
theorem isFreeSpectrahedralShadow_freeDualShadow_iff_salient {d e r : ℕ}
    (MN : Fin (d + e) → Matrix (Fin r) (Fin r) ℂ) (hMN : ∀ k, (MN k).IsHermitian)
    (hRegMN : (ProperCone.spectrahedralCone MN hMN).IsRegular) :
    (∃ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin d)),
      D.IsFreeSpectrahedralShadow ∧
        ∀ s : ℕ,
          (D.cone s : Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
            Matrix.freeDualShadowSet MN s) ↔
      (ProperCone.closedShadowCone MN hMN).IsSalient := by
  refine ⟨fun ⟨D, _, hD_eq⟩ ↦ ?_, fun hSal ↦
    ⟨freeDualShadow MN hMN hRegMN hSal,
      isFreeSpectrahedralShadow_freeDualShadow MN hMN hRegMN hSal, fun _ ↦ by simp⟩⟩
  have hcone1 : D.cone 1 = ProperCone.freeDualShadowCone MN hMN hRegMN 1 :=
    SetLike.ext' ((hD_eq 1).trans (ProperCone.coe_freeDualShadowCone MN hMN hRegMN 1).symm)
  let eqv1 : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
    (euclideanSelfAdjointEquiv d).symm.trans Matrix.hermOneContinuousLinearEquiv.symm
  have hD₁_reg : ((ProperCone.freeDualShadowCone MN hMN hRegMN 1).comap
      eqv1.toContinuousLinearMap).IsRegular := by
    rw [← hcone1]
    exact isRegular_comap_homeomorph (D.isRegular 1) eqv1
  have hInner_sol : (ProperCone.innerDual
      (ProperCone.closedShadowCone MN hMN : Set (EuclideanSpace ℝ (Fin d)))).IsSolid := by
    rw [← levelOne_freeDualShadowCone_eq_innerDual MN hMN hRegMN]
    exact hD₁_reg.isSolid
  exact ProperCone.isSolid_innerDual_iff_isSalient.mp hInner_sol

/-- The free conic dual `C.freeDual` of an abstract operator system `C` that is a free
spectrahedral shadow is again a free spectrahedral shadow. -/
theorem IsFreeSpectrahedralShadow.freeDual {d : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))}
    (hC : C.IsFreeSpectrahedralShadow) : C.freeDual.IsFreeSpectrahedralShadow := by
  rw [isFreeSpectrahedralShadow_iff] at hC
  obtain ⟨e, r, MN, hMN, hRegMN, hC_eq⟩ := hC
  have hDual_eq : ∀ s : ℕ,
      (C.freeDual.cone s :
        Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
        Matrix.freeDualShadowSet MN s := fun s ↦ by
    ext A
    simp only [SetLike.mem_coe, mem_freeDual_cone_iff, mem_freeDualSet_iff,
      Matrix.mem_freeDualShadowSet_iff, ← hC_eq]
  have hcone1 : C.freeDual.cone 1 = ProperCone.freeDualShadowCone MN hMN hRegMN 1 :=
    SetLike.ext' ((hDual_eq 1).trans (ProperCone.coe_freeDualShadowCone MN hMN hRegMN 1).symm)
  let eqv1 : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
    (euclideanSelfAdjointEquiv d).symm.trans Matrix.hermOneContinuousLinearEquiv.symm
  have hD₁_reg := isRegular_comap_homeomorph (C.freeDual.isRegular 1) eqv1
  rw [hcone1] at hD₁_reg
  have hSal : (ProperCone.closedShadowCone MN hMN).IsSalient := by
    refine ProperCone.isSolid_innerDual_iff_isSalient.mp ?_
    rw [← levelOne_freeDualShadowCone_eq_innerDual MN hMN hRegMN]
    exact hD₁_reg.isSolid
  have hEq : C.freeDual = freeDualShadow MN hMN hRegMN hSal := by
    ext s A
    simpa [SetLike.mem_coe, mem_freeDualShadow_cone_iff] using Set.ext_iff.mp (hDual_eq s) A
  rw [hEq]
  exact isFreeSpectrahedralShadow_freeDualShadow MN hMN hRegMN hSal

/-- An abstract operator system `C` on `EuclideanSpace ℂ (Fin d)` has a free spectrahedral shadow
dual `C.freeDual` if and only if `C` itself is a free spectrahedral shadow. -/
theorem isFreeSpectrahedralShadow_freeDual_iff {d : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin d))} :
    C.freeDual.IsFreeSpectrahedralShadow ↔ C.IsFreeSpectrahedralShadow :=
  ⟨fun h ↦ by simpa [freeDual_freeDual] using h.freeDual, fun h ↦ h.freeDual⟩

/-- Every coordinate free numerical range `freeNumericalRange M hM hReg` is a free spectrahedral
shadow. -/
theorem isFreeSpectrahedralShadow_freeNumericalRange {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular) :
    (freeNumericalRange M hM hReg).IsFreeSpectrahedralShadow := by
  rw [← freeDual_freeSpectrahedron M hM hReg]
  exact (isFreeSpectrahedralShadow_freeSpectrahedron M hM hReg).freeDual

end OperatorSystemOrder

end
