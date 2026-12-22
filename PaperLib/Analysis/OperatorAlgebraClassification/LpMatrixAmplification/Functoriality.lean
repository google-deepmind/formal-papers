module

public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Basic

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Functoriality of Countably Infinite Matrix Amplifications on $\ell^2(\mathbb{N}, K)$

This module establishes the functoriality of the countably infinite matrix von Neumann algebra
`lpMatrixVNA N` ($M_\infty(N)$) with respect to abstract `⋆`-algebra isomorphisms
`θ : N₁ ≃⋆ₐ[ℂ] N₂` between concrete von Neumann algebras on arbitrary complex Hilbert spaces
(without separability or predual hypotheses).

## Main declarations

- `VonNeumannAlgebra.lpTruncIncl`, `VonNeumannAlgebra.lpTruncProj`: isometric inclusion
  $K^{\oplus m} \hookrightarrow \ell^2(\mathbb{N}, K)$ and contractive coordinate projection
  $\ell^2(\mathbb{N}, K) \to K^{\oplus m}$ onto the first $m$ coordinates, realizing finite
  $m \times m$ corners of infinite operator matrices via `ContinuousLinearMap.ofPiLpEntries`.
- `VonNeumannAlgebra.matrixVNAStarAlgEquiv`: finite $m \times m$ matrix amplification
  `⋆`-isomorphism `matrixVNA N₁ m ≃⋆ₐ[ℂ] matrixVNA N₂ m` induced entrywise by `θ : N₁ ≃⋆ₐ[ℂ] N₂`,
  with `piLpEntry_matrixVNAStarAlgEquiv_apply`, `matrixVNAStarAlgEquiv_symm`,
  `matrixVNAStarAlgEquiv_refl`, and `matrixVNAStarAlgEquiv_trans`.
- `VonNeumannAlgebra.lpMatrixVNAStarAlgEquiv`: countably infinite matrix amplification
  `⋆`-isomorphism `lpMatrixVNA N₁ ≃⋆ₐ[ℂ] lpMatrixVNA N₂` induced entrywise by `θ : N₁ ≃⋆ₐ[ℂ] N₂`,
  together with `lpEntry_lpMatrixVNAStarAlgEquiv_apply`, `lpMatrixVNAStarAlgEquiv_symm`,
  `lpMatrixVNAStarAlgEquiv_refl`, `lpMatrixVNAStarAlgEquiv_trans`, and the `[Nontrivial]` witness
  `exists_ne_lpMatrixVNAStarAlgEquiv_top_fin_two`.
- `VonNeumannAlgebra.lpMatrixVNA_starAlgEquiv`: existence (`Nonempty`) of a `⋆`-isomorphism
  `lpMatrixVNA N₁ ≃⋆ₐ[ℂ] lpMatrixVNA N₂` from `θ : N₁ ≃⋆ₐ[ℂ] N₂`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter

namespace VonNeumannAlgebra

section FiniteTruncations

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Isometric coordinate inclusion $K^{\oplus m} \hookrightarrow \ell^2(\mathbb{N}, K)$ into the
first $m$ coordinates. -/
noncomputable def lpTruncIncl (m : ℕ) : Hn K m →L[ℂ] Hlp K :=
  ∑ i : Fin m, lpIncl i.val ∘L PiLp.proj 2 (fun _ : Fin m ↦ K) i

/-- Definitional unfolding of `lpTruncIncl`. -/
theorem lpTruncIncl_def (m : ℕ) :
    lpTruncIncl (K := K) m =
      ∑ i : Fin m, lpIncl i.val ∘L PiLp.proj 2 (fun _ : Fin m ↦ K) i := rfl

@[simp] theorem lpTruncIncl_apply (m : ℕ) (v : Hn K m) (k : ℕ) :
    lpTruncIncl m v k = if hk : k < m then v ⟨k, hk⟩ else 0 := by
  simp only [lpTruncIncl_def, sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, lpIncl_apply, lp.single_apply, Pi.single_apply]
  by_cases hk : k < m
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi; exact ite_eq_right fun hki ↦ hi (Fin.ext hki.symm)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hki : k = i.val ↦ hk (hki.symm ▸ i.isLt)

@[simp] theorem lpTruncIncl_single (m : ℕ) (j : Fin m) (x : K) :
    lpTruncIncl m (PiLp.single 2 j x) = lpIncl j.val x := by
  ext k
  rw [lpTruncIncl_apply, lpIncl_apply, lp.single_apply]
  by_cases hk : k < m
  · rw [dite_eq_left hk, PiLp.single_apply, Pi.single_apply]
    by_cases hkj : k = j.val
    · subst hkj; simp
    · simp [Fin.ext_iff, hkj]
  · rw [dite_eq_right hk, Pi.single_apply, ite_eq_right fun hkj : k =
      j.val ↦ hk (hkj.symm ▸ j.isLt)]

/-- `lpTruncIncl m` preserves vector norms. -/
theorem norm_lpTruncIncl_apply (m : ℕ) (v : Hn K m) : ‖lpTruncIncl m v‖ = ‖v‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖lpTruncIncl m v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hsum : HasSum (fun k : ℕ ↦ ‖lpTruncIncl m v k‖ ^ (2 : ℝ))
        (∑ k ∈ Finset.range m, ‖lpTruncIncl m v k‖ ^ (2 : ℝ)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [lpTruncIncl_apply, hk]
    have hnorm : ‖lpTruncIncl m v‖ ^ (2 : ℝ) =
        ∑ k ∈ Finset.range m, ‖lpTruncIncl m v k‖ ^ (2 : ℝ) := by
      have h1 := lp.hasSum_norm h2pos (lpTruncIncl m v)
      rw [h2] at h1
      exact h1.unique hsum
    rw [← Real.rpow_two, hnorm, PiLp.norm_sq_eq_of_L2]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖lpTruncIncl m v k‖ ^ (2 : ℝ)) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lpTruncIncl_apply, dite_eq_left i.isLt, Real.rpow_two]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- `lpTruncIncl m` has operator norm at most `1`. -/
theorem norm_lpTruncIncl_le (m : ℕ) : ‖lpTruncIncl (K := K) m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, norm_lpTruncIncl_apply]

/-- Contractive coordinate projection $\ell^2(\mathbb{N}, K) \to K^{\oplus m}$ onto the first $m$
coordinates. -/
noncomputable def lpTruncProj (m : ℕ) : Hlp K →L[ℂ] Hn K m :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ K)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin m ↦ lpCoord i.val

/-- Definitional unfolding of `lpTruncProj`. -/
theorem lpTruncProj_def (m : ℕ) :
    lpTruncProj (K := K) m =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ K)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i : Fin m ↦ lpCoord i.val := rfl

@[simp] theorem lpTruncProj_apply (m : ℕ) (ξ : Hlp K) (i : Fin m) :
    lpTruncProj m ξ i = ξ i.val := rfl

@[simp] theorem lpTruncProj_comp_lpTruncIncl (m : ℕ) :
    lpTruncProj (K := K) m ∘L lpTruncIncl m = 1 := by
  ext v i; simp [i.isLt]

/-- Each vector `lpTruncProj m ξ` has norm bounded by `‖ξ‖`. -/
theorem norm_lpTruncProj_apply_le (m : ℕ) (ξ : Hlp K) : ‖lpTruncProj m ξ‖ ≤ ‖ξ‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin m, ‖lpTruncProj m ξ i‖ ^ 2
      = ∑ i : Fin m, ‖ξ i.val‖ ^ (2 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lpTruncProj_apply, Real.rpow_two]
    _ = ∑ k ∈ Finset.range m, ‖ξ k‖ ^ (2 : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ ‖ξ k‖ ^ (2 : ℝ)) m
    _ ≤ ‖ξ‖ ^ (2 : ℝ) := by simpa [h2] using lp.sum_rpow_le_norm_rpow h2pos ξ (Finset.range m)
    _ = ‖ξ‖ ^ 2 := Real.rpow_two _

/-- `lpTruncProj m` has operator norm at most `1`. -/
theorem norm_lpTruncProj_le (m : ℕ) : ‖lpTruncProj (K := K) m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [one_mul] using norm_lpTruncProj_apply_le m ξ

/-- Compressing `T : Hlp K →L[ℂ] Hlp K` to the first $m$ coordinates realizes the $m \times m$
operator matrix `ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦ lpEntry T i.val j.val)`. -/
theorem lpTruncProj_comp_lpTruncIncl_ofPiLpEntries (T : Hlp K →L[ℂ] Hlp K) (m : ℕ) :
    lpTruncProj m ∘L T ∘L lpTruncIncl m =
      ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦ lpEntry T i.val j.val) := by
  refine ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
  ext x
  simp [ContinuousLinearMap.piLpEntry_apply]

/-- Every leading $m \times m$ truncation of `T : Hlp K →L[ℂ] Hlp K` has operator norm bounded by
`‖T‖`. -/
theorem norm_ofPiLpEntries_lpEntry_le (T : Hlp K →L[ℂ] Hlp K) (m : ℕ) :
    ‖ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦ lpEntry T i.val j.val)‖ ≤ ‖T‖ := by
  rw [← lpTruncProj_comp_lpTruncIncl_ofPiLpEntries]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  calc ‖(lpTruncProj m ∘L T ∘L lpTruncIncl m) v‖
      ≤ ‖T (lpTruncIncl m v)‖ := norm_lpTruncProj_apply_le m _
    _ ≤ ‖T‖ * ‖lpTruncIncl m v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [norm_lpTruncIncl_apply]

end FiniteTruncations

section MatrixFunctoriality

variable {K₁ K₂ : Type*}
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  {N₁ : VonNeumannAlgebra K₁} {N₂ : VonNeumannAlgebra K₂}

/-- Finite $m \times m$ matrix amplification `⋆`-isomorphism induced entrywise by
`θ : N₁ ≃⋆ₐ[ℂ] N₂`. -/
noncomputable def matrixVNAStarAlgEquiv (θ : N₁ ≃⋆ₐ[ℂ] N₂) (m : ℕ) :
    matrixVNA N₁ m ≃⋆ₐ[ℂ] matrixVNA N₂ m where
  toFun X :=
    ⟨ContinuousLinearMap.ofPiLpEntries
        (fun i j : Fin m ↦ (θ ⟨X.val.piLpEntry i j, mem_matrixVNA_iff.mp X.property i j⟩).val),
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        exact (θ ⟨X.val.piLpEntry i j, mem_matrixVNA_iff.mp X.property i j⟩).property⟩
  invFun Y :=
    ⟨ContinuousLinearMap.ofPiLpEntries
        (fun i j : Fin m ↦
          (θ.symm ⟨Y.val.piLpEntry i j, mem_matrixVNA_iff.mp Y.property i j⟩).val),
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
        exact (θ.symm ⟨Y.val.piLpEntry i j, mem_matrixVNA_iff.mp Y.property i j⟩).property⟩
  left_inv X := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    simp only [ContinuousLinearMap.piLpEntry_ofPiLpEntries, Subtype.coe_eta,
      StarAlgEquiv.symm_apply_apply]
  right_inv Y := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    simp only [ContinuousLinearMap.piLpEntry_ofPiLpEntries, Subtype.coe_eta,
      StarAlgEquiv.apply_symm_apply]
  map_mul' X Y := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
      ContinuousLinearMap.piLpEntry
        (ContinuousLinearMap.ofPiLpEntries _ * ContinuousLinearMap.ofPiLpEntries _) i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_mul]
    simp_rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    let f : Fin m → N₁ := fun k ↦
      ⟨X.val.piLpEntry i k, mem_matrixVNA_iff.mp X.property i k⟩ *
        ⟨Y.val.piLpEntry k j, mem_matrixVNA_iff.mp Y.property k j⟩
    have hent : (X * Y).val.piLpEntry i j = ∑ k : Fin m, (f k).val :=
      ContinuousLinearMap.piLpEntry_mul X.val Y.val i j
    have hsub : (⟨(X * Y).val.piLpEntry i j, mem_matrixVNA_iff.mp (X * Y).property i j⟩ : N₁) =
        ∑ k : Fin m, f k :=
      Subtype.ext (hent.trans (map_sum N₁.toStarSubalgebra.subtype f Finset.univ).symm)
    change (φ ⟨(X * Y).val.piLpEntry i j, mem_matrixVNA_iff.mp (X * Y).property i j⟩).val = _
    rw [hsub, map_sum φ]
    refine (map_sum N₂.toStarSubalgebra.subtype (fun k : Fin m ↦ φ (f k)) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ congrArg Subtype.val (map_mul φ _ _)
  map_add' X Y := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
      ContinuousLinearMap.piLpEntry
        (ContinuousLinearMap.ofPiLpEntries _ + ContinuousLinearMap.ofPiLpEntries _) i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_add,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    have hsub : (⟨(X + Y).val.piLpEntry i j, mem_matrixVNA_iff.mp (X + Y).property i j⟩ : N₁) =
        ⟨X.val.piLpEntry i j, mem_matrixVNA_iff.mp X.property i j⟩ +
          ⟨Y.val.piLpEntry i j, mem_matrixVNA_iff.mp Y.property i j⟩ :=
      Subtype.ext (ContinuousLinearMap.piLpEntry_add X.val Y.val i j)
    change (φ ⟨(X + Y).val.piLpEntry i j, mem_matrixVNA_iff.mp (X + Y).property i j⟩).val = _
    rw [hsub, map_add φ]
    rfl
  map_smul' c X := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
      ContinuousLinearMap.piLpEntry (c • ContinuousLinearMap.ofPiLpEntries _) i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_smul,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    have hsub : (⟨(c • X).val.piLpEntry i j, mem_matrixVNA_iff.mp (c • X).property i j⟩ : N₁) =
        c • ⟨X.val.piLpEntry i j, mem_matrixVNA_iff.mp X.property i j⟩ :=
      Subtype.ext (ContinuousLinearMap.piLpEntry_smul c X.val i j)
    change (φ ⟨(c • X).val.piLpEntry i j, mem_matrixVNA_iff.mp (c • X).property i j⟩).val = _
    rw [hsub, map_smul φ]
    rfl
  map_star' X := Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change ContinuousLinearMap.piLpEntry (ContinuousLinearMap.ofPiLpEntries _) i j =
      ContinuousLinearMap.piLpEntry (star (ContinuousLinearMap.ofPiLpEntries _)) i j
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.piLpEntry_star,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    have hsub :
        (⟨(star X).val.piLpEntry i j, mem_matrixVNA_iff.mp (star X).property i j⟩ : N₁) =
          star ⟨X.val.piLpEntry j i, mem_matrixVNA_iff.mp X.property j i⟩ :=
      Subtype.ext (ContinuousLinearMap.piLpEntry_star X.val i j)
    change (φ ⟨(star X).val.piLpEntry i j, mem_matrixVNA_iff.mp (star X).property i j⟩).val = _
    rw [hsub, map_star φ]
    rfl

@[simp] theorem piLpEntry_matrixVNAStarAlgEquiv_apply (θ : N₁ ≃⋆ₐ[ℂ] N₂) (m : ℕ)
    (X : matrixVNA N₁ m) (i j : Fin m) :
    (matrixVNAStarAlgEquiv θ m X).val.piLpEntry i j =
      (θ ⟨X.val.piLpEntry i j, mem_matrixVNA_iff.mp X.property i j⟩).val :=
  ContinuousLinearMap.piLpEntry_ofPiLpEntries _ i j

@[simp] theorem matrixVNAStarAlgEquiv_symm (θ : N₁ ≃⋆ₐ[ℂ] N₂) (m : ℕ) :
    (matrixVNAStarAlgEquiv θ m).symm = matrixVNAStarAlgEquiv θ.symm m :=
  StarAlgEquiv.ext fun _ ↦ rfl

private lemma norm_ofPiLpEntries_map_lpEntry_le (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (m : ℕ) :
    ‖ContinuousLinearMap.ofPiLpEntries
        (fun i j : Fin m ↦ (θ ⟨lpEntry T.val i.val j.val, T.property i.val j.val⟩).val)‖ ≤
      ‖T.val‖ := by
  let X : matrixVNA N₁ m :=
    ⟨ContinuousLinearMap.ofPiLpEntries (fun i j : Fin m ↦ lpEntry T.val i.val j.val),
      mem_matrixVNA_iff.mpr fun i j ↦ by
        rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]; exact T.property i.val j.val⟩
  let φ := matrixVNAStarAlgEquiv θ m
  have hEq : (φ X).val =
      ContinuousLinearMap.ofPiLpEntries
        (fun i j : Fin m ↦ (θ ⟨lpEntry T.val i.val j.val, T.property i.val j.val⟩).val) :=
    ContinuousLinearMap.ext_piLpEntry fun i j ↦ by simp [φ, X]
  have hnorm : ‖φ X‖ = ‖X‖ :=
    NonUnitalStarAlgHom.norm_map φ.toStarAlgHom.toNonUnitalStarAlgHom φ.injective X
  calc ‖ContinuousLinearMap.ofPiLpEntries
          (fun i j : Fin m ↦ (θ ⟨lpEntry T.val i.val j.val, T.property i.val j.val⟩).val)‖
      = ‖φ X‖ := by rw [← hEq]; rfl
    _ = ‖X‖ := hnorm
    _ ≤ ‖T.val‖ := norm_ofPiLpEntries_lpEntry_le T.val m

private noncomputable def finsuppLpIncl {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : (ℕ →₀ K) →ₗ[ℂ] Hlp K :=
  Finsupp.lsum ℂ fun j : ℕ ↦ (lpIncl (K := K) j).toLinearMap

private lemma finsuppLpIncl_single {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j : ℕ) (x : K) : finsuppLpIncl (Finsupp.single j x) = lpIncl j x := by
  simp [finsuppLpIncl, Finsupp.lsum_single]

private lemma finsuppLpIncl_apply_coord {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (c : ℕ →₀ K) (k : ℕ) : finsuppLpIncl c k = c k := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single j x =>
    rw [finsuppLpIncl_single, lpIncl_apply, lp.single_apply, Pi.single_apply, Finsupp.single_apply]

private lemma denseRange_finsuppLpIncl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    DenseRange (finsuppLpIncl (K := K)) := by
  rw [denseRange_iff_closure_range]
  ext ξ
  simp only [Set.mem_univ, iff_true]
  refine mem_closure_of_tendsto (hasSum_lpIncl ξ).tendsto_sum_nat <|
    Eventually.of_forall fun m ↦ ?_
  refine ⟨∑ j ∈ Finset.range m, Finsupp.single j (ξ j), ?_⟩
  simp_rw [map_sum, finsuppLpIncl_single]

private noncomputable def finsuppMapCoord (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (i : ℕ) :
    (ℕ →₀ K₂) →ₗ[ℂ] K₂ :=
  Finsupp.lsum ℂ fun j : ℕ ↦ (θ ⟨lpEntry T.val i j, T.property i j⟩).val.toLinearMap

private lemma finsuppMapCoord_single (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (i j : ℕ) (x : K₂) :
    finsuppMapCoord θ T i (Finsupp.single j x) = (θ ⟨lpEntry T.val i j, T.property i j⟩).val x := by
  simp [finsuppMapCoord, Finsupp.lsum_single]

private lemma finsuppMapCoord_eq_sum_range (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁)
    (c : ℕ →₀ K₂) {M : ℕ} (hM : c.support ⊆ Finset.range M) (i : ℕ) :
    finsuppMapCoord θ T i c =
        ∑ j : Fin M, (θ ⟨lpEntry T.val i j.val, T.property i j.val⟩).val (c j.val) := by
  simp only [finsuppMapCoord, Finsupp.lsum_apply, ContinuousLinearMap.coe_coe]
  rw [Finsupp.sum_of_support_subset c hM _ (fun j _ ↦ map_zero _),
    ← Fin.sum_univ_eq_sum_range]

private lemma sum_norm_sq_finsuppMapCoord_le (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁)
    (c : ℕ →₀ K₂) (s : Finset ℕ) :
    ∑ i ∈ s, ‖finsuppMapCoord θ T i c‖ ^ (2 : ℝ) ≤ ‖T.val‖ ^ 2 * ‖finsuppLpIncl c‖ ^ 2 := by
  let M : ℕ := max (c.support.sup id + 1) (s.sup id + 1)
  have hcM : c.support ⊆ Finset.range M := fun j hj ↦ Finset.mem_range.mpr <|
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)).trans_le (le_max_left _ _)
  have hsM : s ⊆ Finset.range M := fun i hi ↦ Finset.mem_range.mpr <|
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le (le_max_right _ _)
  let A : Hn K₂ M →L[ℂ] Hn K₂ M :=
    ContinuousLinearMap.ofPiLpEntries
      (fun p q : Fin M ↦ (θ ⟨lpEntry T.val p.val q.val, T.property p.val q.val⟩).val)
  let v : Hn K₂ M := lpTruncProj M (finsuppLpIncl c)
  have hcoord (p : Fin M) : finsuppMapCoord θ T p.val c = A v p := by
    rw [finsuppMapCoord_eq_sum_range θ T c hcM p.val]
    simp only [A, v, ContinuousLinearMap.ofPiLpEntries_apply, lpTruncProj_apply,
      finsuppLpIncl_apply_coord]
  calc ∑ i ∈ s, ‖finsuppMapCoord θ T i c‖ ^ (2 : ℝ)
      ≤ ∑ i ∈ Finset.range M, ‖finsuppMapCoord θ T i c‖ ^ (2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsM fun _ _ _ ↦ by positivity
    _ = ∑ p : Fin M, ‖finsuppMapCoord θ T p.val c‖ ^ (2 : ℝ) :=
        (Fin.sum_univ_eq_sum_range (fun i ↦ ‖finsuppMapCoord θ T i c‖ ^ (2 : ℝ)) M).symm
    _ = ∑ p : Fin M, ‖A v p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hcoord p, Real.rpow_two]
    _ = ‖A v‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ (A v)).symm
    _ ≤ (‖A‖ * ‖v‖) ^ 2 := by gcongr; exact A.le_opNorm v
    _ ≤ (‖T.val‖ * ‖finsuppLpIncl c‖) ^ 2 := by
        gcongr
        · exact norm_ofPiLpEntries_map_lpEntry_le θ T M
        · exact norm_lpTruncProj_apply_le M (finsuppLpIncl c)
    _ = ‖T.val‖ ^ 2 * ‖finsuppLpIncl c‖ ^ 2 := mul_pow _ _ 2

private lemma memℓp_finsuppMapCoord (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (c : ℕ →₀ K₂) :
    Memℓp (fun i : ℕ ↦ finsuppMapCoord θ T i c) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine memℓp_gen' (C := ‖T.val‖ ^ 2 * ‖finsuppLpIncl c‖ ^ 2) fun s ↦ ?_
  simpa only [h2] using sum_norm_sq_finsuppMapCoord_le θ T c s

private noncomputable def finsuppMapLp (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) :
    (ℕ →₀ K₂) →ₗ[ℂ] Hlp K₂ where
  toFun c := ⟨fun i ↦ finsuppMapCoord θ T i c, memℓp_finsuppMapCoord θ T c⟩
  map_add' c₁ c₂ := by ext i; exact map_add (finsuppMapCoord θ T i) c₁ c₂
  map_smul' r c := by ext i; exact map_smul (finsuppMapCoord θ T i) r c

private lemma norm_finsuppMapLp_le (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (c : ℕ →₀ K₂) :
    ‖finsuppMapLp θ T c‖ ≤ ‖T.val‖ * ‖finsuppLpIncl c‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let η : Hlp K₂ := finsuppMapLp θ T c
  change ‖η‖ ≤ ‖T.val‖ * ‖finsuppLpIncl c‖
  have hη : HasSum (fun i : ℕ ↦ ‖η i‖ ^ (2 : ℝ)) (‖η‖ ^ (2 : ℝ)) := by
    simpa [h2] using lp.hasSum_norm h2pos η
  have hsq : ‖η‖ ^ 2 ≤ (‖T.val‖ * ‖finsuppLpIncl c‖) ^ 2 := by
    rw [← Real.rpow_two, mul_pow]
    exact le_of_tendsto hη.tendsto_sum_nat <|
      Eventually.of_forall fun m ↦ sum_norm_sq_finsuppMapCoord_le θ T c (Finset.range m)
  exact sq_le_sq₀ (norm_nonneg η) (mul_nonneg (norm_nonneg T.val) (norm_nonneg _)) |>.mp hsq

private noncomputable def mapLpMatrixOp (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) :
    Hlp K₂ →L[ℂ] Hlp K₂ :=
  (finsuppMapLp θ T).extendOfNorm finsuppLpIncl

private lemma lpEntry_mapLpMatrixOp (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (i j : ℕ) :
    lpEntry (mapLpMatrixOp θ T) i j = (θ ⟨lpEntry T.val i j, T.property i j⟩).val := by
  ext x
  rw [lpEntry_apply, ← finsuppLpIncl_single j x]
  have hext := (finsuppMapLp θ T).extendOfNorm_eq denseRange_finsuppLpIncl
    ⟨‖T.val‖, norm_finsuppMapLp_le θ T⟩ (Finsupp.single j x)
  change (mapLpMatrixOp θ T) (finsuppLpIncl (Finsupp.single j x)) i = _
  rw [show mapLpMatrixOp θ T = (finsuppMapLp θ T).extendOfNorm finsuppLpIncl from rfl, hext]
  exact finsuppMapCoord_single θ T i j x

private noncomputable def mapLpMatrix (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) : lpMatrixVNA N₂ :=
  ⟨mapLpMatrixOp θ T, fun i j ↦ by
    rw [lpEntry_mapLpMatrixOp]; exact (θ ⟨lpEntry T.val i j, T.property i j⟩).property⟩

@[simp] private lemma lpEntry_mapLpMatrix (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) (i j : ℕ) :
    lpEntry (mapLpMatrix θ T).val i j = (θ ⟨lpEntry T.val i j, T.property i j⟩).val :=
  lpEntry_mapLpMatrixOp θ T i j

private lemma mapLpMatrix_symm_apply (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) :
    mapLpMatrix θ.symm (mapLpMatrix θ T) = T :=
  Subtype.ext <| ext_lpEntry fun i j ↦ by
    rw [lpEntry_mapLpMatrix]
    have hsub : (⟨lpEntry (mapLpMatrix θ T).val i j, (mapLpMatrix θ T).property i j⟩ : N₂) =
        θ ⟨lpEntry T.val i j, T.property i j⟩ := Subtype.ext (lpEntry_mapLpMatrix θ T i j)
    rw [hsub, θ.symm_apply_apply]

private lemma mapLpMatrix_add (θ : N₁ ≃⋆ₐ[ℂ] N₂) (S T : lpMatrixVNA N₁) :
    mapLpMatrix θ (S + T) = mapLpMatrix θ S + mapLpMatrix θ T :=
  Subtype.ext <| ext_lpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change lpEntry (mapLpMatrix θ (S + T)).val i j = lpEntry ((mapLpMatrix θ S).val + _) i j
    rw [lpEntry_add, lpEntry_mapLpMatrix, lpEntry_mapLpMatrix, lpEntry_mapLpMatrix]
    have hsub : (⟨lpEntry (S + T).val i j, (S + T).property i j⟩ : N₁) =
        ⟨lpEntry S.val i j, S.property i j⟩ + ⟨lpEntry T.val i j, T.property i j⟩ :=
      Subtype.ext (lpEntry_add S.val T.val i j)
    change (φ ⟨lpEntry (S + T).val i j, (S + T).property i j⟩).val = _
    rw [hsub, map_add φ]; rfl

private lemma mapLpMatrix_smul (θ : N₁ ≃⋆ₐ[ℂ] N₂) (c : ℂ) (T : lpMatrixVNA N₁) :
    mapLpMatrix θ (c • T) = c • mapLpMatrix θ T :=
  Subtype.ext <| ext_lpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change lpEntry (mapLpMatrix θ (c • T)).val i j = lpEntry (c • (mapLpMatrix θ T).val) i j
    rw [lpEntry_smul, lpEntry_mapLpMatrix, lpEntry_mapLpMatrix]
    have hsub : (⟨lpEntry (c • T).val i j, (c • T).property i j⟩ : N₁) =
        c • ⟨lpEntry T.val i j, T.property i j⟩ := Subtype.ext (lpEntry_smul c T.val i j)
    change (φ ⟨lpEntry (c • T).val i j, (c • T).property i j⟩).val = _
    rw [hsub, map_smul φ]; rfl

private lemma mapLpMatrix_star (θ : N₁ ≃⋆ₐ[ℂ] N₂) (T : lpMatrixVNA N₁) :
    mapLpMatrix θ (star T) = star (mapLpMatrix θ T) :=
  Subtype.ext <| ext_lpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    change lpEntry (mapLpMatrix θ (star T)).val i j = lpEntry (star (mapLpMatrix θ T).val) i j
    rw [lpEntry_star, lpEntry_mapLpMatrix, lpEntry_mapLpMatrix]
    have hsub : (⟨lpEntry (star T).val i j, (star T).property i j⟩ : N₁) =
        star ⟨lpEntry T.val j i, T.property j i⟩ := Subtype.ext (lpEntry_star T.val i j)
    change (φ ⟨lpEntry (star T).val i j, (star T).property i j⟩).val = _
    rw [hsub, map_star φ]; rfl

private lemma vna_le_iff_isSelfAdjoint_re {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K} {X Y : N} :
    X ≤ Y ↔ IsSelfAdjoint (Y.val - X.val) ∧ ∀ x : K, 0 ≤ (⟪x, (Y.val - X.val) x⟫_ℂ).re := by
  rw [← Subtype.coe_le_coe, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  exact and_congr_right fun hsa ↦ forall_congr' fun x ↦ by
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) x x
    have hre : (⟪(Y.val - X.val) x, x⟫_ℂ).re = (⟪x, (Y.val - X.val) x⟫_ℂ).re := by
      simpa using congrArg Complex.re hsym
    change 0 ≤ (⟪(Y.val - X.val) x, x⟫_ℂ).re ↔ _
    rw [hre]

private lemma isLUB_of_monotone_wot_tendsto {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K}
    {A : ℕ → N} (h0 : 0 ≤ A 0) (hmono : Monotone A) {A_inf : N}
    (hsa : IsSelfAdjoint A_inf)
    (hwot : ∀ x : K, Tendsto (fun m ↦ ⟪x, (A m).val x⟫_ℂ) atTop (𝓝 ⟪x, A_inf.val x⟫_ℂ)) :
    IsLUB (Set.range A) A_inf := by
  have hsa_inf : IsSelfAdjoint A_inf.val := congrArg Subtype.val hsa
  have hA_nonneg (m : ℕ) : 0 ≤ A m := h0.trans (hmono (Nat.zero_le m))
  have hsa_A (m : ℕ) : IsSelfAdjoint (A m).val := by
    simpa using (vna_le_iff_isSelfAdjoint_re.mp (hA_nonneg m)).1
  have hre_tendsto (x : K) :
      Tendsto (fun m ↦ (⟪x, (A m).val x⟫_ℂ).re) atTop (𝓝 (⟪x, A_inf.val x⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hwot x)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    rw [vna_le_iff_isSelfAdjoint_re]
    refine ⟨hsa_inf.sub (hsa_A m), fun x ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, (⟪x, (A m).val x⟫_ℂ).re ≤ (⟪x, (A n).val x⟫_ℂ).re := by
      refine (eventually_ge_atTop m).mono fun n hmn ↦ ?_
      have hmn_re := (vna_le_iff_isSelfAdjoint_re.mp (hmono hmn)).2 x
      simpa [sub_apply, inner_sub_right] using hmn_re
    have hle : (⟪x, (A m).val x⟫_ℂ).re ≤ (⟪x, A_inf.val x⟫_ℂ).re :=
      ge_of_tendsto (hre_tendsto x) hev
    simpa [sub_apply, inner_sub_right] using sub_nonneg.mpr hle
  · intro B hB
    have hAB (m : ℕ) : A m ≤ B := hB ⟨m, rfl⟩
    have hsa_B : IsSelfAdjoint B.val := by
      have h0B : 0 ≤ B := (hA_nonneg 0).trans (hAB 0)
      simpa using (vna_le_iff_isSelfAdjoint_re.mp h0B).1
    rw [vna_le_iff_isSelfAdjoint_re]
    refine ⟨hsa_B.sub hsa_inf, fun x ↦ ?_⟩
    have hle : (⟪x, A_inf.val x⟫_ℂ).re ≤ (⟪x, B.val x⟫_ℂ).re :=
      le_of_tendsto (hre_tendsto x) <| Eventually.of_forall fun m ↦ by
        have hm_re := (vna_le_iff_isSelfAdjoint_re.mp (hAB m)).2 x
        simpa [sub_apply, inner_sub_right] using hm_re
    simpa [sub_apply, inner_sub_right] using sub_nonneg.mpr hle

private def starAlgEquivOrderIso (θ : N₁ ≃⋆ₐ[ℂ] N₂) : N₁ ≃o N₂ where
  toEquiv := θ.toEquiv
  map_rel_iff' {a b} := by
    let φ := θ.toNonUnitalStarAlgHom
    let ψ := θ.symm.toNonUnitalStarAlgHom
    change θ a ≤ θ b ↔ a ≤ b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← sub_nonneg] at h ⊢
      have hsub : θ b - θ a = φ (b - a) := (map_sub θ.toRingEquiv b a).symm
      rw [hsub, CStarAlgebra.nonneg_iff_eq_star_mul_self] at h
      obtain ⟨y, hy⟩ := h
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
      refine ⟨ψ y, ?_⟩
      calc b - a = ψ (φ (b - a)) := (θ.symm_apply_apply (b - a)).symm
        _ = ψ (star y * y) := by rw [hy]
        _ = star (ψ y) * ψ y := by rw [map_mul ψ, map_star ψ]
    · rw [← sub_nonneg] at h ⊢
      obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
      have hsub : θ b - θ a = φ (b - a) := (map_sub θ.toRingEquiv b a).symm
      rw [hsub, CStarAlgebra.nonneg_iff_eq_star_mul_self]
      exact ⟨φ x, by rw [hx, map_mul φ, map_star φ]⟩

private lemma isLUB_star_mul_self_lpEntry {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K}
    (C : lpMatrixVNA N) (j : ℕ) :
    IsLUB (Set.range fun m : ℕ ↦
      ∑ k ∈ Finset.range m,
        star (⟨lpEntry C.val k j, C.property k j⟩ : N) * ⟨lpEntry C.val k j, C.property k j⟩)
      ⟨lpEntry (star C.val * C.val) j j, (star C * C).property j j⟩ := by
  let c : ℕ → N := fun k ↦ ⟨lpEntry C.val k j, C.property k j⟩
  let A : ℕ → N := fun m ↦ ∑ k ∈ Finset.range m, star (c k) * c k
  refine isLUB_of_monotone_wot_tendsto (A := A) (by simp [A]) ?_ ?_ fun x ↦ ?_
  · exact monotone_nat_of_le_succ fun m ↦ by
      simp only [A, Finset.sum_range_succ, le_add_iff_nonneg_right]
      exact star_mul_self_nonneg (c m)
  · apply Subtype.ext
    change star (lpEntry (star C.val * C.val) j j) = lpEntry (star C.val * C.val) j j
    rw [← lpEntry_star, star_mul, star_star]
  · have hsum := (hasSum_inner_lpEntry_star_mul_self C.val j x).tendsto_sum_nat
    refine hsum.congr fun m ↦ ?_
    have hcoe : (A m).val = ∑ k ∈ Finset.range m, star (lpEntry C.val k j) * lpEntry C.val k j :=
      map_sum N.toStarSubalgebra.subtype (fun k ↦ star (c k) * c k) (Finset.range m)
    rw [hcoe, sum_apply, inner_sum]

private lemma map_lpEntry_star_mul_self (θ : N₁ ≃⋆ₐ[ℂ] N₂) (C : lpMatrixVNA N₁) (j : ℕ) :
    θ ⟨lpEntry (star C.val * C.val) j j, (star C * C).property j j⟩ =
      ⟨lpEntry (star (mapLpMatrix θ C).val * (mapLpMatrix θ C).val) j j,
        (star (mapLpMatrix θ C) * mapLpMatrix θ C).property j j⟩ := by
  let φ := θ.toNonUnitalStarAlgHom
  let c₁ : ℕ → N₁ := fun k ↦ ⟨lpEntry C.val k j, C.property k j⟩
  let A₁ : ℕ → N₁ := fun m ↦ ∑ k ∈ Finset.range m, star (c₁ k) * c₁ k
  let C' : lpMatrixVNA N₂ := mapLpMatrix θ C
  let c₂ : ℕ → N₂ := fun k ↦ ⟨lpEntry C'.val k j, C'.property k j⟩
  let A₂ : ℕ → N₂ := fun m ↦ ∑ k ∈ Finset.range m, star (c₂ k) * c₂ k
  have hLUB₁ := (starAlgEquivOrderIso θ).isLUB_image'.mpr (isLUB_star_mul_self_lpEntry C j)
  have hLUB₂ := isLUB_star_mul_self_lpEntry C' j
  have hc : ∀ k : ℕ, φ (c₁ k) = c₂ k := fun k ↦
    Subtype.ext (lpEntry_mapLpMatrix θ C k j).symm
  have hA : (starAlgEquivOrderIso θ '' Set.range A₁) = Set.range A₂ := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun m ↦ ?_)
    change φ (A₁ m) = A₂ m
    simp only [A₁, A₂, map_sum φ, map_mul φ, map_star φ, hc]
  rw [hA] at hLUB₁
  exact hLUB₁.unique hLUB₂

private lemma sum_fin4_neg_I_pow : (∑ r : Fin 4, (-Complex.I) ^ r.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-Complex.I) ^ k) 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [sq]; simp
  have h3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, h2]; simp
  rw [pow_zero, pow_one, h2, h3]
  ring

private lemma sum_fin4_neg_I_mul_I_pow :
    (∑ r : Fin 4, (-Complex.I) ^ r.val * Complex.I ^ r.val) = 4 := by
  have hterm (r : Fin 4) : (-Complex.I) ^ r.val * Complex.I ^ r.val = 1 := by
    rw [← mul_pow]
    have h1 : -Complex.I * Complex.I = 1 := by simp
    rw [h1, one_pow]
  simp [hterm]

private lemma sum_fin4_neg_I_sq_pow :
    (∑ r : Fin 4, (-Complex.I) ^ r.val * (-Complex.I) ^ r.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-Complex.I) ^ k * (-Complex.I) ^ k) 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [sq]; simp
  have h3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, h2]; simp
  rw [pow_zero, pow_one, h2, h3]
  have hI : -Complex.I * -Complex.I = -1 := by simp
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [hI, hI2]
  ring

private lemma polarization_lpEntry_mul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    (∑ r : Fin 4, (-Complex.I) ^ r.val •
      lpEntry (star (star S * lpMatrixUnit i 0 + (Complex.I ^ r.val) • (T * lpMatrixUnit j 0)) *
        (star S * lpMatrixUnit i 0 + (Complex.I ^ r.val) • (T * lpMatrixUnit j 0))) 0 0) =
      (4 : ℂ) • lpEntry (S * T) i j := by
  let U : Hlp K →L[ℂ] Hlp K := star S * lpMatrixUnit i 0
  let V : Hlp K →L[ℂ] Hlp K := T * lpMatrixUnit j 0
  have hstar_I (r : Fin 4) : star (Complex.I ^ r.val) = (-Complex.I) ^ r.val := by
    rw [star_pow, Complex.star_def, Complex.conj_I]
  have hexpand (r : Fin 4) :
      (-Complex.I) ^ r.val •
        lpEntry (star (U + (Complex.I ^ r.val) • V) * (U + (Complex.I ^ r.val) • V)) 0 0 =
        (-Complex.I) ^ r.val • lpEntry (star U * U) 0 0 +
          ((-Complex.I) ^ r.val * Complex.I ^ r.val) • lpEntry (star U * V) 0 0 +
          ((-Complex.I) ^ r.val * (-Complex.I) ^ r.val) • lpEntry (star V * U) 0 0 +
          ((-Complex.I) ^ r.val * ((-Complex.I) ^ r.val * Complex.I ^ r.val)) •
            lpEntry (star V * V) 0 0 := by
    rw [star_add, star_smul, hstar_I r, add_mul, mul_add, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, lpEntry_add, lpEntry_add,
      lpEntry_add, lpEntry_smul, lpEntry_smul, lpEntry_smul, smul_add, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul]
    abel
  have hsum_eq :
      (∑ r : Fin 4, (-Complex.I) ^ r.val •
        lpEntry (star (U + (Complex.I ^ r.val) • V) * (U + (Complex.I ^ r.val) • V)) 0 0) =
      (∑ r : Fin 4, (-Complex.I) ^ r.val) • lpEntry (star U * U) 0 0 +
        (∑ r : Fin 4, (-Complex.I) ^ r.val * Complex.I ^ r.val) • lpEntry (star U * V) 0 0 +
        (∑ r : Fin 4, (-Complex.I) ^ r.val * (-Complex.I) ^ r.val) • lpEntry (star V * U) 0 0 +
        (∑ r : Fin 4, (-Complex.I) ^ r.val * ((-Complex.I) ^ r.val * Complex.I ^ r.val)) •
          lpEntry (star V * V) 0 0 := by
    calc _ = ∑ r : Fin 4,
            ((-Complex.I) ^ r.val • lpEntry (star U * U) 0 0 +
              ((-Complex.I) ^ r.val * Complex.I ^ r.val) • lpEntry (star U * V) 0 0 +
              ((-Complex.I) ^ r.val * (-Complex.I) ^ r.val) • lpEntry (star V * U) 0 0 +
              ((-Complex.I) ^ r.val * ((-Complex.I) ^ r.val * Complex.I ^ r.val)) •
                lpEntry (star V * V) 0 0) := Finset.sum_congr rfl fun r _ ↦ hexpand r
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul]
  change (∑ r : Fin 4, (-Complex.I) ^ r.val •
    lpEntry (star (U + (Complex.I ^ r.val) • V) * (U + (Complex.I ^ r.val) • V)) 0 0) = _
  rw [hsum_eq]
  have h4 : (∑ r : Fin 4, (-Complex.I) ^ r.val * ((-Complex.I) ^ r.val * Complex.I ^ r.val)) =
      0 := by
    have h1 (r : Fin 4) : (-Complex.I) ^ r.val * Complex.I ^ r.val = 1 := by
      rw [← mul_pow]; simp
    simp_rw [h1, mul_one]
    exact sum_fin4_neg_I_pow
  rw [sum_fin4_neg_I_pow, sum_fin4_neg_I_mul_I_pow, sum_fin4_neg_I_sq_pow, h4,
    zero_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero]
  have hUV : lpEntry (star U * V) 0 0 = lpEntry (S * T) i j := by
    have hU : star U = lpMatrixUnit 0 i * S := by
      simp only [U, star_mul, lpMatrixUnit_star, star_star]
    rw [hU]
    change lpEntry ((lpMatrixUnit 0 i * S) * (T * lpMatrixUnit j 0)) 0 0 = _
    rw [← mul_assoc, lpEntry_mul_lpMatrixUnit, ite_eq_left rfl, mul_assoc,
      lpEntry_lpMatrixUnit_mul, ite_eq_left rfl]
  rw [hUV]

private lemma mapLpMatrix_polarTerm (θ : N₁ ≃⋆ₐ[ℂ] N₂) (S T : lpMatrixVNA N₁)
    (i j : ℕ) (r : Fin 4) :
    mapLpMatrix θ (star S * ⟨lpMatrixUnit i 0, lpMatrixUnit_mem_lpMatrixVNA N₁ i 0⟩ +
      (Complex.I ^ r.val) • (T * ⟨lpMatrixUnit j 0, lpMatrixUnit_mem_lpMatrixVNA N₁ j 0⟩)) =
      star (mapLpMatrix θ S) * ⟨lpMatrixUnit i 0, lpMatrixUnit_mem_lpMatrixVNA N₂ i 0⟩ +
        (Complex.I ^ r.val) •
          (mapLpMatrix θ T * ⟨lpMatrixUnit j 0, lpMatrixUnit_mem_lpMatrixVNA N₂ j 0⟩) := by
  let E₁ (p q : ℕ) : lpMatrixVNA N₁ := ⟨lpMatrixUnit p q, lpMatrixUnit_mem_lpMatrixVNA N₁ p q⟩
  rw [mapLpMatrix_add, mapLpMatrix_smul]
  congr 1
  · refine Subtype.ext <| ext_lpEntry fun k b ↦ ?_
    rw [lpEntry_mapLpMatrix]
    by_cases hb : b = 0
    · subst hb
      have h1 : (⟨lpEntry (star S * E₁ i 0).val k 0, (star S * E₁ i 0).property k 0⟩ : N₁) =
          star ⟨lpEntry S.val i k, S.property i k⟩ := Subtype.ext <| by
        change lpEntry (star S.val * lpMatrixUnit i 0) k 0 = star (lpEntry S.val i k)
        rw [lpEntry_mul_lpMatrixUnit, ite_eq_left rfl, lpEntry_star]
      let φ := θ.toNonUnitalStarAlgHom
      change (φ ⟨lpEntry (star S * E₁ i 0).val k 0, (star S * E₁ i 0).property k 0⟩).val =
        lpEntry (star (mapLpMatrix θ S).val * lpMatrixUnit i 0) k 0
      rw [h1, map_star φ, lpEntry_mul_lpMatrixUnit, ite_eq_left rfl, lpEntry_star]
      exact congrArg star (lpEntry_mapLpMatrix θ S i k).symm
    · have h1 : (⟨lpEntry (star S * E₁ i 0).val k b, (star S * E₁ i 0).property k b⟩ : N₁) = 0 :=
        Subtype.ext <| by
          change lpEntry (star S.val * lpMatrixUnit i 0) k b = 0
          rw [lpEntry_mul_lpMatrixUnit, ite_eq_right hb]
      rw [h1, map_zero θ]
      change (0 : K₂ →L[ℂ] K₂) = lpEntry (star (mapLpMatrix θ S).val * lpMatrixUnit i 0) k b
      rw [lpEntry_mul_lpMatrixUnit, ite_eq_right hb]
  · congr 1
    refine Subtype.ext <| ext_lpEntry fun k b ↦ ?_
    rw [lpEntry_mapLpMatrix]
    by_cases hb : b = 0
    · subst hb
      have h1 : (⟨lpEntry (T * E₁ j 0).val k 0, (T * E₁ j 0).property k 0⟩ : N₁) =
          ⟨lpEntry T.val k j, T.property k j⟩ := Subtype.ext <| by
        change lpEntry (T.val * lpMatrixUnit j 0) k 0 = lpEntry T.val k j
        rw [lpEntry_mul_lpMatrixUnit, ite_eq_left rfl]
      rw [h1]
      change (θ ⟨lpEntry T.val k j, T.property k j⟩).val =
        lpEntry ((mapLpMatrix θ T).val * lpMatrixUnit j 0) k 0
      rw [lpEntry_mul_lpMatrixUnit, ite_eq_left rfl, lpEntry_mapLpMatrix]
    · have h1 : (⟨lpEntry (T * E₁ j 0).val k b, (T * E₁ j 0).property k b⟩ : N₁) = 0 :=
        Subtype.ext <| by
          change lpEntry (T.val * lpMatrixUnit j 0) k b = 0
          rw [lpEntry_mul_lpMatrixUnit, ite_eq_right hb]
      rw [h1, map_zero θ]
      change (0 : K₂ →L[ℂ] K₂) = lpEntry ((mapLpMatrix θ T).val * lpMatrixUnit j 0) k b
      rw [lpEntry_mul_lpMatrixUnit, ite_eq_right hb]

private lemma mapLpMatrix_mul (θ : N₁ ≃⋆ₐ[ℂ] N₂) (S T : lpMatrixVNA N₁) :
    mapLpMatrix θ (S * T) = mapLpMatrix θ S * mapLpMatrix θ T :=
  Subtype.ext <| ext_lpEntry fun i j ↦ by
    let φ := θ.toNonUnitalStarAlgHom
    let S' := mapLpMatrix θ S
    let T' := mapLpMatrix θ T
    let C : Fin 4 → lpMatrixVNA N₁ := fun r ↦
      star S * ⟨lpMatrixUnit i 0, lpMatrixUnit_mem_lpMatrixVNA N₁ i 0⟩ +
        (Complex.I ^ r.val) • (T * ⟨lpMatrixUnit j 0, lpMatrixUnit_mem_lpMatrixVNA N₁ j 0⟩)
    let C' : Fin 4 → lpMatrixVNA N₂ := fun r ↦
      star S' * ⟨lpMatrixUnit i 0, lpMatrixUnit_mem_lpMatrixVNA N₂ i 0⟩ +
        (Complex.I ^ r.val) • (T' * ⟨lpMatrixUnit j 0, lpMatrixUnit_mem_lpMatrixVNA N₂ j 0⟩)
    have hCC' (r : Fin 4) : mapLpMatrix θ (C r) = C' r :=
      mapLpMatrix_polarTerm θ S T i j r
    let d₁ : Fin 4 → N₁ :=
        fun r ↦ ⟨lpEntry (star (C r).val * (C r).val) 0 0, (star (C r) * C r).property 0 0⟩
    let d₂ : Fin 4 → N₂ := fun r ↦
      ⟨lpEntry (star (C' r).val * (C' r).val) 0 0, (star (C' r) * C' r).property 0 0⟩
    have hd (r : Fin 4) : φ (d₁ r) = d₂ r := by
      change θ (d₁ r) = d₂ r
      rw [map_lpEntry_star_mul_self θ (C r) 0]
      apply Subtype.ext
      change lpEntry (star (mapLpMatrix θ (C r)).val * (mapLpMatrix θ (C r)).val) 0 0 =
        lpEntry (star (C' r).val * (C' r).val) 0 0
      rw [hCC' r]
    have hpol₁ : ∑ r : Fin 4, (-Complex.I) ^ r.val • d₁ r =
        (4 : ℂ) • ⟨lpEntry (S * T).val i j, (S * T).property i j⟩ :=
      Subtype.ext <| (map_sum N₁.toStarSubalgebra.subtype
        (fun r : Fin 4 ↦ (-Complex.I) ^ r.val • d₁ r) Finset.univ).trans <|
        polarization_lpEntry_mul S.val T.val i j
    have hpol₂ : ∑ r : Fin 4, (-Complex.I) ^ r.val • d₂ r =
        (4 : ℂ) • ⟨lpEntry (S' * T').val i j, (S' * T').property i j⟩ :=
      Subtype.ext <| (map_sum N₂.toStarSubalgebra.subtype
        (fun r : Fin 4 ↦ (-Complex.I) ^ r.val • d₂ r) Finset.univ).trans <|
        polarization_lpEntry_mul S'.val T'.val i j
    have h4eq : (4 : ℂ) • φ ⟨lpEntry (S * T).val i j, (S * T).property i j⟩ =
        (4 : ℂ) • ⟨lpEntry (S' * T').val i j, (S' * T').property i j⟩ := by
      rw [← map_smul φ, ← hpol₁, map_sum φ]
      simp_rw [map_smul φ, hd]
      exact hpol₂
    have heq : φ ⟨lpEntry (S * T).val i j, (S * T).property i j⟩ =
        ⟨lpEntry (S' * T').val i j, (S' * T').property i j⟩ := by
      have h4ne : (4 : ℂ) ≠ 0 := by norm_num
      simpa [inv_smul_smul₀ h4ne] using congrArg ((4 : ℂ)⁻¹ • ·) h4eq
    rw [lpEntry_mapLpMatrix]
    exact congrArg Subtype.val heq

/-- Countably infinite matrix amplification `⋆`-isomorphism
$M_\infty(N_1) \simeq_{\star} M_\infty(N_2)$ induced entrywise by an abstract `⋆`-algebra
isomorphism `θ : N₁ ≃⋆ₐ[ℂ] N₂` between concrete von Neumann algebras on arbitrary complex Hilbert
spaces. -/
@[no_expose] noncomputable def lpMatrixVNAStarAlgEquiv (θ : N₁ ≃⋆ₐ[ℂ] N₂) :
    lpMatrixVNA N₁ ≃⋆ₐ[ℂ] lpMatrixVNA N₂ where
  toFun := mapLpMatrix θ
  invFun := mapLpMatrix θ.symm
  left_inv := mapLpMatrix_symm_apply θ
  right_inv T := by simpa using mapLpMatrix_symm_apply θ.symm T
  map_mul' := mapLpMatrix_mul θ
  map_add' := mapLpMatrix_add θ
  map_smul' := mapLpMatrix_smul θ
  map_star' := mapLpMatrix_star θ

@[simp] theorem lpEntry_lpMatrixVNAStarAlgEquiv_apply (θ : N₁ ≃⋆ₐ[ℂ] N₂)
    (T : lpMatrixVNA N₁) (i j : ℕ) :
    lpEntry (lpMatrixVNAStarAlgEquiv θ T).val i j = (θ ⟨lpEntry T.val i j, T.property i j⟩).val :=
  lpEntry_mapLpMatrix θ T i j

@[simp] theorem lpMatrixVNAStarAlgEquiv_symm (θ : N₁ ≃⋆ₐ[ℂ] N₂) :
    (lpMatrixVNAStarAlgEquiv θ).symm = lpMatrixVNAStarAlgEquiv θ.symm :=
  StarAlgEquiv.ext fun _ ↦ rfl

/-- Any `⋆`-algebra isomorphism `θ : N₁ ≃⋆ₐ[ℂ] N₂` between concrete von Neumann algebras induces a
`⋆`-algebra isomorphism between their countably infinite matrix amplifications
`lpMatrixVNA N₁` and `lpMatrixVNA N₂`. -/
theorem lpMatrixVNA_starAlgEquiv (θ : N₁ ≃⋆ₐ[ℂ] N₂) :
    Nonempty (lpMatrixVNA N₁ ≃⋆ₐ[ℂ] lpMatrixVNA N₂) :=
  ⟨lpMatrixVNAStarAlgEquiv θ⟩

/-- Composition functoriality of `matrixVNAStarAlgEquiv`. -/
theorem matrixVNAStarAlgEquiv_trans
    {K₃ : Type*} [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
    {N₃ : VonNeumannAlgebra K₃}
    (θ₁₂ : N₁ ≃⋆ₐ[ℂ] N₂) (θ₂₃ : N₂ ≃⋆ₐ[ℂ] N₃) (m : ℕ) :
    (matrixVNAStarAlgEquiv θ₁₂ m).trans (matrixVNAStarAlgEquiv θ₂₃ m) =
      matrixVNAStarAlgEquiv (θ₁₂.trans θ₂₃) m := by
  ext1 X
  refine Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
  simp only [StarAlgEquiv.trans_apply, piLpEntry_matrixVNAStarAlgEquiv_apply, Subtype.coe_eta]

/-- Composition functoriality of `lpMatrixVNAStarAlgEquiv`. -/
theorem lpMatrixVNAStarAlgEquiv_trans
    {K₃ : Type*} [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
    {N₃ : VonNeumannAlgebra K₃}
    (θ₁₂ : N₁ ≃⋆ₐ[ℂ] N₂) (θ₂₃ : N₂ ≃⋆ₐ[ℂ] N₃) :
    (lpMatrixVNAStarAlgEquiv θ₁₂).trans (lpMatrixVNAStarAlgEquiv θ₂₃) =
      lpMatrixVNAStarAlgEquiv (θ₁₂.trans θ₂₃) := by
  ext1 T
  refine Subtype.ext <| ext_lpEntry fun i j ↦ ?_
  simp only [StarAlgEquiv.trans_apply, lpEntry_lpMatrixVNAStarAlgEquiv_apply, Subtype.coe_eta]

end MatrixFunctoriality

@[simp] theorem matrixVNAStarAlgEquiv_refl
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (m : ℕ) :
    matrixVNAStarAlgEquiv (StarAlgEquiv.refl ℂ N) m = StarAlgEquiv.refl ℂ (matrixVNA N m) := by
  ext1 X
  exact Subtype.ext <| ContinuousLinearMap.ext_piLpEntry fun i j ↦ by simp

@[simp] theorem lpMatrixVNAStarAlgEquiv_refl
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) :
    lpMatrixVNAStarAlgEquiv (StarAlgEquiv.refl ℂ N) = StarAlgEquiv.refl ℂ (lpMatrixVNA N) := by
  ext1 T
  exact Subtype.ext <| ext_lpEntry fun i j ↦ by simp

/-- Non-vacuity witness on $\mathbb{C}^2$: `lpMatrixVNAStarAlgEquiv` lifts a `⋆`-isomorphism on the
nontrivial matrix algebra `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` while mapping distinct
matrix units to distinct operators in `lpMatrixVNA ⊤`. -/
theorem exists_ne_lpMatrixVNAStarAlgEquiv_top_fin_two :
    let N := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    let Φ := lpMatrixVNAStarAlgEquiv (StarAlgEquiv.refl ℂ N)
    ∃ T₁ T₂ : lpMatrixVNA N, T₁ ≠ T₂ ∧ Φ T₁ ≠ Φ T₂ := by
  intro N Φ
  refine ⟨⟨lpMatrixUnit 0 1, lpMatrixUnit_mem_lpMatrixVNA N 0 1⟩, 0, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun S : lpMatrixVNA N ↦
      lpEntry S.val 0 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) h
    simp [lpEntry_lpMatrixUnit, EuclideanSpace.single] at h01
  · intro h
    exact (Φ.injective h) |> fun h' ↦ by
      have h01 := congrArg (fun S : lpMatrixVNA N ↦
        lpEntry S.val 0 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) h'
      simp [lpEntry_lpMatrixUnit, EuclideanSpace.single] at h01

end VonNeumannAlgebra
