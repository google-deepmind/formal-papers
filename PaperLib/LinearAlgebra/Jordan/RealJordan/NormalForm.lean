module

public import PaperLib.LinearAlgebra.Jordan.RealJordan.Blocks
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.RealExistence

/-!
# Real Jordan Normal Form and Invariant Spectral Block Projections

Existence of the real Jordan normal form for arbitrary real square matrices over `ℝ`, determinant
modulus consequences, invariant spectral block projections onto the expansive, unimodular, and
contractive block subspaces, and asymptotic decay along negative powers on the expansive subspace.

## Main definitions

* `PaperLib.Matrix.realBlockFilterProj`, `PaperLib.Matrix.realBlockExpansiveProj`,
  `PaperLib.Matrix.realBlockUnimodularProj`, `PaperLib.Matrix.realBlockContractiveProj`.

## Main results

* `PaperLib.Matrix.exists_realJordanForm`, `PaperLib.Matrix.exists_realJordanForm_gl`,
  `PaperLib.Matrix.realBlockDiag_modulus_pos_of_det_ne_zero`,
  `PaperLib.Matrix.exists_modulus_ge_one_of_one_le_abs_det`.
* `PaperLib.Matrix.realBlockExpansiveProj_add_unimodularProj_add_contractiveProj`,
  `PaperLib.Matrix.tendsto_norm_realBlockExpansiveProj_inv_pow`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2012),
  doi:10.1017/cbo9781139020411.
* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer (2001), doi:10.1007/978-1-4613-0003-8.
* M. W. Hirsch, S. Smale, and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press (2013), doi:10.1016/c2009-0-61160-0.
* Edita Pelantová, Tomáš Vávra, *On positional representation of integer vectors*,
  arXiv:2103.02599 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Real Jordan normal form existence and determinant-modulus corollaries -/

section RealJordanExistence

/-- Every real `m × m` matrix `M` is conjugate over `ℝ` to a block-diagonal real Jordan matrix
`Matrix.realBlockDiag blocks` built from well-formed `RealJordanBlockSpec` blocks whose dimensions
sum to `m`. -/
theorem exists_realJordanForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
      (hdim : ∑ k : Fin s, (blocks k).dim = m)
      (P : Matrix (Fin m) (Fin m) ℝ),
      (∀ k, (blocks k).IsWellFormed) ∧
        P.det ≠ 0 ∧
        P * M * P⁻¹ = Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
  obtain ⟨p_r, p_c, r, lam, s, α, β, hsum, hr, hs, hβ, hsim⟩ :=
    Matrix.exists_isSimilar_realJordanNormalMatrix M
  let rawBlock : Fin p_r ⊕ Fin p_c → RealJordanBlockSpec :=
    Sum.elim (fun i ↦ RealJordanBlockSpec.real (lam i) (r i))
      (fun j ↦ RealJordanBlockSpec.complex (α j) (-β j) (s j))
  let blocks : Fin (p_r + p_c) → RealJordanBlockSpec :=
    fun k ↦ rawBlock (finSumFinEquiv.symm k)
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
    rcases x with i | j
    · change (rawBlock (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))).IsWellFormed
      rw [finSumFinEquiv.symm_apply_apply]
      change (RealJordanBlockSpec.real (lam i) (r i)).IsWellFormed
      rw [RealJordanBlockSpec.isWellFormed_real_iff]
      exact hr i
    · change (rawBlock (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))).IsWellFormed
      rw [finSumFinEquiv.symm_apply_apply]
      change (RealJordanBlockSpec.complex (α j) (-β j) (s j)).IsWellFormed
      rw [RealJordanBlockSpec.isWellFormed_complex_iff]
      exact ⟨hs j, neg_ne_zero.mpr (hβ j).ne'⟩
  have hdim : ∑ k : Fin (p_r + p_c), (blocks k).dim = m := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simpa [blocks, rawBlock] using hsum
  have hr_blk (i : Fin p_r) : r i = (blocks (finSumFinEquiv (Sum.inl i))).dim := by
    simp [blocks, rawBlock]
  have hs_blk (j : Fin p_c) : 2 * s j = (blocks (finSumFinEquiv (Sum.inr j))).dim := by
    simp [blocks, rawBlock]
  have hraw_blk (x : Fin p_r ⊕ Fin p_c) :
      (rawBlock x).dim = (blocks (finSumFinEquiv x)).dim := by
    simp [blocks]
  have hblk_r (i : Fin p_r) (a b : Fin (r i)) :
      (blocks (finSumFinEquiv (Sum.inl i))).matrix (finCongr (hr_blk i) a)
          (finCongr (hr_blk i) b) =
        Matrix.upperJordanBlock (r i) (lam i) a b := by
    have h : ∀ (spec : RealJordanBlockSpec)
        (_hs : spec = RealJordanBlockSpec.real (lam i) (r i)) (hd : r i = spec.dim),
        spec.matrix (finCongr hd a) (finCongr hd b) =
          Matrix.upperJordanBlock (r i) (lam i) a b := by
      rintro _ rfl _
      rw [RealJordanBlockSpec.matrix_real, realJordanBlockOne_eq_upperJordanBlock]
      rfl
    exact h _ (by simp [blocks, rawBlock]) (hr_blk i)
  have hblk_c (j : Fin p_c) (a b : Fin (2 * s j)) :
      (blocks (finSumFinEquiv (Sum.inr j))).matrix (finCongr (hs_blk j) a)
          (finCongr (hs_blk j) b) =
        Matrix.complexRealJordanBlock (s j) (α j) (β j) a b := by
    have h : ∀ (spec : RealJordanBlockSpec)
        (_hs : spec = RealJordanBlockSpec.complex (α j) (-β j) (s j))
        (hd : 2 * s j = spec.dim),
        spec.matrix (finCongr hd a) (finCongr hd b) =
          Matrix.complexRealJordanBlock (s j) (α j) (β j) a b := by
      rintro _ rfl _
      rw [RealJordanBlockSpec.matrix_complex, realJordanBlockTwo_eq_complexRealJordanBlock,
        neg_neg]
      rfl
    exact h _ (by simp [blocks, rawBlock]) (hs_blk j)
  let BlkIdx := (Σ i : Fin p_r, Fin (r i)) ⊕ (Σ j : Fin p_c, Fin (2 * s j))
  let σ₁ : BlkIdx ≃ Fin m :=
    (Equiv.sumCongr finSigmaFinEquiv finSigmaFinEquiv).trans (finSumFinEquiv.trans (finCongr hsum))
  let σ₂ : (Σ k : Fin (p_r + p_c), Fin (blocks k).dim) ≃ Fin m :=
    finSigmaFinEquiv.trans (finCongr hdim)
  let e1 : BlkIdx ≃ Σ x : Fin p_r ⊕ Fin p_c, Fin (rawBlock x).dim :=
    { toFun := Sum.elim (fun p ↦ ⟨Sum.inl p.1, p.2⟩) (fun p ↦ ⟨Sum.inr p.1, p.2⟩)
      invFun := fun ⟨x, c⟩ ↦ match x with
        | Sum.inl i => Sum.inl ⟨i, c⟩
        | Sum.inr j => Sum.inr ⟨j, c⟩
      left_inv := by rintro (⟨i, a⟩ | ⟨j, b⟩) <;> rfl
      right_inv := by rintro ⟨i | j, c⟩ <;> rfl }
  let τ : BlkIdx ≃ (Σ k : Fin (p_r + p_c), Fin (blocks k).dim) :=
    e1.trans (Equiv.sigmaCongr finSumFinEquiv fun x ↦ finCongr (hraw_blk x))
  let e : Fin m ≃ Fin m := σ₁.symm.trans (τ.trans σ₂)
  have he_symm (p : BlkIdx) : e.symm (σ₂ (τ p)) = σ₁ p := by
    simp [e]
  have hre :
      (Matrix.realJordanNormalMatrix r lam s α β hsum).reindex e e =
        Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
    ext x y
    obtain ⟨u, rfl⟩ := σ₂.surjective x
    obtain ⟨v, rfl⟩ := σ₂.surjective y
    obtain ⟨p, rfl⟩ := τ.surjective u
    obtain ⟨q, rfl⟩ := τ.surjective v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, he_symm p, he_symm q,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases p with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases q with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
    · change Matrix.realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inl (finSigmaFinEquiv ⟨i₁, a₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inl (finSigmaFinEquiv ⟨i₂, a₂⟩)))) =
        realBlockDiag blocks
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inl i₁), finCongr (hr_blk i₁) a₁⟩)
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inl i₂), finCongr (hr_blk i₂) a₂⟩)
      rw [Matrix.realJordanNormalMatrix_apply_real]
      change Matrix.jordanNormalMatrix r lam rfl
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, a₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₂, a₂⟩)) = _
      by_cases hi : i₁ = i₂
      · subst hi
        rw [Matrix.jordanNormalMatrix_apply_same, realBlockDiag_apply_equiv_self, hblk_r]
      · have hne : (finSumFinEquiv (Sum.inl i₁ : Fin p_r ⊕ Fin p_c)) ≠
            finSumFinEquiv (Sum.inl i₂ : Fin p_r ⊕ Fin p_c) := by
          intro h; exact hi (Sum.inl.inj (finSumFinEquiv.injective h))
        rw [Matrix.jordanNormalMatrix_apply_ne r lam rfl hi,
          realBlockDiag_apply_equiv_ne blocks hne]
    · change Matrix.realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inl (finSigmaFinEquiv ⟨i₁, a₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₂, b₂⟩)))) =
        realBlockDiag blocks
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inl i₁), finCongr (hr_blk i₁) a₁⟩)
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inr j₂), finCongr (hs_blk j₂) b₂⟩)
      have hne : (finSumFinEquiv (Sum.inl i₁ : Fin p_r ⊕ Fin p_c)) ≠
          finSumFinEquiv (Sum.inr j₂ : Fin p_r ⊕ Fin p_c) := by
        intro h; exact absurd (finSumFinEquiv.injective h) (by simp)
      rw [Matrix.realJordanNormalMatrix_apply_real_complex,
        realBlockDiag_apply_equiv_ne blocks hne]
    · change Matrix.realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₁, b₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inl (finSigmaFinEquiv ⟨i₂, a₂⟩)))) =
        realBlockDiag blocks
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inr j₁), finCongr (hs_blk j₁) b₁⟩)
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inl i₂), finCongr (hr_blk i₂) a₂⟩)
      have hne : (finSumFinEquiv (Sum.inr j₁ : Fin p_r ⊕ Fin p_c)) ≠
          finSumFinEquiv (Sum.inl i₂ : Fin p_r ⊕ Fin p_c) := by
        intro h; exact absurd (finSumFinEquiv.injective h) (by simp)
      rw [Matrix.realJordanNormalMatrix_apply_complex_real,
        realBlockDiag_apply_equiv_ne blocks hne]
    · change Matrix.realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₁, b₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₂, b₂⟩)))) =
        realBlockDiag blocks
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inr j₁), finCongr (hs_blk j₁) b₁⟩)
          (finSigmaFinEquiv ⟨finSumFinEquiv (Sum.inr j₂), finCongr (hs_blk j₂) b₂⟩)
      rw [Matrix.realJordanNormalMatrix_apply_complex]
      change Matrix.sigmaBlockDiag (fun j ↦ 2 * s j) rfl
          (fun j ↦ Matrix.complexRealJordanBlock (s j) (α j) (β j))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, b₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₂, b₂⟩)) = _
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.sigmaBlockDiag_apply_same, realBlockDiag_apply_equiv_self, hblk_c]
      · have hne : (finSumFinEquiv (Sum.inr j₁ : Fin p_r ⊕ Fin p_c)) ≠
            finSumFinEquiv (Sum.inr j₂ : Fin p_r ⊕ Fin p_c) := by
          intro h; exact hj (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [Matrix.sigmaBlockDiag_apply_ne _ rfl _ hj,
          realBlockDiag_apply_equiv_ne blocks hne]
  have hsim_diag :
      Matrix.IsSimilar M (Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks)) :=
    hsim.trans (hre ▸ Matrix.IsSimilar.reindex e _)
  obtain ⟨P, hP⟩ := hsim_diag
  have hdet : P.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have hinv : P.inv = P.val⁻¹ := (Matrix.inv_eq_right_inv P.val_inv).symm
  exact ⟨p_r + p_c, blocks, hdim, P.val, hwf, hdet, by rw [← hinv]; exact hP⟩

/-- `GL (Fin m) ℝ` form of real Jordan normal form existence. -/
theorem exists_realJordanForm_gl {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
      (hdim : ∑ k : Fin s, (blocks k).dim = m) (P : GL (Fin m) ℝ),
      (∀ k, (blocks k).IsWellFormed) ∧
        P.val * M * (P⁻¹ : GL (Fin m) ℝ).val =
          Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
  obtain ⟨s, blocks, hdim, P, hwf, hdet, hconj⟩ := exists_realJordanForm M
  let Pgl : GL (Fin m) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero P hdet
  have hinv : (Pgl⁻¹ : GL (Fin m) ℝ).val = P⁻¹ :=
    (Matrix.inv_eq_right_inv (show P * (Pgl⁻¹ : GL (Fin m) ℝ).val = 1 by
      exact_mod_cast Units.mul_inv Pgl)).symm
  exact ⟨s, blocks, hdim, Pgl, hwf, by rw [hinv]; exact hconj⟩

/-- Every well-formed block in an invertible `Matrix.realBlockDiag blocks` has positive modulus. -/
theorem realBlockDiag_modulus_pos_of_det_ne_zero {s : ℕ} {blocks : Fin s → RealJordanBlockSpec}
    (hwf : ∀ k, (blocks k).IsWellFormed) (hdet : (realBlockDiag blocks).det ≠ 0) (k : Fin s) :
    0 < (blocks k).modulus := by
  have hunit : IsUnit (realBlockDiag blocks) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ((isUnit_realJordanBlockSpec_matrix_iff (blocks k)).mp
    ((isUnit_realBlockDiag_iff blocks).mp hunit k)).resolve_left (hwf k).dim_pos.ne'

/-- If `s > 0`, every block is well-formed, and `|(realBlockDiag blocks).det| ≥ 1`, then at least
one block has spectral modulus `≥ 1`. -/
theorem exists_modulus_ge_one_of_one_le_abs_det {s : ℕ} {blocks : Fin s → RealJordanBlockSpec}
    (hwf : ∀ k, (blocks k).IsWellFormed) (hs : 0 < s) (hdet : 1 ≤ |(realBlockDiag blocks).det|) :
    ∃ k : Fin s, 1 ≤ (blocks k).modulus := by
  by_contra h; push Not at h
  have hlt : |(realBlockDiag blocks).det| < 1 := by
    let k₀ : Fin s := ⟨0, hs⟩
    rw [abs_det_realBlockDiag, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀_lt := pow_lt_one₀ (blocks k₀).modulus_nonneg (h k₀) (hwf k₀).dim_pos.ne'
    have hrest_nn : 0 ≤ ∏ k ∈ Finset.univ.erase k₀, (blocks k).modulus ^ (blocks k).dim :=
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (blocks k).modulus_nonneg _
    have hrest_le : ∏ k ∈ Finset.univ.erase k₀, (blocks k).modulus ^ (blocks k).dim ≤ 1 := by
      have hprod_le : ∀ t : Finset (Fin s), ∏ k ∈ t, (blocks k).modulus ^ (blocks k).dim ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert k t hkt ih =>
          rw [Finset.prod_insert hkt]
          have h1 : (blocks k).modulus ^ (blocks k).dim ≤ 1 :=
            (pow_lt_one₀ (blocks k).modulus_nonneg (h k) (hwf k).dim_pos.ne').le
          have h2 : 0 ≤ ∏ j ∈ t, (blocks j).modulus ^ (blocks j).dim :=
            Finset.prod_nonneg fun j _ ↦ pow_nonneg (blocks j).modulus_nonneg _
          nlinarith [h1, h2, pow_nonneg (blocks k).modulus_nonneg (blocks k).dim]
      exact hprod_le (Finset.univ.erase k₀)
    nlinarith [hk₀_lt, hrest_nn, hrest_le, pow_nonneg (blocks k₀).modulus_nonneg (blocks k₀).dim]
  linarith

end RealJordanExistence

/-! ### 2. Invariant spectral block projections (`V_e`, `V_u`, `V_c`) -/

section SpectralProjections

variable {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)

/-- Block-filtering linear projection retaining coordinates in blocks satisfying `p`. -/
@[expose] noncomputable def realBlockFilterProj (p : RealJordanBlockSpec → Prop) :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) where
  toFun x i :=
    @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

theorem realBlockFilterProj_def (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p x = fun i ↦
      @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0 := rfl

@[simp] theorem realBlockFilterProj_apply (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (i : Fin (∑ k, (blocks k).dim)) :
    realBlockFilterProj blocks p x i =
      @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0 := rfl

private lemma ext_realBlockSlice {blocks : Fin s → RealJordanBlockSpec}
    {x y : Fin (∑ k, (blocks k).dim) → ℝ}
    (h : ∀ k : Fin s, realBlockSlice blocks x k = realBlockSlice blocks y k) : x = y := by
  ext i; simpa [realBlockSlice_apply] using
    congrFun (h (finSigmaFinEquiv.symm i).1) (finSigmaFinEquiv.symm i).2

private lemma realBlockSlice_zero (k : Fin s) : realBlockSlice blocks 0 k = 0 := by
  ext i; simp [realBlockSlice_apply]

private lemma realBlockSlice_add (x y : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (x + y) k = realBlockSlice blocks x k + realBlockSlice blocks y k := by
  ext i; simp [realBlockSlice_apply]

/-- Block-slice action of `Matrix.realBlockFilterProj`. -/
@[simp] theorem realBlockSlice_realBlockFilterProj (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (realBlockFilterProj blocks p x) k =
      @ite _ (p (blocks k)) (Classical.propDecidable _) (realBlockSlice blocks x k) 0 := by
  ext j
  simp only [realBlockSlice_apply, realBlockFilterProj_apply]
  by_cases hp : p (blocks k) <;> simp [hp]

/-- Idempotence of `Matrix.realBlockFilterProj`. -/
@[simp] theorem realBlockFilterProj_idem (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p (realBlockFilterProj blocks p x) =
      realBlockFilterProj blocks p x :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockSlice_realBlockFilterProj]; split_ifs <;> rfl

/-- Composition of `Matrix.realBlockFilterProj` for disjoint predicates vanishes. -/
theorem realBlockFilterProj_comp_eq_zero {p q : RealJordanBlockSpec → Prop}
    (hdisj : ∀ b, ¬ (p b ∧ q b)) (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p (realBlockFilterProj blocks q x) = 0 :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockSlice_realBlockFilterProj, realBlockSlice_zero]
    split_ifs with hp hq
    · exact absurd ⟨hp, hq⟩ (hdisj (blocks k))
    all_goals rfl

/-- `Matrix.realBlockDiag` commutes with every `Matrix.realBlockFilterProj`. -/
theorem realBlockDiag_mulVec_realBlockFilterProj (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockDiag blocks *ᵥ realBlockFilterProj blocks p x =
      realBlockFilterProj blocks p (realBlockDiag blocks *ᵥ x) :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockDiag_mulVec, realBlockSlice_realBlockFilterProj]; split_ifs <;> simp

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with every `Matrix.realBlockFilterProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockFilterProj (hunit : ∀ k, IsUnit (blocks k).matrix)
    (p : RealJordanBlockSpec → Prop) (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockFilterProj blocks p x =
      realBlockFilterProj blocks p ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockDiag_inv_mulVec blocks hunit, realBlockSlice_realBlockFilterProj]
    split_ifs <;> simp

/-- Every `Matrix.realBlockFilterProj` is non-expansive in the supremum norm. -/
theorem norm_realBlockFilterProj_le (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) : ‖realBlockFilterProj blocks p x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    classical
    rw [realBlockFilterProj_apply]; split_ifs
    · exact norm_le_pi_norm x i
    · simp [norm_nonneg]

/-- Each active block slice has norm bounded by the projected vector norm. -/
theorem norm_realBlockSlice_le_realBlockFilterProj {p : RealJordanBlockSpec → Prop} {k : Fin s}
    (hp : p (blocks k)) (x : Fin (∑ j, (blocks j).dim) → ℝ) :
    ‖realBlockSlice blocks x k‖ ≤ ‖realBlockFilterProj blocks p x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    classical
    simpa [realBlockFilterProj_apply, Equiv.symm_apply_apply, hp, realBlockSlice_apply] using
      norm_le_pi_norm (realBlockFilterProj blocks p x) (finSigmaFinEquiv ⟨k, j⟩)

/-- Spectral projection onto the expansive (`1 < modulus`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockExpansiveProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ 1 < b.modulus

theorem realBlockExpansiveProj_def :
    realBlockExpansiveProj blocks = realBlockFilterProj blocks fun b ↦ 1 < b.modulus := rfl

/-- Spectral projection onto the unimodular (`modulus = 1`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockUnimodularProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ b.modulus = 1

theorem realBlockUnimodularProj_def :
    realBlockUnimodularProj blocks = realBlockFilterProj blocks fun b ↦ b.modulus = 1 := rfl

/-- Spectral projection onto the contractive (`modulus < 1`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockContractiveProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ b.modulus < 1

theorem realBlockContractiveProj_def :
    realBlockContractiveProj blocks = realBlockFilterProj blocks fun b ↦ b.modulus < 1 := rfl

section ProjAPI
variable (x : Fin (∑ k, (blocks k).dim) → ℝ)

/-- Block slice of `Matrix.realBlockExpansiveProj` keeps expansive blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockExpansiveProj (k : Fin s) :
    realBlockSlice blocks (realBlockExpansiveProj blocks x) k =
      @ite _ (1 < (blocks k).modulus) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

/-- Block slice of `Matrix.realBlockUnimodularProj` keeps unimodular blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockUnimodularProj (k : Fin s) :
    realBlockSlice blocks (realBlockUnimodularProj blocks x) k =
      @ite _ ((blocks k).modulus = 1) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

/-- Block slice of `Matrix.realBlockContractiveProj` keeps contractive blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockContractiveProj (k : Fin s) :
    realBlockSlice blocks (realBlockContractiveProj blocks x) k =
      @ite _ ((blocks k).modulus < 1) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

@[simp] theorem realBlockExpansiveProj_idem :
    realBlockExpansiveProj blocks (realBlockExpansiveProj blocks x) =
      realBlockExpansiveProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockUnimodularProj_idem :
    realBlockUnimodularProj blocks (realBlockUnimodularProj blocks x) =
      realBlockUnimodularProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockContractiveProj_idem :
    realBlockContractiveProj blocks (realBlockContractiveProj blocks x) =
      realBlockContractiveProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockExpansiveProj_unimodularProj :
    realBlockExpansiveProj blocks (realBlockUnimodularProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.1.ne' h.2) x

@[simp] theorem realBlockExpansiveProj_contractiveProj :
    realBlockExpansiveProj blocks (realBlockContractiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ not_lt.mpr h.1.le h.2) x

@[simp] theorem realBlockUnimodularProj_expansiveProj :
    realBlockUnimodularProj blocks (realBlockExpansiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.2.ne' h.1) x

@[simp] theorem realBlockUnimodularProj_contractiveProj :
    realBlockUnimodularProj blocks (realBlockContractiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.2.ne h.1) x

@[simp] theorem realBlockContractiveProj_expansiveProj :
    realBlockContractiveProj blocks (realBlockExpansiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ not_lt.mpr h.2.le h.1) x

@[simp] theorem realBlockContractiveProj_unimodularProj :
    realBlockContractiveProj blocks (realBlockUnimodularProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.1.ne h.2) x

/-- The expansive, unimodular, and contractive block projections sum to the identity. -/
theorem realBlockExpansiveProj_add_unimodularProj_add_contractiveProj :
    realBlockExpansiveProj blocks x + realBlockUnimodularProj blocks x +
      realBlockContractiveProj blocks x = x :=
  ext_realBlockSlice fun k ↦ by
    rw [realBlockSlice_add, realBlockSlice_add, realBlockSlice_realBlockExpansiveProj,
      realBlockSlice_realBlockUnimodularProj, realBlockSlice_realBlockContractiveProj]
    rcases lt_trichotomy (blocks k).modulus 1 with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockExpansiveProj`. -/
theorem realBlockDiag_mulVec_realBlockExpansiveProj :
    realBlockDiag blocks *ᵥ realBlockExpansiveProj blocks x =
      realBlockExpansiveProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockUnimodularProj`. -/
theorem realBlockDiag_mulVec_realBlockUnimodularProj :
    realBlockDiag blocks *ᵥ realBlockUnimodularProj blocks x =
      realBlockUnimodularProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockContractiveProj`. -/
theorem realBlockDiag_mulVec_realBlockContractiveProj :
    realBlockDiag blocks *ᵥ realBlockContractiveProj blocks x =
      realBlockContractiveProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockExpansiveProj` does not increase the supremum norm. -/
theorem norm_realBlockExpansiveProj_le : ‖realBlockExpansiveProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x

/-- `Matrix.realBlockUnimodularProj` does not increase the supremum norm. -/
theorem norm_realBlockUnimodularProj_le : ‖realBlockUnimodularProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x

/-- `Matrix.realBlockContractiveProj` does not increase the supremum norm. -/
theorem norm_realBlockContractiveProj_le : ‖realBlockContractiveProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x
end ProjAPI

section InvProjAPI
variable (x : Fin (∑ k, (blocks k).dim) → ℝ)

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockExpansiveProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockExpansiveProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockExpansiveProj blocks x =
      realBlockExpansiveProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockUnimodularProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockUnimodularProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockUnimodularProj blocks x =
      realBlockUnimodularProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockContractiveProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockContractiveProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockContractiveProj blocks x =
      realBlockContractiveProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x
end InvProjAPI

/-- Each expansive block slice has supremum norm bounded by `‖realBlockExpansiveProj blocks x‖`. -/
theorem norm_realBlockSlice_le_realBlockExpansiveProj {k : Fin s} (hk : 1 < (blocks k).modulus)
    (x : Fin (∑ j, (blocks j).dim) → ℝ) :
    ‖realBlockSlice blocks x k‖ ≤ ‖realBlockExpansiveProj blocks x‖ :=
  norm_realBlockSlice_le_realBlockFilterProj blocks hk x

/-- The expansive projection of `((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x` decays to `0` as `n → ∞`. -/
theorem tendsto_norm_realBlockExpansiveProj_inv_pow (hunit : ∀ k, IsUnit (blocks k).matrix)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖)
      Filter.atTop (nhds 0) := by
  classical
  let term : Fin s → ℕ → ℝ := fun k n ↦
    if 1 < (blocks k).modulus then ‖((blocks k).matrix⁻¹ ^ n) *ᵥ realBlockSlice blocks x k‖ else 0
  have hterm_nn : ∀ k n, 0 ≤ term k n := fun k n ↦ by dsimp [term]; split_ifs <;> positivity
  have hle : ∀ n : ℕ, ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖ ≤
      ∑ k : Fin s, term k n := fun n ↦ by
    have hgnn : 0 ≤ ∑ k : Fin s, term k n := Finset.sum_nonneg fun k _ ↦ hterm_nn k n
    refine (pi_norm_le_iff_of_nonneg hgnn).mpr fun i ↦ ?_
    let p := finSigmaFinEquiv.symm i
    have hi : i = finSigmaFinEquiv p := (finSigmaFinEquiv.apply_symm_apply i).symm
    rw [realBlockExpansiveProj_def, realBlockFilterProj_apply]
    split_ifs with hp
    · have h1 : ‖(((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) i‖ ≤
          ‖realBlockSlice blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) p.1‖ := by
        simpa [hi, realBlockSlice_apply] using
          norm_le_pi_norm (realBlockSlice blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) p.1) p.2
      rw [realBlockDiag_inv_pow_mulVec blocks hunit n x p.1] at h1
      have htp : ‖((blocks p.1).matrix⁻¹ ^ n) *ᵥ realBlockSlice blocks x p.1‖ = term p.1 n := by
        dsimp [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      exact (htp ▸ h1).trans (Finset.single_le_sum (f := fun k ↦ term k n)
        (fun k _ ↦ hterm_nn k n) (Finset.mem_univ p.1))
    · simpa using hgnn
  have hterm_zero : ∀ k : Fin s, Filter.Tendsto (fun n : ℕ ↦ term k n) Filter.atTop (nhds 0) := by
    intro k; dsimp [term]; by_cases h : 1 < (blocks k).modulus
    · simpa [h] using tendsto_realJordanBlockSpec_inv_pow_mulVec_norm h (realBlockSlice blocks x k)
    · simp [h]
  have hsum_zero : ∀ t : Finset (Fin s),
      Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ t, term k n) Filter.atTop (nhds 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hkt ih =>
      have hadd := (hterm_zero k).add ih
      rw [add_zero] at hadd
      simpa [Finset.sum_insert hkt] using hadd
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (hsum_zero Finset.univ)

end SpectralProjections

/-! ### 3. Concrete low-dimensional non-vacuity witnesses -/

section Witnesses

/-- Concrete `Fin 2` rotation-matrix witness: `[[0, 1], [-1, 0]]` is already in real Jordan form
`realJordanBlockTwo 0 1 1` with purely unimodular spectral projection. -/
private theorem realJordanForm_rotation_fin_two_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![-1, 0]]
    let blocks : Fin 1 → RealJordanBlockSpec := ![RealJordanBlockSpec.complex 0 1 1]
    ∃ (hdim : ∑ k : Fin 1, (blocks k).dim = 2),
      (∀ k, (blocks k).IsWellFormed) ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * R * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
          Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) ∧
        (∀ x : Fin (∑ k, (blocks k).dim) → ℝ,
          realBlockUnimodularProj blocks x = x ∧
            realBlockExpansiveProj blocks x = 0 ∧
            realBlockContractiveProj blocks x = 0) := by
  intro R blocks
  have hdim : ∑ k : Fin 1, (blocks k).dim = 2 := by simp [blocks]
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by fin_cases k; simp [blocks]
  have hconj : (1 : Matrix (Fin 2) (Fin 2) ℝ) * R * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
    rw [Matrix.one_mul, Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.mul_one]
    ext i j
    have heq (a : Fin 2) : finSigmaFinEquiv (⟨(0 : Fin 1), a⟩ : Σ k : Fin 1, Fin (blocks k).dim) =
        (finCongr hdim).symm a := by fin_cases a <;> rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← heq i, ← heq j,
      realBlockDiag_apply_equiv_self blocks 0 i j]
    fin_cases i <;> fin_cases j <;> simp [R, blocks]
  have hmod : (blocks 0).modulus = 1 := by simp [blocks]
  refine ⟨hdim, hwf, by simp, hconj, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockUnimodularProj]; simp [hmod]
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockExpansiveProj, realBlockSlice_zero]; simp [hmod]
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockContractiveProj, realBlockSlice_zero]; simp [hmod]

/-- Concrete `Fin 3` mixed block-diagonal witness with nontrivial expansive (`modulus = 2`) and
contractive (`modulus = √(1/2) < 1`) projections, vanishing unimodular projection, and inverse
power decay on the expansive subspace. -/
private theorem realBlockProj_mixed_fin_three_witness :
    let blocks : Fin 2 → RealJordanBlockSpec :=
      ![RealJordanBlockSpec.real 2 1, RealJordanBlockSpec.complex (1 / 2) (1 / 2) 1]
    let x : Fin (∑ k, (blocks k).dim) → ℝ := fun i ↦ (i.val : ℝ) + 1
    (∀ k, (blocks k).IsWellFormed) ∧
      (∀ k, IsUnit (blocks k).matrix) ∧
      1 ≤ |(realBlockDiag blocks).det| ∧
      realBlockExpansiveProj blocks x ≠ 0 ∧
      realBlockContractiveProj blocks x ≠ 0 ∧
      realBlockUnimodularProj blocks x = 0 ∧
      realBlockExpansiveProj blocks x + realBlockContractiveProj blocks x = x ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖)
        Filter.atTop (nhds 0) := by
  intro blocks x
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by fin_cases k <;> simp [blocks]
  have hmod0 : 1 < (blocks 0).modulus := by simp [blocks]
  have hmod1 : (blocks 1).modulus < 1 := by
    simp only [blocks, Matrix.cons_val_one, Matrix.cons_val_zero,
      RealJordanBlockSpec.modulus_complex]
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hdet : (realBlockDiag blocks).det = 1 := by
    rw [det_realBlockDiag, Fin.prod_univ_two, det_realJordanBlockSpec_matrix,
      det_realJordanBlockSpec_matrix]
    simp only [blocks, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hunit : ∀ k, IsUnit (blocks k).matrix :=
    (isUnit_realBlockDiag_iff blocks).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one))
  have hne (p : RealJordanBlockSpec → Prop) (k : Fin 2) (hp : p (blocks k)) :
      realBlockFilterProj blocks p x ≠ 0 := fun h0 ↦ by
    let j0 : Fin (blocks k).dim := ⟨0, (hwf k).dim_pos⟩
    have hs := congrFun (congrArg (fun v ↦ realBlockSlice blocks v k) h0) j0
    rw [realBlockSlice_realBlockFilterProj, realBlockSlice_zero] at hs
    simp only [hp, ↓reduceIte, realBlockSlice_apply, Pi.zero_apply, x] at hs
    linarith [Nat.cast_nonneg (α := ℝ)
      (finSigmaFinEquiv (⟨k, j0⟩ : Σ j : Fin 2, Fin (blocks j).dim)).val]
  have hPu_eq : realBlockUnimodularProj blocks x = 0 := ext_realBlockSlice fun k ↦ by
    fin_cases k
    · simp [realBlockSlice_realBlockUnimodularProj, realBlockSlice_zero, hmod0.ne']
    · simp [realBlockSlice_realBlockUnimodularProj, realBlockSlice_zero, hmod1.ne]
  have hsum : realBlockExpansiveProj blocks x + realBlockContractiveProj blocks x = x := by
    have h := realBlockExpansiveProj_add_unimodularProj_add_contractiveProj blocks x
    rwa [hPu_eq, add_zero] at h
  exact ⟨hwf, hunit, by rw [hdet, abs_one], hne _ 0 hmod0, hne _ 1 hmod1, hPu_eq, hsum,
    tendsto_norm_realBlockExpansiveProj_inv_pow blocks hunit x⟩

end Witnesses

end PaperLib.Matrix
