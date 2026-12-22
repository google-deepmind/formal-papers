module

public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Fiedler's Upper Determinant Inequality for Sums of Hermitian Matrices

For Hermitian matrices $A, B \in M_{\iota \times \iota}(\mathbb{K})$ (`[RCLike 𝕜]`) indexed by a
finite type $\iota$ of cardinality $n = |\iota|$, let
$\alpha_0 \ge \alpha_1 \ge \dots \ge \alpha_{n-1}$ and
$\beta_0 \ge \beta_1 \ge \dots \ge \beta_{n-1}$ denote their eigenvalues arranged in nonincreasing
order (`Matrix.IsHermitian.eigenvalues₀`). Whenever the sum of the smallest eigenvalues is
nonnegative ($\alpha_{n-1} + \beta_{n-1} \ge 0$ when $n > 0$; in particular, whenever $A$ and $B$
are positive semidefinite), Fiedler's upper determinant inequality states that
$$
  \mathrm{Re}\bigl(\det(A + B)\bigr) \le \prod_{i=0}^{n-1} (\alpha_i + \beta_{n - 1 - i}).
$$

The proof reduces to $\mathrm{Fin}\,n$, shifts
$(A, B) \mapsto (A - \alpha_{n-1} I, B + \alpha_{n-1} I)$ and diagonalizes $A$ so that
$A = \mathrm{diag}(\tilde{\alpha}_0, \dots, \tilde{\alpha}_{n-2}, 0)$ with $\tilde{\alpha}_j \ge 0$
and $B \ge 0$, perturbs $B \mapsto B + \varepsilon I > 0$ ($\varepsilon > 0$), and inducts on $n$
via the Schur complement decomposition of the $(n-1, n-1)$ entry together with Cauchy interlacing
on $B^{-1}$.

## Main declarations

- `Matrix.IsHermitian.det_add_le_prod_eigenvalues₀_add_rev`: Fiedler's upper determinant bound for
  Hermitian matrices over `[RCLike 𝕜]` under nonnegativity of the smallest-eigenvalue sum.
- `Matrix.IsHermitian.det_add_le_prod_eigenvalues₀_add_rev_real`: real specialization over `ℝ`.
- `Matrix.PosSemidef.det_add_le_prod_eigenvalues₀_add_rev`: Fiedler's upper determinant bound for
  positive-semidefinite matrices over `[RCLike 𝕜]`.
- `Matrix.PosSemidef.det_add_le_prod_eigenvalues₀_add_rev_real`: real specialization for
  positive-semidefinite matrices over `ℝ`.
- `Matrix.fiedler_strict_witness_fin_two`: concrete non-commuting positive-definite $2 \times 2$
  matrices exhibiting strict inequality ($23 < 35$).
- `Matrix.not_fiedler_indefinite_fin_three`: concrete indefinite Hermitian $3 \times 3$ matrices
  ($\mathrm{diag}(1, -2, -2)$) violating $\alpha_2 + \beta_2 \ge 0$ where
  $\det(A + B) = 32 > -4 = \prod_i (\alpha_i + \beta_{2-i})$.

## Source correspondence

-
  `Matrix.IsHermitian.det_add_le_prod_eigenvalues₀_add_rev`,
  `Matrix.IsHermitian.det_add_le_prod_eigenvalues₀_add_rev_real`,
  `Matrix.PosSemidef.det_add_le_prod_eigenvalues₀_add_rev`,
  `Matrix.PosSemidef.det_add_le_prod_eigenvalues₀_add_rev_real`.
-
  `Matrix.fiedler_strict_witness_fin_two`,
  `Matrix.not_fiedler_indefinite_fin_three`.

## References

* Antony V. Mampilly, Srikrishna Bhashyam, *On the Capacity of the Half-Duplex MIMO Gaussian
  Diamond Channel*, arXiv:1602.01982 (2016) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### Auxiliary Eigenvalue, Block, and Inductive Helpers -/

section Helpers

private lemma isHermitian_diagonal_ofReal {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (d : ι → ℝ) : (diagonal fun i : ι ↦ (d i : 𝕜)).IsHermitian := by
  ext a b; by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma eigenvalues₀_reindex {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (e : ι ≃ κ)
    (i : Fin (Fintype.card κ)) :
    (hA.reindex e).eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm i) := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀, ← (hA.reindex e).eigenvaluesInc_rev_eq_eigenvalues₀,
    hA.eigenvaluesInc_reindex e]
  exact congrArg hA.eigenvaluesInc (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_cast]; have := i.isLt; have := Fintype.card_congr e; omega))

private lemma eigenvalues₀_conjTranspose_mul_mul_of_unitary {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {A U : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hU : Uᴴ * U = 1)
    (i : Fin (Fintype.card ι)) :
    (isHermitian_conjTranspose_mul_mul U hA).eigenvalues₀ i = hA.eigenvalues₀ i := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀,
    ← (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc_rev_eq_eigenvalues₀]
  exact hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU i.rev

private lemma eigenvalues₀_diagonal_antitone {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {d : Fin n → ℝ} (hd : Antitone d)
    (hD : (diagonal fun i : Fin n ↦ (d i : 𝕜)).IsHermitian)
    (i : Fin (Fintype.card (Fin n))) :
    hD.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin n) i) := by
  have hd_inc : Monotone (fun j : Fin n ↦ d j.rev) :=
    fun _ _ hij ↦ hd (Fin.rev_le_rev.mpr hij)
  have hrev : ((diagonal fun i : Fin n ↦ (d i : 𝕜)).reindex Fin.revPerm Fin.revPerm) =
      diagonal fun j : Fin n ↦ (d j.rev : 𝕜) := by
    ext a b; simp [Matrix.reindex_apply, diagonal_apply]
  have hD_rev : (diagonal fun j : Fin n ↦ (d j.rev : 𝕜)).IsHermitian :=
    isHermitian_diagonal_ofReal _
  have h1 := eigenvalues₀_reindex hD Fin.revPerm i
  rw [IsHermitian.eigenvalues₀_congr hrev (hD.reindex Fin.revPerm) hD_rev] at h1
  have h2 := IsHermitian.eigenvaluesInc_diagonal (𝕜 := 𝕜) hd_inc hD_rev i.rev
  rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at h2
  rw [h2] at h1
  have hidx : Fin.cast (Fintype.card_congr Fin.revPerm).symm i = i :=
    Fin.ext (by simp)
  rw [hidx] at h1
  rw [← h1]
  exact congrArg d (Fin.ext (by
    simp only [Fin.val_rev, Fin.val_cast]
    have := i.isLt
    simp only [Fintype.card_fin] at *
    omega))

private lemma posSemidef_of_eigenvalues₀_last_nonneg {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    (hlast : ∀ h : 0 < Fintype.card ι,
      0 ≤ hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt h zero_lt_one⟩) :
    M.PosSemidef := by
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← e.apply_symm_apply i, hM.eigenvalues_apply_equivOfCardEq]
  refine (hlast hpos).trans (hM.eigenvalues₀_antitone ?_)
  rw [Fin.le_def]; dsimp; have := (e.symm i).isLt; omega

private lemma posDef_add_ofReal_smul_one {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} (hB : B.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (B + (ε : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hE_eq : (ε : 𝕜) • (1 : Matrix ι ι 𝕜) = diagonal fun _ : ι ↦ (ε : 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hE : ((ε : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
    rw [hE_eq]
    exact PosDef.diagonal fun _ ↦ (RCLike.ofReal_pos.mpr hε : (0 : 𝕜) < (ε : 𝕜))
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hB.isHermitian.add hE.isHermitian, fun x hx ↦ ?_⟩
  have hHerm : (B + (ε : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    hB.isHermitian.add hE.isHermitian
  have hpos_re : 0 < RCLike.re (star x ⬝ᵥ ((B + (ε : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ x)) := by
    rw [add_mulVec, dotProduct_add, map_add]
    exact add_pos_of_nonneg_of_pos (hB.re_dotProduct_nonneg x) (hE.re_dotProduct_pos hx)
  exact RCLike.pos_iff.mpr ⟨hpos_re, hHerm.im_star_dotProduct_mulVec_self x⟩

private lemma posDef_of_posSemidef_of_isUnit {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) (hU : IsUnit S) : S.PosDef := by
  rw [hS.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  refine lt_of_le_of_ne (hS.eigenvalues_nonneg i) (Ne.symm fun h0 ↦ ?_)
  have hdet0 : S.det = 0 := by
    rw [hS.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  rw [Matrix.isUnit_iff_isUnit_det] at hU
  exact hU.ne_zero hdet0

/-- Inductive core of Fiedler's theorem for `A = diagonal d` with `d` antitone,
`d (Fin.last n) = 0`, and `B` positive definite on `Fin (n + 1)`. -/
private theorem fiedler_diag_zero_last_posDef {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (ih : ∀ {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ h : 0 < Fintype.card (Fin n),
        0 ≤ hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩ +
          hB.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩) →
      RCLike.re (A + B).det ≤
        ∏ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev))
    {d : Fin (n + 1) → ℝ} (hd : Antitone d) (hd_last : d (Fin.last n) = 0)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hB : B.PosDef) :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
    RCLike.re (D + B).det ≤
      ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + hB.isHermitian.eigenvalues₀ i.rev) := by
  dsimp only
  set D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hd_nn : ∀ i : Fin (n + 1), 0 ≤ d i := fun i ↦
    hd_last ▸ hd (Fin.le_last i)
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
    finSuccEquivLast.trans (Equiv.optionEquivSumPUnit (Fin n))
  set D_blk : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜 := D.reindex e e
  set B_blk : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜 := B.reindex e e
  have hB_blk : B_blk.PosDef := hB.submatrix e.symm.injective
  set D₁ : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun j : Fin n ↦ (d j.castSucc : 𝕜)
  set B₁₁ : Matrix (Fin n) (Fin n) 𝕜 := B_blk.toBlocks₁₁
  set b : Matrix (Fin n) Unit 𝕜 := B_blk.toBlocks₁₂
  set B₂₂ : Matrix Unit Unit 𝕜 := B_blk.toBlocks₂₂
  have hB_eq : B_blk = fromBlocks B₁₁ b bᴴ B₂₂ := by
    have h21 : B_blk.toBlocks₂₁ = bᴴ := by
      ext i j; exact (hB_blk.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
    simpa only [B₁₁, b, B₂₂, ← h21] using (fromBlocks_toBlocks B_blk).symm
  have hDB_eq : D_blk + B_blk = fromBlocks (D₁ + B₁₁) b bᴴ B₂₂ := by
    have hD_blk : D_blk = fromBlocks D₁ 0 0 0 := by
      ext (i | _) (j | _) <;>
        simp [D_blk, D, D₁, e, Matrix.reindex_apply, diagonal_apply, hd_last]
    rw [hD_blk, hB_eq, fromBlocks_add, zero_add, zero_add, zero_add]
  have hB₂₂ : B₂₂.PosDef := hB_blk.submatrix Sum.inr_injective
  let instInvB₂₂ : Invertible B₂₂ := hB₂₂.isUnit.invertible
  set b_last : ℝ := RCLike.re (B₂₂ () ())
  have hb_last_pos : 0 < b_last := by
    have h := hB₂₂.re_dotProduct_pos (x := fun _ : Unit ↦ (1 : 𝕜)) (fun h0 ↦ by
      have := congrFun h0 (); simp at this)
    simpa [b_last, dotProduct, mulVec] using h
  have hB₂₂_det : B₂₂.det = (b_last : 𝕜) := by
    rw [Matrix.det_unique]
    exact (hB₂₂.isHermitian.coe_re_apply_self default).symm
  set S : Matrix (Fin n) (Fin n) 𝕜 := B₁₁ - b * ⅟B₂₂ * bᴴ
  have hS_psd : S.PosSemidef := by
    have hinv_herm : (⅟B₂₂).IsHermitian := by
      rw [invOf_eq_nonsing_inv]
      exact hB₂₂.isHermitian.inv
    have hidem : (⅟B₂₂) * B₂₂ * (⅟B₂₂) = ⅟B₂₂ := by
      rw [invOf_mul_self, one_mul]
    exact (hB_eq ▸ hB_blk.posSemidef).schur_complement₂₂ hinv_herm hidem
  have hB_det_prod : B.det = B₂₂.det * S.det := by
    rw [← Matrix.det_reindex_self e B]
    change B_blk.det = B₂₂.det * S.det
    rw [hB_eq, Matrix.det_fromBlocks₂₂]
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr fun hS0 ↦ ?_
    have hB_unit_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    exact hB_unit_det.ne_zero (by rw [hB_det_prod, hS0, mul_zero])
  have hS : S.PosDef := posDef_of_posSemidef_of_isUnit hS_psd hS_unit
  have hDB_re_det : RCLike.re (D + B).det = b_last * RCLike.re (D₁ + S).det := by
    have hadd_re : (D + B).reindex e e = D_blk + B_blk := rfl
    rw [← Matrix.det_reindex_self e (D + B), hadd_re, hDB_eq, Matrix.det_fromBlocks₂₂,
      add_sub_assoc, hB₂₂_det]
    change RCLike.re ((b_last : 𝕜) * (D₁ + S).det) = b_last * RCLike.re (D₁ + S).det
    rw [← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
  -- Eigenvalue notations for B and S
  set β : Fin (Fintype.card (Fin (n + 1))) → ℝ := hB.isHermitian.eigenvalues₀
  set μ : Fin (Fintype.card (Fin n)) → ℝ := hS.isHermitian.eigenvalues₀
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by
    let eCardN := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
    have heq := hB.isHermitian.eigenvalues_apply_equivOfCardEq k
    have hpos := hB.eigenvalues_pos (eCardN k)
    linarith
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ by
    let eCardn := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have heq := hS.isHermitian.eigenvalues_apply_equivOfCardEq j
    have hpos := hS.eigenvalues_pos (eCardn j)
    linarith
  -- Product identity: ∏ k, β k = b_last * ∏ j, μ j
  have hprod_eig : ∏ k : Fin (Fintype.card (Fin (n + 1))), β k =
      b_last * ∏ j : Fin (Fintype.card (Fin n)), μ j := by
    let eCardN := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
    let eCardn := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hB_det : B.det = ((∏ k : Fin (Fintype.card (Fin (n + 1))), β k : ℝ) : 𝕜) := by
      rw [hB.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_prod, ← eCardN.prod_comp]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact congrArg RCLike.ofReal (hB.isHermitian.eigenvalues_apply_equivOfCardEq k)
    have hS_det : S.det = ((∏ j : Fin (Fintype.card (Fin n)), μ j : ℝ) : 𝕜) := by
      rw [hS.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_prod, ← eCardn.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact congrArg RCLike.ofReal (hS.isHermitian.eigenvalues_apply_equivOfCardEq j)
    have hre := congrArg RCLike.re hB_det_prod
    rw [hB_det, hB₂₂_det, hS_det, ← RCLike.ofReal_mul, RCLike.ofReal_re, RCLike.ofReal_re] at hre
    exact hre
  -- Schur complement inverse interlacing: β ⟨r + 1, _⟩ ≤ μ r
  have h_interlace : ∀ r : Fin (Fintype.card (Fin n)),
      β ⟨r.val + 1, by have := r.isLt; simp only [Fintype.card_fin] at *; omega⟩ ≤ μ r := by
    intro r
    let instInvS : Invertible S := hS.isUnit.invertible
    let instInvB_blk : Invertible B_blk := hB_blk.isUnit.invertible
    let instInvFromBlocks : Invertible (fromBlocks B₁₁ b bᴴ B₂₂) := by
      rw [← hB_eq]; exact instInvB_blk
    have hB_blk_inv : B_blk⁻¹.submatrix Sum.inl Sum.inl = S⁻¹ := by
      have hinv := Matrix.invOf_fromBlocks₂₂_eq B₁₁ b bᴴ B₂₂
      have hB_eq' : fromBlocks B₁₁ b bᴴ B₂₂ = B_blk := hB_eq.symm
      rw [← invOf_eq_nonsing_inv, ← invOf_eq_nonsing_inv]
      have h11 : (⅟(fromBlocks B₁₁ b bᴴ B₂₂)).submatrix Sum.inl Sum.inl = ⅟S := by
        rw [hinv]
        ext i j
        rfl
      simpa only [hB_eq'] using h11
    let embInl : Fin n ↪ Fin n ⊕ Unit := Function.Embedding.mk Sum.inl Sum.inl_injective
    have hcauchy := hB_blk.inv.isHermitian.eigenvalues₀_submatrix_le embInl r.rev
    have hsub_eq : (hB_blk.inv.isHermitian.submatrix embInl).eigenvalues₀ r.rev =
        hS.inv.isHermitian.eigenvalues₀ r.rev :=
      congrFun (IsHermitian.eigenvalues₀_congr hB_blk_inv _ _) r.rev
    rw [hsub_eq, hS.eigenvalues₀_inv, hB_blk.eigenvalues₀_inv] at hcauchy
    have hS_inc : hS.isHermitian.eigenvaluesInc r.rev = μ r :=
      hS.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ r
    have hB_blk_inc : hB_blk.isHermitian.eigenvaluesInc
        (Fin.castLE (Fintype.card_le_of_embedding embInl) r.rev) =
        β ⟨r.val + 1, by have := r.isLt; simp only [Fintype.card_fin] at *; omega⟩ := by
      rw [IsHermitian.eigenvaluesInc_def, eigenvalues₀_reindex hB.isHermitian e]
      refine congrArg β (Fin.ext ?_)
      simp only [Fin.val_cast, Fin.val_rev, Fin.val_castLE, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin]
      have := r.isLt
      simp only [Fintype.card_fin] at *
      omega
    rw [hS_inc, hB_blk_inc] at hcauchy
    exact (inv_le_inv₀ (hμ_pos r) (hβ_pos _)).mp hcauchy
  -- Apply induction hypothesis to D₁ and S
  have hD₁_herm : D₁.IsHermitian := isHermitian_diagonal_ofReal _
  have hD₁_psd : D₁.PosSemidef := PosSemidef.diagonal fun j ↦ RCLike.ofReal_nonneg.mpr (hd_nn _)
  have hih := ih hD₁_herm hS.isHermitian fun hn ↦
    add_nonneg (hD₁_psd.eigenvalues₀_nonneg _) (hS.posSemidef.eigenvalues₀_nonneg _)
  have hD₁_eig : ∀ j : Fin (Fintype.card (Fin n)),
      hD₁_herm.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin n) j).castSucc := by
    intro j
    exact eigenvalues₀_diagonal_antitone (d := fun k : Fin n ↦ d k.castSucc)
      (fun _ _ hab ↦ hd hab) hD₁_herm j
  -- Reindex products to Fin n and Fin (n + 1)
  let en : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let eN : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
    finCongr (Fintype.card_fin (n + 1))
  let revN : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
    Fin.revPerm.trans eN.symm
  have hih_fin : RCLike.re (D₁ + S).det ≤
      ∏ j : Fin n, (d j.castSucc + μ ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩) := by
    refine hih.trans_eq ?_
    rw [← en.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hD₁_eig (en.symm j)]
    congr 1
    exact congrArg μ (Fin.ext (by simp [en]; omega))
  have hprod_eig_fin : ∏ k : Fin (n + 1), β (revN k) =
      b_last * ∏ j : Fin n, μ ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩ := by
    rw [revN.prod_comp, hprod_eig]
    congr 1
    let revn : Fin n ≃ Fin (Fintype.card (Fin n)) := Fin.revPerm.trans en.symm
    rw [← revn.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg μ (Fin.ext (by simp [revn, en]; omega))
  rw [Fin.prod_univ_castSucc] at hprod_eig_fin
  have hlast_eq : revN (Fin.last n) = ⟨0, Fintype.card_pos⟩ :=
    Fin.ext (by simp [revN, eN])
  rw [hlast_eq, mul_comm (∏ j : Fin n, _)] at hprod_eig_fin
  have hμ_prod_ne : (∏ j : Fin n, μ ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hμ_pos _).ne'
  have hb_last_eq : b_last = β ⟨0, Fintype.card_pos⟩ *
      ∏ j : Fin n, (β (revN j.castSucc) /
        μ ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩) := by
    rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hμ_prod_ne, hprod_eig_fin]
  have h_step_prod : b_last *
      ∏ j : Fin n, (d j.castSucc + μ ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩) ≤
      β ⟨0, Fintype.card_pos⟩ *
      ∏ j : Fin n, (d j.castSucc + β (revN j.castSucc)) := by
    rw [hb_last_eq, mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_))
      (hβ_pos _).le
    · exact mul_nonneg (div_nonneg (hβ_pos _).le (hμ_pos _).le)
        (add_nonneg (hd_nn _) (hμ_pos _).le)
    · set r : Fin (Fintype.card (Fin n)) :=
        ⟨n - 1 - j.val, by simp only [Fintype.card_fin]; omega⟩
      have hidx_r : revN j.castSucc =
          ⟨r.val + 1, by have := r.isLt; simp only [Fintype.card_fin] at *; omega⟩ :=
        Fin.ext (by simp [revN, eN, r]; omega)
      have hβ_le_μ : β (revN j.castSucc) ≤ μ r := hidx_r ▸ h_interlace r
      have hratio_le : β (revN j.castSucc) / μ r ≤ 1 :=
        (div_le_one (hμ_pos r)).mpr hβ_le_μ
      calc (β (revN j.castSucc) / μ r) * (d j.castSucc + μ r)
          = (β (revN j.castSucc) / μ r) * d j.castSucc + β (revN j.castSucc) := by
              rw [mul_add, div_mul_cancel₀ _ (hμ_pos r).ne']
        _ ≤ 1 * d j.castSucc + β (revN j.castSucc) :=
              add_le_add_left (mul_le_mul_of_nonneg_right hratio_le (hd_nn j.castSucc)) _
        _ = d j.castSucc + β (revN j.castSucc) := by rw [one_mul]
  have hrhs_eq :
      ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + β i.rev) =
      β ⟨0, Fintype.card_pos⟩ * ∏ j : Fin n, (d j.castSucc + β (revN j.castSucc)) := by
    rw [← eN.symm.prod_comp, Fin.prod_univ_castSucc, mul_comm (∏ j : Fin n, _)]
    have hlast_term : d (Fin.cast (Fintype.card_fin (n + 1)) (eN.symm (Fin.last n))) +
        β (eN.symm (Fin.last n)).rev = β ⟨0, Fintype.card_pos⟩ := by
      have hc : Fin.cast (Fintype.card_fin (n + 1)) (eN.symm (Fin.last n)) = Fin.last n :=
        Fin.ext (by simp [eN])
      have hr : (eN.symm (Fin.last n)).rev = ⟨0, Fintype.card_pos⟩ :=
        Fin.ext (by simp [eN])
      rw [hc, hd_last, zero_add, hr]
    rw [hlast_term]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    exact Fin.ext (by simp [revN, eN])
  rw [hDB_re_det, hrhs_eq]
  exact (mul_le_mul_of_nonneg_left hih_fin hb_last_pos.le).trans h_step_prod

/-- Continuity limit extending `fiedler_diag_zero_last_posDef` from `B.PosDef` to `B.PosSemidef`
via `B + ε • 1 > 0` as `ε → 0⁺`. -/
private theorem fiedler_diag_zero_last_posSemidef {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (ih : ∀ {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ h : 0 < Fintype.card (Fin n),
        0 ≤ hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩ +
          hB.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩) →
      RCLike.re (A + B).det ≤
        ∏ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev))
    {d : Fin (n + 1) → ℝ} (hd : Antitone d) (hd_last : d (Fin.last n) = 0)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hB : B.PosSemidef) :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
    RCLike.re (D + B).det ≤
      ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + hB.isHermitian.eigenvalues₀ i.rev) := by
  dsimp only
  set D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  let Bε : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
    fun ε ↦ B + (ε : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
  have hBε_herm : ∀ ε : ℝ, (Bε ε).IsHermitian := fun ε ↦
    hB.isHermitian.add
      (by
        have hdiag : (ε : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) =
            diagonal fun _ : Fin (n + 1) ↦ (ε : 𝕜) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag]; exact isHermitian_diagonal_ofReal _)
  have h_lhs_tendsto : Filter.Tendsto (fun ε : ℝ ↦ RCLike.re (D + Bε ε).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re (D + B).det)) := by
    have hsmul : Continuous (fun ε : ℝ ↦
        (ε : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) :=
      RCLike.continuous_ofReal.fun_smul continuous_const
    have hBε_cont : Continuous Bε := continuous_const.add hsmul
    have hcont : Continuous (fun ε : ℝ ↦ RCLike.re (D + Bε ε).det) :=
      RCLike.continuous_re.comp (Continuous.matrix_det (continuous_const.add hBε_cont))
    have ht0 : Filter.Tendsto (fun ε : ℝ ↦ RCLike.re (D + Bε ε).det)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re (D + Bε 0).det)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hBε0 : Bε 0 = B := by simp [Bε]
    rwa [hBε0] at ht0
  have h_eig_cont : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      Continuous (fun ε : ℝ ↦ (hBε_herm ε).eigenvalues₀ k) := by
    intro k
    refine continuous_iff_continuousAt.mpr fun ε₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun ε : ℝ ↦ (Fintype.card (Fin (n + 1)) : ℝ) * |ε - ε₀|)
      (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      refine (hBε_herm ε).abs_eigenvalues₀_sub_le_of_entry_le (hBε_herm ε₀) (fun i j ↦ ?_) k
      have hdiff : Bε ε - Bε ε₀ =
          ((ε - ε₀ : ℝ) : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
        simp [Bε, sub_smul, add_sub_add_left_eq_sub]
      rw [← Matrix.sub_apply, hdiff, Matrix.smul_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.norm_ofReal, le_refl]
      · simp [hij]
    · have h0 : Continuous (fun ε : ℝ ↦ (Fintype.card (Fin (n + 1)) : ℝ) * |ε - ε₀|) :=
        continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
      simpa using h0.continuousAt (x := ε₀) |>.tendsto
  have h_rhs_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + (hBε_herm ε).eigenvalues₀ i.rev))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + hB.isHermitian.eigenvalues₀ i.rev))) := by
    have hcont : Continuous (fun ε : ℝ ↦ ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + (hBε_herm ε).eigenvalues₀ i.rev)) :=
      continuous_finsetProd Finset.univ fun i _ ↦
        continuous_const.add (h_eig_cont i.rev)
    have h0 : Bε 0 = B := by simp [Bε]
    have heig0 : ∀ i : Fin (Fintype.card (Fin (n + 1))),
        (hBε_herm 0).eigenvalues₀ i = hB.isHermitian.eigenvalues₀ i := fun i ↦
      congrFun (IsHermitian.eigenvalues₀_congr h0 (hBε_herm 0) hB.isHermitian) i
    have ht0 : Filter.Tendsto (fun ε : ℝ ↦ ∏ i : Fin (Fintype.card (Fin (n + 1))),
        (d (Fin.cast (Fintype.card_fin (n + 1)) i) + (hBε_herm ε).eigenvalues₀ i.rev))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∏ i : Fin (Fintype.card (Fin (n + 1))),
          (d (Fin.cast (Fintype.card_fin (n + 1)) i) + (hBε_herm 0).eigenvalues₀ i.rev))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [heig0] using ht0
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsGT_neBot 0
  refine le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto
    (eventually_mem_nhdsWithin.mono fun ε (hε : ε ∈ Set.Ioi 0) ↦ ?_)
  exact fiedler_diag_zero_last_posDef ih hd hd_last (posDef_add_ofReal_smul_one hB hε)

/-- Fiedler's upper determinant inequality on `Fin n` proved by induction on `n`. -/
private theorem fiedler_fin {𝕜 : Type*} [RCLike 𝕜] : ∀ (n : ℕ) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    (∀ h : 0 < Fintype.card (Fin n),
      0 ≤ hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩ +
        hB.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩) →
    RCLike.re (A + B).det ≤
      ∏ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev)
  | 0, A, B, _, _, _ => by
      simp [Matrix.det_isEmpty]
  | n + 1, A, B, hA, hB, hc => by
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := hA.eigenvectorUnitary
      have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      let eN : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
        finCongr (Fintype.card_fin (n + 1))
      let eCard : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))
      let π : Fin (n + 1) ≃ Fin (n + 1) := eCard.symm.trans eN
      set α : Fin (n + 1) → ℝ := fun i ↦ hA.eigenvalues₀ (eN.symm i)
      have hα_anti : Antitone α := fun i j hij ↦
        hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simpa [eN] using Fin.le_def.mp hij))
      set c : ℝ := α (Fin.last n)
      set d : Fin (n + 1) → ℝ := fun i ↦ α i - c
      have hd_anti : Antitone d := fun _ _ hij ↦ sub_le_sub_right (hα_anti hij) c
      have hd_last : d (Fin.last n) = 0 := sub_self c
      set D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
      set B₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := (Uᴴ * B * U).reindex π π
      set B1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
        B₀ + (c : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      have hU_conj_A : (Uᴴ * A * U).reindex π π = diagonal fun i : Fin (n + 1) ↦ (α i : 𝕜) := by
        have hspec := hA.spectral_theorem
        have h1 : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
          calc Uᴴ * A * U
              = Uᴴ * (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) * U := by
                  nth_rw 1 [hspec]; rfl
            _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (Uᴴ * U) := by
                  simp only [Matrix.mul_assoc]
            _ = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
                  rw [hU, Matrix.one_mul, Matrix.mul_one]
        rw [h1]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.reindex_apply, diagonal_apply_eq, α]
          have hval : hA.eigenvalues (eCard (eN.symm i)) = hA.eigenvalues₀ (eN.symm i) :=
            hA.eigenvalues_apply_equivOfCardEq (eN.symm i)
          simpa [π] using hval
        · have hne : π.symm i ≠ π.symm j := fun h ↦ hij (π.symm.injective h)
          simp [Matrix.reindex_apply, hij, hne]
      have hD_add_B1 : D + B1 = (Uᴴ * (A + B) * U).reindex π π := by
        have hdiag_split : diagonal (fun i : Fin (n + 1) ↦ (α i : 𝕜)) =
            D + (c : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [D, d, RCLike.ofReal_sub, Matrix.add_apply, diagonal_apply_eq,
              Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_add_cancel]
          · simp [D, hij]
        calc D + B1
            = (D + (c : 𝕜) • 1) + B₀ := by
                simp only [B1, add_assoc, add_comm ((c : 𝕜) • 1) B₀]
          _ = (Uᴴ * A * U).reindex π π + (Uᴴ * B * U).reindex π π := by
                rw [← hdiag_split, ← hU_conj_A]
          _ = (Uᴴ * (A + B) * U).reindex π π := by
                have hadd : Uᴴ * A * U + Uᴴ * B * U = Uᴴ * (A + B) * U := by
                  rw [Matrix.mul_add, Matrix.add_mul]
                rw [← hadd]; rfl
      have hdet_eq : (A + B).det = (D + B1).det := by
        rw [hD_add_B1, Matrix.det_reindex_self π, Matrix.det_mul, Matrix.det_mul,
          mul_comm Uᴴ.det (A + B).det, mul_assoc (A + B).det, ← Matrix.det_mul, hU,
          Matrix.det_one, mul_one]
      have hB₀_herm : B₀.IsHermitian := (isHermitian_conjTranspose_mul_mul U hB).reindex π
      have hB₀_eig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
          hB₀_herm.eigenvalues₀ k = hB.eigenvalues₀ k := fun k ↦ by
        rw [eigenvalues₀_reindex (isHermitian_conjTranspose_mul_mul U hB) π k,
          eigenvalues₀_conjTranspose_mul_mul_of_unitary hB hU]
        exact congrArg hB.eigenvalues₀ (Fin.ext (by simp))
      have hdiag_c : ((c : 𝕜) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) =
          diagonal fun _ : Fin (n + 1) ↦ (c : 𝕜) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hB1_herm : B1.IsHermitian :=
        hB₀_herm.add (by rw [hdiag_c]; exact isHermitian_diagonal_ofReal _)
      have hB1_eig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
          hB1_herm.eigenvalues₀ k = hB.eigenvalues₀ k + c := by
        intro k
        have h1 := hB₀_herm.eigenvalues₀_add_le
          (isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun _ : Fin (n + 1) ↦ c)
          (i := k) (j := ⟨0, Fintype.card_pos⟩) (k := k) (by simp)
        have h2 := hB₀_herm.le_eigenvalues₀_add
          (isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun _ : Fin (n + 1) ↦ c) (i := k)
          (j := ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩)
          (k := k) (by simp only [Fintype.card_fin] at *; have := k.isLt; omega)
        have hc0 : (isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun _ : Fin (n + 1) ↦ c).eigenvalues₀
            ⟨0, Fintype.card_pos⟩ = c :=
          eigenvalues₀_diagonal_antitone (fun _ _ _ ↦ le_rfl) _ _
        have hclast : (isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun _ : Fin (n + 1) ↦ c).eigenvalues₀
            ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = c :=
          eigenvalues₀_diagonal_antitone (fun _ _ _ ↦ le_rfl) _ _
        have hcongr : (hB₀_herm.add (isHermitian_diagonal_ofReal (𝕜 := 𝕜)
            fun _ ↦ c)).eigenvalues₀ k = hB1_herm.eigenvalues₀ k :=
          congrFun (IsHermitian.eigenvalues₀_congr (by simp [B1, hdiag_c]) _ _) k
        rw [hcongr, hB₀_eig k, hc0] at h1
        rw [hcongr, hB₀_eig k, hclast] at h2
        linarith
      have hB1_psd : B1.PosSemidef := by
        refine posSemidef_of_eigenvalues₀_last_nonneg hB1_herm fun hpos ↦ ?_
        rw [hB1_eig]
        have hc_eq : c = hA.eigenvalues₀
            ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
          congrArg hA.eigenvalues₀ (Fin.ext (by simp [eN]))
        rw [hc_eq, add_comm]
        exact hc hpos
      rw [hdet_eq]
      refine (fiedler_diag_zero_last_posSemidef (fiedler_fin n) hd_anti hd_last hB1_psd).trans_eq ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hB1_eig i.rev]
      have hα_eq : d (Fin.cast (Fintype.card_fin (n + 1)) i) = hA.eigenvalues₀ i - c := by
        simp only [d, α]
        congr 1
      rw [hα_eq, sub_add_add_cancel]

end Helpers

/-! ### Fiedler's Upper Determinant Inequality -/

section FiedlerInequality

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Fiedler's upper determinant inequality** for Hermitian matrices over `[RCLike 𝕜]`: if
$A, B \in M_{\iota \times \iota}(\mathbb{K})$ are Hermitian and the sum of their smallest
eigenvalues is nonnegative whenever $\iota$ is nonempty, then
$\mathrm{Re}(\det(A + B)) \le \prod_{i=0}^{|\iota|-1} (\alpha_i + \beta_{|\iota|-1-i})$,
where $\alpha_i$ and $\beta_i$ are the eigenvalues of $A$ and $B$ arranged in nonincreasing order.
-/
theorem IsHermitian.det_add_le_prod_eigenvalues₀_add_rev {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hc : ∀ h : 0 < Fintype.card ι,
      0 ≤ hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt h zero_lt_one⟩ +
        hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt h zero_lt_one⟩) :
    RCLike.re (A + B).det ≤
      ∏ i : Fin (Fintype.card ι), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := A.reindex e e
  set B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := B.reindex e e
  have hA' : A'.IsHermitian := hA.reindex e
  have hB' : B'.IsHermitian := hB.reindex e
  have hA'_eig : ∀ k : Fin (Fintype.card (Fin (Fintype.card ι))),
      hA'.eigenvalues₀ k = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin _) k) := fun k ↦ by
    rw [eigenvalues₀_reindex hA e k]
  have hB'_eig : ∀ k : Fin (Fintype.card (Fin (Fintype.card ι))),
      hB'.eigenvalues₀ k = hB.eigenvalues₀ (Fin.cast (Fintype.card_fin _) k) := fun k ↦ by
    rw [eigenvalues₀_reindex hB e k]
  have hc' : ∀ h : 0 < Fintype.card (Fin (Fintype.card ι)),
      0 ≤ hA'.eigenvalues₀ ⟨Fintype.card (Fin (Fintype.card ι)) - 1, Nat.sub_lt h zero_lt_one⟩ +
        hB'.eigenvalues₀ ⟨Fintype.card (Fin (Fintype.card ι)) - 1, Nat.sub_lt h zero_lt_one⟩ := by
    intro h
    have hpos : 0 < Fintype.card ι := by simpa only [Fintype.card_fin] using h
    rw [hA'_eig, hB'_eig]
    simpa only [Fin.cast_mk, Fintype.card_fin] using hc hpos
  have hdet : (A + B).det = (A' + B').det := by
    have hadd_re : (A + B).reindex e e = A' + B' := rfl
    rw [← Matrix.det_reindex_self e (A + B), hadd_re]
  rw [hdet]
  refine (fiedler_fin (Fintype.card ι) hA' hB' hc').trans_eq ?_
  let eCard : Fin (Fintype.card ι) ≃ Fin (Fintype.card (Fin (Fintype.card ι))) :=
    finCongr (Fintype.card_fin _).symm
  rw [← eCard.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hA'_eig (eCard i), hB'_eig (eCard i).rev]
  congr 1
  exact congrArg hB.eigenvalues₀ (Fin.ext (by
    simp only [Fin.val_cast, Fin.val_rev, eCard, finCongr_apply]
    have := i.isLt
    have hcard := Fintype.card_fin (Fintype.card ι)
    omega))

/-- Real specialization of **Fiedler's upper determinant inequality** for real symmetric matrices.
-/
theorem IsHermitian.det_add_le_prod_eigenvalues₀_add_rev_real {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hc : ∀ h : 0 < Fintype.card ι,
      0 ≤ hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt h zero_lt_one⟩ +
        hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt h zero_lt_one⟩) :
    (A + B).det ≤
      ∏ i : Fin (Fintype.card ι), (hA.eigenvalues₀ i + hB.eigenvalues₀ i.rev) :=
  hA.det_add_le_prod_eigenvalues₀_add_rev hB hc

/-- **Fiedler's upper determinant inequality** for positive-semidefinite matrices over `[RCLike 𝕜]`:
$\mathrm{Re}(\det(A + B)) \le \prod_{i=0}^{|\iota|-1} (\alpha_i + \beta_{|\iota|-1-i})$. -/
theorem PosSemidef.det_add_le_prod_eigenvalues₀_add_rev {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (A + B).det ≤
      ∏ i : Fin (Fintype.card ι),
        (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i.rev) :=
  hA.isHermitian.det_add_le_prod_eigenvalues₀_add_rev hB.isHermitian fun _ ↦
    add_nonneg (hA.eigenvalues₀_nonneg _) (hB.eigenvalues₀_nonneg _)

/-- Real specialization of **Fiedler's upper determinant inequality** for real positive-semidefinite
matrices: $\det(A + B) \le \prod_{i=0}^{|\iota|-1} (\alpha_i + \beta_{|\iota|-1-i})$. -/
theorem PosSemidef.det_add_le_prod_eigenvalues₀_add_rev_real {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A + B).det ≤
      ∏ i : Fin (Fintype.card ι),
        (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i.rev) :=
  hA.det_add_le_prod_eigenvalues₀_add_rev hB

end FiedlerInequality

/-! ### Non-Vacuity Separation and Indefinite Sharpness Witnesses -/

section Witnesses

/-- **Strict $2 \times 2$ non-commuting separation witness**: for the positive-definite matrices
$A = \begin{pmatrix} 4 & 0 \\ 0 & 1 \end{pmatrix}$ (eigenvalues $4, 1$) and
$B = \begin{pmatrix} 5 & 2 \\ 2 & 2 \end{pmatrix}$ (eigenvalues $6, 1$) over `𝕜` (`[RCLike 𝕜]`),
one has $A B \ne B A$ and
$\mathrm{Re}(\det(A + B)) = 23 < 35 = (4 + 1)(1 + 6) = \prod_{i=0}^1 (\alpha_i + \beta_{1-i})$. -/
theorem fiedler_strict_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(4 : 𝕜), 1]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(5 : 𝕜), 2], ![2, 2]]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      A * B ≠ B * A ∧
      hA.isHermitian.eigenvalues₀ 0 = 4 ∧
      hA.isHermitian.eigenvalues₀ 1 = 1 ∧
      hB.isHermitian.eigenvalues₀ 0 = 6 ∧
      hB.isHermitian.eigenvalues₀ 1 = 1 ∧
      RCLike.re (A + B).det = 23 ∧
      (∏ i : Fin 2, (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i.rev)) = 35 ∧
      RCLike.re (A + B).det <
        ∏ i : Fin 2, (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i.rev) := by
  intro A B
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_tr : RCLike.re B.trace = 7 := by
    simp [B, Matrix.trace]; norm_num
  have hB_det : RCLike.re B.det = 6 := by
    rw [Matrix.det_fin_two]; simp [B]; norm_num
  have hsqrt : Real.sqrt (7 ^ 2 - 4 * 6) = 5 := by
    rw [show (7 : ℝ) ^ 2 - 4 * 6 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB_max : hB_herm.eigenvalues₀ 0 = 6 := by
    have h := hB_herm.maxEigenvalue_fin_two
    rw [hB_herm.maxEigenvalue_def, hB_tr, hB_det, hsqrt] at h
    exact h.trans (by norm_num)
  have hB_min : hB_herm.eigenvalues₀ 1 = 1 := by
    have h := hB_herm.minEigenvalue_fin_two
    rw [hB_herm.minEigenvalue_eq_eigenvalues₀_last, hB_tr, hB_det, hsqrt] at h
    exact h.trans (by norm_num)
  have hB : B.PosDef := by
    rw [hB_herm.posDef_iff_minEigenvalue_pos, hB_herm.minEigenvalue_eq_eigenvalues₀_last]
    exact hB_min ▸ by norm_num
  have hB_eig0 : hB.isHermitian.eigenvalues₀ 0 = 6 := hB_max
  have hB_eig1 : hB.isHermitian.eigenvalues₀ 1 = 1 := hB_min
  have hA_eig : ∀ i : Fin (Fintype.card (Fin 2)),
      hA.isHermitian.eigenvalues₀ i = (![(4 : ℝ), 1]) (Fin.cast (Fintype.card_fin 2) i) := by
    intro i
    have hcongr : A = diagonal fun j : Fin 2 ↦ ((![(4 : ℝ), 1] j : ℝ) : 𝕜) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A, RCLike.ofReal_ofNat]
    rw [IsHermitian.eigenvalues₀_congr hcongr hA.isHermitian (isHermitian_diagonal_ofReal _)]
    exact eigenvalues₀_diagonal_antitone (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢) _ i
  have hcomm : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply] at h01
  have hdet_sum : RCLike.re (A + B).det = 23 := by
    rw [Matrix.det_fin_two]; simp [A, B]; norm_num
  have hprod : (∏ i : Fin 2,
      (hA.isHermitian.eigenvalues₀ i + hB.isHermitian.eigenvalues₀ i.rev)) = 35 := by
    rw [Fin.prod_univ_two]
    have h0 : hA.isHermitian.eigenvalues₀ (0 : Fin 2) = 4 := hA_eig 0
    have h1 : hA.isHermitian.eigenvalues₀ (1 : Fin 2) = 1 := hA_eig 1
    have hb0 : hB.isHermitian.eigenvalues₀ (0 : Fin 2) = 6 := hB_eig0
    have hb1 : hB.isHermitian.eigenvalues₀ (1 : Fin 2) = 1 := hB_eig1
    change (hA.isHermitian.eigenvalues₀ (0 : Fin 2) + hB.isHermitian.eigenvalues₀ (1 : Fin 2)) *
        (hA.isHermitian.eigenvalues₀ (1 : Fin 2) + hB.isHermitian.eigenvalues₀ (0 : Fin 2)) = 35
    rw [h0, h1, hb0, hb1]
    norm_num
  exact ⟨hA, hB, hcomm, hA_eig 0, hA_eig 1, hB_eig0, hB_eig1, hdet_sum, hprod, by linarith⟩

/-- **Indefinite $3 \times 3$ sharpness counterexample**: for $A = B = \mathrm{diag}(1, -2, -2)$
over `𝕜` (`[RCLike 𝕜]`), both matrices are Hermitian with eigenvalues $(1, -2, -2)$ and violate
$\alpha_2 + \beta_2 \ge 0$ ($\alpha_2 + \beta_2 = -4 < 0$), while
$\mathrm{Re}(\det(A + B)) = 32 > -4 = \prod_{i=0}^2 (\alpha_i + \beta_{2-i})$. -/
theorem not_fiedler_indefinite_fin_three (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![(1 : 𝕜), -2, -2]
    ∃ hA : A.IsHermitian,
      hA.eigenvalues₀ 0 = 1 ∧
      hA.eigenvalues₀ 1 = -2 ∧
      hA.eigenvalues₀ 2 = -2 ∧
      hA.eigenvalues₀ 2 + hA.eigenvalues₀ 2 < 0 ∧
      RCLike.re (A + A).det = 32 ∧
      (∏ i : Fin 3, (hA.eigenvalues₀ i + hA.eigenvalues₀ i.rev)) = -4 ∧
      (∏ i : Fin 3, (hA.eigenvalues₀ i + hA.eigenvalues₀ i.rev)) < RCLike.re (A + A).det := by
  intro A
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_eig : ∀ i : Fin (Fintype.card (Fin 3)),
      hA.eigenvalues₀ i = (![(1 : ℝ), -2, -2]) (Fin.cast (Fintype.card_fin 3) i) := by
    intro i
    have hcongr : A = diagonal fun j : Fin 3 ↦ ((![(1 : ℝ), -2, -2] j : ℝ) : 𝕜) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A, RCLike.ofReal_ofNat, RCLike.ofReal_neg]
    rw [IsHermitian.eigenvalues₀_congr hcongr hA (isHermitian_diagonal_ofReal _)]
    exact eigenvalues₀_diagonal_antitone (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num) _ i
  have hdet_sum : RCLike.re (A + A).det = 32 := by
    rw [Matrix.det_fin_three]; simp [A]; norm_num
  have hprod : (∏ i : Fin 3,
      (hA.eigenvalues₀ i + hA.eigenvalues₀ i.rev)) = -4 := by
    rw [Fin.prod_univ_three]
    have h0 : hA.eigenvalues₀ (0 : Fin 3) = 1 := hA_eig 0
    have h1 : hA.eigenvalues₀ (1 : Fin 3) = -2 := hA_eig 1
    have h2 : hA.eigenvalues₀ (2 : Fin 3) = -2 := hA_eig 2
    change (hA.eigenvalues₀ (0 : Fin 3) + hA.eigenvalues₀ (2 : Fin 3)) *
        (hA.eigenvalues₀ (1 : Fin 3) + hA.eigenvalues₀ (1 : Fin 3)) *
        (hA.eigenvalues₀ (2 : Fin 3) + hA.eigenvalues₀ (0 : Fin 3)) = -4
    rw [h0, h1, h2]
    norm_num
  have hneg : hA.eigenvalues₀ 2 + hA.eigenvalues₀ 2 < 0 := by
    have h2 : hA.eigenvalues₀ 2 = -2 := hA_eig 2
    rw [h2]; norm_num
  exact ⟨hA, hA_eig 0, hA_eig 1, hA_eig 2, hneg, hdet_sum, hprod, by linarith⟩

end Witnesses

end Matrix
