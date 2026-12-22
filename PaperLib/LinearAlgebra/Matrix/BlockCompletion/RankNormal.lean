module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.FiniteDimensional.RankNormalForm

/-!
# Common Subspace Complements, Rank Normal Form, Zelinsky's Theorem, and Affine Rank Probability

Reusable linear-algebraic infrastructure for block matrix completion over arbitrary and finite
fields: common complements for equal-dimension subspaces over any division ring, canonical
rectangular rank normal form over any field, Zelinsky's sum-of-two-units theorem and simultaneous
basis shifts, and exact and lower-bounded affine matrix rank probabilities over finite fields.

## Main declarations

* Common complements: `Submodule.exists_isCompl_and_isCompl`, `Submodule.commonComplement`,
  `Submodule.isCompl_left_commonComplement`, `Submodule.isCompl_right_commonComplement`,
  `Submodule.finrank_commonComplement`, `Submodule.exists_isCompl_and_isCompl_rat_fin_two`.
* Rank normal form: `Matrix.rankNormalForm`, `Matrix.rankNormalForm_def`,
  `Matrix.rankNormalForm_apply`, `Matrix.rankNormalForm_transpose`,
  `Matrix.rankNormalForm_submatrix_finSumFinEquiv`, `Matrix.rankNormalForm_rank`,
  `Matrix.rank_mul_left_of_isUnit`, `Matrix.rank_mul_right_of_isUnit`, `Matrix.rank_fromCols_comm`,
  `Matrix.exists_isUnit_mul_mul_eq_rankNormalForm`.
* Zelinsky's theorem: `Matrix.exists_isUnit_add_isUnit`,
  `Matrix.exists_isUnit_add_isUnit_of_fintype`, `Matrix.exists_det_add_ne_zero_and_det_add_ne_zero`,
  `exists_basis_add_and_basis_add`, `Matrix.not_exists_isUnit_add_isUnit_fin_one_zmod_two`.
* Affine rank probability: `Matrix.affineRankProb`, `Matrix.affineRankProb_def`,
  `Matrix.affineRankProb_eq_card_filter_div`, `Matrix.affineRankProb_nonneg`,
  `Matrix.affineRankProb_le_one`, `Matrix.affineRankProb_mul_left_right`,
  `Matrix.affineRankProb_submatrix_equiv`, `Matrix.affineRankProb_rankNormalForm`,
  `Matrix.one_sub_pow_div_lt_affineRankProb`, `Matrix.one_half_lt_affineRankProb`,
  `Matrix.exists_of_half_lt_affineRankProb`, `Matrix.affineRankProb_zero_one_zmod_two`.
-/

@[expose] public section

section CommonComplement

open Module

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

private lemma exists_not_mem_two_proper {W₁ W₂ : Submodule k V} (h₁ : W₁ ≠ ⊤) (h₂ : W₂ ≠ ⊤) :
    ∃ v : V, v ∉ W₁ ∧ v ∉ W₂ := by
  have ex : ∀ W : Submodule k V, W ≠ ⊤ → ∃ v : V, v ∉ W := fun W hW ↦ by
    by_contra h; push Not at h; exact hW (Submodule.eq_top_iff'.mpr h)
  by_cases h12 : W₁ ≤ W₂
  · obtain ⟨v, hv⟩ := ex W₂ h₂; exact ⟨v, fun h ↦ hv (h12 h), hv⟩
  · by_cases h21 : W₂ ≤ W₁
    · obtain ⟨v, hv⟩ := ex W₁ h₁; exact ⟨v, hv, fun h ↦ hv (h21 h)⟩
    · obtain ⟨x, hx1, hx2⟩ := not_le_iff_exists_mem_notMem.mp h12
      obtain ⟨y, hy2, hy1⟩ := not_le_iff_exists_mem_notMem.mp h21
      exact ⟨x + y,
        fun hxy ↦ hy1 (by simpa only [add_sub_cancel_left] using W₁.sub_mem hxy hx1),
        fun hxy ↦ hx2 (by simpa only [add_sub_cancel_right] using W₂.sub_mem hxy hy2)⟩

private lemma disjoint_span_singleton_of_not_mem {W : Submodule k V} {v : V} (hv : v ∉ W) :
    Disjoint W (k ∙ v) := by
  rw [Submodule.disjoint_def]; intro x hxW hxv
  rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · exact absurd (by simpa only [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hxW) hv

private lemma finrank_sup_span_singleton_of_not_mem [FiniteDimensional k V]
    {W : Submodule k V} {v : V} (hv : v ∉ W) : finrank k ↥(W ⊔ (k ∙ v)) = finrank k W + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (k ∙ v)
  rwa [(disjoint_span_singleton_of_not_mem hv).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (fun h0 : v = 0 ↦ hv (h0 ▸ W.zero_mem))] at hsum

private lemma isCompl_sup_span_singleton {W U' : Submodule k V} {v : V}
    (hv : v ∉ W) (hcompl : IsCompl (W ⊔ (k ∙ v)) U') : IsCompl W ((k ∙ v) ⊔ U') := by
  refine ⟨?_, by rw [codisjoint_iff, ← sup_assoc]; exact hcompl.codisjoint.eq_top⟩
  rw [Submodule.disjoint_def]; intro x hxW hxU
  rcases Submodule.mem_sup.mp hxU with ⟨y, hy, u, hu, rfl⟩
  have hu0 : u = 0 := Submodule.disjoint_def.mp hcompl.disjoint u
    (by simpa only [add_sub_cancel_left] using
      Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hy)) hu
  subst hu0; rw [add_zero] at hxW ⊢
  exact Submodule.disjoint_def.mp (disjoint_span_singleton_of_not_mem hv) y hxW hy

namespace Submodule

/-- Any two equal-dimension subspaces of a finite-dimensional vector space $V$ over a division
ring $k$ admit a common complementary subspace in $V$. -/
theorem exists_isCompl_and_isCompl [FiniteDimensional k V] {W₁ W₂ : Submodule k V}
    (h : finrank k W₁ = finrank k W₂) : ∃ U : Submodule k V, IsCompl W₁ U ∧ IsCompl W₂ U := by
  suffices ∀ d : ℕ, ∀ W₁ W₂ : Submodule k V,
      finrank k W₁ = finrank k W₂ → finrank k V - finrank k W₁ = d →
      ∃ U : Submodule k V, IsCompl W₁ U ∧ IsCompl W₂ U from
    this (finrank k V - finrank k W₁) W₁ W₂ h rfl
  intro d; induction d with
  | zero =>
    intro W₁ W₂ hdim hsub
    have h1 : finrank k W₁ = finrank k V := le_antisymm (Submodule.finrank_le W₁) (by omega)
    exact ⟨⊥, by rw [Submodule.eq_top_of_finrank_eq h1]; exact isCompl_top_bot,
      by rw [Submodule.eq_top_of_finrank_eq (hdim.symm.trans h1)]; exact isCompl_top_bot⟩
  | succ d ih =>
    intro W₁ W₂ hdim hsub
    obtain ⟨v, hv1, hv2⟩ := exists_not_mem_two_proper
      (fun htop : W₁ = ⊤ ↦ by rw [htop, finrank_top] at hsub; omega)
      (fun htop : W₂ = ⊤ ↦ by rw [htop, finrank_top] at hdim; omega)
    obtain ⟨U', hU1, hU2⟩ := ih (W₁ ⊔ (k ∙ v)) (W₂ ⊔ (k ∙ v))
      (by rw [finrank_sup_span_singleton_of_not_mem hv1,
        finrank_sup_span_singleton_of_not_mem hv2, hdim])
      (by rw [finrank_sup_span_singleton_of_not_mem hv1]; omega)
    exact ⟨(k ∙ v) ⊔ U', isCompl_sup_span_singleton hv1 hU1, isCompl_sup_span_singleton hv2 hU2⟩

/-- Chosen common complement for equal-dimension subspaces $W_1, W_2 \le V$ over a division
ring $k$. -/
noncomputable def commonComplement [FiniteDimensional k V] (W₁ W₂ : Submodule k V)
    (h : finrank k W₁ = finrank k W₂) : Submodule k V :=
  (exists_isCompl_and_isCompl h).choose

/-- `Submodule.commonComplement` is complementary to the first subspace $W_1$. -/
theorem isCompl_left_commonComplement [FiniteDimensional k V] (W₁ W₂ : Submodule k V)
    (h : finrank k W₁ = finrank k W₂) : IsCompl W₁ (W₁.commonComplement W₂ h) :=
  (exists_isCompl_and_isCompl h).choose_spec.1

/-- `Submodule.commonComplement` is complementary to the second subspace $W_2$. -/
theorem isCompl_right_commonComplement [FiniteDimensional k V] (W₁ W₂ : Submodule k V)
    (h : finrank k W₁ = finrank k W₂) : IsCompl W₂ (W₁.commonComplement W₂ h) :=
  (exists_isCompl_and_isCompl h).choose_spec.2

/-- The dimension of `Submodule.commonComplement` equals $\dim_k V - \dim_k W_1$. -/
theorem finrank_commonComplement [FiniteDimensional k V] (W₁ W₂ : Submodule k V)
    (h : finrank k W₁ = finrank k W₂) :
    finrank k (W₁.commonComplement W₂ h) = finrank k V - finrank k W₁ := by
  have := Submodule.finrank_add_eq_of_isCompl (W₁.isCompl_left_commonComplement W₂ h); omega

end Submodule

end CommonComplement

section RankNormalForm

open Module

namespace Matrix

/-- The canonical $m \times n$ rank-$r$ normal-form matrix having `1` on its first $r$ diagonal
positions and `0` elsewhere. -/
def rankNormalForm (F : Type*) [Zero F] [One F] (m n r : ℕ) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then 1 else 0

/-- Definitional unfolding of `Matrix.rankNormalForm`. -/
theorem rankNormalForm_def (F : Type*) [Zero F] [One F] (m n r : ℕ) :
    rankNormalForm F m n r = Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then 1 else 0 := rfl

@[simp, grind =]
theorem rankNormalForm_apply (F : Type*) [Zero F] [One F] (m n r : ℕ) (i : Fin m) (j : Fin n) :
    rankNormalForm F m n r i j = if i.val = j.val ∧ i.val < r then 1 else 0 := rfl

/-- Transposing `Matrix.rankNormalForm` swaps row and column dimensions while preserving $r$. -/
theorem rankNormalForm_transpose (F : Type*) [Zero F] [One F] (m n r : ℕ) :
    (rankNormalForm F m n r)ᵀ = rankNormalForm F n m r := by
  ext i j; simp only [transpose_apply, rankNormalForm_apply]
  by_cases h : j.val = i.val <;> simp [h, Ne.symm]

/-- Reindexing `Matrix.rankNormalForm` via `finSumFinEquiv` yields `Matrix.fromBlocks 1 0 0 0`
when $r \le m$ and $r \le n$. -/
theorem rankNormalForm_submatrix_finSumFinEquiv (F : Type*) [Zero F] [One F]
    {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) :
    (rankNormalForm F m n r).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))) =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 0 := by
  ext i j; cases i with
  | inl i => cases j with
    | inl j => simp [Matrix.one_apply, Fin.ext_iff, i.isLt]
    | inr j => simp [show i.val ≠ r + j.val by omega]
  | inr i => cases j <;> simp [show ¬ (r + i.val < r) by omega]

/-- Over a commutative semiring with the strong rank condition, `Matrix.rankNormalForm` has rank
$r$ whenever $r \le \min(m, n)$. -/
theorem rankNormalForm_rank {F : Type*} [CommSemiring F] [StrongRankCondition F]
    {m n r : ℕ} (hr : r ≤ min m n) : (rankNormalForm F m n r).rank = r := by
  have hm : r ≤ m := le_trans hr (min_le_left m n)
  have hn : r ≤ n := le_trans hr (min_le_right m n)
  let M : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (n - r)) F :=
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 0
  rw [← rank_submatrix (rankNormalForm F m n r)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))),
    rankNormalForm_submatrix_finSumFinEquiv F hm hn]
  apply le_antisymm
  · let s : Finset (Fin r ⊕ Fin (m - r)) := Finset.univ.image Sum.inl
    simpa [s, Finset.card_image_of_injective _ Sum.inl_injective] using
      rank_le_card_of_support_subset M s fun i hi ↦ by
        cases i with
        | inl i => exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        | inr i => exact absurd (by ext j; cases j <;> simp [M]) hi
  · simpa [show M.submatrix Sum.inl Sum.inl = 1 by ext i j; simp [M], rank_one] using
      rank_submatrix_le M Sum.inl Sum.inl

/-- Left multiplication by an invertible square matrix preserves matrix rank over any commutative
ring. -/
theorem rank_mul_left_of_isUnit {m n F : Type*} [CommRing F] [Fintype m] [DecidableEq m]
    [Finite n] {X : Matrix m m F} (hX : IsUnit X) (A : Matrix m n F) : (X * A).rank = A.rank :=
  rank_mul_eq_right_of_isUnit_det X A ((isUnit_iff_isUnit_det X).mp hX)

/-- Right multiplication by an invertible square matrix preserves matrix rank over any commutative
ring. -/
theorem rank_mul_right_of_isUnit {m n F : Type*} [CommRing F] [Fintype n] [DecidableEq n]
    (A : Matrix m n F) {Y : Matrix n n F} (hY : IsUnit Y) : (A * Y).rank = A.rank :=
  rank_mul_eq_left_of_isUnit_det Y A ((isUnit_iff_isUnit_det Y).mp hY)

/-- Swapping the two column blocks of `Matrix.fromCols` preserves matrix rank over any
commutative semiring. -/
theorem rank_fromCols_comm {m n₁ n₂ F : Type*} [CommSemiring F]
    (A : Matrix m n₁ F) (B : Matrix m n₂ F) :
    (Matrix.fromCols A B).rank = (Matrix.fromCols B A).rank := by
  rw [← show (Matrix.fromCols B A).submatrix (Equiv.refl m) (Equiv.sumComm n₁ n₂) =
    Matrix.fromCols A B by ext i j; cases j <;> simp, rank_submatrix]

/-- Every $m \times n$ matrix $A$ over a field $F$ is equivalent via left and right multiplication
by invertible square matrices to `Matrix.rankNormalForm F m n A.rank`. -/
theorem exists_isUnit_mul_mul_eq_rankNormalForm {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ∃ X : Matrix (Fin m) (Fin m) F, ∃ Y : Matrix (Fin n) (Fin n) F,
      IsUnit X ∧ IsUnit Y ∧ X * A * Y = rankNormalForm F m n A.rank := by
  obtain ⟨P, Q, hPQ⟩ := LinearMap.exists_rank_normal_form A.mulVecLin
  let eP : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    P.trans (LinearEquiv.funCongrLeft F F (finCongr (Module.finrank_fin_fun F)).symm)
  let eQ : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    Q.trans (LinearEquiv.funCongrLeft F F (finCongr (Module.finrank_fin_fun F)).symm)
  let X : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' eQ.toLinearMap
  let Y : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' eP.symm.toLinearMap
  have hX : IsUnit X := ⟨⟨X, LinearMap.toMatrix' eQ.symm.toLinearMap, by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id], by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩, rfl⟩
  have hY : IsUnit Y := ⟨⟨Y, LinearMap.toMatrix' eP.toLinearMap, by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id], by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩, rfl⟩
  refine ⟨X, Y, hX, hY, ?_⟩
  ext i j
  rw [rankNormalForm_apply, ← A.finrank_range_mulVecLin]
  have hmul : (X * A * Y).mulVecLin = eQ.toLinearMap ∘ₗ A.mulVecLin ∘ₗ eP.symm.toLinearMap := by
    simp only [X, Y, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.comp_assoc]
  have hentry : (X * A * Y) i j = eQ (A.mulVecLin (eP.symm (Pi.single j (1 : F)))) i := by
    have h1 : (X * A * Y) i j = (X * A * Y).mulVecLin (Pi.single j (1 : F)) i := by
      generalize X * A * Y = M; simp [Matrix.mulVec_single]
    rw [h1, hmul]; rfl
  rw [hentry]
  change Q (A.mulVecLin (eP.symm (Pi.single j (1 : F))))
    ((finCongr (Module.finrank_fin_fun F)).symm i) = _
  rw [hPQ]
  have hval : ((finCongr (Module.finrank_fin_fun F)).symm i).val = i.val := rfl
  by_cases hi : i.val < finrank F (LinearMap.range A.mulVecLin)
  · have hi' : ((finCongr (Module.finrank_fin_fun F)).symm i).val <
        finrank F (LinearMap.range A.mulVecLin) := hval.symm ▸ hi
    simp only [hi', ↓reduceDIte]
    have hi_lt_n : i.val < n := by
      have := A.finrank_range_mulVecLin; have := A.rank_le_width; omega
    have hEq : P (eP.symm (Pi.single j (1 : F)))
        ⟨((finCongr (Module.finrank_fin_fun F)).symm i).val,
          lt_of_lt_of_le hi' (LinearMap.finrank_range_le A.mulVecLin)⟩ =
        (Pi.single j (1 : F) : Fin n → F) ⟨i.val, hi_lt_n⟩ := by
      simp [eP]
    rw [hEq, Pi.single_apply]
    by_cases hij : i.val = j.val
    · have hj : j.val < finrank F (LinearMap.range A.mulVecLin) := hij ▸ hi
      simp [hij, hj]
    · simp [Fin.ext_iff, hij]
  · have hi' : ¬ ((finCongr (Module.finrank_fin_fun F)).symm i).val <
        finrank F (LinearMap.range A.mulVecLin) := hval.symm ▸ hi
    simp only [hi', hi, and_false, ↓reduceDIte, ↓reduceIte]

end Matrix

end RankNormalForm

section Zelinsky

open Module

namespace Matrix

private lemma exists_ne_zero_ne_one_of_two_lt_enatCard {F : Type*} [Field F]
    (hF : 2 < ENat.card F) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra h; push Not at h
  have hinj : Function.Injective (fun x : F ↦ decide (x = 0)) := fun x y hxy ↦ by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  exact not_lt_of_ge ((by rw [ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl :
    ENat.card Bool = 2) ▸ ENat.card_le_card_of_injective hinj) hF

private lemma isUnit_neg_one {n F : Type*} [Ring F] [Fintype n] [DecidableEq n] :
    IsUnit (-1 : Matrix n n F) := ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩

private lemma isUnit_fromBlocks_zero {n₁ n₂ F : Type*} [Field F]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A : Matrix n₁ n₁ F} {D : Matrix n₂ n₂ F} (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (Matrix.fromBlocks A 0 0 D) := by
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det A).mp hA).mul ((isUnit_iff_isUnit_det D).mp hD)

private lemma exists_isUnit_add_isUnit_one_fin_two (F : Type*) [Field F] :
    ∃ U V : Matrix (Fin 2) (Fin 2) F, IsUnit U ∧ IsUnit V ∧ U + V = 1 :=
  ⟨Matrix.of ![![1, 1], ![1, 0]], Matrix.of ![![0, -1], ![-1, 1]],
    by rw [isUnit_iff_isUnit_det, det_fin_two]; simp,
    by rw [isUnit_iff_isUnit_det, det_fin_two]; simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma exists_isUnit_add_isUnit_one_of_two_le (F : Type*) [Field F] :
    ∀ r : ℕ, 2 ≤ r → ∃ U V : Matrix (Fin r) (Fin r) F, IsUnit U ∧ IsUnit V ∧ U + V = 1
  | 2, _ => exists_isUnit_add_isUnit_one_fin_two F
  | 3, _ => ⟨Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 0]],
      Matrix.of ![![0, -1, 0], ![0, 0, -1], ![-1, 0, 1]],
      by rw [isUnit_iff_isUnit_det, det_fin_three]; simp,
      by rw [isUnit_iff_isUnit_det, det_fin_three]; simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  | r + 4, _ => by
    obtain ⟨U₁, V₁, hU₁, hV₁, h1⟩ := exists_isUnit_add_isUnit_one_fin_two F
    obtain ⟨U₂, V₂, hU₂, hV₂, h2'⟩ := exists_isUnit_add_isUnit_one_of_two_le F (r + 2) (by omega)
    let φ := Matrix.reindexRingEquiv F
      (finSumFinEquiv.trans (finCongr (by omega : 2 + (r + 2) = r + 4)))
    refine ⟨φ (Matrix.fromBlocks U₁ 0 0 U₂), φ (Matrix.fromBlocks V₁ 0 0 V₂),
      (isUnit_fromBlocks_zero hU₁ hU₂).map φ, (isUnit_fromBlocks_zero hV₁ hV₂).map φ, ?_⟩
    rw [← map_add, fromBlocks_add, h1, h2', add_zero, add_zero, fromBlocks_one, map_one]

private lemma exists_isUnit_add_isUnit_pad_zero {F : Type*} [Field F] {k n r : ℕ}
    (hkn : k ≤ n) (hrk : r ≤ k)
    (hk : ∃ U V : Matrix (Fin k) (Fin k) F, IsUnit U ∧ IsUnit V ∧ U + V = rankNormalForm F k k r) :
    ∃ U V : Matrix (Fin n) (Fin n) F, IsUnit U ∧ IsUnit V ∧ U + V = rankNormalForm F n n r := by
  obtain ⟨Uk, Vk, hUk, hVk, hUVk⟩ := hk
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
  let φ := Matrix.reindexRingEquiv F e
  refine ⟨φ (Matrix.fromBlocks Uk 0 0 1), φ (Matrix.fromBlocks Vk 0 0 (-1)),
    (isUnit_fromBlocks_zero hUk isUnit_one).map φ,
    (isUnit_fromBlocks_zero hVk isUnit_neg_one).map φ, ?_⟩
  rw [← map_add, fromBlocks_add, hUVk, add_zero, add_zero, add_neg_cancel]
  apply φ.symm.injective; rw [RingEquiv.symm_apply_apply]; ext i j
  cases i with
  | inl i => cases j with
    | inl j => simp [φ, e]
    | inr j => simp [φ, e, show i.val ≠ k + j.val by omega]
  | inr i => cases j <;> simp [φ, e, show ¬ (k + i.val < r) by omega]

private lemma exists_isUnit_add_isUnit_rankNormalForm {F : Type*} [Field F] {n r : ℕ}
    (hr : r ≤ n) (h : 2 < ENat.card F ∨ n ≠ 1) :
    ∃ U V : Matrix (Fin n) (Fin n) F, IsUnit U ∧ IsUnit V ∧ U + V = rankNormalForm F n n r := by
  rcases h with hF | hn
  · obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one_of_two_lt_enatCard hF
    have hdiag : ∀ w : Fin n → F, (∀ i, w i ≠ 0) → IsUnit (Matrix.diagonal w) := fun w hw ↦ by
      rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hw i
    refine ⟨Matrix.diagonal fun i ↦ if i.val < r then c else 1,
      Matrix.diagonal fun i ↦ if i.val < r then 1 - c else -1,
      hdiag _ fun i ↦ by split_ifs <;> simp [hc0],
      hdiag _ fun i ↦ by split_ifs <;> simp [sub_ne_zero.mpr (Ne.symm hc1)], ?_⟩
    ext i j; simp only [rankNormalForm_apply]
    by_cases hij : i = j
    · subst hij; by_cases hir : i.val < r <;> simp [hir]
    · simp [hij, Fin.val_ne_of_ne hij]
  · by_cases hr0 : r = 0
    · subst hr0; exact ⟨1, -1, isUnit_one, isUnit_neg_one, by ext i j; simp⟩
    · by_cases hr1 : r = 1
      · subst hr1
        exact exists_isUnit_add_isUnit_pad_zero (by omega) (by omega)
          ⟨Matrix.of ![![1, 1], ![1, 0]], Matrix.of ![![0, -1], ![-1, 0]],
            by rw [isUnit_iff_isUnit_det, det_fin_two]; simp,
            by rw [isUnit_iff_isUnit_det, det_fin_two]; simp,
            by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      · refine exists_isUnit_add_isUnit_pad_zero hr (le_refl r) ?_
        obtain ⟨Ur, Vr, hUr, hVr, hUVr⟩ := exists_isUnit_add_isUnit_one_of_two_le F r (by omega)
        exact ⟨Ur, Vr, hUr, hVr, hUVr.trans (by
          ext i j; simp [Matrix.one_apply, Fin.ext_iff, i.isLt])⟩

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Zelinsky's sum-of-two-units theorem: over any field $F$, every square matrix indexed by a
finite type $\iota$ with $|F| > 2$ or $|\iota| \ne 1$ is a sum of two invertible matrices. -/
theorem exists_isUnit_add_isUnit (h : 2 < ENat.card F ∨ Fintype.card ι ≠ 1) (M : Matrix ι ι F) :
    ∃ U V : Matrix ι ι F, IsUnit U ∧ IsUnit V ∧ U + V = M := by
  let φ := Matrix.reindexRingEquiv F (Fintype.equivFin ι)
  obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm (φ M)
  obtain ⟨U₀, V₀, hU₀, hV₀, hUV₀⟩ :=
    exists_isUnit_add_isUnit_rankNormalForm (φ M).rank_le_height h
  refine ⟨φ.symm (uX⁻¹.val * U₀ * uY⁻¹.val), φ.symm (uX⁻¹.val * V₀ * uY⁻¹.val),
    (((uX⁻¹).isUnit.mul hU₀).mul (uY⁻¹).isUnit).map φ.symm,
    (((uX⁻¹).isUnit.mul hV₀).mul (uY⁻¹).isUnit).map φ.symm, ?_⟩
  rw [← map_add, show uX⁻¹.val * U₀ * uY⁻¹.val + uX⁻¹.val * V₀ * uY⁻¹.val = φ M by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hUV₀, ← hXY, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one],
    RingEquiv.symm_apply_apply]

/-- Finite-field convenience form of `Matrix.exists_isUnit_add_isUnit` using `Fintype.card F`. -/
theorem exists_isUnit_add_isUnit_of_fintype [Fintype F]
    (h : 2 < Fintype.card F ∨ Fintype.card ι ≠ 1) (M : Matrix ι ι F) :
    ∃ U V : Matrix ι ι F, IsUnit U ∧ IsUnit V ∧ U + V = M :=
  exists_isUnit_add_isUnit
    (h.imp (fun hF ↦ by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hF) id) M

/-- Over any field $F$ and finite index type $\iota$ with $|F| > 2$ or $|\iota| \ne 1$, any two
square matrices $A, B$ admit a common additive shift $C$ making both $A + C$ and $B + C$
invertible. -/
theorem exists_det_add_ne_zero_and_det_add_ne_zero
    (h : 2 < ENat.card F ∨ Fintype.card ι ≠ 1) (A B : Matrix ι ι F) :
    ∃ C : Matrix ι ι F, (A + C).det ≠ 0 ∧ (B + C).det ≠ 0 := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_isUnit_add_isUnit h (A - B)
  refine ⟨U - A, by
    rw [add_sub_cancel]; exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U).mp hU), ?_⟩
  rw [show B + (U - A) = -V by rw [show B + (U - A) = U - (A - B) by abel, ← hUV]; abel]
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det (-V)).mp hV.neg)

end Matrix

/-- Over any field $F$ and finite index type $\iota$ with $|F| > 2$ or $|\iota| \ne 1$, any two
families $v, w : \iota \to (\iota \to F)$ admit a common additive shift $z$ such that both
$i \mapsto v_i + z_i$ and $i \mapsto w_i + z_i$ form bases of $\iota \to F$. -/
theorem exists_basis_add_and_basis_add {ι F : Type*} [Field F] [Fintype ι]
    (h : 2 < ENat.card F ∨ Fintype.card ι ≠ 1) (v w : ι → (ι → F)) :
    ∃ (z : ι → (ι → F)) (b₁ b₂ : Module.Basis ι F (ι → F)),
      (⇑b₁ = fun i ↦ v i + z i) ∧ (⇑b₂ = fun i ↦ w i + z i) := by
  classical
  obtain ⟨C, hAC, hBC⟩ :=
    Matrix.exists_det_add_ne_zero_and_det_add_ne_zero h (Matrix.of v) (Matrix.of w)
  have mkBasis : ∀ M : Matrix ι ι F, M.det ≠ 0 →
      ∃ b : Module.Basis ι F (ι → F), ⇑b = fun i ↦ M i := fun M hM ↦ by
    have hli : LinearIndependent F M.row := by
      rw [← Matrix.vecMul_injective_iff]; intro x y hxy
      exact Matrix.mulVec_injective_of_det_ne_zero (M := M.transpose)
        (by simpa only [Matrix.det_transpose] using hM)
        (by simpa only [Matrix.mulVec_transpose] using hxy)
    exact ⟨Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Module.finrank_fintype_fun_eq_card])).ge,
      by ext i j; simp [Module.Basis.coe_mk]⟩
  obtain ⟨b₁, hb₁⟩ := mkBasis (Matrix.of v + C) hAC
  obtain ⟨b₂, hb₂⟩ := mkBasis (Matrix.of w + C) hBC
  exact ⟨fun i ↦ C i, b₁, b₂, hb₁, hb₂⟩

end Zelinsky

section AffineRankProb

open Module

namespace Matrix

private lemma card_filter_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : α ≃ β) (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ by simpa using (h a).mp (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun b hb ↦ ⟨e.symm b, by simpa using (h (e.symm b)).mpr (by
      simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hb).2), e.apply_symm_apply b⟩)

section BasicAPI

variable {m n F : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Field F] [Fintype F]

/-- Over a finite field $F$, `Matrix.affineRankProb R S` is the probability (in $\mathbb{Q}$)
that $R + S Z$ has full row rank $|m|$ for a uniformly random matrix $Z \in F^{m \times n}$. -/
noncomputable def affineRankProb (R : Matrix m n F) (S : Matrix m m F) : ℚ :=
  ((Finset.univ.filter fun Z : Matrix m n F ↦ (R + S * Z).rank = Fintype.card m).card : ℚ) /
    (Fintype.card (Matrix m n F) : ℚ)

/-- Definitional unfolding of `Matrix.affineRankProb`. -/
theorem affineRankProb_def (R : Matrix m n F) (S : Matrix m m F) :
    affineRankProb R S =
      ((Finset.univ.filter fun Z : Matrix m n F ↦ (R + S * Z).rank = Fintype.card m).card : ℚ) /
        (Fintype.card (Matrix m n F) : ℚ) := rfl

/-- Explicit cardinality-over-power expression for `Matrix.affineRankProb`. -/
theorem affineRankProb_eq_card_filter_div (R : Matrix m n F) (S : Matrix m m F) :
    affineRankProb R S =
      ((Finset.univ.filter fun Z : Matrix m n F ↦ (R + S * Z).rank = Fintype.card m).card : ℚ) /
        (Fintype.card F : ℚ) ^ (Fintype.card m * Fintype.card n) := by
  rw [affineRankProb_def, show Fintype.card (Matrix m n F) =
      Fintype.card F ^ (Fintype.card m * Fintype.card n) by
    change Fintype.card (m → n → F) = _
    rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm], Nat.cast_pow]

/-- `Matrix.affineRankProb` is always nonnegative. -/
theorem affineRankProb_nonneg (R : Matrix m n F) (S : Matrix m m F) : 0 ≤ affineRankProb R S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `Matrix.affineRankProb` is always at most $1$. -/
theorem affineRankProb_le_one (R : Matrix m n F) (S : Matrix m m F) : affineRankProb R S ≤ 1 := by
  rw [affineRankProb_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- `Matrix.affineRankProb` is invariant under $(R, S) \mapsto (X R, X S Y)$ for invertible
square matrices $X, Y$. -/
theorem affineRankProb_mul_left_right (R : Matrix m n F) (S : Matrix m m F)
    {X Y : Matrix m m F} (hX : IsUnit X) (hY : IsUnit Y) :
    affineRankProb (X * R) (X * S * Y) = affineRankProb R S := by
  rw [affineRankProb_def, affineRankProb_def]; congr 2; obtain ⟨uY, rfl⟩ := hY
  let e : Matrix m n F ≃ Matrix m n F :=
    { toFun := (uY.val * ·), invFun := (uY⁻¹.val * ·),
      left_inv := fun Z ↦ by simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
      right_inv := fun Z ↦ by simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] }
  refine card_filter_congr_equiv e fun Z ↦ ?_
  rw [show X * R + X * S * uY.val * Z = X * (R + S * e Z) by
    simp only [e, Equiv.coe_fn_mk, Matrix.mul_add, Matrix.mul_assoc], rank_mul_left_of_isUnit hX]

/-- `Matrix.affineRankProb` is invariant under reindexing rows and columns by equivalences. -/
theorem affineRankProb_submatrix_equiv {m' n' : Type*}
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (R : Matrix m n F) (S : Matrix m m F) (em : m' ≃ m) (en : n' ≃ n) :
    affineRankProb (R.submatrix em en) (S.submatrix em em) = affineRankProb R S := by
  rw [affineRankProb_def, affineRankProb_def,
    show Fintype.card (Matrix m' n' F) = Fintype.card (Matrix m n F) from
      Fintype.card_congr (Equiv.arrowCongr em (Equiv.arrowCongr en (Equiv.refl F)))]; congr 2
  let e : Matrix m' n' F ≃ Matrix m n F :=
    { toFun := fun Z ↦ Z.submatrix em.symm en.symm, invFun := fun Z ↦ Z.submatrix em en,
      left_inv := fun Z ↦ by ext i j; simp, right_inv := fun Z ↦ by ext i j; simp }
  refine card_filter_congr_equiv e fun Z ↦ ?_
  rw [← rank_submatrix (R + S * e Z) em en,
    show (R + S * e Z).submatrix em en = R.submatrix em en + S.submatrix em em * Z by
      ext i j; simp [e, Matrix.mul_apply, ← Equiv.sum_comp em], Fintype.card_congr em]

end BasicAPI

private lemma sum_smul_mkQ_eq_zero_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (U : Submodule F V) (c : ι → F) (u : ι → V) :
    (∑ i, c i • U.mkQ (u i) = 0) ↔ (∑ i, c i • u i ∈ U) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]; simp [map_smul]

private lemma linearIndependent_mkQ_cons_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} (W : Submodule F V) (v₀ : V) (v' : Fin k → V) :
    LinearIndependent F (W.mkQ ∘ Fin.cons v₀ v') ↔
      v₀ ∉ W ∧ LinearIndependent F ((W ⊔ (F ∙ v₀)).mkQ ∘ v') := by
  simp only [Fintype.linearIndependent_iff, Function.comp_apply, sum_smul_mkQ_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun hv₀ ↦ one_ne_zero
      (h (Fin.cons (1 : F) (0 : Fin k → F)) (by simp [Fin.sum_univ_succ, hv₀]) 0), fun d hd ↦ ?_⟩
    rcases Submodule.mem_sup.mp hd with ⟨w, hw, y, hy, heq⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
    exact fun j ↦ by
      simpa only [Fin.cons_succ] using h (Fin.cons (-a) d) (by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, ← heq]
        rwa [show -(a • v₀) + (w + a • v₀) = w by abel]) j.succ
  · rintro ⟨hv₀, h'⟩ c hc
    rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hsucc : ∀ j : Fin k, c j.succ = 0 := h' (fun j ↦ c j.succ) (by
      simpa only [add_sub_cancel_left] using Submodule.sub_mem _ (Submodule.mem_sup_left hc)
        (Submodule.mem_sup_right
          (Submodule.smul_mem _ (c 0) (Submodule.mem_span_singleton_self v₀))))
    refine Fin.cases (by_contra fun hne ↦ hv₀ (by
      simpa only [inv_smul_smul₀ hne] using
        W.smul_mem (c 0)⁻¹ (show c 0 • v₀ ∈ W by simpa [hsucc] using hc))) hsucc

private lemma card_linearIndependent_mkQ_comp {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] :
    ∀ (k : ℕ) (W : Submodule F V)
      [DecidablePred fun v : Fin k → V ↦ LinearIndependent F (W.mkQ ∘ v)],
      (Finset.univ.filter fun v : Fin k → V ↦ LinearIndependent F (W.mkQ ∘ v)).card =
        ∏ i : Fin k, (Fintype.card V - Fintype.card F ^ (finrank F W + i.val)) := by
  intro k; induction k with
  | zero =>
    intro W _
    rw [show (Finset.univ.filter fun v : Fin 0 → V ↦ LinearIndependent F (W.mkQ ∘ v)) =
      Finset.univ by ext v; simp, Finset.card_univ, Fin.prod_univ_zero]; exact Fintype.card_unique
  | succ k ih =>
    intro W _; classical
    let e : (Fin (k + 1) → V) ≃ (V × (Fin k → V)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p ↦ Fin.cons p.1 p.2,
        left_inv := fun v ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i,
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    rw [show (Finset.univ.filter fun v : Fin (k + 1) → V ↦ LinearIndependent F (W.mkQ ∘ v)).card =
        ∑ v₀ ∈ Finset.univ.filter (fun v₀ : V ↦ v₀ ∉ W),
          (Finset.univ.filter fun v' : Fin k → V ↦
            LinearIndependent F ((W ⊔ (F ∙ v₀)).mkQ ∘ v')).card by
      rw [← Finset.card_sigma]
      exact Finset.card_bij (fun v _ ↦ ⟨(e v).1, (e v).2⟩)
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hv ⊢
          exact (linearIndependent_mkQ_cons_iff W _ _).mp ((e.left_inv v).symm ▸ hv))
        (fun _ _ _ _ h ↦ e.injective
          (Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)))
        (fun ⟨v₀, v'⟩ h ↦ ⟨e.symm (v₀, v'), by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact (linearIndependent_mkQ_cons_iff W v₀ v').mpr h, by simp [e]⟩),
      Finset.sum_congr rfl fun v₀ hv₀ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
        rw [ih (W ⊔ (F ∙ v₀)), finrank_sup_span_singleton_of_not_mem hv₀],
      Finset.sum_const, smul_eq_mul,
      show (Finset.univ.filter (fun v₀ : V ↦ v₀ ∉ W)).card =
          Fintype.card V - Fintype.card F ^ finrank F W by
        have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun v₀ : V ↦ v₀ ∈ W)
        rw [Finset.card_univ, ← Fintype.card_subtype (fun v₀ : V ↦ v₀ ∈ W),
          Fintype.card_congr (finBasis F W).equivFun.toEquiv, Fintype.card_fun,
          Fintype.card_fin] at hcompl; omega, Fin.prod_univ_succ]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, show finrank F W + 1 + i.val = finrank F W + (i.val + 1) by omega]

/-- Exact product formula for `Matrix.affineRankProb` when $S$ is in rank normal form
`Matrix.rankNormalForm F r r m`: if $m \le r \le n$ and $[R \mid S]$ has full row rank $r$, then
$\mathbb{P}(\mathrm{rank}(R + S Z) = r) = \prod_{i=0}^{m-1}(1 - |F|^{r - m + i} / |F|^n)$. -/
theorem affineRankProb_rankNormalForm {F : Type*} [Field F] [Fintype F]
    {m r n : ℕ} (hmr : m ≤ r) (hrn : r ≤ n) (R : Matrix (Fin r) (Fin n) F)
    (hfull : (Matrix.fromCols R (rankNormalForm F r r m)).rank = r) :
    affineRankProb R (rankNormalForm F r r m) =
      ∏ i : Fin m, (1 - (Fintype.card F : ℚ) ^ (r - m + i.val) / (Fintype.card F : ℚ) ^ n) := by
  classical
  let eRow := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hmr))
  let botRows : Fin (r - m) → (Fin n → F) := fun j ↦ R (eRow (Sum.inr j))
  have hli_bot : LinearIndependent F botRows := by
    have hsub := (linearIndependent_iff_card_eq_finrank_span (R := F)
      (b := (Matrix.fromCols R (rankNormalForm F r r m)).row).mpr (by
        rw [Fintype.card_fin, Set.finrank,
          (Matrix.fromCols R (rankNormalForm F r r m)).finrank_span_range_row, hfull])).comp
      (fun j : Fin (r - m) ↦ eRow (Sum.inr j)) (eRow.injective.comp Sum.inr_injective)
    rw [Fintype.linearIndependent_iff] at hsub ⊢
    intro g hg; refine hsub g ?_; ext c; cases c with
    | inl c => simpa [botRows, Matrix.fromCols, Finset.sum_apply] using congrFun hg c
    | inr c =>
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, row_apply,
        fromCols_apply_inr, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [rankNormalForm_apply, show ¬ (eRow (Sum.inr j)).val < m by simp [eRow]]
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range botRows)
  have hrow_mul : ∀ (Z : Matrix (Fin r) (Fin n) F) (i : Fin r),
      (R + rankNormalForm F r r m * Z).row i = if i.val < m then R i + Z i else R i := fun Z i ↦ by
    ext j; change (R + rankNormalForm F r r m * Z) i j = (if i.val < m then R i + Z i else R i) j
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceIte, Pi.add_apply]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Fin.val_ne_of_ne hki.symm])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')]; simp [hi]
    · simp [hi]
  let equivZ : Matrix (Fin r) (Fin n) F ≃
      (Fin m → (Fin n → F)) × (Fin (r - m) → (Fin n → F)) :=
    { toFun := fun Z ↦
        (fun i ↦ R (eRow (Sum.inl i)) + Z (eRow (Sum.inl i)), fun j ↦ Z (eRow (Sum.inr j))),
      invFun := fun p ↦ Matrix.of fun i ↦
        match eRow.symm i with | Sum.inl k => p.1 k - R i | Sum.inr k => p.2 k,
      left_inv := fun Z ↦ by
        ext i j; simp only [of_apply]; cases h : eRow.symm i with
        | inl k => simp [show eRow (Sum.inl k) = i by rw [← h, Equiv.apply_symm_apply]]
        | inr k => simp [show eRow (Sum.inr k) = i by rw [← h, Equiv.apply_symm_apply]],
      right_inv := fun ⟨_, _⟩ ↦ by ext i j <;> simp [Equiv.symm_apply_apply] }
  have hrank_iff : ∀ Z : Matrix (Fin r) (Fin n) F,
      (R + rankNormalForm F r r m * Z).rank = Fintype.card (Fin r) ↔
        LinearIndependent F (W.mkQ ∘ (equivZ Z).1) := fun Z ↦ by
    rw [show (R + rankNormalForm F r r m * Z).rank = Fintype.card (Fin r) ↔
        LinearIndependent F (R + rankNormalForm F r r m * Z).row by
        rw [← finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
          eq_comm], Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    have hrow_inl : ∀ i : Fin m, (R + rankNormalForm F r r m * Z).row (eRow (Sum.inl i)) =
        (equivZ Z).1 i := fun i ↦ by
      simpa [equivZ, show (eRow (Sum.inl i)).val < m by simp [eRow]] using
        hrow_mul Z (eRow (Sum.inl i))
    have hrow_inr : ∀ j : Fin (r - m), (R + rankNormalForm F r r m * Z).row (eRow (Sum.inr j)) =
        botRows j := fun j ↦ by
      simpa [botRows, show ¬ (eRow (Sum.inr j)).val < m by simp [eRow]] using
        hrow_mul Z (eRow (Sum.inr j))
    constructor
    · intro h c hc
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
        ((sum_smul_mkQ_eq_zero_iff W c (equivZ Z).1).mp hc)
      exact fun i ↦ by
        simpa [Equiv.symm_apply_apply] using h
          (fun k ↦ match eRow.symm k with | Sum.inl j => c j | Sum.inr j => -d j)
          (by rw [← Equiv.sum_comp eRow]; simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply,
            hrow_inl, hrow_inr, neg_smul, Finset.sum_neg_distrib, hd, add_neg_cancel])
          (eRow (Sum.inl i))
    · intro h g hg
      rw [← Equiv.sum_comp eRow] at hg; simp only [Fintype.sum_sum_type, hrow_inl, hrow_inr] at hg
      have hleft : ∀ i : Fin m, g (eRow (Sum.inl i)) = 0 :=
        h _ ((sum_smul_mkQ_eq_zero_iff W _ _).mpr ((Submodule.mem_span_range_iff_exists_fun F).mpr
          ⟨fun j ↦ -g (eRow (Sum.inr j)), by
            simpa only [neg_smul, Finset.sum_neg_distrib] using
              (eq_neg_of_add_eq_zero_left hg).symm⟩))
      have hright : ∀ j : Fin (r - m), g (eRow (Sum.inr j)) = 0 :=
        Fintype.linearIndependent_iff.mp hli_bot _ (by simpa [hleft] using hg)
      intro k; rcases eRow.surjective k with ⟨x, rfl⟩
      cases x with | inl i => exact hleft i | inr j => exact hright j
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [affineRankProb_eq_card_filter_div,
    card_filter_congr_equiv (q := fun p ↦ LinearIndependent F (W.mkQ ∘ p.1)) equivZ hrank_iff,
    show (Finset.univ.filter fun p : (Fin m → Fin n → F) × (Fin (r - m) → Fin n → F) ↦
        LinearIndependent F (W.mkQ ∘ p.1)) =
      (Finset.univ.filter fun v : Fin m → Fin n → F ↦ LinearIndependent F (W.mkQ ∘ v)) ×ˢ
        Finset.univ by ext p; simp,
    Finset.card_product, Finset.card_univ, card_linearIndependent_mkQ_comp m W,
    finrank_span_eq_card hli_bot, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (Fin n → F) = Fintype.card F ^ n by rw [Fintype.card_fun, Fintype.card_fin],
    show Fintype.card (Fin (r - m) → (Fin n → F)) = Fintype.card F ^ ((r - m) * n) by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]]
  push_cast
  rw [show (Fintype.card F : ℚ) ^ (r * n) =
      ((Fintype.card F : ℚ) ^ n) ^ m * (Fintype.card F : ℚ) ^ ((r - m) * n) by
      rw [← pow_mul, mul_comm n m, ← pow_add, ← add_mul, Nat.add_sub_cancel' hmr],
    mul_div_mul_right _ _ (pow_ne_zero _ hq_pos.ne'),
    show ((Fintype.card F : ℚ) ^ n) ^ m = ∏ _i : Fin m, (Fintype.card F : ℚ) ^ n by simp,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega)), Nat.cast_pow, Nat.cast_pow,
      sub_div, div_self (pow_ne_zero n hq_pos.ne')]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
      (sub_nonneg.mpr (h1 j (Finset.mem_insert_self j s)))
    nlinarith [h0 j (Finset.mem_insert_self j s)]

section Bounds

variable {m n F : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Field F] [Fintype F]

/-- Over a finite field $F$, if $|m| \le |n|$ and $[R \mid S]$ has full row rank $|m|$, then
$1 - \frac{|F|^{|m|}}{|F|^{|n|}(|F| - 1)} < \mathrm{affineRankProb}(R, S)$. -/
theorem one_sub_pow_div_lt_affineRankProb (R : Matrix m n F) (S : Matrix m m F)
    (hmn : Fintype.card m ≤ Fintype.card n)
    (hfull : (Matrix.fromCols R S).rank = Fintype.card m) :
    1 - (Fintype.card F : ℚ) ^ Fintype.card m /
          ((Fintype.card F : ℚ) ^ Fintype.card n * ((Fintype.card F : ℚ) - 1)) <
      affineRankProb R S := by
  let r := Fintype.card m; let c := Fintype.card n
  let em := (Fintype.equivFin m).symm; let en := (Fintype.equivFin n).symm
  let R' := R.submatrix em en; let S' := S.submatrix em em
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm S'
  let k := S'.rank; have hkr : k ≤ r := S'.rank_le_height
  have hfull' : (Matrix.fromCols (X * R') (rankNormalForm F r r k)).rank = r := by
    rw [← hXY, ← show X * Matrix.fromCols R' S' *
          Matrix.fromBlocks (1 : Matrix (Fin c) (Fin c) F) 0 0 Y =
          Matrix.fromCols (X * R') (X * S' * Y) by
        ext i j; cases j <;> simp [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks,
          Fintype.sum_sum_type, Matrix.one_apply],
      rank_mul_right_of_isUnit _ (isUnit_fromBlocks_zero isUnit_one hY),
      rank_mul_left_of_isUnit hX,
      ← show (Matrix.fromCols R S).submatrix em (Equiv.sumCongr en em) = Matrix.fromCols R' S' by
        ext i j; cases j <;> simp [R', S'], rank_submatrix, hfull]
  rw [← affineRankProb_submatrix_equiv R S em en, ← affineRankProb_mul_left_right R' S' hX hY,
    hXY, affineRankProb_rankNormalForm hkr hmn (X * R') hfull']
  set q : ℚ := (Fintype.card F : ℚ)
  have hq2 : (2 : ℚ) ≤ q := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hqc_pos : (0 : ℚ) < q ^ c := pow_pos (by linarith) c
  have hweier := one_sub_sum_le_prod_one_sub Finset.univ (fun i : Fin k ↦ q ^ (r - k +
      i.val) / q ^ c)
    (fun i _ ↦ div_nonneg (pow_nonneg (by linarith) _) hqc_pos.le)
    (fun i _ ↦ (div_le_one hqc_pos).mpr (pow_le_pow_right₀ (by linarith) (by omega)))
  have hgeom : (q - 1) * ∑ i : Fin k, q ^ (r - k + i.val) = q ^ r - q ^ (r - k) := by
    rw [show ∑ i : Fin k, q ^ (r - k + i.val) = q ^ (r - k) * ∑ i ∈ Finset.range k, q ^ i by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ q ^ (r - k + i)) k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ pow_add q (r - k) i,
      show (q - 1) * (q ^ (r - k) * ∑ i ∈ Finset.range k, q ^ i) =
        q ^ (r - k) * ((∑ i ∈ Finset.range k, q ^ i) * (q - 1)) by ring,
      geom_sum_mul, mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hkr]
  have hsum_lt : ∑ i : Fin k, q ^ (r - k + i.val) / q ^ c < q ^ r / (q ^ c * (q - 1)) := by
    rw [show ∑ i : Fin k, q ^ (r - k + i.val) / q ^ c = (∑ i : Fin k, q ^ (r - k + i.val)) / q ^ c
        by simp only [div_eq_mul_inv, Finset.sum_mul],
      div_lt_div_iff₀ hqc_pos (mul_pos hqc_pos (by linarith)),
      show (∑ i : Fin k, q ^ (r - k + i.val)) * (q ^ c * (q - 1)) =
        q ^ c * (q ^ r - q ^ (r - k)) by rw [← hgeom]; ring]
    nlinarith [pow_pos (by linarith : (0 : ℚ) < q) (r - k)]
  linarith

/-- Over a finite field $F$, if $|m| \le |n|$, $[R \mid S]$ has full row rank $|m|$, and either
$|F| > 2$ or $|m| < |n|$, then $\mathrm{affineRankProb}(R, S) > 1/2$. -/
theorem one_half_lt_affineRankProb (R : Matrix m n F) (S : Matrix m m F)
    (hmn : Fintype.card m ≤ Fintype.card n)
    (hfull : (Matrix.fromCols R S).rank = Fintype.card m)
    (h : 2 < Fintype.card F ∨ Fintype.card m < Fintype.card n) :
    (1 : ℚ) / 2 < affineRankProb R S := by
  have hlt := one_sub_pow_div_lt_affineRankProb R S hmn hfull
  set q : ℚ := (Fintype.card F : ℚ)
  have hq2 : (2 : ℚ) ≤ q := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hq_pos : (0 : ℚ) < q := by linarith
  have hbound : q ^ Fintype.card m / (q ^ Fintype.card n * (q - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos (pow_pos hq_pos _) (by linarith)) (by norm_num : (0 : ℚ) < 2),
      one_mul]
    rcases h with hF | hlt_mn
    · have hq3 : (3 : ℚ) ≤ q := Nat.ofNat_le_cast.mpr hF
      have hpow : q ^ Fintype.card m ≤ q ^ Fintype.card n := pow_le_pow_right₀ (by linarith) hmn
      nlinarith [pow_nonneg hq_pos.le (Fintype.card m)]
    · have hpow : q ^ Fintype.card m * q ≤ q ^ Fintype.card n := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) hlt_mn
      nlinarith [pow_nonneg hq_pos.le (Fintype.card m), pow_nonneg hq_pos.le (Fintype.card n)]
  linarith

/-- Union-bound existence criterion: if both $\mathrm{affineRankProb}(R_1, S_1) > 1/2$ and
$\mathrm{affineRankProb}(R_2, S_2) > 1/2$, then there exists $Z$ simultaneously giving
$R_1 + S_1 Z$ and $R_2 + S_2 Z$ full row rank $|m|$. -/
theorem exists_of_half_lt_affineRankProb {R₁ R₂ : Matrix m n F} {S₁ S₂ : Matrix m m F}
    (h₁ : (1 : ℚ) / 2 < affineRankProb R₁ S₁) (h₂ : (1 : ℚ) / 2 < affineRankProb R₂ S₂) :
    ∃ Z : Matrix m n F,
      (R₁ + S₁ * Z).rank = Fintype.card m ∧ (R₂ + S₂ * Z).rank = Fintype.card m := by
  classical
  let A₁ := Finset.univ.filter fun Z : Matrix m n F ↦ (R₁ + S₁ * Z).rank = Fintype.card m
  let A₂ := Finset.univ.filter fun Z : Matrix m n F ↦ (R₂ + S₂ * Z).rank = Fintype.card m
  have hhalf : ∀ (R : Matrix m n F) (S : Matrix m m F), (1 : ℚ) / 2 < affineRankProb R S →
      (Fintype.card (Matrix m n F) : ℚ) <
        2 * ((Finset.univ.filter fun Z : Matrix m n F ↦ (R + S * Z).rank = Fintype.card m).card :
          ℚ) := fun R S h ↦ by
    rw [affineRankProb_def,
      div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) (Nat.cast_pos.mpr Fintype.card_pos)] at h
    linarith
  have hA₁ : (Fintype.card (Matrix m n F) : ℚ) < 2 * (A₁.card : ℚ) := hhalf R₁ S₁ h₁
  have hA₂ : (Fintype.card (Matrix m n F) : ℚ) < 2 * (A₂.card : ℚ) := hhalf R₂ S₂ h₂
  obtain ⟨Z, hZ⟩ : (A₁ ∩ A₂).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle : (A₁.card : ℚ) + (A₂.card : ℚ) ≤ Fintype.card (Matrix m n F) := by
      exact_mod_cast (Finset.card_union_of_disjoint
        (Finset.disjoint_iff_inter_eq_empty.mpr hempty)).symm.trans_le (Finset.card_le_univ _)
    linarith
  exact ⟨Z, (Finset.mem_filter.mp (Finset.mem_inter.mp hZ).1).2,
    (Finset.mem_filter.mp (Finset.mem_inter.mp hZ).2).2⟩

end Bounds

end Matrix

end AffineRankProb

section Witnesses

open Module

/-- Concrete positive witness on $\mathbb{Q}^2$ for `Submodule.exists_isCompl_and_isCompl`:
the coordinate lines $\mathbb{Q} \cdot e_0$ and $\mathbb{Q} \cdot e_1$ admit a common complement. -/
theorem Submodule.exists_isCompl_and_isCompl_rat_fin_two :
    Nontrivial (Fin 2 → ℚ) ∧
      ∃ U : Submodule ℚ (Fin 2 → ℚ),
        IsCompl (ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)) U ∧
        IsCompl (ℚ ∙ (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)) U :=
  ⟨inferInstance, Submodule.exists_isCompl_and_isCompl (by
    have hne : ∀ i : Fin 2, (Pi.single i (1 : ℚ) : Fin 2 → ℚ) ≠ 0 :=
      fun i h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrFun h i)
    rw [finrank_span_singleton (hne 0), finrank_span_singleton (hne 1)])⟩

/-- Concrete sharpness witness for `Matrix.exists_isUnit_add_isUnit`: over $\mathbb{Z}/2\mathbb{Z}$,
the $1 \times 1$ identity matrix is not a sum of two invertible matrices. -/
theorem Matrix.not_exists_isUnit_add_isUnit_fin_one_zmod_two :
    Nontrivial (ZMod 2) ∧
      ¬ ∃ U V : Matrix (Fin 1) (Fin 1) (ZMod 2), IsUnit U ∧ IsUnit V ∧ U + V = 1 := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨U, V, hU, hV, hUV⟩
  have hUnit : ∀ M : Matrix (Fin 1) (Fin 1) (ZMod 2), IsUnit M → M 0 0 = 1 := fun M hM ↦ by
    have h := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    rw [Matrix.det_fin_one] at h; generalize M 0 0 = x at h ⊢; revert x h; decide
  have hsum := congrFun (congrFun hUV 0) 0
  simp only [Matrix.add_apply, Matrix.one_apply_eq, hUnit U hU, hUnit V hV] at hsum
  exact absurd hsum (by decide)

/-- Concrete evaluation witness for `Matrix.affineRankProb` on $1 \times 2$ matrices over
$\mathbb{Z}/2\mathbb{Z}$: $\mathrm{affineRankProb}(0, I_1) = 3/4$. -/
theorem Matrix.affineRankProb_zero_one_zmod_two :
    Nontrivial (ZMod 2) ∧
      Matrix.affineRankProb (0 : Matrix (Fin 1) (Fin 2) (ZMod 2)) 1 = 3 / 4 := by
  refine ⟨inferInstance, ?_⟩
  let A := Matrix.fromCols (0 : Matrix (Fin 1) (Fin 2) (ZMod 2))
    (Matrix.rankNormalForm (ZMod 2) 1 1 1)
  have hnf : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = Matrix.rankNormalForm (ZMod 2) 1 1 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hfull : A.rank = 1 := le_antisymm (A.rank_le_card_height.trans_eq (Fintype.card_fin 1))
    (by simpa [show A.submatrix id Sum.inr = 1 by dsimp [A]; rw [← hnf]; ext i j; rfl,
      Matrix.rank_one] using Matrix.rank_submatrix_le A id Sum.inr)
  rw [hnf, Matrix.affineRankProb_rankNormalForm (le_refl 1) (by omega) _ hfull]
  norm_num [Fin.prod_univ_one, ZMod.card]

end Witnesses
