module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-One Preservation for Square-Zero Preservers on Special Linear Lie Algebras

This module proves that any linear automorphism of `LieAlgebra.SpecialLinear.sl (Fin n) K`
(`n ≥ 3`) preserving the cone of square-zero matrices maps rank-one square-zero matrices to
rank-one square-zero matrices.

The proof bounds the dimension of the linear span `anticommSqZeroSpanDim A` of all square-zero
traceless matrices `B` whose sum `A + B` is also square-zero:
* For `A` of rank `1` (`n ≥ 3`), conjugating `A` to `Matrix.single 0 ⟨n - 1, _⟩ 1` and exhibiting
  an explicit linearly independent family shows `n ^ 2 - 2 * n ≤ anticommSqZeroSpanDim A`.
* For `A` of rank `r ≥ 2` (`n ≥ 4`, with `2 * r ≤ n`), decomposing `Fin n → K` into three
  subspaces places every such `B` into a block-upper-triangular traceless subspace of dimension
  at most `(r ^ 2 - 1) + ((n - 2 * r) ^ 2 - 1) + 2 * r * (n - 2 * r) + r ^ 2 < n ^ 2 - 2 * n`.
* For `n = 3`, every nonzero square-zero matrix already has rank `1`.

All results are proved using only the standard Lean axioms.

## Main declarations

* `Matrix.trace_eq_zero_of_sq_eq_zero`: every square-zero matrix over a field has trace zero.
* `LieAlgebra.SpecialLinear.two_mul_rank_le_of_sq_eq_zero`: any square-zero `n × n` matrix has
  `2 * M.rank ≤ n`.
* `LieAlgebra.SpecialLinear.rank_eq_one_of_sq_eq_zero_fin_three`: every nonzero square-zero
  `3 × 3` matrix has rank `1`.
* `LieAlgebra.SpecialLinear.anticommSqZeroSet`,
  `LieAlgebra.SpecialLinear.anticommSqZeroSpanDim`: the set of anticommuting square-zero
  partners of `A` in `sl (Fin n) K` and the dimension of its `K`-span.
* `LieAlgebra.SpecialLinear.anticommSqZeroSpanDim_map_of_sq_eq_zero_iff`: invariance of
  `anticommSqZeroSpanDim` under square-zero-preserving linear automorphisms.
* `LieAlgebra.SpecialLinear.sq_sub_two_mul_le_anticommSqZeroSpanDim_of_rank_one`: lower bound
  `n ^ 2 - 2 * n ≤ anticommSqZeroSpanDim A` in rank `1`.
* `LieAlgebra.SpecialLinear.anticommSqZeroSpanDim_lt_of_two_le_rank`: strict upper bound
  `anticommSqZeroSpanDim A < n ^ 2 - 2 * n` when `2 ≤ A.1.rank`.
* `LieAlgebra.SpecialLinear.rank_map_eq_one_of_sq_eq_zero`: any square-zero-preserving linear
  automorphism of `sl (Fin n) K` (`n ≥ 3`) preserves rank-one square-zero elements.

## References

* Shavkat Ayupov, Karimbergen Kudaybergenov, *Local automorphisms on finite-dimensional Lie and
  Leibniz algebras*, arXiv:1803.03142 (2018) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

/-- Any square-zero matrix over a field has trace zero. -/
theorem trace_eq_zero_of_sq_eq_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι K} (hM : M ^ 2 = 0) : M.trace = 0 := by
  by_cases hne : Nonempty ι
  · have hnil : IsNilpotent M.mulVecLin := ⟨2, by
      rw [sq, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← sq, hM,
        Matrix.mulVecLin_zero]⟩
    have hcp : M.charpoly = Polynomial.X ^ Fintype.card ι := by
      rw [← Matrix.charpoly_mulVecLin, hnil.charpoly_eq_X_pow_finrank,
        Module.finrank_fintype_fun_eq_card]
    rw [Matrix.trace_eq_neg_charpoly_coeff, hcp, Polynomial.coeff_X_pow]
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    have hne_card : Fintype.card ι - 1 ≠ Fintype.card ι := by omega
    simp [hne_card]
  · rw [not_nonempty_iff] at hne
    exact Matrix.trace_eq_zero_of_isEmpty M

end Matrix

namespace LieAlgebra.SpecialLinear

open scoped Matrix

/-! ### 1. Rank Bounds for Square-Zero Matrices -/

private theorem rank_pos_of_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hne : M ≠ 0) : 0 < M.rank := by
  by_contra h0
  have hr0 : M.rank = 0 := Nat.eq_zero_of_not_pos h0
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le M hr0.le
  have hzero : L * R = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  exact hne (hLR.trans hzero)

/-- For any square-zero `n × n` matrix `M` over a field, `2 * M.rank ≤ n`. -/
theorem two_mul_rank_le_of_sq_eq_zero {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ^ 2 = 0) : 2 * M.rank ≤ n := by
  have hmul : M * M = 0 := by simpa [sq] using hM
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  simpa [Fintype.card_fin, two_mul] using hle

/-- Every nonzero square-zero `3 × 3` matrix over a field has rank `1`. -/
theorem rank_eq_one_of_sq_eq_zero_fin_three {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hM : M ^ 2 = 0) (hne : M ≠ 0) : M.rank = 1 := by
  have h2 : 2 * M.rank ≤ 3 := two_mul_rank_le_of_sq_eq_zero hM
  have hpos : 0 < M.rank := rank_pos_of_ne_zero hne
  omega

/-! ### 2. Anticommuting Square-Zero Sets and Dimension Invariance -/

/-- The set of square-zero matrices `B` in `sl (Fin n) K` such that `A + B` is also
square-zero. -/
def anticommSqZeroSet {K : Type*} [Field K] {n : ℕ} (A : sl (Fin n) K) :
    Set (sl (Fin n) K) :=
  {B : sl (Fin n) K | B.val ^ 2 = 0 ∧ (A + B).val ^ 2 = 0}

@[simp]
theorem mem_anticommSqZeroSet_iff {K : Type*} [Field K] {n : ℕ} (A B : sl (Fin n) K) :
    B ∈ anticommSqZeroSet A ↔ B.val ^ 2 = 0 ∧ (A + B).val ^ 2 = 0 := by
  rfl

/-- The `K`-dimension of the linear span of `anticommSqZeroSet A` in `sl (Fin n) K`. -/
noncomputable def anticommSqZeroSpanDim {K : Type*} [Field K] {n : ℕ} (A : sl (Fin n) K) : ℕ :=
  Module.finrank K (Submodule.span K (anticommSqZeroSet A))

theorem anticommSqZeroSpanDim_def {K : Type*} [Field K] {n : ℕ} (A : sl (Fin n) K) :
    anticommSqZeroSpanDim A = Module.finrank K (Submodule.span K (anticommSqZeroSet A)) := by
  rfl

/-- A linear automorphism of `sl (Fin n) K` preserving the square-zero cone preserves
`anticommSqZeroSpanDim`. -/
theorem anticommSqZeroSpanDim_map_of_sq_eq_zero_iff {K : Type*} [Field K] {n : ℕ}
    (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hsq_iff : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 ↔ (Φ x).val ^ 2 = 0)
    (A : sl (Fin n) K) :
    anticommSqZeroSpanDim (Φ A) = anticommSqZeroSpanDim A := by
  have himg : Φ '' anticommSqZeroSet A = anticommSqZeroSet (Φ A) := by
    ext y
    constructor
    · rintro ⟨B, hB, rfl⟩
      rw [mem_anticommSqZeroSet_iff] at hB ⊢
      refine ⟨(hsq_iff B).mp hB.1, ?_⟩
      rw [← map_add]
      exact (hsq_iff (A + B)).mp hB.2
    · intro hy
      rw [mem_anticommSqZeroSet_iff] at hy
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      rw [mem_anticommSqZeroSet_iff]
      refine ⟨(hsq_iff (Φ.symm y)).mpr (by simpa using hy.1), ?_⟩
      apply (hsq_iff (A + Φ.symm y)).mpr
      rw [map_add, Φ.apply_symm_apply]
      exact hy.2
  have hspan : Submodule.span K (anticommSqZeroSet (Φ A)) =
      Submodule.map Φ.toLinearMap (Submodule.span K (anticommSqZeroSet A)) := by
    rw [← himg, Submodule.map_span]
    rfl
  rw [anticommSqZeroSpanDim_def, anticommSqZeroSpanDim_def, hspan,
    LinearEquiv.finrank_map_eq]

/-! ### 3. Basis-Change Equivalence on `sl` -/

private noncomputable def basisConjAlgEquiv {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : Module.Basis ι₂ K (ι₁ → K)) :
    Matrix ι₁ ι₁ K ≃ₐ[K] Matrix ι₂ ι₂ K :=
  Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)

private theorem trace_basisConjAlgEquiv {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : Module.Basis ι₂ K (ι₁ → K))
    (X : Matrix ι₁ ι₁ K) :
    Matrix.trace (basisConjAlgEquiv b X) = Matrix.trace X := by
  let e := Pi.basisFun K ι₁
  have h1 : basisConjAlgEquiv b X = LinearMap.toMatrix b b X.mulVecLin := rfl
  have hc1 : LinearMap.toMatrix b e X.mulVecLin =
      LinearMap.toMatrix e e X.mulVecLin * LinearMap.toMatrix b e LinearMap.id := by
    have h := LinearMap.toMatrix_comp b e e X.mulVecLin LinearMap.id
    rwa [LinearMap.comp_id] at h
  have hc2 : LinearMap.toMatrix b b X.mulVecLin =
      LinearMap.toMatrix e b LinearMap.id * LinearMap.toMatrix b e X.mulVecLin := by
    have h := LinearMap.toMatrix_comp b e b LinearMap.id X.mulVecLin
    rwa [LinearMap.id_comp] at h
  have hmat : LinearMap.toMatrix e e X.mulVecLin = X := by
    ext i j
    simp [e]
  have heq : LinearMap.toMatrix b b X.mulVecLin =
      b.toMatrix e * (X * e.toMatrix b) := by
    rw [hc2, hc1, hmat, LinearMap.toMatrix_id_eq_basis_toMatrix,
      LinearMap.toMatrix_id_eq_basis_toMatrix]
  rw [h1, heq]
  calc
    Matrix.trace (b.toMatrix e * (X * e.toMatrix b))
        = Matrix.trace ((X * e.toMatrix b) * b.toMatrix e) :=
          Matrix.trace_mul_comm (b.toMatrix e) (X * e.toMatrix b)
    _ = Matrix.trace (X * (e.toMatrix b * b.toMatrix e)) := by
          rw [Matrix.mul_assoc X (e.toMatrix b) (b.toMatrix e)]
    _ = Matrix.trace (X * 1) := by
          rw [Module.Basis.toMatrix_mul_toMatrix_flip]
    _ = Matrix.trace X := by
          rw [Matrix.mul_one]

private noncomputable def basisConjSlEquiv {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : Module.Basis ι₂ K (ι₁ → K)) :
    sl ι₁ K ≃ₗ[K] sl ι₂ K where
  toFun X := ⟨basisConjAlgEquiv b X.val, by
    change Matrix.trace (basisConjAlgEquiv b X.val) = 0
    rw [trace_basisConjAlgEquiv]
    exact X.property⟩
  invFun Y := ⟨(basisConjAlgEquiv b).symm Y.val, by
    change Matrix.trace ((basisConjAlgEquiv b).symm Y.val) = 0
    rw [← trace_basisConjAlgEquiv b ((basisConjAlgEquiv b).symm Y.val),
      (basisConjAlgEquiv b).apply_symm_apply]
    exact Y.property⟩
  map_add' X Y := by
    ext : 1
    exact map_add (basisConjAlgEquiv b) X.val Y.val
  map_smul' c X := by
    ext : 1
    exact map_smul (basisConjAlgEquiv b) c X.val
  left_inv X := by
    ext : 1
    exact (basisConjAlgEquiv b).symm_apply_apply X.val
  right_inv Y := by
    ext : 1
    exact (basisConjAlgEquiv b).apply_symm_apply Y.val

private theorem basisConjSlEquiv_sq_eq_zero_iff {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : Module.Basis ι₂ K (ι₁ → K))
    (X : sl ι₁ K) :
    X.val ^ 2 = 0 ↔ (basisConjSlEquiv b X).val ^ 2 = 0 := by
  change X.val ^ 2 = 0 ↔ (basisConjAlgEquiv b X.val) ^ 2 = 0
  rw [← map_pow (basisConjAlgEquiv b) X.val 2]
  exact ((EquivLike.injective (basisConjAlgEquiv b)).eq_iff'
    (map_zero (basisConjAlgEquiv b))).symm

private theorem basisConjSlEquiv_apply {K ι₁ ι₂ : Type*} [Field K] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : Module.Basis ι₂ K (ι₁ → K))
    (X : sl ι₁ K) :
    (basisConjSlEquiv b X).val = LinearMap.toMatrix b b X.val.mulVecLin := by
  rfl

/-! ### 4. Rank-One Lower Bound -/

private theorem single_mul_single_zero {K : Type*} [NonUnitalNonAssocSemiring K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b c d : ι) (x y : K) (h : b ≠ c) :
    Matrix.single a b x * Matrix.single c d y = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hbk : b = k
  · subst hbk
    simp [h.symm]
  · simp [hbk]

private theorem single_mul_single_one {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a b c : ι) :
    Matrix.single a b (1 : K) * Matrix.single b c (1 : K) = Matrix.single a c 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · split_ifs <;> simp_all
  · intro k _ hkb
    simp [hkb.symm]
  · intro hb_abs
    exact (hb_abs (Finset.mem_univ b)).elim

private theorem trace_single_eq {K : Type*} [AddCommMonoid K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) (c : K) :
    Matrix.trace (Matrix.single i i c) = c := by
  simp [Matrix.trace]

private theorem trace_single_ne {K : Type*} [AddCommMonoid K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) (c : K) :
    Matrix.trace (Matrix.single i j c) = 0 := by
  simp [Matrix.trace, h]

private theorem rank_one_conj_single {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (A : sl (Fin n) K) (hr : A.val.rank = 1) :
    ∃ (b : Module.Basis (Fin n) K (Fin n → K)),
      (basisConjSlEquiv b A).val = Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : K) := by
  classical
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le A.val hr.le
  let u : Fin n → K := fun i ↦ L i (0 : Fin 1)
  let v : Fin n → K := fun j ↦ R (0 : Fin 1) j
  have hA_eq : A.val = Matrix.vecMulVec u v := by
    ext i j
    simp [hLR, Matrix.mul_apply, Matrix.vecMulVec_apply, u, v]
  have hA_ne : A.val ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hr
    omega
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hA_ne
    rw [hA_eq, hu0, Matrix.vecMulVec_eq_zero]
    exact Or.inl rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hA_ne
    rw [hA_eq, hv0, Matrix.vecMulVec_eq_zero]
    exact Or.inr rfl
  have hvu : v ⬝ᵥ u = 0 := by
    have htr : Matrix.trace A.val = 0 := A.property
    rw [hA_eq] at htr
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm] using htr
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := Function.ne_iff.mp hv_ne
  let w : Fin n → K := (v j₀)⁻¹ • Pi.single j₀ (1 : K)
  have hvw : v ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_inv_cancel₀ hj₀
  let φv : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  let H : Submodule K (Fin n → K) := LinearMap.ker φv
  have hcompl : IsCompl H (Submodule.span K ({w} : Set (Fin n → K))) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxH, hxW⟩
      have hxW' : x ∈ Submodule.span K ({w} : Set (Fin n → K)) := hxW
      rw [Submodule.mem_span_singleton] at hxW'
      obtain ⟨c, rfl⟩ := hxW'
      have hc0 : φv (c • w) = 0 := hxH
      simp only [map_smul, smul_eq_mul, φv, LinearMap.coe_mk, AddHom.coe_mk] at hc0
      rw [hvw, mul_one] at hc0
      simp [hc0]
    · rw [eq_top_iff]
      intro x _
      have hdecomp : x = (x - φv x • w) + φv x • w := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      have h1 : φv w = 1 := hvw
      rw [h1, mul_one, sub_self]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : v ⬝ᵥ w = 0 := by simp [hw0]
    rw [hvw] at this
    exact one_ne_zero this
  have hfinW : Module.finrank K (Submodule.span K ({w} : Set (Fin n → K))) = 1 :=
    finrank_span_singleton hw_ne
  have hfinH : Module.finrank K H = n - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span K {w})
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinW,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    omega
  have huH : u ∈ H := hvu
  let uH : H := ⟨u, huH⟩
  have huH_ne : uH ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
  have hs : LinearIndepOn K id ({uH} : Set H) := by
    rw [linearIndepOn_iff']
    intro t g ht hsum i hi
    have hi_eq : i = uH := Set.mem_singleton_iff.mp (ht hi)
    have ht_eq : t = {uH} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (ht hx))
      · intro hx
        rw [Finset.mem_singleton.mp hx]
        exact hi_eq ▸ hi
    subst hi_eq
    rw [ht_eq, Finset.sum_singleton, id_eq] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right huH_ne
  let bH_raw := Module.Basis.extend hs
  let _instFinH : Fintype (hs.extend (Set.subset_univ ({uH} : Set H))) :=
    FiniteDimensional.fintypeBasisIndex bH_raw
  have hcard_idx : Fintype.card (hs.extend (Set.subset_univ ({uH} : Set H))) = n - 1 := by
    rw [← Module.finrank_eq_card_basis bH_raw, hfinH]
  let i₀ : hs.extend (Set.subset_univ ({uH} : Set H)) :=
    ⟨uH, hs.subset_extend (Set.subset_univ _) (Set.mem_singleton uH)⟩
  let e₀ : Fin (n - 1) ≃ hs.extend (Set.subset_univ ({uH} : Set H)) :=
    (Fintype.equivFinOfCardEq hcard_idx).symm
  let eH : Fin (n - 1) ≃ hs.extend (Set.subset_univ ({uH} : Set H)) :=
    e₀.trans (Equiv.swap (e₀ ⟨0, by omega⟩) i₀)
  let bH : Module.Basis (Fin (n - 1)) K H := bH_raw.reindex eH.symm
  have hbH0 : bH ⟨0, by omega⟩ = uH := by
    simp only [bH, Module.Basis.reindex_apply, Equiv.symm_symm]
    have h0 : eH ⟨0, by omega⟩ = i₀ := by
      simp [eH]
    rw [h0]
    exact Module.Basis.extend_apply_self hs i₀
  let fW : K →ₗ[K] Submodule.span K ({w} : Set (Fin n → K)) :=
    { toFun := fun c ↦ ⟨c • w, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b w)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul r a w) }
  let eW : K ≃ₗ[K] Submodule.span K ({w} : Set (Fin n → K)) :=
    LinearEquiv.ofBijective fW
      ⟨fun a b h ↦ by
        have h' : (a - b) • w = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact congrArg Subtype.val h
        rcases smul_eq_zero.mp h' with hab | hw0
        · exact sub_eq_zero.mp hab
        · exact (hw_ne hw0).elim,
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨c, Subtype.ext hc⟩⟩
  let bW : Module.Basis Unit K (Submodule.span K ({w} : Set (Fin n → K))) :=
    (Module.Basis.singleton Unit K).map eW
  let bSum : Module.Basis (Fin (n - 1) ⊕ Unit) K (Fin n → K) :=
    (bH.prod bW).map (Submodule.prodEquivOfIsCompl H (Submodule.span K {w}) hcompl)
  let eFin : Fin (n - 1) ⊕ Unit ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun _ ↦ ⟨n - 1, by omega⟩)
      invFun := fun j ↦ if hj : j.val < n - 1 then Sum.inl ⟨j.val, hj⟩ else Sum.inr ()
      left_inv := fun x ↦ by
        rcases x with i | ⟨⟩
        · simp [i.isLt]
        · simp
      right_inv := fun j ↦ by
        by_cases hj : j.val < n - 1
        · simp [hj]
        · have hj_eq : j.val = n - 1 := by omega
          simp [Fin.ext_iff, hj_eq] }
  let b : Module.Basis (Fin n) K (Fin n → K) := bSum.reindex eFin
  refine ⟨b, ?_⟩
  have hb0 : b ⟨0, by omega⟩ = u := by
    have hsymm : eFin.symm ⟨0, by omega⟩ = Sum.inl ⟨0, by omega⟩ := by
      have hlt : (0 : ℕ) < n - 1 := by omega
      simp [eFin, hlt]
    simp only [b, bSum, Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply,
      Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero]
    simp [hbH0, uH]
  have hblast : b ⟨n - 1, by omega⟩ = w := by
    have hsymm : eFin.symm ⟨n - 1, by omega⟩ = Sum.inr () := by
      simp [eFin]
    simp only [b, bSum, Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply,
      Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add,
      bW, Module.Basis.singleton_apply]
    change (1 : K) • w = w
    rw [one_smul]
  have hb_ker : ∀ j : Fin n, j.val < n - 1 → v ⬝ᵥ b j = 0 := by
    intro j hj
    have hsymm : eFin.symm j = Sum.inl ⟨j.val, hj⟩ := by
      simp [eFin, hj]
    have hmem : b j ∈ H := by
      simp only [b, bSum, Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply,
        Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero]
      exact (bH ⟨j.val, hj⟩).property
    exact hmem
  have hmul_vec : ∀ x : Fin n → K, Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
    intro x
    ext k
    simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_comm, mul_left_comm,
      Finset.mul_sum]
  rw [basisConjSlEquiv_apply]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hA_eq, hmul_vec]
  by_cases hj : j.val < n - 1
  · have hdot : v ⬝ᵥ b j = 0 := hb_ker j hj
    rw [hdot, zero_smul, map_zero, zero_apply]
    have hj_ne : j ≠ ⟨n - 1, by omega⟩ := by
      intro h
      rw [h] at hj
      simp at hj
    simp [hj_ne.symm]
  · have hj_val : (j : ℕ) = n - 1 := by
      have h1 : (j : ℕ) < n := j.isLt
      have h2 : ¬ (j : ℕ) < n - 1 := hj
      omega
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hj_val
    rw [hj_eq, hblast, hvw, one_smul, ← hb0, b.repr_self, Finsupp.single_apply]
    simp [Matrix.single_apply, eq_comm]

private theorem single_mem_anticomm {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (i j : Fin n) (hi : i ≠ ⟨n - 1, by omega⟩) (hj : j ≠ ⟨0, by omega⟩) (hij : i ≠ j) :
    (Matrix.single i j (1 : K)).trace = 0 ∧
    (Matrix.single i j (1 : K)) ^ 2 = 0 ∧
    (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : K) +
      Matrix.single i j (1 : K)) ^ 2 = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨n - 1, by omega⟩
  have he0 : e ≠ i₀ := by
    intro h
    have : n - 1 = 0 := congrArg Fin.val h
    omega
  have htr : (Matrix.single i j (1 : K)).trace = 0 := trace_single_ne hij 1
  have hsqB : (Matrix.single i j (1 : K)) ^ 2 = 0 := by
    rw [sq]
    exact single_mul_single_zero i j i j 1 1 hij.symm
  have hsqA : (Matrix.single i₀ e (1 : K)) ^ 2 = 0 := by
    rw [sq]
    exact single_mul_single_zero i₀ e i₀ e 1 1 he0
  have hAB : Matrix.single i₀ e (1 : K) * Matrix.single i j (1 : K) = 0 :=
    single_mul_single_zero i₀ e i j 1 1 (Ne.symm hi)
  have hBA : Matrix.single i j (1 : K) * Matrix.single i₀ e (1 : K) = 0 :=
    single_mul_single_zero i j i₀ e 1 1 hj
  refine ⟨htr, hsqB, ?_⟩
  rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hsqA, hsqB, hAB, hBA, add_zero, zero_add]

private theorem diagTwo_mem_anticomm {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (j : Fin n) (hj1 : 1 < j.val) (hje : j.val < n - 1) :
    let i₁ : Fin n := ⟨1, by omega⟩
    let M := Matrix.single i₁ i₁ (1 : K) - Matrix.single j j (1 : K) +
      Matrix.single i₁ j (1 : K) - Matrix.single j i₁ (1 : K)
    M.trace = 0 ∧ M ^ 2 = 0 ∧
    (Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : K) + M) ^ 2 = 0 := by
  intro i₁ M
  let i₀ : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨n - 1, by omega⟩
  have he0 : e ≠ i₀ := by
    intro h; have : n - 1 = 0 := congrArg Fin.val h; omega
  have hi₁j : i₁ ≠ j := by
    intro h; have : 1 = j.val := congrArg Fin.val h; omega
  have he_i₁ : e ≠ i₁ := by
    intro h; have : n - 1 = 1 := congrArg Fin.val h; omega
  have he_j : e ≠ j := by
    intro h; have : n - 1 = j.val := congrArg Fin.val h; omega
  have hi₁_0 : i₁ ≠ i₀ := by
    intro h; have : 1 = 0 := congrArg Fin.val h; omega
  have hj_0 : j ≠ i₀ := by
    intro h; have : j.val = 0 := congrArg Fin.val h; omega
  have htr : M.trace = 0 := by
    dsimp [M]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
      trace_single_eq, trace_single_eq, trace_single_ne hi₁j, trace_single_ne hi₁j.symm]
    ring
  have hsqM : M ^ 2 = 0 := by
    rw [sq]
    dsimp [M]
    simp only [sub_mul, add_mul, mul_sub, mul_add,
      single_mul_single_one,
      single_mul_single_zero _ _ _ _ _ _ hi₁j,
      single_mul_single_zero _ _ _ _ _ _ hi₁j.symm]
    abel
  have hAM : Matrix.single i₀ e (1 : K) * M = 0 := by
    dsimp [M]
    simp only [mul_sub, mul_add,
      single_mul_single_zero _ _ _ _ _ _ he_i₁,
      single_mul_single_zero _ _ _ _ _ _ he_j,
      sub_self, add_zero]
  have hMA : M * Matrix.single i₀ e (1 : K) = 0 := by
    dsimp [M]
    simp only [sub_mul, add_mul,
      single_mul_single_zero _ _ _ _ _ _ hi₁_0,
      single_mul_single_zero _ _ _ _ _ _ hj_0,
      sub_self, add_zero]
  have hsqA : (Matrix.single i₀ e (1 : K)) ^ 2 = 0 := by
    rw [sq]
    exact single_mul_single_zero i₀ e i₀ e 1 1 he0
  refine ⟨htr, hsqM, ?_⟩
  rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hsqA, hsqM, hAM, hMA, add_zero, zero_add]

private theorem rank_one_std_lower_bound {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (A₀ : sl (Fin n) K)
    (hb : A₀.val = Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : K)) :
    n ^ 2 - 2 * n ≤ anticommSqZeroSpanDim A₀ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e : Fin n := ⟨n - 1, by omega⟩
  let sOff : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p ↦ p.1 ≠ e ∧ p.2 ≠ i₀ ∧ p.1 ≠ p.2)
  let sDiag : Finset (Fin n) :=
    Finset.univ.filter (fun j ↦ 1 < j.val ∧ j.val < n - 1)
  let vOff : ↥sOff → sl (Fin n) K := fun p ↦
    let hp := Finset.mem_filter.mp p.property
    ⟨Matrix.single p.val.1 p.val.2 (1 : K), (single_mem_anticomm (K := K) hn p.val.1 p.val.2 hp.2.1
      hp.2.2.1 hp.2.2.2).1⟩
  let vDiag : ↥sDiag → sl (Fin n) K := fun j ↦
    let hj := Finset.mem_filter.mp j.property
    ⟨Matrix.single i₁ i₁ (1 : K) - Matrix.single j.val j.val (1 : K) +
      Matrix.single i₁ j.val (1 : K) - Matrix.single j.val i₁ (1 : K),
     (diagTwo_mem_anticomm (K := K) hn j.val hj.2.1 hj.2.2).1⟩
  let v : ↥sOff ⊕ ↥sDiag → sl (Fin n) K := Sum.elim vOff vDiag
  have hv_mem : ∀ x, v x ∈ anticommSqZeroSet A₀ := by
    intro x
    rw [mem_anticommSqZeroSet_iff]
    rcases x with p | j
    · have hp := (Finset.mem_filter.mp p.property).2
      have h := single_mem_anticomm (K := K) hn p.val.1 p.val.2 hp.1 hp.2.1 hp.2.2
      refine ⟨h.2.1, ?_⟩
      change (A₀.val + (vOff p).val) ^ 2 = 0
      dsimp [vOff]
      rw [hb]
      exact h.2.2
    · have hj := (Finset.mem_filter.mp j.property).2
      have h := diagTwo_mem_anticomm (K := K) hn j.val hj.1 hj.2
      refine ⟨h.2.1, ?_⟩
      change (A₀.val + (vDiag j).val) ^ 2 = 0
      dsimp [vDiag]
      rw [hb]
      exact h.2.2
  have hv_indep : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have hc_mat : ∑ y : ↥sOff ⊕ ↥sDiag, c y • (v y).val = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    rw [Fintype.sum_sum_type] at hc_mat
    have hcDiag : ∀ k : ↥sDiag, c (Sum.inr k) = 0 := by
      intro k
      have hk := (Finset.mem_filter.mp k.property).2
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M k.val k.val) hc_mat
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hent
      have h1 : ∑ p : ↥sOff, c (Sum.inl p) * (vOff p).val k.val k.val = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hp := (Finset.mem_filter.mp p.property).2
        simp only [vOff, Matrix.single_apply]
        split_ifs with h
        · exact (hp.2.2 (h.1.trans h.2.symm)).elim
        · exact mul_zero _
      have h2 : ∑ j : ↥sDiag, c (Sum.inr j) * (vDiag j).val k.val k.val = -c (Sum.inr k) := by
        rw [Finset.sum_eq_single k]
        · have hik : i₁ ≠ k.val := by
            intro h; have : 1 = k.val.val := congrArg Fin.val h; omega
          simp [vDiag, hik]
        · intro j _ hjk
          have hik : i₁ ≠ k.val := by
            intro h; have : 1 = k.val.val := congrArg Fin.val h; omega
          have hjk' : j.val ≠ k.val := fun h ↦ hjk (Subtype.ext h)
          simp [vDiag, hik, hjk']
        · intro hk_abs
          exact (hk_abs (Finset.mem_univ k)).elim
      change ∑ p : ↥sOff, c (Sum.inl p) * (vOff p).val k.val k.val +
        ∑ j : ↥sDiag, c (Sum.inr j) * (vDiag j).val k.val k.val = 0 at hent
      rw [h1, h2, zero_add, neg_eq_zero] at hent
      exact hent
    have hcOff : ∀ q : ↥sOff, c (Sum.inl q) = 0 := by
      intro q
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M q.val.1 q.val.2) hc_mat
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hent
      have h2 : ∑ j : ↥sDiag, c (Sum.inr j) * (vDiag j).val q.val.1 q.val.2 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hcDiag j, zero_mul]
      have h1 : ∑ p : ↥sOff, c (Sum.inl p) * (vOff p).val q.val.1 q.val.2 = c (Sum.inl q) := by
        rw [Finset.sum_eq_single q]
        · simp [vOff]
        · intro p _ hpq
          have hp_ne : p.val ≠ q.val := fun h ↦ hpq (Subtype.ext h)
          simp only [vOff, Matrix.single_apply]
          split_ifs with h
          · exact (hp_ne (Prod.ext h.1 h.2)).elim
          · exact mul_zero _
        · intro hq_abs
          exact (hq_abs (Finset.mem_univ q)).elim
      change ∑ p : ↥sOff, c (Sum.inl p) * (vOff p).val q.val.1 q.val.2 +
        ∑ j : ↥sDiag, c (Sum.inr j) * (vDiag j).val q.val.1 q.val.2 = 0 at hent
      rw [h1, h2, add_zero] at hent
      exact hent
    rcases x with q | k
    · exact hcOff q
    · exact hcDiag k
  let S := Submodule.span K (anticommSqZeroSet A₀)
  let v' : ↥sOff ⊕ ↥sDiag → S := fun x ↦ ⟨v x, Submodule.subset_span (hv_mem x)⟩
  have hv'_indep : LinearIndependent K v' := hv_indep.of_comp S.subtype
  have hle_card : Fintype.card (↥sOff ⊕ ↥sDiag) ≤ anticommSqZeroSpanDim A₀ := by
    rw [anticommSqZeroSpanDim_def]
    exact hv'_indep.fintype_card_le_finrank
  have hsDiag_card : sDiag.card = n - 3 := by
    have himg : sDiag = Finset.image (fun k : Fin (n - 3) ↦ ⟨k.val + 2, by omega⟩) Finset.univ := by
      ext j
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hj1, hj2⟩
        refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
        simp only
        omega
      · rintro ⟨k, rfl⟩
        exact ⟨by simp, by simp; omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
      ext; have := congrArg Fin.val h; simp only at this; omega),
      Finset.card_univ, Fintype.card_fin]
  have hsOff_card : sOff.card + (n - 2) = (n - 1) * (n - 1) := by
    let rowSet : Finset (Fin n) := Finset.univ.erase e
    let colSet : Finset (Fin n) := Finset.univ.erase i₀
    have hrow : rowSet.card = n - 1 := by
      simp [rowSet, Finset.card_erase_of_mem]
    have hcol : colSet.card = n - 1 := by
      simp [colSet, Finset.card_erase_of_mem]
    let diagMap : Fin n ↪ Fin n × Fin n := ⟨fun k ↦ (k, k), fun a b h ↦ congrArg Prod.fst h⟩
    let diagSet : Finset (Fin n × Fin n) := (rowSet ∩ colSet).map diagMap
    have hdiag_card : diagSet.card = n - 2 := by
      rw [Finset.card_map]
      have hinter : rowSet ∩ colSet = (Finset.univ.erase e).erase i₀ := by
        ext k
        simp only [rowSet, colSet, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
          and_true, ne_eq]
        tauto
      have hi₀_mem : i₀ ∈ Finset.univ.erase e := by
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        intro h; have : 0 = n - 1 := congrArg Fin.val h; omega
      rw [hinter, Finset.card_erase_of_mem hi₀_mem,
        Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
      omega
    have hunion : sOff ∪ diagSet = rowSet ×ˢ colSet := by
      ext ⟨a, c⟩
      simp only [sOff, diagSet, rowSet, colSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true, Finset.mem_map, Finset.mem_inter, Finset.mem_erase,
        Finset.mem_product]
      constructor
      · rintro (⟨ha, hc, hac⟩ | ⟨k, ⟨hke, hk0⟩, hk_eq⟩)
        · exact ⟨ha, hc⟩
        · have hka : diagMap k = (a, c) := hk_eq
          have h1 : k = a := congrArg Prod.fst hka
          have h2 : k = c := congrArg Prod.snd hka
          subst h1
          exact ⟨hke, h2 ▸ hk0⟩
      · rintro ⟨ha, hc⟩
        by_cases hac : a = c
        · right
          refine ⟨a, ⟨ha, hac ▸ hc⟩, ?_⟩
          cases hac
          rfl
        · left
          exact ⟨ha, hc, hac⟩
    have hdisj : Disjoint sOff diagSet := by
      rw [Finset.disjoint_left]
      intro ⟨a, c⟩ h1 h2
      simp only [sOff, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      simp only [diagSet, Finset.mem_map] at h2
      obtain ⟨k, _, hk_eq⟩ := h2
      have hka : k = a := congrArg Prod.fst hk_eq
      have hkc : k = c := congrArg Prod.snd hk_eq
      exact h1.2.2 (hka.symm.trans hkc)
    have hprod := Finset.card_product rowSet colSet
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hrow, hcol, hdiag_card] at hprod
    exact hprod
  have hcard_eq : Fintype.card (↥sOff ⊕ ↥sDiag) = n ^ 2 - 2 * n := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    zify [hn, show 2 ≤ n by omega, show 1 ≤ n by omega, show 2 * n ≤ n ^ 2 by nlinarith]
      at hsDiag_card hsOff_card ⊢
    nlinarith
  omega

/-- In rank `1` with `3 ≤ n`, the span of anticommuting square-zero partners in `sl (Fin n) K`
has dimension at least `n ^ 2 - 2 * n`. -/
theorem sq_sub_two_mul_le_anticommSqZeroSpanDim_of_rank_one {K : Type*} [Field K]
    {n : ℕ} (hn : 3 ≤ n) (A : sl (Fin n) K) (hr : A.val.rank = 1) :
    n ^ 2 - 2 * n ≤ anticommSqZeroSpanDim A := by
  obtain ⟨b, hb⟩ := rank_one_conj_single hn A hr
  rw [← anticommSqZeroSpanDim_map_of_sq_eq_zero_iff (basisConjSlEquiv b)
    (basisConjSlEquiv_sq_eq_zero_iff b) A]
  exact rank_one_std_lower_bound hn (basisConjSlEquiv b A) hb

/-! ### 5. Higher-Rank Upper Bound -/

private def stdBlockEntry {K : Type*} [Zero K] [One K] {r m : ℕ}
    (a c : (Fin r ⊕ Fin m) ⊕ Fin r) : K :=
  match a, c with
  | Sum.inl (Sum.inl i), Sum.inr k => if i = k then 1 else 0
  | _, _ => 0

private theorem two_le_rank_conj_block {K : Type*} [Field K] {n : ℕ}
    (A : sl (Fin n) K) (hsq : A.val ^ 2 = 0) :
    ∃ (b : Module.Basis ((Fin A.val.rank ⊕ Fin (n - 2 * A.val.rank)) ⊕ Fin A.val.rank) K
        (Fin n → K)),
      ∀ a c, (basisConjSlEquiv b A).val a c = stdBlockEntry a c := by
  let r := A.val.rank
  have h2r : 2 * r ≤ n := two_mul_rank_le_of_sq_eq_zero hsq
  let T : (Fin n → K) →ₗ[K] (Fin n → K) := A.val.mulVecLin
  let U : Submodule K (Fin n → K) := LinearMap.range T
  let Ker : Submodule K (Fin n → K) := LinearMap.ker T
  have hUKer : U ≤ Ker := by
    rintro y ⟨x, rfl⟩
    change A.val *ᵥ (A.val *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, ← sq, hsq, Matrix.zero_mulVec]
  have hfinU : Module.finrank K U = r := by
    change Module.finrank K (LinearMap.range A.val.mulVecLin) = A.val.rank
    have htoLin : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) A.val =
        A.val.mulVecLin := by
      rw [Matrix.toLin_eq_toLin']
      rfl
    rw [← htoLin, ← Matrix.rank_eq_finrank_range_toLin]
  have hfinKer : Module.finrank K Ker = n - r := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    change Module.finrank K U + Module.finrank K Ker = n at hsum
    rw [hfinU] at hsum
    omega
  let UKer : Submodule K Ker := U.comap Ker.subtype
  let eUKerU : UKer ≃ₗ[K] U :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : U ↦ z.val) h)),
       fun y ↦ ⟨⟨⟨y.val, hUKer y.property⟩, y.property⟩, rfl⟩⟩
  have hfinUKer : Module.finrank K UKer = r := by
    rw [eUKerU.finrank_eq, hfinU]
  obtain ⟨MKer, hUKerMKer⟩ := Submodule.exists_isCompl UKer
  have hfinMKer : Module.finrank K MKer = n - 2 * r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq UKer MKer
    rw [hUKerMKer.sup_eq_top, hUKerMKer.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      hfinUKer, hfinKer] at hsum
    omega
  obtain ⟨N, hKerN⟩ := Submodule.exists_isCompl Ker
  have hfinN : Module.finrank K N = r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Ker N
    rw [hKerN.sup_eq_top, hKerN.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfinKer] at hsum
    omega
  let TNU : N →ₗ[K] U :=
    { toFun := fun x ↦ ⟨T x.val, LinearMap.mem_range_self T x.val⟩
      map_add' := fun x y ↦ by ext1; exact map_add T x.val y.val
      map_smul' := fun c x ↦ by ext1; exact map_smul T c x.val }
  have hTNU_inj : Function.Injective TNU := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hxKer : x.val ∈ Ker := congrArg Subtype.val hx
    have hxN : x.val ∈ N := x.property
    have hbot : x.val ∈ Ker ⊓ N := ⟨hxKer, hxN⟩
    rw [hKerN.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hTNU_bij : Function.Bijective TNU :=
    ⟨hTNU_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfinN.trans hfinU.symm)).mp hTNU_inj⟩
  let eNU : N ≃ₗ[K] U := LinearEquiv.ofBijective TNU hTNU_bij
  let bUKer : Module.Basis (Fin r) K UKer := Module.finBasisOfFinrankEq K UKer hfinUKer
  let bMKer : Module.Basis (Fin (n - 2 * r)) K MKer := Module.finBasisOfFinrankEq K MKer hfinMKer
  let bKer : Module.Basis (Fin r ⊕ Fin (n - 2 * r)) K Ker :=
    (bUKer.prod bMKer).map (Submodule.prodEquivOfIsCompl UKer MKer hUKerMKer)
  let bU : Module.Basis (Fin r) K U := bUKer.map eUKerU
  let bN : Module.Basis (Fin r) K N := bU.map eNU.symm
  let b : Module.Basis ((Fin r ⊕ Fin (n - 2 * r)) ⊕ Fin r) K (Fin n → K) :=
    (bKer.prod bN).map (Submodule.prodEquivOfIsCompl Ker N hKerN)
  refine ⟨b, fun a c ↦ ?_⟩
  rw [basisConjSlEquiv_apply, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
  change b.repr (T (b c)) a = _
  rcases c with (i | j) | k
  · have hmem : b (Sum.inl (Sum.inl i)) ∈ Ker := by
      simp only [b, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
        ZeroMemClass.coe_zero, add_zero]
      exact (bKer (Sum.inl i)).property
    have hT0 : T (b (Sum.inl (Sum.inl i))) = 0 := hmem
    rw [hT0, map_zero, zero_apply]
    rcases a with (i' | j') | k' <;> rfl
  · have hmem : b (Sum.inl (Sum.inr j)) ∈ Ker := by
      simp only [b, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
        ZeroMemClass.coe_zero, add_zero]
      exact (bKer (Sum.inr j)).property
    have hT0 : T (b (Sum.inl (Sum.inr j))) = 0 := hmem
    rw [hT0, map_zero, zero_apply]
    rcases a with (i' | j') | k' <;> rfl
  · have hTk : T (b (Sum.inr k)) = b (Sum.inl (Sum.inl k)) := by
      have h1 : b (Sum.inr k) = (bN k : Fin n → K) := by
        simp only [b, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
          Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
          ZeroMemClass.coe_zero, zero_add]
      have h2 : T (bN k : Fin n → K) = (TNU (bN k) : Fin n → K) := rfl
      have h3 : TNU (bN k) = eNU (eNU.symm (bU k)) := rfl
      rw [h1, h2, h3, eNU.apply_symm_apply]
      have hL : b (Sum.inl (Sum.inl k)) = ((bUKer k : Ker) : Fin n → K) := by
        simp only [b, bKer, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
          Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
          ZeroMemClass.coe_zero, add_zero]
      rw [hL]
      rfl
    rw [hTk, b.repr_self, Finsupp.single_apply]
    rcases a with (i' | j') | k'
    · simp [stdBlockEntry, eq_comm]
    · simp [stdBlockEntry]
    · simp [stdBlockEntry]

private def block11 {K : Type*} [Field K] {r m : ℕ}
    (B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i k ↦ B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k))

private def block22 {K : Type*} [Field K] {r m : ℕ}
    (B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ B.val (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))

private def block12 {K : Type*} [Field K] {r m : ℕ}
    (B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) : Fin r → Fin m → K :=
  fun i j ↦ B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j))

private def block23 {K : Type*} [Field K] {r m : ℕ}
    (B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) : Fin m → Fin r → K :=
  fun j k ↦ B.val (Sum.inl (Sum.inr j)) (Sum.inr k)

private def block13 {K : Type*} [Field K] {r m : ℕ}
    (B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) : Fin r → Fin r → K :=
  fun i k ↦ B.val (Sum.inl (Sum.inl i)) (Sum.inr k)

private def blockUpperSubmodule (K : Type*) [Field K] (r m : ℕ) :
    Submodule K (sl ((Fin r ⊕ Fin m) ⊕ Fin r) K) where
  carrier := {B |
    (∀ j i, B.val (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = 0) ∧
    (∀ i k, B.val (Sum.inr i) (Sum.inl (Sum.inl k)) = 0) ∧
    (∀ i j, B.val (Sum.inr i) (Sum.inl (Sum.inr j)) = 0) ∧
    (∀ i k, B.val (Sum.inr i) (Sum.inr k) =
      -B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k))) ∧
    (block11 B).trace = 0 ∧ (block22 B).trace = 0}
  zero_mem' := by
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp, ?_, ?_⟩
    · simp [block11, Matrix.trace]
    · simp [block22, Matrix.trace]
  add_mem' := by
    intro B C hB hC
    refine ⟨fun j i ↦ by simp [hB.1 j i, hC.1 j i],
      fun i k ↦ by simp [hB.2.1 i k, hC.2.1 i k],
      fun i j ↦ by simp [hB.2.2.1 i j, hC.2.2.1 i j],
      fun i k ↦ by simp [hB.2.2.2.1 i k, hC.2.2.2.1 i k]; ring,
      ?_, ?_⟩
    · have htr : block11 (B + C) = block11 B + block11 C := by ext; rfl
      rw [htr, Matrix.trace_add, hB.2.2.2.2.1, hC.2.2.2.2.1, add_zero]
    · have htr : block22 (B + C) = block22 B + block22 C := by ext; rfl
      rw [htr, Matrix.trace_add, hB.2.2.2.2.2, hC.2.2.2.2.2, add_zero]
  smul_mem' := by
    intro c B hB
    refine ⟨fun j i ↦ by simp [hB.1 j i],
      fun i k ↦ by simp [hB.2.1 i k],
      fun i j ↦ by simp [hB.2.2.1 i j],
      fun i k ↦ by simp [hB.2.2.2.1 i k],
      ?_, ?_⟩
    · have htr : block11 (c • B) = c • block11 B := by ext; rfl
      rw [htr, Matrix.trace_smul, hB.2.2.2.2.1, smul_zero]
    · have htr : block22 (c • B) = c • block22 B := by ext; rfl
      rw [htr, Matrix.trace_smul, hB.2.2.2.2.2, smul_zero]

private theorem mem_blockUpperSubmodule_of_anticomm {K : Type*} [Field K] {r m : ℕ}
    (A₀ B : sl ((Fin r ⊕ Fin m) ⊕ Fin r) K)
    (hA₀ : ∀ a c, A₀.val a c = stdBlockEntry a c)
    (hA₀sq : A₀.val ^ 2 = 0) (hBsq : B.val ^ 2 = 0) (hABsq : (A₀ + B).val ^ 2 = 0) :
    B ∈ blockUpperSubmodule K r m := by
  let Idx := (Fin r ⊕ Fin m) ⊕ Fin r
  have hAB_sum : A₀.val * B.val + B.val * A₀.val = 0 := by
    have hadd : (A₀.val + B.val) ^ 2 = 0 := hABsq
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hA₀sq, hBsq, zero_add, add_zero] at hadd
    exact hadd
  have hmulL_inl : ∀ (i : Fin r) (c : Idx),
      (A₀.val * B.val) (Sum.inl (Sum.inl i)) c = B.val (Sum.inr i) c := by
    intro i c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hs1 : ∑ x : Fin r,
        A₀.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl x)) * B.val (Sum.inl (Sum.inl x)) c = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hA₀]
      simp [stdBlockEntry]
    have hs2 : ∑ x : Fin m,
        A₀.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr x)) * B.val (Sum.inl (Sum.inr x)) c = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hA₀]
      simp [stdBlockEntry]
    have hs3 : ∑ x : Fin r,
        A₀.val (Sum.inl (Sum.inl i)) (Sum.inr x) * B.val (Sum.inr x) c = B.val (Sum.inr i) c := by
      rw [Finset.sum_eq_single i]
      · rw [hA₀]
        simp [stdBlockEntry]
      · intro k _ hki
        rw [hA₀]
        simp [stdBlockEntry, hki.symm]
      · intro hi_abs
        exact (hi_abs (Finset.mem_univ i)).elim
    rw [hs1, hs2, zero_add, zero_add, hs3]
  have hmulL_mid : ∀ (j : Fin m) (c : Idx),
      (A₀.val * B.val) (Sum.inl (Sum.inr j)) c = 0 := by
    intro j c
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hA₀]
    simp [stdBlockEntry]
  have hmulL_inr : ∀ (i : Fin r) (c : Idx),
      (A₀.val * B.val) (Sum.inr i) c = 0 := by
    intro i c
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hA₀]
    simp [stdBlockEntry]
  have hmulR_mid : ∀ (a : Idx) (j : Fin m),
      (B.val * A₀.val) a (Sum.inl (Sum.inr j)) = 0 := by
    intro a j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hA₀]
    rcases x with (i' | j') | k' <;> simp [stdBlockEntry]
  have hmulR_inr : ∀ (a : Idx) (k : Fin r),
      (B.val * A₀.val) a (Sum.inr k) = B.val a (Sum.inl (Sum.inl k)) := by
    intro a k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hs1 : ∑ x : Fin r,
        B.val a (Sum.inl (Sum.inl x)) * A₀.val (Sum.inl (Sum.inl x)) (Sum.inr k) =
        B.val a (Sum.inl (Sum.inl k)) := by
      rw [Finset.sum_eq_single k]
      · rw [hA₀]
        simp [stdBlockEntry]
      · intro x _ hxk
        rw [hA₀]
        simp [stdBlockEntry, hxk]
      · intro hk_abs
        exact (hk_abs (Finset.mem_univ k)).elim
    have hs2 : ∑ x : Fin m,
        B.val a (Sum.inl (Sum.inr x)) * A₀.val (Sum.inl (Sum.inr x)) (Sum.inr k) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hA₀]
      simp [stdBlockEntry]
    have hs3 : ∑ x : Fin r, B.val a (Sum.inr x) * A₀.val (Sum.inr x) (Sum.inr k) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hA₀]
      simp [stdBlockEntry]
    rw [hs1, hs2, hs3, add_zero, add_zero]
  have hB21 : ∀ j i, B.val (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = 0 := by
    intro j i
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inl (Sum.inr j)) (Sum.inr i)) hAB_sum
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL_mid, hmulR_inr, zero_add] at h
    exact h
  have hB31 : ∀ i k, B.val (Sum.inr i) (Sum.inl (Sum.inl k)) = 0 := by
    intro i k
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inr i) (Sum.inr k)) hAB_sum
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL_inr, hmulR_inr, zero_add] at h
    exact h
  have hB32 : ∀ i j, B.val (Sum.inr i) (Sum.inl (Sum.inr j)) = 0 := by
    intro i j
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)))
      hAB_sum
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL_inl, hmulR_mid, add_zero] at h
    exact h
  have hB33 : ∀ i k,
      B.val (Sum.inr i) (Sum.inr k) = -B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)) := by
    intro i k
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inl (Sum.inl i)) (Sum.inr k)) hAB_sum
    rw [Matrix.add_apply, Matrix.zero_apply, hmulL_inl, hmulR_inr] at h
    exact eq_neg_of_add_eq_zero_left h
  have hB11_sq : block11 B ^ 2 = 0 := by
    ext i k
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)))
      hBsq
    rw [sq, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    have hmid : ∑ j : Fin m, B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) *
        B.val (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl k)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hB21, mul_zero]
    have hbot : ∑ l : Fin r, B.val (Sum.inl (Sum.inl i)) (Sum.inr l) *
        B.val (Sum.inr l) (Sum.inl (Sum.inl k)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hB31, mul_zero]
    rw [hmid, hbot, add_zero, add_zero] at h
    simpa [sq, Matrix.mul_apply, block11] using h
  have hB22_sq : block22 B ^ 2 = 0 := by
    ext i j
    have h := congrArg (fun M : Matrix Idx Idx K ↦ M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)))
      hBsq
    rw [sq, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    have htop : ∑ l : Fin r, B.val (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl l)) *
        B.val (Sum.inl (Sum.inl l)) (Sum.inl (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hB21, zero_mul]
    have hbot : ∑ l : Fin r, B.val (Sum.inl (Sum.inr i)) (Sum.inr l) *
        B.val (Sum.inr l) (Sum.inl (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hB32, mul_zero]
    rw [htop, hbot, zero_add, add_zero] at h
    simpa [sq, Matrix.mul_apply, block22] using h
  exact ⟨hB21, hB31, hB32, hB33, Matrix.trace_eq_zero_of_sq_eq_zero hB11_sq,
    Matrix.trace_eq_zero_of_sq_eq_zero hB22_sq⟩

private theorem finrank_blockUpperSubmodule_le (K : Type*) [Field K] (r m : ℕ) :
    Module.finrank K (blockUpperSubmodule K r m) ≤
      (r ^ 2 - 1) + (m ^ 2 - 1) + (r * m + m * r + r ^ 2) := by
  let Codom := sl (Fin r) K × sl (Fin m) K ×
    (Fin r → Fin m → K) × (Fin m → Fin r → K) × (Fin r → Fin r → K)
  let ιM₀ : blockUpperSubmodule K r m →ₗ[K] Codom :=
    { toFun := fun ⟨B, hB⟩ ↦
        (⟨block11 B, hB.2.2.2.2.1⟩, ⟨block22 B, hB.2.2.2.2.2⟩,
          block12 B, block23 B, block13 B)
      map_add' := fun B C ↦ by ext <;> rfl
      map_smul' := fun c B ↦ by ext <;> rfl }
  have hι_inj : Function.Injective ιM₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ⟨B, hB21, hB31, hB32, hB33, htr11, htr22⟩ hB
    rw [LinearMap.mem_ker] at hB
    have h11 : ∀ i k, B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)) = 0 := fun i k ↦ by
      have h := congrArg (fun x : Codom ↦ x.1.val i k) hB
      simpa [ιM₀, block11] using h
    have h22 : ∀ i j, B.val (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = 0 := fun i j ↦ by
      have h := congrArg (fun x : Codom ↦ x.2.1.val i j) hB
      simpa [ιM₀, block22] using h
    have h12 : ∀ i j, B.val (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := fun i j ↦ by
      have h := congrArg (fun x : Codom ↦ x.2.2.1 i j) hB
      simpa [ιM₀, block12] using h
    have h23 : ∀ j k, B.val (Sum.inl (Sum.inr j)) (Sum.inr k) = 0 := fun j k ↦ by
      have h := congrArg (fun x : Codom ↦ x.2.2.2.1 j k) hB
      simpa [ιM₀, block23] using h
    have h13 : ∀ i k, B.val (Sum.inl (Sum.inl i)) (Sum.inr k) = 0 := fun i k ↦ by
      have h := congrArg (fun x : Codom ↦ x.2.2.2.2 i k) hB
      simpa [ιM₀, block13] using h
    apply Subtype.ext
    apply Subtype.ext
    ext a c
    change B.val a c = 0
    rcases a with (i | j) | i <;> rcases c with (k | l) | k
    · exact h11 i k
    · exact h12 i l
    · exact h13 i k
    · exact hB21 j k
    · exact h22 j l
    · exact h23 j k
    · exact hB31 i k
    · exact hB32 i l
    · rw [hB33 i k, h11 i k, neg_zero]
  have hfin_M₀ : Module.finrank K (blockUpperSubmodule K r m) ≤ Module.finrank K Codom :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hfin_Codom : Module.finrank K Codom =
      (r ^ 2 - 1) + (m ^ 2 - 1) + (r * m + m * r + r ^ 2) := by
    simp only [Codom, Module.finrank_prod, TauCeti.finrank_sl, Fintype.card_fin]
    have h3 : Module.finrank K (Fin r → Fin m → K) = r * m := by
      simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    have h4 : Module.finrank K (Fin m → Fin r → K) = m * r := by
      simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    have h5 : Module.finrank K (Fin r → Fin r → K) = r ^ 2 := by
      have h5' : Module.finrank K (Fin r → Fin r → K) = r * r := by
        simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
      rw [h5', ← sq]
    rw [h3, h4, h5]
    omega
  exact hfin_Codom ▸ hfin_M₀

private theorem rank_arith_lt {r n : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ n) :
    (r ^ 2 - 1) + ((n - 2 * r) ^ 2 - 1) + (r * (n - 2 * r) + (n - 2 * r) * r + r ^ 2) <
      n ^ 2 - 2 * n := by
  by_cases heq : n = 2 * r
  · have hnr : n - 2 * r = 0 := by omega
    have h0 : (0 : ℕ) ^ 2 - 1 = 0 := rfl
    rw [hnr, h0]
    simp only [add_zero]
    have h1r : 1 ≤ r ^ 2 := by nlinarith
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith
    zify [h1r, h2n]
    nlinarith
  · have hlt2r : 2 * r < n := by omega
    have h1r : 1 ≤ r ^ 2 := by nlinarith
    have h1nr : 1 ≤ (n - 2 * r) ^ 2 := by
      have hpos : 1 ≤ n - 2 * r := by omega
      nlinarith
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith
    zify [h1r, h1nr, h2r, h2n]
    nlinarith

/-- When `4 ≤ n` and `2 ≤ A.1.rank` with `A.1 ^ 2 = 0`, the span of anticommuting square-zero
partners has dimension strictly less than `n ^ 2 - 2 * n`. -/
theorem anticommSqZeroSpanDim_lt_of_two_le_rank {K : Type*} [Field K]
    {n : ℕ} (A : sl (Fin n) K) (hsq : A.val ^ 2 = 0) (hr : 2 ≤ A.val.rank) :
    anticommSqZeroSpanDim A < n ^ 2 - 2 * n := by
  have h2r : 2 * A.val.rank ≤ n := two_mul_rank_le_of_sq_eq_zero hsq
  obtain ⟨b, hb⟩ := two_le_rank_conj_block A hsq
  let Idx := (Fin A.val.rank ⊕ Fin (n - 2 * A.val.rank)) ⊕ Fin A.val.rank
  let Φ := basisConjSlEquiv b
  let A₀ : sl Idx K := Φ A
  let S₀Set : Set (sl Idx K) := {B : sl Idx K | B.val ^ 2 = 0 ∧ (A₀ + B).val ^ 2 = 0}
  have himg : Φ '' anticommSqZeroSet A = S₀Set := by
    ext Y
    constructor
    · rintro ⟨B, hB, rfl⟩
      rw [mem_anticommSqZeroSet_iff] at hB
      refine ⟨(basisConjSlEquiv_sq_eq_zero_iff b B).mp hB.1, ?_⟩
      rw [← map_add]
      exact (basisConjSlEquiv_sq_eq_zero_iff b (A + B)).mp hB.2
    · intro hY
      refine ⟨Φ.symm Y, ?_, Φ.apply_symm_apply Y⟩
      rw [mem_anticommSqZeroSet_iff]
      refine ⟨(basisConjSlEquiv_sq_eq_zero_iff b (Φ.symm Y)).mpr (by simpa [Φ] using hY.1), ?_⟩
      apply (basisConjSlEquiv_sq_eq_zero_iff b (A + Φ.symm Y)).mpr
      rw [map_add, Φ.apply_symm_apply]
      exact hY.2
  have hspan : Submodule.span K S₀Set =
      Submodule.map Φ.toLinearMap (Submodule.span K (anticommSqZeroSet A)) := by
    rw [← himg, Submodule.map_span]
    rfl
  have hdim_eq : anticommSqZeroSpanDim A = Module.finrank K (Submodule.span K S₀Set) := by
    rw [anticommSqZeroSpanDim_def, hspan, LinearEquiv.finrank_map_eq]
  have hA₀_sq : (basisConjSlEquiv b A).val ^ 2 = 0 := (basisConjSlEquiv_sq_eq_zero_iff b A).mp hsq
  have hsub : S₀Set ⊆ (blockUpperSubmodule K A.val.rank (n - 2 * A.val.rank) : Set (sl Idx K)) := by
    intro B hB
    exact mem_blockUpperSubmodule_of_anticomm (basisConjSlEquiv b A) B hb hA₀_sq hB.1 hB.2
  have hfin_le : anticommSqZeroSpanDim A ≤
      Module.finrank K (blockUpperSubmodule K A.val.rank (n - 2 * A.val.rank)) := by
    rw [hdim_eq]
    exact Submodule.finrank_mono (Submodule.span_le.mpr hsub)
  exact lt_of_le_of_lt
    (le_trans hfin_le (finrank_blockUpperSubmodule_le K A.val.rank (n - 2 * A.val.rank)))
    (rank_arith_lt hr h2r)

/-! ### 6. Rank-One Preservation -/

/-- Any linear automorphism of `sl (Fin n) K` (`3 ≤ n`) preserving the square-zero cone maps
every rank-one square-zero element to a rank-one square-zero element. -/
theorem rank_map_eq_one_of_sq_eq_zero {K : Type*} [Field K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hsq_iff : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 ↔ (Φ x).val ^ 2 = 0)
    {x : sl (Fin n) K} (hsq : x.val ^ 2 = 0) (hr : x.val.rank = 1) :
    (Φ x).val.rank = 1 := by
  have hΦsq : (Φ x).val ^ 2 = 0 := (hsq_iff x).mp hsq
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hx0' : x.val = 0 := congrArg Subtype.val hx0
    rw [hx0', Matrix.rank_zero] at hr
    omega
  have hΦx_ne : Φ x ≠ 0 := by
    intro h0
    apply hx_ne
    exact Φ.injective (h0.trans (map_zero Φ).symm)
  have hΦx_mat_ne : (Φ x).val ≠ 0 := fun h ↦ hΦx_ne (Subtype.ext h)
  have hpos : 0 < (Φ x).val.rank := rank_pos_of_ne_zero hΦx_mat_ne
  have h2r : 2 * (Φ x).val.rank ≤ n := two_mul_rank_le_of_sq_eq_zero hΦsq
  by_cases hn3 : n = 3
  · omega
  · by_contra hne1
    have hr2 : 2 ≤ (Φ x).val.rank := by omega
    have hlow : n ^ 2 - 2 * n ≤ anticommSqZeroSpanDim x :=
      sq_sub_two_mul_le_anticommSqZeroSpanDim_of_rank_one hn x hr
    have heq : anticommSqZeroSpanDim (Φ x) = anticommSqZeroSpanDim x :=
      anticommSqZeroSpanDim_map_of_sq_eq_zero_iff Φ hsq_iff x
    have hhigh : anticommSqZeroSpanDim (Φ x) < n ^ 2 - 2 * n :=
      anticommSqZeroSpanDim_lt_of_two_le_rank (Φ x) hΦsq hr2
    omega

end LieAlgebra.SpecialLinear
