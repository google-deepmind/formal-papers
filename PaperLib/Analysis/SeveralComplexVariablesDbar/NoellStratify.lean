module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellAlgebra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellPeel
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

/-!
# Real-Algebraic Levi Stratification with Diagonal Jacobian and Constant-Rank Minors

This file constructs the finite real-algebraic stratification of the Levi-degeneracy locus
`Z₀ = {x ∈ S^{2n-1} | det H_Q(x) = 0}` used in the proof of Noell's homogeneous bumping theorem
(`Complex.noell_homogeneousBumping`).

## Main declarations

* `Complex.LeviStratum`: bundled data of a single stratum `M = Y \ YNext` of `Z₀`, with global
  defining polynomials `f j` vanishing on all of `Y`, witness `h` with `YNext = Y ∩ {h = 0}`,
  diagonal invertible `SDep × SDep` Jacobian on `M`, and constant-rank pivot minors for the
  cone-tangent Levi-kernel matrix `matrixBV` and complex-tangent Levi-kernel matrix `matrixBH`.
* `Complex.exists_levi_stratification`: existence of a finite decreasing closed stratification
  `Z₀ = Y₀ ⊇ Y₁ ⊇ ⋯ ⊇ Y_L = ∅` whose successive differences are `LeviStratum` pieces.
* `Complex.psd_dotProduct_eq_zero_iff_mulVec_eq_zero`,
  `Complex.psd_det_eq_zero_iff_exists_mulVec_eq_zero`,
  `Complex.mulVec_eq_zero_iff_submatrix_rows`,
  `Complex.finrank_ker_mulVecLin_eq_sub`: linear-algebraic helpers used downstream in
  `NoellBishop` and `HomogeneousBumping`.
-/

open Set Filter Topology Matrix
open scoped BigOperators ContDiff

namespace Complex

public section

/-! ### Part 1: Real symmetric PSD Levi-matrix helpers -/

/-- The almost-complex matrix `realJ n` is skew-symmetric. -/
theorem realJ_transpose (n : ℕ) : (realJ n)ᵀ = -realJ n := by
  ext a b
  simp only [transpose_apply, Matrix.neg_apply, realJ_apply]
  split_ifs <;> first | (norm_num; done) | omega

/-- `realJ n` squares to `-1`. -/
theorem realJ_mul_realJ (n : ℕ) : realJ n * realJ n = -1 := by
  have hvec : ∀ x : Fin (2 * n) → ℝ, (realJ n * realJ n) *ᵥ x = (-1) *ᵥ x := fun x ↦ by
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ((TauCeti.complexPiEquivRealPi n).symm x)
    have hx : TauCeti.complexPiEquivRealPi n v.ofLp = x :=
      (TauCeti.complexPiEquivRealPi n).apply_symm_apply x
    rw [← hx, ← Matrix.mulVec_mulVec, realJ_mulVec, realJ_mulVec, smul_smul, Complex.I_mul_I,
      neg_one_smul, WithLp.ofLp_neg, map_neg, neg_mulVec, one_mulVec]
  ext a b
  have h := congrFun (hvec (Pi.single b 1)) a
  simpa [Matrix.mulVec_single] using h

/-- Evaluating `leviRealMatrixPoly Q` at any `x` yields a symmetric real matrix. -/
theorem leviRealMatrixPoly_isSymm {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (x : Fin (2 * n) → ℝ) :
    ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)).IsSymm := by
  ext a b
  simp only [transpose_apply, Matrix.map_apply, leviRealMatrixPoly_apply, map_add, map_sum,
    map_mul, MvPolynomial.eval_C]
  congr 1
  · rw [MvPolynomial.pderiv_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.pderiv_comm c d Q]
    ring

/-- For a smooth plurisubharmonic function `P` represented by `Q`, the evaluated Levi matrix
`leviRealMatrixPoly Q` is positive semidefinite at every point. -/
theorem leviRealMatrixPoly_psd {n : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    (x u : Fin (2 * n) → ℝ) :
    0 ≤ dotProduct u (((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ u) := by
  let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ((TauCeti.complexPiEquivRealPi n).symm x)
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ((TauCeti.complexPiEquivRealPi n).symm u)
  have hx : TauCeti.complexPiEquivRealPi n z.ofLp = x :=
    (TauCeti.complexPiEquivRealPi n).apply_symm_apply x
  have hu : TauCeti.complexPiEquivRealPi n v.ofLp = u :=
    (TauCeti.complexPiEquivRealPi n).apply_symm_apply u
  rw [← hx, ← hu, ← eval_leviRealMatrixPoly_bilinear hPQ z v v]
  have hP_c2 : ContDiffOn ℝ 2 P univ :=
    (hP_sm.of_le (by norm_cast : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have hre_nn := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2).1
    hP_psh z (mem_univ z) v
  linarith

/-- For a real symmetric positive semidefinite matrix `M`, the quadratic form vanishes at `u`
if and only if `M *ᵥ u = 0`. -/
theorem psd_dotProduct_eq_zero_iff_mulVec_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hSym : M.IsSymm) (hPSD : ∀ w, 0 ≤ dotProduct w (M *ᵥ w)) (u : Fin N → ℝ) :
    dotProduct u (M *ᵥ u) = 0 ↔ M *ᵥ u = 0 := by
  constructor
  · intro h0
    ext i
    let w : Fin N → ℝ := Pi.single i 1
    have hquad : ∀ t : ℝ,
        0 ≤ 2 * t * dotProduct w (M *ᵥ u) + t ^ 2 * dotProduct w (M *ᵥ w) := by
      intro t
      have h := hPSD (u + t • w)
      have hsym_uw : dotProduct u (M *ᵥ w) = dotProduct w (M *ᵥ u) := by
        calc dotProduct u (M *ᵥ w)
            = dotProduct (u ᵥ* M) w := dotProduct_mulVec u M w
          _ = dotProduct (Mᵀ *ᵥ u) w := by rw [mulVec_transpose]
          _ = dotProduct (M *ᵥ u) w := by rw [hSym]
          _ = dotProduct w (M *ᵥ u) := dotProduct_comm _ _
      have hexp : dotProduct (u + t • w) (M *ᵥ (u + t • w)) =
          dotProduct u (M *ᵥ u) + 2 * t * dotProduct w (M *ᵥ u) +
            t ^ 2 * dotProduct w (M *ᵥ w) := by
        rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym_uw]
        simp only [smul_eq_mul]
        ring
      rw [hexp, h0, zero_add] at h
      exact h
    have hlin : dotProduct w (M *ᵥ u) = 0 := by
      by_contra hne
      set a := dotProduct w (M *ᵥ u)
      set b := dotProduct w (M *ᵥ w)
      have hb : 0 ≤ b := hPSD w
      let t : ℝ := -a / (b + 1)
      have hden : 0 < b + 1 := by linarith
      have ht := hquad t
      have hneg : 2 * t * a + t ^ 2 * b < 0 := by
        have hcalc : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
          dsimp only [t]
          field_simp [hden.ne']
          ring
        rw [hcalc]
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne
        have hb2 : 0 < b + 2 := by linarith
        have hnum : 0 < a ^ 2 * (b + 2) := mul_pos ha2 hb2
        have hden2 : 0 < (b + 1) ^ 2 := sq_pos_of_pos hden
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
      linarith
    simpa [w, dotProduct, Pi.single_apply] using hlin
  · intro h0
    rw [h0, dotProduct_zero]

/-- For a real symmetric positive semidefinite matrix `M`, `M.det = 0` iff `M` has a nonzero
vector in its kernel. -/
theorem psd_det_eq_zero_iff_exists_mulVec_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M.det = 0 ↔ ∃ u : Fin N → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  constructor
  · intro hdet
    by_contra hno
    push Not at hno
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      by_contra hne
      exact hno u hne hu
    have hbi : Function.Bijective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩
    let e := LinearEquiv.ofBijective M.mulVecLin hbi
    let N_inv : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hinv : M * N_inv = 1 := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
      apply LinearMap.ext
      intro v
      have h1 : N_inv.mulVecLin v = e.symm v := by
        dsimp only [N_inv]
        rw [LinearMap.mulVecLin_toMatrix']
        rfl
      change M.mulVecLin (N_inv.mulVecLin v) = v
      rw [h1]
      exact e.apply_symm_apply v
    have hdet1 : M.det * N_inv.det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    rw [hdet, zero_mul] at hdet1
    exact zero_ne_one hdet1
  · rintro ⟨u, hu, hMu⟩
    by_contra hne
    have hinj := Matrix.mulVec_injective_of_det_ne_zero hne
    exact hu (hinj (by rw [hMu, Matrix.mulVec_zero]))

/-- For smooth PSH `P` represented by `Q`, `(TauCeti.leviForm P z v v).re = 0` iff
`H_Q(TauCeti.complexPiEquivRealPi n z.ofLp) *ᵥ TauCeti.complexPiEquivRealPi n v.ofLp = 0`. -/
theorem leviForm_re_eq_zero_iff_mulVec_eq_zero {n : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    (z v : EuclideanSpace ℂ (Fin n)) :
    (TauCeti.leviForm P z v v).re = 0 ↔
      ((leviRealMatrixPoly Q).map
        (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp))) *ᵥ
        TauCeti.complexPiEquivRealPi n v.ofLp = 0 := by
  rw [← psd_dotProduct_eq_zero_iff_mulVec_eq_zero (leviRealMatrixPoly_isSymm Q _)
    (leviRealMatrixPoly_psd hP_psh hP_sm hPQ _)]
  rw [← eval_leviRealMatrixPoly_bilinear hPQ z v v]
  constructor <;> intro h <;> linarith

/-- If `v` is in the kernel of the evaluated Levi matrix at `z`, then `TauCeti.leviForm P z v w = 0`
for all `w`. -/
theorem leviForm_eq_zero_of_mulVec_eq_zero {n : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    {z v : EuclideanSpace ℂ (Fin n)}
    (hv : ((leviRealMatrixPoly Q).map
      (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp))) *ᵥ
      TauCeti.complexPiEquivRealPi n v.ofLp = 0)
    (w : EuclideanSpace ℂ (Fin n)) :
    TauCeti.leviForm P z v w = 0 := by
  have hre : ∀ u : EuclideanSpace ℂ (Fin n), (TauCeti.leviForm P z v u).re = 0 := fun u ↦ by
    have h := eval_leviRealMatrixPoly_bilinear hPQ z u v
    let M := (leviRealMatrixPoly Q).map
      (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp))
    have hsym : M.IsSymm := leviRealMatrixPoly_isSymm Q (TauCeti.complexPiEquivRealPi n z.ofLp)
    rw [hv, dotProduct_zero] at h
    have hsym' : (TauCeti.leviForm P z v u).re = (TauCeti.leviForm P z u v).re := by
      have h1 := eval_leviRealMatrixPoly_bilinear hPQ z v u
      have h2 := eval_leviRealMatrixPoly_bilinear hPQ z u v
      have hdot : dotProduct (TauCeti.complexPiEquivRealPi n v.ofLp)
            (M *ᵥ TauCeti.complexPiEquivRealPi n u.ofLp) =
          dotProduct (TauCeti.complexPiEquivRealPi n u.ofLp)
            (M *ᵥ TauCeti.complexPiEquivRealPi n v.ofLp) := by
        calc _ = dotProduct ((TauCeti.complexPiEquivRealPi n v.ofLp) ᵥ* M)
              (TauCeti.complexPiEquivRealPi n u.ofLp) := dotProduct_mulVec _ _ _
          _ = dotProduct (Mᵀ *ᵥ TauCeti.complexPiEquivRealPi n v.ofLp)
              (TauCeti.complexPiEquivRealPi n u.ofLp) := by rw [mulVec_transpose]
          _ = dotProduct (M *ᵥ TauCeti.complexPiEquivRealPi n v.ofLp)
              (TauCeti.complexPiEquivRealPi n u.ofLp) := by rw [hsym]
          _ = _ := dotProduct_comm _ _
      linarith
    linarith
  apply Complex.ext
  · exact hre w
  · have him := hre (I • w)
    have hlin : TauCeti.leviForm P z v (I • w) = I * TauCeti.leviForm P z v w := by
      simp
    rw [hlin] at him
    simpa [Complex.mul_re] using him

/-! ### Part 2: Maximal nonvanishing minors and Cramer kernel criterion -/

/-- For any polynomial matrix `B` and prime ideal `P`, there exists a maximal rank `r` with an
`r × r` minor outside `P` such that every `(r + 1) × (r + 1)` minor lies in `P`. -/
lemma exists_max_minor_not_mem_prime {N : ℕ} {ι : Type*}
    (P : Ideal (MvPolynomial (Fin N) ℝ)) [P.IsPrime]
    (B : Matrix ι (Fin N) (MvPolynomial (Fin N) ℝ)) :
    ∃ (r : ℕ) (rows : Fin r ↪ ι) (cols : Fin r ↪ Fin N),
      (B.submatrix rows cols).det ∉ P ∧
      ∀ (rows' : Fin (r + 1) ↪ ι) (cols' : Fin (r + 1) ↪ Fin N),
        (B.submatrix rows' cols').det ∈ P := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun r ↦
    ∃ (rows : Fin r ↪ ι) (cols : Fin r ↪ Fin N), (B.submatrix rows cols).det ∉ P
  have h0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ N, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, ?_⟩
    rw [Matrix.det_isEmpty]
    exact Ideal.IsPrime.ne_top inferInstance ∘ (Ideal.eq_top_iff_one P).mpr
  let r := S.max' ⟨0, h0⟩
  have hr_mem : r ∈ S := Finset.max'_mem S ⟨0, h0⟩
  rw [Finset.mem_filter] at hr_mem
  obtain ⟨rows, cols, hdet_not⟩ := hr_mem.2
  refine ⟨r, rows, cols, hdet_not, fun rows' cols' ↦ ?_⟩
  by_contra hmem
  have hr1_le : r + 1 ≤ N := by
    have := Fintype.card_le_of_injective cols' cols'.injective
    simpa using this
  have hr1_mem : r + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, rows', cols', hmem⟩
  have hle : r + 1 ≤ r := Finset.le_max' S (r + 1) hr1_mem
  omega

/-- Cramer row-reduction lemma: if an `r × r` submatrix `(rows, cols)` of `M` is invertible and
every `(r + 1) × (r + 1)` minor of `M` vanishes, then every row of `M` is a linear combination of
the pivot rows `rows`. -/
lemma exists_row_combination_of_minor_ne_zero {N r : ℕ} {ι : Type*}
    {M : Matrix ι (Fin N) ℝ} {rows : Fin r ↪ ι} {cols : Fin r ↪ Fin N}
    (hdet : (M.submatrix rows cols).det ≠ 0)
    (hsucc : ∀ (rows' : Fin (r + 1) ↪ ι) (cols' : Fin (r + 1) ↪ Fin N),
      (M.submatrix rows' cols').det = 0)
    (i : ι) :
    ∃ c : Fin r → ℝ, ∀ k : Fin N, M i k = ∑ a : Fin r, c a * M (rows a) k := by
  classical
  by_cases hi : i ∈ Set.range rows
  · obtain ⟨a₀, rfl⟩ := hi
    refine ⟨Pi.single a₀ 1, fun k ↦ ?_⟩
    simp [Pi.single_apply]
  · let Piv : Matrix (Fin r) (Fin r) ℝ := M.submatrix rows cols
    have hPiv_unit : IsUnit Piv.det := isUnit_iff_ne_zero.mpr hdet
    let c : Fin r → ℝ := (fun b ↦ M i (cols b)) ᵥ* Piv⁻¹
    refine ⟨c, fun k ↦ ?_⟩
    by_cases hk : k ∈ Set.range cols
    · obtain ⟨b₀, rfl⟩ := hk
      have hc : c ᵥ* Piv = fun b ↦ M i (cols b) := by
        dsimp only [c]
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Piv hPiv_unit, Matrix.vecMul_one]
      have hcb := congrFun hc b₀
      simpa [vecMul, dotProduct, Piv, submatrix_apply] using hcb.symm
    · let rows' : Fin (r + 1) ↪ ι :=
        ⟨Fin.snoc rows i, by
          intro x y
          refine Fin.lastCases ?_ (fun a ↦ ?_) x <;>
            refine Fin.lastCases ?_ (fun b ↦ ?_) y <;> intro hxy
          · rfl
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
            exact hi ⟨b, hxy.symm⟩
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
            exact hi ⟨a, hxy⟩
          · simp only [Fin.snoc_castSucc] at hxy
            exact congrArg Fin.castSucc (rows.injective hxy)⟩
      let cols' : Fin (r + 1) ↪ Fin N :=
        ⟨Fin.snoc cols k, by
          intro x y
          refine Fin.lastCases ?_ (fun a ↦ ?_) x <;>
            refine Fin.lastCases ?_ (fun b ↦ ?_) y <;> intro hxy
          · rfl
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
            exact hk ⟨b, hxy.symm⟩
          · exfalso
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
            exact hk ⟨a, hxy⟩
          · simp only [Fin.snoc_castSucc] at hxy
            exact congrArg Fin.castSucc (cols.injective hxy)⟩
      let e : Fin r ⊕ Unit ≃ Fin (r + 1) :=
        { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last r)
          invFun := Fin.lastCases (Sum.inr ()) Sum.inl
          left_inv := fun x ↦ by cases x <;> simp
          right_inv := fun x ↦ by refine Fin.lastCases (by simp) (fun a ↦ by simp) x }
      let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := M.submatrix rows' cols'
      have hAdet : A.det = 0 := hsucc rows' cols'
      let A_blk : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ := A.submatrix e e
      have hA_blk_det : A_blk.det = 0 := by
        rw [Matrix.det_submatrix_equiv_self e A, hAdet]
      let L_blk : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ :=
        Matrix.fromBlocks 1 0 (Matrix.of fun _ a ↦ -c a) 1
      have hL_det : L_blk.det = 1 := by
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
      let B_col : Matrix (Fin r) Unit ℝ := Matrix.of fun a _ ↦ M (rows a) k
      let C_row : Matrix Unit (Fin r) ℝ := Matrix.of fun _ b ↦ M i (cols b)
      let D_entry : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ M i k
      have hrows_cast : ∀ a : Fin r, rows' a.castSucc = rows a := fun a ↦ by
        dsimp only [rows', Function.Embedding.coeFn_mk]
        exact Fin.snoc_castSucc (α := fun _ ↦ ι) i (⇑rows) a
      have hrows_last : rows' (Fin.last r) = i := by
        dsimp only [rows', Function.Embedding.coeFn_mk]
        exact Fin.snoc_last (α := fun _ ↦ ι) i (⇑rows)
      have hcols_cast : ∀ b : Fin r, cols' b.castSucc = cols b := fun b ↦ by
        dsimp only [cols', Function.Embedding.coeFn_mk]
        exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) k (⇑cols) b
      have hcols_last : cols' (Fin.last r) = k := by
        dsimp only [cols', Function.Embedding.coeFn_mk]
        exact Fin.snoc_last (α := fun _ ↦ Fin N) k (⇑cols)
      have hA_eq : A_blk = Matrix.fromBlocks Piv B_col C_row D_entry := by
        ext x y
        cases x <;> cases y <;>
          simp [A_blk, A, e, Piv, B_col, C_row, D_entry,
            hrows_cast, hrows_last, hcols_cast, hcols_last]
      have hprod : L_blk * A_blk =
          Matrix.fromBlocks Piv B_col 0
            (Matrix.of fun _ _ ↦ M i k - ∑ a : Fin r, c a * M (rows a) k) := by
        rw [hA_eq]
        dsimp only [L_blk]
        rw [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
          Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.one_mul]
        congr 1
        · ext x y
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
            C_row, Piv, submatrix_apply, neg_mul, Finset.sum_neg_distrib]
          have hc : c ᵥ* Piv = fun b ↦ M i (cols b) := by
            dsimp only [c]
            rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Piv hPiv_unit, Matrix.vecMul_one]
          have hcb := congrFun hc y
          simp only [vecMul, dotProduct, Piv, submatrix_apply] at hcb
          linarith
        · ext x y
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, B_col, D_entry,
            neg_mul, Finset.sum_neg_distrib]
          ring
      have hprod_det : (L_blk * A_blk).det = 0 := by
        rw [Matrix.det_mul, hL_det, hA_blk_det, mul_zero]
      rw [hprod, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_unique (Matrix.of fun (_ : Unit) (_ : Unit) ↦
          M i k - ∑ a : Fin r, c a * M (rows a) k)] at hprod_det
      simp only [Matrix.of_apply] at hprod_det
      have hdiff0 : M i k - ∑ a : Fin r, c a * M (rows a) k = 0 :=
        (mul_eq_zero.mp hprod_det).resolve_left hdet
      linarith

/-- Under the maximal-minor hypothesis, `M *ᵥ v = 0` iff the pivot rows vanish on `v`. -/
theorem mulVec_eq_zero_iff_submatrix_rows {N r : ℕ} {ι : Type*}
    {M : Matrix ι (Fin N) ℝ} {rows : Fin r ↪ ι} {cols : Fin r ↪ Fin N}
    (hdet : (M.submatrix rows cols).det ≠ 0)
    (hsucc : ∀ (rows' : Fin (r + 1) ↪ ι) (cols' : Fin (r + 1) ↪ Fin N),
      (M.submatrix rows' cols').det = 0)
    (v : Fin N → ℝ) :
    M *ᵥ v = 0 ↔ ∀ a : Fin r, (M *ᵥ v) (rows a) = 0 := by
  constructor
  · intro hv a; rw [hv]; rfl
  · intro hv
    ext i
    obtain ⟨c, hc⟩ := exists_row_combination_of_minor_ne_zero hdet hsucc i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv ⊢
    calc ∑ k : Fin N, M i k * v k
        = ∑ k : Fin N, (∑ a : Fin r, c a * M (rows a) k) * v k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
      _ = ∑ a : Fin r, c a * ∑ k : Fin N, M (rows a) k * v k := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ by rw [hv a, mul_zero]

/-- Under the maximal-minor hypothesis, the kernel of `M.mulVecLin` has dimension `N - r`. -/
theorem finrank_ker_mulVecLin_eq_sub {N r : ℕ} {ι : Type*}
    {M : Matrix ι (Fin N) ℝ} {rows : Fin r ↪ ι} {cols : Fin r ↪ Fin N}
    (hdet : (M.submatrix rows cols).det ≠ 0)
    (hsucc : ∀ (rows' : Fin (r + 1) ↪ ι) (cols' : Fin (r + 1) ↪ Fin N),
      (M.submatrix rows' cols').det = 0) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = N - r := by
  classical
  let Free := {k : Fin N // k ∉ Set.range cols}
  let Piv : Matrix (Fin r) (Fin r) ℝ := M.submatrix rows cols
  have hPiv_unit : IsUnit Piv.det := isUnit_iff_ne_zero.mpr hdet
  let toFree : LinearMap.ker M.mulVecLin →ₗ[ℝ] (Free → ℝ) :=
    { toFun := fun v k ↦ v.val k.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective toFree := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h0
    have hv_free : ∀ k : Fin N, k ∉ Set.range cols → v k = 0 := fun k hk ↦
      congrFun h0 ⟨k, hk⟩
    have hv_piv : Piv *ᵥ (v ∘ cols) = 0 := by
      ext a
      have hrow : (M *ᵥ v) (rows a) = 0 := by
        rw [LinearMap.mem_ker] at hv
        exact congrFun hv (rows a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Piv, submatrix_apply,
        Function.comp_apply] at hrow ⊢
      have hsplit : ∑ k : Fin N, M (rows a) k * v k =
          ∑ b : Fin r, M (rows a) (cols b) * v (cols b) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols))]
        · exact Finset.sum_image fun _ _ _ _ h ↦ cols.injective h
        · intro k _ hk
          have hk' : k ∉ Set.range cols := by
            simpa [Finset.mem_image] using hk
          rw [hv_free k hk', mul_zero]
      linarith
    have hv_cols : v ∘ cols = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [hv_piv, Matrix.mulVec_zero])
    ext k
    by_cases hk : k ∈ Set.range cols
    · obtain ⟨b, rfl⟩ := hk
      exact congrFun hv_cols b
    · exact hv_free k hk
  have hsurj : Function.Surjective toFree := by
    intro w
    let rhs : Fin r → ℝ := fun a ↦ -(∑ k : Free, M (rows a) k.val * w k)
    let u : Fin r → ℝ := Piv⁻¹ *ᵥ rhs
    let v : Fin N → ℝ := fun k ↦
      if hk : ∃ b : Fin r, cols b = k then u hk.choose else w ⟨k, hk⟩
    have hv_cols : ∀ b : Fin r, v (cols b) = u b := fun b ↦ by
      have hex : ∃ b' : Fin r, cols b' = cols b := ⟨b, rfl⟩
      simp only [v, hex, ↓reduceDIte]
      exact congrArg u (cols.injective hex.choose_spec)
    have hv_free : ∀ k : Free, v k.val = w k := fun k ↦ by
      have hnot : ¬ ∃ b : Fin r, cols b = k.val := k.property
      simp only [v, hnot, ↓reduceDIte]
      rfl
    have hMv : M *ᵥ v = 0 := by
      rw [mulVec_eq_zero_iff_submatrix_rows hdet hsucc]
      intro a
      simp only [Matrix.mulVec, dotProduct]
      have hsplit : ∑ k : Fin N, M (rows a) k * v k =
          (∑ b : Fin r, M (rows a) (cols b) * u b) +
            ∑ k : Free, M (rows a) k.val * w k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ Set.range cols)]
        congr 1
        · have hfilt : Finset.univ.filter (fun k ↦ k ∈ Set.range cols) =
              Finset.univ.image cols := by
            ext k; simp
          rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ cols.injective h]
          refine Finset.sum_congr rfl fun b _ ↦ by rw [hv_cols b]
        · refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun k _ ↦ ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩, rfl⟩)
            (fun k hk ↦ by rw [hv_free ⟨k, (Finset.mem_filter.mp hk).2⟩])
      rw [hsplit]
      have hPiv_u : (Piv *ᵥ u) a = rhs a := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Piv hPiv_unit, Matrix.one_mulVec]
      simp only [Matrix.mulVec, dotProduct, Piv, submatrix_apply, rhs] at hPiv_u
      linarith
    refine ⟨⟨v, LinearMap.mem_ker.mpr hMv⟩, funext hv_free⟩
  have heq := (LinearEquiv.ofBijective toFree ⟨hinj, hsurj⟩).finrank_eq
  rw [heq, Module.finrank_pi]
  have hcard : Fintype.card Free = N - r := by
    have h1 : Fintype.card Free =
        (Finset.univ.filter (fun k : Fin N ↦ k ∉ Set.range cols)).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter (fun k : Fin N ↦ k ∈ Set.range cols)).card = r := by
      have hfilt : Finset.univ.filter (fun k : Fin N ↦ k ∈ Set.range cols) =
          Finset.univ.image cols := by
        ext k; simp
      rw [hfilt, Finset.card_image_of_injective _ cols.injective, Finset.card_fin]
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun k ↦ k ∈ Set.range cols)
    rw [h2, Finset.card_fin] at h3
    omega
  exact hcard

/-! ### Part 3: Real zero loci, cone gradient matrices, and Levi stratification -/

/-- Taking the radical of an ideal does not change its zero locus over a field. -/
theorem zeroLocus_radical {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) :
    MvPolynomial.zeroLocus K I.radical = MvPolynomial.zeroLocus K I := by
  ext x
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx p hp; exact hx p (Ideal.le_radical hp)
  · intro hx p ⟨n, hn⟩
    have hpow : (MvPolynomial.aeval x p) ^ n = 0 := by
      rw [← map_pow]; exact hx (p ^ n) hn
    by_contra hne
    exact pow_ne_zero n hne hpow

/-- Adjoining a single polynomial `h` intersects the zero locus with `{aeval x h = 0}`. -/
theorem zeroLocus_sup_span_singleton {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (h : MvPolynomial σ k) :
    MvPolynomial.zeroLocus K (I ⊔ Ideal.span {h}) =
      {x ∈ MvPolynomial.zeroLocus K I | MvPolynomial.aeval x h = 0} := by
  refine Set.ext fun x ↦ ?_
  change (x ∈ MvPolynomial.zeroLocus K (I ⊔ Ideal.span {h})) ↔
    (x ∈ MvPolynomial.zeroLocus K I ∧ MvPolynomial.aeval x h = 0)
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx
    exact ⟨fun p hp ↦ hx p (Ideal.mem_sup_left hp),
      hx h (Ideal.mem_sup_right (Ideal.subset_span rfl))⟩
  · rintro ⟨hxI, hxh⟩ p hp
    rw [Submodule.mem_sup] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [map_add, map_mul, hxI a ha, hxh, zero_mul, add_zero]

/-- The sphere-projected gradient matrix `A_cone(f)`: on the unit sphere `S^{N-1}`, row `j`
is `∇f_j(x) - (∇f_j(x) · x) x`, which is the gradient of `z ↦ f_j(z / ‖z‖)`. -/
noncomputable def coneGradMatrix {N : ℕ} {ι : Type*}
    (f : ι → MvPolynomial (Fin N) ℝ) :
    Matrix ι (Fin N) (MvPolynomial (Fin N) ℝ) :=
  Matrix.of fun j k ↦
    MvPolynomial.pderiv k (f j) -
      (∑ a : Fin N, MvPolynomial.pderiv a (f j) * MvPolynomial.X a) * MvPolynomial.X k

/-- Entry formula for `coneGradMatrix`. -/
@[simp] theorem coneGradMatrix_apply {N : ℕ} {ι : Type*}
    (f : ι → MvPolynomial (Fin N) ℝ) (j : ι) (k : Fin N) :
    coneGradMatrix f j k =
      MvPolynomial.pderiv k (f j) -
        (∑ a : Fin N, MvPolynomial.pderiv a (f j) * MvPolynomial.X a) * MvPolynomial.X k := by
  rfl

/-- The stacked polynomial matrix `B_V` whose kernel at `x ∈ M` is `T_x(C(M)) ∩ ker L_P(x)`. -/
noncomputable def matrixBV {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (f : ι → MvPolynomial (Fin (2 * n)) ℝ) :
    Matrix (ι ⊕ Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  Matrix.of fun r k ↦
    Sum.elim (fun j ↦ coneGradMatrix f j k) (fun a ↦ leviRealMatrixPoly Q a k) r

/-- Left-block entry formula for `matrixBV`. -/
@[simp] theorem matrixBV_apply_inl {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ) (f : ι → MvPolynomial (Fin (2 * n)) ℝ)
    (j : ι) (k : Fin (2 * n)) :
    matrixBV Q f (Sum.inl j) k = coneGradMatrix f j k := by
  rfl

/-- Right-block entry formula for `matrixBV`. -/
@[simp] theorem matrixBV_apply_inr {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ) (f : ι → MvPolynomial (Fin (2 * n)) ℝ)
    (a k : Fin (2 * n)) :
    matrixBV Q f (Sum.inr a) k = leviRealMatrixPoly Q a k := by
  rfl

/-- The stacked polynomial matrix `B_H` whose kernel at `x ∈ M` is `H_x(C(M)) ∩ ker L_P(x)`. -/
noncomputable def matrixBH {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (f : ι → MvPolynomial (Fin (2 * n)) ℝ) :
    Matrix (ι ⊕ ι ⊕ Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  Matrix.of fun r k ↦
    Sum.elim (fun j ↦ coneGradMatrix f j k)
      (Sum.elim
        (fun j ↦ ∑ a : Fin (2 * n), coneGradMatrix f j a * MvPolynomial.C (realJ n a k))
        (fun a ↦ leviRealMatrixPoly Q a k)) r

/-- Evaluating `matrixBV` at `x` and applying to `v` gives `(A_cone(x) *ᵥ v, H_Q(x) *ᵥ v)`. -/
theorem matrixBV_mulVec_eq_zero_iff {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ) (f : ι → MvPolynomial (Fin (2 * n)) ℝ)
    (x v : Fin (2 * n) → ℝ) :
    ((matrixBV Q f).map (MvPolynomial.eval x)) *ᵥ v = 0 ↔
      (((coneGradMatrix f).map (MvPolynomial.eval x)) *ᵥ v = 0 ∧
        ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ v = 0) := by
  constructor
  · intro h
    constructor <;> ext i
    · simpa [matrixBV, Matrix.mulVec, dotProduct] using congrFun h (Sum.inl i)
    · simpa [matrixBV, Matrix.mulVec, dotProduct] using congrFun h (Sum.inr i)
  · rintro ⟨h1, h2⟩
    ext r
    cases r with
    | inl j => simpa [matrixBV, Matrix.mulVec, dotProduct] using congrFun h1 j
    | inr a => simpa [matrixBV, Matrix.mulVec, dotProduct] using congrFun h2 a

/-- Evaluating `matrixBH` at `x` and applying to `v` vanishes iff `A_cone(x) *ᵥ v = 0`,
`A_cone(x) *ᵥ (J *ᵥ v) = 0`, and `H_Q(x) *ᵥ v = 0`. -/
theorem matrixBH_mulVec_eq_zero_iff {n : ℕ} {ι : Type*}
    (Q : MvPolynomial (Fin (2 * n)) ℝ) (f : ι → MvPolynomial (Fin (2 * n)) ℝ)
    (x v : Fin (2 * n) → ℝ) :
    ((matrixBH Q f).map (MvPolynomial.eval x)) *ᵥ v = 0 ↔
      (((coneGradMatrix f).map (MvPolynomial.eval x)) *ᵥ v = 0 ∧
        ((coneGradMatrix f).map (MvPolynomial.eval x)) *ᵥ (realJ n *ᵥ v) = 0 ∧
        ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ v = 0) := by
  have hmid : ∀ j : ι,
      (((matrixBH Q f).map (MvPolynomial.eval x)) *ᵥ v) (Sum.inr (Sum.inl j)) =
        (((coneGradMatrix f).map (MvPolynomial.eval x)) *ᵥ (realJ n *ᵥ v)) j := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixBH, of_apply, Sum.elim_inr,
      Sum.elim_inl, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext j; simpa [matrixBH, Matrix.mulVec, dotProduct] using congrFun h (Sum.inl j)
    · ext j; rw [← hmid j]; exact congrFun h (Sum.inr (Sum.inl j))
    · ext a; simpa [matrixBH, Matrix.mulVec, dotProduct] using congrFun h (Sum.inr (Sum.inr a))
  · rintro ⟨h1, h2, h3⟩
    ext r
    cases r with
    | inl j => simpa [matrixBH, Matrix.mulVec, dotProduct] using congrFun h1 j
    | inr r' =>
      cases r' with
      | inl j => rw [hmid j]; exact congrFun h2 j
      | inr a => simpa [matrixBH, Matrix.mulVec, dotProduct] using congrFun h3 a

/-- Bundled data of a smooth constant-rank stratum `M = Y \ YNext` of the Levi-degeneracy locus. -/
structure LeviStratum (n : ℕ) (Q : MvPolynomial (Fin (2 * n)) ℝ) where
  /-- Ambient closed real-algebraic set `Y_l`. -/
  Y : Set (Fin (2 * n) → ℝ)
  /-- Next strictly smaller closed real-algebraic set `Y_{l+1}`. -/
  YNext : Set (Fin (2 * n) → ℝ)
  /-- `Y` is closed. -/
  hY_closed : IsClosed Y
  /-- `YNext ⊆ Y`. -/
  hYNext_sub : YNext ⊆ Y
  /-- Dependent coordinate subset `SDep ⊆ Fin (2 * n)`. -/
  SDep : Finset (Fin (2 * n))
  /-- Global defining polynomials vanishing on all of `Y`. -/
  f : {j : Fin (2 * n) // j ∈ SDep} → MvPolynomial (Fin (2 * n)) ℝ
  /-- Witness polynomial cutting out `YNext = Y ∩ {h = 0}`. -/
  h : MvPolynomial (Fin (2 * n)) ℝ
  /-- Each `f j` vanishes on all of `Y`. -/
  hf_zero : ∀ j, ∀ x ∈ Y, MvPolynomial.eval x (f j) = 0
  /-- `YNext` equals `Y ∩ {eval x h = 0}`. -/
  hYNext_eq : YNext = {x ∈ Y | MvPolynomial.eval x h = 0}
  /-- Local complete intersection on `{eval x h ≠ 0}`. -/
  hCI : ∀ x, MvPolynomial.eval x h ≠ 0 →
    (x ∈ Y ↔ ∀ j, MvPolynomial.eval x (f j) = 0)
  /-- Every point of `Y` lies on the unit sphere `S^{2n-1}`. -/
  hsphere : ∀ x ∈ Y, ∑ i : Fin (2 * n), (x i) ^ 2 = 1
  /-- Off-diagonal `SDep × SDep` Jacobian entries vanish on `M = Y \ YNext`. -/
  hjac_offdiag : ∀ x ∈ Y \ YNext, ∀ j k : {j : Fin (2 * n) // j ∈ SDep},
    j ≠ k → MvPolynomial.eval x (MvPolynomial.pderiv k.val (f j)) = 0
  /-- Diagonal `SDep × SDep` Jacobian entries are nonzero on `M = Y \ YNext`. -/
  hjac_diag : ∀ x ∈ Y \ YNext, ∀ j : {j : Fin (2 * n) // j ∈ SDep},
    MvPolynomial.eval x (MvPolynomial.pderiv j.val (f j)) ≠ 0
  /-- Tangent vectors to `M` (`∇f_j(x) · v = 0`) are automatically orthogonal to `x`. -/
  htang_orth : ∀ x ∈ Y \ YNext, ∀ v : Fin (2 * n) → ℝ,
    (∀ j, ∑ k : Fin (2 * n), MvPolynomial.eval x (MvPolynomial.pderiv k (f j)) * v k = 0) →
    dotProduct x v = 0
  /-- Constant rank `rV` and pivot minor of `matrixBV Q f` on `M`. -/
  rV : ℕ
  /-- Pivot rows of `matrixBV Q f`. -/
  rowsV : Fin rV ↪ ({j : Fin (2 * n) // j ∈ SDep} ⊕ Fin (2 * n))
  /-- Pivot columns of `matrixBV Q f`. -/
  colsV : Fin rV ↪ Fin (2 * n)
  /-- Pivot minor of `matrixBV Q f` is nonzero on `M`. -/
  hV_det_ne : ∀ x ∈ Y \ YNext,
    (((matrixBV Q f).map (MvPolynomial.eval x)).submatrix rowsV colsV).det ≠ 0
  /-- All `(rV + 1) × (rV + 1)` minors of `matrixBV Q f` vanish on `M`. -/
  hV_succ_zero : ∀ x ∈ Y \ YNext,
    ∀ (rows' : Fin (rV + 1) ↪ ({j : Fin (2 * n) // j ∈ SDep} ⊕ Fin (2 * n)))
      (cols' : Fin (rV + 1) ↪ Fin (2 * n)),
      (((matrixBV Q f).map (MvPolynomial.eval x)).submatrix rows' cols').det = 0
  /-- Constant rank `rH` and pivot minor of `matrixBH Q f` on `M`. -/
  rH : ℕ
  /-- Pivot rows of `matrixBH Q f`. -/
  rowsH : Fin rH ↪
    ({j : Fin (2 * n) // j ∈ SDep} ⊕ {j : Fin (2 * n) // j ∈ SDep} ⊕ Fin (2 * n))
  /-- Pivot columns of `matrixBH Q f`. -/
  colsH : Fin rH ↪ Fin (2 * n)
  /-- Pivot minor of `matrixBH Q f` is nonzero on `M`. -/
  hH_det_ne : ∀ x ∈ Y \ YNext,
    (((matrixBH Q f).map (MvPolynomial.eval x)).submatrix rowsH colsH).det ≠ 0
  /-- All `(rH + 1) × (rH + 1)` minors of `matrixBH Q f` vanish on `M`. -/
  hH_succ_zero : ∀ x ∈ Y \ YNext,
    ∀ (rows' : Fin (rH + 1) ↪
        ({j : Fin (2 * n) // j ∈ SDep} ⊕ {j : Fin (2 * n) // j ∈ SDep} ⊕ Fin (2 * n)))
      (cols' : Fin (rH + 1) ↪ Fin (2 * n)),
      (((matrixBH Q f).map (MvPolynomial.eval x)).submatrix rows' cols').det = 0

/-- The sphere polynomial `∑ X_i^2 - 1`. -/
private noncomputable def spherePoly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  (∑ i : Fin N, (MvPolynomial.X i) ^ 2) - 1

/-- Single peeling step for a proper radical ideal `I` containing `spherePoly (2 * n)`. -/
private lemma radical_smooth_peel {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (I : Ideal (MvPolynomial (Fin (2 * n)) ℝ)) (hI_rad : I.IsRadical)
    (hI_top : I ≠ ⊤) (hsph : spherePoly (2 * n) ∈ I) :
    ∃ (I_next : Ideal (MvPolynomial (Fin (2 * n)) ℝ)) (st : LeviStratum n Q),
      I_next.IsRadical ∧ I < I_next ∧
      st.Y = MvPolynomial.zeroLocus ℝ I ∧ st.YNext = MvPolynomial.zeroLocus ℝ I_next := by
  classical
  let R := MvPolynomial (Fin (2 * n)) ℝ
  obtain ⟨P₁, hP₁_min⟩ := Ideal.nonempty_minimalPrimes hI_top
  have hP₁_prime : P₁.IsPrime := hP₁_min.1.1
  have hI_le_P₁ : I ≤ P₁ := hP₁_min.1.2
  have hmin_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let rest : Finset (Ideal R) := (hmin_fin.toFinset).erase P₁
  have hex_g : ∀ P₂ ∈ rest, ∃ g : R, g ∈ P₂ ∧ g ∉ P₁ := by
    intro P₂ hP₂
    have hne : P₂ ≠ P₁ := (Finset.mem_erase.mp hP₂).1
    have hP₂_min : P₂ ∈ I.minimalPrimes :=
      hmin_fin.mem_toFinset.mp (Finset.mem_erase.mp hP₂).2
    have hnot_le : ¬ P₂ ≤ P₁ :=
      fun hle ↦ hne (le_antisymm hle (hP₁_min.2 hP₂_min.1 hle))
    by_contra hno
    exact hnot_le fun x hx ↦ by
      by_contra hx1
      exact hno ⟨x, hx, hx1⟩
  choose g_of hg_in hg_not using hex_g
  let g : R := ∏ P₂ ∈ rest.attach, g_of P₂.val P₂.property
  have hg_not_P₁ : g ∉ P₁ := by
    refine Finset.prod_induction _ (fun x ↦ x ∉ P₁)
      (fun a b ha hb ↦ @Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime a b ha hb)
      (fun h1 ↦ hP₁_prime.ne_top ((Ideal.eq_top_iff_one P₁).mpr h1))
      (fun P₂ _ ↦ hg_not P₂.val P₂.property)
  have hg_mul_in_I : ∀ p ∈ P₁, g * p ∈ I := by
    intro p hp
    have hrad : I.radical = I := hI_rad.radical
    rw [← hrad, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P₂ hP₂
    by_cases hEq : P₂ = P₁
    · exact hEq ▸ P₁.mul_mem_left g hp
    · have hP₂_rest : P₂ ∈ rest :=
        Finset.mem_erase.mpr ⟨hEq, hmin_fin.mem_toFinset.mpr hP₂⟩
      have hg_in_P₂ : g ∈ P₂ := by
        have hsplit : g = g_of P₂ hP₂_rest *
            ∏ P' ∈ rest.attach.erase ⟨P₂, hP₂_rest⟩, g_of P'.val P'.property :=
          (Finset.mul_prod_erase rest.attach (fun x ↦ g_of x.val x.property)
            (Finset.mem_attach _ ⟨P₂, hP₂_rest⟩)).symm
        rw [hsplit]
        exact P₂.mul_mem_right _ (hg_in P₂ hP₂_rest)
      exact P₂.mul_mem_right p hg_in_P₂
  obtain ⟨SDep, f_raw, U, hf_raw_mem, hf_raw_off, hf_raw_diag, hU_not, hU_iso⟩ :=
    @prime_smooth_peel (2 * n) P₁ hP₁_prime
  let f : {j : Fin (2 * n) // j ∈ SDep} → R := fun j ↦ g * f_raw j
  have hf_in_I : ∀ j, f j ∈ I := fun j ↦ hg_mul_in_I (f_raw j) (hf_raw_mem j)
  obtain ⟨rV, rowsV, colsV, hV_not, hV_succ⟩ :=
    @exists_max_minor_not_mem_prime (2 * n) _ P₁ hP₁_prime (matrixBV Q f)
  obtain ⟨rH, rowsH, colsH, hH_not, hH_succ⟩ :=
    @exists_max_minor_not_mem_prime (2 * n) _ P₁ hP₁_prime (matrixBH Q f)
  let μV : R := ((matrixBV Q f).submatrix rowsV colsV).det
  let μH : R := ((matrixBH Q f).submatrix rowsH colsH).det
  let jacProd : R := ∏ j : {j : Fin (2 * n) // j ∈ SDep}, MvPolynomial.pderiv j.val (f_raw j)
  have hjacProd_not : jacProd ∉ P₁ :=
    Finset.prod_induction _ (fun x ↦ x ∉ P₁)
      (fun a b ha hb ↦ @Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime a b ha hb)
      (fun h1 ↦ hP₁_prime.ne_top ((Ideal.eq_top_iff_one P₁).mpr h1))
      (fun j _ ↦ hf_raw_diag j)
  let h : R := g * jacProd * U * μV * μH
  have hh_not_P₁ : h ∉ P₁ :=
    @Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime _ _
      (@Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime _ _
        (@Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime _ _
          (@Ideal.IsPrime.mul_notMem _ _ P₁ hP₁_prime _ _ hg_not_P₁ hjacProd_not)
          hU_not)
        hV_not)
      hH_not
  let I_next : Ideal R := (I ⊔ Ideal.span {h}).radical
  have hI_lt : I < I_next := by
    refine lt_of_le_of_ne (le_trans le_sup_left Ideal.le_radical) fun hEq ↦ ?_
    have hh_in_I : h ∈ I := hEq ▸ Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span rfl))
    exact hh_not_P₁ (hI_le_P₁ hh_in_I)
  have hYNext_eq : MvPolynomial.zeroLocus ℝ I_next =
      {x ∈ MvPolynomial.zeroLocus ℝ I | MvPolynomial.eval x h = 0} := by
    rw [zeroLocus_radical, zeroLocus_sup_span_singleton]
    rfl
  -- Extract individual nonvanishing witnesses from `eval x h ≠ 0`.
  have hfactors : ∀ x, MvPolynomial.eval x h ≠ 0 →
      MvPolynomial.eval x g ≠ 0 ∧
      (∀ j, MvPolynomial.eval x (MvPolynomial.pderiv j.val (f_raw j)) ≠ 0) ∧
      MvPolynomial.eval x U ≠ 0 ∧
      MvPolynomial.eval x μV ≠ 0 ∧
      MvPolynomial.eval x μH ≠ 0 := by
    intro x hxh
    simp only [h, map_mul] at hxh
    have h1 : MvPolynomial.eval x g ≠ 0 := fun h0 ↦ hxh (by simp [h0])
    have h2 : MvPolynomial.eval x jacProd ≠ 0 := fun h0 ↦ hxh (by simp [h0])
    have h3 : MvPolynomial.eval x U ≠ 0 := fun h0 ↦ hxh (by simp [h0])
    have h4 : MvPolynomial.eval x μV ≠ 0 := fun h0 ↦ hxh (by simp [h0])
    have h5 : MvPolynomial.eval x μH ≠ 0 := fun h0 ↦ hxh (by simp [h0])
    refine ⟨h1, fun j hj ↦ h2 ?_, h3, h4, h5⟩
    simp only [jacProd, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  -- Points in `M = zeroLocus ℝ I \ zeroLocus ℝ I_next` lie in `zeroLocus ℝ P₁`.
  have hM_in_P₁ : ∀ x ∈ MvPolynomial.zeroLocus ℝ I \ MvPolynomial.zeroLocus ℝ I_next,
      x ∈ MvPolynomial.zeroLocus ℝ P₁ := by
    rintro x ⟨hxI, hx_not⟩ p hp
    have hxh : MvPolynomial.eval x h ≠ 0 := fun h0 ↦
      hx_not (hYNext_eq.symm ▸ ⟨hxI, h0⟩)
    have hg_ne := (hfactors x hxh).1
    have hgp : MvPolynomial.eval x (g * p) = 0 := hxI (g * p) (hg_mul_in_I p hp)
    rw [map_mul] at hgp
    exact (mul_eq_zero.mp hgp).resolve_left hg_ne
  -- Express `U * spherePoly (2 * n)` as a linear combination of `f_raw` for `htang_orth`.
  have hsph_span : U * spherePoly (2 * n) ∈ Ideal.span (Set.range f_raw) :=
    hU_iso (spherePoly (2 * n)) (hI_le_P₁ hsph)
  rw [Ideal.mem_span_range_iff_exists_fun] at hsph_span
  obtain ⟨c_sph, hc_sph⟩ := hsph_span
  refine ⟨I_next,
    { Y := MvPolynomial.zeroLocus ℝ I
      YNext := MvPolynomial.zeroLocus ℝ I_next
      hY_closed := MvPolynomial.isClosed_zeroLocus (K := ℝ) I
      hYNext_sub := fun x hx ↦ (hYNext_eq ▸ hx).1
      SDep := SDep
      f := f
      h := h
      hf_zero := fun j x hx ↦ hx (f j) (hf_in_I j)
      hYNext_eq := hYNext_eq
      hCI := fun x hxh ↦ by
        obtain ⟨hg_ne, _, hU_ne, _, _⟩ := hfactors x hxh
        constructor
        · intro hxI j; exact hxI (f j) (hf_in_I j)
        · intro hf0 p hpI
          have hp_span := hU_iso p (hI_le_P₁ hpI)
          rw [Ideal.mem_span_range_iff_exists_fun] at hp_span
          obtain ⟨α, hα⟩ := hp_span
          have hraw0 : ∀ j, MvPolynomial.eval x (f_raw j) = 0 := fun j ↦ by
            have := hf0 j
            simp only [f, map_mul] at this
            exact (mul_eq_zero.mp this).resolve_left hg_ne
          have hUp : MvPolynomial.eval x (U * p) = 0 := by
            rw [← hα, map_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [map_mul, hraw0 j, mul_zero]
          rw [map_mul] at hUp
          exact (mul_eq_zero.mp hUp).resolve_left hU_ne
      hsphere := fun x hx ↦ by
        have h0 : MvPolynomial.eval x (spherePoly (2 * n)) = 0 := hx (spherePoly (2 * n)) hsph
        simp only [spherePoly, map_sub, map_sum, map_pow, MvPolynomial.eval_X, map_one] at h0
        linarith
      hjac_offdiag := fun x hx j k hjk ↦ by
        have hraw0 : MvPolynomial.eval x (f_raw j) = 0 := hM_in_P₁ x hx (f_raw j) (hf_raw_mem j)
        dsimp only [f]
        rw [MvPolynomial.pderiv_mul, hf_raw_off j k hjk, map_add, map_mul, map_mul, hraw0,
          map_zero]
        ring
      hjac_diag := fun x hx j ↦ by
        have hxh : MvPolynomial.eval x h ≠ 0 := fun h0 ↦
          hx.2 (hYNext_eq.symm ▸ ⟨hx.1, h0⟩)
        obtain ⟨hg_ne, hder_ne, _, _, _⟩ := hfactors x hxh
        have hraw0 : MvPolynomial.eval x (f_raw j) = 0 := hM_in_P₁ x hx (f_raw j) (hf_raw_mem j)
        have heq : MvPolynomial.eval x (MvPolynomial.pderiv j.val (f j)) =
            MvPolynomial.eval x g * MvPolynomial.eval x (MvPolynomial.pderiv j.val (f_raw j)) := by
          dsimp only [f]
          rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hraw0]
          ring
        rw [heq]
        exact mul_ne_zero hg_ne (hder_ne j)
      htang_orth := fun x hx v hv ↦ by
        have hxh : MvPolynomial.eval x h ≠ 0 := fun h0 ↦
          hx.2 (hYNext_eq.symm ▸ ⟨hx.1, h0⟩)
        obtain ⟨hg_ne, _, hU_ne, _, _⟩ := hfactors x hxh
        have hraw0 : ∀ j, MvPolynomial.eval x (f_raw j) = 0 :=
          fun j ↦ hM_in_P₁ x hx (f_raw j) (hf_raw_mem j)
        have hv_raw : ∀ j, ∑ k : Fin (2 * n),
            MvPolynomial.eval x (MvPolynomial.pderiv k (f_raw j)) * v k = 0 := fun j ↦ by
          have hvj := hv j
          have hmul : ∑ k : Fin (2 * n),
              MvPolynomial.eval x (MvPolynomial.pderiv k (f j)) * v k =
              MvPolynomial.eval x g * ∑ k : Fin (2 * n),
                MvPolynomial.eval x (MvPolynomial.pderiv k (f_raw j)) * v k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [f]
            rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hraw0 j]
            ring
          rw [hmul] at hvj
          exact (mul_eq_zero.mp hvj).resolve_left hg_ne
        have hsph0 : MvPolynomial.eval x (spherePoly (2 * n)) = 0 := hx.1 _ hsph
        have hder_eq : ∑ k : Fin (2 * n),
            MvPolynomial.eval x (MvPolynomial.pderiv k (U * spherePoly (2 * n))) * v k =
            ∑ k : Fin (2 * n), MvPolynomial.eval x
              (MvPolynomial.pderiv k (∑ j, c_sph j * f_raw j)) * v k := by
          rw [hc_sph]
        have hlhs : ∑ k : Fin (2 * n),
            MvPolynomial.eval x (MvPolynomial.pderiv k (U * spherePoly (2 * n))) * v k =
            2 * MvPolynomial.eval x U * dotProduct x v := by
          have hpderiv_sph : ∀ k : Fin (2 * n),
              MvPolynomial.pderiv k (spherePoly (2 * n)) = 2 * MvPolynomial.X k := fun k ↦ by
            simp only [spherePoly, map_sub, map_sum, MvPolynomial.pderiv_one, sub_zero]
            rw [Finset.sum_eq_single k]
            · rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]; ring
            · intro i _ hik
              rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hik]; ring
            · intro hk; exact absurd (Finset.mem_univ k) hk
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MvPolynomial.pderiv_mul, hpderiv_sph, map_add, map_mul, map_mul, map_mul,
            map_ofNat, MvPolynomial.eval_X, hsph0]
          ring
        have hrhs : ∑ k : Fin (2 * n), MvPolynomial.eval x
            (MvPolynomial.pderiv k (∑ j, c_sph j * f_raw j)) * v k = 0 := by
          have h1 : ∀ k : Fin (2 * n),
              MvPolynomial.eval x (MvPolynomial.pderiv k (∑ j, c_sph j * f_raw j)) =
              ∑ j, MvPolynomial.eval x (c_sph j) *
                MvPolynomial.eval x (MvPolynomial.pderiv k (f_raw j)) := fun k ↦ by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hraw0 j]
            ring
          simp_rw [h1, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ by
            rw [← Finset.mul_sum, hv_raw j, mul_zero]
        rw [hlhs, hrhs] at hder_eq
        have h2U : 2 * MvPolynomial.eval x U ≠ 0 := mul_ne_zero two_ne_zero hU_ne
        exact (mul_eq_zero.mp hder_eq).resolve_left h2U
      rV := rV
      rowsV := rowsV
      colsV := colsV
      hV_det_ne := fun x hx ↦ by
        have hxh : MvPolynomial.eval x h ≠ 0 := fun h0 ↦
          hx.2 (hYNext_eq.symm ▸ ⟨hx.1, h0⟩)
        have hμ := (hfactors x hxh).2.2.2.1
        have hmap : (((matrixBV Q f).map (MvPolynomial.eval x)).submatrix rowsV colsV).det =
            MvPolynomial.eval x μV := by
          dsimp only [μV]
          rw [RingHom.map_det]
          rfl
        rw [hmap]
        exact hμ
      hV_succ_zero := fun x hx rows' cols' ↦ by
        have hmap : (((matrixBV Q f).map (MvPolynomial.eval x)).submatrix rows' cols').det =
            MvPolynomial.eval x (((matrixBV Q f).submatrix rows' cols').det) := by
          rw [RingHom.map_det]
          rfl
        rw [hmap]
        exact hM_in_P₁ x hx _ (hV_succ rows' cols')
      rH := rH
      rowsH := rowsH
      colsH := colsH
      hH_det_ne := fun x hx ↦ by
        have hxh : MvPolynomial.eval x h ≠ 0 := fun h0 ↦
          hx.2 (hYNext_eq.symm ▸ ⟨hx.1, h0⟩)
        have hμ := (hfactors x hxh).2.2.2.2
        have hmap : (((matrixBH Q f).map (MvPolynomial.eval x)).submatrix rowsH colsH).det =
            MvPolynomial.eval x μH := by
          dsimp only [μH]
          rw [RingHom.map_det]
          rfl
        rw [hmap]
        exact hμ
      hH_succ_zero := fun x hx rows' cols' ↦ by
        have hmap : (((matrixBH Q f).map (MvPolynomial.eval x)).submatrix rows' cols').det =
            MvPolynomial.eval x (((matrixBH Q f).submatrix rows' cols').det) := by
          rw [RingHom.map_det]
          rfl
        rw [hmap]
        exact hM_in_P₁ x hx _ (hH_succ rows' cols') },
    Ideal.radical_isRadical _, hI_lt, rfl, rfl⟩

/-- Noetherian induction: any radical ideal containing `spherePoly (2 * n)` admits a finite
decreasing stratification into `LeviStratum` pieces terminating at `∅`. -/
private lemma exists_stratification_of_radical {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (I : Ideal (MvPolynomial (Fin (2 * n)) ℝ)) (hI_rad : I.IsRadical)
    (hsph : spherePoly (2 * n) ∈ I) :
    ∃ (L : ℕ) (S : Fin L → LeviStratum n Q) (Y : Fin (L + 1) → Set (Fin (2 * n) → ℝ)),
      Y 0 = MvPolynomial.zeroLocus ℝ I ∧
      Y (Fin.last L) = ∅ ∧
      (∀ l : Fin (L + 1), IsClosed (Y l)) ∧
      (∀ l : Fin L, (S l).Y = Y l.castSucc ∧ (S l).YNext = Y l.succ) := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases htop : I = ⊤
    · refine ⟨0, Fin.elim0, fun _ ↦ ∅, ?_, rfl, fun _ ↦ isClosed_empty, fun l ↦ Fin.elim0 l⟩
      ext x
      rw [mem_empty_iff_false, false_iff]
      intro hx
      have h1 := hx 1 (htop ▸ Submodule.mem_top)
      simp at h1
    · obtain ⟨I_next, st, hnext_rad, hlt, hY0, hY1⟩ := radical_smooth_peel Q I hI_rad htop hsph
      have hsph_next : spherePoly (2 * n) ∈ I_next := hlt.le hsph
      obtain ⟨L', S', Y', hY'0, hY'last, hY'closed, hS'⟩ := ih I_next hlt hnext_rad hsph_next
      refine ⟨L' + 1, Fin.cons st S', Fin.cons (MvPolynomial.zeroLocus ℝ I) Y', ?_, ?_, ?_, ?_⟩
      · simp
      · change Fin.cons (α := fun _ ↦ Set (Fin (2 * n) → ℝ))
          (MvPolynomial.zeroLocus ℝ I) Y' (Fin.last L').succ = ∅
        simpa using hY'last
      · intro l
        refine Fin.cases ?_ (fun l' ↦ ?_) l
        · simpa using MvPolynomial.isClosed_zeroLocus (K := ℝ) I
        · simpa using hY'closed l'
      · intro l
        refine Fin.cases ?_ (fun l' ↦ ?_) l
        · exact ⟨by simpa using hY0, by simpa [hY'0] using hY1⟩
        · exact ⟨by simpa using (hS' l').1, by simpa using (hS' l').2⟩

/-- Main theorem of `NoellStratify`: the real-algebraic Levi-degeneracy locus
`Z₀ = {x ∈ S^{2n-1} | det H_Q(x) = 0}` admits a finite decreasing closed stratification
`Z₀ = Y₀ ⊇ Y₁ ⊇ ⋯ ⊇ Y_L = ∅` whose strata `M_l = Y_l \ Y_{l+1}` have global defining
equations, diagonal nonvanishing Jacobians, and constant-rank pivot minors for `matrixBV`
and `matrixBH`. -/
theorem exists_levi_stratification {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ) :
    ∃ (L : ℕ) (S : Fin L → LeviStratum n Q) (Y : Fin (L + 1) → Set (Fin (2 * n) → ℝ)),
      Y 0 = {x : Fin (2 * n) → ℝ |
        (∑ i : Fin (2 * n), (x i) ^ 2 = 1) ∧
          ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)).det = 0} ∧
      Y (Fin.last L) = ∅ ∧
      (∀ l : Fin (L + 1), IsClosed (Y l)) ∧
      (∀ l : Fin L, (S l).Y = Y l.castSucc ∧ (S l).YNext = Y l.succ) := by
  let I₀ : Ideal (MvPolynomial (Fin (2 * n)) ℝ) :=
    (Ideal.span {spherePoly (2 * n), (leviRealMatrixPoly Q).det}).radical
  have hsph : spherePoly (2 * n) ∈ I₀ :=
    Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨L, S, Y, hY0, hYlast, hYcl, hS⟩ :=
    exists_stratification_of_radical Q I₀ (Ideal.radical_isRadical _) hsph
  refine ⟨L, S, Y, ?_, hYlast, hYcl, hS⟩
  rw [hY0, zeroLocus_radical]
  refine Set.ext fun x ↦ ?_
  rw [MvPolynomial.mem_zeroLocus_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have h1 : MvPolynomial.eval x (spherePoly (2 * n)) = 0 :=
      hx (spherePoly (2 * n)) (Ideal.subset_span (Set.mem_insert _ _))
    have h2 : MvPolynomial.eval x (leviRealMatrixPoly Q).det = 0 :=
      hx (leviRealMatrixPoly Q).det
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp only [spherePoly, map_sub, map_sum, map_pow, MvPolynomial.eval_X, map_one] at h1
    rw [RingHom.map_det] at h2
    exact ⟨by linarith, h2⟩
  · rintro ⟨hs, hd⟩ p hp
    change MvPolynomial.eval x p = 0
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    intro g hg
    rcases hg with rfl | rfl
    · simp only [spherePoly, map_sub, map_sum, map_pow, MvPolynomial.eval_X, map_one]
      linarith
    · rw [RingHom.map_det]
      exact hd

end

end Complex
