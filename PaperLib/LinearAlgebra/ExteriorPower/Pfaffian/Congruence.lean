module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic

/-!
# Characteristic-Free Pfaffians: Low-Degree Formulas, Row Expansion, Congruence, and Block Sums

Building on `PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic`, this module establishes the
structural algebraic identities for `Matrix.pfaffian` over arbitrary commutative rings `R`:

* Explicit low-degree evaluations (`m = 0, 1, 2`), vanishing on positive-size zero matrices,
  scalar homogeneity `Pf(c • A) = c ^ m * Pf(A)`, the first-row Laplace-type expansion recurrence
  `Matrix.pfaffian_succ`, and ring-homomorphism base-change naturality `RingHom.map_pfaffian`.
* Congruence equivariance `Pf(Bᵀ * A * B) = det B * Pf(A)` for alternating matrices `A`
  (`Aᵀ = -A` and `∀ i, A i i = 0`) and its permutation-reindexing specialization
  `Matrix.pfaffian_submatrix_perm_of_isAlt`.
* Order-preserving block-diagonal direct sums `Matrix.blockDiagFin A₁ A₂` on `Fin (n₁ + n₂)`,
  determinant multiplicativity `Matrix.det_blockDiagFin`, and characteristic-free Pfaffian
  multiplicativity `Matrix.pfaffian_blockDiagFin`.

## Main declarations

* `Matrix.pfaffian_zero_dim`, `Matrix.pfaffian_fin_two`, `Matrix.pfaffian_fin_four`,
  `Matrix.pfaffian_zero_succ`, `Matrix.pfaffian_smul`, `Matrix.pfaffian_succ`,
  `RingHom.map_pfaffian`: low-degree formulas, zero-matrix vanishing, scalar homogeneity,
  first-row expansion recurrence, and ring-homomorphism base change.
* `Matrix.transpose_transpose_mul_mul_of_isAlt`, `Matrix.diag_transpose_mul_mul_of_isAlt`,
  `Matrix.pfaffian_transpose_mul_mul`, `Matrix.pfaffian_submatrix_perm_of_isAlt`: congruence
  preservation of the alternating condition and congruence/permutation equivariance of the
  matrix Pfaffian.
* `Matrix.blockDiagFin`, `Matrix.blockDiagFin_def`, `Matrix.blockDiagFin_castAdd_castAdd`,
  `Matrix.blockDiagFin_natAdd_natAdd`, `Matrix.blockDiagFin_castAdd_natAdd`,
  `Matrix.blockDiagFin_natAdd_castAdd`, `Matrix.det_blockDiagFin`, `Matrix.pfaffian_blockDiagFin`:
  block-diagonal direct sums on `Fin` and multiplicativity of `det` and `pfaffian`.
-/

@[expose] public section

/-! ### 1. Low-Degree Formulas, Scalar Homogeneity, Row Expansion, and Base Change -/

namespace Matrix

section BasicProperties

variable {R : Type*} [CommRing R]

private theorem wedge_one_left_apply : ∀ {l : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (α : M [⋀^Fin 1]→ₗ[R] R) (ψ : M [⋀^Fin l]→ₗ[R] R) (v : Fin (l + 1) → M),
    (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 l)) v =
      ∑ j : Fin (l + 1), (-1 : R) ^ (j : ℕ) * (α ![v j] * ψ (v ∘ j.succAbove))
  | 0, _, _, _, α, ψ, v => by
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, AlternatingMap.domDomCongr_apply,
      AlternatingMap.wedge_zero_deg_right_apply]
    congr 1
    · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
    · exact congrArg ψ (Subsingleton.elim _ _)
  | l + 1, _, _, _, α, ψ, v => by
    let w : Fin ((0 + 1) + l) → _ := Fin.tail v ∘ finCongr (Nat.add_comm 1 l)
    have hc := congr($(AlternatingMap.curryLeft_wedge α ψ (v 0)) w)
    simp only [AlternatingMap.curryLeft_apply_apply, add_apply,
      AlternatingMap.domDomCongr_apply, AlternatingMap.wedge_zero_deg_left_apply,
      zero_add, pow_one, neg_one_smul, neg_apply] at hc
    have hlhs : (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 (l + 1))) v =
        AlternatingMap.wedge α ψ (Matrix.vecCons (v 0) w) := by
      rw [AlternatingMap.domDomCongr_apply]
      refine congrArg (AlternatingMap.wedge α ψ) (funext fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Function.comp_apply, Matrix.cons_val_succ, w, Fin.tail]
        exact congrArg v (Fin.ext (by simp))
    rw [hlhs, hc]
    have h0 : α (Matrix.vecCons (v 0) 0) = α ![v 0] :=
      congrArg α (funext fun i ↦ by fin_cases i; rfl)
    have htail : (w ∘ ⇑(finCongr (show 0 + (l + 1) = (0 + 1) + l by omega))) ∘ Fin.natAdd 0 =
        v ∘ (0 : Fin (l + 2)).succAbove := by
      ext i
      simp only [Function.comp_apply, w, Fin.tail, Fin.succAbove_zero]
      exact congrArg v (Fin.ext (by simp))
    have hrec := wedge_one_left_apply α (ψ.curryLeft (v 0)) (Fin.tail v)
    have htail2 : AlternatingMap.wedge α (ψ.curryLeft (v 0)) w =
        (AlternatingMap.wedge α (ψ.curryLeft (v 0))).domDomCongr
          (finCongr (Nat.add_comm 1 l)) (Fin.tail v) :=
      rfl
    rw [h0, htail, htail2, hrec, Fin.sum_univ_succ (f := fun j : Fin (l + 2) ↦
      (-1 : R) ^ (j : ℕ) * (α ![v j] * ψ (v ∘ j.succAbove)))]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : Fin.tail v j = v j.succ := rfl
    have hψ : (ψ.curryLeft (v 0)) (Fin.tail v ∘ j.succAbove) = ψ (v ∘ j.succ.succAbove) := by
      rw [AlternatingMap.curryLeft_apply_apply]
      refine congrArg ψ (funext fun k ↦ ?_)
      cases k using Fin.cases with
      | zero => simp [Matrix.vecCons]
      | succ k =>
        simp only [Matrix.cons_val_succ, Function.comp_apply, Fin.tail]
        exact congrArg v (Fin.succ_succAbove_succ j k).symm
    rw [hvj, hψ]
    ring

/-- The Pfaffian of any `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem pfaffian_zero_dim (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    A.pfaffian = 1 := by
  rw [pfaffian_eq_dividedPow_apply, AlternatingMap.dividedPow_zero, AlternatingMap.unitForm_apply]

/-- For any `2 × 2` matrix `A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R`, `A.pfaffian = A 0 1`. -/
theorem pfaffian_fin_two (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    A.pfaffian = A 0 1 := by
  rw [pfaffian_eq_dividedPow_apply, AlternatingMap.dividedPow_one,
    LinearMap.IsAlt.toAlternatingMap_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    upperAltBilinForm_single_single]
  simp

/-- **Four-by-four Pfaffian formula.** For any `4 × 4` matrix
`A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R`,
`A.pfaffian = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2`. -/
theorem pfaffian_fin_four (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) :
    A.pfaffian = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [pfaffian_eq_dividedPow_apply]
  let e := ⇑(Pi.basisFun R (Fin (2 * 2)))
  have he : e = ![e 0, e 1, e 2, e 3] := by
    ext i
    fin_cases i <;> rfl
  change AlternatingMap.dividedPow A.isAlt_upperAltBilinForm.toAlternatingMap 2 e = _
  rw [he, AlternatingMap.dividedPow_two_apply]
  simp only [LinearMap.IsAlt.toAlternatingMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    e, Pi.basisFun_apply, upperAltBilinForm_single_single]
  simp

/-- For `m ≥ 1`, the Pfaffian of the `2m × 2m` zero matrix vanishes. -/
@[simp, grind =]
theorem pfaffian_zero_succ (m : ℕ) :
    (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R).pfaffian = 0 := by
  rw [pfaffian_eq_dividedPow_apply]
  let Z : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := 0
  have h0 : Z.isAlt_upperAltBilinForm.toAlternatingMap = 0 := by
    ext v
    simp [Z, LinearMap.IsAlt.toAlternatingMap_apply]
  change AlternatingMap.dividedPow Z.isAlt_upperAltBilinForm.toAlternatingMap (m + 1) _ = 0
  rw [h0, AlternatingMap.dividedPow_zero_form_succ, zero_apply]

/-- **Scalar homogeneity of the Pfaffian.** Scaling a `2m × 2m` matrix `A` by `c : R` scales its
Pfaffian by `c ^ m`. -/
@[simp, grind =]
theorem pfaffian_smul {m : ℕ} (c : R) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (c • A).pfaffian = c ^ m * A.pfaffian := by
  rw [pfaffian_eq_dividedPow_apply, pfaffian_eq_dividedPow_apply]
  have hsmul : (c • A).isAlt_upperAltBilinForm.toAlternatingMap =
      c • A.isAlt_upperAltBilinForm.toAlternatingMap := by
    ext v
    simp [LinearMap.IsAlt.toAlternatingMap_apply]
  rw [hsmul, AlternatingMap.dividedPow_smul, smul_apply, smul_eq_mul]

/-- **First-row Laplace-type expansion recurrence for the Pfaffian.** For any `m : ℕ` and
`A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R`, expanding along row `0` expresses
`A.pfaffian` as the alternating sum over `j : Fin (2 * m + 1)` of `(-1)^j * A 0 j.succ` times the
Pfaffian of the `2m × 2m` principal submatrix deleting rows and columns `0` and `j.succ`. -/
theorem pfaffian_succ (m : ℕ) (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) :
    A.pfaffian =
      ∑ j : Fin (2 * m + 1),
        (-1 : R) ^ (j : ℕ) * A 0 j.succ *
          (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian := by
  rw [pfaffian_eq_dividedPow_apply]
  let ω := A.isAlt_upperAltBilinForm.toAlternatingMap
  let e := ⇑(Pi.basisFun R (Fin (2 * (m + 1))))
  have he : e = Matrix.vecCons (e 0) (Fin.tail e) := (Fin.cons_self_tail e).symm
  change AlternatingMap.dividedPow ω (m + 1) e = _
  rw [he, ← AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_dividedPow_succ,
    wedge_one_left_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhead : (ω.curryLeft (e 0)) ![Fin.tail e j] = A 0 j.succ := by
    rw [AlternatingMap.curryLeft_apply_apply]
    have hpair : Matrix.vecCons (e 0) ![Fin.tail e j] = ![e 0, e j.succ] := by
      ext k
      fin_cases k <;> rfl
    rw [hpair, LinearMap.IsAlt.toAlternatingMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e, Pi.basisFun_apply,
      upperAltBilinForm_single_single, Fin.succ_pos, ↓reduceIte]
  let emb : (Fin (2 * m) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
    LinearMap.pi fun r ↦
      ∑ k : Fin (2 * m), if Fin.succ (j.succAbove k) = r then LinearMap.proj k else 0
  have hemb_single (k : Fin (2 * m)) :
      emb (Pi.single k 1) = e (Fin.succ (j.succAbove k)) := by
    ext r
    simp only [emb, LinearMap.pi_apply, LinearMap.sum_apply, e, Pi.basisFun_apply]
    rw [Finset.sum_eq_single k]
    · split_ifs with hkr
      · subst hkr; simp
      · rw [LinearMap.zero_apply, Pi.single_eq_of_ne' hkr]
    · intro l _ hlk
      split_ifs with hlr
      · simp [Pi.single_eq_of_ne hlk]
      · rfl
    · simp
  let A_sub := A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)
  have hbilin : A.upperAltBilinForm.compl₁₂ emb emb = A_sub.upperAltBilinForm := by
    apply LinearMap.BilinForm.toMatrix'.injective
    ext k l
    simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.compl₁₂_apply, hemb_single, e,
      Pi.basisFun_apply, upperAltBilinForm_single_single, A_sub, submatrix_apply,
      Function.comp_apply, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]
  have hpull : ω.compLinearMap emb = A_sub.isAlt_upperAltBilinForm.toAlternatingMap := by
    ext u
    simp only [AlternatingMap.compLinearMap_apply, LinearMap.IsAlt.toAlternatingMap_apply, ω]
    exact congr($hbilin (u 0) (u 1))
  have htuple : (Fin.tail e ∘ j.succAbove) = fun k ↦ emb (Pi.basisFun R (Fin (2 * m)) k) := by
    ext k r
    simpa [Fin.tail, Pi.basisFun_apply] using congrFun (hemb_single k).symm r
  have hsub_pf : AlternatingMap.dividedPow ω m (Fin.tail e ∘ j.succAbove) = A_sub.pfaffian := by
    rw [htuple, ← AlternatingMap.compLinearMap_apply, AlternatingMap.dividedPow_compLinearMap,
      hpull, ← pfaffian_eq_dividedPow_apply]
  rw [hhead, hsub_pf, mul_assoc]

end BasicProperties

end Matrix

namespace RingHom

/-- **Base-change naturality of the Pfaffian.** Every ring homomorphism `φ : R →+* S` between
commutative rings commutes with `Matrix.pfaffian`: `φ A.pfaffian = (A.map φ).pfaffian`. -/
theorem map_pfaffian {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    φ A.pfaffian = (A.map φ).pfaffian := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Matrix.pfaffian_succ, Matrix.pfaffian_succ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub :
        (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).map φ =
          (A.map φ).submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) := by
      ext r s
      rfl
    rw [map_mul, map_mul, map_pow, map_neg, map_one, ih, hsub, Matrix.map_apply]

end RingHom

/-! ### 2. Congruence Equivariance and Block-Diagonal Multiplicativity -/

namespace Matrix

section CongruenceAndBlockDiag

variable {R : Type*} [CommRing R]

/-- Congruence of an alternating matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`) by any matrix `B`
remains skew-symmetric: `(Bᵀ * A * B)ᵀ = -(Bᵀ * A * B)`. -/
theorem transpose_transpose_mul_mul_of_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Aᵀ = -A) (B : Matrix (Fin n) (Fin n) R) :
    (Bᵀ * A * B)ᵀ = -(Bᵀ * A * B) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hA]
  simp [Matrix.mul_assoc]

/-- Congruence of an alternating matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`) by any matrix `B`
preserves the zero-diagonal condition in every characteristic. -/
theorem diag_transpose_mul_mul_of_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) (B : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (Bᵀ * A * B) i i = 0 := by
  have hbilin := congr($(Matrix.toBilin'_comp A B B) (Pi.single i 1) (Pi.single i 1))
  rw [Matrix.toBilin'_single] at hbilin
  rw [← hbilin]
  exact isAlt_toBilin'_of_isAlt hA hd (Matrix.toLin' B (Pi.single i 1))

/-- **Congruence equivariance of the matrix Pfaffian.** For every alternating `2m × 2m` matrix `A`
(`Aᵀ = -A` and `∀ i, A i i = 0`) and every `2m × 2m` matrix `B`,
`(Bᵀ * A * B).pfaffian = B.det * A.pfaffian`. -/
theorem pfaffian_transpose_mul_mul {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (Bᵀ * A * B).pfaffian = B.det * A.pfaffian := by
  have hBAB_tr := transpose_transpose_mul_mul_of_isAlt hA B
  have hBAB_diag := diag_transpose_mul_mul_of_isAlt hA hd B
  rw [pfaffian_eq_of_isAlt hBAB_tr hBAB_diag, pfaffian_eq_of_isAlt hA hd]
  have hcomp : Matrix.toBilin' (Bᵀ * A * B) =
      (Matrix.toBilin' A).compl₁₂ B.mulVecLin B.mulVecLin :=
    (Matrix.toBilin'_comp A B B).symm
  rw [LinearMap.IsAlt.pfaffian_congr (isAlt_toBilin'_of_isAlt hBAB_tr hBAB_diag)
      ((isAlt_toBilin'_of_isAlt hA hd).comp B.mulVecLin) hcomp
      (Pi.basisFun R (Fin (2 * m))),
    LinearMap.IsAlt.pfaffian_comp, Matrix.det_mulVecLin]

/-- Reindexing a `2m × 2m` matrix along a permutation `σ : Equiv.Perm (Fin (2 * m))` multiplies
the Pfaffian of an alternating matrix by `Equiv.Perm.sign σ`. -/
theorem pfaffian_submatrix_perm_of_isAlt {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) (σ : Equiv.Perm (Fin (2 * m))) :
    (A.submatrix σ σ).pfaffian = (Equiv.Perm.sign σ : ℤ) * A.pfaffian := by
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix id σ
  have hcong : Pᵀ * A * P = A.submatrix σ σ := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hdet : P.det = (Equiv.Perm.sign σ : ℤ) := by
    simpa [P] using Matrix.det_permute' σ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
  rw [← hcong, pfaffian_transpose_mul_mul hA hd P, hdet]

/-- The block-diagonal direct sum `A₁ ⊕ A₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) S` of two
square matrices `A₁` and `A₂` along the order-preserving concatenation `finSumFinEquiv`. -/
def blockDiagFin {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) S :=
  (Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `Matrix.blockDiagFin` via `Matrix.fromBlocks` and `finSumFinEquiv`. -/
theorem blockDiagFin_def {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S) :
    blockDiagFin A₁ A₂ =
      (Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

/-- Upper-left block entry of `Matrix.blockDiagFin A₁ A₂`: evaluating at
`(Fin.castAdd n₂ i, Fin.castAdd n₂ j)` recovers `A₁ i j`. -/
@[simp, grind =]
theorem blockDiagFin_castAdd_castAdd {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S) (i j : Fin n₁) :
    blockDiagFin A₁ A₂ (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = A₁ i j := by
  simp [blockDiagFin]

/-- Lower-right block entry of `Matrix.blockDiagFin A₁ A₂`: evaluating at
`(Fin.natAdd n₁ i, Fin.natAdd n₁ j)` recovers `A₂ i j`. -/
@[simp, grind =]
theorem blockDiagFin_natAdd_natAdd {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S) (i j : Fin n₂) :
    blockDiagFin A₁ A₂ (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = A₂ i j := by
  simp [blockDiagFin]

/-- Upper-right off-diagonal block entry of `Matrix.blockDiagFin A₁ A₂`, which is `0`. -/
@[simp, grind =]
theorem blockDiagFin_castAdd_natAdd {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S)
    (i : Fin n₁) (j : Fin n₂) :
    blockDiagFin A₁ A₂ (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagFin]

/-- Lower-left off-diagonal block entry of `Matrix.blockDiagFin A₁ A₂`, which is `0`. -/
@[simp, grind =]
theorem blockDiagFin_natAdd_castAdd {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S)
    (i : Fin n₂) (j : Fin n₁) :
    blockDiagFin A₁ A₂ (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagFin]

private theorem blockDiagFin_apply_val {S : Type*} [Zero S] {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) S) (A₂ : Matrix (Fin n₂) (Fin n₂) S)
    (i j : Fin (n₁ + n₂)) :
    blockDiagFin A₁ A₂ i j =
      if hi : (i : ℕ) < n₁ then
        if hj : (j : ℕ) < n₁ then A₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < n₁ then 0 else A₂ ⟨i - n₁, by omega⟩ ⟨j - n₁, by omega⟩ := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  change (fromBlocks A₁ 0 0 A₂) (finSumFinEquiv.symm (finSumFinEquiv x))
    (finSumFinEquiv.symm (finSumFinEquiv y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · simp [a.isLt, b.isLt]
  · simp [a.isLt]
  · simp [b.isLt]
  · simp

/-- Determinant multiplicativity for `Matrix.blockDiagFin`:
`(Matrix.blockDiagFin A₁ A₂).det = A₁.det * A₂.det`. -/
@[simp]
theorem det_blockDiagFin {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (blockDiagFin A₁ A₂).det = A₁.det * A₂.det := by
  change ((Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv).det = _
  rw [det_reindex_self, det_fromBlocks_zero₂₁]

private theorem pfaffian_congr_deg {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (A : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    (A.submatrix (finCongr (congrArg (2 * ·) h)) (finCongr (congrArg (2 * ·) h))).pfaffian =
      A.pfaffian := by
  subst h
  rfl

/-- **Block-diagonal multiplicativity of the Pfaffian.** For all `p, q : ℕ` and matrices
`A₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R` and `A₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) R`, the
block-diagonal matrix `blockDiagFin A₁ A₂` (reindexed along `finCongr (Nat.mul_add 2 p q)`)
has Pfaffian `A₁.pfaffian * A₂.pfaffian`. -/
theorem pfaffian_blockDiagFin {p q : ℕ}
    (A₁ : Matrix (Fin (2 * p)) (Fin (2 * p)) R) (A₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) R) :
    ((blockDiagFin A₁ A₂).submatrix
      (finCongr (Nat.mul_add 2 p q)) (finCongr (Nat.mul_add 2 p q))).pfaffian =
      A₁.pfaffian * A₂.pfaffian := by
  induction p with
  | zero =>
    rw [pfaffian_zero_dim, one_mul]
    have hmat :
        (blockDiagFin A₁ A₂).submatrix
          (finCongr (Nat.mul_add 2 0 q)) (finCongr (Nat.mul_add 2 0 q)) =
        A₂.submatrix (finCongr (congrArg (2 * ·) (Nat.zero_add q)))
          (finCongr (congrArg (2 * ·) (Nat.zero_add q))) := by
      ext i j
      simp only [submatrix_apply, finCongr_apply, blockDiagFin_apply_val, Nat.mul_zero,
        Nat.not_lt_zero, ↓reduceDIte, Fin.val_cast, Nat.sub_zero]
      rfl
    rw [hmat, pfaffian_congr_deg (Nat.zero_add q) A₂]
  | succ p ih =>
    let M : Matrix (Fin (2 * (p + q + 1))) (Fin (2 * (p + q + 1))) R :=
      (blockDiagFin A₁ A₂).submatrix
        (finCongr (show 2 * (p + q + 1) = 2 * (p + 1) + 2 * q by omega))
        (finCongr (show 2 * (p + q + 1) = 2 * (p + 1) + 2 * q by omega))
    have hM_congr :
        (blockDiagFin A₁ A₂).submatrix
          (finCongr (Nat.mul_add 2 (p + 1) q)) (finCongr (Nat.mul_add 2 (p + 1) q)) =
        M.submatrix
          (finCongr (congrArg (2 * ·) (Nat.succ_add p q)))
          (finCongr (congrArg (2 * ·) (Nat.succ_add p q))) := by
      ext i j
      simp [M]
    rw [hM_congr, pfaffian_congr_deg (Nat.succ_add p q) M, pfaffian_succ (p + q) M,
      pfaffian_succ p A₁, Finset.sum_mul]
    have heq : (2 * p + 1) + 2 * q = 2 * (p + q) + 1 := by omega
    let e := finSumFinEquiv.trans (finCongr heq)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hzero : ∑ l : Fin (2 * q),
        (-1 : R) ^ (e (.inr l) : ℕ) * M 0 (e (.inr l)).succ *
          (M.submatrix (Fin.succ ∘ (e (.inr l)).succAbove)
            (Fin.succ ∘ (e (.inr l)).succAbove)).pfaffian = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hM0 : M 0 (e (.inr l)).succ = 0 := by
        simp only [M, submatrix_apply, finCongr_apply, blockDiagFin_apply_val, Fin.val_cast,
          Fin.val_zero, Fin.val_succ, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
          Fin.val_natAdd]
        have h0 : (0 : ℕ) < 2 * (p + 1) := by omega
        have hl : ¬ ((2 * p + 1 + (l : ℕ)) + 1 < 2 * (p + 1)) := by omega
        simp [h0, hl]
      rw [hM0, mul_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hek_val : (e (.inl k) : ℕ) = (k : ℕ) := by simp [e]
    have hM0k : M 0 (e (.inl k)).succ = A₁ 0 k.succ := by
      simp only [M, submatrix_apply, finCongr_apply, blockDiagFin_apply_val, Fin.val_cast,
        Fin.val_zero, Fin.val_succ, hek_val]
      have h0 : (0 : ℕ) < 2 * (p + 1) := by omega
      have hk : (k : ℕ) + 1 < 2 * (p + 1) := by have := k.isLt; omega
      simp only [h0, ↓reduceDIte, hk]
      rfl
    have hsub_eq :
        M.submatrix (Fin.succ ∘ (e (.inl k)).succAbove) (Fin.succ ∘ (e (.inl k)).succAbove) =
          (blockDiagFin (A₁.submatrix (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove))
            A₂).submatrix
              (finCongr (Nat.mul_add 2 p q)) (finCongr (Nat.mul_add 2 p q)) := by
      have hidx (r : Fin (2 * (p + q))) :
          ((Fin.succ ((e (.inl k)).succAbove r) : Fin (2 * (p + q + 1))) : ℕ) =
            if hr : (r : ℕ) < 2 * p then (Fin.succ (k.succAbove ⟨r, hr⟩) : ℕ)
            else (r : ℕ) + 2 := by
        split_ifs with hr
        · by_cases hrk : (r : ℕ) < (k : ℕ)
          · have h1 : r.castSucc < e (.inl k) := by rw [Fin.lt_def, hek_val]; exact hrk
            have h2 : (⟨r, hr⟩ : Fin (2 * p)).castSucc < k := by rw [Fin.lt_def]; exact hrk
            simp [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
          · have h1 : e (.inl k) ≤ r.castSucc := by
              rw [Fin.le_def, hek_val, Fin.val_castSucc]; omega
            have h2 : k ≤ (⟨r, hr⟩ : Fin (2 * p)).castSucc := by
              rw [Fin.le_def, Fin.val_castSucc]; dsimp; omega
            simp [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
        · have h1 : e (.inl k) ≤ r.castSucc := by
            rw [Fin.le_def, hek_val, Fin.val_castSucc]
            have := k.isLt
            omega
          simp [Fin.succAbove_of_le_castSucc _ _ h1]
      ext r s
      simp only [M, submatrix_apply, Function.comp_apply, finCongr_apply, blockDiagFin_apply_val,
        Fin.val_cast, hidx]
      by_cases hr : (r : ℕ) < 2 * p <;> by_cases hs : (s : ℕ) < 2 * p
      · have hr' : (k.succAbove ⟨r, hr⟩ : ℕ) + 1 < 2 * (p + 1) :=
          (Fin.succ (k.succAbove ⟨r, hr⟩)).isLt
        have hs' : (k.succAbove ⟨s, hs⟩ : ℕ) + 1 < 2 * (p + 1) :=
          (Fin.succ (k.succAbove ⟨s, hs⟩)).isLt
        simp only [hr, ↓reduceDIte, hs, Fin.val_succ, hr', hs']
        rfl
      · have hr' : (k.succAbove ⟨r, hr⟩ : ℕ) + 1 < 2 * (p + 1) :=
          (Fin.succ (k.succAbove ⟨r, hr⟩)).isLt
        have hs' : ¬ ((s : ℕ) + 2 < 2 * (p + 1)) := by omega
        simp [hr, hs, Fin.val_succ, hr', hs']
      · have hr' : ¬ ((r : ℕ) + 2 < 2 * (p + 1)) := by omega
        have hs' : (k.succAbove ⟨s, hs⟩ : ℕ) + 1 < 2 * (p + 1) :=
          (Fin.succ (k.succAbove ⟨s, hs⟩)).isLt
        simp [hr, hs, Fin.val_succ, hr', hs']
      · have hr' : ¬ ((r : ℕ) + 2 < 2 * (p + 1)) := by omega
        have hs' : ¬ ((s : ℕ) + 2 < 2 * (p + 1)) := by omega
        simp only [hr, ↓reduceDIte, hs, hr', hs']
        congr 1 <;> ext <;> dsimp <;> omega
    rw [hek_val, hM0k, hsub_eq, ih]
    ring

end CongruenceAndBlockDiag

end Matrix
