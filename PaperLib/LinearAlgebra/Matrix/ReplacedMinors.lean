module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance

/-!
# Replaced-Column Minors, Plücker Identities, and Bordered-Minor Criteria

For a `κ × n` matrix `M` (`κ ≤ n`) over a commutative ring or field, this module develops the
calculus of `κ × κ` column minors obtained by replacing one or two columns of the leading `κ × κ`
block (built on `Matrix.pluckerMinor`), together with Laplace null-vector minor elimination, the
two-column Sylvester–Plücker determinant identity, Cramer parametrization of the right kernel
`M *ᵥ v = 0`, and the Kronecker–Rouché–Capelli `(κ + 1) × (κ + 1)` bordered-minor characterization
of membership in the row space `{Mᵀ *ᵥ ρ | ρ : Fin κ → K}`.

## Main declarations

- **Trailing index embeddings and replaced `κ × κ` column minors**:
  `Matrix.indIdx`, `Matrix.val_indIdx`, `Matrix.indIdx_injective`, `Matrix.castLE_ne_indIdx`,
  `Matrix.sum_fin_eq_sum_castLE_add_ind`, `Matrix.leadMinor`, `Matrix.replaceOneMinor`,
  `Matrix.replaceTwoMinor`.
- **Alternation and Laplace null-vector minor elimination**:
  `Matrix.replaceTwoMinor_swap_cols`, `Matrix.replaceTwoMinor_swap_pos`,
  `Matrix.replaceTwoMinor_self_col`, `Matrix.replaceOneMinor_lead`,
  `Matrix.sum_mul_pluckerMinor_update_eq_zero`, `Matrix.sum_mul_pluckerMinor_eq_zero`,
  `Matrix.leadMinor_mul_apply_castLE_eq_neg_sum`.
- **Two-column Sylvester–Plücker identity and Cramer kernel parametrization**:
  `Matrix.plucker_replaceTwoMinor`, `Matrix.exists_mulVec_eq_zero_of_leadMinor_ne_zero`.
- **Bordered `(κ + 1) × (κ + 1)` minors and row-space membership**:
  `Matrix.borderedMatrix`, `Matrix.borderedMatrix_det_eq_sub`,
  `Matrix.cramerRowMultiplier`, `Matrix.sum_cramerRowMultiplier_castLE`,
  `Matrix.mulVec_transpose_eq_iff_borderedMatrix_det_eq_zero`.

## References

* Federico Talamucci, *On the commutation of variation and differentiation in nonholonomic
  Systems: A Chetaev-based approach*, arXiv:2602.03869 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Finset

section IndexSplits

variable {κ n : ℕ}

/-- Embedding of the trailing `n - κ` column indices `(κ, …, n - 1)` into `Fin n` when `κ ≤ n`. -/
def indIdx (hκ : κ ≤ n) (j : Fin (n - κ)) : Fin n :=
  Fin.cast (Nat.add_sub_of_le hκ) (Fin.natAdd κ j)

/-- Definitional formula for `Matrix.indIdx`. -/
theorem indIdx_def (hκ : κ ≤ n) :
    indIdx hκ = fun j ↦ Fin.cast (Nat.add_sub_of_le hκ) (Fin.natAdd κ j) := by rfl

/-- Coordinate evaluation of `Matrix.indIdx`. -/
theorem indIdx_apply (hκ : κ ≤ n) (j : Fin (n - κ)) :
    indIdx hκ j = Fin.cast (Nat.add_sub_of_le hκ) (Fin.natAdd κ j) := by rfl

/-- Underlying natural-number value of `Matrix.indIdx`. -/
@[simp, grind =]
theorem val_indIdx (hκ : κ ≤ n) (j : Fin (n - κ)) : (indIdx hκ j).val = κ + j.val := by rfl

/-- Injectivity of `Matrix.indIdx`. -/
theorem indIdx_injective (hκ : κ ≤ n) : Function.Injective (indIdx hκ) :=
  fun i j hij ↦ Fin.ext (Nat.add_left_cancel (show κ + i.val = κ + j.val from congrArg Fin.val hij))

/-- Disjointness of leading (`Fin.castLE hκ`) and trailing (`Matrix.indIdx hκ`) column indices. -/
theorem castLE_ne_indIdx (hκ : κ ≤ n) (r : Fin κ) (j : Fin (n - κ)) :
    Fin.castLE hκ r ≠ indIdx hκ j := by
  intro h; have hval : r.val = κ + j.val := by simpa using congrArg Fin.val h
  omega

/-- Decomposition of a sum over `Fin n` into leading (`Fin κ`) and trailing (`Fin (n - κ)`)
parts. -/
theorem sum_fin_eq_sum_castLE_add_ind {M₀ : Type*} [AddCommMonoid M₀] (hκ : κ ≤ n)
    (f : Fin n → M₀) :
    ∑ i : Fin n, f i =
      (∑ r : Fin κ, f (Fin.castLE hκ r)) + ∑ j : Fin (n - κ), f (indIdx hκ j) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hκ)) f, Fin.sum_univ_add]; rfl

end IndexSplits

section PlainMatrixDefs

variable {R : Type*} {κ n : ℕ}

private theorem submatrix_updateCol
    (M : Matrix (Fin κ) (Fin n) R) (idx : Fin κ → Fin n) (r : Fin κ) (k : Fin n) :
    (M.submatrix id idx).updateCol r (fun ν ↦ M ν k) =
      M.submatrix id (Function.update idx r k) := by
  ext ν p
  rcases eq_or_ne p r with rfl | hpr
  · simp
  · simp [hpr]

/-- `(κ + 1) × (κ + 1)` bordered matrix formed by the leading `κ` columns and `(κ + i)`-th column
of `M` transposed, augmented by the target column `β` at `Fin.castLE hκ` and `indIdx hκ i`. -/
def borderedMatrix (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (β : Fin n → R) (i : Fin (n - κ)) : Matrix (Fin (κ + 1)) (Fin (κ + 1)) R :=
  Matrix.of fun p q ↦
    Fin.lastCases
      (Fin.lastCases (β (indIdx hκ i)) (fun μ ↦ M μ (indIdx hκ i)) q)
      (fun r ↦ Fin.lastCases (β (Fin.castLE hκ r)) (fun μ ↦ M μ (Fin.castLE hκ r)) q)
      p

/-- Definitional formula for `Matrix.borderedMatrix`. -/
theorem borderedMatrix_def (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (β : Fin n → R) (i : Fin (n - κ)) :
    M.borderedMatrix hκ β i = Matrix.of fun p q ↦
      Fin.lastCases
        (Fin.lastCases (β (indIdx hκ i)) (fun μ ↦ M μ (indIdx hκ i)) q)
        (fun r ↦ Fin.lastCases (β (Fin.castLE hκ r)) (fun μ ↦ M μ (Fin.castLE hκ r)) q)
        p := by
  rfl

/-- Entrywise evaluation of `Matrix.borderedMatrix`. -/
theorem borderedMatrix_apply (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (β : Fin n → R) (i : Fin (n - κ)) (p q : Fin (κ + 1)) :
    M.borderedMatrix hκ β i p q =
      Fin.lastCases
        (Fin.lastCases (β (indIdx hκ i)) (fun μ ↦ M μ (indIdx hκ i)) q)
        (fun r ↦ Fin.lastCases (β (Fin.castLE hκ r)) (fun μ ↦ M μ (Fin.castLE hκ r)) q)
        p := by
  rfl

end PlainMatrixDefs

section GeneralPluckerElim

/-- Laplace null-vector minor elimination at slot `r`: if `M *ᵥ v = 0`, then
`∑ h : ν, v h * M.pluckerMinor (Function.update tail r h) = 0`. -/
theorem sum_mul_pluckerMinor_update_eq_zero
    {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] {R : Type*} [CommRing R]
    (M : Matrix κ ν R) (v : ν → R) (hv : M *ᵥ v = 0)
    (r : κ) (tail : κ → ν) :
    ∑ h : ν, v h * M.pluckerMinor (Function.update tail r h) = 0 := by
  let N : κ → κ → R := fun q i ↦ M i (tail q)
  have hterm : ∀ h : ν, v h * M.pluckerMinor (Function.update tail r h) =
      Matrix.detRowAlternating (Function.update N r (v h • Mᵀ h)) := fun h ↦ by
    rw [pluckerMinor_def, pluckerSubmatrix_def, ← Matrix.det_transpose,
      show (M.submatrix id (Function.update tail r h))ᵀ =
          Matrix.of (Function.update N r (Mᵀ h)) from by
        ext q i
        rcases eq_or_ne q r with rfl | hqr
        · simp
        · simp [N, hqr]]
    change v h • Matrix.detRowAlternating (Function.update N r (Mᵀ h)) = _
    rw [← AlternatingMap.map_update_smul]
  simp_rw [hterm]
  rw [← AlternatingMap.map_update_sum, show (∑ h : ν, v h • Mᵀ h) = 0 from
    funext fun i ↦ by simpa [mulVec, dotProduct, mul_comm] using congrFun hv i,
    AlternatingMap.map_update_zero]

end GeneralPluckerElim

section CommRingMinors

variable {R : Type*} [CommRing R] {κ n : ℕ}

/-- Leading `κ × κ` minor `D(M)` on columns `0, …, κ - 1`. -/
def leadMinor (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) : R :=
  M.pluckerMinor (Fin.castLE hκ)

/-- Definitional formula for `Matrix.leadMinor`. -/
theorem leadMinor_def (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) :
    M.leadMinor hκ = M.pluckerMinor (Fin.castLE hκ) := by
  rfl

/-- Evaluation of `Matrix.leadMinor`. -/
theorem leadMinor_apply (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) :
    M.leadMinor hκ = M.pluckerMinor (Fin.castLE hκ) := by
  rfl

/-- Single-column-replaced minor `D_r(ℓ)(M)` obtained by replacing column `r` of `Fin.castLE hκ`
with column `ℓ`. -/
def replaceOneMinor (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) (r : Fin κ) (ℓ : Fin n) : R :=
  M.pluckerMinor (Function.update (Fin.castLE hκ) r ℓ)

/-- Definitional formula for `Matrix.replaceOneMinor`. -/
theorem replaceOneMinor_def (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) (r : Fin κ) :
    M.replaceOneMinor hκ r = fun ℓ ↦ M.pluckerMinor (Function.update (Fin.castLE hκ) r ℓ) := by
  rfl

/-- Evaluation of `Matrix.replaceOneMinor`. -/
theorem replaceOneMinor_apply (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (r : Fin κ) (ℓ : Fin n) :
    M.replaceOneMinor hκ r ℓ = M.pluckerMinor (Function.update (Fin.castLE hκ) r ℓ) := by
  rfl

/-- Two-column-replaced minor `D_{r, s}(ℓ, m)(M)` obtained by replacing columns `r` and `s` of
`Fin.castLE hκ` with `ℓ` and `m`. -/
def replaceTwoMinor (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (r s : Fin κ) (ℓ m : Fin n) : R :=
  M.pluckerMinor (Function.update (Function.update (Fin.castLE hκ) r ℓ) s m)

/-- Definitional formula for `Matrix.replaceTwoMinor`. -/
theorem replaceTwoMinor_def (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (r s : Fin κ) (ℓ : Fin n) :
    M.replaceTwoMinor hκ r s ℓ =
      fun m ↦ M.pluckerMinor (Function.update (Function.update (Fin.castLE hκ) r ℓ) s m) := by
  rfl

/-- Evaluation of `Matrix.replaceTwoMinor`. -/
theorem replaceTwoMinor_apply (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (r s : Fin κ) (ℓ m : Fin n) :
    M.replaceTwoMinor hκ r s ℓ m =
      M.pluckerMinor (Function.update (Function.update (Fin.castLE hκ) r ℓ) s m) := by
  rfl

/-- Swapping the two replacement columns `ℓ` and `m` negates `Matrix.replaceTwoMinor` when
`r ≠ s`. -/
theorem replaceTwoMinor_swap_cols (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    {r s : Fin κ} (hrs : r ≠ s) (ℓ m : Fin n) :
    M.replaceTwoMinor hκ r s m ℓ = -M.replaceTwoMinor hκ r s ℓ m := by
  rw [replaceTwoMinor_apply, replaceTwoMinor_apply]
  set idx := Function.update (Function.update (Fin.castLE hκ) r ℓ) s m
  rw [show Function.update (Function.update (Fin.castLE hκ) r m) s ℓ =
        idx ∘ Equiv.swap r s from by
      ext q
      rcases eq_or_ne q s with rfl | hqs
      · simp [idx, hrs, Equiv.swap_apply_right]
      · rcases eq_or_ne q r with rfl | hqr
        · simp [idx, hrs, Equiv.swap_apply_left]
        · simp [idx, hqs, hqr, Equiv.swap_apply_of_ne_of_ne],
    M.pluckerMinor_comp_perm, Equiv.Perm.sign_swap hrs]
  simp

/-- Swapping the two replacement positions `r` and `s` negates `Matrix.replaceTwoMinor` when
`r ≠ s`. -/
theorem replaceTwoMinor_swap_pos (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    {r s : Fin κ} (hrs : r ≠ s) (ℓ m : Fin n) :
    M.replaceTwoMinor hκ s r ℓ m = -M.replaceTwoMinor hκ r s ℓ m := by
  conv_lhs =>
    rw [replaceTwoMinor_apply, Function.update_comm hrs.symm, ← replaceTwoMinor_apply,
      replaceTwoMinor_swap_cols M hκ hrs ℓ m]

/-- Repeating a replacement column in `Matrix.replaceTwoMinor` yields zero when `r ≠ s`. -/
theorem replaceTwoMinor_self_col (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    {r s : Fin κ} (hrs : r ≠ s) (ℓ : Fin n) :
    M.replaceTwoMinor hκ r s ℓ ℓ = 0 :=
  M.pluckerMinor_eq_zero_of_column_eq _ hrs
    (by simp [Function.update_self, Function.update_of_ne hrs])

/-- Replacing column `r` of `Fin.castLE hκ` by `Fin.castLE hκ r` recovers `Matrix.leadMinor`. -/
theorem replaceOneMinor_lead (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) (r : Fin κ) :
    M.replaceOneMinor hκ r (Fin.castLE hκ r) = M.leadMinor hκ := by
  rw [replaceOneMinor_apply, Function.update_eq_self, leadMinor_apply]

private theorem replaceOneMinor_lead_of_ne
    (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n) {r s : Fin κ} (hrs : r ≠ s) :
    M.replaceOneMinor hκ r (Fin.castLE hκ s) = 0 :=
  M.pluckerMinor_eq_zero_of_column_eq _ hrs
    (by simp [Function.update_self, Function.update_of_ne hrs.symm])

/-- Laplace null-vector minor elimination in the first column (`κ ≥ 1`): if `M *ᵥ v = 0`, then
`∑ h : Fin n, v h * M.pluckerMinor (Function.update tail 0 h) = 0`. -/
theorem sum_mul_pluckerMinor_eq_zero [NeZero κ] (M : Matrix (Fin κ) (Fin n) R) (v : Fin n → R)
    (hv : M *ᵥ v = 0) (tail : Fin κ → Fin n) :
    ∑ h : Fin n, v h * M.pluckerMinor (Function.update tail 0 h) = 0 :=
  sum_mul_pluckerMinor_update_eq_zero M v hv 0 tail

/-- Dependent-coordinate elimination identity: if `M *ᵥ v = 0`, then for each `r : Fin κ`,
`M.leadMinor hκ * v (Fin.castLE hκ r)` equals
`- ∑ j : Fin (n - κ), M.replaceOneMinor hκ r (indIdx hκ j) * v (indIdx hκ j)`. -/
theorem leadMinor_mul_apply_castLE_eq_neg_sum (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (v : Fin n → R) (hv : M *ᵥ v = 0) (r : Fin κ) :
    M.leadMinor hκ * v (Fin.castLE hκ r) =
      -∑ j : Fin (n - κ), M.replaceOneMinor hκ r (indIdx hκ j) * v (indIdx hκ j) := by
  have hsum := sum_mul_pluckerMinor_update_eq_zero M v hv r (Fin.castLE hκ)
  simp_rw [show ∀ h : Fin n,
    v h * M.pluckerMinor (Function.update (Fin.castLE hκ) r h) = M.replaceOneMinor hκ r h * v h from
    fun h ↦ by rw [replaceOneMinor_apply, mul_comm]] at hsum
  rw [sum_fin_eq_sum_castLE_add_ind hκ, Finset.sum_eq_single r
    (fun p _ hpr ↦ by rw [replaceOneMinor_lead_of_ne M hκ hpr.symm, zero_mul])
    (fun hr ↦ absurd (Finset.mem_univ r) hr), replaceOneMinor_lead] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Cofactor expansion of `Matrix.borderedMatrix` along the `(κ + 1)`-th column:
`(M.borderedMatrix hκ β i).det` equals `β (indIdx hκ i) * M.leadMinor hκ` minus
`∑ r, β (Fin.castLE hκ r) * M.replaceOneMinor hκ r (indIdx hκ i)`. -/
theorem borderedMatrix_det_eq_sub (M : Matrix (Fin κ) (Fin n) R) (hκ : κ ≤ n)
    (β : Fin n → R) (i : Fin (n - κ)) :
    (M.borderedMatrix hκ β i).det =
      β (indIdx hκ i) * M.leadMinor hκ -
        ∑ r : Fin κ, β (Fin.castLE hκ r) * M.replaceOneMinor hκ r (indIdx hκ i) := by
  let B : Fin (κ + 1) → Fin (κ + 1) → R := fun q p ↦ M.borderedMatrix hκ β i p q
  rw [← Matrix.det_transpose]
  change Matrix.detRowAlternating B = _
  have hlast : B (Fin.last κ) =
      β (indIdx hκ i) • Pi.single (Fin.last κ) (1 : R) +
        ∑ r : Fin κ, β (Fin.castLE hκ r) • Pi.single r.castSucc (1 : R) := by
    ext p
    refine Fin.lastCases ?_ (fun s ↦ ?_) p
    · simp [B, borderedMatrix_apply, Fin.lastCases_last, Fin.castSucc_ne_last]
    · simp [B, borderedMatrix_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        Finset.sum_apply, Pi.single_apply, Fin.castSucc_inj]
  have hunit_det :
      Matrix.detRowAlternating
        (Function.update B (Fin.last κ) (Pi.single (Fin.last κ) (1 : R))) =
      M.leadMinor hκ := by
    let C : Matrix (Fin (κ + 1)) (Fin (κ + 1)) R :=
      Matrix.of (Function.update B (Fin.last κ) (Pi.single (Fin.last κ) (1 : R)))
    change C.det = M.leadMinor hκ
    rw [C.det_succ_row (Fin.last κ), Finset.sum_eq_single (Fin.last κ)]
    · have hpow : (-1 : R) ^ ((Fin.last κ : ℕ) + (Fin.last κ : ℕ)) = 1 := by
        rw [← two_mul]; exact Even.neg_one_pow ⟨Fin.last κ, by ring⟩
      have hC_last : C (Fin.last κ) (Fin.last κ) = 1 := by
        simp only [C, of_apply, Function.update_self, Pi.single_eq_same]
      have hsub : C.submatrix (Fin.last κ).succAbove (Fin.last κ).succAbove =
          M.submatrix id (Fin.castLE hκ) := by
        ext μ r
        simp only [C, B, submatrix_apply, of_apply, Fin.succAbove_last,
          Function.update_of_ne (Fin.castSucc_ne_last μ),
          borderedMatrix_apply, Fin.lastCases_castSucc, id_eq]
      rw [hpow, hC_last, hsub, leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
        one_mul, one_mul]
    · intro q _ hq
      have h0 : C (Fin.last κ) q = 0 := by
        simp only [C, of_apply, Function.update_self, Pi.single_eq_of_ne hq]
      rw [h0, mul_zero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hswap_det : ∀ r : Fin κ,
      Matrix.detRowAlternating
        (Function.update B (Fin.last κ) (Pi.single r.castSucc (1 : R))) =
      -M.replaceOneMinor hκ r (indIdx hκ i) := fun r ↦ by
    let C : Matrix (Fin (κ + 1)) (Fin (κ + 1)) R :=
      Matrix.of (Function.update B (Fin.last κ) (Pi.single r.castSucc (1 : R)))
    change C.det = _
    let σ : Equiv.Perm (Fin (κ + 1)) := Equiv.swap r.castSucc (Fin.last κ)
    have hσ_det : (C.submatrix id σ).det = -C.det := by
      rw [Matrix.det_permute', Equiv.Perm.sign_swap (Fin.castSucc_ne_last r)]; simp
    have hD_det : (C.submatrix id σ).det = M.replaceOneMinor hκ r (indIdx hκ i) := by
      rw [(C.submatrix id σ).det_succ_row (Fin.last κ), Finset.sum_eq_single (Fin.last κ)]
      · have hpow : (-1 : R) ^ ((Fin.last κ : ℕ) + (Fin.last κ : ℕ)) = 1 := by
          rw [← two_mul]; exact Even.neg_one_pow ⟨Fin.last κ, by ring⟩
        have hlast_one : (C.submatrix id σ) (Fin.last κ) (Fin.last κ) = 1 := by
          simp only [C, σ, submatrix_apply, id_eq, of_apply, Function.update_self,
            Equiv.swap_apply_right, Pi.single_eq_same]
        have hsub : (C.submatrix id σ).submatrix (Fin.last κ).succAbove (Fin.last κ).succAbove =
            M.submatrix id (Function.update (Fin.castLE hκ) r (indIdx hκ i)) := by
          ext μ s
          simp only [C, B, submatrix_apply, Fin.succAbove_last, id_eq, of_apply,
            Function.update_of_ne (Fin.castSucc_ne_last μ)]
          rcases eq_or_ne s r with rfl | hsr
          · simp only [σ, Equiv.swap_apply_left, borderedMatrix_apply, Fin.lastCases_last,
              Fin.lastCases_castSucc, Function.update_self]
          · have hcs : s.castSucc ≠ r.castSucc := Fin.castSucc_inj.not.mpr hsr
            simp only [σ, Equiv.swap_apply_of_ne_of_ne hcs (Fin.castSucc_ne_last s),
              borderedMatrix_apply, Fin.lastCases_castSucc, Function.update_of_ne hsr]
        rw [hpow, hlast_one, hsub, replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
          one_mul, one_mul]
      · intro q _ hq
        have hne : σ q ≠ r.castSucc := fun heq ↦ hq (by simpa [σ] using congrArg σ heq)
        have h0 : (C.submatrix id σ) (Fin.last κ) q = 0 := by
          simp only [C, submatrix_apply, id_eq, of_apply, Function.update_self,
            Pi.single_eq_of_ne hne]
        rw [h0, mul_zero, zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [← neg_eq_iff_eq_neg, ← hσ_det, hD_det]
  conv_lhs =>
    rw [← Function.update_eq_self (Fin.last κ) B, hlast,
      AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_sum]
  rw [smul_eq_mul, hunit_det, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [AlternatingMap.map_update_smul, smul_eq_mul, hswap_det, mul_neg]

end CommRingMinors

section FieldMinors

variable {K : Type*} [Field K] {κ n : ℕ}

private theorem det_one_updateCol_updateCol {r s : Fin κ} (hrs : r ≠ s) (x y : Fin κ → K) :
    (((1 : Matrix (Fin κ) (Fin κ) K).updateCol r x).updateCol s y).det =
      x r * y s - x s * y r := by
  rw [← Matrix.det_transpose]
  let B : Fin κ → Fin κ → K :=
    fun q t ↦ (((1 : Matrix (Fin κ) (Fin κ) K).updateCol r x).updateCol s y) t q
  change Matrix.detRowAlternating B = x r * y s - x s * y r
  have hBr : B r = x := funext fun t ↦ by simp [B, hrs]
  have hBs : B s = y := funext fun t ↦ by simp [B]
  have hBo : ∀ q : Fin κ, q ≠ r → q ≠ s → B q = Pi.single q 1 := fun q hqr hqs ↦
    funext fun t ↦ by simp [B, hqr, hqs, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hbasis : ∀ z : Fin κ → K, z = ∑ p : Fin κ, z p • Pi.single p (1 : K) := fun z ↦
    funext fun t ↦ by simp [Finset.sum_apply, Pi.single_apply]
  have hrow_s : ∀ (u₀ v₀ : Fin κ), (u₀ = r ∨ u₀ = s) → (v₀ = r ∨ v₀ = s) → u₀ ≠ v₀ →
      Matrix.detRowAlternating (Function.update B r (Pi.single u₀ 1)) =
        y v₀ * Matrix.detRowAlternating
          (Function.update (Function.update B r (Pi.single u₀ 1)) s (Pi.single v₀ 1)) := by
    intro u₀ v₀ hu₀ hv₀ huv
    conv_lhs =>
      rw [← Function.update_eq_self s (Function.update B r (Pi.single u₀ 1)),
        show Function.update B r (Pi.single u₀ 1) s = y from by
          rw [Function.update_of_ne hrs.symm, hBs], hbasis y, AlternatingMap.map_update_sum]
    simp_rw [AlternatingMap.map_update_smul, smul_eq_mul]
    refine Finset.sum_eq_single v₀ (fun q _ hqv ↦ ?_)
      (fun hv_mem ↦ absurd (Finset.mem_univ v₀) hv_mem)
    rcases eq_or_ne q u₀ with rfl | hqu
    · rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [hrs]) hrs, mul_zero]
    · have hqr : q ≠ r := by
        intro hqr_eq
        rcases hu₀ with h1 | h1 <;> rcases hv₀ with h2 | h2
        · exact huv (h1.trans h2.symm)
        · exact hqu (hqr_eq.trans h1.symm)
        · exact hqv (hqr_eq.trans h2.symm)
        · exact huv (h1.trans h2.symm)
      have hqs : q ≠ s := by
        intro hqs_eq
        rcases hu₀ with h1 | h1 <;> rcases hv₀ with h2 | h2
        · exact huv (h1.trans h2.symm)
        · exact hqv (hqs_eq.trans h2.symm)
        · exact hqu (hqs_eq.trans h1.symm)
        · exact huv (h1.trans h2.symm)
      rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ (by rw [Function.update_self,
        Function.update_of_ne hqs, Function.update_of_ne hqr, hBo q hqr hqs]) hqs.symm, mul_zero]
  have hstep1 : Matrix.detRowAlternating B =
      x r * Matrix.detRowAlternating (Function.update B r (Pi.single r 1)) +
        x s * Matrix.detRowAlternating (Function.update B r (Pi.single s 1)) := by
    conv_lhs => rw [← Function.update_eq_self r B, hBr, hbasis x, AlternatingMap.map_update_sum]
    simp_rw [AlternatingMap.map_update_smul, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
      Finset.sum_eq_zero (fun p hp ↦ by
        have hps : p ≠ s := (Finset.mem_erase.mp hp).1
        have hpr : p ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ (by rw [Function.update_self,
          Function.update_of_ne hpr, hBo p hpr hps]) hpr.symm, mul_zero]), add_zero]
  have hdet1 : Matrix.detRowAlternating
      (Function.update (Function.update B r (Pi.single r 1)) s (Pi.single s 1)) = 1 :=
    (congrArg Matrix.det (show Matrix.of
        (Function.update (Function.update B r (Pi.single r 1)) s (Pi.single s 1)) = 1 from by
      ext p q
      rcases eq_or_ne p s with rfl | hps
      · simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      · rcases eq_or_ne p r with rfl | hpr
        · simp [hps, Matrix.one_apply, Pi.single_apply, eq_comm]
        · simp [hps, hpr, hBo p hpr hps, Matrix.one_apply, Pi.single_apply, eq_comm])).trans
      Matrix.det_one
  have hdetSwap : Matrix.detRowAlternating
      (Function.update (Function.update B r (Pi.single s 1)) s (Pi.single r 1)) = -1 := by
    rw [show Matrix.detRowAlternating
        (Function.update (Function.update B r (Pi.single s 1)) s (Pi.single r 1)) =
        (Matrix.of (Function.update (Function.update B r (Pi.single s 1))
          s (Pi.single r 1))).det from rfl,
      show Matrix.of (Function.update (Function.update B r (Pi.single s 1)) s (Pi.single r 1)) =
          (1 : Matrix (Fin κ) (Fin κ) K).submatrix (Equiv.swap r s) id from by
        ext p q
        rcases eq_or_ne p s with rfl | hps
        · simp [Matrix.one_apply, Pi.single_apply, Equiv.swap_apply_right, eq_comm]
        · rcases eq_or_ne p r with rfl | hpr
          · simp [hps, Matrix.one_apply, Pi.single_apply, Equiv.swap_apply_left, eq_comm]
          · simp [hps, hpr, hBo p hpr hps, Matrix.one_apply, Pi.single_apply,
              Equiv.swap_apply_of_ne_of_ne, eq_comm],
      Matrix.det_permute, Matrix.det_one, Equiv.Perm.sign_swap hrs]
    simp
  have hrs1 := hrow_s r s (Or.inl rfl) (Or.inr rfl) hrs
  have hsr1 := hrow_s s r (Or.inr rfl) (Or.inl rfl) hrs.symm
  rw [hstep1, hrs1, hdet1, hsr1, hdetSwap]
  ring

private theorem cramer_mul_eq_of_mulVec_eq_zero
    (A : Matrix (Fin κ) (Fin κ) K) (z u : Fin κ → K) (hz : A *ᵥ z = 0) (p q : Fin κ) :
    z p * Matrix.cramer A u q = z q * Matrix.cramer A u p := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · rw [Matrix.cramer_apply, ← Matrix.det_transpose]
    let B : Fin κ → Fin κ → K := fun k i ↦ (A.updateCol q u) i k
    change z p * Matrix.detRowAlternating B = z q * Matrix.cramer A u p
    have hBp : B p = fun i ↦ A i p := funext fun i ↦ by simp [B, hpq]
    have hcol_sum : z p • B p = -∑ t ∈ Finset.univ.erase p, z t • (fun i ↦ A i t) := by
      ext i
      have hi := congrFun hz i
      rw [Pi.zero_apply, mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hi
      simp_rw [mul_comm (A i _)] at hi
      simp only [hBp, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply]
      exact eq_neg_of_add_eq_zero_left hi
    have hstep : z p * Matrix.detRowAlternating B =
        -∑ t ∈ Finset.univ.erase p,
          z t * Matrix.detRowAlternating (Function.update B p (fun i ↦ A i t)) := by
      rw [show z p * Matrix.detRowAlternating B =
          Matrix.detRowAlternating (Function.update B p (z p • B p)) from by
        symm
        rw [AlternatingMap.map_update_smul, Function.update_eq_self]
        rfl,
        hcol_sum, AlternatingMap.map_update_neg, AlternatingMap.map_update_sum]
      simp_rw [AlternatingMap.map_update_smul, smul_eq_mul]
    rw [hstep, Finset.sum_eq_single q]
    · rw [show Matrix.detRowAlternating (Function.update B p (fun i ↦ A i q)) =
          -Matrix.cramer A u p from by
        change (Matrix.of (Function.update B p (fun i ↦ A i q))).det = -(A.updateCol p u).det
        rw [show Matrix.of (Function.update B p (fun i ↦ A i q)) =
            ((A.updateCol p u).submatrix id (Equiv.swap p q))ᵀ from by
          ext k i
          rcases eq_or_ne k p with rfl | hkp
          · simp [hpq.symm, Equiv.swap_apply_left]
          · rcases eq_or_ne k q with rfl | hkq
            · simp [B, hpq.symm, Equiv.swap_apply_right]
            · simp [B, hkp, hkq, Equiv.swap_apply_of_ne_of_ne],
          Matrix.det_transpose, Matrix.det_permute', Equiv.Perm.sign_swap hpq]
        simp]
      ring
    · intro t ht htq
      have htp : t ≠ p := (Finset.mem_erase.mp ht).1
      have hBt : B t = fun i ↦ A i t := funext fun i ↦ by simp [B, htq]
      rw [Matrix.detRowAlternating.map_eq_zero_of_eq _
        (by rw [Function.update_self, Function.update_of_ne htp, hBt]) htp.symm, mul_zero]
    · exact fun hq_mem ↦ absurd (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩) hq_mem

/-- Two-column Sylvester–Plücker determinant identity over a field `K`: for `r ≠ s`,
`M.replaceOneMinor hκ r ℓ * M.replaceOneMinor hκ s m` minus
`M.replaceOneMinor hκ s ℓ * M.replaceOneMinor hκ r m` equals
`M.leadMinor hκ * M.replaceTwoMinor hκ r s ℓ m`. -/
theorem plucker_replaceTwoMinor (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    {r s : Fin κ} (hrs : r ≠ s) (ℓ m : Fin n) :
    M.replaceOneMinor hκ r ℓ * M.replaceOneMinor hκ s m -
        M.replaceOneMinor hκ s ℓ * M.replaceOneMinor hκ r m =
      M.leadMinor hκ * M.replaceTwoMinor hκ r s ℓ m := by
  let A : Matrix (Fin κ) (Fin κ) K := M.submatrix id (Fin.castLE hκ)
  let u : Fin κ → K := fun ν ↦ M ν ℓ
  let w : Fin κ → K := fun ν ↦ M ν m
  have h1 : ∀ (q : Fin κ) (k : Fin n),
      M.replaceOneMinor hκ q k = Matrix.cramer A (fun ν ↦ M ν k) q := fun q k ↦ by
    rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
      Matrix.cramer_apply, submatrix_updateCol]
  rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
    h1 r ℓ, h1 s m, h1 s ℓ, h1 r m,
    show M.replaceTwoMinor hκ r s ℓ m = ((A.updateCol r u).updateCol s w).det from by
      rw [replaceTwoMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
        submatrix_updateCol, submatrix_updateCol]]
  change Matrix.cramer A u r * Matrix.cramer A w s - Matrix.cramer A u s * Matrix.cramer A w r =
    A.det * ((A.updateCol r u).updateCol s w).det
  by_cases hA : A.det = 0
  · rw [hA, zero_mul]
    obtain ⟨z, hz_pair⟩ := not_forall.mp ((injective_iff_map_eq_zero (Matrix.mulVecLin A)).not.mp
      ((Matrix.mulVec_injective_iff_isUnit).not.mpr
        (by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]; exact hA)))
    rw [not_imp] at hz_pair
    obtain ⟨hz_mul, hz_ne⟩ := hz_pair
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hz_ne
    have hmul : z t * (Matrix.cramer A u r * Matrix.cramer A w s -
        Matrix.cramer A u s * Matrix.cramer A w r) = 0 := by
      rw [show z t * (Matrix.cramer A u r * Matrix.cramer A w s -
            Matrix.cramer A u s * Matrix.cramer A w r) =
          (z t * Matrix.cramer A u r) * Matrix.cramer A w s -
            (z t * Matrix.cramer A u s) * Matrix.cramer A w r from by ring,
        cramer_mul_eq_of_mulVec_eq_zero A z u hz_mul t r,
        cramer_mul_eq_of_mulVec_eq_zero A z u hz_mul t s,
        show (z r * Matrix.cramer A u t) * Matrix.cramer A w s -
              (z s * Matrix.cramer A u t) * Matrix.cramer A w r =
            Matrix.cramer A u t *
              (z r * Matrix.cramer A w s - z s * Matrix.cramer A w r) from by ring,
        cramer_mul_eq_of_mulVec_eq_zero A z w hz_mul s r]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left ht
  · let x : Fin κ → K := (A.det)⁻¹ • Matrix.cramer A u
    let y : Fin κ → K := (A.det)⁻¹ • Matrix.cramer A w
    have hAx : A *ᵥ x = u := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    have hAy : A *ᵥ y = w := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    have hprod : A * (((1 : Matrix (Fin κ) (Fin κ) K).updateCol r x).updateCol s y) =
        (A.updateCol r u).updateCol s w := by
      ext i q
      rw [Matrix.mul_apply]
      rcases eq_or_ne q s with rfl | hqs
      · simp only [Matrix.updateCol_self]; exact congrFun hAy i
      · rcases eq_or_ne q r with rfl | hqr
        · simp only [Matrix.updateCol_ne hqs, Matrix.updateCol_self]; exact congrFun hAx i
        · simp [hqs, hqr, Matrix.one_apply]
    rw [← hprod, Matrix.det_mul, det_one_updateCol_updateCol hrs x y,
      show A.det * (A.det * (x r * y s - x s * y r)) =
        (A.det * x r) * (A.det * y s) - (A.det * x s) * (A.det * y r) from by ring]
    have hmul_c : ∀ (q : Fin κ) (v₀ : Fin κ → K), A.det * ((A.det⁻¹ • v₀) q) = v₀ q :=
      fun q v₀ ↦ by simp [← mul_assoc, mul_inv_cancel₀ hA]
    dsimp only [x, y]
    rw [hmul_c r (Matrix.cramer A u), hmul_c s (Matrix.cramer A w),
      hmul_c s (Matrix.cramer A u), hmul_c r (Matrix.cramer A w)]

/-- Cramer parametrization of the right kernel `M *ᵥ v = 0`: when `M.leadMinor hκ ≠ 0`, every
trailing vector `w : Fin (n - κ) → K` extends to a null-vector `v : Fin n → K` satisfying
`M *ᵥ v = 0` and `∀ j, v (indIdx hκ j) = w j`. -/
theorem exists_mulVec_eq_zero_of_leadMinor_ne_zero
    (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    (hD : M.leadMinor hκ ≠ 0) (w : Fin (n - κ) → K) :
    ∃ v : Fin n → K, M *ᵥ v = 0 ∧ ∀ j : Fin (n - κ), v (indIdx hκ j) = w j := by
  let A : Matrix (Fin κ) (Fin κ) K := M.submatrix id (Fin.castLE hκ)
  let b : Fin κ → K := -∑ j : Fin (n - κ), w j • (fun ν ↦ M ν (indIdx hκ j))
  let v : Fin n → K := fun h ↦
    if hlt : h.val < κ then A.det⁻¹ * Matrix.cramer A b ⟨h.val, hlt⟩
    else w ⟨h.val - κ, Nat.lt_sub_iff_add_lt'.mpr (by omega)⟩
  have hind : ∀ j : Fin (n - κ), v (indIdx hκ j) = w j := fun j ↦ by
    dsimp only [v]
    rw [dite_eq_right (show ¬(indIdx hκ j).val < κ by simp)]
    exact congrArg w (Fin.ext (by simp))
  refine ⟨v, ?_, hind⟩
  ext ν
  rw [Pi.zero_apply, mulVec, dotProduct, sum_fin_eq_sum_castLE_add_ind hκ]
  have hlead : ∀ r : Fin κ, v (Fin.castLE hκ r) = A.det⁻¹ * Matrix.cramer A b r := fun r ↦ by
    dsimp only [v]
    rw [dite_eq_left (show (Fin.castLE hκ r).val < κ by simp)]
    rfl
  simp_rw [hlead, hind, show ∀ r : Fin κ, M ν (Fin.castLE hκ r) = A ν r from fun _ ↦ rfl]
  rw [show ∑ r : Fin κ, A ν r * (A.det⁻¹ * Matrix.cramer A b r) =
      A.det⁻¹ * (A *ᵥ Matrix.cramer A b) ν from by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring,
    show ∑ j : Fin (n - κ), M ν (indIdx hκ j) * w j = -b ν from by
      simp only [b, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, Matrix.mulVec_cramer]
  have hA_ne : A.det ≠ 0 := by rwa [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def] at hD
  simp [← mul_assoc, inv_mul_cancel₀ hA_ne]

/-- Cramer row-space multiplier solving the leading `κ` equations of `Mᵀ *ᵥ ρ = β` when
`M.leadMinor hκ ≠ 0`, obtained by replacing the `μ`-th row of the leading block with
`r ↦ β (Fin.castLE hκ r)`. -/
noncomputable def cramerRowMultiplier (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    (β : Fin n → K) (μ : Fin κ) : K :=
  ((M.submatrix id (Fin.castLE hκ)).updateRow μ (fun r ↦ β (Fin.castLE hκ r))).det /
    M.leadMinor hκ

/-- Definitional formula for `Matrix.cramerRowMultiplier`. -/
theorem cramerRowMultiplier_def (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    (β : Fin n → K) (μ : Fin κ) :
    M.cramerRowMultiplier hκ β μ =
      ((M.submatrix id (Fin.castLE hκ)).updateRow μ (fun r ↦ β (Fin.castLE hκ r))).det /
        M.leadMinor hκ := by
  rfl

/-- Evaluation of `Matrix.cramerRowMultiplier`. -/
theorem cramerRowMultiplier_apply (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    (β : Fin n → K) (μ : Fin κ) :
    M.cramerRowMultiplier hκ β μ =
      ((M.submatrix id (Fin.castLE hκ)).updateRow μ (fun r ↦ β (Fin.castLE hκ r))).det /
        M.leadMinor hκ := by
  rfl

/-- `Matrix.cramerRowMultiplier` solves the leading `κ` equations
`(Mᵀ *ᵥ ρ) (Fin.castLE hκ r) = β (Fin.castLE hκ r)` whenever `M.leadMinor hκ ≠ 0`. -/
theorem sum_cramerRowMultiplier_castLE (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n)
    (β : Fin n → K) (hD : M.leadMinor hκ ≠ 0) (r : Fin κ) :
    ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r) = β (Fin.castLE hκ r) := by
  let A : Matrix (Fin κ) (Fin κ) K := M.submatrix id (Fin.castLE hκ)
  let b : Fin κ → K := fun s ↦ β (Fin.castLE hκ s)
  have hrow_eq : ∀ μ : Fin κ,
      (A.updateRow μ b).det = Matrix.cramer Aᵀ b μ := fun μ ↦ by
    rw [Matrix.cramer_apply, ← Matrix.det_transpose]
    congr 1
    ext p q
    rcases eq_or_ne q μ with rfl | hq
    · simp
    · simp [hq]
  have hcram := congrFun (Matrix.mulVec_cramer Aᵀ b) r
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.det_transpose] at hcram
  have hAdet : A.det = M.leadMinor hκ := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]
  calc ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r)
      = (M.leadMinor hκ)⁻¹ * ∑ μ : Fin κ, Aᵀ r μ * Matrix.cramer Aᵀ b μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [cramerRowMultiplier_apply]
          change (A.updateRow μ b).det / M.leadMinor hκ * A μ r =
            (M.leadMinor hκ)⁻¹ * (A μ r * Matrix.cramer Aᵀ b μ)
          rw [hrow_eq μ]; ring
    _ = (M.leadMinor hκ)⁻¹ * (M.leadMinor hκ * b r) := by rw [hcram, hAdet]
    _ = β (Fin.castLE hκ r) := by dsimp only [b]; rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]

/-- Kronecker–Rouché–Capelli bordered-minor criterion: when `M.leadMinor hκ ≠ 0`, a vector
`β : Fin n → K` belongs to the row space `{Mᵀ *ᵥ ρ | ρ : Fin κ → K}` if and only if all `n - κ`
bordered `(κ + 1) × (κ + 1)` determinants `(M.borderedMatrix hκ β i).det` vanish. -/
theorem mulVec_transpose_eq_iff_borderedMatrix_det_eq_zero
    (M : Matrix (Fin κ) (Fin n) K) (hκ : κ ≤ n) (β : Fin n → K)
    (hD : M.leadMinor hκ ≠ 0) :
    (∃ ρ : Fin κ → K, Mᵀ *ᵥ ρ = β) ↔
      ∀ i : Fin (n - κ), (M.borderedMatrix hκ β i).det = 0 := by
  let A : Matrix (Fin κ) (Fin κ) K := M.submatrix id (Fin.castLE hκ)
  have hcram_col : ∀ (k : Fin n) (μ : Fin κ),
      ∑ r : Fin κ, A μ r * M.replaceOneMinor hκ r k = M μ k * M.leadMinor hκ := fun k μ ↦ by
    have hmul := congrFun (Matrix.mulVec_cramer A (fun ν ↦ M ν k)) μ
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      show A.det = M.leadMinor hκ by
        rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def]] at hmul
    have h1 : ∀ r : Fin κ, Matrix.cramer A (fun ν ↦ M ν k) r = M.replaceOneMinor hκ r k :=
      fun r ↦ by
        rw [replaceOneMinor_apply, pluckerMinor_def, pluckerSubmatrix_def,
          Matrix.cramer_apply, submatrix_updateCol]
    simp_rw [h1] at hmul
    exact hmul.trans (mul_comm _ _)
  refine ⟨fun ⟨ρ, hρ⟩ i ↦ ?_, fun hbord ↦ ⟨M.cramerRowMultiplier hκ β, ?_⟩⟩
  · rw [borderedMatrix_det_eq_sub, sub_eq_zero]
    have hβ : ∀ k : Fin n, β k = ∑ μ : Fin κ, M μ k * ρ μ := fun k ↦ by
      simpa [mulVec, dotProduct] using (congrFun hρ k).symm
    symm
    calc ∑ r : Fin κ, β (Fin.castLE hκ r) * M.replaceOneMinor hκ r (indIdx hκ i)
        = ∑ r : Fin κ, (∑ μ : Fin κ, A μ r * ρ μ) * M.replaceOneMinor hκ r (indIdx hκ i) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hβ (Fin.castLE hκ r)]
            rfl
      _ = ∑ μ : Fin κ, ρ μ * ∑ r : Fin κ, A μ r * M.replaceOneMinor hκ r (indIdx hκ i) := by
            simp_rw [Finset.sum_mul, mul_right_comm _ (ρ _) _]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = ∑ μ : Fin κ, ρ μ * (M μ (indIdx hκ i) * M.leadMinor hκ) := by
            refine Finset.sum_congr rfl fun μ _ ↦ by rw [hcram_col]
      _ = (∑ μ : Fin κ, M μ (indIdx hκ i) * ρ μ) * M.leadMinor hκ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = β (indIdx hκ i) * M.leadMinor hκ := by rw [← hβ (indIdx hκ i)]
  · ext k
    rw [mulVec, dotProduct]
    by_cases hk : k.val < κ
    · let r : Fin κ := ⟨k.val, hk⟩
      have hkr : k = Fin.castLE hκ r := Fin.ext (by simp [r])
      rw [hkr]
      calc ∑ μ : Fin κ, Mᵀ (Fin.castLE hκ r) μ * M.cramerRowMultiplier hκ β μ
          = ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r) :=
              Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
        _ = β (Fin.castLE hκ r) := sum_cramerRowMultiplier_castLE M hκ β hD r
    · have hge : κ ≤ k.val := Nat.le_of_not_lt hk
      let i : Fin (n - κ) := ⟨k.val - κ, Nat.sub_lt_left_of_lt_add hge (by omega)⟩
      have hki : k = indIdx hκ i := Fin.ext (by simp [i, Nat.add_sub_of_le hge])
      rw [hki]
      have hbi := hbord i
      rw [borderedMatrix_det_eq_sub, sub_eq_zero] at hbi
      have hmulD : M.leadMinor hκ *
          (∑ μ : Fin κ, Mᵀ (indIdx hκ i) μ * M.cramerRowMultiplier hκ β μ) =
          M.leadMinor hκ * β (indIdx hκ i) := by
        calc M.leadMinor hκ *
                (∑ μ : Fin κ, Mᵀ (indIdx hκ i) μ * M.cramerRowMultiplier hκ β μ)
            = ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ *
                (M μ (indIdx hκ i) * M.leadMinor hκ) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun μ _ ↦ by dsimp only [transpose_apply]; ring
          _ = ∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ *
                ∑ r : Fin κ, A μ r * M.replaceOneMinor hκ r (indIdx hκ i) := by
                refine Finset.sum_congr rfl fun μ _ ↦ by rw [← hcram_col]
          _ = ∑ r : Fin κ,
                (∑ μ : Fin κ, M.cramerRowMultiplier hκ β μ * M μ (Fin.castLE hκ r)) *
                  M.replaceOneMinor hκ r (indIdx hκ i) := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ r : Fin κ, β (Fin.castLE hκ r) * M.replaceOneMinor hκ r (indIdx hκ i) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [sum_cramerRowMultiplier_castLE M hκ β hD r]
          _ = M.leadMinor hκ * β (indIdx hκ i) := by
                rw [← hbi, mul_comm]
      exact mul_left_cancel₀ hD hmulD

end FieldMinors

end Matrix
