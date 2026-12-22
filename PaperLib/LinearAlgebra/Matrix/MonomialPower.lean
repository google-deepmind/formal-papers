module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Monomial Dimension Calculus, Kronecker Powers, and Lexicographic Monomial Vectors

This module develops the combinatorial and multilinear foundation for homogeneous multivariate
monomials and Kronecker powers on canonical `Matrix` carriers:

1. **Monomial dimension calculus** (`Matrix.monomialDim`): recursive dimension $\sigma(n, p)$ of
   homogeneous degree-$p$ monomials in $n$ variables, closed forms via `Nat.multichoose`,
   `Nat.choose`, and real factorials (`monomialDim_eq_multichoose`, `monomialDim_eq_choose`,
   `monomialDim_factorial_eq`), and positivity (`monomialDim_pos`).
2. **Row-major Kronecker powers** (`Matrix.vecKron`, `Matrix.kronMat`,
   `Matrix.kroneckerPowerVec`, `Matrix.kroneckerPowerMat`): mixed-product laws
   (`vecKron_mulVec`, `kronMat_mul`, `kroneckerPowerMat_mul`, `kroneckerPowerMat_mulVec`),
   entrywise product formula along `Matrix.finTupleProdEquiv`
   (`kroneckerPowerVec_apply_finTupleProdEquiv`), and bridge to
   `TauCeti.LinearAlgebra.Matrix.Kronecker.Power` (`kroneckerPowerMat_eq_reindex`).
3. **Lexicographic monomial base vector** (`Matrix.monomialVec`, `Matrix.monomialIndices`,
   `Matrix.monomialExponents`): product representation (`monomialVec_eq_prod`), monotonicity and
   strict lexicographic ordering of variable index tuples (`monotone_monomialIndices`,
   `strictMono_lex_monomialIndices`), injectivity of exponent multi-indices
   (`monomialExponents_injective`), and multi-index power representation
   (`monomialVec_eq_prod_pow`).

## Main declarations

- `Matrix.monomialDim`, `Matrix.monomialDim_eq_multichoose`, `Matrix.monomialDim_eq_choose`,
  `Matrix.monomialDim_factorial_eq`, `Matrix.monomialDim_pos`.
- `Matrix.vecKron`, `Matrix.kronMat`, `Matrix.vecKron_mulVec`, `Matrix.kronMat_mul`,
  `Matrix.kroneckerPowerVec`, `Matrix.kroneckerPowerMat`, `Matrix.kroneckerPowerMat_mul`,
  `Matrix.kroneckerPowerMat_mulVec`, `Matrix.kroneckerPowerMat_eq_reindex`.
- `Matrix.monomialVec`, `Matrix.monomialIndices`, `Matrix.monomialExponents`,
  `Matrix.monomialVec_eq_prod`, `Matrix.strictMono_lex_monomialIndices`,
  `Matrix.monomialExponents_injective`, `Matrix.monomialVec_eq_prod_pow`.

## References

* Laurent Burlion, Rick Schieni, Ilya Kolmanovsky, *A Reference Governor for linear systems with
  polynomial constraints*, arXiv:2110.06329 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Matrix

private lemma reindex_one_eq {R m n : Type*} [MulZeroOneClass R] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-! ### 1. Monomial dimension calculus -/

section MonomialDim

/-- Dimension $\sigma(n, p) = \binom{n + p - 1}{p}$ of the space of homogeneous degree-`p`
monomials in `n` variables, defined recursively by Pascal-type reduction on variables and degree. -/
def monomialDim : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, p => Nat.rec 1 (fun k acc ↦ acc + monomialDim n (k + 1)) p

/-- Base value `monomialDim 0 0 = 1`. -/
@[simp, grind =]
theorem monomialDim_zero_zero : monomialDim 0 0 = 1 := rfl

/-- Zero-variable positive-degree value `monomialDim 0 (p + 1) = 0`. -/
@[simp, grind =]
theorem monomialDim_zero_succ (p : ℕ) : monomialDim 0 (p + 1) = 0 := rfl

/-- Zero-degree value `monomialDim (n + 1) 0 = 1`. -/
@[simp, grind =]
theorem monomialDim_succ_zero (n : ℕ) : monomialDim (n + 1) 0 = 1 := rfl

/-- Pascal-type recurrence
`monomialDim (n + 1) (p + 1) = monomialDim (n + 1) p + monomialDim n (p + 1)`. -/
theorem monomialDim_succ_succ (n p : ℕ) :
    monomialDim (n + 1) (p + 1) = monomialDim (n + 1) p + monomialDim n (p + 1) := rfl

/-- Zero-degree value `monomialDim n 0 = 1` for all `n`. -/
theorem monomialDim_zero_right (n : ℕ) : monomialDim n 0 = 1 := by
  cases n <;> rfl

/-- Single-variable monomial dimension `monomialDim 1 p = 1`. -/
theorem monomialDim_one (p : ℕ) : monomialDim 1 p = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [monomialDim_succ_succ, ih]

/-- Degree-one monomial dimension `monomialDim n 1 = n`. -/
theorem monomialDim_one_right (n : ℕ) : monomialDim n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [monomialDim_succ_succ, ih, Nat.add_comm]

/-- Two-variable monomial dimension `monomialDim 2 p = p + 1`. -/
theorem monomialDim_two (p : ℕ) : monomialDim 2 p = p + 1 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [monomialDim_succ_succ, monomialDim_one, ih]

/-- Equivalence between `Matrix.monomialDim n p` and `Nat.multichoose n p`. -/
theorem monomialDim_eq_multichoose : ∀ n p : ℕ, monomialDim n p = Nat.multichoose n p
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp
  | n + 1, p + 1 => by
    rw [monomialDim_succ_succ, Nat.multichoose_succ_succ, monomialDim_eq_multichoose (n + 1) p,
      monomialDim_eq_multichoose n (p + 1), Nat.add_comm]

/-- Binomial closed form `monomialDim n p = (n + p - 1).choose p`. -/
theorem monomialDim_eq_choose (n p : ℕ) :
    monomialDim n p = (n + p - 1).choose p := by
  rw [monomialDim_eq_multichoose, Nat.multichoose_eq]

/-- Real factorial formula
`(monomialDim n p : ℝ) = (n + p - 1)! / (p ! * (n - 1)!)` for `n ≥ 1`. -/
theorem monomialDim_factorial_eq {n p : ℕ} (hn : 1 ≤ n) :
    (monomialDim n p : ℝ) =
      (Nat.factorial (n + p - 1) : ℝ) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [monomialDim_eq_choose]
  have hsub : m + 1 + p - 1 = m + p := by omega
  have hsub1 : m + 1 - 1 = m := by omega
  rw [hsub, hsub1]
  have hnat : (m + p).choose p * (Nat.factorial p * Nat.factorial m) = Nat.factorial (m + p) := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm ((m + p).choose p) (Nat.factorial p) (Nat.factorial m)]
    exact Nat.add_choose_mul_factorial_mul_factorial m p
  have hmul : ((m + p).choose p : ℝ) * ((Nat.factorial p : ℝ) * (Nat.factorial m : ℝ)) =
      (Nat.factorial (m + p) : ℝ) := by exact_mod_cast hnat
  exact eq_div_of_mul_eq (by positivity) hmul

/-- Positivity `0 < monomialDim n p` whenever `n ≥ 1`. -/
theorem monomialDim_pos {n p : ℕ} (hn : 1 ≤ n) : 0 < monomialDim n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [monomialDim_eq_choose, show m + 1 + p - 1 = m + p by omega]
  exact Nat.choose_pos (Nat.le_add_left p m)

end MonomialDim

/-! ### 2. Kronecker vector and matrix powers -/

section KroneckerPowers

/-- Row-major Kronecker product `vecKron u v : Fin (a * b) → R` of vectors `u : Fin a → R`
and `v : Fin b → R`. -/
def vecKron {R : Type*} [Mul R] {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    Fin (a * b) → R :=
  fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `Matrix.vecKron`. -/
theorem vecKron_def {R : Type*} [Mul R] {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    vecKron u v = fun k ↦ u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2 := rfl

/-- Entrywise evaluation of `Matrix.vecKron`. -/
@[simp, grind =]
theorem vecKron_apply {R : Type*} [Mul R] {a b : ℕ} (u : Fin a → R) (v : Fin b → R)
    (k : Fin (a * b)) :
    vecKron u v k = u (finProdFinEquiv.symm k).1 * v (finProdFinEquiv.symm k).2 := rfl

/-- Evaluation of `Matrix.vecKron` at a product index `finProdFinEquiv (i, j)`. -/
theorem vecKron_apply_finProdFinEquiv {R : Type*} [Mul R] {a b : ℕ}
    (u : Fin a → R) (v : Fin b → R) (i : Fin a) (j : Fin b) :
    vecKron u v (finProdFinEquiv (i, j)) = u i * v j := by
  simp [vecKron]

/-- Row-major Kronecker product `kronMat A B : Matrix (Fin (a * b)) (Fin (c * d)) R` of matrices
`A : Matrix (Fin a) (Fin c) R` and `B : Matrix (Fin b) (Fin d) R`. -/
def kronMat {R : Type*} [Mul R] {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) :
    Matrix (Fin (a * b)) (Fin (c * d)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

/-- Definitional unfolding of `Matrix.kronMat`. -/
theorem kronMat_def {R : Type*} [Mul R] {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) :
    kronMat A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := rfl

/-- Entrywise evaluation of `Matrix.kronMat`. -/
@[simp, grind =]
theorem kronMat_apply {R : Type*} [Mul R] {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R)
    (i : Fin (a * b)) (j : Fin (c * d)) :
    kronMat A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Entrywise evaluation of `Matrix.kronMat` at product indices `finProdFinEquiv`. -/
theorem kronMat_apply_finProdFinEquiv {R : Type*} [Mul R] {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R)
    (i₁ : Fin a) (i₂ : Fin b) (j₁ : Fin c) (j₂ : Fin d) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      A i₁ j₁ * B i₂ j₂ := by
  simp [kronMat]

/-- The Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kronMat_one_one {R : Type*} [MulZeroOneClass R] (a b : ℕ) :
    kronMat (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  rw [kronMat, one_kronecker_one, reindex_one_eq]

/-- Mixed-product law `(kronMat A B) *ᵥ (vecKron u v) = vecKron (A *ᵥ u) (B *ᵥ v)`. -/
theorem vecKron_mulVec {R : Type*} [CommSemiring R] {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R)
    (u : Fin c → R) (v : Fin d → R) :
    kronMat A B *ᵥ vecKron u v = vecKron (A *ᵥ u) (B *ᵥ v) := by
  ext k
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [vecKron_apply_finProdFinEquiv, mulVec]
  simp only [dotProduct, mulVec]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kronMat_apply_finProdFinEquiv, vecKron_apply_finProdFinEquiv, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    mul_mul_mul_comm (A i₁ j₁) (B i₂ j₂) (u j₁) (v j₂)

/-- Mixed-product law `(kronMat A₁ B₁) * (kronMat A₂ B₂) = kronMat (A₁ * A₂) (B₁ * B₂)`. -/
theorem kronMat_mul {R : Type*} [CommSemiring R] {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (A₁ : Matrix (Fin a₁) (Fin a₂) R) (B₁ : Matrix (Fin b₁) (Fin b₂) R)
    (A₂ : Matrix (Fin a₂) (Fin a₃) R) (B₂ : Matrix (Fin b₂) (Fin b₃) R) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  simp only [kronMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- Iterated right-associated Kronecker power `x^{⊗ p} : Fin (n ^ p) → R` of `x : Fin n → R`. -/
def kroneckerPowerVec {R : Type*} [MulOneClass R] {n : ℕ} (x : Fin n → R) :
    ∀ p : ℕ, Fin (n ^ p) → R
  | 0 => fun _ ↦ 1
  | p + 1 => vecKron (kroneckerPowerVec x p) x

/-- Zeroth Kronecker vector power `kroneckerPowerVec x 0 = fun _ ↦ 1`. -/
@[simp, grind =]
theorem kroneckerPowerVec_zero {R : Type*} [MulOneClass R] {n : ℕ} (x : Fin n → R) :
    kroneckerPowerVec x 0 = fun _ ↦ 1 := rfl

/-- Recursive step `kroneckerPowerVec x (p + 1) = vecKron (kroneckerPowerVec x p) x`. -/
@[simp, grind =]
theorem kroneckerPowerVec_succ {R : Type*} [MulOneClass R] {n : ℕ} (x : Fin n → R) (p : ℕ) :
    kroneckerPowerVec x (p + 1) = vecKron (kroneckerPowerVec x p) x := rfl

/-- Iterated right-associated Kronecker power `A^{⊗ p} : Matrix (Fin (m ^ p)) (Fin (n ^ p)) R`
of `A : Matrix (Fin m) (Fin n) R`. -/
def kroneckerPowerMat {R : Type*} [MulZeroOneClass R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    ∀ p : ℕ, Matrix (Fin (m ^ p)) (Fin (n ^ p)) R
  | 0 => (1 : Matrix (Fin 1) (Fin 1) R)
  | p + 1 => kronMat (kroneckerPowerMat A p) A

/-- Zeroth Kronecker matrix power `kroneckerPowerMat A 0 = 1`. -/
@[simp, grind =]
theorem kroneckerPowerMat_zero {R : Type*} [MulZeroOneClass R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerPowerMat A 0 = (1 : Matrix (Fin 1) (Fin 1) R) := rfl

/-- Recursive step `kroneckerPowerMat A (p + 1) = kronMat (kroneckerPowerMat A p) A`. -/
@[simp, grind =]
theorem kroneckerPowerMat_succ {R : Type*} [MulZeroOneClass R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (p : ℕ) :
    kroneckerPowerMat A (p + 1) = kronMat (kroneckerPowerMat A p) A := rfl

/-- The Kronecker matrix power of the identity matrix is the identity matrix. -/
@[simp]
theorem kroneckerPowerMat_one {R : Type*} [MulZeroOneClass R] (n p : ℕ) :
    kroneckerPowerMat (1 : Matrix (Fin n) (Fin n) R) p = 1 := by
  induction p with
  | zero => ext i j; fin_cases i; fin_cases j; rfl
  | succ p ih =>
    change kronMat (kroneckerPowerMat (1 : Matrix (Fin n) (Fin n) R) p) 1 = 1
    rw [ih, kronMat_one_one]; rfl

/-- Multiplicativity
`kroneckerPowerMat (A * B) p = kroneckerPowerMat A p * kroneckerPowerMat B p`. -/
theorem kroneckerPowerMat_mul {R : Type*} [CommSemiring R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (p : ℕ) :
    kroneckerPowerMat (A * B) p = kroneckerPowerMat A p * kroneckerPowerMat B p := by
  induction p with
  | zero =>
    ext i j; fin_cases i; fin_cases j
    change (1 : Matrix (Fin 1) (Fin 1) R) 0 0 =
      ((1 : Matrix (Fin 1) (Fin 1) R) * (1 : Matrix (Fin 1) (Fin 1) R)) 0 0
    simp
  | succ p ih =>
    change kronMat (kroneckerPowerMat (A * B) p) (A * B) =
      kronMat (kroneckerPowerMat A p) A * kronMat (kroneckerPowerMat B p) B
    rw [ih, kronMat_mul]

/-- Mixed-product compatibility
`(kroneckerPowerMat A p) *ᵥ (kroneckerPowerVec x p) = kroneckerPowerVec (A *ᵥ x) p`. -/
theorem kroneckerPowerMat_mulVec {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) (p : ℕ) :
    kroneckerPowerMat A p *ᵥ kroneckerPowerVec x p = kroneckerPowerVec (A *ᵥ x) p := by
  induction p with
  | zero =>
    ext i; fin_cases i
    change ((1 : Matrix (Fin 1) (Fin 1) R) *ᵥ (fun _ ↦ (1 : R))) 0 = 1
    simp [mulVec, dotProduct]
  | succ p ih =>
    change kronMat (kroneckerPowerMat A p) A *ᵥ vecKron (kroneckerPowerVec x p) x =
      vecKron (kroneckerPowerVec (A *ᵥ x) p) (A *ᵥ x)
    rw [vecKron_mulVec, ih]

/-- Lexicographic bijection `(Fin p → Fin n) ≃ Fin (n ^ p)` matching right-associated Kronecker
powers. -/
def finTupleProdEquiv (n : ℕ) : ∀ p : ℕ, (Fin p → Fin n) ≃ Fin (n ^ p)
  | 0 => Equiv.ofUnique (Fin 0 → Fin n) (Fin 1)
  | p + 1 =>
    ((Fin.succFunEquiv (Fin n) p).trans
      ((finTupleProdEquiv n p).prodCongr (Equiv.refl (Fin n)))).trans
      finProdFinEquiv

/-- Entrywise product formula for `Matrix.kroneckerPowerVec` along `Matrix.finTupleProdEquiv`. -/
theorem kroneckerPowerVec_apply_finTupleProdEquiv {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → R) :
    ∀ (p : ℕ) (v : Fin p → Fin n),
      kroneckerPowerVec x p (finTupleProdEquiv n p v) = ∏ i : Fin p, x (v i)
  | 0, _ => by simp [finTupleProdEquiv]
  | p + 1, v => by
    change vecKron (kroneckerPowerVec x p) x
        (finProdFinEquiv (finTupleProdEquiv n p (fun i ↦ v i.castSucc), v (Fin.last p))) = _
    rw [vecKron_apply_finProdFinEquiv, kroneckerPowerVec_apply_finTupleProdEquiv x p,
      Fin.prod_univ_castSucc]

/-- Bridge between `Matrix.kroneckerPowerMat` and `Matrix.kroneckerPower` from
`TauCeti.LinearAlgebra.Matrix.Kronecker.Power`. -/
theorem kroneckerPowerMat_eq_reindex {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    ∀ p : ℕ,
      kroneckerPowerMat A p =
        Matrix.reindex (finTupleProdEquiv m p) (finTupleProdEquiv n p) (A.kroneckerPower (Fin p))
  | 0 => by
    ext i j; fin_cases i; fin_cases j
    change (1 : Matrix (Fin 1) (Fin 1) R) 0 0 =
      Matrix.reindex (finTupleProdEquiv m 0) (finTupleProdEquiv n 0) (A.kroneckerPower (Fin 0)) 0 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerPower_apply]
    simp
  | p + 1 => by
    rw [kroneckerPowerMat_succ, kroneckerPowerMat_eq_reindex A p]
    ext r c
    obtain ⟨v, rfl⟩ := (finTupleProdEquiv m (p + 1)).surjective r
    obtain ⟨u, rfl⟩ := (finTupleProdEquiv n (p + 1)).surjective c
    change kronMat
        (Matrix.reindex (finTupleProdEquiv m p) (finTupleProdEquiv n p)
          (A.kroneckerPower (Fin p))) A
        (finProdFinEquiv (finTupleProdEquiv m p (fun i ↦ v i.castSucc), v (Fin.last p)))
        (finProdFinEquiv (finTupleProdEquiv n p (fun i ↦ u i.castSucc), u (Fin.last p))) = _
    rw [kronMat_apply_finProdFinEquiv]
    simp [Matrix.reindex_apply, Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc]

end KroneckerPowers

/-! ### 3. Lexicographic monomial base vector and multi-index representations -/

section MonomialVec

private lemma monomialAppend_castAdd {α : Type*} {n p : ℕ}
    (u : Fin (monomialDim (n + 1) p) → α)
    (v : Fin (monomialDim n (p + 1)) → α)
    (i : Fin (monomialDim (n + 1) p)) :
    ((Fin.append u v) ∘ finCongr (monomialDim_succ_succ n p))
      ((finCongr (monomialDim_succ_succ n p)).symm (Fin.castAdd _ i)) = u i := by
  simp

private lemma monomialAppend_natAdd {α : Type*} {n p : ℕ}
    (u : Fin (monomialDim (n + 1) p) → α)
    (v : Fin (monomialDim n (p + 1)) → α)
    (i : Fin (monomialDim n (p + 1))) :
    ((Fin.append u v) ∘ finCongr (monomialDim_succ_succ n p))
      ((finCongr (monomialDim_succ_succ n p)).symm (Fin.natAdd _ i)) = v i := by
  simp

/-- Lexicographic monomial base vector $x^{[p]} : \mathrm{Fin}(\sigma(n, p)) \to R$ of degree-`p`
monomials in `x : Fin n → R`, ordered with monomials containing `x 0` (`x 0 * x^{[p-1]}`)
preceding monomials in `Fin.tail x` (`(Fin.tail x)^{[p]}`). -/
def monomialVec {R : Type*} [MulOneClass R] :
    ∀ {n : ℕ}, (Fin n → R) → ∀ p : ℕ, Fin (monomialDim n p) → R
  | 0, _, 0 => fun _ ↦ 1
  | 0, _, _ + 1 => fun k ↦ Fin.elim0 k
  | _ + 1, _, 0 => fun _ ↦ 1
  | n + 1, x, p + 1 =>
    (Fin.append (fun k ↦ x 0 * monomialVec x p k) (monomialVec (Fin.tail x) (p + 1))) ∘
      finCongr (monomialDim_succ_succ n p)

/-- Base value of `Matrix.monomialVec` at `n = 0, p = 0`. -/
@[simp, grind =]
theorem monomialVec_zero_zero {R : Type*} [MulOneClass R] (x : Fin 0 → R) :
    monomialVec x 0 = fun _ ↦ 1 := by
  rw [monomialVec.eq_1]

/-- Base value of `Matrix.monomialVec` at `n = 0, p + 1`. -/
@[simp, grind =]
theorem monomialVec_zero_succ {R : Type*} [MulOneClass R] (x : Fin 0 → R) (p : ℕ) :
    monomialVec x (p + 1) = fun k ↦ Fin.elim0 k := by
  rw [monomialVec.eq_2]; rfl

/-- Base value of `Matrix.monomialVec` at `n + 1, p = 0`. -/
@[simp, grind =]
theorem monomialVec_succ_zero {R : Type*} [MulOneClass R] {n : ℕ} (x : Fin (n + 1) → R) :
    monomialVec x 0 = fun _ ↦ 1 := by
  rw [monomialVec.eq_3]

/-- Recursive block decomposition of `Matrix.monomialVec x (p + 1)`. -/
@[simp, grind =]
theorem monomialVec_succ_succ {R : Type*} [MulOneClass R] {n : ℕ}
    (x : Fin (n + 1) → R) (p : ℕ) :
    monomialVec x (p + 1) =
      (Fin.append (fun k ↦ x 0 * monomialVec x p k) (monomialVec (Fin.tail x) (p + 1))) ∘
        finCongr (monomialDim_succ_succ n p) := by
  rw [monomialVec.eq_4]

/-- Degree-zero monomial vector `monomialVec x 0 = fun _ ↦ 1`. -/
@[simp]
theorem monomialVec_zero_right {R : Type*} [MulOneClass R] {n : ℕ} (x : Fin n → R) :
    monomialVec x 0 = fun _ ↦ 1 := by
  cases n
  · exact monomialVec_zero_zero x
  · exact monomialVec_succ_zero x

/-- Degree-one monomial vector `monomialVec x 1` reproduces the coordinates of `x`. -/
theorem monomialVec_one {R : Type*} [MulOneClass R] :
    ∀ {n : ℕ} (x : Fin n → R) (k : Fin (monomialDim n 1)),
      monomialVec x 1 k = x (finCongr (monomialDim_one_right n) k)
  | 0, _, k => Fin.elim0 k
  | n + 1, x, k => by
    obtain ⟨k', rfl⟩ := (finCongr (monomialDim_succ_succ n 0)).symm.surjective k
    rw [monomialVec.eq_4]
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k'
    · rw [monomialAppend_castAdd]
      simp only [monomialVec_succ_zero, mul_one]
      have hk1 : k₁.val = 0 := by
        have hdim := monomialDim_succ_zero n
        have := k₁.isLt
        omega
      congr 1
      refine Fin.ext ?_
      change 0 = k₁.val
      exact hk1.symm
    · rw [monomialAppend_natAdd, monomialVec_one (Fin.tail x) k₂]
      simp only [Fin.tail]
      congr 1
      refine Fin.ext ?_
      change k₂.val + 1 = monomialDim (n + 1) 0 + k₂.val
      rw [monomialDim_succ_zero, Nat.add_comm]

/-- Nondecreasing `p`-tuple of variable indices corresponding to the `k`-th entry of
`Matrix.monomialVec x p`. -/
def monomialIndices : ∀ (n p : ℕ), Fin (monomialDim n p) → Fin p → Fin n
  | 0, 0 => fun _ ↦ finZeroElim
  | 0, _ + 1 => fun k ↦ Fin.elim0 k
  | _ + 1, 0 => fun _ ↦ finZeroElim
  | n + 1, p + 1 =>
    (Fin.append
      (fun k ↦ Fin.cons 0 (monomialIndices (n + 1) p k))
      (fun k ↦ Fin.succ ∘ monomialIndices n (p + 1) k)) ∘
      finCongr (monomialDim_succ_succ n p)

/-- Every entry of `Matrix.monomialVec x p` is a product of `p` coordinates of `x`. -/
theorem monomialVec_eq_prod {R : Type*} [CommMonoid R] :
    ∀ {n : ℕ} (x : Fin n → R) (p : ℕ) (k : Fin (monomialDim n p)),
      monomialVec x p k = ∏ i : Fin p, x (monomialIndices n p k i)
  | 0, x, 0, k => by rw [monomialVec_zero_zero]; simp
  | 0, _, _ + 1, k => Fin.elim0 k
  | _ + 1, x, 0, k => by rw [monomialVec_succ_zero]; simp
  | n + 1, x, p + 1, k => by
    obtain ⟨k', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k
    rw [monomialVec.eq_4, monomialIndices.eq_4]
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k'
    · rw [monomialAppend_castAdd, monomialAppend_castAdd, monomialVec_eq_prod x p k₁,
        Fin.prod_univ_succ]
      rfl
    · rw [monomialAppend_natAdd, monomialAppend_natAdd, monomialVec_eq_prod (Fin.tail x) (p + 1) k₂]
      rfl

/-- Each index tuple `monomialIndices n p k` is monotone (nondecreasing). -/
theorem monotone_monomialIndices :
    ∀ (n p : ℕ) (k : Fin (monomialDim n p)), Monotone (monomialIndices n p k)
  | 0, 0, _ => fun i ↦ Fin.elim0 i
  | 0, _ + 1, k => Fin.elim0 k
  | _ + 1, 0, _ => fun i ↦ Fin.elim0 i
  | n + 1, p + 1, k => by
    obtain ⟨k', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k
    rw [monomialIndices.eq_4]
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k'
    · rw [monomialAppend_castAdd]
      intro i j hij
      rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (Fin.le_def.mp hij) (by simp)
      · exact monotone_monomialIndices (n + 1) p k₁ (Nat.succ_le_succ_iff.mp hij)
    · rw [monomialAppend_natAdd]
      exact fun i j hij ↦ Fin.succ_le_succ_iff.mpr (monotone_monomialIndices n (p + 1) k₂ hij)

/-- `monomialIndices n p` orders index tuples strictly in lexicographic order. -/
theorem strictMono_lex_monomialIndices :
    ∀ (n p : ℕ) {k₁ k₂ : Fin (monomialDim n p)}, k₁ < k₂ →
      ∃ i : Fin p,
        (∀ j < i, monomialIndices n p k₁ j = monomialIndices n p k₂ j) ∧
          monomialIndices n p k₁ i < monomialIndices n p k₂ i
  | 0, 0, k₁, k₂, hk => by fin_cases k₁; fin_cases k₂; exact absurd hk (lt_irrefl _)
  | 0, _ + 1, k₁, _, _ => Fin.elim0 k₁
  | _ + 1, 0, k₁, k₂, hk => by fin_cases k₁; fin_cases k₂; exact absurd hk (lt_irrefl _)
  | n + 1, p + 1, k₁, k₂, hk => by
    obtain ⟨k₁', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k₁
    obtain ⟨k₂', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k₂
    rw [monomialIndices.eq_4]
    revert hk
    refine Fin.addCases (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) k₁' <;>
      refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) k₂' <;>
      intro hk
    · rw [monomialAppend_castAdd, monomialAppend_castAdd]
      have ha : a₁ < a₂ := hk
      obtain ⟨i, hlt, hi⟩ := strictMono_lex_monomialIndices (n + 1) p ha
      refine ⟨i.succ, fun j hj ↦ ?_, ?_⟩
      · rcases j with ⟨_ | j, hj'⟩
        · rfl
        · exact hlt ⟨j, Nat.succ_lt_succ_iff.mp hj'⟩ (Nat.succ_lt_succ_iff.mp hj)
      · simp only [Fin.cons_succ]; exact hi
    · rw [monomialAppend_castAdd, monomialAppend_natAdd]
      exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), Fin.succ_pos _⟩
    · change monomialDim (n + 1) p + b₁.val < a₂.val at hk
      omega
    · rw [monomialAppend_natAdd, monomialAppend_natAdd]
      have hb : b₁ < b₂ := Fin.lt_def.mpr (by
        change monomialDim (n + 1) p + b₁.val < monomialDim (n + 1) p + b₂.val at hk
        omega)
      obtain ⟨i, hlt, hi⟩ := strictMono_lex_monomialIndices n (p + 1) hb
      refine ⟨i, fun j hj ↦ ?_, ?_⟩
      · simp only [Function.comp_apply, hlt j hj]
      · simp only [Function.comp_apply, Fin.succ_lt_succ_iff, hi]

/-- Exponent multi-index `Fin n → ℕ` corresponding to the `k`-th entry of
`Matrix.monomialVec x p`. -/
def monomialExponents : ∀ (n p : ℕ), Fin (monomialDim n p) → Fin n → ℕ
  | 0, 0 => fun _ ↦ finZeroElim
  | 0, _ + 1 => fun k ↦ Fin.elim0 k
  | _ + 1, 0 => fun _ _ ↦ 0
  | n + 1, p + 1 =>
    (Fin.append
      (fun k ↦ Fin.cons (monomialExponents (n + 1) p k 0 + 1)
        (Fin.tail (monomialExponents (n + 1) p k)))
      (fun k ↦ Fin.cons 0 (monomialExponents n (p + 1) k))) ∘
      finCongr (monomialDim_succ_succ n p)

/-- Degree-zero value `monomialExponents (n + 1) 0 = fun _ _ ↦ 0`. -/
@[simp, grind =]
theorem monomialExponents_succ_zero (n : ℕ) :
    monomialExponents (n + 1) 0 = fun _ _ ↦ 0 := by
  rw [monomialExponents.eq_3]

/-- Recursive block decomposition of `Matrix.monomialExponents (n + 1) (p + 1)`. -/
@[simp, grind =]
theorem monomialExponents_succ_succ (n p : ℕ) :
    monomialExponents (n + 1) (p + 1) =
      (Fin.append
        (fun k ↦ Fin.cons (monomialExponents (n + 1) p k 0 + 1)
          (Fin.tail (monomialExponents (n + 1) p k)))
        (fun k ↦ Fin.cons 0 (monomialExponents n (p + 1) k))) ∘
        finCongr (monomialDim_succ_succ n p) := by
  rw [monomialExponents.eq_4]

/-- Injectivity of `Matrix.monomialExponents n p`: distinct entries of `Matrix.monomialVec x p`
have distinct exponent multi-indices. -/
theorem monomialExponents_injective :
    ∀ n p : ℕ, Function.Injective (monomialExponents n p)
  | 0, 0, k₁, k₂, _ => by fin_cases k₁; fin_cases k₂; rfl
  | 0, _ + 1, k₁, _, _ => Fin.elim0 k₁
  | _ + 1, 0, k₁, k₂, _ => by fin_cases k₁; fin_cases k₂; rfl
  | n + 1, p + 1, k₁, k₂, h => by
    obtain ⟨k₁', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k₁
    obtain ⟨k₂', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k₂
    rw [monomialExponents.eq_4] at h
    revert h
    refine Fin.addCases (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) k₁' <;>
      refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) k₂' <;>
      intro h
    · rw [monomialAppend_castAdd, monomialAppend_castAdd] at h
      have h0 : monomialExponents (n + 1) p a₁ 0 = monomialExponents (n + 1) p a₂ 0 :=
        Nat.succ.inj (congrFun h 0)
      have ha : monomialExponents (n + 1) p a₁ = monomialExponents (n + 1) p a₂ := by
        ext j; rcases j with ⟨_ | j, hj⟩
        · exact h0
        · have hj' := congrFun h (⟨j, by omega⟩ : Fin n).succ
          exact hj'
      rw [monomialExponents_injective (n + 1) p ha]
    · rw [monomialAppend_castAdd, monomialAppend_natAdd] at h
      exact absurd (congrFun h 0) (Nat.succ_ne_zero _)
    · rw [monomialAppend_natAdd, monomialAppend_castAdd] at h
      exact absurd (congrFun h 0).symm (Nat.succ_ne_zero _)
    · rw [monomialAppend_natAdd, monomialAppend_natAdd] at h
      have hb : b₁ = b₂ :=
        monomialExponents_injective n (p + 1) (funext fun j ↦ congrFun h j.succ)
      subst hb
      rfl

/-- Product-of-powers formula `monomialVec x p k = ∏ j : Fin n, x j ^ monomialExponents n p k j`
over any commutative monoid `R`. -/
theorem monomialVec_eq_prod_pow {R : Type*} [CommMonoid R] :
    ∀ {n : ℕ} (x : Fin n → R) (p : ℕ) (k : Fin (monomialDim n p)),
      monomialVec x p k = ∏ j : Fin n, x j ^ monomialExponents n p k j
  | 0, x, 0, k => by rw [monomialVec_zero_zero]; simp
  | 0, _, _ + 1, k => Fin.elim0 k
  | _ + 1, x, 0, k => by rw [monomialVec_succ_zero, monomialExponents.eq_3]; simp
  | n + 1, x, p + 1, k => by
    obtain ⟨k', rfl⟩ := (finCongr (monomialDim_succ_succ n p)).symm.surjective k
    rw [monomialVec.eq_4, monomialExponents.eq_4]
    refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k'
    · rw [monomialAppend_castAdd, monomialAppend_castAdd, monomialVec_eq_prod_pow x p k₁,
        Fin.prod_univ_succ (fun j ↦ x j ^ monomialExponents (n + 1) p k₁ j), Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, pow_succ', mul_assoc]
    · rw [monomialAppend_natAdd, monomialAppend_natAdd,
        monomialVec_eq_prod_pow (Fin.tail x) (p + 1) k₂, Fin.prod_univ_succ]
      simp [Fin.tail]

end MonomialVec

end Matrix
