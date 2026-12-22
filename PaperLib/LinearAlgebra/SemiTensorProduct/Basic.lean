module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

/-!
# Lexicographic Kronecker Product, Left Semi-Tensor Product, and Swap Matrices

Algebraic complements for `PaperLib.Matrix.kroneckerReindex` (from
`PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker`) and `Matrix.vecKronecker` (from
`TensorProduct.OuterProduct`), left semi-tensor product (STP) of matrices over semirings and
commutative rings, vector pseudo-commutativity, and Cheng swap matrices bridged directly to
`Matrix.kronecker` and `Matrix.kroneckerComm`.

## Main declarations

* Complements for `PaperLib.Matrix.kroneckerReindex` and `Matrix.vecKronecker`:
  `Matrix.kroneckerReindex_assoc`, `Matrix.kroneckerReindex_one_mul`,
  `Matrix.mul_kroneckerReindex_one`, `Matrix.kroneckerReindex_mulVec_vecKronecker`,
  `Matrix.vecKronecker_vecMul_kroneckerReindex`, `Matrix.det_kroneckerReindex`,
  `Matrix.isUnit_kroneckerReindex`, `Matrix.kroneckerReindex_inv`.
* `Matrix.semiTensor`: left semi-tensor product `A ⋉ B`, reductions, associativity, and inverses.
* `Matrix.stpColMat`, `Matrix.stpRowMat`: vector embeddings, pseudo-commutativity, and vector STP.
* `Matrix.stpSwapMatrix`, `Matrix.stpSwapMatrixSq`: rectangular and square Cheng swap matrices.
* Concrete `Fin 2` / `Fin 3` non-vacuity and sharpness witnesses.

## References

* Yingzhe Jia, Daizhan Cheng, Jun-e Feng, *State Feedback Stabilization of Generic Logic Systems
  via Ledley Antecedence Solution*, arXiv:2011.13103 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (kroneckerReindex kroneckerReindex_def kroneckerReindex_apply
  kroneckerReindex_apply_finProdFinEquiv kroneckerReindex_zero_left kroneckerReindex_one_one
  kroneckerReindex_mul kroneckerReindex_add_left smul_kroneckerReindex)

open scoped Kronecker

/-! ### 1. Private index, reindexing, and arithmetic helpers -/

section Helpers
variable {a a' a'' b b' b'' c c' : ℕ} {R : Type*}
private lemma finProdFinEquiv_assoc (m n p : ℕ) (i : Fin m) (j : Fin n) (k : Fin p) :
    finCongr (Nat.mul_assoc m n p) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv]; dsimp; ring

private lemma reindex_finCongr_mul [Semiring R] (ha : a = a') (hb : b = b') (hc : c = c')
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R) :
    reindex (finCongr ha) (finCongr hc) (M * N) =
      reindex (finCongr ha) (finCongr hb) M * reindex (finCongr hb) (finCongr hc) N := by
  subst ha hb hc; rfl

private lemma reindex_finCongr_comp (ha1 : a = a') (ha2 : a' = a'') (hb1 : b = b') (hb2 : b' = b'')
    (M : Matrix (Fin a) (Fin b) R) :
    reindex (finCongr ha2) (finCongr hb2) (reindex (finCongr ha1) (finCongr hb1) M) =
      reindex (finCongr (ha1.trans ha2)) (finCongr (hb1.trans hb2)) M := by
  subst ha1 ha2 hb1 hb2; rfl

private lemma reindex_finCongr_transpose (ha : a = a') (hb : b = b')
    (M : Matrix (Fin a) (Fin b) R) :
    (reindex (finCongr ha) (finCongr hb) M)ᵀ = reindex (finCongr hb) (finCongr ha) Mᵀ := by
  subst ha hb; rfl

private lemma reindex_finCongr_one [Zero R] [One R] (h : a = b) :
    reindex (finCongr h) (finCongr h) (1 : Matrix (Fin a) (Fin a) R) = 1 := by subst h; rfl
end Helpers

private lemma stp_assoc_factors (n p q r : ℕ) :
    (Nat.lcm n p / n) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      Nat.lcm n (p * (Nat.lcm q r / q)) / n ∧
    (Nat.lcm n p / p) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      (Nat.lcm q r / q) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) ∧
    Nat.lcm (q * (Nat.lcm n p / p)) r / r =
      (Nat.lcm q r / r) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) := by
  by_cases hn : n = 0; · subst hn; simp
  by_cases hp : p = 0; · subst hp; simp
  by_cases hq : q = 0; · subst hq; simp
  by_cases hr : r = 0; · subst hr; simp
  set a₁ := Nat.lcm n p / n; set b₁ := Nat.lcm n p / p; set q₁ := q * b₁
  set kL := Nat.lcm q₁ r / q₁; set sL := Nat.lcm q₁ r / r; set c₁ := Nat.lcm q r / q
  set d₁ := Nat.lcm q r / r; set p₁ := p * c₁; set kR := Nat.lcm n p₁ / p₁
  let dL x y := Nat.mul_div_cancel' (Nat.dvd_lcm_left x y)
  let dR x y := Nat.mul_div_cancel' (Nat.dvd_lcm_right x y)
  have hcore : p * Nat.lcm q₁ r = q * Nat.lcm n p₁ := calc
    p * Nat.lcm (q * b₁) r = Nat.lcm (p * (q * b₁)) (p * r) := (Nat.lcm_mul_left _ _ _).symm
    _ = Nat.lcm (q * Nat.lcm n p) (p * r) := by rw [mul_left_comm, dR n p]
    _ = Nat.lcm (Nat.lcm (q * n) (q * p)) (p * r) := by rw [← Nat.lcm_mul_left]
    _ = Nat.lcm (q * n) (Nat.lcm (p * q) (p * r)) := by rw [Nat.lcm_assoc, mul_comm q p]
    _ = Nat.lcm (q * n) (p * (q * c₁)) := by rw [Nat.lcm_mul_left, ← dL q r]
    _ = q * Nat.lcm n (p * c₁) := by rw [mul_left_comm p q, Nat.lcm_mul_left]
  have hmid : b₁ * kL = c₁ * kR :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)) <| calc
      p * q * (b₁ * kL) = p * (q₁ * kL) := by dsimp [q₁]; ring
      _ = q * (p₁ * kR) := by rw [dL q₁ r, hcore, ← dR n p₁]
      _ = p * q * (c₁ * kR) := by dsimp [p₁]; ring
  refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) ?_, hmid,
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hr)) ?_⟩
  · calc n * (a₁ * kL) = (n * a₁) * kL := by ring
      _ = p * (b₁ * kL) := by rw [dL n p, ← dR n p]; ring
      _ = p₁ * kR := by rw [hmid]; dsimp [p₁]; ring
      _ = n * (Nat.lcm n p₁ / n) := (dR n p₁).trans (dL n p₁).symm
  · calc p * r * sL = p * (r * sL) := by ring
      _ = q * (p₁ * kR) := by rw [dR q₁ r, hcore, ← dR n p₁]
      _ = p * ((q * c₁) * kR) := by dsimp [p₁]; ring
      _ = p * r * (d₁ * kR) := by rw [dL q r, ← dR q r]; ring

/-! ### 2. Algebraic complements for `PaperLib.Matrix.kroneckerReindex` and `Matrix.vecKronecker` -/

section KroneckerReindexAlgebra
variable {m n p q r s k : ℕ} {S R : Type*}
/-- Bridge from `PaperLib.Matrix.kroneckerReindex` to `Matrix.submatrix` of `A ⊗ₖ B`. -/
theorem kroneckerReindex_eq_submatrix_kronecker [Mul R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) :
    kroneckerReindex A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [kroneckerReindex_def]; rfl

@[simp, grind =] theorem vecKronecker_zero_left [MulZeroClass R] (y : Fin n → R) :
    vecKronecker (0 : Fin m → R) y = 0 := by ext k; simp

@[simp, grind =] theorem vecKronecker_zero_right [MulZeroClass R] (x : Fin m → R) :
    vecKronecker x (0 : Fin n → R) = 0 := by ext k; simp

/-- Left additivity of `Matrix.vecKronecker`. -/
theorem vecKronecker_add_left [Distrib R] (x₁ x₂ : Fin m → R) (y : Fin n → R) :
    vecKronecker (x₁ + x₂) y = vecKronecker x₁ y + vecKronecker x₂ y := by ext k; simp [add_mul]

/-- Right additivity of `Matrix.vecKronecker`. -/
theorem vecKronecker_add_right [Distrib R] (x : Fin m → R) (y₁ y₂ : Fin n → R) :
    vecKronecker x (y₁ + y₂) = vecKronecker x y₁ + vecKronecker x y₂ := by ext k; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.vecKronecker`. -/
theorem vecKronecker_smul_left [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (x : Fin m → R) (y : Fin n → R) :
    vecKronecker (c • x) y = c • vecKronecker x y := by ext k; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.vecKronecker`. -/
theorem vecKronecker_smul_right [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (x : Fin m → R) (y : Fin n → R) :
    vecKronecker x (c • y) = c • vecKronecker x y := by ext k; simp [mul_smul_comm]

@[simp, grind =] theorem transpose_kroneckerReindex [Mul R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    (kroneckerReindex A B)ᵀ = kroneckerReindex Aᵀ Bᵀ := by ext i j; simp

/-- Associativity of `PaperLib.Matrix.kroneckerReindex` up to `finCongr (Nat.mul_assoc _ _ _)`. -/
theorem kroneckerReindex_assoc [Semigroup R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin r) (Fin s) R) :
    reindex (finCongr (Nat.mul_assoc m p r)) (finCongr (Nat.mul_assoc n q s))
      (kroneckerReindex (kroneckerReindex A B) C) =
      kroneckerReindex A (kroneckerReindex B C) := by
  ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨i₂a, i₂b⟩, rfl⟩ := finProdFinEquiv.surjective i₂
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨j₂a, j₂b⟩, rfl⟩ := finProdFinEquiv.surjective j₂
  rw [reindex_apply, submatrix_apply, (Equiv.symm_apply_eq _).mpr
    (finProdFinEquiv_assoc m p r i₁ i₂a i₂b).symm, (Equiv.symm_apply_eq _).mpr
    (finProdFinEquiv_assoc n q s j₁ j₂a j₂b).symm, kroneckerReindex_apply_finProdFinEquiv,
    kroneckerReindex_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv,
    kroneckerReindex_apply_finProdFinEquiv, mul_assoc]

/-- Left mixed-product identity `(A ⊗ₗ I_k) * (B ⊗ₗ C) = (A * B) ⊗ₗ C` over any semiring `R`. -/
theorem kroneckerReindex_one_mul [Semiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin q) R) (C : Matrix (Fin k) (Fin s) R) :
    kroneckerReindex A (1 : Matrix (Fin k) (Fin k) R) * kroneckerReindex B C =
      kroneckerReindex (A * B) C := by
  ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv]
  simp only [kroneckerReindex_apply_finProdFinEquiv, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← mul_assoc, ← Finset.sum_mul, Matrix.mul_apply]

/-- Right mixed-product identity `(A ⊗ₗ B) * (I_n ⊗ₗ C) = A ⊗ₗ (B * C)` over any semiring `R`. -/
theorem mul_kroneckerReindex_one [Semiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin q) (Fin s) R) :
    kroneckerReindex A B * kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) C =
      kroneckerReindex A (B * C) := by
  ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right,
    kroneckerReindex_apply_finProdFinEquiv]
  simp only [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum,
    Matrix.mul_apply]

/-- Left action of `PaperLib.Matrix.kroneckerReindex A B` on `Matrix.vecKronecker x y`. -/
theorem kroneckerReindex_mulVec_vecKronecker [CommSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (x : Fin n → R) (y : Fin q → R) :
    kroneckerReindex A B *ᵥ vecKronecker x y = vecKronecker (A *ᵥ x) (B *ᵥ y) := by
  ext i; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [mulVec, dotProduct, vecKronecker_finProdFinEquiv]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [kroneckerReindex_apply_finProdFinEquiv, vecKronecker_finProdFinEquiv,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ mul_mul_mul_comm ..

/-- Right action of `PaperLib.Matrix.kroneckerReindex A B` on `Matrix.vecKronecker x y`. -/
theorem vecKronecker_vecMul_kroneckerReindex [CommSemiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (x : Fin m → R) (y : Fin p → R) :
    vecKronecker x y ᵥ* kroneckerReindex A B = vecKronecker (x ᵥ* A) (y ᵥ* B) := by
  rw [← mulVec_transpose, transpose_kroneckerReindex, kroneckerReindex_mulVec_vecKronecker,
    mulVec_transpose, mulVec_transpose]

/-- Determinant of `PaperLib.Matrix.kroneckerReindex A B` over any commutative ring `R`. -/
@[simp, grind =] theorem det_kroneckerReindex [CommRing R] (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin p) (Fin p) R) : (kroneckerReindex A B).det = A.det ^ p * B.det ^ m := by
  rw [kroneckerReindex_def, det_reindex_self, det_kronecker, Fintype.card_fin, Fintype.card_fin]

/-- Invertibility of `PaperLib.Matrix.kroneckerReindex A B` for invertible square matrices over
`CommRing R`. -/
theorem isUnit_kroneckerReindex [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin p) (Fin p) R} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (kroneckerReindex A B) := by
  rw [isUnit_iff_isUnit_det] at hA hB ⊢; rw [det_kroneckerReindex]
  exact (hA.pow p).mul (hB.pow m)

/-- Inverse of `PaperLib.Matrix.kroneckerReindex A B` for invertible square matrices over
`CommRing R`. -/
theorem kroneckerReindex_inv [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin p) (Fin p) R} (hA : IsUnit A) (hB : IsUnit B) :
    (kroneckerReindex A B)⁻¹ = kroneckerReindex A⁻¹ B⁻¹ := inv_eq_right_inv <| by
  rw [← kroneckerReindex_mul, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA),
    mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), kroneckerReindex_one_one]
end KroneckerReindexAlgebra

section KroneckerReindexHelpers
variable {m m' n n' a b k : ℕ} {R : Type*} [Semiring R]
private lemma reindex_kroneckerReindex_one_congr (h : a = b) (hm : m * a = m') (hn : n * a = n')
    (hm' : m * b = m') (hn' : n * b = n') (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn) (kroneckerReindex A (1 : Matrix (Fin a) _ R)) =
      reindex (finCongr hm') (finCongr hn') (kroneckerReindex A (1 : Matrix (Fin b) _ R)) := by
  subst h; rfl

private lemma reindex_kroneckerReindex_one_left (hm : m = m') (hn : n = n')
    (A : Matrix (Fin m) (Fin n) R) :
    kroneckerReindex (reindex (finCongr hm) (finCongr hn) A) (1 : Matrix (Fin k) (Fin k) R) =
      reindex (finCongr (by rw [hm])) (finCongr (by rw [hn]))
        (kroneckerReindex A (1 : Matrix (Fin k) _ R)) := by subst hm hn; rfl

private lemma reindex_kroneckerReindex_one_unit (hk : k = 1) (hm : m * k = m') (hn : n * k = n')
    (hm' : m = m') (hn' : n = n') (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn) (kroneckerReindex A (1 : Matrix (Fin k) _ R)) =
      reindex (finCongr hm') (finCongr hn') A := by
  subst hk hm' hn'; ext i j
  have h1 {c} (h : c * 1 = c) (u) : finProdFinEquiv.symm ((finCongr h).symm u) = (u, 0) := by
    rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv]
  rw [reindex_apply, submatrix_apply, kroneckerReindex_eq_submatrix_kronecker, submatrix_apply,
    kronecker_apply, h1 hm, h1 hn]; simp

private lemma reindex_kroneckerReindex_one_nested (hm : m * a * b = m') (hn : n * a * b = n')
    (A : Matrix (Fin m) (Fin n) R) :
    reindex (finCongr hm) (finCongr hn)
      (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin a) _ R)) (1 : Matrix (Fin b) _ R)) =
      reindex (finCongr (by rw [← mul_assoc, hm])) (finCongr (by rw [← mul_assoc, hn]))
        (kroneckerReindex A (1 : Matrix (Fin (a * b)) _ R)) := by
  rw [← kroneckerReindex_one_one (m := a) (n := b), ← kroneckerReindex_assoc, reindex_finCongr_comp]
end KroneckerReindexHelpers

/-! ### 3. Left semi-tensor product of matrices -/

section SemiTensor
variable {m m' n n' p p' q q' k t : ℕ} {S R : Type*} [Semiring R]
/-- Left semi-tensor product `A ⋉ B := (A ⊗ₗ I_{t/n}) * (B ⊗ₗ I_{t/p})` where `t = Nat.lcm n p`. -/
def semiTensor (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (m * (Nat.lcm n p / n))) (Fin (q * (Nat.lcm n p / p))) R :=
  kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *
    (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p)) _ R)).submatrix
      (Fin.cast ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans
        (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).symm)) id

/-- Definitional expansion of `Matrix.semiTensor`. -/
theorem semiTensor_def (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor A B = kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R) *
      (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p)) _ R)).submatrix
        (Fin.cast ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans
          (Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).symm)) id := by rfl

private lemma reindex_semiTensor_eq_mul (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (hm : m * (Nat.lcm n p / n) = m')
    (hq : q * (Nat.lcm n p / p) = q') (ht : Nat.lcm n p = t) :
    reindex (finCongr hm) (finCongr hq) (semiTensor A B) =
      reindex (finCongr hm) (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans ht))
        (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n)) _ R)) *
      reindex (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)).trans ht)) (finCongr hq)
        (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p)) _ R)) := by
  rw [semiTensor_def,
    reindex_finCongr_mul hm ((Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)).trans ht) hq]; rfl

private lemma semiTensor_reindex_left (hm : m = m') (hn : n = n')
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (reindex (finCongr hm) (finCongr hn) A) B =
      reindex (finCongr (by rw [hm, hn])) (finCongr (by rw [hn])) (semiTensor A B) := by
  subst hm hn; rfl

private lemma semiTensor_reindex_right (hp : p = p') (hq : q = q')
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor A (reindex (finCongr hp) (finCongr hq) B) =
      reindex (finCongr (by rw [hp])) (finCongr (by rw [hp, hq])) (semiTensor A B) := by
  subst hp hq; rfl

private lemma kroneckerReindex_semiTensor_one (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (hm : m * (Nat.lcm n p / n) * k = m')
    (hq : q * (Nat.lcm n p / p) * k = q') (ht : Nat.lcm n p * k = t) :
    reindex (finCongr hm) (finCongr hq)
      (kroneckerReindex (semiTensor A B) (1 : Matrix (Fin k) _ R)) =
      reindex (finCongr (by rw [← mul_assoc, hm]))
        (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left n p), ht]))
        (kroneckerReindex A (1 : Matrix (Fin (Nat.lcm n p / n * k)) _ R)) *
      reindex (finCongr (by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_right n p), ht]))
        (finCongr (by rw [← mul_assoc, hq]))
        (kroneckerReindex B (1 : Matrix (Fin (Nat.lcm n p / p * k)) _ R)) := by
  have heq : semiTensor A B = _ * _ := reindex_semiTensor_eq_mul A B rfl rfl rfl
  rw [show kroneckerReindex (semiTensor A B) (1 : Matrix (Fin k) _ R) = _ * _ by
      rw [heq, kroneckerReindex_one_mul], reindex_finCongr_mul hm ht hq,
    reindex_kroneckerReindex_one_left, reindex_kroneckerReindex_one_left, reindex_finCongr_comp,
    reindex_finCongr_comp, reindex_kroneckerReindex_one_nested, reindex_kroneckerReindex_one_nested]

@[simp, grind =] theorem semiTensor_zero_left (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (0 : Matrix (Fin m) (Fin n) R) B = 0 := by
  rw [semiTensor_def, kroneckerReindex_zero_left, Matrix.zero_mul]

@[simp, grind =] theorem semiTensor_zero_right (A : Matrix (Fin m) (Fin n) R) :
    semiTensor A (0 : Matrix (Fin p) (Fin q) R) = 0 := by ext i j; simp [semiTensor_def]

/-- Left additivity of `Matrix.semiTensor`. -/
theorem semiTensor_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (A₁ + A₂) B = semiTensor A₁ B + semiTensor A₂ B := by
  rw [semiTensor_def, semiTensor_def, semiTensor_def, kroneckerReindex_add_left, Matrix.add_mul]

/-- Right additivity of `Matrix.semiTensor`. -/
theorem semiTensor_add_right (A : Matrix (Fin m) (Fin n) R) (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    semiTensor A (B₁ + B₂) = semiTensor A B₁ + semiTensor A B₂ := by
  rw [semiTensor_def, semiTensor_def, semiTensor_def, kroneckerReindex_add_left, ← Matrix.mul_add]
  rfl

/-- Left scalar homogeneity of `Matrix.semiTensor`. -/
theorem smul_semiTensor [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (c • A) B = c • semiTensor A B := by
  rw [semiTensor_def, semiTensor_def, smul_kroneckerReindex, Matrix.smul_mul]

/-- Right scalar homogeneity of `Matrix.semiTensor`. -/
theorem semiTensor_smul [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (c : S) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor A (c • B) = c • semiTensor A B := by
  rw [semiTensor_def, semiTensor_def, smul_kroneckerReindex, ← Matrix.mul_smul]; rfl
end SemiTensor

section SemiTensorProps
variable {m n p q r s : ℕ} {R : Type*}
/-- Reduction of `Matrix.semiTensor` to classical matrix multiplication when `n = p ≠ 0`. -/
theorem semiTensor_eq_mul [Semiring R] (hn : n ≠ 0)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    reindex (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
      (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
      (semiTensor A B) = A * B := by
  have hk : Nat.lcm n n / n = 1 := by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hn)]
  rw [reindex_semiTensor_eq_mul A B _ _ (Nat.lcm_self n),
    reindex_kroneckerReindex_one_unit hk _ _ rfl rfl A,
    reindex_kroneckerReindex_one_unit hk _ _ rfl rfl B]; rfl

/-- Reduction of `Matrix.semiTensor` to `PaperLib.Matrix.kroneckerReindex A B` when `n = 1` and
`p ≠ 0`. -/
theorem semiTensor_of_cols_eq_one [Semiring R] (hp : p ≠ 0)
    (A : Matrix (Fin m) (Fin 1) R) (B : Matrix (Fin p) (Fin q) R) :
    reindex (finCongr (by simp : m * (Nat.lcm 1 p / 1) = m * p))
      (finCongr (by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hp), mul_one, one_mul] :
        q * (Nat.lcm 1 p / p) = 1 * q)) (semiTensor A B) = kroneckerReindex A B := by
  have hpp : Nat.lcm 1 p / p = 1 := by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hp)]
  rw [reindex_semiTensor_eq_mul A B _ _ (Nat.lcm_one_left p),
    reindex_kroneckerReindex_one_congr (by simp : Nat.lcm 1 p / 1 = p) _ _ rfl (one_mul p) A,
    reindex_kroneckerReindex_one_unit hpp _ _ rfl (one_mul q).symm B]
  ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hj1 : j₁ = 0 := Subsingleton.elim _ _; subst hj1
  have hj : Fin.cast (one_mul q) (finProdFinEquiv (0, j₂)) = j₂ := by ext; simp [finProdFinEquiv]
  have hk : ∀ k : Fin p, Fin.cast (one_mul p).symm k = finProdFinEquiv (0, k) := fun k ↦ by
    ext; simp [finProdFinEquiv]
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply,
    Fin.cast_refl, id_eq, hj, hk, kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Transpose reversal `(A ⋉ B)ᵀ = Bᵀ ⋉ Aᵀ` up to `finCongr` along `Nat.lcm_comm`. -/
theorem transpose_semiTensor [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    reindex (finCongr (by rw [Nat.lcm_comm] : q * (Nat.lcm n p / p) = q * (Nat.lcm p n / p)))
      (finCongr (by rw [Nat.lcm_comm] : m * (Nat.lcm n p / n) = m * (Nat.lcm p n / n)))
      (semiTensor A B)ᵀ = semiTensor Bᵀ Aᵀ := by
  have hBA : semiTensor Bᵀ Aᵀ = _ * _ := reindex_semiTensor_eq_mul Bᵀ Aᵀ rfl rfl rfl
  rw [← reindex_finCongr_transpose, reindex_semiTensor_eq_mul A B _ _ (Nat.lcm_comm n p),
    transpose_mul, reindex_finCongr_transpose, reindex_finCongr_transpose,
    transpose_kroneckerReindex, transpose_kroneckerReindex, transpose_one, transpose_one, hBA,
    reindex_kroneckerReindex_one_congr
      (by rw [Nat.lcm_comm] : Nat.lcm n p / p = Nat.lcm p n / p)
      _ _ rfl (Nat.mul_div_cancel' (Nat.dvd_lcm_left p n)) Bᵀ,
    reindex_kroneckerReindex_one_congr
      (by rw [Nat.lcm_comm] : Nat.lcm n p / n = Nat.lcm p n / n)
      _ _ (Nat.mul_div_cancel' (Nat.dvd_lcm_right p n)) rfl Aᵀ]

/-- Reduction of `Matrix.semiTensor` to `PaperLib.Matrix.kroneckerReindex B A` when `p = 1` and
`n ≠ 0`. -/
theorem semiTensor_of_rows_eq_one [CommSemiring R] (hn : n ≠ 0)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin 1) (Fin q) R) :
    reindex (finCongr (by rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one,
        one_mul] : m * (Nat.lcm n 1 / n) = 1 * m))
      (finCongr (by simp : q * (Nat.lcm n 1 / 1) = q * n)) (semiTensor A B) =
      kroneckerReindex B A := by
  have h := semiTensor_of_cols_eq_one hn Bᵀ Aᵀ
  rw [← transpose_semiTensor A B, reindex_finCongr_comp] at h
  simpa only [reindex_finCongr_transpose, transpose_transpose, transpose_kroneckerReindex] using
    congrArg Matrix.transpose h

/-- Canonical row-dimension equality for associativity of `Matrix.semiTensor`. -/
theorem semiTensor_assoc_row_eq (m n p q r : ℕ) :
    m * (Nat.lcm n p / n) * (Nat.lcm (q * (Nat.lcm n p / p)) r / (q * (Nat.lcm n p / p))) =
      m * (Nat.lcm n (p * (Nat.lcm q r / q)) / n) := by
  rw [mul_assoc, (stp_assoc_factors n p q r).1]

/-- Canonical column-dimension equality for associativity of `Matrix.semiTensor`. -/
theorem semiTensor_assoc_col_eq (n p q r s : ℕ) :
    s * (Nat.lcm (q * (Nat.lcm n p / p)) r / r) =
      s * (Nat.lcm q r / r) * (Nat.lcm n (p * (Nat.lcm q r / q)) / (p * (Nat.lcm q r / q))) := by
  rw [mul_assoc, (stp_assoc_factors n p q r).2.2]

/-- Associativity of `Matrix.semiTensor` over any semiring `R`, unconditional for all dimensions. -/
theorem semiTensor_assoc [Semiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (C : Matrix (Fin r) (Fin s) R) :
    reindex (finCongr (semiTensor_assoc_row_eq m n p q r))
      (finCongr (semiTensor_assoc_col_eq n p q r s))
      (semiTensor (semiTensor A B) C) = semiTensor A (semiTensor B C) := by
  obtain ⟨hA_fac, hB_fac, hC_fac⟩ := stp_assoc_factors n p q r
  set q₁ := q * (Nat.lcm n p / p); set p₁ := p * (Nat.lcm q r / q)
  have ht1 : Nat.lcm n p * (Nat.lcm q₁ r / q₁) = Nat.lcm n p₁ := by
    rw [← Nat.mul_div_cancel' (Nat.dvd_lcm_left n p), mul_assoc, hA_fac,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left n p₁)]
  have ht2 : Nat.lcm q r * (Nat.lcm n p₁ / p₁) = Nat.lcm q₁ r := by
    rw [← Nat.mul_div_cancel' (Nat.dvd_lcm_left q r), mul_assoc, ← hB_fac, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_lcm_left q₁ r)]
  have hR : semiTensor A (semiTensor B C) = _ * _ := reindex_semiTensor_eq_mul A _ rfl rfl rfl
  rw [reindex_semiTensor_eq_mul (semiTensor A B) C _ _ rfl,
    kroneckerReindex_semiTensor_one A B _ _ ht1, hR, kroneckerReindex_semiTensor_one B C _ _ ht2,
    Matrix.mul_assoc]
  exact congrArg₂ (· * ·) (reindex_kroneckerReindex_one_congr hA_fac _ _ rfl _ A)
    (congrArg₂ (· * ·) (reindex_kroneckerReindex_one_congr hB_fac _ _ _ _ B)
      (reindex_kroneckerReindex_one_congr hC_fac _ _ _ _ C))

/-- Invertibility of square-reindexed `Matrix.semiTensor A B` over any commutative ring `R`. -/
theorem isUnit_semiTensor [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin p) (Fin p) R} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)))
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p))) (semiTensor A B)) := by
  rw [reindex_semiTensor_eq_mul A B _ _ rfl]
  refine ((isUnit_iff_isUnit_det _).mpr ?_).mul ((isUnit_iff_isUnit_det _).mpr ?_)
  · rw [det_reindex_self]
    exact (isUnit_iff_isUnit_det _).mp (isUnit_kroneckerReindex hA isUnit_one)
  · rw [det_reindex_self]
    exact (isUnit_iff_isUnit_det _).mp (isUnit_kroneckerReindex hB isUnit_one)

/-- Inverse reversal `(A ⋉ B)⁻¹ = B⁻¹ ⋉ A⁻¹` up to canonical `finCongr` over `CommRing R`. -/
theorem semiTensor_inv [CommRing R] {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin p) (Fin p) R} (hA : IsUnit A) (hB : IsUnit B) :
    (reindex (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)))
      (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p))) (semiTensor A B))⁻¹ =
      reindex (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_left p m)).trans (Nat.lcm_comm p m)))
        (finCongr ((Nat.mul_div_cancel' (Nat.dvd_lcm_right p m)).trans (Nat.lcm_comm p m)))
        (semiTensor B⁻¹ A⁻¹) := inv_eq_right_inv <| by
  have h1 := Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)
  have h2 := Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)
  rw [reindex_semiTensor_eq_mul A B _ _ rfl,
    reindex_semiTensor_eq_mul B⁻¹ A⁻¹ _ _ (Nat.lcm_comm p m),
    reindex_kroneckerReindex_one_congr
      (by rw [Nat.lcm_comm] : Nat.lcm p m / p = Nat.lcm m p / p) _ _ h2 h2 B⁻¹,
    reindex_kroneckerReindex_one_congr
      (by rw [Nat.lcm_comm] : Nat.lcm p m / m = Nat.lcm m p / m) _ _ h1 h1 A⁻¹,
    Matrix.mul_assoc, ← Matrix.mul_assoc (reindex _ _ (kroneckerReindex B 1)),
    ← reindex_finCongr_mul, kroneckerReindex_one_mul,
    mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), kroneckerReindex_one_one,
    reindex_finCongr_one, Matrix.one_mul, ← reindex_finCongr_mul, kroneckerReindex_one_mul,
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA), kroneckerReindex_one_one,
    reindex_finCongr_one]
end SemiTensorProps

/-! ### 4. Column/row matrices and pseudo-commutativity -/

section ColRowMat
variable {m n p q : ℕ} {R : Type*}
/-- Embedding of `x : Fin m → R` as an `m × 1` column matrix via `Matrix.replicateCol (Fin 1)`. -/
def stpColMat (x : Fin m → R) : Matrix (Fin m) (Fin 1) R := replicateCol (Fin 1) x

/-- Definitional expansion of `Matrix.stpColMat`. -/
theorem stpColMat_def (x : Fin m → R) : stpColMat x = replicateCol (Fin 1) x := by rfl

@[simp, grind =] theorem stpColMat_apply (x : Fin m → R) (i : Fin m) (j : Fin 1) :
    stpColMat x i j = x i := by rfl

/-- Embedding of `ω : Fin n → R` as a `1 × n` row matrix via `Matrix.replicateRow (Fin 1)`. -/
def stpRowMat (ω : Fin n → R) : Matrix (Fin 1) (Fin n) R := replicateRow (Fin 1) ω

/-- Definitional expansion of `Matrix.stpRowMat`. -/
theorem stpRowMat_def (ω : Fin n → R) : stpRowMat ω = replicateRow (Fin 1) ω := by rfl

@[simp, grind =] theorem stpRowMat_apply (ω : Fin n → R) (i : Fin 1) (j : Fin n) :
    stpRowMat ω i j = ω j := by rfl

@[simp, grind =] theorem transpose_stpColMat (x : Fin m → R) :
    (stpColMat x)ᵀ = stpRowMat x := by rfl

@[simp, grind =] theorem transpose_stpRowMat (ω : Fin n → R) :
    (stpRowMat ω)ᵀ = stpColMat ω := by rfl

/-- Column-vector pseudo-commutativity (`n, p, q ≠ 0`): `x ⋉ A = (I_n ⊗ₗ A) ⋉ x`. -/
theorem semiTensor_colVec_eq [CommSemiring R] (hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : Fin n → R) (A : Matrix (Fin p) (Fin q) R) :
    reindex (finCongr (by rw [Nat.lcm_one_left, Nat.div_one, Nat.lcm_eq_left (dvd_mul_right n q),
        Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hq)), mul_one]))
      (finCongr (by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hp), mul_one,
        Nat.lcm_eq_left (dvd_mul_right n q), Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hn),
        one_mul])) (semiTensor (stpColMat x) A) =
      semiTensor (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) A) (stpColMat x) := by
  have hk1 : Nat.lcm (n * q) n / (n * q) = 1 := by
    rw [Nat.lcm_eq_left (dvd_mul_right n q), Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hq))]
  have hk2 : Nat.lcm (n * q) n / n = q := by
    rw [Nat.lcm_eq_left (dvd_mul_right n q), Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hn)]
  have h1 : n * p * (Nat.lcm (n * q) n / (n * q)) = n * p := by rw [hk1, mul_one]
  have h2 : 1 * (Nat.lcm (n * q) n / n) = 1 * q := by rw [hk2]
  have hR : reindex (finCongr h1) (finCongr h2)
      (semiTensor (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) A) (stpColMat x)) =
      kroneckerReindex (stpColMat x) A := by
    rw [reindex_semiTensor_eq_mul _ _ h1 h2 (Nat.lcm_eq_left (dvd_mul_right n q)),
      reindex_kroneckerReindex_one_unit hk1 _ _ rfl rfl,
      reindex_kroneckerReindex_one_congr hk2 _ _ rfl rfl]
    exact (kroneckerReindex_mul (1 : Matrix (Fin n) _ R) (stpColMat x) A 1).symm.trans
      (by rw [Matrix.one_mul, Matrix.mul_one])
  have heq := congrArg (reindex (finCongr h1.symm) (finCongr h2.symm))
    ((semiTensor_of_cols_eq_one hp (stpColMat x) A).trans hR.symm)
  rw [reindex_finCongr_comp, reindex_finCongr_comp] at heq; exact heq

/-- Row-vector pseudo-commutativity (`n, p, q ≠ 0`): `A ⋉ ω = ω ⋉ (I_n ⊗ₗ A)`. -/
theorem rowVec_semiTensor_eq [CommSemiring R] (hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (A : Matrix (Fin p) (Fin q) R) (ω : Fin n → R) :
    reindex (finCongr (by rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero hq), mul_one,
        Nat.lcm_eq_right (dvd_mul_right n p), Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero hn),
        one_mul]))
      (finCongr (by rw [Nat.lcm_one_right, Nat.div_one, Nat.lcm_eq_right (dvd_mul_right n p),
        Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hp)), mul_one]))
      (semiTensor A (stpRowMat ω)) =
      semiTensor (stpRowMat ω) (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) A) := by
  have ht := congrArg Matrix.transpose (semiTensor_colVec_eq hn hq hp ω Aᵀ)
  rw [reindex_finCongr_transpose] at ht
  have h1 := transpose_semiTensor (stpColMat ω) Aᵀ
  have h2 := transpose_semiTensor (kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) Aᵀ) (stpColMat ω)
  rw [transpose_stpColMat, transpose_transpose] at h1
  rw [transpose_stpColMat, transpose_kroneckerReindex, transpose_one, transpose_transpose] at h2
  have ht' := congrArg (reindex
    (finCongr (by rw [Nat.lcm_comm] : 1 * (Nat.lcm (n * p) n / n) = 1 * (Nat.lcm n (n * p) / n)))
    (finCongr (by rw [Nat.lcm_comm] :
      n * q * (Nat.lcm (n * p) n / (n * p)) = n * q * (Nat.lcm n (n * p) / (n * p))))) ht
  rw [h2, reindex_finCongr_comp] at ht'; rw [← ht', ← h1, reindex_finCongr_comp]

/-- Left STP of two column vectors (`n ≠ 0`) equals `stpColMat (vecKronecker x y)`. -/
theorem semiTensor_colVec_colVec [Semiring R] (hn : n ≠ 0) (x : Fin m → R) (y : Fin n → R) :
    reindex (finCongr (by simp : m * (Nat.lcm 1 n / 1) = m * n))
      (finCongr (by rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_ne_zero hn), mul_one]))
      (semiTensor (stpColMat x) (stpColMat y)) = stpColMat (vecKronecker x y) := by
  have h := semiTensor_of_cols_eq_one hn (stpColMat x) (stpColMat y)
  ext i j; have hj : j = 0 := Subsingleton.elim _ _; subst hj
  simpa [reindex_apply, submatrix_apply] using congr_fun (congr_fun h i) (0 : Fin (1 * 1))

/-- Left STP of two row vectors (`m ≠ 0`) equals `stpRowMat (vecKronecker η ξ)` (reversed). -/
theorem semiTensor_rowVec_rowVec [CommSemiring R] (hm : m ≠ 0) (ξ : Fin m → R) (η : Fin n → R) :
    reindex (finCongr (by rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero hm), mul_one]))
      (finCongr (by simp : n * (Nat.lcm m 1 / 1) = n * m))
      (semiTensor (stpRowMat ξ) (stpRowMat η)) = stpRowMat (vecKronecker η ξ) := by
  have h := semiTensor_of_rows_eq_one hm (stpRowMat ξ) (stpRowMat η)
  ext i j; have hi : i = 0 := Subsingleton.elim _ _; subst hi
  simpa [reindex_apply, submatrix_apply] using congr_fun (congr_fun h (0 : Fin (1 * 1))) j
end ColRowMat

/-! ### 5. Cheng swap matrix (`stpSwapMatrix` and `stpSwapMatrixSq`) -/

section StpSwapMatrix
variable (m n : ℕ) (R : Type*) [Semiring R]
/-- Rectangular Cheng swap matrix `W_{[m, n]}` reindexing `kroneckerComm R (Fin n) (Fin m)`. -/
def stpSwapMatrix : Matrix (Fin (n * m)) (Fin (m * n)) R :=
  reindex finProdFinEquiv finProdFinEquiv (kroneckerComm R (Fin n) (Fin m))

/-- Definitional expansion of `Matrix.stpSwapMatrix`. -/
theorem stpSwapMatrix_def : stpSwapMatrix m n R =
    reindex finProdFinEquiv finProdFinEquiv (kroneckerComm R (Fin n) (Fin m)) := by rfl

/-- Bridge from `Matrix.stpSwapMatrix` to `Matrix.submatrix` of `Matrix.kroneckerComm`. -/
theorem stpSwapMatrix_eq_submatrix_kroneckerComm : stpSwapMatrix m n R =
    (kroneckerComm R (Fin n) (Fin m)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

@[simp, grind =] theorem stpSwapMatrix_apply (r : Fin (n * m)) (c : Fin (m * n)) :
    stpSwapMatrix m n R r c =
      if (finProdFinEquiv.symm r).swap = finProdFinEquiv.symm c then 1 else 0 := by
  simp [stpSwapMatrix, kroneckerComm_apply]

/-- Evaluation of `Matrix.stpSwapMatrix m n R` at encoded row-major index pairs. -/
theorem stpSwapMatrix_apply_finProdFinEquiv (j : Fin n) (i : Fin m) (i' : Fin m) (j' : Fin n) :
    stpSwapMatrix m n R (finProdFinEquiv (j, i)) (finProdFinEquiv (i', j')) =
      if i = i' ∧ j = j' then 1 else 0 := by
  simp [stpSwapMatrix_apply, Prod.swap, Prod.mk.injEq]

/-- Block-column formula: column `(i, j)` of `W_{[m, n]}` is column `j` of `I_n ⊗ₗ δ_m^i`. -/
theorem stpSwapMatrix_col_eq_kroneckerReindex (i : Fin m) (j : Fin n) (r : Fin (n * m)) :
    stpSwapMatrix m n R r (finProdFinEquiv (i, j)) =
      kroneckerReindex (1 : Matrix (Fin n) (Fin n) R) (stpColMat (Pi.single i (1 : R)))
        r (finProdFinEquiv (j, 0)) := by
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [stpSwapMatrix_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv, stpColMat_apply,
    Matrix.one_apply, Pi.single_apply]
  by_cases hj : j' = j <;> by_cases hi : i' = i <;> simp [hj, hi]

@[simp, grind =] theorem transpose_stpSwapMatrix :
    (stpSwapMatrix m n R)ᵀ = stpSwapMatrix n m R := by
  rw [stpSwapMatrix_def, stpSwapMatrix_def, transpose_reindex, transpose_kroneckerComm]

@[simp, grind =] theorem stpSwapMatrix_mul_swap :
    stpSwapMatrix m n R * stpSwapMatrix n m R = 1 := by
  rw [stpSwapMatrix_eq_submatrix_kroneckerComm, stpSwapMatrix_eq_submatrix_kroneckerComm,
    submatrix_mul_equiv, kroneckerComm_mul_self_swap]
  ext i j; simp only [submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- Right orthogonality `W_{[m, n]} * W_{[m, n]}ᵀ = 1`. -/
theorem stpSwapMatrix_mul_transpose : stpSwapMatrix m n R * (stpSwapMatrix m n R)ᵀ = 1 := by
  rw [transpose_stpSwapMatrix, stpSwapMatrix_mul_swap]

/-- Left orthogonality `W_{[m, n]}ᵀ * W_{[m, n]} = 1`. -/
theorem transpose_stpSwapMatrix_mul : (stpSwapMatrix m n R)ᵀ * stpSwapMatrix m n R = 1 := by
  rw [transpose_stpSwapMatrix, stpSwapMatrix_mul_swap]
end StpSwapMatrix

section StpSwapActions
variable {m n p q : ℕ} {R : Type*} [CommSemiring R]
/-- Conjugation `W_{[m, p]} * (A ⊗ₗ B) * W_{[q, n]} = B ⊗ₗ A` over any commutative semiring `R`. -/
theorem stpSwapMatrix_mul_kroneckerReindex_mul
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    stpSwapMatrix m p R * kroneckerReindex A B * stpSwapMatrix q n R = kroneckerReindex B A := by
  rw [stpSwapMatrix_eq_submatrix_kroneckerComm, stpSwapMatrix_eq_submatrix_kroneckerComm,
    kroneckerReindex_eq_submatrix_kronecker, kroneckerReindex_eq_submatrix_kronecker,
    submatrix_mul_equiv, submatrix_mul_equiv, kroneckerComm_mul_kronecker_mul]

/-- Left swap action `W_{[m, n]} *ᵥ (x ⊗ₗ y) = y ⊗ₗ x` over any commutative semiring `R`. -/
theorem stpSwapMatrix_mulVec_vecKronecker (x : Fin m → R) (y : Fin n → R) :
    stpSwapMatrix m n R *ᵥ vecKronecker x y = vecKronecker y x := by
  ext r; obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [mulVec, dotProduct, stpSwapMatrix_apply, vecKronecker_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]; simp [Prod.swap, mul_comm]

/-- Right swap action `(x ⊗ₗ y) ᵥ* W_{[n, m]} = y ⊗ₗ x` over any commutative semiring `R`. -/
theorem vecKronecker_vecMul_stpSwapMatrix (x : Fin m → R) (y : Fin n → R) :
    vecKronecker x y ᵥ* stpSwapMatrix n m R = vecKronecker y x := by
  rw [← transpose_stpSwapMatrix m n R, ← mulVec_transpose, transpose_transpose,
    stpSwapMatrix_mulVec_vecKronecker]

/-- Semi-tensor swap identity for column vectors (`m, n ≠ 0`): `W_{[m, n]} ⋉ (x ⋉ y) = y ⋉ x`. -/
theorem stpSwapMatrix_semiTensor_colVec_colVec
    (hm : m ≠ 0) (hn : n ≠ 0) (x : Fin m → R) (y : Fin n → R) :
    reindex (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn))]))
      (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero hn),
        Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hm hn))]))
      (semiTensor (stpSwapMatrix m n R) (semiTensor (stpColMat x) (stpColMat y))) =
      reindex (finCongr (by simp : n * (Nat.lcm 1 m / 1) = n * m))
        (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero hm)] : 1 * (Nat.lcm 1 m / m) = 1))
        (semiTensor (stpColMat y) (stpColMat x)) := by
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have h1 := semiTensor_reindex_right (by simp : m * (Nat.lcm 1 n / 1) = m * n)
    (by simp [Nat.div_self (Nat.pos_of_ne_zero hn)] : 1 * (Nat.lcm 1 n / n) = 1)
    (stpSwapMatrix m n R) (semiTensor (stpColMat x) (stpColMat y))
  rw [semiTensor_colVec_colVec hn x y] at h1
  have h2 := congrArg (reindex
    (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hmn), mul_one]))
    (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hmn), mul_one]))) h1
  rw [semiTensor_eq_mul hmn, reindex_finCongr_comp] at h2
  rw [semiTensor_colVec_colVec hm y x, ← h2]
  ext r c; have hc : c = 0 := Subsingleton.elim _ _; subst hc
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    congr_fun (stpSwapMatrix_mulVec_vecKronecker x y) r

/-- Semi-tensor row-vector swap identity (`m, n ≠ 0`): `(ξ ⋉ η) ⋉ W_{[m, n]} = η ⋉ ξ`. -/
theorem rowVec_rowVec_semiTensor_stpSwapMatrix
    (hm : m ≠ 0) (hn : n ≠ 0) (ξ : Fin m → R) (η : Fin n → R) :
    reindex (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero hm),
        Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hm))]))
      (finCongr (by simp [Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hn hm))]))
      (semiTensor (semiTensor (stpRowMat ξ) (stpRowMat η)) (stpSwapMatrix m n R)) =
      reindex (finCongr (by rw [Nat.lcm_one_right, Nat.div_self (Nat.pos_of_ne_zero hn),
          mul_one] : 1 * (Nat.lcm n 1 / n) = 1))
        (finCongr (by simp : m * (Nat.lcm n 1 / 1) = m * n))
        (semiTensor (stpRowMat η) (stpRowMat ξ)) := by
  have hnm : n * m ≠ 0 := mul_ne_zero hn hm
  have h1 := semiTensor_reindex_left
    (by simp [Nat.div_self (Nat.pos_of_ne_zero hm)] : 1 * (Nat.lcm m 1 / m) = 1)
    (by simp : n * (Nat.lcm m 1 / 1) = n * m)
    (semiTensor (stpRowMat ξ) (stpRowMat η)) (stpSwapMatrix m n R)
  rw [semiTensor_rowVec_rowVec hm ξ η] at h1
  have h2 := congrArg (reindex
    (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hnm), mul_one]))
    (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hnm), mul_one]))) h1
  rw [semiTensor_eq_mul hnm, reindex_finCongr_comp] at h2
  rw [semiTensor_rowVec_rowVec hn η ξ, ← h2]
  ext r c; have hr : r = 0 := Subsingleton.elim _ _; subst hr
  simpa [Matrix.mul_apply, vecMul, dotProduct] using
    congr_fun (vecKronecker_vecMul_stpSwapMatrix η ξ) c
end StpSwapActions

section StpSwapMatrixSq
variable (m n : ℕ) (R : Type*) [Semiring R]
/-- Square Cheng swap matrix of size `(m * n) × (m * n)` reindexed along `Nat.mul_comm n m`. -/
def stpSwapMatrixSq : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  reindex (finCongr (Nat.mul_comm n m)) (finCongr rfl) (stpSwapMatrix m n R)

/-- Definitional expansion of `Matrix.stpSwapMatrixSq`. -/
theorem stpSwapMatrixSq_def : stpSwapMatrixSq m n R =
    reindex (finCongr (Nat.mul_comm n m)) (finCongr rfl) (stpSwapMatrix m n R) := by rfl

@[simp, grind =] theorem stpSwapMatrixSq_apply (r c : Fin (m * n)) :
    stpSwapMatrixSq m n R r c = stpSwapMatrix m n R (Fin.cast (Nat.mul_comm m n) r) c := by rfl

/-- Transposing `Matrix.stpSwapMatrixSq m n R` conjugates `Matrix.stpSwapMatrixSq n m R`. -/
theorem transpose_stpSwapMatrixSq : (stpSwapMatrixSq m n R)ᵀ =
    reindex (finCongr (Nat.mul_comm n m)) (finCongr (Nat.mul_comm n m))
      (stpSwapMatrixSq n m R) := by
  rw [stpSwapMatrixSq_def, stpSwapMatrixSq_def, reindex_finCongr_transpose,
    transpose_stpSwapMatrix, reindex_finCongr_comp]

@[simp, grind =] theorem stpSwapMatrixSq_mul_transpose :
    stpSwapMatrixSq m n R * (stpSwapMatrixSq m n R)ᵀ = 1 := by
  rw [stpSwapMatrixSq_def, reindex_finCongr_transpose,
    ← reindex_finCongr_mul (Nat.mul_comm n m) rfl (Nat.mul_comm n m),
    stpSwapMatrix_mul_transpose, reindex_finCongr_one]

@[simp, grind =] theorem transpose_stpSwapMatrixSq_mul :
    (stpSwapMatrixSq m n R)ᵀ * stpSwapMatrixSq m n R = 1 := by
  rw [stpSwapMatrixSq_def, reindex_finCongr_transpose,
    ← reindex_finCongr_mul rfl (Nat.mul_comm n m) rfl, transpose_stpSwapMatrix_mul]; rfl

/-- `Matrix.stpSwapMatrixSq m n R` is a unit over any semiring `R`. -/
theorem isUnit_stpSwapMatrixSq : IsUnit (stpSwapMatrixSq m n R) :=
  ⟨⟨stpSwapMatrixSq m n R, (stpSwapMatrixSq m n R)ᵀ,
    stpSwapMatrixSq_mul_transpose m n R, transpose_stpSwapMatrixSq_mul m n R⟩, rfl⟩
end StpSwapMatrixSq

/-- Over any commutative ring `R`, `(stpSwapMatrixSq m n R)⁻¹ = (stpSwapMatrixSq m n R)ᵀ`. -/
@[simp, grind =] theorem stpSwapMatrixSq_inv (m n : ℕ) (R : Type*) [CommRing R] :
    (stpSwapMatrixSq m n R)⁻¹ = (stpSwapMatrixSq m n R)ᵀ :=
  inv_eq_right_inv (stpSwapMatrixSq_mul_transpose m n R)

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for `PaperLib.Matrix.kroneckerReindex` on nontrivial `Fin 2` matrices over
`ℤ`. -/
theorem kroneckerReindex_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 3 else 1
    kroneckerReindex A B (finProdFinEquiv (0, 1)) (finProdFinEquiv (1, 0)) = 6 ∧
      kroneckerReindex A B ≠ 0 := by
  intro A B
  have h6 : kroneckerReindex A B (finProdFinEquiv (0, 1)) (finProdFinEquiv (1, 0)) = 6 := by
    rw [kroneckerReindex_apply_finProdFinEquiv]; decide
  exact ⟨h6, fun h0 ↦ by rw [h0] at h6; simp at h6⟩

/-- Non-vacuity witness for `Matrix.semiTensor` with coprime inner dimensions `n = 2`, `p = 3`. -/
theorem semiTensor_coprime_two_three_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ (i.val + 1 : ℤ) + 2 * (j.val : ℤ)
    let B : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j ↦ (i.val + 1 : ℤ) + (j.val : ℤ)
    semiTensor A B ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
      semiTensor A B ⟨0, by decide⟩ ⟨1, by decide⟩ = 6 ∧
      semiTensor A B ⟨1, by decide⟩ ⟨0, by decide⟩ = 9 ∧ semiTensor A B ≠ 0 := by
  intro A B
  have h00 : semiTensor A B ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    simp only [semiTensor_def, Matrix.mul_apply, submatrix_apply, kroneckerReindex_apply]; decide
  exact ⟨h00, by
      simp only [semiTensor_def, Matrix.mul_apply, submatrix_apply, kroneckerReindex_apply]; decide,
    by
      simp only [semiTensor_def, Matrix.mul_apply, submatrix_apply, kroneckerReindex_apply]; decide,
    fun h0 ↦ by rw [h0] at h00; simp at h00⟩

/-- Concrete witness verifying the swap action of `Matrix.stpSwapMatrix 2 3 ℤ`. -/
theorem stpSwapMatrix_two_three_witness :
    let x : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 3
    let y : Fin 3 → ℤ := fun j ↦ match j with | 0 => 5 | 1 => 7 | 2 => 11
    (stpSwapMatrix 2 3 ℤ *ᵥ vecKronecker x y) ⟨1, by decide⟩ = 15 ∧
      (stpSwapMatrix 2 3 ℤ *ᵥ vecKronecker x y) ⟨2, by decide⟩ = 14 := by
  intro x y; rw [stpSwapMatrix_mulVec_vecKronecker]
  constructor <;> (rw [vecKronecker_apply]; decide)

/-- Sharpness witness: `Matrix.stpSwapMatrixSq 2 3 R` is not symmetric over any nontrivial `R`. -/
theorem stpSwapMatrixSq_two_three_ne_transpose (R : Type*) [Semiring R] [Nontrivial R] :
    stpSwapMatrixSq 2 3 R ≠ (stpSwapMatrixSq 2 3 R)ᵀ := by
  intro h; have h13 := congr_fun (congr_fun h ⟨1, by decide⟩) ⟨3, by decide⟩
  simp only [transpose_apply, stpSwapMatrixSq_apply, stpSwapMatrix_apply] at h13
  split_ifs at h13 with h1 h2 h2
  · exact absurd h2 (by decide)
  · exact one_ne_zero h13
  all_goals exact absurd (by decide) h1

/-- Sharpness witness: `Matrix.semiTensor` is non-commutative on `2 × 2` matrices over `R`. -/
theorem exists_semiTensor_noncomm_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, semiTensor A B ≠ semiTensor B A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have heq : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) R) * Matrix.single 1 0 1 =
      Matrix.single 1 0 1 * Matrix.single 0 1 1 := by
    rw [← semiTensor_eq_mul (by decide : (2 : ℕ) ≠ 0), h, semiTensor_eq_mul (by decide)]
  have h00 := congr_fun (congr_fun heq 0) 0; simp [Matrix.mul_apply, Matrix.single] at h00

end Matrix
