module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Shao Tensor Powers, Majorization Matrices, Essential Positivity, and Primitivity

Algebraic and combinatorial primitivity theory for nonnegative order-`m` hypermatrices on a finite
index type `V`, developing Shao's associativity theorem for the general tensor product, Shao tensor
powers `𝒜^k`, majorization matrices `M(𝒜)`, majorization-supported hypermatrices, essential
positivity, the Chang–Pearson–Zhang nonlinear map `T_𝒜`, primitivity, and the primitive degree
`γ(𝒜)`.

## Main declarations

* `Hypermatrix.castOrder`, `Hypermatrix.majorizationIdx`, `Hypermatrix.majorizationMatrix`,
  `Hypermatrix.ofMatrix`, `Hypermatrix.IsMajorizationSupported`,
  `Hypermatrix.ofMajorizationMatrix`: order reindexing, majorization multi-indices and matrices,
  canonical bijection between `Matrix V V R` and `Hypermatrix 2 V R`, and majorization-supported
  hypermatrices together with their contraction formula.
* `Hypermatrix.generalMulTensor_unitTensor_left`, `Hypermatrix.generalMulTensor_unitTensor_right`,
  `Hypermatrix.generalMulTensor_assoc`, `Hypermatrix.contract_generalMulTensor`,
  `Hypermatrix.majorizationMatrix_generalMulTensor`: left and right identity laws for
  `unitTensor 2 V`, Shao's associativity law for `generalMulTensor`, and compatibility with
  contractions and majorization matrices.
* `Hypermatrix.shaoPow`, `Hypermatrix.shaoPow_add`, `Hypermatrix.shaoPow_mul`,
  `Hypermatrix.majorizationMatrix_shaoPow_succ`, `Hypermatrix.majorizationMatrix_shaoPow_ofMatrix`:
  Shao's `k`-th tensor power of an order-`m` hypermatrix (of order `(m - 1)^k + 1`), exponent
  addition and multiplication laws, majorization recurrence, and compatibility with matrix powers.
* `Hypermatrix.IsEssentiallyPositive`, `Hypermatrix.changMap`, `Hypermatrix.IsPrimitive`,
  `Hypermatrix.primitiveDegree`, `Hypermatrix.isEssentiallyPositive_iff_majorizationMatrix_pos`,
  `Hypermatrix.isPrimitive_iff_exists_shaoPow_isEssentiallyPositive`,
  `Hypermatrix.isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos`: essential positivity, the
  Chang–Pearson–Zhang map, primitivity, primitive degree, and Shao's characterizations.
* `Hypermatrix.majorizationMatrix_shaoPow_pos_of_le`, `Hypermatrix.isPrimitive_shaoPow_iff`,
  `Hypermatrix.zeroPattern`, `Hypermatrix.isPrimitive_zeroPattern_iff`,
  `Hypermatrix.majorizationMatrix_shaoPow_pos_iff_pow_pos`: column positivity persistence, power
  invariance of primitivity, zero-nonzero pattern invariance, and matrix-power equivalence for
  majorization-supported hypermatrices.

## References

* Pingzhi Yuan, Zilong He, Lihua You, *A conjecture on the primitive degree of Tensors*,
  arXiv:1310.8461 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Hypermatrix

open scoped Matrix

private lemma exists_coord_ne_zero' {V R : Type*} [Zero R] {x : V → R} (hx : x ≠ 0) :
    ∃ i : V, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

/-! ### Section 1: Order reindexing, majorization matrix, and majorization-supported tensors -/

section CastOrder
variable {m m₁ m₂ m₃ : ℕ} {V R : Type*}

/-- Reindex an order-`m₁` hypermatrix along an order equality `h : m₁ = m₂`. -/
def castOrder (h : m₁ = m₂) (A : Hypermatrix m₁ V R) : Hypermatrix m₂ V R :=
  fun idx ↦ A (idx ∘ Fin.cast h)

theorem castOrder_def (h : m₁ = m₂) (A : Hypermatrix m₁ V R) :
    castOrder h A = fun idx ↦ A (idx ∘ Fin.cast h) := rfl

@[simp, grind =] theorem castOrder_apply (h : m₁ = m₂) (A : Hypermatrix m₁ V R)
    (idx : Fin m₂ → V) : castOrder h A idx = A (idx ∘ Fin.cast h) := rfl

@[simp] theorem castOrder_rfl (A : Hypermatrix m V R) : castOrder rfl A = A := rfl

@[simp] theorem castOrder_castOrder (h₁₂ : m₁ = m₂) (h₂₃ : m₂ = m₃) (A : Hypermatrix m₁ V R) :
    castOrder h₂₃ (castOrder h₁₂ A) = castOrder (h₁₂.trans h₂₃) A := by subst h₁₂ h₂₃; rfl

theorem isNonneg_castOrder_iff [Zero R] [LE R] (h : m₁ = m₂) (A : Hypermatrix m₁ V R) :
    (castOrder h A).IsNonneg ↔ A.IsNonneg := by subst h; rfl

/-- Contraction is invariant under `castOrder`. -/
@[simp] theorem contract_castOrder [Fintype V] [CommSemiring R] (h : m₁ = m₂)
    (A : Hypermatrix m₁ V R) (x : V → R) :
    contract (castOrder h A) x = contract A x := by subst h; rfl

end CastOrder

section Majorization

/-- Multi-index `(i, j, …, j) : Fin m → V` placing `i` in mode `0` and `j` in all modes `≥ 1`. -/
def majorizationIdx (m : ℕ) {V : Type*} (i j : V) : Fin m → V :=
  fun k ↦ if (k : ℕ) = 0 then i else j

theorem majorizationIdx_def (m : ℕ) {V : Type*} (i j : V) :
    majorizationIdx m i j = fun k : Fin m ↦ if (k : ℕ) = 0 then i else j := rfl

@[simp, grind =] theorem majorizationIdx_apply (m : ℕ) {V : Type*} (i j : V) (k : Fin m) :
    majorizationIdx m i j k = if (k : ℕ) = 0 then i else j := rfl

/-- For `m = d + 1`, `majorizationIdx (d + 1) i j` coincides with `Fin.cons i (fun _ ↦ j)`. -/
theorem majorizationIdx_succ (d : ℕ) {V : Type*} (i j : V) :
    majorizationIdx (d + 1) i j = Fin.cons i (fun _ ↦ j) :=
  funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

variable {m m₁ m₂ : ℕ} {V R : Type*}

/-- Shao's majorization matrix `M(𝒜)` of an order-`m` hypermatrix `A`, with `(i, j)`-entry
`A (i, j, …, j)`. -/
def majorizationMatrix (A : Hypermatrix m V R) : Matrix V V R :=
  Matrix.of fun i j ↦ A (majorizationIdx m i j)

theorem majorizationMatrix_def (A : Hypermatrix m V R) :
    majorizationMatrix A = Matrix.of fun i j ↦ A (majorizationIdx m i j) := rfl

@[simp, grind =] theorem majorizationMatrix_apply (A : Hypermatrix m V R) (i j : V) :
    majorizationMatrix A i j = A (majorizationIdx m i j) := rfl

@[simp] theorem majorizationMatrix_castOrder (h : m₁ = m₂) (A : Hypermatrix m₁ V R) :
    majorizationMatrix (castOrder h A) = majorizationMatrix A := rfl

/-- Entry formula for `majorizationMatrix` on successor order `d + 1` via `Fin.cons`. -/
theorem majorizationMatrix_succ_apply {d : ℕ} (A : Hypermatrix (d + 1) V R) (i j : V) :
    majorizationMatrix A i j = A (Fin.cons i (fun _ ↦ j)) := by
  rw [majorizationMatrix_apply, majorizationIdx_succ]

/-- Every entry of the majorization matrix of a nonnegative hypermatrix is nonnegative. -/
theorem majorizationMatrix_nonneg_of_isNonneg [Zero R] [LE R] {A : Hypermatrix m V R}
    (hA : A.IsNonneg) (i j : V) : 0 ≤ majorizationMatrix A i j := hA (majorizationIdx m i j)

/-- For `2 ≤ m`, the majorization matrix of `unitTensor m V` is the identity matrix `1`. -/
@[simp] theorem majorizationMatrix_unitTensor [DecidableEq V] [Zero R] [One R] (hm : 2 ≤ m) :
    majorizationMatrix (unitTensor m V : Hypermatrix m V R) = 1 := by
  ext i j
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  rw [majorizationMatrix_apply, unitTensor_apply_of_pos h0, Matrix.one_apply]
  split_ifs with hall h₁ h₂
  · rfl
  · exact absurd (by simpa using (hall ⟨1, h1⟩).symm) h₁
  · subst h₂; exact absurd (fun k ↦ by simp) hall
  · rfl

/-- View a matrix `M : Matrix V V R` as an order-`2` hypermatrix on `V`. -/
def ofMatrix (M : Matrix V V R) : Hypermatrix 2 V R := fun idx ↦ M (idx 0) (idx 1)

theorem ofMatrix_def (M : Matrix V V R) : ofMatrix M = fun idx ↦ M (idx 0) (idx 1) := rfl

@[simp, grind =] theorem ofMatrix_apply (M : Matrix V V R) (idx : Fin 2 → V) :
    ofMatrix M idx = M (idx 0) (idx 1) := rfl

@[simp] theorem majorizationMatrix_ofMatrix (M : Matrix V V R) :
    majorizationMatrix (ofMatrix M) = M := by ext i j; rfl

@[simp] theorem ofMatrix_majorizationMatrix (A : Hypermatrix 2 V R) :
    ofMatrix (majorizationMatrix A) = A := by
  funext idx; simp only [ofMatrix_apply, majorizationMatrix_apply]
  congr 1; funext k; fin_cases k <;> rfl

theorem isNonneg_ofMatrix_iff [Zero R] [LE R] (M : Matrix V V R) :
    (ofMatrix M).IsNonneg ↔ ∀ i j : V, 0 ≤ M i j :=
  ⟨fun h i j ↦ h (majorizationIdx 2 i j), fun h idx ↦ h (idx 0) (idx 1)⟩

/-- Contracting `ofMatrix M` with `x` recovers the matrix-vector product `M *ᵥ x`. -/
theorem contract_ofMatrix [Fintype V] [CommSemiring R] (M : Matrix V V R) (x : V → R) :
    contract (ofMatrix M) x = M *ᵥ x := by
  funext i; rw [contract_apply_succ, Matrix.mulVec, dotProduct]
  simpa using (Equiv.sum_comp (Equiv.funUnique (Fin 1) V) (fun v ↦ M i v * x v))

/-- An order-`m` hypermatrix `A` is *majorization-supported* if every entry whose tail coordinates
`(k : ℕ) ≠ 0` are not all equal vanishes. -/
def IsMajorizationSupported [Zero R] (A : Hypermatrix m V R) : Prop :=
  ∀ idx : Fin m → V, (∃ j k : Fin m, (j : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 0 ∧ idx j ≠ idx k) → A idx = 0

theorem isMajorizationSupported_def [Zero R] (A : Hypermatrix m V R) :
    A.IsMajorizationSupported = ∀ idx : Fin m → V,
      (∃ j k : Fin m, (j : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 0 ∧ idx j ≠ idx k) → A idx = 0 := rfl

@[simp, grind =] theorem isMajorizationSupported_iff [Zero R] (A : Hypermatrix m V R) :
    A.IsMajorizationSupported ↔ ∀ idx : Fin m → V,
      (∃ j k : Fin m, (j : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 0 ∧ idx j ≠ idx k) → A idx = 0 := Iff.rfl

theorem isMajorizationSupported_castOrder_iff [Zero R] (h : m₁ = m₂)
    (A : Hypermatrix m₁ V R) :
    (castOrder h A).IsMajorizationSupported ↔ A.IsMajorizationSupported := by subst h; rfl

/-- Every hypermatrix of order `m ≤ 2` is vacuously majorization-supported. -/
theorem isMajorizationSupported_of_le_two [Zero R] (hm : m ≤ 2) (A : Hypermatrix m V R) :
    A.IsMajorizationSupported := by
  rintro idx ⟨j, k, hj, hk, hne⟩; exact absurd (congrArg idx (Fin.ext (by omega))) hne

/-- Every order-`2` hypermatrix is majorization-supported. -/
theorem isMajorizationSupported_two [Zero R] (A : Hypermatrix 2 V R) : A.IsMajorizationSupported :=
  isMajorizationSupported_of_le_two le_rfl A

/-- Every diagonal hypermatrix is majorization-supported. -/
theorem isMajorizationSupported_diagonalTensor [DecidableEq V] [Zero R] (r : ℕ) (d : V → R) :
    (diagonalTensor r d).IsMajorizationSupported := by
  rintro idx ⟨_, _, -, -, hne⟩; exact diagonalTensor_apply_of_ne d hne

/-- Every unit hypermatrix is majorization-supported. -/
theorem isMajorizationSupported_unitTensor [DecidableEq V] [Zero R] [One R] (r : ℕ) :
    (unitTensor r V : Hypermatrix r V R).IsMajorizationSupported := by
  rw [unitTensor_def]; exact isMajorizationSupported_diagonalTensor r _

/-- Canonical order-`m` majorization-supported hypermatrix extending `M : Matrix V V R` by zero off
the majorization locus `idx 1 = idx 2 = ⋯ = idx (m - 1)` (and `0` when `m < 2`). -/
noncomputable def ofMajorizationMatrix [Zero R] (m : ℕ) (M : Matrix V V R) :
    Hypermatrix m V R :=
  fun idx ↦ by
    classical
    exact if h0 : 0 < m then if h1 : 1 < m then
      if (∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) then
        M (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) else 0 else 0 else 0

theorem ofMajorizationMatrix_def [Zero R] (m : ℕ) (M : Matrix V V R) :
    ofMajorizationMatrix m M = fun idx ↦ by
      classical
      exact if h0 : 0 < m then if h1 : 1 < m then
        if (∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) then
          M (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) else 0 else 0 else 0 := rfl

@[simp, grind =] theorem ofMajorizationMatrix_apply [Zero R] (m : ℕ) (M : Matrix V V R)
    (idx : Fin m → V) :
    ofMajorizationMatrix m M idx = by
      classical
      exact if h0 : 0 < m then if h1 : 1 < m then
        if (∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) then
          M (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) else 0 else 0 else 0 := rfl

/-- For `2 ≤ m`, `ofMajorizationMatrix m M` has majorization matrix `M`. -/
@[simp] theorem majorizationMatrix_ofMajorizationMatrix [Zero R] (hm : 2 ≤ m)
    (M : Matrix V V R) : majorizationMatrix (ofMajorizationMatrix m M) = M := by
  ext i j; classical
  rw [majorizationMatrix_apply, ofMajorizationMatrix_apply]
  split_ifs with h0 h1 hall <;>
    [simp; exact absurd (fun a b ha hb ↦ by simp [ha, hb]) hall; omega; omega]

/-- `ofMajorizationMatrix m M` is majorization-supported for every `m`. -/
theorem isMajorizationSupported_ofMajorizationMatrix [Zero R] (m : ℕ) (M : Matrix V V R) :
    (ofMajorizationMatrix m M).IsMajorizationSupported := by
  rintro idx ⟨j, k, hj, hk, hne⟩; classical
  rw [ofMajorizationMatrix_apply]
  split_ifs with h0 h1 hall <;> [exact absurd (hall j k hj hk) hne; rfl; rfl; rfl]

theorem isNonneg_ofMajorizationMatrix_iff [Zero R] [Preorder R] (hm : 2 ≤ m)
    (M : Matrix V V R) : (ofMajorizationMatrix m M).IsNonneg ↔ ∀ i j : V, 0 ≤ M i j := by
  refine ⟨fun h i j ↦ ?_, fun h idx ↦ ?_⟩
  · rw [← majorizationMatrix_ofMajorizationMatrix hm M]
    exact majorizationMatrix_nonneg_of_isNonneg h i j
  · classical rw [ofMajorizationMatrix_apply]
    split_ifs <;> [exact h _ _; exact le_rfl; exact le_rfl; exact le_rfl]

/-- If `2 ≤ m` and `A` is majorization-supported, contracting `A` with `x` reduces to
`∑ v, majorizationMatrix A i v * x v ^ (m - 1)`. -/
theorem contract_eq_of_isMajorizationSupported [Fintype V] [CommSemiring R] (hm : 2 ≤ m)
    {A : Hypermatrix m V R} (hA : A.IsMajorizationSupported) (x : V → R) (i : V) :
    contract A x i = ∑ v : V, majorizationMatrix A i v * x v ^ (m - 1) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show d + 2 - 1 = d + 1 by omega, contract_apply_succ,
    ← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin (d + 1) → V ↦ t 0)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single (fun _ ↦ v)]
  · rw [majorizationMatrix_succ_apply]; simp
  · intro t ht hne
    have ht0 : t 0 = v := (Finset.mem_filter.mp ht).2
    obtain ⟨l, hlv⟩ := Function.ne_iff.mp hne
    have hzero : A (Fin.cons i t) = 0 := hA (Fin.cons i t)
      ⟨(0 : Fin (d + 1)).succ, l.succ, Nat.succ_ne_zero _, Nat.succ_ne_zero _, by
        simpa [ht0] using Ne.symm hlv⟩
    rw [hzero, zero_mul]
  · intro hv; simp at hv

end Majorization

/-! ### Section 2: Shao's associativity theorem and tensor powers -/

section ShaoAssociativity
variable {V R : Type*} [Fintype V] [CommSemiring R]

private lemma generalMulTensor_castOrder_left {p₁ p₂ q : ℕ} (h : p₁ + 1 = p₂ + 1)
    (A : Hypermatrix (p₁ + 1) V R) (B : Hypermatrix (q + 1) V R) :
    generalMulTensor (castOrder h A) B =
      castOrder (by obtain rfl := Nat.succ.inj h; rfl) (generalMulTensor A B) := by
  obtain rfl := Nat.succ.inj h; rfl

private lemma generalMulTensor_vecToTensor {p : ℕ} (A : Hypermatrix (p + 1) V R) (x : V → R) :
    generalMulTensor A (vecToTensor x) = vecToTensor (contract A x) :=
  funext fun idx ↦ generalMul_vecToTensor A x (idx 0) _

/-- Left identity law for Shao's general product: `(unitTensor 2 V) B = B` up to `castOrder`. -/
theorem generalMulTensor_unitTensor_left [DecidableEq V] {q : ℕ} (B : Hypermatrix (q + 1) V R) :
    generalMulTensor (unitTensor 2 V) B = castOrder (by omega) B := by
  funext idx
  rw [generalMulTensor_apply, generalMul_def, castOrder_apply,
    Finset.sum_eq_single (fun _ ↦ idx 0)]
  · have hconst : (Fin.cons (idx 0) (fun _ : Fin 1 ↦ idx 0) : Fin 2 → V) = fun _ ↦ idx 0 :=
      funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
    rw [hconst, unitTensor_def, diagonalTensor_const (by decide), one_mul, Fin.prod_univ_one]
    congr 1; funext k; refine Fin.cases rfl (fun l ↦ ?_) k
    simp only [Fin.cons_succ, Function.comp_apply]
    exact congrArg idx (Fin.ext (by simp [finProdFinEquiv]))
  · intro m _ hne
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    rw [Subsingleton.elim l 0] at hl
    rw [unitTensor_def, diagonalTensor_apply_of_ne _ (j := 1) (k := 0) (by simpa using hl),
      zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right identity law for Shao's general product: `A (unitTensor 2 V) = A` up to `castOrder`. -/
theorem generalMulTensor_unitTensor_right [DecidableEq V] {p : ℕ} (A : Hypermatrix (p + 1) V R) :
    generalMulTensor A (unitTensor 2 V) = castOrder (by omega) A := by
  funext idx
  let m₀ : Fin p → V := fun j ↦ idx (finProdFinEquiv (j, (0 : Fin 1))).succ
  rw [generalMulTensor_apply, generalMul_def, castOrder_apply, Finset.sum_eq_single m₀]
  · have hprod : (∏ j : Fin p, (unitTensor 2 V : Hypermatrix 2 V R)
        (Fin.cons (m₀ j) (fun l ↦ idx (finProdFinEquiv (j, l)).succ))) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hconst : (Fin.cons (m₀ j) (fun l : Fin 1 ↦ idx (finProdFinEquiv (j, l)).succ)) =
          fun _ ↦ m₀ j :=
        funext fun k ↦ Fin.cases rfl (fun l ↦ by rw [Subsingleton.elim l 0]; rfl) k
      rw [hconst, unitTensor_def, diagonalTensor_const (by decide)]
    rw [hprod, mul_one]; congr 1; funext k; refine Fin.cases rfl (fun j ↦ ?_) k
    simp only [Fin.cons_succ, Function.comp_apply, m₀]
    exact congrArg idx (Fin.ext (by simp [finProdFinEquiv]))
  · intro m _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hzero : (unitTensor 2 V : Hypermatrix 2 V R)
        (Fin.cons (m j) (fun l ↦ idx (finProdFinEquiv (j, l)).succ)) = 0 := by
      rw [unitTensor_def]
      exact diagonalTensor_apply_of_ne _ (j := 0) (k := 1) (by simpa [m₀] using hj)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Shao's associativity theorem** for the general tensor product: `(𝒜 ℬ) 𝒞 = 𝒜 (ℬ 𝒞)` up to
the canonical order equality `(p * q) * s + 1 = p * (q * s) + 1`. -/
theorem generalMulTensor_assoc {p q s : ℕ} (A : Hypermatrix (p + 1) V R)
    (B : Hypermatrix (q + 1) V R) (C : Hypermatrix (s + 1) V R) :
    castOrder (by rw [Nat.mul_assoc]) (generalMulTensor (generalMulTensor A B) C) =
      generalMulTensor A (generalMulTensor B C) := by
  let h : (p * q) * s + 1 = p * (q * s) + 1 := by rw [Nat.mul_assoc]
  let e : (Fin p → Fin q → V) ≃ (Fin (p * q) → V) :=
    ((Equiv.curry (Fin p) (Fin q) V).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V)))
  have he (w : Fin p → Fin q → V) (i : Fin p) (j : Fin q) :
      e w (finProdFinEquiv (i, j)) = w i j := by simp [e, Equiv.arrowCongr]
  have hfin (i : Fin p) (j : Fin q) (l : Fin s) :
      Fin.cast h (finProdFinEquiv (finProdFinEquiv (i, j), l)).succ =
        (finProdFinEquiv (i, finProdFinEquiv (j, l))).succ :=
    Fin.ext (by simp [finProdFinEquiv]; ring)
  funext idx
  change castOrder h (generalMulTensor (generalMulTensor A B) C) idx = _
  rw [castOrder_apply, generalMulTensor_apply, generalMul_def, ← Equiv.sum_comp e]
  have hlhs (w : Fin p → Fin q → V) :
      generalMulTensor A B (Fin.cons ((idx ∘ Fin.cast h) 0) (e w)) *
        (∏ x : Fin (p * q), C (Fin.cons (e w x)
          (fun l ↦ (idx ∘ Fin.cast h) (finProdFinEquiv (x, l)).succ))) =
      ∑ m : Fin p → V, A (Fin.cons (idx 0) m) *
        ∏ i : Fin p, (B (Fin.cons (m i) (w i)) *
          ∏ j : Fin q, C (Fin.cons (w i j)
            (fun l ↦ idx (finProdFinEquiv (i, finProdFinEquiv (j, l))).succ))) := by
    rw [generalMulTensor_cons, generalMul_def, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Function.comp_apply, Fin.cast_zero, he, hfin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hlhs]
  rw [Finset.sum_comm, generalMulTensor_apply, generalMul_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  simpa [Fintype.piFinset_univ, generalMulTensor_cons, generalMul_def] using
    (Fintype.prod_sum fun (i : Fin p) (u : Fin q → V) ↦
      B (Fin.cons (m i) u) * ∏ j : Fin q, C (Fin.cons (u j)
        (fun l ↦ idx (finProdFinEquiv (i, finProdFinEquiv (j, l))).succ))).symm

/-- Contracting `generalMulTensor A B` with `x` composes the contractions of `A` and `B`. -/
theorem contract_generalMulTensor {p q : ℕ} (A : Hypermatrix (p + 1) V R)
    (B : Hypermatrix (q + 1) V R) (x : V → R) :
    contract (generalMulTensor A B) x = contract A (contract B x) := by
  have hassoc := generalMulTensor_assoc A B (vecToTensor x)
  rw [castOrder_rfl, generalMulTensor_vecToTensor, generalMulTensor_vecToTensor,
    generalMulTensor_vecToTensor] at hassoc
  exact funext fun i ↦ congrFun hassoc (fun _ ↦ i)

/-- Entrywise formula for the majorization matrix of `generalMulTensor A B`. -/
theorem majorizationMatrix_generalMulTensor {p q : ℕ} (A : Hypermatrix (p + 1) V R)
    (B : Hypermatrix (q + 1) V R) (u j : V) :
    majorizationMatrix (generalMulTensor A B) u j =
      contract A (fun v ↦ majorizationMatrix B v j) u := by
  simp only [majorizationMatrix_succ_apply, generalMulTensor_cons, generalMul_def,
    contract_apply_succ]

end ShaoAssociativity

section ShaoPow
variable {V R : Type*} [Fintype V] [CommSemiring R]

/-- Shao's `k`-th tensor power `𝒜^k` of an order-`m` hypermatrix `A`, having order
`(m - 1)^k + 1`. -/
noncomputable def shaoPow :
    {m : ℕ} → Hypermatrix m V R → (k : ℕ) → Hypermatrix ((m - 1) ^ k + 1) V R
  | 0, _, 0 => by classical exact unitTensor 2 V
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => by classical exact unitTensor 2 V
  | _ + 1, A, k + 1 => generalMulTensor (shaoPow A k) A

/-- `0`-th Shao power of any hypermatrix is `unitTensor 2 V`. -/
@[simp] theorem shaoPow_zero [DecidableEq V] {m : ℕ} (A : Hypermatrix m V R) :
    shaoPow A 0 = unitTensor 2 V := by
  cases m <;> exact congrArg (@unitTensor R _ _ 2 V) (Subsingleton.elim _ _)

@[simp, grind =] theorem shaoPow_zero_order_succ (A : Hypermatrix 0 V R) (k : ℕ) :
    shaoPow A (k + 1) = 0 := rfl

@[simp, grind =] theorem shaoPow_succ {d : ℕ} (A : Hypermatrix (d + 1) V R) (k : ℕ) :
    shaoPow A (k + 1) = generalMulTensor (shaoPow A k) A := rfl

/-- First Shao power of an order-`m` hypermatrix (`1 ≤ m`) equals `A` up to `castOrder`. -/
theorem shaoPow_one {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) :
    shaoPow A 1 = castOrder (by simp; omega) A := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change generalMulTensor (r := 1) (shaoPow A 0) A = _
  rw [shaoPow_zero, generalMulTensor_unitTensor_left]; rfl

/-- Majorization matrix of `shaoPow A 1` (`1 ≤ m`) equals `majorizationMatrix A`. -/
@[simp] theorem majorizationMatrix_shaoPow_one {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) :
    majorizationMatrix (shaoPow A 1) = majorizationMatrix A := by
  rw [shaoPow_one hm, majorizationMatrix_castOrder]

/-- Contracting `shaoPow A 1` (`1 ≤ m`) equals contracting `A`. -/
@[simp] theorem contract_shaoPow_one {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (x : V → R) :
    contract (shaoPow A 1) x = contract A x := by rw [shaoPow_one hm, contract_castOrder]

/-- Exponent addition law `𝒜^{a + b} = 𝒜^a 𝒜^b` (up to `castOrder`) for `1 ≤ m`. -/
theorem shaoPow_add {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (a b : ℕ) :
    shaoPow A (a + b) =
      castOrder (by simp [Nat.pow_add]) (generalMulTensor (shaoPow A a) (shaoPow A b)) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction b with
  | zero =>
    funext idx; change shaoPow A a idx =
      generalMulTensor (k := 1) (shaoPow A a) (shaoPow A 0) (idx ∘ Fin.cast _)
    rw [shaoPow_zero, generalMulTensor_unitTensor_right, castOrder_apply]; rfl
  | succ b ih =>
    funext idx; let idx₁ : Fin ((d + 1 - 1) ^ (a + b) * d + 1) → V := idx
    have hlhs : shaoPow A (a + (b + 1)) idx =
        generalMulTensor (generalMulTensor (shaoPow A a) (shaoPow A b)) A
          (idx₁ ∘ Fin.cast (by simp [Nat.pow_add])) := by
      change generalMulTensor (shaoPow A (a + b)) A idx₁ = _
      rw [ih, generalMulTensor_castOrder_left]; rfl
    let idx₂ : Fin ((d + 1 - 1) ^ a * ((d + 1 - 1) ^ b * d) + 1) → V :=
      idx ∘ Fin.cast (by simp [Nat.pow_add])
    have hrhs : (castOrder (by simp [Nat.pow_add])
        (generalMulTensor (shaoPow A a) (shaoPow A (b + 1)))) idx =
        generalMulTensor (generalMulTensor (shaoPow A a) (shaoPow A b)) A
          (idx₂ ∘ Fin.cast (by rw [Nat.mul_assoc])) := by
      change generalMulTensor (shaoPow A a) (generalMulTensor (shaoPow A b) A) idx₂ = _
      rw [← generalMulTensor_assoc]; rfl
    exact hlhs.trans hrhs.symm

/-- Exponent multiplication law `(𝒜^a)^b = 𝒜^{a * b}` (up to `castOrder`) for `1 ≤ m`. -/
theorem shaoPow_mul {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (a b : ℕ) :
    shaoPow (shaoPow A a) b = castOrder (by simp [Nat.pow_mul]) (shaoPow A (a * b)) := by
  classical induction b with
  | zero =>
    change shaoPow (shaoPow A a) 0 = castOrder _ (shaoPow A 0); rw [shaoPow_zero, shaoPow_zero]; rfl
  | succ b ih =>
    have hadd : shaoPow A (a * (b + 1)) = castOrder (by simp [Nat.mul_succ, Nat.pow_add])
        (generalMulTensor (shaoPow A (a * b)) (shaoPow A a)) := shaoPow_add hm A (a * b) a
    rw [shaoPow_succ, ih, generalMulTensor_castOrder_left, hadd, castOrder_castOrder]; rfl

/-- Majorization matrix of `shaoPow A (a + b)` (`1 ≤ m`) in terms of `shaoPow A a` and
`shaoPow A b`. -/
theorem majorizationMatrix_shaoPow_add {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R)
    (a b : ℕ) (u j : V) :
    majorizationMatrix (shaoPow A (a + b)) u j =
      contract (shaoPow A a) (fun v ↦ majorizationMatrix (shaoPow A b) v j) u := by
  rw [shaoPow_add hm, majorizationMatrix_castOrder, majorizationMatrix_generalMulTensor]

/-- Left majorization recurrence `M(𝒜^{k + 1})_{u, j} = (𝒜 (M(𝒜^k)_{·, j}))_u` for `1 ≤ m`. -/
theorem majorizationMatrix_shaoPow_succ {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R)
    (k : ℕ) (u j : V) :
    majorizationMatrix (shaoPow A (k + 1)) u j =
      contract A (fun v ↦ majorizationMatrix (shaoPow A k) v j) u := by
  rw [Nat.add_comm k 1, majorizationMatrix_shaoPow_add hm A 1 k u j, contract_shaoPow_one hm]

/-- Right majorization recurrence `M(𝒜^{k + 1})_{u, j} = (𝒜^k (M(𝒜)_{·, j}))_u` for `1 ≤ m`. -/
theorem majorizationMatrix_shaoPow_succ_right {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R)
    (k : ℕ) (u j : V) :
    majorizationMatrix (shaoPow A (k + 1)) u j =
      contract (shaoPow A k) (fun v ↦ majorizationMatrix A v j) u := by
  rw [majorizationMatrix_shaoPow_add hm A k 1 u j, majorizationMatrix_shaoPow_one hm]

/-- Contraction of `shaoPow A (a + b)` (`1 ≤ m`) composes contractions of `shaoPow A a` and
`shaoPow A b`. -/
theorem contract_shaoPow_add {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (a b : ℕ) (x : V → R) :
    contract (shaoPow A (a + b)) x = contract (shaoPow A a) (contract (shaoPow A b) x) := by
  rw [shaoPow_add hm, contract_castOrder, contract_generalMulTensor]

/-- Contraction recurrence `contract (shaoPow A (k + 1)) x = contract A (contract (shaoPow A k) x)`
for `1 ≤ m`. -/
theorem contract_shaoPow_succ {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (k : ℕ) (x : V → R) :
    contract (shaoPow A (k + 1)) x = contract A (contract (shaoPow A k) x) := by
  rw [Nat.add_comm k 1, contract_shaoPow_add hm A 1 k x, contract_shaoPow_one hm]

/-- For an order-`2` hypermatrix `ofMatrix M`, Shao tensor powers recover ordinary matrix powers. -/
theorem majorizationMatrix_shaoPow_ofMatrix [DecidableEq V] (M : Matrix V V R) (k : ℕ) :
    majorizationMatrix (shaoPow (ofMatrix M) k) = M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext u j; rw [majorizationMatrix_shaoPow_succ (by decide) (ofMatrix M) k u j, ih,
      contract_ofMatrix, Matrix.mulVec, dotProduct, pow_succ', Matrix.mul_apply]

end ShaoPow

section ShaoPowOrder
variable {V R : Type*} [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Shao's general tensor product preserves entrywise nonnegativity. -/
theorem IsNonneg.generalMulTensor {p q : ℕ} {A : Hypermatrix (p + 1) V R}
    {B : Hypermatrix (q + 1) V R} (hA : A.IsNonneg) (hB : B.IsNonneg) :
    (generalMulTensor A B).IsNonneg := by
  rw [isNonneg_iff] at hA hB ⊢
  intro idx; rw [generalMulTensor_apply, generalMul_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA _) (Finset.prod_nonneg fun j _ ↦ hB _)

/-- Every Shao power of an entrywise nonnegative hypermatrix is entrywise nonnegative. -/
theorem IsNonneg.shaoPow {m : ℕ} {A : Hypermatrix m V R} (hA : A.IsNonneg) (k : ℕ) :
    (shaoPow A k).IsNonneg := by
  classical
  cases m with
  | zero =>
    cases k with
    | zero => simpa [shaoPow_zero] using isNonneg_unitTensor 2 V
    | succ _ => exact isNonneg_zero
  | succ d =>
    induction k with
    | zero => simpa [shaoPow_zero] using isNonneg_unitTensor 2 V
    | succ k ih => exact ih.generalMulTensor hA

end ShaoPowOrder

/-! ### Section 3: Essential positivity, `changMap`, primitivity, and Shao's characterizations -/

section Primitivity
variable {m : ℕ} {V : Type*} [Fintype V]

/-- A real hypermatrix `A` is *essentially positive* if `A` is entrywise nonnegative and maps every
nonzero nonnegative vector strictly into the positive orthant under `contract A`. -/
def IsEssentiallyPositive (A : Hypermatrix m V ℝ) : Prop :=
  A.IsNonneg ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < contract A x i

theorem isEssentiallyPositive_def (A : Hypermatrix m V ℝ) :
    A.IsEssentiallyPositive =
      (A.IsNonneg ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < contract A x i) := rfl

@[simp, grind =] theorem isEssentiallyPositive_iff (A : Hypermatrix m V ℝ) :
    A.IsEssentiallyPositive ↔
      A.IsNonneg ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < contract A x i := Iff.rfl

/-- Contracting an order-`m` hypermatrix (`1 ≤ m`) with the standard basis vector `Pi.single j 1`
extracts column `j` of its majorization matrix. -/
theorem contract_single_one {R : Type*} [DecidableEq V] [CommSemiring R] (hm : 1 ≤ m)
    (A : Hypermatrix m V R) (j i : V) :
    contract A (Pi.single j 1) i = majorizationMatrix A i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [contract_apply_succ, majorizationMatrix_succ_apply, Finset.sum_eq_single (fun _ ↦ j)]
  · simp
  · intro t _ hne
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (Pi.single_eq_of_ne hl 1), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Entrywise positivity of `majorizationMatrix A` (`2 ≤ m`) is equivalent to strict positivity of
`contract A (Pi.single j 1)` for every standard basis vector. -/
theorem forall_majorizationMatrix_pos_iff_forall_contract_single_pos [DecidableEq V]
    (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) :
    (∀ i j : V, 0 < majorizationMatrix A i j) ↔
      ∀ j i : V, 0 < contract A (Pi.single j 1) i := by
  simp_rw [contract_single_one (by omega : 1 ≤ m)]
  exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩

/-- **Shao's characterization of essential positivity via `majorizationMatrix`**: for `2 ≤ m`, `A`
is essentially positive if and only if `A` is nonnegative and `majorizationMatrix A` is entrywise
strictly positive. -/
theorem isEssentiallyPositive_iff_majorizationMatrix_pos (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) :
    A.IsEssentiallyPositive ↔ A.IsNonneg ∧ ∀ i j : V, 0 < majorizationMatrix A i j := by
  classical
  refine ⟨fun ⟨hA, hpos⟩ ↦ ⟨hA, fun i j ↦ ?_⟩, fun ⟨hA, hM⟩ ↦ ⟨hA, fun x hx hne i ↦ ?_⟩⟩
  · rw [← contract_single_one (by omega : 1 ≤ m)]
    refine hpos (Pi.single j 1) (fun k ↦ by by_cases hkj : k = j <;> simp [hkj])
      (fun h0 ↦ by have h1 := congrFun h0 j; simp at h1) i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨j, hj0⟩ := exists_coord_ne_zero' hne
    have hj : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hj0)
    rw [contract_apply_succ]
    have hterm : 0 < A (Fin.cons i (fun _ : Fin (d + 1) ↦ j)) * ∏ _l : Fin (d + 1), x j := by
      rw [← majorizationMatrix_succ_apply A i j, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact mul_pos (hM i j) (pow_pos hj (d + 1))
    exact hterm.trans_le (Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (hA _) (Finset.prod_nonneg fun l _ ↦ hx (t l)))
      (Finset.mem_univ (fun _ ↦ j)))

/-- **Shao's characterization of essential positivity via basis contractions**: for `2 ≤ m`, `A` is
essentially positive if and only if `A` is nonnegative and `contract A (Pi.single j 1)` is strictly
positive for every `j : V`. -/
theorem isEssentiallyPositive_iff_contract_single_pos [DecidableEq V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) :
    A.IsEssentiallyPositive ↔ A.IsNonneg ∧ ∀ j i : V, 0 < contract A (Pi.single j 1) i := by
  rw [isEssentiallyPositive_iff_majorizationMatrix_pos hm,
    forall_majorizationMatrix_pos_iff_forall_contract_single_pos hm]

/-- The Chang–Pearson–Zhang homogeneous map `T_𝒜(x)_i = ((𝒜 x)_i)^{1/(m - 1)}`. -/
noncomputable def changMap (A : Hypermatrix m V ℝ) (x : V → ℝ) : V → ℝ :=
  fun i ↦ (contract A x i) ^ (1 / ((m - 1 : ℕ) : ℝ))

theorem changMap_def (A : Hypermatrix m V ℝ) (x : V → ℝ) :
    changMap A x = fun i ↦ (contract A x i) ^ (1 / ((m - 1 : ℕ) : ℝ)) := rfl

@[simp, grind =] theorem changMap_apply (A : Hypermatrix m V ℝ) (x : V → ℝ) (i : V) :
    changMap A x i = (contract A x i) ^ (1 / ((m - 1 : ℕ) : ℝ)) := rfl

/-- A real hypermatrix `A` is *primitive* (in the sense of Chang–Pearson–Zhang and Shao) if `A` is
entrywise nonnegative and some positive iterate `(changMap A)^[r]` (`0 < r`) maps every nonzero
nonnegative vector strictly into the positive orthant. -/
def IsPrimitive (A : Hypermatrix m V ℝ) : Prop :=
  A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧
    ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i

theorem isPrimitive_def (A : Hypermatrix m V ℝ) :
    A.IsPrimitive = (A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧
      ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i) := rfl

@[simp, grind =] theorem isPrimitive_iff (A : Hypermatrix m V ℝ) :
    A.IsPrimitive ↔ A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧
      ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i := Iff.rfl

/-- The *primitive degree* `γ(𝒜)` of `A`, defined as the least positive `r : ℕ` for which
`(changMap A)^[r]` maps every nonzero nonnegative vector into the positive orthant. -/
noncomputable def primitiveDegree (A : Hypermatrix m V ℝ) : ℕ :=
  sInf { r : ℕ | 0 < r ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i }

theorem primitiveDegree_def (A : Hypermatrix m V ℝ) : A.primitiveDegree =
    sInf { r : ℕ | 0 < r ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i } :=
  rfl

private lemma contract_pos_iff {d : ℕ} {B : Hypermatrix (d + 1) V ℝ} (hB : B.IsNonneg)
    {y : V → ℝ} (hy : ∀ j, 0 ≤ y j) (i : V) :
    0 < contract B y i ↔ ∃ t : Fin d → V, 0 < B (Fin.cons i t) ∧ ∀ l : Fin d, 0 < y (t l) := by
  rw [isNonneg_iff] at hB; rw [contract_apply_succ, Finset.sum_pos_iff_of_nonneg
    (fun t _ ↦ mul_nonneg (hB _) (Finset.prod_nonneg fun l _ ↦ hy (t l)))]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, hBt, hyt⟩ ↦ ⟨t, Finset.mem_univ t, ?_⟩⟩
  · refine ⟨lt_of_le_of_ne (hB _) fun h0 ↦ by rw [← h0, zero_mul] at ht; exact lt_irrefl 0 ht,
      fun l ↦ lt_of_le_of_ne (hy (t l)) fun h0 ↦ ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ l) h0.symm, mul_zero] at ht; exact lt_irrefl 0 ht
  · exact mul_pos hBt (Finset.prod_pos fun l _ ↦ hyt l)

private lemma rpow_pos_iff_of_nonneg {u α : ℝ} (hu : 0 ≤ u) (hα : α ≠ 0) : 0 < u ^ α ↔ 0 < u :=
  ⟨fun h ↦ lt_of_le_of_ne hu fun h0 ↦ by rw [← h0, Real.zero_rpow hα] at h; exact lt_irrefl 0 h,
    fun h ↦ Real.rpow_pos_of_pos h α⟩

private lemma isEssentiallyPositive_shaoPow_iff_majorizationMatrix_pos (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (r : ℕ) :
    (shaoPow A r).IsEssentiallyPositive ↔ ∀ i j : V, 0 < majorizationMatrix (shaoPow A r) i j := by
  have hord : 2 ≤ (m - 1) ^ r + 1 := by
    have := Nat.one_le_pow r (m - 1) (by omega); omega
  rw [isEssentiallyPositive_iff_majorizationMatrix_pos hord]
  exact ⟨And.right, fun h ↦ ⟨hA.shaoPow r, h⟩⟩

/-- Iterates of `changMap A` preserve entrywise nonnegativity when `A` is nonnegative. -/
theorem changMap_iterate_nonneg {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {r : ℕ}
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ (changMap A)^[r] x i := by
  induction r generalizing i with
  | zero => exact hx i
  | succ r ih =>
    rw [Function.iterate_succ_apply', changMap_apply]
    exact Real.rpow_nonneg (contract_nonneg hA ih i) _

/-- For `2 ≤ m`, `A.IsNonneg`, and `x ≥ 0`, coordinatewise strict positivity of `(changMap A)^[r] x`
is equivalent to coordinatewise strict positivity of `contract (shaoPow A r) x`. -/
theorem changMap_iterate_pos_iff_contract_shaoPow_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {r : ℕ} {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    0 < (changMap A)^[r] x i ↔ 0 < contract (shaoPow A r) x i := by
  classical
  have hα : (1 / ((m - 1 : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  induction r generalizing i with
  | zero =>
    change 0 < (changMap A)^[0] x i ↔ 0 < contract (r := 2) (shaoPow A 0) x i
    rw [Function.iterate_zero_apply, shaoPow_zero, contract_unitTensor_apply (by decide)]; simp
  | succ r ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [Function.iterate_succ_apply', changMap_apply,
      rpow_pos_iff_of_nonneg (contract_nonneg hA (changMap_iterate_nonneg hA hx) i) hα,
      contract_shaoPow_succ (Nat.succ_pos d) A r x,
      contract_pos_iff hA (changMap_iterate_nonneg hA hx) i,
      contract_pos_iff hA (contract_nonneg (hA.shaoPow r) hx) i]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ forall_congr' fun l ↦ ih (t l)

/-- For `2 ≤ m` and nonnegative `A`, `(changMap A)^[r]` maps every nonzero nonnegative vector into
the positive orthant if and only if `shaoPow A r` is essentially positive. -/
theorem forall_changMap_iterate_pos_iff_isEssentiallyPositive_shaoPow (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {r : ℕ} :
    (∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i) ↔
      (shaoPow A r).IsEssentiallyPositive := by
  rw [isEssentiallyPositive_iff]
  refine ⟨fun h ↦ ⟨hA.shaoPow r, fun x hx hne i ↦
      (changMap_iterate_pos_iff_contract_shaoPow_pos hm hA hx i).mp (h x hx hne i)⟩,
    fun ⟨_, h⟩ x hx hne i ↦
      (changMap_iterate_pos_iff_contract_shaoPow_pos hm hA hx i).mpr (h x hx hne i)⟩

/-- **Shao's tensor-power primitivity characterization**: for `2 ≤ m`, `A` is primitive if and only
if `A` is nonnegative and admits a positive Shao power `shaoPow A r` (`0 < r`) that is essentially
positive. -/
theorem isPrimitive_iff_exists_shaoPow_isEssentiallyPositive (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) :
    A.IsPrimitive ↔ A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧ (shaoPow A r).IsEssentiallyPositive := by
  rw [isPrimitive_iff]
  exact and_congr_right fun hA ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
    forall_changMap_iterate_pos_iff_isEssentiallyPositive_shaoPow hm hA

/-- **Shao's majorization-matrix primitivity characterization**: for `2 ≤ m`, `A` is primitive if
and only if `A` is nonnegative and `majorizationMatrix (shaoPow A r)` is entrywise strictly
positive for some `0 < r`. -/
theorem isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) : A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧ ∀ i j : V, 0 < majorizationMatrix (shaoPow A r) i j := by
  rw [isPrimitive_iff_exists_shaoPow_isEssentiallyPositive hm]
  exact and_congr_right fun hA ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
    isEssentiallyPositive_shaoPow_iff_majorizationMatrix_pos hm hA r

/-- If `A` is primitive, its primitive degree is strictly positive. -/
theorem IsPrimitive.primitiveDegree_pos {A : Hypermatrix m V ℝ} (h : A.IsPrimitive) :
    0 < A.primitiveDegree := by
  rw [primitiveDegree_def]
  exact (Nat.sInf_mem (s := { r : ℕ | 0 < r ∧ ∀ x : V → ℝ,
    (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i }) h.2).1

/-- If `A` is primitive, `(changMap A)^[A.primitiveDegree]` maps every nonzero nonnegative vector
strictly into the positive orthant. -/
theorem IsPrimitive.changMap_iterate_primitiveDegree_pos {A : Hypermatrix m V ℝ}
    (h : A.IsPrimitive) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) (i : V) :
    0 < (changMap A)^[A.primitiveDegree] x i := by
  rw [primitiveDegree_def]
  exact (Nat.sInf_mem (s := { r : ℕ | 0 < r ∧ ∀ x : V → ℝ,
    (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i }) h.2).2 x hx hne i

/-- If `2 ≤ m` and `A` is primitive, `shaoPow A A.primitiveDegree` is essentially positive. -/
theorem IsPrimitive.isEssentiallyPositive_shaoPow_primitiveDegree (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (h : A.IsPrimitive) :
    (shaoPow A A.primitiveDegree).IsEssentiallyPositive :=
  (forall_changMap_iterate_pos_iff_isEssentiallyPositive_shaoPow hm h.1).mp
    fun _ hx hne i ↦ h.changMap_iterate_primitiveDegree_pos hx hne i

/-- If `2 ≤ m` and `A` is primitive, `majorizationMatrix (shaoPow A A.primitiveDegree)` has
strictly positive entries. -/
theorem IsPrimitive.majorizationMatrix_shaoPow_primitiveDegree_pos (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (h : A.IsPrimitive) (i j : V) :
    0 < majorizationMatrix (shaoPow A A.primitiveDegree) i j :=
  (isEssentiallyPositive_shaoPow_iff_majorizationMatrix_pos hm h.1 _).mp
    (h.isEssentiallyPositive_shaoPow_primitiveDegree hm) i j

/-- Upper bound on `primitiveDegree` from strict positivity of `(changMap A)^[r]`. -/
theorem primitiveDegree_le_of_changMap_iterate_pos {A : Hypermatrix m V ℝ} {r : ℕ} (hr : 0 < r)
    (hpos : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i) :
    A.primitiveDegree ≤ r := Nat.sInf_le ⟨hr, hpos⟩

/-- Upper bound on `primitiveDegree` from essential positivity of `shaoPow A r`. -/
theorem primitiveDegree_le_of_isEssentiallyPositive_shaoPow (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {r : ℕ} (hr : 0 < r) (hpos : (shaoPow A r).IsEssentiallyPositive) :
    A.primitiveDegree ≤ r :=
  primitiveDegree_le_of_changMap_iterate_pos hr
    ((forall_changMap_iterate_pos_iff_isEssentiallyPositive_shaoPow hm hA).mpr hpos)

/-- Upper bound on `primitiveDegree` from entrywise strict positivity of
`majorizationMatrix (shaoPow A r)`. -/
theorem primitiveDegree_le_of_majorizationMatrix_shaoPow_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {r : ℕ} (hr : 0 < r)
    (hpos : ∀ i j : V, 0 < majorizationMatrix (shaoPow A r) i j) : A.primitiveDegree ≤ r :=
  primitiveDegree_le_of_isEssentiallyPositive_shaoPow hm hA hr
    ((isEssentiallyPositive_shaoPow_iff_majorizationMatrix_pos hm hA r).mpr hpos)

/-- Characterization of `primitiveDegree` via essential positivity of `shaoPow A r` (`2 ≤ m`). -/
theorem primitiveDegree_eq_sInf_shaoPow (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    A.primitiveDegree = sInf { r : ℕ | 0 < r ∧ (shaoPow A r).IsEssentiallyPositive } := by
  rw [primitiveDegree_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ forall_changMap_iterate_pos_iff_isEssentiallyPositive_shaoPow hm hA

/-- Characterization of `primitiveDegree` via entrywise positivity of
`majorizationMatrix (shaoPow A r)` (`2 ≤ m`). -/
theorem primitiveDegree_eq_sInf_majorizationMatrix (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) : A.primitiveDegree =
      sInf { r : ℕ | 0 < r ∧ ∀ i j : V, 0 < majorizationMatrix (shaoPow A r) i j } := by
  rw [primitiveDegree_eq_sInf_shaoPow hm hA]; congr 1; ext r
  exact and_congr_right fun _ ↦ isEssentiallyPositive_shaoPow_iff_majorizationMatrix_pos hm hA r

/-- Every essentially positive hypermatrix of order `2 ≤ m` is primitive. -/
theorem IsEssentiallyPositive.isPrimitive (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (h : A.IsEssentiallyPositive) : A.IsPrimitive := by
  rw [isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm]
  obtain ⟨hA, hM⟩ := (isEssentiallyPositive_iff_majorizationMatrix_pos hm A).mp h
  exact ⟨hA, 1, zero_lt_one, fun i j ↦ by
    rw [majorizationMatrix_shaoPow_one (by omega : 1 ≤ m)]; exact hM i j⟩

/-- Every essentially positive hypermatrix of order `2 ≤ m` has primitive degree `1`. -/
theorem IsEssentiallyPositive.primitiveDegree_eq_one (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (h : A.IsEssentiallyPositive) : A.primitiveDegree = 1 := by
  obtain ⟨hA, hM⟩ := (isEssentiallyPositive_iff_majorizationMatrix_pos hm A).mp h
  have hle : A.primitiveDegree ≤ 1 :=
    primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA zero_lt_one fun i j ↦ by
      rw [majorizationMatrix_shaoPow_one (by omega : 1 ≤ m)]; exact hM i j
  have hpos := (h.isPrimitive hm).primitiveDegree_pos; omega

/-- If `majorizationMatrix (shaoPow A T) u k > 0` for `0 < T` and nonnegative `A` (`2 ≤ m`), then
mode-`0` slice `u` of `A` contains at least one strictly positive entry. -/
theorem exists_pos_of_majorizationMatrix_shaoPow_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {T : ℕ} (hT : 0 < T) {u k : V}
    (huk : 0 < majorizationMatrix (shaoPow A T) u k) :
    ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = u ∧ 0 < A idx := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le' hT
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [majorizationMatrix_shaoPow_succ (Nat.succ_pos d) A T' u k,
    contract_pos_iff hA (fun v ↦ majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow T') v k) u]
    at huk
  rcases huk with ⟨t, ht, -⟩; exact ⟨Fin.cons u t, rfl, ht⟩

/-- **Column positivity persistence**: if column `k` of `majorizationMatrix (shaoPow A T)` is
strictly positive (`0 < T`), then column `k` of `majorizationMatrix (shaoPow A t)` remains strictly
positive for every `t ≥ T`. -/
theorem majorizationMatrix_shaoPow_pos_of_le (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) {T : ℕ} (hT : 0 < T) {k : V}
    (hcol : ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u k) {t : ℕ} (ht : T ≤ t) (u : V) :
    0 < majorizationMatrix (shaoPow A t) u k := by
  rcases Nat.exists_eq_add_of_le ht with ⟨c, rfl⟩; clear ht
  induction c generalizing u with
  | zero => simpa using hcol u
  | succ c ih =>
    obtain ⟨idx, h0, hpos⟩ := exists_pos_of_majorizationMatrix_shaoPow_pos hm hA hT (hcol u)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [← Nat.add_assoc, majorizationMatrix_shaoPow_succ (Nat.succ_pos d) A (T + c) u k,
      contract_pos_iff hA
        (fun v ↦ majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow (T + c)) v k) u]
    refine ⟨Fin.tail idx, ?_, fun l ↦ ih (Fin.tail idx l)⟩
    have hcons : Fin.cons u (Fin.tail idx) = idx := by rw [← h0]; exact Fin.cons_self_tail idx
    rwa [hcons]

/-- **Power invariance of primitivity**: for `2 ≤ m`, `A.IsNonneg`, and `0 < a`, the Shao tensor
power `shaoPow A a` is primitive if and only if `A` is primitive. -/
theorem isPrimitive_shaoPow_iff (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    {a : ℕ} (ha : 0 < a) : (shaoPow A a).IsPrimitive ↔ A.IsPrimitive := by
  have hord : 2 ≤ (m - 1) ^ a + 1 := by
    have : 1 ≤ (m - 1) ^ a := Nat.one_le_pow a (m - 1) (by omega)
    omega
  rw [isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hord,
    isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm]
  refine ⟨fun ⟨_, b, hb, hpos⟩ ↦ ⟨hA, a * b, Nat.mul_pos ha hb, fun i j ↦ ?_⟩,
    fun ⟨_, T, hT, hpos⟩ ↦ ⟨hA.shaoPow a, T, hT, fun i j ↦ ?_⟩⟩
  · have hmul := hpos i j
    rwa [shaoPow_mul (by omega : 1 ≤ m), majorizationMatrix_castOrder] at hmul
  · rw [shaoPow_mul (by omega : 1 ≤ m), majorizationMatrix_castOrder]
    exact majorizationMatrix_shaoPow_pos_of_le hm hA hT (fun u ↦ hpos u j)
      (Nat.le_mul_of_pos_left T ha) i

end Primitivity

/-! ### Section 4: Zero-nonzero pattern and majorization-supported matrix power equivalence -/

section ZeroPattern

/-- Zero-nonzero `{0, 1}`-indicator hypermatrix of `A`, with entry `0` where `A idx = 0` and `1`
where `A idx ≠ 0`. -/
noncomputable def zeroPattern {m : ℕ} {V R S : Type*} [Zero R] [Zero S] [One S]
    (A : Hypermatrix m V R) : Hypermatrix m V S :=
  fun idx ↦ by classical exact if A idx = 0 then 0 else 1

theorem zeroPattern_def {m : ℕ} {V R S : Type*} [Zero R] [Zero S] [One S]
    (A : Hypermatrix m V R) :
    (zeroPattern A : Hypermatrix m V S) =
      fun idx ↦ by classical exact if A idx = 0 then 0 else 1 := rfl

@[simp, grind =] theorem zeroPattern_apply {m : ℕ} {V R S : Type*} [Zero R] [Zero S] [One S]
    (A : Hypermatrix m V R) (idx : Fin m → V) :
    (zeroPattern A : Hypermatrix m V S) idx =
      by classical exact if A idx = 0 then 0 else 1 := rfl

/-- The `{0, 1}`-valued `zeroPattern` of any hypermatrix is entrywise nonnegative. -/
theorem isNonneg_zeroPattern {m : ℕ} {V R S : Type*} [Zero R] [Zero S] [One S] [Preorder S]
    [ZeroLEOneClass S] (A : Hypermatrix m V R) :
    (zeroPattern A : Hypermatrix m V S).IsNonneg := by
  rw [isNonneg_iff]
  intro idx; classical rw [zeroPattern_apply]; split_ifs <;> [exact le_rfl; exact zero_le_one]

/-- For `1 ≤ m` and nonnegative `A`, the zero-nonzero pattern of `majorizationMatrix (shaoPow A r)`
coincides with that of `majorizationMatrix (shaoPow (zeroPattern A) r)`. -/
theorem majorizationMatrix_shaoPow_zeroPattern_pos_iff {m : ℕ} {V : Type*} [Fintype V]
    (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {r : ℕ} (u j : V) :
    0 < majorizationMatrix (shaoPow (zeroPattern A : Hypermatrix m V ℝ) r) u j ↔
      0 < majorizationMatrix (shaoPow A r) u j := by
  classical
  have hZ : (zeroPattern A : Hypermatrix m V ℝ).IsNonneg := isNonneg_zeroPattern A
  have hentry (idx : Fin m → V) : 0 < (zeroPattern A : Hypermatrix m V ℝ) idx ↔ 0 < A idx := by
    rw [zeroPattern_apply]; by_cases h0 : A idx = 0
    · simp [h0]
    · simp [h0, lt_of_le_of_ne (hA idx) (Ne.symm h0)]
  induction r generalizing u with
  | zero => simp [shaoPow_zero]
  | succ r ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [majorizationMatrix_shaoPow_succ (Nat.succ_pos d) _ r u j,
      majorizationMatrix_shaoPow_succ (Nat.succ_pos d) A r u j,
      contract_pos_iff hZ (fun v ↦ majorizationMatrix_nonneg_of_isNonneg (hZ.shaoPow r) v j) u,
      contract_pos_iff hA (fun v ↦ majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) v j) u]
    exact exists_congr fun t ↦ and_congr (hentry _) (forall_congr' fun l ↦ ih (t l))

/-- For `2 ≤ m` and nonnegative `A`, primitivity depends only on `zeroPattern A`. -/
theorem isPrimitive_zeroPattern_iff {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    (zeroPattern A : Hypermatrix m V ℝ).IsPrimitive ↔ A.IsPrimitive := by
  rw [isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm,
    isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm]
  refine ⟨fun ⟨_, r, hr, hpos⟩ ↦ ⟨hA, r, hr, fun i j ↦
      (majorizationMatrix_shaoPow_zeroPattern_pos_iff (by omega) hA i j).mp (hpos i j)⟩,
    fun ⟨_, r, hr, hpos⟩ ↦ ⟨isNonneg_zeroPattern A, r, hr, fun i j ↦
      (majorizationMatrix_shaoPow_zeroPattern_pos_iff (by omega) hA i j).mpr (hpos i j)⟩⟩

/-- For `2 ≤ m` and nonnegative `A`, `zeroPattern A` and `A` have the same `primitiveDegree`. -/
theorem primitiveDegree_zeroPattern {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    (zeroPattern A : Hypermatrix m V ℝ).primitiveDegree = A.primitiveDegree := by
  rw [primitiveDegree_eq_sInf_majorizationMatrix hm (isNonneg_zeroPattern A),
    primitiveDegree_eq_sInf_majorizationMatrix hm hA]; congr 1; ext r
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    majorizationMatrix_shaoPow_zeroPattern_pos_iff (by omega) hA i j

private lemma matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ i j : V, 0 ≤ M i j) (r : ℕ) (i j : V) : 0 ≤ (M ^ r) i j := by
  induction r generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hM i v) (ih v)

private lemma mul_pos_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨lt_of_le_of_ne ha fun h0 ↦ by rw [← h0, zero_mul] at h; exact lt_irrefl 0 h,
      lt_of_le_of_ne hb fun h0 ↦ by rw [← h0, mul_zero] at h; exact lt_irrefl 0 h⟩,
    fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩

/-- For `2 ≤ m`, nonnegative majorization-supported `A` satisfies
`0 < majorizationMatrix (shaoPow A r) i j ↔ 0 < ((majorizationMatrix A) ^ r) i j` for every
`r : ℕ`. -/
theorem majorizationMatrix_shaoPow_pos_iff_pow_pos {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hsupp : A.IsMajorizationSupported) {r : ℕ} (i j : V) :
    0 < majorizationMatrix (shaoPow A r) i j ↔ 0 < ((majorizationMatrix A) ^ r) i j := by
  have hM : ∀ u v : V, 0 ≤ majorizationMatrix A u v := majorizationMatrix_nonneg_of_isNonneg hA
  induction r generalizing i with
  | zero =>
    change 0 < majorizationMatrix (m := 2) (shaoPow A 0) i j ↔
      0 < ((majorizationMatrix A) ^ 0) i j
    rw [shaoPow_zero, majorizationMatrix_unitTensor (by decide), pow_zero]
  | succ r ih =>
    rw [majorizationMatrix_shaoPow_succ (by omega : 1 ≤ m) A r i j,
      contract_eq_of_isMajorizationSupported hm hsupp, pow_succ', Matrix.mul_apply]
    have hlhs_nn (v : V) :
        0 ≤ majorizationMatrix A i v * (majorizationMatrix (shaoPow A r) v j) ^ (m - 1) :=
      mul_nonneg (hM i v)
        (pow_nonneg (majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) v j) _)
    have hrhs_nn (v : V) :
        0 ≤ majorizationMatrix A i v * ((majorizationMatrix A) ^ r) v j :=
      mul_nonneg (hM i v) (matrix_pow_nonneg hM r v j)
    rw [Finset.sum_pos_iff_of_nonneg (fun v _ ↦ hlhs_nn v),
      Finset.sum_pos_iff_of_nonneg (fun v _ ↦ hrhs_nn v)]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have hpow_pos_iff : 0 < (majorizationMatrix (shaoPow A r) v j) ^ (m - 1) ↔
        0 < majorizationMatrix (shaoPow A r) v j := by
      refine ⟨fun hp ↦ lt_of_le_of_ne
          (majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) v j) fun h0 ↦ ?_,
        fun hp ↦ pow_pos hp (m - 1)⟩
      rw [← h0, zero_pow (by omega : m - 1 ≠ 0)] at hp; exact lt_irrefl 0 hp
    rw [mul_pos_iff_of_nonneg (hM i v)
        (pow_nonneg (majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) v j) _),
      mul_pos_iff_of_nonneg (hM i v) (matrix_pow_nonneg hM r v j)]
    exact and_congr_right fun _ ↦ hpow_pos_iff.trans (ih v)

/-- A majorization-supported hypermatrix `A` (`2 ≤ m`) is primitive if and only if `A` is
nonnegative and `majorizationMatrix A` has a strictly positive matrix power. -/
theorem isPrimitive_iff_exists_majorizationMatrix_pow_pos {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hsupp : A.IsMajorizationSupported) :
    A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ r : ℕ, 0 < r ∧ ∀ i j : V, 0 < ((majorizationMatrix A) ^ r) i j := by
  rw [isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm]
  exact and_congr_right fun hA ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun j ↦
      majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp i j

/-- For `2 ≤ m` and nonnegative majorization-supported `A`, `primitiveDegree` equals the primitive
exponent of `majorizationMatrix A`. -/
theorem primitiveDegree_eq_sInf_majorizationMatrix_pow {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hsupp : A.IsMajorizationSupported) : A.primitiveDegree =
      sInf { r : ℕ | 0 < r ∧ ∀ i j : V, 0 < ((majorizationMatrix A) ^ r) i j } := by
  rw [primitiveDegree_eq_sInf_majorizationMatrix hm hA]; congr 1; ext r
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp i j

end ZeroPattern

/-! ### Section 5: Canonical examples and concrete witnesses on `Fin 2` -/

section Witnesses

/-- For `2 ≤ m`, the all-ones hypermatrix `allOnesTensor m V` is essentially positive. -/
theorem isEssentiallyPositive_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m) :
    (allOnesTensor m V : Hypermatrix m V ℝ).IsEssentiallyPositive := by
  rw [isEssentiallyPositive_iff_majorizationMatrix_pos hm]
  exact ⟨isNonneg_allOnesTensor m V, fun _ _ ↦ by simp⟩

/-- For `2 ≤ m`, the all-ones hypermatrix `allOnesTensor m V` is primitive. -/
theorem isPrimitive_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m) :
    (allOnesTensor m V : Hypermatrix m V ℝ).IsPrimitive :=
  (isEssentiallyPositive_allOnesTensor hm).isPrimitive hm

/-- For `2 ≤ m`, the all-ones hypermatrix `allOnesTensor m V` has primitive degree `1`. -/
@[simp] theorem primitiveDegree_allOnesTensor {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m) :
    (allOnesTensor m V : Hypermatrix m V ℝ).primitiveDegree = 1 :=
  (isEssentiallyPositive_allOnesTensor hm).primitiveDegree_eq_one hm

/-- On a nontrivial finite index type `V` (`2 ≤ m`), `unitTensor m V` is not primitive. -/
theorem not_isPrimitive_unitTensor {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (hm : 2 ≤ m) : ¬ (unitTensor m V : Hypermatrix m V ℝ).IsPrimitive := by
  rw [isPrimitive_iff_exists_majorizationMatrix_pow_pos hm (isMajorizationSupported_unitTensor m)]
  rintro ⟨_, r, -, hpos⟩; obtain ⟨i, j, hij⟩ := exists_pair_ne V
  have hij_pos := hpos i j
  rw [majorizationMatrix_unitTensor hm, one_pow, Matrix.one_apply] at hij_pos
  simp [hij] at hij_pos

/-- Concrete non-primitivity witness: `unitTensor 3 (Fin 2)` is nonnegative and not primitive. -/
theorem not_isPrimitive_unitTensor_fin_two :
    ¬ (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsPrimitive :=
  not_isPrimitive_unitTensor (by decide)

theorem exists_isPrimitive_fin_two : ∃ A : Hypermatrix 3 (Fin 2) ℝ, A.IsPrimitive :=
  ⟨allOnesTensor 3 (Fin 2), isPrimitive_allOnesTensor (by decide)⟩

theorem exists_isNonneg_not_isPrimitive_fin_two :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ, A.IsNonneg ∧ ¬ A.IsPrimitive :=
  ⟨unitTensor 3 (Fin 2), isNonneg_unitTensor 3 (Fin 2), not_isPrimitive_unitTensor_fin_two⟩

end Witnesses

end Hypermatrix
