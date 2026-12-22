module

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance
public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Completely Positive, Strongly Completely Positive, and Infinitely Divisible Cubic Tensors

Positivity and Hadamard product theory for `CubicTensor m n R := (Fin m → Fin n) → R`: sum and
congruence closure plus spectral bridges for `CubicTensor.IsPosSemidef`, symmetric rank-1 outer
powers, completely positive and strongly completely positive tensors (Qi–Xu–Xu 2014),
Schur/Hadamard products and powers (Luo–Qi 2016), and infinite divisibility.

## Main declarations

* `CubicTensor.isPosSemidef_sum`, `CubicTensor.isPosSemidef_allModeMatrixProd`,
  `CubicTensor.homogForm_eq_zero_of_isPosSemidef_of_odd`,
  `CubicTensor.isPosSemidef_iff_minZEigenvalue_nonneg`,
  `CubicTensor.isPosSemidef_iff_minHEigenvalue_nonneg`: sum and all-mode congruence closure,
  odd-order vanishing, and variational spectral bridges for `IsPosSemidef`.
* `CubicTensor.symOuterPow`: rank-1 outer power `∏ k, v (idx k)` with symmetry, scaling,
  multiplicativity, `allModeMatrixProd_symOuterPow`, `homogForm_symOuterPow`,
  `vecContract_symOuterPow`.
* `CubicTensor.IsCompletelyPositive`, `CubicTensor.IsStronglyCompletelyPositive`: Qi–Xu–Xu (2014)
  decompositions, weighted constructors `isCompletelyPositive_of_sum_smul_symOuterPow` and
  `isStronglyCompletelyPositive_of_sum_smul_symOuterPow`, even-order positivity, and H-eigenvalue
  positivity for **all** orders `1 ≤ m` (`IsStronglyCompletelyPositive.pos_of_isHEigenvalue`).
* `CubicTensor.entryMap`, `CubicTensor.hadamardProd`, `CubicTensor.hadamardPow`,
  `CubicTensor.hadamardRpow`, `CubicTensor.IsInfinitelyDivisible`: Luo–Qi (2016) Hadamard closure
  and `isInfinitelyDivisible_of_forall_pos_isCompletelyPositive_hadamardRpow`.
* Witnesses: `not_isStronglyCompletelyPositive_const_one` (`2 ≤ m`, `2 ≤ n`) and
  `CubicTensor.posDefNotHadamardSqWitness`
  (`not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness`).

## References

* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private algebraic and linear-span helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : ∃ i : Fin n, x i ≠ 0 := by
  by_contra h; push Not at h; exact hx (funext h)

private lemma single_one_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
  by_cases hij : j = i <;> simp [hij]

private lemma span_range_single_one_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range fun i : Fin n ↦ Pi.single i (1 : ℝ)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) from funext fun j ↦ by simp [Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_dotProduct_ne_zero_of_span_eq_top {r n : ℕ} {v : Fin r → Fin n → ℝ}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ k : Fin r, v k ⬝ᵥ x ≠ 0 := by
  by_contra hall; push Not at hall
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y ⬝ᵥ x, map_add' := fun a b ↦ add_dotProduct a b x
      map_smul' := fun c a ↦ by simp [smul_dotProduct] }
  have htop : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ LinearMap.ker φ :=
    hspan ▸ Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hall k)
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx
  have hpos : 0 < x ⬝ᵥ x := by
    rw [show x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 by simp [dotProduct, sq]]
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  linarith [show x ⬝ᵥ x = 0 from htop trivial]

private lemma sum_ite_eq_coord_zero {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (i : Fin n) (f : Fin n → R) :
    (∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i then ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, f (idx k) else 0) =
      (∑ j : Fin n, f j) ^ (m - 1) := by
  let g : Fin m → Fin n → R := fun k j ↦ if k = ⟨0, hm⟩ then (if j = i then 1 else 0) else f j
  have hprod : ∏ k : Fin m, ∑ j : Fin n, g k j = (∑ j : Fin n, f j) ^ (m - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
    have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ∑ j : Fin n, g k j =
        ∏ _k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), ∑ j : Fin n, f j :=
      Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
    rw [show ∑ j : Fin n, g ⟨0, hm⟩ j = 1 by simp [g], one_mul, hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hprod, show (∏ k : Fin m, ∑ j : Fin n, g k j) =
      ∑ idx : Fin m → Fin n, ∏ k : Fin m, g k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum g]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (idx k)) (Finset.mem_univ ⟨0, hm⟩)]
  have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, g k (idx k) =
      ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, f (idx k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
  rw [hrest]; split_ifs with hi <;> simp [g, hi]

section SumHelpers
/-- Finite sums of symmetric cubic tensors are symmetric. -/
theorem isSymmetric_sum {m n : ℕ} {R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    {f : ι → CubicTensor m n R} (hf : ∀ k ∈ s, (f k).IsSymmetric) :
    (∑ k ∈ s, f k).IsSymmetric := by
  classical
  induction s using Finset.induction with
  | empty => exact isSymmetric_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isSymmetric_add (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

@[simp] theorem homogForm_sum {m n : ℕ} {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → CubicTensor m n R) (x : Fin n → R) :
    (∑ k ∈ s, f k).homogForm x = ∑ k ∈ s, (f k).homogForm x := by
  classical
  induction s using Finset.induction <;> simp_all

@[simp] theorem vecContract_sum {m n : ℕ} {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → CubicTensor m n R) (x : Fin n → R) :
    (∑ k ∈ s, f k).vecContract x = ∑ k ∈ s, (f k).vecContract x := by
  classical
  induction s using Finset.induction <;> simp_all
end SumHelpers

/-! ### Section 1: Positive semidefinite closure and spectral bridges -/

section PosSemidef
variable {m n : ℕ}

/-- Finite sum of positive semidefinite cubic tensors is positive semidefinite. -/
theorem isPosSemidef_sum {ι : Type*} (s : Finset ι) {f : ι → CubicTensor m n ℝ}
    (hf : ∀ k ∈ s, (f k).IsPosSemidef) : (∑ k ∈ s, f k).IsPosSemidef :=
  fun x ↦ by rw [homogForm_sum]; exact Finset.sum_nonneg fun k hk ↦ hf k hk x

/-- Simultaneous all-mode matrix congruence preserves positive semidefiniteness for any `B`. -/
theorem isPosSemidef_allModeMatrixProd {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef)
    (B : Matrix (Fin n) (Fin n) ℝ) : (A.allModeMatrixProd B).IsPosSemidef :=
  fun x ↦ by rw [homogForm_allModeMatrixProd]; exact hA (Bᵀ *ᵥ x)

/-- Odd-order vanishing: any odd-order positive semidefinite tensor has identically zero
homogeneous form `A.homogForm x = 0`. -/
theorem homogForm_eq_zero_of_isPosSemidef_of_odd (ho : Odd m) {A : CubicTensor m n ℝ}
    (hA : A.IsPosSemidef) (x : Fin n → ℝ) : A.homogForm x = 0 := by
  have h1 : 0 ≤ A.homogForm x := hA x
  have h2 : 0 ≤ A.homogForm (-x) := hA (-x)
  have hodd : A.homogForm (-x) = -A.homogForm x := by
    rw [show (-x) = (-1 : ℝ) • x by simp, homogForm_smul, ho.neg_one_pow, neg_one_mul]
  linarith

/-- Z-eigenvalue characterization of positive semidefiniteness for even-order (`m ≥ 2`) symmetric
cubic tensors in dimension `n ≥ 1`. -/
theorem isPosSemidef_iff_minZEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosSemidef ↔ 0 ≤ A.minZEigenvalue := by
  rw [isPosSemidef_iff]; exact forall_homogForm_nonneg_iff_minZEigenvalue_nonneg hm_even hm hn hA

/-- H-eigenvalue characterization of positive semidefiniteness for even-order (`m ≥ 2`) symmetric
cubic tensors in dimension `n ≥ 1`. -/
theorem isPosSemidef_iff_minHEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosSemidef ↔ 0 ≤ A.minHEigenvalue := by
  rw [isPosSemidef_iff]; exact forall_homogForm_nonneg_iff_minHEigenvalue_nonneg hm_even hm hn hA

end PosSemidef

/-! ### Section 2: Symmetric rank-1 outer powers, CP, and strongly CP tensors -/

section SymOuterPow

/-- Symmetric rank-1 outer power `v^{⊗ m}` of a vector `v : Fin n → R`, with entries
`∏ k : Fin m, v (idx k)`. -/
def symOuterPow (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → R) :
    CubicTensor m n R := fun idx ↦ ∏ k : Fin m, v (idx k)

theorem symOuterPow_def (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → R) :
    symOuterPow m v = fun idx ↦ ∏ k : Fin m, v (idx k) := rfl

@[simp, grind =] theorem symOuterPow_apply (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin n → R) (idx : Fin m → Fin n) : symOuterPow m v idx = ∏ k : Fin m, v (idx k) := rfl

/-- Every symmetric rank-1 outer power `symOuterPow m v` is a symmetric cubic tensor. -/
theorem isSymmetric_symOuterPow (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] (v : Fin n → R) :
    (symOuterPow m v).IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx
  simp only [symOuterPow_apply, Function.comp_apply]; exact Equiv.prod_comp π (fun k ↦ v (idx k))

/-- `symOuterPow m 0 = 0` whenever `1 ≤ m`. -/
theorem symOuterPow_zero {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 1 ≤ m) :
    symOuterPow m (0 : Fin n → R) = 0 := by
  funext idx; simp [symOuterPow_apply, zero_pow (by omega : m ≠ 0)]

@[simp] theorem symOuterPow_one (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] :
    symOuterPow m (fun _ : Fin n ↦ (1 : R)) = fun _ ↦ 1 := by funext idx; simp [symOuterPow_apply]

/-- Scaling homogeneity of `symOuterPow`: `(c • v)^{⊗ m} = c ^ m • v^{⊗ m}`. -/
theorem symOuterPow_smul (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] (c : R) (v : Fin n → R) :
    symOuterPow m (c • v) = (c ^ m) • symOuterPow m v := by
  funext idx; simp [symOuterPow_apply, Finset.prod_mul_distrib]

/-- Pointwise multiplicativity of `symOuterPow`: `(u * w)^{⊗ m} = u^{⊗ m} * w^{⊗ m}`. -/
theorem symOuterPow_mul (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R] (u w : Fin n → R) :
    symOuterPow m (u * w) = symOuterPow m u * symOuterPow m w := by
  funext idx; simp [symOuterPow_apply, Finset.prod_mul_distrib]

/-- Equivariance of `symOuterPow` under `allModeMatrixProd`:
`(symOuterPow m v).allModeMatrixProd B = symOuterPow m (B *ᵥ v)`. -/
theorem allModeMatrixProd_symOuterPow (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin n → R) (B : Matrix (Fin n) (Fin n) R) :
    (symOuterPow m v).allModeMatrixProd B = symOuterPow m (B *ᵥ v) := by
  funext idx; rw [allModeMatrixProd_apply, symOuterPow_apply]
  have hprod : ∏ k : Fin m, (B *ᵥ v) (idx k) =
      ∑ jdx : Fin m → Fin n, ∏ k : Fin m, (B (idx k) (jdx k) * v (jdx k)) := by
    simp only [Matrix.mulVec, dotProduct]
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum fun (k : Fin m) (j : Fin n) ↦
      B (idx k) j * v j
  rw [hprod]
  exact Finset.sum_congr rfl fun jdx _ ↦ by
    rw [symOuterPow_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem homogForm_symOuterPow (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R]
    (v x : Fin n → R) : (symOuterPow m v).homogForm x = (v ⬝ᵥ x) ^ m := by
  rw [homogForm_def]
  have hprod : (v ⬝ᵥ x) ^ m =
      ∑ idx : Fin m → Fin n, ∏ k : Fin m, (v (idx k) * x (idx k)) := by
    rw [show (v ⬝ᵥ x) ^ m = ∏ _k : Fin m, ∑ i : Fin n, v i * x i by simp [dotProduct]]
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum fun (_ : Fin m) (i : Fin n) ↦ v i * x i
  rw [hprod]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [symOuterPow_apply, Finset.prod_mul_distrib]

/-- Vector contraction of a symmetric rank-1 outer power when `1 ≤ m`:
`(symOuterPow m v).vecContract x = (v ⬝ᵥ x) ^ (m - 1) • v`. -/
theorem vecContract_symOuterPow {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 1 ≤ m)
    (v x : Fin n → R) : (symOuterPow m v).vecContract x = (v ⬝ᵥ x) ^ (m - 1) • v := by
  funext i; rw [vecContract_apply_of_pos hm, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm⟩ = i then symOuterPow m v idx *
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0) =
      v i * if idx ⟨0, hm⟩ = i then
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (v (idx k) * x (idx k)) else 0 := by
    split_ifs with hi
    · rw [symOuterPow_apply, ← Finset.mul_prod_erase Finset.univ (fun k ↦ v (idx k))
        (Finset.mem_univ ⟨0, hm⟩), hi, mul_assoc, Finset.prod_mul_distrib]
    · simp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_ite_eq_coord_zero hm i (fun j ↦ v j * x j)]; rfl

private lemma symOuterPow_single_one_eq_ite (m : ℕ) {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin n) (idx : Fin m → Fin n) :
    symOuterPow m (Pi.single i (1 : R)) idx = if ∀ k : Fin m, idx k = i then 1 else 0 := by
  rw [symOuterPow_apply]; split_ifs with hall
  · exact Finset.prod_eq_one fun k _ ↦ by rw [hall k, Pi.single_eq_same]
  · push Not at hall; obtain ⟨k, hk⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk])

private lemma diagonal_eq_sum_smul_symOuterPow {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 1 ≤ m)
    (d : Fin n → R) :
    diagonal (m := m) d = ∑ i : Fin n, d i • symOuterPow m (Pi.single i (1 : R)) := by
  funext idx; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    symOuterPow_single_one_eq_ite m, mul_ite, mul_one, mul_zero, diagonal_apply,
    show 0 < m from hm, ↓reduceDIte]
  split_ifs with hc
  · rw [Finset.sum_eq_single (idx ⟨0, hm⟩)]
    · simp [hc]
    · intro j _ hj; split_ifs with hall
      · exact absurd (hall ⟨0, hm⟩).symm hj
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hall
    · exact absurd (fun k ↦ (hall k).trans (hall ⟨0, hm⟩).symm) hc
    · rfl

end SymOuterPow

section CompletelyPositive
variable {m n : ℕ}

/-- A real cubic tensor `A` is **completely positive** (Qi–Xu–Xu 2014) if it decomposes as a finite
sum `∑ k : Fin r, symOuterPow m (v k)` of symmetric outer powers of entrywise nonnegative vectors
`v k : Fin n → ℝ`. -/
def IsCompletelyPositive (A : CubicTensor m n ℝ) : Prop :=
  ∃ (r : ℕ) (v : Fin r → Fin n → ℝ), (∀ k i, 0 ≤ v k i) ∧ A = ∑ k : Fin r, symOuterPow m (v k)

theorem isCompletelyPositive_def (A : CubicTensor m n ℝ) :
    A.IsCompletelyPositive = (∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
      (∀ k i, 0 ≤ v k i) ∧ A = ∑ k : Fin r, symOuterPow m (v k)) := rfl

@[simp, grind =] theorem isCompletelyPositive_iff (A : CubicTensor m n ℝ) :
    A.IsCompletelyPositive ↔ ∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
      (∀ k i, 0 ≤ v k i) ∧ A = ∑ k : Fin r, symOuterPow m (v k) := Iff.rfl

/-- A real cubic tensor `A` is **strongly completely positive** (Qi–Xu–Xu 2014) if it admits a
completely positive decomposition `A = ∑ k : Fin r, symOuterPow m (v k)` whose nonnegative factor
vectors `v k` span `Fin n → ℝ`. -/
def IsStronglyCompletelyPositive (A : CubicTensor m n ℝ) : Prop :=
  ∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
    (∀ k i, 0 ≤ v k i) ∧ Submodule.span ℝ (Set.range v) = ⊤ ∧
      A = ∑ k : Fin r, symOuterPow m (v k)

theorem isStronglyCompletelyPositive_def (A : CubicTensor m n ℝ) :
    A.IsStronglyCompletelyPositive = (∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
      (∀ k i, 0 ≤ v k i) ∧ Submodule.span ℝ (Set.range v) = ⊤ ∧
        A = ∑ k : Fin r, symOuterPow m (v k)) := rfl

@[simp, grind =] theorem isStronglyCompletelyPositive_iff (A : CubicTensor m n ℝ) :
    A.IsStronglyCompletelyPositive ↔ ∃ (r : ℕ) (v : Fin r → Fin n → ℝ),
      (∀ k i, 0 ≤ v k i) ∧ Submodule.span ℝ (Set.range v) = ⊤ ∧
        A = ∑ k : Fin r, symOuterPow m (v k) := Iff.rfl

/-- Every strongly completely positive tensor is completely positive. -/
theorem IsStronglyCompletelyPositive.isCompletelyPositive {A : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) : A.IsCompletelyPositive := by
  rcases hA with ⟨r, v, hv, _, hsum⟩; exact ⟨r, v, hv, hsum⟩

/-- Every completely positive tensor is symmetric. -/
theorem IsCompletelyPositive.isSymmetric {A : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive) :
    A.IsSymmetric := by
  rcases hA with ⟨r, v, _, rfl⟩; exact isSymmetric_sum _ fun k _ ↦ isSymmetric_symOuterPow m (v k)

/-- Every strongly completely positive tensor is symmetric. -/
theorem IsStronglyCompletelyPositive.isSymmetric {A : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) : A.IsSymmetric := hA.isCompletelyPositive.isSymmetric

/-- Every completely positive tensor is entrywise nonnegative. -/
theorem IsCompletelyPositive.apply_nonneg {A : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive)
    (idx : Fin m → Fin n) : 0 ≤ A idx := by
  rcases hA with ⟨r, v, hv, rfl⟩; simp only [Finset.sum_apply, symOuterPow_apply]
  exact Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun j _ ↦ hv k (idx j)

/-- Every completely positive tensor is copositive. -/
theorem IsCompletelyPositive.isCopositive {A : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive) :
    A.IsCopositive := by
  rw [isCopositive_iff]; intro x hx; rw [homogForm_def]
  exact Finset.sum_nonneg fun idx _ ↦
    mul_nonneg (hA.apply_nonneg idx) (Finset.prod_nonneg fun k _ ↦ hx (idx k))

/-- The zero cubic tensor is completely positive. -/
theorem isCompletelyPositive_zero : (0 : CubicTensor m n ℝ).IsCompletelyPositive :=
  ⟨0, Fin.elim0, fun k ↦ k.elim0, by simp⟩

/-- The outer power `symOuterPow m v` of a nonnegative vector `v` is completely positive. -/
theorem isCompletelyPositive_symOuterPow {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (symOuterPow m v).IsCompletelyPositive := ⟨1, fun _ ↦ v, fun _ i ↦ hv i, by simp⟩

/-- The all-ones tensor `fun _ ↦ 1` is completely positive for every order `m` and dimension `n`. -/
theorem isCompletelyPositive_const_one :
    IsCompletelyPositive (fun _ : Fin m → Fin n ↦ (1 : ℝ)) := by
  rw [← symOuterPow_one m]; exact isCompletelyPositive_symOuterPow fun _ ↦ zero_le_one

/-- Sum of two completely positive tensors is completely positive. -/
theorem IsCompletelyPositive.add {A B : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive)
    (hB : B.IsCompletelyPositive) : (A + B).IsCompletelyPositive := by
  rcases hA with ⟨r₁, v₁, hv₁, rfl⟩; rcases hB with ⟨r₂, v₂, hv₂, rfl⟩
  refine ⟨r₁ + r₂, Fin.addCases v₁ v₂, fun k i ↦ ?_, ?_⟩
  · induction k using Fin.addCases with
    | left p => simpa using hv₁ p i
    | right q => simpa using hv₂ q i
  · rw [Fin.sum_univ_add]; simp

/-- Adding a completely positive tensor to a strongly completely positive tensor yields a strongly
completely positive tensor. -/
theorem IsStronglyCompletelyPositive.add_of_isCompletelyPositive {A B : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) (hB : B.IsCompletelyPositive) :
    (A + B).IsStronglyCompletelyPositive := by
  rcases hA with ⟨r₁, v₁, hv₁, hspan₁, rfl⟩; rcases hB with ⟨r₂, v₂, hv₂, rfl⟩
  let v : Fin (r₁ + r₂) → Fin n → ℝ := Fin.addCases v₁ v₂
  refine ⟨r₁ + r₂, v, fun k i ↦ ?_, ?_, ?_⟩
  · induction k using Fin.addCases with
    | left p => simpa [v] using hv₁ p i
    | right q => simpa [v] using hv₂ q i
  · rw [eq_top_iff, ← hspan₁]; refine Submodule.span_mono ?_
    rintro _ ⟨p, rfl⟩; exact ⟨Fin.castAdd r₂ p, by simp [v]⟩
  · rw [Fin.sum_univ_add]; simp [v]

/-- Sum of two strongly completely positive tensors is strongly completely positive. -/
theorem IsStronglyCompletelyPositive.add {A B : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) (hB : B.IsStronglyCompletelyPositive) :
    (A + B).IsStronglyCompletelyPositive :=
  hA.add_of_isCompletelyPositive hB.isCompletelyPositive

/-- Weighted nonnegative rank-1 decomposition constructor for `IsCompletelyPositive` (`1 ≤ m`). -/
theorem isCompletelyPositive_of_sum_smul_symOuterPow (hm : 1 ≤ m) {r : ℕ} {c : Fin r → ℝ}
    {u : Fin r → Fin n → ℝ} {A : CubicTensor m n ℝ} (hc : ∀ k, 0 ≤ c k)
    (hu : ∀ k i, 0 ≤ u k i) (hA : A = ∑ k : Fin r, c k • symOuterPow m (u k)) :
    A.IsCompletelyPositive := by
  let v : Fin r → Fin n → ℝ := fun k ↦ (c k) ^ ((m : ℝ)⁻¹) • u k
  refine ⟨r, v, fun k i ↦ mul_nonneg (Real.rpow_nonneg (hc k) _) (hu k i), ?_⟩
  rw [hA]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symOuterPow_smul, ← Real.rpow_natCast, ← Real.rpow_mul (hc k),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Weighted positive rank-1 decomposition constructor for `IsStronglyCompletelyPositive`
(`1 ≤ m`). -/
theorem isStronglyCompletelyPositive_of_sum_smul_symOuterPow (hm : 1 ≤ m) {r : ℕ} {c : Fin r → ℝ}
    {u : Fin r → Fin n → ℝ} {A : CubicTensor m n ℝ} (hc : ∀ k, 0 < c k)
    (hu : ∀ k i, 0 ≤ u k i) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (hA : A = ∑ k : Fin r, c k • symOuterPow m (u k)) :
    A.IsStronglyCompletelyPositive := by
  let v : Fin r → Fin n → ℝ := fun k ↦ (c k) ^ ((m : ℝ)⁻¹) • u k
  refine ⟨r, v, fun k i ↦ mul_nonneg (Real.rpow_nonneg (hc k).le _) (hu k i), ?_, ?_⟩
  · rw [eq_top_iff, ← hspan, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    have hr_ne : (c k) ^ ((m : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos (hc k) _).ne'
    have hvk : u k = ((c k) ^ ((m : ℝ)⁻¹))⁻¹ • v k := by simp [v, inv_smul_smul₀ hr_ne]
    rw [hvk]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [hA]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [symOuterPow_smul, ← Real.rpow_natCast, ← Real.rpow_mul (hc k).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Nonnegative scalar multiplication preserves `IsCompletelyPositive` when `1 ≤ m`. -/
theorem IsCompletelyPositive.smul (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) {A : CubicTensor m n ℝ}
    (hA : A.IsCompletelyPositive) : (c • A).IsCompletelyPositive := by
  rcases hA with ⟨r, u, hu, rfl⟩
  exact isCompletelyPositive_of_sum_smul_symOuterPow hm (fun _ ↦ hc) hu Finset.smul_sum

/-- Positive scalar multiplication preserves `IsStronglyCompletelyPositive` when `1 ≤ m`. -/
theorem IsStronglyCompletelyPositive.smul (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    {A : CubicTensor m n ℝ} (hA : A.IsStronglyCompletelyPositive) :
    (c • A).IsStronglyCompletelyPositive := by
  rcases hA with ⟨r, u, hu, hspan, rfl⟩
  exact isStronglyCompletelyPositive_of_sum_smul_symOuterPow hm (fun _ ↦ hc) hu hspan
    Finset.smul_sum

/-- Nonnegative all-mode matrix multiplication preserves `IsCompletelyPositive`. -/
theorem IsCompletelyPositive.allModeMatrixProd {A : CubicTensor m n ℝ}
    (hA : A.IsCompletelyPositive) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    (A.allModeMatrixProd B).IsCompletelyPositive := by
  rcases hA with ⟨r, v, hv, rfl⟩
  refine ⟨r, fun k ↦ B *ᵥ v k, fun k i ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hv k j)
  · funext idx; simp only [allModeMatrixProd_apply, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← allModeMatrixProd_apply, allModeMatrixProd_symOuterPow]

/-- Exact complete positivity criterion for diagonal cubic tensors (`1 ≤ m`). -/
theorem isCompletelyPositive_diagonal_iff (hm : 1 ≤ m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsCompletelyPositive ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.apply_nonneg (fun _ ↦ i),
    fun hd ↦ isCompletelyPositive_of_sum_smul_symOuterPow hm hd single_one_nonneg
      (diagonal_eq_sum_smul_symOuterPow hm d)⟩

/-- Exact strong complete positivity criterion for diagonal cubic tensors (`1 ≤ m`). -/
theorem isStronglyCompletelyPositive_diagonal_iff (hm : 1 ≤ m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsStronglyCompletelyPositive ↔ ∀ i, 0 < d i := by
  refine ⟨fun h i ↦ ?_, fun hd ↦ isStronglyCompletelyPositive_of_sum_smul_symOuterPow hm hd
    single_one_nonneg (span_range_single_one_eq_top n) (diagonal_eq_sum_smul_symOuterPow hm d)⟩
  rcases h with ⟨r, v, hv, hspan, hsum⟩
  have hdiag : d i = ∑ k : Fin r, (v k i) ^ m := by
    have hval := congrFun hsum (fun _ : Fin m ↦ i)
    rw [diagonal_apply_const (show 0 < m from hm)] at hval
    simpa only [Finset.sum_apply, symOuterPow_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hval
  have hnn : 0 ≤ d i := by rw [hdiag]; exact Finset.sum_nonneg fun k _ ↦ pow_nonneg (hv k i) m
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hall : ∀ k : Fin r, v k i = 0 := fun k ↦ eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ pow_nonneg (hv j i) m)).mp
      (hdiag.symm.trans h0.symm) k (Finset.mem_univ k)
  let proj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have htop : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ LinearMap.ker proj :=
    hspan ▸ Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hall k)
  have h1 : proj (Pi.single i (1 : ℝ)) = 0 := htop trivial
  simp [proj] at h1

/-- The identity tensor `identity m n` is strongly completely positive for every `1 ≤ m`. -/
theorem isStronglyCompletelyPositive_identity (hm : 1 ≤ m) :
    (identity m n : CubicTensor m n ℝ).IsStronglyCompletelyPositive := by
  rw [identity_def, isStronglyCompletelyPositive_diagonal_iff hm]; exact fun _ ↦ zero_lt_one

/-- The identity tensor `identity m n` is completely positive for every `1 ≤ m`. -/
theorem isCompletelyPositive_identity (hm : 1 ≤ m) :
    (identity m n : CubicTensor m n ℝ).IsCompletelyPositive :=
  (isStronglyCompletelyPositive_identity hm).isCompletelyPositive

/-- Every even-order completely positive cubic tensor is positive semidefinite (Qi–Xu–Xu 2014). -/
theorem IsCompletelyPositive.isPosSemidef (he : Even m) {A : CubicTensor m n ℝ}
    (hA : A.IsCompletelyPositive) : A.IsPosSemidef := by
  rcases hA with ⟨r, v, _, rfl⟩; intro x; rw [homogForm_sum]
  exact Finset.sum_nonneg fun k _ ↦ by rw [homogForm_symOuterPow]; exact he.pow_nonneg (v k ⬝ᵥ x)

/-- Every even-order strongly completely positive cubic tensor is positive definite
(Qi–Xu–Xu 2014). -/
theorem IsStronglyCompletelyPositive.isPosDef (he : Even m) {A : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) : A.IsPosDef := by
  rcases hA with ⟨r, v, _, hspan, rfl⟩; rw [isPosDef_iff]; intro x hx
  obtain ⟨k₀, hk₀⟩ := exists_dotProduct_ne_zero_of_span_eq_top hspan hx
  rw [homogForm_sum]
  exact Finset.sum_pos' (fun k _ ↦ by rw [homogForm_symOuterPow]; exact he.pow_nonneg (v k ⬝ᵥ x))
    ⟨k₀, Finset.mem_univ k₀, by rw [homogForm_symOuterPow]; exact he.pow_pos hk₀⟩

/-- **Qi–Xu–Xu (2014) H-eigenvalue positivity**: for **every** order `1 ≤ m` (both even and odd!),
every real H-eigenvalue `lam` of a strongly completely positive cubic tensor `A` satisfies
`0 < lam`. -/
theorem IsStronglyCompletelyPositive.pos_of_isHEigenvalue (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) {lam : ℝ} (hlam : A.IsHEigenvalue lam) :
    0 < lam := by
  obtain ⟨x, hx⟩ := (isHEigenvalue_iff A lam).mp hlam
  have hx_ne : x ≠ 0 := hx.ne_zero
  rcases Nat.even_or_odd m with he | ho
  · have hpos : 0 < A.homogForm x := (isPosDef_iff A).mp (hA.isPosDef he) x hx_ne
    have hsum : 0 ≤ ∑ i : Fin n, x i ^ m := Finset.sum_nonneg fun i _ ↦ he.pow_nonneg (x i)
    rw [hx.homogForm_eq hm] at hpos; exact pos_of_mul_pos_left hpos hsum
  · have he1 : Even (m - 1) := by rcases ho with ⟨d, hd⟩; exact ⟨d, by omega⟩
    rcases hA with ⟨r, v, hv, hspan, rfl⟩
    have hvec_eq (i : Fin n) :
        (∑ k : Fin r, (v k ⬝ᵥ x) ^ (m - 1) * v k i) = lam * x i ^ (m - 1) := by
      have hveq := hx.vecContract_eq; rw [vecContract_sum] at hveq
      simpa only [Finset.sum_apply, vecContract_symOuterPow hm, Pi.smul_apply, smul_eq_mul,
        powVec_apply] using congrFun hveq i
    have hterm_nn (k : Fin r) (i : Fin n) : 0 ≤ (v k ⬝ᵥ x) ^ (m - 1) * v k i :=
      mul_nonneg (he1.pow_nonneg (v k ⬝ᵥ x)) (hv k i)
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx_ne
    have hlam_nn : 0 ≤ lam := by
      have h0 : 0 ≤ lam * x i₀ ^ (m - 1) := by
        rw [← hvec_eq i₀]; exact Finset.sum_nonneg fun k _ ↦ hterm_nn k i₀
      exact nonneg_of_mul_nonneg_left h0 (he1.pow_pos hi₀)
    refine lt_of_le_of_ne hlam_nn fun hlam0 ↦ ?_
    obtain ⟨k₀, hk₀⟩ := exists_dotProduct_ne_zero_of_span_eq_top hspan hx_ne
    obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero (show v k₀ ≠ 0 from fun h0 ↦ hk₀ (by simp [h0]))
    have hsum0 : ∑ k : Fin r, (v k ⬝ᵥ x) ^ (m - 1) * v k j₀ = 0 := by
      rw [hvec_eq j₀, ← hlam0, zero_mul]
    have hzero : (v k₀ ⬝ᵥ x) ^ (m - 1) * v k₀ j₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nn k j₀)).mp hsum0 k₀
        (Finset.mem_univ k₀)
    exact mul_ne_zero (pow_ne_zero (m - 1) hk₀) hj₀ hzero

end CompletelyPositive

/-! ### Section 3: Entrywise operations, Schur/Hadamard product, Luo–Qi closure, and ID tensors -/

section EntrywiseHadamard
variable {m n : ℕ}

/-- Entrywise application of a function `f : R → S` to a cubic tensor `A : CubicTensor m n R`. -/
def entryMap {R S : Type*} (A : CubicTensor m n R) (f : R → S) : CubicTensor m n S :=
  fun idx ↦ f (A idx)

theorem entryMap_def {R S : Type*} (A : CubicTensor m n R) (f : R → S) :
    A.entryMap f = fun idx ↦ f (A idx) := rfl

@[simp, grind =] theorem entryMap_apply {R S : Type*} (A : CubicTensor m n R) (f : R → S)
    (idx : Fin m → Fin n) : A.entryMap f idx = f (A idx) := rfl

/-- `entryMap` preserves symmetry of cubic tensors. -/
theorem IsSymmetric.entryMap {R S : Type*} {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (f : R → S) : (A.entryMap f).IsSymmetric := fun π idx ↦ congrArg f (hA π idx)

/-- Entrywise Schur / Hadamard product `(A ∘ B) idx = A idx * B idx` of two cubic tensors. -/
def hadamardProd {R : Type*} [Mul R] (A B : CubicTensor m n R) : CubicTensor m n R :=
  fun idx ↦ A idx * B idx

theorem hadamardProd_def {R : Type*} [Mul R] (A B : CubicTensor m n R) :
    A.hadamardProd B = fun idx ↦ A idx * B idx := rfl

@[simp, grind =] theorem hadamardProd_apply {R : Type*} [Mul R] (A B : CubicTensor m n R)
    (idx : Fin m → Fin n) : (A.hadamardProd B) idx = A idx * B idx := rfl

/-- Commutativity of `hadamardProd` over a commutative magma. -/
theorem hadamardProd_comm {R : Type*} [CommMagma R] (A B : CubicTensor m n R) :
    A.hadamardProd B = B.hadamardProd A := funext fun idx ↦ mul_comm (A idx) (B idx)

/-- Associativity of `hadamardProd` over a semigroup. -/
theorem hadamardProd_assoc {R : Type*} [Semigroup R] (A B C : CubicTensor m n R) :
    (A.hadamardProd B).hadamardProd C = A.hadamardProd (B.hadamardProd C) :=
  funext fun idx ↦ mul_assoc (A idx) (B idx) (C idx)

/-- Left distributivity of `hadamardProd` over finite sums. -/
theorem hadamardProd_sum {R ι : Type*} [NonUnitalNonAssocSemiring R] (A : CubicTensor m n R)
    (s : Finset ι) (f : ι → CubicTensor m n R) :
    A.hadamardProd (∑ k ∈ s, f k) = ∑ k ∈ s, A.hadamardProd (f k) := by
  funext idx; simp [Finset.mul_sum]

/-- Right distributivity of `hadamardProd` over finite sums. -/
theorem sum_hadamardProd {R ι : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (f : ι → CubicTensor m n R) (B : CubicTensor m n R) :
    (∑ k ∈ s, f k).hadamardProd B = ∑ k ∈ s, (f k).hadamardProd B := by
  funext idx; simp [Finset.sum_mul]

/-- `hadamardProd` preserves tensor symmetry. -/
theorem IsSymmetric.hadamardProd {R : Type*} [Mul R] {A B : CubicTensor m n R}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) : (A.hadamardProd B).IsSymmetric :=
  fun π idx ↦ congrArg₂ (· * ·) (hA π idx) (hB π idx)

/-- Hadamard product of two rank-1 outer powers equals the outer power of their pointwise
product. -/
theorem hadamardProd_symOuterPow {R : Type*} [CommSemiring R] (u w : Fin n → R) :
    (symOuterPow m u).hadamardProd (symOuterPow m w) = symOuterPow m (u * w) :=
  (symOuterPow_mul m u w).symm

/-- Entrywise natural-number Hadamard power `(A.hadamardPow k) idx = (A idx) ^ k`. -/
def hadamardPow {R : Type*} [Monoid R] (A : CubicTensor m n R) (k : ℕ) : CubicTensor m n R :=
  fun idx ↦ (A idx) ^ k

theorem hadamardPow_def {R : Type*} [Monoid R] (A : CubicTensor m n R) (k : ℕ) :
    A.hadamardPow k = fun idx ↦ (A idx) ^ k := rfl

@[simp, grind =] theorem hadamardPow_apply {R : Type*} [Monoid R] (A : CubicTensor m n R) (k : ℕ)
    (idx : Fin m → Fin n) : (A.hadamardPow k) idx = (A idx) ^ k := rfl

@[simp] theorem hadamardPow_zero {R : Type*} [Monoid R] (A : CubicTensor m n R) :
    A.hadamardPow 0 = fun _ ↦ 1 := by funext idx; simp

@[simp] theorem hadamardPow_one {R : Type*} [Monoid R] (A : CubicTensor m n R) :
    A.hadamardPow 1 = A := by funext idx; simp

/-- Successor recurrence `A.hadamardPow (k + 1) = (A.hadamardPow k).hadamardProd A`. -/
theorem hadamardPow_succ {R : Type*} [Monoid R] (A : CubicTensor m n R) (k : ℕ) :
    A.hadamardPow (k + 1) = (A.hadamardPow k).hadamardProd A := by funext idx; simp [pow_succ]

/-- `hadamardPow` preserves tensor symmetry. -/
theorem IsSymmetric.hadamardPow {R : Type*} [Monoid R] {A : CubicTensor m n R}
    (hA : A.IsSymmetric) (k : ℕ) : (A.hadamardPow k).IsSymmetric := hA.entryMap (· ^ k)

/-- Hadamard power of `symOuterPow m v` equals `symOuterPow m (powVec k v)`. -/
theorem hadamardPow_symOuterPow {R : Type*} [CommSemiring R] (v : Fin n → R) (k : ℕ) :
    (symOuterPow m v).hadamardPow k = symOuterPow m (powVec k v) := by
  funext idx; simp [symOuterPow_apply, powVec_apply, Finset.prod_pow]

/-- Entrywise real Hadamard power `(A.hadamardRpow r) idx = (A idx) ^ r` over `ℝ`. -/
noncomputable def hadamardRpow (A : CubicTensor m n ℝ) (r : ℝ) : CubicTensor m n ℝ :=
  fun idx ↦ (A idx) ^ r

theorem hadamardRpow_def (A : CubicTensor m n ℝ) (r : ℝ) :
    A.hadamardRpow r = fun idx ↦ (A idx) ^ r := rfl

@[simp, grind =] theorem hadamardRpow_apply (A : CubicTensor m n ℝ) (r : ℝ)
    (idx : Fin m → Fin n) : (A.hadamardRpow r) idx = (A idx) ^ r := rfl

@[simp] theorem hadamardRpow_zero (A : CubicTensor m n ℝ) :
    A.hadamardRpow 0 = fun _ ↦ 1 := by funext idx; simp

@[simp] theorem hadamardRpow_one (A : CubicTensor m n ℝ) :
    A.hadamardRpow 1 = A := by funext idx; simp

@[simp] theorem hadamardRpow_natCast (A : CubicTensor m n ℝ) (k : ℕ) :
    A.hadamardRpow (k : ℝ) = A.hadamardPow k := by funext idx; simp [Real.rpow_natCast]

/-- `hadamardRpow` preserves tensor symmetry. -/
theorem IsSymmetric.hadamardRpow {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (r : ℝ) :
    (A.hadamardRpow r).IsSymmetric := hA.entryMap (· ^ r)

/-- Entrywise nonnegativity of `A.hadamardRpow r` for nonnegative `A`. -/
theorem hadamardRpow_nonneg {A : CubicTensor m n ℝ} (hA : ∀ idx, 0 ≤ A idx) (r : ℝ)
    (idx : Fin m → Fin n) : 0 ≤ (A.hadamardRpow r) idx := Real.rpow_nonneg (hA idx) r

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ k ∈ s, 0 ≤ f k) (r : ℝ) : (∏ k ∈ s, f k) ^ r = ∏ k ∈ s, (f k) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have hfs : ∀ k ∈ s, 0 ≤ f k := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg hfs), ih hfs]

/-- Real Hadamard power of `symOuterPow m v` for nonnegative `v`. -/
theorem hadamardRpow_symOuterPow {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (r : ℝ) :
    (symOuterPow m v).hadamardRpow r = symOuterPow m (fun i ↦ (v i) ^ r) := by
  funext idx; simp only [hadamardRpow_apply, symOuterPow_apply]
  exact finset_prod_rpow_nonneg Finset.univ (fun k _ ↦ hv (idx k)) r

/-- A real cubic tensor `A` is **infinitely divisible** if it is symmetric, positive semidefinite,
entrywise nonnegative, and `(A.hadamardRpow r).IsPosSemidef` holds for every real `r ≥ 0`. -/
def IsInfinitelyDivisible (A : CubicTensor m n ℝ) : Prop :=
  A.IsSymmetric ∧ A.IsPosSemidef ∧ (∀ idx, 0 ≤ A idx) ∧
    ∀ r : ℝ, 0 ≤ r → (A.hadamardRpow r).IsPosSemidef

theorem isInfinitelyDivisible_def (A : CubicTensor m n ℝ) :
    A.IsInfinitelyDivisible = (A.IsSymmetric ∧ A.IsPosSemidef ∧ (∀ idx, 0 ≤ A idx) ∧
      ∀ r : ℝ, 0 ≤ r → (A.hadamardRpow r).IsPosSemidef) := rfl

@[simp, grind =] theorem isInfinitelyDivisible_iff (A : CubicTensor m n ℝ) :
    A.IsInfinitelyDivisible ↔ A.IsSymmetric ∧ A.IsPosSemidef ∧ (∀ idx, 0 ≤ A idx) ∧
      ∀ r : ℝ, 0 ≤ r → (A.hadamardRpow r).IsPosSemidef := Iff.rfl

/-- An infinitely divisible tensor is symmetric. -/
theorem IsInfinitelyDivisible.isSymmetric {A : CubicTensor m n ℝ} (hA : A.IsInfinitelyDivisible) :
    A.IsSymmetric := hA.1

/-- An infinitely divisible tensor is positive semidefinite. -/
theorem IsInfinitelyDivisible.isPosSemidef {A : CubicTensor m n ℝ} (hA : A.IsInfinitelyDivisible) :
    A.IsPosSemidef := hA.2.1

/-- An infinitely divisible tensor is entrywise nonnegative. -/
theorem IsInfinitelyDivisible.apply_nonneg {A : CubicTensor m n ℝ} (hA : A.IsInfinitelyDivisible)
    (idx : Fin m → Fin n) : 0 ≤ A idx := hA.2.2.1 idx

/-- Every nonnegative real Hadamard power of an infinitely divisible tensor is `IsPosSemidef`. -/
theorem IsInfinitelyDivisible.isPosSemidef_hadamardRpow {A : CubicTensor m n ℝ}
    (hA : A.IsInfinitelyDivisible) {r : ℝ} (hr : 0 ≤ r) : (A.hadamardRpow r).IsPosSemidef :=
  hA.2.2.2 r hr

/-- Every natural-number Hadamard power of an infinitely divisible tensor is `IsPosSemidef`. -/
theorem IsInfinitelyDivisible.isPosSemidef_hadamardPow {A : CubicTensor m n ℝ}
    (hA : A.IsInfinitelyDivisible) (k : ℕ) : (A.hadamardPow k).IsPosSemidef := by
  rw [← hadamardRpow_natCast]; exact hA.isPosSemidef_hadamardRpow (Nat.cast_nonneg k)

private lemma hadamardProd_sum_symOuterPow_eq {r₁ r₂ : ℕ} (u : Fin r₁ → Fin n → ℝ)
    (w : Fin r₂ → Fin n → ℝ) :
    (∑ p : Fin r₁, symOuterPow m (u p)).hadamardProd (∑ q : Fin r₂, symOuterPow m (w q)) =
      ∑ k : Fin (r₁ * r₂),
        symOuterPow m (u (finProdFinEquiv.symm k).1 * w (finProdFinEquiv.symm k).2) := by
  rw [sum_hadamardProd]; simp_rw [hadamardProd_sum, hadamardProd_symOuterPow]
  exact ((Equiv.sum_comp finProdFinEquiv.symm fun pq : Fin r₁ × Fin r₂ ↦
    symOuterPow m (u pq.1 * w pq.2)).trans (Fintype.sum_prod_type _)).symm

/-- **Luo–Qi (2016) Hadamard product closure for completely positive tensors**: the Hadamard
product of two completely positive cubic tensors is completely positive. -/
theorem IsCompletelyPositive.hadamardProd {A B : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive)
    (hB : B.IsCompletelyPositive) : (A.hadamardProd B).IsCompletelyPositive := by
  rcases hA with ⟨r₁, u, hu, rfl⟩; rcases hB with ⟨r₂, w, hw, rfl⟩
  let e : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  exact ⟨r₁ * r₂, fun k ↦ u (e k).1 * w (e k).2,
    fun k i ↦ mul_nonneg (hu (e k).1 i) (hw (e k).2 i), hadamardProd_sum_symOuterPow_eq u w⟩

/-- **Luo–Qi (2016) Hadamard product closure for strongly completely positive tensors**: the
Hadamard product of two strongly completely positive cubic tensors is strongly completely
positive. -/
theorem IsStronglyCompletelyPositive.hadamardProd {A B : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) (hB : B.IsStronglyCompletelyPositive) :
    (A.hadamardProd B).IsStronglyCompletelyPositive := by
  rcases hA with ⟨r₁, u, hu, hspan_u, rfl⟩; rcases hB with ⟨r₂, w, hw, hspan_w, rfl⟩
  let e : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  let v : Fin (r₁ * r₂) → Fin n → ℝ := fun k ↦ u (e k).1 * w (e k).2
  set S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  have hmem_prod (p : Fin r₁) (q : Fin r₂) : u p * w q ∈ S :=
    Submodule.subset_span ⟨e.symm (p, q), by simp [v]⟩
  have hsingle_mem (i : Fin n) : Pi.single i (1 : ℝ) ∈ S := by
    have he_w : Pi.single i (1 : ℝ) ∈ Submodule.span ℝ (Set.range w) := hspan_w ▸ trivial
    have hup (p : Fin r₁) : u p * Pi.single i (1 : ℝ) ∈ S := by
      refine Submodule.span_induction (p := fun z _ ↦ u p * z ∈ S) ?_ ?_ ?_ ?_ he_w
      · rintro _ ⟨q, rfl⟩; exact hmem_prod p q
      · simp [S.zero_mem]
      · intro z₁ z₂ _ _ hz₁ hz₂; rw [mul_add]; exact S.add_mem hz₁ hz₂
      · intro c z _ hz; rw [mul_smul_comm]; exact S.smul_mem c hz
    have he_u : Pi.single i (1 : ℝ) ∈ Submodule.span ℝ (Set.range u) := hspan_u ▸ trivial
    have hprod_single : Pi.single i (1 : ℝ) * Pi.single i (1 : ℝ) ∈ S := by
      refine Submodule.span_induction (p := fun y _ ↦ y * Pi.single i (1 : ℝ) ∈ S) ?_ ?_ ?_ ?_ he_u
      · rintro _ ⟨p, rfl⟩; exact hup p
      · simp [S.zero_mem]
      · intro y₁ y₂ _ _ hy₁ hy₂; rw [add_mul]; exact S.add_mem hy₁ hy₂
      · intro c y _ hy; rw [smul_mul_assoc]; exact S.smul_mem c hy
    have hsq : (Pi.single i (1 : ℝ) : Fin n → ℝ) * Pi.single i 1 = Pi.single i 1 := by
      funext j; by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rwa [hsq] at hprod_single
  have hspan_v : S = ⊤ := by
    rw [eq_top_iff, ← span_range_single_one_eq_top n, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hsingle_mem i
  exact ⟨r₁ * r₂, v, fun k i ↦ mul_nonneg (hu (e k).1 i) (hw (e k).2 i), hspan_v,
    hadamardProd_sum_symOuterPow_eq u w⟩

/-- Natural-number Hadamard powers preserve `IsCompletelyPositive` for all `k : ℕ`. -/
theorem IsCompletelyPositive.hadamardPow {A : CubicTensor m n ℝ} (hA : A.IsCompletelyPositive)
    (k : ℕ) : (A.hadamardPow k).IsCompletelyPositive := by
  induction k with
  | zero => rw [hadamardPow_zero]; exact isCompletelyPositive_const_one
  | succ k ih => rw [hadamardPow_succ]; exact ih.hadamardProd hA

/-- Positive natural-number Hadamard powers (`1 ≤ k`) preserve `IsStronglyCompletelyPositive`
(Luo–Qi 2016). -/
theorem IsStronglyCompletelyPositive.hadamardPow {A : CubicTensor m n ℝ}
    (hA : A.IsStronglyCompletelyPositive) {k : ℕ} (hk : 1 ≤ k) :
    (A.hadamardPow k).IsStronglyCompletelyPositive := by
  induction k, hk using Nat.le_induction with
  | base => simpa [hadamardPow_one] using hA
  | succ k _ ih => rw [hadamardPow_succ]; exact ih.hadamardProd hA

/-- **Luo–Qi (2016) fractional CP criterion for infinite divisibility**: an entrywise nonnegative
even-order cubic tensor `A` whose fractional Hadamard powers `A.hadamardRpow r` are completely
positive for all `r > 0` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_forall_pos_isCompletelyPositive_hadamardRpow (he : Even m)
    {A : CubicTensor m n ℝ} (hnonneg : ∀ idx, 0 ≤ A idx)
    (hcp : ∀ r : ℝ, 0 < r → (A.hadamardRpow r).IsCompletelyPositive) :
    A.IsInfinitelyDivisible := by
  have hcp1 : A.IsCompletelyPositive := by simpa [hadamardRpow_one] using hcp 1 zero_lt_one
  refine ⟨hcp1.isSymmetric, hcp1.isPosSemidef he, hnonneg, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [hadamardRpow_zero]; exact isCompletelyPositive_const_one.isPosSemidef he
  · exact (hcp r hr_pos).isPosSemidef he

/-- Every even-order nonnegative rank-1 outer power `symOuterPow m v` is infinitely divisible. -/
theorem isInfinitelyDivisible_symOuterPow (he : Even m) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (symOuterPow m v).IsInfinitelyDivisible := by
  refine isInfinitelyDivisible_of_forall_pos_isCompletelyPositive_hadamardRpow he
    (isCompletelyPositive_symOuterPow hv).apply_nonneg fun r _ ↦ ?_
  rw [hadamardRpow_symOuterPow hv]; exact isCompletelyPositive_symOuterPow fun i ↦
    Real.rpow_nonneg (hv i) r

/-- Every even-order (`1 ≤ m`) nonnegative diagonal tensor `diagonal d` is infinitely divisible. -/
theorem isInfinitelyDivisible_diagonal (he : Even m) (hm : 1 ≤ m) {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (diagonal (m := m) d).IsInfinitelyDivisible := by
  refine isInfinitelyDivisible_of_forall_pos_isCompletelyPositive_hadamardRpow he
    ((isCompletelyPositive_diagonal_iff hm d).mpr hd).apply_nonneg fun r hr ↦ ?_
  have hrpow : (diagonal (m := m) d).hadamardRpow r = diagonal (m := m) (fun i ↦ (d i) ^ r) := by
    funext idx; simp only [hadamardRpow_apply, diagonal_apply, show 0 < m from hm, ↓reduceDIte]
    split_ifs
    · rfl
    · exact Real.zero_rpow hr.ne'
  rw [hrpow, isCompletelyPositive_diagonal_iff hm]; exact fun i ↦ Real.rpow_nonneg (hd i) r

/-- The even-order (`1 ≤ m`) identity cubic tensor `identity m n` is infinitely divisible. -/
theorem isInfinitelyDivisible_identity (he : Even m) (hm : 1 ≤ m) :
    (identity m n : CubicTensor m n ℝ).IsInfinitelyDivisible := by
  rw [identity_def]; exact isInfinitelyDivisible_diagonal he hm fun _ ↦ zero_le_one

end EntrywiseHadamard

/-! ### Section 4: Sharpness and separation witnesses -/

section Witnesses

private lemma symOuterPow_apply_const {m n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    symOuterPow m u (fun _ ↦ i) = (u i) ^ m := by simp [symOuterPow_apply]

private lemma symOuterPow_apply_one_subst {m n : ℕ} (hm : 2 ≤ m) (u : Fin n → ℝ) (i j : Fin n) :
    symOuterPow m u (fun t : Fin m ↦ if t = ⟨0, by omega⟩ then j else i) =
      (u i) ^ (m - 1) * u j := by
  set k₀ : Fin m := ⟨0, by omega⟩
  rw [symOuterPow_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest : ∏ t ∈ Finset.univ.erase k₀, u (if t = k₀ then j else i) = (u i) ^ (m - 1) := by
    rw [Finset.prod_congr (g := fun _ ↦ u i) rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hrest]; simp [mul_comm]

private lemma symOuterPow_apply_two_subst {m n : ℕ} (hm : 2 ≤ m) (u : Fin n → ℝ) (i j : Fin n) :
    symOuterPow m u (fun t : Fin m ↦ if t = ⟨0, by omega⟩ ∨ t = ⟨1, hm⟩ then j else i) =
      (u i) ^ (m - 2) * (u j) ^ 2 := by
  let k₀ : Fin m := ⟨0, by omega⟩
  let k₁ : Fin m := ⟨1, hm⟩
  have hk10 : k₁ ≠ k₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  let g : Fin m → ℝ := fun t ↦ u (if t = k₀ ∨ t = k₁ then j else i)
  change ∏ t : Fin m, g t = _
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase (Finset.univ.erase k₀) g
      (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k₁⟩)]
  have hcard : ((Finset.univ.erase k₀).erase k₁).card = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]; omega
  have hrest : ∏ t ∈ (Finset.univ.erase k₀).erase k₁, g t = (u i) ^ (m - 2) := by
    rw [Finset.prod_congr (g := fun _ ↦ u i) rfl fun t ht ↦ by
      have ht1 : t ≠ k₁ := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [g, ht0, ht1], Finset.prod_const, hcard]
  rw [show g k₀ = u j by simp [g], show g k₁ = u j by simp [g], hrest]; ring

/-- **Sharpness witness (`2 ≤ m`, `2 ≤ n`)**: the all-ones tensor `fun _ ↦ 1` is completely
positive, yet **not** strongly completely positive (`hadamardPow 0` of any strongly CP tensor fails
to be strongly CP!). -/
theorem not_isStronglyCompletelyPositive_const_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ IsStronglyCompletelyPositive (fun _ : Fin m → Fin n ↦ (1 : ℝ)) := by
  rintro ⟨r, v, hv, hspan, hsum⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi01 : i₁ ≠ i₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  have hdiff_zero (k : Fin r) (i j : Fin n) :
      (v k i) ^ (m - 2) * (v k i - v k j) ^ 2 = 0 := by
    have hs0 : ∑ p : Fin r, (v p i) ^ m = 1 := by
      simpa only [Finset.sum_apply, symOuterPow_apply_const] using
        (congrFun hsum (fun _ : Fin m ↦ i)).symm
    have hs1 : ∑ p : Fin r, (v p i) ^ (m - 1) * v p j = 1 := by
      simpa only [Finset.sum_apply, symOuterPow_apply_one_subst hm] using
        (congrFun hsum (fun t : Fin m ↦ if t = ⟨0, by omega⟩ then j else i)).symm
    have hs2 : ∑ p : Fin r, (v p i) ^ (m - 2) * (v p j) ^ 2 = 1 := by
      simpa only [Finset.sum_apply, symOuterPow_apply_two_subst hm] using
        (congrFun hsum (fun t : Fin m ↦ if t = ⟨0, by omega⟩ ∨ t = ⟨1, hm⟩ then j else i)).symm
    have hring (p : Fin r) : (v p i) ^ (m - 2) * (v p i - v p j) ^ 2 =
        (v p i) ^ m - 2 * ((v p i) ^ (m - 1) * v p j) + (v p i) ^ (m - 2) * (v p j) ^ 2 := by
      have hm2 : m - 2 + 2 = m := by omega
      have hm1 : m - 2 + 1 = m - 1 := by omega
      calc (v p i) ^ (m - 2) * (v p i - v p j) ^ 2
          = (v p i) ^ (m - 2) * (v p i) ^ 2 - 2 * ((v p i) ^ (m - 2) * v p i * v p j) +
              (v p i) ^ (m - 2) * (v p j) ^ 2 := by ring
        _ = (v p i) ^ (m - 2 + 2) - 2 * ((v p i) ^ (m - 2 + 1) * v p j) +
              (v p i) ^ (m - 2) * (v p j) ^ 2 := by rw [pow_add, pow_add, pow_one]
        _ = (v p i) ^ m - 2 * ((v p i) ^ (m - 1) * v p j) +
              (v p i) ^ (m - 2) * (v p j) ^ 2 := by rw [hm2, hm1]
    have htot : ∑ p : Fin r, (v p i) ^ (m - 2) * (v p i - v p j) ^ 2 = 0 := by
      simp_rw [hring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      mul_nonneg (pow_nonneg (hv p i) (m - 2)) (sq_nonneg _)).mp htot k (Finset.mem_univ k)
  have heq_coord (k : Fin r) : v k i₀ = v k i₁ := by
    by_contra hne
    rcases eq_or_lt_of_le (hv k i₀) with h0 | hpos0
    · have hpos1 : 0 < v k i₁ := lt_of_le_of_ne (hv k i₁) fun h1 ↦ hne (h0.symm.trans h1)
      have hpos := mul_pos (pow_pos hpos1 (m - 2))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
      linarith [hdiff_zero k i₁ i₀]
    · have hpos := mul_pos (pow_pos hpos0 (m - 2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith [hdiff_zero k i₀ i₁]
  let diffMap : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀ -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₁
  have htop : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ LinearMap.ker diffMap :=
    hspan ▸ Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; simp [diffMap, heq_coord k])
  have h1 : diffMap (Pi.single i₀ (1 : ℝ)) = 0 := htop trivial
  simp [diffMap, Pi.single_eq_of_ne hi01] at h1

private lemma sum_fin4_fin2 (f : (Fin 4 → Fin 2) → ℝ) :
    (∑ idx : Fin 4 → Fin 2, f idx) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a, b, c, d] := by
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) :=
    { toFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      invFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]; rfl

/-- Symmetric positive definite quartic tensor in `CubicTensor 4 2 ℝ` whose Hadamard square fails to
be positive semidefinite: entries are `3` when `countModeIdx idx 0 = 4`, `-2` when
`countModeIdx idx 0 = 3`, and `1` otherwise. -/
def posDefNotHadamardSqWitness : CubicTensor 4 2 ℝ :=
  fun idx ↦ if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -2 else 1

theorem posDefNotHadamardSqWitness_def : posDefNotHadamardSqWitness =
    fun idx ↦ if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -2 else 1 := rfl

@[simp, grind =] theorem posDefNotHadamardSqWitness_apply (idx : Fin 4 → Fin 2) :
    posDefNotHadamardSqWitness idx =
      if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -2 else 1 := rfl

/-- `posDefNotHadamardSqWitness` is a symmetric order-4 cubic tensor. -/
theorem isSymmetric_posDefNotHadamardSqWitness : posDefNotHadamardSqWitness.IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx; simp [posDefNotHadamardSqWitness_apply]

/-- Explicit quartic homogeneous form of `posDefNotHadamardSqWitness`:
`3 * x 0 ^ 4 - 8 * x 0 ^ 3 * x 1 + 6 * x 0 ^ 2 * x 1 ^ 2 + 4 * x 0 * x 1 ^ 3 + x 1 ^ 4`. -/
theorem homogForm_posDefNotHadamardSqWitness (x : Fin 2 → ℝ) :
    posDefNotHadamardSqWitness.homogForm x =
      3 * x 0 ^ 4 - 8 * x 0 ^ 3 * x 1 + 6 * x 0 ^ 2 * x 1 ^ 2 + 4 * x 0 * x 1 ^ 3 + x 1 ^ 4 := by
  rw [homogForm_def, sum_fin4_fin2]
  simp only [Fin.sum_univ_two, posDefNotHadamardSqWitness_apply, countModeIdx_def,
    Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num; ring

/-- `posDefNotHadamardSqWitness` is positive definite, via the explicit sum-of-squares identity
`3 u^4 - 8 u^3 v + 6 u^2 v^2 + 4 u v^3 + v^4 = (u^2 - 2 u v - v^2)^2 + 2 u^2 (u - v)^2 +
2 u^2 v^2`. -/
theorem isPosDef_posDefNotHadamardSqWitness : posDefNotHadamardSqWitness.IsPosDef := by
  rw [isPosDef_iff]; intro x hx; rw [homogForm_posDefNotHadamardSqWitness]
  have hsos : 3 * x 0 ^ 4 - 8 * x 0 ^ 3 * x 1 + 6 * x 0 ^ 2 * x 1 ^ 2 +
      4 * x 0 * x 1 ^ 3 + x 1 ^ 4 =
      (x 0 ^ 2 - 2 * x 0 * x 1 - x 1 ^ 2) ^ 2 + 2 * x 0 ^ 2 * (x 0 - x 1) ^ 2 +
        2 * x 0 ^ 2 * x 1 ^ 2 := by ring
  rw [hsos]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [h0]; ring_nf; positivity
  · by_cases h1 : x 1 = 0
    · rw [h1]; ring_nf; positivity
    · positivity

/-- **Failure of the higher-order Schur product theorem for `IsPosDef` / `IsPosSemidef`**: the
Hadamard square `posDefNotHadamardSqWitness.hadamardPow 2` is not positive semidefinite
(evaluating to `-4 < 0` at `![1, -1]`). -/
theorem not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness :
    ¬ (posDefNotHadamardSqWitness.hadamardPow 2).IsPosSemidef := by
  intro hpsd
  have hval : (posDefNotHadamardSqWitness.hadamardPow 2).homogForm ![1, -1] = -4 := by
    rw [homogForm_def, sum_fin4_fin2]
    simp only [Fin.sum_univ_two, hadamardPow_apply, posDefNotHadamardSqWitness_apply,
      countModeIdx_def, Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hpsd ![1, -1]]

/-- `posDefNotHadamardSqWitness` is symmetric and positive definite, yet not completely positive. -/
theorem not_isCompletelyPositive_posDefNotHadamardSqWitness :
    ¬ posDefNotHadamardSqWitness.IsCompletelyPositive := fun hcp ↦
  not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness
    ((hcp.hadamardPow 2).isPosSemidef (by decide))

/-- Non-vacuity and separation witnesses for `IsPosSemidef`, `IsCompletelyPositive`,
`IsStronglyCompletelyPositive`, and `IsInfinitelyDivisible` on `CubicTensor 4 2 ℝ`. -/
theorem exists_isPosSemidef_four_two : ∃ A : CubicTensor 4 2 ℝ, A.IsPosSemidef :=
  ⟨identity 4 2, (isCompletelyPositive_identity (by decide)).isPosSemidef (by decide)⟩

/-- Negative witness for `IsPosSemidef` on `CubicTensor 4 2 ℝ`. -/
theorem exists_not_isPosSemidef_four_two : ∃ A : CubicTensor 4 2 ℝ, ¬ A.IsPosSemidef :=
  ⟨posDefNotHadamardSqWitness.hadamardPow 2,
    not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness⟩

/-- Strict separation: `fun _ ↦ 1` in `CubicTensor 4 2 ℝ` is CP yet not strongly CP. -/
theorem exists_isCompletelyPositive_not_isStronglyCompletelyPositive_four_two :
    ∃ A : CubicTensor 4 2 ℝ, A.IsCompletelyPositive ∧ ¬ A.IsStronglyCompletelyPositive :=
  ⟨fun _ ↦ 1, isCompletelyPositive_const_one,
    not_isStronglyCompletelyPositive_const_one (by decide : 2 ≤ 4) (by decide : 2 ≤ 2)⟩

/-- Strict separation: symmetric and `IsPosDef`, yet not CP and failing `IsPosSemidef` on its
Hadamard square. -/
theorem exists_isPosDef_not_isPosSemidef_hadamardPow_two :
    ∃ A : CubicTensor 4 2 ℝ, A.IsSymmetric ∧ A.IsPosDef ∧ ¬ A.IsCompletelyPositive ∧
      ¬ (A.hadamardPow 2).IsPosSemidef :=
  ⟨posDefNotHadamardSqWitness, isSymmetric_posDefNotHadamardSqWitness,
    isPosDef_posDefNotHadamardSqWitness, not_isCompletelyPositive_posDefNotHadamardSqWitness,
    not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness⟩

/-- Positive and negative witnesses for `IsInfinitelyDivisible` on `CubicTensor 4 2 ℝ`. -/
theorem exists_isInfinitelyDivisible_and_not_four_two :
    (∃ A : CubicTensor 4 2 ℝ, A.IsInfinitelyDivisible) ∧
      (∃ B : CubicTensor 4 2 ℝ, ¬ B.IsInfinitelyDivisible) :=
  ⟨⟨identity 4 2, isInfinitelyDivisible_identity (by decide) (by decide)⟩,
    ⟨posDefNotHadamardSqWitness.hadamardPow 2,
      fun h ↦ not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness h.isPosSemidef⟩⟩
end Witnesses
end CubicTensor
