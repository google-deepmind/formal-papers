module

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Polynomial.Roots

/-!
# Multi-Qubit Clifford, Local Clifford, and CNOT-Dihedral Groups

Canonical multi-qubit Clifford gate generators (Hadamard, phase, Pauli-$X$, and CNOT), the
finite multi-qubit Clifford group `Matrix.cliffordGroup`, the local Clifford subgroup
`Matrix.localCliffordGroup`, and the CNOT-dihedral subgroup `Matrix.cnotDihedralGroup` inside
`Matrix.unitaryGroup (ι → ZMod 2) ℂ`, together with their Pauli conjugation laws, finiteness,
and Hermitian Pauli-basis expansion.

## Main declarations
* `Matrix.hadamardMat`, `Matrix.phaseMat`, `Matrix.hadamardGate`, `Matrix.phaseGate`,
  `Matrix.pauliXGate`, `Matrix.cnotGate`: elementary Clifford unitary generators.
* `Matrix.cliffordGroup`, `Matrix.localCliffordGroup`, `Matrix.cnotDihedralGroup`: finite
  subgroups of `Matrix.unitaryGroup (ι → ZMod 2) ℂ` and their finite matrix ensembles
  `Matrix.cliffordFinset`, `Matrix.localCliffordFinset`, `Matrix.cnotDihedralFinset`.
* `Matrix.cliffordGroup_conj_pauliHermOp`: Clifford conjugation of Hermitian Pauli strings.
* `Matrix.cliffordGroup_finite`, `Matrix.localCliffordGroup_finite`,
  `Matrix.cnotDihedralGroup_finite`: finiteness of all three unitary subgroups.
* `Matrix.matrix_eq_sum_pauliHermOp`: orthonormal expansion in the Hermitian Pauli basis.

## References

* E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, et al., *Noise-mitigated
  randomized measurements and self-calibrating shadow estimation*, arXiv:2403.04751 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Matrix
open QuantumCode

namespace Matrix

/-! ### 1. Elementary Clifford gates and Pauli conjugation -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 :=
  Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun k ↦ by
    rcases zmod2_cases k with rfl | rfl <;> simp

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod2_eq_add_one_iff (y x : ZMod 2) : y = x + 1 ↔ x = y + 1 := by
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;> decide

private lemma pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext y x; simp [pauliX_apply, zmod2_eq_add_one_iff]

private lemma pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext y x
  simp only [conjTranspose_apply, pauliZ_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma sqrt2_complex_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h]

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]`. -/
def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun y x ↦ (-1 : ℂ) ^ (y * x).val

/-- Definitional expansion of `Matrix.hadamardMat`. -/
theorem hadamardMat_def :
    hadamardMat = ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun y x ↦ (-1 : ℂ) ^ (y * x).val := by rfl

/-- Entrywise evaluation of `Matrix.hadamardMat`. -/
@[simp, grind =]
theorem hadamardMat_apply (y x : ZMod 2) :
    hadamardMat y x = (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y * x).val := by rfl

/-- The Hadamard matrix is Hermitian. -/
@[simp]
theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext y x
  simp only [conjTranspose_apply, hadamardMat_apply, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, map_pow, map_neg, map_one, mul_comm x y]

/-- The Hadamard matrix is involutive: `H * H = 1`. -/
@[simp]
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardMat_apply, Matrix.one_apply]
  rw [show (∑ k : ZMod 2, (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (y * k).val *
      ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (k * x).val)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
      ∑ k : ZMod 2, (-1 : ℂ) ^ (y * k).val * (-1 : ℂ) ^ (k * x).val by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
  rw [sqrt2_complex_mul_self, sum_zmod2]
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 by rfl] <;> norm_num

/-- The Hadamard matrix is unitary. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hadamardMat_conjTranspose, hadamardMat_mul_self]

/-- Determinant of `hadamardMat` is `-1`. -/
theorem det_hadamardMat : hadamardMat.det = -1 := by
  rw [Matrix.det_apply]
  have huniv : (Finset.univ : Finset (Equiv.Perm (ZMod 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have hprod : ∀ σ : Equiv.Perm (ZMod 2),
      ∏ i : ZMod 2, hadamardMat (σ i) i = hadamardMat (σ 0) 0 * hadamardMat (σ 1) 1 := fun σ ↦
    Fintype.prod_eq_mul (0 : ZMod 2) 1 (by decide)
      (fun k ↦ by rcases zmod2_cases k with rfl | rfl <;> simp)
  rw [hprod, hprod]
  simp only [Units.smul_def, zsmul_eq_mul, Equiv.Perm.coe_one, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hadamardMat_apply]
  rw [show (↑(Equiv.Perm.sign (1 : Equiv.Perm (ZMod 2)) : ℤ) : ℂ) = 1 from by simp,
    show (↑(Equiv.Perm.sign (Equiv.swap (0 : ZMod 2) 1) : ℤ) : ℂ) = -1 from by
      rw [Equiv.Perm.sign_swap (by decide)]; norm_num]
  have h2 := sqrt2_complex_mul_self
  simp only [mul_zero, mul_one, ZMod.val_zero, pow_zero, show (1 : ZMod 2).val = 1 by rfl, pow_one]
  linear_combination -2 * h2

/-- Single-qubit phase gate matrix `S = diag(1, i)`. -/
def phaseMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun x : ZMod 2 ↦ Complex.I ^ x.val

/-- Definitional expansion of `Matrix.phaseMat`. -/
theorem phaseMat_def :
    phaseMat = Matrix.diagonal fun x : ZMod 2 ↦ Complex.I ^ x.val := by rfl

/-- Entrywise evaluation of `Matrix.phaseMat`. -/
@[simp, grind =]
theorem phaseMat_apply (y x : ZMod 2) :
    phaseMat y x = if y = x then Complex.I ^ x.val else 0 := by
  rw [phaseMat_def, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- The phase gate is unitary. -/
theorem phaseMat_mem_unitaryGroup : phaseMat ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, conjTranspose_apply, phaseMat_apply, Matrix.one_apply]
  rw [sum_zmod2]
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 by rfl]

/-- `S * S = Z`. -/
@[simp]
theorem phaseMat_mul_self : phaseMat * phaseMat = pauliZ := by
  ext y x
  simp only [Matrix.mul_apply, phaseMat_apply, pauliZ_apply]
  rw [sum_zmod2]
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 by rfl]

/-- Determinant of `phaseMat` is `i`. -/
theorem det_phaseMat : phaseMat.det = Complex.I := by
  rw [phaseMat_def, Matrix.det_diagonal,
    Fintype.prod_eq_mul (0 : ZMod 2) 1 (by decide)
      (fun k ↦ by rcases zmod2_cases k with rfl | rfl <;> simp)]
  simp [show (1 : ZMod 2).val = 1 by rfl]

/-- Single-qubit Hadamard conjugation on Hermitian Paulis: `H P(u, v) Hᴴ = (-1)^{u v} P(v, u)`. -/
theorem hadamardMat_conj_pauliHermSingle (u v : ZMod 2) :
    hadamardMat * pauliHermSingle u v * hadamardMatᴴ =
      (-1 : ℂ) ^ (u * v).val • pauliHermSingle v u := by
  rw [hadamardMat_conjTranspose]
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp [hadamardMat_mul_self]
  · ext y x
    simp only [Matrix.mul_apply, hadamardMat_apply, pauliHermSingle_zero_one, pauliZ_apply,
      pauliHermSingle_one_zero, pauliX_apply, Matrix.smul_apply, smul_eq_mul, zero_mul,
      ZMod.val_zero, pow_zero, one_mul]
    simp_rw [sum_zmod2]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
      rw [sq, sqrt2_complex_mul_self]; norm_num
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
      simp only [mul_zero, ZMod.val_zero, pow_zero, mul_one, ↓reduceIte, one_ne_zero, add_zero,
        zero_ne_one, zero_add, zmod2_one_add_one, show (1 : ZMod 2).val = 1 by rfl, pow_one,
        mul_neg, neg_mul, add_neg_cancel] <;>
      first | linear_combination h2 | linear_combination -h2 | ring
  · ext y x
    simp only [Matrix.mul_apply, hadamardMat_apply, pauliHermSingle_one_zero, pauliX_apply,
      pauliHermSingle_zero_one, pauliZ_apply, Matrix.smul_apply, smul_eq_mul, mul_zero,
      ZMod.val_zero, pow_zero, one_mul]
    simp_rw [sum_zmod2]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
      rw [sq, sqrt2_complex_mul_self]; norm_num
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
      simp only [mul_zero, ZMod.val_zero, pow_zero, mul_one, zero_add, zero_ne_one, ↓reduceIte,
        one_ne_zero, add_zero, zmod2_one_add_one, show (1 : ZMod 2).val = 1 by rfl, pow_one,
        mul_neg, neg_mul, add_neg_cancel, neg_add_cancel] <;>
      first | linear_combination h2 | linear_combination -h2
  · ext y x
    simp only [Matrix.mul_apply, hadamardMat_apply, pauliHermSingle_one_one, pauliY_apply,
      Matrix.smul_apply, smul_eq_mul, mul_one, show (1 : ZMod 2).val = 1 by rfl, pow_one]
    simp_rw [sum_zmod2]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
      rw [sq, sqrt2_complex_mul_self]; norm_num
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
      simp only [mul_zero, ZMod.val_zero, pow_zero, mul_one, zero_add, zero_ne_one, ↓reduceIte,
        one_ne_zero, add_zero, neg_mul, one_mul, zmod2_one_add_one,
        show (1 : ZMod 2).val = 1 by rfl, pow_one, mul_neg, add_neg_cancel] <;>
      first | linear_combination Complex.I * h2 | linear_combination -Complex.I * h2

/-- Single-qubit phase conjugation on Hermitian Paulis:
`S P(u, v) Sᴴ = (-1)^{u v} P(u, v + u)`. -/
theorem phaseMat_conj_pauliHermSingle (u v : ZMod 2) :
    phaseMat * pauliHermSingle u v * phaseMatᴴ =
      (-1 : ℂ) ^ (u * v).val • pauliHermSingle u (v + u) := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    ext y x <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, phaseMat_apply, Matrix.smul_apply,
      smul_eq_mul, pauliHermSingle_zero_zero, pauliHermSingle_one_zero, pauliHermSingle_zero_one,
      pauliHermSingle_one_one, pauliI_apply, pauliX_apply, pauliZ_apply, pauliY_apply,
      add_zero, zero_add, zmod2_one_add_one] <;>
    simp_rw [sum_zmod2] <;>
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [zmod2_one_add_one, show (1 : ZMod 2).val = 1 by rfl]

section MultiQubitGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma subsystemLift_mem_unitaryGroup (i : ι) {U : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hU : U ∈ unitaryGroup (ZMod 2) ℂ) :
    subsystemLift (α := fun _ : ι ↦ ZMod 2) i U ∈ unitaryGroup (ι → ZMod 2) ℂ := by
  have h1 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← subsystemLift_conjTranspose,
    ← subsystemLift_mul, h1, subsystemLift_one]

/-- Multi-qubit Hadamard gate acting on qubit `i`. -/
def hadamardGate (i : ι) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨subsystemLift (α := fun _ : ι ↦ ZMod 2) i hadamardMat,
    subsystemLift_mem_unitaryGroup i hadamardMat_mem_unitaryGroup⟩

/-- Multi-qubit phase gate `S` acting on qubit `i`. -/
def phaseGate (i : ι) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨subsystemLift (α := fun _ : ι ↦ ZMod 2) i phaseMat,
    subsystemLift_mem_unitaryGroup i phaseMat_mem_unitaryGroup⟩

/-- Multi-qubit Pauli-$X$ gate acting on qubit `i`. -/
def pauliXGate (i : ι) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨subsystemLift (α := fun _ : ι ↦ ZMod 2) i pauliX,
    subsystemLift_mem_unitaryGroup i (by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliX_conjTranspose, pauliX_mul_self])⟩

/-- Underlying permutation equivalence of the CNOT gate with control `c` and target `t`. -/
private def cnotEquiv {c t : ι} (h : c ≠ t) : Equiv.Perm (ι → ZMod 2) where
  toFun x := Function.update x t (x t + x c)
  invFun x := Function.update x t (x t + x c)
  left_inv x := by
    ext j
    by_cases hj : j = t
    · subst hj; simp [Function.update_of_ne h, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    ext j
    by_cases hj : j = t
    · subst hj; simp [Function.update_of_ne h, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hj]

/-- Multi-qubit CNOT gate with control qubit `c` and target qubit `t` (`c ≠ t`). -/
def cnotGate {c t : ι} (h : c ≠ t) : unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨Matrix.of fun y x ↦ if y = cnotEquiv h x then 1 else 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext y x
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinv : ∀ k, (cnotEquiv h k = x) ↔ (k = cnotEquiv h x) := fun k ↦ by
      constructor <;> intro hk
      · rw [← hk]; exact ((cnotEquiv h).left_inv k).symm
      · rw [hk]; exact (cnotEquiv h).right_inv x
    rw [Finset.sum_eq_single (cnotEquiv h x)]
    · have h1 : cnotEquiv h (cnotEquiv h x) = x := (cnotEquiv h).right_inv x
      simp [h1]
    · intro k _ hk
      have : x ≠ cnotEquiv h k := fun heq ↦ hk ((hinv k).mp heq.symm)
      simp [this]
    · intro hx; exact absurd (Finset.mem_univ _) hx⟩

/-- Definitional matrix entries of `hadamardGate`. -/
theorem hadamardGate_val (i : ι) :
    (hadamardGate i).val = subsystemLift (α := fun _ : ι ↦ ZMod 2) i hadamardMat := by rfl

/-- Definitional matrix entries of `phaseGate`. -/
theorem phaseGate_val (i : ι) :
    (phaseGate i).val = subsystemLift (α := fun _ : ι ↦ ZMod 2) i phaseMat := by rfl

/-- Definitional matrix entries of `pauliXGate`. -/
theorem pauliXGate_val (i : ι) :
    (pauliXGate i).val = subsystemLift (α := fun _ : ι ↦ ZMod 2) i pauliX := by rfl

/-- Entrywise evaluation of `cnotGate`. -/
@[simp, grind =]
theorem cnotGate_val_apply {c t : ι} (h : c ≠ t) (y x : ι → ZMod 2) :
    (cnotGate h).val y x = if y = Function.update x t (x t + x c) then 1 else 0 := by rfl

private lemma subsystemLift_eq_piKronecker (i : ι) (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    subsystemLift (α := fun _ : ι ↦ ZMod 2) i A =
      piKronecker (Function.update (fun _ : ι ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) i A) := by
  ext y x
  simp only [subsystemLift_apply, piKronecker_apply]
  split_ifs with hall
  · rw [Finset.prod_eq_single i]
    · simp only [Function.update_self]
    · intro j _ hji
      simp [Function.update_of_ne hji, hall j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · push Not at hall
    obtain ⟨j, hji, hne⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [Function.update_of_ne hji, hne])).symm

private lemma conj_subsystemLift_pauliHermOp (i : ι) (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (a b : ι → ZMod 2) (s : ℂ) (u' v' : ZMod 2)
    (hU : U * pauliHermSingle (a i) (b i) * Uᴴ = s • pauliHermSingle u' v') :
    subsystemLift (α := fun _ : ι ↦ ZMod 2) i U * pauliHermOp a b *
      (subsystemLift (α := fun _ : ι ↦ ZMod 2) i U)ᴴ =
      s • pauliHermOp (Function.update a i u') (Function.update b i v') := by
  rw [subsystemLift_eq_piKronecker, pauliHermOp_def, piKronecker_conjTranspose, piKronecker_mul,
    piKronecker_mul, pauliHermOp_def]
  ext y x
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : (Function.update (fun _ : ι ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) i U i *
      pauliHermSingle (a i) (b i) *
      (Function.update (fun _ : ι ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) i U i)ᴴ) (y i) (x i) =
      s * pauliHermSingle (Function.update a i u' i) (Function.update b i v' i) (y i) (x i) := by
    simp only [Function.update_self, hU, Matrix.smul_apply, smul_eq_mul]
  rw [hi, mul_assoc]
  congr 1; congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp only [Function.update_of_ne hji, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Conjugating `pauliHermOp a b` by `hadamardGate i` swaps `a i` and `b i`. -/
theorem hadamardGate_conj_pauliHermOp (i : ι) (a b : ι → ZMod 2) :
    (hadamardGate i).val * pauliHermOp a b * (hadamardGate i).valᴴ =
      (-1 : ℂ) ^ (a i * b i).val •
        pauliHermOp (Function.update a i (b i)) (Function.update b i (a i)) := by
  rw [hadamardGate_val]
  exact conj_subsystemLift_pauliHermOp i hadamardMat a b _ _ _
    (hadamardMat_conj_pauliHermSingle _ _)

/-- Conjugating `pauliHermOp a b` by `phaseGate i` maps `(a, b) ↦ (a, update b i (b i + a i))`. -/
theorem phaseGate_conj_pauliHermOp (i : ι) (a b : ι → ZMod 2) :
    (phaseGate i).val * pauliHermOp a b * (phaseGate i).valᴴ =
      (-1 : ℂ) ^ (a i * b i).val •
        pauliHermOp a (Function.update b i (b i + a i)) := by
  rw [phaseGate_val]
  have h := conj_subsystemLift_pauliHermOp i phaseMat a b _ _ _ (phaseMat_conj_pauliHermSingle _ _)
  simpa only [Function.update_eq_self] using h

/-- Conjugating `pauliHermOp a b` by `pauliXGate i` multiplies by `(-1)^(b i)`. -/
theorem pauliXGate_conj_pauliHermOp (i : ι) (a b : ι → ZMod 2) :
    (pauliXGate i).val * pauliHermOp a b * (pauliXGate i).valᴴ =
      (-1 : ℂ) ^ (b i).val • pauliHermOp a b := by
  rw [pauliXGate_val]
  have hx : pauliX * pauliHermSingle (a i) (b i) * pauliXᴴ =
      (-1 : ℂ) ^ (b i).val • pauliHermSingle (a i) (b i) := by
    rw [pauliX_conjTranspose]
    rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
      rw [ha, hb] <;> simp only [pauliHermSingle_zero_zero, pauliHermSingle_one_zero,
        pauliHermSingle_zero_one, pauliHermSingle_one_one, pauliI_eq_one, Matrix.mul_one,
        pauliX_mul_self, ZMod.val_zero, pow_zero, one_smul, show (1 : ZMod 2).val = 1 by rfl,
        pow_one, neg_smul, pauliY_def, Matrix.mul_smul, Matrix.smul_mul]
    · rw [Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.mul_neg, ← Matrix.mul_assoc,
        pauliX_mul_self, Matrix.one_mul]
    · exact Matrix.one_mul _
    · rw [← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul, pauliZ_mul_pauliX, smul_neg]
  simpa only [Function.update_eq_self] using conj_subsystemLift_pauliHermOp i pauliX a b _ _ _ hx

/-- Conjugating `pauliOp a b` by `cnotGate h` yields `pauliOp a' b'` with
`a' = update a t (a t + a c)` and `b' = update b c (b c + b t)`. -/
theorem cnotGate_conj_pauliOp {c t : ι} (h : c ≠ t) (a b : ι → ZMod 2) :
    (cnotGate h).val * pauliOp a b * (cnotGate h).valᴴ =
      pauliOp (Function.update a t (a t + a c)) (Function.update b c (b c + b t)) := by
  ext y x
  simp only [Matrix.mul_apply, conjTranspose_apply, cnotGate_val_apply, pauliOp_apply]
  have h1 : ∀ k, (∑ l, (if y = cnotEquiv h l then (1 : ℂ) else 0) *
      (if l = k + a then (-1 : ℂ) ^ (b ⬝ᵥ k).val else 0)) =
      if cnotEquiv h y = k + a then (-1 : ℂ) ^ (b ⬝ᵥ k).val else 0 := fun k ↦ by
    rw [Finset.sum_eq_single (cnotEquiv h y)]
    · have hy : y = cnotEquiv h (cnotEquiv h y) := ((cnotEquiv h).right_inv y).symm
      simp only [← hy, ↓reduceIte, one_mul]
    · intro l _ hl
      have : y ≠ cnotEquiv h l := fun heq ↦ hl (by rw [heq]; exact ((cnotEquiv h).left_inv l).symm)
      simp only [this, ↓reduceIte, zero_mul]
    · intro hy; exact absurd (Finset.mem_univ _) hy
  change ∑ k, (∑ l, (if y = cnotEquiv h l then (1 : ℂ) else 0) *
      (if l = k + a then (-1 : ℂ) ^ (b ⬝ᵥ k).val else 0)) *
      star (if x = cnotEquiv h k then (1 : ℂ) else 0) = _
  simp_rw [h1]
  rw [Finset.sum_eq_single (cnotEquiv h x)]
  · have hx : x = cnotEquiv h (cnotEquiv h x) := ((cnotEquiv h).right_inv x).symm
    simp only [← hx, ↓reduceIte, star_one, mul_one]
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hcond : (cnotEquiv h y = cnotEquiv h x + a) ↔
        (y = x + Function.update a t (a t + a c)) := by
      constructor <;> intro heq <;> ext j
      · have hj := congrFun heq j
        by_cases hjt : j = t
        · subst hjt
          have hc := congrFun heq c
          simp only [cnotEquiv, Equiv.coe_fn_mk, Pi.add_apply, Function.update_self,
            Function.update_of_ne h] at hj hc ⊢
          rw [hc] at hj
          linear_combination hj - a c * h2z
        · simp only [cnotEquiv, Equiv.coe_fn_mk, Pi.add_apply,
            Function.update_of_ne hjt] at hj ⊢
          exact hj
      · have hj := congrFun heq j
        by_cases hjt : j = t
        · subst hjt
          have hc := congrFun heq c
          simp only [cnotEquiv, Equiv.coe_fn_mk, Pi.add_apply, Function.update_self,
            Function.update_of_ne h] at hj hc ⊢
          rw [hj, hc]
          linear_combination a c * h2z
        · simp only [cnotEquiv, Equiv.coe_fn_mk, Pi.add_apply,
            Function.update_of_ne hjt] at hj ⊢
          exact hj
    have hdot : b ⬝ᵥ cnotEquiv h x = Function.update b c (b c + b t) ⬝ᵥ x := by
      simp only [dotProduct, cnotEquiv, Equiv.coe_fn_mk]
      have hterm : ∀ j, b j * Function.update x t (x t + x c) j =
          b j * x j + if j = t then b t * x c else 0 := fun j ↦ by
        by_cases hjt : j = t
        · subst hjt; simp [mul_add]
        · simp [hjt]
      have hterm2 : ∀ j, Function.update b c (b c + b t) j * x j =
          b j * x j + if j = c then b t * x c else 0 := fun j ↦ by
        by_cases hjc : j = c
        · subst hjc; simp [add_mul]
        · simp [hjc]
      simp_rw [hterm, hterm2]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hcond, hdot]
  · intro k _ hk
    have : x ≠ cnotEquiv h k := fun heq ↦ hk (by rw [heq]; exact ((cnotEquiv h).left_inv k).symm)
    simp only [this, ↓reduceIte, star_zero, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ _) hx

/-- Conjugating `pauliHermOp a b` by `cnotGate h` yields a `±1` multiple of
`pauliHermOp (update a t (a t + a c)) (update b c (b c + b t))`. -/
theorem cnotGate_conj_pauliHermOp {c t : ι} (h : c ≠ t) (a b : ι → ZMod 2) :
    ∃ s : ℂ, s ^ 2 = 1 ∧
      (cnotGate h).val * pauliHermOp a b * (cnotGate h).valᴴ =
        s • pauliHermOp (Function.update a t (a t + a c)) (Function.update b c (b c + b t)) := by
  let a' := Function.update a t (a t + a c)
  let b' := Function.update b c (b c + b t)
  let k₁ : ℕ := ∑ i : ι, (a i * b i).val
  let k₂ : ℕ := ∑ i : ι, (a' i * b' i).val
  have hparity : k₁ % 2 = k₂ % 2 := by
    have hcast : ∀ f g : ι → ZMod 2, ((∑ i : ι, (f i * g i).val : ℕ) : ZMod 2) = f ⬝ᵥ g := by
      intro f g; simp [dotProduct, Nat.cast_sum, ZMod.natCast_val]
    have hdot : a ⬝ᵥ b = a' ⬝ᵥ b' := by
      simp only [a', b', dotProduct]
      have h1 : ∀ j, Function.update a t (a t + a c) j * Function.update b c (b c + b t) j =
          a j * b j + (if j = c then a c * b t else 0) + (if j = t then a c * b t else 0) := by
        intro j
        by_cases hjc : j = c
        · subst hjc; simp [mul_add, h]
        · by_cases hjt : j = t
          · subst hjt; simp [add_mul, hjc]
          · simp [hjc, hjt]
      simp_rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hmod : (k₁ : ZMod 2) = (k₂ : ZMod 2) := by rw [hcast, hcast, hdot]
    simpa [ZMod.natCast_eq_natCast_iff'] using hmod
  refine ⟨Complex.I ^ k₁ * (Complex.I ^ k₂)⁻¹, ?_, ?_⟩
  · have hpow : ∀ m : ℕ, ((Complex.I : ℂ) ^ m) ^ 2 = (-1 : ℂ) ^ (m % 2) := fun m ↦ by
      rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
      conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
      norm_num
    rw [mul_pow, inv_pow, hpow, hpow, hparity]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  · rw [pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp, Matrix.mul_smul,
      Matrix.smul_mul, cnotGate_conj_pauliOp h, smul_smul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), mul_one]

/-- `cnotGate h` is Hermitian. -/
theorem cnotGate_conjTranspose {c t : ι} (h : c ≠ t) : (cnotGate h).valᴴ = (cnotGate h).val := by
  ext y x
  simp only [conjTranspose_apply, cnotGate_val_apply]
  have hiff : (x = Function.update y t (y t + y c)) ↔ (y = Function.update x t (x t + x c)) := by
    change x = cnotEquiv h y ↔ y = cnotEquiv h x
    exact ⟨fun e ↦ by rw [e]; exact ((cnotEquiv h).left_inv y).symm,
      fun e ↦ by rw [e]; exact ((cnotEquiv h).right_inv x).symm⟩
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact star_zero ℂ

end MultiQubitGates

/-! ### 2. The Clifford, local Clifford, and CNOT-dihedral subgroups -/

section Subgroups

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The `ι`-qubit Clifford group generated by Hadamard, phase, and CNOT gates. -/
def cliffordGroup : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure
    ({U | ∃ i : ι, U = hadamardGate i} ∪
     {U | ∃ i : ι, U = phaseGate i} ∪
     {U | ∃ (c t : ι) (h : c ≠ t), U = cnotGate h})

/-- The `ι`-qubit local Clifford group generated by single-qubit Hadamard and phase gates. -/
def localCliffordGroup : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure
    ({U | ∃ i : ι, U = hadamardGate i} ∪ {U | ∃ i : ι, U = phaseGate i})

/-- The `ι`-qubit CNOT-dihedral group `⟨CNOT, S, X⟩`. -/
def cnotDihedralGroup : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure
    ({U | ∃ (c t : ι) (h : c ≠ t), U = cnotGate h} ∪
     {U | ∃ i : ι, U = phaseGate i} ∪
     {U | ∃ i : ι, U = pauliXGate i})

variable {ι}

/-- Definitional expansion of `cliffordGroup`. -/
theorem cliffordGroup_def :
    cliffordGroup ι =
      Subgroup.closure
        ({U | ∃ i : ι, U = hadamardGate i} ∪
         {U | ∃ i : ι, U = phaseGate i} ∪
         {U | ∃ (c t : ι) (h : c ≠ t), U = cnotGate h}) := by rfl

/-- Definitional expansion of `localCliffordGroup`. -/
theorem localCliffordGroup_def :
    localCliffordGroup ι =
      Subgroup.closure
        ({U | ∃ i : ι, U = hadamardGate i} ∪ {U | ∃ i : ι, U = phaseGate i}) := by rfl

/-- Definitional expansion of `cnotDihedralGroup`. -/
theorem cnotDihedralGroup_def :
    cnotDihedralGroup ι =
      Subgroup.closure
        ({U | ∃ (c t : ι) (h : c ≠ t), U = cnotGate h} ∪
         {U | ∃ i : ι, U = phaseGate i} ∪
         {U | ∃ i : ι, U = pauliXGate i}) := by rfl

/-- `hadamardGate i` belongs to `localCliffordGroup ι`. -/
theorem hadamardGate_mem_localCliffordGroup (i : ι) :
    hadamardGate i ∈ localCliffordGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ ⟨i, rfl⟩)

/-- `phaseGate i` belongs to `localCliffordGroup ι`. -/
theorem phaseGate_mem_localCliffordGroup (i : ι) :
    phaseGate i ∈ localCliffordGroup ι :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, rfl⟩)

/-- `hadamardGate i` belongs to `cliffordGroup ι`. -/
theorem hadamardGate_mem_cliffordGroup (i : ι) :
    hadamardGate i ∈ cliffordGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))

/-- `phaseGate i` belongs to `cliffordGroup ι`. -/
theorem phaseGate_mem_cliffordGroup (i : ι) :
    phaseGate i ∈ cliffordGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))

/-- `cnotGate h` belongs to `cliffordGroup ι`. -/
theorem cnotGate_mem_cliffordGroup {c t : ι} (h : c ≠ t) :
    cnotGate h ∈ cliffordGroup ι :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨c, t, h, rfl⟩)

/-- `cnotGate h` belongs to `cnotDihedralGroup ι`. -/
theorem cnotGate_mem_cnotDihedralGroup {c t : ι} (h : c ≠ t) :
    cnotGate h ∈ cnotDihedralGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_left _ ⟨c, t, h, rfl⟩))

/-- `phaseGate i` belongs to `cnotDihedralGroup ι`. -/
theorem phaseGate_mem_cnotDihedralGroup (i : ι) :
    phaseGate i ∈ cnotDihedralGroup ι :=
  Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))

/-- `pauliXGate i` belongs to `cnotDihedralGroup ι`. -/
theorem pauliXGate_mem_cnotDihedralGroup (i : ι) :
    pauliXGate i ∈ cnotDihedralGroup ι :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, rfl⟩)

/-- `pauliXGate i = hadamardGate i * phaseGate i * phaseGate i * hadamardGate i`. -/
theorem pauliXGate_eq_hadamard_phase_sq_hadamard (i : ι) :
    pauliXGate i = hadamardGate i * phaseGate i * phaseGate i * hadamardGate i := by
  apply Subtype.ext
  change (pauliXGate i).val = (hadamardGate i).val * (phaseGate i).val * (phaseGate i).val *
    (hadamardGate i).val
  simp only [pauliXGate_val, hadamardGate_val, phaseGate_val, ← subsystemLift_mul]
  congr 1
  have h1 : hadamardMat * phaseMat * phaseMat * hadamardMat =
      hadamardMat * (phaseMat * phaseMat) * hadamardMat := by simp [Matrix.mul_assoc]
  rw [h1, phaseMat_mul_self]
  have h2 := hadamardMat_conj_pauliHermSingle 0 1
  simpa [hadamardMat_conjTranspose] using h2.symm

/-- `pauliXGate i` belongs to `localCliffordGroup ι`. -/
theorem pauliXGate_mem_localCliffordGroup (i : ι) :
    pauliXGate i ∈ localCliffordGroup ι := by
  rw [pauliXGate_eq_hadamard_phase_sq_hadamard]
  exact mul_mem (mul_mem (mul_mem (hadamardGate_mem_localCliffordGroup i)
    (phaseGate_mem_localCliffordGroup i)) (phaseGate_mem_localCliffordGroup i))
    (hadamardGate_mem_localCliffordGroup i)

/-- The local Clifford group is a subgroup of the global Clifford group. -/
theorem localCliffordGroup_le_cliffordGroup :
    localCliffordGroup ι ≤ cliffordGroup ι := by
  rw [localCliffordGroup_def, Subgroup.closure_le]
  rintro U (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hadamardGate_mem_cliffordGroup i
  · exact phaseGate_mem_cliffordGroup i

/-- The CNOT-dihedral group is a subgroup of the global Clifford group. -/
theorem cnotDihedralGroup_le_cliffordGroup :
    cnotDihedralGroup ι ≤ cliffordGroup ι := by
  rw [cnotDihedralGroup_def, Subgroup.closure_le]
  rintro U ((⟨c, t, h, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact cnotGate_mem_cliffordGroup h
  · exact phaseGate_mem_cliffordGroup i
  · exact localCliffordGroup_le_cliffordGroup (pauliXGate_mem_localCliffordGroup i)

private def pauliZGate (i : ι) : unitaryGroup (ι → ZMod 2) ℂ :=
  phaseGate i * phaseGate i

private lemma pauliZGate_val (i : ι) :
    (pauliZGate i).val = subsystemLift (α := fun _ : ι ↦ ZMod 2) i pauliZ := by
  change (phaseGate i).val * (phaseGate i).val = _
  rw [phaseGate_val, ← subsystemLift_mul, phaseMat_mul_self]

private lemma piKronecker_mem_unitaryGroup_aux (M : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
    (hM : ∀ i, M i ∈ unitaryGroup (ZMod 2) ℂ) :
    piKronecker M ∈ unitaryGroup (ι → ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, piKronecker_conjTranspose, piKronecker_mul]
  have h1 : ∀ i, M i * (M i)ᴴ = 1 := fun i ↦ by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hM i)
  simp_rw [h1]; exact piKronecker_one

private lemma pauliOpUnitary_mem_of_single_gates {G : Subgroup (unitaryGroup (ι → ZMod 2) ℂ)}
    (hX : ∀ i, pauliXGate i ∈ G) (hZ : ∀ i, pauliZGate i ∈ G) (a b : ι → ZMod 2) :
    pauliOpUnitary a b ∈ G := by
  have hprod : ∀ (s : Finset ι) (f : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
      (hU : ∀ i, f i ∈ unitaryGroup (ZMod 2) ℂ)
      (hmem : ∀ i, (⟨subsystemLift (α := fun _ : ι ↦ ZMod 2) i (f i),
        subsystemLift_mem_unitaryGroup i (hU i)⟩ : unitaryGroup (ι → ZMod 2) ℂ) ∈ G),
      (⟨piKronecker (fun i ↦ if i ∈ s then f i else 1),
        piKronecker_mem_unitaryGroup_aux _ fun i ↦ by
          split_ifs
          · exact hU i
          · exact one_mem _⟩ : unitaryGroup (ι → ZMod 2) ℂ) ∈ G := by
    intro s f hU hmem
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (⟨piKronecker (fun i ↦ if i ∈ (∅ : Finset ι) then f i else 1),
          piKronecker_mem_unitaryGroup_aux _ fun i ↦ by simp [one_mem]⟩ :
          unitaryGroup (ι → ZMod 2) ℂ) = 1 := Subtype.ext (by simp [piKronecker_one])
      rw [h1]; exact one_mem G
    | @insert j s hjs ih =>
      have hmul : (⟨piKronecker (fun i ↦ if i ∈ insert j s then f i else 1),
          piKronecker_mem_unitaryGroup_aux _ fun i ↦ by split_ifs; exacts [hU i, one_mem _]⟩ :
          unitaryGroup (ι → ZMod 2) ℂ) =
          ⟨subsystemLift (α := fun _ : ι ↦ ZMod 2) j (f j),
            subsystemLift_mem_unitaryGroup j (hU j)⟩ *
          ⟨piKronecker (fun i ↦ if i ∈ s then f i else 1),
            piKronecker_mem_unitaryGroup_aux _ fun i ↦ by split_ifs; exacts [hU i, one_mem _]⟩ := by
        apply Subtype.ext
        change piKronecker _ = subsystemLift (α := fun _ : ι ↦ ZMod 2) j (f j) * piKronecker _
        rw [subsystemLift_eq_piKronecker, piKronecker_mul]
        congr 1; funext i
        by_cases hij : i = j
        · subst hij; simp [hjs]
        · simp [hij]
      rw [hmul]; exact mul_mem (hmem j) ih
  have hXunit : pauliX ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliX_conjTranspose, pauliX_mul_self]
  have hZunit : pauliZ ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliZ_conjTranspose, pauliZ_mul_self]
  have hXa : (⟨pauliOp a 0, pauliOp_mem_unitaryGroup a 0⟩ : unitaryGroup _ ℂ) ∈ G := by
    have hXmem := hprod (Finset.univ.filter fun i ↦ a i = 1) (fun _ ↦ pauliX)
      (fun _ ↦ hXunit) (fun i ↦ hX i)
    convert hXmem using 1
    apply Subtype.ext
    change pauliOp a 0 = piKronecker _
    rw [pauliOp_def]
    congr 1; funext i
    rcases zmod2_cases (a i) with ha | ha
    · simp [ha]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, ↓reduceIte]
      ext y x; simp [weylHeisenberg_apply, rootOfUnity_zmod_two]
  have hZb : (⟨pauliOp 0 b, pauliOp_mem_unitaryGroup 0 b⟩ : unitaryGroup _ ℂ) ∈ G := by
    have hZmem := hprod (Finset.univ.filter fun i ↦ b i = 1) (fun _ ↦ pauliZ)
      (fun _ ↦ hZunit) (fun i ↦ by
        have := hZ i
        convert this using 1
        apply Subtype.ext; exact (pauliZGate_val i).symm)
    convert hZmem using 1
    apply Subtype.ext
    change pauliOp 0 b = piKronecker _
    rw [pauliOp_def]
    congr 1; funext i
    rcases zmod2_cases (b i) with hb | hb
    · simp [hb]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, ↓reduceIte]
      ext y x; simp [weylHeisenberg_apply, rootOfUnity_zmod_two]
  have heq : pauliOpUnitary a b =
      (⟨pauliOp a 0, pauliOp_mem_unitaryGroup a 0⟩ : unitaryGroup _ ℂ) *
      ⟨pauliOp 0 b, pauliOp_mem_unitaryGroup 0 b⟩ := by
    apply Subtype.ext
    change pauliOp a b = pauliOp a 0 * pauliOp 0 b
    rw [pauliOp_mul]; simp
  rw [heq]; exact mul_mem hXa hZb

/-- Every phase-free Pauli operator belongs to `localCliffordGroup ι`. -/
theorem pauliOpUnitary_mem_localCliffordGroup (a b : ι → ZMod 2) :
    pauliOpUnitary a b ∈ localCliffordGroup ι :=
  pauliOpUnitary_mem_of_single_gates pauliXGate_mem_localCliffordGroup
    (fun i ↦ mul_mem (phaseGate_mem_localCliffordGroup i) (phaseGate_mem_localCliffordGroup i))
    a b

/-- Every phase-free Pauli operator belongs to `cnotDihedralGroup ι`. -/
theorem pauliOpUnitary_mem_cnotDihedralGroup (a b : ι → ZMod 2) :
    pauliOpUnitary a b ∈ cnotDihedralGroup ι :=
  pauliOpUnitary_mem_of_single_gates pauliXGate_mem_cnotDihedralGroup
    (fun i ↦ mul_mem (phaseGate_mem_cnotDihedralGroup i) (phaseGate_mem_cnotDihedralGroup i))
    a b

/-- Every phase-free Pauli operator belongs to `cliffordGroup ι`. -/
theorem pauliOpUnitary_mem_cliffordGroup (a b : ι → ZMod 2) :
    pauliOpUnitary a b ∈ cliffordGroup ι :=
  localCliffordGroup_le_cliffordGroup (pauliOpUnitary_mem_localCliffordGroup a b)

/-- Matrix coercion of the inverse of a unitary group element equals its conjugate transpose. -/
theorem coe_unitaryGroup_inv {d : Type*} [Fintype d] [DecidableEq d]
    (V : unitaryGroup d ℂ) : (V⁻¹).val = V.valᴴ := by
  rw [UnitaryGroup.inv_val, star_eq_conjTranspose]

private lemma conj_mul_eq {d : Type*} [Fintype d] (A B M : Matrix d d ℂ) :
    (A * B) * M * (A * B)ᴴ = A * (B * M * Bᴴ) * Aᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Every element of `cliffordGroup ι` conjugates each Hermitian Pauli to a `±1`-signed
Hermitian Pauli. -/
theorem cliffordGroup_conj_pauliHermOp {U : unitaryGroup (ι → ZMod 2) ℂ}
    (hU : U ∈ cliffordGroup ι) (a b : ι → ZMod 2) :
    ∃ (s : ℂ) (a' b' : ι → ZMod 2), s ^ 2 = 1 ∧
      U.val * pauliHermOp a b * U.valᴴ = s • pauliHermOp a' b' := by
  let N : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
    { carrier := {V | (∀ a b : ι → ZMod 2, ∃ (s : ℂ) (a' b' : ι → ZMod 2), s ^ 2 = 1 ∧
        V.val * pauliHermOp a b * V.valᴴ = s • pauliHermOp a' b') ∧
        (∀ a b : ι → ZMod 2, ∃ (s : ℂ) (a' b' : ι → ZMod 2), s ^ 2 = 1 ∧
        V.valᴴ * pauliHermOp a b * V.val = s • pauliHermOp a' b')}
      one_mem' := ⟨fun a b ↦ ⟨1, a, b, one_pow 2, by simp⟩,
        fun a b ↦ ⟨1, a, b, one_pow 2, by simp⟩⟩
      mul_mem' := fun {V₁ V₂} ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦ by
        refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
        · obtain ⟨s₂, a₂, b₂, hs₂, hV₂⟩ := h₂ a b
          obtain ⟨s₁, a₁, b₁, hs₁, hV₁⟩ := h₁ a₂ b₂
          refine ⟨s₂ * s₁, a₁, b₁, by rw [mul_pow, hs₂, hs₁, one_mul], ?_⟩
          rw [Submonoid.coe_mul, conj_mul_eq, hV₂, Matrix.mul_smul, Matrix.smul_mul, hV₁, smul_smul]
        · obtain ⟨t₁, c₁, d₁, ht₁, hV₁'⟩ := h₁' a b
          obtain ⟨t₂, c₂, d₂, ht₂, hV₂'⟩ := h₂' c₁ d₁
          refine ⟨t₁ * t₂, c₂, d₂, by rw [mul_pow, ht₁, ht₂, one_mul], ?_⟩
          have hmul : (V₁ * V₂).valᴴ * pauliHermOp a b * (V₁ * V₂).val =
              V₂.valᴴ * (V₁.valᴴ * pauliHermOp a b * V₁.val) * V₂.val := by
            simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          rw [hmul, hV₁', Matrix.mul_smul, Matrix.smul_mul, hV₂', smul_smul]
      inv_mem' := fun {V} ⟨h1, h2⟩ ↦ by
        have hc := coe_unitaryGroup_inv V
        exact ⟨fun a b ↦ by simpa [hc] using h2 a b, fun a b ↦ by simpa [hc] using h1 a b⟩ }
  have hle : cliffordGroup ι ≤ N := by
    rw [cliffordGroup_def, Subgroup.closure_le]
    rintro V ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, t, h, rfl⟩)
    · have hH : (hadamardGate i).valᴴ = (hadamardGate i).val := by
        rw [hadamardGate_val, ← subsystemLift_conjTranspose, hadamardMat_conjTranspose]
      refine ⟨fun a b ↦ ⟨(-1 : ℂ) ^ (a i * b i).val, _, _,
          neg_one_pow_sq _, hadamardGate_conj_pauliHermOp i a b⟩,
        fun a b ↦ ⟨(-1 : ℂ) ^ (a i * b i).val, _, _,
          neg_one_pow_sq _, by simpa [hH] using hadamardGate_conj_pauliHermOp i a b⟩⟩
    · refine ⟨fun a b ↦ ⟨_, _, _, neg_one_pow_sq _,
          phaseGate_conj_pauliHermOp i a b⟩, fun a b ↦ ?_⟩
      have hinv := phaseGate_conj_pauliHermOp i a (Function.update b i (b i + a i))
      have hupd : Function.update (Function.update b i (b i + a i)) i (b i + a i + a i) = b := by
        ext j; by_cases hj : j = i
        · subst hj; simp [add_assoc, CharTwo.add_self_eq_zero]
        · simp [Function.update_of_ne hj]
      rw [Function.update_self, hupd] at hinv
      have hU1 : (phaseGate i).valᴴ * (phaseGate i).val = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (phaseGate i).property
      have hl : (phaseGate i).valᴴ *
          ((phaseGate i).val * pauliHermOp a (Function.update b i (b i + a i)) *
            (phaseGate i).valᴴ) * (phaseGate i).val =
          (-1 : ℂ) ^ (a i * (b i + a i)).val •
            ((phaseGate i).valᴴ * pauliHermOp a b * (phaseGate i).val) := by
        rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
      have hl1 : (phaseGate i).valᴴ *
          ((phaseGate i).val * pauliHermOp a (Function.update b i (b i + a i)) *
            (phaseGate i).valᴴ) * (phaseGate i).val =
          pauliHermOp a (Function.update b i (b i + a i)) := by
        calc _ = ((phaseGate i).valᴴ * (phaseGate i).val) *
              pauliHermOp a (Function.update b i (b i + a i)) *
              ((phaseGate i).valᴴ * (phaseGate i).val) := by simp only [Matrix.mul_assoc]
          _ = pauliHermOp a (Function.update b i (b i + a i)) := by
                rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hl1] at hl
      let s : ℂ := (-1 : ℂ) ^ (a i * (b i + a i)).val
      have hs : s ^ 2 = 1 := neg_one_pow_sq _
      have hl' : pauliHermOp a (Function.update b i (b i + a i)) =
          s • ((phaseGate i).valᴴ * pauliHermOp a b * (phaseGate i).val) := hl
      have hmul := congrArg (s • ·) hl'
      rw [smul_smul, show s * s = 1 from by rw [← sq]; exact hs, one_smul] at hmul
      exact ⟨s, a, Function.update b i (b i + a i), hs, hmul.symm⟩
    · have hH := cnotGate_conjTranspose h
      refine ⟨fun a b ↦ by
          obtain ⟨s, hs, hc⟩ := cnotGate_conj_pauliHermOp h a b
          exact ⟨s, _, _, hs, hc⟩,
        fun a b ↦ by
          obtain ⟨s, hs, hc⟩ := cnotGate_conj_pauliHermOp h a b
          exact ⟨s, _, _, hs, by simpa [hH] using hc⟩⟩
  exact (hle hU).1 a b

private lemma det_subsystemLift_pow_four (i : ι) (A : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hA : A.det ^ 4 = 1) :
    (subsystemLift (α := fun _ : ι ↦ ZMod 2) i A).det ^ 4 = 1 := by
  have h1 : (subsystemLift (α := fun _ : ι ↦ ZMod 2) i A).det =
      (sitePerm (α := fun _ : ι ↦ ZMod 2) i (subsystemLift i A)).det := by
    rw [sitePerm_def, Matrix.det_submatrix_equiv_self]
  rw [h1, sitePerm_subsystemLift_self, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
    ← pow_mul, mul_comm, pow_mul, hA, one_pow]

private lemma det_cnotGate_pow_four {c t : ι} (h : c ≠ t) :
    (cnotGate h).val.det ^ 4 = 1 := by
  have hsq : (cnotGate h).val * (cnotGate h).val = 1 := by
    have hu := mem_unitaryGroup_iff.mp (cnotGate h).property
    simpa [star_eq_conjTranspose, cnotGate_conjTranspose h] using hu
  have hdet2 : (cnotGate h).val.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, hsq, Matrix.det_one]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdet2, one_pow]

private lemma cliffordGroup_det_pow_four {U : unitaryGroup (ι → ZMod 2) ℂ}
    (hU : U ∈ cliffordGroup ι) : U.val.det ^ 4 = 1 := by
  let D : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
    { carrier := {V | V.val.det ^ 4 = 1}
      one_mem' := by simp
      mul_mem' := fun {V₁ V₂} h₁ h₂ ↦ by
        change (V₁.val * V₂.val).det ^ 4 = 1
        rw [Matrix.det_mul, mul_pow, h₁, h₂, one_mul]
      inv_mem' := fun {V} hV ↦ by
        have h1 : (V⁻¹).val * V.val = 1 := by simp
        have hd : (V⁻¹).val.det * V.val.det = 1 := by
          rw [← Matrix.det_mul, h1, Matrix.det_one]
        have hd4 := congrArg (· ^ 4) hd
        rw [mul_pow, hV, mul_one, one_pow] at hd4
        exact hd4 }
  have hle : cliffordGroup ι ≤ D := by
    rw [cliffordGroup_def, Subgroup.closure_le]
    rintro V ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, t, h, rfl⟩)
    · exact det_subsystemLift_pow_four i hadamardMat (by rw [det_hadamardMat]; norm_num)
    · exact det_subsystemLift_pow_four i phaseMat
        (by rw [det_phaseMat, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num)
    · exact det_cnotGate_pow_four h
  exact hle hU

omit [DecidableEq ι] in
/-- Every `pauliHermOp a b` is Hermitian. -/
@[simp]
theorem pauliHermOp_conjTranspose (a b : ι → ZMod 2) :
    (pauliHermOp a b)ᴴ = pauliHermOp a b := by
  rw [pauliHermOp_def, piKronecker_conjTranspose]
  congr 1; funext i
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    rw [ha, hb] <;> ext y x <;>
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp only [conjTranspose_apply, pauliHermSingle_zero_zero, pauliHermSingle_one_zero,
      pauliHermSingle_zero_one, pauliHermSingle_one_one, pauliI_apply, pauliX_apply, pauliZ_apply,
      pauliY_apply, zmod2_one_ne_zero, zmod2_one_ne_zero.symm, zmod2_one_add_one, zero_add,
      ZMod.val_zero, show (1 : ZMod 2).val = 1 by rfl, ↓reduceIte, pow_zero, pow_one,
      star_one, star_zero, star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_one, mul_neg]

/-- Orthogonality of Hermitian Pauli strings under the Hilbert–Schmidt inner product. -/
theorem trace_pauliHermOp_mul (a b a' b' : ι → ZMod 2) :
    (pauliHermOp a b * pauliHermOp a' b').trace =
      if a = a' ∧ b = b' then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [← pauliHermOp_conjTranspose a b, pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp,
    conjTranspose_smul, smul_mul_smul_comm, trace_smul, trace_conjTranspose_pauliOp_mul]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hnorm : star (Complex.I ^ ∑ i : ι, (a i * b i).val) *
        Complex.I ^ ∑ i : ι, (a i * b i).val = 1 := by
      rw [star_pow, ← mul_pow]; simp [Complex.I_mul_I]
    rw [smul_eq_mul, hnorm, one_mul]
  · simp

/-- Pauli-basis expansion of any `ι`-qubit matrix in terms of `pauliHermOp`. -/
theorem matrix_eq_sum_pauliHermOp (X : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    X = ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ •
      ∑ ab : (ι → ZMod 2) × (ι → ZMod 2),
        (pauliHermOp ab.1 ab.2 * X).trace • pauliHermOp ab.1 ab.2 := by
  have hli : LinearIndependent ℂ
      (fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliHermOp ab.1 ab.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ab
    have htr := congrArg (fun M ↦ (pauliHermOp ab.1 ab.2 * M).trace) hg
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_pauliHermOp_mul,
      Matrix.mul_zero, trace_zero, smul_eq_mul] at htr
    rw [Finset.sum_eq_single ab] at htr
    · simp only [and_self, ↓reduceIte] at htr
      exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega)))
    · intro ab' _ hne
      have : ¬(ab.1 = ab'.1 ∧ ab.2 = ab'.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcard : Fintype.card ((ι → ZMod 2) × (ι → ZMod 2)) =
      Module.finrank ℂ (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
    simp [Module.finrank_matrix, ZMod.card]
  have hspan : Submodule.span ℂ
      (Set.range fun ab : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliHermOp ab.1 ab.2) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  let b := Module.Basis.mk hli (by rw [hspan])
  have hX : X = ∑ ab, b.repr X ab • pauliHermOp ab.1 ab.2 := by
    conv_lhs => rw [← b.sum_repr X]
    refine Finset.sum_congr rfl fun ab _ ↦ by simp [b]
  have hcoeff : ∀ ab, (pauliHermOp ab.1 ab.2 * X).trace =
      b.repr X ab * ((2 ^ Fintype.card ι : ℕ) : ℂ) := fun ab ↦ by
    conv_lhs => rw [hX]
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, trace_pauliHermOp_mul,
      smul_eq_mul]
    rw [Finset.sum_eq_single ab]
    · simp
    · intro ab' _ hne
      have : ¬(ab.1 = ab'.1 ∧ ab.2 = ab'.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro hmem'; exact absurd (Finset.mem_univ _) hmem'
  simp_rw [hcoeff, Finset.smul_sum, smul_smul]
  conv_lhs => rw [hX]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have hd : ((2 ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  congr 1; field_simp

/-- The `ι`-qubit Clifford group is finite. -/
theorem cliffordGroup_finite : (cliffordGroup ι : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite := by
  let F := ((ι → ZMod 2) × (ι → ZMod 2)) →
    ({s : ℂ | s ^ 2 = 1} × ((ι → ZMod 2) × (ι → ZMod 2)))
  have : Finite {s : ℂ | s ^ 2 = 1} := by
    have hsub : {s : ℂ | s ^ 2 = 1} ⊆ ({1, -1} : Set ℂ) := fun s hs ↦ by
      have hs' : s ^ 2 = 1 := hs
      have hmul : (s - 1) * (s + 1) = 0 := by linear_combination hs'
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by linear_combination h2)))
    exact ((Set.toFinite ({1, -1} : Set ℂ)).subset hsub).to_subtype
  have : Finite F := Pi.finite
  let φ : cliffordGroup ι → F := fun U ab ↦
    let h := cliffordGroup_conj_pauliHermOp U.property ab.1 ab.2
    (⟨h.choose, h.choose_spec.choose_spec.choose_spec.1⟩,
      (h.choose_spec.choose, h.choose_spec.choose_spec.choose))
  have hfib : ∀ y : F, (φ ⁻¹' {y}).Finite := by
    intro y
    by_cases hne : (φ ⁻¹' {y}).Nonempty
    · obtain ⟨U₀, hU₀⟩ := hne
      have hroots : ({c : ℂ | c ^ (4 * 2 ^ Fintype.card ι) = 1}).Finite := by
        let p : Polynomial ℂ := Polynomial.X ^ (4 * 2 ^ Fintype.card ι) - 1
        have hp : p ≠ 0 := by
          intro h0
          have hc := congrArg (fun q ↦ q.coeff (4 * 2 ^ Fintype.card ι)) h0
          have hpos : 4 * 2 ^ Fintype.card ι ≠ 0 := by positivity
          simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
            Polynomial.coeff_one, hpos, Polynomial.coeff_zero] at hc
          norm_num at hc
        refine (Finset.finite_toSet p.roots.toFinset).subset fun c hc ↦ ?_
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
          Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        exact sub_eq_zero.mpr hc
      let g : {c : ℂ | c ^ (4 * 2 ^ Fintype.card ι) = 1} → Set (cliffordGroup ι) :=
        fun c ↦ {U | U.val.val = (c : ℂ) • U₀.val.val}
      have hcover : φ ⁻¹' {y} ⊆ ⋃ c : {c : ℂ | c ^ (4 * 2 ^ Fintype.card ι) = 1}, g c := by
        intro U hU
        have hφ : φ U = φ U₀ := hU.trans hU₀.symm
        let W : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := U₀.val.valᴴ * U.val.val
        have hcomm : ∀ a b, W * pauliHermOp a b = pauliHermOp a b * W := by
          intro a b
          have h1 := congrFun hφ (a, b)
          have hspecU :=
            (cliffordGroup_conj_pauliHermOp U.property a b).choose_spec.choose_spec.choose_spec.2
          have hspecU₀ :=
            (cliffordGroup_conj_pauliHermOp U₀.property a b).choose_spec.choose_spec.choose_spec.2
          have hs : (cliffordGroup_conj_pauliHermOp U.property a b).choose =
              (cliffordGroup_conj_pauliHermOp U₀.property a b).choose :=
            congrArg (fun z ↦ (z.1 : ℂ)) h1
          have ha' : (cliffordGroup_conj_pauliHermOp U.property a b).choose_spec.choose =
              (cliffordGroup_conj_pauliHermOp U₀.property a b).choose_spec.choose :=
            congrArg (fun z ↦ z.2.1) h1
          have hb' :
              (cliffordGroup_conj_pauliHermOp U.property a b).choose_spec.choose_spec.choose =
              (cliffordGroup_conj_pauliHermOp U₀.property a b).choose_spec.choose_spec.choose :=
            congrArg (fun z ↦ z.2.2) h1
          have heq : U.val.val * pauliHermOp a b * U.val.valᴴ =
              U₀.val.val * pauliHermOp a b * U₀.val.valᴴ :=
            hspecU.trans ((congrArg₂ (· • ·) hs (congrArg₂ pauliHermOp ha' hb')).trans hspecU₀.symm)
          have hU_mul : U.val.valᴴ * U.val.val = 1 := by
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.val.property
          have hU₀_mul : U₀.val.valᴴ * U₀.val.val = 1 := by
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₀.val.property
          calc W * pauliHermOp a b
              = U₀.val.valᴴ * (U.val.val * pauliHermOp a b * U.val.valᴴ) * U.val.val := by
                simp only [W, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
            _ = U₀.val.valᴴ * (U₀.val.val * pauliHermOp a b * U₀.val.valᴴ) * U.val.val := by
                rw [heq]
            _ = pauliHermOp a b * W := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₀_mul, Matrix.one_mul,
                  Matrix.mul_assoc]
        have hcomm_all : ∀ X, W * X = X * W := fun X ↦ by
          rw [matrix_eq_sum_pauliHermOp X]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun ab _ ↦ ?_
          rw [hcomm]
        have hscalar : ∃ c : ℂ, W = c • 1 := by
          let x₀ : ι → ZMod 2 := 0
          refine ⟨W x₀ x₀, ?_⟩
          ext y x
          have h1 := congrFun₂ (hcomm_all (Matrix.single x x₀ 1)) y x₀
          simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul] at h1 ⊢
          rw [Finset.sum_eq_single x] at h1
          · rw [Finset.sum_eq_single x₀] at h1
            · by_cases hyx : y = x
              · subst hyx; simpa using h1
              · simp only [hyx, Ne.symm hyx, false_and, ↓reduceIte, zero_mul, mul_zero,
                  and_self, mul_one] at h1 ⊢
                exact h1
            · intro k _ hk; simp [Ne.symm hk]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro k _ hk; simp [Ne.symm hk]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        obtain ⟨c, hc⟩ := hscalar
        have hUeq : U.val.val = c • U₀.val.val := by
          have hU₀_r : U₀.val.val * U₀.val.valᴴ = 1 := by
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U₀.val.property
          calc U.val.val = U₀.val.val * W := by
                simp only [W, ← Matrix.mul_assoc, hU₀_r, Matrix.one_mul]
            _ = c • U₀.val.val := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
        have hc_pow : c ^ (4 * 2 ^ Fintype.card ι) = 1 := by
          have hdet := congrArg Matrix.det hUeq
          rw [Matrix.det_smul, Fintype.card_fun, ZMod.card] at hdet
          have hd4 := congrArg (· ^ 4) hdet
          rw [cliffordGroup_det_pow_four U.property, mul_pow,
            cliffordGroup_det_pow_four U₀.property, mul_one, ← pow_mul, mul_comm] at hd4
          exact hd4.symm
        exact Set.mem_iUnion.mpr ⟨⟨c, hc_pow⟩, hUeq⟩
      have : Finite {c : ℂ | c ^ (4 * 2 ^ Fintype.card ι) = 1} := hroots.to_subtype
      refine (Set.finite_iUnion fun c ↦ ?_).subset hcover
      refine Set.Subsingleton.finite fun U₁ h₁ U₂ h₂ ↦ ?_
      apply Subtype.ext; apply Subtype.ext
      exact h₁.trans h₂.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  have hfin : Finite (cliffordGroup ι) := by
    have : (Set.univ : Set (cliffordGroup ι)) = ⋃ y : F, φ ⁻¹' {y} := by ext U; simp
    exact Set.finite_univ_iff.mp (this ▸ Set.finite_iUnion hfib)
  exact Set.toFinite _

/-- The `ι`-qubit local Clifford group is finite. -/
theorem localCliffordGroup_finite :
    (localCliffordGroup ι : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite :=
  cliffordGroup_finite.subset localCliffordGroup_le_cliffordGroup

/-- The `ι`-qubit CNOT-dihedral group is finite. -/
theorem cnotDihedralGroup_finite :
    (cnotDihedralGroup ι : Set (unitaryGroup (ι → ZMod 2) ℂ)).Finite :=
  cliffordGroup_finite.subset cnotDihedralGroup_le_cliffordGroup

/-- Finite ensemble of matrices of a finite subgroup of `unitaryGroup d ℂ`. -/
def subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite) :
    Finset (Matrix d d ℂ) :=
  hG.toFinset.image Subtype.val

variable (ι)

/-- The finite ensemble of `ι`-qubit Clifford unitary matrices. -/
def cliffordFinset :
    Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  subgroupFinset (cliffordGroup ι) cliffordGroup_finite

/-- The finite ensemble of `ι`-qubit local Clifford unitary matrices. -/
def localCliffordFinset :
    Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  subgroupFinset (localCliffordGroup ι) localCliffordGroup_finite

/-- The finite ensemble of `ι`-qubit CNOT-dihedral unitary matrices. -/
def cnotDihedralFinset :
    Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :=
  subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite

/-- Definitional expansion of `cliffordFinset`. -/
theorem cliffordFinset_def :
    cliffordFinset ι = subgroupFinset (cliffordGroup ι) cliffordGroup_finite := by rfl

/-- Definitional expansion of `localCliffordFinset`. -/
theorem localCliffordFinset_def :
    localCliffordFinset ι =
      subgroupFinset (localCliffordGroup ι) localCliffordGroup_finite := by rfl

/-- Definitional expansion of `cnotDihedralFinset`. -/
theorem cnotDihedralFinset_def :
    cnotDihedralFinset ι = subgroupFinset (cnotDihedralGroup ι) cnotDihedralGroup_finite := by rfl

variable {ι}

/-- Membership in `subgroupFinset G hG`. -/
@[simp]
theorem mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite)
    (M : Matrix d d ℂ) :
    M ∈ subgroupFinset G hG ↔ ∃ U : unitaryGroup d ℂ, U ∈ G ∧ U.val = M := by
  simp [subgroupFinset]

/-- `subgroupFinset G hG` is nonempty since `1 ∈ G`. -/
theorem subgroupFinset_nonempty {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite) :
    (subgroupFinset G hG).Nonempty :=
  ⟨1, (mem_subgroupFinset G hG 1).mpr ⟨1, one_mem G, rfl⟩⟩

/-- Every matrix in `subgroupFinset G hG` is unitary. -/
theorem mem_unitaryGroup_of_mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    {G : Subgroup (unitaryGroup d ℂ)} {hG : (G : Set (unitaryGroup d ℂ)).Finite}
    {M : Matrix d d ℂ} (hM : M ∈ subgroupFinset G hG) : M ∈ unitaryGroup d ℂ := by
  obtain ⟨U, _, rfl⟩ := (mem_subgroupFinset G hG M).mp hM
  exact U.property

end Subgroups

end Matrix
