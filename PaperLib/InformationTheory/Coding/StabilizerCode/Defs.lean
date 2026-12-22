module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Trace

/-!
# Multi-Qubit Pauli Groups and Stabilizer Code Definitions

This module defines multi-qubit Pauli operator groups over arbitrary finite qubit index sets, their
faithful unitary representations on the computational-basis Hilbert space, binary symplectic
commutation and quaternary Hamming weight geometry, stabilizer codes, the $2^k$ code-subspace
dimension formula, symplectic parity-check matrix lifts, logical centralizers, and minimum distance.

## Main declarations

* `InformationTheory.Coding.QubitHilbert`, `InformationTheory.Coding.PauliOp`,
  `InformationTheory.Coding.PauliOp.ofLocalFactors`,
  `InformationTheory.Coding.PauliOp.localFactorsEquiv`,
  `InformationTheory.Coding.PauliOp.toMatrix`, `InformationTheory.Coding.PauliOp.toLin`,
  `InformationTheory.Coding.PauliOp.toMatrix_mul`,
  `InformationTheory.Coding.PauliOp.toMatrix_injective`, `InformationTheory.Coding.PauliOp.card`,
  `InformationTheory.Coding.PauliOp.toMatrix_conjTranspose_mul_self`,
  `InformationTheory.Coding.PauliOp.trace_toMatrix`, `InformationTheory.Coding.PauliOp.negOne`,
  `InformationTheory.Coding.PauliOp.pauliX`, `InformationTheory.Coding.PauliOp.pauliZ`,
  `InformationTheory.Coding.PauliOp.symplecticVec`,
  `InformationTheory.Coding.PauliOp.symplecticInner`,
  `InformationTheory.Coding.PauliOp.symplecticBilin`,
  `InformationTheory.Coding.PauliOp.commute_iff_symplecticInner_eq_zero`,
  `InformationTheory.Coding.PauliOp.support`, `InformationTheory.Coding.PauliOp.weight`,
  `InformationTheory.Coding.PauliOp.weight_eq_hammingNorm`,
  `InformationTheory.Coding.PauliOp.commute_of_disjoint_support`.
* `InformationTheory.Coding.StabilizerCode`, `InformationTheory.Coding.StabilizerCode.codeSubspace`,
  `InformationTheory.Coding.StabilizerCode.symplecticSubspace`,
  `InformationTheory.Coding.StabilizerCode.natCard_stabilizer`,
  `InformationTheory.Coding.StabilizerCode.numLogicalQubits`,
  `InformationTheory.Coding.StabilizerCode.finrank_symplecticSubspace_le_card`,
  `InformationTheory.Coding.StabilizerCode.finrank_codeSubspace`,
  `InformationTheory.Coding.StabilizerCode.centralizer`,
  `InformationTheory.Coding.StabilizerCode.IsNontrivialLogical`,
  `InformationTheory.Coding.StabilizerCode.exists_isNontrivialLogical_iff`,
  `InformationTheory.Coding.StabilizerCode.minDistENat`,
  `InformationTheory.Coding.StabilizerCode.minDist`,
  `InformationTheory.Coding.StabilizerCode.minDistENat_eq_top_iff`,
  `InformationTheory.Coding.StabilizerCode.minDistENat_eq_coe_minDist`,
  `InformationTheory.Coding.StabilizerCode.IsCorrectable`,
  `InformationTheory.Coding.StabilizerCode.isCorrectable_of_card_lt_minDist`.

## References

* François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor, *A
  Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*, arXiv:2502.04995 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Finset Matrix Submodule
open scoped BigOperators ComplexConjugate

namespace InformationTheory.Coding

/-! ### 1. Multi-qubit Pauli operators, unitary representation, and symplectic geometry -/

/-- The computational-basis Hilbert space $\ell^2(\mathbb{F}_2^\iota, \mathbb{C})$ of a qubit
system indexed by `ι`. -/
abbrev QubitHilbert (ι : Type*) := EuclideanSpace ℂ (ι → ZMod 2)

/-- A multi-qubit Pauli operator $i^{\mathrm{phase}} \bigotimes_{q \in \iota} X^{x_q} Z^{z_q}$ on
coordinates `ι`, parameterized by its global phase in `ZMod 4` and bit-flip and phase-flip vectors
in `ι → ZMod 2`. -/
@[ext]
structure PauliOp (ι : Type*) where
  /-- Global quarter-turn phase exponent in `ZMod 4`. -/
  phase : ZMod 4
  /-- Bit-flip ($X$) exponent vector in `ι → ZMod 2`. -/
  xVec : ι → ZMod 2
  /-- Phase-flip ($Z$) exponent vector in `ι → ZMod 2`. -/
  zVec : ι → ZMod 2

namespace PauliOp

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod4_cases (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by revert α; decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

section Basic

variable {ι : Type*}

private lemma fun_zmod_two_add_self (x : ι → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod_two_add_self (x q)

private lemma symplectic_add_self (v : ι → ZMod 2 × ZMod 2) : v + v = 0 := by
  ext q <;> exact zmod_two_add_self _

/-- Canonical bijection between `PauliOp ι` and `ZMod 4 × (ι → ZMod 2) × (ι → ZMod 2)`. -/
def equivTuple : PauliOp ι ≃ ZMod 4 × (ι → ZMod 2) × (ι → ZMod 2) where
  toFun P := (P.phase, P.xVec, P.zVec)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivTuple_apply (P : PauliOp ι) :
    P.equivTuple = (P.phase, P.xVec, P.zVec) := by rfl

@[simp, grind =] theorem equivTuple_symm_apply (t : ZMod 4 × (ι → ZMod 2) × (ι → ZMod 2)) :
    equivTuple.symm t = ⟨t.1, t.2.1, t.2.2⟩ := by rfl

/-- Identity Pauli operator `⟨0, 0, 0⟩`. -/
instance instOne : One (PauliOp ι) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem phase_one : (1 : PauliOp ι).phase = 0 := by rfl

@[simp] theorem xVec_one : (1 : PauliOp ι).xVec = 0 := by rfl

@[simp] theorem zVec_one : (1 : PauliOp ι).zVec = 0 := by rfl

/-- Central sign-flip Pauli operator `-I = ⟨2, 0, 0⟩`. -/
def negOne : PauliOp ι := ⟨2, 0, 0⟩

theorem negOne_def : (negOne : PauliOp ι) = ⟨2, 0, 0⟩ := by rfl

@[simp] theorem phase_negOne : (negOne : PauliOp ι).phase = 2 := by rfl

@[simp] theorem xVec_negOne : (negOne : PauliOp ι).xVec = 0 := by rfl

@[simp] theorem zVec_negOne : (negOne : PauliOp ι).zVec = 0 := by rfl

theorem negOne_ne_one : (negOne : PauliOp ι) ≠ 1 := by
  intro h; have hph : (2 : ZMod 4) = 0 := congrArg phase h; revert hph; decide

/-- Pure $X$-type Pauli operator `⟨0, x, 0⟩`. -/
def pauliX (x : ι → ZMod 2) : PauliOp ι := ⟨0, x, 0⟩

theorem pauliX_def (x : ι → ZMod 2) : pauliX x = ⟨0, x, 0⟩ := by rfl

@[simp] theorem phase_pauliX (x : ι → ZMod 2) : (pauliX x).phase = 0 := by rfl

@[simp] theorem xVec_pauliX (x : ι → ZMod 2) : (pauliX x).xVec = x := by rfl

@[simp] theorem zVec_pauliX (x : ι → ZMod 2) : (pauliX x).zVec = 0 := by rfl

@[simp] theorem pauliX_zero : pauliX (0 : ι → ZMod 2) = 1 := by rfl

/-- Pure $Z$-type Pauli operator `⟨0, 0, z⟩`. -/
def pauliZ (z : ι → ZMod 2) : PauliOp ι := ⟨0, 0, z⟩

theorem pauliZ_def (z : ι → ZMod 2) : pauliZ z = ⟨0, 0, z⟩ := by rfl

@[simp] theorem phase_pauliZ (z : ι → ZMod 2) : (pauliZ z).phase = 0 := by rfl

@[simp] theorem xVec_pauliZ (z : ι → ZMod 2) : (pauliZ z).xVec = 0 := by rfl

@[simp] theorem zVec_pauliZ (z : ι → ZMod 2) : (pauliZ z).zVec = z := by rfl

@[simp] theorem pauliZ_zero : pauliZ (0 : ι → ZMod 2) = 1 := by rfl

/-- Binary symplectic vector `q ↦ (P.xVec q, P.zVec q)` of a Pauli operator. -/
def symplecticVec (P : PauliOp ι) : ι → ZMod 2 × ZMod 2 := fun q ↦ (P.xVec q, P.zVec q)

theorem symplecticVec_def (P : PauliOp ι) :
    P.symplecticVec = fun q ↦ (P.xVec q, P.zVec q) := by rfl

@[simp, grind =] theorem symplecticVec_apply (P : PauliOp ι) (q : ι) :
    P.symplecticVec q = (P.xVec q, P.zVec q) := by rfl

@[simp] theorem symplecticVec_one : (1 : PauliOp ι).symplecticVec = 0 := by ext q <;> rfl

@[simp] theorem symplecticVec_negOne : (negOne : PauliOp ι).symplecticVec = 0 := by ext q <;> rfl

end Basic

section FiniteOnly

variable {ι : Type*} [Fintype ι]

/-- Local tensor-factor constructor `i^α ⨂_q σ_{f q}`, where `f q = (0,0), (1,0), (0,1), (1,1)`
denotes local $I, X, Z, Y = i X Z$ respectively. -/
def ofLocalFactors (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) : PauliOp ι :=
  ⟨α + ∑ q : ι, (((f q).1 * (f q).2).val : ZMod 4), fun q ↦ (f q).1, fun q ↦ (f q).2⟩

theorem ofLocalFactors_def (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) :
    ofLocalFactors α f =
      ⟨α + ∑ q : ι, (((f q).1 * (f q).2).val : ZMod 4), fun q ↦ (f q).1, fun q ↦ (f q).2⟩ := by rfl

@[simp] theorem symplecticVec_ofLocalFactors (α : ZMod 4) (f : ι → ZMod 2 × ZMod 2) :
    (ofLocalFactors α f).symplecticVec = f := by ext q <;> rfl

/-- Bundled equivalence between `ZMod 4 × (ι → ZMod 2 × ZMod 2)` and `PauliOp ι`. -/
def localFactorsEquiv : ZMod 4 × (ι → ZMod 2 × ZMod 2) ≃ PauliOp ι where
  toFun p := ofLocalFactors p.1 p.2
  invFun P := (P.phase - ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4), P.symplecticVec)
  left_inv p := by ext <;> simp [ofLocalFactors]
  right_inv P := by ext <;> simp [ofLocalFactors]

@[simp, grind =] theorem localFactorsEquiv_apply (p : ZMod 4 × (ι → ZMod 2 × ZMod 2)) :
    localFactorsEquiv p = ofLocalFactors p.1 p.2 := by rfl

@[simp, grind =] theorem localFactorsEquiv_symm_apply (P : PauliOp ι) :
    localFactorsEquiv.symm P =
      (P.phase - ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4), P.symplecticVec) := by rfl

/-- The uncurried local tensor-factor map `ofLocalFactors` is bijective onto `PauliOp ι`. -/
theorem bijective_uncurry_ofLocalFactors :
    Function.Bijective (Function.uncurry (ofLocalFactors (ι := ι))) :=
  localFactorsEquiv.bijective

/-- Multiplication of multi-qubit Pauli operators. -/
instance instMul : Mul (PauliOp ι) where
  mul P Q := ⟨P.phase + Q.phase + 2 * ((∑ q : ι, P.zVec q * Q.xVec q).val : ZMod 4),
    P.xVec + Q.xVec, P.zVec + Q.zVec⟩

@[simp] theorem phase_mul (P Q : PauliOp ι) :
    (P * Q).phase = P.phase + Q.phase + 2 * ((∑ q : ι, P.zVec q * Q.xVec q).val : ZMod 4) := by rfl

@[simp] theorem xVec_mul (P Q : PauliOp ι) : (P * Q).xVec = P.xVec + Q.xVec := by rfl

@[simp] theorem zVec_mul (P Q : PauliOp ι) : (P * Q).zVec = P.zVec + Q.zVec := by rfl

@[simp] theorem symplecticVec_mul (P Q : PauliOp ι) :
    (P * Q).symplecticVec = P.symplecticVec + Q.symplecticVec := by ext q <;> rfl

/-- Inversion of multi-qubit Pauli operators. -/
instance instInv : Inv (PauliOp ι) where
  inv P := ⟨-P.phase + 2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4), P.xVec, P.zVec⟩

@[simp] theorem phase_inv (P : PauliOp ι) :
    P⁻¹.phase = -P.phase + 2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4) := by rfl

@[simp] theorem xVec_inv (P : PauliOp ι) : P⁻¹.xVec = P.xVec := by rfl

@[simp] theorem zVec_inv (P : PauliOp ι) : P⁻¹.zVec = P.zVec := by rfl

@[simp] theorem symplecticVec_inv (P : PauliOp ι) : P⁻¹.symplecticVec = P.symplecticVec := by
  ext q <;> rfl

@[simp] theorem pauliX_mul_pauliX (x y : ι → ZMod 2) : pauliX x * pauliX y = pauliX (x + y) := by
  ext <;> simp [pauliX]

@[simp] theorem pauliZ_mul_pauliZ (z w : ι → ZMod 2) : pauliZ z * pauliZ w = pauliZ (z + w) := by
  ext <;> simp [pauliZ]

@[simp] theorem pauliX_mul_pauliZ (x z : ι → ZMod 2) : pauliX x * pauliZ z = ⟨0, x, z⟩ := by
  ext <;> simp [pauliX, pauliZ]

/-- Computational-basis `(2 ^ |ι|) × (2 ^ |ι|)` complex matrix of a Pauli operator `P`. -/
def toMatrix (P : PauliOp ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = v + P.xVec then
      (Complex.I ^ P.phase.val) * ∏ q : ι, ((-1 : ℂ) ^ (P.zVec q * v q).val)
    else 0

theorem toMatrix_def (P : PauliOp ι) :
    P.toMatrix = Matrix.of fun u v ↦
      if u = v + P.xVec then
        (Complex.I ^ P.phase.val) * ∏ q : ι, ((-1 : ℂ) ^ (P.zVec q * v q).val)
      else 0 := by rfl

@[simp, grind =] theorem toMatrix_apply (P : PauliOp ι) (u v : ι → ZMod 2) :
    P.toMatrix u v =
      if u = v + P.xVec then
        (Complex.I ^ P.phase.val) * ∏ q : ι, ((-1 : ℂ) ^ (P.zVec q * v q).val)
      else 0 := by rfl

/-- The identity Pauli operator acts as the identity matrix. -/
@[simp] theorem toMatrix_one : (1 : PauliOp ι).toMatrix = 1 := by ext u v; simp [Matrix.one_apply]

/-- The element `negOne` acts as `-1` in matrix form. -/
@[simp] theorem toMatrix_negOne : (negOne : PauliOp ι).toMatrix = -1 := by
  ext u v
  have hval : (2 : ZMod 4).val = 2 := by decide
  by_cases huv : u = v
  · subst huv; simp [negOne, hval]
  · simp [negOne, huv]

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod_two_add_self, hv1]

private lemma prod_neg_one_pow_val {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod_two_add, ih]

private lemma I_pow_mod_four (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod_four_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  rw [← pow_add, I_pow_mod_four (α + β).val, I_pow_mod_four (α.val + β.val)]
  congr 1; revert α β; decide

private lemma I_pow_two_mul_zmod_two (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases a with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

private lemma I_pow_val_inj {α β : ZMod 4} (h : (Complex.I : ℂ) ^ α.val = Complex.I ^ β.val) :
    α = β := by
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  rcases zmod4_cases α with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases β with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_three, Complex.I_sq, Complex.ext_iff] at h ⊢ <;>
    norm_num at h

private lemma neg_one_pow_val_inj {a b : ZMod 2} (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) :
    a = b := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [hv1] at h ⊢ <;> norm_num at h

/-- The computational-basis matrix representation `PauliOp.toMatrix` is faithful (injective). -/
theorem toMatrix_injective : Function.Injective (toMatrix (ι := ι)) := by
  classical
  intro P Q hPQ
  have h0 : P.toMatrix P.xVec 0 = Q.toMatrix P.xVec 0 := congrFun₂ hPQ P.xVec 0
  have hP0 : P.toMatrix P.xVec 0 = Complex.I ^ P.phase.val := by simp
  rw [hP0] at h0
  have hI_ne : (Complex.I : ℂ) ^ P.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hx : P.xVec = Q.xVec := by by_contra hne; simp [hne] at h0
  have hQ0 : Q.toMatrix P.xVec 0 = Complex.I ^ Q.phase.val := by simp [← hx]
  rw [hQ0] at h0
  have hphase : P.phase = Q.phase := I_pow_val_inj h0
  have hz : P.zVec = Q.zVec := by
    ext q₀
    let v : ι → ZMod 2 := Function.update 0 q₀ 1
    have hv := congrFun₂ hPQ (v + P.xVec) v
    simp only [toMatrix_apply, ← hx, ← hphase, ↓reduceIte] at hv
    have hprod_eq := mul_left_cancel₀ hI_ne hv
    have hsimp : ∀ z : ι → ZMod 2,
        (∏ q : ι, (-1 : ℂ) ^ (z q * v q).val) = (-1 : ℂ) ^ (z q₀).val := fun z ↦ by
      rw [Finset.prod_eq_single q₀]
      · simp [v]
      · intro q _ hqq₀; simp [v, hqq₀]
      · intro h; exact (h (mem_univ q₀)).elim
    rw [hsimp P.zVec, hsimp Q.zVec] at hprod_eq
    exact neg_one_pow_val_inj hprod_eq
  ext <;> simp [hphase, hx, hz]

private lemma zmod2_val_sum_two_mul {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    2 * ((∑ a ∈ s, f a).val : ZMod 4) = ∑ a ∈ s, 2 * ((f a).val : ZMod 4) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    exact (by decide : ∀ x y : ZMod 2,
      2 * ((x + y).val : ZMod 4) = 2 * (x.val : ZMod 4) + 2 * (y.val : ZMod 4)) _ _

/-- Finite multi-qubit Pauli group structure on `PauliOp ι`. -/
instance instGroup : Group (PauliOp ι) where
  mul_assoc P Q R := by
    ext
    · simp only [phase_mul, zVec_mul, xVec_mul, Pi.add_apply]
      have hd : ∀ a b c : ZMod 2,
          2 * (((a + b) * c).val : ZMod 4) =
            2 * ((a * c).val : ZMod 4) + 2 * ((b * c).val : ZMod 4) := by decide
      rw [zmod2_val_sum_two_mul, zmod2_val_sum_two_mul, zmod2_val_sum_two_mul,
        zmod2_val_sum_two_mul]
      have h1 : (∑ q : ι, 2 * (((P.zVec q + Q.zVec q) * R.xVec q).val : ZMod 4)) =
          (∑ q : ι, 2 * ((P.zVec q * R.xVec q).val : ZMod 4)) +
            ∑ q : ι, 2 * ((Q.zVec q * R.xVec q).val : ZMod 4) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ hd _ _ _
      have h2 : (∑ q : ι, 2 * ((P.zVec q * (Q.xVec q + R.xVec q)).val : ZMod 4)) =
          (∑ q : ι, 2 * ((P.zVec q * Q.xVec q).val : ZMod 4)) +
            ∑ q : ι, 2 * ((P.zVec q * R.xVec q).val : ZMod 4) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [mul_comm (P.zVec q), mul_comm (P.zVec q), mul_comm (P.zVec q)]
        exact hd _ _ _
      rw [h1, h2]; ring
    · exact congrFun (add_assoc P.xVec Q.xVec R.xVec) _
    · exact congrFun (add_assoc P.zVec Q.zVec R.zVec) _
  one_mul P := by ext <;> simp
  mul_one P := by ext <;> simp
  inv_mul_cancel P := by
    ext
    · simp only [phase_mul, phase_inv, zVec_inv, phase_one]
      set c : ZMod 4 := ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4)
      have h : -P.phase + 2 * c + P.phase + 2 * c = (4 : ZMod 4) * c := by ring
      rw [h]; exact zero_mul c
    · exact congrFun (fun_zmod_two_add_self P.xVec) _
    · exact congrFun (fun_zmod_two_add_self P.zVec) _

/-- Every Pauli operator squares to either `1` or `PauliOp.negOne`. -/
theorem mul_self_eq_one_or_negOne (P : PauliOp ι) : P * P = 1 ∨ P * P = negOne := by
  set c : ZMod 4 := P.phase + ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4)
  have hph : (P * P).phase = 2 * c := by simp only [phase_mul, c]; ring
  rcases (by decide : ∀ γ : ZMod 4, 2 * γ = 0 ∨ 2 * γ = 2) c with hc0 | hc2
  · exact .inl (PauliOp.ext (hph.trans hc0) (fun_zmod_two_add_self _) (fun_zmod_two_add_self _))
  · exact .inr (PauliOp.ext (hph.trans hc2) (fun_zmod_two_add_self _) (fun_zmod_two_add_self _))

/-- Every phase-zero local tensor product `ofLocalFactors 0 f` is an involution (`P * P = 1`). -/
@[simp] theorem ofLocalFactors_zero_mul_self (f : ι → ZMod 2 × ZMod 2) :
    ofLocalFactors 0 f * ofLocalFactors 0 f = 1 := by
  ext q
  · simp only [phase_mul, ofLocalFactors, zero_add, phase_one]
    have hcomm : (∑ q : ι, (f q).2 * (f q).1) = ∑ q : ι, (f q).1 * (f q).2 :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, zmod2_val_sum_two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦
      (by decide : ∀ a : ZMod 2, (a.val : ZMod 4) + (a.val : ZMod 4) + 2 * (a.val : ZMod 4) = 0) _
  · exact zmod_two_add_self (f q).1
  · exact zmod_two_add_self (f q).2

/-- Binary symplectic inner product `∑ q, ((u q).1 * (v q).2 + (u q).2 * (v q).1)` on
`ι → ZMod 2 × ZMod 2`. -/
def symplecticInner (u v : ι → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ q : ι, ((u q).1 * (v q).2 + (u q).2 * (v q).1)

theorem symplecticInner_def (u v : ι → ZMod 2 × ZMod 2) :
    symplecticInner u v = ∑ q : ι, ((u q).1 * (v q).2 + (u q).2 * (v q).1) := by rfl

/-- `PauliOp.symplecticInner` bundled as a `ZMod 2`-bilinear form on `ι → ZMod 2 × ZMod 2`. -/
def symplecticBilin : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) symplecticInner
    (fun u v w ↦ by
      simp only [symplecticInner, Pi.add_apply, Prod.fst_add, Prod.snd_add,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [symplecticInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v w ↦ by
      simp only [symplecticInner, Pi.add_apply, Prod.fst_add, Prod.snd_add,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun c u v ↦ by
      simp only [symplecticInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] theorem symplecticBilin_apply (u v : ι → ZMod 2 × ZMod 2) :
    symplecticBilin u v = symplecticInner u v := by rfl

theorem symplecticInner_comm (u v : ι → ZMod 2 × ZMod 2) :
    symplecticInner u v = symplecticInner v u := Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isSymm_symplecticBilin : (symplecticBilin (ι := ι)).IsSymm := ⟨symplecticInner_comm⟩

theorem isRefl_symplecticBilin : (symplecticBilin (ι := ι)).IsRefl := isSymm_symplecticBilin.isRefl

/-- The binary symplectic form on `ι → ZMod 2 × ZMod 2` is nondegenerate. -/
theorem nondegenerate_symplecticBilin : (symplecticBilin (ι := ι)).Nondegenerate := by
  classical
  have hleft : ∀ u : ι → ZMod 2 × ZMod 2, (∀ v, symplecticBilin u v = 0) → u = 0 := by
    intro u hu; ext q₀
    · have h1 := hu (Pi.single q₀ (0, 1))
      rw [symplecticBilin_apply, symplecticInner, Finset.sum_eq_single q₀] at h1
      · simpa using h1
      · intro q _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (mem_univ q₀)).elim
    · have h2 := hu (Pi.single q₀ (1, 0))
      rw [symplecticBilin_apply, symplecticInner, Finset.sum_eq_single q₀] at h2
      · simpa using h2
      · intro q _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (mem_univ q₀)).elim
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [symplecticBilin_apply, symplecticInner_comm, ← symplecticBilin_apply]; exact hv u

/-- Two Pauli operators commute if and only if their binary symplectic vectors are orthogonal. -/
theorem commute_iff_symplecticInner_eq_zero (P Q : PauliOp ι) :
    Commute P Q ↔ symplecticInner P.symplecticVec Q.symplecticVec = 0 := by
  rw [commute_iff_eq, PauliOp.ext_iff]
  simp only [phase_mul, xVec_mul, zVec_mul, add_comm P.xVec Q.xVec, add_comm P.zVec Q.zVec,
    and_true, add_comm P.phase Q.phase, add_right_inj]
  have h2 : ∀ a b : ZMod 2, 2 * (a.val : ZMod 4) = 2 * (b.val : ZMod 4) ↔ a = b := by decide
  have hadd : ∀ a b : ZMod 2, a = b ↔ b + a = 0 := by decide
  rw [h2, hadd, ← Finset.sum_add_distrib, symplecticInner]
  exact Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun _ _ ↦ by simp; ring))

/-- Support of a Pauli operator: coordinates where `xVec q ≠ 0 ∨ zVec q ≠ 0`. -/
def support (P : PauliOp ι) : Finset ι :=
  Finset.univ.filter fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0

theorem support_def (P : PauliOp ι) :
    P.support = Finset.univ.filter fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by rfl

@[simp, grind =] theorem mem_support_iff {P : PauliOp ι} {q : ι} :
    q ∈ P.support ↔ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by simp [support]

theorem mem_support_iff_symplecticVec_ne_zero {P : PauliOp ι} {q : ι} :
    q ∈ P.support ↔ P.symplecticVec q ≠ 0 := by
  simp only [mem_support_iff, symplecticVec_apply, ne_eq, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero]
  tauto

/-- Pauli weight: number of coordinates in `P.support`. -/
def weight (P : PauliOp ι) : ℕ := P.support.card

theorem weight_def (P : PauliOp ι) : P.weight = P.support.card := by rfl

/-- Pauli weight equals the quaternary Hamming weight of `P.symplecticVec`. -/
theorem weight_eq_hammingNorm (P : PauliOp ι) : P.weight = hammingNorm P.symplecticVec := by
  rw [weight, hammingNorm]; congr 1; ext q
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  exact mem_support_iff_symplecticVec_ne_zero

@[simp] theorem support_inv (P : PauliOp ι) : P⁻¹.support = P.support := by ext q; simp

@[simp] theorem weight_eq_zero_iff_symplecticVec_eq_zero (P : PauliOp ι) :
    P.weight = 0 ↔ P.symplecticVec = 0 := by rw [weight_eq_hammingNorm, hammingNorm_eq_zero]

/-- Pauli operators with disjoint supports commute. -/
theorem commute_of_disjoint_support {P Q : PauliOp ι} (h : Disjoint P.support Q.support) :
    Commute P Q := by
  rw [commute_iff_symplecticInner_eq_zero, symplecticInner]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hP : q ∈ P.support
  · have hQ : q ∉ Q.support := Finset.disjoint_left.mp h hP
    rw [mem_support_iff] at hQ; push Not at hQ; simp [hQ.1, hQ.2]
  · rw [mem_support_iff] at hP; push Not at hP; simp [hP.1, hP.2]

end FiniteOnly

section FiniteDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decidable equality on `PauliOp ι` for finite decidable `ι`. -/
instance instDecidableEq : DecidableEq (PauliOp ι) :=
  fun P Q ↦ decidable_of_iff (P.equivTuple = Q.equivTuple) equivTuple.injective.eq_iff

/-- Finite-type instance on `PauliOp ι` for finite decidable `ι`. -/
instance instFintype : Fintype (PauliOp ι) := Fintype.ofEquiv _ equivTuple.symm

/-- The cardinality of the multi-qubit Pauli group on `ι` is `4 * 4 ^ Fintype.card ι`. -/
theorem card : Fintype.card (PauliOp ι) = 4 * 4 ^ Fintype.card ι := by
  rw [Fintype.ofEquiv_card equivTuple.symm]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, ← mul_pow]; norm_num

/-- Support of a product is contained in the union of the supports. -/
theorem support_mul_subset (P Q : PauliOp ι) : (P * Q).support ⊆ P.support ∪ Q.support := by
  intro q hq
  rw [mem_union, mem_support_iff_symplecticVec_ne_zero, mem_support_iff_symplecticVec_ne_zero]
  rw [mem_support_iff_symplecticVec_ne_zero, symplecticVec_mul, Pi.add_apply] at hq
  by_contra h; push Not at h; exact hq (by rw [h.1, h.2, add_zero])

/-- Computational-basis $\mathbb{C}$-linear operator of `P` on `QubitHilbert ι`. -/
def toLin (P : PauliOp ι) : QubitHilbert ι →ₗ[ℂ] QubitHilbert ι :=
  Matrix.toEuclideanLin P.toMatrix

theorem toLin_def (P : PauliOp ι) : P.toLin = Matrix.toEuclideanLin P.toMatrix := by rfl

/-- `PauliOp.toMatrix` preserves multiplication: `(P * Q).toMatrix = P.toMatrix * Q.toMatrix`. -/
@[simp] theorem toMatrix_mul (P Q : PauliOp ι) :
    (P * Q).toMatrix = P.toMatrix * Q.toMatrix := by
  ext u w; rw [Matrix.mul_apply]
  have hsingle : (∑ x : ι → ZMod 2, P.toMatrix u x * Q.toMatrix x w) =
      P.toMatrix u (w + Q.xVec) * Q.toMatrix (w + Q.xVec) w :=
    Finset.sum_eq_single (w + Q.xVec) (fun v _ hv ↦ by simp [toMatrix_apply, hv])
      (fun h ↦ (h (mem_univ _)).elim)
  rw [hsingle]
  have hw : w + (P.xVec + Q.xVec) = w + Q.xVec + P.xVec := by abel
  by_cases hu : u = w + (P.xVec + Q.xVec)
  · subst hu
    simp only [toMatrix_apply, xVec_mul, zVec_mul, phase_mul, ↓reduceIte, hw, Pi.add_apply]
    have hprod :
        (∏ q : ι, (-1 : ℂ) ^ (P.zVec q * (w q + Q.xVec q)).val) *
            (∏ q : ι, (-1 : ℂ) ^ (Q.zVec q * w q).val) =
          (-1 : ℂ) ^ (∑ q : ι, P.zVec q * Q.xVec q).val *
            ∏ q : ι, (-1 : ℂ) ^ ((P.zVec q + Q.zVec q) * w q).val := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ q : ι,
          (-1 : ℂ) ^ (P.zVec q * (w q + Q.xVec q)).val * (-1 : ℂ) ^ (Q.zVec q * w q).val =
            (-1 : ℂ) ^ (P.zVec q * Q.xVec q).val *
              (-1 : ℂ) ^ ((P.zVec q + Q.zVec q) * w q).val := fun q ↦ by
        rw [← neg_one_pow_zmod_two_add, ← neg_one_pow_zmod_two_add]; congr 2; ring
      simp_rw [hterm]; rw [Finset.prod_mul_distrib, prod_neg_one_pow_val]
    rw [I_pow_zmod_four_add, I_pow_zmod_four_add, I_pow_two_mul_zmod_two]
    linear_combination (Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val) * hprod.symm
  · have hu' : u ≠ w + Q.xVec + P.xVec := by rwa [← hw]
    simp [toMatrix_apply, hu, hu']

@[simp] theorem toLin_one : (1 : PauliOp ι).toLin = LinearMap.id := by
  rw [toLin, toMatrix_one,
    Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := ι → ZMod 2) (n := ι → ZMod 2),
    Matrix.toLin_one]

@[simp] theorem toLin_mul (P Q : PauliOp ι) : (P * Q).toLin = P.toLin ∘ₗ Q.toLin := by
  let b := (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
  have heq :=
    Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := ι → ZMod 2) (n := ι → ZMod 2)
  simp only [toLin, heq, toMatrix_mul]
  exact Matrix.toLin_mul b b b P.toMatrix Q.toMatrix

/-- Every Pauli operator is unitary: `P.toMatrix.conjTranspose * P.toMatrix = 1`. -/
@[simp] theorem toMatrix_conjTranspose_mul_self (P : PauliOp ι) :
    P.toMatrix.conjTranspose * P.toMatrix = 1 := by
  ext u w; rw [Matrix.mul_apply]
  by_cases huw : u = w
  · subst huw
    rw [Finset.sum_eq_single (u + P.xVec)]
    · simp only [Matrix.conjTranspose_apply, toMatrix_apply, ↓reduceIte, Matrix.one_apply_eq]
      rw [star_mul', mul_mul_mul_comm]
      have hI : star (Complex.I ^ P.phase.val) * Complex.I ^ P.phase.val = 1 := by
        rw [star_pow, ← mul_pow]; simp
      have hP : star (∏ q : ι, (-1 : ℂ) ^ (P.zVec q * u q).val) *
          ∏ q : ι, (-1 : ℂ) ^ (P.zVec q * u q).val = 1 := by
        rw [prod_neg_one_pow_val, star_pow, ← mul_pow]; simp
      rw [hI, hP, mul_one]
    · intro v _ hv; simp [toMatrix_apply, hv]
    · intro h; exact (h (mem_univ _)).elim
  · rw [Matrix.one_apply_ne huw, Finset.sum_eq_zero]
    intro v _
    by_cases hv : v = u + P.xVec
    · have hvw : v ≠ w + P.xVec := fun h ↦ huw (add_right_cancel (hv.symm.trans h))
      simp [toMatrix_apply, hvw]
    · simp [toMatrix_apply, hv]

@[simp] theorem toMatrix_mul_conjTranspose (P : PauliOp ι) :
    P.toMatrix * P.toMatrix.conjTranspose = 1 := by
  have hct : P.toMatrix.conjTranspose = (P⁻¹).toMatrix :=
    calc P.toMatrix.conjTranspose
        = P.toMatrix.conjTranspose * (P * P⁻¹).toMatrix := by simp
      _ = (P.toMatrix.conjTranspose * P.toMatrix) * (P⁻¹).toMatrix := by
          rw [toMatrix_mul, Matrix.mul_assoc]
      _ = (P⁻¹).toMatrix := by rw [toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  rw [hct, ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- Trace of a multi-qubit Pauli matrix: `I ^ P.phase.val * 2 ^ |ι|` on scalar Paulis (`xVec = 0`
and `zVec = 0`), and `0` on all non-scalar Paulis. -/
theorem trace_toMatrix (P : PauliOp ι) :
    P.toMatrix.trace =
      if P.xVec = 0 ∧ P.zVec = 0 then
        (Complex.I ^ P.phase.val) * (2 ^ Fintype.card ι : ℂ)
      else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  by_cases hx : P.xVec = 0
  · by_cases hz : P.zVec = 0
    · simp [hx, hz, mul_comm]
    · simp only [hx, hz, and_false, ↓reduceIte, toMatrix_apply, add_zero]
      rw [← Finset.mul_sum]
      suffices hsum : (∑ i : ι → ZMod 2, ∏ q : ι, (-1 : ℂ) ^ (P.zVec q * i q).val) = 0 by
        rw [hsum, mul_zero]
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hz
      have hq₀1 : P.zVec q₀ = 1 := (zmod2_cases (P.zVec q₀)).resolve_left hq₀
      let e : ι → ZMod 2 := Function.update 0 q₀ 1
      set S : ℂ := ∑ i : ι → ZMod 2, ∏ q : ι, (-1 : ℂ) ^ (P.zVec q * i q).val
      have hshift : S = -S := by
        symm; rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun v ↦ ?_
        rw [prod_neg_one_pow_val, prod_neg_one_pow_val]
        have hsum_add : (∑ q : ι, P.zVec q * (Equiv.addRight e v) q) =
            (∑ q : ι, P.zVec q * v q) + 1 := by
          change (∑ q : ι, P.zVec q * (v + e) q) = (∑ q : ι, P.zVec q * v q) + 1
          simp_rw [Pi.add_apply, mul_add]; rw [Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_eq_single q₀]
          · simp [e, hq₀1]
          · intro q _ hne; simp [e, hne]
          · intro h; exact (h (mem_univ q₀)).elim
        rw [hsum_add, neg_one_pow_zmod_two_add, ZMod.val_one, pow_one, mul_neg_one]
      linear_combination (1 / 2 : ℂ) * hshift
  · simp only [hx, false_and, ↓reduceIte, toMatrix_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hne : v ≠ v + P.xVec := fun h ↦ hx (add_left_cancel (a := v) (by simpa using h.symm))
    simp [hne]

end FiniteDecidable
end PauliOp

/-! ### 2. Stabilizer codes, code-subspace dimension $2^k$, and minimum distance -/

/-- A quantum stabilizer code on qubit index set `ι`: an abelian subgroup of `PauliOp ι` not
containing `-I = PauliOp.negOne`. -/
@[ext]
structure StabilizerCode (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Abelian stabilizer subgroup in `PauliOp ι`. -/
  stabilizer : Subgroup (PauliOp ι)
  /-- Elements of `stabilizer` commute pairwise. -/
  comm_stabilizer : ∀ ⦃P Q⦄, P ∈ stabilizer → Q ∈ stabilizer → Commute P Q
  /-- The stabilizer subgroup does not contain `-I`. -/
  negOne_notMem : PauliOp.negOne ∉ stabilizer

namespace StabilizerCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every element of a stabilizer subgroup has order dividing `2` (`P * P = 1`). -/
theorem mul_self_eq_one {C : StabilizerCode ι} {P : PauliOp ι} (hP : P ∈ C.stabilizer) :
    P * P = 1 :=
  (PauliOp.mul_self_eq_one_or_negOne P).resolve_right fun hneg ↦
    C.negOne_notMem (hneg ▸ C.stabilizer.mul_mem hP hP)

/-- Every element of a stabilizer subgroup equals its own inverse (`P⁻¹ = P`). -/
theorem inv_eq_self {C : StabilizerCode ι} {P : PauliOp ι} (hP : P ∈ C.stabilizer) :
    P⁻¹ = P := inv_eq_of_mul_eq_one_right (C.mul_self_eq_one hP)

/-- Any stabilizer element with zero binary symplectic vector equals `1`. -/
theorem eq_one_of_symplecticVec_eq_zero {C : StabilizerCode ι} {P : PauliOp ι}
    (hP : P ∈ C.stabilizer) (h0 : P.symplecticVec = 0) : P = 1 := by
  have hx : P.xVec = 0 := funext fun q ↦ congrArg Prod.fst (congrFun h0 q)
  have hz : P.zVec = 0 := funext fun q ↦ congrArg Prod.snd (congrFun h0 q)
  have hsq := congrArg PauliOp.phase (C.mul_self_eq_one hP)
  rcases PauliOp.zmod4_cases P.phase with hph | hph | hph | hph
  · ext <;> simp [hph, hx, hz]
  · exfalso; simp only [PauliOp.phase_mul, hx, hz, Pi.zero_apply, mul_zero, sum_const_zero,
      ZMod.val_zero, Nat.cast_zero, add_zero, hph, PauliOp.phase_one] at hsq
    revert hsq; decide
  · exfalso
    have hneg : P = PauliOp.negOne := by ext <;> simp [hph, hx, hz]
    exact C.negOne_notMem (hneg ▸ hP)
  · exfalso; simp only [PauliOp.phase_mul, hx, hz, Pi.zero_apply, mul_zero, sum_const_zero,
      ZMod.val_zero, Nat.cast_zero, add_zero, hph, PauliOp.phase_one] at hsq
    revert hsq; decide

/-- The binary symplectic map is injective on `C.stabilizer`. -/
theorem injOn_symplecticVec_stabilizer (C : StabilizerCode ι) :
    Set.InjOn PauliOp.symplecticVec (C.stabilizer : Set (PauliOp ι)) := by
  intro P hP Q hQ hPQ
  have hmem : P * Q⁻¹ ∈ C.stabilizer := C.stabilizer.mul_mem hP (C.stabilizer.inv_mem hQ)
  have h0 : (P * Q⁻¹).symplecticVec = 0 := by
    rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, hPQ]
    exact PauliOp.symplectic_add_self Q.symplecticVec
  exact eq_of_mul_inv_eq_one (C.eq_one_of_symplecticVec_eq_zero hmem h0)

/-- The code subspace in `QubitHilbert ι`: joint `+1`-eigenspace of all `P ∈ C.stabilizer`. -/
def codeSubspace (C : StabilizerCode ι) : Submodule ℂ (QubitHilbert ι) where
  carrier := {ψ | ∀ P ∈ C.stabilizer, P.toLin ψ = ψ}
  add_mem' hψ hφ P hP := by rw [map_add, hψ P hP, hφ P hP]
  zero_mem' P _ := map_zero P.toLin
  smul_mem' _ _ hψ P hP := by rw [map_smul, hψ P hP]

theorem codeSubspace_def (C : StabilizerCode ι) :
    (C.codeSubspace : Set (QubitHilbert ι)) = {ψ | ∀ P ∈ C.stabilizer, P.toLin ψ = ψ} := by rfl

@[simp, grind =] theorem mem_codeSubspace_iff {C : StabilizerCode ι} {ψ : QubitHilbert ι} :
    ψ ∈ C.codeSubspace ↔ ∀ P ∈ C.stabilizer, P.toLin ψ = ψ := by exact Iff.rfl

/-- Binary symplectic subspace `PauliOp.symplecticVec '' C.stabilizer` over `ZMod 2`. -/
def symplecticSubspace (C : StabilizerCode ι) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) where
  carrier := PauliOp.symplecticVec '' (C.stabilizer : Set (PauliOp ι))
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, C.stabilizer.mul_mem hP hQ, PauliOp.symplecticVec_mul P Q⟩
  zero_mem' := ⟨1, C.stabilizer.one_mem, PauliOp.symplecticVec_one⟩
  smul_mem' c := by
    rintro _ ⟨P, hP, rfl⟩
    rcases PauliOp.zmod2_cases c with rfl | rfl
    · simpa using ⟨1, C.stabilizer.one_mem, PauliOp.symplecticVec_one⟩
    · simpa using ⟨P, hP, rfl⟩

theorem symplecticSubspace_def (C : StabilizerCode ι) :
    (C.symplecticSubspace : Set (ι → ZMod 2 × ZMod 2)) =
      PauliOp.symplecticVec '' (C.stabilizer : Set (PauliOp ι)) := by rfl

@[simp, grind =] theorem mem_symplecticSubspace_iff {C : StabilizerCode ι}
    {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.symplecticSubspace ↔ ∃ P ∈ C.stabilizer, P.symplecticVec = v := by exact Iff.rfl

/-- Canonical bijection between `C.stabilizer` and `C.symplecticSubspace`. -/
def stabilizerEquivSymplecticSubspace (C : StabilizerCode ι) :
    C.stabilizer ≃ C.symplecticSubspace :=
  Equiv.ofBijective (fun P ↦ ⟨P.val.symplecticVec, ⟨P.val, P.property, rfl⟩⟩)
    ⟨fun P Q h ↦
      Subtype.ext (C.injOn_symplecticVec_stabilizer P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩

/-- The cardinality of `C.stabilizer` equals `2 ^ Module.finrank (ZMod 2) C.symplecticSubspace`. -/
theorem natCard_stabilizer (C : StabilizerCode ι) :
    Nat.card C.stabilizer = 2 ^ Module.finrank (ZMod 2) C.symplecticSubspace := by
  rw [Nat.card_congr C.stabilizerEquivSymplecticSubspace,
    Nat.card_congr (Module.finBasis (ZMod 2) C.symplecticSubspace).equivFun.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Number of logical qubits `k = |ι| - finrank (ZMod 2) C.symplecticSubspace`. -/
def numLogicalQubits (C : StabilizerCode ι) : ℕ :=
  Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace

theorem numLogicalQubits_def (C : StabilizerCode ι) :
    C.numLogicalQubits = Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace := by rfl

/-- `C.symplecticSubspace` is isotropic for `PauliOp.symplecticBilin`. -/
theorem symplecticSubspace_le_orthogonal (C : StabilizerCode ι) :
    C.symplecticSubspace ≤ PauliOp.symplecticBilin.orthogonal C.symplecticSubspace := by
  rintro v ⟨Q, hQ, rfl⟩ u ⟨P, hP, rfl⟩
  rw [PauliOp.symplecticBilin_apply, ← PauliOp.commute_iff_symplecticInner_eq_zero]
  exact C.comm_stabilizer hP hQ

/-- The binary rank of `C.symplecticSubspace` never exceeds the number of physical qubits `|ι|`. -/
theorem finrank_symplecticSubspace_le_card (C : StabilizerCode ι) :
    Module.finrank (ZMod 2) C.symplecticSubspace ≤ Fintype.card ι := by
  have hle := Submodule.finrank_mono C.symplecticSubspace_le_orthogonal
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin] at hle
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  rw [hV] at hle; omega

/-- **Stabilizer Code Dimension Theorem**: the Hilbert-space dimension of `C.codeSubspace` over `ℂ`
equals `2 ^ C.numLogicalQubits`. -/
theorem finrank_codeSubspace (C : StabilizerCode ι) :
    Module.finrank ℂ C.codeSubspace = 2 ^ C.numLogicalQubits := by
  let _ : Fintype C.stabilizer := Fintype.ofFinite C.stabilizer
  let projMat : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
    ((Fintype.card C.stabilizer : ℂ)⁻¹) • ∑ P : C.stabilizer, P.val.toMatrix
  let projLin : QubitHilbert ι →ₗ[ℂ] QubitHilbert ι := Matrix.toEuclideanLin projMat
  have hlin : projLin = ((Fintype.card C.stabilizer : ℂ)⁻¹) • ∑ P : C.stabilizer, P.val.toLin := by
    simp [projLin, projMat, map_smul, map_sum, PauliOp.toLin]
  have hcard_eq : Fintype.card C.stabilizer = 2 ^ Module.finrank (ZMod 2) C.symplecticSubspace := by
    rw [← Nat.card_eq_fintype_card, C.natCard_stabilizer]
  have hisProj : LinearMap.IsProj C.codeSubspace projLin := by
    refine ⟨fun φ Q hQ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨Q, hQ⟩ : C.stabilizer)) _ _ fun P ↦ ?_
      simp [PauliOp.toLin_mul]
    · rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply]
      have hsum : (∑ P : C.stabilizer, P.val.toLin ψ) = (Fintype.card C.stabilizer : ℂ) • ψ := by
        rw [Finset.sum_congr rfl fun P _ ↦ hψ P.val P.property, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
      rw [hsum, inv_smul_smul₀]
      rw [Nat.cast_ne_zero, hcard_eq]; exact pow_ne_zero _ (by decide)
  have htr1 : LinearMap.trace ℂ (QubitHilbert ι) projLin = (Module.finrank ℂ C.codeSubspace : ℂ) :=
    hisProj.trace
  let b := (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
  have htr2 : LinearMap.trace ℂ (QubitHilbert ι) projLin = projMat.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp [projLin, b, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have htr3 : projMat.trace = (2 ^ C.numLogicalQubits : ℂ) := by
    rw [ Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hsingle : (∑ P : C.stabilizer, P.val.toMatrix.trace) = (1 : PauliOp ι).toMatrix.trace := by
      refine Finset.sum_eq_single (1 : C.stabilizer) (fun P _ hne ↦ ?_)
        (fun h ↦ (h (mem_univ _)).elim)
      rw [PauliOp.trace_toMatrix, ite_eq_right_iff]
      rintro ⟨hx, hz⟩
      have h0 : P.val.symplecticVec = 0 := by ext q <;> simp [hx, hz]
      exact (hne (Subtype.ext (C.eq_one_of_symplecticVec_eq_zero P.property h0))).elim
    rw [hsingle, PauliOp.trace_toMatrix]
    simp only [PauliOp.xVec_one, PauliOp.zVec_one, and_self, ↓reduceIte, PauliOp.phase_one,
      ZMod.val_zero, pow_zero, one_mul, hcard_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hle := C.finrank_symplecticSubspace_le_card
    have hsplit : Fintype.card ι =
        Module.finrank (ZMod 2) C.symplecticSubspace + C.numLogicalQubits := by
      rw [numLogicalQubits]; omega
    rw [hsplit, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  have heq : ((Module.finrank ℂ C.codeSubspace : ℕ) : ℂ) = ((2 ^ C.numLogicalQubits : ℕ) : ℂ) := by
    simpa using htr1.symm.trans (htr2.trans htr3)
  exact Nat.cast_injective heq

/-- Centralizer subgroup `C_{PauliOp ι}(C.stabilizer)` of logical and stabilizer Pauli operators. -/
def centralizer (C : StabilizerCode ι) : Subgroup (PauliOp ι) :=
  Subgroup.centralizer (C.stabilizer : Set (PauliOp ι))

theorem centralizer_def (C : StabilizerCode ι) :
    C.centralizer = Subgroup.centralizer (C.stabilizer : Set (PauliOp ι)) := by rfl

theorem stabilizer_le_centralizer (C : StabilizerCode ι) : C.stabilizer ≤ C.centralizer := by
  intro P hP; rw [centralizer, Subgroup.mem_centralizer_iff]
  intro Q hQ; exact (C.comm_stabilizer hQ hP).eq

/-- `L ∈ C.centralizer` iff `L.symplecticVec` is symplectically orthogonal to
`C.symplecticSubspace`. -/
theorem mem_centralizer_iff_symplecticInner {C : StabilizerCode ι} {L : PauliOp ι} :
    L ∈ C.centralizer ↔
      ∀ v ∈ C.symplecticSubspace, PauliOp.symplecticInner v L.symplecticVec = 0 := by
  rw [centralizer, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨P, hP, rfl⟩
    exact (PauliOp.commute_iff_symplecticInner_eq_zero P L).mp (h P hP)
  · intro h P hP
    exact (PauliOp.commute_iff_symplecticInner_eq_zero P L).mpr (h P.symplecticVec ⟨P, hP, rfl⟩)

theorem mem_centralizer_iff_mem_orthogonal {C : StabilizerCode ι} {L : PauliOp ι} :
    L ∈ C.centralizer ↔
      L.symplecticVec ∈ PauliOp.symplecticBilin.orthogonal C.symplecticSubspace :=
  mem_centralizer_iff_symplecticInner

/-- `L` is a nontrivial logical Pauli operator if it centralizes `C.stabilizer` and its symplectic
vector lies outside `C.symplecticSubspace`. -/
def IsNontrivialLogical (C : StabilizerCode ι) (L : PauliOp ι) : Prop :=
  L ∈ C.centralizer ∧ L.symplecticVec ∉ C.symplecticSubspace

theorem isNontrivialLogical_def (C : StabilizerCode ι) (L : PauliOp ι) :
    C.IsNontrivialLogical L ↔
      L ∈ C.centralizer ∧ L.symplecticVec ∉ C.symplecticSubspace := by exact Iff.rfl

/-- Phase-coset characterization of `IsNontrivialLogical`: `L ∈ C.centralizer` and no scalar phase
multiple `(i^α I) * L` lies in `C.stabilizer`. -/
theorem isNontrivialLogical_iff_forall_phase {C : StabilizerCode ι} {L : PauliOp ι} :
    C.IsNontrivialLogical L ↔
      L ∈ C.centralizer ∧ ∀ α : ZMod 4, PauliOp.mk α 0 0 * L ∉ C.stabilizer := by
  refine and_congr_right fun _ ↦ ⟨fun hnot α hmem ↦ hnot ⟨_, hmem, by ext q <;> simp⟩,
    fun hall ⟨P, hP, hsymp⟩ ↦ hall (P.phase - L.phase) ?_⟩
  have hx : L.xVec = P.xVec := funext fun q ↦ (congrArg Prod.fst (congrFun hsymp q)).symm
  have hz : L.zVec = P.zVec := funext fun q ↦ (congrArg Prod.snd (congrFun hsymp q)).symm
  exact (show PauliOp.mk (P.phase - L.phase) 0 0 * L = P by ext <;> simp [hx, hz]).symm ▸ hP

/-- Nontrivial logical Pauli operators exist if and only if `0 < C.numLogicalQubits`. -/
theorem exists_isNontrivialLogical_iff (C : StabilizerCode ι) :
    (∃ L, C.IsNontrivialLogical L) ↔ 0 < C.numLogicalQubits := by
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  have horth :
      Module.finrank (ZMod 2) (PauliOp.symplecticBilin.orthogonal C.symplecticSubspace) =
        2 * Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace := by
    rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
  have hle_iso := C.symplecticSubspace_le_orthogonal
  have hle_card := C.finrank_symplecticSubspace_le_card
  constructor
  · rintro ⟨L, hLc, hLs⟩
    have hmem := mem_centralizer_iff_mem_orthogonal.mp hLc
    have hlt_rk : Module.finrank (ZMod 2) C.symplecticSubspace <
        Module.finrank (ZMod 2) (PauliOp.symplecticBilin.orthogonal C.symplecticSubspace) :=
      lt_of_le_of_ne (Submodule.finrank_mono hle_iso) fun h ↦
        hLs ((Submodule.eq_of_le_of_finrank_eq hle_iso h) ▸ hmem)
    rw [horth] at hlt_rk; rw [numLogicalQubits]; omega
  · intro hk; rw [numLogicalQubits] at hk
    have hlt_rk : Module.finrank (ZMod 2) C.symplecticSubspace <
        Module.finrank (ZMod 2) (PauliOp.symplecticBilin.orthogonal C.symplecticSubspace) := by
      rw [horth]; omega
    have hnot_le :
        ¬ PauliOp.symplecticBilin.orthogonal C.symplecticSubspace ≤ C.symplecticSubspace :=
      fun h ↦ (not_le_of_gt hlt_rk) (Submodule.finrank_mono h)
    obtain ⟨w, hw_orth, hw_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
    let L : PauliOp ι := ⟨0, fun q ↦ (w q).1, fun q ↦ (w q).2⟩
    have hsymp : L.symplecticVec = w := by ext q <;> rfl
    exact ⟨L, mem_centralizer_iff_mem_orthogonal.mpr (hsymp ▸ hw_orth), hsymp ▸ hw_not⟩

/-- Extended minimum distance valued in `ℕ∞` (`⊤` when `numLogicalQubits = 0`). -/
def minDistENat (C : StabilizerCode ι) : ℕ∞ :=
  ⨅ (L : PauliOp ι) (_ : C.IsNontrivialLogical L), (L.weight : ℕ∞)

theorem minDistENat_def (C : StabilizerCode ι) :
    C.minDistENat = ⨅ (L : PauliOp ι) (_ : C.IsNontrivialLogical L), (L.weight : ℕ∞) := by rfl

/-- Natural-valued minimum distance (`sInf` of nontrivial logical Pauli weights). -/
def minDist (C : StabilizerCode ι) : ℕ :=
  sInf {w : ℕ | ∃ L, C.IsNontrivialLogical L ∧ L.weight = w}

theorem minDist_def (C : StabilizerCode ι) :
    C.minDist = sInf {w : ℕ | ∃ L, C.IsNontrivialLogical L ∧ L.weight = w} := by rfl

/-- `C.minDistENat = ⊤` if and only if `C.numLogicalQubits = 0`. -/
@[simp] theorem minDistENat_eq_top_iff (C : StabilizerCode ι) :
    C.minDistENat = ⊤ ↔ C.numLogicalQubits = 0 := by
  rw [minDistENat, iInf_eq_top]
  have h : (∀ L : PauliOp ι, (⨅ (_ : C.IsNontrivialLogical L), (L.weight : ℕ∞)) = ⊤) ↔
      ¬ ∃ L, C.IsNontrivialLogical L := by simp [iInf_eq_top]
  rw [h, C.exists_isNontrivialLogical_iff]; omega

/-- Every nontrivial logical Pauli operator has weight at least `C.minDist`. -/
theorem minDist_le_weight {C : StabilizerCode ι} {L : PauliOp ι}
    (hL : C.IsNontrivialLogical L) : C.minDist ≤ L.weight := Nat.sInf_le ⟨L, hL, rfl⟩

/-- When `0 < C.numLogicalQubits`, a nontrivial logical operator attains `C.minDist`. -/
theorem exists_isNontrivialLogical_weight_eq_minDist {C : StabilizerCode ι}
    (hk : 0 < C.numLogicalQubits) : ∃ L, C.IsNontrivialLogical L ∧ L.weight = C.minDist := by
  obtain ⟨L₀, hL₀⟩ := C.exists_isNontrivialLogical_iff.mpr hk
  exact Nat.sInf_mem (s := {w : ℕ | ∃ L, C.IsNontrivialLogical L ∧ L.weight = w})
    ⟨L₀.weight, L₀, hL₀, rfl⟩

/-- When `0 < C.numLogicalQubits`, `C.minDist` is strictly positive. -/
theorem minDist_pos {C : StabilizerCode ι} (hk : 0 < C.numLogicalQubits) : 0 < C.minDist := by
  obtain ⟨L, hL, hwt⟩ := C.exists_isNontrivialLogical_weight_eq_minDist hk
  rw [← hwt, Nat.pos_iff_ne_zero]; intro h0
  rw [PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero] at h0
  exact hL.2 (h0 ▸ C.symplecticSubspace.zero_mem)

/-- Lower-bound characterization of `C.minDist` when `0 < C.numLogicalQubits`. -/
theorem le_minDist_iff {C : StabilizerCode ι} (hk : 0 < C.numLogicalQubits) {d : ℕ} :
    d ≤ C.minDist ↔ ∀ L, C.IsNontrivialLogical L → d ≤ L.weight := by
  refine ⟨fun hd L hL ↦ hd.trans (C.minDist_le_weight hL), fun hall ↦ ?_⟩
  obtain ⟨L, hL, hwt⟩ := C.exists_isNontrivialLogical_weight_eq_minDist hk
  exact hwt ▸ hall L hL

/-- When `0 < C.numLogicalQubits`, `C.minDistENat` equals `(C.minDist : ℕ∞)`. -/
theorem minDistENat_eq_coe_minDist {C : StabilizerCode ι} (hk : 0 < C.numLogicalQubits) :
    C.minDistENat = (C.minDist : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun L hL ↦ Nat.cast_le.mpr (C.minDist_le_weight hL))
  obtain ⟨L, hL, hwt⟩ := C.exists_isNontrivialLogical_weight_eq_minDist hk
  exact (iInf₂_le L hL).trans (by rw [hwt])


/-- A region `M : Finset ι` is correctable (cleanable) if no nontrivial logical Pauli operator has
support contained in `M`. -/
def IsCorrectable (C : StabilizerCode ι) (M : Finset ι) : Prop :=
  ¬ ∃ L, C.IsNontrivialLogical L ∧ L.support ⊆ M

theorem isCorrectable_def (C : StabilizerCode ι) (M : Finset ι) :
    C.IsCorrectable M ↔ ¬ ∃ L, C.IsNontrivialLogical L ∧ L.support ⊆ M := by exact Iff.rfl

@[simp, grind =] theorem isCorrectable_iff {C : StabilizerCode ι} {M : Finset ι} :
    C.IsCorrectable M ↔ ∀ L, C.IsNontrivialLogical L → ¬ L.support ⊆ M := by simp [IsCorrectable]

/-- When `0 < C.numLogicalQubits`, any region of cardinality `< C.minDist` is correctable. -/
theorem isCorrectable_of_card_lt_minDist {C : StabilizerCode ι} (hk : 0 < C.numLogicalQubits)
    {M : Finset ι} (hM : M.card < C.minDist) : C.IsCorrectable M := by
  rw [isCorrectable_iff]; intro L hL hsub
  have hle : M.card + 1 ≤ L.weight := (C.le_minDist_iff hk).mp hM L hL
  have hcard : L.weight ≤ M.card := Finset.card_le_card hsub
  omega

end StabilizerCode

end InformationTheory.Coding
