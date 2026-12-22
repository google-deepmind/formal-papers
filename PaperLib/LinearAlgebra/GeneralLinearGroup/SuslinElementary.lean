module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.RelativeElementary
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Group

/-!
# Suslin's Elementary Transvection Lemma

This module constructs orthogonal rank-one transvections `unimodularOrthUnit d w hdw` and proves
Suslin's elementary transvection lemma (both left-sided and right-sided, absolute and relative to
an ideal `I`) under standard Lean axioms.

Given `d, w : n → R` with `w ⬝ᵥ d = 0`, the matrix `1 + Matrix.vecMulVec d w` lies in `GL n R`
with inverse `1 - Matrix.vecMulVec d w` and determinant `1` (over a commutative ring `R`). When
`c ⬝ᵥ d = 1` for some `c : n → R` and `3 ≤ Fintype.card n`, Suslin's antisymmetric two-index
decomposition expresses `w` as a sum of `2`-sparse vectors orthogonal to `d` and factors
`unimodularOrthUnit d w hdw` inside `relElementarySubgroup n R I` whenever every entry of `w`
lies in `I` (and in particular inside `TauCeti.elementarySubgroup n R`). In rank `1`, `w = 0` and
the unit is `1`. Matrix transposition yields the companion right-sided factorization when
`c ⬝ᵥ u = 0`.

## Main declarations

* `Matrix.GeneralLinearGroup.one_add_vecMulVec_mul_one_sub`,
  `Matrix.GeneralLinearGroup.one_sub_vecMulVec_mul_one_add`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_def`,
  `Matrix.GeneralLinearGroup.coe_unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.coe_inv_unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_zero`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_inv`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_add`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_add_left`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_comm_same_left`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_smul_single_smul_single`,
  `Matrix.GeneralLinearGroup.commutatorElement_unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.map_unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.det_unimodularOrthUnit`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_transpose`.
* `Matrix.GeneralLinearGroup.eq_zero_of_dotProduct_eq_zero_of_card_eq_one`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_eq_one_of_card_eq_one`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_mem_relElementarySubgroup_of_card_eq_one`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_mem_elementarySubgroup_of_card_eq_one`.
* `Matrix.GeneralLinearGroup.unimodularOrthUnit_mem_relElementarySubgroup`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_mem_elementarySubgroup`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_right_mem_relElementarySubgroup`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_right_mem_elementarySubgroup`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_int_finThree_mem_elementarySubgroup`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_int_finThree_ne_one`,
  `Matrix.GeneralLinearGroup.unimodularOrthUnit_int_finThree_mem_relElementarySubgroup`.

## References

* Ruddarraju Amrutha, Pratyusha Chattopadhyay, *Equality of elementary symplectic group and
  symplectic group*, arXiv:2412.10696 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.GeneralLinearGroup

open TauCeti

open scoped commutatorElement

/-! ## 1. Rank-one orthogonal transvection units -/

section Ring

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [Ring R]

/-- Right inverse identity for `1 + Matrix.vecMulVec d w` when `w ⬝ᵥ d = 0`. -/
theorem one_add_vecMulVec_mul_one_sub {d w : n → R} (hdw : w ⬝ᵥ d = 0) :
    (1 + Matrix.vecMulVec d w) * (1 - Matrix.vecMulVec d w) = 1 := by
  simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hdw,
    zero_smul, Matrix.vecMulVec_zero]
  abel

/-- Left inverse identity for `1 + Matrix.vecMulVec d w` when `w ⬝ᵥ d = 0`. -/
theorem one_sub_vecMulVec_mul_one_add {d w : n → R} (hdw : w ⬝ᵥ d = 0) :
    (1 - Matrix.vecMulVec d w) * (1 + Matrix.vecMulVec d w) = 1 := by
  simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hdw,
    zero_smul, Matrix.vecMulVec_zero]
  abel

/-- The rank-one unipotent element `1 + Matrix.vecMulVec d w` in `GL n R` when `w ⬝ᵥ d = 0`,
with inverse `1 - Matrix.vecMulVec d w`. -/
def unimodularOrthUnit (d w : n → R) (hdw : w ⬝ᵥ d = 0) : GL n R where
  val := 1 + Matrix.vecMulVec d w
  inv := 1 - Matrix.vecMulVec d w
  val_inv := one_add_vecMulVec_mul_one_sub hdw
  inv_val := one_sub_vecMulVec_mul_one_add hdw

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.unimodularOrthUnit`. -/
theorem unimodularOrthUnit_def (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    unimodularOrthUnit d w hdw =
      { val := 1 + Matrix.vecMulVec d w
        inv := 1 - Matrix.vecMulVec d w
        val_inv := one_add_vecMulVec_mul_one_sub hdw
        inv_val := one_sub_vecMulVec_mul_one_add hdw } := by
  rfl

/-- The matrix underlying `Matrix.GeneralLinearGroup.unimodularOrthUnit d w hdw` is
`1 + Matrix.vecMulVec d w`. -/
@[simp, grind =]
theorem coe_unimodularOrthUnit (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    (unimodularOrthUnit d w hdw : Matrix n n R) = 1 + Matrix.vecMulVec d w := by
  rfl

/-- The matrix underlying the inverse of `Matrix.GeneralLinearGroup.unimodularOrthUnit d w hdw` is
`1 - Matrix.vecMulVec d w`. -/
theorem coe_inv_unimodularOrthUnit (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    (↑(unimodularOrthUnit d w hdw)⁻¹ : Matrix n n R) = 1 - Matrix.vecMulVec d w := by
  rfl

/-- Evaluating `Matrix.GeneralLinearGroup.unimodularOrthUnit` at `w = 0` yields `1`. -/
@[simp]
theorem unimodularOrthUnit_zero (d : n → R) (h : (0 : n → R) ⬝ᵥ d = 0) :
    unimodularOrthUnit d 0 h = 1 := by
  ext : 1
  simp

/-- The inverse of `Matrix.GeneralLinearGroup.unimodularOrthUnit d w hdw` negates `w`. -/
@[simp]
theorem unimodularOrthUnit_inv (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    (unimodularOrthUnit d w hdw)⁻¹ =
      unimodularOrthUnit d (-w) (by rw [neg_dotProduct, hdw, neg_zero]) := by
  ext : 1
  simp [coe_inv_unimodularOrthUnit, sub_eq_add_neg]

/-- Additivity of `Matrix.GeneralLinearGroup.unimodularOrthUnit` in the second vector when both
vectors are orthogonal to `d`. -/
theorem unimodularOrthUnit_add {d w₁ w₂ : n → R} (hw₁ : w₁ ⬝ᵥ d = 0) (hw₂ : w₂ ⬝ᵥ d = 0) :
    unimodularOrthUnit d (w₁ + w₂) (by rw [add_dotProduct, hw₁, hw₂, add_zero]) =
      unimodularOrthUnit d w₁ hw₁ * unimodularOrthUnit d w₂ hw₂ := by
  ext : 1
  simp only [Units.val_mul, coe_unimodularOrthUnit, Matrix.vecMulVec_add, add_mul, mul_add,
    one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hw₁, zero_smul, Matrix.vecMulVec_zero]
  abel

/-- Additivity of `Matrix.GeneralLinearGroup.unimodularOrthUnit` in the first vector when `w` is
orthogonal to both summands. -/
theorem unimodularOrthUnit_add_left {d₁ d₂ w : n → R} (h₁ : w ⬝ᵥ d₁ = 0) (h₂ : w ⬝ᵥ d₂ = 0) :
    unimodularOrthUnit (d₁ + d₂) w (by rw [dotProduct_add, h₁, h₂, add_zero]) =
      unimodularOrthUnit d₁ w h₁ * unimodularOrthUnit d₂ w h₂ := by
  ext : 1
  simp only [Units.val_mul, coe_unimodularOrthUnit, Matrix.add_vecMulVec, add_mul, mul_add,
    one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, h₂, zero_smul, Matrix.vecMulVec_zero]
  abel

/-- Two `unimodularOrthUnit` elements sharing the first vector commute. -/
theorem unimodularOrthUnit_comm_same_left {d w₁ w₂ : n → R}
    (hw₁ : w₁ ⬝ᵥ d = 0) (hw₂ : w₂ ⬝ᵥ d = 0) :
    Commute (unimodularOrthUnit d w₁ hw₁) (unimodularOrthUnit d w₂ hw₂) := by
  change unimodularOrthUnit d w₁ hw₁ * unimodularOrthUnit d w₂ hw₂ =
    unimodularOrthUnit d w₂ hw₂ * unimodularOrthUnit d w₁ hw₁
  rw [← unimodularOrthUnit_add hw₁ hw₂, ← unimodularOrthUnit_add hw₂ hw₁]
  congr 1
  exact add_comm w₁ w₂

/-- Evaluating `Matrix.GeneralLinearGroup.unimodularOrthUnit` on scaled coordinate basis vectors
gives an elementary transvection `TauCeti.transvectionUnit`. -/
theorem unimodularOrthUnit_smul_single_smul_single {i j : n} (hij : i ≠ j) (a b : R) :
    unimodularOrthUnit (a • (Pi.single i 1 : n → R)) (b • (Pi.single j 1 : n → R))
      (by simp [dotProduct, Pi.single_apply, hij]) = transvectionUnit hij (a * b) := by
  ext p q
  rw [coe_unimodularOrthUnit, TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.single_apply]
  by_cases hpi : p = i <;> by_cases hqj : q = j
  · simp [hpi, hqj]
  · simp [hpi, hqj, Ne.symm hqj]
  · simp [hpi, Ne.symm hpi, hqj]
  · simp [hpi, Ne.symm hpi, hqj, Ne.symm hqj]

/-- Rank-one Chevalley commutator identity: `[1 + u ⊗ v, 1 + v ⊗ w] = 1 + u ⊗ w` whenever
`v ⬝ᵥ u = 0`, `w ⬝ᵥ u = 0`, `w ⬝ᵥ v = 0`, and `v ⬝ᵥ v = 1`. -/
theorem commutatorElement_unimodularOrthUnit {u v w : n → R} (hvu : v ⬝ᵥ u = 0)
    (hwu : w ⬝ᵥ u = 0) (hwv : w ⬝ᵥ v = 0) (hvv : v ⬝ᵥ v = 1) :
    ⁅unimodularOrthUnit u v hvu, unimodularOrthUnit v w hwv⁆ =
      unimodularOrthUnit u w hwu := by
  ext : 1
  simp only [commutatorElement_def, Units.val_mul, coe_unimodularOrthUnit,
    coe_inv_unimodularOrthUnit]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    Matrix.vecMulVec_mul_vecMulVec, hvu, hwu, hwv, hvv, zero_smul, one_smul,
    Matrix.vecMulVec_zero, zero_mul]
  abel

end Ring

/-! ## 2. Commutative ring functoriality, determinant, and transpose -/

section CommRing

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- Entrywise application of a ring homomorphism `f : R →+* S` commutes with
`Matrix.GeneralLinearGroup.unimodularOrthUnit`. -/
theorem map_unimodularOrthUnit {S : Type*} [CommRing S] (f : R →+* S) (d w : n → R)
    (hdw : w ⬝ᵥ d = 0) :
    map f (unimodularOrthUnit d w hdw) =
      unimodularOrthUnit (f ∘ d) (f ∘ w)
        (by
          rw [← map_zero f, ← hdw]
          simp [dotProduct, map_sum, map_mul]) := by
  ext i j
  simp [coe_unimodularOrthUnit, Matrix.vecMulVec_apply, Matrix.one_apply, apply_ite f]

/-- Over a commutative ring, `Matrix.GeneralLinearGroup.unimodularOrthUnit` has determinant `1`. -/
@[simp]
theorem det_unimodularOrthUnit (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    det (unimodularOrthUnit d w hdw) = 1 :=
  Units.ext (by
    rw [val_det_apply, Units.val_one, coe_unimodularOrthUnit, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, hdw, add_zero])

/-- Matrix transposition swaps the two vector arguments of
`Matrix.GeneralLinearGroup.unimodularOrthUnit`. -/
theorem unimodularOrthUnit_transpose (d w : n → R) (hdw : w ⬝ᵥ d = 0) :
    (transposeMulEquiv n (unimodularOrthUnit d w hdw)).unop =
      unimodularOrthUnit w d (dotProduct_comm w d ▸ hdw) :=
  Units.ext (by
    rw [coe_unop_transposeMulEquiv, coe_unimodularOrthUnit, coe_unimodularOrthUnit,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_vecMulVec])

/-! ## 3. Rank-one triviality and Suslin's elementary transvection lemma -/

omit [DecidableEq n] in
/-- In rank `1`, if `c ⬝ᵥ d = 1` and `w ⬝ᵥ d = 0`, then `w = 0`. -/
theorem eq_zero_of_dotProduct_eq_zero_of_card_eq_one (hn : Fintype.card n = 1)
    {c d w : n → R} (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    w = 0 := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  have hc : c i₀ * d i₀ = 1 := by simpa [dotProduct, Fintype.sum_subsingleton _ i₀] using hcd
  have hw : w i₀ * d i₀ = 0 := by simpa [dotProduct, Fintype.sum_subsingleton _ i₀] using hdw
  funext i
  rw [Subsingleton.elim i i₀]
  calc
    w i₀ = w i₀ * (c i₀ * d i₀) := by rw [hc, mul_one]
    _ = (w i₀ * d i₀) * c i₀ := by ring
    _ = 0 := by rw [hw, zero_mul]

/-- In rank `1`, every `Matrix.GeneralLinearGroup.unimodularOrthUnit` attached to a unimodular
vector `d` is `1`. -/
theorem unimodularOrthUnit_eq_one_of_card_eq_one (hn : Fintype.card n = 1)
    {c d w : n → R} (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    unimodularOrthUnit d w hdw = 1 := by
  have hw0 : w = 0 := eq_zero_of_dotProduct_eq_zero_of_card_eq_one hn hcd hdw
  subst hw0
  exact unimodularOrthUnit_zero d hdw

/-- In rank `1`, every `Matrix.GeneralLinearGroup.unimodularOrthUnit` attached to a unimodular
vector `d` lies in `Matrix.GeneralLinearGroup.relElementarySubgroup n R I`. -/
theorem unimodularOrthUnit_mem_relElementarySubgroup_of_card_eq_one {I : Ideal R}
    (hn : Fintype.card n = 1) {c d w : n → R} (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    unimodularOrthUnit d w hdw ∈ relElementarySubgroup n R I := by
  rw [unimodularOrthUnit_eq_one_of_card_eq_one hn hcd hdw]; exact one_mem _

/-- In rank `1`, every `Matrix.GeneralLinearGroup.unimodularOrthUnit` attached to a unimodular
vector `d` lies in `TauCeti.elementarySubgroup n R`. -/
theorem unimodularOrthUnit_mem_elementarySubgroup_of_card_eq_one (hn : Fintype.card n = 1)
    {c d w : n → R} (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    unimodularOrthUnit d w hdw ∈ elementarySubgroup n R := by
  rw [unimodularOrthUnit_eq_one_of_card_eq_one hn hcd hdw]; exact one_mem _

private theorem unimodularOrthUnit_congr {d₁ d₂ w₁ w₂ : n → R} (hd : d₁ = d₂) (hw : w₁ = w₂)
    (h₁ : w₁ ⬝ᵥ d₁ = 0) (h₂ : w₂ ⬝ᵥ d₂ = 0) :
    unimodularOrthUnit d₁ w₁ h₁ = unimodularOrthUnit d₂ w₂ h₂ := by
  subst hd hw; rfl

private theorem unimodularOrthUnit_sum_mem {ι : Type*} (H : Subgroup (GL n R)) (d : n → R)
    (s : Finset ι) (u : ι → n → R) (hu : ∀ a ∈ s, u a ⬝ᵥ d = 0)
    (hsum : (∑ a ∈ s, u a) ⬝ᵥ d = 0)
    (hmem : ∀ a ∈ s, ∀ h : u a ⬝ᵥ d = 0, unimodularOrthUnit d (u a) h ∈ H) :
    unimodularOrthUnit d (∑ a ∈ s, u a) hsum ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty] at hsum ⊢
      rw [unimodularOrthUnit_zero]; exact one_mem _
  | @insert a s ha ih =>
      have hu_a : u a ⬝ᵥ d = 0 := hu a (Finset.mem_insert_self a s)
      have hu_s : ∀ b ∈ s, u b ⬝ᵥ d = 0 := fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)
      have hsum_s : (∑ b ∈ s, u b) ⬝ᵥ d = 0 := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun b hb ↦ hu_s b hb
      rw [unimodularOrthUnit_congr rfl (Finset.sum_insert ha) hsum
          (by rw [add_dotProduct, hu_a, hsum_s, add_zero]),
        unimodularOrthUnit_add hu_a hsum_s]
      exact mul_mem (hmem a (Finset.mem_insert_self a s) hu_a)
        (ih hu_s hsum_s fun b hb h ↦ hmem b (Finset.mem_insert_of_mem hb) h)

private theorem unimodularOrthUnit_left_sum_mem {ι : Type*} (H : Subgroup (GL n R))
    (w : n → R) (s : Finset ι) (d : ι → n → R) (hd : ∀ a ∈ s, w ⬝ᵥ d a = 0)
    (hsum : w ⬝ᵥ (∑ a ∈ s, d a) = 0)
    (hmem : ∀ a ∈ s, ∀ h : w ⬝ᵥ d a = 0, unimodularOrthUnit (d a) w h ∈ H) :
    unimodularOrthUnit (∑ a ∈ s, d a) w hsum ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty] at hsum ⊢
      have h1 : unimodularOrthUnit (0 : n → R) w hsum = 1 := by
        ext : 1; simp [Matrix.zero_vecMulVec]
      rw [h1]; exact one_mem _
  | @insert a s ha ih =>
      have hd_a : w ⬝ᵥ d a = 0 := hd a (Finset.mem_insert_self a s)
      have hd_s : ∀ b ∈ s, w ⬝ᵥ d b = 0 := fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)
      have hsum_s : w ⬝ᵥ (∑ b ∈ s, d b) = 0 := by
        simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun b hb ↦ hd_s b hb
      rw [unimodularOrthUnit_congr (Finset.sum_insert ha) rfl hsum
          (by rw [dotProduct_add, hd_a, hsum_s, add_zero]),
        unimodularOrthUnit_add_left hd_a hsum_s]
      exact mul_mem (hmem a (Finset.mem_insert_self a s) hd_a)
        (ih hd_s hsum_s fun b hb h ↦ hmem b (Finset.mem_insert_of_mem hb) h)

private theorem pair_dotProduct_eq (d : n → R) {i j : n} (r : R) (v : n → R) :
    (r • (d i • (Pi.single j 1 : n → R) - d j • (Pi.single i 1 : n → R))) ⬝ᵥ v =
      r * (d i * v j - d j * v i) := by
  simp [dotProduct, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  ring

private theorem unimodularOrthUnit_pair_mem_relElementarySubgroup {I : Ideal R}
    (hn : 3 ≤ Fintype.card n) (d : n → R) {i j : n} (hij : i ≠ j) {r : R} (hr : r ∈ I)
    (hsd : (r • (d i • (Pi.single j 1 : n → R) - d j • (Pi.single i 1 : n → R))) ⬝ᵥ d = 0) :
    unimodularOrthUnit d
        (r • (d i • (Pi.single j 1 : n → R) - d j • (Pi.single i 1 : n → R))) hsd ∈
      relElementarySubgroup n R I := by
  let s : n → R := r • (d i • (Pi.single j 1 : n → R) - d j • (Pi.single i 1 : n → R))
  let s₁ : n → R := (r * d i) • (Pi.single j 1 : n → R)
  let s₂ : n → R := (-(r * d j)) • (Pi.single i 1 : n → R)
  have hs_eq : s = s₁ + s₂ := by
    funext m
    simp only [s, s₁, s₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  let d_head : n → R := d i • (Pi.single i 1 : n → R) + d j • (Pi.single j 1 : n → R)
  let d_rem : n → R := d - d_head
  have hsd_head : s ⬝ᵥ d_head = 0 := by
    rw [pair_dotProduct_eq]
    have hhi : d_head i = d i := by simp [d_head, hij]
    have hhj : d_head j = d j := by simp [d_head, hij.symm]
    rw [hhi, hhj]; ring
  have hsd_rem : s ⬝ᵥ d_rem = 0 := by
    change s ⬝ᵥ (d - d_head) = 0
    rw [dotProduct_sub, hsd, hsd_head, sub_zero]
  have hd_split : d = d_rem + d_head := by simp [d_rem]
  rw [unimodularOrthUnit_congr hd_split rfl hsd (by rw [← hd_split]; exact hsd),
    unimodularOrthUnit_add_left hsd_rem hsd_head]
  refine mul_mem ?_ ?_
  · let T : Finset n := Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j
    have hd_rem_sum : d_rem = ∑ k ∈ T, d k • (Pi.single k 1 : n → R) := by
      funext m
      rw [Finset.sum_apply]
      have hterm : ∀ k ∈ T, (d k • (Pi.single k 1 : n → R)) m = if m = k then d m else 0 := by
        intro k _; by_cases hmk : m = k <;> simp [hmk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, d_rem, d_head,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hij, hij.symm]
    have hsum_orth : s ⬝ᵥ (∑ k ∈ T, d k • (Pi.single k 1 : n → R)) = 0 := by
      rw [← hd_rem_sum]; exact hsd_rem
    rw [unimodularOrthUnit_congr hd_rem_sum rfl hsd_rem hsum_orth]
    refine unimodularOrthUnit_left_sum_mem (relElementarySubgroup n R I) s T
      (fun k ↦ d k • (Pi.single k 1 : n → R)) ?_ hsum_orth ?_
    · intro k hk
      obtain ⟨hki, hkj⟩ := (Finset.mem_filter.mp hk).2
      rw [pair_dotProduct_eq]; simp [hki.symm, hkj.symm]
    · intro k hk hsk
      obtain ⟨hki, hkj⟩ := (Finset.mem_filter.mp hk).2
      have hs₁_orth : s₁ ⬝ᵥ (d k • (Pi.single k 1 : n → R)) = 0 := by
        simp [s₁, dotProduct, Pi.single_apply, hkj]
      have hs₂_orth : s₂ ⬝ᵥ (d k • (Pi.single k 1 : n → R)) = 0 := by
        simp [s₂, dotProduct, Pi.single_apply, hki]
      rw [unimodularOrthUnit_congr rfl hs_eq hsk (by rw [← hs_eq]; exact hsk),
        unimodularOrthUnit_add hs₁_orth hs₂_orth]
      refine mul_mem ?_ ?_
      · rw [unimodularOrthUnit_smul_single_smul_single hkj]
        exact transvectionUnit_mem_relElementarySubgroup hkj
          (I.mul_mem_left (d k) (I.mul_mem_right (d i) hr))
      · rw [unimodularOrthUnit_smul_single_smul_single hki]
        exact transvectionUnit_mem_relElementarySubgroup hki
          (I.mul_mem_left (d k) (I.neg_mem (I.mul_mem_right (d j) hr)))
  · have h_lt_card : ({i, j} : Finset n).card < (Finset.univ : Finset n).card := by
      have hle : ({i, j} : Finset n).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨k, _, hk_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card h_lt_card
    have hki : k ≠ i := fun h ↦ hk_notMem (by simp [h])
    have hkj : k ≠ j := fun h ↦ hk_notMem (by simp [h])
    have hik : i ≠ k := hki.symm
    have hjk : j ≠ k := hkj.symm
    let ek : n → R := (Pi.single k 1 : n → R)
    have hek_head : ek ⬝ᵥ d_head = 0 := by
      simp [ek, d_head, dotProduct, Pi.single_apply, hki, hkj]
    have hsk_orth : s ⬝ᵥ ek = 0 := by rw [pair_dotProduct_eq]; simp [ek, hki.symm, hkj.symm]
    have hek_ek : ek ⬝ᵥ ek = 1 := by simp [ek, dotProduct, Pi.single_apply]
    rw [← commutatorElement_unimodularOrthUnit hek_head hsd_head hsk_orth hek_ek,
      commutatorElement_def]
    have hA : unimodularOrthUnit d_head ek hek_head ∈ elementarySubgroup n R := by
      have ha1 : ek ⬝ᵥ (d i • (Pi.single i 1 : n → R)) = 0 := by
        simp [ek, dotProduct, Pi.single_apply, hik]
      have ha2 : ek ⬝ᵥ (d j • (Pi.single j 1 : n → R)) = 0 := by
        simp [ek, dotProduct, Pi.single_apply, hjk]
      rw [unimodularOrthUnit_add_left ha1 ha2,
        show unimodularOrthUnit (d i • (Pi.single i 1 : n → R)) ek ha1 =
          transvectionUnit hik (d i) by
          simpa [ek] using unimodularOrthUnit_smul_single_smul_single hik (d i) (1 : R),
        show unimodularOrthUnit (d j • (Pi.single j 1 : n → R)) ek ha2 =
          transvectionUnit hjk (d j) by
          simpa [ek] using unimodularOrthUnit_smul_single_smul_single hjk (d j) (1 : R)]
      exact mul_mem (transvectionUnit_mem_elementarySubgroup hik (d i))
        (transvectionUnit_mem_elementarySubgroup hjk (d j))
    have hB : unimodularOrthUnit ek s hsk_orth ∈ relElementarySubgroup n R I := by
      have hb1 : s₁ ⬝ᵥ ek = 0 := by simp [s₁, ek, dotProduct, Pi.single_apply, hkj]
      have hb2 : s₂ ⬝ᵥ ek = 0 := by simp [s₂, ek, dotProduct, Pi.single_apply, hki]
      rw [unimodularOrthUnit_congr rfl hs_eq hsk_orth (by rw [← hs_eq]; exact hsk_orth),
        unimodularOrthUnit_add hb1 hb2,
        show unimodularOrthUnit ek s₁ hb1 = transvectionUnit hkj (r * d i) by
          simpa [ek, s₁] using unimodularOrthUnit_smul_single_smul_single hkj (1 : R) (r * d i),
        show unimodularOrthUnit ek s₂ hb2 = transvectionUnit hki (-(r * d j)) by
          simpa [ek, s₂] using unimodularOrthUnit_smul_single_smul_single hki (1 : R) (-(r * d j))]
      exact mul_mem
        (transvectionUnit_mem_relElementarySubgroup hkj (I.mul_mem_right (d i) hr))
        (transvectionUnit_mem_relElementarySubgroup hki (I.neg_mem (I.mul_mem_right (d j) hr)))
    exact mul_mem (relElementarySubgroup_conj_mem hA hB) (inv_mem hB)

private theorem dotProduct_antisymm_sum (e : n ≃ Fin (Fintype.card n)) {c d w : n → R}
    (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : n × n ↦ e p.1 < e p.2),
      (c p.1 * w p.2 - w p.1 * c p.2) •
        (d p.1 • (Pi.single p.2 1 : n → R) - d p.2 • (Pi.single p.1 1 : n → R)) = w := by
  funext k
  rw [Finset.sum_apply, Finset.sum_filter, Fintype.sum_prod_type]
  have hrew :
      (∑ i : n, ∑ j : n, if e i < e j then ((c i * w j - w i * c j) •
        (d i • (Pi.single j 1 : n → R) - d j • (Pi.single i 1 : n → R))) k else 0) =
      (∑ i : n, ∑ j : n,
        if e i < e j then if k = j then (c i * w k - w i * c k) * d i else 0 else 0) -
      (∑ i : n, ∑ j : n,
        if e i < e j then if k = i then (c k * w j - w k * c j) * d j else 0 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : e i < e j
    · have hne : i ≠ j := fun h ↦ absurd (congrArg e h) (ne_of_lt hij)
      simp only [hij, ite_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      by_cases hkj : k = j <;> by_cases hki : k = i
      · exact False.elim (hne (hki.symm.trans hkj))
      · simp [hkj, hne.symm]
      · simp [hki, hne]
      · simp [hkj, hki]
    · simp [hij]
  have h1 :
      (∑ i : n, ∑ j : n,
        if e i < e j then if k = j then (c i * w k - w i * c k) * d i else 0 else 0) =
      ∑ i : n, if e i < e k then (c i * w k - w i * c k) * d i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun j _ ↦ show (if e i < e j then
        if k = j then (c i * w k - w i * c k) * d i else 0 else 0) =
        if k = j then (if e i < e k then (c i * w k - w i * c k) * d i else 0) else 0 from by
      by_cases hkj : k = j
      · subst hkj; by_cases hij : e i < e k <;> simp [hij]
      · simp [hkj])]
    simp
  have h2 :
      (∑ i : n, ∑ j : n,
        if e i < e j then if k = i then (c k * w j - w k * c j) * d j else 0 else 0) =
      ∑ j : n, if e k < e j then (c k * w j - w k * c j) * d j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i _ ↦ show (if e i < e j then
        if k = i then (c k * w j - w k * c j) * d j else 0 else 0) =
        if k = i then (if e k < e j then (c k * w j - w k * c j) * d j else 0) else 0 from by
      by_cases hki : k = i
      · subst hki; by_cases hij : e k < e j <;> simp [hij]
      · simp [hki])]
    simp
  rw [hrew, h1, h2, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have hfull :
      (∑ i : n, ((if e i < e k then (c i * w k - w i * c k) * d i else 0) +
        -(if e k < e i then (c k * w i - w k * c i) * d i else 0))) =
      ∑ i : n, (c i * w k - w i * c k) * d i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (e i) (e k) with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · have hik : i = k := e.injective heq; subst hik; simp; ring
    · simp [not_lt_of_gt hgt, hgt]; ring
  rw [hfull]
  calc
    ∑ i : n, (c i * w k - w i * c k) * d i =
        (∑ i : n, c i * d i) * w k - (∑ i : n, w i * d i) * c k := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (c ⬝ᵥ d) * w k - (w ⬝ᵥ d) * c k := rfl
    _ = w k := by rw [hcd, hdw, one_mul, zero_mul, sub_zero]

/-- **Suslin's elementary transvection lemma (relative version)**:
whenever `3 ≤ Fintype.card n`, `c ⬝ᵥ d = 1`, `w ⬝ᵥ d = 0`, and every entry of `w` belongs to an
ideal `I : Ideal R`, the orthogonal rank-one element `unimodularOrthUnit d w hdw` belongs to
`Matrix.GeneralLinearGroup.relElementarySubgroup n R I`. -/
theorem unimodularOrthUnit_mem_relElementarySubgroup {I : Ideal R} (hn : 3 ≤ Fintype.card n)
    {c d w : n → R} (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) (hwI : ∀ i, w i ∈ I) :
    unimodularOrthUnit d w hdw ∈ relElementarySubgroup n R I := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let S : Finset (n × n) := Finset.univ.filter fun p : n × n ↦ e p.1 < e p.2
  let u : n × n → n → R := fun p ↦
    (c p.1 * w p.2 - w p.1 * c p.2) •
      (d p.1 • (Pi.single p.2 1 : n → R) - d p.2 • (Pi.single p.1 1 : n → R))
  have hsum : ∑ p ∈ S, u p = w := dotProduct_antisymm_sum e hcd hdw
  have hsum_orth : (∑ p ∈ S, u p) ⬝ᵥ d = 0 := by rw [hsum]; exact hdw
  have hu_orth : ∀ p ∈ S, u p ⬝ᵥ d = 0 := fun p _ ↦ by rw [pair_dotProduct_eq]; ring
  rw [unimodularOrthUnit_congr rfl hsum.symm hdw hsum_orth]
  refine unimodularOrthUnit_sum_mem (relElementarySubgroup n R I) d S u hu_orth hsum_orth ?_
  intro p hp hup
  have hp_ne : p.1 ≠ p.2 := fun h ↦ absurd (congrArg e h) (ne_of_lt (Finset.mem_filter.mp hp).2)
  have hr : c p.1 * w p.2 - w p.1 * c p.2 ∈ I :=
    I.sub_mem (I.mul_mem_left (c p.1) (hwI p.2)) (I.mul_mem_right (c p.2) (hwI p.1))
  exact unimodularOrthUnit_pair_mem_relElementarySubgroup hn d hp_ne hr hup

/-- **Suslin's elementary transvection lemma**:
whenever `3 ≤ Fintype.card n`, `c ⬝ᵥ d = 1`, and `w ⬝ᵥ d = 0`, the orthogonal rank-one element
`unimodularOrthUnit d w hdw` belongs to `TauCeti.elementarySubgroup n R`. -/
theorem unimodularOrthUnit_mem_elementarySubgroup (hn : 3 ≤ Fintype.card n) {c d w : n → R}
    (hcd : c ⬝ᵥ d = 1) (hdw : w ⬝ᵥ d = 0) :
    unimodularOrthUnit d w hdw ∈ elementarySubgroup n R := by
  rw [← relElementarySubgroup_top]
  exact unimodularOrthUnit_mem_relElementarySubgroup (I := ⊤) hn hcd hdw
    (fun _ ↦ Submodule.mem_top)

/-- **Right-sided Suslin elementary transvection lemma (relative version)**:
whenever `3 ≤ Fintype.card n`, `c ⬝ᵥ d = 1`, `c ⬝ᵥ u = 0`, and every entry of `u` belongs to `I`,
`unimodularOrthUnit u c (dotProduct_comm c u ▸ hcu)` belongs to `relElementarySubgroup n R I`. -/
theorem unimodularOrthUnit_right_mem_relElementarySubgroup {I : Ideal R}
    (hn : 3 ≤ Fintype.card n) {c d u : n → R} (hcd : c ⬝ᵥ d = 1) (hcu : c ⬝ᵥ u = 0)
    (huI : ∀ i, u i ∈ I) :
    unimodularOrthUnit u c (dotProduct_comm c u ▸ hcu) ∈ relElementarySubgroup n R I := by
  have h := unimodularOrthUnit_mem_relElementarySubgroup (I := I) hn
    (dotProduct_comm c d ▸ hcd) (dotProduct_comm c u ▸ hcu) huI
  simpa only [unimodularOrthUnit_transpose] using transpose_mem_relElementarySubgroup h

/-- **Right-sided Suslin elementary transvection lemma**:
whenever `3 ≤ Fintype.card n`, `c ⬝ᵥ d = 1`, and `c ⬝ᵥ u = 0`,
`unimodularOrthUnit u c (dotProduct_comm c u ▸ hcu)` belongs to `TauCeti.elementarySubgroup n R`. -/
theorem unimodularOrthUnit_right_mem_elementarySubgroup (hn : 3 ≤ Fintype.card n)
    {c d u : n → R} (hcd : c ⬝ᵥ d = 1) (hcu : c ⬝ᵥ u = 0) :
    unimodularOrthUnit u c (dotProduct_comm c u ▸ hcu) ∈ elementarySubgroup n R := by
  rw [← relElementarySubgroup_top]
  exact unimodularOrthUnit_right_mem_relElementarySubgroup (I := ⊤) hn hcd hcu
    (fun _ ↦ Submodule.mem_top)

/-! ## 4. Concrete rank-3 integer witnesses -/

/-- Concrete positive witness over `ℤ` in rank `3`: with `d = ![2, 3, 5]`, `c = ![-1, 1, 0]`, and
`w = ![-3, 2, 0]`, `unimodularOrthUnit d w _ ∈ TauCeti.elementarySubgroup (Fin 3) ℤ`. -/
theorem unimodularOrthUnit_int_finThree_mem_elementarySubgroup :
    unimodularOrthUnit (![2, 3, 5] : Fin 3 → ℤ) (![-3, 2, 0] : Fin 3 → ℤ) (by decide) ∈
      elementarySubgroup (Fin 3) ℤ := by
  refine unimodularOrthUnit_mem_elementarySubgroup (c := ![-1, 1, 0]) ?_ ?_ (by decide)
  all_goals decide

/-- Non-triviality of the concrete rank-`3` integer witness `d = ![2, 3, 5]`, `w = ![-3, 2, 0]`. -/
theorem unimodularOrthUnit_int_finThree_ne_one :
    unimodularOrthUnit (![2, 3, 5] : Fin 3 → ℤ) (![-3, 2, 0] : Fin 3 → ℤ) (by decide) ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : GL (Fin 3) ℤ ↦ (g : Matrix (Fin 3) (Fin 3) ℤ) 0 0) h
  simp [coe_unimodularOrthUnit] at h00

/-- Concrete relative positive witness over `ℤ` in rank `3` for the ideal `(2)`:
with `d = ![2, 3, 5]` and `w = ![-6, 4, 0]`, `unimodularOrthUnit d w _` lies in
`Matrix.GeneralLinearGroup.relElementarySubgroup (Fin 3) ℤ (Ideal.span {(2 : ℤ)})`. -/
theorem unimodularOrthUnit_int_finThree_mem_relElementarySubgroup :
    unimodularOrthUnit (![2, 3, 5] : Fin 3 → ℤ) (![-6, 4, 0] : Fin 3 → ℤ) (by decide) ∈
      relElementarySubgroup (Fin 3) ℤ (Ideal.span {(2 : ℤ)}) := by
  refine unimodularOrthUnit_mem_relElementarySubgroup (c := ![-1, 1, 0]) ?_ ?_ (by decide)
    fun i ↦ ?_
  · decide
  · decide
  · exact Ideal.mem_span_singleton.mpr ⟨(![-3, 2, 0] : Fin 3 → ℤ) i, by fin_cases i <;> decide⟩

end CommRing

end Matrix.GeneralLinearGroup
