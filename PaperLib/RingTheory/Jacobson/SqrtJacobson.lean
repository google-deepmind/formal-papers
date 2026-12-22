module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson

import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Quotient
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Radical of the Jacobson Radical and Upper-Triangular Criterion

This module develops the ring-theoretic calculus of the radical of the Jacobson radical
(`Ring.sqrtJacobson`) over arbitrary (possibly noncommutative) unital rings, its inclusion into
algebraically quasinilpotent elements (`PaperLib.Ring.quasinilpotentSet`), and the upper-triangular
`Ring.sqrtJacobson` diagonal criterion, proved under standard Lean axioms.

## Main declarations

* `Ring.sqrtJacobson`, `Ring.sqrtJacobson_def`, `Ring.mem_sqrtJacobson_iff`,
  `Ring.mem_sqrtJacobson_iff_isNilpotent_mk`: radical of the Jacobson radical and
  quotient-nilpotence equivalence modulo `Ring.jacobson`.
* `Ring.zero_mem_sqrtJacobson`, `Ring.not_one_mem_sqrtJacobson`, `IsNilpotent.mem_sqrtJacobson`,
  `Ring.mem_sqrtJacobson_of_mem_jacobson`, `Ring.neg_mem_sqrtJacobson_iff`,
  `IsIdempotentElem.eq_zero_of_mem_sqrtJacobson`, `Commute.mul_mem_sqrtJacobson_left`,
  `Commute.mul_mem_sqrtJacobson_right`, `Commute.add_mem_sqrtJacobson`,
  `Commute.sub_mem_sqrtJacobson`, `Ring.isUnit_one_add_of_mem_sqrtJacobson`,
  `Ring.isUnit_one_sub_of_mem_sqrtJacobson`, `Commute.isUnit_add_of_mem_sqrtJacobson`,
  `Ring.mem_sqrtJacobson_mul_unit_iff`, `Ring.mem_sqrtJacobson_pow_iff`,
  `Ring.mem_sqrtJacobson_add_of_mem_jacobson`, `Ring.mem_sqrtJacobson_sub_of_mem_jacobson`,
  `Ring.sqrtJacobson_subset_quasinilpotentSet`, `Ring.mem_sqrtJacobson_op_iff`,
  `RingEquiv.mem_sqrtJacobson_iff`, `IsIdempotentElem.mem_sqrtJacobson_corner_iff`,
  `IsLocalRing.sqrtJacobson_eq_jacobson`,
  `Ring.sqrtJacobson_eq_nilpotents_of_forall_isNilpotent_jacobson`: algebraic closure, radical
  perturbation, opposite/isomorphism/corner/local bridges, and quasinilpotence inclusion.
* `Matrix.mem_sqrtJacobson_upperTriangularSubring_iff`: upper-triangular `Ring.sqrtJacobson`
  diagonal criterion.

## References

* Jian Cui, Peter Danchev, Yuedi Zeng, *Some New Results on Pseudo n-Strong Drazin Inverses in
  Rings*, arXiv:2312.02347 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Definitions and Basic Quotient Calculus -/

namespace Ring

section SqrtJacobsonDefs
variable (R : Type*) [Ring R]

/-- The *radical of the Jacobson radical* $\sqrt{J(R)}$ of a ring $R$: the set of elements
$a \in R$ admitting a positive power $a^k \in J(R)$ ($k \ge 1$). -/
def sqrtJacobson : Set R :=
  {a : R | ∃ k : ℕ, 1 ≤ k ∧ a ^ k ∈ Ring.jacobson R}

/-- Definitional unfolding of `Ring.sqrtJacobson`. -/
theorem sqrtJacobson_def :
    Ring.sqrtJacobson R = {a : R | ∃ k : ℕ, 1 ≤ k ∧ a ^ k ∈ Ring.jacobson R} := by rfl

end SqrtJacobsonDefs

section SqrtJacobsonCore
variable {R : Type*} [Ring R]

/-- Membership characterization for `Ring.sqrtJacobson`. -/
@[simp, grind =] theorem mem_sqrtJacobson_iff {a : R} :
    a ∈ Ring.sqrtJacobson R ↔ ∃ k : ℕ, 1 ≤ k ∧ a ^ k ∈ Ring.jacobson R := by rfl

/-- An element $a \in R$ lies in `Ring.sqrtJacobson R` if and only if its residue class in
$R \mathbin{/} J(R)$ is nilpotent. -/
theorem mem_sqrtJacobson_iff_isNilpotent_mk {a : R} :
    a ∈ Ring.sqrtJacobson R ↔ IsNilpotent (Ideal.Quotient.mk (Ring.jacobson R) a) := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, ?_⟩⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, pow_succ, hk, zero_mul]

/-- Zero lies in `Ring.sqrtJacobson R` for every ring $R$. -/
theorem zero_mem_sqrtJacobson : (0 : R) ∈ Ring.sqrtJacobson R :=
  ⟨1, le_rfl, by simpa only [pow_one] using zero_mem (Ring.jacobson R)⟩

/-- In a nontrivial ring $R$, $1$ does not lie in `Ring.sqrtJacobson R`. -/
theorem not_one_mem_sqrtJacobson [Nontrivial R] : (1 : R) ∉ Ring.sqrtJacobson R := by
  rintro ⟨k, _, hk⟩
  rw [one_pow] at hk
  exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one _).mpr hk)

/-- Every element of `Ring.jacobson R` belongs to `Ring.sqrtJacobson R`. -/
theorem mem_sqrtJacobson_of_mem_jacobson {a : R} (ha : a ∈ Ring.jacobson R) :
    a ∈ Ring.sqrtJacobson R :=
  ⟨1, le_rfl, by simpa only [pow_one] using ha⟩

/-- Membership in `Ring.sqrtJacobson R` is invariant under negation. -/
@[grind =] theorem neg_mem_sqrtJacobson_iff {a : R} :
    -a ∈ Ring.sqrtJacobson R ↔ a ∈ Ring.sqrtJacobson R := by
  simp only [mem_sqrtJacobson_iff_isNilpotent_mk, map_neg, isNilpotent_neg_iff]

/-- For any $a \in \sqrt{J(R)}$, the element $1 + a$ is a two-sided unit in $R$. -/
theorem isUnit_one_add_of_mem_sqrtJacobson {a : R} (ha : a ∈ Ring.sqrtJacobson R) :
    IsUnit (1 + a) := by
  rw [← isUnit_map_iff (Ideal.Quotient.mk (Ring.jacobson R)), map_add, map_one]
  exact (mem_sqrtJacobson_iff_isNilpotent_mk.mp ha).isUnit_one_add

/-- For any $a \in \sqrt{J(R)}$, the element $1 - a$ is a two-sided unit in $R$. -/
theorem isUnit_one_sub_of_mem_sqrtJacobson {a : R} (ha : a ∈ Ring.sqrtJacobson R) :
    IsUnit (1 - a) := by
  rw [sub_eq_add_neg]
  exact isUnit_one_add_of_mem_sqrtJacobson (neg_mem_sqrtJacobson_iff.mpr ha)

/-- For every positive exponent $k \ge 1$, $a \in \sqrt{J(R)}$ iff $a^k \in \sqrt{J(R)}$. -/
theorem mem_sqrtJacobson_pow_iff {a : R} {k : ℕ} (hk : 1 ≤ k) :
    a ∈ Ring.sqrtJacobson R ↔ a ^ k ∈ Ring.sqrtJacobson R := by
  refine ⟨fun ⟨m, hm, ham⟩ ↦ ⟨m, hm, ?_⟩, fun ⟨m, hm, hakm⟩ ↦ ⟨k * m, Nat.mul_pos hk hm, ?_⟩⟩
  · rw [← pow_mul, mul_comm, pow_mul]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    rw [pow_succ']
    exact (Ring.jacobson R).mul_mem_right _ ham
  · rwa [pow_mul]

/-- Unconditional Jacobson-radical perturbation: adding any $j \in J(R)$ (without assuming
commutativity) preserves membership in `Ring.sqrtJacobson R`. -/
theorem mem_sqrtJacobson_add_of_mem_jacobson {a j : R} (ha : a ∈ Ring.sqrtJacobson R)
    (hj : j ∈ Ring.jacobson R) : a + j ∈ Ring.sqrtJacobson R := by
  rw [mem_sqrtJacobson_iff_isNilpotent_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj,
    add_zero]
  exact mem_sqrtJacobson_iff_isNilpotent_mk.mp ha

/-- Unconditional Jacobson-radical perturbation: subtracting any $j \in J(R)$ (without assuming
commutativity) preserves membership in `Ring.sqrtJacobson R`. -/
theorem mem_sqrtJacobson_sub_of_mem_jacobson {a j : R} (ha : a ∈ Ring.sqrtJacobson R)
    (hj : j ∈ Ring.jacobson R) : a - j ∈ Ring.sqrtJacobson R := by
  rw [sub_eq_add_neg]; exact mem_sqrtJacobson_add_of_mem_jacobson ha (neg_mem hj)

/-- Left--right symmetry of `Ring.sqrtJacobson`: `MulOpposite.op a ∈ Ring.sqrtJacobson Rᵐᵒᵖ`
if and only if `a ∈ Ring.sqrtJacobson R`. -/
@[grind =] theorem mem_sqrtJacobson_op_iff {a : R} :
    MulOpposite.op a ∈ Ring.sqrtJacobson Rᵐᵒᵖ ↔ a ∈ Ring.sqrtJacobson R := by
  simp only [mem_sqrtJacobson_iff, ← MulOpposite.op_pow,
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

end SqrtJacobsonCore

end Ring

/-! ### Nilpotent, Idempotent, and Commuting Closure -/

section NilpotentIdempotentCommute
variable {R : Type*} [Ring R]

/-- Every nilpotent element of a ring $R$ belongs to `Ring.sqrtJacobson R`. -/
theorem IsNilpotent.mem_sqrtJacobson {a : R} (ha : IsNilpotent a) :
    a ∈ Ring.sqrtJacobson R :=
  Ring.mem_sqrtJacobson_iff_isNilpotent_mk.mpr (ha.map (Ideal.Quotient.mk (Ring.jacobson R)))

/-- Every idempotent in `Ring.sqrtJacobson R` is zero. -/
theorem IsIdempotentElem.eq_zero_of_mem_sqrtJacobson {e : R} (he : IsIdempotentElem e)
    (hmem : e ∈ Ring.sqrtJacobson R) : e = 0 := by
  obtain ⟨k, hk, hek⟩ := Ring.mem_sqrtJacobson_iff.mp hmem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [he.pow_succ_eq] at hek
  exact he.eq_zero_of_mem_jacobson hek

/-- If $a$ and $b$ commute in a ring $R$ and $a \in \sqrt{J(R)}$, then $a b \in \sqrt{J(R)}$. -/
theorem Commute.mul_mem_sqrtJacobson_left {a b : R} (hab : Commute a b)
    (ha : a ∈ Ring.sqrtJacobson R) : a * b ∈ Ring.sqrtJacobson R := by
  obtain ⟨k, hk, hak⟩ := Ring.mem_sqrtJacobson_iff.mp ha
  exact Ring.mem_sqrtJacobson_iff.mpr
    ⟨k, hk, by rw [hab.mul_pow]; exact (Ring.jacobson R).mul_mem_right _ hak⟩

/-- If $a$ and $b$ commute in a ring $R$ and $b \in \sqrt{J(R)}$, then $a b \in \sqrt{J(R)}$. -/
theorem Commute.mul_mem_sqrtJacobson_right {a b : R} (hab : Commute a b)
    (hb : b ∈ Ring.sqrtJacobson R) : a * b ∈ Ring.sqrtJacobson R :=
  hab.eq ▸ hab.symm.mul_mem_sqrtJacobson_left hb

/-- The sum of commuting elements of `Ring.sqrtJacobson R` lies in `Ring.sqrtJacobson R`. -/
theorem Commute.add_mem_sqrtJacobson {a b : R} (hab : Commute a b)
    (ha : a ∈ Ring.sqrtJacobson R) (hb : b ∈ Ring.sqrtJacobson R) :
    a + b ∈ Ring.sqrtJacobson R := by
  rw [Ring.mem_sqrtJacobson_iff_isNilpotent_mk, map_add]
  exact (hab.map (Ideal.Quotient.mk (Ring.jacobson R))).isNilpotent_add
    (Ring.mem_sqrtJacobson_iff_isNilpotent_mk.mp ha)
    (Ring.mem_sqrtJacobson_iff_isNilpotent_mk.mp hb)

/-- The difference of commuting elements of `Ring.sqrtJacobson R` lies in
`Ring.sqrtJacobson R`. -/
theorem Commute.sub_mem_sqrtJacobson {a b : R} (hab : Commute a b)
    (ha : a ∈ Ring.sqrtJacobson R) (hb : b ∈ Ring.sqrtJacobson R) :
    a - b ∈ Ring.sqrtJacobson R := by
  rw [sub_eq_add_neg]
  exact hab.neg_right.add_mem_sqrtJacobson ha (Ring.neg_mem_sqrtJacobson_iff.mpr hb)

/-- If $a \in \sqrt{J(R)}$ commutes with a unit $b \in R^\times$, then $a + b$ is a unit in
$R$. -/
theorem Commute.isUnit_add_of_mem_sqrtJacobson {a b : R} (hab : Commute a b)
    (ha : a ∈ Ring.sqrtJacobson R) (hb : IsUnit b) : IsUnit (a + b) := by
  obtain ⟨u, rfl⟩ := hb
  have h1 : IsUnit (1 + a * (↑u⁻¹ : R)) :=
    Ring.isUnit_one_add_of_mem_sqrtJacobson
      (hab.units_inv_right.mul_mem_sqrtJacobson_left ha)
  have heq : a + (u : R) = (1 + a * (↑u⁻¹ : R)) * (u : R) := by
    rw [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_comm]
  exact heq ▸ h1.mul u.isUnit

end NilpotentIdempotentCommute

namespace Ring

section SqrtJacobsonConsequences
variable {R : Type*} [Ring R]

/-- Multiplying by a commuting unit preserves and reflects membership in
`Ring.sqrtJacobson R`. -/
theorem mem_sqrtJacobson_mul_unit_iff {a u : R} (hu : IsUnit u) (hcomm : Commute a u) :
    a ∈ Ring.sqrtJacobson R ↔ a * u ∈ Ring.sqrtJacobson R := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun ha ↦ hcomm.mul_mem_sqrtJacobson_left ha, fun hav ↦ ?_⟩
  have hcomm' : Commute (a * (v : R)) (↑v⁻¹ : R) :=
    hcomm.units_inv_right.mul_left (Units.commute_coe_inv v)
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hcomm'.mul_mem_sqrtJacobson_left hav

/-- Every element of `Ring.sqrtJacobson R` is algebraically quasinilpotent:
$\sqrt{J(R)} \subseteq R^{\mathrm{qnil}}$. -/
theorem sqrtJacobson_subset_quasinilpotentSet :
    Ring.sqrtJacobson R ⊆ PaperLib.Ring.quasinilpotentSet R := fun _ ha ↦
  PaperLib.Ring.mem_quasinilpotentSet_iff.mpr <|
    PaperLib.Ring.isQuasinilpotent_iff_one_sub.mpr fun _ hx ↦
      isUnit_one_sub_of_mem_sqrtJacobson
        ((PaperLib.Ring.mem_commutant_iff_commute.mp hx).mul_mem_sqrtJacobson_left ha)

/-- If every element of `Ring.jacobson R` is nilpotent, then `Ring.sqrtJacobson R` coincides with
the nilpotent elements of $R$. -/
theorem sqrtJacobson_eq_nilpotents_of_forall_isNilpotent_jacobson
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) {a : R} :
    a ∈ Ring.sqrtJacobson R ↔ IsNilpotent a := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, IsNilpotent.mem_sqrtJacobson⟩
  obtain ⟨m, hm⟩ := hJ (a ^ k) hk
  exact ⟨k * m, by rwa [pow_mul]⟩

end SqrtJacobsonConsequences

end Ring

/-! ### Ring Isomorphisms, Idempotent Corners, and Local Rings -/

section SqrtJacobsonBridges

/-- Every ring isomorphism preserves and reflects membership in `Ring.sqrtJacobson`. -/
@[grind =] theorem RingEquiv.mem_sqrtJacobson_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {a : R} : e a ∈ Ring.sqrtJacobson S ↔ a ∈ Ring.sqrtJacobson R := by
  simp only [Ring.mem_sqrtJacobson_iff, ← map_pow, RingEquiv.apply_mem_jacobson_iff e]

private lemma corner_val_pow_of_one_le {R : Type*} [Ring R] {e : R} {he : IsIdempotentElem e}
    (x : he.Corner) {k : ℕ} (hk : 1 ≤ k) : (x ^ k).val = x.val ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m + 1), IsIdempotentElem.Corner.val_mul, ih (Nat.succ_pos m), ← pow_succ]

/-- For an idempotent $e \in R$, an element of the corner ring $e R e$ lies in
`Ring.sqrtJacobson he.Corner` if and only if its ambient value lies in `Ring.sqrtJacobson R`. -/
@[grind =] theorem IsIdempotentElem.mem_sqrtJacobson_corner_iff {R : Type*} [Ring R] {e : R}
    {he : IsIdempotentElem e} {x : he.Corner} :
    x ∈ Ring.sqrtJacobson he.Corner ↔ x.val ∈ Ring.sqrtJacobson R := by
  simp only [Ring.mem_sqrtJacobson_iff, he.mem_jacobson_corner_iff]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [corner_val_pow_of_one_le x hk]

/-- In any (possibly noncommutative) local ring $R$, the radical of the Jacobson radical
coincides with the Jacobson radical itself: $\sqrt{J(R)} = J(R)$. -/
theorem IsLocalRing.sqrtJacobson_eq_jacobson {R : Type*} [Ring R] [IsLocalRing R] :
    Ring.sqrtJacobson R = (Ring.jacobson R : Set R) := by
  ext a
  refine ⟨fun ha ↦ ?_, Ring.mem_sqrtJacobson_of_mem_jacobson⟩
  obtain ⟨k, _, hak⟩ := Ring.mem_sqrtJacobson_iff.mp ha
  rw [SetLike.mem_coe, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
  exact fun hu ↦ (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hak) (hu.pow k)

end SqrtJacobsonBridges

/-! ### Upper-Triangular Matrix `sqrtJacobson` Criterion -/

namespace Matrix

/-- Over any (possibly noncommutative) ring $R$, an upper-triangular matrix $M \in T_n(R)$ lies
in `Ring.sqrtJacobson (Matrix.upperTriangularSubring n R)` iff every diagonal entry $M_{i, i}$
lies in `Ring.sqrtJacobson R`. -/
@[grind =] theorem mem_sqrtJacobson_upperTriangularSubring_iff {n R : Type*} [Fintype n]
    [LinearOrder n] [Ring R] {M : Matrix.upperTriangularSubring n R} :
    M ∈ Ring.sqrtJacobson (Matrix.upperTriangularSubring n R) ↔
      ∀ i, M.val i i ∈ Ring.sqrtJacobson R := by
  have hpow (k : ℕ) (i : n) : (M ^ k).val i i = (M.val i i) ^ k :=
    Matrix.pow_apply_diag_of_isUpperTriangular (mem_upperTriangularSubring.mp M.property) k i
  refine ⟨fun hM i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk, hMk⟩ := Ring.mem_sqrtJacobson_iff.mp hM
    refine Ring.mem_sqrtJacobson_iff.mpr ⟨k, hk, ?_⟩
    rw [← hpow k i]
    exact (PaperLib.Ring.mem_jacobson_upperTriangularSubring_iff_forall_diag.mp hMk) i
  classical
  have h' : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ (M.val i i) ^ k ∈ Ring.jacobson R :=
    fun i ↦ Ring.mem_sqrtJacobson_iff.mp (h i)
  choose f hf1 hfj using h'
  let k : ℕ := max 1 (Finset.univ.sup f)
  refine Ring.mem_sqrtJacobson_iff.mpr
    ⟨k, le_max_left 1 _,
      PaperLib.Ring.mem_jacobson_upperTriangularSubring_iff_forall_diag.mpr fun i ↦ ?_⟩
  rw [hpow k i]
  have hle : f i ≤ k := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)
  rw [← Nat.add_sub_of_le hle, pow_add]
  exact (Ring.jacobson R).mul_mem_right _ (hfj i)

end Matrix
