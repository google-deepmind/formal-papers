/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.InvolutiveOrbit.Basic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

/-!
# Three-Nilpotent Semigroups, Canonical Extensions, Rigidity, and Finite Enumeration

Structural theory, canonical extension $N(X, K, m)$, rigidity/semirigidity invariants, and finite
`Fin n` enumeration for $3$-nilpotent semigroups ($S^3 = \{0\}$, $S^2 \ne \{0\}$), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Semigroup.IsThreeNilpotent`, `Semigroup.IsThreeNilpotent.zero`,
  `Semigroup.IsMaximalTwoSidedIdeal`: $3$-nilpotent semigroups, their unique absorbing zero element,
  and maximal proper two-sided ideals.
* `Semigroup.ThreeNilpExt`, `Semigroup.ThreeNilpExt.zero`, `Semigroup.ThreeNilpExt.gen`,
  `Semigroup.ThreeNilpExt.prod`, `Semigroup.ThreeNilpExt.repMap`,
  `Semigroup.ThreeNilpExt.ofThreeNilpotentEquiv`, `Semigroup.ThreeNilpExt.mulOppositeEquiv`:
  canonical $3$-nilpotent extension $N(X, K, m)$, universal representation, and opposite-semigroup
  isomorphism.
* `Semigroup.IsRigid`, `Semigroup.IsSemirigid`: rigidity and semirigidity automorphism-group
  invariants.
* `Semigroup.ThreeNilpSemigroup`, `Semigroup.ThreeNilpSemigroup.IsoClass`,
  `Semigroup.ThreeNilpSemigroup.dual`, `Semigroup.ThreeNilpSemigroup.IsoClass.dual`,
  `Semigroup.ThreeNilpSemigroup.EquivClass`, `Semigroup.ThreeNilpSemigroup.IsSelfDualClass`:
  labeled `Fin n` carrier, isomorphism/anti-isomorphism classes, and duality involution.
* `Semigroup.ThreeNilpSemigroup.{t, r, f, s}`, `Semigroup.ThreeNilpSemigroup.{tBar, rBar, fBar,
  sBar}`, `Semigroup.ThreeNilpSemigroup.{tBarBar, rBarBar, fBarBar, sBarBar}`,
  `Semigroup.ThreeNilpSemigroup.{tBarSD, sBarSD}`: fourteen census invariants.
* `Semigroup.ThreeNilpSemigroup.finThreeRigidWitness`,
  `Semigroup.ThreeNilpSemigroup.finFourSemirigidWitness`,
  `Semigroup.ThreeNilpSemigroup.finFourChiralWitness`: finite separation witnesses.

## Main results

* `Semigroup.isThreeNilpotent_iff_mulZeroClass`,
  `Semigroup.mulEquiv_map_zero_of_isThreeNilpotent`,
  `Semigroup.IsThreeNilpotent.closure_compl_setMulPow_two`,
  `Semigroup.compl_setMulPow_two_subset_of_closure_eq_top`,
  `Semigroup.IsThreeNilpotent.isMaximalTwoSidedIdeal_iff_exists_eq_compl_singleton`,
  `Semigroup.IsThreeNilpotent.sInter_isMaximalTwoSidedIdeal`.
* `Semigroup.ThreeNilpExt.isThreeNilpotent_iff`, `Semigroup.IsRigid.isSemirigid`,
  `Semigroup.isSemirigid_iff_forall_mul_eq`, `Semigroup.isRigid_mulOpposite_iff`,
  `Semigroup.isSemirigid_mulOpposite_iff`.
* `Semigroup.ThreeNilpSemigroup.mulEquiv_iff_orbitRel`, `Semigroup.ThreeNilpSemigroup.t_eq_r_add_f`,
  `Semigroup.ThreeNilpSemigroup.tBar_eq_rBar_add_fBar`,
  `Semigroup.ThreeNilpSemigroup.tBarBar_eq_rBarBar_add_fBarBar`,
  `Semigroup.ThreeNilpSemigroup.r_le_s`, `Semigroup.ThreeNilpSemigroup.rBar_le_sBar`,
  `Semigroup.ThreeNilpSemigroup.two_mul_tBarBar_eq_tBar_add_tBarSD`,
  `Semigroup.ThreeNilpSemigroup.two_mul_sBarBar_eq_sBar_add_sBarSD`,
  `Semigroup.ThreeNilpSemigroup.fBar_le_two_mul_fBarBar`,
  `Semigroup.ThreeNilpSemigroup.tBarBar_le_tBar`,
  `Semigroup.ThreeNilpSemigroup.exists_nontrivial_rigid_and_semirigid_nonrigid_witnesses`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Oxford University Press, ISBN 0-19-851194-9.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. I (1961),
  Mathematical Surveys 7, American Mathematical Society.
* IGOR DOLINKA, D. G. FITZGERALD, JAMES D. MITCHELL, *Semirigidity and the enumeration of
  nilpotent semigroups of index three*, arXiv:2411.00466 (2024) (source licensed under CC BY
  4.0).

## Tags

three-nilpotent semigroup, nilpotent semigroup, Rees quotient, rigidity, semirigidity,
finite enumeration, duality involution
-/

public section

namespace Semigroup

/-! ### 1. Three-Nilpotent Semigroups and Structural Theory -/

section SetPowersAndInvariance

private lemma setMulPow_image_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (V : Set S) (n : ℕ+) : e '' setMulPow V n = setMulPow (e '' V) n := by
  induction n using PNat.recOn with
  | one => simp only [setMulPow_one]
  | succ k ih =>
    ext w
    rw [mem_setMulPow_succ_iff]
    constructor
    · rintro ⟨_, hz, rfl⟩
      rcases mem_setMulPow_succ_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact ⟨e x, ih ▸ Set.mem_image_of_mem e hx, e y, Set.mem_image_of_mem e hy,
        (map_mul e x y).symm⟩
    · rintro ⟨_, hx', _, hy', rfl⟩
      rw [← ih] at hx'
      rcases hx' with ⟨x, hx, rfl⟩
      rcases hy' with ⟨y, hy, rfl⟩
      exact ⟨x * y, mem_setMulPow_succ_iff.mpr ⟨x, hx, y, hy, rfl⟩, map_mul e x y⟩

private lemma setMulPow_univ_image_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (n : ℕ+) :
    e '' setMulPow (Set.univ : Set S) n = setMulPow (Set.univ : Set T) n := by
  rw [setMulPow_image_mulEquiv, Set.image_univ, e.surjective.range_eq]

private lemma setMulPow_univ_mulOpposite {S : Type*} [Semigroup S] (n : ℕ+) :
    MulOpposite.op '' setMulPow (Set.univ : Set S) n = setMulPow (Set.univ : Set Sᵐᵒᵖ) n := by
  induction n using PNat.recOn with
  | one => rw [setMulPow_one, setMulPow_one, Set.image_univ, MulOpposite.op_surjective.range_eq]
  | succ k ih =>
    ext w
    rw [mem_setMulPow_succ_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ setMulPow (Set.univ : Set S) (1 + k) := by rwa [add_comm]
      rw [setMulPow_add, setMulPow_one, Set.mem_ofPred_eq] at hz'
      rcases hz' with ⟨y, _, x, hx, rfl⟩
      exact ⟨MulOpposite.op x, ih ▸ Set.mem_image_of_mem MulOpposite.op hx,
        MulOpposite.op y, trivial, (MulOpposite.op_mul y x).symm⟩
    · rintro ⟨_, hx', y', _, rfl⟩
      rw [← ih] at hx'
      rcases hx' with ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y'
      refine ⟨y * x, ?_, MulOpposite.op_mul y x⟩
      have hyx : y * x ∈ setMulPow (Set.univ : Set S) (1 + k) := by
        rw [setMulPow_add, setMulPow_one, Set.mem_ofPred_eq]
        exact ⟨y, trivial, x, hx, rfl⟩
      rwa [add_comm] at hyx

/-- Membership in $S^2 = \mathrm{setMulPow}\;\mathrm{univ}\;2$ means being a binary product. -/
theorem mem_setMulPow_two_iff {S : Type*} [Semigroup S] {z : S} :
    z ∈ setMulPow (Set.univ : Set S) 2 ↔ ∃ a b : S, a * b = z := by
  have h2 : (2 : ℕ+) = 1 + 1 := rfl
  simp only [h2, mem_setMulPow_succ_iff, setMulPow_one, Set.mem_univ, true_and]

/-- Membership in $S^3 = \mathrm{setMulPow}\;\mathrm{univ}\;3$ means being a triple product. -/
theorem mem_setMulPow_three_iff {S : Type*} [Semigroup S] {w : S} :
    w ∈ setMulPow (Set.univ : Set S) 3 ↔ ∃ a b c : S, a * b * c = w := by
  have h3 : (3 : ℕ+) = 2 + 1 := rfl
  simp only [h3, mem_setMulPow_succ_iff, mem_setMulPow_two_iff, Set.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨a, b, rfl⟩, c, hc⟩ ↦ ⟨a, b, c, hc⟩,
    fun ⟨a, b, c, h⟩ ↦ ⟨a * b, ⟨a, b, rfl⟩, c, h⟩⟩

/-- Multiplicative isomorphisms preserve two-sided absorbing zero elements. -/
theorem IsZeroElem.map_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {z : S} (hz : IsZeroElem z) : IsZeroElem (e z) := by
  rw [isZeroElem_iff]
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨by rw [← map_mul, (hz x).1], by rw [← map_mul, (hz x).2]⟩

/-- An element `MulOpposite.op z` is a zero of `Sᵐᵒᵖ` iff `z` is a zero of `S`. -/
theorem isZeroElem_mulOpposite_iff {S : Type*} [Semigroup S] {z : S} :
    IsZeroElem (MulOpposite.op z) ↔ IsZeroElem z := by
  simp only [isZeroElem_iff, MulOpposite.op_surjective.forall]
  exact forall_congr' fun x ↦ by simp only [← MulOpposite.op_mul, MulOpposite.op_inj, and_comm]

/-- $k$-nilpotence is preserved under multiplicative isomorphism. -/
theorem IsNilpotentOfClass.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {k : ℕ+} (hS : IsNilpotentOfClass S k) : IsNilpotentOfClass T k := by
  rcases isNilpotentOfClass_iff.mp hS with ⟨z, hz⟩
  refine isNilpotentOfClass_iff.mpr ⟨e z, fun y hy ↦ ?_⟩
  rw [← setMulPow_univ_image_mulEquiv e k] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact congrArg e (hz x hx)

/-- $k$-nilpotence is invariant under multiplicative isomorphism. -/
theorem isNilpotentOfClass_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {k : ℕ+} : IsNilpotentOfClass S k ↔ IsNilpotentOfClass T k :=
  ⟨IsNilpotentOfClass.of_mulEquiv e, IsNilpotentOfClass.of_mulEquiv e.symm⟩

/-- $k$-nilpotence is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isNilpotentOfClass_mulOpposite_iff {S : Type*} [Semigroup S] {k : ℕ+} :
    IsNilpotentOfClass Sᵐᵒᵖ k ↔ IsNilpotentOfClass S k := by
  simp only [isNilpotentOfClass_iff, ← setMulPow_univ_mulOpposite]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := MulOpposite.op_surjective w
    exact ⟨z, fun x hx ↦ MulOpposite.op_injective (hw (MulOpposite.op x) ⟨x, hx, rfl⟩)⟩
  · rintro ⟨z, hz⟩
    exact ⟨MulOpposite.op z, fun _ ⟨x, hx, h⟩ ↦ h ▸ congrArg MulOpposite.op (hz x hx)⟩

/-- Nullity is preserved under multiplicative isomorphism. -/
theorem IsNullSemigroup.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsNullSemigroup S) : IsNullSemigroup T := by
  rcases isNullSemigroup_iff.mp hS with ⟨z, hz⟩
  refine isNullSemigroup_iff.mpr ⟨e z, fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [← map_mul, hz a b]

/-- Nullity is invariant under multiplicative isomorphism. -/
theorem isNullSemigroup_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : IsNullSemigroup S ↔ IsNullSemigroup T :=
  ⟨IsNullSemigroup.of_mulEquiv e, IsNullSemigroup.of_mulEquiv e.symm⟩

/-- Nullity is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isNullSemigroup_mulOpposite_iff {S : Type*} [Semigroup S] :
    IsNullSemigroup Sᵐᵒᵖ ↔ IsNullSemigroup S := by
  simp only [isNullSemigroup_iff, MulOpposite.op_surjective.exists,
    MulOpposite.op_surjective.forall]
  exact exists_congr fun z ↦ ⟨fun h x y ↦ MulOpposite.op_injective (h y x),
    fun h x y ↦ congrArg MulOpposite.op (h y x)⟩

end SetPowersAndInvariance

section ThreeNilpotentCore

/-- A semigroup $S$ is *$3$-nilpotent* if every triple product equals a constant element
(`IsNilpotentOfClass S 3`) and $S$ is not a null semigroup (`¬ IsNullSemigroup S`). -/
@[expose] def IsThreeNilpotent (S : Type*) [Semigroup S] : Prop :=
  IsNilpotentOfClass S 3 ∧ ¬ IsNullSemigroup S

/-- Definitional unfolding of `Semigroup.IsThreeNilpotent`. -/
lemma isThreeNilpotent_def (S : Type*) [Semigroup S] :
    IsThreeNilpotent S = (IsNilpotentOfClass S 3 ∧ ¬ IsNullSemigroup S) := rfl

/-- Characterization of $3$-nilpotence via class-$3$ nilpotency and non-nullity. -/
@[simp, grind =] theorem isThreeNilpotent_iff {S : Type*} [Semigroup S] :
    IsThreeNilpotent S ↔ IsNilpotentOfClass S 3 ∧ ¬ IsNullSemigroup S := Iff.rfl

/-- $3$-nilpotence is preserved under multiplicative isomorphism. -/
theorem IsThreeNilpotent.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsThreeNilpotent S) : IsThreeNilpotent T :=
  ⟨IsNilpotentOfClass.of_mulEquiv e hS.1, fun hT ↦ hS.2 (IsNullSemigroup.of_mulEquiv e.symm hT)⟩

/-- $3$-nilpotence is invariant under multiplicative isomorphism. -/
theorem isThreeNilpotent_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : IsThreeNilpotent S ↔ IsThreeNilpotent T :=
  ⟨IsThreeNilpotent.of_mulEquiv e, IsThreeNilpotent.of_mulEquiv e.symm⟩

/-- $3$-nilpotence is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isThreeNilpotent_mulOpposite_iff {S : Type*} [Semigroup S] :
    IsThreeNilpotent Sᵐᵒᵖ ↔ IsThreeNilpotent S := by
  rw [isThreeNilpotent_iff, isThreeNilpotent_iff, isNilpotentOfClass_mulOpposite_iff,
    isNullSemigroup_mulOpposite_iff]

/-- On a semigroup with an absorbing element `z`, $3$-nilpotence holds iff every triple product
equals `z` and some binary product differs from `z`. -/
theorem isThreeNilpotent_iff_of_isZeroElem {S : Type*} [Semigroup S] {z : S} (hz : IsZeroElem z) :
    IsThreeNilpotent S ↔ (∀ x y w : S, x * y * w = z) ∧ ∃ a b : S, a * b ≠ z := by
  rw [isThreeNilpotent_iff, isNilpotentOfClass_iff, isNullSemigroup_iff]
  simp only [mem_setMulPow_three_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, hnot⟩
    have hwz : w = z := by
      have h0 := hw (z * z * z) ⟨z, z, z, rfl⟩
      rw [(hz z).1, (hz z).1] at h0
      exact h0.symm
    refine ⟨fun x y w' ↦ (hw (x * y * w') ⟨x, y, w', rfl⟩).trans hwz, ?_⟩
    by_contra hall
    push Not at hall
    exact hnot ⟨z, hall⟩
  · rintro ⟨h3, a, b, hab⟩
    refine ⟨⟨z, fun _ ⟨x, y, w, h⟩ ↦ h ▸ h3 x y w⟩, fun ⟨w, hw⟩ ↦ hab ?_⟩
    exact (hw a b).trans ((hz z).1.symm.trans (hw z z)).symm

/-- On a `[SemigroupWithZero S]`, $3$-nilpotence holds iff every triple product is `0` and some
binary product is nonzero. -/
theorem isThreeNilpotent_iff_mulZeroClass {S : Type*} [SemigroupWithZero S] :
    IsThreeNilpotent S ↔ (∀ x y z : S, x * y * z = 0) ∧ ∃ a b : S, a * b ≠ 0 :=
  isThreeNilpotent_iff_of_isZeroElem (fun x ↦ ⟨zero_mul x, mul_zero x⟩)

end ThreeNilpotentCore

section ThreeNilpotentStructure

variable {S : Type*} [Semigroup S]

/-- Every $3$-nilpotent semigroup has a unique two-sided absorbing zero element. -/
theorem IsThreeNilpotent.existsUnique_isZeroElem (hS : IsThreeNilpotent S) :
    ∃! z : S, IsZeroElem z := hS.1.existsUnique_isZeroElem

/-- The unique two-sided absorbing zero element of a $3$-nilpotent semigroup. -/
@[expose] noncomputable def IsThreeNilpotent.zero (hS : IsThreeNilpotent S) : S :=
  hS.existsUnique_isZeroElem.choose

/-- `IsThreeNilpotent.zero` is a two-sided absorbing zero element. -/
theorem IsThreeNilpotent.isZeroElem_zero (hS : IsThreeNilpotent S) : IsZeroElem hS.zero :=
  hS.existsUnique_isZeroElem.choose_spec.1

/-- Any two-sided absorbing zero element of a $3$-nilpotent semigroup equals `hS.zero`. -/
theorem IsThreeNilpotent.eq_zero_of_isZeroElem (hS : IsThreeNilpotent S) {z : S}
    (hz : IsZeroElem z) : z = hS.zero := hz.unique hS.isZeroElem_zero

/-- Left absorption of `hS.zero`. -/
theorem IsThreeNilpotent.zero_mul (hS : IsThreeNilpotent S) (x : S) : hS.zero * x = hS.zero :=
  (hS.isZeroElem_zero x).1

/-- Right absorption of `hS.zero`. -/
theorem IsThreeNilpotent.mul_zero (hS : IsThreeNilpotent S) (x : S) : x * hS.zero = hS.zero :=
  (hS.isZeroElem_zero x).2

/-- Every triple product in a $3$-nilpotent semigroup equals `hS.zero`. -/
theorem IsThreeNilpotent.mul_mul_eq_zero (hS : IsThreeNilpotent S) (x y z : S) :
    x * y * z = hS.zero := ((isThreeNilpotent_iff_of_isZeroElem hS.isZeroElem_zero).mp hS).1 x y z

/-- Every isomorphism between $3$-nilpotent semigroups preserves the unique zero element. -/
theorem mulEquiv_map_zero_of_isThreeNilpotent {T : Type*} [Semigroup T]
    (hS : IsThreeNilpotent S) (hT : IsThreeNilpotent T) (e : S ≃* T) :
    e hS.zero = hT.zero := hT.eq_zero_of_isZeroElem (IsZeroElem.map_mulEquiv e hS.isZeroElem_zero)

/-- If `a ∈ S²` in a $3$-nilpotent semigroup, then `a * b = hS.zero` for every `b : S`. -/
theorem IsThreeNilpotent.mul_eq_zero_of_mem_left (hS : IsThreeNilpotent S) {a b : S}
    (ha : a ∈ setMulPow (Set.univ : Set S) 2) : a * b = hS.zero := by
  rcases mem_setMulPow_two_iff.mp ha with ⟨x, y, rfl⟩
  exact hS.mul_mul_eq_zero x y b

/-- If `b ∈ S²` in a $3$-nilpotent semigroup, then `a * b = hS.zero` for every `a : S`. -/
theorem IsThreeNilpotent.mul_eq_zero_of_mem_right (hS : IsThreeNilpotent S) {a b : S}
    (hb : b ∈ setMulPow (Set.univ : Set S) 2) : a * b = hS.zero := by
  rcases mem_setMulPow_two_iff.mp hb with ⟨x, y, rfl⟩
  rw [← mul_assoc]
  exact hS.mul_mul_eq_zero a x y

/-- The zero element `hS.zero` belongs to $S^2$. -/
theorem IsThreeNilpotent.zero_mem_setMulPow_two (hS : IsThreeNilpotent S) :
    hS.zero ∈ setMulPow (Set.univ : Set S) 2 :=
  mem_setMulPow_two_iff.mpr ⟨hS.zero, hS.zero, hS.zero_mul hS.zero⟩

/-- Every $3$-nilpotent semigroup admits a nonzero binary product `a * b ≠ hS.zero`. -/
theorem IsThreeNilpotent.exists_mul_ne_zero (hS : IsThreeNilpotent S) :
    ∃ a b : S, a * b ≠ hS.zero := ((isThreeNilpotent_iff_of_isZeroElem hS.isZeroElem_zero).mp hS).2

/-- In a $3$-nilpotent semigroup, `S² \ {hS.zero}` is nonempty. -/
theorem IsThreeNilpotent.setMulPow_two_sdiff_singleton_nonempty (hS : IsThreeNilpotent S) :
    ((setMulPow (Set.univ : Set S) 2) \ {hS.zero}).Nonempty :=
  let ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
  ⟨a * b, mem_setMulPow_two_iff.mpr ⟨a, b, rfl⟩, hab⟩

/-- Every $3$-nilpotent semigroup is nontrivial. -/
theorem IsThreeNilpotent.nontrivial (hS : IsThreeNilpotent S) : Nontrivial S :=
  let ⟨a, b, hab⟩ := hS.exists_mul_ne_zero
  ⟨⟨a * b, hS.zero, hab⟩⟩

/-- Elements outside $S^2$ are precisely the indecomposable elements of $S$. -/
theorem mem_compl_setMulPow_two_iff_isIndecomposable {x : S} :
    x ∈ (setMulPow (Set.univ : Set S) 2)ᶜ ↔ IsIndecomposable x := by
  rw [Set.mem_compl_iff, mem_setMulPow_two_iff, isIndecomposable_iff]

/-- In a $3$-nilpotent semigroup, `X := (setMulPow Set.univ 2)ᶜ` generates `S`. -/
theorem IsThreeNilpotent.closure_compl_setMulPow_two (hS : IsThreeNilpotent S) :
    Subsemigroup.closure (setMulPow (Set.univ : Set S) 2)ᶜ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  by_cases hy : y ∈ setMulPow (Set.univ : Set S) 2
  · by_cases hy0 : y = hS.zero
    · subst hy0
      obtain ⟨u, v, huv⟩ := hS.exists_mul_ne_zero
      have hu : u ∈ (setMulPow (Set.univ : Set S) 2)ᶜ := fun h ↦ huv (hS.mul_eq_zero_of_mem_left h)
      have hv : v ∈ (setMulPow (Set.univ : Set S) 2)ᶜ := fun h ↦ huv (hS.mul_eq_zero_of_mem_right h)
      rw [← hS.mul_mul_eq_zero u v u]
      exact (Subsemigroup.closure _).mul_mem ((Subsemigroup.closure _).mul_mem
        (Subsemigroup.subset_closure hu) (Subsemigroup.subset_closure hv))
        (Subsemigroup.subset_closure hu)
    · rcases mem_setMulPow_two_iff.mp hy with ⟨a, b, rfl⟩
      have ha : a ∈ (setMulPow (Set.univ : Set S) 2)ᶜ := fun h ↦ hy0 (hS.mul_eq_zero_of_mem_left h)
      have hb : b ∈ (setMulPow (Set.univ : Set S) 2)ᶜ := fun h ↦ hy0 (hS.mul_eq_zero_of_mem_right h)
      exact (Subsemigroup.closure _).mul_mem (Subsemigroup.subset_closure ha)
        (Subsemigroup.subset_closure hb)
  · exact Subsemigroup.subset_closure hy

/-- Every generating set of a semigroup $S$ contains all indecomposable elements `(S²)ᶜ`. -/
theorem compl_setMulPow_two_subset_of_closure_eq_top {G : Set S}
    (hG : Subsemigroup.closure G = ⊤) : (setMulPow (Set.univ : Set S) 2)ᶜ ⊆ G := by
  intro x hx
  have hmem : x ∈ Subsemigroup.closure G := hG ▸ Subsemigroup.mem_top x
  induction hmem using Subsemigroup.closure_induction with
  | mem _ hy => exact hy
  | mul a b _ _ _ _ => exact (hx (mem_setMulPow_two_iff.mpr ⟨a, b, rfl⟩)).elim

/-- In a $3$-nilpotent semigroup, a subset `G` generates `S` iff `(S²)ᶜ ⊆ G`. -/
theorem IsThreeNilpotent.closure_eq_top_iff_compl_subset (hS : IsThreeNilpotent S) {G : Set S} :
    Subsemigroup.closure G = ⊤ ↔ (setMulPow (Set.univ : Set S) 2)ᶜ ⊆ G :=
  ⟨compl_setMulPow_two_subset_of_closure_eq_top, fun h ↦
    eq_top_iff.mpr (hS.closure_compl_setMulPow_two ▸ Subsemigroup.closure_mono h)⟩

/-- A two-sided ideal $I \subsetneq S$ is *maximal proper* if no two-sided ideal strictly lies
between $I$ and $S$. -/
@[expose] def IsMaximalTwoSidedIdeal (I : Set S) : Prop :=
  IsTwoSidedIdeal I ∧ I ≠ Set.univ ∧ ∀ J : Set S, IsTwoSidedIdeal J → I ⊂ J → J = Set.univ

/-- Definitional unfolding of `Semigroup.IsMaximalTwoSidedIdeal`. -/
lemma isMaximalTwoSidedIdeal_def (I : Set S) : IsMaximalTwoSidedIdeal I =
    (IsTwoSidedIdeal I ∧ I ≠ Set.univ ∧ ∀ J : Set S, IsTwoSidedIdeal J → I ⊂ J → J = Set.univ) :=
  rfl

/-- Logical characterization of maximal proper two-sided ideals. -/
@[simp, grind =] theorem isMaximalTwoSidedIdeal_iff {I : Set S} : IsMaximalTwoSidedIdeal I ↔
    IsTwoSidedIdeal I ∧ I ≠ Set.univ ∧ ∀ J : Set S, IsTwoSidedIdeal J → I ⊂ J → J = Set.univ :=
  Iff.rfl

/-- For any indecomposable element `x ∉ S²`, `{x}ᶜ` is a maximal proper two-sided ideal. -/
theorem isMaximalTwoSidedIdeal_compl_singleton_of_notMem {x : S}
    (hx : x ∉ setMulPow (Set.univ : Set S) 2) : IsMaximalTwoSidedIdeal ({x}ᶜ : Set S) := by
  classical
  refine ⟨⟨fun s y _ hxy ↦ hx (mem_setMulPow_two_iff.mpr ⟨s, y, hxy⟩),
    fun y s _ hys ↦ hx (mem_setMulPow_two_iff.mpr ⟨y, s, hys⟩)⟩,
    fun h ↦ (h ▸ trivial : x ∈ ({x}ᶜ : Set S)) rfl, fun J _ hIJ ↦ ?_⟩
  rcases Set.ssubset_iff_subset_ne.mp hIJ with ⟨hsub, _⟩
  obtain ⟨y, hyJ, hyI⟩ := Set.exists_of_ssubset hIJ
  have hyx : y = x := not_not.mp hyI
  subst hyx
  exact Set.eq_univ_iff_forall.mpr fun z ↦ if hzx : z = y then hzx ▸ hyJ else hsub hzx

/-- In a $3$-nilpotent semigroup, every maximal proper two-sided ideal has the form `{x}ᶜ` for
some indecomposable generator `x ∈ (S²)ᶜ`. -/
theorem IsThreeNilpotent.exists_eq_compl_singleton_of_isMaximalTwoSidedIdeal
    (hS : IsThreeNilpotent S) {I : Set S} (hI : IsMaximalTwoSidedIdeal I) :
    ∃ x ∈ (setMulPow (Set.univ : Set S) 2)ᶜ, I = ({x}ᶜ : Set S) := by
  have hnot : ¬ (setMulPow (Set.univ : Set S) 2)ᶜ ⊆ I := fun hsub ↦
    hI.2.1 (Set.eq_univ_iff_forall.mpr fun y ↦ by
      have hy : y ∈ Subsemigroup.closure (setMulPow (Set.univ : Set S) 2)ᶜ :=
        hS.closure_compl_setMulPow_two ▸ Subsemigroup.mem_top y
      induction hy using Subsemigroup.closure_induction with
      | mem _ hz => exact hsub hz
      | mul _ b _ _ ha _ => exact hI.1.mul_right ha b)
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨x, hxX, hxI⟩
  refine ⟨x, hxX, ?_⟩
  have hsub : I ⊆ ({x}ᶜ : Set S) := fun _ hy hyx ↦ hxI (hyx ▸ hy)
  by_contra hne
  exact (isMaximalTwoSidedIdeal_compl_singleton_of_notMem hxX).2.1
    (hI.2.2 ({x}ᶜ : Set S) (isMaximalTwoSidedIdeal_compl_singleton_of_notMem hxX).1
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))

/-- Classification of maximal proper two-sided ideals in a $3$-nilpotent semigroup. -/
theorem IsThreeNilpotent.isMaximalTwoSidedIdeal_iff_exists_eq_compl_singleton
    (hS : IsThreeNilpotent S) {I : Set S} :
    IsMaximalTwoSidedIdeal I ↔ ∃ x ∈ (setMulPow (Set.univ : Set S) 2)ᶜ, I = ({x}ᶜ : Set S) :=
  ⟨hS.exists_eq_compl_singleton_of_isMaximalTwoSidedIdeal,
   fun ⟨_, hx, hI⟩ ↦ hI ▸ isMaximalTwoSidedIdeal_compl_singleton_of_notMem hx⟩

/-- In a $3$-nilpotent semigroup, the intersection of all maximal proper two-sided ideals is
$S^2$. -/
theorem IsThreeNilpotent.sInter_isMaximalTwoSidedIdeal (hS : IsThreeNilpotent S) :
    ⋂₀ {I : Set S | IsMaximalTwoSidedIdeal I} = setMulPow (Set.univ : Set S) 2 := by
  ext z
  simp only [Set.mem_sInter, Set.mem_ofPred_eq,
    hS.isMaximalTwoSidedIdeal_iff_exists_eq_compl_singleton]
  refine ⟨fun hz ↦ by_contra fun hznot ↦ (hz ({z}ᶜ) ⟨z, hznot, rfl⟩) rfl,
    fun hz _ ⟨_, hx, hI⟩ ↦ ?_⟩
  subst hI
  exact fun hzx ↦ hx (hzx ▸ hz)

end ThreeNilpotentStructure

/-! ### 2. Canonical Construction `ThreeNilpExt X K m` and Universal Representation -/

/-- Canonical semigroup with zero $N(X, K, m)$ built from a generator set `X`, a nonzero product
set `K`, and a multiplication table `m : X × X → Option K`. -/
@[ext] structure ThreeNilpExt (X : Type*) (K : Type*) (m : X × X → Option K) where
  /-- Underlying tagged element in `Option (X ⊕ K)`. -/
  val : Option (X ⊕ K)

namespace ThreeNilpExt

section BasicAPI

variable {X K : Type*} {m : X × X → Option K}

/-- Canonical bijection between `ThreeNilpExt X K m` and `Option (X ⊕ K)`. -/
@[expose] def equivOption (X K : Type*) (m : X × X → Option K) :
    ThreeNilpExt X K m ≃ Option (X ⊕ K) :=
  ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Applying `equivOption` returns the underlying `Option (X ⊕ K)` value. -/
@[simp, grind =] theorem equivOption_apply (a : ThreeNilpExt X K m) :
    equivOption X K m a = a.val := rfl

/-- Applying `(equivOption X K m).symm` wraps an `Option (X ⊕ K)` value in `ThreeNilpExt.mk`. -/
@[simp, grind =] theorem equivOption_symm_apply (o : Option (X ⊕ K)) :
    (equivOption X K m).symm o = ⟨o⟩ := rfl

instance instDecidableEq [DecidableEq X] [DecidableEq K] :
    DecidableEq (ThreeNilpExt X K m) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ThreeNilpExt.ext_iff.symm

instance instFintype [Fintype X] [Fintype K] : Fintype (ThreeNilpExt X K m) :=
  Fintype.ofEquiv (Option (X ⊕ K)) (equivOption X K m).symm

instance instFinite [Finite X] [Finite K] : Finite (ThreeNilpExt X K m) := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite K; exact Fintype.finite inferInstance

/-- The absorbing zero element of `ThreeNilpExt X K m`. -/
@[expose] def zero : ThreeNilpExt X K m := ⟨none⟩

/-- Embedding of a generator `x : X` into `ThreeNilpExt X K m`. -/
@[expose] def gen (x : X) : ThreeNilpExt X K m := ⟨some (Sum.inl x)⟩

/-- Embedding of a nonzero product element `k : K` into `ThreeNilpExt X K m`. -/
@[expose] def prod (k : K) : ThreeNilpExt X K m := ⟨some (Sum.inr k)⟩

/-- Underlying value of `ThreeNilpExt.zero`. -/
theorem val_zero : (zero : ThreeNilpExt X K m).val = none := rfl

/-- Underlying value of `ThreeNilpExt.gen x`. -/
@[simp, grind =] theorem val_gen (x : X) :
    (gen x : ThreeNilpExt X K m).val = some (Sum.inl x) := rfl

/-- Underlying value of `ThreeNilpExt.prod k`. -/
@[simp, grind =] theorem val_prod (k : K) :
    (prod k : ThreeNilpExt X K m).val = some (Sum.inr k) := rfl

/-- Semigroup-with-zero structure on `ThreeNilpExt X K m`. -/
instance instSemigroupWithZero : SemigroupWithZero (ThreeNilpExt X K m) where
  mul a b := ⟨a.val.bind fun sa ↦ sa.elim
    (fun x ↦ b.val.bind fun sb ↦ sb.elim (fun y ↦ (m (x, y)).map Sum.inr) fun _ ↦ none)
    fun _ ↦ none⟩
  zero := zero
  zero_mul _ := rfl
  mul_zero a := by rcases a with ⟨_ | _ | _⟩ <;> rfl
  mul_assoc a b c := by
    apply ThreeNilpExt.ext
    rcases a with ⟨_ | x | k⟩ <;> rcases b with ⟨_ | y | l⟩ <;> rcases c with ⟨_ | z | r⟩ <;>
      dsimp only [HMul.hMul, Mul.mul] <;>
      simp only [Option.bind_none, Option.bind_some, Sum.elim_inl, Sum.elim_inr] <;>
      first
      | (cases m (x, y) <;> cases m (y, z) <;> simp only [Option.bind_none, Option.bind_some,
          Option.map_none, Option.map_some, Sum.elim_inr])
      | (cases m (x, y) <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
          Option.map_some, Sum.elim_inr])

/-- `ThreeNilpExt.zero` coincides with the `0` element of `SemigroupWithZero`. -/
@[simp] theorem zero_eq : (zero : ThreeNilpExt X K m) = 0 := rfl

/-- Underlying value of `0 : ThreeNilpExt X K m`. -/
@[simp, grind =] theorem val_zero_eq : (0 : ThreeNilpExt X K m).val = none := rfl

/-- Exhaustive case-splitting eliminator for `ThreeNilpExt X K m` into `0`, `gen x`, `prod k`. -/
@[elab_as_elim] protected theorem cases {C : ThreeNilpExt X K m → Prop} (a : ThreeNilpExt X K m)
    (h0 : C 0) (hgen : ∀ x : X, C (gen x)) (hprod : ∀ k : K, C (prod k)) : C a := by
  rcases a with ⟨_ | x | k⟩ <;> [exact h0; exact hgen x; exact hprod k]

/-- Product of two generators in `ThreeNilpExt X K m`. -/
@[simp, grind =] theorem gen_mul_gen (x y : X) :
    (gen x : ThreeNilpExt X K m) * gen y = Option.elim (m (x, y)) 0 prod := by
  apply ThreeNilpExt.ext
  change ((some (Sum.inl x) : Option (X ⊕ K)).bind fun sa ↦ sa.elim
    (fun a ↦ (some (Sum.inl y) : Option (X ⊕ K)).bind fun sb ↦
      sb.elim (fun b ↦ (m (a, b)).map Sum.inr) fun _ ↦ none) fun _ ↦ none) = _
  simp only [Option.bind_some, Sum.elim_inl]; cases m (x, y) <;> rfl

/-- Product of two generators when the table entry is `none`. -/
theorem gen_mul_gen_of_eq_none {x y : X} (h : m (x, y) = none) :
    (gen x : ThreeNilpExt X K m) * gen y = 0 := by rw [gen_mul_gen, h]; rfl

/-- Product of two generators when the table entry is `some k`. -/
theorem gen_mul_gen_of_eq_some {x y : X} {k : K} (h : m (x, y) = some k) :
    (gen x : ThreeNilpExt X K m) * gen y = prod k := by rw [gen_mul_gen, h]; rfl

/-- Left multiplication by `prod k` annihilates every element. -/
@[simp, grind =] theorem prod_mul (k : K) (b : ThreeNilpExt X K m) :
    (prod k : ThreeNilpExt X K m) * b = 0 := by
  apply ThreeNilpExt.ext
  change ((some (Sum.inr k) : Option (X ⊕ K)).bind fun sa ↦ sa.elim
    (fun a ↦ b.val.bind fun sb ↦ sb.elim (fun y ↦ (m (a, y)).map Sum.inr) fun _ ↦ none)
    fun _ ↦ none) = none
  simp only [Option.bind_some, Sum.elim_inr]

/-- Right multiplication by `prod k` annihilates every element. -/
@[simp, grind =] theorem mul_prod (a : ThreeNilpExt X K m) (k : K) :
    a * (prod k : ThreeNilpExt X K m) = 0 := by
  induction a using ThreeNilpExt.cases with
  | h0 => simp
  | hgen x =>
    apply ThreeNilpExt.ext
    change ((some (Sum.inl x) : Option (X ⊕ K)).bind fun sa ↦ sa.elim
      (fun a ↦ (some (Sum.inr k) : Option (X ⊕ K)).bind fun sb ↦
        sb.elim (fun y ↦ (m (a, y)).map Sum.inr) fun _ ↦ none) fun _ ↦ none) = none
    simp only [Option.bind_some, Sum.elim_inl, Sum.elim_inr]
  | hprod _ => simp

/-- Injectivity of `ThreeNilpExt.gen`. -/
@[simp, grind =] theorem gen_inj {x y : X} : (gen x : ThreeNilpExt X K m) = gen y ↔ x = y :=
  ⟨fun h ↦ by injection (congrArg val h) with hsum; exact Sum.inl.inj hsum, fun h ↦ h ▸ rfl⟩

/-- Injectivity of `ThreeNilpExt.prod`. -/
@[simp, grind =] theorem prod_inj {k₁ k₂ : K} :
    (prod k₁ : ThreeNilpExt X K m) = prod k₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ by injection (congrArg val h) with hsum; exact Sum.inr.inj hsum, fun h ↦ h ▸ rfl⟩

/-- Generators in `ThreeNilpExt` are nonzero. -/
@[simp] theorem gen_ne_zero (x : X) : (gen x : ThreeNilpExt X K m) ≠ 0 := fun h ↦ by
  have h1 : (some (Sum.inl x) : Option (X ⊕ K)) = none := by rw [← val_gen x, h, val_zero_eq]
  cases h1

/-- Zero is distinct from every generator in `ThreeNilpExt`. -/
@[simp] theorem zero_ne_gen (x : X) : (0 : ThreeNilpExt X K m) ≠ gen x := (gen_ne_zero x).symm

/-- Product elements in `ThreeNilpExt` are nonzero. -/
@[simp] theorem prod_ne_zero (k : K) : (prod k : ThreeNilpExt X K m) ≠ 0 := fun h ↦ by
  have h1 : (some (Sum.inr k) : Option (X ⊕ K)) = none := by rw [← val_prod k, h, val_zero_eq]
  cases h1

/-- Zero is distinct from every product element in `ThreeNilpExt`. -/
@[simp] theorem zero_ne_prod (k : K) : (0 : ThreeNilpExt X K m) ≠ prod k := (prod_ne_zero k).symm

/-- Generators and product elements in `ThreeNilpExt` are disjoint. -/
@[simp] theorem gen_ne_prod (x : X) (k : K) : (gen x : ThreeNilpExt X K m) ≠ prod k := by
  intro h; have h1 := congrArg val h; injection h1 with h2; exact Sum.inl_ne_inr h2

/-- Product elements and generators in `ThreeNilpExt` are disjoint. -/
@[simp] theorem prod_ne_gen (k : K) (x : X) : (prod k : ThreeNilpExt X K m) ≠ gen x :=
  (gen_ne_prod x k).symm

/-- Every triple product in `ThreeNilpExt X K m` equals `0`. -/
theorem mul_mul_eq_zero (a b c : ThreeNilpExt X K m) : a * b * c = 0 := by
  induction a using ThreeNilpExt.cases with
  | h0 => simp
  | hgen x =>
    induction b using ThreeNilpExt.cases with
    | h0 => simp
    | hgen y => cases h : m (x, y) <;> simp [h]
    | hprod _ => simp
  | hprod _ => simp

/-- `ThreeNilpExt X K m` is $3$-nilpotent iff `∃ x y : X, m (x, y) ≠ none`. -/
theorem isThreeNilpotent_iff :
    IsThreeNilpotent (ThreeNilpExt X K m) ↔ ∃ x y : X, m (x, y) ≠ none := by
  rw [isThreeNilpotent_iff_mulZeroClass]
  refine ⟨fun ⟨_, a, b, hab⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ⟨mul_mul_eq_zero, gen x, gen y, ?_⟩⟩
  · induction a using ThreeNilpExt.cases with
    | h0 => simp at hab
    | hgen x =>
      induction b using ThreeNilpExt.cases with
      | h0 => simp at hab
      | hgen y => exact ⟨x, y, fun h ↦ hab (by simp [h])⟩
      | hprod _ => simp at hab
    | hprod _ => simp at hab
  · cases h : m (x, y) with
    | none => exact (hxy h).elim
    | some _ => simp [h]

end BasicAPI

section UniversalRepresentation

/-- Multiplication table extracted from a $3$-nilpotent semigroup `S`. -/
@[expose] noncomputable def repMap {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S) :
    {x : S // x ∉ setMulPow (Set.univ : Set S) 2} ×
      {x : S // x ∉ setMulPow (Set.univ : Set S) 2} →
      Option {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero} := fun p ↦ by
  classical
  exact if h : p.1.val * p.2.val = hS.zero then none
    else some ⟨p.1.val * p.2.val, mem_setMulPow_two_iff.mpr ⟨p.1.val, p.2.val, rfl⟩, h⟩

/-- `repMap` evaluates to `none` when the product in `S` is `hS.zero`. -/
@[simp] theorem repMap_of_eq_zero {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    {x y : {x : S // x ∉ setMulPow (Set.univ : Set S) 2}} (h : x.val * y.val = hS.zero) :
    repMap hS (x, y) = none := by classical simp [repMap, h]

/-- `repMap` evaluates to `some` when the product in `S` differs from `hS.zero`. -/
@[simp] theorem repMap_of_ne_zero {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    {x y : {x : S // x ∉ setMulPow (Set.univ : Set S) 2}} (h : x.val * y.val ≠ hS.zero) :
    repMap hS (x, y) = some ⟨x.val * y.val, mem_setMulPow_two_iff.mpr ⟨x.val, y.val, rfl⟩, h⟩ := by
  classical simp [repMap, h]

/-- Universal representation: every $3$-nilpotent semigroup `S` is isomorphic to
`ThreeNilpExt X K (repMap hS)` on `X = (S²)ᶜ` and `K = S² \ {hS.zero}`. -/
@[expose] noncomputable def ofThreeNilpotentEquiv {S : Type*} [Semigroup S]
    (hS : IsThreeNilpotent S) :
    S ≃* ThreeNilpExt {x : S // x ∉ setMulPow (Set.univ : Set S) 2}
      {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero} (repMap hS) := by
  classical
  let toF : ThreeNilpExt {x : S // x ∉ setMulPow (Set.univ : Set S) 2}
      {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero} (repMap hS) → S :=
    fun w ↦ match w.val with
      | none => hS.zero | some (Sum.inl x) => x.val | some (Sum.inr k) => k.val
  let invF : S → ThreeNilpExt {x : S // x ∉ setMulPow (Set.univ : Set S) 2}
      {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero} (repMap hS) :=
    fun s ↦ if hs : s ∈ setMulPow (Set.univ : Set S) 2 then
        if h0 : s = hS.zero then 0 else prod ⟨s, hs, h0⟩
      else gen ⟨s, hs⟩
  let e : ThreeNilpExt {x : S // x ∉ setMulPow (Set.univ : Set S) 2}
      {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero} (repMap hS) ≃ S :=
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        induction w using ThreeNilpExt.cases with
        | h0 => simp [toF, invF, hS.zero_mem_setMulPow_two]
        | hgen x => simp [toF, invF, x.property]
        | hprod k => simp [toF, invF, k.property.1, k.property.2]
      right_inv := fun s ↦ by
        by_cases hs : s ∈ setMulPow (Set.univ : Set S) 2
        · by_cases h0 : s = hS.zero
          · subst h0; simp [toF, invF, hs]
          · simp [toF, invF, hs, h0, prod]
        · simp [toF, invF, hs, gen] }
  have hmul : ∀ u v, e (u * v) = e u * e v := fun u v ↦ by
    have he0 : e 0 = hS.zero := rfl
    have hegen : ∀ x, e (gen x) = x.val := fun _ ↦ rfl
    have heprod : ∀ k, e (prod k) = k.val := fun _ ↦ rfl
    induction u using ThreeNilpExt.cases with
    | h0 => simp [he0, hS.zero_mul]
    | hgen x =>
      induction v using ThreeNilpExt.cases with
      | h0 => simp [he0, hS.mul_zero]
      | hgen y => by_cases hxy : x.val * y.val = hS.zero <;> simp [hxy, he0, hegen, heprod]
      | hprod k => simp [he0, hegen, heprod, hS.mul_eq_zero_of_mem_right k.property.1]
    | hprod k => simp [he0, heprod, hS.mul_eq_zero_of_mem_left k.property.1]
  exact (MulEquiv.mk e hmul).symm

/-- `ofThreeNilpotentEquiv hS` maps `hS.zero` to `0`. -/
@[simp] theorem ofThreeNilpotentEquiv_zero {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S) :
    ofThreeNilpotentEquiv hS hS.zero = 0 := (MulEquiv.symm_apply_eq _).mpr rfl

/-- `ofThreeNilpotentEquiv hS` maps an indecomposable element `x` to `gen x`. -/
@[simp] theorem ofThreeNilpotentEquiv_gen {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    (x : {x : S // x ∉ setMulPow (Set.univ : Set S) 2}) :
    ofThreeNilpotentEquiv hS x.val = gen x := (MulEquiv.symm_apply_eq _).mpr rfl

/-- `ofThreeNilpotentEquiv hS` maps a nonzero product element `k` to `prod k`. -/
@[simp] theorem ofThreeNilpotentEquiv_prod {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    (k : {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero}) :
    ofThreeNilpotentEquiv hS k.val = prod k := (MulEquiv.symm_apply_eq _).mpr rfl

/-- `(ofThreeNilpotentEquiv hS).symm` maps `0` to `hS.zero`. -/
@[simp] theorem ofThreeNilpotentEquiv_symm_zero {S : Type*} [Semigroup S]
    (hS : IsThreeNilpotent S) : (ofThreeNilpotentEquiv hS).symm 0 = hS.zero := rfl

/-- `(ofThreeNilpotentEquiv hS).symm` maps `gen x` to `x.1`. -/
@[simp] theorem ofThreeNilpotentEquiv_symm_gen {S : Type*} [Semigroup S] (hS : IsThreeNilpotent S)
    (x : {x : S // x ∉ setMulPow (Set.univ : Set S) 2}) :
    (ofThreeNilpotentEquiv hS).symm (gen x) = x.val := rfl

/-- `(ofThreeNilpotentEquiv hS).symm` maps `prod k` to `k.1`. -/
@[simp] theorem ofThreeNilpotentEquiv_symm_prod {S : Type*} [Semigroup S]
    (hS : IsThreeNilpotent S) (k : {k : S // k ∈ setMulPow (Set.univ : Set S) 2 ∧ k ≠ hS.zero}) :
    (ofThreeNilpotentEquiv hS).symm (prod k) = k.val := rfl

/-- Opposite isomorphism `(ThreeNilpExt X K m)ᵐᵒᵖ ≃* ThreeNilpExt X K (fun p ↦ m (p.2, p.1))`. -/
@[expose] def mulOppositeEquiv (X K : Type*) (m : X × X → Option K) :
    (ThreeNilpExt X K m)ᵐᵒᵖ ≃* ThreeNilpExt X K (fun p ↦ m (p.2, p.1)) where
  toFun u := ⟨u.unop.val⟩
  invFun v := MulOpposite.op ⟨v.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' u v := by
    obtain ⟨a⟩ := u; obtain ⟨b⟩ := v; apply ThreeNilpExt.ext
    change (b * a).val = (⟨a.val⟩ * ⟨b.val⟩ : ThreeNilpExt X K (fun p ↦ m (p.2, p.1))).val
    have hval0 :
        (⟨(0 : ThreeNilpExt X K m).val⟩ : ThreeNilpExt X K (fun p ↦ m (p.2, p.1))) = 0 := rfl
    have hvalg : ∀ x, (⟨(gen x : ThreeNilpExt X K m).val⟩ :
        ThreeNilpExt X K (fun p ↦ m (p.2, p.1))) = gen x := fun _ ↦ rfl
    have hvalp : ∀ k, (⟨(prod k : ThreeNilpExt X K m).val⟩ :
        ThreeNilpExt X K (fun p ↦ m (p.2, p.1))) = prod k := fun _ ↦ rfl
    induction a using ThreeNilpExt.cases <;> induction b using ThreeNilpExt.cases <;>
      simp only [hval0, hvalg, hvalp, mul_zero, zero_mul, prod_mul, mul_prod, gen_mul_gen] <;>
      try rfl
    cases m (_, _) <;> rfl

/-- Applying `mulOppositeEquiv` unwraps the `MulOpposite` tag. -/
@[simp, grind =] theorem mulOppositeEquiv_apply (X K : Type*) (m : X × X → Option K)
    (u : (ThreeNilpExt X K m)ᵐᵒᵖ) : mulOppositeEquiv X K m u = ⟨u.unop.val⟩ := rfl

/-- Applying `(mulOppositeEquiv X K m).symm` wraps the underlying value in `MulOpposite.op`. -/
@[simp, grind =] theorem mulOppositeEquiv_symm_apply (X K : Type*) (m : X × X → Option K)
    (v : ThreeNilpExt X K (fun p ↦ m (p.2, p.1))) :
    (mulOppositeEquiv X K m).symm v = MulOpposite.op ⟨v.val⟩ := rfl

end UniversalRepresentation

end ThreeNilpExt

/-! ### 3. Rigidity and Semirigidity -/

section Rigidity

/-- A semigroup $S$ is *rigid* if its automorphism group `S ≃* S` is trivial. -/
@[expose] def IsRigid (S : Type*) [Semigroup S] : Prop := Subsingleton (S ≃* S)

/-- Definitional unfolding of `Semigroup.IsRigid`. -/
lemma isRigid_def (S : Type*) [Semigroup S] : IsRigid S = Subsingleton (S ≃* S) := rfl

/-- Characterization of rigidity as `Subsingleton (S ≃* S)`. -/
@[simp, grind =] theorem isRigid_iff {S : Type*} [Semigroup S] :
    IsRigid S ↔ Subsingleton (S ≃* S) := Iff.rfl

/-- A semigroup $S$ is rigid iff every automorphism of $S$ equals `MulEquiv.refl S`. -/
theorem isRigid_iff_forall_eq_refl {S : Type*} [Semigroup S] :
    IsRigid S ↔ ∀ φ : S ≃* S, φ = MulEquiv.refl S :=
  ⟨fun h φ ↦ h.elim φ (MulEquiv.refl S), fun h ↦ ⟨fun φ ψ ↦ (h φ).trans (h ψ).symm⟩⟩

/-- A semigroup $S$ is *semirigid* if every automorphism of $S$ fixes $S^2$ pointwise. -/
@[expose] def IsSemirigid (S : Type*) [Semigroup S] : Prop :=
  ∀ φ : S ≃* S, ∀ z ∈ setMulPow (Set.univ : Set S) 2, φ z = z

/-- Definitional unfolding of `Semigroup.IsSemirigid`. -/
lemma isSemirigid_def (S : Type*) [Semigroup S] :
    IsSemirigid S = ∀ φ : S ≃* S, ∀ z ∈ setMulPow (Set.univ : Set S) 2, φ z = z := rfl

/-- Characterization of semirigidity as pointwise fixing of $S^2$ by all automorphisms. -/
@[simp, grind =] theorem isSemirigid_iff {S : Type*} [Semigroup S] :
    IsSemirigid S ↔ ∀ φ : S ≃* S, ∀ z ∈ setMulPow (Set.univ : Set S) 2, φ z = z := Iff.rfl

/-- Semirigidity is equivalent to every automorphism fixing all binary products `a * b`. -/
theorem isSemirigid_iff_forall_mul_eq {S : Type*} [Semigroup S] :
    IsSemirigid S ↔ ∀ φ : S ≃* S, ∀ a b : S, φ (a * b) = a * b := by
  simp only [isSemirigid_iff, mem_setMulPow_two_iff]
  exact ⟨fun h φ a b ↦ h φ (a * b) ⟨a, b, rfl⟩, fun h φ _ ⟨a, b, hab⟩ ↦ hab ▸ h φ a b⟩

/-- Every rigid semigroup is semirigid. -/
theorem IsRigid.isSemirigid {S : Type*} [Semigroup S] (hS : IsRigid S) : IsSemirigid S :=
  fun φ z _ ↦ by rw [isRigid_iff_forall_eq_refl.mp hS φ]; rfl

/-- Rigidity is preserved under multiplicative isomorphism. -/
theorem IsRigid.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsRigid S) : IsRigid T := by
  rw [isRigid_iff_forall_eq_refl] at hS ⊢; intro ψ
  have hconj : (e.trans ψ).trans e.symm = MulEquiv.refl S := hS _
  ext y; simpa using congrArg e (DFunLike.congr_fun hconj (e.symm y))

/-- Rigidity is invariant under multiplicative isomorphism. -/
theorem isRigid_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsRigid S ↔ IsRigid T := ⟨IsRigid.of_mulEquiv e, IsRigid.of_mulEquiv e.symm⟩

/-- Rigidity is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isRigid_mulOpposite_iff {S : Type*} [Semigroup S] : IsRigid Sᵐᵒᵖ ↔ IsRigid S :=
  Equiv.subsingleton_congr (MulEquiv.op (α := S) (β := S)).symm

/-- Semirigidity is preserved under multiplicative isomorphism. -/
theorem IsSemirigid.of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsSemirigid S) : IsSemirigid T := by
  rw [isSemirigid_iff_forall_mul_eq] at hS ⊢; intro ψ a b
  simpa [map_mul] using congrArg e (hS ((e.trans ψ).trans e.symm) (e.symm a) (e.symm b))

/-- Semirigidity is invariant under multiplicative isomorphism. -/
theorem isSemirigid_mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsSemirigid S ↔ IsSemirigid T := ⟨IsSemirigid.of_mulEquiv e, IsSemirigid.of_mulEquiv e.symm⟩

/-- Semirigidity is invariant under passing to the opposite semigroup `Sᵐᵒᵖ`. -/
theorem isSemirigid_mulOpposite_iff {S : Type*} [Semigroup S] :
    IsSemirigid Sᵐᵒᵖ ↔ IsSemirigid S := by
  simp only [isSemirigid_iff_forall_mul_eq, MulOpposite.op_surjective.forall]
  constructor
  · intro h φ a b; exact MulOpposite.op_injective (h (MulEquiv.op φ) b a)
  · intro h ψ a b; obtain ⟨φ, rfl⟩ := MulEquiv.op.surjective ψ
    exact congrArg MulOpposite.op (h φ b a)

end Rigidity

/-! ### 4. Canonical `Fin n` Carrier Types, Actions, Quotients, Counts, and Witnesses -/

/-- The finite subtype of $3$-nilpotent semigroup structures on `Fin n`. -/
@[expose] def ThreeNilpSemigroup (n : ℕ) : Type :=
  {S : Semigroup (Fin n) // @IsThreeNilpotent (Fin n) S}

namespace ThreeNilpSemigroup

/-- Definitional unfolding of `Semigroup.ThreeNilpSemigroup`. -/
lemma def_eq (n : ℕ) :
    ThreeNilpSemigroup n = {S : Semigroup (Fin n) // @IsThreeNilpotent (Fin n) S} := rfl

/-- Extensionality for `ThreeNilpSemigroup n` via pointwise equality of multiplication. -/
@[ext] theorem ext {n : ℕ} {S₁ S₂ : ThreeNilpSemigroup n}
    (h : ∀ a b : Fin n, @Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) a b =
      @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) a b) : S₁ = S₂ :=
  Subtype.ext (Semigroup.ext (funext fun a ↦ funext fun b ↦ h a b))

/-- Finiteness of `ThreeNilpSemigroup n`. -/
instance instFinite (n : ℕ) : Finite (ThreeNilpSemigroup n) :=
  have : Finite (Semigroup (Fin n)) :=
    Finite.of_injective (fun S : Semigroup (Fin n) ↦ (@Semigroup.toMul (Fin n) S).mul)
      fun _ _ h ↦ Semigroup.ext h
  Subtype.finite

/-- Relabeling action of `Equiv.Perm (Fin n)` on `ThreeNilpSemigroup n`. -/
instance instMulActionPerm (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (ThreeNilpSemigroup n) where
  smul σ S :=
    let S' : Semigroup (Fin n) := @Semigroup.mk (Fin n)
      ⟨fun x y ↦ σ (@Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm x) (σ.symm y))⟩
      fun x y z ↦ congrArg σ (by
        change @Mul.mul (Fin n) (@Semigroup.toMul _ S.val)
            (σ.symm (σ (@Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm x) (σ.symm y))))
            (σ.symm z) =
          @Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm x)
            (σ.symm (σ (@Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm y) (σ.symm z))))
        simp only [Equiv.symm_apply_apply]; exact @Semigroup.mul_assoc (Fin n) S.val _ _ _)
    let e : @MulEquiv (Fin n) (Fin n) (@Semigroup.toMul _ S.val) (@Semigroup.toMul _ S') :=
      @MulEquiv.mk (Fin n) (Fin n) (@Semigroup.toMul _ S.val) (@Semigroup.toMul _ S') σ fun a b ↦
        congrArg σ (by
          change @Mul.mul (Fin n) (@Semigroup.toMul _ S.val) a b =
            @Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm (σ a)) (σ.symm (σ b))
          simp only [Equiv.symm_apply_apply])
    ⟨S', @IsThreeNilpotent.of_mulEquiv (Fin n) (Fin n) S.val S' e S.property⟩
  one_smul _ := ext fun _ _ ↦ rfl
  mul_smul _ _ _ := ext fun _ _ ↦ rfl

/-- Multiplication formula for the relabeling action `σ • S`. -/
theorem smul_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : ThreeNilpSemigroup n)
    (a b : Fin n) : @Mul.mul (Fin n) (@Semigroup.toMul _ (σ • S).val) a b =
      σ (@Mul.mul (Fin n) (@Semigroup.toMul _ S.val) (σ.symm a) (σ.symm b)) := rfl

/-- Two $3$-nilpotent semigroups on `Fin n` are multiplicatively isomorphic iff they lie in the
same `Equiv.Perm (Fin n)`-orbit. -/
theorem mulEquiv_iff_orbitRel {n : ℕ} {S₁ S₂ : ThreeNilpSemigroup n} :
    Nonempty (@MulEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul) ↔
      MulAction.orbitRel (Equiv.Perm (Fin n)) (ThreeNilpSemigroup n) S₁ S₂ := by
  rw [MulAction.orbitRel_apply]; constructor
  · rintro ⟨φ⟩
    let e : Fin n ≃ Fin n := @MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ
    refine ⟨e.symm, ext fun a b ↦ ?_⟩; rw [smul_mul]
    have hmul : @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) (e a) (e b) =
        e (@Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) a b) :=
      (@MulEquiv.map_mul' (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ a b).symm
    exact (congrArg e.symm hmul).trans (e.left_inv _)
  · rintro ⟨σ, rfl⟩
    let e : @MulEquiv (Fin n) (Fin n) (@Semigroup.toMul _ S₂.val)
        (@Semigroup.toMul _ (σ • S₂).val) :=
      @MulEquiv.mk (Fin n) (Fin n) (@Semigroup.toMul _ S₂.val) (@Semigroup.toMul _ (σ • S₂).val) σ
        fun a b ↦ congrArg σ (by
          change @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) a b =
            @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) (σ.symm (σ a)) (σ.symm (σ b))
          simp only [Equiv.symm_apply_apply])
    exact ⟨@MulEquiv.symm (Fin n) (Fin n) (@Semigroup.toMul _ S₂.val)
      (@Semigroup.toMul _ (σ • S₂).val) e⟩

/-- Isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
abbrev IsoClass (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (ThreeNilpSemigroup n)

/-- Canonical quotient projection from `ThreeNilpSemigroup n` to `IsoClass n`. -/
@[expose] def isoMk {n : ℕ} (S : ThreeNilpSemigroup n) : IsoClass n := Quotient.mk'' S

/-- Definitional unfolding of `Semigroup.ThreeNilpSemigroup.isoMk`. -/
lemma isoMk_def {n : ℕ} (S : ThreeNilpSemigroup n) : isoMk S = Quotient.mk'' S := rfl

/-- Induction principle for `IsoClass n` along `isoMk`. -/
@[elab_as_elim] theorem isoClass_inductionOn {n : ℕ} {C : IsoClass n → Prop} (c : IsoClass n)
    (h : ∀ S : ThreeNilpSemigroup n, C (isoMk S)) : C c := Quotient.inductionOn c h

/-- Surjectivity of `isoMk`. -/
theorem isoMk_surjective (n : ℕ) : Function.Surjective (@isoMk n) := Quotient.mk''_surjective

/-- Equality in `IsoClass n` corresponds to existence of a multiplicative isomorphism. -/
theorem isoMk_eq_iff_mulEquiv {n : ℕ} {S₁ S₂ : ThreeNilpSemigroup n} :
    isoMk S₁ = isoMk S₂ ↔ Nonempty (@MulEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul) :=
  (Quotient.eq'').trans mulEquiv_iff_orbitRel.symm

/-- Opposite ($3$-nilpotent) semigroup on `Fin n`, reversing multiplication `(a, b) ↦ b * a`. -/
@[expose] def dual {n : ℕ} (S : ThreeNilpSemigroup n) : ThreeNilpSemigroup n :=
  let S' : Semigroup (Fin n) := @Semigroup.mk (Fin n)
    ⟨fun x y ↦ @Mul.mul (Fin n) (@Semigroup.toMul _ S.val) y x⟩
    fun x y z ↦ (@Semigroup.mul_assoc (Fin n) S.val z y x).symm
  let e : @MulEquiv (Fin n)ᵐᵒᵖ (Fin n) (@Semigroup.toMul _ (@MulOpposite.instSemigroup
      (Fin n) S.val))
      (@Semigroup.toMul _ S') :=
    @MulEquiv.mk (Fin n)ᵐᵒᵖ (Fin n) (@Semigroup.toMul _ (@MulOpposite.instSemigroup (Fin n) S.val))
      (@Semigroup.toMul _ S') MulOpposite.opEquiv.symm fun _ _ ↦ rfl
  ⟨S', @IsThreeNilpotent.of_mulEquiv (Fin n)ᵐᵒᵖ (Fin n) (@MulOpposite.instSemigroup (Fin n) S.val)
    S' e ((@isThreeNilpotent_mulOpposite_iff (Fin n) S.val).mpr S.property)⟩

/-- Multiplication formula for the opposite structure `dual S`. -/
theorem dual_mul {n : ℕ} (S : ThreeNilpSemigroup n) (a b : Fin n) :
    @Mul.mul (Fin n) (@Semigroup.toMul _ (dual S).val) a b =
      @Mul.mul (Fin n) (@Semigroup.toMul _ S.val) b a := rfl

/-- `dual` is an involution on `ThreeNilpSemigroup n`. -/
theorem dual_involutive (n : ℕ) : Function.Involutive (@dual n) := fun _ ↦ ext fun _ _ ↦ rfl

/-- Double duality reduces to the identity on `ThreeNilpSemigroup n`. -/
@[simp, grind =] theorem dual_dual {n : ℕ} (S : ThreeNilpSemigroup n) : dual (dual S) = S :=
  dual_involutive n S

/-- Relabeling commutes with passing to the opposite semigroup. -/
theorem smul_dual {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : ThreeNilpSemigroup n) :
    σ • dual S = dual (σ • S) := ext fun _ _ ↦ rfl

/-- Descended duality involution on isomorphism classes `IsoClass n`. -/
@[expose] def IsoClass.dual (n : ℕ) (c : IsoClass n) : IsoClass n :=
  Quotient.map' ThreeNilpSemigroup.dual
    (fun _ S₂ h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨σ, rfl⟩
      exact MulAction.orbitRel_apply.mpr ⟨σ, smul_dual σ S₂⟩) c

/-- Action of `IsoClass.dual` on a representative class `isoMk S`. -/
@[simp, grind =] theorem IsoClass.dual_mk {n : ℕ} (S : ThreeNilpSemigroup n) :
    IsoClass.dual n (isoMk S) = isoMk (ThreeNilpSemigroup.dual S) := rfl

/-- `IsoClass.dual n` is an involution on `IsoClass n`. -/
theorem IsoClass.dual_involutive (n : ℕ) : Function.Involutive (IsoClass.dual n) :=
  fun c ↦ isoClass_inductionOn c fun S ↦ by simp

/-- Double duality on `IsoClass n` reduces to the identity. -/
@[simp, grind =] theorem IsoClass.dual_dual {n : ℕ} (c : IsoClass n) :
    IsoClass.dual n (IsoClass.dual n c) = c := IsoClass.dual_involutive n c

/-- Equivalence classes of $3$-nilpotent semigroups on `Fin n` up to isomorphism and
anti-isomorphism (`Function.Involutive.OrbitQuotient`). -/
abbrev EquivClass (n : ℕ) : Type := (IsoClass.dual_involutive n).OrbitQuotient

/-- Canonical projection from `IsoClass n` to `EquivClass n`. -/
@[expose] def equivMk {n : ℕ} (c : IsoClass n) : EquivClass n :=
  (IsoClass.dual_involutive n).orbitMk c

/-- Dual isomorphism classes map to the same equivalence class under `equivMk`. -/
@[simp, grind =] theorem equivMk_dual {n : ℕ} (c : IsoClass n) :
    equivMk (IsoClass.dual n c) = equivMk c :=
  (IsoClass.dual_involutive n).orbitMk_apply_self c

/-- An isomorphism class `c : IsoClass n` is *self-dual* if `IsoClass.dual n c = c`. -/
@[expose] def IsSelfDualClass {n : ℕ} (c : IsoClass n) : Prop :=
  Function.IsAchiral (IsoClass.dual n) c

/-- Definitional unfolding of `Semigroup.ThreeNilpSemigroup.IsSelfDualClass`. -/
lemma isSelfDualClass_def {n : ℕ} (c : IsoClass n) :
    IsSelfDualClass c = Function.IsAchiral (IsoClass.dual n) c := rfl

/-- Self-duality of `c` means `IsoClass.dual n c = c`. -/
@[simp, grind =] theorem isSelfDualClass_iff {n : ℕ} {c : IsoClass n} :
    IsSelfDualClass c ↔ IsoClass.dual n c = c := Function.isAchiral_iff

/-- A class `isoMk S` is self-dual iff `dual S` is multiplicatively isomorphic to `S`. -/
theorem isSelfDualClass_mk_iff {n : ℕ} {S : ThreeNilpSemigroup n} :
    IsSelfDualClass (isoMk S) ↔
      Nonempty (@MulEquiv (Fin n) (Fin n) (dual S).val.toMul S.val.toMul) := by
  rw [isSelfDualClass_iff, IsoClass.dual_mk, isoMk_eq_iff_mulEquiv]

private def dualOppositeMulEquiv {n : ℕ} (S : ThreeNilpSemigroup n) :
    @MulEquiv (Fin n)ᵐᵒᵖ (Fin n) (@Semigroup.toMul _ (@MulOpposite.instSemigroup (Fin n) S.val))
      (@Semigroup.toMul _ (dual S).val) :=
  @MulEquiv.mk (Fin n)ᵐᵒᵖ (Fin n) (@Semigroup.toMul _ (@MulOpposite.instSemigroup (Fin n) S.val))
    (@Semigroup.toMul _ (dual S).val) MulOpposite.opEquiv.symm fun _ _ ↦ rfl

/-- Class-level rigidity predicate on `IsoClass n`. -/
@[expose] def IsRigidClass {n : ℕ} (c : IsoClass n) : Prop :=
  Quotient.liftOn' c (fun S ↦ @IsRigid (Fin n) S.val) fun S₁ S₂ h ↦ by
    obtain ⟨φ⟩ := mulEquiv_iff_orbitRel.mpr h
    exact propext (@isRigid_mulEquiv_iff (Fin n) (Fin n) S₁.val S₂.val φ)

/-- Rigidity of `isoMk S` coincides with rigidity of `S`. -/
@[simp, grind =] theorem isRigidClass_mk {n : ℕ} (S : ThreeNilpSemigroup n) :
    IsRigidClass (isoMk S) ↔ @IsRigid (Fin n) S.val := Iff.rfl

/-- Duality preserves and reflects class-level rigidity. -/
theorem isRigidClass_dual {n : ℕ} (c : IsoClass n) :
    IsRigidClass (IsoClass.dual n c) ↔ IsRigidClass c :=
  isoClass_inductionOn c fun S ↦ by
    simp only [IsoClass.dual_mk, isRigidClass_mk]
    exact (@isRigid_mulEquiv_iff (Fin n)ᵐᵒᵖ (Fin n) (@MulOpposite.instSemigroup (Fin n) S.val)
      (dual S).val (dualOppositeMulEquiv S)).symm.trans (@isRigid_mulOpposite_iff (Fin n) S.val)

/-- Class-level semirigidity predicate on `IsoClass n`. -/
@[expose] def IsSemirigidClass {n : ℕ} (c : IsoClass n) : Prop :=
  Quotient.liftOn' c (fun S ↦ @IsSemirigid (Fin n) S.val) fun S₁ S₂ h ↦ by
    obtain ⟨φ⟩ := mulEquiv_iff_orbitRel.mpr h
    exact propext (@isSemirigid_mulEquiv_iff (Fin n) (Fin n) S₁.val S₂.val φ)

/-- Semirigidity of `isoMk S` coincides with semirigidity of `S`. -/
@[simp, grind =] theorem isSemirigidClass_mk {n : ℕ} (S : ThreeNilpSemigroup n) :
    IsSemirigidClass (isoMk S) ↔ @IsSemirigid (Fin n) S.val := Iff.rfl

/-- Duality preserves and reflects class-level semirigidity. -/
theorem isSemirigidClass_dual {n : ℕ} (c : IsoClass n) :
    IsSemirigidClass (IsoClass.dual n c) ↔ IsSemirigidClass c :=
  isoClass_inductionOn c fun S ↦ by
    simp only [IsoClass.dual_mk, isSemirigidClass_mk]
    exact (@isSemirigid_mulEquiv_iff (Fin n)ᵐᵒᵖ (Fin n) (@MulOpposite.instSemigroup (Fin n) S.val)
      (dual S).val (dualOppositeMulEquiv S)).symm.trans (@isSemirigid_mulOpposite_iff (Fin n) S.val)

/-- Every rigid isomorphism class is semirigid. -/
theorem IsRigidClass.isSemirigidClass {n : ℕ} {c : IsoClass n} (hc : IsRigidClass c) :
    IsSemirigidClass c :=
  isoClass_inductionOn c (fun S h ↦ @IsRigid.isSemirigid (Fin n) S.val h) hc

/-- Equivalence-class-level rigidity predicate on `EquivClass n`. -/
@[expose] def IsRigidEquivClass {n : ℕ} (e : EquivClass n) : Prop :=
  Quotient.liftOn e IsRigidClass fun c₁ c₂ h ↦ by
    rcases (IsoClass.dual_involutive n).orbitRel_iff.mp h with rfl | rfl
    · rfl
    · exact propext (isRigidClass_dual c₁).symm

/-- Rigidity of `equivMk c` coincides with rigidity of `c`. -/
@[simp, grind =] theorem isRigidEquivClass_mk {n : ℕ} (c : IsoClass n) :
    IsRigidEquivClass (equivMk c) ↔ IsRigidClass c := by
  rw [equivMk, Function.Involutive.orbitMk_def]; rfl

/-- Equivalence-class-level semirigidity predicate on `EquivClass n`. -/
@[expose] def IsSemirigidEquivClass {n : ℕ} (e : EquivClass n) : Prop :=
  Quotient.liftOn e IsSemirigidClass fun c₁ c₂ h ↦ by
    rcases (IsoClass.dual_involutive n).orbitRel_iff.mp h with rfl | rfl
    · rfl
    · exact propext (isSemirigidClass_dual c₁).symm

/-- Semirigidity of `equivMk c` coincides with semirigidity of `c`. -/
@[simp, grind =] theorem isSemirigidEquivClass_mk {n : ℕ} (c : IsoClass n) :
    IsSemirigidEquivClass (equivMk c) ↔ IsSemirigidClass c := by
  rw [equivMk, Function.Involutive.orbitMk_def]; rfl

section Counts

/-- Total number `t(n)` of labeled $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def t (n : ℕ) : ℕ := Nat.card (ThreeNilpSemigroup n)

lemma t_def (n : ℕ) : t n = Nat.card (ThreeNilpSemigroup n) := rfl

/-- Number `r(n)` of rigid labeled $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def r (n : ℕ) : ℕ :=
  Nat.card {S : ThreeNilpSemigroup n // @IsRigid (Fin n) S.val}

lemma r_def (n : ℕ) : r n = Nat.card {S : ThreeNilpSemigroup n // @IsRigid (Fin n) S.val} := rfl

/-- Number `f(n)` of non-rigid (flexible) labeled $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def f (n : ℕ) : ℕ :=
  Nat.card {S : ThreeNilpSemigroup n // ¬ @IsRigid (Fin n) S.val}

lemma f_def (n : ℕ) : f n = Nat.card {S : ThreeNilpSemigroup n // ¬ @IsRigid (Fin n) S.val} := rfl

/-- Number `s(n)` of semirigid labeled $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def s (n : ℕ) : ℕ :=
  Nat.card {S : ThreeNilpSemigroup n // @IsSemirigid (Fin n) S.val}

lemma s_def (n : ℕ) : s n = Nat.card {S : ThreeNilpSemigroup n // @IsSemirigid (Fin n) S.val} := rfl

/-- Total number `t̄(n)` of isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def tBar (n : ℕ) : ℕ := Nat.card (IsoClass n)

lemma tBar_def (n : ℕ) : tBar n = Nat.card (IsoClass n) := rfl

/-- Number `r̄(n)` of rigid isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def rBar (n : ℕ) : ℕ := Nat.card {c : IsoClass n // IsRigidClass c}

lemma rBar_def (n : ℕ) : rBar n = Nat.card {c : IsoClass n // IsRigidClass c} := rfl

/-- Number `f̄(n)` of non-rigid isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def fBar (n : ℕ) : ℕ := Nat.card {c : IsoClass n // ¬ IsRigidClass c}

lemma fBar_def (n : ℕ) : fBar n = Nat.card {c : IsoClass n // ¬ IsRigidClass c} := rfl

/-- Number `s̄(n)` of semirigid isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def sBar (n : ℕ) : ℕ := Nat.card {c : IsoClass n // IsSemirigidClass c}

lemma sBar_def (n : ℕ) : sBar n = Nat.card {c : IsoClass n // IsSemirigidClass c} := rfl

/-- Total number `t̄̄(n)` of equivalence classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def tBarBar (n : ℕ) : ℕ := Nat.card (EquivClass n)

lemma tBarBar_def (n : ℕ) : tBarBar n = Nat.card (EquivClass n) := rfl

/-- Number `r̄̄(n)` of rigid equivalence classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def rBarBar (n : ℕ) : ℕ :=
  Nat.card {e : EquivClass n // IsRigidEquivClass e}

lemma rBarBar_def (n : ℕ) :
    rBarBar n = Nat.card {e : EquivClass n // IsRigidEquivClass e} := rfl

/-- Number `f̄̄(n)` of non-rigid equivalence classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def fBarBar (n : ℕ) : ℕ :=
  Nat.card {e : EquivClass n // ¬ IsRigidEquivClass e}

lemma fBarBar_def (n : ℕ) :
    fBarBar n = Nat.card {e : EquivClass n // ¬ IsRigidEquivClass e} := rfl

/-- Number `s̄̄(n)` of semirigid equivalence classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def sBarBar (n : ℕ) : ℕ :=
  Nat.card {e : EquivClass n // IsSemirigidEquivClass e}

lemma sBarBar_def (n : ℕ) :
    sBarBar n = Nat.card {e : EquivClass n // IsSemirigidEquivClass e} := rfl

/-- Number `t̄_SD(n)` of self-dual isomorphism classes of $3$-nilpotent semigroups on `Fin n`. -/
@[expose] noncomputable def tBarSD (n : ℕ) : ℕ := Nat.card {c : IsoClass n // IsSelfDualClass c}

lemma tBarSD_def (n : ℕ) : tBarSD n = Nat.card {c : IsoClass n // IsSelfDualClass c} := rfl

/-- Number `s̄_SD(n)` of self-dual semirigid isomorphism classes on `Fin n`. -/
@[expose] noncomputable def sBarSD (n : ℕ) : ℕ :=
  Nat.card {c : IsoClass n // IsSemirigidClass c ∧ IsSelfDualClass c}

lemma sBarSD_def (n : ℕ) :
    sBarSD n = Nat.card {c : IsoClass n // IsSemirigidClass c ∧ IsSelfDualClass c} := rfl

private lemma card_eq_card_subtype_add_compl {Q : Type*} [Finite Q] (P : Q → Prop) :
    Nat.card Q = Nat.card {q : Q // P q} + Nat.card {q : Q // ¬ P q} := by
  classical
  exact (Nat.card_congr (Equiv.sumCompl P).symm).trans Nat.card_sum

private noncomputable def restrictOrbitQuotientEquiv {Q : Type*} {τ : Q → Q}
    (hτ : Function.Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q) :
    (hτ.involutive_restrict hP).OrbitQuotient ≃
      {e : hτ.OrbitQuotient // Quotient.liftOn e P fun q₁ q₂ h ↦ by
        rcases hτ.orbitRel_iff.mp h with rfl | rfl
        · rfl
        · exact propext (hP q₁).symm} :=
  let toFun : (hτ.involutive_restrict hP).OrbitQuotient →
      {e : hτ.OrbitQuotient // Quotient.liftOn e P fun q₁ q₂ h ↦ by
        rcases hτ.orbitRel_iff.mp h with rfl | rfl
        · rfl
        · exact propext (hP q₁).symm} :=
    fun c ↦ Quotient.liftOn c (fun u ↦ ⟨hτ.orbitMk u.val, by
      rw [Function.Involutive.orbitMk_def]; exact u.property⟩) fun u₁ u₂ h ↦ Subtype.ext (by
        rw [hτ.orbitMk_eq_iff]
        rcases (hτ.involutive_restrict hP).orbitRel_iff.mp h with rfl | hu
        · exact Or.inl rfl
        · refine Or.inr ?_; have hval := congrArg Subtype.val hu
          rwa [Function.Involutive.coe_restrict_apply] at hval)
  Equiv.ofBijective toFun
    ⟨fun c₁ c₂ h ↦ by
      induction c₁ using (hτ.involutive_restrict hP).orbitQuotient_inductionOn with | h u₁ =>
      induction c₂ using (hτ.involutive_restrict hP).orbitQuotient_inductionOn with | h u₂ =>
      have hmk : hτ.orbitMk u₁.val = hτ.orbitMk u₂.val := by
        have hv := congrArg Subtype.val h
        simpa only [toFun, Function.Involutive.orbitMk_def, Quotient.liftOn_mk] using hv
      rw [Function.Involutive.orbitMk_def, Function.Involutive.orbitMk_def]
      apply Quotient.sound; change (hτ.involutive_restrict hP).orbitSetoid u₁ u₂
      rw [(hτ.involutive_restrict hP).orbitRel_iff]
      rcases hτ.orbitMk_eq_iff.mp hmk with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext (h2.trans
          (Function.Involutive.coe_restrict_apply hτ hP u₁).symm)),
     fun ⟨e, he⟩ ↦ by
      induction e using hτ.orbitQuotient_inductionOn with | h q =>
      rw [Function.Involutive.orbitMk_def] at he
      refine ⟨(hτ.involutive_restrict hP).orbitMk ⟨q, he⟩, Subtype.ext ?_⟩
      simp [toFun, Function.Involutive.orbitMk_def]⟩

/-- Labeled partition `t(n) = r(n) + f(n)`. -/
theorem t_eq_r_add_f (n : ℕ) : t n = r n + f n :=
  card_eq_card_subtype_add_compl (fun S : ThreeNilpSemigroup n ↦ @IsRigid (Fin n) S.val)

/-- Isomorphism-class partition `t̄(n) = r̄(n) + f̄(n)`. -/
theorem tBar_eq_rBar_add_fBar (n : ℕ) : tBar n = rBar n + fBar n :=
  card_eq_card_subtype_add_compl (@IsRigidClass n)

/-- Equivalence-class partition `t̄̄(n) = r̄̄(n) + f̄̄(n)`. -/
theorem tBarBar_eq_rBarBar_add_fBarBar (n : ℕ) : tBarBar n = rBarBar n + fBarBar n :=
  card_eq_card_subtype_add_compl (@IsRigidEquivClass n)

/-- Every rigid labeled $3$-nilpotent semigroup is semirigid: `r(n) ≤ s(n)`. -/
theorem r_le_s (n : ℕ) : r n ≤ s n :=
  Nat.card_le_card_of_injective (fun u : {S : ThreeNilpSemigroup n // @IsRigid (Fin n) S.val} ↦
    (⟨u.val, @IsRigid.isSemirigid (Fin n) u.val.val u.property⟩ :
      {S : ThreeNilpSemigroup n // @IsSemirigid (Fin n) S.val}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.val) h)

/-- `s(n) ≤ t(n)`. -/
theorem s_le_t (n : ℕ) : s n ≤ t n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Every rigid isomorphism class is semirigid: `r̄(n) ≤ s̄(n)`. -/
theorem rBar_le_sBar (n : ℕ) : rBar n ≤ sBar n :=
  Nat.card_le_card_of_injective (fun u : {c : IsoClass n // IsRigidClass c} ↦
    (⟨u.val, u.property.isSemirigidClass⟩ : {c : IsoClass n // IsSemirigidClass c}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.val) h)

/-- `s̄(n) ≤ t̄(n)`. -/
theorem sBar_le_tBar (n : ℕ) : sBar n ≤ tBar n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Orbit-counting identity for isomorphism classes under duality: `2 t̄̄(n) = t̄(n) + t̄_SD(n)`. -/
theorem two_mul_tBarBar_eq_tBar_add_tBarSD (n : ℕ) : 2 * tBarBar n = tBar n + tBarSD n := by
  rw [tBarBar_def, tBar_def, tBarSD_def]; simp_rw [isSelfDualClass_def]
  rw [← Function.Involutive.totalOrbitCount_def, ← Function.Involutive.achiralCount_def]
  exact (IsoClass.dual_involutive n).two_mul_totalOrbitCount_eq_card_add_achiralCount

/-- Orbit-counting identity restricted to semirigid isomorphism classes:
`2 s̄̄(n) = s̄(n) + s̄_SD(n)`. -/
theorem two_mul_sBarBar_eq_sBar_add_sBarSD (n : ℕ) : 2 * sBarBar n = sBar n + sBarSD n := by
  have hP : ∀ c : IsoClass n, IsSemirigidClass (IsoClass.dual n c) ↔ IsSemirigidClass c :=
    isSemirigidClass_dual
  have hid := ((IsoClass.dual_involutive n).involutive_restrict
    hP).two_mul_totalOrbitCount_eq_card_add_achiralCount
  have h1 : ((IsoClass.dual_involutive n).involutive_restrict hP).totalOrbitCount = sBarBar n := by
    rw [Function.Involutive.totalOrbitCount_def, sBarBar_def]
    exact Nat.card_congr (restrictOrbitQuotientEquiv (IsoClass.dual_involutive n) hP)
  have h2 : ((IsoClass.dual_involutive n).involutive_restrict hP).achiralCount = sBarSD n := by
    rw [Function.Involutive.achiralCount_def, sBarSD_def]
    refine Nat.card_congr
      { toFun := fun u ↦ ⟨u.val.val, u.val.property, by
          rw [isSelfDualClass_iff]
          have hu := congrArg Subtype.val (Function.isAchiral_iff.mp u.property)
          rwa [Function.Involutive.coe_restrict_apply] at hu⟩
        invFun := fun v ↦ ⟨⟨v.val, v.property.1⟩, Function.isAchiral_iff.mpr (Subtype.ext (by
          rw [Function.Involutive.coe_restrict_apply]; exact isSelfDualClass_iff.mp v.property.2))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [h1, h2] at hid; exact hid

/-- Non-rigid class bound under duality: `f̄(n) ≤ 2 f̄̄(n)`. -/
theorem fBar_le_two_mul_fBarBar (n : ℕ) : fBar n ≤ 2 * fBarBar n := by
  have hP : ∀ c : IsoClass n, (fun x ↦ ¬ IsRigidClass x) (IsoClass.dual n c) ↔
      (fun x ↦ ¬ IsRigidClass x) c := fun c ↦ (isRigidClass_dual c).not
  have hid := ((IsoClass.dual_involutive n).involutive_restrict (P := fun x ↦ ¬ IsRigidClass x)
    hP).two_mul_totalOrbitCount_eq_card_add_achiralCount
  have h1 : ((IsoClass.dual_involutive n).involutive_restrict (P := fun x ↦ ¬ IsRigidClass x)
      hP).totalOrbitCount = fBarBar n := by
    rw [Function.Involutive.totalOrbitCount_def, fBarBar_def]
    refine Nat.card_congr ((restrictOrbitQuotientEquiv (IsoClass.dual_involutive n) hP).trans
      (Equiv.subtypeEquivRight fun e ↦ ?_))
    induction e using (IsoClass.dual_involutive n).orbitQuotient_inductionOn with | h c =>
    conv_lhs => rw [Function.Involutive.orbitMk_def, Quotient.liftOn_mk]
    exact (isRigidEquivClass_mk c).not.symm
  rw [h1] at hid; rw [fBar_def]; omega

/-- Total equivalence-class bound: `t̄̄(n) ≤ t̄(n)`. -/
theorem tBarBar_le_tBar (n : ℕ) : tBarBar n ≤ tBar n := by
  rw [tBarBar_def, tBar_def, ← Function.Involutive.totalOrbitCount_def]
  exact (IsoClass.dual_involutive n).totalOrbitCount_le_card

end Counts

section ConcreteWitnesses

private def twoStepSemigroup {n : ℕ} [NeZero n] (p : Fin n) (hp : p ≠ 0)
    (P : Fin n → Fin n → Bool) (hpL : ∀ j, P p j = false) (hpR : ∀ i, P i p = false)
    (h0L : ∀ j, P 0 j = false) (h0R : ∀ i, P i 0 = false)
    (a₀ b₀ : Fin n) (hab : P a₀ b₀ = true) : ThreeNilpSemigroup n :=
  let m : Fin n → Fin n → Fin n := fun i j ↦ if P i j then p else 0
  have h3 : ∀ a b c : Fin n, m (m a b) c = 0 ∧ m a (m b c) = 0 := fun a b c ↦
    ⟨by dsimp [m]; by_cases h : P a b <;> simp [h, hpL, h0L],
     by dsimp [m]; by_cases h : P b c <;> simp [h, hpR, h0R]⟩
  let S : Semigroup (Fin n) := @Semigroup.mk (Fin n) ⟨m⟩
    fun a b c ↦ (h3 a b c).1.trans (h3 a b c).2.symm
  ⟨S, ⟨⟨0, fun x hx ↦ by
      rcases (@mem_setMulPow_three_iff (Fin n) S x).mp hx with ⟨a, b, c, habc⟩
      rw [← habc]; exact (h3 a b c).1⟩,
    fun ⟨z, hz⟩ ↦ by
      have hz0 : @Mul.mul (Fin n) (@Semigroup.toMul _ S) 0 0 = z := hz 0 0
      have hzp : @Mul.mul (Fin n) (@Semigroup.toMul _ S) a₀ b₀ = z := hz a₀ b₀
      change m 0 0 = z at hz0; change m a₀ b₀ = z at hzp
      dsimp [m] at hz0 hzp; rw [h0L 0] at hz0; rw [hab] at hzp
      exact hp (hzp.trans hz0.symm)⟩⟩

private lemma twoStep_map_zero {n : ℕ} [NeZero n] (p : Fin n) (P₁ P₂ : Fin n → Fin n → Bool)
    (hpL : ∀ j, P₂ p j = false) (h0L : ∀ j, P₁ 0 j = false) (S₁ S₂ : ThreeNilpSemigroup n)
    (hS₁ : ∀ i j, @Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) i j = if P₁ i j then p else 0)
    (hS₂ : ∀ i j, @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) i j = if P₂ i j then p else 0)
    (φ : @MulEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul) :
    (@MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ) 0 = 0 := by
  let e := @MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ
  have hmul : e (@Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) 0 0) =
      @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) (e 0) (e 0) :=
    @MulEquiv.map_mul' (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ 0 0
  rw [hS₁ 0 0, h0L 0, ite_eq_right_iff.mpr (fun h ↦ False.elim (Bool.false_ne_true h)), hS₂] at hmul
  split_ifs at hmul with hP
  · rw [hmul] at hP; exact False.elim (Bool.false_ne_true ((hpL p).symm.trans hP))
  · exact hmul

private lemma twoStep_cond_of_map_mul {n : ℕ} [NeZero n] (p : Fin n) (hp : p ≠ 0)
    (P₂ : Fin n → Fin n → Bool) (S₁ S₂ : ThreeNilpSemigroup n)
    (hS₂ : ∀ i j, @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) i j = if P₂ i j then p else 0)
    (φ : @MulEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul)
    (h0 : (@MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ) 0 = 0)
    {a b : Fin n} (hab : @Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) a b = p) :
    P₂ ((@MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ) a)
      ((@MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ) b) = true := by
  let e := @MulEquiv.toEquiv (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ
  have hmul : @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) (e a) (e b) = e p := by
    have hmap : e (@Mul.mul (Fin n) (@Semigroup.toMul _ S₁.val) a b) =
        @Mul.mul (Fin n) (@Semigroup.toMul _ S₂.val) (e a) (e b) :=
      @MulEquiv.map_mul' (Fin n) (Fin n) S₁.val.toMul S₂.val.toMul φ a b
    rw [hab] at hmap; exact hmap.symm
  rw [hS₂] at hmul
  cases hP : P₂ (e a) (e b)
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hmul
    exact absurd (e.injective (h0.trans hmul).symm) hp
  · rfl

/-- Concrete rigid $3$-nilpotent semigroup `F₁` on `Fin 3`: `1 * 1 = 2`, all other products `0`. -/
def finThreeRigidWitness : ThreeNilpSemigroup 3 :=
  twoStepSemigroup (2 : Fin 3) (by decide) (fun i j ↦ i == 1 && j == 1)
    (by decide) (by decide) (by decide) (by decide) 1 1 (by decide)

/-- The concrete $3$-element semigroup `finThreeRigidWitness` is rigid. -/
theorem isRigid_finThreeRigidWitness : @IsRigid (Fin 3) finThreeRigidWitness.val := by
  rw [@isRigid_iff_forall_eq_refl (Fin 3) finThreeRigidWitness.val]; intro φ
  let e := @MulEquiv.toEquiv (Fin 3) (Fin 3) finThreeRigidWitness.val.toMul
    finThreeRigidWitness.val.toMul φ
  refine @MulEquiv.ext (Fin 3) (Fin 3) finThreeRigidWitness.val.toMul
    finThreeRigidWitness.val.toMul φ _ fun x ↦ ?_
  have h0 : e 0 = 0 := twoStep_map_zero 2 _ _ (by decide) (by decide) _ _
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ
  have hP := twoStep_cond_of_map_mul (2 : Fin 3) (by decide)
    (fun i j ↦ i == 1 && j == 1) _ _ (fun _ _ ↦ rfl) φ h0 (a := 1) (b := 1) rfl
  have h1 : e 1 = 1 := by simpa only [Bool.and_eq_true, beq_iff_eq, and_self] using hP
  have hm11 : @Mul.mul (Fin 3) (@Semigroup.toMul _ finThreeRigidWitness.val) (e 1) (e 1) = e 2 :=
    (@MulEquiv.map_mul' (Fin 3) (Fin 3) finThreeRigidWitness.val.toMul
      finThreeRigidWitness.val.toMul φ 1 1).symm
  have h2 : e 2 = 2 := by rw [← hm11, h1]; rfl
  change e x = x; fin_cases x <;> simp [h0, h1, h2]

/-- Concrete semirigid non-rigid $3$-nilpotent semigroup on `Fin 4`: `1 * 1 = 2 * 2 = 3`, all other
products `0`. -/
def finFourSemirigidWitness : ThreeNilpSemigroup 4 :=
  twoStepSemigroup (3 : Fin 4) (by decide) (fun i j ↦ (i == 1 && j == 1) || (i == 2 && j == 2))
    (by decide) (by decide) (by decide) (by decide) 1 1 (by decide)

/-- The concrete $4$-element semigroup `finFourSemirigidWitness` is semirigid. -/
theorem isSemirigid_finFourSemirigidWitness :
    @IsSemirigid (Fin 4) finFourSemirigidWitness.val := by
  rw [@isSemirigid_iff_forall_mul_eq (Fin 4) finFourSemirigidWitness.val]; intro φ a b
  let e := @MulEquiv.toEquiv (Fin 4) (Fin 4) finFourSemirigidWitness.val.toMul
    finFourSemirigidWitness.val.toMul φ
  have h0 : e 0 = 0 := twoStep_map_zero 3 _ _ (by decide) (by decide) _ _
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ
  have hP := twoStep_cond_of_map_mul (3 : Fin 4) (by decide)
    (fun i j ↦ (i == 1 && j == 1) || (i == 2 && j == 2)) _ _ (fun _ _ ↦ rfl) φ h0
    (a := 1) (b := 1) rfl
  have hm : e 3 = @Mul.mul (Fin 4) (@Semigroup.toMul _ finFourSemirigidWitness.val) (e 1) (e 1) :=
    @MulEquiv.map_mul' (Fin 4) (Fin 4) finFourSemirigidWitness.val.toMul
      finFourSemirigidWitness.val.toMul φ 1 1
  have h3 : e 3 = 3 := by
    change e 3 = if ((e 1 == 1 && e 1 == 1) || (e 1 == 2 && e 1 == 2)) = true then 3 else 0 at hm
    rw [hP] at hm; exact hm
  change e (if ((a == 1 && b == 1) || (a == 2 && b == 2)) = true then (3 : Fin 4) else 0) =
    if ((a == 1 && b == 1) || (a == 2 && b == 2)) = true then (3 : Fin 4) else 0
  split_ifs <;> simp [h0, h3]

/-- The transposition `(1 2)` witnesses that `finFourSemirigidWitness` is not rigid. -/
theorem not_isRigid_finFourSemirigidWitness :
    ¬ @IsRigid (Fin 4) finFourSemirigidWitness.val := by
  rw [@isRigid_iff_forall_eq_refl (Fin 4) finFourSemirigidWitness.val]; push Not
  let φ : @MulEquiv (Fin 4) (Fin 4) finFourSemirigidWitness.val.toMul
      finFourSemirigidWitness.val.toMul :=
    @MulEquiv.mk (Fin 4) (Fin 4) finFourSemirigidWitness.val.toMul finFourSemirigidWitness.val.toMul
      (Equiv.swap 1 2) fun a b ↦ by
        change Equiv.swap (1 : Fin 4) 2 (if ((a == 1 && b == 1) || (a == 2 && b == 2)) = true
          then 3 else 0) =
          if ((Equiv.swap (1 : Fin 4) 2 a == 1 && Equiv.swap (1 : Fin 4) 2 b == 1) ||
            (Equiv.swap (1 : Fin 4) 2 a == 2 && Equiv.swap (1 : Fin 4) 2 b == 2)) = true
          then 3 else 0
        fin_cases a <;> fin_cases b <;> decide
  refine ⟨φ, fun h ↦ absurd (congrArg (fun f : @MulEquiv (Fin 4) (Fin 4)
    finFourSemirigidWitness.val.toMul finFourSemirigidWitness.val.toMul ↦
      (@MulEquiv.toEquiv (Fin 4) (Fin 4) finFourSemirigidWitness.val.toMul
        finFourSemirigidWitness.val.toMul f) 1) h) (by decide)⟩

/-- Concrete non-self-dual (chiral) $3$-nilpotent semigroup on `Fin 4`: `1 * 1 = 1 * 2 = 3`, all
other products `0`. -/
def finFourChiralWitness : ThreeNilpSemigroup 4 :=
  twoStepSemigroup (3 : Fin 4) (by decide) (fun i j ↦ i == 1 && (j == 1 || j == 2))
    (by decide) (by decide) (by decide) (by decide) 1 1 (by decide)

/-- The isomorphism class of `finFourChiralWitness` is not self-dual. -/
theorem not_isSelfDualClass_finFourChiralWitness :
    ¬ IsSelfDualClass (isoMk finFourChiralWitness) := by
  rw [isSelfDualClass_mk_iff]; rintro ⟨φ⟩
  let e := @MulEquiv.toEquiv (Fin 4) (Fin 4) (dual finFourChiralWitness).val.toMul
    finFourChiralWitness.val.toMul φ
  have h0 : e 0 = 0 := twoStep_map_zero 3 (fun i j ↦ j == 1 && (i == 1 || i == 2))
    (fun i j ↦ i == 1 && (j == 1 || j == 2)) (by decide) (by decide) _ _
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ
  have hP1 := twoStep_cond_of_map_mul (3 : Fin 4) (by decide)
    (fun i j ↦ i == 1 && (j == 1 || j == 2)) _ _ (fun _ _ ↦ rfl) φ h0 (a := 1) (b := 1) rfl
  have hP2 := twoStep_cond_of_map_mul (3 : Fin 4) (by decide)
    (fun i j ↦ i == 1 && (j == 1 || j == 2)) _ _ (fun _ _ ↦ rfl) φ h0 (a := 2) (b := 1) rfl
  have h1 : e 1 = 1 := (Bool.and_eq_true _ _ |>.mp hP1 |>.1 |> beq_iff_eq.mp)
  have h2 : e 2 = 1 := (Bool.and_eq_true _ _ |>.mp hP2 |>.1 |> beq_iff_eq.mp)
  exact absurd (e.injective (h1.trans h2.symm)) (by decide)

private lemma nat_card_lt_of_subtype {Q : Type*} [Finite Q] {P₁ P₂ : Q → Prop}
    (himp : ∀ q, P₁ q → P₂ q) (x₀ : Q) (hx₂ : P₂ x₀) (hx₁ : ¬ P₁ x₀) :
    Nat.card {q : Q // P₁ q} < Nat.card {q : Q // P₂ q} := by
  let f : {q : Q // P₁ q} → {q : Q // P₂ q} := fun u ↦ ⟨u.val, himp u.val u.property⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.val) h)
  refine lt_of_le_of_ne (Nat.card_le_card_of_injective f hinj) fun heq ↦ ?_
  obtain ⟨⟨y, hy⟩, hyx⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, heq⟩).2 ⟨x₀, hx₂⟩
  have hyeq : y = x₀ := congrArg (fun x ↦ x.val) hyx; exact hx₁ (hyeq ▸ hy)

/-- Combined non-vacuity and strict separation witnesses for finite $3$-nilpotent semigroups. -/
theorem exists_nontrivial_rigid_and_semirigid_nonrigid_witnesses :
    0 < r 3 ∧ r 4 < s 4 ∧ rBar 4 < sBar 4 ∧ 0 < fBarBar 4 ∧ tBarSD 4 < tBar 4 := by
  have hr3 : 0 < r 3 := by
    rw [r_def, Nat.card_pos_iff]
    exact ⟨⟨⟨finThreeRigidWitness, isRigid_finThreeRigidWitness⟩⟩, inferInstance⟩
  have hr4s4 : r 4 < s 4 :=
    nat_card_lt_of_subtype (fun S h ↦ @IsRigid.isSemirigid (Fin 4) S.val h) finFourSemirigidWitness
      isSemirigid_finFourSemirigidWitness not_isRigid_finFourSemirigidWitness
  have hrBar4 : rBar 4 < sBar 4 :=
    nat_card_lt_of_subtype (fun _ h ↦ h.isSemirigidClass) (isoMk finFourSemirigidWitness)
      isSemirigid_finFourSemirigidWitness not_isRigid_finFourSemirigidWitness
  have hfBarBar4 : 0 < fBarBar 4 := by
    rw [fBarBar_def, Nat.card_pos_iff]
    exact ⟨⟨⟨equivMk (isoMk finFourSemirigidWitness),
      (isRigidEquivClass_mk _).not.mpr
        ((isRigidClass_mk _).not.mpr not_isRigid_finFourSemirigidWitness)⟩⟩, inferInstance⟩
  have hSD4 : tBarSD 4 < tBar 4 := by
    have hlt := nat_card_lt_of_subtype (P₂ := fun _ : IsoClass 4 ↦ True) (fun _ _ ↦ trivial)
      (isoMk finFourChiralWitness) trivial not_isSelfDualClass_finFourChiralWitness
    rwa [Nat.card_subtype_true] at hlt
  exact ⟨hr3, hr4s4, hrBar4, hfBarBar4, hSD4⟩

end ConcreteWitnesses

end ThreeNilpSemigroup

end Semigroup

end
