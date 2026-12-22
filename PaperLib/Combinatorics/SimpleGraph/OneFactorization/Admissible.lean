module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# Admissible Multiplier Subgroups of `(ZMod n)ˣ` and Orbit Structure

This module develops admissible multiplier subgroups of `(ZMod n)ˣ` and the associated free group
actions on `ZMod n \ {0}` and unordered pairs `Sym2 (ZMod n)`, which govern multiplier-invariant
starters and one-factorizations of complete graphs.

A subgroup `U : Subgroup (ZMod n)ˣ` is *admissible* (`PaperLib.ZMod.IsAdmissibleMultiplier U`) if
`IsUnit ((u : ZMod n) - 1)` for every `u ∈ U` with `u ≠ 1` and `(-1 : (ZMod n)ˣ) ∉ U`. Together
with the index-2 extension `G = ⟨-1, U⟩` (`PaperLib.ZMod.negOneSubgroup U`), admissibility implies
that `U` is cyclic of odd order dividing `p - 1` for every prime `p ∣ n`, that `U` and `G` act
freely on `ZMod n \ {0}`, that `U` acts freely on pairs in `ZMod n \ {0}`, and that the `G`-orbits
partition `ZMod n \ {0}` into `(n - 1) / (2 * |U|)` classes.

## Main declarations

- `PaperLib.ZMod.IsAdmissibleMultiplier`, `PaperLib.ZMod.isAdmissibleMultiplier_def`,
  `PaperLib.ZMod.isAdmissibleMultiplier_iff`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.isUnit_sub_one`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.neg_one_notMem`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.mono`, `PaperLib.ZMod.isAdmissibleMultiplier_bot`,
  `PaperLib.ZMod.isUnit_sub_one_iff_coprime`, `PaperLib.ZMod.isUnit_sub_one_iff_gcd_eq_one`,
  `PaperLib.ZMod.isUnit_sub_one_iff_forall_prime_dvd`: definition and coprimality / prime-reduction
  equivalences for admissible multiplier subgroups.
- `PaperLib.ZMod.negOneSubgroup`, `PaperLib.ZMod.negOneSubgroup_def`,
  `PaperLib.ZMod.le_negOneSubgroup`, `PaperLib.ZMod.neg_one_mem_negOneSubgroup`,
  `PaperLib.ZMod.mem_negOneSubgroup_iff`, `PaperLib.ZMod.neg_mem_negOneSubgroup_iff`: the subgroup
  `⟨-1, U⟩ ≤ (ZMod n)ˣ`.
- `PaperLib.ZMod.isAdmissibleMultiplier_iff_odd_card_and_prime`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.odd_card`, `PaperLib.ZMod.IsAdmissibleMultiplier.isCyclic`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.card_dvd_prime_sub_one`,
  `PaperLib.ZMod.IsAdmissibleMultiplier.eq_bot_of_forall_odd_dvd_eq_one`: characterization,
  cyclicity, and order divisibility of admissible subgroups.
- `PaperLib.ZMod.scalePair`, `PaperLib.ZMod.scalePairFinset`, `PaperLib.ZMod.elemOrbit`,
  `PaperLib.ZMod.pairOrbit`, `PaperLib.ZMod.negOneSubgroup_coe_eq_union`,
  `PaperLib.ZMod.disjoint_neg_coe`, `PaperLib.ZMod.card_negOneSubgroup`,
  `PaperLib.ZMod.mul_left_ne_self_of_mem_admissible`,
  `PaperLib.ZMod.mul_left_ne_self_of_mem_negOneSubgroup`,
  `PaperLib.ZMod.scalePair_ne_self_of_mem_admissible`, `PaperLib.ZMod.card_elemOrbit_eq`,
  `PaperLib.ZMod.card_elemOrbit_negOneSubgroup_eq`, `PaperLib.ZMod.card_pairOrbit_eq`: pair scaling
  action, orbits, freeness, and exact orbit sizes.
- `PaperLib.ZMod.pairDiffs`, `PaperLib.ZMod.pairOrbitVerts`,
  `PaperLib.ZMod.pairwise_disjoint_pairOrbit_iff`, `PaperLib.ZMod.disjoint_elemOrbit_of_notMem`,
  `PaperLib.ZMod.card_pairOrbitVerts_eq`, `PaperLib.ZMod.biUnion_pairDiffs_pairOrbit`,
  `PaperLib.ZMod.pairwise_disjoint_pairDiffs_pairOrbit`: pairwise disjointness and difference
  coverage of pair orbits.
- `PaperLib.ZMod.negOneOrbitSet`, `PaperLib.ZMod.two_mul_card_mul_card_negOneOrbitSet`,
  `PaperLib.ZMod.two_mul_card_dvd_sub_one`, `PaperLib.ZMod.card_negOneOrbitSet`: exact `G`-orbit
  count on `ZMod n \ {0}`.
-/

public section

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Arithmetic Helpers -/

private lemma neg_one_ne_one_units {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congrArg Units.val h
  have h2 : (2 : ZMod n) = 0 := by
    have : (1 : ZMod n) + 1 = 0 := by rw [← neg_add_cancel (1 : ZMod n), hval]
    simpa [one_add_one_eq_two] using this
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp (by simpa))
  omega

private lemma eq_bot_of_neg_one_notMem_zero {U : Subgroup (ZMod 0)ˣ}
    (hneg : (-1 : (ZMod 0)ˣ) ∉ U) : U = ⊥ := by
  ext u
  simp only [Subgroup.mem_bot]
  exact ⟨fun hu ↦ (Int.units_eq_one_or (u : ℤˣ)).elim (fun h ↦ Units.ext (congrArg Units.val h))
    (fun h ↦ absurd hu (by rwa [Units.ext (congrArg Units.val h)])), fun h ↦ h ▸ U.one_mem⟩

private lemma isUnit_two_of_odd {n : ℕ} (hodd : Odd n) : IsUnit (2 : ZMod n) := by
  have hcop : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h ↦
    (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hodd
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hcop

private lemma card_image_of_free_action {α β : Type*} [Finite α]
    (f : α → β) (hf : Function.Injective f) :
    ((Set.toFinite (Set.range f)).toFinset).card = Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (Set.toFinite (Set.range f)).toFinset = Finset.univ.image f := by ext b; simp
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Nat.card_eq_fintype_card]

private lemma mul_left_cancel_of_units {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma mul_left_cancel_right_of_units {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma neg_one_eq_of_sq_eq_one {n : ℕ} {u : (ZMod n)ˣ}
    (hunit : IsUnit ((u : ZMod n) - 1)) (hu2 : u ^ 2 = 1) : u = -1 := by
  have hsq : (u : ZMod n) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu2
  have hmul : ((u : ZMod n) - 1) * ((u : ZMod n) + 1) = 0 := by linear_combination hsq
  exact Units.ext (eq_neg_of_add_eq_zero_left ((hunit.mul_right_eq_zero).mp hmul))

/-! ### Admissible Multiplier Subgroups and `⟨-1, U⟩` -/

section Admissible

/-- A subgroup `U ≤ (ZMod n)ˣ` is an *admissible multiplier subgroup* if `u - 1` is a unit in
`ZMod n` for every non-identity `u ∈ U`, and `-1 ∉ U`. -/
def IsAdmissibleMultiplier {n : ℕ} (U : Subgroup (ZMod n)ˣ) : Prop :=
  (∀ u ∈ U, u ≠ 1 → IsUnit ((u : ZMod n) - 1)) ∧ (-1 : (ZMod n)ˣ) ∉ U

/-- Unfolding identity for `PaperLib.ZMod.IsAdmissibleMultiplier`. -/
theorem isAdmissibleMultiplier_def {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    IsAdmissibleMultiplier U =
      ((∀ u ∈ U, u ≠ 1 → IsUnit ((u : ZMod n) - 1)) ∧ (-1 : (ZMod n)ˣ) ∉ U) := by rfl

/-- Characterization of `PaperLib.ZMod.IsAdmissibleMultiplier` as a conjunction of its defining
conditions. -/
@[grind =]
theorem isAdmissibleMultiplier_iff {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    IsAdmissibleMultiplier U ↔
      (∀ u ∈ U, u ≠ 1 → IsUnit ((u : ZMod n) - 1)) ∧ (-1 : (ZMod n)ˣ) ∉ U := Iff.rfl

/-- Every non-identity element `u` of an admissible multiplier subgroup satisfies
`IsUnit ((u : ZMod n) - 1)`. -/
theorem IsAdmissibleMultiplier.isUnit_sub_one {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {u : (ZMod n)ˣ} (hu : u ∈ U) (hu1 : u ≠ 1) :
    IsUnit ((u : ZMod n) - 1) := hU.1 u hu hu1

/-- An admissible multiplier subgroup does not contain `-1`. -/
theorem IsAdmissibleMultiplier.neg_one_notMem {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) : (-1 : (ZMod n)ˣ) ∉ U := hU.2

/-- Any subgroup of an admissible multiplier subgroup is again admissible. -/
theorem IsAdmissibleMultiplier.mono {n : ℕ} {U V : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) (hVU : V ≤ U) : IsAdmissibleMultiplier V :=
  ⟨fun u hu hu1 ↦ hU.1 u (hVU hu) hu1, fun h ↦ hU.2 (hVU h)⟩

/-- For `3 ≤ n`, the trivial subgroup `⊥ ≤ (ZMod n)ˣ` is an admissible multiplier subgroup. -/
theorem isAdmissibleMultiplier_bot {n : ℕ} (hn : 3 ≤ n) :
    IsAdmissibleMultiplier (⊥ : Subgroup (ZMod n)ˣ) :=
  ⟨fun _ hu hu1 ↦ absurd (Subgroup.mem_bot.mp hu) hu1,
    by rw [Subgroup.mem_bot]; exact neg_one_ne_one_units hn⟩

/-- For `[NeZero n]`, `(u : ZMod n) - 1` is a unit if and only if its canonical residue
`((u : ZMod n) - 1).val` is coprime to `n`. -/
theorem isUnit_sub_one_iff_coprime {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    IsUnit ((u : ZMod n) - 1) ↔ Nat.Coprime ((u : ZMod n) - 1).val n := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- For `[NeZero n]`, `(u : ZMod n) - 1` is a unit if and only if
`Nat.gcd ((u : ZMod n) - 1).val n = 1`. -/
theorem isUnit_sub_one_iff_gcd_eq_one {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    IsUnit ((u : ZMod n) - 1) ↔ Nat.gcd ((u : ZMod n) - 1).val n = 1 :=
  isUnit_sub_one_iff_coprime u

/-- For `0 < n`, `(u : ZMod n) - 1` is a unit if and only if `u` reduces to a residue other than `1`
modulo every prime `p ∣ n`. -/
theorem isUnit_sub_one_iff_forall_prime_dvd {n : ℕ} (hn : 0 < n) (u : (ZMod n)ˣ) :
    IsUnit ((u : ZMod n) - 1) ↔
      ∀ (p : ℕ), p.Prime → ∀ (hp : p ∣ n), ZMod.castHom hp (ZMod p) (u : ZMod n) ≠ 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [isUnit_sub_one_iff_coprime]
  constructor
  · intro hcop p hp hdvd heq
    have hzero : ZMod.castHom hdvd (ZMod p) ((u : ZMod n) - 1) = 0 := by
      rw [map_sub, map_one, heq, sub_self]
    have hval0 : (((u : ZMod n) - 1).val : ZMod p) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hzero
    have hpgcd : p ∣ Nat.gcd ((u : ZMod n) - 1).val n :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ p).mp hval0) hdvd
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  · intro hall
    by_contra hncop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hncop
    have hpdvd_n : p ∣ n := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
    apply hall p hp hpdvd_n
    have hval0 : (((u : ZMod n) - 1).val : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_trans hpgcd (Nat.gcd_dvd_left _ _))
    have hsub0 : ZMod.castHom hpdvd_n (ZMod p) ((u : ZMod n) - 1) = 0 := by
      have : ZMod.castHom hpdvd_n (ZMod p) ((((u : ZMod n) - 1).val : ℕ) : ZMod n) = 0 := by
        rw [map_natCast]; exact hval0
      simpa [ZMod.natCast_zmod_val] using this
    exact sub_eq_zero.mp (by rwa [map_sub, map_one] at hsub0)

/-- The subgroup `⟨-1, U⟩ ≤ (ZMod n)ˣ` generated by `-1` and `U`. -/
def negOneSubgroup {n : ℕ} (U : Subgroup (ZMod n)ˣ) : Subgroup (ZMod n)ˣ :=
  Subgroup.closure (insert (-1 : (ZMod n)ˣ) (U : Set (ZMod n)ˣ))

/-- Unfolding identity for `PaperLib.ZMod.negOneSubgroup`. -/
theorem negOneSubgroup_def {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    negOneSubgroup U = Subgroup.closure (insert (-1 : (ZMod n)ˣ) (U : Set (ZMod n)ˣ)) := by rfl

/-- `U` is contained in `negOneSubgroup U`. -/
theorem le_negOneSubgroup {n : ℕ} (U : Subgroup (ZMod n)ˣ) : U ≤ negOneSubgroup U :=
  fun _ hu ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hu)

/-- `-1` belongs to `negOneSubgroup U`. -/
theorem neg_one_mem_negOneSubgroup {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    (-1 : (ZMod n)ˣ) ∈ negOneSubgroup U := Subgroup.subset_closure (Set.mem_insert _ _)

/-- An element `g : (ZMod n)ˣ` lies in `negOneSubgroup U` if and only if `g ∈ U` or `-g ∈ U`. -/
@[simp, grind =]
theorem mem_negOneSubgroup_iff {n : ℕ} {U : Subgroup (ZMod n)ˣ} {g : (ZMod n)ˣ} :
    g ∈ negOneSubgroup U ↔ g ∈ U ∨ -g ∈ U := by
  constructor
  · intro hg
    let H : Subgroup (ZMod n)ˣ :=
      { carrier := {x | x ∈ U ∨ -x ∈ U}
        one_mem' := Or.inl U.one_mem
        mul_mem' := fun {a b} ha hb ↦ by
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (U.mul_mem ha hb)
          · right; simpa [mul_neg] using U.mul_mem ha hb
          · right; simpa [neg_mul] using U.mul_mem ha hb
          · left; simpa [neg_mul_neg] using U.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          rcases ha with ha | ha
          · exact Or.inl (U.inv_mem ha)
          · right
            have hinv : (-a)⁻¹ = -(a⁻¹) :=
              inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
            simpa [hinv] using U.inv_mem ha }
    have hle : negOneSubgroup U ≤ H := by
      rw [negOneSubgroup_def, Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxU
      · exact Or.inr (by simp)
      · exact Or.inl hxU
    exact hle hg
  · rintro (hg | hng)
    · exact le_negOneSubgroup U hg
    · simpa using (negOneSubgroup U).mul_mem (neg_one_mem_negOneSubgroup U)
        (le_negOneSubgroup U hng)

/-- Membership in `negOneSubgroup U` is invariant under negation. -/
theorem neg_mem_negOneSubgroup_iff {n : ℕ} {U : Subgroup (ZMod n)ˣ} {g : (ZMod n)ˣ} :
    -g ∈ negOneSubgroup U ↔ g ∈ negOneSubgroup U := by simp [or_comm]

end Admissible

/-! ### Characterization, Cyclicity, and Divisibility -/

section Characterization

/-- Every admissible multiplier subgroup of `(ZMod n)ˣ` has odd cardinality. -/
theorem IsAdmissibleMultiplier.odd_card {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) : Odd (Nat.card U) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_bot_of_neg_one_notMem_zero hU.neg_one_notMem]; simp
  · have : NeZero n := ⟨hn0⟩
    by_contra hnotodd
    have h2dvd : 2 ∣ Nat.card U := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnotodd)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 h2dvd
    have hu1 : (u : (ZMod n)ˣ) ≠ 1 := fun h1 ↦ by
      rw [show u = 1 from Subtype.ext h1, orderOf_one] at hu_ord; exact absurd hu_ord (by decide)
    have hu2 : (u : (ZMod n)ˣ) ^ 2 = 1 :=
      congrArg Subtype.val (show u ^ 2 = 1 by rw [← hu_ord]; exact pow_orderOf_eq_one u)
    have hneg : (u.val : (ZMod n)ˣ) = -1 :=
      neg_one_eq_of_sq_eq_one (hU.isUnit_sub_one u.property hu1) hu2
    exact hU.neg_one_notMem (hneg ▸ u.property)

/-- For `3 ≤ n`, a subgroup `U ≤ (ZMod n)ˣ` is admissible if and only if `Nat.card U` is odd and
no non-identity element of `U` reduces to `1` modulo any prime `p ∣ n`. -/
theorem isAdmissibleMultiplier_iff_odd_card_and_prime {n : ℕ} (hn : 3 ≤ n)
    {U : Subgroup (ZMod n)ˣ} :
    IsAdmissibleMultiplier U ↔
      Odd (Nat.card U) ∧
        ∀ (p : ℕ), p.Prime → ∀ (hp : p ∣ n), ∀ u ∈ U, u ≠ 1 →
          ZMod.castHom hp (ZMod p) (u : ZMod n) ≠ 1 := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  constructor
  · intro hU
    exact ⟨hU.odd_card, fun p hp hdvd u hu hu1 ↦
      (isUnit_sub_one_iff_forall_prime_dvd hn0 u).mp (hU.isUnit_sub_one hu hu1) p hp hdvd⟩
  · rintro ⟨hodd, hprime⟩
    refine ⟨fun u hu hu1 ↦ (isUnit_sub_one_iff_forall_prime_dvd hn0 u).mpr
        (fun p hp hdvd ↦ hprime p hp hdvd u hu hu1), fun hneg ↦ ?_⟩
    let g : U := ⟨-1, hneg⟩
    have hg1 : g ≠ 1 := fun h ↦ neg_one_ne_one_units hn (congrArg Subtype.val h)
    have hg2 : g ^ 2 = 1 := Subtype.ext (by simp [g])
    have hord2 : orderOf g = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hg2) with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hg1
      · exact h2
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (hord2 ▸ orderOf_dvd_natCard g))) hodd

private lemma unitsMap_subtype_injective {n p : ℕ} (hn : 0 < n) {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) (hp : p.Prime) (hdvd : p ∣ n) :
    Function.Injective ((ZMod.unitsMap hdvd).comp U.subtype) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  by_contra hu1
  have hu1' : (u : (ZMod n)ˣ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
  have hcast : ZMod.castHom hdvd (ZMod p) (u.val : ZMod n) = 1 := by
    simpa [ZMod.unitsMap_def] using congrArg Units.val hu
  exact (isUnit_sub_one_iff_forall_prime_dvd hn u.val).mp
    (hU.isUnit_sub_one u.property hu1') p hp hdvd hcast

/-- Every admissible multiplier subgroup of `(ZMod n)ˣ` is cyclic. -/
theorem IsAdmissibleMultiplier.isCyclic {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) : IsCyclic U := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_bot_of_neg_one_notMem_zero hU.neg_one_notMem]; infer_instance
  · rcases eq_or_ne n 1 with rfl | hn1
    · infer_instance
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
      have : Fact p.Prime := ⟨hp⟩
      exact isCyclic_of_injective _ (unitsMap_subtype_injective (Nat.pos_of_ne_zero hn0) hU hp hdvd)

/-- The cardinality of an admissible multiplier subgroup `U ≤ (ZMod n)ˣ` divides `p - 1` for every
prime `p ∣ n`. -/
theorem IsAdmissibleMultiplier.card_dvd_prime_sub_one {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) :
    Nat.card U ∣ p - 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_bot_of_neg_one_notMem_zero hU.neg_one_notMem]; simp
  · have : Fact p.Prime := ⟨hp⟩
    let φ : U →* (ZMod p)ˣ := (ZMod.unitsMap hdvd).comp U.subtype
    have hinj : Function.Injective φ :=
      unitsMap_subtype_injective (Nat.pos_of_ne_zero hn0) hU hp hdvd
    have hcard_eq : Nat.card U = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩)
    rw [hcard_eq]
    simpa [Nat.card_eq_fintype_card, ZMod.card_units p] using
      Subgroup.card_subgroup_dvd_card φ.range

/-- If `1` is the only odd common divisor of `p - 1` over all primes `p ∣ n`, then the only
admissible multiplier subgroup of `(ZMod n)ˣ` is `⊥`. -/
theorem IsAdmissibleMultiplier.eq_bot_of_forall_odd_dvd_eq_one {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U)
    (h : ∀ d : ℕ, Odd d → (∀ p : ℕ, p.Prime → p ∣ n → d ∣ p - 1) → d = 1) :
    U = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact eq_bot_of_neg_one_notMem_zero hU.neg_one_notMem
  · have : NeZero n := ⟨hn0⟩
    have hcard1 : Nat.card U = 1 :=
      h (Nat.card U) hU.odd_card (fun _ hp hdvd ↦ hU.card_dvd_prime_sub_one hp hdvd)
    have : Subsingleton U := Finite.card_le_one_iff_subsingleton.mp hcard1.le
    ext u
    simp only [Subgroup.mem_bot]
    exact ⟨fun hu ↦ congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : U) 1),
      fun hu ↦ hu ▸ U.one_mem⟩

end Characterization

/-! ### Pair Scaling Action, Orbits, and Free Actions -/

section FreeActions

/-- Scaling an unordered pair `e : Sym2 (ZMod n)` by a unit `u : (ZMod n)ˣ`. -/
def scalePair {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) : Sym2 (ZMod n) :=
  e.map ((u : ZMod n) * ·)

/-- Unfolding identity for `PaperLib.ZMod.scalePair`. -/
theorem scalePair_def {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    scalePair u e = e.map ((u : ZMod n) * ·) := by rfl

/-- Evaluation of `PaperLib.ZMod.scalePair` on a pair `s(x, y)`. -/
@[simp, grind =]
theorem scalePair_mk {n : ℕ} (u : (ZMod n)ˣ) (x y : ZMod n) :
    scalePair u s(x, y) = s((u : ZMod n) * x, (u : ZMod n) * y) := by rfl

/-- Scaling by `1` acts trivially on `Sym2 (ZMod n)`. -/
@[simp]
theorem scalePair_one {n : ℕ} (e : Sym2 (ZMod n)) : scalePair (1 : (ZMod n)ˣ) e = e := by
  simp [scalePair]

/-- Multiplicativity of `PaperLib.ZMod.scalePair`. -/
theorem scalePair_mul {n : ℕ} (u v : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    scalePair (u * v) e = scalePair u (scalePair v e) := by
  induction e using Sym2.ind with
  | _ x y => simp [mul_assoc]

/-- Composition simplification for `PaperLib.ZMod.scalePair`. -/
@[simp]
theorem scalePair_scalePair {n : ℕ} (u v : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    scalePair u (scalePair v e) = scalePair (u * v) e := (scalePair_mul u v e).symm

/-- Scaling pairs by a unit `u : (ZMod n)ˣ` is injective. -/
theorem scalePair_injective {n : ℕ} (u : (ZMod n)ˣ) : Function.Injective (scalePair u) :=
  fun _ _ h ↦ by simpa using congrArg (scalePair u⁻¹) h

/-- Scaling by a unit preserves whether an unordered pair is diagonal. -/
@[simp]
theorem isDiag_scalePair_iff {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    (scalePair u e).IsDiag ↔ e.IsDiag := Sym2.isDiag_map u.isUnit.mul_right_injective

/-- Membership characterization for `PaperLib.ZMod.scalePair`. -/
theorem mem_scalePair_iff {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) (x : ZMod n) :
    x ∈ scalePair u e ↔ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [scalePair_mk, Sym2.mem_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl (by rw [h, mul_left_cancel_of_units])
    · exact Or.inr (by rw [h, mul_left_cancel_of_units])
    · exact Or.inl (by rw [← h, mul_left_cancel_right_of_units])
    · exact Or.inr (by rw [← h, mul_left_cancel_right_of_units])

/-- `0` belongs to `scalePair u e` if and only if `0` belongs to `e`. -/
@[simp]
theorem zero_mem_scalePair_iff {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    (0 : ZMod n) ∈ scalePair u e ↔ (0 : ZMod n) ∈ e := by rw [mem_scalePair_iff, mul_zero]

/-- Image of a finite set of pairs under `PaperLib.ZMod.scalePair u`. -/
def scalePairFinset {n : ℕ} (u : (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) :
    Finset (Sym2 (ZMod n)) := S.image (scalePair u)

/-- Unfolding identity for `PaperLib.ZMod.scalePairFinset`. -/
theorem scalePairFinset_def {n : ℕ} (u : (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) :
    scalePairFinset u S = S.image (scalePair u) := by rfl

/-- Scaling a finset of pairs by `1` leaves it unchanged. -/
@[simp]
theorem scalePairFinset_one {n : ℕ} (S : Finset (Sym2 (ZMod n))) :
    scalePairFinset (1 : (ZMod n)ˣ) S = S := by ext e; simp [scalePairFinset]

/-- Multiplicativity of `PaperLib.ZMod.scalePairFinset`. -/
theorem scalePairFinset_mul {n : ℕ} (u v : (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) :
    scalePairFinset (u * v) S = scalePairFinset u (scalePairFinset v S) := by
  ext e
  simp only [scalePairFinset, Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨scalePair v a, ⟨a, ha, rfl⟩, h ▸ (scalePair_mul u v a).symm⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h ▸ scalePair_mul u v a⟩⟩

/-- Membership characterization for `PaperLib.ZMod.scalePairFinset`. -/
@[simp, grind =]
theorem mem_scalePairFinset_iff {n : ℕ} (u : (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n)))
    (e : Sym2 (ZMod n)) :
    e ∈ scalePairFinset u S ↔ scalePair u⁻¹ e ∈ S := by
  simp only [scalePairFinset, Finset.mem_image]
  exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ by simpa using ha, fun h ↦ ⟨scalePair u⁻¹ e, h, by simp⟩⟩

/-- Scaling a finset of pairs by a unit preserves its cardinality. -/
@[simp]
theorem card_scalePairFinset {n : ℕ} (u : (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) :
    (scalePairFinset u S).card = S.card := Finset.card_image_of_injective S (scalePair_injective u)

/-- The `U`-orbit of an element `x : ZMod n` under left multiplication by `U ≤ (ZMod n)ˣ`. -/
noncomputable def elemOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x : ZMod n) :
    Finset (ZMod n) := (Set.toFinite {y : ZMod n | ∃ u ∈ U, (u : ZMod n) * x = y}).toFinset

/-- Unfolding identity for `PaperLib.ZMod.elemOrbit`. -/
theorem elemOrbit_def {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x : ZMod n) :
    elemOrbit U x =
      (Set.toFinite {y : ZMod n | ∃ u ∈ U, (u : ZMod n) * x = y}).toFinset := by rfl

/-- Membership characterization for `PaperLib.ZMod.elemOrbit`. -/
@[grind =]
theorem mem_elemOrbit_iff {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {x y : ZMod n} :
    y ∈ elemOrbit U x ↔ ∃ u ∈ U, (u : ZMod n) * x = y := by simp [elemOrbit]

/-- Every element belongs to its own `U`-orbit. -/
theorem self_mem_elemOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x : ZMod n) :
    x ∈ elemOrbit U x := mem_elemOrbit_iff.mpr ⟨1, U.one_mem, by simp⟩

/-- If `y ∈ elemOrbit U x`, then `elemOrbit U y = elemOrbit U x`. -/
theorem elemOrbit_eq_of_mem {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {x y : ZMod n}
    (hy : y ∈ elemOrbit U x) : elemOrbit U y = elemOrbit U x := by
  obtain ⟨u, hu, rfl⟩ := mem_elemOrbit_iff.mp hy
  ext z
  simp only [mem_elemOrbit_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v * u, U.mul_mem hv hu, by simpa [mul_assoc] using h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v * u⁻¹, U.mul_mem hv (U.inv_mem hu),
      by rw [Units.val_mul, mul_assoc, mul_left_cancel_of_units, h]⟩⟩

/-- Any two `U`-orbits in `ZMod n` are either disjoint or equal. -/
theorem disjoint_or_eq_elemOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x y : ZMod n) :
    Disjoint (elemOrbit U x) (elemOrbit U y) ∨ elemOrbit U x = elemOrbit U y := by
  by_cases h : Disjoint (elemOrbit U x) (elemOrbit U y)
  · exact Or.inl h
  · obtain ⟨_, hzx, hzy⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr (by rw [← elemOrbit_eq_of_mem hzx, elemOrbit_eq_of_mem hzy])

/-- The `U`-orbit of an unordered pair `e : Sym2 (ZMod n)` under `PaperLib.ZMod.scalePair`. -/
noncomputable def pairOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    Finset (Sym2 (ZMod n)) :=
  (Set.toFinite {p : Sym2 (ZMod n) | ∃ u ∈ U, scalePair u e = p}).toFinset

/-- Unfolding identity for `PaperLib.ZMod.pairOrbit`. -/
theorem pairOrbit_def {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    pairOrbit U e =
      (Set.toFinite {p : Sym2 (ZMod n) | ∃ u ∈ U, scalePair u e = p}).toFinset := by rfl

/-- Membership characterization for `PaperLib.ZMod.pairOrbit`. -/
@[grind =]
theorem mem_pairOrbit_iff {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {e p : Sym2 (ZMod n)} :
    p ∈ pairOrbit U e ↔ ∃ u ∈ U, scalePair u e = p := by simp [pairOrbit]

/-- Every pair belongs to its own `U`-orbit. -/
theorem self_mem_pairOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    e ∈ pairOrbit U e := mem_pairOrbit_iff.mpr ⟨1, U.one_mem, scalePair_one e⟩

/-- If `p ∈ pairOrbit U e`, then `pairOrbit U p = pairOrbit U e`. -/
theorem pairOrbit_eq_of_mem {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {e p : Sym2 (ZMod n)}
    (hp : p ∈ pairOrbit U e) : pairOrbit U p = pairOrbit U e := by
  obtain ⟨u, hu, rfl⟩ := mem_pairOrbit_iff.mp hp
  ext q
  simp only [mem_pairOrbit_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v * u, U.mul_mem hv hu, by simpa using h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v * u⁻¹, U.mul_mem hv (U.inv_mem hu), by simpa using h⟩⟩

/-- Scaling a `U`-orbit of pairs by an element `u ∈ U` leaves the orbit invariant. -/
theorem scalePairFinset_pairOrbit {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {u : (ZMod n)ˣ}
    (hu : u ∈ U) (e : Sym2 (ZMod n)) : scalePairFinset u (pairOrbit U e) = pairOrbit U e := by
  ext p
  simp only [mem_scalePairFinset_iff, mem_pairOrbit_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨u * v, U.mul_mem hu hv, by rw [scalePair_mul, h]; simp⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨u⁻¹ * v, U.mul_mem (U.inv_mem hu) hv, by rw [scalePair_mul, h]⟩⟩

/-- The underlying set of `negOneSubgroup U` is the union of `U` and `-U`. -/
theorem negOneSubgroup_coe_eq_union {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    (negOneSubgroup U : Set (ZMod n)ˣ) =
      (U : Set (ZMod n)ˣ) ∪ (Neg.neg '' (U : Set (ZMod n)ˣ)) := by
  ext g
  simp only [SetLike.mem_coe, mem_negOneSubgroup_iff, Set.mem_union, Set.mem_image]
  exact ⟨fun h ↦ h.imp id fun hng ↦ ⟨-g, hng, neg_neg g⟩,
    fun h ↦ h.imp id fun ⟨u, hu, hgu⟩ ↦ hgu ▸ by simpa using hu⟩

/-- For an admissible subgroup `U`, the sets `U` and `-U` are disjoint. -/
theorem disjoint_neg_coe {n : ℕ} {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) :
    Disjoint (U : Set (ZMod n)ˣ) (Neg.neg '' (U : Set (ZMod n)ˣ)) := by
  rw [Set.disjoint_left]
  rintro u hu ⟨v, hv, hvu⟩
  have hneg : (-1 : (ZMod n)ˣ) = u * v⁻¹ := by rw [← hvu, neg_mul, mul_inv_cancel]
  exact hU.neg_one_notMem (hneg ▸ U.mul_mem hu (U.inv_mem hv))

/-- For an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`,
`Nat.card (negOneSubgroup U) = 2 * Nat.card U`. -/
theorem card_negOneSubgroup {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) : Nat.card (negOneSubgroup U) = 2 * Nat.card U := by
  have e : Bool × U ≃ negOneSubgroup U :=
    { toFun := fun p ↦ if p.1 then ⟨p.2.val, le_negOneSubgroup U p.2.property⟩
        else ⟨-p.2.val, mem_negOneSubgroup_iff.mpr (Or.inr (by simp))⟩
      invFun := fun g ↦
        let _ : Decidable (g.val ∈ U) := Classical.propDecidable _
        if h : g.val ∈ U then (true, ⟨g.val, h⟩)
        else (false, ⟨-g.val, (mem_negOneSubgroup_iff.mp g.property).resolve_left h⟩)
      left_inv := fun ⟨b, u⟩ ↦ by
        cases b with
        | true => simp [u.property]
        | false =>
          have hnot : -u.val ∉ U := fun h ↦
            Set.disjoint_left.mp (disjoint_neg_coe hU) h ⟨u.val, u.property, rfl⟩
          simp [hnot]
      right_inv := fun g ↦ by by_cases h : g.val ∈ U <;> simp [h] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- Every non-identity element of an admissible multiplier subgroup acts without fixed points on
`ZMod n \ {0}`. -/
theorem mul_left_ne_self_of_mem_admissible {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {u : (ZMod n)ˣ} (hu : u ∈ U) (hu1 : u ≠ 1)
    {x : ZMod n} (hx : x ≠ 0) : (u : ZMod n) * x ≠ x := fun hfix ↦
  hx (((hU.isUnit_sub_one hu hu1).mul_right_eq_zero).mp
    (by rw [sub_mul, one_mul, sub_eq_zero]; exact hfix))

/-- For odd `n` and an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`, every non-identity element
of `negOneSubgroup U` acts without fixed points on `ZMod n \ {0}`. -/
theorem mul_left_ne_self_of_mem_negOneSubgroup {n : ℕ} (hodd : Odd n) {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {g : (ZMod n)ˣ} (hg : g ∈ negOneSubgroup U) (hg1 : g ≠ 1)
    {x : ZMod n} (hx : x ≠ 0) : (g : ZMod n) * x ≠ x := by
  rcases mem_negOneSubgroup_iff.mp hg with hgU | hngU
  · exact mul_left_ne_self_of_mem_admissible hU hgU hg1 hx
  · intro hfix
    have hpow_fix : ∀ k : ℕ, ((g : ZMod n) ^ k) * x = x := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih, hfix]
    have hu_pow : (-g) ^ Nat.card U = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (G := U) (x := ⟨-g, hngU⟩))
    have hg_pow : (g : ZMod n) ^ Nat.card U = -1 := by
      rw [show g = -(-g) from (neg_neg g).symm, Units.val_neg, neg_pow, hU.odd_card.neg_one_pow,
        neg_one_mul]
      have : ((-g : (ZMod n)ˣ) : ZMod n) ^ Nat.card U = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu_pow
      rw [this]
    have hneg_fix : -x = x := by simpa [hg_pow] using hpow_fix (Nat.card U)
    have h2x : (2 : ZMod n) * x = 0 := by rw [two_mul, ← neg_add_cancel x, hneg_fix]
    exact hx (((isUnit_two_of_odd hodd).mul_right_eq_zero).mp h2x)

/-- Every non-identity element of an admissible multiplier subgroup acts without fixed points on
unordered pairs of nonzero elements in `ZMod n`. -/
theorem scalePair_ne_self_of_mem_admissible {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {u : (ZMod n)ˣ} (hu : u ∈ U) (hu1 : u ≠ 1)
    {e : Sym2 (ZMod n)} (hzero : (0 : ZMod n) ∉ e) : scalePair u e ≠ e := by
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x ≠ 0 := fun h ↦ hzero (h ▸ Sym2.mem_mk_left x y)
    intro hfix
    rw [scalePair_mk, Sym2.eq_iff] at hfix
    rcases hfix with ⟨hux, _⟩ | ⟨hux, huy⟩
    · exact mul_left_ne_self_of_mem_admissible hU hu hu1 hx hux
    · have hu2_fix : ((u ^ 2 : (ZMod n)ˣ) : ZMod n) * x = x := by
        rw [Units.val_pow_eq_pow_val, sq, mul_assoc, hux, huy]
      have hu2_eq : u ^ 2 = 1 := by
        by_contra hne
        exact mul_left_ne_self_of_mem_admissible hU (U.pow_mem hu 2) hne hx hu2_fix
      exact hU.neg_one_notMem (neg_one_eq_of_sq_eq_one (hU.isUnit_sub_one hu hu1) hu2_eq ▸ hu)

private lemma card_elemOrbit_of_free {n : ℕ} [NeZero n] {H : Subgroup (ZMod n)ˣ} {x : ZMod n}
    (hx : x ≠ 0) (hfree : ∀ h ∈ H, h ≠ 1 → ∀ y : ZMod n, y ≠ 0 → (h : ZMod n) * y ≠ y) :
    (elemOrbit H x).card = Nat.card H := by
  have hset : elemOrbit H x =
      (Set.toFinite (Set.range (fun h : H ↦ (h.val : ZMod n) * x))).toFinset := by
    ext y; simp [elemOrbit]
  rw [hset]
  apply card_image_of_free_action
  intro h₁ h₂ hh
  dsimp only at hh
  by_contra hne
  have hne' : h₁.val * h₂.val⁻¹ ≠ 1 := fun h ↦ hne (Subtype.ext (mul_inv_eq_one.mp h))
  have hfix : ((h₁.val * h₂.val⁻¹ : (ZMod n)ˣ) : ZMod n) * ((h₂.val : ZMod n) * x) =
      (h₂.val : ZMod n) * x := by rw [Units.val_mul, mul_assoc, mul_left_cancel_of_units, hh]
  exact hfree _ (H.mul_mem h₁.property (H.inv_mem h₂.property)) hne' _
    (fun h0 ↦ hx ((h₂.val.isUnit.mul_right_eq_zero).mp h0)) hfix

/-- Every `U`-orbit of a nonzero element `x : ZMod n` has cardinality `Nat.card U`. -/
theorem card_elemOrbit_eq {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {x : ZMod n} (hx : x ≠ 0) :
    (elemOrbit U x).card = Nat.card U :=
  card_elemOrbit_of_free hx fun _ hu hu1 _ hy ↦ mul_left_ne_self_of_mem_admissible hU hu hu1 hy

/-- For odd `n` and an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`, every `G`-orbit of a
nonzero element `x : ZMod n` has cardinality `2 * Nat.card U`. -/
theorem card_elemOrbit_negOneSubgroup_eq {n : ℕ} [NeZero n] (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) {x : ZMod n} (hx : x ≠ 0) :
    (elemOrbit (negOneSubgroup U) x).card = 2 * Nat.card U := by
  rw [← card_negOneSubgroup hU]
  exact card_elemOrbit_of_free hx fun _ hg hg1 _ hy ↦
    mul_left_ne_self_of_mem_negOneSubgroup hodd hU hg hg1 hy

/-- Every `U`-orbit of an unordered pair of nonzero elements in `ZMod n` has cardinality
`Nat.card U`. -/
theorem card_pairOrbit_eq {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {e : Sym2 (ZMod n)} (hzero : (0 : ZMod n) ∉ e) :
    (pairOrbit U e).card = Nat.card U := by
  have hset : pairOrbit U e =
      (Set.toFinite (Set.range (fun u : U ↦ scalePair u.val e))).toFinset := by
    ext p; simp [pairOrbit]
  rw [hset]
  apply card_image_of_free_action
  intro u v huv
  dsimp only at huv
  by_contra hne
  have hne' : u.val * v.val⁻¹ ≠ 1 := fun h ↦ hne (Subtype.ext (mul_inv_eq_one.mp h))
  have hfix : scalePair (u.val * v.val⁻¹) (scalePair v.val e) = scalePair v.val e := by
    rw [scalePair_scalePair, inv_mul_cancel_right, huv]
  exact scalePair_ne_self_of_mem_admissible hU (U.mul_mem u.property (U.inv_mem v.property)) hne'
    (by simpa using hzero) hfix

end FreeActions

/-! ### Orbit Disjointness and Difference Coverage -/

section OrbitDisjoint

/-- The finite set `{x - y, y - x}` of differences associated with an unordered pair `s(x, y)`. -/
def pairDiffs {n : ℕ} (e : Sym2 (ZMod n)) : Finset (ZMod n) :=
  Sym2.lift ⟨fun x y ↦ ({x - y, y - x} : Finset (ZMod n)),
    fun x y ↦ Finset.pair_comm (x - y) (y - x)⟩ e

/-- Unfolding identity for `PaperLib.ZMod.pairDiffs`. -/
theorem pairDiffs_def {n : ℕ} (e : Sym2 (ZMod n)) :
    pairDiffs e = Sym2.lift ⟨fun x y ↦ ({x - y, y - x} : Finset (ZMod n)),
      fun x y ↦ Finset.pair_comm (x - y) (y - x)⟩ e := by rfl

/-- Evaluation of `PaperLib.ZMod.pairDiffs` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem pairDiffs_mk {n : ℕ} (x y : ZMod n) : pairDiffs s(x, y) = {x - y, y - x} := by rfl

/-- Membership characterization for `PaperLib.ZMod.pairDiffs`. -/
theorem mem_pairDiffs_iff {n : ℕ} {e : Sym2 (ZMod n)} {d : ZMod n} :
    d ∈ pairDiffs e ↔ ∃ x y : ZMod n, e = s(x, y) ∧ d = x - y := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, b, rfl, rfl⟩
      · exact ⟨b, a, Sym2.eq_swap, rfl⟩
    · rintro ⟨x, y, h, rfl⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Scaling a pair scales its set of differences by the same unit. -/
@[simp]
theorem pairDiffs_scalePair {n : ℕ} (u : (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    pairDiffs (scalePair u e) = (pairDiffs e).image ((u : ZMod n) * ·) := by
  induction e using Sym2.ind with
  | _ x y =>
    ext d
    simp only [scalePair_mk, pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨x - y, Or.inl rfl, mul_sub _ _ _⟩
      · exact ⟨y - x, Or.inr rfl, mul_sub _ _ _⟩
    · rintro ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl (mul_sub _ _ _); exact Or.inr (mul_sub _ _ _)]

/-- For odd `n`, every non-diagonal pair in `ZMod n` has exactly two distinct differences. -/
theorem card_pairDiffs_eq_two {n : ℕ} (hodd : Odd n) {e : Sym2 (ZMod n)} (he : ¬ e.IsDiag) :
    (pairDiffs e).card = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [pairDiffs_mk, Finset.card_pair]
    intro h
    have h2 : (2 : ZMod n) * (x - y) = 0 := by linear_combination h
    exact he (sub_eq_zero.mp (((isUnit_two_of_odd hodd).mul_right_eq_zero).mp h2))

/-- The finite set of vertices covered by the pairs in `pairOrbit U e`. -/
noncomputable def pairOrbitVerts {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ)
    (e : Sym2 (ZMod n)) : Finset (ZMod n) := (pairOrbit U e).biUnion Sym2.toFinset

/-- Unfolding identity for `PaperLib.ZMod.pairOrbitVerts`. -/
theorem pairOrbitVerts_def {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (e : Sym2 (ZMod n)) :
    pairOrbitVerts U e = (pairOrbit U e).biUnion Sym2.toFinset := by rfl

/-- Membership characterization for `PaperLib.ZMod.pairOrbitVerts`. -/
@[grind =]
theorem mem_pairOrbitVerts_iff {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ} {e : Sym2 (ZMod n)}
    {z : ZMod n} : z ∈ pairOrbitVerts U e ↔ ∃ p ∈ pairOrbit U e, z ∈ p := by simp [pairOrbitVerts]

/-- The vertices covered by `pairOrbit U s(x, y)` form `elemOrbit U x ∪ elemOrbit U y`. -/
@[simp]
theorem pairOrbitVerts_mk {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) (x y : ZMod n) :
    pairOrbitVerts U s(x, y) = elemOrbit U x ∪ elemOrbit U y := by
  ext z
  simp only [mem_pairOrbitVerts_iff, mem_pairOrbit_iff, Finset.mem_union, mem_elemOrbit_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hz⟩
    rw [scalePair_mk, Sym2.mem_iff] at hz
    exact hz.imp (fun h ↦ ⟨u, hu, h.symm⟩) (fun h ↦ ⟨u, hu, h.symm⟩)
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact ⟨scalePair u s(x, y), ⟨u, hu, rfl⟩, by simp⟩

/-- If `y ∉ elemOrbit U x`, then the orbits `elemOrbit U x` and `elemOrbit U y` are disjoint. -/
theorem disjoint_elemOrbit_of_notMem {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    {x y : ZMod n} (hy : y ∉ elemOrbit U x) : Disjoint (elemOrbit U x) (elemOrbit U y) :=
  (disjoint_or_eq_elemOrbit U x y).resolve_right fun h ↦ hy (h ▸ self_mem_elemOrbit U y)

/-- For an admissible multiplier subgroup `U ≤ (ZMod n)ˣ` and distinct nonzero `x, y : ZMod n`,
the pairs in `pairOrbit U s(x, y)` are pairwise disjoint if and only if `y ∉ elemOrbit U x`. -/
theorem pairwise_disjoint_pairOrbit_iff {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {x y : ZMod n} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (∀ p ∈ pairOrbit U s(x, y), ∀ q ∈ pairOrbit U s(x, y), p ≠ q → ∀ z, z ∈ p → z ∉ q) ↔
      y ∉ elemOrbit U x := by
  constructor
  · intro hpair hyOrb
    obtain ⟨v, hv, hvx⟩ := mem_elemOrbit_iff.mp hyOrb
    have hv1 : v ≠ 1 := by rintro rfl; simp only [Units.val_one, one_mul] at hvx; exact hxy hvx
    have hne : scalePair v s(x, y) ≠ s(x, y) :=
      scalePair_ne_self_of_mem_admissible hU hv hv1 (by simp [hx.symm, hy.symm])
    exact hpair _ (mem_pairOrbit_iff.mpr ⟨v, hv, rfl⟩) _ (self_mem_pairOrbit U s(x, y))
      hne y (by rw [scalePair_mk, Sym2.mem_iff]; exact Or.inl hvx.symm) (Sym2.mem_mk_right x y)
  · intro hyNotOrb p hp q hq hpq z hzp hzq
    obtain ⟨u, hu, rfl⟩ := mem_pairOrbit_iff.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_pairOrbit_iff.mp hq
    have huv1 : v⁻¹ * u ≠ 1 := fun h ↦
      hpq (congrArg (fun w ↦ scalePair w s(x, y)) (inv_mul_eq_one.mp h).symm)
    rw [scalePair_mk, Sym2.mem_iff] at hzp hzq
    rcases hzp with rfl | rfl <;> rcases hzq with h | h
    · exact mul_left_ne_self_of_mem_admissible hU (U.mul_mem (U.inv_mem hv) hu) huv1 hx
        (by rw [Units.val_mul, mul_assoc, h, mul_left_cancel_of_units])
    · exact hyNotOrb (mem_elemOrbit_iff.mpr ⟨v⁻¹ * u, U.mul_mem (U.inv_mem hv) hu,
        by rw [Units.val_mul, mul_assoc, h, mul_left_cancel_of_units]⟩)
    · exact hyNotOrb (mem_elemOrbit_iff.mpr ⟨u⁻¹ * v, U.mul_mem (U.inv_mem hu) hv,
        by rw [Units.val_mul, mul_assoc, ← h, mul_left_cancel_of_units]⟩)
    · exact mul_left_ne_self_of_mem_admissible hU (U.mul_mem (U.inv_mem hv) hu) huv1 hy
        (by rw [Units.val_mul, mul_assoc, h, mul_left_cancel_of_units])

/-- If `x, y : ZMod n` are nonzero with `y ∉ elemOrbit U x`, then the vertices covered by
`pairOrbit U s(x, y)` have cardinality `2 * Nat.card U`. -/
theorem card_pairOrbitVerts_eq {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    (hU : IsAdmissibleMultiplier U) {x y : ZMod n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdisj : y ∉ elemOrbit U x) : (pairOrbitVerts U s(x, y)).card = 2 * Nat.card U := by
  rw [pairOrbitVerts_mk, Finset.card_union_of_disjoint (disjoint_elemOrbit_of_notMem hdisj),
    card_elemOrbit_eq hU hx, card_elemOrbit_eq hU hy, two_mul]

/-- The union of `pairDiffs` over all pairs in `pairOrbit U s(x, y)` is the `G`-orbit
`elemOrbit (negOneSubgroup U) (x - y)`. -/
theorem biUnion_pairDiffs_pairOrbit {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ)
    (x y : ZMod n) :
    (pairOrbit U s(x, y)).biUnion pairDiffs = elemOrbit (negOneSubgroup U) (x - y) := by
  ext d
  simp only [Finset.mem_biUnion, mem_pairOrbit_iff, mem_elemOrbit_iff, mem_negOneSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hd⟩
    rw [scalePair_mk, pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨u, Or.inl hu, mul_sub _ _ _⟩
    · exact ⟨-u, Or.inr (by simpa using hu), by rw [Units.val_neg, neg_mul, mul_sub, neg_sub]⟩
  · rintro ⟨g, hg | hng, rfl⟩
    · refine ⟨scalePair g s(x, y), ⟨g, hg, rfl⟩, ?_⟩
      rw [scalePair_mk, pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (mul_sub _ _ _)
    · refine ⟨scalePair (-g) s(x, y), ⟨-g, hng, rfl⟩, ?_⟩
      rw [scalePair_mk, pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (by rw [Units.val_neg]; ring)

/-- For odd `n`, an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`, and distinct `x, y : ZMod n`,
distinct pairs in `pairOrbit U s(x, y)` have disjoint difference sets. -/
theorem pairwise_disjoint_pairDiffs_pairOrbit {n : ℕ} [NeZero n] (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) {x y : ZMod n} (hxy : x ≠ y) :
    (pairOrbit U s(x, y) : Set (Sym2 (ZMod n))).PairwiseDisjoint pairDiffs := by
  intro p hp q hq hpq
  obtain ⟨u, hu, rfl⟩ := mem_pairOrbit_iff.mp hp
  obtain ⟨v, hv, rfl⟩ := mem_pairOrbit_iff.mp hq
  have huv : u ≠ v := fun h ↦ hpq (congrArg (fun w ↦ scalePair w s(x, y)) h)
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  change Disjoint (pairDiffs (scalePair u s(x, y))) (pairDiffs (scalePair v s(x, y)))
  rw [Finset.disjoint_left]
  intro d hdp hdq
  rw [scalePair_mk, pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton] at hdp hdq
  have hunit_eq : ∀ g₁ g₂ : (ZMod n)ˣ, g₁ ∈ negOneSubgroup U → g₂ ∈ negOneSubgroup U →
      (g₁ : ZMod n) * (x - y) = (g₂ : ZMod n) * (x - y) → g₁ = g₂ := fun g₁ g₂ hg₁ hg₂ heq ↦ by
    by_contra hne
    have hne1 : g₂⁻¹ * g₁ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h).symm
    have hfix : ((g₂⁻¹ * g₁ : (ZMod n)ˣ) : ZMod n) * (x - y) = x - y := by
      rw [Units.val_mul, mul_assoc, heq, mul_left_cancel_of_units]
    exact mul_left_ne_self_of_mem_negOneSubgroup hodd hU
      ((negOneSubgroup U).mul_mem ((negOneSubgroup U).inv_mem hg₂) hg₁) hne1 hxy0 hfix
  have hneg_ne : ∀ a b : (ZMod n)ˣ, a ∈ U → b ∈ U → a ≠ -b := fun a b ha hb hab ↦
    Set.disjoint_left.mp (disjoint_neg_coe hU) ha ⟨b, hb, hab.symm⟩
  rcases hdp with rfl | rfl <;> rcases hdq with h | h
  · exact huv (hunit_eq u v (le_negOneSubgroup U hu) (le_negOneSubgroup U hv)
      (by linear_combination h))
  · exact hneg_ne u v hu hv (hunit_eq u (-v) (le_negOneSubgroup U hu)
      (mem_negOneSubgroup_iff.mpr (Or.inr (by simpa)))
      (by rw [Units.val_neg]; linear_combination h))
  · exact hneg_ne v u hv hu (hunit_eq (-u) v
      (mem_negOneSubgroup_iff.mpr (Or.inr (by simpa))) (le_negOneSubgroup U hv)
      (by rw [Units.val_neg]; linear_combination h)).symm
  · exact huv (neg_injective (hunit_eq (-u) (-v)
      (mem_negOneSubgroup_iff.mpr (Or.inr (by simpa)))
      (mem_negOneSubgroup_iff.mpr (Or.inr (by simpa)))
      (by rw [Units.val_neg, Units.val_neg]; linear_combination h)))

end OrbitDisjoint

/-! ### Exact Orbit Counts -/

section OrbitCounts

/-- The finite set of `G`-orbits in `ZMod n \ {0}`, where `G = negOneSubgroup U`. -/
noncomputable def negOneOrbitSet {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) :
    Finset (Finset (ZMod n)) :=
  (Finset.univ.erase (0 : ZMod n)).image (elemOrbit (negOneSubgroup U))

/-- Unfolding identity for `PaperLib.ZMod.negOneOrbitSet`. -/
theorem negOneOrbitSet_def {n : ℕ} [NeZero n] (U : Subgroup (ZMod n)ˣ) :
    negOneOrbitSet U =
      (Finset.univ.erase (0 : ZMod n)).image (elemOrbit (negOneSubgroup U)) := by rfl

/-- Membership characterization for `PaperLib.ZMod.negOneOrbitSet`. -/
@[grind =]
theorem mem_negOneOrbitSet_iff {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    {O : Finset (ZMod n)} :
    O ∈ negOneOrbitSet U ↔ ∃ x : ZMod n, x ≠ 0 ∧ elemOrbit (negOneSubgroup U) x = O := by
  simp [negOneOrbitSet]

/-- For odd `n` and an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`,
`2 * Nat.card U * (negOneOrbitSet U).card = n - 1`. -/
theorem two_mul_card_mul_card_negOneOrbitSet {n : ℕ} [NeZero n] (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) :
    2 * Nat.card U * (negOneOrbitSet U).card = n - 1 := by
  have hbiUnion : (negOneOrbitSet U).biUnion id = Finset.univ.erase (0 : ZMod n) := by
    ext z
    simp only [Finset.mem_biUnion, mem_negOneOrbitSet_iff, id_eq, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      obtain ⟨g, _, rfl⟩ := mem_elemOrbit_iff.mp hz
      exact fun h0 ↦ hx ((g.isUnit.mul_right_eq_zero).mp h0)
    · intro hz
      exact ⟨elemOrbit (negOneSubgroup U) z, ⟨z, hz, rfl⟩,
        self_mem_elemOrbit (negOneSubgroup U) z⟩
  have hdisj : (negOneOrbitSet U : Set (Finset (ZMod n))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨x, _, rfl⟩ := mem_negOneOrbitSet_iff.mp hO₁
    obtain ⟨y, _, rfl⟩ := mem_negOneOrbitSet_iff.mp hO₂
    exact (disjoint_or_eq_elemOrbit (negOneSubgroup U) x y).resolve_right hne
  have hcard_union : (Finset.univ.erase (0 : ZMod n)).card = ∑ O ∈ negOneOrbitSet U, O.card := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]; rfl
  have hsum : ∑ O ∈ negOneOrbitSet U, O.card = (negOneOrbitSet U).card * (2 * Nat.card U) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_negOneOrbitSet_iff.mp hO
    exact card_elemOrbit_negOneSubgroup_eq hodd hU hx
  have herase : (Finset.univ.erase (0 : ZMod n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [mul_comm, ← hsum, ← hcard_union, herase]

/-- For odd `n` and an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`,
`2 * Nat.card U` divides `n - 1`. -/
theorem two_mul_card_dvd_sub_one {n : ℕ} [NeZero n] (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) :
    2 * Nat.card U ∣ n - 1 :=
  ⟨(negOneOrbitSet U).card, (two_mul_card_mul_card_negOneOrbitSet hodd hU).symm⟩

/-- For odd `n` and an admissible multiplier subgroup `U ≤ (ZMod n)ˣ`, the number of `G`-orbits
in `ZMod n \ {0}` is `(n - 1) / (2 * Nat.card U)`. -/
theorem card_negOneOrbitSet {n : ℕ} [NeZero n] (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U) :
    (negOneOrbitSet U).card = (n - 1) / (2 * Nat.card U) := by
  have hpos : 0 < 2 * Nat.card U := by have : 0 < Nat.card U := Nat.card_pos; omega
  rw [← two_mul_card_mul_card_negOneOrbitSet hodd hU, Nat.mul_div_right _ hpos]

end OrbitCounts

/-! ### Private Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma card_zpowers_eq_three {n : ℕ} {u : (ZMod n)ˣ} (hu1 : (u : ZMod n) ≠ 1)
    (hu3 : u ^ 3 = 1) : Nat.card (Subgroup.zpowers u) = 3 := by
  have hord : orderOf u = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hu3) with
      h1 | h3
    · exact absurd (congrArg Units.val (orderOf_eq_one_iff.mp h1)) hu1
    · exact h3
  simp [hord]

/-- Positive witness on `ZMod 7`: the subgroup `U = ⟨2⟩ ≤ (ZMod 7)ˣ` is an admissible multiplier
subgroup of order `3`, yielding `1` orbit of `⟨-1, U⟩` on `(ZMod 7) \ {0}`. -/
private theorem witness_isAdmissibleMultiplier_zmod7 :
    let u : (ZMod 7)ˣ := Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)
    let U : Subgroup (ZMod 7)ˣ := Subgroup.zpowers u
    IsAdmissibleMultiplier U ∧ Nat.card U = 3 ∧ (negOneOrbitSet U).card = 1 := by
  intro u U
  have hu3 : u ^ 3 = 1 := Units.ext (by change (2 : ZMod 7) ^ 3 = 1; decide)
  have hcard : Nat.card U = 3 := card_zpowers_eq_three (by decide) hu3
  have hU : IsAdmissibleMultiplier U := by
    rw [isAdmissibleMultiplier_iff_odd_card_and_prime (by decide)]
    refine ⟨hcard ▸ ⟨1, rfl⟩, fun p hp hdvd g hg hg1 ↦ ?_⟩
    have hp7 : p = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd).resolve_left hp.ne_one
    subst hp7
    intro heq
    exact hg1 (Units.ext (by simpa [ZMod.castHom_self] using heq))
  exact ⟨hU, hcard, by rw [card_negOneOrbitSet (by decide) hU, hcard]⟩

/-- Negative witness on `ZMod 7`: the subgroup `⟨-1⟩ ≤ (ZMod 7)ˣ` contains `-1` and is therefore
not an admissible multiplier subgroup. -/
private theorem witness_not_isAdmissibleMultiplier_neg_one_zmod7 :
    ¬ IsAdmissibleMultiplier (Subgroup.zpowers (-1 : (ZMod 7)ˣ)) :=
  fun hU ↦ hU.neg_one_notMem (Subgroup.mem_zpowers (-1 : (ZMod 7)ˣ))

/-- Sharpness negative witness on `ZMod 21`: the subgroup `U = ⟨4⟩ ≤ (ZMod 21)ˣ` has odd order `3`
and satisfies `-1 ∉ U`, yet is not admissible because `4 - 1 = 3` is not a unit in `ZMod 21`. -/
private theorem witness_not_isAdmissibleMultiplier_zmod21 :
    let u : (ZMod 21)ˣ := Units.mkOfMulEqOne (4 : ZMod 21) 16 (by decide)
    let U : Subgroup (ZMod 21)ˣ := Subgroup.zpowers u
    Nat.card U = 3 ∧ (-1 : (ZMod 21)ˣ) ∉ U ∧ ¬ IsAdmissibleMultiplier U := by
  intro u U
  have hu3 : u ^ 3 = 1 := Units.ext (by change (4 : ZMod 21) ^ 3 = 1; decide)
  have hcard : Nat.card U = 3 := card_zpowers_eq_three (by decide) hu3
  have hneg : (-1 : (ZMod 21)ˣ) ∉ U := by
    intro hmem
    let g : U := ⟨-1, hmem⟩
    have hg1 : g ≠ 1 := fun h ↦ neg_one_ne_one_units (by decide) (congrArg Subtype.val h)
    have hord2 : orderOf g = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (show g ^ 2 = 1 from Subtype.ext (by simp [g]))) with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hg1
      · exact h2
    exact absurd (by rw [← hcard, ← hord2]; exact orderOf_dvd_natCard g : 2 ∣ 3) (by decide)
  have hnotAdm : ¬ IsAdmissibleMultiplier U := by
    intro hU
    have hunit : IsUnit ((u : ZMod 21) - 1) :=
      hU.isUnit_sub_one (Subgroup.mem_zpowers u) fun h ↦ absurd (congrArg Units.val h) (by decide)
    have hval : ((u : ZMod 21) - 1) = (3 : ℕ) := by change (4 : ZMod 21) - 1 = (3 : ZMod 21); decide
    rw [hval, ZMod.isUnit_iff_coprime] at hunit
    exact absurd hunit (by decide)
  exact ⟨hcard, hneg, hnotAdm⟩

end Witnesses

end PaperLib.ZMod
