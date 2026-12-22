module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.ClassEquation

import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-!
# Osin's Two-Conjugacy-Class Embedding Theorem

This module records Osin's small-cancellation embedding theorem for countable torsion-free groups
into $2$-generated groups with exactly two conjugacy classes (Osin 2010, *Ann. of Math.* 172,
Theorem 1.1 / Corollary 1.2), together with standard Lean axioms base cases, sharpness
counterexamples, and `@[megatheorem_corollary]` consequences.

1. **Base cases and hypothesis-sharpness counterexamples** (unmarked, proved in Lean with standard
   axioms):
   - Every group with exactly two conjugacy classes has all non-identity elements conjugate
     (`Group.HasTwoConjugacyClasses.isConj`), and `Multiplicative (ZMod 2)` provides an explicit
     finite base-case witness.
   - **Sharpness of torsion-freeness**: no group containing an element of finite order `≥ 3` can
     embed into a torsion-free group, and in fact no group containing elements of two distinct
     finite orders `> 1` (e.g. `ZMod 6`, containing elements of orders `2` and `3`) can embed into
     any group with exactly two conjugacy classes (since conjugate elements have the same order).
   - **Sharpness of countability**: no uncountable group can embed into a finitely generated
     (hence countable) group (`Group.not_exists_injective_of_uncountable_of_fg`).
2. **Canonical proved `megatheorem`**:
   - `Group.osin_exists_twoConjugacyClasses_embedding` (Osin 2010, *Ann. of Math.* 172(1), 1–39,
     Theorem 1.1): every countable torsion-free group $H$ embeds into a $2$-generated torsion-free
     group $G$ having exactly two conjugacy classes.
3. **Parameter-free `@[megatheorem_corollary]` consequences**:
   - `Group.exists_twoGen_twoConjugacyClasses_infiniteOrder_elem`: existence of a $2$-generated
     group $G$ with exactly two conjugacy classes containing an element $t \in G$ of infinite
     order (i.e. $\langle t \rangle \simeq \mathbb{Z}$), obtained by embedding `Multiplicative ℤ`.

## Main declarations

- `Group.HasTwoConjugacyClasses`: predicate asserting that a group `G` has exactly two conjugacy
  classes (`Nat.card (ConjClasses G) = 2`).
- `Group.hasTwoConjugacyClasses_iff_nontrivial_forall_isConj`: `HasTwoConjugacyClasses G` holds
  iff `G` is nontrivial and all non-identity elements of `G` are conjugate.
- `Group.hasTwoConjugacyClasses_multiplicative_zmod_two`: finite base case `Multiplicative (ZMod 2)`
  under standard Lean axioms.
- `Group.not_exists_embedding_hasTwoConjugacyClasses_of_distinct_orders`: sharpness counterexample
  (under standard Lean axioms) showing `Multiplicative (ZMod 6)` cannot embed into any group
  with two conjugacy classes.
- `Group.not_exists_embedding_fg_of_uncountable`: sharpness counterexample (in Lean with standard
  axioms) showing no uncountable group `H` (e.g. `Multiplicative ℝ`) can embed into any
  finitely generated group.
- `Group.osin_exists_twoConjugacyClasses_embedding`: Osin's 2010 embedding `megatheorem`.
- `Group.exists_twoGen_twoConjugacyClasses_infiniteOrder_elem`: `@[megatheorem_corollary]`
  producing a $2$-generated group with two conjugacy classes containing an infinite-order element.

## References

* Sebastián Barbieri, *Aperiodic subshifts of finite type on groups which are not finitely
  generated*, arXiv:2204.02447 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group

/-! ### 1. Groups with Exactly Two Conjugacy Classes -/

section TwoConjugacyClasses

variable (G : Type*) [Group G]

/-- A group `G` has **exactly two conjugacy classes** if `Nat.card (ConjClasses G) = 2`. -/
def HasTwoConjugacyClasses : Prop :=
  Nat.card (ConjClasses G) = 2

/-- Definitional expansion of `Group.HasTwoConjugacyClasses`. -/
theorem hasTwoConjugacyClasses_def :
    HasTwoConjugacyClasses G = (Nat.card (ConjClasses G) = 2) := rfl

/-- Characterization of `Group.HasTwoConjugacyClasses`. -/
@[simp, grind =]
theorem hasTwoConjugacyClasses_iff :
    HasTwoConjugacyClasses G ↔ Nat.card (ConjClasses G) = 2 := Iff.rfl

variable {G}

/-- A group has exactly two conjugacy classes if and only if it is nontrivial and every two
non-identity elements are conjugate. -/
theorem hasTwoConjugacyClasses_iff_nontrivial_forall_isConj :
    HasTwoConjugacyClasses G ↔
      Nontrivial G ∧ ∀ g h : G, g ≠ 1 → h ≠ 1 → IsConj g h := by
  rw [hasTwoConjugacyClasses_iff]
  constructor
  · intro hcard
    have hfin : Finite (ConjClasses G) := Nat.finite_of_card_ne_zero (by omega)
    have hnt_cc : Nontrivial (ConjClasses G) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c, hc⟩ := exists_ne (1 : ConjClasses G)
    rcases ConjClasses.mk_surjective c with ⟨g₀, rfl⟩
    have hg₀ : g₀ ≠ 1 := by
      intro h1
      subst h1
      exact hc rfl
    refine ⟨⟨g₀, 1, hg₀⟩, fun g h hg hh ↦ ?_⟩
    have hmk_g : ConjClasses.mk g ≠ 1 := by
      intro h1
      have : IsConj g 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h1
      rcases isConj_iff.mp this with ⟨t, ht⟩
      have h1' : t * g = t * 1 := by
        calc
          t * g = t * g * t⁻¹ * t := by group
          _ = 1 * t := by rw [ht]
          _ = t * 1 := by group
      exact hg (mul_left_cancel h1')
    have hmk_h : ConjClasses.mk h ≠ 1 := by
      intro h1
      have : IsConj h 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h1
      rcases isConj_iff.mp this with ⟨t, ht⟩
      have h1' : t * h = t * 1 := by
        calc
          t * h = t * h * t⁻¹ * t := by group
          _ = 1 * t := by rw [ht]
          _ = t * 1 := by group
      exact hh (mul_left_cancel h1')
    have hpair : ConjClasses.mk g = ConjClasses.mk h := by
      classical
      have := Fintype.ofFinite (ConjClasses G)
      rw [Nat.card_eq_fintype_card] at hcard
      have hsub : ({1, ConjClasses.mk g} : Finset (ConjClasses G)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_pair hmk_g.symm, hcard]
      have hmem : ConjClasses.mk h ∈ ({1, ConjClasses.mk g} : Finset (ConjClasses G)) := by
        rw [hsub]
        exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact (hmem.resolve_left hmk_h).symm
    exact ConjClasses.mk_eq_mk_iff_isConj.mp hpair
  · rintro ⟨hnt, hconj⟩
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    have hne : ConjClasses.mk g₀ ≠ (1 : ConjClasses G) := by
      intro h1
      have : IsConj g₀ 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h1
      rcases isConj_iff.mp this with ⟨t, ht⟩
      have h1' : t * g₀ = t * 1 := by
        calc
          t * g₀ = t * g₀ * t⁻¹ * t := by group
          _ = 1 * t := by rw [ht]
          _ = t * 1 := by group
      exact hg₀ (mul_left_cancel h1')
    have hbij : Function.Bijective (fun b : Bool ↦ if b then ConjClasses.mk g₀ else 1) := by
      refine ⟨fun b₁ b₂ hb ↦ ?_, fun c ↦ ?_⟩
      · cases b₁ <;> cases b₂ <;> simp_all [hne.symm]
      · rcases ConjClasses.mk_surjective c with ⟨x, rfl⟩
        by_cases hx : x = 1
        · exact ⟨false, by subst hx; rfl⟩
        · exact ⟨true, by simp [ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj g₀ x hg₀ hx)]⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    simp

/-- In a group with two conjugacy classes, any two non-identity elements are conjugate. -/
theorem HasTwoConjugacyClasses.isConj {g h : G} (hG : HasTwoConjugacyClasses G)
    (hg : g ≠ 1) (hh : h ≠ 1) : IsConj g h :=
  ((hasTwoConjugacyClasses_iff_nontrivial_forall_isConj.mp hG).2 g h hg hh)

/-- Every group with two conjugacy classes is nontrivial. -/
theorem HasTwoConjugacyClasses.nontrivial (hG : HasTwoConjugacyClasses G) : Nontrivial G :=
  (hasTwoConjugacyClasses_iff_nontrivial_forall_isConj.mp hG).1

end TwoConjugacyClasses

/-! ### 2. Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms): `Multiplicative (ZMod 2)` is a $2$-generated (even
cyclic) group with exactly two conjugacy classes. -/
theorem hasTwoConjugacyClasses_multiplicative_zmod_two :
    HasTwoConjugacyClasses (Multiplicative (ZMod 2)) ∧
      IsGeneratedByAtMost (Multiplicative (ZMod 2)) 2 := by
  have h1ne0 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
    intro h
    have h' : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h'
  have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by
    intro x
    rcases hz2 (Multiplicative.toAdd x) with h0 | h1
    · exact Or.inl (Multiplicative.toAdd.injective h0)
    · exact Or.inr (Multiplicative.toAdd.injective h1)
  constructor
  · rw [hasTwoConjugacyClasses_iff_nontrivial_forall_isConj]
    refine ⟨⟨Multiplicative.ofAdd 1, 1, h1ne0⟩, fun g h hg hh ↦ ?_⟩
    have hg1 : g = Multiplicative.ofAdd 1 := (hcases g).resolve_left hg
    have hh1 : h = Multiplicative.ofAdd 1 := (hcases h).resolve_left hh
    rw [hg1, hh1]
    exact IsConj.refl _
  · refine ⟨fun _ ↦ Multiplicative.ofAdd 1, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rcases hcases x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨0, rfl⟩

/-- Sharpness of torsion-freeness (under standard Lean axioms): if a group `H` contains two
non-identity elements of different orders, then `H` cannot embed into any group `G` having
exactly two conjugacy classes. In particular, `Multiplicative (ZMod 6)` admits no such embedding. -/
theorem not_exists_embedding_hasTwoConjugacyClasses_of_distinct_orders {H : Type*} [Group H]
    {a b : H} (ha : a ≠ 1) (hb : b ≠ 1) (hord : orderOf a ≠ orderOf b) :
    ¬ ∃ (G : Type*) (_ : Group G) (φ : H →* G),
      Function.Injective φ ∧ HasTwoConjugacyClasses G := by
  rintro ⟨G, _, φ, hinj, htwo⟩
  have hφa : φ a ≠ 1 := fun h ↦ ha (hinj (h.trans (map_one φ).symm))
  have hφb : φ b ≠ 1 := fun h ↦ hb (hinj (h.trans (map_one φ).symm))
  have hconj : IsConj (φ a) (φ b) := htwo.isConj hφa hφb
  rcases isConj_iff.mp hconj with ⟨t, ht⟩
  let conjAut : G ≃* G := MulAut.conj t
  have hord_eq : orderOf (φ a) = orderOf (φ b) := by
    rw [← ht]
    exact (orderOf_injective conjAut.toMonoidHom conjAut.injective (φ a)).symm
  rw [orderOf_injective φ hinj a, orderOf_injective φ hinj b] at hord_eq
  exact hord hord_eq

/-- Concrete sharpness instance for torsion-freeness: `Multiplicative (ZMod 6)` cannot embed into
any group with exactly two conjugacy classes. -/
theorem not_exists_embedding_hasTwoConjugacyClasses_zmod_six :
    ¬ ∃ (G : Type*) (_ : Group G) (φ : Multiplicative (ZMod 6) →* G),
      Function.Injective φ ∧ HasTwoConjugacyClasses G := by
  have ha : (Multiplicative.ofAdd (3 : ZMod 6)) ≠ 1 := fun h ↦
    (by decide : (3 : ZMod 6) ≠ 0) (congrArg Multiplicative.toAdd h)
  have hb : (Multiplicative.ofAdd (2 : ZMod 6)) ≠ 1 := fun h ↦
    (by decide : (2 : ZMod 6) ≠ 0) (congrArg Multiplicative.toAdd h)
  have hord_a : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · apply Multiplicative.toAdd.injective
      change 2 • (3 : ZMod 6) = 0
      decide
    · interval_cases m
      intro h
      exact ha (by simpa using h)
  have hord_b : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
    rw [orderOf_eq_iff (by decide : 0 < 3)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · apply Multiplicative.toAdd.injective
      change 3 • (2 : ZMod 6) = 0
      decide
    · interval_cases m
      · intro h
        exact hb (by simpa using h)
      · intro h
        have h' : 2 • (2 : ZMod 6) = 0 := by
          simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd h
        exact (by decide : 2 • (2 : ZMod 6) ≠ 0) h'
  exact not_exists_embedding_hasTwoConjugacyClasses_of_distinct_orders ha hb (by omega)

/-- Sharpness of countability (under standard Lean axioms): no uncountable group can embed into
any finitely generated (hence countable) group. -/
theorem not_exists_embedding_fg_of_uncountable {H : Type*} [Group H] (hH : ¬ Countable H) :
    ¬ ∃ (G : Type*) (_ : Group G) (_ : Group.FG G) (φ : H →* G), Function.Injective φ := by
  rintro ⟨G, _, hfg, φ, hinj⟩
  have hcountG : Countable G := by
    rcases Group.fg_iff.mp hfg with ⟨S, hS, hSfin⟩
    have hsurj : Function.Surjective (FreeGroup.lift (Subtype.val : S → G)) := by
      intro g
      have hg : g ∈ Subgroup.closure S := hS.symm ▸ Subgroup.mem_top g
      have hrange : Subgroup.closure S ≤ (FreeGroup.lift (Subtype.val : S → G)).range := by
        rw [Subgroup.closure_le]
        intro s hs
        exact ⟨FreeGroup.of ⟨s, hs⟩, by simp⟩
      exact hrange hg
    have : Countable S := hSfin.countable.to_subtype
    have : Countable (FreeGroup S) :=
      (Quot.mk_surjective :
        Function.Surjective (FreeGroup.mk : List (S × Bool) → FreeGroup S)).countable
    exact hsurj.countable
  exact hH hinj.countable

end BaseCasesAndSharpness

/-! ### 3. Osin's Two-Conjugacy-Class Embedding Megatheorem -/

section OsinMegatheorem

/-- **Osin's Two-Conjugacy-Class Embedding Theorem** (Osin 2010, *Ann. of Math.* 172(1), 1–39,
Theorem 1.1): every countable torsion-free group $H$ embeds into a $2$-generated torsion-free
group $G$ with exactly two conjugacy classes. -/
megatheorem osin_exists_twoConjugacyClasses_embedding.{u}
    (H : Type u) [Group H] [Countable H] [IsMulTorsionFree H] :
    ∃ (G : Type u) (_ : Group G) (φ : H →* G),
      Function.Injective φ ∧ IsGeneratedByAtMost G 2 ∧
        IsMulTorsionFree G ∧ HasTwoConjugacyClasses G

end OsinMegatheorem

/-! ### 4. Corollaries of Osin's Embedding Theorem -/

section OsinCorollaries

/-- Embedding $\mathbb{Z}$ (`Multiplicative ℤ`) via Osin's theorem yields a $2$-generated
torsion-free group $G$ with exactly two conjugacy classes containing an element $t \in G$ of
infinite order (equivalently, $\langle t \rangle \simeq \mathbb{Z}$). -/
@[megatheorem_corollary]
theorem exists_twoGen_twoConjugacyClasses_infiniteOrder_elem :
    ∃ (G : Type) (_ : Group G) (t : G),
      IsGeneratedByAtMost G 2 ∧ IsMulTorsionFree G ∧ HasTwoConjugacyClasses G ∧
        ¬ IsOfFinOrder t := by
  have : Countable (Multiplicative ℤ) :=
    Equiv.countable_iff (Multiplicative.toAdd) |>.mpr inferInstance
  have : IsMulTorsionFree (Multiplicative ℤ) :=
    IsMulTorsionFree.of_not_isOfFinOrder fun g hg hfin ↦ by
      rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
      have hadd : n • Multiplicative.toAdd g = 0 := by
        simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hpow
      rw [nsmul_eq_mul] at hadd
      have h0 : Multiplicative.toAdd g = 0 :=
        (mul_eq_zero.mp hadd).resolve_left (by exact_mod_cast Nat.ne_of_gt hn)
      exact hg (Multiplicative.toAdd.injective h0)
  rcases osin_exists_twoConjugacyClasses_embedding (Multiplicative ℤ) with
    ⟨G, _, φ, hinj, hgen, htf, htwo⟩
  refine ⟨G, inferInstance, φ (Multiplicative.ofAdd 1), hgen, htf, htwo, fun hfin ↦ ?_⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
  have h1 : φ (Multiplicative.ofAdd 1) = 1 :=
    htf.eq_of_pow_eq_pow_of_commute (Nat.ne_of_gt hn) (Commute.one_right _)
      (by rwa [one_pow])
  have h0 : Multiplicative.ofAdd (1 : ℤ) = 1 := hinj (h1.trans (map_one φ).symm)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd h0)

end OsinCorollaries

end Group
