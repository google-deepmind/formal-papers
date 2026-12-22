/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic

import Mathlib.Algebra.Group.Irreducible.Defs

/-!
# Equidivisible Monoids, Conical Monoids, and Levi's Characterization of Free Monoids

Foundations for equidivisible monoids, conical monoids, and F. W. Levi's 1944 characterization
of free monoids among monoids admitting a monoid homomorphism into `Multiplicative ℕ` with
trivial kernel.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Monoid.IsEquidivisible`: equidivisibility predicate on a monoid `M`.
- `PaperLib.Monoid.IsConical`: predicate asserting that `Mˣ` is subsingleton.
- `PaperLib.Monoid.IsFreeMonoid`: predicate asserting `M ≃* FreeMonoid A` for some `A : Type u`.
- `PaperLib.FreeMonoid.lengthHom`: word-length monoid homomorphism
  `FreeMonoid α →* Multiplicative ℕ`.

## Main results

- `PaperLib.MulEquiv.isEquidivisible_iff`, `PaperLib.MulEquiv.isConical_iff`,
  `PaperLib.MulEquiv.isFreeMonoid_iff`: invariance of equidivisibility, conicality, and freeness
  under multiplicative monoid isomorphisms.
- `PaperLib.FreeMonoid.isFreeMonoid`, `PaperLib.FreeMonoid.isConical`,
  `PaperLib.FreeMonoid.isEquidivisible`, `PaperLib.FreeMonoid.lengthHom_eq_one_iff`: free
  monoids are conical and equidivisible, with trivial kernel for `lengthHom`.
- `PaperLib.Monoid.isFreeMonoid_iff_isEquidivisible`: Levi's characterization of free monoids.
- `PaperLib.Monoid.isEquidivisible_multiplicative_int`,
  `PaperLib.Monoid.not_isFreeMonoid_multiplicative_int`,
  `PaperLib.Monoid.not_isEquidivisible_prod_multiplicative_nat`: counterexamples witnessing the
  sharpness of conicality and equidivisibility in Levi's theorem.

## References

- F. W. Levi, "On semigroups," *Bull. Calcutta Math. Soc.* **36** (1944), 141–146.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume II*, Mathematical
  Surveys **7**, American Mathematical Society, Providence, RI, 1967,
  doi:10.1090/surv/007.2, ISBN 978-0-8218-0272-4.
- J. D. McKnight and A. J. Storey, "Equidivisible semigroups," *Journal of Algebra* **12**
  (1969), 24–48, doi:10.1016/0021-8693(69)90015-5.
- G. Lallement, *Semigroups and Combinatorial Applications*, John Wiley & Sons, New York, 1979,
  Chapter 5, Proposition 1.5 and Corollary 1.6.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001, ISBN 0-19-851194-9.
- J. Almeida, *Finite Semigroups and Universal Algebra*, World Scientific, Singapore, 1995,
  doi:10.1142/2481, ISBN 978-981-02-1895-9.
* Mark V. Lawson, Alina Vdovina, *Generalizations of free monoids*, arXiv:2403.18449 (2024)
  (source licensed under CC BY 4.0).

## Tags

semigroup, free monoid, equidivisible monoid, conical monoid, Levi characterization
-/

universe u v

public section

namespace PaperLib

namespace Monoid

section Predicates

variable (M : Type u) [Monoid M]

/-- A monoid `M` is *equidivisible* if whenever `a * b = c * d` in `M`, there exists `t : M`
such that either (`c = a * t` and `b = t * d`) or (`a = c * t` and `d = t * b`). -/
@[expose] def IsEquidivisible : Prop :=
  ∀ a b c d : M, a * b = c * d → ∃ t : M, (c = a * t ∧ b = t * d) ∨ (a = c * t ∧ d = t * b)

/-- Definitional unfolding of `PaperLib.Monoid.IsEquidivisible`. -/
lemma isEquidivisible_def :
    IsEquidivisible M =
      ∀ a b c d : M, a * b = c * d →
        ∃ t : M, (c = a * t ∧ b = t * d) ∨ (a = c * t ∧ d = t * b) :=
  rfl

/-- Characterization of `PaperLib.Monoid.IsEquidivisible`. -/
theorem isEquidivisible_iff :
    IsEquidivisible M ↔
      ∀ a b c d : M, a * b = c * d →
        ∃ t : M, (c = a * t ∧ b = t * d) ∨ (a = c * t ∧ d = t * b) :=
  Iff.rfl

/-- A monoid `M` is *conical* if its group of units `Mˣ` is subsingleton. -/
@[expose] def IsConical : Prop := Subsingleton Mˣ

/-- Definitional unfolding of `PaperLib.Monoid.IsConical`. -/
lemma isConical_def : IsConical M = Subsingleton Mˣ := rfl

/-- Characterization of `PaperLib.Monoid.IsConical`. -/
@[simp, grind =]
theorem isConical_iff : IsConical M ↔ Subsingleton Mˣ := Iff.rfl

/-- A monoid `M` is conical if and only if every unit of `M` equals `1`. -/
theorem isConical_iff_isUnit_eq_one :
    IsConical M ↔ ∀ x : M, IsUnit x → x = 1 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨fun u v ↦ Units.ext ?_⟩⟩
  · obtain ⟨u, rfl⟩ := hx
    exact congrArg Units.val (h.elim u 1)
  · rw [h u.val u.isUnit, h v.val v.isUnit]

/-- A monoid `M : Type u` is a *free monoid* if it is isomorphic to `FreeMonoid A`
for some alphabet `A : Type u`. -/
@[expose] def IsFreeMonoid : Prop := ∃ A : Type u, Nonempty (M ≃* FreeMonoid A)

/-- Definitional unfolding of `PaperLib.Monoid.IsFreeMonoid`. -/
lemma isFreeMonoid_def : IsFreeMonoid M = ∃ A : Type u, Nonempty (M ≃* FreeMonoid A) := rfl

/-- Characterization of `PaperLib.Monoid.IsFreeMonoid`. -/
theorem isFreeMonoid_iff :
    IsFreeMonoid M ↔ ∃ A : Type u, Nonempty (M ≃* FreeMonoid A) :=
  Iff.rfl

end Predicates

end Monoid

namespace MulEquiv

private lemma isEquidivisible_of_mulEquiv {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (e : M ≃* N) (hM : Monoid.IsEquidivisible M) : Monoid.IsEquidivisible N := by
  intro a b c d hab
  have heq : e.symm a * e.symm b = e.symm c * e.symm d := by
    rw [← map_mul, ← map_mul, hab]
  obtain ⟨t, h1 | h2⟩ := hM (e.symm a) (e.symm b) (e.symm c) (e.symm d) heq
  · refine ⟨e t, Or.inl ⟨?_, ?_⟩⟩
    · simpa using congrArg e h1.1
    · simpa using congrArg e h1.2
  · refine ⟨e t, Or.inr ⟨?_, ?_⟩⟩
    · simpa using congrArg e h2.1
    · simpa using congrArg e h2.2

/-- Equidivisibility is preserved by multiplicative monoid isomorphisms. -/
theorem isEquidivisible_iff {M : Type u} {N : Type v} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.IsEquidivisible M ↔ Monoid.IsEquidivisible N :=
  ⟨isEquidivisible_of_mulEquiv e, isEquidivisible_of_mulEquiv e.symm⟩

/-- Conicality is preserved by multiplicative monoid isomorphisms. -/
theorem isConical_iff {M : Type u} {N : Type v} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.IsConical M ↔ Monoid.IsConical N := by
  simp only [Monoid.isConical_iff_isUnit_eq_one]
  refine ⟨fun hM y hy ↦ ?_, fun hN x hx ↦ ?_⟩
  · have h1 := hM (e.symm y) (IsUnit.map e.symm.toMonoidHom hy)
    simpa using congrArg e h1
  · have h1 := hN (e x) (IsUnit.map e.toMonoidHom hx)
    simpa using congrArg e.symm h1

/-- Being a free monoid is invariant under monoid isomorphisms within the same universe. -/
theorem isFreeMonoid_iff {M N : Type u} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.IsFreeMonoid M ↔ Monoid.IsFreeMonoid N :=
  ⟨fun ⟨A, ⟨f⟩⟩ ↦ ⟨A, ⟨e.symm.trans f⟩⟩, fun ⟨A, ⟨f⟩⟩ ↦ ⟨A, ⟨e.trans f⟩⟩⟩

end MulEquiv

namespace FreeMonoid

/-- Every free monoid `FreeMonoid α` is a free monoid in the sense of
`PaperLib.Monoid.IsFreeMonoid`. -/
theorem isFreeMonoid (α : Type u) : Monoid.IsFreeMonoid (FreeMonoid α) :=
  ⟨α, ⟨MulEquiv.refl _⟩⟩

/-- Every free monoid `FreeMonoid α` is conical. -/
theorem isConical (α : Type u) : Monoid.IsConical (FreeMonoid α) :=
  ⟨fun u v ↦ Subsingleton.elim u v⟩

/-- Every free monoid `FreeMonoid α` is equidivisible. -/
theorem isEquidivisible (α : Type u) : Monoid.IsEquidivisible (FreeMonoid α) := by
  intro a b c d h
  have hl : a.toList ++ b.toList = c.toList ++ d.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg _root_.FreeMonoid.toList h
  rcases List.append_eq_append_iff.mp hl with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
  · refine ⟨_root_.FreeMonoid.ofList t, Or.inl ⟨?_, ?_⟩⟩ <;> ext1
    · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using ht1
    · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using ht2
  · refine ⟨_root_.FreeMonoid.ofList t, Or.inr ⟨?_, ?_⟩⟩ <;> ext1
    · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using ht1
    · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using ht2

/-- The word-length monoid homomorphism `FreeMonoid α →* Multiplicative ℕ`. -/
@[expose] def lengthHom (α : Type u) : FreeMonoid α →* Multiplicative ℕ where
  toFun w := Multiplicative.ofAdd w.toList.length
  map_one' := rfl
  map_mul' u v := by
    change Multiplicative.ofAdd (u.toList ++ v.toList).length =
      Multiplicative.ofAdd u.toList.length * Multiplicative.ofAdd v.toList.length
    rw [List.length_append, ofAdd_add]

/-- Definitional unfolding of `PaperLib.FreeMonoid.lengthHom`. -/
lemma lengthHom_def (α : Type u) (w : FreeMonoid α) :
    lengthHom α w = Multiplicative.ofAdd w.toList.length :=
  rfl

/-- Applying `lengthHom` gives the list length of a word in `FreeMonoid α`. -/
@[simp, grind =]
theorem lengthHom_apply (α : Type u) (w : FreeMonoid α) :
    Multiplicative.toAdd (lengthHom α w) = w.toList.length :=
  rfl

/-- Every generator `of a` has length `1` under `lengthHom`. -/
theorem lengthHom_of (α : Type u) (a : α) :
    Multiplicative.toAdd (lengthHom α (_root_.FreeMonoid.of a)) = 1 :=
  rfl

/-- `lengthHom` sends the identity word `1` to `1`. -/
theorem lengthHom_one (α : Type u) : lengthHom α 1 = 1 :=
  map_one (lengthHom α)

/-- `lengthHom` sends a product `u * v` to `lengthHom α u * lengthHom α v`. -/
theorem lengthHom_mul (α : Type u) (u v : FreeMonoid α) :
    lengthHom α (u * v) = lengthHom α u * lengthHom α v :=
  map_mul (lengthHom α) u v

/-- An element of `FreeMonoid α` has image `1` (word length `0`) under `lengthHom` if and only
if it is `1`. -/
@[simp, grind =]
theorem lengthHom_eq_one_iff {α : Type u} {w : FreeMonoid α} :
    lengthHom α w = 1 ↔ w = 1 := by
  rw [lengthHom_def]
  constructor
  · intro h
    have hl : w.toList.length = 0 := congrArg Multiplicative.toAdd h
    exact _root_.FreeMonoid.ext (List.length_eq_zero_iff.mp hl)
  · rintro rfl
    rfl

end FreeMonoid

namespace Monoid

section Levi

private lemma isConical_of_hom_eq_one {M : Type u} [Monoid M]
    (θ : M →* Multiplicative ℕ) (hθ : ∀ x : M, θ x = 1 → x = 1) :
    IsConical M := by
  rw [isConical_iff_isUnit_eq_one]
  intro x ⟨u, hu⟩
  subst hu
  have hsum : Multiplicative.toAdd (θ u.val) + Multiplicative.toAdd (θ u.inv) = 0 := by
    have h1 : θ u.val * θ u.inv = 1 := by
      rw [← map_mul, u.val_inv, map_one]
    exact (congrArg Multiplicative.toAdd h1).trans rfl
  exact hθ u.val (congrArg Multiplicative.ofAdd (Nat.eq_zero_of_add_eq_zero_right hsum))

private lemma exists_irreducible_factorization {M : Type u} [Monoid M]
    (θ : M →* Multiplicative ℕ) (hθ : ∀ x : M, θ x = 1 → x = 1) :
    ∀ n : ℕ, ∀ x : M, Multiplicative.toAdd (θ x) = n →
      ∃ w : FreeMonoid {a : M // Irreducible a}, FreeMonoid.lift Subtype.val w = x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    by_cases hx0 : n = 0
    · refine ⟨1, ?_⟩
      rw [map_one]
      have hx1 : θ x = 1 := congrArg Multiplicative.ofAdd (hx.trans hx0)
      exact (hθ x hx1).symm
    · have hnotUnit : ¬ IsUnit x := by
        intro hu
        have hcon := isConical_of_hom_eq_one θ hθ
        have hx1 : x = 1 := (isConical_iff_isUnit_eq_one M).mp hcon x hu
        apply hx0
        rw [← hx, hx1, map_one]
        rfl
      rcases irreducible_or_factor hnotUnit with hirr | ⟨b, c, hbU, hcU, rfl⟩
      · exact ⟨FreeMonoid.of ⟨x, hirr⟩, rfl⟩
      · have hpos_b : 0 < Multiplicative.toAdd (θ b) := by
          refine Nat.pos_of_ne_zero fun hb0 ↦ hbU ?_
          rw [hθ b (congrArg Multiplicative.ofAdd hb0)]
          exact isUnit_one
        have hpos_c : 0 < Multiplicative.toAdd (θ c) := by
          refine Nat.pos_of_ne_zero fun hc0 ↦ hcU ?_
          rw [hθ c (congrArg Multiplicative.ofAdd hc0)]
          exact isUnit_one
        have hadd : Multiplicative.toAdd (θ b) + Multiplicative.toAdd (θ c) = n := by
          have hm := congrArg Multiplicative.toAdd (θ.map_mul b c)
          exact hm.symm.trans hx
        have hlt_b : Multiplicative.toAdd (θ b) < n := by omega
        have hlt_c : Multiplicative.toAdd (θ c) < n := by omega
        obtain ⟨wb, hwb⟩ := ih _ hlt_b b rfl
        obtain ⟨wc, hwc⟩ := ih _ hlt_c c rfl
        exact ⟨wb * wc, by rw [map_mul, hwb, hwc]⟩

private lemma lift_irreducible_ne_one {M : Type u} [Monoid M]
    (θ : M →* Multiplicative ℕ)
    (hpos : ∀ a : {x : M // Irreducible x}, 0 < Multiplicative.toAdd (θ a.val))
    (a : {x : M // Irreducible x}) (u : FreeMonoid {x : M // Irreducible x}) :
    a.val * FreeMonoid.lift Subtype.val u ≠ 1 := by
  intro h1
  have h0 : Multiplicative.toAdd (θ a.val) +
      Multiplicative.toAdd (θ (FreeMonoid.lift Subtype.val u)) = 0 := by
    have hm := congrArg (fun z ↦ Multiplicative.toAdd (θ z)) h1
    simpa [map_mul] using hm
  have ha := hpos a
  omega

private lemma irreducible_head_eq_of_factor {M : Type u} [Monoid M]
    (hunit_eq : ∀ x : M, IsUnit x → x = 1)
    {a b : {x : M // Irreducible x}} {t : M} (hfac : b.val = a.val * t) :
    a = b ∧ t = 1 := by
  have htU : IsUnit t := by
    rcases b.property.isUnit_or_isUnit hfac with haU | htU
    · exact absurd haU a.property.not_isUnit
    · exact htU
  have ht1 : t = 1 := hunit_eq t htU
  exact ⟨Subtype.ext (by rw [hfac, ht1, mul_one]), ht1⟩

private lemma lift_irreducible_injective {M : Type u} [Monoid M]
    (hEq : IsEquidivisible M) (θ : M →* Multiplicative ℕ) (hθ : ∀ x : M, θ x = 1 → x = 1) :
    Function.Injective (FreeMonoid.lift (Subtype.val : {a : M // Irreducible a} → M)) := by
  have hcon := isConical_of_hom_eq_one θ hθ
  have hunit_eq : ∀ x : M, IsUnit x → x = 1 := (isConical_iff_isUnit_eq_one M).mp hcon
  have hpos : ∀ a : {x : M // Irreducible x}, 0 < Multiplicative.toAdd (θ a.val) := by
    intro a
    refine Nat.pos_of_ne_zero fun ha0 ↦ a.property.not_isUnit ?_
    rw [hθ a.val (congrArg Multiplicative.ofAdd ha0)]
    exact isUnit_one
  intro w₁
  induction w₁ using FreeMonoid.mulRecOn with
  | one =>
    intro w₂ hw
    induction w₂ using FreeMonoid.mulCasesOn with
    | one => rfl
    | of_mul b u₂ =>
      simp only [map_one, map_mul, FreeMonoid.lift_eval_of] at hw
      exact absurd hw.symm (lift_irreducible_ne_one θ hpos b u₂)
  | of_mul a u₁ ih =>
    intro w₂ hw
    induction w₂ using FreeMonoid.mulCasesOn with
    | one =>
      simp only [map_one, map_mul, FreeMonoid.lift_eval_of] at hw
      exact absurd hw (lift_irreducible_ne_one θ hpos a u₁)
    | of_mul b u₂ =>
      have hmul : a.val * FreeMonoid.lift Subtype.val u₁ =
          b.val * FreeMonoid.lift Subtype.val u₂ := by
        simpa [map_mul, FreeMonoid.lift_eval_of] using hw
      obtain ⟨t, ⟨hbt, hut⟩ | ⟨hat, hut⟩⟩ := hEq _ _ _ _ hmul
      · obtain ⟨hab, ht1⟩ := irreducible_head_eq_of_factor hunit_eq hbt
        subst hab
        rw [ht1, one_mul] at hut
        rw [ih hut]
      · obtain ⟨hba, ht1⟩ := irreducible_head_eq_of_factor hunit_eq hat
        subst hba
        rw [ht1, one_mul] at hut
        rw [ih hut.symm]

/-- **Levi's Theorem (1944)**: A monoid `M` is isomorphic to a free monoid if and only if
`M` is equidivisible and admits a monoid homomorphism `θ : M →* Multiplicative ℕ` whose
kernel `{x | θ x = 1}` is trivial. -/
theorem isFreeMonoid_iff_isEquidivisible (M : Type u) [Monoid M] :
    IsFreeMonoid M ↔
      IsEquidivisible M ∧ ∃ θ : M →* Multiplicative ℕ, ∀ x : M, θ x = 1 → x = 1 := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    refine ⟨(MulEquiv.isEquidivisible_iff e).mpr (FreeMonoid.isEquidivisible A), ?_⟩
    refine ⟨(FreeMonoid.lengthHom A).comp e.toMonoidHom, fun x hx ↦ ?_⟩
    have hx1 : e x = 1 := (FreeMonoid.lengthHom_eq_one_iff).mp hx
    simpa using congrArg e.symm hx1
  · rintro ⟨hEq, θ, hθ⟩
    refine ⟨{a : M // Irreducible a}, ⟨(MulEquiv.ofBijective
      (_root_.FreeMonoid.lift (Subtype.val : {a : M // Irreducible a} → M))
      ⟨lift_irreducible_injective hEq θ hθ, fun x ↦ ?_⟩).symm⟩⟩
    exact exists_irreducible_factorization θ hθ (Multiplicative.toAdd (θ x)) x rfl

end Levi

section Examples

/-- The additive integers (written multiplicatively as `Multiplicative ℤ`) are equidivisible. -/
theorem isEquidivisible_multiplicative_int : IsEquidivisible (Multiplicative ℤ) := by
  intro a b c d hab
  have hsum : Multiplicative.toAdd a + Multiplicative.toAdd b =
      Multiplicative.toAdd c + Multiplicative.toAdd d :=
    congrArg Multiplicative.toAdd hab
  refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd c - Multiplicative.toAdd a), Or.inl ⟨?_, ?_⟩⟩
  · apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd c =
      Multiplicative.toAdd a + (Multiplicative.toAdd c - Multiplicative.toAdd a)
    omega
  · apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd b =
      (Multiplicative.toAdd c - Multiplicative.toAdd a) + Multiplicative.toAdd d
    omega

/-- `Multiplicative ℤ` is not a free monoid, witnessing the sharpness of Levi's kernel
condition `∀ x, θ x = 1 → x = 1`. -/
theorem not_isFreeMonoid_multiplicative_int : ¬ IsFreeMonoid (Multiplicative ℤ) := by
  rintro ⟨A, ⟨e⟩⟩
  have hcon : IsConical (FreeMonoid A) := FreeMonoid.isConical A
  rw [← MulEquiv.isConical_iff e, isConical_iff_isUnit_eq_one] at hcon
  have hne : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 := by
    intro h
    have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h
    omega
  exact hne (hcon (Multiplicative.ofAdd (1 : ℤ))
    ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1), rfl, rfl⟩, rfl⟩)

/-- The direct product `Multiplicative ℕ × Multiplicative ℕ` is not equidivisible, witnessing
the sharpness of equidivisibility in Levi's theorem (even though `(x, y) ↦ x + y` has trivial
kernel). -/
theorem not_isEquidivisible_prod_multiplicative_nat :
    ¬ IsEquidivisible (Multiplicative ℕ × Multiplicative ℕ) := by
  intro hEq
  let a : Multiplicative ℕ × Multiplicative ℕ := (Multiplicative.ofAdd 1, 1)
  let b : Multiplicative ℕ × Multiplicative ℕ := (1, Multiplicative.ofAdd 1)
  let c : Multiplicative ℕ × Multiplicative ℕ := (1, Multiplicative.ofAdd 1)
  let d : Multiplicative ℕ × Multiplicative ℕ := (Multiplicative.ofAdd 1, 1)
  have hab : a * b = c * d := rfl
  obtain ⟨t, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := hEq a b c d hab
  · have : 0 = 1 + Multiplicative.toAdd t.1 := congrArg (Multiplicative.toAdd ∘ Prod.fst) h1
    omega
  · have : 0 = 1 + Multiplicative.toAdd t.2 := congrArg (Multiplicative.toAdd ∘ Prod.snd) h2
    omega

end Examples

end Monoid

end PaperLib
