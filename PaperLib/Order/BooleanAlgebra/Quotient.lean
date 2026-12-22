module

public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.PrimeIdeal

import TauCeti.Order.SymmDiff

/-!
# Relative Principal-Interval Algebras, Direct-Factor Splitting, and Boolean Ideal Quotients

This module develops the relative interval, direct-factor splitting, congruence, and quotient
theory of generalized Boolean algebras and Boolean algebras:

1. **Principal-interval algebras and Peirce splitting**: Lower intervals `Set.Iic a` (`[⊥, a]`) in
   generalized and complete Boolean algebras carry diamond-free `BooleanAlgebra` and
   `CompleteBooleanAlgebra` instances (`Set.Iic.instBooleanAlgebra`,
   `Set.Iic.instCompleteBooleanAlgebra`). Relativization `BooleanAlgebra.restrictIic a`
   (`x ↦ x ⊓ a`)
   is a surjective bounded lattice homomorphism and `BooleanAlgebra.splitIicOrderIso a` gives the
   Peirce order isomorphism `B ≃o Set.Iic a × Set.Iic aᶜ` with inverse `(u, v) ↦ u ⊔ v`.
2. **Symmetric-difference congruences and quotient Boolean algebras**: For `I : Order.Ideal B`, the
   relation `x ∆ y ∈ I` (`Order.Ideal.symmDiffSetoid`) equips `Order.Ideal.BooleanQuotient I`
   (`B / I`) with an explicit `BooleanAlgebra` structure, surjective projection
   `Order.Ideal.mkBooleanQuotient I`, and universal descent `Order.Ideal.liftBooleanQuotient`.
3. **Kernel ideals, Isomorphism Theorems, and Ideal Correspondence**: Every `BoundedLatticeHom` has
   kernel ideal `BoundedLatticeHom.kerIdeal` and range subalgebra
   `BoundedLatticeHom.rangeSubalgebra`, satisfying injectivity iff `f.kerIdeal = ⊥`, the First
   Isomorphism Theorem (`BoundedLatticeHom.quotientKerOrderIsoRange`,
   `BoundedLatticeHom.quotientKerOrderIsoOfSurjective`), the principal-factor isomorphism
   `BooleanAlgebra.quotientPrincipalComplOrderIso`, the Lattice Correspondence Theorem
   `Order.Ideal.quotientIdealOrderIso`, and the Third Isomorphism Theorem
   `Order.Ideal.quotientQuotientOrderIso`.
4. **Properness, simple quotients, and separation witnesses**: `I.BooleanQuotient` is nontrivial
   iff `I.IsProper`, and is simple (`IsSimpleOrder`, isomorphic to `Bool` via
   `Order.Ideal.booleanQuotientOrderIsoBool`) iff `I.IsPrime` (iff `I.IsMaximal`), separated on
   `Bool × Bool` by `Order.Ideal.principal (true, false)` versus `⊥`.

## Main declarations

- `Set.Iic.instBooleanAlgebra`, `Set.Iic.instCompleteBooleanAlgebra`, `Set.Iic.coe_compl`,
  `Set.Iic.coe_sdiff`, `Set.Iic.coe_himp`, `Set.Iic.coe_symmDiff`
- `BooleanAlgebra.restrictIic`, `BooleanAlgebra.splitIicOrderIso`,
  `BooleanAlgebra.quotientPrincipalComplOrderIso`
- `Order.Ideal.symmDiffSetoid`, `Order.Ideal.BooleanQuotient`, `Order.Ideal.mkBooleanQuotient`,
  `Order.Ideal.liftBooleanQuotient`, `Order.Ideal.ext_booleanQuotient`
- `BoundedLatticeHom.kerIdeal`, `BoundedLatticeHom.rangeSubalgebra`,
  `BoundedLatticeHom.rangeRestrict`, `BoundedLatticeHom.injective_iff_kerIdeal_eq_bot`,
  `BoundedLatticeHom.quotientKerOrderIsoRange`, `BoundedLatticeHom.quotientKerOrderIsoOfSurjective`
- `Order.Ideal.comap`, `Order.Ideal.quotientIdealOrderIso`, `Order.Ideal.quotientQuotientOrderIso`
- `Order.Ideal.nontrivial_booleanQuotient_iff_isProper`,
  `Order.Ideal.isSimpleOrder_booleanQuotient_iff_isPrime`,
  `Order.Ideal.isSimpleOrder_booleanQuotient_iff_isMaximal`,
  `Order.Ideal.booleanQuotientOrderIsoBool`, `Order.Ideal.isPrime_principal_true_false`,
  `Order.Ideal.isProper_and_not_isSimpleOrder_bot_boolProd`

## References

* Tommaso Flaminio, Angelo Gilio, Lluis Godo, Giuseppe Sanfilippo, *Compound conditionals as
  random quantities and Boolean algebras*, arXiv:2204.14131 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped symmDiff

/-! ### Principal-interval Boolean algebras and Peirce direct-factor splitting -/

section PrincipalIntervalAndSplitting

namespace Set.Iic

section GeneralizedBooleanAlgebra

variable {α : Type*} [GeneralizedBooleanAlgebra α] {a : α}

/-- Every principal lower interval `Set.Iic a` (`[⊥, a]`) in a generalized Boolean algebra carries
a canonical `BooleanAlgebra` structure with top `a`, bottom `⊥`, relative complement `a \ x`,
relative difference `x \ y`, and relative material implication `y ⊔ (a \ x)`. -/
instance instBooleanAlgebra : BooleanAlgebra (Set.Iic a) where
  __ := (inferInstance : DistribLattice (Set.Iic a))
  __ := (inferInstance : BoundedOrder (Set.Iic a))
  compl x := ⟨a \ x.val, sdiff_le⟩
  sdiff x y := ⟨x.val \ y.val, sdiff_le.trans x.property⟩
  himp x y := ⟨y.val ⊔ (a \ x.val), sup_le y.property sdiff_le⟩
  inf_compl_le_bot x := Subtype.mk_le_mk.mpr <| by
    have hx : a ⊓ x.val = x.val := inf_eq_right.mpr x.property
    exact (congrArg (· ⊓ (a \ x.val)) hx.symm).trans_le (inf_inf_sdiff a x.val).le
  top_le_sup_compl x := Subtype.mk_le_mk.mpr <| by
    have hx : a ⊓ x.val = x.val := inf_eq_right.mpr x.property
    exact (sup_inf_sdiff a x.val).symm.trans_le (congrArg (· ⊔ (a \ x.val)) hx).le
  sdiff_eq x y := Subtype.ext <| by
    change x.val \ y.val = x.val ⊓ (a \ y.val)
    rw [← inf_sdiff_assoc, inf_eq_left.mpr x.property]
  himp_eq _ _ := rfl

/-- Coercion of relative complement in `Set.Iic a` equals `a \ x`. -/
@[simp, norm_cast, grind =] theorem coe_compl (x : Set.Iic a) : (↑xᶜ : α) = a \ ↑x := rfl

/-- Coercion of relative difference in `Set.Iic a` agrees with `\` in `α`. -/
@[simp, norm_cast, grind =] theorem coe_sdiff (x y : Set.Iic a) : (↑(x \ y) : α) = ↑x \ ↑y := rfl

/-- Coercion of relative material implication in `Set.Iic a` equals `y ⊔ (a \ x)`. -/
@[simp, norm_cast, grind =]
theorem coe_himp (x y : Set.Iic a) : (↑(x ⇨ y) : α) = ↑y ⊔ (a \ ↑x) := rfl

/-- Coercion of symmetric difference in `Set.Iic a` agrees with `∆` in `α`. -/
@[simp, norm_cast, grind =]
theorem coe_symmDiff (x y : Set.Iic a) : (↑(x ∆ y) : α) = (↑x : α) ∆ ↑y := rfl

end GeneralizedBooleanAlgebra

section CompleteBooleanAlgebra

variable {α : Type*} [CompleteBooleanAlgebra α] {a : α}

/-- Every principal lower interval `Set.Iic a` in a complete Boolean algebra is a complete Boolean
algebra, extending `Set.Iic.instCompleteLattice` and `Set.Iic.instBooleanAlgebra` without
diamonds. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Set.Iic a) where
  __ := Set.Iic.instCompleteLattice
  __ := Set.Iic.instBooleanAlgebra

end CompleteBooleanAlgebra

end Set.Iic

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- The relativization bounded lattice homomorphism `ρ_a : B → [⊥, a]` sending `x ↦ x ⊓ a`. -/
def restrictIic (a : B) : BoundedLatticeHom B (Set.Iic a) where
  toFun x := ⟨x ⊓ a, inf_le_right⟩
  map_sup' x y := Subtype.ext (inf_sup_right x y a)
  map_inf' x y := Subtype.ext (inf_inf_distrib_right x y a)
  map_top' := Subtype.ext (top_inf_eq a)
  map_bot' := Subtype.ext (bot_inf_eq a)

theorem restrictIic_def (a : B) :
    (restrictIic a : B → Set.Iic a) = fun x ↦ ⟨x ⊓ a, inf_le_right⟩ := rfl

@[grind =] theorem restrictIic_apply (a x : B) : restrictIic a x = ⟨x ⊓ a, inf_le_right⟩ := rfl

@[simp, grind =] theorem coe_restrictIic_apply (a x : B) : (restrictIic a x : B) = x ⊓ a := rfl

@[simp, grind =] theorem restrictIic_coe {a : B} (u : Set.Iic a) : restrictIic a (u : B) = u :=
  Subtype.ext (inf_eq_left.mpr u.property)

@[simp, grind =] theorem restrictIic_self (a : B) : restrictIic a a = ⊤ := Subtype.ext (inf_idem a)

/-- Relativizing `aᶜ` to `Set.Iic a` yields `⊥`. -/
@[grind =]
theorem restrictIic_compl_self (a : B) : restrictIic a aᶜ = ⊥ := Subtype.ext compl_inf_eq_bot

/-- The relativization homomorphism `BooleanAlgebra.restrictIic a` is surjective. -/
theorem restrictIic_surjective (a : B) : Function.Surjective (restrictIic a) :=
  fun u ↦ ⟨u.val, restrictIic_coe u⟩

/-- The Peirce direct-factor splitting order isomorphism `B ≃o Set.Iic a × Set.Iic aᶜ`, sending
`x ↦ (restrictIic a x, restrictIic aᶜ x)` with explicit inverse `(u, v) ↦ u ⊔ v`. -/
def splitIicOrderIso (a : B) : B ≃o Set.Iic a × Set.Iic aᶜ where
  toFun x := (restrictIic a x, restrictIic aᶜ x)
  invFun p := (p.1 : B) ⊔ (p.2 : B)
  left_inv _ := sup_inf_inf_compl
  right_inv p := by
    rcases p with ⟨u, v⟩
    have hva : (v : B) ⊓ a = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right a v.property).trans compl_inf_eq_bot.le)
    have hua : (u : B) ⊓ aᶜ = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right aᶜ u.property).trans (inf_compl_le_bot a))
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((u : B) ⊔ (v : B)) ⊓ a = (u : B)
      rw [inf_sup_right, inf_eq_left.mpr u.property, hva, sup_bot_eq]
    · change ((u : B) ⊔ (v : B)) ⊓ aᶜ = (v : B)
      rw [inf_sup_right, hua, inf_eq_left.mpr v.property, bot_sup_eq]
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨OrderHomClass.mono (restrictIic a) h,
      OrderHomClass.mono (restrictIic aᶜ) h⟩⟩
    calc
      x = x ⊓ a ⊔ x ⊓ aᶜ := sup_inf_inf_compl.symm
      _ ≤ y ⊓ a ⊔ y ⊓ aᶜ := sup_le_sup h.1 h.2
      _ = y := sup_inf_inf_compl

theorem splitIicOrderIso_def (a : B) :
    (splitIicOrderIso a : B → Set.Iic a × Set.Iic aᶜ) =
      fun x ↦ (restrictIic a x, restrictIic aᶜ x) := rfl

@[simp, grind =] theorem splitIicOrderIso_apply (a x : B) :
    splitIicOrderIso a x = (restrictIic a x, restrictIic aᶜ x) := rfl

@[simp, grind =] theorem splitIicOrderIso_symm_apply (a : B) (p : Set.Iic a × Set.Iic aᶜ) :
    (splitIicOrderIso a).symm p = (p.1 : B) ⊔ (p.2 : B) := rfl

end BooleanAlgebra

end PrincipalIntervalAndSplitting

/-! ### Symmetric-difference congruence and quotient Boolean algebra -/

section SymmetricDifferenceCongruenceAndQuotient

namespace BooleanAlgebra

/-- In a generalized Boolean algebra, the symmetric difference of two meets is bounded above by the
join of the componentwise symmetric differences. -/
theorem inf_symmDiff_inf_le {α : Type*} [GeneralizedBooleanAlgebra α] (x₁ y₁ x₂ y₂ : α) :
    (x₁ ⊓ y₁) ∆ (x₂ ⊓ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) :=
  calc
    (x₁ ⊓ y₁) ∆ (x₂ ⊓ y₂) ≤ (x₁ ⊓ y₁) ∆ (x₂ ⊓ y₁) ⊔ (x₂ ⊓ y₁) ∆ (x₂ ⊓ y₂) :=
      symmDiff_triangle (x₁ ⊓ y₁) (x₂ ⊓ y₁) (x₂ ⊓ y₂)
    _ = (x₁ ∆ x₂) ⊓ y₁ ⊔ x₂ ⊓ (y₁ ∆ y₂) := by
      rw [← inf_symmDiff_distrib_right, ← inf_symmDiff_distrib_left]
    _ ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := sup_le_sup inf_le_left inf_le_right

/-- Dual to `TauCeti.inf_symmDiff_le_symmDiff_sup_symmDiff`: in a Boolean algebra, the symmetric
difference of `a ⊔ b` with `c` lies below `(a ∆ c) ⊔ (b ∆ c)`. -/
theorem sup_symmDiff_le_symmDiff_sup_symmDiff {B : Type*} [BooleanAlgebra B] (a b c : B) :
    (a ⊔ b) ∆ c ≤ a ∆ c ⊔ b ∆ c :=
  calc
    (a ⊔ b) ∆ c = (aᶜ ⊓ bᶜ) ∆ cᶜ := by rw [← compl_sup, compl_symmDiff_compl]
    _ ≤ aᶜ ∆ cᶜ ⊔ bᶜ ∆ cᶜ := TauCeti.inf_symmDiff_le_symmDiff_sup_symmDiff
    _ = a ∆ c ⊔ b ∆ c := by rw [compl_symmDiff_compl, compl_symmDiff_compl]

/-- In a Boolean algebra, the symmetric difference of two joins is bounded above by the join of the
componentwise symmetric differences. -/
theorem sup_symmDiff_sup_le {B : Type*} [BooleanAlgebra B] (x₁ y₁ x₂ y₂ : B) :
    (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) :=
  calc
    (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) = (x₁ᶜ ⊓ y₁ᶜ) ∆ (x₂ᶜ ⊓ y₂ᶜ) := by
      rw [← compl_sup, ← compl_sup, compl_symmDiff_compl]
    _ ≤ (x₁ᶜ ∆ x₂ᶜ) ⊔ (y₁ᶜ ∆ y₂ᶜ) := inf_symmDiff_inf_le x₁ᶜ y₁ᶜ x₂ᶜ y₂ᶜ
    _ = (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by rw [compl_symmDiff_compl, compl_symmDiff_compl]

end BooleanAlgebra

namespace Order.Ideal

section QuotientConstruction

variable {B : Type*} [BooleanAlgebra B]

/-- The symmetric-difference congruence `Setoid B` associated with an order ideal
`I : Order.Ideal B`, relating `x` and `y` when `x ∆ y ∈ I`. -/
def symmDiffSetoid (I : Order.Ideal B) : Setoid B where
  r x y := x ∆ y ∈ I
  iseqv :=
    { refl := fun _ ↦ by simp
      symm := fun h ↦ by rwa [symmDiff_comm]
      trans := fun {x y z} hxy hyz ↦ I.lower (symmDiff_triangle x y z) (I.sup_mem hxy hyz) }

@[simp] theorem symmDiffSetoid_rel_iff {I : Order.Ideal B} {x y : B} :
    I.symmDiffSetoid x y ↔ x ∆ y ∈ I := Iff.rfl

/-- Complementation respects `Order.Ideal.symmDiffSetoid`. -/
theorem symmDiffSetoid_compl {I : Order.Ideal B} {x y : B} (h : I.symmDiffSetoid x y) :
    I.symmDiffSetoid xᶜ yᶜ := by
  simpa only [symmDiffSetoid_rel_iff, compl_symmDiff_compl] using h

/-- Binary meet respects `Order.Ideal.symmDiffSetoid`. -/
theorem symmDiffSetoid_inf {I : Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : I.symmDiffSetoid x₁ x₂) (hy : I.symmDiffSetoid y₁ y₂) :
    I.symmDiffSetoid (x₁ ⊓ y₁) (x₂ ⊓ y₂) :=
  I.lower (BooleanAlgebra.inf_symmDiff_inf_le x₁ y₁ x₂ y₂) (I.sup_mem hx hy)

/-- Binary join respects `Order.Ideal.symmDiffSetoid`. -/
theorem symmDiffSetoid_sup {I : Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : I.symmDiffSetoid x₁ x₂) (hy : I.symmDiffSetoid y₁ y₂) :
    I.symmDiffSetoid (x₁ ⊔ y₁) (x₂ ⊔ y₂) :=
  I.lower (BooleanAlgebra.sup_symmDiff_sup_le x₁ y₁ x₂ y₂) (I.sup_mem hx hy)

/-- Relative difference respects `Order.Ideal.symmDiffSetoid`. -/
theorem symmDiffSetoid_sdiff {I : Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : I.symmDiffSetoid x₁ x₂) (hy : I.symmDiffSetoid y₁ y₂) :
    I.symmDiffSetoid (x₁ \ y₁) (x₂ \ y₂) := by
  rw [sdiff_eq, sdiff_eq]; exact symmDiffSetoid_inf hx (symmDiffSetoid_compl hy)

/-- Material implication respects `Order.Ideal.symmDiffSetoid`. -/
theorem symmDiffSetoid_himp {I : Order.Ideal B} {x₁ x₂ y₁ y₂ : B}
    (hx : I.symmDiffSetoid x₁ x₂) (hy : I.symmDiffSetoid y₁ y₂) :
    I.symmDiffSetoid (x₁ ⇨ y₁) (x₂ ⇨ y₂) := by
  rw [himp_eq, himp_eq]; exact symmDiffSetoid_sup hy (symmDiffSetoid_compl hx)

/-- Saturation of ideals containing `I`: if `I ≤ J` and `x ∆ y ∈ I`, then `x ∈ J ↔ y ∈ J`. -/
theorem mem_iff_of_symmDiff_mem {I J : Order.Ideal B} (hIJ : I ≤ J) {x y : B}
    (hxy : x ∆ y ∈ I) : x ∈ J ↔ y ∈ J :=
  ⟨fun hx ↦ J.lower (le_symmDiff_sup_left x y) (J.sup_mem (hIJ hxy) hx),
   fun hy ↦ J.lower (le_symmDiff_sup_right x y) (J.sup_mem (hIJ hxy) hy)⟩

/-- The quotient Boolean algebra `B / I` of `B` modulo the symmetric-difference congruence of an
order ideal `I : Order.Ideal B`. -/
def BooleanQuotient (I : Order.Ideal B) : Type _ := Quotient I.symmDiffSetoid

theorem booleanQuotient_def (I : Order.Ideal B) :
    I.BooleanQuotient = Quotient I.symmDiffSetoid := rfl

/-- Constructive `BooleanAlgebra` instance on `Order.Ideal.BooleanQuotient I` defined explicitly
via `Quotient.map₂`, `Quotient.map`, and `Quotient.lift₂` without invoking choice. -/
instance instBooleanAlgebraBooleanQuotient (I : Order.Ideal B) :
    BooleanAlgebra I.BooleanQuotient where
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ hx _ _ hy ↦ symmDiffSetoid_sup hx hy
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ hx _ _ hy ↦ symmDiffSetoid_inf hx hy
  compl := Quotient.map (·ᶜ) fun _ _ hx ↦ symmDiffSetoid_compl hx
  sdiff := Quotient.map₂ (· \ ·) fun _ _ hx _ _ hy ↦ symmDiffSetoid_sdiff hx hy
  himp := Quotient.map₂ (· ⇨ ·) fun _ _ hx _ _ hy ↦ symmDiffSetoid_himp hx hy
  top := Quotient.mk I.symmDiffSetoid ⊤
  bot := Quotient.mk I.symmDiffSetoid ⊥
  le := Quotient.lift₂ (fun x y ↦ x \ y ∈ I) fun _ _ _ _ hx hy ↦
    propext (mem_iff_of_symmDiff_mem le_rfl (symmDiffSetoid_sdiff hx hy))
  le_refl := Quotient.ind fun x ↦ by change x \ x ∈ I; simp
  le_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    exact fun hxy hyz ↦ I.lower (sdiff_triangle _ _ _) (I.sup_mem hxy hyz)
  le_antisymm q₁ q₂ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    exact fun hxy hyx ↦ Quotient.sound (I.sup_mem hxy hyx)
  le_sup_left q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    change x \ (x ⊔ y) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_left]; exact I.bot_mem
  le_sup_right q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    change y \ (x ⊔ y) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_right]; exact I.bot_mem
  sup_le q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    induction q₃ using Quotient.ind with | _ z =>
    intro hxz hyz; change (x ⊔ y) \ z ∈ I; rw [sup_sdiff]; exact I.sup_mem hxz hyz
  inf_le_left q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    change (x ⊓ y) \ x ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_left]; exact I.bot_mem
  inf_le_right q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    change (x ⊓ y) \ y ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_right]; exact I.bot_mem
  le_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    induction q₃ using Quotient.ind with | _ z =>
    intro hxy hxz; change x \ (y ⊓ z) ∈ I; rw [sdiff_inf]; exact I.sup_mem hxy hxz
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    induction q₃ using Quotient.ind with | _ z =>
    change ((x ⊔ y) ⊓ (x ⊔ z)) \ (x ⊔ y ⊓ z) ∈ I
    rw [sdiff_eq_bot_iff.mpr le_sup_inf]; exact I.bot_mem
  inf_compl_le_bot := Quotient.ind fun x ↦ by change (x ⊓ xᶜ) \ ⊥ ∈ I; simp
  top_le_sup_compl := Quotient.ind fun x ↦ by change ⊤ \ (x ⊔ xᶜ) ∈ I; simp
  le_top := Quotient.ind fun x ↦ by change x \ ⊤ ∈ I; simp
  bot_le := Quotient.ind fun x ↦ by change ⊥ \ x ∈ I; simp
  sdiff_eq q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk I.symmDiffSetoid) (BooleanAlgebra.sdiff_eq x y)
  himp_eq q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk I.symmDiffSetoid) (BooleanAlgebra.himp_eq x y)

/-- Canonical surjective bounded lattice homomorphism `π_I : B → B / I` onto
`Order.Ideal.BooleanQuotient I`. -/
def mkBooleanQuotient (I : Order.Ideal B) : BoundedLatticeHom B I.BooleanQuotient where
  toFun := Quotient.mk I.symmDiffSetoid
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

theorem mkBooleanQuotient_def (I : Order.Ideal B) :
    (I.mkBooleanQuotient : B → I.BooleanQuotient) = Quotient.mk I.symmDiffSetoid := rfl

/-- Induction principle for `Order.Ideal.BooleanQuotient` along `Order.Ideal.mkBooleanQuotient`. -/
@[elab_as_elim]
theorem BooleanQuotient.ind {I : Order.Ideal B} {motive : I.BooleanQuotient → Prop}
    (h : ∀ x : B, motive (I.mkBooleanQuotient x)) (q : I.BooleanQuotient) : motive q :=
  Quotient.ind h q

/-- The canonical projection `Order.Ideal.mkBooleanQuotient I` is surjective. -/
theorem mkBooleanQuotient_surjective (I : Order.Ideal B) :
    Function.Surjective I.mkBooleanQuotient := Quotient.mk_surjective

/-- Quotient equality criterion `[x]_I = [y]_I ↔ x ∆ y ∈ I`. -/
@[simp, grind =] theorem mkBooleanQuotient_eq_iff {I : Order.Ideal B} {x y : B} :
    I.mkBooleanQuotient x = I.mkBooleanQuotient y ↔ x ∆ y ∈ I := Quotient.eq

/-- Quotient order criterion `[x]_I ≤ [y]_I ↔ x \ y ∈ I`. -/
@[simp, grind =] theorem mkBooleanQuotient_le_iff {I : Order.Ideal B} {x y : B} :
    I.mkBooleanQuotient x ≤ I.mkBooleanQuotient y ↔ x \ y ∈ I := Iff.rfl

/-- Quotient bottom criterion `[x]_I = ⊥ ↔ x ∈ I`. -/
@[simp, grind =] theorem mkBooleanQuotient_eq_bot_iff {I : Order.Ideal B} {x : B} :
    I.mkBooleanQuotient x = ⊥ ↔ x ∈ I := by
  change I.mkBooleanQuotient x = I.mkBooleanQuotient ⊥ ↔ x ∈ I
  rw [mkBooleanQuotient_eq_iff, symmDiff_bot]

/-- Quotient top criterion `[x]_I = ⊤ ↔ xᶜ ∈ I`. -/
@[simp, grind =] theorem mkBooleanQuotient_eq_top_iff {I : Order.Ideal B} {x : B} :
    I.mkBooleanQuotient x = ⊤ ↔ xᶜ ∈ I := by
  change I.mkBooleanQuotient x = I.mkBooleanQuotient ⊤ ↔ xᶜ ∈ I
  rw [mkBooleanQuotient_eq_iff, symmDiff_top, hnot_eq_compl]

end QuotientConstruction

section UniversalDescent

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]

/-- Universal descent of a bounded lattice homomorphism `f : BoundedLatticeHom B C` vanishing on
an order ideal `I : Order.Ideal B` to a bounded lattice homomorphism `B / I → C`. -/
def liftBooleanQuotient (I : Order.Ideal B) (f : BoundedLatticeHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) : BoundedLatticeHom I.BooleanQuotient C where
  toFun := Quotient.lift f fun a b hab ↦
    symmDiff_eq_bot.mp ((map_symmDiff' f a b).symm.trans
      (hf (a ∆ b) (symmDiffSetoid_rel_iff.mp hab)))
  map_sup' q₁ q₂ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind; exact map_sup f _ _
  map_inf' q₁ q₂ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind; exact map_inf f _ _
  map_top' := map_top f
  map_bot' := map_bot f

theorem liftBooleanQuotient_def (I : Order.Ideal B) (f : BoundedLatticeHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) :
    (I.liftBooleanQuotient f hf : I.BooleanQuotient → C) =
      Quotient.lift f fun a b hab ↦
        symmDiff_eq_bot.mp ((map_symmDiff' f a b).symm.trans
          (hf (a ∆ b) (symmDiffSetoid_rel_iff.mp hab))) := rfl

/-- Evaluation of `Order.Ideal.liftBooleanQuotient` on projected classes. -/
@[simp, grind =] theorem liftBooleanQuotient_mk (I : Order.Ideal B) (f : BoundedLatticeHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) (x : B) :
    I.liftBooleanQuotient f hf (I.mkBooleanQuotient x) = f x :=
  congrFun (I.liftBooleanQuotient_def f hf) (I.mkBooleanQuotient x)

/-- Universal factorization `(I.liftBooleanQuotient f hf).comp I.mkBooleanQuotient = f`. -/
@[simp, grind =] theorem liftBooleanQuotient_comp_mk (I : Order.Ideal B) (f : BoundedLatticeHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) :
    (I.liftBooleanQuotient f hf).comp I.mkBooleanQuotient = f :=
  BoundedLatticeHom.ext (I.liftBooleanQuotient_mk f hf)

/-- Two bounded lattice homomorphisms out of `I.BooleanQuotient` are equal whenever they agree on
all projected elements `I.mkBooleanQuotient x`. -/
theorem ext_booleanQuotient {I : Order.Ideal B}
    {g₁ g₂ : BoundedLatticeHom I.BooleanQuotient C}
    (h : ∀ x : B, g₁ (I.mkBooleanQuotient x) = g₂ (I.mkBooleanQuotient x)) : g₁ = g₂ :=
  BoundedLatticeHom.ext (BooleanQuotient.ind h)

/-- Uniqueness of universal descent: any `g : BoundedLatticeHom I.BooleanQuotient C` satisfying
`g.comp I.mkBooleanQuotient = f` equals `I.liftBooleanQuotient f hf`. -/
theorem liftBooleanQuotient_unique {I : Order.Ideal B} {f : BoundedLatticeHom B C}
    (hf : ∀ x ∈ I, f x = ⊥) {g : BoundedLatticeHom I.BooleanQuotient C}
    (hg : g.comp I.mkBooleanQuotient = f) : g = I.liftBooleanQuotient f hf :=
  ext_booleanQuotient fun x ↦ by
    rw [← BoundedLatticeHom.comp_apply, hg, ← liftBooleanQuotient_mk I f hf x]

end UniversalDescent

end Order.Ideal

end SymmetricDifferenceCongruenceAndQuotient

/-! ### Kernel ideal, Isomorphism Theorems, and Ideal Correspondence -/

section KernelIsomorphismAndCorrespondence

namespace BoundedLatticeHom

section BoundedLatticeKernel

variable {A B C : Type*} [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
  [Lattice C] [BoundedOrder C]

/-- The kernel order ideal `{x : A | f x = ⊥}` of a bounded lattice homomorphism
`f : BoundedLatticeHom A B`. -/
def kerIdeal (f : BoundedLatticeHom A B) : Order.Ideal A where
  carrier := {x : A | f x = ⊥}
  lower' {_ _} hxy hx := le_bot_iff.mp ((OrderHomClass.mono f hxy).trans_eq hx)
  nonempty' := ⟨⊥, map_bot f⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, by change f (x ⊔ y) = ⊥; rw [map_sup, hx, hy, bot_sup_eq], le_sup_left, le_sup_right⟩

theorem kerIdeal_def (f : BoundedLatticeHom A B) : (f.kerIdeal : Set A) = {x : A | f x = ⊥} := rfl

@[simp, grind =]
theorem mem_kerIdeal {f : BoundedLatticeHom A B} {x : A} : x ∈ f.kerIdeal ↔ f x = ⊥ := Iff.rfl

/-- An order ideal `I` lies in `f.kerIdeal` if and only if `f` vanishes on `I`. -/
theorem le_kerIdeal_iff {f : BoundedLatticeHom A B} {I : Order.Ideal A} :
    I ≤ f.kerIdeal ↔ ∀ x ∈ I, f x = ⊥ := Iff.rfl

@[simp, grind =] theorem kerIdeal_id : (BoundedLatticeHom.id A).kerIdeal = ⊥ :=
  SetLike.ext fun x ↦ by
    rw [mem_kerIdeal, id_apply, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff]

/-- The kernel ideal of `f` is contained in the kernel ideal of `g.comp f`. -/
theorem kerIdeal_le_kerIdeal_comp (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    f.kerIdeal ≤ (g.comp f).kerIdeal :=
  fun _ hx ↦ by simp [mem_kerIdeal.mp hx]

end BoundedLatticeKernel

section BooleanIsomorphismTheorems

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- A bounded lattice homomorphism between Boolean algebras is injective if and only if its kernel
ideal is `⊥` (`{⊥}`). -/
theorem injective_iff_kerIdeal_eq_bot (f : BoundedLatticeHom A B) :
    Function.Injective f ↔ f.kerIdeal = ⊥ := by
  refine ⟨fun hf ↦ SetLike.ext fun x ↦ ?_, fun hker x y hxy ↦ ?_⟩
  · rw [mem_kerIdeal, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff,
      ← map_bot f, hf.eq_iff]
  · have hmem : x ∆ y ∈ f.kerIdeal := by rw [mem_kerIdeal, map_symmDiff', hxy, symmDiff_self]
    rwa [hker, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff,
      symmDiff_eq_bot] at hmem

/-- The kernel ideal of the quotient projection `I.mkBooleanQuotient` equals `I`. -/
@[simp, grind =]
theorem kerIdeal_mkBooleanQuotient (I : Order.Ideal A) : I.mkBooleanQuotient.kerIdeal = I :=
  SetLike.ext fun _ ↦ Order.Ideal.mkBooleanQuotient_eq_bot_iff

/-- The kernel ideal of `BooleanAlgebra.restrictIic a` is `Order.Ideal.principal aᶜ`. -/
@[simp, grind =] theorem kerIdeal_restrictIic (a : A) :
    (BooleanAlgebra.restrictIic a).kerIdeal = Order.Ideal.principal aᶜ :=
  SetLike.ext fun x ↦ by
    rw [mem_kerIdeal, Order.Ideal.mem_principal, Subtype.ext_iff,
      BooleanAlgebra.coe_restrictIic_apply, Set.Iic.coe_bot]
    nth_rw 1 [← compl_compl a]
    rw [← sdiff_eq, sdiff_eq_bot_iff]

/-- The range `BooleanSubalgebra B` (`BooleanSubalgebra.map f ⊤`) of a bounded lattice homomorphism
`f : BoundedLatticeHom A B` between Boolean algebras. -/
def rangeSubalgebra (f : BoundedLatticeHom A B) : BooleanSubalgebra B :=
  BooleanSubalgebra.map f ⊤

theorem rangeSubalgebra_def (f : BoundedLatticeHom A B) :
    f.rangeSubalgebra = BooleanSubalgebra.map f ⊤ := rfl

@[simp, grind =] theorem mem_rangeSubalgebra {f : BoundedLatticeHom A B} {y : B} :
    y ∈ f.rangeSubalgebra ↔ ∃ x : A, f x = y := by simp [rangeSubalgebra_def]

@[simp] theorem coe_rangeSubalgebra (f : BoundedLatticeHom A B) :
    (f.rangeSubalgebra : Set B) = Set.range f := by ext y; simp

/-- The range subalgebra of `f` equals `⊤` if and only if `f` is surjective. -/
theorem rangeSubalgebra_eq_top_iff {f : BoundedLatticeHom A B} :
    f.rangeSubalgebra = ⊤ ↔ Function.Surjective f := by
  rw [← SetLike.coe_set_eq, coe_rangeSubalgebra, BooleanSubalgebra.coe_top, Set.range_eq_univ]

/-- Corestriction of `f : BoundedLatticeHom A B` onto its range `BooleanSubalgebra`. -/
def rangeRestrict (f : BoundedLatticeHom A B) : BoundedLatticeHom A f.rangeSubalgebra where
  toFun x := ⟨f x, mem_rangeSubalgebra.mpr ⟨x, rfl⟩⟩
  map_sup' x y := Subtype.ext (map_sup f x y)
  map_inf' x y := Subtype.ext (map_inf f x y)
  map_top' := Subtype.ext (map_top f)
  map_bot' := Subtype.ext (map_bot f)

theorem rangeRestrict_def (f : BoundedLatticeHom A B) :
    (f.rangeRestrict : A → f.rangeSubalgebra) = fun x ↦ ⟨f x, mem_rangeSubalgebra.mpr ⟨x, rfl⟩⟩ :=
  rfl

@[grind =] theorem rangeRestrict_apply (f : BoundedLatticeHom A B) (x : A) :
    f.rangeRestrict x = ⟨f x, mem_rangeSubalgebra.mpr ⟨x, rfl⟩⟩ := rfl

@[simp, grind =] theorem coe_rangeRestrict_apply (f : BoundedLatticeHom A B) (x : A) :
    (f.rangeRestrict x : B) = f x := rfl

/-- First Isomorphism Theorem for Boolean algebras: for any `f : BoundedLatticeHom A B`, the
quotient `f.kerIdeal.BooleanQuotient` is canonically order-isomorphic to `f.rangeSubalgebra`. -/
noncomputable def quotientKerOrderIsoRange (f : BoundedLatticeHom A B) :
    f.kerIdeal.BooleanQuotient ≃o f.rangeSubalgebra where
  toFun := f.kerIdeal.liftBooleanQuotient f.rangeRestrict fun x hx ↦
    Subtype.ext ((coe_rangeRestrict_apply f x).trans (mem_kerIdeal.mp hx))
  invFun y := f.kerIdeal.mkBooleanQuotient (mem_rangeSubalgebra.mp y.property).choose
  left_inv := Order.Ideal.BooleanQuotient.ind fun x ↦ by
    rw [Order.Ideal.liftBooleanQuotient_mk, Order.Ideal.mkBooleanQuotient_eq_iff, mem_kerIdeal,
      map_symmDiff', (mem_rangeSubalgebra.mp (f.rangeRestrict x).property).choose_spec,
      coe_rangeRestrict_apply, symmDiff_self]
  right_inv y := (Order.Ideal.liftBooleanQuotient_mk f.kerIdeal f.rangeRestrict
    (fun x hx ↦ Subtype.ext ((coe_rangeRestrict_apply f x).trans (mem_kerIdeal.mp hx)))
    (mem_rangeSubalgebra.mp y.property).choose).trans
    (Subtype.ext (mem_rangeSubalgebra.mp y.property).choose_spec)
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Order.Ideal.BooleanQuotient.ind with | h a =>
    induction q₂ using Order.Ideal.BooleanQuotient.ind with | h b =>
    simp only [Equiv.coe_fn_mk, Order.Ideal.liftBooleanQuotient_mk,
      Order.Ideal.mkBooleanQuotient_le_iff, ← Subtype.coe_le_coe, coe_rangeRestrict_apply,
      mem_kerIdeal, map_sdiff', sdiff_eq_bot_iff]

theorem quotientKerOrderIsoRange_def (f : BoundedLatticeHom A B) :
    (f.quotientKerOrderIsoRange : f.kerIdeal.BooleanQuotient → f.rangeSubalgebra) =
      f.kerIdeal.liftBooleanQuotient f.rangeRestrict fun x hx ↦
        Subtype.ext ((coe_rangeRestrict_apply f x).trans (mem_kerIdeal.mp hx)) := rfl

@[simp, grind =] theorem quotientKerOrderIsoRange_apply_mk (f : BoundedLatticeHom A B) (x : A) :
    f.quotientKerOrderIsoRange (f.kerIdeal.mkBooleanQuotient x) = f.rangeRestrict x :=
  (congrFun f.quotientKerOrderIsoRange_def (f.kerIdeal.mkBooleanQuotient x)).trans
    (Order.Ideal.liftBooleanQuotient_mk f.kerIdeal f.rangeRestrict
      (fun y hy ↦ Subtype.ext ((coe_rangeRestrict_apply f y).trans (mem_kerIdeal.mp hy))) x)

@[simp, grind =] theorem quotientKerOrderIsoRange_symm_apply (f : BoundedLatticeHom A B) (x : A)
    (hx : f x ∈ f.rangeSubalgebra) :
    f.quotientKerOrderIsoRange.symm ⟨f x, hx⟩ = f.kerIdeal.mkBooleanQuotient x :=
  f.quotientKerOrderIsoRange.symm_apply_eq.mpr ((f.quotientKerOrderIsoRange_apply_mk x).symm)

/-- Surjective First Isomorphism Theorem for Boolean algebras: a surjective bounded lattice
homomorphism `f : BoundedLatticeHom A B` induces an order isomorphism
`f.kerIdeal.BooleanQuotient ≃o B`. -/
noncomputable def quotientKerOrderIsoOfSurjective (f : BoundedLatticeHom A B)
    (hf : Function.Surjective f) : f.kerIdeal.BooleanQuotient ≃o B where
  toFun := f.kerIdeal.liftBooleanQuotient f fun _ hx ↦ mem_kerIdeal.mp hx
  invFun b := f.kerIdeal.mkBooleanQuotient (hf b).choose
  left_inv := Order.Ideal.BooleanQuotient.ind fun x ↦ by
    rw [Order.Ideal.liftBooleanQuotient_mk, Order.Ideal.mkBooleanQuotient_eq_iff,
      mem_kerIdeal, map_symmDiff', (hf (f x)).choose_spec, symmDiff_self]
  right_inv b := (Order.Ideal.liftBooleanQuotient_mk f.kerIdeal f
    (fun _ hx ↦ mem_kerIdeal.mp hx) (hf b).choose).trans (hf b).choose_spec
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Order.Ideal.BooleanQuotient.ind with | h a =>
    induction q₂ using Order.Ideal.BooleanQuotient.ind with | h b =>
    simp only [Equiv.coe_fn_mk, Order.Ideal.liftBooleanQuotient_mk,
      Order.Ideal.mkBooleanQuotient_le_iff, mem_kerIdeal, map_sdiff', sdiff_eq_bot_iff]

theorem quotientKerOrderIsoOfSurjective_def (f : BoundedLatticeHom A B)
    (hf : Function.Surjective f) :
    (f.quotientKerOrderIsoOfSurjective hf : f.kerIdeal.BooleanQuotient → B) =
      f.kerIdeal.liftBooleanQuotient f fun _ hx ↦ mem_kerIdeal.mp hx := rfl

@[simp, grind =] theorem quotientKerOrderIsoOfSurjective_apply_mk (f : BoundedLatticeHom A B)
    (hf : Function.Surjective f) (x : A) :
    f.quotientKerOrderIsoOfSurjective hf (f.kerIdeal.mkBooleanQuotient x) = f x :=
  (congrFun (f.quotientKerOrderIsoOfSurjective_def hf) (f.kerIdeal.mkBooleanQuotient x)).trans
    (Order.Ideal.liftBooleanQuotient_mk f.kerIdeal f (fun _ hx ↦ mem_kerIdeal.mp hx) x)

@[simp, grind =] theorem quotientKerOrderIsoOfSurjective_symm_apply (f : BoundedLatticeHom A B)
    (hf : Function.Surjective f) (x : A) :
    (f.quotientKerOrderIsoOfSurjective hf).symm (f x) = f.kerIdeal.mkBooleanQuotient x :=
  (f.quotientKerOrderIsoOfSurjective hf).symm_apply_eq.mpr
    (f.quotientKerOrderIsoOfSurjective_apply_mk hf x).symm

end BooleanIsomorphismTheorems

end BoundedLatticeHom

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- Constructive principal-factor order isomorphism
`(Order.Ideal.principal aᶜ).BooleanQuotient ≃o Set.Iic a`, sending `[x]` to `restrictIic a x`
(`x ⊓ a`) with explicit inverse `u ↦ [u]`. -/
def quotientPrincipalComplOrderIso (a : B) :
    (Order.Ideal.principal aᶜ).BooleanQuotient ≃o Set.Iic a where
  toFun := (Order.Ideal.principal aᶜ).liftBooleanQuotient (restrictIic a) fun z hz ↦
    Subtype.ext <| (coe_restrictIic_apply a z).trans <| le_bot_iff.mp
      ((inf_le_inf_right a (Order.Ideal.mem_principal.mp hz)).trans compl_inf_eq_bot.le)
  invFun u := (Order.Ideal.principal aᶜ).mkBooleanQuotient (u : B)
  left_inv := Order.Ideal.BooleanQuotient.ind fun x ↦ by
    rw [Order.Ideal.liftBooleanQuotient_mk, Order.Ideal.mkBooleanQuotient_eq_iff,
      Order.Ideal.mem_principal, coe_restrictIic_apply, symmDiff_of_le inf_le_left,
      sdiff_inf_self_left, sdiff_eq]
    exact inf_le_right
  right_inv u := by rw [Order.Ideal.liftBooleanQuotient_mk, restrictIic_coe]
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Order.Ideal.BooleanQuotient.ind with | h x =>
    induction q₂ using Order.Ideal.BooleanQuotient.ind with | h y =>
    simp only [Equiv.coe_fn_mk, Order.Ideal.liftBooleanQuotient_mk,
      Order.Ideal.mkBooleanQuotient_le_iff, ← Subtype.coe_le_coe,
      coe_restrictIic_apply, Order.Ideal.mem_principal]
    rw [← sdiff_eq_bot_iff, ← inf_sdiff_distrib_right]
    nth_rw 1 [← compl_compl a]
    rw [← sdiff_eq, sdiff_eq_bot_iff]

theorem quotientPrincipalComplOrderIso_def (a : B) :
    (quotientPrincipalComplOrderIso a :
        (Order.Ideal.principal aᶜ).BooleanQuotient → Set.Iic a) =
      (Order.Ideal.principal aᶜ).liftBooleanQuotient (restrictIic a) fun z hz ↦
        Subtype.ext <| (coe_restrictIic_apply a z).trans <| le_bot_iff.mp
          ((inf_le_inf_right a (Order.Ideal.mem_principal.mp hz)).trans
            compl_inf_eq_bot.le) := rfl

@[simp, grind =] theorem quotientPrincipalComplOrderIso_apply_mk (a x : B) :
    quotientPrincipalComplOrderIso a ((Order.Ideal.principal aᶜ).mkBooleanQuotient x) =
      restrictIic a x := rfl

@[simp, grind =] theorem quotientPrincipalComplOrderIso_symm_apply (a : B) (u : Set.Iic a) :
    (quotientPrincipalComplOrderIso a).symm u =
      (Order.Ideal.principal aᶜ).mkBooleanQuotient (u : B) := rfl

end BooleanAlgebra

namespace Order.Ideal

section Comap

variable {A B : Type*} [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]

/-- Pullback of an order ideal `K : Order.Ideal B` along a bounded lattice homomorphism
`f : BoundedLatticeHom A B`. -/
def comap (f : BoundedLatticeHom A B) (K : Order.Ideal B) : Order.Ideal A where
  carrier := f ⁻¹' K
  lower' {_ _} hxy hx := K.lower (OrderHomClass.mono f hxy) hx
  nonempty' := ⟨⊥, by rw [Set.mem_preimage, map_bot]; exact K.bot_mem⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, by rw [Set.mem_preimage, map_sup]; exact K.sup_mem hx hy, le_sup_left, le_sup_right⟩

theorem comap_def (f : BoundedLatticeHom A B) (K : Order.Ideal B) :
    (K.comap f : Set A) = f ⁻¹' K := rfl

@[simp, grind =] theorem mem_comap {f : BoundedLatticeHom A B} {K : Order.Ideal B} {x : A} :
    x ∈ K.comap f ↔ f x ∈ K := Iff.rfl

/-- `Order.Ideal.comap f` is monotone with respect to ideal inclusion. -/
theorem comap_mono (f : BoundedLatticeHom A B) : Monotone (comap f) :=
  fun _ _ h _ hx ↦ h hx

/-- Every pullback ideal `K.comap f` contains the kernel ideal `f.kerIdeal`. -/
theorem kerIdeal_le_comap (f : BoundedLatticeHom A B) (K : Order.Ideal B) :
    f.kerIdeal ≤ K.comap f :=
  fun _ hx ↦ by rw [mem_comap, BoundedLatticeHom.mem_kerIdeal.mp hx]; exact K.bot_mem

end Comap

section CorrespondenceAndThirdIso

variable {B : Type*} [BooleanAlgebra B]

/-- Lattice Correspondence Theorem for Boolean quotients: pullback and pushforward along
`I.mkBooleanQuotient` define an order isomorphism `Order.Ideal I.BooleanQuotient ≃o Set.Ici I`
between ideals of `B / I` and ideals of `B` containing `I`. -/
def quotientIdealOrderIso (I : Order.Ideal B) :
    Order.Ideal I.BooleanQuotient ≃o Set.Ici I where
  toFun K := ⟨K.comap I.mkBooleanQuotient,
    (BoundedLatticeHom.kerIdeal_mkBooleanQuotient I).symm.trans_le
      (kerIdeal_le_comap I.mkBooleanQuotient K)⟩
  invFun J :=
    { carrier := {q : I.BooleanQuotient |
        Quotient.lift (· ∈ J.val)
          (fun _ _ hab ↦
            propext (mem_iff_of_symmDiff_mem J.property (symmDiffSetoid_rel_iff.mp hab))) q}
      lower' := fun {q₁ q₂} ↦ BooleanQuotient.ind (fun _ ↦ BooleanQuotient.ind (fun _ hyx hx ↦
        J.val.lower le_sup_sdiff (J.val.sup_mem hx (J.property
          (mkBooleanQuotient_le_iff.mp hyx)))) q₁) q₂
      nonempty' := ⟨I.mkBooleanQuotient ⊥, J.val.bot_mem⟩
      directed' := fun q₁ hq₁ q₂ ↦ BooleanQuotient.ind (fun x hx ↦
        BooleanQuotient.ind (fun y hy ↦
          ⟨I.mkBooleanQuotient (x ⊔ y), J.val.sup_mem hx hy,
            OrderHomClass.mono I.mkBooleanQuotient le_sup_left,
            OrderHomClass.mono I.mkBooleanQuotient le_sup_right⟩) q₂) q₁ hq₁ }
  left_inv _ := SetLike.ext (BooleanQuotient.ind fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (SetLike.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h ↦ BooleanQuotient.ind (fun _ hx ↦ h hx), fun h _ hx ↦ h hx⟩

@[simp, grind =]
theorem coe_quotientIdealOrderIso_apply (I : Order.Ideal B) (K : Order.Ideal I.BooleanQuotient) :
    (quotientIdealOrderIso I K : Order.Ideal B) = K.comap I.mkBooleanQuotient := rfl

@[simp, grind =]
theorem mem_quotientIdealOrderIso_symm_apply_mk (I : Order.Ideal B) (J : Set.Ici I) (x : B) :
    I.mkBooleanQuotient x ∈ (quotientIdealOrderIso I).symm J ↔ x ∈ J.val := Iff.rfl

/-- The quotient ideal `(quotientIdealOrderIso I).symm J` in `I.BooleanQuotient` has underlying
carrier set equal to the direct image `I.mkBooleanQuotient '' J`. -/
theorem coe_quotientIdealOrderIso_symm_apply (I : Order.Ideal B) (J : Set.Ici I) :
    (((quotientIdealOrderIso I).symm J : Order.Ideal I.BooleanQuotient) : Set I.BooleanQuotient) =
      I.mkBooleanQuotient '' (J.val : Set B) := by
  ext q; induction q using BooleanQuotient.ind with | h x =>
  simp only [SetLike.mem_coe, mem_quotientIdealOrderIso_symm_apply_mk, Set.mem_image,
    mkBooleanQuotient_eq_iff]
  exact ⟨fun hx ↦ ⟨x, hx, by simp⟩,
    fun ⟨j, hj, hjx⟩ ↦ (mem_iff_of_symmDiff_mem J.property hjx).mp hj⟩

/-- Third Isomorphism Theorem for Boolean quotients: for order ideals `I ≤ J` of `B`, writing
`J / I := (quotientIdealOrderIso I).symm ⟨J, hIJ⟩`, there is a canonical constructive order
isomorphism `(B / I) / (J / I) ≃o B / J`. -/
def quotientQuotientOrderIso {I J : Order.Ideal B} (hIJ : I ≤ J) :
    ((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).BooleanQuotient ≃o J.BooleanQuotient :=
  let K : Order.Ideal I.BooleanQuotient := (quotientIdealOrderIso I).symm ⟨J, hIJ⟩
  let stepHom : BoundedLatticeHom I.BooleanQuotient J.BooleanQuotient :=
    I.liftBooleanQuotient J.mkBooleanQuotient fun _ hx ↦
      mkBooleanQuotient_eq_bot_iff.mpr (hIJ hx)
  let toHom : BoundedLatticeHom K.BooleanQuotient J.BooleanQuotient :=
    K.liftBooleanQuotient stepHom (BooleanQuotient.ind fun x hx ↦
      (I.liftBooleanQuotient_mk J.mkBooleanQuotient _ x).trans
        (mkBooleanQuotient_eq_bot_iff.mpr
          ((mem_quotientIdealOrderIso_symm_apply_mk I ⟨J, hIJ⟩ x).mp hx)))
  let invHom : BoundedLatticeHom J.BooleanQuotient K.BooleanQuotient :=
    J.liftBooleanQuotient (K.mkBooleanQuotient.comp I.mkBooleanQuotient) fun x hx ↦
      mkBooleanQuotient_eq_bot_iff.mpr
        ((mem_quotientIdealOrderIso_symm_apply_mk I ⟨J, hIJ⟩ x).mpr hx)
  have hleft : Function.LeftInverse invHom toHom :=
    BooleanQuotient.ind (BooleanQuotient.ind fun _ ↦ rfl)
  { toFun := toHom
    invFun := invHom
    left_inv := hleft
    right_inv := BooleanQuotient.ind fun _ ↦ rfl
    map_rel_iff' := fun {u v} ↦
      ⟨fun h ↦ hleft u ▸ hleft v ▸ OrderHomClass.mono invHom h,
       fun h ↦ OrderHomClass.mono toHom h⟩ }

theorem quotientQuotientOrderIso_def {I J : Order.Ideal B} (hIJ : I ≤ J) :
    (quotientQuotientOrderIso hIJ :
        ((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).BooleanQuotient → J.BooleanQuotient) =
      ((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).liftBooleanQuotient
        (I.liftBooleanQuotient J.mkBooleanQuotient fun _ hx ↦
          mkBooleanQuotient_eq_bot_iff.mpr (hIJ hx))
        (BooleanQuotient.ind fun x hx ↦
          (I.liftBooleanQuotient_mk J.mkBooleanQuotient _ x).trans
            (mkBooleanQuotient_eq_bot_iff.mpr
              ((mem_quotientIdealOrderIso_symm_apply_mk I ⟨J, hIJ⟩ x).mp hx))) := rfl

@[simp, grind =]
theorem quotientQuotientOrderIso_apply_mk {I J : Order.Ideal B} (hIJ : I ≤ J) (x : B) :
    quotientQuotientOrderIso hIJ
      (((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).mkBooleanQuotient (I.mkBooleanQuotient x)) =
      J.mkBooleanQuotient x :=
  congrFun (quotientQuotientOrderIso_def hIJ)
    (((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).mkBooleanQuotient (I.mkBooleanQuotient x))

@[simp, grind =]
theorem quotientQuotientOrderIso_symm_apply_mk {I J : Order.Ideal B} (hIJ : I ≤ J) (x : B) :
    (quotientQuotientOrderIso hIJ).symm (J.mkBooleanQuotient x) =
      ((quotientIdealOrderIso I).symm ⟨J, hIJ⟩).mkBooleanQuotient (I.mkBooleanQuotient x) :=
  (quotientQuotientOrderIso hIJ).symm_apply_eq.mpr
    (quotientQuotientOrderIso_apply_mk hIJ x).symm

end CorrespondenceAndThirdIso

end Order.Ideal

end KernelIsomorphismAndCorrespondence

/-! ### Properness, simple quotients, and nontrivial separation witnesses -/

section PropernessSimpleQuotientsAndWitnesses

namespace Order.Ideal

section ProperAndSimpleQuotient

variable {B : Type*} [BooleanAlgebra B]

/-- The quotient Boolean algebra `I.BooleanQuotient` is nontrivial if and only if `I` is a proper
order ideal (`I ≠ ⊤`, equivalently `⊤ ∉ I`). -/
theorem nontrivial_booleanQuotient_iff_isProper {I : Order.Ideal B} :
    Nontrivial I.BooleanQuotient ↔ I.IsProper := by
  rw [← not_subsingleton_iff_nontrivial, ← subsingleton_iff_bot_eq_top, eq_comm,
    ← map_top I.mkBooleanQuotient, mkBooleanQuotient_eq_bot_iff, isProper_iff_top_notMem]

/-- Whenever `I : Order.Ideal B` is proper, `I.BooleanQuotient` is nontrivial. -/
instance instNontrivialBooleanQuotient (I : Order.Ideal B) [hI : I.IsProper] :
    Nontrivial I.BooleanQuotient :=
  nontrivial_booleanQuotient_iff_isProper.mpr hI

/-- On a Boolean algebra, an order ideal is prime if and only if it is maximal. -/
theorem isPrime_iff_isMaximal {I : Order.Ideal B} : I.IsPrime ↔ I.IsMaximal :=
  ⟨fun h ↦ @IsPrime.isMaximal B _ I h, fun h ↦ @IsMaximal.isPrime B _ I h⟩

/-- The quotient Boolean algebra `I.BooleanQuotient` is a two-element simple order
(`IsSimpleOrder`) if and only if `I` is a prime order ideal. -/
theorem isSimpleOrder_booleanQuotient_iff_isPrime {I : Order.Ideal B} :
    IsSimpleOrder I.BooleanQuotient ↔ I.IsPrime := by
  refine ⟨fun hs ↦ ?_, fun hp ↦ ?_⟩
  · have : I.IsProper := nontrivial_booleanQuotient_iff_isProper.mp hs.toNontrivial
    refine isPrime_of_mem_or_compl_mem fun {x} ↦ ?_
    rcases hs.eq_bot_or_eq_top (I.mkBooleanQuotient x) with hbot | htop
    · exact Or.inl (mkBooleanQuotient_eq_bot_iff.mp hbot)
    · exact Or.inr (mkBooleanQuotient_eq_top_iff.mp htop)
  · have : Nontrivial I.BooleanQuotient :=
      nontrivial_booleanQuotient_iff_isProper.mpr hp.toIsProper
    refine ⟨BooleanQuotient.ind fun x ↦ ?_⟩
    rcases hp.mem_or_compl_mem (x := x) with hx | hxc
    · exact Or.inl (mkBooleanQuotient_eq_bot_iff.mpr hx)
    · exact Or.inr (mkBooleanQuotient_eq_top_iff.mpr hxc)

/-- The quotient Boolean algebra `I.BooleanQuotient` is a simple order if and only if `I` is a
maximal order ideal. -/
theorem isSimpleOrder_booleanQuotient_iff_isMaximal {I : Order.Ideal B} :
    IsSimpleOrder I.BooleanQuotient ↔ I.IsMaximal :=
  isSimpleOrder_booleanQuotient_iff_isPrime.trans isPrime_iff_isMaximal

/-- Whenever `I : Order.Ideal B` is prime, `I.BooleanQuotient` is a simple order. -/
instance instIsSimpleOrderBooleanQuotient (I : Order.Ideal B) [hI : I.IsPrime] :
    IsSimpleOrder I.BooleanQuotient :=
  isSimpleOrder_booleanQuotient_iff_isPrime.mpr hI

/-- Canonical order isomorphism `I.BooleanQuotient ≃o Bool` for a prime order ideal `I` of a
Boolean algebra `B`, sending `⊥ ↦ false` and `⊤ ↦ true`. -/
noncomputable def booleanQuotientOrderIsoBool (I : Order.Ideal B) [I.IsPrime] :
    I.BooleanQuotient ≃o Bool :=
  have := Classical.decEq I.BooleanQuotient
  IsSimpleOrder.orderIsoBool

/-- `booleanQuotientOrderIsoBool` maps `⊥` to `false`. -/
@[grind =] theorem booleanQuotientOrderIsoBool_bot (I : Order.Ideal B) [I.IsPrime] :
    I.booleanQuotientOrderIsoBool ⊥ = false :=
  (map_bot I.booleanQuotientOrderIsoBool).trans bot_eq_false

/-- `booleanQuotientOrderIsoBool` maps `⊤` to `true`. -/
@[grind =] theorem booleanQuotientOrderIsoBool_top (I : Order.Ideal B) [I.IsPrime] :
    I.booleanQuotientOrderIsoBool ⊤ = true :=
  (map_top I.booleanQuotientOrderIsoBool).trans top_eq_true

@[simp, grind =] theorem booleanQuotientOrderIsoBool_symm_false (I : Order.Ideal B) [I.IsPrime] :
    I.booleanQuotientOrderIsoBool.symm false = ⊥ := rfl

@[simp, grind =] theorem booleanQuotientOrderIsoBool_symm_true (I : Order.Ideal B) [I.IsPrime] :
    I.booleanQuotientOrderIsoBool.symm true = ⊤ := rfl

@[simp, grind =]
theorem booleanQuotientOrderIsoBool_mk_eq_true_iff (I : Order.Ideal B) [I.IsPrime] (x : B) :
    I.booleanQuotientOrderIsoBool (I.mkBooleanQuotient x) = true ↔ xᶜ ∈ I := by
  rw [← I.booleanQuotientOrderIsoBool_top, RelIso.eq_iff_eq, mkBooleanQuotient_eq_top_iff]

@[simp, grind =]
theorem booleanQuotientOrderIsoBool_mk_eq_false_iff (I : Order.Ideal B) [I.IsPrime] (x : B) :
    I.booleanQuotientOrderIsoBool (I.mkBooleanQuotient x) = false ↔ x ∈ I := by
  rw [← I.booleanQuotientOrderIsoBool_bot, RelIso.eq_iff_eq, mkBooleanQuotient_eq_bot_iff]

end ProperAndSimpleQuotient

section SeparationWitnesses

/-- Concrete prime-ideal witness on the nontrivial four-element Boolean algebra `Bool × Bool`: the
principal ideal generated by `(true, false)` is prime. -/
theorem isPrime_principal_true_false :
    (Order.Ideal.principal ((true, false) : Bool × Bool)).IsPrime := by
  have : (Order.Ideal.principal ((true, false) : Bool × Bool)).IsProper := by
    rw [isProper_principal_iff]; decide
  refine isPrime_of_mem_or_compl_mem fun {x} ↦ ?_
  rcases x with ⟨b₁, b₂⟩
  rw [mem_principal, mem_principal]
  cases b₁ <;> cases b₂ <;> [left; right; left; right] <;> decide

/-- Concrete simple-quotient witness on `Bool × Bool`: the quotient by
`Order.Ideal.principal (true, false)` is a simple order. -/
theorem isSimpleOrder_booleanQuotient_principal_true_false :
    IsSimpleOrder (Order.Ideal.principal ((true, false) : Bool × Bool)).BooleanQuotient :=
  isSimpleOrder_booleanQuotient_iff_isPrime.mpr isPrime_principal_true_false

/-- Concrete separation witness on `Bool × Bool`: the bottom ideal `⊥` is proper (yielding a
nontrivial quotient), yet its quotient Boolean algebra is not a simple order. -/
theorem isProper_and_not_isSimpleOrder_bot_boolProd :
    (⊥ : Order.Ideal (Bool × Bool)).IsProper ∧
      ¬ IsSimpleOrder (⊥ : Order.Ideal (Bool × Bool)).BooleanQuotient := by
  refine ⟨by rw [← principal_bot, isProper_principal_iff]; decide, ?_⟩
  rw [isSimpleOrder_booleanQuotient_iff_isPrime]
  intro hp
  rcases hp.mem_or_compl_mem (x := ((true, false) : Bool × Bool)) with hmem | hcmem
  · rw [← principal_bot, mem_principal] at hmem; exact absurd hmem (by decide)
  · rw [← principal_bot, mem_principal] at hcmem; exact absurd hcmem (by decide)

end SeparationWitnesses

end Order.Ideal

end PropernessSimpleQuotientsAndWitnesses
