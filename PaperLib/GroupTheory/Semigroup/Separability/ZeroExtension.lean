module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Separability.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finsupp.Interval
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Free Commutative Semigroups and Zero-Null Extensions

This module develops two foundational semigroup constructions and their separability theory:

1. **Free commutative semigroups (`FreeCommSemigroup α`)**: modeled as nonzero finitely supported
   functions `α →₀ ℕ`, equipped with `CommSemigroup`, universal property
   `FreeCommSemigroup.lift`, word-length homomorphism `FreeCommSemigroup.lengthHom`, and complete
   separability `Semigroup.isCompletelySeparable_freeCommSemigroup`.
2. **Miller--O'Reilly--Quick--Ruškuc zero-null extensions (`Semigroup.ZeroNullExt φ`)**: given a
   semigroup `S`, an additive abelian group `A`, and a multiplicative homomorphism
   `φ : S →ₙ* Multiplicative A`, the extension `S ∪ {x_a | a ∈ A} ∪ {0}` in which
   `{x_a | a ∈ A} ∪ {0}` forms a null two-sided ideal acted on by `S` via
   `x_a * s = x_{a + φ(s)}` and `s * x_a = x_{a - φ(s)}`, together with functoriality
   `Semigroup.ZeroNullExt.map`.
3. **Weak subsemigroup separability of zero-null extensions**: for any completely separable
   semigroup `S` and any homomorphism `φ : S →ₙ* Multiplicative ℤ`, the extension
   `Semigroup.ZeroNullExt φ` is weakly subsemigroup separable
   (`Semigroup.isWeaklySubsemigroupSeparable_zeroNullExt_of_isCompletelySeparable`), specializing
   immediately to free commutative semigroups and the concrete nontrivial witness on
   `FreeCommSemigroup Bool`.

## Main declarations

- `FreeCommSemigroup`, `FreeCommSemigroup.of`, `FreeCommSemigroup.lift`,
  `FreeCommSemigroup.lengthHom`, `FreeCommSemigroup.lengthHom_surjective`,
  `Semigroup.isCompletelySeparable_freeCommSemigroup`.
- `Semigroup.ZeroNullExt`, `Semigroup.ZeroNullExt.baseHom`,
  `Semigroup.ZeroNullExt.isTwoSidedIdeal_nullPart`, `Semigroup.ZeroNullExt.map`,
  `Semigroup.ZeroNullExt.finite_of_finite`.
- `Semigroup.isWeaklySubsemigroupSeparable_zeroNullExt_of_isCompletelySeparable`,
  `Semigroup.isWeaklySubsemigroupSeparable_zeroNullExt_freeCommSemigroup_int`,
  `Semigroup.exists_nontrivial_isWeaklySubsemigroupSeparable_zeroNullExt`.
-/

@[expose] public section

universe u v w

/-! ### 1. Free Commutative Semigroups -/

/-- The free commutative semigroup over an alphabet `α`, modeled as nonzero finitely supported
functions `α →₀ ℕ` under pointwise addition. -/
@[ext]
structure FreeCommSemigroup (α : Type u) : Type u where
  /-- The underlying multiplicity function `α →₀ ℕ`. -/
  toFinsupp : α →₀ ℕ
  /-- Nonzeroness of the underlying multiplicity function. -/
  toFinsupp_ne_zero : toFinsupp ≠ 0

namespace FreeCommSemigroup

section Basic

variable {α : Type u}

/-- Commutative semigroup structure on `FreeCommSemigroup α` via pointwise addition of
multiplicities. -/
noncomputable instance instCommSemigroup : CommSemigroup (FreeCommSemigroup α) where
  mul x y := ⟨x.toFinsupp + y.toFinsupp, by
    intro h
    exact x.toFinsupp_ne_zero ((add_eq_zero.mp h).1)⟩
  mul_assoc x y z := by
    ext a
    exact add_assoc (x.toFinsupp a) (y.toFinsupp a) (z.toFinsupp a)
  mul_comm x y := by
    ext a
    exact add_comm (x.toFinsupp a) (y.toFinsupp a)

@[simp, grind =]
theorem toFinsupp_mul (x y : FreeCommSemigroup α) :
    (x * y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Canonical embedding of a generator `a : α` into `FreeCommSemigroup α`. -/
noncomputable def of (a : α) : FreeCommSemigroup α :=
  ⟨Finsupp.single a 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩

lemma of_def (a : α) :
    of a = ⟨Finsupp.single a 1, Finsupp.single_ne_zero.mpr one_ne_zero⟩ := rfl

@[simp, grind =]
theorem toFinsupp_of (a : α) : (of a).toFinsupp = Finsupp.single a 1 := rfl

/-- The generator map `FreeCommSemigroup.of` is injective. -/
theorem of_injective : Function.Injective (@of α) := by
  intro a b hab
  have h := congrArg toFinsupp hab
  simpa only [toFinsupp_of] using (Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h

@[simp, grind =]
theorem of_inj {a b : α} : of a = of b ↔ a = b :=
  of_injective.eq_iff

instance instNonempty [Nonempty α] : Nonempty (FreeCommSemigroup α) :=
  Nonempty.map of ‹Nonempty α›

instance instIsEmpty [IsEmpty α] : IsEmpty (FreeCommSemigroup α) :=
  ⟨fun x ↦ x.toFinsupp_ne_zero (by ext a; exact IsEmpty.elim ‹IsEmpty α› a)⟩

instance instNontrivial [Nonempty α] : Nontrivial (FreeCommSemigroup α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨⟨of a, of a * of a, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun x : FreeCommSemigroup α ↦ x.toFinsupp a) h
  simp at hval

/-- Structural induction on `FreeCommSemigroup α`: every element is built from generators
`FreeCommSemigroup.of a` by multiplication. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {C : FreeCommSemigroup α → Prop} (x : FreeCommSemigroup α)
    (of_case : ∀ a : α, C (of a))
    (mul_case : ∀ y z : FreeCommSemigroup α, C y → C z → C (y * z)) : C x := by
  rcases x with ⟨f, hf⟩
  induction f using Finsupp.induction with
  | zero => exact (hf rfl).elim
  | single_add a n g ha hn ih =>
    have hsingle : ∀ (k : ℕ) (hk : k ≠ 0),
        C ⟨Finsupp.single a k, Finsupp.single_ne_zero.mpr hk⟩ := by
      intro k
      induction k with
      | zero => intro h0; exact (h0 rfl).elim
      | succ m ihm =>
        intro _
        rcases eq_or_ne m 0 with rfl | hm
        · exact of_case a
        · have heq : (⟨Finsupp.single a (m + 1),
              Finsupp.single_ne_zero.mpr (Nat.succ_ne_zero m)⟩ : FreeCommSemigroup α) =
              ⟨Finsupp.single a m, Finsupp.single_ne_zero.mpr hm⟩ * of a := by
            ext b
            simp [Finsupp.single_add]
          rw [heq]
          exact mul_case _ _ (ihm hm) (of_case a)
    by_cases hg : g = 0
    · subst hg
      simpa only [add_zero] using hsingle n hn
    · have heq : (⟨Finsupp.single a n + g, hf⟩ : FreeCommSemigroup α) =
          ⟨Finsupp.single a n, Finsupp.single_ne_zero.mpr hn⟩ * ⟨g, hg⟩ := rfl
      rw [heq]
      exact mul_case _ _ (hsingle n hn) (ih hg)

/-- Two homomorphisms out of `FreeCommSemigroup α` agreeing on all generators are equal. -/
@[ext]
theorem ext_hom {M : Type v} [Mul M] {f g : FreeCommSemigroup α →ₙ* M}
    (h : ∀ a : α, f (of a) = g (of a)) : f = g := by
  ext x
  induction x with
  | of_case a => exact h a
  | mul_case y z hy hz => rw [map_mul, map_mul, hy, hz]

end Basic

section Lift

variable {α : Type u} {M : Type v} [CommSemigroup M]

/-- The `WithOne M`-valued finite product associated to a nonzero multiplicity function is never
equal to `1`. -/
theorem prod_withOne_ne_one (f : α → M) (x : FreeCommSemigroup α) :
    (x.toFinsupp.prod fun a k ↦ (f a : WithOne M) ^ k) ≠ 1 := by
  classical
  have hne_supp : x.toFinsupp.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr x.toFinsupp_ne_zero
  rw [Finsupp.prod]
  have hpow_ne_one : ∀ a ∈ x.toFinsupp.support, (f a : WithOne M) ^ (x.toFinsupp a) ≠ 1 := by
    intro a ha
    have hpos : 0 < x.toFinsupp a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    let n : ℕ+ := ⟨x.toFinsupp a, hpos⟩
    have heq : ((Semigroup.ppow (f a) n : M) : WithOne M) =
        (f a : WithOne M) ^ (x.toFinsupp a) := by
      let ι : M →ₙ* WithOne M := ⟨(↑), fun _ _ ↦ rfl⟩
      have h1 : ((Semigroup.ppow (f a) n : M) : WithOne M) =
          Semigroup.ppow (f a : WithOne M) n := Semigroup.map_ppow ι (f a) n
      rw [h1, Semigroup.ppow_eq_pow]
      rfl
    rw [← heq]
    exact WithOne.coe_ne_one
  have hprod_ne : ∀ s : Finset α, s.Nonempty →
      (∀ a ∈ s, (f a : WithOne M) ^ (x.toFinsupp a) ≠ 1) →
      (∏ a ∈ s, (f a : WithOne M) ^ (x.toFinsupp a)) ≠ 1 := by
    intro s hs hmem
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | insert a t hat iht =>
      rw [Finset.prod_insert hat]
      have ha_ne : (f a : WithOne M) ^ (x.toFinsupp a) ≠ 1 :=
        hmem a (Finset.mem_insert_self a t)
      by_cases ht : t.Nonempty
      · have ht_ne : (∏ b ∈ t, (f b : WithOne M) ^ (x.toFinsupp b)) ≠ 1 :=
          iht ht (fun b hb ↦ hmem b (Finset.mem_insert_of_mem hb))
        rcases WithOne.ne_one_iff_exists.mp ha_ne with ⟨m₁, hm₁⟩
        rcases WithOne.ne_one_iff_exists.mp ht_ne with ⟨m₂, hm₂⟩
        rw [← hm₁, ← hm₂, ← WithOne.coe_mul]
        exact WithOne.coe_ne_one
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, mul_one]
        exact ha_ne
  exact hprod_ne x.toFinsupp.support hne_supp hpow_ne_one

/-- Universal property of `FreeCommSemigroup α`: functions `α → M` into a commutative semigroup
`M` correspond bijectively to multiplicative homomorphisms `FreeCommSemigroup α →ₙ* M`. -/
noncomputable def lift : (α → M) ≃ (FreeCommSemigroup α →ₙ* M) where
  toFun f :=
    { toFun := fun x ↦
        (x.toFinsupp.prod fun a k ↦ (f a : WithOne M) ^ k).unone (prod_withOne_ne_one f x)
      map_mul' := fun x y ↦ by
        apply WithOne.coe_injective
        rw [WithOne.coe_mul, WithOne.coe_unone, WithOne.coe_unone, WithOne.coe_unone,
          toFinsupp_mul]
        exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _) }
  invFun g := fun a ↦ g (of a)
  left_inv f := funext fun a ↦ by
    apply WithOne.coe_injective
    change ((of a).toFinsupp.prod fun b k ↦ (f b : WithOne M) ^ k).unone _ = (f a : WithOne M)
    rw [WithOne.coe_unone, toFinsupp_of,
      Finsupp.prod_single_index (h := fun b k ↦ (f b : WithOne M) ^ k) (pow_zero _), pow_one]
  right_inv g := ext_hom fun a ↦ by
    apply WithOne.coe_injective
    change ((of a).toFinsupp.prod fun b k ↦ (g (of b) : WithOne M) ^ k).unone _ =
      (g (of a) : WithOne M)
    rw [WithOne.coe_unone, toFinsupp_of,
      Finsupp.prod_single_index (h := fun b k ↦ (g (of b) : WithOne M) ^ k) (pow_zero _),
      pow_one]

@[simp, grind =]
theorem lift_of (f : α → M) (a : α) : lift f (of a) = f a :=
  congrFun (lift.left_inv f) a

@[simp, grind =]
theorem lift_symm_apply (g : FreeCommSemigroup α →ₙ* M) (a : α) :
    lift.symm g a = g (of a) := rfl

@[simp]
theorem lift_comp_of (g : FreeCommSemigroup α →ₙ* M) :
    lift (fun a ↦ g (of a)) = g :=
  lift.apply_symm_apply g

/-- Word-length homomorphism `FreeCommSemigroup α →ₙ* Multiplicative ℕ+` sending each
generator to `Multiplicative.ofAdd 1`. -/
noncomputable def lengthHom (α : Type u) : FreeCommSemigroup α →ₙ* Multiplicative ℕ+ :=
  lift fun _ ↦ Multiplicative.ofAdd (1 : ℕ+)

lemma lengthHom_def (α : Type u) :
    lengthHom α = lift fun _ ↦ Multiplicative.ofAdd (1 : ℕ+) := rfl

@[simp, grind =]
theorem lengthHom_of (a : α) : lengthHom α (of a) = Multiplicative.ofAdd (1 : ℕ+) :=
  lift_of _ a

/-- For any nonempty alphabet `α`, the word-length homomorphism
`FreeCommSemigroup.lengthHom α` is surjective onto `Multiplicative ℕ+`. -/
theorem lengthHom_surjective [Nonempty α] : Function.Surjective (lengthHom α) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro y
  refine ⟨Semigroup.ppow (of a₀) (Multiplicative.toAdd y), ?_⟩
  rw [Semigroup.map_ppow, lengthHom_of]
  apply Multiplicative.toAdd.injective
  have hmul : ∀ n : ℕ+,
      Multiplicative.toAdd (Semigroup.ppow (Multiplicative.ofAdd (1 : ℕ+)) n) = n := by
    intro n
    induction n using PNat.recOn with
    | one => rfl
    | succ k ih =>
      rw [Semigroup.ppow_succ, toAdd_mul, ih, toAdd_ofAdd]
  exact hmul (Multiplicative.toAdd y)

end Lift

end FreeCommSemigroup

namespace Semigroup

section CompleteSeparabilityFreeComm

/-- Every free commutative semigroup `FreeCommSemigroup α` (over an arbitrary alphabet `α`) is
completely separable. -/
theorem isCompletelySeparable_freeCommSemigroup (α : Type u) :
    IsCompletelySeparable (FreeCommSemigroup α) := by
  classical
  rw [isCompletelySeparable_iff_compl]
  intro a
  let I : Set (FreeCommSemigroup α) := {b | ¬ b.toFinsupp ≤ a.toFinsupp}
  have hI : IsTwoSidedIdeal I := by
    refine ⟨fun s x hx hle ↦ hx ?_, fun x s hx hle ↦ hx ?_⟩
    · exact le_trans (le_add_left le_rfl) hle
    · exact le_trans (le_add_right le_rfl) hle
  have hcompl_fin : (Iᶜ : Set (FreeCommSemigroup α)).Finite := by
    have hIcc_fin : (Set.Icc (0 : α →₀ ℕ) a.toFinsupp).Finite := Set.finite_Icc 0 a.toFinsupp
    refine (hIcc_fin.preimage (f := FreeCommSemigroup.toFinsupp) fun x _ y _ hxy ↦
      FreeCommSemigroup.ext hxy).subset fun b hb ↦ ?_
    simp only [Set.mem_compl_iff, I, Set.mem_ofPred_eq, not_not] at hb
    exact ⟨fun _ ↦ Nat.zero_le _, hb⟩
  have ha_notMem : a ∉ I := by
    simp only [I, Set.mem_ofPred_eq, not_not]
    exact le_rfl
  have hfin : Finite (ReesQuotient hI) := finite_reesQuotient_of_compl_finite hI hcompl_fin
  refine isSeparableFrom_iff_exists_hom.{u, u}.mpr
    ⟨ReesQuotient hI, inferInstance, hfin, reesMk hI, separatesHom_iff.mpr fun y hy hxy ↦ ?_⟩
  have hay : a = y := (reesMk_eq_iff_of_notMem ha_notMem).mp hxy
  exact hy hay.symm

end CompleteSeparabilityFreeComm

/-! ### 2. Miller--O'Reilly--Quick--Ruškuc Zero-Null Extensions -/

/-- The Miller--O'Reilly--Quick--Ruškuc zero-null extension $\mathcal{S}[S, A, \phi]$ of a
semigroup `S` by a null ideal indexed by an additive abelian group `A` along a multiplicative
homomorphism `φ : S →ₙ* Multiplicative A`. -/
inductive ZeroNullExt {S : Type u} {A : Type v} [Semigroup S] [AddCommGroup A]
    (φ : S →ₙ* Multiplicative A) : Type (max u v)
  /-- An element of the base semigroup `S`. -/
  | base (s : S)
  /-- A non-absorbing element of the null ideal indexed by `a : A`. -/
  | grp (a : A)
  /-- The two-sided absorbing zero element. -/
  | zero

namespace ZeroNullExt

section Algebra

variable {S : Type u} {A : Type v} [Semigroup S] [AddCommGroup A]
variable {φ : S →ₙ* Multiplicative A}

/-- Multiplication on `Semigroup.ZeroNullExt φ`: `base` multiplies as in `S`, `grp` pairs
multiply to `zero`, `grp a * base s = grp (a + φ(s))`, `base s * grp a = grp (a - φ(s))`,
and `zero` is two-sided absorbing. -/
def mul : ZeroNullExt φ → ZeroNullExt φ → ZeroNullExt φ
  | zero, _ => zero
  | _, zero => zero
  | base s₁, base s₂ => base (s₁ * s₂)
  | grp _, grp _ => zero
  | grp a, base s => grp (a + Multiplicative.toAdd (φ s))
  | base s, grp a => grp (a - Multiplicative.toAdd (φ s))

/-- Semigroup structure on `Semigroup.ZeroNullExt φ`. -/
instance instSemigroup : Semigroup (ZeroNullExt φ) where
  mul := mul
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z
    · exact congrArg base (mul_assoc _ _ _)
    · change grp (_ - Multiplicative.toAdd (φ (_ * _))) =
        grp (_ - Multiplicative.toAdd (φ _) - Multiplicative.toAdd (φ _))
      rw [map_mul, toAdd_mul]; congr 1; abel
    · rfl
    · change grp (_ - Multiplicative.toAdd (φ _) + Multiplicative.toAdd (φ _)) =
        grp (_ + Multiplicative.toAdd (φ _) - Multiplicative.toAdd (φ _))
      congr 1; abel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change grp (_ + Multiplicative.toAdd (φ _) + Multiplicative.toAdd (φ _)) =
        grp (_ + Multiplicative.toAdd (φ (_ * _)))
      rw [map_mul, toAdd_mul]; congr 1; abel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

@[simp, grind =]
theorem zero_mul (x : ZeroNullExt φ) : (zero : ZeroNullExt φ) * x = zero := by
  cases x <;> rfl

@[simp, grind =]
theorem mul_zero (x : ZeroNullExt φ) : x * (zero : ZeroNullExt φ) = zero := by
  cases x <;> rfl

@[simp, grind =]
theorem base_mul_base (s₁ s₂ : S) :
    (base s₁ : ZeroNullExt φ) * base s₂ = base (s₁ * s₂) := rfl

@[simp, grind =]
theorem grp_mul_grp (a₁ a₂ : A) :
    (grp a₁ : ZeroNullExt φ) * grp a₂ = zero := rfl

@[simp, grind =]
theorem grp_mul_base (a : A) (s : S) :
    (grp a : ZeroNullExt φ) * base s = grp (a + Multiplicative.toAdd (φ s)) := rfl

@[simp, grind =]
theorem base_mul_grp (s : S) (a : A) :
    (base s : ZeroNullExt φ) * grp a = grp (a - Multiplicative.toAdd (φ s)) := rfl

/-- `ZeroNullExt.base` is injective. -/
@[grind =]
theorem base_inj {s₁ s₂ : S} : (base s₁ : ZeroNullExt φ) = base s₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ by injection h, fun h ↦ h ▸ rfl⟩

/-- `ZeroNullExt.grp` is injective. -/
@[grind =]
theorem grp_inj {a₁ a₂ : A} : (grp a₁ : ZeroNullExt φ) = grp a₂ ↔ a₁ = a₂ :=
  ⟨fun h ↦ by injection h, fun h ↦ h ▸ rfl⟩

@[simp]
theorem base_ne_zero (s : S) : (base s : ZeroNullExt φ) ≠ zero := fun h ↦ by cases h

@[simp]
theorem zero_ne_base (s : S) : (zero : ZeroNullExt φ) ≠ base s := fun h ↦ by cases h

@[simp]
theorem grp_ne_zero (a : A) : (grp a : ZeroNullExt φ) ≠ zero := fun h ↦ by cases h

@[simp]
theorem zero_ne_grp (a : A) : (zero : ZeroNullExt φ) ≠ grp a := fun h ↦ by cases h

@[simp]
theorem base_ne_grp (s : S) (a : A) : (base s : ZeroNullExt φ) ≠ grp a := fun h ↦ by cases h

@[simp]
theorem grp_ne_base (a : A) (s : S) : (grp a : ZeroNullExt φ) ≠ base s := fun h ↦ by cases h

/-- `Semigroup.ZeroNullExt φ` is always nontrivial, witnessed by `grp 0 ≠ zero`. -/
instance instNontrivial : Nontrivial (ZeroNullExt φ) :=
  ⟨⟨grp 0, zero, grp_ne_zero 0⟩⟩

/-- Canonical embedding `S →ₙ* ZeroNullExt φ` of the base semigroup. -/
def baseHom (φ : S →ₙ* Multiplicative A) : S →ₙ* ZeroNullExt φ where
  toFun := base
  map_mul' _ _ := rfl

lemma baseHom_def (φ : S →ₙ* Multiplicative A) :
    baseHom φ = ⟨base, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem baseHom_apply (s : S) : baseHom φ s = base s := rfl

/-- The base embedding `Semigroup.ZeroNullExt.baseHom φ` is injective. -/
theorem baseHom_injective (φ : S →ₙ* Multiplicative A) :
    Function.Injective (baseHom φ) := fun _ _ h ↦ base_inj.mp h

/-- The absorbing zero element `ZeroNullExt.zero` satisfies `Semigroup.IsZeroElem`. -/
theorem isZeroElem_zero (φ : S →ₙ* Multiplicative A) :
    IsZeroElem (zero : ZeroNullExt φ) :=
  fun x ↦ ⟨zero_mul x, mul_zero x⟩

/-- The null ideal part `{x_a | a ∈ A} ∪ {0}` of `Semigroup.ZeroNullExt φ`. -/
def nullPart (φ : S →ₙ* Multiplicative A) : Set (ZeroNullExt φ) :=
  {x | x = zero ∨ ∃ a : A, x = grp a}

lemma nullPart_def (φ : S →ₙ* Multiplicative A) :
    nullPart φ = {x | x = zero ∨ ∃ a : A, x = grp a} := rfl

@[simp, grind =]
theorem mem_nullPart_iff {x : ZeroNullExt φ} :
    x ∈ nullPart φ ↔ x = zero ∨ ∃ a : A, x = grp a := Iff.rfl

/-- `nullPart φ` is a two-sided ideal of `ZeroNullExt φ`. -/
theorem isTwoSidedIdeal_nullPart (φ : S →ₙ* Multiplicative A) :
    IsTwoSidedIdeal (nullPart φ) := by
  refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
  · rcases hx with rfl | ⟨a, rfl⟩
    · exact Or.inl (mul_zero s)
    · cases s with
      | zero => exact Or.inl (zero_mul _)
      | grp b => exact Or.inl (grp_mul_grp b a)
      | base t => exact Or.inr ⟨a - Multiplicative.toAdd (φ t), base_mul_grp t a⟩
  · rcases hx with rfl | ⟨a, rfl⟩
    · exact Or.inl (zero_mul s)
    · cases s with
      | zero => exact Or.inl (mul_zero _)
      | grp b => exact Or.inl (grp_mul_grp a b)
      | base t => exact Or.inr ⟨a + Multiplicative.toAdd (φ t), grp_mul_base a t⟩

/-- `ZeroNullExt φ` is finite whenever both `S` and `A` are finite. -/
theorem finite_of_finite [Finite S] [Finite A] : Finite (ZeroNullExt φ) := by
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  let e : Option (S ⊕ A) ≃ ZeroNullExt φ :=
    { toFun
        | none => zero
        | some (Sum.inl s) => base s
        | some (Sum.inr a) => grp a
      invFun
        | zero => none
        | base s => some (Sum.inl s)
        | grp a => some (Sum.inr a)
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  exact Finite.of_equiv (Option (S ⊕ A)) e

end Algebra

section Functoriality

variable {S : Type u} {T : Type w} {A : Type v} {B : Type*}
variable [Semigroup S] [Semigroup T] [AddCommGroup A] [AddCommGroup B]
variable {φ : S →ₙ* Multiplicative A} {ψ : T →ₙ* Multiplicative B}

/-- Functorial homomorphism `ZeroNullExt φ →ₙ* ZeroNullExt ψ` induced by compatible
homomorphisms `f : S →ₙ* T` and `g : A →+ B` satisfying `ψ (f s) = g (φ s)`. -/
def map (f : S →ₙ* T) (g : A →+ B)
    (hfg : ∀ s : S, Multiplicative.toAdd (ψ (f s)) = g (Multiplicative.toAdd (φ s))) :
    ZeroNullExt φ →ₙ* ZeroNullExt ψ where
  toFun
    | base s => base (f s)
    | grp a => grp (g a)
    | zero => zero
  map_mul' x y := by
    cases x <;> cases y
    · simp only [base_mul_base, map_mul]
    · simp only [base_mul_grp, map_sub, hfg]
    · simp only [mul_zero]
    · simp only [grp_mul_base, map_add, hfg]
    · simp only [grp_mul_grp]
    · simp only [mul_zero]
    · simp only [zero_mul]
    · simp only [zero_mul]
    · simp only [zero_mul]

@[simp, grind =]
theorem map_base (f : S →ₙ* T) (g : A →+ B)
    (hfg : ∀ s : S, Multiplicative.toAdd (ψ (f s)) = g (Multiplicative.toAdd (φ s))) (s : S) :
    map f g hfg (base s) = base (f s) := rfl

@[simp, grind =]
theorem map_grp (f : S →ₙ* T) (g : A →+ B)
    (hfg : ∀ s : S, Multiplicative.toAdd (ψ (f s)) = g (Multiplicative.toAdd (φ s))) (a : A) :
    map f g hfg (grp a) = grp (g a) := rfl

@[simp, grind =]
theorem map_zero (f : S →ₙ* T) (g : A →+ B)
    (hfg : ∀ s : S, Multiplicative.toAdd (ψ (f s)) = g (Multiplicative.toAdd (φ s))) :
    map f g hfg zero = zero := rfl

/-- Functoriality on identities: `ZeroNullExt.map (MulHom.id S) (AddMonoidHom.id A)` is the
identity homomorphism. -/
@[simp]
theorem map_id :
    map (MulHom.id S) (AddMonoidHom.id A) (fun _ ↦ rfl) = MulHom.id (ZeroNullExt φ) := by
  ext x
  cases x <;> rfl

/-- Functoriality on composition of compatible morphisms into zero-null extensions. -/
theorem map_comp {U : Type*} {C : Type*} [Semigroup U] [AddCommGroup C]
    {χ : U →ₙ* Multiplicative C}
    (f₁ : S →ₙ* T) (g₁ : A →+ B)
    (h₁ : ∀ s : S, Multiplicative.toAdd (ψ (f₁ s)) = g₁ (Multiplicative.toAdd (φ s)))
    (f₂ : T →ₙ* U) (g₂ : B →+ C)
    (h₂ : ∀ t : T, Multiplicative.toAdd (χ (f₂ t)) = g₂ (Multiplicative.toAdd (ψ t))) :
    (map f₂ g₂ h₂).comp (map f₁ g₁ h₁) =
      map (f₂.comp f₁) (g₂.comp g₁) (fun s ↦ by
        change Multiplicative.toAdd (χ (f₂ (f₁ s))) = g₂ (g₁ (Multiplicative.toAdd (φ s)))
        rw [h₂ (f₁ s), h₁ s]) := by
  ext x
  cases x <;> rfl

end Functoriality

end ZeroNullExt

/-! ### 3. Weak Subsemigroup Separability of Zero-Null Extensions -/

section WeakSeparability

variable {S : Type u} [Semigroup S]

private lemma finite_withZero {P : Type*} [Finite P] : Finite (WithZero P) :=
  inferInstanceAs (Finite (Option P))

private lemma zeroNullExt_sep_zero {φ : S →ₙ* Multiplicative ℤ}
    {U : Subsemigroup (ZeroNullExt φ)} (hz : ZeroNullExt.zero ∉ U) :
    IsSeparableFrom (ZeroNullExt.zero : ZeroNullExt φ) (U : Set (ZeroNullExt φ)) := by
  let g : ZeroNullExt φ →ₙ* WithZero PUnit :=
    { toFun
        | ZeroNullExt.base _ => (PUnit.unit : WithZero PUnit)
        | ZeroNullExt.grp _ => 0
        | ZeroNullExt.zero => 0
      map_mul' := by
        intro x y
        cases x <;> cases y <;> rfl }
  refine ⟨WithZero PUnit, inferInstance, finite_withZero, g,
    separatesHom_iff.mpr fun y hy hgy ↦ ?_⟩
  cases y with
  | base t => exact WithZero.zero_ne_coe hgy
  | zero => exact hz hy
  | grp a =>
    have hmul : (ZeroNullExt.grp a : ZeroNullExt φ) * ZeroNullExt.grp a = ZeroNullExt.zero := rfl
    exact hz (hmul ▸ U.mul_mem hy hy)

private lemma zeroNullExt_sep_base {φ : S →ₙ* Multiplicative ℤ}
    (hS : IsCompletelySeparable S) {U : Subsemigroup (ZeroNullExt φ)}
    {t : S} (ht : ZeroNullExt.base t ∉ U) :
    IsSeparableFrom (ZeroNullExt.base t : ZeroNullExt φ) (U : Set (ZeroNullExt φ)) := by
  obtain ⟨P, _, finP, ψ, hψ⟩ := isCompletelySeparable_iff_compl.mp hS t
  have : Finite P := finP
  let g : ZeroNullExt φ →ₙ* WithZero P :=
    { toFun
        | ZeroNullExt.base s => (ψ s : WithZero P)
        | ZeroNullExt.grp _ => 0
        | ZeroNullExt.zero => 0
      map_mul' := by
        intro x y
        cases x <;> cases y
        · rename_i s₁ s₂
          change (ψ (s₁ * s₂) : WithZero P) = (ψ s₁ : WithZero P) * (ψ s₂ : WithZero P)
          rw [map_mul, WithZero.coe_mul]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl }
  refine ⟨WithZero P, inferInstance, finite_withZero, g,
    separatesHom_iff.mpr fun y hy hgy ↦ ?_⟩
  cases y with
  | zero => exact WithZero.coe_ne_zero hgy
  | grp a => exact WithZero.coe_ne_zero hgy
  | base s =>
    have hts : t = s := by
      by_contra hne
      exact separatesHom_iff.mp hψ s (fun h ↦ hne h.symm) (WithZero.coe_inj.mp hgy)
    exact ht (hts ▸ hy)

private lemma mem_closure_zeroNullExt_base_toAdd {φ : S →ₙ* Multiplicative ℤ}
    (F : Finset (ZeroNullExt φ)) :
    let F_base : Set S := {u | ZeroNullExt.base u ∈ F}
    let H : AddSubgroup ℤ :=
      AddSubgroup.closure ((fun u ↦ Multiplicative.toAdd (φ u)) '' F_base)
    ∀ w ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)),
      ∀ s : S, w = ZeroNullExt.base s → Multiplicative.toAdd (φ s) ∈ H := by
  intro F_base H w hw
  induction hw using Subsemigroup.closure_induction with
  | mem q hq =>
    intro s hqs
    subst hqs
    exact AddSubgroup.subset_closure ⟨s, hq, rfl⟩
  | mul p q _ _ ihp ihq =>
    intro s hpq
    cases p with
    | zero => exact (ZeroNullExt.zero_ne_base s (ZeroNullExt.zero_mul q ▸ hpq)).elim
    | grp a =>
      cases q with
      | zero =>
        rw [ZeroNullExt.mul_zero] at hpq
        exact (ZeroNullExt.zero_ne_base s hpq).elim
      | grp b =>
        rw [ZeroNullExt.grp_mul_grp] at hpq
        exact (ZeroNullExt.zero_ne_base s hpq).elim
      | base t =>
        rw [ZeroNullExt.grp_mul_base] at hpq
        exact (ZeroNullExt.grp_ne_base _ s hpq).elim
    | base s₁ =>
      cases q with
      | zero =>
        rw [ZeroNullExt.mul_zero] at hpq
        exact (ZeroNullExt.zero_ne_base s hpq).elim
      | grp a =>
        rw [ZeroNullExt.base_mul_grp] at hpq
        exact (ZeroNullExt.grp_ne_base _ s hpq).elim
      | base s₂ =>
        have hs : s₁ * s₂ = s := ZeroNullExt.base_inj.mp hpq
        rw [← hs, map_mul, toAdd_mul]
        exact H.add_mem (ihp s₁ rfl) (ihq s₂ rfl)

private lemma mem_closure_zeroNullExt_grp_subset {φ : S →ₙ* Multiplicative ℤ}
    (F : Finset (ZeroNullExt φ)) :
    let F_base : Set S := {u | ZeroNullExt.base u ∈ F}
    let F_grp : Set ℤ := {a | ZeroNullExt.grp a ∈ F}
    let H : AddSubgroup ℤ :=
      AddSubgroup.closure ((fun u ↦ Multiplicative.toAdd (φ u)) '' F_base)
    ∀ x ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)),
      ∀ z : ℤ, x = ZeroNullExt.grp z → ∃ a ∈ F_grp, z - a ∈ H := by
  intro F_base F_grp H x hx
  induction hx using Subsemigroup.closure_induction with
  | mem y hy =>
    intro z hxz
    subst hxz
    exact ⟨z, hy, by rw [sub_self]; exact H.zero_mem⟩
  | mul x y hx hy ihx ihy =>
    intro z hxy
    cases x with
    | zero => exact (ZeroNullExt.zero_ne_grp z (ZeroNullExt.zero_mul y ▸ hxy)).elim
    | base u =>
      cases y with
      | zero =>
        rw [ZeroNullExt.mul_zero] at hxy
        exact (ZeroNullExt.zero_ne_grp z hxy).elim
      | base v =>
        rw [ZeroNullExt.base_mul_base] at hxy
        exact (ZeroNullExt.base_ne_grp _ z hxy).elim
      | grp b =>
        have hz : b - Multiplicative.toAdd (φ u) = z := ZeroNullExt.grp_inj.mp hxy
        obtain ⟨a, ha, hba⟩ := ihy b rfl
        have hu_mem : Multiplicative.toAdd (φ u) ∈ H :=
          mem_closure_zeroNullExt_base_toAdd F (ZeroNullExt.base u) hx u rfl
        refine ⟨a, ha, ?_⟩
        rw [← hz, sub_right_comm]
        exact H.sub_mem hba hu_mem
    | grp b =>
      cases y with
      | zero =>
        rw [ZeroNullExt.mul_zero] at hxy
        exact (ZeroNullExt.zero_ne_grp z hxy).elim
      | grp c =>
        rw [ZeroNullExt.grp_mul_grp] at hxy
        exact (ZeroNullExt.zero_ne_grp z hxy).elim
      | base u =>
        have hz : b + Multiplicative.toAdd (φ u) = z := ZeroNullExt.grp_inj.mp hxy
        obtain ⟨a, ha, hba⟩ := ihx b rfl
        have hu_mem : Multiplicative.toAdd (φ u) ∈ H :=
          mem_closure_zeroNullExt_base_toAdd F (ZeroNullExt.base u) hy u rfl
        refine ⟨a, ha, ?_⟩
        rw [← hz, add_sub_right_comm]
        exact H.add_mem hba hu_mem

private lemma grp_add_mem_closure_of_mem_addSubgroup {φ : S →ₙ* Multiplicative ℤ}
    (F : Finset (ZeroNullExt φ)) {a h : ℤ}
    (ha : ZeroNullExt.grp a ∈ F)
    (hh : h ∈ AddSubgroup.closure
      ((fun u ↦ Multiplicative.toAdd (φ u)) '' {u | ZeroNullExt.base u ∈ F})) :
    ZeroNullExt.grp (a + h) ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)) := by
  have hstep : ∀ x ∈ AddSubgroup.closure
      ((fun u ↦ Multiplicative.toAdd (φ u)) '' {u | ZeroNullExt.base u ∈ F}),
      ∀ b : ℤ, ZeroNullExt.grp b ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)) →
        ZeroNullExt.grp (b + x) ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)) ∧
        ZeroNullExt.grp (b - x) ∈ Subsemigroup.closure (F : Set (ZeroNullExt φ)) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨u, hu, rfl⟩
      intro b hb
      refine ⟨?_, ?_⟩
      · exact ZeroNullExt.grp_mul_base b u ▸
          Subsemigroup.mul_mem _ hb (Subsemigroup.subset_closure hu)
      · exact ZeroNullExt.base_mul_grp u b ▸
          Subsemigroup.mul_mem _ (Subsemigroup.subset_closure hu) hb
    | zero =>
      intro b hb
      simpa only [add_zero, sub_zero] using ⟨hb, hb⟩
    | add x y _ _ ihx ihy =>
      intro b hb
      refine ⟨?_, ?_⟩
      · rw [← add_assoc]
        exact (ihy (b + x) (ihx b hb).1).1
      · rw [sub_add_eq_sub_sub]
        exact (ihy (b - x) (ihx b hb).2).2
    | neg x _ ihx =>
      intro b hb
      simpa only [← sub_eq_add_neg, sub_neg_eq_add] using ⟨(ihx b hb).2, (ihx b hb).1⟩
  exact (hstep h hh a (Subsemigroup.subset_closure ha)).1

private lemma zeroNullExt_sep_grp {φ : S →ₙ* Multiplicative ℤ}
    {F : Finset (ZeroNullExt φ)} {z : ℤ}
    (hz : ZeroNullExt.grp z ∉ Subsemigroup.closure (F : Set (ZeroNullExt φ))) :
    IsSeparableFrom (ZeroNullExt.grp z : ZeroNullExt φ)
      (Subsemigroup.closure (F : Set (ZeroNullExt φ)) : Set (ZeroNullExt φ)) := by
  classical
  let F_base : Set S := {u | ZeroNullExt.base u ∈ F}
  let F_grp : Set ℤ := {a | ZeroNullExt.grp a ∈ F}
  let H : AddSubgroup ℤ :=
    AddSubgroup.closure ((fun u ↦ Multiplicative.toAdd (φ u)) '' F_base)
  have hcoset : ∀ a ∈ F_grp, z - a ∉ H := fun a ha hza ↦ by
    have hmem := grp_add_mem_closure_of_mem_addSubgroup F ha hza
    rw [add_sub_cancel] at hmem
    exact hz hmem
  have hF_grp_fin : F_grp.Finite := by
    refine (F.finite_toSet.preimage fun a _ b _ hab ↦ ZeroNullExt.grp_inj.mp hab).subset
      fun a ha ↦ ha
  obtain ⟨g, hg⟩ := H.isAddCyclic
  let d : ℕ := g.val.natAbs
  have hH_iff : ∀ x : ℤ, x ∈ H ↔ (d : ℤ) ∣ x := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      have hkx : k • g.val = x := congrArg Subtype.val hk
      rw [zsmul_eq_mul] at hkx
      refine Int.natAbs_dvd.mpr ?_
      rw [← hkx]
      exact dvd_mul_left g.val k
    · rcases Int.natAbs_eq g.val with hgpos | hgneg
      · have hx_eq : x = k • g.val := by
          rw [zsmul_eq_mul, hk, ← hgpos, mul_comm]
          simp
        rw [hx_eq]
        exact H.zsmul_mem g.property k
      · have hx_eq : x = (-k) • g.val := by
          rw [zsmul_eq_mul, hk]
          have hneg : (d : ℤ) = -g.val := by linarith
          rw [hneg, Int.cast_neg, Int.cast_id, neg_mul, neg_mul, mul_comm]
        rw [hx_eq]
        exact H.zsmul_mem g.property (-k)
  let M : ℕ :=
    if d = 0 then
      (hF_grp_fin.toFinset.sup fun a ↦ (z - a).natAbs) + 1
    else
      d
  have hM_pos : 0 < M := by
    dsimp only [M]
    split_ifs with hd
    · exact Nat.succ_pos _
    · exact Nat.pos_of_ne_zero hd
  have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  have hH_to_M : ∀ x ∈ H, ((x : ZMod M) = 0) := by
    intro x hx
    have hdx : (d : ℤ) ∣ x := (hH_iff x).mp hx
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd x M).mpr ?_
    by_cases hd : d = 0
    · rw [hd, Nat.cast_zero, zero_dvd_iff] at hdx
      rw [hdx]
      exact dvd_zero _
    · have hMd : M = d := ite_eq_right_iff.mpr fun h ↦ (hd h).elim
      rw [hMd]
      exact hdx
  have hsep_M : ∀ a ∈ F_grp, (z : ZMod M) ≠ (a : ZMod M) := by
    intro a ha hza
    have hdvd : (M : ℤ) ∣ z - a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z - a) M).mp (by rw [Int.cast_sub, hza, sub_self])
    dsimp only [M] at hdvd
    split_ifs at hdvd with hd
    · have hne : z - a ≠ 0 := fun h0 ↦ hcoset a ha (h0.symm ▸ H.zero_mem)
      have hpos : 0 < (z - a).natAbs := Int.natAbs_pos.mpr hne
      have hle_sup : (z - a).natAbs ≤ hF_grp_fin.toFinset.sup fun b ↦ (z - b).natAbs :=
        Finset.le_sup (f := fun b ↦ (z - b).natAbs) (hF_grp_fin.mem_toFinset.mpr ha)
      have hle_dvd : (hF_grp_fin.toFinset.sup fun b ↦ (z - b).natAbs) + 1 ≤ (z - a).natAbs :=
        Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
      omega
    · exact hcoset a ha ((hH_iff (z - a)).mpr hdvd)
  let q_grp : ℤ →+ ZMod M := Int.castAddHom (ZMod M)
  let q_base : S →ₙ* Multiplicative (ZMod M) :=
    { toFun := fun s ↦ Multiplicative.ofAdd (q_grp (Multiplicative.toAdd (φ s)))
      map_mul' := fun s₁ s₂ ↦ by
        simp only [map_mul, toAdd_mul, map_add, ofAdd_add] }
  let q : ZeroNullExt φ →ₙ* ZeroNullExt (MulHom.id (Multiplicative (ZMod M))) :=
    ZeroNullExt.map q_base q_grp (fun s ↦ by simp [q_base])
  have hfin : Finite (ZeroNullExt (MulHom.id (Multiplicative (ZMod M)))) :=
    ZeroNullExt.finite_of_finite
  refine isSeparableFrom_iff_exists_hom.{u, 0}.mpr
    ⟨ZeroNullExt (MulHom.id (Multiplicative (ZMod M))), inferInstance, hfin, q,
      separatesHom_iff.mpr fun y hy hqy ↦ ?_⟩
  cases y with
  | zero => exact ZeroNullExt.grp_ne_zero (q_grp z) hqy
  | base s => exact ZeroNullExt.grp_ne_base (q_grp z) (q_base s) hqy
  | grp w =>
    have hzw : (z : ZMod M) = (w : ZMod M) := ZeroNullExt.grp_inj.mp hqy
    obtain ⟨a, ha, hwa⟩ := mem_closure_zeroNullExt_grp_subset F (ZeroNullExt.grp w) hy w rfl
    have hwa_mod : (w : ZMod M) = (a : ZMod M) := by
      have h0 : ((w - a : ℤ) : ZMod M) = 0 := hH_to_M (w - a) hwa
      rw [Int.cast_sub, sub_eq_zero] at h0
      exact h0
    exact hsep_M a ha (hzw.trans hwa_mod)

/-- **Miller--O'Reilly--Quick--Ruškuc Weak Separability Theorem**: for any completely separable
semigroup `S` and any multiplicative homomorphism `φ : S →ₙ* Multiplicative ℤ`, the zero-null
extension `Semigroup.ZeroNullExt φ` is weakly subsemigroup separable. -/
theorem isWeaklySubsemigroupSeparable_zeroNullExt_of_isCompletelySeparable
    (hS : IsCompletelySeparable S) (φ : S →ₙ* Multiplicative ℤ) :
    IsWeaklySubsemigroupSeparable (ZeroNullExt φ) := by
  intro U hU x hx
  obtain ⟨F, rfl⟩ := Subsemigroup.fg_iff_finset.mp hU
  cases x with
  | zero => exact zeroNullExt_sep_zero hx
  | base t => exact zeroNullExt_sep_base hS hx
  | grp z => exact zeroNullExt_sep_grp hx

/-- For any alphabet `α` and weight function `w : α → ℤ`, the zero-null extension of
`FreeCommSemigroup α` along `FreeCommSemigroup.lift (Multiplicative.ofAdd ∘ w)` is weakly
subsemigroup separable. -/
theorem isWeaklySubsemigroupSeparable_zeroNullExt_freeCommSemigroup_int
    (α : Type u) (w : α → ℤ) :
    IsWeaklySubsemigroupSeparable
      (ZeroNullExt (FreeCommSemigroup.lift fun a ↦ Multiplicative.ofAdd (w a))) :=
  isWeaklySubsemigroupSeparable_zeroNullExt_of_isCompletelySeparable
    (isCompletelySeparable_freeCommSemigroup α) _

/-- Concrete `[Nontrivial]` witness: the Miller--O'Reilly--Quick--Ruškuc semigroup
$\mathcal{S}[\mathrm{FC}_2, \mathbb{Z}, \phi]$ on `FreeCommSemigroup Bool` with weight
`false ↦ 1`, `true ↦ -1` is nontrivial and weakly subsemigroup separable. -/
theorem exists_nontrivial_isWeaklySubsemigroupSeparable_zeroNullExt :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S), IsWeaklySubsemigroupSeparable S :=
  ⟨ZeroNullExt (FreeCommSemigroup.lift fun b : Bool ↦
      Multiplicative.ofAdd (if b then (-1 : ℤ) else 1)),
    inferInstance, inferInstance,
    isWeaklySubsemigroupSeparable_zeroNullExt_freeCommSemigroup_int Bool
      (fun b ↦ if b then -1 else 1)⟩

end WeakSeparability

end Semigroup
