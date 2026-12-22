module

public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Order.Monoid.Defs

import TauCeti.Order.CompactlyGenerated

/-!
# `V`-Lattices, Quotient Multiplicative Lattices, and Direct Products

Develops `V`-lattices (`MultiplicativeLattice.IsVLattice`), quotient multiplicative lattices
(`MultiplicativeLattice.Quotient a`), and binary/indexed direct products (`Prod` and `Pi`) in the
sense of Dilworth, Anderson, and Alarc\'on--Anderson--Jayaram.

## Main declarations

- `MultiplicativeLattice.IsVLattice`, `MultiplicativeLattice.isVLattice_iff`,
  `MultiplicativeLattice.isVLattice_iff_axioms`,
  `MultiplicativeLattice.instIsVLatticeOfIsQuantale`, `MultiplicativeLattice.vMul_le_left`,
  `MultiplicativeLattice.vMul_le_right`, `MultiplicativeLattice.vMul_le_inf`,
  `MultiplicativeLattice.vMul_bot`, `MultiplicativeLattice.vBot_mul`,
  `MultiplicativeLattice.vPow_le_self`, `MultiplicativeLattice.vPow_anti`,
  `MultiplicativeLattice.vBot_pow`, `MultiplicativeLattice.finset_prod_le_of_mem`: `V`-lattices
  and elementary multiplication, power, and finite-product calculus.
- `MultiplicativeLattice.OfInf`, `MultiplicativeLattice.Diamond`,
  `MultiplicativeLattice.not_isQuantale_ofInf_diamond`: meet-multiplication `V`-lattice wrapper on
  any complete lattice and the five-element diamond counterexample (`¬ IsQuantale`).
- `MultiplicativeLattice.Quotient`, `MultiplicativeLattice.Quotient.equivIci`,
  `MultiplicativeLattice.Quotient.orderIsoIci`, `MultiplicativeLattice.isProper_quotient_iff`,
  `MultiplicativeLattice.Quotient.isCompactElement_iff`,
  `MultiplicativeLattice.Quotient.isZeroDivisor_iff`,
  `MultiplicativeLattice.Quotient.ne_bot_and_isZeroDivisor_iff`,
  `MultiplicativeLattice.Quotient.isCompactlyGeneratedMul`,
  `MultiplicativeLattice.Quotient.val_radical`: quotient multiplicative lattices `L / a`.
- `MultiplicativeLattice.instProdIsQuantale`, `MultiplicativeLattice.instProdIsIntegral`,
  `MultiplicativeLattice.instProdIsVLattice`,
  `MultiplicativeLattice.instProdIsCompactlyGeneratedMul`,
  `MultiplicativeLattice.isCompactElement_prod_iff`, `MultiplicativeLattice.residual_prod`,
  `MultiplicativeLattice.radical_prod`, `MultiplicativeLattice.instPiIsQuantale`,
  `MultiplicativeLattice.instPiIsIntegral`, `MultiplicativeLattice.instPiIsVLattice`,
  `MultiplicativeLattice.instPiIsCompactlyGeneratedMul`,
  `MultiplicativeLattice.isCompactElement_pi_iff`, `MultiplicativeLattice.residual_pi`,
  `MultiplicativeLattice.radical_pi`: direct products.

## References

* Sachin Sarode, Chetan Patil, Vinayak Joshi, *On $S$-prime and $S$-primary elements in
  multiplicative lattices*, arXiv:2606.11932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultiplicativeLattice

/-! ### `V`-Lattices -/

/-- A *`V`-lattice* is a complete lattice equipped with a commutative monoid multiplication whose
identity is `⊤` (`IsIntegral L`) and whose multiplication is monotone (`IsOrderedMonoid L`),
relaxing arbitrary-join distributivity of a multiplicative lattice. -/
class IsVLattice (L : Type*) [CommMonoid L] [CompleteLattice L] : Prop
    extends IsIntegral L, IsOrderedMonoid L

/-- Unfolding characterization of `MultiplicativeLattice.IsVLattice`. -/
@[simp, grind =] lemma isVLattice_iff (L : Type*) [CommMonoid L] [CompleteLattice L] :
    IsVLattice L ↔ (1 : L) = ⊤ ∧ ∀ a b c : L, a ≤ b → a * c ≤ b * c :=
  ⟨fun h ↦ ⟨h.one_eq_top, fun _ _ c hab ↦ mul_le_mul_left hab c⟩,
    fun ⟨h1, hmono⟩ ↦
      { toIsIntegral := (isIntegral_iff L).mpr h1
        toIsOrderedMonoid := { mul_le_mul_left := fun a b hab c ↦ hmono a b c hab } }⟩

/-- Axiom characterization of `MultiplicativeLattice.IsVLattice`: monotonicity of multiplication
together with `a * b ≤ a ⊓ b` (since `1 * ⊤ ≤ 1 ⊓ ⊤` forces `⊤ ≤ 1`, hence `1 = ⊤`). -/
lemma isVLattice_iff_axioms (L : Type*) [CommMonoid L] [CompleteLattice L] :
    IsVLattice L ↔
      (∀ a b c : L, a ≤ b → a * c ≤ b * c) ∧ (∀ a b : L, a * b ≤ a ⊓ b) := by
  rw [isVLattice_iff]
  refine ⟨fun ⟨h1, hmono⟩ ↦ ⟨hmono, fun a b ↦ le_inf ?_ ?_⟩, fun ⟨hmono, hinf⟩ ↦ ?_⟩
  · exact (mul_comm a b).trans_le ((hmono b ⊤ a le_top).trans_eq (by rw [← h1, one_mul]))
  · exact (hmono a ⊤ b le_top).trans_eq (by rw [← h1, one_mul])
  · exact ⟨top_unique ((one_mul (⊤ : L)).symm.le.trans ((hinf 1 ⊤).trans_eq (inf_top_eq 1))), hmono⟩

/-- Every commutative integral quantale (multiplicative lattice) is a `V`-lattice. -/
instance (priority := 100) instIsVLatticeOfIsQuantale {L : Type*} [CommMonoid L]
    [CompleteLattice L] [IsQuantale L] [IsIntegral L] : IsVLattice L where
  __ := ‹IsIntegral L›
  __ := IsOrderedMonoid.of_mulLeftMono

section VLatticeCalculus

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsVLattice L]

/-- In a `V`-lattice, `x * y ≤ x`. -/
lemma vMul_le_left (x y : L) : x * y ≤ x := (mul_le_mul_right le_top x).trans_eq (mul_top x)

/-- In a `V`-lattice, `x * y ≤ y`. -/
lemma vMul_le_right (x y : L) : x * y ≤ y := mul_comm x y ▸ vMul_le_left y x

/-- In a `V`-lattice, `x * y ≤ x ⊓ y`. -/
lemma vMul_le_inf (x y : L) : x * y ≤ x ⊓ y := le_inf (vMul_le_left x y) (vMul_le_right x y)

/-- In a `V`-lattice, `x * ⊥ = ⊥`. -/
@[simp, grind =] lemma vMul_bot (x : L) : x * ⊥ = ⊥ := le_bot_iff.mp (vMul_le_right x ⊥)

/-- In a `V`-lattice, `⊥ * x = ⊥`. -/
@[simp, grind =] lemma vBot_mul (x : L) : ⊥ * x = ⊥ := le_bot_iff.mp (vMul_le_left ⊥ x)

/-- In a `V`-lattice, positive powers of `x` lie below `x`. -/
lemma vPow_le_self (x : L) {n : ℕ} (hn : 0 < n) : x ^ n ≤ x := by
  rcases n with _ | _ | k
  · exact absurd hn (Nat.lt_irrefl 0)
  · simp
  · rw [pow_succ]; exact vMul_le_right _ _

/-- In a `V`-lattice, powers are antitone in the exponent: `m ≤ n → x ^ n ≤ x ^ m`. -/
lemma vPow_anti (x : L) {m n : ℕ} (h : m ≤ n) : x ^ n ≤ x ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [pow_add]; exact vMul_le_left _ _

/-- In a `V`-lattice, every positive power of `⊥` is `⊥`. -/
lemma vBot_pow {n : ℕ} (hn : 0 < n) : (⊥ : L) ^ n = ⊥ := le_bot_iff.mp (vPow_le_self ⊥ hn)

/-- In a `V`-lattice, a finite product over `s` lies below each factor `f i` for `i ∈ s`. -/
lemma finset_prod_le_of_mem {ι : Type*} {s : Finset ι} {f : ι → L} {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s, f j) ≤ f i := by
  classical rw [← Finset.mul_prod_erase s f hi]; exact vMul_le_left (f i) _

end VLatticeCalculus

/-! ### Complete Lattices as `V`-Lattices via Binary Meet (`OfInf`) and Diamond Counterexample -/

/-- Canonical wrapper equipping any `CompleteLattice L` with the `V`-lattice structure whose
multiplication is binary meet `⊓` and whose identity is `⊤`. -/
structure OfInf (L : Type*) where
  /-- Underlying element of the lattice. -/
  of : L

namespace OfInf

variable {L : Type*}

@[ext] lemma ext {x y : OfInf L} (h : x.of = y.of) : x = y := by cases x; cases y; congr

/-- Underlying equivalence between `OfInf L` and `L`. -/
def equiv : OfInf L ≃ L := ⟨OfInf.of, OfInf.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : OfInf L) : equiv x = x.of := rfl

@[simp, grind =] lemma equiv_symm_apply (x : L) : equiv.symm x = ⟨x⟩ := rfl

/-- `OfInf L` inherits nontriviality from `L`. -/
instance instNontrivial [Nontrivial L] : Nontrivial (OfInf L) := equiv.nontrivial

/-- `OfInf L` inherits finiteness from `L`. -/
instance instFinite [Finite L] : Finite (OfInf L) := Finite.of_equiv L equiv.symm

/-- Complete lattice structure on `OfInf L` transported from `L`. -/
instance instCompleteLattice [CompleteLattice L] : CompleteLattice (OfInf L) :=
  equiv.completeLattice

@[simp, grind =] lemma of_le_of [CompleteLattice L] {x y : OfInf L} : x.of ≤ y.of ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma of_bot [CompleteLattice L] : (⊥ : OfInf L).of = ⊥ := rfl

@[simp, grind =] lemma of_top [CompleteLattice L] : (⊤ : OfInf L).of = ⊤ := rfl

@[simp, grind =]
lemma of_sup [CompleteLattice L] (x y : OfInf L) : (x ⊔ y).of = x.of ⊔ y.of := rfl

@[simp, grind =]
lemma of_inf [CompleteLattice L] (x y : OfInf L) : (x ⊓ y).of = x.of ⊓ y.of := rfl

/-- Order isomorphism between `OfInf L` and `L`. -/
def orderIso [CompleteLattice L] : OfInf L ≃o L := ⟨equiv, Iff.rfl⟩

@[simp, grind =] lemma orderIso_apply [CompleteLattice L] (x : OfInf L) : orderIso x = x.of := rfl

@[simp, grind =] lemma orderIso_symm_apply [CompleteLattice L] (x : L) :
    orderIso.symm x = ⟨x⟩ := rfl

/-- Commutative monoid structure on `OfInf L` with `x * y = x ⊓ y` and `1 = ⊤`. -/
instance instCommMonoid [CompleteLattice L] : CommMonoid (OfInf L) where
  mul x y := x ⊓ y; one := ⊤
  mul_assoc := inf_assoc; one_mul := top_inf_eq; mul_one := inf_top_eq; mul_comm := inf_comm

@[simp, grind =] lemma mul_eq_inf [CompleteLattice L] (x y : OfInf L) : x * y = x ⊓ y := rfl

@[simp, grind =] lemma of_mul [CompleteLattice L] (x y : OfInf L) : (x * y).of = x.of ⊓ y.of := rfl

@[simp, grind =] lemma one_eq_top_ofInf [CompleteLattice L] : (1 : OfInf L) = ⊤ := rfl

/-- `OfInf L` is integral (`1 = ⊤`). -/
instance instIsIntegral [CompleteLattice L] : IsIntegral (OfInf L) := ⟨rfl⟩

/-- Every complete lattice `L` becomes a `V`-lattice as `OfInf L` under binary meet `⊓`. -/
instance instIsVLattice [CompleteLattice L] : IsVLattice (OfInf L) :=
  (isVLattice_iff (OfInf L)).mpr ⟨rfl, fun _ _ c hab ↦ inf_le_inf_right c hab⟩

end OfInf

/-- The five-element modular non-distributive diamond complete lattice `M₃`, consisting of `bot`,
three pairwise incomparable atoms `atom 0`, `atom 1`, `atom 2`, and `top`. -/
inductive Diamond : Type
  /-- Bottom element `⊥` of `Diamond`. -/
  | bot : Diamond
  /-- Atom indexed by `i : Fin 3` in `Diamond`. -/
  | atom (i : Fin 3) : Diamond
  /-- Top element `⊤` of `Diamond`. -/
  | top : Diamond
  deriving DecidableEq

namespace Diamond

/-- Explicit `Fintype` enumeration of `MultiplicativeLattice.Diamond`. -/
instance instFintype : Fintype Diamond where
  elems := {.bot, .atom 0, .atom 1, .atom 2, .top}
  complete x := by rcases x with _ | i | _ <;> [decide; (fin_cases i <;> decide); decide]

/-- Bottom element of `MultiplicativeLattice.Diamond`. -/
instance instBot : Bot Diamond := ⟨bot⟩

/-- Top element of `MultiplicativeLattice.Diamond`. -/
instance instTop : Top Diamond := ⟨top⟩

@[simp] lemma bot_eq : (⊥ : Diamond) = bot := rfl

@[simp] lemma top_eq : (⊤ : Diamond) = top := rfl

/-- Partial order on `MultiplicativeLattice.Diamond`: `x ≤ y ↔ x = bot ∨ y = top ∨ x = y`. -/
instance instPartialOrder : PartialOrder Diamond where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl <;> first | cases h | exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl <;> rcases hyx with h₁ | h₂ | h₃ <;>
      first | rfl | exact h₁.symm | exact h₂ | exact h₃.symm | cases h₁ | cases h₂

/-- Definitional characterization of `≤` on `MultiplicativeLattice.Diamond`. -/
@[grind =] lemma le_def {x y : Diamond} : x ≤ y ↔ x = bot ∨ y = top ∨ x = y := Iff.rfl

/-- Bounded order on `MultiplicativeLattice.Diamond`. -/
instance instBoundedOrder : BoundedOrder Diamond where
  bot := bot
  bot_le _ := Or.inl rfl
  top := top
  le_top _ := Or.inr (Or.inl rfl)

/-- `MultiplicativeLattice.Diamond` is nontrivial since `bot ≠ top`. -/
instance instNontrivial : Nontrivial Diamond := ⟨⟨bot, top, fun h ↦ nomatch h⟩⟩

/-- Binary join operation on `MultiplicativeLattice.Diamond`. -/
def sup (x y : Diamond) : Diamond :=
  match x, y with
  | bot, z => z
  | top, _ => top
  | atom _, bot => x
  | atom _, top => top
  | atom i, atom j => if i = j then atom i else top

/-- Binary meet operation on `MultiplicativeLattice.Diamond`. -/
def inf (x y : Diamond) : Diamond :=
  match x, y with
  | bot, _ => bot
  | top, z => z
  | atom _, bot => bot
  | atom _, top => x
  | atom i, atom j => if i = j then atom i else bot

/-- Lattice structure on `MultiplicativeLattice.Diamond`. -/
instance instLattice : Lattice Diamond where
  sup := sup
  le_sup_left x y := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [sup, le_def]
    by_cases hij : i = j <;> simp [hij]
  le_sup_right x y := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [sup, le_def]
    by_cases hij : i = j <;> simp [hij]
  sup_le x y z h₁ h₂ := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
      simp only [sup, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
        or_false] at h₁ h₂ ⊢ <;>
      (try split_ifs) <;>
      simp_all
  inf := inf
  inf_le_left x y := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [inf, le_def]
    by_cases hij : i = j <;> simp [hij]
  inf_le_right x y := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [inf, le_def]
    by_cases hij : i = j <;> simp [hij]
  le_inf x y z h₁ h₂ := by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
      simp only [inf, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
        or_false] at h₁ h₂ ⊢ <;>
      (try split_ifs) <;>
      simp_all

/-- Complete lattice structure on `MultiplicativeLattice.Diamond`. -/
noncomputable instance instCompleteLattice : CompleteLattice Diamond where
  __ := instLattice
  __ := instBoundedOrder
  sSup := (Fintype.toCompleteLattice Diamond).sSup
  sInf := (Fintype.toCompleteLattice Diamond).sInf
  isLUB_sSup := (Fintype.toCompleteLattice Diamond).isLUB_sSup
  isGLB_sInf := (Fintype.toCompleteLattice Diamond).isGLB_sInf

end Diamond

/-- The nontrivial finite `V`-lattice `OfInf Diamond` is not a multiplicative lattice
(`¬ IsQuantale (OfInf Diamond)`), since meet fails to distribute over binary joins in `Diamond`. -/
theorem not_isQuantale_ofInf_diamond : ¬ IsQuantale (OfInf Diamond) := fun _ ↦
  nomatch congrArg OfInf.of
    (Quantale.mul_sup_distrib (x := (⟨.atom 0⟩ : OfInf Diamond)) (y := ⟨.atom 1⟩) (z := ⟨.atom 2⟩))

/-! ### Quotient Multiplicative Lattices (`Quotient a`) -/

/-- The quotient `L / a` of an ordered type `L` at `a : L`, realized on the upper interval
`{x : L // a ≤ x}`. When `L` is a multiplicative lattice, multiplication on `Quotient a` is given
by `(x, y) ↦ x * y ⊔ a`. -/
@[ext]
structure Quotient {L : Type*} [LE L] (a : L) where
  /-- Underlying element of `L`. -/
  val : L
  /-- Witness that `a ≤ val`. -/
  le_val : a ≤ val

namespace Quotient

section PartialOrder

variable {L : Type*} [PartialOrder L]

/-- Canonical equivalence between `Quotient a` and the upper interval `Set.Ici a`. -/
def equivIci (a : L) : Quotient a ≃ Set.Ici a :=
  ⟨fun x ↦ ⟨x.val, x.le_val⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivIci_apply (a : L) (x : Quotient a) :
    equivIci a x = ⟨x.val, x.le_val⟩ := rfl

@[simp, grind =] lemma equivIci_symm_apply (a : L) (x : Set.Ici a) :
    (equivIci a).symm x = ⟨x.val, x.property⟩ := rfl

/-- Partial order on `Quotient a` inherited from `L`. -/
instance instPartialOrder {a : L} : PartialOrder (Quotient a) where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Quotient.ext (le_antisymm h₁ h₂)

@[simp, grind =] lemma val_le_val {a : L} {x y : Quotient a} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma val_lt_val {a : L} {x y : Quotient a} : x.val < y.val ↔ x < y := Iff.rfl

@[simp, grind =] lemma mk_le_mk {a x y : L} (hx : a ≤ x) (hy : a ≤ y) :
    (⟨x, hx⟩ : Quotient a) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

/-- Order isomorphism between `Quotient a` and `Set.Ici a`. -/
def orderIsoIci (a : L) : Quotient a ≃o Set.Ici a := ⟨equivIci a, Iff.rfl⟩

@[simp, grind =] lemma orderIsoIci_apply (a : L) (x : Quotient a) :
    orderIsoIci a x = ⟨x.val, x.le_val⟩ := rfl

@[simp, grind =] lemma orderIsoIci_symm_apply (a : L) (x : Set.Ici a) :
    (orderIsoIci a).symm x = ⟨x.val, x.property⟩ := rfl

end PartialOrder

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- Complete lattice structure on `Quotient a` with bottom `a`, top `⊤`, inherited binary joins
and meets, `sSup S = sSup (val '' S) ⊔ a`, and `sInf S = sInf (val '' S)`. -/
instance instCompleteLattice {a : L} : CompleteLattice (Quotient a) where
  __ := instPartialOrder
  bot := ⟨a, le_rfl⟩; bot_le x := x.le_val; top := ⟨⊤, le_top⟩; le_top _ := le_top
  sup x y := ⟨x.val ⊔ y.val, x.le_val.trans le_sup_left⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, le_inf x.le_val y.le_val⟩
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  sSup S := ⟨sSup (Quotient.val '' S) ⊔ a, le_sup_right⟩
  isLUB_sSup _ := ⟨fun _ hx ↦ (le_sSup (Set.mem_image_of_mem Quotient.val hx)).trans le_sup_left,
    fun z hz ↦ sup_le (sSup_le fun _ ⟨_, hx, hval⟩ ↦ hval ▸ hz hx) z.le_val⟩
  sInf S := ⟨sInf (Quotient.val '' S), le_sInf fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.le_val⟩
  isGLB_sInf _ := ⟨fun _ hx ↦ sInf_le (Set.mem_image_of_mem Quotient.val hx),
    fun _ hz ↦ le_sInf fun _ ⟨_, hx, hval⟩ ↦ hval ▸ hz hx⟩

@[simp, grind =] lemma val_bot {a : L} : (⊥ : Quotient a).val = a := rfl

@[simp, grind =] lemma val_top {a : L} : (⊤ : Quotient a).val = ⊤ := rfl

@[simp, grind =] lemma val_sup {a : L} (x y : Quotient a) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =] lemma val_inf {a : L} (x y : Quotient a) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp, grind =] lemma val_sSup {a : L} (S : Set (Quotient a)) :
    (sSup S).val = sSup (Quotient.val '' S) ⊔ a := rfl

@[simp, grind =] lemma val_sInf {a : L} (S : Set (Quotient a)) :
    (sInf S).val = sInf (Quotient.val '' S) := rfl

@[simp, grind =] lemma lt_top_iff {a : L} {x : Quotient a} : x < ⊤ ↔ x.val < ⊤ := Iff.rfl

private lemma isCompactElement_of_val {a : L} {x : Quotient a} (hx : IsCompactElement x.val) :
    IsCompactElement x := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hx ⊢
  intro S ⟨y₀, hy₀⟩ hdir hle
  have ha_le : a ≤ sSup (Quotient.val '' S) :=
    y₀.le_val.trans (le_sSup (Set.mem_image_of_mem Quotient.val hy₀))
  have hx_le : x.val ≤ sSup (Quotient.val '' S) := by
    have hval : x.val ≤ sSup (Quotient.val '' S) ⊔ a := hle; rwa [sup_eq_left.mpr ha_le] at hval
  have hdir' : DirectedOn (· ≤ ·) (Quotient.val '' S) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    obtain ⟨z, hzS, hy₁z, hy₂z⟩ := hdir y₁ hy₁ y₂ hy₂
    exact ⟨z.val, Set.mem_image_of_mem Quotient.val hzS, hy₁z, hy₂z⟩
  obtain ⟨_, ⟨z, hzS, rfl⟩, hxz⟩ :=
    hx (Quotient.val '' S) ⟨y₀.val, Set.mem_image_of_mem Quotient.val hy₀⟩ hdir' hx_le
  exact ⟨z, hzS, hxz⟩

/-- When `a` is compact in `L`, an element `x : Quotient a` is compact in `Quotient a` if and only
if `x.val` is compact in `L`. -/
theorem isCompactElement_iff {a : L} (ha : IsCompactElement a) {x : Quotient a} :
    IsCompactElement x ↔ IsCompactElement x.val := by
  refine ⟨fun hx ↦ ?_, isCompactElement_of_val⟩
  rw [isCompactElement_iff_le_of_directed_sSup_le] at ha hx ⊢
  intro D hne hdir hle
  obtain ⟨d₀, hd₀D, had₀⟩ := ha D hne hdir (x.le_val.trans hle)
  let Q : Set (Quotient a) := {q : Quotient a | q.val ∈ D ∧ d₀ ≤ q.val}
  have hQdir : DirectedOn (· ≤ ·) Q := by
    rintro q₁ ⟨hq₁D, hd₀₁⟩ q₂ ⟨hq₂D, hd₀₂⟩
    obtain ⟨d, hdD, hq₁d, hq₂d⟩ := hdir q₁.val hq₁D q₂.val hq₂D
    exact ⟨⟨d, had₀.trans (hd₀₁.trans hq₁d)⟩, ⟨hdD, hd₀₁.trans hq₁d⟩, hq₁d, hq₂d⟩
  have hxQ : x ≤ sSup Q := by
    change x.val ≤ sSup (Quotient.val '' Q) ⊔ a
    refine (hle.trans (sSup_le fun d hdD ↦ ?_)).trans le_sup_left
    obtain ⟨d', hd'D, hdd', hd₀d'⟩ := hdir d hdD d₀ hd₀D
    have hq'Q : (⟨d', had₀.trans hd₀d'⟩ : Quotient a) ∈ Q := ⟨hd'D, hd₀d'⟩
    exact hdd'.trans (le_sSup (Set.mem_image_of_mem Quotient.val hq'Q))
  obtain ⟨q, hqQ, hxq⟩ := hx Q ⟨⟨d₀, had₀⟩, hd₀D, le_rfl⟩ hQdir hxQ
  exact ⟨q.val, hqQ.1, hxq⟩

end CompleteLattice

end Quotient

/-- An element `x : Quotient a` is proper in `Quotient a` if and only if `x.val` is proper in
`L`. -/
@[grind =] lemma isProper_quotient_iff {L : Type*} [CompleteLattice L] {a : L} {x : Quotient a} :
    IsProper x ↔ IsProper x.val := Iff.rfl

private lemma sup_pow_le_pow_sup {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] (c a : L) {n : ℕ} (hn : 0 < n) : (c ⊔ a) ^ n ≤ c ^ n ⊔ a := by
  rcases n with _ | k
  · exact absurd hn (Nat.lt_irrefl 0)
  · induction k with
    | zero => simp
    | succ m ih =>
      calc (c ⊔ a) ^ (m + 2) = (c ⊔ a) ^ (m + 1) * (c ⊔ a) := pow_succ (c ⊔ a) (m + 1)
        _ ≤ (c ^ (m + 1) ⊔ a) * (c ⊔ a) := mul_le_mul_right' (ih (Nat.succ_pos m)) (c ⊔ a)
        _ = (c ^ (m + 1) * c ⊔ c ^ (m + 1) * a) ⊔ (a * c ⊔ a * a) := by
          rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
        _ ≤ (c ^ (m + 2) ⊔ a) ⊔ (a ⊔ a) :=
          sup_le_sup (sup_le_sup (pow_succ c (m + 1)).symm.le (mul_le_right _ a))
            (sup_le_sup (mul_le_left a c) (mul_le_left a a))
        _ = c ^ (m + 2) ⊔ a := by simp

namespace Quotient

section MultiplicativeStructure

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Commutative monoid structure on `Quotient a` with multiplication `x ∘ y = ⟨x * y ⊔ a, _⟩`
and multiplicative identity `⊤`. -/
instance instCommMonoid {a : L} : CommMonoid (Quotient a) where
  mul x y := ⟨x.val * y.val ⊔ a, le_sup_right⟩
  one := ⊤
  mul_comm x y := Quotient.ext (by change x.val * y.val ⊔ a = y.val * x.val ⊔ a; rw [mul_comm])
  one_mul x := Quotient.ext (by
    change ⊤ * x.val ⊔ a = x.val; rw [top_mul, sup_eq_left.mpr x.le_val])
  mul_one x := Quotient.ext (by
    change x.val * ⊤ ⊔ a = x.val; rw [mul_top, sup_eq_left.mpr x.le_val])
  mul_assoc x y z := Quotient.ext (by
    change (x.val * y.val ⊔ a) * z.val ⊔ a = x.val * (y.val * z.val ⊔ a) ⊔ a
    rw [Quantale.sup_mul_distrib, sup_assoc, sup_eq_right.mpr (mul_le_left a z.val),
      Quantale.mul_sup_distrib, ← mul_assoc, sup_assoc, sup_eq_right.mpr (mul_le_right x.val a)])

@[simp, grind =] lemma val_mul {a : L} (x y : Quotient a) : (x * y).val = x.val * y.val ⊔ a := rfl

@[simp, grind =] lemma val_one {a : L} : (1 : Quotient a).val = ⊤ := rfl

/-- `Quotient a` is an integral multiplicative lattice (`1 = ⊤`). -/
instance instIsIntegral {a : L} : IsIntegral (Quotient a) := ⟨rfl⟩

private lemma mul_sSup_le_aux {a : L} (x : Quotient a) (S : Set (Quotient a)) :
    x * sSup S ≤ ⨆ y ∈ S, x * y := by
  change x.val * (sSup (Quotient.val '' S) ⊔ a) ⊔ a ≤ (⨆ y ∈ S, x * y).val
  rw [Quantale.mul_sup_distrib, IsQuantale.mul_sSup_distrib, iSup_image]
  refine sup_le (sup_le (iSup₂_le fun y hy ↦ ?_)
    ((mul_le_right x.val a).trans (⨆ y ∈ S, x * y).le_val)) (⨆ y ∈ S, x * y).le_val
  have hxy : x * y ≤ ⨆ z ∈ S, x * z := le_iSup₂ (f := fun z _ ↦ x * z) y hy
  exact le_sup_left.trans hxy

/-- `Quotient a` is a quantale, hence a commutative integral multiplicative lattice and a
`V`-lattice. -/
instance instIsQuantale {a : L} : IsQuantale (Quotient a) where
  mul_sSup_distrib x S := le_antisymm (mul_sSup_le_aux x S) (iSup₂_le fun _ hy ↦
    sup_le_sup_right (mul_le_mul_left' (val_le_val.mpr (le_sSup hy)) x.val) a)
  sSup_mul_distrib S y := by
    rw [mul_comm, show (⨆ x ∈ S, x * y) = ⨆ x ∈ S, y * x from
      iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm x y]
    exact le_antisymm (mul_sSup_le_aux y S) (iSup₂_le fun _ hx ↦
      sup_le_sup_right (mul_le_mul_left' (val_le_val.mpr (le_sSup hx)) y.val) a)

/-- Positive powers in `Quotient a` satisfy `(x ^ n).val = x.val ^ n ⊔ a`. -/
lemma val_pow {a : L} (x : Quotient a) {n : ℕ} (hn : 0 < n) : (x ^ n).val = x.val ^ n ⊔ a := by
  rcases n with _ | k
  · exact absurd hn (Nat.lt_irrefl 0)
  · induction k with
    | zero => simp [sup_eq_left.mpr x.le_val]
    | succ m ih =>
      rw [pow_succ, val_mul, ih (Nat.succ_pos m), Quantale.sup_mul_distrib, ← pow_succ,
        sup_assoc, sup_eq_right.mpr (mul_le_left a x.val)]

/-- An element `x : Quotient a` is a zero divisor in `Quotient a` if and only if there exists
`y : L` with `a < y` and `x.val * y ≤ a`. -/
theorem isZeroDivisor_iff {a : L} {x : Quotient a} :
    IsZeroDivisor x ↔ ∃ y : L, a < y ∧ x.val * y ≤ a := by
  rw [MultiplicativeLattice.isZeroDivisor_iff]
  refine ⟨fun ⟨q, hq_ne, hxq⟩ ↦ ⟨q.val,
      lt_of_le_of_ne q.le_val fun h ↦ hq_ne (Quotient.ext h.symm),
      sup_eq_right.mp (congrArg Quotient.val hxq)⟩,
    fun ⟨y, hay, hxy⟩ ↦ ⟨⟨y, hay.le⟩, fun h ↦ hay.ne' (congrArg Quotient.val h),
      Quotient.ext (sup_eq_right.mpr hxy)⟩⟩

/-- An element `x : Quotient a` is a nonzero (`≠ ⊥`) zero divisor in `Quotient a` if and only if
`a < x.val` and there exists `y : L` with `a < y` and `x.val * y ≤ a`. -/
theorem ne_bot_and_isZeroDivisor_iff {a : L} {x : Quotient a} :
    (x ≠ ⊥ ∧ IsZeroDivisor x) ↔ a < x.val ∧ ∃ y : L, a < y ∧ x.val * y ≤ a :=
  and_congr ⟨fun hx ↦ lt_of_le_of_ne x.le_val fun h ↦ hx (Quotient.ext h.symm),
    fun hax hx ↦ hax.ne' (congrArg Quotient.val hx)⟩ isZeroDivisor_iff

/-- When `a` is compact in `L`, radicals commute with passing to `Quotient a`:
`(radical x).val = radical x.val`. -/
theorem val_radical {a : L} (ha : IsCompactElement a) (x : Quotient a) :
    (radical x).val = radical x.val := by
  rw [radical_def, radical_def, val_sSup]
  refine le_antisymm (sup_le (sSup_le ?_) (le_sSup ⟨ha, 1, Nat.one_pos, by simpa using x.le_val⟩))
    (sSup_le fun c ⟨hc, n, hn, hcn⟩ ↦ ?_)
  · rintro _ ⟨q, ⟨hq, n, hn, hqn⟩, rfl⟩
    refine le_sSup ⟨(isCompactElement_iff ha).mp hq, n, hn, ?_⟩
    have hval : (q ^ n).val ≤ x.val := hqn; rw [val_pow q hn] at hval
    exact le_sup_left.trans hval
  · let q : Quotient a := ⟨c ⊔ a, le_sup_right⟩
    have hqn : q ^ n ≤ x := by
      change (q ^ n).val ≤ x.val; rw [val_pow q hn]
      exact sup_le ((sup_pow_le_pow_sup c a hn).trans (sup_le hcn x.le_val)) x.le_val
    have hq_mem : q ∈ {z : Quotient a | IsCompactElement z ∧ ∃ m : ℕ, 0 < m ∧ z ^ m ≤ x} :=
      ⟨(isCompactElement_iff ha).mpr (hc.sup ha), n, hn, hqn⟩
    exact le_sup_left.trans ((le_sSup (Set.mem_image_of_mem Quotient.val hq_mem)).trans le_sup_left)

/-- If `L` is a compactly generated multiplicative lattice and `a : L` is compact, then
`Quotient a` is also a compactly generated multiplicative lattice. -/
theorem isCompactlyGeneratedMul [IsCompactlyGeneratedMul L] {a : L} (ha : IsCompactElement a) :
    IsCompactlyGeneratedMul (Quotient a) := by
  rw [isCompactlyGeneratedMul_iff]
  refine ⟨⟨fun x ↦ ?_⟩, isCompactElement_of_val IsCompactlyGeneratedMul.isCompactElement_top,
    fun _ _ hu hv ↦ isCompactElement_of_val ((IsCompactlyGeneratedMul.isCompactElement_mul
      ((isCompactElement_iff ha).mp hu) ((isCompactElement_iff ha).mp hv)).sup ha)⟩
  obtain ⟨S, hS_comp, hS_sup⟩ := IsCompactlyGenerated.exists_sSup_eq x.val
  refine ⟨(fun c ↦ ⟨c ⊔ a, le_sup_right⟩) '' S,
    fun _ ⟨c, hcS, hq⟩ ↦ hq ▸ isCompactElement_of_val ((hS_comp c hcS).sup ha),
    ⟨fun _ ⟨c, hcS, hq⟩ ↦ hq ▸ sup_le ((le_sSup hcS).trans hS_sup.le) x.le_val, fun z hz ↦ ?_⟩⟩
  change x.val ≤ z.val; rw [← hS_sup]
  exact sSup_le fun c hcS ↦ le_sup_left.trans (hz ⟨c, hcS, rfl⟩)

end MultiplicativeStructure

end Quotient

/-! ### Binary Direct Products (`Prod`) -/

/-- Binary product of quantales is a quantale. -/
scoped instance instProdIsQuantale {L₁ L₂ : Type*} [Semigroup L₁] [CompleteLattice L₁]
    [IsQuantale L₁] [Semigroup L₂] [CompleteLattice L₂] [IsQuantale L₂] :
    IsQuantale (L₁ × L₂) where
  mul_sSup_distrib x S := Prod.ext
    (by change x.1 * (sSup S).1 = (⨆ y ∈ S, x * y).1
        rw [Prod.fst_sSup, IsQuantale.mul_sSup_distrib, iSup_image, Prod.fst_iSup]
        exact iSup_congr fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
    (by change x.2 * (sSup S).2 = (⨆ y ∈ S, x * y).2
        rw [Prod.snd_sSup, IsQuantale.mul_sSup_distrib, iSup_image, Prod.snd_iSup]
        exact iSup_congr fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
  sSup_mul_distrib S y := Prod.ext
    (by change (sSup S).1 * y.1 = (⨆ x ∈ S, x * y).1
        rw [Prod.fst_sSup, IsQuantale.sSup_mul_distrib, iSup_image, Prod.fst_iSup]
        exact iSup_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
    (by change (sSup S).2 * y.2 = (⨆ x ∈ S, x * y).2
        rw [Prod.snd_sSup, IsQuantale.sSup_mul_distrib, iSup_image, Prod.snd_iSup]
        exact iSup_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

/-- Binary product of integral structures (`1 = ⊤`) satisfies `1 = ⊤`. -/
instance instProdIsIntegral {L₁ L₂ : Type*} [One L₁] [Top L₁] [IsIntegral L₁]
    [One L₂] [Top L₂] [IsIntegral L₂] : IsIntegral (L₁ × L₂) :=
  (isIntegral_iff (L₁ × L₂)).mpr (Prod.ext one_eq_top one_eq_top)

/-- Binary product of `V`-lattices is a `V`-lattice. -/
instance instProdIsVLattice {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂] :
    IsVLattice (L₁ × L₂) :=
  (isVLattice_iff (L₁ × L₂)).mpr
    ⟨one_eq_top, fun _ _ c hab ↦ ⟨mul_le_mul_left hab.1 c.1, mul_le_mul_left hab.2 c.2⟩⟩

private lemma isCompactElement_fst_of_prod {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] {x : L₁ × L₂} (hx : IsCompactElement x) : IsCompactElement x.1 := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hx ⊢
  intro D ⟨d₀, hd₀⟩ hdir hle
  let S : Set (L₁ × L₂) := (fun d ↦ (d, x.2)) '' D
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨(d, x.2), Set.mem_image_of_mem _ hd, ⟨hd₁d, le_rfl⟩, ⟨hd₂d, le_rfl⟩⟩
  have hxS : x ≤ sSup S := ⟨by rw [Prod.fst_sSup, ← Set.image_comp]; simpa using hle,
    (le_sSup (Set.mem_image_of_mem (fun d ↦ (d, x.2)) hd₀)).2⟩
  obtain ⟨_, ⟨d, hdD, rfl⟩, hxd⟩ := hx S ⟨(d₀, x.2), Set.mem_image_of_mem _ hd₀⟩ hSdir hxS
  exact ⟨d, hdD, hxd.1⟩

private lemma isCompactElement_prod_bot {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    {a : L₁} (ha : IsCompactElement a) : IsCompactElement (a, (⊥ : L₂)) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at ha ⊢
  intro S ⟨s₀, hs₀⟩ hdir hle
  have hdir₁ : DirectedOn (· ≤ ·) (Prod.fst '' S) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, huw, hvw⟩ := hdir u hu v hv
    exact ⟨w.1, Set.mem_image_of_mem Prod.fst hw, huw.1, hvw.1⟩
  obtain ⟨_, ⟨z, hzS, rfl⟩, haz⟩ := ha (Prod.fst '' S)
    ⟨s₀.1, Set.mem_image_of_mem Prod.fst hs₀⟩ hdir₁ (Prod.fst_sSup S ▸ hle.1)
  exact ⟨z, hzS, haz, bot_le⟩

/-- An element `(x₁, x₂)` of a product of complete lattices is compact if and only if both `x₁`
and `x₂` are compact. -/
theorem isCompactElement_prod_iff {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    {x : L₁ × L₂} : IsCompactElement x ↔ IsCompactElement x.1 ∧ IsCompactElement x.2 := by
  let e : L₁ × L₂ ≃o L₂ × L₁ := { toEquiv := Equiv.prodComm L₁ L₂, map_rel_iff' := and_comm }
  refine ⟨fun hx ↦ ⟨isCompactElement_fst_of_prod hx,
      isCompactElement_fst_of_prod (e.isCompactElement hx)⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  have hx_eq : ((x.1, (⊥ : L₂)) ⊔ e.symm (x.2, (⊥ : L₁))) = x :=
    Prod.ext (sup_bot_eq x.1) (bot_sup_eq x.2)
  exact hx_eq ▸
    (isCompactElement_prod_bot hx₁).sup (e.symm.isCompactElement (isCompactElement_prod_bot hx₂))

private lemma prod_isCompactlyGenerated {L₁ L₂ : Type*} [CompleteLattice L₁]
    [IsCompactlyGenerated L₁] [CompleteLattice L₂] [IsCompactlyGenerated L₂] :
    IsCompactlyGenerated (L₁ × L₂) where
  exists_isLUB x := by
    obtain ⟨S₁, hS₁_comp, hS₁_sup⟩ := IsCompactlyGenerated.exists_sSup_eq x.1
    obtain ⟨S₂, hS₂_comp, hS₂_sup⟩ := IsCompactlyGenerated.exists_sSup_eq x.2
    refine ⟨((fun c₁ ↦ (c₁, (⊥ : L₂))) '' S₁) ∪ ((fun c₂ ↦ ((⊥ : L₁), c₂)) '' S₂), ?_,
      ⟨?_, fun u hu ↦ ⟨?_, ?_⟩⟩⟩
    · rintro _ (⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩)
      · exact isCompactElement_prod_iff.mpr ⟨hS₁_comp c₁ hc₁, IsCompactElement.bot⟩
      · exact isCompactElement_prod_iff.mpr ⟨IsCompactElement.bot, hS₂_comp c₂ hc₂⟩
    · rintro _ (⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩)
      · exact ⟨(le_sSup hc₁).trans hS₁_sup.le, bot_le⟩
      · exact ⟨bot_le, (le_sSup hc₂).trans hS₂_sup.le⟩
    · rw [← hS₁_sup]; exact sSup_le fun c₁ hc₁ ↦ (hu (Or.inl ⟨c₁, hc₁, rfl⟩)).1
    · rw [← hS₂_sup]; exact sSup_le fun c₂ hc₂ ↦ (hu (Or.inr ⟨c₂, hc₂, rfl⟩)).2

/-- Binary product of compactly generated multiplicative lattices is compactly generated
multiplicative. -/
instance instProdIsCompactlyGeneratedMul {L₁ L₂ : Type*} [Mul L₁] [CompleteLattice L₁]
    [IsCompactlyGeneratedMul L₁] [Mul L₂] [CompleteLattice L₂] [IsCompactlyGeneratedMul L₂] :
    IsCompactlyGeneratedMul (L₁ × L₂) :=
  (isCompactlyGeneratedMul_iff (L₁ × L₂)).mpr ⟨prod_isCompactlyGenerated,
    isCompactElement_prod_iff.mpr ⟨IsCompactlyGeneratedMul.isCompactElement_top,
      IsCompactlyGeneratedMul.isCompactElement_top⟩,
    fun _ _ ha hb ↦ isCompactElement_prod_iff.mpr
      ⟨IsCompactlyGeneratedMul.isCompactElement_mul
          (isCompactElement_prod_iff.mp ha).1 (isCompactElement_prod_iff.mp hb).1,
        IsCompactlyGeneratedMul.isCompactElement_mul
          (isCompactElement_prod_iff.mp ha).2 (isCompactElement_prod_iff.mp hb).2⟩⟩

/-- Residuals in a binary product of quantales are computed coordinatewise. -/
@[simp, grind =] theorem residual_prod {L₁ L₂ : Type*} [Semigroup L₁] [CompleteLattice L₁]
    [IsQuantale L₁] [Semigroup L₂] [CompleteLattice L₂] [IsQuantale L₂] (a b : L₁ × L₂) :
    residual a b = (residual a.1 b.1, residual a.2 b.2) :=
  le_antisymm
    (by
      have hmul : residual a b * b ≤ a := residual_mul_le a b
      exact ⟨le_residual_iff.mpr hmul.1, le_residual_iff.mpr hmul.2⟩)
    (le_residual_iff.mpr ⟨residual_mul_le a.1 b.1, residual_mul_le a.2 b.2⟩)

/-- Radicals in a binary product of `V`-lattices are computed coordinatewise. -/
@[simp, grind =] theorem radical_prod {L₁ L₂ : Type*} [CommMonoid L₁] [CompleteLattice L₁]
    [IsVLattice L₁] [CommMonoid L₂] [CompleteLattice L₂] [IsVLattice L₂] (x : L₁ × L₂) :
    radical x = (radical x.1, radical x.2) := by
  rw [radical_def, radical_def, radical_def]
  refine le_antisymm (sSup_le fun c ⟨hc, n, hn, hcn⟩ ↦ ?_) ⟨?_, ?_⟩
  · obtain ⟨hc₁, hc₂⟩ := isCompactElement_prod_iff.mp hc
    exact ⟨le_sSup ⟨hc₁, n, hn, hcn.1⟩, le_sSup ⟨hc₂, n, hn, hcn.2⟩⟩
  · rw [Prod.fst_sSup]; refine sSup_le fun c₁ ⟨hc₁, n, hn, hcn₁⟩ ↦ ?_
    have hp : ((c₁, ⊥) : L₁ × L₂) ∈ {y | IsCompactElement y ∧ ∃ m : ℕ, 0 < m ∧ y ^ m ≤ x} :=
      ⟨isCompactElement_prod_iff.mpr ⟨hc₁, IsCompactElement.bot⟩, n, hn,
        by change (c₁ ^ n, (⊥ : L₂) ^ n) ≤ x; rw [vBot_pow hn]; exact ⟨hcn₁, bot_le⟩⟩
    exact le_sSup (Set.mem_image_of_mem Prod.fst hp)
  · rw [Prod.snd_sSup]; refine sSup_le fun c₂ ⟨hc₂, n, hn, hcn₂⟩ ↦ ?_
    have hp : ((⊥, c₂) : L₁ × L₂) ∈ {y | IsCompactElement y ∧ ∃ m : ℕ, 0 < m ∧ y ^ m ≤ x} :=
      ⟨isCompactElement_prod_iff.mpr ⟨IsCompactElement.bot, hc₂⟩, n, hn,
        by change ((⊥ : L₁) ^ n, c₂ ^ n) ≤ x; rw [vBot_pow hn]; exact ⟨bot_le, hcn₂⟩⟩
    exact le_sSup (Set.mem_image_of_mem Prod.snd hp)

/-! ### Indexed Direct Products (`Pi`) -/

/-- Indexed product of quantales is a quantale. -/
scoped instance instPiIsQuantale {ι : Type*} {L : ι → Type*} [∀ i, Semigroup (L i)]
    [∀ i, CompleteLattice (L i)] [∀ i, IsQuantale (L i)] : IsQuantale (∀ i, L i) where
  mul_sSup_distrib f S := funext fun i ↦ by
    change f i * (sSup S) i = (⨆ g ∈ S, f * g) i
    rw [sSup_apply_eq_sSup_image, IsQuantale.mul_sSup_distrib, iSup_image, iSup_apply]
    exact iSup_congr fun g ↦ by by_cases hg : g ∈ S <;> simp [hg]
  sSup_mul_distrib S g := funext fun i ↦ by
    change (sSup S) i * g i = (⨆ f ∈ S, f * g) i
    rw [sSup_apply_eq_sSup_image, IsQuantale.sSup_mul_distrib, iSup_image, iSup_apply]
    exact iSup_congr fun f ↦ by by_cases hf : f ∈ S <;> simp [hf]

/-- Indexed product of integral structures (`1 = ⊤`) satisfies `1 = ⊤`. -/
instance instPiIsIntegral {ι : Type*} {L : ι → Type*} [∀ i, One (L i)] [∀ i, Top (L i)]
    [∀ i, IsIntegral (L i)] : IsIntegral (∀ i, L i) :=
  (isIntegral_iff (∀ i, L i)).mpr (funext fun _ ↦ one_eq_top)

/-- Indexed product of `V`-lattices is a `V`-lattice. -/
instance instPiIsVLattice {ι : Type*} {L : ι → Type*} [∀ i, CommMonoid (L i)]
    [∀ i, CompleteLattice (L i)] [∀ i, IsVLattice (L i)] : IsVLattice (∀ i, L i) :=
  (isVLattice_iff (∀ i, L i)).mpr
    ⟨one_eq_top, fun _ _ c hab i ↦ mul_le_mul_left (hab i) (c i)⟩

private lemma isCompactElement_pi_apply {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
    {f : ∀ i, L i} (hf : IsCompactElement f) (i : ι) : IsCompactElement (f i) := by
  classical
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hf ⊢
  intro D ⟨d₀, hd₀⟩ hdir hle
  let S : Set (∀ j, L j) := Function.update f i '' D
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
    refine ⟨Function.update f i d, Set.mem_image_of_mem _ hd, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    · by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
  have hfS : f ≤ sSup S := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [sSup_apply_eq_sSup_image, ← Set.image_comp]
      have hcomp : ((fun g : ∀ k, L k ↦ g j) ∘ Function.update f j) = id := funext fun _ ↦ by simp
      rwa [hcomp, Set.image_id]
    · simpa [hji] using (le_sSup (Set.mem_image_of_mem (Function.update f i) hd₀)) j
  obtain ⟨_, ⟨d, hdD, rfl⟩, hfd⟩ :=
    hf S ⟨Function.update f i d₀, Set.mem_image_of_mem _ hd₀⟩ hSdir hfS
  exact ⟨d, hdD, by simpa using hfd i⟩

private lemma isCompactElement_update_bot {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
    [DecidableEq ι] (i : ι) {c : L i} (hc : IsCompactElement c) :
    IsCompactElement (Function.update (⊥ : ∀ j, L j) i c) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hc ⊢
  intro S ⟨s₀, hs₀⟩ hdir hle
  have hdir_i : DirectedOn (· ≤ ·) ((fun g : ∀ j, L j ↦ g i) '' S) := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    obtain ⟨g, hg, hg₁g, hg₂g⟩ := hdir g₁ hg₁ g₂ hg₂
    exact ⟨g i, Set.mem_image_of_mem _ hg, hg₁g i, hg₂g i⟩
  have hle_i : c ≤ sSup ((fun g : ∀ j, L j ↦ g i) '' S) := by
    rw [← sSup_apply_eq_sSup_image]; simpa using hle i
  obtain ⟨_, ⟨g, hgS, rfl⟩, hcg⟩ := hc _ ⟨s₀ i, Set.mem_image_of_mem _ hs₀⟩ hdir_i hle_i
  refine ⟨g, hgS, fun j ↦ ?_⟩
  by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

/-- Over a finite index type `ι`, an element `f` of `∀ i, L i` is compact if and only if each
coordinate `f i` is compact. -/
theorem isCompactElement_pi_iff {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, CompleteLattice (L i)] {f : ∀ i, L i} :
    IsCompactElement f ↔ ∀ i, IsCompactElement (f i) := by
  classical
  refine ⟨isCompactElement_pi_apply, fun h ↦ ?_⟩
  have hf_eq : (⨆ i, Function.update (⊥ : ∀ j, L j) i (f i)) = f := funext fun j ↦ by
    rw [iSup_apply]; refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le j (by simp))
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
  exact hf_eq ▸ IsCompactElement.iSup fun i ↦ isCompactElement_update_bot i (h i)

private lemma pi_isCompactlyGenerated {ι : Type*} {L : ι → Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, IsCompactlyGenerated (L i)] :
    IsCompactlyGenerated (∀ i, L i) where
  exists_isLUB f := by
    classical
    let S : Set (∀ j, L j) := {g | ∃ (i : ι) (c : L i), IsCompactElement c ∧ c ≤ f i ∧
      g = Function.update (⊥ : ∀ j, L j) i c}
    refine ⟨S, fun _ ⟨i, c, hc, _, hg⟩ ↦ hg ▸ isCompactElement_update_bot i hc,
      ⟨?_, fun u hu i ↦ ?_⟩⟩
    · rintro _ ⟨i, c, _, hcf, rfl⟩ j
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    · rw [← sSup_compact_le_eq (f i)]; refine sSup_le fun c ⟨hc, hcf⟩ ↦ ?_
      have hmem : Function.update (⊥ : ∀ j, L j) i c ∈ S := ⟨i, c, hc, hcf, rfl⟩
      simpa using hu hmem i

/-- Finite indexed product of compactly generated multiplicative lattices is compactly generated
multiplicative. -/
instance instPiIsCompactlyGeneratedMul {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, Mul (L i)] [∀ i, CompleteLattice (L i)] [∀ i, IsCompactlyGeneratedMul (L i)] :
    IsCompactlyGeneratedMul (∀ i, L i) :=
  (isCompactlyGeneratedMul_iff (∀ i, L i)).mpr ⟨pi_isCompactlyGenerated,
    isCompactElement_pi_iff.mpr fun _ ↦ IsCompactlyGeneratedMul.isCompactElement_top,
    fun _ _ hf hg ↦ isCompactElement_pi_iff.mpr fun i ↦
      IsCompactlyGeneratedMul.isCompactElement_mul
        (isCompactElement_pi_iff.mp hf i) (isCompactElement_pi_iff.mp hg i)⟩

/-- Residuals in an indexed product of quantales are computed coordinatewise. -/
@[simp, grind =] theorem residual_pi {ι : Type*} {L : ι → Type*} [∀ i, Semigroup (L i)]
    [∀ i, CompleteLattice (L i)] [∀ i, IsQuantale (L i)] (a b : ∀ i, L i) :
    residual a b = fun i ↦ residual (a i) (b i) :=
  le_antisymm (fun i ↦ le_residual_iff.mpr (residual_mul_le a b i))
    (le_residual_iff.mpr fun i ↦ residual_mul_le (a i) (b i))

/-- Radicals in a finite indexed product of `V`-lattices are computed coordinatewise. -/
@[simp, grind =] theorem radical_pi {ι : Type*} [Finite ι] {L : ι → Type*} [∀ i, CommMonoid (L i)]
    [∀ i, CompleteLattice (L i)] [∀ i, IsVLattice (L i)] (f : ∀ i, L i) :
    radical f = fun i ↦ radical (f i) := by
  classical
  refine le_antisymm ?_ fun i ↦ ?_
  · rw [radical_def]; refine sSup_le fun c ⟨hc, n, hn, hcf⟩ i ↦ ?_
    rw [radical_def]; exact le_sSup ⟨isCompactElement_pi_iff.mp hc i, n, hn, hcf i⟩
  · change radical (f i) ≤ (radical f) i
    rw [radical_def, radical_def, sSup_apply_eq_sSup_image]
    refine sSup_le fun c ⟨hc, n, hn, hcf⟩ ↦ ?_
    let g : ∀ j, L j := Function.update (⊥ : ∀ j, L j) i c
    have hg_pow : g ^ n ≤ f := fun j ↦ by
      change g j ^ n ≤ f j
      by_cases hji : j = i
      · subst hji; simpa [g] using hcf
      · simp [g, hji, vBot_pow hn]
    have himg : c ∈ (fun y : ∀ j, L j ↦ y i) ''
        {y : ∀ j, L j | IsCompactElement y ∧ ∃ m : ℕ, 0 < m ∧ y ^ m ≤ f} :=
      ⟨g, ⟨isCompactElement_update_bot i hc, n, hn, hg_pow⟩, by simp [g]⟩
    exact le_sSup himg

end MultiplicativeLattice
