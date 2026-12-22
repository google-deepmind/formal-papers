module

public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Double Boolean Algebras: Foundations, Equational Calculus, and Structure

This module develops Wille's theory of *double Boolean algebras* (dBas): algebras
$(D, \sqcup, \sqcap, \neg, \lrcorner, \top, \bot)$ of type $(2, 2, 1, 1, 0, 0)$ satisfying the
23 axioms of Wille (2000), together with their derived quasi-order $\sqsubseteq$, complete
equational calculus (Kwuida 2007; Howlader & Banerjee 2020), canonical Boolean subalgebras
$D_\sqcap$ and $D_\sqcup$ (Vormbrock & Wille 2005), contextual, fully contextual, and pure
classes (Balbiani 2012), largest pure subalgebra $D_p$, homomorphisms and isomorphisms, the
canonical bridge from `BooleanAlgebra`, and concrete finite separation witnesses.

Deliberately, `DoubleBooleanAlgebra` extends only `Min`, `Max`, `Top`, and `Bot`, and the
conversions `DoubleBooleanAlgebra.toPreorder`, `DoubleBooleanAlgebra.toPartialOrder`, and
`BooleanAlgebra.toDoubleBooleanAlgebra` are `@[instance_reducible] def`s rather than global
instances so that `BooleanAlgebra` and `DoubleBooleanAlgebra` coexist without typeclass diamonds.

## Main declarations

- `DoubleBooleanAlgebra`, `DoubleBooleanAlgebra.ext`: Wille's equational typeclass and
  extensionality.
- Derived operations & quasi-order: `bSup`, `bInf`, `infPart`, `supPart`, `dbaLE` (scoped
  notation `⊑`), `dbaLE_refl`, `dbaLE_trans`, `toPreorder`.
- Equational & negation/opposition calculus: `inf_bot`, `sup_bot`, `bot_dbaLE`, `sup_top`,
  `inf_top`, `dbaLE_top`, `dbaLE_of_eq`, `dbaLE_antisymm_iff`, `inf_dbaLE_left`,
  `inf_dbaLE_right`, `dbaLE_sup_left`, `dbaLE_sup_right`, `inf_dbaLE_inf_right`,
  `sup_dbaLE_sup_right`, `inf_dbaLE_inf`, `sup_dbaLE_sup`, `neg_inf_neg_self`,
  `opp_sup_opp_self`, `dbaLE_iff_neg_and_opp`, `neg_neg_eq_inf_self`, `opp_opp_eq_sup_self`,
  `inf_self_idem`, `bSup_inf_self`, `sup_self_idem`, `bInf_sup_self`, `neg_bSup`, `neg_inf`,
  `opp_bInf`, `opp_sup`, `dbaLE_opp_iff`, `neg_dbaLE_iff`, `neg_neg_neg`, `opp_opp_opp`.
- Canonical Boolean subalgebras: `InfSubalgebra`, `SupSubalgebra`, their `BooleanAlgebra`
  instances, `toInfSubalgebra`, `toSupSubalgebra`, `dbaLE_iff_infPart_and_supPart`.
- Kwuida–Howlader–Banerjee identities: `inf_neg_sup`, `neg_sup_eq_inf_neg`,
  `inf_eq_inf_neg_inf_neg`, `sup_inf_neg_eq_sup_inf_self`, `inf_sup_inf_neg`, `sup_opp_inf`,
  `opp_inf_eq_sup_opp`, `sup_eq_sup_opp_sup_opp`, `inf_sup_opp_eq_inf_sup_self`,
  `sup_inf_sup_opp`, `sup_inf_sup_opp_dbaLE`, `inf_self_dbaLE_inf_sup_inf_neg`.
- Structural classes & pure subalgebra: `IsContextual`, `IsFullyContextual`, `IsPure`,
  `IsPure.toIsContextual`, `toPartialOrder`, `subalgebra`, `PureSubalgebra`,
  `PureSubalgebra.subset_of_isPure`, `PureSubalgebra.range_subset_of_isPure`,
  `PureSubalgebra.equivSelf`.
- Homomorphisms, isomorphisms, bridge & witnesses: `DoubleBooleanHom`,
  `DoubleBooleanHom.IsQuasiInjective`, `DoubleBooleanHom.IsQuasiIso`,
  `DoubleBooleanHom.injective_of_isQuasiInjective`, `DoubleBooleanHom.pureSubalgebraIncl`,
  `DoubleBooleanIso`, `DoubleBooleanIso.ofBijective`, `DoubleBooleanIso.toHom_isQuasiIso`,
  `BooleanAlgebra.toDoubleBooleanAlgebra`, `BooleanAlgebra.dbaLE_iff_le`,
  `BooleanAlgebra.isPure_toDoubleBooleanAlgebra`,
  `BooleanAlgebra.isFullyContextual_toDoubleBooleanAlgebra`,
  `exists_nontrivial_boolean_dba`, `exists_nontrivial_fullyContextual_not_pure`,
  `exists_nontrivial_pure_not_fullyContextual`, `exists_nontrivial_not_contextual`.

## References

* Prosenjit Howlader, Mohua Banerjee, *Topological Representation of Double Boolean Algebras*,
  arXiv:2103.11387 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Definition and extensionality -/

/-- A **double Boolean algebra** (Wille 2000) is an algebra
$(D, \sqcup, \sqcap, \neg, \lrcorner, \top, \bot)$ satisfying Wille's 23 equational axioms.
It deliberately extends only `Min`, `Max`, `Top`, and `Bot` so that `BooleanAlgebra` and
`DoubleBooleanAlgebra` can coexist on the same carrier without typeclass diamonds. -/
class DoubleBooleanAlgebra (D : Type*) extends Min D, Max D, Top D, Bot D where
  /-- Wille's negation operation $\neg x$. -/
  neg : D → D
  /-- Wille's opposition operation $\lrcorner x$. -/
  opp : D → D
  /-- Axiom (1a): $(x \sqcap x) \sqcap y = x \sqcap y$. -/
  inf_self_inf : ∀ x y : D, (x ⊓ x) ⊓ y = x ⊓ y
  /-- Axiom (2a): $x \sqcap y = y \sqcap x$. -/
  inf_comm : ∀ x y : D, x ⊓ y = y ⊓ x
  /-- Axiom (3a): $x \sqcap (y \sqcap z) = (x \sqcap y) \sqcap z$. -/
  inf_assoc : ∀ x y z : D, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z
  /-- Axiom (4a): $\neg(x \sqcap x) = \neg x$. -/
  neg_inf_self : ∀ x : D, neg (x ⊓ x) = neg x
  /-- Axiom (5a): $x \sqcap (x \sqcup y) = x \sqcap x$. -/
  inf_sup_self : ∀ x y : D, x ⊓ (x ⊔ y) = x ⊓ x
  /-- Axiom (6a): $x \sqcap (y \vee z) = (x \sqcap y) \vee (x \sqcap z)$. -/
  inf_bSup_distrib : ∀ x y z : D,
    x ⊓ neg (neg y ⊓ neg z) = neg (neg (x ⊓ y) ⊓ neg (x ⊓ z))
  /-- Axiom (7a): $x \sqcap (x \vee y) = x \sqcap x$. -/
  inf_bSup_self : ∀ x y : D, x ⊓ neg (neg x ⊓ neg y) = x ⊓ x
  /-- Axiom (8a): $\neg\neg(x \sqcap y) = x \sqcap y$. -/
  neg_neg_inf : ∀ x y : D, neg (neg (x ⊓ y)) = x ⊓ y
  /-- Axiom (9a): $x \sqcap \neg x = \bot$. -/
  inf_neg_self : ∀ x : D, x ⊓ neg x = ⊥
  /-- Axiom (10a): $\neg \bot = \top \sqcap \top$. -/
  neg_bot : neg (⊥ : D) = ⊤ ⊓ ⊤
  /-- Axiom (11a): $\neg \top = \bot$. -/
  neg_top : neg (⊤ : D) = ⊥
  /-- Axiom (1b): $(x \sqcup x) \sqcup y = x \sqcup y$. -/
  sup_self_sup : ∀ x y : D, (x ⊔ x) ⊔ y = x ⊔ y
  /-- Axiom (2b): $x \sqcup y = y \sqcup x$. -/
  sup_comm : ∀ x y : D, x ⊔ y = y ⊔ x
  /-- Axiom (3b): $x \sqcup (y \sqcup z) = (x \sqcup y) \sqcup z$. -/
  sup_assoc : ∀ x y z : D, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z
  /-- Axiom (4b): $\lrcorner(x \sqcup x) = \lrcorner x$. -/
  opp_sup_self : ∀ x : D, opp (x ⊔ x) = opp x
  /-- Axiom (5b): $x \sqcup (x \sqcap y) = x \sqcup x$. -/
  sup_inf_self : ∀ x y : D, x ⊔ (x ⊓ y) = x ⊔ x
  /-- Axiom (6b): $x \sqcup (y \wedge z) = (x \sqcup y) \wedge (x \sqcup z)$. -/
  sup_bInf_distrib : ∀ x y z : D,
    x ⊔ opp (opp y ⊔ opp z) = opp (opp (x ⊔ y) ⊔ opp (x ⊔ z))
  /-- Axiom (7b): $x \sqcup (x \wedge y) = x \sqcup x$. -/
  sup_bInf_self : ∀ x y : D, x ⊔ opp (opp x ⊔ opp y) = x ⊔ x
  /-- Axiom (8b): $\lrcorner\lrcorner(x \sqcup y) = x \sqcup y$. -/
  opp_opp_sup : ∀ x y : D, opp (opp (x ⊔ y)) = x ⊔ y
  /-- Axiom (9b): $x \sqcup \lrcorner x = \top$. -/
  sup_opp_self : ∀ x : D, x ⊔ opp x = ⊤
  /-- Axiom (10b): $\lrcorner \top = \bot \sqcup \bot$. -/
  opp_top : opp (⊤ : D) = ⊥ ⊔ ⊥
  /-- Axiom (11b): $\lrcorner \bot = \top$. -/
  opp_bot : opp (⊥ : D) = ⊤
  /-- Axiom (12): $(x \sqcap x) \sqcup (x \sqcap x) = (x \sqcup x) \sqcap (x \sqcup x)$. -/
  inf_self_sup_self : ∀ x : D, (x ⊓ x) ⊔ (x ⊓ x) = (x ⊔ x) ⊓ (x ⊔ x)

namespace DoubleBooleanAlgebra

attribute [simp, grind =]
  inf_self_inf neg_inf_self inf_sup_self inf_neg_self neg_bot neg_top
  sup_self_sup opp_sup_self sup_inf_self sup_opp_self opp_top opp_bot

/-- Two `DoubleBooleanAlgebra` structures on the same carrier coincide when all six primitive
operations agree pointwise. -/
@[ext] theorem ext {D : Type*} :
    ∀ {A B : DoubleBooleanAlgebra D},
      (∀ x y : D, @Min.min D A.toMin x y = @Min.min D B.toMin x y) →
      (∀ x y : D, @Max.max D A.toMax x y = @Max.max D B.toMax x y) →
      (∀ x : D, @neg D A x = @neg D B x) →
      (∀ x : D, @opp D A x = @opp D B x) →
      @Top.top D A.toTop = @Top.top D B.toTop →
      @Bot.bot D A.toBot = @Bot.bot D B.toBot → A = B
  | { toMin := ⟨m₁⟩, toMax := ⟨s₁⟩, toTop := ⟨t₁⟩, toBot := ⟨b₁⟩, neg := n₁, opp := o₁, .. },
    { toMin := ⟨m₂⟩, toMax := ⟨s₂⟩, toTop := ⟨t₂⟩, toBot := ⟨b₂⟩, neg := n₂, opp := o₂, .. },
    hm, hs, hn, ho, ht, hb => by
    have h1 : m₁ = m₂ := funext fun x ↦ funext fun y ↦ hm x y
    have h2 : s₁ = s₂ := funext fun x ↦ funext fun y ↦ hs x y
    have h3 : n₁ = n₂ := funext hn
    have h4 : o₁ = o₂ := funext ho
    subst h1 h2 h3 h4 ht hb
    rfl

/-! ### Derived operations, quasi-order, and order duality -/

section Derived

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- The derived Boolean join $x \vee y := \neg(\neg x \sqcap \neg y)$. -/
def bSup (x y : D) : D := neg (neg x ⊓ neg y)
theorem bSup_def (x y : D) : bSup x y = neg (neg x ⊓ neg y) := rfl

/-- The derived Boolean meet $x \wedge y := \lrcorner(\lrcorner x \sqcup \lrcorner y)$. -/
def bInf (x y : D) : D := opp (opp x ⊔ opp y)
theorem bInf_def (x y : D) : bInf x y = opp (opp x ⊔ opp y) := rfl

/-- The meet-projection (infimum part) $x_\sqcap := x \sqcap x$. -/
def infPart (x : D) : D := x ⊓ x
theorem infPart_def (x : D) : infPart x = x ⊓ x := rfl

/-- The join-projection (supremum part) $x_\sqcup := x \sqcup x$. -/
def supPart (x : D) : D := x ⊔ x
theorem supPart_def (x : D) : supPart x = x ⊔ x := rfl

/-- Wille's quasi-order on a double Boolean algebra:
$x \sqsubseteq y \iff x \sqcap y = x \sqcap x \land x \sqcup y = y \sqcup y$. -/
def dbaLE (x y : D) : Prop := x ⊓ y = x ⊓ x ∧ x ⊔ y = y ⊔ y
theorem dbaLE_def (x y : D) : dbaLE x y ↔ x ⊓ y = x ⊓ x ∧ x ⊔ y = y ⊔ y := Iff.rfl

/-- Scoped notation for Wille's quasi-order on a double Boolean algebra. -/
scoped infixl:50 " ⊑ " => DoubleBooleanAlgebra.dbaLE

/-- Commutativity of derived Boolean join: $x \vee y = y \vee x$. -/
theorem bSup_comm (x y : D) : bSup x y = bSup y x := by rw [bSup_def, bSup_def, inf_comm]
/-- Commutativity of derived Boolean meet: $x \wedge y = y \wedge x$. -/
theorem bInf_comm (x y : D) : bInf x y = bInf y x := by rw [bInf_def, bInf_def, sup_comm]
/-- Right self-absorption for meet: $x \sqcap (y \sqcap y) = x \sqcap y$. -/
@[simp, grind =] theorem inf_inf_self (x y : D) : x ⊓ (y ⊓ y) = x ⊓ y := by
  rw [inf_comm, inf_self_inf, inf_comm]
/-- Right self-absorption for join: $x \sqcup (y \sqcup y) = x \sqcup y$. -/
@[simp, grind =] theorem sup_sup_self (x y : D) : x ⊔ (y ⊔ y) = x ⊔ y := by
  rw [sup_comm, sup_self_sup, sup_comm]
/-- Reflexivity of Wille's quasi-order: $x \sqsubseteq x$. -/
@[simp] theorem dbaLE_refl (x : D) : x ⊑ x := ⟨rfl, rfl⟩

/-- Transitivity of Wille's quasi-order:
$x \sqsubseteq y \to y \sqsubseteq z \to x \sqsubseteq z$. -/
theorem dbaLE_trans {x y z : D} (hxy : x ⊑ y) (hyz : y ⊑ z) : x ⊑ z :=
  ⟨calc x ⊓ z = (x ⊓ x) ⊓ z := (inf_self_inf x z).symm
      _ = (x ⊓ y) ⊓ z := by rw [hxy.1]
      _ = x ⊓ (y ⊓ z) := (inf_assoc x y z).symm
      _ = x ⊓ (y ⊓ y) := by rw [hyz.1]
      _ = x ⊓ y := inf_inf_self x y
      _ = x ⊓ x := hxy.1,
   calc x ⊔ z = x ⊔ (z ⊔ z) := (sup_sup_self x z).symm
      _ = x ⊔ (y ⊔ z) := by rw [hyz.2]
      _ = (x ⊔ y) ⊔ z := sup_assoc x y z
      _ = (y ⊔ y) ⊔ z := by rw [hxy.2]
      _ = y ⊔ z := sup_self_sup y z
      _ = z ⊔ z := hyz.2⟩

/-- The canonical `Preorder` induced by Wille's quasi-order `⊑`. Registered as an
`@[instance_reducible] def` (not a global instance) to avoid typeclass diamonds. -/
@[instance_reducible]
def toPreorder : Preorder D where
  le := dbaLE
  le_refl := dbaLE_refl
  le_trans _ _ _ := dbaLE_trans

@[grind =] theorem toPreorder_le_iff (x y : D) :
    @LE.le D toPreorder.toLE x y ↔ x ⊑ y := Iff.rfl

private structure Dual (α : Type*) where
  val : α

@[instance_reducible]
private def dualInst : DoubleBooleanAlgebra (Dual D) where
  min x y := ⟨x.val ⊔ y.val⟩
  max x y := ⟨x.val ⊓ y.val⟩
  top := ⟨⊥⟩
  bot := ⟨⊤⟩
  neg x := ⟨opp x.val⟩
  opp x := ⟨neg x.val⟩
  inf_self_inf x y := congrArg Dual.mk (sup_self_sup x.val y.val)
  inf_comm x y := congrArg Dual.mk (sup_comm x.val y.val)
  inf_assoc x y z := congrArg Dual.mk (sup_assoc x.val y.val z.val)
  neg_inf_self x := congrArg Dual.mk (opp_sup_self x.val)
  inf_sup_self x y := congrArg Dual.mk (sup_inf_self x.val y.val)
  inf_bSup_distrib x y z := congrArg Dual.mk (sup_bInf_distrib x.val y.val z.val)
  inf_bSup_self x y := congrArg Dual.mk (sup_bInf_self x.val y.val)
  neg_neg_inf x y := congrArg Dual.mk (opp_opp_sup x.val y.val)
  inf_neg_self x := congrArg Dual.mk (sup_opp_self x.val)
  neg_bot := congrArg Dual.mk opp_top
  neg_top := congrArg Dual.mk opp_bot
  sup_self_sup x y := congrArg Dual.mk (inf_self_inf x.val y.val)
  sup_comm x y := congrArg Dual.mk (inf_comm x.val y.val)
  sup_assoc x y z := congrArg Dual.mk (inf_assoc x.val y.val z.val)
  opp_sup_self x := congrArg Dual.mk (neg_inf_self x.val)
  sup_inf_self x y := congrArg Dual.mk (inf_sup_self x.val y.val)
  sup_bInf_distrib x y z := congrArg Dual.mk (inf_bSup_distrib x.val y.val z.val)
  sup_bInf_self x y := congrArg Dual.mk (inf_bSup_self x.val y.val)
  opp_opp_sup x y := congrArg Dual.mk (neg_neg_inf x.val y.val)
  sup_opp_self x := congrArg Dual.mk (inf_neg_self x.val)
  opp_top := congrArg Dual.mk neg_bot
  opp_bot := congrArg Dual.mk neg_top
  inf_self_sup_self x := congrArg Dual.mk (inf_self_sup_self x.val).symm

private theorem dual_dbaLE_iff (x y : D) :
    @dbaLE (Dual D) dualInst ⟨x⟩ ⟨y⟩ ↔ y ⊑ x := by
  constructor <;> rintro ⟨h₁, h₂⟩
  · refine ⟨?_, ?_⟩
    · have h := congrArg Dual.val h₂; change x ⊓ y = y ⊓ y at h; rwa [inf_comm] at h
    · have h := congrArg Dual.val h₁; change x ⊔ y = x ⊔ x at h; rwa [sup_comm] at h
  · refine ⟨congrArg Dual.mk ?_, congrArg Dual.mk ?_⟩
    · change x ⊔ y = x ⊔ x; rw [sup_comm, h₂]
    · change x ⊓ y = y ⊓ y; rw [inf_comm, h₁]

/-! ### Equational calculus and negation/opposition laws -/

/-- Double negation equals the infimum part: $\neg\neg x = x \sqcap x$. -/
@[simp, grind =] theorem neg_neg_eq_inf_self (x : D) : neg (neg x) = x ⊓ x := by
  rw [← neg_inf_self x, neg_neg_inf]
/-- Double opposition equals the supremum part: $\lrcorner\lrcorner x = x \sqcup x$. -/
@[simp, grind =] theorem opp_opp_eq_sup_self (x : D) : opp (opp x) = x ⊔ x :=
  congrArg Dual.val (@neg_neg_eq_inf_self (Dual D) dualInst ⟨x⟩)
/-- Triple negation simplifies to single negation: $\neg\neg\neg x = \neg x$. -/
theorem neg_neg_neg (x : D) : neg (neg (neg x)) = neg x :=
  (congrArg neg (neg_neg_eq_inf_self x)).trans (neg_inf_self x)
/-- Triple opposition simplifies to single opposition:
$\lrcorner\lrcorner\lrcorner x = \lrcorner x$. -/
theorem opp_opp_opp (x : D) : opp (opp (opp x)) = opp x :=
  congrArg Dual.val (@neg_neg_neg (Dual D) dualInst ⟨x⟩)
/-- Every negated element lies in $D_\sqcap$: $\neg x \sqcap \neg x = \neg x$. -/
@[simp, grind =] theorem neg_inf_neg_self (x : D) : neg x ⊓ neg x = neg x := by
  have h := neg_neg_eq_inf_self (neg x)
  rwa [neg_neg_neg, eq_comm] at h
/-- Every opposed element lies in $D_\sqcup$: $\lrcorner x \sqcup \lrcorner x = \lrcorner x$. -/
@[simp, grind =] theorem opp_sup_opp_self (x : D) : opp x ⊔ opp x = opp x :=
  congrArg Dual.val (@neg_inf_neg_self (Dual D) dualInst ⟨x⟩)
/-- Every binary meet is meet-idempotent: $(x \sqcap y) \sqcap (x \sqcap y) = x \sqcap y$. -/
@[simp, grind =] theorem inf_idem_inf (x y : D) : (x ⊓ y) ⊓ (x ⊓ y) = x ⊓ y := by
  rw [← neg_neg_inf x y, neg_inf_neg_self]
/-- Every binary join is join-idempotent: $(x \sqcup y) \sqcup (x \sqcup y) = x \sqcup y$. -/
@[simp, grind =] theorem sup_idem_sup (x y : D) : (x ⊔ y) ⊔ (x ⊔ y) = x ⊔ y :=
  congrArg Dual.val (@inf_idem_inf (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Self-meet is meet-idempotent: $(x \sqcap x) \sqcap (x \sqcap x) = x \sqcap x$. -/
theorem inf_self_idem (x : D) : (x ⊓ x) ⊓ (x ⊓ x) = x ⊓ x := inf_idem_inf x x
/-- Self-join is join-idempotent: $(x \sqcup x) \sqcup (x \sqcup x) = x \sqcup x$. -/
theorem sup_self_idem (x : D) : (x ⊔ x) ⊔ (x ⊔ x) = x ⊔ x := sup_idem_sup x x
/-- Every derived Boolean join lies in $D_\sqcap$: $(x \vee y) \sqcap (x \vee y) = x \vee y$. -/
@[simp, grind =] theorem bSup_inf_self (x y : D) : bSup x y ⊓ bSup x y = bSup x y :=
  neg_inf_neg_self (neg x ⊓ neg y)
/-- Every derived Boolean meet lies in $D_\sqcup$:
$(x \wedge y) \sqcup (x \wedge y) = x \wedge y$. -/
@[simp, grind =] theorem bInf_sup_self (x y : D) : bInf x y ⊔ bInf x y = bInf x y :=
  opp_sup_opp_self (opp x ⊔ opp y)
/-- De Morgan law for $\neg$ over $\vee$: $\neg(x \vee y) = \neg x \sqcap \neg y$. -/
@[simp, grind =] theorem neg_bSup (x y : D) : neg (bSup x y) = neg x ⊓ neg y :=
  neg_neg_inf (neg x) (neg y)
/-- De Morgan law for $\neg$ over $\sqcap$: $\neg(x \sqcap y) = \neg x \vee \neg y$. -/
theorem neg_inf (x y : D) : neg (x ⊓ y) = bSup (neg x) (neg y) := by
  rw [bSup_def, neg_neg_eq_inf_self, neg_neg_eq_inf_self, inf_self_inf, inf_inf_self]
/-- De Morgan law for $\lrcorner$ over $\wedge$:
$\lrcorner(x \wedge y) = \lrcorner x \sqcup \lrcorner y$. -/
@[simp, grind =] theorem opp_bInf (x y : D) : opp (bInf x y) = opp x ⊔ opp y :=
  opp_opp_sup (opp x) (opp y)
/-- De Morgan law for $\lrcorner$ over $\sqcup$:
$\lrcorner(x \sqcup y) = \lrcorner x \wedge \lrcorner y$. -/
theorem opp_sup (x y : D) : opp (x ⊔ y) = bInf (opp x) (opp y) :=
  congrArg Dual.val (@neg_inf (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Right absorption by $\bot$ for meet: $x \sqcap \bot = \bot$. -/
@[simp, grind =] theorem inf_bot (x : D) : x ⊓ ⊥ = ⊥ :=
  calc x ⊓ ⊥ = x ⊓ (x ⊓ neg x) := by rw [inf_neg_self]
    _ = (x ⊓ x) ⊓ neg x := inf_assoc x x (neg x)
    _ = x ⊓ neg x := inf_self_inf x (neg x)
    _ = ⊥ := inf_neg_self x
/-- Left absorption by $\bot$ for meet: $\bot \sqcap x = \bot$. -/
@[simp, grind =] theorem bot_inf (x : D) : ⊥ ⊓ x = ⊥ := by rw [inf_comm, inf_bot]
/-- Right join with $\bot$: $x \sqcup \bot = x \sqcup x$. -/
@[simp, grind =] theorem sup_bot (x : D) : x ⊔ ⊥ = x ⊔ x :=
  calc x ⊔ ⊥ = x ⊔ (x ⊓ neg x) := by rw [inf_neg_self]
    _ = x ⊔ x := sup_inf_self x (neg x)
/-- Left join with $\bot$: $\bot \sqcup x = x \sqcup x$. -/
@[simp, grind =] theorem bot_sup (x : D) : ⊥ ⊔ x = x ⊔ x := by rw [sup_comm, sup_bot]
/-- $\bot$ is least under Wille's quasi-order: $\bot \sqsubseteq x$. -/
@[simp] theorem bot_dbaLE (x : D) : ⊥ ⊑ x := ⟨by rw [bot_inf, inf_bot], bot_sup x⟩
/-- Right absorption by $\top$ for join: $x \sqcup \top = \top$. -/
@[simp, grind =] theorem sup_top (x : D) : x ⊔ ⊤ = ⊤ :=
  congrArg Dual.val (@inf_bot (Dual D) dualInst ⟨x⟩)
/-- Left absorption by $\top$ for join: $\top \sqcup x = \top$. -/
@[simp, grind =] theorem top_sup (x : D) : ⊤ ⊔ x = ⊤ := by rw [sup_comm, sup_top]
/-- Right meet with $\top$: $x \sqcap \top = x \sqcap x$. -/
@[simp, grind =] theorem inf_top (x : D) : x ⊓ ⊤ = x ⊓ x :=
  congrArg Dual.val (@sup_bot (Dual D) dualInst ⟨x⟩)
/-- Left meet with $\top$: $\top \sqcap x = x \sqcap x$. -/
@[simp, grind =] theorem top_inf (x : D) : ⊤ ⊓ x = x ⊓ x := by rw [inf_comm, inf_top]
/-- $\top$ is greatest under Wille's quasi-order: $x \sqsubseteq \top$. -/
@[simp] theorem dbaLE_top (x : D) : x ⊑ ⊤ :=
  (dual_dbaLE_iff ⊤ x).mp (@bot_dbaLE (Dual D) dualInst ⟨x⟩)
/-- Equal elements are mutually comparable under `⊑`. -/
theorem dbaLE_of_eq {x y : D} (h : x = y) : x ⊑ y ∧ y ⊑ x := by
  subst h; exact ⟨dbaLE_refl x, dbaLE_refl x⟩

/-- Mutual comparability under `⊑` is equivalent to equality of meet- and join-projections:
$x \sqsubseteq y \land y \sqsubseteq x \iff x \sqcap x = y \sqcap y \land
x \sqcup x = y \sqcup y$. -/
theorem dbaLE_antisymm_iff {x y : D} :
    x ⊑ y ∧ y ⊑ x ↔ x ⊓ x = y ⊓ y ∧ x ⊔ x = y ⊔ y := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨by rw [← h₁, inf_comm, h₃], by rw [← h₄, sup_comm, h₂]⟩
  · rintro ⟨hinf, hsup⟩
    have hxy : x ⊓ y = x ⊓ x := by
      rw [← inf_self_inf x y, ← inf_inf_self (x ⊓ x) y, ← hinf, inf_self_idem]
    have hxys : x ⊔ y = y ⊔ y := by
      rw [← sup_self_sup x y, ← sup_sup_self (x ⊔ x) y, hsup, sup_self_idem]
    exact ⟨⟨hxy, hxys⟩, ⟨by rw [inf_comm, hxy, hinf], by rw [sup_comm, hxys, hsup]⟩⟩

/-- Key meet criterion for `⊑`: $u \sqcap v = u$ implies $u \sqsubseteq v$. -/
theorem dbaLE_of_inf_eq {u v : D} (h : u ⊓ v = u) : u ⊑ v := by
  have huu : u ⊓ u = u :=
    calc u ⊓ u = (u ⊓ v) ⊓ u := by rw [h]
      _ = (v ⊓ u) ⊓ u := by rw [inf_comm u v]
      _ = v ⊓ (u ⊓ u) := (inf_assoc v u u).symm
      _ = v ⊓ u := inf_inf_self v u
      _ = u ⊓ v := inf_comm v u
      _ = u := h
  refine ⟨h.trans huu.symm, ?_⟩
  calc u ⊔ v = v ⊔ u := sup_comm u v
    _ = v ⊔ (u ⊓ v) := by rw [h]
    _ = v ⊔ (v ⊓ u) := by rw [inf_comm u v]
    _ = v ⊔ v := sup_inf_self v u

/-- Key join criterion for `⊑`: $u \sqcup v = v$ implies $u \sqsubseteq v$. -/
theorem dbaLE_of_sup_eq {u v : D} (h : u ⊔ v = v) : u ⊑ v :=
  (dual_dbaLE_iff v u).mp (@dbaLE_of_inf_eq (Dual D) dualInst ⟨v⟩ ⟨u⟩
    (congrArg Dual.mk (by rw [sup_comm, h])))

/-- Left meet bound: $x \sqcap y \sqsubseteq x$. -/
theorem inf_dbaLE_left (x y : D) : x ⊓ y ⊑ x :=
  dbaLE_of_inf_eq <| by rw [inf_comm (x ⊓ y) x, inf_assoc, inf_self_inf]
/-- Right meet bound: $x \sqcap y \sqsubseteq y$. -/
theorem inf_dbaLE_right (x y : D) : x ⊓ y ⊑ y := by rw [inf_comm]; exact inf_dbaLE_left y x
/-- Left join bound: $x \sqsubseteq x \sqcup y$. -/
theorem dbaLE_sup_left (x y : D) : x ⊑ x ⊔ y :=
  (dual_dbaLE_iff (x ⊔ y) x).mp (@inf_dbaLE_left (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Right join bound: $y \sqsubseteq x \sqcup y$. -/
theorem dbaLE_sup_right (x y : D) : y ⊑ x ⊔ y := by rw [sup_comm]; exact dbaLE_sup_left y x

/-- Right monotonicity of meet: $x \sqsubseteq y \to x \sqcap a \sqsubseteq y \sqcap a$. -/
theorem inf_dbaLE_inf_right {x y : D} (hxy : x ⊑ y) (a : D) : x ⊓ a ⊑ y ⊓ a :=
  dbaLE_of_inf_eq <|
    calc (x ⊓ a) ⊓ (y ⊓ a) = ((x ⊓ a) ⊓ y) ⊓ a := inf_assoc (x ⊓ a) y a
      _ = (x ⊓ (a ⊓ y)) ⊓ a := by rw [← inf_assoc x a y]
      _ = (x ⊓ (y ⊓ a)) ⊓ a := by rw [inf_comm a y]
      _ = ((x ⊓ y) ⊓ a) ⊓ a := by rw [inf_assoc x y a]
      _ = ((x ⊓ x) ⊓ a) ⊓ a := by rw [hxy.1]
      _ = (x ⊓ a) ⊓ a := by rw [inf_self_inf]
      _ = x ⊓ (a ⊓ a) := (inf_assoc x a a).symm
      _ = x ⊓ a := inf_inf_self x a

/-- Right monotonicity of join: $x \sqsubseteq y \to x \sqcup a \sqsubseteq y \sqcup a$. -/
theorem sup_dbaLE_sup_right {x y : D} (hxy : x ⊑ y) (a : D) : x ⊔ a ⊑ y ⊔ a :=
  (dual_dbaLE_iff (y ⊔ a) (x ⊔ a)).mp
    (@inf_dbaLE_inf_right (Dual D) dualInst ⟨y⟩ ⟨x⟩ ((dual_dbaLE_iff y x).mpr hxy) ⟨a⟩)

/-- Joint monotonicity of meet. -/
theorem inf_dbaLE_inf {x₁ y₁ x₂ y₂ : D} (h₁ : x₁ ⊑ y₁) (h₂ : x₂ ⊑ y₂) :
    x₁ ⊓ x₂ ⊑ y₁ ⊓ y₂ := by
  refine dbaLE_trans (inf_dbaLE_inf_right h₁ x₂) ?_
  rw [inf_comm y₁ x₂, inf_comm y₁ y₂]; exact inf_dbaLE_inf_right h₂ y₁

/-- Joint monotonicity of join. -/
theorem sup_dbaLE_sup {x₁ y₁ x₂ y₂ : D} (h₁ : x₁ ⊑ y₁) (h₂ : x₂ ⊑ y₂) :
    x₁ ⊔ x₂ ⊑ y₁ ⊔ y₂ := by
  refine dbaLE_trans (sup_dbaLE_sup_right h₁ x₂) ?_
  rw [sup_comm y₁ x₂, sup_comm y₁ y₂]; exact sup_dbaLE_sup_right h₂ y₁

end Derived

/-! ### Canonical Boolean subalgebras $D_\sqcap$ and $D_\sqcup$ -/

/-- The meet-idempotent carrier $D_\sqcap := \{x \in D \mid x \sqcap x = x\}$, which carries a
canonical `BooleanAlgebra` structure under $(\sqcap, \vee, \neg, \bot, \top \sqcap \top)$. -/
def InfSubalgebra (D : Type*) [DoubleBooleanAlgebra D] : Type _ := { x : D // x ⊓ x = x }
/-- The join-idempotent carrier $D_\sqcup := \{x \in D \mid x \sqcup x = x\}$, which carries a
canonical `BooleanAlgebra` structure under $(\wedge, \sqcup, \lrcorner, \bot \sqcup \bot, \top)$. -/
def SupSubalgebra (D : Type*) [DoubleBooleanAlgebra D] : Type _ := { x : D // x ⊔ x = x }

theorem infSubalgebra_def (D : Type*) [DoubleBooleanAlgebra D] :
    InfSubalgebra D = { x : D // x ⊓ x = x } := rfl
theorem supSubalgebra_def (D : Type*) [DoubleBooleanAlgebra D] :
    SupSubalgebra D = { x : D // x ⊔ x = x } := rfl

section Subalgebras

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Projection of $x \in D$ into $D_\sqcap$: $x \mapsto x \sqcap x$. -/
def toInfSubalgebra (x : D) : InfSubalgebra D := ⟨x ⊓ x, inf_self_idem x⟩
theorem toInfSubalgebra_def (x : D) : toInfSubalgebra x = ⟨x ⊓ x, inf_self_idem x⟩ := rfl
@[simp, grind =] theorem toInfSubalgebra_coe (x : D) : (toInfSubalgebra x).val = x ⊓ x := rfl

/-- Projection of $x \in D$ into $D_\sqcup$: $x \mapsto x \sqcup x$. -/
def toSupSubalgebra (x : D) : SupSubalgebra D := ⟨x ⊔ x, sup_self_idem x⟩
theorem toSupSubalgebra_def (x : D) : toSupSubalgebra x = ⟨x ⊔ x, sup_self_idem x⟩ := rfl
@[simp, grind =] theorem toSupSubalgebra_coe (x : D) : (toSupSubalgebra x).val = x ⊔ x := rfl

namespace InfSubalgebra

/-- Extensionality for `InfSubalgebra D`. -/
@[ext] theorem ext {x y : InfSubalgebra D} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The canonical `BooleanAlgebra` structure on $D_\sqcap = \{x \in D \mid x \sqcap x = x\}$
with meet $\sqcap$, join $\vee$, complement $\neg$, bottom $\bot$, and top $\top \sqcap \top$. -/
instance instBooleanAlgebra : BooleanAlgebra (InfSubalgebra D) where
  le x y := x.val ⊑ y.val
  le_refl x := dbaLE_refl x.val
  le_trans _ _ _ := dbaLE_trans
  le_antisymm x y hxy hyx := by
    apply Subtype.ext
    have h := (dbaLE_antisymm_iff.mp ⟨hxy, hyx⟩).1
    rwa [x.property, y.property] at h
  inf x y := ⟨x.val ⊓ y.val, inf_idem_inf x.val y.val⟩
  inf_le_left x y := inf_dbaLE_left x.val y.val
  inf_le_right x y := inf_dbaLE_right x.val y.val
  le_inf x y z hxy hxz := dbaLE_of_inf_eq <| by
    change x.val ⊓ (y.val ⊓ z.val) = x.val
    have h₁ : x.val ⊓ y.val = x.val := hxy.1.trans x.property
    have h₂ : x.val ⊓ z.val = x.val := hxz.1.trans x.property
    rw [inf_assoc, h₁, h₂]
  sup x y := ⟨bSup x.val y.val, bSup_inf_self x.val y.val⟩
  le_sup_left x y := dbaLE_of_inf_eq <| by
    change x.val ⊓ bSup x.val y.val = x.val; rw [bSup_def, inf_bSup_self, x.property]
  le_sup_right x y := dbaLE_of_inf_eq <| by
    change y.val ⊓ bSup x.val y.val = y.val; rw [bSup_comm, bSup_def, inf_bSup_self, y.property]
  sup_le x y z hxz hyz := dbaLE_of_inf_eq <| by
    change bSup x.val y.val ⊓ z.val = bSup x.val y.val
    have h₁ : z.val ⊓ x.val = x.val := by rw [inf_comm, hxz.1, x.property]
    have h₂ : z.val ⊓ y.val = y.val := by rw [inf_comm, hyz.1, y.property]
    rw [inf_comm, bSup_def, inf_bSup_distrib, h₁, h₂]
  le_sup_inf x y z := by
    change bSup x.val y.val ⊓ bSup x.val z.val ⊑ bSup x.val (y.val ⊓ z.val)
    have hdistrib : ∀ a b c : D, a ⊓ bSup b c = bSup (a ⊓ b) (a ⊓ c) := inf_bSup_distrib
    have habs : ∀ a b : D, a ⊓ a = a → bSup a (a ⊓ b) = a := fun a b ha ↦ by
      have h1 : a ⊓ bSup a (a ⊓ b) = a := by rw [bSup_def, inf_bSup_self, ha]
      have h2 : bSup a (a ⊓ b) ⊓ a = bSup a (a ⊓ b) := by
        rw [inf_comm, hdistrib, ha, inf_assoc, inf_self_inf]
      rw [← h2, inf_comm, h1]
    have hxabs : bSup x.val y.val ⊓ x.val = x.val := by
      rw [inf_comm, bSup_def, inf_bSup_self, x.property]
    have heq : bSup x.val y.val ⊓ bSup x.val z.val = bSup x.val (y.val ⊓ z.val) :=
      calc bSup x.val y.val ⊓ bSup x.val z.val
          = bSup (bSup x.val y.val ⊓ x.val) (bSup x.val y.val ⊓ z.val) := hdistrib _ x.val z.val
        _ = bSup x.val (z.val ⊓ bSup x.val y.val) := by
          rw [hxabs, inf_comm (bSup x.val y.val) z.val]
        _ = bSup x.val (bSup (z.val ⊓ x.val) (z.val ⊓ y.val)) := by rw [hdistrib z.val x.val y.val]
        _ = bSup (bSup x.val (x.val ⊓ z.val)) (y.val ⊓ z.val) := by
            simp only [bSup_def, neg_neg_inf, inf_assoc, inf_comm z.val x.val, inf_comm z.val y.val]
        _ = bSup x.val (y.val ⊓ z.val) := by rw [habs x.val z.val x.property]
    rw [heq]; exact dbaLE_refl _
  compl x := ⟨neg x.val, neg_inf_neg_self x.val⟩
  bot := ⟨⊥, inf_bot ⊥⟩
  top := ⟨⊤ ⊓ ⊤, inf_self_idem ⊤⟩
  bot_le x := bot_dbaLE x.val
  le_top x := dbaLE_of_inf_eq <| by
    change x.val ⊓ (⊤ ⊓ ⊤) = x.val
    rw [inf_inf_self, inf_top, x.property]
  inf_compl_le_bot x := by
    change x.val ⊓ neg x.val ⊑ ⊥; rw [inf_neg_self]; exact dbaLE_refl ⊥
  top_le_sup_compl x := by
    change ⊤ ⊓ ⊤ ⊑ bSup x.val (neg x.val)
    rw [bSup_def, inf_neg_self, neg_bot]; exact dbaLE_refl (⊤ ⊓ ⊤)
  sdiff x y := ⟨x.val ⊓ neg y.val, inf_idem_inf x.val (neg y.val)⟩
  himp x y := ⟨bSup y.val (neg x.val), bSup_inf_self y.val (neg x.val)⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

@[simp, grind =] theorem coe_inf (x y : InfSubalgebra D) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp, grind =] theorem coe_sup (x y : InfSubalgebra D) : (x ⊔ y).val = bSup x.val y.val := rfl
@[simp, grind =] theorem coe_compl (x : InfSubalgebra D) : xᶜ.val = neg x.val := rfl
@[simp, grind =] theorem coe_bot : (⊥ : InfSubalgebra D).val = ⊥ := rfl
@[simp, grind =] theorem coe_top : (⊤ : InfSubalgebra D).val = ⊤ ⊓ ⊤ := rfl
@[simp, grind =] theorem le_iff_dbaLE (x y : InfSubalgebra D) : x ≤ y ↔ x.val ⊑ y.val := Iff.rfl

/-- The top element of `InfSubalgebra D` coincides with $\neg\bot$. -/
theorem coe_top_eq_neg_bot : (⊤ : InfSubalgebra D).val = neg ⊥ := neg_bot.symm

end InfSubalgebra

namespace SupSubalgebra

/-- Extensionality for `SupSubalgebra D`. -/
@[ext] theorem ext {x y : SupSubalgebra D} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The canonical `BooleanAlgebra` structure on $D_\sqcup = \{x \in D \mid x \sqcup x = x\}$
with join $\sqcup$, meet $\wedge$, complement $\lrcorner$, bottom $\bot \sqcup \bot$, and
top $\top$. -/
instance instBooleanAlgebra : BooleanAlgebra (SupSubalgebra D) where
  le x y := x.val ⊑ y.val
  le_refl x := dbaLE_refl x.val
  le_trans _ _ _ := dbaLE_trans
  le_antisymm x y hxy hyx := by
    apply Subtype.ext
    have h := (dbaLE_antisymm_iff.mp ⟨hxy, hyx⟩).2
    rwa [x.property, y.property] at h
  sup x y := ⟨x.val ⊔ y.val, sup_idem_sup x.val y.val⟩
  le_sup_left x y := dbaLE_sup_left x.val y.val
  le_sup_right x y := dbaLE_sup_right x.val y.val
  sup_le x y z hxz hyz := dbaLE_of_sup_eq <| by
    change (x.val ⊔ y.val) ⊔ z.val = z.val
    have h₁ : x.val ⊔ z.val = z.val := hxz.2.trans z.property
    have h₂ : y.val ⊔ z.val = z.val := hyz.2.trans z.property
    rw [← sup_assoc, h₂, h₁]
  inf x y := ⟨bInf x.val y.val, bInf_sup_self x.val y.val⟩
  inf_le_left x y := dbaLE_of_sup_eq <| by
    change bInf x.val y.val ⊔ x.val = x.val; rw [sup_comm, bInf_def, sup_bInf_self, x.property]
  inf_le_right x y := dbaLE_of_sup_eq <| by
    change bInf x.val y.val ⊔ y.val =
      y.val; rw [bInf_comm, sup_comm, bInf_def, sup_bInf_self, y.property]
  le_inf x y z hxy hxz := dbaLE_of_sup_eq <| by
    change x.val ⊔ bInf y.val z.val = bInf y.val z.val
    have h₁ : x.val ⊔ y.val = y.val := hxy.2.trans y.property
    have h₂ : x.val ⊔ z.val = z.val := hxz.2.trans z.property
    rw [bInf_def, sup_bInf_distrib, h₁, h₂]
  le_sup_inf x y z := by
    change bInf (x.val ⊔ y.val) (x.val ⊔ z.val) ⊑ x.val ⊔ bInf y.val z.val
    rw [bInf_def, bInf_def, sup_bInf_distrib]; exact dbaLE_refl _
  compl x := ⟨opp x.val, opp_sup_opp_self x.val⟩
  top := ⟨⊤, sup_top ⊤⟩
  bot := ⟨⊥ ⊔ ⊥, sup_self_idem ⊥⟩
  le_top x := dbaLE_top x.val
  bot_le x := dbaLE_of_sup_eq <| by
    change (⊥ ⊔ ⊥) ⊔ x.val = x.val
    rw [sup_self_sup, bot_sup, x.property]
  top_le_sup_compl x := by
    change ⊤ ⊑ x.val ⊔ opp x.val; rw [sup_opp_self]; exact dbaLE_refl ⊤
  inf_compl_le_bot x := by
    change bInf x.val (opp x.val) ⊑ ⊥ ⊔ ⊥
    rw [bInf_def, sup_opp_self, opp_top]; exact dbaLE_refl (⊥ ⊔ ⊥)
  sdiff x y := ⟨bInf x.val (opp y.val), bInf_sup_self x.val (opp y.val)⟩
  himp x y := ⟨y.val ⊔ opp x.val, sup_idem_sup y.val (opp x.val)⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

@[simp, grind =] theorem coe_inf (x y : SupSubalgebra D) : (x ⊓ y).val = bInf x.val y.val := rfl
@[simp, grind =] theorem coe_sup (x y : SupSubalgebra D) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp, grind =] theorem coe_compl (x : SupSubalgebra D) : xᶜ.val = opp x.val := rfl
@[simp, grind =] theorem coe_bot : (⊥ : SupSubalgebra D).val = ⊥ ⊔ ⊥ := rfl
@[simp, grind =] theorem coe_top : (⊤ : SupSubalgebra D).val = ⊤ := rfl
@[simp, grind =] theorem le_iff_dbaLE (x y : SupSubalgebra D) : x ≤ y ↔ x.val ⊑ y.val := Iff.rfl

/-- The bottom element of `SupSubalgebra D` coincides with $\lrcorner\top$. -/
theorem coe_bot_eq_opp_top : (⊥ : SupSubalgebra D).val = opp ⊤ := opp_top.symm

end SupSubalgebra

/-- Characterization of Wille's quasi-order via the Boolean subalgebras $D_\sqcap$ and
$D_\sqcup$: $x \sqsubseteq y \iff x_\sqcap \le_{D_\sqcap} y_\sqcap \land
x_\sqcup \le_{D_\sqcup} y_\sqcup$. -/
theorem dbaLE_iff_infPart_and_supPart (x y : D) :
    x ⊑ y ↔ toInfSubalgebra x ≤ toInfSubalgebra y ∧ toSupSubalgebra x ≤ toSupSubalgebra y := by
  constructor
  · intro h
    refine ⟨(InfSubalgebra.le_iff_dbaLE _ _).mpr (dbaLE_of_inf_eq ?_),
            (SupSubalgebra.le_iff_dbaLE _ _).mpr (dbaLE_of_sup_eq ?_)⟩
    · change (x ⊓ x) ⊓ (y ⊓ y) = x ⊓ x; rw [inf_self_inf, inf_inf_self, h.1]
    · change (x ⊔ x) ⊔ (y ⊔ y) = y ⊔ y; rw [sup_self_sup, sup_sup_self, h.2]
  · rintro ⟨hinf, hsup⟩
    have h₁ : (x ⊓ x) ⊓ (y ⊓ y) = (x ⊓ x) ⊓ (x ⊓ x) :=
      ((InfSubalgebra.le_iff_dbaLE _ _).mp hinf).1
    rw [inf_self_inf, inf_inf_self, inf_self_idem] at h₁
    have h₂ : (x ⊔ x) ⊔ (y ⊔ y) = (y ⊔ y) ⊔ (y ⊔ y) :=
      ((SupSubalgebra.le_iff_dbaLE _ _).mp hsup).2
    rw [sup_self_sup, sup_sup_self, sup_self_idem] at h₂
    exact ⟨h₁, h₂⟩

/-! ### Antitonicity and adjunction laws for $\neg$ and $\lrcorner$ -/

/-- Order characterization via negation and opposition:
$x \sqsubseteq y \iff \neg y \sqsubseteq \neg x \land \lrcorner y \sqsubseteq \lrcorner x$. -/
theorem dbaLE_iff_neg_and_opp (x y : D) : x ⊑ y ↔ neg y ⊑ neg x ∧ opp y ⊑ opp x := by
  rw [dbaLE_iff_infPart_and_supPart]
  have hneg : toInfSubalgebra x ≤ toInfSubalgebra y ↔ neg y ⊑ neg x := by
    rw [← compl_le_compl_iff_le, InfSubalgebra.le_iff_dbaLE]
    simp only [InfSubalgebra.coe_compl, toInfSubalgebra_coe, neg_inf_self]
  have hopp : toSupSubalgebra x ≤ toSupSubalgebra y ↔ opp y ⊑ opp x := by
    rw [← compl_le_compl_iff_le, SupSubalgebra.le_iff_dbaLE]
    simp only [SupSubalgebra.coe_compl, toSupSubalgebra_coe, opp_sup_self]
  rw [hneg, hopp]

/-- Symmetry of opposition in Wille's quasi-order:
$x \sqsubseteq \lrcorner y \iff y \sqsubseteq \lrcorner x$. -/
theorem dbaLE_opp_iff (x y : D) : x ⊑ opp y ↔ y ⊑ opp x := by
  have hiff : ∀ a b : D, a ⊑ opp b ↔ toSupSubalgebra a ≤ (toSupSubalgebra b)ᶜ := fun a b ↦ by
    constructor
    · intro h
      have h' := ((dbaLE_iff_infPart_and_supPart a (opp b)).mp h).2
      rw [SupSubalgebra.le_iff_dbaLE] at h' ⊢
      simpa only [SupSubalgebra.coe_compl, toSupSubalgebra_coe, opp_sup_self,
        opp_sup_opp_self] using h'
    · intro h
      have h' : (a ⊔ a) ⊔ opp b = opp b := by
        have h2 := ((SupSubalgebra.le_iff_dbaLE _ _).mp h).2
        simp only [SupSubalgebra.coe_compl, toSupSubalgebra_coe, opp_sup_self,
          opp_sup_opp_self] at h2
        exact h2
      rw [sup_self_sup] at h'
      exact dbaLE_of_sup_eq h'
  rw [hiff x y, hiff y x, le_compl_iff_le_compl]

/-- Symmetry of negation in Wille's quasi-order:
$\neg x \sqsubseteq y \iff \neg y \sqsubseteq x$. -/
theorem neg_dbaLE_iff (x y : D) : neg x ⊑ y ↔ neg y ⊑ x := by
  rw [← dual_dbaLE_iff y (neg x), ← dual_dbaLE_iff x (neg y)]
  exact @dbaLE_opp_iff (Dual D) dualInst ⟨y⟩ ⟨x⟩

/-! ### Kwuida–Howlader–Banerjee identities -/

/-- Kwuida–Howlader–Banerjee identity (i): $x \sqcap \neg(x \sqcup y) = \bot$. -/
@[simp, grind =] theorem inf_neg_sup (x y : D) : x ⊓ neg (x ⊔ y) = ⊥ :=
  calc x ⊓ neg (x ⊔ y) = (x ⊓ x) ⊓ neg (x ⊔ y) := (inf_self_inf _ _).symm
    _ = (x ⊓ (x ⊔ y)) ⊓ neg (x ⊔ y) := by rw [inf_sup_self]
    _ = x ⊓ ((x ⊔ y) ⊓ neg (x ⊔ y)) := (inf_assoc _ _ _).symm
    _ = x ⊓ ⊥ := by rw [inf_neg_self]
    _ = ⊥ := inf_bot x

/-- Kwuida–Howlader–Banerjee identity (ii): $\neg(x \sqcup y) = \neg(x \sqcup y) \sqcap \neg x$. -/
theorem neg_sup_eq_inf_neg (x y : D) : neg (x ⊔ y) = neg (x ⊔ y) ⊓ neg x := by
  have h := ((dbaLE_iff_neg_and_opp x (x ⊔ y)).mp (dbaLE_sup_left x y)).1.1
  rw [neg_inf_neg_self] at h; exact h.symm

/-- Kwuida–Howlader–Banerjee identity (iii): $x \sqcap y = x \sqcap \neg(x \sqcap \neg y)$. -/
theorem inf_eq_inf_neg_inf_neg (x y : D) : x ⊓ y = x ⊓ neg (x ⊓ neg y) := by
  let a : InfSubalgebra D := toInfSubalgebra x
  let b : InfSubalgebra D := toInfSubalgebra y
  have hB : a ⊓ (a ⊓ bᶜ)ᶜ = a ⊓ b := by
    rw [compl_inf, compl_compl, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
  have hv := congrArg Subtype.val hB
  simp only [a, b, InfSubalgebra.coe_inf, InfSubalgebra.coe_compl, toInfSubalgebra_coe,
    neg_inf_self, inf_self_inf, inf_inf_self] at hv
  exact hv.symm

/-- Kwuida–Howlader–Banerjee identity (iv): $x \sqcup (y \sqcap \neg x) = x \sqcup (y \sqcap y)$. -/
theorem sup_inf_neg_eq_sup_inf_self (x y : D) : x ⊔ (y ⊓ neg x) = x ⊔ (y ⊓ y) := by
  let u : D := x ⊔ (y ⊓ neg x)
  have h1 : u ⊑ x ⊔ (y ⊓ y) := by
    refine sup_dbaLE_sup (dbaLE_refl x) (dbaLE_of_inf_eq ?_)
    rw [inf_comm (y ⊓ neg x), inf_self_inf, inf_assoc, inf_self_inf]
  have hyy_u : y ⊓ y ⊑ u := by
    let a : InfSubalgebra D := toInfSubalgebra x
    let b : InfSubalgebra D := toInfSubalgebra y
    let c : InfSubalgebra D := toInfSubalgebra u
    have hba : b ⊓ a ≤ c := by
      have h' := ((dbaLE_iff_infPart_and_supPart (y ⊓ x) u).mp
        (dbaLE_trans (inf_dbaLE_right y x) (dbaLE_sup_left x (y ⊓ neg x)))).1
      simpa only [a, b, c, InfSubalgebra.le_iff_dbaLE, InfSubalgebra.coe_inf, toInfSubalgebra_coe,
        inf_self_inf, inf_inf_self, inf_idem_inf] using h'
    have hbac : b ⊓ aᶜ ≤ c := by
      have h' := ((dbaLE_iff_infPart_and_supPart (y ⊓ neg x) u).mp
        (dbaLE_sup_right x (y ⊓ neg x))).1
      simpa only [a, b, c, InfSubalgebra.le_iff_dbaLE, InfSubalgebra.coe_inf,
        InfSubalgebra.coe_compl, toInfSubalgebra_coe, neg_inf_self, inf_self_inf,
        inf_idem_inf] using h'
    have hbc : b ≤ c :=
      calc b = b ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := inf_sup_left b a aᶜ
        _ ≤ c := sup_le hba hbac
    have hbc1 : (y ⊓ y) ⊓ (u ⊓ u) = (y ⊓ y) ⊓ (y ⊓ y) :=
      ((InfSubalgebra.le_iff_dbaLE _ _).mp hbc).1
    rw [inf_inf_self, inf_self_idem] at hbc1
    exact dbaLE_of_inf_eq hbc1
  have h2 : x ⊔ (y ⊓ y) ⊑ u := by
    have huu : u ⊔ u = u := sup_idem_sup x (y ⊓ neg x)
    exact dbaLE_of_sup_eq <| by
      rw [← sup_assoc, hyy_u.2.trans huu, (dbaLE_sup_left x (y ⊓ neg x)).2.trans huu]
  have hsym := (dbaLE_antisymm_iff.mp ⟨h1, h2⟩).2
  rwa [sup_idem_sup, sup_idem_sup] at hsym

/-- Kwuida–Howlader–Banerjee identity (v):
$(x \sqcap y) \sqcup (x \sqcap \neg y) = (x \sqcap x) \sqcup (x \sqcap x)$. -/
theorem inf_sup_inf_neg (x y : D) : (x ⊓ y) ⊔ (x ⊓ neg y) = (x ⊓ x) ⊔ (x ⊓ x) := by
  have hneg : x ⊓ neg y = x ⊓ neg (x ⊓ y) := by
    have h := inf_eq_inf_neg_inf_neg x (neg y)
    rwa [neg_neg_eq_inf_self, inf_inf_self] at h
  calc (x ⊓ y) ⊔ (x ⊓ neg y) = (x ⊓ y) ⊔ (x ⊓ neg (x ⊓ y)) := by rw [hneg]
    _ = (x ⊓ y) ⊔ (x ⊓ x) := sup_inf_neg_eq_sup_inf_self (x ⊓ y) x
    _ = (x ⊓ x) ⊔ (x ⊓ y) := sup_comm _ _
    _ = (x ⊓ x) ⊔ ((x ⊓ x) ⊓ y) := by rw [inf_self_inf]
    _ = (x ⊓ x) ⊔ (x ⊓ x) := sup_inf_self (x ⊓ x) y

/-- Kwuida–Howlader–Banerjee identity (vi): $x \sqcup \lrcorner(x \sqcap y) = \top$. -/
@[simp, grind =] theorem sup_opp_inf (x y : D) : x ⊔ opp (x ⊓ y) = ⊤ :=
  congrArg Dual.val (@inf_neg_sup (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Kwuida–Howlader–Banerjee identity (vii):
$\lrcorner(x \sqcap y) = \lrcorner(x \sqcap y) \sqcup \lrcorner x$. -/
theorem opp_inf_eq_sup_opp (x y : D) : opp (x ⊓ y) = opp (x ⊓ y) ⊔ opp x :=
  congrArg Dual.val (@neg_sup_eq_inf_neg (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Kwuida–Howlader–Banerjee identity (viii):
$x \sqcup y = x \sqcup \lrcorner(x \sqcup \lrcorner y)$. -/
theorem sup_eq_sup_opp_sup_opp (x y : D) : x ⊔ y = x ⊔ opp (x ⊔ opp y) :=
  congrArg Dual.val (@inf_eq_inf_neg_inf_neg (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Kwuida–Howlader–Banerjee identity (ix):
$x \sqcap (y \sqcup \lrcorner x) = x \sqcap (y \sqcup y)$. -/
theorem inf_sup_opp_eq_inf_sup_self (x y : D) : x ⊓ (y ⊔ opp x) = x ⊓ (y ⊔ y) :=
  congrArg Dual.val (@sup_inf_neg_eq_sup_inf_self (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Kwuida–Howlader–Banerjee identity (x):
$(x \sqcup y) \sqcap (x \sqcup \lrcorner y) = (x \sqcup x) \sqcap (x \sqcup x)$. -/
theorem sup_inf_sup_opp (x y : D) : (x ⊔ y) ⊓ (x ⊔ opp y) = (x ⊔ x) ⊓ (x ⊔ x) :=
  congrArg Dual.val (@inf_sup_inf_neg (Dual D) dualInst ⟨x⟩ ⟨y⟩)
/-- Kwuida's first axiom derived from Wille's axioms:
$(x \sqcup y) \sqcap (x \sqcup \lrcorner y) \sqsubseteq x \sqcup x$. -/
theorem sup_inf_sup_opp_dbaLE (x y : D) : (x ⊔ y) ⊓ (x ⊔ opp y) ⊑ x ⊔ x := by
  rw [sup_inf_sup_opp]; exact inf_dbaLE_left (x ⊔ x) (x ⊔ x)
/-- Kwuida's second axiom derived from Wille's axioms:
$x \sqcap x \sqsubseteq (x \sqcap y) \sqcup (x \sqcap \neg y)$. -/
theorem inf_self_dbaLE_inf_sup_inf_neg (x y : D) : x ⊓ x ⊑ (x ⊓ y) ⊔ (x ⊓ neg y) := by
  rw [inf_sup_inf_neg]; exact dbaLE_sup_left (x ⊓ x) (x ⊓ x)

end Subalgebras

/-! ### Contextual, fully contextual, and pure double Boolean algebras -/

/-- A double Boolean algebra is **contextual** (also called *regular*) if Wille's quasi-order
`⊑` is antisymmetric, and hence a partial order. -/
class IsContextual (D : Type*) [DoubleBooleanAlgebra D] : Prop where
  /-- Antisymmetry of Wille's quasi-order `⊑`. -/
  le_antisymm : ∀ {x y : D}, x ⊑ y → y ⊑ x → x = y

/-- A double Boolean algebra is **fully contextual** if it is contextual and every compatible pair
$(y, x) \in D_\sqcap \times D_\sqcup$ with $y \sqcup y = x \sqcap x$ arises from a unique
$z \in D$ satisfying $z \sqcap z = y$ and $z \sqcup z = x$. -/
class IsFullyContextual (D : Type*) [DoubleBooleanAlgebra D] : Prop extends IsContextual D where
  /-- Unique realization $z \in D$ for every compatible pair
  $(y, x) \in D_\sqcap \times D_\sqcup$. -/
  exists_unique_of_eq : ∀ {y x : D},
    y ⊓ y = y → x ⊔ x = x → y ⊔ y = x ⊓ x → ∃! z : D, z ⊓ z = y ∧ z ⊔ z = x

/-- A double Boolean algebra is **pure** if every element lies in $D_\sqcap \cup D_\sqcup$, i.e.,
satisfies $x \sqcap x = x$ or $x \sqcup x = x$. -/
class IsPure (D : Type*) [DoubleBooleanAlgebra D] : Prop where
  /-- Every element is meet-idempotent or join-idempotent. -/
  inf_self_or_sup_self : ∀ x : D, x ⊓ x = x ∨ x ⊔ x = x

/-- Balbiani's theorem: every pure double Boolean algebra is contextual. -/
instance (priority := 100) IsPure.toIsContextual {D : Type*} [DoubleBooleanAlgebra D] [IsPure D] :
    IsContextual D where
  le_antisymm {x y} hxy hyx := by
    have ⟨hinf, hsup⟩ := dbaLE_antisymm_iff.mp ⟨hxy, hyx⟩
    rcases IsPure.inf_self_or_sup_self x with hx | hx <;>
      rcases IsPure.inf_self_or_sup_self y with hy | hy
    · exact hx.symm.trans (hinf.trans hy)
    · calc x = x ⊓ x := hx.symm
        _ = (y ⊔ y) ⊓ (y ⊔ y) := by rw [hinf, hy]
        _ = (x ⊓ x) ⊔ (x ⊓ x) := by rw [← inf_self_sup_self y, hinf]
        _ = y := by rw [hx, hsup, hy]
    · calc x = x ⊔ x := hx.symm
        _ = (y ⊓ y) ⊔ (y ⊓ y) := by rw [hsup, hy]
        _ = (x ⊔ x) ⊓ (x ⊔ x) := by rw [inf_self_sup_self y, hsup]
        _ = y := by rw [hx, hinf, hy]
    · exact hx.symm.trans (hsup.trans hy)

/-- The canonical `PartialOrder` on a contextual double Boolean algebra induced by `⊑`.
Registered as an `@[instance_reducible] def` (not a global instance) to avoid typeclass
diamonds. -/
@[instance_reducible]
def toPartialOrder {D : Type*} [DoubleBooleanAlgebra D] [IsContextual D] : PartialOrder D where
  __ := toPreorder
  le_antisymm _ _ := IsContextual.le_antisymm

@[grind =] theorem toPartialOrder_le_iff {D : Type*} [DoubleBooleanAlgebra D] [IsContextual D]
    (x y : D) : @LE.le D toPartialOrder.toLE x y ↔ x ⊑ y := Iff.rfl

/-! ### Subalgebras and the largest pure subalgebra $D_p$ -/

section PureSub

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- The induced `DoubleBooleanAlgebra` structure on any subset $S \subseteq D$ closed under all
six primitive operations. -/
@[instance_reducible]
def subalgebra (S : Set D)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hneg : ∀ x ∈ S, neg x ∈ S) (hopp : ∀ x ∈ S, opp x ∈ S)
    (htop : (⊤ : D) ∈ S) (hbot : (⊥ : D) ∈ S) : DoubleBooleanAlgebra S where
  min x y := ⟨x.val ⊓ y.val, hinf x.val x.property y.val y.property⟩
  max x y := ⟨x.val ⊔ y.val, hsup x.val x.property y.val y.property⟩
  top := ⟨⊤, htop⟩
  bot := ⟨⊥, hbot⟩
  neg x := ⟨neg x.val, hneg x.val x.property⟩
  opp x := ⟨opp x.val, hopp x.val x.property⟩
  inf_self_inf x y := Subtype.ext (inf_self_inf x.val y.val)
  inf_comm x y := Subtype.ext (inf_comm x.val y.val)
  inf_assoc x y z := Subtype.ext (inf_assoc x.val y.val z.val)
  neg_inf_self x := Subtype.ext (neg_inf_self x.val)
  inf_sup_self x y := Subtype.ext (inf_sup_self x.val y.val)
  inf_bSup_distrib x y z := Subtype.ext (inf_bSup_distrib x.val y.val z.val)
  inf_bSup_self x y := Subtype.ext (inf_bSup_self x.val y.val)
  neg_neg_inf x y := Subtype.ext (neg_neg_inf x.val y.val)
  inf_neg_self x := Subtype.ext (inf_neg_self x.val)
  neg_bot := Subtype.ext neg_bot
  neg_top := Subtype.ext neg_top
  sup_self_sup x y := Subtype.ext (sup_self_sup x.val y.val)
  sup_comm x y := Subtype.ext (sup_comm x.val y.val)
  sup_assoc x y z := Subtype.ext (sup_assoc x.val y.val z.val)
  opp_sup_self x := Subtype.ext (opp_sup_self x.val)
  sup_inf_self x y := Subtype.ext (sup_inf_self x.val y.val)
  sup_bInf_distrib x y z := Subtype.ext (sup_bInf_distrib x.val y.val z.val)
  sup_bInf_self x y := Subtype.ext (sup_bInf_self x.val y.val)
  opp_opp_sup x y := Subtype.ext (opp_opp_sup x.val y.val)
  sup_opp_self x := Subtype.ext (sup_opp_self x.val)
  opp_top := Subtype.ext opp_top
  opp_bot := Subtype.ext opp_bot
  inf_self_sup_self x := Subtype.ext (inf_self_sup_self x.val)

end PureSub

/-- The pure subalgebra carrier $D_p := D_\sqcap \cup D_\sqcup =
\{x \in D \mid x \sqcap x = x \lor x \sqcup x = x\}$. -/
def PureSubalgebra (D : Type*) [DoubleBooleanAlgebra D] : Type _ :=
  { x : D // x ⊓ x = x ∨ x ⊔ x = x }

theorem pureSubalgebra_def (D : Type*) [DoubleBooleanAlgebra D] :
    PureSubalgebra D = { x : D // x ⊓ x = x ∨ x ⊔ x = x } := rfl

namespace PureSubalgebra

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Extensionality for `PureSubalgebra D`. -/
@[ext] theorem ext {x y : PureSubalgebra D} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The canonical `DoubleBooleanAlgebra` structure on `PureSubalgebra D`. -/
instance instDoubleBooleanAlgebra : DoubleBooleanAlgebra (PureSubalgebra D) :=
  subalgebra {x : D | x ⊓ x = x ∨ x ⊔ x = x}
    (fun x _ y _ ↦ Or.inl (inf_idem_inf x y)) (fun x _ y _ ↦ Or.inr (sup_idem_sup x y))
    (fun x _ ↦ Or.inl (neg_inf_neg_self x)) (fun x _ ↦ Or.inr (opp_sup_opp_self x))
    (Or.inr (sup_top ⊤)) (Or.inl (inf_bot ⊥))

/-- `PureSubalgebra D` is a pure double Boolean algebra. -/
instance instIsPure : IsPure (PureSubalgebra D) where
  inf_self_or_sup_self x := x.property.imp Subtype.ext Subtype.ext

@[simp, grind =] theorem coe_inf (x y : PureSubalgebra D) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp, grind =] theorem coe_sup (x y : PureSubalgebra D) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp, grind =] theorem coe_neg (x : PureSubalgebra D) : (neg x).val = neg x.val := rfl
@[simp, grind =] theorem coe_opp (x : PureSubalgebra D) : (opp x).val = opp x.val := rfl
@[simp, grind =] theorem coe_top : (⊤ : PureSubalgebra D).val = ⊤ := rfl
@[simp, grind =] theorem coe_bot : (⊥ : PureSubalgebra D).val = ⊥ := rfl

@[simp, grind =] theorem dbaLE_iff (x y : PureSubalgebra D) : x ⊑ y ↔ x.val ⊑ y.val :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩

/-- Maximality of $D_p$: any subset $S \subseteq D$ closed under $\sqcap, \sqcup, \neg, \lrcorner,
\top, \bot$ whose induced subalgebra is pure satisfies $S \subseteq D_p$. -/
theorem subset_of_isPure (S : Set D)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hneg : ∀ x ∈ S, neg x ∈ S) (hopp : ∀ x ∈ S, opp x ∈ S)
    (htop : (⊤ : D) ∈ S) (hbot : (⊥ : D) ∈ S)
    (hpure : @IsPure S (subalgebra S hinf hsup hneg hopp htop hbot)) :
    S ⊆ {x : D | x ⊓ x = x ∨ x ⊔ x = x} := fun x hx ↦
  (@IsPure.inf_self_or_sup_self S (subalgebra S hinf hsup hneg hopp htop hbot) hpure ⟨x, hx⟩).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

end PureSubalgebra

end DoubleBooleanAlgebra

/-! ### Homomorphisms and isomorphisms of double Boolean algebras -/

open scoped DoubleBooleanAlgebra

/-- A **double Boolean algebra homomorphism** is a map preserving all six primitive operations
$\sqcap, \sqcup, \neg, \lrcorner, \top, \bot$. -/
structure DoubleBooleanHom (D M : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M] where
  /-- The underlying function. -/
  toFun : D → M
  /-- Preservation of $\sqcap$. -/
  map_inf' : ∀ x y : D, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of $\sqcup$. -/
  map_sup' : ∀ x y : D, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of $\neg$. -/
  map_neg' : ∀ x : D, toFun (DoubleBooleanAlgebra.neg x) = DoubleBooleanAlgebra.neg (toFun x)
  /-- Preservation of $\lrcorner$. -/
  map_opp' : ∀ x : D, toFun (DoubleBooleanAlgebra.opp x) = DoubleBooleanAlgebra.opp (toFun x)
  /-- Preservation of $\top$. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of $\bot$. -/
  map_bot' : toFun ⊥ = ⊥

namespace DoubleBooleanHom

section Basic

variable {D M N : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra N]

/-- `FunLike` instance coercing `DoubleBooleanHom D M` to `D → M`. -/
instance instFunLike : FunLike (DoubleBooleanHom D M) D M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : DoubleBooleanHom D M) : f.toFun = f := rfl
@[simp, grind =] theorem coe_mk (f : D → M) (hinf hsup hneg hopp htop hbot) (x : D) :
    (⟨f, hinf, hsup, hneg, hopp, htop, hbot⟩ : DoubleBooleanHom D M) x = f x := rfl
/-- Two double Boolean algebra homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : DoubleBooleanHom D M} (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem map_inf (f : DoubleBooleanHom D M) (x y : D) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] theorem map_sup (f : DoubleBooleanHom D M) (x y : D) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] theorem map_neg (f : DoubleBooleanHom D M) (x : D) :
    f (DoubleBooleanAlgebra.neg x) = DoubleBooleanAlgebra.neg (f x) := f.map_neg' x
@[simp, grind =] theorem map_opp (f : DoubleBooleanHom D M) (x : D) :
    f (DoubleBooleanAlgebra.opp x) = DoubleBooleanAlgebra.opp (f x) := f.map_opp' x
@[simp, grind =] theorem map_top (f : DoubleBooleanHom D M) : f ⊤ = ⊤ := f.map_top'
@[simp, grind =] theorem map_bot (f : DoubleBooleanHom D M) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_bSup (f : DoubleBooleanHom D M) (x y : D) :
    f (DoubleBooleanAlgebra.bSup x y) = DoubleBooleanAlgebra.bSup (f x) (f y) := by
  simp only [DoubleBooleanAlgebra.bSup_def, map_neg, map_inf]
@[simp, grind =] theorem map_bInf (f : DoubleBooleanHom D M) (x y : D) :
    f (DoubleBooleanAlgebra.bInf x y) = DoubleBooleanAlgebra.bInf (f x) (f y) := by
  simp only [DoubleBooleanAlgebra.bInf_def, map_opp, map_sup]

/-- Every double Boolean algebra homomorphism preserves Wille's quasi-order `⊑`. -/
theorem map_dbaLE (f : DoubleBooleanHom D M) {x y : D} (h : x ⊑ y) : f x ⊑ f y :=
  ⟨by rw [← map_inf, h.1, map_inf], by rw [← map_sup, h.2, map_sup]⟩

variable (D) in
/-- The identity double Boolean algebra homomorphism. -/
def id : DoubleBooleanHom D D where
  toFun x := x
  map_inf' _ _ := rfl; map_sup' _ _ := rfl; map_neg' _ := rfl; map_opp' _ := rfl
  map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem id_apply (x : D) : id D x = x := rfl

/-- Composition of double Boolean algebra homomorphisms. -/
def comp (g : DoubleBooleanHom M N) (f : DoubleBooleanHom D M) : DoubleBooleanHom D N where
  toFun x := g (f x)
  map_inf' x y := by rw [map_inf, map_inf]
  map_sup' x y := by rw [map_sup, map_sup]
  map_neg' x := by rw [map_neg, map_neg]
  map_opp' x := by rw [map_opp, map_opp]
  map_top' := by rw [map_top, map_top]
  map_bot' := by rw [map_bot, map_bot]

@[simp, grind =] theorem comp_apply (g : DoubleBooleanHom M N) (f : DoubleBooleanHom D M) (x : D) :
    (g.comp f) x = g (f x) := rfl

/-- A double Boolean algebra homomorphism is **quasi-injective** if it reflects (and hence
preserves and reflects) Wille's quasi-order `⊑`: $x \sqsubseteq y \iff f(x) \sqsubseteq f(y)$. -/
def IsQuasiInjective (f : DoubleBooleanHom D M) : Prop := ∀ x y : D, x ⊑ y ↔ f x ⊑ f y
theorem isQuasiInjective_iff (f : DoubleBooleanHom D M) :
    f.IsQuasiInjective ↔ ∀ x y : D, x ⊑ y ↔ f x ⊑ f y := Iff.rfl

/-- A double Boolean algebra homomorphism is a **quasi-isomorphism** if it is both
quasi-injective and surjective. -/
def IsQuasiIso (f : DoubleBooleanHom D M) : Prop :=
  f.IsQuasiInjective ∧ Function.Surjective f
theorem isQuasiIso_iff (f : DoubleBooleanHom D M) :
    f.IsQuasiIso ↔ f.IsQuasiInjective ∧ Function.Surjective f := Iff.rfl

/-- On a contextual double Boolean algebra, every quasi-injective homomorphism is injective. -/
theorem injective_of_isQuasiInjective [DoubleBooleanAlgebra.IsContextual D]
    {f : DoubleBooleanHom D M} (hf : f.IsQuasiInjective) : Function.Injective f := by
  intro x y hxy
  exact DoubleBooleanAlgebra.IsContextual.le_antisymm
    ((hf x y).mpr (by rw [hxy]; exact DoubleBooleanAlgebra.dbaLE_refl _))
    ((hf y x).mpr (by rw [hxy]; exact DoubleBooleanAlgebra.dbaLE_refl _))

/-- The canonical inclusion homomorphism `PureSubalgebra D → D`. -/
def pureSubalgebraIncl : DoubleBooleanHom (DoubleBooleanAlgebra.PureSubalgebra D) D where
  toFun := Subtype.val
  map_inf' _ _ := rfl; map_sup' _ _ := rfl; map_neg' _ := rfl; map_opp' _ := rfl
  map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem pureSubalgebraIncl_apply
    (x : DoubleBooleanAlgebra.PureSubalgebra D) : pureSubalgebraIncl x = x.val := rfl

end Basic

end DoubleBooleanHom

/-- A **double Boolean algebra isomorphism** is a bijective double Boolean algebra homomorphism. -/
structure DoubleBooleanIso (D M : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    extends D ≃ M where
  /-- Preservation of $\sqcap$. -/
  map_inf' : ∀ x y : D, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of $\sqcup$. -/
  map_sup' : ∀ x y : D, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of $\neg$. -/
  map_neg' : ∀ x : D, toFun (DoubleBooleanAlgebra.neg x) = DoubleBooleanAlgebra.neg (toFun x)
  /-- Preservation of $\lrcorner$. -/
  map_opp' : ∀ x : D, toFun (DoubleBooleanAlgebra.opp x) = DoubleBooleanAlgebra.opp (toFun x)
  /-- Preservation of $\top$. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of $\bot$. -/
  map_bot' : toFun ⊥ = ⊥

namespace DoubleBooleanIso

section Basic

variable {D M N : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra N]

/-- `EquivLike` instance on `DoubleBooleanIso D M`. -/
instance instEquivLike : EquivLike (DoubleBooleanIso D M) D M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := by
    rintro ⟨⟨f₁, g₁, _, _⟩, _, _, _, _, _, _⟩ ⟨⟨f₂, g₂, _, _⟩, _, _, _, _, _, _⟩ h₁ h₂
    congr

@[simp, grind =] theorem toEquiv_apply (e : DoubleBooleanIso D M) (x : D) :
    e.toEquiv x = e x := rfl
/-- Two double Boolean algebra isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : DoubleBooleanIso D M} (h : ∀ x : D, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_inf (e : DoubleBooleanIso D M) (x y : D) :
    e (x ⊓ y) = e x ⊓ e y := e.map_inf' x y
@[simp, grind =] theorem map_sup (e : DoubleBooleanIso D M) (x y : D) :
    e (x ⊔ y) = e x ⊔ e y := e.map_sup' x y
@[simp, grind =] theorem map_neg (e : DoubleBooleanIso D M) (x : D) :
    e (DoubleBooleanAlgebra.neg x) = DoubleBooleanAlgebra.neg (e x) := e.map_neg' x
@[simp, grind =] theorem map_opp (e : DoubleBooleanIso D M) (x : D) :
    e (DoubleBooleanAlgebra.opp x) = DoubleBooleanAlgebra.opp (e x) := e.map_opp' x
@[simp, grind =] theorem map_top (e : DoubleBooleanIso D M) : e ⊤ = ⊤ := e.map_top'
@[simp, grind =] theorem map_bot (e : DoubleBooleanIso D M) : e ⊥ = ⊥ := e.map_bot'

/-- Underlying `DoubleBooleanHom` of a `DoubleBooleanIso`. -/
def toHom (e : DoubleBooleanIso D M) : DoubleBooleanHom D M where
  toFun := e
  map_inf' := e.map_inf'; map_sup' := e.map_sup'; map_neg' := e.map_neg'
  map_opp' := e.map_opp'; map_top' := e.map_top'; map_bot' := e.map_bot'

@[simp, grind =] theorem toHom_apply (e : DoubleBooleanIso D M) (x : D) : e.toHom x = e x := rfl

variable (D) in
/-- The identity double Boolean algebra isomorphism. -/
def refl : DoubleBooleanIso D D where
  __ := Equiv.refl D
  map_inf' _ _ := rfl; map_sup' _ _ := rfl; map_neg' _ := rfl; map_opp' _ := rfl
  map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem refl_apply (x : D) : refl D x = x := rfl

/-- The inverse of a double Boolean algebra isomorphism. -/
def symm (e : DoubleBooleanIso D M) : DoubleBooleanIso M D where
  __ := e.toEquiv.symm
  map_inf' x y := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (x ⊓ y)) = e (e.invFun x ⊓ e.invFun y)
    rw [map_inf, hr, hr, hr]
  map_sup' x y := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (x ⊔ y)) = e (e.invFun x ⊔ e.invFun y)
    rw [map_sup, hr, hr, hr]
  map_neg' x := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (DoubleBooleanAlgebra.neg x)) = e (DoubleBooleanAlgebra.neg (e.invFun x))
    rw [map_neg, hr, hr]
  map_opp' x := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (DoubleBooleanAlgebra.opp x)) = e (DoubleBooleanAlgebra.opp (e.invFun x))
    rw [map_opp, hr, hr]
  map_top' := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun ⊤) = e ⊤; rw [map_top, hr]
  map_bot' := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun ⊥) = e ⊥; rw [map_bot, hr]

@[simp, grind =] theorem symm_apply_apply (e : DoubleBooleanIso D M) (x : D) :
    DoubleBooleanIso.symm e (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : DoubleBooleanIso D M) (y : M) :
    e (DoubleBooleanIso.symm e y) = y := e.right_inv y
@[simp, grind =] theorem symm_symm (e : DoubleBooleanIso D M) :
    DoubleBooleanIso.symm (DoubleBooleanIso.symm e) = e := rfl

/-- Composition of double Boolean algebra isomorphisms. -/
def trans (e₁ : DoubleBooleanIso D M) (e₂ : DoubleBooleanIso M N) : DoubleBooleanIso D N where
  __ := e₁.toEquiv.trans e₂.toEquiv
  map_inf' x y := by change e₂ (e₁ (x ⊓ y)) = e₂ (e₁ x) ⊓ e₂ (e₁ y); rw [map_inf, map_inf]
  map_sup' x y := by change e₂ (e₁ (x ⊔ y)) = e₂ (e₁ x) ⊔ e₂ (e₁ y); rw [map_sup, map_sup]
  map_neg' x := by
    change e₂ (e₁ (DoubleBooleanAlgebra.neg x)) = DoubleBooleanAlgebra.neg (e₂ (e₁ x))
    rw [map_neg, map_neg]
  map_opp' x := by
    change e₂ (e₁ (DoubleBooleanAlgebra.opp x)) = DoubleBooleanAlgebra.opp (e₂ (e₁ x))
    rw [map_opp, map_opp]
  map_top' := by change e₂ (e₁ ⊤) = ⊤; rw [map_top, map_top]
  map_bot' := by change e₂ (e₁ ⊥) = ⊥; rw [map_bot, map_bot]

@[simp, grind =] theorem trans_apply (e₁ : DoubleBooleanIso D M) (e₂ : DoubleBooleanIso M N)
    (x : D) : (DoubleBooleanIso.trans e₁ e₂) x = e₂ (e₁ x) := rfl

/-- Construct a `DoubleBooleanIso` from a bijective `DoubleBooleanHom`. -/
noncomputable def ofBijective (f : DoubleBooleanHom D M) (hf : Function.Bijective f) :
    DoubleBooleanIso D M where
  __ := Equiv.ofBijective f hf
  map_inf' := f.map_inf; map_sup' := f.map_sup; map_neg' := f.map_neg
  map_opp' := f.map_opp; map_top' := f.map_top; map_bot' := f.map_bot

@[simp, grind =] theorem ofBijective_apply (f : DoubleBooleanHom D M) (hf : Function.Bijective f)
    (x : D) : ofBijective f hf x = f x := rfl

@[simp, grind =] theorem map_dbaLE_iff (e : DoubleBooleanIso D M) (x y : D) :
    e x ⊑ e y ↔ x ⊑ y :=
  ⟨fun h ↦ by
    have h' := (DoubleBooleanIso.symm e).toHom.map_dbaLE h
    simpa only [toHom_apply, symm_apply_apply] using h',
   fun h ↦ e.toHom.map_dbaLE h⟩

/-- Every double Boolean algebra isomorphism induces a quasi-isomorphism. -/
theorem toHom_isQuasiIso (e : DoubleBooleanIso D M) : e.toHom.IsQuasiIso :=
  ⟨fun x y ↦ (e.map_dbaLE_iff x y).symm, EquivLike.surjective e⟩

end Basic

end DoubleBooleanIso

namespace DoubleBooleanAlgebra.PureSubalgebra

/-- The range of any homomorphism from a pure double Boolean algebra into `D` lies in $D_p$. -/
theorem range_subset_of_isPure {M D : Type*} [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra D]
    [IsPure M] (f : DoubleBooleanHom M D) :
    Set.range f ⊆ {x : D | x ⊓ x = x ∨ x ⊔ x = x} := by
  rintro _ ⟨m, rfl⟩
  rcases IsPure.inf_self_or_sup_self m with hm | hm
  · exact Or.inl (by rw [← f.map_inf, hm])
  · exact Or.inr (by rw [← f.map_sup, hm])

/-- When `D` is pure, `PureSubalgebra D` is canonically isomorphic to `D`. -/
def equivSelf {D : Type*} [DoubleBooleanAlgebra D] [IsPure D] :
    DoubleBooleanIso (PureSubalgebra D) D where
  toFun := Subtype.val
  invFun x := ⟨x, IsPure.inf_self_or_sup_self x⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_inf' _ _ := rfl; map_sup' _ _ := rfl; map_neg' _ := rfl; map_opp' _ := rfl
  map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem equivSelf_apply {D : Type*} [DoubleBooleanAlgebra D] [IsPure D]
    (x : PureSubalgebra D) : equivSelf x = x.val := rfl
@[simp, grind =] theorem equivSelf_symm_apply {D : Type*} [DoubleBooleanAlgebra D] [IsPure D]
    (x : D) : DoubleBooleanIso.symm equivSelf x = ⟨x, IsPure.inf_self_or_sup_self x⟩ := rfl

end DoubleBooleanAlgebra.PureSubalgebra

end Order

/-! ### Bridge from `BooleanAlgebra` -/

namespace BooleanAlgebra

open Order

section Bridge

variable {B : Type*} [BooleanAlgebra B]

/-- Every `BooleanAlgebra` induces a `DoubleBooleanAlgebra` sharing its `Min`, `Max`, `Top`, and
`Bot` definitionally, with both `neg` and `opp` equal to `compl`. Registered as an
`@[instance_reducible] def` (not a global instance) to avoid typeclass diamonds. -/
@[instance_reducible]
def toDoubleBooleanAlgebra : DoubleBooleanAlgebra B where
  __ := (inferInstance : Min B)
  __ := (inferInstance : Max B)
  __ := (inferInstance : Top B)
  __ := (inferInstance : Bot B)
  neg := compl
  opp := compl
  inf_self_inf x y := by rw [inf_idem]
  inf_comm := inf_comm
  inf_assoc x y z := (inf_assoc x y z).symm
  neg_inf_self x := by rw [inf_idem]
  inf_sup_self x y := by rw [inf_idem, inf_sup_self]
  inf_bSup_distrib x y z := by rw [compl_inf, compl_compl, compl_compl, inf_sup_left,
    compl_inf, compl_compl, compl_compl]
  inf_bSup_self x y := by rw [compl_inf, compl_compl, compl_compl, inf_idem, inf_sup_self]
  neg_neg_inf x y := compl_compl (x ⊓ y)
  inf_neg_self x := inf_compl_eq_bot
  neg_bot := by rw [compl_bot, inf_idem]
  neg_top := compl_top
  sup_self_sup x y := by rw [sup_idem]
  sup_comm := sup_comm
  sup_assoc x y z := (sup_assoc x y z).symm
  opp_sup_self x := by rw [sup_idem]
  sup_inf_self x y := by rw [sup_idem, sup_inf_self]
  sup_bInf_distrib x y z := by rw [compl_sup, compl_compl, compl_compl, sup_inf_left,
    compl_sup, compl_compl, compl_compl]
  sup_bInf_self x y := by rw [compl_sup, compl_compl, compl_compl, sup_idem, sup_inf_self]
  opp_opp_sup x y := compl_compl (x ⊔ y)
  sup_opp_self x := sup_compl_eq_top
  opp_top := by rw [compl_top, sup_idem]
  opp_bot := compl_bot
  inf_self_sup_self x := by rw [inf_idem, sup_idem, inf_idem]

@[simp, grind =] theorem toDoubleBooleanAlgebra_neg (x : B) :
    @DoubleBooleanAlgebra.neg B toDoubleBooleanAlgebra x = xᶜ := rfl
@[simp, grind =] theorem toDoubleBooleanAlgebra_opp (x : B) :
    @DoubleBooleanAlgebra.opp B toDoubleBooleanAlgebra x = xᶜ := rfl

/-- On `BooleanAlgebra.toDoubleBooleanAlgebra`, Wille's quasi-order coincides with the Boolean
algebra partial order $\le$. -/
theorem dbaLE_iff_le (x y : B) :
    @DoubleBooleanAlgebra.dbaLE B toDoubleBooleanAlgebra x y ↔ x ≤ y := by
  change x ⊓ y = x ⊓ x ∧ x ⊔ y = y ⊔ y ↔ x ≤ y
  rw [inf_idem, sup_idem, inf_eq_left, sup_eq_right, and_self]

/-- Every `BooleanAlgebra` viewed as a `DoubleBooleanAlgebra` is pure. -/
theorem isPure_toDoubleBooleanAlgebra :
    @DoubleBooleanAlgebra.IsPure B toDoubleBooleanAlgebra :=
  let _ : DoubleBooleanAlgebra B := toDoubleBooleanAlgebra
  ⟨fun x ↦ Or.inl (inf_idem x)⟩

/-- Every `BooleanAlgebra` viewed as a `DoubleBooleanAlgebra` is fully contextual. -/
theorem isFullyContextual_toDoubleBooleanAlgebra :
    @DoubleBooleanAlgebra.IsFullyContextual B toDoubleBooleanAlgebra :=
  let _ : DoubleBooleanAlgebra B := toDoubleBooleanAlgebra
  { toIsContextual := @DoubleBooleanAlgebra.IsPure.toIsContextual B toDoubleBooleanAlgebra
      isPure_toDoubleBooleanAlgebra
    exists_unique_of_eq := fun {y x} _ _ hyx ↦ by
      change y ⊔ y = x ⊓ x at hyx
      rw [sup_idem, inf_idem] at hyx
      exact ⟨y, ⟨inf_idem y, (sup_idem y).trans hyx⟩, fun z hz ↦ (inf_idem z).symm.trans hz.1⟩ }

end Bridge

end BooleanAlgebra

/-! ### Concrete finite separation witnesses -/

namespace Order.DoubleBooleanAlgebra

/-- Nontrivial Boolean witness: `Bool` carries a pure, fully contextual double Boolean algebra
structure via `BooleanAlgebra.toDoubleBooleanAlgebra`. -/
theorem exists_nontrivial_boolean_dba :
    ∃ D : DoubleBooleanAlgebra Bool,
      Nontrivial Bool ∧ @IsPure Bool D ∧ @IsFullyContextual Bool D :=
  ⟨BooleanAlgebra.toDoubleBooleanAlgebra, inferInstance,
    BooleanAlgebra.isPure_toDoubleBooleanAlgebra,
    BooleanAlgebra.isFullyContextual_toDoubleBooleanAlgebra⟩

@[instance_reducible]
private def prodBoolDBA : DoubleBooleanAlgebra (Bool × Bool) where
  min x y := (x.1 && y.1, true)
  max x y := (true, x.2 && y.2)
  top := (true, false)
  bot := (false, true)
  neg x := (!x.1, true)
  opp x := (true, !x.2)
  inf_self_inf x y := by cases x; cases y; simp
  inf_comm x y := by cases x; cases y; simp [Bool.and_comm]
  inf_assoc x y z := by cases x; cases y; cases z; simp [Bool.and_assoc]
  neg_inf_self x := by cases x; simp
  inf_sup_self x y := by cases x; cases y; simp
  inf_bSup_distrib x y z := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      rcases z with ⟨_ | _, _ | _⟩ <;> rfl
  inf_bSup_self x y := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl
  neg_neg_inf x y := by cases x; cases y; simp
  inf_neg_self x := by cases x; simp
  neg_bot := rfl; neg_top := rfl
  sup_self_sup x y := by cases x; cases y; simp
  sup_comm x y := by cases x; cases y; simp [Bool.and_comm]
  sup_assoc x y z := by cases x; cases y; cases z; simp [Bool.and_assoc]
  opp_sup_self x := by cases x; simp
  sup_inf_self x y := by cases x; cases y; simp
  sup_bInf_distrib x y z := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      rcases z with ⟨_ | _, _ | _⟩ <;> rfl
  sup_bInf_self x y := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl
  opp_opp_sup x y := by cases x; cases y; simp
  sup_opp_self x := by cases x; simp
  opp_top := rfl; opp_bot := rfl
  inf_self_sup_self x := by cases x; simp

private theorem prodBoolDBA_isFullyContextual :
    @IsFullyContextual (Bool × Bool) prodBoolDBA := by
  let _ : DoubleBooleanAlgebra (Bool × Bool) := prodBoolDBA
  refine
    { le_antisymm := fun {x y} hxy hyx ↦ ?_
      exists_unique_of_eq := fun {y x} hy hx _ ↦ ?_ }
  · have h := dbaLE_antisymm_iff.mp ⟨hxy, hyx⟩
    have h1 : (x.1 && x.1) = (y.1 && y.1) := congrArg Prod.fst h.1
    have h2 : (x.2 && x.2) = (y.2 && y.2) := congrArg Prod.snd h.2
    rw [Bool.and_self, Bool.and_self] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(y.1, x.2), ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
    · change (y.1 && y.1, true) = y
      have h2 : true = y.2 := congrArg Prod.snd hy
      exact Prod.ext (Bool.and_self y.1) h2
    · change (true, x.2 && x.2) = x
      have h1 : true = x.1 := congrArg Prod.fst hx
      exact Prod.ext h1 (Bool.and_self x.2)
    · have h1 : (z.1 && z.1) = y.1 := congrArg Prod.fst hz.1
      have h2 : (z.2 && z.2) = x.2 := congrArg Prod.snd hz.2
      rw [Bool.and_self] at h1 h2
      exact Prod.ext h1 h2

/-- Nontrivial non-pure fully contextual witness: `Bool × Bool` carries a 4-element fully
contextual double Boolean algebra with $\top \ne \bot$ that is not pure (the element
`(false, false)` is neither meet- nor join-idempotent). -/
theorem exists_nontrivial_fullyContextual_not_pure :
    ∃ D : DoubleBooleanAlgebra (Bool × Bool),
      Nontrivial (Bool × Bool) ∧
      @Top.top _ D.toTop ≠ @Bot.bot _ D.toBot ∧
      @IsFullyContextual (Bool × Bool) D ∧
      ¬ @IsPure (Bool × Bool) D := by
  refine ⟨prodBoolDBA, ⟨⟨(true, false), (false, true), by decide⟩⟩, by decide,
    prodBoolDBA_isFullyContextual, fun hp ↦ ?_⟩
  have h := @IsPure.inf_self_or_sup_self (Bool × Bool) prodBoolDBA hp (false, false)
  change (false, true) = (false, false) ∨ (true, false) = (false, false) at h
  rcases h with h | h <;> cases h

/-- Nontrivial non-Boolean pure witness: the 3-element pure subalgebra of the 4-element
double Boolean algebra on `Bool × Bool` is pure (hence contextual) with $\top \ne \bot$ and
$\top \sqcap \top \ne \top$, yet not fully contextual. -/
theorem exists_nontrivial_pure_not_fullyContextual :
    ∃ (α : Type) (D : DoubleBooleanAlgebra α),
      Nontrivial α ∧
      @Top.top α D.toTop ≠ @Bot.bot α D.toBot ∧
      @Min.min α D.toMin (@Top.top α D.toTop) (@Top.top α D.toTop) ≠ @Top.top α D.toTop ∧
      @IsPure α D ∧
      ¬ @IsFullyContextual α D := by
  let _ : DoubleBooleanAlgebra (Bool × Bool) := prodBoolDBA
  have htb : (⊤ : PureSubalgebra (Bool × Bool)) ≠ ⊥ := fun h ↦ by
    have hv := congrArg Subtype.val h; exact Bool.noConfusion (congrArg Prod.fst hv)
  have htt : (⊤ : PureSubalgebra (Bool × Bool)) ⊓ ⊤ ≠ ⊤ := fun h ↦ by
    have hv := congrArg Subtype.val h; exact Bool.noConfusion (congrArg Prod.snd hv)
  refine ⟨PureSubalgebra (Bool × Bool), inferInstance, ⟨⟨⊤, ⊥, htb⟩⟩, htb, htt,
    inferInstance, fun hfc ↦ ?_⟩
  have hy : (⊥ : PureSubalgebra (Bool × Bool)) ⊓ ⊥ = ⊥ := Subtype.ext rfl
  have hx : (⊤ : PureSubalgebra (Bool × Bool)) ⊔ ⊤ = ⊤ := Subtype.ext rfl
  have hyx : (⊥ : PureSubalgebra (Bool × Bool)) ⊔ ⊥ = ⊤ ⊓ ⊤ := Subtype.ext rfl
  rcases @IsFullyContextual.exists_unique_of_eq _ _ hfc ⊥ ⊤ hy hx hyx with
    ⟨⟨⟨a, b⟩, hz⟩, ⟨hz1, hz2⟩, _⟩
  have h1 : a = false := by
    have hv : (a && a, true) = (false, true) := congrArg Subtype.val hz1
    simpa using congrArg Prod.fst hv
  have h2 : b = false := by
    have hv : (true, b && b) = (true, false) := congrArg Subtype.val hz2
    simpa using congrArg Prod.snd hv
  subst h1 h2
  change (false, true) = (false, false) ∨ (true, false) = (false, false) at hz
  rcases hz with hz | hz <;> cases hz

private def optProj : Option Bool → Bool
  | none => false
  | some b => b

@[instance_reducible]
private def optionBoolDBA : DoubleBooleanAlgebra (Option Bool) where
  min x y := some (optProj x && optProj y)
  max x y := some (optProj x || optProj y)
  top := some true
  bot := some false
  neg x := some (!optProj x)
  opp x := some (!optProj x)
  inf_self_inf x y := by cases x <;> cases y <;> simp [optProj]
  inf_comm x y := by cases x <;> cases y <;> simp [optProj, Bool.and_comm]
  inf_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [optProj, Bool.and_assoc]
  neg_inf_self x := by cases x <;> simp [optProj]
  inf_sup_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  inf_bSup_distrib x y z := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
      rcases z with _ | (_ | _) <;> rfl
  inf_bSup_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  neg_neg_inf x y := by cases x <;> cases y <;> simp [optProj]
  inf_neg_self x := by cases x <;> simp [optProj]
  neg_bot := rfl; neg_top := rfl
  sup_self_sup x y := by cases x <;> cases y <;> simp [optProj]
  sup_comm x y := by cases x <;> cases y <;> simp [optProj, Bool.or_comm]
  sup_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [optProj, Bool.or_assoc]
  opp_sup_self x := by cases x <;> simp [optProj]
  sup_inf_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  sup_bInf_distrib x y z := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
      rcases z with _ | (_ | _) <;> rfl
  sup_bInf_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  opp_opp_sup x y := by cases x <;> cases y <;> simp [optProj]
  sup_opp_self x := by cases x <;> simp [optProj]
  opp_top := rfl; opp_bot := rfl
  inf_self_sup_self x := by cases x <;> simp [optProj]

/-- Nontrivial non-contextual witness: `Option Bool` carries a 3-element double Boolean algebra
with $\top \ne \bot$ in which `none` and `some false` are mutually comparable under `⊑` yet
distinct, showing that `DoubleBooleanAlgebra` does not imply `IsContextual`. -/
theorem exists_nontrivial_not_contextual :
    ∃ D : DoubleBooleanAlgebra (Option Bool),
      Nontrivial (Option Bool) ∧
      @Top.top _ D.toTop ≠ @Bot.bot _ D.toBot ∧
      ¬ @IsContextual (Option Bool) D := by
  refine ⟨optionBoolDBA, ⟨⟨none, some false, by decide⟩⟩, by decide, fun hc ↦ ?_⟩
  have h1 : @dbaLE (Option Bool) optionBoolDBA none (some false) := ⟨rfl, rfl⟩
  have h2 : @dbaLE (Option Bool) optionBoolDBA (some false) none := ⟨rfl, rfl⟩
  have h := @IsContextual.le_antisymm (Option Bool) optionBoolDBA hc _ _ h1 h2
  cases h

end Order.DoubleBooleanAlgebra
