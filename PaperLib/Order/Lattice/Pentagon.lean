module

public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.ZeroDistributive
public import Mathlib.Order.WithBotTop

/-!
# The Pentagon Lattice $\mathbf{N}_5$ and Non-Modular $0$-Distributivity

This module equips the five-element non-modular pentagon lattice `PentagonN5` ($\mathcal{N}_5 =
\{\bot < a < b < \top,\; \bot < c < \top\}$ from `IteratedOrdinalSum`) with its bounded order,
finiteness, decidable order relations, `supFun`/`infFun` evaluation API, failure of modularity and
distributivity, and $0$-distributivity, together with the six-element non-modular $0$-distributive
lattice `WithTop PentagonN5`, failure of $0$-distributivity on $\mathcal{M}_3$ (`ModularM (Fin 3)`),
and separating witnesses between modularity and $0$-distributivity.

## Main declarations

- `PentagonN5.instBot`, `PentagonN5.instTop`, `PentagonN5.instBoundedOrder`,
  `PentagonN5.instFintype`, `PentagonN5.card_pentagonN5`, `PentagonN5.instDecidableLE`,
  `PentagonN5.instDecidableLT`: bounded order, finiteness ($|\mathbf{N}_5| = 5$), and decidable
  order relations on `PentagonN5`.
- `PentagonN5.bot_eq`, `PentagonN5.top_eq`, `PentagonN5.sup_eq_supFun`, `PentagonN5.inf_eq_infFun`,
  `PentagonN5.le_def`, and `supFun_*`/`infFun_*` evaluation lemmas: `@[simp, grind =]` API for
  joins, meets, and bounds in `PentagonN5`.
- `PentagonN5.not_isModularLattice`, `PentagonN5.not_distrib`,
  `PentagonN5.not_exists_distribLattice`, `PentagonN5.instIsZeroDistributive`: failure of
  modularity and distributivity on `PentagonN5` together with $0$-distributivity of `PentagonN5`.
- `PentagonN5.not_isModularLattice_withTop`, `PentagonN5.isZeroDistributive_withTop`:
  six-element non-modular $0$-distributive lattice `WithTop PentagonN5`.
- `PentagonN5.not_isZeroDistributive_modularM_of_exists_three`,
  `PentagonN5.not_isZeroDistributive_modularM_fin_three`,
  `IsZeroDistributive.exists_not_isModularLattice`,
  `IsModularLattice.exists_not_isZeroDistributive`: failure of $0$-distributivity on
  $\mathcal{M}_3$ and separation of modularity from $0$-distributivity.

## References

* Ivan Chajda, Helmut Länger, *Quasimodules over bounded lattices*, arXiv:2411.00730 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PentagonN5

/-- Bottom element of `PentagonN5`. -/
instance instBot : Bot PentagonN5 :=
  ⟨bot⟩

/-- Top element of `PentagonN5`. -/
instance instTop : Top PentagonN5 :=
  ⟨top⟩

/-- Bounded order on `PentagonN5` with bottom `PentagonN5.bot` and top `PentagonN5.top`. -/
instance instBoundedOrder : BoundedOrder PentagonN5 where
  bot := bot
  bot_le x := by cases x <;> rfl
  top := top
  le_top x := by cases x <;> rfl

/-- Finite enumeration of the five elements of `PentagonN5`. -/
instance instFintype : Fintype PentagonN5 where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> simp

/-- `PentagonN5` ($\mathcal{N}_5$) has cardinality $5$. -/
theorem card_pentagonN5 : Fintype.card PentagonN5 = 5 := by decide

/-- Decidable `≤` relation on `PentagonN5`. -/
instance instDecidableLE : DecidableLE PentagonN5 :=
  fun x y ↦ inferInstanceAs (Decidable (supFun x y = y))

/-- Decidable `<` relation on `PentagonN5`. -/
instance instDecidableLT : DecidableLT PentagonN5 :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- The bottom element `⊥` of `PentagonN5` equals `PentagonN5.bot`. -/
@[simp, grind =] lemma bot_eq : (⊥ : PentagonN5) = bot := rfl

/-- The top element `⊤` of `PentagonN5` equals `PentagonN5.top`. -/
@[simp, grind =] lemma top_eq : (⊤ : PentagonN5) = top := rfl

/-- Join `x ⊔ y` on `PentagonN5` equals `PentagonN5.supFun x y`. -/
@[simp, grind =] lemma sup_eq_supFun (x y : PentagonN5) : x ⊔ y = supFun x y := rfl

/-- Meet `x ⊓ y` on `PentagonN5` equals `PentagonN5.infFun x y`. -/
@[simp, grind =] lemma inf_eq_infFun (x y : PentagonN5) : x ⊓ y = infFun x y := rfl

/-- Characterization of `≤` on `PentagonN5`: `x ≤ y` if and only if `supFun x y = y`. -/
@[grind =] lemma le_def {x y : PentagonN5} : x ≤ y ↔ supFun x y = y := Iff.rfl

/-- `PentagonN5.supFun` is idempotent. -/
@[simp, grind =] lemma supFun_self (x : PentagonN5) : supFun x x = x := by cases x <;> rfl

/-- `PentagonN5.supFun bot x = x`. -/
@[simp, grind =] lemma supFun_bot_left (x : PentagonN5) : supFun bot x = x := rfl

/-- `PentagonN5.supFun x bot = x`. -/
@[simp, grind =] lemma supFun_bot_right (x : PentagonN5) : supFun x bot = x := by cases x <;> rfl

/-- `PentagonN5.supFun top x = top`. -/
@[simp, grind =] lemma supFun_top_left (x : PentagonN5) : supFun top x = top := by
  cases x <;> rfl

/-- `PentagonN5.supFun x top = top`. -/
@[simp, grind =] lemma supFun_top_right (x : PentagonN5) : supFun x top = top := by
  cases x <;> rfl

/-- `PentagonN5.supFun a b = b`. -/
@[simp, grind =] lemma supFun_a_b : supFun .a .b = .b := rfl

/-- `PentagonN5.supFun b a = b`. -/
@[simp, grind =] lemma supFun_b_a : supFun .b .a = .b := rfl

/-- `PentagonN5.supFun a c = top`. -/
@[simp, grind =] lemma supFun_a_c : supFun .a .c = .top := rfl

/-- `PentagonN5.supFun c a = top`. -/
@[simp, grind =] lemma supFun_c_a : supFun .c .a = .top := rfl

/-- `PentagonN5.supFun b c = top`. -/
@[simp, grind =] lemma supFun_b_c : supFun .b .c = .top := rfl

/-- `PentagonN5.supFun c b = top`. -/
@[simp, grind =] lemma supFun_c_b : supFun .c .b = .top := rfl

/-- `PentagonN5.infFun` is idempotent. -/
@[simp, grind =] lemma infFun_self (x : PentagonN5) : infFun x x = x := by cases x <;> rfl

/-- `PentagonN5.infFun top x = x`. -/
@[simp, grind =] lemma infFun_top_left (x : PentagonN5) : infFun top x = x := rfl

/-- `PentagonN5.infFun x top = x`. -/
@[simp, grind =] lemma infFun_top_right (x : PentagonN5) : infFun x top = x := by cases x <;> rfl

/-- `PentagonN5.infFun bot x = bot`. -/
@[simp, grind =] lemma infFun_bot_left (x : PentagonN5) : infFun bot x = bot := by
  cases x <;> rfl

/-- `PentagonN5.infFun x bot = bot`. -/
@[simp, grind =] lemma infFun_bot_right (x : PentagonN5) : infFun x bot = bot := by
  cases x <;> rfl

/-- `PentagonN5.infFun a b = a`. -/
@[simp, grind =] lemma infFun_a_b : infFun .a .b = .a := rfl

/-- `PentagonN5.infFun b a = a`. -/
@[simp, grind =] lemma infFun_b_a : infFun .b .a = .a := rfl

/-- `PentagonN5.infFun a c = bot`. -/
@[simp, grind =] lemma infFun_a_c : infFun .a .c = .bot := rfl

/-- `PentagonN5.infFun c a = bot`. -/
@[simp, grind =] lemma infFun_c_a : infFun .c .a = .bot := rfl

/-- `PentagonN5.infFun b c = bot`. -/
@[simp, grind =] lemma infFun_b_c : infFun .b .c = .bot := rfl

/-- `PentagonN5.infFun c b = bot`. -/
@[simp, grind =] lemma infFun_c_b : infFun .c .b = .bot := rfl

/-- The pentagon lattice `PentagonN5` ($\mathcal{N}_5$) is not modular: $a \le b$, yet
$(a \sqcup c) \sqcap b = b \ne a = a \sqcup (c \sqcap b)$. -/
theorem not_isModularLattice : ¬ IsModularLattice PentagonN5 := by
  intro hMod
  have hab : (.a : PentagonN5) ≤ .b := by decide
  have heq : ((.a : PentagonN5) ⊔ .c) ⊓ .b = .a ⊔ (.c ⊓ .b) :=
    @sup_inf_assoc_of_le PentagonN5 _ hMod .a .c .b hab
  have hlhs : ((.a : PentagonN5) ⊔ .c) ⊓ .b = .b := rfl
  have hrhs : (.a : PentagonN5) ⊔ (.c ⊓ .b) = .a := rfl
  rw [hlhs, hrhs] at heq
  cases heq

/-- The pentagon lattice `PentagonN5` ($\mathcal{N}_5$) fails the distributive inequality
$(x \sqcup y) \sqcap (x \sqcup z) \le x \sqcup (y \sqcap z)$, witnessed by $(a, c, b)$. -/
theorem not_distrib :
    ∃ x y z : PentagonN5, ¬ ((x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :=
  ⟨.a, .c, .b, by decide⟩

/-- No `DistribLattice` instance on `PentagonN5` extends `PentagonN5.instLattice`. -/
theorem not_exists_distribLattice :
    ¬ ∃ d : DistribLattice PentagonN5, d.toLattice = instLattice := by
  rintro ⟨d, hd⟩
  obtain ⟨x, y, z, h⟩ := not_distrib
  let P (L : Lattice PentagonN5) : Prop :=
    L.le (L.inf (L.sup x y) (L.sup x z)) (L.sup x (L.inf y z))
  have hdist : P d.toLattice := d.le_sup_inf x y z
  rw [hd] at hdist
  exact h hdist

/-- The five-element pentagon lattice `PentagonN5` ($\mathcal{N}_5$) is $0$-distributive. -/
instance instIsZeroDistributive : IsZeroDistributive PentagonN5 :=
  isZeroDistributive_iff.mpr fun x y z hxz hyz ↦ by
    cases x <;> cases y <;> cases z <;> revert hxz hyz <;> decide

/-- Adjoining a new top element to `PentagonN5` yields a six-element lattice (`WithTop PentagonN5`)
that remains $0$-distributive. -/
theorem isZeroDistributive_withTop : IsZeroDistributive (WithTop PentagonN5) :=
  inferInstance

/-- Adjoining a new top element to `PentagonN5` yields a six-element lattice (`WithTop PentagonN5`)
that is still non-modular. -/
theorem not_isModularLattice_withTop : ¬ IsModularLattice (WithTop PentagonN5) := by
  intro hMod
  apply not_isModularLattice
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hcoe : ((x : WithTop PentagonN5) ⊔ y) ⊓ z ≤ (x : WithTop PentagonN5) ⊔ y ⊓ z :=
    @IsModularLattice.sup_inf_le_assoc_of_le (WithTop PentagonN5) _ hMod
      x y z (WithTop.coe_le_coe.mpr hxz)
  rw [← WithTop.coe_sup, ← WithTop.coe_inf, ← WithTop.coe_inf, ← WithTop.coe_sup,
    WithTop.coe_le_coe] at hcoe
  exact hcoe

/-- Whenever `I` contains at least three distinct elements, `ModularM I` fails
$0$-distributivity. -/
theorem not_isZeroDistributive_modularM_of_exists_three {I : Type*} {i₁ i₂ i₃ : I}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ¬ IsZeroDistributive (ModularM I) := by
  intro hzd
  have ha₁₃ : (ModularM.atom i₁) ⊓ (ModularM.atom i₃) = ⊥ := by
    rw [ModularM.atom_inf_atom_of_ne h₁₃, ModularM.bot_eq]
  have ha₂₃ : (ModularM.atom i₂) ⊓ (ModularM.atom i₃) = ⊥ := by
    rw [ModularM.atom_inf_atom_of_ne h₂₃, ModularM.bot_eq]
  have hsup : ((ModularM.atom i₁) ⊔ (ModularM.atom i₂)) ⊓ (ModularM.atom i₃) = ⊥ :=
    @IsZeroDistributive.sup_inf_eq_bot (ModularM I) _ _ hzd _ _ _ ha₁₃ ha₂₃
  rw [ModularM.atom_sup_atom_of_ne h₁₂, ModularM.top_inf, ModularM.bot_eq] at hsup
  cases hsup

/-- The five-element modular diamond $\mathcal{M}_3$ (`ModularM (Fin 3)`) is not
$0$-distributive, witnessed by its three distinct atoms: `atom 0 ⊓ atom 2 = ⊥` and
`atom 1 ⊓ atom 2 = ⊥`, yet `(atom 0 ⊔ atom 1) ⊓ atom 2 = atom 2 ≠ ⊥`. -/
theorem not_isZeroDistributive_modularM_fin_three :
    ¬ IsZeroDistributive (ModularM (Fin 3)) :=
  not_isZeroDistributive_modularM_of_exists_three (i₁ := (0 : Fin 3)) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)

end PentagonN5

section SeparationWitnesses

/-- Modularity does not follow from $0$-distributivity among nontrivial bounded lattices,
witnessed by `PentagonN5` ($\mathcal{N}_5$). -/
theorem IsZeroDistributive.exists_not_isModularLattice :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      IsZeroDistributive L ∧ ¬ IsModularLattice L :=
  ⟨PentagonN5, inferInstance, inferInstance, inferInstance, inferInstance,
    PentagonN5.not_isModularLattice⟩

/-- $0$-distributivity does not follow from modularity among nontrivial bounded lattices,
witnessed by `ModularM (Fin 3)` ($\mathcal{M}_3$). -/
theorem IsModularLattice.exists_not_isZeroDistributive :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      IsModularLattice L ∧ ¬ IsZeroDistributive L :=
  ⟨ModularM (Fin 3), inferInstance, inferInstance, inferInstance, inferInstance,
    PentagonN5.not_isZeroDistributive_modularM_fin_three⟩

end SeparationWitnesses
