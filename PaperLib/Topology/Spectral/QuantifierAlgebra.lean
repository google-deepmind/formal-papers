module

public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Basic.Rel
public import Mathlib.Order.Category.BoolAlg

/-!
# Relational Quantifier Calculus, Filter Extensions, and Monadic and Cylindric Boolean Algebras

This module develops the relational quantifier calculus on `SetRel`, constructive Boolean filter
extensions on `Order.PFilter`, Halmos's monadic Boolean algebras and `MonadicBoolAlgCat`, and
Henkin–Monk–Tarski's diagonal-free and full cylindric Boolean algebras with `CylindricBoolAlgCat`.

## Main declarations

- `SetRel.IsEquiv`, `SetRel.image_univ_of_isRefl`, `SetRel.image_idem`, `SetRel.image_inter_image`,
  `SetRel.image_compl_image`, `SetRel.comp_comm_iff_forall_image_comm`,
  `SetRel.comp_comm_iff_isSymm`: equivalence relations on `SetRel` and quantifier calculus.
- `Order.PFilter.isProper_principal_iff`, `Order.PFilter.extendBySdiff`,
  `Order.PFilter.isProper_extendBySdiff_iff`: constructive Boolean filter extension.
- `IsMonadicQuantifier`, `MonadicBooleanAlgebra`, `forallOp`, `MonadicBooleanHom`,
  `MonadicBooleanEquiv`, `MonadicBoolAlgCat`, `functionalExistsOp`,
  `functionalMonadicBooleanAlgebra`: monadic Boolean algebras, morphisms, and functional models.
- `DiagFreeCylindricBooleanAlgebra`, `univCylOp`, `CylindricBooleanAlgebra`, `cylSubst`,
  `CylindricBooleanHom`, `CylindricBooleanEquiv`, `CylindricBoolAlgCat`, `setCylOp`, `setDiag`,
  `setCylindricBooleanAlgebra`, `setCoordTrue`: cylindric Boolean algebras and set-theoretic models.

## References

* Joseph McDonald, *Canonical completion and duality for cylindric ortholattices and cylindric
  Boolean algebras*, arXiv:2507.17715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory
open scoped SetRel

universe u v

/-! ### Relational existential saturation and commutation calculus on `SetRel` -/

namespace SetRel

variable {α : Type*}

/-- The identity relation `SetRel.id` on `α` is reflexive. -/
instance isRefl_id : (SetRel.id : SetRel α α).IsRefl where refl _ := rfl

/-- A relation `S : SetRel α α` is an equivalence relation if it is reflexive, symmetric, and
transitive, i.e. `_root_.IsEquiv α (· ~[S] ·)`. -/
protected abbrev IsEquiv (S : SetRel α α) : Prop := _root_.IsEquiv α (· ~[S] ·)

/-- `SetRel.IsEquiv` is equivalent to `SetRel.IsRefl ∧ SetRel.IsSymm ∧ SetRel.IsTrans`. -/
theorem isEquiv_iff {S : SetRel α α} :
    S.IsEquiv ↔ S.IsRefl ∧ S.IsSymm ∧ S.IsTrans :=
  ⟨fun h ↦ ⟨h.toIsPreorder.toRefl, h.toSymm, h.toIsPreorder.toIsTrans⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ { toRefl := h₁, toSymm := h₂, toIsTrans := h₃ }⟩

/-- Extract a core `Equivalence` proof on `(· ~[S] ·)` from `S.IsEquiv`. -/
theorem IsEquiv.equivalence {S : SetRel α α} (h : S.IsEquiv) : Equivalence (· ~[S] ·) :=
  @Equivalence.of_isEquiv α (· ~[S] ·) h

/-- Construct `S.IsEquiv` from a core `Equivalence` proof on `(· ~[S] ·)`. -/
theorem IsEquiv.of_equivalence {S : SetRel α α} (h : Equivalence (· ~[S] ·)) : S.IsEquiv :=
  _root_.IsEquiv.of_equivalence h

/-- `S.IsEquiv` holds if and only if `(· ~[S] ·)` satisfies `Equivalence`. -/
theorem isEquiv_iff_equivalence {S : SetRel α α} : S.IsEquiv ↔ Equivalence (· ~[S] ·) :=
  (equivalence_iff_isEquiv (· ~[S] ·)).symm

/-- The identity relation `SetRel.id` is an equivalence relation. -/
instance isEquiv_id : (SetRel.id : SetRel α α).IsEquiv where
  toRefl := isRefl_id
  toSymm := isSymm_id
  toIsTrans := isTrans_id

/-- The universal relation `Set.univ` on `α` is an equivalence relation. -/
instance isEquiv_univ : SetRel.IsEquiv (Set.univ : SetRel α α) where
  toRefl := isRefl_univ
  toSymm := isSymm_univ
  toIsTrans := isTrans_univ

/-- The codomain of any reflexive relation on `α` is `Set.univ`. -/
@[simp] theorem cod_eq_univ_of_isRefl (S : SetRel α α) [S.IsRefl] : S.cod = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨x, S.rfl⟩

/-- The domain of any reflexive relation on `α` is `Set.univ`. -/
@[simp] theorem dom_eq_univ_of_isRefl (S : SetRel α α) [S.IsRefl] : S.dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨x, S.rfl⟩

/-- For any reflexive relation `S` on `α`, `S.image Set.univ = Set.univ`. -/
@[simp high] theorem image_univ_of_isRefl (S : SetRel α α) [S.IsRefl] :
    S.image Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ S.self_subset_image Set.univ (Set.mem_univ x)

/-- For any reflexive and transitive relation `S` on `α`, `S.image (S.image U) = S.image U`. -/
@[simp] theorem image_idem (S : SetRel α α) [S.IsRefl] [S.IsTrans] (U : Set α) :
    S.image (S.image U) = S.image U := by rw [← image_comp, comp_eq_self]

/-- Halmos's relational quasi-multiplicativity law for symmetric and transitive relations:
`S.image (U ∩ S.image V) = S.image U ∩ S.image V`. -/
theorem image_inter_image (S : SetRel α α) [S.IsSymm] [S.IsTrans] (U V : Set α) :
    S.image (U ∩ S.image V) = S.image U ∩ S.image V :=
  Set.ext fun _ ↦
    ⟨fun ⟨x, ⟨hxU, z, hzV, hzx⟩, hxy⟩ ↦ ⟨⟨x, hxU, hxy⟩, ⟨z, hzV, S.trans hzx hxy⟩⟩,
      fun ⟨⟨x, hxU, hxy⟩, ⟨z, hzV, hzy⟩⟩ ↦ ⟨x, ⟨hxU, z, hzV, S.trans hzy (S.symm hxy)⟩, hxy⟩⟩

/-- For any equivalence relation `S` on `α`, `S.image (S.image U)ᶜ = (S.image U)ᶜ`. -/
theorem image_compl_image (S : SetRel α α) [S.IsRefl] [S.IsSymm] [S.IsTrans] (U : Set α) :
    S.image (S.image U)ᶜ = (S.image U)ᶜ :=
  Set.Subset.antisymm
    (fun _ ⟨_, hxnot, hxy⟩ ⟨z, hzU, hzy⟩ ↦ hxnot ⟨z, hzU, S.trans hzy (S.symm hxy)⟩)
    (S.self_subset_image (S.image U)ᶜ)

/-- Commuting relations under `○` induce commuting `SetRel.image` operators on subsets. -/
theorem image_comm_of_comp_comm {R P : SetRel α α} (h : R ○ P = P ○ R) (U : Set α) :
    R.image (P.image U) = P.image (R.image U) := by rw [← image_comp, ← image_comp, h]

/-- Relations whose `SetRel.image` operators commute on all subsets commute under `○`. -/
theorem comp_comm_of_forall_image_comm {R P : SetRel α α}
    (h : ∀ U : Set α, R.image (P.image U) = P.image (R.image U)) : R ○ P = P ○ R := by
  ext ⟨x, z⟩
  have hsingle := Set.ext_iff.mp (h {x}) z
  rw [← image_comp, ← image_comp] at hsingle
  simpa only [mem_image, Set.mem_singleton_iff, exists_eq_left] using hsingle.symm

/-- Two relations `R, P : SetRel α α` commute under `○` iff their `SetRel.image` operators commute
on all subsets of `α`. -/
theorem comp_comm_iff_forall_image_comm {R P : SetRel α α} :
    R ○ P = P ○ R ↔ ∀ U : Set α, R.image (P.image U) = P.image (R.image U) :=
  ⟨image_comm_of_comp_comm, comp_comm_of_forall_image_comm⟩

/-- Symmetric relations `R, P : SetRel α α` commute under `○` iff `R ○ P` is symmetric. -/
theorem comp_comm_iff_isSymm {R P : SetRel α α} [R.IsSymm] [P.IsSymm] :
    R ○ P = P ○ R ↔ (R ○ P).IsSymm := by
  rw [← inv_eq_self_iff, inv_comp, R.inv_eq_self, P.inv_eq_self, eq_comm]

end SetRel

/-! ### Constructive Boolean filter extension on `Order.PFilter` -/

namespace Order.PFilter

/-- On a partial order `P` with bottom, `(Order.PFilter.principal a).IsProper ↔ a ≠ ⊥`. -/
@[simp, grind =] theorem isProper_principal_iff {P : Type*} [PartialOrder P] [OrderBot P] {a : P} :
    (Order.PFilter.principal a).IsProper ↔ a ≠ ⊥ :=
  isProper_dual_iff.symm.trans
    (Order.Ideal.isProper_principal_iff (P := Pᵒᵈ) (a := OrderDual.toDual a))

section BooleanFilterExtension

variable {B : Type*} [BooleanAlgebra B]
/-- Constructive order filter on a Boolean algebra `B` generated by `F : Order.PFilter B` and `cᶜ`,
with underlying set `{x : B | ∃ a ∈ F, a \ c ≤ x}`. -/
def extendBySdiff (F : Order.PFilter B) (c : B) : Order.PFilter B :=
  (Order.IsPFilter.of_def (F := {x : B | ∃ a ∈ F, a \ c ≤ x}) ⟨⊤, ⊤, F.top_mem, le_top⟩
    (fun x₁ ⟨a₁, ha₁, hx₁⟩ x₂ ⟨a₂, ha₂, hx₂⟩ ↦
      ⟨x₁ ⊓ x₂, ⟨a₁ ⊓ a₂, F.inf_mem ha₁ ha₂,
        le_inf ((sdiff_le_sdiff_right inf_le_left).trans hx₁)
          ((sdiff_le_sdiff_right inf_le_right).trans hx₂)⟩, inf_le_left, inf_le_right⟩)
    (fun hxy ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx.trans hxy⟩)).toPFilter

/-- Underlying carrier set of `Order.PFilter.extendBySdiff`. -/
theorem extendBySdiff_def (F : Order.PFilter B) (c : B) :
    (F.extendBySdiff c : Set B) = {x : B | ∃ a ∈ F, a \ c ≤ x} := rfl

/-- Membership in `Order.PFilter.extendBySdiff F c` is witnessed by some `a ∈ F` with `a \ c ≤ x`.
-/
@[grind =] theorem mem_extendBySdiff_iff {F : Order.PFilter B} {c x : B} :
    x ∈ F.extendBySdiff c ↔ ∃ a ∈ F, a \ c ≤ x := Iff.rfl

/-- `Order.PFilter.extendBySdiff F c` extends `F`. -/
theorem le_extendBySdiff (F : Order.PFilter B) (c : B) : F ≤ F.extendBySdiff c :=
  fun x hx ↦ ⟨x, hx, sdiff_le⟩

/-- The complement `cᶜ` belongs to `Order.PFilter.extendBySdiff F c`. -/
theorem compl_mem_extendBySdiff (F : Order.PFilter B) (c : B) : cᶜ ∈ F.extendBySdiff c :=
  ⟨⊤, F.top_mem, by simp⟩

/-- `Order.PFilter.extendBySdiff F c` is proper if and only if `c ∉ F`. -/
@[simp, grind =] theorem isProper_extendBySdiff_iff {F : Order.PFilter B} {c : B} :
    (F.extendBySdiff c).IsProper ↔ c ∉ F := by
  rw [isProper_iff_bot_notMem, mem_extendBySdiff_iff]; push Not
  exact ⟨fun h hc ↦ h c hc (sdiff_self (a := c)).le,
    fun hc _ ha hbot ↦ hc (F.mem_of_le (sdiff_eq_bot_iff.mp (le_bot_iff.mp hbot)) ha)⟩

/-- If `c ∉ F`, then `Order.PFilter.extendBySdiff F c` is proper. -/
theorem isProper_extendBySdiff_of_notMem {F : Order.PFilter B} {c : B} (hc : c ∉ F) :
    (F.extendBySdiff c).IsProper := isProper_extendBySdiff_iff.mpr hc

end BooleanFilterExtension

end Order.PFilter

/-! ### Halmos's monadic Boolean algebras and `MonadicBoolAlgCat` -/

/-- Halmos's axioms for a monadic existential quantifier `c : B → B` on a Boolean algebra `B`:
`c ⊥ = ⊥`, `a ≤ c a`, and `c (a ⊓ c b) = c a ⊓ c b`. -/
def IsMonadicQuantifier {B : Type*} [BooleanAlgebra B] (c : B → B) : Prop :=
  c ⊥ = ⊥ ∧ (∀ a : B, a ≤ c a) ∧ ∀ a b : B, c (a ⊓ c b) = c a ⊓ c b

/-- Unfolding characterization of `IsMonadicQuantifier`. -/
@[grind =] theorem isMonadicQuantifier_iff {B : Type*} [BooleanAlgebra B] {c : B → B} :
    IsMonadicQuantifier c ↔
      c ⊥ = ⊥ ∧ (∀ a : B, a ≤ c a) ∧ ∀ a b : B, c (a ⊓ c b) = c a ⊓ c b := Iff.rfl

/-- A *monadic Boolean algebra* (Halmos) is a Boolean algebra `B` equipped with an existential
quantifier `existsOp : B → B` satisfying normalization, extensiveness, and quasi-multiplicativity.
-/
class MonadicBooleanAlgebra (B : Type*) extends BooleanAlgebra B where
  /-- The existential quantifier `∃ : B → B`. -/
  existsOp : B → B
  /-- Normalization at `⊥`: `existsOp ⊥ = ⊥`. -/
  existsOp_bot : existsOp ⊥ = ⊥
  /-- Extensiveness: `a ≤ existsOp a`. -/
  le_existsOp : ∀ a : B, a ≤ existsOp a
  /-- Quasi-multiplicativity: `existsOp (a ⊓ existsOp b) = existsOp a ⊓ existsOp b`. -/
  existsOp_inf_existsOp : ∀ a b : B, existsOp (a ⊓ existsOp b) = existsOp a ⊓ existsOp b
export MonadicBooleanAlgebra (existsOp existsOp_bot le_existsOp existsOp_inf_existsOp)
attribute [simp, grind =] existsOp_bot existsOp_inf_existsOp
/-- Equip `B` with a `MonadicBooleanAlgebra` structure from `IsMonadicQuantifier c`, sharing
`BooleanAlgebra B` definitionally. -/
@[instance_reducible]
def IsMonadicQuantifier.monadicBooleanAlgebra {B : Type*} [BooleanAlgebra B] {c : B → B}
    (hc : IsMonadicQuantifier c) : MonadicBooleanAlgebra B where
  existsOp := c; existsOp_bot := hc.1; le_existsOp := hc.2.1; existsOp_inf_existsOp := hc.2.2

section MonadicCalculus

variable {B : Type*} [MonadicBooleanAlgebra B]
/-- The dual universal quantifier `∀ a := (∃ aᶜ)ᶜ` in a monadic Boolean algebra. -/
def forallOp (a : B) : B := (existsOp aᶜ)ᶜ

/-- Definitional expansion of `forallOp`. -/
theorem forallOp_def (a : B) : forallOp a = (existsOp aᶜ)ᶜ := rfl

/-- `existsOp ⊤ = ⊤` in any monadic Boolean algebra. -/
@[simp] theorem existsOp_top : existsOp (⊤ : B) = ⊤ := top_unique (le_existsOp ⊤)

/-- Idempotence of `existsOp`: `existsOp (existsOp a) = existsOp a`. -/
@[simp, grind =] theorem existsOp_idem (a : B) : existsOp (existsOp a) = existsOp a := by
  simpa using existsOp_inf_existsOp (⊤ : B) a

/-- Complements of existential images are fixed by `existsOp`:
`existsOp (existsOp a)ᶜ = (existsOp a)ᶜ`. -/
@[simp] theorem existsOp_compl (a : B) : existsOp (existsOp a)ᶜ = (existsOp a)ᶜ := by
  refine le_antisymm (Disjoint.le_compl_right ?_) (le_existsOp _)
  rw [disjoint_iff, ← existsOp_inf_existsOp, compl_inf_eq_bot, existsOp_bot]

/-- Monotonicity of `existsOp` on a monadic Boolean algebra. -/
theorem existsOp_mono : Monotone (existsOp : B → B) := fun a b hab ↦ by
  have hdisj : Disjoint a (existsOp b)ᶜ :=
    disjoint_compl_right_iff.mpr (hab.trans (le_existsOp b))
  have hbot : existsOp a ⊓ (existsOp b)ᶜ = ⊥ := calc
    existsOp a ⊓ (existsOp b)ᶜ = existsOp (a ⊓ existsOp (existsOp b)ᶜ) := by
      simpa only [existsOp_compl] using (existsOp_inf_existsOp a (existsOp b)ᶜ).symm
    _ = existsOp ⊥ := by rw [existsOp_compl, hdisj.eq_bot]
    _ = ⊥ := existsOp_bot
  exact disjoint_compl_right_iff.mp (disjoint_iff.mpr hbot)

/-- Finite additivity of `existsOp`: `existsOp (a ⊔ b) = existsOp a ⊔ existsOp b`. -/
@[simp, grind =] theorem existsOp_sup (a b : B) : existsOp (a ⊔ b) = existsOp a ⊔ existsOp b := by
  refine le_antisymm ?_ (sup_le (existsOp_mono le_sup_left) (existsOp_mono le_sup_right))
  rw [← disjoint_compl_right_iff, disjoint_iff, compl_sup, ← inf_assoc]
  have hsub : Disjoint (a ⊔ b) ((existsOp a)ᶜ ⊓ (existsOp b)ᶜ) := by
    rw [← compl_sup, disjoint_compl_right_iff]
    exact sup_le ((le_existsOp a).trans le_sup_left) ((le_existsOp b).trans le_sup_right)
  have h₁ : existsOp ((a ⊔ b) ⊓ (existsOp a)ᶜ) = existsOp (a ⊔ b) ⊓ (existsOp a)ᶜ := by
    simpa only [existsOp_compl] using existsOp_inf_existsOp (a ⊔ b) (existsOp a)ᶜ
  have h₂ : existsOp (((a ⊔ b) ⊓ (existsOp a)ᶜ) ⊓ (existsOp b)ᶜ) =
      existsOp ((a ⊔ b) ⊓ (existsOp a)ᶜ) ⊓ (existsOp b)ᶜ := by
    simpa only [existsOp_compl] using
      existsOp_inf_existsOp ((a ⊔ b) ⊓ (existsOp a)ᶜ) (existsOp b)ᶜ
  rw [← h₁, ← h₂, inf_assoc, hsub.eq_bot, existsOp_bot]

/-- `forallOp ⊤ = ⊤` in any monadic Boolean algebra. -/
@[simp] theorem forallOp_top : forallOp (⊤ : B) = ⊤ := by simp [forallOp]

/-- Intensiveness of `forallOp`: `forallOp a ≤ a`. -/
theorem forallOp_le (a : B) : forallOp a ≤ a := compl_le_iff_compl_le.mpr (le_existsOp aᶜ)

/-- `forallOp ⊥ = ⊥` in any monadic Boolean algebra. -/
@[simp] theorem forallOp_bot : forallOp (⊥ : B) = ⊥ := le_bot_iff.mp (forallOp_le ⊥)

/-- Multiplicativity of `forallOp`: `forallOp (a ⊓ b) = forallOp a ⊓ forallOp b`. -/
@[simp] theorem forallOp_inf (a b : B) : forallOp (a ⊓ b) = forallOp a ⊓ forallOp b := by
  simp [forallOp, compl_inf]

/-- Idempotence of `forallOp`: `forallOp (forallOp a) = forallOp a`. -/
@[simp] theorem forallOp_idem (a : B) : forallOp (forallOp a) = forallOp a := by simp [forallOp]

/-- Monotonicity of `forallOp` on a monadic Boolean algebra. -/
theorem forallOp_mono : Monotone (forallOp : B → B) :=
  fun _ _ hab ↦ compl_le_compl (existsOp_mono (compl_le_compl hab))

/-- Complement stability under `forallOp`: `forallOp (forallOp a)ᶜ = (forallOp a)ᶜ`. -/
@[simp] theorem forallOp_compl (a : B) : forallOp (forallOp a)ᶜ = (forallOp a)ᶜ := by
  simp [forallOp]

/-- Absorption of `existsOp` over `forallOp`: `existsOp (forallOp a) = forallOp a`. -/
@[simp] theorem existsOp_forallOp (a : B) : existsOp (forallOp a) = forallOp a := by simp [forallOp]

/-- Absorption of `forallOp` over `existsOp`: `forallOp (existsOp a) = existsOp a`. -/
@[simp] theorem forallOp_existsOp (a : B) : forallOp (existsOp a) = existsOp a := by simp [forallOp]

end MonadicCalculus

/-- A homomorphism of monadic Boolean algebras is a bounded lattice homomorphism commuting with
`existsOp`. -/
structure MonadicBooleanHom (A B : Type*) [MonadicBooleanAlgebra A] [MonadicBooleanAlgebra B]
    extends BoundedLatticeHom A B where
  /-- Commutation with `existsOp`. -/
  map_existsOp' : ∀ a : A, toFun (existsOp a) = existsOp (toFun a)

namespace MonadicBooleanHom

variable {A B C D : Type*} [MonadicBooleanAlgebra A] [MonadicBooleanAlgebra B]
  [MonadicBooleanAlgebra C] [MonadicBooleanAlgebra D]
/-- `FunLike` instance for `MonadicBooleanHom`. -/
instance instFunLike : FunLike (MonadicBooleanHom A B) A B where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact BoundedLatticeHom.ext (congrFun h)

/-- `BoundedLatticeHomClass` instance for `MonadicBooleanHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (MonadicBooleanHom A B) A B where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'; map_top f := f.map_top'; map_bot f := f.map_bot'

/-- Pointwise extensionality for `MonadicBooleanHom`. -/
@[ext] theorem ext {f g : MonadicBooleanHom A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toBoundedLatticeHom` to `A → B` agrees with `f`. -/
@[simp] theorem coe_toBoundedLatticeHom (f : MonadicBooleanHom A B) :
    (f.toBoundedLatticeHom : A → B) = f := rfl

/-- Applying `f.toBoundedLatticeHom` to `a` agrees with `f a`. -/
@[simp] theorem toBoundedLatticeHom_apply (f : MonadicBooleanHom A B) (a : A) :
    f.toBoundedLatticeHom a = f a := rfl

/-- Every `MonadicBooleanHom` commutes with `existsOp`. -/
@[simp, grind =] theorem map_existsOp (f : MonadicBooleanHom A B) (a : A) :
    f (existsOp a) = existsOp (f a) := f.map_existsOp' a

/-- Every `MonadicBooleanHom` commutes with `forallOp`. -/
@[simp] theorem map_forallOp (f : MonadicBooleanHom A B) (a : A) :
    f (forallOp a) = forallOp (f a) := by
  rw [forallOp, forallOp, map_compl', map_existsOp, map_compl']

variable (A) in
/-- Identity `MonadicBooleanHom` on `A`. -/
protected def id : MonadicBooleanHom A A := ⟨BoundedLatticeHom.id A, fun _ ↦ rfl⟩

/-- Coercing `MonadicBooleanHom.id A` to `A → A` is `_root_.id`. -/
@[simp] theorem coe_id : (MonadicBooleanHom.id A : A → A) = _root_.id := rfl

/-- Evaluating `MonadicBooleanHom.id A` at `a` returns `a`. -/
@[simp] theorem id_apply (a : A) : MonadicBooleanHom.id A a = a := rfl

/-- Composition of `MonadicBooleanHom`s. -/
def comp (g : MonadicBooleanHom B C) (f : MonadicBooleanHom A B) : MonadicBooleanHom A C :=
  ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom, fun a ↦ by
    change g (f (existsOp a)) = existsOp (g (f a)); rw [map_existsOp, map_existsOp]⟩

/-- Coercing `g.comp f` to `A → C` is `g ∘ f`. -/
@[simp] theorem coe_comp (g : MonadicBooleanHom B C) (f : MonadicBooleanHom A B) :
    (g.comp f : A → C) = g ∘ f := rfl

/-- Applying `g.comp f` to `a` yields `g (f a)`. -/
@[simp] theorem comp_apply (g : MonadicBooleanHom B C) (f : MonadicBooleanHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Composition of `MonadicBooleanHom`s is associative. -/
@[simp] theorem comp_assoc (h : MonadicBooleanHom C D) (g : MonadicBooleanHom B C)
    (f : MonadicBooleanHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `MonadicBooleanHom.comp`. -/
@[simp] theorem comp_id (f : MonadicBooleanHom A B) : f.comp (MonadicBooleanHom.id A) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for `MonadicBooleanHom.comp`. -/
@[simp] theorem id_comp (f : MonadicBooleanHom A B) : (MonadicBooleanHom.id B).comp f = f :=
  ext fun _ ↦ rfl

end MonadicBooleanHom

export MonadicBooleanHom (map_existsOp map_forallOp)
/-- An equivalence of monadic Boolean algebras is an order isomorphism commuting with `existsOp`. -/
structure MonadicBooleanEquiv (A B : Type*) [MonadicBooleanAlgebra A] [MonadicBooleanAlgebra B]
    extends A ≃o B where
  /-- Commutation with `existsOp`. -/
  map_existsOp' : ∀ a : A, toFun (existsOp a) = existsOp (toFun a)

namespace MonadicBooleanEquiv

variable {A B C : Type*} [MonadicBooleanAlgebra A] [MonadicBooleanAlgebra B]
  [MonadicBooleanAlgebra C]
/-- `EquivLike` instance for `MonadicBooleanEquiv`. -/
instance instEquivLike : EquivLike (MonadicBooleanEquiv A B) A B where
  coe e := e.toRelIso; inv e := e.toRelIso.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact OrderIso.ext h₁

/-- `OrderIsoClass` instance for `MonadicBooleanEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (MonadicBooleanEquiv A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Pointwise extensionality for `MonadicBooleanEquiv`. -/
@[ext] theorem ext {e₁ e₂ : MonadicBooleanEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toRelIso` to `A → B` agrees with `e`. -/
@[simp] theorem coe_toRelIso (e : MonadicBooleanEquiv A B) : (e.toRelIso : A → B) = e := rfl

/-- Applying `e.toRelIso` to `a` agrees with `e a`. -/
@[simp] theorem toRelIso_apply (e : MonadicBooleanEquiv A B) (a : A) : e.toRelIso a = e a := rfl

/-- Every `MonadicBooleanEquiv` commutes with `existsOp`. -/
@[simp, grind =] theorem map_existsOp (e : MonadicBooleanEquiv A B) (a : A) :
    e (existsOp a) = existsOp (e a) := e.map_existsOp' a

/-- Every `MonadicBooleanEquiv` commutes with `forallOp`. -/
@[simp] theorem map_forallOp (e : MonadicBooleanEquiv A B) (a : A) :
    e (forallOp a) = forallOp (e a) := by
  rw [forallOp, forallOp, map_compl', map_existsOp, map_compl']

/-- View a `MonadicBooleanEquiv` as a `MonadicBooleanHom`. -/
def toMonadicBooleanHom (e : MonadicBooleanEquiv A B) : MonadicBooleanHom A B :=
  ⟨OrderIso.toBoundedLatticeHom e.toRelIso, e.map_existsOp⟩

/-- Coercing `e.toMonadicBooleanHom` to `A → B` agrees with `e`. -/
@[simp] theorem coe_toMonadicBooleanHom (e : MonadicBooleanEquiv A B) :
    (e.toMonadicBooleanHom : A → B) = e := rfl

/-- Applying `e.toMonadicBooleanHom` to `a` agrees with `e a`. -/
@[simp] theorem toMonadicBooleanHom_apply (e : MonadicBooleanEquiv A B) (a : A) :
    e.toMonadicBooleanHom a = e a := rfl

variable (A) in
/-- Identity `MonadicBooleanEquiv` on `A`. -/
def refl : MonadicBooleanEquiv A A := ⟨OrderIso.refl A, fun _ ↦ rfl⟩

/-- Applying `MonadicBooleanEquiv.refl A` to `a` returns `a`. -/
@[simp] theorem refl_apply (a : A) : refl A a = a := rfl

/-- Inverse of a `MonadicBooleanEquiv`. -/
def symm (e : MonadicBooleanEquiv A B) : MonadicBooleanEquiv B A :=
  ⟨e.toRelIso.symm, fun b ↦ e.toRelIso.injective <| by
    have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
    change e (e.toRelIso.symm (existsOp b)) = e (existsOp (e.toRelIso.symm b))
    rw [hb, e.map_existsOp, hb]⟩

/-- Applying `e` to `e.symm b` yields `b`. -/
@[simp] theorem apply_symm_apply (e : MonadicBooleanEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Applying `e.symm` to `e a` yields `a`. -/
@[simp] theorem symm_apply_apply (e : MonadicBooleanEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Double inversion `e.symm.symm` equals `e`. -/
@[simp] theorem symm_symm (e : MonadicBooleanEquiv A B) : e.symm.symm = e := rfl

/-- The underlying order isomorphism of `e.symm` is `e.toRelIso.symm`. -/
@[simp] theorem toRelIso_symm (e : MonadicBooleanEquiv A B) :
    e.symm.toRelIso = e.toRelIso.symm := rfl

/-- Composition of `MonadicBooleanEquiv`s. -/
def trans (e₁ : MonadicBooleanEquiv A B) (e₂ : MonadicBooleanEquiv B C) :
    MonadicBooleanEquiv A C :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, fun a ↦ by
    change e₂ (e₁ (existsOp a)) = existsOp (e₂ (e₁ a)); rw [e₁.map_existsOp, e₂.map_existsOp]⟩

/-- Applying `e₁.trans e₂` to `a` yields `e₂ (e₁ a)`. -/
@[simp] theorem trans_apply (e₁ : MonadicBooleanEquiv A B) (e₂ : MonadicBooleanEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Applying `(e₁.trans e₂).symm` to `c` yields `e₁.symm (e₂.symm c)`. -/
@[simp] theorem symm_trans_apply (e₁ : MonadicBooleanEquiv A B) (e₂ : MonadicBooleanEquiv B C)
    (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Left inverse composition for `toMonadicBooleanHom`. -/
@[simp] theorem symm_comp_toMonadicBooleanHom (e : MonadicBooleanEquiv A B) :
    e.symm.toMonadicBooleanHom.comp e.toMonadicBooleanHom = MonadicBooleanHom.id A :=
  MonadicBooleanHom.ext e.symm_apply_apply

/-- Right inverse composition for `toMonadicBooleanHom`. -/
@[simp] theorem toMonadicBooleanHom_comp_symm (e : MonadicBooleanEquiv A B) :
    e.toMonadicBooleanHom.comp e.symm.toMonadicBooleanHom = MonadicBooleanHom.id B :=
  MonadicBooleanHom.ext e.apply_symm_apply

end MonadicBooleanEquiv

/-- The bundled category `MonadicBoolAlgCat` of monadic Boolean algebras and homomorphisms. -/
structure MonadicBoolAlgCat : Type (u + 1) where
  /-- Construct an object of `MonadicBoolAlgCat` from a carrier and `MonadicBooleanAlgebra`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `MonadicBooleanAlgebra` instance on `carrier`. -/
  [str : MonadicBooleanAlgebra carrier]
attribute [instance] MonadicBoolAlgCat.str

namespace MonadicBoolAlgCat

/-- Coercion from `MonadicBoolAlgCat` to `Type u`. -/
instance instCoeSort : CoeSort MonadicBoolAlgCat.{u} (Type u) := ⟨MonadicBoolAlgCat.carrier⟩
attribute [coe] MonadicBoolAlgCat.carrier
/-- Morphisms in `MonadicBoolAlgCat`, wrapping `MonadicBooleanHom`. -/
@[ext] structure Hom (X Y : MonadicBoolAlgCat.{u}) where
  /-- Wrap a `MonadicBooleanHom` into `MonadicBoolAlgCat.Hom`. -/
  mk ::
  /-- Underlying `MonadicBooleanHom`. -/
  hom' : MonadicBooleanHom X Y

/-- `LargeCategory` instance on `MonadicBoolAlgCat`. -/
instance instLargeCategory : LargeCategory.{u} MonadicBoolAlgCat.{u} where
  Hom := Hom; id X := ⟨MonadicBooleanHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `MonadicBoolAlgCat`. -/
instance instConcreteCategory :
    ConcreteCategory MonadicBoolAlgCat.{u} (fun X Y ↦ MonadicBooleanHom X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩

/-- Extract the underlying `MonadicBooleanHom` from a morphism in `MonadicBoolAlgCat`. -/
abbrev Hom.hom {X Y : MonadicBoolAlgCat.{u}} (f : X ⟶ Y) : MonadicBooleanHom X Y :=
  ConcreteCategory.hom (C := MonadicBoolAlgCat.{u}) f

/-- Bundle a `MonadicBooleanHom` as a morphism in `MonadicBoolAlgCat`. -/
abbrev ofHom {X Y : Type u} [MonadicBooleanAlgebra X] [MonadicBooleanAlgebra Y]
    (f : MonadicBooleanHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := MonadicBoolAlgCat.{u}) (X := of X) (Y := of Y) f

/-- Pointwise extensionality for morphisms in `MonadicBoolAlgCat`. -/
@[ext] theorem ext {X Y : MonadicBoolAlgCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- The underlying `MonadicBooleanHom` of `𝟙 X` is `MonadicBooleanHom.id X`. -/
@[simp] theorem hom_id {X : MonadicBoolAlgCat.{u}} : Hom.hom (𝟙 X) = MonadicBooleanHom.id X := rfl

/-- The underlying `MonadicBooleanHom` of `f ≫ g` is `(Hom.hom g).comp (Hom.hom f)`. -/
@[simp] theorem hom_comp {X Y Z : MonadicBoolAlgCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl

/-- Extracting `Hom.hom` from `ofHom f` recovers `f`. -/
@[simp] theorem hom_ofHom {X Y : Type u} [MonadicBooleanAlgebra X] [MonadicBooleanAlgebra Y]
    (f : MonadicBooleanHom X Y) : Hom.hom (ofHom f) = f := rfl

/-- Construct an isomorphism `X ≅ Y` in `MonadicBoolAlgCat` from a `MonadicBooleanEquiv`. -/
@[simps] def Iso.mk {X Y : MonadicBoolAlgCat.{u}} (e : MonadicBooleanEquiv X Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom e.toMonadicBooleanHom
  inv := ConcreteCategory.ofHom e.symm.toMonadicBooleanHom
  hom_inv_id := Hom.ext (MonadicBooleanEquiv.symm_comp_toMonadicBooleanHom e)
  inv_hom_id := Hom.ext (MonadicBooleanEquiv.toMonadicBooleanHom_comp_symm e)

/-- Forgetful functor `MonadicBoolAlgCat ⥤ BoolAlg` forgetting `existsOp`. -/
@[simps] def forgetToBoolAlg : MonadicBoolAlgCat.{u} ⥤ BoolAlg.{u} where
  obj X := BoolAlg.of X; map f := BoolAlg.ofHom (Hom.hom f).toBoundedLatticeHom

/-- `MonadicBoolAlgCat.forgetToBoolAlg` is faithful. -/
instance instFaithfulForgetToBoolAlg : forgetToBoolAlg.{u}.Faithful where
  map_injective h := ext fun x ↦ congrArg (fun g : BoolAlg.of _ ⟶ BoolAlg.of _ ↦ g x) h

/-- `HasForget₂` instance from `MonadicBoolAlgCat` to `BoolAlg`. -/
instance instHasForgetToBoolAlg : HasForget₂ MonadicBoolAlgCat.{u} BoolAlg.{u} where
  forget₂ := forgetToBoolAlg.{u}

end MonadicBoolAlgCat

section FunctionalMonadic

variable {α B : Type*} [CompleteBooleanAlgebra B]
/-- Halmos's functional existential quantifier `(∃ f)(_) := ⨆ x : α, f x` on `α → B`. -/
def functionalExistsOp (f : α → B) : α → B := fun _ ↦ ⨆ x : α, f x

/-- Definitional expansion of `functionalExistsOp`. -/
theorem functionalExistsOp_def (f : α → B) : functionalExistsOp f = fun _ ↦ ⨆ x : α, f x := rfl

/-- Pointwise evaluation of `functionalExistsOp f` at `x` is `⨆ y : α, f y`. -/
@[simp, grind =]
theorem functionalExistsOp_apply (f : α → B) (x : α) : functionalExistsOp f x = ⨆ y : α, f y := rfl

/-- `functionalExistsOp` satisfies `IsMonadicQuantifier` on `α → B`. -/
theorem isMonadicQuantifier_functionalExistsOp :
    IsMonadicQuantifier (functionalExistsOp : (α → B) → α → B) :=
  ⟨funext fun _ ↦ iSup_bot, fun f x ↦ le_iSup f x,
    fun f g ↦ funext fun _ ↦ (iSup_inf_eq f (⨆ y : α, g y)).symm⟩

/-- Halmos's functional `MonadicBooleanAlgebra` on `α → B`, extending `Pi.instBooleanAlgebra`
definitionally. -/
@[instance_reducible] def functionalMonadicBooleanAlgebra : MonadicBooleanAlgebra (α → B) :=
  isMonadicQuantifier_functionalExistsOp.monadicBooleanAlgebra

/-- `functionalExistsOp` fixes `Function.const α b` for any domain `α`. -/
theorem functionalExistsOp_const (b : B) :
    functionalExistsOp (Function.const α b) = Function.const α b :=
  funext fun x ↦ have : Nonempty α := ⟨x⟩; iSup_const

end FunctionalMonadic

/-! ### Henkin–Monk–Tarski's cylindric Boolean algebras and `CylindricBoolAlgCat` -/

/-- An *`I`-dimensional diagonal-free cylindric Boolean algebra* is a Boolean algebra `B` equipped
with an `I`-indexed family of pairwise commuting monadic existential cylindrifications. -/
class DiagFreeCylindricBooleanAlgebra (I B : Type*) extends BooleanAlgebra B where
  /-- Coordinate existential cylindrifications `∃_i : B → B`. -/
  cylOp : I → B → B
  /-- Normalization: `cylOp i ⊥ = ⊥`. -/
  cylOp_bot : ∀ i : I, cylOp i ⊥ = ⊥
  /-- Extensiveness: `a ≤ cylOp i a`. -/
  le_cylOp : ∀ (i : I) (a : B), a ≤ cylOp i a
  /-- Quasi-multiplicativity: `cylOp i (a ⊓ cylOp i b) = cylOp i a ⊓ cylOp i b`. -/
  cylOp_inf_cylOp : ∀ (i : I) (a b : B), cylOp i (a ⊓ cylOp i b) = cylOp i a ⊓ cylOp i b
  /-- Pairwise commutation: `cylOp i (cylOp k a) = cylOp k (cylOp i a)`. -/
  cylOp_comm : ∀ (i k : I) (a : B), cylOp i (cylOp k a) = cylOp k (cylOp i a)
export DiagFreeCylindricBooleanAlgebra (cylOp cylOp_bot le_cylOp cylOp_inf_cylOp cylOp_comm)
attribute [simp, grind =] cylOp_bot cylOp_inf_cylOp
/-- The `i`-th coordinate `MonadicBooleanAlgebra` reduct of a `DiagFreeCylindricBooleanAlgebra`,
sharing `toBooleanAlgebra` definitionally. -/
@[instance_reducible] def DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra {I B : Type*}
    [DiagFreeCylindricBooleanAlgebra I B] (i : I) : MonadicBooleanAlgebra B where
  existsOp := cylOp i; existsOp_bot := cylOp_bot i
  le_existsOp := le_cylOp i; existsOp_inf_existsOp := cylOp_inf_cylOp i

/-- Construct a `DiagFreeCylindricBooleanAlgebra` from pairwise commuting `IsMonadicQuantifier`
operators, sharing `BooleanAlgebra B` definitionally. -/
@[instance_reducible] def DiagFreeCylindricBooleanAlgebra.ofIsMonadicQuantifier {I B : Type*}
    [BooleanAlgebra B] (c : I → B → B) (hc : ∀ i, IsMonadicQuantifier (c i))
    (hcomm : ∀ i k a, c i (c k a) = c k (c i a)) : DiagFreeCylindricBooleanAlgebra I B where
  cylOp := c; cylOp_bot i := (hc i).1; le_cylOp i := (hc i).2.1
  cylOp_inf_cylOp i := (hc i).2.2; cylOp_comm := hcomm

section DiagFreeCylindricCalculus

variable {I B : Type*} [DiagFreeCylindricBooleanAlgebra I B]
/-- Coordinate universal cylindrification `∀_i a := (∃_i aᶜ)ᶜ`. -/
def univCylOp (i : I) (a : B) : B := (cylOp i aᶜ)ᶜ

/-- Definitional expansion of `univCylOp`. -/
theorem univCylOp_def (i : I) (a : B) : univCylOp i a = (cylOp i aᶜ)ᶜ := rfl

/-- Idempotence of `cylOp i`: `cylOp i (cylOp i a) = cylOp i a`. -/
@[simp, grind =] theorem cylOp_idem (i : I) (a : B) : cylOp i (cylOp i a) = cylOp i a :=
  @existsOp_idem B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a

/-- Monotonicity of `cylOp i`. -/
theorem cylOp_mono (i : I) : Monotone (cylOp i : B → B) :=
  @existsOp_mono B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)

/-- `cylOp i ⊤ = ⊤`. -/
@[simp] theorem cylOp_top (i : I) : cylOp i (⊤ : B) = ⊤ :=
  @existsOp_top B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)

/-- Finite additivity of `cylOp i`: `cylOp i (a ⊔ b) = cylOp i a ⊔ cylOp i b`. -/
@[simp, grind =] theorem cylOp_sup (i : I) (a b : B) : cylOp i (a ⊔ b) = cylOp i a ⊔ cylOp i b :=
  @existsOp_sup B (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) a b

end DiagFreeCylindricCalculus

/-- An *`I`-dimensional cylindric Boolean algebra* (Henkin–Monk–Tarski) expands a
`DiagFreeCylindricBooleanAlgebra` by diagonal elements `diag : I → I → B` obeying symmetry,
self-diagonal universality, off-diagonal transitivity, and off-diagonal complement disjointness. -/
class CylindricBooleanAlgebra (I B : Type*) extends DiagFreeCylindricBooleanAlgebra I B where
  /-- Diagonal elements `δ_{i,k} : B`. -/
  diag : I → I → B
  /-- Symmetry: `diag i k = diag k i`. -/
  diag_symm : ∀ i k : I, diag i k = diag k i
  /-- Self-diagonal identity: `diag i i = ⊤`. -/
  diag_self : ∀ i : I, diag i i = ⊤
  /-- Off-diagonal cylindric transitivity: `cylOp k (diag i k ⊓ diag k l) = diag i l` for
  `i ≠ k` and `l ≠ k`. -/
  cylOp_diag_inf_diag : ∀ {i k l : I}, i ≠ k → l ≠ k → cylOp k (diag i k ⊓ diag k l) = diag i l
  /-- Off-diagonal complement disjointness: when `i ≠ k`,
  `cylOp i (diag i k ⊓ a) ⊓ cylOp i (diag i k ⊓ aᶜ) = ⊥`. -/
  cylOp_diag_inf_inf_cylOp_diag_inf_compl :
    ∀ {i k : I}, i ≠ k → ∀ a : B, cylOp i (diag i k ⊓ a) ⊓ cylOp i (diag i k ⊓ aᶜ) = ⊥
export CylindricBooleanAlgebra
  (diag diag_symm diag_self cylOp_diag_inf_diag cylOp_diag_inf_inf_cylOp_diag_inf_compl)
attribute [simp, grind =] diag_self

section CylindricSubstitution

variable {I B : Type*} [CylindricBooleanAlgebra I B]
/-- Uniform algebraic substitution `s_k^i(a) := ∃_i (δ_{i,k} ⊓ a)` (free of `[DecidableEq I]`). -/
def cylSubst (i k : I) (a : B) : B := cylOp i (diag i k ⊓ a)

/-- Definitional expansion of `cylSubst`. -/
theorem cylSubst_def (i k : I) (a : B) : cylSubst i k a = cylOp i (diag i k ⊓ a) := rfl

/-- Self-substitution simplifies to `cylOp i a`: `cylSubst i i a = cylOp i a`. -/
@[simp] theorem cylSubst_self (i : I) (a : B) : cylSubst i i a = cylOp i a := by
  rw [cylSubst, diag_self, top_inf_eq]

end CylindricSubstitution

/-- A homomorphism of `I`-dimensional cylindric Boolean algebras is a bounded lattice homomorphism
preserving every `cylOp i` and every `diag i k`. -/
structure CylindricBooleanHom (I A B : Type*) [CylindricBooleanAlgebra I A]
    [CylindricBooleanAlgebra I B] extends BoundedLatticeHom A B where
  /-- Preservation of `cylOp i`. -/
  map_cylOp' : ∀ (i : I) (a : A), toFun (cylOp i a) = cylOp i (toFun a)
  /-- Preservation of `diag i k`. -/
  map_diag' : ∀ i k : I, toFun (diag i k) = diag i k

namespace CylindricBooleanHom

variable {I A B C D : Type*} [CylindricBooleanAlgebra I A] [CylindricBooleanAlgebra I B]
  [CylindricBooleanAlgebra I C] [CylindricBooleanAlgebra I D]
/-- `FunLike` instance for `CylindricBooleanHom`. -/
instance instFunLike : FunLike (CylindricBooleanHom I A B) A B where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by cases f; cases g; congr; exact BoundedLatticeHom.ext (congrFun h)

/-- `BoundedLatticeHomClass` instance for `CylindricBooleanHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (CylindricBooleanHom I A B) A B where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'; map_top f := f.map_top'; map_bot f := f.map_bot'

/-- Pointwise extensionality for `CylindricBooleanHom`. -/
@[ext] theorem ext {f g : CylindricBooleanHom I A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toBoundedLatticeHom` to `A → B` agrees with `f`. -/
@[simp] theorem coe_toBoundedLatticeHom (f : CylindricBooleanHom I A B) :
    (f.toBoundedLatticeHom : A → B) = f := rfl

/-- Applying `f.toBoundedLatticeHom` to `a` agrees with `f a`. -/
@[simp] theorem toBoundedLatticeHom_apply (f : CylindricBooleanHom I A B) (a : A) :
    f.toBoundedLatticeHom a = f a := rfl

/-- Every `CylindricBooleanHom` commutes with `cylOp i`. -/
@[simp, grind =] theorem map_cylOp (f : CylindricBooleanHom I A B) (i : I) (a : A) :
    f (cylOp i a) = cylOp i (f a) := f.map_cylOp' i a

/-- Every `CylindricBooleanHom` preserves `diag i k`. -/
@[simp, grind =] theorem map_diag (f : CylindricBooleanHom I A B) (i k : I) :
    f (diag i k) = diag i k := f.map_diag' i k

/-- Project a `CylindricBooleanHom` to a `MonadicBooleanHom` on the `i`-th coordinate reducts. -/
def toMonadicBooleanHom (f : CylindricBooleanHom I A B) (i : I) :
    @MonadicBooleanHom A B
      (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)
      (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) :=
  @MonadicBooleanHom.mk A B
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)
    (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i)
    f.toBoundedLatticeHom (f.map_cylOp' i)

variable (I A) in
/-- Identity `CylindricBooleanHom` on `A`. -/
protected def id : CylindricBooleanHom I A A :=
  ⟨BoundedLatticeHom.id A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Coercing `CylindricBooleanHom.id I A` to `A → A` is `_root_.id`. -/
@[simp] theorem coe_id : (CylindricBooleanHom.id I A : A → A) = _root_.id := rfl

/-- Evaluating `CylindricBooleanHom.id I A` at `a` returns `a`. -/
@[simp] theorem id_apply (a : A) : CylindricBooleanHom.id I A a = a := rfl

/-- Composition of `CylindricBooleanHom`s. -/
def comp (g : CylindricBooleanHom I B C) (f : CylindricBooleanHom I A B) :
    CylindricBooleanHom I A C :=
  ⟨g.toBoundedLatticeHom.comp f.toBoundedLatticeHom,
    fun i a ↦ by change g (f (cylOp i a)) = cylOp i (g (f a)); rw [map_cylOp, map_cylOp],
    fun i k ↦ by change g (f (diag i k)) = diag i k; rw [map_diag, map_diag]⟩

/-- Coercing `g.comp f` to `A → C` is `g ∘ f`. -/
@[simp] theorem coe_comp (g : CylindricBooleanHom I B C) (f : CylindricBooleanHom I A B) :
    (g.comp f : A → C) = g ∘ f := rfl

/-- Applying `g.comp f` to `a` yields `g (f a)`. -/
@[simp] theorem comp_apply (g : CylindricBooleanHom I B C) (f : CylindricBooleanHom I A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Composition of `CylindricBooleanHom`s is associative. -/
@[simp] theorem comp_assoc (h : CylindricBooleanHom I C D) (g : CylindricBooleanHom I B C)
    (f : CylindricBooleanHom I A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `CylindricBooleanHom.comp`. -/
@[simp] theorem comp_id (f : CylindricBooleanHom I A B) : f.comp (CylindricBooleanHom.id I A) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for `CylindricBooleanHom.comp`. -/
@[simp] theorem id_comp (f : CylindricBooleanHom I A B) : (CylindricBooleanHom.id I B).comp f = f :=
  ext fun _ ↦ rfl

end CylindricBooleanHom

export CylindricBooleanHom (map_cylOp map_diag)
/-- An equivalence of `I`-dimensional cylindric Boolean algebras is an order isomorphism preserving
every `cylOp i` and every `diag i k`. -/
structure CylindricBooleanEquiv (I A B : Type*) [CylindricBooleanAlgebra I A]
    [CylindricBooleanAlgebra I B] extends A ≃o B where
  /-- Preservation of `cylOp i`. -/
  map_cylOp' : ∀ (i : I) (a : A), toFun (cylOp i a) = cylOp i (toFun a)
  /-- Preservation of `diag i k`. -/
  map_diag' : ∀ i k : I, toFun (diag i k) = diag i k

namespace CylindricBooleanEquiv

variable {I A B C : Type*} [CylindricBooleanAlgebra I A] [CylindricBooleanAlgebra I B]
  [CylindricBooleanAlgebra I C]
/-- `EquivLike` instance for `CylindricBooleanEquiv`. -/
instance instEquivLike : EquivLike (CylindricBooleanEquiv I A B) A B where
  coe e := e.toRelIso; inv e := e.toRelIso.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact OrderIso.ext h₁

/-- `OrderIsoClass` instance for `CylindricBooleanEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (CylindricBooleanEquiv I A B) A B where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Pointwise extensionality for `CylindricBooleanEquiv`. -/
@[ext] theorem ext {e₁ e₂ : CylindricBooleanEquiv I A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toRelIso` to `A → B` agrees with `e`. -/
@[simp] theorem coe_toRelIso (e : CylindricBooleanEquiv I A B) : (e.toRelIso : A → B) = e := rfl

/-- Applying `e.toRelIso` to `a` agrees with `e a`. -/
@[simp] theorem toRelIso_apply (e : CylindricBooleanEquiv I A B) (a : A) : e.toRelIso a = e a := rfl

/-- Every `CylindricBooleanEquiv` commutes with `cylOp i`. -/
@[simp, grind =] theorem map_cylOp (e : CylindricBooleanEquiv I A B) (i : I) (a : A) :
    e (cylOp i a) = cylOp i (e a) := e.map_cylOp' i a

/-- Every `CylindricBooleanEquiv` preserves `diag i k`. -/
@[simp, grind =] theorem map_diag (e : CylindricBooleanEquiv I A B) (i k : I) :
    e (diag i k) = diag i k := e.map_diag' i k

/-- View a `CylindricBooleanEquiv` as a `CylindricBooleanHom`. -/
def toCylindricBooleanHom (e : CylindricBooleanEquiv I A B) : CylindricBooleanHom I A B :=
  ⟨OrderIso.toBoundedLatticeHom e.toRelIso, e.map_cylOp, e.map_diag⟩

/-- Coercing `e.toCylindricBooleanHom` to `A → B` agrees with `e`. -/
@[simp] theorem coe_toCylindricBooleanHom (e : CylindricBooleanEquiv I A B) :
    (e.toCylindricBooleanHom : A → B) = e := rfl

/-- Applying `e.toCylindricBooleanHom` to `a` agrees with `e a`. -/
@[simp] theorem toCylindricBooleanHom_apply (e : CylindricBooleanEquiv I A B) (a : A) :
    e.toCylindricBooleanHom a = e a := rfl

variable (I A) in
/-- Identity `CylindricBooleanEquiv` on `A`. -/
def refl : CylindricBooleanEquiv I A A := ⟨OrderIso.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Applying `CylindricBooleanEquiv.refl I A` to `a` returns `a`. -/
@[simp] theorem refl_apply (a : A) : refl I A a = a := rfl

/-- Inverse of a `CylindricBooleanEquiv`. -/
def symm (e : CylindricBooleanEquiv I A B) : CylindricBooleanEquiv I B A :=
  ⟨e.toRelIso.symm,
    fun i b ↦ e.toRelIso.injective <| by
      have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
      change e (e.toRelIso.symm (cylOp i b)) = e (cylOp i (e.toRelIso.symm b))
      rw [hb, e.map_cylOp, hb],
    fun i k ↦ e.toRelIso.injective <| by
      have hb : ∀ y : B, e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply
      change e (e.toRelIso.symm (diag i k)) = e (diag i k)
      rw [hb, e.map_diag]⟩

/-- Applying `e` to `e.symm b` yields `b`. -/
@[simp] theorem apply_symm_apply (e : CylindricBooleanEquiv I A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Applying `e.symm` to `e a` yields `a`. -/
@[simp] theorem symm_apply_apply (e : CylindricBooleanEquiv I A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Double inversion `e.symm.symm` equals `e`. -/
@[simp] theorem symm_symm (e : CylindricBooleanEquiv I A B) : e.symm.symm = e := rfl

/-- The underlying order isomorphism of `e.symm` is `e.toRelIso.symm`. -/
@[simp] theorem toRelIso_symm (e : CylindricBooleanEquiv I A B) :
    e.symm.toRelIso = e.toRelIso.symm := rfl

/-- Composition of `CylindricBooleanEquiv`s. -/
def trans (e₁ : CylindricBooleanEquiv I A B) (e₂ : CylindricBooleanEquiv I B C) :
    CylindricBooleanEquiv I A C :=
  ⟨e₁.toRelIso.trans e₂.toRelIso,
    fun i a ↦ by change e₂ (e₁ (cylOp i a)) = cylOp i (e₂ (e₁ a)); rw [e₁.map_cylOp, e₂.map_cylOp],
    fun i k ↦ by change e₂ (e₁ (diag i k)) = diag i k; rw [e₁.map_diag, e₂.map_diag]⟩

/-- Applying `e₁.trans e₂` to `a` yields `e₂ (e₁ a)`. -/
@[simp] theorem trans_apply (e₁ : CylindricBooleanEquiv I A B) (e₂ : CylindricBooleanEquiv I B C)
    (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Applying `(e₁.trans e₂).symm` to `c` yields `e₁.symm (e₂.symm c)`. -/
@[simp] theorem symm_trans_apply (e₁ : CylindricBooleanEquiv I A B)
    (e₂ : CylindricBooleanEquiv I B C) (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Left inverse composition for `toCylindricBooleanHom`. -/
@[simp] theorem symm_comp_toCylindricBooleanHom (e : CylindricBooleanEquiv I A B) :
    e.symm.toCylindricBooleanHom.comp e.toCylindricBooleanHom = CylindricBooleanHom.id I A :=
  CylindricBooleanHom.ext e.symm_apply_apply

/-- Right inverse composition for `toCylindricBooleanHom`. -/
@[simp] theorem toCylindricBooleanHom_comp_symm (e : CylindricBooleanEquiv I A B) :
    e.toCylindricBooleanHom.comp e.symm.toCylindricBooleanHom = CylindricBooleanHom.id I B :=
  CylindricBooleanHom.ext e.apply_symm_apply

end CylindricBooleanEquiv

/-- The bundled category `CylindricBoolAlgCat I` of `I`-dimensional cylindric Boolean algebras. -/
structure CylindricBoolAlgCat (I : Type v) : Type (max (u + 1) v) where
  /-- Bundle a carrier and `CylindricBooleanAlgebra I` instance into `CylindricBoolAlgCat I`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `CylindricBooleanAlgebra I` instance on `carrier`. -/
  [str : CylindricBooleanAlgebra I carrier]
attribute [instance] CylindricBoolAlgCat.str

namespace CylindricBoolAlgCat

/-- Coercion from `CylindricBoolAlgCat I` to `Type u`. -/
instance instCoeSort (I : Type v) : CoeSort (CylindricBoolAlgCat.{u, v} I) (Type u) :=
  ⟨CylindricBoolAlgCat.carrier⟩
attribute [coe] CylindricBoolAlgCat.carrier
/-- Morphisms in `CylindricBoolAlgCat I`, wrapping `CylindricBooleanHom`. -/
@[ext] structure Hom {I : Type v} (X Y : CylindricBoolAlgCat.{u, v} I) : Type u where
  /-- Wrap a `CylindricBooleanHom` into `CylindricBoolAlgCat.Hom`. -/
  mk ::
  /-- Underlying `CylindricBooleanHom`. -/
  hom' : CylindricBooleanHom I X Y

/-- `Category` instance on `CylindricBoolAlgCat I`. -/
instance instCategory (I : Type v) :
    Category.{u, max (u + 1) v} (CylindricBoolAlgCat.{u, v} I) where
  Hom := Hom; id X := ⟨CylindricBooleanHom.id I X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `CylindricBoolAlgCat I`. -/
instance instConcreteCategory (I : Type v) :
    ConcreteCategory.{u} (CylindricBoolAlgCat.{u, v} I)
      (fun X Y ↦ CylindricBooleanHom I X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩

/-- Extract the underlying `CylindricBooleanHom` from a morphism in `CylindricBoolAlgCat I`. -/
abbrev Hom.hom {I : Type v} {X Y : CylindricBoolAlgCat.{u, v} I} (f : X ⟶ Y) :
    CylindricBooleanHom I X Y := ConcreteCategory.hom (C := CylindricBoolAlgCat.{u, v} I) f

/-- Bundle a `CylindricBooleanHom` as a morphism in `CylindricBoolAlgCat I`. -/
abbrev ofHom {I : Type v} {X Y : Type u} [CylindricBooleanAlgebra I X]
    [CylindricBooleanAlgebra I Y] (f : CylindricBooleanHom I X Y) :
    of (I := I) X ⟶ of (I := I) Y :=
  ConcreteCategory.ofHom (C := CylindricBoolAlgCat.{u, v} I)
    (X := of (I := I) X) (Y := of (I := I) Y) f

/-- Pointwise extensionality for morphisms in `CylindricBoolAlgCat I`. -/
@[ext] theorem ext {I : Type v} {X Y : CylindricBoolAlgCat.{u, v} I} {f g : X ⟶ Y}
    (w : ∀ x : X, f x = g x) : f = g := ConcreteCategory.hom_ext _ _ w

/-- The underlying `CylindricBooleanHom` of `𝟙 X` is `CylindricBooleanHom.id I X`. -/
@[simp] theorem hom_id {I : Type v} {X : CylindricBoolAlgCat.{u, v} I} :
    Hom.hom (𝟙 X) = CylindricBooleanHom.id I X := rfl

/-- The underlying `CylindricBooleanHom` of `f ≫ g` is `(Hom.hom g).comp (Hom.hom f)`. -/
@[simp] theorem hom_comp {I : Type v} {X Y Z : CylindricBoolAlgCat.{u, v} I}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl

/-- Extracting `Hom.hom` from `ofHom f` recovers `f`. -/
@[simp] theorem hom_ofHom {I : Type v} {X Y : Type u} [CylindricBooleanAlgebra I X]
    [CylindricBooleanAlgebra I Y] (f : CylindricBooleanHom I X Y) : Hom.hom (ofHom f) = f := rfl

/-- Construct an isomorphism `X ≅ Y` in `CylindricBoolAlgCat I` from a `CylindricBooleanEquiv`. -/
@[simps] def Iso.mk {I : Type v} {X Y : CylindricBoolAlgCat.{u, v} I}
    (e : CylindricBooleanEquiv I X Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom e.toCylindricBooleanHom
  inv := ConcreteCategory.ofHom e.symm.toCylindricBooleanHom
  hom_inv_id := Hom.ext (CylindricBooleanEquiv.symm_comp_toCylindricBooleanHom e)
  inv_hom_id := Hom.ext (CylindricBooleanEquiv.toCylindricBooleanHom_comp_symm e)

/-- Forgetful functor `CylindricBoolAlgCat I ⥤ BoolAlg`. -/
@[simps] def forgetToBoolAlg {I : Type v} : CylindricBoolAlgCat.{u, v} I ⥤ BoolAlg.{u} where
  obj X := BoolAlg.of X; map f := BoolAlg.ofHom (Hom.hom f).toBoundedLatticeHom

/-- `CylindricBoolAlgCat.forgetToBoolAlg` is faithful. -/
instance instFaithfulForgetToBoolAlg (I : Type v) :
    (forgetToBoolAlg.{u, v} (I := I)).Faithful where
  map_injective h := ext fun x ↦ congrArg (fun g : BoolAlg.of _ ⟶ BoolAlg.of _ ↦ g x) h

/-- `HasForget₂` instance from `CylindricBoolAlgCat I` to `BoolAlg`. -/
instance instHasForgetToBoolAlg (I : Type v) :
    HasForget₂ (CylindricBoolAlgCat.{u, v} I) BoolAlg.{u} where
  forget₂ := forgetToBoolAlg.{u, v}

/-- Coordinate reduct forgetful functor `CylindricBoolAlgCat I ⥤ MonadicBoolAlgCat`. -/
def forgetToMonadicBoolAlgCat {I : Type v} (i : I) :
    CylindricBoolAlgCat.{u, v} I ⥤ MonadicBoolAlgCat.{u} where
  obj X := { carrier := X, str := DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i }
  map f := ⟨(Hom.hom f).toMonadicBooleanHom i⟩

/-- `CylindricBoolAlgCat.forgetToMonadicBoolAlgCat i` is faithful. -/
instance instFaithfulForgetToMonadicBoolAlgCat {I : Type v} (i : I) :
    (forgetToMonadicBoolAlgCat.{u, v} i).Faithful where
  map_injective h := ext fun x ↦
    congrArg (fun g : (forgetToMonadicBoolAlgCat.{u, v} i).obj _ ⟶
      (forgetToMonadicBoolAlgCat.{u, v} i).obj _ ↦ g x) h

/-- Composing `forgetToMonadicBoolAlgCat i` with `MonadicBoolAlgCat.forgetToBoolAlg` yields
`CylindricBoolAlgCat.forgetToBoolAlg`. -/
theorem forgetToMonadicBoolAlgCat_comp_forgetToBoolAlg {I : Type v} (i : I) :
    forgetToMonadicBoolAlgCat.{u, v} i ⋙ MonadicBoolAlgCat.forgetToBoolAlg.{u} =
      forgetToBoolAlg.{u, v} := rfl

end CylindricBoolAlgCat

section SetCylindric

/-- Tarski's set-theoretic `i`-th coordinate cylindrification on `Set (I → α)`. -/
def setCylOp {I α : Type*} (i : I) (S : Set (I → α)) : Set (I → α) :=
  {f | ∃ g ∈ S, ∀ j, j ≠ i → f j = g j}

/-- Definitional expansion of `setCylOp`. -/
theorem setCylOp_def {I α : Type*} (i : I) (S : Set (I → α)) :
    setCylOp i S = {f | ∃ g ∈ S, ∀ j, j ≠ i → f j = g j} := rfl

/-- Membership in `setCylOp i S` means agreement off coordinate `i` with some `g ∈ S`. -/
@[grind =] theorem mem_setCylOp {I α : Type*} {i : I} {S : Set (I → α)} {f : I → α} :
    f ∈ setCylOp i S ↔ ∃ g ∈ S, ∀ j, j ≠ i → f j = g j := Iff.rfl

/-- Tarski's set-theoretic `(i, k)`-diagonal `{f : I → α | f i = f k}` in `Set (I → α)`. -/
def setDiag {I α : Type*} (i k : I) : Set (I → α) := {f | f i = f k}

/-- Definitional expansion of `setDiag`. -/
theorem setDiag_def {I α : Type*} (i k : I) : setDiag (α := α) i k = {f | f i = f k} := rfl

/-- Membership in `setDiag i k` holds if and only if `f i = f k`. -/
@[simp, grind =] theorem mem_setDiag {I α : Type*} {i k : I} {f : I → α} :
    f ∈ setDiag i k ↔ f i = f k := Iff.rfl

/-- Tarski's set-theoretic `CylindricBooleanAlgebra` structure on `Set (I → α)`. -/
@[instance_reducible]
def setCylindricBooleanAlgebra (I α : Type*) : CylindricBooleanAlgebra I (Set (I → α)) where
  cylOp := setCylOp
  cylOp_bot _ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hg, _⟩ ↦ hg
  le_cylOp _ _ f hf := ⟨f, hf, fun _ _ ↦ rfl⟩
  cylOp_inf_cylOp i S T := Set.ext fun _ ↦
    ⟨fun ⟨g, ⟨hgS, h, hhT, hgh⟩, hfg⟩ ↦
        ⟨⟨g, hgS, hfg⟩, ⟨h, hhT, fun j hj ↦ (hfg j hj).trans (hgh j hj)⟩⟩,
      fun ⟨⟨g, hgS, hfg⟩, ⟨h, hhT, hfh⟩⟩ ↦
        ⟨g, ⟨hgS, h, hhT, fun j hj ↦ (hfg j hj).symm.trans (hfh j hj)⟩, hfg⟩⟩
  cylOp_comm i k S := by
    classical
    suffices hsub : ∀ i' k' : I, setCylOp i' (setCylOp k' S) ⊆ setCylOp k' (setCylOp i' S) from
      Set.Subset.antisymm (hsub i k) (hsub k i)
    rintro i' k' f ⟨g, ⟨h, hhS, hgh⟩, hfg⟩
    by_cases hik : i' = k'
    · subst hik; exact ⟨h, ⟨h, hhS, fun _ _ ↦ rfl⟩, fun j hj ↦ (hfg j hj).trans (hgh j hj)⟩
    · refine ⟨Function.update f k' (h k'), ⟨h, hhS, fun j hj ↦ ?_⟩,
        fun j hj ↦ (Function.update_of_ne hj _ f).symm⟩
      by_cases hjk : j = k'
      · subst hjk; exact Function.update_self j (h j) f
      · rw [Function.update_of_ne hjk]; exact (hfg j hj).trans (hgh j hjk)
  diag := setDiag
  diag_symm _ _ := Set.ext fun _ ↦ eq_comm
  diag_self _ := Set.eq_univ_of_forall fun _ ↦ rfl
  cylOp_diag_inf_diag {i k l} hik hlk := by
    classical
    ext f; simp only [Set.mem_inter_iff, mem_setCylOp, mem_setDiag]
    refine ⟨fun ⟨g, ⟨hgik, hgkl⟩, hfg⟩ ↦
        (hfg i hik).trans (hgik.trans (hgkl.trans (hfg l hlk).symm)),
      fun hfil ↦ ⟨Function.update f k (f i), ⟨?_, ?_⟩,
        fun j hj ↦ (Function.update_of_ne hj _ f).symm⟩⟩
    · rw [Function.update_of_ne hik, Function.update_self]
    · rw [Function.update_self, Function.update_of_ne hlk, hfil]
  cylOp_diag_inf_inf_cylOp_diag_inf_compl {i k} hik S :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨g₁, ⟨hg₁eq, hg₁S⟩, hfg₁⟩,
        ⟨g₂, ⟨hg₂eq, hg₂nS⟩, hfg₂⟩⟩ ↦ by
      have hg : g₁ = g₂ := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji
          exact hg₁eq.trans ((hfg₁ k hik.symm).symm.trans ((hfg₂ k hik.symm).trans hg₂eq.symm))
        · exact (hfg₁ j hji).symm.trans (hfg₂ j hji)
      exact hg₂nS (hg ▸ hg₁S)

/-- Coordinate truth cylinder `{f : I → Bool | f i = true}` in `Set (I → Bool)`. -/
def setCoordTrue (I : Type*) (i : I) : Set (I → Bool) := {f | f i = true}

/-- Definitional expansion of `setCoordTrue`. -/
theorem setCoordTrue_def (I : Type*) (i : I) : setCoordTrue I i = {f | f i = true} := rfl

/-- Membership in `setCoordTrue I i` holds if and only if `f i = true`. -/
@[simp, grind =] theorem mem_setCoordTrue {I : Type*} {i : I} {f : I → Bool} :
    f ∈ setCoordTrue I i ↔ f i = true := Iff.rfl

/-- Complement of `setCoordTrue I i` in `Set (I → Bool)`. -/
theorem compl_setCoordTrue (I : Type*) (i : I) :
    (setCoordTrue I i)ᶜ = {f : I → Bool | f i = false} := by ext f; simp

section LocalSetCylindric

attribute [local instance] setCylindricBooleanAlgebra
/-- Self-substitution at `i` of `setCoordTrue I i` in `Set (I → Bool)` equals `⊤`. -/
theorem cylSubst_self_setCoordTrue (I : Type*) (i : I) :
    cylSubst i i (setCoordTrue I i) = ⊤ := by
  classical
  rw [cylSubst_self]
  exact Set.eq_univ_of_forall fun f ↦
    ⟨Function.update f i true, mem_setCoordTrue.mpr (Function.update_self i true f),
      fun j hj ↦ (Function.update_of_ne hj true f).symm⟩

/-- Self-substitution at `i` of `{f : I → Bool | f i = false}` in `Set (I → Bool)` equals `⊤`. -/
theorem cylSubst_self_setCoordFalse (I : Type*) (i : I) :
    cylSubst i i {f : I → Bool | f i = false} = ⊤ := by
  classical
  rw [cylSubst_self]
  exact Set.eq_univ_of_forall fun f ↦
    ⟨Function.update f i false, Function.update_self i false f,
      fun j hj ↦ (Function.update_of_ne hj false f).symm⟩

end LocalSetCylindric

end SetCylindric

/-! ### Nontrivial positive and negative witnesses -/

section ConcreteWitnesses

/-- Positive non-vacuity witness: on the nontrivial Boolean algebra `Bool → Bool`,
`fun f _ ↦ f true ⊔ f false` satisfies `IsMonadicQuantifier` and is distinct from `_root_.id`. -/
theorem exists_nontrivial_isMonadicQuantifier :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (c : B → B) (_ : c ≠ _root_.id),
      IsMonadicQuantifier c := by
  refine ⟨Bool → Bool, inferInstance, inferInstance, fun f _ ↦ f true ⊔ f false, fun h ↦ ?_,
    ⟨rfl, fun f b ↦ by cases b <;> [exact le_sup_right; exact le_sup_left],
      fun f g ↦ funext fun _ ↦ (inf_sup_right (f true) (f false) (g true ⊔ g false)).symm⟩⟩
  exact Bool.false_ne_true (congrFun (congrFun h _root_.id) false).symm

/-- Negative non-tautology witness: on the nontrivial Boolean algebra `Bool → Bool`, Boolean
complementation `compl` fails `IsMonadicQuantifier`. -/
theorem exists_nontrivial_not_isMonadicQuantifier :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (c : B → B),
      ¬ IsMonadicQuantifier c :=
  ⟨Bool → Bool, inferInstance, inferInstance, compl, fun hc ↦
    Bool.false_ne_true (congrFun hc.1 true).symm⟩

/-- Positive `2`-dimensional (`Fin 2`) non-vacuity witness for `CylindricBooleanAlgebra`:
`Set (Fin 2 → Bool)` equipped with `setCylindricBooleanAlgebra` is a nontrivial cylindric Boolean
algebra with distinct coordinate cylindrifications and a nonempty proper off-diagonal. -/
theorem exists_nontrivial_cylindricBooleanAlgebra :
    ∃ (B : Type) (_ : Nontrivial B) (inst : CylindricBooleanAlgebra (Fin 2) B)
      (_ : @cylOp (Fin 2) B inst.toDiagFreeCylindricBooleanAlgebra 0 ≠
        @cylOp (Fin 2) B inst.toDiagFreeCylindricBooleanAlgebra 1)
      (_ : @diag (Fin 2) B inst 0 1 ≠ ⊥),
      @diag (Fin 2) B inst 0 1 ≠ ⊤ := by
  let inst := setCylindricBooleanAlgebra (Fin 2) Bool
  refine ⟨Set (Fin 2 → Bool), inferInstance, inst, fun h ↦ ?_,
    Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ false, rfl⟩, fun htop ↦ ?_⟩
  · have hEq : setCylOp (0 : Fin 2) (setCoordTrue (Fin 2) 0) =
        setCylOp (1 : Fin 2) (setCoordTrue (Fin 2) 0) := congrFun h (setCoordTrue (Fin 2) 0)
    have hmem : (fun _ : Fin 2 ↦ false) ∈ setCylOp (0 : Fin 2) (setCoordTrue (Fin 2) 0) :=
      ⟨fun i ↦ if i = 0 then true else false, rfl, fun j hj ↦
        (ite_eq_right_iff.mpr fun hc ↦ absurd hc hj).symm⟩
    rw [hEq] at hmem; obtain ⟨g, hg0, hfg⟩ := hmem
    exact Bool.false_ne_true ((hfg 0 (by decide)).trans hg0)
  · have hEq : setDiag (0 : Fin 2) 1 = (Set.univ : Set (Fin 2 → Bool)) := htop
    have hmem : (fun i : Fin 2 ↦ if i = 0 then true else false) ∈ setDiag (0 : Fin 2) 1 := by
      rw [hEq]; trivial
    exact Bool.false_ne_true hmem.symm

end ConcreteWitnesses
