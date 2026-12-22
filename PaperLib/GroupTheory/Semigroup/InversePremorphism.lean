module

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import Mathlib.Algebra.Order.Group.Opposite

/-!
# Opposite Inverse Semigroups, Premorphisms, and Gould–Hollings Globalization

This module develops opposite inverse semigroups and the left-composition symmetric inverse monoid
`(PartialPerm X)ᵐᵒᵖ`, premorphisms and strong premorphisms between inverse semigroups, injective
pullbacks and subset restrictions of partial bijections, and the Gould–Hollings globalization
theorem for partial actions of inverse semigroups on sets.

## Main declarations

- `InverseSemigroup.instMulOpposite`, `InverseSemigroup.mem_idempotents_op_iff`,
  `InverseSemigroup.naturalLE_op_iff`, `InverseSemigroup.areCompatible_op_iff`,
  `InverseSemigroup.isCompatibleSet_unop_image_iff`.
- `InverseSemigroup.PartialPerm.instSupSetMulOpposite`,
  `InverseSemigroup.PartialPerm.instPseudogroupMulOpposite`,
  `InverseSemigroup.PartialPerm.graph`, `InverseSemigroup.PartialPerm.isLUB_iff_graph_eq`,
  `InverseSemigroup.PartialPerm.exists_isLUB_iff_isCompatibleSet`,
  `InverseSemigroup.PartialPerm.isLUB_mulOpposite_iff_graph_eq`,
  `InverseSemigroup.PartialPerm.exists_isLUB_mulOpposite_iff_isCompatibleSet`.
- `InverseSemigroup.IsPremorphism`, `InverseSemigroup.IsPremorphism.map_mem_idempotents`,
  `InverseSemigroup.IsPremorphism.mul_star_self_le`,
  `InverseSemigroup.IsPremorphism.star_mul_self_le`,
  `InverseSemigroup.IsStrongPremorphism`, `InverseSemigroup.IsPremorphism.mono_tfae`.
- `InverseSemigroup.PartialPerm.pullbackInj`, `InverseSemigroup.PartialPerm.pullbackInjOp`,
  `InverseSemigroup.PartialPerm.isPremorphism_pullbackInjOp`,
  `InverseSemigroup.PartialPerm.isStrongPremorphism_pullbackInjOp`,
  `InverseSemigroup.PartialPerm.restrictSet`, `InverseSemigroup.PartialPerm.restrictSetOp`.
- `InverseSemigroup.IsGlobalizableAction`,
  `InverseSemigroup.isStrongPremorphism_of_globalization`,
  `InverseSemigroup.isGlobalizableAction_tfae`.
-/

@[expose] public section

namespace InverseSemigroup

/-! ### 1. Opposite Inverse Semigroups and Left-Composition `(PartialPerm X)ᵐᵒᵖ` -/

section MulOppositeInverseSemigroup

/-- The multiplicative opposite `Sᵐᵒᵖ` of an inverse semigroup `S` is an inverse semigroup under
reversed multiplication and transferred involution `star`. -/
instance instMulOpposite {S : Type*} [InverseSemigroup S] : InverseSemigroup Sᵐᵒᵖ where
  mul_star_mul_self s := MulOpposite.unop_injective <| by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_star, ← mul_assoc,
      InverseSemigroup.mul_star_mul_self]
  comm_of_idempotent {e f} he hf := MulOpposite.unop_injective <| by
    have he' : e.unop * e.unop = e.unop := by
      simpa only [MulOpposite.unop_mul] using congrArg MulOpposite.unop he
    have hf' : f.unop * f.unop = f.unop := by
      simpa only [MulOpposite.unop_mul] using congrArg MulOpposite.unop hf
    simpa only [MulOpposite.unop_mul] using InverseSemigroup.comm_of_idempotent hf' he'

/-- An element `MulOpposite.op a` is idempotent in `Sᵐᵒᵖ` iff `a` is idempotent in `S`. -/
theorem mem_idempotents_op_iff {S : Type*} [Semigroup S] {a : S} :
    MulOpposite.op a ∈ idempotents Sᵐᵒᵖ ↔ a ∈ idempotents S := by
  simp only [mem_idempotents_iff, ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- An element `a : Sᵐᵒᵖ` is idempotent iff `a.unop` is idempotent in `S`. -/
theorem mem_idempotents_unop_iff {S : Type*} [Semigroup S] {a : Sᵐᵒᵖ} :
    a.unop ∈ idempotents S ↔ a ∈ idempotents Sᵐᵒᵖ := by
  simpa only [MulOpposite.op_unop] using (mem_idempotents_op_iff (a := a.unop)).symm

/-- The natural partial order on `Sᵐᵒᵖ` coincides with the natural partial order on `S`. -/
theorem naturalLE_op_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    NaturalLE (MulOpposite.op a) (MulOpposite.op b) ↔ NaturalLE a b := by
  have h : NaturalLE (MulOpposite.op a) (MulOpposite.op b) ↔ a = a * star a * b := by
    rw [naturalLE_iff, ← MulOpposite.op_star, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      MulOpposite.op_inj, mul_assoc]
  exact h.trans ((naturalLE_tfae a b).out 1 3).symm

/-- The natural partial order on `Sᵐᵒᵖ` in terms of `MulOpposite.unop`. -/
theorem naturalLE_unop_iff {S : Type*} [InverseSemigroup S] {a b : Sᵐᵒᵖ} :
    NaturalLE a.unop b.unop ↔ NaturalLE a b := by
  simpa only [MulOpposite.op_unop] using (naturalLE_op_iff (a := a.unop) (b := b.unop)).symm

/-- Compatibility in `Sᵐᵒᵖ` coincides with compatibility in `S`. -/
theorem areCompatible_op_iff {S : Type*} [InverseSemigroup S] {a b : S} :
    AreCompatible (MulOpposite.op a) (MulOpposite.op b) ↔ AreCompatible a b := by
  rw [areCompatible_iff, ← MulOpposite.op_star, ← MulOpposite.op_star, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul, mem_idempotents_op_iff, mem_idempotents_op_iff, and_comm]
  exact ⟨fun h ↦ AreCompatible.symm h, fun h ↦ AreCompatible.symm h⟩

/-- A subset `U ⊆ Sᵐᵒᵖ` is compatible iff its `MulOpposite.unop` image is compatible in `S`. -/
theorem isCompatibleSet_unop_image_iff {S : Type*} [InverseSemigroup S] {U : Set Sᵐᵒᵖ} :
    IsCompatibleSet (MulOpposite.unop '' U) ↔ IsCompatibleSet U := by
  constructor
  · intro h a ha b hb
    simpa only [MulOpposite.op_unop] using areCompatible_op_iff.mpr (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact areCompatible_op_iff.mp (by simpa only [MulOpposite.op_unop] using h ha hb)

end MulOppositeInverseSemigroup

namespace PartialPerm

section LeftCompositionAndGraphJoins

variable {X : Type*}

/-- Supremum operator on `(PartialPerm X)ᵐᵒᵖ` transferred from `PartialPerm X`. -/
noncomputable instance instSupSetMulOpposite : SupSet (PartialPerm X)ᵐᵒᵖ where
  sSup U := MulOpposite.op (sSup (MulOpposite.unop '' U))

lemma sSup_mulOpposite_def (U : Set (PartialPerm X)ᵐᵒᵖ) :
    sSup U = MulOpposite.op (sSup (MulOpposite.unop '' U)) := rfl

@[simp, grind =] lemma unop_sSup_mulOpposite (U : Set (PartialPerm X)ᵐᵒᵖ) :
    (sSup U).unop = sSup (MulOpposite.unop '' U) := rfl

/-- The left-composition symmetric inverse monoid `(PartialPerm X)ᵐᵒᵖ` forms a pseudogroup. -/
noncomputable instance instPseudogroupMulOpposite : Pseudogroup (PartialPerm X)ᵐᵒᵖ where
  le_iff_eq_mul_star_self s t := by
    rw [← MulOpposite.unop_le_unop, ← naturalLE_iff_le, naturalLE_unop_iff, naturalLE_iff]
  isLUB_sSup {U} hU := by
    have hLUB := Pseudogroup.isLUB_sSup (isCompatibleSet_unop_image_iff.mpr hU)
    refine ⟨fun f hf ↦ MulOpposite.unop_le_unop.mp (hLUB.1 ⟨f, hf, rfl⟩), fun g hg ↦ ?_⟩
    refine MulOpposite.unop_le_unop.mp (hLUB.2 ?_)
    rintro _ ⟨f, hf, rfl⟩; exact MulOpposite.unop_le_unop.mpr (hg hf)
  mul_sSup_of_isCompatibleSet s {U} hU := MulOpposite.unop_injective <| by
    have hU' := isCompatibleSet_unop_image_iff.mpr hU
    rw [MulOpposite.unop_mul, unop_sSup_mulOpposite, unop_sSup_mulOpposite,
      Pseudogroup.sSup_mul_of_isCompatibleSet hU' s.unop]
    congr 1; ext x; simp only [Set.mem_image, exists_exists_and_eq_and, MulOpposite.unop_mul]
  sSup_mul_of_isCompatibleSet {U} hU s := MulOpposite.unop_injective <| by
    have hU' := isCompatibleSet_unop_image_iff.mpr hU
    rw [MulOpposite.unop_mul, unop_sSup_mulOpposite, unop_sSup_mulOpposite,
      Pseudogroup.mul_sSup_of_isCompatibleSet s.unop hU']
    congr 1; ext x; simp only [Set.mem_image, exists_exists_and_eq_and, MulOpposite.unop_mul]

/-- Multiplication in `(PartialPerm X)ᵐᵒᵖ` is left-to-right opposite (functional) composition. -/
theorem unop_mul_toPEquiv (f g : (PartialPerm X)ᵐᵒᵖ) :
    (f * g).unop.toPEquiv = g.unop.toPEquiv.trans f.unop.toPEquiv := rfl

/-- Graph membership for left-composition multiplication in `(PartialPerm X)ᵐᵒᵖ`. -/
theorem mem_unop_mul_iff {f g : (PartialPerm X)ᵐᵒᵖ} {x z : X} :
    z ∈ (f * g).unop.toPEquiv x ↔ ∃ y : X, y ∈ g.unop.toPEquiv x ∧ z ∈ f.unop.toPEquiv y :=
  PEquiv.mem_trans g.unop.toPEquiv f.unop.toPEquiv x z

@[simp, grind =] theorem op_mul_star_self (f : PartialPerm X) :
    MulOpposite.op f * star (MulOpposite.op f) = MulOpposite.op (partialId f.ran) := by
  rw [← MulOpposite.op_star, ← MulOpposite.op_mul, star_mul_self_eq_partialId_ran]

@[simp, grind =] theorem star_op_mul_self (f : PartialPerm X) :
    star (MulOpposite.op f) * MulOpposite.op f = MulOpposite.op (partialId f.dom) := by
  rw [← MulOpposite.op_star, ← MulOpposite.op_mul, mul_star_self_eq_partialId_dom]

/-- On `(PartialPerm X)ᵐᵒᵖ`, the natural partial order `NaturalLE` agrees with `≤`. -/
theorem naturalLE_mulOpposite_iff_le (f g : (PartialPerm X)ᵐᵒᵖ) : NaturalLE f g ↔ f ≤ g :=
  (Pseudogroup.le_iff_eq_mul_star_self f g).symm

/-- Graph membership for `sSup U` of a compatible subset `U ⊆ (PartialPerm X)ᵐᵒᵖ`. -/
theorem mem_unop_sSup_iff_of_isCompatibleSet {U : Set (PartialPerm X)ᵐᵒᵖ} (hU : IsCompatibleSet U)
    (a b : X) : b ∈ (sSup U).unop.toPEquiv a ↔ ∃ f ∈ U, b ∈ f.unop.toPEquiv a := by
  rw [unop_sSup_mulOpposite, mem_sSup_iff_of_isCompatibleSet
    (isCompatibleSet_unop_image_iff.mpr hU) a b]
  simp only [Set.mem_image, exists_exists_and_eq_and]

/-- The graph $\{(x, y) \in X \times X \mid y \in f(x)\}$ of `f : PartialPerm X`. -/
def graph (f : PartialPerm X) : Set (X × X) := {p | p.2 ∈ f.toPEquiv p.1}

lemma graph_def (f : PartialPerm X) : f.graph = {p | p.2 ∈ f.toPEquiv p.1} := rfl

@[simp, grind =] theorem mem_graph_iff {f : PartialPerm X} {p : X × X} :
    p ∈ f.graph ↔ p.2 ∈ f.toPEquiv p.1 := Iff.rfl

/-- On `PartialPerm X`, the partial order `≤` is inclusion of graphs. -/
theorem le_iff_graph_subset {f g : PartialPerm X} : f ≤ g ↔ f.graph ⊆ g.graph := by
  rw [le_iff_mem]
  exact ⟨fun h ⟨x, y⟩ hxy ↦ h x y hxy, fun h x y hxy ↦ h (a := (x, y)) hxy⟩

/-- A partial bijection `g` is the least upper bound of `U ⊆ PartialPerm X` iff its graph equals
the union of the graphs of all elements of `U`. -/
theorem isLUB_iff_graph_eq {U : Set (PartialPerm X)} {g : PartialPerm X} :
    IsLUB U g ↔ g.graph = ⋃ f ∈ U, f.graph := by
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ ?_, fun hg ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨a, b⟩ hab
    by_contra hnot
    let g' : PartialPerm X := partialId {x : X | x ≠ a} * g
    have hU_le : ∀ f ∈ U, f ≤ g' := fun f hf ↦ le_iff_mem.mpr fun x y hxy ↦ by
      have hgy : y ∈ g.toPEquiv x := le_iff_mem.mp (h.1 hf) x y hxy
      have hne : x ≠ a := fun hxa ↦ by
        subst hxa
        have hyb : y = b := Option.some.inj (hgy.symm.trans hab)
        exact hnot (Set.mem_iUnion₂.mpr ⟨f, hf, hyb ▸ hxy⟩)
      exact (PEquiv.mem_trans _ _ _ _).mpr ⟨x, mem_toPEquiv_partialId_iff.mpr ⟨hne, rfl⟩, hgy⟩
    rcases (PEquiv.mem_trans _ _ _ _).mp (le_iff_mem.mp (h.2 hU_le) a b hab) with ⟨_, hx, _⟩
    exact (mem_toPEquiv_partialId_iff.mp hx).1 rfl
  · exact Set.iUnion₂_subset fun f hf ↦ le_iff_graph_subset.mp (h.1 hf)
  · exact fun f hf ↦ le_iff_graph_subset.mpr (hg ▸ Set.subset_biUnion_of_mem hf)
  · exact fun _ hu ↦ le_iff_graph_subset.mpr
      (hg ▸ Set.iUnion₂_subset fun f hf ↦ le_iff_graph_subset.mp (hu hf))

/-- A subset `U ⊆ PartialPerm X` admits a least upper bound iff `U` is compatible. -/
theorem exists_isLUB_iff_isCompatibleSet {U : Set (PartialPerm X)} :
    (∃ g : PartialPerm X, IsLUB U g) ↔ IsCompatibleSet U :=
  ⟨fun ⟨_, hg⟩ _ hf₁ _ hf₂ ↦ Pseudogroup.areCompatible_of_le_of_le (hg.1 hf₁) (hg.1 hf₂),
    fun hU ↦ ⟨sSup U, Pseudogroup.isLUB_sSup hU⟩⟩

/-- A partial bijection `g` is the least upper bound of `U ⊆ (PartialPerm X)ᵐᵒᵖ` iff the graph of
`g.unop` equals the union of the graphs of `f.unop` for `f ∈ U`. -/
theorem isLUB_mulOpposite_iff_graph_eq {U : Set (PartialPerm X)ᵐᵒᵖ} {g : (PartialPerm X)ᵐᵒᵖ} :
    IsLUB U g ↔ g.unop.graph = ⋃ f ∈ U, f.unop.graph := by
  have hLUB : IsLUB U g ↔ IsLUB (MulOpposite.unop '' U) g.unop :=
    ⟨fun h ↦ ⟨by rintro _ ⟨f, hf, rfl⟩; exact MulOpposite.unop_le_unop.mpr (h.1 hf),
      fun _ hu ↦ MulOpposite.unop_le_unop.mpr
        (h.2 fun f hf ↦ MulOpposite.unop_le_unop.mp (hu ⟨f, hf, rfl⟩))⟩,
     fun h ↦ ⟨fun f hf ↦ MulOpposite.unop_le_unop.mp (h.1 ⟨f, hf, rfl⟩),
      fun _ hu ↦ MulOpposite.unop_le_unop.mp
        (h.2 (by rintro _ ⟨f, hf, rfl⟩; exact MulOpposite.unop_le_unop.mpr (hu hf)))⟩⟩
  rw [hLUB, isLUB_iff_graph_eq, Set.biUnion_image]

/-- A subset `U ⊆ (PartialPerm X)ᵐᵒᵖ` admits a least upper bound iff `U` is compatible. -/
theorem exists_isLUB_mulOpposite_iff_isCompatibleSet {U : Set (PartialPerm X)ᵐᵒᵖ} :
    (∃ g : (PartialPerm X)ᵐᵒᵖ, IsLUB U g) ↔ IsCompatibleSet U :=
  ⟨fun ⟨_, hg⟩ _ hf₁ _ hf₂ ↦ Pseudogroup.areCompatible_of_le_of_le (hg.1 hf₁) (hg.1 hf₂),
    fun hU ↦ ⟨sSup U, Pseudogroup.isLUB_sSup hU⟩⟩

end LeftCompositionAndGraphJoins

end PartialPerm

/-! ### 2. Premorphisms and Strong Premorphisms -/

section Premorphisms

variable {S T U : Type*} [InverseSemigroup S] [InverseSemigroup T] [InverseSemigroup U]

/-- A *premorphism* between inverse semigroups `S` and `T` is a map `τ : S → T` preserving `star`
and satisfying $\tau(s) \tau(t) \le \tau(s t)$ in the natural partial order. -/
def IsPremorphism (τ : S → T) : Prop :=
  (∀ s : S, τ (star s) = star (τ s)) ∧ ∀ s t : S, NaturalLE (τ s * τ t) (τ (s * t))

lemma isPremorphism_def (τ : S → T) :
    IsPremorphism τ =
      ((∀ s : S, τ (star s) = star (τ s)) ∧ ∀ s t : S, NaturalLE (τ s * τ t) (τ (s * t))) := rfl

@[simp, grind =] theorem isPremorphism_iff {τ : S → T} :
    IsPremorphism τ ↔
      (∀ s : S, τ (star s) = star (τ s)) ∧ ∀ s t : S, NaturalLE (τ s * τ t) (τ (s * t)) := Iff.rfl

lemma IsPremorphism.map_star {τ : S → T} (hτ : IsPremorphism τ) (s : S) :
    τ (star s) = star (τ s) := hτ.1 s

lemma IsPremorphism.mul_le {τ : S → T} (hτ : IsPremorphism τ) (s t : S) :
    NaturalLE (τ s * τ t) (τ (s * t)) := hτ.2 s t

/-- Every semigroup homomorphism between inverse semigroups is a premorphism. -/
theorem IsPremorphism.of_mulHom (f : S →ₙ* T) : IsPremorphism f :=
  ⟨InverseSemigroup.map_star f, fun s t ↦ by rw [map_mul]⟩

/-- Composing a monotone premorphism with a premorphism yields a premorphism. -/
theorem IsPremorphism.comp {σ : T → U} {τ : S → T} (hσ : IsPremorphism σ)
    (hσ_mono : ∀ ⦃x y : T⦄, NaturalLE x y → NaturalLE (σ x) (σ y)) (hτ : IsPremorphism τ) :
    IsPremorphism (σ ∘ τ) :=
  ⟨fun s ↦ by simp only [Function.comp_apply, hτ.map_star, hσ.map_star],
    fun s t ↦ (hσ.mul_le (τ s) (τ t)).trans (hσ_mono (hτ.mul_le s t))⟩

/-- Every premorphism between inverse semigroups maps idempotents to idempotents. -/
theorem IsPremorphism.map_mem_idempotents {τ : S → T} (hτ : IsPremorphism τ) {e : S}
    (he : e ∈ idempotents S) : τ e ∈ idempotents T := by
  let u : T := τ e * star (τ e)
  have hu_eq : u = τ e * τ e := by
    dsimp only [u]; rw [← hτ.map_star, star_eq_self_of_mem_idempotents he]
  have hu_le : NaturalLE u (τ e) := by
    rw [hu_eq]; simpa only [mem_idempotents_iff.mp he] using hτ.mul_le e e
  exact (eq_of_greenR_of_naturalLE (greenR_mul_star_self (τ e)).symm hu_le) ▸
    mul_star_self_mem_idempotents (τ e)

/-- For any premorphism `τ : S → T`, $\tau(s) \tau(s)^* \le \tau(s s^*)$. -/
theorem IsPremorphism.mul_star_self_le {τ : S → T} (hτ : IsPremorphism τ) (s : S) :
    NaturalLE (τ s * star (τ s)) (τ (s * star s)) := hτ.map_star s ▸ hτ.mul_le s (star s)

/-- For any premorphism `τ : S → T`, $\tau(s)^* \tau(s) \le \tau(s^* s)$. -/
theorem IsPremorphism.star_mul_self_le {τ : S → T} (hτ : IsPremorphism τ) (s : S) :
    NaturalLE (star (τ s) * τ s) (τ (star s * s)) := hτ.map_star s ▸ hτ.mul_le (star s) s

/-- For a premorphism $\tau : S \to \mathcal{I}(X)$,
$\mathrm{id}_{\mathrm{ran}(\tau_s)} \le \tau_{s s^*}$. -/
theorem IsPremorphism.partialId_ran_le {X : Type*} {τ : S → (PartialPerm X)ᵐᵒᵖ}
    (hτ : IsPremorphism τ) (s : S) :
    PartialPerm.partialId (τ s).unop.ran ≤ (τ (s * star s)).unop := by
  have hEq : (τ s * star (τ s)).unop = PartialPerm.partialId (τ s).unop.ran := by
    rw [MulOpposite.unop_mul, MulOpposite.unop_star, PartialPerm.star_mul_self_eq_partialId_ran]
  exact hEq ▸ MulOpposite.unop_le_unop.mpr
    ((PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp (hτ.mul_star_self_le s))

/-- For a premorphism $\tau : S \to \mathcal{I}(X)$,
$\mathrm{id}_{\mathrm{dom}(\tau_s)} \le \tau_{s^* s}$. -/
theorem IsPremorphism.partialId_dom_le {X : Type*} {τ : S → (PartialPerm X)ᵐᵒᵖ}
    (hτ : IsPremorphism τ) (s : S) :
    PartialPerm.partialId (τ s).unop.dom ≤ (τ (star s * s)).unop := by
  have hEq : (star (τ s) * τ s).unop = PartialPerm.partialId (τ s).unop.dom := by
    rw [MulOpposite.unop_mul, MulOpposite.unop_star, PartialPerm.mul_star_self_eq_partialId_dom]
  exact hEq ▸ MulOpposite.unop_le_unop.mpr
    ((PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp (hτ.star_mul_self_le s))

/-- For a premorphism $\tau : S \to \mathcal{I}(X)$,
$\mathrm{ran}(\tau_s) \subseteq \mathrm{dom}(\tau_{s s^*})$. -/
theorem IsPremorphism.ran_subset_dom_mul_star {X : Type*} {τ : S → (PartialPerm X)ᵐᵒᵖ}
    (hτ : IsPremorphism τ) (s : S) : (τ s).unop.ran ⊆ (τ (s * star s)).unop.dom := fun x hx ↦
  PartialPerm.mem_dom_iff.mpr ⟨x, PartialPerm.le_iff_mem.mp (hτ.partialId_ran_le s) x x
    (PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨hx, rfl⟩)⟩

/-- For a premorphism $\tau : S \to \mathcal{I}(X)$,
$\mathrm{dom}(\tau_s) \subseteq \mathrm{dom}(\tau_{s^* s})$. -/
theorem IsPremorphism.dom_subset_dom_star_mul {X : Type*} {τ : S → (PartialPerm X)ᵐᵒᵖ}
    (hτ : IsPremorphism τ) (s : S) : (τ s).unop.dom ⊆ (τ (star s * s)).unop.dom := fun x hx ↦
  PartialPerm.mem_dom_iff.mpr ⟨x, PartialPerm.le_iff_mem.mp (hτ.partialId_dom_le s) x x
    (PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨hx, rfl⟩)⟩

/-- A *strong premorphism* between inverse semigroups `S` and `T` is an order-preserving
premorphism. -/
def IsStrongPremorphism (τ : S → T) : Prop :=
  IsPremorphism τ ∧ ∀ s t : S, NaturalLE s t → NaturalLE (τ s) (τ t)

lemma isStrongPremorphism_def (τ : S → T) :
    IsStrongPremorphism τ =
      (IsPremorphism τ ∧ ∀ s t : S, NaturalLE s t → NaturalLE (τ s) (τ t)) := rfl

@[simp, grind =] theorem isStrongPremorphism_iff {τ : S → T} :
    IsStrongPremorphism τ ↔
      IsPremorphism τ ∧ ∀ s t : S, NaturalLE s t → NaturalLE (τ s) (τ t) := Iff.rfl

lemma IsStrongPremorphism.toIsPremorphism {τ : S → T} (hτ : IsStrongPremorphism τ) :
    IsPremorphism τ := hτ.1

lemma IsStrongPremorphism.mono {τ : S → T} (hτ : IsStrongPremorphism τ) {s t : S}
    (hst : NaturalLE s t) : NaturalLE (τ s) (τ t) := hτ.2 s t hst

/-- Every semigroup homomorphism between inverse semigroups is a strong premorphism. -/
theorem IsStrongPremorphism.of_mulHom (f : S →ₙ* T) : IsStrongPremorphism f :=
  ⟨IsPremorphism.of_mulHom f, fun s t hst ↦ by
    rw [naturalLE_iff] at hst ⊢
    calc f s = f (t * star s * s) := congrArg f hst
      _ = f t * star (f s) * f s := by rw [map_mul, map_mul, InverseSemigroup.map_star]⟩

/-- The composition of two strong premorphisms is a strong premorphism. -/
theorem IsStrongPremorphism.comp {σ : T → U} {τ : S → T}
    (hσ : IsStrongPremorphism σ) (hτ : IsStrongPremorphism τ) : IsStrongPremorphism (σ ∘ τ) :=
  ⟨hσ.toIsPremorphism.comp (fun _ _ h ↦ hσ.mono h) hτ.toIsPremorphism,
    fun _ _ hst ↦ hσ.mono (hτ.mono hst)⟩

private lemma left_fix_of_mul_star_self_le {x q : T} (h : NaturalLE (x * star x) q) :
    x = q * x := by
  have hp := mul_star_self_mem_idempotents x
  have hp_eq : x * star x = q * (x * star x) := by
    have h1 : x * star x = q * star (x * star x) * (x * star x) := naturalLE_iff.mp h
    rwa [star_eq_self_of_mem_idempotents hp, mul_assoc, mem_idempotents_iff.mp hp] at h1
  calc x = (x * star x) * x := (InverseSemigroup.mul_star_mul_self x).symm
    _ = (q * (x * star x)) * x := congrArg (· * x) hp_eq
    _ = q * x := by rw [mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- **Gould–Hollings characterization of strong premorphisms**: for a premorphism $\tau : S \to T$
between inverse semigroups, monotonicity with respect to `NaturalLE`, multiplicativity on left
idempotent products $\tau(e t) = \tau(e) \tau(t)$, and the strong premorphism identity
$\tau(s) \tau(t) = (\tau(s) \tau(s)^*) \tau(s t)$ are equivalent. -/
theorem IsPremorphism.mono_tfae {τ : S → T} (hτ : IsPremorphism τ) :
    [∀ s t : S, NaturalLE s t → NaturalLE (τ s) (τ t),
      ∀ e ∈ idempotents S, ∀ t : S, τ (e * t) = τ e * τ t,
      ∀ s t : S, τ s * τ t = (τ s * star (τ s)) * τ (s * t)].TFAE := by
  tfae_have 1 → 2 := fun hmono e he t ↦ by
    have hmul : (e * t) * star (e * t) = e * (t * star t) := by
      calc (e * t) * star (e * t) = e * ((t * star t) * e) := by
            rw [star_mul, star_eq_self_of_mem_idempotents he]; simp only [mul_assoc]
        _ = (e * e) * (t * star t) := by
            rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents t) he]
            simp only [mul_assoc]
        _ = e * (t * star t) := by rw [mem_idempotents_iff.mp he]
    have hfix : τ (e * t) = τ e * τ (e * t) := left_fix_of_mul_star_self_le <|
      (hτ.mul_star_self_le (e * t)).trans <| hmono _ _ <|
        (exists_mul_idempotent_iff _ e).mp ⟨t * star t, mul_star_self_mem_idempotents t, hmul⟩
    have het_le_t : NaturalLE (e * t) t := (exists_idempotent_mul_iff (e * t) t).mp ⟨e, he, rfl⟩
    exact NaturalLE.antisymm (hfix.symm ▸ (NaturalLE.refl (τ e)).mul_mono (hmono _ _ het_le_t))
      (hτ.mul_le e t)
  tfae_have 2 → 3 := fun hidem s t ↦ by
    have hle₁ : NaturalLE (τ s * τ t) ((τ s * star (τ s)) * τ (s * t)) := by
      have h := (NaturalLE.refl (τ s * star (τ s))).mul_mono (hτ.mul_le s t)
      rwa [← mul_assoc, InverseSemigroup.mul_star_mul_self] at h
    have hle₂ : NaturalLE ((τ s * star (τ s)) * τ (s * t)) (τ s * τ t) := by
      have h1 : NaturalLE (star (τ s) * τ (s * t)) (τ (star s * s) * τ t) := by
        rw [← hidem (star s * s) (star_mul_self_mem_idempotents s) t, mul_assoc, ← hτ.map_star s]
        exact hτ.mul_le (star s) (s * t)
      have h2 : NaturalLE ((τ s * star (τ s)) * τ (s * t)) ((τ s * τ (star s * s)) * τ t) := by
        simpa only [mul_assoc] using (NaturalLE.refl (τ s)).mul_mono h1
      have h3 : NaturalLE (τ s * τ (star s * s)) (τ s) := by
        have h := hτ.mul_le s (star s * s)
        rwa [← mul_assoc, InverseSemigroup.mul_star_mul_self] at h
      exact h2.trans (h3.mul_mono (NaturalLE.refl (τ t)))
    exact NaturalLE.antisymm hle₁ hle₂
  tfae_have 3 → 1 := fun hstrong a b hab ↦ by
    let e : S := a * star a
    have he : e ∈ idempotents S := mul_star_self_mem_idempotents a
    have hab_eq : a = e * b := ((naturalLE_tfae a b).out 1 3).mp hab
    have hfix : τ a = τ e * τ a := left_fix_of_mul_star_self_le (hτ.mul_star_self_le a)
    have hτe : τ e ∈ idempotents T := hτ.map_mem_idempotents he
    have hmul : τ e * τ b = τ a := by
      rw [hstrong e b, star_eq_self_of_mem_idempotents hτe, mem_idempotents_iff.mp hτe, ← hab_eq,
        ← hfix]
    exact (exists_idempotent_mul_iff (τ a) (τ b)).mp ⟨τ e, hτe, hmul.symm⟩
  tfae_finish

end Premorphisms

/-! ### 3. Injective Pullbacks and Subset Restrictions in `(PartialPerm X)ᵐᵒᵖ` -/

namespace PartialPerm

section PullbackAndRestriction

variable {Y X : Type*}

private lemma dite_choose_eq_some_iff (P : Y → Prop) {y : Y} (huniq : ∀ a b, P a → P b → a = b) :
    (have := Classical.propDecidable (∃ z, P z); if h : ∃ z, P z then some h.choose else none) =
      some y ↔ P y := by
  classical
  refine ⟨fun h ↦ by split_ifs at h with hex; rcases h with ⟨⟩; exact hex.choose_spec, fun hy ↦ ?_⟩
  have hex : ∃ z, P z := ⟨y, hy⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact huniq hex.choose y hex.choose_spec hy

/-- Pullback (restriction) $\iota^{-1} \circ f \circ \iota \in \mathcal{I}(Y)$ of a partial
bijection `f : PartialPerm X` along an injective map `ι : Y → X`. -/
noncomputable def pullbackInj (ι : Y → X) (hι : Function.Injective ι) (f : PartialPerm X) :
    PartialPerm Y where
  toPEquiv :=
    { toFun := fun y ↦
        have := Classical.propDecidable (∃ y' : Y, ι y' ∈ f.toPEquiv (ι y))
        if h : ∃ y' : Y, ι y' ∈ f.toPEquiv (ι y) then some h.choose else none
      invFun := fun y' ↦
        have := Classical.propDecidable (∃ y : Y, ι y' ∈ f.toPEquiv (ι y))
        if h : ∃ y : Y, ι y' ∈ f.toPEquiv (ι y) then some h.choose else none
      inv := fun y y' ↦ by
        exact (dite_choose_eq_some_iff (fun z ↦ ι y' ∈ f.toPEquiv (ι z))
          fun _ _ ha hb ↦ hι (f.toPEquiv.inj ha hb)).trans
          (dite_choose_eq_some_iff (fun z ↦ ι z ∈ f.toPEquiv (ι y))
            fun _ _ ha hb ↦ hι (Option.some.inj (ha.symm.trans hb))).symm }

@[grind =] theorem mem_pullbackInj_iff (ι : Y → X) (hι : Function.Injective ι)
    (f : PartialPerm X) {y y' : Y} :
    y' ∈ (pullbackInj ι hι f).toPEquiv y ↔ ι y' ∈ f.toPEquiv (ι y) :=
  dite_choose_eq_some_iff (fun z ↦ ι z ∈ f.toPEquiv (ι y))
    fun _ _ ha hb ↦ hι (Option.some.inj (ha.symm.trans hb))

@[simp, grind =] theorem pullbackInj_star (ι : Y → X) (hι : Function.Injective ι)
    (f : PartialPerm X) : pullbackInj ι hι (star f) = star (pullbackInj ι hι f) :=
  ext_mem_iff fun _ _ ↦ by simp only [mem_pullbackInj_iff, toPEquiv_star, PEquiv.mem_iff_mem]

/-- Pullback along an injective map is sub-multiplicative in `PartialPerm`. -/
theorem pullbackInj_mul_le (ι : Y → X) (hι : Function.Injective ι) (f g : PartialPerm X) :
    pullbackInj ι hι f * pullbackInj ι hι g ≤ pullbackInj ι hι (f * g) :=
  le_iff_mem.mpr fun _ _ hxz ↦ by
    rcases (PEquiv.mem_trans _ _ _ _).mp hxz with ⟨y, hxy, hyz⟩
    rw [mem_pullbackInj_iff] at hxy hyz ⊢
    exact (PEquiv.mem_trans _ _ _ _).mpr ⟨ι y, hxy, hyz⟩

/-- Domain characterization for `PartialPerm.pullbackInj`. -/
theorem mem_pullbackInj_dom_iff (ι : Y → X) (hι : Function.Injective ι) (f : PartialPerm X)
    {y : Y} : y ∈ (pullbackInj ι hι f).dom ↔ ∃ y' : Y, ι y' ∈ f.toPEquiv (ι y) := by
  simp only [mem_dom_iff, mem_pullbackInj_iff]

/-- Range characterization for `PartialPerm.pullbackInj`. -/
theorem mem_pullbackInj_ran_iff (ι : Y → X) (hι : Function.Injective ι) (f : PartialPerm X)
    {y' : Y} : y' ∈ (pullbackInj ι hι f).ran ↔ ∃ y : Y, ι y' ∈ f.toPEquiv (ι y) := by
  simp only [mem_ran_iff, mem_pullbackInj_iff]

@[simp, grind =] theorem pullbackInj_partialId (ι : Y → X) (hι : Function.Injective ι)
    (A : Set X) : pullbackInj ι hι (partialId A) = partialId (ι ⁻¹' A) :=
  ext_mem_iff fun _ _ ↦ by
    simp only [mem_pullbackInj_iff, mem_toPEquiv_partialId_iff, Set.mem_preimage, hι.eq_iff]

/-- Pullback along an injective map is monotone with respect to graph inclusion. -/
theorem pullbackInj_mono (ι : Y → X) (hι : Function.Injective ι) {f g : PartialPerm X}
    (h : f ≤ g) : pullbackInj ι hι f ≤ pullbackInj ι hι g :=
  le_iff_mem.mpr fun y y' hy ↦ (mem_pullbackInj_iff ι hι g).mpr
    (le_iff_mem.mp h (ι y) (ι y') ((mem_pullbackInj_iff ι hι f).mp hy))

@[simp, grind =] theorem pullbackInj_id (f : PartialPerm X) :
    pullbackInj id Function.injective_id f = f :=
  ext_mem_iff fun _ _ ↦ mem_pullbackInj_iff id Function.injective_id f

/-- Pullback along a composition of injective maps equals iterated pullback. -/
theorem pullbackInj_comp {Z : Type*} (κ : Z → Y) (hκ : Function.Injective κ)
    (ι : Y → X) (hι : Function.Injective ι) (f : PartialPerm X) :
    pullbackInj κ hκ (pullbackInj ι hι f) = pullbackInj (ι ∘ κ) (hι.comp hκ) f :=
  ext_mem_iff fun _ _ ↦ by simp only [mem_pullbackInj_iff, Function.comp_apply]

/-- Pullback $\iota^{-1} \circ f \circ \iota$ on `(PartialPerm X)ᵐᵒᵖ` along an injection `ι`. -/
noncomputable def pullbackInjOp (ι : Y → X) (hι : Function.Injective ι)
    (f : (PartialPerm X)ᵐᵒᵖ) : (PartialPerm Y)ᵐᵒᵖ := MulOpposite.op (pullbackInj ι hι f.unop)

lemma pullbackInjOp_def (ι : Y → X) (hι : Function.Injective ι) (f : (PartialPerm X)ᵐᵒᵖ) :
    pullbackInjOp ι hι f = MulOpposite.op (pullbackInj ι hι f.unop) := rfl

@[simp, grind =] lemma unop_pullbackInjOp (ι : Y → X) (hι : Function.Injective ι)
    (f : (PartialPerm X)ᵐᵒᵖ) : (pullbackInjOp ι hι f).unop = pullbackInj ι hι f.unop := rfl

@[simp, grind =] theorem pullbackInjOp_star (ι : Y → X) (hι : Function.Injective ι)
    (f : (PartialPerm X)ᵐᵒᵖ) : pullbackInjOp ι hι (star f) = star (pullbackInjOp ι hι f) :=
  MulOpposite.unop_injective (pullbackInj_star ι hι f.unop)

/-- Pullback on `(PartialPerm X)ᵐᵒᵖ` is sub-multiplicative. -/
theorem pullbackInjOp_mul_le (ι : Y → X) (hι : Function.Injective ι) (f g : (PartialPerm X)ᵐᵒᵖ) :
    pullbackInjOp ι hι f * pullbackInjOp ι hι g ≤ pullbackInjOp ι hι (f * g) :=
  MulOpposite.unop_le_unop.mp (pullbackInj_mul_le ι hι g.unop f.unop)

/-- Pullback on `(PartialPerm X)ᵐᵒᵖ` is monotone. -/
theorem pullbackInjOp_mono (ι : Y → X) (hι : Function.Injective ι) {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : f ≤ g) : pullbackInjOp ι hι f ≤ pullbackInjOp ι hι g :=
  MulOpposite.unop_le_unop.mp (pullbackInj_mono ι hι (MulOpposite.unop_le_unop.mpr h))

@[simp, grind =] theorem pullbackInjOp_id (f : (PartialPerm X)ᵐᵒᵖ) :
    pullbackInjOp id Function.injective_id f = f :=
  MulOpposite.unop_injective (pullbackInj_id f.unop)

/-- Pullback along an injective map is a premorphism `(PartialPerm X)ᵐᵒᵖ → (PartialPerm Y)ᵐᵒᵖ`. -/
theorem isPremorphism_pullbackInjOp (ι : Y → X) (hι : Function.Injective ι) :
    IsPremorphism (pullbackInjOp ι hι) :=
  ⟨pullbackInjOp_star ι hι,
    fun f g ↦ (naturalLE_mulOpposite_iff_le _ _).mpr (pullbackInjOp_mul_le ι hι f g)⟩

/-- Pullback along an injective map is a strong premorphism
`(PartialPerm X)ᵐᵒᵖ → (PartialPerm Y)ᵐᵒᵖ`. -/
theorem isStrongPremorphism_pullbackInjOp (ι : Y → X) (hι : Function.Injective ι) :
    IsStrongPremorphism (pullbackInjOp ι hι) :=
  ⟨isPremorphism_pullbackInjOp ι hι,
    fun _ _ h ↦ (naturalLE_mulOpposite_iff_le _ _).mpr
      (pullbackInjOp_mono ι hι ((naturalLE_mulOpposite_iff_le _ _).mp h))⟩

/-- Pullback on `(PartialPerm X)ᵐᵒᵖ` is contravariantly functorial in the injection. -/
theorem pullbackInjOp_comp {Z : Type*} (κ : Z → Y) (hκ : Function.Injective κ)
    (ι : Y → X) (hι : Function.Injective ι) (f : (PartialPerm X)ᵐᵒᵖ) :
    pullbackInjOp κ hκ (pullbackInjOp ι hι f) = pullbackInjOp (ι ∘ κ) (hι.comp hκ) f :=
  MulOpposite.unop_injective (pullbackInj_comp κ hκ ι hι f.unop)

/-- Restriction of a partial bijection `f : PartialPerm X` to a subset `Y : Set X`. -/
noncomputable def restrictSet (Y : Set X) (f : PartialPerm X) : PartialPerm Y :=
  pullbackInj (Subtype.val : Y → X) Subtype.coe_injective f

lemma restrictSet_def (Y : Set X) (f : PartialPerm X) :
    restrictSet Y f = pullbackInj (Subtype.val : Y → X) Subtype.coe_injective f := rfl

@[grind =] theorem mem_restrictSet_iff (Y : Set X) (f : PartialPerm X) {y y' : Y} :
    y' ∈ (restrictSet Y f).toPEquiv y ↔ (y' : X) ∈ f.toPEquiv (y : X) :=
  mem_pullbackInj_iff (Subtype.val : Y → X) Subtype.coe_injective f

/-- Restriction of a partial bijection `f : (PartialPerm X)ᵐᵒᵖ` to a subset `Y : Set X`. -/
noncomputable def restrictSetOp (Y : Set X) (f : (PartialPerm X)ᵐᵒᵖ) : (PartialPerm Y)ᵐᵒᵖ :=
  pullbackInjOp (Subtype.val : Y → X) Subtype.coe_injective f

lemma restrictSetOp_def (Y : Set X) (f : (PartialPerm X)ᵐᵒᵖ) :
    restrictSetOp Y f = pullbackInjOp (Subtype.val : Y → X) Subtype.coe_injective f := rfl

@[simp, grind =] lemma unop_restrictSetOp (Y : Set X) (f : (PartialPerm X)ᵐᵒᵖ) :
    (restrictSetOp Y f).unop = restrictSet Y f.unop := rfl

end PullbackAndRestriction

end PartialPerm

/-! ### 4. Globalizable Partial Actions and the Gould–Hollings Theorem -/

section Globalization

universe u v w

/-- A partial action $\tau : S \to \mathcal{I}(Y)$ of an inverse semigroup $S$ on a set $Y$ is
*globalizable* if it arises as the injective pullback of a global action (semigroup homomorphism)
$\varphi : S \to_{\mathrm{n}*} \mathcal{I}(X)$ on some ambient set $X$. -/
def IsGlobalizableAction {S : Type u} [InverseSemigroup S] {Y : Type v}
    (τ : S → (PartialPerm Y)ᵐᵒᵖ) : Prop :=
  ∃ (X : Type (max u v)) (φ : S →ₙ* (PartialPerm X)ᵐᵒᵖ) (ι : Y → X)
    (hι : Function.Injective ι), ∀ s : S, τ s = PartialPerm.pullbackInjOp ι hι (φ s)

lemma isGlobalizableAction_def {S : Type u} [InverseSemigroup S] {Y : Type v}
    (τ : S → (PartialPerm Y)ᵐᵒᵖ) :
    IsGlobalizableAction τ =
      (∃ (X : Type (max u v)) (φ : S →ₙ* (PartialPerm X)ᵐᵒᵖ) (ι : Y → X)
        (hι : Function.Injective ι), ∀ s : S, τ s = PartialPerm.pullbackInjOp ι hι (φ s)) := rfl

@[simp, grind =] theorem isGlobalizableAction_iff {S : Type u} [InverseSemigroup S] {Y : Type v}
    {τ : S → (PartialPerm Y)ᵐᵒᵖ} :
    IsGlobalizableAction τ ↔
      ∃ (X : Type (max u v)) (φ : S →ₙ* (PartialPerm X)ᵐᵒᵖ) (ι : Y → X)
        (hι : Function.Injective ι), ∀ s : S, τ s = PartialPerm.pullbackInjOp ι hι (φ s) := Iff.rfl

/-- Every partial action obtained as the injective pullback of a global action
$\varphi : S \to_{\mathrm{n}*} \mathcal{I}(X)$ (for `X` in an arbitrary universe) is a strong
premorphism. -/
theorem isStrongPremorphism_of_globalization {S : Type u} [InverseSemigroup S]
    {Y : Type v} {X : Type w} {τ : S → (PartialPerm Y)ᵐᵒᵖ}
    (φ : S →ₙ* (PartialPerm X)ᵐᵒᵖ) (ι : Y → X) (hι : Function.Injective ι)
    (h : ∀ s : S, τ s = PartialPerm.pullbackInjOp ι hι (φ s)) : IsStrongPremorphism τ := by
  rw [show τ = PartialPerm.pullbackInjOp ι hι ∘ φ from funext h]
  exact (PartialPerm.isStrongPremorphism_pullbackInjOp ι hι).comp (IsStrongPremorphism.of_mulHom φ)

/-- Every globalizable partial action is a strong premorphism. -/
theorem IsGlobalizableAction.isStrongPremorphism {S : Type u} [InverseSemigroup S] {Y : Type v}
    {τ : S → (PartialPerm Y)ᵐᵒᵖ} (h : IsGlobalizableAction τ) : IsStrongPremorphism τ :=
  let ⟨_, φ, ι, hι, hτ⟩ := h; isStrongPremorphism_of_globalization φ ι hι hτ

section GouldHollingsConstruction

variable {S : Type u} [InverseSemigroup S] {Y : Type v} {τ : S → (PartialPerm Y)ᵐᵒᵖ}

private lemma naturalLE_mul_idempotent_mul {a e b : S} (he : e ∈ idempotents S) :
    NaturalLE (a * (e * b)) (a * b) :=
  (NaturalLE.refl a).mul_mono ((exists_idempotent_mul_iff (e * b) b).mp ⟨e, he, rfl⟩)

private lemma mem_dom_of_naturalLE (hτ : IsStrongPremorphism τ) {a b : S} (hab : NaturalLE a b)
    {y : Y} (hy : y ∈ (τ a).unop.dom) : y ∈ (τ b).unop.dom := by
  obtain ⟨z, hz⟩ := PartialPerm.mem_dom_iff.mp hy
  exact PartialPerm.mem_dom_iff.mpr ⟨z, PartialPerm.le_iff_mem.mp
    (MulOpposite.unop_le_unop.mpr ((PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp
      (hτ.mono hab))) y z hz⟩

private lemma mem_idempotent_toPEquiv_iff (hτ : IsPremorphism τ) {e : S}
    (he : e ∈ idempotents S) {y z : Y} :
    z ∈ (τ e).unop.toPEquiv y ↔ y ∈ (τ e).unop.dom ∧ y = z := by
  have hτe : (τ e).unop ∈ idempotents (PartialPerm Y) :=
    mem_idempotents_unop_iff.mpr (hτ.map_mem_idempotents he)
  conv_lhs => rw [PartialPerm.mem_idempotents_iff_eq_partialId.mp hτe]
  exact PartialPerm.mem_toPEquiv_partialId_iff

private lemma mem_mul_idempotent_toPEquiv_iff (hτ : IsStrongPremorphism τ) {t e : S}
    (he : e ∈ idempotents S) {y z : Y} :
    z ∈ (τ (t * e)).unop.toPEquiv y ↔ y ∈ (τ e).unop.dom ∧ z ∈ (τ t).unop.toPEquiv y := by
  have hidem := ((hτ.toIsPremorphism.mono_tfae).out 1 2).mp (fun _ _ h ↦ hτ.mono h)
  have hmul : τ (t * e) = τ t * τ e := by
    simpa only [← hτ.toIsPremorphism.map_star, star_mul, star_star,
      star_eq_self_of_mem_idempotents he] using congrArg star (hidem e he (star t))
  rw [hmul, PartialPerm.mem_unop_mul_iff]
  simp only [mem_idempotent_toPEquiv_iff hτ.toIsPremorphism he]
  exact ⟨fun ⟨_, ⟨hy, hyw⟩, hzw⟩ ↦ ⟨hy, hyw ▸ hzw⟩, fun ⟨hy, hzy⟩ ↦ ⟨y, ⟨hy, rfl⟩, hzy⟩⟩

private abbrev GlobDom (τ : S → (PartialPerm Y)ᵐᵒᵖ) : Type (max u v) :=
  {p : S × Y // p.2 ∈ (τ (star p.1 * p.1)).unop.dom}

private def globRel (τ : S → (PartialPerm Y)ᵐᵒᵖ) (p q : GlobDom τ) : Prop :=
  q.val.2 ∈ (τ (star q.val.1 * p.val.1)).unop.toPEquiv p.val.2

private lemma globRel_equivalence (hτ : IsStrongPremorphism τ) : Equivalence (globRel τ) where
  refl p := (mem_idempotent_toPEquiv_iff hτ.toIsPremorphism
    (star_mul_self_mem_idempotents p.val.1)).mpr ⟨p.property, rfl⟩
  symm {p q} h := by
    have hstar : star p.val.1 * q.val.1 = star (star q.val.1 * p.val.1) := by
        rw [star_mul, star_star]
    change p.val.2 ∈ (τ (star p.val.1 * q.val.1)).unop.toPEquiv q.val.2
    rw [hstar, hτ.toIsPremorphism.map_star, MulOpposite.unop_star, PartialPerm.toPEquiv_star]
    exact (PEquiv.mem_iff_mem _).mpr h
  trans {p q r} hpq hqr := by
    have hprod : r.val.2 ∈ (τ (star r.val.1 * q.val.1) * τ
        (star q.val.1 * p.val.1)).unop.toPEquiv p.val.2 :=
      PartialPerm.mem_unop_mul_iff.mpr ⟨q.val.2, hpq, hqr⟩
    have h1 := (PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp
      (hτ.toIsPremorphism.mul_le (star r.val.1 * q.val.1) (star q.val.1 * p.val.1))
    have h2 : NaturalLE ((star r.val.1 * q.val.1) * (star q.val.1 * p.val.1))
        (star r.val.1 * p.val.1) := by
      simpa only [mul_assoc] using
        naturalLE_mul_idempotent_mul (a := star r.val.1) (b := p.val.1)
          (mul_star_self_mem_idempotents q.val.1)
    exact PartialPerm.le_iff_mem.mp (MulOpposite.unop_le_unop.mpr
      (h1.trans ((PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp
          (hτ.mono h2)))) p.val.2 r.val.2 hprod

private def globSetoid (hτ : IsStrongPremorphism τ) : Setoid (GlobDom τ) :=
  ⟨globRel τ, globRel_equivalence hτ⟩

private lemma glob_mul_rel (hτ : IsStrongPremorphism τ) {r : S} {p q : GlobDom τ}
    (hpq : globRel τ p q) (hrp : p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom) :
    q.val.2 ∈ (τ (star (r * q.val.1) * (r * p.val.1))).unop.toPEquiv p.val.2 := by
  have heq : star (r * q.val.1) * (r * p.val.1) =
      (star q.val.1 * p.val.1) * (star (r * p.val.1) * (r * p.val.1)) := by
    calc star (r * q.val.1) * (r * p.val.1)
        = star q.val.1 * ((star r * r) * (p.val.1 * star p.val.1)) * p.val.1 := by
            conv_lhs => rw [← InverseSemigroup.mul_star_mul_self p.val.1]
            rw [star_mul]; simp only [mul_assoc]
      _ = star q.val.1 * ((p.val.1 * star p.val.1) * (star r * r)) * p.val.1 := by
            rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents r)
              (mul_star_self_mem_idempotents p.val.1)]
      _ = (star q.val.1 * p.val.1) * (star (r * p.val.1) * (r * p.val.1)) := by
            rw [star_mul]; simp only [mul_assoc]
  rw [heq, mem_mul_idempotent_toPEquiv_iff hτ (star_mul_self_mem_idempotents (r * p.val.1))]
  exact ⟨hrp, hpq⟩

private lemma glob_mul_dom (hτ : IsStrongPremorphism τ) {r : S} {p q : GlobDom τ}
    (hpq : globRel τ p q) (hrp : p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom) :
    q.val.2 ∈ (τ (star (r * q.val.1) * (r * q.val.1))).unop.dom := by
  have hdom := hτ.toIsPremorphism.ran_subset_dom_mul_star (star (r * q.val.1) * (r * p.val.1))
    (PartialPerm.mem_ran_iff.mpr ⟨p.val.2, glob_mul_rel hτ hpq hrp⟩)
  have hle : NaturalLE ((star (r * q.val.1) * (r * p.val.1)) * star (star (r * q.val.1) *
      (r * p.val.1)))
      (star (r * q.val.1) * (r * q.val.1)) := by
    simpa only [star_mul, star_star, mul_assoc] using
      naturalLE_mul_idempotent_mul (a := star (r * q.val.1)) (b := r * q.val.1)
        (mul_star_self_mem_idempotents (r * p.val.1))
  exact mem_dom_of_naturalLE hτ hle hdom

private noncomputable def globActFun (hτ : IsStrongPremorphism τ) (r : S) :
    Quotient (globSetoid hτ) → Option (Quotient (globSetoid hτ)) :=
  Quotient.lift (fun p : GlobDom τ ↦
    have := Classical.propDecidable (p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom)
    if h : p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom then
      some (Quotient.mk (globSetoid hτ) ⟨(r * p.val.1, p.val.2), h⟩) else none) fun p q hpq ↦ by
    classical
    by_cases hrp : p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom
    · simp only [hrp, glob_mul_dom hτ hpq hrp, ↓reduceDIte, Option.some.injEq]
      exact Quotient.sound (glob_mul_rel hτ hpq hrp)
    · have hrq : ¬ q.val.2 ∈ (τ (star (r * q.val.1) * (r * q.val.1))).unop.dom :=
        fun h ↦ hrp (glob_mul_dom hτ ((globRel_equivalence hτ).symm hpq) h)
      simp only [hrp, hrq, ↓reduceDIte]

private lemma globActFun_star_of_eq_some (hτ : IsStrongPremorphism τ) (r : S)
    {x x' : Quotient (globSetoid hτ)} (h : globActFun hτ r x = some x') :
    globActFun hτ (star r) x' = some x := by
  classical
  induction x using Quotient.inductionOn with
  | h p =>
    change (if h : _ then some _ else none) = some x' at h
    split_ifs at h with hrp; rcases h with ⟨⟩; change (if h : _ then some _ else none) = some _
    have hprod : star (star r * (r * p.val.1)) * (star r * (r * p.val.1)) =
        star (r * p.val.1) * (r * p.val.1) := by
      simpa only [star_mul, star_star, mul_assoc] using
        congrArg (fun u ↦ star p.val.1 * u * r * p.val.1) (star_mul_self_mul_star r)
    simp only [hprod ▸ hrp, ↓reduceDIte, Option.some.injEq]
    refine Quotient.sound ?_
    change p.val.2 ∈ (τ (star p.val.1 * (star r * (r * p.val.1)))).unop.toPEquiv p.val.2
    rw [show star p.val.1 * (star r * (r * p.val.1)) = star (r * p.val.1) * (r * p.val.1) by
      rw [star_mul]; simp only [mul_assoc]]
    exact (mem_idempotent_toPEquiv_iff hτ.toIsPremorphism
      (star_mul_self_mem_idempotents (r * p.val.1))).mpr ⟨hrp, rfl⟩

private abbrev GlobSpace (hτ : IsStrongPremorphism τ) : Type (max u v) :=
  Quotient (globSetoid hτ) ⊕ {y : Y // ∀ e ∈ idempotents S, y ∉ (τ e).unop.dom}

private noncomputable def globPEquiv (hτ : IsStrongPremorphism τ) (r : S) :
    GlobSpace hτ ≃. GlobSpace hτ where
  toFun x := match x with | Sum.inl q => (globActFun hτ r q).map Sum.inl | Sum.inr _ => none
  invFun x := match x with | Sum.inl q => (globActFun hτ (star r) q).map Sum.inl | Sum.inr _ => none
  inv x x' := by
    cases x <;> cases x'
    · simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right]
      exact ⟨fun h ↦ by simpa only [star_star] using globActFun_star_of_eq_some hτ (star r) h,
        globActFun_star_of_eq_some hτ r⟩
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false]
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false]
    · simp only [reduceCtorEq]

private lemma mem_globPEquiv_inl_iff (hτ : IsStrongPremorphism τ) (r : S) (p : GlobDom τ)
    (x' : GlobSpace hτ) :
    x' ∈ (globPEquiv hτ r) (Sum.inl (Quotient.mk (globSetoid hτ) p)) ↔
      ∃ h : p.val.2 ∈ (τ (star (r * p.val.1) * (r * p.val.1))).unop.dom,
        x' = Sum.inl (Quotient.mk (globSetoid hτ) ⟨(r * p.val.1, p.val.2), h⟩) := by
  classical
  change (Option.map Sum.inl (if h : _ then some _ else none)) = some x' ↔ _
  split_ifs with hdom
  · simp only [Option.map_some, Option.some.injEq, hdom, exists_true_left, eq_comm]
  · simp only [Option.map_none, reduceCtorEq, hdom, IsEmpty.exists_iff]

private noncomputable def globHom (hτ : IsStrongPremorphism τ) :
    S →ₙ* (PartialPerm (GlobSpace hτ))ᵐᵒᵖ where
  toFun r := MulOpposite.op ⟨globPEquiv hτ r⟩
  map_mul' r₁ r₂ := MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun x x'' ↦ by
    rw [PartialPerm.mem_unop_mul_iff]
    cases x with
    | inr _ =>
      simp only [MulOpposite.unop_op, globPEquiv, PEquiv.coe_mk_apply, Option.not_mem_none,
        false_and, exists_false]
    | inl q =>
      induction q using Quotient.inductionOn with
      | h p =>
        change x'' ∈ (globPEquiv hτ (r₁ * r₂)) (Sum.inl _) ↔
          ∃ x', x' ∈ (globPEquiv hτ r₂) (Sum.inl _) ∧ x'' ∈ (globPEquiv hτ r₁) x'
        rw [mem_globPEquiv_inl_iff]
        constructor
        · rintro ⟨hdom12, rfl⟩
          have hle : NaturalLE (star ((r₁ * r₂) * p.val.1) * ((r₁ * r₂) * p.val.1))
              (star (r₂ * p.val.1) * (r₂ * p.val.1)) := by
            simpa only [star_mul, mul_assoc] using naturalLE_mul_idempotent_mul
              (a := star (r₂ * p.val.1)) (b := r₂ * p.val.1) (star_mul_self_mem_idempotents r₁)
          have hdom2 := mem_dom_of_naturalLE hτ hle hdom12
          refine ⟨Sum.inl (Quotient.mk (globSetoid hτ) ⟨(r₂ * p.val.1, p.val.2), hdom2⟩),
            (mem_globPEquiv_inl_iff hτ r₂ p _).mpr ⟨hdom2, rfl⟩,
            (mem_globPEquiv_inl_iff hτ r₁ _ _).mpr ⟨mul_assoc r₁ r₂ p.val.1 ▸ hdom12,
              congrArg (Sum.inl ∘ Quotient.mk (globSetoid hτ))
                (Subtype.ext (Prod.ext (mul_assoc r₁ r₂ p.val.1) rfl))⟩⟩
        · rintro ⟨x', hx', hx''⟩
          rcases (mem_globPEquiv_inl_iff hτ r₂ p x').mp hx' with ⟨_, rfl⟩
          rcases (mem_globPEquiv_inl_iff hτ r₁ _ x'').mp hx'' with ⟨hdom1, rfl⟩
          exact ⟨(mul_assoc r₁ r₂ p.val.1).symm ▸ hdom1,
            congrArg (Sum.inl ∘ Quotient.mk (globSetoid hτ))
              (Subtype.ext (Prod.ext (mul_assoc r₁ r₂ p.val.1).symm rfl))⟩

private noncomputable def globEmbed (hτ : IsStrongPremorphism τ) (y : Y) : GlobSpace hτ :=
  have := Classical.propDecidable (∃ e ∈ idempotents S, y ∈ (τ e).unop.dom)
  if h : ∃ e ∈ idempotents S, y ∈ (τ e).unop.dom then
    Sum.inl (Quotient.mk (globSetoid hτ) ⟨(h.choose, y), by
      have he := h.choose_spec.1
      simpa only [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he] using
        h.choose_spec.2⟩)
  else Sum.inr ⟨y, fun e he hy ↦ h ⟨e, he, hy⟩⟩

private lemma globEmbed_eq_inl (hτ : IsStrongPremorphism τ) {e : S} (he : e ∈ idempotents S)
    {y : Y} (hy : y ∈ (τ e).unop.dom) :
    globEmbed hτ y = Sum.inl (Quotient.mk (globSetoid hτ) ⟨(e, y), by
      simpa only [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he] using hy⟩) := by
  classical
  have hex : ∃ e' ∈ idempotents S, y ∈ (τ e').unop.dom := ⟨e, he, hy⟩
  dsimp only [globEmbed]; simp only [hex, ↓reduceDIte, Sum.inl.injEq]
  refine Quotient.sound ?_
  change y ∈ (τ (star e * hex.choose)).unop.toPEquiv y
  rw [star_eq_self_of_mem_idempotents he, mem_mul_idempotent_toPEquiv_iff hτ hex.choose_spec.1]
  exact ⟨hex.choose_spec.2, (mem_idempotent_toPEquiv_iff hτ.toIsPremorphism he).mpr ⟨hy, rfl⟩⟩

private lemma globEmbed_injective (hτ : IsStrongPremorphism τ) :
    Function.Injective (globEmbed hτ) := fun y₁ y₂ h ↦ by
  classical
  dsimp only [globEmbed] at h
  split_ifs at h with h1 h2
  · have hrel : y₂ ∈ (τ (star h2.choose * h1.choose)).unop.toPEquiv y₁ :=
      Quotient.exact (Sum.inl.inj h)
    have hidem : star h2.choose * h1.choose ∈ idempotents S := by
      rw [star_eq_self_of_mem_idempotents h2.choose_spec.1]
      exact mul_mem_idempotents h2.choose_spec.1 h1.choose_spec.1
    exact ((mem_idempotent_toPEquiv_iff hτ.toIsPremorphism hidem).mp hrel).2
  · exact Subtype.ext_iff.mp (Sum.inr.inj h)

private theorem isGlobalizableAction_of_isStrongPremorphism (hτ : IsStrongPremorphism τ) :
    IsGlobalizableAction τ := by
  refine ⟨GlobSpace hτ, globHom hτ, globEmbed hτ, globEmbed_injective hτ, fun r ↦ ?_⟩
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun y z ↦ ?_)
  rw [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff]
  change z ∈ (τ r).unop.toPEquiv y ↔ globEmbed hτ z ∈ (globPEquiv hτ r) (globEmbed hτ y)
  constructor
  · intro h
    have hy := hτ.toIsPremorphism.dom_subset_dom_star_mul r (PartialPerm.mem_dom_iff.mpr ⟨z, h⟩)
    have hz := hτ.toIsPremorphism.ran_subset_dom_mul_star r (PartialPerm.mem_ran_iff.mpr ⟨y, h⟩)
    rw [globEmbed_eq_inl hτ (star_mul_self_mem_idempotents r) hy,
      globEmbed_eq_inl hτ (mul_star_self_mem_idempotents r) hz, mem_globPEquiv_inl_iff]
    have hmul_r : r * (star r * r) = r := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
    refine ⟨hmul_r.symm ▸ hy, congrArg Sum.inl (Quotient.sound ?_).symm⟩
    change z ∈ (τ (star (r * star r) * (r * (star r * r)))).unop.toPEquiv y
    rwa [show star (r * star r) * (r * (star r * r)) = r by
      rw [hmul_r, star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents r),
        InverseSemigroup.mul_star_mul_self]]
  · intro h
    classical
    dsimp only [globEmbed] at h
    split_ifs at h with hy hz hz
    · rcases (mem_globPEquiv_inl_iff hτ r _ _).mp h with ⟨_, hEq⟩
      have hrel : z ∈ (τ (star hz.choose * (r * hy.choose))).unop.toPEquiv y :=
        Quotient.exact (Sum.inl.inj hEq).symm
      have hle : NaturalLE (star hz.choose * (r * hy.choose)) r := NaturalLE.trans
        ((exists_idempotent_mul_iff _ _).mp ⟨hz.choose, hz.choose_spec.1,
          congrArg (· * _) (star_eq_self_of_mem_idempotents hz.choose_spec.1)⟩)
        ((exists_mul_idempotent_iff _ _).mp ⟨hy.choose, hy.choose_spec.1, rfl⟩)
      exact PartialPerm.le_iff_mem.mp (MulOpposite.unop_le_unop.mpr
        ((PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp (hτ.mono hle))) y z hrel
    · rcases (mem_globPEquiv_inl_iff hτ r _ _).mp h with ⟨_, hEq⟩; exact nomatch hEq
    · exact False.elim (Option.not_mem_none _ h)
    · exact False.elim (Option.not_mem_none _ h)

end GouldHollingsConstruction

/-- **Gould–Hollings Globalization Theorem**: for a premorphism $\tau : S \to \mathcal{I}(Y)$ of an
inverse semigroup $S$ on a set $Y$, globalizability, order-preservation with respect to `NaturalLE`,
being a strong premorphism, and multiplicativity on left idempotent products are all equivalent. -/
theorem isGlobalizableAction_tfae {S : Type u} [InverseSemigroup S] {Y : Type v}
    {τ : S → (PartialPerm Y)ᵐᵒᵖ} (hτ : IsPremorphism τ) :
    [IsGlobalizableAction τ,
      ∀ s t : S, NaturalLE s t → τ s ≤ τ t,
      IsStrongPremorphism τ,
      ∀ e ∈ idempotents S, ∀ t : S, τ (e * t) = τ e * τ t].TFAE := by
  tfae_have 1 → 3 := IsGlobalizableAction.isStrongPremorphism
  tfae_have 3 → 2 := fun h s t hst ↦ (PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp (h.mono hst)
  tfae_have 2 → 3 := fun h ↦
    ⟨hτ, fun s t hst ↦ (PartialPerm.naturalLE_mulOpposite_iff_le _ _).mpr (h s t hst)⟩
  tfae_have 3 → 1 := isGlobalizableAction_of_isStrongPremorphism
  tfae_have 3 ↔ 4 := by
    rw [isStrongPremorphism_iff, and_iff_right hτ]; exact (hτ.mono_tfae).out 1 2
  tfae_finish

end Globalization

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- The identity action on `(PartialPerm ℕ)ᵐᵒᵖ` is a strong premorphism. -/
theorem isStrongPremorphism_id_partialPerm_nat :
    IsStrongPremorphism (id : (PartialPerm ℕ)ᵐᵒᵖ → (PartialPerm ℕ)ᵐᵒᵖ) :=
  IsStrongPremorphism.of_mulHom (MulHom.id (PartialPerm ℕ)ᵐᵒᵖ)

/-- Positive `[Nontrivial]` witness: the identity action on `(PartialPerm ℕ)ᵐᵒᵖ` is globalizable. -/
theorem isGlobalizableAction_id_partialPerm_nat :
    IsGlobalizableAction (id : (PartialPerm ℕ)ᵐᵒᵖ → (PartialPerm ℕ)ᵐᵒᵖ) :=
  ⟨ℕ, MulHom.id (PartialPerm ℕ)ᵐᵒᵖ, id, Function.injective_id,
    fun f ↦ (PartialPerm.pullbackInjOp_id f).symm⟩

/-- A concrete non-monotone premorphism `(PartialPerm ℕ)ᵐᵒᵖ → (PartialPerm ℕ)ᵐᵒᵖ` sending the empty
partial bijection to $\mathrm{id}_{\mathbb{N}}$ and every nonempty partial bijection to
$\mathrm{id}_{\{0\}}$. -/
noncomputable def nonStrongPremorphismNat (f : (PartialPerm ℕ)ᵐᵒᵖ) : (PartialPerm ℕ)ᵐᵒᵖ :=
  have := Classical.propDecidable (f = MulOpposite.op ⟨⊥⟩)
  if f = MulOpposite.op ⟨⊥⟩ then MulOpposite.op (PartialPerm.partialId Set.univ)
  else MulOpposite.op (PartialPerm.partialId {0})

lemma nonStrongPremorphismNat_def (f : (PartialPerm ℕ)ᵐᵒᵖ) :
    nonStrongPremorphismNat f =
      (have := Classical.propDecidable (f = MulOpposite.op ⟨⊥⟩)
      if f = MulOpposite.op ⟨⊥⟩ then MulOpposite.op (PartialPerm.partialId Set.univ)
      else MulOpposite.op (PartialPerm.partialId {0})) := rfl

/-- `nonStrongPremorphismNat` is a premorphism on the nontrivial inverse semigroup
`(PartialPerm ℕ)ᵐᵒᵖ`. -/
theorem isPremorphism_nonStrongPremorphismNat : IsPremorphism nonStrongPremorphismNat := by
  classical
  have hstar_bot : star (MulOpposite.op ⟨⊥⟩ : (PartialPerm ℕ)ᵐᵒᵖ) = MulOpposite.op ⟨⊥⟩ :=
    MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun _ _ ↦ by
      simp only [MulOpposite.unop_star, MulOpposite.unop_op, PartialPerm.toPEquiv_star,
        PEquiv.mem_iff_mem, PEquiv.bot_apply, Option.not_mem_none]
  have hmul_bot : ∀ f g : (PartialPerm ℕ)ᵐᵒᵖ,
      f = MulOpposite.op ⟨⊥⟩ ∨ g = MulOpposite.op ⟨⊥⟩ → f * g = MulOpposite.op ⟨⊥⟩ := by
    rintro f g (rfl | rfl) <;> exact MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun _ _ ↦
      by simp only [PartialPerm.mem_unop_mul_iff, MulOpposite.unop_op, PEquiv.bot_apply,
        Option.not_mem_none, false_and, and_false, exists_false]
  refine ⟨fun s ↦ ?_, fun s t ↦ ?_⟩
  · dsimp only [nonStrongPremorphismNat]
    have hiff : star s = MulOpposite.op ⟨⊥⟩ ↔ s = MulOpposite.op ⟨⊥⟩ :=
      ⟨fun h ↦ by simpa only [star_star, hstar_bot] using congrArg star h, fun h ↦ h ▸ hstar_bot⟩
    simp only [hiff]; split_ifs <;> rw [← MulOpposite.op_star, PartialPerm.star_partialId]
  · rw [PartialPerm.naturalLE_mulOpposite_iff_le]; dsimp only [nonStrongPremorphismNat]
    by_cases hst : s * t = MulOpposite.op ⟨⊥⟩
    · simp only [hst, ↓reduceIte]
      split_ifs <;> rw [← MulOpposite.op_mul, PartialPerm.partialId_mul_partialId,
        MulOpposite.op_le_op, PartialPerm.partialId_le_partialId_iff] <;> exact Set.subset_univ _
    · have hs : s ≠ MulOpposite.op ⟨⊥⟩ := fun h ↦ hst (hmul_bot s t (Or.inl h))
      have ht : t ≠ MulOpposite.op ⟨⊥⟩ := fun h ↦ hst (hmul_bot s t (Or.inr h))
      simp only [hst, hs, ht, ↓reduceIte, ← MulOpposite.op_mul, PartialPerm.partialId_mul_partialId,
        Set.inter_self, le_rfl]

/-- Negative `[Nontrivial]` separation witness: `nonStrongPremorphismNat` fails monotonicity, hence
is not a strong premorphism. -/
theorem not_isStrongPremorphism_nonStrongPremorphismNat :
    ¬ IsStrongPremorphism nonStrongPremorphismNat := by
  classical
  intro hstrong
  have hst : NaturalLE (MulOpposite.op ⟨⊥⟩ : (PartialPerm ℕ)ᵐᵒᵖ)
      (MulOpposite.op (PartialPerm.partialId {0})) :=
    (PartialPerm.naturalLE_mulOpposite_iff_le _ _).mpr <| MulOpposite.op_le_op.mpr
      (PartialPerm.le_iff_mem.mpr fun _ _ h ↦ False.elim (Option.not_mem_none _ h))
  have ht_ne : (MulOpposite.op (PartialPerm.partialId {0}) : (PartialPerm ℕ)ᵐᵒᵖ) ≠
      MulOpposite.op ⟨⊥⟩ := fun h ↦ by
    have hEq : PartialPerm.partialId ({0} : Set ℕ) = ⟨⊥⟩ := MulOpposite.op_injective h
    have hmem : (0 : ℕ) ∈ (PartialPerm.partialId ({0} : Set ℕ)).toPEquiv 0 :=
      PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_singleton 0, rfl⟩
    exact Option.not_mem_none 0 (hEq ▸ hmem)
  have hle := (PartialPerm.naturalLE_mulOpposite_iff_le _ _).mp (hstrong.mono hst)
  dsimp only [nonStrongPremorphismNat] at hle; simp only [↓reduceIte, ht_ne] at hle
  have hsub : (Set.univ : Set ℕ) ⊆ {0} :=
    PartialPerm.partialId_le_partialId_iff.mp (MulOpposite.op_le_op.mp hle)
  exact absurd (Set.mem_singleton_iff.mp (hsub (Set.mem_univ 1))) (by decide)

/-- Negative `[Nontrivial]` witness: `nonStrongPremorphismNat` is not a globalizable action. -/
theorem not_isGlobalizableAction_nonStrongPremorphismNat :
    ¬ IsGlobalizableAction nonStrongPremorphismNat :=
  fun h ↦ not_isStrongPremorphism_nonStrongPremorphismNat h.isStrongPremorphism

end NontrivialWitnesses

end InverseSemigroup
