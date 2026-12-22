module

public import PaperLib.Topology.UniformSpace.ConvergenceSpace.Separation
public import PaperLib.Topology.UniformSpace.ConvergenceSpace.TopologicalOver

/-!
# Kent, Choquet, and Pretopological Convergence Spaces and Modifications

This module develops functional filter convergence operators `L : Filter X → Set X`, Kent
convergence spaces, limit spaces, Choquet (pseudotopological) spaces, and pretopological spaces,
together with their universal reflective modifications (`limitModification`,
`choquetModification`, and `pretopologicalModification`), the canonical equivalence
`FilterConvergence.limitSpaceEquivConvergenceSpace` with relational `PaperLib.ConvergenceSpace`
structures, compatibility bridges across `PaperLib.ConvergenceSpace.limitOp` and
`PaperLib.ConvergenceSpace.vicinity`, and strict `[Nontrivial]` separation witnesses at every
level of the convergence hierarchy.

## Main declarations

- `FilterConvergence.IsPreconvergence`, `FilterConvergence.IsCentered`,
  `FilterConvergence.IsKentSpace`, `FilterConvergence.IsContinuous`,
  `FilterConvergence.IsInitial`, `FilterConvergence.IsEmbedding`, `FilterConvergence.IsFiner`,
  `FilterConvergence.topologicalLimit`, `FilterConvergence.sierpinskiLimit`: filter limit
  operators, Kent convergence spaces, morphisms, fineness, and topological and Sierpiński models.
- `FilterConvergence.IsLimitSpace`, `FilterConvergence.limitModification`,
  `FilterConvergence.IsChoquetSpace`, `FilterConvergence.choquetModification`,
  `FilterConvergence.IsPretopologicalSpace`, `FilterConvergence.nhds`,
  `FilterConvergence.pretopologicalModification`,
  `FilterConvergence.limitSpaceEquivConvergenceSpace`,
  `FilterConvergence.nhds_limitOp_eq_vicinity`: convergence hierarchy, universal reflective
  modifications, equivalence with `PaperLib.ConvergenceSpace`, and neighborhood-vicinity bridge.
- `FilterConvergence.twoRayLimit`, `FilterConvergence.cofiniteIioLimit`,
  `FilterConvergence.principalChoquetLimit`: strict separation counterexamples separating Kent,
  limit, Choquet, and pretopological convergence spaces.
-/

public section

section ConvergenceSpaceAliases

namespace ConvergenceSpace

/-- Alias for `PaperLib.ConvergenceSpace.IsChoquet`. -/
abbrev IsChoquet := @PaperLib.ConvergenceSpace.IsChoquet

/-- Alias for `PaperLib.ConvergenceSpace.IsChoquet.mk`. -/
abbrev IsChoquet.mk := @PaperLib.ConvergenceSpace.IsChoquet.mk

/-- Alias for `PaperLib.ConvergenceSpace.IsChoquet.converges_of_ultrafilter`. -/
lemma IsChoquet.converges_of_ultrafilter {X : Type*} {inst : PaperLib.ConvergenceSpace X}
    [self : IsChoquet X] {𝔵 : Filter X} {x : X} :
    (∀ U : Ultrafilter X, (U : Filter X) ≤ 𝔵 →
      PaperLib.ConvergenceSpace.Converges (U : Filter X) x) →
    PaperLib.ConvergenceSpace.Converges 𝔵 x :=
  PaperLib.ConvergenceSpace.IsChoquet.converges_of_ultrafilter

/-- Alias for `PaperLib.ConvergenceSpace.isChoquet_iff`. -/
lemma isChoquet_iff {X : Type*} [PaperLib.ConvergenceSpace X] :
    IsChoquet X ↔ ∀ {𝔵 : Filter X} {x : X},
      (∀ U : Ultrafilter X, (U : Filter X) ≤ 𝔵 →
        PaperLib.ConvergenceSpace.Converges (U : Filter X) x) →
      PaperLib.ConvergenceSpace.Converges 𝔵 x :=
  PaperLib.ConvergenceSpace.isChoquet_iff

/-- Alias for `PaperLib.ConvergenceSpace.sSup_converges`. -/
lemma sSup_converges {X : Type*} [PaperLib.ConvergenceSpace X]
    [PaperLib.ConvergenceSpace.IsPretopological X] {Φ : Set (Filter X)} {x : X}
    (hΦ : ∀ 𝔵 ∈ Φ, PaperLib.ConvergenceSpace.Converges 𝔵 x) :
    PaperLib.ConvergenceSpace.Converges (sSup Φ) x :=
  PaperLib.ConvergenceSpace.sSup_converges hΦ

/-- Alias for `PaperLib.ConvergenceSpace.isPretopological_iff_sSup_converges`. -/
lemma isPretopological_iff_sSup_converges {X : Type*} [PaperLib.ConvergenceSpace X] :
    PaperLib.ConvergenceSpace.IsPretopological X ↔
      ∀ {Φ : Set (Filter X)} {x : X},
        (∀ 𝔵 ∈ Φ, PaperLib.ConvergenceSpace.Converges 𝔵 x) →
        PaperLib.ConvergenceSpace.Converges (sSup Φ) x :=
  PaperLib.ConvergenceSpace.isPretopological_iff_sSup_converges

/-- Alias for `PaperLib.ConvergenceSpace.instIsChoquetOfIsPretopological`. -/
lemma instIsChoquetOfIsPretopological (X : Type*) [PaperLib.ConvergenceSpace X]
    [PaperLib.ConvergenceSpace.IsPretopological X] : IsChoquet X :=
  PaperLib.ConvergenceSpace.instIsChoquetOfIsPretopological

/-- Alias for `PaperLib.ConvergenceSpace.limitOp`. -/
abbrev limitOp := @PaperLib.ConvergenceSpace.limitOp

/-- Alias for `PaperLib.ConvergenceSpace.limitOp_def`. -/
lemma limitOp_def (X : Type*) [PaperLib.ConvergenceSpace X] (F : Filter X) :
    limitOp X F = {x : X | PaperLib.ConvergenceSpace.Converges F x} :=
  rfl

/-- Alias for `PaperLib.ConvergenceSpace.mem_limitOp_iff`. -/
lemma mem_limitOp_iff {X : Type*} [PaperLib.ConvergenceSpace X] {F : Filter X} {x : X} :
    x ∈ limitOp X F ↔ PaperLib.ConvergenceSpace.Converges F x :=
  Iff.rfl

end ConvergenceSpace

end ConvergenceSpaceAliases

section FilterConvergenceBasic
namespace FilterConvergence
open Filter Topology
variable {X Y Z : Type*}

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is a *preconvergence*
if $\mathcal{F} \le \mathcal{G}$ implies $L(\mathcal{G}) \subseteq L(\mathcal{F})$. -/
@[expose] def IsPreconvergence (L : Filter X → Set X) : Prop :=
  ∀ ⦃F G : Filter X⦄, F ≤ G → L G ⊆ L F

/-- Unfolding characterization of `FilterConvergence.IsPreconvergence`. -/
@[grind =]
lemma isPreconvergence_iff {L : Filter X → Set X} :
    IsPreconvergence L ↔ ∀ ⦃F G : Filter X⦄, F ≤ G → L G ⊆ L F := Iff.rfl

/-- A filter limit operator is a preconvergence iff it is antitone in the filter order. -/
lemma isPreconvergence_iff_antitone {L : Filter X → Set X} :
    IsPreconvergence L ↔ Antitone L := Iff.rfl

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is *centered* (Point
Axiom) if $x \in L(\mathrm{pure}\, x)$ for every $x \in X$. -/
@[expose] def IsCentered (L : Filter X → Set X) : Prop := ∀ x : X, x ∈ L (pure x)

/-- Unfolding characterization of `FilterConvergence.IsCentered`. -/
@[grind =]
lemma isCentered_iff {L : Filter X → Set X} : IsCentered L ↔ ∀ x : X, x ∈ L (pure x) := Iff.rfl

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is a *Kent convergence
structure* if it is a centered preconvergence. -/
@[expose] def IsKentSpace (L : Filter X → Set X) : Prop := IsPreconvergence L ∧ IsCentered L

/-- Unfolding characterization of `FilterConvergence.IsKentSpace`. -/
@[grind =]
lemma isKentSpace_iff {L : Filter X → Set X} :
    IsKentSpace L ↔ IsPreconvergence L ∧ IsCentered L := Iff.rfl

/-- A Kent convergence space is a preconvergence. -/
lemma IsKentSpace.isPreconvergence {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsPreconvergence L := hL.1

/-- A Kent convergence space is centered. -/
lemma IsKentSpace.isCentered {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsCentered L := hL.2

/-- In any Kent convergence space $L$ on $X$, $L(\bot) = \mathrm{Set.univ}$. -/
lemma IsKentSpace.apply_bot {L : Filter X → Set X} (hL : IsKentSpace L) :
    L ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ hL.1 bot_le (hL.2 x)

/-- A map $f : X \to Y$ between filter limit operators is *convergence-continuous* if
$x \in L_X(\mathcal{F})$ implies $f(x) \in L_Y(\mathrm{Filter.map}\, f\, \mathcal{F})$. -/
@[expose] def IsContinuous (L_X : Filter X → Set X) (L_Y : Filter Y → Set Y) (f : X → Y) :
    Prop :=
  ∀ ⦃F : Filter X⦄ ⦃x : X⦄, x ∈ L_X F → f x ∈ L_Y (Filter.map f F)

/-- Unfolding characterization of `FilterConvergence.IsContinuous`. -/
@[grind =]
lemma isContinuous_iff {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y} :
    IsContinuous L_X L_Y f ↔
      ∀ ⦃F : Filter X⦄ ⦃x : X⦄, x ∈ L_X F → f x ∈ L_Y (Filter.map f F) := Iff.rfl

/-- The identity map on any filter limit operator $L$ is convergence-continuous. -/
lemma isContinuous_id (L : Filter X → Set X) : IsContinuous L L id := fun _ _ hx ↦ by simpa using hx

/-- The composition of two convergence-continuous maps is convergence-continuous. -/
lemma IsContinuous.comp {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    {L_Z : Filter Z → Set Z} {g : Y → Z} {f : X → Y}
    (hg : IsContinuous L_Y L_Z g) (hf : IsContinuous L_X L_Y f) :
    IsContinuous L_X L_Z (g ∘ f) :=
  fun _ _ hx ↦ by rw [← Filter.map_map]; exact hg (hf hx)

/-- A map $f : X \to Y$ between filter limit operators is *initial* if
$x \in L_X(\mathcal{F}) \iff f(x) \in L_Y(\mathrm{Filter.map}\, f\, \mathcal{F})$. -/
@[expose] def IsInitial (L_X : Filter X → Set X) (L_Y : Filter Y → Set Y) (f : X → Y) : Prop :=
  ∀ ⦃F : Filter X⦄ ⦃x : X⦄, x ∈ L_X F ↔ f x ∈ L_Y (Filter.map f F)

/-- Unfolding characterization of `FilterConvergence.IsInitial`. -/
@[grind =]
lemma isInitial_iff {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y} :
    IsInitial L_X L_Y f ↔
      ∀ ⦃F : Filter X⦄ ⦃x : X⦄, x ∈ L_X F ↔ f x ∈ L_Y (Filter.map f F) := Iff.rfl

/-- The identity map on any filter limit operator $L$ is initial. -/
lemma isInitial_id (L : Filter X → Set X) : IsInitial L L id := fun _ _ ↦ by simp

/-- The composition of two initial maps is initial. -/
lemma IsInitial.comp {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    {L_Z : Filter Z → Set Z} {g : Y → Z} {f : X → Y}
    (hg : IsInitial L_Y L_Z g) (hf : IsInitial L_X L_Y f) :
    IsInitial L_X L_Z (g ∘ f) :=
  fun F x ↦ by rw [← Filter.map_map]; exact (@hf F x).trans (@hg (Filter.map f F) (f x))

/-- Every initial map between filter limit operators is convergence-continuous. -/
lemma IsInitial.isContinuous {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsInitial L_X L_Y f) : IsContinuous L_X L_Y f :=
  fun _ _ hx ↦ (@hf _ _).mp hx

/-- A map $f : X \to Y$ between filter limit operators is a *convergence embedding* if it is
injective and initial. -/
@[expose] def IsEmbedding (L_X : Filter X → Set X) (L_Y : Filter Y → Set Y) (f : X → Y) : Prop :=
  Function.Injective f ∧ IsInitial L_X L_Y f

/-- Unfolding characterization of `FilterConvergence.IsEmbedding`. -/
@[grind =]
lemma isEmbedding_iff {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y} :
    IsEmbedding L_X L_Y f ↔ Function.Injective f ∧ IsInitial L_X L_Y f := Iff.rfl

/-- The identity map on any filter limit operator $L$ is a convergence embedding. -/
lemma isEmbedding_id (L : Filter X → Set X) : IsEmbedding L L id :=
  ⟨Function.injective_id, isInitial_id L⟩

/-- The composition of two convergence embeddings is a convergence embedding. -/
lemma IsEmbedding.comp {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    {L_Z : Filter Z → Set Z} {g : Y → Z} {f : X → Y}
    (hg : IsEmbedding L_Y L_Z g) (hf : IsEmbedding L_X L_Y f) :
    IsEmbedding L_X L_Z (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Every convergence embedding is convergence-continuous. -/
lemma IsEmbedding.isContinuous {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y} {f : X → Y}
    (hf : IsEmbedding L_X L_Y f) : IsContinuous L_X L_Y f :=
  hf.2.isContinuous

/-- A filter limit operator $L_1$ is *finer* than $L_2$ if $L_1(\mathcal{F}) \subseteq
L_2(\mathcal{F})$ for every filter $\mathcal{F}$ on $X$. -/
@[expose] def IsFiner (L₁ L₂ : Filter X → Set X) : Prop := ∀ F : Filter X, L₁ F ⊆ L₂ F

/-- Unfolding characterization of `FilterConvergence.IsFiner`. -/
@[grind =]
lemma isFiner_iff {L₁ L₂ : Filter X → Set X} :
    IsFiner L₁ L₂ ↔ ∀ F : Filter X, L₁ F ⊆ L₂ F := Iff.rfl

/-- `FilterConvergence.IsFiner` coincides with the pointwise order `≤` on `Filter X → Set X`. -/
lemma isFiner_iff_le {L₁ L₂ : Filter X → Set X} : IsFiner L₁ L₂ ↔ L₁ ≤ L₂ := Iff.rfl

/-- Reflexivity of `FilterConvergence.IsFiner`. -/
lemma IsFiner.refl (L : Filter X → Set X) : IsFiner L L := fun _ ↦ Set.Subset.rfl

/-- Transitivity of `FilterConvergence.IsFiner`. -/
lemma IsFiner.trans {L₁ L₂ L₃ : Filter X → Set X}
    (h₁₂ : IsFiner L₁ L₂) (h₂₃ : IsFiner L₂ L₃) : IsFiner L₁ L₃ :=
  fun F ↦ (h₁₂ F).trans (h₂₃ F)

/-- $L_1$ is finer than $L_2$ on $X$ iff $\mathrm{id}_X : (X, L_1) \to (X, L_2)$ is
convergence-continuous. -/
lemma isFiner_iff_isContinuous_id {L₁ L₂ : Filter X → Set X} :
    IsFiner L₁ L₂ ↔ IsContinuous L₁ L₂ id := by
  simp [IsFiner, IsContinuous, Set.subset_def]

/-- Sierpiński filter limit operator on `Bool`: every filter converges to `false`, and a filter
$\mathcal{F}$ converges to `true` iff $\{\mathrm{true}\} \in \mathcal{F}$. -/
@[expose] def sierpinskiLimit (F : Filter Bool) : Set Bool :=
  {b : Bool | b = false ∨ ({true} : Set Bool) ∈ F}

/-- Definitional unfolding of `FilterConvergence.sierpinskiLimit`. -/
lemma sierpinskiLimit_def (F : Filter Bool) :
    sierpinskiLimit F = {b : Bool | b = false ∨ ({true} : Set Bool) ∈ F} := rfl

/-- Membership characterization for `FilterConvergence.sierpinskiLimit`. -/
@[simp, grind =]
lemma mem_sierpinskiLimit_iff {F : Filter Bool} {b : Bool} :
    b ∈ sierpinskiLimit F ↔ b = false ∨ ({true} : Set Bool) ∈ F := Iff.rfl

/-- The Sierpiński filter limit operator on `Bool` is a Kent convergence structure. -/
lemma isKentSpace_sierpinskiLimit : IsKentSpace sierpinskiLimit :=
  ⟨fun _ _ hFG _ hb ↦ hb.elim Or.inl (fun h ↦ Or.inr (hFG h)),
    fun b ↦ by cases b; exacts [Or.inl rfl, Or.inr rfl]⟩

/-- Under `FilterConvergence.sierpinskiLimit`, $L(\top) = \{\mathrm{false}\}$. -/
lemma sierpinskiLimit_top : sierpinskiLimit ⊤ = {false} := by
  ext b; cases b
  · simp
  · simp only [mem_sierpinskiLimit_iff, Bool.true_eq_false, Filter.mem_top, false_or,
      Set.mem_singleton_iff, iff_false]
    exact fun h ↦ Bool.false_ne_true (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ false))

/-- Under `FilterConvergence.sierpinskiLimit`, $L(\mathrm{pure}\, \mathrm{false}) =
\{\mathrm{false}\}$. -/
lemma sierpinskiLimit_pure_false : sierpinskiLimit (pure false) = {false} := by
  ext b; cases b <;> simp

/-- Under `FilterConvergence.sierpinskiLimit`, $L(\mathrm{pure}\, \mathrm{true}) =
\mathrm{Set.univ}$. -/
lemma sierpinskiLimit_pure_true : sierpinskiLimit (pure true) = Set.univ := by
  ext b; cases b <;> simp

/-- Under `FilterConvergence.sierpinskiLimit`, $L(\bot) = \mathrm{Set.univ}$. -/
lemma sierpinskiLimit_bot : sierpinskiLimit ⊥ = Set.univ := isKentSpace_sierpinskiLimit.apply_bot

end FilterConvergence
end FilterConvergenceBasic

section HierarchyAndModifications
namespace FilterConvergence
open Filter Topology
variable {X : Type*}

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is a *limit space* if
$L$ is a Kent convergence structure and $L(\mathcal{F}) \cap L(\mathcal{G}) \subseteq
L(\mathcal{F} \sqcup \mathcal{G})$ for all filters $\mathcal{F}, \mathcal{G}$ on $X$. -/
@[expose] def IsLimitSpace (L : Filter X → Set X) : Prop :=
  IsKentSpace L ∧ ∀ F G : Filter X, L F ∩ L G ⊆ L (F ⊔ G)

/-- Unfolding characterization of `FilterConvergence.IsLimitSpace`. -/
@[grind =]
lemma isLimitSpace_iff {L : Filter X → Set X} :
    IsLimitSpace L ↔ IsKentSpace L ∧ ∀ F G : Filter X, L F ∩ L G ⊆ L (F ⊔ G) := Iff.rfl

/-- Every limit space is a Kent convergence space. -/
lemma IsLimitSpace.isKentSpace {L : Filter X → Set X} (hL : IsLimitSpace L) :
    IsKentSpace L := hL.1

/-- Finite supremum preservation in a limit space: if $x \in L(G_i)$ for all $i \in s$, then
$x \in L(\bigsqcup_{i \in s} G_i)$. -/
lemma IsLimitSpace.finset_sup_mem {ι : Type*} {L : Filter X → Set X} (hL : IsLimitSpace L)
    (s : Finset ι) (G : ι → Filter X) {x : X} (hx : ∀ i ∈ s, x ∈ L (G i)) :
    x ∈ L (s.sup G) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, hL.1.apply_bot]; trivial
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact hL.2 (G a) (t.sup G) ⟨hx a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)⟩

/-- The Sierpiński filter limit operator on `Bool` is a limit space. -/
lemma isLimitSpace_sierpinskiLimit : IsLimitSpace sierpinskiLimit :=
  ⟨isKentSpace_sierpinskiLimit, fun _ _ b ⟨h₁, h₂⟩ ↦ match b with
    | false => Or.inl rfl
    | true => Or.inr (Filter.mem_sup.mpr
      ⟨h₁.elim (fun h ↦ Bool.noConfusion h) id, h₂.elim (fun h ↦ Bool.noConfusion h) id⟩)⟩

/-- Every limit space operator $L$ on $X$ induces a relational `PaperLib.ConvergenceSpace X`
structure with convergence relation $\{(\mathcal{F}, x) \mid x \in L(\mathcal{F})\}$. -/
@[expose, instance_reducible]
def IsLimitSpace.toConvergenceSpace {L : Filter X → Set X} (hL : IsLimitSpace L) :
    PaperLib.ConvergenceSpace X where
  converges := {p : Filter X × X | p.2 ∈ L p.1}
  pure_converges x := hL.1.2 x
  converges_of_le hFx hGF := hL.1.1 hGF hFx
  sup_converges hFx hGx := hL.2 _ _ ⟨hFx, hGx⟩

/-- Definitional unfolding of the convergence relation of `IsLimitSpace.toConvergenceSpace`. -/
lemma IsLimitSpace.toConvergenceSpace_def {L : Filter X → Set X} (hL : IsLimitSpace L) :
    hL.toConvergenceSpace.converges = {p : Filter X × X | p.2 ∈ L p.1} := rfl

/-- Convergence characterization for `FilterConvergence.IsLimitSpace.toConvergenceSpace`. -/
@[simp, grind norm]
lemma converges_toConvergenceSpace_iff {L : Filter X → Set X} (hL : IsLimitSpace L)
    {F : Filter X} {x : X} :
    @PaperLib.ConvergenceSpace.Converges X hL.toConvergenceSpace F x ↔ x ∈ L F :=
  @PaperLib.ConvergenceSpace.converges_iff X hL.toConvergenceSpace F x

/-- Every `PaperLib.ConvergenceSpace` structure on $X$ defines a limit space via
`PaperLib.ConvergenceSpace.limitOp`. -/
lemma isLimitSpace_limitOp (X : Type*) [PaperLib.ConvergenceSpace X] :
    IsLimitSpace (PaperLib.ConvergenceSpace.limitOp X) :=
  ⟨⟨fun _ _ h₁₂ _ hF ↦ PaperLib.ConvergenceSpace.Converges.of_le hF h₁₂,
    PaperLib.ConvergenceSpace.converges_pure⟩,
    fun _ _ _ ⟨h₁, h₂⟩ ↦ PaperLib.ConvergenceSpace.Converges.sup h₁ h₂⟩

/-- Canonical equivalence between limit space operators on $X$ and relational
`PaperLib.ConvergenceSpace` structures on $X$. -/
@[expose] def limitSpaceEquivConvergenceSpace (X : Type*) :
    {L : Filter X → Set X // IsLimitSpace L} ≃ PaperLib.ConvergenceSpace X where
  toFun L := L.property.toConvergenceSpace
  invFun inst := ⟨@PaperLib.ConvergenceSpace.limitOp X inst, @isLimitSpace_limitOp X inst⟩
  left_inv L := Subtype.ext (funext fun F ↦ Set.ext fun x ↦
    @PaperLib.ConvergenceSpace.converges_iff X L.property.toConvergenceSpace F x)
  right_inv inst := PaperLib.ConvergenceSpace.ext fun F x ↦
    (@PaperLib.ConvergenceSpace.converges_iff X inst F x).symm

/-- Definitional unfolding of `FilterConvergence.limitSpaceEquivConvergenceSpace`. -/
lemma limitSpaceEquivConvergenceSpace_def (X : Type*) :
    ⇑(limitSpaceEquivConvergenceSpace X) = fun L ↦ L.property.toConvergenceSpace := rfl

/-- Forward evaluation of `FilterConvergence.limitSpaceEquivConvergenceSpace`. -/
@[simp, grind =]
lemma limitSpaceEquivConvergenceSpace_apply (L : {L : Filter X → Set X // IsLimitSpace L}) :
    limitSpaceEquivConvergenceSpace X L = L.property.toConvergenceSpace := rfl

/-- Inverse evaluation of `FilterConvergence.limitSpaceEquivConvergenceSpace` as a subtype. -/
lemma limitSpaceEquivConvergenceSpace_symm_apply (inst : PaperLib.ConvergenceSpace X) :
    (limitSpaceEquivConvergenceSpace X).symm inst =
      ⟨@PaperLib.ConvergenceSpace.limitOp X inst, @isLimitSpace_limitOp X inst⟩ := rfl

/-- Underlying limit operator of the inverse of
`FilterConvergence.limitSpaceEquivConvergenceSpace`. -/
@[simp, grind =]
lemma coe_limitSpaceEquivConvergenceSpace_symm_apply (inst : PaperLib.ConvergenceSpace X) :
    ((limitSpaceEquivConvergenceSpace X).symm inst : Filter X → Set X) =
      @PaperLib.ConvergenceSpace.limitOp X inst := rfl

/-- Continuity between `PaperLib.ConvergenceSpace.limitOp` operators coincides with
`PaperLib.ConvergenceSpace.IsContinuous`. -/
lemma isContinuous_limitOp_iff {Y : Type*}
    [PaperLib.ConvergenceSpace X] [PaperLib.ConvergenceSpace Y] {f : X → Y} :
    IsContinuous (PaperLib.ConvergenceSpace.limitOp X)
        (PaperLib.ConvergenceSpace.limitOp Y) f ↔
      PaperLib.ConvergenceSpace.IsContinuous f := by
  rw [isContinuous_iff, PaperLib.ConvergenceSpace.isContinuous_iff]; rfl

/-- Initiality between `PaperLib.ConvergenceSpace.limitOp` operators coincides with
`PaperLib.ConvergenceSpace.IsInitialMap`. -/
lemma isInitial_limitOp_iff {Y : Type*}
    [PaperLib.ConvergenceSpace X] [PaperLib.ConvergenceSpace Y] {f : X → Y} :
    IsInitial (PaperLib.ConvergenceSpace.limitOp X)
        (PaperLib.ConvergenceSpace.limitOp Y) f ↔
      PaperLib.ConvergenceSpace.IsInitialMap f := by
  rw [isInitial_iff, PaperLib.ConvergenceSpace.isInitialMap_iff]
  exact ⟨fun h F x ↦ (@h F x).symm, fun h F x ↦ (h F x).symm⟩

variable (X) in
/-- Neighborhood filter limit operator of a topological space $X$, defined via
`PaperLib.ConvergenceSpace.limitOp` of `PaperLib.ConvergenceSpace.ofTopologicalSpace`. -/
@[expose] def topologicalLimit [TopologicalSpace X] (F : Filter X) : Set X :=
  @PaperLib.ConvergenceSpace.limitOp X (PaperLib.ConvergenceSpace.ofTopologicalSpace X) F

/-- Definitional unfolding of `FilterConvergence.topologicalLimit`. -/
lemma topologicalLimit_def (X : Type*) [TopologicalSpace X] (F : Filter X) :
    topologicalLimit X F = {x : X | F ≤ 𝓝 x} := rfl

/-- Membership characterization for `FilterConvergence.topologicalLimit`. -/
@[simp, grind =]
lemma mem_topologicalLimit_iff [TopologicalSpace X] {F : Filter X} {x : X} :
    x ∈ topologicalLimit X F ↔ F ≤ 𝓝 x := Iff.rfl

/-- Characterization of `FilterConvergence.topologicalLimit` via open neighborhoods. -/
lemma mem_topologicalLimit_iff_opens [TopologicalSpace X] {F : Filter X} {x : X} :
    x ∈ topologicalLimit X F ↔ ∀ U : Set X, IsOpen U → x ∈ U → U ∈ F := by
  rw [mem_topologicalLimit_iff, (nhds_basis_opens x).ge_iff]
  exact ⟨fun h U hU hxU ↦ h U ⟨hxU, hU⟩, fun h U ⟨hxU, hU⟩ ↦ h U hU hxU⟩

/-- Compatibility of topological convergence across `PaperLib.ConvergenceSpace.limitOp`,
`PaperLib.ConvergenceSpace.ofTopologicalSpace`, and `FilterConvergence.topologicalLimit`. -/
lemma limitOp_ofTopologicalSpace (X : Type*) [TopologicalSpace X] :
    @PaperLib.ConvergenceSpace.limitOp X (PaperLib.ConvergenceSpace.ofTopologicalSpace X) =
      topologicalLimit X := rfl

/-- For every topological space $X$, `FilterConvergence.topologicalLimit` is a Kent space. -/
lemma isKentSpace_topologicalLimit [TopologicalSpace X] :
    IsKentSpace (topologicalLimit X) :=
  (@isLimitSpace_limitOp X (PaperLib.ConvergenceSpace.ofTopologicalSpace X)).isKentSpace

/-- A map between topological spaces is continuous iff it is convergence-continuous with respect to
`FilterConvergence.topologicalLimit`. -/
lemma isContinuous_topologicalLimit_iff_continuous {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsContinuous (topologicalLimit X) (topologicalLimit Y) f ↔ Continuous f := by
  let _ := PaperLib.ConvergenceSpace.ofTopologicalSpace X
  let _ := PaperLib.ConvergenceSpace.ofTopologicalSpace Y
  exact (@isContinuous_limitOp_iff X Y _ _ f).trans
    (PaperLib.ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f)

/-- A map between topological spaces satisfies `Topology.IsInducing` iff it is initial with respect
to `FilterConvergence.topologicalLimit`. -/
lemma isInitial_topologicalLimit_iff_isInducing {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsInitial (topologicalLimit X) (topologicalLimit Y) f ↔ Topology.IsInducing f := by
  let _ := PaperLib.ConvergenceSpace.ofTopologicalSpace X
  let _ := PaperLib.ConvergenceSpace.ofTopologicalSpace Y
  exact (@isInitial_limitOp_iff X Y _ _ f).trans
    (PaperLib.ConvergenceSpace.isInitialMap_ofTopologicalSpace_iff_isInducing f)

/-- A map between topological spaces satisfies `Topology.IsEmbedding` iff it is a convergence
embedding with respect to `FilterConvergence.topologicalLimit`. -/
lemma isEmbedding_topologicalLimit_iff_isEmbedding {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsEmbedding (topologicalLimit X) (topologicalLimit Y) f ↔ Topology.IsEmbedding f := by
  rw [isEmbedding_iff, isInitial_topologicalLimit_iff_isInducing, Topology.isEmbedding_iff,
    and_comm]

/-- Limit modification $M_{\mathrm{lim}}(L)$ of a filter limit operator $L$ on $X$. -/
@[expose] def limitModification (L : Filter X → Set X) (F : Filter X) : Set X :=
  {x : X | ∃ s : Finset (Filter X), (∀ G ∈ s, x ∈ L G) ∧ F ≤ s.sup id}

/-- Definitional unfolding of `FilterConvergence.limitModification`. -/
lemma limitModification_def (L : Filter X → Set X) (F : Filter X) :
    limitModification L F =
      {x : X | ∃ s : Finset (Filter X), (∀ G ∈ s, x ∈ L G) ∧ F ≤ s.sup id} := rfl

/-- Membership characterization for `FilterConvergence.limitModification`. -/
@[grind =]
lemma mem_limitModification_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ limitModification L F ↔
      ∃ s : Finset (Filter X), (∀ G ∈ s, x ∈ L G) ∧ F ≤ s.sup id := Iff.rfl

/-- For any centered filter limit operator $L$ on $X$, `FilterConvergence.limitModification` is a
limit space. -/
theorem isLimitSpace_limitModification {L : Filter X → Set X} (hL : IsCentered L) :
    IsLimitSpace (limitModification L) := by
  classical
  refine ⟨⟨fun F₁ F₂ h₁₂ x ⟨s, hs, hle⟩ ↦ ⟨s, hs, h₁₂.trans hle⟩,
    fun x ↦ ⟨{pure x}, fun G hG ↦ Finset.mem_singleton.mp hG ▸ hL x, by simp⟩⟩,
    fun F₁ F₂ x ⟨⟨s₁, hs₁, hle₁⟩, ⟨s₂, hs₂, hle₂⟩⟩ ↦ ⟨s₁ ∪ s₂,
      fun G hG ↦ (Finset.mem_union.mp hG).elim (hs₁ G) (hs₂ G),
      by rw [Finset.sup_union]; exact sup_le_sup hle₁ hle₂⟩⟩

/-- Every filter limit operator $L$ is finer than `FilterConvergence.limitModification` of $L$. -/
lemma isFiner_limitModification (L : Filter X → Set X) :
    IsFiner L (limitModification L) :=
  fun F _ hx ↦ ⟨{F}, fun _ hG ↦ Finset.mem_singleton.mp hG ▸ hx, by simp⟩

/-- Universal minimality of `FilterConvergence.limitModification` among limit spaces coarser than
$L$. -/
theorem limitModification_minimal {L L' : Filter X → Set X} (hL' : IsLimitSpace L')
    (hfin : IsFiner L L') : IsFiner (limitModification L) L' :=
  fun _ _ ⟨s, hs, hle⟩ ↦ hL'.1.1 hle (hL'.finset_sup_mem s id fun G hG ↦ hfin G (hs G hG))

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is a *Choquet* (or
*pseudotopological*) convergence space if $L$ is a Kent convergence structure and convergence to
$x$ is determined by ultrafilters finer than $\mathcal{F}$. -/
@[expose] def IsChoquetSpace (L : Filter X → Set X) : Prop := IsKentSpace L ∧
    ∀ ⦃F : Filter X⦄ ⦃x : X⦄, (∀ U : Ultrafilter X, (U : Filter X) ≤ F → x ∈ L U) → x ∈ L F

/-- Unfolding characterization of `FilterConvergence.IsChoquetSpace`. -/
@[grind =]
lemma isChoquetSpace_iff {L : Filter X → Set X} :
    IsChoquetSpace L ↔ IsKentSpace L ∧ ∀ ⦃F : Filter X⦄ ⦃x : X⦄,
      (∀ U : Ultrafilter X, (U : Filter X) ≤ F → x ∈ L U) → x ∈ L F := Iff.rfl

/-- Every Choquet (pseudotopological) convergence space is a limit space. -/
theorem IsChoquetSpace.isLimitSpace {L : Filter X → Set X} (hL : IsChoquetSpace L) :
    IsLimitSpace L :=
  ⟨hL.1, fun _ _ _ ⟨hxF, hxG⟩ ↦ hL.2 fun _ hU ↦
    (Ultrafilter.le_sup_iff.mp hU).elim (fun hF ↦ hL.1.1 hF hxF) (fun hG ↦ hL.1.1 hG hxG)⟩

/-- On a `PaperLib.ConvergenceSpace X`, `FilterConvergence.IsChoquetSpace` of
`PaperLib.ConvergenceSpace.limitOp` coincides with `PaperLib.ConvergenceSpace.IsChoquet`. -/
lemma isChoquetSpace_limitOp_iff [PaperLib.ConvergenceSpace X] :
    IsChoquetSpace (PaperLib.ConvergenceSpace.limitOp X) ↔
      PaperLib.ConvergenceSpace.IsChoquet X :=
  ⟨fun h ↦ ⟨fun hx ↦ h.2 hx⟩,
    fun h ↦ ⟨(isLimitSpace_limitOp X).1, fun _ _ hx ↦ h.converges_of_ultrafilter hx⟩⟩

/-- Every Choquet limit operator induces `PaperLib.ConvergenceSpace.IsChoquet` on its relational
`PaperLib.ConvergenceSpace`. -/
lemma IsChoquetSpace.isChoquet {L : Filter X → Set X} (hL : IsChoquetSpace L) :
    @PaperLib.ConvergenceSpace.IsChoquet X hL.isLimitSpace.toConvergenceSpace := by
  let _ : PaperLib.ConvergenceSpace X := hL.isLimitSpace.toConvergenceSpace
  exact ⟨fun hx ↦ (converges_toConvergenceSpace_iff hL.isLimitSpace).mpr <|
    hL.2 fun U hU ↦ (converges_toConvergenceSpace_iff hL.isLimitSpace).mp (hx U hU)⟩

/-- Choquet (pseudotopological) modification $M_{\mathrm{ps}}(L)$ of a filter limit operator $L$ on
$X$. -/
@[expose] def choquetModification (L : Filter X → Set X) (F : Filter X) : Set X :=
  {x : X | ∀ U : Ultrafilter X, (U : Filter X) ≤ F → x ∈ L U}

/-- Definitional unfolding of `FilterConvergence.choquetModification`. -/
lemma choquetModification_def (L : Filter X → Set X) (F : Filter X) :
    choquetModification L F = {x : X | ∀ U : Ultrafilter X, (U : Filter X) ≤ F → x ∈ L U} := rfl

/-- Membership characterization for `FilterConvergence.choquetModification`. -/
@[grind =]
lemma mem_choquetModification_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ choquetModification L F ↔ ∀ U : Ultrafilter X, (U : Filter X) ≤ F → x ∈ L U := Iff.rfl

/-- For any centered filter limit operator $L$ on $X$, `FilterConvergence.choquetModification` is a
Choquet convergence space. -/
theorem isChoquetSpace_choquetModification {L : Filter X → Set X} (hL : IsCentered L) :
    IsChoquetSpace (choquetModification L) := by
  refine ⟨⟨fun F₁ F₂ h₁₂ x hx U hU ↦ hx U (hU.trans h₁₂), fun x U hU ↦ ?_⟩,
    fun F x hx U hU ↦ hx U hU U le_rfl⟩
  have hEq : (U : Filter X) = pure x := le_antisymm hU fun s hs ↦ by_contra fun hxs ↦
    Filter.empty_notMem (U : Filter X) (Set.inter_compl_self s ▸ Filter.inter_mem hs (hU hxs))
  exact hEq ▸ hL x

/-- Every preconvergence $L$ is finer than `FilterConvergence.choquetModification` of $L$. -/
lemma isFiner_choquetModification {L : Filter X → Set X} (hL : IsPreconvergence L) :
    IsFiner L (choquetModification L) :=
  fun _ _ hx _ hU ↦ hL hU hx

/-- Universal minimality of `FilterConvergence.choquetModification` among Choquet spaces coarser
than $L$. -/
theorem choquetModification_minimal {L L' : Filter X → Set X} (hL' : IsChoquetSpace L')
    (hfin : IsFiner L L') : IsFiner (choquetModification L) L' :=
  fun _ _ hx ↦ hL'.2 fun U hU ↦ hfin U (hx U hU)

/-- A filter limit operator $L : \mathrm{Filter}\, X \to \mathrm{Set}\, X$ is a *pretopological
space* if $L$ is a Kent convergence structure and $\bigcap_{\mathcal{F} \in \Phi} L(\mathcal{F})
\subseteq L(\bigsqcup \Phi)$ for every family $\Phi \subseteq \mathrm{Filter}\, X$. -/
@[expose] def IsPretopologicalSpace (L : Filter X → Set X) : Prop :=
  IsKentSpace L ∧ ∀ Φ : Set (Filter X), (⋂ F ∈ Φ, L F) ⊆ L (sSup Φ)

/-- Unfolding characterization of `FilterConvergence.IsPretopologicalSpace`. -/
@[grind =]
lemma isPretopologicalSpace_iff {L : Filter X → Set X} : IsPretopologicalSpace L ↔
      IsKentSpace L ∧ ∀ Φ : Set (Filter X), (⋂ F ∈ Φ, L F) ⊆ L (sSup Φ) := Iff.rfl

/-- Every pretopological space is a limit space. -/
lemma IsPretopologicalSpace.isLimitSpace {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) : IsLimitSpace L := by
  refine ⟨hL.1, fun F G x ⟨hxF, hxG⟩ ↦ ?_⟩
  rw [← sSup_pair]
  exact hL.2 {F, G} (Set.mem_iInter₂.mpr fun H hH ↦ by
    rcases hH with rfl | rfl <;> assumption)

/-- On a `PaperLib.ConvergenceSpace X`, `FilterConvergence.IsPretopologicalSpace` of
`PaperLib.ConvergenceSpace.limitOp` coincides with `PaperLib.ConvergenceSpace.IsPretopological`. -/
lemma isPretopologicalSpace_limitOp_iff [PaperLib.ConvergenceSpace X] :
    IsPretopologicalSpace (PaperLib.ConvergenceSpace.limitOp X) ↔
      PaperLib.ConvergenceSpace.IsPretopological X := by
  rw [PaperLib.ConvergenceSpace.isPretopological_iff_sSup_converges]
  exact ⟨fun h {Φ x} hx ↦ h.2 Φ (Set.mem_iInter₂.mpr hx),
    fun h ↦ ⟨(isLimitSpace_limitOp X).1, fun Φ _ hx ↦ h fun F hF ↦ Set.mem_iInter₂.mp hx F hF⟩⟩

/-- Every pretopological limit operator induces `PaperLib.ConvergenceSpace.IsPretopological` on its
relational `PaperLib.ConvergenceSpace`. -/
lemma IsPretopologicalSpace.isPretopological {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) :
    @PaperLib.ConvergenceSpace.IsPretopological X hL.isLimitSpace.toConvergenceSpace := by
  let _ : PaperLib.ConvergenceSpace X := hL.isLimitSpace.toConvergenceSpace
  rw [PaperLib.ConvergenceSpace.isPretopological_iff_sSup_converges]
  exact fun hx ↦ (converges_toConvergenceSpace_iff hL.isLimitSpace).mpr <|
    hL.2 _ (Set.mem_iInter₂.mpr fun F hF ↦
      (converges_toConvergenceSpace_iff hL.isLimitSpace).mp (hx F hF))

/-- Every pretopological space is a Choquet (pseudotopological) convergence space. -/
theorem IsPretopologicalSpace.isChoquetSpace {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) : IsChoquetSpace L := by
  let _ : PaperLib.ConvergenceSpace X := hL.isLimitSpace.toConvergenceSpace
  have : PaperLib.ConvergenceSpace.IsPretopological X := hL.isPretopological
  exact isChoquetSpace_limitOp_iff.mpr inferInstance

/-- For every topological space $X$, `FilterConvergence.topologicalLimit` is pretopological. -/
theorem isPretopologicalSpace_topologicalLimit [TopologicalSpace X] :
    IsPretopologicalSpace (topologicalLimit X) := by
  let _ := PaperLib.ConvergenceSpace.ofTopologicalSpace X
  exact (@isPretopologicalSpace_limitOp_iff X _).mpr
    (PaperLib.ConvergenceSpace.isPretopological_ofTopologicalSpace X)

/-- Convergence neighborhood filter $\mathcal{V}_L(x) = \bigsqcup \{\mathcal{G} \mid x \in
L(\mathcal{G})\}$ of $x \in X$ under $L$. -/
@[expose] def nhds (L : Filter X → Set X) (x : X) : Filter X := sSup {G : Filter X | x ∈ L G}

/-- Definitional unfolding of `FilterConvergence.nhds`. -/
lemma nhds_def (L : Filter X → Set X) (x : X) :
    nhds L x = sSup {G : Filter X | x ∈ L G} := rfl

/-- Membership characterization for `FilterConvergence.nhds`. -/
@[grind =]
lemma mem_nhds_iff {L : Filter X → Set X} {x : X} {s : Set X} :
    s ∈ nhds L x ↔ ∀ G : Filter X, x ∈ L G → s ∈ G := Filter.mem_sSup

/-- Compatibility of `FilterConvergence.nhds` of `PaperLib.ConvergenceSpace.limitOp` with
`PaperLib.ConvergenceSpace.vicinity`. -/
@[simp, grind =]
lemma nhds_limitOp_eq_vicinity [PaperLib.ConvergenceSpace X] (x : X) :
    nhds (PaperLib.ConvergenceSpace.limitOp X) x = PaperLib.ConvergenceSpace.vicinity x := rfl

/-- In a pretopological space $L$, $x \in L(\mathcal{F}) \iff \mathcal{F} \le \mathcal{V}_L(x)$. -/
lemma IsPretopologicalSpace.mem_iff_le_nhds {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) {F : Filter X} {x : X} :
    x ∈ L F ↔ F ≤ nhds L x := by
  let _ : PaperLib.ConvergenceSpace X := hL.isLimitSpace.toConvergenceSpace
  have : PaperLib.ConvergenceSpace.IsPretopological X := hL.isPretopological
  exact @PaperLib.ConvergenceSpace.converges_iff_le_vicinity X _ this F x

/-- A Kent convergence space $L$ is pretopological iff $x \in L(\mathcal{F}) \iff \mathcal{F} \le
\mathcal{V}_L(x)$ for all $\mathcal{F}$ and $x$. -/
theorem isPretopologicalSpace_iff_forall_le_nhds {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsPretopologicalSpace L ↔ ∀ (F : Filter X) (x : X), x ∈ L F ↔ F ≤ nhds L x :=
  ⟨fun h _ _ ↦ h.mem_iff_le_nhds, fun h ↦ ⟨hL, fun Φ x hx ↦ (h (sSup Φ) x).mpr
    (sSup_le_iff.mpr fun F hF ↦ (h F x).mp (Set.mem_iInter₂.mp hx F hF))⟩⟩

/-- Pretopological modification $M_{\mathrm{pretop}}(L)$ of a filter limit operator $L$ on $X$. -/
@[expose] def pretopologicalModification (L : Filter X → Set X) (F : Filter X) : Set X :=
  {x : X | F ≤ nhds L x}

/-- Definitional unfolding of `FilterConvergence.pretopologicalModification`. -/
lemma pretopologicalModification_def (L : Filter X → Set X) (F : Filter X) :
    pretopologicalModification L F = {x : X | F ≤ nhds L x} := rfl

/-- Membership characterization for `FilterConvergence.pretopologicalModification`. -/
@[simp, grind =]
lemma mem_pretopologicalModification_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ pretopologicalModification L F ↔ F ≤ nhds L x := Iff.rfl

/-- For any centered filter limit operator $L$ on $X$,
`FilterConvergence.pretopologicalModification` is pretopological. -/
theorem isPretopologicalSpace_pretopologicalModification {L : Filter X → Set X}
    (hL : IsCentered L) : IsPretopologicalSpace (pretopologicalModification L) :=
  ⟨⟨fun _ _ h₁₂ _ hx ↦ h₁₂.trans hx, fun x ↦ le_sSup (s := {G : Filter X | x ∈ L G}) (hL x)⟩,
    fun _ _ hx ↦ sSup_le_iff.mpr fun F hF ↦ Set.mem_iInter₂.mp hx F hF⟩

/-- Every filter limit operator $L$ is finer than
`FilterConvergence.pretopologicalModification` of $L$. -/
lemma isFiner_pretopologicalModification (L : Filter X → Set X) :
    IsFiner L (pretopologicalModification L) :=
  fun _ x hx ↦ le_sSup (s := {G : Filter X | x ∈ L G}) hx

/-- Universal minimality of `FilterConvergence.pretopologicalModification` among pretopological
spaces coarser than $L$. -/
theorem pretopologicalModification_minimal {L L' : Filter X → Set X}
    (hL' : IsPretopologicalSpace L') (hfin : IsFiner L L') :
    IsFiner (pretopologicalModification L) L' :=
  fun _ x hx ↦ hL'.mem_iff_le_nhds.mpr
    (hx.trans (sSup_le fun G hG ↦ le_sSup (s := {H : Filter X | x ∈ L' H}) (hfin G hG)))

/-- Filter limit operator on `Fin 3` separating `FilterConvergence.IsKentSpace` from
`FilterConvergence.IsLimitSpace`: a filter converges to `0` when finer than `pure 1` or `pure 2`,
and always converges to its principal points. -/
@[expose] def twoRayLimit (F : Filter (Fin 3)) : Set (Fin 3) :=
  {x : Fin 3 | F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2))}

/-- Definitional unfolding of `FilterConvergence.twoRayLimit`. -/
lemma twoRayLimit_def (F : Filter (Fin 3)) :
    twoRayLimit F = {x : Fin 3 | F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2))} := rfl

/-- Membership characterization for `FilterConvergence.twoRayLimit`. -/
@[grind =]
lemma mem_twoRayLimit_iff {F : Filter (Fin 3)} {x : Fin 3} :
    x ∈ twoRayLimit F ↔ F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2)) := Iff.rfl

/-- `FilterConvergence.twoRayLimit` on `Fin 3` is a Kent convergence structure. -/
theorem isKentSpace_twoRayLimit : IsKentSpace twoRayLimit :=
  ⟨fun _ _ h _ hx ↦ hx.elim (fun h1 ↦ Or.inl (h.trans h1))
    (fun ⟨hx0, h2⟩ ↦ Or.inr ⟨hx0, h2.elim (Or.inl ∘ h.trans) (Or.inr ∘ h.trans)⟩),
    fun _ ↦ Or.inl le_rfl⟩

/-- `FilterConvergence.twoRayLimit` on `Fin 3` is not a limit space. -/
theorem not_isLimitSpace_twoRayLimit : ¬ IsLimitSpace twoRayLimit := fun h ↦ by
  rcases h.2 _ _ ⟨Or.inr ⟨rfl, Or.inl le_rfl⟩, Or.inr ⟨rfl, Or.inr le_rfl⟩⟩ with h0 | ⟨_, h1 | h2⟩
  · exact absurd (Set.mem_singleton_iff.mp (Filter.mem_pure.mp
      (Filter.mem_sup.mp (h0 (Set.mem_singleton (0 : Fin 3)))).1)) (by decide)
  · exact absurd (Set.mem_singleton_iff.mp (Filter.mem_pure.mp
      (Filter.mem_sup.mp (h1 (Set.mem_singleton (1 : Fin 3)))).2)) (by decide)
  · exact absurd (Set.mem_singleton_iff.mp (Filter.mem_pure.mp
      (Filter.mem_sup.mp (h2 (Set.mem_singleton (2 : Fin 3)))).1)) (by decide)

/-- Filter limit operator on `ℕ` separating `FilterConvergence.IsLimitSpace` from
`FilterConvergence.IsChoquetSpace`: a filter converges to every point when finer than
`Filter.cofinite ⊔ 𝓟 (Set.Iio N)` for some `N : ℕ`. -/
@[expose] def cofiniteIioLimit (F : Filter ℕ) : Set ℕ :=
  Set.ofPred fun _ : ℕ ↦ ∃ N : ℕ, F ≤ Filter.cofinite ⊔ 𝓟 (Set.Iio N)

/-- Definitional unfolding of `FilterConvergence.cofiniteIioLimit`. -/
lemma cofiniteIioLimit_def (F : Filter ℕ) :
    cofiniteIioLimit F =
      Set.ofPred fun _ : ℕ ↦ ∃ N : ℕ, F ≤ Filter.cofinite ⊔ 𝓟 (Set.Iio N) := rfl

/-- Membership characterization for `FilterConvergence.cofiniteIioLimit`. -/
@[grind =]
lemma mem_cofiniteIioLimit_iff {F : Filter ℕ} {x : ℕ} :
    x ∈ cofiniteIioLimit F ↔ ∃ N : ℕ, F ≤ Filter.cofinite ⊔ 𝓟 (Set.Iio N) := Iff.rfl

/-- `FilterConvergence.cofiniteIioLimit` on `ℕ` is a limit space. -/
theorem isLimitSpace_cofiniteIioLimit : IsLimitSpace cofiniteIioLimit :=
  ⟨⟨fun _ _ h _ ⟨N, hN⟩ ↦ ⟨N, h.trans hN⟩,
    fun x ↦ ⟨x + 1, le_sup_of_le_right (Filter.le_principal_iff.mpr (Nat.lt_succ_self x))⟩⟩,
    fun _ _ _ ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ ↦ ⟨max N₁ N₂, sup_le
      (h₁.trans (sup_le_sup_left (Filter.principal_mono.mpr
        (Set.Iio_subset_Iio (le_max_left N₁ N₂))) _))
      (h₂.trans (sup_le_sup_left (Filter.principal_mono.mpr
        (Set.Iio_subset_Iio (le_max_right N₁ N₂))) _))⟩⟩

/-- `FilterConvergence.cofiniteIioLimit` on `ℕ` is not a Choquet convergence space. -/
theorem not_isChoquetSpace_cofiniteIioLimit :
    ¬ IsChoquetSpace cofiniteIioLimit := fun h ↦ by
  have htop : (0 : ℕ) ∈ cofiniteIioLimit ⊤ := h.2 fun U _ ↦ by
    by_cases hcof : (U : Filter ℕ) ≤ Filter.cofinite
    · exact ⟨0, le_sup_of_le_left hcof⟩
    · rcases Filter.not_le.mp hcof with ⟨s, hs, hsU⟩
      rcases (Filter.mem_cofinite.mp hs).bddAbove with ⟨M, hM⟩
      exact ⟨M + 1, le_sup_of_le_right (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (U.compl_mem_iff_notMem.mpr hsU)
          fun k hk ↦ Nat.lt_succ_of_le (hM hk)))⟩
  rcases htop with ⟨N, hN⟩
  have hmem : ({N} : Set ℕ)ᶜ ∈ Filter.cofinite ⊔ 𝓟 (Set.Iio N) :=
    Filter.mem_sup.mpr ⟨Filter.mem_cofinite.mpr (by simp),
      Filter.mem_principal.mpr fun k hk hEq ↦ Nat.ne_of_lt hk (Set.mem_singleton_iff.mp hEq)⟩
  exact (Set.eq_univ_iff_forall.mp (Filter.mem_top.mp (hN hmem)) N) (Set.mem_singleton N)

/-- Filter limit operator on `ℕ` separating `FilterConvergence.IsChoquetSpace` from
`FilterConvergence.IsPretopologicalSpace`: the Choquet modification of the centered operator where
every principal filter converges to `0`. -/
@[expose] def principalChoquetLimit : Filter ℕ → Set ℕ :=
  choquetModification (fun F ↦ {x : ℕ | F ≤ pure x ∨ (x = 0 ∧ ∃ n : ℕ, F ≤ pure n)})

/-- Definitional unfolding of `FilterConvergence.principalChoquetLimit`. -/
lemma principalChoquetLimit_def :
    principalChoquetLimit =
      choquetModification
        (fun F ↦ {x : ℕ | F ≤ pure x ∨ (x = 0 ∧ ∃ n : ℕ, F ≤ pure n)}) := rfl

/-- Membership characterization for `FilterConvergence.principalChoquetLimit`. -/
@[grind =]
lemma mem_principalChoquetLimit_iff {F : Filter ℕ} {x : ℕ} :
    x ∈ principalChoquetLimit F ↔ ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F →
      (U : Filter ℕ) ≤ pure x ∨ (x = 0 ∧ ∃ n : ℕ, (U : Filter ℕ) ≤ pure n) := Iff.rfl

/-- `FilterConvergence.principalChoquetLimit` on `ℕ` is a Choquet convergence space. -/
theorem isChoquetSpace_principalChoquetLimit : IsChoquetSpace principalChoquetLimit :=
  isChoquetSpace_choquetModification fun _ ↦ Or.inl le_rfl

/-- `FilterConvergence.principalChoquetLimit` on `ℕ` is not a pretopological space. -/
theorem not_isPretopologicalSpace_principalChoquetLimit :
    ¬ IsPretopologicalSpace principalChoquetLimit := fun h ↦ by
  let Φ : Set (Filter ℕ) := Set.range (pure : ℕ → Filter ℕ)
  have h0 : (0 : ℕ) ∈ ⋂ F ∈ Φ, principalChoquetLimit F :=
    Set.mem_iInter₂.mpr fun _ ⟨n, hn⟩ _ hU ↦ Or.inr ⟨rfl, n, hn ▸ hU⟩
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hle : (U : Filter ℕ) ≤ sSup Φ := fun s hs ↦
    (Set.eq_univ_iff_forall.mpr fun n ↦
      Filter.mem_pure.mp (Filter.mem_sSup.mp hs (pure n) (Set.mem_range_self n))) ▸ Filter.univ_mem
  have hcof : (U : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  have hnot_pure : ∀ n : ℕ, ¬ (U : Filter ℕ) ≤ pure n := fun n hnp ↦ by
    have hnc : ({n} : Set ℕ)ᶜ ∈ (U : Filter ℕ) := hcof (Filter.mem_cofinite.mpr (by simp))
    have hns : ({n} : Set ℕ) ∈ (U : Filter ℕ) := hnp (Filter.mem_pure.mpr (Set.mem_singleton n))
    exact U.empty_notMem (by simpa using Filter.inter_mem hns hnc)
  exact (@h.2 Φ 0 h0 U hle).elim (hnot_pure 0) fun ⟨_, n, hnp⟩ ↦ hnot_pure n hnp

end FilterConvergence
end HierarchyAndModifications

section ConvergenceSpaceWitnesses
namespace FilterConvergence
open Filter Topology

private lemma isEmbedding_affine_real :
    IsEmbedding (topologicalLimit ℝ) (topologicalLimit ℝ) (fun x : ℝ ↦ 2 * x + 1) := by
  refine ⟨fun x y hxy ↦ by linarith, ?_⟩
  let _ : PaperLib.ConvergenceSpace ℝ := PaperLib.ConvergenceSpace.ofTopologicalSpace ℝ
  rw [← limitOp_ofTopologicalSpace ℝ, isInitial_limitOp_iff]
  exact PaperLib.ConvergenceSpace.isInitialMap_affine_real

example :
    ∃ (X : Type) (_ : Nontrivial X) (L₁ L₂ L₃ : Filter X → Set X),
      IsPreconvergence L₁ ∧ ¬ IsPreconvergence L₂ ∧ IsCentered L₁ ∧ ¬ IsCentered L₃ :=
  ⟨ℕ, inferInstance, cofiniteIioLimit, fun F ↦ {n : ℕ | F = pure n},
    fun F ↦ {n : ℕ | F ≤ pure (n + 1)}, isLimitSpace_cofiniteIioLimit.1.1,
    fun h ↦ Filter.pure_neBot.ne (@h ⊥ (pure 0) bot_le 0 rfl).symm,
    isLimitSpace_cofiniteIioLimit.1.2, fun h ↦ Nat.zero_ne_one <| Set.mem_singleton_iff.mp <|
      Filter.mem_pure.mp (h 0 (Filter.mem_pure.mpr (Set.mem_singleton 1)))⟩

example :
    ∃ (X : Type) (_ : Nontrivial X) (L₁ L₂ L₃ : Filter X → Set X),
      IsKentSpace L₁ ∧ ¬ IsLimitSpace L₁ ∧ ¬ IsKentSpace L₂ ∧
        IsFiner L₁ L₃ ∧ ¬ IsFiner L₃ L₁ :=
  ⟨Fin 3, inferInstance, twoRayLimit, fun _ ↦ ∅, limitModification twoRayLimit,
    isKentSpace_twoRayLimit, not_isLimitSpace_twoRayLimit, fun h ↦ h.2 0,
    isFiner_limitModification twoRayLimit, fun h ↦ not_isLimitSpace_twoRayLimit <| by
      have heq : limitModification twoRayLimit = twoRayLimit :=
        funext fun F ↦ Set.Subset.antisymm (h F) (isFiner_limitModification twoRayLimit F)
      exact heq ▸ isLimitSpace_limitModification isKentSpace_twoRayLimit.2⟩

/-- Non-vacuity witness: on $\mathbb{R}$, there exist both a convergence-embedding map and maps
failing convergence-continuity, initiality, and convergence-embedding. -/
theorem exists_nontrivial_morphisms_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (L : Filter X → Set X) (f g c : X → X),
      IsEmbedding L L f ∧ IsInitial L L f ∧ IsContinuous L L f ∧
        ¬ IsContinuous L L g ∧ ¬ IsInitial L L c ∧ ¬ IsEmbedding L L c := by
  refine ⟨ℝ, inferInstance, topologicalLimit ℝ, fun x ↦ 2 * x + 1,
    fun x ↦ if x = 0 then 1 else 0, fun _ ↦ 0, isEmbedding_affine_real,
    isEmbedding_affine_real.2, isEmbedding_affine_real.isContinuous, ?_, ?_,
    fun h ↦ zero_ne_one (@h.1 (0 : ℝ) 1 rfl)⟩
  · let _ : PaperLib.ConvergenceSpace ℝ := PaperLib.ConvergenceSpace.ofTopologicalSpace ℝ
    rw [← limitOp_ofTopologicalSpace ℝ, isContinuous_limitOp_iff]
    exact PaperLib.ConvergenceSpace.not_isContinuous_ite_eq_zero_real
  · let _ : PaperLib.ConvergenceSpace ℝ := PaperLib.ConvergenceSpace.ofTopologicalSpace ℝ
    rw [← limitOp_ofTopologicalSpace ℝ, isInitial_limitOp_iff]
    exact PaperLib.ConvergenceSpace.not_isInitialMap_const_real

/-- Non-vacuity witness: there exists a nontrivial `PaperLib.ConvergenceSpace` satisfying
`IsChoquet` but not `IsPretopological`, and a nontrivial `PaperLib.ConvergenceSpace` failing
`IsChoquet`. -/
theorem exists_nontrivial_isChoquet_separation :
    ∃ (X : Type) (_ : Nontrivial X) (C₁ C₂ : PaperLib.ConvergenceSpace X),
      @PaperLib.ConvergenceSpace.IsChoquet X C₁ ∧
        ¬ @PaperLib.ConvergenceSpace.IsPretopological X C₁ ∧
        ¬ @PaperLib.ConvergenceSpace.IsChoquet X C₂ := by
  refine ⟨ℕ, inferInstance, isChoquetSpace_principalChoquetLimit.isLimitSpace.toConvergenceSpace,
    isLimitSpace_cofiniteIioLimit.toConvergenceSpace,
    isChoquetSpace_principalChoquetLimit.isChoquet, ?_, ?_⟩
  · let _ : PaperLib.ConvergenceSpace ℕ :=
      isChoquetSpace_principalChoquetLimit.isLimitSpace.toConvergenceSpace
    rw [← isPretopologicalSpace_limitOp_iff]
    exact not_isPretopologicalSpace_principalChoquetLimit
  · let _ : PaperLib.ConvergenceSpace ℕ := isLimitSpace_cofiniteIioLimit.toConvergenceSpace
    rw [← isChoquetSpace_limitOp_iff]
    exact not_isChoquetSpace_cofiniteIioLimit

end FilterConvergence
end ConvergenceSpaceWitnesses
