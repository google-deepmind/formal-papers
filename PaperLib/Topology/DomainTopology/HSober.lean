module

public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Specialization

/-!
# Subset Systems, $H$-Sober Spaces, and Standard $H$-Completions

This module develops Xu's framework of subset systems and $H$-sober spaces on $\mathbf{Top}_0$,
including permanence laws, completeness of $\mathbf{H\text{-}Sob}$, and the standard
$H$-completion reflector $\mathbf{Top}_0 \to \mathbf{H\text{-}Sob}$ for any $R$-subset system $H$.

## Main declarations

- `TopologicalSpace.t0Property`, `TopologicalSpace.T0TopCat`,
  `TopologicalSpace.instIsClosedUnderLimitsOfShapeT0Property`,
  `TopologicalSpace.instHasLimitsT0TopCat`: the complete category of $T_0$ spaces.
- `TopologicalSpace.SubsetSelection`, `SubsetSelection.toFunctor`,
  `SubsetSelection.IsIrreducible`, `SubsetSelection.irreducible`, `SubsetSelection.directed`:
  subset systems, $R$-subset systems, and standard examples.
- `SubsetSelection.IsHSober`, `SubsetSelection.isHSober_iff`,
  `SubsetSelection.isHSober_iff_existsUnique`, `SubsetSelection.IsHSober.mono`,
  `SubsetSelection.isHSober_irreducible_iff_quasiSober`, `SubsetSelection.IsHSober.of_quasiSober`:
  $H$-sober spaces and comparison with classical sobriety.
- `SubsetSelection.IsRetract.t0Space`, `SubsetSelection.IsHSober.of_isRetract_t0Space`,
  `SubsetSelection.IsHSober.isClosed_subtype`,
  `SubsetSelection.IsHSober.stableUnderGeneralization_subtype`,
  `SubsetSelection.IsHSober.of_isRetract`, `SubsetSelection.IsHSober.pi`,
  `SubsetSelection.isHSober_pi_iff`, `SubsetSelection.sobProperty`, `SubsetSelection.SobCat`,
  `SubsetSelection.sobProperty_isClosedUnderLimitsOfShape`, `SubsetSelection.hasLimits_sobCat`:
  permanence laws and completeness of $\mathbf{H\text{-}Sob}$.
- `SubsetSelection.IsHDetermined`, `SubsetSelection.IsHDetermined.isIrreducible`,
  `SubsetSelection.Completion`, `SubsetSelection.Completion.unit`,
  `SubsetSelection.Completion.isEmbedding_unit`, `SubsetSelection.Completion.lift`,
  `SubsetSelection.Completion.existsUnique_lift`, `SubsetSelection.isHSober_completion`,
  `SubsetSelection.sobReflector`, `SubsetSelection.sobReflectorAdjunction`,
  `SubsetSelection.reflectiveSobInclusion`: standard $H$-completion and reflectivity of
  $\mathbf{H\text{-}Sob}$ in $\mathbf{Top}_0$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Function Set Topology

universe u v w

namespace TopologicalSpace

/-! ### 1. The Category of $T_0$ Spaces -/

/-- The object property on `TopCat.{u}` cutting out the $T_0$ topological spaces. -/
def t0Property : ObjectProperty TopCat.{u} := fun X ↦ T0Space X

lemma t0Property_def (X : TopCat.{u}) : t0Property X ↔ T0Space X := Iff.rfl

@[simp, grind =] lemma t0Property_apply (X : TopCat.{u}) : t0Property X ↔ T0Space X := Iff.rfl

/-- The full subcategory of `TopCat.{u}` consisting of $T_0$ topological spaces. -/
abbrev T0TopCat := (t0Property.{u}).FullSubcategory

/-- Every object of `T0TopCat.{u}` carries its canonical `T0Space` instance. -/
instance instT0SpaceT0TopCatObj (X : T0TopCat.{u}) : T0Space X.obj := X.property

/-- The property of being a $T_0$ topological space is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsT0Property :
    (t0Property.{u}).IsClosedUnderIsomorphisms where
  of_iso e hX := have : T0Space _ := hX; (TopCat.homeoOfIso e).symm.isEmbedding.t0Space

private lemma eq_of_isLimit_π_eq_topCat {J : Type v} [Category.{w} J] {F : J ⥤ TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) {x y : c.pt} (h : ∀ j, c.π.app j x = c.π.app j y) : x = y := by
  let fx : TopCat.of (ULift.{u} Unit) ⟶ c.pt := TopCat.ofHom (ContinuousMap.const _ x)
  let fy : TopCat.of (ULift.{u} Unit) ⟶ c.pt := TopCat.ofHom (ContinuousMap.const _ y)
  exact congrArg (fun g : TopCat.of (ULift.{u} Unit) ⟶ c.pt ↦ g ⟨()⟩)
    (hc.hom_ext (f := fx) (f' := fy) fun j ↦ by ext _; exact h j)

private lemma eq_of_isLimit_π_eq_t0TopCat {J : Type v} [Category.{w} J] {F : J ⥤ T0TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) {x y : c.pt.obj}
    (h : ∀ j, (c.π.app j).hom x = (c.π.app j).hom y) : x = y := by
  let pt : T0TopCat.{u} := ⟨TopCat.of (ULift.{u} Unit), (t0Property_apply _).mpr inferInstance⟩
  let fx : pt ⟶ c.pt := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ x))
  let fy : pt ⟶ c.pt := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ y))
  exact congrArg (fun g : pt ⟶ c.pt ↦ g.hom ⟨()⟩)
    (hc.hom_ext (f := fx) (f' := fy) fun j ↦ ObjectProperty.hom_ext _ (by ext _; exact h j))

/-- The full subcategory of $T_0$ spaces in `TopCat.{u}` is closed under limits of any shape. -/
instance instIsClosedUnderLimitsOfShapeT0Property (J : Type v) [Category.{w} J] :
    (t0Property.{u}).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine ⟨fun x y hxy ↦ eq_of_isLimit_π_eq_topCat p.isLimit fun j ↦ ?_⟩
    have : T0Space (p.diag.obj j) := p.prop_diag_obj j
    exact (hxy.map (p.π.app j).hom.continuous).eq

/-- `T0TopCat.{u}` has all limits of size `(w, v)` whenever `v ≤ u`. -/
instance instHasLimitsOfSizeT0TopCat [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} T0TopCat.{u} where
  has_limits_of_shape _ _ := hasLimitsOfShape_of_closedUnderLimits _ _

/-- The category `T0TopCat.{u}` of $T_0$ spaces is complete. -/
instance instHasLimitsT0TopCat : HasLimits T0TopCat.{u} := instHasLimitsOfSizeT0TopCat.{u, u, u}

/-! ### 2. Subset Systems and $R$-Subset Systems on $\mathbf{Top}_0$ -/

/-- A subset system (subset selection) $H$ on $\mathbf{Top}_0$ assigns to every $T_0$ space $X$
in `Type u` a collection `H.sets X` containing all singletons and closed under continuous images. -/
@[ext]
structure SubsetSelection where
  /-- The selected collection of subsets of a $T_0$ space $X$. -/
  sets : ∀ (X : Type u) [TopologicalSpace X] [T0Space X], Set (Set X)
  /-- Every singleton subset `{x}` belongs to `sets X`. -/
  singleton_mem : ∀ {X : Type u} [TopologicalSpace X] [T0Space X] (x : X), {x} ∈ sets X
  /-- Continuous maps between $T_0$ spaces map selected subsets to selected subsets. -/
  image_mem : ∀ {X Y : Type u} [TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [T0Space Y]
    {f : X → Y}, Continuous f → ∀ {A : Set X}, A ∈ sets X → f '' A ∈ sets Y

namespace SubsetSelection

/-- Pointwise inclusion ordering on subset systems: $H_1 \le H_2$ iff $H_1(X) \subseteq H_2(X)$. -/
instance instLE : LE SubsetSelection.{u} where
  le H₁ H₂ := ∀ (X : Type u) [TopologicalSpace X] [T0Space X], H₁.sets X ⊆ H₂.sets X

lemma le_def {H₁ H₂ : SubsetSelection.{u}} :
    H₁ ≤ H₂ ↔ ∀ (X : Type u) [TopologicalSpace X] [T0Space X], H₁.sets X ⊆ H₂.sets X := Iff.rfl

@[simp, grind =] lemma le_iff {H₁ H₂ : SubsetSelection.{u}} :
    H₁ ≤ H₂ ↔ ∀ (X : Type u) [TopologicalSpace X] [T0Space X], H₁.sets X ⊆ H₂.sets X := Iff.rfl

/-- The covariant functor `T0TopCat.{u} ⥤ Type u` associated with a subset system $H$. -/
def toFunctor (H : SubsetSelection.{u}) : T0TopCat.{u} ⥤ Type u where
  obj X := {A : Set X.obj // A ∈ H.sets X.obj}
  map f := TypeCat.ofHom fun A ↦ ⟨f.hom '' A.val, H.image_mem f.hom.hom.continuous A.property⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun A ↦ Subtype.ext (Set.image_id A.val)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun A ↦ Subtype.ext (by
    dsimp; exact Set.image_comp g.hom f.hom A.val)

@[simp, grind =] lemma toFunctor_obj (H : SubsetSelection.{u}) (X : T0TopCat.{u}) :
    H.toFunctor.obj X = {A : Set X.obj // A ∈ H.sets X.obj} := rfl

@[grind =] lemma toFunctor_map_val (H : SubsetSelection.{u}) {X Y : T0TopCat.{u}}
    (f : X ⟶ Y) (A : {A : Set X.obj // A ∈ H.sets X.obj}) :
    (H.toFunctor.map f A).val = f.hom '' A.val := rfl

/-- A subset system $H$ is an *irreducible subset system* ($R$-subset system) if every selected
subset of every $T_0$ space is topologically irreducible. -/
def IsIrreducible (H : SubsetSelection.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T0Space X] {A : Set X}, A ∈ H.sets X → _root_.IsIrreducible A

lemma isIrreducible_def (H : SubsetSelection.{u}) :
    H.IsIrreducible ↔ ∀ (X : Type u) [TopologicalSpace X] [T0Space X] {A : Set X},
      A ∈ H.sets X → _root_.IsIrreducible A := Iff.rfl

@[simp, grind =] lemma isIrreducible_iff (H : SubsetSelection.{u}) :
    H.IsIrreducible ↔ ∀ (X : Type u) [TopologicalSpace X] [T0Space X] {A : Set X},
      A ∈ H.sets X → _root_.IsIrreducible A := Iff.rfl

/-- The irreducible subset system $\mathcal{R}$ selecting all irreducible subsets. -/
def irreducible : SubsetSelection.{u} where
  sets X _ _ := {A : Set X | _root_.IsIrreducible A}
  singleton_mem _ := isIrreducible_singleton
  image_mem hf _ hA := hA.image _ hf.continuousOn

@[simp, grind =] lemma mem_irreducible_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} : A ∈ irreducible.sets X ↔ _root_.IsIrreducible A := Iff.rfl

/-- The irreducible subset system $\mathcal{R}$ is an $R$-subset system. -/
theorem isIrreducible_irreducible : irreducible.{u}.IsIrreducible := fun _ _ _ _ hA ↦ hA

/-- The directed subset system $\mathcal{D}$ selecting all nonempty subsets directed in the
specialization order ($x \le y \iff y \⤳ x$). -/
def directed : SubsetSelection.{u} where
  sets X _ _ := {A : Set X | A.Nonempty ∧ DirectedOn (fun x y : X ↦ y ⤳ x) A}
  singleton_mem x := ⟨Set.singleton_nonempty x, fun _ ha _ hb ↦
    ⟨x, Set.mem_singleton x, ha ▸ specializes_rfl, hb ▸ specializes_rfl⟩⟩
  image_mem {X Y} _ _ _ _ f hf _ hA := by
    refine ⟨hA.1.image f, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hca, hcb⟩ := hA.2 a ha b hb
    exact ⟨f c, Set.mem_image_of_mem f hc, hca.map hf, hcb.map hf⟩

@[simp, grind =] lemma mem_directed_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} : A ∈ directed.sets X ↔ A.Nonempty ∧ DirectedOn (fun x y : X ↦ y ⤳ x) A := Iff.rfl

/-- Membership in `directed.sets X` matches nonempty directedness in `Specialization X`. -/
theorem mem_directed_sets_iff_specialization {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} :
    A ∈ directed.sets X ↔ A.Nonempty ∧ DirectedOn (· ≤ ·) (Specialization.toEquiv '' A) := by
  rw [mem_directed_sets_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, hca, hcb⟩ := h a ha b hb
    exact ⟨Specialization.toEquiv c, Set.mem_image_of_mem _ hc, hca, hcb⟩
  · obtain ⟨c, ⟨c', hc', rfl⟩, hca, hcb⟩ :=
      h _ (Set.mem_image_of_mem Specialization.toEquiv ha)
        _ (Set.mem_image_of_mem Specialization.toEquiv hb)
    exact ⟨c', hc', hca, hcb⟩

/-- Every specialization-directed subset is irreducible, so $\mathcal{D}$ is an $R$-subset
system. -/
theorem isIrreducible_directed : directed.{u}.IsIrreducible := by
  intro X _ _ A ⟨hne, hdir⟩
  refine ⟨hne, fun U V hU hV ⟨a, haA, haU⟩ ⟨b, hbA, hbV⟩ ↦ ?_⟩
  obtain ⟨c, hcA, hca, hcb⟩ := hdir a haA b hbA
  exact ⟨c, hcA, hca.mem_open hU haU, hcb.mem_open hV hbV⟩

/-- The subset system selecting all nonempty subsets of every $T_0$ space. -/
def nonempty : SubsetSelection.{u} where
  sets X _ _ := {A : Set X | A.Nonempty}
  singleton_mem x := Set.singleton_nonempty x
  image_mem _ _ hA := hA.image _

@[simp, grind =] lemma mem_nonempty_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} : A ∈ nonempty.sets X ↔ A.Nonempty := Iff.rfl

/-- Negative witness: the subset system of all nonempty subsets is not an $R$-subset system. -/
theorem not_isIrreducible_nonempty : ¬ nonempty.{u}.IsIrreducible := by
  intro h
  obtain ⟨⟨b⟩, hb⟩ := isIrreducible_iff_singleton.mp
    (h (ULift.{u} Bool) (A := Set.univ) ⟨⟨true⟩, trivial⟩)
  cases b
  · exact Bool.noConfusion (congrArg ULift.down
      (Set.mem_singleton_iff.mp (hb ▸ trivial : ULift.up true ∈ ({ULift.up false} : Set _))))
  · exact Bool.noConfusion (congrArg ULift.down
      (Set.mem_singleton_iff.mp (hb ▸ trivial : ULift.up false ∈ ({ULift.up true} : Set _))))

/-- Positive witness for `SubsetSelection.IsIrreducible`. -/
theorem exists_isIrreducible : ∃ H : SubsetSelection.{u}, H.IsIrreducible :=
  ⟨irreducible, isIrreducible_irreducible⟩

/-- Negative witness for `SubsetSelection.IsIrreducible`. -/
theorem exists_not_isIrreducible : ∃ H : SubsetSelection.{u}, ¬ H.IsIrreducible :=
  ⟨nonempty, not_isIrreducible_nonempty⟩

/-! ### 3. $H$-Sober Spaces -/

/-- A $T_0$ space $X$ is *$H$-sober* for a subset system $H$ if for every $A \in H(X)$, the
closure $\overline{A}$ has a generic point $x \in X$ (i.e., $\overline{\{x\}} = \overline{A}$). -/
def IsHSober (H : SubsetSelection.{u}) (X : Type u) [TopologicalSpace X] [T0Space X] : Prop :=
  ∀ ⦃A : Set X⦄, A ∈ H.sets X → ∃ x : X, IsGenericPoint x (closure A)

lemma isHSober_def (H : SubsetSelection.{u}) (X : Type u) [TopologicalSpace X] [T0Space X] :
    H.IsHSober X ↔ ∀ ⦃A : Set X⦄, A ∈ H.sets X → ∃ x : X, IsGenericPoint x (closure A) := Iff.rfl

/-- Characterization of $H$-sobriety: every $A \in H(X)$ has a generic point for $\overline{A}$. -/
@[simp, grind =] lemma isHSober_iff (H : SubsetSelection.{u}) (X : Type u) [TopologicalSpace X]
    [T0Space X] :
    H.IsHSober X ↔ ∀ ⦃A : Set X⦄, A ∈ H.sets X → ∃ x : X, IsGenericPoint x (closure A) := Iff.rfl

/-- Every sober ($T_0$ `QuasiSober`) space is $H$-sober for any $R$-subset system $H$. -/
theorem IsHSober.of_quasiSober {H : SubsetSelection.{u}} (hH : H.IsIrreducible)
    (X : Type u) [TopologicalSpace X] [T0Space X] [QuasiSober X] : H.IsHSober X :=
  fun _ hA ↦ QuasiSober.sober (hH X hA).closure isClosed_closure

section HSober

variable {X : Type u} [TopologicalSpace X] [T0Space X]

/-- Since $X$ is $T_0$, $H$-sobriety is equivalent to unique existence of generic points for all
$A \in H(X)$. -/
theorem isHSober_iff_existsUnique (H : SubsetSelection.{u}) :
    H.IsHSober X ↔ ∀ ⦃A : Set X⦄, A ∈ H.sets X → ∃! x : X, IsGenericPoint x (closure A) :=
  ⟨fun hX _ hA ↦ let ⟨x, hx⟩ := hX hA; ⟨x, hx, fun _ hy ↦ hy.eq hx⟩,
    fun hX _ hA ↦ let ⟨x, hx, _⟩ := hX hA; ⟨x, hx⟩⟩

/-- Antitonicity of $H$-sobriety in $H$: if $H_1 \le H_2$, then $H_2$-sober implies $H_1$-sober. -/
theorem IsHSober.mono {H₁ H₂ : SubsetSelection.{u}} (h : H₁ ≤ H₂) (hX : H₂.IsHSober X) :
    H₁.IsHSober X := fun _ hA ↦ hX (h X hA)

/-- Classical sobriety (`QuasiSober` for a $T_0$ space) coincides with $\mathcal{R}$-sobriety. -/
theorem isHSober_irreducible_iff_quasiSober : irreducible.IsHSober X ↔ QuasiSober X :=
  ⟨fun hX ↦ ⟨fun hS hS_cl ↦ let ⟨x, hx⟩ := hX hS; ⟨x, hS_cl.closure_eq ▸ hx⟩⟩,
    fun _ _ hA ↦ QuasiSober.sober hA.closure isClosed_closure⟩

/-! ### 4. Permanence Properties and Completeness of $\mathbf{H\text{-}Sob}$ -/

/-- Every closed subspace of an $H$-sober space is $H$-sober. -/
theorem IsHSober.isClosed_subtype {H : SubsetSelection.{u}} (hX : H.IsHSober X) {F : Set X}
    (hF : IsClosed F) : H.IsHSober F := by
  intro A hA
  obtain ⟨x, hx⟩ := hX (H.image_mem continuous_subtypeVal hA)
  refine ⟨⟨x, hF.closure_eq ▸ closure_mono (Subtype.coe_image_subset F A) hx.mem⟩, ?_⟩
  rw [isGenericPoint_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton, hx.def]

/-- Every saturated (`StableUnderGeneralization`) subspace of an $H$-sober space is $H$-sober. -/
theorem IsHSober.stableUnderGeneralization_subtype {H : SubsetSelection.{u}} (hX : H.IsHSober X)
    {S : Set X} (hS : StableUnderGeneralization S) : H.IsHSober S := by
  intro A hA
  obtain ⟨x, hx⟩ := hX (H.image_mem continuous_subtypeVal hA)
  have hne : (Subtype.val '' A).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem := hx.mem; rw [hemp, closure_empty] at hmem; exact hmem
  obtain ⟨_, ⟨a, haA, rfl⟩⟩ := hne
  refine ⟨⟨x, hS (hx.specializes (subset_closure (Set.mem_image_of_mem _ haA))) a.property⟩, ?_⟩
  rw [isGenericPoint_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton, hx.def]

/-- Every retract of a $T_0$ space is $T_0$. -/
theorem IsRetract.t0Space {Y : Type*} [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    [T0Space Z] (hYZ : IsRetract Y Z) : T0Space Y :=
  let ⟨_, _, hri⟩ := hYZ
  (isEmbedding_of_comp_eq_id hri).t0Space

/-- Every $T_0$ retract of an $H$-sober space is $H$-sober. -/
theorem IsHSober.of_isRetract {H : SubsetSelection.{u}} {Y : Type u} [TopologicalSpace Y]
    [T0Space Y] (hX : H.IsHSober X) (hYX : IsRetract Y X) : H.IsHSober Y := by
  obtain ⟨i, r, hri⟩ := hYX
  intro A hA
  obtain ⟨x, hx⟩ := hX (H.image_mem i.continuous hA)
  refine ⟨r x, ?_⟩
  have himg := hx.image r.continuous
  rw [closure_image_closure r.continuous, ← Set.image_comp] at himg
  have hcomp : (fun y ↦ r (i y)) = id := funext fun y ↦ congr($(hri) y)
  simpa only [Function.comp_def, hcomp, Set.image_id] using himg

/-- Any retract $Y$ of an $H$-sober space $X$ is $T_0$ and (equipped with that $T_0$ instance)
$H$-sober, without assuming `T0Space Y` in advance. -/
theorem IsHSober.of_isRetract_t0Space {H : SubsetSelection.{u}} {Y : Type u} [TopologicalSpace Y]
    (hX : H.IsHSober X) (hYX : IsRetract Y X) :
    ∃ _ : T0Space Y, H.IsHSober Y :=
  let _ : T0Space Y := IsRetract.t0Space hYX
  ⟨inferInstance, hX.of_isRetract hYX⟩

/-- Homeomorphisms preserve $H$-sobriety. -/
theorem IsHSober.of_homeomorph {H : SubsetSelection.{u}} {Y : Type u} [TopologicalSpace Y]
    [T0Space Y] (e : X ≃ₜ Y) (hX : H.IsHSober X) : H.IsHSober Y :=
  hX.of_isRetract (IsRetract.of_homeomorph e.symm)

/-- Homeomorphic $T_0$ spaces simultaneously satisfy or fail $H$-sobriety. -/
theorem isHSober_congr {H : SubsetSelection.{u}} {Y : Type u} [TopologicalSpace Y] [T0Space Y]
    (e : X ≃ₜ Y) : H.IsHSober X ↔ H.IsHSober Y :=
  ⟨IsHSober.of_homeomorph e, IsHSober.of_homeomorph e.symm⟩

end HSober

private lemma isGenericPoint_closure_of_eq_iInf_induced
    {X : Type*} [tX : TopologicalSpace X] {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (p : ∀ i, X → Y i)
    (ht : tX = ⨅ i, (inferInstance : TopologicalSpace (Y i)).induced (p i))
    {A : Set X} (hA : _root_.IsIrreducible A) {x : X}
    (hx : ∀ i, IsGenericPoint (p i x) (closure (p i '' A))) : IsGenericPoint x (closure A) := by
  have hp_cont : ∀ i, Continuous (p i) := fun i ↦ continuous_iff_le_induced.mpr (ht ▸ iInf_le _ i)
  have hnhds : ∀ z : X, 𝓝 z = ⨅ i, Filter.comap (p i) (𝓝 (p i z)) := fun z ↦ by
    have h1 : @nhds X tX z = ⨅ i, @nhds X ((inferInstance : TopologicalSpace (Y i)).induced
        (p i)) z := by rw [ht, nhds_iInf]
    simpa only [nhds_induced] using h1
  rw [isGenericPoint_def]
  refine Set.Subset.antisymm ?_ ?_
  · rw [isClosed_closure.closure_subset_iff, Set.singleton_subset_iff, mem_closure_iff_nhds]
    intro U hU; rw [hnhds x] at hU
    obtain ⟨I, hI_fin, V, hV, rfl⟩ := Filter.mem_iInf.mp hU
    have hW_ex : ∀ i : I, ∃ W : Set (Y i.val), IsOpen W ∧ p i.val x ∈ W ∧ p i.val ⁻¹' W ⊆ V i := by
      intro i; obtain ⟨T, hT_nhds, hTV⟩ := Filter.mem_comap.mp (hV i)
      obtain ⟨W, hWT, hW_open, hxW⟩ := mem_nhds_iff.mp hT_nhds
      exact ⟨W, hW_open, hxW, fun a ha ↦ hTV (hWT ha)⟩
    choose W hW_open hxW hWV using hW_ex
    have : Fintype I := hI_fin.fintype
    have h_inter : (A ∩ ⋂ i : I, p i.val ⁻¹' W i).Nonempty := by
      classical
      suffices ∀ (S : Finset I), (A ∩ ⋂ i ∈ S, p i.val ⁻¹' W i).Nonempty by
        obtain ⟨a, haA, haW⟩ := this Finset.univ
        exact ⟨a, haA, Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter₂.mp haW) i (Finset.mem_univ i)⟩
      intro S; induction S using Finset.induction_on with
      | empty => simpa using hA.nonempty
      | insert j S _ ih =>
        have hOpen_j : IsOpen (p j.val ⁻¹' W j) := (hW_open j).preimage (hp_cont j.val)
        have hOpen_S : IsOpen (⋂ i ∈ S, p i.val ⁻¹' W i) :=
          isOpen_biInter_finset fun i _ ↦ (hW_open i).preimage (hp_cont i.val)
        have hne_j : (A ∩ (p j.val ⁻¹' W j)).Nonempty := by
          obtain ⟨_, ⟨a, haA, rfl⟩, haW⟩ := (closure_inter_open_nonempty_iff (hW_open j)).mp
            (((hx j.val).mem_open_set_iff (hW_open j)).mp (hxW j))
          exact ⟨a, haA, haW⟩
        obtain ⟨a, haA, haJ, haS⟩ := hA.isPreirreducible _ _ hOpen_j hOpen_S hne_j ih
        exact ⟨a, haA, Set.mem_iInter₂.mpr fun k hk ↦
          (Finset.mem_insert.mp hk).elim (· ▸ haJ) ((Set.mem_iInter₂.mp haS) k)⟩
    obtain ⟨a, haA, haW⟩ := h_inter
    exact ⟨a, Set.mem_iInter.mpr fun i ↦ hWV i (Set.mem_iInter.mp haW i), haA⟩
  · refine closure_minimal (fun a haA ↦ ?_) isClosed_closure
    rw [← specializes_iff_mem_closure]; change 𝓝 x ≤ 𝓝 a; rw [hnhds x, hnhds a]
    exact iInf_mono fun i ↦ Filter.comap_mono
      ((hx i).specializes (subset_closure (Set.mem_image_of_mem (p i) haA)))

/-- For any $R$-subset system $H$, arbitrary Cartesian products of $H$-sober spaces are
$H$-sober. -/
theorem IsHSober.pi {H : SubsetSelection.{u}} (hH : H.IsIrreducible) {ι : Type u}
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)]
    (hX : ∀ i, H.IsHSober (X i)) : H.IsHSober (∀ i, X i) := by
  intro A hA
  choose x hx using fun i ↦ hX i (H.image_mem (continuous_apply i) hA)
  exact ⟨x, isGenericPoint_closure_of_eq_iInf_induced (fun (i : ι) (f : ∀ j, X j) ↦ f i) rfl
    (hH _ hA) hx⟩

/-- For an $R$-subset system $H$ and a family of nonempty $T_0$ spaces, the product space is
$H$-sober if and only if each factor is $H$-sober. -/
theorem isHSober_pi_iff {H : SubsetSelection.{u}} (hH : H.IsIrreducible) {ι : Type u}
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)]
    [∀ i, Nonempty (X i)] : H.IsHSober (∀ i, X i) ↔ ∀ i, H.IsHSober (X i) := by
  refine ⟨fun hprod i ↦ ?_, IsHSober.pi hH⟩
  classical
  let x₀ : ∀ j, X j := fun j ↦ Classical.arbitrary (X j)
  exact hprod.of_isRetract
    ⟨⟨Function.update x₀ i, (continuous_update i).comp (continuous_const.prodMk continuous_id)⟩,
      ⟨Function.eval i, continuous_apply i⟩, ContinuousMap.ext fun y ↦ Function.update_self i y x₀⟩

/-- The object property on `T0TopCat.{u}` cutting out the $H$-sober spaces. -/
def sobProperty (H : SubsetSelection.{u}) : ObjectProperty T0TopCat.{u} := fun X ↦ H.IsHSober X.obj

lemma sobProperty_def (H : SubsetSelection.{u}) (X : T0TopCat.{u}) :
    H.sobProperty X ↔ H.IsHSober X.obj := Iff.rfl

@[simp, grind =] lemma sobProperty_apply (H : SubsetSelection.{u}) (X : T0TopCat.{u}) :
    H.sobProperty X ↔ H.IsHSober X.obj := Iff.rfl

/-- The full subcategory $\mathbf{H\text{-}Sob}$ of `T0TopCat.{u}` on $H$-sober spaces. -/
abbrev SobCat (H : SubsetSelection.{u}) := H.sobProperty.FullSubcategory

/-- The property of being $H$-sober is closed under isomorphisms in `T0TopCat`. -/
instance instIsClosedUnderIsomorphismsSobProperty (H : SubsetSelection.{u}) :
    H.sobProperty.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    have : T0Space (t0Property.ι.obj X) := X.property
    have : T0Space (t0Property.ι.obj Y) := Y.property
    IsHSober.of_homeomorph (TopCat.homeoOfIso (t0Property.ι.mapIso e)) hX

/-- For any $R$-subset system $H$, the full subcategory of $H$-sober spaces in `T0TopCat.{u}` is
closed under limits of arbitrary shape. -/
theorem sobProperty_isClosedUnderLimitsOfShape (H : SubsetSelection.{u}) (hH : H.IsIrreducible)
    (J : Type v) [Category.{w} J] : H.sobProperty.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have ht : X.obj.str =
        ⨅ j : J, (p.diag.obj j).obj.str.induced (fun a ↦ (p.π.app j).hom a) := by
      have h_aux : ∀ (τ : TopologicalSpace X.obj),
          τ = ⨅ j : J, (p.diag.obj j).obj.str.induced (fun a ↦ (p.π.app j).hom a) →
          X.obj.str = τ := fun τ hτ ↦ by
        have hle₁ : X.obj.str ≤ τ := hτ ▸ le_iInf fun j ↦
          continuous_iff_le_induced.mp (p.π.app j).hom.hom.continuous
        have hT0_τ : @T0Space X.obj τ := by
          refine @T0Space.mk X.obj τ fun a b hab ↦ eq_of_isLimit_π_eq_t0TopCat p.isLimit fun j ↦ ?_
          have hcont_j : @Continuous X.obj (p.diag.obj j).obj τ _ (fun z ↦ (p.π.app j).hom z) :=
            continuous_iff_le_induced.mpr (hτ ▸ iInf_le _ j)
          exact (@Inseparable.map X.obj (p.diag.obj j).obj τ _ a b (fun z ↦ (p.π.app j).hom z)
            hab hcont_j).eq
        let Xτ : T0TopCat.{u} := ⟨@TopCat.of X.obj τ, (t0Property_apply _).mpr hT0_τ⟩
        let c' : Cone p.diag :=
          { pt := Xτ
            π :=
              { app := fun j ↦ ObjectProperty.homMk (@TopCat.ofHom _ _ τ _
                  ⟨fun a ↦ (p.π.app j).hom a, continuous_iff_le_induced.mpr (hτ ▸ iInf_le _ j)⟩)
                naturality := fun i j f ↦ ObjectProperty.hom_ext _ (by
                  ext a
                  exact congrArg (fun g : X ⟶ p.diag.obj j ↦ g.hom a) (p.π.naturality f)) } }
        let g : Xτ ⟶ X := p.isLimit.lift c'
        have hg_id : ∀ a : X.obj, g.hom a = a := fun a ↦
          eq_of_isLimit_π_eq_t0TopCat p.isLimit fun j ↦
            congrArg (fun k : Xτ ⟶ p.diag.obj j ↦ k.hom a) (p.isLimit.fac c' j)
        have hle₂ : τ ≤ X.obj.str := fun U hU ↦ by
          rcases hgh : g.hom.hom with ⟨gfun, ⟨hgcont⟩⟩
          have heq : gfun ⁻¹' U = U := Set.ext fun a ↦ by
            have hga : gfun a = a := by
              have h1 : g.hom.hom a = a := hg_id a; rw [hgh] at h1; exact h1
            simp only [Set.mem_preimage, hga]
          exact heq ▸ hgcont U hU
        exact le_antisymm hle₁ hle₂
      exact h_aux _ rfl
    intro A hA
    choose y hy using fun j ↦ p.prop_diag_obj j (H.image_mem (p.π.app j).hom.hom.continuous hA)
    have hy_nat : ∀ {i j : J} (f : i ⟶ j), (p.diag.map f).hom (y i) = y j := fun {i j} f ↦ by
      have himg := (hy i).image (p.diag.map f).hom.hom.continuous
      rw [closure_image_closure (p.diag.map f).hom.hom.continuous, ← Set.image_comp] at himg
      have hcomp : ((p.diag.map f).hom ∘ (p.π.app i).hom) = (p.π.app j).hom := by
        ext a; exact congrArg (fun k : X ⟶ p.diag.obj j ↦ k.hom a) (p.cone.w f)
      exact (hcomp ▸ himg).eq (hy j)
    let pt : T0TopCat.{u} := ⟨TopCat.of (ULift.{u} Unit), (t0Property_apply _).mpr inferInstance⟩
    let cy : Cone p.diag :=
      { pt := pt
        π :=
          { app := fun j ↦ ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ (y j)))
            naturality := fun _ _ f ↦
              ObjectProperty.hom_ext _ (by ext _; exact (hy_nat f).symm) } }
    let x₀ : X.obj := (p.isLimit.lift cy).hom ⟨()⟩
    have hx₀ : ∀ j, (p.π.app j).hom x₀ = y j := fun j ↦
      congrArg (fun k : pt ⟶ p.diag.obj j ↦ k.hom ⟨()⟩) (p.isLimit.fac cy j)
    exact ⟨x₀, isGenericPoint_closure_of_eq_iInf_induced (fun j a ↦ (p.π.app j).hom a) ht
      (hH X.obj hA) (fun j ↦ hx₀ j ▸ hy j)⟩

/-- For any $R$-subset system $H$, `H.SobCat` has all limits of size `(w, v)` whenever `v ≤ u`. -/
theorem hasLimitsOfSize_sobCat (H : SubsetSelection.{u}) (hH : H.IsIrreducible)
    [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} H.SobCat := by
  have : ∀ (J : Type v) [Category.{w} J], H.sobProperty.IsClosedUnderLimitsOfShape J :=
    fun J _ ↦ H.sobProperty_isClosedUnderLimitsOfShape hH J
  exact ⟨fun _ _ ↦ hasLimitsOfShape_of_closedUnderLimits _ _⟩

/-- For any $R$-subset system $H$, the category `H.SobCat` ($\mathbf{H\text{-}Sob}$) is
complete. -/
theorem hasLimits_sobCat (H : SubsetSelection.{u}) (hH : H.IsIrreducible) : HasLimits H.SobCat :=
  H.hasLimitsOfSize_sobCat hH

/-! ### 5. Standard $H$-Completion and Reflectivity of $\mathbf{H\text{-}Sob}$ -/

section HDetermined

variable {X : Type u} [TopologicalSpace X]

/-- A subset $A$ of a topological space $X$ is *$H$-determined* if for every $H$-sober space $Y$
and every continuous map $f : X \to Y$, the closure $\overline{f(A)}$ has a generic point in $Y$. -/
def IsHDetermined (H : SubsetSelection.{u}) (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y], H.IsHSober Y →
    ∀ f : X → Y, Continuous f → ∃ y : Y, IsGenericPoint y (closure (f '' A))

lemma isHDetermined_def (H : SubsetSelection.{u}) (A : Set X) :
    H.IsHDetermined A ↔ ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y], H.IsHSober Y →
      ∀ f : X → Y, Continuous f → ∃ y : Y, IsGenericPoint y (closure (f '' A)) := Iff.rfl

@[simp, grind =] lemma isHDetermined_iff (H : SubsetSelection.{u}) (A : Set X) :
    H.IsHDetermined A ↔ ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y], H.IsHSober Y →
      ∀ f : X → Y, Continuous f → ∃ y : Y, IsGenericPoint y (closure (f '' A)) := Iff.rfl

/-- Uniqueness form of `IsHDetermined`: in every $H$-sober target $Y$, the generic point is
unique. -/
theorem isHDetermined_iff_existsUnique (H : SubsetSelection.{u}) (A : Set X) :
    H.IsHDetermined A ↔ ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y], H.IsHSober Y →
      ∀ f : X → Y, Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A)) :=
  ⟨fun hA Y _ _ hY f hf ↦ let ⟨y, hy⟩ := hA Y hY f hf; ⟨y, hy, fun _ hz ↦ hz.eq hy⟩,
    fun hA Y _ _ hY f hf ↦ let ⟨y, hy, _⟩ := hA Y hY f hf; ⟨y, hy⟩⟩

/-- Taking closure preserves and reflects $H$-determinedness. -/
theorem isHDetermined_closure_iff (H : SubsetSelection.{u}) (A : Set X) :
    H.IsHDetermined (closure A) ↔ H.IsHDetermined A := by
  constructor <;> intro hA Y _ _ hY f hf <;>
    simpa only [closure_image_closure hf] using hA Y hY f hf

/-- Every $H$-set is $H$-determined. -/
theorem IsHDetermined.of_mem_sets [T0Space X] {H : SubsetSelection.{u}} {A : Set X}
    (hA : A ∈ H.sets X) : H.IsHDetermined A := fun _ _ _ hY _ hf ↦ hY (H.image_mem hf hA)

/-- Every singleton closure $\overline{\{x\}}$ in a $T_0$ space is $H$-determined. -/
theorem isHDetermined_closure_singleton [T0Space X] (H : SubsetSelection.{u}) (x : X) :
    H.IsHDetermined (closure ({x} : Set X)) :=
  (isHDetermined_closure_iff H {x}).mpr (IsHDetermined.of_mem_sets (H.singleton_mem x))

end HDetermined

private lemma t0Space_withUpperSet_bool : T0Space (WithUpperSet Bool) :=
  ⟨fun a b hab ↦ WithUpperSet.ofUpperSet_inj.mp (le_antisymm
    (hab.symm.specializes.mem_open
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a)) Set.self_mem_Ici)
    (hab.specializes.mem_open
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici b)) Set.self_mem_Ici))⟩

private lemma continuous_indicator_withUpperSet_bool {X : Type*} [TopologicalSpace X]
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U) :
    Continuous (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) := by
  rw [continuous_def]; intro S hS; rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hS
  by_cases hf : WithUpperSet.toUpperSet false ∈ S
  · have ht : WithUpperSet.toUpperSet true ∈ S := hS (Bool.false_le true) hf
    rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = Set.univ by
      ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact isOpen_univ
  · by_cases ht : WithUpperSet.toUpperSet true ∈ S
    · rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = U by
        ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact hU
    · rw [show (fun x : X ↦ WithUpperSet.toUpperSet (decide (x ∈ U))) ⁻¹' S = ∅ by
        ext x; by_cases hx : x ∈ U <;> simp [hx, hf, ht]]; exact isOpen_empty

/-- For an $R$-subset system $H$, every $H$-determined subset is topologically irreducible. -/
theorem IsHDetermined.isIrreducible {H : SubsetSelection.{u}} (hH : H.IsIrreducible)
    {X : Type u} [TopologicalSpace X] {A : Set X} (hA : H.IsHDetermined A) :
    _root_.IsIrreducible A := by
  classical
  have hne : A.Nonempty := by
    obtain ⟨y, hy⟩ := hA (ULift.{u} Unit) (IsHSober.of_quasiSober hH _)
      (fun _ ↦ ULift.up ()) continuous_const
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem := hy.mem; rw [hemp, Set.image_empty, closure_empty] at hmem; exact hmem
  refine ⟨hne, fun U V hU hV ⟨a, haA, haU⟩ ⟨b, hbA, hbV⟩ ↦ ?_⟩
  let S := ULift.{u} (WithUpperSet Bool × WithUpperSet Bool)
  let : T0Space (WithUpperSet Bool) := t0Space_withUpperSet_bool
  let : T0Space S := Homeomorph.ulift.isEmbedding.t0Space
  let : Finite (WithUpperSet Bool) := inferInstanceAs (Finite Bool)
  let : Finite S := Finite.of_equiv _ Equiv.ulift.symm
  let : QuasiSober S := quasiSober_of_finite
  let f : X → S := fun x ↦
    ULift.up (WithUpperSet.toUpperSet (decide (x ∈ U)), WithUpperSet.toUpperSet (decide (x ∈ V)))
  have hf : Continuous f := Homeomorph.ulift.symm.continuous.comp
    ((continuous_indicator_withUpperSet_bool hU).prodMk
      (continuous_indicator_withUpperSet_bool hV))
  obtain ⟨⟨⟨p, q⟩⟩, hy⟩ := hA S (IsHSober.of_quasiSober hH S) f hf
  have hO_true : IsOpen ({WithUpperSet.toUpperSet true} : Set (WithUpperSet Bool)) :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr <| by
      rintro _ _ hxy rfl; exact WithUpperSet.ofUpperSet_inj.mp (Bool.eq_true_of_true_le hxy)
  let O₁ : Set S := ULift.down ⁻¹' (Prod.fst ⁻¹' {WithUpperSet.toUpperSet true})
  let O₂ : Set S := ULift.down ⁻¹' (Prod.snd ⁻¹' {WithUpperSet.toUpperSet true})
  have hO₁ : IsOpen O₁ := (hO_true.preimage continuous_fst).preimage Homeomorph.ulift.continuous
  have hO₂ : IsOpen O₂ := (hO_true.preimage continuous_snd).preimage Homeomorph.ulift.continuous
  have hp : p = WithUpperSet.toUpperSet true := by
    simpa [O₁] using (hy.mem_open_set_iff hO₁).mpr
      ⟨f a, subset_closure (Set.mem_image_of_mem f haA), by simp [O₁, f, haU]⟩
  have hq : q = WithUpperSet.toUpperSet true := by
    simpa [O₂] using (hy.mem_open_set_iff hO₂).mpr
      ⟨f b, subset_closure (Set.mem_image_of_mem f hbA), by simp [O₂, f, hbV]⟩
  obtain ⟨_, ⟨c, hcA, rfl⟩, hc₁, hc₂⟩ := (closure_inter_open_nonempty_iff (hO₁.inter hO₂)).mp
    ((hy.mem_open_set_iff (hO₁.inter hO₂)).mp ⟨by simp [O₁, hp], by simp [O₂, hq]⟩)
  exact ⟨c, hcA, by simpa [O₁, f] using hc₁, by simpa [O₂, f] using hc₂⟩

/-- The standard $H$-completion of a $T_0$ space $X$, whose points are the closed $H$-determined
subsets of $X$. -/
@[ext]
structure Completion (H : SubsetSelection.{u}) (X : Type u) [TopologicalSpace X] [T0Space X] where
  /-- The underlying closed $H$-determined subset of $X$. -/
  carrier : Set X
  /-- The subset `carrier` is closed in $X$. -/
  isClosed : IsClosed carrier
  /-- The subset `carrier` is $H$-determined in $X$. -/
  isHDetermined : H.IsHDetermined carrier

namespace Completion

section Basic

variable {X : Type u} [TopologicalSpace X] [T0Space X]

/-- The lower Vietoris basic open set $\Diamond U = \{A \mid A \cap U \neq \emptyset\}$. -/
def diamond (H : SubsetSelection.{u}) (U : Set X) : Set (H.Completion X) :=
  {A : H.Completion X | (A.carrier ∩ U).Nonempty}

lemma diamond_def (H : SubsetSelection.{u}) (U : Set X) :
    diamond H U = {A : H.Completion X | (A.carrier ∩ U).Nonempty} := rfl

/-- The canonical unit map $\eta_X : X \to \mathrm{Completion}_H(X)$, $x \mapsto
\overline{\{x\}}$. -/
def unit (H : SubsetSelection.{u}) (x : X) : H.Completion X :=
  ⟨closure ({x} : Set X), isClosed_closure, isHDetermined_closure_singleton H x⟩

lemma unit_def (H : SubsetSelection.{u}) (x : X) :
    unit H x = ⟨closure ({x} : Set X), isClosed_closure, isHDetermined_closure_singleton H x⟩ := rfl

@[simp, grind =] lemma unit_carrier (H : SubsetSelection.{u}) (x : X) :
    (unit H x).carrier = closure ({x} : Set X) := rfl

variable {H : SubsetSelection.{u}}

@[simp, grind =] lemma mem_diamond_iff {U : Set X} {A : H.Completion X} :
    A ∈ diamond H U ↔ (A.carrier ∩ U).Nonempty := Iff.rfl

/-- Lower Vietoris topology on `H.Completion X`, generated by `diamond H U` for open $U$. -/
instance instTopologicalSpace : TopologicalSpace (H.Completion X) :=
  generateFrom {S : Set (H.Completion X) | ∃ U : Set X, IsOpen U ∧ S = diamond H U}

/-- Every lower Vietoris set `diamond H U` for open $U \subseteq X$ is open. -/
theorem isOpen_diamond {U : Set X} (hU : IsOpen U) : IsOpen (diamond H U) :=
  isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩

/-- For any closed subset $C \subseteq X$, `{A | A.carrier ⊆ C}` is closed in `H.Completion X`. -/
theorem isClosed_subset_of_isClosed {C : Set X} (hC : IsClosed C) :
    IsClosed {A : H.Completion X | A.carrier ⊆ C} := by
  rw [← isOpen_compl_iff]
  have hEq : ({A : H.Completion X | A.carrier ⊆ C})ᶜ = diamond H Cᶜ := by
    ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_diamond_iff, Set.Nonempty,
      Set.mem_inter_iff, Set.subset_def, not_forall, exists_prop]
  rw [hEq]; exact isOpen_diamond hC.isOpen_compl

/-- For any $R$-subset system $H$, the open sets of `H.Completion X` are precisely `diamond H U`
for open $U \subseteq X$. -/
theorem isOpen_iff_exists_isOpen (hH : H.IsIrreducible) {S : Set (H.Completion X)} :
    IsOpen S ↔ ∃ U : Set X, IsOpen U ∧ S = diamond H U := by
  let t₀ : TopologicalSpace (H.Completion X) :=
    { IsOpen := fun S ↦ ∃ U : Set X, IsOpen U ∧ S = diamond H U
      isOpen_univ := ⟨Set.univ, isOpen_univ, by
        ext A; simp only [Set.mem_univ, mem_diamond_iff, Set.inter_univ, true_iff]
        exact (A.isHDetermined.isIrreducible hH).nonempty⟩
      isOpen_inter := by
        rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
        refine ⟨U ∩ V, hU.inter hV, ?_⟩
        ext A; simp only [Set.mem_inter_iff, mem_diamond_iff]
        exact ⟨fun ⟨hAU, hAV⟩ ↦ (A.isHDetermined.isIrreducible hH).isPreirreducible U V hU hV
          hAU hAV, fun ⟨x, hxA, hxU, hxV⟩ ↦ ⟨⟨x, hxA, hxU⟩, ⟨x, hxA, hxV⟩⟩⟩
      isOpen_sUnion := by
        intro 𝔖 h𝔖
        choose U hU_open hU_eq using fun s : 𝔖 ↦ h𝔖 s.val s.property
        refine ⟨⋃ s : 𝔖, U s, isOpen_iUnion hU_open, ?_⟩
        ext A; simp only [Set.mem_sUnion, mem_diamond_iff, Set.Nonempty, Set.mem_inter_iff,
          Set.mem_iUnion]
        constructor
        · rintro ⟨S, hS, hAS⟩
          obtain ⟨x, hxA, hxU⟩ : A ∈ diamond H (U ⟨S, hS⟩) := hU_eq ⟨S, hS⟩ ▸ hAS
          exact ⟨x, hxA, ⟨S, hS⟩, hxU⟩
        · rintro ⟨x, hxA, ⟨s, hxU⟩⟩
          exact ⟨s.val, s.property, hU_eq s ▸ (⟨x, hxA, hxU⟩ : A ∈ diamond H (U s))⟩ }
  have hEq : (instTopologicalSpace (H := H) (X := X)) = t₀ :=
    le_antisymm (fun _ ⟨_, hU, hSU⟩ ↦ hSU ▸ isOpen_diamond hU)
      (le_generateFrom_iff_subset_isOpen.mpr fun _ hS ↦ hS)
  exact iff_of_eq (congrArg (fun t : TopologicalSpace (H.Completion X) ↦ t.IsOpen S) hEq)

/-- For any $R$-subset system $H$, the closed sets of `H.Completion X` are precisely
`{A | A.carrier ⊆ C}` for closed $C \subseteq X$. -/
theorem isClosed_iff_exists_isClosed (hH : H.IsIrreducible) {F : Set (H.Completion X)} :
    IsClosed F ↔ ∃ C : Set X, IsClosed C ∧ F = {A : H.Completion X | A.carrier ⊆ C} := by
  rw [← isOpen_compl_iff, isOpen_iff_exists_isOpen hH]
  constructor
  · rintro ⟨U, hU, hEq⟩; refine ⟨Uᶜ, hU.isClosed_compl, ?_⟩
    ext A; have hmem : A ∈ Fᶜ ↔ A ∈ diamond H U := by rw [hEq]
    simpa [Set.Nonempty, Set.subset_def] using hmem.not
  · rintro ⟨C, hC, rfl⟩; refine ⟨Cᶜ, hC.isOpen_compl, ?_⟩
    ext A; simp [Set.Nonempty, Set.subset_def]

/-- `H.Completion X` is always a $T_0$ space. -/
instance instT0Space : T0Space (H.Completion X) where
  t0 A B hAB := Completion.ext <| Set.Subset.antisymm
    (fun x hxA ↦ by_contra fun hxB ↦
      let ⟨_, hyB, hyBc⟩ := hAB.symm.specializes.mem_open
        (isOpen_diamond B.isClosed.isOpen_compl) (⟨x, hxA, hxB⟩ : A ∈ diamond H B.carrierᶜ)
      hyBc hyB)
    (fun x hxB ↦ by_contra fun hxA ↦
      let ⟨_, hyA, hyAc⟩ := hAB.specializes.mem_open
        (isOpen_diamond A.isClosed.isOpen_compl) (⟨x, hxB, hxA⟩ : B ∈ diamond H A.carrierᶜ)
      hyAc hyA)

private lemma mem_of_isOpen_of_subset {S : Set (H.Completion X)} (hS : IsOpen S)
    {A B : H.Completion X} (hBA : B.carrier ⊆ A.carrier) (hB : B ∈ S) : A ∈ S := by
  induction hS with
  | basic _ hU => obtain ⟨_, _, rfl⟩ := hU; obtain ⟨x, hxB, hxU⟩ := hB; exact ⟨x, hBA hxB, hxU⟩
  | univ => trivial
  | inter _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ hB.1, ih₂ hB.2⟩
  | sUnion _ _ ih => obtain ⟨t, ht, hBt⟩ := hB; exact ⟨t, ht, ih t ht hBt⟩

/-- The closure of `{A}` in `H.Completion X` is `{B | B.carrier ⊆ A.carrier}`. -/
theorem closure_singleton_eq_subset (A : H.Completion X) :
    closure ({A} : Set (H.Completion X)) = {B : H.Completion X | B.carrier ⊆ A.carrier} :=
  Set.Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr Set.Subset.rfl)
      (isClosed_subset_of_isClosed A.isClosed))
    fun _ hBA ↦ mem_closure_iff.mpr fun _ hS hBS ↦
      ⟨A, mem_of_isOpen_of_subset hS hBA hBS, Set.mem_singleton A⟩

/-- Preimage of a basic open set `diamond H U` under `unit H` equals `U` for open $U$. -/
@[simp] theorem preimage_unit_diamond {U : Set X} (hU : IsOpen U) :
    unit H ⁻¹' diamond H U = U :=
  Set.ext fun _ ↦ (isGenericPoint_closure.mem_open_set_iff hU).symm

/-- The canonical unit map `unit H : X → H.Completion X` is continuous. -/
theorem continuous_unit (H : SubsetSelection.{u}) : Continuous (unit H (X := X)) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl⟩; rw [preimage_unit_diamond hU]; exact hU

/-- The canonical unit map `unit H : X → H.Completion X` is injective on any $T_0$ space $X$. -/
theorem injective_unit (H : SubsetSelection.{u}) : Function.Injective (unit H (X := X)) :=
  fun _ _ hxy ↦ (inseparable_iff_closure_eq.mpr (congrArg Completion.carrier hxy)).eq

/-- The canonical unit map `unit H : X → H.Completion X` is a topology-inducing map. -/
theorem isInducing_unit (H : SubsetSelection.{u}) : Topology.IsInducing (unit H (X := X)) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp (continuous_unit H)) fun U hU ↦ ?_⟩
  exact isOpen_induced_iff.mpr ⟨diamond H U, isOpen_diamond hU, preimage_unit_diamond hU⟩

/-- The canonical unit map `unit H : X → H.Completion X` is a topological embedding. -/
theorem isEmbedding_unit (H : SubsetSelection.{u}) : Topology.IsEmbedding (unit H (X := X)) :=
  ⟨isInducing_unit H, injective_unit H⟩

/-- For any $R$-subset system $H$ and closed $C \subseteq X$, `closure (unit H '' C)` consists of
all closed $H$-determined subsets contained in $C$. -/
theorem closure_image_unit_eq_subset (hH : H.IsIrreducible) {C : Set X} (hC : IsClosed C) :
    closure (unit H '' C) = {B : H.Completion X | B.carrier ⊆ C} := by
  refine Set.Subset.antisymm ?_ fun B hBC ↦ ?_
  · refine closure_minimal ?_ (isClosed_subset_of_isClosed hC)
    rintro _ ⟨x, hxC, rfl⟩; exact closure_minimal (Set.singleton_subset_iff.mpr hxC) hC
  · rw [mem_closure_iff]; intro S hS hBS
    obtain ⟨U, hU, rfl⟩ := (isOpen_iff_exists_isOpen hH).mp hS
    obtain ⟨x, hxB, hxU⟩ := hBS
    exact ⟨unit H x, ⟨x, subset_closure (Set.mem_singleton x), hxU⟩,
      Set.mem_image_of_mem (unit H) (hBC hxB)⟩

/-- For any $R$-subset system $H$ and $A \in \mathrm{Completion}_H(X)$,
`closure (unit H '' A.carrier) = closure {A}`. -/
theorem closure_image_unit_carrier (hH : H.IsIrreducible) (A : H.Completion X) :
    closure (unit H '' A.carrier) = closure ({A} : Set (H.Completion X)) :=
  (closure_image_unit_eq_subset hH A.isClosed).trans (closure_singleton_eq_subset A).symm

section Lift

variable {Z : Type u} [TopologicalSpace Z] [T0Space Z]

/-- The universal lift $f^* : \mathrm{Completion}_H(X) \to Z$ of $f : X \to Z$ into an $H$-sober
space $Z$. -/
noncomputable def lift (hZ : H.IsHSober Z) (f : X → Z) (hf : Continuous f)
    (A : H.Completion X) : Z := (A.isHDetermined Z hZ f hf).choose

lemma lift_def (hZ : H.IsHSober Z) (f : X → Z) (hf : Continuous f) (A : H.Completion X) :
    lift hZ f hf A = (A.isHDetermined Z hZ f hf).choose := rfl

/-- `lift hZ f hf A` is the generic point of `closure (f '' A.carrier)`. -/
theorem isGenericPoint_lift (hZ : H.IsHSober Z) (f : X → Z) (hf : Continuous f)
    (A : H.Completion X) : IsGenericPoint (lift hZ f hf A) (closure (f '' A.carrier)) :=
  (A.isHDetermined Z hZ f hf).choose_spec

/-- The universal lift `lift hZ f hf` extends $f$ along `unit H`. -/
@[simp, grind =] theorem lift_unit (hZ : H.IsHSober Z) (f : X → Z) (hf : Continuous f) (x : X) :
    lift hZ f hf (unit H x) = f x := by
  refine (isGenericPoint_lift hZ f hf (unit H x)).eq ?_
  rw [unit_carrier, closure_image_closure hf, Set.image_singleton]; exact isGenericPoint_closure

/-- The universal lift `lift hZ f hf : H.Completion X → Z` is continuous. -/
theorem continuous_lift (hZ : H.IsHSober Z) (f : X → Z) (hf : Continuous f) :
    Continuous (lift hZ f hf) := by
  rw [continuous_def]; intro V hV
  have hEq : lift hZ f hf ⁻¹' V = diamond H (f ⁻¹' V) := by
    ext A; simp only [Set.mem_preimage, mem_diamond_iff]
    rw [(isGenericPoint_lift hZ f hf A).mem_open_set_iff hV, closure_inter_open_nonempty_iff hV]
    exact ⟨fun ⟨_, ⟨x, hxA, rfl⟩, hxV⟩ ↦ ⟨x, hxA, hxV⟩,
      fun ⟨x, hxA, hxV⟩ ↦ ⟨f x, Set.mem_image_of_mem f hxA, hxV⟩⟩
  rw [hEq]; exact isOpen_diamond (hV.preimage hf)

/-- Uniqueness of the continuous extension along `unit H` for any $R$-subset system $H$. -/
theorem eq_lift_of_comp_unit (hH : H.IsIrreducible) (hZ : H.IsHSober Z) {f : X → Z}
    (hf : Continuous f) {g : H.Completion X → Z} (hg : Continuous g)
    (hcomp : ∀ x : X, g (unit H x) = f x) : g = lift hZ f hf := by
  funext A
  have h1 : IsGenericPoint (g A) (closure (g '' closure ({A} : Set (H.Completion X)))) :=
    isGenericPoint_closure.image hg
  rw [← closure_image_unit_carrier hH A, closure_image_closure hg, ← Set.image_comp,
    show g ∘ unit H = f from funext hcomp] at h1
  exact h1.eq (isGenericPoint_lift hZ f hf A)

/-- **Universal property of the standard $H$-completion**: for any $R$-subset system $H$,
$H$-sober space $Z$, and continuous $f : X \to Z$, there exists a unique continuous
$f^* : \mathrm{Completion}_H(X) \to Z$ satisfying $f^* \circ \eta_X = f$. -/
theorem existsUnique_lift (hH : H.IsIrreducible) (hZ : H.IsHSober Z) (f : X → Z)
    (hf : Continuous f) : ∃! g : C(H.Completion X, Z), ∀ x : X, g (unit H x) = f x :=
  ⟨⟨lift hZ f hf, continuous_lift hZ f hf⟩, lift_unit hZ f hf,
    fun g hg ↦ ContinuousMap.ext fun A ↦ congrFun
      (eq_lift_of_comp_unit hH hZ hf g.continuous hg) A⟩

end Lift
end Basic
end Completion

/-- For any $R$-subset system $H$ and any $T_0$ space $X$, `H.Completion X` is $H$-sober. -/
theorem isHSober_completion (H : SubsetSelection.{u}) (hH : H.IsIrreducible)
    (X : Type u) [TopologicalSpace X] [T0Space X] : H.IsHSober (H.Completion X) := by
  intro 𝒜 h𝒜
  obtain ⟨C, hC, hcl⟩ := (Completion.isClosed_iff_exists_isClosed hH).mp (isClosed_closure (s := 𝒜))
  have hC_det : H.IsHDetermined C := by
    intro Z _ _ hZ f hf
    let fStar := Completion.lift hZ f hf
    have hfStar : Continuous fStar := Completion.continuous_lift hZ f hf
    obtain ⟨z₀, hz₀⟩ := hZ (H.image_mem hfStar h𝒜)
    refine ⟨z₀, ?_⟩
    have hEq : closure (fStar '' 𝒜) = closure (f '' C) := by
      rw [← closure_image_closure hfStar, hcl, ← Completion.closure_image_unit_eq_subset hH hC,
        closure_image_closure hfStar, ← Set.image_comp,
        show fStar ∘ Completion.unit H = f from funext (Completion.lift_unit hZ f hf)]
    exact hEq ▸ hz₀
  exact ⟨⟨C, hC, hC_det⟩, by rw [isGenericPoint_def, Completion.closure_singleton_eq_subset, hcl]⟩

/-- Functoriality of `Completion.lift`: composing a lift with the completion lift of a continuous
map agrees with lifting the composite map. -/
theorem lift_comp_lift_unit {H : SubsetSelection.{u}} (hH : H.IsIrreducible)
    {X Y Z : Type u} [TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [T0Space Y]
    [TopologicalSpace Z] [T0Space Z] (hZ : H.IsHSober Z) {f : X → Y} (hf : Continuous f)
    {g : Y → Z} (hg : Continuous g) :
    Completion.lift hZ g hg ∘ Completion.lift (H.isHSober_completion hH Y)
      (Completion.unit H ∘ f) ((Completion.continuous_unit H).comp hf) =
      Completion.lift hZ (g ∘ f) (hg.comp hf) :=
  Completion.eq_lift_of_comp_unit hH hZ (hg.comp hf)
    ((Completion.continuous_lift hZ g hg).comp (Completion.continuous_lift _ _ _)) fun x ↦ by
      simp only [Function.comp_apply, Completion.lift_unit]

/-- The reflector functor `T0TopCat.{u} ⥤ H.SobCat` sending a $T_0$ space $X$ to
`H.Completion X`. -/
noncomputable def sobReflector (H : SubsetSelection.{u}) (hH : H.IsIrreducible) :
    T0TopCat.{u} ⥤ H.SobCat where
  obj X := ⟨⟨TopCat.of (H.Completion X.obj), (t0Property_apply _).mpr inferInstance⟩,
    H.isHSober_completion hH X.obj⟩
  map {_ Y} f := ObjectProperty.homMk (ObjectProperty.homMk (TopCat.ofHom
    ⟨Completion.lift (H.isHSober_completion hH Y.obj) (Completion.unit H ∘ f.hom)
        ((Completion.continuous_unit H).comp f.hom.hom.continuous),
      Completion.continuous_lift _ _ _⟩))
  map_id X := ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
    ConcreteCategory.hom_ext _ _ fun A ↦
      (congrFun (Completion.eq_lift_of_comp_unit hH (H.isHSober_completion hH X.obj)
        ((Completion.continuous_unit H).comp continuous_id) continuous_id (fun _ ↦ rfl)) A).symm
  map_comp {_ _ Z} f g := ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
    ConcreteCategory.hom_ext _ _ fun A ↦
      (congrFun (lift_comp_lift_unit hH (H.isHSober_completion hH Z.obj)
        f.hom.hom.continuous ((Completion.continuous_unit H).comp g.hom.hom.continuous)) A).symm

@[simp, grind =]
lemma sobReflector_obj_obj_carrier (H : SubsetSelection.{u}) (hH : H.IsIrreducible)
    (X : T0TopCat.{u}) :
    ((H.sobReflector hH).obj X).obj.obj = TopCat.of (H.Completion X.obj) := rfl

/-- The reflection adjunction `H.sobReflector hH ⊣ H.sobProperty.ι`. -/
noncomputable def sobReflectorAdjunction (H : SubsetSelection.{u}) (hH : H.IsIrreducible) :
    H.sobReflector hH ⊣ H.sobProperty.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Z ↦
        { toFun := fun g ↦ ObjectProperty.homMk (TopCat.ofHom
            ⟨g.hom.hom ∘ Completion.unit H,
              g.hom.hom.hom.continuous.comp (Completion.continuous_unit H)⟩)
          invFun := fun f ↦ ObjectProperty.homMk (ObjectProperty.homMk (TopCat.ofHom
            ⟨Completion.lift ((H.sobProperty_apply Z.obj).mp Z.property) f.hom f.hom.hom.continuous,
              Completion.continuous_lift _ _ _⟩))
          left_inv := fun g ↦ ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
            ConcreteCategory.hom_ext _ _ fun A ↦
              (congrFun (Completion.eq_lift_of_comp_unit hH
                ((H.sobProperty_apply Z.obj).mp Z.property)
                (g.hom.hom.hom.continuous.comp (Completion.continuous_unit H))
                g.hom.hom.hom.continuous (fun _ ↦ rfl)) A).symm
          right_inv := fun f ↦ ObjectProperty.hom_ext _ <| ConcreteCategory.hom_ext _ _ fun x ↦
            Completion.lift_unit ((H.sobProperty_apply Z.obj).mp Z.property) f.hom
              f.hom.hom.continuous x }
      homEquiv_naturality_left_symm := fun {_ _ Z} f g ↦
        ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
          ConcreteCategory.hom_ext _ _ fun A ↦
            (congrFun (lift_comp_lift_unit hH ((H.sobProperty_apply Z.obj).mp Z.property)
              f.hom.hom.continuous g.hom.hom.continuous) A).symm
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- For any $R$-subset system $H$, `H.sobProperty.ι : H.SobCat ⥤ T0TopCat.{u}` is reflective. -/
@[instance_reducible]
noncomputable def reflectiveSobInclusion (H : SubsetSelection.{u}) (hH : H.IsIrreducible) :
    Reflective H.sobProperty.ι where
  L := H.sobReflector hH
  adj := H.sobReflectorAdjunction hH

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

/-- Positive concrete witness: `ULift.{u} Bool` is $H$-sober for every $R$-subset system $H$. -/
theorem isHSober_ulift_bool (H : SubsetSelection.{u}) (hH : H.IsIrreducible) :
    H.IsHSober (ULift.{u} Bool) := IsHSober.of_quasiSober hH (ULift.{u} Bool)

/-- Positive concrete witness: `Bool` is $H$-sober for every $R$-subset system $H$. -/
theorem isHSober_bool (H : SubsetSelection.{0}) (hH : H.IsIrreducible) : H.IsHSober Bool :=
  IsHSober.of_quasiSober hH Bool

/-- Negative concrete witness: `CofiniteTopology ℕ` is not $\mathcal{R}$-sober. -/
theorem not_isHSober_cofinite_nat : ¬ irreducible.{0}.IsHSober (CofiniteTopology ℕ) := by
  intro hsob
  have : Infinite (CofiniteTopology ℕ) :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  have hirr : _root_.IsIrreducible (Set.univ : Set (CofiniteTopology ℕ)) := by
    refine ⟨⟨CofiniteTopology.of 0, trivial⟩, fun U V hU hV hU_ne hV_ne ↦ ?_⟩
    have hUc := (CofiniteTopology.isOpen_iff'.mp hU).resolve_left (by simpa using hU_ne.ne_empty)
    have hVc := (CofiniteTopology.isOpen_iff'.mp hV).resolve_left (by simpa using hV_ne.ne_empty)
    by_contra hemp; rw [Set.univ_inter, Set.not_nonempty_iff_eq_empty] at hemp
    have hUVc : (U ∩ V)ᶜ.Finite := Set.compl_inter U V ▸ hUc.union hVc
    exact Set.infinite_univ (by simpa [hemp] using hUVc : (Set.univ : Set _).Finite)
  obtain ⟨x, hx⟩ := hsob hirr
  have hEq : ({x} : Set (CofiniteTopology ℕ)) = Set.univ := by
    simpa [isClosed_singleton.closure_eq, closure_univ] using hx.def
  have h0 : CofiniteTopology.of 0 = x :=
    Set.mem_singleton_iff.mp (hEq.symm ▸ trivial : CofiniteTopology.of 0 ∈ ({x} : Set _))
  have h1 : CofiniteTopology.of 1 = x :=
    Set.mem_singleton_iff.mp (hEq.symm ▸ trivial : CofiniteTopology.of 1 ∈ ({x} : Set _))
  exact Nat.zero_ne_one (CofiniteTopology.of.injective (h0.trans h1.symm))

/-- Domain-authentic nontrivial positive witness for `SubsetSelection.IsHSober`. -/
theorem exists_nontrivial_isHSober (H : SubsetSelection.{u}) (hH : H.IsIrreducible) :
    ∃ (X : Type u) (tX : TopologicalSpace X) (_ : @T0Space X tX),
      Nontrivial X ∧ @SubsetSelection.IsHSober H X tX _ :=
  ⟨ULift.{u} Bool, inferInstance, inferInstance,
    ⟨⟨true⟩, ⟨false⟩, fun h ↦ Bool.noConfusion (congrArg ULift.down h)⟩, isHSober_ulift_bool H hH⟩

/-- Domain-authentic nontrivial negative witness for `SubsetSelection.IsHSober`. -/
theorem exists_nontrivial_not_isHSober :
    ∃ (X : Type) (tX : TopologicalSpace X) (_ : @T0Space X tX),
      Nontrivial X ∧ ¬ @SubsetSelection.IsHSober irreducible.{0} X tX _ :=
  ⟨CofiniteTopology ℕ, inferInstance, inferInstance,
    ⟨CofiniteTopology.of 0, CofiniteTopology.of 1,
      fun h ↦ Nat.zero_ne_one (CofiniteTopology.of.injective h)⟩, not_isHSober_cofinite_nat⟩

/-- Nontrivial positive witness for `SubsetSelection.IsHDetermined` on `Bool`. -/
theorem exists_nontrivial_isHDetermined (H : SubsetSelection.{0}) :
    ∃ A : Set Bool, H.IsHDetermined A := ⟨{true}, IsHDetermined.of_mem_sets (H.singleton_mem true)⟩

/-- Nontrivial negative witness for `SubsetSelection.IsHDetermined` on `Bool`. -/
theorem not_isHDetermined_univ_bool (H : SubsetSelection.{0}) (hH : H.IsIrreducible) :
    ¬ H.IsHDetermined (Set.univ : Set Bool) := by
  intro hdet; obtain ⟨b, hb⟩ := isIrreducible_iff_singleton.mp (hdet.isIrreducible hH)
  cases b
  · exact Bool.noConfusion (Set.mem_singleton_iff.mp (hb ▸ trivial : true ∈ ({false} : Set Bool)))
  · exact Bool.noConfusion (Set.mem_singleton_iff.mp (hb ▸ trivial : false ∈ ({true} : Set Bool)))

end SubsetSelection
end TopologicalSpace
