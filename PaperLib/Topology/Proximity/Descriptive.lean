module

public import PaperLib.Topology.Proximity.Product
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Descriptive Proximity Spaces, Descriptive Intersection, and Function Families

This module develops descriptive proximity spaces induced by a feature map $\Phi : X \to F$
(Peters, 2007; Peters, İs, and Karaca), where two subsets $A, B \subseteq X$ are descriptively
near whenever their feature images $\Phi(A)$ and $\Phi(B)$ intersect. Both the Čech proximity
`CechProximity.ofFeature Φ` and the stronger Efremovič proximity `EfremovicProximity.ofFeature Φ`
are constructed, along with the descriptive intersection $A \mathop{\cap_\Phi} B$, the Lodato
transitivity property, characterizations of descriptive proximal continuity, pullbacks and
subspaces, Cartesian-rectangle behavior under Leader products, the Peters–İs–Karaca proximity
relation on families of maps, and a non-vacuity witness on $\mathbb{R}$ via the integer floor
feature map.

## Main declarations

- `CechProximity.ofFeature`, `CechProximity.ofFeature_def`, `CechProximity.rel_ofFeature_iff`:
  the feature-induced Čech descriptive proximity `(CechProximity.discrete F).comap Φ` with
  $A\,\delta_\Phi\,B \iff \Phi(A) \cap \Phi(B) \neq \emptyset$.
- `EfremovicProximity.ofFeature`, `EfremovicProximity.ofFeature_def`,
  `EfremovicProximity.rel_ofFeature_iff`, `EfremovicProximity.toCechProximity_ofFeature`:
  the feature-induced Efremovič descriptive proximity whose underlying Čech proximity agrees
  with `CechProximity.ofFeature Φ`.
- `CechProximity.descriptiveInter`, `CechProximity.descriptiveInter_def`,
  `CechProximity.mem_descriptiveInter_iff`, `CechProximity.nonempty_descriptiveInter_iff`,
  `CechProximity.rel_ofFeature_of_descriptiveInter_nonempty`: the descriptive intersection
  $A \mathop{\cap_\Phi} B = \{x \in A \cup B \mid \Phi(x) \in \Phi(A) \cap \Phi(B)\}$ and its
  nonemptiness equivalence with $A\,\delta_\Phi\,B$.
- `CechProximity.rel_ofFeature_lodato`: Lodato transitivity for feature-induced descriptive
  proximities.
- `CechProximity.isProximalContinuous_ofFeature_iff`,
  `CechProximity.isProximalContinuous_ofFeature_iff_forall_eq`,
  `CechProximity.comap_ofFeature`, `CechProximity.rel_prod_ofFeature_prod`:
  descriptive proximal continuity via feature-image nearness and fiber preservation, pullback
  and subspace descriptive proximities, and factorization on Cartesian rectangles under Leader
  products.
- `CechProximity.descriptiveMapRel`, `CechProximity.descriptiveMapRel_def`,
  `CechProximity.descriptiveMapRel_iff`: the descriptive proximity relation between families of
  maps $\Gamma_1, \Gamma_2 \subseteq Y^X$.
- `CechProximity.rel_ofFeature_intFloor_real`, `CechProximity.descriptiveInter_intFloor_real`,
  `CechProximity.ofFeature_intFloor_ne_discrete_real`: non-vacuity witnesses on $\mathbb{R}$
  using $\lfloor \cdot \rfloor : \mathbb{R} \to \mathbb{Z}$.

## References

* Melih İs, *Topological Group Construction In Proximity And Descriptive Proximity Spaces*,
  arXiv:2309.00634 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v

open Set

/-! ### Feature-induced descriptive proximities -/

namespace CechProximity

section Feature

/-- The **feature-induced Čech descriptive proximity** $\delta_\Phi$ determined by a feature map
$\Phi : X \to F$, obtained by pulling back the discrete proximity on $F$ along $\Phi$. -/
def ofFeature {X : Type u} {F : Type v} (Φ : X → F) : CechProximity X :=
  (discrete F).comap Φ

/-- Definitional unfolding of `CechProximity.ofFeature`. -/
lemma ofFeature_def {X : Type u} {F : Type v} (Φ : X → F) :
    ofFeature Φ = (discrete F).comap Φ := rfl

/-- Two subsets $A, B \subseteq X$ are related in `CechProximity.ofFeature Φ` if and only if
their feature images $\Phi(A)$ and $\Phi(B)$ have nonempty intersection. -/
@[simp, grind =]
lemma rel_ofFeature_iff {X : Type u} {F : Type v} {Φ : X → F} {A B : Set X} :
    (ofFeature Φ).Rel A B ↔ ((Φ '' A) ∩ (Φ '' B)).Nonempty :=
  Iff.rfl

/-- Two singletons $\{x\}$ and $\{y\}$ are descriptively near under $\Phi$ if and only if
$\Phi(x) = \Phi(y)$. -/
lemma rel_ofFeature_singleton_iff {X : Type u} {F : Type v} {Φ : X → F} {x y : X} :
    (ofFeature Φ).Rel {x} {y} ↔ Φ x = Φ y := by
  simp only [rel_ofFeature_iff, image_singleton, singleton_inter_nonempty, mem_singleton_iff]

/-- The Čech closure of $A \subseteq X$ with respect to `ofFeature Φ` is the saturated fiber
$\Phi^{-1}(\Phi(A))$. -/
lemma closure_ofFeature_eq {X : Type u} {F : Type v} (Φ : X → F) (A : Set X) :
    (ofFeature Φ).closure A = Φ ⁻¹' (Φ '' A) := by
  ext x
  simp only [mem_closure_iff, rel_ofFeature_iff, image_singleton, singleton_inter_nonempty,
    mem_preimage]

/-- `CechProximity.ofFeature Φ` is separated if and only if the feature map $\Phi$ is injective. -/
lemma isSeparated_ofFeature_iff {X : Type u} {F : Type v} {Φ : X → F} :
    (ofFeature Φ).IsSeparated ↔ Function.Injective Φ := by
  simp only [isSeparated_iff, rel_ofFeature_singleton_iff]
  exact ⟨fun h x y hxy ↦ h hxy, fun h x y hxy ↦ h hxy⟩

/-- When $\Phi : X \to F$ is injective, the feature-induced Čech proximity `ofFeature Φ` coincides
with `discrete X`. -/
lemma ofFeature_eq_discrete {X : Type u} {F : Type v} {Φ : X → F} (hΦ : Function.Injective Φ) :
    ofFeature Φ = discrete X := by
  ext A B
  simp only [rel_ofFeature_iff, rel_discrete_iff, ← image_inter hΦ, image_nonempty]

end Feature

end CechProximity

namespace EfremovicProximity

section Feature

/-- The **feature-induced Efremovič descriptive proximity** determined by a feature map
$\Phi : X \to F$, where $A\,\delta_\Phi\,B \iff \Phi(A) \cap \Phi(B) \neq \emptyset$. -/
def ofFeature {X : Type u} {F : Type v} (Φ : X → F) : EfremovicProximity X where
  Rel A B := ((Φ '' A) ∩ (Φ '' B)).Nonempty
  symm' _ _ h := by rwa [inter_comm]
  union_iff' _ _ _ := by
    rw [image_union, inter_union_distrib_left]
    exact ⟨fun ⟨y, hy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h⟩) (fun h ↦ Or.inr ⟨y, h⟩),
      fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ ⟨y, Or.inl hy⟩) (fun ⟨y, hy⟩ ↦ ⟨y, Or.inr hy⟩)⟩
  nonempty_of_rel' _ _ := fun ⟨_, ⟨x₁, hx₁, _⟩, ⟨x₂, hx₂, _⟩⟩ ↦ ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  rel_of_inter_nonempty' _ _ := fun ⟨x, hxA, hxB⟩ ↦ ⟨Φ x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  exists_sep' A B h := by
    refine ⟨Φ ⁻¹' (Φ '' A), Φ ⁻¹' (Φ '' B), ?_, ?_, ?_⟩
    · rintro ⟨_, hyA, ⟨x, hxC, rfl⟩⟩
      exact hxC hyA
    · rintro ⟨_, ⟨x, hxD, rfl⟩, hyB⟩
      exact hxD hyB
    · exact disjoint_left.mpr fun x hxC hxD ↦ h ⟨Φ x, hxC, hxD⟩

/-- Definitional unfolding of `(EfremovicProximity.ofFeature Φ).Rel`. -/
lemma ofFeature_def {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) :
    (ofFeature Φ).Rel A B = ((Φ '' A) ∩ (Φ '' B)).Nonempty := rfl

/-- Two subsets $A, B \subseteq X$ are related in `EfremovicProximity.ofFeature Φ` if and only if
$\Phi(A) \cap \Phi(B) \neq \emptyset$. -/
@[simp, grind =]
lemma rel_ofFeature_iff {X : Type u} {F : Type v} {Φ : X → F} {A B : Set X} :
    (ofFeature Φ).Rel A B ↔ ((Φ '' A) ∩ (Φ '' B)).Nonempty :=
  Iff.rfl

/-- Forgetting the Efremovič separation axiom on `EfremovicProximity.ofFeature Φ` yields
`CechProximity.ofFeature Φ`. -/
@[simp]
lemma toCechProximity_ofFeature {X : Type u} {F : Type v} (Φ : X → F) :
    (ofFeature Φ).toCechProximity = CechProximity.ofFeature Φ := by
  ext A B
  rfl

/-- Two singletons $\{x\}$ and $\{y\}$ are related in `EfremovicProximity.ofFeature Φ` if and only
if $\Phi(x) = \Phi(y)$. -/
lemma rel_ofFeature_singleton_iff {X : Type u} {F : Type v} {Φ : X → F} {x y : X} :
    (ofFeature Φ).Rel {x} {y} ↔ Φ x = Φ y := by
  simp only [rel_ofFeature_iff, image_singleton, singleton_inter_nonempty, mem_singleton_iff]

/-- The Kuratowski closure of $A \subseteq X$ induced by `EfremovicProximity.ofFeature Φ` is
$\Phi^{-1}(\Phi(A))$. -/
lemma closure_ofFeature_eq {X : Type u} {F : Type v} (Φ : X → F) (A : Set X) :
    (ofFeature Φ).closure A = Φ ⁻¹' (Φ '' A) := by
  ext x
  simp only [mem_closure_iff, rel_ofFeature_iff, image_singleton, singleton_inter_nonempty,
    mem_preimage]

/-- The underlying Čech proximity of `EfremovicProximity.ofFeature Φ` is separated if and only if
$\Phi$ is injective. -/
lemma isSeparated_toCechProximity_ofFeature_iff {X : Type u} {F : Type v} {Φ : X → F} :
    (ofFeature Φ).toCechProximity.IsSeparated ↔ Function.Injective Φ := by
  rw [toCechProximity_ofFeature, CechProximity.isSeparated_ofFeature_iff]

end Feature

end EfremovicProximity

/-! ### Descriptive intersection and Lodato transitivity -/

namespace CechProximity

section DescriptiveInter

/-- The **descriptive intersection** $A \mathop{\cap_\Phi} B$ of subsets $A, B \subseteq X$ with
respect to a feature map $\Phi : X \to F$, consisting of all elements of $A \cup B$ whose feature
value belongs to $\Phi(A) \cap \Phi(B)$. -/
def descriptiveInter {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) : Set X :=
  {x ∈ A ∪ B | Φ x ∈ (Φ '' A) ∩ (Φ '' B)}

/-- Definitional unfolding of `CechProximity.descriptiveInter`. -/
lemma descriptiveInter_def {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) :
    descriptiveInter Φ A B = {x ∈ A ∪ B | Φ x ∈ (Φ '' A) ∩ (Φ '' B)} := rfl

/-- Membership characterization for the descriptive intersection `descriptiveInter Φ A B`. -/
@[simp]
lemma mem_descriptiveInter_iff {X : Type u} {F : Type v} {Φ : X → F} {A B : Set X} {x : X} :
    x ∈ descriptiveInter Φ A B ↔ x ∈ A ∪ B ∧ Φ x ∈ (Φ '' A) ∩ (Φ '' B) :=
  Iff.rfl

/-- The ordinary set intersection $A \cap B$ is contained in the descriptive intersection
$A \mathop{\cap_\Phi} B$. -/
lemma inter_subset_descriptiveInter {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) :
    A ∩ B ⊆ descriptiveInter Φ A B := by
  intro x ⟨hxA, hxB⟩
  exact ⟨Or.inl hxA, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩

/-- The descriptive intersection $A \mathop{\cap_\Phi} B$ is contained in $A \cup B$. -/
lemma descriptiveInter_subset_union {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) :
    descriptiveInter Φ A B ⊆ A ∪ B :=
  fun _ hx ↦ hx.1

/-- Descriptive intersection is symmetric: $A \mathop{\cap_\Phi} B = B \mathop{\cap_\Phi} A$. -/
lemma descriptiveInter_comm {X : Type u} {F : Type v} (Φ : X → F) (A B : Set X) :
    descriptiveInter Φ A B = descriptiveInter Φ B A := by
  ext x
  simp only [mem_descriptiveInter_iff, union_comm, inter_comm]

/-- The descriptive intersection of $\emptyset$ with any set $B$ is empty. -/
@[simp]
lemma descriptiveInter_empty_left {X : Type u} {F : Type v} (Φ : X → F) (B : Set X) :
    descriptiveInter Φ ∅ B = ∅ := by
  ext x
  simp only [mem_descriptiveInter_iff, image_empty, empty_inter, mem_empty_iff_false, and_false]

/-- The descriptive intersection of any set $A$ with $\emptyset$ is empty. -/
@[simp]
lemma descriptiveInter_empty_right {X : Type u} {F : Type v} (Φ : X → F) (A : Set X) :
    descriptiveInter Φ A ∅ = ∅ := by
  rw [descriptiveInter_comm, descriptiveInter_empty_left]

/-- The descriptive intersection $A \mathop{\cap_\Phi} B$ is nonempty if and only if the feature
images $\Phi(A)$ and $\Phi(B)$ intersect. -/
@[simp]
lemma nonempty_descriptiveInter_iff {X : Type u} {F : Type v} {Φ : X → F} {A B : Set X} :
    (descriptiveInter Φ A B).Nonempty ↔ ((Φ '' A) ∩ (Φ '' B)).Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Φ x, hx.2⟩, fun ⟨y, hyA, hyB⟩ ↦ ?_⟩
  obtain ⟨x, hxA, rfl⟩ := hyA
  exact ⟨x, Or.inl hxA, ⟨x, hxA, rfl⟩, hyB⟩

/-- If the descriptive intersection $A \mathop{\cap_\Phi} B$ is nonempty, then $A$ and $B$ are
related in `CechProximity.ofFeature Φ`. -/
lemma rel_ofFeature_of_descriptiveInter_nonempty {X : Type u} {F : Type v} {Φ : X → F}
    {A B : Set X} (h : (descriptiveInter Φ A B).Nonempty) :
    (ofFeature Φ).Rel A B :=
  rel_ofFeature_iff.mpr (nonempty_descriptiveInter_iff.mp h)

/-- Two subsets $A, B \subseteq X$ are related in `CechProximity.ofFeature Φ` if and only if their
descriptive intersection $A \mathop{\cap_\Phi} B$ is nonempty. -/
lemma rel_ofFeature_iff_nonempty_descriptiveInter {X : Type u} {F : Type v} {Φ : X → F}
    {A B : Set X} :
    (ofFeature Φ).Rel A B ↔ (descriptiveInter Φ A B).Nonempty :=
  rel_ofFeature_iff.trans nonempty_descriptiveInter_iff.symm

/-- **Lodato transitivity** for feature-induced descriptive proximities: if $A\,\delta_\Phi\,B$
and $\{b\}\,\delta_\Phi\,C$ for every $b \in B$, then $A\,\delta_\Phi\,C$. -/
theorem rel_ofFeature_lodato {X : Type u} {F : Type v} {Φ : X → F} {A B C : Set X}
    (hAB : (ofFeature Φ).Rel A B) (hBC : ∀ b ∈ B, (ofFeature Φ).Rel {b} C) :
    (ofFeature Φ).Rel A C := by
  obtain ⟨y, hyA, b, hbB, rfl⟩ := rel_ofFeature_iff.mp hAB
  obtain ⟨z, hz, hzC⟩ := rel_ofFeature_iff.mp (hBC b hbB)
  rw [image_singleton, mem_singleton_iff] at hz
  rw [← hz] at hyA
  exact rel_ofFeature_iff.mpr ⟨z, hyA, hzC⟩

end DescriptiveInter

/-! ### Descriptive proximal continuity, subspaces, products, and mapping spaces -/

section MapsAndProducts

/-- Characterization of descriptive proximal continuity between feature-induced Čech proximity
spaces in terms of feature-image intersections. -/
theorem isProximalContinuous_ofFeature_iff {X : Type u} {Y : Type v} {FX : Type*} {FY : Type*}
    (ΦX : X → FX) (ΦY : Y → FY) (f : X → Y) :
    (ofFeature ΦX).IsProximalContinuous (ofFeature ΦY) f ↔
      ∀ ⦃A B : Set X⦄, ((ΦX '' A) ∩ (ΦX '' B)).Nonempty →
        ((ΦY '' (f '' A)) ∩ (ΦY '' (f '' B))).Nonempty := by
  simp only [isProximalContinuous_iff, rel_ofFeature_iff]

/-- A map $f : X \to Y$ is descriptively proximally continuous from `ofFeature ΦX` to
`ofFeature ΦY` if and only if $f$ preserves equality of feature values. -/
theorem isProximalContinuous_ofFeature_iff_forall_eq {X : Type u} {Y : Type v}
    {FX : Type*} {FY : Type*} (ΦX : X → FX) (ΦY : Y → FY) (f : X → Y) :
    (ofFeature ΦX).IsProximalContinuous (ofFeature ΦY) f ↔
      ∀ x₁ x₂ : X, ΦX x₁ = ΦX x₂ → ΦY (f x₁) = ΦY (f x₂) := by
  refine ⟨fun hf x₁ x₂ hxeq ↦ ?_, fun h A B hAB ↦ ?_⟩
  · have hrel : (ofFeature ΦX).Rel {x₁} {x₂} := rel_ofFeature_singleton_iff.mpr hxeq
    have himg := hf hrel
    rw [image_singleton, image_singleton, rel_ofFeature_singleton_iff] at himg
    exact himg
  · obtain ⟨y, ⟨x₁, hx₁A, rfl⟩, ⟨x₂, hx₂B, hxeq⟩⟩ := rel_ofFeature_iff.mp hAB
    refine rel_ofFeature_iff.mpr ⟨ΦY (f x₁), ⟨f x₁, ⟨x₁, hx₁A, rfl⟩, rfl⟩, ?_⟩
    rw [h x₁ x₂ hxeq.symm]
    exact ⟨f x₂, ⟨x₂, hx₂B, rfl⟩, rfl⟩

/-- Any map $f : X \to Y$ intertwined via $\Phi_Y \circ f = g \circ \Phi_X$ with a feature-space
map $g : F_X \to F_Y$ is descriptively proximally continuous. -/
theorem isProximalContinuous_feature_map {X : Type u} {Y : Type v} {FX : Type*} {FY : Type*}
    {ΦX : X → FX} {ΦY : Y → FY} {f : X → Y} {g : FX → FY} (hfg : ΦY ∘ f = g ∘ ΦX) :
    (ofFeature ΦX).IsProximalContinuous (ofFeature ΦY) f := by
  refine (isProximalContinuous_ofFeature_iff_forall_eq ΦX ΦY f).mpr fun x₁ x₂ hxeq ↦ ?_
  calc
    ΦY (f x₁) = (ΦY ∘ f) x₁ := rfl
    _ = (g ∘ ΦX) x₁ := by rw [hfg]
    _ = g (ΦX x₂) := by dsimp only [Function.comp_apply]; rw [hxeq]
    _ = (g ∘ ΦX) x₂ := rfl
    _ = (ΦY ∘ f) x₂ := by rw [hfg]
    _ = ΦY (f x₂) := rfl

/-- Pulling back `CechProximity.ofFeature Φ` along any map $g : X \to Y$ yields the descriptive
proximity induced by the composite feature map $\Phi \circ g$. -/
@[simp]
lemma comap_ofFeature {X : Type u} {Y : Type v} {F : Type*} (Φ : Y → F) (g : X → Y) :
    (ofFeature Φ).comap g = ofFeature (Φ ∘ g) := by
  ext A B
  simp only [rel_comap_iff, rel_ofFeature_iff, image_comp]

/-- The subspace descriptive proximity induced on a subtype $S \subseteq X$ is generated by the
restricted feature map $s \mapsto \Phi(s)$. -/
lemma comap_subtypeVal_ofFeature {X : Type u} {F : Type v} (Φ : X → F) (S : Set X) :
    (ofFeature Φ).comap (Subtype.val : S → X) = ofFeature (fun s : S ↦ Φ s.val) :=
  comap_ofFeature Φ Subtype.val

/-- On Cartesian rectangles $B_1 \times B_2$ and $C_1 \times C_2$, the Leader product of two
feature-induced descriptive proximities holds if and only if the feature images intersect in each
coordinate. -/
theorem rel_prod_ofFeature_prod {X₁ : Type*} {F₁ : Type*} {X₂ : Type*} {F₂ : Type*}
    (Φ₁ : X₁ → F₁) (Φ₂ : X₂ → F₂) {B₁ C₁ : Set X₁} {B₂ C₂ : Set X₂} :
    ((ofFeature Φ₁).prod (ofFeature Φ₂)).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) ↔
      ((Φ₁ '' B₁) ∩ (Φ₁ '' C₁)).Nonempty ∧ ((Φ₂ '' B₂) ∩ (Φ₂ '' C₂)).Nonempty := by
  rw [rel_prod_prod, rel_ofFeature_iff, rel_ofFeature_iff]

/-- On Cartesian rectangles $B_1 \times B_2$ and $C_1 \times C_2$, the descriptive proximity
induced by the joint feature map $\Phi_1 \times \Phi_2$ holds if and only if the feature images
intersect in each coordinate. -/
theorem rel_ofFeature_prodMap_prod {X₁ : Type*} {F₁ : Type*} {X₂ : Type*} {F₂ : Type*}
    (Φ₁ : X₁ → F₁) (Φ₂ : X₂ → F₂) {B₁ C₁ : Set X₁} {B₂ C₂ : Set X₂} :
    (ofFeature (Prod.map Φ₁ Φ₂)).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) ↔
      ((Φ₁ '' B₁) ∩ (Φ₁ '' C₁)).Nonempty ∧ ((Φ₂ '' B₂) ∩ (Φ₂ '' C₂)).Nonempty := by
  refine ⟨fun ⟨_, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩, ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hxy⟩⟩ ↦ ?_,
    fun ⟨⟨z₁, ⟨x₁, hx₁, hzx₁⟩, ⟨y₁, hy₁, hzy₁⟩⟩, ⟨z₂, ⟨x₂, hx₂, hzx₂⟩, ⟨y₂, hy₂, hzy₂⟩⟩⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
    exact ⟨⟨Φ₁ x₁, ⟨x₁, hx₁, rfl⟩, ⟨y₁, hy₁, h1⟩⟩, ⟨Φ₂ x₂, ⟨x₂, hx₂, rfl⟩, ⟨y₂, hy₂, h2⟩⟩⟩
  · refine ⟨(z₁, z₂), ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, Prod.ext hzx₁ hzx₂⟩,
      ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, Prod.ext hzy₁ hzy₂⟩⟩

/-- On Cartesian rectangles, the Leader binary product `(ofFeature Φ₁).prod (ofFeature Φ₂)`
agrees with the descriptive proximity `ofFeature (Prod.map Φ₁ Φ₂)` induced by the product
feature map. -/
theorem rel_prod_ofFeature_prod_iff_ofFeature_prodMap {X₁ : Type*} {F₁ : Type*}
    {X₂ : Type*} {F₂ : Type*} (Φ₁ : X₁ → F₁) (Φ₂ : X₂ → F₂)
    {B₁ C₁ : Set X₁} {B₂ C₂ : Set X₂} :
    ((ofFeature Φ₁).prod (ofFeature Φ₂)).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) ↔
      (ofFeature (Prod.map Φ₁ Φ₂)).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) :=
  (rel_prod_ofFeature_prod Φ₁ Φ₂).trans (rel_ofFeature_prodMap_prod Φ₁ Φ₂).symm

/-- The **descriptive proximity relation on function families** (Peters–İs–Karaca): two families
$\Gamma_1, \Gamma_2 \subseteq Y^X$ are related with respect to $(\zeta_1, \zeta_2)$ whenever
$A\,\zeta_1\,B$ implies $f(A)\,\zeta_2\,g(B)$ for all $f \in \Gamma_1$ and $g \in \Gamma_2$. -/
def descriptiveMapRel {X : Type u} {Y : Type v} (ζ₁ : CechProximity X) (ζ₂ : CechProximity Y)
    (Γ₁ Γ₂ : Set (X → Y)) : Prop :=
  ∀ ⦃A B : Set X⦄, ζ₁.Rel A B → ∀ f ∈ Γ₁, ∀ g ∈ Γ₂, ζ₂.Rel (f '' A) (g '' B)

/-- Definitional unfolding of `CechProximity.descriptiveMapRel`. -/
lemma descriptiveMapRel_def {X : Type u} {Y : Type v} (ζ₁ : CechProximity X)
    (ζ₂ : CechProximity Y) (Γ₁ Γ₂ : Set (X → Y)) :
    descriptiveMapRel ζ₁ ζ₂ Γ₁ Γ₂ =
      ∀ ⦃A B : Set X⦄, ζ₁.Rel A B → ∀ f ∈ Γ₁, ∀ g ∈ Γ₂, ζ₂.Rel (f '' A) (g '' B) := rfl

/-- Characterization of `CechProximity.descriptiveMapRel`. -/
lemma descriptiveMapRel_iff {X : Type u} {Y : Type v} {ζ₁ : CechProximity X}
    {ζ₂ : CechProximity Y} {Γ₁ Γ₂ : Set (X → Y)} :
    descriptiveMapRel ζ₁ ζ₂ Γ₁ Γ₂ ↔
      ∀ ⦃A B : Set X⦄, ζ₁.Rel A B → ∀ f ∈ Γ₁, ∀ g ∈ Γ₂, ζ₂.Rel (f '' A) (g '' B) :=
  Iff.rfl

/-- Symmetry of the function-family proximity relation `descriptiveMapRel`. -/
lemma descriptiveMapRel_symm {X : Type u} {Y : Type v} {ζ₁ : CechProximity X}
    {ζ₂ : CechProximity Y} {Γ₁ Γ₂ : Set (X → Y)} (h : descriptiveMapRel ζ₁ ζ₂ Γ₁ Γ₂) :
    descriptiveMapRel ζ₁ ζ₂ Γ₂ Γ₁ :=
  fun _ _ hAB g hg f hf ↦ ζ₂.symm (h (ζ₁.symm hAB) f hf g hg)

/-- Right union distributivity of `descriptiveMapRel`. -/
lemma descriptiveMapRel_union_iff {X : Type u} {Y : Type v} {ζ₁ : CechProximity X}
    {ζ₂ : CechProximity Y} {Γ Γ₁ Γ₂ : Set (X → Y)} :
    descriptiveMapRel ζ₁ ζ₂ Γ (Γ₁ ∪ Γ₂) ↔
      descriptiveMapRel ζ₁ ζ₂ Γ Γ₁ ∧ descriptiveMapRel ζ₁ ζ₂ Γ Γ₂ := by
  refine ⟨fun h ↦ ⟨fun _ _ hAB f hf g hg ↦ h hAB f hf g (Or.inl hg),
      fun _ _ hAB f hf g hg ↦ h hAB f hf g (Or.inr hg)⟩,
    fun ⟨h₁, h₂⟩ _ _ hAB f hf g hg ↦ hg.elim (h₁ hAB f hf g) (h₂ hAB f hf g)⟩

/-- Left union distributivity of `descriptiveMapRel`. -/
lemma descriptiveMapRel_union_left_iff {X : Type u} {Y : Type v} {ζ₁ : CechProximity X}
    {ζ₂ : CechProximity Y} {Γ₁ Γ₂ Γ : Set (X → Y)} :
    descriptiveMapRel ζ₁ ζ₂ (Γ₁ ∪ Γ₂) Γ ↔
      descriptiveMapRel ζ₁ ζ₂ Γ₁ Γ ∧ descriptiveMapRel ζ₁ ζ₂ Γ₂ Γ :=
  ⟨fun h ↦ ⟨descriptiveMapRel_symm (descriptiveMapRel_union_iff.mp (descriptiveMapRel_symm h)).1,
      descriptiveMapRel_symm (descriptiveMapRel_union_iff.mp (descriptiveMapRel_symm h)).2⟩,
    fun ⟨h₁, h₂⟩ ↦ descriptiveMapRel_symm
      (descriptiveMapRel_union_iff.mpr ⟨descriptiveMapRel_symm h₁, descriptiveMapRel_symm h₂⟩)⟩

/-- A singleton family $\{f\}$ is self-related under `descriptiveMapRel ζ₁ ζ₂` if and only if
$f$ is proximally continuous from $\zeta_1$ to $\zeta_2$. -/
lemma descriptiveMapRel_singleton_self_iff {X : Type u} {Y : Type v} {ζ₁ : CechProximity X}
    {ζ₂ : CechProximity Y} {f : X → Y} :
    descriptiveMapRel ζ₁ ζ₂ {f} {f} ↔ ζ₁.IsProximalContinuous ζ₂ f := by
  simp only [descriptiveMapRel_iff, mem_singleton_iff, forall_eq, isProximalContinuous_iff]

/-- Between feature-induced descriptive proximity spaces `ofFeature ΦX` and `ofFeature ΦY`,
two families $\Gamma_1, \Gamma_2 \subseteq Y^X$ are related under `descriptiveMapRel` if and
only if $\Phi_X(x_1) = \Phi_X(x_2)$ implies $\Phi_Y(f(x_1)) = \Phi_Y(g(x_2))$ for all
$f \in \Gamma_1$ and $g \in \Gamma_2$. -/
lemma descriptiveMapRel_ofFeature_iff {X : Type u} {Y : Type v} {FX : Type*} {FY : Type*}
    {ΦX : X → FX} {ΦY : Y → FY} {Γ₁ Γ₂ : Set (X → Y)} :
    descriptiveMapRel (ofFeature ΦX) (ofFeature ΦY) Γ₁ Γ₂ ↔
      ∀ x₁ x₂ : X, ΦX x₁ = ΦX x₂ → ∀ f ∈ Γ₁, ∀ g ∈ Γ₂, ΦY (f x₁) = ΦY (g x₂) := by
  refine ⟨fun h x₁ x₂ hxeq f hf g hg ↦ ?_, fun h A B hAB f hf g hg ↦ ?_⟩
  · have hrel := h (rel_ofFeature_singleton_iff.mpr hxeq) f hf g hg
    rw [image_singleton, image_singleton, rel_ofFeature_singleton_iff] at hrel
    exact hrel
  · obtain ⟨y, ⟨x₁, hx₁A, rfl⟩, ⟨x₂, hx₂B, hxeq⟩⟩ := rel_ofFeature_iff.mp hAB
    refine rel_ofFeature_iff.mpr ⟨ΦY (f x₁), ⟨f x₁, ⟨x₁, hx₁A, rfl⟩, rfl⟩, ?_⟩
    rw [h x₁ x₂ hxeq.symm f hf g hg]
    exact ⟨g x₂, ⟨x₂, hx₂B, rfl⟩, rfl⟩

end MapsAndProducts

/-! ### Non-vacuity witness on `ℝ` -/

section Witnesses

/-- Under the integer floor feature map $\lfloor \cdot \rfloor : \mathbb{R} \to \mathbb{Z}$,
the disjoint half-open intervals $[0, 1/2)$ and $[1/2, 1)$ are descriptively near. -/
theorem rel_ofFeature_intFloor_real :
    (ofFeature (Int.floor : ℝ → ℤ)).Rel (Ico (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) := by
  refine rel_ofFeature_iff.mpr ⟨(0 : ℤ), ⟨0, ?_, Int.floor_zero⟩, ⟨1 / 2, ?_, ?_⟩⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Under $\lfloor \cdot \rfloor : \mathbb{R} \to \mathbb{Z}$, the descriptive intersection of
the disjoint intervals $[0, 1/2)$ and $[1/2, 1)$ is nonempty. -/
theorem descriptiveInter_intFloor_real :
    (descriptiveInter (Int.floor : ℝ → ℤ) (Ico (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1)).Nonempty :=
  rel_ofFeature_iff_nonempty_descriptiveInter.mp rel_ofFeature_intFloor_real

/-- On $\mathbb{R}$, the descriptive proximity induced by $\lfloor \cdot \rfloor : \mathbb{R} \to
\mathbb{Z}$ is strictly coarser than `CechProximity.discrete ℝ`. -/
theorem ofFeature_intFloor_ne_discrete_real :
    ofFeature (Int.floor : ℝ → ℤ) ≠ discrete ℝ := by
  intro h
  have hrel := rel_ofFeature_intFloor_real
  rw [h, rel_discrete_iff] at hrel
  obtain ⟨x, hx₁, hx₂⟩ := hrel
  exact lt_irrefl x (hx₁.2.trans_le hx₂.1)

end Witnesses

end CechProximity
