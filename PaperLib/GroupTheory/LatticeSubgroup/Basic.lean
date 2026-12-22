module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Basic

/-!
# Lattice-Valued Subsets, $L$-Subgroups, and Level Cuts

This module develops the foundational theory of lattice-valued subsets ($L$-subsets) and
lattice-valued subgroups ($L$-subgroups) taking values in a complete lattice $L$:

- **$L$-subsets** (`LSubset`): tips `LSubset.tip`, tails `LSubset.tail`, level subsets
  `LSubset.level`, $L$-points `LSubset.point`, set products `LSubset.setProd` (associative on
  semigroups over an `Order.Frame`), images `LSubset.map` and preimages `LSubset.comap`,
  characteristic $L$-subsets `LSubset.char`, and the sup-property `LSubset.HasSupProperty`.
- **$L$-subgroups** (`IsLSubgroup`, `LSubgroup`): predicates and bundled structures for
  $L$-subgroups of a group $G$, their complete lattice structure, generated $L$-subgroups
  `LSubgroup.gen`, level-cut subgroups `LSubgroup.levelSubgroup`, characteristic $L$-subgroups
  `LSubgroup.ofSubgroup`, constant $L$-subgroups `LSubgroup.const`, trivial $L$-subgroups
  `LSubgroup.trivialSubgroup`, properness `LSubgroup.IsProperIn`, normality `LSubgroup.IsNormalIn`,
  and homomorphic images `LSubgroup.map` and preimages `LSubgroup.comap`.
- **Level-cut and generation theorems**: level-cut characterizations of $L$-subgroups, sub-objects,
  and normal $L$-subgroups (`isLSubgroup_iff_forall_nonempty_level`,
  `LSubgroup.IsLSubgroupOf_iff_level`, `LSubgroup.isNormalIn_iff_forall_nonempty_level`),
  together with the generation formula `LSubgroup.gen_form` and sup-property level formula
  `LSubgroup.gen_sup` over a frame.

## Main declarations

- `LSubset.tip`, `LSubset.tail`, `LSubset.level`, `LSubset.point`, `LSubset.setProd`,
  `LSubset.map`, `LSubset.comap`, `LSubset.char`, `LSubset.HasSupProperty`.
- `IsLSubgroup`, `isLSubgroup_iff_forall_nonempty_level`, `LSubgroup`, `LSubgroup.gen`,
  `LSubgroup.levelSubgroup`, `LSubgroup.ofSubgroup`, `LSubgroup.const`,
  `LSubgroup.trivialSubgroup`, `LSubgroup.IsProperIn`, `LSubgroup.IsLSubgroupOf_iff_level`,
  `LSubgroup.IsNormalIn`, `LSubgroup.isNormalIn_iff_forall_nonempty_level`, `LSubgroup.map`,
  `LSubgroup.comap`, `LSubgroup.gen_form`, `LSubgroup.gen_sup`.

## References

* Iffat Jahan, Ananya Manas, *Pronormal L-subgroups of an L-group*, arXiv:2506.21652 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LSubset

section CompleteLattice

variable {X Y L : Type*} [CompleteLattice L]

/-- The tip `⨆ x, μ x` of an `L`-subset `μ : X → L`. -/
def tip (μ : X → L) : L :=
  ⨆ x : X, μ x

/-- The tail `⨅ x, μ x` of an `L`-subset `μ : X → L`. -/
def tail (μ : X → L) : L :=
  ⨅ x : X, μ x

/-- Definitional formula for `LSubset.tip`. -/
lemma tip_def (μ : X → L) : tip μ = ⨆ x : X, μ x := rfl

/-- Definitional formula for `LSubset.tail`. -/
lemma tail_def (μ : X → L) : tail μ = ⨅ x : X, μ x := rfl

/-- Every value `μ x` lies below `LSubset.tip μ`. -/
lemma le_tip (μ : X → L) (x : X) : μ x ≤ tip μ :=
  le_iSup μ x

/-- `LSubset.tail μ` lies below every value `μ x`. -/
lemma tail_le (μ : X → L) (x : X) : tail μ ≤ μ x :=
  iInf_le μ x

/-- Universal characterization of `tip μ ≤ a`. -/
lemma tip_le_iff {μ : X → L} {a : L} : tip μ ≤ a ↔ ∀ x : X, μ x ≤ a :=
  iSup_le_iff

/-- Universal characterization of `a ≤ tail μ`. -/
lemma le_tail_iff {μ : X → L} {a : L} : a ≤ tail μ ↔ ∀ x : X, a ≤ μ x :=
  le_iInf_iff

/-- Monotonicity of `LSubset.tip`. -/
@[gcongr]
lemma tip_mono {μ η : X → L} (h : μ ≤ η) : tip μ ≤ tip η :=
  iSup_mono h

/-- Monotonicity of `LSubset.tail`. -/
@[gcongr]
lemma tail_mono {μ η : X → L} (h : μ ≤ η) : tail μ ≤ tail η :=
  iInf_mono h

/-- On a nonempty domain, `LSubset.tail μ ≤ LSubset.tip μ`. -/
lemma tail_le_tip [Nonempty X] (μ : X → L) : tail μ ≤ tip μ :=
  let ⟨x⟩ := ‹Nonempty X›
  (tail_le μ x).trans (le_tip μ x)

/-- The `a`-level subset `{x : X | a ≤ μ x}` of an `L`-subset `μ : X → L`. -/
def level (μ : X → L) (a : L) : Set X :=
  {x : X | a ≤ μ x}

/-- Definitional formula for `LSubset.level`. -/
lemma level_def (μ : X → L) (a : L) : level μ a = {x : X | a ≤ μ x} := rfl

/-- Membership characterization for `LSubset.level`. -/
@[simp, grind =]
lemma mem_level_iff {μ : X → L} {a : L} {x : X} : x ∈ level μ a ↔ a ≤ μ x :=
  Iff.rfl

/-- Monotonicity of `LSubset.level` in the `L`-subset argument. -/
@[gcongr]
lemma level_mono {μ η : X → L} (h : μ ≤ η) (a : L) : level μ a ⊆ level η a :=
  fun _ hx ↦ hx.trans (h _)

/-- Antitonicity of `LSubset.level` in the threshold `a : L`. -/
lemma level_antitone (μ : X → L) : Antitone (level μ) :=
  fun _ _ hab _ hx ↦ hab.trans hx

/-- The `⊥`-level subset of any `L`-subset is `Set.univ`. -/
@[simp]
lemma level_bot (μ : X → L) : level μ ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ bot_le

/-- Level sets commute with pointwise infima. -/
lemma level_inf (μ η : X → L) (a : L) : level (μ ⊓ η) a = level μ a ∩ level η a := by
  ext x
  simp

/-- The `L`-point `a_x : X → L` taking value `a` at `x` and `⊥` elsewhere. -/
noncomputable def point (a : L) (x : X) : X → L := by
  classical exact fun y ↦ if y = x then a else ⊥

/-- Definitional formula for `LSubset.point`. -/
lemma point_def (a : L) (x : X) :
    point a x = fun y ↦ @ite L (y = x) (Classical.propDecidable _) a ⊥ := rfl

/-- Evaluation of `LSubset.point a x` at `x`. -/
@[simp, grind =]
lemma point_apply_self (a : L) (x : X) : point a x x = a := by
  classical simp [point]

/-- Evaluation of `LSubset.point a x` off `x`. -/
@[simp]
lemma point_apply_of_ne (a : L) {x y : X} (h : y ≠ x) : point a x y = ⊥ := by
  classical simp [point, h]

/-- Point containment `LSubset.point a x ≤ μ` is equivalent to `a ≤ μ x`. -/
@[simp, grind =]
lemma point_le_iff {a : L} {x : X} {μ : X → L} : point a x ≤ μ ↔ a ≤ μ x := by
  constructor
  · intro h
    simpa using h x
  · intro h y
    classical
    by_cases hy : y = x
    · subst hy
      simpa using h
    · simp [hy]

/-- The `⊥`-point at `x` is the bottom `L`-subset. -/
@[simp]
lemma point_bot (x : X) : point (⊥ : L) x = ⊥ := by
  ext y
  classical
  by_cases hy : y = x <;> simp [hy]

/-- Monotonicity of `LSubset.point` in the grade `a : L`. -/
@[gcongr]
lemma point_mono {a b : L} (hab : a ≤ b) (x : X) : point a x ≤ point b x :=
  point_le_iff.mpr (hab.trans (point_apply_self b x).symm.le)

/-- Set product `(μ ∘ η)(x) = sSup { μ y ⊓ η z | y * z = x }` on a type with multiplication. -/
def setProd {M : Type*} [Mul M] (μ η : M → L) (x : M) : L :=
  sSup ((fun p : M × M ↦ μ p.1 ⊓ η p.2) '' {p : M × M | p.1 * p.2 = x})

/-- Definitional formula for `LSubset.setProd`. -/
lemma setProd_def {M : Type*} [Mul M] (μ η : M → L) (x : M) :
    setProd μ η x =
      sSup ((fun p : M × M ↦ μ p.1 ⊓ η p.2) '' {p : M × M | p.1 * p.2 = x}) := rfl

/-- Lower bound on `LSubset.setProd μ η x` from any factorization `y * z = x`. -/
lemma le_setProd {M : Type*} [Mul M] {μ η : M → L} {x y z : M} (h : y * z = x) :
    μ y ⊓ η z ≤ setProd μ η x :=
  le_sSup ⟨(y, z), h, rfl⟩

/-- Upper bound criterion for `LSubset.setProd μ η x ≤ a`. -/
lemma setProd_le {M : Type*} [Mul M] {μ η : M → L} {x : M} {a : L}
    (h : ∀ y z : M, y * z = x → μ y ⊓ η z ≤ a) : setProd μ η x ≤ a := by
  refine sSup_le ?_
  rintro _ ⟨⟨y, z⟩, hyz, rfl⟩
  exact h y z hyz

/-- Universal characterization of `LSubset.setProd μ η x ≤ a`. -/
lemma setProd_le_iff {M : Type*} [Mul M] {μ η : M → L} {x : M} {a : L} :
    setProd μ η x ≤ a ↔ ∀ y z : M, y * z = x → μ y ⊓ η z ≤ a :=
  ⟨fun h _ _ hyz ↦ (le_setProd hyz).trans h, setProd_le⟩

/-- Monotonicity of `LSubset.setProd` in both arguments. -/
@[gcongr]
lemma setProd_mono {M : Type*} [Mul M] {μ₁ μ₂ η₁ η₂ : M → L}
    (hμ : μ₁ ≤ μ₂) (hη : η₁ ≤ η₂) : setProd μ₁ η₁ ≤ setProd μ₂ η₂ :=
  fun _ ↦ setProd_le fun y z hyz ↦ (inf_le_inf (hμ y) (hη z)).trans (le_setProd hyz)

/-- On a group, `LSubset.setProd μ η x` simplifies to `⨆ y : G, μ y ⊓ η (y⁻¹ * x)`. -/
theorem setProd_eq_iSup {G : Type*} [Group G] (μ η : G → L) (x : G) :
    setProd μ η x = ⨆ y : G, μ y ⊓ η (y⁻¹ * x) := by
  refine le_antisymm ?_ (iSup_le fun y ↦ le_setProd (mul_inv_cancel_left y x))
  refine setProd_le fun y z hyz ↦ ?_
  have hz : z = y⁻¹ * x := eq_inv_mul_of_mul_eq hyz
  rw [hz]
  exact le_iSup (fun y : G ↦ μ y ⊓ η (y⁻¹ * x)) y

/-- Right-indexed group formula `LSubset.setProd μ η x = ⨆ z : G, μ (x * z⁻¹) ⊓ η z`. -/
theorem setProd_eq_iSup_right {G : Type*} [Group G] (μ η : G → L) (x : G) :
    setProd μ η x = ⨆ z : G, μ (x * z⁻¹) ⊓ η z := by
  refine le_antisymm ?_ (iSup_le fun z ↦ le_setProd (inv_mul_cancel_right x z))
  refine setProd_le fun y z hyz ↦ ?_
  have hy : y = x * z⁻¹ := eq_mul_inv_of_mul_eq hyz
  rw [hy]
  exact le_iSup (fun z : G ↦ μ (x * z⁻¹) ⊓ η z) z

/-- Left coset evaluation `setProd (point a x) η z = a ⊓ η (x⁻¹ * z)` on a group. -/
lemma setProd_point_left {G : Type*} [Group G] (a : L) (x : G) (η : G → L) (z : G) :
    setProd (point a x) η z = a ⊓ η (x⁻¹ * z) := by
  rw [setProd_eq_iSup]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · classical
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  · refine le_trans ?_ (le_iSup (fun y : G ↦ point a x y ⊓ η (y⁻¹ * z)) x)
    simp

/-- Right coset evaluation `setProd η (point a x) z = a ⊓ η (z * x⁻¹)` on a group. -/
lemma setProd_point_right {G : Type*} [Group G] (η : G → L) (a : L) (x z : G) :
    setProd η (point a x) z = a ⊓ η (z * x⁻¹) := by
  rw [setProd_eq_iSup_right]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · classical
    by_cases hy : y = x
    · subst hy
      simp [inf_comm]
    · simp [hy]
  · refine le_trans ?_ (le_iSup (fun y : G ↦ η (z * y⁻¹) ⊓ point a x y) x)
    simp [inf_comm]

/-- Image of an `L`-subset `μ : X → L` along `f : X → Y`. -/
def map (f : X → Y) (μ : X → L) (y : Y) : L :=
  ⨆ x ∈ f ⁻¹' {y}, μ x

/-- Definitional formula for `LSubset.map`. -/
lemma map_def (f : X → Y) (μ : X → L) (y : Y) : map f μ y = ⨆ x ∈ f ⁻¹' {y}, μ x := rfl

end CompleteLattice

section Comap

variable {X Y L : Type*}

/-- Preimage of an `L`-subset `ν : Y → L` along `f : X → Y`. -/
def comap (f : X → Y) (ν : Y → L) (x : X) : L :=
  ν (f x)

/-- Definitional formula for `LSubset.comap`. -/
lemma comap_def (f : X → Y) (ν : Y → L) : comap f ν = fun x ↦ ν (f x) := rfl

/-- Pointwise evaluation of `LSubset.comap`. -/
@[simp, grind =]
lemma comap_apply (f : X → Y) (ν : Y → L) (x : X) : comap f ν x = ν (f x) := rfl

end Comap

section CompleteLattice

variable {X Y L : Type*} [CompleteLattice L]

/-- Lower bound `μ x ≤ LSubset.map f μ (f x)`. -/
lemma le_map_apply (f : X → Y) (μ : X → L) (x : X) : μ x ≤ map f μ (f x) :=
  le_iSup₂ (f := fun z (_ : z ∈ f ⁻¹' {f x}) ↦ μ z) x rfl

/-- Pointwise upper bound characterization for `LSubset.map f μ y ≤ a`. -/
lemma map_apply_le_iff {f : X → Y} {μ : X → L} {y : Y} {a : L} :
    map f μ y ≤ a ↔ ∀ x : X, f x = y → μ x ≤ a :=
  ⟨fun h x hx ↦ (hx ▸ le_map_apply f μ x).trans h, fun h ↦ iSup₂_le fun x hx ↦ h x hx⟩

/-- Galois adjunction between `LSubset.map f` and `LSubset.comap f`. -/
lemma map_le_iff {f : X → Y} {μ : X → L} {ν : Y → L} : map f μ ≤ ν ↔ μ ≤ comap f ν :=
  ⟨fun h x ↦ (le_map_apply f μ x).trans (h (f x)),
   fun h _ ↦ map_apply_le_iff.mpr fun x hx ↦ hx ▸ h x⟩

/-- `LSubset.map f` and `LSubset.comap f` form a Galois connection. -/
lemma gc_map_comap (f : X → Y) :
    GaloisConnection (map f : (X → L) → (Y → L)) (comap f) :=
  fun _ _ ↦ map_le_iff

/-- `LSubset.map f` preserves binary joins. -/
lemma map_sup (f : X → Y) (μ η : X → L) : map f (μ ⊔ η) = map f μ ⊔ map f η :=
  (gc_map_comap f).l_sup

/-- Monotonicity of `LSubset.map`. -/
@[gcongr]
lemma map_mono {f : X → Y} {μ₁ μ₂ : X → L} (h : μ₁ ≤ μ₂) : map f μ₁ ≤ map f μ₂ :=
  (gc_map_comap f).monotone_l h

/-- Monotonicity of `LSubset.comap`. -/
@[gcongr]
lemma comap_mono {f : X → Y} {ν₁ ν₂ : Y → L} (h : ν₁ ≤ ν₂) : comap f ν₁ ≤ comap f ν₂ :=
  fun _ ↦ h _

/-- Images of level subsets satisfy `f '' level μ t ⊆ level (map f μ) t`. -/
lemma map_level_subset (f : X → Y) (μ : X → L) (t : L) :
    f '' level μ t ⊆ level (map f μ) t := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx.trans (le_map_apply f μ x)

/-- Image of an `L`-point under `f`. -/
@[simp]
lemma map_point (f : X → Y) (a : L) (x : X) : map f (point a x) = point a (f x) := by
  ext y
  refine le_antisymm ?_ ?_
  · refine map_apply_le_iff.mpr fun z hz ↦ ?_
    classical
    by_cases hzx : z = x
    · subst hzx
      subst hz
      simp
    · simp [hzx]
  · classical
    by_cases hy : y = f x
    · subst hy
      simpa using le_map_apply f (point a x) x
    · simp [hy]

/-- Characteristic `L`-subset `1_A : X → L` of a set `A ⊆ X`. -/
noncomputable def char (A : Set X) : X → L := by
  classical exact fun x ↦ if x ∈ A then ⊤ else ⊥

/-- Definitional formula for `LSubset.char`. -/
lemma char_def (A : Set X) :
    char (L := L) A = fun x ↦ @ite L (x ∈ A) (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Evaluation of `LSubset.char A` at `x ∈ A`. -/
@[simp]
lemma char_apply_of_mem {A : Set X} {x : X} (hx : x ∈ A) : char (L := L) A x = ⊤ := by
  classical simp [char, hx]

/-- Evaluation of `LSubset.char A` at `x ∉ A`. -/
@[simp]
lemma char_apply_of_notMem {A : Set X} {x : X} (hx : x ∉ A) : char (L := L) A x = ⊥ := by
  classical simp [char, hx]

/-- Monotonicity of `LSubset.char`. -/
@[gcongr]
lemma char_mono {A B : Set X} (h : A ⊆ B) : char (L := L) A ≤ char B := by
  intro x
  classical
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · simp [hx]

/-- The tip of the characteristic `L`-subset of a nonempty set is `⊤`. -/
lemma char_tip_of_nonempty {A : Set X} (hA : A.Nonempty) : tip (char (L := L) A) = ⊤ := by
  obtain ⟨x, hx⟩ := hA
  refine le_antisymm (tip_le_iff.mpr fun _ ↦ le_top) ?_
  simpa [hx] using le_tip (char (L := L) A) x

/-- Every nonzero level set of `LSubset.char A` recovers `A`. -/
lemma char_level_of_ne_bot (A : Set X) {a : L} (ha : a ≠ ⊥) :
    level (char (L := L) A) a = A := by
  ext x
  rw [mem_level_iff]
  classical
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, ha]

/-- An `L`-subset `μ : X → L` has the sup-property if every nonempty subset `A ⊆ X` attains its
supremum `⨆ a ∈ A, μ a` at some element `a₀ ∈ A`. -/
def HasSupProperty (μ : X → L) : Prop :=
  ∀ A : Set X, A.Nonempty → ∃ a₀ ∈ A, ⨆ a ∈ A, μ a = μ a₀

/-- Definitional characterization of `LSubset.HasSupProperty`. -/
lemma hasSupProperty_def (μ : X → L) :
    HasSupProperty μ ↔ ∀ A : Set X, A.Nonempty → ∃ a₀ ∈ A, ⨆ a ∈ A, μ a = μ a₀ :=
  Iff.rfl

/-- Attainment characterization of `LSubset.HasSupProperty` via upper bounds. -/
lemma hasSupProperty_iff {μ : X → L} :
    HasSupProperty μ ↔ ∀ A : Set X, A.Nonempty → ∃ a₀ ∈ A, ∀ a ∈ A, μ a ≤ μ a₀ := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨a₀, ha₀, heq⟩ := h A hA
    exact ⟨a₀, ha₀, fun a ha ↦ heq ▸ le_iSup₂ (f := fun z (_ : z ∈ A) ↦ μ z) a ha⟩
  · obtain ⟨a₀, ha₀, hmax⟩ := h A hA
    refine ⟨a₀, ha₀, le_antisymm (iSup₂_le hmax) ?_⟩
    exact le_iSup₂ (f := fun z (_ : z ∈ A) ↦ μ z) a₀ ha₀

/-- Any `L`-subset satisfying `HasSupProperty` has totally ordered values at pairs of points. -/
lemma HasSupProperty.le_total {μ : X → L} (h : HasSupProperty μ) (x y : X) :
    μ x ≤ μ y ∨ μ y ≤ μ x := by
  obtain ⟨z, hz, hz_eq⟩ := h {x, y} ⟨x, by simp⟩
  have hsup : (⨆ a ∈ ({x, y} : Set X), μ a) = μ x ⊔ μ y := by
    refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (sup_le ?_ ?_)
    · rcases ha with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · exact le_iSup₂ (f := fun a (_ : a ∈ ({x, y} : Set X)) ↦ μ a) x (by simp)
    · exact le_iSup₂ (f := fun a (_ : a ∈ ({x, y} : Set X)) ↦ μ a) y (by simp)
  rw [hsup] at hz_eq
  rcases hz with rfl | rfl
  · right
    rw [← hz_eq]
    exact le_sup_right
  · left
    rw [← hz_eq]
    exact le_sup_left

/-- Any `L`-subset satisfying `HasSupProperty` has a totally ordered image `Set.range μ`. -/
lemma HasSupProperty.le_total_on_range {μ : X → L} (h : HasSupProperty μ) :
    ∀ a ∈ Set.range μ, ∀ b ∈ Set.range μ, a ≤ b ∨ b ≤ a := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact h.le_total x y

/-- On a finite domain, any `L`-subset with totally ordered image satisfies `HasSupProperty`. -/
lemma HasSupProperty.of_finite [Finite X] {μ : X → L}
    (htot : ∀ x y : X, μ x ≤ μ y ∨ μ y ≤ μ x) : HasSupProperty μ := by
  rw [hasSupProperty_iff]
  intro A hA
  have hfin : A.Finite := A.toFinite
  revert hA
  induction A, hfin using Set.Finite.induction_on with
  | empty => intro hA; exact absurd hA Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    intro _
    by_cases hsne : s.Nonempty
    · obtain ⟨b₀, hb₀, hmax⟩ := ih hsne
      rcases htot a b₀ with hab | hba
      · refine ⟨b₀, Set.mem_insert_of_mem a hb₀, fun x hx ↦ ?_⟩
        rcases hx with rfl | hx
        · exact hab
        · exact hmax x hx
      · refine ⟨a, Set.mem_insert a s, fun x hx ↦ ?_⟩
        rcases hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans hba
    · rw [Set.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      exact ⟨a, Set.mem_insert a ∅, fun x hx ↦ by simp only [Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at hx; exact hx ▸ le_rfl⟩

/-- Every characteristic `L`-subset satisfies `HasSupProperty`. -/
lemma hasSupProperty_char (A : Set X) : HasSupProperty (char (L := L) A) := by
  rw [hasSupProperty_iff]
  intro B hB
  by_cases hex : ∃ x ∈ B, x ∈ A
  · obtain ⟨x, hxB, hxA⟩ := hex
    have htop : char (L := L) A x = ⊤ := char_apply_of_mem hxA
    exact ⟨x, hxB, fun y _ ↦ htop.symm ▸ le_top⟩
  · obtain ⟨x, hxB⟩ := hB
    refine ⟨x, hxB, fun y hyB ↦ ?_⟩
    have hyA : y ∉ A := fun hy ↦ hex ⟨y, hyB, hy⟩
    rw [char_apply_of_notMem hyA]
    exact bot_le

end CompleteLattice

section CompleteLinearOrder

/-- On a finite domain, every map into a complete linear order satisfies `HasSupProperty`. -/
lemma HasSupProperty.of_finite_linear {X L : Type*} [CompleteLinearOrder L] [Finite X]
    (μ : X → L) : HasSupProperty μ :=
  HasSupProperty.of_finite fun x y ↦ _root_.le_total (μ x) (μ y)

end CompleteLinearOrder

section Frame

/-- Associativity of `LSubset.setProd` on a semigroup over a frame. -/
theorem setProd_assoc {S L : Type*} [Semigroup S] [Order.Frame L] (μ η θ : S → L) :
    setProd (setProd μ η) θ = setProd μ (setProd η θ) := by
  ext x
  refine le_antisymm ?_ ?_
  · refine setProd_le fun u w huw ↦ ?_
    rw [setProd_def, inf_comm, inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨⟨y, z⟩, hyz, rfl⟩
    have hxyz : y * (z * w) = x := by rw [← mul_assoc, hyz, huw]
    calc
      θ w ⊓ (μ y ⊓ η z) = μ y ⊓ (η z ⊓ θ w) := by
        rw [inf_comm (θ w), inf_assoc]
      _ ≤ μ y ⊓ setProd η θ (z * w) := inf_le_inf_left _ (le_setProd rfl)
      _ ≤ setProd μ (setProd η θ) x := le_setProd hxyz
  · refine setProd_le fun y v hyv ↦ ?_
    rw [setProd_def, inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨⟨z, w⟩, hzw, rfl⟩
    have hxyz : (y * z) * w = x := by rw [mul_assoc, hzw, hyv]
    calc
      μ y ⊓ (η z ⊓ θ w) = (μ y ⊓ η z) ⊓ θ w := (inf_assoc _ _ _).symm
      _ ≤ setProd μ η (y * z) ⊓ θ w := inf_le_inf_right _ (le_setProd rfl)
      _ ≤ setProd (setProd μ η) θ x := le_setProd hxyz

end Frame

end LSubset

section IsLSubgroup

variable {G H L : Type*} [Group G] [CompleteLattice L]

/-- An `L`-subset `μ : G → L` is an `L`-subgroup of `G` if `μ x ⊓ μ y ≤ μ (x * y)` and
`μ x⁻¹ = μ x` for all `x, y : G`. -/
def IsLSubgroup (μ : G → L) : Prop :=
  (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x⁻¹ = μ x

/-- Definitional characterization of `IsLSubgroup`. -/
lemma isLSubgroup_def (μ : G → L) :
    IsLSubgroup μ ↔ (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x⁻¹ = μ x :=
  Iff.rfl

/-- Unfolding lemma for `IsLSubgroup`. -/
@[simp, grind =]
lemma isLSubgroup_iff {μ : G → L} :
    IsLSubgroup μ ↔ (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x⁻¹ = μ x :=
  Iff.rfl

/-- Equivalent characterization of `IsLSubgroup` using `μ x ≤ μ x⁻¹`. -/
lemma isLSubgroup_iff_le_inv {μ : G → L} :
    IsLSubgroup μ ↔ (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x ≤ μ x⁻¹ :=
  ⟨fun h ↦ ⟨h.1, fun x ↦ (h.2 x).symm.le⟩,
   fun h ↦ ⟨h.1, fun x ↦ le_antisymm (by simpa using h.2 x⁻¹) (h.2 x)⟩⟩

/-- Every `L`-subgroup attains its maximum at the identity: `μ x ≤ μ 1`. -/
theorem IsLSubgroup.le_one {μ : G → L} (hμ : IsLSubgroup μ) (x : G) : μ x ≤ μ 1 := by
  have h := hμ.1 x x⁻¹
  rw [mul_inv_cancel, hμ.2 x, inf_idem] at h
  exact h

/-- The tip of an `L`-subgroup equals its value at the identity. -/
theorem IsLSubgroup.tip_eq_apply_one {μ : G → L} (hμ : IsLSubgroup μ) :
    LSubset.tip μ = μ 1 :=
  le_antisymm (LSubset.tip_le_iff.mpr hμ.le_one) (LSubset.le_tip μ 1)

/-- Every `L`-subgroup satisfies `μ x ⊓ μ y ≤ μ (x * y⁻¹)`. -/
theorem IsLSubgroup.min_le_mul_inv {μ : G → L} (hμ : IsLSubgroup μ) (x y : G) :
    μ x ⊓ μ y ≤ μ (x * y⁻¹) := by
  simpa [hμ.2 y] using hμ.1 x y⁻¹

/-- Level-cut characterization of `L`-subgroups: `μ : G → L` is an `L`-subgroup iff every
nonempty level set `LSubset.level μ a` is the carrier of a subgroup of `G`. -/
theorem isLSubgroup_iff_forall_nonempty_level {μ : G → L} :
    IsLSubgroup μ ↔
      ∀ a : L, (LSubset.level μ a).Nonempty →
        ∃ K : Subgroup G, (K : Set G) = LSubset.level μ a := by
  constructor
  · intro hμ a ⟨z, hz⟩
    refine ⟨{
      carrier := LSubset.level μ a
      one_mem' := hz.trans (hμ.le_one z)
      mul_mem' := fun hx hy ↦ (le_inf hx hy).trans (hμ.1 _ _)
      inv_mem' := fun hx ↦ by simpa [hμ.2] using hx }, rfl⟩
  · intro h
    rw [isLSubgroup_iff_le_inv]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨K, hK⟩ := h (μ x ⊓ μ y) ⟨x, inf_le_left⟩
      have hxK : x ∈ K := SetLike.mem_coe.mp (hK.symm ▸ inf_le_left)
      have hyK : y ∈ K := SetLike.mem_coe.mp (hK.symm ▸ inf_le_right)
      have hmem : x * y ∈ (K : Set G) := K.mul_mem hxK hyK
      rw [hK] at hmem
      exact hmem
    · obtain ⟨K, hK⟩ := h (μ x) ⟨x, le_rfl⟩
      have hxK : x ∈ K := SetLike.mem_coe.mp (hK.symm ▸ (le_rfl : μ x ≤ μ x))
      have hmem : x⁻¹ ∈ (K : Set G) := K.inv_mem hxK
      rw [hK] at hmem
      exact hmem

/-- The homomorphic preimage of an `L`-subgroup is an `L`-subgroup. -/
theorem IsLSubgroup.comap [Group H] (f : G →* H) {ν : H → L}
    (hν : IsLSubgroup ν) : IsLSubgroup (LSubset.comap f ν) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LSubset.comap_apply, f.map_mul]
    exact hν.1 (f x) (f y)
  · simp only [LSubset.comap_apply, f.map_inv]
    exact hν.2 (f x)

end IsLSubgroup

section IsLSubgroupFrame

variable {G H L : Type*} [Group G] [Group H] [Order.Frame L]

/-- Over a frame, the homomorphic image of an `L`-subgroup is an `L`-subgroup. -/
theorem IsLSubgroup.map (f : G →* H) {μ : G → L} (hμ : IsLSubgroup μ) :
    IsLSubgroup (LSubset.map f μ) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [LSubset.map_def, LSubset.map_def, iSup₂_inf_eq]
    refine iSup_le fun u ↦ iSup_le fun hu ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup_le fun v ↦ iSup_le fun hv ↦ ?_
    have huv : f (u * v) = x * y := by
      rw [f.map_mul]
      exact congrArg₂ (· * ·) hu hv
    exact (hμ.1 u v).trans (huv ▸ LSubset.le_map_apply f μ (u * v))
  · refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ?_
      have hui : f u⁻¹ = x := by
        rw [f.map_inv]
        exact inv_eq_iff_eq_inv.mpr hu
      rw [← hμ.2 u]
      exact hui ▸ LSubset.le_map_apply f μ u⁻¹
    · refine iSup₂_le fun u hu ↦ ?_
      have hui : f u⁻¹ = x⁻¹ := by
        rw [f.map_inv]
        exact congrArg Inv.inv hu
      rw [← hμ.2 u]
      exact hui ▸ LSubset.le_map_apply f μ u⁻¹

end IsLSubgroupFrame

/-- A bundled `L`-subgroup of `G` with membership grade function `memGrade : G → L`. -/
@[ext]
structure LSubgroup (G : Type*) (L : Type*) [Group G] [CompleteLattice L] where
  /-- The underlying `L`-membership grade function `G → L`. -/
  memGrade : G → L
  /-- Closure under group multiplication: `memGrade x ⊓ memGrade y ≤ memGrade (x * y)`. -/
  min_le_mul' : ∀ x y : G, memGrade x ⊓ memGrade y ≤ memGrade (x * y)
  /-- Invariance under group inversion: `memGrade x⁻¹ = memGrade x`. -/
  apply_inv' : ∀ x : G, memGrade x⁻¹ = memGrade x

namespace LSubgroup

variable {G H L : Type*} [Group G] [CompleteLattice L]

/-- Coercion of an `LSubgroup G L` to its underlying function `G → L`. -/
instance instCoeFun : CoeFun (LSubgroup G L) (fun _ ↦ G → L) where
  coe μ := μ.memGrade

/-- Pointwise evaluation of a constructed `LSubgroup.mk`. -/
@[simp]
lemma coe_mk (f : G → L) (hmul : ∀ x y, f x ⊓ f y ≤ f (x * y)) (hinv : ∀ x, f x⁻¹ = f x)
    (x : G) : (LSubgroup.mk f hmul hinv : LSubgroup G L) x = f x := rfl

/-- The coercion `LSubgroup G L → (G → L)` is injective. -/
lemma coe_injective : Function.Injective (fun μ : LSubgroup G L ↦ (μ : G → L)) :=
  fun _ _ h ↦ LSubgroup.ext h

/-- Pointwise extensionality equivalence for `LSubgroup G L`. -/
lemma coe_ext_iff {μ ν : LSubgroup G L} : μ = ν ↔ ∀ x : G, μ x = ν x :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ LSubgroup.ext (funext h)⟩

/-- Every bundled `LSubgroup` satisfies `IsLSubgroup`. -/
lemma isLSubgroup (μ : LSubgroup G L) : IsLSubgroup μ :=
  ⟨μ.min_le_mul', μ.apply_inv'⟩

/-- Multiplication inequality for `LSubgroup`. -/
lemma min_le_mul (μ : LSubgroup G L) (x y : G) : μ x ⊓ μ y ≤ μ (x * y) :=
  μ.min_le_mul' x y

/-- Inversion equality for `LSubgroup`. -/
@[simp, grind =]
lemma apply_inv (μ : LSubgroup G L) (x : G) : μ x⁻¹ = μ x :=
  μ.apply_inv' x

/-- Identity bound `μ x ≤ μ 1` for `LSubgroup`. -/
lemma apply_le_one (μ : LSubgroup G L) (x : G) : μ x ≤ μ 1 :=
  μ.isLSubgroup.le_one x

/-- The tip of an `LSubgroup` equals `μ 1`. -/
lemma tip_eq_apply_one (μ : LSubgroup G L) : LSubset.tip μ = μ 1 :=
  μ.isLSubgroup.tip_eq_apply_one

/-- Quotient inequality `μ x ⊓ μ y ≤ μ (x * y⁻¹)` for `LSubgroup`. -/
lemma min_le_mul_inv (μ : LSubgroup G L) (x y : G) : μ x ⊓ μ y ≤ μ (x * y⁻¹) :=
  μ.isLSubgroup.min_le_mul_inv x y

/-- Bundle an `L`-subset satisfying `IsLSubgroup` into an `LSubgroup`. -/
def ofIsLSubgroup {μ : G → L} (hμ : IsLSubgroup μ) : LSubgroup G L :=
  ⟨μ, hμ.1, hμ.2⟩

/-- Pointwise evaluation of `LSubgroup.ofIsLSubgroup`. -/
@[simp]
lemma coe_ofIsLSubgroup {μ : G → L} (hμ : IsLSubgroup μ) (x : G) :
    ofIsLSubgroup hμ x = μ x := rfl

/-- Pointwise partial order on `LSubgroup G L`. -/
instance instPartialOrder : PartialOrder (LSubgroup G L) where
  le μ ν := ∀ x : G, μ x ≤ ν x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := LSubgroup.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))

/-- Pointwise order characterization on `LSubgroup G L`. -/
@[simp, grind =]
lemma le_iff {μ ν : LSubgroup G L} : μ ≤ ν ↔ ∀ x : G, μ x ≤ ν x :=
  Iff.rfl

/-- The constant `L`-subgroup with value `a : L` at every element of `G`. -/
def const (a : L) : LSubgroup G L where
  memGrade _ := a
  min_le_mul' _ _ := inf_le_left
  apply_inv' _ := rfl

/-- Pointwise evaluation of `LSubgroup.const`. -/
@[simp, grind =]
lemma const_apply (a : L) (x : G) : const (G := G) a x = a := rfl

/-- Top element of `LSubgroup G L`. -/
instance instTop : Top (LSubgroup G L) :=
  ⟨const ⊤⟩

/-- Evaluation of `(⊤ : LSubgroup G L)`. -/
@[simp]
lemma top_apply (x : G) : (⊤ : LSubgroup G L) x = ⊤ := rfl

/-- Bottom element of `LSubgroup G L`. -/
instance instBot : Bot (LSubgroup G L) :=
  ⟨const ⊥⟩

/-- Evaluation of `(⊥ : LSubgroup G L)`. -/
@[simp]
lemma bot_apply (x : G) : (⊥ : LSubgroup G L) x = ⊥ := rfl

/-- Binary meet on `LSubgroup G L` is pointwise meet. -/
instance instMin : Min (LSubgroup G L) where
  min μ ν :=
    { memGrade x := μ x ⊓ ν x
      min_le_mul' x y :=
        (inf_le_inf (μ.min_le_mul x y) (ν.min_le_mul x y)).trans' <|
          le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)
      apply_inv' x := by simp }

/-- Evaluation of `μ ⊓ ν` on `LSubgroup G L`. -/
@[simp, grind =]
lemma inf_apply (μ ν : LSubgroup G L) (x : G) : (μ ⊓ ν) x = μ x ⊓ ν x := rfl

/-- Arbitrary infimum on `LSubgroup G L` is pointwise infimum. -/
instance instInfSet : InfSet (LSubgroup G L) where
  sInf S :=
    { memGrade x := ⨅ μ ∈ S, μ x
      min_le_mul' x y := le_iInf₂ fun μ hμ ↦
        (inf_le_inf (iInf₂_le μ hμ) (iInf₂_le μ hμ)).trans (μ.min_le_mul x y)
      apply_inv' x := by simp_rw [apply_inv] }

/-- Evaluation of `sInf S` on `LSubgroup G L`. -/
@[simp, grind =]
lemma sInf_apply (S : Set (LSubgroup G L)) (x : G) : (sInf S) x = ⨅ μ ∈ S, μ x := rfl

/-- `LSubgroup G L` forms a complete lattice. -/
instance instCompleteLattice : CompleteLattice (LSubgroup G L) :=
  { completeLatticeOfInf (LSubgroup G L) fun _ ↦
      ⟨fun _ hμ _ ↦ iInf₂_le _ hμ, fun _ hν _ ↦ le_iInf₂ fun _ hμ ↦ hν hμ _⟩ with
    bot := ⊥
    bot_le _ _ := bot_le
    top := ⊤
    le_top _ _ := le_top
    inf := (· ⊓ ·)
    inf_le_left _ _ _ := inf_le_left
    inf_le_right _ _ _ := inf_le_right
    le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x) }

/-- Evaluation of indexed infimum `⨅ i, f i` on `LSubgroup G L`. -/
@[simp, grind =]
lemma iInf_apply {ι : Sort*} (f : ι → LSubgroup G L) (x : G) :
    (⨅ i, f i) x = ⨅ i, f i x := by
  rw [iInf, sInf_apply, iInf_range]

/-- The `L`-subgroup generated by an `L`-subset `η : G → L`. -/
def gen (η : G → L) : LSubgroup G L :=
  sInf {ν : LSubgroup G L | η ≤ ν}

/-- Definitional formula for `LSubgroup.gen`. -/
lemma gen_def (η : G → L) : gen η = sInf {ν : LSubgroup G L | η ≤ ν} := rfl

/-- Every `L`-subset lies below its generated `L`-subgroup. -/
lemma le_gen (η : G → L) : η ≤ gen η := by
  intro x
  rw [gen_def, sInf_apply]
  exact le_iInf₂ fun ν hν ↦ hν x

/-- Minimality of `LSubgroup.gen η`: any `L`-subgroup above `η` lies above `gen η`. -/
lemma gen_le {η : G → L} {ν : LSubgroup G L} (h : η ≤ ν) : gen η ≤ ν :=
  sInf_le h

/-- Galois insertion equivalence `gen η ≤ ν ↔ η ≤ ν`. -/
lemma gen_le_iff {η : G → L} {ν : LSubgroup G L} : gen η ≤ ν ↔ η ≤ ν :=
  ⟨fun h x ↦ (le_gen η x).trans (h x), gen_le⟩

/-- Monotonicity of `LSubgroup.gen`. -/
@[gcongr]
lemma gen_mono {η₁ η₂ : G → L} (h : η₁ ≤ η₂) : gen η₁ ≤ gen η₂ :=
  gen_le (h.trans (le_gen η₂))

/-- Generation is idempotent on `L`-subsets satisfying `IsLSubgroup`. -/
lemma gen_of_isLSubgroup {η : G → L} (hη : IsLSubgroup η) :
    gen η = ofIsLSubgroup hη :=
  le_antisymm (gen_le fun _ ↦ le_rfl) (le_gen η)

/-- Generating from a bundled `LSubgroup` returns itself. -/
@[simp]
lemma gen_coe (μ : LSubgroup G L) : gen (μ : G → L) = μ :=
  le_antisymm (gen_le fun _ ↦ le_rfl) (le_gen (μ : G → L))

/-- Binary join in `LSubgroup G L` equals the `L`-subgroup generated by the pointwise join. -/
lemma gen_sup_eq (μ ν : LSubgroup G L) : μ ⊔ ν = gen ((μ : G → L) ⊔ ν) := by
  refine le_antisymm ?_ ?_
  · refine sup_le (fun x ↦ ?_) (fun x ↦ ?_)
    · exact le_sup_left.trans (le_gen ((μ : G → L) ⊔ ν) x)
    · exact le_sup_right.trans (le_gen ((μ : G → L) ⊔ ν) x)
  · exact gen_le (sup_le (fun x ↦ (le_sup_left : μ ≤ μ ⊔ ν) x)
      (fun x ↦ (le_sup_right : ν ≤ μ ⊔ ν) x))

/-- Level-cut subgroup `{x : G | a ≤ μ x}` for any threshold `a ≤ μ 1`. -/
def levelSubgroup (μ : LSubgroup G L) (a : L) (ha : a ≤ μ 1) : Subgroup G where
  carrier := LSubset.level μ a
  one_mem' := ha
  mul_mem' hx hy := (le_inf hx hy).trans (μ.min_le_mul _ _)
  inv_mem' hx := by simpa [μ.apply_inv] using hx

/-- Membership characterization for `LSubgroup.levelSubgroup`. -/
@[simp, grind =]
lemma mem_levelSubgroup_iff {μ : LSubgroup G L} {a : L} {ha : a ≤ μ 1} {x : G} :
    x ∈ μ.levelSubgroup a ha ↔ a ≤ μ x :=
  Iff.rfl

/-- Underlying set of `LSubgroup.levelSubgroup`. -/
lemma coe_levelSubgroup (μ : LSubgroup G L) (a : L) (ha : a ≤ μ 1) :
    (μ.levelSubgroup a ha : Set G) = LSubset.level μ a := rfl

/-- Characteristic `L`-subgroup `1_K` associated with an ordinary subgroup `K ≤ G`. -/
noncomputable def ofSubgroup (K : Subgroup G) : LSubgroup G L where
  memGrade := LSubset.char (K : Set G)
  min_le_mul' x y := by
    classical
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp [hx, hy, K.mul_mem hx hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  apply_inv' x := by
    classical
    by_cases hx : x ∈ K
    · simp [hx, K.inv_mem hx]
    · have hxi : x⁻¹ ∉ K := fun h ↦ hx (inv_inv x ▸ K.inv_mem h)
      simp [hx, hxi]

/-- Evaluation of `LSubgroup.ofSubgroup`. -/
@[simp]
lemma ofSubgroup_apply (K : Subgroup G) (x : G) :
    (ofSubgroup (L := L) K) x = LSubset.char (K : Set G) x := rfl

/-- Evaluation of `LSubgroup.ofSubgroup K` at `x ∈ K`. -/
lemma ofSubgroup_apply_of_mem {K : Subgroup G} {x : G} (hx : x ∈ K) :
    (ofSubgroup (L := L) K) x = ⊤ :=
  LSubset.char_apply_of_mem hx

/-- Evaluation of `LSubgroup.ofSubgroup K` at `x ∉ K`. -/
lemma ofSubgroup_apply_of_notMem {K : Subgroup G} {x : G} (hx : x ∉ K) :
    (ofSubgroup (L := L) K) x = ⊥ :=
  LSubset.char_apply_of_notMem hx

/-- Monotonicity of `LSubgroup.ofSubgroup`. -/
@[gcongr]
lemma ofSubgroup_mono {H K : Subgroup G} (h : H ≤ K) :
    ofSubgroup (L := L) H ≤ ofSubgroup K :=
  fun x ↦ LSubset.char_mono h x

/-- The trivial `L`-subgroup attached to `η`: takes `η 1` at `1` and `LSubset.tail η` off `1`. -/
noncomputable def trivialSubgroup (η : LSubgroup G L) : LSubgroup G L where
  memGrade x := by classical exact if x = 1 then η 1 else LSubset.tail η
  min_le_mul' x y := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    by_cases hy : y = 1
    · subst hy
      simp
    by_cases hxy : x * y = 1
    · simp only [hx, hy, hxy, ↓reduceIte]
      exact inf_le_left.trans (LSubset.tail_le η 1)
    · simp [hx, hy, hxy]
  apply_inv' x := by
    classical
    by_cases hx : x = 1
    · subst hx
      simp
    · have hxi : x⁻¹ ≠ 1 := by simp [hx]
      simp [hx, hxi]

/-- Evaluation of `trivialSubgroup η` at `1`. -/
@[simp]
lemma trivialSubgroup_one (η : LSubgroup G L) : η.trivialSubgroup 1 = η 1 := by
  classical simp [trivialSubgroup]

/-- Evaluation of `trivialSubgroup η` off `1`. -/
@[simp]
lemma trivialSubgroup_apply_of_ne_one (η : LSubgroup G L) {x : G} (hx : x ≠ 1) :
    η.trivialSubgroup x = LSubset.tail η := by
  classical simp [trivialSubgroup, hx]

/-- Every `L`-subgroup contains its trivial `L`-subgroup. -/
lemma trivialSubgroup_le (η : LSubgroup G L) : η.trivialSubgroup ≤ η := by
  intro x
  classical
  by_cases hx : x = 1
  · subst hx
    simp
  · simp [hx, LSubset.tail_le η x]

/-- The tip of `trivialSubgroup η` equals `η 1`. -/
lemma trivialSubgroup_tip (η : LSubgroup G L) : LSubset.tip η.trivialSubgroup = η 1 := by
  rw [tip_eq_apply_one, trivialSubgroup_one]

/-- The tail of `trivialSubgroup η` equals `LSubset.tail η`. -/
lemma trivialSubgroup_tail (η : LSubgroup G L) :
    LSubset.tail η.trivialSubgroup = LSubset.tail η := by
  refine le_antisymm ?_ (LSubset.le_tail_iff.mpr fun x ↦ ?_)
  · by_cases h : ∃ y : G, y ≠ 1
    · obtain ⟨y, hy⟩ := h
      exact (LSubset.tail_le η.trivialSubgroup y).trans
        (trivialSubgroup_apply_of_ne_one η hy).le
    · push Not at h
      refine LSubset.le_tail_iff.mpr fun x ↦ ?_
      rw [h x, ← trivialSubgroup_one η]
      exact LSubset.tail_le η.trivialSubgroup 1
  · classical
    by_cases hx : x = 1
    · subst hx
      simpa using LSubset.tail_le η 1
    · simp [hx]

/-- An `L`-subgroup `η` of `μ` is proper if `η ≤ μ`, `η` is non-constant, and `η ≠ μ`. -/
def IsProperIn (η μ : LSubgroup G L) : Prop :=
  η ≤ μ ∧ (∃ x y : G, η x ≠ η y) ∧ η ≠ μ

/-- Definitional characterization of `LSubgroup.IsProperIn`. -/
lemma isProperIn_def (η μ : LSubgroup G L) :
    η.IsProperIn μ ↔ η ≤ μ ∧ (∃ x y : G, η x ≠ η y) ∧ η ≠ μ :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsProperIn`. -/
lemma isProperIn_iff {η μ : LSubgroup G L} :
    η.IsProperIn μ ↔ η ≤ μ ∧ (∃ x y : G, η x ≠ η y) ∧ η ≠ μ :=
  Iff.rfl

/-- Characterization of `IsProperIn` via `LSubset.tip η ≠ LSubset.tail η`. -/
lemma isProperIn_iff_tip_ne_tail {η μ : LSubgroup G L} :
    η.IsProperIn μ ↔ η ≤ μ ∧ LSubset.tip η ≠ LSubset.tail η ∧ η ≠ μ := by
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨x, y, hxy⟩ heq
    apply hxy
    have hx : η x = LSubset.tip η :=
      le_antisymm (LSubset.le_tip η x) (heq ▸ LSubset.tail_le η x)
    have hy : η y = LSubset.tip η :=
      le_antisymm (LSubset.le_tip η y) (heq ▸ LSubset.tail_le η y)
    exact hx.trans hy.symm
  · intro hne
    by_contra hcon
    push Not at hcon
    apply hne
    refine le_antisymm ?_ (LSubset.tail_le_tip (η : G → L))
    rw [LSubset.tip_le_iff]
    intro x
    exact LSubset.le_tail_iff.mpr (fun y ↦ (hcon x y).le)

/-- Level-cut characterization of `L`-subgroups contained in `μ`: for `η ≤ μ`, `η` is an
`L`-subgroup iff every nonempty level set `LSubset.level η a` is a subgroup of `μ.levelSubgroup a`.
-/
theorem IsLSubgroupOf_iff_level {μ : LSubgroup G L} {η : G → L} (hημ : η ≤ μ) :
    IsLSubgroup η ↔
      ∀ a : L, (LSubset.level η a).Nonempty →
        ∃ ha : a ≤ μ 1, ∃ K : Subgroup (μ.levelSubgroup a ha),
          Subtype.val '' (K : Set (μ.levelSubgroup a ha)) = LSubset.level η a := by
  constructor
  · intro hη a ⟨z, hz⟩
    have ha1 : a ≤ η 1 := hz.trans (hη.le_one z)
    have ha : a ≤ μ 1 := ha1.trans (hημ 1)
    let K0 : Subgroup G := (ofIsLSubgroup hη).levelSubgroup a ha1
    have hK0 : K0 ≤ μ.levelSubgroup a ha := fun x hx ↦ hx.trans (hημ x)
    refine ⟨ha, K0.subgroupOf (μ.levelSubgroup a ha), ?_⟩
    have hmap := congrArg (fun S : Subgroup G ↦ (S : Set G)) (Subgroup.map_subgroupOf_eq_of_le hK0)
    rw [Subgroup.coe_map, Subgroup.coe_subtype] at hmap
    exact hmap
  · intro h
    rw [isLSubgroup_iff_forall_nonempty_level]
    intro a ha
    obtain ⟨ha1, K, hK⟩ := h a ha
    exact ⟨K.map (μ.levelSubgroup a ha1).subtype, hK⟩

/-- An `L`-subgroup `η` of `μ` is normal in `μ` if `η ≤ μ` and `η x ⊓ μ y ≤ η (y * x * y⁻¹)`
for all `x, y : G`. -/
def IsNormalIn (η μ : LSubgroup G L) : Prop :=
  η ≤ μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹)

/-- Definitional characterization of `LSubgroup.IsNormalIn`. -/
lemma isNormalIn_def (η μ : LSubgroup G L) :
    η.IsNormalIn μ ↔ η ≤ μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹) :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsNormalIn`. -/
@[simp, grind =]
lemma isNormalIn_iff {η μ : LSubgroup G L} :
    η.IsNormalIn μ ↔ η ≤ μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹) :=
  Iff.rfl

/-- Inclusion underlying `η.IsNormalIn μ`. -/
lemma IsNormalIn.le {η μ : LSubgroup G L} (h : η.IsNormalIn μ) : η ≤ μ :=
  h.1

/-- Conjugation inequality underlying `η.IsNormalIn μ`. -/
lemma IsNormalIn.conj_ge {η μ : LSubgroup G L} (h : η.IsNormalIn μ) (x y : G) :
    η x ⊓ μ y ≤ η (y * x * y⁻¹) :=
  h.2 x y

/-- Every `L`-subgroup is normal in itself. -/
lemma IsNormalIn.refl (μ : LSubgroup G L) : μ.IsNormalIn μ := by
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  calc
    μ x ⊓ μ y = (μ y ⊓ μ x) ⊓ μ y := by
      simp only [inf_comm, inf_left_comm, inf_idem]
    _ = (μ y ⊓ μ x) ⊓ μ y⁻¹ := by rw [μ.apply_inv y]
    _ ≤ μ (y * x) ⊓ μ y⁻¹ := inf_le_inf_right _ (μ.min_le_mul y x)
    _ ≤ μ (y * x * y⁻¹) := μ.min_le_mul (y * x) y⁻¹

/-- Normality in `μ` is closed under binary meets. -/
lemma IsNormalIn.inf {η₁ η₂ μ : LSubgroup G L} (h₁ : η₁.IsNormalIn μ) (h₂ : η₂.IsNormalIn μ) :
    (η₁ ⊓ η₂).IsNormalIn μ := by
  refine ⟨inf_le_of_left_le h₁.1, fun x y ↦ ?_⟩
  refine le_inf ?_ ?_
  · exact (inf_le_inf_right _ inf_le_left).trans (h₁.2 x y)
  · exact (inf_le_inf_right _ inf_le_right).trans (h₂.2 x y)

/-- Normality in `μ` is closed under nonempty infima. -/
lemma IsNormalIn.sInf {μ : LSubgroup G L} {S : Set (LSubgroup G L)}
    (hSne : S.Nonempty) (hS : ∀ η ∈ S, η.IsNormalIn μ) : (sInf S).IsNormalIn μ := by
  obtain ⟨η₀, hη₀⟩ := hSne
  refine ⟨(sInf_le hη₀).trans (hS η₀ hη₀).1, fun x y ↦ ?_⟩
  rw [sInf_apply, sInf_apply]
  refine le_iInf₂ fun η hη ↦ ?_
  exact (inf_le_inf_right _ (iInf₂_le η hη)).trans ((hS η hη).2 x y)

/-- Level-cut characterization of normal `L`-subgroups: `η` is normal in `μ` iff `η ≤ μ` and
every nonempty level set of `η` is closed under conjugation by the corresponding level set of `μ`.
-/
theorem isNormalIn_iff_forall_nonempty_level {η μ : LSubgroup G L} :
    η.IsNormalIn μ ↔
      η ≤ μ ∧ ∀ a : L, (LSubset.level η a).Nonempty →
        ∀ x ∈ LSubset.level η a, ∀ y ∈ LSubset.level μ a, y * x * y⁻¹ ∈ LSubset.level η a := by
  constructor
  · intro h
    refine ⟨h.1, fun a _ x hx y hy ↦ ?_⟩
    exact (le_inf hx hy).trans (h.2 x y)
  · rintro ⟨hημ, hlev⟩
    refine ⟨hημ, fun x y ↦ ?_⟩
    exact hlev (η x ⊓ μ y) ⟨x, inf_le_left⟩ x inf_le_left y inf_le_right

/-- Every level subgroup of `η` is normal in the corresponding level subgroup of `μ` when
`η.IsNormalIn μ`. -/
lemma IsNormalIn.levelSubgroup_normal {η μ : LSubgroup G L} (h : η.IsNormalIn μ)
    (a : L) (ha : a ≤ η 1) :
    ((η.levelSubgroup a ha).subgroupOf (μ.levelSubgroup a (ha.trans (h.1 1)))).Normal where
  conj_mem := by
    rintro ⟨x, hxμ⟩ hx ⟨y, hyμ⟩
    exact (le_inf hx hyμ).trans (h.2 x y)

/-- Bundled level-subgroup normality characterization of `η.IsNormalIn μ` for `η ≤ μ`. -/
theorem isNormalIn_iff_forall_levelSubgroup_normal {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η.IsNormalIn μ ↔
      ∀ (a : L) (ha : a ≤ η 1),
        ((η.levelSubgroup a ha).subgroupOf (μ.levelSubgroup a (ha.trans (hημ 1)))).Normal := by
  refine ⟨fun h a ha ↦ h.levelSubgroup_normal a ha, fun hnorm ↦ ⟨hημ, fun x y ↦ ?_⟩⟩
  have ha : η x ⊓ μ y ≤ η 1 := inf_le_left.trans (η.apply_le_one x)
  have hxμ : x ∈ μ.levelSubgroup (η x ⊓ μ y) (ha.trans (hημ 1)) :=
    inf_le_left.trans (hημ x)
  have hxη : ⟨x, hxμ⟩ ∈ (η.levelSubgroup (η x ⊓ μ y) ha).subgroupOf
      (μ.levelSubgroup (η x ⊓ μ y) (ha.trans (hημ 1))) :=
    inf_le_left
  have hyμ : y ∈ μ.levelSubgroup (η x ⊓ μ y) (ha.trans (hημ 1)) := inf_le_right
  exact (hnorm (η x ⊓ μ y) ha).conj_mem ⟨x, hxμ⟩ hxη ⟨y, hyμ⟩

/-- Characteristic `L`-subgroups of a normal subgroup `K ⊴ G` are normal in `⊤`. -/
lemma ofSubgroup_isNormalIn (K : Subgroup G) [hK : K.Normal] :
    (ofSubgroup (L := L) K).IsNormalIn ⊤ := by
  refine ⟨le_top, fun x y ↦ ?_⟩
  classical
  by_cases hx : x ∈ K
  · simp [hx, hK.conj_mem x hx y]
  · simp [hx]

/-- Homomorphic preimage of an `L`-subgroup along `f : G →* H`. -/
def comap [Group H] (f : G →* H) (ν : LSubgroup H L) : LSubgroup G L :=
  ofIsLSubgroup (ν.isLSubgroup.comap f)

/-- Pointwise evaluation of `LSubgroup.comap`. -/
@[simp, grind =]
lemma comap_apply [Group H] (f : G →* H) (ν : LSubgroup H L) (x : G) :
    (ν.comap f) x = ν (f x) := rfl

/-- Monotonicity of `LSubgroup.comap`. -/
@[gcongr]
lemma comap_mono [Group H] {f : G →* H} {ν₁ ν₂ : LSubgroup H L} (h : ν₁ ≤ ν₂) :
    ν₁.comap f ≤ ν₂.comap f :=
  fun x ↦ h (f x)

end LSubgroup

namespace LSubgroup

section Frame

variable {G H L : Type*} [Group G] [Order.Frame L]

/-- Homomorphic image of an `L`-subgroup along `f : G →* H` over a frame `L`. -/
def map [Group H] (f : G →* H) (μ : LSubgroup G L) : LSubgroup H L :=
  ofIsLSubgroup (μ.isLSubgroup.map f)

/-- Pointwise evaluation of `LSubgroup.map`. -/
@[simp, grind =]
lemma map_apply [Group H] (f : G →* H) (μ : LSubgroup G L) (y : H) :
    (μ.map f) y = LSubset.map f μ y := rfl

/-- Monotonicity of `LSubgroup.map`. -/
@[gcongr]
lemma map_mono [Group H] {f : G →* H} {μ₁ μ₂ : LSubgroup G L} (h : μ₁ ≤ μ₂) :
    μ₁.map f ≤ μ₂.map f :=
  LSubset.map_mono h

/-- Adjunction between `LSubgroup.map` and `LSubgroup.comap`. -/
lemma map_le_iff_le_comap [Group H] {f : G →* H} {μ : LSubgroup G L}
    {ν : LSubgroup H L} : μ.map f ≤ ν ↔ μ ≤ ν.comap f :=
  LSubset.map_le_iff

/-- The image of `μ` under a group homomorphism preserves the identity grade. -/
lemma map_one_eq_apply_one [Group H] (f : G →* H) (μ : LSubgroup G L) :
    (μ.map f) 1 = μ 1 := by
  refine le_antisymm ?_ ?_
  · rw [map_apply, LSubset.map_def]
    exact iSup₂_le fun x _ ↦ μ.apply_le_one x
  · rw [map_apply]
    simpa [f.map_one] using LSubset.le_map_apply f μ 1

/-- Explicit level-cut formula for the `L`-subgroup generated by `η : G → L` over a frame. -/
theorem gen_form (η : G → L) (x : G) :
    (gen η) x =
      ⨆ a ≤ LSubset.tip η, ⨆ (_ : x ∈ Subgroup.closure (LSubset.level η a)), a := by
  let ηhat : G → L :=
    fun z ↦ ⨆ a ≤ LSubset.tip η, ⨆ (_ : z ∈ Subgroup.closure (LSubset.level η a)), a
  have hηhat : IsLSubgroup ηhat := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [ηhat]
      rw [iSup_inf_eq]
      refine iSup_le fun a ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun ha ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hu ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun b ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hb ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hv ↦ ?_
      have hab : a ⊓ b ≤ LSubset.tip η := inf_le_left.trans ha
      have hu' : u ∈ Subgroup.closure (LSubset.level η (a ⊓ b)) :=
        Subgroup.closure_mono (LSubset.level_antitone η inf_le_left) hu
      have hv' : v ∈ Subgroup.closure (LSubset.level η (a ⊓ b)) :=
        Subgroup.closure_mono (LSubset.level_antitone η inf_le_right) hv
      have huv : u * v ∈ Subgroup.closure (LSubset.level η (a ⊓ b)) :=
        Subgroup.mul_mem _ hu' hv'
      exact le_iSup_of_le (a ⊓ b) (le_iSup_of_le hab (le_iSup_of_le huv le_rfl))
    · dsimp only [ηhat]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun hu ↦ ?_
        have hu' : u ∈ Subgroup.closure (LSubset.level η a) := (Subgroup.inv_mem_iff _).mp hu
        exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le hu' le_rfl))
      · refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun hu ↦ ?_
        have hu' : u⁻¹ ∈ Subgroup.closure (LSubset.level η a) :=
          (Subgroup.closure (LSubset.level η a)).inv_mem hu
        exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le hu' le_rfl))
  let θ : LSubgroup G L := ofIsLSubgroup hηhat
  have hgen_le : gen η ≤ θ := by
    refine gen_le fun z ↦ ?_
    have hz_tip : η z ≤ LSubset.tip η := LSubset.le_tip η z
    have hz_mem : z ∈ Subgroup.closure (LSubset.level η (η z)) :=
      Subgroup.subset_closure le_rfl
    exact le_iSup_of_le (η z) (le_iSup_of_le hz_tip (le_iSup_of_le hz_mem le_rfl))
  have htip_one : LSubset.tip η ≤ (gen η) 1 :=
    LSubset.tip_le_iff.mpr fun z ↦ (le_gen η z).trans ((gen η).apply_le_one z)
  have hle_gen : θ ≤ gen η := by
    intro z
    refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun hz ↦ ?_
    have ha1 : a ≤ (gen η) 1 := ha.trans htip_one
    have hsub : LSubset.level η a ⊆ ((gen η).levelSubgroup a ha1 : Set G) :=
      fun w hw ↦ hw.trans (le_gen η w)
    exact ((Subgroup.closure_le ((gen η).levelSubgroup a ha1)).mpr hsub) hz
  have heq : gen η = θ := le_antisymm hgen_le hle_gen
  exact congrArg (fun μ : LSubgroup G L ↦ μ x) heq

private lemma exists_list_mem_closure {S : Set G} {x : G} (hx : x ∈ Subgroup.closure S) :
    ∃ l : List G, (∀ z ∈ l, z ∈ S) ∧ x ∈ Subgroup.closure {z : G | z ∈ l} := by
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact ⟨[y], by simp [hy], Subgroup.subset_closure (by simp)⟩
  | one => exact ⟨[], by simp, Subgroup.one_mem _⟩
  | mul u v _ _ hu hv =>
    obtain ⟨l₁, hl₁, hu₁⟩ := hu
    obtain ⟨l₂, hl₂, hv₂⟩ := hv
    refine ⟨l₁ ++ l₂, fun z hz ↦ (List.mem_append.mp hz).elim (hl₁ z) (hl₂ z), ?_⟩
    exact (Subgroup.closure {z : G | z ∈ l₁ ++ l₂}).mul_mem
      (Subgroup.closure_mono (fun z hz ↦ List.mem_append_left _ hz) hu₁)
      (Subgroup.closure_mono (fun z hz ↦ List.mem_append_right _ hz) hv₂)
  | inv u _ hu =>
    obtain ⟨l, hl, hu'⟩ := hu
    exact ⟨l, hl, (Subgroup.closure {z : G | z ∈ l}).inv_mem hu'⟩

private lemma exists_min_of_list_ne_nil {X L : Type*} [CompleteLattice L] (η : X → L)
    (htot : ∀ u v : X, η u ≤ η v ∨ η v ≤ η u) :
    ∀ l : List X, l ≠ [] → ∃ z₀ ∈ l, ∀ z ∈ l, η z₀ ≤ η z
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun z hz ↦ (List.mem_singleton.mp hz) ▸ le_rfl⟩
  | a :: b :: t, _ => by
    obtain ⟨z₀, hz₀, hmin⟩ := exists_min_of_list_ne_nil η htot (b :: t) (List.cons_ne_nil _ _)
    rcases htot a z₀ with ha | hz
    · refine ⟨a, by simp, fun z hzmem ↦ ?_⟩
      rcases List.mem_cons.mp hzmem with rfl | hzmem
      · exact le_rfl
      · exact ha.trans (hmin z hzmem)
    · refine ⟨z₀, List.mem_cons_of_mem a hz₀, fun z hzmem ↦ ?_⟩
      rcases List.mem_cons.mp hzmem with rfl | hzmem
      · exact hz
      · exact hmin z hzmem

/-- When `η : G → L` satisfies the sup-property over a frame `L`, level subsets of `gen η`
commute with subgroup closure for every threshold `b ≤ LSubset.tip η`. -/
theorem gen_sup {η : G → L} (hsup : LSubset.HasSupProperty η)
    (b : L) (hb : b ≤ LSubset.tip η) :
    LSubset.level (gen η) b = (Subgroup.closure (LSubset.level η b) : Set G) := by
  ext x
  rw [LSubset.mem_level_iff, SetLike.mem_coe]
  constructor
  · intro hbx
    by_cases hx1 : x = 1
    · subst hx1
      exact Subgroup.one_mem _
    · let A : Set G := {y : G | x ∈ Subgroup.closure (LSubset.level η (η y))}
      have hAne : A.Nonempty := ⟨x, Subgroup.subset_closure le_rfl⟩
      obtain ⟨y₀, hy₀, hmax⟩ := (LSubset.hasSupProperty_iff.mp hsup) A hAne
      have hgen_le : (gen η) x ≤ η y₀ := by
        rw [gen_form]
        refine iSup_le fun a ↦ iSup_le fun _ ↦ iSup_le fun hx ↦ ?_
        obtain ⟨l, hlS, hxl⟩ := exists_list_mem_closure hx
        have hl_ne : l ≠ [] := by
          intro hnil
          subst hnil
          have hbot : ({z : G | z ∈ ([] : List G)} : Set G) = ∅ := by ext; simp
          rw [hbot, Subgroup.closure_empty, Subgroup.mem_bot] at hxl
          exact hx1 hxl
        obtain ⟨z₀, hz₀l, hmin⟩ := exists_min_of_list_ne_nil η hsup.le_total l hl_ne
        have ha_z₀ : a ≤ η z₀ := hlS z₀ hz₀l
        have hl_sub : {z : G | z ∈ l} ⊆ LSubset.level η (η z₀) :=
          fun z hz ↦ hmin z hz
        have hz₀_mem : z₀ ∈ A := (Subgroup.closure_mono hl_sub) hxl
        exact ha_z₀.trans (hmax z₀ hz₀_mem)
      have hby₀ : b ≤ η y₀ := hbx.trans hgen_le
      exact (Subgroup.closure_mono (LSubset.level_antitone η hby₀)) hy₀
  · intro hx
    rw [gen_form]
    exact le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le hx le_rfl))

end Frame

end LSubgroup
