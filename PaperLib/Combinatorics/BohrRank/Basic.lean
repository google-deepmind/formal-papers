module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Discrete

/-!
# Bohr Sets of Bounded Rank and Radius in Topological Abelian Groups

For a topological additive abelian group `G`, a finite set `Λ` of continuous characters
`PontryaginDual (Multiplicative G)` (`Multiplicative G →ₜ* Circle`), and a positive radius `η > 0`,
the **Bohr set** `TopologicalAddGroup.bohrSet Λ η` is
`{x : G | ∀ γ ∈ Λ, ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η}`. A set `B ⊆ G` is a
**Bohr-`(k, η)` set** (`TopologicalAddGroup.IsBohrSetOfRank k η B`) if `0 < η` and `B = bohrSet Λ η`
for some finite character set `Λ` with `Λ.card ≤ k` (equivalently, cut out by a `Fin k`-indexed
family of continuous characters).

This module develops the foundational algebra, topology, functorial preimage stability, and
quantitative pigeonhole covering bounds for `bohrSet` and `IsBohrSetOfRank` across arbitrary
topological (including discrete and compact) additive abelian groups.

## Main declarations

- `TopologicalAddGroup.bohrSet`, `TopologicalAddGroup.bohrSet_def`,
  `TopologicalAddGroup.mem_bohrSet`, `TopologicalAddGroup.zero_mem_bohrSet`,
  `TopologicalAddGroup.isOpen_bohrSet`, `TopologicalAddGroup.neg_bohrSet`,
  `TopologicalAddGroup.bohrSet_add_bohrSet_subset`, `TopologicalAddGroup.bohrSet_fourfold_subset`:
  character-cut Bohr sets, symmetry, openness, and iterated sum/difference inclusions.
- `TopologicalAddGroup.compChar`, `TopologicalAddGroup.preimage_bohrSet`:
  continuous character pullback and exact preimage formula along continuous homomorphisms.
- `TopologicalAddGroup.IsBohrSetOfRank`, `TopologicalAddGroup.IsBohrSet`,
  `TopologicalAddGroup.ContainsBohrSetOfRank`, `TopologicalAddGroup.ContainsBohrSet`,
  `TopologicalAddGroup.isBohrSetOfRank_iff_exists_fin`,
  `TopologicalAddGroup.containsBohrSetOfRank_iff_exists_card_eq`:
  ranked and unranked Bohr-set predicates, `Fin k`-tuple characterization, and exact-cardinality
  characterization when `k ≤ ENat.card (PontryaginDual (Multiplicative G))`.
- `TopologicalAddGroup.IsBohrSetOfRank.preimage`,
  `TopologicalAddGroup.IsBohrSetOfRank.preimage_discrete`,
  `TopologicalAddGroup.IsBohrSetOfRank.addEquiv_image`:
  preimage stability under continuous (and discrete) homomorphisms and transport across topological
  group isomorphisms.
- `TopologicalAddGroup.bohrCoverBound`,
  `TopologicalAddGroup.exists_finset_translates_cover_bohrSet`,
  `TopologicalAddGroup.IsBohrSetOfRank.exists_finset_translates_cover`:
  quantitative pigeonhole covering of `G` by finitely many translates of any Bohr-`(k, η)` set.
- `TopologicalAddGroup.isBohrSetOfRank_singleton_zero_zmodTwo`,
  `TopologicalAddGroup.not_isBohrSet_empty`,
  `TopologicalAddGroup.not_containsBohrSet_singleton_one_int`:
  concrete positive and negative witnesses.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Pointwise Topology

namespace TopologicalAddGroup

section Basic

variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup H] [TopologicalSpace H]

/-- The **Bohr set** `B(Λ; η)` cut out in a topological additive abelian group `G` by a finite set
`Λ` of continuous characters `PontryaginDual (Multiplicative G)` and a radius `η : ℝ`:
`{x : G | ∀ γ ∈ Λ, ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η}`. -/
def bohrSet (Λ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) : Set G :=
  {x : G | ∀ γ ∈ Λ, ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η}

/-- Definitional expansion of `TopologicalAddGroup.bohrSet`. -/
theorem bohrSet_def (Λ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) :
    bohrSet Λ η = {x : G | ∀ γ ∈ Λ, ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η} :=
  rfl

/-- Membership in `TopologicalAddGroup.bohrSet`. -/
@[simp, grind =]
theorem mem_bohrSet {Λ : Finset (PontryaginDual (Multiplicative G))} {η : ℝ} {x : G} :
    x ∈ bohrSet Λ η ↔ ∀ γ ∈ Λ, ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η :=
  Iff.rfl

/-- With an empty character set, `bohrSet ∅ η` is the whole group `Set.univ`. -/
@[simp]
theorem bohrSet_empty (η : ℝ) :
    bohrSet (∅ : Finset (PontryaginDual (Multiplicative G))) η = Set.univ := by
  ext x
  simp

/-- Every Bohr set of positive radius contains `0`. -/
theorem zero_mem_bohrSet (Λ : Finset (PontryaginDual (Multiplicative G))) {η : ℝ} (hη : 0 < η) :
    (0 : G) ∈ bohrSet Λ η := by
  intro γ _
  simpa using hη

/-- Every Bohr set is open in `G`. -/
theorem isOpen_bohrSet (Λ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) :
    IsOpen (bohrSet Λ η) := by
  have heq : bohrSet Λ η =
      ⋂ γ ∈ Λ, {x : G | ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η} := by
    ext x
    simp
  rw [heq]
  refine Λ.finite_toSet.isOpen_biInter fun γ _ ↦ ?_
  exact isOpen_lt
    ((continuous_subtypeVal.comp (γ.continuous.comp continuous_ofAdd)).sub continuous_const).norm
    continuous_const

/-- Bohr sets are monotonic in the radius `η`. -/
theorem bohrSet_mono_radius (Λ : Finset (PontryaginDual (Multiplicative G))) {η₁ η₂ : ℝ}
    (hη : η₁ ≤ η₂) : bohrSet Λ η₁ ⊆ bohrSet Λ η₂ :=
  fun _ hx γ hγ ↦ lt_of_lt_of_le (hx γ hγ) hη

/-- Bohr sets are antitonic in the character set `Λ`. -/
theorem bohrSet_anti_chars {Λ₁ Λ₂ : Finset (PontryaginDual (Multiplicative G))}
    (hΛ : Λ₁ ⊆ Λ₂) (η : ℝ) : bohrSet Λ₂ η ⊆ bohrSet Λ₁ η :=
  fun _ hx γ hγ ↦ hx γ (hΛ hγ)

/-- Binary union of character sets corresponds to intersection of Bohr sets. -/
theorem bohrSet_union [DecidableEq (PontryaginDual (Multiplicative G))]
    (Λ₁ Λ₂ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) :
    bohrSet (Λ₁ ∪ Λ₂) η = bohrSet Λ₁ η ∩ bohrSet Λ₂ η := by
  ext x
  simp only [mem_bohrSet, Finset.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun γ hγ ↦ h γ (.inl hγ), fun γ hγ ↦ h γ (.inr hγ)⟩,
    fun ⟨h₁, h₂⟩ γ hγ ↦ hγ.elim (h₁ γ) (h₂ γ)⟩

private lemma norm_char_neg_sub_one (γ : PontryaginDual (Multiplicative G)) (x : G) :
    ‖(γ (Multiplicative.ofAdd (-x)) : ℂ) - 1‖ = ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ := by
  rw [ofAdd_neg, map_inv]
  set z : Circle := γ (Multiplicative.ofAdd x)
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  calc ‖((z⁻¹ : Circle) : ℂ) - 1‖
      = ‖(z : ℂ)‖ * ‖((z⁻¹ : Circle) : ℂ) - 1‖ := by rw [hz, one_mul]
    _ = ‖(z : ℂ) * (((z⁻¹ : Circle) : ℂ) - 1)‖ := (norm_mul _ _).symm
    _ = ‖1 - (z : ℂ)‖ := by
        congr 1
        rw [mul_sub, mul_one, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    _ = ‖(z : ℂ) - 1‖ := norm_sub_rev 1 (z : ℂ)

private lemma norm_char_sub_sub_one (γ : PontryaginDual (Multiplicative G)) (x y : G) :
    ‖(γ (Multiplicative.ofAdd (x - y)) : ℂ) - 1‖ =
      ‖(γ (Multiplicative.ofAdd x) : ℂ) - (γ (Multiplicative.ofAdd y) : ℂ)‖ := by
  have hxy : Multiplicative.ofAdd (x - y) =
      Multiplicative.ofAdd x * (Multiplicative.ofAdd y)⁻¹ := by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg]
  rw [hxy, map_mul, map_inv, Circle.coe_mul]
  set zx : Circle := γ (Multiplicative.ofAdd x)
  set zy : Circle := γ (Multiplicative.ofAdd y)
  have hzy : ‖(zy : ℂ)‖ = 1 := Circle.norm_coe zy
  calc ‖(zx : ℂ) * ((zy⁻¹ : Circle) : ℂ) - 1‖
      = ‖(zy : ℂ)‖ * ‖(zx : ℂ) * ((zy⁻¹ : Circle) : ℂ) - 1‖ := by rw [hzy, one_mul]
    _ = ‖(zy : ℂ) * ((zx : ℂ) * ((zy⁻¹ : Circle) : ℂ) - 1)‖ := (norm_mul _ _).symm
    _ = ‖(zx : ℂ) - (zy : ℂ)‖ := by
        congr 1
        have hyinv : (zy : ℂ) * ((zy⁻¹ : Circle) : ℂ) = 1 := by
          rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
        calc (zy : ℂ) * ((zx : ℂ) * ((zy⁻¹ : Circle) : ℂ) - 1)
            = (zx : ℂ) * ((zy : ℂ) * ((zy⁻¹ : Circle) : ℂ)) - (zy : ℂ) := by ring
          _ = (zx : ℂ) - (zy : ℂ) := by rw [hyinv, mul_one]

private lemma norm_char_add_sub_one_le (γ : PontryaginDual (Multiplicative G)) (x y : G) :
    ‖(γ (Multiplicative.ofAdd (x + y)) : ℂ) - 1‖ ≤
      ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ + ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖ := by
  rw [ofAdd_add, map_mul, Circle.coe_mul]
  set u : ℂ := (γ (Multiplicative.ofAdd x) : ℂ)
  set v : ℂ := (γ (Multiplicative.ofAdd y) : ℂ)
  have hu : ‖u‖ = 1 := Circle.norm_coe _
  calc ‖u * v - 1‖
      = ‖u * (v - 1) + (u - 1)‖ := by ring_nf
    _ ≤ ‖u * (v - 1)‖ + ‖u - 1‖ := norm_add_le _ _
    _ = ‖u - 1‖ + ‖v - 1‖ := by rw [norm_mul, hu, one_mul, add_comm]

/-- Negation invariance of `bohrSet` at the element level. -/
theorem neg_mem_bohrSet {Λ : Finset (PontryaginDual (Multiplicative G))} {η : ℝ} {x : G} :
    -x ∈ bohrSet Λ η ↔ x ∈ bohrSet Λ η := by
  rw [mem_bohrSet, mem_bohrSet]
  refine forall₂_congr fun γ _ ↦ ?_
  rw [norm_char_neg_sub_one]

/-- Every Bohr set is symmetric (`-bohrSet Λ η = bohrSet Λ η`). -/
@[simp]
theorem neg_bohrSet (Λ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) :
    -bohrSet Λ η = bohrSet Λ η := by
  ext x
  rw [Set.mem_neg, neg_mem_bohrSet]

/-- Sumset inclusion `B(Λ; η₁) + B(Λ; η₂) ⊆ B(Λ; η₁ + η₂)`. -/
theorem bohrSet_add_bohrSet_subset (Λ : Finset (PontryaginDual (Multiplicative G)))
    (η₁ η₂ : ℝ) : bohrSet Λ η₁ + bohrSet Λ η₂ ⊆ bohrSet Λ (η₁ + η₂) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ γ hγ
  exact lt_of_le_of_lt (norm_char_add_sub_one_le γ x y) (add_lt_add (hx γ hγ) (hy γ hγ))

/-- Difference-set inclusion `B(Λ; η₁) - B(Λ; η₂) ⊆ B(Λ; η₁ + η₂)`. -/
theorem bohrSet_sub_bohrSet_subset (Λ : Finset (PontryaginDual (Multiplicative G)))
    (η₁ η₂ : ℝ) : bohrSet Λ η₁ - bohrSet Λ η₂ ⊆ bohrSet Λ (η₁ + η₂) := by
  rw [sub_eq_add_neg, neg_bohrSet]
  exact bohrSet_add_bohrSet_subset Λ η₁ η₂

/-- Fourfold sum-difference inclusion
`B(Λ; η / 4) - B(Λ; η / 4) + B(Λ; η / 4) - B(Λ; η / 4) ⊆ B(Λ; η)`. -/
theorem bohrSet_fourfold_subset (Λ : Finset (PontryaginDual (Multiplicative G))) (η : ℝ) :
    bohrSet Λ (η / 4) - bohrSet Λ (η / 4) + bohrSet Λ (η / 4) - bohrSet Λ (η / 4) ⊆
      bohrSet Λ η := by
  have h1 : bohrSet Λ (η / 4) - bohrSet Λ (η / 4) ⊆ bohrSet Λ (η / 4 + η / 4) :=
    bohrSet_sub_bohrSet_subset Λ (η / 4) (η / 4)
  have h2 : bohrSet Λ (η / 4) - bohrSet Λ (η / 4) + bohrSet Λ (η / 4) ⊆
      bohrSet Λ (η / 4 + η / 4 + η / 4) :=
    (Set.add_subset_add_right h1).trans (bohrSet_add_bohrSet_subset Λ _ _)
  have h3 : bohrSet Λ (η / 4) - bohrSet Λ (η / 4) + bohrSet Λ (η / 4) - bohrSet Λ (η / 4) ⊆
      bohrSet Λ (η / 4 + η / 4 + η / 4 + η / 4) :=
    (Set.sub_subset_sub_right h2).trans (bohrSet_sub_bohrSet_subset Λ _ _)
  have hring : η / 4 + η / 4 + η / 4 + η / 4 = η := by ring
  simpa only [hring] using h3

/-- Pullback of a continuous character along a continuous additive homomorphism `φ : G →+ H`. -/
def compChar (φ : G →+ H) (hφ : Continuous φ)
    (γ : PontryaginDual (Multiplicative H)) : PontryaginDual (Multiplicative G) where
  toFun g := γ (Multiplicative.ofAdd (φ (Multiplicative.toAdd g)))
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [toAdd_mul, map_add, ofAdd_add]
  continuous_toFun := γ.continuous.comp (continuous_ofAdd.comp (hφ.comp continuous_toAdd))

/-- Evaluation of `TopologicalAddGroup.compChar`. -/
@[simp, grind =]
theorem compChar_apply (φ : G →+ H) (hφ : Continuous φ)
    (γ : PontryaginDual (Multiplicative H)) (x : G) :
    compChar φ hφ γ (Multiplicative.ofAdd x) = γ (Multiplicative.ofAdd (φ x)) :=
  rfl

/-- Exact preimage of a Bohr set along a continuous additive homomorphism. -/
theorem preimage_bohrSet [DecidableEq (PontryaginDual (Multiplicative G))]
    (φ : G →+ H) (hφ : Continuous φ)
    (Λ : Finset (PontryaginDual (Multiplicative H))) (η : ℝ) :
    φ ⁻¹' bohrSet Λ η = bohrSet (Λ.image (compChar φ hφ)) η := by
  ext x
  simp

/-! ### Ranked and Unranked Bohr-Set Predicates -/

/-- A subset `B ⊆ G` is a **Bohr-`(k, η)` set** if `0 < η` and `B = bohrSet Λ η` for some finite
set `Λ` of continuous characters of cardinality `Λ.card ≤ k`. -/
def IsBohrSetOfRank (k : ℕ) (η : ℝ) (B : Set G) : Prop :=
  0 < η ∧ ∃ Λ : Finset (PontryaginDual (Multiplicative G)), Λ.card ≤ k ∧ B = bohrSet Λ η

/-- Definitional expansion of `TopologicalAddGroup.IsBohrSetOfRank`. -/
theorem isBohrSetOfRank_def (k : ℕ) (η : ℝ) (B : Set G) :
    IsBohrSetOfRank k η B ↔
      0 < η ∧ ∃ Λ : Finset (PontryaginDual (Multiplicative G)), Λ.card ≤ k ∧ B = bohrSet Λ η :=
  Iff.rfl

/-- A subset `B ⊆ G` is a **Bohr set** if it is a Bohr-`(k, η)` set for some rank `k : ℕ` and
positive radius `η > 0`. -/
def IsBohrSet (B : Set G) : Prop :=
  ∃ k η, IsBohrSetOfRank k η B

/-- Definitional expansion of `TopologicalAddGroup.IsBohrSet`. -/
theorem isBohrSet_def (B : Set G) :
    IsBohrSet B ↔ ∃ k η, IsBohrSetOfRank k η B :=
  Iff.rfl

/-- A subset `S ⊆ G` **contains a Bohr-`(k, η)` set** if `0 < η` and `bohrSet Λ η ⊆ S` for some
finite character set `Λ` with `Λ.card ≤ k`. -/
def ContainsBohrSetOfRank (k : ℕ) (η : ℝ) (S : Set G) : Prop :=
  0 < η ∧ ∃ Λ : Finset (PontryaginDual (Multiplicative G)), Λ.card ≤ k ∧ bohrSet Λ η ⊆ S

/-- Definitional expansion of `TopologicalAddGroup.ContainsBohrSetOfRank`. -/
theorem containsBohrSetOfRank_def (k : ℕ) (η : ℝ) (S : Set G) :
    ContainsBohrSetOfRank k η S ↔
      0 < η ∧ ∃ Λ : Finset (PontryaginDual (Multiplicative G)), Λ.card ≤ k ∧ bohrSet Λ η ⊆ S :=
  Iff.rfl

/-- A subset `S ⊆ G` **contains a Bohr set** if it contains a Bohr-`(k, η)` set for some `k` and
`η > 0`. -/
def ContainsBohrSet (S : Set G) : Prop :=
  ∃ k η, ContainsBohrSetOfRank k η S

/-- Definitional expansion of `TopologicalAddGroup.ContainsBohrSet`. -/
theorem containsBohrSet_def (S : Set G) :
    ContainsBohrSet S ↔ ∃ k η, ContainsBohrSetOfRank k η S :=
  Iff.rfl

/-- `ContainsBohrSetOfRank k η S` holds iff `S` includes a subset `B` satisfying
`IsBohrSetOfRank k η B`. -/
theorem containsBohrSetOfRank_iff_exists_subset {k : ℕ} {η : ℝ} {S : Set G} :
    ContainsBohrSetOfRank k η S ↔ ∃ B, IsBohrSetOfRank k η B ∧ B ⊆ S := by
  constructor
  · rintro ⟨hη, Λ, hcard, hsub⟩
    exact ⟨bohrSet Λ η, ⟨hη, Λ, hcard, rfl⟩, hsub⟩
  · rintro ⟨_, ⟨hη, Λ, hcard, rfl⟩, hsub⟩
    exact ⟨hη, Λ, hcard, hsub⟩

/-- `ContainsBohrSet S` holds iff `S` includes a Bohr set `B`. -/
theorem containsBohrSet_iff_exists_subset {S : Set G} :
    ContainsBohrSet S ↔ ∃ B, IsBohrSet B ∧ B ⊆ S := by
  simp only [ContainsBohrSet, IsBohrSet, containsBohrSetOfRank_iff_exists_subset]
  constructor
  · rintro ⟨k, η, B, hB, hBS⟩
    exact ⟨B, ⟨k, η, hB⟩, hBS⟩
  · rintro ⟨B, ⟨k, η, hB⟩, hBS⟩
    exact ⟨k, η, B, hB, hBS⟩

/-- Every Bohr-`(k, η)` set contains `0`. -/
theorem IsBohrSetOfRank.zero_mem {k : ℕ} {η : ℝ} {B : Set G} (hB : IsBohrSetOfRank k η B) :
    (0 : G) ∈ B := by
  rcases hB with ⟨hη, Λ, _, rfl⟩
  exact zero_mem_bohrSet Λ hη

/-- Every Bohr set contains `0`. -/
theorem IsBohrSet.zero_mem {B : Set G} (hB : IsBohrSet B) : (0 : G) ∈ B := by
  rcases hB with ⟨_, _, hB⟩
  exact hB.zero_mem

/-- Every set containing a Bohr set contains `0`. -/
theorem ContainsBohrSet.zero_mem {S : Set G} (hS : ContainsBohrSet S) : (0 : G) ∈ S := by
  rcases containsBohrSet_iff_exists_subset.mp hS with ⟨B, hB, hBS⟩
  exact hBS hB.zero_mem

/-- Every Bohr-`(k, η)` set is open. -/
theorem IsBohrSetOfRank.isOpen {k : ℕ} {η : ℝ} {B : Set G} (hB : IsBohrSetOfRank k η B) :
    IsOpen B := by
  rcases hB with ⟨_, Λ, _, rfl⟩
  exact isOpen_bohrSet Λ η

/-- Every Bohr-`(k, η)` set is symmetric (`-B = B`). -/
theorem IsBohrSetOfRank.neg_eq {k : ℕ} {η : ℝ} {B : Set G} (hB : IsBohrSetOfRank k η B) :
    -B = B := by
  rcases hB with ⟨_, Λ, _, rfl⟩
  exact neg_bohrSet Λ η

/-- Monotonicity of `ContainsBohrSetOfRank` in rank, radius (downward), and ambient set. -/
theorem ContainsBohrSetOfRank.mono {k₁ k₂ : ℕ} {η₁ η₂ : ℝ} {S₁ S₂ : Set G}
    (h : ContainsBohrSetOfRank k₁ η₁ S₁) (hk : k₁ ≤ k₂) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁)
    (hS : S₁ ⊆ S₂) : ContainsBohrSetOfRank k₂ η₂ S₂ := by
  rcases h with ⟨_, Λ, hcard, hsub⟩
  exact ⟨hη₂, Λ, hcard.trans hk, ((bohrSet_mono_radius Λ hη).trans hsub).trans hS⟩

/-- Equivalence between `IsBohrSetOfRank k η B` and presentation via a `Fin k`-indexed tuple of
continuous characters. -/
theorem isBohrSetOfRank_iff_exists_fin {k : ℕ} {η : ℝ} {B : Set G} :
    IsBohrSetOfRank k η B ↔
      0 < η ∧ ∃ γ : Fin k → PontryaginDual (Multiplicative G),
        B = {x : G | ∀ i, ‖(γ i (Multiplicative.ofAdd x) : ℂ) - 1‖ < η} := by
  classical
  constructor
  · rintro ⟨hη, Λ, hcard, rfl⟩
    let e := Λ.equivFin
    let γ : Fin k → PontryaginDual (Multiplicative G) := fun i ↦
      if hi : i.val < Λ.card then (e.symm ⟨i.val, hi⟩).val else 1
    refine ⟨hη, γ, ?_⟩
    ext x
    simp only [mem_bohrSet, Set.mem_ofPred]
    constructor
    · intro hx i
      by_cases hi : i.val < Λ.card
      · simpa [γ, hi] using hx (e.symm ⟨i.val, hi⟩).val (e.symm ⟨i.val, hi⟩).property
      · simpa [γ, hi] using hη
    · intro hx χ hχ
      let j : Fin k := ⟨(e ⟨χ, hχ⟩).val, (e ⟨χ, hχ⟩).isLt.trans_le hcard⟩
      have hj : j.val < Λ.card := (e ⟨χ, hχ⟩).isLt
      have hγj : γ j = χ := by
        simp only [γ, hj, ↓reduceDIte, j]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨χ, hχ⟩)
      simpa [hγj] using hx j
  · rintro ⟨hη, γ, rfl⟩
    refine ⟨hη, Finset.univ.image γ, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · ext x
      simp

/-- When `PontryaginDual (Multiplicative G)` has at least `k` characters (in particular whenever it
is infinite), `ContainsBohrSetOfRank k η S` is equivalent to containing `bohrSet Λ' η` for a
character set `Λ'` of **exact** cardinality `Λ'.card = k`. -/
theorem containsBohrSetOfRank_iff_exists_card_eq {k : ℕ} {η : ℝ} {S : Set G}
    (hcardG : (k : ENat) ≤ ENat.card (PontryaginDual (Multiplicative G))) :
    ContainsBohrSetOfRank k η S ↔
      0 < η ∧ ∃ Λ : Finset (PontryaginDual (Multiplicative G)),
        Λ.card = k ∧ bohrSet Λ η ⊆ S := by
  classical
  constructor
  · rintro ⟨hη, Λ, hΛ, hsub⟩
    have huniv : (k : ENat) ≤ (Set.univ : Set (PontryaginDual (Multiplicative G))).encard := by
      simpa [Set.encard_univ] using hcardG
    obtain ⟨T, hΛT, -, hTcard⟩ :=
      Set.exists_superset_subset_encard_eq (s := (Λ : Set (PontryaginDual (Multiplicative G))))
        (t := Set.univ) (Set.subset_univ _)
        (by simpa [Set.encard_coe_eq_coe_finsetCard] using ENat.natCast_le_natCast.mpr hΛ) huniv
    have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
    refine ⟨hη, hTfin.toFinset, ?_, ?_⟩
    · have : (hTfin.toFinset.card : ENat) = k := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        simpa using hTcard
      exact ENat.natCast_inj.mp this
    · refine (bohrSet_anti_chars ?_ η).trans hsub
      intro χ hχ
      exact hTfin.mem_toFinset.mpr (hΛT hχ)
  · rintro ⟨hη, Λ, hΛ, hsub⟩
    exact ⟨hη, Λ, hΛ.le, hsub⟩

/-! ### Functorial Preimage and Isomorphism Transport -/

/-- **Preimage stability of Bohr-`(k, η)` sets** (`lem:from_kronecker_up`): the preimage of a
Bohr-`(k, η)` set in `H` under any continuous additive homomorphism `φ : G →+ H` is a
Bohr-`(k, η)` set in `G`. -/
theorem IsBohrSetOfRank.preimage {k : ℕ} {η : ℝ} {B : Set H}
    (hB : IsBohrSetOfRank k η B) (φ : G →+ H) (hφ : Continuous φ) :
    IsBohrSetOfRank k η (φ ⁻¹' B) := by
  classical
  rcases hB with ⟨hη, Λ, hcard, rfl⟩
  refine ⟨hη, Λ.image (compChar φ hφ), Finset.card_image_le.trans hcard, ?_⟩
  exact preimage_bohrSet φ hφ Λ η

/-- Discrete-domain specialization of `IsBohrSetOfRank.preimage`: when `G` has the discrete
topology, every additive homomorphism `φ : G →+ H` pulls back Bohr-`(k, η)` sets to Bohr-`(k, η)`
sets. -/
theorem IsBohrSetOfRank.preimage_discrete [DiscreteTopology G] {k : ℕ} {η : ℝ} {B : Set H}
    (hB : IsBohrSetOfRank k η B) (φ : G →+ H) :
    IsBohrSetOfRank k η (φ ⁻¹' B) :=
  hB.preimage φ continuous_of_discreteTopology

/-- Preimage stability of `ContainsBohrSetOfRank` along continuous additive homomorphisms. -/
theorem ContainsBohrSetOfRank.preimage {k : ℕ} {η : ℝ} {S : Set H}
    (hS : ContainsBohrSetOfRank k η S) (φ : G →+ H) (hφ : Continuous φ) :
    ContainsBohrSetOfRank k η (φ ⁻¹' S) := by
  rcases containsBohrSetOfRank_iff_exists_subset.mp hS with ⟨B, hB, hBS⟩
  exact containsBohrSetOfRank_iff_exists_subset.mpr
    ⟨φ ⁻¹' B, hB.preimage φ hφ, Set.preimage_mono hBS⟩

/-- Image of a Bohr-`(k, η)` set under a topological additive group isomorphism `e : G ≃ₜ+ H` is a
Bohr-`(k, η)` set of the same rank and radius. -/
theorem IsBohrSetOfRank.addEquiv_image {k : ℕ} {η : ℝ} {B : Set G}
    (hB : IsBohrSetOfRank k η B) (e : G ≃ₜ+ H) :
    IsBohrSetOfRank k η (e '' B) := by
  have heq : e '' B = (e.symm.toAddMonoidHom) ⁻¹' B := e.toEquiv.image_eq_preimage_symm B
  rw [heq]
  exact hB.preimage e.symm.toAddMonoidHom e.continuous_invFun

/-! ### Quantitative Pigeonhole Covering by Translates -/

/-- Explicit upper bound `(2 * ⌊2 / η⌋₊ + 3) ^ (2 * k)` on the number of translates of any
Bohr-`(k, η)` set needed to cover the ambient topological abelian group. -/
def bohrCoverBound (k : ℕ) (η : ℝ) : ℕ :=
  (2 * ⌊2 / η⌋₊ + 3) ^ (2 * k)

/-- **Quantitative translate covering for Bohr sets**: for every finite character set `Λ` of
cardinality `Λ.card ≤ k` and every `η > 0`, there exists a finite set `F : Finset G` of
cardinality `F.card ≤ bohrCoverBound k η` whose translates `⋃ t ∈ F, (t +ᵥ bohrSet Λ η)` cover
`G`. -/
theorem exists_finset_translates_cover_bohrSet
    (Λ : Finset (PontryaginDual (Multiplicative G))) {k : ℕ} (hk : Λ.card ≤ k)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset G, F.card ≤ bohrCoverBound k η ∧
      (⋃ t ∈ F, (fun x : G ↦ t + x) '' bohrSet Λ η) = Set.univ := by
  classical
  let N : ℕ := ⌊2 / η⌋₊ + 1
  have hN_gt : 2 / η < (N : ℝ) := by
    push_cast [N]
    exact Nat.lt_floor_add_one (2 / η)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos two_pos hη) hN_gt
  have hinv_lt : 1 / (N : ℝ) < η / 2 := by
    rw [div_lt_div_iff₀ hN_pos two_pos, one_mul, mul_comm]
    exact (div_lt_iff₀ hη).mp hN_gt
  let quantize : ℝ → Fin (2 * N + 1) := fun t ↦
    ⟨min (2 * N) ⌊(t + 1) * (N : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hquant_eq : ∀ {s t : ℝ}, |s| ≤ 1 → |t| ≤ 1 → quantize s = quantize t →
      |s - t| < η / 2 := by
    intro s t hs ht hq
    have hs0 : 0 ≤ (s + 1) * (N : ℝ) := mul_nonneg (by linarith [(abs_le.mp hs).1]) hN_pos.le
    have ht0 : 0 ≤ (t + 1) * (N : ℝ) := mul_nonneg (by linarith [(abs_le.mp ht).1]) hN_pos.le
    have hs_le : ⌊(s + 1) * (N : ℝ)⌋₊ ≤ 2 * N := by
      refine Nat.floor_le_of_le ?_
      push_cast
      nlinarith [(abs_le.mp hs).2, hN_pos.le]
    have ht_le : ⌊(t + 1) * (N : ℝ)⌋₊ ≤ 2 * N := by
      refine Nat.floor_le_of_le ?_
      push_cast
      nlinarith [(abs_le.mp ht).2, hN_pos.le]
    have hfl : ⌊(s + 1) * (N : ℝ)⌋₊ = ⌊(t + 1) * (N : ℝ)⌋₊ := by
      have hv := congrArg Fin.val hq
      simpa [quantize, min_eq_right hs_le, min_eq_right ht_le] using hv
    have hs_lo := Nat.floor_le hs0
    have hs_hi := Nat.lt_floor_add_one ((s + 1) * (N : ℝ))
    have ht_lo := Nat.floor_le ht0
    have ht_hi := Nat.lt_floor_add_one ((t + 1) * (N : ℝ))
    rw [hfl] at hs_lo hs_hi
    have hdiff : |(s - t) * (N : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hN_pos] at hdiff
    exact ((lt_div_iff₀ hN_pos).mpr hdiff).trans hinv_lt
  let cell : G → (Λ → Fin (2 * N + 1) × Fin (2 * N + 1)) := fun x γ ↦
    (quantize (γ.val (Multiplicative.ofAdd x) : ℂ).re,
     quantize (γ.val (Multiplicative.ofAdd x) : ℂ).im)
  let usedCells : Finset (Λ → Fin (2 * N + 1) × Fin (2 * N + 1)) :=
    Finset.univ.filter fun c ↦ ∃ x : G, cell x = c
  choose rep hrep using fun c : usedCells ↦ (Finset.mem_filter.mp c.property).2
  let F : Finset G := Finset.univ.image rep
  refine ⟨F, ?_, ?_⟩
  · have hcard1 : F.card ≤ usedCells.card :=
      Finset.card_image_le.trans (by simp)
    have hcard2 : usedCells.card ≤ Fintype.card (Λ → Fin (2 * N + 1) × Fin (2 * N + 1)) :=
      Finset.card_le_univ _
    have hcard3 :
        Fintype.card (Λ → Fin (2 * N + 1) × Fin (2 * N + 1)) =
          (2 * ⌊2 / η⌋₊ + 3) ^ (2 * Λ.card) := by
      have hcard_coe : (Finset.univ : Finset ↥Λ).card = Λ.card := by simp
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
        hcard_coe, N]
      have hbase : 2 * (⌊2 / η⌋₊ + 1) + 1 = 2 * ⌊2 / η⌋₊ + 3 := by omega
      rw [hbase, ← sq, ← pow_mul]
    have hpow : (2 * ⌊2 / η⌋₊ + 3) ^ (2 * Λ.card) ≤ bohrCoverBound k η :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hk)
    exact (hcard1.trans (hcard2.trans_eq hcard3)).trans hpow
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hc : cell x ∈ usedCells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
    let y : G := rep ⟨cell x, hc⟩
    refine ⟨y, Finset.mem_image.mpr ⟨⟨cell x, hc⟩, Finset.mem_univ _, rfl⟩, x - y, ?_, by abel⟩
    rw [mem_bohrSet]
    intro γ hγ
    have hceq : cell y ⟨γ, hγ⟩ = cell x ⟨γ, hγ⟩ := congrFun (hrep ⟨cell x, hc⟩) ⟨γ, hγ⟩
    set zx : ℂ := (γ (Multiplicative.ofAdd x) : ℂ)
    set zy : ℂ := (γ (Multiplicative.ofAdd y) : ℂ)
    have hzx : ‖zx‖ = 1 := Circle.norm_coe _
    have hzy : ‖zy‖ = 1 := Circle.norm_coe _
    have hre : |zx.re - zy.re| < η / 2 :=
      hquant_eq ((Complex.abs_re_le_norm zx).trans_eq hzx)
        ((Complex.abs_re_le_norm zy).trans_eq hzy) (Prod.ext_iff.mp hceq).1.symm
    have him : |zx.im - zy.im| < η / 2 :=
      hquant_eq ((Complex.abs_im_le_norm zx).trans_eq hzx)
        ((Complex.abs_im_le_norm zy).trans_eq hzy) (Prod.ext_iff.mp hceq).2.symm
    rw [norm_char_sub_sub_one]
    have hle : ‖zx - zy‖ ≤ |zx.re - zy.re| + |zx.im - zy.im| := by
      simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (zx - zy)
    linarith

/-- Quantitative translate covering for any Bohr-`(k, η)` set `B ⊆ G`. -/
theorem IsBohrSetOfRank.exists_finset_translates_cover {k : ℕ} {η : ℝ} {B : Set G}
    (hB : IsBohrSetOfRank k η B) :
    ∃ F : Finset G, F.card ≤ bohrCoverBound k η ∧
      (⋃ t ∈ F, (fun x : G ↦ t + x) '' B) = Set.univ := by
  rcases hB with ⟨hη, Λ, hk, rfl⟩
  exact exists_finset_translates_cover_bohrSet Λ hk hη

end Basic

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- In `ZMod 2` (with discrete topology), the singleton `{0}` is a Bohr-`(1, 1)` set cut out by the
sign character `x ↦ (-1)^x`. -/
theorem isBohrSetOfRank_singleton_zero_zmodTwo :
    IsBohrSetOfRank 1 1 ({0} : Set (ZMod 2)) := by
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let χ : PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
      map_one' := rfl
      map_mul' := by
        intro a b
        rcases hzmod (Multiplicative.toAdd a) with ha | ha <;>
          rcases hzmod (Multiplicative.toAdd b) with hb | hb <;>
          · apply Subtype.ext
            simp [toAdd_mul, ha, hb, (by decide : (1 : ZMod 2) + 1 = 0),
              (by decide : (1 : ZMod 2) ≠ 0)]
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨zero_lt_one, {χ}, by simp, ?_⟩
  ext x
  rcases hzmod x with rfl | rfl
  · simp
  · rw [Set.mem_singleton_iff, mem_bohrSet]
    simp only [(by decide : (1 : ZMod 2) ≠ 0), false_iff, Finset.mem_singleton, forall_eq, not_lt]
    have hχ1 : (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) = -1 := by
      change ((if (1 : ZMod 2) = 0 then (1 : Circle) else -1) : ℂ) = -1
      simp [(by decide : (1 : ZMod 2) ≠ 0)]
    rw [hχ1]
    norm_num

/-- The empty set in any topological abelian group is never a Bohr set. -/
theorem not_isBohrSet_empty {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    ¬ IsBohrSet (∅ : Set G) :=
  fun h ↦ Set.notMem_empty 0 h.zero_mem

/-- In `ℤ`, the singleton `{1}` does not contain any Bohr set since every Bohr set contains `0`. -/
theorem not_containsBohrSet_singleton_one_int :
    ¬ ContainsBohrSet ({1} : Set ℤ) := by
  intro h
  have h0 : (0 : ℤ) ∈ ({1} : Set ℤ) := h.zero_mem
  norm_num at h0

end Witnesses

end TopologicalAddGroup

end
