module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Minimal
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Perm
import TauCeti.Data.Int.Interval

/-!
# Clopen Castles, Almost Finiteness, and Kakutani–Rokhlin Partitions

This module formalizes clopen towers and clopen castle partitions for continuous group actions by
homeomorphisms on topological spaces, Kerr's exact clopen almost finiteness via `(K, ε)`-invariant
finite tower shapes, dynamical subequivalence of clopen subsets, and the Kakutani–Rokhlin clopen
castle decomposition theorem for minimal `ℤ`-actions on infinite compact Hausdorff zero-dimensional
spaces.

## Main declarations
- `MulAction.ClopenTower`: a clopen base set and finite group shape whose translated levels are
  pairwise disjoint.
- `MulAction.ClopenCastle`: a finite family of nonempty clopen towers whose disjoint supports
  partition the ambient space.
- `MulAction.IsFoelnerShape`: `(K, ε)`-invariance of a finite shape inside a group `G`.
- `MulAction.IsAlmostFinite`: exact clopen almost finiteness of a continuous group action.
- `MulAction.DynamicallySubequiv`: dynamical subequivalence of clopen subsets by piecewise group
  translations.
- `MulAction.isCancelSMul_multiplicative_int_of_isMinimal`: freeness of any minimal continuous
  `ℤ`-action on an infinite `T₁` space.
- `MulAction.exists_interval_clopenCastle_of_isMinimal`: Kakutani–Rokhlin interval clopen castle
  partition of height at least `N` for a minimal `ℤ`-action on an infinite compact Hausdorff
  zero-dimensional space.
- `MulAction.isAlmostFinite_multiplicative_int_of_isMinimal`: exact clopen almost finiteness for
  minimal `ℤ`-actions on infinite compact Hausdorff zero-dimensional spaces.
-/

public section

open Set TopologicalSpace
open scoped Pointwise symmDiff

namespace MulAction

/-! ### Clopen towers -/

/-- A clopen tower for an action of a group `G` on a topological space `X`, consisting of a clopen
base set and a finite shape in `G` whose translated levels are pairwise disjoint. -/
@[ext]
structure ClopenTower (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] where
  /-- The clopen base set of the tower. -/
  base : Clopens X
  /-- The finite shape of the tower inside the acting group `G`. -/
  shape : Finset G
  /-- Pairwise disjointness of the translated levels `s • base` for `s ∈ shape`. -/
  pairwiseDisjoint : (shape : Set G).PairwiseDisjoint (fun s ↦ s • (base : Set X))

section ClopenTower
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The clopen level `s • T.base` of a clopen tower `T` at a group element `s : G`. -/
def ClopenTower.level (T : ClopenTower G X) (s : G) : Clopens X :=
  ⟨s • (T.base : Set X), ⟨T.base.isClosed.smul s, T.base.isOpen.smul s⟩⟩

/-- Definitional unfolding of `MulAction.ClopenTower.level`. -/
theorem ClopenTower.level_def (T : ClopenTower G X) (s : G) :
    T.level s = ⟨s • (T.base : Set X), ⟨T.base.isClosed.smul s, T.base.isOpen.smul s⟩⟩ := by
  rfl

/-- Underlying set of the clopen level `T.level s`. -/
@[simp, norm_cast, grind =]
theorem ClopenTower.coe_level (T : ClopenTower G X) (s : G) :
    ((T.level s : Clopens X) : Set X) = s • (T.base : Set X) := by
  rfl

/-- Membership characterization for the clopen level `T.level s`. -/
@[simp, grind =]
theorem ClopenTower.mem_level_iff (T : ClopenTower G X) (s : G) (x : X) :
    x ∈ T.level s ↔ x ∈ s • (T.base : Set X) := by
  rfl

/-- The clopen total support of a clopen tower `T`, given by the union of its levels over
`s ∈ T.shape`. -/
def ClopenTower.support (T : ClopenTower G X) : Clopens X :=
  T.shape.sup T.level

/-- Definitional unfolding of `MulAction.ClopenTower.support`. -/
theorem ClopenTower.support_def (T : ClopenTower G X) :
    T.support = T.shape.sup T.level := by
  rfl

/-- Underlying set of the total support `T.support`. -/
@[simp, norm_cast, grind =]
theorem ClopenTower.coe_support (T : ClopenTower G X) :
    ((T.support : Clopens X) : Set X) = ⋃ s ∈ T.shape, s • (T.base : Set X) := by
  simp [ClopenTower.support]

/-- Membership characterization for the total support `T.support`. -/
@[simp, grind =]
theorem ClopenTower.mem_support_iff (T : ClopenTower G X) (x : X) :
    x ∈ T.support ↔ ∃ s ∈ T.shape, x ∈ s • (T.base : Set X) := by
  simp only [← SetLike.mem_coe, T.coe_support, mem_iUnion₂, exists_prop]

end ClopenTower

/-! ### Clopen castle partitions -/

/-- A clopen castle partition of a `G`-space `X`, consisting of finitely many clopen towers with
nonempty bases and nonempty shapes whose supports are pairwise disjoint and cover `X`. -/
structure ClopenCastle (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] where
  /-- The number of clopen towers in the castle partition. -/
  numTowers : ℕ
  /-- The indexed family of clopen towers forming the castle. -/
  tower : Fin numTowers → ClopenTower G X
  /-- Every tower in the castle has a nonempty clopen base. -/
  nonempty_base : ∀ i, ((tower i).base : Set X).Nonempty
  /-- Every tower in the castle has a nonempty finite shape. -/
  nonempty_shape : ∀ i, (tower i).shape.Nonempty
  /-- Distinct towers in the castle have disjoint total supports. -/
  pairwiseDisjoint_towers :
    Pairwise (fun i j ↦ Disjoint ((tower i).support : Set X) ((tower j).support : Set X))
  /-- The total supports of the towers cover the entire space `X`. -/
  iUnion_support : (⋃ i, ((tower i).support : Set X)) = Set.univ

section ClopenCastle
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Any clopen castle partition of a nonempty space has at least one tower. -/
theorem ClopenCastle.numTowers_pos [Nonempty X] (C : ClopenCastle G X) : 0 < C.numTowers := by
  by_contra h0
  have h0' : C.numTowers = 0 := by omega
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : x ∈ ⋃ i, ((C.tower i).support : Set X) := C.iUnion_support.symm ▸ mem_univ x
  rw [mem_iUnion] at hx
  obtain ⟨i, -⟩ := hx
  exact Fin.elim0 (h0' ▸ i)

/-- Every point `z : X` admits a decomposition `z = s • x` for some tower index `i`, shape element
`s ∈ (C.tower i).shape`, and base point `x ∈ (C.tower i).base`. -/
theorem ClopenCastle.exists_mem_tower (C : ClopenCastle G X) (z : X) :
    ∃ (i : Fin C.numTowers), ∃ s ∈ (C.tower i).shape, ∃ x ∈ (C.tower i).base, z = s • x := by
  have hz : z ∈ ⋃ i, ((C.tower i).support : Set X) := C.iUnion_support.symm ▸ mem_univ z
  rw [mem_iUnion] at hz
  obtain ⟨i, hi⟩ := hz
  rw [ClopenTower.coe_support, mem_iUnion₂] at hi
  obtain ⟨s, hs, x, hx, rfl⟩ := hi
  exact ⟨i, s, hs, x, hx, rfl⟩

/-- Uniqueness of the tower index, shape element, and base point in a clopen castle decomposition
`s₁ • x₁ = s₂ • x₂`. -/
theorem ClopenCastle.eq_of_smul_eq (C : ClopenCastle G X)
    {i₁ i₂ : Fin C.numTowers} {s₁ s₂ : G} {x₁ x₂ : X}
    (hs₁ : s₁ ∈ (C.tower i₁).shape) (hx₁ : x₁ ∈ (C.tower i₁).base)
    (hs₂ : s₂ ∈ (C.tower i₂).shape) (hx₂ : x₂ ∈ (C.tower i₂).base)
    (heq : s₁ • x₁ = s₂ • x₂) :
    i₁ = i₂ ∧ s₁ = s₂ ∧ x₁ = x₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hdisj := C.pairwiseDisjoint_towers hne
    have hm₁ : s₁ • x₁ ∈ ((C.tower i₁).support : Set X) := by
      rw [ClopenTower.coe_support, mem_iUnion₂]
      exact ⟨s₁, hs₁, x₁, hx₁, rfl⟩
    have hm₂ : s₁ • x₁ ∈ ((C.tower i₂).support : Set X) := by
      rw [heq, ClopenTower.coe_support, mem_iUnion₂]
      exact ⟨s₂, hs₂, x₂, hx₂, rfl⟩
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  subst hi
  have hs : s₁ = s₂ := by
    by_contra hne
    have hdisj := (C.tower i₁).pairwiseDisjoint hs₁ hs₂ hne
    exact Set.disjoint_left.mp hdisj ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq.symm⟩
  subst hs
  exact ⟨rfl, rfl, smul_left_cancel s₁ heq⟩

end ClopenCastle

/-! ### `(K, ε)`-invariance and exact clopen almost finiteness -/

/-- A finite subset `S ⊆ G` is `(K, ε)`-invariant if every left translate `g • S` with `g ∈ K`
has symmetric difference with `S` of cardinality strictly less than `ε * S.card`. -/
def IsFoelnerShape {G : Type*} [Group G] (K : Finset G) (ε : ℝ) (S : Finset G) : Prop :=
  ∀ g ∈ K, (((g • (S : Set G)) ∆ (S : Set G)).ncard : ℝ) < ε * (S.card : ℝ)

/-- Definitional unfolding of `MulAction.IsFoelnerShape`. -/
theorem isFoelnerShape_def {G : Type*} [Group G] (K : Finset G) (ε : ℝ) (S : Finset G) :
    IsFoelnerShape K ε S =
      ∀ g ∈ K, (((g • (S : Set G)) ∆ (S : Set G)).ncard : ℝ) < ε * (S.card : ℝ) := by
  rfl

/-- Characterization of `MulAction.IsFoelnerShape` by symmetric-difference cardinalities. -/
@[simp, grind =]
theorem isFoelnerShape_iff {G : Type*} [Group G] {K : Finset G} {ε : ℝ} {S : Finset G} :
    IsFoelnerShape K ε S ↔
      ∀ g ∈ K, (((g • (S : Set G)) ∆ (S : Set G)).ncard : ℝ) < ε * (S.card : ℝ) := by
  rfl

/-- Under `[DecidableEq G]`, `(K, ε)`-invariance is expressed directly via `Finset` symmetric
difference cardinalities. -/
theorem isFoelnerShape_iff_card_symmDiff {G : Type*} [Group G] [DecidableEq G]
    {K : Finset G} {ε : ℝ} {S : Finset G} :
    IsFoelnerShape K ε S ↔ ∀ g ∈ K, (((((g • S) ∆ S).card : ℕ) : ℝ)) < ε * (S.card : ℝ) := by
  simp only [isFoelnerShape_iff]
  refine forall₂_congr fun g _ ↦ ?_
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

/-- Positive `[Nontrivial]` witness: the three-element interval `{0, 1, 2}` in `Multiplicative ℤ`
is `({ofAdd 1}, 1)`-invariant since its symmetric difference with its translate has cardinality
`2 < 3`. -/
theorem isFoelnerShape_interval_multiplicative_int :
    IsFoelnerShape ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) (1 : ℝ)
      ({Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 2} : Finset (Multiplicative ℤ)) := by
  classical
  rw [isFoelnerShape_iff_card_symmDiff]
  intro g hg
  rw [Finset.mem_singleton] at hg
  subst hg
  let e : ℤ → Multiplicative ℤ := Multiplicative.ofAdd
  have hS : ({e 0, e 1, e 2} : Finset (Multiplicative ℤ)) =
      ({0, 1, 2} : Finset ℤ).image e := by
    simp [e]
  have hgS : e 1 • ({e 0, e 1, e 2} : Finset (Multiplicative ℤ)) =
      ({1, 2, 3} : Finset ℤ).image e := by
    rw [hS, Finset.smul_finset_def, Finset.image_image]
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Function.comp_apply,
      smul_eq_mul, e]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact ⟨1, Or.inl rfl, by rw [← ofAdd_add]; rfl⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by rw [← ofAdd_add]; rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), by rw [← ofAdd_add]; rfl⟩
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, Or.inl rfl, by rw [← ofAdd_add]; rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by rw [← ofAdd_add]; rfl⟩
      · exact ⟨2, Or.inr (Or.inr rfl), by rw [← ofAdd_add]; rfl⟩
  have hcardS : ({e 0, e 1, e 2} : Finset (Multiplicative ℤ)).card = 3 := by
    rw [hS, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
    decide
  have hcardSD : ((e 1 • ({e 0, e 1, e 2} : Finset (Multiplicative ℤ))) ∆
      ({e 0, e 1, e 2} : Finset (Multiplicative ℤ))).card = 2 := by
    rw [hgS, hS, ← Finset.image_symmDiff _ _ Multiplicative.ofAdd.injective,
      Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
    decide
  change (((((e 1 • ({e 0, e 1, e 2} : Finset (Multiplicative ℤ))) ∆
    ({e 0, e 1, e 2} : Finset (Multiplicative ℤ))).card : ℕ) : ℝ)) <
    1 * (({e 0, e 1, e 2} : Finset (Multiplicative ℤ)).card : ℝ)
  rw [hcardSD, hcardS]
  norm_num

/-- Negative `[Nontrivial]` witness: the singleton `{1}` in `Multiplicative ℤ` is not
`({ofAdd 1}, 1)`-invariant. -/
theorem not_isFoelnerShape_singleton_multiplicative_int :
    ¬ IsFoelnerShape ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) (1 : ℝ)
      ({1} : Finset (Multiplicative ℤ)) := by
  classical
  rw [isFoelnerShape_iff_card_symmDiff]
  intro h
  have h1 := h (Multiplicative.ofAdd (1 : ℤ)) (Finset.mem_singleton_self _)
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : Multiplicative ℤ) := by
    intro heq
    have h0 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective heq
    omega
  have hsmul :
      Multiplicative.ofAdd (1 : ℤ) • ({1} : Finset (Multiplicative ℤ)) =
        {Multiplicative.ofAdd (1 : ℤ)} := by
    ext y
    simp only [Finset.mem_smul_finset, Finset.mem_singleton, smul_eq_mul, exists_eq_left, mul_one]
    exact eq_comm
  have hcard :
      ((Multiplicative.ofAdd (1 : ℤ) • ({1} : Finset (Multiplicative ℤ))) ∆ {1}).card = 2 := by
    rw [hsmul, Finset.symmDiff_def]
    have hd1 : ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) \ {1} =
        {Multiplicative.ofAdd (1 : ℤ)} := by simp [hne]
    have hd2 : ({1} : Finset (Multiplicative ℤ)) \ {Multiplicative.ofAdd (1 : ℤ)} = {1} := by
      simp [hne.symm]
    rw [hd1, hd2, Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne)]
    simp
  rw [hcard, Finset.card_singleton] at h1
  norm_num at h1

/-- Kerr's exact clopen almost finiteness for a continuous action of a group `G` on a topological
space `X`: for every finite subset `K ⊆ G` and every `ε > 0`, `X` admits a clopen castle partition
all of whose tower shapes are `(K, ε)`-invariant. -/
class IsAlmostFinite (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : Prop where
  /-- Existence of a clopen castle partition with `(K, ε)`-invariant shapes. -/
  exists_clopenCastle : ∀ (K : Finset G) {ε : ℝ}, 0 < ε →
    ∃ C : ClopenCastle G X, ∀ i, IsFoelnerShape K ε (C.tower i).shape

/-- Characterization of `IsAlmostFinite G X` by existence of `(K, ε)`-invariant clopen castles. -/
theorem isAlmostFinite_iff (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsAlmostFinite G X ↔ ∀ (K : Finset G) {ε : ℝ}, 0 < ε →
      ∃ C : ClopenCastle G X, ∀ i, IsFoelnerShape K ε (C.tower i).shape :=
  ⟨fun h ↦ h.exists_clopenCastle, fun h ↦ ⟨h⟩⟩

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Any scalar action on a discrete topological space has continuous constant scalar
multiplications. -/
scoped instance instContinuousConstSMulOfDiscrete {M X : Type*} [SMul M X] [TopologicalSpace X]
    [DiscreteTopology X] : ContinuousConstSMul M X :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Positive `[Nontrivial]` witness: the permutation group `Equiv.Perm Bool` acting on the
two-point discrete space `Bool` satisfies exact clopen almost finiteness. -/
scoped instance instIsAlmostFinitePermBool : IsAlmostFinite (Equiv.Perm Bool) Bool := by
  refine ⟨fun K {ε} hε ↦ ?_⟩
  let T : ClopenTower (Equiv.Perm Bool) Bool :=
    { base := ⟨{true}, isClopen_discrete _⟩
      shape := Finset.univ
      pairwiseDisjoint := by
        intro σ₁ _ σ₂ _ hne
        refine Set.disjoint_left.mpr ?_
        rintro b ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
        simp only [Clopens.coe_mk, mem_singleton_iff] at hx₁ hx₂
        subst hx₁ hx₂
        apply hne
        ext y
        cases y
        · have h1 : σ₁ false ≠ σ₁ true := σ₁.injective.ne (by decide)
          have h2 : σ₂ false ≠ σ₂ true := σ₂.injective.ne (by decide)
          have htrue : σ₁ true = σ₂ true := heq.symm
          rw [htrue] at h1
          revert h1 h2
          cases σ₁ false <;> cases σ₂ false <;> cases σ₂ true <;> decide
        · exact heq.symm }
  let C : ClopenCastle (Equiv.Perm Bool) Bool :=
    { numTowers := 1
      tower := fun _ ↦ T
      nonempty_base := fun _ ↦ ⟨true, rfl⟩
      nonempty_shape := fun _ ↦ Finset.univ_nonempty
      pairwiseDisjoint_towers := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      iUnion_support := by
        ext b
        simp only [mem_iUnion, ClopenTower.coe_support, mem_univ, iff_true]
        cases b
        · refine ⟨0, Equiv.swap true false, Finset.mem_univ _, true, rfl, ?_⟩
          decide
        · exact ⟨0, 1, Finset.mem_univ _, true, rfl, rfl⟩ }
  refine ⟨C, fun _ ↦ ?_⟩
  rw [isFoelnerShape_iff_card_symmDiff]
  intro g _
  have hsmul : g • (Finset.univ : Finset (Equiv.Perm Bool)) = Finset.univ := by
    ext σ
    simp only [Finset.mem_smul_finset, Finset.mem_univ, true_and, iff_true]
    exact ⟨g⁻¹ * σ, mul_inv_cancel_left g σ⟩
  dsimp only [C, T]
  rw [hsmul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  have hpos : (0 : ℝ) < (Finset.univ : Finset (Equiv.Perm Bool)).card := by
    exact_mod_cast Finset.univ_nonempty.card_pos
  exact mul_pos hε hpos

/-- No trivial continuous action of an infinite group on a nonempty space can be almost finite,
since pairwise disjointness of tower levels forces every tower shape to be a singleton. -/
theorem not_isAlmostFinite_of_trivial_action {G X : Type*} [Group G] [Infinite G]
    [TopologicalSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    (htriv : ∀ (g : G) (x : X), g • x = x) :
    ¬ IsAlmostFinite G X := by
  classical
  intro hAF
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset ({1} : Finset G)
  rw [Finset.mem_singleton] at hg₀
  obtain ⟨C, hC⟩ := IsAlmostFinite.exists_clopenCastle (X := X) ({g₀} : Finset G)
    (ε := 1 / 2) (by norm_num)
  let i₀ : Fin C.numTowers := ⟨0, C.numTowers_pos⟩
  obtain ⟨s₀, hs₀⟩ := C.nonempty_shape i₀
  obtain ⟨x₀, hx₀⟩ := C.nonempty_base i₀
  have hS_sub : ∀ s ∈ (C.tower i₀).shape, s = s₀ := by
    intro s hs
    by_contra hne
    have hdisj := (C.tower i₀).pairwiseDisjoint hs hs₀ hne
    exact Set.disjoint_left.mp hdisj ⟨x₀, hx₀, htriv s x₀⟩ ⟨x₀, hx₀, htriv s₀ x₀⟩
  have hS_eq : (C.tower i₀).shape = {s₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, hS_sub⟩
  have hF := (isFoelnerShape_iff_card_symmDiff.mp (hC i₀)) g₀ (Finset.mem_singleton_self g₀)
  have hsmul_S : g₀ • (C.tower i₀).shape = {g₀ * s₀} := by
    rw [hS_eq]
    ext y
    simp only [Finset.mem_smul_finset, Finset.mem_singleton, smul_eq_mul, exists_eq_left]
    exact eq_comm
  have hne_s : g₀ * s₀ ≠ s₀ := by
    intro heq
    exact hg₀ (mul_right_cancel (heq.trans (one_mul s₀).symm))
  have hcard_sd : ((g₀ • (C.tower i₀).shape) ∆ (C.tower i₀).shape).card = 2 := by
    rw [hsmul_S, hS_eq, Finset.symmDiff_def]
    have hd1 : ({g₀ * s₀} : Finset G) \ {s₀} = {g₀ * s₀} := by simp [hne_s]
    have hd2 : ({s₀} : Finset G) \ {g₀ * s₀} = {s₀} := by simp [hne_s.symm]
    rw [hd1, hd2, Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne_s)]
    simp
  rw [hcard_sd, hS_eq, Finset.card_singleton] at hF
  norm_num at hF

/-- Negative `[Nontrivial]` witness: `Multiplicative ℤ` acting trivially on the two-point discrete
space `Bool` fails exact clopen almost finiteness. -/
theorem not_isAlmostFinite_trivial_multiplicative_int_bool :
    let _ : MulAction (Multiplicative ℤ) Bool :=
      MulAction.compHom Bool (1 : Multiplicative ℤ →* Equiv.Perm Bool)
    ¬ IsAlmostFinite (Multiplicative ℤ) Bool := by
  let _ : MulAction (Multiplicative ℤ) Bool :=
    MulAction.compHom Bool (1 : Multiplicative ℤ →* Equiv.Perm Bool)
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_isAlmostFinite_of_trivial_action fun _ _ ↦ rfl

/-! ### Dynamical subequivalence of clopen subsets -/

/-- Dynamical subequivalence `A ≾_G B` of clopen sets `A, B ⊆ X`: `A` partitions into finitely many
pairwise disjoint clopen pieces whose translates by group elements in `G` are pairwise disjoint
subsets of `B`. -/
def DynamicallySubequiv (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (A B : Clopens X) : Prop :=
  ∃ (r : ℕ) (piece : Fin r → Clopens X) (elem : Fin r → G),
    Pairwise (fun i j ↦ Disjoint (piece i : Set X) (piece j : Set X)) ∧
    (⋃ i, (piece i : Set X)) = (A : Set X) ∧
    Pairwise (fun i j ↦ Disjoint (elem i • (piece i : Set X)) (elem j • (piece j : Set X))) ∧
    ∀ i, elem i • (piece i : Set X) ⊆ (B : Set X)

/-- Definitional unfolding of `MulAction.DynamicallySubequiv`. -/
theorem dynamicallySubequiv_def (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (A B : Clopens X) :
    DynamicallySubequiv G A B =
      ∃ (r : ℕ) (piece : Fin r → Clopens X) (elem : Fin r → G),
        Pairwise (fun i j ↦ Disjoint (piece i : Set X) (piece j : Set X)) ∧
        (⋃ i, (piece i : Set X)) = (A : Set X) ∧
        Pairwise (fun i j ↦ Disjoint (elem i • (piece i : Set X)) (elem j • (piece j : Set X))) ∧
        ∀ i, elem i • (piece i : Set X) ⊆ (B : Set X) := by
  rfl

/-- Characterization of `MulAction.DynamicallySubequiv` by finite clopen piecewise translations. -/
@[simp, grind =]
theorem dynamicallySubequiv_iff (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {A B : Clopens X} :
    DynamicallySubequiv G A B ↔
      ∃ (r : ℕ) (piece : Fin r → Clopens X) (elem : Fin r → G),
        Pairwise (fun i j ↦ Disjoint (piece i : Set X) (piece j : Set X)) ∧
        (⋃ i, (piece i : Set X)) = (A : Set X) ∧
        Pairwise (fun i j ↦ Disjoint (elem i • (piece i : Set X)) (elem j • (piece j : Set X))) ∧
        ∀ i, elem i • (piece i : Set X) ⊆ (B : Set X) := by
  rfl

/-- Positive `[Nontrivial]` witness on `Bool`: `{false}` is dynamically subequivalent to `{true}`
under `Equiv.Perm Bool` via `Equiv.swap false true`. -/
theorem dynamicallySubequiv_singleton_perm_bool :
    DynamicallySubequiv (Equiv.Perm Bool) ⟨{false}, isClopen_discrete _⟩
      ⟨{true}, isClopen_discrete _⟩ := by
  refine ⟨1, fun _ ↦ ⟨{false}, isClopen_discrete _⟩, fun _ ↦ Equiv.swap false true,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, iUnion_const _,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ ?_⟩
  rintro y ⟨x, hx, rfl⟩
  simp only [Clopens.coe_mk, mem_singleton_iff] at hx ⊢
  subst hx
  decide

/-- Negative `[Nontrivial]` witness on `Bool`: `⊤` is not dynamically subequivalent to `{true}`
under `Equiv.Perm Bool` because two distinct points cannot map injectively into a singleton. -/
theorem not_dynamicallySubequiv_top_singleton_perm_bool :
    ¬ DynamicallySubequiv (Equiv.Perm Bool) (⊤ : Clopens Bool)
      ⟨{true}, isClopen_discrete _⟩ := by
  rintro ⟨r, piece, elem, -, hunion, hdisjImg, hsub⟩
  have hfalse : false ∈ ⋃ i, (piece i : Set Bool) := hunion.symm ▸ mem_univ false
  have htrue : true ∈ ⋃ i, (piece i : Set Bool) := hunion.symm ▸ mem_univ true
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp hfalse
  obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp htrue
  have h1 : elem i₁ • false = true :=
    mem_singleton_iff.mp (hsub i₁ ⟨false, hi₁, rfl⟩)
  have h2 : elem i₂ • true = true :=
    mem_singleton_iff.mp (hsub i₂ ⟨true, hi₂, rfl⟩)
  by_cases hij : i₁ = i₂
  · subst hij
    exact Bool.false_ne_true (smul_left_cancel (elem i₁) (h1.trans h2.symm))
  · exact Set.disjoint_left.mp (hdisjImg hij) ⟨false, hi₁, h1⟩ ⟨true, hi₂, h2⟩

/-- Dynamical subequivalence of clopen sets is reflexive. -/
theorem DynamicallySubequiv.refl (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (A : Clopens X) :
    DynamicallySubequiv G A A :=
  ⟨1, fun _ ↦ A, fun _ ↦ 1,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    iUnion_const (A : Set X),
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun _ ↦ by simp⟩

/-- Dynamical subequivalence of clopen sets is transitive when `G` acts continuously. -/
theorem DynamicallySubequiv.trans {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {A B C : Clopens X}
    (hAB : DynamicallySubequiv G A B) (hBC : DynamicallySubequiv G B C) :
    DynamicallySubequiv G A C := by
  obtain ⟨r, pieceA, elemA, hdisjA, hunionA, hdisjImgA, hsubB⟩ := hAB
  obtain ⟨s, pieceB, elemB, hdisjB, hunionB, hdisjImgB, hsubC⟩ := hBC
  let e : Fin (r * s) ≃ Fin r × Fin s := finProdFinEquiv.symm
  let pieceAC : Fin (r * s) → Clopens X := fun k ↦
    let p := e k
    pieceA p.1 ⊓ ⟨(elemA p.1)⁻¹ • (pieceB p.2 : Set X),
      ⟨(pieceB p.2).isClosed.smul _, (pieceB p.2).isOpen.smul _⟩⟩
  let elemAC : Fin (r * s) → G := fun k ↦
    let p := e k
    elemB p.2 * elemA p.1
  have hcoe (k : Fin (r * s)) :
      (pieceAC k : Set X) =
        (pieceA (e k).1 : Set X) ∩ (elemA (e k).1)⁻¹ • (pieceB (e k).2 : Set X) :=
    rfl
  have himg (k : Fin (r * s)) :
      elemAC k • (pieceAC k : Set X) =
        elemB (e k).2 • (elemA (e k).1 • (pieceA (e k).1 : Set X) ∩ (pieceB (e k).2 : Set X)) := by
    dsimp only [elemAC]
    rw [hcoe, mul_smul, Set.smul_set_inter, smul_inv_smul]
  have hdisj_smul (g : G) {S T : Set X} (hST : Disjoint S T) : Disjoint (g • S) (g • T) := by
    rw [Set.disjoint_left] at hST ⊢
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hST hx (smul_left_cancel g hxy ▸ hy)
  refine ⟨r * s, pieceAC, elemAC, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    have hp : e k₁ ≠ e k₂ := fun h ↦ hk (e.injective h)
    change Disjoint (pieceAC k₁ : Set X) (pieceAC k₂ : Set X)
    rw [hcoe, hcoe]
    by_cases h1 : (e k₁).1 = (e k₂).1
    · have h2 : (e k₁).2 ≠ (e k₂).2 := fun h ↦ hp (Prod.ext h1 h)
      refine Disjoint.mono inter_subset_right inter_subset_right ?_
      rw [h1]
      exact hdisj_smul _ (hdisjB h2)
    · exact Disjoint.mono inter_subset_left inter_subset_left (hdisjA h1)
  · ext x
    simp only [mem_iUnion, hcoe, mem_inter_iff]
    constructor
    · rintro ⟨k, hx1, _⟩
      rw [← hunionA, mem_iUnion]
      exact ⟨(e k).1, hx1⟩
    · intro hxA
      rw [← hunionA, mem_iUnion] at hxA
      obtain ⟨i, hxi⟩ := hxA
      have hgxi : elemA i • x ∈ (B : Set X) := hsubB i ⟨x, hxi, rfl⟩
      rw [← hunionB, mem_iUnion] at hgxi
      obtain ⟨j, hj⟩ := hgxi
      refine ⟨e.symm (i, j), ?_⟩
      simp only [Equiv.apply_symm_apply]
      refine ⟨hxi, ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
      exact hj
  · intro k₁ k₂ hk
    have hp : e k₁ ≠ e k₂ := fun h ↦ hk (e.injective h)
    change Disjoint (elemAC k₁ • (pieceAC k₁ : Set X)) (elemAC k₂ • (pieceAC k₂ : Set X))
    rw [himg, himg]
    by_cases h2 : (e k₁).2 = (e k₂).2
    · have h1 : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hp (Prod.ext h h2)
      rw [h2]
      exact hdisj_smul _ (Disjoint.mono inter_subset_left inter_subset_left (hdisjImgA h1))
    · refine Disjoint.mono ?_ ?_ (hdisjImgB h2)
      · rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
  · intro k
    rw [himg]
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    exact hsubC (e k).2 ⟨y, hy, rfl⟩

/-! ### Kakutani–Rokhlin clopen castle theorem for minimal `ℤ`-systems -/

/-- Any minimal continuous action of `Multiplicative ℤ` on an infinite `T₁` topological space is
free (`IsCancelSMul`). -/
theorem isCancelSMul_multiplicative_int_of_isMinimal {X : Type*} [TopologicalSpace X] [T1Space X]
    [Infinite X] [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
    [IsMinimal (Multiplicative ℤ) X] :
    IsCancelSMul (Multiplicative ℤ) X := by
  classical
  let _ := ‹ContinuousConstSMul (Multiplicative ℤ) X›
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hfix ↦ ?_
  by_contra hne
  have hn0 : g.toAdd ≠ 0 := fun h0 ↦ hne (Multiplicative.toAdd.injective (by simpa using h0))
  let p : ℕ := g.toAdd.natAbs
  have hp : 0 < p := Int.natAbs_pos.mpr hn0
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hpfix : Multiplicative.ofAdd (p : ℤ) • x = x := by
    rcases Int.natAbs_eq g.toAdd with h | h
    · have h1 : Multiplicative.ofAdd (p : ℤ) = g :=
        Multiplicative.toAdd.injective (by dsimp [p]; omega)
      rwa [h1]
    · have h1 : Multiplicative.ofAdd (p : ℤ) = g⁻¹ :=
        Multiplicative.toAdd.injective (by simp only [toAdd_ofAdd, toAdd_inv, p]; omega)
      rw [h1, inv_smul_eq_iff, hfix]
  let S : Finset X := (Finset.range p).image (fun j : ℕ ↦ Multiplicative.ofAdd (j : ℤ) • x)
  have hxS : x ∈ (S : Set X) := by
    simp only [S, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨0, hp, by simp⟩
  have hmul : ∀ q : ℤ, Multiplicative.ofAdd ((p : ℤ) * q) • x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.mul_add, Int.mul_one, add_comm, ofAdd_add, mul_smul, ih, hpfix]
    | pred k ih =>
      rw [Int.mul_sub, Int.mul_one, sub_eq_neg_add, ofAdd_add, mul_smul, ih, ofAdd_neg,
        inv_smul_eq_iff, hpfix]
  have hmod : ∀ m : ℤ, Multiplicative.ofAdd m • x = Multiplicative.ofAdd (m % (p : ℤ)) • x := by
    intro m
    have hdiv : m = (p : ℤ) * (m / (p : ℤ)) + m % (p : ℤ) := (Int.mul_ediv_add_emod m p).symm
    conv_lhs => rw [hdiv, add_comm, ofAdd_add, mul_smul, hmul]
  have hinv : ∀ γ : Multiplicative ℤ, γ • (S : Set X) ⊆ (S : Set X) := by
    rintro γ _ ⟨y, hy, rfl⟩
    simp only [S, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hy ⊢
    obtain ⟨j, _, rfl⟩ := hy
    rw [← mul_smul, ← ofAdd_toAdd γ, ← ofAdd_add, hmod]
    have hrem_nonneg : 0 ≤ (γ.toAdd + (j : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
    have hrem_lt : (γ.toAdd + (j : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
    refine ⟨((γ.toAdd + (j : ℤ)) % (p : ℤ)).toNat, by omega, ?_⟩
    congr 2
    omega
  rcases eq_empty_or_univ_of_smul_invariant_closed (Multiplicative ℤ) S.finite_toSet.isClosed hinv
    with hemp | huniv
  · exact Set.notMem_empty x (hemp ▸ hxS)
  · exact Set.infinite_univ (huniv ▸ S.finite_toSet)

section KakutaniRokhlinHelpers

private lemma exists_clopen_disjoint_iterates {X : Type*} [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [Infinite X] [MulAction (Multiplicative ℤ) X]
    [ContinuousConstSMul (Multiplicative ℤ) X] [IsMinimal (Multiplicative ℤ) X] (N : ℕ) :
    ∃ V : Clopens X, (V : Set X).Nonempty ∧
      ∀ ⦃i j : ℕ⦄, i < N → j < N → i ≠ j →
        Disjoint (Multiplicative.ofAdd (i : ℤ) • (V : Set X))
          (Multiplicative.ofAdd (j : ℤ) • (V : Set X)) := by
  have : IsCancelSMul (Multiplicative ℤ) X := isCancelSMul_multiplicative_int_of_isMinimal
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let F : Set X := (fun j : Fin N ↦ Multiplicative.ofAdd (j.val : ℤ) • x₀) '' Set.univ
  obtain ⟨W, hWopen, hWdisj⟩ := (Set.toFinite F).t2_separation
  let U : Set X := ⋂ j : Fin N,
    Multiplicative.ofAdd (-(j.val : ℤ)) • W (Multiplicative.ofAdd (j.val : ℤ) • x₀)
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun j ↦ (hWopen _).2.smul _
  have hx₀U : x₀ ∈ U := by
    rw [mem_iInter]
    intro j
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg]
    exact (hWopen _).1
  obtain ⟨Vset, hVclopen, hx₀V, hVU⟩ := exists_isClopen_mem_of_isOpen hUopen hx₀U
  refine ⟨⟨Vset, hVclopen⟩, ⟨x₀, hx₀V⟩, fun i j hi hj hij ↦ ?_⟩
  have hsub (m : ℕ) (hm : m < N) :
      Multiplicative.ofAdd (m : ℤ) • Vset ⊆ W (Multiplicative.ofAdd (m : ℤ) • x₀) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvU := mem_iInter.mp (hVU hv) ⟨m, hm⟩
    rwa [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg] at hvU
  refine Disjoint.mono (hsub i hi) (hsub j hj) (hWdisj ?_ ?_ ?_)
  · exact ⟨⟨i, hi⟩, trivial, rfl⟩
  · exact ⟨⟨j, hj⟩, trivial, rfl⟩
  · intro heq
    have h2 := IsCancelSMul.right_cancel _ _ _ heq
    have h3 : (i : ℤ) = (j : ℤ) := Multiplicative.ofAdd.injective h2
    omega

private lemma exists_pos_iterate_mem_of_isOpen {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
    [IsMinimal (Multiplicative ℤ) X] {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty)
    (e : ℤ) (he : e = 1 ∨ e = -1) (y : X) :
    ∃ k : ℕ, 1 ≤ k ∧ Multiplicative.ofAdd ((k : ℤ) * e) • y ∈ U := by
  let T : ℕ → Set X := fun r ↦
    closure ((fun m : ℕ ↦ Multiplicative.ofAdd (((m + r + 1 : ℕ) : ℤ) * e) • y) '' Set.univ)
  have hTanti : ∀ r, T (r + 1) ⊆ T r := by
    intro r
    refine closure_mono ?_
    rintro _ ⟨m, -, rfl⟩
    refine ⟨m + 1, trivial, ?_⟩
    dsimp only
    have hidx : m + 1 + r + 1 = m + (r + 1) + 1 := by omega
    rw [hidx]
  have hTne : ∀ r, (T r).Nonempty := fun _ ↦ (Set.univ_nonempty.image _).closure
  have hTcl : ∀ r, IsClosed (T r) := fun _ ↦ isClosed_closure
  have hLne : (⋂ r, T r).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hTanti hTne
      (hTcl 0).isCompact hTcl
  have hTshift : ∀ r, Multiplicative.ofAdd e • T r = T (r + 1) := by
    intro r
    dsimp only [T]
    rw [← closure_smul]
    congr 1
    ext z
    simp only [mem_smul_set, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      rw [← mul_smul, ← ofAdd_add]
      congr 2
      rcases he with rfl | rfl <;> push_cast <;> omega
    · rintro ⟨m, rfl⟩
      refine ⟨_, ⟨m, rfl⟩, ?_⟩
      rw [← mul_smul, ← ofAdd_add]
      congr 2
      rcases he with rfl | rfl <;> push_cast <;> omega
  have hLinv : ∀ g : Multiplicative ℤ, g • (⋂ r, T r) ⊆ ⋂ r, T r := by
    have hstep1 : Multiplicative.ofAdd e • (⋂ r, T r) ⊆ ⋂ r, T r := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_iInter] at hz ⊢
      intro r
      rcases r with _ | r
      · exact hTanti 0 (hTshift 0 ▸ ⟨z, hz 0, rfl⟩)
      · exact hTshift r ▸ ⟨z, hz r, rfl⟩
    have hstep2 : Multiplicative.ofAdd (-e) • (⋂ r, T r) ⊆ ⋂ r, T r := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_iInter] at hz ⊢
      intro r
      have hzr1 : z ∈ Multiplicative.ofAdd e • T r := by
        rw [hTshift r]
        exact hz (r + 1)
      rcases hzr1 with ⟨w, hw, rfl⟩
      dsimp only
      rwa [← mul_smul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, one_smul]
    intro g
    have hgen : ∀ n : ℤ, Multiplicative.ofAdd (n * e) • (⋂ r, T r) ⊆ ⋂ r, T r := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [add_mul, one_mul, add_comm, ofAdd_add, mul_smul]
        exact hstep1 ⟨_, ih ⟨z, hz, rfl⟩, rfl⟩
      | pred k ih =>
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [sub_mul, one_mul, sub_eq_neg_add, ofAdd_add, mul_smul]
        exact hstep2 ⟨_, ih ⟨z, hz, rfl⟩, rfl⟩
    have hg : g = Multiplicative.ofAdd ((g.toAdd * e) * e) := by
      apply Multiplicative.toAdd.injective
      rcases he with rfl | rfl <;> simp
    rw [hg]
    exact hgen (g.toAdd * e)
  have hLcl : IsClosed (⋂ r, T r) := isClosed_iInter hTcl
  have hLuniv : (⋂ r, T r) = Set.univ :=
    (eq_empty_or_univ_of_smul_invariant_closed (Multiplicative ℤ) hLcl hLinv).resolve_left
      hLne.ne_empty
  obtain ⟨u, huU⟩ := hUne
  have huT0 : u ∈ T 0 := mem_iInter.mp (hLuniv ▸ mem_univ u) 0
  rw [mem_closure_iff] at huT0
  obtain ⟨z, hzU, m, -, rfl⟩ := huT0 U hU huU
  exact ⟨m + 1, by omega, by simpa using hzU⟩

private lemma foelner_interval_shape (K : Finset (Multiplicative ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
      IsFoelnerShape K ε ((Finset.range k).map
        ⟨fun j : ℕ ↦ Multiplicative.ofAdd (j : ℤ),
          fun a b h ↦ by simpa using Multiplicative.ofAdd.injective h⟩) := by
  classical
  let emb : ℕ ↪ Multiplicative ℤ :=
    ⟨fun j : ℕ ↦ Multiplicative.ofAdd (j : ℤ),
      fun a b h ↦ by simpa using Multiplicative.ofAdd.injective h⟩
  let R : ℕ := K.sup (fun g ↦ g.toAdd.natAbs)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (R : ℝ)) / ε)
  let N : ℕ := max 1 N₀
  refine ⟨N, le_max_left _ _, fun k hk ↦ ?_⟩
  rw [isFoelnerShape_iff_card_symmDiff]
  intro g hg
  let S := (Finset.range k).map emb
  have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk
  have hkN₀ : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right 1 N₀).trans hk
  have hS_eq : S = (Finset.Icc 0 ((k : ℤ) - 1)).image Multiplicative.ofAdd := by
    ext x
    simp only [S, emb, Finset.mem_map, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(j : ℤ), ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨z, ⟨hz0, hzk⟩, rfl⟩
      refine ⟨z.toNat, by omega, ?_⟩
      change Multiplicative.ofAdd ((z.toNat : ℤ)) = Multiplicative.ofAdd z
      congr 1
      omega
  have hgS_eq : g • S =
      ((Finset.Icc 0 ((k : ℤ) - 1)).image (g.toAdd + ·)).image Multiplicative.ofAdd := by
    rw [hS_eq, Finset.smul_finset_def, Finset.image_image, Finset.image_image]
    refine congrArg (Finset.image · _) (funext fun z ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul, ofAdd_add, ofAdd_toAdd]
  have hcard_symm : ((g • S) ∆ S).card ≤ 2 * g.toAdd.natAbs := by
    rw [hgS_eq, hS_eq, ← Finset.image_symmDiff _ _ Multiplicative.ofAdd.injective,
      Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
    exact Int.card_image_add_left_Icc_symmDiff_le g.toAdd 0 ((k : ℤ) - 1)
  have hgR : g.toAdd.natAbs ≤ R :=
    Finset.le_sup (f := fun x : Multiplicative ℤ ↦ x.toAdd.natAbs) hg
  have hcard_S : S.card = k := by simp [S]
  have hbound_nat : ((g • S) ∆ S).card ≤ 2 * R := hcard_symm.trans (Nat.mul_le_mul_left 2 hgR)
  have hbound_real : (((g • S) ∆ S).card : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hbound_nat
  have hlt1 : 2 * (R : ℝ) < ε * (N₀ : ℝ) := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).mp hN₀
  have hle2 : ε * (N₀ : ℝ) ≤ ε * (k : ℝ) := mul_le_mul_of_nonneg_left hkN₀ hε.le
  change (((((g • S) ∆ S).card : ℕ) : ℝ)) < ε * (S.card : ℝ)
  rw [hcard_S]
  exact hbound_real.trans_lt (hlt1.trans_le hle2)

private lemma exists_bounded_return_of_isMinimal {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
    [IsMinimal (Multiplicative ℤ) X] (N : ℕ) (V : Clopens X) (hVne : (V : Set X).Nonempty) :
    ∃ M : ℕ,
      (∀ y : X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ Multiplicative.ofAdd (k : ℤ) • y ∈ (V : Set X)) ∧
      (∀ z : X, ∃ r : ℕ, 1 ≤ r ∧ r ≤ M ∧ Multiplicative.ofAdd (-(r : ℤ)) • z ∈ (V : Set X)) := by
  classical
  have hcov1 : (Set.univ : Set X) ⊆
      ⋃ k : {k : ℕ // 1 ≤ k}, Multiplicative.ofAdd (-(k.val : ℤ)) • (V : Set X) := by
    intro y _
    obtain ⟨k, hk1, hky⟩ :=
      exists_pos_iterate_mem_of_isOpen V.isOpen hVne 1 (Or.inl rfl) y
    rw [mem_iUnion]
    refine ⟨⟨k, hk1⟩, ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg]
    simpa using hky
  have hcov2 : (Set.univ : Set X) ⊆
      ⋃ k : {k : ℕ // 1 ≤ k}, Multiplicative.ofAdd (k.val : ℤ) • (V : Set X) := by
    intro y _
    obtain ⟨k, hk1, hky⟩ :=
      exists_pos_iterate_mem_of_isOpen V.isOpen hVne (-1) (Or.inr rfl) y
    rw [mem_iUnion]
    refine ⟨⟨k, hk1⟩, ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg]
    simpa using hky
  obtain ⟨I1, hI1⟩ := isCompact_univ.elim_finite_subcover _
    (fun k : {k : ℕ // 1 ≤ k} ↦ V.isOpen.smul _) hcov1
  obtain ⟨I2, hI2⟩ := isCompact_univ.elim_finite_subcover _
    (fun k : {k : ℕ // 1 ≤ k} ↦ V.isOpen.smul _) hcov2
  refine ⟨max N (max (I1.sup Subtype.val) (I2.sup Subtype.val)), ?_, ?_⟩
  · intro y
    have hy := hI1 (mem_univ y)
    rw [mem_iUnion₂] at hy
    obtain ⟨k, hkI1, hky⟩ := hy
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg] at hky
    exact ⟨k.val, k.property,
      (Finset.le_sup (f := Subtype.val) hkI1).trans ((le_max_left _ _).trans (le_max_right _ _)),
      hky⟩
  · intro z
    have hz := hI2 (mem_univ z)
    rw [mem_iUnion₂] at hz
    obtain ⟨r, hrI2, hrz⟩ := hz
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg] at hrz
    exact ⟨r.val, r.property,
      (Finset.le_sup (f := Subtype.val) hrI2).trans ((le_max_right _ _).trans (le_max_right _ _)),
      hrz⟩

end KakutaniRokhlinHelpers

section KakutaniRokhlin
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [Infinite X] [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
  [IsMinimal (Multiplicative ℤ) X]

/-- **Kakutani–Rokhlin Clopen Castle Theorem**: for any minimal continuous `ℤ`-action on an
infinite compact Hausdorff zero-dimensional space `X` and any `N ≥ 1`, `X` admits a clopen castle
partition into interval towers `{0, 1, …, k_i - 1}` of heights `k_i ≥ N`. -/
theorem exists_interval_clopenCastle_of_isMinimal (N : ℕ) (hN : 1 ≤ N) :
    ∃ (C : ClopenCastle (Multiplicative ℤ) X) (heights : Fin C.numTowers → ℕ),
      (∀ i, N ≤ heights i) ∧
      (∀ i, (C.tower i).shape = (Finset.range (heights i)).map
        ⟨fun j : ℕ ↦ Multiplicative.ofAdd (j : ℤ),
          fun a b h ↦ by simpa using Multiplicative.ofAdd.injective h⟩) := by
  classical
  obtain ⟨V, hVne, hVdisj⟩ := exists_clopen_disjoint_iterates (X := X) N
  obtain ⟨M, hM_fwd, hM_bwd⟩ := exists_bounded_return_of_isMinimal N V hVne
  let shiftNeg (j : ℕ) : Clopens X :=
    ⟨Multiplicative.ofAdd (-(j : ℤ)) • (V : Set X), ⟨V.isClosed.smul _, V.isOpen.smul _⟩⟩
  let W (k : ℕ) : Clopens X := (V ⊓ shiftNeg k) \ ((Finset.Ico 1 k).sup shiftNeg)
  have hmem_shiftNeg (j : ℕ) (x : X) :
      x ∈ (shiftNeg j : Set X) ↔ Multiplicative.ofAdd (j : ℤ) • x ∈ (V : Set X) := by
    change x ∈ Multiplicative.ofAdd (-(j : ℤ)) • (V : Set X) ↔ _
    rw [mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg]
  have hmem_W (k : ℕ) (x : X) :
      x ∈ (W k : Set X) ↔ x ∈ (V : Set X) ∧ Multiplicative.ofAdd (k : ℤ) • x ∈ (V : Set X) ∧
        ∀ j : ℕ, 1 ≤ j → j < k → Multiplicative.ofAdd (j : ℤ) • x ∉ (V : Set X) := by
    simp only [W, Clopens.coe_sdiff, Clopens.coe_inf, Clopens.coe_finset_sup, mem_sdiff,
      mem_inter_iff, mem_iUnion, Finset.mem_Ico, not_exists, hmem_shiftNeg]
    tauto
  have hno_early (x : X) (hxV : x ∈ (V : Set X)) (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) :
      Multiplicative.ofAdd (j : ℤ) • x ∉ (V : Set X) := by
    intro hjxV
    have hdisj := hVdisj (Nat.lt_of_lt_of_le (by omega : 0 < 1) hN) hjN (by omega)
    have hx0 : Multiplicative.ofAdd (j : ℤ) • x ∈ Multiplicative.ofAdd (0 : ℤ) • (V : Set X) := by
      simpa using hjxV
    exact Set.disjoint_left.mp hdisj hx0 ⟨x, hxV, rfl⟩
  have hV_decomp (x : X) (hxV : x ∈ (V : Set X)) :
      ∃ k : ℕ, N ≤ k ∧ k ≤ M ∧ x ∈ (W k : Set X) := by
    have hex := hM_fwd x
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    have hk₀_min := fun j (hj : j < k₀) ↦ Nat.find_min hex hj
    have hk₀N : N ≤ k₀ := by
      by_contra hlt
      exact hno_early x hxV k₀ hk₀_spec.1 (by omega) hk₀_spec.2.2
    refine ⟨k₀, hk₀N, hk₀_spec.2.1, (hmem_W k₀ x).mpr ⟨hxV, hk₀_spec.2.2, fun j hj1 hjk hjV ↦ ?_⟩⟩
    exact hk₀_min j hjk ⟨hj1, by omega, hjV⟩
  have htrans_eq {k ℓ s t : ℕ} {x y : X} (hx : x ∈ (W k : Set X)) (hy : y ∈ (W ℓ : Set X))
      (hs : s < k) (ht : t < ℓ)
      (heq : Multiplicative.ofAdd (s : ℤ) • x = Multiplicative.ofAdd (t : ℤ) • y) :
      s = t ∧ x = y ∧ k = ℓ := by
    rw [hmem_W] at hx hy
    have hst : s = t := by
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exfalso
        have h1 : Multiplicative.ofAdd ((t - s : ℕ) : ℤ) • y = x := by
          have hsub : ((t - s : ℕ) : ℤ) = -(s : ℤ) + (t : ℤ) := by omega
          rw [hsub, ofAdd_add, mul_smul, ← heq, ofAdd_neg, inv_smul_smul]
        exact hy.2.2 (t - s) (by omega) (by omega) (h1 ▸ hx.1)
      · rfl
      · exfalso
        have h1 : Multiplicative.ofAdd ((s - t : ℕ) : ℤ) • x = y := by
          have hsub : ((s - t : ℕ) : ℤ) = -(t : ℤ) + (s : ℤ) := by omega
          rw [hsub, ofAdd_add, mul_smul, heq, ofAdd_neg, inv_smul_smul]
        exact hx.2.2 (s - t) (by omega) (by omega) (h1 ▸ hy.1)
    subst hst
    have hxy : x = y := smul_left_cancel _ heq
    subst hxy
    have hkℓ : k = ℓ := by
      rcases lt_trichotomy k ℓ with hlt | rfl | hgt
      · exact False.elim (hy.2.2 k (by omega) hlt hx.2.1)
      · rfl
      · exact False.elim (hx.2.2 ℓ (by omega) hgt hy.2.1)
    exact ⟨rfl, rfl, hkℓ⟩
  let active : Finset ℕ := (Finset.Icc N M).filter (fun k ↦ ((W k : Set X)).Nonempty)
  let emb : ℕ ↪ Multiplicative ℤ :=
    ⟨fun j : ℕ ↦ Multiplicative.ofAdd (j : ℤ),
      fun a b h ↦ by simpa using Multiplicative.ofAdd.injective h⟩
  let e : Fin active.card ≃ {k // k ∈ active} := active.equivFin.symm
  let heights : Fin active.card → ℕ := fun i ↦ (e i).val
  let towerFn : Fin active.card → ClopenTower (Multiplicative ℤ) X := fun i ↦
    { base := W (heights i)
      shape := (Finset.range (heights i)).map emb
      pairwiseDisjoint := by
        intro g₁ hg₁ g₂ hg₂ hgne
        simp only [Finset.coe_map, Finset.coe_range, mem_image, mem_Iio] at hg₁ hg₂
        obtain ⟨s₁, hs₁, rfl⟩ := hg₁
        obtain ⟨s₂, hs₂, rfl⟩ := hg₂
        refine Set.disjoint_left.mpr fun z ⟨x₁, hx₁, hzx₁⟩ ⟨x₂, hx₂, hzx₂⟩ ↦ ?_
        have h := htrans_eq hx₁ hx₂ hs₁ hs₂ (hzx₁.trans hzx₂.symm)
        exact hgne (congrArg emb h.1) }
  let C : ClopenCastle (Multiplicative ℤ) X :=
    { numTowers := active.card
      tower := towerFn
      nonempty_base := fun i ↦ (Finset.mem_filter.mp (e i).property).2
      nonempty_shape := fun i ↦ by
        have hNi : N ≤ heights i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (e i).property).1).1
        exact Finset.Nonempty.map (Finset.nonempty_range_iff.mpr (by omega))
      pairwiseDisjoint_towers := fun i j hij ↦ by
        dsimp only
        rw [ClopenTower.coe_support, ClopenTower.coe_support]
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        rw [mem_iUnion₂] at hz₁ hz₂
        obtain ⟨g₁, hg₁, x₁, hx₁, hzx₁⟩ := hz₁
        obtain ⟨g₂, hg₂, x₂, hx₂, hzx₂⟩ := hz₂
        simp only [towerFn, Finset.mem_map, Finset.mem_range] at hg₁ hg₂
        obtain ⟨s₁, hs₁, rfl⟩ := hg₁
        obtain ⟨s₂, hs₂, rfl⟩ := hg₂
        have h := htrans_eq hx₁ hx₂ hs₁ hs₂ (hzx₁.trans hzx₂.symm)
        exact hij (e.injective (Subtype.ext h.2.2))
      iUnion_support := by
        ext z
        simp only [mem_iUnion, mem_univ, iff_true]
        have hexz : ∃ s : ℕ, Multiplicative.ofAdd (-(s : ℤ)) • z ∈ (V : Set X) := by
          obtain ⟨r, _, _, hrz⟩ := hM_bwd z
          exact ⟨r, hrz⟩
        let s₀ := Nat.find hexz
        have hs₀ := Nat.find_spec hexz
        have hs₀_min := fun t (ht : t < s₀) ↦ Nat.find_min hexz ht
        let x := Multiplicative.ofAdd (-(s₀ : ℤ)) • z
        obtain ⟨k, hkN, hkM, hxWk⟩ := hV_decomp x hs₀
        have hs₀_lt_k : s₀ < k := by
          by_contra hge
          have hkxV : Multiplicative.ofAdd (k : ℤ) • x ∈ (V : Set X) := ((hmem_W k x).mp hxWk).2.1
          have hsub : Multiplicative.ofAdd (k : ℤ) • x =
              Multiplicative.ofAdd (-((s₀ - k : ℕ) : ℤ)) • z := by
            dsimp only [x]
            rw [← mul_smul, ← ofAdd_add]
            congr 2
            omega
          rw [hsub] at hkxV
          exact hs₀_min (s₀ - k) (by omega) hkxV
        have hk_act : k ∈ active :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkN, hkM⟩, ⟨x, hxWk⟩⟩
        let i : Fin active.card := e.symm ⟨k, hk_act⟩
        have hi_eq : heights i = k := by simp [heights, i]
        refine ⟨i, ?_⟩
        rw [ClopenTower.coe_support, mem_iUnion₂]
        refine ⟨emb s₀, ?_, x, ?_, ?_⟩
        · simp only [towerFn, hi_eq, Finset.mem_map, Finset.mem_range]
          exact ⟨s₀, hs₀_lt_k, rfl⟩
        · simpa [towerFn, hi_eq] using hxWk
        · change Multiplicative.ofAdd (s₀ : ℤ) • (Multiplicative.ofAdd (-(s₀ : ℤ)) • z) = z
          rw [← mul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul] }
  exact ⟨C, heights, fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (e i).property).1).1,
    fun _ ↦ rfl⟩

/-- Every minimal continuous `ℤ`-action on an infinite compact Hausdorff zero-dimensional space
satisfies exact clopen almost finiteness. -/
theorem isAlmostFinite_multiplicative_int_of_isMinimal : IsAlmostFinite (Multiplicative ℤ) X := by
  refine ⟨fun K {ε} hε ↦ ?_⟩
  obtain ⟨N, hN1, hFoelner⟩ := foelner_interval_shape K hε
  obtain ⟨C, heights, hheights, hshapes⟩ := exists_interval_clopenCastle_of_isMinimal (X := X) N hN1
  refine ⟨C, fun i ↦ ?_⟩
  rw [hshapes i]
  exact hFoelner (heights i) (hheights i)

/-- Typeclass instance of exact clopen almost finiteness for minimal `ℤ`-actions on infinite
compact Hausdorff zero-dimensional spaces. -/
instance instIsAlmostFiniteMultiplicativeIntOfIsMinimal : IsAlmostFinite (Multiplicative ℤ) X :=
  isAlmostFinite_multiplicative_int_of_isMinimal

end KakutaniRokhlin

end MulAction
