module

public import PaperLib.Combinatorics.Matroid.Amalgam
public import TauCeti.Order.Lattice.Submodular
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Measurable Partitions, Set-Function Couplings, and Matroid Products

This module develops the foundational universe-polymorphic theory of product fibers and slices,
modular weight sums, finite and set-algebraic set-function classes (polymatroid, $k$-polymatroid,
supermodular, modular, $k$-alternating, coverage, and Ingleton-type functions), set-function
couplings and tensor products, matroid couplings, matroid tensor products, free matroid amalgams,
product set algebras, finite measurable partitions, quotient set functions, multi-factor couplings,
and bimeasurable set-function isomorphisms. All declarations and proofs use standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 1 (Product Fibers, Slices, and Coordinate Projections)**: `xFiber`, `yFiber`,
  `xSlice`, `ySlice`, `proj₁`, `proj₂` together with membership, preimage, Boolean, monotonicity,
  and rectangle evaluation lemmas.
* **Section 2 (Modular Weight Sums)**: `weightSum` for `μ : S → ℝ` on a `Fintype S`, with empty,
  universal, singleton, finite-subset, disjoint union, modularity (`weightSum_inter_add_union`),
  nonnegativity, monotonicity, and `TauCeti.IsSubmodular` lemmas.
* **Section 3 (Finite Set-Function Classes and Couplings)**: `IsNormalized`, `IsSupermodular`,
  `IsModularSetFn`, `IsPolymatroidSetFn`, `IsKPolymatroidSetFn`, `IsIntValued`,
  `posBasePolyhedron`, `IsCoupling`, `IsTensorProduct`, `SatisfiesIngletonSetFn`,
  `SatisfiesDisjointIngleton`, `kAltSum`, `SatisfiesKAlt`, `IsKAlternating`, `IsCoverageFn`,
  and `extremalCoverage`.
* **Section 4 (Matroid Couplings, Tensor Products, and Free Amalgams)**: `IsMatroidCoupling`,
  `IsMatroidCoupling.finite`, `IsMatroidTensorProduct`,
  `IsMatroidTensorProduct.isMatroidCoupling`, and `IsFreeAmalgam`.
* **Section 5 (Set Algebras, Product Algebras, Measurable Partitions, and Quotients)**:
  `isSetAlgebra_univ`, `prodSetAlgebra`, `isSetAlgebra_prodSetAlgebra`, `prod_mem_prodSetAlgebra`,
  `IsSetAlgMonotone`, `IsSetAlgSubmodular`, `IsSetAlgPolymatroid`, `SatisfiesSetAlgKAlt`,
  `IsSetAlgCoverage`, `IsSetAlgCoupling`, `MeasurablePartition`, `MeasurablePartition.biUnion_mem`,
  `MeasurablePartition.exists_mem`, `MeasurablePartition.part_eq`, `quotientSetFn`,
  `IsMultiCoupling`, and `IsIsoSetFn`.
* **Section 6 (Non-Vacuity Witnesses)**: `exists_measurablePartition_quotient_fin_two`,
  `exists_polymatroidSetFn_tensorProduct`, and `exists_matroidTensorProduct_freeOn`.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, et al., *Matroid
  products via submodular coupling*, arXiv:2411.02197 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matroid

open Set Function MeasureTheory

/-! ### 1. Product Fibers, Slices, and Coordinate Projections -/

section Fibers
variable {S₁ S₂ : Type*}

/-- The $x$-fiber $Z_x = Z \cap (\{x\} \times S_2)$ of a subset $Z \subseteq S_1 \times S_2$. -/
def xFiber (Z : Set (S₁ × S₂)) (x : S₁) : Set (S₁ × S₂) :=
  Z ∩ ({x} ×ˢ univ)

lemma xFiber_def (Z : Set (S₁ × S₂)) (x : S₁) :
    xFiber Z x = Z ∩ ({x} ×ˢ univ) := by rfl

@[simp, grind =] lemma mem_xFiber_iff {Z : Set (S₁ × S₂)} {x : S₁} {p : S₁ × S₂} :
    p ∈ xFiber Z x ↔ p ∈ Z ∧ p.1 = x := by
  simp [xFiber_def]

/-- The $y$-fiber $Z^y = Z \cap (S_1 \times \{y\})$ of a subset $Z \subseteq S_1 \times S_2$. -/
def yFiber (Z : Set (S₁ × S₂)) (y : S₂) : Set (S₁ × S₂) :=
  Z ∩ (univ ×ˢ {y})

lemma yFiber_def (Z : Set (S₁ × S₂)) (y : S₂) :
    yFiber Z y = Z ∩ (univ ×ˢ {y}) := by rfl

@[simp, grind =] lemma mem_yFiber_iff {Z : Set (S₁ × S₂)} {y : S₂} {p : S₁ × S₂} :
    p ∈ yFiber Z y ↔ p ∈ Z ∧ p.2 = y := by
  simp [yFiber_def]

/-- The projected $x$-slice $\pi_2(Z_x) = \{y \in S_2 \mid (x, y) \in Z\}$. -/
def xSlice (Z : Set (S₁ × S₂)) (x : S₁) : Set S₂ :=
  Prod.snd '' xFiber Z x

lemma xSlice_def (Z : Set (S₁ × S₂)) (x : S₁) :
    xSlice Z x = Prod.snd '' xFiber Z x := by rfl

@[simp, grind =] lemma mem_xSlice_iff {Z : Set (S₁ × S₂)} {x : S₁} {y : S₂} :
    y ∈ xSlice Z x ↔ (x, y) ∈ Z := by
  simp [xSlice_def]

lemma xSlice_eq_preimage (Z : Set (S₁ × S₂)) (x : S₁) :
    xSlice Z x = Prod.mk x ⁻¹' Z := by
  ext y; simp

@[simp] lemma xSlice_empty (x : S₁) : xSlice (∅ : Set (S₁ × S₂)) x = ∅ := by
  ext y; simp

@[simp] lemma xSlice_univ (x : S₁) : xSlice (univ : Set (S₁ × S₂)) x = univ := by
  ext y; simp

@[simp] lemma xSlice_inter (X Y : Set (S₁ × S₂)) (x : S₁) :
    xSlice (X ∩ Y) x = xSlice X x ∩ xSlice Y x := by
  ext y; simp

@[simp] lemma xSlice_union (X Y : Set (S₁ × S₂)) (x : S₁) :
    xSlice (X ∪ Y) x = xSlice X x ∪ xSlice Y x := by
  ext y; simp

lemma xSlice_mono {X Y : Set (S₁ × S₂)} (h : X ⊆ Y) (x : S₁) :
    xSlice X x ⊆ xSlice Y x :=
  fun _ hy ↦ mem_xSlice_iff.mpr (h (mem_xSlice_iff.mp hy))

lemma xSlice_prod_of_mem {Y₁ : Set S₁} {Y₂ : Set S₂} {x : S₁} (hx : x ∈ Y₁) :
    xSlice (Y₁ ×ˢ Y₂) x = Y₂ := by
  ext y; simp [hx]

lemma xSlice_prod_of_notMem {Y₁ : Set S₁} {Y₂ : Set S₂} {x : S₁} (hx : x ∉ Y₁) :
    xSlice (Y₁ ×ˢ Y₂) x = ∅ := by
  ext y; simp [hx]

/-- The projected $y$-slice $\pi_1(Z^y) = \{x \in S_1 \mid (x, y) \in Z\}$. -/
def ySlice (Z : Set (S₁ × S₂)) (y : S₂) : Set S₁ :=
  Prod.fst '' yFiber Z y

lemma ySlice_def (Z : Set (S₁ × S₂)) (y : S₂) :
    ySlice Z y = Prod.fst '' yFiber Z y := by rfl

@[simp, grind =] lemma mem_ySlice_iff {Z : Set (S₁ × S₂)} {y : S₂} {x : S₁} :
    x ∈ ySlice Z y ↔ (x, y) ∈ Z := by
  simp [ySlice_def]

lemma ySlice_eq_preimage (Z : Set (S₁ × S₂)) (y : S₂) :
    ySlice Z y = (fun x ↦ (x, y)) ⁻¹' Z := by
  ext x; simp

@[simp] lemma ySlice_empty (y : S₂) : ySlice (∅ : Set (S₁ × S₂)) y = ∅ := by
  ext x; simp

@[simp] lemma ySlice_univ (y : S₂) : ySlice (univ : Set (S₁ × S₂)) y = univ := by
  ext x; simp

@[simp] lemma ySlice_inter (X Y : Set (S₁ × S₂)) (y : S₂) :
    ySlice (X ∩ Y) y = ySlice X y ∩ ySlice Y y := by
  ext x; simp

@[simp] lemma ySlice_union (X Y : Set (S₁ × S₂)) (y : S₂) :
    ySlice (X ∪ Y) y = ySlice X y ∪ ySlice Y y := by
  ext x; simp

lemma ySlice_mono {X Y : Set (S₁ × S₂)} (h : X ⊆ Y) (y : S₂) :
    ySlice X y ⊆ ySlice Y y :=
  fun _ hx ↦ mem_ySlice_iff.mpr (h (mem_ySlice_iff.mp hx))

lemma ySlice_prod_of_mem {Y₁ : Set S₁} {Y₂ : Set S₂} {y : S₂} (hy : y ∈ Y₂) :
    ySlice (Y₁ ×ˢ Y₂) y = Y₁ := by
  ext x; simp [hy]

lemma ySlice_prod_of_notMem {Y₁ : Set S₁} {Y₂ : Set S₂} {y : S₂} (hy : y ∉ Y₂) :
    ySlice (Y₁ ×ˢ Y₂) y = ∅ := by
  ext x; simp [hy]

/-- First coordinate projection $\pi_1(Z) = \{x \in S_1 \mid Z_x \neq \emptyset\}$. -/
def proj₁ (Z : Set (S₁ × S₂)) : Set S₁ :=
  {x : S₁ | (xFiber Z x).Nonempty}

lemma proj₁_def (Z : Set (S₁ × S₂)) :
    proj₁ Z = {x : S₁ | (xFiber Z x).Nonempty} := by rfl

@[simp, grind =] lemma mem_proj₁_iff {Z : Set (S₁ × S₂)} {x : S₁} :
    x ∈ proj₁ Z ↔ ∃ y : S₂, (x, y) ∈ Z := by
  simp only [proj₁_def, Set.Nonempty, Prod.exists, mem_ofPred_eq, mem_xFiber_iff]
  exact ⟨fun ⟨a, b, hp, heq⟩ ↦ ⟨b, heq ▸ hp⟩, fun ⟨y, hy⟩ ↦ ⟨x, y, hy, rfl⟩⟩

lemma proj₁_eq_fst_image (Z : Set (S₁ × S₂)) : proj₁ Z = Prod.fst '' Z := by
  ext x; simp

/-- Second coordinate projection $\pi_2(Z) = \{y \in S_2 \mid Z^y \neq \emptyset\}$. -/
def proj₂ (Z : Set (S₁ × S₂)) : Set S₂ :=
  {y : S₂ | (yFiber Z y).Nonempty}

lemma proj₂_def (Z : Set (S₁ × S₂)) :
    proj₂ Z = {y : S₂ | (yFiber Z y).Nonempty} := by rfl

@[simp, grind =] lemma mem_proj₂_iff {Z : Set (S₁ × S₂)} {y : S₂} :
    y ∈ proj₂ Z ↔ ∃ x : S₁, (x, y) ∈ Z := by
  simp only [proj₂_def, Set.Nonempty, Prod.exists, mem_ofPred_eq, mem_yFiber_iff]
  exact ⟨fun ⟨a, b, hp, heq⟩ ↦ ⟨a, heq ▸ hp⟩, fun ⟨x, hx⟩ ↦ ⟨x, y, hx, rfl⟩⟩

lemma proj₂_eq_snd_image (Z : Set (S₁ × S₂)) : proj₂ Z = Prod.snd '' Z := by
  ext y; simp

end Fibers

/-! ### 2. Modular Weight Sums -/

section WeightSum
variable {S : Type*} [Fintype S]

/-- Modular set function $\mu(X) = \sum_{x \in X} \mu(x)$ computed by summing over $S$. -/
noncomputable def weightSum (μ : S → ℝ) (X : Set S) : ℝ :=
  ∑ e : S, X.indicator μ e

lemma weightSum_def (μ : S → ℝ) (X : Set S) :
    weightSum μ X = ∑ e : S, X.indicator μ e := by rfl

@[simp] lemma weightSum_empty (μ : S → ℝ) : weightSum μ ∅ = 0 := by
  simp [weightSum_def]

@[simp] lemma weightSum_univ (μ : S → ℝ) : weightSum μ univ = ∑ e : S, μ e := by
  simp [weightSum_def]

@[simp] lemma weightSum_singleton (μ : S → ℝ) (x : S) : weightSum μ {x} = μ x := by
  classical
  simp [weightSum_def, indicator_apply]

lemma weightSum_coe_finset (μ : S → ℝ) (A : Finset S) :
    weightSum μ (A : Set S) = ∑ e ∈ A, μ e := by
  classical
  simp [weightSum_def, indicator, Finset.sum_ite_mem]

lemma weightSum_union_disjoint (μ : S → ℝ) {X Y : Set S} (h : Disjoint X Y) :
    weightSum μ (X ∪ Y) = weightSum μ X + weightSum μ Y := by
  simp [weightSum_def, indicator_union_of_disjoint h, Finset.sum_add_distrib]

lemma weightSum_inter_add_union (μ : S → ℝ) (X Y : Set S) :
    weightSum μ (X ∩ Y) + weightSum μ (X ∪ Y) = weightSum μ X + weightSum μ Y := by
  simp only [weightSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases heX : e ∈ X <;> by_cases heY : e ∈ Y <;> simp [heX, heY, add_comm]

lemma weightSum_nonneg {μ : S → ℝ} (hμ : ∀ e, 0 ≤ μ e) (X : Set S) :
    0 ≤ weightSum μ X := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  by_cases he : e ∈ X <;> simp [he, hμ e]

lemma weightSum_mono {μ : S → ℝ} (hμ : ∀ e, 0 ≤ μ e) {X Y : Set S} (hXY : X ⊆ Y) :
    weightSum μ X ≤ weightSum μ Y := by
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ X
  · simp [he, hXY he]
  · by_cases heY : e ∈ Y <;> simp [he, heY, hμ e]

lemma isSubmodular_weightSum (μ : S → ℝ) : TauCeti.IsSubmodular (weightSum μ) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  exact (add_comm (weightSum μ (X ∩ Y)) (weightSum μ (X ∪ Y))).symm.trans_le
    (weightSum_inter_add_union μ X Y).le

end WeightSum

/-! ### 3. Finite Set-Function Classes, Couplings, and Coverage Functions -/

section FiniteSetFunctions
universe u
variable {S S₁ S₂ : Type*}

/-- A set function $\varphi \colon 2^S \to \mathbb{R}$ is *normalized* if $\varphi(S) = 1$. -/
def IsNormalized (φ : Set S → ℝ) : Prop :=
  φ univ = 1

@[simp, grind =] lemma isNormalized_iff {φ : Set S → ℝ} :
    IsNormalized φ ↔ φ univ = 1 := by rfl

/-- A set function $\varphi$ is *supermodular* if $-\varphi$ is submodular. -/
def IsSupermodular (φ : Set S → ℝ) : Prop :=
  TauCeti.IsSubmodular (-φ)

@[simp, grind =] lemma isSupermodular_iff {φ : Set S → ℝ} :
    IsSupermodular φ ↔ ∀ X Y : Set S, φ X + φ Y ≤ φ (X ∪ Y) + φ (X ∩ Y) := by
  rw [IsSupermodular, TauCeti.isSubmodular_def]
  refine forall₂_congr fun X Y ↦ ?_
  simp only [Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A set function $\varphi$ is *modular* if it is both submodular and supermodular. -/
def IsModularSetFn (φ : Set S → ℝ) : Prop :=
  TauCeti.IsSubmodular φ ∧ IsSupermodular φ

@[simp, grind =] lemma isModularSetFn_iff {φ : Set S → ℝ} :
    IsModularSetFn φ ↔
      ∀ X Y : Set S, φ (X ∪ Y) + φ (X ∩ Y) = φ X + φ Y := by
  rw [IsModularSetFn, TauCeti.isSubmodular_def, isSupermodular_iff]
  exact ⟨fun ⟨h1, h2⟩ X Y ↦ le_antisymm (h1 X Y) (h2 X Y),
    fun h ↦ ⟨fun X Y ↦ (h X Y).le, fun X Y ↦ (h X Y).ge⟩⟩

/-- A set function $\varphi \colon 2^S \to \mathbb{R}_+$ is a *polymatroid function* if
$\varphi(\emptyset) = 0$, $\varphi$ is increasing, and $\varphi$ is submodular. -/
def IsPolymatroidSetFn (φ : Set S → ℝ) : Prop :=
  φ ∅ = 0 ∧ Monotone φ ∧ TauCeti.IsSubmodular φ

@[simp, grind =] lemma isPolymatroidSetFn_iff {φ : Set S → ℝ} :
    IsPolymatroidSetFn φ ↔ φ ∅ = 0 ∧ Monotone φ ∧ TauCeti.IsSubmodular φ := by rfl

lemma IsPolymatroidSetFn.nonneg {φ : Set S → ℝ} (hφ : IsPolymatroidSetFn φ) (X : Set S) :
    0 ≤ φ X :=
  hφ.1 ▸ hφ.2.1 (empty_subset X)

/-- A set function $\varphi$ is a *$k$-polymatroid function* ($k \ge 0$) if it is a polymatroid
function satisfying $\varphi(X) \le k \cdot |X|$ for every finite subset $X \subseteq S$. -/
def IsKPolymatroidSetFn (k : ℝ) (φ : Set S → ℝ) : Prop :=
  0 ≤ k ∧ IsPolymatroidSetFn φ ∧ ∀ X : Set S, X.Finite → φ X ≤ k * (X.ncard : ℝ)

@[simp, grind =] lemma isKPolymatroidSetFn_iff {k : ℝ} {φ : Set S → ℝ} :
    IsKPolymatroidSetFn k φ ↔
      0 ≤ k ∧ IsPolymatroidSetFn φ ∧ ∀ X : Set S, X.Finite → φ X ≤ k * (X.ncard : ℝ) := by rfl

lemma isKPolymatroidSetFn_finite_iff [Finite S] {k : ℝ} {φ : Set S → ℝ} :
    IsKPolymatroidSetFn k φ ↔
      0 ≤ k ∧ IsPolymatroidSetFn φ ∧ ∀ X : Set S, φ X ≤ k * (X.ncard : ℝ) :=
  ⟨fun ⟨hk, hφ, hb⟩ ↦ ⟨hk, hφ, fun X ↦ hb X X.toFinite⟩,
    fun ⟨hk, hφ, hb⟩ ↦ ⟨hk, hφ, fun X _ ↦ hb X⟩⟩

/-- A real-valued set function $\varphi \colon 2^S \to \mathbb{R}$ is *integer-valued* if every
value $\varphi(X)$ lies in the image of $\mathbb{Z}$. -/
def IsIntValued (φ : Set S → ℝ) : Prop :=
  ∀ X : Set S, ∃ n : ℤ, φ X = n

@[simp, grind =] lemma isIntValued_iff {φ : Set S → ℝ} :
    IsIntValued φ ↔ ∀ X : Set S, ∃ n : ℤ, φ X = n := by rfl

/-- The nonnegative *base polyhedron*
$B(\varphi) = \{x \in \mathbb{R}_+^S \mid x(S) = \varphi(S),\, \forall Z \subseteq S,\,
x(Z) \le \varphi(Z)\}$ of a set function $\varphi$ on a finite ground set $S$. -/
def posBasePolyhedron [Fintype S] (φ : Set S → ℝ) : Set (S → ℝ) :=
  {x : S → ℝ | (∀ e, 0 ≤ x e) ∧ weightSum x univ = φ univ ∧ ∀ Z : Set S, weightSum x Z ≤ φ Z}

lemma posBasePolyhedron_def [Fintype S] (φ : Set S → ℝ) :
    posBasePolyhedron φ =
      {x : S → ℝ |
        (∀ e, 0 ≤ x e) ∧ weightSum x univ = φ univ ∧
          ∀ Z : Set S, weightSum x Z ≤ φ Z} := by rfl

@[simp, grind =] lemma mem_posBasePolyhedron_iff [Fintype S] {φ : Set S → ℝ} {x : S → ℝ} :
    x ∈ posBasePolyhedron φ ↔
      (∀ e, 0 ≤ x e) ∧ weightSum x univ = φ univ ∧ ∀ Z : Set S, weightSum x Z ≤ φ Z := by rfl

/-- A set function $\varphi \colon 2^{S_1 \times S_2} \to \mathbb{R}$ is a *coupling* of
$\varphi_1$ and $\varphi_2$ if $\varphi(X_1 \times S_2) = \varphi_1(X_1) \cdot \varphi_2(S_2)$ and
$\varphi(S_1 \times X_2) = \varphi_1(S_1) \cdot \varphi_2(X_2)$ for all $X_1, X_2$. -/
def IsCoupling (φ : Set (S₁ × S₂) → ℝ) (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ) : Prop :=
  (∀ X₁ : Set S₁, φ (X₁ ×ˢ univ) = φ₁ X₁ * φ₂ univ) ∧
    (∀ X₂ : Set S₂, φ (univ ×ˢ X₂) = φ₁ univ * φ₂ X₂)

@[simp, grind =] lemma isCoupling_iff {φ : Set (S₁ × S₂) → ℝ}
    {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ} :
    IsCoupling φ φ₁ φ₂ ↔
      (∀ X₁ : Set S₁, φ (X₁ ×ˢ univ) = φ₁ X₁ * φ₂ univ) ∧
        (∀ X₂ : Set S₂, φ (univ ×ˢ X₂) = φ₁ univ * φ₂ X₂) := by rfl

/-- A set function $\varphi \colon 2^{S_1 \times S_2} \to \mathbb{R}$ is a *tensor product* of
$\varphi_1$ and $\varphi_2$ if $\varphi(X_1 \times X_2) = \varphi_1(X_1) \cdot \varphi_2(X_2)$ for
all $X_1 \subseteq S_1$ and $X_2 \subseteq S_2$. -/
def IsTensorProduct (φ : Set (S₁ × S₂) → ℝ) (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ) : Prop :=
  ∀ (X₁ : Set S₁) (X₂ : Set S₂), φ (X₁ ×ˢ X₂) = φ₁ X₁ * φ₂ X₂

@[simp, grind =] lemma isTensorProduct_iff {φ : Set (S₁ × S₂) → ℝ}
    {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ} :
    IsTensorProduct φ φ₁ φ₂ ↔
      ∀ (X₁ : Set S₁) (X₂ : Set S₂), φ (X₁ ×ˢ X₂) = φ₁ X₁ * φ₂ X₂ := by rfl

lemma IsTensorProduct.isCoupling {φ : Set (S₁ × S₂) → ℝ} {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (h : IsTensorProduct φ φ₁ φ₂) : IsCoupling φ φ₁ φ₂ :=
  ⟨fun X₁ ↦ h X₁ univ, fun X₂ ↦ h univ X₂⟩

/-- Ingleton's inequality for all quadruples of subsets $A, B, C, D \subseteq S$. -/
def SatisfiesIngletonSetFn (φ : Set S → ℝ) : Prop :=
  ∀ A B C D : Set S,
    φ A + φ B + φ (A ∪ B ∪ C) + φ (A ∪ B ∪ D) + φ (C ∪ D) ≤
      φ (A ∪ B) + φ (A ∪ C) + φ (A ∪ D) + φ (B ∪ C) + φ (B ∪ D)

@[simp, grind =] lemma satisfiesIngletonSetFn_iff {φ : Set S → ℝ} :
    SatisfiesIngletonSetFn φ ↔
      ∀ A B C D : Set S,
        φ A + φ B + φ (A ∪ B ∪ C) + φ (A ∪ B ∪ D) + φ (C ∪ D) ≤
          φ (A ∪ B) + φ (A ∪ C) + φ (A ∪ D) + φ (B ∪ C) + φ (B ∪ D) := by rfl

/-- Ingleton's inequality restricted to pairwise disjoint subsets $A, B, C, D \subseteq S$. -/
def SatisfiesDisjointIngleton (φ : Set S → ℝ) : Prop :=
  ∀ A B C D : Set S,
    Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D →
      φ A + φ B + φ (A ∪ B ∪ C) + φ (A ∪ B ∪ D) + φ (C ∪ D) ≤
        φ (A ∪ B) + φ (A ∪ C) + φ (A ∪ D) + φ (B ∪ C) + φ (B ∪ D)

@[simp, grind =] lemma satisfiesDisjointIngleton_iff {φ : Set S → ℝ} :
    SatisfiesDisjointIngleton φ ↔
      ∀ A B C D : Set S,
        Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D →
          φ A + φ B + φ (A ∪ B ∪ C) + φ (A ∪ B ∪ D) + φ (C ∪ D) ≤
            φ (A ∪ B) + φ (A ∪ C) + φ (A ∪ D) + φ (B ∪ C) + φ (B ∪ D) := by rfl

/-- The alternating Choquet sum $\sum_{K \subseteq [k]} (-1)^{|K|} \varphi(A_0 \cup \bigcup_{i\in
K} A_i)$. -/
noncomputable def kAltSum (φ : Set S → ℝ) (k : ℕ) (A₀ : Set S) (A : Fin k → Set S) : ℝ :=
  ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i)

lemma kAltSum_def (φ : Set S → ℝ) (k : ℕ) (A₀ : Set S) (A : Fin k → Set S) :
    kAltSum φ k A₀ A =
      ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) := by rfl

/-- The $k$-alternating inequality `($k$-Alt)`: `kAltSum φ k A₀ A ≤ 0` for all `A₀` and `A`. -/
def SatisfiesKAlt (φ : Set S → ℝ) (k : ℕ) : Prop :=
  ∀ (A₀ : Set S) (A : Fin k → Set S), kAltSum φ k A₀ A ≤ 0

@[simp, grind =] lemma satisfiesKAlt_iff {φ : Set S → ℝ} {k : ℕ} :
    SatisfiesKAlt φ k ↔ ∀ (A₀ : Set S) (A : Fin k → Set S), kAltSum φ k A₀ A ≤ 0 := by rfl

/-- A set function $\varphi \colon 2^S \to \mathbb{R}_+$ is *$k$-alternating* if $\varphi \ge 0$,
$\varphi(\emptyset) = 0$, and $\varphi$ satisfies `($k$-Alt)`. -/
def IsKAlternating (φ : Set S → ℝ) (k : ℕ) : Prop :=
  (∀ X, 0 ≤ φ X) ∧ φ ∅ = 0 ∧ SatisfiesKAlt φ k

@[simp, grind =] lemma isKAlternating_iff {φ : Set S → ℝ} {k : ℕ} :
    IsKAlternating φ k ↔ (∀ X, 0 ≤ φ X) ∧ φ ∅ = 0 ∧ SatisfiesKAlt φ k := by rfl

/-- A *coverage function* $\varphi \colon 2^S \to \mathbb{R}_+$ is induced by a bipartite graph
between $S$ and a finite set $T$ with nonnegative weights $w \in \mathbb{R}_+^T$ via
$\varphi(X) = \sum_{t \in N(X)} w_t$. -/
def IsCoverageFn {S : Type u} (φ : Set S → ℝ) : Prop :=
  ∃ (T : Type u) (_ : Fintype T) (adj : S → T → Prop) (w : T → ℝ),
    (∀ t, 0 ≤ w t) ∧ ∀ X : Set S, φ X = weightSum w {t : T | ∃ s ∈ X, adj s t}

lemma isCoverageFn_def {S : Type u} (φ : Set S → ℝ) :
    IsCoverageFn φ ↔
      ∃ (T : Type u) (_ : Fintype T) (adj : S → T → Prop) (w : T → ℝ),
        (∀ t, 0 ≤ w t) ∧ ∀ X : Set S, φ X = weightSum w {t : T | ∃ s ∈ X, adj s t} := by rfl

/-- Extremal indicator coverage function $\varphi_A(X) = 1$ if $X \cap A \neq \emptyset$ and $0$
otherwise. -/
noncomputable def extremalCoverage (A : Set S) (X : Set S) : ℝ :=
  @ite ℝ (X ∩ A).Nonempty (Classical.propDecidable _) 1 0

lemma extremalCoverage_def (A X : Set S) :
    extremalCoverage A X = @ite ℝ (X ∩ A).Nonempty (Classical.propDecidable _) 1 0 := by rfl

@[simp] lemma extremalCoverage_of_nonempty {A X : Set S} (h : (X ∩ A).Nonempty) :
    extremalCoverage A X = 1 := by
  classical
  rw [extremalCoverage_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

@[simp] lemma extremalCoverage_of_disjoint {A X : Set S} (h : X ∩ A = ∅) :
    extremalCoverage A X = 0 := by
  classical
  rw [extremalCoverage_def, ite_eq_right_iff]
  rintro ⟨x, hx⟩
  rw [h] at hx
  exact hx.elim

lemma extremalCoverage_empty_right (A : Set S) :
    extremalCoverage A ∅ = 0 :=
  extremalCoverage_of_disjoint (empty_inter A)

end FiniteSetFunctions

/-! ### 4. Matroid Couplings, Tensor Products, and Free Amalgams -/

section MatroidProducts
variable {α S₁ S₂ : Type*}

/-- A matroid $M$ on ground set $M_1.E \times M_2.E$ is a *coupling* of $M_1$ and $M_2$ if its
rank function satisfies $r(X_1 \times M_2.E) = r_1(X_1) \cdot r_2(M_2.E)$ for $X_1 \subseteq M_1.E$
and $r(M_1.E \times X_2) = r_1(M_1.E) \cdot r_2(X_2)$ for $X_2 \subseteq M_2.E$. -/
def IsMatroidCoupling (M : Matroid (S₁ × S₂)) (M₁ : Matroid S₁) (M₂ : Matroid S₂) : Prop :=
  M.E = M₁.E ×ˢ M₂.E ∧
    (∀ X₁ ⊆ M₁.E, M.rk (X₁ ×ˢ M₂.E) = M₁.rk X₁ * M₂.rk M₂.E) ∧
    (∀ X₂ ⊆ M₂.E, M.rk (M₁.E ×ˢ X₂) = M₁.rk M₁.E * M₂.rk X₂)

@[simp, grind =] lemma isMatroidCoupling_iff {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} :
    IsMatroidCoupling M M₁ M₂ ↔
      M.E = M₁.E ×ˢ M₂.E ∧
        (∀ X₁ ⊆ M₁.E, M.rk (X₁ ×ˢ M₂.E) = M₁.rk X₁ * M₂.rk M₂.E) ∧
        (∀ X₂ ⊆ M₂.E, M.rk (M₁.E ×ˢ X₂) = M₁.rk M₁.E * M₂.rk X₂) := by rfl

/-- Every matroid coupling of two finite matroids is itself a finite matroid. -/
theorem IsMatroidCoupling.finite {M : Matroid (S₁ × S₂)} {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    [M₁.Finite] [M₂.Finite] (hc : IsMatroidCoupling M M₁ M₂) : M.Finite :=
  ⟨(isMatroidCoupling_iff.mp hc).1 ▸ M₁.ground_finite.prod M₂.ground_finite⟩

/-- A matroid $M$ on ground set $M_1.E \times M_2.E$ is a *tensor product* of $M_1$ and $M_2$ if
$r(X_1 \times X_2) = r_1(X_1) \cdot r_2(X_2)$ for all $X_1 \subseteq M_1.E$ and
$X_2 \subseteq M_2.E$. -/
def IsMatroidTensorProduct (M : Matroid (S₁ × S₂)) (M₁ : Matroid S₁) (M₂ : Matroid S₂) : Prop :=
  M.E = M₁.E ×ˢ M₂.E ∧
    ∀ X₁ ⊆ M₁.E, ∀ X₂ ⊆ M₂.E, M.rk (X₁ ×ˢ X₂) = M₁.rk X₁ * M₂.rk X₂

@[simp, grind =] lemma isMatroidTensorProduct_iff {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} :
    IsMatroidTensorProduct M M₁ M₂ ↔
      M.E = M₁.E ×ˢ M₂.E ∧
        ∀ X₁ ⊆ M₁.E, ∀ X₂ ⊆ M₂.E, M.rk (X₁ ×ˢ X₂) = M₁.rk X₁ * M₂.rk X₂ := by rfl

lemma IsMatroidTensorProduct.isMatroidCoupling {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} (h : IsMatroidTensorProduct M M₁ M₂) :
    IsMatroidCoupling M M₁ M₂ :=
  ⟨h.1, fun X₁ hX₁ ↦ h.2 X₁ hX₁ M₂.E Subset.rfl, fun X₂ hX₂ ↦ h.2 M₁.E Subset.rfl X₂ hX₂⟩

/-- A matroid $N$ is a *free amalgam* of $N_1$ and $N_2$ if it is an amalgam of $N_1$ and $N_2$
and every independent set of any amalgam $N'$ of $N_1$ and $N_2$ is independent in $N$. -/
def IsFreeAmalgam (N N₁ N₂ : Matroid α) : Prop :=
  N.IsAmalgam N₁ N₂ ∧ ∀ N' : Matroid α, N'.IsAmalgam N₁ N₂ → ∀ I : Set α, N'.Indep I → N.Indep I

@[simp, grind =] lemma isFreeAmalgam_iff {N N₁ N₂ : Matroid α} :
    IsFreeAmalgam N N₁ N₂ ↔
      N.IsAmalgam N₁ N₂ ∧
        ∀ N' : Matroid α, N'.IsAmalgam N₁ N₂ → ∀ I : Set α, N'.Indep I → N.Indep I := by rfl

end MatroidProducts

/-! ### 5. Set Algebras, Product Algebras, Measurable Partitions, and Quotients -/

section SetAlgebraDefs
variable {J J₁ J₂ : Type*}

/-- The full power set `Set.univ : Set (Set J)` forms a set algebra on any ground type `J`. -/
lemma isSetAlgebra_univ : IsSetAlgebra (univ : Set (Set J)) where
  empty_mem := trivial
  compl_mem _ _ := trivial
  union_mem _ _ _ _ := trivial

/-- The *product set algebra* $\mathcal{B}_1 \otimes \mathcal{B}_2$ on $J_1 \times J_2$ generated
by measurable cylinders $X_1 \times J_2$ ($X_1 \in \mathcal{B}_1$) and $J_1 \times X_2$
($X_2 \in \mathcal{B}_2$). -/
def prodSetAlgebra (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂)) : Set (Set (J₁ × J₂)) :=
  generateSetAlgebra ({Z | ∃ X₁ ∈ ℬ₁, Z = X₁ ×ˢ univ} ∪ {Z | ∃ X₂ ∈ ℬ₂, Z = univ ×ˢ X₂})

lemma prodSetAlgebra_def (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂)) :
    prodSetAlgebra ℬ₁ ℬ₂ =
      generateSetAlgebra
        ({Z | ∃ X₁ ∈ ℬ₁, Z = X₁ ×ˢ univ} ∪ {Z | ∃ X₂ ∈ ℬ₂, Z = univ ×ˢ X₂}) := by rfl

lemma isSetAlgebra_prodSetAlgebra (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂)) :
    IsSetAlgebra (prodSetAlgebra ℬ₁ ℬ₂) :=
  isSetAlgebra_generateSetAlgebra

lemma prod_mem_prodSetAlgebra {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
    {X₁ : Set J₁} {X₂ : Set J₂} (h₁ : X₁ ∈ ℬ₁) (h₂ : X₂ ∈ ℬ₂) :
    X₁ ×ˢ X₂ ∈ prodSetAlgebra ℬ₁ ℬ₂ := by
  have hfst : X₁ ×ˢ (univ : Set J₂) ∈ prodSetAlgebra ℬ₁ ℬ₂ :=
    self_subset_generateSetAlgebra (Or.inl ⟨X₁, h₁, rfl⟩)
  have hsnd : (univ : Set J₁) ×ˢ X₂ ∈ prodSetAlgebra ℬ₁ ℬ₂ :=
    self_subset_generateSetAlgebra (Or.inr ⟨X₂, h₂, rfl⟩)
  have heq : (X₁ ×ˢ (univ : Set J₂)) ∩ ((univ : Set J₁) ×ˢ X₂) = X₁ ×ˢ X₂ := by
    ext ⟨x, y⟩; simp
  exact heq ▸ (isSetAlgebra_prodSetAlgebra ℬ₁ ℬ₂).inter_mem hfst hsnd

/-- Monotonicity of a set function restricted to a set algebra $\mathcal{B}$. -/
def IsSetAlgMonotone (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  ∀ ⦃X Y⦄, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ X ≤ φ Y

@[simp, grind =] lemma isSetAlgMonotone_iff {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSetAlgMonotone ℬ φ ↔ ∀ ⦃X Y⦄, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ X ≤ φ Y := by rfl

/-- Submodularity of a set function restricted to a set algebra $\mathcal{B}$. -/
def IsSetAlgSubmodular (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  ∀ ⦃X Y⦄, X ∈ ℬ → Y ∈ ℬ → φ (X ∩ Y) + φ (X ∪ Y) ≤ φ X + φ Y

@[simp, grind =] lemma isSetAlgSubmodular_iff {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSetAlgSubmodular ℬ φ ↔ ∀ ⦃X Y⦄, X ∈ ℬ → Y ∈ ℬ → φ (X ∩ Y) + φ (X ∪ Y) ≤ φ X + φ Y := by rfl

/-- A set function $\varphi$ on $(J, \mathcal{B})$ is a *polymatroid function* if
$\varphi(\emptyset) = 0$, $\varphi$ is increasing on $\mathcal{B}$, and $\varphi$ is submodular on
$\mathcal{B}$. -/
def IsSetAlgPolymatroid (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  φ ∅ = 0 ∧ IsSetAlgMonotone ℬ φ ∧ IsSetAlgSubmodular ℬ φ

@[simp, grind =] lemma isSetAlgPolymatroid_iff {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSetAlgPolymatroid ℬ φ ↔
      φ ∅ = 0 ∧ IsSetAlgMonotone ℬ φ ∧ IsSetAlgSubmodular ℬ φ := by rfl

lemma IsSetAlgPolymatroid.nonneg {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ}
    (hφ : IsSetAlgPolymatroid ℬ φ) {X : Set J} (hX : X ∈ ℬ) : 0 ≤ φ X :=
  hφ.1 ▸ hφ.2.1 hℬ.empty_mem hX (empty_subset X)

/-- The $k$-alternating inequality `($k$-Alt)` restricted to measurable sets in $\mathcal{B}$. -/
def SatisfiesSetAlgKAlt (ℬ : Set (Set J)) (φ : Set J → ℝ) (k : ℕ) : Prop :=
  ∀ (A₀ : Set J), A₀ ∈ ℬ → ∀ (A : Fin k → Set J), (∀ i, A i ∈ ℬ) → kAltSum φ k A₀ A ≤ 0

@[simp, grind =] lemma satisfiesSetAlgKAlt_iff {ℬ : Set (Set J)} {φ : Set J → ℝ} {k : ℕ} :
    SatisfiesSetAlgKAlt ℬ φ k ↔
      ∀ (A₀ : Set J), A₀ ∈ ℬ → ∀ (A : Fin k → Set J), (∀ i, A i ∈ ℬ) →
        kAltSum φ k A₀ A ≤ 0 := by rfl

/-- A set function $\varphi$ on $(J, \mathcal{B})$ is a *coverage function* (infinite-alternating)
if $\varphi(\emptyset) = 0$ and $\varphi$ satisfies `($k$-Alt)` on $\mathcal{B}$ for every
$k \ge 1$. -/
def IsSetAlgCoverage (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  φ ∅ = 0 ∧ ∀ k : ℕ, 0 < k → SatisfiesSetAlgKAlt ℬ φ k

@[simp, grind =] lemma isSetAlgCoverage_iff {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSetAlgCoverage ℬ φ ↔ φ ∅ = 0 ∧ ∀ k : ℕ, 0 < k → SatisfiesSetAlgKAlt ℬ φ k := by rfl

/-- A set function $\varphi$ on $(J_1 \times J_2, \mathcal{B}_1 \otimes \mathcal{B}_2)$ is a
*coupling* of $\varphi_1$ on $(J_1, \mathcal{B}_1)$ and $\varphi_2$ on $(J_2, \mathcal{B}_2)$ if
its cylinder marginals match $\varphi_1 \cdot \varphi_2(J_2)$ and $\varphi_1(J_1) \cdot
\varphi_2$. -/
def IsSetAlgCoupling (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂))
    (φ : Set (J₁ × J₂) → ℝ) (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) : Prop :=
  (∀ ⦃X₁⦄, X₁ ∈ ℬ₁ → φ (X₁ ×ˢ univ) = φ₁ X₁ * φ₂ univ) ∧
    (∀ ⦃X₂⦄, X₂ ∈ ℬ₂ → φ (univ ×ˢ X₂) = φ₁ univ * φ₂ X₂)

@[simp, grind =] lemma isSetAlgCoupling_iff {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
    {φ : Set (J₁ × J₂) → ℝ} {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} :
    IsSetAlgCoupling ℬ₁ ℬ₂ φ φ₁ φ₂ ↔
      (∀ ⦃X₁⦄, X₁ ∈ ℬ₁ → φ (X₁ ×ˢ univ) = φ₁ X₁ * φ₂ univ) ∧
        (∀ ⦃X₂⦄, X₂ ∈ ℬ₂ → φ (univ ×ˢ X₂) = φ₁ univ * φ₂ X₂) := by rfl

/-- A finite measurable $n$-part partition $\mathcal{Q} = (Q_1, \dots, Q_n)$ of $(J, \mathcal{B})$
into pairwise disjoint measurable parts whose union is $J$. -/
@[ext]
structure MeasurablePartition (ℬ : Set (Set J)) (n : ℕ) where
  /-- The $n$ measurable parts $Q_i \in \mathcal{B}$. -/
  parts : Fin n → Set J
  /-- Every part belongs to the set algebra $\mathcal{B}$. -/
  parts_mem : ∀ i, parts i ∈ ℬ
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on parts)
  /-- The union of all parts equals the ground set $J$. -/
  iUnion_eq : (⋃ i, parts i) = univ

lemma MeasurablePartition.biUnion_mem {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) (X : Set (Fin n)) :
    (⋃ i ∈ X, Q.parts i) ∈ ℬ := by
  classical
  have heq : (⋃ i ∈ X, Q.parts i) = ⋃ i ∈ X.toFinset, Q.parts i := by simp
  rw [heq]
  exact hℬ.biUnion_mem X.toFinset fun i _ ↦ Q.parts_mem i

/-- Every element of the ground set lies in some part of a measurable partition. -/
lemma MeasurablePartition.exists_mem {ℬ : Set (Set J)} {n : ℕ}
    (Q : MeasurablePartition ℬ n) (x : J) :
    ∃ i : Fin n, x ∈ Q.parts i :=
  mem_iUnion.mp (Q.iUnion_eq.symm ▸ trivial)

/-- Any two parts of a measurable partition containing the same element are equal. -/
lemma MeasurablePartition.part_eq {ℬ : Set (Set J)} {n : ℕ}
    (Q : MeasurablePartition ℬ n) {i j : Fin n} {x : J}
    (hi : x ∈ Q.parts i) (hj : x ∈ Q.parts j) : i = j := by
  by_contra hne
  exact (Q.pairwiseDisjoint hne).le_bot ⟨hi, hj⟩

/-- The *quotient* $\varphi / \mathcal{Q} \colon 2^{[n]} \to \mathbb{R}$ of a set function
$\varphi$ along a finite measurable partition $\mathcal{Q}$, sending $X \subseteq [n]$ to
$\varphi(\bigcup_{i \in X} Q_i)$. -/
def quotientSetFn {ℬ : Set (Set J)} (φ : Set J → ℝ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) (X : Set (Fin n)) : ℝ :=
  φ (⋃ i ∈ X, Q.parts i)

lemma quotientSetFn_def {ℬ : Set (Set J)} (φ : Set J → ℝ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) :
    quotientSetFn φ Q = fun X : Set (Fin n) ↦ φ (⋃ i ∈ X, Q.parts i) := by rfl

@[simp, grind =] lemma quotientSetFn_apply {ℬ : Set (Set J)} (φ : Set J → ℝ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) (X : Set (Fin n)) :
    quotientSetFn φ Q X = φ (⋃ i ∈ X, Q.parts i) := by rfl

lemma quotientSetFn_empty {ℬ : Set (Set J)} (φ : Set J → ℝ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) :
    quotientSetFn φ Q ∅ = φ ∅ := by
  simp [quotientSetFn_apply]

lemma quotientSetFn_univ {ℬ : Set (Set J)} (φ : Set J → ℝ) {n : ℕ}
    (Q : MeasurablePartition ℬ n) :
    quotientSetFn φ Q univ = φ univ := by
  simp [quotientSetFn_apply, Q.iUnion_eq]

/-- Multi-factor coupling of $n$ set functions $\varphi_1, \dots, \varphi_n$ on $\prod_{i=1}^n
J_i$. -/
def IsMultiCoupling {n : ℕ} {J : Fin n → Type*} (ℬ : ∀ i, Set (Set (J i)))
    (φ : Set (∀ i, J i) → ℝ) (φs : ∀ i, Set (J i) → ℝ) : Prop :=
  ∀ (i : Fin n) (X : Set (J i)), X ∈ ℬ i →
    φ {x | x i ∈ X} = φs i X * ∏ j ∈ Finset.univ.erase i, φs j univ

@[simp, grind =] lemma isMultiCoupling_iff {n : ℕ} {J : Fin n → Type*}
    {ℬ : ∀ i, Set (Set (J i))} {φ : Set (∀ i, J i) → ℝ} {φs : ∀ i, Set (J i) → ℝ} :
    IsMultiCoupling ℬ φ φs ↔
      ∀ (i : Fin n) (X : Set (J i)), X ∈ ℬ i →
        φ {x | x i ∈ X} = φs i X * ∏ j ∈ Finset.univ.erase i, φs j univ := by rfl

/-- Two set functions $\varphi_1$ on $(J_1, \mathcal{B}_1)$ and $\varphi_2$ on $(J_2,
\mathcal{B}_2)$ are *isomorphic* if there is a bimeasurable bijection $f \colon J_1 \simeq J_2$
satisfying $\varphi_2(f(X)) = \varphi_1(X)$ for all $X \in \mathcal{B}_1$. -/
def IsIsoSetFn (ℬ₁ : Set (Set J₁)) (ℬ₂ : Set (Set J₂))
    (φ₁ : Set J₁ → ℝ) (φ₂ : Set J₂ → ℝ) : Prop :=
  ∃ f : J₁ ≃ J₂,
    (∀ B ∈ ℬ₂, f ⁻¹' B ∈ ℬ₁) ∧ (∀ A ∈ ℬ₁, f '' A ∈ ℬ₂) ∧ ∀ A ∈ ℬ₁, φ₂ (f '' A) = φ₁ A

@[simp, grind =] lemma isIsoSetFn_iff {ℬ₁ : Set (Set J₁)} {ℬ₂ : Set (Set J₂)}
    {φ₁ : Set J₁ → ℝ} {φ₂ : Set J₂ → ℝ} :
    IsIsoSetFn ℬ₁ ℬ₂ φ₁ φ₂ ↔
      ∃ f : J₁ ≃ J₂,
        (∀ B ∈ ℬ₂, f ⁻¹' B ∈ ℬ₁) ∧ (∀ A ∈ ℬ₁, f '' A ∈ ℬ₂) ∧ ∀ A ∈ ℬ₁, φ₂ (f '' A) = φ₁ A := by
  rfl

end SetAlgebraDefs

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Existence of a non-degenerate two-part measurable partition of `Fin 2` whose quotient
of a normalized modular weight sum is normalized, polymatroid, and assigns distinct values to
the two singleton parts. -/
theorem exists_measurablePartition_quotient_fin_two :
    ∃ (φ : Set (Fin 2) → ℝ) (Q : MeasurablePartition (univ : Set (Set (Fin 2))) 2),
      Q.parts 0 = {0} ∧ Q.parts 1 = {1} ∧
        IsNormalized (quotientSetFn φ Q) ∧
        IsPolymatroidSetFn (quotientSetFn φ Q) ∧
        quotientSetFn φ Q {0} ≠ quotientSetFn φ Q {1} := by
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3
  let φ : Set (Fin 2) → ℝ := weightSum μ
  let Q : MeasurablePartition (univ : Set (Set (Fin 2))) 2 :=
    { parts := fun i ↦ {i}
      parts_mem := fun _ ↦ trivial
      pairwiseDisjoint := fun _ _ hij ↦ disjoint_singleton.mpr hij
      iUnion_eq := by ext x; simp }
  have hq : quotientSetFn φ Q = φ := by
    ext X
    rw [quotientSetFn_apply]
    congr 1
    ext x
    simp [Q]
  refine ⟨φ, Q, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hq, isNormalized_iff]
    simp only [φ, weightSum_univ, Fin.sum_univ_two, μ]
    norm_num
  · rw [hq, isPolymatroidSetFn_iff]
    refine ⟨weightSum_empty μ, fun _ _ hXY ↦ weightSum_mono (fun i ↦ ?_) hXY,
      isSubmodular_weightSum μ⟩
    fin_cases i <;> norm_num [μ]
  · rw [hq]
    simp only [φ, weightSum_singleton, μ]
    norm_num

/-- Existence of non-degenerate normalized polymatroid set functions on `Fin 2` admitting a
normalized polymatroid tensor product (hence coupling) on `Fin 2 × Fin 2` that is also a
coverage function. -/
theorem exists_polymatroidSetFn_tensorProduct :
    ∃ (φ₁ φ₂ : Set (Fin 2) → ℝ) (φ : Set (Fin 2 × Fin 2) → ℝ),
      IsNormalized φ₁ ∧ IsPolymatroidSetFn φ₁ ∧
      IsNormalized φ₂ ∧ IsPolymatroidSetFn φ₂ ∧
      IsNormalized φ ∧ IsPolymatroidSetFn φ ∧
      IsTensorProduct φ φ₁ φ₂ ∧ IsCoupling φ φ₁ φ₂ ∧ IsCoverageFn φ ∧
      φ {(0, 0)} ≠ 0 ∧ φ {(0, 0)} ≠ φ univ := by
  let μ₁ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let μ : Fin 2 × Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let φ₁ : Set (Fin 2) → ℝ := weightSum μ₁
  let φ : Set (Fin 2 × Fin 2) → ℝ := weightSum μ
  have hφ₁_norm : IsNormalized φ₁ := by
    simp only [isNormalized_iff, φ₁, weightSum_univ, Fin.sum_univ_two, μ₁]; norm_num
  have hφ₁_poly : IsPolymatroidSetFn φ₁ :=
    ⟨weightSum_empty μ₁, fun _ _ hXY ↦ weightSum_mono (fun _ ↦ by norm_num [μ₁]) hXY,
      isSubmodular_weightSum μ₁⟩
  have hφ_norm : IsNormalized φ := by
    simp only [isNormalized_iff, φ, weightSum_univ, Fintype.sum_prod_type, Fin.sum_univ_two, μ]
    norm_num
  have hφ_poly : IsPolymatroidSetFn φ :=
    ⟨weightSum_empty μ, fun _ _ hXY ↦ weightSum_mono (fun _ ↦ by norm_num [μ]) hXY,
      isSubmodular_weightSum μ⟩
  have htens : IsTensorProduct φ φ₁ φ₁ := by
    intro X₁ X₂
    simp only [φ, φ₁, weightSum_def, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
    (by_cases h₁ : e₁ ∈ X₁ <;> by_cases h₂ : e₂ ∈ X₂ <;> simp [h₁, h₂, μ, μ₁]); norm_num
  have hcov : IsCoverageFn φ := by
    refine ⟨Fin 2 × Fin 2, inferInstance, (· = ·), μ, fun _ ↦ by norm_num [μ], fun X ↦ ?_⟩
    congr 1
    ext t
    simp
  refine ⟨φ₁, φ₁, φ, hφ₁_norm, hφ₁_poly, hφ₁_norm, hφ₁_poly, hφ_norm, hφ_poly,
    htens, htens.isCoupling, hcov, ?_, ?_⟩
  · simp only [φ, weightSum_singleton, μ]; norm_num
  · simp only [φ, weightSum_singleton, weightSum_univ, Fintype.sum_prod_type,
      Fin.sum_univ_two, μ]
    norm_num

/-- The free matroid on `Fin 2 × Fin 2` is a matroid tensor product (and hence a matroid
coupling) of the free matroid on `Fin 2` with itself. -/
theorem exists_matroidTensorProduct_freeOn :
    IsMatroidTensorProduct (freeOn (univ : Set (Fin 2 × Fin 2)))
      (freeOn (univ : Set (Fin 2))) (freeOn (univ : Set (Fin 2))) ∧
    IsMatroidCoupling (freeOn (univ : Set (Fin 2 × Fin 2)))
      (freeOn (univ : Set (Fin 2))) (freeOn (univ : Set (Fin 2))) := by
  have htens : IsMatroidTensorProduct (freeOn (univ : Set (Fin 2 × Fin 2)))
      (freeOn (univ : Set (Fin 2))) (freeOn (univ : Set (Fin 2))) := by
    refine ⟨by simp [freeOn_ground], fun X₁ _ X₂ _ ↦ ?_⟩
    rw [(freeOn_indep (subset_univ (X₁ ×ˢ X₂))).rk_eq_ncard,
      (freeOn_indep (subset_univ X₁)).rk_eq_ncard,
      (freeOn_indep (subset_univ X₂)).rk_eq_ncard,
      Set.ncard_prod]
  exact ⟨htens, htens.isMatroidCoupling⟩

end Witnesses

end Matroid
