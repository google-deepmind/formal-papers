module

public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Topology
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Tactic

/-!
# Dislocated Hausdorff Hyperspaces, Zero-Diagonal Comparison, and $0$-Completeness

Building on `PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Topology`, this module develops the
closed-bounded hyperspace $\mathcal{B}(X)$, the compact hyperspace $\mathcal{C}(X)$, the
dislocated Hausdorff distance $H_\delta$, its comparison with the zero-diagonal Hausdorff metric
$H_{d_0}$, and $0$-completeness of $(\mathcal{C}(X), H_\delta)$:

1. **Hyperspace predicates and carriers**: `PaperLib.DislocatedMetric.IsClosedBoundedSet`,
   `PaperLib.DislocatedMetric.IsCompactNonemptySet`,
   `PaperLib.DislocatedMetric.ClosedBoundedSubsets` ($\mathcal{B}(X)$), and
   `PaperLib.DislocatedMetric.CompactSubsets` ($\mathcal{C}(X)$), together with singleton/union
   closure, $\mathcal{C}(X) \hookrightarrow \mathcal{B}(X)$, and the canonical equivalence with
   `TopologicalSpace.NonemptyCompacts`.
2. **Point-to-set distance, directional excess, and dislocated Hausdorff metric**:
   `PaperLib.DislocatedMetric.ptSetDist`, `PaperLib.DislocatedMetric.sigmaDist`, and
   `PaperLib.DislocatedMetric.hausdorffDist`, their triangle, monotonicity, union, and separation
   laws, dislocated metric structures on $\mathcal{B}(X)$ and $\mathcal{C}(X)$, and agreement with
   `Metric.hausdorffDist` on metric spaces.
3. **Comparison with $H_{d_0}$ and $0$-completeness of $\mathcal{C}(X)$**: two-sided bounds
   between $H_\delta$ and $H_{d_0}$, equality when $R \cap S = \emptyset$ or
   $H_\delta(R, R) = H_\delta(S, S) = 0$, characterization of $H_\delta(A, A) = 0$, and
   `PaperLib.DislocatedMetric.IsDislocatedMetric.isZeroComplete_hausdorffDist_compactSubsets`.

## Main definitions

- `PaperLib.DislocatedMetric.IsClosedBoundedSet`,
  `PaperLib.DislocatedMetric.IsCompactNonemptySet`: closed-bounded and compact nonempty subset
  predicates in $(X, \delta)$.
- `PaperLib.DislocatedMetric.ClosedBoundedSubsets`, `PaperLib.DislocatedMetric.CompactSubsets`:
  bundled hyperspaces $\mathcal{B}(X)$ and $\mathcal{C}(X)$, with inclusion
  `PaperLib.DislocatedMetric.CompactSubsets.toClosedBoundedSubsets` and canonical equivalence
  `PaperLib.DislocatedMetric.CompactSubsets.equivNonemptyCompacts`.
- `PaperLib.DislocatedMetric.ptSetDist`, `PaperLib.DislocatedMetric.sigmaDist`,
  `PaperLib.DislocatedMetric.hausdorffDist`: point-to-set distance $\delta(x, A)$, directional
  excess $\sigma_\delta(A, B)$, and dislocated Hausdorff distance $H_\delta(A, B)$.

## Main results

All declarations reside in `namespace PaperLib.DislocatedMetric`:

- `PaperLib.DislocatedMetric.IsDislocatedMetric.half_self_le_ptSetDist`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.ptSetDist_triangle`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.mem_of_ptSetDist_eq_zero`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.sigmaDist_triangle`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.sigmaDist_union_left`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_eq_zero_iff`,
  `IsDislocatedMetric.isDislocatedMetric_hausdorffDist_closedBoundedSubsets`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isDislocatedMetric_hausdorffDist_compactSubsets`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_union_le`,
  `PaperLib.DislocatedMetric.hausdorffDist_dist_eq`.
- `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_zeroDiag_le`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_le_max_zeroDiag`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.hausdorffDist_self_eq_zero_iff`,
  `PaperLib.DislocatedMetric.IsDislocatedMetric.isZeroComplete_hausdorffDist_compactSubsets`.

## References

* P. Hitzler and A. Seda, *Mathematical Aspects of Logic Programming Semantics*, CRC Press,
  Boca Raton, FL, 2011, ISBN:978-1-4398-2961-5.
* M. F. Barnsley, *Fractals Everywhere*, Academic Press, Boston, 1988, ISBN:0-12-079062-9.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, ISBN:3-88538-006-4.
* H. Aydi, M. Abbas, and C. Vetro, *Partial Hausdorff metric and Nadler's fixed point theorem on
  partial metric spaces*, Topology Appl. 159 (2012), 3234–3242, doi:10.1016/j.topol.2012.06.012.
* E. Karapınar and P. Salimi, *Dislocated metric space to metric spaces with some fixed point
  theorems*, Fixed Point Theory Appl. 2013 (2013), 222, doi:10.1186/1687-1812-2013-222.
* Talat Nazir, Sergei Silvestrov, *Generalized Iterated Function System and Common Attractors of
  Generalized Hutchinson Operators in Dislocated Metric Spaces*, arXiv:2306.00729 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.DislocatedMetric

/-! ### Hyperspace Predicates and Carriers $\mathcal{B}(X)$ and $\mathcal{C}(X)$ -/

section Hyperspaces

variable {X : Type*}

/-- A subset $A \subseteq X$ belongs to $\mathcal{B}(X)$ (`IsClosedBoundedSet δ A`) if it is
nonempty, closed in `hsTopology δ`, and $\delta$-bounded. -/
@[expose]
def IsClosedBoundedSet (δ : X → X → ℝ) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosedSet δ A ∧ IsBoundedSet δ A

lemma isClosedBoundedSet_def (δ : X → X → ℝ) (A : Set X) :
    IsClosedBoundedSet δ A = (A.Nonempty ∧ IsClosedSet δ A ∧ IsBoundedSet δ A) := rfl

@[grind =]
lemma isClosedBoundedSet_iff {δ : X → X → ℝ} {A : Set X} :
    IsClosedBoundedSet δ A ↔ A.Nonempty ∧ IsClosedSet δ A ∧ IsBoundedSet δ A := Iff.rfl

lemma IsClosedBoundedSet.nonempty {δ : X → X → ℝ} {A : Set X}
    (hA : IsClosedBoundedSet δ A) : A.Nonempty := hA.1

lemma IsClosedBoundedSet.isClosedSet {δ : X → X → ℝ} {A : Set X}
    (hA : IsClosedBoundedSet δ A) : IsClosedSet δ A := hA.2.1

lemma IsClosedBoundedSet.isBoundedSet {δ : X → X → ℝ} {A : Set X}
    (hA : IsClosedBoundedSet δ A) : IsBoundedSet δ A := hA.2.2

/-- Every singleton $\{x\}$ in a dislocated metric space belongs to $\mathcal{B}(X)$. -/
theorem IsDislocatedMetric.isClosedBoundedSet_singleton {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (x : X) : IsClosedBoundedSet δ ({x} : Set X) :=
  ⟨singleton_nonempty x, hd.isClosedSet_singleton x, hd.isBoundedSet_singleton x⟩

/-- The union of two sets in $\mathcal{B}(X)$ belongs to $\mathcal{B}(X)$. -/
theorem IsDislocatedMetric.isClosedBoundedSet_union {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X} (hA : IsClosedBoundedSet δ A)
    (hB : IsClosedBoundedSet δ B) : IsClosedBoundedSet δ (A ∪ B) :=
  ⟨hA.nonempty.mono subset_union_left, hA.isClosedSet.union hB.isClosedSet,
    hd.isBoundedSet_union hA.isBoundedSet hB.isBoundedSet⟩

/-- A subset $A \subseteq X$ is nonempty, closed, and $\delta$-bounded if and only if it is
nonempty, closed, and bounded in `zeroDiagMetricSpace`. -/
theorem IsDislocatedMetric.isClosedBoundedSet_iff_isClosedBounded_zeroDiagMetric
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {A : Set X} :
    IsClosedBoundedSet δ A ↔
      A.Nonempty ∧
        @IsClosed X hd.zeroDiagMetricSpace.toUniformSpace.toTopologicalSpace A ∧
        @Bornology.IsBounded X hd.zeroDiagMetricSpace.toPseudoMetricSpace.toBornology A := by
  rw [isClosedBoundedSet_iff, isClosedSet_iff, hd.hsTopology_eq_zeroDiagMetric,
    hd.isBoundedSet_iff_isBounded_zeroDiagMetric]

/-- A subset $A \subseteq X$ belongs to $\mathcal{C}(X)$ (`IsCompactNonemptySet δ A`) if it is
nonempty and compact in `hsTopology δ`. -/
@[expose]
def IsCompactNonemptySet (δ : X → X → ℝ) (A : Set X) : Prop :=
  A.Nonempty ∧ IsCompactSet δ A

lemma isCompactNonemptySet_def (δ : X → X → ℝ) (A : Set X) :
    IsCompactNonemptySet δ A = (A.Nonempty ∧ IsCompactSet δ A) := rfl

@[grind =]
lemma isCompactNonemptySet_iff {δ : X → X → ℝ} {A : Set X} :
    IsCompactNonemptySet δ A ↔ A.Nonempty ∧ IsCompactSet δ A := Iff.rfl

lemma IsCompactNonemptySet.nonempty {δ : X → X → ℝ} {A : Set X}
    (hA : IsCompactNonemptySet δ A) : A.Nonempty := hA.1

lemma IsCompactNonemptySet.isCompactSet {δ : X → X → ℝ} {A : Set X}
    (hA : IsCompactNonemptySet δ A) : IsCompactSet δ A := hA.2

/-- Every nonempty compact subset of a dislocated metric space belongs to $\mathcal{B}(X)$
($\mathcal{C}(X) \subseteq \mathcal{B}(X)$). -/
theorem IsCompactNonemptySet.isClosedBoundedSet {δ : X → X → ℝ} {A : Set X}
    (hA : IsCompactNonemptySet δ A) (hd : IsDislocatedMetric δ) :
    IsClosedBoundedSet δ A :=
  ⟨hA.nonempty, hd.isClosedSet_of_isCompactSet hA.isCompactSet,
    hd.isBoundedSet_of_isCompactSet hA.isCompactSet⟩

/-- Every singleton $\{x\}$ belongs to $\mathcal{C}(X)$. -/
theorem isCompactNonemptySet_singleton (δ : X → X → ℝ) (x : X) :
    IsCompactNonemptySet δ ({x} : Set X) :=
  ⟨singleton_nonempty x, isCompactSet_singleton δ x⟩

/-- The union of two sets in $\mathcal{C}(X)$ belongs to $\mathcal{C}(X)$. -/
theorem IsCompactNonemptySet.union {δ : X → X → ℝ} {A B : Set X}
    (hA : IsCompactNonemptySet δ A) (hB : IsCompactNonemptySet δ B) :
    IsCompactNonemptySet δ (A ∪ B) :=
  ⟨hA.nonempty.mono subset_union_left, hA.isCompactSet.union hB.isCompactSet⟩

/-- The bundled closed-bounded hyperspace $\mathcal{B}(X)$ of nonempty closed $\delta$-bounded
subsets of $(X, \delta)$. -/
@[ext]
structure ClosedBoundedSubsets {X : Type*} (δ : X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty, closed in `hsTopology δ`, and $\delta$-bounded. -/
  isClosedBoundedSet' : IsClosedBoundedSet δ carrier

namespace ClosedBoundedSubsets

/-- `ClosedBoundedSubsets δ` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (δ : X → X → ℝ) : SetLike (ClosedBoundedSubsets δ) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast]
lemma coe_mk {δ : X → X → ℝ} (A : Set X) (hA : IsClosedBoundedSet δ A) :
    ((mk A hA : ClosedBoundedSubsets δ) : Set X) = A := rfl

lemma isClosedBoundedSet {δ : X → X → ℝ} (A : ClosedBoundedSubsets δ) :
    IsClosedBoundedSet δ (A : Set X) := A.isClosedBoundedSet'

lemma nonempty {δ : X → X → ℝ} (A : ClosedBoundedSubsets δ) : (A : Set X).Nonempty :=
  A.isClosedBoundedSet'.nonempty

lemma isClosedSet {δ : X → X → ℝ} (A : ClosedBoundedSubsets δ) : IsClosedSet δ (A : Set X) :=
  A.isClosedBoundedSet'.isClosedSet

lemma isBoundedSet {δ : X → X → ℝ} (A : ClosedBoundedSubsets δ) : IsBoundedSet δ (A : Set X) :=
  A.isClosedBoundedSet'.isBoundedSet

/-- The singleton $\{x\}$ as an element of `ClosedBoundedSubsets δ`. -/
@[expose]
def singleton {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (x : X) : ClosedBoundedSubsets δ :=
  ⟨{x}, hd.isClosedBoundedSet_singleton x⟩

lemma singleton_def {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (x : X) :
    singleton hd x = ⟨{x}, hd.isClosedBoundedSet_singleton x⟩ := rfl

@[simp, grind =]
lemma coe_singleton {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (x : X) :
    ((singleton hd x : ClosedBoundedSubsets δ) : Set X) = {x} := rfl

/-- Finite union $A \cup B$ in `ClosedBoundedSubsets δ`. -/
@[expose]
def union {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (A B : ClosedBoundedSubsets δ) :
    ClosedBoundedSubsets δ :=
  ⟨(A : Set X) ∪ B, hd.isClosedBoundedSet_union A.isClosedBoundedSet B.isClosedBoundedSet⟩

lemma union_def {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (A B : ClosedBoundedSubsets δ) :
    union hd A B = ⟨(A : Set X) ∪ B,
      hd.isClosedBoundedSet_union A.isClosedBoundedSet B.isClosedBoundedSet⟩ := rfl

@[simp, grind =]
lemma coe_union {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) (A B : ClosedBoundedSubsets δ) :
    ((union hd A B : ClosedBoundedSubsets δ) : Set X) = (A : Set X) ∪ B := rfl

end ClosedBoundedSubsets

/-- The bundled compact hyperspace $\mathcal{C}(X)$ of nonempty compact subsets of
$(X, \tau_\delta^{\mathrm{HS}})$. -/
@[ext]
structure CompactSubsets {X : Type*} (δ : X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty and compact in `hsTopology δ`. -/
  isCompactNonemptySet' : IsCompactNonemptySet δ carrier

namespace CompactSubsets

/-- `CompactSubsets δ` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (δ : X → X → ℝ) : SetLike (CompactSubsets δ) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast]
lemma coe_mk {δ : X → X → ℝ} (A : Set X) (hA : IsCompactNonemptySet δ A) :
    ((mk A hA : CompactSubsets δ) : Set X) = A := rfl

lemma isCompactNonemptySet {δ : X → X → ℝ} (A : CompactSubsets δ) :
    IsCompactNonemptySet δ (A : Set X) := A.isCompactNonemptySet'

lemma nonempty {δ : X → X → ℝ} (A : CompactSubsets δ) : (A : Set X).Nonempty :=
  A.isCompactNonemptySet'.nonempty

lemma isCompactSet {δ : X → X → ℝ} (A : CompactSubsets δ) : IsCompactSet δ (A : Set X) :=
  A.isCompactNonemptySet'.isCompactSet

lemma isClosedBoundedSet {δ : X → X → ℝ} (A : CompactSubsets δ) (hd : IsDislocatedMetric δ) :
    IsClosedBoundedSet δ (A : Set X) := A.isCompactNonemptySet'.isClosedBoundedSet hd

/-- Reinterpret a nonempty compact subset as a member of `ClosedBoundedSubsets δ`. -/
@[expose]
def toClosedBoundedSubsets {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (A : CompactSubsets δ) : ClosedBoundedSubsets δ :=
  ⟨A, A.isClosedBoundedSet hd⟩

@[simp]
lemma coe_toClosedBoundedSubsets {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (A : CompactSubsets δ) :
    ((A.toClosedBoundedSubsets hd : ClosedBoundedSubsets δ) : Set X) = A := rfl

lemma toClosedBoundedSubsets_injective {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) :
    Function.Injective (toClosedBoundedSubsets hd) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : ClosedBoundedSubsets δ → Set X) h)

/-- The singleton $\{x\}$ as an element of `CompactSubsets δ`. -/
@[expose]
def singleton {δ : X → X → ℝ} (x : X) : CompactSubsets δ :=
  ⟨{x}, isCompactNonemptySet_singleton δ x⟩

lemma singleton_def {δ : X → X → ℝ} (x : X) :
    (singleton x : CompactSubsets δ) = ⟨{x}, isCompactNonemptySet_singleton δ x⟩ := rfl

@[simp, grind =]
lemma coe_singleton {δ : X → X → ℝ} (x : X) :
    ((singleton x : CompactSubsets δ) : Set X) = {x} := rfl

/-- Finite union $A \cup B$ in `CompactSubsets δ`. -/
@[expose]
def union {δ : X → X → ℝ} (A B : CompactSubsets δ) : CompactSubsets δ :=
  ⟨(A : Set X) ∪ B, A.isCompactNonemptySet.union B.isCompactNonemptySet⟩

lemma union_def {δ : X → X → ℝ} (A B : CompactSubsets δ) :
    A.union B = ⟨(A : Set X) ∪ B, A.isCompactNonemptySet.union B.isCompactNonemptySet⟩ := rfl

@[simp, grind =]
lemma coe_union {δ : X → X → ℝ} (A B : CompactSubsets δ) :
    ((A.union B : CompactSubsets δ) : Set X) = (A : Set X) ∪ B := rfl

/-- Reinterpret a member of `CompactSubsets δ` as a `TopologicalSpace.NonemptyCompacts` in
`PaperLib.DislocatedMetric.hsTopology δ`. -/
@[expose]
def toNonemptyCompacts {δ : X → X → ℝ} (A : CompactSubsets δ) :
    @TopologicalSpace.NonemptyCompacts X (hsTopology δ) :=
  @TopologicalSpace.NonemptyCompacts.mk X (hsTopology δ)
    (@TopologicalSpace.Compacts.mk X (hsTopology δ) (A : Set X)
      (isCompactSet_iff.mp A.isCompactSet))
    A.nonempty

/-- Reinterpret a `TopologicalSpace.NonemptyCompacts` in `PaperLib.DislocatedMetric.hsTopology δ`
as a member of `CompactSubsets δ`. -/
@[expose]
def ofNonemptyCompacts {δ : X → X → ℝ}
    (K : @TopologicalSpace.NonemptyCompacts X (hsTopology δ)) : CompactSubsets δ :=
  ⟨@TopologicalSpace.Compacts.carrier X (hsTopology δ)
    (@TopologicalSpace.NonemptyCompacts.toCompacts X (hsTopology δ) K),
    @TopologicalSpace.NonemptyCompacts.nonempty' X (hsTopology δ) K,
    isCompactSet_iff.mpr (@TopologicalSpace.Compacts.isCompact' X (hsTopology δ)
      (@TopologicalSpace.NonemptyCompacts.toCompacts X (hsTopology δ) K))⟩

@[simp]
lemma coe_toNonemptyCompacts {δ : X → X → ℝ} (A : CompactSubsets δ) :
    @SetLike.coe (@TopologicalSpace.NonemptyCompacts X (hsTopology δ)) X
      (@TopologicalSpace.NonemptyCompacts.instSetLike X (hsTopology δ))
      A.toNonemptyCompacts = (A : Set X) := rfl

@[simp]
lemma coe_ofNonemptyCompacts {δ : X → X → ℝ}
    (K : @TopologicalSpace.NonemptyCompacts X (hsTopology δ)) :
    (ofNonemptyCompacts K : Set X) =
      @SetLike.coe (@TopologicalSpace.NonemptyCompacts X (hsTopology δ)) X
        (@TopologicalSpace.NonemptyCompacts.instSetLike X (hsTopology δ)) K := rfl

@[simp]
lemma ofNonemptyCompacts_toNonemptyCompacts {δ : X → X → ℝ} (A : CompactSubsets δ) :
    ofNonemptyCompacts A.toNonemptyCompacts = A := by ext; rfl

@[simp]
lemma toNonemptyCompacts_ofNonemptyCompacts {δ : X → X → ℝ}
    (K : @TopologicalSpace.NonemptyCompacts X (hsTopology δ)) :
    (ofNonemptyCompacts K).toNonemptyCompacts = K := by
  let _ : TopologicalSpace X := hsTopology δ
  ext; rfl

/-- Canonical equivalence between `CompactSubsets δ` and
`@TopologicalSpace.NonemptyCompacts X (hsTopology δ)`. -/
@[expose]
def equivNonemptyCompacts (δ : X → X → ℝ) :
    CompactSubsets δ ≃ @TopologicalSpace.NonemptyCompacts X (hsTopology δ) where
  toFun := toNonemptyCompacts
  invFun := ofNonemptyCompacts
  left_inv := ofNonemptyCompacts_toNonemptyCompacts
  right_inv := toNonemptyCompacts_ofNonemptyCompacts

@[simp]
lemma equivNonemptyCompacts_apply {δ : X → X → ℝ} (A : CompactSubsets δ) :
    equivNonemptyCompacts δ A = A.toNonemptyCompacts := rfl

@[simp]
lemma equivNonemptyCompacts_symm_apply {δ : X → X → ℝ}
    (K : @TopologicalSpace.NonemptyCompacts X (hsTopology δ)) :
    (equivNonemptyCompacts δ).symm K = ofNonemptyCompacts K := rfl

end CompactSubsets

end Hyperspaces

/-! ### Point-to-Set Distance $\delta(x, A)$ and Directional Excess $\sigma_\delta(A, B)$ -/

section PtSetAndSigma

variable {X : Type*}

/-- Point-to-set distance $\delta(x, A) = \inf_{a \in A} \delta(x, a)$ in $(X, \delta)$. -/
@[expose]
noncomputable def ptSetDist (δ : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  sInf ((fun a ↦ δ x a) '' A)

lemma ptSetDist_def (δ : X → X → ℝ) (x : X) (A : Set X) :
    ptSetDist δ x A = sInf ((fun a ↦ δ x a) '' A) := rfl

/-- The distance image $\{\delta(x, a) \mid a \in A\}$ is bounded below by $0$. -/
theorem IsDislocatedMetric.bddBelow_image_dist {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) (A : Set X) : BddBelow ((fun a ↦ δ x a) '' A) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hd.nonneg x a⟩

/-- Point-to-set distance $\delta(x, A)$ is nonnegative for nonempty $A \subseteq X$. -/
theorem IsDislocatedMetric.ptSetDist_nonneg {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) {A : Set X} (hA : A.Nonempty) : 0 ≤ ptSetDist δ x A :=
  le_csInf (hA.image _) (by rintro _ ⟨a, _, rfl⟩; exact hd.nonneg x a)

/-- Half self-distance lower bound: $\frac{1}{2}\delta(x, x) \le \delta(x, A)$ for every nonempty
subset $A \subseteq X$. -/
theorem IsDislocatedMetric.half_self_le_ptSetDist {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) {A : Set X} (hA : A.Nonempty) : δ x x / 2 ≤ ptSetDist δ x A :=
  le_csInf (hA.image _) (by rintro _ ⟨a, _, rfl⟩; linarith [hd.self_le_two_mul x a])

/-- For every $a \in A$, $\delta(x, A) \le \delta(x, a)$. -/
theorem IsDislocatedMetric.ptSetDist_le_of_mem {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) {A : Set X} {a : X} (ha : a ∈ A) : ptSetDist δ x A ≤ δ x a :=
  csInf_le (hd.bddBelow_image_dist x A) ⟨a, ha, rfl⟩

/-- Greatest-lower-bound characterization of $\delta(x, A)$ for nonempty $A \subseteq X$. -/
theorem IsDislocatedMetric.le_ptSetDist_iff {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ ptSetDist δ x A ↔ ∀ a ∈ A, r ≤ δ x a := by
  rw [ptSetDist_def, le_csInf_iff (hd.bddBelow_image_dist x A) (hA.image _)]
  simp

/-- $\varepsilon$-approximation for point-to-set distance: if $A$ is nonempty and
$\delta(x, A) < r$, then there exists $a \in A$ such that $\delta(x, a) < r$. -/
theorem IsDislocatedMetric.exists_dist_lt_of_ptSetDist_lt {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ}
    (hr : ptSetDist δ x A < r) : ∃ a ∈ A, δ x a < r := by
  rw [ptSetDist_def, csInf_lt_iff (hd.bddBelow_image_dist x A) (hA.image _)] at hr
  rcases hr with ⟨_, ⟨a, ha, rfl⟩, hlt⟩
  exact ⟨a, ha, hlt⟩

/-- Point-to-set distance to a singleton equals pairwise distance:
$\delta(x, \{y\}) = \delta(x, y)$. -/
@[simp]
theorem ptSetDist_singleton (δ : X → X → ℝ) (x y : X) :
    ptSetDist δ x ({y} : Set X) = δ x y := by
  simp [ptSetDist_def]

/-- Triangle inequality for point-to-set distance: $\delta(x, A) \le \delta(x, y) + \delta(y, A)$
for every nonempty $A \subseteq X$. -/
theorem IsDislocatedMetric.ptSetDist_triangle {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x y : X) {A : Set X} (hA : A.Nonempty) :
    ptSetDist δ x A ≤ δ x y + ptSetDist δ y A := by
  have hle : ptSetDist δ x A - δ x y ≤ ptSetDist δ y A := by
    rw [hd.le_ptSetDist_iff hA]
    intro a ha
    linarith [hd.ptSetDist_le_of_mem x ha, hd.triangle x y a]
  linarith

/-- If $\delta(x, A) = 0$ for nonempty $A \subseteq X$, then $x$ lies in the
$\tau_\delta^{\mathrm{HS}}$-closure of $A$. -/
theorem IsDislocatedMetric.mem_closure_hsTopology_of_ptSetDist_eq_zero {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A : Set X} (hA : A.Nonempty) {x : X}
    (hx : ptSetDist δ x A = 0) : x ∈ @closure X (hsTopology δ) A := by
  rw [@mem_closure_iff_nhds X (hsTopology δ) x A]
  intro U hU
  rcases hd.mem_nhds_hsTopology_iff.mp hU with ⟨r, hr, hball⟩
  rcases hd.exists_dist_lt_of_ptSetDist_lt hA (by linarith : ptSetDist δ x A < r) with
    ⟨a, haA, hxa⟩
  exact ⟨a, hball (Or.inr hxa), haA⟩

/-- If $A$ is nonempty and closed in `hsTopology δ`, then $\delta(x, A) = 0$ implies $x \in A$. -/
theorem IsDislocatedMetric.mem_of_ptSetDist_eq_zero {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A : Set X} (hA : A.Nonempty) (hclosed : IsClosedSet δ A)
    {x : X} (hx : ptSetDist δ x A = 0) : x ∈ A := by
  have hcl := hd.mem_closure_hsTopology_of_ptSetDist_eq_zero hA hx
  rw [isClosedSet_iff] at hclosed
  rwa [@IsClosed.closure_eq X (hsTopology δ) A hclosed] at hcl

/-- Antitonicity of point-to-set distance in its set argument: if $A$ is nonempty and
$A \subseteq B$, then $\delta(x, B) \le \delta(x, A)$. -/
theorem IsDislocatedMetric.ptSetDist_mono_right {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    (x : X) {A B : Set X} (hA : A.Nonempty) (hAB : A ⊆ B) :
    ptSetDist δ x B ≤ ptSetDist δ x A :=
  csInf_le_csInf (hd.bddBelow_image_dist x B) (hA.image _) (image_mono hAB)

/-- On a metric space, `PaperLib.DislocatedMetric.ptSetDist dist x A` agrees with
`Metric.infDist x A` for every nonempty subset $A \subseteq X$. -/
theorem ptSetDist_dist_eq_infDist [MetricSpace X] (x : X) {A : Set X} (hA : A.Nonempty) :
    ptSetDist (dist : X → X → ℝ) x A = Metric.infDist x A := by
  rw [ptSetDist_def]
  exact (Metric.isGLB_infDist (x := x) hA).sInf_eq

/-- Directional excess $\sigma_\delta(A, B) = \sup_{a \in A} \delta(a, B)$ in $(X, \delta)$. -/
@[expose]
noncomputable def sigmaDist (δ : X → X → ℝ) (A B : Set X) : ℝ :=
  sSup ((fun a ↦ ptSetDist δ a B) '' A)

lemma sigmaDist_def (δ : X → X → ℝ) (A B : Set X) :
    sigmaDist δ A B = sSup ((fun a ↦ ptSetDist δ a B) '' A) := rfl

/-- If $A$ is $\delta$-bounded and $B$ is nonempty, then $\{\delta(a, B) \mid a \in A\}$ is
bounded above in $\mathbb{R}$. -/
theorem IsDislocatedMetric.bddAbove_image_ptSetDist {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hA : IsBoundedSet δ A) (hB : B.Nonempty) :
    BddAbove ((fun a ↦ ptSetDist δ a B) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · rcases hB with ⟨b₀, hb₀⟩
    rw [isBoundedSet_iff] at hA
    rcases hA with ⟨M, _, hM⟩
    refine ⟨M + δ a₀ b₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    calc
      ptSetDist δ a B ≤ δ a b₀ := hd.ptSetDist_le_of_mem a hb₀
      _ ≤ δ a a₀ + δ a₀ b₀ := hd.triangle a a₀ b₀
      _ ≤ M + δ a₀ b₀ := add_le_add (hM a ha a₀ ha₀) le_rfl

/-- For $\delta$-bounded $A$ and nonempty $B$, every $a \in A$ satisfies
$\delta(a, B) \le \sigma_\delta(A, B)$. -/
theorem IsDislocatedMetric.ptSetDist_le_sigmaDist {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hA : IsBoundedSet δ A) (hB : B.Nonempty) {a : X} (ha : a ∈ A) :
    ptSetDist δ a B ≤ sigmaDist δ A B :=
  le_csSup (hd.bddAbove_image_ptSetDist hA hB) ⟨a, ha, rfl⟩

/-- Nonnegativity of $\sigma_\delta(A, B)$ when $A$ is nonempty and $\delta$-bounded and $B$ is
nonempty. -/
theorem IsDislocatedMetric.sigmaDist_nonneg {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A) (hBne : B.Nonempty) :
    0 ≤ sigmaDist δ A B := by
  rcases hAne with ⟨a, ha⟩
  exact (hd.ptSetDist_nonneg a hBne).trans (hd.ptSetDist_le_sigmaDist hAbdd hBne ha)

/-- Least-upper-bound characterization of $\sigma_\delta(A, B)$ for nonempty $\delta$-bounded $A$
and nonempty $B$. -/
theorem IsDislocatedMetric.sigmaDist_le_iff {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A) (hBne : B.Nonempty)
    {r : ℝ} : sigmaDist δ A B ≤ r ↔ ∀ a ∈ A, ptSetDist δ a B ≤ r := by
  rw [sigmaDist_def, csSup_le_iff (hd.bddAbove_image_ptSetDist hAbdd hBne) (hAne.image _)]
  simp

@[simp]
theorem sigmaDist_singleton_left (δ : X → X → ℝ) (x : X) (B : Set X) :
    sigmaDist δ ({x} : Set X) B = ptSetDist δ x B := by
  simp [sigmaDist_def]

/-- Directional excess between singletons equals pairwise distance:
$\sigma_\delta(\{x\}, \{y\}) = \delta(x, y)$. -/
theorem sigmaDist_singleton (δ : X → X → ℝ) (x y : X) :
    sigmaDist δ ({x} : Set X) ({y} : Set X) = δ x y := by
  simp

/-- Triangle inequality for directional excess:
$\sigma_\delta(A, B) \le \sigma_\delta(A, C) + \sigma_\delta(C, B)$. -/
theorem IsDislocatedMetric.sigmaDist_triangle {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B C : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hCne : C.Nonempty) (hCbdd : IsBoundedSet δ C) :
    sigmaDist δ A B ≤ sigmaDist δ A C + sigmaDist δ C B := by
  rw [hd.sigmaDist_le_iff hAne hAbdd hBne]
  intro a ha
  have hle : ptSetDist δ a B - sigmaDist δ C B ≤ ptSetDist δ a C := by
    rw [hd.le_ptSetDist_iff hCne]
    intro c hc
    linarith [hd.ptSetDist_triangle a c hBne, hd.ptSetDist_le_sigmaDist hCbdd hBne hc]
  linarith [hd.ptSetDist_le_sigmaDist hAbdd hCne ha]

/-- Antitonicity of directional excess in the second argument: if $A$ is nonempty and
$\delta$-bounded, $B$ is nonempty, and $B \subseteq C$, then
$\sigma_\delta(A, C) \le \sigma_\delta(A, B)$. -/
theorem IsDislocatedMetric.sigmaDist_mono_right {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B C : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A) (hBne : B.Nonempty)
    (hBC : B ⊆ C) : sigmaDist δ A C ≤ sigmaDist δ A B := by
  rw [hd.sigmaDist_le_iff hAne hAbdd (hBne.mono hBC)]
  exact fun a ha ↦
    (hd.ptSetDist_mono_right a hBne hBC).trans (hd.ptSetDist_le_sigmaDist hAbdd hBne ha)

/-- Left union identity for directional excess:
$\sigma_\delta(A \cup B, C) = \max\{\sigma_\delta(A, C), \sigma_\delta(B, C)\}$. -/
theorem IsDislocatedMetric.sigmaDist_union_left {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B C : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) (hCne : C.Nonempty) :
    sigmaDist δ (A ∪ B) C = max (sigmaDist δ A C) (sigmaDist δ B C) := by
  have hABne : (A ∪ B).Nonempty := hAne.mono subset_union_left
  have hABbdd : IsBoundedSet δ (A ∪ B) := hd.isBoundedSet_union hAbdd hBbdd
  refine le_antisymm ?_ ?_
  · rw [hd.sigmaDist_le_iff hABne hABbdd hCne]
    rintro x (hxA | hxB)
    · exact (hd.ptSetDist_le_sigmaDist hAbdd hCne hxA).trans (le_max_left _ _)
    · exact (hd.ptSetDist_le_sigmaDist hBbdd hCne hxB).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [hd.sigmaDist_le_iff hAne hAbdd hCne]
      exact fun a ha ↦ hd.ptSetDist_le_sigmaDist hABbdd hCne (subset_union_left ha)
    · rw [hd.sigmaDist_le_iff hBne hBbdd hCne]
      exact fun b hb ↦ hd.ptSetDist_le_sigmaDist hABbdd hCne (subset_union_right hb)

end PtSetAndSigma

/-! ### Dislocated Hausdorff Distance $H_\delta$ on $\mathcal{B}(X)$ and $\mathcal{C}(X)$ -/

section Hausdorff

variable {X : Type*}

/-- Dislocated Hausdorff distance
$H_\delta(A, B) = \max\{\sigma_\delta(A, B),\; \sigma_\delta(B, A)\}$ in $(X, \delta)$. -/
@[expose]
noncomputable def hausdorffDist (δ : X → X → ℝ) (A B : Set X) : ℝ :=
  max (sigmaDist δ A B) (sigmaDist δ B A)

lemma hausdorffDist_def (δ : X → X → ℝ) (A B : Set X) :
    hausdorffDist δ A B = max (sigmaDist δ A B) (sigmaDist δ B A) := rfl

/-- Symmetry of the dislocated Hausdorff distance. -/
theorem hausdorffDist_symm (δ : X → X → ℝ) (A B : Set X) :
    hausdorffDist δ A B = hausdorffDist δ B A := max_comm _ _

/-- Self-distance under $H_\delta$: $H_\delta(A, A) = \sigma_\delta(A, A)$. -/
theorem hausdorffDist_self_eq_sigmaDist (δ : X → X → ℝ) (A : Set X) :
    hausdorffDist δ A A = sigmaDist δ A A := max_self _

/-- Left excess bound: $\sigma_\delta(A, B) \le H_\delta(A, B)$. -/
theorem sigmaDist_le_hausdorffDist_left (δ : X → X → ℝ) (A B : Set X) :
    sigmaDist δ A B ≤ hausdorffDist δ A B := le_max_left _ _

/-- Right excess bound: $\sigma_\delta(B, A) \le H_\delta(A, B)$. -/
theorem sigmaDist_le_hausdorffDist_right (δ : X → X → ℝ) (A B : Set X) :
    sigmaDist δ B A ≤ hausdorffDist δ A B := le_max_right _ _

/-- Point-to-set bound by $H_\delta$: if $A$ is $\delta$-bounded, $B$ is nonempty, and $a \in A$,
then $\delta(a, B) \le H_\delta(A, B)$. -/
theorem IsDislocatedMetric.ptSetDist_le_hausdorffDist {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X} (hA : IsBoundedSet δ A) (hB : B.Nonempty)
    {a : X} (ha : a ∈ A) : ptSetDist δ a B ≤ hausdorffDist δ A B :=
  (hd.ptSetDist_le_sigmaDist hA hB ha).trans (sigmaDist_le_hausdorffDist_left δ A B)

/-- Symmetric point-to-set bound by $H_\delta$: if $A$ is nonempty, $B$ is $\delta$-bounded, and
$b \in B$, then $\delta(b, A) \le H_\delta(A, B)$. -/
theorem IsDislocatedMetric.ptSetDist_le_hausdorffDist_right {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X} (hA : A.Nonempty) (hB : IsBoundedSet δ B)
    {b : X} (hb : b ∈ B) : ptSetDist δ b A ≤ hausdorffDist δ A B :=
  (hd.ptSetDist_le_sigmaDist hB hA hb).trans (sigmaDist_le_hausdorffDist_right δ A B)

/-- Nonnegativity of $H_\delta(A, B)$ on nonempty $\delta$-bounded subsets. -/
theorem IsDislocatedMetric.hausdorffDist_nonneg {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A) (hBne : B.Nonempty) :
    0 ≤ hausdorffDist δ A B :=
  (hd.sigmaDist_nonneg hAne hAbdd hBne).trans (sigmaDist_le_hausdorffDist_left δ A B)

/-- Upper-bound characterization of $H_\delta(A, B)$ for nonempty $\delta$-bounded subsets. -/
theorem IsDislocatedMetric.hausdorffDist_le_iff {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) {r : ℝ} :
    hausdorffDist δ A B ≤ r ↔
      (∀ a ∈ A, ptSetDist δ a B ≤ r) ∧ ∀ b ∈ B, ptSetDist δ b A ≤ r := by
  rw [hausdorffDist_def, max_le_iff, hd.sigmaDist_le_iff hAne hAbdd hBne,
    hd.sigmaDist_le_iff hBne hBbdd hAne]

/-- Dislocated Hausdorff distance between singletons equals pairwise distance:
$H_\delta(\{x\}, \{y\}) = \delta(x, y)$. -/
theorem IsDislocatedMetric.hausdorffDist_singleton {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (x y : X) :
    hausdorffDist δ ({x} : Set X) ({y} : Set X) = δ x y := by
  rw [hausdorffDist_def, sigmaDist_singleton, sigmaDist_singleton, hd.symm y x, max_self]

/-- Zero-distance separation on $\mathcal{B}(X)$: $H_\delta(A, B) = 0 \implies A = B$. -/
theorem IsDislocatedMetric.eq_of_hausdorffDist_eq_zero {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X} (hA : IsClosedBoundedSet δ A)
    (hB : IsClosedBoundedSet δ B) (h0 : hausdorffDist δ A B = 0) : A = B := by
  have hle : hausdorffDist δ A B ≤ 0 := h0.le
  rw [hd.hausdorffDist_le_iff hA.nonempty hA.isBoundedSet hB.nonempty hB.isBoundedSet] at hle
  refine Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · exact hd.mem_of_ptSetDist_eq_zero hB.nonempty hB.isClosedSet
      (le_antisymm (hle.1 a ha) (hd.ptSetDist_nonneg a hB.nonempty))
  · exact hd.mem_of_ptSetDist_eq_zero hA.nonempty hA.isClosedSet
      (le_antisymm (hle.2 b hb) (hd.ptSetDist_nonneg b hA.nonempty))

/-- Self-distance characterization on $\mathcal{B}(X)$: $H_\delta(A, A) = 0$ if and only if
$\delta(a, a) = 0$ for every $a \in A$. -/
theorem IsDislocatedMetric.hausdorffDist_self_eq_zero_iff {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A : Set X} (hA : IsClosedBoundedSet δ A) :
    hausdorffDist δ A A = 0 ↔ ∀ a ∈ A, δ a a = 0 := by
  rw [hausdorffDist_self_eq_sigmaDist]
  constructor
  · intro h0 a ha
    have h1 := hd.half_self_le_ptSetDist a hA.nonempty
    have h2 := hd.ptSetDist_le_sigmaDist hA.isBoundedSet hA.nonempty ha
    linarith [hd.nonneg a a]
  · intro hzero
    refine le_antisymm ?_ (hd.sigmaDist_nonneg hA.nonempty hA.isBoundedSet hA.nonempty)
    rw [hd.sigmaDist_le_iff hA.nonempty hA.isBoundedSet hA.nonempty]
    exact fun a ha ↦ (hd.ptSetDist_le_of_mem a ha).trans_eq (hzero a ha)

/-- Characterization of $H_\delta(A, B) = 0$ on $\mathcal{B}(X)$: $H_\delta(A, B) = 0$ if and
only if $A = B$ and $\delta(a, a) = 0$ for all $a \in A$. -/
theorem IsDislocatedMetric.hausdorffDist_eq_zero_iff {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X} (hA : IsClosedBoundedSet δ A)
    (hB : IsClosedBoundedSet δ B) :
    hausdorffDist δ A B = 0 ↔ A = B ∧ ∀ a ∈ A, δ a a = 0 := by
  constructor
  · intro h0
    have hAB : A = B := hd.eq_of_hausdorffDist_eq_zero hA hB h0
    refine ⟨hAB, ?_⟩
    subst hAB
    exact (hd.hausdorffDist_self_eq_zero_iff hA).mp h0
  · rintro ⟨rfl, hzero⟩
    exact (hd.hausdorffDist_self_eq_zero_iff hA).mpr hzero

/-- Triangle inequality for the dislocated Hausdorff distance on nonempty $\delta$-bounded
subsets: $H_\delta(A, B) \le H_\delta(A, C) + H_\delta(C, B)$. -/
theorem IsDislocatedMetric.hausdorffDist_triangle {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {A B C : Set X} (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B)
    (hCne : C.Nonempty) (hCbdd : IsBoundedSet δ C) :
    hausdorffDist δ A B ≤ hausdorffDist δ A C + hausdorffDist δ C B := by
  rw [hausdorffDist_def, max_le_iff]
  constructor
  · exact (hd.sigmaDist_triangle hAne hAbdd hBne hCne hCbdd).trans
      (add_le_add (sigmaDist_le_hausdorffDist_left δ A C)
        (sigmaDist_le_hausdorffDist_left δ C B))
  · calc
      sigmaDist δ B A ≤ sigmaDist δ B C + sigmaDist δ C A :=
        hd.sigmaDist_triangle hBne hBbdd hAne hCne hCbdd
      _ ≤ hausdorffDist δ A C + hausdorffDist δ C B := by
        rw [add_comm]
        exact add_le_add (sigmaDist_le_hausdorffDist_right δ A C)
          (sigmaDist_le_hausdorffDist_right δ C B)

/-- The closed-bounded hyperspace $(\mathcal{B}(X), H_\delta)$ is a dislocated metric space. -/
theorem IsDislocatedMetric.isDislocatedMetric_hausdorffDist_closedBoundedSubsets
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) :
    IsDislocatedMetric (fun A B : ClosedBoundedSubsets δ ↦ hausdorffDist δ A B) := by
  refine ⟨fun A B ↦ hd.hausdorffDist_nonneg A.nonempty A.isBoundedSet B.nonempty,
    fun A B h0 ↦ ?_, fun A B ↦ hausdorffDist_symm δ A B, fun A B C ↦ ?_⟩
  · exact SetLike.coe_injective (hd.eq_of_hausdorffDist_eq_zero A.isClosedBoundedSet
      B.isClosedBoundedSet h0)
  · exact hd.hausdorffDist_triangle A.nonempty A.isBoundedSet C.nonempty C.isBoundedSet
      B.nonempty B.isBoundedSet

/-- The compact hyperspace $(\mathcal{C}(X), H_\delta)$ is a dislocated metric space. -/
theorem IsDislocatedMetric.isDislocatedMetric_hausdorffDist_compactSubsets
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) :
    IsDislocatedMetric (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) := by
  have hcb := hd.isDislocatedMetric_hausdorffDist_closedBoundedSubsets
  refine ⟨fun A B ↦ hcb.nonneg (A.toClosedBoundedSubsets hd) (B.toClosedBoundedSubsets hd),
    fun A B h0 ↦ ?_, fun A B ↦ hausdorffDist_symm δ A B, fun A B C ↦ ?_⟩
  · exact A.toClosedBoundedSubsets_injective hd (hcb.eq_of_zero h0)
  · exact hcb.triangle (A.toClosedBoundedSubsets hd) (B.toClosedBoundedSubsets hd)
      (C.toClosedBoundedSubsets hd)

/-- Union inequality for the dislocated Hausdorff distance:
$H_\delta(R \cup S, U \cup V) \le \max\{H_\delta(R, U), H_\delta(S, V)\}$. -/
theorem IsDislocatedMetric.hausdorffDist_union_le {δ : X → X → ℝ} (hd : IsDislocatedMetric δ)
    {R S U V : Set X} (hRne : R.Nonempty) (hRbdd : IsBoundedSet δ R)
    (hSne : S.Nonempty) (hSbdd : IsBoundedSet δ S)
    (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U)
    (hVne : V.Nonempty) (hVbdd : IsBoundedSet δ V) :
    hausdorffDist δ (R ∪ S) (U ∪ V) ≤ max (hausdorffDist δ R U) (hausdorffDist δ S V) := by
  have hdir : ∀ {A B C D : Set X}, A.Nonempty → IsBoundedSet δ A →
      B.Nonempty → IsBoundedSet δ B → C.Nonempty → D.Nonempty →
      sigmaDist δ (A ∪ B) (C ∪ D) ≤ max (hausdorffDist δ A C) (hausdorffDist δ B D) := by
    intro A B C D hAne hAbdd hBne hBbdd hCne hDne
    rw [hd.sigmaDist_union_left hAne hAbdd hBne hBbdd (hCne.mono subset_union_left)]
    refine max_le ?_ ?_
    · exact (hd.sigmaDist_mono_right hAne hAbdd hCne subset_union_left).trans
        ((sigmaDist_le_hausdorffDist_left δ A C).trans (le_max_left _ _))
    · exact (hd.sigmaDist_mono_right hBne hBbdd hDne subset_union_right).trans
        ((sigmaDist_le_hausdorffDist_left δ B D).trans (le_max_right _ _))
  rw [hausdorffDist_def, max_le_iff]
  refine ⟨hdir hRne hRbdd hSne hSbdd hUne hVne, ?_⟩
  rw [hausdorffDist_symm δ R U, hausdorffDist_symm δ S V]
  exact hdir hUne hUbdd hVne hVbdd hRne hSne

/-- On a metric space, `PaperLib.DislocatedMetric.hausdorffDist dist A B` agrees with
`Metric.hausdorffDist A B` for all nonempty bounded subsets $A, B \subseteq X$. -/
theorem hausdorffDist_dist_eq [MetricSpace X] {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) :
    hausdorffDist (dist : X → X → ℝ) A B = Metric.hausdorffDist A B := by
  have hd : IsDislocatedMetric (dist : X → X → ℝ) := isDislocatedMetric_dist
  have hAbdd' : IsBoundedSet (dist : X → X → ℝ) A := isBoundedSet_dist_iff.mpr hAbdd
  have hBbdd' : IsBoundedSet (dist : X → X → ℝ) B := isBoundedSet_dist_iff.mpr hBbdd
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  refine le_antisymm ?_ ?_
  · rw [hd.hausdorffDist_le_iff hAne hAbdd' hBne hBbdd']
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ptSetDist_dist_eq_infDist a hBne]
      exact Metric.infDist_le_hausdorffDist_of_mem ha hfin
    · rw [ptSetDist_dist_eq_infDist b hAne, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])
  · refine Metric.hausdorffDist_le_of_infDist (hd.hausdorffDist_nonneg hAne hAbdd' hBne) ?_ ?_
    · exact fun a ha ↦ (ptSetDist_dist_eq_infDist a hBne) ▸
        hd.ptSetDist_le_hausdorffDist hAbdd' hBne ha
    · exact fun b hb ↦ (ptSetDist_dist_eq_infDist b hAne) ▸
        hd.ptSetDist_le_hausdorffDist_right hAne hBbdd' hb

end Hausdorff

/-! ### Comparison with $H_{d_0}$ and $0$-Completeness of $(\mathcal{C}(X), H_\delta)$ -/

section ComparisonAndCompleteness

variable {X : Type*}

/-- Point-to-set comparison with the zero-diagonal induced metric:
$d_0(x, S) \le \delta(x, S)$ for every nonempty subset $S \subseteq X$. -/
theorem IsDislocatedMetric.infDist_zeroDiag_le_ptSetDist {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (x : X) {S : Set X} (hS : S.Nonempty) :
    @Metric.infDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace x S ≤ ptSetDist δ x S := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  rw [hd.le_ptSetDist_iff hS]
  intro s hs
  calc
    Metric.infDist x S ≤ dist x s := Metric.infDist_le_dist_of_mem hs
    _ = zeroDiagDist δ x s := hd.zeroDiagMetricSpace_dist x s
    _ ≤ δ x s := hd.zeroDiagDist_le x s

/-- Outside $S$, point-to-set distances under $\delta$ and $d_0$ coincide: if $x \notin S$ and
$S$ is nonempty, then $\delta(x, S) = d_0(x, S)$. -/
theorem IsDislocatedMetric.ptSetDist_eq_infDist_zeroDiag_of_notMem {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {x : X} {S : Set X} (hS : S.Nonempty) (hx : x ∉ S) :
    ptSetDist δ x S = @Metric.infDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace x S := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  refine le_antisymm ?_ (hd.infDist_zeroDiag_le_ptSetDist x hS)
  rw [Metric.le_infDist hS]
  intro s hs
  have hxs : x ≠ s := fun heq ↦ hx (heq ▸ hs)
  rw [hd.zeroDiagMetricSpace_dist, zeroDiagDist_of_ne hxs]
  exact hd.ptSetDist_le_of_mem x hs

/-- Lower comparison bound with the zero-diagonal Hausdorff metric:
$H_{d_0}(A, B) \le H_\delta(A, B)$ for all nonempty $\delta$-bounded $A, B \subseteq X$. -/
theorem IsDislocatedMetric.hausdorffDist_zeroDiag_le {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) :
    @Metric.hausdorffDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B ≤
      hausdorffDist δ A B := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  refine Metric.hausdorffDist_le_of_infDist (hd.hausdorffDist_nonneg hAne hAbdd hBne) ?_ ?_
  · exact fun a ha ↦ (hd.infDist_zeroDiag_le_ptSetDist a hBne).trans
      (hd.ptSetDist_le_hausdorffDist hAbdd hBne ha)
  · exact fun b hb ↦ (hd.infDist_zeroDiag_le_ptSetDist b hAne).trans
      (hd.ptSetDist_le_hausdorffDist_right hAne hBbdd hb)

/-- Upper comparison bound with the zero-diagonal Hausdorff metric:
$H_\delta(A, B) \le \max\{H_{d_0}(A, B),\; H_\delta(A, A),\; H_\delta(B, B)\}$
for all nonempty $\delta$-bounded $A, B \subseteq X$. -/
theorem IsDislocatedMetric.hausdorffDist_le_max_zeroDiag {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) :
    hausdorffDist δ A B ≤
      max (@Metric.hausdorffDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B)
        (max (hausdorffDist δ A A) (hausdorffDist δ B B)) := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne
      (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hAbdd)
      (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hBbdd)
  rw [hd.hausdorffDist_le_iff hAne hAbdd hBne hBbdd]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases haB : a ∈ B
    · exact (hd.ptSetDist_le_hausdorffDist hBbdd hBne haB).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hd.ptSetDist_eq_infDist_zeroDiag_of_notMem hBne haB]
      exact (Metric.infDist_le_hausdorffDist_of_mem ha hfin).trans (le_max_left _ _)
  · by_cases hbA : b ∈ A
    · exact (hd.ptSetDist_le_hausdorffDist hAbdd hAne hbA).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hd.ptSetDist_eq_infDist_zeroDiag_of_notMem hAne hbA, Metric.hausdorffDist_comm]
      exact (Metric.infDist_le_hausdorffDist_of_mem hb
        (by rwa [Metric.hausdorffEDist_comm])).trans (le_max_left _ _)

/-- Equality $H_\delta(A, B) = H_{d_0}(A, B)$ when $A$ and $B$ are disjoint. -/
theorem IsDislocatedMetric.hausdorffDist_eq_zeroDiag_of_disjoint {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) (hdisj : Disjoint A B) :
    hausdorffDist δ A B =
      @Metric.hausdorffDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne
      (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hAbdd)
      (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hBbdd)
  refine le_antisymm ?_ (hd.hausdorffDist_zeroDiag_le hAne hAbdd hBne hBbdd)
  rw [hd.hausdorffDist_le_iff hAne hAbdd hBne hBbdd]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hd.ptSetDist_eq_infDist_zeroDiag_of_notMem hBne (hdisj.notMem_of_mem_left ha)]
    exact Metric.infDist_le_hausdorffDist_of_mem ha hfin
  · rw [hd.ptSetDist_eq_infDist_zeroDiag_of_notMem hAne (hdisj.notMem_of_mem_right hb),
      Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])

/-- Equality $H_\delta(A, B) = H_{d_0}(A, B)$ whenever $H_\delta(A, A) = H_\delta(B, B) = 0$. -/
theorem IsDislocatedMetric.hausdorffDist_eq_zeroDiag_of_self_eq_zero {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {A B : Set X}
    (hAne : A.Nonempty) (hAbdd : IsBoundedSet δ A)
    (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B)
    (hAA : hausdorffDist δ A A = 0) (hBB : hausdorffDist δ B B = 0) :
    hausdorffDist δ A B =
      @Metric.hausdorffDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B := by
  refine le_antisymm ?_ (hd.hausdorffDist_zeroDiag_le hAne hAbdd hBne hBbdd)
  have hle := hd.hausdorffDist_le_max_zeroDiag hAne hAbdd hBne hBbdd
  have hnn : 0 ≤ @Metric.hausdorffDist X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B :=
    @Metric.hausdorffDist_nonneg X hd.zeroDiagMetricSpace.toPseudoMetricSpace A B
  rw [hAA, hBB, max_self, max_eq_left hnn] at hle
  exact hle

/-- Completeness transfer: if $(X, \delta)$ is $0$-complete, then the compact hyperspace
$(\mathcal{C}(X), H_\delta)$ is $0$-complete. -/
theorem IsDislocatedMetric.isZeroComplete_hausdorffDist_compactSubsets {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) (hcomp : IsZeroComplete δ) :
    IsZeroComplete (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) := by
  let _ : MetricSpace X := hd.zeroDiagMetricSpace
  have instComp : CompleteSpace X := hd.isZeroComplete_iff_completeSpace_zeroDiagMetric.mp hcomp
  intro A hA
  let K : ℕ → TopologicalSpace.NonemptyCompacts X := fun n ↦
    ⟨⟨(A n : Set X), by
      rw [← hd.hsTopology_eq_zeroDiagMetric]
      exact isCompactSet_iff.mp (A n).isCompactSet⟩, (A n).nonempty⟩
  have hKcauchy : CauchySeq K := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hA ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    exact (hd.hausdorffDist_zeroDiag_le (A m).nonempty ((A m).isClosedBoundedSet hd).isBoundedSet
      (A n).nonempty ((A n).isClosedBoundedSet hd).isBoundedSet).trans_lt (hN m hm n hn)
  rcases cauchySeq_tendsto_of_complete hKcauchy with ⟨L₀, hL₀⟩
  let L : CompactSubsets δ := ⟨(L₀ : Set X), L₀.nonempty, by
    rw [isCompactSet_iff, hd.hsTopology_eq_zeroDiagMetric]
    exact L₀.isCompact⟩
  have hL_coe : (L : Set X) = (L₀ : Set X) := rfl
  have hL : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (L : Set X)) atTop (nhds 0) := by
    rw [tendsto_iff_dist_tendsto_zero] at hL₀
    simpa [TopologicalSpace.NonemptyCompacts.dist_eq, K, hL_coe] using hL₀
  have hL_diag : ∀ a ∈ (L : Set X), δ a a = 0 := by
    intro a haL
    by_contra hne
    have haa_pos : 0 < δ a a := lt_of_le_of_ne (hd.nonneg a a) (Ne.symm hne)
    rcases Metric.tendsto_atTop.mp hL (δ a a / 2) (half_pos haa_pos) with ⟨N₁, hN₁⟩
    rcases hA (δ a a / 2) (half_pos haa_pos) with ⟨N₂, hN₂⟩
    let n : ℕ := max N₁ N₂
    have hLcb := L.isClosedBoundedSet hd
    have hAncb := (A n).isClosedBoundedSet hd
    have hfin : Metric.hausdorffEDist (L : Set X) (A n : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty (A n).nonempty
        (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hLcb.isBoundedSet)
        (hd.isBoundedSet_iff_isBounded_zeroDiagMetric.mp hAncb.isBoundedSet)
    have hdist_L_An : Metric.hausdorffDist (L : Set X) (A n : Set X) < δ a a / 2 := by
      have hn := hN₁ n (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg,
        Metric.hausdorffDist_comm] at hn
    rcases Metric.exists_dist_lt_of_hausdorffDist_lt haL hdist_L_An hfin with ⟨y, hyAn, hay⟩
    have hya : y = a := by
      by_contra hne_ya
      rw [hd.zeroDiagMetricSpace_dist, zeroDiagDist_of_ne (Ne.symm hne_ya)] at hay
      linarith [hd.self_le_two_mul a y]
    subst hya
    have hpt := hd.half_self_le_ptSetDist y (A n).nonempty
    have hle_H := hd.ptSetDist_le_hausdorffDist hAncb.isBoundedSet (A n).nonempty hyAn
    have hAn_An := hN₂ n (le_max_right _ _) n (le_max_right _ _)
    linarith
  have hLL : hausdorffDist δ L L = 0 :=
    (hd.hausdorffDist_self_eq_zero_iff (L.isClosedBoundedSet hd)).mpr hL_diag
  refine ⟨L, hd.isDislocatedMetric_hausdorffDist_compactSubsets.convergesToZero_iff_eps.mpr
    fun ε hε ↦ ?_⟩
  rcases Metric.tendsto_atTop.mp hL ε hε with ⟨N₁, hN₁⟩
  rcases hA ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hAncb := (A n).isClosedBoundedSet hd
  have hLcb := L.isClosedBoundedSet hd
  have hbound := hd.hausdorffDist_le_max_zeroDiag hAncb.nonempty hAncb.isBoundedSet
    hLcb.nonempty hLcb.isBoundedSet
  have h1 : Metric.hausdorffDist (A n : Set X) (L : Set X) < ε := by
    have hn1 := hN₁ n ((le_max_left _ _).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hn1
  have h2 : hausdorffDist δ (A n) (A n) < ε :=
    hN₂ n ((le_max_right _ _).trans hn) n ((le_max_right _ _).trans hn)
  rw [hLL] at hbound
  exact lt_of_le_of_lt hbound (max_lt h1 (max_lt h2 hε))

end ComparisonAndCompleteness

/-! ### Concrete Hyperspace Witnesses on $(\mathbb{R}, \delta_{3/2})$ -/

/-- Positive witness: $\{1\} \in \mathcal{B}(\mathbb{R})$ with respect to
`PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
theorem isClosedBoundedSet_singleton_skewThreeHalvesDist :
    IsClosedBoundedSet skewThreeHalvesDist ({1} : Set ℝ) :=
  isDislocatedMetric_skewThreeHalvesDist.isClosedBoundedSet_singleton 1

/-- Negative witness: $\mathbb{R} \notin \mathcal{B}(\mathbb{R})$ with respect to
`PaperLib.DislocatedMetric.skewThreeHalvesDist`. -/
theorem not_isClosedBoundedSet_univ_skewThreeHalvesDist :
    ¬ IsClosedBoundedSet skewThreeHalvesDist (univ : Set ℝ) := by
  intro h
  have hbdd := h.isBoundedSet
  rw [isBoundedSet_iff] at hbdd
  rcases hbdd with ⟨M, _, hM⟩
  have hle : skewThreeHalvesDist (M + 1) 0 ≤ M := hM (M + 1) trivial 0 trivial
  have hne : M + 1 ≠ (0 : ℝ) := by
    have : 0 ≤ M := by simpa using hM 0 trivial 0 trivial
    linarith
  rw [skewThreeHalvesDist_of_ne hne, abs_zero, add_zero] at hle
  linarith [le_abs_self (M + 1)]

/-- Nonzero self-distance witness in the hyperspace:
$H_{\delta_{3/2}}(\{1\}, \{1\}) = \frac{3}{2} \ne 0$. -/
theorem hausdorffDist_singleton_one_skewThreeHalvesDist :
    hausdorffDist skewThreeHalvesDist ({1} : Set ℝ) ({1} : Set ℝ) = (3 / 2 : ℝ) := by
  rw [isDislocatedMetric_skewThreeHalvesDist.hausdorffDist_singleton 1 1, skewThreeHalvesDist_self]
  norm_num

/-- The compact hyperspace $(\mathcal{C}(\mathbb{R}), H_{\delta_{3/2}})$ is $0$-complete. -/
theorem isZeroComplete_hausdorffDist_compactSubsets_skewThreeHalvesDist :
    IsZeroComplete (fun A B : CompactSubsets skewThreeHalvesDist ↦
      hausdorffDist skewThreeHalvesDist A B) :=
  isDislocatedMetric_skewThreeHalvesDist.isZeroComplete_hausdorffDist_compactSubsets
    isZeroComplete_skewThreeHalvesDist

end PaperLib.DislocatedMetric
