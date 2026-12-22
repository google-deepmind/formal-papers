module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Topology.Spectral.Basic

import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# Quarter Separation Axioms, Quasi-Hausdorffness, and Spectral Stone Spaces

This module develops separation axioms lying between $T_0$, $T_1$, and $T_2$ together with their
interactions with spectral and Stone spaces:

1. **Pointwise kernel, isolated, closed, and regular-open points**:
   the open kernel `TopologicalSpace.kerPoint` of a point, kerneled points
   (`TopologicalSpace.IsKerneledPoint`), isolated points (`TopologicalSpace.IsIsolatedPoint`),
   regular-open points (`TopologicalSpace.IsRegularOpenPoint`), and the associated subsets
   `TopologicalSpace.closedPoints`, `TopologicalSpace.kerneledPoints`,
   `TopologicalSpace.isolatedPoints`, and `TopologicalSpace.regularOpenPoints`.
2. **Separation classes, characterizations, and homeomorphism invariance**:
   quarter separation axioms `TopologicalSpace.TQuarterSpace` ($T_{\frac{1}{4}}$),
   `TopologicalSpace.THalfSpace` ($T_{\frac{1}{2}}$), and
   `TopologicalSpace.TThreeQuarterSpace` ($T_{\frac{3}{4}}$); open separation
   `TopologicalSpace.SeparatesOpen` and `TopologicalSpace.TFSpace` ($T_F$);
   `TopologicalSpace.QuasiHausdorffSpace`; `TopologicalSpace.AntiT2Space` (equivalent to nontrivial
   irreducibility); and `TopologicalSpace.IsStoneSpace` (compact, zero-dimensional, $T_0$).
3. **Hierarchy, Hochster's theorem, and Stone equivalences**:
   the chain `T1Space → TThreeQuarterSpace → THalfSpace → TQuarterSpace → T0Space`, equivalence
   `TQuarterSpace ↔ TFSpace`, `TopologicalSpace.t2Space_iff_t1Space_and_quasiHausdorffSpace`,
   spectrality of finite $T_0$ spaces (`Finite.spectralSpace`), Hochster's theorem that every
   spectral space is quasi-Hausdorff (`SpectralSpace.quasiHausdorffSpace`, proved directly via
   compactness of `WithConstructibleTopology X`), Hausdorffness of $T_1$ spectral spaces
   (`SpectralSpace.t2Space_of_t1Space`), the six-way zero-dimensional separation equivalence
   (`ZeroDimensionalSpace.separation_tfae`), and the six-way Stone--spectral equivalence
   (`TopologicalSpace.isStoneSpace_spectral_tfae`, including the $T_{1\frac{1}{2}}$ compact-closed
   condition).
4. **Concrete witnesses**:
   Sierpiński space (`Prop`), the cofinite topology on $\mathbb{N}$ (`CofiniteTopology ℕ`), the
   discrete two-point space `Bool`, and explicit countable and finite counterexamples separating
   $T_0$, $T_{\frac{1}{4}}$, $T_{\frac{1}{2}}$, $T_{\frac{3}{4}}$, $T_1$, compact-closedness, and
   $T_2$.

## Main declarations

- `TopologicalSpace.kerPoint`, `TopologicalSpace.kerPoint_def`, `TopologicalSpace.mem_kerPoint_iff`,
  `TopologicalSpace.kerPoint_eq_nhds_ker`, `TopologicalSpace.mem_kerPoint_iff_specializes`,
  `TopologicalSpace.IsKerneledPoint`, `TopologicalSpace.isKerneledPoint_iff_forall_specializes`,
  `TopologicalSpace.IsIsolatedPoint`, `TopologicalSpace.IsIsolatedPoint.isKerneledPoint`,
  `TopologicalSpace.IsRegularOpenPoint`, `TopologicalSpace.IsRegularOpenPoint.isIsolatedPoint`,
  `TopologicalSpace.closedPoints`, `TopologicalSpace.kerneledPoints`,
  `TopologicalSpace.isolatedPoints`, `TopologicalSpace.regularOpenPoints`,
  `TopologicalSpace.regularOpenPoints_subset_isolatedPoints`,
  `TopologicalSpace.isolatedPoints_subset_kerneledPoints`.
- `TopologicalSpace.TQuarterSpace`, `TopologicalSpace.THalfSpace`,
  `TopologicalSpace.TThreeQuarterSpace`, `TopologicalSpace.SeparatesOpen`,
  `TopologicalSpace.TFSpace`, `TopologicalSpace.QuasiHausdorffSpace`,
  `TopologicalSpace.AntiT2Space`, `TopologicalSpace.IsStoneSpace`, together with elementwise and
  set-equality characterizations and `Homeomorph.*_iff` invariance theorems.
- `TopologicalSpace.tQuarterSpace_iff_tFSpace`, `TopologicalSpace.TQuarterSpace.toT0Space`,
  `TopologicalSpace.t2Space_iff_t1Space_and_quasiHausdorffSpace`,
  `TopologicalSpace.antiT2Space_iff_nontrivial_and_irreducibleSpace`,
  `TopologicalSpace.antiT2Space_iff_irreducibleSpace`, `Finite.spectralSpace`,
  `SpectralSpace.quasiHausdorffSpace`, `SpectralSpace.t2Space_of_t1Space`,
  `ZeroDimensionalSpace.separation_tfae`, `TopologicalSpace.IsStoneSpace.spectralSpace`,
  `TopologicalSpace.isStoneSpace_spectral_tfae`.
- Concrete witnesses on `Prop`, `CofiniteTopology ℕ`, `Bool`, `Option ℕ`, and `Fin 3`.

## References

* J. Abuhlail, A. Alfaraj, *Lower Separation Axioms for X-top Lattices*, arXiv:2510.22355 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Filter Set Topology

section PointClasses

variable {X : Type*} [TopologicalSpace X]

/-- The open kernel $\ker(x)$ of a point $x \in X$ is the intersection of all open subsets of $X$
containing $x$. -/
def kerPoint (x : X) : Set X :=
  ⋂₀ {U : Set X | IsOpen U ∧ x ∈ U}

/-- Explicit equational unfolding of `TopologicalSpace.kerPoint`. -/
lemma kerPoint_def (x : X) : kerPoint x = ⋂₀ {U : Set X | IsOpen U ∧ x ∈ U} := rfl

/-- A point $y$ belongs to `kerPoint x` if and only if every open set containing $x$ also
contains $y$. -/
@[grind =]
theorem mem_kerPoint_iff {x y : X} :
    y ∈ kerPoint x ↔ ∀ U : Set X, IsOpen U → x ∈ U → y ∈ U := by
  simp [kerPoint]

/-- A point $x$ belongs to `kerPoint y` iff $x$ specializes to $y$ ($x \rightsquigarrow y$). -/
theorem mem_kerPoint_iff_specializes {x y : X} : x ∈ kerPoint y ↔ x ⤳ y := by
  rw [mem_kerPoint_iff, specializes_iff_forall_open]

/-- The open kernel `kerPoint x` coincides with the neighborhood filter kernel `(𝓝 x).ker`. -/
theorem kerPoint_eq_nhds_ker (x : X) : kerPoint x = (𝓝 x).ker := by
  ext y; rw [mem_kerPoint_iff_specializes, ker_nhds_eq_specializes, mem_ofPred_eq]

/-- Every point belongs to its own open kernel `kerPoint x`. -/
theorem mem_kerPoint_self (x : X) : x ∈ kerPoint x :=
  mem_kerPoint_iff_specializes.mpr specializes_rfl

/-- The singleton `{x}` is always a subset of `kerPoint x`. -/
theorem singleton_subset_kerPoint (x : X) : ({x} : Set X) ⊆ kerPoint x :=
  singleton_subset_iff.mpr (mem_kerPoint_self x)

/-- In a $T_1$-space, every point has `kerPoint x = {x}`. -/
theorem kerPoint_eq_singleton_of_t1Space [T1Space X] (x : X) : kerPoint x = {x} := by
  rw [kerPoint_eq_nhds_ker, ker_nhds]

/-- A point $x \in X$ is *kerneled* if its open kernel equals `{x}`, i.e., `kerPoint x = {x}`. -/
def IsKerneledPoint (x : X) : Prop := kerPoint x = {x}

/-- Explicit equational unfolding of `TopologicalSpace.IsKerneledPoint`. -/
lemma isKerneledPoint_def (x : X) : IsKerneledPoint x = (kerPoint x = {x}) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsKerneledPoint`. -/
@[grind =]
theorem isKerneledPoint_iff {x : X} : IsKerneledPoint x ↔ kerPoint x = {x} := Iff.rfl

/-- A point $x \in X$ is kerneled if and only if it admits no proper generization: every $y \in X$
with $y \rightsquigarrow x$ satisfies $y = x$. -/
theorem isKerneledPoint_iff_forall_specializes {x : X} :
    IsKerneledPoint x ↔ ∀ y : X, y ⤳ x → y = x := by
  rw [isKerneledPoint_iff, Set.ext_iff]
  refine ⟨fun h y hy ↦ (h y).mp (mem_kerPoint_iff_specializes.mpr hy), fun h y ↦ ?_⟩
  exact ⟨fun hy ↦ h y (mem_kerPoint_iff_specializes.mp hy), fun hy ↦ hy ▸ mem_kerPoint_self x⟩

/-- A point $x \in X$ is *isolated* if the singleton `{x}` is open in $X$. -/
def IsIsolatedPoint (x : X) : Prop := IsOpen ({x} : Set X)

/-- Explicit equational unfolding of `TopologicalSpace.IsIsolatedPoint`. -/
lemma isIsolatedPoint_def (x : X) : IsIsolatedPoint x = IsOpen ({x} : Set X) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsIsolatedPoint`. -/
@[simp, grind =]
theorem isIsolatedPoint_iff {x : X} : IsIsolatedPoint x ↔ IsOpen ({x} : Set X) := Iff.rfl

/-- Every isolated point is a kerneled point. -/
theorem IsIsolatedPoint.isKerneledPoint {x : X} (hx : IsIsolatedPoint x) :
    IsKerneledPoint x := by
  rw [isKerneledPoint_iff]
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_kerPoint x)
  exact mem_kerPoint_iff.mp hy {x} (isIsolatedPoint_iff.mp hx) rfl

/-- A point $x \in X$ is a *regular-open point* if `{x}` is regular open in $X$. -/
def IsRegularOpenPoint (x : X) : Prop := IsRegularOpen ({x} : Set X)

/-- Explicit equational unfolding of `TopologicalSpace.IsRegularOpenPoint`. -/
lemma isRegularOpenPoint_def (x : X) : IsRegularOpenPoint x = IsRegularOpen ({x} : Set X) := rfl

/-- Unfolding characterization of `TopologicalSpace.IsRegularOpenPoint`. -/
@[grind =]
theorem isRegularOpenPoint_iff {x : X} :
    IsRegularOpenPoint x ↔ IsRegularOpen ({x} : Set X) := Iff.rfl

/-- Every regular-open point is an isolated point. -/
theorem IsRegularOpenPoint.isIsolatedPoint {x : X} (hx : IsRegularOpenPoint x) :
    IsIsolatedPoint x :=
  (isRegularOpenPoint_iff.mp hx).isOpen

variable (X) in
/-- The subset of closed points $\{x \in X \mid \text{IsClosed } \{x\}\}$ of a topological space
$X$. -/
def closedPoints : Set X := {x : X | IsClosed ({x} : Set X)}

variable (X) in
/-- Explicit definitional unfolding of `TopologicalSpace.closedPoints`. -/
lemma closedPoints_def : closedPoints X = {x : X | IsClosed ({x} : Set X)} := rfl

/-- Membership characterization for `TopologicalSpace.closedPoints`. -/
@[simp, grind =]
theorem mem_closedPoints_iff {x : X} : x ∈ closedPoints X ↔ IsClosed ({x} : Set X) := Iff.rfl

variable (X) in
/-- The subset of kerneled points $\{x \in X \mid \text{IsKerneledPoint } x\}$ of a topological
space $X$. -/
def kerneledPoints : Set X := {x : X | IsKerneledPoint x}

variable (X) in
/-- Explicit definitional unfolding of `TopologicalSpace.kerneledPoints`. -/
lemma kerneledPoints_def : kerneledPoints X = {x : X | IsKerneledPoint x} := rfl

/-- Membership characterization for `TopologicalSpace.kerneledPoints`. -/
@[simp, grind =]
theorem mem_kerneledPoints_iff {x : X} : x ∈ kerneledPoints X ↔ IsKerneledPoint x := Iff.rfl

variable (X) in
/-- The subset of isolated points $\{x \in X \mid \text{IsIsolatedPoint } x\}$ of a topological
space $X$. -/
def isolatedPoints : Set X := {x : X | IsIsolatedPoint x}

variable (X) in
/-- Explicit definitional unfolding of `TopologicalSpace.isolatedPoints`. -/
lemma isolatedPoints_def : isolatedPoints X = {x : X | IsIsolatedPoint x} := rfl

/-- Membership characterization for `TopologicalSpace.isolatedPoints`. -/
@[simp, grind =]
theorem mem_isolatedPoints_iff {x : X} : x ∈ isolatedPoints X ↔ IsIsolatedPoint x := Iff.rfl

variable (X) in
/-- The subset of regular-open points $\{x \in X \mid \text{IsRegularOpenPoint } x\}$ of a
topological space $X$. -/
def regularOpenPoints : Set X := {x : X | IsRegularOpenPoint x}

variable (X) in
/-- Explicit definitional unfolding of `TopologicalSpace.regularOpenPoints`. -/
lemma regularOpenPoints_def : regularOpenPoints X = {x : X | IsRegularOpenPoint x} := rfl

/-- Membership characterization for `TopologicalSpace.regularOpenPoints`. -/
@[simp, grind =]
theorem mem_regularOpenPoints_iff {x : X} :
    x ∈ regularOpenPoints X ↔ IsRegularOpenPoint x := Iff.rfl

/-- Every regular-open point is isolated: `regularOpenPoints X ⊆ isolatedPoints X`. -/
theorem regularOpenPoints_subset_isolatedPoints :
    regularOpenPoints X ⊆ isolatedPoints X :=
  fun _ hx ↦ (mem_regularOpenPoints_iff.mp hx).isIsolatedPoint

/-- Every isolated point is kerneled: `isolatedPoints X ⊆ kerneledPoints X`. -/
theorem isolatedPoints_subset_kerneledPoints :
    isolatedPoints X ⊆ kerneledPoints X :=
  fun _ hx ↦ (mem_isolatedPoints_iff.mp hx).isKerneledPoint

end PointClasses

end TopologicalSpace

section PointHomeomorph

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms send the open kernel `kerPoint x` onto `kerPoint (e x)`. -/
theorem Homeomorph.image_kerPoint (e : X ≃ₜ Y) (x : X) :
    e '' TopologicalSpace.kerPoint x = TopologicalSpace.kerPoint (e x) := by
  ext y
  rw [Set.mem_image]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨a, ha, rfl⟩
    rw [TopologicalSpace.mem_kerPoint_iff_specializes] at ha ⊢
    exact ha.map e.continuous
  · rw [TopologicalSpace.mem_kerPoint_iff_specializes] at hy ⊢
    have hmap : e (e.symm y) ⤳ e x := by simpa using hy
    exact e.isEmbedding.isInducing.specializes_iff.mp hmap

/-- Homeomorphisms preserve open kernels under preimage. -/
theorem Homeomorph.preimage_kerPoint (e : X ≃ₜ Y) (y : Y) :
    e ⁻¹' TopologicalSpace.kerPoint y = TopologicalSpace.kerPoint (e.symm y) := by
  ext x
  simp only [Set.mem_preimage, TopologicalSpace.mem_kerPoint_iff_specializes]
  rw [← e.isEmbedding.isInducing.specializes_iff, e.apply_symm_apply]

/-- Homeomorphisms preserve and reflect kerneled points. -/
theorem Homeomorph.isKerneledPoint_apply (e : X ≃ₜ Y) {x : X} :
    TopologicalSpace.IsKerneledPoint (e x) ↔ TopologicalSpace.IsKerneledPoint x := by
  simp only [TopologicalSpace.isKerneledPoint_iff_forall_specializes]
  refine ⟨fun h y hy ↦ e.injective (h (e y) (hy.map e.continuous)), fun h y hy ↦ ?_⟩
  have hspec : e.symm y ⤳ x := by
    have : e (e.symm y) ⤳ e x := by simpa using hy
    exact e.isEmbedding.isInducing.specializes_iff.mp this
  simpa using congrArg e (h (e.symm y) hspec)

/-- Homeomorphisms preserve and reflect isolated points. -/
theorem Homeomorph.isIsolatedPoint_apply (e : X ≃ₜ Y) {x : X} :
    TopologicalSpace.IsIsolatedPoint (e x) ↔ TopologicalSpace.IsIsolatedPoint x := by
  rw [TopologicalSpace.isIsolatedPoint_iff, TopologicalSpace.isIsolatedPoint_iff,
    ← Set.image_singleton, e.isOpen_image]

/-- Homeomorphisms preserve and reflect regular-open points. -/
theorem Homeomorph.isRegularOpenPoint_apply (e : X ≃ₜ Y) {x : X} :
    TopologicalSpace.IsRegularOpenPoint (e x) ↔ TopologicalSpace.IsRegularOpenPoint x := by
  rw [TopologicalSpace.isRegularOpenPoint_iff, TopologicalSpace.isRegularOpenPoint_iff,
    ← Set.image_singleton, e.isRegularOpen_image]

/-- Preimage of `closedPoints Y` under a homeomorphism $e : X \simeq_t Y$ equals
`closedPoints X`. -/
theorem Homeomorph.preimage_closedPoints (e : X ≃ₜ Y) :
    e ⁻¹' TopologicalSpace.closedPoints Y = TopologicalSpace.closedPoints X := by
  ext x
  simp only [Set.mem_preimage, TopologicalSpace.mem_closedPoints_iff, ← Set.image_singleton,
    e.isClosed_image]

/-- Preimage of `kerneledPoints Y` under a homeomorphism $e : X \simeq_t Y$ equals
`kerneledPoints X`. -/
theorem Homeomorph.preimage_kerneledPoints (e : X ≃ₜ Y) :
    e ⁻¹' TopologicalSpace.kerneledPoints Y = TopologicalSpace.kerneledPoints X := by
  ext x
  simp only [Set.mem_preimage, TopologicalSpace.mem_kerneledPoints_iff, e.isKerneledPoint_apply]

/-- Preimage of `isolatedPoints Y` under a homeomorphism $e : X \simeq_t Y$ equals
`isolatedPoints X`. -/
theorem Homeomorph.preimage_isolatedPoints (e : X ≃ₜ Y) :
    e ⁻¹' TopologicalSpace.isolatedPoints Y = TopologicalSpace.isolatedPoints X := by
  ext x
  simp only [Set.mem_preimage, TopologicalSpace.mem_isolatedPoints_iff, e.isIsolatedPoint_apply]

/-- Preimage of `regularOpenPoints Y` under a homeomorphism $e : X \simeq_t Y$ equals
`regularOpenPoints X`. -/
theorem Homeomorph.preimage_regularOpenPoints (e : X ≃ₜ Y) :
    e ⁻¹' TopologicalSpace.regularOpenPoints Y = TopologicalSpace.regularOpenPoints X := by
  ext x
  simp only [Set.mem_preimage, TopologicalSpace.mem_regularOpenPoints_iff,
    e.isRegularOpenPoint_apply]

end PointHomeomorph

namespace TopologicalSpace

open Filter Set Topology

section SeparationClasses

/-- A topological space $X$ is a *$T_{\frac{1}{4}}$-space* if for every $x \in X$, either `{x}`
is closed or $x$ is a kerneled point (`kerPoint x = {x}`). -/
class TQuarterSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ is either closed or kerneled. -/
  isClosed_or_isKerneledPoint : ∀ x : X, IsClosed ({x} : Set X) ∨ IsKerneledPoint x

/-- A topological space $X$ is a *$T_{\frac{1}{2}}$-space* if for every $x \in X$, either `{x}`
is closed or $x$ is isolated (`IsOpen {x}`). -/
class THalfSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ is either closed or isolated. -/
  isClosed_or_isIsolatedPoint : ∀ x : X, IsClosed ({x} : Set X) ∨ IsIsolatedPoint x

/-- A topological space $X$ is a *$T_{\frac{3}{4}}$-space* if for every $x \in X$, either `{x}`
is closed or $x$ is a regular-open point (`IsRegularOpen {x}`). -/
class TThreeQuarterSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ is either closed or regular open. -/
  isClosed_or_isRegularOpenPoint : ∀ x : X, IsClosed ({x} : Set X) ∨ IsRegularOpenPoint x

/-- A subset $A \subseteq X$ is *openly separated* from $B \subseteq X$ if there exists an open
set $U \subseteq X$ containing $A$ and disjoint from $B$. -/
def SeparatesOpen {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ Disjoint U B

/-- A topological space $X$ is a *$T_F$-space* if for every point $x \in X$ and every finite
subset $F \subseteq X$ with $x \notin F$, either `{x}` is openly separated from $F$ or $F$ is
openly separated from `{x}`. -/
class TFSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point $x$ and finite subset $F \not\ni x$ admit a one-sided separating open set. -/
  separatesOpen_of_finite :
    ∀ (x : X) (F : Set X), F.Finite → x ∉ F → SeparatesOpen {x} F ∨ SeparatesOpen F {x}

/-- A topological space $X$ is *quasi-Hausdorff* if any two distinct points $x \neq y$ either
admit disjoint open neighborhoods or admit a common generization $z \in X$ with
$x, y \in \overline{\{z\}}$. -/
class QuasiHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Distinct points are either Hausdorff-separated or lie in the closure of a common point. -/
  t2_or_exists_mem_closure_singleton :
    ∀ x y : X, x ≠ y →
      (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) ∨
        ∃ z : X, x ∈ closure ({z} : Set X) ∧ y ∈ closure ({z} : Set X)

/-- A topological space $X$ is *anti-$T_2$* if $X$ has at least two distinct points and no two
distinct points of $X$ admit disjoint open neighborhoods. -/
class AntiT2Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- An anti-$T_2$ space is nontrivial. -/
  nontrivial : Nontrivial X
  /-- No two distinct points of an anti-$T_2$ space admit disjoint open neighborhoods. -/
  not_exists_disjoint_isOpen :
    ∀ x y : X, x ≠ y → ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- A topological space $X$ is a *Stone space* if it is $T_0$, zero-dimensional, and compact. -/
class IsStoneSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every Stone space is $T_0$. -/
  toT0Space : T0Space X
  /-- Every Stone space is zero-dimensional. -/
  toZeroDimensionalSpace : ZeroDimensionalSpace X
  /-- Every Stone space is compact. -/
  toCompactSpace : CompactSpace X

attribute [instance 100] IsStoneSpace.toT0Space IsStoneSpace.toZeroDimensionalSpace
  IsStoneSpace.toCompactSpace

section Characterizations

variable {X : Type*} [TopologicalSpace X]

/-- Elementwise unfolding characterization of `TopologicalSpace.TQuarterSpace`. -/
@[grind =]
theorem tQuarterSpace_iff :
    TQuarterSpace X ↔ ∀ x : X, IsClosed ({x} : Set X) ∨ IsKerneledPoint x :=
  ⟨fun h ↦ h.isClosed_or_isKerneledPoint, fun h ↦ ⟨h⟩⟩

/-- Set-equality characterization of `TopologicalSpace.TQuarterSpace`. -/
theorem tQuarterSpace_iff_univ_eq :
    TQuarterSpace X ↔ (Set.univ : Set X) = closedPoints X ∪ kerneledPoints X := by
  rw [tQuarterSpace_iff, Set.ext_iff]
  simp only [Set.mem_univ, Set.mem_union, mem_closedPoints_iff, mem_kerneledPoints_iff,
    true_iff]

/-- Specialization-chain characterization of $T_{\frac{1}{4}}$ spaces: $X$ is $T_{\frac{1}{4}}$
if and only if every chain $x \rightsquigarrow y \rightsquigarrow z$ collapses to $x = y$ or
$y = z$. -/
theorem tQuarterSpace_iff_forall_specializes :
    TQuarterSpace X ↔ ∀ x y z : X, x ⤳ y → y ⤳ z → x = y ∨ y = z := by
  rw [tQuarterSpace_iff]
  refine ⟨fun hX x y z hxy hyz ↦ ?_, fun h y ↦ ?_⟩
  · rcases hX y with hy_cl | hy_ker
    · exact Or.inr (mem_singleton_iff.mp (hy_cl.closure_eq ▸ hyz.mem_closure)).symm
    · exact Or.inl ((isKerneledPoint_iff_forall_specializes.mp hy_ker) x hxy)
  · by_cases hy_cl : IsClosed ({y} : Set X)
    · exact Or.inl hy_cl
    · right
      have hne : ∃ z : X, y ⤳ z ∧ y ≠ z := by
        by_contra! hall
        apply hy_cl
        rw [← closure_subset_iff_isClosed]
        intro z hz
        rw [← specializes_iff_mem_closure] at hz
        exact mem_singleton_iff.mpr (hall z hz).symm
      rcases hne with ⟨z, hyz, hnez⟩
      rw [isKerneledPoint_iff_forall_specializes]
      intro x hxy
      exact (h x y z hxy hyz).resolve_right hnez

/-- Elementwise unfolding characterization of `TopologicalSpace.THalfSpace`. -/
@[grind =]
theorem tHalfSpace_iff :
    THalfSpace X ↔ ∀ x : X, IsClosed ({x} : Set X) ∨ IsIsolatedPoint x :=
  ⟨fun h ↦ h.isClosed_or_isIsolatedPoint, fun h ↦ ⟨h⟩⟩

/-- Set-equality characterization of `TopologicalSpace.THalfSpace`. -/
theorem tHalfSpace_iff_univ_eq :
    THalfSpace X ↔ (Set.univ : Set X) = closedPoints X ∪ isolatedPoints X := by
  rw [tHalfSpace_iff, Set.ext_iff]
  simp only [Set.mem_univ, Set.mem_union, mem_closedPoints_iff, mem_isolatedPoints_iff,
    true_iff]

/-- Elementwise unfolding characterization of `TopologicalSpace.TThreeQuarterSpace`. -/
@[grind =]
theorem tThreeQuarterSpace_iff :
    TThreeQuarterSpace X ↔ ∀ x : X, IsClosed ({x} : Set X) ∨ IsRegularOpenPoint x :=
  ⟨fun h ↦ h.isClosed_or_isRegularOpenPoint, fun h ↦ ⟨h⟩⟩

/-- Set-equality characterization of `TopologicalSpace.TThreeQuarterSpace`. -/
theorem tThreeQuarterSpace_iff_univ_eq :
    TThreeQuarterSpace X ↔ (Set.univ : Set X) = closedPoints X ∪ regularOpenPoints X := by
  rw [tThreeQuarterSpace_iff, Set.ext_iff]
  simp only [Set.mem_univ, Set.mem_union, mem_closedPoints_iff, mem_regularOpenPoints_iff,
    true_iff]

/-- Explicit equational unfolding of `TopologicalSpace.SeparatesOpen`. -/
lemma separatesOpen_def (A B : Set X) :
    SeparatesOpen A B = ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ Disjoint U B :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.SeparatesOpen`. -/
@[grind =]
theorem separatesOpen_iff {A B : Set X} :
    SeparatesOpen A B ↔ ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ Disjoint U B :=
  Iff.rfl

/-- If $A$ is openly separated from $B$, then $A$ and $B$ are disjoint. -/
theorem SeparatesOpen.disjoint {A B : Set X} (h : SeparatesOpen A B) : Disjoint A B := by
  rcases h with ⟨U, _, hAU, hdisj⟩
  exact hdisj.mono_left hAU

/-- Open separation of a singleton `{x}` from $F$ amounts to an open neighborhood of $x$
disjoint from $F$. -/
theorem separatesOpen_singleton_left_iff {x : X} {F : Set X} :
    SeparatesOpen ({x} : Set X) F ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint U F := by
  simp [separatesOpen_iff, Set.singleton_subset_iff]

/-- Open separation of $F$ from a singleton `{x}` amounts to an open set containing $F$ and
omitting $x$. -/
theorem separatesOpen_singleton_right_iff {F : Set X} {x : X} :
    SeparatesOpen F ({x} : Set X) ↔ ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ x ∉ U := by
  simp [separatesOpen_iff, Set.disjoint_singleton_right]

/-- Elementwise unfolding characterization of `TopologicalSpace.TFSpace`. -/
@[grind =]
theorem tFSpace_iff :
    TFSpace X ↔
      ∀ (x : X) (F : Set X), F.Finite → x ∉ F → SeparatesOpen {x} F ∨ SeparatesOpen F {x} :=
  ⟨fun h ↦ h.separatesOpen_of_finite, fun h ↦ ⟨h⟩⟩

/-- Aull--Thron equivalence: a topological space $X$ is $T_{\frac{1}{4}}$ if and only if $X$ is
a $T_F$-space. -/
theorem tQuarterSpace_iff_tFSpace : TQuarterSpace X ↔ TFSpace X := by
  rw [tQuarterSpace_iff, tFSpace_iff]
  refine ⟨fun h x F hFfin hxF ↦ ?_, fun h x ↦ ?_⟩
  · rcases h x with hx_cl | hx_ker
    · refine Or.inr ⟨{x}ᶜ, hx_cl.isOpen_compl, ?_, disjoint_compl_left⟩
      exact Set.subset_compl_singleton_iff.mpr hxF
    · have hex : ∀ y ∈ F, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U := by
        intro y hyF
        have hne : y ≠ x := fun hyx ↦ hxF (hyx ▸ hyF)
        have hnot : y ∉ kerPoint x := fun hyk ↦
          hne (by rw [isKerneledPoint_iff.mp hx_ker] at hyk; exact hyk)
        simpa [mem_kerPoint_iff] using hnot
      choose U hUo hxU hyU using fun y : F ↦ hex y.val y.property
      have hfin : Finite F := hFfin
      refine Or.inl ⟨⋂ y : F, U y, isOpen_iInter_of_finite fun y ↦ hUo y,
        Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun y ↦ hxU y), ?_⟩
      rw [Set.disjoint_left]
      intro y hyW hyF
      exact hyU ⟨y, hyF⟩ (Set.mem_iInter.mp hyW ⟨y, hyF⟩)
  · by_contra! hboth
    rcases hboth with ⟨hnot_cl, hnot_ker⟩
    have hz : ∃ z : X, z ∈ closure ({x} : Set X) ∧ z ≠ x := by
      by_contra! hall
      apply hnot_cl
      rw [← closure_subset_iff_isClosed]
      exact fun z hz ↦ Set.mem_singleton_iff.mpr (hall z hz)
    have hy : ∃ y : X, y ∈ kerPoint x ∧ y ≠ x := by
      by_contra! hall
      apply hnot_ker
      rw [isKerneledPoint_iff]
      exact Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
        (singleton_subset_kerPoint x)
    rcases hz with ⟨z, hz_cl, hzx⟩
    rcases hy with ⟨y, hy_ker, hyx⟩
    have hfin : ({y, z} : Set X).Finite := (Set.finite_singleton z).insert y
    have hxnot : x ∉ ({y, z} : Set X) := by simp [Ne.symm hyx, Ne.symm hzx]
    rcases h x {y, z} hfin hxnot with hsep | hsep
    · rw [separatesOpen_singleton_left_iff] at hsep
      rcases hsep with ⟨U, hUo, hxU, hdisj⟩
      exact Set.disjoint_left.mp hdisj (mem_kerPoint_iff.mp hy_ker U hUo hxU) (by simp)
    · rw [separatesOpen_singleton_right_iff] at hsep
      rcases hsep with ⟨U, hUo, hsub, hxU⟩
      rcases mem_closure_iff.mp hz_cl U hUo (hsub (by simp)) with ⟨w, hwU, hwx⟩
      exact hxU ((Set.mem_singleton_iff.mp hwx) ▸ hwU)

/-- Set-equality characterization of `TopologicalSpace.TFSpace`. -/
theorem tFSpace_iff_univ_eq :
    TFSpace X ↔ (Set.univ : Set X) = closedPoints X ∪ kerneledPoints X :=
  tQuarterSpace_iff_tFSpace.symm.trans tQuarterSpace_iff_univ_eq

/-- Elementwise unfolding characterization of `TopologicalSpace.QuasiHausdorffSpace`. -/
@[grind =]
theorem quasiHausdorffSpace_iff :
    QuasiHausdorffSpace X ↔
      ∀ x y : X, x ≠ y →
        (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) ∨
          ∃ z : X, x ∈ closure ({z} : Set X) ∧ y ∈ closure ({z} : Set X) :=
  ⟨fun h ↦ h.t2_or_exists_mem_closure_singleton, fun h ↦ ⟨h⟩⟩

/-- Specialization formulation of `TopologicalSpace.QuasiHausdorffSpace` without assuming
$x \neq y$. -/
theorem quasiHausdorffSpace_iff_forall_disjoint_or_specializes :
    QuasiHausdorffSpace X ↔
      ∀ x y : X,
        (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) ∨
          ∃ z : X, z ⤳ x ∧ z ⤳ y := by
  rw [quasiHausdorffSpace_iff]
  simp only [specializes_iff_mem_closure]
  refine ⟨fun h x y ↦ ?_, fun h x y _ ↦ h x y⟩
  by_cases hxy : x = y
  · subst hxy
    exact Or.inr ⟨x, subset_closure rfl, subset_closure rfl⟩
  · exact h x y hxy

/-- Product-set equality characterization of `TopologicalSpace.QuasiHausdorffSpace`. -/
theorem quasiHausdorffSpace_iff_univ_eq :
    QuasiHausdorffSpace X ↔
      (Set.univ : Set (X × X)) =
        {p : X × X | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ Disjoint U V} ∪
          {p : X × X | ∃ z : X, p.1 ∈ closure ({z} : Set X) ∧ p.2 ∈ closure ({z} : Set X)} := by
  rw [quasiHausdorffSpace_iff_forall_disjoint_or_specializes, Set.ext_iff]
  simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, specializes_iff_mem_closure,
    Prod.forall, true_iff]

/-- Elementwise unfolding characterization of `TopologicalSpace.AntiT2Space`. -/
@[grind =]
theorem antiT2Space_iff :
    AntiT2Space X ↔
      Nontrivial X ∧
        ∀ x y : X, x ≠ y → ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  ⟨fun h ↦ ⟨h.nontrivial, h.not_exists_disjoint_isOpen⟩, fun ⟨hn, h⟩ ↦ ⟨hn, h⟩⟩

/-- A topological space is anti-$T_2$ if and only if it is nontrivial and irreducible. -/
theorem antiT2Space_iff_nontrivial_and_irreducibleSpace :
    AntiT2Space X ↔ Nontrivial X ∧ IrreducibleSpace X := by
  rw [antiT2Space_iff]
  refine and_congr_right fun hnt ↦ ⟨fun h ↦ ?_, fun h x y _ hex ↦ ?_⟩
  · refine { toPreirreducibleSpace := ⟨fun U V hUo hVo hUne hVne ↦ ?_⟩
             toNonempty := hnt.to_nonempty }
    rw [Set.univ_inter] at hUne hVne ⊢
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
    rcases hUne with ⟨x, hxU⟩
    rcases hVne with ⟨y, hyV⟩
    have hxy : x ≠ y := fun hEq ↦ Set.disjoint_left.mp hdisj hxU (hEq ▸ hyV)
    exact h x y hxy ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩
  · rcases hex with ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩
    have : IrreducibleSpace X := h
    obtain ⟨w, hw⟩ := nonempty_preirreducible_inter hUo hVo ⟨x, hxU⟩ ⟨y, hyV⟩
    exact Set.disjoint_left.mp hdisj hw.1 hw.2

/-- On a nontrivial topological space, anti-$T_2$ is equivalent to irreducibility. -/
theorem antiT2Space_iff_irreducibleSpace [Nontrivial X] :
    AntiT2Space X ↔ IrreducibleSpace X := by
  rw [antiT2Space_iff_nontrivial_and_irreducibleSpace]
  exact and_iff_right inferInstance

/-- No anti-$T_2$ space can be Hausdorff (`T2Space`). -/
theorem AntiT2Space.not_t2Space (h : AntiT2Space X) : ¬ T2Space X := by
  intro hT2
  have : Nontrivial X := h.nontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact h.not_exists_disjoint_isOpen x y hxy (t2_separation hxy)

/-- Unfolding characterization of `TopologicalSpace.IsStoneSpace`. -/
@[grind =]
theorem isStoneSpace_iff :
    IsStoneSpace X ↔ T0Space X ∧ ZeroDimensionalSpace X ∧ CompactSpace X :=
  ⟨fun h ↦ ⟨h.toT0Space, h.toZeroDimensionalSpace, h.toCompactSpace⟩,
    fun ⟨h0, hzd, hc⟩ ↦ ⟨h0, hzd, hc⟩⟩

end Characterizations

end SeparationClasses

end TopologicalSpace

section SeparationHomeomorph

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve and reflect `SeparatesOpen` under direct image. -/
theorem Homeomorph.separatesOpen_image_iff (e : X ≃ₜ Y) {A B : Set X} :
    TopologicalSpace.SeparatesOpen (e '' A) (e '' B) ↔ TopologicalSpace.SeparatesOpen A B := by
  simp only [TopologicalSpace.separatesOpen_iff]
  refine ⟨fun ⟨U, hUo, hAU, hdisj⟩ ↦ ⟨e ⁻¹' U, hUo.preimage e.continuous, ?_, ?_⟩,
    fun ⟨U, hUo, hAU, hdisj⟩ ↦ ⟨e '' U, e.isOpenMap U hUo, Set.image_mono hAU, ?_⟩⟩
  · exact Set.image_subset_iff.mp hAU
  · rw [Set.disjoint_left] at hdisj ⊢
    intro x hxU hxB
    exact hdisj hxU (Set.mem_image_of_mem e hxB)
  · exact (Set.disjoint_image_iff e.injective).mpr hdisj

/-- Homeomorphisms preserve and reflect `SeparatesOpen` under preimage. -/
theorem Homeomorph.separatesOpen_preimage_iff (e : X ≃ₜ Y) {A B : Set Y} :
    TopologicalSpace.SeparatesOpen (e ⁻¹' A) (e ⁻¹' B) ↔ TopologicalSpace.SeparatesOpen A B := by
  simpa [congrFun e.image_symm] using e.symm.separatesOpen_image_iff

/-- The $T_{\frac{1}{4}}$ property is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.tQuarterSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.TQuarterSpace X ↔ TopologicalSpace.TQuarterSpace Y := by
  simp only [TopologicalSpace.tQuarterSpace_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · rcases h (e.symm y) with hcl | hker
    · exact Or.inl (by simpa using e.isClosed_image.mpr hcl)
    · exact Or.inr (by simpa using e.isKerneledPoint_apply.mpr hker)
  · rcases h (e x) with hcl | hker
    · exact Or.inl (by rwa [← Set.image_singleton, e.isClosed_image] at hcl)
    · exact Or.inr (e.isKerneledPoint_apply.mp hker)

/-- The $T_{\frac{1}{2}}$ property is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.tHalfSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.THalfSpace X ↔ TopologicalSpace.THalfSpace Y := by
  simp only [TopologicalSpace.tHalfSpace_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · rcases h (e.symm y) with hcl | hiso
    · exact Or.inl (by simpa using e.isClosed_image.mpr hcl)
    · exact Or.inr (by simpa using e.isIsolatedPoint_apply.mpr hiso)
  · rcases h (e x) with hcl | hiso
    · exact Or.inl (by rwa [← Set.image_singleton, e.isClosed_image] at hcl)
    · exact Or.inr (e.isIsolatedPoint_apply.mp hiso)

/-- The $T_{\frac{3}{4}}$ property is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.tThreeQuarterSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.TThreeQuarterSpace X ↔ TopologicalSpace.TThreeQuarterSpace Y := by
  simp only [TopologicalSpace.tThreeQuarterSpace_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · rcases h (e.symm y) with hcl | hro
    · exact Or.inl (by simpa using e.isClosed_image.mpr hcl)
    · exact Or.inr (by simpa using e.isRegularOpenPoint_apply.mpr hro)
  · rcases h (e x) with hcl | hro
    · exact Or.inl (by rwa [← Set.image_singleton, e.isClosed_image] at hcl)
    · exact Or.inr (e.isRegularOpenPoint_apply.mp hro)

/-- The $T_F$ separation property is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.tFSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.TFSpace X ↔ TopologicalSpace.TFSpace Y := by
  simp only [← TopologicalSpace.tQuarterSpace_iff_tFSpace]
  exact e.tQuarterSpace_iff

/-- Quasi-Hausdorffness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.quasiHausdorffSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.QuasiHausdorffSpace X ↔ TopologicalSpace.QuasiHausdorffSpace Y := by
  simp only [TopologicalSpace.quasiHausdorffSpace_iff_forall_disjoint_or_specializes]
  refine ⟨fun h y₁ y₂ ↦ ?_, fun h x₁ x₂ ↦ ?_⟩
  · rcases h (e.symm y₁) (e.symm y₂) with ⟨U, V, hUo, hVo, hy₁, hy₂, hdisj⟩ | ⟨z, hz₁, hz₂⟩
    · exact Or.inl ⟨e '' U, e '' V, e.isOpenMap U hUo, e.isOpenMap V hVo,
        ⟨e.symm y₁, hy₁, e.apply_symm_apply y₁⟩, ⟨e.symm y₂, hy₂, e.apply_symm_apply y₂⟩,
        (Set.disjoint_image_iff e.injective).mpr hdisj⟩
    · exact Or.inr ⟨e z, by simpa using hz₁.map e.continuous, by simpa using hz₂.map e.continuous⟩
  · rcases h (e x₁) (e x₂) with ⟨U, V, hUo, hVo, hx₁, hx₂, hdisj⟩ | ⟨z, hz₁, hz₂⟩
    · exact Or.inl ⟨e ⁻¹' U, e ⁻¹' V, hUo.preimage e.continuous, hVo.preimage e.continuous,
        hx₁, hx₂, hdisj.preimage e⟩
    · exact Or.inr ⟨e.symm z, by simpa using hz₁.map e.symm.continuous,
        by simpa using hz₂.map e.symm.continuous⟩

/-- Anti-$T_2$ separation is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.antiT2Space_iff (e : X ≃ₜ Y) :
    TopologicalSpace.AntiT2Space X ↔ TopologicalSpace.AntiT2Space Y := by
  simp only [TopologicalSpace.antiT2Space_iff_nontrivial_and_irreducibleSpace]
  exact and_congr e.toEquiv.nontrivial_congr e.irreducibleSpace_iff

/-- Being a Stone space is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isStoneSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsStoneSpace X ↔ TopologicalSpace.IsStoneSpace Y := by
  simp only [TopologicalSpace.isStoneSpace_iff]
  refine ⟨fun ⟨h0, hzd, hc⟩ ↦ ?_, fun ⟨h0, hzd, hc⟩ ↦ ?_⟩
  · have : T0Space X := h0
    have : CompactSpace X := hc
    exact ⟨e.t0Space, (e.hasSmallInductiveDimensionLT 1).mp hzd, e.compactSpace⟩
  · have : T0Space Y := h0
    have : CompactSpace Y := hc
    exact ⟨e.symm.t0Space, (e.hasSmallInductiveDimensionLT 1).mpr hzd, e.symm.compactSpace⟩

end SeparationHomeomorph

namespace TopologicalSpace

open Filter Set Topology

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every $T_1$-space is a $T_{\frac{3}{4}}$-space. -/
instance (priority := 100) instTThreeQuarterSpaceOfT1Space [T1Space X] :
    TThreeQuarterSpace X where
  isClosed_or_isRegularOpenPoint _ := Or.inl isClosed_singleton

/-- Every $T_1$-space is a $T_{\frac{3}{4}}$-space. -/
theorem tThreeQuarterSpace_of_t1Space [T1Space X] : TThreeQuarterSpace X :=
  inferInstance

/-- Every $T_{\frac{3}{4}}$-space is a $T_{\frac{1}{2}}$-space. -/
instance (priority := 100) instTHalfSpaceOfTThreeQuarterSpace [hX : TThreeQuarterSpace X] :
    THalfSpace X where
  isClosed_or_isIsolatedPoint x :=
    (hX.isClosed_or_isRegularOpenPoint x).imp_right IsRegularOpenPoint.isIsolatedPoint

/-- Every $T_{\frac{3}{4}}$-space is a $T_{\frac{1}{2}}$-space. -/
theorem TThreeQuarterSpace.toTHalfSpace [TThreeQuarterSpace X] : THalfSpace X :=
  inferInstance

/-- Every $T_{\frac{1}{2}}$-space is a $T_{\frac{1}{4}}$-space. -/
instance (priority := 100) instTQuarterSpaceOfTHalfSpace [hX : THalfSpace X] :
    TQuarterSpace X where
  isClosed_or_isKerneledPoint x :=
    (hX.isClosed_or_isIsolatedPoint x).imp_right IsIsolatedPoint.isKerneledPoint

/-- Every $T_{\frac{1}{2}}$-space is a $T_{\frac{1}{4}}$-space. -/
theorem THalfSpace.toTQuarterSpace [THalfSpace X] : TQuarterSpace X :=
  inferInstance

/-- Every $T_{\frac{1}{4}}$-space is a $T_0$-space. -/
theorem TQuarterSpace.toT0Space [hX : TQuarterSpace X] : T0Space X where
  t0 x y hxy := by
    have hchain := tQuarterSpace_iff_forall_specializes.mp hX x y x hxy.specializes hxy.specializes'
    rcases hchain with rfl | rfl <;> rfl

/-- Every $T_{\frac{1}{4}}$-space is a $T_F$-space. -/
instance (priority := 100) instTFSpaceOfTQuarterSpace [hX : TQuarterSpace X] :
    TFSpace X :=
  tQuarterSpace_iff_tFSpace.mp hX

/-- Every $T_F$-space is a $T_{\frac{1}{4}}$-space. -/
theorem TFSpace.toTQuarterSpace [hX : TFSpace X] : TQuarterSpace X :=
  tQuarterSpace_iff_tFSpace.mpr hX

/-- Every Hausdorff (`T2Space`) space is quasi-Hausdorff. -/
instance (priority := 100) instQuasiHausdorffSpaceOfT2Space [T2Space X] :
    QuasiHausdorffSpace X where
  t2_or_exists_mem_closure_singleton _ _ hxy := Or.inl (t2_separation hxy)

/-- Every Hausdorff (`T2Space`) space is quasi-Hausdorff. -/
theorem quasiHausdorffSpace_of_t2Space [T2Space X] : QuasiHausdorffSpace X :=
  inferInstance

/-- A topological space is Hausdorff (`T2Space`) if and only if it is both $T_1$ and
quasi-Hausdorff. -/
theorem t2Space_iff_t1Space_and_quasiHausdorffSpace :
    T2Space X ↔ T1Space X ∧ QuasiHausdorffSpace X := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, hQH⟩ ↦ (t2Space_iff X).mpr ?_⟩
  intro x y hxy
  rcases hQH.t2_or_exists_mem_closure_singleton x y hxy with hsep | ⟨z, hx, hy⟩
  · exact hsep
  · rw [closure_singleton, Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))

end Hierarchy

end TopologicalSpace

section SpectralAndStone

open Filter Set Topology TopologicalSpace

/-- Every finite topological space is quasi-sober: every nonempty irreducible closed subset is
the closure of a generic point. -/
theorem Finite.quasiSober {X : Type*} [TopologicalSpace X] [Finite X] :
    QuasiSober X where
  sober {S} hSirr hScl := by
    have hSfin : S.Finite := Set.toFinite S
    let t : Finset (Set X) := hSfin.toFinset.image (fun x : X ↦ closure ({x} : Set X))
    have ht_closed : ∀ z ∈ t, IsClosed z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      exact isClosed_closure
    have hS_sub : S ⊆ ⋃₀ (t : Set (Set X)) := by
      intro x hxS
      refine Set.mem_sUnion.mpr ⟨closure {x}, ?_, subset_closure rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hSfin.mem_toFinset.mpr hxS, rfl⟩)
    obtain ⟨z, hzt, hSz⟩ := isIrreducible_iff_sUnion_isClosed.mp hSirr t ht_closed hS_sub
    rcases Finset.mem_image.mp hzt with ⟨x, hxS, rfl⟩
    refine ⟨x, Subset.antisymm ?_ hSz⟩
    exact closure_minimal (singleton_subset_iff.mpr (hSfin.mem_toFinset.mp hxS)) hScl

/-- Every finite $T_0$ topological space is spectral. -/
theorem Finite.spectralSpace {X : Type*} [TopologicalSpace X] [Finite X] [T0Space X] :
    SpectralSpace X :=
  have : QuasiSober X := Finite.quasiSober
  {}

/-- **Hochster's quasi-Hausdorff theorem**: every spectral space is quasi-Hausdorff, proved
directly from compactness of the constructible topology `WithConstructibleTopology X`. -/
theorem SpectralSpace.quasiHausdorffSpace {X : Type*} [TopologicalSpace X] [SpectralSpace X] :
    QuasiHausdorffSpace X := by
  rw [quasiHausdorffSpace_iff]
  intro x y _
  by_cases hsep : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V
  · exact Or.inl hsep
  · right
    let K : Set (Set (WithConstructibleTopology X)) :=
      {S | ∃ W : Set X, IsOpen W ∧ IsCompact W ∧ (x ∈ W ∨ y ∈ W) ∧
        S = WithTopology.ofTopology ⁻¹' W}
    have hK_closed : ∀ S ∈ K, IsClosed S := by
      rintro S ⟨W, hWo, hWc, _, rfl⟩
      rw [WithConstructibleTopology.isClosed_iff]
      exact hWc.isClosed_constructibleTopology_of_isOpen hWo
    have hK_fip : ∀ t ⊆ K, t.Finite → (⋂₀ t).Nonempty := by
      intro t htK htfin
      let tx : Set (Set (WithConstructibleTopology X)) :=
        {S ∈ t | WithTopology.toTopology (constructibleTopology X) x ∈ S}
      let ty : Set (Set (WithConstructibleTopology X)) :=
        {S ∈ t | WithTopology.toTopology (constructibleTopology X) y ∈ S}
      have hftx : Finite tx := htfin.subset fun _ h ↦ h.1
      have hfty : Finite ty := htfin.subset fun _ h ↦ h.1
      let U : Set X := ⋂ S : tx, WithTopology.toTopology (constructibleTopology X) ⁻¹' S.val
      let V : Set X := ⋂ S : ty, WithTopology.toTopology (constructibleTopology X) ⁻¹' S.val
      have hU_open : IsOpen U := isOpen_iInter_of_finite fun ⟨S, hSt, _⟩ ↦ by
        rcases htK hSt with ⟨W, hWo, _, _, rfl⟩
        exact hWo
      have hV_open : IsOpen V := isOpen_iInter_of_finite fun ⟨S, hSt, _⟩ ↦ by
        rcases htK hSt with ⟨W, hWo, _, _, rfl⟩
        exact hWo
      have hxU : x ∈ U := Set.mem_iInter.mpr fun ⟨_, _, hxS⟩ ↦ hxS
      have hyV : y ∈ V := Set.mem_iInter.mpr fun ⟨_, _, hyS⟩ ↦ hyS
      have hUV_ne : (U ∩ V).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
        exact hsep ⟨U, V, hU_open, hV_open, hxU, hyV, hempty⟩
      rcases hUV_ne with ⟨w, hwU, hwV⟩
      refine ⟨WithTopology.toTopology (constructibleTopology X) w,
        Set.mem_sInter.mpr fun S hSt ↦ ?_⟩
      rcases htK hSt with ⟨W, _, _, hxW | hyW, rfl⟩
      · exact Set.mem_iInter.mp hwU ⟨_, hSt, hxW⟩
      · exact Set.mem_iInter.mp hwV ⟨_, hSt, hyW⟩
    obtain ⟨z₀, hz₀⟩ := CompactSpace.nonempty_sInter hK_closed hK_fip
    let z : X := WithTopology.ofTopology z₀
    refine ⟨z, ?_, ?_⟩ <;> rw [mem_closure_iff]
    · intro O hOo hxO
      obtain ⟨W, ⟨hWo, hWc⟩, hxW, hWO⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxO hOo
      have hzW : z ∈ W := hz₀ (WithTopology.ofTopology ⁻¹' W) ⟨W, hWo, hWc, Or.inl hxW, rfl⟩
      exact ⟨z, hWO hzW, rfl⟩
    · intro O hOo hyO
      obtain ⟨W, ⟨hWo, hWc⟩, hyW, hWO⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hyO hOo
      have hzW : z ∈ W := hz₀ (WithTopology.ofTopology ⁻¹' W) ⟨W, hWo, hWc, Or.inr hyW, rfl⟩
      exact ⟨z, hWO hzW, rfl⟩

/-- Every $T_1$ spectral space is Hausdorff (`T2Space`). -/
theorem SpectralSpace.t2Space_of_t1Space {X : Type*} [TopologicalSpace X]
    [SpectralSpace X] [T1Space X] : T2Space X :=
  t2Space_iff_t1Space_and_quasiHausdorffSpace.mpr
    ⟨inferInstance, SpectralSpace.quasiHausdorffSpace⟩

/-- On a zero-dimensional topological space, being totally separated, totally disconnected, $T_1$,
$T_0$, Tychonoff ($T_{3\frac{1}{2}}$), and Hausdorff ($T_2$) are all equivalent. -/
theorem ZeroDimensionalSpace.separation_tfae (X : Type*) [TopologicalSpace X]
    [ZeroDimensionalSpace X] :
    List.TFAE [TotallySeparatedSpace X, TotallyDisconnectedSpace X, T1Space X, T0Space X,
      T35Space X, T2Space X] := by
  tfae_have 1 → 2 := fun h ↦ @TotallySeparatedSpace.totallyDisconnectedSpace X _ h
  tfae_have 2 → 3 := fun h ↦ @TotallyDisconnectedSpace.t1Space X _ h
  tfae_have 3 → 4 := fun h ↦ @T1Space.t0Space X _ h
  tfae_have 4 → 1 := fun h ↦ by have : T0Space X := h; exact inferInstance
  tfae_have 4 → 5 := fun h ↦ by have : T0Space X := h; exact inferInstance
  tfae_have 5 → 6 := fun h ↦ by have : T35Space X := h; exact inferInstance
  tfae_have 6 → 4 := fun h ↦ @T1Space.t0Space X _ (@T2Space.t1Space X _ h)
  tfae_finish

end SpectralAndStone

namespace TopologicalSpace

open Filter Set Topology

section StoneEquivalences

/-- Every Stone space is a spectral space. -/
theorem IsStoneSpace.spectralSpace {X : Type*} [TopologicalSpace X] (h : IsStoneSpace X) :
    SpectralSpace X := by
  have : IsStoneSpace X := h
  exact
    { toT0Space := inferInstance
      toCompactSpace := inferInstance
      toQuasiSeparatedSpace := inferInstance
      toQuasiSober := inferInstance
      toPrespectralSpace :=
        PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_isClopen
          fun _ hc ↦ hc.isClosed.isCompact }

/-- Six-way equivalence between Stone spaces and separated spectral spaces. -/
theorem isStoneSpace_spectral_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE [IsStoneSpace X,
      SpectralSpace X ∧ ZeroDimensionalSpace X,
      SpectralSpace X ∧ TotallySeparatedSpace X,
      SpectralSpace X ∧ T2Space X,
      SpectralSpace X ∧ ∀ K : Set X, IsCompact K → IsClosed K,
      SpectralSpace X ∧ T1Space X] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.spectralSpace, h.toZeroDimensionalSpace⟩
  tfae_have 2 → 3 := fun ⟨hsp, hzd⟩ ↦ by
    have : SpectralSpace X := hsp
    have : ZeroDimensionalSpace X := hzd
    exact ⟨hsp, inferInstance⟩
  tfae_have 3 → 4 := fun ⟨hsp, hts⟩ ↦ by
    have : TotallySeparatedSpace X := hts
    exact ⟨hsp, inferInstance⟩
  tfae_have 4 → 5 := fun ⟨hsp, ht2⟩ ↦ by
    have : T2Space X := ht2
    exact ⟨hsp, fun _ hK ↦ hK.isClosed⟩
  tfae_have 5 → 6 := fun ⟨hsp, hkc⟩ ↦ ⟨hsp, ⟨fun x ↦ hkc {x} isCompact_singleton⟩⟩
  tfae_have 6 → 1 := by
    rintro ⟨hsp, ht1⟩
    have : SpectralSpace X := hsp
    have : T1Space X := ht1
    have : T2Space X := SpectralSpace.t2Space_of_t1Space
    have hzd : ZeroDimensionalSpace X :=
      ZeroDimensionalSpace.of_isTopologicalBasis (u := {U : Set X | IsOpen U ∧ IsCompact U})
        (fun _ h ↦ ⟨h.2.isClosed, h.1⟩) PrespectralSpace.isTopologicalBasis
    exact ⟨inferInstance, hzd, inferInstance⟩
  tfae_finish

end StoneEquivalences

section Witnesses

/-- Sierpiński space (`Prop`) is a $T_{\frac{1}{2}}$-space. -/
theorem tHalfSpace_prop : THalfSpace Prop where
  isClosed_or_isIsolatedPoint p := by
    by_cases hp : p
    · exact Or.inr ((eq_true hp) ▸ isOpen_singleton_true)
    · have hfalse : p = False := eq_false hp
      subst hfalse
      refine Or.inl ?_
      rw [← isOpen_compl_iff]
      have hcompl : ({False}ᶜ : Set Prop) = {True} := by ext q; simp
      rw [hcompl]
      exact isOpen_singleton_true

/-- Sierpiński space (`Prop`) is not a $T_{\frac{3}{4}}$-space, separating $T_{\frac{1}{2}}$
from $T_{\frac{3}{4}}$. -/
theorem not_tThreeQuarterSpace_prop : ¬ TThreeQuarterSpace Prop := by
  intro h
  rcases h.isClosed_or_isRegularOpenPoint True with hcl | hro
  · have ho : IsOpen ({False} : Set Prop) := by
      have hcompl : ({True}ᶜ : Set Prop) = {False} := by ext q; simp
      exact hcompl ▸ hcl.isOpen_compl
    have hmem : ({False} : Set Prop) ∈ 𝓝 False := ho.mem_nhds rfl
    rw [nhds_false, Filter.mem_top] at hmem
    have hT : True ∈ ({False} : Set Prop) := hmem.symm ▸ trivial
    simp at hT
  · have hcl : closure ({True} : Set Prop) = Set.univ := by
      ext q
      simp only [Set.mem_univ, iff_true]
      by_cases hq : q
      · exact subset_closure (eq_true hq)
      · rw [eq_false hq, mem_closure_iff_nhds]
        intro V hV
        rw [nhds_false, Filter.mem_top] at hV
        exact ⟨True, hV.symm ▸ trivial, rfl⟩
    have hint := (isRegularOpenPoint_iff.mp hro).interior_closure
    rw [hcl, interior_univ] at hint
    have hmem : False ∈ ({True} : Set Prop) := hint ▸ Set.mem_univ False
    simp at hmem

/-- Sierpiński space (`Prop`) is a finite spectral space. -/
theorem spectralSpace_prop : SpectralSpace Prop :=
  have : T0Space Prop := (@THalfSpace.toTQuarterSpace Prop _ tHalfSpace_prop).toT0Space
  Finite.spectralSpace

/-- Sierpiński space (`Prop`) is anti-$T_2$. -/
theorem antiT2Space_prop : AntiT2Space Prop := by
  rw [antiT2Space_iff]
  refine ⟨inferInstance, fun p q hpq ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ ↦ ?_⟩
  have hmem : False ∈ U ∨ False ∈ V := by
    by_cases hp : p
    · exact Or.inr ((eq_false fun hq ↦ hpq ((eq_true hp).trans (eq_true hq).symm)) ▸ hqV)
    · exact Or.inl ((eq_false hp) ▸ hpU)
  rcases hmem with hFU | hFV
  · have hU_univ : U = Set.univ := by
      have hmem_nhds : U ∈ 𝓝 False := hUo.mem_nhds hFU
      rwa [nhds_false, Filter.mem_top] at hmem_nhds
    exact Set.disjoint_left.mp hdisj (hU_univ ▸ Set.mem_univ q) hqV
  · have hV_univ : V = Set.univ := by
      have hmem_nhds : V ∈ 𝓝 False := hVo.mem_nhds hFV
      rwa [nhds_false, Filter.mem_top] at hmem_nhds
    exact Set.disjoint_left.mp hdisj hpU (hV_univ ▸ Set.mem_univ p)

/-- The cofinite topology on $\mathbb{N}$ is a $T_1$-space. -/
theorem t1Space_cofiniteTopology_nat : T1Space (CofiniteTopology ℕ) :=
  inferInstance

/-- The cofinite topology on $\mathbb{N}$ is anti-$T_2$. -/
theorem antiT2Space_cofiniteTopology_nat : AntiT2Space (CofiniteTopology ℕ) :=
  antiT2Space_iff_irreducibleSpace.mpr inferInstance

/-- The cofinite topology on $\mathbb{N}$ is not Hausdorff (`T2Space`). -/
theorem not_t2Space_cofiniteTopology_nat : ¬ T2Space (CofiniteTopology ℕ) :=
  antiT2Space_cofiniteTopology_nat.not_t2Space

/-- In the cofinite topology on $\mathbb{N}$, not every compact subset is closed (separating $T_1$
from the compact-closed condition). -/
theorem not_forall_isClosed_of_isCompact_cofiniteTopology_nat :
    ¬ ∀ K : Set (CofiniteTopology ℕ), IsCompact K → IsClosed K := by
  intro h
  let K : Set (CofiniteTopology ℕ) := {CofiniteTopology.of 0}ᶜ
  have hKcl : IsClosed K := h K (NoetherianSpace.isCompact K)
  rcases CofiniteTopology.isClosed_iff.mp hKcl with hK_univ | hK_fin
  · exact (hK_univ.symm ▸ Set.mem_univ (CofiniteTopology.of 0)) rfl
  · have hinf : K.Infinite := by
      simpa [K, Set.compl_eq_univ_sdiff] using
        Set.infinite_univ.sdiff (Set.finite_singleton (CofiniteTopology.of (0 : ℕ)))
    exact hinf hK_fin

/-- The discrete finite space `Bool` is a Stone space. -/
theorem isStoneSpace_bool : IsStoneSpace Bool :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The discrete two-point space `Bool` is not anti-$T_2$. -/
theorem not_antiT2Space_bool : ¬ AntiT2Space Bool :=
  fun h ↦ h.not_t2Space inferInstance

/-- Topology on `Option ℕ` whose nonempty open sets are the cofinite sets containing `none`. -/
@[instance_reducible]
def cofiniteGenericTopology : TopologicalSpace (Option ℕ) where
  IsOpen U := U = ∅ ∨ (none ∈ U ∧ Uᶜ.Finite)
  isOpen_univ := Or.inr ⟨Set.mem_univ none, by simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hU_none, hU_fin⟩
    · exact Or.inl (Set.empty_inter V)
    · rcases hV with rfl | ⟨hV_none, hV_fin⟩
      · exact Or.inl (Set.inter_empty U)
      · exact Or.inr ⟨⟨hU_none, hV_none⟩, Set.compl_inter U V ▸ hU_fin.union hV_fin⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U.Nonempty
    · rcases hne with ⟨U, hUS, ⟨x, hxU⟩⟩
      rcases hS U hUS with rfl | ⟨hU_none, hU_fin⟩
      · exact False.elim hxU
      · exact Or.inr ⟨Set.mem_sUnion.mpr ⟨U, hUS, hU_none⟩,
          hU_fin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))⟩
    · push Not at hne
      left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hUS hxU
      rw [hne U hUS] at hxU
      exact hxU

/-- `WithTopology (Option ℕ) cofiniteGenericTopology` is a $T_{\frac{1}{4}}$-space. -/
theorem tQuarterSpace_cofiniteGeneric :
    TQuarterSpace (WithTopology (Option ℕ) cofiniteGenericTopology) := by
  rw [tQuarterSpace_iff]
  intro x
  obtain ⟨x₀, rfl⟩ := WithTopology.toTopology_surjective cofiniteGenericTopology x
  rcases x₀ with _ | n
  · right
    rw [isKerneledPoint_iff]
    refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_kerPoint _)
    obtain ⟨y₀, rfl⟩ := WithTopology.toTopology_surjective cofiniteGenericTopology y
    rcases y₀ with _ | m
    · rfl
    · exfalso
      let U : Set (WithTopology (Option ℕ) cofiniteGenericTopology) :=
        {WithTopology.toTopology cofiniteGenericTopology (some m)}ᶜ
      have hUo : IsOpen U := by
        rw [WithTopology.isOpen_iff]
        refine Or.inr ⟨by simp [U], ?_⟩
        have hcompl : (WithTopology.toTopology cofiniteGenericTopology ⁻¹' U)ᶜ = {some m} := by
          ext z; simp [U]
        rw [hcompl]
        exact Set.finite_singleton (some m)
      exact (mem_kerPoint_iff.mp hy U hUo (by simp [U])) rfl
  · left
    rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    refine Or.inr ⟨by simp, ?_⟩
    have hcompl :
        (WithTopology.toTopology cofiniteGenericTopology ⁻¹'
          ({WithTopology.toTopology cofiniteGenericTopology (some n)}ᶜ))ᶜ = {some n} := by
      ext z; simp
    rw [hcompl]
    exact Set.finite_singleton (some n)

/-- `WithTopology (Option ℕ) cofiniteGenericTopology` is not a $T_{\frac{1}{2}}$-space,
separating $T_{\frac{1}{4}}$ from $T_{\frac{1}{2}}$. -/
theorem not_tHalfSpace_cofiniteGeneric :
    ¬ THalfSpace (WithTopology (Option ℕ) cofiniteGenericTopology) := by
  intro h
  let x₀ : WithTopology (Option ℕ) cofiniteGenericTopology :=
    WithTopology.toTopology cofiniteGenericTopology none
  rcases h.isClosed_or_isIsolatedPoint x₀ with hcl | hiso
  · rw [← isOpen_compl_iff, WithTopology.isOpen_iff] at hcl
    rcases hcl with hempty | ⟨hnone, _⟩
    · have hmem : (some 0 : Option ℕ) ∈
          WithTopology.toTopology cofiniteGenericTopology ⁻¹' ({x₀}ᶜ) := by simp [x₀]
      rw [hempty] at hmem
      exact hmem
    · simp [x₀] at hnone
  · rw [isIsolatedPoint_iff, WithTopology.isOpen_iff] at hiso
    rcases hiso with hempty | ⟨_, hfin⟩
    · have hmem : (none : Option ℕ) ∈
          WithTopology.toTopology cofiniteGenericTopology ⁻¹' ({x₀}) := rfl
      rw [hempty] at hmem
      exact hmem
    · have hinf : (Set.range (some : ℕ → Option ℕ)).Infinite :=
        Set.infinite_range_of_injective fun _ _ ↦ Option.some.inj
      have hsub : Set.range (some : ℕ → Option ℕ) ⊆
          (WithTopology.toTopology cofiniteGenericTopology ⁻¹' ({x₀}))ᶜ := by
        rintro _ ⟨k, rfl⟩; simp [x₀]
      exact (hinf.mono hsub) hfin

/-- $V$-poset topology on `Fin 3` whose proper open sets are the subsets of `{0, 1}`. -/
@[instance_reducible]
def veeTopologyFinThree : TopologicalSpace (Fin 3) where
  IsOpen U := U = Set.univ ∨ U ⊆ ({0, 1} : Set (Fin 3))
  isOpen_univ := Or.inl rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU_sub
    · simpa using hV
    · exact Or.inr (Set.inter_subset_left.trans hU_sub)
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inl (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv))
    · refine Or.inr (Set.sUnion_subset fun U hUS ↦ ?_)
      rcases hS U hUS with rfl | hU_sub
      · exact False.elim (huniv hUS)
      · exact hU_sub

private lemma isOpen_singleton_of_ne_two_veeFinThree {a : Fin 3} (ha : a ≠ 2) :
    IsOpen ({WithTopology.toTopology veeTopologyFinThree a} :
      Set (WithTopology (Fin 3) veeTopologyFinThree)) := by
  rw [WithTopology.isOpen_iff]
  right
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff, WithTopology.toTopology_inj] at hx
  rw [hx]
  fin_cases a <;> simp_all

private lemma isRegularOpenPoint_of_ne_two_veeFinThree {a : Fin 3} (ha : a ≠ 2) :
    IsRegularOpenPoint (WithTopology.toTopology veeTopologyFinThree a) := by
  rw [isRegularOpenPoint_iff, isRegularOpen_iff]
  have hcl : closure ({WithTopology.toTopology veeTopologyFinThree a} :
      Set (WithTopology (Fin 3) veeTopologyFinThree)) =
      {WithTopology.toTopology veeTopologyFinThree a,
        WithTopology.toTopology veeTopologyFinThree 2} := by
    ext y
    obtain ⟨y', rfl⟩ := WithTopology.toTopology_surjective veeTopologyFinThree y
    by_cases hy2 : y' = 2
    · subst hy2
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
      rw [mem_closure_iff]
      intro O hOo h2O
      rw [WithTopology.isOpen_iff] at hOo
      rcases hOo with huniv | hsub
      · refine ⟨WithTopology.toTopology veeTopologyFinThree a, ?_, rfl⟩
        change a ∈ WithTopology.toTopology veeTopologyFinThree ⁻¹' O
        rw [huniv]
        trivial
      · exfalso
        have h2mem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub h2O
        revert h2mem; decide
    · by_cases hya : y' = a
      · subst hya
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ subset_closure (Set.mem_singleton _)⟩
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff, WithTopology.toTopology_inj,
          WithTopology.toTopology_inj]
        simp only [hy2, hya, or_self, iff_false]
        intro hmem
        rcases mem_closure_iff.mp hmem {WithTopology.toTopology veeTopologyFinThree y'}
            (isOpen_singleton_of_ne_two_veeFinThree hy2) rfl with ⟨w, hwy', hwa⟩
        rw [Set.mem_singleton_iff] at hwy' hwa
        exact hya (WithTopology.toTopology_injective veeTopologyFinThree (hwy'.symm.trans hwa))
  rw [hcl]
  refine Subset.antisymm (fun y hy ↦ ?_)
    (interior_maximal (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      (isOpen_singleton_of_ne_two_veeFinThree ha))
  rcases mem_interior.mp hy with ⟨U, hU_sub, hUo, hyU⟩
  rw [WithTopology.isOpen_iff] at hUo
  rcases hUo with huniv | hU_01
  · exfalso
    have hother : ∃ b : Fin 3, b ≠ a ∧ b ≠ 2 := by fin_cases a <;> decide
    rcases hother with ⟨b, hba, hb2⟩
    have hbU : WithTopology.toTopology veeTopologyFinThree b ∈ U := by
      change b ∈ WithTopology.toTopology veeTopologyFinThree ⁻¹' U
      rw [huniv]
      trivial
    have hb_mem := hU_sub hbU
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, WithTopology.toTopology_inj] at hb_mem
    exact hb_mem.elim hba hb2
  · have hy' : WithTopology.ofTopology y ≠ 2 := by
      intro h2
      have h2mem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h2 ▸ hU_01 hyU
      revert h2mem; decide
    have hy_sub := hU_sub hyU
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_sub
    rcases hy_sub with rfl | hy2
    · rfl
    · exact False.elim (hy' (by simpa using congrArg WithTopology.ofTopology hy2))

/-- `WithTopology (Fin 3) veeTopologyFinThree` is a $T_{\frac{3}{4}}$-space. -/
theorem tThreeQuarterSpace_veeFinThree :
    TThreeQuarterSpace (WithTopology (Fin 3) veeTopologyFinThree) := by
  rw [tThreeQuarterSpace_iff]
  intro x
  obtain ⟨a, rfl⟩ := WithTopology.toTopology_surjective veeTopologyFinThree x
  by_cases ha : a = 2
  · subst ha
    left
    rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    right
    intro y hy
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      WithTopology.toTopology_inj] at hy
    fin_cases y <;> simp_all
  · exact Or.inr (isRegularOpenPoint_of_ne_two_veeFinThree ha)

/-- `WithTopology (Fin 3) veeTopologyFinThree` is not a $T_1$-space, separating
$T_{\frac{3}{4}}$ from $T_1$. -/
theorem not_t1Space_veeFinThree : ¬ T1Space (WithTopology (Fin 3) veeTopologyFinThree) := by
  intro h
  have ho : IsOpen ({WithTopology.toTopology veeTopologyFinThree 0}ᶜ :
      Set (WithTopology (Fin 3) veeTopologyFinThree)) := isClosed_singleton.isOpen_compl
  rw [WithTopology.isOpen_iff] at ho
  rcases ho with huniv | hsub
  · have h0 : (0 : Fin 3) ∈ WithTopology.toTopology veeTopologyFinThree ⁻¹'
        ({WithTopology.toTopology veeTopologyFinThree 0}ᶜ) := by rw [huniv]; trivial
    simp at h0
  · exact (by simp : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3))) (hsub (by simp))

/-- Linear chain topology on `Fin 3` whose open sets are the lower sets of `Fin 3`. -/
@[instance_reducible]
def chainTopologyFinThree : TopologicalSpace (Fin 3) where
  IsOpen U := ∀ i j : Fin 3, j ∈ U → i ≤ j → i ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hU hV i j hj hij := ⟨hU i j hj.1 hij, hV i j hj.2 hij⟩
  isOpen_sUnion S hS i j hjS hij := by
    rcases Set.mem_sUnion.mp hjS with ⟨U, hUS, hjU⟩
    exact Set.mem_sUnion.mpr ⟨U, hUS, hS U hUS i j hjU hij⟩

/-- `WithTopology (Fin 3) chainTopologyFinThree` is a $T_0$-space. -/
theorem t0Space_chainFinThree : T0Space (WithTopology (Fin 3) chainTopologyFinThree) := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y hxy
  let m : Fin 3 := min (WithTopology.ofTopology x) (WithTopology.ofTopology y)
  let U : Set (WithTopology (Fin 3) chainTopologyFinThree) :=
    WithTopology.toTopology chainTopologyFinThree '' {i : Fin 3 | i ≤ m}
  have hUo : IsOpen U := by
    rw [WithTopology.isOpen_iff]
    change ∀ i j : Fin 3, j ∈ WithTopology.toTopology chainTopologyFinThree ⁻¹' U → i ≤ j →
      i ∈ WithTopology.toTopology chainTopologyFinThree ⁻¹' U
    intro i j hj hij
    simp only [U, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq,
      WithTopology.toTopology_inj, exists_eq_right] at hj ⊢
    exact hij.trans hj
  refine ⟨U, hUo, ?_⟩
  have hne : WithTopology.ofTopology x ≠ WithTopology.ofTopology y :=
    (WithTopology.ofTopology_injective _).ne hxy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine Or.inl ⟨⟨WithTopology.ofTopology x, by simp [m, hlt.le], rfl⟩, ?_⟩
    rintro ⟨i, hi, hiy⟩
    have hyeq : i = WithTopology.ofTopology y := by simpa using congrArg WithTopology.ofTopology hiy
    exact hlt.not_ge (by simpa [m, hlt.le, hyeq] using hi)
  · refine Or.inr ⟨⟨WithTopology.ofTopology y, by simp [m, hgt.le], rfl⟩, ?_⟩
    rintro ⟨i, hi, hix⟩
    have hxeq : i = WithTopology.ofTopology x := by simpa using congrArg WithTopology.ofTopology hix
    exact hgt.not_ge (by simpa [m, hgt.le, hxeq] using hi)

private lemma specializes_chainFinThree {a b : Fin 3} (hab : a ≤ b) :
    WithTopology.toTopology chainTopologyFinThree a ⤳
      WithTopology.toTopology chainTopologyFinThree b := by
  rw [specializes_iff_forall_open]
  intro U hUo hb
  rw [WithTopology.isOpen_iff] at hUo
  have hUo' : ∀ i j : Fin 3,
      j ∈ WithTopology.toTopology chainTopologyFinThree ⁻¹' U → i ≤ j →
        i ∈ WithTopology.toTopology chainTopologyFinThree ⁻¹' U := hUo
  exact hUo' a b hb hab

/-- `WithTopology (Fin 3) chainTopologyFinThree` is not a $T_{\frac{1}{4}}$-space, separating
$T_0$ from $T_{\frac{1}{4}}$. -/
theorem not_tQuarterSpace_chainFinThree :
    ¬ TQuarterSpace (WithTopology (Fin 3) chainTopologyFinThree) := by
  intro h
  rcases tQuarterSpace_iff_forall_specializes.mp h
      (WithTopology.toTopology chainTopologyFinThree 0)
      (WithTopology.toTopology chainTopologyFinThree 1)
      (WithTopology.toTopology chainTopologyFinThree 2)
      (specializes_chainFinThree (by decide)) (specializes_chainFinThree (by decide)) with
      hEq | hEq
  · exact absurd (WithTopology.toTopology_injective _ hEq) (by decide)
  · exact absurd (WithTopology.toTopology_injective _ hEq) (by decide)

end Witnesses

end TopologicalSpace
