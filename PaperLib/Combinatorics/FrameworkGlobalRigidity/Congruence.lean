module

public import PaperLib.Geometry.Euclidean.RigidMotion
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Bar-and-Joint Framework Equivalence, Congruence, Affine Isometries, and Local Rigidity

Metric, affine-isometric, and local rigidity theory of bar-and-joint frameworks $(G, p)$ over
simple undirected graphs $G$ in real inner product spaces.

## Main declarations

* `EuclideanGeometry.AreFrameworkEquivalent`, `EuclideanGeometry.AreFrameworkCongruent`,
  `EuclideanGeometry.IsGloballyRigid`, `EuclideanGeometry.IsGloballyRigidIn`,
  `EuclideanGeometry.IsLocallyRigid`.
* `EuclideanGeometry.affineSpanIsometryEquivOfCongruent`,
  `EuclideanGeometry.existsUnique_affineSpanIsometryEquiv_of_areFrameworkCongruent`,
  `EuclideanGeometry.areFrameworkCongruent_tfae`,
  `EuclideanGeometry.existsUnique_affineIsometryEquiv_of_affineSpan_eq_top`.
* `EuclideanGeometry.IsInfinitesimallyRigid.isLocallyRigid`, `EuclideanGeometry.planarDiamondGraph`,
  `EuclideanGeometry.exists_isGloballyRigidIn_and_not_planar`,
  `EuclideanGeometry.exists_isLocallyRigid_and_not_isGloballyRigid_planar`.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace EuclideanGeometry

section Defs
variable {ι V W U : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup U]

/-- Configurations $p \colon \iota \to V$ and $q \colon \iota \to W$ are $G$-equivalent if
$\|p(i) - p(j)\| = \|q(i) - q(j)\|$ for every edge $\{i, j\}$ of $G$. -/
def AreFrameworkEquivalent (G : SimpleGraph ι) (p : ι → V) (q : ι → W) : Prop :=
  ∀ ⦃i j : ι⦄, G.Adj i j → ‖p i - p j‖ = ‖q i - q j‖

/-- Definitional unfolding of `EuclideanGeometry.AreFrameworkEquivalent`. -/
theorem areFrameworkEquivalent_def (G : SimpleGraph ι) (p : ι → V) (q : ι → W) :
    AreFrameworkEquivalent G p q = (∀ ⦃i j : ι⦄, G.Adj i j → ‖p i - p j‖ = ‖q i - q j‖) := rfl

/-- Unfolding characterization of `EuclideanGeometry.AreFrameworkEquivalent`. -/
@[grind =] theorem areFrameworkEquivalent_iff {G : SimpleGraph ι} {p : ι → V} {q : ι → W} :
    AreFrameworkEquivalent G p q ↔ ∀ ⦃i j : ι⦄, G.Adj i j → ‖p i - p j‖ = ‖q i - q j‖ := Iff.rfl

/-- Every configuration is $G$-equivalent to itself. -/
@[refl] theorem AreFrameworkEquivalent.refl (G : SimpleGraph ι) (p : ι → V) :
    AreFrameworkEquivalent G p p := fun _ _ _ ↦ rfl

/-- Symmetry of $G$-equivalence between configurations. -/
@[symm] theorem AreFrameworkEquivalent.symm {G : SimpleGraph ι} {p : ι → V} {q : ι → W}
    (h : AreFrameworkEquivalent G p q) : AreFrameworkEquivalent G q p := fun _ _ hij ↦ (h hij).symm

/-- Transitivity of $G$-equivalence across configurations. -/
@[trans] theorem AreFrameworkEquivalent.trans {G : SimpleGraph ι} {p : ι → V} {q : ι → W}
    {r : ι → U} (hpq : AreFrameworkEquivalent G p q) (hqr : AreFrameworkEquivalent G q r) :
    AreFrameworkEquivalent G p r := fun _ _ hij ↦ (hpq hij).trans (hqr hij)

/-- Any two configurations are vacuously equivalent on the edgeless graph $\bot$. -/
@[simp] theorem areFrameworkEquivalent_bot (p : ι → V) (q : ι → W) :
    AreFrameworkEquivalent (⊥ : SimpleGraph ι) p q := fun _ _ hij ↦ hij.elim

/-- Metric characterization of $G$-equivalence via pairwise vertex distances along edges. -/
theorem areFrameworkEquivalent_iff_dist_eq {G : SimpleGraph ι} {p : ι → V} {q : ι → W} :
    AreFrameworkEquivalent G p q ↔
      ∀ ⦃i j : ι⦄, G.Adj i j → dist (p i) (p j) = dist (q i) (q j) := by
  simp_rw [areFrameworkEquivalent_iff, dist_eq_norm]

/-- Squared-norm characterization of $G$-equivalence along edges. -/
theorem areFrameworkEquivalent_iff_norm_sub_sq_eq {G : SimpleGraph ι} {p : ι → V} {q : ι → W} :
    AreFrameworkEquivalent G p q ↔ ∀ ⦃i j : ι⦄, G.Adj i j → ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 :=
  ⟨fun h i j hij ↦ by rw [h hij],
    fun h _ _ hij ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h hij)⟩

/-- Configurations $p \colon \iota \to V$ and $q \colon \iota \to W$ are congruent if
$\|p(i) - p(j)\| = \|q(i) - q(j)\|$ for all $i, j \in \iota$. -/
def AreFrameworkCongruent (p : ι → V) (q : ι → W) : Prop :=
  ∀ i j : ι, ‖p i - p j‖ = ‖q i - q j‖

/-- Definitional unfolding of `EuclideanGeometry.AreFrameworkCongruent`. -/
theorem areFrameworkCongruent_def (p : ι → V) (q : ι → W) :
    AreFrameworkCongruent p q = (∀ i j : ι, ‖p i - p j‖ = ‖q i - q j‖) := rfl

/-- Unfolding characterization of `EuclideanGeometry.AreFrameworkCongruent`. -/
@[grind =] theorem areFrameworkCongruent_iff {p : ι → V} {q : ι → W} :
    AreFrameworkCongruent p q ↔ ∀ i j : ι, ‖p i - p j‖ = ‖q i - q j‖ := Iff.rfl

/-- Every configuration is congruent to itself. -/
@[refl] theorem AreFrameworkCongruent.refl (p : ι → V) : AreFrameworkCongruent p p := fun _ _ ↦ rfl

/-- Symmetry of configuration congruence. -/
@[symm] theorem AreFrameworkCongruent.symm {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q) : AreFrameworkCongruent q p := fun i j ↦ (h i j).symm

/-- Transitivity of configuration congruence. -/
@[trans] theorem AreFrameworkCongruent.trans {p : ι → V} {q : ι → W} {r : ι → U}
    (hpq : AreFrameworkCongruent p q) (hqr : AreFrameworkCongruent q r) :
    AreFrameworkCongruent p r := fun i j ↦ (hpq i j).trans (hqr i j)

/-- Congruence of configurations in $V$ is an equivalence relation. -/
theorem equivalence_areFrameworkCongruent :
    Equivalence (AreFrameworkCongruent (ι := ι) (V := V) (W := V)) :=
  ⟨AreFrameworkCongruent.refl, AreFrameworkCongruent.symm, AreFrameworkCongruent.trans⟩

/-- Every congruent pair of configurations is $G$-equivalent for any simple graph $G$. -/
theorem AreFrameworkCongruent.areFrameworkEquivalent {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q) (G : SimpleGraph ι) : AreFrameworkEquivalent G p q :=
  fun i j _ ↦ h i j

/-- Complete-graph equivalence coincides with configuration congruence. -/
@[simp, grind =] theorem areFrameworkEquivalent_top_iff_areFrameworkCongruent
    {p : ι → V} {q : ι → W} :
    AreFrameworkEquivalent (⊤ : SimpleGraph ι) p q ↔ AreFrameworkCongruent p q :=
  ⟨fun h i j ↦ by by_cases hij : i = j <;> [subst hij; exact h hij]; simp,
    fun h ↦ h.areFrameworkEquivalent ⊤⟩

/-- Metric characterization of configuration congruence via pairwise vertex distances. -/
theorem areFrameworkCongruent_iff_dist_eq {p : ι → V} {q : ι → W} :
    AreFrameworkCongruent p q ↔ ∀ i j : ι, dist (p i) (p j) = dist (q i) (q j) := by
  simp_rw [areFrameworkCongruent_iff, dist_eq_norm]

/-- Squared-norm characterization of configuration congruence. -/
theorem areFrameworkCongruent_iff_norm_sub_sq_eq {p : ι → V} {q : ι → W} :
    AreFrameworkCongruent p q ↔ ∀ i j : ι, ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 :=
  ⟨fun h i j ↦ by rw [h i j], fun h i j ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h i j)⟩

/-- A framework $(G, p)$ in $V$ is globally rigid if every $G$-equivalent $q \colon \iota \to V$ is
congruent to $p$. -/
def IsGloballyRigid (G : SimpleGraph ι) (p : ι → V) : Prop :=
  ∀ q : ι → V, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q

/-- Definitional unfolding of `EuclideanGeometry.IsGloballyRigid`. -/
theorem isGloballyRigid_def (G : SimpleGraph ι) (p : ι → V) :
    IsGloballyRigid G p = (∀ q : ι → V, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q) :=
  rfl

/-- Unfolding characterization of `EuclideanGeometry.IsGloballyRigid`. -/
@[grind =] theorem isGloballyRigid_iff {G : SimpleGraph ι} {p : ι → V} :
    IsGloballyRigid G p ↔ ∀ q : ι → V, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q :=
  Iff.rfl

variable (W) in
/-- Cross-space global rigidity: $(G, p)$ is globally rigid in target normed space $W$ if every
$G$-equivalent $q \colon \iota \to W$ is congruent to $p$. -/
def IsGloballyRigidIn (G : SimpleGraph ι) (p : ι → V) : Prop :=
  ∀ q : ι → W, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q

variable (W) in
/-- Definitional unfolding of `EuclideanGeometry.IsGloballyRigidIn`. -/
theorem isGloballyRigidIn_def (G : SimpleGraph ι) (p : ι → V) :
    IsGloballyRigidIn W G p =
      (∀ q : ι → W, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsGloballyRigidIn`. -/
@[grind =] theorem isGloballyRigidIn_iff {G : SimpleGraph ι} {p : ι → V} :
    IsGloballyRigidIn W G p ↔
      ∀ q : ι → W, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q := Iff.rfl

/-- Global rigidity in $V$ coincides with `IsGloballyRigidIn V`. -/
theorem isGloballyRigid_iff_isGloballyRigidIn_self {G : SimpleGraph ι} {p : ι → V} :
    IsGloballyRigid G p ↔ IsGloballyRigidIn V G p := Iff.rfl

/-- Cross-space global rigidity in $V$ specializes to `IsGloballyRigid`. -/
theorem IsGloballyRigidIn.isGloballyRigid {G : SimpleGraph ι} {p : ι → V}
    (h : IsGloballyRigidIn V G p) : IsGloballyRigid G p := h

/-- Equipping $V^\iota$ with the product topology, $(G, p)$ is locally rigid in $V$ if every
$G$-equivalent configuration sufficiently close to $p$ is congruent to $p$. -/
def IsLocallyRigid (G : SimpleGraph ι) (p : ι → V) : Prop :=
  ∀ᶠ q in 𝓝 p, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q

/-- Definitional unfolding of `EuclideanGeometry.IsLocallyRigid`. -/
theorem isLocallyRigid_def (G : SimpleGraph ι) (p : ι → V) :
    IsLocallyRigid G p = (∀ᶠ q in 𝓝 p, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q) :=
  rfl

/-- Unfolding characterization of `EuclideanGeometry.IsLocallyRigid`. -/
@[grind =] theorem isLocallyRigid_iff {G : SimpleGraph ι} {p : ι → V} :
    IsLocallyRigid G p ↔ ∀ᶠ q in 𝓝 p, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q :=
  Iff.rfl

/-- Explicit neighborhood characterization of `EuclideanGeometry.IsLocallyRigid`. -/
theorem isLocallyRigid_iff_exists_mem_nhds {G : SimpleGraph ι} {p : ι → V} :
    IsLocallyRigid G p ↔
      ∃ S ∈ 𝓝 p, ∀ q ∈ S, AreFrameworkEquivalent G p q → AreFrameworkCongruent p q :=
  Filter.eventually_iff_exists_mem
end Defs

section AffineIsometry
variable {ι V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Polarization relative to $i_0 \in \iota$: $p$ and $q$ are congruent iff their displacements
from $i_0$ have equal inner products. -/
theorem areFrameworkCongruent_iff_inner_sub_eq {p : ι → V} {q : ι → W} (i₀ : ι) :
    AreFrameworkCongruent p q ↔
      ∀ i j : ι, ⟪p i - p i₀, p j - p i₀⟫_ℝ = ⟪q i - q i₀, q j - q i₀⟫_ℝ := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hsq : ‖(p i - p i₀) - (p j - p i₀)‖ ^ 2 = ‖(q i - q i₀) - (q j - q i₀)‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, h i j]
    rw [norm_sub_sq_real (p i - p i₀) (p j - p i₀),
      norm_sub_sq_real (q i - q i₀) (q j - q i₀)] at hsq
    linarith [show ‖p i - p i₀‖ ^ 2 = ‖q i - q i₀‖ ^ 2 by rw [h i i₀],
      show ‖p j - p i₀‖ ^ 2 = ‖q j - q i₀‖ ^ 2 by rw [h j i₀]]
  · have hsq : ‖(p i - p i₀) - (p j - p i₀)‖ ^ 2 = ‖(q i - q i₀) - (q j - q i₀)‖ ^ 2 := by
      rw [norm_sub_sq_real (p i - p i₀) (p j - p i₀), norm_sub_sq_real (q i - q i₀) (q j - q i₀),
        ← real_inner_self_eq_norm_sq (p i - p i₀), ← real_inner_self_eq_norm_sq (p j - p i₀),
        ← real_inner_self_eq_norm_sq (q i - q i₀), ← real_inner_self_eq_norm_sq (q j - q i₀),
        h i i, h i j, h j j]
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Centered Gram-matrix characterization of congruence relative to $i_0 \in \iota$. -/
theorem areFrameworkCongruent_iff_gram_sub_eq {p : ι → V} {q : ι → W} (i₀ : ι) :
    AreFrameworkCongruent p q ↔
      Matrix.gram ℝ (fun i : ι ↦ p i - p i₀) = Matrix.gram ℝ (fun i : ι ↦ q i - q i₀) := by
  rw [areFrameworkCongruent_iff_inner_sub_eq i₀, ← Matrix.ext_iff]; simp_rw [Matrix.gram_apply]

/-- The direction of $\mathrm{aff}(p(\iota))$ equals the span of displacements from $i_0$. -/
theorem direction_affineSpan_range_eq_span_sub (p : ι → V) (i₀ : ι) :
    (affineSpan ℝ (Set.range p)).direction =
      Submodule.span ℝ (Set.range fun i : ι ↦ p i - p i₀) := by
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]; rfl

/-- Canonical intrinsic $\mathbb{R}$-affine isometric equivalence
$\mathrm{aff}(p(\iota)) \xrightarrow{\sim} \mathrm{aff}(q(\iota))$ between the affine spans of
congruent configurations on a nonempty index set, sending $p(i)$ to $q(i)$ for all $i$. -/
noncomputable def affineSpanIsometryEquivOfCongruent [Nonempty ι] {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q) :
    affineSpan ℝ (Set.range p) ≃ᵃⁱ[ℝ] affineSpan ℝ (Set.range q) :=
  let i₀ : ι := Classical.arbitrary ι
  (AffineIsometryEquiv.vaddConst ℝ ⟨p i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩).symm.trans
    ((((LinearIsometryEquiv.ofEq _ _ (direction_affineSpan_range_eq_span_sub p i₀)).trans
      ((TauCeti.spanEquivOfInnerEq ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h)).trans
        (LinearIsometryEquiv.ofEq _ _
          (direction_affineSpan_range_eq_span_sub q i₀).symm))).toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ ⟨q i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩))

/-- Definitional unfolding of `EuclideanGeometry.affineSpanIsometryEquivOfCongruent`. -/
theorem affineSpanIsometryEquivOfCongruent_def [Nonempty ι] {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q) :
    affineSpanIsometryEquivOfCongruent h =
      let i₀ : ι := Classical.arbitrary ι
      (AffineIsometryEquiv.vaddConst ℝ ⟨p i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩).symm.trans
        ((((LinearIsometryEquiv.ofEq _ _ (direction_affineSpan_range_eq_span_sub p i₀)).trans
          ((TauCeti.spanEquivOfInnerEq ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h)).trans
            (LinearIsometryEquiv.ofEq _ _
              (direction_affineSpan_range_eq_span_sub q i₀).symm))).toAffineIsometryEquiv).trans
          (AffineIsometryEquiv.vaddConst ℝ ⟨q i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩)) := rfl

/-- `affineSpanIsometryEquivOfCongruent` maps each vertex $p(i)$ to $q(i)$. -/
@[simp] theorem affineSpanIsometryEquivOfCongruent_apply [Nonempty ι] {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q) (i : ι) :
    (affineSpanIsometryEquivOfCongruent h ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩ : W) = q i := by
  let i₀ : ι := Classical.arbitrary ι
  let xi : affineSpan ℝ (Set.range p) := ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩
  let x₀ : affineSpan ℝ (Set.range p) := ⟨p i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩
  let L₀ : (affineSpan ℝ (Set.range p)).direction ≃ₗᵢ[ℝ] (affineSpan ℝ (Set.range q)).direction :=
    (LinearIsometryEquiv.ofEq _ _ (direction_affineSpan_range_eq_span_sub p i₀)).trans
      ((TauCeti.spanEquivOfInnerEq ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h)).trans
        (LinearIsometryEquiv.ofEq _ _ (direction_affineSpan_range_eq_span_sub q i₀).symm))
  change ((L₀ (xi -ᵥ x₀) +ᵥ (⟨q i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩ :
    affineSpan ℝ (Set.range q)) : affineSpan ℝ (Set.range q)) : W) = q i
  have hv : (xi -ᵥ x₀ : (affineSpan ℝ (Set.range p)).direction) =
      ⟨p i - p i₀, AffineSubspace.vsub_mem_direction xi.property x₀.property⟩ := rfl
  have hL : (L₀ ⟨p i - p i₀, AffineSubspace.vsub_mem_direction xi.property x₀.property⟩ : W) =
      q i - q i₀ := by
    simp only [L₀, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofEq_apply]
    exact congrArg Subtype.val
      (TauCeti.spanEquivOfInnerEq_apply ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h) i)
  rw [hv]; change (L₀ ⟨p i - p i₀, _⟩ : W) + q i₀ = q i; rw [hL, sub_add_cancel]

/-- Any affine isometric equivalence between $\mathrm{aff}(p(\iota))$ and $\mathrm{aff}(q(\iota))$
mapping $p(i)$ to $q(i)$ for all $i \in \iota$ equals `affineSpanIsometryEquivOfCongruent`. -/
theorem eq_affineSpanIsometryEquivOfCongruent [Nonempty ι] {p : ι → V} {q : ι → W}
    (h : AreFrameworkCongruent p q)
    {Φ : affineSpan ℝ (Set.range p) ≃ᵃⁱ[ℝ] affineSpan ℝ (Set.range q)}
    (hΦ : ∀ i : ι, (Φ ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩ : W) = q i) :
    Φ = affineSpanIsometryEquivOfCongruent h := by
  let i₀ : ι := Classical.arbitrary ι
  let x₀ : affineSpan ℝ (Set.range p) := ⟨p i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩⟩
  have hx₀ : Φ x₀ = affineSpanIsometryEquivOfCongruent h x₀ :=
    Subtype.ext ((hΦ i₀).trans (affineSpanIsometryEquivOfCongruent_apply h i₀).symm)
  have hdp := direction_affineSpan_range_eq_span_sub p i₀
  have hdq := direction_affineSpan_range_eq_span_sub q i₀
  have hL : ∀ (e : affineSpan ℝ (Set.range p) ≃ᵃⁱ[ℝ] affineSpan ℝ (Set.range q))
      (he : ∀ i : ι, (e ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩ : W) = q i),
      (LinearIsometryEquiv.ofEq _ _ hdp).symm.trans
        (e.linearIsometryEquiv.trans (LinearIsometryEquiv.ofEq _ _ hdq)) =
        TauCeti.spanEquivOfInnerEq ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h) := fun e he ↦
    TauCeti.eq_spanEquivOfInnerEq _ fun i ↦ by
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofEq_apply]
      let xi : affineSpan ℝ (Set.range p) := ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩
      have hv : ((LinearIsometryEquiv.ofEq _ _ hdp).symm
          ⟨p i - p i₀, Submodule.subset_span (Set.mem_range_self i)⟩ :
          (affineSpan ℝ (Set.range p)).direction) = xi -ᵥ x₀ := rfl
      rw [hv, e.map_vsub]; change (e xi : W) - (e x₀ : W) = q i - q i₀; rw [he i, he i₀]
  have h12 := (hL Φ hΦ).trans
    (hL (affineSpanIsometryEquivOfCongruent h) (affineSpanIsometryEquivOfCongruent_apply h)).symm
  have hlin : Φ.linearIsometryEquiv =
      (affineSpanIsometryEquivOfCongruent h).linearIsometryEquiv := by
    ext v
    have hv := congrArg Subtype.val
      (LinearIsometryEquiv.congr_fun h12 ((LinearIsometryEquiv.ofEq _ _ hdp) v))
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofEq_apply] at hv
    rwa [LinearIsometryEquiv.symm_apply_apply] at hv
  ext x; rw [← vsub_vadd x x₀, Φ.map_vadd, (affineSpanIsometryEquivOfCongruent h).map_vadd,
    hlin, hx₀]

/-- Existence and uniqueness of the intrinsic affine-span isometric equivalence between congruent
configurations on a nonempty index set. -/
theorem existsUnique_affineSpanIsometryEquiv_of_areFrameworkCongruent [Nonempty ι]
    {p : ι → V} {q : ι → W} (h : AreFrameworkCongruent p q) :
    ∃! Φ : affineSpan ℝ (Set.range p) ≃ᵃⁱ[ℝ] affineSpan ℝ (Set.range q),
      ∀ i : ι, (Φ ⟨p i, mem_affineSpan ℝ ⟨i, rfl⟩⟩ : W) = q i :=
  ⟨affineSpanIsometryEquivOfCongruent h, affineSpanIsometryEquivOfCongruent_apply h,
    fun _ hΦ ↦ eq_affineSpanIsometryEquivOfCongruent h hΦ⟩

/-- Applying $\Phi \colon V \xrightarrow{\sim} W$ vertexwise to $p$ yields a congruent
configuration. -/
theorem areFrameworkCongruent_of_affineIsometryEquiv (p : ι → V) (Φ : V ≃ᵃⁱ[ℝ] W) :
    AreFrameworkCongruent p (fun i ↦ Φ (p i)) :=
  areFrameworkCongruent_iff_dist_eq.mpr fun i j ↦ (Φ.dist_map (p i) (p j)).symm

/-- Ambient affine isometric equivalences agreeing on an affinely spanning configuration $p$ are
equal. -/
theorem eq_of_affineIsometryEquiv_apply_eq_of_affineSpan_eq_top {p : ι → V}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {Φ₁ Φ₂ : V ≃ᵃⁱ[ℝ] W}
    (h : ∀ i : ι, Φ₁ (p i) = Φ₂ (p i)) : Φ₁ = Φ₂ := by
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V hp
  have hspan : Submodule.span ℝ (Set.range fun i : ι ↦ p i - p i₀) = ⊤ := by
    have hd := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀,
      AffineSubspace.direction_top] at hd
  have hlin : ∀ v : V, Φ₁.linearIsometryEquiv v = Φ₂.linearIsometryEquiv v := fun v ↦ by
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
      (fun r _ _ ih ↦ by rw [map_smul, map_smul, ih]) (hspan ▸ Submodule.mem_top : v ∈ _)
    obtain ⟨i, rfl⟩ := hu
    change Φ₁.linearIsometryEquiv (p i -ᵥ p i₀) = Φ₂.linearIsometryEquiv (p i -ᵥ p i₀)
    rw [Φ₁.map_vsub, Φ₂.map_vsub, h i, h i₀]
  ext x; rw [← vsub_vadd x (p i₀), Φ₁.map_vadd, Φ₂.map_vadd, hlin, h i₀]

/-- In finite-dimensional $V$, configurations $p, q \colon \iota \to V$ are congruent iff there
exists $\Phi \in V \simeq^{\mathrm{ai}} V$ sending $p(i)$ to $q(i)$ for all $i \in \iota$. -/
theorem areFrameworkCongruent_iff_exists_affineIsometryEquiv [FiniteDimensional ℝ V]
    {p q : ι → V} :
    AreFrameworkCongruent p q ↔ ∃ Φ : V ≃ᵃⁱ[ℝ] V, ∀ i : ι, Φ (p i) = q i := by
  refine ⟨fun h ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ by
    simpa [funext hΦ] using areFrameworkCongruent_of_affineIsometryEquiv p Φ⟩
  by_cases hι : IsEmpty ι
  · exact ⟨AffineIsometryEquiv.refl ℝ V, fun i ↦ (hι.false i).elim⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨U, hU⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
      ((areFrameworkCongruent_iff_inner_sub_eq i₀).mp h)
    refine ⟨(AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm.trans
      (U.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (q i₀))), fun i ↦ ?_⟩
    change U (p i - p i₀) + q i₀ = q i; rw [hU i, sub_add_cancel]

/-- Three-way characterization of congruence in finite-dimensional $V$: pairwise distance equality,
pairwise squared-distance equality, and ambient Euclidean affine isometric equivalence. -/
theorem areFrameworkCongruent_tfae [FiniteDimensional ℝ V] (p q : ι → V) :
    List.TFAE [AreFrameworkCongruent p q, ∀ i j : ι, ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2,
      ∃ Φ : V ≃ᵃⁱ[ℝ] V, ∀ i : ι, Φ (p i) = q i] := by
  tfae_have 1 ↔ 2 := areFrameworkCongruent_iff_norm_sub_sq_eq
  tfae_have 1 ↔ 3 := areFrameworkCongruent_iff_exists_affineIsometryEquiv
  tfae_finish

/-- In finite-dimensional $V$, when $\mathrm{aff}(p(\iota)) = V$ and $q \colon \iota \to V$ is
congruent to $p$, there exists a unique $\Phi \in V \simeq^{\mathrm{ai}} V$ with $\Phi(p(i)) = q(i)$
for all $i \in \iota$. -/
theorem existsUnique_affineIsometryEquiv_of_affineSpan_eq_top [FiniteDimensional ℝ V]
    {p q : ι → V} (hp : affineSpan ℝ (Set.range p) = ⊤) (h : AreFrameworkCongruent p q) :
    ∃! Φ : V ≃ᵃⁱ[ℝ] V, ∀ i : ι, Φ (p i) = q i := by
  obtain ⟨Φ, hΦ⟩ := areFrameworkCongruent_iff_exists_affineIsometryEquiv.mp h
  exact ⟨Φ, hΦ, fun _ hΨ ↦
    eq_of_affineIsometryEquiv_apply_eq_of_affineSpan_eq_top hp fun i ↦ (hΨ i).trans (hΦ i).symm⟩
end AffineIsometry

section MonotonicityAndGraphIso
variable {ι ι' V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- Spanning-subgraph anti-monotonicity of bar-equivalence ($G \le H$). -/
theorem AreFrameworkEquivalent.mono {G H : SimpleGraph ι} (hle : G ≤ H)
    {p : ι → V} {q : ι → W} (h : AreFrameworkEquivalent H p q) :
    AreFrameworkEquivalent G p q := fun _ _ hij ↦ h (hle hij)

/-- Spanning-subgraph monotonicity of cross-space global rigidity. -/
theorem IsGloballyRigidIn.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : IsGloballyRigidIn W G p) : IsGloballyRigidIn W H p := fun q hq ↦ h q (hq.mono hle)

/-- Spanning-subgraph monotonicity of global rigidity. -/
theorem IsGloballyRigid.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : IsGloballyRigid G p) : IsGloballyRigid H p := fun q hq ↦ h q (hq.mono hle)

/-- Spanning-subgraph monotonicity of local rigidity. -/
theorem IsLocallyRigid.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : IsLocallyRigid G p) : IsLocallyRigid H p :=
  Filter.Eventually.mono h fun _ hq heq ↦ hq (heq.mono hle)

variable (W) in
/-- Every complete framework $(K_\iota, p)$ is universally globally rigid in $W$. -/
@[simp] theorem isGloballyRigidIn_top (p : ι → V) : IsGloballyRigidIn W (⊤ : SimpleGraph ι) p :=
  fun _ hq ↦ areFrameworkEquivalent_top_iff_areFrameworkCongruent.mp hq

/-- Every complete framework $(K_\iota, p)$ is globally rigid in $V$. -/
@[simp] theorem isGloballyRigid_top (p : ι → V) : IsGloballyRigid (⊤ : SimpleGraph ι) p :=
  isGloballyRigidIn_top V p

/-- Every globally rigid framework $(G, p)$ in $V$ is locally rigid in $V$. -/
theorem IsGloballyRigid.isLocallyRigid {G : SimpleGraph ι} {p : ι → V}
    (h : IsGloballyRigid G p) : IsLocallyRigid G p := Filter.Eventually.of_forall h

/-- Bar-equivalence is invariant under relabeling along $\sigma \colon G' \xrightarrow{\sim} G$. -/
@[simp] theorem areFrameworkEquivalent_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) (q : ι → W) :
    AreFrameworkEquivalent G' (p ∘ σ) (q ∘ σ) ↔ AreFrameworkEquivalent G p q :=
  ⟨fun h i j hij ↦ by
    simpa [Function.comp_apply] using h (σ.map_rel_iff.mp (by simpa using hij) :
      G'.Adj (σ.symm i) (σ.symm j)),
   fun h _ _ hij' ↦ h (σ.map_rel_iff.mpr hij')⟩

/-- Configuration congruence is invariant under relabeling along an equivalence $\sigma \colon
\iota' \simeq \iota$. -/
@[simp] theorem areFrameworkCongruent_comp_equiv_iff (σ : ι' ≃ ι) (p : ι → V) (q : ι → W) :
    AreFrameworkCongruent (p ∘ σ) (q ∘ σ) ↔ AreFrameworkCongruent p q :=
  ⟨fun h i j ↦ by simpa [Function.comp_apply] using h (σ.symm i) (σ.symm j),
    fun h i' j' ↦ h (σ i') (σ j')⟩

/-- Cross-space global rigidity is invariant under relabeling along $\sigma \colon G'
\xrightarrow{\sim} G$. -/
@[simp] theorem isGloballyRigidIn_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) :
    IsGloballyRigidIn W G' (p ∘ σ) ↔ IsGloballyRigidIn W G p := by
  refine ⟨fun h q hq ↦ (areFrameworkCongruent_comp_equiv_iff σ.toEquiv p q).mp
    (h (q ∘ σ) ((areFrameworkEquivalent_comp_iso_iff σ p q).mpr hq)), fun h q' hq' ↦ ?_⟩
  let q : ι → W := q' ∘ σ.symm
  have hqq' : q ∘ σ = q' := funext fun i' ↦ congrArg q' (σ.symm_apply_apply i')
  rw [← hqq'] at hq' ⊢
  exact (areFrameworkCongruent_comp_equiv_iff σ.toEquiv p q).mpr
    (h q ((areFrameworkEquivalent_comp_iso_iff σ p q).mp hq'))

/-- Global rigidity is invariant under relabeling along $\sigma \colon G' \xrightarrow{\sim} G$. -/
@[simp] theorem isGloballyRigid_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) :
    IsGloballyRigid G' (p ∘ σ) ↔ IsGloballyRigid G p := isGloballyRigidIn_comp_iso_iff σ p

private lemma isLocallyRigid_comp_iso_of {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) {p : ι → V} (hp : IsLocallyRigid G p) : IsLocallyRigid G' (p ∘ σ) := by
  have hcont : Continuous (fun q' : ι' → V ↦ q' ∘ σ.symm) :=
    continuous_pi fun i ↦ continuous_apply (σ.symm i)
  have htend : Filter.Tendsto (fun q' : ι' → V ↦ q' ∘ σ.symm) (𝓝 (p ∘ σ)) (𝓝 p) := by
    convert hcont.continuousAt.tendsto using 2
    exact (funext fun i ↦ congrArg p (σ.apply_symm_apply i)).symm
  refine (htend.eventually hp).mono fun q' hq' heq' ↦ ?_
  have hqq' : (q' ∘ σ.symm) ∘ σ = q' := funext fun i' ↦ congrArg q' (σ.symm_apply_apply i')
  have heq := (areFrameworkEquivalent_comp_iso_iff σ p (q' ∘ σ.symm)).mp (hqq'.symm ▸ heq')
  have hc : AreFrameworkCongruent (p ∘ σ) ((q' ∘ σ.symm) ∘ σ) :=
    (areFrameworkCongruent_comp_equiv_iff σ.toEquiv p (q' ∘ σ.symm)).mpr (hq' heq)
  rwa [hqq'] at hc

/-- Local rigidity is invariant under relabeling along $\sigma \colon G' \xrightarrow{\sim} G$. -/
@[simp] theorem isLocallyRigid_comp_iso_iff {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (p : ι → V) :
    IsLocallyRigid G' (p ∘ σ) ↔ IsLocallyRigid G p :=
  ⟨fun h ↦ by
    simpa [show (p ∘ σ) ∘ σ.symm = p from funext fun i ↦ congrArg p (σ.apply_symm_apply i)] using
      isLocallyRigid_comp_iso_of σ.symm h, isLocallyRigid_comp_iso_of σ⟩
end MonotonicityAndGraphIso

section AffineIsometryInvariance
variable {ι V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]

/-- Bar-equivalence is invariant under post-composing $p$ with an ambient affine isometry $\Psi$. -/
@[simp] theorem areFrameworkEquivalent_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) (q : ι → W) :
    AreFrameworkEquivalent G (Ψ ∘ p) q ↔ AreFrameworkEquivalent G p q :=
  have hΨ := (areFrameworkCongruent_of_affineIsometryEquiv p Ψ).symm
  ⟨(hΨ.symm.areFrameworkEquivalent G).trans, (hΨ.areFrameworkEquivalent G).trans⟩

/-- Configuration congruence is invariant under post-composing $p$ with an ambient affine isometry
$\Psi$. -/
@[simp] theorem areFrameworkCongruent_comp_affineIsometryEquiv_iff
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) (q : ι → W) :
    AreFrameworkCongruent (Ψ ∘ p) q ↔ AreFrameworkCongruent p q :=
  ⟨(areFrameworkCongruent_of_affineIsometryEquiv p Ψ).trans,
    (areFrameworkCongruent_of_affineIsometryEquiv p Ψ).symm.trans⟩

/-- Cross-space global rigidity is invariant under post-composing $p$ with $\Psi \in V
\simeq^{\mathrm{ai}} V$. -/
@[simp] theorem isGloballyRigidIn_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) :
    IsGloballyRigidIn W G (Ψ ∘ p) ↔ IsGloballyRigidIn W G p := by
  simp only [isGloballyRigidIn_iff, areFrameworkEquivalent_comp_affineIsometryEquiv_iff,
    areFrameworkCongruent_comp_affineIsometryEquiv_iff]

/-- Global rigidity is invariant under post-composing $p$ with an ambient affine isometry $\Psi$. -/
@[simp] theorem isGloballyRigid_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) :
    IsGloballyRigid G (Ψ ∘ p) ↔ IsGloballyRigid G p :=
  isGloballyRigidIn_comp_affineIsometryEquiv_iff G Ψ p

/-- Local rigidity is invariant under post-composing $p$ with an ambient affine isometry $\Psi$. -/
@[simp] theorem isLocallyRigid_comp_affineIsometryEquiv_iff (G : SimpleGraph ι)
    (Ψ : V ≃ᵃⁱ[ℝ] V) (p : ι → V) :
    IsLocallyRigid G (Ψ ∘ p) ↔ IsLocallyRigid G p := by
  have haux : ∀ {r : ι → V} (Φ : V ≃ᵃⁱ[ℝ] V), IsLocallyRigid G r → IsLocallyRigid G (Φ ∘ r) :=
    fun {r} Φ hr ↦ by
      have hcont : Continuous (fun q : ι → V ↦ Φ.symm ∘ q) :=
        continuous_pi fun i ↦ Φ.symm.continuous.comp (continuous_apply i)
      have htend : Filter.Tendsto (fun q : ι → V ↦ Φ.symm ∘ q) (𝓝 (Φ ∘ r)) (𝓝 r) := by
        convert hcont.continuousAt.tendsto using 2
        exact (funext fun i ↦ Φ.symm_apply_apply (r i)).symm
      refine (htend.eventually hr).mono fun q hq heq ↦ ?_
      have h2 := areFrameworkCongruent_of_affineIsometryEquiv q Φ.symm
      exact (areFrameworkCongruent_of_affineIsometryEquiv r Φ).symm.trans ((hq
        (((areFrameworkEquivalent_comp_affineIsometryEquiv_iff G Φ r q).mp heq).trans
          (h2.areFrameworkEquivalent G))).trans h2.symm)
  exact ⟨fun h ↦ by
    simpa [show Ψ.symm ∘ (Ψ ∘ p) = p from funext fun i ↦ Ψ.symm_apply_apply (p i)] using
      haux Ψ.symm h, haux Ψ⟩
end AffineIsometryInvariance

section AsimowRothLocalRigidity
private lemma continuous_sum_univ {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} [Fintype ι]
    {f : ι → α → β} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i : ι, f i a) := by
  classical
  exact Finset.univ.induction_on (by simpa using continuous_const) fun j s hj ih ↦ by
    simp_rw [Finset.sum_insert hj]; exact (hf j).add ih

private lemma hasDerivAt_orthCayley_entry {d : ℕ}
    (A : skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) (r s : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Matrix.orthCayley ((-t / 2 : ℝ) • A.val) r s) (A.val r s) 0 := by
  have hinv1 : ContinuousAt (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) 1 :=
    continuousAt_matrix_inv 1 <| by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv, Matrix.det_one]
      exact continuousAt_inv₀ one_ne_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ t : ℝ, t ≠ 0 →
      t⁻¹ • (Matrix.orthCayley ((-(0 + t) / 2 : ℝ) • A.val) r s -
        Matrix.orthCayley ((-(0 : ℝ) / 2 : ℝ) • A.val) r s) =
        (A.val * (1 + (-t / 2 : ℝ) • A.val)⁻¹) r s := fun t ht ↦ by
    have hskew : (-t / 2 : ℝ) • A.val ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.mem_skewAdjoint_matrix_iff, Matrix.transpose_smul,
        Matrix.mem_skewAdjoint_matrix_iff.mp A.property, smul_neg]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint hskew)
    have hmat : Matrix.orthCayley ((-t / 2 : ℝ) • A.val) - 1 =
        (t • A.val) * (1 + (-t / 2 : ℝ) • A.val)⁻¹ := by
      rw [Matrix.orthCayley_def]
      calc (1 - (-t / 2 : ℝ) • A.val) * (1 + (-t / 2 : ℝ) • A.val)⁻¹ - 1
          = (1 - (-t / 2 : ℝ) • A.val) * (1 + (-t / 2 : ℝ) • A.val)⁻¹ -
              (1 + (-t / 2 : ℝ) • A.val) * (1 + (-t / 2 : ℝ) • A.val)⁻¹ := by
                rw [Matrix.mul_nonsing_inv _ hu]
        _ = ((1 - (-t / 2 : ℝ) • A.val) - (1 + (-t / 2 : ℝ) • A.val)) *
              (1 + (-t / 2 : ℝ) • A.val)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = (t • A.val) * (1 + (-t / 2 : ℝ) • A.val)⁻¹ := by congr 1; ext i j; simp; ring
    have hentry := congr_fun (congr_fun hmat r) s; rw [Matrix.sub_apply] at hentry
    rw [show (-(0 : ℝ) / 2 : ℝ) = 0 by ring, zero_smul, show (-(0 + t) / 2 : ℝ) = -t / 2 by ring,
      Matrix.orthCayley_zero, hentry, Matrix.smul_mul, Matrix.smul_apply, inv_smul_smul₀ ht]
  have hcont_in : Continuous (fun t : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + (-t / 2 : ℝ) • A.val) :=
    continuous_const.add ((continuous_id.neg.div_const 2).smul continuous_const)
  have hlim_in : Filter.Tendsto
      (fun t : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) + (-t / 2 : ℝ) • A.val) (𝓝 0) (𝓝 1) := by
    convert hcont_in.continuousAt.tendsto using 2
    rw [show (-(0 : ℝ) / 2 : ℝ) = 0 by ring, zero_smul, add_zero]
  have hlim_inv : Filter.Tendsto
      (fun t : ℝ ↦ ((1 : Matrix (Fin d) (Fin d) ℝ) + (-t / 2 : ℝ) • A.val)⁻¹) (𝓝 0) (𝓝 1) := by
    have hcomp := hinv1.tendsto.comp hlim_in
    rwa [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin d) (Fin d) ℝ))] at hcomp
  have hlim_mat : Filter.Tendsto (fun t : ℝ ↦ A.val * (1 + (-t / 2 : ℝ) • A.val)⁻¹)
      (𝓝[≠] 0) (𝓝 A.val) := by
    convert tendsto_const_nhds.mul (hlim_inv.mono_left nhdsWithin_le_nhds) using 2
    exact (Matrix.mul_one A.val).symm
  have hcont_rs : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M r s) :=
    (continuous_apply s).comp (continuous_apply r)
  exact (hcont_rs.continuousAt.tendsto.comp hlim_mat).congr'
    (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ (hslope t ht).symm))

private lemma hasDerivAt_orthCayley_norm_sq {d : ℕ}
    (A : skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) (x c p₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 :=
          ℝ) (Matrix.orthCayley ((-t / 2 : ℝ) • A.val)) x + t • c - p₀‖ ^ 2)
      (2 * ⟪x - p₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A.val x + c⟫_ℝ) 0 := by
  let f : Fin d → ℝ → ℝ := fun r t ↦
    (∑ s : Fin d, Matrix.orthCayley ((-t / 2 : ℝ) • A.val) r s * x s) + t * c r - p₀ r
  have heq : (fun t : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.orthCayley ((-t / 2 : ℝ) • A.val)) x +
        t • c - p₀‖ ^ 2) = fun t ↦ ∑ r : Fin d, f r t * f r t := funext fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    simp only [f, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanCLM_apply_apply]
  have hf0 : ∀ r : Fin d, f r 0 = x r - p₀ r := fun r ↦ by
    change (∑ s : Fin d, Matrix.orthCayley ((-(0 : ℝ) / 2 : ℝ) • A.val) r s * x s) +
      (0 : ℝ) * c r - p₀ r = x r - p₀ r
    rw [show (-(0 : ℝ) / 2 : ℝ) = 0 by ring, zero_smul, Matrix.orthCayley_zero]
    simp [Matrix.one_apply]
  have hdf : ∀ r : Fin d, HasDerivAt (f r) ((∑ s : Fin d, A.val r s * x s) + c r) 0 := fun r ↦ by
    have hsum1 := HasDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
      (hasDerivAt_orthCayley_entry A r s).mul_const (x s)
    rw [show (∑ s ∈ Finset.univ, fun t : ℝ ↦ Matrix.orthCayley ((-t / 2 : ℝ) • A.val) r s * x s) =
      fun t : ℝ ↦ ∑ s : Fin d, Matrix.orthCayley ((-t / 2 : ℝ) • A.val) r s * x s from
      funext fun t ↦ Finset.sum_apply t Finset.univ _] at hsum1
    simpa [f] using
      (hsum1.add (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (c r))).sub_const (p₀ r)
  have hsum2 := HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦ (hdf r).mul (hdf r)
  rw [show (∑ r ∈ Finset.univ, (f r * f r)) = fun t : ℝ ↦ ∑ r : Fin d, f r t * f r t from
    funext fun t ↦ by simp [Pi.mul_apply]] at hsum2
  rw [heq, show 2 * ⟪x - p₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A.val x + c⟫_ℝ =
      ∑ r : Fin d, (((∑ s : Fin d, A.val r s * x s) + c r) * f r 0 +
        f r 0 * ((∑ s : Fin d, A.val r s * x s) + c r)) from by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hf0 r]; ring]
  exact hsum2

private lemma exists_aligned_config {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (p q : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ q' : ι → EuclideanSpace ℝ (Fin d), AreFrameworkCongruent q q' ∧
      (∑ i : ι, ‖q' i - p i‖ ^ 2) ≤ (∑ i : ι, ‖q i - p i‖ ^ 2) ∧
      ∀ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsInfinitesimalRigidMotion v → ∑ i : ι, ⟪q' i - p i, v (p i)⟫_ℝ = 0 := by
  let bstar : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) := fun Q ↦
    ((Fintype.card ι : ℝ))⁻¹ • ∑ i : ι, (p i - Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i))
  have hbstar_min : ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)),
      ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + bstar Q) - p i‖ ^ 2 ≤
        ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + b) - p i‖ ^ 2 := fun Q b ↦ by
    let r : ι → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + bstar Q) - p i
    let δ : EuclideanSpace ℝ (Fin d) := b - bstar Q
    have hsum_r : ∑ i : ι, r i = 0 := by
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      calc ∑ i : ι, r i
          = ∑ i : ι, (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) - p i) + ∑ _i : ι, bstar Q := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [r]; abel
        _ = ∑ i : ι, (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) - p i) +
              ∑ j : ι, (p j - Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q j)) := by
                dsimp only [bstar]; rw [Finset.sum_const, Finset.card_univ,
                  ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hcard]
        _ = 0 := by rw [← Finset.sum_add_distrib]; simp
    have hexp : ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + b) - p i‖ ^ 2 =
        (∑ i : ι, ‖r i‖ ^ 2) + 2 * ⟪∑ i : ι, r i, δ⟫_ℝ + ∑ _i : ι, ‖δ‖ ^ 2 := by
      simp_rw [show ∀ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + b) - p i‖ ^ 2 =
        ‖r i‖ ^ 2 + 2 * ⟪r i, δ⟫_ℝ + ‖δ‖ ^ 2 from fun i ↦ by
          rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + b) - p i = r i + δ by
            dsimp only [r, δ]; abel, norm_add_sq_real],
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner]
    rw [hexp, hsum_r, inner_zero_left, mul_zero, add_zero]
    linarith [show 0 ≤ ∑ _i : ι, ‖δ‖ ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg ‖δ‖]
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun Q ↦
    ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) Q (q i) + bstar Q) - p i‖ ^ 2
  have hclm : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    Matrix.continuous_toEuclideanCLM
  have hcont_b : Continuous bstar :=
    (continuous_const : Continuous fun _ : Matrix (Fin d) (Fin d) ℝ ↦ ((Fintype.card ι : ℝ))⁻¹).smul
      (continuous_sum_univ fun i ↦
        (continuous_const : Continuous fun _ : Matrix (Fin d) (Fin d) ℝ ↦ p i).sub
          (hclm.clm_apply (continuous_const : Continuous fun _ ↦ q i)))
  have hcont_φ : Continuous φ := continuous_sum_univ fun i ↦
    ((((hclm.clm_apply (continuous_const : Continuous fun _ ↦ q i)).add hcont_b).sub
      (continuous_const : Continuous fun _ ↦ p i)).norm).pow 2
  obtain ⟨Q₀, hQ₀_mem, hQ₀_min⟩ :=
    (TauCeti.Matrix.isCompact_unitaryGroup (n := Fin d) (𝕜 := ℝ)).exists_isMinOn
      ⟨1, Submonoid.one_mem _⟩ hcont_φ.continuousOn
  let q' : ι → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀ (q i) + bstar Q₀
  refine ⟨q', areFrameworkCongruent_iff_norm_sub_sq_eq.mpr fun i j ↦ ?_,
    (hQ₀_min (Submonoid.one_mem _)).trans ((hbstar_min 1 0).trans_eq (by simp)), fun v hv ↦ ?_⟩
  · rw [show q' i - q' j = Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀ (q i - q j) by
      dsimp only [q']; rw [add_sub_add_right_eq_sub, ← map_sub],
      ← real_inner_self_eq_norm_sq (q i - q j),
      ← real_inner_self_eq_norm_sq (Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀ (q i - q j)),
      (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hQ₀_mem) (q i - q j) (q i - q j)]
  · obtain ⟨A_lin, hA_skew, c, hvc⟩ :=
      isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    let b_std := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let A_mat : skewAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
      ⟨LinearMap.toMatrix b_std b_std A_lin, (toMatrix_mem_skewAdjoint_iff A_lin).mp hA_skew⟩
    have hA_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat.val x = A_lin x := fun x ↦ by
      ext r; rw [Matrix.toEuclideanCLM_apply_apply]
      simpa [A_mat, b_std, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr] using
        congr_fun (LinearMap.toMatrix_mulVec_repr b_std b_std A_lin x) r
    let ψ : ℝ → ℝ := fun t ↦ ∑ i : ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.orthCayley ((-t / 2 : ℝ) • A_mat.val)) (q' i) +
        t • c - p i‖ ^ 2
    have hψ_min : IsLocalMin ψ 0 := Filter.Eventually.of_forall fun y ↦ by
      have h0 : ψ 0 = φ Q₀ := by
        change (∑ i : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.orthCayley ((-(0 : ℝ) / 2 : ℝ) • A_mat.val)) (q' i) +
              (0 : ℝ) • c - p i‖ ^ 2) = φ Q₀
        rw [show (-(0 : ℝ) / 2 : ℝ) = 0 by ring, zero_smul, Matrix.orthCayley_zero]; simp [φ, q']
      let C_y : Matrix (Fin d) (Fin d) ℝ := Matrix.orthCayley ((-y / 2 : ℝ) • A_mat.val)
      have hskew_y : (-y / 2 : ℝ) • A_mat.val ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ) := by
        rw [Matrix.mem_skewAdjoint_matrix_iff, Matrix.transpose_smul,
          Matrix.mem_skewAdjoint_matrix_iff.mp A_mat.property, smul_neg]
      have hCy_orth : C_y ∈ Matrix.unitaryGroup (Fin d) ℝ :=
        (Matrix.mem_specialOrthogonalGroup_iff.mp
          (Matrix.orthCayley_mem_specialOrthogonalGroup hskew_y)).1
      let b_y : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) C_y (bstar Q₀) + y • c
      have hrew : ψ y = ∑ i : ι,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (C_y * Q₀) (q i) + b_y) - p i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          congr 2; change Matrix.toEuclideanCLM (𝕜 := ℝ) C_y
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀ (q i) + bstar Q₀) + y • c - p i =
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (C_y * Q₀) (q i) +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) C_y (bstar Q₀) + y • c)) - p i
          rw [map_add, map_mul, mul_apply_eq_comp]; abel
      rw [h0, hrew]
      exact (hQ₀_min (Submonoid.mul_mem _ hCy_orth hQ₀_mem)).trans (hbstar_min (C_y * Q₀) b_y)
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_orthCayley_norm_sq A_mat (q' i) c (p i)
    rw [show (∑ i ∈ Finset.univ, fun t : ℝ ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.orthCayley ((-t / 2 : ℝ) • A_mat.val)) (q' i) +
          t • c - p i‖ ^ 2) = ψ from funext fun t ↦ Finset.sum_apply t Finset.univ _] at hsum
    have hstat := hψ_min.hasDerivAt_eq_zero hsum
    have hterm : ∀ i : ι,
        ⟪q' i - p i, Matrix.toEuclideanCLM (𝕜 := ℝ) A_mat.val (q' i) + c⟫_ℝ =
          ⟪q' i - p i, v (p i)⟫_ℝ := fun i ↦ by
      rw [hA_eq (q' i), hvc (p i),
        show A_lin (q' i) + c = (A_lin (p i) + c) + A_lin (q' i - p i) by rw [map_sub]; abel,
        inner_add_right, real_inner_comm (A_lin (q' i - p i)) (q' i - p i),
        hA_skew.inner_self_eq_zero (q' i - p i), add_zero]
    simp_rw [hterm, ← Finset.mul_sum] at hstat; linarith

/-- **Asimow--Roth Theorem**: Every finite bar-joint framework $(G, p)$ in $\mathbb{R}^d$ that is
infinitesimally rigid ($\ker(R_{G, p}) = T_p$) is locally rigid in $\mathbb{R}^d$. -/
theorem IsInfinitesimallyRigid.isLocallyRigid {ι : Type*} [Finite ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p) : IsLocallyRigid G p := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hι : IsEmpty ι
  · exact Filter.Eventually.of_forall fun _ _ i _ ↦ (hι.false i).elim
  rw [not_isEmpty_iff] at hι; by_contra hnot
  have hnebot : (𝓝 p ⊓ Filter.principal {q : ι → EuclideanSpace ℝ (Fin d) |
      AreFrameworkEquivalent G p q ∧ ¬ AreFrameworkCongruent p q}).NeBot :=
    Filter.frequently_iff_neBot.mp
      (by simpa [IsLocallyRigid, Filter.not_eventually, not_imp] using hnot)
  obtain ⟨q_seq, hq_tend⟩ := Filter.exists_seq_tendsto
    (𝓝 p ⊓ Filter.principal {q : ι → EuclideanSpace ℝ (Fin d) |
      AreFrameworkEquivalent G p q ∧ ¬ AreFrameworkCongruent p q})
  rw [Filter.tendsto_inf, Filter.tendsto_principal] at hq_tend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hq_tend.2
  let qs : ℕ → ι → EuclideanSpace ℝ (Fin d) := fun n ↦ q_seq (n + N₀)
  have hqs_lim : Filter.Tendsto qs Filter.atTop (𝓝 p) :=
    hq_tend.1.comp (Filter.tendsto_add_atTop_nat N₀)
  choose q' hq'_cong hq'_le hq'_orth using fun n : ℕ ↦ exists_aligned_config p (qs n)
  let u : ℕ → ι → EuclideanSpace ℝ (Fin d) := fun n i ↦ q' n i - p i
  have hu_ne : ∀ n : ℕ, ∑ i : ι, ‖u n i‖ ^ 2 ≠ 0 := fun n hzero ↦
    (hN₀ (n + N₀) (by omega)).2 fun i j ↦ by
      have hui : ∀ k : ι, q' n k = p k := fun k ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
        sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hzero
          k (Finset.mem_univ k)
      rw [← hui i, ← hui j, (hq'_cong n i j).symm]
  have hu_pos : ∀ n : ℕ, 0 < Real.sqrt (∑ i : ι, ‖u n i‖ ^ 2) := fun n ↦
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hu_ne n).symm)
  have hu_sq_tend : Filter.Tendsto (fun n : ℕ ↦ ∑ i : ι, ‖u n i‖ ^ 2) Filter.atTop (𝓝 0) := by
    have hcont : Continuous (fun r : ι → EuclideanSpace ℝ (Fin d) ↦ ∑ i : ι, ‖r i - p i‖ ^ 2) :=
      continuous_sum_univ fun i ↦ (((continuous_apply i).sub continuous_const).norm).pow 2
    have h0 : (∑ i : ι, ‖p i - p i‖ ^ 2) = 0 := by simp
    exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hq'_le
      (h0 ▸ hcont.continuousAt.tendsto.comp hqs_lim)
  let r_norm : ℕ → ℝ := fun n ↦ Real.sqrt (∑ i : ι, ‖u n i‖ ^ 2)
  have hu_norm_tend : Filter.Tendsto r_norm Filter.atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hu_sq_tend
    rwa [Real.sqrt_zero] at hcomp
  let w_seq : ℕ → ι → EuclideanSpace ℝ (Fin d) := fun n i ↦ (r_norm n)⁻¹ • u n i
  let S : Set (ι → EuclideanSpace ℝ (Fin d)) := {w | ∑ i : ι, ‖w i‖ ^ 2 = 1}
  have hS_comp : IsCompact S := by
    refine (isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      (isClosed_eq (continuous_sum_univ fun i ↦ ((continuous_apply i).norm).pow 2) continuous_const)
      fun w hw i _ ↦ mem_closedBall_zero_iff.mpr ?_
    have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i)
    rw [hw] at hle; nlinarith [norm_nonneg (w i)]
  have hw_mem : ∀ n : ℕ, w_seq n ∈ S := fun n ↦ by
    change ∑ i : ι, ‖w_seq n i‖ ^ 2 = 1
    have hpos : 0 < ∑ i : ι, ‖u n i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hu_ne n).symm
    simp_rw [show ∀ i : ι, ‖w_seq n i‖ ^ 2 = (r_norm n)⁻¹ ^ 2 * ‖u n i‖ ^ 2 from fun i ↦ by
        dsimp only [w_seq]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs],
      ← Finset.mul_sum, inv_pow, r_norm, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨w, hw_S, φ, hφ_mono, hw_tend⟩ := hS_comp.tendsto_subseq hw_mem
  have hw_orth : ∀ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsInfinitesimalRigidMotion v → ∑ i : ι, ⟪w i, v (p i)⟫_ℝ = 0 := fun v hv ↦ by
    have hseq_zero : ((fun z : ι → EuclideanSpace ℝ (Fin d) ↦ ∑ i : ι, ⟪z i, v (p i)⟫_ℝ) ∘
        (w_seq ∘ φ)) = fun _ : ℕ ↦ 0 := funext fun m ↦ by
      change ∑ i : ι, ⟪(w_seq ∘ φ) m i, v (p i)⟫_ℝ = 0
      simp_rw [show ∀ i : ι, ⟪(w_seq ∘ φ) m i, v (p i)⟫_ℝ =
          (r_norm (φ m))⁻¹ * ⟪q' (φ m) i - p i, v (p i)⟫_ℝ from fun _ ↦ real_inner_smul_left _ _ _,
        ← Finset.mul_sum, hq'_orth (φ m) v hv, mul_zero]
    exact tendsto_nhds_unique ((continuous_sum_univ fun i ↦
      (continuous_apply i).inner continuous_const).continuousAt.tendsto.comp hw_tend)
      (by rw [hseq_zero]; exact tendsto_const_nhds)
  have hw_ker : w ∈ LinearMap.ker (asimowRothRigidityMap G p) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]; intro i j hij
    have hid : ∀ m : ℕ, 2 * ⟪p i - p j, (w_seq ∘ φ) m i - (w_seq ∘ φ) m j⟫_ℝ =
        -(r_norm (φ m) * ‖(w_seq ∘ φ) m i - (w_seq ∘ φ) m j‖ ^ 2) := fun m ↦ by
      dsimp only [Function.comp_apply]
      have hbar : ‖q' (φ m) i - q' (φ m) j‖ ^ 2 = ‖p i - p j‖ ^ 2 := by
        rw [← hq'_cong (φ m) i j, ← (hN₀ (φ m + N₀) (by omega)).1 hij]
      rw [show q' (φ m) i - q' (φ m) j = (p i - p j) + (u (φ m) i - u (φ m) j) by
        dsimp only [u]; abel, norm_add_sq_real] at hbar
      have h0 : 2 * ⟪p i - p j, u (φ m) i - u (φ m) j⟫_ℝ + ‖u (φ m) i - u (φ m) j‖ ^ 2 = 0 := by
        linarith
      have hpos : r_norm (φ m) ≠ 0 := (hu_pos (φ m)).ne'
      rw [show u (φ m) i - u (φ m) j = r_norm (φ m) • (w_seq (φ m) i - w_seq (φ m) j) by
        dsimp only [w_seq]; rw [← smul_sub, smul_inv_smul₀ hpos],
        real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h0
      have hdiv : r_norm (φ m) * (2 * ⟪p i - p j, w_seq (φ m) i - w_seq (φ m) j⟫_ℝ +
          r_norm (φ m) * ‖w_seq (φ m) i - w_seq (φ m) j‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hdiv).elim (fun hr0 ↦ absurd hr0 hpos) fun hsum0 ↦ by linarith
    have hlhs : Filter.Tendsto
        ((fun z : ι → EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪p i - p j, z i - z j⟫_ℝ) ∘ (w_seq ∘ φ))
        Filter.atTop (𝓝 (2 * ⟪p i - p j, w i - w j⟫_ℝ)) :=
      (continuous_const.mul (continuous_const.inner
        ((continuous_apply i).sub (continuous_apply j)))).continuousAt.tendsto.comp hw_tend
    have hrhs : Filter.Tendsto
        (fun m : ℕ ↦ -(r_norm (φ m) * ‖(w_seq ∘ φ) m i - (w_seq ∘ φ) m j‖ ^ 2))
        Filter.atTop (𝓝 0) := by
      simpa using ((hu_norm_tend.comp hφ_mono.tendsto_atTop).mul
        (((((continuous_apply i).sub (continuous_apply j)).norm).pow 2).continuousAt.tendsto.comp
          hw_tend)).neg
    have hid_fn : ((fun z : ι → EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪p i - p j, z i - z j⟫_ℝ) ∘
        (w_seq ∘ φ)) =
        fun m : ℕ ↦ -(r_norm (φ m) * ‖(w_seq ∘ φ) m i - (w_seq ∘ φ) m j‖ ^ 2) := funext hid
    linarith [tendsto_nhds_unique hlhs (hid_fn ▸ hrhs)]
  obtain ⟨v, hv, rfl⟩ := mem_trivialFlexSubmodule_iff.mp
    ((isInfinitesimallyRigid_iff.mp hrig) ▸ hw_ker)
  have hself : ∑ i : ι, ‖(v ∘ p) i‖ ^ 2 = 0 := by
    simpa [Function.comp_apply, real_inner_self_eq_norm_sq] using hw_orth v hv
  linarith [show ∑ i : ι, ‖(v ∘ p) i‖ ^ 2 = 1 from hw_S]
end AsimowRothLocalRigidity

section PlanarWitnesses
/-- The planar diamond graph $G_{\mathrm{diam}} = K_4 \setminus \{\{0, 2\}\}$ on `Fin 4`, obtained
by deleting the diagonal $\{0, 2\}$ from $K_4$. -/
def planarDiamondGraph : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}

/-- Definitional unfolding of `EuclideanGeometry.planarDiamondGraph`. -/
theorem planarDiamondGraph_def :
    planarDiamondGraph = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)} := rfl

/-- Adjacency characterization of `EuclideanGeometry.planarDiamondGraph`. -/
@[simp, grind =] theorem planarDiamondGraph_adj {i j : Fin 4} :
    planarDiamondGraph.Adj i j ↔ i ≠ j ∧ ¬((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) := by
  simp [planarDiamondGraph, SimpleGraph.deleteEdges_adj]

/-- The planar diamond graph $K_4 \setminus \{\{0, 2\}\}$ on `Fin 4` has $5$ edges. -/
theorem natCard_edgeSet_planarDiamondGraph :
    Nat.card planarDiamondGraph.edgeSet = 5 := by
  let G₀ := (⊤ : SimpleGraph (Fin 4)).deleteEdges ({s(0, 2)} : Set (Sym2 (Fin 4)))
  rw [planarDiamondGraph_def, Nat.card_eq_fintype_card, G₀.card_edgeSet]; decide

/-- On the planar unit square $p = ((0, 0), (1, 0), (1, 1), (0, 1))$ in $\mathbb{R}^2$, the diamond
framework $(K_4 \setminus \{\{0, 2\}\}, p)$ is Asimow--Roth infinitesimally rigid. -/
theorem isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig :
    IsInfinitesimallyRigid planarDiamondGraph unitSquareConfig := by
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm ?_
    (trivialFlexSubmodule_le_ker_asimowRothRigidityMap planarDiamondGraph unitSquareConfig)
  intro u hu
  rw [← isInfinitesimallyRigid_iff.mp isInfinitesimallyRigid_top_unitSquareConfig]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu ⊢
  have h01 := hu 0 1 (by simp); have h12 := hu 1 2 (by simp)
  have h23 := hu 2 3 (by simp); have h30 := hu 3 0 (by simp); have h13 := hu 1 3 (by simp)
  simp only [unitSquareConfig_zero, unitSquareConfig_one, unitSquareConfig_two,
    unitSquareConfig_three, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01 h12 h23 h30 h13
  intro i j hij; fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitSquareConfig_zero,
      unitSquareConfig_one, unitSquareConfig_two, unitSquareConfig_three, PiLp.inner_apply,
      Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith)

/-- On the planar unit square in $\mathbb{R}^2$, $(K_4 \setminus \{\{0, 2\}\}, p)$ is locally
rigid. -/
theorem isLocallyRigid_planarDiamondGraph_unitSquareConfig :
    IsLocallyRigid planarDiamondGraph unitSquareConfig :=
  isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig.isLocallyRigid

private lemma planar_norm_sub_sq_eq (x y z w : EuclideanSpace ℝ (Fin 2)) :
    (‖x - y‖ ^ 2 = ‖z - w‖ ^ 2) ↔
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- On the planar unit square in $\mathbb{R}^2$, $(K_4 \setminus \{\{0, 2\}\}, p)$ is not globally
rigid: folding vertex $0$ across the diagonal through $p(1)$ and $p(3)$ to $(1, 1)$ preserves all
five bar lengths while collapsing $\|q(0) - q(2)\| = 0 \ne \sqrt{2}$. -/
theorem not_isGloballyRigid_planarDiamondGraph_unitSquareConfig :
    ¬ IsGloballyRigid planarDiamondGraph unitSquareConfig := by
  intro hglob
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, 0], !₂[1, 1], !₂[0, 1]]
  have hq0 : q 0 = !₂[1, 1] := rfl; have hq1 : q 1 = !₂[1, 0] := rfl
  have hq2 : q 2 = !₂[1, 1] := rfl; have hq3 : q 3 = !₂[0, 1] := rfl
  have heq : AreFrameworkEquivalent planarDiamondGraph unitSquareConfig q := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
    intro i j hij; rw [planarDiamondGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;>
      (rw [planar_norm_sub_sq_eq]; simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hq0, hq1, hq2, hq3, unitSquareConfig_zero, unitSquareConfig_one, unitSquareConfig_two,
        unitSquareConfig_three])
  have h02 := (planar_norm_sub_sq_eq (unitSquareConfig 0) (unitSquareConfig 2) (q 0) (q 2)).mp
    (by rw [hglob q heq 0 2])
  simp [hq0, hq2, unitSquareConfig_zero, unitSquareConfig_two] at h02

/-- On the planar unit square in $\mathbb{R}^2$, $(K_4 \setminus \{\{0, 2\}\}, p)$ is not
cross-space globally rigid in $\mathbb{R}^2$. -/
theorem not_isGloballyRigidIn_planarDiamondGraph_unitSquareConfig :
    ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) planarDiamondGraph unitSquareConfig :=
  fun h ↦ not_isGloballyRigid_planarDiamondGraph_unitSquareConfig h.isGloballyRigid

/-- Nontrivial positive and negative witnesses for `EuclideanGeometry.IsGloballyRigidIn` on
`Fin 4` in $\mathbb{R}^2$. -/
theorem exists_isGloballyRigidIn_and_not_planar :
    (∃ G : SimpleGraph (Fin 4),
      IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) G unitSquareConfig) ∧
    (∃ H : SimpleGraph (Fin 4),
      ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) H unitSquareConfig) :=
  ⟨⟨⊤, isGloballyRigidIn_top (EuclideanSpace ℝ (Fin 2)) unitSquareConfig⟩,
   ⟨planarDiamondGraph, not_isGloballyRigidIn_planarDiamondGraph_unitSquareConfig⟩⟩

/-- On the planar unit square in $\mathbb{R}^2$, the $4$-cycle framework $(C_4, p)$ is not locally
rigid: continuous rhombus shearing preserves all four perimeter bar lengths while altering the
diagonal distance $\|q_t(0) - q_t(2)\|$. -/
theorem not_isLocallyRigid_cycleGraph_four_unitSquareConfig :
    ¬ IsLocallyRigid (SimpleGraph.cycleGraph 4) unitSquareConfig := by
  intro hloc
  let q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ![!₂[0, 0], !₂[1, 0], !₂[1 + Real.sin t, Real.cos t], !₂[Real.sin t, Real.cos t]]
  have hq0 : ∀ t : ℝ, q t 0 = !₂[0, 0] := fun _ ↦ rfl
  have hq1 : ∀ t : ℝ, q t 1 = !₂[1, 0] := fun _ ↦ rfl
  have hq2 : ∀ t : ℝ, q t 2 = !₂[1 + Real.sin t, Real.cos t] := fun _ ↦ rfl
  have hq3 : ∀ t : ℝ, q t 3 = !₂[Real.sin t, Real.cos t] := fun _ ↦ rfl
  have hcont : Continuous q := continuous_pi fun i ↦ by
    fin_cases i <;> first | exact continuous_const |
      (refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_);
       fin_cases r
       · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using
           (by fun_prop : Continuous fun t : ℝ ↦ _)
       · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
           (by fun_prop : Continuous fun t : ℝ ↦ _))
  have hq_zero : q 0 = unitSquareConfig := by
    ext i r; fin_cases i <;> fin_cases r <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hq0, hq1, hq2, hq3,
        unitSquareConfig_zero, unitSquareConfig_one, unitSquareConfig_two, unitSquareConfig_three]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hq_zero ▸ hcont.continuousAt.tendsto : Filter.Tendsto q (𝓝 0) _).eventually hloc)
  let t₀ : ℝ := min (δ / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) zero_lt_one
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hsc : Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq t₀
  have heq_t : AreFrameworkEquivalent (SimpleGraph.cycleGraph 4) unitSquareConfig (q t₀) := by
    rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
    have he01 : ‖unitSquareConfig 0 - unitSquareConfig 1‖ ^ 2 = ‖q t₀ 0 - q t₀ 1‖ ^ 2 := by
      rw [planar_norm_sub_sq_eq]; simp [hq0, hq1, unitSquareConfig_zero, unitSquareConfig_one]
    have he12 : ‖unitSquareConfig 1 - unitSquareConfig 2‖ ^ 2 = ‖q t₀ 1 - q t₀ 2‖ ^ 2 := by
      rw [planar_norm_sub_sq_eq]; simp only [hq1, hq2, unitSquareConfig_one, unitSquareConfig_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hsc
    have he23 : ‖unitSquareConfig 2 - unitSquareConfig 3‖ ^ 2 = ‖q t₀ 2 - q t₀ 3‖ ^ 2 := by
      rw [planar_norm_sub_sq_eq]; simp [hq2, hq3, unitSquareConfig_two, unitSquareConfig_three]
    have he30 : ‖unitSquareConfig 3 - unitSquareConfig 0‖ ^ 2 = ‖q t₀ 3 - q t₀ 0‖ ^ 2 := by
      rw [planar_norm_sub_sq_eq]; simp only [hq0, hq3, unitSquareConfig_zero,
        unitSquareConfig_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hsc
    intro i j hij; rw [SimpleGraph.cycleGraph_adj'] at hij
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    all_goals first
      | (exfalso; revert hij; decide)
      | exact he01 | exact he12 | exact he23 | exact he30
      | (rw [norm_sub_rev (unitSquareConfig _), norm_sub_rev (q t₀ _)];
          first | exact he01 | exact he12 | exact he23 | exact he30)
  have h02 := (planar_norm_sub_sq_eq (unitSquareConfig 0) (unitSquareConfig 2)
    (q t₀ 0) (q t₀ 2)).mp (by rw [hδ ht₀_dist heq_t 0 2])
  simp only [hq0, hq2, unitSquareConfig_zero, unitSquareConfig_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h02
  linarith [Real.sin_pos_of_pos_of_lt_pi ht₀_pos
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))]

/-- Combined non-vacuity and separation witness on $4$-vertex planar configurations in
$\mathbb{R}^2$: there exist an affinely spanning configuration $p$ and simple graphs on `Fin 4`
witnessing global rigidity ($K_4$), infinitesimal and local rigidity without global rigidity
($K_4 \setminus \{\{0, 2\}\}$), and failure of local rigidity ($C_4$). -/
theorem exists_isLocallyRigid_and_not_isGloballyRigid_planar :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2), affineSpan ℝ (Set.range p) = ⊤ ∧
      IsGloballyRigid (⊤ : SimpleGraph (Fin 4)) p ∧
      (∃ G : SimpleGraph (Fin 4),
        IsInfinitesimallyRigid G p ∧ IsLocallyRigid G p ∧ ¬ IsGloballyRigid G p) ∧
      (∃ H : SimpleGraph (Fin 4), ¬ IsLocallyRigid H p) :=
  ⟨unitSquareConfig, affineSpan_range_unitSquareConfig, isGloballyRigid_top unitSquareConfig,
    ⟨planarDiamondGraph, isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig,
      isLocallyRigid_planarDiamondGraph_unitSquareConfig,
      not_isGloballyRigid_planarDiamondGraph_unitSquareConfig⟩,
    ⟨SimpleGraph.cycleGraph 4, not_isLocallyRigid_cycleGraph_four_unitSquareConfig⟩⟩
end PlanarWitnesses

end EuclideanGeometry
