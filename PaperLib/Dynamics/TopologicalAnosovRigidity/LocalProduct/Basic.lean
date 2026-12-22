module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Pointwise and Uniform Local Product Structure: Definitions and Uniformization

This module develops pointwise and uniform local product structure for homeomorphisms of metric
spaces, the local-product regular and singular loci, the Euclidean linear hyperbolic model,
unconditional two-sided expansivity from uniform local product charts, compact chart uniformization,
and Bowen–Walters promotions to canonical coordinates, two-sided shadowing, and the topological
Anosov property.

## Main declarations

- `Dynamics.HasLocalProductAt`, `Dynamics.localProductLocus`, `Dynamics.localProductIndexLocus`,
  `Dynamics.localProductRegularLocus`, `Dynamics.localProductSingularSet`: pointwise local product
  structure of split `(r, u)` and the index, regular, and singular loci in dimension `n`.
- `Dynamics.HasUniformLocalProductSplit`, `Dynamics.HasUniformLocalProductIndex`,
  `Dynamics.HasUniformLocalProduct`, `Dynamics.linearHyperbolicModel`: uniform local product
  predicates and the Euclidean linear hyperbolic model `(a, b) ↦ ((1 / 2) • a, 2 • b)`.
- `Dynamics.isTwoSidedExpansiveWith_of_forall_isLocalProductChart`,
  `Dynamics.HasUniformLocalProductSplit.isTwoSidedExpansive`,
  `Dynamics.IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_of_charts`,
  `Dynamics.IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_iff_exists_charts`,
  `Dynamics.IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_tfae`,
  `Dynamics.IsTwoSidedExpansive.hasUniformLocalProductSplit_iff_localProductLocus_eq_univ`:
  unconditional two-sided expansivity and compact equivalences for uniform local product structure.
- `Dynamics.HasUniformLocalProductSplit.hasCanonicalCoordinates`,
  `Dynamics.HasUniformLocalProductSplit.hasTwoSidedShadowing`,
  `Dynamics.HasUniformLocalProductSplit.isTopologicalAnosov`,
  `Dynamics.HasUniformLocalProductIndex.hasUniformLocalProduct`,
  `Dynamics.HasUniformLocalProduct.isTopologicalAnosov`: promotions from uniform local product
  structure to canonical coordinates, two-sided shadowing, and topological Anosov homeomorphisms.
-/

@[expose] public section

namespace Dynamics

/-! ### Pointwise and uniform local product structure definitions -/

section Defs
variable {X : Type*} [PseudoMetricSpace X]

/-- A homeomorphism `f : X ≃ₜ X` has pointwise local product structure of split `(r, u)` at `x : X`
if `x` admits an open neighborhood `U` and a homeomorphism
`φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)` mapping `x` to `(0, 0)` whose
horizontal and vertical slices map into global stable and unstable leaves and, locally around every
`q ∈ U`, into arbitrarily small local stable and unstable plaques. -/
def HasLocalProductAt (r u : ℕ) (f : X ≃ₜ X) (x : X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U)
    (φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)),
    φ ⟨x, hx⟩ = (0, 0) ∧
    (∀ z w : ↥U,
      ((φ w).2 = (φ z).2 → (w : X) ∈ stableSet f z) ∧
        ((φ w).1 = (φ z).1 → (w : X) ∈ unstableSet f z)) ∧
    ∀ q ∈ U, ∀ η > 0, ∃ δ > 0, ∀ z : ↥U, (z : X) ∈ Metric.ball q δ →
      ∀ w : ↥U, (w : X) ∈ Metric.ball q δ →
        ((φ w).2 = (φ z).2 → (w : X) ∈ localStableSet f η z) ∧
          ((φ w).1 = (φ z).1 → (w : X) ∈ localUnstableSet f η z)

/-- Definitional unfolding of `Dynamics.HasLocalProductAt`. -/
lemma hasLocalProductAt_def (r u : ℕ) (f : X ≃ₜ X) (x : X) :
    HasLocalProductAt r u f x =
      ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U)
        (φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)),
        φ ⟨x, hx⟩ = (0, 0) ∧
        (∀ z w : ↥U,
          ((φ w).2 = (φ z).2 → (w : X) ∈ stableSet f z) ∧
            ((φ w).1 = (φ z).1 → (w : X) ∈ unstableSet f z)) ∧
        ∀ q ∈ U, ∀ η > 0, ∃ δ > 0, ∀ z : ↥U, (z : X) ∈ Metric.ball q δ →
          ∀ w : ↥U, (w : X) ∈ Metric.ball q δ →
            ((φ w).2 = (φ z).2 → (w : X) ∈ localStableSet f η z) ∧
              ((φ w).1 = (φ z).1 → (w : X) ∈ localUnstableSet f η z) := rfl

/-- Characterization of `Dynamics.HasLocalProductAt` by a centered Euclidean neighborhood chart
whose slices map into global leaves and arbitrarily small local plaques. -/
@[simp, grind =] lemma hasLocalProductAt_iff {r u : ℕ} {f : X ≃ₜ X} {x : X} :
    HasLocalProductAt r u f x ↔
      ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U)
        (φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)),
        φ ⟨x, hx⟩ = (0, 0) ∧
        (∀ z w : ↥U,
          ((φ w).2 = (φ z).2 → (w : X) ∈ stableSet f z) ∧
            ((φ w).1 = (φ z).1 → (w : X) ∈ unstableSet f z)) ∧
        ∀ q ∈ U, ∀ η > 0, ∃ δ > 0, ∀ z : ↥U, (z : X) ∈ Metric.ball q δ →
          ∀ w : ↥U, (w : X) ∈ Metric.ball q δ →
            ((φ w).2 = (φ z).2 → (w : X) ∈ localStableSet f η z) ∧
              ((φ w).1 = (φ z).1 → (w : X) ∈ localUnstableSet f η z) := Iff.rfl

/-- Pointwise local product structure of split `(r, u)` for `f` becomes pointwise local product
structure of split `(u, r)` for `f.symm`. -/
theorem HasLocalProductAt.symm {r u : ℕ} {f : X ≃ₜ X} {x : X} (h : HasLocalProductAt r u f x) :
    HasLocalProductAt u r f.symm x := by
  obtain ⟨U, hU, hx, φ, hφ0, hglob, hloc⟩ := h
  refine ⟨U, hU, hx, φ.trans (Homeomorph.prodComm _ _), by simp [hφ0], fun z w ↦ ?_,
    fun q hq η hη ↦ ?_⟩
  · exact ⟨fun h2 ↦ unstableSet_eq_stableSet_symm f z ▸ (hglob z w).2 h2,
      fun h1 ↦ by rw [unstableSet_eq_stableSet_symm, Homeomorph.symm_symm]; exact (hglob z w).1 h1⟩
  · obtain ⟨δ, hδ, hδ_loc⟩ := hloc q hq η hη
    refine ⟨δ, hδ, fun z hz w hw ↦
      ⟨fun h2 ↦ localUnstableSet_eq_localStableSet_symm f η z ▸ (hδ_loc z hz w hw).2 h2,
        fun h1 ↦ ?_⟩⟩
    rw [localUnstableSet_eq_localStableSet_symm, Homeomorph.symm_symm]
    exact (hδ_loc z hz w hw).1 h1

/-- Inversion symmetry of `Dynamics.HasLocalProductAt`. -/
theorem hasLocalProductAt_symm_iff {r u : ℕ} {f : X ≃ₜ X} {x : X} :
    HasLocalProductAt u r f.symm x ↔ HasLocalProductAt r u f x :=
  ⟨fun h ↦ h.symm, HasLocalProductAt.symm⟩

/-- The locus $\mathrm{LPS}_{r, u}(f)$ of points at which `f` has pointwise local product structure
of split `(r, u)`. -/
def localProductLocus (r u : ℕ) (f : X ≃ₜ X) : Set X := {x | HasLocalProductAt r u f x}

/-- Definitional unfolding of `Dynamics.localProductLocus`. -/
lemma localProductLocus_def (r u : ℕ) (f : X ≃ₜ X) :
    localProductLocus r u f = {x | HasLocalProductAt r u f x} := rfl

/-- Membership characterization for `Dynamics.localProductLocus`. -/
@[simp, grind =] lemma mem_localProductLocus_iff {r u : ℕ} {f : X ≃ₜ X} {x : X} :
    x ∈ localProductLocus r u f ↔ HasLocalProductAt r u f x := Iff.rfl

/-- Passing to `f.symm` swaps the split `(r, u)` of `Dynamics.localProductLocus`. -/
theorem localProductLocus_symm (r u : ℕ) (f : X ≃ₜ X) :
    localProductLocus u r f.symm = localProductLocus r u f :=
  Set.ext fun _ ↦ hasLocalProductAt_symm_iff

/-- The index-`r` local-product locus $\mathrm{LPS}_n^{(r)}(f)$ in dimension `n`. -/
def localProductIndexLocus (n r : ℕ) (f : X ≃ₜ X) : Set X :=
  {x | r ≤ n ∧ HasLocalProductAt r (n - r) f x}

/-- Definitional unfolding of `Dynamics.localProductIndexLocus`. -/
lemma localProductIndexLocus_def (n r : ℕ) (f : X ≃ₜ X) :
    localProductIndexLocus n r f = {x | r ≤ n ∧ HasLocalProductAt r (n - r) f x} := rfl

/-- Membership characterization for `Dynamics.localProductIndexLocus`. -/
@[simp, grind =] lemma mem_localProductIndexLocus_iff {n r : ℕ} {f : X ≃ₜ X} {x : X} :
    x ∈ localProductIndexLocus n r f ↔ r ≤ n ∧ HasLocalProductAt r (n - r) f x := Iff.rfl

/-- The `n`-dimensional local-product regular locus $\mathrm{LPS}_n(f) = \bigcup_{r \le n}
\mathrm{LPS}_n^{(r)}(f)$. -/
def localProductRegularLocus (n : ℕ) (f : X ≃ₜ X) : Set X :=
  ⋃ r ≤ n, localProductIndexLocus n r f

/-- Definitional unfolding of `Dynamics.localProductRegularLocus`. -/
lemma localProductRegularLocus_def (n : ℕ) (f : X ≃ₜ X) :
    localProductRegularLocus n f = ⋃ r ≤ n, localProductIndexLocus n r f := rfl

/-- Membership characterization for `Dynamics.localProductRegularLocus`. -/
@[simp, grind =] lemma mem_localProductRegularLocus_iff {n : ℕ} {f : X ≃ₜ X} {x : X} :
    x ∈ localProductRegularLocus n f ↔ ∃ r ≤ n, HasLocalProductAt r (n - r) f x := by
  simp only [localProductRegularLocus_def, Set.mem_iUnion, mem_localProductIndexLocus_iff,
    exists_prop]
  exact ⟨fun ⟨r, hr, _, hx⟩ ↦ ⟨r, hr, hx⟩, fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, hr, hx⟩⟩

/-- Passing to `f.symm` preserves the `n`-dimensional local-product regular locus. -/
theorem localProductRegularLocus_symm (n : ℕ) (f : X ≃ₜ X) :
    localProductRegularLocus n f.symm = localProductRegularLocus n f := by
  ext x; simp only [mem_localProductRegularLocus_iff]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ⟨n - r, Nat.sub_le n r, ?_⟩,
    fun ⟨r, hr, hx⟩ ↦ ⟨n - r, Nat.sub_le n r, ?_⟩⟩
  · rw [Nat.sub_sub_self hr]; exact hx.symm
  · rw [Nat.sub_sub_self hr]; exact hx.symm

/-- The `n`-dimensional local-product singular set $\mathrm{Sing}_n(f) = X \setminus
\mathrm{LPS}_n(f)$. -/
def localProductSingularSet (n : ℕ) (f : X ≃ₜ X) : Set X := (localProductRegularLocus n f)ᶜ

/-- Definitional unfolding of `Dynamics.localProductSingularSet`. -/
lemma localProductSingularSet_def (n : ℕ) (f : X ≃ₜ X) :
    localProductSingularSet n f = (localProductRegularLocus n f)ᶜ := rfl

/-- Membership characterization for `Dynamics.localProductSingularSet`. -/
@[simp, grind =] lemma mem_localProductSingularSet_iff {n : ℕ} {f : X ≃ₜ X} {x : X} :
    x ∈ localProductSingularSet n f ↔ x ∉ localProductRegularLocus n f := Iff.rfl

/-- The singular set $\mathrm{Sing}_n(f)$ is empty if and only if $\mathrm{LPS}_n(f) = X$. -/
theorem localProductSingularSet_eq_empty_iff {n : ℕ} {f : X ≃ₜ X} :
    localProductSingularSet n f = ∅ ↔ localProductRegularLocus n f = Set.univ :=
  Set.compl_empty_iff

/-- Passing to `f.symm` preserves the `n`-dimensional local-product singular set. -/
theorem localProductSingularSet_symm (n : ℕ) (f : X ≃ₜ X) :
    localProductSingularSet n f.symm = localProductSingularSet n f := by
  rw [localProductSingularSet_def, localProductSingularSet_def, localProductRegularLocus_symm]

/-- A homeomorphism `f : X ≃ₜ X` has uniform local product structure of split `(r, u)` if
$\mathrm{LPS}_{r, u}(f) = X$ and there exist uniform scales `ε > 0` and `r₀ > 0` such that every
`x : X` admits a centered local product chart of split `(r, u)` at scale `ε` covering
`Metric.ball x r₀`. -/
def HasUniformLocalProductSplit (r u : ℕ) (f : X ≃ₜ X) : Prop :=
  localProductLocus r u f = Set.univ ∧
    ∃ ε > 0, ∃ r₀ > 0, ∀ x : X,
      ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
        IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h

/-- Definitional unfolding of `Dynamics.HasUniformLocalProductSplit`. -/
lemma hasUniformLocalProductSplit_def (r u : ℕ) (f : X ≃ₜ X) :
    HasUniformLocalProductSplit r u f =
      (localProductLocus r u f = Set.univ ∧
        ∃ ε > 0, ∃ r₀ > 0, ∀ x : X,
          ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
            IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) := rfl

/-- Characterization of `Dynamics.HasUniformLocalProductSplit` by full pointwise local-product
locus and uniform centered local product charts. -/
@[simp, grind =] lemma hasUniformLocalProductSplit_iff {r u : ℕ} {f : X ≃ₜ X} :
    HasUniformLocalProductSplit r u f ↔
      localProductLocus r u f = Set.univ ∧
        ∃ ε > 0, ∃ r₀ > 0, ∀ x : X,
          ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
            IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h :=
  Iff.rfl

/-- Uniform local product structure of split `(r, u)` for `f` becomes uniform local product
structure of split `(u, r)` for `f.symm`. -/
theorem HasUniformLocalProductSplit.symm {r u : ℕ} {f : X ≃ₜ X}
    (hf : HasUniformLocalProductSplit r u f) : HasUniformLocalProductSplit u r f.symm := by
  obtain ⟨hlps, ε, hε, r₀, hr₀, hcharts⟩ := hf
  refine ⟨by rw [localProductLocus_symm, hlps], ε, hε, r₀, hr₀, fun x ↦ ?_⟩
  obtain ⟨h, hh, hh0, hball⟩ := hcharts x
  refine ⟨h ∘ Prod.swap, hh.symm, by simpa using hh0, ?_⟩
  rwa [Prod.swap_bijective.surjective.range_comp h]

/-- Inversion symmetry of `Dynamics.HasUniformLocalProductSplit`. -/
theorem hasUniformLocalProductSplit_symm_iff {r u : ℕ} {f : X ≃ₜ X} :
    HasUniformLocalProductSplit u r f.symm ↔ HasUniformLocalProductSplit r u f :=
  ⟨fun h ↦ h.symm, HasUniformLocalProductSplit.symm⟩

/-- A homeomorphism `f : X ≃ₜ X` has uniform local product structure of index `r` in dimension `n`
if `r ≤ n` and `f` has uniform local product structure of split `(r, n - r)`. -/
def HasUniformLocalProductIndex (n r : ℕ) (f : X ≃ₜ X) : Prop :=
  r ≤ n ∧ HasUniformLocalProductSplit r (n - r) f

/-- Definitional unfolding of `Dynamics.HasUniformLocalProductIndex`. -/
lemma hasUniformLocalProductIndex_def (n r : ℕ) (f : X ≃ₜ X) :
    HasUniformLocalProductIndex n r f = (r ≤ n ∧ HasUniformLocalProductSplit r (n - r) f) := rfl

/-- Characterization of `Dynamics.HasUniformLocalProductIndex` by `r ≤ n` and uniform local product
structure of split `(r, n - r)`. -/
@[simp, grind =] lemma hasUniformLocalProductIndex_iff {n r : ℕ} {f : X ≃ₜ X} :
    HasUniformLocalProductIndex n r f ↔ r ≤ n ∧ HasUniformLocalProductSplit r (n - r) f := Iff.rfl

/-- Uniform local product structure of index `r` in dimension `n` for `f` yields uniform local
product structure of index `n - r` in dimension `n` for `f.symm`. -/
theorem HasUniformLocalProductIndex.symm {n r : ℕ} {f : X ≃ₜ X}
    (hf : HasUniformLocalProductIndex n r f) : HasUniformLocalProductIndex n (n - r) f.symm := by
  refine ⟨Nat.sub_le n r, ?_⟩; rw [Nat.sub_sub_self hf.1]; exact hf.2.symm

/-- A homeomorphism `f : X ≃ₜ X` has `n`-dimensional uniform local product structure if
$\mathrm{LPS}_n(f) = X$, `f` is two-sided expansive, and `f` has canonical coordinates. -/
def HasUniformLocalProduct (n : ℕ) (f : X ≃ₜ X) : Prop :=
  localProductRegularLocus n f = Set.univ ∧ IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f

/-- Definitional unfolding of `Dynamics.HasUniformLocalProduct`. -/
lemma hasUniformLocalProduct_def (n : ℕ) (f : X ≃ₜ X) :
    HasUniformLocalProduct n f =
      (localProductRegularLocus n f = Set.univ ∧
        IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f) := rfl

/-- Characterization of `Dynamics.HasUniformLocalProduct` by full `n`-dimensional regular locus,
two-sided expansivity, and canonical coordinates. -/
@[simp, grind =] lemma hasUniformLocalProduct_iff {n : ℕ} {f : X ≃ₜ X} :
    HasUniformLocalProduct n f ↔
      localProductRegularLocus n f = Set.univ ∧
        IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f := Iff.rfl

/-- `n`-dimensional uniform local product structure is invariant under passing to `f.symm`. -/
theorem HasUniformLocalProduct.symm {n : ℕ} {f : X ≃ₜ X} (hf : HasUniformLocalProduct n f) :
    HasUniformLocalProduct n f.symm :=
  ⟨by rw [localProductRegularLocus_symm, hf.1],
    isTwoSidedExpansive_symm_iff.mpr hf.2.1, hf.2.2.symm⟩

/-- Inversion symmetry of `Dynamics.HasUniformLocalProduct`. -/
theorem hasUniformLocalProduct_symm_iff {n : ℕ} {f : X ≃ₜ X} :
    HasUniformLocalProduct n f.symm ↔ HasUniformLocalProduct n f :=
  ⟨fun h ↦ h.symm, HasUniformLocalProduct.symm⟩

/-- The Euclidean linear hyperbolic model homeomorphism
`L_{r, u}(a, b) = ((1 / 2) • a, 2 • b)` on
`EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)`. -/
noncomputable def linearHyperbolicModel (r u : ℕ) :
    (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) ≃ₜ
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) where
  toFun p := ((1 / 2 : ℝ) • p.1, (2 : ℝ) • p.2)
  invFun p := ((2 : ℝ) • p.1, (1 / 2 : ℝ) • p.2)
  left_inv p := by ext <;> simp [smul_smul]
  right_inv p := by ext <;> simp [smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional unfolding of `Dynamics.linearHyperbolicModel`. -/
lemma linearHyperbolicModel_def (r u : ℕ) :
    linearHyperbolicModel r u =
      { toFun := fun p ↦ ((1 / 2 : ℝ) • p.1, (2 : ℝ) • p.2)
        invFun := fun p ↦ ((2 : ℝ) • p.1, (1 / 2 : ℝ) • p.2)
        left_inv := fun p ↦ by ext <;> simp [smul_smul]
        right_inv := fun p ↦ by ext <;> simp [smul_smul]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } := rfl

/-- Evaluation of `Dynamics.linearHyperbolicModel` on a pair of Euclidean vectors. -/
@[simp, grind =] lemma linearHyperbolicModel_apply (r u : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    linearHyperbolicModel r u p = ((1 / 2 : ℝ) • p.1, (2 : ℝ) • p.2) := rfl

/-- Evaluation of the inverse of `Dynamics.linearHyperbolicModel` on a pair of Euclidean
vectors. -/
@[simp, grind =] lemma linearHyperbolicModel_symm_apply (r u : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    (linearHyperbolicModel r u).symm p = ((2 : ℝ) • p.1, (1 / 2 : ℝ) • p.2) := rfl
end Defs

/-! ### Unconditional expansivity, compact chart uniformization, and Bowen–Walters promotions -/

section UniformLocalProductTheorems

/-- Centered local product charts of split `(r, u)` at scale `ε > 0` covering open balls of uniform
radius `r₀ > 0` force two-sided expansivity with constant `min ε (r₀ / 2) > 0` on any metric
space. -/
theorem isTwoSidedExpansiveWith_of_forall_isLocalProductChart {X : Type*} [MetricSpace X]
    {r u : ℕ} {f : X ≃ₜ X} {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcharts : ∀ x : X, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
      IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) :
    IsTwoSidedExpansiveWith (min ε (r₀ / 2)) f := by
  rw [isTwoSidedExpansiveWith_iff]
  refine ⟨lt_min hε (half_pos hr₀), fun x y hxy ↦ ?_⟩
  obtain ⟨h, hh, hh0, hball⟩ := hcharts x
  rw [isLocalProductChart_iff] at hh
  obtain ⟨hopen, hslices⟩ := hh
  have hy_ball : y ∈ Metric.ball x r₀ := by
    rw [Metric.mem_ball, dist_comm]
    have h0 := hxy 0
    simp only [zpow_zero, Homeomorph.one_apply] at h0
    linarith [min_le_right ε (r₀ / 2)]
  obtain ⟨⟨a, b⟩, hab⟩ := hball hy_ball
  have hy_s : y ∈ localStableSet f ε (h (0, 0)) ∩ Set.range h :=
    ⟨hh0.symm ▸ mem_localStableSet_iff.mpr fun n ↦ (hxy (n : ℤ)).trans (min_le_left ε (r₀ / 2)),
      ⟨(a, b), hab⟩⟩
  have hy_u : y ∈ localUnstableSet f ε (h (0, 0)) ∩ Set.range h :=
    ⟨hh0.symm ▸ mem_localUnstableSet_iff.mpr fun n ↦
      (hxy (-(n : ℤ))).trans (min_le_left ε (r₀ / 2)), ⟨(a, b), hab⟩⟩
  rw [← (hslices 0 0).1] at hy_s
  rw [← (hslices 0 0).2] at hy_u
  obtain ⟨⟨a', b'⟩, ⟨-, hb'⟩, ha'eq⟩ := hy_s
  obtain ⟨⟨a'', b''⟩, ⟨ha'', -⟩, ha''eq⟩ := hy_u
  simp only [Set.mem_singleton_iff] at hb' ha''
  have h1 : (a, b) = (a', 0) := hopen.injective (hab.trans (hb' ▸ ha'eq.symm))
  have h2 : (a, b) = (0, b'') := hopen.injective (hab.trans (ha'' ▸ ha''eq.symm))
  rw [← hab, (Prod.mk.inj h2).1, (Prod.mk.inj h1).2, hh0]

/-- Every homeomorphism with uniform local product structure of split `(r, u)` on a metric space is
two-sided expansive. -/
theorem HasUniformLocalProductSplit.isTwoSidedExpansive {X : Type*} [MetricSpace X]
    {r u : ℕ} {f : X ≃ₜ X} (hf : HasUniformLocalProductSplit r u f) : IsTwoSidedExpansive f := by
  obtain ⟨-, ε, hε, r₀, hr₀, hcharts⟩ := hf
  exact ⟨min ε (r₀ / 2), isTwoSidedExpansiveWith_of_forall_isLocalProductChart hε hr₀ hcharts⟩

private lemma exists_plaque_shrink_radius {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    {c ε η : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith c f) (hε : ε ≤ c) (hη : 0 < η) :
    ∃ δ > 0, ∀ z w : M, dist z w < δ →
      (w ∈ localStableSet f ε z → w ∈ localStableSet f η z) ∧
        (w ∈ localUnstableSet f ε z → w ∈ localUnstableSet f η z) := by
  obtain ⟨N, hN⟩ := hf.exists_uniform_plaque_contraction hε hη
  have hV : {q : M × M | dist q.1 q.2 ≤ η} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨η, hη, fun {_ _} h ↦ h.le⟩
  let K_fin : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hW : (⋂ k ∈ K_fin, Prod.map ⇑(f ^ k) ⇑(f ^ k) ⁻¹' {q : M × M | dist q.1 q.2 ≤ η}) ∈
      uniformity M := (Filter.biInter_finset_mem K_fin).mpr fun k _ ↦
    (CompactSpace.uniformContinuous_of_continuous (f ^ k).continuous) hV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp hW
  have hδ : ∀ z w : M, dist z w < δ → ∀ k : ℤ, |k| ≤ (N : ℤ) →
      dist ((f ^ k) z) ((f ^ k) w) ≤ η := fun z w hzw k hk ↦ by
    have hmem := hδ_sub hzw
    simp only [Set.mem_iInter, Finset.mem_Icc, K_fin, Set.mem_preimage, Prod.map_apply,
      Set.mem_ofPred_eq] at hmem
    exact hmem k (abs_le.mp hk)
  refine ⟨δ, hδ_pos, fun z w hzw ↦ ⟨fun hws ↦ mem_localStableSet_iff.mpr fun n ↦ ?_,
    fun hwu ↦ mem_localUnstableSet_iff.mpr fun n ↦ ?_⟩⟩
  · by_cases hn : n ≤ N
    · exact hδ z w hzw (n : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; omega)
    · exact dist_comm ((f ^ (n : ℤ)) w) _ ▸ ((hN n (by omega) z).1 w hws).le
  · by_cases hn : n ≤ N
    · exact hδ z w hzw (-(n : ℤ)) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]; omega)
    · exact dist_comm ((f ^ (-(n : ℤ))) w) _ ▸ ((hN n (by omega) z).2 w hwu).le

private lemma hasLocalProductAt_of_isLocalProductChart {M : Type*} [PseudoMetricSpace M]
    [CompactSpace M] {r u : ℕ} {c ε : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith c f)
    (hε : ε ≤ c) {x : M} {h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M}
    (hh : IsLocalProductChart r u f ε h) (hh0 : h (0, 0) = x) :
    HasLocalProductAt r u f x := by
  rw [isLocalProductChart_iff] at hh
  obtain ⟨hopen, hslices⟩ := hh
  let φ : Set.range h ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) :=
    hopen.isEmbedding.toHomeomorph.symm
  have hφ_apply : ∀ p, φ ⟨h p, ⟨p, rfl⟩⟩ = p := hopen.isEmbedding.toHomeomorph.symm_apply_apply
  have hslice_mem : ∀ z w : Set.range h,
      ((φ w).2 = (φ z).2 → (w : M) ∈ localStableSet f ε z) ∧
        ((φ w).1 = (φ z).1 → (w : M) ∈ localUnstableSet f ε z) := by
    rintro ⟨_, ⟨⟨az, bz⟩, rfl⟩⟩ ⟨_, ⟨⟨aw, bw⟩, rfl⟩⟩
    rw [hφ_apply (az, bz), hφ_apply (aw, bw)]
    refine ⟨fun h2 ↦ ?_, fun h1 ↦ ?_⟩
    · have hm : h (aw, bw) ∈ h '' (Set.univ ×ˢ {bz}) := ⟨(aw, bw), ⟨Set.mem_univ _, h2⟩, rfl⟩
      rw [(hslices az bz).1] at hm; exact hm.1
    · have hm : h (aw, bw) ∈ h '' ({az} ×ˢ Set.univ) := ⟨(aw, bw), ⟨h1, Set.mem_univ _⟩, rfl⟩
      rw [(hslices az bz).2] at hm; exact hm.1
  rw [hasLocalProductAt_iff]
  refine ⟨Set.range h, hopen.isOpen_range, ⟨(0, 0), hh0⟩, φ, ?_, fun z w ↦ ?_, fun q _ η hη ↦ ?_⟩
  · rw [show (⟨x, ⟨(0, 0), hh0⟩⟩ : Set.range h) = ⟨h (0, 0), ⟨(0, 0), rfl⟩⟩ from
      Subtype.ext hh0.symm, hφ_apply]
  · exact ⟨fun h2 ↦ hf.localStableSet_subset_stableSet hε z ((hslice_mem z w).1 h2),
      fun h1 ↦ hf.localUnstableSet_subset_unstableSet hε z ((hslice_mem z w).2 h1)⟩
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_plaque_shrink_radius hf hε hη
    refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun z hz w hw ↦ ?_⟩
    have hzw : dist (z : M) (w : M) < δ₀ := by
      rw [Metric.mem_ball] at hz hw; linarith [dist_triangle_right (z : M) (w : M) q]
    exact ⟨fun h2 ↦ (hδ₀ z w hzw).1 ((hslice_mem z w).1 h2),
      fun h1 ↦ (hδ₀ z w hzw).2 ((hslice_mem z w).2 h1)⟩

/-- On a compact space, if `f` is two-sided expansive with constant `c` and admits centered local
product charts of split `(r, u)` at scale `ε ∈ (0, c]` covering balls of uniform radius `r₀ > 0`,
then `f` has uniform local product structure of split `(r, u)`. -/
theorem IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_of_charts {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] {r u : ℕ} {c ε r₀ : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) (hε_pos : 0 < ε) (hε_le : ε ≤ c) (hr₀ : 0 < r₀)
    (hcharts : ∀ x : M, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
      IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h) :
    HasUniformLocalProductSplit r u f :=
  ⟨Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨_, hh, hh0, _⟩ := hcharts x; hasLocalProductAt_of_isLocalProductChart hf hε_le hh hh0,
    ε, hε_pos, r₀, hr₀, hcharts⟩

/-- Around a point `p` with pointwise local product structure of split `(r, u)` for a
two-sided `c`-expansive homeomorphism `f`, every scale `ε > 0` with `2 * ε ≤ c` admits a
coordinate box of radius `ρ > 0` on which `ε`-local stable and unstable plaques coincide with
coordinate slices. -/
lemma exists_local_box_chart_at_point {M : Type*} [PseudoMetricSpace M] {r u : ℕ}
    {c ε : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith c f) (hε_pos : 0 < ε) (h2ε : 2 * ε ≤ c)
    {p : M} (hp : HasLocalProductAt r u f p) :
    ∃ (U : Set M) (_ : IsOpen U) (φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u))
      (ρ : ℝ), 0 < ρ ∧ (∃ hpU : p ∈ U, φ ⟨p, hpU⟩ = (0, 0)) ∧
        ∀ (z w : ↥U),
          (φ z).1 ∈ Metric.ball 0 ρ → (φ z).2 ∈ Metric.ball 0 ρ →
          (φ w).1 ∈ Metric.ball 0 ρ → (φ w).2 ∈ Metric.ball 0 ρ →
            (((w : M) ∈ localStableSet f ε z ↔ (φ w).2 = (φ z).2) ∧
              ((w : M) ∈ localUnstableSet f ε z ↔ (φ w).1 = (φ z).1)) := by
  obtain ⟨U, hU, hpU, φ, hφ0, -, hloc⟩ := hp
  obtain ⟨δ, hδ_pos, hδ⟩ := hloc p hpU ε hε_pos
  have hpre_open : IsOpen ((fun q ↦ (φ.symm q : M)) ⁻¹' Metric.ball p δ) :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp φ.symm.continuous)
  have h0_mem : ((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin u))) ∈
      (fun q ↦ (φ.symm q : M)) ⁻¹' Metric.ball p δ := by
    rw [Set.mem_preimage, Metric.mem_ball,
      show φ.symm (0, 0) = ⟨p, hpU⟩ from φ.injective (by rw [φ.apply_symm_apply, hφ0]), dist_self]
    exact hδ_pos
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) h0_mem
  have hbox_ball : ∀ q : ↥U, (φ q).1 ∈ Metric.ball 0 ρ → (φ q).2 ∈ Metric.ball 0 ρ →
      (q : M) ∈ Metric.ball p δ := fun q hq1 hq2 ↦ by
    have hpre := hρ_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq1 hq2)
    simpa only [Set.mem_preimage, φ.symm_apply_apply] using hpre
  refine ⟨U, hU, φ, ρ, hρ_pos, ⟨hpU, hφ0⟩, fun z w hz1 hz2 hw1 hw2 ↦ ?_⟩
  have hz_ball := hbox_ball z hz1 hz2
  have hw_ball := hbox_ball w hw1 hw2
  refine ⟨⟨fun hws ↦ ?_, (hδ z hz_ball w hw_ball).1⟩, ⟨fun hwu ↦ ?_, (hδ z hz_ball w hw_ball).2⟩⟩
  · let w' : ↥U := φ.symm ((φ w).1, (φ z).2)
    have hw'_φ : φ w' = ((φ w).1, (φ z).2) := φ.apply_symm_apply _
    have hw'_ball := hbox_ball w' (by rw [hw'_φ]; exact hw1) (by rw [hw'_φ]; exact hz2)
    have hw'_eq : (w' : M) = (w : M) :=
      hf.eq_of_mem_localStableSet_inter_localUnstableSet (x := (z : M)) (y := (w : M)) h2ε
        ⟨(hδ z hz_ball w' hw'_ball).1 (by rw [hw'_φ]),
          (hδ w hw_ball w' hw'_ball).2 (by rw [hw'_φ])⟩
        ⟨hws, mem_localUnstableSet_self hε_pos.le (w : M)⟩
    have h2 := congrArg Prod.snd hw'_φ
    rwa [Subtype.ext hw'_eq] at h2
  · let w' : ↥U := φ.symm ((φ z).1, (φ w).2)
    have hw'_φ : φ w' = ((φ z).1, (φ w).2) := φ.apply_symm_apply _
    have hw'_ball := hbox_ball w' (by rw [hw'_φ]; exact hz1) (by rw [hw'_φ]; exact hw2)
    have hw'_eq : (w' : M) = (w : M) :=
      hf.eq_of_mem_localStableSet_inter_localUnstableSet (x := (w : M)) (y := (z : M)) h2ε
        ⟨(hδ w hw_ball w' hw'_ball).1 (by rw [hw'_φ]),
          (hδ z hz_ball w' hw'_ball).2 (by rw [hw'_φ])⟩
        ⟨mem_localStableSet_self hε_pos.le (w : M), hwu⟩
    have h1 := congrArg Prod.fst hw'_φ
    rwa [Subtype.ext hw'_eq] at h1

/-- Inside a coordinate box of radius `ρ > 0` on which `ε`-local stable and unstable plaques
coincide with coordinate slices, every point in the half-radius subbox admits a centered local
product chart of split `(r, u)` at scale `ε` whose range is the product of `(ρ / 2)`-balls
around its coordinates. -/
lemma exists_centered_chart_in_box {M : Type*} [PseudoMetricSpace M] {r u : ℕ}
    {ε ρ : ℝ} {f : M ≃ₜ M} {U : Set M} (hU : IsOpen U)
    {φ : ↥U ≃ₜ EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)} (hρ : 0 < ρ)
    (hslice_iff : ∀ z w : ↥U,
      (φ z).1 ∈ Metric.ball 0 ρ → (φ z).2 ∈ Metric.ball 0 ρ →
      (φ w).1 ∈ Metric.ball 0 ρ → (φ w).2 ∈ Metric.ball 0 ρ →
        (((w : M) ∈ localStableSet f ε z ↔ (φ w).2 = (φ z).2) ∧
          ((w : M) ∈ localUnstableSet f ε z ↔ (φ w).1 = (φ z).1)))
    {x : ↥U} (hx1 : (φ x).1 ∈ Metric.ball 0 (ρ / 2)) (hx2 : (φ x).2 ∈ Metric.ball 0 (ρ / 2)) :
    ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
      IsLocalProductChart r u f ε h ∧ h (0, 0) = (x : M) ∧
        Subtype.val '' {z : ↥U | (φ z).1 ∈ Metric.ball (φ x).1 (ρ / 2) ∧
          (φ z).2 ∈ Metric.ball (φ x).2 (ρ / 2)} = Set.range h := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  let e₁ := OpenPartialHomeomorph.univBall (φ x).1 (ρ / 2)
  let e₂ := OpenPartialHomeomorph.univBall (φ x).2 (ρ / 2)
  have he₁_open := e₁.isOpenEmbedding (OpenPartialHomeomorph.univBall_source (φ x).1 (ρ / 2))
  have he₂_open := e₂.isOpenEmbedding (OpenPartialHomeomorph.univBall_source (φ x).2 (ρ / 2))
  have he₁_range : Set.range e₁ = Metric.ball (φ x).1 (ρ / 2) := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source (φ x).1 (ρ / 2),
      e₁.image_source_eq_target, OpenPartialHomeomorph.univBall_target (φ x).1 hρ2]
  have he₂_range : Set.range e₂ = Metric.ball (φ x).2 (ρ / 2) := by
    rw [← Set.image_univ, ← OpenPartialHomeomorph.univBall_source (φ x).2 (ρ / 2),
      e₂.image_source_eq_target, OpenPartialHomeomorph.univBall_target (φ x).2 hρ2]
  let ψ := Prod.map (⇑e₁) (⇑e₂)
  let h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M := fun p ↦ (φ.symm (ψ p) : M)
  have hψ_in_box : ∀ p, (ψ p).1 ∈ Metric.ball 0 ρ ∧ (ψ p).2 ∈ Metric.ball 0 ρ := fun p ↦ by
    have ha : e₁ p.1 ∈ Metric.ball (φ x).1 (ρ / 2) := he₁_range ▸ Set.mem_range_self p.1
    have hb : e₂ p.2 ∈ Metric.ball (φ x).2 (ρ / 2) := he₂_range ▸ Set.mem_range_self p.2
    rw [Metric.mem_ball] at ha hb hx1 hx2
    exact ⟨Metric.mem_ball.mpr (by dsimp [ψ]; linarith [dist_triangle (e₁ p.1) (φ x).1 0]),
      Metric.mem_ball.mpr (by dsimp [ψ]; linarith [dist_triangle (e₂ p.2) (φ x).2 0])⟩
  have hrange_eq : Subtype.val '' {z : ↥U | (φ z).1 ∈ Metric.ball (φ x).1 (ρ / 2) ∧
      (φ z).2 ∈ Metric.ball (φ x).2 (ρ / 2)} = Set.range h := by
    ext y; constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      obtain ⟨a, ha⟩ := he₁_range.symm ▸ hz1
      obtain ⟨b, hb⟩ := he₂_range.symm ▸ hz2
      exact ⟨(a, b), by dsimp [h, ψ]; rw [ha, hb, Prod.mk.eta, φ.symm_apply_apply]⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨φ.symm (ψ (a, b)), ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, φ.apply_symm_apply, ψ, Prod.map]
      exact ⟨he₁_range ▸ Set.mem_range_self a, he₂_range ▸ Set.mem_range_self b⟩
  have hslice_ψ : ∀ p q,
      (h q ∈ localStableSet f ε (h p) ↔ q.2 = p.2) ∧
        (h q ∈ localUnstableSet f ε (h p) ↔ q.1 = p.1) := fun p q ↦ by
    have hp := hψ_in_box p
    have hq := hψ_in_box q
    have hiff := hslice_iff (φ.symm (ψ p)) (φ.symm (ψ q))
      (by simpa using hp.1) (by simpa using hp.2) (by simpa using hq.1) (by simpa using hq.2)
    simp only [φ.apply_symm_apply, ψ, Prod.map, he₂_open.injective.eq_iff,
      he₁_open.injective.eq_iff] at hiff
    exact hiff
  refine ⟨h, isLocalProductChart_iff.mpr ⟨(hU.isOpenEmbedding_subtypeVal.comp
    φ.symm.isOpenEmbedding).comp (he₁_open.prodMap he₂_open), fun a b ↦ ⟨?_, ?_⟩⟩, ?_, hrange_eq⟩
  · ext y; constructor
    · rintro ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hb'
      exact ⟨(hslice_ψ (a, b) (a', b')).1.mpr hb', ⟨(a', b'), rfl⟩⟩
    · rintro ⟨hys, ⟨a', b'⟩, rfl⟩
      exact ⟨(a', b'), ⟨Set.mem_univ _, (hslice_ψ (a, b) (a', b')).1.mp hys⟩, rfl⟩
  · ext y; constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', -⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at ha'
      exact ⟨(hslice_ψ (a, b) (a', b')).2.mpr ha', ⟨(a', b'), rfl⟩⟩
    · rintro ⟨hyu, ⟨a', b'⟩, rfl⟩
      exact ⟨(a', b'), ⟨(hslice_ψ (a, b) (a', b')).2.mp hyu, Set.mem_univ _⟩, rfl⟩
  · dsimp only [h, ψ, Prod.map, e₁, e₂]
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero,
      Prod.mk.eta, φ.symm_apply_apply]

private lemma exists_uniform_charts_of_subset_localProductLocus {M : Type*} [PseudoMetricSpace M]
    {r u : ℕ} {c ε : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith c f)
    (hε_pos : 0 < ε) (h2ε : 2 * ε ≤ c) {K : Set M} (hK : IsCompact K)
    (hsub : K ⊆ localProductLocus r u f) :
    ∃ r₀ > 0, ∀ x ∈ K, ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
      IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h := by
  classical
  choose U hU φ ρ hρ_pos hp0 hslice using fun p : K ↦
    exists_local_box_chart_at_point hf hε_pos h2ε (hsub p.property)
  let V : K → Set M := fun p ↦ Subtype.val '' {z : ↥(U p) |
    ((φ p) z).1 ∈ Metric.ball 0 (ρ p / 4) ∧ ((φ p) z).2 ∈ Metric.ball 0 (ρ p / 4)}
  have hV_open : ∀ p : K, IsOpen (V p) := fun p ↦
    (hU p).isOpenMap_subtypeVal _
      ((Metric.isOpen_ball.preimage (continuous_fst.comp (φ p).continuous)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp (φ p).continuous)))
  have hK_cov : K ⊆ ⋃ p : K, V p := fun x hx ↦ by
    rw [Set.mem_iUnion]
    let p : K := ⟨x, hx⟩
    obtain ⟨hxU, hx0⟩ := hp0 p
    refine ⟨p, ⟨p.val, hxU⟩, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, hx0]
    exact ⟨Metric.mem_ball_self (by linarith [hρ_pos p]),
      Metric.mem_ball_self (by linarith [hρ_pos p])⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := lebesgue_number_lemma_of_metric hK hV_open hK_cov
  refine ⟨r₀, hr₀_pos, fun x hx ↦ ?_⟩
  obtain ⟨p, hball_Vp⟩ := hr₀ x hx
  obtain ⟨xSub, ⟨hx1_4, hx2_4⟩, hx_eq⟩ := hball_Vp (Metric.mem_ball_self hr₀_pos)
  have hx1_2 : ((φ p) xSub).1 ∈ Metric.ball 0 (ρ p / 2) := by
    rw [Metric.mem_ball] at hx1_4 ⊢; linarith [hρ_pos p]
  have hx2_2 : ((φ p) xSub).2 ∈ Metric.ball 0 (ρ p / 2) := by
    rw [Metric.mem_ball] at hx2_4 ⊢; linarith [hρ_pos p]
  obtain ⟨h, hh, hh0, hrange⟩ :=
    exists_centered_chart_in_box (hU p) (hρ_pos p) (hslice p) hx1_2 hx2_2
  refine ⟨h, hh, hh0.trans hx_eq, ?_⟩
  rw [← hrange]
  intro y hy
  obtain ⟨zSub, ⟨hz1_4, hz2_4⟩, rfl⟩ := hball_Vp hy
  rw [Metric.mem_ball] at hx1_4 hx2_4 hz1_4 hz2_4
  refine ⟨zSub, ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩, rfl⟩
  · linarith [dist_triangle_right ((φ p) zSub).1 ((φ p) xSub).1 0]
  · linarith [dist_triangle_right ((φ p) zSub).2 ((φ p) xSub).2 0]

/-- For a two-sided `c`-expansive homeomorphism `f`, every compact subset `K` of
`Dynamics.localProductLocus r u f` admits uniform canonical-coordinate intersections at every
positive scale `η > 0`. -/
lemma exists_canonicalCoordinates_on_subset_of_localProductLocus {M : Type*}
    [PseudoMetricSpace M] {r u : ℕ} {c : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith c f)
    {K : Set M} (hK : IsCompact K) (hsub : K ⊆ localProductLocus r u f) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      (localStableSet f η x ∩ localUnstableSet f η y).Nonempty := by
  let ε : ℝ := min η (c / 2)
  obtain ⟨r₀, hr₀_pos, hcharts⟩ := exists_uniform_charts_of_subset_localProductLocus hf
    (lt_min hη (half_pos hf.1)) (by linarith [min_le_right η (c / 2)]) hK hsub
  refine ⟨r₀, hr₀_pos, fun x hx y _ hxy ↦ ?_⟩
  obtain ⟨h, hh, hh0, hball⟩ := hcharts x hx
  rw [isLocalProductChart_iff] at hh
  obtain ⟨⟨ay, by_coord⟩, hy_eq⟩ := hball (by rwa [Metric.mem_ball, dist_comm])
  refine ⟨h (ay, 0), localStableSet_mono (min_le_left η (c / 2)) x ?_,
    localUnstableSet_mono (min_le_left η (c / 2)) y ?_⟩
  · have hmem : h (ay, 0) ∈ h '' (Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin u))}) :=
      ⟨(ay, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    rw [(hh.2 0 0).1, hh0] at hmem; exact hmem.1
  · have hmem : h (ay, 0) ∈ h '' ({ay} ×ˢ Set.univ) := ⟨(ay, 0), ⟨rfl, Set.mem_univ _⟩, rfl⟩
    rw [(hh.2 ay by_coord).2, hy_eq] at hmem; exact hmem.1

/-- On a compact space, for a two-sided `c`-expansive homeomorphism `f`, uniform local product
structure of split `(r, u)` is equivalent to the existence of centered local product charts at some
scale `ε ∈ (0, c / 2]` covering balls of uniform positive radius. -/
theorem IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_iff_exists_charts {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] {r u : ℕ} {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) :
    HasUniformLocalProductSplit r u f ↔
      ∃ ε ∈ Set.Ioc 0 (c / 2), ∃ r₀ > 0, ∀ x : M,
        ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
          IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h := by
  refine ⟨fun ⟨hlps, _, _, _, _, _⟩ ↦ ?_, fun ⟨ε, ⟨hε_pos, hε_le⟩, r₀, hr₀, hcharts⟩ ↦
    hf.hasUniformLocalProductSplit_of_charts hε_pos (by linarith [hf.1]) hr₀ hcharts⟩
  have hsub : (Set.univ : Set M) ⊆ localProductLocus r u f := by rw [hlps]
  obtain ⟨r₀, hr₀_pos, hcharts⟩ := exists_uniform_charts_of_subset_localProductLocus hf
    (half_pos hf.1) (by linarith) isCompact_univ hsub
  exact ⟨c / 2, ⟨half_pos hf.1, le_rfl⟩, r₀, hr₀_pos, fun x ↦ hcharts x (Set.mem_univ x)⟩

/-- Equivalent characterizations of `Dynamics.HasUniformLocalProductSplit` on a compact space under
`Dynamics.IsTwoSidedExpansiveWith c f`. -/
theorem IsTwoSidedExpansiveWith.hasUniformLocalProductSplit_tfae {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] (r u : ℕ) {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) :
    [HasUniformLocalProductSplit r u f,
      localProductLocus r u f = Set.univ,
      ∃ ε ∈ Set.Ioc 0 (c / 2), ∃ r₀ > 0, ∀ x : M,
        ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
          IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h,
      ∃ ε ∈ Set.Ioc 0 c, ∃ r₀ > 0, ∀ x : M,
        ∃ h : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → M,
          IsLocalProductChart r u f ε h ∧ h (0, 0) = x ∧ Metric.ball x r₀ ⊆ Set.range h].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 2 → 3 := fun hlps ↦ by
    have hsub : (Set.univ : Set M) ⊆ localProductLocus r u f := by rw [hlps]
    obtain ⟨r₀, hr₀_pos, hcharts⟩ := exists_uniform_charts_of_subset_localProductLocus hf
      (half_pos hf.1) (by linarith) isCompact_univ hsub
    exact ⟨c / 2, ⟨half_pos hf.1, le_rfl⟩, r₀, hr₀_pos, fun x ↦ hcharts x (Set.mem_univ x)⟩
  tfae_have 3 → 4 := fun ⟨ε, ⟨hε_pos, hε_le⟩, r₀, hr₀, hcharts⟩ ↦
    ⟨ε, ⟨hε_pos, by linarith [hf.1]⟩, r₀, hr₀, hcharts⟩
  tfae_have 4 → 1 := fun ⟨ε, ⟨hε_pos, hε_le⟩, r₀, hr₀, hcharts⟩ ↦
    hf.hasUniformLocalProductSplit_of_charts hε_pos hε_le hr₀ hcharts
  tfae_finish

/-- On a compact space, for a two-sided expansive homeomorphism `f`, uniform local product structure
of split `(r, u)` is equivalent to $\mathrm{LPS}_{r, u}(f) = M$. -/
theorem IsTwoSidedExpansive.hasUniformLocalProductSplit_iff_localProductLocus_eq_univ {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] {r u : ℕ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansive f) :
    HasUniformLocalProductSplit r u f ↔ localProductLocus r u f = Set.univ := by
  obtain ⟨c, hfc⟩ := hf
  refine ⟨fun h ↦ h.1, fun hlps ↦ ?_⟩
  have hsub : (Set.univ : Set M) ⊆ localProductLocus r u f := by rw [hlps]
  obtain ⟨r₀, hr₀_pos, hcharts⟩ := exists_uniform_charts_of_subset_localProductLocus hfc
    (half_pos hfc.1) (by linarith) isCompact_univ hsub
  exact hfc.hasUniformLocalProductSplit_of_charts (half_pos hfc.1) (by linarith [hfc.1]) hr₀_pos
    fun x ↦ hcharts x (Set.mem_univ x)

/-- On a compact metric space, uniform local product structure of split `(r, u)` implies canonical
coordinates. -/
theorem HasUniformLocalProductSplit.hasCanonicalCoordinates {M : Type*} [MetricSpace M]
    [CompactSpace M] {r u : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductSplit r u f) :
    HasCanonicalCoordinates f := by
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  rw [hasCanonicalCoordinates_iff]
  intro η hη
  have hsub : (Set.univ : Set M) ⊆ localProductLocus r u f := by rw [hf.1]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_canonicalCoordinates_on_subset_of_localProductLocus hfc isCompact_univ hsub hη
  exact ⟨δ, hδ_pos, fun x y hxy ↦ hδ x (Set.mem_univ x) y (Set.mem_univ y) hxy⟩

/-- On a compact metric space, uniform local product structure of split `(r, u)` implies the
two-sided shadowing property. -/
theorem HasUniformLocalProductSplit.hasTwoSidedShadowing {M : Type*} [MetricSpace M]
    [CompactSpace M] {r u : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductSplit r u f) :
    HasTwoSidedShadowing f :=
  hf.isTwoSidedExpansive.hasTwoSidedShadowing_iff_hasCanonicalCoordinates.mpr
    hf.hasCanonicalCoordinates

/-- On a compact metric space, uniform local product structure of split `(r, u)` implies that `f` is
a topological Anosov homeomorphism. -/
theorem HasUniformLocalProductSplit.isTopologicalAnosov {M : Type*} [MetricSpace M]
    [CompactSpace M] {r u : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductSplit r u f) :
    IsTopologicalAnosov f :=
  isTopologicalAnosov_iff.mpr ⟨hf.isTwoSidedExpansive, hf.hasTwoSidedShadowing⟩

/-- On a compact metric space, uniform local product structure of index `r` in dimension `n` implies
`n`-dimensional uniform local product structure. -/
theorem HasUniformLocalProductIndex.hasUniformLocalProduct {M : Type*} [MetricSpace M]
    [CompactSpace M] {n r : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProductIndex n r f) :
    HasUniformLocalProduct n f := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, hf.2.isTwoSidedExpansive,
    hf.2.hasCanonicalCoordinates⟩
  rw [mem_localProductRegularLocus_iff]
  exact ⟨r, hf.1, by rw [← mem_localProductLocus_iff, hf.2.1]; exact Set.mem_univ x⟩

/-- On a compact metric space, `n`-dimensional uniform local product structure implies that `f` is a
topological Anosov homeomorphism. -/
theorem HasUniformLocalProduct.isTopologicalAnosov {M : Type*} [MetricSpace M] [CompactSpace M]
    {n : ℕ} {f : M ≃ₜ M} (hf : HasUniformLocalProduct n f) : IsTopologicalAnosov f :=
  isTopologicalAnosov_iff_hasCanonicalCoordinates.mpr hf.2

end UniformLocalProductTheorems

end Dynamics
