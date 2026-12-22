module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.Analysis.Convex.SimplicialComplex.Map

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Piecewise Polynomial Spline Spaces on Simplicial Complexes

This module develops graded piecewise polynomial spline spaces $S^r_d(\Delta)$ and ungraded total
spline spaces $S^r(\Delta)$ on finite pure $k$-dimensional geometric simplicial complexes $\Delta$
in any $k$-dimensional real normed space $E$ under standard Lean axioms. It proves polynomial
smoothness and open-set identity on `Module.polyFunSubmodule E d`, establishes facet polynomial
uniqueness, finite-dimensionality, the unconditional closed-cover pairwise jet-matching
characterization, and affine covariance, and computes exact benchmark dimensions on single-facet
complexes and degree-zero spaces with a shared point across facets.

## Main declarations

* `Module.contDiff_of_mem_polyFunSubmodule`, `Module.eq_zero_of_mem_polyFunSubmodule_of_eqOn_open`,
  `Module.comp_affineEquiv_mem_polyFunSubmodule`, `Module.mem_polyFunSubmodule_zero_iff`:
  smoothness, open-set identity, affine pullback stability, and degree-zero characterization.
* `Geometry.SimplicialComplex.splineSpace`, `Geometry.SimplicialComplex.totalSplineSpace`: graded
  spline spaces $S^r_d(\Delta)$ and ungraded total spline spaces $S^r(\Delta)$.
* `Geometry.SimplicialComplex.facetPoly`, `Geometry.SimplicialComplex.facetPolyLM`,
  `Geometry.SimplicialComplex.facetPolyLM_injective`,
  `Geometry.SimplicialComplex.moduleFinite_splineSpace`,
  `Geometry.SimplicialComplex.mem_range_facetPolyLM_iff`,
  `Geometry.SimplicialComplex.splineSpaceAffineEquiv`,
  `Geometry.SimplicialComplex.totalSplineSpaceAffineEquiv`: facet polynomial extraction,
  finite-dimensionality, pairwise jet-matching equivalence, and affine covariance.
* `Geometry.SimplicialComplex.splineSpaceEquivOfFacetsEqSingleton`,
  `Geometry.SimplicialComplex.finrank_splineSpace_of_facets_eq_singleton`,
  `Geometry.SimplicialComplex.splineSpaceZeroEquivOfCommonPoint`,
  `Geometry.SimplicialComplex.finrank_splineSpace_zero_of_common_point`: single-facet polynomial
  isomorphism and degree-zero constant-spline dimension benchmarks.

## References

* Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan, *Multivariate polynomial
  splines on generalized oranges*, arXiv:2307.09627 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Topology

/-! ### 0. Smoothness, Identity Principle, and Affine Pullbacks on `Module.polyFunSubmodule` -/

namespace Module
section PolyFunAnalysis

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

private lemma contDiff_affineMap_of_finiteDimensional (f : E →ᵃ[ℝ] E') :
    ContDiff ℝ (⊤ : WithTop ℕ∞) f := by
  have hf : (f : E → E') = fun x ↦ f.linear.toContinuousLinearMap x + f 0 := funext fun x ↦ by
    simpa [vadd_eq_add] using f.map_vadd (0 : E) x
  exact hf ▸ f.linear.toContinuousLinearMap.contDiff.add contDiff_const

private lemma contDiff_eval_comp_linear {σ : Type*} [Finite σ] (e : E ≃ₗ[ℝ] (σ → ℝ))
    (P : MvPolynomial σ ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : E ↦ MvPolynomial.eval (e x) P) := by
  cases nonempty_fintype σ
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : E ↦ e x i) :=
      ((ContinuousLinearMap.proj i).comp e.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hi

/-- Every polynomial function in `Module.polyFunSubmodule E d` is $C^\infty$ smooth on $E$. -/
theorem contDiff_of_mem_polyFunSubmodule {d : ℕ} {p : E → ℝ}
    (hp : p ∈ polyFunSubmodule E d) : ContDiff ℝ (⊤ : WithTop ℕ∞) p := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨P, -, hP⟩ := (mem_polyFunSubmodule_iff_of_linearEquiv e).mp hp
  exact funext hP ▸ contDiff_eval_comp_linear e P

/-- Identity principle for `Module.polyFunSubmodule E d`: any polynomial function vanishing on a
nonempty open subset of $E$ vanishes identically. -/
theorem eq_zero_of_mem_polyFunSubmodule_of_eqOn_open {d : ℕ} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) {p : E → ℝ} (hp : p ∈ polyFunSubmodule E d) (hzero : ∀ x ∈ U, p x = 0) :
    p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨b, -, hbU⟩ := exists_mem_interior_convexHull_affineBasis (hU.mem_nhds hx₀)
  let S : Affine.Simplex ℝ E (Module.finrank ℝ E) := ⟨b, b.ind⟩
  exact S.eq_zero_of_forall_apply_principalNode_eq_zero rfl hp
    fun α ↦ hzero _ (hbU (S.principalNode_mem_convexHull α))

/-- Two polynomial functions in `Module.polyFunSubmodule E d` agreeing on a nonempty open subset of
$E$ are equal everywhere. -/
theorem eq_of_mem_polyFunSubmodule_of_eqOn_open {d : ℕ} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) {p q : E → ℝ} (hp : p ∈ polyFunSubmodule E d)
    (hq : q ∈ polyFunSubmodule E d) (heq : Set.EqOn p q U) : p = q :=
  sub_eq_zero.mp <| eq_zero_of_mem_polyFunSubmodule_of_eqOn_open hU hne (sub_mem hp hq)
    fun _ hx ↦ sub_eq_zero.mpr (heq hx)

variable [FiniteDimensional ℝ E'] in
/-- Precomposing a polynomial function in `Module.polyFunSubmodule E' d` with an affine equivalence
`Φ : E ≃ᵃ[ℝ] E'` lands in `Module.polyFunSubmodule E d`. -/
theorem comp_affineEquiv_mem_polyFunSubmodule {d : ℕ} (Φ : E ≃ᵃ[ℝ] E') {p : E' → ℝ}
    (hp : p ∈ polyFunSubmodule E' d) : p ∘ Φ ∈ polyFunSubmodule E d := by
  let e' := (Module.finBasis ℝ E').equivFun.toAffineEquiv
  obtain ⟨P, hP, hpP⟩ := (mem_polyFunSubmodule_iff_of_affineEquiv e').mp hp
  exact (mem_polyFunSubmodule_iff_of_affineEquiv (Φ.trans e')).mpr ⟨P, hP, fun x ↦ hpP (Φ x)⟩

/-- Degree-zero polynomial functions in `Module.polyFunSubmodule E 0` are precisely the constant
functions on $E$. -/
@[simp, grind =]
theorem mem_polyFunSubmodule_zero_iff {p : E → ℝ} :
    p ∈ polyFunSubmodule E 0 ↔ ∃ c : ℝ, p = Function.const E c := by
  rw [mem_polyFunSubmodule_iff_of_linearEquiv (Module.finBasis ℝ E).equivFun]
  refine ⟨fun ⟨P, hP, hpP⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨MvPolynomial.C c, ?_, fun _ ↦ by simp [hc]⟩⟩
  · have htd := Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd] at hpP
    exact ⟨P.coeff 0, funext fun x ↦ by simpa using hpP x⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]; simp

end PolyFunAnalysis
end Module

/-! ### 1. Piecewise Polynomial Spline Spaces -/

namespace Geometry.SimplicialComplex
section SplineSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The degree-$d$ piecewise polynomial spline space $S^r_d(\Delta)$ of smoothness $r$ on a
geometric simplicial complex $\Delta$ in $E$. -/
noncomputable def splineSpace (Δ : Geometry.SimplicialComplex ℝ E) (r d : ℕ) :
    Submodule ℝ (Δ.space → ℝ) where
  carrier := {f |
    (∃ F : E → ℝ, ContDiffOn ℝ r F Δ.space ∧ ∀ x : Δ.space, f x = F x) ∧
    ∀ σ ∈ Δ.facets, ∃ p ∈ Module.polyFunSubmodule E d,
      ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ : Set E) → f x = p x}
  zero_mem' := ⟨⟨0, contDiffOn_const, fun _ ↦ rfl⟩,
    fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro f₁ f₂ ⟨⟨F₁, hF₁, hfF₁⟩, hp₁⟩ ⟨⟨F₂, hF₂, hfF₂⟩, hp₂⟩
    refine ⟨⟨F₁ + F₂, hF₁.add hF₂, fun x ↦ by simp [hfF₁ x, hfF₂ x]⟩, fun σ hσ ↦ ?_⟩
    obtain ⟨p₁, hp₁m, hfp₁⟩ := hp₁ σ hσ; obtain ⟨p₂, hp₂m, hfp₂⟩ := hp₂ σ hσ
    exact ⟨p₁ + p₂, add_mem hp₁m hp₂m, fun x hx ↦ by simp [hfp₁ x hx, hfp₂ x hx]⟩
  smul_mem' := by
    rintro c f ⟨⟨F, hF, hfF⟩, hp⟩
    refine ⟨⟨c • F, hF.const_smul c, fun x ↦ by simp [hfF x]⟩, fun σ hσ ↦ ?_⟩
    obtain ⟨p, hpm, hfp⟩ := hp σ hσ
    exact ⟨c • p, Submodule.smul_mem _ c hpm, fun x hx ↦ by simp [hfp x hx]⟩

theorem splineSpace_def (Δ : Geometry.SimplicialComplex ℝ E) (r d : ℕ) :
    (Δ.splineSpace r d : Set (Δ.space → ℝ)) =
      {f | (∃ F : E → ℝ, ContDiffOn ℝ r F Δ.space ∧ ∀ x : Δ.space, f x = F x) ∧
        ∀ σ ∈ Δ.facets, ∃ p ∈ Module.polyFunSubmodule E d,
          ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ : Set E) → f x = p x} := by rfl

@[simp, grind =]
theorem mem_splineSpace_iff {Δ : Geometry.SimplicialComplex ℝ E} {r d : ℕ} {f : Δ.space → ℝ} :
    f ∈ Δ.splineSpace r d ↔
      (∃ F : E → ℝ, ContDiffOn ℝ r F Δ.space ∧ ∀ x : Δ.space, f x = F x) ∧
      ∀ σ ∈ Δ.facets, ∃ p ∈ Module.polyFunSubmodule E d,
        ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ : Set E) → f x = p x := by rfl

/-- Degree monotonicity $S^r_{d_1}(\Delta) \le S^r_{d_2}(\Delta)$ for $d_1 \le d_2$. -/
theorem splineSpace_mono_degree (Δ : Geometry.SimplicialComplex ℝ E) (r : ℕ) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : Δ.splineSpace r d₁ ≤ Δ.splineSpace r d₂ := fun _ ⟨hF, hp⟩ ↦
  ⟨hF, fun σ hσ ↦ let ⟨p, hpm, hfp⟩ := hp σ hσ; ⟨p, Module.polyFunSubmodule_mono hd hpm, hfp⟩⟩

/-- Smoothness antitonicity $S^{r_2}_d(\Delta) \le S^{r_1}_d(\Delta)$ for $r_1 \le r_2$. -/
theorem splineSpace_anti_smoothness (Δ : Geometry.SimplicialComplex ℝ E) {r₁ r₂ : ℕ} (d : ℕ)
    (hr : r₁ ≤ r₂) : Δ.splineSpace r₂ d ≤ Δ.splineSpace r₁ d :=
  fun _ ⟨⟨F, hF, hfF⟩, hp⟩ ↦ ⟨⟨F, hF.of_le (Nat.cast_le.mpr hr), hfF⟩, hp⟩

/-- Every $C^r$ spline space $S^r_d(\Delta)$ is contained in $S^0_d(\Delta)$. -/
theorem splineSpace_le_c0 (Δ : Geometry.SimplicialComplex ℝ E) (r d : ℕ) :
    Δ.splineSpace r d ≤ Δ.splineSpace 0 d :=
  Δ.splineSpace_anti_smoothness d (Nat.zero_le r)

/-- The ungraded total spline space $S^r(\Delta) = \bigsqcup_{d \in \mathbb{N}} S^r_d(\Delta)$ of
smoothness $r$ on $\Delta$. -/
noncomputable def totalSplineSpace (Δ : Geometry.SimplicialComplex ℝ E) (r : ℕ) :
    Submodule ℝ (Δ.space → ℝ) := ⨆ d : ℕ, Δ.splineSpace r d

theorem totalSplineSpace_def (Δ : Geometry.SimplicialComplex ℝ E) (r : ℕ) :
    Δ.totalSplineSpace r = ⨆ d : ℕ, Δ.splineSpace r d := by rfl

@[simp, grind =]
theorem mem_totalSplineSpace_iff {Δ : Geometry.SimplicialComplex ℝ E} {r : ℕ}
    {f : Δ.space → ℝ} :
    f ∈ Δ.totalSplineSpace r ↔ ∃ d : ℕ, f ∈ Δ.splineSpace r d :=
  Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ hd ↦ Δ.splineSpace_mono_degree r hd)

/-- Inclusion of each graded piece $S^r_d(\Delta)$ into $S^r(\Delta)$. -/
theorem le_totalSplineSpace (Δ : Geometry.SimplicialComplex ℝ E) (r d : ℕ) :
    Δ.splineSpace r d ≤ Δ.totalSplineSpace r :=
  le_iSup (Δ.splineSpace r) d

/-- Smoothness antitonicity $S^{r_2}(\Delta) \le S^{r_1}(\Delta)$ for $r_1 \le r_2$. -/
theorem totalSplineSpace_anti_smoothness (Δ : Geometry.SimplicialComplex ℝ E) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : Δ.totalSplineSpace r₂ ≤ Δ.totalSplineSpace r₁ :=
  iSup_mono fun d ↦ Δ.splineSpace_anti_smoothness d hr

end SplineSpaceDefs

/-! ### 2. Pure Complexes, Facet Uniqueness, Pairwise Jet-Matching, and Affine Covariance -/

section PureGeometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ}

/-- In a pure $k$-dimensional geometric simplicial complex, facets are precisely the faces of
cardinality $k + 1$. -/
theorem mem_facets_iff_of_isPure (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    {σ : Finset E} : σ ∈ Δ.facets ↔ σ ∈ Δ.faces ∧ σ.card = k + 1 := by
  rw [mem_facets]
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, hpure.card_eq_of_maximal ⟨hσ, fun τ hτ hστ ↦ ?_⟩⟩,
    fun ⟨hσ, hcard⟩ ↦ ⟨hσ, fun τ hτ hστ ↦ Finset.eq_of_subset_of_card_le hστ ?_⟩⟩
  · exact (hmax τ hτ hστ).symm.subset
  · rw [hcard]
    exact hpure.card_le hτ

/-- Every facet of a pure $k$-dimensional geometric simplicial complex has cardinality $k + 1$. -/
theorem card_of_mem_facets (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    {σ : Finset E} (hσ : σ ∈ Δ.facets) : σ.card = k + 1 :=
  ((Δ.mem_facets_iff_of_isPure hpure).mp hσ).2

/-- Every face of a pure $k$-dimensional geometric simplicial complex is contained in a facet. -/
theorem exists_facet_superset (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    {s : Finset E} (hs : s ∈ Δ.faces) : ∃ σ ∈ Δ.facets, s ⊆ σ := by
  obtain ⟨σ, hσ, hsσ, hcard⟩ := hpure.exists_coface hs
  exact ⟨σ, (Δ.mem_facets_iff_of_isPure hpure).mpr ⟨hσ, hcard⟩, hsσ⟩

/-- For a pure $k$-dimensional geometric simplicial complex, the underlying polyhedron $|\Delta|$
equals the union of the convex hulls of its facets. -/
theorem space_eq_biUnion_facets (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) :
    Δ.space = ⋃ σ ∈ Δ.facets, convexHull ℝ (σ : Set E) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion₂_subset fun σ hσ ↦ Δ.convexHull_subset_space hσ.1)
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨σ, hσ, hsσ⟩ := Δ.exists_facet_superset hpure hs
  exact mem_iUnion₂.mpr ⟨σ, hσ, convexHull_mono hsσ hxs⟩

/-- A geometric simplicial complex with finitely many faces has finitely many facets. -/
theorem finite_facets (hfin : Δ.faces.Finite) : Δ.facets.Finite :=
  hfin.subset Δ.facets_subset

end PureGeometry

section JetMatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ}

/-- Every facet of a pure $k$-complex in a $k$-dimensional space spans $E$ affinely. -/
theorem affineSpan_facet_eq_top (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {σ : Finset E} (hσ : σ ∈ Δ.facets) :
    affineSpan ℝ (σ : Set E) = ⊤ := by
  have hcard : Fintype.card σ = Module.finrank ℝ E + 1 := by
    rw [Fintype.card_coe, Δ.card_of_mem_facets hpure hσ, hdim]
  simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using
    (Δ.indep hσ.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard

/-- The convex hull of every facet of a pure $k$-complex in a $k$-dimensional real normed space has
nonempty interior (including the zero-dimensional case $k = 0$). -/
theorem interior_convexHull_facet_nonempty (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {σ : Finset E} (hσ : σ ∈ Δ.facets) :
    (interior (convexHull ℝ (σ : Set E))).Nonempty :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr (Δ.affineSpan_facet_eq_top hpure hdim hσ)

/-- The convex hull of every facet of a pure $k$-complex in a $k$-dimensional real normed space has
unique differentiability. -/
theorem uniqueDiffOn_convexHull_facet (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {σ : Finset E} (hσ : σ ∈ Δ.facets) :
    UniqueDiffOn ℝ (convexHull ℝ (σ : Set E)) :=
  uniqueDiffOn_convex (convex_convexHull ℝ _) (Δ.interior_convexHull_facet_nonempty hpure hdim hσ)

/-- The underlying space $|\Delta|$ of a pure $k$-complex in a $k$-dimensional real normed space has
unique differentiability. -/
theorem uniqueDiffOn_space (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) : UniqueDiffOn ℝ Δ.space := fun x hx ↦ by
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp ((Δ.space_eq_biUnion_facets hpure).subset hx)
  exact (Δ.uniqueDiffOn_convexHull_facet hpure hdim hσ x hxσ).mono (Δ.convexHull_subset_space hσ.1)

/-- Polynomial identity on a facet: two polynomials in `Module.polyFunSubmodule E d` agreeing on
$\mathrm{conv}(\sigma)$ for a facet $\sigma \in \mathcal{F}_k(\Delta)$ are equal everywhere. -/
theorem eq_of_mem_polyFunSubmodule_of_eqOn_facet
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hσ : σ ∈ Δ.facets) {d : ℕ} {p q : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E d) (hq : q ∈ Module.polyFunSubmodule E d)
    (heq : Set.EqOn p q (convexHull ℝ (σ : Set E))) : p = q :=
  Module.eq_of_mem_polyFunSubmodule_of_eqOn_open isOpen_interior
    (Δ.interior_convexHull_facet_nonempty hpure hdim hσ) hp hq (heq.mono interior_subset)

/-- For each spline $f \in S^r_d(\Delta)$ and each facet $\sigma \in \mathcal{F}_k(\Delta)$, there
exists a unique polynomial $p \in \mathbb{P}_d(E)$ agreeing with $f$ on $\mathrm{conv}(\sigma)$. -/
theorem existsUnique_facet_poly (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} {f : Δ.space → ℝ} (hf : f ∈ Δ.splineSpace r d)
    {σ : Finset E} (hσ : σ ∈ Δ.facets) :
    ∃! p : E → ℝ, p ∈ Module.polyFunSubmodule E d ∧
      ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ : Set E) → f x = p x := by
  obtain ⟨p, hp, hfp⟩ := hf.2 σ hσ
  refine ⟨p, ⟨hp, hfp⟩, fun q ⟨hq, hfq⟩ ↦
    Δ.eq_of_mem_polyFunSubmodule_of_eqOn_facet hpure hdim hσ hq hp fun x hx ↦ ?_⟩
  exact (hfq ⟨x, Δ.convexHull_subset_space hσ.1 hx⟩ hx).symm.trans
    (hfp ⟨x, Δ.convexHull_subset_space hσ.1 hx⟩ hx)

/-- The unique facet polynomial $p_\sigma \in \mathbb{P}_d(E)$ representing $f \in S^r_d(\Delta)$ on
$\mathrm{conv}(\sigma)$. -/
noncomputable def facetPoly (Δ : Geometry.SimplicialComplex ℝ E)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {r d : ℕ} (f : Δ.splineSpace r d) (σ : Δ.facets) : Module.polyFunSubmodule E d :=
  ⟨Classical.choose (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).exists,
    (Classical.choose_spec (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).exists).1⟩

theorem facetPoly_def (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (f : Δ.splineSpace r d) (σ : Δ.facets) :
    (Δ.facetPoly hpure hdim f σ : E → ℝ) =
      Classical.choose (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).exists := by rfl

/-- Evaluating `facetPoly` at a point $x \in \mathrm{conv}(\sigma)$ recovers $f(x)$. -/
@[simp, grind =]
theorem facetPoly_apply_of_mem_convexHull (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (f : Δ.splineSpace r d) (σ : Δ.facets)
    (x : Δ.space) (hx : (x : E) ∈ convexHull ℝ (σ.val : Set E)) :
    (Δ.facetPoly hpure hdim f σ : E → ℝ) x = f.val x :=
  ((Classical.choose_spec
      (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).exists).2 x hx).symm

/-- Uniqueness characterization of `facetPoly`: any $q \in \mathbb{P}_d(E)$ agreeing with $f$ on
$\mathrm{conv}(\sigma)$ equals `facetPoly`. -/
theorem eq_facetPoly_of_eqOn (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (f : Δ.splineSpace r d) (σ : Δ.facets)
    {q : Module.polyFunSubmodule E d}
    (hq : ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ.val : Set E) → f.val x = q.val x) :
    q = Δ.facetPoly hpure hdim f σ :=
  Subtype.ext <| (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).unique ⟨q.property,
      hq⟩
    (Classical.choose_spec (Δ.existsUnique_facet_poly hpure hdim f.property σ.property).exists)

@[simp, grind =]
theorem facetPoly_zero (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (r d : ℕ) (σ : Δ.facets) :
    Δ.facetPoly hpure hdim (0 : Δ.splineSpace r d) σ = 0 :=
  (Δ.eq_facetPoly_of_eqOn hpure hdim 0 σ fun _ _ ↦ rfl).symm

@[simp, grind =]
theorem facetPoly_add (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (f₁ f₂ : Δ.splineSpace r d) (σ : Δ.facets) :
    Δ.facetPoly hpure hdim (f₁ + f₂) σ =
      Δ.facetPoly hpure hdim f₁ σ + Δ.facetPoly hpure hdim f₂ σ :=
  (Δ.eq_facetPoly_of_eqOn hpure hdim (f₁ + f₂) σ fun x hx ↦ by
    simp [Δ.facetPoly_apply_of_mem_convexHull hpure hdim _ σ x hx]).symm

@[simp, grind =]
theorem facetPoly_smul (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (c : ℝ) (f : Δ.splineSpace r d) (σ : Δ.facets) :
    Δ.facetPoly hpure hdim (c • f) σ = c • Δ.facetPoly hpure hdim f σ :=
  (Δ.eq_facetPoly_of_eqOn hpure hdim (c • f) σ fun x hx ↦ by
    simp [Δ.facetPoly_apply_of_mem_convexHull hpure hdim _ σ x hx]).symm

/-- The $\mathbb{R}$-linear facet-polynomial extraction map
$S^r_d(\Delta) \to \prod_{\sigma \in \mathcal{F}_k(\Delta)} \mathbb{P}_d(E)$. -/
noncomputable def facetPolyLM (Δ : Geometry.SimplicialComplex ℝ E)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    (r d : ℕ) : Δ.splineSpace r d →ₗ[ℝ] (Δ.facets → Module.polyFunSubmodule E d) where
  toFun f σ := Δ.facetPoly hpure hdim f σ
  map_add' f₁ f₂ := funext fun σ ↦ Δ.facetPoly_add hpure hdim f₁ f₂ σ
  map_smul' c f := funext fun σ ↦ Δ.facetPoly_smul hpure hdim c f σ

theorem facetPolyLM_def (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (r d : ℕ) :
    ⇑(Δ.facetPolyLM hpure hdim r d) = Δ.facetPoly hpure hdim := by rfl

@[simp, grind =]
theorem facetPolyLM_apply (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (r d : ℕ) (f : Δ.splineSpace r d) (σ : Δ.facets) :
    Δ.facetPolyLM hpure hdim r d f σ = Δ.facetPoly hpure hdim f σ := by rfl

/-- Injectivity of the facet-polynomial map `facetPolyLM`. -/
theorem facetPolyLM_injective (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (r d : ℕ) :
    Function.Injective (Δ.facetPolyLM hpure hdim r d) := by
  intro f₁ f₂ h; ext x
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp ((Δ.space_eq_biUnion_facets hpure).subset x.property)
  rw [← Δ.facetPoly_apply_of_mem_convexHull hpure hdim f₁ ⟨σ, hσ⟩ x hxσ,
    ← Δ.facetPoly_apply_of_mem_convexHull hpure hdim f₂ ⟨σ, hσ⟩ x hxσ]
  exact congrFun (congrArg Subtype.val (congrFun h ⟨σ, hσ⟩)) x.val

/-- On a finite pure $k$-dimensional simplicial complex in a $k$-dimensional real normed space,
every spline space $S^r_d(\Delta)$ is finite-dimensional over $\mathbb{R}$. -/
theorem moduleFinite_splineSpace (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    (r d : ℕ) : Module.Finite ℝ (Δ.splineSpace r d) := by
  have : Finite Δ.facets := (Δ.finite_facets hfin).to_subtype
  exact Module.Finite.of_injective (Δ.facetPolyLM hpure hdim r d)
    (Δ.facetPolyLM_injective hpure hdim r d)

/-- Forward jet-matching: for any spline $f \in S^r_d(\Delta)$, its facet polynomials agree in all
iterated Fréchet derivatives up to order $r$ on $\mathrm{conv}(\sigma) \cap \mathrm{conv}(\sigma')$.
-/
theorem iteratedFDeriv_facetPoly_eq (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) {r d : ℕ} (f : Δ.splineSpace r d) (σ σ' : Δ.facets)
    {x : E} (hx : x ∈ convexHull ℝ (σ.val : Set E) ∩ convexHull ℝ (σ'.val : Set E))
    {m : ℕ} (hm : m ≤ r) :
    iteratedFDeriv ℝ m (Δ.facetPoly hpure hdim f σ).val x =
      iteratedFDeriv ℝ m (Δ.facetPoly hpure hdim f σ').val x := by
  obtain ⟨F, hF, hfF⟩ := f.property.1
  have key : ∀ (τ : Δ.facets), x ∈ convexHull ℝ (τ.val : Set E) →
      iteratedFDeriv ℝ m (Δ.facetPoly hpure hdim f τ).val x =
        iteratedFDerivWithin ℝ m F Δ.space x := fun τ hxτ ↦ by
    have hUτ := Δ.uniqueDiffOn_convexHull_facet hpure hdim τ.property
    have hEq : Set.EqOn (Δ.facetPoly hpure hdim f τ).val F (convexHull ℝ (τ.val : Set E)) :=
      fun y hy ↦ (Δ.facetPoly_apply_of_mem_convexHull hpure hdim f τ
        ⟨y, Δ.convexHull_subset_space τ.property.1 hy⟩ hy).trans
        (hfF ⟨y, Δ.convexHull_subset_space τ.property.1 hy⟩)
    have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (Δ.facetPoly hpure hdim f τ).val x :=
      ((Module.contDiff_of_mem_polyFunSubmodule
        (Δ.facetPoly hpure hdim f τ).property).contDiffAt).of_le le_top
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hUτ hcd hxτ,
      iteratedFDerivWithin_congr hEq hxτ m,
      iteratedFDerivWithin_subset (Δ.convexHull_subset_space τ.property.1) hUτ
        (Δ.uniqueDiffOn_space hpure hdim) (hF.of_le (Nat.cast_le.mpr hm)) hxτ]
  exact (key σ hx.1).trans (key σ' hx.2).symm

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivWithinAt_biUnion_finset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (S : Finset ι) (C : ι → Set E) {g : E → F} {g' : E →L[ℝ] F} {x : E}
    (h : ∀ i ∈ S, HasFDerivWithinAt g g' (C i) x) :
    HasFDerivWithinAt g g' (⋃ i ∈ S, C i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact HasFDerivWithinAt.of_not_accPt (by simp [AccPt])
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Unconditional Pairwise Jet-Matching Criterion**: on a finite pure $k$-dimensional simplicial
complex in a $k$-dimensional real normed space, a facet polynomial family
$(p_\sigma)_{\sigma \in \mathcal{F}_k(\Delta)}$ arises from a spline in $S^r_d(\Delta)$ if and only
if $D^m p_\sigma(x) = D^m p_{\sigma'}(x)$ for all $\sigma, \sigma' \in \mathcal{F}_k(\Delta)$, all
$x \in \mathrm{conv}(\sigma) \cap \mathrm{conv}(\sigma')$, and all $0 \le m \le r$. -/
theorem mem_range_facetPolyLM_iff (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    (r d : ℕ) {p : Δ.facets → Module.polyFunSubmodule E d} :
    p ∈ LinearMap.range (Δ.facetPolyLM hpure hdim r d) ↔
      ∀ (σ σ' : Δ.facets) (x : E),
        x ∈ convexHull ℝ (σ.val : Set E) ∩ convexHull ℝ (σ'.val : Set E) →
        ∀ m ≤ r, iteratedFDeriv ℝ m (p σ).val x = iteratedFDeriv ℝ m (p σ').val x := by
  refine ⟨?_, fun hmatch ↦ ?_⟩
  · rintro ⟨f, rfl⟩ σ σ' x hx m hm
    exact Δ.iteratedFDeriv_facetPoly_eq hpure hdim f σ σ' hx hm
  · classical
    have : Finite Δ.facets := (Δ.finite_facets hfin).to_subtype
    cases nonempty_fintype Δ.facets
    have hspace : Δ.space = ⋃ σ : Δ.facets, convexHull ℝ (σ.val : Set E) := by
      rw [Δ.space_eq_biUnion_facets hpure]; ext y; simp
    have hex : ∀ x ∈ Δ.space, ∃ σ : Δ.facets, x ∈ convexHull ℝ (σ.val : Set E) :=
      fun x hx ↦ mem_iUnion.mp (hspace ▸ hx)
    let pick (x : E) (hx : x ∈ Δ.space) : Δ.facets := Classical.choose (hex x hx)
    have hpick : ∀ (x : E) (hx : x ∈ Δ.space), x ∈ convexHull ℝ ((pick x hx).val : Set E) :=
      fun x hx ↦ Classical.choose_spec (hex x hx)
    let F : E → ℝ := fun x ↦ if hx : x ∈ Δ.space then (p (pick x hx)).val x else 0
    let P : E → FormalMultilinearSeries ℝ E ℝ := fun x m ↦
      if hx : x ∈ Δ.space then iteratedFDeriv ℝ m (p (pick x hx)).val x else 0
    have hF_eq : ∀ (σ : Δ.facets) {x : E}, x ∈ convexHull ℝ (σ.val : Set E) → F x = (p σ).val x :=
      fun σ {x} hxσ ↦ by
        have hx : x ∈ Δ.space := Δ.convexHull_subset_space σ.property.1 hxσ
        simp only [F, hx, ↓reduceDIte]
        simpa using congrArg (fun L ↦ L ![])
          (hmatch (pick x hx) σ x ⟨hpick x hx, hxσ⟩ 0 (Nat.zero_le r))
    have hP_eq : ∀ (σ : Δ.facets) {x : E}, x ∈ convexHull ℝ (σ.val : Set E) → ∀ {m : ℕ}, m ≤ r →
        P x m = iteratedFDeriv ℝ m (p σ).val x := fun σ {x} hxσ {m} hm ↦ by
      have hx : x ∈ Δ.space := Δ.convexHull_subset_space σ.property.1 hxσ
      simpa only [P, hx, ↓reduceDIte] using hmatch (pick x hx) σ x ⟨hpick x hx, hxσ⟩ m hm
    have hclosed : ∀ σ : Δ.facets, IsClosed (convexHull ℝ (σ.val : Set E)) :=
      fun σ ↦ (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    have htaylor : HasFTaylorSeriesUpToOn (r : ℕ∞) F P Δ.space :=
      { zero_eq := fun x hx ↦ by simp [F, P, hx]
        fderivWithin := fun m hm x hx ↦ by
          have hmr : m + 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast hm)
          rw [show Δ.space = ⋃ σ ∈ (Finset.univ : Finset Δ.facets), convexHull ℝ (σ.val : Set E)
            by simpa using hspace]
          refine hasFDerivWithinAt_biUnion_finset Finset.univ _ fun σ _ ↦ ?_
          by_cases hxσ : x ∈ convexHull ℝ (σ.val : Set E)
          · have hsm : ContDiff ℝ (r : ℕ∞) (p σ).val :=
              (Module.contDiff_of_mem_polyFunSubmodule (p σ).property).of_le le_top
            have hd := (hsm.ftaylorSeries.fderiv m hm x).hasFDerivWithinAt
              (s := convexHull ℝ (σ.val : Set E))
            dsimp only [ftaylorSeries] at hd; rw [← hP_eq σ hxσ hmr] at hd
            exact hd.congr (fun y hy ↦ hP_eq σ hy (Nat.le_of_succ_le hmr))
              (hP_eq σ hxσ (Nat.le_of_succ_le hmr))
          · exact HasFDerivWithinAt.of_not_accPt fun hacc ↦
              hxσ (isClosed_iff_accPt.mp (hclosed σ) x hacc)
        cont := fun m hm ↦ by
          have hmr : m ≤ r := by exact_mod_cast hm
          rw [hspace]
          exact (locallyFinite_of_finite _).continuousOn_iUnion hclosed fun σ ↦
            ((Module.contDiff_of_mem_polyFunSubmodule (p σ).property).continuous_iteratedFDeriv
              (le_top : (m : WithTop ℕ∞) ≤ ⊤)).continuousOn.congr fun y hy ↦ hP_eq σ hy hmr }
    let f : Δ.splineSpace r d := ⟨fun x ↦ F x.val, ⟨F, htaylor.contDiffOn, fun _ ↦ rfl⟩,
      fun σ hσ ↦ ⟨(p ⟨σ, hσ⟩).val, (p ⟨σ, hσ⟩).property, fun x hx ↦ hF_eq ⟨σ, hσ⟩ hx⟩⟩
    exact ⟨f, funext fun σ ↦ (Δ.eq_facetPoly_of_eqOn hpure hdim f σ fun x hx ↦ hF_eq σ hx).symm⟩

/-- Specialized $r = 0$ ($C^0$) pairwise continuity criterion: a facet polynomial family arises from
a spline in $S^0_d(\Delta)$ if and only if $p_\sigma$ and $p_{\sigma'}$ agree pointwise on
$\mathrm{conv}(\sigma) \cap \mathrm{conv}(\sigma')$ for every pair of facets $\sigma, \sigma'$. -/
theorem mem_range_facetPolyLM_zero_iff (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) {p : Δ.facets → Module.polyFunSubmodule E d} :
    p ∈ LinearMap.range (Δ.facetPolyLM hpure hdim 0 d) ↔
      ∀ (σ σ' : Δ.facets) (x : E),
        x ∈ convexHull ℝ (σ.val : Set E) ∩ convexHull ℝ (σ'.val : Set E) →
            (p σ).val x = (p σ').val x := by
  rw [Δ.mem_range_facetPolyLM_iff hfin hpure hdim 0 d]
  refine ⟨fun h σ σ' x hx ↦ by simpa using congrArg (fun L ↦ L ![]) (h σ σ' x hx 0 le_rfl),
    fun h σ σ' x hx m hm ↦ ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hm; ext v; simpa using h σ σ' x hx

end JetMatching

section AffineCovariance
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma mem_map_facets_iff (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    {hf : Set.InjOn Φ Δ.space}
    {haff : ∀ s ∈ Δ.faces, ∃ g : E →ᵃ[ℝ] E', Set.EqOn Φ g (convexHull ℝ (s : Set E))}
    {t : Finset E'} :
    t ∈ (Δ.map Φ hf haff).facets ↔ ∃ σ ∈ Δ.facets, Φ '' (σ : Set E) = (t : Set E') := by
  rw [mem_facets]; simp only [mem_map_faces]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hσ, hστ⟩, hmax⟩
    refine ⟨σ, ⟨hσ, fun τ hτ hστ' ↦ ?_⟩, hστ⟩
    classical
    have hsub : t ⊆ τ.image Φ := fun y hy ↦ by
      rw [← Finset.mem_coe, ← hστ] at hy
      obtain ⟨x, hx, rfl⟩ := hy; exact Finset.mem_image_of_mem Φ (hστ' hx)
    have heq := hmax (τ.image Φ) ⟨τ, hτ, Finset.coe_image.symm⟩ hsub
    have hset : Φ '' (σ : Set E) = Φ '' (τ : Set E) := by rw [hστ, heq, Finset.coe_image]
    ext x
    exact ⟨fun hx ↦ Φ.injective.mem_set_image.mp (hset ▸ mem_image_of_mem Φ hx),
      fun hx ↦ Φ.injective.mem_set_image.mp (hset.symm ▸ mem_image_of_mem Φ hx)⟩
  · rintro ⟨σ, ⟨hσ, hσmax⟩, hστ⟩
    refine ⟨⟨σ, hσ, hστ⟩, fun u ⟨τ, hτ, hτu⟩ htu ↦ ?_⟩
    have hsub : σ ⊆ τ := fun x hx ↦
      Φ.injective.mem_set_image.mp (hτu.symm ▸ Finset.coe_subset.mpr htu
        (hστ ▸ mem_image_of_mem Φ hx))
    rw [← Finset.coe_inj, ← hστ, hσmax hτ hsub, hτu]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma mem_map_space_of_mem (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    {x : E} (hx : x ∈ Δ.space) :
    Φ x ∈ (Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space := by
  rw [space_map]; exact mem_image_of_mem Φ hx

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma symm_mem_space_of_mem_map (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    {y : E'}
    (hy : y ∈ (Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space) :
    Φ.symm y ∈ Δ.space := by
  rw [space_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx

private lemma pullback_mem_splineSpace (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    {r d : ℕ} {g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space → ℝ}
    (hg : g ∈ (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d) :
    (fun x : Δ.space ↦ g ⟨Φ x.val, mem_map_space_of_mem Δ Φ x.property⟩) ∈ Δ.splineSpace r d := by
  obtain ⟨⟨G, hG, hgG⟩, hp⟩ := hg
  have hΦc := Module.contDiff_affineMap_of_finiteDimensional Φ.toAffineMap
  refine ⟨⟨G ∘ Φ, hG.comp (hΦc.contDiffOn.of_le le_top) fun _ hx ↦ mem_map_space_of_mem Δ Φ hx,
    fun x ↦ hgG ⟨Φ x.val, mem_map_space_of_mem Δ Φ x.property⟩⟩, fun σ hσ ↦ ?_⟩
  classical
  obtain ⟨q, hq, hgq⟩ :=
    hp (σ.image Φ) ((mem_map_facets_iff Δ Φ).mpr ⟨σ, hσ, Finset.coe_image.symm⟩)
  refine ⟨q ∘ Φ, Module.comp_affineEquiv_mem_polyFunSubmodule Φ hq,
    fun x hx ↦ hgq ⟨Φ x.val, mem_map_space_of_mem Δ Φ x.property⟩ ?_⟩
  change (Φ.toAffineMap : E → E') x.val ∈ convexHull ℝ ((σ.image Φ : Finset E') : Set E')
  rw [Finset.coe_image, ← AffineEquiv.coe_toAffineMap Φ,
    ← AffineMap.image_convexHull (f := Φ.toAffineMap)]
  exact mem_image_of_mem Φ.toAffineMap hx

private lemma pushforward_mem_splineSpace (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    {r d : ℕ} {f : Δ.space → ℝ} (hf : f ∈ Δ.splineSpace r d) :
    (fun y : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space ↦
        f ⟨Φ.symm y.val, symm_mem_space_of_mem_map Δ Φ y.property⟩) ∈
      (Δ.map Φ Φ.injective.injOn
        (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d := by
  obtain ⟨⟨F, hF, hfF⟩, hp⟩ := hf
  have hΦc := Module.contDiff_affineMap_of_finiteDimensional Φ.symm.toAffineMap
  refine ⟨⟨F ∘ Φ.symm, hF.comp (hΦc.contDiffOn.of_le le_top)
      fun _ hy ↦ symm_mem_space_of_mem_map Δ Φ hy,
    fun y ↦ hfF ⟨Φ.symm y.val, symm_mem_space_of_mem_map Δ Φ y.property⟩⟩, fun τ hτ ↦ ?_⟩
  obtain ⟨σ, hσ, hστ⟩ := (mem_map_facets_iff Δ Φ).mp hτ
  obtain ⟨p, hp_mem, hfp⟩ := hp σ hσ
  refine ⟨p ∘ Φ.symm, Module.comp_affineEquiv_mem_polyFunSubmodule Φ.symm hp_mem,
    fun y hy ↦ hfp ⟨Φ.symm y.val, symm_mem_space_of_mem_map Δ Φ y.property⟩ ?_⟩
  have hy' : (y : E') ∈ Φ.toAffineMap '' convexHull ℝ (σ : Set E) := by
    rw [AffineMap.image_convexHull]; simpa [hστ] using hy
  obtain ⟨x, hx, hxy⟩ := hy'; simpa [← hxy] using hx

/-- **Affine Covariance of Graded Spline Spaces**: precomposition with an affine equivalence
$\Phi : E \xrightarrow{\sim} E'$ induces an $\mathbb{R}$-linear isomorphism
$S^r_d(\Phi(\Delta)) \simeq_{\mathbb{R}} S^r_d(\Delta)$. -/
noncomputable def splineSpaceAffineEquiv (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    (r d : ℕ) : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d ≃ₗ[ℝ]
      Δ.splineSpace r d where
  toFun g := ⟨fun x ↦ g.val ⟨Φ x.val, mem_map_space_of_mem Δ Φ x.property⟩,
      pullback_mem_splineSpace Δ Φ g.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun y ↦ f.val ⟨Φ.symm y.val, symm_mem_space_of_mem_map Δ Φ y.property⟩,
    pushforward_mem_splineSpace Δ Φ f.property⟩
  left_inv g := by ext y; simp
  right_inv f := by ext x; simp

theorem splineSpaceAffineEquiv_def (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E') (r d : ℕ)
    (g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d) :
    (Δ.splineSpaceAffineEquiv Φ r d g).val =
      fun x ↦ g.val ⟨Φ x.val, by rw [space_map]; exact mem_image_of_mem Φ x.property⟩ := by
  simp [splineSpaceAffineEquiv]

@[simp, grind =]
theorem splineSpaceAffineEquiv_apply (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    (r d : ℕ) (g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d) (x : Δ.space) :
    (Δ.splineSpaceAffineEquiv Φ r d g).val x =
      g.val ⟨Φ x.val, by rw [space_map]; exact mem_image_of_mem Φ x.property⟩ := by
  simp [splineSpaceAffineEquiv]

@[simp, grind =]
theorem splineSpaceAffineEquiv_symm_apply (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    (r d : ℕ) (f : Δ.splineSpace r d) (y : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space) :
    ((Δ.splineSpaceAffineEquiv Φ r d).symm f).val y = f.val ⟨Φ.symm y.val, by
      obtain ⟨x, hx, hxy⟩ := Δ.space_map.subset y.property; simpa [← hxy] using hx⟩ := by
  simp [splineSpaceAffineEquiv]

/-- **Affine Covariance of Ungraded Total Spline Spaces**: precomposition with an affine
equivalence $\Phi : E \xrightarrow{\sim} E'$ induces an $\mathbb{R}$-linear isomorphism
$S^r(\Phi(\Delta)) \simeq_{\mathbb{R}} S^r(\Delta)$. -/
noncomputable def totalSplineSpaceAffineEquiv (Δ : Geometry.SimplicialComplex ℝ E)
    (Φ : E ≃ᵃ[ℝ] E') (r : ℕ) : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).totalSplineSpace r ≃ₗ[ℝ]
      Δ.totalSplineSpace r where
  toFun g := ⟨fun x ↦ g.val ⟨Φ x.val, mem_map_space_of_mem Δ Φ x.property⟩, by
    obtain ⟨d, hd⟩ := mem_totalSplineSpace_iff.mp g.property
    exact mem_totalSplineSpace_iff.mpr ⟨d, pullback_mem_splineSpace Δ Φ hd⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun y ↦ f.val ⟨Φ.symm y.val, symm_mem_space_of_mem_map Δ Φ y.property⟩, by
    obtain ⟨d, hd⟩ := mem_totalSplineSpace_iff.mp f.property
    exact mem_totalSplineSpace_iff.mpr ⟨d, pushforward_mem_splineSpace Δ Φ hd⟩⟩
  left_inv g := by ext y; simp
  right_inv f := by ext x; simp

theorem totalSplineSpaceAffineEquiv_def (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    (r : ℕ) (g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).totalSplineSpace r) :
    (Δ.totalSplineSpaceAffineEquiv Φ r g).val =
      fun x ↦ g.val ⟨Φ x.val, by rw [space_map]; exact mem_image_of_mem Φ x.property⟩ := by
  simp [totalSplineSpaceAffineEquiv]

@[simp, grind =]
theorem totalSplineSpaceAffineEquiv_apply (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E')
    (r : ℕ) (g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).totalSplineSpace r) (x : Δ.space) :
    (Δ.totalSplineSpaceAffineEquiv Φ r g).val x =
      g.val ⟨Φ x.val, by rw [space_map]; exact mem_image_of_mem Φ x.property⟩ := by
  simp [totalSplineSpaceAffineEquiv]

@[simp, grind =]
theorem totalSplineSpaceAffineEquiv_symm_apply (Δ : Geometry.SimplicialComplex ℝ E)
    (Φ : E ≃ᵃ[ℝ] E') (r : ℕ) (f : Δ.totalSplineSpace r) (y : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).space) :
    ((Δ.totalSplineSpaceAffineEquiv Φ r).symm f).val y = f.val ⟨Φ.symm y.val, by
      obtain ⟨x, hx, hxy⟩ := Δ.space_map.subset y.property; simpa [← hxy] using hx⟩ := by
  simp [totalSplineSpaceAffineEquiv]

/-- Dimension invariance $\dim_{\mathbb{R}} S^r_d(\Phi(\Delta)) = \dim_{\mathbb{R}} S^r_d(\Delta)$
under invertible affine transformations. -/
theorem finrank_splineSpace_map (Δ : Geometry.SimplicialComplex ℝ E) (Φ : E ≃ᵃ[ℝ] E') (r d : ℕ) :
    Module.finrank ℝ ((Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d) =
      Module.finrank ℝ (Δ.splineSpace r d) :=
  (Δ.splineSpaceAffineEquiv Φ r d).finrank_eq

end AffineCovariance

/-! ### 3. Benchmark Dimensions: Single-Facet Complexes and Degree-Zero Spline Spaces -/

section Benchmarks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ}

private lemma restrict_mem_splineSpace (Δ : Geometry.SimplicialComplex ℝ E) (r : ℕ) {d : ℕ}
    (p : Module.polyFunSubmodule E d) : (fun x : Δ.space ↦ p.val x.val) ∈ Δ.splineSpace r d :=
  ⟨⟨p.val, (Module.contDiff_of_mem_polyFunSubmodule p.property).contDiffOn.of_le le_top, fun _ ↦
      rfl⟩,
    fun _ _ ↦ ⟨p.val, p.property, fun _ _ ↦ rfl⟩⟩

/-- On a pure $k$-dimensional simplicial complex in a $k$-dimensional real normed space with a
single facet $\mathcal{F}_k(\Delta) = \{\sigma\}$, `facetPolyLM` induces an $\mathbb{R}$-linear
isomorphism $S^r_d(\Delta) \simeq_{\mathbb{R}} \mathbb{P}_d(E)$. -/
noncomputable def splineSpaceEquivOfFacetsEqSingleton
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hfacets : Δ.facets = {σ}) (r d : ℕ) :
    Δ.splineSpace r d ≃ₗ[ℝ] Module.polyFunSubmodule E d where
  toFun f := Δ.facetPolyLM hpure hdim r d f ⟨σ, by simp [hfacets]⟩
  map_add' f₁ f₂ := by simp
  map_smul' c f := by simp
  invFun p := ⟨fun x ↦ p.val x.val, restrict_mem_splineSpace Δ r p⟩
  left_inv f := by
    ext x
    have hxσ : (x : E) ∈ convexHull ℝ (σ : Set E) := by
      simpa [hfacets] using (Δ.space_eq_biUnion_facets hpure).subset x.property
    exact Δ.facetPoly_apply_of_mem_convexHull hpure hdim f ⟨σ, by simp [hfacets]⟩ x hxσ
  right_inv p := (Δ.eq_facetPoly_of_eqOn hpure hdim
    ⟨fun x ↦ p.val x.val, restrict_mem_splineSpace Δ r p⟩ ⟨σ, by simp [hfacets]⟩ fun _ _ ↦ rfl).symm

theorem splineSpaceEquivOfFacetsEqSingleton_def
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hfacets : Δ.facets = {σ}) (r d : ℕ) :
    ⇑(Δ.splineSpaceEquivOfFacetsEqSingleton hpure hdim hfacets r d) =
      fun f ↦ Δ.facetPolyLM hpure hdim r d f ⟨σ, by simp [hfacets]⟩ := by
  ext f; simp [splineSpaceEquivOfFacetsEqSingleton]

@[simp, grind =]
theorem splineSpaceEquivOfFacetsEqSingleton_apply
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hfacets : Δ.facets = {σ}) (r d : ℕ) (f : Δ.splineSpace r d) :
    Δ.splineSpaceEquivOfFacetsEqSingleton hpure hdim hfacets r d f =
      Δ.facetPoly hpure hdim f ⟨σ, by simp [hfacets]⟩ := by
  simp [splineSpaceEquivOfFacetsEqSingleton]

@[simp, grind =]
theorem splineSpaceEquivOfFacetsEqSingleton_symm_apply
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hfacets : Δ.facets = {σ}) (r d : ℕ)
    (p : Module.polyFunSubmodule E d) (x : Δ.space) :
    ((Δ.splineSpaceEquivOfFacetsEqSingleton hpure hdim hfacets r d).symm p).val x =
        p.val x.val := by
  simp [splineSpaceEquivOfFacetsEqSingleton]

/-- On a pure $k$-dimensional complex in a $k$-dimensional space with a single facet
$\mathcal{F}_k(\Delta) = \{\sigma\}$, the spline space $S^r_d(\Delta)$ has dimension
$\binom{d + k}{k}$. -/
theorem finrank_splineSpace_of_facets_eq_singleton
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {σ : Finset E} (hfacets : Δ.facets = {σ}) (r d : ℕ) :
    Module.finrank ℝ (Δ.splineSpace r d) = (d + k).choose k := by
  rw [(Δ.splineSpaceEquivOfFacetsEqSingleton hpure hdim hfacets r d).finrank_eq,
    Module.finrank_polyFunSubmodule, hdim, add_comm k d, Nat.choose_symm_add]

/-- On any pure $k$-dimensional complex whose facets are nonempty and share a common point
$x_0 \in \bigcap_{\sigma \in \mathcal{F}_k(\Delta)} \mathrm{conv}(\sigma)$, evaluation at $x_0$
induces an $\mathbb{R}$-linear isomorphism $S^r_0(\Delta) \simeq_{\mathbb{R}} \mathbb{R}$. -/
noncomputable def splineSpaceZeroEquivOfCommonPoint
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hne : Δ.facets.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ σ ∈ Δ.facets, convexHull ℝ (σ : Set E)) (r : ℕ) :
    Δ.splineSpace r 0 ≃ₗ[ℝ] ℝ where
  toFun f := f.val ⟨x₀, by
    obtain ⟨σ₀, hσ₀⟩ := hne; exact Δ.convexHull_subset_space hσ₀.1 (mem_iInter₂.mp hx₀ σ₀ hσ₀)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun _ ↦ c, restrict_mem_splineSpace Δ r
    ⟨Function.const E c, Module.mem_polyFunSubmodule_zero_iff.mpr ⟨c, rfl⟩⟩⟩
  left_inv f := by
    ext x
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp ((Δ.space_eq_biUnion_facets hpure).subset x.property)
    obtain ⟨p, hp, hfp⟩ := f.property.2 σ hσ
    obtain ⟨c, rfl⟩ := Module.mem_polyFunSubmodule_zero_iff.mp hp
    have hx₀s : x₀ ∈ Δ.space := by
      obtain ⟨σ₀, hσ₀⟩ := hne; exact Δ.convexHull_subset_space hσ₀.1 (mem_iInter₂.mp hx₀ σ₀ hσ₀)
    exact (hfp ⟨x₀, hx₀s⟩ (mem_iInter₂.mp hx₀ σ hσ)).trans (hfp x hxσ).symm
  right_inv _ := rfl

theorem splineSpaceZeroEquivOfCommonPoint_def
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hne : Δ.facets.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ σ ∈ Δ.facets, convexHull ℝ (σ : Set E)) (r : ℕ) :
    ⇑(Δ.splineSpaceZeroEquivOfCommonPoint hpure hne hx₀ r) = fun f ↦ f.val ⟨x₀, by
      obtain ⟨σ₀, hσ₀⟩ := hne
      exact Δ.convexHull_subset_space hσ₀.1 (mem_iInter₂.mp hx₀ σ₀ hσ₀)⟩ := by
  ext f; simp [splineSpaceZeroEquivOfCommonPoint]

@[simp, grind =]
theorem splineSpaceZeroEquivOfCommonPoint_apply
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hne : Δ.facets.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ σ ∈ Δ.facets, convexHull ℝ (σ : Set E)) (r : ℕ) (f : Δ.splineSpace r 0) :
    Δ.splineSpaceZeroEquivOfCommonPoint hpure hne hx₀ r f = f.val ⟨x₀, by
      obtain ⟨σ₀, hσ₀⟩ := hne
      exact Δ.convexHull_subset_space hσ₀.1 (mem_iInter₂.mp hx₀ σ₀ hσ₀)⟩ := by
  simp [splineSpaceZeroEquivOfCommonPoint]

@[simp, grind =]
theorem splineSpaceZeroEquivOfCommonPoint_symm_apply
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hne : Δ.facets.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ σ ∈ Δ.facets, convexHull ℝ (σ : Set E)) (r : ℕ) (c : ℝ) (x : Δ.space) :
    ((Δ.splineSpaceZeroEquivOfCommonPoint hpure hne hx₀ r).symm c).val x = c := by
  simp [splineSpaceZeroEquivOfCommonPoint]

/-- On any pure $k$-dimensional complex whose facets are nonempty and share a common point
$x_0 \in \bigcap_{\sigma \in \mathcal{F}_k(\Delta)} \mathrm{conv}(\sigma)$, the degree-zero spline
space $S^r_0(\Delta)$ consists of global constants and has dimension $1$. -/
theorem finrank_splineSpace_zero_of_common_point
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hne : Δ.facets.Nonempty) {x₀ : E}
    (hx₀ : x₀ ∈ ⋂ σ ∈ Δ.facets, convexHull ℝ (σ : Set E)) (r : ℕ) :
    Module.finrank ℝ (Δ.splineSpace r 0) = 1 := by
  rw [(Δ.splineSpaceZeroEquivOfCommonPoint hpure hne hx₀ r).finrank_eq, Module.finrank_self]

end Benchmarks
end Geometry.SimplicialComplex
