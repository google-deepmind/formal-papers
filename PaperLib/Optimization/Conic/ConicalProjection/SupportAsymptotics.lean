module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lower Support Functions, Bounded Epigraphs, and Asymptotic Conical Projections

This module develops lower support functions on real inner product spaces, $L^2$-product epigraphs
and bounded epigraph truncations, and asymptotic convergence of inner products along metric
projections onto shifted rays $x_0 \mp \tau c$ as $\tau \to \infty$:

1. **Lower support functions**: `PaperLib.Optimization.lowerSupportFun` defined via
   `sInf ((fun x ↦ inner ℝ x c) '' X)`, order bounds, attainment on nonempty compact sets
   (`PaperLib.Optimization.exists_mem_inner_eq_lowerSupportFun`), positive homogeneity,
   superadditivity, and reflection `PaperLib.Optimization.lowerSupportFun_neg_eq_neg_sSup`.
2. **Epigraphs and bounded epigraph truncations in $L^2$ product spaces**:
   `PaperLib.Optimization.restrictedEpigraph` and `PaperLib.Optimization.boundedEpigraphSet` on
   `WithLp 2 (E × ℝ)`, closedness (`PaperLib.Optimization.isClosed_restrictedEpigraph`,
   `PaperLib.Optimization.isClosed_boundedEpigraphSet`), boundedness
   (`PaperLib.Optimization.isBounded_boundedEpigraphSet`), finite-dimensional compactness
   (`PaperLib.Optimization.isCompact_boundedEpigraphSet`), convexity preservation, and exact
   vertical support-function identities
   `PaperLib.Optimization.lowerSupportFun_restrictedEpigraph_eq` and
   `PaperLib.Optimization.lowerSupportFun_boundedEpigraphSet_eq`.
3. **Asymptotic support-function projection convergence**: quantitative $O(1/\tau)$ upper error
   estimate `PaperLib.Optimization.inner_nearestPts_sub_smul_le`, convergence for arbitrary
   nearest-point selectors `PaperLib.Optimization.tendsto_inner_nearestPts_sub_smul`, and
   Hilbert-projection ray limits `PaperLib.Optimization.tendsto_inner_hilbertProjection_sub_smul`
   and `PaperLib.Optimization.tendsto_inner_hilbertProjection_add_smul`, together with the
   epigraphic minimizer-value limit
   `PaperLib.Optimization.tendsto_snd_hilbertProjection_boundedEpigraphSet`.

## Main definitions

- `PaperLib.Optimization.lowerSupportFun`: lower support function of a set in a real inner product
  space.
- `PaperLib.Optimization.restrictedEpigraph`: restricted epigraph of a real-valued function in
  `WithLp 2 (E × ℝ)`.
- `PaperLib.Optimization.boundedEpigraphSet`: upper-truncated epigraph of a real-valued function in
  `WithLp 2 (E × ℝ)`.

## Main results

- `PaperLib.Optimization.lowerSupportFun_def`,
  `PaperLib.Optimization.bddBelow_inner_image_of_isBounded`,
  `PaperLib.Optimization.lowerSupportFun_le`,
  `PaperLib.Optimization.lowerSupportFun_le_of_isBounded`,
  `PaperLib.Optimization.le_lowerSupportFun`,
  `PaperLib.Optimization.lowerSupportFun_empty`,
  `PaperLib.Optimization.lowerSupportFun_singleton`,
  `PaperLib.Optimization.lowerSupportFun_mono`,
  `PaperLib.Optimization.exists_mem_inner_eq_lowerSupportFun`,
  `PaperLib.Optimization.lowerSupportFun_smul_of_nonneg`,
  `PaperLib.Optimization.lowerSupportFun_neg_eq_neg_sSup`,
  `PaperLib.Optimization.lowerSupportFun_add_le`.
- `PaperLib.Optimization.restrictedEpigraph_def`,
  `PaperLib.Optimization.mem_restrictedEpigraph_iff`,
  `PaperLib.Optimization.toLp_mem_restrictedEpigraph_iff`,
  `PaperLib.Optimization.self_mem_restrictedEpigraph`,
  `PaperLib.Optimization.isClosed_restrictedEpigraph`,
  `PaperLib.Optimization.convex_restrictedEpigraph`,
  `PaperLib.Optimization.boundedEpigraphSet_def`,
  `PaperLib.Optimization.mem_boundedEpigraphSet_iff`,
  `PaperLib.Optimization.toLp_mem_boundedEpigraphSet_iff`,
  `PaperLib.Optimization.boundedEpigraphSet_subset_restrictedEpigraph`,
  `PaperLib.Optimization.isClosed_boundedEpigraphSet`,
  `PaperLib.Optimization.isBounded_boundedEpigraphSet`,
  `PaperLib.Optimization.isCompact_boundedEpigraphSet`,
  `PaperLib.Optimization.convex_boundedEpigraphSet`,
  `PaperLib.Optimization.lowerSupportFun_restrictedEpigraph_eq`,
  `PaperLib.Optimization.lowerSupportFun_boundedEpigraphSet_eq`.
- `PaperLib.Optimization.inner_nearestPts_sub_smul_le`,
  `PaperLib.Optimization.tendsto_inner_nearestPts_sub_smul`,
  `PaperLib.Optimization.hilbertProjection_mem_nearestPts`,
  `PaperLib.Optimization.tendsto_inner_hilbertProjection_sub_smul`,
  `PaperLib.Optimization.tendsto_inner_hilbertProjection_add_smul`,
  `PaperLib.Optimization.tendsto_snd_hilbertProjection_boundedEpigraphSet`.

## References

- Clovis C. Gonzaga, *Conical projection algorithms for linear programming*, Mathematical
  Programming 43 (1989), no. 1–3, 151–173. DOI: `10.1007/bf01582287`.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017.
  DOI: `10.1007/978-3-319-48311-5`, ISBN: `978-3-319-48310-8`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton
  University Press, Princeton, NJ, 1970.
  DOI: `10.1515/9781400873173`, ISBN: `0-691-08069-0`.
- Jean-Baptiste Hiriart-Urruty and Claude Lemaréchal, *Fundamentals of Convex Analysis*,
  Springer, Berlin, Heidelberg, 2001.
  DOI: `10.1007/978-3-642-56468-0`, ISBN: `9783540422051`.
* Evgeni Nurminski, Roman Tarasov, *Linear Optimization by Conical Projection*, arXiv:2309.03361
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace PaperLib.Optimization

/-! ### Lower Support Functions -/

section LowerSupportFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The lower support function of a set `X : Set E` at `c : E`, defined as
`sInf ((fun x ↦ inner ℝ x c) '' X)`. -/
@[expose] noncomputable def lowerSupportFun (X : Set E) (c : E) : ℝ :=
  sInf ((fun x ↦ inner ℝ x c) '' X)

/-- Definitional unfolding of `PaperLib.Optimization.lowerSupportFun`. -/
theorem lowerSupportFun_def (X : Set E) (c : E) :
    lowerSupportFun X c = sInf ((fun x ↦ inner ℝ x c) '' X) :=
  rfl

/-- For any bounded set `X : Set E` and direction `c : E`, the inner-product image
`(fun x ↦ inner ℝ x c) '' X` is bounded below. -/
theorem bddBelow_inner_image_of_isBounded {X : Set E} (hb : Bornology.IsBounded X) (c : E) :
    BddBelow ((fun x ↦ inner ℝ x c) '' X) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hb
  refine ⟨-(R * ‖c‖), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hcs : -(‖x‖ * ‖c‖) ≤ inner ℝ x c := (abs_le.1 (abs_real_inner_le_norm x c)).1
  nlinarith [norm_nonneg c]

/-- If `(fun x ↦ inner ℝ x c) '' X` is bounded below, then `lowerSupportFun X c ≤ inner ℝ x c`
for every `x ∈ X`. -/
theorem lowerSupportFun_le {X : Set E} {c : E}
    (hbdd : BddBelow ((fun x ↦ inner ℝ x c) '' X)) {x : E} (hx : x ∈ X) :
    lowerSupportFun X c ≤ inner ℝ x c :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- If `X : Set E` is bounded, then `lowerSupportFun X c ≤ inner ℝ x c` for every `x ∈ X`. -/
theorem lowerSupportFun_le_of_isBounded {X : Set E} (hb : Bornology.IsBounded X) (c : E)
    {x : E} (hx : x ∈ X) :
    lowerSupportFun X c ≤ inner ℝ x c :=
  lowerSupportFun_le (bddBelow_inner_image_of_isBounded hb c) hx

/-- If `X` is nonempty and `r ≤ inner ℝ x c` for every `x ∈ X`, then
`r ≤ lowerSupportFun X c`. -/
theorem le_lowerSupportFun {X : Set E} {c : E} (hne : X.Nonempty) {r : ℝ}
    (hr : ∀ x ∈ X, r ≤ inner ℝ x c) :
    r ≤ lowerSupportFun X c :=
  le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hr x hx)

/-- The lower support function of the empty set is `0`. -/
@[simp]
theorem lowerSupportFun_empty (c : E) : lowerSupportFun (∅ : Set E) c = 0 := by
  simp [lowerSupportFun_def]

/-- The lower support function of a singleton `{x}` at `c` is `inner ℝ x c`. -/
@[simp]
theorem lowerSupportFun_singleton (x c : E) : lowerSupportFun ({x} : Set E) c = inner ℝ x c := by
  simp [lowerSupportFun_def]

/-- Antitonicity of `PaperLib.Optimization.lowerSupportFun` with respect to set inclusion when the
smaller set is nonempty and the larger set has bounded-below inner products with `c`. -/
theorem lowerSupportFun_mono {X₁ X₂ : Set E} {c : E} (hne₁ : X₁.Nonempty)
    (hbdd₂ : BddBelow ((fun x ↦ inner ℝ x c) '' X₂)) (hsub : X₁ ⊆ X₂) :
    lowerSupportFun X₂ c ≤ lowerSupportFun X₁ c :=
  le_lowerSupportFun hne₁ fun _ hx ↦ lowerSupportFun_le hbdd₂ (hsub hx)

/-- On any nonempty compact subset `X` of a real inner product space, `lowerSupportFun X c` is
attained at some `x ∈ X`. -/
theorem exists_mem_inner_eq_lowerSupportFun {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (c : E) :
    ∃ x ∈ X, inner ℝ x c = lowerSupportFun X c := by
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  exact ⟨x, hx, le_antisymm (le_lowerSupportFun hne fun y hy ↦ hmin hy)
    (lowerSupportFun_le_of_isBounded hcomp.isBounded c hx)⟩

/-- Positive homogeneity of `PaperLib.Optimization.lowerSupportFun`: for `0 ≤ t`,
`lowerSupportFun X (t • c) = t * lowerSupportFun X c`. -/
theorem lowerSupportFun_smul_of_nonneg (X : Set E) (c : E) {t : ℝ} (ht : 0 ≤ t) :
    lowerSupportFun X (t • c) = t * lowerSupportFun X c := by
  have himg : (fun x : E ↦ inner ℝ x (t • c)) '' X =
      t • ((fun x : E ↦ inner ℝ x c) '' X) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, inner_smul_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inner ℝ x c, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [lowerSupportFun_def, lowerSupportFun_def, himg, Real.sInf_smul_of_nonneg ht, smul_eq_mul]

/-- Reflection identity relating `PaperLib.Optimization.lowerSupportFun` at `-c` to the upper
support function at `c`: `lowerSupportFun X (-c) = -sSup ((fun x ↦ inner ℝ x c) '' X)`. -/
theorem lowerSupportFun_neg_eq_neg_sSup (X : Set E) (c : E) :
    lowerSupportFun X (-c) = -sSup ((fun x ↦ inner ℝ x c) '' X) := by
  have himg : (fun x : E ↦ inner ℝ x (-c)) '' X =
      -((fun x : E ↦ inner ℝ x c) '' X) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, inner_neg_right, neg_eq_iff_eq_neg]
  rw [lowerSupportFun_def, himg, Real.sInf_neg]

/-- Superadditivity of `PaperLib.Optimization.lowerSupportFun` on nonempty bounded sets. -/
theorem lowerSupportFun_add_le {X : Set E} (hne : X.Nonempty) (hb : Bornology.IsBounded X)
    (c₁ c₂ : E) :
    lowerSupportFun X c₁ + lowerSupportFun X c₂ ≤ lowerSupportFun X (c₁ + c₂) :=
  le_lowerSupportFun hne fun x hx ↦ by
    rw [inner_add_right]
    exact add_le_add (lowerSupportFun_le_of_isBounded hb c₁ hx)
      (lowerSupportFun_le_of_isBounded hb c₂ hx)

end LowerSupportFun

/-! ### Epigraphs and Bounded Epigraphs in `L²` Product Spaces -/

section Epigraphs

/-- Restricted epigraph `{p : WithLp 2 (E × ℝ) | p.fst ∈ X ∧ f p.fst ≤ p.snd}` of `f : E → ℝ`
over `X : Set E` inside the $L^2$ product space `WithLp 2 (E × ℝ)`. -/
@[expose] def restrictedEpigraph {E : Type*} (X : Set E) (f : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | p.fst ∈ X ∧ f p.fst ≤ p.snd}

/-- Definitional unfolding of `PaperLib.Optimization.restrictedEpigraph`. -/
theorem restrictedEpigraph_def {E : Type*} (X : Set E) (f : E → ℝ) :
    restrictedEpigraph X f = {p | p.fst ∈ X ∧ f p.fst ≤ p.snd} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.restrictedEpigraph`. -/
@[grind =]
theorem mem_restrictedEpigraph_iff {E : Type*} {X : Set E} {f : E → ℝ}
    {p : WithLp 2 (E × ℝ)} :
    p ∈ restrictedEpigraph X f ↔ p.fst ∈ X ∧ f p.fst ≤ p.snd :=
  Iff.rfl

/-- Membership characterization for `WithLp.toLp 2 (x, t)` in
`PaperLib.Optimization.restrictedEpigraph`. -/
theorem toLp_mem_restrictedEpigraph_iff {E : Type*} {X : Set E} {f : E → ℝ} {x : E} {t : ℝ} :
    WithLp.toLp 2 (x, t) ∈ restrictedEpigraph X f ↔ x ∈ X ∧ f x ≤ t :=
  Iff.rfl

/-- Every graph point `WithLp.toLp 2 (x, f x)` with `x ∈ X` belongs to
`restrictedEpigraph X f`. -/
theorem self_mem_restrictedEpigraph {E : Type*} {X : Set E} {f : E → ℝ} {x : E} (hx : x ∈ X) :
    WithLp.toLp 2 (x, f x) ∈ restrictedEpigraph X f :=
  ⟨hx, le_rfl⟩

/-- Upper-bounded epigraph `{p : WithLp 2 (E × ℝ) | p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ u}`
of `f : E → ℝ` over `X : Set E` with ceiling `u : ℝ`. -/
@[expose] def boundedEpigraphSet {E : Type*} (X : Set E) (f : E → ℝ) (u : ℝ) :
    Set (WithLp 2 (E × ℝ)) :=
  {p | p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ u}

/-- Definitional unfolding of `PaperLib.Optimization.boundedEpigraphSet`. -/
theorem boundedEpigraphSet_def {E : Type*} (X : Set E) (f : E → ℝ) (u : ℝ) :
    boundedEpigraphSet X f u = {p | p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ u} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.boundedEpigraphSet`. -/
@[grind =]
theorem mem_boundedEpigraphSet_iff {E : Type*} {X : Set E} {f : E → ℝ} {u : ℝ}
    {p : WithLp 2 (E × ℝ)} :
    p ∈ boundedEpigraphSet X f u ↔ p.fst ∈ X ∧ f p.fst ≤ p.snd ∧ p.snd ≤ u :=
  Iff.rfl

/-- Membership characterization for `WithLp.toLp 2 (x, t)` in
`PaperLib.Optimization.boundedEpigraphSet`. -/
theorem toLp_mem_boundedEpigraphSet_iff {E : Type*} {X : Set E} {f : E → ℝ} {u : ℝ}
    {x : E} {t : ℝ} :
    WithLp.toLp 2 (x, t) ∈ boundedEpigraphSet X f u ↔ x ∈ X ∧ f x ≤ t ∧ t ≤ u :=
  Iff.rfl

/-- Every bounded epigraph `boundedEpigraphSet X f u` is contained in
`restrictedEpigraph X f`. -/
theorem boundedEpigraphSet_subset_restrictedEpigraph {E : Type*} (X : Set E) (f : E → ℝ)
    (u : ℝ) :
    boundedEpigraphSet X f u ⊆ restrictedEpigraph X f :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- If `X` is closed and `f` is continuous on `X`, then `restrictedEpigraph X f` is closed in
`WithLp 2 (E × ℝ)`. -/
theorem isClosed_restrictedEpigraph {E : Type*} [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} (hX : IsClosed X) (hf : ContinuousOn f X) :
    IsClosed (restrictedEpigraph X f) := by
  have hfst : Continuous (@WithLp.fst 2 E ℝ) := @WithLp.continuous_fst 2 E ℝ _ _
  have hsnd : Continuous (@WithLp.snd 2 E ℝ) := @WithLp.continuous_snd 2 E ℝ _ _
  have hpre : IsClosed ((@WithLp.fst 2 E ℝ) ⁻¹' X) := hX.preimage hfst
  have hdiff : ContinuousOn (fun p : WithLp 2 (E × ℝ) ↦ f p.fst - p.snd)
      ((@WithLp.fst 2 E ℝ) ⁻¹' X) :=
    (hf.comp hfst.continuousOn (fun _ hp ↦ hp)).sub hsnd.continuousOn
  have heq : restrictedEpigraph X f =
      ((@WithLp.fst 2 E ℝ) ⁻¹' X) ∩
        (fun p : WithLp 2 (E × ℝ) ↦ f p.fst - p.snd) ⁻¹' Set.Iic 0 := by
    ext p
    simp [mem_restrictedEpigraph_iff]
  rw [heq]
  exact hdiff.preimage_isClosed_of_isClosed hpre isClosed_Iic

/-- If `X` is closed and `f` is continuous on `X`, then `boundedEpigraphSet X f u` is closed in
`WithLp 2 (E × ℝ)`. -/
theorem isClosed_boundedEpigraphSet {E : Type*} [TopologicalSpace E] {X : Set E}
    {f : E → ℝ} (hX : IsClosed X) (hf : ContinuousOn f X) (u : ℝ) :
    IsClosed (boundedEpigraphSet X f u) := by
  have hsnd : Continuous (@WithLp.snd 2 E ℝ) := @WithLp.continuous_snd 2 E ℝ _ _
  have heq : boundedEpigraphSet X f u =
      restrictedEpigraph X f ∩ ((@WithLp.snd 2 E ℝ) ⁻¹' Set.Iic u) := by
    ext p
    simp [mem_boundedEpigraphSet_iff, mem_restrictedEpigraph_iff, and_assoc]
  rw [heq]
  exact (isClosed_restrictedEpigraph hX hf).inter (isClosed_Iic.preimage hsnd)

/-- If `X` is bounded and `f '' X` is bounded below, then `boundedEpigraphSet X f u` is bounded
in `WithLp 2 (E × ℝ)`. -/
theorem isBounded_boundedEpigraphSet {E : Type*} [PseudoMetricSpace E] {X : Set E}
    {f : E → ℝ} (hX : Bornology.IsBounded X) (hf : BddBelow (f '' X)) (u : ℝ) :
    Bornology.IsBounded (boundedEpigraphSet X f u) := by
  obtain ⟨m, hm⟩ := hf
  have hbox : Bornology.IsBounded (WithLp.toLp 2 '' (X ×ˢ Set.Icc m u)) :=
    (WithLp.prod_lipschitzWith_toLp 2 E ℝ).isBounded_image (hX.prod (Metric.isBounded_Icc m u))
  refine hbox.subset fun p hp ↦ ?_
  rw [mem_boundedEpigraphSet_iff] at hp
  exact ⟨(p.fst, p.snd), ⟨hp.1, (hm ⟨p.fst, hp.1, rfl⟩).trans hp.2.1, hp.2.2⟩,
    WithLp.toLp_ofLp 2 p⟩

/-- In a finite-dimensional real normed space, if `X` is compact and `f` is continuous on `X`,
then `boundedEpigraphSet X f u` is compact in `WithLp 2 (E × ℝ)`. -/
theorem isCompact_boundedEpigraphSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {f : E → ℝ} (hX : IsCompact X)
    (hf : ContinuousOn f X) (u : ℝ) :
    IsCompact (boundedEpigraphSet X f u) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_boundedEpigraphSet hX.isClosed hf u)
    (isBounded_boundedEpigraphSet hX.isBounded (hX.image_of_continuousOn hf).bddBelow u)

/-- If `f` is convex on a convex set `X`, then `restrictedEpigraph X f` is convex in
`WithLp 2 (E × ℝ)`. -/
theorem convex_restrictedEpigraph {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ X f) :
    Convex ℝ (restrictedEpigraph X f) := by
  intro p hp q hq a b ha hb hab
  rw [mem_restrictedEpigraph_iff] at hp hq ⊢
  refine ⟨hf.1 hp.1 hq.1 ha hb hab, ?_⟩
  have hconv : f (a • p.fst + b • q.fst) ≤ a * f p.fst + b * f q.fst :=
    hf.2 hp.1 hq.1 ha hb hab
  have hlin : a * f p.fst + b * f q.fst ≤ a * p.snd + b * q.snd :=
    add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
  simpa [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul] using
    hconv.trans hlin

/-- If `f` is convex on a convex set `X`, then `boundedEpigraphSet X f u` is convex in
`WithLp 2 (E × ℝ)`. -/
theorem convex_boundedEpigraphSet {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ X f) (u : ℝ) :
    Convex ℝ (boundedEpigraphSet X f u) := by
  intro p hp q hq a b ha hb hab
  have hepi := convex_restrictedEpigraph hf
    (boundedEpigraphSet_subset_restrictedEpigraph X f u hp)
    (boundedEpigraphSet_subset_restrictedEpigraph X f u hq) ha hb hab
  rw [mem_restrictedEpigraph_iff] at hepi
  refine ⟨hepi.1, hepi.2, ?_⟩
  have hle : a * p.snd + b * q.snd ≤ a * u + b * u :=
    add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb)
  have hu : a * u + b * u = u := by
    calc a * u + b * u = (a + b) * u := by ring
      _ = u := by rw [hab, one_mul]
  simpa [WithLp.add_snd, WithLp.smul_snd, smul_eq_mul] using hle.trans_eq hu

private lemma sInf_eq_of_le_exists {S₁ S₂ : Set ℝ}
    (h12 : ∀ t ∈ S₁, ∃ y ∈ S₂, y ≤ t) (h21 : ∀ y ∈ S₂, ∃ t ∈ S₁, t ≤ y) :
    sInf S₁ = sInf S₂ := by
  by_cases hne₁ : S₁.Nonempty
  · obtain ⟨t₀, ht₀⟩ := id hne₁
    obtain ⟨y₀, hy₀, _⟩ := h12 t₀ ht₀
    have hne₂ : S₂.Nonempty := ⟨y₀, hy₀⟩
    have hbdd_iff : BddBelow S₁ ↔ BddBelow S₂ := by
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun y hy ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun t ht ↦ ?_⟩⟩
      · obtain ⟨t, ht, hty⟩ := h21 y hy
        exact (hm ht).trans hty
      · obtain ⟨y, hy, hyt⟩ := h12 t ht
        exact (hm hy).trans hyt
    by_cases hb₁ : BddBelow S₁
    · have hb₂ : BddBelow S₂ := hbdd_iff.1 hb₁
      refine le_antisymm ?_ ?_
      · refine le_csInf hne₂ fun y hy ↦ ?_
        obtain ⟨t, ht, hty⟩ := h21 y hy
        exact (csInf_le hb₁ ht).trans hty
      · refine le_csInf hne₁ fun t ht ↦ ?_
        obtain ⟨y, hy, hyt⟩ := h12 t ht
        exact (csInf_le hb₂ hy).trans hyt
    · have hb₂ : ¬BddBelow S₂ := fun h ↦ hb₁ (hbdd_iff.2 h)
      rw [Real.sInf_of_not_bddBelow hb₁, Real.sInf_of_not_bddBelow hb₂]
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    subst hne₁
    have h₂ : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
      obtain ⟨_, ht, _⟩ := h21 y hy
      exact ht
    rw [h₂]

private lemma inner_prodLp_zero_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : WithLp 2 (E × ℝ)) :
    inner ℝ p (WithLp.toLp 2 ((0 : E), (1 : ℝ))) = p.snd := by
  simp [WithLp.prod_inner_apply]

/-- Evaluating the lower support function of `restrictedEpigraph X f` along the vertical direction
`(0, 1)` recovers `sInf (f '' X)`. -/
theorem lowerSupportFun_restrictedEpigraph_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (f : E → ℝ) :
    lowerSupportFun (restrictedEpigraph X f) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) =
      sInf (f '' X) := by
  rw [lowerSupportFun_def]
  refine sInf_eq_of_le_exists ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_restrictedEpigraph_iff] at hp
    exact ⟨f p.fst, ⟨p.fst, hp.1, rfl⟩,
      hp.2.trans_eq (inner_prodLp_zero_one p).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨WithLp.toLp 2 (x, f x), self_mem_restrictedEpigraph hx,
      inner_prodLp_zero_one (WithLp.toLp 2 (x, f x))⟩, le_rfl⟩

/-- Evaluating the lower support function of `boundedEpigraphSet X f u` along `(0, 1)` recovers
`sInf (f '' X)` whenever `u` majorizes `f x₀` at some `x₀ ∈ X`. -/
theorem lowerSupportFun_boundedEpigraphSet_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f : E → ℝ} {u : ℝ}
    (hu : ∃ x₀ ∈ X, f x₀ ≤ u) :
    lowerSupportFun (boundedEpigraphSet X f u) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) =
      sInf (f '' X) := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hu
  rw [lowerSupportFun_def]
  refine sInf_eq_of_le_exists ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_boundedEpigraphSet_iff] at hp
    exact ⟨f p.fst, ⟨p.fst, hp.1, rfl⟩,
      hp.2.1.trans_eq (inner_prodLp_zero_one p).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt (f x) u with hfx | hfx
    · exact ⟨f x, ⟨WithLp.toLp 2 (x, f x), ⟨hx, le_rfl, hfx⟩,
        inner_prodLp_zero_one (WithLp.toLp 2 (x, f x))⟩, le_rfl⟩
    · exact ⟨f x₀, ⟨WithLp.toLp 2 (x₀, f x₀), ⟨hx₀, le_rfl, hfx₀⟩,
        inner_prodLp_zero_one (WithLp.toLp 2 (x₀, f x₀))⟩, hfx₀.trans hfx.le⟩

end Epigraphs

/-! ### Asymptotic Support-Function Projection Convergence -/

section SupportAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_smul_sub_sq (x0 c w : E) (τ : ℝ) :
    ‖(x0 - τ • c) - w‖ ^ 2 =
      ‖x0 - w‖ ^ 2 - 2 * τ * inner ℝ x0 c + 2 * τ * inner ℝ w c + τ ^ 2 * ‖c‖ ^ 2 := by
  have hvec : (x0 - τ • c) - w = (x0 - w) - τ • c := by abel
  rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, inner_sub_left]
  ring

/-- Quantitative $O(1/\tau)$ upper bound on `inner ℝ y c` for any nearest point
`y ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)` relative to any feasible reference point
`xStar ∈ X` (in particular, a minimizer of `inner ℝ · c` on `X`). -/
theorem inner_nearestPts_sub_smul_le {X : Set E} {c x0 xStar y : E} {τ : ℝ}
    (hxStar : xStar ∈ X) (hτ : 0 < τ)
    (hy : y ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)) :
    inner ℝ y c ≤ inner ℝ xStar c + ‖xStar - x0‖ ^ 2 / (2 * τ) := by
  have hdist : dist (x0 - τ • c) y ≤ dist (x0 - τ • c) xStar := hy.2 xStar hxStar
  have hsq : ‖(x0 - τ • c) - y‖ ^ 2 ≤ ‖(x0 - τ • c) - xStar‖ ^ 2 := by
    simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hdist 2
  rw [norm_sub_smul_sub_sq, norm_sub_smul_sub_sq, norm_sub_rev x0 xStar] at hsq
  have hlin : 2 * τ * inner ℝ y c ≤ 2 * τ * inner ℝ xStar c + ‖xStar - x0‖ ^ 2 := by
    have hy0 : 0 ≤ ‖x0 - y‖ ^ 2 := sq_nonneg _
    linarith
  have h2τ : 0 < 2 * τ := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ h2τ]
  linarith

/-- For any nonempty compact set `X : Set E` and any selector `P : ℝ → E` satisfying
`P τ ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)` eventually as `τ → ∞`,
`inner ℝ (P τ) c` converges to `lowerSupportFun X c`. -/
theorem tendsto_inner_nearestPts_sub_smul {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (x0 c : E) (P : ℝ → E)
    (hP : ∀ᶠ τ in Filter.atTop, P τ ∈ VariationalAnalysis.nearestPts X (x0 - τ • c)) :
    Filter.Tendsto (fun τ ↦ inner ℝ (P τ) c) Filter.atTop (nhds (lowerSupportFun X c)) := by
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := exists_mem_inner_eq_lowerSupportFun hne hcomp c
  let g : ℝ → ℝ := fun τ ↦ inner ℝ xStar c + ‖xStar - x0‖ ^ 2 / (2 * τ)
  have hdiv : Filter.Tendsto (fun τ : ℝ ↦ ‖xStar - x0‖ ^ 2 / (2 * τ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hg : Filter.Tendsto g Filter.atTop (nhds (lowerSupportFun X c)) := by
    have hadd := tendsto_const_nhds (x := inner ℝ xStar c) |>.add hdiv
    simpa [g, hxStar_eq] using hadd
  have hlo : ∀ᶠ τ in Filter.atTop, lowerSupportFun X c ≤ inner ℝ (P τ) c := by
    filter_upwards [hP] with τ hPτ
    exact lowerSupportFun_le_of_isBounded hcomp.isBounded c
      (VariationalAnalysis.nearestPts_subset X _ hPτ)
  have hhi : ∀ᶠ τ in Filter.atTop, inner ℝ (P τ) c ≤ g τ := by
    filter_upwards [hP, Filter.eventually_gt_atTop (0 : ℝ)] with τ hPτ hτ
    exact inner_nearestPts_sub_smul_le hxStar hτ hPτ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg hlo hhi

/-- Every `GameTheory.hilbertProjection` onto a nonempty complete convex set `K` belongs to
`VariationalAnalysis.nearestPts K z`. -/
theorem hilbertProjection_mem_nearestPts {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) :
    GameTheory.hilbertProjection K hne hcomp hconv z ∈ VariationalAnalysis.nearestPts K z := by
  refine (VariationalAnalysis.mem_nearestPts_iff).2
    ⟨GameTheory.hilbertProjection_mem K hne hcomp hconv z, fun w hw ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, GameTheory.norm_sub_hilbertProjection_eq_iInf K hne hcomp hconv z]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : K)

/-- For any nonempty compact convex set `X : Set E`, the inner product of the Hilbert projection
of `x0 - τ • c` onto `X` with `c` converges to `lowerSupportFun X c` as `τ → ∞`. -/
theorem tendsto_inner_hilbertProjection_sub_smul {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (x0 c : E) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        inner ℝ (GameTheory.hilbertProjection X hne hcomp.isComplete hconv (x0 - τ • c)) c)
      Filter.atTop (nhds (lowerSupportFun X c)) :=
  tendsto_inner_nearestPts_sub_smul hne hcomp x0 c _
    (Filter.Eventually.of_forall fun τ ↦
      hilbertProjection_mem_nearestPts hne hcomp.isComplete hconv (x0 - τ • c))

/-- For any nonempty compact convex set `X : Set E`, the inner product of the Hilbert projection
of `x0 + τ • c` onto `X` with `c` converges to `sSup ((fun x ↦ inner ℝ x c) '' X)` as
`τ → ∞`. -/
theorem tendsto_inner_hilbertProjection_add_smul {X : Set E} (hne : X.Nonempty)
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (x0 c : E) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        inner ℝ (GameTheory.hilbertProjection X hne hcomp.isComplete hconv (x0 + τ • c)) c)
      Filter.atTop (nhds (sSup ((fun x ↦ inner ℝ x c) '' X))) := by
  have hsub := (tendsto_inner_hilbertProjection_sub_smul hne hcomp hconv x0 (-c)).neg
  have hfun :
      (fun τ : ℝ ↦ -inner ℝ
        (GameTheory.hilbertProjection X hne hcomp.isComplete hconv (x0 - τ • (-c))) (-c)) =
      (fun τ : ℝ ↦
        inner ℝ (GameTheory.hilbertProjection X hne hcomp.isComplete hconv (x0 + τ • c)) c) := by
    ext τ
    rw [smul_neg, sub_neg_eq_add, inner_neg_right, neg_neg]
  rw [hfun, lowerSupportFun_neg_eq_neg_sSup, neg_neg] at hsub
  exact hsub

/-- Epigraphic asymptotic minimization: projecting `(x0, t0) - τ • (0, 1)` onto a nonempty
compact convex bounded epigraph `boundedEpigraphSet X f u` yields points whose second coordinate
converges to `sInf (f '' X)` as `τ → ∞`. -/
theorem tendsto_snd_hilbertProjection_boundedEpigraphSet [FiniteDimensional ℝ E]
    {X : Set E} {f : E → ℝ} {u : ℝ} (hXcomp : IsCompact X) (hfcont : ContinuousOn f X)
    (hfconv : ConvexOn ℝ X f) (hu : ∃ x₀ ∈ X, f x₀ ≤ u)
    (p0 : WithLp 2 (E × ℝ)) :
    let K := boundedEpigraphSet X f u
    let hne : K.Nonempty := ⟨WithLp.toLp 2 (hu.choose, f hu.choose),
      ⟨hu.choose_spec.1, le_rfl, hu.choose_spec.2⟩⟩
    let hcomp : IsCompact K := isCompact_boundedEpigraphSet hXcomp hfcont u
    let hconv : Convex ℝ K := convex_boundedEpigraphSet hfconv u
    Filter.Tendsto
      (fun τ : ℝ ↦ (GameTheory.hilbertProjection K hne hcomp.isComplete hconv
        (p0 - τ • WithLp.toLp 2 ((0 : E), (1 : ℝ)))).snd)
      Filter.atTop (nhds (sInf (f '' X))) := by
  intro K hne hcomp hconv
  have hlim := tendsto_inner_hilbertProjection_sub_smul hne hcomp hconv p0
    (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
  simp_rw [inner_prodLp_zero_one] at hlim
  rwa [lowerSupportFun_boundedEpigraphSet_eq hu] at hlim

end SupportAsymptotics

end PaperLib.Optimization
