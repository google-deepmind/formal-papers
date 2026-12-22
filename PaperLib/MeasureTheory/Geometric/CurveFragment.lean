module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import PaperLib.Topology.Hyperspace.Polish
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bi-Lipschitz Curve Fragments, Density-Point Loci, Cones, and Nearest-Point Selectors

This module develops the metric, Vietoris-Hausdorff hyperspace, Polish Borel, and directional-cone
foundations of bi-Lipschitz curve fragments (`CurveFragment`), together with Borel nearest-point
selectors onto fixed and moving compact sets:

1. **Curve fragments and Polish graph hyperspace**: bi-Lipschitz $[2^{-1}, 2]$ curve fragments
   $\gamma : \mathrm{dom}(\gamma) \to X$ on nonempty compact subsets of $\mathbb{R}$, rescaled and
   post-composed constructors, isometric graph embedding into
   `TopologicalSpace.NonemptyCompacts (WithLp 2 (ℝ × X))`, closedness of the range, and the
   resulting Polish Borel space structure on `CurveFragment X`.
2. **Incidence and Lebesgue density-point loci**: closedness of the incidence set
   $A(X) = \{(x, \gamma) \in X \times \Gamma(X) \mid x \in \mathrm{im}(\gamma)\}$, continuity of
   the inverse parameter map on $A(X)$, $1$-dimensional Hausdorff finiteness and nullity bounds,
   and Borel measurability and Lebesgue full-measure properties of the density-point locus
   $\mathfrak{D}(K)$.
3. **Directional and $\xi$-separated cones**: closed directional cones $C(e, \sigma)$, bridge to
   `EuclideanGeometry.directionalCone`, $C$-curves, cone-directed curve fragments, linear
   independence, and $\xi$-separation of vectors and cones.
4. **Nearest-point Borel selectors**: Borel-measurable nearest-point projections onto fixed
   nonempty compact subsets of metric Borel spaces and onto measurable families of nonempty compact
   subsets (`NonemptyCompacts X`) in proper metric Borel spaces.

## Main declarations

- `MeasureTheory.CurveFragment`, `MeasureTheory.CurveFragment.graph`,
  `MeasureTheory.CurveFragment.isClosed_range_graph`,
  `MeasureTheory.CurveFragment.isClosedEmbedding_graph`,
  `MeasureTheory.CurveFragment.instMetricSpace`, `MeasureTheory.CurveFragment.instPolishSpace`,
  `MeasureTheory.CurveFragment.instMeasurableSpace`, `MeasureTheory.CurveFragment.instBorelSpace`:
  bi-Lipschitz $[2^{-1}, 2]$ curve fragments and their Polish Borel graph hyperspace structure.
- `MeasureTheory.CurveFragment.image`, `MeasureTheory.CurveFragment.invParam`,
  `MeasureTheory.CurveFragment.ofBiLipschitz`, `MeasureTheory.CurveFragment.compBiLipschitz`,
  `MeasureTheory.CurveFragment.hausdorffMeasure_image_lt_top`,
  `MeasureTheory.CurveFragment.hausdorffMeasure_inter_image_eq_zero`,
  `MeasureTheory.fragmentIncidence`, `MeasureTheory.isClosed_fragmentIncidence`,
  `MeasureTheory.fragmentDensitySet`, `MeasureTheory.ae_mem_fragmentDensitySet`,
  `MeasureTheory.measurableSet_fragmentDensitySet`: image, inverse parameter map, bi-Lipschitz
  constructors, Hausdorff measure bounds, incidence set $A(X)$, and density-point locus
  $\mathfrak{D}(K)$.
- `MeasureTheory.albertiCone`, `MeasureTheory.albertiCone_eq_directionalCone`,
  `MeasureTheory.IsConeCurve`, `MeasureTheory.CurveFragment.InConeDirection`,
  `MeasureTheory.AreIndependentCones`, `MeasureTheory.AreXiSeparatedVectors`,
  `MeasureTheory.AreXiSeparatedCones`,
  `MeasureTheory.AreXiSeparatedCones.areIndependentCones`: directional cones $C(e, \sigma)$,
  cone-directed curve fragments, linear independence, and $\xi$-separation.
- `TopologicalSpace.NonemptyCompacts.instMeasurableSpace`,
  `TopologicalSpace.NonemptyCompacts.instBorelSpace`,
  `MeasureTheory.exists_measurable_nearestPoint_compact`,
  `MeasureTheory.exists_measurable_nearestPoint_prod`,
  `MeasureTheory.exists_measurable_nearestPoint_moving_compact`: Borel $\sigma$-algebra on
  `NonemptyCompacts X` and Borel nearest-point selectors onto fixed and moving compact sets.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Canonical Borel $\sigma$-algebra on `TopologicalSpace.NonemptyCompacts X`. -/
noncomputable instance TopologicalSpace.NonemptyCompacts.instMeasurableSpace
    (X : Type*) [TopologicalSpace X] : MeasurableSpace (NonemptyCompacts X) :=
  borel (NonemptyCompacts X)

/-- `TopologicalSpace.NonemptyCompacts X` carries its Borel $\sigma$-algebra. -/
instance TopologicalSpace.NonemptyCompacts.instBorelSpace
    (X : Type*) [TopologicalSpace X] : BorelSpace (NonemptyCompacts X) := ⟨rfl⟩

namespace MeasureTheory

/-! ### Part 1: Bi-Lipschitz Curve Fragments and Polish Hyperspace Structure -/

section CurveFragmentDefs

/-- Ambient Euclidean-type product space $\mathbb{R} \times_2 X$ (`WithLp 2 (ℝ × X)`) used to form
graphs of curve fragments. -/
abbrev CurveGraphPoint (X : Type*) := WithLp 2 (ℝ × X)

/-- A *curve fragment* in a metric space $X$ (`\Gamma(X)`) consists of a nonempty compact domain
$\mathrm{dom}(\gamma) \subseteq \mathbb{R}$ and a map $\gamma : \mathrm{dom}(\gamma) \to X$
satisfying $2^{-1} |s - t| \le \mathrm{dist}(\gamma(s), \gamma(t)) \le 2 |s - t|$. -/
structure CurveFragment (X : Type*) [MetricSpace X] where
  /-- The parameter domain $\mathrm{dom}(\gamma) \subseteq \mathbb{R}$. -/
  dom : Set ℝ
  /-- Nonemptiness of the parameter domain. -/
  dom_nonempty : dom.Nonempty
  /-- Compactness of the parameter domain. -/
  dom_isCompact : IsCompact dom
  /-- The underlying map $\gamma : \mathrm{dom}(\gamma) \to X$. -/
  toFun : dom → X
  /-- Lower bi-Lipschitz bound $2^{-1} |s - t| \le \mathrm{dist}(\gamma(s), \gamma(t))$. -/
  dist_ge_half : ∀ s t : dom, (2 : ℝ)⁻¹ * |(s : ℝ) - (t : ℝ)| ≤ dist (toFun s) (toFun t)
  /-- Upper Lipschitz bound $\mathrm{dist}(\gamma(s), \gamma(t)) \le 2 |s - t|$. -/
  dist_le_two : ∀ s t : dom, dist (toFun s) (toFun t) ≤ 2 * |(s : ℝ) - (t : ℝ)|

namespace CurveFragment

variable {X : Type*} [MetricSpace X]

/-- Two curve fragments are equal iff they have the same domain and agree on it. -/
theorem ext_iff {γ₁ γ₂ : CurveFragment X} :
    γ₁ = γ₂ ↔ ∃ h : γ₁.dom = γ₂.dom, ∀ t : γ₁.dom, γ₁.toFun t =
        γ₂.toFun ⟨t.val, h ▸ t.property⟩ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
  cases γ₁; cases γ₂
  rintro ⟨h, hf⟩; dsimp only at h hf; subst h
  simp only [mk.injEq, heq_eq_eq, true_and]; exact funext hf

/-- Constant single-point curve fragment `{0} → X` sending `0` to `x₀`. -/
def single (x₀ : X) : CurveFragment X where
  dom := {0}
  dom_nonempty := Set.singleton_nonempty 0
  dom_isCompact := isCompact_singleton
  toFun _ := x₀
  dist_ge_half s t := by simp [Subsingleton.elim s t]
  dist_le_two s t := by simp [Subsingleton.elim s t]

@[simp]
lemma dom_single (x₀ : X) : (single x₀).dom = {0} := rfl

/-- `CurveFragment X` is nonempty whenever $X$ is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (CurveFragment X) :=
  Nonempty.map single inferInstance

/-- `CurveFragment X` is empty whenever $X$ is empty. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (CurveFragment X) :=
  ⟨fun γ ↦ isEmptyElim (γ.toFun ⟨γ.dom_nonempty.some, γ.dom_nonempty.some_mem⟩)⟩

/-- Every curve fragment is $2$-Lipschitz on its compact domain. -/
theorem lipschitzWith (γ : CurveFragment X) : LipschitzWith 2 γ.toFun :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq] using γ.dist_le_two s t

/-- Every curve fragment is $2$-antilipschitz on its compact domain. -/
theorem antilipschitzWith (γ : CurveFragment X) : AntilipschitzWith 2 γ.toFun :=
  AntilipschitzWith.of_le_mul_dist fun s t ↦ by
    have h := mul_le_mul_of_nonneg_left (γ.dist_ge_half s t) zero_le_two
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] at h
    simpa [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq] using h

/-- Every curve fragment is continuous on its domain. -/
theorem continuous_toFun (γ : CurveFragment X) : Continuous γ.toFun := γ.lipschitzWith.continuous

/-- Every curve fragment is injective on its domain. -/
theorem injective_toFun (γ : CurveFragment X) : Injective γ.toFun := γ.antilipschitzWith.injective

/-- The compact image $\mathrm{im}(\gamma) = \mathrm{range}(\gamma) \subseteq X$. -/
def image (γ : CurveFragment X) : Set X := Set.range γ.toFun

lemma image_def (γ : CurveFragment X) : γ.image = Set.range γ.toFun := rfl

@[simp, grind =]
lemma mem_image_iff {γ : CurveFragment X} {x : X} :
    x ∈ γ.image ↔ ∃ t : γ.dom, γ.toFun t = x := Iff.rfl

@[simp]
lemma image_single (x₀ : X) : (single x₀).image = {x₀} := by
  ext x; simp [image_def, single]

/-- The image of a curve fragment is nonempty. -/
theorem image_nonempty (γ : CurveFragment X) : γ.image.Nonempty :=
  have := γ.dom_nonempty.to_subtype; Set.range_nonempty γ.toFun

/-- The image of a curve fragment is compact. -/
theorem isCompact_image (γ : CurveFragment X) : IsCompact γ.image :=
  have := isCompact_iff_compactSpace.mp γ.dom_isCompact; isCompact_range γ.continuous_toFun

/-- The inverse parameter map $\gamma^{-1} : X \to \mathbb{R}$, sending $x \in \mathrm{im}(\gamma)$
to its unique parameter $t \in \mathrm{dom}(\gamma)$ and $x \notin \mathrm{im}(\gamma)$ to $0$. -/
noncomputable def invParam (γ : CurveFragment X) (x : X) : ℝ := by
  classical exact if h : ∃ t : γ.dom, γ.toFun t = x then (h.choose : ℝ) else 0

lemma invParam_def (γ : CurveFragment X) (x : X) :
    γ.invParam x = @dite ℝ (∃ t : γ.dom, γ.toFun t = x) (Classical.propDecidable _)
      (fun h ↦ (h.choose : ℝ)) (fun _ ↦ 0) := rfl

/-- On $\mathrm{dom}(\gamma)$, `invParam` is the exact left inverse of `γ.toFun`. -/
@[simp, grind =]
theorem invParam_apply (γ : CurveFragment X) (t : γ.dom) :
    γ.invParam (γ.toFun t) = (t : ℝ) := by
  classical
  have h : ∃ s : γ.dom, γ.toFun s = γ.toFun t := ⟨t, rfl⟩
  rw [invParam_def, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg Subtype.val (γ.injective_toFun h.choose_spec)

/-- For every $x \in \mathrm{im}(\gamma)$, `γ.invParam x` lies in `γ.dom`. -/
theorem invParam_mem_dom {γ : CurveFragment X} {x : X} (hx : x ∈ γ.image) :
    γ.invParam x ∈ γ.dom := by obtain ⟨t, rfl⟩ := hx; rw [invParam_apply]; exact t.property

/-- Evaluating `γ.toFun` at `⟨γ.invParam x, _⟩` recovers `x` for every `x ∈ γ.image`. -/
@[simp]
theorem toFun_invParam {γ : CurveFragment X} {x : X} (hx : x ∈ γ.image) :
    γ.toFun ⟨γ.invParam x, γ.invParam_mem_dom hx⟩ = x := by
  obtain ⟨t, rfl⟩ := hx; exact congrArg γ.toFun (Subtype.ext (γ.invParam_apply t))

/-- Construct a `CurveFragment X` from any `(c, L)`-bi-Lipschitz map on a nonempty compact subset
`D ⊆ ℝ` with `0 < c`, `0 < L`, and `L ≤ 4 * c` by affine parameter rescaling by `r = √(c * L)`. -/
noncomputable def ofBiLipschitz {D : Set ℝ} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    {f : D → X} {c L : ℝ} (hc : 0 < c) (hL_pos : 0 < L) (hL : L ≤ 4 * c)
    (hlo : ∀ s t : D, c * |(s : ℝ) - (t : ℝ)| ≤ dist (f s) (f t))
    (hhi : ∀ s t : D, dist (f s) (f t) ≤ L * |(s : ℝ) - (t : ℝ)|) : CurveFragment X :=
  let r : ℝ := Real.sqrt (c * L)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hc hL_pos)
  have hmem : ∀ u : (fun t : ℝ ↦ r * t) '' D, r⁻¹ * u.val ∈ D := fun u ↦ by
    obtain ⟨t, ht, hrt⟩ := u.property; rwa [← hrt, inv_mul_cancel_left₀ hr_pos.ne']
  { dom := (fun t : ℝ ↦ r * t) '' D
    dom_nonempty := hD_ne.image _
    dom_isCompact := hD_comp.image (continuous_const.mul continuous_id)
    toFun := fun u ↦ f ⟨r⁻¹ * u.val, hmem u⟩
    dist_ge_half := fun u v ↦ by
      have h1 := hlo ⟨r⁻¹ * u.val, hmem u⟩ ⟨r⁻¹ * v.val, hmem v⟩
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), ← mul_assoc] at h1
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h1
      have hr_le : r ≤ 2 * c := le_of_sq_le_sq
        (by rw [Real.sq_sqrt (mul_pos hc hL_pos).le]; nlinarith) (by positivity)
      rw [← div_eq_mul_inv, le_div_iff₀ hr_pos]; linarith
    dist_le_two := fun u v ↦ by
      have h1 := hhi ⟨r⁻¹ * u.val, hmem u⟩ ⟨r⁻¹ * v.val, hmem v⟩
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos), ← mul_assoc] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have hL_le : L ≤ 2 * r := le_of_sq_le_sq
        (by rw [mul_pow, Real.sq_sqrt (mul_pos hc hL_pos).le]; nlinarith) (by positivity)
      rwa [← div_eq_mul_inv, div_le_iff₀ hr_pos] }

/-- The image of `ofBiLipschitz` equals `Set.range f`. -/
@[simp]
theorem image_ofBiLipschitz {D : Set ℝ} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    {f : D → X} {c L : ℝ} (hc : 0 < c) (hL_pos : 0 < L) (hL : L ≤ 4 * c)
    (hlo : ∀ s t : D, c * |(s : ℝ) - (t : ℝ)| ≤ dist (f s) (f t))
    (hhi : ∀ s t : D, dist (f s) (f t) ≤ L * |(s : ℝ) - (t : ℝ)|) :
    (ofBiLipschitz hD_ne hD_comp hc hL_pos hL hlo hhi).image = Set.range f := by
  have hr_pos : 0 < Real.sqrt (c * L) := Real.sqrt_pos.mpr (mul_pos hc hL_pos)
  ext x; simp only [mem_image_iff, Set.mem_range]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩, fun ⟨t, h⟩ ↦ ⟨⟨Real.sqrt
      (c * L) * t.val, ⟨t.val, t.property, rfl⟩⟩, ?_⟩⟩
  rw [← h]; dsimp only [ofBiLipschitz]; congr 1
  exact Subtype.ext (inv_mul_cancel_left₀ hr_pos.ne' t.val)

/-- Post-compose a curve fragment $\gamma \in \Gamma(X)$ with a map $\varphi : X \to Y$ that
satisfies $2^{-1} |s - t| \le \mathrm{dist}(\varphi(\gamma(s)), \varphi(\gamma(t))) \le 2 |s - t|$
along $\gamma$, yielding $\varphi \circ \gamma \in \Gamma(Y)$. -/
def compBiLipschitz {Y : Type*} [MetricSpace Y] (γ : CurveFragment X) (φ : X → Y)
    (hlo : ∀ s t : γ.dom, (2 : ℝ)⁻¹ * |(s : ℝ) - (t : ℝ)| ≤ dist (φ (γ.toFun s)) (φ (γ.toFun t)))
    (hhi : ∀ s t : γ.dom, dist (φ (γ.toFun s)) (φ (γ.toFun t)) ≤ 2 * |(s : ℝ) - (t : ℝ)|) :
    CurveFragment Y where
  dom := γ.dom
  dom_nonempty := γ.dom_nonempty
  dom_isCompact := γ.dom_isCompact
  toFun := φ ∘ γ.toFun
  dist_ge_half := hlo
  dist_le_two := hhi

@[simp]
theorem image_compBiLipschitz {Y : Type*} [MetricSpace Y] (γ : CurveFragment X) (φ : X → Y)
    (hlo : ∀ s t : γ.dom, (2 : ℝ)⁻¹ * |(s : ℝ) - (t : ℝ)| ≤ dist (φ (γ.toFun s)) (φ (γ.toFun t)))
    (hhi : ∀ s t : γ.dom, dist (φ (γ.toFun s)) (φ (γ.toFun t)) ≤ 2 * |(s : ℝ) - (t : ℝ)|) :
    (γ.compBiLipschitz φ hlo hhi).image = φ '' γ.image :=
  Set.range_comp φ γ.toFun

/-- The graph map `t ↦ (t, γ t)` into `WithLp 2 (ℝ × X)`. -/
def graphMap (γ : CurveFragment X) (t : γ.dom) : CurveGraphPoint X :=
  WithLp.toLp 2 ((t : ℝ), γ.toFun t)

@[simp] lemma graphMap_fst (γ : CurveFragment X) (t : γ.dom) : (γ.graphMap t).fst = (t : ℝ) := rfl

@[simp] lemma graphMap_snd (γ : CurveFragment X) (t : γ.dom) : (γ.graphMap t).snd = γ.toFun t := rfl

/-- `CurveFragment.graphMap` is continuous on `γ.dom`. -/
theorem continuous_graphMap (γ : CurveFragment X) : Continuous γ.graphMap :=
  (WithLp.prod_continuous_toLp 2 ℝ X).comp (continuous_subtypeVal.prodMk γ.continuous_toFun)

/-- The graph $\mathrm{gr}(\gamma) = \{(t, \gamma(t)) \mid t \in \mathrm{dom}(\gamma)\}$ of a curve
fragment as an element of `TopologicalSpace.NonemptyCompacts (CurveGraphPoint X)`. -/
def graph (γ : CurveFragment X) : NonemptyCompacts (CurveGraphPoint X) :=
  ⟨⟨Set.range γ.graphMap,
      have := isCompact_iff_compactSpace.mp γ.dom_isCompact
      isCompact_range γ.continuous_graphMap⟩,
    have := γ.dom_nonempty.to_subtype; Set.range_nonempty γ.graphMap⟩

lemma coe_graph (γ : CurveFragment X) :
    (γ.graph : Set (CurveGraphPoint X)) = Set.range γ.graphMap := rfl

@[simp, grind =]
lemma mem_graph_iff {γ : CurveFragment X} {p : CurveGraphPoint X} :
    p ∈ γ.graph ↔ ∃ t : γ.dom, γ.graphMap t = p := Iff.rfl

/-- `CurveFragment.graph` is injective: a curve fragment is uniquely determined by its graph. -/
theorem graph_injective : Injective (graph (X := X)) := by
  intro γ₁ γ₂ h
  have hset : (γ₁.graph : Set (CurveGraphPoint X)) = γ₂.graph := congrArg SetLike.coe h
  have hdom : γ₁.dom = γ₂.dom := by
    ext s; constructor <;> intro hs
    · have hp : γ₁.graphMap ⟨s, hs⟩ ∈ (γ₂.graph : Set (CurveGraphPoint X)) :=
        hset ▸ ⟨⟨s, hs⟩, rfl⟩
      rcases hp with ⟨t, ht⟩
      have hst : (t : ℝ) = s := congrArg WithLp.fst ht
      exact hst ▸ t.property
    · have hp : γ₂.graphMap ⟨s, hs⟩ ∈ (γ₁.graph : Set (CurveGraphPoint X)) :=
        hset.symm ▸ ⟨⟨s, hs⟩, rfl⟩
      rcases hp with ⟨t, ht⟩
      have hst : (t : ℝ) = s := congrArg WithLp.fst ht
      exact hst ▸ t.property
  refine ext_iff.mpr ⟨hdom, fun t ↦ ?_⟩
  have hp : γ₁.graphMap t ∈ (γ₂.graph : Set (CurveGraphPoint X)) := hset ▸ ⟨t, rfl⟩
  rcases hp with ⟨s, hs⟩
  have hsub : s = ⟨t.val, hdom ▸ t.property⟩ := Subtype.ext (congrArg WithLp.fst hs)
  exact (hsub ▸ congrArg WithLp.snd hs).symm

/-- Metric space structure on `CurveFragment X` induced from the Hausdorff metric on
`NonemptyCompacts (CurveGraphPoint X)` via `CurveFragment.graph`. -/
noncomputable instance instMetricSpace : MetricSpace (CurveFragment X) :=
  MetricSpace.induced graph graph_injective inferInstance

/-- Distance between curve fragments equals the Hausdorff distance between their graphs. -/
theorem dist_eq (γ₁ γ₂ : CurveFragment X) :
    dist γ₁ γ₂ = hausdorffDist (γ₁.graph : Set (CurveGraphPoint X)) γ₂.graph :=
  TopologicalSpace.NonemptyCompacts.dist_eq

/-- `CurveFragment.graph` is an isometry into `NonemptyCompacts (CurveGraphPoint X)`. -/
theorem isometry_graph : Isometry (graph (X := X)) := fun _ _ ↦ rfl

private lemma exists_graphMap_dist_le (γ : CurveFragment X) (p : CurveGraphPoint X)
    (A : NonemptyCompacts (CurveGraphPoint X)) (hp : p ∈ (A : Set (CurveGraphPoint X))) :
    ∃ s : γ.dom, dist p (γ.graphMap s) ≤
      hausdorffDist (A : Set (CurveGraphPoint X)) γ.graph := by
  obtain ⟨q, hq, hq_min⟩ := γ.graph.isCompact.exists_isMinOn γ.graph.nonempty
    (continuous_const.dist continuous_id).continuousOn
  rcases mem_graph_iff.mp hq with ⟨s, rfl⟩
  refine ⟨s, le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hp (edist_ne_top A γ.graph))⟩
  exact (Metric.le_infDist γ.graph.nonempty).mpr fun z hz ↦ hq_min hz

/-- The image `Set.range CurveFragment.graph` is closed in
`NonemptyCompacts (CurveGraphPoint X)` for every metric space $X$. -/
theorem isClosed_range_graph : IsClosed (Set.range (graph (X := X))) := by
  rw [← closure_subset_iff_isClosed]
  intro K hK
  have hbilip : ∀ p ∈ (K : Set (CurveGraphPoint X)), ∀ q ∈ (K : Set (CurveGraphPoint X)),
      (2 : ℝ)⁻¹ * |p.fst - q.fst| ≤ dist p.snd q.snd ∧
        dist p.snd q.snd ≤ 2 * |p.fst - q.fst| := by
    intro p hp q hq
    have happrox : ∀ ε > 0, (2 : ℝ)⁻¹ * |p.fst - q.fst| ≤ dist p.snd q.snd + 3 * ε ∧
        dist p.snd q.snd ≤ 2 * |p.fst - q.fst| + 6 * ε := fun ε hε ↦ by
      obtain ⟨_, ⟨γ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hK ε hε
      rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hdist
      obtain ⟨s, hps⟩ := exists_graphMap_dist_le γ p K hp
      obtain ⟨t, hqt⟩ := exists_graphMap_dist_le γ q K hq
      have hps_t : |p.fst - (s : ℝ)| < ε := by
        have h := WithLp.dist_fst_le p (γ.graphMap s)
        simpa [Real.dist_eq] using h.trans_lt (hps.trans_lt hdist)
      have hqt_t : |q.fst - (t : ℝ)| < ε := by
        have h := WithLp.dist_fst_le q (γ.graphMap t)
        simpa [Real.dist_eq] using h.trans_lt (hqt.trans_lt hdist)
      have hps_x : dist p.snd (γ.toFun s) < ε :=
        (WithLp.dist_snd_le p (γ.graphMap s)).trans_lt (hps.trans_lt hdist)
      have hqt_x : dist q.snd (γ.toFun t) < ε :=
        (WithLp.dist_snd_le q (γ.graphMap t)).trans_lt (hqt.trans_lt hdist)
      have htri_t1 := abs_sub_le p.fst (s : ℝ) q.fst
      have htri_t2 := abs_sub_le (s : ℝ) (t : ℝ) q.fst
      have htri_t3 := abs_sub_le (s : ℝ) p.fst (t : ℝ)
      have htri_t4 := abs_sub_le p.fst q.fst (t : ℝ)
      rw [abs_sub_comm (t : ℝ) q.fst] at htri_t2
      rw [abs_sub_comm (s : ℝ) p.fst] at htri_t3
      have hx1 := dist_triangle (γ.toFun s) p.snd q.snd
      have hx2 := dist_triangle (γ.toFun s) q.snd (γ.toFun t)
      have hx3 := dist_triangle p.snd (γ.toFun s) (γ.toFun t)
      have hx4 := dist_triangle p.snd (γ.toFun t) q.snd
      rw [dist_comm (γ.toFun s) p.snd] at hx1
      rw [dist_comm (γ.toFun t) q.snd] at hx4
      exact ⟨by linarith [γ.dist_ge_half s t], by linarith [γ.dist_le_two s t]⟩
    exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(happrox (ε / 3) (by positivity)).1],
      le_of_forall_pos_le_add fun ε hε ↦ by linarith [(happrox (ε / 6) (by positivity)).2]⟩
  let D : Set ℝ := WithLp.fst '' (K : Set (CurveGraphPoint X))
  have hex : ∀ t : D, ∃ p ∈ (K : Set (CurveGraphPoint X)), p.fst = (t : ℝ) := fun t ↦ t.property
  let f : D → X := fun t ↦ (hex t).choose.snd
  have hf_mem : ∀ t : D, WithLp.toLp 2 ((t : ℝ), f t) ∈ (K : Set (CurveGraphPoint X)) := fun t ↦ by
    have hc := (hex t).choose_spec
    have heq : WithLp.toLp 2 ((t : ℝ), f t) = (hex t).choose :=
      WithLp.ofLp_injective 2 (Prod.ext hc.2.symm rfl)
    exact heq ▸ hc.1
  refine ⟨⟨D, K.nonempty.image _, K.isCompact.image (WithLp.continuous_fst 2 ℝ X), f,
    fun s t ↦ (hbilip _ (hf_mem s) _ (hf_mem t)).1,
    fun s t ↦ (hbilip _ (hf_mem s) _ (hf_mem t)).2⟩, NonemptyCompacts.ext ?_⟩
  ext p; simp only [SetLike.mem_coe, mem_graph_iff]
  refine ⟨fun ⟨t, h⟩ ↦ h ▸ hf_mem t, fun hp ↦ ⟨⟨p.fst, p, hp, rfl⟩, ?_⟩⟩
  have hsnd : f ⟨p.fst, p, hp, rfl⟩ = p.snd :=
    dist_le_zero.mp (by simpa using (hbilip _ (hf_mem ⟨p.fst, p, hp, rfl⟩) p hp).2)
  exact WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)

/-- `CurveFragment.graph` is a closed topological embedding into
`NonemptyCompacts (CurveGraphPoint X)`. -/
theorem isClosedEmbedding_graph : Topology.IsClosedEmbedding (graph (X := X)) :=
  ⟨isometry_graph.isEmbedding, isClosed_range_graph⟩

/-- `CurveFragment X` is a Polish space whenever $X$ is a Polish metric space. -/
instance instPolishSpace [PolishSpace X] : PolishSpace (CurveFragment X) := by
  have : PolishSpace (CurveGraphPoint X) :=
    (WithLp.homeomorphProd 2 ℝ X).isClosedEmbedding.polishSpace
  exact isClosedEmbedding_graph.polishSpace

/-- `CurveFragment X` is second countable whenever $X$ is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (CurveFragment X) := by
  have : SecondCountableTopology (CurveGraphPoint X) :=
    (WithLp.homeomorphProd 2 ℝ X).isEmbedding.secondCountableTopology
  exact isClosedEmbedding_graph.isEmbedding.secondCountableTopology

/-- Canonical Borel measurable space on `CurveFragment X`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (CurveFragment X) :=
  borel (CurveFragment X)

/-- `CurveFragment X` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (CurveFragment X) := ⟨rfl⟩

end CurveFragment

end CurveFragmentDefs

/-! ### Part 2: Incidence Locus, Continuity of `invParam`, Hausdorff Bounds, and Density Locus -/

section IncidenceAndDensity

/-- The incidence locus
$A(X) = \{(x, \gamma) \in X \times \Gamma(X) \mid x \in \mathrm{im}(\gamma)\}$. -/
def fragmentIncidence (X : Type*) [MetricSpace X] : Set (X × CurveFragment X) :=
  {p : X × CurveFragment X | p.1 ∈ p.2.image}

variable {X : Type*} [MetricSpace X]

lemma fragmentIncidence_def :
    fragmentIncidence X = {p : X × CurveFragment X | p.1 ∈ p.2.image} := rfl

@[simp, grind =]
lemma mem_fragmentIncidence_iff {p : X × CurveFragment X} :
    p ∈ fragmentIncidence X ↔ p.1 ∈ p.2.image := Iff.rfl

/-- The compact-image map `γ ↦ ⟨γ.image, ...⟩` from `CurveFragment X` to `NonemptyCompacts X`. -/
def CurveFragment.imageCompact (γ : CurveFragment X) : NonemptyCompacts X :=
  ⟨⟨γ.image, γ.isCompact_image⟩, γ.image_nonempty⟩

@[simp]
lemma CurveFragment.coe_imageCompact (γ : CurveFragment X) :
    (γ.imageCompact : Set X) = γ.image := rfl

/-- `CurveFragment.imageCompact` is $1$-Lipschitz in the Hausdorff metric. -/
theorem CurveFragment.lipschitzWith_imageCompact :
    LipschitzWith 1 (CurveFragment.imageCompact (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq, CurveFragment.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
  · rintro x ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := exists_graphMap_dist_le γ₂ (γ₁.graphMap t) γ₁.graph ⟨t, rfl⟩
    exact ⟨γ₂.toFun s, ⟨s, rfl⟩, (WithLp.dist_snd_le _ _).trans hs⟩
  · rintro x ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := exists_graphMap_dist_le γ₁ (γ₂.graphMap t) γ₂.graph ⟨t, rfl⟩
    rw [Metric.hausdorffDist_comm] at hs
    exact ⟨γ₁.toFun s, ⟨s, rfl⟩, (WithLp.dist_snd_le _ _).trans hs⟩

/-- `CurveFragment.imageCompact` is continuous. -/
theorem CurveFragment.continuous_imageCompact :
    Continuous (CurveFragment.imageCompact (X := X)) :=
  lipschitzWith_imageCompact.continuous

/-- The incidence set $A(X) \subseteq X \times \Gamma(X)$ is closed. -/
theorem isClosed_fragmentIncidence : IsClosed (fragmentIncidence X) := by
  have heq : fragmentIncidence X =
      (fun p : X × CurveFragment X ↦ (p.2.imageCompact, p.1)) ⁻¹'
        NonemptyCompacts.incidenceSet X := rfl
  rw [heq]
  exact NonemptyCompacts.isClosed_incidenceSet.preimage
    ((CurveFragment.continuous_imageCompact.comp continuous_snd).prodMk continuous_fst)

/-- `(x, γ) ↦ γ.invParam x` is continuous on `fragmentIncidence X`. -/
theorem continuousOn_invParam_fragmentIncidence :
    ContinuousOn (fun p : X × CurveFragment X ↦ p.2.invParam p.1) (fragmentIncidence X) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x, γ⟩ hxγ ε hε
  refine ⟨ε / 6, by positivity, ?_⟩
  rintro ⟨y, η⟩ hyη hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hxy : dist y x < ε / 6 := hdist.1
  have hhd : hausdorffDist (η.graph : Set (CurveGraphPoint X)) γ.graph < ε / 6 := by
    rw [← CurveFragment.dist_eq]; exact hdist.2
  set t : γ.dom := ⟨γ.invParam x, γ.invParam_mem_dom hxγ⟩
  set s : η.dom := ⟨η.invParam y, η.invParam_mem_dom hyη⟩
  have hγt : γ.toFun t = x := γ.toFun_invParam hxγ
  have hηs : η.toFun s = y := η.toFun_invParam hyη
  obtain ⟨u, hsu⟩ := CurveFragment.exists_graphMap_dist_le γ (η.graphMap s) η.graph ⟨s, rfl⟩
  have hsu_t : |(s : ℝ) - (u : ℝ)| < ε / 6 := by
    have h := WithLp.dist_fst_le (η.graphMap s) (γ.graphMap u)
    simpa [Real.dist_eq] using h.trans_lt (hsu.trans_lt hhd)
  have hsu_x : dist y (γ.toFun u) < ε / 6 := by
    have h := WithLp.dist_snd_le (η.graphMap s) (γ.graphMap u)
    simpa [hηs] using h.trans_lt (hsu.trans_lt hhd)
  have htri_x := dist_triangle (γ.toFun u) y x
  rw [dist_comm (γ.toFun u) y] at htri_x
  have hlo := γ.dist_ge_half u t
  rw [hγt] at hlo
  have htri_t := abs_sub_le (s : ℝ) (u : ℝ) (t : ℝ)
  have hst : |(s : ℝ) - (t : ℝ)| < ε := by linarith
  simpa [Real.dist_eq, s, t] using hst

/-- Parameter preimage $\gamma^{-1}(K) = \{t \in \mathrm{dom}(\gamma) \mid \gamma(t) \in K\}$. -/
def CurveFragment.preimageParam (γ : CurveFragment X) (K : Set X) : Set ℝ :=
  {t : ℝ | ∃ ht : t ∈ γ.dom, γ.toFun ⟨t, ht⟩ ∈ K}

lemma CurveFragment.preimageParam_def (γ : CurveFragment X) (K : Set X) :
    γ.preimageParam K = {t : ℝ | ∃ ht : t ∈ γ.dom, γ.toFun ⟨t, ht⟩ ∈ K} := rfl

@[simp, grind =]
lemma CurveFragment.mem_preimageParam_iff {γ : CurveFragment X} {K : Set X} {t : ℝ} :
    t ∈ γ.preimageParam K ↔ ∃ ht : t ∈ γ.dom, γ.toFun ⟨t, ht⟩ ∈ K := Iff.rfl

/-- For any measurable subset $K \subseteq X$, `γ.preimageParam K` is measurable in $\mathbb{R}$. -/
theorem CurveFragment.measurableSet_preimageParam [MeasurableSpace X] [BorelSpace X]
    (γ : CurveFragment X) {K : Set X} (hK : MeasurableSet K) :
    MeasurableSet (γ.preimageParam K) := by
  have heq : γ.preimageParam K = Subtype.val '' (γ.toFun ⁻¹' K) := by ext; simp [preimageParam]
  rw [heq]
  exact MeasurableEmbedding.subtypeVal γ.dom_isCompact.isClosed.measurableSet
    |>.measurableSet_image.mpr (γ.continuous_toFun.measurable hK)

/-- Every curve fragment $\gamma$ satisfies $\mathcal{H}^1(\mathrm{im}(\gamma)) < \infty$. -/
theorem CurveFragment.hausdorffMeasure_image_lt_top [MeasurableSpace X] [BorelSpace X]
    (γ : CurveFragment X) : μH[1] γ.image < ⊤ := by
  have heq : γ.image = γ.toFun '' Set.univ := by simp [CurveFragment.image_def]
  rw [heq]
  refine lt_of_le_of_lt (γ.lipschitzWith.hausdorffMeasure_image_le zero_le_one Set.univ) ?_
  have hiso : Isometry (Subtype.val : γ.dom → ℝ) := fun _ _ ↦ rfl
  rw [ENNReal.rpow_one, ← hiso.hausdorffMeasure_image (Or.inl zero_le_one), Subtype.coe_image_univ,
    hausdorffMeasure_real]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top γ.dom_isCompact.measure_lt_top

/-- If $\mathcal{L}^1(\gamma^{-1}(E)) = 0$, then $\mathcal{H}^1(E \cap \mathrm{im}(\gamma)) = 0$. -/
theorem CurveFragment.hausdorffMeasure_inter_image_eq_zero [MeasurableSpace X] [BorelSpace X]
    (γ : CurveFragment X) {E : Set X} (hnull : volume (γ.preimageParam E) = 0) :
    μH[1] (E ∩ γ.image) = 0 := by
  let S : Set γ.dom := γ.toFun ⁻¹' E
  have himg : E ∩ γ.image = γ.toFun '' S := by
    ext x; simp only [Set.mem_inter_iff, CurveFragment.mem_image_iff, Set.mem_image,
      Set.mem_preimage, S]
    exact ⟨fun ⟨hxE, t, ht⟩ ↦ ⟨t, ht.symm ▸ hxE, ht⟩, fun ⟨t, htE, ht⟩ ↦ ⟨ht ▸ htE, t, ht⟩⟩
  have hiso : Isometry (Subtype.val : γ.dom → ℝ) := fun _ _ ↦ rfl
  have hcoe : Subtype.val '' S = γ.preimageParam E := by
    ext t; simp [S, CurveFragment.preimageParam_def]
  have hS_h1 : μH[1] S = 0 := by
    rw [← hiso.hausdorffMeasure_image (Or.inl zero_le_one), hcoe, hausdorffMeasure_real]
    exact hnull
  rw [himg]
  exact nonpos_iff_eq_zero.mp <|
    (γ.lipschitzWith.hausdorffMeasure_image_le zero_le_one S).trans_eq (by simp [hS_h1])

/-- The density-point locus $\mathfrak{D}(K) \subseteq A(X)$ of a subset $K \subseteq X$: pairs
$(x, \gamma) \in A(X)$ such that $t_0 = \gamma^{-1}(x)$ is a Lebesgue density point of
$\gamma^{-1}(K) \subseteq \mathbb{R}$. -/
def fragmentDensitySet (K : Set X) : Set (X × CurveFragment X) :=
  {p ∈ fragmentIncidence X |
    Tendsto
      (fun r : ℝ ↦
        volume (p.2.preimageParam K ∩ Set.Icc (p.2.invParam p.1 - r) (p.2.invParam p.1 + r)) /
          ENNReal.ofReal (2 * r))
      (𝓝[>] 0) (𝓝 1)}

lemma fragmentDensitySet_def (K : Set X) :
    fragmentDensitySet K =
      {p ∈ fragmentIncidence X |
        Tendsto
          (fun r : ℝ ↦
            volume (p.2.preimageParam K ∩ Set.Icc (p.2.invParam p.1 - r) (p.2.invParam p.1 + r)) /
              ENNReal.ofReal (2 * r))
          (𝓝[>] 0) (𝓝 1)} := rfl

@[simp, grind =]
lemma mem_fragmentDensitySet_iff {K : Set X} {p : X × CurveFragment X} :
    p ∈ fragmentDensitySet K ↔
      p ∈ fragmentIncidence X ∧
        Tendsto
          (fun r : ℝ ↦
            volume (p.2.preimageParam K ∩ Set.Icc (p.2.invParam p.1 - r) (p.2.invParam p.1 + r)) /
              ENNReal.ofReal (2 * r))
          (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- Monotonicity of `fragmentDensitySet` with respect to set inclusion. -/
theorem fragmentDensitySet_mono {K₁ K₂ : Set X} (h : K₁ ⊆ K₂) :
    fragmentDensitySet K₁ ⊆ fragmentDensitySet K₂ := by
  rintro ⟨x, γ⟩ ⟨hxγ, hlim⟩
  refine ⟨hxγ, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Eventually.of_forall fun r ↦ ?_) ?_⟩
  · gcongr; exact fun t ⟨ht, hm⟩ ↦ ⟨ht, h hm⟩
  · filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    have hvol : volume (γ.preimageParam K₂ ∩ Set.Icc (γ.invParam x - r) (γ.invParam x + r)) ≤
        ENNReal.ofReal (2 * r) :=
      (measure_mono Set.inter_subset_right).trans_eq (by rw [Real.volume_Icc]; ring_nf)
    exact ENNReal.div_le_of_le_mul (by simpa using hvol)

/-- For any curve fragment $\gamma$ and measurable $K \subseteq X$, Lebesgue-almost every parameter
$t \in \gamma^{-1}(K)$ satisfies $(\gamma(t), \gamma) \in \mathfrak{D}(K)$. -/
theorem ae_mem_fragmentDensitySet [MeasurableSpace X] [BorelSpace X]
    (γ : CurveFragment X) {K : Set X} (hK : MeasurableSet K) :
    ∀ᵐ t ∂(volume.restrict (γ.preimageParam K)),
      ∃ ht : t ∈ γ.dom, (γ.toFun ⟨t, ht⟩, γ) ∈ fragmentDensitySet K := by
  let S : Set ℝ := γ.preimageParam K
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) S 1,
    ae_restrict_mem (γ.measurableSet_preimageParam hK)] with t ht ⟨htdom, _⟩
  refine ⟨htdom, ⟨⟨t, htdom⟩, rfl⟩, ?_⟩
  refine (ht (fun _ : ℝ ↦ t) (fun r : ℝ ↦ r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [Metric.mem_closedBall, hr.le])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
  have hcb : Metric.closedBall t r = Set.Icc (t - r) (t + r) := Real.closedBall_eq_Icc
  have hvol : volume (Metric.closedBall t r) = ENNReal.ofReal (2 * r) := by
    rw [hcb, Real.volume_Icc]; ring_nf
  rw [hvol, hcb, γ.invParam_apply ⟨t, htdom⟩]

private lemma isOpen_volume_preimageParam_inter_Icc_lt {K : Set X} (hK : IsClosed K) (r : ℝ)
    (c : ℝ≥0∞) :
    IsOpen {p : fragmentIncidence X |
      volume (p.val.2.preimageParam K ∩
        Set.Icc (p.val.2.invParam p.val.1 - r) (p.val.2.invParam p.val.1 + r)) < c} := by
  rw [Metric.isOpen_iff]
  rintro ⟨⟨x, γ⟩, hxγ⟩ hlt
  set t₀ : ℝ := γ.invParam x
  set E₀ : Set ℝ := γ.preimageParam K ∩ Set.Icc (t₀ - r) (t₀ + r)
  have hE₀_comp : IsCompact E₀ := by
    refine isCompact_Icc.of_isClosed_subset (IsClosed.inter ?_ isClosed_Icc) Set.inter_subset_right
    have heq : γ.preimageParam K = Subtype.val '' (γ.toFun ⁻¹' K) := by
      ext; simp [CurveFragment.preimageParam]
    rw [heq]
    have : CompactSpace γ.dom := isCompact_iff_compactSpace.mp γ.dom_isCompact
    exact ((hK.preimage γ.continuous_toFun).isCompact.image continuous_subtypeVal).isClosed
  obtain ⟨U, hE₀U, hU_open, hU_lt⟩ := hE₀_comp.exists_isOpen_lt_of_lt c hlt
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ p : fragmentIncidence X,
      dist p ⟨(x, γ), hxγ⟩ < ((n : ℝ) + 1)⁻¹ ∧
        c ≤ volume (p.val.2.preimageParam K ∩
          Set.Icc (p.val.2.invParam p.val.1 - r) (p.val.2.invParam p.val.1 + r)) := fun n ↦ by
    obtain ⟨p, hp_ball, hp_not⟩ := Set.not_subset.mp (hnot ((n : ℝ) + 1)⁻¹ (by positivity))
    exact ⟨p, Metric.mem_ball.mp hp_ball, not_lt.mp hp_not⟩
  choose p hp_dist hp_ge using hseq
  have hp_tend : Tendsto (fun n ↦ (p n).val) atTop (𝓝 (x, γ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hp_dist n).trans ?_⟩
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt (by simpa [one_div] using hN)
  have ht_tend : Tendsto (fun n ↦ (p n).val.2.invParam (p n).val.1) atTop (𝓝 t₀) :=
    (continuousOn_invParam_fragmentIncidence (x, γ) hxγ).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
        (Eventually.of_forall fun n ↦ (p n).property))
  have hnot_sub : ∀ n : ℕ, ∃ u ∈ (p n).val.2.preimageParam K ∩
      Set.Icc ((p n).val.2.invParam (p n).val.1 - r) ((p n).val.2.invParam (p n).val.1 + r),
      u ∉ U := fun n ↦ by
    by_contra hall; push Not at hall
    exact (hp_ge n).not_gt ((measure_mono hall).trans_lt hU_lt)
  choose u hu_mem hu_notU using hnot_sub
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht_tend) 1 zero_lt_one
  have hu_bdd : ∀ n ≥ N₀, u n ∈ Set.Icc (t₀ - r - 1) (t₀ + r + 1) := fun n hn ↦ by
    have htn := hN₀ n hn
    rw [Real.dist_eq, abs_lt] at htn
    exact ⟨by linarith [(hu_mem n).2.1], by linarith [(hu_mem n).2.2]⟩
  obtain ⟨u₀, -, φ, hφ_mono, hu_lim⟩ :=
    isCompact_Icc.isSeqCompact (x := fun n ↦ u (n + N₀))
      (fun n ↦ hu_bdd (n + N₀) (Nat.le_add_left _ _))
  let ψ : ℕ → ℕ := fun n ↦ φ n + N₀
  have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
  have hu₀_Icc : u₀ ∈ Set.Icc (t₀ - r) (t₀ + r) :=
    ⟨le_of_tendsto_of_tendsto ((ht_tend.comp hψ).sub tendsto_const_nhds) hu_lim
      (Eventually.of_forall fun n ↦ (hu_mem (ψ n)).2.1),
     le_of_tendsto_of_tendsto hu_lim ((ht_tend.comp hψ).add tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hu_mem (ψ n)).2.2)⟩
  have hu₀_notU : u₀ ∉ U :=
    hU_open.isClosed_compl.mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ hu_notU (ψ n))
  have hhd_tend : Tendsto (fun n ↦
      hausdorffDist ((p (ψ n)).val.2.graph : Set (CurveGraphPoint X)) γ.graph) atTop (𝓝 0) := by
    simpa [CurveFragment.dist_eq] using tendsto_iff_dist_tendsto_zero.mp
      ((continuous_snd.tendsto (x, γ)).comp (hp_tend.comp hψ))
  choose v hv_le using fun n ↦ CurveFragment.exists_graphMap_dist_le γ
    ((p (ψ n)).val.2.graphMap ⟨u (ψ n), (hu_mem (ψ n)).1.1⟩) (p (ψ n)).val.2.graph ⟨_, rfl⟩
  have hv_tend : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 u₀) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_lim) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhd_tend) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : dist (u (ψ n)) u₀ < ε / 2 := hN₁ n (le_of_max_le_left hn)
    have h2 : hausdorffDist ((p (ψ n)).val.2.graph : Set (CurveGraphPoint X)) γ.graph < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
        hN₂ n (le_of_max_le_right hn)
    have h3 : dist (u (ψ n)) (v n : ℝ) ≤
        hausdorffDist ((p (ψ n)).val.2.graph : Set (CurveGraphPoint X)) γ.graph :=
      (WithLp.dist_fst_le _ _).trans (hv_le n)
    have htri := dist_triangle (v n : ℝ) (u (ψ n)) u₀
    rw [dist_comm (v n : ℝ) (u (ψ n))] at htri; linarith
  have hu₀_dom : u₀ ∈ γ.dom :=
    γ.dom_isCompact.isClosed.mem_of_tendsto hv_tend (Eventually.of_forall fun n ↦ (v n).property)
  have hγv_tend : Tendsto (fun n ↦ γ.toFun (v n)) atTop (𝓝 (γ.toFun ⟨u₀, hu₀_dom⟩)) :=
    (γ.continuous_toFun.tendsto ⟨u₀, hu₀_dom⟩).comp (tendsto_subtype_rng.mpr hv_tend)
  have hfx_tend : Tendsto (fun n ↦ (p (ψ n)).val.2.toFun ⟨u (ψ n), (hu_mem (ψ n)).1.1⟩)
      atTop (𝓝 (γ.toFun ⟨u₀, hu₀_dom⟩)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hγv_tend) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhd_tend) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 : hausdorffDist ((p (ψ n)).val.2.graph : Set (CurveGraphPoint X)) γ.graph < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
        hN₂ n (le_of_max_le_right hn)
    have h3 : dist ((p (ψ n)).val.2.toFun ⟨u (ψ n), (hu_mem (ψ n)).1.1⟩) (γ.toFun (v n)) ≤
        hausdorffDist ((p (ψ n)).val.2.graph : Set (CurveGraphPoint X)) γ.graph :=
      (WithLp.dist_snd_le _ _).trans (hv_le n)
    linarith [dist_triangle ((p (ψ n)).val.2.toFun ⟨u (ψ n), (hu_mem (ψ n)).1.1⟩)
      (γ.toFun (v n)) (γ.toFun ⟨u₀, hu₀_dom⟩)]
  have hu₀_K : γ.toFun ⟨u₀, hu₀_dom⟩ ∈ K :=
    hK.mem_of_tendsto hfx_tend (Eventually.of_forall fun n ↦ (hu_mem (ψ n)).1.2)
  exact hu₀_notU (hE₀U ⟨⟨hu₀_dom, hu₀_K⟩, hu₀_Icc⟩)

/-- For every closed (in particular compact) subset $K \subseteq X$ of a second-countable metric
Borel space $X$, the density-point locus $\mathfrak{D}(K) \subseteq X \times \Gamma(X)$ is Borel
measurable. -/
theorem measurableSet_fragmentDensitySet [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsClosed K) :
    MeasurableSet (fragmentDensitySet K) := by
  let g : (X × CurveFragment X) → ℝ → ℝ≥0∞ := fun p r ↦
    volume (p.2.preimageParam K ∩ Set.Icc (p.2.invParam p.1 - r) (p.2.invParam p.1 + r))
  have hg_meas : ∀ (r : ℝ) (c : ℝ≥0∞), MeasurableSet ({p ∈ fragmentIncidence X | c ≤ g p r}) := by
    intro r c
    obtain ⟨V, hV_open, hV_eq⟩ :=
      isOpen_induced_iff.mp (isOpen_volume_preimageParam_inter_Icc_lt hK r c)
    have heq : {p ∈ fragmentIncidence X | c ≤ g p r} = fragmentIncidence X \ V := by
      ext p
      by_cases hp : p ∈ fragmentIncidence X
      · have hm : (⟨p, hp⟩ : fragmentIncidence X) ∈ Subtype.val ⁻¹' V ↔ p ∈ V := Iff.rfl
        rw [hV_eq] at hm; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hp, true_and]
        exact not_lt.symm.trans (not_congr hm)
      · exact ⟨fun h ↦ absurd h.1 hp, fun h ↦ absurd h.1 hp⟩
    rw [heq]; exact isClosed_fragmentIncidence.measurableSet.diff hV_open.measurableSet
  have hchar : fragmentDensitySet K = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ,
      {p ∈ fragmentIncidence X |
        ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) * ENNReal.ofReal (2 * ((m + N : ℕ) + 1 : ℝ)⁻¹) ≤
          g p (((m + N : ℕ) + 1 : ℝ)⁻¹)} := by
    ext p
    simp only [mem_fragmentDensitySet_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hlim⟩ k
      have hlt1 : (1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹ < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
      have hev := (tendsto_order.mp hlim).1 _ hlt1
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨N, fun m ↦ ⟨hp, ?_⟩⟩
      set r : ℝ := ((m + N : ℕ) + 1 : ℝ)⁻¹
      have hr_pos : 0 < r := by positivity
      have hr_lt : r < δ := by
        have hle : r ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N m) 1)
        exact hle.trans_lt (by simpa [one_div] using hN)
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp
        (hδ (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt) hr_pos).le
    · intro hall
      refine ⟨(hall 0).choose_spec 0 |>.1, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
      · have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 1) := by
          simpa using ENNReal.Tendsto.sub tendsto_const_nhds
            (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
            (Or.inl ENNReal.one_ne_top)
        obtain ⟨k, hk⟩ := ((tendsto_order.mp hinv).1 a ha).exists
        have hfrac : Tendsto (fun M : ℕ ↦ ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) *
            ENNReal.ofReal (((M : ℝ) + 1) / ((M : ℝ) + 2))) atTop
            (𝓝 (((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) * 1)) := by
          refine ENNReal.Tendsto.const_mul ?_
            (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
          have h1 : Tendsto (fun M : ℕ ↦ 1 - ((M : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at h1
          refine h1.congr fun M ↦ ?_
          have hne : (M : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hfrac).1 a (by simpa using hk))
        obtain ⟨N, hN⟩ := hall k
        let M : ℕ := max M₀ N
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨((M : ℝ) + 1)⁻¹, by positivity, fun r hr_dist (hr_pos : 0 < r) ↦ ?_⟩
        have hr_inv : (M : ℝ) + 1 < r⁻¹ := (lt_inv_comm₀ (by positivity) hr_pos).mpr
          (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_dist)
        have hfl_ge : M + 1 ≤ ⌊r⁻¹⌋₊ := Nat.le_floor (by push_cast; linarith)
        let n : ℕ := ⌊r⁻¹⌋₊ - 1
        have h1fl : 1 ≤ ⌊r⁻¹⌋₊ := by omega
        have hn_ge : M ≤ n := by omega
        have hn_lo : (n : ℝ) + 1 ≤ r⁻¹ := by
          have : (n : ℝ) + 1 = ⌊r⁻¹⌋₊ := by dsimp [n]; rw [Nat.cast_sub h1fl, Nat.cast_one]; ring
          rw [this]; exact Nat.floor_le (by positivity)
        have hn_hi : r⁻¹ < (n : ℝ) + 2 := by
          have : (n : ℝ) + 2 = (⌊r⁻¹⌋₊ : ℝ) + 1 := by
            dsimp [n]; rw [Nat.cast_sub h1fl, Nat.cast_one]; ring
          rw [this]; exact Nat.lt_floor_add_one r⁻¹
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hr_ge : ((n : ℝ) + 2)⁻¹ ≤ r := (inv_le_comm₀ hn2_pos hr_pos).mpr hn_hi.le
        have hr_le : r ≤ ((n : ℝ) + 1)⁻¹ := (le_inv_comm₀ hr_pos hn1_pos).mpr hn_lo
        have hstep := (hN (n - N + 1)).2
        have hidx : (n - N + 1 + N : ℕ) = n + 1 := by
          have : N ≤ n := (le_max_right M₀ N).trans hn_ge; omega
        rw [hidx] at hstep
        have hcast2 : (((n + 1 : ℕ) + 1 : ℝ)⁻¹) = ((n : ℝ) + 2)⁻¹ := by push_cast; ring_nf
        have hmono_g : g p (((n + 1 : ℕ) + 1 : ℝ)⁻¹) ≤ g p r :=
          measure_mono (Set.inter_subset_inter_right _
            (Set.Icc_subset_Icc (by rw [hcast2]; linarith) (by rw [hcast2]; linarith)))
        have hratio : ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤
            ENNReal.ofReal (2 * (((n + 1 : ℕ) + 1 : ℝ)⁻¹)) / ENNReal.ofReal (2 * r) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 2 * (((n + 1 : ℕ) + 1 : ℝ)⁻¹) / (2 * r) = (((n : ℝ) + 2)⁻¹) / r := by
            rw [hcast2]; field_simp
          rw [h2, div_le_div_iff₀ hn2_pos hr_pos]
          have hmul := mul_le_mul_of_nonneg_left hr_le hn1_pos.le
          rw [mul_inv_cancel₀ hn1_pos.ne'] at hmul
          exact hmul.trans_eq (inv_mul_cancel₀ hn2_pos.ne').symm
        calc
          a < ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) *
                ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
              hM₀ n ((le_max_left M₀ N).trans hn_ge)
          _ ≤ ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) *
                (ENNReal.ofReal (2 * (((n + 1 : ℕ) + 1 : ℝ)⁻¹)) / ENNReal.ofReal (2 * r)) :=
              mul_le_mul_right hratio _
          _ = (((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 1)⁻¹) *
                ENNReal.ofReal (2 * (((n + 1 : ℕ) + 1 : ℝ)⁻¹))) / ENNReal.ofReal (2 * r) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
          _ ≤ g p r / ENNReal.ofReal (2 * r) :=
              ENNReal.div_le_div_right (hstep.trans hmono_g) _
      · filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
        have hvol : g p r ≤ ENNReal.ofReal (2 * r) :=
          (measure_mono Set.inter_subset_right).trans_eq (by rw [Real.volume_Icc]; ring_nf)
        exact (ENNReal.div_le_of_le_mul (by simpa using hvol)).trans_lt ha
  rw [hchar]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ hg_meas _ _

end IncidenceAndDensity

/-! ### Part 3: Directional Cones, $C$-Curves, Linear Independence, and $\xi$-Separation -/

section Cones

/-- Closed directional cone $C(e, \sigma) = \{v \in V \mid (1 - \sigma^2) \|v\| \le
\langle v, e \rangle_{\mathbb{R}}\}$ in a real inner product space $V$. -/
def albertiCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) (σ : ℝ) : Set V :=
  {v : V | (1 - σ ^ 2) * ‖v‖ ≤ ⟪v, e⟫_ℝ}

lemma albertiCone_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) (σ : ℝ) : albertiCone e σ = {v : V | (1 - σ ^ 2) * ‖v‖ ≤ ⟪v, e⟫_ℝ} := rfl

@[simp, grind =]
lemma mem_albertiCone_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : V} {σ : ℝ} {v : V} : v ∈ albertiCone e σ ↔ (1 - σ ^ 2) * ‖v‖ ≤ ⟪v, e⟫_ℝ := Iff.rfl

/-- Bridge to `EuclideanGeometry.directionalCone` for $\sigma \in [0, 1]$. -/
theorem albertiCone_eq_directionalCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    albertiCone e σ = EuclideanGeometry.directionalCone 0 e (Real.arccos (1 - σ ^ 2)) := by
  have hcos : Real.cos (Real.arccos (1 - σ ^ 2)) = 1 - σ ^ 2 :=
    Real.cos_arccos (by nlinarith [hσ.1, hσ.2]) (by nlinarith [sq_nonneg σ])
  ext v
  simp [albertiCone_def, EuclideanGeometry.mem_directionalCone_iff, hcos, mul_comm, real_inner_comm]

/-- `albertiCone e σ` is closed in $V$. -/
theorem isClosed_albertiCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) (σ : ℝ) : IsClosed (albertiCone e σ) :=
  isClosed_le (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)

/-- For $\sigma^2 \le 1$, `albertiCone e σ` is convex over $\mathbb{R}$. -/
theorem convex_albertiCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) {σ : ℝ} (hσ : σ ^ 2 ≤ 1) : Convex ℝ (albertiCone e σ) := by
  intro x hx y hy a b ha hb _
  rw [mem_albertiCone_iff] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    (1 - σ ^ 2) * ‖a • x + b • y‖
      ≤ (1 - σ ^ 2) * (‖a • x‖ + ‖b • y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith)
    _ = a * ((1 - σ ^ 2) * ‖x‖) + b * ((1 - σ ^ 2) * ‖y‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
    _ ≤ a * ⟪x, e⟫_ℝ + b * ⟪y, e⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- A map $g : B \to V$ is a *$C$-curve* if $g(s) - g(t) \in C \setminus \{0\}$ whenever $t < s$. -/
def IsConeCurve {V : Type*} [AddGroup V] (C : Set V) {B : Set ℝ} (g : B → V) : Prop :=
  ∀ t s : B, (t : ℝ) < (s : ℝ) → g s - g t ∈ C \ {0}

@[simp, grind =]
lemma isConeCurve_iff {V : Type*} [AddGroup V] {C : Set V} {B : Set ℝ} {g : B → V} :
    IsConeCurve C g ↔ ∀ t s : B, (t : ℝ) < (s : ℝ) → g s - g t ∈ C \ {0} := Iff.rfl

/-- A curve fragment $\gamma \in \Gamma(X)$ goes in the $\psi$-direction of a cone $C \subseteq V$
if $\psi \circ \gamma$ is a $C$-curve. -/
def CurveFragment.InConeDirection {X V : Type*} [MetricSpace X] [AddGroup V]
    (γ : CurveFragment X) (ψ : X → V) (C : Set V) : Prop :=
  IsConeCurve C (ψ ∘ γ.toFun)

@[simp, grind =]
lemma CurveFragment.inConeDirection_iff {X V : Type*} [MetricSpace X] [AddGroup V]
    {γ : CurveFragment X} {ψ : X → V} {C : Set V} :
    γ.InConeDirection ψ C ↔ ∀ t s : γ.dom, (t : ℝ) < (s : ℝ) →
      ψ (γ.toFun s) - ψ (γ.toFun t) ∈ C \ {0} := Iff.rfl

/-- Cones $(C_i)_{i \in \iota}$ in $V$ are linearly independent if every choice of nonzero vectors
$v_i \in C_i \setminus \{0\}$ is linearly independent over $\mathbb{R}$. -/
def AreIndependentCones {ι V : Type*} [AddCommGroup V] [Module ℝ V] (C : ι → Set V) : Prop :=
  ∀ v : ι → V, (∀ i, v i ∈ C i \ {0}) → LinearIndependent ℝ v

@[simp, grind =]
lemma areIndependentCones_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V] {C : ι → Set V} :
    AreIndependentCones C ↔ ∀ v : ι → V, (∀ i, v i ∈ C i \ {0}) → LinearIndependent ℝ v := Iff.rfl

/-- Vectors $(v_i)_{i \in \iota}$ are $\xi$-separated if
$\xi \|\lambda_i v_i\| < \|\sum_j \lambda_j v_j\|$ for every $\lambda \ne 0$ and every $i$. -/
def AreXiSeparatedVectors {ι V : Type*} [Fintype ι] [SeminormedAddCommGroup V] [Module ℝ V]
    (ξ : ℝ) (v : ι → V) : Prop :=
  ∀ lam : ι → ℝ, lam ≠ 0 → ∀ i : ι, ξ * ‖lam i • v i‖ < ‖∑ j : ι, lam j • v j‖

@[simp, grind =]
lemma areXiSeparatedVectors_iff {ι V : Type*} [Fintype ι] [SeminormedAddCommGroup V] [Module ℝ V]
    {ξ : ℝ} {v : ι → V} :
    AreXiSeparatedVectors ξ v ↔
      ∀ lam : ι → ℝ, lam ≠ 0 → ∀ i : ι, ξ * ‖lam i • v i‖ < ‖∑ j : ι, lam j • v j‖ := Iff.rfl

/-- Cones $(C_i)_{i \in \iota}$ are $\xi$-separated if every choice $v_i \in C_i \setminus \{0\}$
is $\xi$-separated. -/
def AreXiSeparatedCones {ι V : Type*} [Fintype ι] [SeminormedAddCommGroup V] [Module ℝ V]
    (ξ : ℝ) (C : ι → Set V) : Prop :=
  ∀ v : ι → V, (∀ i, v i ∈ C i \ {0}) → AreXiSeparatedVectors ξ v

@[simp, grind =]
lemma areXiSeparatedCones_iff {ι V : Type*} [Fintype ι] [SeminormedAddCommGroup V] [Module ℝ V]
    {ξ : ℝ} {C : ι → Set V} :
    AreXiSeparatedCones ξ C ↔
      ∀ v : ι → V, (∀ i, v i ∈ C i \ {0}) → AreXiSeparatedVectors ξ v := Iff.rfl

/-- Every family of $\xi$-separated cones with $\xi \ge 0$ is linearly independent. -/
theorem AreXiSeparatedCones.areIndependentCones {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ξ : ℝ} (hξ : 0 ≤ ξ) {C : ι → Set V} (hC : AreXiSeparatedCones ξ C) :
    AreIndependentCones C := by
  intro v hv; rw [Fintype.linearIndependent_iff]
  intro lam hsum i; by_contra hne
  have hsep := hC v hv lam (fun h0 ↦ hne (congrFun h0 i)) i
  rw [hsum, norm_zero] at hsep
  linarith [mul_nonneg hξ (norm_nonneg (lam i • v i))]

end Cones

/-! ### Part 4: Nearest-Point Borel Selectors on Fixed and Moving Compact Sets -/

section NearestPointSelectors

/-- For any nonempty compact subset $K$ of a metric Borel space $X$, there exists a Borel-measurable
nearest-point projection $\pi : X \to X$ with $\pi(x) \in K$ and
$\mathrm{dist}(x, \pi(x)) = \mathrm{infDist}(x, K)$ for all $x \in X$. -/
theorem exists_measurable_nearestPoint_compact {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : Set X} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ∃ π : X → X, Measurable π ∧ ∀ x : X, π x ∈ K ∧ dist x (π x) = Metric.infDist x K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : PolishSpace K := inferInstance
  let Φ : X → Set K := fun x ↦ {y : K | dist x y.val ≤ Metric.infDist x K}
  have hΦ_ne : ∀ x : X, (Φ x).Nonempty := fun x ↦ by
    obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn hK_ne
      (continuous_const.dist continuous_id).continuousOn
    exact ⟨⟨y, hyK⟩, (Metric.le_infDist hK_ne).mpr fun z hz ↦ hy_min hz⟩
  have hΦ_closed : ∀ x : X, IsClosed (Φ x) := fun x ↦
    isClosed_le (continuous_const.dist continuous_subtypeVal) continuous_const
  have hΦ_eff : IsEffrosMeasurable Φ := by
    rw [isEffrosMeasurable_iff]
    intro U hU_open
    rcases U.eq_empty_or_nonempty with rfl | hU_ne
    · simp
    · have hpre_cb : ∀ C : Set K, IsClosed C → MeasurableSet (SetValuedMap.preimage Φ C) := by
        intro C hC_closed
        rcases C.eq_empty_or_nonempty with rfl | hC_ne
        · simp
        · have hC_comp : IsCompact (Subtype.val '' C) :=
            hC_closed.isCompact.image continuous_subtypeVal
          have heq : SetValuedMap.preimage Φ C =
              {x : X | Metric.infDist x (Subtype.val '' C) ≤ Metric.infDist x K} := by
            ext x
            simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff, Φ]
            constructor
            · rintro ⟨y, hy_le, hyC⟩
              exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem Subtype.val hyC)).trans
                hy_le
            · intro hle
              obtain ⟨z, hz, hz_min⟩ := hC_comp.exists_isMinOn (hC_ne.image _)
                (continuous_const.dist continuous_id).continuousOn
              rcases hz with ⟨y, hyC, rfl⟩
              have hy_eq : dist x y.val ≤ Metric.infDist x (Subtype.val '' C) :=
                (Metric.le_infDist (hC_ne.image _)).mpr fun w hw ↦ hz_min hw
              exact ⟨y, hy_eq.trans hle, hyC⟩
          rw [heq]
          exact (isClosed_le (Metric.continuous_infDist_pt _)
            (Metric.continuous_infDist_pt _)).measurableSet
      have : Nonempty K := hK_ne.to_subtype
      let d : ℕ → K := TopologicalSpace.denseSeq K
      have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq K
      let Idx := {p : ℕ × ℚ // (0 : ℚ) < p.2 ∧ closedBall (d p.1) (p.2 : ℝ) ⊆ U}
      have hU_eq : U = ⋃ idx : Idx, closedBall (d idx.val.1) (idx.val.2 : ℝ) := by
        ext y; simp only [Set.mem_iUnion]; constructor
        · intro hyU
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
          obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt (half_pos hε)
          obtain ⟨n, hn⟩ := hd.exists_dist_lt y (by positivity : 0 < (q : ℝ))
          have hsub : closedBall (d n) (q : ℝ) ⊆ U := fun w hw ↦ hball <| by
            rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
            have htri := dist_triangle w (d n) y
            rw [dist_comm (d n) y] at htri; linarith
          exact ⟨⟨(n, q), hq_pos, hsub⟩, Metric.mem_closedBall.mpr hn.le⟩
        · rintro ⟨idx, hy⟩; exact idx.property.2 hy
      have hpre_eq : SetValuedMap.preimage Φ U =
          ⋃ idx : Idx, SetValuedMap.preimage Φ (closedBall (d idx.val.1) (idx.val.2 : ℝ)) := by
        conv_lhs => rw [hU_eq]
        exact SetValuedMap.preimage_iUnion Φ _
      rw [hpre_eq]
      exact MeasurableSet.iUnion fun idx ↦ hpre_cb _ isClosed_closedBall
  obtain ⟨φ, hφ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne hΦ_closed
    hΦ_eff
  obtain ⟨hφ_meas, hφ_mem⟩ := isEverywhereMeasurableSelection_iff.mp hφ
  refine ⟨fun x ↦ (φ x).val, measurable_subtypeVal.comp hφ_meas, fun x ↦ ⟨(φ x).property, ?_⟩⟩
  exact le_antisymm (hφ_mem x) (Metric.infDist_le_dist_of_mem (φ x).property)

/-- Universal Borel nearest-point selector on $X \times \mathcal{K}(X)$ for a proper metric Borel
space $X$: there exists a Borel-measurable map $\pi : X \times \mathrm{NonemptyCompacts}\ X \to X$
with $\pi(x, K) \in K$ and $\mathrm{dist}(x, \pi(x, K)) = \mathrm{infDist}(x, K)$. -/
theorem exists_measurable_nearestPoint_prod {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ π : X × NonemptyCompacts X → X, Measurable π ∧
      ∀ p : X × NonemptyCompacts X,
        π p ∈ (p.2 : Set X) ∧ dist p.1 (π p) = Metric.infDist p.1 (p.2 : Set X) := by
  rcases isEmpty_or_nonempty X with _ | hneX
  · refine ⟨fun p ↦ isEmptyElim p.1, ?_, fun p ↦ isEmptyElim p.1⟩
    intro s _; convert MeasurableSet.empty; ext p; exact isEmptyElim p.1
  have : PolishSpace X := inferInstance
  let Ψ : X × NonemptyCompacts X → Set X := fun p ↦
    {y : X | y ∈ (p.2 : Set X) ∧ dist p.1 y ≤ Metric.infDist p.1 (p.2 : Set X)}
  have hΨ_ne : ∀ p, (Ψ p).Nonempty := fun p ↦ by
    obtain ⟨y, hyK, hy_min⟩ := p.2.isCompact.exists_isMinOn p.2.nonempty
      (continuous_const.dist continuous_id).continuousOn
    exact ⟨y, hyK, (Metric.le_infDist p.2.nonempty).mpr fun z hz ↦ hy_min hz⟩
  have hΨ_closed : ∀ p, IsClosed (Ψ p) := fun p ↦
    p.2.isCompact.isClosed.inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  have hgraph_closed : IsClosed (SetValuedMap.graph Ψ) := by
    have heq : SetValuedMap.graph Ψ =
        ((fun q : (X × NonemptyCompacts X) × X ↦ (q.1.2, q.2)) ⁻¹'
          NonemptyCompacts.incidenceSet X) ∩
          {q : (X × NonemptyCompacts X) × X |
            dist q.1.1 q.2 ≤ Metric.infDist q.1.1 (q.1.2 : Set X)} := rfl
    rw [heq]
    exact (NonemptyCompacts.isClosed_incidenceSet.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).inter
      (isClosed_le ((continuous_fst.comp continuous_fst).dist continuous_snd)
        (NonemptyCompacts.lipschitz_infDist.continuous.comp continuous_fst))
  have hΨ_eff : IsEffrosMeasurable Ψ := by
    rw [isEffrosMeasurable_iff]
    intro U hU_open
    have hpre_cb : ∀ (z : X) (r : ℝ), MeasurableSet (SetValuedMap.preimage Ψ (closedBall z r)) :=
      fun z r ↦ by
        let B : Set X := closedBall z r
        have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall z r)
        let G : Set ((X × NonemptyCompacts X) × B) :=
          (fun q : (X × NonemptyCompacts X) × B ↦ (q.1, q.2.val)) ⁻¹' SetValuedMap.graph Ψ
        have hG_closed : IsClosed G := hgraph_closed.preimage
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
        have heq : SetValuedMap.preimage Ψ B = Prod.fst '' G := by
          ext p
          simp [G, SetValuedMap.mem_preimage_iff, Set.Nonempty, SetValuedMap.mem_graph_iff,
            and_comm]
        rw [heq]
        exact (isClosedMap_fst_of_compactSpace G hG_closed).measurableSet
    let d : ℕ → X := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    let Idx := {p : ℕ × ℚ // (0 : ℚ) < p.2 ∧ closedBall (d p.1) (p.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ idx : Idx, closedBall (d idx.val.1) (idx.val.2 : ℝ) := by
      ext y; simp only [Set.mem_iUnion]; constructor
      · intro hyU
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
        obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt (half_pos hε)
        obtain ⟨n, hn⟩ := hd.exists_dist_lt y (by positivity : 0 < (q : ℝ))
        have hsub : closedBall (d n) (q : ℝ) ⊆ U := fun w hw ↦ hball <| by
          rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
          have htri := dist_triangle w (d n) y
          rw [dist_comm (d n) y] at htri; linarith
        exact ⟨⟨(n, q), hq_pos, hsub⟩, Metric.mem_closedBall.mpr hn.le⟩
      · rintro ⟨idx, hy⟩; exact idx.property.2 hy
    have hpre_eq : SetValuedMap.preimage Ψ U =
        ⋃ idx : Idx, SetValuedMap.preimage Ψ (closedBall (d idx.val.1) (idx.val.2 : ℝ)) := by
      conv_lhs => rw [hU_eq]
      exact SetValuedMap.preimage_iUnion Ψ _
    rw [hpre_eq]
    exact MeasurableSet.iUnion fun idx ↦ hpre_cb _ _
  obtain ⟨π, hπ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΨ_ne hΨ_closed
    hΨ_eff
  obtain ⟨hπ_meas, hπ_mem⟩ := isEverywhereMeasurableSelection_iff.mp hπ
  refine ⟨π, hπ_meas, fun p ↦ ⟨(hπ_mem p).1, ?_⟩⟩
  exact le_antisymm (hπ_mem p).2 (Metric.infDist_le_dist_of_mem (hπ_mem p).1)

/-- Moving-compact nearest-point measurable selection: for any measurable map
$\Psi : T \to \mathrm{NonemptyCompacts}\ X$ and measurable $f : T \to X$ into a proper metric Borel
space $X$, there exists a measurable selector $\sigma : T \to X$ with $\sigma(t) \in \Psi(t)$ and
$\mathrm{dist}(f(t), \sigma(t)) = \mathrm{infDist}(f(t), \Psi(t))$ for all $t \in T$. -/
theorem exists_measurable_nearestPoint_moving_compact {T X : Type*} [MeasurableSpace T]
    [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : T → X} (hf : Measurable f) {Ψ : T → NonemptyCompacts X}
    (hΨ : Measurable Ψ) :
    ∃ σ : T → X, Measurable σ ∧
      ∀ t : T, σ t ∈ (Ψ t : Set X) ∧ dist (f t) (σ t) = Metric.infDist (f t) (Ψ t : Set X) := by
  obtain ⟨π, hπ_meas, hπ_spec⟩ := exists_measurable_nearestPoint_prod (X := X)
  exact ⟨fun t ↦ π (f t, Ψ t), hπ_meas.comp (hf.prodMk hΨ), fun t ↦ hπ_spec (f t, Ψ t)⟩

end NearestPointSelectors

end MeasureTheory
