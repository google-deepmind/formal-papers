module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Curve Variation, Discrete Chain Length, and Rectifiability

This module formalizes extended and real discrete chain lengths and endpoint diameters along finite
parameter chains, total curve length (`curveLength`) as global variation `eVariationOn · Set.univ`,
and rectifiable curves (`IsRectifiableCurve`) in extended pseudometric and pseudometric spaces.

Building on `Mathlib` and `TauCeti`, we establish monotone and strictly monotone finite-chain
supremum characterizations of `curveLength`, functoriality under Lipschitz maps and isometries,
pointwise filter lower semicontinuity, seminormed additive group subadditivity, the compact-interval
one-dimensional Hausdorff measure identity for continuous curves injective on the open interior,
the discrete-to-continuous rectifiability bridge relating chain lengths to chain diameters, and
explicit rectifiable and bounded-range unrectifiable curve witnesses.

## Main declarations

- `ediscreteChainLength`, `ediscreteChainDiam`: extended discrete chain length and endpoint
  extended diameter of $\gamma : I \to X$ along $t : \mathrm{Fin}\,(m + 1) \to I$.
- `discreteChainLength`, `discreteChainDiam`: real-valued discrete chain length and endpoint
  diameter on pseudometric spaces, bridged via `ediscreteChainLength_eq_ofReal` and
  `ediscreteChainDiam_eq_ofReal`.
- `curveLength`, `IsRectifiableCurve`, `isRectifiableCurve_iff_boundedVariationOn`,
  `curveLength_domRestrict`, `isRectifiableCurve_domRestrict_iff_boundedVariationOn`: total curve
  variation on `Set.univ`, rectifiability predicate `curveLength γ < ⊤`, and subset restriction.
- `curveLength_eq_iSup_monotone`, `curveLength_eq_iSup_strictMono`: unconditional finite-chain
  supremum characterizations over monotone and strictly monotone chains.
- `LipschitzWith.curveLength_comp_le`, `LipschitzWith.isRectifiableCurve_comp`,
  `Isometry.curveLength_comp`, `Isometry.isRectifiableCurve_comp_iff`: Lipschitz and isometric
  functoriality.
- `curveLength_le_liminf_of_eventually_le`,
  `isRectifiableCurve_of_tendsto_of_eventually_curveLength_le`: filter lower semicontinuity of
  total curve length and rectifiability of pointwise limits.
- `curveLength_add_le`, `curveLength_neg`, `curveLength_sub_le`, `IsRectifiableCurve.add`,
  `IsRectifiableCurve.neg`, `IsRectifiableCurve.sub`: seminormed additive group calculus.
- `curveLength_Icc_eq_hausdorffMeasure`,
  `isRectifiableCurve_Icc_iff_hausdorffMeasure_range_lt_top`,
  `curveLength_restrict_Icc_eq_hausdorffMeasure`,
  `isRectifiableCurve_restrict_Icc_iff_hausdorffMeasure_lt_top`: coincidence of compact-interval
  curve length with one-dimensional Hausdorff trace measure $\mathcal{H}^1(\gamma([a, b]))$.
- `ediscreteChainDiam_le_ediscreteChainLength`, `ediscreteChainLength_le_curveLength`,
  `discreteChainDiam_le_discreteChainLength`, `ofReal_discreteChainLength_le_curveLength`,
  `curveLength_le_of_ediscreteChainLength_le`, `isRectifiableCurve_of_ediscreteChainLength_le`,
  `curveLength_le_of_discreteChainLength_le`, `isRectifiableCurve_of_discreteChainLength_le`,
  `not_isRectifiableCurve_of_forall_exists_monotone_discreteChainLength_gt`,
  `exists_strictMono_discreteChainLength_gt_of_not_isRectifiableCurve`: polygon triangle
  inequalities, discrete-to-continuous rectifiability bounds, and unrectifiability criteria.
- `curveLength_unitInterval_val`, `isRectifiableCurve_unitInterval_val`,
  `discreteChainLength_id_eq_discreteChainDiam`, `curveLength_id_real_eq_top`,
  `not_isRectifiableCurve_id_real`, `harmonicSpikeCurve`, `isBounded_range_harmonicSpikeCurve`,
  `not_isRectifiableCurve_harmonicSpikeCurve`,
  `exists_strictMono_discreteChainLength_harmonicSpikeCurve_gt`: explicit rectifiable, unbounded
  unrectifiable, and bounded-range unrectifiable witnesses and chord-arc independence.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### Extended Discrete Chains, Curve Length, and Rectifiability -/

section PseudoEMetricChain

variable {I X : Type*} [PseudoEMetricSpace X]

/-- Extended discrete chain length
$\sum_{i \in \mathrm{Fin}\,m} d_e(\gamma(t_i), \gamma(t_{i+1})) \in [0, \infty]$ of a map
$\gamma : I \to X$ along a finite chain $t : \mathrm{Fin}\,(m + 1) \to I$ in an extended
pseudometric space. -/
noncomputable def ediscreteChainLength {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) : ℝ≥0∞ :=
  ∑ i : Fin m, edist (γ (t i.castSucc)) (γ (t i.succ))

/-- Definitional evaluation and simp normal form for `ediscreteChainLength γ t`. -/
@[simp, grind =]
theorem ediscreteChainLength_apply {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    ediscreteChainLength γ t = ∑ i : Fin m, edist (γ (t i.castSucc)) (γ (t i.succ)) := rfl

/-- Extended discrete chain diameter $d_e(\gamma(t_0), \gamma(t_m)) \in [0, \infty]$ of a map
$\gamma : I \to X$ between the endpoints of a finite chain $t : \mathrm{Fin}\,(m + 1) \to I$. -/
def ediscreteChainDiam {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) : ℝ≥0∞ :=
  edist (γ (t 0)) (γ (t (Fin.last m)))

/-- Definitional evaluation and simp normal form for `ediscreteChainDiam γ t`. -/
@[simp, grind =]
theorem ediscreteChainDiam_apply {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    ediscreteChainDiam γ t = edist (γ (t 0)) (γ (t (Fin.last m))) := rfl

/-- Extended polygon triangle inequality: the endpoint extended distance of any finite chain is at
most its extended discrete chain length. -/
theorem ediscreteChainDiam_le_ediscreteChainLength {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    ediscreteChainDiam γ t ≤ ediscreteChainLength γ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ediscreteChainDiam_apply, ediscreteChainLength_apply, Fin.sum_univ_castSucc]
    refine (edist_triangle (γ (t 0)) (γ (t (Fin.last m).castSucc))
      (γ (t (Fin.last (m + 1))))).trans (add_le_add ?_ ?_)
    · simpa only [ediscreteChainDiam_apply, ediscreteChainLength_apply, Fin.castSucc_zero,
        Fin.succ_castSucc] using ih (fun i ↦ t i.castSucc)
    · simp

private lemma sum_range_edist_eq_ediscreteChainLength (γ : I → X) (m : ℕ) (u : ℕ → I) :
    (∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i))) =
      ediscreteChainLength γ (fun i : Fin (m + 1) ↦ u i.val) := by
  rw [ediscreteChainLength_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_comm]; rfl

end PseudoEMetricChain

section PseudoEMetricCurve

variable {I X : Type*} [LinearOrder I] [PseudoEMetricSpace X]

/-- Total length (extended total variation) of a curve $\gamma : I \to X$ over its entire linearly
ordered parameter domain $I$, valued in $[0, \infty]$. -/
noncomputable def curveLength (γ : I → X) : ℝ≥0∞ := eVariationOn γ univ

/-- Definitional unfolding of `curveLength` as `eVariationOn γ Set.univ`. -/
theorem curveLength_def (γ : I → X) : curveLength γ = eVariationOn γ univ := rfl

/-- A curve $\gamma : I \to X$ in an extended pseudometric space is *rectifiable* if its total
length `curveLength γ` is finite. -/
def IsRectifiableCurve (γ : I → X) : Prop := curveLength γ < ⊤

/-- Definitional unfolding of `IsRectifiableCurve`. -/
theorem isRectifiableCurve_def (γ : I → X) : IsRectifiableCurve γ = (curveLength γ < ⊤) := rfl

/-- Characterization of `IsRectifiableCurve γ` as `curveLength γ < ⊤`. -/
@[simp, grind =]
theorem isRectifiableCurve_iff {γ : I → X} : IsRectifiableCurve γ ↔ curveLength γ < ⊤ := Iff.rfl

/-- A curve $\gamma : I \to X$ is rectifiable if and only if it has bounded variation on
`Set.univ`. -/
theorem isRectifiableCurve_iff_boundedVariationOn {γ : I → X} :
    IsRectifiableCurve γ ↔ BoundedVariationOn γ univ :=
  lt_top_iff_ne_top

/-- Along any monotone finite chain $t : \mathrm{Fin}\,(m + 1) \to I$, the extended discrete chain
length is bounded above by `curveLength γ`. -/
theorem ediscreteChainLength_le_curveLength {m : ℕ} {γ : I → X} {t : Fin (m + 1) → I}
    (ht : Monotone t) : ediscreteChainLength γ t ≤ curveLength γ := by
  let u : ℕ → I := fun k ↦ if h : k < m + 1 then t ⟨k, h⟩ else t (Fin.last m)
  have hu : Monotone u := by
    intro i j hij; dsimp only [u]
    split_ifs with hi hj hj
    · exact ht (Fin.mk_le_mk.mpr hij)
    · exact ht (Fin.le_last _)
    · omega
    · exact le_rfl
  have hsum := eVariationOn.sum_le (f := γ) (n := m) hu fun _ ↦ mem_univ _
  have hu_eq : (fun i : Fin (m + 1) ↦ u i.val) = t := by
    ext i; simp only [u, i.isLt, ↓reduceDIte]
  rw [sum_range_edist_eq_ediscreteChainLength, hu_eq] at hsum
  exact hsum

/-- Unconditional supremum characterization of `curveLength` over all finite monotone parameter
chains. When $I$ is empty, both sides equal $0$. -/
theorem curveLength_eq_iSup_monotone (γ : I → X) :
    curveLength γ =
      ⨆ (m : ℕ) (t : {t : Fin (m + 1) → I // Monotone t}), ediscreteChainLength γ t.val := by
  refine le_antisymm ?_ (iSup₂_le fun _ t ↦ ediscreteChainLength_le_curveLength t.property)
  rw [curveLength_def, eVariationOn]
  refine iSup_le fun ⟨m, u, hu, _⟩ ↦ ?_
  rw [sum_range_edist_eq_ediscreteChainLength]
  exact le_iSup₂_of_le m ⟨fun i ↦ u i.val, fun _ _ hij ↦ hu hij⟩ le_rfl

/-- Unconditional supremum characterization of `curveLength` over all finite strictly monotone
parameter chains. When $I$ is empty or a singleton, both sides equal $0$. -/
theorem curveLength_eq_iSup_strictMono (γ : I → X) :
    curveLength γ =
      ⨆ (m : ℕ) (t : {t : Fin (m + 1) → I // StrictMono t}), ediscreteChainLength γ t.val := by
  refine le_antisymm ?_ (iSup₂_le fun _ t ↦ ediscreteChainLength_le_curveLength t.property.monotone)
  rw [curveLength_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨m, u, hu, _⟩ ↦ ?_
  rw [sum_range_edist_eq_ediscreteChainLength]
  refine le_iSup₂_of_le m ⟨fun i ↦ u i.val, fun i j hij ↦ ?_⟩ le_rfl
  exact hu (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij

/-- Every constant curve has zero total length. -/
@[simp]
theorem curveLength_const (x : X) : curveLength (fun _ : I ↦ x) = 0 := by
  rw [curveLength_def]
  exact eVariationOn.constant_on (subsingleton_singleton.anti (image_subset_iff.mpr fun _ _ ↦ rfl))

/-- Total curve length is invariant under pointwise equality of curves. -/
theorem curveLength_congr {γ η : I → X} (h : ∀ t, γ t = η t) : curveLength γ = curveLength η :=
  congrArg curveLength (funext h)

/-- Restricting the domain of a curve $\gamma : I \to X$ to a subset $s \subseteq I$ (with the
induced subtype linear order) has `curveLength` equal to `eVariationOn γ s`. -/
theorem curveLength_domRestrict (γ : I → X) (s : Set I) :
    curveLength (s.domRestrict γ) = eVariationOn γ s := by
  rw [curveLength_def, domRestrict_eq,
    eVariationOn.comp_eq_of_monotoneOn γ Subtype.val (fun _ _ _ _ h ↦ h), image_univ,
    Subtype.range_coe]

/-- The domain restriction of $\gamma : I \to X$ to $s \subseteq I$ is rectifiable if and only if
$\gamma$ has bounded variation on $s$. -/
theorem isRectifiableCurve_domRestrict_iff_boundedVariationOn {γ : I → X} {s : Set I} :
    IsRectifiableCurve (s.domRestrict γ) ↔ BoundedVariationOn γ s := by
  rw [isRectifiableCurve_iff, curveLength_domRestrict, BoundedVariationOn, lt_top_iff_ne_top]

namespace IsRectifiableCurve

/-- Every constant curve is rectifiable. -/
theorem const (x : X) : IsRectifiableCurve (fun _ : I ↦ x) := by simp

/-- Rectifiability is preserved under pointwise equality of curves. -/
theorem congr {γ η : I → X} (hγ : IsRectifiableCurve γ) (h : ∀ t, γ t = η t) :
    IsRectifiableCurve η :=
  funext h ▸ hγ

end IsRectifiableCurve

/-- Filter lower semicontinuity of `curveLength`: if `curveLength (F j) ≤ u j` eventually along a
filter `l` and `F j` converges pointwise to `γ`, then `curveLength γ ≤ liminf u l`. -/
theorem curveLength_le_liminf_of_eventually_le {ι : Type*} {l : Filter ι} {γ : I → X}
    {F : ι → I → X} {u : ι → ℝ≥0∞} (hu : ∀ᶠ j in l, curveLength (F j) ≤ u j)
    (hγ : ∀ t, Tendsto (fun j ↦ F j t) l (𝓝 (γ t))) :
    curveLength γ ≤ liminf u l :=
  TauCeti.eVariationOn_le_liminf_of_eventually_le hu fun t _ ↦ hγ t

/-- If a family of curves `F j` along a nontrivial filter `l` eventually satisfies
`curveLength (F j) ≤ C` and converges pointwise to `γ`, then `curveLength γ ≤ C`. -/
theorem curveLength_le_of_tendsto_of_eventually_curveLength_le {ι : Type*} {l : Filter ι}
    [l.NeBot] {γ : I → X} {F : ι → I → X} {C : ℝ≥0∞}
    (hu : ∀ᶠ j in l, curveLength (F j) ≤ C)
    (hγ : ∀ t, Tendsto (fun j ↦ F j t) l (𝓝 (γ t))) :
    curveLength γ ≤ C := by
  simpa only [liminf_const] using curveLength_le_liminf_of_eventually_le hu hγ

/-- Pointwise limit preservation of rectifiability: if `curveLength (F j) ≤ C` eventually along a
nontrivial filter `l` with `C < ⊤` and `F j` converges pointwise to `γ`, then `γ` is
rectifiable. -/
theorem isRectifiableCurve_of_tendsto_of_eventually_curveLength_le {ι : Type*} {l : Filter ι}
    [l.NeBot] {γ : I → X} {F : ι → I → X} {C : ℝ≥0∞} (hC : C < ⊤)
    (hu : ∀ᶠ j in l, curveLength (F j) ≤ C)
    (hγ : ∀ t, Tendsto (fun j ↦ F j t) l (𝓝 (γ t))) :
    IsRectifiableCurve γ :=
  (curveLength_le_of_tendsto_of_eventually_curveLength_le hu hγ).trans_lt hC

/-- Extended discrete-to-continuous rectifiability bound: if every strictly monotone finite chain
satisfies `ediscreteChainLength γ t ≤ K * ediscreteChainDiam γ t`, then
`curveLength γ ≤ K * Metric.ediam (Set.range γ)`. -/
theorem curveLength_le_of_ediscreteChainLength_le {γ : I → X} {K : ℝ≥0∞}
    (hchain : ∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono t →
      ediscreteChainLength γ t ≤ K * ediscreteChainDiam γ t) :
    curveLength γ ≤ K * Metric.ediam (range γ) := by
  rw [curveLength_eq_iSup_strictMono]
  refine iSup₂_le fun m t ↦ (hchain m t.val t.property).trans ?_
  gcongr
  exact Metric.edist_le_ediam_of_mem (mem_range_self _) (mem_range_self _)

/-- If `K ≠ ⊤`, `Metric.ediam (Set.range γ) < ⊤`, and every strictly monotone chain satisfies
`ediscreteChainLength γ t ≤ K * ediscreteChainDiam γ t`, then `γ` is rectifiable. -/
theorem isRectifiableCurve_of_ediscreteChainLength_le {γ : I → X} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hdiam : Metric.ediam (range γ) < ⊤)
    (hchain : ∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono t →
      ediscreteChainLength γ t ≤ K * ediscreteChainDiam γ t) :
    IsRectifiableCurve γ :=
  (curveLength_le_of_ediscreteChainLength_le hchain).trans_lt
    (ENNReal.mul_lt_top hK.lt_top hdiam)

end PseudoEMetricCurve

/-! ### Functoriality Under Lipschitz Maps and Isometries -/

section Functoriality

variable {I X Y : Type*} [LinearOrder I] [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Postcomposing a curve with a `K`-Lipschitz map scales its total length by at most `K`. -/
theorem LipschitzWith.curveLength_comp_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    (γ : I → X) : curveLength (f ∘ γ) ≤ K * curveLength γ :=
  hf.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ _)

/-- Postcomposing a rectifiable curve with a `K`-Lipschitz map preserves rectifiability. -/
theorem LipschitzWith.isRectifiableCurve_comp {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    {γ : I → X} (hγ : IsRectifiableCurve γ) : IsRectifiableCurve (f ∘ γ) :=
  (hf.curveLength_comp_le γ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hγ)

/-- Postcomposing a curve with an isometry preserves its total length. -/
theorem Isometry.curveLength_comp {f : X → Y} (hf : Isometry f) (γ : I → X) :
    curveLength (f ∘ γ) = curveLength γ :=
  eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ hf.edist_eq (γ x) (γ y)

/-- Postcomposing a curve with an isometry preserves and reflects rectifiability. -/
theorem Isometry.isRectifiableCurve_comp_iff {f : X → Y} (hf : Isometry f) {γ : I → X} :
    IsRectifiableCurve (f ∘ γ) ↔ IsRectifiableCurve γ := by
  rw [isRectifiableCurve_iff, isRectifiableCurve_iff, hf.curveLength_comp γ]

end Functoriality

/-! ### Real-Valued Discrete Chains and the Discrete-to-Continuous Bridge -/

section PseudoMetricChain

variable {I X : Type*} [PseudoMetricSpace X]

/-- Real-valued discrete chain length
$L(\gamma, t) = \sum_{i \in \mathrm{Fin}\,m} d(\gamma(t_i), \gamma(t_{i+1}))$ of a map
$\gamma : I \to X$ along a finite chain $t : \mathrm{Fin}\,(m + 1) \to I$ in a pseudometric
space. -/
noncomputable def discreteChainLength {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) : ℝ :=
  ∑ i : Fin m, dist (γ (t i.castSucc)) (γ (t i.succ))

/-- Definitional evaluation and simp normal form for `discreteChainLength γ t`. -/
@[simp, grind =]
theorem discreteChainLength_apply {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    discreteChainLength γ t = ∑ i : Fin m, dist (γ (t i.castSucc)) (γ (t i.succ)) := rfl

/-- Real-valued discrete chain diameter $D(\gamma, t) = d(\gamma(t_0), \gamma(t_m))$ of a map
$\gamma : I \to X$ between the endpoints of a finite chain $t : \mathrm{Fin}\,(m + 1) \to I$. -/
def discreteChainDiam {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) : ℝ :=
  dist (γ (t 0)) (γ (t (Fin.last m)))

/-- Definitional evaluation and simp normal form for `discreteChainDiam γ t`. -/
@[simp, grind =]
theorem discreteChainDiam_apply {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    discreteChainDiam γ t = dist (γ (t 0)) (γ (t (Fin.last m))) := rfl

/-- On a pseudometric space, `ediscreteChainLength` coincides with
`ENNReal.ofReal (discreteChainLength γ t)`. -/
theorem ediscreteChainLength_eq_ofReal {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    ediscreteChainLength γ t = ENNReal.ofReal (discreteChainLength γ t) := by
  rw [ediscreteChainLength_apply, discreteChainLength_apply,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _

/-- On a pseudometric space, `ediscreteChainDiam` coincides with
`ENNReal.ofReal (discreteChainDiam γ t)`. -/
theorem ediscreteChainDiam_eq_ofReal {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    ediscreteChainDiam γ t = ENNReal.ofReal (discreteChainDiam γ t) :=
  edist_dist _ _

/-- The discrete chain diameter $D(\gamma, t)$ is nonnegative. -/
theorem discreteChainDiam_nonneg {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    0 ≤ discreteChainDiam γ t := dist_nonneg

/-- The discrete chain length $L(\gamma, t)$ is nonnegative. -/
theorem discreteChainLength_nonneg {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    0 ≤ discreteChainLength γ t :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Discrete polygon triangle inequality: for every map $\gamma : I \to X$ and finite chain
$t : \mathrm{Fin}\,(m + 1) \to I$, $D(\gamma, t) \le L(\gamma, t)$. -/
theorem discreteChainDiam_le_discreteChainLength {m : ℕ} (γ : I → X) (t : Fin (m + 1) → I) :
    discreteChainDiam γ t ≤ discreteChainLength γ t := by
  rw [← ENNReal.ofReal_le_ofReal_iff (discreteChainLength_nonneg γ t),
    ← ediscreteChainDiam_eq_ofReal, ← ediscreteChainLength_eq_ofReal]
  exact ediscreteChainDiam_le_ediscreteChainLength γ t

end PseudoMetricChain

section PseudoMetricCurve

variable {I X : Type*} [LinearOrder I] [PseudoMetricSpace X]

/-- Along any monotone finite chain $t : \mathrm{Fin}\,(m + 1) \to I$, the embedded discrete chain
length `ENNReal.ofReal (discreteChainLength γ t)` is at most `curveLength γ`. -/
theorem ofReal_discreteChainLength_le_curveLength {m : ℕ} {γ : I → X} {t : Fin (m + 1) → I}
    (ht : Monotone t) : ENNReal.ofReal (discreteChainLength γ t) ≤ curveLength γ := by
  rw [← ediscreteChainLength_eq_ofReal]
  exact ediscreteChainLength_le_curveLength ht

/-- Real discrete-to-continuous rectifiability bound: if $C \ge 0$ and
$L(\gamma, t) \le C\,D(\gamma, t)$ for every strictly monotone finite chain $t$, then
$\mathrm{curveLength}(\gamma) \le \mathrm{ofReal}(C)\,\mathrm{ediam}(\gamma(I))$. -/
theorem curveLength_le_of_discreteChainLength_le {γ : I → X} {C : ℝ} (hC : 0 ≤ C)
    (hchain : ∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono t →
      discreteChainLength γ t ≤ C * discreteChainDiam γ t) :
    curveLength γ ≤ ENNReal.ofReal C * Metric.ediam (range γ) := by
  refine curveLength_le_of_ediscreteChainLength_le fun m t ht ↦ ?_
  rw [ediscreteChainLength_eq_ofReal, ediscreteChainDiam_eq_ofReal, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hchain m t ht)

/-- If $\gamma : I \to X$ has metrically bounded range, $C \ge 0$, and
$L(\gamma, t) \le C\,D(\gamma, t)$ for every strictly monotone finite chain $t$, then $\gamma$ is
rectifiable. -/
theorem isRectifiableCurve_of_discreteChainLength_le {γ : I → X} {C : ℝ} (hC : 0 ≤ C)
    (hbd : Bornology.IsBounded (range γ))
    (hchain : ∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono t →
      discreteChainLength γ t ≤ C * discreteChainDiam γ t) :
    IsRectifiableCurve γ :=
  (curveLength_le_of_discreteChainLength_le hC hchain).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbd.ediam_ne_top.lt_top)

/-- Monotone chain divergence criterion: if for every $C \in \mathbb{R}$ there exists a monotone
finite chain $t$ with $L(\gamma, t) > C$, then $\gamma$ is not rectifiable. -/
theorem not_isRectifiableCurve_of_forall_exists_monotone_discreteChainLength_gt {γ : I → X}
    (h : ∀ C : ℝ, ∃ (m : ℕ) (t : Fin (m + 1) → I), Monotone t ∧ C < discreteChainLength γ t) :
    ¬ IsRectifiableCurve γ := by
  intro hrect
  rw [isRectifiableCurve_iff] at hrect
  obtain ⟨m, t, ht, hgt⟩ := h (curveLength γ).toReal
  have hle := ENNReal.toReal_mono hrect.ne (ofReal_discreteChainLength_le_curveLength ht)
  rw [ENNReal.toReal_ofReal (discreteChainLength_nonneg γ t)] at hle
  linarith

/-- Contrapositive discrete-to-continuous bridge: if $\gamma : I \to X$ has bounded range and is
not rectifiable, then for every $C \in \mathbb{R}$ there exists a strictly monotone finite chain
$t : \mathrm{Fin}\,(m + 1) \to I$ such that $C\,D(\gamma, t) < L(\gamma, t)$. -/
theorem exists_strictMono_discreteChainLength_gt_of_not_isRectifiableCurve {γ : I → X}
    (hbd : Bornology.IsBounded (range γ)) (hunrect : ¬ IsRectifiableCurve γ) (C : ℝ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → I), StrictMono t ∧
      C * discreteChainDiam γ t < discreteChainLength γ t := by
  by_contra! h
  exact hunrect <| isRectifiableCurve_of_discreteChainLength_le (le_max_right C 0) hbd
    fun m t ht ↦ (h m t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (discreteChainDiam_nonneg γ t))

end PseudoMetricCurve

/-! ### Seminormed Additive Group Calculus -/

section SeminormedAddCommGroup

variable {I X : Type*} [LinearOrder I] [SeminormedAddCommGroup X]

/-- Total curve length is subadditive under pointwise addition in a seminormed additive group. -/
theorem curveLength_add_le (γ η : I → X) : curveLength (γ + η) ≤ curveLength γ + curveLength η :=
  eVariationOn.add_le

/-- Pointwise negation of a curve in a seminormed additive group preserves its total length. -/
@[simp]
theorem curveLength_neg (γ : I → X) : curveLength (-γ) = curveLength γ := eVariationOn.neg

/-- The total length of the difference of two curves is bounded by the sum of their lengths. -/
theorem curveLength_sub_le (γ η : I → X) : curveLength (γ - η) ≤ curveLength γ + curveLength η :=
  eVariationOn.sub_le

namespace IsRectifiableCurve

/-- Pointwise sum of two rectifiable curves in a seminormed additive group is rectifiable. -/
theorem add {γ η : I → X} (hγ : IsRectifiableCurve γ) (hη : IsRectifiableCurve η) :
    IsRectifiableCurve (γ + η) :=
  (curveLength_add_le γ η).trans_lt (ENNReal.add_lt_top.mpr ⟨hγ, hη⟩)

/-- Pointwise negation of a rectifiable curve in a seminormed additive group is rectifiable. -/
theorem neg {γ : I → X} (hγ : IsRectifiableCurve γ) : IsRectifiableCurve (-γ) := by
  rwa [isRectifiableCurve_iff, curveLength_neg]

/-- Pointwise difference of two rectifiable curves in a seminormed additive group is
rectifiable. -/
theorem sub {γ η : I → X} (hγ : IsRectifiableCurve γ) (hη : IsRectifiableCurve η) :
    IsRectifiableCurve (γ - η) :=
  (curveLength_sub_le γ η).trans_lt (ENNReal.add_lt_top.mpr ⟨hγ, hη⟩)

end IsRectifiableCurve

end SeminormedAddCommGroup

/-! ### Compact-Interval Hausdorff Length Bridge -/

section HausdorffMeasure

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For a continuous curve $\gamma : \mathbb{R} \to X$ on $[a, b]$ that is injective on $(a, b)$,
the curve length of its domain restriction to $[a, b]$ equals the raw one-dimensional Hausdorff
measure $\mathcal{H}^1(\gamma([a, b]))$ of its trace. -/
theorem curveLength_restrict_Icc_eq_hausdorffMeasure {a b : ℝ} {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    curveLength ((Icc a b).domRestrict γ) =
      MeasureTheory.Measure.hausdorffMeasure 1 (γ '' Icc a b) := by
  rw [curveLength_domRestrict]
  exact hγ.eVariationOn_eq_hausdorffMeasure_image hinj

/-- A continuous curve $\gamma : \mathbb{R} \to X$ on $[a, b]$ injective on $(a, b)$ has
rectifiable domain restriction to $[a, b]$ if and only if its trace has finite one-dimensional
Hausdorff measure. -/
theorem isRectifiableCurve_restrict_Icc_iff_hausdorffMeasure_lt_top {a b : ℝ} {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    IsRectifiableCurve ((Icc a b).domRestrict γ) ↔
      MeasureTheory.Measure.hausdorffMeasure 1 (γ '' Icc a b) < ⊤ := by
  rw [isRectifiableCurve_iff, curveLength_restrict_Icc_eq_hausdorffMeasure hγ hinj]

/-- For a continuous curve $\gamma : [a, b] \to X$ into a Borel extended metric space that is
injective on $\{s \in [a, b] \mid a < s \land s < b\}$, `curveLength γ` equals the one-dimensional
Hausdorff measure $\mathcal{H}^1(\mathrm{range}\,\gamma)$. -/
theorem curveLength_Icc_eq_hausdorffMeasure {a b : ℝ} {γ : Icc a b → X} (hγ : Continuous γ)
    (hinj : InjOn γ {s : Icc a b | a < s.val ∧ s.val < b}) :
    curveLength γ = MeasureTheory.Measure.hausdorffMeasure 1 (range γ) := by
  rcases lt_or_ge b a with hba | hab
  · have hr : range γ = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨s, _⟩ ↦ hba.not_ge (s.property.1.trans s.property.2)
    rw [hr, MeasureTheory.measure_empty, curveLength_eq_iSup_monotone]
    exact ENNReal.iSup_eq_zero.mpr fun _ ↦ ENNReal.iSup_eq_zero.mpr fun t ↦
      False.elim (hba.not_ge ((t.val 0).property.1.trans (t.val 0).property.2))
  · let γ' : ℝ → X := IccExtend hab γ
    have hdom : (Icc a b).domRestrict γ' = γ := by
      ext s; exact IccExtend_of_mem hab γ s.property
    have hcont : ContinuousOn γ' (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hdom.symm ▸ hγ
    have hinj' : InjOn γ' (Ioo a b) := by
      intro x hx y hy hxy
      have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hy' : y ∈ Icc a b := Ioo_subset_Icc_self hy
      dsimp only [γ'] at hxy
      rw [IccExtend_of_mem hab γ hx', IccExtend_of_mem hab γ hy'] at hxy
      exact congrArg Subtype.val (hinj hx hy hxy)
    have himg : γ' '' Icc a b = range γ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (IccExtend_of_mem hab γ hx).symm⟩
      · rintro ⟨s, rfl⟩; exact ⟨s.val, s.property, IccExtend_of_mem hab γ s.property⟩
    rw [← himg, ← hdom]
    exact curveLength_restrict_Icc_eq_hausdorffMeasure hcont hinj'

/-- A continuous curve $\gamma : [a, b] \to X$ into a Borel extended metric space that is injective
on $\{s \in [a, b] \mid a < s \land s < b\}$ is rectifiable if and only if its trace has finite
one-dimensional Hausdorff measure. -/
theorem isRectifiableCurve_Icc_iff_hausdorffMeasure_range_lt_top {a b : ℝ} {γ : Icc a b → X}
    (hγ : Continuous γ) (hinj : InjOn γ {s : Icc a b | a < s.val ∧ s.val < b}) :
    IsRectifiableCurve γ ↔ MeasureTheory.Measure.hausdorffMeasure 1 (range γ) < ⊤ := by
  rw [isRectifiableCurve_iff, curveLength_Icc_eq_hausdorffMeasure hγ hinj]

end HausdorffMeasure

/-! ### Explicit Rectifiable and Unrectifiable Curve Witnesses -/

section Witnesses

/-- The canonical inclusion of the unit interval $[0, 1]$ into $\mathbb{R}$ has total curve length
equal to $1$. -/
@[simp]
theorem curveLength_unitInterval_val : curveLength (Subtype.val : unitInterval → ℝ) = 1 :=
  TauCeti.eVariationOn_subtypeVal_unitInterval

/-- The canonical inclusion of $[0, 1]$ into $\mathbb{R}$ is a rectifiable curve. -/
theorem isRectifiableCurve_unitInterval_val :
    IsRectifiableCurve (Subtype.val : unitInterval → ℝ) := by simp

/-- The global identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ is not rectifiable. -/
theorem not_isRectifiableCurve_id_real : ¬ IsRectifiableCurve (id : ℝ → ℝ) := by
  refine not_isRectifiableCurve_of_forall_exists_monotone_discreteChainLength_gt fun C ↦ ?_
  refine ⟨1, fun i : Fin 2 ↦ (i.val : ℝ) * (max C 0 + 1), fun i j hij ↦ ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  · simp only [discreteChainLength_apply, Fin.sum_univ_one, Fin.castSucc_zero, Fin.val_zero,
      Nat.cast_zero, zero_mul, Fin.succ_zero_eq_one, Fin.val_one, Nat.cast_one, one_mul, id_eq,
      Real.dist_eq, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    linarith [le_max_left C 0]

/-- The global identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ has infinite total curve
length. -/
theorem curveLength_id_real_eq_top : curveLength (id : ℝ → ℝ) = ⊤ := by
  by_contra h
  exact not_isRectifiableCurve_id_real (lt_top_iff_ne_top.mpr h)

/-- Bounded-range infinitely oscillating witness on $[0, 1]$ taking value $1$ at the harmonic points
$1 / (2k + 2)$ ($k \in \mathbb{N}$) and $0$ everywhere else. -/
noncomputable def harmonicSpikeCurve (t : unitInterval) : ℝ := by
  classical
  exact if ∃ k : ℕ, (t : ℝ) = 1 / ((2 * k + 2 : ℕ) : ℝ) then 1 else 0

/-- Indicator-function characterization of `harmonicSpikeCurve`. -/
theorem harmonicSpikeCurve_def (t : unitInterval) :
    harmonicSpikeCurve t =
      ({x : ℝ | ∃ k : ℕ, x = 1 / ((2 * k + 2 : ℕ) : ℝ)}.indicator 1 (t : ℝ)) := by
  classical
  simp [harmonicSpikeCurve, indicator_apply]

/-- `harmonicSpikeCurve` evaluates to $1$ at every point of the form $1 / (2k + 2)$. -/
theorem harmonicSpikeCurve_eq_one {t : unitInterval}
    (h : ∃ k : ℕ, (t : ℝ) = 1 / ((2 * k + 2 : ℕ) : ℝ)) : harmonicSpikeCurve t = 1 := by
  rw [harmonicSpikeCurve_def, indicator_of_mem h, Pi.one_apply]

/-- `harmonicSpikeCurve` evaluates to $0$ away from $\{1 / (2k + 2) : k \in \mathbb{N}\}$. -/
theorem harmonicSpikeCurve_eq_zero {t : unitInterval}
    (h : ¬ ∃ k : ℕ, (t : ℝ) = 1 / ((2 * k + 2 : ℕ) : ℝ)) : harmonicSpikeCurve t = 0 := by
  rw [harmonicSpikeCurve_def, indicator_of_notMem h]

/-- `harmonicSpikeCurve` vanishes at the left endpoint `0`. -/
@[simp]
theorem harmonicSpikeCurve_zero : harmonicSpikeCurve 0 = 0 := by
  refine harmonicSpikeCurve_eq_zero fun ⟨k, hk⟩ ↦ ?_
  have hpos : (0 : ℝ) < 1 / ((2 * k + 2 : ℕ) : ℝ) := by positivity
  linarith [show ((0 : unitInterval) : ℝ) = 0 from rfl]

/-- `harmonicSpikeCurve` vanishes at the right endpoint `1`. -/
@[simp]
theorem harmonicSpikeCurve_one : harmonicSpikeCurve 1 = 0 := by
  refine harmonicSpikeCurve_eq_zero fun ⟨k, hk⟩ ↦ ?_
  have hlt : 1 / ((2 * k + 2 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < 2 * k + 2)
  linarith [show ((1 : unitInterval) : ℝ) = 1 from rfl]

/-- Every value of `harmonicSpikeCurve` lies in $[0, 1]$. -/
theorem harmonicSpikeCurve_mem_Icc (t : unitInterval) : harmonicSpikeCurve t ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [harmonicSpikeCurve]; split_ifs <;> simp

/-- The image of `harmonicSpikeCurve` is metrically bounded in $\mathbb{R}$. -/
theorem isBounded_range_harmonicSpikeCurve : Bornology.IsBounded (range harmonicSpikeCurve) := by
  refine Metric.isBounded_Icc (a := (0 : ℝ)) (b := 1) |>.subset ?_
  rintro _ ⟨t, rfl⟩; exact harmonicSpikeCurve_mem_Icc t

private noncomputable def harmonicNode (n : ℕ) : unitInterval :=
  ⟨1 / ((n + 2 : ℕ) : ℝ), by positivity, div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩

private lemma harmonicNode_antitone : Antitone harmonicNode := fun i j hij ↦ by
  change (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ 1 / ((i + 2 : ℕ) : ℝ)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)

private lemma dist_harmonicSpikeCurve_harmonicNode_succ (n : ℕ) :
    dist (harmonicSpikeCurve (harmonicNode (n + 1))) (harmonicSpikeCurve (harmonicNode n)) = 1 := by
  have heven (k : ℕ) : harmonicSpikeCurve (harmonicNode (2 * k)) = 1 :=
    harmonicSpikeCurve_eq_one ⟨k, rfl⟩
  have hodd (k : ℕ) : harmonicSpikeCurve (harmonicNode (2 * k + 1)) = 0 := by
    refine harmonicSpikeCurve_eq_zero fun ⟨j, hj⟩ ↦ ?_
    change (1 : ℝ) / ((2 * k + 1 + 2 : ℕ) : ℝ) = 1 / ((2 * j + 2 : ℕ) : ℝ) at hj
    have hj' : 2 * k + 1 + 2 = 2 * j + 2 := by simpa only [one_div, inv_inj, Nat.cast_inj] using hj
    omega
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [heven k, hodd k]; norm_num
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, heven (k + 1), hodd k]; norm_num

/-- Despite having bounded range in $[0, 1]$, `harmonicSpikeCurve` is not rectifiable. -/
theorem not_isRectifiableCurve_harmonicSpikeCurve : ¬ IsRectifiableCurve harmonicSpikeCurve := by
  refine not_isRectifiableCurve_of_forall_exists_monotone_discreteChainLength_gt fun C ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m, fun i ↦ harmonicNode (m - i.val), fun _ _ hij ↦
    harmonicNode_antitone (Nat.sub_le_sub_left hij m), ?_⟩
  have hstep (i : Fin m) :
      dist (harmonicSpikeCurve (harmonicNode (m - i.castSucc.val)))
        (harmonicSpikeCurve (harmonicNode (m - i.succ.val))) = 1 := by
    have hsub : m - i.castSucc.val = (m - i.succ.val) + 1 := by
      rw [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hsub, dist_harmonicSpikeCurve_harmonicNode_succ]
  rw [discreteChainLength_apply, Finset.sum_congr rfl fun i _ ↦ hstep i]
  simpa using hm

/-- The bounded-range curve `harmonicSpikeCurve` has infinite total curve length. -/
theorem curveLength_harmonicSpikeCurve_eq_top : curveLength harmonicSpikeCurve = ⊤ := by
  by_contra h
  exact not_isRectifiableCurve_harmonicSpikeCurve (lt_top_iff_ne_top.mpr h)

/-- Along every monotone chain in `ℝ`, the identity curve `id : ℝ → ℝ` has discrete chain length
equal to its endpoint diameter (`C = 1` chord-arc equality despite unbounded unrectifiability). -/
theorem discreteChainLength_id_eq_discreteChainDiam {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : Monotone t) :
    discreteChainLength (id : ℝ → ℝ) t = discreteChainDiam (id : ℝ → ℝ) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0m : t 0 ≤ t (Fin.last m).castSucc := ht (Fin.zero_le _)
    have hm1 : t (Fin.last m).castSucc ≤ t (Fin.last (m + 1)) := ht (Fin.le_last _)
    have h01 : t 0 ≤ t (Fin.last (m + 1)) := h0m.trans hm1
    have hsum : (∑ i : Fin m, dist (t i.castSucc.castSucc) (t i.castSucc.succ)) =
        dist (t 0) (t (Fin.last m).castSucc) := by
      simpa only [discreteChainLength_apply, discreteChainDiam_apply, id_eq, Fin.castSucc_zero,
        Fin.succ_castSucc] using
        ih (t := fun i ↦ t i.castSucc) (fun _ _ hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij))
    have hd {a b : ℝ} (hab : a ≤ b) : dist a b = b - a := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [discreteChainLength_apply, discreteChainDiam_apply, Fin.sum_univ_castSucc]
    simp only [id_eq]
    rw [hsum, Fin.succ_last, hd h0m, hd hm1, hd h01]
    ring

/-- Despite bounded image in `[0, 1]`, `harmonicSpikeCurve` violates the chord-arc bound
`L(γ, t) ≤ C * D(γ, t)` for every `C : ℝ` along a strictly increasing chain. -/
theorem exists_strictMono_discreteChainLength_harmonicSpikeCurve_gt (C : ℝ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → unitInterval), StrictMono t ∧
      C * discreteChainDiam harmonicSpikeCurve t < discreteChainLength harmonicSpikeCurve t :=
  exists_strictMono_discreteChainLength_gt_of_not_isRectifiableCurve
    isBounded_range_harmonicSpikeCurve not_isRectifiableCurve_harmonicSpikeCurve C

end Witnesses

end
