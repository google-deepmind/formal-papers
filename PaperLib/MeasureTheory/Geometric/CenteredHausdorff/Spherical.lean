module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Order.Filter.ENNReal
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Closed-Ball Covers and Spherical Hausdorff Measure

This module develops diameter-weighted closed-ball coverings (`PaperLib.Metric.IsClosedBallCover`),
the $\delta$-scale spherical Hausdorff pre-measure $\mathcal{H}_{\mathrm{sph},\delta}^s$
(`PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux`), the spherical Hausdorff outer measure
(`PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`), and the spherical Hausdorff Borel
measure $\mathcal{H}_{\mathrm{sph}}^s$ (`PaperLib.MeasureTheory.sphericalHausdorffMeasure`).

On any metric space, $\mathcal{H}_{\mathrm{sph}}^s$ is a metric outer measure and, for $s \ge 0$, is
Borel regular so that the induced Borel measure agrees with the outer measure on all subsets. We
establish the sharp two-sided comparison $\mathcal{H}^s \le \mathcal{H}_{\mathrm{sph}}^s \le
2^s \mathcal{H}^s$ with classical Hausdorff measure, coincidence of metric-measure dimensions
(`PaperLib.Metric.metricMeasureDim`) with $\dim_{\mathrm{H}}$, Lipschitz and bijective-similarity
scaling laws, and the exact unit-interval evaluation $\mathcal{H}_{\mathrm{sph}}^1([0, 1]) = 1$ on
$\mathbb{R}$.

## Main declarations

- `PaperLib.Metric.IsClosedBallCover`, `PaperLib.Metric.isClosedBallCover_def`,
  `PaperLib.Metric.isClosedBallCover_iff`, `PaperLib.Metric.IsClosedBallCover.mono_scale`,
  `PaperLib.Metric.IsClosedBallCover.mono_set`, `PaperLib.Metric.isClosedBallCover_empty`
- `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux`,
  `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux_eq_iInf_seq`,
  `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`,
  `PaperLib.MeasureTheory.tendsto_sphericalHausdorffPreMeasureAux`,
  `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure_union_of_areSeparated`,
  `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure_isMetric`
- `PaperLib.MeasureTheory.sphericalHausdorffMeasure`,
  `PaperLib.MeasureTheory.sphericalHausdorffMeasure_apply_measurable`,
  `PaperLib.MeasureTheory.trim_sphericalHausdorffOuterMeasure`,
  `PaperLib.MeasureTheory.sphericalHausdorffMeasure_apply`,
  `PaperLib.MeasureTheory.sphericalHausdorffMeasure_zero_eq_count`
- `PaperLib.MeasureTheory.hausdorffMeasure_le_sphericalHausdorffMeasure`,
  `PaperLib.MeasureTheory.sphericalHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure`,
  `PaperLib.Metric.metricMeasureDim`, `PaperLib.MeasureTheory.hausdorffMeasureDim_eq_dimH`,
  `PaperLib.MeasureTheory.sphericalHausdorffDim_eq_dimH`
- `PaperLib.LipschitzWith.sphericalHausdorffOuterMeasure_image_le`,
  `PaperLib.LipschitzWith.sphericalHausdorffMeasure_image_le`,
  `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure_image_similarity_bijective`,
  `PaperLib.MeasureTheory.sphericalHausdorffMeasure_image_similarity_bijective`
- `PaperLib.MeasureTheory.sphericalHausdorffMeasure_one_Icc_zero_one`

## References

- H. Federer, *Geometric Measure Theory*, Springer, 1969/1996, `doi:10.1007/978-3-642-62010-2`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  `doi:10.1017/cbo9780511623813`, ISBN 0-521-46576-1.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley, 2014,
  ISBN 978-1-119-94239-9.
* Marta Llorente, María Eugenia Mera, Manuel Morán, *On the Centred Hausdorff Measure of the
  Sierpinski Gasket*, arXiv:2301.08298 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib

/-! ### Closed-Ball Covers and Metric-Measure Dimension -/

namespace Metric

section ClosedBallCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A countable $\delta$-closed-ball cover of $S \subseteq X$ by closed balls of positive radii $r$
satisfying $2 r \le \delta$, represented by `c : ℕ → Option (X × ℝ)` where `none` contributes the
empty set. -/
def IsClosedBallCover (δ : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) : Prop :=
  (∀ n x r, c n = some (x, r) → 0 < r ∧ 2 * r ≤ δ) ∧
    S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2

/-- Definitional unfolding of `PaperLib.Metric.IsClosedBallCover`. -/
theorem isClosedBallCover_def (δ : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) :
    IsClosedBallCover δ S c =
      ((∀ n x r, c n = some (x, r) → 0 < r ∧ 2 * r ≤ δ) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2) := by
  rfl

/-- Characterization of `PaperLib.Metric.IsClosedBallCover`. -/
@[grind =]
theorem isClosedBallCover_iff {δ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)} :
    IsClosedBallCover δ S c ↔
      (∀ n x r, c n = some (x, r) → 0 < r ∧ 2 * r ≤ δ) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2 := Iff.rfl

/-- Every active ball in a closed-ball cover has strictly positive radius. -/
theorem IsClosedBallCover.radius_pos {δ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsClosedBallCover δ S c) {n : ℕ} {x : X} {r : ℝ} (hn : c n = some (x, r)) : 0 < r :=
  (hc.1 n x r hn).1

/-- Every active ball in a $\delta$-closed-ball cover satisfies $2 r \le \delta$. -/
theorem IsClosedBallCover.two_mul_radius_le {δ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsClosedBallCover δ S c) {n : ℕ} {x : X} {r : ℝ} (hn : c n = some (x, r)) : 2 * r ≤ δ :=
  (hc.1 n x r hn).2

/-- The union of the closed balls in a closed-ball cover contains $S$. -/
theorem IsClosedBallCover.subset_iUnion {δ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsClosedBallCover δ S c) :
    S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ _root_.Metric.closedBall p.1 p.2 := hc.2

/-- A $\delta_1$-closed-ball cover is also a $\delta_2$-closed-ball cover when
$\delta_1 \le \delta_2$. -/
theorem IsClosedBallCover.mono_scale {δ₁ δ₂ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsClosedBallCover δ₁ S c) (hδ : δ₁ ≤ δ₂) : IsClosedBallCover δ₂ S c :=
  ⟨fun n x r hcn ↦ ⟨(hc.1 n x r hcn).1, (hc.1 n x r hcn).2.trans hδ⟩, hc.2⟩

/-- A $\delta$-closed-ball cover of $T$ covers every subset $S \subseteq T$. -/
theorem IsClosedBallCover.mono_set {δ : ℝ} {S T : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsClosedBallCover δ T c) (hST : S ⊆ T) : IsClosedBallCover δ S c :=
  ⟨hc.1, hST.trans hc.2⟩

/-- The trivial empty cover `fun _ ↦ none` is a $\delta$-closed-ball cover of $\emptyset$. -/
theorem isClosedBallCover_empty (δ : ℝ) : IsClosedBallCover δ (∅ : Set X) (fun _ ↦ none) :=
  ⟨fun _ _ _ h ↦ by simp at h, Set.empty_subset _⟩

/-- An infinite sequence of centers and positive radii with $2 r_i \le \delta$ covering $S$ defines
a `PaperLib.Metric.IsClosedBallCover`. -/
theorem isClosedBallCover_of_seq {δ : ℝ} {S : Set X} {x : ℕ → X} {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i ∧ 2 * r i ≤ δ) (hcov : S ⊆ ⋃ i, _root_.Metric.closedBall (x i) (r i)) :
    IsClosedBallCover δ S (fun i ↦ some (x i, r i)) := by
  refine ⟨fun n y ρ hn ↦ ?_, hcov⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨rfl, rfl⟩; exact hr n

end ClosedBallCover

section MetricMeasureDim

/-- The critical exponent $\dim_\alpha(A) := \inf\{s \ge 0 : \alpha_s(A) = 0\} \in [0, \infty]$
associated to a one-parameter family of set functions $\alpha : \mathbb{R} \to \mathcal{P}(X) \to
[0, \infty]$. -/
noncomputable def metricMeasureDim {X : Type*} (α : ℝ → Set X → ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : α (s : ℝ) A = 0), (s : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.Metric.metricMeasureDim`. -/
theorem metricMeasureDim_def {X : Type*} (α : ℝ → Set X → ℝ≥0∞) (A : Set X) :
    metricMeasureDim α A = ⨅ (s : ℝ≥0) (_ : α (s : ℝ) A = 0), (s : ℝ≥0∞) := by
  rfl

/-- Two set-function families with the same zero-measure exponents at $A$ and $B$ assign the same
`PaperLib.Metric.metricMeasureDim`. -/
theorem metricMeasureDim_congr_zero {X Y : Type*} {α : ℝ → Set X → ℝ≥0∞} {β : ℝ → Set Y → ℝ≥0∞}
    {A : Set X} {B : Set Y} (h : ∀ s : ℝ≥0, α (s : ℝ) A = 0 ↔ β (s : ℝ) B = 0) :
    metricMeasureDim α A = metricMeasureDim β B := by
  simp_rw [metricMeasureDim_def, h]

end MetricMeasureDim

end Metric

/-! ### Spherical Hausdorff Pre-Measure, Outer Measure, and Borel Measure -/

namespace MeasureTheory

section SphericalPreAndOuter

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\delta$-scale spherical Hausdorff pre-measure $\mathcal{H}_{\mathrm{sph},\delta}^s(S)$ on a
pseudometric space $X$, weighting each covering closed ball $\overline{B}(x_n, r_n)$ by
$(2 r_n)^s$. -/
noncomputable def sphericalHausdorffPreMeasureAux (s δ : ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (X × ℝ)) (_ : Metric.IsClosedBallCover δ S c),
    ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux`. -/
theorem sphericalHausdorffPreMeasureAux_def (s δ : ℝ) (S : Set X) :
    sphericalHausdorffPreMeasureAux s δ S =
      ⨅ (c : ℕ → Option (X × ℝ)) (_ : Metric.IsClosedBallCover δ S c),
        ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
  rfl

@[simp]
theorem sphericalHausdorffPreMeasureAux_empty (s δ : ℝ) :
    sphericalHausdorffPreMeasureAux s δ (∅ : Set X) = 0 :=
  le_antisymm ((iInf₂_le (fun _ ↦ none) (Metric.isClosedBallCover_empty δ)).trans_eq (by simp))
    zero_le

/-- Upper bound on `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux` from an explicit
$\delta$-closed-ball cover. -/
theorem sphericalHausdorffPreMeasureAux_le_of_cover {s δ : ℝ} {S : Set X}
    {c : ℕ → Option (X × ℝ)} (hc : Metric.IsClosedBallCover δ S c) :
    sphericalHausdorffPreMeasureAux s δ S ≤
      ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := iInf₂_le c hc

/-- Lower bound criterion for `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux`. -/
theorem le_sphericalHausdorffPreMeasureAux {s δ : ℝ} {S : Set X} {M : ℝ≥0∞}
    (h : ∀ c, Metric.IsClosedBallCover δ S c →
      M ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) :
    M ≤ sphericalHausdorffPreMeasureAux s δ S := le_iInf₂ h

/-- A single closed ball $\overline{B}(x, r)$ with $0 < r$ and $2 r \le \delta$ has $\delta$-scale
spherical pre-measure at most $(2 r)^s$. -/
theorem sphericalHausdorffPreMeasureAux_closedBall_le (s : ℝ) {δ : ℝ} (x : X) {r : ℝ}
    (hr : 0 < r) (hrδ : 2 * r ≤ δ) :
    sphericalHausdorffPreMeasureAux s δ (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) ^ s := by
  let c : ℕ → Option (X × ℝ) := fun n ↦ if n = 0 then some (x, r) else none
  have hc : Metric.IsClosedBallCover δ (Metric.closedBall x r) c := by
    refine ⟨fun n y ρ hn ↦ ?_, fun y hy ↦ mem_iUnion.mpr ⟨0, by simpa [c] using hy⟩⟩
    dsimp [c] at hn; split_ifs at hn
    simp only [Option.some.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨rfl, rfl⟩; exact ⟨hr, hrδ⟩
  exact (sphericalHausdorffPreMeasureAux_le_of_cover hc).trans_eq
    ((tsum_eq_single 0 fun n hn ↦ by simp [c, hn]).trans (by simp [c]))

/-- Monotonicity of `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux` with respect to set
inclusion. -/
theorem sphericalHausdorffPreMeasureAux_mono_set (s δ : ℝ) {S T : Set X} (hST : S ⊆ T) :
    sphericalHausdorffPreMeasureAux s δ S ≤ sphericalHausdorffPreMeasureAux s δ T :=
  le_iInf₂ fun c hc ↦ iInf₂_le c (hc.mono_set hST)

/-- Antitonicity of `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux` with respect to the
scale bound. -/
theorem sphericalHausdorffPreMeasureAux_anti_scale (s : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (S : Set X) :
    sphericalHausdorffPreMeasureAux s δ₂ S ≤ sphericalHausdorffPreMeasureAux s δ₁ S :=
  le_iInf₂ fun c hc ↦ iInf₂_le c (hc.mono_scale hδ)

/-- Countable subadditivity of `PaperLib.MeasureTheory.sphericalHausdorffPreMeasureAux` at a fixed
scale. -/
theorem sphericalHausdorffPreMeasureAux_iUnion_nat_le (s δ : ℝ) (S : ℕ → Set X) :
    sphericalHausdorffPreMeasureAux s δ (⋃ k, S k) ≤
      ∑' k, sphericalHausdorffPreMeasureAux s δ (S k) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hsum_ne ↦ ?_
  obtain ⟨η', hη'_pos, hη'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
  have hcover : ∀ k, ∃ c : ℕ → Option (X × ℝ), Metric.IsClosedBallCover δ (S k) c ∧
      (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
        sphericalHausdorffPreMeasureAux s δ (S k) + η' k := fun k ↦ by
    have hk_ne := ne_top_of_le_ne_top hsum_ne.ne
      (le_tsum (fun m ↦ sphericalHausdorffPreMeasureAux s δ (S m)) k)
    have hlt := ENNReal.lt_add_right hk_ne (ENNReal.coe_ne_zero.mpr (hη'_pos k).ne')
    rw [sphericalHausdorffPreMeasureAux_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc, hcsum⟩ := hlt; exact ⟨c, hc, hcsum.le⟩
  choose c hc_cov hc_sum using hcover
  let e := Nat.pairEquiv
  let c' : ℕ → Option (X × ℝ) := fun m ↦ c (e.symm m).1 (e.symm m).2
  have hc'_cov : Metric.IsClosedBallCover δ (⋃ k, S k) c' := by
    refine ⟨fun m x r hm ↦ (hc_cov (e.symm m).1).1 (e.symm m).2 x r hm, fun x hx ↦ ?_⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp ((hc_cov k).2 hxk)
    exact mem_iUnion.mpr ⟨e (k, n), by simpa [c', Equiv.symm_apply_apply] using hxn⟩
  calc sphericalHausdorffPreMeasureAux s δ (⋃ k, S k)
      ≤ ∑' m, Option.elim (c' m) 0 (fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) :=
          sphericalHausdorffPreMeasureAux_le_of_cover hc'_cov
    _ = ∑' k, ∑' n, Option.elim (c k n) 0 (fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) := by
          dsimp only [c']
          rw [e.symm.tsum_eq (fun p : ℕ × ℕ ↦
            Option.elim (c p.1 p.2) 0 fun q ↦ ENNReal.ofReal (2 * q.2) ^ s)]
          exact tsum_prod'
    _ ≤ ∑' k, (sphericalHausdorffPreMeasureAux s δ (S k) + η' k) := tsum_le_tsum hc_sum
    _ = (∑' k, sphericalHausdorffPreMeasureAux s δ (S k)) + ∑' k, (η' k : ℝ≥0∞) := tsum_add
    _ ≤ (∑' k, sphericalHausdorffPreMeasureAux s δ (S k)) + η := by gcongr

private lemma exists_radius_pos_two_mul_le_rpow_le {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ ∧ ENNReal.ofReal (2 * ε) ^ s ≤ η := by
  obtain ⟨ρ, hρ_pos, hρ_le, hρ_pow⟩ := ENNReal.exists_pos_forall_mem_Icc_rpow_le_add
    (ENNReal.ofReal_pos.mpr hδ) (ENNReal.coe_ne_zero.mpr hη.ne') s
  have h1 : (ρ : ℝ) ≤ δ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, ENNReal.ofReal_coe_nnreal]; simpa using hρ_le
  refine ⟨(ρ : ℝ) / 2, by positivity, by linarith, ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]
  simpa [ENNReal.zero_rpow_of_pos hs] using hρ_pow (ρ : ℝ≥0∞) ⟨zero_le, by simp⟩

/-- For a nonempty set $S$ and positive exponent $s > 0$, the `Option`-indexed closed-ball
pre-measure coincides with the infimum over infinite sequences of closed balls
$\overline{B}(x_i, r_i)$ with $0 < r_i$ and $2 r_i \le \delta$. -/
theorem sphericalHausdorffPreMeasureAux_eq_iInf_seq {s : ℝ} (hs : 0 < s) (δ : ℝ) {S : Set X}
    (hS : S.Nonempty) :
    sphericalHausdorffPreMeasureAux s δ S =
      ⨅ (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, 0 < r i ∧ 2 * r i ≤ δ)
        (_ : S ⊆ ⋃ i, Metric.closedBall (x i) (r i)),
        ∑' i, ENNReal.ofReal (2 * r i) ^ s := by
  rcases le_or_gt δ 0 with hδ0 | hδ_pos
  · obtain ⟨x₀, hx₀⟩ := hS
    have hlhs : sphericalHausdorffPreMeasureAux s δ S = ⊤ := by
      rw [sphericalHausdorffPreMeasureAux_def, iInf_eq_top]
      refine fun c ↦ iInf_eq_top.mpr fun hc ↦ ?_
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hc.2 hx₀)
      cases hcn : c n with
      | none => simp [hcn] at hxn
      | some p => linarith [hc.1 n p.1 p.2 hcn]
    have hrhs : (⨅ (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, 0 < r i ∧ 2 * r i ≤ δ)
        (_ : S ⊆ ⋃ i, Metric.closedBall (x i) (r i)),
        ∑' i, ENNReal.ofReal (2 * r i) ^ s) = ⊤ := by
      simp only [iInf_eq_top]; intro _ r hr _; linarith [hr 0]
    rw [hlhs, hrhs]
  · refine le_antisymm
      (le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hcov ↦
        sphericalHausdorffPreMeasureAux_le_of_cover (Metric.isClosedBallCover_of_seq hr hcov)) ?_
    obtain ⟨x₀, _⟩ := hS
    refine le_sphericalHausdorffPreMeasureAux fun c hc ↦
      ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨η', hη'_pos, hη'_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hη.ne') ℕ
    choose ε hε_pos hε_le hε_pow using
      fun n ↦ exists_radius_pos_two_mul_le_rpow_le hs hδ_pos (hη'_pos n)
    let x : ℕ → X := fun n ↦ Option.elim (c n) x₀ Prod.fst
    let r : ℕ → ℝ := fun n ↦ Option.elim (c n) (ε n) Prod.snd
    have hr : ∀ i, 0 < r i ∧ 2 * r i ≤ δ := fun i ↦ by
      cases hci : c i with
      | none => simpa [r, hci] using ⟨hε_pos i, hε_le i⟩
      | some p => simpa [r, hci] using hc.1 i p.1 p.2 hci
    have hcov : S ⊆ ⋃ i, Metric.closedBall (x i) (r i) := fun y hy ↦ by
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (hc.2 hy)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      cases hci : c i with
      | none => simp [hci] at hyi
      | some p => simpa [x, r, hci] using hyi
    calc (⨅ (x' : ℕ → X) (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i ∧ 2 * r' i ≤ δ)
            (_ : S ⊆ ⋃ i, Metric.closedBall (x' i) (r' i)),
            ∑' i, ENNReal.ofReal (2 * r' i) ^ s)
        ≤ ∑' i, ENNReal.ofReal (2 * r i) ^ s :=
          iInf_le_of_le x <| iInf_le_of_le r <| iInf_le_of_le hr <| iInf_le _ hcov
      _ ≤ ∑' i, ((Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' i) := by
          refine tsum_le_tsum fun i ↦ ?_
          cases hci : c i with
          | none => simpa [r, hci] using hε_pow i
          | some p => simp [r, hci]
      _ = (∑' i, Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            ∑' i, (η' i : ℝ≥0∞) := tsum_add
      _ ≤ (∑' i, Option.elim (c i) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η :=
          add_le_add le_rfl hη'_sum.le

/-- The diameter-weighted spherical Hausdorff outer measure $\mathcal{H}_{\mathrm{sph}}^s$ on a
pseudometric space $X$. -/
noncomputable def sphericalHausdorffOuterMeasure (s : ℝ) : OuterMeasure X where
  measureOf S := ⨆ (δ : ℝ) (_ : 0 < δ), sphericalHausdorffPreMeasureAux s δ S
  empty := by simp
  mono h := iSup₂_mono fun δ _ ↦ sphericalHausdorffPreMeasureAux_mono_set s δ h
  iUnion_nat S _ := by
    refine iSup₂_le fun δ hδ ↦ (sphericalHausdorffPreMeasureAux_iUnion_nat_le s δ S).trans ?_
    exact tsum_le_tsum fun k ↦
      le_iSup₂ (f := fun r (_ : 0 < r) ↦ sphericalHausdorffPreMeasureAux s r (S k)) δ hδ

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`. -/
theorem sphericalHausdorffOuterMeasure_def (s : ℝ) (S : Set X) :
    sphericalHausdorffOuterMeasure s S =
      ⨆ (δ : ℝ) (_ : 0 < δ), sphericalHausdorffPreMeasureAux s δ S := by
  rfl

/-- Any positive-scale spherical pre-measure bounds `sphericalHausdorffOuterMeasure` from below. -/
theorem le_sphericalHausdorffOuterMeasure_of_pos (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (S : Set X) :
    sphericalHausdorffPreMeasureAux s δ S ≤ sphericalHausdorffOuterMeasure s S :=
  le_iSup₂ (f := fun r (_ : 0 < r) ↦ sphericalHausdorffPreMeasureAux s r S) δ hδ

/-- Upper bound criterion for `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`. -/
theorem sphericalHausdorffOuterMeasure_le {s : ℝ} {S : Set X} {M : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → sphericalHausdorffPreMeasureAux s δ S ≤ M) :
    sphericalHausdorffOuterMeasure s S ≤ M := iSup₂_le h

/-- Monotone-limit characterization:
$\mathcal{H}_{\mathrm{sph},\delta}^s(S) \to \mathcal{H}_{\mathrm{sph}}^s(S)$ as
$\delta \to 0^+$. -/
theorem tendsto_sphericalHausdorffPreMeasureAux (s : ℝ) (S : Set X) :
    Filter.Tendsto (fun δ : ℝ ↦ sphericalHausdorffPreMeasureAux s δ S) (𝓝[>] 0)
      (𝓝 (sphericalHausdorffOuterMeasure s S)) := by
  rw [sphericalHausdorffOuterMeasure_def]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha; obtain ⟨δ₀, hδ₀, haδ⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact haδ.trans_le (sphericalHausdorffPreMeasureAux_anti_scale s hδ.2.le S)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (le_sphericalHausdorffOuterMeasure_of_pos s hδ S).trans_lt hb

private lemma isClosedBallCover_filter_inter {δ : ℝ} {S A : Set X} (hAS : A ⊆ S)
    {c : ℕ → Option (X × ℝ)} (hc : Metric.IsClosedBallCover δ S c)
    [∀ p : X × ℝ, Decidable (Metric.closedBall p.1 p.2 ∩ A).Nonempty] :
    Metric.IsClosedBallCover δ A fun n ↦
      (c n).bind fun p ↦ if (Metric.closedBall p.1 p.2 ∩ A).Nonempty then some p else none := by
  refine ⟨fun n x ρ hn ↦ ?_, fun a ha ↦ ?_⟩
  · cases hcn : c n with
    | none => simp [hcn] at hn
    | some q =>
      simp only [hcn, Option.bind_some] at hn; split_ifs at hn; simp only [Option.some.injEq] at hn
      rcases hn with rfl; exact hc.1 n x ρ hcn
  · obtain ⟨n, hna⟩ := mem_iUnion.mp (hc.2 (hAS ha))
    cases hcn : c n with
    | none => simp [hcn] at hna
    | some q =>
      simp only [hcn, Option.elim_some] at hna
      have hne : (Metric.closedBall q.1 q.2 ∩ A).Nonempty := ⟨a, hna, ha⟩
      exact mem_iUnion.mpr ⟨n, by simpa [hcn, hne] using hna⟩

/-- `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure` is additive on metrically separated
sets. -/
theorem sphericalHausdorffOuterMeasure_union_of_areSeparated (s : ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    sphericalHausdorffOuterMeasure s (A ∪ B) =
      sphericalHausdorffOuterMeasure s A + sphericalHausdorffOuterMeasure s B := by
  classical
  obtain ⟨d, hd0, hd⟩ := hAB
  refine le_antisymm (measure_union_le A B) ?_
  rcases eq_or_ne d ⊤ with rfl | hd_top
  · have hbot : A = ∅ ∨ B = ∅ := by
      by_contra hne; push Not at hne; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hne
      exact edist_ne_top a b (top_le_iff.mp (hd a ha b hb))
    rcases hbot with rfl | rfl <;> simp
  have hd_pos : 0 < d.toReal := ENNReal.toReal_pos hd0 hd_top
  have hle_pre : ∀ δ : ℝ, 0 < δ → δ ≤ d.toReal / 2 →
      sphericalHausdorffPreMeasureAux s δ A + sphericalHausdorffPreMeasureAux s δ B ≤
        sphericalHausdorffPreMeasureAux s δ (A ∪ B) := fun δ _ hδd ↦ by
    refine le_sphericalHausdorffPreMeasureAux fun c hc ↦ ?_
    let cA : ℕ → Option (X × ℝ) := fun n ↦
      (c n).bind fun p ↦ if (Metric.closedBall p.1 p.2 ∩ A).Nonempty then some p else none
    let cB : ℕ → Option (X × ℝ) := fun n ↦
      (c n).bind fun p ↦ if (Metric.closedBall p.1 p.2 ∩ B).Nonempty then some p else none
    have hcA : Metric.IsClosedBallCover δ A cA :=
      isClosedBallCover_filter_inter subset_union_left hc
    have hcB : Metric.IsClosedBallCover δ B cB :=
      isClosedBallCover_filter_inter subset_union_right hc
    have hdisj : ∀ n,
        Option.elim (cA n) 0 (fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
          Option.elim (cB n) 0 (fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
          Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := fun n ↦ by
      cases hcn : c n with
      | none => simp [cA, cB, hcn]
      | some q =>
        by_cases hA : (Metric.closedBall q.1 q.2 ∩ A).Nonempty <;>
          by_cases hB : (Metric.closedBall q.1 q.2 ∩ B).Nonempty
        · exfalso
          obtain ⟨⟨a, ha_ball, haA⟩, ⟨b, hb_ball, hbB⟩⟩ := And.intro hA hB
          have hq_le : 2 * q.2 ≤ d.toReal / 2 := (hc.1 n q.1 q.2 hcn).2.trans hδd
          have htri := dist_triangle a q.1 b
          rw [dist_comm q.1 b] at htri; rw [Metric.mem_closedBall] at ha_ball hb_ball
          have hed_ab : edist a b < d := by
            rw [edist_dist, ← ENNReal.ofReal_toReal hd_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by linarith)
          exact (hd a haA b hbB).not_gt hed_ab
        all_goals simp [cA, cB, hcn, hA, hB]
    calc sphericalHausdorffPreMeasureAux s δ A + sphericalHausdorffPreMeasureAux s δ B
        ≤ (∑' n, Option.elim (cA n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            ∑' n, Option.elim (cB n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
          add_le_add (sphericalHausdorffPreMeasureAux_le_of_cover hcA)
            (sphericalHausdorffPreMeasureAux_le_of_cover hcB)
      _ = ∑' n, (Option.elim (cA n) 0 (fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
            Option.elim (cB n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) := tsum_add.symm
      _ ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := tsum_le_tsum hdisj
  refine le_of_tendsto ((tendsto_sphericalHausdorffPreMeasureAux s A).add
    (tendsto_sphericalHausdorffPreMeasureAux s B)) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < d.toReal / 2 by positivity)] with δ hδ
  exact (hle_pre δ hδ.1 hδ.2).trans (le_sphericalHausdorffOuterMeasure_of_pos s hδ.1 (A ∪ B))

private lemma one_le_sphericalHausdorffOuterMeasure_zero_of_nonempty {E : Set X}
    (hE : E.Nonempty) : 1 ≤ sphericalHausdorffOuterMeasure 0 E := by
  obtain ⟨x₀, hx₀⟩ := hE
  refine le_trans ?_ (le_sphericalHausdorffOuterMeasure_of_pos 0 zero_lt_one E)
  refine le_sphericalHausdorffPreMeasureAux fun c hc ↦ ?_
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hc.2 hx₀)
  refine le_trans ?_ (le_tsum (fun n ↦ Option.elim (c n) 0 fun p ↦
    ENNReal.ofReal (2 * p.2) ^ (0 : ℝ)) m)
  cases hcm : c m with
  | none => simp [hcm] at hm
  | some p => simp

end SphericalPreAndOuter

section SphericalBorelMeasure

variable {Y : Type*} [MetricSpace Y]

/-- On any metric space, `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure` is a metric outer
measure. -/
theorem sphericalHausdorffOuterMeasure_isMetric (s : ℝ) :
    (sphericalHausdorffOuterMeasure s : OuterMeasure Y).IsMetric :=
  fun _ _ ↦ sphericalHausdorffOuterMeasure_union_of_areSeparated s

private lemma sphericalHausdorffOuterMeasure_zero_singleton (x : Y) :
    sphericalHausdorffOuterMeasure 0 ({x} : Set Y) = 1 := by
  refine le_antisymm ?_ (one_le_sphericalHausdorffOuterMeasure_zero_of_nonempty ⟨x, rfl⟩)
  refine sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_
  refine (sphericalHausdorffPreMeasureAux_mono_set 0 δ
    (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity : 0 ≤ δ / 2)))).trans
    ?_
  exact (sphericalHausdorffPreMeasureAux_closedBall_le 0 x (by positivity)
    (by linarith)).trans_eq (by simp)

private lemma sphericalHausdorffOuterMeasure_zero_finset (F : Finset Y) :
    sphericalHausdorffOuterMeasure 0 (F : Set Y) = F.card := by
  have hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Metric.AreSeparated ({x} : Set Y) ({y} : Set Y) := by
    intro x _ y _ hxy
    refine ⟨edist x y, (edist_pos.mpr hxy).ne', fun a ha b hb ↦ ?_⟩
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
  have hu : (F : Set Y) = ⋃ x ∈ F, ({x} : Set Y) := by ext; simp
  rw [hu, (sphericalHausdorffOuterMeasure_isMetric (Y := Y) 0).finset_iUnion_of_pairwise_separated
    hsep]
  simp [sphericalHausdorffOuterMeasure_zero_singleton]

private lemma sphericalHausdorffOuterMeasure_zero_of_infinite {S : Set Y} (hinf : S.Infinite) :
    sphericalHausdorffOuterMeasure 0 S = ⊤ := by
  refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n ↦ ?_)
  obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq n
  calc (n : ℝ≥0∞) = F.card := by simp [hFcard]
    _ = sphericalHausdorffOuterMeasure 0 (F : Set Y) :=
        (sphericalHausdorffOuterMeasure_zero_finset F).symm
    _ ≤ sphericalHausdorffOuterMeasure 0 S := measure_mono hFS

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The spherical Hausdorff Borel measure $\mathcal{H}_{\mathrm{sph}}^s$ on a Borel metric space
$Y$. -/
noncomputable def sphericalHausdorffMeasure (s : ℝ) : Measure Y :=
  (sphericalHausdorffOuterMeasure s).toMeasure
    (sphericalHausdorffOuterMeasure_isMetric s).le_caratheodory

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalHausdorffMeasure`. -/
theorem sphericalHausdorffMeasure_def (s : ℝ) :
    (sphericalHausdorffMeasure s : Measure Y) =
      (sphericalHausdorffOuterMeasure s).toMeasure
        (sphericalHausdorffOuterMeasure_isMetric s).le_caratheodory := by
  rfl

/-- On Borel measurable sets, `PaperLib.MeasureTheory.sphericalHausdorffMeasure` agrees with
`PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure` for every real exponent $s$. -/
theorem sphericalHausdorffMeasure_apply_measurable (s : ℝ) {S : Set Y} (hS : MeasurableSet S) :
    sphericalHausdorffMeasure s S = sphericalHausdorffOuterMeasure s S :=
  toMeasure_apply (sphericalHausdorffOuterMeasure s) _ hS

/-- Borel regularity of `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure` for $s \ge 0$:
trimming to the Borel $\sigma$-algebra leaves `sphericalHausdorffOuterMeasure s` unchanged. -/
theorem trim_sphericalHausdorffOuterMeasure {s : ℝ} (hs : 0 ≤ s) :
    (sphericalHausdorffOuterMeasure s : OuterMeasure Y).trim =
      sphericalHausdorffOuterMeasure s := by
  refine le_antisymm (fun S ↦ ?_) (OuterMeasure.le_trim _)
  rcases eq_or_lt_of_le hs with rfl | _hs_pos
  · rcases S.finite_or_infinite with hfin | hinf
    · exact (OuterMeasure.trim_eq _ hfin.isClosed.measurableSet).le
    · rw [sphericalHausdorffOuterMeasure_zero_of_infinite hinf]; exact le_top
  · by_cases htop : sphericalHausdorffOuterMeasure s S = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨η', hη'_pos, hη'_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr (half_pos hη).ne') ℕ
    have hcover_k : ∀ k : ℕ, ∃ c : ℕ → Option (Y × ℝ),
        Metric.IsClosedBallCover (1 / ((k : ℝ) + 2)) S c ∧
          (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ≤
            sphericalHausdorffOuterMeasure s S + ((η / 2 : ℝ≥0) : ℝ≥0∞) := fun k ↦ by
      have hlt : sphericalHausdorffPreMeasureAux s (1 / ((k : ℝ) + 2)) S <
          sphericalHausdorffOuterMeasure s S + ((η / 2 : ℝ≥0) : ℝ≥0∞) :=
        (le_sphericalHausdorffOuterMeasure_of_pos s (by positivity) S).trans_lt
          (ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.mpr (half_pos hη).ne'))
      rw [sphericalHausdorffPreMeasureAux_def] at hlt; simp only [iInf_lt_iff, exists_prop] at hlt
      obtain ⟨c, hc, hsum⟩ := hlt; exact ⟨c, hc, hsum.le⟩
    choose c hc_cov hc_sum using hcover_k
    have henlarge : ∀ (k n : ℕ), ∃ r' : ℝ, ∀ x r, c k n = some (x, r) →
        r < r' ∧ 2 * r' ≤ 1 / ((k : ℝ) + 1) ∧
          ENNReal.ofReal (2 * r') ^ s ≤ ENNReal.ofReal (2 * r) ^ s + η' n := fun k n ↦ by
      cases hckn : c k n with
      | none => exact ⟨0, fun _ _ h ↦ by simp at h⟩
      | some p =>
        obtain ⟨hr_pos, hr_le⟩ := (hc_cov k).1 n p.1 p.2 hckn
        have hlt_ofReal : ENNReal.ofReal (2 * p.2) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            (hr_le.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith)))
        obtain ⟨δ', hδ'_pos, hδ'_le, hδ'_pow⟩ := ENNReal.exists_pos_forall_mem_Icc_rpow_le_add
          hlt_ofReal (ENNReal.coe_ne_zero.mpr (hη'_pos n).ne') s
        have h2r' : ENNReal.ofReal (2 * (p.2 + (δ' : ℝ) / 2)) =
            ENNReal.ofReal (2 * p.2) + (δ' : ℝ≥0∞) := by
          rw [show 2 * (p.2 + (δ' : ℝ) / 2) = 2 * p.2 + (δ' : ℝ) by ring,
            ENNReal.ofReal_add (by positivity) δ'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        refine ⟨p.2 + (δ' : ℝ) / 2, fun x r h ↦ ?_⟩
        simp only [Option.some.injEq] at h; subst h
        exact ⟨by linarith [NNReal.coe_pos.mpr hδ'_pos],
          by rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), h2r']; exact hδ'_le,
          by rw [h2r']; exact hδ'_pow _ ⟨le_self_add, le_rfl⟩⟩
    choose r' hr' using henlarge
    let c' : ℕ → ℕ → Option (Y × ℝ) := fun k n ↦ (c k n).map fun p ↦ (p.1, r' k n)
    let U : ℕ → Set Y := fun k ↦ ⋃ n, Option.elim (c' k n) ∅ fun p ↦ Metric.ball p.1 p.2
    let B : Set Y := ⋂ k, U k
    have hB_meas : MeasurableSet B := MeasurableSet.iInter fun k ↦
      (isOpen_iUnion fun n ↦ by
        cases c' k n with | none => exact isOpen_empty | some _ => exact Metric.isOpen_ball
        ).measurableSet
    have hSB : S ⊆ B := subset_iInter fun k y hy ↦ by
      obtain ⟨n, hyn⟩ := mem_iUnion.mp ((hc_cov k).2 hy); refine mem_iUnion.mpr ⟨n, ?_⟩
      cases hckn : c k n with
      | none => simp [hckn] at hyn
      | some p =>
        simp only [hckn, Option.elim_some] at hyn
        simpa [c', hckn] using Metric.closedBall_subset_ball (hr' k n p.1 p.2 hckn).1 hyn
    have hB_le : sphericalHausdorffOuterMeasure s B ≤
        sphericalHausdorffOuterMeasure s S + η := by
      refine sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      have hk_le : 1 / ((k : ℝ) + 1) ≤ δ := by simpa [one_div] using hk.le
      have hc'k : Metric.IsClosedBallCover δ B (c' k) := by
        refine ⟨fun n x ρ hn ↦ ?_, (iInter_subset U k).trans (iUnion_mono fun n ↦ ?_)⟩
        · cases hckn : c k n with
          | none => simp [c', hckn] at hn
          | some p =>
            simp only [c', hckn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
            rcases hn with ⟨rfl, rfl⟩; have hspec := hr' k n p.1 p.2 hckn
            exact ⟨((hc_cov k).1 n p.1 p.2 hckn).1.trans hspec.1, hspec.2.1.trans hk_le⟩
        · cases c' k n with | none => exact subset_rfl | some _ => exact ball_subset_closedBall
      calc sphericalHausdorffPreMeasureAux s δ B
          ≤ ∑' n, Option.elim (c' k n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
            sphericalHausdorffPreMeasureAux_le_of_cover hc'k
        _ ≤ ∑' n, ((Option.elim (c k n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) + η' n) := by
            refine tsum_le_tsum fun n ↦ ?_
            cases hckn : c k n with
            | none => simp [c', hckn]
            | some p => simpa [c', hckn] using (hr' k n p.1 p.2 hckn).2.2
        _ = (∑' n, Option.elim (c k n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) +
              ∑' n, (η' n : ℝ≥0∞) := tsum_add
        _ ≤ (sphericalHausdorffOuterMeasure s S + ((η / 2 : ℝ≥0) : ℝ≥0∞)) +
              ((η / 2 : ℝ≥0) : ℝ≥0∞) := add_le_add (hc_sum k) hη'_sum.le
        _ = sphericalHausdorffOuterMeasure s S + η := by
            rw [add_assoc, ← ENNReal.coe_add, add_halves]
    rw [OuterMeasure.trim_eq_iInf]
    exact (iInf₂_le B hSB).trans ((iInf_le _ hB_meas).trans hB_le)

/-- By Borel regularity, for $s \ge 0$, `PaperLib.MeasureTheory.sphericalHausdorffMeasure` agrees
with `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure` on all subsets $S \subseteq Y$. -/
theorem sphericalHausdorffMeasure_apply {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    sphericalHausdorffMeasure s S = sphericalHausdorffOuterMeasure s S := by
  rw [sphericalHausdorffMeasure_def, ← Measure.coe_toOuterMeasure,
    toMeasure_toOuterMeasure, trim_sphericalHausdorffOuterMeasure hs]

/-- Zero-dimensional spherical Hausdorff measure is counting measure on every Borel metric space. -/
@[simp]
theorem sphericalHausdorffMeasure_zero_eq_count :
    (sphericalHausdorffMeasure 0 : Measure Y) = Measure.count := by
  ext S _
  rw [sphericalHausdorffMeasure_apply le_rfl]
  rcases S.finite_or_infinite with hfin | hinf
  · rw [Measure.count_apply_finite _ hfin]
    conv_lhs => rw [← hfin.coe_toFinset]
    exact sphericalHausdorffOuterMeasure_zero_finset hfin.toFinset
  · rw [Measure.count_apply_infinite hinf, sphericalHausdorffOuterMeasure_zero_of_infinite hinf]

end SphericalBorelMeasure

/-! ### Comparison with Classical Hausdorff Measure and Dimension Coincidence -/

section HausdorffComparison

universe u
variable {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Classical Hausdorff measure is bounded above by spherical Hausdorff measure for $s \ge 0$:
$\mathcal{H}^s(S) \le \mathcal{H}_{\mathrm{sph}}^s(S)$. -/
theorem hausdorffMeasure_le_sphericalHausdorffMeasure {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    μH[s] S ≤ sphericalHausdorffMeasure s S := by
  rw [sphericalHausdorffMeasure_apply hs]
  by_cases htop : sphericalHausdorffOuterMeasure s S = ⊤
  · rw [htop]; exact le_top
  refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
  have hlt : sphericalHausdorffPreMeasureAux s (2 * δ) S <
      sphericalHausdorffOuterMeasure s S + ε :=
    (le_sphericalHausdorffOuterMeasure_of_pos s (by positivity) S).trans_lt
      (ENNReal.lt_add_right htop hε.ne')
  rw [sphericalHausdorffPreMeasureAux_def] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨c, hc, hcsum⟩ := hlt
  let ι : Type u := ULift.{u} {n : ℕ // (c n).isSome}
  let x : ι → Y := fun i ↦ ((c i.down.val).get i.down.property).1
  let r : ι → ℝ := fun i ↦ ((c i.down.val).get i.down.property).2
  refine ⟨ι, inferInstance, x, r, fun i ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · have hget : c i.down.val = some (x i, r i) := (Option.some_get i.down.property).symm
    linarith [(hc.1 i.down.val (x i) (r i) hget).2]
  · obtain ⟨n, hyn⟩ := mem_iUnion.mp (hc.2 hy)
    cases hcn : c n with
    | none => simp [hcn] at hyn
    | some p =>
      exact mem_iUnion.mpr ⟨ULift.up ⟨n, by simp [hcn]⟩, by simpa [x, r, hcn] using hyn⟩
  · have htsum : (∑' i : ι, ENNReal.ofReal (2 * r i) ^ s) =
        ∑' n : ℕ, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s := by
      have h1 : (∑' i : ι, ENNReal.ofReal (2 * r i) ^ s) =
          ∑' j : {n : ℕ // (c n).isSome}, ENNReal.ofReal (2 * ((c j.val).get j.property).2) ^ s :=
        Equiv.ulift.tsum_eq fun j : {n : ℕ // (c n).isSome} ↦
          ENNReal.ofReal (2 * ((c j.val).get j.property).2) ^ s
      rw [h1]
      have h2 := (Subtype.val_injective (p := fun n : ℕ ↦ (c n).isSome)).tsum_eq
        (f := fun n : ℕ ↦ Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s) ?_
      · rw [← h2]; refine tsum_congr fun ⟨n, hn⟩ ↦ ?_
        obtain ⟨p, hcn⟩ := Option.isSome_iff_exists.mp hn; simp [hcn]
      · intro n hn; rw [Function.mem_support, ne_eq] at hn
        cases hcn : c n with
        | none => simp [hcn] at hn
        | some p => exact ⟨⟨n, by simp [hcn]⟩, rfl⟩
    exact htsum.trans_le hcsum.le

/-- Spherical Hausdorff measure is bounded above by $2^s$ times classical Hausdorff measure for
$s \ge 0$: $\mathcal{H}_{\mathrm{sph}}^s(S) \le 2^s \mathcal{H}^s(S)$. -/
theorem sphericalHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure {s : ℝ} (hs : 0 ≤ s)
    (S : Set Y) :
    sphericalHausdorffMeasure s S ≤ (2 : ℝ≥0∞) ^ s * μH[s] S := by
  rcases eq_or_lt_of_le hs with rfl | _hs_pos
  · simp [sphericalHausdorffMeasure_zero_eq_count, TauCeti.hausdorffMeasure_zero_eq_count]
  have h2_ne_zero : (2 : ℝ≥0∞) ^ s ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2_ne_top : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top
  by_cases htop : μH[s] S = ⊤
  · rw [htop, ENNReal.mul_top h2_ne_zero]; exact le_top
  rw [sphericalHausdorffMeasure_apply hs]
  refine sphericalHausdorffOuterMeasure_le fun δ hδ ↦
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε₁ : ℝ≥0∞ := ((ε / 2 : ℝ≥0) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s
  have hε₁_ne : ε₁ ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr (half_pos hε).ne', h2_ne_top⟩
  have hlt : ⨅ (t : ℕ → Set Y) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal (δ / 4)),
      (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) < μH[s] S + ε₁ := by
    refine (le_trans ?_ (Measure.hausdorffMeasure_apply s S).symm.le).trans_lt
      (ENNReal.lt_add_right htop hε₁_ne)
    exact le_iSup₂_of_le (ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.mpr (by positivity)) le_rfl
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨t, hSt, ht_diam, ht_sum⟩ := hlt
  obtain ⟨ε₂, hε₂_pos, hε₂_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr (half_pos hε).ne') ℕ
  classical
  have hball : ∀ n : ℕ, (t n).Nonempty → ∃ (x : Y) (d : ℝ),
      0 < d ∧ 2 * d ≤ δ ∧ t n ⊆ Metric.closedBall x d ∧
        ENNReal.ofReal (2 * d) ^ s ≤ (2 : ℝ≥0∞) ^ s * ediam (t n) ^ s + ε₂ n := fun n ⟨x, hx⟩ ↦ by
    have hlt_diam : ediam (t n) < ENNReal.ofReal (δ / 2) :=
      (ht_diam n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have hε'_ne : ((ε₂ n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr (hε₂_pos n).ne', h2_ne_top⟩
    obtain ⟨η, hη_pos, hη_le, hη_pow⟩ :=
      ENNReal.exists_pos_forall_mem_Icc_rpow_le_add hlt_diam hε'_ne s
    have hdt_top : ediam (t n) ≠ ⊤ := ne_top_of_lt hlt_diam
    let d : ℝ := (ediam (t n)).toReal + (η : ℝ)
    have hofReal_d : ENNReal.ofReal d = ediam (t n) + (η : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg η.coe_nonneg,
        ENNReal.ofReal_toReal hdt_top, ENNReal.ofReal_coe_nnreal]
    refine ⟨x, d, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hη_pos),
      ?_, fun y hy ↦ ?_, ?_⟩
    · have hd_le : d ≤ δ / 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hofReal_d]; exact hη_le
      linarith
    · rw [Metric.mem_closedBall, dist_edist]
      exact (ENNReal.toReal_mono hdt_top (Metric.edist_le_ediam_of_mem hy hx)).trans
        (le_add_of_nonneg_right η.coe_nonneg)
    · rw [ENNReal.ofReal_mul_rpow zero_le_two, ENNReal.ofReal_ofNat, hofReal_d]
      calc (2 : ℝ≥0∞) ^ s * (ediam (t n) + (η : ℝ≥0∞)) ^ s
          ≤ (2 : ℝ≥0∞) ^ s * (ediam (t n) ^ s + (ε₂ n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ s) :=
            mul_le_mul_right (hη_pow _ ⟨le_self_add, le_rfl⟩) _
        _ = (2 : ℝ≥0∞) ^ s * ediam (t n) ^ s + ε₂ n := by
            rw [mul_add, ENNReal.mul_div_cancel h2_ne_zero h2_ne_top]
  let c : ℕ → Option (Y × ℝ) := fun n ↦
    if hne : (t n).Nonempty then
      some ((hball n hne).choose, (hball n hne).choose_spec.choose)
    else none
  have hc : Metric.IsClosedBallCover δ S c := by
    refine ⟨fun n x r hn ↦ ?_, fun y hy ↦ ?_⟩
    · dsimp [c] at hn; split_ifs at hn with hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨rfl, rfl⟩
      have hspec := (hball n hne).choose_spec.choose_spec; exact ⟨hspec.1, hspec.2.1⟩
    · obtain ⟨n, hyn⟩ := mem_iUnion.mp (hSt hy)
      have hne : (t n).Nonempty := ⟨y, hyn⟩
      refine mem_iUnion.mpr ⟨n, ?_⟩
      simpa [c, hne] using (hball n hne).choose_spec.choose_spec.2.2.1 hyn
  calc sphericalHausdorffPreMeasureAux s δ S
      ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ s :=
        sphericalHausdorffPreMeasureAux_le_of_cover hc
    _ ≤ ∑' n, ((2 : ℝ≥0∞) ^ s * (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + ε₂ n) := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hne : (t n).Nonempty
        · simpa [c, hne] using (hball n hne).choose_spec.choose_spec.2.2.2
        · simp [c, hne]
    _ = (2 : ℝ≥0∞) ^ s * (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) +
          ∑' n, (ε₂ n : ℝ≥0∞) := by rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ (2 : ℝ≥0∞) ^ s * (μH[s] S + ε₁) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
        add_le_add (mul_le_mul_right ht_sum.le _) hε₂_sum.le
    _ = (2 : ℝ≥0∞) ^ s * μH[s] S + ε := by
        rw [mul_add, ENNReal.mul_div_cancel h2_ne_zero h2_ne_top, add_assoc,
          ← ENNReal.coe_add, add_halves]

/-- For $s \ge 0$, spherical Hausdorff measure and classical Hausdorff measure have the same null
sets. -/
theorem sphericalHausdorffMeasure_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    sphericalHausdorffMeasure s S = 0 ↔ μH[s] S = 0 :=
  ⟨fun h ↦ le_antisymm ((hausdorffMeasure_le_sphericalHausdorffMeasure hs S).trans_eq h) zero_le,
    fun h ↦ le_antisymm ((sphericalHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure hs S).trans_eq
      (by simp [h])) zero_le⟩

/-- For $s \ge 0$, spherical Hausdorff measure is infinite if and only if classical Hausdorff
measure is infinite. -/
theorem sphericalHausdorffMeasure_eq_top_iff {s : ℝ} (hs : 0 ≤ s) (S : Set Y) :
    sphericalHausdorffMeasure s S = ⊤ ↔ μH[s] S = ⊤ := by
  have h2_ne_top : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top
  rw [← not_iff_not, ← ne_eq, ← ne_eq]
  exact ⟨fun h ↦ ne_top_of_le_ne_top h (hausdorffMeasure_le_sphericalHausdorffMeasure hs S),
    fun h ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top h2_ne_top h)
      (sphericalHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure hs S)⟩

/-- The metric-measure dimension associated to classical Hausdorff measure coincides with
`dimH`. -/
theorem hausdorffMeasureDim_eq_dimH (S : Set Y) :
    Metric.metricMeasureDim (fun s E ↦ μH[s] E) S = dimH S := (dimH_eq_iInf S).symm

/-- The metric-measure dimension associated to spherical Hausdorff measure coincides with
`dimH`. -/
theorem sphericalHausdorffDim_eq_dimH (S : Set Y) :
    Metric.metricMeasureDim (fun s E ↦ sphericalHausdorffMeasure s E) S = dimH S :=
  (Metric.metricMeasureDim_congr_zero fun s ↦
    sphericalHausdorffMeasure_eq_zero_iff s.coe_nonneg S).trans (hausdorffMeasureDim_eq_dimH S)

end HausdorffComparison

end MeasureTheory

/-! ### Lipschitz and Bijective-Similarity Scaling -/

namespace LipschitzWith

/-- Global $K$-Lipschitz bound for `PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`: for
$s \ge 0$, $\mathcal{H}_{\mathrm{sph}}^s(f(E)) \le K^s \mathcal{H}_{\mathrm{sph}}^s(E)$. -/
theorem sphericalHausdorffOuterMeasure_image_le {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] {K : ℝ≥0} {f : X → Z} (hf : _root_.LipschitzWith K f) {s : ℝ}
    (hs : 0 ≤ s) (E : Set X) :
    MeasureTheory.sphericalHausdorffOuterMeasure s (f '' E) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.sphericalHausdorffOuterMeasure s E := by
  rcases eq_or_ne K 0 with rfl | hK0
  · rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hf_sub : ∀ r : ℝ, 0 < r → f '' E ⊆ _root_.Metric.closedBall (f x₀) r := by
      rintro r hr _ ⟨x, _, rfl⟩
      exact _root_.Metric.mem_closedBall.mpr ((show dist (f x) (f x₀) ≤ 0 by
        simpa using hf.dist_le_mul x x₀).trans hr.le)
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [ENNReal.rpow_zero, one_mul]
      refine (MeasureTheory.sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_).trans
        (MeasureTheory.one_le_sphericalHausdorffOuterMeasure_zero_of_nonempty ⟨x₀, hx₀⟩)
      exact (MeasureTheory.sphericalHausdorffPreMeasureAux_mono_set 0 δ
        (hf_sub (δ / 2) (by positivity))).trans
        ((MeasureTheory.sphericalHausdorffPreMeasureAux_closedBall_le 0 (f x₀)
          (by positivity) (by linarith)).trans_eq (by simp))
    · rw [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hs_pos, zero_mul]
      refine MeasureTheory.sphericalHausdorffOuterMeasure_le fun δ hδ ↦
        ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
      obtain ⟨ε, hε_pos, hε_le, hε_pow⟩ :=
        MeasureTheory.exists_radius_pos_two_mul_le_rpow_le hs_pos hδ hη
      simpa using (MeasureTheory.sphericalHausdorffPreMeasureAux_mono_set s δ
        (hf_sub ε hε_pos)).trans
        ((MeasureTheory.sphericalHausdorffPreMeasureAux_closedBall_le s (f x₀) hε_pos hε_le).trans
          hε_pow)
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have hc0 : (K : ℝ≥0∞) ^ s ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)) ENNReal.coe_ne_top).ne'
    have hctop : (K : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top
    refine MeasureTheory.sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_
    refine le_trans ?_ (mul_le_mul_right
      (MeasureTheory.le_sphericalHausdorffOuterMeasure_of_pos s (div_pos hδ hK_pos) E) _)
    rw [MeasureTheory.sphericalHausdorffPreMeasureAux_def s (δ / K) E,
      ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun c ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hc ↦ ?_
    let c' : ℕ → Option (Z × ℝ) := fun n ↦ (c n).map fun p ↦ (f p.1, (K : ℝ) * p.2)
    have hc' : Metric.IsClosedBallCover δ (f '' E) c' := by
      refine ⟨fun n z ρ hn ↦ ?_, ?_⟩
      · cases hcn : c n with
        | none => simp [c', hcn] at hn
        | some p =>
          simp only [c', hcn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
          rcases hn with ⟨rfl, rfl⟩; obtain ⟨hr_pos, hr_le⟩ := hc.1 n p.1 p.2 hcn
          refine ⟨mul_pos hK_pos hr_pos, ?_⟩
          calc 2 * ((K : ℝ) * p.2) = (K : ℝ) * (2 * p.2) := by ring
            _ ≤ (K : ℝ) * (δ / K) := mul_le_mul_of_nonneg_left hr_le K.coe_nonneg
            _ = δ := mul_div_cancel₀ δ hK_pos.ne'
      · rintro _ ⟨x, hxE, rfl⟩; obtain ⟨n, hxn⟩ := mem_iUnion.mp (hc.2 hxE)
        refine mem_iUnion.mpr ⟨n, ?_⟩
        cases hcn : c n with
        | none => simp [hcn] at hxn
        | some p =>
          simp only [hcn, Option.elim_some, _root_.Metric.mem_closedBall] at hxn
          simpa [c', hcn] using (hf.dist_le_mul x p.1).trans
            (mul_le_mul_of_nonneg_left hxn K.coe_nonneg)
    refine (MeasureTheory.sphericalHausdorffPreMeasureAux_le_of_cover hc').trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    cases hcn : c n with
    | none => simp [c', hcn]
    | some p =>
      simp only [c', hcn, Option.map_some, Option.elim_some]
      rw [show 2 * ((K : ℝ) * p.2) = (K : ℝ) * (2 * p.2) by ring,
        ENNReal.ofReal_mul_rpow K.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Global $K$-Lipschitz bound for `PaperLib.MeasureTheory.sphericalHausdorffMeasure` ($s \ge 0$)
on Borel metric spaces. -/
theorem sphericalHausdorffMeasure_image_le {Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {K : ℝ≥0} {f : Y → Z}
    (hf : _root_.LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) (E : Set Y) :
    MeasureTheory.sphericalHausdorffMeasure s (f '' E) ≤
      (K : ℝ≥0∞) ^ s * MeasureTheory.sphericalHausdorffMeasure s E := by
  rw [MeasureTheory.sphericalHausdorffMeasure_apply hs,
    MeasureTheory.sphericalHausdorffMeasure_apply hs]
  exact sphericalHausdorffOuterMeasure_image_le hf hs E

end LipschitzWith

namespace MeasureTheory

section SimilarityAndWitness

/-- Bijective positive-ratio similarity scaling for
`PaperLib.MeasureTheory.sphericalHausdorffOuterMeasure`: if $h : X \to Z$ is a bijection satisfying
$d(h(x), h(y)) = r\,d(x, y)$ with $r > 0$ and $s \ge 0$, then
$\mathcal{H}_{\mathrm{sph}}^s(h(E)) = r^s \mathcal{H}_{\mathrm{sph}}^s(E)$. -/
theorem sphericalHausdorffOuterMeasure_image_similarity_bijective {X Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Z] {h : X → Z} (hbij : Function.Bijective h)
    {r : ℝ} (hr : 0 < r) (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) {s : ℝ} (hs : 0 ≤ s)
    (E : Set X) :
    sphericalHausdorffOuterMeasure s (h '' E) =
      ENNReal.ofReal r ^ s * sphericalHausdorffOuterMeasure s E := by
  have hlip : _root_.LipschitzWith r.toNNReal h := _root_.LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal r hr.le, hdist x y]
  refine le_antisymm (by simpa [ENNReal.ofReal, hr.le] using
    LipschitzWith.sphericalHausdorffOuterMeasure_image_le hlip hs E) ?_
  let e : X ≃ Z := Equiv.ofBijective h hbij
  have hlip_inv : _root_.LipschitzWith r⁻¹.toNNReal e.symm :=
    _root_.LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal r⁻¹ (inv_pos.mpr hr).le]
      have huv : dist u v = r * dist (e.symm u) (e.symm v) := by
        calc dist u v = dist (h (e.symm u)) (h (e.symm v)) := by
              rw [show h (e.symm u) = u from e.apply_symm_apply u,
                show h (e.symm v) = v from e.apply_symm_apply v]
          _ = r * dist (e.symm u) (e.symm v) := hdist _ _
      rw [huv, inv_mul_cancel_left₀ hr.ne']
  have himg : e.symm '' (h '' E) = E := e.symm_image_image E
  have hinv_le := LipschitzWith.sphericalHausdorffOuterMeasure_image_le hlip_inv hs (h '' E)
  rw [himg, show (r⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal r⁻¹ by rfl] at hinv_le
  calc ENNReal.ofReal r ^ s * sphericalHausdorffOuterMeasure s E
      ≤ ENNReal.ofReal r ^ s *
          (ENNReal.ofReal r⁻¹ ^ s * sphericalHausdorffOuterMeasure s (h '' E)) :=
        mul_le_mul_right hinv_le _
    _ = (ENNReal.ofReal (r * r⁻¹)) ^ s * sphericalHausdorffOuterMeasure s (h '' E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul_rpow hr.le]
    _ = sphericalHausdorffOuterMeasure s (h '' E) := by
        rw [mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]

/-- Bijective positive-ratio similarity scaling for
`PaperLib.MeasureTheory.sphericalHausdorffMeasure` on Borel metric spaces. -/
theorem sphericalHausdorffMeasure_image_similarity_bijective {Y Z : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {h : Y → Z} (hbij : Function.Bijective h) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) {s : ℝ} (hs : 0 ≤ s) (E : Set Y) :
    sphericalHausdorffMeasure s (h '' E) =
      ENNReal.ofReal r ^ s * sphericalHausdorffMeasure s E := by
  rw [sphericalHausdorffMeasure_apply hs, sphericalHausdorffMeasure_apply hs]
  exact sphericalHausdorffOuterMeasure_image_similarity_bijective hbij hr hdist hs E

/-- Exact unit-interval benchmark on $\mathbb{R}$: $\mathcal{H}_{\mathrm{sph}}^1([0, 1]) = 1$. -/
theorem sphericalHausdorffMeasure_one_Icc_zero_one :
    sphericalHausdorffMeasure 1 (Set.Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sphericalHausdorffMeasure_apply zero_le_one]
    refine sphericalHausdorffOuterMeasure_le fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    let N : ℕ := k + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let r : ℝ := 1 / (2 * (N : ℝ))
    have h2r_le : 2 * r ≤ δ :=
      (show 2 * r = 1 / ((k : ℝ) + 1) by dsimp [r, N]; push_cast; field_simp).trans_le hk.le
    let c : ℕ → Option (ℝ × ℝ) := fun n ↦
      if n < N then some ((2 * (n : ℝ) + 1) / (2 * (N : ℝ)), r) else none
    have hc : Metric.IsClosedBallCover δ (Set.Icc (0 : ℝ) 1) c := by
      refine ⟨fun n x ρ hn ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp [c] at hn; split_ifs at hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hn; rcases hn with ⟨_, rfl⟩
        exact ⟨by positivity, h2r_le⟩
      · let m : ℕ := min k ⌊x * (N : ℝ)⌋₊
        have hmN : m < N := Nat.lt_succ_of_le (Nat.min_le_left _ _)
        refine mem_iUnion.mpr ⟨m, ?_⟩
        simp only [c, hmN, ↓reduceIte, Option.elim_some, _root_.Metric.mem_closedBall, Real.dist_eq]
        have hfloor : (⌊x * (N : ℝ)⌋₊ : ℝ) ≤ x * (N : ℝ) :=
          Nat.floor_le (mul_nonneg hx.1 hN_pos.le)
        have hbounds : (m : ℝ) ≤ x * (N : ℝ) ∧ x * (N : ℝ) ≤ (m : ℝ) + 1 := by
          rcases le_total k ⌊x * (N : ℝ)⌋₊ with hlek | hleF
          · rw [show m = k from min_eq_left hlek]
            refine ⟨(Nat.cast_le.mpr hlek).trans hfloor, ?_⟩
            have hxN : x * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hx.2 hN_pos.le
            dsimp [N] at hxN ⊢; push_cast at hxN ⊢; linarith
          · rw [show m = ⌊x * (N : ℝ)⌋₊ from min_eq_right hleF]
            exact ⟨hfloor, (Nat.lt_floor_add_one _).le⟩
        rw [abs_le, show x - (2 * (m : ℝ) + 1) / (2 * (N : ℝ)) =
          (2 * (x * (N : ℝ)) - (2 * (m : ℝ) + 1)) / (2 * (N : ℝ)) by field_simp [hN_pos.ne']]
        dsimp [r]
        exact ⟨by rw [neg_div', div_le_div_iff_of_pos_right (by positivity)]; linarith,
          by rw [div_le_div_iff_of_pos_right (by positivity)]; linarith⟩
    refine (sphericalHausdorffPreMeasureAux_le_of_cover hc).trans ?_
    have hsum : (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (2 * p.2) ^ (1 : ℝ)) =
        ∑ n ∈ Finset.range N, ENNReal.ofReal (2 * r) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · exact Finset.sum_congr rfl fun n hn ↦ by simp [c, Finset.mem_range.mp hn]
      · exact fun n hn ↦ by simp [c, Finset.mem_range.not.mp hn]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_one.mpr (by dsimp [r]; field_simp [hN_pos.ne']; exact le_rfl)
  · calc (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ = μH[1] (Set.Icc (0 : ℝ) 1) := by rw [hausdorffMeasure_real]
      _ ≤ sphericalHausdorffMeasure 1 (Set.Icc (0 : ℝ) 1) :=
          hausdorffMeasure_le_sphericalHausdorffMeasure zero_le_one _

end SimilarityAndWitness

end MeasureTheory

end PaperLib
