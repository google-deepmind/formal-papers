module

public import PaperLib.Analysis.Sobolev.VisualBoundary
public import PaperLib.MeasureTheory.Geometric.BallHausdorffContent

import PaperLib.Analysis.Sobolev.HardyContentChains
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hausdorff-Content Criteria and Half-Line Benchmarks for Weighted Hardy Inequalities

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
Hausdorff-content sufficiency criteria for weighted $(p, \beta)$-Hardy inequalities on proper open
subsets of $\mathbb{R}^n$, derives the John-curve visual boundary corollary, and proves base-case
and critical-exponent sharpness benchmarks on the positive half-line:

1. **Lehrbäck's boundary density criterion
   (`MeasureTheory.lehrback_weightedHardy_of_hausdorffContent`)**:
   if $n \ge 1$, $\Omega \subsetneq \mathbb{R}^n$ is nonempty and open, $1 < p < \infty$,
   $0 \le s \le n - 1$, $C_0 > 0$, and
   $\mathcal{H}^s_{\infty,\mathrm{ball}}(\partial\Omega \cap B(x, 2 d_\Omega(x))) \ge
   C_0 d_\Omega(x)^s$ for all $x \in \Omega$, then $\Omega$ admits the $(p, \beta)$-Hardy
   inequality for every $\beta < p - n + s$ (Lehrbäck 2014, Theorem 1.2).
2. **Koskela–Lehrbäck's localized visual boundary criterion
   (`MeasureTheory.koskelaLehrback_weightedHardy_of_visualBoundary`)** and its John-curve corollary
   **(`MeasureTheory.koskelaLehrback_weightedHardy_of_johnVisualBoundary`)**:
   if $n \ge 1$, $\Omega \subsetneq \mathbb{R}^n$ is a nonempty connected open set,
   $1 < p < \infty$, $0 \le s \le n$, $c \ge 1$, $C_0 \ge 2$, $C > 0$, and
   $\mathcal{H}^s_{\infty,\mathrm{ball}}(v_x(c)\text{--}\partial\Omega \cap B(x, C_0 d_\Omega(x)))
   \ge C d_\Omega(x)^s$ for all $x \in \Omega$, then $\Omega$ admits the $(p, \beta)$-Hardy
   inequality for every $\beta < p - n + s$ (Koskela–Lehrbäck 2009, Theorem 1.4).
3. **Positive half-line benchmarks**:
   on $\Omega_+ = \{x \in \mathbb{R}^1 : x_0 > 0\}$, we verify the John visual boundary content
   lower bound (`MeasureTheory.positiveHalfLine_johnVisualBoundary_content`), prove the
   unconditional $(2, 0)$-Hardy inequality with constant $C = 4$
   (`MeasureTheory.admitsWeightedHardy_positiveHalfLine`), and prove failure at the critical
   exponent $\beta = p - n + s = 1$
   (`MeasureTheory.not_admitsWeightedHardy_positiveHalfLine_critical`).

## Main results

* `MeasureTheory.lehrback_weightedHardy_of_hausdorffContent`.
* `MeasureTheory.koskelaLehrback_weightedHardy_of_visualBoundary`,
  `MeasureTheory.koskelaLehrback_weightedHardy_of_johnVisualBoundary`.
* `MeasureTheory.positiveHalfLine_johnVisualBoundary_content`,
  `MeasureTheory.admitsWeightedHardy_positiveHalfLine`,
  `MeasureTheory.not_admitsWeightedHardy_positiveHalfLine_critical`.

## References

* P. Koskela and J. Lehrbäck, *Weighted pointwise Hardy inequalities*, J. Lond. Math. Soc. (2)
  **79**(3) (2009), 757–779, Theorem 1.4.
* J. Lehrbäck, *Weighted Hardy inequalities beyond Lipschitz domains*, Proc. Amer. Math. Soc.
  **142**(5) (2014), 1705–1715, Theorem 1.2.
* H. Abbas, A. Azzouz, *Rectifiability of the straight visible boundary and the limits of
  segment-based Hardy criteria*, arXiv:2609.22407 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Hausdorff-Content Sufficiency Criteria -/

section SufficiencyCriteria

/-- **Lehrbäck's Boundary Density Criterion** (J. Lehrbäck, "Weighted Hardy inequalities beyond
Lipschitz domains", *Proc. Amer. Math. Soc.* 142(5), 2014, 1705–1715, Theorem 1.2): if $n \ge 1$,
$\Omega \subsetneq \mathbb{R}^n$ is a nonempty open set, $1 < p < \infty$, $0 \le s \le n - 1$,
$C_0 > 0$, and
$$\mathcal{H}^s_{\infty,\mathrm{ball}}\bigl(\partial\Omega \cap
  B(x, 2\,\mathrm{dist}(x, \partial\Omega))\bigr) \ge C_0 \, \mathrm{dist}(x, \partial\Omega)^s
  \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + s$. -/
theorem lehrback_weightedHardy_of_hausdorffContent
    {n : ℕ} (_hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (_hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ Set.univ)
    {p s C₀ : ℝ} (hp : 1 < p) (_hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1) (hC₀ : 0 < C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C₀ * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (frontier Ω ∩ Metric.ball x (2 * Metric.infDist x (frontier Ω))))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β :=
  PaperLib.MeasureTheory.lehrback_weightedHardy_of_hausdorffContent
    hΩ_open hΩ_proper hp hs₁ hC₀ hcov hβ

/-- **Koskela–Lehrbäck's Localized Visual Boundary Criterion** (P. Koskela and J. Lehrbäck,
"Weighted pointwise Hardy inequalities", *J. Lond. Math. Soc. (2)* 79(3), 2009, 757–779,
Theorem 1.4): if $n \ge 1$, $\Omega \subsetneq \mathbb{R}^n$ is a nonempty connected open set,
$1 < p < \infty$, $0 \le s \le n$, $c \ge 1$, $C_0 \ge 2$, $C > 0$, and
$$\mathcal{H}^s_{\infty,\mathrm{ball}}\bigl(v_x(c)\text{--}\partial\Omega \cap
  B(x, C_0\,\mathrm{dist}(x, \partial\Omega))\bigr) \ge C \, \mathrm{dist}(x, \partial\Omega)^s
  \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + s$. -/
theorem koskelaLehrback_weightedHardy_of_visualBoundary
    {n : ℕ} (_hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (_hΩ_conn : IsPreconnected Ω) (_hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ Set.univ)
    {p s c C₀ C : ℝ} (hp : 1 < p) (_hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ))
    (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (Metric.visualBoundary Ω x c ∩
          Metric.ball x (C₀ * Metric.infDist x (frontier Ω))))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β :=
  PaperLib.MeasureTheory.koskelaLehrback_weightedHardy_of_visualBoundary
    hΩ_open hΩ_proper hp hs₁ hc hC₀ hC hcov hβ

/-- **John-Curve Visual Boundary Criterion** (corollary of Koskela–Lehrbäck 2009, Theorem 1.4):
if $n \ge 1$, $\Omega \subsetneq \mathbb{R}^n$ is a nonempty connected open set, $1 < p < \infty$,
$0 \le s \le n$, $c \ge 1$, $C > 0$, and
$\mathcal{H}^s_{\infty,\mathrm{ball}}(v^{\mathrm{John}}_x(c)\text{--}\partial\Omega) \ge
C\,\mathrm{dist}(x, \partial\Omega)^s$ for every $x \in \Omega$, then $\Omega$ admits the
$(p, \beta)$-Hardy inequality for every $\beta < p - n + s$. -/
theorem koskelaLehrback_weightedHardy_of_johnVisualBoundary
    {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (hΩ_ne : Ω.Nonempty) (hΩ_proper : Ω ≠ Set.univ)
    {p s c C : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ))
    (hc : 1 ≤ c) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s (Metric.johnVisualBoundary Ω x c))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  have h2c : (2 : ℝ) ≤ 2 * c := by linarith
  refine koskelaLehrback_weightedHardy_of_visualBoundary
    hn hΩ_open hΩ_conn hΩ_ne hΩ_proper hp hs₀ hs₁ hc h2c hC (fun x hx ↦ ?_) hβ
  refine (hcov x hx).trans (ballHausdorffContent_mono s ?_)
  exact Metric.johnVisualBoundary_subset_visualBoundary_inter_ball hΩ_open hΩ_proper hx hc

end SufficiencyCriteria

/-! ### 2. Positive Half-Line Benchmarks Under Standard Lean Axioms -/

section HalfLineBenchmarks

private def positiveHalfLine : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 < x 0}

private noncomputable def realEquivEuclideanOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (uniqueElim t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  map_add' a b := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  map_smul' c a := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  norm_map' t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    change √(|t| ^ 2) = |t|
    exact Real.sqrt_sq (abs_nonneg t)

@[simp]
private theorem realEquivEuclideanOne_apply (t : ℝ) (i : Fin 1) :
    realEquivEuclideanOne t i = t := rfl

@[simp]
private theorem realEquivEuclideanOne_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuclideanOne.symm x = x 0 := rfl

private theorem norm_euclideanOne_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  have h := realEquivEuclideanOne.symm.norm_map x
  simpa using h.symm

private theorem dist_euclideanOne_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_euclideanOne_eq_abs]
  rfl

private theorem isOpen_positiveHalfLine : IsOpen positiveHalfLine :=
  isOpen_Ioi.preimage realEquivEuclideanOne.symm.continuous

private theorem frontier_positiveHalfLine : frontier positiveHalfLine = {0} := by
  have hclos : closure positiveHalfLine = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal (fun x (hx : 0 < x 0) ↦ le_of_lt hx)
        (isClosed_Ici.preimage realEquivEuclideanOne.symm.continuous)
    · intro x hx
      rw [Set.mem_ofPred_eq] at hx
      rcases eq_or_lt_of_le hx with hx0 | hxpos
      · have hx_eq : x = 0 := by
          ext i
          rw [Fin.eq_zero i]
          exact hx0.symm
        subst hx_eq
        refine mem_closure_of_tendsto
          (f := fun k : ℕ ↦ realEquivEuclideanOne ((1 : ℝ) / ((k : ℝ) + 1)))
          (b := atTop) ?_ (Eventually.of_forall fun k ↦ by
            change 0 < (realEquivEuclideanOne ((1 : ℝ) / ((k : ℝ) + 1))) 0
            rw [realEquivEuclideanOne_apply]
            positivity)
        have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact realEquivEuclideanOne.continuous.continuousAt.tendsto.comp htend
      · exact subset_closure hxpos
  rw [isOpen_positiveHalfLine.frontier_eq, hclos]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, positiveHalfLine, not_lt, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    rw [Fin.eq_zero i]
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

private theorem infDist_frontier_positiveHalfLine {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ positiveHalfLine) :
    Metric.infDist x (frontier positiveHalfLine) = x 0 := by
  have hx0 : 0 < x 0 := hx
  rw [frontier_positiveHalfLine, Metric.infDist_singleton, dist_euclideanOne_eq_abs]
  simp [abs_of_pos hx0]

/-- On the positive half-line $\Omega_+ = \{x \in \mathbb{R}^1 : x_0 > 0\}$, every point $x \in
\Omega_+$ has $0$-dimensional open-ball Hausdorff content at least $1$ on its John visual boundary
$v^{\mathrm{John}}_x(1)\text{--}\partial\Omega_+$, witnessing joint non-vacuity of the localized and
John visual boundary hypotheses at $n = 1$, $s = 0$, $c = 1$, $C = 1$. -/
theorem positiveHalfLine_johnVisualBoundary_content :
    ∀ x ∈ ({y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} : Set (EuclideanSpace ℝ (Fin 1))),
      (1 : ℝ≥0∞) ≤ ballHausdorffContent 0
        (Metric.johnVisualBoundary {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} x 1) := by
  change ∀ x ∈ positiveHalfLine,
    (1 : ℝ≥0∞) ≤ ballHausdorffContent 0 (Metric.johnVisualBoundary positiveHalfLine x 1)
  intro x hx
  have hx0 : 0 < x 0 := hx
  refine ballHausdorffContent_nonempty_zero ⟨0, Metric.mem_johnVisualBoundary_iff.mpr ?_⟩
  let ℓ : ℝ := x 0
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ realEquivEuclideanOne (ℓ - t)
  refine ⟨by simp [frontier_positiveHalfLine], ℓ, γ, hx0.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
    intro a ha b hb hab
    have h_iso : ∀ s t : ℝ, edist (γ s) (γ t) = edist s t := fun s t ↦ by
      rw [edist_dist, edist_dist, dist_euclideanOne_eq_abs, Real.dist_eq]
      simp only [γ, realEquivEuclideanOne_apply]
      have hsub : ℓ - s - (ℓ - t) = -(s - t) := by ring
      rw [hsub, abs_neg]
    have h_lip : LipschitzOnWith 1 γ (Icc 0 ℓ ∩ Icc a b) := by
      intro s _ t _
      rw [ENNReal.coe_one, one_mul]
      exact (h_iso s t).le
    refine le_antisymm ?_ ?_
    · have hid := monotoneOn_id.eVariationOn_eq (s := Icc 0 ℓ ∩ Icc a b)
        ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
      rw [inter_assoc, inter_self] at hid
      have hcomp := h_lip.comp_eVariationOn_le (mapsTo_id (Icc 0 ℓ ∩ Icc a b))
      simp only [Function.comp_def, id_eq, ENNReal.coe_one, one_mul] at hcomp
      simpa using hcomp.trans hid.le
    · have hed := eVariationOn.edist_le γ (s := Icc 0 ℓ ∩ Icc a b)
        ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
      rw [h_iso a b, edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hed
      simpa using hed
  · ext i
    rw [Fin.eq_zero i]
    simp [γ, ℓ]
  · ext i
    rw [Fin.eq_zero i]
    simp [γ, ℓ]
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · refine mem_insert_iff.mpr (Or.inl ?_)
      ext i
      rw [Fin.eq_zero i]
      simp [γ, ℓ]
    · refine mem_insert_of_mem 0 ?_
      change 0 < (γ t) 0
      simp only [γ, realEquivEuclideanOne_apply]
      linarith
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa using Metric.infDist_nonneg
    · have hmem : γ t ∈ positiveHalfLine := by
        change 0 < (γ t) 0
        simp only [γ, realEquivEuclideanOne_apply]
        linarith
      change (1 : ℝ)⁻¹ * (ℓ - t) ≤ Metric.infDist (γ t) (frontier positiveHalfLine)
      rw [infDist_frontier_positiveHalfLine hmem]
      simp [γ]

private theorem measurePreserving_realEquivEuclideanOne :
    MeasurePreserving realEquivEuclideanOne volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private theorem norm_gradient_comp_realEquivEuclideanOne
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (realEquivEuclideanOne t)) :
    ‖gradient u (realEquivEuclideanOne t)‖ = |deriv (u ∘ realEquivEuclideanOne) t| := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fderiv ℝ u (realEquivEuclideanOne t)
  let φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := realEquivEuclideanOne.toContinuousLinearEquiv
  have hcomp : fderiv ℝ (u ∘ realEquivEuclideanOne) t = L.comp φ := by
    have hu' : DifferentiableAt ℝ u (φ t) := hu
    change fderiv ℝ (u ∘ φ) t = L.comp φ
    rw [fderiv_comp t hu' φ.differentiableAt, φ.fderiv]
    rfl
  have hderiv : ‖fderiv ℝ (u ∘ realEquivEuclideanOne) t‖ =
      |deriv (u ∘ realEquivEuclideanOne) t| := by
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
  rw [← hderiv, hcomp]
  exact (L.opNorm_comp_linearIsometryEquiv realEquivEuclideanOne).symm

private theorem positiveHalfLine_integrals_eq_interval {p β : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsupp : tsupport (u ∘ realEquivEuclideanOne) ⊆ Ioo a b) :
    (∫ x in positiveHalfLine, |u x| ^ p *
        Metric.infDist x (frontier positiveHalfLine) ^ (β - p) =
      ∫ t in a..b, |(u ∘ realEquivEuclideanOne) t| ^ p * t ^ (β - p)) ∧
    (∫ x in positiveHalfLine, ‖gradient u x‖ ^ p *
        Metric.infDist x (frontier positiveHalfLine) ^ β =
      ∫ t in a..b, |deriv (u ∘ realEquivEuclideanOne) t| ^ p * t ^ β) := by
  let g : ℝ → ℝ := u ∘ realEquivEuclideanOne
  have hpre : realEquivEuclideanOne ⁻¹' positiveHalfLine = Ioi (0 : ℝ) := by
    ext t
    simp [positiveHalfLine]
  have hemb : MeasurableEmbedding realEquivEuclideanOne :=
    realEquivEuclideanOne.toHomeomorph.measurableEmbedding
  have hIoc_sub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ha ht.1
  have hg_zero : ∀ t, t ∉ Ioc a b → g t = 0 := fun t ht ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact ht (Ioo_subset_Ioc_self (hsupp hmem))
  have hdg_zero : ∀ t, t ∉ Ioc a b → deriv g t = 0 := fun t ht ↦ by
    have hnot : t ∉ tsupport g := fun hmem ↦ ht (Ioo_subset_Ioc_self (hsupp hmem))
    have hev : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simpa using hev.deriv_eq
  refine ⟨?_, ?_⟩
  · rw [← measurePreserving_realEquivEuclideanOne.setIntegral_preimage_emb hemb
      (fun x ↦ |u x| ^ p * Metric.infDist x (frontier positiveHalfLine) ^ (β - p))
      positiveHalfLine, hpre]
    have hcongr : EqOn
        (fun t ↦ |u (realEquivEuclideanOne t)| ^ p *
          Metric.infDist (realEquivEuclideanOne t) (frontier positiveHalfLine) ^ (β - p))
        (fun t ↦ |g t| ^ p * t ^ (β - p)) (Ioi (0 : ℝ)) := fun t ht ↦ by
      have hmem : realEquivEuclideanOne t ∈ positiveHalfLine := ht
      dsimp only
      rw [infDist_frontier_positiveHalfLine hmem, realEquivEuclideanOne_apply]
      rfl
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      ← integral_indicator measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ |g t| ^ p * t ^ (β - p)) =
        (Ioc a b).indicator (fun t ↦ |g t| ^ p * t ^ (β - p)) := by
      ext t
      by_cases ht : t ∈ Ioc a b
      · simp [ht, hIoc_sub ht]
      · simp [ht, hg_zero t ht, Real.zero_rpow hp.ne']
    rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab.le]
  · rw [← measurePreserving_realEquivEuclideanOne.setIntegral_preimage_emb hemb
      (fun x ↦ ‖gradient u x‖ ^ p * Metric.infDist x (frontier positiveHalfLine) ^ β)
      positiveHalfLine, hpre]
    have hcongr : EqOn
        (fun t ↦ ‖gradient u (realEquivEuclideanOne t)‖ ^ p *
          Metric.infDist (realEquivEuclideanOne t) (frontier positiveHalfLine) ^ β)
        (fun t ↦ |deriv g t| ^ p * t ^ β) (Ioi (0 : ℝ)) := fun t ht ↦ by
      have hmem : realEquivEuclideanOne t ∈ positiveHalfLine := ht
      have hu_diff : DifferentiableAt ℝ u (realEquivEuclideanOne t) :=
        (hu.differentiable (by simp)).differentiableAt
      dsimp only
      rw [infDist_frontier_positiveHalfLine hmem, realEquivEuclideanOne_apply,
        norm_gradient_comp_realEquivEuclideanOne hu_diff]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      ← integral_indicator measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ |deriv g t| ^ p * t ^ β) =
        (Ioc a b).indicator (fun t ↦ |deriv g t| ^ p * t ^ β) := by
      ext t
      by_cases ht : t ∈ Ioc a b
      · simp [ht, hIoc_sub ht]
      · simp [ht, hdg_zero t ht, Real.zero_rpow hp.ne']
    rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab.le]

/-- **Unconditional $(2, 0)$-Hardy Inequality on the Positive Half-Line**: under standard Lean
axioms, $\Omega_+ = \{x \in \mathbb{R}^1 : x_0 > 0\}$ admits the $(2, 0)$-Hardy inequality with
constant $C = 4$. -/
theorem admitsWeightedHardy_positiveHalfLine :
    AdmitsWeightedHardy ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}) 2 0 := by
  rw [admitsWeightedHardy_iff]
  change ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 1) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ positiveHalfLine →
      ∫ x in positiveHalfLine, |u x| ^ (2 : ℝ) *
        Metric.infDist x (frontier positiveHalfLine) ^ ((0 : ℝ) - 2) ≤
      C * ∫ x in positiveHalfLine, ‖gradient u x‖ ^ (2 : ℝ) *
        Metric.infDist x (frontier positiveHalfLine) ^ (0 : ℝ)
  refine ⟨4, by norm_num, fun u hu_diff hu_supp hu_sub ↦ ?_⟩
  let g : ℝ → ℝ := u ∘ realEquivEuclideanOne
  have hg_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    hu_diff.comp realEquivEuclideanOne.toContinuousLinearEquiv.contDiff
  have hg_cont : Continuous g := hg_diff.continuous
  have hdg_cont : Continuous (deriv g) := hg_diff.continuous_deriv (by simp)
  have htsupp_eq : tsupport g = realEquivEuclideanOne ⁻¹' tsupport u := by
    rw [tsupport, Function.support_comp_eq_preimage]
    exact (realEquivEuclideanOne.toHomeomorph.preimage_closure (Function.support u)).symm
  have htsupp_sub : tsupport g ⊆ Ioi (0 : ℝ) := by
    rw [htsupp_eq]
    intro t ht
    exact hu_sub ht
  have htsupp_comp : IsCompact (tsupport g) := by
    rw [htsupp_eq]
    exact realEquivEuclideanOne.toHomeomorph.isCompact_preimage.mpr hu_supp
  rcases (tsupport g).eq_empty_or_nonempty with hemp | hne
  · have hg0 : ∀ t, g t = 0 := fun t ↦ image_eq_zero_of_notMem_tsupport (by simp [hemp])
    have hu0 : u = 0 := funext fun x ↦ by
      have h := hg0 (realEquivEuclideanOne.symm x)
      change u (realEquivEuclideanOne (realEquivEuclideanOne.symm x)) = 0 at h
      rwa [realEquivEuclideanOne.apply_symm_apply] at h
    subst hu0
    have hL : ∫ x in positiveHalfLine, |(0 : EuclideanSpace ℝ (Fin 1) → ℝ) x| ^ (2 : ℝ) *
        Metric.infDist x (frontier positiveHalfLine) ^ ((0 : ℝ) - 2) = 0 := by
      simp
    have hR : 0 ≤ ∫ x in positiveHalfLine,
        ‖gradient (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ (2 : ℝ) *
          Metric.infDist x (frontier positiveHalfLine) ^ (0 : ℝ) :=
      integral_nonneg fun _ ↦ by positivity
    linarith
  · obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := htsupp_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max_le⟩ := htsupp_comp.exists_isMaxOn hne continuousOn_id
    have ht_min_pos : 0 < t_min := htsupp_sub ht_min_mem
    have ht_min_max : t_min ≤ t_max := ht_min_le ht_max_mem
    let a : ℝ := t_min / 2
    let b : ℝ := t_max + 1
    have ha_pos : 0 < a := half_pos ht_min_pos
    have ha_lt : a < t_min := half_lt_self ht_min_pos
    have hb_gt : t_max < b := lt_add_one t_max
    have hab : a < b := lt_of_lt_of_le ha_lt (ht_min_max.trans hb_gt.le)
    have hsupp_Ioo : tsupport g ⊆ Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le ha_lt (ht_min_le ht), lt_of_le_of_lt (ht_max_le ht) hb_gt⟩
    obtain ⟨hLHS, hRHS⟩ :=
      positiveHalfLine_integrals_eq_interval (by norm_num : (0 : ℝ) < 2) hu_diff ha_pos hab
        hsupp_Ioo
    rw [hLHS, hRHS]
    have hga : g a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp_Ioo h).1.ne rfl
    have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp_Ioo h).2.ne rfl
    have hLHS_congr :
        EqOn (fun t ↦ |(u ∘ realEquivEuclideanOne) t| ^ (2 : ℝ) * t ^ ((0 : ℝ) - 2))
          (fun t ↦ g t ^ 2 / t ^ 2) (uIcc a b) := fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      dsimp only [g]
      rw [Real.rpow_two, sq_abs, zero_sub, Real.rpow_neg ht_pos.le, Real.rpow_two, div_eq_mul_inv]
    have hRHS_congr :
        EqOn (fun t ↦ |deriv (u ∘ realEquivEuclideanOne) t| ^ (2 : ℝ) * t ^ (0 : ℝ))
          (fun t ↦ deriv g t ^ 2) (uIcc a b) := fun t _ ↦ by
      dsimp only [g]
      rw [Real.rpow_two, sq_abs, Real.rpow_zero, mul_one]
    rw [intervalIntegral.integral_congr hLHS_congr, intervalIntegral.integral_congr hRHS_congr]
    have hne0 : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le ha_pos ht.1).ne'
    have hderiv_F : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ g s ^ 2 / s)
        (2 * g t * deriv g t / t - g t ^ 2 / t ^ 2) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht
      have hg_d : HasDerivAt g (deriv g t) t :=
        (hg_diff.differentiable (by simp)).differentiableAt.hasDerivAt
      have hdiv := (hg_d.fun_pow 2).div (hasDerivAt_id t) (hne0 t ht)
      convert hdiv using 1
      · rfl
      · have ht0 : t ≠ 0 := hne0 t ht
        simp only [id_eq, Nat.cast_ofNat]
        norm_num
        field_simp
    have hint_diff : IntervalIntegrable
        (fun t ↦ 2 * g t * deriv g t / t - g t ^ 2 / t ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (((continuousOn_const.mul hg_cont.continuousOn).mul hdg_cont.continuousOn).div
        continuousOn_id hne0).sub
        ((hg_cont.continuousOn.pow 2).div (continuousOn_id.pow 2) fun t ht ↦
          pow_ne_zero 2 (hne0 t ht))
    have hftc : ∫ t in a..b, (2 * g t * deriv g t / t - g t ^ 2 / t ^ 2) =
        g b ^ 2 / b - g a ^ 2 / a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hint_diff
    rw [hga, hgb] at hftc
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hftc
    have hint1 : IntervalIntegrable (fun t ↦ 2 * g t * deriv g t / t) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact ((continuousOn_const.mul hg_cont.continuousOn).mul hdg_cont.continuousOn).div
        continuousOn_id hne0
    have hint2 : IntervalIntegrable (fun t ↦ g t ^ 2 / t ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (hg_cont.continuousOn.pow 2).div (continuousOn_id.pow 2) fun t ht ↦
        pow_ne_zero 2 (hne0 t ht)
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    have hibp : ∫ t in a..b, g t ^ 2 / t ^ 2 = ∫ t in a..b, 2 * g t * deriv g t / t := by
      linarith
    have hsq_nonneg : 0 ≤ ∫ t in a..b, (deriv g t - g t / (2 * t)) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
    have hexpand : EqOn (fun t ↦ (deriv g t - g t / (2 * t)) ^ 2)
        (fun t ↦ deriv g t ^ 2 - (1 / 2) * (2 * g t * deriv g t / t) +
          (1 / 4) * (g t ^ 2 / t ^ 2)) (uIcc a b) := fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht
      have ht0 : t ≠ 0 := hne0 t ht
      field_simp
      ring
    rw [intervalIntegral.integral_congr hexpand] at hsq_nonneg
    have hint_dg : IntervalIntegrable (fun t ↦ deriv g t ^ 2) volume a b :=
      (hdg_cont.pow 2).intervalIntegrable a b
    have hint_half : IntervalIntegrable
        (fun t ↦ (1 / 2 : ℝ) * (2 * g t * deriv g t / t)) volume a b :=
      hint1.const_mul (1 / 2)
    have hint_quarter : IntervalIntegrable
        (fun t ↦ (1 / 4 : ℝ) * (g t ^ 2 / t ^ 2)) volume a b :=
      hint2.const_mul (1 / 4)
    rw [intervalIntegral.integral_add (hint_dg.sub hint_half) hint_quarter,
      intervalIntegral.integral_sub hint_dg hint_half,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hibp] at hsq_nonneg
    linarith

private noncomputable def criticalCutoff (R t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1 / 2)) * Real.smoothTransition ((2 * R - t) / R)

private theorem contDiff_criticalCutoff (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (criticalCutoff R) := by
  unfold criticalCutoff
  fun_prop

private theorem criticalCutoff_eq_one {R t : ℝ} (hR : 2 ≤ R) (ht1 : 1 ≤ t) (htR : t ≤ R) :
    criticalCutoff R t = 1 := by
  have h1 : 1 ≤ 2 * (t - 1 / 2) := by linarith
  have hR_pos : 0 < R := by linarith
  have h2 : 1 ≤ (2 * R - t) / R := by
    rw [le_div_iff₀ hR_pos]
    linarith
  simp only [criticalCutoff]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private theorem tsupport_criticalCutoff_subset {R : ℝ} (hR : 2 ≤ R) :
    tsupport (criticalCutoff R) ⊆ Ioo (1 / 4 : ℝ) (2 * R + 1) := by
  have hR_pos : 0 < R := by linarith
  have hsub : Function.support (criticalCutoff R) ⊆ Icc (1 / 2 : ℝ) (2 * R) := by
    intro t ht
    rw [Function.mem_support] at ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hle : 2 * (t - 1 / 2) ≤ 0 := by linarith [not_le.mp hlt]
      simp only [criticalCutoff] at ht
      rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul] at ht
      exact ht rfl
    · by_contra hlt
      have hle : (2 * R - t) / R ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hlt]) hR_pos.le
      simp only [criticalCutoff] at ht
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero] at ht
      exact ht rfl
  exact (closure_minimal hsub isClosed_Icc).trans fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem deriv_criticalCutoff_left {R t : ℝ} (hR : 2 ≤ R) (ht : t < R) :
    deriv (criticalCutoff R) t = 2 * deriv Real.smoothTransition (2 * (t - 1 / 2)) := by
  have hR_pos : 0 < R := by linarith
  have hev : criticalCutoff R =ᶠ[𝓝 t] fun y ↦ Real.smoothTransition (2 * (y - 1 / 2)) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    have h2 : 1 ≤ (2 * R - y) / R := by
      rw [le_div_iff₀ hR_pos]
      linarith
    simp only [criticalCutoff]
    rw [Real.smoothTransition.one_of_one_le h2, mul_one]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 * (t - 1 / 2))) (2 * (t - 1 / 2)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1 / 2)) 2 t := by
    have hd := ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul 2
    convert hd using 1
    · ext y
      simp
    · ring
  change deriv (Real.smoothTransition ∘ fun y : ℝ ↦ 2 * (y - 1 / 2)) t = _
  rw [(h1.comp t h2).deriv, mul_comm]

private theorem deriv_criticalCutoff_mid {R t : ℝ} (hR : 2 ≤ R) (ht1 : 1 < t) (htR : t < R) :
    deriv (criticalCutoff R) t = 0 := by
  have hev : criticalCutoff R =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht1 htR] with y hy
    exact criticalCutoff_eq_one hR hy.1.le hy.2.le
  simpa using hev.deriv_eq

private theorem deriv_criticalCutoff_right {R t : ℝ} (hR : 2 ≤ R) (ht1 : 1 < t) :
    deriv (criticalCutoff R) t =
      (-R⁻¹) * deriv Real.smoothTransition (2 - R⁻¹ * t) := by
  have hR_pos : 0 < R := by linarith
  have hev : criticalCutoff R =ᶠ[𝓝 t] fun y ↦ Real.smoothTransition (2 - R⁻¹ * y) := by
    filter_upwards [lt_mem_nhds ht1] with y hy
    have h1 : 1 ≤ 2 * (y - 1 / 2) := by linarith
    have hdiv : (2 * R - y) / R = 2 - R⁻¹ * y := by
      field_simp [hR_pos.ne']
    simp only [criticalCutoff]
    rw [Real.smoothTransition.one_of_one_le h1, one_mul, hdiv]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - R⁻¹ * t)) (2 - R⁻¹ * t) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 - R⁻¹ * y) (-R⁻¹) t := by
    have hd := (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul R⁻¹)
    convert hd using 1
    · ext y
      simp
    · ring
  change deriv (Real.smoothTransition ∘ fun y : ℝ ↦ 2 - R⁻¹ * y) t = _
  rw [(h1.comp t h2).deriv, mul_comm]

/-- **Sharpness at the Critical Exponent $\beta = p - n + s = 1$**: under standard Lean axioms, the
positive half-line $\Omega_+ = \{x \in \mathbb{R}^1 : x_0 > 0\}$ ($n = 1$, $p = 2$, $s = 0$) does
not admit the $(2, 1)$-Hardy inequality. -/
theorem not_admitsWeightedHardy_positiveHalfLine_critical :
    ¬ AdmitsWeightedHardy ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}) 2 1 := by
  rw [admitsWeightedHardy_iff]
  rintro ⟨C, hC_pos, hHardy⟩
  let η : ℝ → ℝ := Real.smoothTransition
  have hη_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η := Real.smoothTransition.contDiff
  let M₁ : ℝ := ∫ t in (1 / 4 : ℝ)..1, 4 * deriv η (2 * (t - 1 / 2)) ^ 2 * t
  let M₂ : ℝ := ∫ s in (1 : ℝ)..2, deriv η (2 - s) ^ 2 * s
  let M₀ : ℝ := M₁ + M₂
  let R : ℝ := max 2 (Real.exp (C * M₀ + 1))
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let uR : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ criticalCutoff R (x 0)
  have huR_comp : uR ∘ realEquivEuclideanOne = criticalCutoff R := rfl
  have huR_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uR :=
    (contDiff_criticalCutoff R).comp realEquivEuclideanOne.symm.toContinuousLinearEquiv.contDiff
  have htsupp_g : tsupport (uR ∘ realEquivEuclideanOne) ⊆ Ioo (1 / 4 : ℝ) (2 * R + 1) :=
    tsupport_criticalCutoff_subset hR_ge2
  have htsupp_uR : tsupport uR = realEquivEuclideanOne.symm ⁻¹' tsupport (criticalCutoff R) := by
    rw [tsupport]
    have hsupp : Function.support uR =
        ⇑realEquivEuclideanOne.symm ⁻¹' Function.support (criticalCutoff R) := by
      ext x
      simp [uR]
    rw [hsupp]
    exact (realEquivEuclideanOne.symm.toHomeomorph.preimage_closure
      (Function.support (criticalCutoff R))).symm
  have huR_sub : tsupport uR ⊆ positiveHalfLine := by
    rw [htsupp_uR]
    intro x hx
    exact lt_trans (by norm_num) (htsupp_g hx).1
  have huR_supp : HasCompactSupport uR := by
    rw [HasCompactSupport, htsupp_uR]
    refine realEquivEuclideanOne.symm.toHomeomorph.isCompact_preimage.mpr ?_
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (htsupp_g.trans Ioo_subset_Icc_self)
  have hbound : ∫ x in positiveHalfLine, |uR x| ^ (2 : ℝ) *
      Metric.infDist x (frontier positiveHalfLine) ^ ((1 : ℝ) - 2) ≤
      C * ∫ x in positiveHalfLine, ‖gradient uR x‖ ^ (2 : ℝ) *
        Metric.infDist x (frontier positiveHalfLine) ^ (1 : ℝ) :=
    hHardy uR huR_diff huR_supp huR_sub
  obtain ⟨hLHS, hRHS⟩ := positiveHalfLine_integrals_eq_interval (by norm_num : (0 : ℝ) < 2)
    huR_diff (a := 1 / 4) (b := 2 * R + 1) (by norm_num) (by linarith) htsupp_g
  rw [hLHS, hRHS, huR_comp] at hbound
  have hLHS_congr : EqOn
      (fun t ↦ |criticalCutoff R t| ^ (2 : ℝ) * t ^ ((1 : ℝ) - 2))
      (fun t ↦ criticalCutoff R t ^ 2 * t⁻¹) (uIcc (1 / 4) (2 * R + 1)) := fun t _ ↦ by
    dsimp only
    rw [Real.rpow_two, sq_abs, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have hRHS_congr : EqOn
      (fun t ↦ |deriv (criticalCutoff R) t| ^ (2 : ℝ) * t ^ (1 : ℝ))
      (fun t ↦ deriv (criticalCutoff R) t ^ 2 * t) (uIcc (1 / 4) (2 * R + 1)) := fun t _ ↦ by
    dsimp only
    rw [Real.rpow_two, sq_abs, Real.rpow_one]
  rw [intervalIntegral.integral_congr hLHS_congr, intervalIntegral.integral_congr hRHS_congr]
    at hbound
  have hLHS_ge : Real.log R ≤
      ∫ t in (1 / 4 : ℝ)..(2 * R + 1), criticalCutoff R t ^ 2 * t⁻¹ := by
    have hcont_L : ContinuousOn (fun t ↦ criticalCutoff R t ^ 2 * t⁻¹)
        (Icc (1 / 4) (2 * R + 1)) := by
      refine ((contDiff_criticalCutoff R).continuous.continuousOn.pow 2).mul
        (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le (by norm_num) ht.1).ne')
    have hmono := intervalIntegral.integral_mono_interval (μ := volume)
      (by norm_num : (1 / 4 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ R)
      (by linarith : R ≤ 2 * R + 1)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        positivity))
      (hcont_L.intervalIntegrable_of_Icc (by linarith))
    have hcongr_1R : EqOn (fun t ↦ criticalCutoff R t ^ 2 * t⁻¹) (fun t ↦ t⁻¹)
        (uIcc (1 : ℝ) R) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      dsimp only
      rw [criticalCutoff_eq_one hR_ge2 ht.1 ht.2, one_pow, one_mul]
    rw [intervalIntegral.integral_congr hcongr_1R,
      integral_inv_of_pos zero_lt_one hR_pos, div_one] at hmono
    exact hmono
  have hRHS_le : ∫ t in (1 / 4 : ℝ)..(2 * R + 1), deriv (criticalCutoff R) t ^ 2 * t ≤ M₀ := by
    let F : ℝ → ℝ := fun t ↦ deriv (criticalCutoff R) t ^ 2 * t
    have hF_cont : Continuous F :=
      (((contDiff_criticalCutoff R).continuous_deriv (by simp)).pow 2).mul continuous_id
    have hsplit1 : ∫ t in (1 / 4 : ℝ)..(2 * R + 1), F t =
        (∫ t in (1 / 4 : ℝ)..1, F t) + (∫ t in (1 : ℝ)..(2 * R + 1), F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (1 / 4) 1)
        (hF_cont.intervalIntegrable 1 (2 * R + 1))).symm
    have hsplit2 : ∫ t in (1 : ℝ)..(2 * R + 1), F t =
        (∫ t in (1 : ℝ)..R, F t) + (∫ t in R..(2 * R + 1), F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable 1 R)
        (hF_cont.intervalIntegrable R (2 * R + 1))).symm
    have hsplit3 : ∫ t in R..(2 * R + 1), F t =
        (∫ t in R..(2 * R), F t) + (∫ t in (2 * R)..(2 * R + 1), F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable R (2 * R))
        (hF_cont.intervalIntegrable (2 * R) (2 * R + 1))).symm
    have hint_1 : ∫ t in (1 / 4 : ℝ)..1, F t = M₁ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have htR : t < R := lt_of_le_of_lt ht.2 (by linarith)
      rw [show F t = deriv (criticalCutoff R) t ^ 2 * t from rfl,
        deriv_criticalCutoff_left hR_ge2 htR]
      ring
    have hint_2 : ∫ t in (1 : ℝ)..R, F t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [show F t = deriv (criticalCutoff R) t ^ 2 * t from rfl,
        deriv_criticalCutoff_mid hR_ge2 ht.1 ht.2]
      simp
    have hint_3 : ∫ t in R..(2 * R), F t = M₂ := by
      have hcongr3 : EqOn F (fun t ↦ R⁻¹ * (deriv η (2 - R⁻¹ * t) ^ 2 * (R⁻¹ * t)))
          (uIcc R (2 * R)) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht1 : 1 < t := lt_of_lt_of_le (by linarith) ht.1
        rw [show F t = deriv (criticalCutoff R) t ^ 2 * t from rfl,
          deriv_criticalCutoff_right hR_ge2 ht1]
        have hR0 : R ≠ 0 := hR_pos.ne'
        field_simp
        ring
      rw [intervalIntegral.integral_congr hcongr3, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s ↦ deriv η (2 - s) ^ 2 * s)
          (inv_ne_zero hR_pos.ne')]
      have hR1 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
      have hR2 : R⁻¹ * (2 * R) = 2 := by field_simp [hR_pos.ne']
      rw [hR1, hR2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (inv_ne_zero hR_pos.ne'), one_mul]
    have hint_4 : ∫ t in (2 * R)..(2 * R + 1), F t = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hev : criticalCutoff R =ᶠ[𝓝 t] 0 := by
        filter_upwards [lt_mem_nhds ht.1] with y hy
        have hle : (2 * R - y) / R ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hR_pos.le
        simp only [criticalCutoff]
        rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
        rfl
      have hd0 : deriv (criticalCutoff R) t = 0 := by simpa using hev.deriv_eq
      simp [F, hd0]
    rw [hsplit1, hsplit2, hsplit3, hint_1, hint_2, hint_3, hint_4]
    linarith
  have hlog_le : Real.log R ≤ C * M₀ :=
    hLHS_ge.trans (hbound.trans (mul_le_mul_of_nonneg_left hRHS_le hC_pos.le))
  have hexp_le : C * M₀ + 1 ≤ Real.log R := by
    rw [← Real.log_exp (C * M₀ + 1)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  linarith

end HalfLineBenchmarks

end MeasureTheory
