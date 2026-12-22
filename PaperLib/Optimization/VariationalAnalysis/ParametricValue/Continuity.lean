module

public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Comparison

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Continuity and Asymptotic Divergence of Parametric Value Functions

Continuity, semicontinuity, finite attainment, and asymptotic coercivity results for the
parametric value functions `PaperLib.VariationalAnalysis.supFg`,
`PaperLib.VariationalAnalysis.infFg`, and `PaperLib.VariationalAnalysis.strictSupFg`:

1. **Unconditional lower semicontinuity of `strictSupFg`**: for any lower semicontinuous $f$ and
   arbitrary $g$, $s \mapsto \sup_{g(x) < s} f(x)$ is lower semicontinuous on $\mathbb{R}$.
2. **Sublevel density and lower semicontinuity of `supFg`**: characterization of lower
   hemicontinuity of $s \mapsto [g \le s]$ on $\{s \mid \inf g \le s\}$ by
   $\forall s > \inf g,\ [g \le s] \subseteq \overline{[g < s]}$, yielding `LowerSemicontinuousOn`
   and `ContinuousOn` of `supFg f g` on $\{s \mid \inf g \le s\}$, and the dual results for
   `infFg f g` on $\{s \mid s \le \sup g\}$.
3. **Upper semicontinuity, finite attainment, and asymptotics**: global upper semicontinuity of
   `supFg` (resp. global lower semicontinuity of `infFg`), finite-valuedness and attainment on
   $\{s \mid \inf g \le s\}$ (resp. $\{s \mid s \le \sup g\}$), and asymptotic divergence at
   $+\infty$ (resp. $-\infty$).
4. **Extended lower semicontinuity of `infFg`**: compact-intersection criterion for global lower
   semicontinuity of `infFg` without level-boundedness of $-g$, satisfied whenever $f$ is lower
   semicontinuous and level-bounded and $g$ attains its global supremum if bounded above.
5. **Sharpness witness on `EuclideanSpace ℝ (Fin 1)`**: continuous positive-definite
   level-bounded $f$ and $g$ with $\inf g = 0$ where `supFg f g` jumps strictly above $\inf g$.

## Main declarations

- `PaperLib.VariationalAnalysis.lowerHemicontinuous_strictSublevel`,
  `PaperLib.VariationalAnalysis.lowerSemicontinuous_strictSupFg`.
- `PaperLib.VariationalAnalysis.lowerHemicontinuousOn_sublevel_iff`,
  `PaperLib.VariationalAnalysis.lowerSemicontinuousOn_supFg`,
  `PaperLib.VariationalAnalysis.upperHemicontinuous_sublevel`,
  `PaperLib.VariationalAnalysis.upperSemicontinuous_supFg`,
  `PaperLib.VariationalAnalysis.exists_isMax_supFg_of_iInf_le`,
  `PaperLib.VariationalAnalysis.tendsto_supFg_atTop`,
  `PaperLib.VariationalAnalysis.continuousOn_supFg`.
- `PaperLib.VariationalAnalysis.upperSemicontinuousOn_infFg`,
  `PaperLib.VariationalAnalysis.lowerSemicontinuous_infFg`,
  `PaperLib.VariationalAnalysis.exists_isMin_infFg_of_le_iSup`,
  `PaperLib.VariationalAnalysis.continuousOn_infFg`,
  `PaperLib.VariationalAnalysis.tendsto_infFg_atBot`.
- `PaperLib.VariationalAnalysis.lowerSemicontinuous_infFg_of_compact_inter`,
  `PaperLib.VariationalAnalysis.exists_compact_inter_infFg_of_isLevelBounded`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- W. W. Hogan, *Point-to-set maps in mathematical programming*, SIAM Review **15** (1973), no. 3,
  591–603, doi:10.1137/1015073.
- C. M. Kellett, *A compendium of comparison function results*, Mathematics of Control, Signals,
  and Systems **26** (2014), no. 3, 339–374, doi:10.1007/s00498-014-0128-8.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd ed.,
  Springer, 2006, doi:10.1007/978-3-662-03961-8.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
* Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*,
  arXiv:2408.14440 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology PaperLib.MeasureTheory

namespace PaperLib.VariationalAnalysis

section Continuity

/-- For an arbitrary function $g$, the strict-sublevel correspondence $s \mapsto [g < s]$ is
globally lower hemicontinuous on $\mathbb{R}$. -/
theorem lowerHemicontinuous_strictSublevel {X : Type*} [TopologicalSpace X] (g : X → ℝ) :
    LowerHemicontinuous (fun s : ℝ ↦ {x : X | g x < s}) := by
  rw [lowerHemicontinuous_iff]
  intro s
  rw [lowerHemicontinuousAt_iff]
  intro U _ ⟨x, hx, hxU⟩
  filter_upwards [isOpen_Ioi.mem_nhds hx] with s' hs'
  exact ⟨x, hs', hxU⟩

/-- The strict-sublevel value function $s \mapsto \sup_{g(x) < s} f(x)$ is unconditionally lower
semicontinuous on $\mathbb{R}$ whenever $f$ is lower semicontinuous. -/
theorem lowerSemicontinuous_strictSupFg {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (g : X → ℝ) :
    LowerSemicontinuous (strictSupFg f g) := by
  have heq : strictSupFg f g =
      _root_.MeasureTheory.erealCorrespondenceSup (fun s : ℝ ↦ {x : X | g x < s})
        (fun _ x ↦ (f x : EReal)) := funext (strictSupFg_eq_erealCorrespondenceSup f g)
  rw [heq]
  exact lowerSemicontinuous_erealCorrespondenceSup
    (lowerHemicontinuous_strictSublevel g)
    ((continuous_coe_real_ereal.comp_lowerSemicontinuous hf
      EReal.coe_strictMono.monotone).comp continuous_snd)

/-- Characterization of lower hemicontinuity of the sublevel correspondence $s \mapsto [g \le s]$
on $\{s \in \mathbb{R} \mid \inf_x g(x) \le s\}$ by sublevel density
$\forall s > \inf_x g(x),\ [g \le s] \subseteq \overline{[g < s]}$. -/
theorem lowerHemicontinuousOn_sublevel_iff {X : Type*} [TopologicalSpace X] (g : X → ℝ) :
    LowerHemicontinuousOn (fun s : ℝ ↦ {x : X | g x ≤ s})
        {s : ℝ | (⨅ x : X, (g x : EReal)) ≤ s} ↔
      ∀ s : ℝ, (⨅ x : X, (g x : EReal)) < s →
        {x : X | g x ≤ s} ⊆ closure {x : X | g x < s} := by
  constructor
  · intro hLHC s hs x hx
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    have hev := (lowerHemicontinuousWithinAt_iff.mp (hLHC s hs.le)) U hU ⟨x, hx, hxU⟩
    obtain ⟨O, hO, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hO
    have hex_y : ∃ y₀ : X, g y₀ < s := by
      by_contra! hge
      exact (not_le_of_gt hs) (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hge y))
    obtain ⟨y₀, hy₀⟩ := hex_y
    let s' : ℝ := max (g y₀) (s - δ / 2)
    have hs'_lt : s' < s := max_lt hy₀ (sub_lt_self s (half_pos hδ))
    have hs'_mem : s' ∈ {t : ℝ | (⨅ x : X, (g x : EReal)) ≤ t} :=
      (iInf_le (fun w ↦ (g w : EReal)) y₀).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    have hs'_ball : s' ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
      linarith [le_max_right (g y₀) (s - δ / 2)]
    obtain ⟨y, hy_g, hyU⟩ := hO_sub ⟨hball hs'_ball, hs'_mem⟩
    exact ⟨y, hyU, lt_of_le_of_lt hy_g hs'_lt⟩
  · intro hdens s hs
    change LowerHemicontinuousWithinAt (fun t : ℝ ↦ {x : X | g x ≤ t})
      {t : ℝ | (⨅ x : X, (g x : EReal)) ≤ t} s
    rw [lowerHemicontinuousWithinAt_iff]
    intro U hU ⟨x, hx, hxU⟩
    rcases eq_or_lt_of_le (show (⨅ x : X, (g x : EReal)) ≤ s from hs) with heq | hlt
    · refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s' hs' ↦ ⟨x, ?_, hxU⟩)
      exact EReal.coe_le_coe_iff.mp ((EReal.coe_le_coe_iff.mpr hx).trans (heq ▸ hs'))
    · obtain ⟨y, hyU, hy_g⟩ := _root_.mem_closure_iff.mp (hdens s hlt hx) U hU hxU
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hy_g)] with s' hs'
      exact ⟨y, (show g y < s' from hs').le, hyU⟩

/-- Under lower semicontinuity of $f$ and sublevel density of $g$, $f^{\vee g}$ is lower
semicontinuous on $\{s \in \mathbb{R} \mid \inf_x g(x) \le s\}$ (and at every $s > \inf_x g(x)$).
-/
theorem lowerSemicontinuousOn_supFg {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf_lsc : LowerSemicontinuous f)
    (hg_dens : ∀ s : ℝ, (⨅ x : X, (g x : EReal)) < s →
      {x : X | g x ≤ s} ⊆ closure {x : X | g x < s}) :
    LowerSemicontinuousOn (supFg f g) {s : ℝ | (⨅ x : X, (g x : EReal)) ≤ s} := by
  have heq : supFg f g =
      _root_.MeasureTheory.erealCorrespondenceSup (fun s : ℝ ↦ {x : X | g x ≤ s})
        (fun _ x ↦ (f x : EReal)) := funext (supFg_eq_erealCorrespondenceSup f g)
  rw [heq]
  refine lowerSemicontinuousOn_erealCorrespondenceSup_of_lowerSemicontinuousOn
    ((lowerHemicontinuousOn_sublevel_iff g).mpr hg_dens) ?_
  exact ((continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc
    EReal.coe_strictMono.monotone).comp continuous_snd).lowerSemicontinuousOn _

/-- When $g$ is lower semicontinuous and level-bounded on a proper space, the sublevel
correspondence $s \mapsto [g \le s]$ is globally upper hemicontinuous on $\mathbb{R}$. -/
theorem upperHemicontinuous_sublevel {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {g : E → ℝ} (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g) :
    UpperHemicontinuous (fun s : ℝ ↦ {x : E | g x ≤ s}) := by
  refine upperHemicontinuous_iff_forall_isOpen.mpr fun s U hU hsub ↦ ?_
  let K : Set E := {x : E | g x ≤ s + 1}
  have hK_comp : IsCompact K := hg_lb.isCompact_sublevel hg_lsc (s + 1)
  by_cases hemp : (K ∩ Uᶜ).Nonempty
  · have hK₀_comp : IsCompact (K ∩ Uᶜ) := hK_comp.inter_right hU.isClosed_compl
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (hg_lsc.lowerSemicontinuousOn _).exists_isMinOn hemp hK₀_comp
    have hs_lt : s < g x₀ := by
      by_contra! hle
      exact hx₀_mem.2 (hsub hle)
    filter_upwards [isOpen_Iio.mem_nhds hs_lt] with s' hs' x hx
    have hx₀_g : g x₀ ≤ s + 1 := hx₀_mem.1
    have hxK : x ∈ K := hx.trans ((lt_of_lt_of_le hs' hx₀_g).le)
    by_contra hxU
    exact (not_le_of_gt hs') (hx.trans' (hx₀_min ⟨hxK, hxU⟩))
  · rw [not_nonempty_iff_eq_empty] at hemp
    filter_upwards [isOpen_Iio.mem_nhds (lt_add_one s)] with s' hs' x hx
    by_contra hxU
    have hmem : x ∈ K ∩ Uᶜ := ⟨hx.trans (le_of_lt hs'), hxU⟩
    rw [hemp] at hmem
    exact hmem

/-- **Upper semicontinuity of `supFg`**: if $g$ is lower semicontinuous and level-bounded on a
proper space and $f$ is upper semicontinuous, then `supFg f g` is globally upper semicontinuous
on $\mathbb{R}$. -/
theorem upperSemicontinuous_supFg {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {f g : E → ℝ} (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g)
    (hf_usc : UpperSemicontinuous f) :
    UpperSemicontinuous (supFg f g) := by
  have heq : supFg f g =
      _root_.MeasureTheory.erealCorrespondenceSup (fun s : ℝ ↦ {x : E | g x ≤ s})
        (fun _ x ↦ (f x : EReal)) := funext (supFg_eq_erealCorrespondenceSup f g)
  rw [heq]
  intro s
  have hF : UpperSemicontinuous (fun p : ℝ × E ↦ (f p.2 : EReal)) :=
    (continuous_coe_real_ereal.comp_upperSemicontinuous hf_usc
      EReal.coe_strictMono.monotone).comp continuous_snd
  exact PaperLib.MeasureTheory.upperSemicontinuousAt_erealCorrespondenceSup
    (upperHemicontinuous_iff.mp (upperHemicontinuous_sublevel hg_lsc hg_lb) s)
    (hg_lb.isCompact_sublevel hg_lsc s) fun a _ ↦ hF (s, a)

/-- When $g$ is lower semicontinuous and level-bounded on a proper space and $f$ is upper
semicontinuous, `supFg f g s` is finite and attained by a maximizer on $[g \le s]$ for every
$s \ge \inf_x g(x)$. -/
theorem exists_isMax_supFg_of_iInf_le {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [Nonempty E] {f g : E → ℝ} (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g)
    (hf_usc : UpperSemicontinuous f) {s : ℝ} (hs : (⨅ x : E, (g x : EReal)) ≤ s) :
    supFg f g s ≠ ⊥ ∧ supFg f g s ≠ ⊤ ∧ ∃ x₀ : E, g x₀ ≤ s ∧ (f x₀ : EReal) = supFg f g s := by
  have hne : {x : E | g x ≤ s}.Nonempty := by
    rcases eq_or_lt_of_le hs with heq | hlt
    · obtain ⟨_, y₀, hy₀_min, _⟩ := hg_lb.bddBelow_and_exists_isMin hg_lsc
      have hy₀_inf : (g y₀ : EReal) = ⨅ x : E, (g x : EReal) := le_antisymm
        (le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr (hy₀_min (mem_univ z)))
        (iInf_le (fun z ↦ (g z : EReal)) y₀)
      exact ⟨y₀, EReal.coe_le_coe_iff.mp (hy₀_inf ▸ heq.le)⟩
    · exact nonempty_sublevel_of_iInf_lt hlt
  have hcomp : IsCompact {x : E | g x ≤ s} := hg_lb.isCompact_sublevel hg_lsc s
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := (hf_usc.upperSemicontinuousOn _).exists_isMaxOn hne hcomp
  have heq : (f x₀ : EReal) = supFg f g s := le_antisymm (le_supFg hx₀_mem)
    (supFg_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (hx₀_max hy))
  refine ⟨?_, ?_, x₀, hx₀_mem, heq⟩ <;> rw [← heq]
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_top _

/-- **Asymptotic divergence of `supFg`**: on an unbounded seminormed space, if $f$ is
level-bounded then $\lim_{s \to +\infty} f^{\vee g}(s) = +\infty$ for any $g$. -/
theorem tendsto_supFg_atTop {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf_lb : IsLevelBounded f) (hunbdd : ¬ IsBounded (Set.univ : Set E)) (g : E → ℝ) :
    Tendsto (supFg f g) atTop (𝓝 (⊤ : EReal)) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨M, hM⟩ := EReal.mem_nhds_top_iff.mp hU
  obtain ⟨x, hx⟩ := hf_lb.forall_lt_of_not_isBounded hunbdd M
  filter_upwards [eventually_ge_atTop (g x)] with s hs
  exact hM ((EReal.coe_lt_coe_iff.mpr hx).trans_le (le_supFg hs))

/-- **Continuity of `supFg` on its effective domain**: if $f$ is continuous, $g$ is lower
semicontinuous and level-bounded, and $g$ satisfies sublevel density
$\forall s > \inf_x g(x),\ [g \le s] \subseteq \overline{[g < s]}$, then `supFg f g` is continuous
on $\{s \in \mathbb{R} \mid \inf_x g(x) \le s\}$. -/
theorem continuousOn_supFg {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] {f g : E → ℝ}
    (hf_cont : Continuous f) (hg_lsc : LowerSemicontinuous g) (hg_lb : IsLevelBounded g)
    (hg_dens : ∀ s : ℝ, (⨅ x : E, (g x : EReal)) < s →
      {x : E | g x ≤ s} ⊆ closure {x : E | g x < s}) :
    ContinuousOn (supFg f g) {s : ℝ | (⨅ x : E, (g x : EReal)) ≤ s} :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨lowerSemicontinuousOn_supFg hf_cont.lowerSemicontinuous hg_dens,
      (upperSemicontinuous_supFg hg_lsc hg_lb hf_cont.upperSemicontinuous).upperSemicontinuousOn _⟩

private lemma iInf_neg_ereal_eq_neg_iSup {X : Type*} (g : X → ℝ) :
    (⨅ x : X, ((-g x : ℝ) : EReal)) = -⨆ x : X, (g x : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine iSup_le fun x ↦ ?_
    simpa only [EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr
      (iInf_le (fun y : X ↦ ((-g y : ℝ) : EReal)) x)
  · refine le_iInf fun x ↦ ?_
    rw [← EReal.neg_le_neg_iff, neg_neg, EReal.coe_neg, neg_neg]
    exact le_iSup (fun y : X ↦ (g y : EReal)) x

private lemma supFg_neg_neg_comp {X : Type*} (f g : X → ℝ) :
    infFg f g = (fun y : EReal ↦ -y) ∘ (fun t : ℝ ↦ supFg (-f) (-g) t) ∘ (fun s : ℝ ↦ -s) := by
  ext s
  exact infFg_eq_neg_supFg f g s

/-- Dual of `lowerSemicontinuousOn_supFg`: under upper semicontinuity of $f$ and superlevel
density $\forall s < \sup_x g(x),\ [s \le g] \subseteq \overline{[s < g]}$, `infFg f g` is
upper semicontinuous on $\{s \in \mathbb{R} \mid s \le \sup_x g(x)\}$. -/
theorem upperSemicontinuousOn_infFg {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf_usc : UpperSemicontinuous f)
    (hg_dens : ∀ s : ℝ, (s : EReal) < ⨆ x : X, (g x : EReal) →
      {x : X | s ≤ g x} ⊆ closure {x : X | s < g x}) :
    UpperSemicontinuousOn (infFg f g) {s : ℝ | (s : EReal) ≤ ⨆ x : X, (g x : EReal)} := by
  have hlsc : LowerSemicontinuousOn (supFg (-f) (-g))
      {t : ℝ | (⨅ x : X, ((-g) x : EReal)) ≤ t} := by
    refine lowerSemicontinuousOn_supFg hf_usc.neg fun t ht ↦ ?_
    have ht_lt : ((-t : ℝ) : EReal) < ⨆ x : X, (g x : EReal) := by
      rw [Pi.neg_def, iInf_neg_ereal_eq_neg_iSup, ← EReal.neg_lt_neg_iff, neg_neg] at ht
      simpa only [EReal.coe_neg] using ht
    simpa only [Pi.neg_apply, neg_le, neg_lt] using hg_dens (-t) ht_lt
  have hcomp_lsc : LowerSemicontinuousOn ((fun t : ℝ ↦ supFg (-f) (-g) t) ∘ fun s : ℝ ↦ -s)
      {s : ℝ | (s : EReal) ≤ ⨆ x : X, (g x : EReal)} := by
    refine hlsc.comp continuous_neg.continuousOn fun s hs ↦ ?_
    change (⨅ x : X, ((-g) x : EReal)) ≤ ((-s : ℝ) : EReal)
    rw [Pi.neg_def, iInf_neg_ereal_eq_neg_iSup, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact hs
  rw [supFg_neg_neg_comp]
  exact (continuous_neg (G := EReal)).comp_lowerSemicontinuousOn_antitone hcomp_lsc
    EReal.neg_strictAnti.antitone

/-- Dual of `upperSemicontinuous_supFg`: if $g$ is upper semicontinuous with $-g$ level-bounded
on a proper space and $f$ is lower semicontinuous, then `infFg f g` is globally lower
semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_infFg {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {f g : E → ℝ} (hg_usc : UpperSemicontinuous g) (hg_lb : IsLevelBounded (-g))
    (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (infFg f g) := by
  have husc : UpperSemicontinuous (supFg (-f) (-g)) :=
    upperSemicontinuous_supFg hg_usc.neg hg_lb hf_lsc.neg
  have hcomp_usc : UpperSemicontinuous ((fun t : ℝ ↦ supFg (-f) (-g) t) ∘ fun s : ℝ ↦ -s) :=
    fun s ↦ husc.upperSemicontinuousAt (-s) |>.comp continuous_neg.continuousAt
  rw [supFg_neg_neg_comp]
  exact (continuous_neg (G := EReal)).comp_upperSemicontinuous_antitone hcomp_usc
    EReal.neg_strictAnti.antitone

/-- Dual of `exists_isMax_supFg_of_iInf_le`: when $g$ is upper semicontinuous with $-g$
level-bounded on a proper space and $f$ is lower semicontinuous, `infFg f g s` is finite and
attained by a minimizer on $[s \le g]$ for every $s \le \sup_x g(x)$. -/
theorem exists_isMin_infFg_of_le_iSup {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [Nonempty E] {f g : E → ℝ} (hg_usc : UpperSemicontinuous g) (hg_lb : IsLevelBounded (-g))
    (hf_lsc : LowerSemicontinuous f) {s : ℝ} (hs : (s : EReal) ≤ ⨆ x : E, (g x : EReal)) :
    infFg f g s ≠ ⊥ ∧ infFg f g s ≠ ⊤ ∧ ∃ x₀ : E, s ≤ g x₀ ∧ (f x₀ : EReal) = infFg f g s := by
  have hneg_s : (⨅ x : E, ((-g) x : EReal)) ≤ ((-s : ℝ) : EReal) := by
    rw [Pi.neg_def, iInf_neg_ereal_eq_neg_iSup, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact hs
  obtain ⟨hbot, htop, x₀, hx₀_g, hx₀_val⟩ :=
    exists_isMax_supFg_of_iInf_le hg_usc.neg hg_lb hf_lsc.neg hneg_s
  rw [infFg_eq_neg_supFg]
  refine ⟨?_, ?_, x₀, neg_le_neg_iff.mp hx₀_g, ?_⟩
  · simpa [EReal.neg_eq_bot_iff] using htop
  · simpa [EReal.neg_eq_top_iff] using hbot
  · rw [← hx₀_val, Pi.neg_apply, EReal.coe_neg, neg_neg]

/-- **Continuity of `infFg` on its effective domain**: if $f$ is continuous, $g$ is upper
semicontinuous with $-g$ level-bounded, and $g$ satisfies superlevel density
$\forall s < \sup_x g(x),\ [s \le g] \subseteq \overline{[s < g]}$, then `infFg f g` is continuous
on $\{s \in \mathbb{R} \mid s \le \sup_x g(x)\}$. -/
theorem continuousOn_infFg {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] {f g : E → ℝ}
    (hf_cont : Continuous f) (hg_usc : UpperSemicontinuous g) (hg_lb : IsLevelBounded (-g))
    (hg_dens : ∀ s : ℝ, (s : EReal) < ⨆ x : E, (g x : EReal) →
      {x : E | s ≤ g x} ⊆ closure {x : E | s < g x}) :
    ContinuousOn (infFg f g) {s : ℝ | (s : EReal) ≤ ⨆ x : E, (g x : EReal)} :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨(lowerSemicontinuous_infFg hg_usc hg_lb hf_cont.lowerSemicontinuous).lowerSemicontinuousOn _,
      upperSemicontinuousOn_infFg hf_cont.upperSemicontinuous hg_dens⟩

/-- **Asymptotic divergence of `infFg` at $-\infty$**: on an unbounded seminormed space, if $-f$
is level-bounded then $\lim_{s \to -\infty} f^{\wedge g}(s) = -\infty$ for any $g$. -/
theorem tendsto_infFg_atBot {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf_lb : IsLevelBounded (-f)) (hunbdd : ¬ IsBounded (Set.univ : Set E)) (g : E → ℝ) :
    Tendsto (infFg f g) atBot (𝓝 (⊥ : EReal)) := by
  have h1 : Tendsto (supFg (-f) (-g)) atTop (𝓝 (⊤ : EReal)) :=
    tendsto_supFg_atTop hf_lb hunbdd (-g)
  have h2 : Tendsto (fun s : ℝ ↦ -supFg (-f) (-g) (-s)) atBot (𝓝 (-(⊤ : EReal))) :=
    ((continuous_neg (G := EReal)).tendsto (⊤ : EReal)).comp (h1.comp tendsto_neg_atBot_atTop)
  rw [EReal.neg_top] at h2
  simpa only [← infFg_eq_neg_supFg] using h2

/-- **Extended lower semicontinuity for `infFg`**: without assuming level-boundedness of $-g$,
if $g$ is upper semicontinuous, attains its global supremum when bounded above, $f$ is lower
semicontinuous, and $C : \mathbb{R} \to \mathcal{P}(E)$ is compact-valued with
`infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x | s ≤ g x} ∩ C t))` whenever
$\inf g < s \le t \le \sup g$, then `infFg f g` is globally lower semicontinuous on $\mathbb{R}$.
-/
theorem lowerSemicontinuous_infFg_of_compact_inter {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (hg_usc : UpperSemicontinuous g)
    (hg_max : (⨆ x : E, (g x : EReal)) < ⊤ → ∃ x : E, (g x : EReal) = ⨆ y : E, (g y : EReal))
    {C : ℝ → Set E} (hC_comp : ∀ t : ℝ, IsCompact (C t))
    (hC_eq : ∀ s t : ℝ, (⨅ x : E, (g x : EReal)) < s → s ≤ t →
      (t : EReal) ≤ ⨆ x : E, (g x : EReal) →
      infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x : E | s ≤ g x} ∩ C t)))
    (hf_lsc : LowerSemicontinuous f) :
    LowerSemicontinuous (infFg f g) := by
  intro s c hc
  by_cases hE : IsEmpty E
  · have hbot : ∀ s', infFg f g s' = ⊤ := fun s' ↦
      infFg_empty (eq_empty_iff_forall_notMem.mpr fun x ↦ (IsEmpty.false x).elim)
    exact Eventually.of_forall fun s' ↦ by change c < infFg f g s'; rwa [hbot s', ← hbot s]
  rw [not_isEmpty_iff] at hE
  rcases le_or_gt (s : EReal) (⨅ x : E, (g x : EReal)) with hs_le | hs_gt
  · refine Eventually.of_forall fun s' ↦ hc.trans_le ?_
    rw [infFg_eq_iInf_of_le_iInf hs_le]
    exact le_infFg_iff.mpr fun x _ ↦ iInf_le (fun y : E ↦ (f y : EReal)) x
  rcases lt_or_ge (⨆ x : E, (g x : EReal)) (s : EReal) with hs_top | _hs_le_sup
  · have hsup_ne_top : (⨆ x : E, (g x : EReal)) ≠ ⊤ := (hs_top.trans (EReal.coe_lt_top s)).ne
    have hsup_ne_bot : (⨆ x : E, (g x : EReal)) ≠ ⊥ := by
      let y₀ : E := Classical.arbitrary E
      exact ((EReal.bot_lt_coe (g y₀)).trans_le (le_iSup (fun y ↦ (g y : EReal)) y₀)).ne'
    let M : ℝ := (⨆ x : E, (g x : EReal)).toReal
    have hM_eq : (M : EReal) = ⨆ x : E, (g x : EReal) := EReal.coe_toReal hsup_ne_top hsup_ne_bot
    filter_upwards [isOpen_Ioi.mem_nhds (EReal.coe_lt_coe_iff.mp (hM_eq ▸ hs_top))] with s' hs'
    rw [infFg_eq_top_of_iSup_lt (hM_eq ▸ EReal.coe_lt_coe_iff.mpr hs')]
    exact hc.trans_le le_top
  · by_contra hnot
    obtain ⟨u, hu_lim, hu_le⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp hnot)
    have hx_lo : ∃ x₀ : E, g x₀ < s := by
      by_contra! hge
      exact (not_le_of_gt hs_gt) (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hge x))
    obtain ⟨x₀, hx₀⟩ := hx_lo
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim.eventually (isOpen_Ioi.mem_nhds hx₀))
    let v : ℕ → ℝ := fun n ↦ u (n + N)
    have hv_lim : Tendsto v atTop (𝓝 s) := hu_lim.comp (tendsto_add_atTop_nat N)
    have hv_gt : ∀ n : ℕ, (⨅ x : E, (g x : EReal)) < v n := fun n ↦
      (iInf_le (fun y : E ↦ (g y : EReal)) x₀).trans_lt
        (EReal.coe_lt_coe_iff.mpr (hN (n + N) (Nat.le_add_left N n)))
    have hv_le_c : ∀ n : ℕ, infFg f g (v n) ≤ c := fun n ↦ not_lt.mp (hu_le (n + N))
    have hc_lt_top : c < ⊤ := hc.trans_le le_top
    have hv_le_sup : ∀ n : ℕ, (v n : EReal) ≤ ⨆ x : E, (g x : EReal) := fun n ↦ by
      by_contra! hgt
      exact (not_lt_of_ge ((infFg_eq_top_of_iSup_lt (f := f) hgt) ▸ hv_le_c n)) hc_lt_top
    have hv_bdd : BddAbove (range v) := hv_lim.bddAbove_range
    let sStar : ℝ := ⨆ n : ℕ, v n
    have hsStar_le_sup : (sStar : EReal) ≤ ⨆ x : E, (g x : EReal) := by
      rcases eq_or_lt_of_le (le_top : (⨆ x : E, (g x : EReal)) ≤ ⊤) with htop | hlt_top
      · rw [htop]; exact le_top
      · obtain ⟨x_m, hx_m⟩ := hg_max hlt_top
        rw [← hx_m, EReal.coe_le_coe_iff]
        refine ciSup_le fun n ↦ EReal.coe_le_coe_iff.mp ?_
        rw [hx_m]; exact hv_le_sup n
    have hex_min : ∀ n : ℕ, ∃ x_n ∈ {x : E | v n ≤ g x} ∩ C sStar, (f x_n : EReal) ≤ c := by
      intro n
      have h_inf := hC_eq (v n) sStar (hv_gt n) (le_ciSup hv_bdd n) hsStar_le_sup
      have hne_n : ({x : E | v n ≤ g x} ∩ C sStar).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro hemp; rw [hemp, image_empty, sInf_empty] at h_inf
        exact (not_lt_of_ge (h_inf ▸ hv_le_c n)) hc_lt_top
      have hK_n : IsCompact ({x : E | v n ≤ g x} ∩ C sStar) :=
        (hC_comp sStar).inter_left (hg_usc.isClosed_preimage (v n))
      obtain ⟨x_n, hx_mem, hx_min⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn hne_n hK_n
      refine ⟨x_n, hx_mem, ?_⟩
      have hval : (f x_n : EReal) = infFg f g (v n) := by
        rw [h_inf]
        exact le_antisymm (le_sInf fun _ ⟨y, hy, hyf⟩ ↦ hyf ▸ EReal.coe_le_coe_iff.mpr (hx_min hy))
          (sInf_le ⟨x_n, hx_mem, rfl⟩)
      exact hval.le.trans (hv_le_c n)
    choose x hx_mem hfx_le using hex_min
    have hmap : map x atTop ≤ 𝓟 (C sStar) :=
      le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦ (hx_mem n).2))
    obtain ⟨xStar, -, hxStar_cl⟩ := (hC_comp sStar).exists_clusterPt hmap
    have : (𝓝 xStar ⊓ map x atTop).NeBot := hxStar_cl
    have hg_ge : s ≤ g xStar := by
      refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      by_contra! hlt
      have h1 : ∀ᶠ y in 𝓝 xStar ⊓ map x atTop, g y < r :=
        (hg_usc xStar r hlt).filter_mono inf_le_left
      have h2_map : ∀ᶠ y in map x atTop, y ∈ x '' {n : ℕ | r < v n} :=
        image_mem_map (hv_lim.eventually (isOpen_Ioi.mem_nhds hr))
      have h2 : ∀ᶠ y in 𝓝 xStar ⊓ map x atTop, y ∈ x '' {n : ℕ | r < v n} :=
        h2_map.filter_mono inf_le_right
      obtain ⟨_, hgy, n, hvn, rfl⟩ := (h1.and h2).exists
      exact absurd hgy (not_lt_of_ge ((show r < v n from hvn).le.trans (hx_mem n).1))
    have hf_le : (f xStar : EReal) ≤ c := by
      by_contra! hlt
      have hev_f : ∀ᶠ y in 𝓝 xStar, c < (f y : EReal) :=
        (continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc
          EReal.coe_strictMono.monotone) xStar c hlt
      have h1 : ∀ᶠ y in 𝓝 xStar ⊓ map x atTop, c < (f y : EReal) :=
        hev_f.filter_mono inf_le_left
      have h2_map : ∀ᶠ y in map x atTop, y ∈ x '' {n : ℕ | (f (x n) : EReal) ≤ c} :=
        image_mem_map (Eventually.of_forall hfx_le)
      have h2 : ∀ᶠ y in 𝓝 xStar ⊓ map x atTop, y ∈ x '' {n : ℕ | (f (x n) : EReal) ≤ c} :=
        h2_map.filter_mono inf_le_right
      obtain ⟨_, hfy, n, hfn, rfl⟩ := (h1.and h2).exists
      exact (not_le_of_gt hfy) hfn
    exact (not_le_of_gt hc) ((infFg_le hg_ge).trans hf_le)

/-- **Level-boundedness criterion for the compact-intersection condition**: if $g$ attains its
global supremum when bounded above, and $f$ is lower semicontinuous and level-bounded on a proper
space, then there exists a compact-valued family $C$ satisfying the compact-intersection condition
of `lowerSemicontinuous_infFg_of_compact_inter`. -/
theorem exists_compact_inter_infFg_of_isLevelBounded {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {f g : E → ℝ}
    (hg_max : (⨆ x : E, (g x : EReal)) < ⊤ → ∃ x : E, (g x : EReal) = ⨆ y : E, (g y : EReal))
    (hf_lb : IsLevelBounded f) (hf_lsc : LowerSemicontinuous f) :
    ∃ C : ℝ → Set E, (∀ t : ℝ, IsCompact (C t)) ∧
      ∀ s t : ℝ, s ≤ t → (t : EReal) ≤ ⨆ x : E, (g x : EReal) →
        infFg f g s = sInf ((fun x ↦ (f x : EReal)) '' ({x : E | s ≤ g x} ∩ C t)) := by
  classical
  have hex : ∀ t : ℝ, (t : EReal) ≤ ⨆ x : E, (g x : EReal) → ∃ x_t : E, t ≤ g x_t := by
    intro t ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · have htop : (⨆ x : E, (g x : EReal)) < ⊤ := heq ▸ EReal.coe_lt_top t
      obtain ⟨x_t, hx_t⟩ := hg_max htop
      exact ⟨x_t, EReal.coe_le_coe_iff.mp (heq ▸ hx_t.symm).le⟩
    · exact nonempty_superlevel_of_lt_iSup hlt
  let C : ℝ → Set E := fun t ↦
    if ht : (t : EReal) ≤ ⨆ x : E, (g x : EReal) then
      {y : E | f y ≤ f (hex t ht).choose}
    else ∅
  refine ⟨C, fun t ↦ ?_, fun s t hst ht ↦ ?_⟩
  · by_cases ht : (t : EReal) ≤ ⨆ x : E, (g x : EReal)
    · rw [show C t = {y : E | f y ≤ f (hex t ht).choose} from dite_eq_left ht]
      exact hf_lb.isCompact_sublevel hf_lsc _
    · rw [show C t = ∅ from dite_eq_right ht]; exact isCompact_empty
  · rw [show C t = {y : E | f y ≤ f (hex t ht).choose} from dite_eq_left ht]
    let x_t : E := (hex t ht).choose
    have hx_t : t ≤ g x_t := (hex t ht).choose_spec
    have hx_mem : x_t ∈ {x : E | s ≤ g x} ∩ {y : E | f y ≤ f x_t} := ⟨hst.trans hx_t, by simp⟩
    refine le_antisymm ?_ ?_
    · exact le_sInf fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ infFg_le hy.1
    · exact le_infFg_iff.mpr fun y hy ↦ by
        by_cases hfy : f y ≤ f x_t
        · exact sInf_le ⟨y, ⟨hy, hfy⟩, rfl⟩
        · have hxt_inf :
              sInf ((fun x ↦ (f x : EReal)) '' ({x : E | s ≤ g x} ∩ {y : E | f y ≤ f x_t}))
                ≤ (f x_t : EReal) := sInf_le ⟨x_t, hx_mem, rfl⟩
          exact hxt_inf.trans (EReal.coe_le_coe_iff.mpr (not_le.mp hfy).le)

end Continuity

section Witnesses

private theorem not_lowerSemicontinuousAt_supFg_split_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ min |x 0| (|x 0 - 3| + 1)
    Continuous f ∧ IsPosDef f ∧ IsLevelBounded f ∧
      Continuous g ∧ IsPosDef g ∧ IsLevelBounded g ∧
      (⨅ x : EuclideanSpace ℝ (Fin 1), (g x : EReal)) = 0 ∧
      ¬ LowerSemicontinuousAt (supFg f g) 1 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ min |x 0| (|x 0 - 3| + 1)
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_pd : IsPosDef f := ⟨fun _ ↦ sq_nonneg _, fun x ↦ by simp [f]⟩
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact (h0.abs).min (((h0.sub continuous_const).abs).add continuous_const)
  have hg_pd : IsPosDef g := by
    refine ⟨fun x ↦ le_min (abs_nonneg _) (by positivity), fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · rcases min_cases |x 0| (|x 0 - 3| + 1) with ⟨h, _⟩ | ⟨h, _⟩
      · ext i; rw [Fin.fin_one_eq_zero i]; exact abs_eq_zero.mp (h.symm.trans hx)
      · linarith [abs_nonneg (x 0 - 3), h.symm.trans hx]
    · simp only [g, hx, PiLp.zero_apply, abs_zero, zero_sub, abs_neg]; norm_num
  have hg_lb : IsLevelBounded g := by
    rw [isLevelBounded_iff_forall_exists_pos]
    intro M
    refine ⟨max M 0 + 3, by positivity, fun x hx ↦ ?_⟩
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
      rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq (abs_nonneg _)]
    have hx_abs : max M 0 + 3 < |x 0| := hnorm ▸ hx
    have h1 : M < |x 0| := lt_of_le_of_lt (by linarith [le_max_left M 0]) hx_abs
    have h2 : M < |x 0 - 3| + 1 := by
      have := abs_sub_abs_le_abs_sub (x 0) 3
      linarith [le_max_left M 0, show |(3 : ℝ)| = 3 by norm_num]
    exact lt_min h1 h2
  have hg_inf : (⨅ x : EuclideanSpace ℝ (Fin 1), (g x : EReal)) = 0 := le_antisymm
    ((iInf_le (fun x ↦ (g x : EReal)) 0).trans_eq (by simp [hg_pd.map_zero]))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (hg_pd.nonneg x))
  refine ⟨hf_cont, hf_pd, isLevelBounded_norm_sq, hg_cont, hg_pd, hg_lb, hg_inf,
    fun hlsc ↦ ?_⟩
  let x3 : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • EuclideanSpace.single 0 1
  have hx3_coord : x3 0 = 3 := by simp [x3]
  have hx3_norm : ‖x3‖ = 3 := by
    rw [show x3 = (3 : ℝ) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl, norm_smul, PiLp.norm_single]
    norm_num
  have h1_big : (1 : EReal) < supFg f g 1 :=
    (EReal.coe_lt_coe_iff.mpr (by norm_num [f, hx3_norm])).trans_le
      (le_supFg (f := f) (g := g) (s := 1) (x := x3) (by simp [g, hx3_coord]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlsc (1 : EReal) h1_big)
  let s : ℝ := max 0 (1 - δ / 2)
  have hs_lt : s < 1 := max_lt zero_lt_one (sub_lt_self 1 (half_pos hδ))
  have hs_ball : s ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
  have hs_gt : (1 : EReal) < supFg f g s := hball hs_ball
  have hs_le : supFg f g s ≤ (1 : EReal) := supFg_le_iff.mpr fun y hy ↦ by
    have hlt1 : min |y 0| (|y 0 - 3| + 1) < 1 := lt_of_le_of_lt hy hs_lt
    have habs : |y 0| < 1 := by
      rcases min_cases |y 0| (|y 0 - 3| + 1) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq ▸ hlt1
      · linarith [abs_nonneg (y 0 - 3)]
    have hnorm : ‖y‖ ^ 2 = |y 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    exact EReal.coe_le_coe_iff.mpr (by
      change ‖y‖ ^ 2 ≤ 1; rw [hnorm]; nlinarith [abs_nonneg (y 0)])
  exact (not_le_of_gt hs_gt) hs_le

end Witnesses

end PaperLib.VariationalAnalysis
