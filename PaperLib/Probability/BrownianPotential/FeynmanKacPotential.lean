module

public import PaperLib.Probability.BrownianPotential.GreenPotentialRegularity

/-!
# Stopped Feynman–Kac Multiplicative Functionals, Semigroups, and Gauge Bounds

This module constructs the stopped Brownian Feynman–Kac multiplicative functional $e_q(t)$, the
killed Feynman–Kac semigroup $T_t^q$, its potential operator $V^q$, and the boundary Feynman–Kac
gauge operator $H_D^q$ on open subsets $D \subseteq \mathbb{R}^d$. For nonpositive Green-tight
potentials $q \le 0$ on bounded open sets in transient dimensions $d \ge 3$, we establish joint
measurability, Tonelli/Fubini semigroup-time representation, Green-potential domination,
mean-exit-time upper bounds, Jensen's gauge lower bound $\mathrm{e}^{-c_d \|U\|_D} \le
\mathbb{E}^x[e_{-U}(\tau_D)]$, two-sided boundary sandwich bounds, and exponential Lipschitz
contraction estimates, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianStoppedFeynmanKacExp`,
  `ProbabilityTheory.brownianFeynmanKacSemigroup`,
  `ProbabilityTheory.brownianFeynmanKacPotential`,
  `ProbabilityTheory.brownianFeynmanKacBoundaryOp`: stopped Feynman–Kac functional $e_q(t)$,
  killed semigroup $T_t^q$, potential operator $V^q$, and boundary Feynman–Kac operator $H_D^q$.
* `ProbabilityTheory.brownianFeynmanKacPotential_eq_integral_semigroup_of_three_le`,
  `ProbabilityTheory.brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded`,
  `ProbabilityTheory.brownianFeynmanKacPotential_one_le_exitTime`: Tonelli/Fubini semigroup-time
  representation, domination $|(V^q f)(x)| \le (G_D |f|)(x)$, and exit-time bound
  $(V^q 1)(x) \le \mathbb{E}^x[\tau_D] \le R^2 / d$.
* `ProbabilityTheory.exp_neg_le_brownianFeynmanKacBoundaryOp_one`,
  `ProbabilityTheory.brownianFeynmanKacBoundaryOp_sandwich`,
  `ProbabilityTheory.abs_sub_brownianFeynmanKacBoundaryOp_le`: Jensen gauge lower bound,
  two-sided slice bounds for $H_D^q \phi$, and exponential-difference contraction bound.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stopped Feynman–Kac Multiplicative Functional and Operators -/

section Definitions

/-- Stopped Brownian Feynman–Kac multiplicative functional
$e_q(t)(\omega) = \exp\bigl(\int_{\{0 < s : s < t \wedge \tau_D(\omega)\}} q(X_s(\omega))\,
\mathrm{d}s\bigr)$ on an open domain $D \subseteq \mathbb{R}^d$ for horizon $t \in [0, \infty]$. -/
noncomputable def brownianStoppedFeynmanKacExp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) (ω : StablePathSpace d) : ℝ :=
  Real.exp (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
    q (stablePathEval d 2 s ω))

/-- Definitional formula for `brownianStoppedFeynmanKacExp`. -/
lemma brownianStoppedFeynmanKacExp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) (ω : StablePathSpace d) :
    brownianStoppedFeynmanKacExp d D q t ω =
      Real.exp (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
        q (stablePathEval d 2 s ω)) := rfl

/-- Pointwise evaluation of `brownianStoppedFeynmanKacExp`. -/
@[simp, grind =]
lemma brownianStoppedFeynmanKacExp_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) (ω : StablePathSpace d) :
    brownianStoppedFeynmanKacExp d D q t ω =
      Real.exp (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
        q (stablePathEval d 2 s ω)) := rfl

/-- Strict positivity $0 < e_q(t)(\omega)$ of the stopped Feynman–Kac functional. -/
theorem brownianStoppedFeynmanKacExp_pos (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) (ω : StablePathSpace d) :
    0 < brownianStoppedFeynmanKacExp d D q t ω :=
  Real.exp_pos _

/-- Nonnegativity $0 \le e_q(t)(\omega)$ of the stopped Feynman–Kac functional. -/
theorem brownianStoppedFeynmanKacExp_nonneg (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) (ω : StablePathSpace d) :
    0 ≤ brownianStoppedFeynmanKacExp d D q t ω :=
  (Real.exp_pos _).le

/-- At time $t = 0$, $e_q(0)(\omega) = 1$. -/
theorem brownianStoppedFeynmanKacExp_zero_time (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (ω : StablePathSpace d) :
    brownianStoppedFeynmanKacExp d D q 0 ω = 1 := by
  have hemp : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min (0 : ℝ≥0∞) (stableExitTime d 2 D ω)} = ∅ := by
    ext s; simp
  rw [brownianStoppedFeynmanKacExp_def, hemp, setIntegral_empty, Real.exp_zero]

/-- For zero potential $q = 0$, $e_0(t)(\omega) = 1$. -/
theorem brownianStoppedFeynmanKacExp_zero_pot (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0∞) (ω : StablePathSpace d) :
    brownianStoppedFeynmanKacExp d D 0 t ω = 1 := by
  simp

/-- Evaluating `brownianStoppedFeynmanKacExp` at `stableExitTime d 2 D ω` coincides identically with
evaluating at horizon `⊤`. -/
theorem brownianStoppedFeynmanKacExp_exitTime_eq_top (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (ω : StablePathSpace d) :
    brownianStoppedFeynmanKacExp d D q (stableExitTime d 2 D ω) ω =
      brownianStoppedFeynmanKacExp d D q ⊤ ω := by
  simp

lemma set_ofReal_lt_eq_Ioo {r : ℝ≥0∞} (hr : r < ⊤) :
    {s : ℝ | 0 < s ∧ ENNReal.ofReal s < r} = Ioo 0 r.toReal := by
  ext s
  simp only [Set.mem_ofPred_eq, mem_Ioo]
  refine ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hlt⟩ ↦ ⟨hs, ?_⟩⟩
  · have h1 := ENNReal.toReal_strict_mono hr.ne hlt
    rwa [ENNReal.toReal_ofReal hs.le] at h1
  · rw [← ENNReal.ofReal_toReal hr.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs hlt)).mpr hlt

/-- When $\tau_D(\omega) < \infty$, $e_q(\tau_D)(\omega) = \exp\bigl(\int_0^{\tau_D(\omega)}
q(X_s(\omega))\,\mathrm{d}s\bigr)$. -/
theorem brownianStoppedFeynmanKacExp_top_of_lt_top {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (q : EuclideanSpace ℝ (Fin d) → ℝ) {ω : StablePathSpace d}
    (hlt : stableExitTime d 2 D ω < ⊤) :
    brownianStoppedFeynmanKacExp d D q ⊤ ω =
      Real.exp (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, q (stablePathEval d 2 s ω)) := by
  rw [brownianStoppedFeynmanKacExp_def, min_top_left, set_ofReal_lt_eq_Ioo hlt]

/-- When $0 \le r$ and $\mathrm{ofReal}\,r \le \tau_D(\omega)$, $e_q(\mathrm{ofReal}\,r)(\omega) =
\exp\bigl(\int_0^r q(X_s(\omega))\,\mathrm{d}s\bigr)$. -/
theorem brownianStoppedFeynmanKacExp_ofReal_of_le_exitTime {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {r : ℝ} (hr : 0 ≤ r) {ω : StablePathSpace d}
    (hle : ENNReal.ofReal r ≤ stableExitTime d 2 D ω) :
    brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal r) ω =
      Real.exp (∫ s in Ioo 0 r, q (stablePathEval d 2 s ω)) := by
  rw [brownianStoppedFeynmanKacExp_def, min_eq_left hle,
    set_ofReal_lt_eq_Ioo ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hr]

/-- Joint Borel measurability of $(r, \omega) \mapsto e_q(\mathrm{ofReal}\,r)(\omega)$ for Borel
measurable $q$. -/
theorem measurable_brownianStoppedFeynmanKacExp_uncurry_ofReal {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q) :
    Measurable (fun p : ℝ × StablePathSpace d ↦
      brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal p.1) p.2) := by
  let S : Set ((ℝ × StablePathSpace d) × ℝ) :=
    {z | 0 < z.2 ∧ ENNReal.ofReal z.2 < min (ENNReal.ofReal z.1.1) (stableExitTime d 2 D z.1.2)}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).min
          ((measurable_stableExitTime d 2 D).comp (measurable_snd.comp measurable_fst))))
  have hval_m : Measurable (fun z : (ℝ × StablePathSpace d) × ℝ ↦
      q (stablePathEval d 2 z.2 z.1.2)) :=
    hq.comp ((measurable_uncurry_stablePathEval d 2).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hind_eq : ∀ p : ℝ × StablePathSpace d,
      (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s <
          min (ENNReal.ofReal p.1) (stableExitTime d 2 D p.2)},
        q (stablePathEval d 2 s p.2)) =
      ∫ s, S.indicator (fun z ↦ q (stablePathEval d 2 z.2 z.1.2)) (p, s) := by
    rintro ⟨r, ω⟩
    have hm_set : MeasurableSet
        {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min (ENNReal.ofReal r) (stableExitTime d 2 D ω)} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [← integral_indicator hm_set]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    by_cases hs : 0 < s ∧ ENNReal.ofReal s < min (ENNReal.ofReal r) (stableExitTime d 2 D ω)
    · rw [Set.indicator_of_mem hs,
        Set.indicator_of_mem (show ((r, ω), s) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show ((r, ω), s) ∉ S from hs)]
  have hint_m : Measurable (fun p : ℝ × StablePathSpace d ↦
      ∫ s, S.indicator (fun z ↦ q (stablePathEval d 2 z.2 z.1.2)) (p, s)) :=
    ((hval_m.indicator hS_m).stronglyMeasurable.integral_prod_right').measurable
  have hfun_eq : (fun p : ℝ × StablePathSpace d ↦
      brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal p.1) p.2) =
    fun p ↦ Real.exp (∫ s, S.indicator (fun z ↦ q (stablePathEval d 2 z.2 z.1.2)) (p, s)) := by
    ext p; rw [brownianStoppedFeynmanKacExp_def, hind_eq p]
  rw [hfun_eq]
  exact Real.continuous_exp.measurable.comp hint_m

/-- Borel measurability of $\omega \mapsto e_q(t)(\omega)$ for any $t \in [0, \infty]$ and Borel
measurable $q$. -/
theorem measurable_brownianStoppedFeynmanKacExp {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q)
    (t : ℝ≥0∞) :
    Measurable (brownianStoppedFeynmanKacExp d D q t) := by
  let S : Set (StablePathSpace d × ℝ) :=
    {z | 0 < z.2 ∧ ENNReal.ofReal z.2 < min t (stableExitTime d 2 D z.1)}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (measurable_const.min ((measurable_stableExitTime d 2 D).comp measurable_fst)))
  have hval_m : Measurable (fun z : StablePathSpace d × ℝ ↦ q (stablePathEval d 2 z.2 z.1)) :=
    hq.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)
  have hind_eq : ∀ ω : StablePathSpace d,
      (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
        q (stablePathEval d 2 s ω)) =
      ∫ s, S.indicator (fun z ↦ q (stablePathEval d 2 z.2 z.1)) (ω, s) := by
    intro ω
    have hm_set : MeasurableSet
        {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [← integral_indicator hm_set]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    by_cases hs : 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (ω, s) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (ω, s) ∉ S from hs)]
  have hfun_eq : brownianStoppedFeynmanKacExp d D q t =
      fun ω ↦ Real.exp (∫ s, S.indicator (fun z ↦ q (stablePathEval d 2 z.2 z.1)) (ω, s)) := by
    ext ω; rw [brownianStoppedFeynmanKacExp_def, hind_eq ω]
  rw [hfun_eq]
  exact Real.continuous_exp.measurable.comp
    ((hval_m.indicator hS_m).stronglyMeasurable.integral_prod_right').measurable

/-- Killed Brownian Feynman–Kac semigroup $(T_t^q f)(x) = \mathbb{E}^x[\mathbf{1}_{\{t < \tau_D\}}
e_q(t) f(X_t)]$ for $t \ge 0$ (totalized to $0$ for $t < 0$). -/
noncomputable def brownianFeynmanKacSemigroup (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ t then
    ∫ ω in {ω | ENNReal.ofReal t < stableExitTime d 2 D ω},
      brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
        f (stablePathEval d 2 t ω) ∂(stablePathMeasure d 2 x)
  else 0

/-- Definitional formula for `brownianFeynmanKacSemigroup`. -/
lemma brownianFeynmanKacSemigroup_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacSemigroup d D q f t x =
      if 0 ≤ t then
        ∫ ω in {ω | ENNReal.ofReal t < stableExitTime d 2 D ω},
          brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
            f (stablePathEval d 2 t ω) ∂(stablePathMeasure d 2 x)
      else 0 := rfl

/-- Evaluation of `brownianFeynmanKacSemigroup` for $t \ge 0$. -/
lemma brownianFeynmanKacSemigroup_of_nonneg {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacSemigroup d D q f t x =
      ∫ ω in {ω | ENNReal.ofReal t < stableExitTime d 2 D ω},
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
          f (stablePathEval d 2 t ω) ∂(stablePathMeasure d 2 x) := by
  rw [brownianFeynmanKacSemigroup_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `brownianFeynmanKacSemigroup` for $t < 0$. -/
lemma brownianFeynmanKacSemigroup_of_neg {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : t < 0) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacSemigroup d D q f t x = 0 := by
  rw [brownianFeynmanKacSemigroup_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- Killed Brownian Feynman–Kac potential operator
$(V^q f)(x) = \mathbb{E}^x\bigl[\int_{\{0 < t : t < \tau_D\}} e_q(t) f(X_t)\,\mathrm{d}t\bigr]$. -/
noncomputable def brownianFeynmanKacPotential (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
    brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
      f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x)

/-- Definitional formula for `brownianFeynmanKacPotential`. -/
lemma brownianFeynmanKacPotential_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacPotential d D q f x =
      ∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
          f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x) := rfl

/-- Pointwise evaluation of `brownianFeynmanKacPotential`. -/
@[simp, grind =]
lemma brownianFeynmanKacPotential_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacPotential d D q f x =
      ∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
          f (stablePathEval d 2 t ω)) ∂(stablePathMeasure d 2 x) := rfl

/-- When $q = 0$ on a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$) and
$y \mapsto G_D(x, y) f(y)$ is integrable on $D$, `brownianFeynmanKacPotential d D 0 f x` reduces to
`brownianGreenPotential d D f x`. -/
theorem brownianFeynmanKacPotential_zero_pot_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * f y) D volume) :
    brownianFeynmanKacPotential d D 0 f x = brownianGreenPotential d D f x := by
  rw [brownianFeynmanKacPotential_def]
  simp only [brownianStoppedFeynmanKacExp_zero_pot, one_mul]
  rw [← (integral_occupation_eq_brownianGreenPotential hd hD hbdd x hf hint).2.2]
  refine integral_congr_ae ?_
  filter_upwards [stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x] with ω hlt
  rw [set_ofReal_lt_eq_Ioo hlt]

/-- Boundary Brownian Feynman–Kac operator
$(H_D^q \phi)(x) = \mathbb{E}^x[\mathbf{1}_{\{\tau_D < \infty\}} e_q(\tau_D) \phi(X_{\tau_D})]$. -/
noncomputable def brownianFeynmanKacBoundaryOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω in {ω | stableExitTime d 2 D ω < ⊤},
    brownianStoppedFeynmanKacExp d D q ⊤ ω *
      ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) ∂(stablePathMeasure d 2 x)

/-- Definitional formula for `brownianFeynmanKacBoundaryOp`. -/
lemma brownianFeynmanKacBoundaryOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacBoundaryOp d D q ϕ x =
      ∫ ω in {ω | stableExitTime d 2 D ω < ⊤},
        brownianStoppedFeynmanKacExp d D q ⊤ ω *
          ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)
        ∂(stablePathMeasure d 2 x) := rfl

/-- Pointwise evaluation of `brownianFeynmanKacBoundaryOp`. -/
@[simp, grind =]
lemma brownianFeynmanKacBoundaryOp_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacBoundaryOp d D q ϕ x =
      ∫ ω in {ω | stableExitTime d 2 D ω < ⊤},
        brownianStoppedFeynmanKacExp d D q ⊤ ω *
          ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)
        ∂(stablePathMeasure d 2 x) := rfl

/-- On any bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), $\tau_D < \infty$ holds
$\mathbb{P}^x$-almost surely, so `brownianFeynmanKacBoundaryOp` equals the unrestricted expectation
$\mathbb{E}^x[e_q(\tau_D) \phi(X_{\tau_D})]$. -/
theorem brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (q ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacBoundaryOp d D q ϕ x =
      ∫ ω, brownianStoppedFeynmanKacExp d D q ⊤ ω *
        ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) ∂(stablePathMeasure d 2 x) := by
  rw [brownianFeynmanKacBoundaryOp_def,
    Measure.restrict_eq_self_of_ae_mem (stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x)]

/-- For zero potential $q = 0$ and Borel measurable $\phi$, `brownianFeynmanKacBoundaryOp d D 0 ϕ`
reduces to `brownianHarmonicOp d D ϕ`. -/
theorem brownianFeynmanKacBoundaryOp_zero_pot {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : Measurable ϕ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacBoundaryOp d D 0 ϕ x = brownianHarmonicOp d D ϕ x := by
  simp only [brownianFeynmanKacBoundaryOp_def, brownianStoppedFeynmanKacExp_zero_pot, one_mul,
    brownianHarmonicOp_eq_setIntegral D hϕ x]

end Definitions

/-! ### 2. Pathwise Localization, Semigroup Fubini, Exit-Time Bound, and Jensen Inequality -/

section BasicBounds

lemma stablePathEval_mem_of_lt_trueExitTime {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 ≤ s) {ω : StablePathSpace d}
    (hlt : ENNReal.ofReal s < trueExitTime d 2 D ω) :
    stablePathEval d 2 s ω ∈ D := by
  by_contra hnot
  have hle : trueExitTime d 2 D ω ≤ ENNReal.ofReal s := sInf_le ⟨s, hs, rfl, hnot⟩
  exact (hle.trans_lt hlt).false

/-- Along any path where `stableExitTime = trueExitTime`, restricting $q$ by `D.indicator` leaves
`brownianStoppedFeynmanKacExp` unchanged at every horizon $t$. -/
lemma brownianStoppedFeynmanKacExp_indicator_eq_of_eq_trueExitTime {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0∞) {ω : StablePathSpace d} (htr : stableExitTime d 2 D ω = trueExitTime d 2 D ω) :
    brownianStoppedFeynmanKacExp d D (D.indicator q) t ω =
      brownianStoppedFeynmanKacExp d D q t ω := by
  rw [brownianStoppedFeynmanKacExp_def, brownianStoppedFeynmanKacExp_def]
  congr 1
  refine setIntegral_congr_fun
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) fun s hs ↦ ?_
  have hlt : ENNReal.ofReal s < trueExitTime d 2 D ω :=
    htr ▸ lt_of_lt_of_le hs.2 (min_le_right t _)
  exact Set.indicator_of_mem (stablePathEval_mem_of_lt_trueExitTime hs.1.le hlt) _

/-- Congruence of `brownianFeynmanKacPotential` on open $D$ under replacing $f_1$ by $f_2$ agreeing
on $D$. -/
theorem brownianFeynmanKacPotential_congr_right {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : EqOn f₁ f₂ D) (x : EuclideanSpace ℝ (Fin d)) :
    brownianFeynmanKacPotential d D q f₁ x = brownianFeynmanKacPotential d D q f₂ x := by
  rw [brownianFeynmanKacPotential_def, brownianFeynmanKacPotential_def]
  refine integral_congr_ae ?_
  filter_upwards [stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x] with ω htr
  refine setIntegral_congr_fun
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) fun t ht ↦ ?_
  rw [hf (stablePathEval_mem_of_lt_trueExitTime ht.1.le (htr ▸ ht.2))]

/-- When $q \le 0$ on $D$, $e_q(t)(\omega) \le 1$ holds for every $t \in [0, \infty]$ along any
path where `stableExitTime = trueExitTime`. -/
lemma brownianStoppedFeynmanKacExp_le_one_of_eq_trueExitTime {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_le : ∀ y ∈ D, q y ≤ 0) (t : ℝ≥0∞) {ω : StablePathSpace d}
    (htr : stableExitTime d 2 D ω = trueExitTime d 2 D ω) :
    brownianStoppedFeynmanKacExp d D q t ω ≤ 1 := by
  rw [brownianStoppedFeynmanKacExp_def, Real.exp_le_one_iff]
  have hneg : (∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
        -q (stablePathEval d 2 s ω)) =
      -∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
        q (stablePathEval d 2 s ω) := integral_neg _
  have hnn : 0 ≤ ∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min t (stableExitTime d 2 D ω)},
      -q (stablePathEval d 2 s ω) := by
    refine setIntegral_nonneg
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) fun s hs ↦ ?_
    exact neg_nonneg.mpr (hq_le _ (stablePathEval_mem_of_lt_trueExitTime hs.1.le
      (htr ▸ lt_of_lt_of_le hs.2 (min_le_right t _))))
  linarith

/-- Almost-sure upper bound $e_q(t) \le 1$ on an open set $D$ when $q \le 0$ on $D$. -/
theorem brownianStoppedFeynmanKacExp_ae_le_one {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_le : ∀ y ∈ D, q y ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d 2 x), ∀ t : ℝ≥0∞, brownianStoppedFeynmanKacExp d D q t ω ≤ 1 :=
  (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x).mono fun _ htr t ↦
    brownianStoppedFeynmanKacExp_le_one_of_eq_trueExitTime hq_le t htr

/-- Frontier and interior congruence for `brownianFeynmanKacBoundaryOp` at $x \in D$: replacing $q$
by `D.indicator q` and $\phi$ by `(frontier D).indicator ϕ` leaves $(H_D^q \phi)(x)$ unchanged. -/
theorem brownianFeynmanKacBoundaryOp_congr_indicator {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (q ϕ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    brownianFeynmanKacBoundaryOp d D (D.indicator q) ((frontier D).indicator ϕ) x =
      brownianFeynmanKacBoundaryOp d D q ϕ x := by
  rw [brownianFeynmanKacBoundaryOp_def, brownianFeynmanKacBoundaryOp_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x),
    ae_restrict_of_ae (stableExitTime_ae_eval_mem_frontier hD hx),
    ae_restrict_mem (measurableSet_lt (measurable_stableExitTime d 2 D) measurable_const)] with
    ω htr hfr hlt
  rw [brownianStoppedFeynmanKacExp_indicator_eq_of_eq_trueExitTime q ⊤ htr,
    Set.indicator_of_mem (hfr hlt)]

/-- Borel measurability of `brownianFeynmanKacBoundaryOp d D q ϕ` when $q \le 0$ everywhere and
$\phi$ is globally bounded and Borel measurable. -/
theorem measurable_brownianFeynmanKacBoundaryOp_of_nonpos_bdd {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d)))
    {q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q) (hq_le : ∀ z, q z ≤ 0)
    (hϕ_m : Measurable ϕ) {M : ℝ} (hϕ_bdd : ∀ z, |ϕ z| ≤ M) :
    Measurable (brownianFeynmanKacBoundaryOp d D q ϕ) := by
  let F : StablePathSpace d → ℝ := {ω | stableExitTime d 2 D ω < ⊤}.indicator fun ω ↦
    brownianStoppedFeynmanKacExp d D q ⊤ ω *
      ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)
  have hF_m : Measurable F :=
    ((measurable_brownianStoppedFeynmanKacExp D hq_m ⊤).mul
      (hϕ_m.comp (measurable_stablePathEval_stableExitTime d 2 D))).indicator
      (measurableSet_lt (measurable_stableExitTime d 2 D) measurable_const)
  have hF_bdd : ∀ ω, ‖F ω‖ ≤ max M 0 := fun ω ↦ by
    by_cases hlt : stableExitTime d 2 D ω < ⊤
    · simp only [F, Set.indicator_of_mem (show ω ∈ {ω' | stableExitTime d 2 D ω' < ⊤} from hlt),
        Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D q ⊤ ω)]
      have hexp_le : brownianStoppedFeynmanKacExp d D q ⊤ ω ≤ 1 := by
        rw [brownianStoppedFeynmanKacExp_def, Real.exp_le_one_iff]
        have hneg := integral_neg (μ := volume.restrict
          {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min ⊤ (stableExitTime d 2 D ω)})
          (fun s ↦ q (stablePathEval d 2 s ω))
        have hnn : 0 ≤ ∫ s in {s : ℝ | 0 < s ∧ ENNReal.ofReal s < min ⊤ (stableExitTime d 2 D ω)},
            -q (stablePathEval d 2 s ω) :=
          integral_nonneg fun s ↦ neg_nonneg.mpr (hq_le _)
        linarith
      exact (mul_le_mul_of_nonneg_left ((hϕ_bdd _).trans (le_max_left M 0))
        (brownianStoppedFeynmanKacExp_nonneg d D q ⊤ ω)).trans
        (mul_le_of_le_one_left (le_max_right M 0) hexp_le)
    · simp [F, hlt]
  have heq : brownianFeynmanKacBoundaryOp d D q ϕ =
      fun x ↦ ∫ ω, F ω ∂(stablePathMeasure d 2 x) := by
    ext x
    rw [brownianFeynmanKacBoundaryOp_def,
      ← integral_indicator (measurableSet_lt (measurable_stableExitTime d 2 D) measurable_const)]
  rw [heq]
  exact measurable_integral_stablePathMeasure hF_m hF_bdd

/-- Uniform $L^\infty$ bound $|(H_D^q \phi)(x)| \le M$ for $x \in D$ when $q \le 0$ on $D$ and
$|\phi| \le M$ on $\partial D$ ($M \ge 0$). -/
theorem abs_brownianFeynmanKacBoundaryOp_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hq_le : ∀ y ∈ D, q y ≤ 0)
    {M : ℝ} (hM_nn : 0 ≤ M) (hϕ_bdd : ∀ z ∈ frontier D, |ϕ z| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    |brownianFeynmanKacBoundaryOp d D q ϕ x| ≤ M := by
  let μr := (stablePathMeasure d 2 x).restrict {ω | stableExitTime d 2 D ω < ⊤}
  by_cases hint : Integrable (fun ω ↦ brownianStoppedFeynmanKacExp d D q ⊤ ω *
      ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)) μr
  · rw [brownianFeynmanKacBoundaryOp_def, ← Real.norm_eq_abs]
    have hae : ∀ᵐ ω ∂μr,
        ‖brownianStoppedFeynmanKacExp d D q ⊤ ω *
            ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)‖ ≤ M := by
      filter_upwards [ae_restrict_of_ae (brownianStoppedFeynmanKacExp_ae_le_one hD hq_le x),
        ae_restrict_of_ae (stableExitTime_ae_eval_mem_frontier hD hx),
        ae_restrict_mem (measurableSet_lt (measurable_stableExitTime d 2 D) measurable_const)] with
        ω hle hfr hlt
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D q ⊤ ω)]
      exact (mul_le_mul_of_nonneg_left (hϕ_bdd _ (hfr hlt))
        (brownianStoppedFeynmanKacExp_nonneg d D q ⊤ ω)).trans
        (mul_le_of_le_one_left hM_nn (hle ⊤))
    have hμr_le : μr.real univ ≤ 1 := by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    calc ‖∫ ω, brownianStoppedFeynmanKacExp d D q ⊤ ω *
            ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) ∂μr‖
        ≤ ∫ _ω, M ∂μr := norm_integral_le_of_norm_le (integrable_const M) hae
      _ = μr.real univ * M := by rw [integral_const, smul_eq_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hμr_le hM_nn
      _ = M := one_mul M
  · rw [brownianFeynmanKacBoundaryOp_def, integral_undef hint, abs_zero]
    exact hM_nn

private lemma feynmanKacPotential_semigroup_core {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)}
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf_m : Measurable f)
    (hG_lint : (∫⁻ ω, (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        ENNReal.ofReal |f (stablePathEval d 2 t ω)|) ∂(stablePathMeasure d 2 x)) < ⊤)
    (hG_eq : (∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        |f (stablePathEval d 2 t ω)|) ∂(stablePathMeasure d 2 x)) =
      brownianGreenPotential d D (fun y ↦ |f y|) x) :
    Integrable
        (fun ω ↦ ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
            f (stablePathEval d 2 t ω))
        (stablePathMeasure d 2 x) ∧
      brownianFeynmanKacPotential d D q f x =
        (∫ t in Ioi (0 : ℝ), brownianFeynmanKacSemigroup d D q f t x) ∧
      |brownianFeynmanKacPotential d D q f x| ≤
        brownianGreenPotential d D (fun y ↦ |f y|) x := by
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  let μT : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : StablePathSpace d × ℝ → ℝ := fun p ↦
    {ω' | ENNReal.ofReal p.2 < τ ω'}.indicator
      (fun ω' ↦ brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal p.2) ω' *
        f (stablePathEval d 2 p.2 ω')) p.1
  let Ψ : StablePathSpace d × ℝ → ℝ := fun p ↦
    {ω' | ENNReal.ofReal p.2 < τ ω'}.indicator
      (fun ω' ↦ |f (stablePathEval d 2 p.2 ω')|) p.1
  have hΦ_m : Measurable Φ := by
    have hval : Measurable (fun p : StablePathSpace d × ℝ ↦
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal p.2) p.1 *
          f (stablePathEval d 2 p.2 p.1)) :=
      ((measurable_brownianStoppedFeynmanKacExp_uncurry_ofReal D hq_m).comp measurable_swap).mul
        (hf_m.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap))
    have heq : Φ = {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1}.indicator
        (fun p ↦ brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal p.2) p.1 *
          f (stablePathEval d 2 p.2 p.1)) := by
      ext ⟨ω, t⟩; by_cases h : ENNReal.ofReal t < τ ω <;> simp [Φ, h]
    rw [heq]
    exact hval.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst))
  have hΨ_m : Measurable Ψ := by
    have hval : Measurable (fun p : StablePathSpace d × ℝ ↦ |f (stablePathEval d 2 p.2 p.1)|) :=
      (continuous_abs.measurable.comp hf_m).comp
        ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)
    have heq : Ψ = {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1}.indicator
        (fun p ↦ |f (stablePathEval d 2 p.2 p.1)|) := by
      ext ⟨ω, t⟩; by_cases h : ENNReal.ofReal t < τ ω <;> simp [Ψ, h]
    rw [heq]
    exact hval.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst))
  have hΨ_int : Integrable Ψ (μ.prod μT) := by
    refine ⟨hΨ_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΨ_m.eNorm.aemeasurable]
    have hω_norm : ∀ ω, (∫⁻ t, ‖Ψ (ω, t)‖ₑ ∂μT) =
        ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω},
          ENNReal.ofReal |f (stablePathEval d 2 t ω)| := by
      intro ω
      have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
          {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
        ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [hset, ← Measure.restrict_restrict
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
        ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      by_cases h : ENNReal.ofReal t < τ ω
      · simp [Ψ, h, Real.eNorm_eq_ofReal (abs_nonneg _)]
      · simp [Ψ, h]
    simp_rw [hω_norm]
    exact hG_lint
  have hae_dom : ∀ᵐ p ∂(μ.prod μT), ‖Φ p‖ ≤ Ψ p := by
    have hae_fst : ∀ᵐ p ∂(μ.prod μT), ∀ t, brownianStoppedFeynmanKacExp d D q t p.1 ≤ 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μT)).ae
        (brownianStoppedFeynmanKacExp_ae_le_one hD hq_le x)
    filter_upwards [hae_fst] with ⟨ω, t⟩ hle
    by_cases h : ENNReal.ofReal t < τ ω
    · simp only [Φ, Ψ, Set.indicator_of_mem (show ω ∈ {ω' | ENNReal.ofReal t < τ ω'} from h),
        Real.norm_eq_abs, abs_mul,
        abs_of_pos (brownianStoppedFeynmanKacExp_pos d D q _ ω)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hle _)
    · simp [Φ, Ψ, h]
  have hΦ_int : Integrable Φ (μ.prod μT) := hΨ_int.mono' hΦ_m.aestronglyMeasurable hae_dom
  have hω_slice : ∀ ω, (∫ t, Φ (ω, t) ∂μT) =
      ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω},
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
          f (stablePathEval d 2 t ω) := by
    intro ω
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
        {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
      ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      ← integral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [Φ]
    by_cases h : ENNReal.ofReal t < τ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | ENNReal.ofReal t < τ ω'} from h),
        Set.indicator_of_mem (show t ∈ {t' | ENNReal.ofReal t' < τ ω} from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ENNReal.ofReal t < τ ω'} from h),
        Set.indicator_of_notMem (show t ∉ {t' | ENNReal.ofReal t' < τ ω} from h)]
  have hΨ_slice : ∀ ω, (∫ t, Ψ (ω, t) ∂μT) =
      ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω}, |f (stablePathEval d 2 t ω)| := by
    intro ω
    have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < τ ω} =
        {t : ℝ | ENNReal.ofReal t < τ ω} ∩ Ioi 0 := by
      ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      ← integral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [Ψ]
    by_cases h : ENNReal.ofReal t < τ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | ENNReal.ofReal t < τ ω'} from h),
        Set.indicator_of_mem (show t ∈ {t' | ENNReal.ofReal t' < τ ω} from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | ENNReal.ofReal t < τ ω'} from h),
        Set.indicator_of_notMem (show t ∉ {t' | ENNReal.ofReal t' < τ ω} from h)]
  refine ⟨by simpa only [hω_slice] using hΦ_int.integral_prod_left, ?_, ?_⟩
  · have hV_eq : brownianFeynmanKacPotential d D q f x = ∫ ω, (∫ t, Φ (ω, t) ∂μT) ∂μ := by
      rw [brownianFeynmanKacPotential_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (hω_slice ω).symm)
    rw [hV_eq, integral_integral_swap hΦ_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [brownianFeynmanKacSemigroup_of_nonneg D q f (le_of_lt ht) x,
      ← integral_indicator (measurableSet_lt measurable_const hτ_m)]
  · have hV_eq : brownianFeynmanKacPotential d D q f x = ∫ p, Φ p ∂(μ.prod μT) := by
      rw [integral_prod _ hΦ_int, brownianFeynmanKacPotential_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (hω_slice ω).symm)
    have hG_prod : brownianGreenPotential d D (fun y ↦ |f y|) x = ∫ p, Ψ p ∂(μ.prod μT) := by
      rw [integral_prod _ hΨ_int, ← hG_eq]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (hΨ_slice ω).symm)
    rw [hV_eq, hG_prod]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae hΦ_int.abs hΨ_int
        (hae_dom.mono fun p hp ↦ by rwa [Real.norm_eq_abs] at hp))

/-- Semigroup-time representation and Green-potential domination of `brownianFeynmanKacPotential`
on open subsets $D \subseteq \mathbb{R}^d$ in transient dimensions $d \ge 3$ when $q \le 0$ on $D$.
-/
theorem brownianFeynmanKacPotential_eq_integral_semigroup_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)}
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf_m : Measurable f)
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |f y|) D volume) :
    brownianFeynmanKacPotential d D q f x =
        (∫ t in Ioi (0 : ℝ), brownianFeynmanKacSemigroup d D q f t x) ∧
      |brownianFeynmanKacPotential d D q f x| ≤
        brownianGreenPotential d D (fun y ↦ |f y|) x := by
  obtain ⟨hae_int, hint_outer, heq⟩ :=
    integral_occupation_eq_brownianGreenPotential_unbounded hd hD x
      (f := fun y ↦ |f y|) (continuous_abs.measurable.comp hf_m) hint
  refine (feynmanKacPotential_semigroup_core hD hq_m hq_le hf_m ?_ heq).2
  have hae_lint : (fun ω ↦ ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        ENNReal.ofReal |f (stablePathEval d 2 t ω)|) =ᵐ[stablePathMeasure d 2 x]
      fun ω ↦ ENNReal.ofReal
        (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          |f (stablePathEval d 2 t ω)|) := by
    filter_upwards [hae_int] with ω hω
    exact (ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  rw [lintegral_congr_ae hae_lint,
    ← ofReal_integral_eq_lintegral_ofReal hint_outer
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Semigroup-time representation and Green-potential domination of `brownianFeynmanKacPotential`
on bounded open subsets $D \subseteq \mathbb{R}^d$ ($d \ge 1$) when $q \le 0$ on $D$. -/
theorem brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)}
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf_m : Measurable f)
    (hint : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |f y|) D volume) :
    Integrable
        (fun ω ↦ ∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
          brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
            f (stablePathEval d 2 t ω))
        (stablePathMeasure d 2 x) ∧
      brownianFeynmanKacPotential d D q f x =
        (∫ t in Ioi (0 : ℝ), brownianFeynmanKacSemigroup d D q f t x) ∧
      |brownianFeynmanKacPotential d D q f x| ≤
        brownianGreenPotential d D (fun y ↦ |f y|) x := by
  obtain ⟨hae_int, hint_outer, heq⟩ :=
    integral_occupation_eq_brownianGreenPotential hd hD hbdd x
      (f := fun y ↦ |f y|) (continuous_abs.measurable.comp hf_m) hint
  have hfin_ae := stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x
  have heq' : (∫ ω, (∫ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        |f (stablePathEval d 2 t ω)|) ∂(stablePathMeasure d 2 x)) =
      brownianGreenPotential d D (fun y ↦ |f y|) x := by
    rw [← heq]
    refine integral_congr_ae ?_
    filter_upwards [hfin_ae] with ω hlt
    rw [set_ofReal_lt_eq_Ioo hlt]
  refine feynmanKacPotential_semigroup_core hD hq_m hq_le hf_m ?_ heq'
  have hae_lint : (fun ω ↦ ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < stableExitTime d 2 D ω},
        ENNReal.ofReal |f (stablePathEval d 2 t ω)|) =ᵐ[stablePathMeasure d 2 x]
      fun ω ↦ ENNReal.ofReal
        (∫ t in Ioo 0 (stableExitTime d 2 D ω).toReal,
          |f (stablePathEval d 2 t ω)|) := by
    filter_upwards [hae_int, hfin_ae] with ω hω hlt
    rw [set_ofReal_lt_eq_Ioo hlt]
    exact (ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  rw [lintegral_congr_ae hae_lint,
    ← ofReal_integral_eq_lintegral_ofReal hint_outer
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Exit-time bound for $(V^q 1)(x)$ when $q \le 0$ on $D \subseteq B(0, R)$ ($d \ge 1$, $R > 0$):
$0 \le (V^q 1)(x) \le \mathbb{E}^x[\tau_D] \le R^2 / d$. -/
theorem brownianFeynmanKacPotential_one_le_exitTime {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ ball 0 R) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q)
    (hq_le : ∀ y ∈ D, q y ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ brownianFeynmanKacPotential d D q 1 x ∧
      brownianFeynmanKacPotential d D q 1 x ≤
        ∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x) ∧
      (∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x)) ≤ R ^ 2 / (d : ℝ) := by
  have hbdd : IsBounded D := isBounded_ball.subset hsub
  let oneF : EuclideanSpace ℝ (Fin d) → ℝ := 1
  have hint1 : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |oneF y|) D volume := by
    simpa only [oneF, Pi.one_apply, abs_one, mul_one] using
      integrableOn_brownianGreenFunction_of_isBounded hd hD hbdd x
  have hdom := (brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded hd hD hbdd
    hq_m hq_le (f := oneF) measurable_const hint1).2.2
  have hfun1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ |oneF y|) = 1 := by
    ext; simp [oneF]
  have hG1 : brownianGreenPotential d D (fun y ↦ |oneF y|) x =
      ∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x) := by
    rw [hfun1, brownianGreenPotential_one_eq_integral_exitTime hd hD hbdd x]
  have hnn : 0 ≤ brownianFeynmanKacPotential d D q 1 x := by
    rw [brownianFeynmanKacPotential_def]
    refine integral_nonneg fun ω ↦ integral_nonneg fun t ↦ ?_
    exact mul_nonneg (brownianStoppedFeynmanKacExp_nonneg d D q _ ω) zero_le_one
  exact ⟨hnn, (le_abs_self _).trans (hdom.trans_eq hG1),
    integral_stableExitTime_le_sq_div_dim hd hR hD hsub x⟩

/-- **Jensen lower bound for the stopped Feynman–Kac gauge**: on a bounded open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), for any nonnegative Green-tight weight $U$ on $D$ and any
$x \in \mathbb{R}^d$, $\mathrm{e}^{-c_d \|U\|_D} \le \mathbb{E}^x[e_{-U}(\tau_D)] \le 1$. -/
theorem exp_neg_le_brownianFeynmanKacBoundaryOp_one {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTight D U) (hU_nn : ∀ y ∈ D, 0 ≤ U y)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(brownianNewtonianConst d * greenTightNorm D U)) ≤
        brownianFeynmanKacBoundaryOp d D (-U) 1 x ∧
      brownianFeynmanKacBoundaryOp d D (-U) 1 x ≤ 1 := by
  let μ := stablePathMeasure d 2 x
  let β : ℝ := brownianNewtonianConst d * greenTightNorm D U
  obtain ⟨hint_GU, hGU_le, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hU x
  have hint_GU_abs : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |U y|) D volume := by
    refine IntegrableOn.congr_fun hint_GU.norm (fun y _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
  obtain ⟨_, hZ_int, hZ_eq⟩ := integral_occupation_eq_brownianGreenPotential (by omega)
    hD hbdd x (f := fun y ↦ |U y|) (continuous_abs.measurable.comp hU.1) hint_GU_abs
  let Z : StablePathSpace d → ℝ := fun ω ↦
    ∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, |U (stablePathEval d 2 s ω)|
  have hexp_int : Integrable (brownianStoppedFeynmanKacExp d D (-U) ⊤) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_brownianStoppedFeynmanKacExp D hU.1.neg ⊤).aestronglyMeasurable ?_
    filter_upwards [brownianStoppedFeynmanKacExp_ae_le_one hD
      (q := -U) (fun y hy ↦ neg_nonpos.mpr (hU_nn y hy)) x] with ω hle
    rw [Real.norm_of_nonneg (brownianStoppedFeynmanKacExp_nonneg d D (-U) ⊤ ω)]
    exact hle ⊤
  have hop_eq : brownianFeynmanKacBoundaryOp d D (-U) 1 x =
      ∫ ω, brownianStoppedFeynmanKacExp d D (-U) ⊤ ω ∂μ := by
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd (-U) 1 x]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_one _)
  have hle_one : brownianFeynmanKacBoundaryOp d D (-U) 1 x ≤ 1 := by
    rw [hop_eq]
    calc ∫ ω, brownianStoppedFeynmanKacExp d D (-U) ⊤ ω ∂μ
        ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono_ae hexp_int (integrable_const 1)
            ((brownianStoppedFeynmanKacExp_ae_le_one hD
              (q := -U) (fun y hy ↦ neg_nonpos.mpr (hU_nn y hy)) x).mono fun ω h ↦ h ⊤)
      _ = 1 := by simp [μ]
  refine ⟨?_, hle_one⟩
  have hae_jensen : ∀ᵐ ω ∂μ,
      Real.exp (-β) * (1 + β - Z ω) ≤ brownianStoppedFeynmanKacExp d D (-U) ⊤ ω := by
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x] with ω hlt htr
    rw [brownianStoppedFeynmanKacExp_top_of_lt_top (-U) hlt]
    have hU_eq : (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal,
          (-U) (stablePathEval d 2 s ω)) = -Z ω := by
      dsimp only [Z, Pi.neg_apply]
      rw [integral_neg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hlt_s : ENNReal.ofReal s < trueExitTime d 2 D ω := by
        rw [← htr, ← ENNReal.ofReal_toReal hlt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs.1 hs.2)).mpr hs.2
      exact (abs_of_nonneg (hU_nn _ (stablePathEval_mem_of_lt_trueExitTime hs.1.le hlt_s))).symm
    rw [hU_eq]
    have h1 := Real.add_one_le_exp (β - Z ω)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-β)).le
    rw [← Real.exp_add, show -β + (β - Z ω) = -Z ω by ring] at hmul
    exact hmul.trans_eq' (by ring)
  have hlin_int : Integrable (fun ω ↦ Real.exp (-β) * (1 + β - Z ω)) μ :=
    ((integrable_const (1 + β)).sub hZ_int).const_mul (Real.exp (-β))
  have hint_le := integral_mono_ae hlin_int hexp_int hae_jensen
  rw [integral_const_mul, integral_sub (integrable_const (1 + β)) hZ_int,
    integral_const, probReal_univ, one_smul, hZ_eq] at hint_le
  rw [hop_eq]
  have h1_le : 1 ≤ 1 + β - brownianGreenPotential d D (fun y ↦ |U y|) x := by
    dsimp only [β]; linarith [hGU_le]
  calc Real.exp (-β) = Real.exp (-β) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-β) * (1 + β - brownianGreenPotential d D (fun y ↦ |U y|) x) :=
        mul_le_mul_of_nonneg_left h1_le (Real.exp_pos _).le
    _ ≤ ∫ ω, brownianStoppedFeynmanKacExp d D (-U) ⊤ ω ∂μ := hint_le

/-- Two-sided slice bounds for `brownianFeynmanKacBoundaryOp`: on a bounded open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $U$ is nonnegative and Green-tight on $D$,
$-U \le q \le 0$ on $D$, and $0 \le \gamma_0 \le \phi \le M$ on $\partial D$, then for every
$x \in D$,
$\mathrm{e}^{-c_d \|U\|_D} \gamma_0 \le (H_D^{-U} \phi)(x) \le (H_D^q \phi)(x) \le
M (H_D^q 1)(x) \le M$. -/
theorem brownianFeynmanKacBoundaryOp_sandwich {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {U q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTight D U) (hU_nn : ∀ y ∈ D, 0 ≤ U y)
    (hq_m : Measurable q) (hUq : ∀ y ∈ D, -U y ≤ q y) (hq0 : ∀ y ∈ D, q y ≤ 0)
    (hϕ_m : Measurable ϕ) {γ₀ M : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hϕ_lo : ∀ z ∈ frontier D, γ₀ ≤ ϕ z) (hϕ_hi : ∀ z ∈ frontier D, ϕ z ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Real.exp (-(brownianNewtonianConst d * greenTightNorm D U)) * γ₀ ≤
        brownianFeynmanKacBoundaryOp d D (-U) ϕ x ∧
      brownianFeynmanKacBoundaryOp d D (-U) ϕ x ≤
        brownianFeynmanKacBoundaryOp d D q ϕ x ∧
      brownianFeynmanKacBoundaryOp d D q ϕ x ≤
        M * brownianFeynmanKacBoundaryOp d D q 1 x ∧
      M * brownianFeynmanKacBoundaryOp d D q 1 x ≤ M := by
  let μ := stablePathMeasure d 2 x
  have := brownianHarmonicMeasure_isProbabilityMeasure (by omega) hD hbdd x
  have hM_nn : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (ae_mem_frontier_brownianHarmonicMeasure hD hx).exists
    exact hγ₀.trans ((hϕ_lo z hz).trans (hϕ_hi z hz))
  have hq_gt : IsGreenTight D q :=
    (hU.mono_abs hD.measurableSet hq_m zero_le_one fun y hy ↦ by
      rw [one_mul, abs_of_nonneg (hU_nn y hy)]
      exact abs_le.mpr ⟨hUq y hy, (hq0 y hy).trans (hU_nn y hy)⟩).1
  obtain ⟨hint_GU, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hU x
  obtain ⟨hint_Gq, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hq_gt x
  have hint_negU : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * (-U) y) D volume := by
    have heq : (fun y ↦ brownianGreenFunction d D x y * (-U) y) =
        -(fun y ↦ brownianGreenFunction d D x y * U y) := by ext y; simp
    rw [heq]; exact hint_GU.neg
  obtain ⟨hae_U_int, _, _⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    hU.1.neg hint_negU
  obtain ⟨hae_q_int, _, _⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    hq_m hint_Gq
  have h_int_op : ∀ (w g : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable w → (∀ y ∈ D, w y ≤ 0) → Measurable g → (∀ z ∈ frontier D, |g z| ≤ max M 1) →
      Integrable (fun ω ↦ brownianStoppedFeynmanKacExp d D w ⊤ ω *
        g (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)) μ := by
    intro w g hw_m hw0 hg_m hg_b
    refine (integrable_const (max M 1)).mono'
      ((measurable_brownianStoppedFeynmanKacExp D hw_m ⊤).mul
        (hg_m.comp (measurable_stablePathEval_stableExitTime d 2 D))).aestronglyMeasurable ?_
    filter_upwards [brownianStoppedFeynmanKacExp_ae_le_one hD hw0 x,
      stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eval_mem_frontier hD hx] with ω hw_le hlt hfr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D w ⊤ ω)]
    exact (mul_le_mul_of_nonneg_left (hg_b _ (hfr hlt))
      (brownianStoppedFeynmanKacExp_nonneg d D w ⊤ ω)).trans
      (mul_le_of_le_one_left (by positivity) (hw_le ⊤))
  have hϕ_abs : ∀ z ∈ frontier D, |ϕ z| ≤ max M 1 := fun z hz ↦ by
    rw [abs_of_nonneg (hγ₀.trans (hϕ_lo z hz))]
    exact (hϕ_hi z hz).trans (le_max_left M 1)
  have h1_abs : ∀ z ∈ frontier D, |(1 : EuclideanSpace ℝ (Fin d) → ℝ) z| ≤ max M 1 :=
    fun _ _ ↦ by simp [le_max_right M 1]
  have hint_U1 := h_int_op (-U) 1 hU.1.neg (fun y hy ↦ neg_nonpos.mpr (hU_nn y hy))
    measurable_const h1_abs
  have hint_Uϕ := h_int_op (-U) ϕ hU.1.neg (fun y hy ↦ neg_nonpos.mpr (hU_nn y hy))
    hϕ_m hϕ_abs
  have hint_qϕ := h_int_op q ϕ hq_m hq0 hϕ_m hϕ_abs
  have hint_q1 := h_int_op q 1 hq_m hq0 measurable_const h1_abs
  obtain ⟨hjensen, _⟩ := exp_neg_le_brownianFeynmanKacBoundaryOp_one hd hD hbdd hU hU_nn x
  have hstep1 : brownianFeynmanKacBoundaryOp d D (-U) 1 x * γ₀ ≤
      brownianFeynmanKacBoundaryOp d D (-U) ϕ x := by
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd (-U) 1 x,
      brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd (-U) ϕ x,
      ← integral_mul_const]
    refine integral_mono_ae (hint_U1.mul_const γ₀) hint_Uϕ ?_
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eval_mem_frontier hD hx] with ω hlt hfr
    dsimp only [Pi.one_apply]
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hϕ_lo _ (hfr hlt))
      (brownianStoppedFeynmanKacExp_nonneg d D (-U) ⊤ ω)
  have hstep2 : brownianFeynmanKacBoundaryOp d D (-U) ϕ x ≤
      brownianFeynmanKacBoundaryOp d D q ϕ x := by
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd (-U) ϕ x,
      brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q ϕ x]
    refine integral_mono_ae hint_Uϕ hint_qϕ ?_
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x,
      stableExitTime_ae_eval_mem_frontier hD hx, hae_U_int, hae_q_int] with
      ω hlt htr hfr hUi hqi
    refine mul_le_mul_of_nonneg_right ?_ (hγ₀.trans (hϕ_lo _ (hfr hlt)))
    rw [brownianStoppedFeynmanKacExp_top_of_lt_top (-U) hlt,
      brownianStoppedFeynmanKacExp_top_of_lt_top q hlt]
    refine Real.exp_le_exp.mpr (setIntegral_mono_on hUi hqi measurableSet_Ioo fun s hs ↦ ?_)
    have hlt_s : ENNReal.ofReal s < trueExitTime d 2 D ω := by
      rw [← htr, ← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs.1 hs.2)).mpr hs.2
    exact hUq _ (stablePathEval_mem_of_lt_trueExitTime hs.1.le hlt_s)
  have hstep3 : brownianFeynmanKacBoundaryOp d D q ϕ x ≤
      M * brownianFeynmanKacBoundaryOp d D q 1 x := by
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q ϕ x,
      brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q 1 x,
      ← integral_const_mul]
    refine integral_mono_ae hint_qϕ (hint_q1.const_mul M) ?_
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eval_mem_frontier hD hx] with ω hlt hfr
    dsimp only [Pi.one_apply]
    rw [mul_one, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hϕ_hi _ (hfr hlt))
      (brownianStoppedFeynmanKacExp_nonneg d D q ⊤ ω)
  have hq1_le_one : brownianFeynmanKacBoundaryOp d D q 1 x ≤ 1 := by
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q 1 x]
    calc ∫ ω, brownianStoppedFeynmanKacExp d D q ⊤ ω * (1 : ℝ) ∂μ
        ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono_ae hint_q1 (integrable_const 1)
            ((brownianStoppedFeynmanKacExp_ae_le_one hD hq0 x).mono fun ω h ↦ by
              simpa using h ⊤)
      _ = 1 := by simp [μ]
  exact ⟨(mul_le_mul_of_nonneg_right hjensen hγ₀).trans hstep1,
    hstep2, hstep3, (mul_le_mul_of_nonneg_left hq1_le_one hM_nn).trans_eq (mul_one M)⟩

/-- Exponential-difference contraction estimate for `brownianFeynmanKacBoundaryOp`: on a bounded
open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q_1, q_2 \le 0$ are Green-tight on $D$ and
$|\phi| \le M$ on $\partial D$ ($M \ge 0$), then for every $x \in D$,
$|(H_D^{q_1} \phi)(x) - (H_D^{q_2} \phi)(x)| \le
M\,\mathbb{E}^x\bigl[\int_0^{\tau_D} |q_1(X_s) - q_2(X_s)|\,\mathrm{d}s\bigr]$. -/
theorem abs_sub_brownianFeynmanKacBoundaryOp_le {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {q₁ q₂ ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : IsGreenTight D q₁) (hq₂ : IsGreenTight D q₂)
    (hq₁_le : ∀ y ∈ D, q₁ y ≤ 0) (hq₂_le : ∀ y ∈ D, q₂ y ≤ 0)
    (hϕ_m : Measurable ϕ) {M : ℝ} (hM_nn : 0 ≤ M) (hϕ_bdd : ∀ z ∈ frontier D, |ϕ z| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    |brownianFeynmanKacBoundaryOp d D q₁ ϕ x - brownianFeynmanKacBoundaryOp d D q₂ ϕ x| ≤
      M * ∫ ω, (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal,
        |q₁ (stablePathEval d 2 s ω) - q₂ (stablePathEval d 2 s ω)|)
        ∂(stablePathMeasure d 2 x) := by
  let μ := stablePathMeasure d 2 x
  have hdiff_gt : IsGreenTight D (fun y ↦ q₁ y - q₂ y) := by
    have heq_sub : (fun y ↦ q₁ y - q₂ y) = fun y ↦ q₁ y + (-1 : ℝ) * q₂ y := by ext y; ring
    rw [heq_sub]; exact (hq₁.add (hq₂.const_mul (-1))).1
  obtain ⟨hint_G1, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hq₁ x
  obtain ⟨hint_G2, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hq₂ x
  obtain ⟨hint_Gd, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hdiff_gt x
  have hint_Gd_abs : IntegrableOn
      (fun y ↦ brownianGreenFunction d D x y * |q₁ y - q₂ y|) D volume := by
    refine IntegrableOn.congr_fun hint_Gd.norm (fun y _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
  obtain ⟨hae_1, _, _⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    hq₁.1 hint_G1
  obtain ⟨hae_2, _, _⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    hq₂.1 hint_G2
  obtain ⟨_, hdiff_ω_int, _⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    (f := fun y ↦ |q₁ y - q₂ y|) (continuous_abs.measurable.comp (hq₁.1.sub hq₂.1)) hint_Gd_abs
  have hint_op : ∀ (q : EuclideanSpace ℝ (Fin d) → ℝ), Measurable q → (∀ y ∈ D, q y ≤ 0) →
      Integrable (fun ω ↦ brownianStoppedFeynmanKacExp d D q ⊤ ω *
        ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)) μ := by
    intro q hqm hq0
    refine (integrable_const M).mono'
      ((measurable_brownianStoppedFeynmanKacExp D hqm ⊤).mul
        (hϕ_m.comp (measurable_stablePathEval_stableExitTime d 2 D))).aestronglyMeasurable ?_
    filter_upwards [brownianStoppedFeynmanKacExp_ae_le_one hD hq0 x,
      stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eval_mem_frontier hD hx] with ω hle hlt hfr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D q ⊤ ω)]
    exact (mul_le_mul_of_nonneg_left (hϕ_bdd _ (hfr hlt))
      (brownianStoppedFeynmanKacExp_nonneg d D q ⊤ ω)).trans
      (mul_le_of_le_one_left hM_nn (hle ⊤))
  have hexp_lip : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (Real.exp a), abs_sub_comm a]
      exact this hb ha (le_of_not_ge hab)
    have hdiff_le : Real.exp b - Real.exp a ≤ b - a := by
      have h1 := Real.add_one_le_exp (a - b)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
      rw [← Real.exp_add, add_sub_cancel] at hmul
      have hbe : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
      have hsub_nn : 0 ≤ b - a := sub_nonneg.mpr hab
      nlinarith
    rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hdiff_le
  rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q₁ ϕ x,
    brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd q₂ ϕ x,
    ← integral_sub (hint_op q₁ hq₁.1 hq₁_le) (hint_op q₂ hq₂.1 hq₂_le),
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae ((hint_op q₁ hq₁.1 hq₁_le).sub (hint_op q₂ hq₂.1 hq₂_le)).abs
      (hdiff_ω_int.const_mul M) ?_)
  filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
    stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x,
    stableExitTime_ae_eval_mem_frontier hD hx, hae_1, hae_2] with ω hlt htr hfr hi1 hi2
  rw [← sub_mul, abs_mul, brownianStoppedFeynmanKacExp_top_of_lt_top q₁ hlt,
    brownianStoppedFeynmanKacExp_top_of_lt_top q₂ hlt]
  have ha1 : (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, q₁ (stablePathEval d 2 s ω)) ≤ 0 := by
    have h := brownianStoppedFeynmanKacExp_le_one_of_eq_trueExitTime hq₁_le ⊤ htr
    rwa [brownianStoppedFeynmanKacExp_top_of_lt_top q₁ hlt, Real.exp_le_one_iff] at h
  have ha2 : (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, q₂ (stablePathEval d 2 s ω)) ≤ 0 := by
    have h := brownianStoppedFeynmanKacExp_le_one_of_eq_trueExitTime hq₂_le ⊤ htr
    rwa [brownianStoppedFeynmanKacExp_top_of_lt_top q₂ hlt, Real.exp_le_one_iff] at h
  have hlip := (hexp_lip ha1 ha2).trans
    ((integral_sub hi1 hi2).symm ▸ abs_integral_le_integral_abs)
  calc |Real.exp (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, q₁ (stablePathEval d 2 s ω)) -
          Real.exp (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal, q₂ (stablePathEval d 2 s ω))| *
        |ϕ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)|
      ≤ (∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal,
          |q₁ (stablePathEval d 2 s ω) - q₂ (stablePathEval d 2 s ω)|) * M :=
        mul_le_mul hlip (hϕ_bdd _ (hfr hlt)) (abs_nonneg _)
          (integral_nonneg fun _ ↦ abs_nonneg _)
    _ = M * ∫ s in Ioo 0 (stableExitTime d 2 D ω).toReal,
          |q₁ (stablePathEval d 2 s ω) - q₂ (stablePathEval d 2 s ω)| := mul_comm _ _

end BasicBounds

end ProbabilityTheory
