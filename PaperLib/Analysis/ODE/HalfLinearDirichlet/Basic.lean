module

public import PaperLib.Analysis.ODE.HalfLinearPrufer

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Weighted Half-Linear Dirichlet ODE Foundations

This module develops foundational definitions, analytic regularity, integration by parts,
quasi-derivative energy uniqueness, and constant-weight generalized sine eigenfunctions for the
weighted half-linear second-order Dirichlet ODE
$$(P(t)\,\Phi_p(v'(t)))' + \lambda\,q(t)\,\Phi_p(v(t)) = 0$$
for real exponents $p > 1$ and positive continuous weights $P, q$ on an interval $I \subseteq
\mathbb{R}$, **without** assuming differentiability of the leading weight $P$.

## Main declarations

* `Real.zhangPiP`, `Real.zhangPiP_def`, `Real.zhangPiP_pos`, `Real.zhangPiP_two`,
  `Real.zhangPiP_eq_explicit`, `Real.rpow_p_mul_sub_one_piP`, `Real.sinP_eq_zero_iff`: Zhang's
  scaled generalized constant $\pi_p^{\mathrm{Z}} = (p - 1)^{1 / p} \pi_p$ and the exact integer
  zero set of `Real.sinP`.
* `ODE.IsHalfLinearWeightSolOn`, `ODE.isHalfLinearWeightSolOn_def`,
  `ODE.isHalfLinearWeightSolOn_iff`, `ODE.IsHalfLinearWeightSol`, `ODE.isHalfLinearWeightSol_def`,
  `ODE.isHalfLinearWeightSol_iff`: within-interval and two-sided solution predicates for the
  divergence-form weighted half-linear ODE, with restriction, negation, scaling, continuity,
  open-set equivalence, interior extraction, FTC boundary extension to closed intervals `[a, b]`,
  and equivalence with `ODE.IsHalfLinearSol` for differentiable weights `P = q`.
* `ODE.IsHalfLinearWeightSolOn.integral_mul_abs_derivWithin_rpow_sub`,
  `ODE.IsHalfLinearWeightSolOn.integral_mul_abs_derivWithin_rpow_eq`,
  `ODE.pos_of_isHalfLinearWeightSolOn_dirichlet`: energy integration by parts and positivity of
  Dirichlet eigenvalues.
* `ODE.hasDerivWithinAt_halfLinearWeightEnergy`,
  `ODE.hasDerivWithinAt_halfLinearWeightEnergy_of_eq`,
  `ODE.abs_deriv_halfLinearWeightEnergy_le`,
  `ODE.eq_zero_on_Icc_of_isHalfLinearWeightSolOn`,
  `ODE.IsHalfLinearWeightSolOn.derivWithin_ne_zero_of_eq_zero`: quasi-derivative energy calculus
  without differentiating `P`, Cauchy zero-uniqueness, and zero simplicity on `[a, b]`.
* `ODE.isHalfLinearWeightSolOn_sinP`, `ODE.ncard_zeros_sinP_eigenfunction`,
  `ODE.exists_isHalfLinearWeightSolOn_witness`, `ODE.not_isHalfLinearWeightSolOn_witness`:
  constant-weight `Real.sinP` Dirichlet eigenfunctions, exact interior zero counts, and positive
  and negative benchmark witnesses.

## References

* Anderson L. A. de Araujo, *Asymptotic behavior for the radial eigenvalues of p-Laplacian in
  certain annular domains*, arXiv:1705.05182 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped Topology

namespace Real

/-! ### Zhang's generalized constant and exact zeros of `sinP` -/

/-- Zhang's scaled generalized constant $(p - 1)^{1 / p} \pi_p$, distinct from `Real.piP`. -/
def zhangPiP (p : ℝ) : ℝ := (p - 1) ^ (1 / p) * piP p

/-- Definitional unfolding of `Real.zhangPiP`. -/
theorem zhangPiP_def (p : ℝ) : zhangPiP p = (p - 1) ^ (1 / p) * piP p := by
  rw [zhangPiP]

/-- For every $p > 1$, `Real.zhangPiP p` is strictly positive. -/
theorem zhangPiP_pos {p : ℝ} (hp : 1 < p) : 0 < zhangPiP p := by
  rw [zhangPiP_def]
  exact mul_pos (rpow_pos_of_pos (sub_pos.mpr hp) _) (piP_pos hp)

/-- At $p = 2$, `Real.zhangPiP 2` equals $\pi$. -/
@[simp, grind =]
theorem zhangPiP_two : zhangPiP 2 = π := by
  rw [zhangPiP_def, piP_two]
  norm_num

/-- Explicit trigonometric formula for `Real.zhangPiP p`. -/
theorem zhangPiP_eq_explicit (p : ℝ) :
    zhangPiP p = 2 * π * (p - 1) ^ (1 / p) / (p * sin (π / p)) := by
  rw [zhangPiP_def, piP_def]
  ring

/-- Power conversion identity $(p - 1)(k\,\pi_p)^p = (k\,\mathrm{zhangPiP}(p))^p$ for $p > 1$ and
$k \ge 0$. -/
theorem rpow_p_mul_sub_one_piP {p k : ℝ} (hp : 1 < p) (hk : 0 ≤ k) :
    (p - 1) * (k * piP p) ^ p = (k * zhangPiP p) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpi : 0 ≤ piP p := (piP_pos hp).le
  have hrhs : k * zhangPiP p = (p - 1) ^ (1 / p) * (k * piP p) := by
    rw [zhangPiP_def]
    ring
  rw [hrhs, mul_rpow (rpow_nonneg hp1.le _) (mul_nonneg hk hpi), ← rpow_mul hp1.le,
    one_div_mul_cancel hp0.ne', rpow_one]

/-- Exact zero characterization for `Real.sinP`: for $p > 1$, $\sin_p(x) = 0$ if and only if
$x = n\,\pi_p$ for some $n \in \mathbb{Z}$. -/
theorem sinP_eq_zero_iff {p x : ℝ} (hp : 1 < p) :
    sinP p x = 0 ↔ ∃ n : ℤ, x = n * piP p := by
  have hT : 0 < piP p := piP_pos hp
  have hint : ∀ (y : ℝ) (n : ℤ), sinP p (y + n * piP p) = 0 ↔ sinP p y = 0 := by
    intro y n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, sinP_add_piP hp,
        neg_eq_zero, ih]
    | pred k ih =>
      have hshift : y + ((-k : ℤ) - 1 : ℤ) * piP p + piP p = y + (-k : ℤ) * piP p := by
        push_cast
        ring
      have hneg := sinP_add_piP hp (y + ((-k : ℤ) - 1 : ℤ) * piP p)
      rw [hshift] at hneg
      have ih' : sinP p (y + ((-k : ℤ) - 1 : ℤ) * piP p) = 0 ↔
          sinP p (y + (-k : ℤ) * piP p) = 0 := by
        rw [← neg_eq_zero, ← hneg]
      exact ih'.trans ih
  constructor
  · intro hsin
    set n : ℤ := ⌊x / piP p⌋
    have hmem : x - n * piP p ∈ Ico 0 (piP p) := by
      have hlo : (n : ℝ) ≤ x / piP p := Int.floor_le (x / piP p)
      have hhi : x / piP p < n + 1 := Int.lt_floor_add_one (x / piP p)
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hT] at hlo
        linarith
      · rw [div_lt_iff₀ hT] at hhi
        linarith
    have hzero : sinP p (x - n * piP p) = 0 := by
      have h1 := (hint (x - n * piP p) n).mp
      rw [sub_add_cancel] at h1
      exact h1 hsin
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · exact ⟨n, by linarith⟩
    · exact absurd hzero (sinP_pos_of_mem_Ioo hp ⟨hpos, hmem.2⟩).ne'
  · rintro ⟨n, rfl⟩
    simpa only [zero_add] using (hint 0 n).mpr (sinP_zero hp)

end Real

namespace ODE

/-! ### Private calculus, FTC, and positivity helpers -/

private lemma conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]
  linarith

private lemma signedPower_conj_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower (p / (p - 1)) (signedPower p s) = s := by
  have hq := conj_gt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : (p - 1) * (p / (p - 1) - 1) = 1 := by
    field_simp [hp1.ne']
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [signedPower_of_nonneg hp hs, signedPower_of_nonneg hq (rpow_nonneg hs _),
      ← rpow_mul hs, hexp, rpow_one]
  · have hpos : 0 < -s := neg_pos.mpr hs
    rw [signedPower_of_neg p hs, signedPower_neg,
      signedPower_of_nonneg hq (rpow_nonneg hpos.le _), ← rpow_mul hpos.le, hexp, rpow_one,
      neg_neg]

private lemma signedPower_signedPower_conj {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower p (signedPower (p / (p - 1)) s) = s := by
  have hq := conj_gt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hqq : p / (p - 1) / (p / (p - 1) - 1) = p := by
    field_simp [hp1.ne']
    ring
  have h := signedPower_conj_signedPower hq s
  rwa [hqq] at h

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ((((hasDerivAt_id s).neg).rpow_const (p := p)
      (Or.inl (neg_pos.mpr hs).ne')).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hs] with t ht; simp [abs_of_neg ht])).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, signedPower_of_neg p hs]
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' ?_ (by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const
          (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht)
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (rpow_nonneg ht0.le _),
      show |t| ^ p = |t| ^ (p - 1) * |t| by rw [← rpow_add_one ht0.ne']; congr 1; ring,
      mul_div_cancel_right₀ _ ht0.ne']
  · exact ((hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hs] with t ht; rw [abs_of_pos ht])).congr_deriv
      (by rw [signedPower_of_nonneg hp hs.le])

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hr' : r = a := le_antisymm hr.2 hr.1
    subst hr'
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs
  · have h1 : IntervalIntegrable f volume a r :=
      (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    rcases eq_or_lt_of_le hr.1 with har_eq | har
    · subst har_eq
      have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab_lt
      have h2 : StronglyMeasurableAtFilter f (𝓝[>] a) volume := by
        rw [← hnhds]
        exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo a
      have h3 : ContinuousWithinAt f (Ioi a) a := by
        rw [ContinuousWithinAt, ← hnhds]
        exact (hf a hr).mono Ioo_subset_Icc_self
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1 h2 h3).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
      · subst hrb_eq
        have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab_lt
        have h2 : StronglyMeasurableAtFilter f (𝓝[≤] r) volume := by
          rw [← hnhds]
          exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
        have h3 : ContinuousWithinAt f (Iic r) r := by
          rw [ContinuousWithinAt, ← hnhds]
          exact hf r hr
        exact (intervalIntegral.integral_hasDerivWithinAt_right h1 h2 h3).mono Icc_subset_Iic_self
      · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
        exact (intervalIntegral.integral_hasDerivAt_right h1
          ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
          (hf.continuousAt hmem)).hasDerivWithinAt

private lemma hasDerivWithinAt_primitive_Icc_anchor {f : ℝ → ℝ} {a b c r : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Icc a b) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in c..x, f t) (f r) (Icc a b) r := by
  have heq : EqOn (fun x ↦ ∫ t in c..x, f t)
      (fun x ↦ (∫ t in a..x, f t) - ∫ t in a..c, f t) (Icc a b) := by
    intro x hx
    have hac : IntervalIntegrable f volume a c :=
      (hf.mono (ordConnected_Icc.uIcc_subset ⟨le_rfl, hab⟩ hc)).intervalIntegrable
    have hcx : IntervalIntegrable f volume c x :=
      (hf.mono (ordConnected_Icc.uIcc_subset hc hx)).intervalIntegrable
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals hac hcx]
    ring
  exact ((hasDerivWithinAt_primitive_Icc hab hf hr).sub_const _).congr heq (heq hr)

private lemma intervalIntegral_pos_of_continuousOn_nonneg_of_exists_pos {f : ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (ht₀ : t₀ ∈ Icc a b) (hf₀ : 0 < f t₀) :
    0 < ∫ t in a..b, f t := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont t₀ ht₀) (f t₀ / 2) (half_pos hf₀)
  let c : ℝ := max a (t₀ - δ)
  let d : ℝ := min b (t₀ + δ)
  have hcd : c < d := by
    dsimp only [c, d]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht₀.1, hδ]⟩, ⟨by linarith [ht₀.2, hδ], by linarith [hδ]⟩⟩
  have hsub : Ioo c d ⊆ Function.support f ∩ Ioc a b := by
    intro t ht
    have htc : max a (t₀ - δ) < t := ht.1
    have htd : t < min b (t₀ + δ) := ht.2
    have htIcc : t ∈ Icc a b :=
      ⟨(le_max_left a (t₀ - δ)).trans htc.le, htd.le.trans (min_le_left b (t₀ + δ))⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t₀ - δ)], by linarith [min_le_right b (t₀ + δ)]⟩
    have hft : 0 < f t := by
      have hd := hball htIcc hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨Function.mem_support.mpr hft.ne',
      ⟨(le_max_left a (t₀ - δ)).trans_lt htc, htd.le.trans (min_le_left b (t₀ + δ))⟩⟩
  have hfi : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab.le
  have hae : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    exact hf_nonneg t (Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae hfi]
  exact ⟨hab, ((Measure.measure_Ioo_pos volume).mpr hcd).trans_le (measure_mono hsub)⟩

/-! ### Section 1: Solution Predicates and Structural API -/

section Predicates

/-- Within-interval solution predicate on `I ⊆ ℝ` for the weighted half-linear ODE
`(P(t) Φ_p(v'(t)))' + lam * q(t) * Φ_p(v(t)) = 0`, without assuming differentiability of `P`. -/
def IsHalfLinearWeightSolOn (p lam : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (v : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ v I ∧
    ∀ t ∈ I, HasDerivWithinAt (fun s ↦ P s * signedPower p (derivWithin v I s))
      (-lam * q t * signedPower p (v t)) I t

/-- Definitional unfolding of `ODE.IsHalfLinearWeightSolOn`. -/
theorem isHalfLinearWeightSolOn_def (p lam : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (v : ℝ → ℝ) :
    IsHalfLinearWeightSolOn p lam P q I v =
      (DifferentiableOn ℝ v I ∧
        ∀ t ∈ I, HasDerivWithinAt (fun s ↦ P s * signedPower p (derivWithin v I s))
          (-lam * q t * signedPower p (v t)) I t) := by
  rw [IsHalfLinearWeightSolOn]

/-- Characterization of `ODE.IsHalfLinearWeightSolOn`. -/
@[simp, grind =]
theorem isHalfLinearWeightSolOn_iff {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ} :
    IsHalfLinearWeightSolOn p lam P q I v ↔
      DifferentiableOn ℝ v I ∧
        ∀ t ∈ I, HasDerivWithinAt (fun s ↦ P s * signedPower p (derivWithin v I s))
          (-lam * q t * signedPower p (v t)) I t := Iff.rfl

/-- Two-sided (`HasDerivAt`) solution predicate on `I ⊆ ℝ` for the weighted half-linear ODE
`(P(t) Φ_p(v'(t)))' + lam * q(t) * Φ_p(v(t)) = 0`. -/
def IsHalfLinearWeightSol (p lam : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt v (deriv v t) t ∧
    HasDerivAt (fun s ↦ P s * signedPower p (deriv v s)) (-lam * q t * signedPower p (v t)) t

/-- Definitional unfolding of `ODE.IsHalfLinearWeightSol`. -/
theorem isHalfLinearWeightSol_def (p lam : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (v : ℝ → ℝ) :
    IsHalfLinearWeightSol p lam P q I v =
      (∀ t ∈ I, HasDerivAt v (deriv v t) t ∧
        HasDerivAt (fun s ↦ P s * signedPower p (deriv v s))
          (-lam * q t * signedPower p (v t)) t) := by
  rw [IsHalfLinearWeightSol]

/-- Characterization of `ODE.IsHalfLinearWeightSol`. -/
@[simp, grind =]
theorem isHalfLinearWeightSol_iff {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ} :
    IsHalfLinearWeightSol p lam P q I v ↔
      ∀ t ∈ I, HasDerivAt v (deriv v t) t ∧
        HasDerivAt (fun s ↦ P s * signedPower p (deriv v s))
          (-lam * q t * signedPower p (v t)) t := Iff.rfl

/-- Restriction of `ODE.IsHalfLinearWeightSolOn` to a subset `J ⊆ I` having `UniqueDiffOn ℝ J`. -/
theorem IsHalfLinearWeightSolOn.mono {p lam : ℝ} {P q : ℝ → ℝ} {I J : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q I v) (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J) :
    IsHalfLinearWeightSolOn p lam P q J v := by
  refine ⟨hv.1.mono hJI, fun t ht ↦ ?_⟩
  have hdeq : EqOn (fun s ↦ P s * signedPower p (derivWithin v J s))
      (fun s ↦ P s * signedPower p (derivWithin v I s)) J := by
    intro s hs
    have hd : derivWithin v J s = derivWithin v I s :=
      ((hv.1 s (hJI hs)).hasDerivWithinAt.mono hJI).derivWithin (hJ s hs)
    dsimp only
    rw [hd]
  exact ((hv.2 t (hJI ht)).mono hJI).congr hdeq (hdeq ht)

/-- Restriction of `ODE.IsHalfLinearWeightSol` to any subset `J ⊆ I`. -/
theorem IsHalfLinearWeightSol.mono {p lam : ℝ} {P q : ℝ → ℝ} {I J : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSol p lam P q I v) (hJI : J ⊆ I) :
    IsHalfLinearWeightSol p lam P q J v :=
  fun t ht ↦ hv t (hJI ht)

/-- Negation invariance of `ODE.IsHalfLinearWeightSolOn`. -/
theorem IsHalfLinearWeightSolOn.neg {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q I v) :
    IsHalfLinearWeightSolOn p lam P q I (-v) := by
  refine ⟨hv.1.neg, fun t ht ↦ ?_⟩
  have hfun : (fun s ↦ P s * signedPower p (derivWithin (-v) I s)) =
      fun s ↦ -(P s * signedPower p (derivWithin v I s)) := by
    ext s
    rw [derivWithin.neg, signedPower_neg, mul_neg]
  rw [hfun, Pi.neg_apply, signedPower_neg]
  exact (hv.2 t ht).neg.congr_deriv (by ring)

/-- Negation invariance of `ODE.IsHalfLinearWeightSol`. -/
theorem IsHalfLinearWeightSol.neg {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSol p lam P q I v) :
    IsHalfLinearWeightSol p lam P q I (-v) := fun t ht ↦ by
  have hd : deriv (-v) = fun s ↦ -deriv v s := funext fun _ ↦ deriv.neg
  refine ⟨by simpa only [hd] using (hv t ht).1.neg, ?_⟩
  rw [show (fun s ↦ P s * signedPower p (deriv (-v) s)) =
      fun s ↦ -(P s * signedPower p (deriv v s)) by
        ext s; rw [hd, signedPower_neg, mul_neg],
    Pi.neg_apply, signedPower_neg]
  exact (hv t ht).2.neg.congr_deriv (by ring)

/-- Positive or negative scalar homogeneity of `ODE.IsHalfLinearWeightSolOn`. -/
theorem IsHalfLinearWeightSolOn.const_mul {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q I v) (c : ℝ) :
    IsHalfLinearWeightSolOn p lam P q I (fun s ↦ c * v s) := by
  refine ⟨hv.1.const_mul c, fun t ht ↦ ?_⟩
  have hfun : (fun s ↦ P s * signedPower p (derivWithin (fun r ↦ c * v r) I s)) =
      fun s ↦ signedPower p c * (P s * signedPower p (derivWithin v I s)) := by
    ext s
    rw [derivWithin_const_mul_field c, signedPower_mul]
    ring
  rw [hfun, signedPower_mul]
  exact ((hv.2 t ht).const_mul (signedPower p c)).congr_deriv (by ring)

/-- Scalar homogeneity of `ODE.IsHalfLinearWeightSol`. -/
theorem IsHalfLinearWeightSol.const_mul {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSol p lam P q I v) (c : ℝ) :
    IsHalfLinearWeightSol p lam P q I (fun s ↦ c * v s) := fun t ht ↦ by
  refine ⟨(hv t ht).1.const_mul c |>.congr_deriv (deriv_const_mul_field c).symm, ?_⟩
  have hfun : (fun s ↦ P s * signedPower p (deriv (fun r ↦ c * v r) s)) =
      fun s ↦ signedPower p c * (P s * signedPower p (deriv v s)) := by
    ext s
    rw [deriv_const_mul_field c, signedPower_mul]
    ring
  rw [hfun, signedPower_mul]
  exact ((hv t ht).2.const_mul (signedPower p c)).congr_deriv (by ring)

/-- Continuity of a weighted half-linear solution on `I` from `ODE.IsHalfLinearWeightSolOn`. -/
theorem IsHalfLinearWeightSolOn.continuousOn {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q I v) : ContinuousOn v I :=
  hv.1.continuousOn

/-- Continuity of a weighted half-linear solution on `I` from `ODE.IsHalfLinearWeightSol`. -/
theorem IsHalfLinearWeightSol.continuousOn {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSol p lam P q I v) : ContinuousOn v I :=
  fun t ht ↦ (hv t ht).1.continuousAt.continuousWithinAt

/-- Continuity of `derivWithin v I` on `I` for `1 < p` whenever `P` is continuous and nonvanishing
on `I`. -/
theorem IsHalfLinearWeightSolOn.continuousOn_derivWithin {p lam : ℝ} (hp : 1 < p)
    {P q : ℝ → ℝ} {I : Set ℝ} (hP_cont : ContinuousOn P I) (hP_ne : ∀ t ∈ I, P t ≠ 0)
    {v : ℝ → ℝ} (hv : IsHalfLinearWeightSolOn p lam P q I v) :
    ContinuousOn (derivWithin v I) I := by
  have hflux : ContinuousOn (fun s ↦ P s * signedPower p (derivWithin v I s)) I :=
    fun t ht ↦ (hv.2 t ht).continuousWithinAt
  have hsp : ContinuousOn (fun s ↦ signedPower p (derivWithin v I s)) I :=
    (hflux.div hP_cont hP_ne).congr fun s hs ↦ by
      simp [mul_div_cancel_left₀ _ (hP_ne s hs)]
  exact ((continuous_signedPower (conj_gt_one hp)).comp_continuousOn hsp).congr
    fun _ _ ↦ (signedPower_conj_signedPower hp _).symm

/-- Continuity of `deriv v` on `I` for `1 < p` whenever `P` is continuous and nonvanishing
on `I`. -/
theorem IsHalfLinearWeightSol.continuousOn_deriv {p lam : ℝ} (hp : 1 < p) {P q : ℝ → ℝ}
    {I : Set ℝ} (hP_cont : ContinuousOn P I) (hP_ne : ∀ t ∈ I, P t ≠ 0) {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSol p lam P q I v) :
    ContinuousOn (deriv v) I := by
  have hflux : ContinuousOn (fun s ↦ P s * signedPower p (deriv v s)) I :=
    fun t ht ↦ (hv t ht).2.continuousAt.continuousWithinAt
  have hsp : ContinuousOn (fun s ↦ signedPower p (deriv v s)) I :=
    (hflux.div hP_cont hP_ne).congr fun s hs ↦ by
      simp [mul_div_cancel_left₀ _ (hP_ne s hs)]
  exact ((continuous_signedPower (conj_gt_one hp)).comp_continuousOn hsp).congr
    fun _ _ ↦ (signedPower_conj_signedPower hp _).symm

/-- Passage from two-sided `ODE.IsHalfLinearWeightSol` to `ODE.IsHalfLinearWeightSolOn` on any
set `I` satisfying `UniqueDiffOn ℝ I`. -/
theorem IsHalfLinearWeightSol.isHalfLinearWeightSolOn {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {v : ℝ → ℝ} (hv : IsHalfLinearWeightSol p lam P q I v) :
    IsHalfLinearWeightSolOn p lam P q I v := by
  refine ⟨fun t ht ↦ (hv t ht).1.differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  have heq : EqOn (fun s ↦ P s * signedPower p (derivWithin v I s))
      (fun s ↦ P s * signedPower p (deriv v s)) I := by
    intro s hs
    dsimp only
    rw [(hv s hs).1.hasDerivWithinAt.derivWithin (hI s hs)]
  exact (hv t ht).2.hasDerivWithinAt.congr heq (heq ht)

/-- On an open set `I`, `ODE.IsHalfLinearWeightSol` and `ODE.IsHalfLinearWeightSolOn` are
equivalent. -/
theorem isHalfLinearWeightSol_iff_on {p lam : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {v : ℝ → ℝ} :
    IsHalfLinearWeightSol p lam P q I v ↔ IsHalfLinearWeightSolOn p lam P q I v := by
  refine ⟨fun hv ↦ hv.isHalfLinearWeightSolOn hI.uniqueDiffOn, fun ⟨hdiff, hsol⟩ t ht ↦ ?_⟩
  have hnhds := hI.mem_nhds ht
  refine ⟨((hdiff t ht).differentiableAt hnhds).hasDerivAt, ?_⟩
  have hev : (fun s ↦ P s * signedPower p (deriv v s)) =ᶠ[𝓝 t]
      fun s ↦ P s * signedPower p (derivWithin v I s) := by
    filter_upwards [hnhds] with s hs
    rw [derivWithin_of_isOpen hI hs]
  exact ((hsol t ht).hasDerivAt hnhds).congr_of_eventuallyEq hev

/-- Interior extraction: an `ODE.IsHalfLinearWeightSolOn` on `[a, b]` restricts to an
`ODE.IsHalfLinearWeightSol` on `(a, b)`. -/
theorem IsHalfLinearWeightSolOn.isHalfLinearWeightSol_Ioo {p lam a b : ℝ} {P q v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v) :
    IsHalfLinearWeightSol p lam P q (Ioo a b) v := by
  intro t ht
  have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hdv : HasDerivAt v (deriv v t) t :=
    ((hv.1 t (Ioo_subset_Icc_self ht)).differentiableAt hnhds).hasDerivAt
  have hev : (fun s ↦ P s * signedPower p (deriv v s)) =ᶠ[𝓝 t]
      fun s ↦ P s * signedPower p (derivWithin v (Icc a b) s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs_nhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hds := ((hv.1 s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt hs_nhds).deriv
    rw [hds]
  have h1 := (hv.2 t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
  exact ⟨hdv, h1.congr_of_eventuallyEq hev⟩

/-- **Boundary extension by FTC:** if $p > 1$, $a < b$, $P, q$ are continuous on $[a, b]$ with
$P > 0$ on $[a, b]$, and $v$ is continuous on $[a, b]$ and satisfies
`ODE.IsHalfLinearWeightSol p lam P q (Ioo a b) v`, then $v$ satisfies
`ODE.IsHalfLinearWeightSolOn p lam P q (Icc a b) v` (extending both $v'$ and $P\,\Phi_p(v')$
continuously to the endpoints $a$ and $b$). -/
theorem IsHalfLinearWeightSol.isHalfLinearWeightSolOn_Icc {p lam a b : ℝ} {P q v : ℝ → ℝ}
    (hp : 1 < p) (hab : a < b) (hP_cont : ContinuousOn P (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hv_cont : ContinuousOn v (Icc a b)) (hv : IsHalfLinearWeightSol p lam P q (Ioo a b) v) :
    IsHalfLinearWeightSolOn p lam P q (Icc a b) v := by
  let c : ℝ := (a + b) / 2
  have hc_Ioo : c ∈ Ioo a b := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  have hc_Icc : c ∈ Icc a b := Ioo_subset_Icc_self hc_Ioo
  let F : ℝ → ℝ := fun s ↦ P s * signedPower p (deriv v s)
  let g : ℝ → ℝ := fun s ↦ -lam * q s * signedPower p (v s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((continuousOn_const.mul hq_cont).mul ((continuous_signedPower hp).comp_continuousOn hv_cont)
      ).congr fun s _ ↦ by dsimp only [g, Pi.mul_apply, Function.comp_apply]
  let G : ℝ → ℝ := fun t ↦ F c + ∫ s in c..t, g s
  have hG_eq : ∀ t ∈ Ioo a b, F t = G t := by
    intro t ht
    have hsub : uIcc c t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hc_Ioo ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ (hv s (hsub hs)).2)
      ((hg_cont.mono (hsub.trans Ioo_subset_Icc_self)).intervalIntegrable)
    dsimp only [G]
    linarith
  have hg_int_ab : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg_int_ab
      (by rwa [uIcc_of_le hab.le])
    rw [uIcc_of_le hab.le] at hprim
    exact continuousOn_const.add hprim
  let w : ℝ → ℝ := fun t ↦ signedPower (p / (p - 1)) (G t / P t)
  have hw_cont : ContinuousOn w (Icc a b) :=
    (continuous_signedPower (conj_gt_one hp)).comp_continuousOn
      (hG_cont.div hP_cont fun t ht ↦ (hP_pos t ht).ne')
  have hw_eq : ∀ t ∈ Ioo a b, w t = deriv v t := by
    intro t ht
    have hPt : P t ≠ 0 := (hP_pos t (Ioo_subset_Icc_self ht)).ne'
    dsimp only [w]
    rw [← hG_eq t ht]
    dsimp only [F]
    rw [mul_div_cancel_left₀ _ hPt, signedPower_conj_signedPower hp]
  have hv_prim : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, w t := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp
    · have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
      have hd : ∀ t ∈ Ioo a x, HasDerivAt v (w t) t := by
        intro t ht
        have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hx.2⟩
        rw [hw_eq t ht_ab]
        exact (hv t ht_ab).1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax.le
        (hv_cont.mono hsub) hd ((hw_cont.mono hsub).intervalIntegrable_of_Icc hax.le)
      linarith
  have hv_dwa : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t) (Icc a b) t := fun t ht ↦
    ((hasDerivWithinAt_primitive_Icc hab.le hw_cont ht).const_add (v a)).congr
      (fun x hx ↦ hv_prim x hx) (hv_prim t ht)
  refine ⟨fun t ht ↦ (hv_dwa t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
  have hflux_eq : EqOn (fun s ↦ P s * signedPower p (derivWithin v (Icc a b) s)) G (Icc a b) := by
    intro s hs
    have hds : derivWithin v (Icc a b) s = w s :=
      (hv_dwa s hs).derivWithin (uniqueDiffOn_Icc hab s hs)
    dsimp only
    rw [hds]
    dsimp only [w]
    rw [signedPower_signedPower_conj hp, mul_div_cancel₀ _ (hP_pos s hs).ne']
  have hG_deriv : HasDerivWithinAt G (g t) (Icc a b) t :=
    (hasDerivWithinAt_primitive_Icc_anchor hab.le hg_cont hc_Icc ht).const_add (F c)
  exact hG_deriv.congr hflux_eq (hflux_eq ht)

/-- **Equivalence with `ODE.IsHalfLinearSol`:** for positive differentiable weight `P` with
`T = -P' / P` on `I`, `ODE.IsHalfLinearWeightSol p lam P P I v` holds iff
`ODE.IsHalfLinearSol p lam T I v`. -/
theorem isHalfLinearWeightSol_iff_isHalfLinearSol {p lam : ℝ} {T P P' : ℝ → ℝ}
    {I : Set ℝ} {v : ℝ → ℝ} (hP_pos : ∀ t ∈ I, 0 < P t)
    (hP_deriv : ∀ t ∈ I, HasDerivAt P (P' t) t) (hT : ∀ t ∈ I, T t = -(P' t) / P t) :
    IsHalfLinearWeightSol p lam P P I v ↔ IsHalfLinearSol p lam T I v := by
  rw [isHalfLinearWeightSol_iff, (isHalfLinearSol_iff_divergence hP_pos hP_deriv hT).symm]

/-- Constant unit-weight equivalence `ODE.IsHalfLinearWeightSol p lam 1 1 I v ↔
ODE.IsHalfLinearSol p lam 0 I v`. -/
theorem isHalfLinearWeightSol_one_iff_isHalfLinearSol {p lam : ℝ} {I : Set ℝ} {v : ℝ → ℝ} :
    IsHalfLinearWeightSol p lam (fun _ ↦ 1) (fun _ ↦ 1) I v ↔ IsHalfLinearSol p lam 0 I v := by
  simp only [isHalfLinearWeightSol_iff_isHalfLinearSol (p := p) (lam := lam)
    (T := 0) (P := fun _ ↦ 1) (P' := fun _ ↦ 0) (I := I) (v := v)
    (fun _ _ ↦ zero_lt_one) (fun t _ ↦ hasDerivAt_const t (1 : ℝ))
    (fun _ _ ↦ by simp)]

end Predicates

/-! ### Section 2: Integration by Parts, Eigenvalue Positivity, and Energy Uniqueness -/

section EnergyAndIBP

/-- **Integration by parts with boundary terms** on `[a, b]` for `ODE.IsHalfLinearWeightSolOn`. -/
theorem IsHalfLinearWeightSolOn.integral_mul_abs_derivWithin_rpow_sub {p lam a b : ℝ}
    {P q v : ℝ → ℝ} (hp : 1 < p) (hab : a ≤ b) (hP_cont : ContinuousOn P (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b)) (hP_ne : ∀ t ∈ Icc a b, P t ≠ 0)
    (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v) :
    (∫ t in a..b, P t * |derivWithin v (Icc a b) t| ^ p) -
      lam * ∫ t in a..b, q t * |v t| ^ p =
      P b * signedPower p (derivWithin v (Icc a b) b) * v b -
        P a * signedPower p (derivWithin v (Icc a b) a) * v a := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let F : ℝ → ℝ := fun s ↦ P s * signedPower p (derivWithin v (Icc a b) s) * v s
  let A : ℝ → ℝ := fun t ↦ P t * |derivWithin v (Icc a b) t| ^ p
  let B : ℝ → ℝ := fun t ↦ q t * |v t| ^ p
  have hA_cont : ContinuousOn A (Icc a b) :=
    hP_cont.mul ((hv.continuousOn_derivWithin hp hP_cont hP_ne).abs.rpow_const
      fun _ _ ↦ Or.inr hp0.le)
  have hB_cont : ContinuousOn B (Icc a b) :=
    hq_cont.mul (hv.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hiA : IntervalIntegrable A volume a b := hA_cont.intervalIntegrable_of_Icc hab
  have hiB : IntervalIntegrable B volume a b := hB_cont.intervalIntegrable_of_Icc hab
  have hflux_cont : ContinuousOn (fun s ↦ P s * signedPower p (derivWithin v (Icc a b) s))
      (Icc a b) := fun t ht ↦ (hv.2 t ht).continuousWithinAt
  have hF_cont : ContinuousOn F (Icc a b) := hflux_cont.mul hv.continuousOn
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F (A t - lam * B t) t := by
    intro t ht
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 := (hv.2 t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
    have h2 := ((hv.1 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt hnhds
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [A, B]
    rw [← signedPower_mul_self hp (v t),
      ← signedPower_mul_self hp (derivWithin v (Icc a b) t)]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    (hiA.sub (hiB.const_mul lam))
  rw [intervalIntegral.integral_sub hiA (hiB.const_mul lam),
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- **Dirichlet integration by parts identity:** if $v$ solves
`ODE.IsHalfLinearWeightSolOn p lam P q (Icc a b) v` with $v(a) = 0$ and $v(b) = 0$, then
$$\int_a^b P(t)\,|v'(t)|^p\,dt = \lambda \int_a^b q(t)\,|v(t)|^p\,dt.$$ -/
theorem IsHalfLinearWeightSolOn.integral_mul_abs_derivWithin_rpow_eq {p lam a b : ℝ}
    {P q v : ℝ → ℝ} (hp : 1 < p) (hab : a ≤ b) (hP_cont : ContinuousOn P (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b)) (hP_ne : ∀ t ∈ Icc a b, P t ≠ 0)
    (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v) (hva : v a = 0) (hvb : v b = 0) :
    ∫ t in a..b, P t * |derivWithin v (Icc a b) t| ^ p =
      lam * ∫ t in a..b, q t * |v t| ^ p := by
  have hibp := hv.integral_mul_abs_derivWithin_rpow_sub hp hab hP_cont hq_cont hP_ne
  rw [hva, hvb, mul_zero, mul_zero, sub_zero] at hibp
  linarith

/-- **Positivity of Dirichlet eigenvalues:** if $p > 1$, $a < b$, $P, q > 0$ are continuous on
$[a, b]$, and $v$ is a nontrivial `ODE.IsHalfLinearWeightSolOn p lam P q (Icc a b) v` with
$v(a) = v(b) = 0$, then $0 < \lambda$. -/
theorem pos_of_isHalfLinearWeightSolOn_dirichlet {p lam a b : ℝ} {P q v : ℝ → ℝ}
    (hp : 1 < p) (hab : a < b) (hP_cont : ContinuousOn P (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b)) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hq_pos : ∀ t ∈ Icc a b, 0 < q t) (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v)
    (hva : v a = 0) (hvb : v b = 0) (hne : ∃ t ∈ Icc a b, v t ≠ 0) :
    0 < lam := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨t₀, ht₀, hvt₀⟩ := hne
  have hibp := hv.integral_mul_abs_derivWithin_rpow_eq hp hab.le hP_cont hq_cont
    (fun t ht ↦ (hP_pos t ht).ne') hva hvb
  have hIq : 0 < ∫ t in a..b, q t * |v t| ^ p := by
    refine intervalIntegral_pos_of_continuousOn_nonneg_of_exists_pos hab
      (hq_cont.mul (hv.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr hp0.le))
      (fun t ht ↦ mul_nonneg (hq_pos t ht).le (rpow_nonneg (abs_nonneg _) _)) ht₀ ?_
    exact mul_pos (hq_pos t₀ ht₀) (rpow_pos_of_pos (abs_pos.mpr hvt₀) _)
  have hs : ∃ s ∈ Icc a b, derivWithin v (Icc a b) s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hv.1 s hs).hasDerivWithinAt) (C := 0)
      (fun s hs ↦ by rw [hall s hs, norm_zero]) ⟨le_rfl, hab.le⟩ ht₀
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hva] at hle
    exact hvt₀ hle
  obtain ⟨s, hs, hvs⟩ := hs
  have hIP : 0 < ∫ t in a..b, P t * |derivWithin v (Icc a b) t| ^ p := by
    have hP_ne : ∀ t ∈ Icc a b, P t ≠ 0 := fun t ht ↦ (hP_pos t ht).ne'
    refine intervalIntegral_pos_of_continuousOn_nonneg_of_exists_pos hab
      (hP_cont.mul ((hv.continuousOn_derivWithin hp hP_cont hP_ne).abs.rpow_const
        fun _ _ ↦ Or.inr hp0.le))
      (fun t ht ↦ mul_nonneg (hP_pos t ht).le (rpow_nonneg (abs_nonneg _) _)) hs ?_
    exact mul_pos (hP_pos s hs) (rpow_pos_of_pos (abs_pos.mpr hvs) _)
  rw [hibp] at hIP
  exact pos_of_mul_pos_left hIP hIq.le

/-- **Quasi-derivative energy derivative identity** for `ODE.IsHalfLinearWeightSolOn` (no
differentiability of `P` required). -/
theorem hasDerivWithinAt_halfLinearWeightEnergy {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ} (hv : IsHalfLinearWeightSolOn p lam P q I v)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s ↦ |α * v s| ^ p + |P s * signedPower p (derivWithin v I s)| ^ (p / (p - 1)))
      (p * (α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)) *
        signedPower p (v t) * derivWithin v I t)
      I t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : HasDerivWithinAt (fun s ↦ |α * v s| ^ p)
      (p * signedPower p (α * v t) * (α * derivWithin v I t)) I t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_abs_rpow hp (α * v t)).comp_hasDerivWithinAt t
        ((hv.1 t ht).hasDerivWithinAt.const_mul α)
  have h2 : HasDerivWithinAt
      (fun s ↦ |P s * signedPower p (derivWithin v I s)| ^ (p / (p - 1)))
      (p / (p - 1) * signedPower (p / (p - 1)) (P t * signedPower p (derivWithin v I t)) *
        (-lam * q t * signedPower p (v t)))
      I t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_abs_rpow (conj_gt_one hp)
        (P t * signedPower p (derivWithin v I t))).comp_hasDerivWithinAt t (hv.2 t ht)
  refine (h1.add h2).congr_deriv ?_
  rw [signedPower_mul, signedPower_of_nonneg hp hα.le, signedPower_mul,
    signedPower_conj_signedPower hp]
  have halg : p * (α ^ (p - 1) * signedPower p (v t)) * (α * derivWithin v I t) +
      p / (p - 1) * (signedPower (p / (p - 1)) (P t) * derivWithin v I t) *
        (-lam * q t * signedPower p (v t)) =
      p * (α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)) *
        signedPower p (v t) * derivWithin v I t +
      p * (α ^ (p - 1) * α - α ^ p) * signedPower p (v t) * derivWithin v I t := by
    field_simp [hp1.ne']
    ring
  rw [halg, show α ^ (p - 1) * α = α ^ p by rw [← rpow_add_one hα.ne']; congr 1; ring,
    sub_self, mul_zero, zero_mul, zero_mul, add_zero]

/-- **Normalized quasi-derivative energy derivative identity** when `(p - 1) * α ^ p = lam`. -/
theorem hasDerivWithinAt_halfLinearWeightEnergy_of_eq {p α lam : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) {P q : ℝ → ℝ} {I : Set ℝ} {v : ℝ → ℝ}
    (hv : IsHalfLinearWeightSolOn p lam P q I v) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt
      (fun s ↦ |α * v s| ^ p + |P s * signedPower p (derivWithin v I s)| ^ (p / (p - 1)))
      (p / (p - 1) * lam * (1 - q t * signedPower (p / (p - 1)) (P t)) *
        signedPower p (v t) * derivWithin v I t)
      I t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine (hasDerivWithinAt_halfLinearWeightEnergy hp hα hv ht).congr_deriv ?_
  have hαp : α ^ p = lam / (p - 1) := by
    rw [← hlam]
    field_simp [hp1.ne']
  rw [hαp]
  field_simp [hp1.ne']

/-- **Pointwise Young-type Grönwall bound for the quasi-derivative energy derivative** on `Icc a b`.
-/
theorem abs_deriv_halfLinearWeightEnergy_le {p α lam a b MP mP Mq : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hmP : 0 < mP) {P q : ℝ → ℝ} {v : ℝ → ℝ} (ht_ne : ∀ t ∈ Icc a b, P t ≠ 0)
    (hMP : ∀ t ∈ Icc a b, |P t| ≤ MP) (hmP_le : ∀ t ∈ Icc a b, mP ≤ |P t|)
    (hMq : ∀ t ∈ Icc a b, |q t| ≤ Mq) {t : ℝ} (ht : t ∈ Icc a b) :
    |p * (α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)) *
        signedPower p (v t) * derivWithin v (Icc a b) t| ≤
      p * (α ^ p + |lam| / (p - 1) * Mq * MP ^ (1 / (p - 1))) *
        α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) *
        (|α * v t| ^ p +
          |P t * signedPower p (derivWithin v (Icc a b) t)| ^ (p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : p / (p - 1) - 1 = 1 / (p - 1) := by
    field_simp [hp1.ne']
    ring
  have hMP_nonneg : 0 ≤ MP := (abs_nonneg (P t)).trans (hMP t ht)
  have hMq_nonneg : 0 ≤ Mq := (abs_nonneg (q t)).trans (hMq t ht)
  have hcoeff_bd : |α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)| ≤
      α ^ p + |lam| / (p - 1) * Mq * MP ^ (1 / (p - 1)) := by
    have hspP : |signedPower (p / (p - 1)) (P t)| ≤ MP ^ (1 / (p - 1)) := by
      rw [abs_signedPower (conj_gt_one hp), hq1]
      exact rpow_le_rpow (abs_nonneg _) (hMP t ht) (one_div_pos.mpr hp1).le
    have hprod : |lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)| ≤
        |lam| / (p - 1) * Mq * MP ^ (1 / (p - 1)) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hp1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMq t ht) (div_nonneg (abs_nonneg _) hp1.le))
        hspP (abs_nonneg _) (mul_nonneg (div_nonneg (abs_nonneg _) hp1.le) hMq_nonneg)
    have htri := abs_sub (α ^ p) (lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t))
    rw [abs_of_pos (rpow_pos_of_pos hα p)] at htri
    linarith
  set u : ℝ := |α * v t|
  set z : ℝ := |P t * signedPower p (derivWithin v (Icc a b) t)|
  have hu_nonneg : 0 ≤ u := abs_nonneg _
  have hz_nonneg : 0 ≤ z := abs_nonneg _
  have hsp_v : |signedPower p (v t)| = α ^ (-(p - 1)) * u ^ (p - 1) := by
    dsimp only [u]
    rw [abs_mul, abs_of_pos hα, mul_rpow hα.le (abs_nonneg _), abs_signedPower hp,
      rpow_neg hα.le, ← mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hα (p - 1)).ne', one_mul]
  have hdv : |derivWithin v (Icc a b) t| ≤ mP ^ (-(1 / (p - 1))) * z ^ (1 / (p - 1)) := by
    have hz_eq : z = |P t| * |derivWithin v (Icc a b) t| ^ (p - 1) := by
      dsimp only [z]
      rw [abs_mul, abs_signedPower hp]
    have hdv_pow : |derivWithin v (Icc a b) t| ^ (p - 1) ≤ z / mP := by
      rw [hz_eq, le_div_iff₀ hmP]
      calc |derivWithin v (Icc a b) t| ^ (p - 1) * mP
          ≤ |derivWithin v (Icc a b) t| ^ (p - 1) * |P t| :=
            mul_le_mul_of_nonneg_left (hmP_le t ht) (rpow_nonneg (abs_nonneg _) _)
        _ = |P t| * |derivWithin v (Icc a b) t| ^ (p - 1) := mul_comm _ _
    have hpow := rpow_le_rpow (rpow_nonneg (abs_nonneg _) _) hdv_pow (one_div_pos.mpr hp1).le
    rw [← rpow_mul (abs_nonneg _), mul_one_div_cancel hp1.ne', rpow_one,
      div_rpow hz_nonneg hmP.le, div_eq_mul_inv, ← rpow_neg hmP.le, mul_comm] at hpow
    exact hpow
  have hyoung : u ^ (p - 1) * z ^ (1 / (p - 1)) ≤ u ^ p + z ^ (p / (p - 1)) := by
    have hw1 : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
    have hw2 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
    have hwsum : (p - 1) / p + 1 / p = 1 := by
      field_simp [hp0.ne']
      ring
    have hamgm := geom_mean_le_arith_mean2_weighted hw1 hw2
      (rpow_nonneg hu_nonneg p) (rpow_nonneg hz_nonneg (p / (p - 1))) hwsum
    rw [← rpow_mul hu_nonneg, ← rpow_mul hz_nonneg,
      show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne'],
      show p / (p - 1) * (1 / p) = 1 / (p - 1) by field_simp [hp0.ne', hp1.ne']] at hamgm
    have hw1_le : (p - 1) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
    have hw2_le : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
    calc u ^ (p - 1) * z ^ (1 / (p - 1))
        ≤ (p - 1) / p * u ^ p + 1 / p * z ^ (p / (p - 1)) := hamgm
      _ ≤ 1 * u ^ p + 1 * z ^ (p / (p - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hw1_le (rpow_nonneg hu_nonneg _))
            (mul_le_mul_of_nonneg_right hw2_le (rpow_nonneg hz_nonneg _))
      _ = u ^ p + z ^ (p / (p - 1)) := by rw [one_mul, one_mul]
  have hprod_bd : |signedPower p (v t) * derivWithin v (Icc a b) t| ≤
      α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) * (u ^ p + z ^ (p / (p - 1))) := by
    rw [abs_mul, hsp_v]
    calc α ^ (-(p - 1)) * u ^ (p - 1) * |derivWithin v (Icc a b) t|
        ≤ α ^ (-(p - 1)) * u ^ (p - 1) * (mP ^ (-(1 / (p - 1))) * z ^ (1 / (p - 1))) :=
          mul_le_mul_of_nonneg_left hdv
            (mul_nonneg (rpow_nonneg hα.le _) (rpow_nonneg hu_nonneg _))
      _ = α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) * (u ^ (p - 1) * z ^ (1 / (p - 1))) := by ring
      _ ≤ α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) * (u ^ p + z ^ (p / (p - 1))) :=
          mul_le_mul_of_nonneg_left hyoung
            (mul_nonneg (rpow_nonneg hα.le _) (rpow_nonneg hmP.le _))
  have hPt_ne : P t ≠ 0 := ht_ne t ht
  rw [show p * (α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)) *
        signedPower p (v t) * derivWithin v (Icc a b) t =
      (p * (α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t))) *
        (signedPower p (v t) * derivWithin v (Icc a b) t) by ring,
    abs_mul, abs_mul p, abs_of_pos hp0]
  calc p * |α ^ p - lam / (p - 1) * q t * signedPower (p / (p - 1)) (P t)| *
        |signedPower p (v t) * derivWithin v (Icc a b) t|
      ≤ p * (α ^ p + |lam| / (p - 1) * Mq * MP ^ (1 / (p - 1))) *
          (α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) * (u ^ p + z ^ (p / (p - 1)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_bd hp0.le) hprod_bd (abs_nonneg _)
          (mul_nonneg hp0.le (by positivity))
    _ = p * (α ^ p + |lam| / (p - 1) * Mq * MP ^ (1 / (p - 1))) *
          α ^ (-(p - 1)) * mP ^ (-(1 / (p - 1))) * (u ^ p + z ^ (p / (p - 1))) := by
        have := hPt_ne
        ring

/-- **Cauchy zero-uniqueness on `[a, b]` without differentiating `P`:** if $p > 1$, $P, q$ are
continuous on $[a, b]$ with $P(t) \neq 0$ on $[a, b]$, and $v$ solves
`ODE.IsHalfLinearWeightSolOn p lam P q (Icc a b) v` with $v(t_0) = 0$ and
$v'(t_0) = 0$ at some $t_0 \in [a, b]$, then $v \equiv 0$ and $v' \equiv 0$ on $[a, b]$. -/
theorem eq_zero_on_Icc_of_isHalfLinearWeightSolOn {p lam a b t₀ : ℝ} {P q v : ℝ → ℝ}
    (hp : 1 < p) (hP_cont : ContinuousOn P (Icc a b)) (hq_cont : ContinuousOn q (Icc a b))
    (hP_ne : ∀ t ∈ Icc a b, P t ≠ 0) (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v)
    (ht₀ : t₀ ∈ Icc a b) (hv0 : v t₀ = 0) (hv'0 : derivWithin v (Icc a b) t₀ = 0) :
    ∀ t ∈ Icc a b, v t = 0 ∧ derivWithin v (Icc a b) t = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := zero_lt_one.trans (conj_gt_one hp)
  obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  obtain ⟨t_min, ht_min, hmP_isMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩ hP_cont.abs
  set mP : ℝ := |P t_min|
  have hmP_pos : 0 < mP := abs_pos.mpr (hP_ne t_min ht_min)
  let E : ℝ → ℝ := fun s ↦
    |1 * v s| ^ p + |P s * signedPower p (derivWithin v (Icc a b) s)| ^ (p / (p - 1))
  let E' : ℝ → ℝ := fun s ↦
    p * (1 ^ p - lam / (p - 1) * q s * signedPower (p / (p - 1)) (P s)) *
      signedPower p (v s) * derivWithin v (Icc a b) s
  let K : ℝ := p * (1 ^ p + |lam| / (p - 1) * max Mq 0 * (max MP 0) ^ (1 / (p - 1))) *
    (1 : ℝ) ^ (-(p - 1)) * mP ^ (-(1 / (p - 1)))
  have hE0 : ∀ t ∈ Icc a b, E t = 0 :=
    TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (f := E) (f' := E') (K := K)
      (fun t ht ↦ hasDerivWithinAt_halfLinearWeightEnergy hp zero_lt_one hv ht)
      (fun t ht ↦ by
        have hEnn : 0 ≤ E t :=
          add_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hEnn]
        exact abs_deriv_halfLinearWeightEnergy_le hp zero_lt_one hmP_pos hP_ne
          (fun s hs ↦ (by simpa [Real.norm_eq_abs] using hMP s hs : |P s| ≤ MP).trans
            (le_max_left _ _))
          (fun s hs ↦ hmP_isMin hs)
          (fun s hs ↦ (by simpa [Real.norm_eq_abs] using hMq s hs : |q s| ≤ Mq).trans
            (le_max_left _ _))
          ht)
      ht₀
      (by simp [E, hv0, hv'0, signedPower_zero, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne'])
  intro t ht
  have hEt := hE0 t ht
  have h1 : |1 * v t| ^ p = 0 :=
    le_antisymm (by linarith [rpow_nonneg (abs_nonneg (P t * signedPower p
      (derivWithin v (Icc a b) t))) (p / (p - 1)), hEt]) (rpow_nonneg (abs_nonneg _) _)
  have h2 : |P t * signedPower p (derivWithin v (Icc a b) t)| ^ (p / (p - 1)) = 0 :=
    le_antisymm (by linarith [rpow_nonneg (abs_nonneg (1 * v t)) p, hEt])
      (rpow_nonneg (abs_nonneg _) _)
  have hv_zero : v t = 0 := by
    simpa only [one_mul] using abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp0.ne').mp h1)
  have hflux_zero : P t * signedPower p (derivWithin v (Icc a b) t) = 0 :=
    abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hq0.ne').mp h2)
  have hdv_zero : derivWithin v (Icc a b) t = 0 :=
    (signedPower_eq_zero_iff p _).mp ((mul_eq_zero.mp hflux_zero).resolve_left (hP_ne t ht))
  exact ⟨hv_zero, hdv_zero⟩

/-- **Zero simplicity on `[a, b]`:** if $v$ is a nontrivial `ODE.IsHalfLinearWeightSolOn` on
$[a, b]$ with $P, q$ continuous and $P \neq 0$ on $[a, b]$, then $v(t_0) = 0$ implies
$v'(t_0) \neq 0$. -/
theorem IsHalfLinearWeightSolOn.derivWithin_ne_zero_of_eq_zero {p lam a b t₀ : ℝ}
    {P q v : ℝ → ℝ} (hp : 1 < p) (hP_cont : ContinuousOn P (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b)) (hP_ne : ∀ t ∈ Icc a b, P t ≠ 0)
    (hv : IsHalfLinearWeightSolOn p lam P q (Icc a b) v) (hnontriv : ∃ t ∈ Icc a b, v t ≠ 0)
    (ht₀ : t₀ ∈ Icc a b) (hv0 : v t₀ = 0) :
    derivWithin v (Icc a b) t₀ ≠ 0 := by
  intro hv'0
  obtain ⟨t, ht, hvt⟩ := hnontriv
  exact hvt (eq_zero_on_Icc_of_isHalfLinearWeightSolOn hp hP_cont hq_cont hP_ne hv ht₀ hv0 hv'0
    t ht).1

end EnergyAndIBP

/-! ### Section 3: Constant-Weight `sinP` Eigenfunctions and Witnesses -/

section ConstantWeightAndWitnesses

/-- **Constant-weight Dirichlet eigenfunctions:** for $p > 1$, $a < b$, and $k \in \mathbb{N}$,
$v(t) = \sin_p(k\,\pi_p\,(t - a)/(b - a))$ solves
`ODE.IsHalfLinearWeightSolOn p ((k * Real.zhangPiP p / (b - a)) ^ p) 1 1 (Icc a b) v`, vanishes
at $a$ and $b$, and for $0 < k$ has exact interior zeros $a + m(b - a)/k$ for $1 \le m < k$. -/
theorem isHalfLinearWeightSolOn_sinP {p a b : ℝ} (hp : 1 < p) (hab : a < b) (k : ℕ) :
    let v : ℝ → ℝ := fun t ↦ sinP p (k * piP p * (t - a) / (b - a))
    IsHalfLinearWeightSolOn p ((k * zhangPiP p / (b - a)) ^ p)
      (fun _ ↦ 1) (fun _ ↦ 1) (Icc a b) v ∧
    v a = 0 ∧ v b = 0 ∧
    (0 < k → ∀ t ∈ Ioo a b,
      (v t = 0 ↔ ∃ m : ℤ, 1 ≤ m ∧ m < (k : ℤ) ∧ t = a + m * (b - a) / k)) := by
  intro v
  have hT : 0 < piP p := piP_pos hp
  have hba : 0 < b - a := sub_pos.mpr hab
  let c : ℝ := (k : ℝ) * piP p / (b - a)
  have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le) hba.le
  have hθ : ∀ t : ℝ, (k : ℝ) * piP p * (t - a) / (b - a) = c * (t - a) := fun t ↦ by
    dsimp only [c]
    ring
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (c * cosP p (c * (t - a))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - a)) c t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul c
    refine ((hasDerivAt_sinP hp (c * (t - a))).comp t hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv (mul_comm _ _)
    dsimp only [v, Function.comp_apply]
    rw [hθ s]
  have hdv : ∀ s ∈ Icc a b, derivWithin v (Icc a b) s = c * cosP p (c * (s - a)) := fun s hs ↦
    (hv_deriv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs)
  have hlam : (p - 1) * (signedPower p c * c) = ((k : ℝ) * zhangPiP p / (b - a)) ^ p := by
    rw [signedPower_mul_self hp c, abs_of_nonneg hc_nonneg]
    dsimp only [c]
    rw [div_rpow (mul_nonneg (Nat.cast_nonneg k) hT.le) hba.le, ← mul_div_assoc,
      rpow_p_mul_sub_one_piP hp (Nat.cast_nonneg k),
      ← div_rpow (mul_nonneg (Nat.cast_nonneg k) (zhangPiP_pos hp).le) hba.le]
  have hsol : IsHalfLinearWeightSolOn p (((k : ℝ) * zhangPiP p / (b - a)) ^ p)
      (fun _ ↦ 1) (fun _ ↦ 1) (Icc a b) v := by
    refine ⟨fun t _ ↦ (hv_deriv t).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    have hfun : EqOn (fun s ↦ (1 : ℝ) * signedPower p (derivWithin v (Icc a b) s))
        (fun s ↦ signedPower p c * signedPower p (cosP p (c * (s - a)))) (Icc a b) := by
      intro s hs
      dsimp only
      rw [one_mul, hdv s hs, signedPower_mul]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - a)) c t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul c
    have hcos_d := ((hasDerivAt_signedPower_cosP hp (c * (t - a))).comp t hlin).const_mul
      (signedPower p c)
    refine (hcos_d.hasDerivWithinAt.congr hfun (hfun ht)).congr_deriv ?_
    dsimp only [v]
    rw [hθ t]
    calc signedPower p c * (-(p - 1) * signedPower p (sinP p (c * (t - a))) * c)
        = -((p - 1) * (signedPower p c * c)) * signedPower p (sinP p (c * (t - a))) := by ring
      _ = -((k : ℝ) * zhangPiP p / (b - a)) ^ p * 1 *
            signedPower p (sinP p (c * (t - a))) := by rw [hlam]; ring
  have hva : v a = 0 := by
    dsimp only [v]
    rw [sub_self, mul_zero, zero_div, sinP_zero hp]
  have hvb : v b = 0 := by
    dsimp only [v]
    rw [mul_div_cancel_right₀ _ hba.ne']
    exact (sinP_eq_zero_iff hp).mpr ⟨(k : ℤ), by push_cast; rfl⟩
  refine ⟨hsol, hva, hvb, fun hk t ht ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp only [v]
  rw [sinP_eq_zero_iff hp]
  constructor
  · rintro ⟨m, hm⟩
    have hm_eq : (k : ℝ) * (t - a) / (b - a) = m := by
      have hmul : (k : ℝ) * (t - a) / (b - a) * piP p = m * piP p := by
        linarith [show (k : ℝ) * piP p * (t - a) / (b - a) =
          (k : ℝ) * (t - a) / (b - a) * piP p by ring]
      exact mul_right_cancel₀ hT.ne' hmul
    have ht_eq : t = a + m * (b - a) / k := by
      field_simp [hba.ne', hk_pos.ne'] at hm_eq ⊢
      linarith
    have hm_gt0 : (0 : ℝ) < m := by
      rw [← hm_eq]
      exact div_pos (mul_pos hk_pos (sub_pos.mpr ht.1)) hba
    have hm_lt_k : (m : ℝ) < k := by
      rw [← hm_eq, div_lt_iff₀ hba]
      have htb : t - a < b - a := by linarith [ht.2]
      nlinarith
    have hm1 : 1 ≤ m := by exact_mod_cast (by exact_mod_cast hm_gt0 : (0 : ℤ) < m)
    have hmk : m < (k : ℤ) := by exact_mod_cast hm_lt_k
    exact ⟨m, hm1, hmk, ht_eq⟩
  · rintro ⟨m, _, _, rfl⟩
    refine ⟨m, ?_⟩
    field_simp [hba.ne', hk_pos.ne']
    ring

/-- **Exact interior zero cardinality of constant-weight `sinP` eigenfunctions:** for $p > 1$,
$a < b$, and $k \ge 1$, the zero set of $t \mapsto \sin_p(k\,\pi_p\,(t - a)/(b - a))$ in $(a, b)$
has cardinality $k - 1$. -/
theorem ncard_zeros_sinP_eigenfunction {p a b : ℝ} (hp : 1 < p) (hab : a < b) {k : ℕ}
    (hk : 0 < k) :
    ({t ∈ Ioo a b | sinP p (k * piP p * (t - a) / (b - a)) = 0}).ncard = k - 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let f : Fin (k - 1) → ℝ := fun m ↦ a + ((m : ℕ) + 1 : ℝ) * (b - a) / k
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hm
    have h1 : (((m₁ : ℕ) + 1 : ℝ)) = ((m₂ : ℕ) + 1 : ℝ) := by
      dsimp only [f] at hm
      have hm' : ((m₁ : ℕ) + 1 : ℝ) * (b - a) / k = ((m₂ : ℕ) + 1 : ℝ) * (b - a) / k := by
        linarith
      field_simp [hba.ne', hk_pos.ne'] at hm'
      exact hm'
    have h2 : (m₁ : ℕ) = (m₂ : ℕ) := by exact_mod_cast add_right_cancel h1
    exact Fin.ext h2
  have himg : {t ∈ Ioo a b | sinP p (k * piP p * (t - a) / (b - a)) = 0} = f '' univ := by
    have hspec := (isHalfLinearWeightSolOn_sinP hp hab k).2.2.2 hk
    ext t
    simp only [Set.mem_ofPred_eq, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨ht_mem, htz⟩
      obtain ⟨m, hm1, hmk, rfl⟩ := (hspec t ht_mem).mp htz
      have hm_nat : (m - 1).toNat < k - 1 := by omega
      refine ⟨⟨(m - 1).toNat, hm_nat⟩, ?_⟩
      dsimp only [f]
      have hcast : (((m - 1).toNat : ℝ) + 1) = (m : ℝ) := by
        have h1 : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast show ((m - 1).toNat : ℤ) + 1 = m by omega
      rw [hcast]
    · rintro ⟨m, rfl⟩
      have hm_lt : (m : ℕ) + 1 < k := by omega
      have hmem : f m ∈ Ioo a b := by
        dsimp only [f]
        have h1 : (0 : ℝ) < ((m : ℕ) + 1 : ℝ) := by positivity
        have h2 : ((m : ℕ) + 1 : ℝ) < k := by exact_mod_cast hm_lt
        refine ⟨lt_add_of_pos_right a (by positivity), ?_⟩
        rw [add_comm a, ← lt_sub_iff_add_lt, div_lt_iff₀ hk_pos]
        nlinarith
      refine ⟨hmem, (hspec (f m) hmem).mpr ⟨((m : ℕ) + 1 : ℤ), by omega, by omega, ?_⟩⟩
      dsimp only [f]
      push_cast
      rfl
  rw [himg, Set.ncard_image_of_injective univ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Positive witness: for every $p > 1$ and $a < b$, the fundamental `sinP` mode provides a
nontrivial `ODE.IsHalfLinearWeightSolOn` satisfying the Dirichlet boundary conditions. -/
theorem exists_isHalfLinearWeightSolOn_witness {p a b : ℝ} (hp : 1 < p) (hab : a < b) :
    let lam := (zhangPiP p / (b - a)) ^ p
    ∃ v : ℝ → ℝ, IsHalfLinearWeightSolOn p lam (fun _ ↦ 1) (fun _ ↦ 1) (Icc a b) v ∧
      v a = 0 ∧ v b = 0 ∧ v ((a + b) / 2) = 1 := by
  have h := isHalfLinearWeightSolOn_sinP hp hab 1
  simp only [Nat.cast_one, one_mul] at h
  refine ⟨fun t ↦ sinP p (piP p * (t - a) / (b - a)), h.1, h.2.1, h.2.2.1, ?_⟩
  dsimp only
  rw [show piP p * ((a + b) / 2 - a) / (b - a) = piP p / 2 by
    field_simp [(sub_pos.mpr hab).ne']; ring, sinP_piP_div_two hp]

/-- Negative witnesses showing `ODE.IsHalfLinearWeightSolOn` and `ODE.IsHalfLinearWeightSol`
are nontrivial and that Dirichlet eigenvalues cannot be negative. -/
theorem not_isHalfLinearWeightSolOn_witness :
    ¬ IsHalfLinearWeightSolOn 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (Icc 0 1) (fun _ ↦ 1) ∧
    ¬ IsHalfLinearWeightSol 2 1 (fun _ ↦ 1) (fun _ ↦ 1) univ (fun _ ↦ 1) ∧
    ¬ IsHalfLinearWeightSolOn 2 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (Icc 0 1)
      (fun t ↦ sin (π * t)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd : EqOn (fun s ↦ (1 : ℝ) * signedPower 2 (derivWithin (fun _ ↦ (1 : ℝ)) (Icc 0 1) s))
        (fun _ ↦ (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
      intro s hs
      have hds : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) s = 0 :=
        (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 : ℝ)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s (Ioo_subset_Icc_self hs))
      dsimp only
      rw [hds, signedPower_zero, mul_zero]
    have h1 := (h.2 (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).hasDerivAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
    have h2 : HasDerivAt (fun s ↦ (1 : ℝ) * signedPower 2
        (derivWithin (fun _ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) s)) 0 (1 / 2 : ℝ) :=
      (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
            exact hd hs)
    have huniq := h1.unique h2
    simp [signedPower_two] at huniq
  · have h0 := (h 0 (mem_univ 0)).2
    have h2 : HasDerivAt (fun s ↦ (1 : ℝ) * signedPower 2 (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) 0 0 := by
      simpa only [deriv_const', signedPower_zero, mul_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have huniq := h0.unique h2
    simp [signedPower_two] at huniq
  · have hpos := pos_of_isHalfLinearWeightSolOn_dirichlet (p := 2) (lam := -1) (a := 0) (b := 1)
      one_lt_two zero_lt_one continuousOn_const continuousOn_const
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) h
      (by simp) (by simp) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
        rw [mul_one_div, sin_pi_div_two]; norm_num⟩
    linarith

end ConstantWeightAndWitnesses

end ODE

end
