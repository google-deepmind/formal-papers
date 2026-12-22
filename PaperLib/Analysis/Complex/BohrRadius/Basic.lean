module

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Bounded Analytic Functions, Wiener's Inequality, and the Classical Bohr Radius

Foundational complex-analytic theory for the bounded holomorphic class $\mathcal{B}(\Omega)$ of
maps into the closed unit disc, involutive unit-disc Möbius automorphisms, power-series majorants
$M_f(r) = \sum_{n=0}^{\infty} |a_n| r^n$, Wiener's sharp Taylor coefficient inequality
$|a_n| \le 1 - |a_0|^2$, and the classical Bohr--Riesz--Schur--Wiener theorem showing that the
Bohr radius of the open unit disc `Metric.ball (0 : ℂ) 1` equals $1/3$.

## Main definitions

- `PaperLib.Complex.IsBoundedAnalyticOn`: the class $\mathcal{B}(\Omega)$ of complex differentiable
  maps `f : ℂ → ℂ` on `Ω` mapping `Ω` into `Metric.closedBall (0 : ℂ) 1`.
- `PaperLib.Complex.unitDiscSymmMoebius`, `PaperLib.Complex.unitDiscMoebiusReal`: involutive
  unit-disc Möbius automorphisms $z \mapsto (a - z)/(1 - \overline{a} z)$ and their real-center
  specialization, together with Taylor series and coefficient norms.
- `PaperLib.Complex.majorantSeries`, `PaperLib.Complex.bohrRadius`: the Bohr majorant series
  $M_f(r) = \sum_{n=0}^{\infty} |a_n(f)| r^n$ and the domain Bohr radius $R_{\Omega}$.

## Main results

- `PaperLib.Complex.IsBoundedAnalyticOn.norm_taylorCoeffZero_le_one`,
  `PaperLib.Complex.IsBoundedAnalyticOn.norm_taylorCoeffZero_le_one_sub_norm_sq`,
  `PaperLib.Complex.IsBoundedAnalyticOn.norm_taylorCoeffZero_le_of_vanish_lt`: Wiener's sharp
  coefficient estimates on `Metric.ball (0 : ℂ) 1` and their higher-order vanishing extension.
- `PaperLib.Complex.IsBoundedAnalyticOn.majorantSeries_le_one`,
  `PaperLib.Complex.exists_isBoundedAnalyticOn_unitDisc_one_lt_majorantSeries`,
  `PaperLib.Complex.bohrRadius_unitDisc`: the Bohr--Riesz--Schur--Wiener theorem
  $R_{\mathbb{D}} = 1/3$.

## References

- H. Bohr, *A Theorem Concerning Power Series*, Proc. London Math. Soc. (2) **13** (1914), 1–5,
  DOI `10.1112/plms/s2-13.1.1`.
- V. I. Paulsen, G. Popescu, and D. Singh, *On Bohr's Inequality*, Proc. London Math. Soc. (3)
  **85** (2002), 493–512, DOI `10.1112/s0024611502013692`.
- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007, DOI `10.1007/0-387-49763-3`.
- A. Defant, D. García, M. Maestre, and P. Sevilla-Peris, *Dirichlet Series and Holomorphic
  Functions in High Dimensions*, Cambridge University Press, 2019, DOI `10.1017/9781108691611`.
* Vasudevarao Allu, Nirupam Ghosh, *Bohr type inequality for {C}es\'{a}ro and {B}ernardi
  integral operator on simply connected domain*, arXiv:2106.10735 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace PaperLib.Complex

open _root_.Complex

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)

private lemma differentiableOn_ball_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have hp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [eball_zero_one_eq_ball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← eball_zero_one_eq_ball]
  exact hp.analyticOnNhd.differentiableOn

/-! ### Bounded analytic class $\mathcal{B}(\Omega)$ -/

/-- The bounded analytic class $\mathcal{B}(\Omega)$: functions `f : ℂ → ℂ` that are complex
differentiable on `Ω` and map `Ω` into the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
def IsBoundedAnalyticOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall 0 1)

/-- Definitional unfolding of `PaperLib.Complex.IsBoundedAnalyticOn`. -/
theorem isBoundedAnalyticOn_def {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsBoundedAnalyticOn Ω f ↔
      DifferentiableOn ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall 0 1) := by
  rfl

@[simp, grind =]
theorem isBoundedAnalyticOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsBoundedAnalyticOn Ω f ↔
      DifferentiableOn ℂ f Ω ∧ Set.MapsTo f Ω (Metric.closedBall 0 1) := by
  rfl

/-- Every `f` satisfying `PaperLib.Complex.IsBoundedAnalyticOn Ω f` is complex differentiable on
`Ω`. -/
theorem IsBoundedAnalyticOn.differentiableOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) : DifferentiableOn ℂ f Ω :=
  hf.1

/-- Every `f` satisfying `PaperLib.Complex.IsBoundedAnalyticOn Ω f` maps `Ω` into the closed unit
disc. -/
theorem IsBoundedAnalyticOn.mapsTo {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) : Set.MapsTo f Ω (Metric.closedBall 0 1) :=
  hf.2

/-- Pointwise norm bound `‖f z‖ ≤ 1` for `f` satisfying `PaperLib.Complex.IsBoundedAnalyticOn Ω f`.
-/
theorem IsBoundedAnalyticOn.norm_le_one {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (hf.2 hz)

/-- Domain restriction for `PaperLib.Complex.IsBoundedAnalyticOn`. -/
theorem IsBoundedAnalyticOn.mono {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) : IsBoundedAnalyticOn Ω₁ f :=
  ⟨hf.1.mono hsub, hf.2.mono_left hsub⟩

/-- Precomposition of a bounded analytic map on `Ω₂` with a holomorphic map `g : Ω₁ → Ω₂`. -/
theorem IsBoundedAnalyticOn.comp_mapsTo {Ω₁ Ω₂ : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω₂ f) (hg : DifferentiableOn ℂ g Ω₁)
    (hmaps : Set.MapsTo g Ω₁ Ω₂) : IsBoundedAnalyticOn Ω₁ (f ∘ g) :=
  ⟨hf.1.comp hg hmaps, hf.2.comp hmaps⟩

/-- Any constant function of norm at most `1` belongs to `PaperLib.Complex.IsBoundedAnalyticOn Ω`.
-/
theorem isBoundedAnalyticOn_const (Ω : Set ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBoundedAnalyticOn Ω (Function.const ℂ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ mem_closedBall_zero_iff.mpr hc⟩

/-- The constant function `2` does not belong to `PaperLib.Complex.IsBoundedAnalyticOn (Metric.ball
0 1)`. -/
theorem not_isBoundedAnalyticOn_unitDisc_const_two :
    ¬ IsBoundedAnalyticOn (Metric.ball 0 1) (Function.const ℂ 2) := by
  intro hf
  have h := hf.norm_le_one (mem_ball_self one_pos)
  norm_num at h

/-! ### Involutive unit-disc Möbius automorphisms -/

/-- The symmetric (involutive) unit-disc Möbius map $\varphi_a(z) = (a - z) / (1 - \overline{a} z)$
exchanging `0` and `a`. -/
noncomputable def unitDiscSymmMoebius (a z : ℂ) : ℂ :=
  (a - z) / (1 - starRingEnd ℂ a * z)

/-- Definitional formula for `PaperLib.Complex.unitDiscSymmMoebius`. -/
theorem unitDiscSymmMoebius_def (a : ℂ) :
    unitDiscSymmMoebius a = fun z ↦ (a - z) / (1 - starRingEnd ℂ a * z) := by
  rfl

@[simp, grind =]
theorem unitDiscSymmMoebius_apply (a z : ℂ) :
    unitDiscSymmMoebius a z = (a - z) / (1 - starRingEnd ℂ a * z) := by
  rfl

/-- Real-center unit-disc Möbius map $\varphi_a(z) = (a - z) / (1 - a z)$ for $a \in \mathbb{R}$. -/
noncomputable def unitDiscMoebiusReal (a : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) - z) / (1 - (a : ℂ) * z)

/-- Definitional formula for `PaperLib.Complex.unitDiscMoebiusReal`. -/
theorem unitDiscMoebiusReal_def (a : ℝ) :
    unitDiscMoebiusReal a = fun z ↦ ((a : ℂ) - z) / (1 - (a : ℂ) * z) := by
  rfl

@[simp, grind =]
theorem unitDiscMoebiusReal_apply (a : ℝ) (z : ℂ) :
    unitDiscMoebiusReal a z = ((a : ℂ) - z) / (1 - (a : ℂ) * z) := by
  rfl

/-- `PaperLib.Complex.unitDiscMoebiusReal` is the specialization of
`PaperLib.Complex.unitDiscSymmMoebius` to real centers. -/
theorem unitDiscMoebiusReal_eq_unitDiscSymmMoebius (a : ℝ) :
    unitDiscMoebiusReal a = unitDiscSymmMoebius (a : ℂ) := by
  ext z
  simp only [unitDiscMoebiusReal_apply, unitDiscSymmMoebius_apply, conj_ofReal]

private lemma mapsTo_unitDiscSymmMoebius_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (unitDiscSymmMoebius a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro z hz
  have hmem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz
  rw [mem_ball_zero_iff] at hmem ⊢
  have heq : unitDiscSymmMoebius a z = -((z - a) / (1 - starRingEnd ℂ a * z)) := by
    rw [unitDiscSymmMoebius_apply]
    ring
  rw [heq, norm_neg]
  exact hmem

private lemma unitDiscSymmMoebius_involutive_on_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Set.LeftInvOn (unitDiscSymmMoebius a) (unitDiscSymmMoebius a) (Metric.ball 0 1) := by
  intro z hz
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_le ha
  have hnorm : 1 - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  simp only [unitDiscSymmMoebius_apply]
  have hd : starRingEnd ℂ a * ((a - z) / (1 - starRingEnd ℂ a * z)) * (1 - starRingEnd ℂ a * z) =
      starRingEnd ℂ a * (a - z) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden]
  have hden₂ : 1 - starRingEnd ℂ a * ((a - z) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [eq_div_iff hden, sub_mul, one_mul, hd]
    ring
  have hnum₂ : a - (a - z) / (1 - starRingEnd ℂ a * z) =
      z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hden₂, hnum₂, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ z hnorm]

/-- For `‖a‖ < 1`, the symmetric Möbius map `PaperLib.Complex.unitDiscSymmMoebius a` is a bijection
from the open unit disc onto itself. -/
theorem bijOn_unitDiscSymmMoebius_unitDisc {a : ℂ} (ha : ‖a‖ < 1) :
    Set.BijOn (unitDiscSymmMoebius a) (Metric.ball 0 1) (Metric.ball 0 1) :=
  Set.InvOn.bijOn
    ⟨unitDiscSymmMoebius_involutive_on_ball ha, unitDiscSymmMoebius_involutive_on_ball ha⟩
    (mapsTo_unitDiscSymmMoebius_ball ha) (mapsTo_unitDiscSymmMoebius_ball ha)

/-- For `‖a‖ < 1`, `PaperLib.Complex.unitDiscSymmMoebius a` belongs to
`PaperLib.Complex.IsBoundedAnalyticOn (Metric.ball 0 1)`. -/
theorem isBoundedAnalyticOn_unitDiscSymmMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    IsBoundedAnalyticOn (Metric.ball 0 1) (unitDiscSymmMoebius a) := by
  refine ⟨?_, (mapsTo_unitDiscSymmMoebius_ball ha).mono_right Metric.ball_subset_closedBall⟩
  exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha).neg.congr fun z _ ↦ by
    rw [unitDiscSymmMoebius_apply, Pi.neg_apply]
    ring

/-- For `|a| < 1`, `PaperLib.Complex.unitDiscMoebiusReal a` belongs to
`PaperLib.Complex.IsBoundedAnalyticOn (Metric.ball 0 1)`. -/
theorem isBoundedAnalyticOn_unitDiscMoebiusReal {a : ℝ} (ha : |a| < 1) :
    IsBoundedAnalyticOn (Metric.ball 0 1) (unitDiscMoebiusReal a) := by
  rw [unitDiscMoebiusReal_eq_unitDiscSymmMoebius]
  exact isBoundedAnalyticOn_unitDiscSymmMoebius (by simpa [norm_real] using ha)

/-- Convergent Taylor expansion of `PaperLib.Complex.unitDiscMoebiusReal a` on `Metric.ball (0 : ℂ)
1` for `|a| < 1`: $\varphi_a(z) = a - \sum_{n=1}^{\infty} (1 - a^2) a^{n-1} z^n$. -/
theorem hasSum_unitDiscMoebiusReal {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then (a : ℂ) else -(((1 - a ^ 2) * a ^ (n - 1) : ℝ) : ℂ)) * z ^ n)
      (unitDiscMoebiusReal a z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have haz_lt : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc |a| * ‖z‖ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hz_lt.le (abs_nonneg a)
      _ = |a| := mul_one |a|
      _ < 1 := ha
  have hden : 1 - (a : ℂ) * z ≠ 0 := by
    intro h0
    have h1 : ‖(1 : ℂ)‖ = ‖(a : ℂ) * z‖ := congrArg norm (sub_eq_zero.mp h0)
    simp only [norm_one] at h1
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one haz_lt).mul_left (-((1 - a ^ 2 : ℝ) : ℂ) * z)
  have hval : -((1 - a ^ 2 : ℝ) : ℂ) * z * (1 - (a : ℂ) * z)⁻¹ =
      unitDiscMoebiusReal a z - (a : ℂ) := by
    rw [unitDiscMoebiusReal_apply, div_eq_mul_inv]
    push_cast
    field_simp [hden]
    ring
  rw [hval] at hgeom
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one]
  simpa only [ ↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel] using hgeom.congr_fun fun n ↦ by
      push_cast
      rw [mul_pow, pow_succ]
      ring

/-- The `0`-th Taylor coefficient of `PaperLib.Complex.unitDiscMoebiusReal a` at `0` equals `a`. -/
theorem taylorCoeffZero_unitDiscMoebiusReal_zero (a : ℝ) :
    taylorCoeffZero (unitDiscMoebiusReal a) 0 = a := by
  simp [taylorCoeffZero_zero, unitDiscMoebiusReal_apply]

/-- For `|a| < 1`, the `(n + 1)`-th Taylor coefficient of `PaperLib.Complex.unitDiscMoebiusReal a`
at `0` equals `-(1 - a ^ 2) * a ^ n`. -/
@[simp]
theorem taylorCoeffZero_unitDiscMoebiusReal_succ {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    taylorCoeffZero (unitDiscMoebiusReal a) (n + 1) = -(((1 - a ^ 2) * a ^ n : ℝ) : ℂ) := by
  have h := taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_unitDiscMoebiusReal ha hz)
    (n + 1)
  simpa using h

/-- For `|a| < 1`, the norm of the `(n + 1)`-th Taylor coefficient of
`PaperLib.Complex.unitDiscMoebiusReal a` equals `(1 - a ^ 2) * |a| ^ n`. -/
theorem norm_taylorCoeffZero_unitDiscMoebiusReal_succ {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    ‖taylorCoeffZero (unitDiscMoebiusReal a) (n + 1)‖ = (1 - a ^ 2) * |a| ^ n := by
  have h1 : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one a).mpr ha).le
  rw [taylorCoeffZero_unitDiscMoebiusReal_succ ha, norm_neg, norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg h1, abs_pow]

/-! ### Bohr majorant series and domain Bohr radius -/

/-- The Bohr majorant series $M_f(r) = \sum_{n=0}^{\infty} |a_n(f)| r^n$ associated with the Taylor
expansion of `f : ℂ → ℂ` at the origin. -/
noncomputable def majorantSeries (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n

/-- Definitional formula for `PaperLib.Complex.majorantSeries`. -/
theorem majorantSeries_def (f : ℂ → ℂ) (r : ℝ) :
    majorantSeries f r = ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n := by
  rfl

@[simp, grind =]
theorem majorantSeries_zero (f : ℂ → ℂ) : majorantSeries f 0 = ‖f 0‖ := by
  rw [majorantSeries_def, tsum_eq_single 0]
  · simp [taylorCoeffZero_zero]
  · intro n hn
    simp [zero_pow hn]

/-- For `0 ≤ r`, the majorant series `PaperLib.Complex.majorantSeries f r` is nonnegative. -/
theorem majorantSeries_nonneg (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ majorantSeries f r := by
  rw [majorantSeries_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `r ∈ [0, 1)`, the majorant series terms
`‖taylorCoeffZero f n‖ * r ^ n` are summable. -/
theorem summable_majorantSeries_term {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  exact (hasSum_taylorCoeffZero_mul_pow hf hmem).summable.norm.congr fun n ↦ by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1]

/-- Triangle-inequality bound `‖f z‖ ≤ majorantSeries f r` for holomorphic `f` on the open unit disc
at any `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`. -/
theorem norm_le_majorantSeries {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : ‖z‖ = r) :
    ‖f z‖ ≤ majorantSeries f r := by
  subst hr
  have hsum := hasSum_taylorCoeffZero_mul_pow hf hz
  rw [← hsum.tsum_eq, majorantSeries_def]
  refine (norm_tsum_le_tsum_norm hsum.summable.norm).trans_eq ?_
  congr 1 with n
  rw [norm_mul, norm_pow]

/-- Explicit evaluation of `HasSum` for the majorant series of `PaperLib.Complex.unitDiscMoebiusReal
a` when `|a| < 1`, `0 ≤ r`, and `|a| * r < 1`. -/
theorem hasSum_norm_taylorCoeffZero_unitDiscMoebiusReal {a r : ℝ} (ha : |a| < 1) (hr₀ : 0 ≤ r)
    (har : |a| * r < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffZero (unitDiscMoebiusReal a) n‖ * r ^ n)
      (|a| + (1 - a ^ 2) * r / (1 - |a| * r)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, taylorCoeffZero_unitDiscMoebiusReal_zero, norm_real, Real.norm_eq_abs,
    pow_zero, mul_one, add_sub_cancel_left]
  have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg (abs_nonneg a) hr₀) har).mul_left
    ((1 - a ^ 2) * r)
  rw [← div_eq_mul_inv] at hgeom
  exact hgeom.congr_fun fun n ↦ by
    rw [norm_taylorCoeffZero_unitDiscMoebiusReal_succ ha, pow_succ, mul_pow]
    ring

/-- Summability of the majorant series of `PaperLib.Complex.unitDiscMoebiusReal a` for `|a| < 1`, `0
≤ r`, and `|a| * r < 1`. -/
theorem summable_norm_taylorCoeffZero_unitDiscMoebiusReal {a r : ℝ} (ha : |a| < 1) (hr₀ : 0 ≤ r)
    (har : |a| * r < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero (unitDiscMoebiusReal a) n‖ * r ^ n) :=
  (hasSum_norm_taylorCoeffZero_unitDiscMoebiusReal ha hr₀ har).summable

/-- Closed-form majorant series of `PaperLib.Complex.unitDiscMoebiusReal a` for `|a| < 1`, `0 ≤ r`,
and `|a| * r < 1`: $M_{\varphi_a}(r) = |a| + (1 - a^2) r / (1 - |a| r)$. -/
theorem majorantSeries_unitDiscMoebiusReal {a r : ℝ} (ha : |a| < 1) (hr₀ : 0 ≤ r)
    (har : |a| * r < 1) :
    majorantSeries (unitDiscMoebiusReal a) r = |a| + (1 - a ^ 2) * r / (1 - |a| * r) :=
  (hasSum_norm_taylorCoeffZero_unitDiscMoebiusReal ha hr₀ har).tsum_eq

/-- The Bohr radius $R_{\Omega}$ of a domain `Ω : Set ℂ`, defined as the supremum of radii
`r ∈ (0, 1)` for which `majorantSeries f r ≤ 1` holds across all `f ∈ ℬ(Ω)`. -/
noncomputable def bohrRadius (Ω : Set ℂ) : ℝ :=
  sSup {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn Ω f → majorantSeries f r ≤ 1}

/-- Definitional formula for `PaperLib.Complex.bohrRadius`. -/
theorem bohrRadius_def (Ω : Set ℂ) :
    bohrRadius Ω =
      sSup {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn Ω f → majorantSeries f r ≤ 1} := by
  rfl

/-- Domain monotonicity of `PaperLib.Complex.bohrRadius`: if `Ω₁ ⊆ Ω₂` and the admissible
Bohr-radius set for `Ω₁` is nonempty, then `bohrRadius Ω₁ ≤ bohrRadius Ω₂`. -/
theorem bohrRadius_mono {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (hne :
      {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn Ω₁ f → majorantSeries f r ≤ 1}.Nonempty) :
    bohrRadius Ω₁ ≤ bohrRadius Ω₂ := by
  rw [bohrRadius_def, bohrRadius_def]
  refine csSup_le_csSup ⟨1, fun r hr ↦ hr.1.2.le⟩ hne fun r hr ↦ ⟨hr.1, fun f hf ↦ ?_⟩
  exact hr.2 f (hf.mono hsub)

/-! ### Wiener's sharp Taylor coefficient inequality -/

private lemma norm_deriv_zero_le_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) :
    ‖deriv f 0‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases lt_or_eq_of_le (hf.norm_le_one h0_mem) with h0_lt | h0_eq
  · have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := by
      intro z₀ hz₀
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hf.norm_le_one hz₀) fun hz₀_eq ↦ ?_
      have hmax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) z₀ :=
        fun z hz ↦ (hf.norm_le_one hz).trans_eq hz₀_eq.symm
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball 0 1).isPreconnected isOpen_ball hf.differentiableOn hz₀ hmax h0_mem
      rw [Function.const_apply] at hconst
      exact h0_lt.ne (congrArg norm hconst |>.trans hz₀_eq)
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf.differentiableOn hmaps h0_mem
    have hden : 0 < 1 - ‖f 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one h0_lt
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp
    exact (div_le_one hden).mp hsp
  · have hmax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) 0 :=
      fun z hz ↦ (hf.norm_le_one hz).trans_eq h0_eq.symm
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hf.differentiableOn h0_mem hmax
    have hderiv : deriv f 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).deriv_eq]
      exact deriv_const 0 (f 0)
    simp [hderiv, h0_eq]

private lemma sum_pow_rootOfUnity_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    let ω : ℂ := Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    ∑ k ∈ Finset.range n, (ω ^ m) ^ k = if n ∣ m then (n : ℂ) else 0 := by
  intro ω
  have hn0_nat : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn0_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0_nat
  have hωn : ω ^ n = 1 := by
    dsimp only [ω]
    rw [← exp_natCast_mul]
    have hexp : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hn0_real]
    rw [hexp, Complex.exp_two_pi_mul_I]
  split_ifs with hdiv
  · obtain ⟨j, rfl⟩ := hdiv
    have h1 : ω ^ (n * j) = 1 := by rw [pow_mul, hωn, one_pow]
    simp [h1]
  · have hne : ω ^ m ≠ 1 := by
      intro h1
      dsimp only [ω] at h1
      rw [← exp_natCast_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmn : (((m : ℝ) / (n : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          ((q : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
        calc (((m : ℝ) / (n : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = (m : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = ((q : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; rfl
      have hmn_eq : (m : ℝ) / (n : ℝ) = (q : ℝ) :=
        ofReal_inj.mp (mul_right_cancel₀ h2piI hmn)
      have hmr : (m : ℝ) = (q : ℝ) * (n : ℝ) := (div_eq_iff hn0_real).mp hmn_eq
      have hq_nonneg : 0 ≤ q := by
        have hqr : 0 ≤ (q : ℝ) := by
          have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          nlinarith [hm_nonneg, hn_pos]
        exact_mod_cast hqr
      lift q to ℕ using hq_nonneg
      simp only [Int.cast_natCast] at hmr
      have hmn_nat : m = n * q := by
        have hcast : (m : ℝ) = ((n * q : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hcast
      exact hdiv ⟨q, hmn_nat⟩
    have hmul := geom_sum_mul (ω ^ m) n
    rw [← pow_mul, mul_comm m n, pow_mul, hωn, one_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma exists_mem_ball_pow_eq {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ n = w := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  refine ⟨w ^ ((n : ℂ)⁻¹), ?_, Complex.cpow_nat_inv_pow w hn0⟩
  rw [mem_ball_zero_iff, Complex.norm_cpow_inv_nat]
  exact Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)
    (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-- **Wiener's coefficient inequality**: for every bounded analytic function
`f ∈ ℬ(Metric.ball 0 1)` and every integer `n ≥ 1`, its `n`-th Taylor coefficient at the origin
satisfies `‖taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem IsBoundedAnalyticOn.norm_taylorCoeffZero_le_one_sub_norm_sq {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn0_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let ω : ℂ := Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let H : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, f (ω ^ k * z)
  have hH_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ taylorCoeffZero f (n * j) * (z ^ n) ^ j) (H z) ∧ ‖H z‖ ≤ 1 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hkz_mem : ∀ k : ℕ, ω ^ k * z ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact hz_lt
    have hH_le : ‖H z‖ ≤ 1 := by
      dsimp only [H]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ k ∈ Finset.range n, f (ω ^ k * z)‖ ≤ n := by
        calc ‖∑ k ∈ Finset.range n, f (ω ^ k * z)‖
            ≤ ∑ k ∈ Finset.range n, ‖f (ω ^ k * z)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ hf.norm_le_one (hkz_mem k)
          _ = n := by simp
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, f (ω ^ k * z)‖
          ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0)
    have havg : HasSum
        (fun m : ℕ ↦ if n ∣ m then taylorCoeffZero f m * z ^ m else 0) (H z) := by
      have hs := (hasSum_sum fun k (_ : k ∈ Finset.range n) ↦
        hasSum_taylorCoeffZero_mul_pow hf.differentiableOn (hkz_mem k)).mul_left (n : ℂ)⁻¹
      refine hs.congr_fun fun m ↦ ?_
      have hterm : ∑ k ∈ Finset.range n, taylorCoeffZero f m * (ω ^ k * z) ^ m =
          taylorCoeffZero f m * z ^ m * ∑ k ∈ Finset.range n, (ω ^ m) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm k m, pow_mul]
        ring
      rw [hterm, sum_pow_rootOfUnity_eq hn m]
      split_ifs
      · field_simp [hn0_c]
      · ring
    have hinj : Function.Injective (fun j : ℕ ↦ n * j) := mul_right_injective₀ hn0
    have hsub : HasSum (fun j : ℕ ↦ taylorCoeffZero f (n * j) * z ^ (n * j)) (H z) := by
      refine ((hinj.hasSum_iff ?_).mpr havg).congr_fun fun j ↦ ?_
      · intro m hm
        split_ifs with hdiv
        · obtain ⟨j, rfl⟩ := hdiv
          exact False.elim (hm ⟨j, rfl⟩)
        · rfl
      · simp
    exact ⟨hsub.congr_fun fun j ↦ by rw [pow_mul], hH_le⟩
  let g : ℂ → ℂ := fun w ↦ ∑' j : ℕ, taylorCoeffZero f (n * j) * w ^ j
  have hg_prop : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ taylorCoeffZero f (n * j) * w ^ j) (g w) ∧ ‖g w‖ ≤ 1 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := exists_mem_ball_pow_eq hn hw
    obtain ⟨hsum_z, hle_z⟩ := hH_sum z hz
    have hgw : g (z ^ n) = H z := hsum_z.tsum_eq
    exact ⟨hgw ▸ hsum_z, hgw.symm ▸ hle_z⟩
  have hg_bdd : IsBoundedAnalyticOn (Metric.ball 0 1) g :=
    ⟨differentiableOn_ball_of_hasSum fun w hw ↦ (hg_prop w hw).1,
      fun w hw ↦ mem_closedBall_zero_iff.mpr (hg_prop w hw).2⟩
  have hg_coeff : ∀ j : ℕ, taylorCoeffZero g j = taylorCoeffZero f (n * j) :=
    taylorCoeffZero_eq_of_hasSum_on_ball fun w hw ↦ (hg_prop w hw).1
  have hg0 : g 0 = f 0 := by
    have h0 := hg_coeff 0
    simpa [taylorCoeffZero_zero] using h0
  have hg1 : deriv g 0 = taylorCoeffZero f n := by
    have h1 := hg_coeff 1
    simpa [taylorCoeffZero_one] using h1
  have hbound := norm_deriv_zero_le_one_sub_norm_sq hg_bdd
  rwa [hg0, hg1] at hbound

/-- Cauchy--Wiener coefficient bound `‖taylorCoeffZero f n‖ ≤ 1` for every `f ∈ ℬ(Metric.ball 0 1)`
and every `n : ℕ`. -/
theorem IsBoundedAnalyticOn.norm_taylorCoeffZero_le_one {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ 1 := by
  cases n with
  | zero =>
    rw [taylorCoeffZero_zero]
    exact hf.norm_le_one (mem_ball_self one_pos)
  | succ k =>
    exact (hf.norm_taylorCoeffZero_le_one_sub_norm_sq (Nat.succ_pos k)).trans
      (sub_le_self 1 (sq_nonneg ‖f 0‖))

/-- Higher-order vanishing refinement of Wiener's inequality: if `f ∈ ℬ(Metric.ball 0 1)` has
`taylorCoeffZero f k = 0` for all `k < m`, then `‖taylorCoeffZero f m‖ ≤ 1` and
`‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f m‖ ^ 2` for every `n ≥ m + 1`. -/
theorem IsBoundedAnalyticOn.norm_taylorCoeffZero_le_of_vanish_lt {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {m : ℕ}
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) :
    ‖taylorCoeffZero f m‖ ≤ 1 ∧
      ∀ ⦃n : ℕ⦄, m + 1 ≤ n → ‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f m‖ ^ 2 := by
  let h : ℂ → ℂ := fun z ↦ ∑' k : ℕ, taylorCoeffZero f (k + m) * z ^ k
  have hh_sum_and_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ taylorCoeffZero f (k + m) * z ^ k) (h z) ∧
        (z ≠ 0 → z ^ m * h z = f z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ⟨?_, fun hne ↦ False.elim (hne rfl)⟩
      have h0 : h 0 = taylorCoeffZero f m := by
        dsimp only [h]
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; simp [zero_pow hk]
      rw [h0]
      simpa using hasSum_single (f := fun k : ℕ ↦ taylorCoeffZero f (k + m) * (0 : ℂ) ^ k) 0
        fun k hk ↦ by simp [zero_pow hk]
    · have hsum_shift : HasSum
          (fun k : ℕ ↦ taylorCoeffZero f (k + m) * z ^ (k + m)) (f z) := by
        have hs := (hasSum_nat_add_iff' m).mpr
          (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
        have hzero : ∑ i ∈ Finset.range m, taylorCoeffZero f i * z ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hvan i (Finset.mem_range.mp hi)]
        rwa [hzero, sub_zero] at hs
      have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
      have hdiv : HasSum (fun k : ℕ ↦ taylorCoeffZero f (k + m) * z ^ k) ((z ^ m)⁻¹ * f z) :=
        (hsum_shift.mul_left (z ^ m)⁻¹).congr_fun fun k ↦ by
          rw [pow_add]
          calc taylorCoeffZero f (k + m) * z ^ k
              = taylorCoeffZero f (k + m) * z ^ k * ((z ^ m)⁻¹ * z ^ m) := by
                rw [inv_mul_cancel₀ hzm0, mul_one]
            _ = (z ^ m)⁻¹ * (taylorCoeffZero f (k + m) * (z ^ k * z ^ m)) := by ring
      have hhz : h z = (z ^ m)⁻¹ * f z := hdiv.tsum_eq
      refine ⟨hhz ▸ hdiv, fun _ ↦ ?_⟩
      rw [hhz, mul_inv_cancel_left₀ hzm0]
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_ball_of_hasSum fun z hz ↦ (hh_sum_and_mul z hz).1
  have hh_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hev : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), ‖h z‖ ≤ 1 / ρ ^ m := by
      filter_upwards [Ioo_mem_nhdsLT hz_lt] with ρ ⟨hzρ, hρ1⟩
      have hρ_pos : 0 < ρ := (norm_nonneg z).trans_lt hzρ
      have hd_ρ : DiffContOnCl ℂ h (Metric.ball 0 ρ) :=
        (hh_diff.mono (Metric.closedBall_subset_ball hρ1)).diffContOnCl_ball Subset.rfl
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_ρ ?_
        (subset_closure (mem_ball_zero_iff.mpr hzρ))
      intro w hw
      have hws : w ∈ Metric.sphere (0 : ℂ) ρ := frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hws
      have hw0 : w ≠ 0 := by
        intro hw_eq
        rw [hw_eq, norm_zero] at hw_norm
        exact hρ_pos.ne hw_norm
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hw_norm]
        exact hρ1
      have hmul := congrArg norm ((hh_sum_and_mul w hw_ball).2 hw0)
      rw [norm_mul, norm_pow, hw_norm] at hmul
      rw [le_div_iff₀' (pow_pos hρ_pos m), hmul]
      exact hf.norm_le_one hw_ball
    have hcont : ContinuousWithinAt (fun ρ : ℝ ↦ 1 / ρ ^ m) (Set.Iio 1) 1 :=
      (ContinuousAt.div continuousAt_const (continuousAt_id.pow m)
        (by norm_num)).continuousWithinAt
    simpa using ge_of_tendsto hcont hev
  have hh_bdd : IsBoundedAnalyticOn (Metric.ball 0 1) h :=
    ⟨hh_diff, fun z hz ↦ mem_closedBall_zero_iff.mpr (hh_le z hz)⟩
  have hh_coeff : ∀ k : ℕ, taylorCoeffZero h k = taylorCoeffZero f (k + m) :=
    taylorCoeffZero_eq_of_hasSum_on_ball fun z hz ↦ (hh_sum_and_mul z hz).1
  have hh0 : h 0 = taylorCoeffZero f m := by
    have h0 := hh_coeff 0
    simpa [taylorCoeffZero_zero] using h0
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [← hh0]
    exact hh_bdd.norm_le_one (mem_ball_self one_pos)
  · have hbound := hh_bdd.norm_taylorCoeffZero_le_one_sub_norm_sq (n := n - m) (by omega)
    rw [hh_coeff (n - m), Nat.sub_add_cancel (by omega : m ≤ n), hh0] at hbound
    exact hbound

/-- Sharpness of Wiener's coefficient inequality for `n = 1`: every real-center Möbius automorphism
`PaperLib.Complex.unitDiscMoebiusReal a` with `|a| < 1` attains equality
`‖taylorCoeffZero (unitDiscMoebiusReal a) 1‖ = 1 - ‖unitDiscMoebiusReal a 0‖ ^ 2`. -/
theorem norm_taylorCoeffZero_unitDiscMoebiusReal_one {a : ℝ} (ha : |a| < 1) :
    ‖taylorCoeffZero (unitDiscMoebiusReal a) 1‖ = 1 - ‖unitDiscMoebiusReal a 0‖ ^ 2 := by
  have h1 := norm_taylorCoeffZero_unitDiscMoebiusReal_succ ha 0
  simp only [Nat.zero_add, pow_zero, mul_one] at h1
  rw [h1, unitDiscMoebiusReal_apply]
  simp [norm_real, sq_abs]

/-! ### The Bohr--Riesz--Schur--Wiener theorem ($R_{\mathbb{D}} = 1/3$) -/

/-- **Bohr's majorant inequality**: for every bounded analytic function `f ∈ ℬ(Metric.ball 0 1)`
and every radius `r ∈ [0, 1/3]`, its majorant series satisfies `majorantSeries f r ≤ 1`. -/
theorem IsBoundedAnalyticOn.majorantSeries_le_one {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    majorantSeries f r ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have hsum := (summable_majorantSeries_term hf.differentiableOn ⟨hr₀, hr1⟩).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at hshift
  have hgeom := (hasSum_geometric_of_lt_one hr₀ hr1).mul_left ((1 - ‖f 0‖ ^ 2) * r)
  have hle_tail : majorantSeries f r - ‖f 0‖ ≤ ((1 - ‖f 0‖ ^ 2) * r) * (1 - r)⁻¹ := by
    refine hasSum_le (fun n ↦ ?_) hshift hgeom
    rw [pow_succ]
    calc ‖taylorCoeffZero f (n + 1)‖ * (r ^ n * r)
        ≤ (1 - ‖f 0‖ ^ 2) * (r ^ n * r) :=
          mul_le_mul_of_nonneg_right
            (hf.norm_taylorCoeffZero_le_one_sub_norm_sq (Nat.succ_pos n))
            (mul_nonneg (pow_nonneg hr₀ n) hr₀)
      _ = ((1 - ‖f 0‖ ^ 2) * r) * r ^ n := by ring
  have hx1 : ‖f 0‖ ≤ 1 := hf.norm_le_one (mem_ball_self one_pos)
  have h1mr : 0 < 1 - r := by linarith
  have hquad : ‖f 0‖ + ((1 - ‖f 0‖ ^ 2) * r) * (1 - r)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, add_div' _ _ _ h1mr.ne', div_le_one h1mr]
    nlinarith [sq_nonneg (1 - ‖f 0‖), norm_nonneg (f 0),
      mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ 1 - 3 * r)]
  linarith

/-- Sharpness of the Bohr radius `1 / 3`: for every radius `r > 1 / 3`, there exists a real Möbius
center `a ∈ (0, 1)` such that `PaperLib.Complex.unitDiscMoebiusReal a` belongs to `ℬ(Metric.ball 0
1)`, its majorant series at `r` is summable, and `1 < majorantSeries (unitDiscMoebiusReal a) r`. -/
theorem exists_isBoundedAnalyticOn_unitDisc_one_lt_majorantSeries {r : ℝ} (hr : 1 / 3 < r) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      IsBoundedAnalyticOn (Metric.ball 0 1) (unitDiscMoebiusReal a) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero (unitDiscMoebiusReal a) n‖ * r ^ n) ∧
        1 < majorantSeries (unitDiscMoebiusReal a) r := by
  have hr0 : 0 < r := by linarith
  have h2r : 0 < 2 * r := by positivity
  have hlt : max (0 : ℝ) ((1 - r) / (2 * r)) < min (1 : ℝ) (1 / r) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, div_pos one_pos hr0⟩, ⟨?_, ?_⟩⟩
    · rw [div_lt_one h2r]
      linarith
    · rw [div_lt_div_iff₀ h2r hr0]
      nlinarith
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_between hlt
  obtain ⟨ha0, ha_lb⟩ := max_lt_iff.mp ha_gt
  obtain ⟨ha1, ha_ub⟩ := lt_min_iff.mp ha_lt
  have har : a * r < 1 := (lt_div_iff₀ hr0).mp ha_ub
  have h2ar : 1 - r < a * (2 * r) := (div_lt_iff₀ h2r).mp ha_lb
  have habs_a : |a| < 1 := by rwa [abs_of_pos ha0]
  have habs_ar : |a| * r < 1 := by rwa [abs_of_pos ha0]
  refine ⟨a, ⟨ha0, ha1⟩, isBoundedAnalyticOn_unitDiscMoebiusReal habs_a,
    summable_norm_taylorCoeffZero_unitDiscMoebiusReal habs_a hr0.le habs_ar, ?_⟩
  rw [majorantSeries_unitDiscMoebiusReal habs_a hr0.le habs_ar, abs_of_pos ha0]
  have hden : 0 < 1 - a * r := by linarith
  rw [add_div' _ _ _ hden.ne', one_lt_div hden]
  have hpos : 0 < (1 - a) * ((2 * a + 1) * r - 1) :=
    mul_pos (sub_pos.mpr ha1) (by linarith)
  linarith

/-- **The Bohr--Riesz--Schur--Wiener theorem**: the Bohr radius of the open unit disc
`Metric.ball (0 : ℂ) 1` equals `1 / 3`. -/
theorem bohrRadius_unitDisc : bohrRadius (Metric.ball 0 1) = 1 / 3 := by
  let S : Set ℝ :=
    {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f → majorantSeries f r ≤ 1}
  have hmem : (1 / 3 : ℝ) ∈ S :=
    ⟨by norm_num, fun f hf ↦ hf.majorantSeries_le_one (by norm_num) le_rfl⟩
  have hle : ∀ r ∈ S, r ≤ 1 / 3 := by
    intro r hr
    by_contra! hgt
    obtain ⟨a, -, hf, -, hlt⟩ := exists_isBoundedAnalyticOn_unitDisc_one_lt_majorantSeries hgt
    linarith [hr.2 (unitDiscMoebiusReal a) hf]
  rw [bohrRadius_def]
  exact le_antisymm (csSup_le ⟨1 / 3, hmem⟩ hle) (le_csSup ⟨1 / 3, hle⟩ hmem)

end PaperLib.Complex
