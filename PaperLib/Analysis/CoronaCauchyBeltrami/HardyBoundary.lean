module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman

import TauCeti.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Fatou Radial Limits, Riesz Blaschke Innerness, and Beurling–Hoffman Outer Theory

Unconditional Hardy boundary theory on $H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`) under
standard Lean axioms, proving Fatou's radial limit theorem, `Complex.RieszBlaschkeInnerProperty`,
and the Beurling–Hoffman outer theory with zero `megatheorem` axioms:
Gleason/inner helpers, Fatou's radial limit theorem (via Cauchy power series, `TauCeti.HardySpace`,
Poisson integrals, and dyadic Lebesgue-point estimates), Riesz's Blaschke innerness theorem (via
tail factorizations $B = B_N R_N$), Hoffman's Shilov–Gleason triviality theorem, Beurling
inner–outer factorization, outerness of units, and both outer invertibility criteria.

## Main declarations

- `Complex.gleasonDist_le_of_forall`, `Complex.mem_trivialGleasonLocus_iff_eq_singleton`,
  `Complex.evalCharacter_injective`, `Complex.exists_ne_inSameGleasonPart`,
  `Complex.IsInnerElement.ae_tendsto_norm_radial_one`, `Complex.fatouRadialLimitProperty`.
- `Complex.rieszBlaschkeInnerProperty`, `Complex.IsBlaschkeElement.isInnerElement`,
  `Complex.IsInterpolatingBlaschkeElement.isInnerElement`,
  `Complex.IsCarlesonNewmanBlaschke.isInnerElement`,
  `Complex.IsCarlesonNewmanBlaschke.ae_tendsto_norm_radial_one`.
- `Complex.boundaryUltrafilterCharacter_mem_trivialGleasonLocus`,
  `Complex.nonempty_trivialGleasonLocus`, `Complex.beurlingHardyOuterProperty`,
  `Complex.isOuterElement_of_isUnit`, `Complex.exists_inner_outer_mul_eq`,
  `Complex.isUnit_of_isOuterElement_of_ae_le_norm`,
  `Complex.isUnit_of_isOuterElement_iff_forall_trivialGleasonLocus_ne_zero`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory BoundedContinuousFunction WeakDual
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex

/-! ### Backfilled Gleason metric and inner radial-limit lemmas -/

section GleasonAndInnerBackfill

/-- Upper-bound characterization of `Complex.gleasonDist`: if $\|\varphi(f) - \psi(f)\| \le M$ for
every $f \in H^\infty_b(B(0, 1))$ with $\|f\| \le 1$, then $\rho_G(\varphi, \psi) \le M$. -/
theorem gleasonDist_le_of_forall {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {M : ℝ} (h : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 → ‖φ f - ψ f‖ ≤ M) :
    gleasonDist φ ψ ≤ M :=
  csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf

/-- Singleton-part characterization of `Complex.trivialGleasonLocus`:
$\varphi \in X_{\mathrm{triv}}$ iff $\{\psi : \rho_G(\varphi, \psi) < 2\} = \{\varphi\}$. -/
theorem mem_trivialGleasonLocus_iff_eq_singleton
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))} :
    φ ∈ trivialGleasonLocus ↔
      {ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) |
        InSameGleasonPart φ ψ} = {φ} := by
  rw [mem_trivialGleasonLocus_iff, Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h ↦ ⟨InSameGleasonPart.refl φ, h⟩, fun h ↦ h.2⟩

/-- Point-evaluation characters on $B(0, 1)$ separate points: `evalCharacter` is injective. -/
theorem evalCharacter_injective : Function.Injective (evalCharacter (Ω := ball (0 : ℂ) 1)) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun φ : characterSpace ℂ _ ↦ φ hInftyCoord) h)

/-- Positive non-vacuity witness for `Complex.InSameGleasonPart` with distinct characters. -/
theorem exists_ne_inSameGleasonPart :
    ∃ (φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) (_ : φ ≠ ψ),
      InSameGleasonPart φ ψ := by
  have half_mem : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]; norm_num
  refine ⟨evalCharacter ⟨0, mem_ball_self zero_lt_one⟩,
    evalCharacter ⟨((1 / 2 : ℝ) : ℂ), half_mem⟩, fun heq ↦ ?_, inSameGleasonPart_evalCharacter _ _⟩
  have hv := Subtype.ext_iff.mp (evalCharacter_injective heq); norm_num at hv

/-- For every inner element $B \in H^\infty_b(B(0, 1))$, $\|B(r e^{2\pi i t})\| \to 1$ as
$r \to 1^-$ for almost every $t \in \mathbb{T}$. -/
theorem IsInnerElement.ae_tendsto_norm_radial_one {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInnerElement B) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1) :=
  hB.2.mono fun _ ⟨_, hL, hnorm⟩ ↦ by simpa [hnorm] using hL.norm

end GleasonAndInnerBackfill

/-! ### Poisson–Lebesgue radial limits and Fatou's theorem -/

section PoissonLebesgueAndFatou

private lemma volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma continuous_integrable {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_hardySpace (x : TauCeti.HardySpace) :
    Integrable (fun s : UnitAddCircle ↦
      ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s)) volume := by
  rw [volume_eq_haarAddCircle]; exact (Lp.memLp _).integrable one_le_two

private lemma mul_toCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]; exact hr1

private noncomputable def poissonIntegralUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : UnitAddCircle → E) (r : ℝ) (t : UnitAddCircle) : E :=
  ∫ s : UnitAddCircle,
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) • g s

private lemma poissonKernel_unit_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
  TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hw)

private lemma integrable_poissonKernel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : UnitAddCircle → E} (hg : Integrable g volume) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 w (AddCircle.toCircle s : ℂ) • g s) volume := by
  have hK := TauCeti.continuous_poissonKernel_toCircle (T := 1) (mem_ball_zero_iff.mp hw)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma poissonKernel_unit_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr1; have hr_pos : 0 < r := by linarith
  have hnum : ‖(AddCircle.toCircle s : ℂ) - 0‖ ^ 2 -
      ‖(r : ℂ) * (AddCircle.toCircle t : ℂ) - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t); set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show (AddCircle.toCircle s : ℂ) - (r : ℂ) * (AddCircle.toCircle t : ℂ) =
        (AddCircle.toCircle t : ℂ) * ((AddCircle.toCircle (s - t) : ℂ) - (r : ℂ)) by
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul, ← hv_coe,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setIntegral_closedBall_dyadic_decomp {φ : UnitAddCircle → ℝ}
    (hφ : Integrable φ volume) (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s =
      (∫ s in closedBall t h, φ s) +
        ∑ k ∈ Finset.range (N + 1),
          ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma tendsto_poissonIntegralUnit_of_lebesgue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume)
    {t : UnitAddCircle}
    (hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ poissonIntegralUnit g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  let φ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hφ_int : Integrable φ volume := (hg.sub (integrable_const (g t))).norm
  have hφ_nn : ∀ s, 0 ≤ φ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 22; have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, φ s ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, φ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg; linarith
  set Iφ : ℝ := ∫ s, φ s; have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iφ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iφ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iφ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iφ ≤ Iφ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * (AddCircle.toCircle t : ℂ)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mul_toCircle_mem_ball (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) := poissonKernel_unit_le hr_half hr_hi t
  have hKφ_int : Integrable (fun s ↦ K s * φ s) volume :=
    integrable_poissonKernel_smul hφ_int hw_ball
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * φ s ≤ c * ∫ s in S, φ s := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKφ_int.integrableOn (hφ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hφ_nn s)
  have hdist_le : dist (poissonIntegralUnit g r t) (g t) ≤ ∫ s, K s * φ s := by
    rw [dist_eq_norm, poissonIntegralUnit]
    have hgt_eq : g t = ∫ s, K s • g t := by
      rw [integral_smul_const, volume_eq_haarAddCircle,
        TauCeti.integral_poissonKernel_toCircle (mem_ball_zero_iff.mp hw_ball), one_smul]
    conv_lhs => rw [hgt_eq, ← integral_sub (integrable_poissonKernel_smul hg hw_ball)
      (integrable_poissonKernel_smul (integrable_const (g t)) hw_ball)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro s; change ‖K s • g s - K s • g t‖ = K s * φ s
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK_nn s)]
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat; have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * φ s ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
        8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s ≤
        2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set hφ_int.integrableOn (Eventually.of_forall hφ_nn)
        (Eventually.of_forall sdiff_subset)).trans (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
      16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * φ s ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
        (by positivity)).trans hh_tail
  rw [← integral_add_compl measurableSet_closedBall hKφ_int,
    setIntegral_closedBall_dyadic_decomp hKφ_int t hh_pos.le N] at hdist_le
  dsimp [ε] at hB0 hsum_le hTail hdist_le; linarith

private theorem ae_tendsto_poissonIntegralUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ poissonIntegralUnit g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  exact tendsto_poissonIntegralUnit_of_lebesgue hg
    (ht (fun _ : ℝ ↦ t) id tendsto_id (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ)))

private theorem diskFunction_eq_integral_poissonKernel (x : TauCeti.HardySpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    x.diskFunction w = ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) •
      ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s) := by
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (TauCeti.continuous_poissonKernel_toCircle (T := 1) (mem_ball_zero_iff.mp hw)).continuousOn
  have hlim_L : Tendsto (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) (𝓝[<] (1 : ℝ))
      (𝓝 (x.diskFunction w)) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * w)) 1 :=
      (x.analyticOnNhd_diskFunction w hw).continuousAt.comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul w)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun ρ : ℝ ↦
      ∫ s : UnitAddCircle, K s • x.diskFunction ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ s : UnitAddCircle, K s • ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa [Function.comp_def] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          x.tendsto_eLpNorm_diskFunction_sub).const_mul MK)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
    have hcont_ρ : Continuous (fun s : UnitAddCircle ↦
        x.diskFunction ((ρ : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      x.analyticOnNhd_diskFunction.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        fun s ↦ mul_toCircle_mem_ball hρ0.le hρ1 s
    have hρ_int := continuous_integrable hcont_ρ
    let d : UnitAddCircle → ℂ := fun s ↦ x.diskFunction ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) -
      ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s)
    have hd_int : Integrable d volume := hρ_int.sub (integrable_hardySpace x)
    rw [← integral_sub (integrable_poissonKernel_smul hρ_int hw)
      (integrable_poissonKernel_smul (integrable_hardySpace x) hw),
      show (fun s ↦ K s • x.diskFunction ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) -
        K s • ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s)) = fun s ↦ K s • d s from
        funext fun s ↦ (smul_sub (K s) _ _).symm]
    have hle1 : ‖∫ s, K s • d s‖ ≤ MK * ∫ s, ‖d s‖ :=
      (norm_integral_le_integral_norm _).trans <| (integral_mono
        (integrable_poissonKernel_smul hd_int hw).norm (hd_int.norm.const_mul MK) fun s ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
        |>.trans_eq (integral_const_mul _ _)
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hMK 0 (mem_univ _))))
    rw [volume_eq_haarAddCircle]
    have hd_mem2 : MemLp d 2 AddCircle.haarAddCircle :=
      (MemLp.of_bound hcont_ρ.aestronglyMeasurable _ (Eventually.of_forall fun s ↦
        (isCompact_univ.exists_bound_of_continuousOn hcont_ρ.continuousOn).choose_spec s
          (mem_univ s))).sub (Lp.memLp _)
    rw [show ∫ s, ‖d s‖ ∂AddCircle.haarAddCircle = (eLpNorm d 1 AddCircle.haarAddCircle).toReal by
      rw [eLpNorm_one_eq_lintegral_eNorm,
        ← ofReal_integral_norm_eq_lintegral_eNorm (volume_eq_haarAddCircle ▸ hd_int),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hd_mem2.aestronglyMeasurable]
    exact ENNReal.toReal_mono hd_mem2.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ x.diskFunction ((ρ : ℂ) * z)) (ball 0 1) :=
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball 0 one_ne_zero]
      exact x.differentiableOn_diskFunction.comp (by fun_prop) fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
  rw [volume_eq_haarAddCircle]
  have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ poissonKernel 0 w z • x.diskFunction ((ρ : ℂ) * z)) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at htr
  rw [htr, ← hdiff.circleAverage_re_herglotzRieszKernel_smul hw]
  exact Real.circleAverage_congr_sphere fun z _ ↦ by simp [poissonKernel_eq_re_herglotzRieszKernel]

private theorem exists_hardySpace_diskFunction_eq (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ x : TauCeti.HardySpace,
      ∀ w ∈ ball (0 : ℂ) 1, x.diskFunction w = bcfZeroExtend f.val w := by
  let F : ℂ → ℂ := bcfZeroExtend f.val
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries F 0 (1 / 2 : ℝ≥0)
  have hfp_half : HasFPowerSeriesOnBall F p 0 (1 / 2 : ℝ≥0) :=
    (f.property.mono (closedBall_subset_ball
      (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) < 1))).hasFPowerSeriesOnBall (by norm_num)
  have hfp_all : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall F p 0 R := fun R hR0 hR1 ↦ by
    have hR := (f.property.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0
    rwa [hR.hasFPowerSeriesAt.eq_formalMultilinearSeries hfp_half.hasFPowerSeriesAt] at hR
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hp_apply : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = c n * w ^ n := fun n w ↦ by
    have h := (p n).map_smul_univ (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  have hsum_F : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    simpa [hp_apply] using (hfp_all R (by change (0 : ℝ) < (‖w‖ + 1) / 2; positivity)
      (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; change ‖w‖ < (‖w‖ + 1) / 2; linarith)
  have hsum_abs : ∀ {r : ℝ}, 0 < r → r < 1 → Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
    intro r hr0 hr1
    let r' : ℝ≥0 := ⟨r, hr0.le⟩; let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
    have hrad : (r' : ℝ≥0∞) < p.radius :=
      (ENNReal.coe_lt_coe.mpr (show r' < R from by change r < (r + 1) / 2; linarith)).trans_le
        (hfp_all R (by change (0 : ℝ) < (r + 1) / 2; positivity)
          (by change (r + 1) / 2 < 1; linarith)).r_le
    refine (p.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (((p n).le_opNorm _).trans_eq (by simp)) (by positivity)
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    let g_r : C(UnitAddCircle, ℂ) := ⟨fun t ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ)),
      f.property.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        fun t ↦ mul_toCircle_mem_ball hr0.le hr1 t⟩
    let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_r
    have hsumm : Summable (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun n ↦ by
        rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
            hr0.le]
    have hg_series : g_r = ∑' n : ℕ, (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ) := by
      ext t; rw [tsum_apply hsumm t]
      refine ((hsum_F _ (mul_toCircle_mem_ball hr0.le hr1 t)).tsum_eq.symm).trans ?_
      congr 1; funext n
      simp only [smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
        AddCircle.toCircle_nsmul, Circle.coe_pow]; ring
    have htoLp : gL2 = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ) := by
      dsimp [gL2]; rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm]
      congr 1; funext k; simp [AddCircle.coe_fourierBasis]
    have hsumm_L2 : Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T :=
        1) (k : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun k ↦ by
        rw [norm_smul, (AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hcoeff : ∀ n : ℕ, AddCircle.fourierCoeff gL2 (n : ℤ) = c n * (r : ℂ) ^ n := fun n ↦ by
      rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp, ←
          innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hsumm_L2, tsum_eq_single n fun m hm ↦ by
          rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
            (orthonormal_iff_ite.mp (AddCircle.fourierBasis (T :=
                1)).orthonormal (n : ℤ) (m : ℤ)).trans
              (ite_eq_right (by omega)), mul_zero], innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one ((AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (n : ℤ)), mul_one]
    have hnorm_gL2 : ‖gL2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ t : UnitAddCircle, ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle
          = ∫ t : UnitAddCircle, ‖g_r t‖ ^ 2 ∂AddCircle.haarAddCircle :=
            integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
              AddCircle.haarAddCircle g_r).mono fun t ht ↦ by dsimp only [gL2]; rw [ht])
        _ ≤ ∫ _ : UnitAddCircle, ‖f‖ ^ 2 ∂AddCircle.haarAddCircle :=
            integral_mono ((g_r.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_bcfZeroExtend_le_norm f _) 2
        _ = ‖f‖ ^ 2 := by simp
    have hsumZ : Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, AddCircle.fourierBasis_repr] using
        (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr gL2)).summable (by norm_num)
    calc ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)
        = ∑ n ∈ Finset.range N, ‖AddCircle.fourierCoeff gL2 (n : ℤ)‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by
          rw [hcoeff n, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow, ← pow_mul,
            mul_comm n 2]
      _ = ∑ k ∈ (Finset.range N).image Int.ofNat, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 :=
          (Finset.sum_image (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2)
            fun _ _ _ _ h ↦ Int.ofNat.inj h).symm
      _ ≤ ∑' k : ℤ, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 := hsumZ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖gL2‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((AddCircle.fourierBasis (T :=
              1)).repr gL2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
            AddCircle.fourierBasis_repr] at h; exact h.symm
      _ ≤ ‖f‖ ^ 2 := hnorm_gL2
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le)
  refine ⟨TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩, fun w hw ↦ ?_⟩
  rw [TauCeti.HardySpace.diskFunction_hardyBasis_repr_symm]
  exact (hsum_F w hw).tsum_eq

private lemma exists_hardySpace_ae_radial_eq (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ x : TauCeti.HardySpace,
      (∀ w ∈ ball (0 : ℂ) 1, x.diskFunction w = bcfZeroExtend f.val w) ∧
      ∀ᵐ t : UnitAddCircle ∂volume,
        HasRadialBoundaryLimitAt f t ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  obtain ⟨x, hx⟩ := exists_hardySpace_diskFunction_eq f
  refine ⟨x, hx, ?_⟩
  filter_upwards [ae_tendsto_poissonIntegralUnit (integrable_hardySpace x)] with t ht
  rw [hasRadialBoundaryLimitAt_iff]; refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hw := mul_toCircle_mem_ball hr0.le hr1 t
  rw [← hx _ hw, diskFunction_eq_integral_poissonKernel x hw, poissonIntegralUnit]

/-- **Fatou's Radial Boundary Limit Theorem** under standard Lean axioms: every bounded
holomorphic function $f \in H^\infty_b(B(0, 1))$ admits a radial boundary limit at almost every
$t \in \mathbb{T}$. -/
theorem fatouRadialLimitProperty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L := by
  obtain ⟨_, _, hrad⟩ := exists_hardySpace_ae_radial_eq f; exact hrad.mono fun _ ht ↦ ⟨_, ht⟩

/-- The radial boundary value of every $f \in H^\infty_b(B(0, 1))$ is integrable on $\mathbb{T}$. -/
theorem integrable_radialBoundaryValue (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Integrable (radialBoundaryValue f) volume := by
  obtain ⟨x, _, hrad⟩ := exists_hardySpace_ae_radial_eq f
  exact (integrable_hardySpace x).congr (hrad.mono fun _ ht ↦ ht.radialBoundaryValue_eq.symm)

private lemma bcfZeroExtend_eq_integral_poissonKernel (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend f.val w =
      ∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) • radialBoundaryValue f s := by
  obtain ⟨x, hx, hrad⟩ := exists_hardySpace_ae_radial_eq f
  rw [← hx w hw, diskFunction_eq_integral_poissonKernel x hw]
  exact integral_congr_ae (hrad.mono fun _ hs ↦ by dsimp only; rw [hs.radialBoundaryValue_eq])

/-- Essential boundary maximum principle: if $\|f^*(t)\| \le M$ a.e. on $\mathbb{T}$, then
$\|f\| \le M$. -/
theorem norm_hInfty_le_of_ae_norm_radialBoundaryValue_le
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue f t‖ ≤ M) : ‖f‖ ≤ M := by
  refine (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ ?_
  change ‖f.val z‖ ≤ M
  rw [← bcfZeroExtend_of_mem f.val z.property, bcfZeroExtend_eq_integral_poissonKernel f z.property]
  have hK_nn : ∀ s, 0 ≤ poissonKernel 0 z.val (AddCircle.toCircle s : ℂ) :=
    poissonKernel_unit_nonneg (mem_ball_zero_iff.mp z.property).le
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
    (integrable_poissonKernel_smul (integrable_radialBoundaryValue f) z.property).norm
    ((continuous_integrable (TauCeti.continuous_poissonKernel_toCircle
      (mem_ball_zero_iff.mp z.property))).mul_const M)
    (hae.mono fun s hs ↦ by
      change ‖poissonKernel 0 z.val (AddCircle.toCircle s : ℂ) • radialBoundaryValue f s‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hK_nn s)]
      exact mul_le_mul_of_nonneg_left hs (hK_nn s))).trans_eq (by
        rw [integral_mul_const, volume_eq_haarAddCircle,
          TauCeti.integral_poissonKernel_toCircle (mem_ball_zero_iff.mp z.property), one_mul])

end PoissonLebesgueAndFatou

/-! ### Riesz's Blaschke innerness theorem -/

section RieszBlaschkeInner

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx0 := ha0 x (Finset.mem_insert_self x s); have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs_ih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have := Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi); nlinarith

private lemma multipliable_normalizedBlaschkeFactor {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Multipliable (fun k : ℕ ↦ normalizedBlaschkeFactor (z k) w) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  suffices hsum : Summable (fun k : ℕ ↦ ‖normalizedBlaschkeFactor (z k) w - 1‖) by
    simpa using multipliable_one_add_of_summable hsum
  refine (hz.2.mul_left ((1 + ‖w‖) / (1 - ‖w‖))).of_norm_bounded_eventually ?_
  filter_upwards [hz.2.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hk0 : z k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
  have ha : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_lt.le ha
  have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ (z k) * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * w)
    rw [norm_one, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le le_rfl (norm_nonneg w) zero_le_one]
  have hapos : 0 < ‖z k‖ := norm_pos_iff.mpr hk0
  have hnum_le : ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖ ≤ 1 + ‖w‖ :=
    (norm_add_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le,
        div_self hapos.ne', one_mul])
  have halg : 1 - normalizedBlaschkeFactor (z k) w =
      ((1 - ‖z k‖ : ℝ) : ℂ) * (1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w) /
        (1 - starRingEnd ℂ (z k) * w) := by
    have hne : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hapos.ne'
    rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
      ← mul_div_assoc, one_sub_div (norm_ne_zero_iff.mp hden_pos.ne')]
    congr 1; field_simp [hne]; push_cast
    linear_combination -(by simpa [sq] using Complex.conj_mul' (z k) :
      starRingEnd ℂ (z k) * z k = (‖z k‖ : ℂ) ^ 2)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev, halg, norm_div, norm_mul,
    Complex.norm_of_nonneg (sub_nonneg.mpr ha.le), div_le_iff₀ hden_pos]
  calc (1 - ‖z k‖) * ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖
      ≤ (1 - ‖z k‖) * (1 + ‖w‖) := mul_le_mul_of_nonneg_left hnum_le (sub_nonneg.mpr ha.le)
    _ = (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * (1 - ‖w‖) := by
        field_simp [(sub_pos.mpr hw_lt).ne']
    _ ≤ (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * ‖1 - starRingEnd ℂ (z k) * w‖ :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- **Riesz's Blaschke Innerness Theorem** under standard Lean axioms: every finite or infinite
Blaschke element
$B \in H^\infty_b(B(0, 1))$ is an inner element ($\|B^*\| = 1$ a.e. on $\mathbb{T}$). -/
theorem rieszBlaschkeInnerProperty : RieszBlaschkeInnerProperty := by
  rintro B (⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩)
  · exact isInnerElement_finiteBlaschkeHInfty u hA
  · let B₀ := blaschkeSeqHInfty u hz
    have hB₀_norm : ‖B₀‖ ≤ 1 := norm_blaschkeSeqHInfty_le_one u hz
    let uFac : ℕ → Circle := fun k ↦
      if hk : z k = 0 then 1
      else ⟨-(starRingEnd ℂ (z k) / (‖z k‖ : ℂ)), by
        simpa [Submonoid.unitSphere] using show ‖-(starRingEnd ℂ (z k) / (‖z k‖ : ℂ))‖ = 1 by
          rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr hk).ne']⟩
    have huFac_prod : ∀ n : ℕ, ((∏ k ∈ Finset.range n, uFac k : Circle) : ℂ) =
        ∏ k ∈ Finset.range n, (uFac k : ℂ) := fun n ↦ by
      induction n with | zero => simp | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Circle.coe_mul, ih]
    have htail_le : ∀ N : ℕ,
        1 - ∑' k : ℕ, (1 - ‖z (k + N)‖) ≤ ∫ t : UnitAddCircle, ‖radialBoundaryValue B₀ t‖ := by
      intro N
      have hzN : IsBlaschkeSeq (fun k : ℕ ↦ z (k + N)) :=
        ⟨fun k ↦ hz.1 (k + N), (summable_nat_add_iff N).mpr hz.2⟩
      let RN : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSeqHInfty 1 hzN
      let u' : Circle := u * ∏ k ∈ Finset.range N, uFac k
      let A : Multiset ℂ := (Finset.range N).val.map z
      have hA : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ by
        rcases Multiset.mem_map.mp ha with ⟨k, _, rfl⟩; exact mem_ball_zero_iff.mp (hz.1 k)
      have hfac : B₀ = finiteBlaschkeHInfty u' hA * RN := by
        apply Subtype.ext; ext w
        change blaschkeSeqMap u z w.val =
          blaschkeProduct u' A w.val * blaschkeSeqMap 1 (fun k ↦ z (k + N)) w.val
        rw [blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_one, one_mul, blaschkeProduct_def,
          Multiset.map_map, Function.comp_def]
        have hhead : (u' : ℂ) * ((Finset.range N).val.map fun k ↦ blaschkeFactor (z k) w.val).prod =
            (u : ℂ) * ∏ k ∈ Finset.range N, normalizedBlaschkeFactor (z k) w.val := by
          rw [show (u' : ℂ) = (u : ℂ) * ∏ k ∈ Finset.range N, (uFac k : ℂ) by
            dsimp only [u']; rw [Circle.coe_mul, huFac_prod], mul_assoc]
          change (u : ℂ) * ((∏ k ∈ Finset.range N, (uFac k : ℂ)) *
            (∏ k ∈ Finset.range N, blaschkeFactor (z k) w.val)) = _
          rw [← Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk : z k = 0
          · simp [uFac, hk, normalizedBlaschkeFactor_def, blaschkeFactor_def]
          · simp only [uFac, hk, ↓reduceDIte, ↓reduceIte, normalizedBlaschkeFactor_def,
              blaschkeFactor_def]; ring
        rw [hhead, mul_assoc]; congr 1
        exact ((multipliable_normalizedBlaschkeFactor hzN w.property).prod_mul_tprod_nat_mul').symm
      have hae_norm_eq : ∀ᵐ t : UnitAddCircle ∂volume,
          ‖radialBoundaryValue RN t‖ = ‖radialBoundaryValue B₀ t‖ := by
        filter_upwards [(isInnerElement_finiteBlaschkeHInfty u' hA).2,
          fatouRadialLimitProperty RN] with t ⟨_, hL1, hn1⟩ ⟨_, hL2⟩
        have hmul := hL1.mul hL2; rw [← hfac] at hmul
        rw [hmul.radialBoundaryValue_eq, hL2.radialBoundaryValue_eq, norm_mul, hn1, one_mul]
      have hRN0_le : ‖RN.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤
          ∫ t : UnitAddCircle, ‖radialBoundaryValue B₀ t‖ := by
        have h0_eq := bcfZeroExtend_eq_integral_poissonKernel RN (mem_ball_self zero_lt_one)
        rw [bcfZeroExtend_of_mem RN.val (mem_ball_self zero_lt_one)] at h0_eq
        simp_rw [show ∀ s : UnitAddCircle, poissonKernel 0 (0 : ℂ) (AddCircle.toCircle s : ℂ) = 1
          from fun _ ↦ by simp [poissonKernel_def, Circle.norm_coe], one_smul] at h0_eq
        rw [h0_eq, ← integral_congr_ae hae_norm_eq]; exact norm_integral_le_integral_norm _
      have hm0 := multipliable_normalizedBlaschkeFactor hzN (mem_ball_self zero_lt_one)
      have hRN0_val : ‖RN.val ⟨0, mem_ball_self zero_lt_one⟩‖ = ∏' k : ℕ, ‖z (k + N)‖ := by
        rw [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul,
          hm0.norm_tprod]
        exact congrArg tprod (funext fun k ↦ by
          simp [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
            TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm])
      have hprod_ge : 1 - ∑' k : ℕ, (1 - ‖z (k + N)‖) ≤ ∏' k : ℕ, ‖z (k + N)‖ := by
        have hm_norm : Multipliable (fun k : ℕ ↦ ‖z (k + N)‖) := by
          simpa [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
            TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] using hm0.norm
        refine ge_of_tendsto hm_norm.hasProd (Eventually.of_forall fun s ↦ ?_)
        have h1 := one_sub_sum_le_prod_one_sub s (a := fun k ↦ 1 - ‖z (k + N)‖)
          (fun k _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hzN.1 k)).le)
          (fun k _ ↦ by linarith [norm_nonneg (z (k + N))])
        have h2 := hzN.2.sum_le_tsum s fun k _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hzN.1 k)).le
        rw [show ∏ k ∈ s, (1 - (1 - ‖z (k + N)‖)) = ∏ k ∈ s, ‖z (k + N)‖ from
          Finset.prod_congr rfl fun _ _ ↦ by ring] at h1; linarith
      linarith
    have hint_ge_one : 1 ≤ ∫ t : UnitAddCircle, ‖radialBoundaryValue B₀ t‖ :=
      le_of_tendsto (by simpa using tendsto_const_nhds.sub (tendsto_sum_nat_add fun k ↦ 1 - ‖z k‖))
        (Eventually.of_forall htail_le)
    have hnn : 0 ≤ᵐ[volume] fun t : UnitAddCircle ↦ 1 - ‖radialBoundaryValue B₀ t‖ :=
      Eventually.of_forall fun t ↦ sub_nonneg.mpr
        ((norm_radialBoundaryValue_le_norm B₀ t).trans hB₀_norm)
    have hdiff_zero : (fun t : UnitAddCircle ↦ 1 - ‖radialBoundaryValue B₀ t‖) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub
        (integrable_radialBoundaryValue B₀).norm)).mp (le_antisymm (by
          rw [integral_sub (integrable_const 1) (integrable_radialBoundaryValue B₀).norm,
            integral_const, probReal_univ, one_smul]; linarith) (integral_nonneg_of_ae hnn))
    refine ⟨hB₀_norm, ?_⟩
    filter_upwards [fatouRadialLimitProperty B₀, hdiff_zero] with t ⟨L, hL⟩ h0
    have h1 : 1 - ‖radialBoundaryValue B₀ t‖ = 0 := h0
    rw [hL.radialBoundaryValue_eq, sub_eq_zero] at h1; exact ⟨L, hL, h1.symm⟩

/-- Every Blaschke element $B \in H^\infty_b(B(0, 1))$ is unconditionally inner. -/
theorem IsBlaschkeElement.isInnerElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsBlaschkeElement B) : IsInnerElement B :=
  hB.isInnerElement_of_rieszBlaschkeInnerProperty rieszBlaschkeInnerProperty

/-- Every interpolating Blaschke element $B \in H^\infty_b(B(0, 1))$ is unconditionally inner. -/
theorem IsInterpolatingBlaschkeElement.isInnerElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInterpolatingBlaschkeElement B) : IsInnerElement B :=
  hB.isBlaschkeElement.isInnerElement

/-- Every Carleson–Newman Blaschke element $B \in \mathcal{F}$ is unconditionally inner. -/
theorem IsCarlesonNewmanBlaschke.isInnerElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) : IsInnerElement B :=
  hB.isInnerElement_of_rieszBlaschkeInnerProperty rieszBlaschkeInnerProperty

/-- For every Carleson–Newman Blaschke element $B \in \mathcal{F}$,
$\|B(r e^{2\pi i t})\| \to 1$ as $r \to 1^-$ for almost every $t \in \mathbb{T}$. -/
theorem IsCarlesonNewmanBlaschke.ae_tendsto_norm_radial_one
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1) :=
  hB.isInnerElement.ae_tendsto_norm_radial_one

end RieszBlaschkeInner

/-! ### Herglotz outer construction, Shilov–Gleason triviality, and Beurling factorization -/

section BeurlingHardyOuter

private noncomputable def herglotzIntegralUnit (u : UnitAddCircle → ℝ) (w : ℂ) : ℂ :=
  ∫ s : UnitAddCircle,
    (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)

private lemma toCircle_sub_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (s : UnitAddCircle) :
    (AddCircle.toCircle s : ℂ) - w ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hw

private lemma integrable_herglotzIntegrand {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦
      (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ))
      volume := by
  have hcont : Continuous fun s : UnitAddCircle ↦
      ((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w) :=
    ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).add continuous_const).div
      ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).sub continuous_const)
      (toCircle_sub_ne_zero hw)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (hu.norm.const_mul M).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM s (mem_univ s)) (norm_nonneg _))

private lemma herglotzIntegralUnit_zero (u : UnitAddCircle → ℝ) :
    herglotzIntegralUnit u 0 = ((∫ s : UnitAddCircle, u s : ℝ) : ℂ) := by
  dsimp only [herglotzIntegralUnit]
  simp_rw [add_zero, sub_zero, show ∀ s : UnitAddCircle,
    (AddCircle.toCircle s : ℂ) / (AddCircle.toCircle s : ℂ) = 1 from fun s ↦
      div_self fun h0 ↦ by have := congrArg Norm.norm h0; simp at this, one_mul]
  exact integral_ofReal

private lemma herglotzIntegralUnit_neg (u : UnitAddCircle → ℝ) (w : ℂ) :
    herglotzIntegralUnit (-u) w = -herglotzIntegralUnit u w := by
  dsimp only [herglotzIntegralUnit]; rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Pi.neg_apply])

private lemma re_herglotzIntegralUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (herglotzIntegralUnit u w).re =
      ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) * u s := by
  dsimp only [herglotzIntegralUnit]
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_herglotzIntegrand hu hw)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change ((((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)).re = _
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

private lemma differentiableOn_herglotzIntegralUnit {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) :
    DifferentiableOn ℂ (herglotzIntegralUnit u) (ball (0 : ℂ) 1) := by
  intro w₀ hw₀; set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_ball_zero_iff.mp hw₀]
  have hball : ball w₀ ε ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  let F : ℂ → UnitAddCircle → ℂ := fun w s ↦
    (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)
  let F' : ℂ → UnitAddCircle → ℂ := fun w s ↦
    (2 * (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w) ^ 2) * (u s : ℂ)
  have hF' : AEStronglyMeasurable (F' w₀) volume :=
    (((continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).div
      (((continuous_subtypeVal.comp AddCircle.continuous_toCircle).sub continuous_const).pow 2)
      fun s ↦ pow_ne_zero 2 (toCircle_sub_ne_zero hw₀ s)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun s ↦ (2 / ε ^ 2) * ‖u s‖) (ball_mem_nhds w₀ hε)
    (by filter_upwards [ball_mem_nhds w₀ hε] with w hw
        exact (integrable_herglotzIntegrand hu (hball hw)).aestronglyMeasurable)
    (integrable_herglotzIntegrand hu hw₀) hF'
    (Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one,
        Complex.norm_real]
      gcongr
      have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_sub_norm_le (AddCircle.toCircle s : ℂ) w
      have h3 := norm_le_norm_add_norm_sub' w w₀; rw [Circle.norm_coe] at h2; linarith [hε_def])
    (hu.norm.const_mul (2 / ε ^ 2))
    (Eventually.of_forall fun s w hw ↦
      ((((hasDerivAt_id' w).const_add (AddCircle.toCircle s : ℂ)).div
        ((hasDerivAt_id' w).const_sub (AddCircle.toCircle s : ℂ))
        (toCircle_sub_ne_zero (hball hw) s)).mul_const (u s : ℂ)).congr_deriv (by ring))
    ).2.differentiableAt.differentiableWithinAt

private lemma ae_tendsto_re_herglotzIntegralUnit {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ (herglotzIntegralUnit u ((r : ℂ) * (AddCircle.toCircle t : ℂ))).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (u t)) := by
  filter_upwards [ae_tendsto_poissonIntegralUnit hu] with t ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [re_herglotzIntegralUnit hu (mul_toCircle_mem_ball hr0.le hr1 t), poissonIntegralUnit]
  simp_rw [smul_eq_mul]

private lemma re_herglotzIntegralUnit_le {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (herglotzIntegralUnit u w).re ≤ M := by
  rw [re_herglotzIntegralUnit hu hw]
  refine (integral_mono_ae (integrable_poissonKernel_smul hu hw)
    ((continuous_integrable (TauCeti.continuous_poissonKernel_toCircle
      (mem_ball_zero_iff.mp hw))).mul_const M)
    (hM.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs
      (poissonKernel_unit_nonneg (mem_ball_zero_iff.mp hw).le s))).trans_eq ?_
  rw [integral_mul_const, volume_eq_haarAddCircle,
    TauCeti.integral_poissonKernel_toCircle (mem_ball_zero_iff.mp hw), one_mul]

private lemma le_re_herglotzIntegralUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {m : ℝ} (hm : ∀ᵐ s : UnitAddCircle ∂volume, m ≤ u s) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    m ≤ (herglotzIntegralUnit u w).re := by
  have hneg := re_herglotzIntegralUnit_le hu.neg (hm.mono fun _ h ↦ neg_le_neg h) hw
  rw [herglotzIntegralUnit_neg, Complex.neg_re] at hneg; linarith

private lemma exists_expHerglotzHInfty {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) :
    ∃ v : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z : ball (0 : ℂ) 1, v.val z = Complex.exp (herglotzIntegralUnit u z.val)) ∧
      ‖v‖ ≤ Real.exp M ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t)) ∧
      IsOuterElement v := by
  have hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖Complex.exp (herglotzIntegralUnit u w)‖ ≤ Real.exp M :=
    fun w hw ↦ by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (re_herglotzIntegralUnit_le hu hM hw)
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun w ↦ Complex.exp (herglotzIntegralUnit u w)) := isBoundedHolomorphicOn_iff.mpr
    ⟨(differentiableOn_herglotzIntegralUnit hu).cexp, Real.exp M, (Real.exp_pos M).le, hbound⟩
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hhol
  have hv_eval : ∀ z : ball (0 : ℂ) 1, v.val z = Complex.exp (herglotzIntegralUnit u z.val) :=
    fun z ↦ coe_toHInftyBanachAlg_apply hhol z
  have hv_bd : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t) := by
    filter_upwards [fatouRadialLimitProperty v, ae_tendsto_re_herglotzIntegralUnit hu]
      with t ⟨_, hL⟩ hH
    have hlim1 : Tendsto (fun r : ℝ ↦
        ‖bcfZeroExtend v.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖radialBoundaryValue v t‖) := by
      rw [hL.radialBoundaryValue_eq]; exact tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL)
    refine tendsto_nhds_unique hlim1 ((Real.continuous_exp.continuousAt.tendsto.comp hH).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hw := mul_toCircle_mem_ball hr0.le hr1 t
    simp only [Function.comp_def, bcfZeroExtend_of_mem v.val hw, hv_eval ⟨_, hw⟩, Complex.norm_exp]
  have hlog_ae : (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue v t‖) =ᵐ[volume] u :=
    hv_bd.mono fun t ht ↦ by dsimp only; rw [ht, Real.log_exp]
  refine ⟨v, hv_eval, (BoundedContinuousFunction.norm_le (Real.exp_pos M).le).mpr fun z ↦ by
      change ‖v.val z‖ ≤ Real.exp M; rw [hv_eval z]; exact hbound z.val z.property, hv_bd,
    ⟨fun z ↦ by rw [hv_eval z]; exact Complex.exp_ne_zero _, fatouRadialLimitProperty v,
      hv_bd.mono fun t ht ↦ norm_pos_iff.mp (by rw [ht]; exact Real.exp_pos _),
      hu.congr hlog_ae.symm, ?_⟩⟩
  rw [hv_eval ⟨0, mem_ball_self zero_lt_one⟩, Complex.norm_exp, Real.log_exp,
    herglotzIntegralUnit_zero, Complex.ofReal_re, integral_congr_ae hlog_ae]

private theorem exists_herglotz_power_factor {h : HInftyBanachAlg (ball (0 : ℂ) 1)} (hh : ‖h‖ ≤ 1)
    {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ G Q : HInftyBanachAlg (ball (0 : ℂ) 1), ‖G‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧ h = G ^ k * Q ∧
      ∀ᵐ t : UnitAddCircle ∂volume,
        ‖radialBoundaryValue h t‖ < δ ^ k → ‖radialBoundaryValue G t‖ = δ := by
  let ε : ℝ := δ ^ k
  have hε_pos : 0 < ε := pow_pos hδ0 k; have hε_lt1 : ε < 1 := pow_lt_one₀ hδ0.le hδ1 hk.ne'
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log (min 1 (max ‖radialBoundaryValue h t‖ ε))
  have hu_low : ∀ t, Real.log ε ≤ u t := fun t ↦
    Real.log_le_log hε_pos (le_min hε_lt1.le (le_max_right _ _))
  have hu_hi : ∀ t, u t ≤ 0 := fun t ↦
    Real.log_nonpos (hε_pos.trans_le (le_min hε_lt1.le (le_max_right _ _))).le (min_le_left _ _)
  have hu_int : Integrable u volume := (integrable_const (-Real.log ε)).mono'
    ((Real.measurable_log.comp_aemeasurable (aemeasurable_const.min
      ((integrable_radialBoundaryValue h).aestronglyMeasurable.norm.aemeasurable.max
        aemeasurable_const))).aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (hu_hi t)]; linarith [hu_low t])
  obtain ⟨G, hG_eval, hG_norm, hG_bd, _⟩ := exists_expHerglotzHInfty (hu_int.div_const (k : ℝ))
    (M := 0) (Eventually.of_forall fun t ↦
      div_nonpos_of_nonpos_of_nonneg (hu_hi t) (Nat.cast_nonneg k))
  obtain ⟨F_inv, hF_eval, _, hF_bd, _⟩ := exists_expHerglotzHInfty hu_int.neg (M := -Real.log ε)
    (Eventually.of_forall fun t ↦ neg_le_neg (hu_low t))
  rw [Real.exp_zero] at hG_norm
  have hGk_inv : G ^ k * F_inv = 1 := by
    have hpow_eval : ∀ (m : ℕ) (z : ball (0 : ℂ) 1), (G ^ m).val z = (G.val z) ^ m := fun m z ↦ by
      induction m with | zero => simp | succ n ih => exact congrArg (· * G.val z) ih
    apply Subtype.ext; ext z
    have hdiv : herglotzIntegralUnit (fun t ↦ u t / (k : ℝ)) z.val =
        herglotzIntegralUnit u z.val / (k : ℂ) := by
      dsimp only [herglotzIntegralUnit]; rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by push_cast; ring)
    change (G ^ k).val z * F_inv.val z = 1
    rw [hpow_eval k z, hG_eval z, hF_eval z, hdiv, herglotzIntegralUnit_neg, ← exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'), ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
  have hQ_norm : ‖h * F_inv‖ ≤ 1 := norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one <|
    by filter_upwards [fatouRadialLimitProperty h, fatouRadialLimitProperty F_inv, hF_bd]
        with t ⟨_, hLh⟩ ⟨_, hLF⟩ hF_eq
       rw [(hLh.mul hLF).radialBoundaryValue_eq, norm_mul, ← hLh.radialBoundaryValue_eq,
         ← hLF.radialBoundaryValue_eq, hF_eq, Pi.neg_apply, Real.exp_neg,
         show Real.exp (u t) = max ‖radialBoundaryValue h t‖ ε by
           dsimp only [u]
           rw [min_eq_right (max_le ((norm_radialBoundaryValue_le_norm h t).trans hh) hε_lt1.le),
             Real.exp_log (hε_pos.trans_le (le_max_right _ _))]]
       exact (mul_inv_le_iff₀ (hε_pos.trans_le (le_max_right _ _))).mpr
         (by rw [one_mul]; exact le_max_left _ _)
  refine ⟨G, h * F_inv, hG_norm, hQ_norm,
    by rw [← mul_assoc, mul_comm (G ^ k), mul_assoc, hGk_inv, mul_one], ?_⟩
  filter_upwards [hG_bd] with t hG_t hlt
  rw [hG_t]; dsimp only [u, ε]
  rw [max_eq_right hlt.le, min_eq_right hε_lt1.le, Real.log_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne'), Real.exp_log hδ0]

private lemma exists_mobius_separation
    {φ ψ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {G : HInftyBanachAlg (ball (0 : ℂ) 1)} (hG_norm : ‖G‖ ≤ 1)
    (hφ_G : ‖φ G‖ ≤ min (1 / 2) (η * (η / 4) / 16)) (hψ_G : 1 - (η / 8) * (η / 4) ≤ ‖ψ G‖) :
    ∃ q : HInftyBanachAlg (ball (0 : ℂ) 1), ‖q‖ ≤ 1 ∧ 2 - 3 * η / 4 ≤ ‖ψ q - φ q‖ := by
  let a : ℝ := 1 - η / 4; have ha_pos : 0 < a := by dsimp [a]; linarith
  have h1a : 1 - a = η / 4 := by dsimp [a]; ring
  have h1a_pos : 0 < 1 - a := by linarith
  have hψG_pos : 0 < ‖ψ G‖ := by nlinarith
  let ω : ℂ := starRingEnd ℂ (ψ G) / (‖ψ G‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by simp [ω, div_self hψG_pos.ne']
  let g_rot : HInftyBanachAlg (ball (0 : ℂ) 1) := ω • G
  have hg_rot_norm : ‖g_rot‖ ≤ 1 := by
    dsimp only [g_rot]; rw [norm_smul, hω_norm, one_mul]; exact hG_norm
  let q_den : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 - algebraMap ℂ _ (a : ℂ) * g_rot
  rcases isUnit_one_sub_of_norm_lt_one (x := algebraMap ℂ _ (a : ℂ) * g_rot) (by
    rw [← Algebra.smul_def, norm_smul, Complex.norm_of_nonneg ha_pos.le]
    nlinarith [norm_nonneg g_rot]) with ⟨u_den, hu_den⟩
  obtain ⟨q, hq_mul⟩ : ∃ q : HInftyBanachAlg (ball (0 : ℂ) 1),
      q * q_den = g_rot - algebraMap ℂ _ (a : ℂ) :=
    ⟨(g_rot - algebraMap ℂ _ (a : ℂ)) * ((u_den⁻¹ : _) : _), by
      dsimp only [q_den]; rw [← hu_den, mul_assoc, u_den.inv_mul, mul_one]⟩
  have hq_norm : ‖q‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le (f := q.val) zero_le_one).mpr fun z ↦ ?_
    let w_z : ℂ := g_rot.val z
    have hw_z : ‖w_z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm g_rot.val z).trans hg_rot_norm
    have hden_pos : 0 < ‖1 - (a : ℂ) * w_z‖ := by
      have h1 : ‖(a : ℂ) * w_z‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg ha_pos.le]; nlinarith [norm_nonneg w_z]
      linarith [norm_sub_norm_le (1 : ℂ) ((a : ℂ) * w_z), norm_one (α := ℂ)]
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w_z (a : ℂ)
    rw [Complex.conj_ofReal, Complex.norm_of_nonneg ha_pos.le] at hid
    have hle_num : ‖w_z - (a : ℂ)‖ ≤ ‖1 - (a : ℂ) * w_z‖ := by
      have : 0 ≤ (1 - ‖w_z‖ ^ 2) * (1 - a ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg w_z]) (by nlinarith)
      nlinarith [norm_nonneg (w_z - (a : ℂ)), norm_nonneg (1 - (a : ℂ) * w_z)]
    have hprod : ‖q.val z‖ * ‖1 - (a : ℂ) * w_z‖ = ‖w_z - (a : ℂ)‖ := by
      have hmul_z := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.val z) hq_mul
      rw [← show q_den.val z = 1 - (a : ℂ) * w_z by
            dsimp [q_den, w_z]; simp [Algebra.algebraMap_eq_smul_one],
        ← show (g_rot - algebraMap ℂ _ (a : ℂ)).val z = w_z - (a : ℂ) by
            dsimp [w_z]; simp [Algebra.algebraMap_eq_smul_one], ← norm_mul]
      exact congrArg Norm.norm (by simpa [Subalgebra.coe_mul] using hmul_z)
    nlinarith
  have hχ_q : ∀ χ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)),
      χ q = (χ g_rot - (a : ℂ)) / (1 - (a : ℂ) * χ g_rot) := fun χ ↦ by
    have hχ1 := congrArg χ hq_mul
    simp only [q_den, map_mul, map_sub, map_one, AlgHomClass.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at hχ1
    refine eq_div_of_mul_eq (fun h0 ↦ ?_) hχ1
    have hn : ‖(a : ℂ) * χ g_rot‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ha_pos.le]
      nlinarith [norm_character_apply_le χ g_rot, norm_nonneg (χ g_rot)]
    rw [← sub_eq_zero.mp h0, norm_one] at hn; exact lt_irrefl 1 hn
  let s : ℝ := ‖ψ G‖; have hs_le1 : s ≤ 1 := (norm_character_apply_le ψ G).trans hG_norm
  have hψ_q_ge : a ≤ (ψ q).re := by
    have hψ_grot : ψ g_rot = (s : ℂ) := by
      dsimp only [g_rot, ω, s]
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hψG_pos.ne']
    rw [hχ_q ψ, hψ_grot, show ((s : ℂ) - (a : ℂ)) / (1 - (a : ℂ) * (s : ℂ)) =
      (((s - a) / (1 - a * s) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
      le_div_iff₀ (by nlinarith : 0 < 1 - a * s)]
    have hnum_le : (1 + a) * (1 - s) ≤ (η / 4) * (1 - a * s) :=
      (mul_le_mul (by linarith) (by dsimp [s]; linarith) (by linarith) zero_le_two).trans <|
        (by rw [h1a]; ring : 2 * ((η / 8) * (η / 4)) = (η / 4) * (1 - a)).trans_le <|
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [h1a]
  have hφ_q_close : ‖φ q + (a : ℂ)‖ ≤ η / 4 := by
    rw [hχ_q φ]; let z₀ : ℂ := φ g_rot
    have hz₀_le : ‖z₀‖ ≤ min (1 / 2) (η * (1 - a) / 16) := by
      dsimp only [z₀, g_rot]; rw [map_smul, norm_smul, hω_norm, one_mul, h1a]; exact hφ_G
    have hden_ge : 1 - a ≤ ‖1 - (a : ℂ) * z₀‖ := by
      have h1 : ‖(a : ℂ) * z₀‖ ≤ a := by
        rw [norm_mul, Complex.norm_of_nonneg ha_pos.le]
        simpa using mul_le_mul_of_nonneg_left
          (hz₀_le.trans ((min_le_left _ _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))) ha_pos.le
      linarith [norm_sub_norm_le (1 : ℂ) ((a : ℂ) * z₀), norm_one (α := ℂ)]
    have hne_den : 1 - (a : ℂ) * z₀ ≠ 0 := norm_ne_zero_iff.mp (h1a_pos.trans_le hden_ge).ne'
    have hid : (z₀ - (a : ℂ)) / (1 - (a : ℂ) * z₀) + (a : ℂ) =
        ((1 - a ^ 2 : ℝ) : ℂ) * z₀ / (1 - (a : ℂ) * z₀) := mul_right_cancel₀ hne_den (by
      rw [add_mul, div_mul_cancel₀ _ hne_den, div_mul_cancel₀ _ hne_den]; push_cast; ring)
    rw [hid, norm_div, norm_mul, Complex.norm_of_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2)]
    calc (1 - a ^ 2) * ‖z₀‖ / ‖1 - (a : ℂ) * z₀‖
        ≤ 2 * ‖z₀‖ / (1 - a) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)) h1a_pos hden_ge
      _ ≤ 2 * (η * (1 - a) / 16) / (1 - a) := by gcongr; exact hz₀_le.trans (min_le_right _ _)
      _ ≤ η / 4 := by rw [show 2 * (η * (1 - a) / 16) / (1 - a) = η / 8 by
          field_simp [h1a_pos.ne']; ring]; linarith
  refine ⟨q, hq_norm, ?_⟩
  have h2 : 2 * a ≤ ‖ψ q + (a : ℂ)‖ :=
    (by simp [Complex.add_re]; linarith : 2 * a ≤ (ψ q + (a : ℂ)).re).trans (Complex.re_le_norm _)
  have h3 := norm_sub_norm_le (ψ q + (a : ℂ)) (φ q + (a : ℂ))
  rw [show (ψ q + (a : ℂ)) - (φ q + (a : ℂ)) = ψ q - φ q by ring] at h3; linarith [h1a]

/-- **Hoffman's Shilov–Gleason Triviality Theorem**: every boundary ultrafilter character on
$\mathbb{T}$ belongs to `Complex.trivialGleasonLocus`. -/
theorem boundaryUltrafilterCharacter_mem_trivialGleasonLocus
    (U : Ultrafilter UnitAddCircle) (hU : (U : Filter UnitAddCircle) ≤ ae volume) :
    boundaryUltrafilterCharacter fatouRadialLimitProperty U hU ∈ trivialGleasonLocus := by
  let φ := boundaryUltrafilterCharacter fatouRadialLimitProperty U hU
  rw [mem_trivialGleasonLocus_iff]; intro ψ hpart; by_contra hne
  obtain ⟨f₀, hf₀_ne⟩ : ∃ f₀ : HInftyBanachAlg (ball (0 : ℂ) 1), ψ f₀ ≠ φ f₀ := by
    by_contra! hall; exact hne (Subtype.ext (DFunLike.ext _ _ hall))
  let h₁ : HInftyBanachAlg (ball (0 : ℂ) 1) := f₀ - algebraMap ℂ _ (φ f₀)
  have hφ_h₁ : φ h₁ = 0 := by simp [h₁, AlgHomClass.commutes]
  have hψ_h₁ : ψ h₁ ≠ 0 := by simpa [h₁, sub_ne_zero, AlgHomClass.commutes] using hf₀_ne
  let Mh : ℝ := ‖h₁‖ + 1; have hMh_pos : 0 < Mh := by dsimp [Mh]; positivity
  let h : HInftyBanachAlg (ball (0 : ℂ) 1) := ((Mh⁻¹ : ℝ) : ℂ) • h₁
  have hh_norm : ‖h‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hMh_pos.le), inv_mul_le_iff₀ hMh_pos]
    dsimp [Mh]; linarith
  have hφ_h : φ h = 0 := by dsimp only [h]; rw [map_smul, hφ_h₁, smul_zero]
  let c₀ : ℝ := ‖ψ h‖
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀, h]; rw [map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hMh_pos.le)]
    exact mul_pos (inv_pos.mpr hMh_pos) (norm_pos_iff.mpr hψ_h₁)
  let η : ℝ := (2 - gleasonDist φ ψ) / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith [inSameGleasonPart_iff.mp hpart]
  have hη_lt1 : η < 1 := by dsimp [η]; linarith [gleasonDist_nonneg φ ψ]
  let ρ : ℝ := 1 - (η / 8) * (η / 4)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith
  have hρ1 : ρ < 1 := sub_lt_self 1 (by positivity)
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
    (gt_mem_nhds hc₀_pos)).exists
  let k : ℕ := k₀ + 1; let δ : ℝ := min (1 / 2) (η * (η / 4) / 16)
  have hk_pow : ρ ^ k ≤ c₀ := (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ k₀)).trans hk₀.le
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨G, Q, hG_norm, hQ_norm, hfac, hG_bd⟩ := exists_herglotz_power_factor hh_norm
    (Nat.succ_pos k₀) hδ_pos ((min_le_left _ _).trans_lt (by norm_num))
  have hφ_G_le : ‖φ G‖ ≤ δ := by
    have htend_h : Tendsto (radialBoundaryValue h) (U : Filter UnitAddCircle) (𝓝 0) := by
      rw [← hφ_h, boundaryUltrafilterCharacter_apply]; exact tendsto_boundaryUltrafilterLimit U h
    have hev_h : ∀ᶠ t in (U : Filter UnitAddCircle), ‖radialBoundaryValue h t‖ < δ ^ k :=
      (tendsto_norm.comp htend_h).eventually (gt_mem_nhds (by simpa using pow_pos hδ_pos k))
    exact le_of_eq (tendsto_nhds_unique (tendsto_norm.comp (tendsto_boundaryUltrafilterLimit U G))
      (tendsto_const_nhds.congr'
        (by filter_upwards [hU hG_bd, hev_h] with _ himp hlt; exact (himp hlt).symm)))
  have hψ_Gk_ge : c₀ ≤ ‖ψ G‖ ^ k := by
    have : c₀ = ‖ψ G‖ ^ k * ‖ψ Q‖ := by
      dsimp [c₀]; rw [hfac, map_mul, map_pow, norm_mul, norm_pow]
    nlinarith [(norm_character_apply_le ψ Q).trans hQ_norm, pow_nonneg (norm_nonneg (ψ G)) k]
  obtain ⟨q, hq_norm, hq_sep⟩ := exists_mobius_separation hη_pos hη_lt1 hG_norm hφ_G_le
    (le_of_pow_le_pow_left₀ (Nat.succ_pos k₀).ne' (norm_nonneg _) (hk_pow.trans hψ_Gk_ge))
  have hgd := norm_sub_le_gleasonDist φ ψ hq_norm
  rw [norm_sub_rev] at hgd; dsimp only [η] at hη_pos hq_sep; linarith

/-- The trivial Gleason locus $X_{\mathrm{triv}} \subseteq \mathfrak{M}(H^\infty_b(B(0, 1)))$ is
unconditionally non-empty. -/
theorem nonempty_trivialGleasonLocus : trivialGleasonLocus.Nonempty := by
  obtain ⟨U, hU⟩ := exists_ultrafilter_le_ae_unitAddCircle
  exact ⟨boundaryUltrafilterCharacter fatouRadialLimitProperty U hU,
    boundaryUltrafilterCharacter_mem_trivialGleasonLocus U hU⟩

private lemma ae_ne_zero_radialBoundaryValue {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : g ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂volume, radialBoundaryValue g t ≠ 0 := by
  obtain ⟨x, hx, hrad⟩ := exists_hardySpace_ae_radial_eq g
  have hx_ne : x ≠ 0 := fun hx0 ↦ hg (Subtype.ext (by
    ext z; change g.val z = 0; rw [← bcfZeroExtend_of_mem g.val z.property, ← hx z.val z.property]
    exact (TauCeti.HardySpace.eqOn_diskFunction_zero_iff x).2 hx0 z.property))
  have hne : ∀ᵐ t : UnitAddCircle ∂volume,
      ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ≠ 0 := by
    rw [volume_eq_haarAddCircle]; exact TauCeti.HardySpace.ae_ne_zero hx_ne
  filter_upwards [hrad, hne] with t ht hx0; rwa [ht.radialBoundaryValue_eq]

private lemma integrable_log_norm_radialBoundaryValue {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg : g ≠ 0) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue g t‖) volume := by
  set M : ℝ := max 1 ‖g‖; have hM1 : 1 ≤ M := le_max_left _ _
  have hF_an : AnalyticOnNhd ℂ (bcfZeroExtend g.val) (ball (0 : ℂ) 1) :=
      g.property.analyticOnNhd isOpen_ball
  obtain ⟨L, hL⟩ := hF_an.exists_forall_le_circleAverage_log_norm (by norm_num : (0 : ℝ) < 1 / 2)
  let r : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) / ((n : ℝ) + 1)
  have hr_mem : ∀ n : ℕ, r n ∈ Ico (1 / 2 : ℝ) 1 := fun n ↦
    ⟨by have : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := div_le_self (by norm_num) (by linarith)
        dsimp [r]; linarith, sub_lt_self 1 (by positivity)⟩
  have hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [r, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)))
      (Eventually.of_forall fun n ↦ (hr_mem n).2)
  let φ : UnitAddCircle → ℝ := fun t ↦ Real.log M - Real.log ‖radialBoundaryValue g t‖
  let φn : ℕ → UnitAddCircle → ℝ := fun n t ↦
    Real.log M - Real.log ‖bcfZeroExtend g.val ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖
  have hφn_nn : ∀ n t, 0 ≤ φn n t := fun n t ↦ by
    dsimp only [φn]; set z : ℂ := (r n : ℂ) * (AddCircle.toCircle t : ℂ)
    rcases eq_or_ne (bcfZeroExtend g.val z) 0 with h0 | hne
    · rw [h0, norm_zero, Real.log_zero, sub_zero]; exact Real.log_nonneg hM1
    · exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr hne)
        ((norm_bcfZeroExtend_le_norm g z).trans (le_max_right 1 ‖g‖)))
  have hlog_n_int : ∀ n, Integrable (fun t : UnitAddCircle ↦
      Real.log ‖bcfZeroExtend g.val ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖) volume := fun n ↦ by
    have hr0 : 0 < r n := by linarith [(hr_mem n).1]
    have hci : CircleIntegrable (fun z ↦ Real.log ‖bcfZeroExtend g.val z‖) 0 (r n) :=
      (hF_an.mono (by rw [abs_of_pos hr0]; exact sphere_subset_ball (hr_mem n).2)).meromorphicOn
        |>.circleIntegrable_log_norm
    have hint1 : IntervalIntegrable (fun x : ℝ ↦
        Real.log ‖bcfZeroExtend g.val (circleMap 0 (r n) (2 * Real.pi * x))‖) volume 0 1 := by
      simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
    have hcont : Continuous fun t : UnitAddCircle ↦
        bcfZeroExtend g.val ((r n : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      g.property.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        fun t ↦ mul_toCircle_mem_ball hr0.le (hr_mem n).2 t
    rw [← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure
      (Real.measurable_log.comp hcont.norm.measurable).aestronglyMeasurable
      AddCircle.measurable_mk'.aemeasurable).mpr ?_
    simpa only [IntegrableOn, Function.comp_def, zero_add,
      show ∀ x : ℝ, (r n : ℂ) * (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
        circleMap 0 (r n) (2 * Real.pi * x) from fun x ↦ by
          simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  have hlint_le : ∀ n, ∫⁻ t : UnitAddCircle, ENNReal.ofReal (φn n t) ≤
      ENNReal.ofReal (Real.log M - L) := fun n ↦ by
    have hφn_int : Integrable (φn n) volume := (integrable_const _).sub (hlog_n_int n)
    rw [← ofReal_integral_eq_lintegral_ofReal hφn_int (Eventually.of_forall (hφn_nn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub (integrable_const _) (hlog_n_int n), integral_const, probReal_univ, one_smul,
      volume_eq_haarAddCircle]
    have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z ↦ Real.log ‖bcfZeroExtend g.val z‖) 0 (r n)
    simp only [add_zero] at htr; rw [htr]; linarith [hL (r n) (hr_mem n)]
  have hφ_lint : ∫⁻ t : UnitAddCircle, ENNReal.ofReal (φ t) < ⊤ := by
    have hlim_ae : ∀ᵐ t : UnitAddCircle ∂volume,
        ENNReal.ofReal (φ t) = liminf (fun n ↦ ENNReal.ofReal (φn n t)) atTop := by
      filter_upwards [fatouRadialLimitProperty g, ae_ne_zero_radialBoundaryValue hg]
        with t ⟨_, hL0⟩ hne0
      have hnt := (tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL0)).comp hr_tend
      rw [← hL0.radialBoundaryValue_eq] at hnt
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub
        ((Real.continuousAt_log (norm_pos_iff.mpr hne0).ne').tendsto.comp hnt))).liminf_eq.symm
    exact (lintegral_congr_ae hlim_ae).trans_le (lintegral_liminf_le' fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((integrable_const _).sub (hlog_n_int n)).aemeasurable) |>.trans_lt <|
      (liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (hlint_le n)).trans_lt ENNReal.ofReal_lt_top
  have hφ_int : Integrable φ volume :=
    ⟨aestronglyMeasurable_const.sub (Real.measurable_log.comp_aemeasurable
        (integrable_radialBoundaryValue g).aestronglyMeasurable.norm.aemeasurable
      ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ((ae_ne_zero_radialBoundaryValue hg).mono fun t ht ↦
        sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr ht)
          ((norm_radialBoundaryValue_le_norm g t).trans (le_max_right _ _))))).mpr hφ_lint⟩
  rw [show (fun t : UnitAddCircle ↦ Real.log ‖radialBoundaryValue g t‖) =
      fun t ↦ Real.log M - φ t from funext fun _ ↦ by dsimp [φ]; ring]
  exact (integrable_const _).sub hφ_int

private lemma norm_le_exp_re_herglotzIntegralUnit {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg : g ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖bcfZeroExtend g.val w‖ ≤
      Real.exp (herglotzIntegralUnit (fun t ↦ Real.log ‖radialBoundaryValue g t‖) w).re := by
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue g t‖
  have hu : Integrable u volume := integrable_log_norm_radialBoundaryValue hg
  set M : ℝ := max 1 ‖g‖; have hM1 : 1 ≤ M := le_max_left _ _
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let un : ℕ → UnitAddCircle → ℝ := fun n t ↦ Real.log (max ‖radialBoundaryValue g t‖ (ε n))
  have hun_int : ∀ n, Integrable (un n) volume := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    refine (integrable_const (max |Real.log (ε n)| |Real.log M|)).mono'
      ((Real.measurable_log.comp_aemeasurable
        ((integrable_radialBoundaryValue g).aestronglyMeasurable.norm.aemeasurable.max
          aemeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    have hhi : max ‖radialBoundaryValue g t‖ (ε n) ≤ M := max_le
      ((norm_radialBoundaryValue_le_norm g t).trans (le_max_right _ _))
      ((inv_le_one_of_one_le₀ (by linarith)).trans hM1)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log hε0 (le_max_right _ _))),
      (Real.log_le_log (hε0.trans_le (le_max_right _ _)) hhi).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hstep : ∀ n,
      ‖bcfZeroExtend g.val w‖ ≤ Real.exp (herglotzIntegralUnit (un n) w).re := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    obtain ⟨Fn, hFn_eval, _, hFn_bd, _⟩ := exists_expHerglotzHInfty (hun_int n).neg
      (M := -Real.log (ε n)) (Eventually.of_forall fun _ ↦
        neg_le_neg (Real.log_le_log hε0 (le_max_right _ _)))
    have hprod_le1 : ‖g * Fn‖ ≤ 1 := norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one <|
      by filter_upwards [fatouRadialLimitProperty g, fatouRadialLimitProperty Fn, hFn_bd]
          with t ⟨_, hLg⟩ ⟨_, hLF⟩ hF_eq
         rw [(hLg.mul hLF).radialBoundaryValue_eq, norm_mul, ← hLg.radialBoundaryValue_eq,
           ← hLF.radialBoundaryValue_eq, hF_eq, Pi.neg_apply, Real.exp_neg,
           Real.exp_log (hε0.trans_le (le_max_right _ _))]
         exact (mul_inv_le_iff₀ (hε0.trans_le (le_max_right _ _))).mpr
           (by rw [one_mul]; exact le_max_left _ _)
    have hval := (BoundedContinuousFunction.norm_coe_le_norm (g * Fn).val ⟨w, hw⟩).trans hprod_le1
    change ‖g.val ⟨w, hw⟩ * Fn.val ⟨w, hw⟩‖ ≤ 1 at hval
    rw [norm_mul, hFn_eval ⟨w, hw⟩, herglotzIntegralUnit_neg, Complex.norm_exp, Complex.neg_re,
      Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hval
    rwa [bcfZeroExtend_of_mem g.val hw]
  have hK_cont := TauCeti.continuous_poissonKernel_toCircle (T := 1) (mem_ball_zero_iff.mp hw)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hdct : Tendsto (fun n ↦ (herglotzIntegralUnit (un n) w).re) atTop
      (𝓝 (herglotzIntegralUnit u w).re) := by
    simp_rw [re_herglotzIntegralUnit (hun_int _) hw, re_herglotzIntegralUnit hu hw]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ MK * (|u s| + |Real.log M|))
      (fun n ↦ hK_cont.aestronglyMeasurable.mul (hun_int n).aestronglyMeasurable)
      ((hu.norm.add (integrable_const |Real.log M|)).const_mul MK) (fun n ↦ ?_) ?_
    · filter_upwards [ae_ne_zero_radialBoundaryValue hg] with s hs
      have h1 : u s ≤ un n s := Real.log_le_log (norm_pos_iff.mpr hs) (le_max_left _ _)
      have h2 : un n s ≤ Real.log M :=
        Real.log_le_log ((norm_pos_iff.mpr hs).trans_le (le_max_left _ _))
          (max_le ((norm_radialBoundaryValue_le_norm g s).trans (le_max_right _ _))
            ((inv_le_one_of_one_le₀ (by linarith)).trans hM1))
      rw [norm_mul, Real.norm_eq_abs (un n s)]
      exact mul_le_mul (hMK s (mem_univ s)) (abs_le.mpr
        ⟨by linarith [neg_abs_le (u s), abs_nonneg (Real.log M)],
          by linarith [le_abs_self (Real.log M), abs_nonneg (u s)]⟩) (abs_nonneg _)
        ((norm_nonneg _).trans (hMK 0 (mem_univ 0)))
    · filter_upwards [ae_ne_zero_radialBoundaryValue hg] with s hs
      have hmax : Tendsto (fun n ↦ max ‖radialBoundaryValue g s‖ (ε n)) atTop
          (𝓝 ‖radialBoundaryValue g s‖) := by
        conv_rhs => rw [← max_eq_left (norm_nonneg (radialBoundaryValue g s))]
        exact tendsto_const_nhds.max
          (by simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log (norm_pos_iff.mpr hs).ne').tendsto.comp hmax)
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hdct)
    (Eventually.of_forall hstep)

private lemma isOuterElement_unit (u : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
    IsOuterElement (u : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := u; let g : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑(u⁻¹)
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hfg : ∀ z : ball (0 : ℂ) 1, f.val z * g.val z = 1 := fun z ↦
    congrArg (fun h : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ h.val z) u.mul_inv
  have hf_ne : ∀ z : ball (0 : ℂ) 1, f.val z ≠ 0 := fun z h0 ↦
    zero_ne_one (by have := hfg z; rwa [h0, zero_mul] at this)
  have hf0 : f ≠ 0 := fun h0 ↦ hf_ne z0 (by rw [h0]; rfl)
  have hg0 : g ≠ 0 := fun h0 ↦ by have := hfg z0; rw [h0] at this; simp at this
  refine ⟨hf_ne, fatouRadialLimitProperty f, ae_ne_zero_radialBoundaryValue hf0,
    integrable_log_norm_radialBoundaryValue hf0, ?_⟩
  have h1 := norm_le_exp_re_herglotzIntegralUnit hf0 z0.property
  have h2 := norm_le_exp_re_herglotzIntegralUnit hg0 z0.property
  rw [bcfZeroExtend_of_mem f.val z0.property, herglotzIntegralUnit_zero, Complex.ofReal_re] at h1
  rw [bcfZeroExtend_of_mem g.val z0.property, herglotzIntegralUnit_zero, Complex.ofReal_re] at h2
  have hg_pos0 : 0 < ‖g.val z0‖ := norm_pos_iff.mpr fun h0 ↦
    zero_ne_one (by have := hfg z0; rwa [h0, mul_zero] at this)
  have hle1 := (Real.log_le_log (norm_pos_iff.mpr (hf_ne z0)) h1).trans_eq (Real.log_exp _)
  have hle2 := (Real.log_le_log hg_pos0 h2).trans_eq (Real.log_exp _)
  have h0_eq : Real.log ‖g.val z0‖ = -Real.log ‖f.val z0‖ := by
    have := congrArg Real.log (show ‖f.val z0‖ * ‖g.val z0‖ = 1 by rw [← norm_mul, hfg, norm_one])
    rw [Real.log_mul (norm_pos_iff.mpr (hf_ne z0)).ne' hg_pos0.ne', Real.log_one] at this; linarith
  have hint_eq : ∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue g t‖ =
      -∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue f t‖ := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [fatouRadialLimitProperty f, fatouRadialLimitProperty g,
      ae_ne_zero_radialBoundaryValue hf0, ae_ne_zero_radialBoundaryValue hg0]
      with t ⟨_, hLf⟩ ⟨_, hLg⟩ hfn hgn
    have hm := hLf.mul hLg; rw [show f * g = 1 from u.mul_inv] at hm
    have h1' := hm.radialBoundaryValue_eq
    rw [radialBoundaryValue_one, ← hLf.radialBoundaryValue_eq, ← hLg.radialBoundaryValue_eq] at h1'
    have := congrArg Real.log (show ‖radialBoundaryValue f t‖ * ‖radialBoundaryValue g t‖ = 1 by
      rw [← norm_mul, ← h1', norm_one])
    rw [Real.log_mul (norm_pos_iff.mpr hfn).ne' (norm_pos_iff.mpr hgn).ne', Real.log_one] at this
    linarith
  linarith

private lemma exists_inner_outer_mul_eq_aux {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : g ≠ 0) :
    ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement C ∧ IsOuterElement v ∧ g = C * v := by
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue g t‖
  have hu : Integrable u volume := integrable_log_norm_radialBoundaryValue hg
  obtain ⟨v, hv_eval, _, hv_bd, hv_outer⟩ := exists_expHerglotzHInfty hu (M := Real.log (max 1 ‖g‖))
    ((ae_ne_zero_radialBoundaryValue hg).mono fun t ht ↦ Real.log_le_log (norm_pos_iff.mpr ht)
      ((norm_radialBoundaryValue_le_norm g t).trans (le_max_right _ _)))
  let CMap : ℂ → ℂ := fun w ↦ bcfZeroExtend g.val w / Complex.exp (herglotzIntegralUnit u w)
  have hC_le1 : ∀ w ∈ ball (0 : ℂ) 1, ‖CMap w‖ ≤ 1 := fun w hw ↦ by
    dsimp only [CMap]; rw [norm_div, Complex.norm_exp, div_le_one (Real.exp_pos _)]
    exact norm_le_exp_re_herglotzIntegralUnit hg hw
  have hC_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) CMap := isBoundedHolomorphicOn_iff.mpr
    ⟨g.property.div (differentiableOn_herglotzIntegralUnit hu).cexp fun _ _ ↦ Complex.exp_ne_zero _,
      1, zero_le_one, hC_le1⟩
  let C : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hC_hol
  have hfac : g = C * v := Subtype.ext <| by
    ext z; change g.val z = C.val z * v.val z; rw [coe_toHInftyBanachAlg_apply hC_hol z, hv_eval z]
    dsimp only [CMap]; rw [bcfZeroExtend_of_mem g.val z.property, div_mul_cancel₀ _
        (Complex.exp_ne_zero _)]
  refine ⟨C, v, ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hC_le1 z.val
      z.property, ?_⟩,
    hv_outer, hfac⟩
  filter_upwards [fatouRadialLimitProperty C, fatouRadialLimitProperty v,
    ae_ne_zero_radialBoundaryValue hg, hv_bd] with t ⟨LC, hLC⟩ ⟨Lv, hLv⟩ hgn hv_eq
  have hmul := hLC.mul hLv; rw [← hfac] at hmul
  have hneq : ‖radialBoundaryValue g t‖ = ‖LC‖ * ‖radialBoundaryValue g t‖ := by
    have h1 := hmul.radialBoundaryValue_eq; rw [← hLv.radialBoundaryValue_eq] at h1
    conv_lhs => rw [h1, norm_mul, hv_eq, Real.exp_log (norm_pos_iff.mpr hgn)]
  exact ⟨LC, hLC, by have hpos := norm_pos_iff.mpr hgn; nlinarith⟩

private lemma isUnit_of_isOuterElement_of_ae_le_norm_aux
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v) {η : ℝ} (hη : 0 < η)
    (hlow : ∀ᵐ t : UnitAddCircle ∂volume, η ≤ ‖radialBoundaryValue v t‖) : IsUnit v := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv.1 ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialBoundaryValue v t‖
  let CMap : ℂ → ℂ := fun w ↦ bcfZeroExtend v.val w / Complex.exp (herglotzIntegralUnit u w)
  have hC0 : ‖CMap 0‖ = 1 := by
    dsimp only [CMap]
    rw [norm_div, bcfZeroExtend_of_mem v.val (mem_ball_self zero_lt_one), herglotzIntegralUnit_zero,
      Complex.norm_exp, Complex.ofReal_re, ← hv.2.2.2.2,
      Real.exp_log (norm_pos_iff.mpr (hv.1 _)), div_self (norm_pos_iff.mpr (hv.1 _)).ne']
  have hC_diff : DifferentiableOn ℂ CMap (ball (0 : ℂ) 1) :=
    v.property.div (differentiableOn_herglotzIntegralUnit hv.2.2.2.1).cexp fun _ _ ↦
        Complex.exp_ne_zero _
  have hnorm_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hC_diff (mem_ball_self zero_lt_one)
    fun w hw ↦ by
      change ‖CMap w‖ ≤ ‖CMap 0‖; rw [hC0]
      dsimp only [CMap]; rw [norm_div, Complex.norm_exp, div_le_one (Real.exp_pos _)]
      exact norm_le_exp_re_herglotzIntegralUnit hv0 hw
  refine (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound v).mpr ⟨η, hη, fun z ↦ ?_⟩
  have hz1 : ‖CMap z.val‖ = 1 := (hnorm_eq z.property).trans hC0
  dsimp only [CMap] at hz1
  rw [norm_div, bcfZeroExtend_of_mem v.val z.property, Complex.norm_exp,
    div_eq_one_iff_eq (Real.exp_pos _).ne'] at hz1
  rw [hz1, ← Real.exp_log hη]
  exact Real.exp_le_exp.mpr (le_re_herglotzIntegralUnit hv.2.2.2.1
    (hlow.mono fun _ ht ↦ Real.log_le_log hη ht) z.property)

private lemma isUnit_of_isOuterElement_of_forall_trivialGleasonLocus_ne_zero_aux
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v)
    (hne : ∀ φ ∈ trivialGleasonLocus, φ v ≠ 0) : IsUnit v := by
  by_contra hnot
  let E : ℕ → Set UnitAddCircle :=
    fun k ↦ {t : UnitAddCircle | ‖radialBoundaryValue v t‖ < ((k : ℝ) + 1)⁻¹}
  have hE_not_null : ∀ k : ℕ, volume (E k) ≠ 0 := fun k hk0 ↦ hnot <|
    isUnit_of_isOuterElement_of_ae_le_norm_aux hv (η := ((k : ℝ) + 1)⁻¹) (by positivity)
      (ae_iff.mpr (measure_mono_null (fun _ ht ↦ not_le.mp ht) hk0))
  let F : Filter UnitAddCircle := ae volume ⊓ ⨅ k : ℕ, 𝓟 (E k)
  have hdir : Directed (· ≥ ·) fun k : ℕ ↦ 𝓟 (E k) :=
    directed_of_isDirected_le fun i j hij ↦ Filter.principal_mono.mpr fun _ ht ↦
      lt_of_lt_of_le ht (show ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ from inv_anti₀ (by positivity)
        (by gcongr))
  have hF_neBot : F.NeBot := Filter.forall_mem_nonempty_iff_neBot.mp fun A hA ↦ by
    rcases Filter.mem_inf_iff.mp hA with ⟨S, hS, T, hT, rfl⟩
    obtain ⟨k, hkT⟩ := (Filter.mem_iInf_of_directed hdir T).mp hT
    rw [Filter.mem_principal] at hkT; by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    exact hE_not_null k (measure_mono_null (show E k ⊆ Sᶜ from fun t htE htS ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj t ⟨htS, hkT htE⟩) (mem_ae_iff.mp hS))
  let U : Ultrafilter UnitAddCircle := Ultrafilter.of F
  have hU_le : (U : Filter UnitAddCircle) ≤ F := Ultrafilter.of_le F
  refine hne _ (boundaryUltrafilterCharacter_mem_trivialGleasonLocus U (hU_le.trans inf_le_left))
    (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  rw [zero_add]; obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  exact (le_of_tendsto (tendsto_norm.comp (tendsto_boundaryUltrafilterLimit U v))
    (Filter.eventually_iff_exists_mem.mpr ⟨E k,
      hU_le (Filter.mem_inf_of_right (Filter.mem_iInf_of_mem k (Filter.mem_principal_self _))),
      fun _ ht ↦ ht.le⟩)).trans ((inv_le_comm₀ (by positivity) hε).mpr (by linarith))

/-- **Beurling–Hoffman Hardy Outer Property** under standard Lean axioms: establishes Fatou's
radial limit theorem, outerness of units, non-emptiness of `Complex.trivialGleasonLocus`,
Beurling inner–outer factorization, and both outer invertibility criteria on
$H^\infty_b(B(0, 1))$. -/
theorem beurlingHardyOuterProperty :
    (∀ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L) ∧
    (∀ u : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ,
      IsOuterElement (u : HInftyBanachAlg (ball (0 : ℂ) 1))) ∧
    trivialGleasonLocus.Nonempty ∧
    (∀ g : HInftyBanachAlg (ball (0 : ℂ) 1), g ≠ 0 →
      ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
        IsInnerElement C ∧ IsOuterElement v ∧ g = C * v) ∧
    (∀ v : HInftyBanachAlg (ball (0 : ℂ) 1), IsOuterElement v →
      ∀ η : ℝ, 0 < η → (∀ᵐ t : UnitAddCircle ∂volume, η ≤ ‖radialBoundaryValue v t‖) →
      IsUnit v) ∧
    (∀ v : HInftyBanachAlg (ball (0 : ℂ) 1), IsOuterElement v →
      (∀ φ ∈ trivialGleasonLocus, φ v ≠ 0) → IsUnit v) :=
  ⟨fatouRadialLimitProperty, isOuterElement_unit, nonempty_trivialGleasonLocus,
    fun _ hg ↦ exists_inner_outer_mul_eq_aux hg,
    fun _ hv _ hη hlow ↦ isUnit_of_isOuterElement_of_ae_le_norm_aux hv hη hlow,
    fun _ hv hne ↦ isUnit_of_isOuterElement_of_forall_trivialGleasonLocus_ne_zero_aux hv hne⟩

/-- Every unit $u \in H^\infty_b(B(0, 1))$ is unconditionally outer. -/
theorem isOuterElement_of_isUnit {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    IsOuterElement u := by
  rcases hu with ⟨u', rfl⟩; exact isOuterElement_unit u'

/-- **Beurling Inner–Outer Factorization**: every non-zero $g \in H^\infty_b(B(0, 1))$ factors
unconditionally as $g = C v$ with $C$ inner and $v$ outer. -/
theorem exists_inner_outer_mul_eq {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : g ≠ 0) :
    ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement C ∧ IsOuterElement v ∧ g = C * v :=
  exists_inner_outer_mul_eq_aux hg

/-- Every outer element $v \in H^\infty_b(B(0, 1))$ bounded below a.e. on $\mathbb{T}$ by $\eta > 0$
is unconditionally invertible in $H^\infty_b(B(0, 1))$. -/
theorem isUnit_of_isOuterElement_of_ae_le_norm {v : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : IsOuterElement v) {η : ℝ} (hη : 0 < η)
    (hlow : ∀ᵐ t : UnitAddCircle ∂volume, η ≤ ‖radialBoundaryValue v t‖) : IsUnit v :=
  isUnit_of_isOuterElement_of_ae_le_norm_aux hv hη hlow

/-- **Hoffman's Outer Invertibility Criterion**: an outer element $v \in H^\infty_b(B(0, 1))$ is
unconditionally invertible if and only if $\varphi(v) \ne 0$ for every
$\varphi \in X_{\mathrm{triv}}$. -/
theorem isUnit_of_isOuterElement_iff_forall_trivialGleasonLocus_ne_zero
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v) :
    IsUnit v ↔ ∀ φ ∈ trivialGleasonLocus, φ v ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ φ _ h0 ↦ ?_,
    isUnit_of_isOuterElement_of_forall_trivialGleasonLocus_ne_zero_aux hv⟩
  have h1 : φ ((u : HInftyBanachAlg (ball (0 : ℂ) 1)) *
      (↑(u⁻¹) : HInftyBanachAlg (ball (0 : ℂ) 1))) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul, hu, h0, zero_mul] at h1; exact zero_ne_one h1

/-- Outer function with prescribed bounded-above integrable log-modulus $u$ on $\mathbb{T}$. -/
theorem exists_outer_exp_radialBoundaryValue_eq {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) :
    ∃ v : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖v‖ ≤ Real.exp M ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t)) ∧
      IsOuterElement v := by
  obtain ⟨v, _, hnorm, hbd, houter⟩ := exists_expHerglotzHInfty hu hM
  exact ⟨v, hnorm, hbd, houter⟩

/-- The Fatou radial boundary value of any element of $H^\infty_b(B(0, 1))$ is integrable on
$\mathbb{T}$. -/
theorem integrable_radialBoundaryValue_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Integrable (radialBoundaryValue f) volume :=
  integrable_radialBoundaryValue f

/-- Existence of a bounded outer function in $H^\infty_b(B(0, 1))$ with prescribed integrable
log-modulus bounded above a.e. on $\mathbb{T}$. -/
theorem exists_outer_norm_le_and_ae_radialBoundaryValue_eq {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) :
    ∃ v : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖v‖ ≤ Real.exp M ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue v t‖ = Real.exp (u t)) ∧
      IsOuterElement v := by
  obtain ⟨v, _, hnorm, hbd, houter⟩ := exists_expHerglotzHInfty hu hM
  exact ⟨v, hnorm, hbd, houter⟩

end BeurlingHardyOuter

end Complex

end
