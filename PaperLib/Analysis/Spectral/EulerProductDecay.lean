module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Spectral.HolomorphicCalculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential Semigroup Decay and Euler-Product Decay in Banach Algebras

When an element $a$ of a unital complex Banach algebra $\mathcal{A}$ has spectrum strictly inside
the open right half-plane ($\mathrm{Re}(z) \ge \delta > 0$ for all $z \in \sigma(a)$), the
analytic semigroup $t \mapsto \exp(-t a)$ decays exponentially for $t \ge 0$, and the commutative
Euler products $\prod_{j=i+1}^k (1 - j^{-1} a)$ satisfy the power-law norm bound
$O(((i+1)/(k+1))^p)$ uniformly for $1 \le i \le k$ (Walk–Zsidó, 1989).

## Main declarations

- `NormedSpace.norm_exp_neg_smul_le_of_spectralAbscissa_pos`: exponential decay of
  $\|\exp(-t a)\|$ for $t \ge 0$ when $\inf_{z \in \sigma(a)} \mathrm{Re}(z) \ge \delta > 0$.
- `NormedSpace.norm_eulerProduct_le_of_spectralAbscissa_pos`: power-law decay of
  $\|\prod_{j=i+1}^k (1 - j^{-1} a)\|$ in a unital complex Banach algebra.
- `ContinuousLinearMap.norm_eulerProduct_le_of_complexify_spectralAbscissa_pos`: real Banach-space
  bounded linear operator corollary via `ContinuousLinearMap.complexify`.
- `NormedSpace.norm_eulerProduct_complex_le` and `ContinuousLinearMap.norm_eulerProduct_id_le`:
  concrete scalar complex and real identity operator specializations.

## References

* Fouad Maouche, *An hybrid deterministic-stochastic iterative procedure to solve the heat
  equation*, arXiv:2210.02536 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped NNReal

namespace NormedSpace

private lemma commute_one_sub_right {𝒜 : Type*} [Ring 𝒜] {x y : 𝒜} (h : Commute x y) :
    Commute x (1 - y) :=
  (Commute.one_right x).sub_right h

private lemma commute_one_sub_left {𝒜 : Type*} [Ring 𝒜] {x y : 𝒜} (h : Commute x y) :
    Commute (1 - x) y :=
  (Commute.one_left y).sub_left h

private lemma commute_one_sub {𝒜 : Type*} [Ring 𝒜] {x y : 𝒜} (h : Commute x y) :
    Commute (1 - x) (1 - y) :=
  (Commute.one_right (1 - x)).sub_right (commute_one_sub_left h)

section BanachAlgebra

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

omit [CompleteSpace 𝒜] in
private lemma isUnit_mul_iff (x : 𝒜) :
    IsUnit (ContinuousLinearMap.mul ℂ 𝒜 x) ↔ IsUnit x := by
  constructor
  · rintro ⟨u, hu⟩
    let y : 𝒜 := (↑u⁻¹ : 𝒜 →L[ℂ] 𝒜) 1
    have hxy : x * y = 1 := by
      have h1 : (ContinuousLinearMap.mul ℂ 𝒜 x) y = (1 : 𝒜 →L[ℂ] 𝒜) 1 := by
        rw [← hu]
        exact congr_arg (fun f : 𝒜 →L[ℂ] 𝒜 ↦ f 1) u.mul_inv
      simpa [ContinuousLinearMap.mul_apply'] using h1
    have hyx : y * x = 1 := by
      have h1 : (ContinuousLinearMap.mul ℂ 𝒜 x) (y * x) =
          (ContinuousLinearMap.mul ℂ 𝒜 x) 1 := by
        simp [ContinuousLinearMap.mul_apply', ← mul_assoc, hxy]
      rw [← hu] at h1
      have h2 := congr_arg (↑u⁻¹ : 𝒜 →L[ℂ] 𝒜) h1
      have h3 : ∀ v : 𝒜, (↑u⁻¹ : 𝒜 →L[ℂ] 𝒜) ((u : 𝒜 →L[ℂ] 𝒜) v) = v := fun v ↦ by
        change ((u⁻¹ * u : (𝒜 →L[ℂ] 𝒜)ˣ) : 𝒜 →L[ℂ] 𝒜) v = v
        simp
      rwa [h3, h3] at h2
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨ContinuousLinearMap.mul ℂ 𝒜 (u : 𝒜), ContinuousLinearMap.mul ℂ 𝒜 (↑u⁻¹ : 𝒜),
      ?_, ?_⟩, rfl⟩
    · ext v
      simp [ContinuousLinearMap.mul_apply', ← mul_assoc]
    · ext v
      simp [ContinuousLinearMap.mul_apply', ← mul_assoc]

omit [CompleteSpace 𝒜] in
private lemma spectrum_mul (x : 𝒜) :
    spectrum ℂ (ContinuousLinearMap.mul ℂ 𝒜 x) = spectrum ℂ x := by
  ext z
  simp only [spectrum.mem_iff, not_iff_not]
  have hsub : algebraMap ℂ (𝒜 →L[ℂ] 𝒜) z - ContinuousLinearMap.mul ℂ 𝒜 x =
      ContinuousLinearMap.mul ℂ 𝒜 (algebraMap ℂ 𝒜 z - x) := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_apply']
  rw [hsub]
  exact isUnit_mul_iff (algebraMap ℂ 𝒜 z - x)

private lemma mul_exp (x : 𝒜) :
    ContinuousLinearMap.mul ℂ 𝒜 (NormedSpace.exp x) =
      NormedSpace.exp (ContinuousLinearMap.mul ℂ 𝒜 x) := by
  ext v
  rw [ContinuousLinearMap.mul_apply', NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  have h1 : (∑' n : ℕ, ((n.factorial⁻¹ : ℂ)) • x ^ n) * v =
      ∑' n : ℕ, (((n.factorial⁻¹ : ℂ)) • x ^ n) * v :=
    ((NormedSpace.expSeries_summable' (𝕂 := ℂ) x).tsum_mul_right v).symm
  have h2 : (∑' n : ℕ, ((n.factorial⁻¹ : ℂ)) • (ContinuousLinearMap.mul ℂ 𝒜 x) ^ n) v =
      ∑' n : ℕ, (((n.factorial⁻¹ : ℂ)) • (ContinuousLinearMap.mul ℂ 𝒜 x) ^ n) v :=
    (ContinuousLinearMap.apply ℂ 𝒜 v).map_tsum
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (ContinuousLinearMap.mul ℂ 𝒜 x))
  rw [h1, h2]
  congr 1 with n
  simp only [smul_mul_assoc, smul_apply]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ih, ContinuousLinearMap.mul_apply', mul_assoc]

private lemma holoCalc_univ_exp_eq_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) :
    ContinuousLinearMap.holoCalc Set.univ Complex.exp T = NormedSpace.exp T := by
  have hR : Metric.ball (0 : ℂ) (‖T‖ + 1) ⊆ Set.univ := Set.subset_univ _
  have hTR : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) (‖T‖ + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (spectrum.norm_le_norm_of_mem hz) (lt_add_one ‖T‖)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) (‖T‖ + 1),
      HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ)) * z ^ k) (Complex.exp z) := by
    intro z _
    rw [Complex.exp_eq_exp_ℂ]
    simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp z
  have hhas := ContinuousLinearMap.holoCalc_hasSum_pow isOpen_univ hR hTR
    Complex.differentiable_exp.differentiableOn hsum
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ)) • T ^ k) (NormedSpace.exp T) := by
    simpa [NormedSpace.exp_eq_tsum ℂ] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum
  exact hhas.unique hexp

private lemma spectrum_exp_eq_image [Nontrivial 𝒜] (x : 𝒜) :
    spectrum ℂ (NormedSpace.exp x) = Complex.exp '' spectrum ℂ x := by
  have : Nontrivial (𝒜 →L[ℂ] 𝒜) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have h1 : (1 : 𝒜 →L[ℂ] 𝒜) 1 = (0 : 𝒜 →L[ℂ] 𝒜) 1 := by rw [h]
    simp at h1
  let T : 𝒜 →L[ℂ] 𝒜 := ContinuousLinearMap.mul ℂ 𝒜 x
  have hT_spec : spectrum ℂ T ⊆ Set.univ := Set.subset_univ _
  calc
    spectrum ℂ (NormedSpace.exp x)
      = spectrum ℂ (ContinuousLinearMap.mul ℂ 𝒜 (NormedSpace.exp x)) :=
          (spectrum_mul (NormedSpace.exp x)).symm
    _ = spectrum ℂ (NormedSpace.exp T) := by rw [mul_exp]
    _ = spectrum ℂ (ContinuousLinearMap.holoCalc Set.univ Complex.exp T) := by
          rw [holoCalc_univ_exp_eq_exp]
    _ = Complex.exp '' spectrum ℂ T :=
          ContinuousLinearMap.spectrum_holoCalc isOpen_univ hT_spec
            Complex.differentiable_exp.differentiableOn
    _ = Complex.exp '' spectrum ℂ x := by rw [spectrum_mul]

omit [CompleteSpace 𝒜] in
private lemma neg_mem_spectrum_neg {x : 𝒜} {z : ℂ} (hz : z ∈ spectrum ℂ x) :
    -z ∈ spectrum ℂ (-x) := by
  rw [spectrum.mem_iff] at hz ⊢
  have hsub : algebraMap ℂ 𝒜 (-z) - (-x) = -(algebraMap ℂ 𝒜 z - x) := by
    rw [map_neg]
    abel
  rwa [hsub, IsUnit.neg_iff]

omit [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] in
private lemma norm_pow_le_pow_norm [NormOneClass 𝒜] (y : 𝒜) (n : ℕ) :
    ‖y ^ n‖ ≤ ‖y‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

omit [CompleteSpace 𝒜] in
private lemma norm_exp_le_exp_norm [NormOneClass 𝒜] (x : 𝒜) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hmaj : Summable fun n : ℕ ↦ ‖x‖ ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖x‖
  have hterm : ∀ n : ℕ, ‖((n.factorial⁻¹ : ℂ)) • x ^ n‖ ≤ ‖x‖ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_pow_norm x n) (by positivity)
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((n.factorial⁻¹ : ℂ)) • x ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine (hnorm_sum.tsum_le_tsum hterm hmaj).trans ?_
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma norm_exp_neg_smul_le_of_normOneClass [NormOneClass 𝒜]
    {a : 𝒜} {δ : ℝ} (hδ : 0 < δ) (hspec : ∀ z ∈ spectrum ℂ a, δ ≤ z.re) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t : ℂ) • a)‖ ≤ M * Real.exp (-p * t) := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ 𝒜
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnontriv
  · refine ⟨1, le_rfl, 1, zero_lt_one, fun t _ ↦ ?_⟩
    have hexp0 : NormedSpace.exp ((-t : ℂ) • a) = 0 := Subsingleton.elim _ _
    rw [hexp0, norm_zero]
    positivity
  · let p : ℝ := δ / 2
    have hp : 0 < p := half_pos hδ
    let r : ℝ≥0 := ⟨Real.exp (-p), Real.exp_nonneg _⟩
    have hrad : spectralRadius ℂ (NormedSpace.exp (-a)) < r := by
      refine spectrum.spectralRadius_lt_of_forall_lt _ fun w hw ↦ ?_
      rw [spectrum_exp_eq_image (-a)] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have hneg_u : -u ∈ spectrum ℂ a := by
        simpa using neg_mem_spectrum_neg hu
      have hre : u.re ≤ -δ := by
        have h1 := hspec (-u) hneg_u
        simp only [Complex.neg_re] at h1
        linarith
      rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_exp]
      dsimp only [r, p]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hrad' : spectralRadius ℂ (NormedSpace.exp (-a)) < ENNReal.ofReal (Real.exp (-p)) := by
      rw [← ENNReal.ofReal_coe_nnreal] at hrad
      exact hrad
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (NormedSpace.exp (-a))
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (‖(NormedSpace.exp (-a)) ^ n‖ ^ (1 / (n : ℝ))) <
          ENNReal.ofReal (Real.exp (-p)) :=
      htend.eventually (eventually_lt_nhds hrad')
    rw [eventually_atTop] at hev
    rcases hev with ⟨N₁, hN₁⟩
    let N₀ : ℕ := max N₁ 1
    have hpow_le : ∀ n : ℕ, N₀ ≤ n → ‖(NormedSpace.exp (-a)) ^ n‖ ≤ Real.exp (-p * (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlt_enn := hN₁ n (le_trans (le_max_left N₁ 1) hn)
      have hlt : ‖(NormedSpace.exp (-a)) ^ n‖ ^ (1 / (n : ℝ)) < Real.exp (-p) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hlt_enn
      have hpow_r : (‖(NormedSpace.exp (-a)) ^ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) ≤
          (Real.exp (-p)) ^ (n : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le (Nat.cast_nonneg n)
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne',
        Real.rpow_one, ← Real.exp_mul] at hpow_r
      simpa [mul_comm] using hpow_r
    let M : ℝ := Real.exp ((N₀ : ℝ) * ‖a‖ + ‖a‖ + p * ((N₀ : ℝ) + 1))
    refine ⟨M, ?_, p, hp, fun t ht ↦ ?_⟩
    · refine Real.one_le_exp ?_
      positivity
    · let n : ℕ := ⌊t⌋₊
      let s : ℝ := t - (n : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht)
      have hs1 : s ≤ 1 := by
        have hlt := Nat.lt_floor_add_one t
        linarith
      have hsplit : (-t : ℂ) • a = n • (-a) + (-s : ℂ) • a := by
        have hcast : (-t : ℂ) = -(n : ℂ) + (-s : ℂ) := by
          simp only [s, Complex.ofReal_sub, Complex.ofReal_natCast]
          ring
        rw [hcast, add_smul, neg_smul, ← Nat.cast_smul_eq_nsmul ℂ n (-a), smul_neg]
      have hcomm : Commute (n • (-a)) ((-s : ℂ) • a) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ n (-a)]
        exact ((Commute.refl a).neg_left.smul_left _).smul_right _
      rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_nsmul]
      have hrem : ‖NormedSpace.exp ((-s : ℂ) • a)‖ ≤ Real.exp ‖a‖ := by
        refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      refine (norm_mul_le _ _).trans ?_
      have hM_mul : M * Real.exp (-p * t) =
          Real.exp ((N₀ : ℝ) * ‖a‖ + ‖a‖ + p * ((N₀ : ℝ) + 1) + -p * t) := by
        rw [← Real.exp_add]
      rw [hM_mul]
      rcases le_or_gt N₀ n with hge | hlt
      · refine (mul_le_mul (hpow_le n hge) hrem (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hts : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
        have hN0 : (0 : ℝ) ≤ (N₀ : ℝ) * ‖a‖ := by positivity
        have hpn : p ≤ p * ((N₀ : ℝ) + 1) := by
          nlinarith [show (0 : ℝ) ≤ (N₀ : ℝ) from Nat.cast_nonneg N₀]
        nlinarith
      · have hbase : ‖(NormedSpace.exp (-a)) ^ n‖ ≤ Real.exp ((N₀ : ℝ) * ‖a‖) := by
          refine (norm_pow_le_pow_norm _ n).trans ?_
          have h1 : ‖NormedSpace.exp (-a)‖ ≤ Real.exp ‖a‖ := by
            simpa [norm_neg] using norm_exp_le_exp_norm (-a)
          calc
            ‖NormedSpace.exp (-a)‖ ^ n ≤ (Real.exp ‖a‖) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) h1 n
            _ = Real.exp ((n : ℝ) * ‖a‖) := by
              rw [← Real.exp_natCast_mul]
            _ ≤ Real.exp ((N₀ : ℝ) * ‖a‖) := by
              refine Real.exp_le_exp.mpr ?_
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (norm_nonneg _)
        refine (mul_le_mul hbase hrem (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htN0 : t ≤ (N₀ : ℝ) + 1 := by
          have h1 : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
          have h2 : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hlt.le
          linarith
        nlinarith

/-- **Exponential Semigroup Decay from Positive Spectral Abscissa:** if every element $z$ in the
spectrum of $a \in \mathcal{A}$ satisfies $\delta \le \mathrm{Re}(z)$ for some $\delta > 0$,
then there exist constants $M \ge 1$ and $p > 0$ such that
$\|\exp(-t a)\| \le M e^{-p t}$ for all $t \ge 0$. -/
theorem norm_exp_neg_smul_le_of_spectralAbscissa_pos
    {a : 𝒜} {δ : ℝ} (hδ : 0 < δ) (hspec : ∀ z ∈ spectrum ℂ a, δ ≤ z.re) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t : ℂ) • a)‖ ≤ M * Real.exp (-p * t) := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnontriv
  · refine ⟨1, le_rfl, 1, zero_lt_one, fun t _ ↦ ?_⟩
    have hexp0 : NormedSpace.exp ((-t : ℂ) • a) = 0 := Subsingleton.elim _ _
    rw [hexp0, norm_zero]
    positivity
  · have : Nontrivial (𝒜 →L[ℂ] 𝒜) := by
      refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
      have h1 : (1 : 𝒜 →L[ℂ] 𝒜) 1 = (0 : 𝒜 →L[ℂ] 𝒜) 1 := by rw [h]
      simp at h1
    have hspecL : ∀ z ∈ spectrum ℂ (ContinuousLinearMap.mul ℂ 𝒜 a), δ ≤ z.re := by
      intro z hz
      rw [spectrum_mul] at hz
      exact hspec z hz
    obtain ⟨M₀, hM₀, p, hp, hbound⟩ := norm_exp_neg_smul_le_of_normOneClass hδ hspecL
    let M : ℝ := max 1 (M₀ * ‖(1 : 𝒜)‖)
    refine ⟨M, le_max_left 1 _, p, hp, fun t ht ↦ ?_⟩
    have hnorm : ‖NormedSpace.exp ((-t : ℂ) • a)‖ ≤
        ‖NormedSpace.exp ((-t : ℂ) • ContinuousLinearMap.mul ℂ 𝒜 a)‖ * ‖(1 : 𝒜)‖ := by
      have h1 : NormedSpace.exp ((-t : ℂ) • a) =
          (ContinuousLinearMap.mul ℂ 𝒜 (NormedSpace.exp ((-t : ℂ) • a))) 1 := by
        simp [ContinuousLinearMap.mul_apply']
      rw [h1, mul_exp, map_smul]
      exact ContinuousLinearMap.le_opNorm _ _
    calc
      ‖NormedSpace.exp ((-t : ℂ) • a)‖
        ≤ ‖NormedSpace.exp ((-t : ℂ) • ContinuousLinearMap.mul ℂ 𝒜 a)‖ * ‖(1 : 𝒜)‖ := hnorm
      _ ≤ (M₀ * Real.exp (-p * t)) * ‖(1 : 𝒜)‖ :=
          mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
      _ = (M₀ * ‖(1 : 𝒜)‖) * Real.exp (-p * t) := by ring
      _ ≤ M * Real.exp (-p * t) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_nonneg _)

private lemma norm_one_sub_mul_exp_sub_one_le [NormOneClass 𝒜] (x : 𝒜) :
    ‖(1 - x) * NormedSpace.exp x - 1‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum : Summable fun n : ℕ ↦ ((n.factorial⁻¹ : ℂ)) • x ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) x
  have hexp_split : NormedSpace.exp x =
      1 + x + ∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 2) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    rw [← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, Nat.factorial]
  let S : 𝒜 := ∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 2)
  have hS_sum : Summable fun m : ℕ ↦ (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 2) :=
    (summable_nat_add_iff 2).mpr hsum
  have hxS : x * S = ∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 3) := by
    have h1 := (hS_sum.tsum_mul_left x).symm
    simpa only [S, mul_smul_comm, ← pow_succ'] using h1
  have hS_shift : S = ((2 : ℂ)⁻¹ • x ^ 2) +
      ∑' m : ℕ, (((m + 3).factorial⁻¹ : ℂ)) • x ^ (m + 3) := by
    have h1 := (hS_sum.sum_add_tsum_nat_add 1).symm
    simpa only [S, Finset.sum_range_one, zero_add, Nat.factorial_two, Nat.cast_ofNat,
      Nat.add_right_comm _ 1 2] using h1
  have hsum3 : Summable fun m : ℕ ↦ (((m + 3).factorial⁻¹ : ℂ)) • x ^ (m + 3) :=
    (summable_nat_add_iff 1).mpr hS_sum
  have hsum2 : Summable fun m : ℕ ↦ (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 3) := by
    simpa only [mul_smul_comm, ← pow_succ'] using hS_sum.mul_left x
  have hmaj : Summable fun m : ℕ ↦ ‖x‖ ^ 2 * (‖x‖ ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2)
  have hterm_norm : ∀ m : ℕ,
      ‖(((m + 1 : ℂ) / ((m + 2).factorial : ℂ)) • x ^ (m + 2))‖ ≤
        ‖x‖ ^ 2 * (‖x‖ ^ m / (m.factorial : ℝ)) := by
    intro m
    rw [norm_smul, Complex.norm_div, RCLike.norm_natCast]
    have hnorm_num : ‖(m + 1 : ℂ)‖ = (m + 1 : ℝ) := by
      exact_mod_cast RCLike.norm_natCast (K := ℂ) (m + 1)
    rw [hnorm_num]
    have hfac : ((m + 2).factorial : ℝ) = (m + 2 : ℝ) * (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow : ‖x ^ (m + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ m := by
      calc
        ‖x ^ (m + 2)‖ ≤ ‖x‖ ^ (m + 2) := norm_pow_le_pow_norm x (m + 2)
        _ = ‖x‖ ^ 2 * ‖x‖ ^ m := by rw [pow_add, mul_comm]
    rw [hfac]
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc
      (m + 1 : ℝ) / ((m + 2 : ℝ) * (m + 1 : ℝ) * (m.factorial : ℝ)) * ‖x ^ (m + 2)‖
        = (1 / ((m + 2 : ℝ) * (m.factorial : ℝ))) * ‖x ^ (m + 2)‖ := by
          field_simp [hm1.ne']
      _ ≤ (1 / (m.factorial : ℝ)) * (‖x‖ ^ 2 * ‖x‖ ^ m) := by
          refine mul_le_mul ?_ hpow (norm_nonneg _) (by positivity)
          exact one_div_le_one_div_of_le hfac_pos (by nlinarith)
      _ = ‖x‖ ^ 2 * (‖x‖ ^ m / (m.factorial : ℝ)) := by ring
  have hmain_sum : Summable fun m : ℕ ↦
      (((m + 1 : ℂ) / ((m + 2).factorial : ℂ)) • x ^ (m + 2)) :=
    Summable.of_norm_bounded hmaj hterm_norm
  have hmain_norm_sum : Summable fun m : ℕ ↦
      ‖(((m + 1 : ℂ) / ((m + 2).factorial : ℂ)) • x ^ (m + 2))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hmaj
  have hident : (1 - x) * NormedSpace.exp x - 1 =
      -∑' m : ℕ, (((m + 1 : ℂ) / ((m + 2).factorial : ℂ)) • x ^ (m + 2)) := by
    have h1 : (1 - x) * NormedSpace.exp x - 1 = -x ^ 2 + S - x * S := by
      rw [hexp_split]
      change (1 - x) * (1 + x + S) - 1 = -x ^ 2 + S - x * S
      noncomm_ring
    rw [h1, hxS, hS_shift]
    have hterm : (∑' m : ℕ, (((m + 3).factorial⁻¹ : ℂ)) • x ^ (m + 3)) -
        (∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 3)) =
        ∑' m : ℕ, (-(((m + 2 : ℂ) / ((m + 3).factorial : ℂ))) • x ^ (m + 3)) := by
      rw [← hsum3.tsum_sub hsum2]
      congr 1 with m
      rw [← sub_smul]
      congr 1
      have hfac : (((m + 3).factorial : ℂ)) = ((m + 3 : ℂ)) * (((m + 2).factorial : ℂ)) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hne1 : (((m + 2).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((m + 3 : ℂ)) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m + 2)
      rw [hfac]
      field_simp [hne1, hne2]
      ring
    have hsplit_main := hmain_sum.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.factorial_two,
      Nat.cast_ofNat] at hsplit_main
    rw [← hsplit_main, neg_add]
    have hquad : -x ^ 2 + (2 : ℂ)⁻¹ • x ^ 2 = -((1 / (2 : ℂ)) • x ^ 2) := by
      have hcoeff : (-1 : ℂ) + (2 : ℂ)⁻¹ = -(1 / (2 : ℂ)) := by norm_num
      calc
        -x ^ 2 + (2 : ℂ)⁻¹ • x ^ 2 = ((-1 : ℂ) + (2 : ℂ)⁻¹) • x ^ 2 := by
          rw [add_smul, neg_smul, one_smul]
        _ = -((1 / (2 : ℂ)) • x ^ 2) := by rw [hcoeff, neg_smul]
    have hgroup : -x ^ 2 + ((2 : ℂ)⁻¹ • x ^ 2 +
        ∑' m : ℕ, (((m + 3).factorial⁻¹ : ℂ)) • x ^ (m + 3)) -
        ∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 3) =
        (-x ^ 2 + (2 : ℂ)⁻¹ • x ^ 2) +
        ((∑' m : ℕ, (((m + 3).factorial⁻¹ : ℂ)) • x ^ (m + 3)) -
          (∑' m : ℕ, (((m + 2).factorial⁻¹ : ℂ)) • x ^ (m + 3))) := by abel
    rw [hgroup, hquad, hterm]
    congr 1
    rw [← tsum_neg]
    congr 1 with m
    have hidx : m + 3 = m + 1 + 2 := by omega
    have hnum : ((m : ℂ) + 2) = ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hidx, hnum, neg_smul]
  rw [hident, norm_neg]
  refine (norm_tsum_le_tsum_norm hmain_norm_sum).trans ?_
  refine (hmain_norm_sum.tsum_le_tsum hterm_norm hmaj).trans ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma one_sub_eq_exp_neg_mul (x : 𝒜) :
    1 - x = NormedSpace.exp (-x) * ((1 - x) * NormedSpace.exp x) := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ 𝒜
  have hcomm1 : Commute (-x) x := (Commute.refl x).neg_left
  have hexp1 : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm1, neg_add_cancel, NormedSpace.exp_zero]
  have hcomm2 : Commute (1 - x) (NormedSpace.exp (-x)) :=
    (commute_one_sub_left (Commute.refl x).neg_right).exp_right
  calc
    1 - x = (1 - x) * (NormedSpace.exp (-x) * NormedSpace.exp x) := by rw [hexp1, mul_one]
    _ = ((1 - x) * NormedSpace.exp (-x)) * NormedSpace.exp x := by rw [mul_assoc]
    _ = (NormedSpace.exp (-x) * (1 - x)) * NormedSpace.exp x := by rw [hcomm2.eq]
    _ = NormedSpace.exp (-x) * ((1 - x) * NormedSpace.exp x) := by rw [mul_assoc]

omit [CompleteSpace 𝒜] in
private lemma commute_one_sub_inv_smul (a : 𝒜) (s : Finset ℕ) :
    (s : Set ℕ).Pairwise (Function.onFun Commute fun j ↦ 1 - ((j : ℂ)⁻¹) • a) := by
  intro j₁ _ j₂ _ _
  exact commute_one_sub (((Commute.refl a).smul_left _).smul_right _)

omit [CompleteSpace 𝒜] in
private lemma commute_err_factor (a : 𝒜) (s : Finset ℕ) :
    (s : Set ℕ).Pairwise
      (Function.onFun Commute fun j ↦
        (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a)) := by
  intro j₁ _ j₂ _ _
  have hcomm : Commute (((j₁ : ℂ)⁻¹) • a) (((j₂ : ℂ)⁻¹) • a) :=
    ((Commute.refl a).smul_left _).smul_right _
  exact ((commute_one_sub hcomm).mul_right
    (commute_one_sub_left hcomm).exp_right).mul_left
    ((commute_one_sub_right hcomm).exp_left.mul_right hcomm.exp)

private lemma noncommProd_one_sub_smul_eq (a : 𝒜) (s : Finset ℕ) :
    s.noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • a) (commute_one_sub_inv_smul a s) =
      NormedSpace.exp ((-((∑ j ∈ s, (j : ℝ)⁻¹ : ℝ) : ℂ)) • a) *
        s.noncommProd (fun j ↦ (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a))
          (commute_err_factor a s) := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ 𝒜
  let x : ℕ → 𝒜 := fun j ↦ ((j : ℂ)⁻¹) • a
  have hcomm_x : ∀ i j : ℕ, Commute (x i) (x j) := fun i j ↦
    ((Commute.refl a).smul_left _).smul_right _
  have hcomm_exp_x : ∀ s' : Finset ℕ,
      (s' : Set ℕ).Pairwise (Function.onFun Commute fun j ↦ NormedSpace.exp (-x j)) :=
    fun _ j₁ _ j₂ _ _ ↦ (hcomm_x j₁ j₂).neg_left.neg_right.exp
  have hprod_split :
      s.noncommProd (fun j ↦ 1 - x j) (commute_one_sub_inv_smul a s) =
        s.noncommProd (fun j ↦ NormedSpace.exp (-x j)) (hcomm_exp_x s) *
        s.noncommProd (fun j ↦ (1 - x j) * NormedSpace.exp (x j))
          (commute_err_factor a s) := by
    induction s using Finset.cons_induction_on with
    | empty => simp only [Finset.noncommProd_empty, mul_one]
    | cons k u hk ih =>
      simp only [Finset.noncommProd_cons]
      rw [ih]
      nth_rw 1 [one_sub_eq_exp_neg_mul (x k)]
      have hcomm_err_prod : Commute ((1 - x k) * NormedSpace.exp (x k))
          (u.noncommProd (fun j ↦ NormedSpace.exp (-x j)) (hcomm_exp_x u)) := by
        refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
        exact ((commute_one_sub_left (hcomm_x k j).neg_right).exp_right).mul_left
          (hcomm_x k j).neg_right.exp
      calc
        (NormedSpace.exp (-x k) * ((1 - x k) * NormedSpace.exp (x k))) *
            (u.noncommProd (fun j ↦ NormedSpace.exp (-x j)) (hcomm_exp_x u) *
              u.noncommProd (fun j ↦ (1 - x j) * NormedSpace.exp (x j))
                (commute_err_factor a u))
          = NormedSpace.exp (-x k) *
              (((1 - x k) * NormedSpace.exp (x k)) *
                u.noncommProd (fun j ↦ NormedSpace.exp (-x j)) (hcomm_exp_x u)) *
              u.noncommProd (fun j ↦ (1 - x j) * NormedSpace.exp (x j))
                (commute_err_factor a u) := by
            simp only [mul_assoc]
        _ = (NormedSpace.exp (-x k) *
              u.noncommProd (fun j ↦ NormedSpace.exp (-x j)) (hcomm_exp_x u)) *
              (((1 - x k) * NormedSpace.exp (x k)) *
                u.noncommProd (fun j ↦ (1 - x j) * NormedSpace.exp (x j))
                  (commute_err_factor a u)) := by
            rw [hcomm_err_prod.eq]
            simp only [mul_assoc]
  rw [hprod_split]
  congr 1
  rw [← NormedSpace.exp_sum_of_commute s (fun j ↦ -x j)
    (fun j₁ _ j₂ _ _ ↦ (hcomm_x j₁ j₂).neg_left.neg_right)]
  congr 1
  simp only [x, ← Finset.sum_smul, ← neg_smul, Finset.sum_neg_distrib, Complex.ofReal_sum,
    Complex.ofReal_inv, Complex.ofReal_natCast]

omit [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] in
private lemma norm_noncommProd_le [NormOneClass 𝒜] {α : Type*} (s : Finset α)
    (f : α → 𝒜) (comm : (s : Set α).Pairwise (Function.onFun Commute f)) :
    ‖s.noncommProd f comm‖ ≤ ∏ j ∈ s, ‖f j‖ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons k s hk ih =>
    rw [Finset.noncommProd_cons, Finset.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

private lemma log_div_le_harmonic_sum {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Real.log (((k : ℝ) + 1) / ((i : ℝ) + 1)) ≤ ∑ j ∈ Finset.Ioc i k, (j : ℝ)⁻¹ := by
  induction k, hik using Nat.le_induction with
  | base =>
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    simp [div_self hi_pos.ne']
  | succ k hik ih =>
    rw [Finset.sum_Ioc_succ_top hik]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hstep : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hpos : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := div_pos hk2_pos hk_pos
      refine (Real.log_le_sub_one_of_pos hpos).trans_eq ?_
      push_cast
      field_simp [hk_pos.ne']
      ring
    have hlog_add : Real.log (((k : ℝ) + 1) / ((i : ℝ) + 1)) +
        Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) := by
      rw [← Real.log_mul (div_pos hk_pos hi_pos).ne' (div_pos hk2_pos hk_pos).ne']
      congr 1
      push_cast
      field_simp [hk_pos.ne', hi_pos.ne']
      ring
    linarith

private lemma norm_eulerProduct_le_of_normOneClass [NormOneClass 𝒜]
    {a : 𝒜} {δ : ℝ} (hδ : 0 < δ) (hspec : ∀ z ∈ spectrum ℂ a, δ ≤ z.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖(Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • a)
          (commute_one_sub_inv_smul a (Finset.Ioc i k))‖ ≤
        γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  obtain ⟨M, hM1, p, hp, hexp_bound⟩ := norm_exp_neg_smul_le_of_spectralAbscissa_pos hδ hspec
  let C₀ : ℝ := ‖a‖ ^ 2 * Real.exp ‖a‖
  have hC₀ : 0 ≤ C₀ := by positivity
  have hsumm_sq : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      simp only [← one_div]
      exact (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      (summable_nat_add_iff 1).mpr h1
    simpa using h2
  let K : ℝ := Real.exp (C₀ * ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹)
  have hK_pos : 0 < K := Real.exp_pos _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨M * K, mul_pos hM_pos hK_pos, p, hp, fun i k hi hik ↦ ?_⟩
  let s : Finset ℕ := Finset.Ioc i k
  rw [noncommProd_one_sub_smul_eq a s]
  let t : ℝ := ∑ j ∈ s, (j : ℝ)⁻¹
  have ht_nonneg : 0 ≤ t := Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg j)
  have herr_factor : ∀ j ∈ s,
      ‖(1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a)‖ ≤
        Real.exp (C₀ * ((j : ℝ) ^ 2)⁻¹) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hi (le_of_lt (Finset.mem_Ioc.mp hj).1)
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    let xj : 𝒜 := ((j : ℂ)⁻¹) • a
    have hxj_norm : ‖xj‖ = (j : ℝ)⁻¹ * ‖a‖ := by
      rw [norm_smul, norm_inv, RCLike.norm_natCast]
    have hxj_le : ‖xj‖ ≤ ‖a‖ := by
      rw [hxj_norm]
      exact mul_le_of_le_one_left (norm_nonneg a) (inv_le_one_of_one_le₀ hj_ge)
    have hdiff : ‖(1 - xj) * NormedSpace.exp xj - 1‖ ≤ C₀ * ((j : ℝ) ^ 2)⁻¹ := by
      refine (norm_one_sub_mul_exp_sub_one_le xj).trans ?_
      have hexp_le : Real.exp ‖xj‖ ≤ Real.exp ‖a‖ := Real.exp_le_exp.mpr hxj_le
      calc
        ‖xj‖ ^ 2 * Real.exp ‖xj‖
          ≤ ‖xj‖ ^ 2 * Real.exp ‖a‖ :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        _ = C₀ * ((j : ℝ) ^ 2)⁻¹ := by
            rw [hxj_norm]
            simp only [C₀]
            ring
    have htri : ‖(1 - xj) * NormedSpace.exp xj‖ ≤ 1 + C₀ * ((j : ℝ) ^ 2)⁻¹ := by
      have h1 : ‖(1 - xj) * NormedSpace.exp xj‖ - ‖(1 : 𝒜)‖ ≤
          ‖(1 - xj) * NormedSpace.exp xj - 1‖ := norm_sub_norm_le _ _
      rw [norm_one] at h1
      linarith
    exact htri.trans (by linarith [Real.add_one_le_exp (C₀ * ((j : ℝ) ^ 2)⁻¹)])
  have herr_prod :
      ‖s.noncommProd (fun j ↦ (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a))
          (commute_err_factor a s)‖ ≤ K := by
    calc
      ‖s.noncommProd (fun j ↦ (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a))
          (commute_err_factor a s)‖
        ≤ ∏ j ∈ s, ‖(1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a)‖ :=
            norm_noncommProd_le s _ _
      _ ≤ ∏ j ∈ s, Real.exp (C₀ * ((j : ℝ) ^ 2)⁻¹) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) herr_factor
      _ = Real.exp (∑ j ∈ s, C₀ * ((j : ℝ) ^ 2)⁻¹) := (Real.exp_sum _ _).symm
      _ ≤ K := by
            refine Real.exp_le_exp.mpr ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hC₀
            let s' : Finset ℕ := s.image (fun j ↦ j - 1)
            have hinj : Set.InjOn (fun j : ℕ ↦ j - 1) (s : Set ℕ) := by
              intro j₁ hj₁ j₂ hj₂ hEq
              dsimp only at hEq
              have h1 : 1 ≤ j₁ := le_trans hi (le_of_lt (Finset.mem_Ioc.mp hj₁).1)
              have h2 : 1 ≤ j₂ := le_trans hi (le_of_lt (Finset.mem_Ioc.mp hj₂).1)
              omega
            have hsum_eq : ∑ j ∈ s, ((j : ℝ) ^ 2)⁻¹ = ∑ m ∈ s', (((m : ℝ) + 1) ^ 2)⁻¹ := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj1 : 1 ≤ j := le_trans hi (le_of_lt (Finset.mem_Ioc.mp hj).1)
              have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
                rw [Nat.cast_sub hj1, Nat.cast_one, sub_add_cancel]
              rw [hcast]
            rw [hsum_eq]
            exact hsumm_sq.sum_le_tsum s' (fun _ _ ↦ by positivity)
  have hlog_bound : Real.exp (-p * t) ≤ (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
    have hlog := log_div_le_harmonic_sum hi hik
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hratio_pos : 0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) := div_pos hi_pos hk_pos
    have hlog_inv : -Real.log (((k : ℝ) + 1) / ((i : ℝ) + 1)) =
        Real.log (((i : ℝ) + 1) / ((k : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    have hmul_le : -p * t ≤ Real.log (((i : ℝ) + 1) / ((k : ℝ) + 1)) * p := by
      have h1 : -p * t ≤ -p * Real.log (((k : ℝ) + 1) / ((i : ℝ) + 1)) := by nlinarith
      have h2 : -p * Real.log (((k : ℝ) + 1) / ((i : ℝ) + 1)) =
          Real.log (((i : ℝ) + 1) / ((k : ℝ) + 1)) * p := by
        rw [← hlog_inv]
        ring
      linarith
    calc
      Real.exp (-p * t)
        ≤ Real.exp (Real.log (((i : ℝ) + 1) / ((k : ℝ) + 1)) * p) := Real.exp_le_exp.mpr hmul_le
      _ = (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
            rw [mul_comm, ← Real.log_rpow hratio_pos,
              Real.exp_log (Real.rpow_pos_of_pos hratio_pos _)]
  calc
    ‖NormedSpace.exp ((-t : ℂ) • a) *
        s.noncommProd (fun j ↦ (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a))
          (commute_err_factor a s)‖
      ≤ ‖NormedSpace.exp ((-t : ℂ) • a)‖ *
          ‖s.noncommProd (fun j ↦ (1 - ((j : ℂ)⁻¹) • a) * NormedSpace.exp (((j : ℂ)⁻¹) • a))
            (commute_err_factor a s)‖ :=
          norm_mul_le _ _
    _ ≤ (M * Real.exp (-p * t)) * K :=
          mul_le_mul (hexp_bound t ht_nonneg) herr_prod (norm_nonneg _) (by positivity)
    _ ≤ (M * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) * K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_bound hM_pos.le) hK_pos.le
    _ = (M * K) * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by ring

/-- **Euler-Product Decay in Unital Complex Banach Algebras:** if every $z \in \sigma(a)$ satisfies
$\delta \le \mathrm{Re}(z)$ for some $\delta > 0$, then there exist $\gamma > 0$ and $p > 0$
such that for all integers $1 \le i \le k$,
$\left\|\prod_{j=i+1}^k (1 - j^{-1} a)\right\| \le \gamma ((i + 1)/(k + 1))^p$. -/
theorem norm_eulerProduct_le_of_spectralAbscissa_pos
    {a : 𝒜} {δ : ℝ} (hδ : 0 < δ) (hspec : ∀ z ∈ spectrum ℂ a, δ ≤ z.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖(Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • a)
          (fun _ _ _ _ _ ↦
            (Commute.one_right _).sub_right
              ((Commute.one_left _).sub_left
                (((Commute.refl a).smul_left _).smul_right _)))‖ ≤
        γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnontriv
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun i k _ _ ↦ ?_⟩
    have h0 : (Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • a)
        (commute_one_sub_inv_smul a (Finset.Ioc i k)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · have : Nontrivial (𝒜 →L[ℂ] 𝒜) := by
      refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
      have h1 : (1 : 𝒜 →L[ℂ] 𝒜) 1 = (0 : 𝒜 →L[ℂ] 𝒜) 1 := by rw [h]
      simp at h1
    let L : 𝒜 →+* (𝒜 →L[ℂ] 𝒜) :=
      { toFun := ContinuousLinearMap.mul ℂ 𝒜
        map_one' := by ext v; simp
        map_mul' := fun x y ↦ by ext v; simp [ContinuousLinearMap.mul_apply', mul_assoc]
        map_zero' := by ext v; simp
        map_add' := fun x y ↦ by ext v; simp [ContinuousLinearMap.mul_apply'] }
    have hspecL : ∀ z ∈ spectrum ℂ (L a), δ ≤ z.re := by
      intro z hz
      change z ∈ spectrum ℂ (ContinuousLinearMap.mul ℂ 𝒜 a) at hz
      rw [spectrum_mul] at hz
      exact hspec z hz
    obtain ⟨γ₀, hγ₀, p, hp, hbound⟩ := norm_eulerProduct_le_of_normOneClass hδ hspecL
    refine ⟨γ₀ * ‖(1 : 𝒜)‖, ?_, p, hp, fun i k hi hik ↦ ?_⟩
    · have h1pos : 0 < ‖(1 : 𝒜)‖ := norm_pos_iff.mpr one_ne_zero
      exact mul_pos hγ₀ h1pos
    · let prodA := (Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • a)
        (commute_one_sub_inv_smul a (Finset.Ioc i k))
      have hnorm_prod : ‖prodA‖ ≤ ‖L prodA‖ * ‖(1 : 𝒜)‖ := by
        have h1 : prodA = L prodA 1 := by simp [L, prodA, ContinuousLinearMap.mul_apply']
        calc
          ‖prodA‖ = ‖L prodA 1‖ := by rw [← h1]
          _ ≤ ‖L prodA‖ * ‖(1 : 𝒜)‖ := ContinuousLinearMap.le_opNorm _ _
      have hL_prod : L prodA =
          (Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • L a)
            (commute_one_sub_inv_smul (L a) (Finset.Ioc i k)) := by
        rw [Finset.map_noncommProd]
        refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
        ext v
        simp [L, ContinuousLinearMap.mul_apply']
      calc
        ‖prodA‖ ≤ ‖L prodA‖ * ‖(1 : 𝒜)‖ := hnorm_prod
        _ ≤ (γ₀ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p) * ‖(1 : 𝒜)‖ := by
            rw [hL_prod]
            exact mul_le_mul_of_nonneg_right (hbound i k hi hik) (norm_nonneg _)
        _ = (γ₀ * ‖(1 : 𝒜)‖) * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by ring

/-- **Complex Scalar Euler-Product Decay:** for any complex number $c \in \mathbb{C}$ with
$\mathrm{Re}(c) > 0$, there exist $\gamma > 0$ and $p > 0$ such that
$\left|\prod_{j=i+1}^k (1 - j^{-1} c)\right| \le \gamma ((i + 1)/(k + 1))^p$ for all
$1 \le i \le k$. -/
theorem norm_eulerProduct_complex_le {c : ℂ} (hc : 0 < c.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖∏ j ∈ Finset.Ioc i k, (1 - ((j : ℂ)⁻¹) * c)‖ ≤
        γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  have hspec : ∀ z ∈ spectrum ℂ c, c.re ≤ z.re := by
    intro z hz
    rw [spectrum.mem_iff, Algebra.algebraMap_self, RingHom.id_apply, isUnit_iff_ne_zero,
      ne_eq, not_not, sub_eq_zero] at hz
    rw [hz]
  obtain ⟨γ, hγ, p, hp, hbound⟩ := norm_eulerProduct_le_of_spectralAbscissa_pos hc hspec
  refine ⟨γ, hγ, p, hp, fun i k hi hik ↦ ?_⟩
  simpa [Finset.noncommProd_eq_prod, smul_eq_mul] using hbound i k hi hik

end BanachAlgebra

end NormedSpace

namespace ContinuousLinearMap

/-- **Real Banach-Space Euler-Product Decay via Complexification:** if $A \in \mathcal{B}(E)$ is a
bounded real-linear operator on a real Banach space $E$ whose complexification
$A_{\mathbb{C}} \in \mathcal{B}(E_{\mathbb{C}})$ satisfies $\delta \le \mathrm{Re}(z)$ for
all $z \in \sigma_{\mathbb{C}}(A_{\mathbb{C}})$ and some $\delta > 0$, then there exist
$\gamma > 0$ and $p > 0$ such that for all integers $1 \le i \le k$,
$\left\|\prod_{j=i+1}^k (\mathrm{Id}_E - j^{-1} A)\right\| \le \gamma ((i + 1)/(k + 1))^p$. -/
theorem norm_eulerProduct_le_of_complexify_spectralAbscissa_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {δ : ℝ} (hδ : 0 < δ)
    (hspec : ∀ z ∈ spectrum ℂ A.complexify, δ ≤ z.re) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖(Finset.Ioc i k).noncommProd
          (fun j ↦ ContinuousLinearMap.id ℝ E - (j : ℝ)⁻¹ • A)
          (fun _ _ _ _ _ ↦
            (Commute.one_left _).sub_left
              ((Commute.one_right _).sub_right
                (((Commute.refl A).smul_left _).smul_right _)))‖ ≤
        γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  obtain ⟨γ, hγ, p, hp, hbound⟩ :=
    NormedSpace.norm_eulerProduct_le_of_spectralAbscissa_pos hδ hspec
  refine ⟨γ, hγ, p, hp, fun i k hi hik ↦ ?_⟩
  let commR : ((Finset.Ioc i k : Finset ℕ) : Set ℕ).Pairwise
      (Function.onFun Commute fun j ↦ ContinuousLinearMap.id ℝ E - (j : ℝ)⁻¹ • A) :=
    fun _ _ _ _ _ ↦
      (Commute.one_left _).sub_left
        ((Commute.one_right _).sub_right (((Commute.refl A).smul_left _).smul_right _))
  let commC : ((Finset.Ioc i k : Finset ℕ) : Set ℕ).Pairwise
      (Function.onFun Commute fun j ↦ 1 - ((j : ℂ)⁻¹) • A.complexify) :=
    fun _ _ _ _ _ ↦
      (Commute.one_right _).sub_right
        ((Commute.one_left _).sub_left
          (((Commute.refl A.complexify).smul_left _).smul_right _))
  have hprod :
      ((Finset.Ioc i k).noncommProd
        (fun j ↦ ContinuousLinearMap.id ℝ E - (j : ℝ)⁻¹ • A) commR).complexify =
        (Finset.Ioc i k).noncommProd (fun j ↦ 1 - ((j : ℂ)⁻¹) • A.complexify) commC := by
    rw [← ContinuousLinearMap.complexifyAlgHom_apply, Finset.map_noncommProd]
    refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
    rw [map_sub, ← ContinuousLinearMap.one_def, map_one, map_smul,
      ContinuousLinearMap.complexifyAlgHom_apply, ← algebraMap_smul ℂ]
    simp
  rw [← ContinuousLinearMap.norm_complexify, hprod]
  exact hbound i k hi hik

/-- **Identity Operator Euler-Product Decay:** on any real Banach space $E$, the Euler product of
$\mathrm{Id}_E - j^{-1} \mathrm{Id}_E$ decays with rate $O(((i + 1)/(k + 1))^p)$ for some
$\gamma > 0$ and $p > 0$. -/
theorem norm_eulerProduct_id_le
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 0 < p ∧ ∀ i k : ℕ, 1 ≤ i → i ≤ k →
      ‖(Finset.Ioc i k).noncommProd
          (fun j ↦ ContinuousLinearMap.id ℝ E - (j : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)
          (fun _ _ _ _ _ ↦
            (Commute.one_left _).sub_left
              ((Commute.one_right _).sub_right
                (((Commute.refl (ContinuousLinearMap.id ℝ E)).smul_left _).smul_right _)))‖ ≤
        γ * (((i : ℝ) + 1) / ((k : ℝ) + 1)) ^ p := by
  have hspec : ∀ z ∈ spectrum ℂ (ContinuousLinearMap.id ℝ E).complexify, (1 : ℝ) ≤ z.re := by
    intro z hz
    rw [ContinuousLinearMap.complexify_id, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one] at hz
    by_cases hz1 : z = 1
    · simp [hz1]
    · exfalso
      apply hz
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      let u : (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)ˣ :=
        { val := (z - 1) • 1
          inv := (z - 1)⁻¹ • 1
          val_inv := ContinuousLinearMap.ext fun v ↦ by
            simp [smul_smul, hne]
          inv_val := ContinuousLinearMap.ext fun v ↦ by
            simp [smul_smul, hne] }
      have hunit : IsUnit ((z - 1) • (1 : TauCeti.Complexification E →L[ℂ]
          TauCeti.Complexification E)) := ⟨u, rfl⟩
      rwa [sub_smul, one_smul] at hunit
  exact norm_eulerProduct_le_of_complexify_spectralAbscissa_pos zero_lt_one hspec

end ContinuousLinearMap
