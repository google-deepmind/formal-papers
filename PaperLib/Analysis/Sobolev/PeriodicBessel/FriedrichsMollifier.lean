module

public import PaperLib.Analysis.Sobolev.PeriodicBessel.Commutator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Gaussian Fourier Mollifiers, Friedrichs Commutator, and Transport `L²` Integration by Parts

This module constructs smooth periodic Gaussian Fourier mollifiers on
`PeriodicBessel.CircleBesselSobolev` and establishes Friedrichs' commutator lemma together with
the `L²` integration-by-parts estimate for transport operators `u ∂_x`:

1. **Gaussian Fourier mollifiers (`PeriodicBessel.mollifyGauss`)**: smooth exponential frequency
   mollifiers mapping `H^t →L[ℝ] H^q` for all `t, q : ℝ`, contractive when `q ≤ t`, strongly
   convergent to the identity at `q = t`, and commuting with `derivCLM` and `besselShiftCLM`.
2. **Friedrichs commutator and `L`-core approximation (`PeriodicBessel.friedrichsCommutatorCLM`,
   `PeriodicBessel.friedrichs_commutator_bound`, `PeriodicBessel.friedrichs_core_approx`)**:
   uniform operator bound `‖[u ∂_x, P_n] v‖_{H^t} ≤ C ‖u‖_{H^{r+1}} ‖v‖_{H^t}` independent of
   `n : ℕ` for `r > 1 / 2` and `-r ≤ t ≤ r`, strong graph approximation of `u ∂_x` by smooth
   mollified elements, and the distributional `H⁰` commutator identity
   `PeriodicBessel.mulActionCLM_derivCLM_mollifyGauss_eq`.
3. **Transport `L²` integration by parts (`PeriodicBessel.inner_mulActionCLM_derivCLM_eq`,
   `PeriodicBessel.abs_inner_mulActionCLM_derivCLM_le`)**: exact period-interval integration by
   parts on `H¹` and the Friedrichs extension bound
   `|⟪u ∂_x v, v⟫_{H⁰}| ≤ (1 / 2) ‖∂_x u‖_{C⁰} ‖v‖_{H⁰}²` whenever `u ∂_x v ∈ H⁰`.

## Main declarations

* `PeriodicBessel.mollifyGauss`, `PeriodicBessel.norm_mollifyGauss_le_one`,
  `PeriodicBessel.tendsto_mollifyGauss`, `PeriodicBessel.derivCLM_mollifyGauss`,
  `PeriodicBessel.besselShiftCLM_mollifyGauss`
* `PeriodicBessel.friedrichsCommutatorCLM`, `PeriodicBessel.friedrichs_commutator_bound`,
  `PeriodicBessel.friedrichs_core_approx`, `PeriodicBessel.mulActionCLM_derivCLM_mollifyGauss_eq`
* `PeriodicBessel.inner_mulActionCLM_derivCLM_eq`,
  `PeriodicBessel.abs_inner_mulActionCLM_derivCLM_le`,
  `PeriodicBessel.exists_pos_abs_inner_mulActionCLM_derivCLM_le`

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Real

namespace PeriodicBessel

/-! ### 0. Internal Weight and Dominated Convergence Helpers -/

private lemma one_add_besselFreq_sq_pos (T : ℝ) (n : ℤ) : 0 < 1 + besselFreq T n ^ 2 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_le_of_forall_weight_le {T₁ s₁ T₂ s₂ : ℝ} {u : CircleBesselSobolev T₁ s₁}
    {v : CircleBesselSobolev T₂ s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, besselWeight T₂ s₂ n * ‖v.coeff n‖ ≤
      C * (besselWeight T₁ s₁ n * ‖u.coeff n‖)) : ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq v) ((hasSum_norm_sq u).mul_left _)
  simpa only [mul_pow, besselWeight_sq] using
    pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T₂ s₂ n) (norm_nonneg _)) (h n) 2

private lemma abs_sub_le_of_mem_uIcc {a b x : ℝ} (hx : x ∈ Set.uIcc a b) : |x - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]; linarith

private lemma conv_hermitian {T s₁ s₂ : ℝ} (K : ℤ → ℤ → ℂ)
    (hK : ∀ n m : ℤ, K (-n) (-m) = star (K n m))
    (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) (n : ℤ)
    (hs : Summable fun m : ℤ ↦ K n m * u.coeff (n - m) * v.coeff m) :
    (∑' m : ℤ, K (-n) m * u.coeff (-n - m) * v.coeff m) =
      star (∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m) := by
  have hconj : star (∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m) =
      ∑' m : ℤ, star (K n m * u.coeff (n - m) * v.coeff m) := by
    simpa [Complex.star_def, map_ofNat] using Complex.conjCLE.toContinuousLinearMap.map_tsum hs
  rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun m ↦ by
    simp only [Equiv.neg_apply, show -n - (-m) = -(n - m) by ring, hK n m, u.coeff_neg,
      v.coeff_neg, star_mul']

private def mkConvCLM {T s₁ s₂ s₃ : ℝ} (K : ℤ → ℤ → ℂ)
    (f : CircleBesselSobolev T s₁ → CircleBesselSobolev T s₂ → CircleBesselSobolev T s₃)
    (hf : ∀ u v n, (f u v).coeff n = ∑' m : ℤ, K n m * u.coeff (n - m) * v.coeff m)
    (hs : ∀ (u : CircleBesselSobolev T s₁) (v : CircleBesselSobolev T s₂) n,
      Summable fun m : ℤ ↦ K n m * u.coeff (n - m) * v.coeff m)
    (C : ℝ) (hbd : ∀ u v, ‖f u v‖ ≤ C * ‖u‖ * ‖v‖) :
    CircleBesselSobolev T s₁ →L[ℝ] CircleBesselSobolev T s₂ →L[ℝ]
      CircleBesselSobolev T s₃ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ f
    (fun u₁ u₂ v ↦ by
      ext n; rw [hf, coeff_add, hf, hf, ← (hs u₁ v n).tsum_add (hs u₂ v n)]
      exact tsum_congr fun m ↦ by simp only [coeff_add]; ring)
    (fun c u v ↦ by
      ext n; rw [hf, coeff_smul, hf, Complex.real_smul, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by simp only [coeff_smul, Complex.real_smul]; ring)
    (fun u v₁ v₂ ↦ by
      ext n; rw [hf, coeff_add, hf, hf, ← (hs u v₁ n).tsum_add (hs u v₂ n)]
      exact tsum_congr fun m ↦ by simp only [coeff_add]; ring)
    (fun c u v ↦ by
      ext n; rw [hf, coeff_smul, hf, Complex.real_smul, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by simp only [coeff_smul, Complex.real_smul]; ring)) C hbd

private lemma tendsto_zero_of_coeff_tendsto_of_weight_le {T t : ℝ}
    {f : ℕ → CircleBesselSobolev T t} {g : CircleBesselSobolev T t} {C : ℝ}
    (hpt : ∀ k : ℤ, Tendsto (fun n ↦ (f n).coeff k) atTop (𝓝 0))
    (hdom : ∀ (n : ℕ) (k : ℤ), ‖(f n).coeff k‖ ≤ C * ‖g.coeff k‖) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
  have hsq : Tendsto (fun n : ℕ ↦ ‖f n‖ ^ 2) atTop (𝓝 0) := by
    have hpt2 (k : ℤ) : Tendsto (fun n : ℕ ↦
        (1 + besselFreq T k ^ 2) ^ t * ‖(f n).coeff k‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
        ((hpt k).norm.pow 2).const_mul ((1 + besselFreq T k ^ 2) ^ t)
    have hbd (n : ℕ) (k : ℤ) : ‖(1 + besselFreq T k ^ 2) ^ t * ‖(f n).coeff k‖ ^ 2‖ ≤
        C ^ 2 * ((1 + besselFreq T k ^ 2) ^ t * ‖g.coeff k‖ ^ 2) := by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
        (one_add_besselFreq_sq_pos T k).le t) (sq_nonneg _))]
      have hsqk : ‖(f n).coeff k‖ ^ 2 ≤ C ^ 2 * ‖g.coeff k‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hdom n k) 2
      nlinarith [Real.rpow_nonneg (one_add_besselFreq_sq_pos T k).le t]
    simpa only [tsum_zero, ← norm_sq_eq_tsum] using tendsto_tsum_of_dominated_convergence
      (g.summable_bessel.mul_left (C ^ 2)) hpt2 (Filter.Eventually.of_forall hbd)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-! ### 1. Gaussian Fourier Mollifiers -/

private lemma norm_derivMultiplier_eq_abs_besselFreq {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ‖(2 * π * Complex.I * n / T : ℂ)‖ = |besselFreq T n| := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg hT.le, abs_besselFreq hT]; ring

private def gaussKernel (T : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2)

private lemma gaussKernel_pos (T : ℝ) (n : ℕ) (k : ℤ) : 0 < gaussKernel T n k := Real.exp_pos _

private lemma gaussKernel_le_one (T : ℝ) (n : ℕ) (k : ℤ) : gaussKernel T n k ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))

private lemma gaussKernel_neg (T : ℝ) (n : ℕ) (k : ℤ) :
    gaussKernel T n (-k) = gaussKernel T n k := by
  simp only [gaussKernel, besselFreq_neg, neg_div, neg_sq]

private lemma tendsto_gaussKernel (T : ℝ) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ gaussKernel T n k) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ besselFreq T k / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have harg : Tendsto (fun n : ℕ ↦ -(besselFreq T k / (n + 1 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, neg_zero] using (hdiv.pow 2).neg
  simpa only [Function.comp_def, gaussKernel, Real.exp_zero] using
    (Real.continuous_exp.tendsto 0).comp harg

private lemma besselWeight_sub_mul_gaussKernel_le (T t q : ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ k : ℤ, besselWeight T q k * gaussKernel T n k ≤ C * besselWeight T t k := by
  rcases le_or_gt q t with hqt | _
  · exact ⟨1, zero_le_one, fun k ↦ by
      rw [one_mul]; exact (mul_le_mul (besselWeight_le_besselWeight T hqt k)
        (gaussKernel_le_one T n k) (gaussKernel_pos T n k).le
        (besselWeight_nonneg _ _ _)).trans_eq (mul_one _)⟩
  · let M : ℕ := max 1 ⌈(q - t) / 2⌉₊
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_left 1 ⌈(q - t) / 2⌉₊
    have hM_ge : (q - t) / 2 ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(q - t) / 2⌉₊)
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨(n + 1 : ℝ) ^ (2 * M) * (M : ℝ) ^ M, by positivity, fun k ↦ ?_⟩
    let y : ℝ := (besselFreq T k / (n + 1 : ℝ)) ^ 2
    have hbase : 1 + besselFreq T k ^ 2 ≤ (n + 1 : ℝ) ^ 2 * (1 + y) := by
      have hn2 : 1 ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ hn1
      rw [show besselFreq T k ^ 2 = (n + 1 : ℝ) ^ 2 * y by
        dsimp [y]; rw [div_pow]; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]]; nlinarith
    have h1y : 1 + y ≤ (M : ℝ) * Real.exp (y / M) := by
      have := Real.add_one_le_exp (y / M)
      have := mul_div_cancel₀ y (by positivity : (M : ℝ) ≠ 0); nlinarith
    have hexp_y : (1 + y) ^ M ≤ (M : ℝ) ^ M * Real.exp y :=
      (pow_le_pow_left₀ (by positivity) h1y M).trans_eq <| by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)]
    have hwt : besselWeight T (q - t) k ≤ (1 + besselFreq T k ^ 2) ^ M := by
      rw [besselWeight_def]; exact (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (sq_nonneg _)) hM_ge).trans_eq (Real.rpow_natCast _ M)
    have hprod : besselWeight T (q - t) k * gaussKernel T n k ≤
        (n + 1 : ℝ) ^ (2 * M) * (M : ℝ) ^ M :=
      (mul_le_mul_of_nonneg_right (hwt.trans (pow_le_pow_left₀ (by positivity) hbase M))
        (Real.exp_pos _).le).trans <| by
        rw [mul_pow, ← pow_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le)
          (by positivity)).trans_eq (by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    rw [show besselWeight T q k = besselWeight T (q - t) k * besselWeight T t k by
      rw [← besselWeight_add]; congr 1; ring, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hprod (besselWeight_nonneg _ _ _)

private lemma mollifyGauss_weight_bound (T t q : ℝ) (n : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    besselWeight T q k * ‖gaussKernel T n k • c k‖ ≤
      Classical.choose (besselWeight_sub_mul_gaussKernel_le T t q n) *
        (besselWeight T t k * ‖c k‖) := by
  have hC := (Classical.choose_spec (besselWeight_sub_mul_gaussKernel_le T t q n)).2 k
  rw [norm_smul, Real.norm_of_nonneg (gaussKernel_pos T n k).le, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- Smooth Gaussian Fourier mollifier `v ↦ (exp(-(ξ_T(k)/(n+1))²) v_k)_k` mapping `H^t → H^q`
for any regularity orders `t, q : ℝ`. -/
def mollifyGauss (T t : ℝ) (n : ℕ) (q : ℝ) :
    CircleBesselSobolev T t →L[ℝ] CircleBesselSobolev T q :=
  LinearMap.mkContinuous
    { toFun v := ⟨fun k ↦ gaussKernel T n k • v.coeff k,
        fun k ↦ by simp only [gaussKernel_neg, v.coeff_neg, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal],
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
          simpa only [mul_pow, besselWeight_sq] using pow_le_pow_left₀
            (mul_nonneg (besselWeight_nonneg T q k) (norm_nonneg _))
            (mollifyGauss_weight_bound T t q n v.coeff k) 2) (v.summable_bessel.mul_left _)⟩
      map_add' := fun u v ↦ by ext k; simp [smul_add]
      map_smul' := fun c v ↦ by
        ext k; simp only [coeff_smul, RingHom.id_apply, Complex.real_smul]; ring }
    (Classical.choose (besselWeight_sub_mul_gaussKernel_le T t q n)) fun v ↦
      norm_le_of_forall_weight_le
        (Classical.choose_spec (besselWeight_sub_mul_gaussKernel_le T t q n)).1
        (mollifyGauss_weight_bound T t q n v.coeff)

@[simp] theorem coeff_mollifyGauss (T t : ℝ) (n : ℕ) (q : ℝ) (v : CircleBesselSobolev T t)
    (k : ℤ) :
    (mollifyGauss T t n q v).coeff k =
      Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2) • v.coeff k := by rfl

/-- For `q ≤ t`, `mollifyGauss T t n q` is a contraction: `‖mollifyGauss T t n q v‖ ≤ ‖v‖`. -/
theorem norm_mollifyGauss_le_one (T : ℝ) {t q : ℝ} (hqt : q ≤ t) (n : ℕ)
    (v : CircleBesselSobolev T t) : ‖mollifyGauss T t n q v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using norm_le_of_forall_weight_le (v := mollifyGauss T t n q v) (C := 1)
    zero_le_one fun k ↦ by
      rw [one_mul, coeff_mollifyGauss, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, mul_comm (besselWeight T q k)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (besselWeight_nonneg T q k)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))).trans
          (besselWeight_le_besselWeight T hqt k)) (norm_nonneg (v.coeff k))

/-- Strong approximation `mollifyGauss T t n t v → v` in `CircleBesselSobolev T t` as `n → ∞`. -/
theorem tendsto_mollifyGauss (T t : ℝ) (v : CircleBesselSobolev T t) :
    Tendsto (fun n : ℕ ↦ mollifyGauss T t n t v) atTop (𝓝 v) := by
  refine tendsto_sub_nhds_zero_iff.1
    (tendsto_zero_of_coeff_tendsto_of_weight_le (f := fun n ↦ mollifyGauss T t n t v - v)
      (g := v) (C := 1) (fun k ↦ ?_) (fun n k ↦ ?_))
  · have hr : Tendsto (fun n : ℕ ↦ gaussKernel T n k - 1) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_gaussKernel T k).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const (v.coeff k)).congr
        fun n ↦ by
          rw [coeff_sub, coeff_mollifyGauss, Complex.real_smul]; dsimp [gaussKernel]
          push_cast; ring
  · rw [coeff_sub, coeff_mollifyGauss, Complex.real_smul,
      show ((Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2) : ℝ) : ℂ) * v.coeff k -
        v.coeff k = ((gaussKernel T n k - 1 : ℝ) : ℂ) * v.coeff k by
          dsimp only [gaussKernel]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2
      ⟨by linarith [gaussKernel_pos T n k], by linarith [gaussKernel_le_one T n k]⟩)

@[simp] theorem mollifyGauss_inclusion (T : ℝ) {r s q : ℝ} (hrs : r ≤ s) (n : ℕ)
    (v : CircleBesselSobolev T s) :
    mollifyGauss T r n q (inclusion hrs v) = mollifyGauss T s n q v := by ext k; simp

@[simp] theorem inclusion_mollifyGauss (T : ℝ) {t q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (n : ℕ)
    (v : CircleBesselSobolev T t) :
    inclusion hq (mollifyGauss T t n q₂ v) = mollifyGauss T t n q₁ v := by ext k; simp

/-- Gaussian mollifiers commute with differentiation `derivCLM`. -/
theorem derivCLM_mollifyGauss (T : ℝ) [Fact (0 < T)] {t s q₁ q₂ : ℝ} (hts : s + 1 ≤ t)
    (hq : q₁ + 1 ≤ q₂) (n : ℕ) (v : CircleBesselSobolev T t) :
    derivCLM T hq (mollifyGauss T t n q₂ v) = mollifyGauss T s n q₁ (derivCLM T hts v) := by
  ext k; simp only [coeff_derivCLM, coeff_mollifyGauss, Complex.real_smul]; ring

/-- Gaussian mollifiers commute with Bessel multipliers `besselShiftCLM`. -/
theorem besselShiftCLM_mollifyGauss (T σ : ℝ) {t s q₁ q₂ : ℝ} (hts : s + σ ≤ t)
    (hq : q₁ + σ ≤ q₂) (n : ℕ) (v : CircleBesselSobolev T t) :
    besselShiftCLM T σ hq (mollifyGauss T t n q₂ v) =
      mollifyGauss T s n q₁ (besselShiftCLM T σ hts v) := by
  ext k; simp only [coeff_besselShiftCLM, coeff_mollifyGauss, Complex.real_smul]; ring

/-! ### 2. Friedrichs Commutator and `L`-Core Approximation -/

private lemma abs_mul_exp_neg_sq_sub_le (η₁ η₂ : ℝ) :
    |η₁ * (Real.exp (-η₁ ^ 2) - Real.exp (-η₂ ^ 2))| ≤ 4 * |η₁ - η₂| := by
  have hexp (η : ℝ) : 0 < Real.exp (-η ^ 2) ∧ Real.exp (-η ^ 2) ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))⟩
  rcases le_or_gt |η₁| (2 * |η₁ - η₂|) with hsmall | hlarge
  · rw [abs_mul]
    have hdiff : |Real.exp (-η₁ ^ 2) - Real.exp (-η₂ ^ 2)| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hexp η₁).1, (hexp η₂).2], by linarith [(hexp η₁).2, (hexp η₂).1]⟩
    nlinarith [abs_nonneg η₁, abs_nonneg (η₁ - η₂)]
  · have hderiv (η : ℝ) (_ : η ∈ Set.uIcc η₁ η₂) :
        HasDerivWithinAt (fun x ↦ η₁ * Real.exp (-x ^ 2))
          (η₁ * (-2 * η * Real.exp (-η ^ 2))) (Set.uIcc η₁ η₂) η := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * η)) η :=
        ((hasDerivAt_neg (η ^ 2)).comp η (hasDerivAt_pow 2 η)).congr_deriv (by ring)
      convert ((HasDerivAt.exp h1).const_mul η₁).hasDerivWithinAt (s := Set.uIcc η₁ η₂) using 1
      ring
    have hbound (η : ℝ) (hη : η ∈ Set.uIcc η₁ η₂) : ‖η₁ * (-2 * η * Real.exp (-η ^ 2))‖ ≤ 4 := by
      have hη_sub := abs_sub_le_of_mem_uIcc hη
      have hlo : |η₁| / 2 ≤ |η| := by
        have htri := abs_sub_abs_le_abs_sub η₁ η
        rw [abs_sub_comm η₁ η] at htri; rw [abs_sub_comm η₂ η₁] at hη_sub; linarith
      have hle : η ^ 2 ≤ Real.exp (η ^ 2) := by linarith [Real.add_one_le_exp (η ^ 2)]
      have hsq_exp : η ^ 2 * Real.exp (-η ^ 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hle (hexp η).1.le).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (hexp η).1]
      calc |η₁| * (2 * |η| * Real.exp (-η ^ 2))
          ≤ (2 * |η|) * (2 * |η| * Real.exp (-η ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * (η ^ 2 * Real.exp (-η ^ 2)) := by rw [← sq_abs η]; ring
        _ ≤ 4 := by linarith
    simpa only [Real.norm_eq_abs, ← mul_sub] using
      (convex_uIcc η₁ η₂).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        Set.right_mem_uIcc Set.left_mem_uIcc

private lemma abs_besselFreq_mul_gaussKernel_sub_le (T : ℝ) (n : ℕ) (j k : ℤ) :
    |besselFreq T j * (gaussKernel T n j - gaussKernel T n k)| ≤ 4 * |besselFreq T (k - j)| := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [show besselFreq T j * (gaussKernel T n j - gaussKernel T n k) =
      (n + 1 : ℝ) * ((besselFreq T j / (n + 1 : ℝ)) *
        (Real.exp (-(besselFreq T j / (n + 1 : ℝ)) ^ 2) -
          Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2))) by
      dsimp [gaussKernel]; field_simp [hn.ne'], abs_mul, abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_sub_le _ _) hn.le).trans_eq ?_
  rw [mul_left_comm]; nth_rw 1 [← abs_of_pos hn]; rw [← abs_mul]
  congr 1; rw [show (n + 1 : ℝ) * (besselFreq T j / (n + 1 : ℝ) -
      besselFreq T k / (n + 1 : ℝ)) = -(besselFreq T (k - j)) by
    simp only [besselFreq_def, Int.cast_sub]; field_simp [hn.ne']; ring, abs_neg]

private def absDerivEl (T : ℝ) [hT : Fact (0 < T)] {r : ℝ} (u : CircleBesselSobolev T (r + 1)) :
    CircleBesselSobolev T r where
  coeff m := ((|besselFreq T m| * ‖u.coeff m‖ : ℝ) : ℂ)
  coeff_neg m := by simp [u.coeff_neg m]
  summable_bessel := (derivCLM T (le_rfl : r + 1 ≤ r + 1) u).summable_bessel.congr fun m ↦ by
    rw [coeff_derivCLM, norm_mul, norm_derivMultiplier_eq_abs_besselFreq hT.out,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]

private lemma norm_absDerivEl_le (T : ℝ) [hT : Fact (0 < T)] {r : ℝ}
    (u : CircleBesselSobolev T (r + 1)) : ‖absDerivEl T u‖ ≤ ‖u‖ :=
  (norm_le_of_forall_weight_le (v := absDerivEl T u)
    (u := derivCLM T (le_rfl : r + 1 ≤ r + 1) u) zero_le_one fun m ↦ by
      rw [one_mul, coeff_derivCLM, norm_mul, norm_derivMultiplier_eq_abs_besselFreq hT.out]
      change besselWeight T r m * ‖((|besselFreq T m| * ‖u.coeff m‖ : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]).trans
    (by simpa only [one_mul] using norm_derivCLM_le T (le_rfl : r + 1 ≤ r + 1) u)

private def absEl {T s : ℝ} (v : CircleBesselSobolev T s) : CircleBesselSobolev T s where
  coeff m := ((‖v.coeff m‖ : ℝ) : ℂ)
  coeff_neg m := by simp [v.coeff_neg m]
  summable_bessel := v.summable_bessel.congr fun m ↦ by simp

private lemma norm_absEl_eq {T s : ℝ} (v : CircleBesselSobolev T s) : ‖absEl v‖ = ‖v‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]; exact tsum_congr fun m ↦ by simp [absEl]

private lemma friedrichs_term_norm_le {T : ℝ} (hT : 0 < T) (n : ℕ) (c₁ c₂ : ℤ → ℂ) (k j : ℤ) :
    ‖(2 * π * Complex.I * j / T : ℂ) * ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ) *
        c₁ (k - j) * c₂ j‖ ≤ 4 * (|besselFreq T (k - j)| * ‖c₁ (k - j)‖ * ‖c₂ j‖) := by
  rw [norm_mul, norm_mul, norm_mul, norm_derivMultiplier_eq_abs_besselFreq hT, Complex.norm_real,
    Real.norm_eq_abs, ← abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_right (abs_besselFreq_mul_gaussKernel_sub_le T n j k)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

private lemma summable_friedrichs_maj (T : ℝ) [Fact (0 < T)] {r t : ℝ} (ht₁ : -r ≤ t)
    (ht₂ : t ≤ r) (u : CircleBesselSobolev T (r + 1)) (v : CircleBesselSobolev T t) (k : ℤ) :
    Summable fun j : ℤ ↦ 4 * (|besselFreq T (k - j)| * ‖u.coeff (k - j)‖ * ‖v.coeff j‖) :=
  ((Complex.reCLM.summable (summable_coeff_mul T ht₁ ht₂ (absDerivEl T u) (absEl v) k)).congr
    fun j ↦ by simp [absDerivEl, absEl, mul_assoc]).mul_left 4

private lemma summable_friedrichs_term (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ}
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) (k : ℤ) :
    Summable fun j : ℤ ↦ (2 * π * Complex.I * j / T : ℂ) *
      ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ) * u.coeff (k - j) * v.coeff j :=
  Summable.of_norm_bounded (summable_friedrichs_maj T ht₁ ht₂ u v k) fun j ↦
    (friedrichs_term_norm_le hT.out n u.coeff v.coeff k j).trans_eq (by simp)

private lemma friedrichs_majorant_coeff (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) (k : ℤ) :
    ‖∑' j : ℤ, (2 * π * Complex.I * j / T : ℂ) *
        ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ) * u.coeff (k - j) * v.coeff j‖ ≤
      4 * ‖(mulActionCLM T hr ht₁ ht₂ (absDerivEl T u) (absEl v)).coeff k‖ := by
  have hs := summable_friedrichs_term T ht₁ ht₂ n u v k
  have hre : (mulActionCLM T hr ht₁ ht₂ (absDerivEl T u) (absEl v)).coeff k =
      ((∑' j : ℤ, |besselFreq T (k - j)| * ‖u.coeff (k - j)‖ * ‖v.coeff j‖ : ℝ) : ℂ) := by
    rw [coeff_mulActionCLM,
      Complex.ofReal_tsum (fun j : ℤ ↦ |besselFreq T (k - j)| * ‖u.coeff (k - j)‖ * ‖v.coeff j‖)]
    exact tsum_congr fun j ↦ by simp only [absDerivEl, absEl, ← Complex.ofReal_mul, mul_assoc]
  rw [hre, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
    ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum
    (friedrichs_term_norm_le hT.out n u.coeff v.coeff k)
    (summable_friedrichs_maj T ht₁ ht₂ u v k))

private def friedrichsCommutatorAux (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) : CircleBesselSobolev T t where
  coeff k := ∑' j : ℤ, (2 * π * Complex.I * j / T : ℂ) *
    ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ) * u.coeff (k - j) * v.coeff j
  coeff_neg k := conv_hermitian (fun a b ↦ (2 * π * Complex.I * b / T : ℂ) *
      ((gaussKernel T n b - gaussKernel T n a : ℝ) : ℂ))
    (fun a b ↦ by
      have hm : (2 * π * Complex.I * ((-b : ℤ) : ℂ) / T : ℂ) =
          star (2 * π * Complex.I * (b : ℂ) / T : ℂ) := by
        simp only [Int.cast_neg, Complex.star_def, map_div₀, map_mul, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I, map_intCast]; ring
      simp only [gaussKernel_neg, hm, star_mul', Complex.star_def, Complex.conj_ofReal])
    u v k (summable_friedrichs_term T ht₁ ht₂ n u v k)
  summable_bessel := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((mulActionCLM T hr ht₁ ht₂ (absDerivEl T u) (absEl v)).summable_bessel.mul_left (4 ^ 2))
    have hwt := mul_le_mul_of_nonneg_left (friedrichs_majorant_coeff T hr ht₁ ht₂ n u v k)
      (besselWeight_nonneg T t k)
    rw [mul_left_comm] at hwt
    simpa only [mul_pow, besselWeight_sq] using
      pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T t k) (norm_nonneg _)) hwt 2

private lemma norm_friedrichsCommutatorAux_le (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) :
    ‖friedrichsCommutatorAux T hr ht₁ ht₂ n u v‖ ≤ 4 * ‖mulActionCLM T hr ht₁ ht₂‖ * ‖u‖ * ‖v‖ :=
  calc ‖friedrichsCommutatorAux T hr ht₁ ht₂ n u v‖
      ≤ 4 * ‖mulActionCLM T hr ht₁ ht₂ (absDerivEl T u) (absEl v)‖ :=
        norm_le_of_forall_weight_le zero_le_four fun k ↦
          (mul_le_mul_of_nonneg_left (friedrichs_majorant_coeff T hr ht₁ ht₂ n u v k)
            (besselWeight_nonneg T t k)).trans_eq (by ring)
    _ ≤ 4 * (‖mulActionCLM T hr ht₁ ht₂‖ * ‖absDerivEl T u‖ * ‖absEl v‖) := by
        gcongr; exact (mulActionCLM T hr ht₁ ht₂).le_opNorm₂ _ _
    _ ≤ 4 * ‖mulActionCLM T hr ht₁ ht₂‖ * ‖u‖ * ‖v‖ := by
        rw [norm_absEl_eq, show 4 * ‖mulActionCLM T hr ht₁ ht₂‖ * ‖u‖ * ‖v‖ =
          4 * (‖mulActionCLM T hr ht₁ ht₂‖ * ‖u‖ * ‖v‖) by ring]
        gcongr; exact norm_absDerivEl_le T u

/-- **Friedrichs Commutator** `(k ↦ ∑' j, (2π i j / T) (m_n(j) - m_n(k)) u_{k-j} v_j)` mapping
`H^{r+1} × H^t → H^t` uniformly in the mollifier parameter `n : ℕ`, for `1 / 2 < r` and
`-r ≤ t ≤ r`. -/
def friedrichsCommutatorCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) :
    CircleBesselSobolev T (r + 1) →L[ℝ] CircleBesselSobolev T t →L[ℝ]
      CircleBesselSobolev T t :=
  mkConvCLM (fun k j ↦
      (2 * π * Complex.I * j / T : ℂ) * ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ))
    (friedrichsCommutatorAux T hr ht₁ ht₂ n) (fun _ _ _ ↦ rfl)
    (fun u v k ↦ summable_friedrichs_term T ht₁ ht₂ n u v k)
    (4 * ‖mulActionCLM T hr ht₁ ht₂‖) (norm_friedrichsCommutatorAux_le T hr ht₁ ht₂ n)

@[simp] theorem coeff_friedrichsCommutatorCLM (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) (k : ℤ) :
    (friedrichsCommutatorCLM T hr ht₁ ht₂ n u v).coeff k =
      ∑' j : ℤ, (2 * π * Complex.I * j / T : ℂ) *
        ((Real.exp (-(besselFreq T j / (n + 1 : ℝ)) ^ 2) -
          Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2) : ℝ) : ℂ) *
        u.coeff (k - j) * v.coeff j := by rfl

/-- Uniform operator bound for `friedrichsCommutatorCLM` independent of the mollifier parameter
`n : ℕ`. -/
theorem friedrichs_commutator_bound (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) :
    ∃ C > 0, ∀ (n : ℕ) (u : CircleBesselSobolev T (r + 1)) (v : CircleBesselSobolev T t),
      ‖friedrichsCommutatorCLM T hr ht₁ ht₂ n u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨max 1 (4 * ‖mulActionCLM T hr ht₁ ht₂‖), lt_max_of_lt_left zero_lt_one, fun n u v ↦
    (norm_friedrichsCommutatorAux_le T hr ht₁ ht₂ n u v).trans
      (by gcongr; exact le_max_right _ _)⟩

/-- Distributional Friedrichs commutator identity `u ∂_x(P_n v) = P_n(u ∂_x v) + [u ∂_x, P_n] v`
in `H^t` for `u ∈ H^{r+1}` and `v ∈ H^t` (`1 / 2 < r`, `-r ≤ t ≤ r`). -/
theorem mulActionCLM_derivCLM_mollifyGauss_eq (T : ℝ) [Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (n : ℕ) (u : CircleBesselSobolev T (r + 1))
    (v : CircleBesselSobolev T t) :
    mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t)
        (by linarith : t ≤ r + 1) u
        (derivCLM T (by linarith : t + 1 ≤ t + 1) (mollifyGauss T t n (t + 1) v)) =
      mollifyGauss T (t - 1) n t
          (mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t - 1)
            (by linarith : t - 1 ≤ r + 1) u (derivCLM T (by linarith : (t - 1) + 1 ≤ t) v)) +
        friedrichsCommutatorCLM T hr ht₁ ht₂ n u v := by
  ext k
  have hs2 := (summable_coeff_mul T (by linarith : -(r + 1) ≤ t - 1)
    (by linarith : t - 1 ≤ r + 1) u (derivCLM T (by linarith : (t - 1) + 1 ≤ t) v) k).mul_left
    ((gaussKernel T n k : ℝ) : ℂ)
  simp only [coeff_derivCLM] at hs2
  simp only [coeff_add, coeff_mulActionCLM, coeff_derivCLM, coeff_mollifyGauss,
    coeff_friedrichsCommutatorCLM, Complex.real_smul]
  have hs3 : Summable fun j : ℤ ↦ (2 * π * Complex.I * j / T : ℂ) *
      ((Real.exp (-(besselFreq T j / (n + 1 : ℝ)) ^ 2) -
        Real.exp (-(besselFreq T k / (n + 1 : ℝ)) ^ 2) : ℝ) : ℂ) *
      u.coeff (k - j) * v.coeff j := by
    simpa only [gaussKernel] using summable_friedrichs_term T ht₁ ht₂ n u v k
  dsimp only [gaussKernel] at hs2
  rw [← tsum_mul_left, ← hs2.tsum_add hs3]
  exact tsum_congr fun j ↦ by rw [Complex.ofReal_sub]; ring

/-- **Friedrichs Core Approximation (`L`-core).** If `w ∈ H^t` agrees with `u * ∂_x v` in
`H^{t-1}`, then setting `v_n := mollifyGauss T t n (t + 1) v`, both `mollifyGauss T t n t v → v`
and `u * ∂_x v_n → w` strongly in `H^t`. -/
theorem friedrichs_core_approx (T : ℝ) [hT : Fact (0 < T)] {r t : ℝ} (hr : 1 / 2 < r)
    (ht₁ : -r ≤ t) (ht₂ : t ≤ r) (u : CircleBesselSobolev T (r + 1))
    (v w : CircleBesselSobolev T t)
    (hw : inclusion (by linarith : t - 1 ≤ t) w =
      mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t - 1)
        (by linarith : t - 1 ≤ r + 1) u (derivCLM T (by linarith : (t - 1) + 1 ≤ t) v)) :
    Tendsto (fun n : ℕ ↦ mollifyGauss T t n t v) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ ↦
        mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t)
          (by linarith : t ≤ r + 1) u
          (derivCLM T (by linarith : t + 1 ≤ t + 1) (mollifyGauss T t n (t + 1) v)))
        atTop (𝓝 w) := by
  refine ⟨tendsto_mollifyGauss T t v, ?_⟩
  have hid (n : ℕ) :
      mulActionCLM T (by linarith : 1 / 2 < r + 1) (by linarith : -(r + 1) ≤ t)
          (by linarith : t ≤ r + 1) u
          (derivCLM T (by linarith : t + 1 ≤ t + 1) (mollifyGauss T t n (t + 1) v)) =
        mollifyGauss T t n t w + friedrichsCommutatorCLM T hr ht₁ ht₂ n u v := by
    rw [mulActionCLM_derivCLM_mollifyGauss_eq T hr ht₁ ht₂ n u v, ← hw, mollifyGauss_inclusion]
  have hcomm_tendsto :
      Tendsto (fun n : ℕ ↦ friedrichsCommutatorCLM T hr ht₁ ht₂ n u v) atTop (𝓝 0) :=
    tendsto_zero_of_coeff_tendsto_of_weight_le
      (f := fun n ↦ friedrichsCommutatorCLM T hr ht₁ ht₂ n u v)
      (g := mulActionCLM T hr ht₁ ht₂ (absDerivEl T u) (absEl v))
      (fun k ↦ by
        have hpt (j : ℤ) : Tendsto (fun n : ℕ ↦ (2 * π * Complex.I * j / T : ℂ) *
            ((gaussKernel T n j - gaussKernel T n k : ℝ) : ℂ) * u.coeff (k - j) * v.coeff j)
            atTop (𝓝 0) := by
          have hr' : Tendsto (fun n : ℕ ↦ gaussKernel T n j - gaussKernel T n k) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_gaussKernel T j).sub (tendsto_gaussKernel T k)
          simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, zero_mul] using
            (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr').const_mul
              (2 * π * Complex.I * j / T : ℂ)).mul_const (u.coeff (k - j))).mul_const
              (v.coeff j)
        simpa only [tsum_zero, coeff_friedrichsCommutatorCLM, gaussKernel] using
          tendsto_tsum_of_dominated_convergence (summable_friedrichs_maj T ht₁ ht₂ u v k) hpt
            (Filter.Eventually.of_forall fun n j ↦
              friedrichs_term_norm_le hT.out n u.coeff v.coeff k j))
      (fun n k ↦ friedrichs_majorant_coeff T hr ht₁ ht₂ n u v k)
  simpa only [add_zero] using
    ((tendsto_mollifyGauss T t w).add hcomm_tendsto).congr fun n ↦ (hid n).symm

/-! ### 3. Transport `L²` Integration by Parts -/

private lemma inner_inclusion_eq_intervalIntegral_toPeriodicFun (T : ℝ) [Fact (0 < T)]
    {r s : ℝ} (hr : 1 / 2 < r) (hs : 1 / 2 < s) (a : CircleBesselSobolev T r)
    (b : CircleBesselSobolev T s) :
    ⟪inclusion (by linarith : (0 : ℝ) ≤ r) a, inclusion (by linarith : (0 : ℝ) ≤ s) b⟫_ℝ =
      T⁻¹ * ∫ x in (0 : ℝ)..T, toPeriodicFun T hr a x * toPeriodicFun T hs b x := by
  let μ := AddCircle.haarAddCircle (T := T)
  have hcoe {q : ℝ} (hq : 1 / 2 < q) (z : CircleBesselSobolev T q) :
      (toRealLpₗᵢ T (inclusion (by linarith : (0 : ℝ) ≤ q) z) : AddCircle T → ℝ) =ᵐ[μ]
        toContinuousMap T hq z := by
    rw [toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hq z]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (toContinuousMap T hq z)
  rw [inner_eq_integral_toRealLp, integral_congr_ae (by
      filter_upwards [hcoe hr a, hcoe hs b] with x h1 h2; rw [h1, h2]),
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (T := T) 0,
    zero_add, smul_eq_mul]; simp_rw [toPeriodicFun_def]

private lemma abs_intervalIntegral_mul_sq_sub_le {T : ℝ} (hT : 0 ≤ T) {U' V W : ℝ → ℝ}
    (hU' : Continuous U') (hV : Continuous V) (hW : Continuous W) {Mu Mv δ : ℝ}
    (hMu : ∀ x, |U' x| ≤ Mu) (hMv : ∀ x, |W x + V x| ≤ Mv) (hδ : ∀ x, |W x - V x| ≤ δ) :
    |(∫ x in (0 : ℝ)..T, U' x * W x ^ 2) - (∫ x in (0 : ℝ)..T, U' x * V x ^ 2)| ≤
      T * (Mu * Mv * δ) := by
  have hI1 : IntervalIntegrable (fun x ↦ U' x * W x ^ 2) volume 0 T :=
    (hU'.mul (hW.pow 2)).intervalIntegrable 0 T
  have hI2 : IntervalIntegrable (fun x ↦ U' x * V x ^ 2) volume 0 T :=
    (hU'.mul (hV.pow 2)).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_sub hI1 hI2]
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans <|
    (intervalIntegral.integral_mono hT (hI1.sub hI2).abs intervalIntegrable_const fun x ↦ ?_)
      |>.trans_eq (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  have hMu0 := (abs_nonneg _).trans (hMu x); have hMv0 := (abs_nonneg _).trans (hMv x)
  rw [show U' x * W x ^ 2 - U' x * V x ^ 2 = U' x * ((W x + V x) * (W x - V x)) by ring,
    abs_mul, abs_mul]
  exact (mul_le_mul (hMu x) (mul_le_mul (hMv x) (hδ x) (abs_nonneg _) hMv0) (by positivity)
    hMu0).trans_eq (by ring)

private lemma inner_mulActionCLM_derivCLM_eq_smooth (T : ℝ) [Fact (0 < T)] {r : ℝ}
    (hr : 3 / 2 < r) (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T 2) :
    ⟪mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
        (by linarith : (0 : ℝ) ≤ r) u
        (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) v)),
      inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) v)⟫_ℝ =
      -(1 / 2) * T⁻¹ * ∫ x in (0 : ℝ)..T,
        toPeriodicFun T (by linarith : 1 / 2 < r - 1)
          (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u) x *
          toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1)
            (inclusion (by norm_num : (1 : ℝ) ≤ 2) v) x ^ 2 := by
  let p₁ : CircleBesselSobolev T 1 := mulActionCLM T (by linarith : 1 / 2 < r)
    (by linarith : -r ≤ (1 : ℝ)) (by linarith : (1 : ℝ) ≤ r) u
    (derivCLM T (by norm_num : (1 : ℝ) + 1 ≤ 2) v)
  rw [show mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
      (by linarith : (0 : ℝ) ≤ r) u
      (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) v)) =
      inclusion (by norm_num : (0 : ℝ) ≤ 1) p₁ by ext n; simp [p₁],
    show inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) v) =
      inclusion (by norm_num : (0 : ℝ) ≤ 2) v by ext n; simp,
    inner_inclusion_eq_intervalIntegral_toPeriodicFun T (by norm_num) (by norm_num) p₁ v]
  let U := toPeriodicFun T (by linarith : 1 / 2 < r) u
  let V := toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 2) v
  let V' := toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1)
    (derivCLM T (by norm_num : (1 : ℝ) + 1 ≤ 2) v)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_toPeriodicFun T (by linarith : 1 / 2 < r - 1)
      (by linarith : (r - 1) + 1 ≤ r) u x)
    (fun x _ ↦ (by convert (HasDerivAt.pow (hasDerivAt_toPeriodicFun T
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) v x) 2) using 1; ring :
      HasDerivAt (fun y : ℝ ↦ V y ^ 2) (2 * V x * V' x) x))
    ((continuous_toPeriodicFun T (by linarith : 1 / 2 < r - 1) _).intervalIntegrable 0 T)
    (((continuous_const.mul (continuous_toPeriodicFun T (by norm_num) v)).mul
      (continuous_toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) _)).intervalIntegrable 0 T)
  rw [show toPeriodicFun T (by linarith : 1 / 2 < r) u = U from rfl,
    show U T = U 0 by simpa only [zero_add] using periodic_toPeriodicFun T _ u 0,
    show V T = V 0 by simpa only [zero_add] using periodic_toPeriodicFun T _ v 0,
    sub_self, zero_sub] at hibp
  have hint_eq : (∫ x in (0 : ℝ)..T,
      toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) p₁ x * V x) =
      (1 / 2) * ∫ x in (0 : ℝ)..T, U x * (2 * V x * V' x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [p₁, toPeriodicFun_mulActionCLM]; change (U x * V' x) * V x = _; ring
  change T⁻¹ * ∫ x in (0 : ℝ)..T, toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) p₁ x * V x = _
  rw [hint_eq, hibp, show toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1)
    (inclusion (by norm_num : (1 : ℝ) ≤ 2) v) = V by ext x; simp [V]]; ring

/-- **Transport `L²` Integration by Parts on `H¹`.** For `r > 3 / 2`, `u ∈ H^r`, and `v ∈ H¹`,
`⟪u ∂_x v, v⟫_{H⁰} = -(1 / 2) T⁻¹ ∫₀^T (∂_x u)(x) v(x)² dx`. -/
theorem inner_mulActionCLM_derivCLM_eq (T : ℝ) [hT : Fact (0 < T)] {r : ℝ} (hr : 3 / 2 < r)
    (u : CircleBesselSobolev T r) (v : CircleBesselSobolev T 1) :
    ⟪mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
        (by linarith : (0 : ℝ) ≤ r) u (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1) v),
      inclusion (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ =
      -(1 / 2) * T⁻¹ * ∫ x in (0 : ℝ)..T,
        toPeriodicFun T (by linarith : 1 / 2 < r - 1)
          (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u) x *
          toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) v x ^ 2 := by
  let vN (N : ℕ) := truncProj T 1 2 N v
  have hvN (N : ℕ) : inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N) = truncProj T 1 1 N v := by
    ext n; simp [vN]
  have hv_ten : Tendsto (fun N ↦ inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N)) atTop (𝓝 v) := by
    simpa only [hvN] using tendsto_truncProj T 1 v
  have hLHS : Tendsto (fun N ↦
      ⟪mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
          (by linarith : (0 : ℝ) ≤ r) u (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N))),
        inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N))⟫_ℝ)
      atTop (𝓝 _) :=
    ((((mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
      (by linarith : (0 : ℝ) ≤ r) u).continuous.comp
        (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous).continuousAt.tendsto).comp
      hv_ten).inner (((inclusion (T := T) (by norm_num : (0 : ℝ) ≤ 1)
      ).continuous.continuousAt.tendsto).comp hv_ten)
  let U' := toPeriodicFun T (by linarith : 1 / 2 < r - 1)
    (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u)
  let V := toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) v
  let VN (N : ℕ) := toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1)
    (inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N))
  obtain ⟨CU, _, hU_bd⟩ := exists_pos_abs_toPeriodicFun_le T (by linarith : 1 / 2 < r - 1)
  obtain ⟨CV, hCV, hV_bd⟩ := exists_pos_abs_toPeriodicFun_le T (by norm_num : (1 / 2 : ℝ) < 1)
  have hdiff : Tendsto (fun N : ℕ ↦
      |(∫ x in (0 : ℝ)..T, U' x * VN N x ^ 2) - (∫ x in (0 : ℝ)..T, U' x * V x ^ 2)|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (((tendsto_iff_norm_sub_tendsto_zero.1 hv_ten).const_mul
        CV).const_mul (CU * ‖derivCLM T (by linarith : (r - 1) + 1 ≤ r) u‖ *
          (CV * (2 * ‖v‖)))).const_mul T)
      (fun _ ↦ abs_nonneg _) fun N ↦
        abs_intervalIntegral_mul_sq_sub_le hT.out.le (continuous_toPeriodicFun _ _ _)
          (continuous_toPeriodicFun _ _ _) (continuous_toPeriodicFun _ _ _) (hU_bd _)
          (fun x ↦ (abs_add_le _ _).trans (by
            have hn : ‖inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N)‖ ≤ ‖v‖ := by
              rw [hvN]; exact ((truncProj T 1 1 N).le_opNorm v).trans
                (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProj_le le_rfl N))
            exact (add_le_add (hV_bd _ x) (hV_bd _ x)).trans (by nlinarith [hCV])))
          (fun x ↦ by
            simpa only [VN, V, ← toPeriodicFun_sub] using
              hV_bd (inclusion (by norm_num : (1 : ℝ) ≤ 2) (vN N) - v) x)
  have hRHS : Tendsto (fun N : ℕ ↦ -(1 / 2) * T⁻¹ * ∫ x in (0 : ℝ)..T, U' x * VN N x ^ 2)
      atTop (𝓝 (-(1 / 2) * T⁻¹ * ∫ x in (0 : ℝ)..T, U' x * V x ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmul : Tendsto (fun N : ℕ ↦ |-(1 / 2) * T⁻¹| *
        |(∫ x in (0 : ℝ)..T, U' x * VN N x ^ 2) - (∫ x in (0 : ℝ)..T, U' x * V x ^ 2)|)
        atTop (𝓝 0) := by simpa only [mul_zero] using hdiff.const_mul |-(1 / 2) * T⁻¹|
    exact hmul.congr fun N ↦ by rw [← mul_sub, Real.norm_eq_abs, abs_mul (-(1 / 2) * T⁻¹)]
  exact tendsto_nhds_unique hLHS
    (hRHS.congr fun N ↦ (inner_mulActionCLM_derivCLM_eq_smooth T hr u (vN N)).symm)

/-- **Transport `L²` Integration by Parts Estimate on `H⁰`.** For `r > 3 / 2`, `u ∈ H^r`, and
`v, w ∈ H⁰` with `w = u ∂_x v` in `H⁻¹`,
`|⟪w, v⟫_{H⁰}| ≤ (1 / 2) ‖toContinuousMap (∂_x u)‖ ‖v‖_{H⁰}²`. -/
theorem abs_inner_mulActionCLM_derivCLM_le (T : ℝ) [hT : Fact (0 < T)] {r : ℝ} (hr : 3 / 2 < r)
    (u : CircleBesselSobolev T r) (v w : CircleBesselSobolev T 0)
    (hw : inclusion (by norm_num : (-1 : ℝ) ≤ 0) w =
      mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ -1)
        (by linarith : (-1 : ℝ) ≤ r) u (derivCLM T (by norm_num : (-1 : ℝ) + 1 ≤ 0) v)) :
    |⟪w, v⟫_ℝ| ≤ (1 / 2) *
      ‖toContinuousMap T (by linarith : 1 / 2 < r - 1)
        (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u)‖ * ‖v‖ ^ 2 := by
  let u₁ : CircleBesselSobolev T ((r - 1) + 1) := inclusion (by linarith : (r - 1) + 1 ≤ r) u
  have hw₁ : inclusion (by linarith : (0 : ℝ) - 1 ≤ 0) w = mulActionCLM T
      (by linarith : 1 / 2 < (r - 1) + 1) (by linarith : -((r - 1) + 1) ≤ (0 : ℝ) - 1)
      (by linarith : (0 : ℝ) - 1 ≤ (r - 1) + 1) u₁
      (derivCLM T (by linarith : ((0 : ℝ) - 1) + 1 ≤ 0) v) := by
    ext k; simpa only [u₁, coeff_inclusion, coeff_mulActionCLM, coeff_derivCLM] using
      congrArg (fun z : CircleBesselSobolev T (-1) ↦ z.coeff k) hw
  obtain ⟨hv_ten, hw_ten⟩ := friedrichs_core_approx T (r := r - 1) (t := 0)
    (by linarith : 1 / 2 < r - 1) (by linarith : -(r - 1) ≤ (0 : ℝ))
    (by linarith : (0 : ℝ) ≤ r - 1) u₁ v w hw₁
  let v_n (n : ℕ) := mollifyGauss T 0 n 1 v
  have hv_inc (n : ℕ) : inclusion (by norm_num : (0 : ℝ) ≤ 1) (v_n n) =
      mollifyGauss T 0 n 0 v := by ext k; simp [v_n]
  have hw_eq (n : ℕ) : mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ (0 : ℝ))
      (by linarith : (0 : ℝ) ≤ r) u (derivCLM T (by norm_num : (0 : ℝ) + 1 ≤ 1) (v_n n)) =
      mulActionCLM T (by linarith : 1 / 2 < (r - 1) + 1) (by linarith : -((r - 1) + 1) ≤ (0 : ℝ))
        (by linarith : (0 : ℝ) ≤ (r - 1) + 1) u₁
        (derivCLM T (by linarith : (0 : ℝ) + 1 ≤ (0 : ℝ) + 1)
          (mollifyGauss T 0 n ((0 : ℝ) + 1) v)) := by ext k; simp [u₁, v_n]
  refine le_of_tendsto (((hw_ten.congr fun n ↦ (hw_eq n).symm).inner
    (hv_ten.congr fun n ↦ (hv_inc n).symm)).abs) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [inner_mulActionCLM_derivCLM_eq T hr u (v_n n)]
  let u' := derivCLM T (by linarith : (r - 1) + 1 ≤ r) u
  let M := ‖toContinuousMap T (by linarith : 1 / 2 < r - 1) u'‖
  have hL2 : T⁻¹ * ∫ x in (0 : ℝ)..T,
      toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) (v_n n) x ^ 2 =
      ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (v_n n)‖ ^ 2 := by
    have hi := inner_inclusion_eq_intervalIntegral_toPeriodicFun T
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 / 2 : ℝ) < 1) (v_n n) (v_n n)
    rw [real_inner_self_eq_norm_sq] at hi; simpa only [sq] using hi.symm
  have hv_norm : ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (v_n n)‖ ≤ ‖v‖ := by
    rw [hv_inc]; exact norm_mollifyGauss_le_one T le_rfl n v
  have hT_nonneg : 0 ≤ (1 / 2 : ℝ) * T⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 hT.out.le)
  rw [abs_mul, show |-(1 / 2) * T⁻¹| = (1 / 2) * T⁻¹ by
    rw [abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) (inv_pos.2 hT.out)), neg_mul, neg_neg]]
  calc (1 / 2) * T⁻¹ * |∫ x in (0 : ℝ)..T,
        toPeriodicFun T (by linarith : 1 / 2 < r - 1) u' x *
          toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) (v_n n) x ^ 2|
      ≤ (1 / 2) * T⁻¹ * ∫ x in (0 : ℝ)..T,
          M * toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) (v_n n) x ^ 2 :=
        mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs hT.out.le).trans
          (intervalIntegral.integral_mono hT.out.le
            ((continuous_toPeriodicFun _ _ _).mul ((continuous_toPeriodicFun _ _ _).pow 2)
              |>.intervalIntegrable 0 T).abs
            ((continuous_const.mul ((continuous_toPeriodicFun _ _ _).pow 2)).intervalIntegrable
              0 T)
            fun x ↦ by
              rw [abs_mul, abs_sq, ← sq_abs]
              exact mul_le_mul_of_nonneg_right (by
                rw [toPeriodicFun_def, ← Real.norm_eq_abs]
                exact ContinuousMap.norm_coe_le_norm _ _) (sq_nonneg _))) hT_nonneg
    _ = (1 / 2) * M * ‖inclusion (by norm_num : (0 : ℝ) ≤ 1) (v_n n)‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, ← hL2]; ring
    _ ≤ (1 / 2) * M * ‖v‖ ^ 2 := by gcongr

/-- Uniform constant form of the transport `L²` integration-by-parts bound on `H⁰`. -/
theorem exists_pos_abs_inner_mulActionCLM_derivCLM_le (T : ℝ) [Fact (0 < T)] {r : ℝ}
    (hr : 3 / 2 < r) :
    ∃ C > 0, ∀ (u : CircleBesselSobolev T r) (v w : CircleBesselSobolev T 0),
      inclusion (by norm_num : (-1 : ℝ) ≤ 0) w =
        mulActionCLM T (by linarith : 1 / 2 < r) (by linarith : -r ≤ -1)
          (by linarith : (-1 : ℝ) ≤ r) u (derivCLM T (by norm_num : (-1 : ℝ) + 1 ≤ 0) v) →
      |⟪w, v⟫_ℝ| ≤ C * ‖u‖ * ‖v‖ ^ 2 := by
  let L := toContinuousMap T (by linarith : 1 / 2 < r - 1)
  refine ⟨max 1 ((1 / 2) * ‖L‖), lt_max_of_lt_left zero_lt_one, fun u v w hw ↦ ?_⟩
  have h1 := abs_inner_mulActionCLM_derivCLM_le T hr u v w hw
  have hL : ‖L (derivCLM T (by linarith : (r - 1) + 1 ≤ r) u)‖ ≤ ‖L‖ * ‖u‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_derivCLM_le T _ u) (norm_nonneg L))
  exact h1.trans ((by nlinarith [sq_nonneg ‖v‖] : _ ≤ ((1 / 2) * ‖L‖) * ‖u‖ * ‖v‖ ^ 2).trans
    (by gcongr; exact le_max_right _ _))

end PeriodicBessel
