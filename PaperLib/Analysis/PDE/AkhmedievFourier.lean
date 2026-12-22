module

public import PaperLib.Analysis.PDE.AkhmedievBreather
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Spatial Fourier Series of the Akhmediev Breather and Trigonometric Resolvents

Exact Poisson–Laurent expansions and interval Fourier coefficients of shifted trigonometric
resolvents $u \mapsto (B - \cos u)^{-1}$ ($B > 1$), together with the explicit two-sided spatial
Fourier series, uniform convergence, and interval Fourier coefficients of `PDE.akhmedievBreather`
on one fundamental period $[0, \pi / \cos\phi]$ for $0 < \phi < \pi / 2$. All results are proved
under standard Lean axioms.

## Main declarations

- `PDE.trigResolventRatio`, `PDE.trigResolventRatio_pos`, `PDE.trigResolventRatio_lt_one`,
  `PDE.one_add_sq_trigResolventRatio`, `PDE.one_sub_sq_trigResolventRatio`.
- `PDE.summable_trigResolvent_int`, `PDE.hasSum_trigResolvent_int`,
  `PDE.hasSum_trigResolvent_nat_cos`, `PDE.fourierCoeffOn_trigResolvent`.
- `PDE.akhmedievFourierA`, `PDE.akhmedievFourierB`, `PDE.akhmedievFourierCoeff`,
  `PDE.one_lt_akhmedievFourierB`, `PDE.akhmedievBreather_eq_trigResolvent`.
- `PDE.hasSum_akhmedievBreather_fourier`, `PDE.tendstoUniformly_akhmedievBreather_fourier`,
  `PDE.fourierCoeffOn_akhmedievBreather`.

## References

* P. G. Grinevich, P. M. Santini, *The linear and nonlinear instability of the Akhmediev
  breather*, arXiv:2011.11402 (2020) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace PDE

open Filter MeasureTheory Set
open scoped Topology

private lemma sin_lt_one_of_mem_Ioo {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    Real.sin θ < 1 := by
  have hc : 0 < Real.cos θ ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩)
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_le_one θ]

/-! ### Trigonometric resolvent Poisson–Laurent series and interval Fourier coefficients -/

/-- Decay ratio $r(B) = B - \sqrt{B^2 - 1}$ of the trigonometric resolvent $(B - \cos u)^{-1}$. -/
def trigResolventRatio (B : ℝ) : ℝ := B - Real.sqrt (B ^ 2 - 1)

lemma trigResolventRatio_def (B : ℝ) : trigResolventRatio B = B - Real.sqrt (B ^ 2 - 1) := by rfl

@[simp, grind =] lemma trigResolventRatio_one : trigResolventRatio 1 = 1 := by
  simp [trigResolventRatio_def]

/-- Conjugate product identity $(B - \sqrt{B^2 - 1})(B + \sqrt{B^2 - 1}) = 1$ for $B > 1$. -/
theorem trigResolventRatio_mul_add_sqrt {B : ℝ} (hB : 1 < B) :
    trigResolventRatio B * (B + Real.sqrt (B ^ 2 - 1)) = 1 := by
  rw [trigResolventRatio_def]
  linear_combination -(Real.sq_sqrt (show 0 ≤ B ^ 2 - 1 by nlinarith))

/-- Strict positivity $0 < r(B)$ for $B > 1$. -/
theorem trigResolventRatio_pos {B : ℝ} (hB : 1 < B) : 0 < trigResolventRatio B :=
  pos_of_mul_pos_left (by rw [trigResolventRatio_mul_add_sqrt hB]; exact zero_lt_one)
    (by positivity : (0 : ℝ) ≤ B + Real.sqrt (B ^ 2 - 1))

/-- Strict contractivity $r(B) < 1$ for $B > 1$. -/
theorem trigResolventRatio_lt_one {B : ℝ} (hB : 1 < B) : trigResolventRatio B < 1 := by
  have hsqrt_pos : 0 < Real.sqrt (B ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  calc trigResolventRatio B = trigResolventRatio B * 1 := (mul_one _).symm
    _ < trigResolventRatio B * (B + Real.sqrt (B ^ 2 - 1)) :=
        mul_lt_mul_of_pos_left (by linarith) (trigResolventRatio_pos hB)
    _ = 1 := trigResolventRatio_mul_add_sqrt hB

/-- Joukowski identity $\frac{1 + r(B)^2}{2 r(B)} = B$ for $B > 1$. -/
theorem one_add_sq_trigResolventRatio {B : ℝ} (hB : 1 < B) :
    (1 + trigResolventRatio B ^ 2) / (2 * trigResolventRatio B) = B := by
  have hr : trigResolventRatio B ≠ 0 := (trigResolventRatio_pos hB).ne'
  have hprod := trigResolventRatio_mul_add_sqrt hB
  rw [show B + Real.sqrt (B ^ 2 - 1) = 2 * B - trigResolventRatio B by
    rw [trigResolventRatio_def]; ring] at hprod
  field_simp [hr]; linear_combination -hprod

/-- Joukowski discriminant identity $\frac{1 - r(B)^2}{2 r(B)} = \sqrt{B^2 - 1}$ for $B > 1$. -/
theorem one_sub_sq_trigResolventRatio {B : ℝ} (hB : 1 < B) :
    (1 - trigResolventRatio B ^ 2) / (2 * trigResolventRatio B) = Real.sqrt (B ^ 2 - 1) := by
  have hr : trigResolventRatio B ≠ 0 := (trigResolventRatio_pos hB).ne'
  have hprod := trigResolventRatio_mul_add_sqrt hB
  rw [show B + Real.sqrt (B ^ 2 - 1) = trigResolventRatio B + 2 * Real.sqrt (B ^ 2 - 1) by
    rw [trigResolventRatio_def]; ring] at hprod
  field_simp [hr]; linear_combination -hprod

private lemma summable_pow_natAbs_of_lt_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
  have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr₀ hr₁
  exact Summable.of_nat_of_neg (by simpa using hgeom) (by simpa using hgeom)

/-- Absolute summability on $\mathbb{Z}$ of the trigonometric resolvent Poisson–Laurent series for
$B > 1$. -/
theorem summable_trigResolvent_int {B : ℝ} (hB : 1 < B) (u : ℝ) :
    Summable (fun n : ℤ ↦
      ‖((trigResolventRatio B ^ n.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * u)‖) := by
  have hsqrt : 0 < Real.sqrt (B ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hr₀ : 0 ≤ trigResolventRatio B := (trigResolventRatio_pos hB).le
  rw [show (fun n : ℤ ↦
        ‖((trigResolventRatio B ^ n.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * n * u)‖) =
      fun n : ℤ ↦ (Real.sqrt (B ^ 2 - 1))⁻¹ * trigResolventRatio B ^ n.natAbs by
    ext n
    rw [norm_mul, show (Complex.I * (n : ℂ) * (u : ℂ)) = ((n * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hr₀ _) hsqrt.le), div_eq_inv_mul] ]
  exact (summable_pow_natAbs_of_lt_one hr₀ (trigResolventRatio_lt_one hB)).mul_left _

/-- Two-sided Poisson–Laurent `HasSum` expansion of $(B - \cos u)^{-1}$ over $\mathbb{Z}$ for
$B > 1$. -/
theorem hasSum_trigResolvent_int {B : ℝ} (hB : 1 < B) (u : ℝ) :
    HasSum (fun n : ℤ ↦
      ((trigResolventRatio B ^ n.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * n * u)) (((B - Real.cos u)⁻¹ : ℝ) : ℂ) := by
  let r := trigResolventRatio B
  let s := Real.sqrt (B ^ 2 - 1)
  have hr_pos : 0 < r := trigResolventRatio_pos hB
  have hr_lt : r < 1 := trigResolventRatio_lt_one hB
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hBcos_pos : 0 < B - Real.cos u := by linarith [Real.cos_le_one u]
  let zp : ℂ := (r : ℂ) * Complex.exp (Complex.I * u)
  let zm : ℂ := (r : ℂ) * Complex.exp (-Complex.I * u)
  have hzp_norm : ‖zp‖ < 1 := by
    rw [norm_mul, show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hzm_norm : ‖zm‖ < 1 := by
    rw [norm_mul, show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have h1zp : 1 - zp ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [show (1 : ℝ) = ‖zp‖ by simp [← h] ]
  have h1zm : 1 - zm ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [show (1 : ℝ) = ‖zm‖ by simp [← h] ]
  let g : ℤ → ℂ := fun n ↦ ((r ^ n.natAbs : ℝ) : ℂ) * Complex.exp (Complex.I * n * u)
  have hgp : HasSum (fun m : ℕ ↦ g m) (1 - zp)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hzp_norm).congr_fun fun m ↦ by
      simp only [g, zp, Int.natAbs_natCast, mul_pow, Complex.ofReal_pow, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
  have hgm : HasSum (fun m : ℕ ↦ g (-m)) (1 - zm)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hzm_norm).congr_fun fun m ↦ by
      simp only [g, zm, Int.natAbs_neg, Int.natAbs_natCast, mul_pow, Complex.ofReal_pow,
        ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
  have hg_int : HasSum g ((1 - zp)⁻¹ + (1 - zm)⁻¹ - 1) := by
    simpa [g] using HasSum.of_nat_of_neg hgp hgm
  have hprod_z : zp * zm = ((r ^ 2 : ℝ) : ℂ) := by
    dsimp only [zp, zm]
    rw [show (r : ℂ) * Complex.exp (Complex.I * u) *
        ((r : ℂ) * Complex.exp (-Complex.I * u)) =
      (r : ℂ) ^ 2 * (Complex.exp (Complex.I * u) * Complex.exp (-Complex.I * u)) by ring,
      ← Complex.exp_add, show Complex.I * (u : ℂ) + -Complex.I * u = 0 by ring,
      Complex.exp_zero, mul_one, Complex.ofReal_pow]
  have hsum_z : zp + zm = ((2 * r * Real.cos u : ℝ) : ℂ) := by
    dsimp only [zp, zm]
    rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
      show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
  have h1r2_add : 1 + r ^ 2 = 2 * r * B := by
    have h := one_add_sq_trigResolventRatio hB
    change (1 + r ^ 2) / (2 * r) = B at h; field_simp [hr_pos.ne'] at h; linarith
  have h1r2_sub : 1 - r ^ 2 = 2 * r * s := by
    have h := one_sub_sq_trigResolventRatio hB
    change (1 - r ^ 2) / (2 * r) = s at h; field_simp [hr_pos.ne'] at h; linarith
  have hrhs_g : (1 - zp)⁻¹ + (1 - zm)⁻¹ - 1 = ((s / (B - Real.cos u) : ℝ) : ℂ) := by
    have hden_eq : (1 - zp) * (1 - zm) = ((2 * r * (B - Real.cos u) : ℝ) : ℂ) := by
      rw [show (1 - zp) * (1 - zm) = 1 - (zp + zm) + zp * zm by ring, hsum_z, hprod_z,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add]; congr 1; linarith
    have hnum_eq : (1 - zm) + (1 - zp) - (1 - zp) * (1 - zm) = ((2 * r * s : ℝ) : ℂ) := by
      rw [show (1 - zm) + (1 - zp) - (1 - zp) * (1 - zm) = 1 - zp * zm by ring, hprod_z,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, h1r2_sub]
    have hBcos_c : ((B - Real.cos u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBcos_pos.ne'
    rw [Complex.ofReal_div]; field_simp [h1zp, h1zm, hBcos_c]
    rw [hnum_eq, hden_eq]; simp only [Complex.ofReal_mul]; ring
  rw [hrhs_g] at hg_int
  have hmul := hg_int.mul_left ((s⁻¹ : ℝ) : ℂ)
  have hse : s⁻¹ * (s / (B - Real.cos u)) = (B - Real.cos u)⁻¹ := by
    field_simp [hs_pos.ne', hBcos_pos.ne']
  rw [← Complex.ofReal_mul, hse] at hmul
  exact hmul.congr_fun fun n ↦ by
    dsimp only [g, r, s]; simp only [← mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div]

/-- Real cosine `HasSum` expansion
$(B - \cos u)^{-1} = \frac{1}{\sqrt{B^2 - 1}} +
  \sum_{m \ge 1} \frac{2 r(B)^m \cos(m u)}{\sqrt{B^2 - 1}}$
over $\mathbb{N}$ for $B > 1$. -/
theorem hasSum_trigResolvent_nat_cos {B : ℝ} (hB : 1 < B) (u : ℝ) :
    HasSum (fun m : ℕ ↦ if m = 0 then (Real.sqrt (B ^ 2 - 1))⁻¹
      else 2 * trigResolventRatio B ^ m * Real.cos (m * u) / Real.sqrt (B ^ 2 - 1))
      ((B - Real.cos u)⁻¹) := by
  let f : ℤ → ℂ := fun n ↦
    ((trigResolventRatio B ^ n.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * n * u)
  have hf_pair : HasSum (fun m : ℕ ↦ f m + f (-m) - if m = 0 then f 0 else 0)
      (((B - Real.cos u)⁻¹ : ℝ) : ℂ) := by
    have h := (hasSum_trigResolvent_int hB u).nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (f 0))
    rwa [add_sub_cancel_right] at h
  have hre := Complex.reCLM.hasSum hf_pair
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp [f]
  · simp only [hm, ite_false, sub_zero, f, Int.natAbs_neg, Int.natAbs_natCast,
      Int.cast_neg, Int.cast_natCast]
    have hexp_pos : (Complex.exp (Complex.I * (m : ℂ) * u)).re = Real.cos (m * u) := by
      rw [show Complex.I * (m : ℂ) * (u : ℂ) = ((m * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_ofReal_mul_I_re (m * u)
    have hexp_neg : (Complex.exp (Complex.I * -(m : ℂ) * u)).re = Real.cos (m * u) := by
      rw [show Complex.I * -(m : ℂ) * (u : ℂ) = ((-(m * u) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hexp_pos, hexp_neg]; ring

private lemma fourier_coe_zero_sub_eq_exp {L : ℝ} (h0L : 0 < L) (m : ℤ) (x : ℝ) :
    AddCircle.fourier m (x : AddCircle (L - 0)) =
      Complex.exp (Complex.I * m * (2 * Real.pi * x / L)) := by
  rw [AddCircle.fourier_coe_apply, sub_zero]; congr 1
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0L.ne'
  field_simp [hL]

private lemma fourierCoeffOn_finset_sum {L : ℝ} (h0L : 0 < L) (c : ℤ → ℂ) (s : Finset ℤ)
    (n : ℤ) :
    AddCircle.fourierCoeffOn h0L
      (fun x : ℝ ↦ ∑ m ∈ s, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L))) n =
      if n ∈ s then c n else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddCircle.fourierCoeffOn_eq_integral]
  | @insert k t hkt ih =>
    have hcont_k : IntervalIntegrable
        (fun x : ℝ ↦ c k * AddCircle.fourier k (x : AddCircle (L - 0))) volume 0 L :=
      (continuous_const.mul
        ((AddCircle.fourier k).continuous.comp (AddCircle.continuous_mk' (L -
          0)))).intervalIntegrable 0 L
    have hcont_t : IntervalIntegrable
        (fun x : ℝ ↦ ∑ m ∈ t, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L)))
        volume 0 L :=
      (by fun_prop : Continuous (fun x : ℝ ↦ ∑ m ∈ t, c m *
        Complex.exp (Complex.I * m * (2 * Real.pi * x / L)))).intervalIntegrable 0 L
    rw [show (fun x : ℝ ↦ ∑ m ∈ insert k t, c m * Complex.exp (Complex.I * m *
        (2 * Real.pi * x / L))) = fun x : ℝ ↦ c k * AddCircle.fourier k (x : AddCircle (L - 0)) +
          ∑ m ∈ t, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L)) by
      ext x; rw [Finset.sum_insert hkt, fourier_coe_zero_sub_eq_exp h0L],
      TauCeti.fourierCoeffOn_add h0L hcont_k hcont_t, AddCircle.fourierCoeffOn_const_mul,
      TauCeti.fourierCoeffOn_fourier, ih]
    simp only [Finset.mem_insert, Pi.single_apply]
    by_cases hnk : n = k
    · subst hnk; simp [hkt]
    · simp [hnk]

private theorem fourierCoeffOn_of_hasSum_fourier {L : ℝ} (h0L : 0 < L) {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hf_cont : Continuous f) (hc : Summable (fun m : ℤ ↦ ‖c m‖))
    (hf_sum : ∀ x : ℝ,
      HasSum (fun m : ℤ ↦ c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L))) (f x))
    (n : ℤ) : AddCircle.fourierCoeffOn h0L f n = c n := by
  have hunif : TendstoUniformly (fun s : Finset ℤ ↦ fun x : ℝ ↦
      ∑ m ∈ s, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L))) f atTop := by
    rw [← (funext fun x ↦ (hf_sum x).tsum_eq :
      (fun x : ℝ ↦ ∑' m : ℤ, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L))) = f)]
    refine tendstoUniformly_tsum hc fun m x ↦ ?_
    rw [norm_mul, show Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ) * x / L) =
      ((m * (2 * Real.pi * x / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  suffices hnorm_zero : ‖AddCircle.fourierCoeffOn h0L f n - c n‖ ≤ 0 by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hev1 : ∀ᶠ s : Finset ℤ in atTop,
      ∀ x : ℝ,
        ‖f x - ∑ m ∈ s, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L))‖ < ε := by
    simpa [dist_eq_norm] using Metric.tendstoUniformly_iff.mp hunif ε hε
  obtain ⟨s, hbound, hns⟩ := (hev1.and (Filter.eventually_atTop.mpr
    ⟨{n}, fun s hs ↦ hs (Finset.mem_singleton_self n)⟩)).exists
  have hpart_int : IntervalIntegrable
      (fun x : ℝ ↦ ∑ m ∈ s, c m * Complex.exp (Complex.I * m * (2 * Real.pi * x / L)))
      volume 0 L :=
    (by fun_prop : Continuous (fun x : ℝ ↦ ∑ m ∈ s, c m *
      Complex.exp (Complex.I * m * (2 * Real.pi * x / L)))).intervalIntegrable 0 L
  rw [show c n = AddCircle.fourierCoeffOn h0L (fun x : ℝ ↦ ∑ m ∈ s, c m *
      Complex.exp (Complex.I * m * (2 * Real.pi * x / L))) n by
        rw [fourierCoeffOn_finset_sum h0L c s n]; simp [hns],
    ← TauCeti.fourierCoeffOn_sub h0L (hf_cont.intervalIntegrable 0 L) hpart_int n]
  exact TauCeti.norm_fourierCoeffOn_le h0L (fun x _ ↦ (hbound x).le) n

/-- Interval Fourier coefficients on $[0, L]$ of the shifted trigonometric resolvent
$x \mapsto (B - \cos(2\pi x / L - \theta_0))^{-1}$ for $L > 0$ and $B > 1$. -/
theorem fourierCoeffOn_trigResolvent {L : ℝ} (h0L : 0 < L) {B : ℝ} (hB : 1 < B)
    (θ₀ : ℝ) (n : ℤ) :
    AddCircle.fourierCoeffOn h0L
        (fun x : ℝ ↦ (((B - Real.cos (2 * Real.pi * x / L - θ₀))⁻¹ : ℝ) : ℂ)) n =
      ((trigResolventRatio B ^ n.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * n * θ₀) := by
  let c : ℤ → ℂ := fun m ↦
    ((trigResolventRatio B ^ m.natAbs / Real.sqrt (B ^ 2 - 1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * m * θ₀)
  have hf_cont : Continuous
      (fun x : ℝ ↦ (((B - Real.cos (2 * Real.pi * x / L - θ₀))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀
      (continuous_const.sub (Real.continuous_cos.comp
        (((continuous_const.mul continuous_id).div_const L).sub continuous_const)))
      fun x ↦ by linarith [Real.cos_le_one (2 * Real.pi * x / L - θ₀)])
  refine fourierCoeffOn_of_hasSum_fourier h0L (c := c) hf_cont
    (by simpa [c, neg_mul, mul_neg] using summable_trigResolvent_int hB (-θ₀)) (fun x ↦ ?_) n
  refine (hasSum_trigResolvent_int hB (2 * Real.pi * x / L - θ₀)).congr_fun fun m ↦ ?_
  simp only [c, mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-! ### Exact spatial Fourier series of the Akhmediev breather -/

/-- Normalized complex numerator parameter $A(\phi, T; t)$ for the Akhmediev Fourier series. -/
def akhmedievFourierA (φ T t : ℝ) : ℂ :=
  ((Real.cos (2 * φ) * Real.cosh (akhmedievGrowth φ * (t - T)) : ℝ) +
    Complex.I * (Real.sin (2 * φ) * Real.sinh (akhmedievGrowth φ * (t - T)) : ℝ)) /
    (Real.sin φ : ℂ)

lemma akhmedievFourierA_def (φ T t : ℝ) :
    akhmedievFourierA φ T t =
      ((Real.cos (2 * φ) * Real.cosh (akhmedievGrowth φ * (t - T)) : ℝ) +
        Complex.I * (Real.sin (2 * φ) * Real.sinh (akhmedievGrowth φ * (t - T)) : ℝ)) /
        (Real.sin φ : ℂ) := by rfl

/-- Normalized denominator parameter $B(\phi, T; t) = \cosh(\sigma(\phi)(t - T)) / \sin\phi$. -/
def akhmedievFourierB (φ T t : ℝ) : ℝ :=
  Real.cosh (akhmedievGrowth φ * (t - T)) / Real.sin φ

lemma akhmedievFourierB_def (φ T t : ℝ) :
    akhmedievFourierB φ T t = Real.cosh (akhmedievGrowth φ * (t - T)) / Real.sin φ := by rfl

@[simp, grind =] lemma akhmedievFourierB_at_peak (φ T : ℝ) :
    akhmedievFourierB φ T T = (Real.sin φ)⁻¹ := by simp [akhmedievFourierB_def]

/-- Exact $n$-th spatial Fourier coefficient $C_n(\phi, X, T; t)$ of the Akhmediev breather on
$[0, \pi / \cos\phi]$. -/
def akhmedievFourierCoeff (φ X T t : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then
    Complex.exp (2 * Complex.I * t) *
      (-1 + (akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
        (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ))
  else
    Complex.exp (2 * Complex.I * t - Complex.I * n * (akhmedievWavenumber φ * X)) *
      ((akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
        (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)) *
      (trigResolventRatio (akhmedievFourierB φ T t) ^ n.natAbs : ℂ)

lemma akhmedievFourierCoeff_def (φ X T t : ℝ) (n : ℤ) :
    akhmedievFourierCoeff φ X T t n =
      if n = 0 then Complex.exp (2 * Complex.I * t) *
        (-1 + (akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
          (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ))
      else Complex.exp (2 * Complex.I * t - Complex.I * n * (akhmedievWavenumber φ * X)) *
        ((akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
          (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)) *
        (trigResolventRatio (akhmedievFourierB φ T t) ^ n.natAbs : ℂ) := by rfl

@[simp, grind =] lemma akhmedievFourierCoeff_zero (φ X T t : ℝ) :
    akhmedievFourierCoeff φ X T t 0 = Complex.exp (2 * Complex.I * t) *
      (-1 + (akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
        (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)) := by
  simp [akhmedievFourierCoeff_def]

/-- Nonzero-mode formula for `PDE.akhmedievFourierCoeff` when $n \neq 0$. -/
theorem akhmedievFourierCoeff_of_ne_zero (φ X T t : ℝ) {n : ℤ} (hn : n ≠ 0) :
    akhmedievFourierCoeff φ X T t n =
      Complex.exp (2 * Complex.I * t - Complex.I * n * (akhmedievWavenumber φ * X)) *
        ((akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
          (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)) *
        (trigResolventRatio (akhmedievFourierB φ T t) ^ n.natAbs : ℂ) := by
  simp [akhmedievFourierCoeff_def, hn]

/-- Strict supercriticality $1 < B(\phi, T; t)$ for $0 < \phi < \pi / 2$ and all
$T, t \in \mathbb{R}$. -/
theorem one_lt_akhmedievFourierB {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (T t : ℝ) :
    1 < akhmedievFourierB φ T t := by
  rw [akhmedievFourierB_def]
  exact (one_lt_div (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith))).mpr
    ((sin_lt_one_of_mem_Ioo hφ₀ hφ₁).trans_le (Real.one_le_cosh _))

/-- Decomposition of `PDE.akhmedievBreather` into the Stokes carrier plus a trigonometric
resolvent at period $L = \pi / \cos\phi$ for $0 < \phi < \pi / 2$. -/
theorem akhmedievBreather_eq_trigResolvent {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T t x : ℝ) :
    akhmedievBreather φ X T t x = Complex.exp (2 * Complex.I * t) *
      (-1 + (akhmedievFourierA φ T t + akhmedievFourierB φ T t) *
        (((akhmedievFourierB φ T t - Real.cos (2 * Real.pi * x / (Real.pi / Real.cos φ) -
          akhmedievWavenumber φ * X))⁻¹ : ℝ) : ℂ)) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have harg : 2 * Real.pi * x / (Real.pi / Real.cos φ) - akhmedievWavenumber φ * X =
      akhmedievWavenumber φ * (x - X) := by
    rw [akhmedievWavenumber_def]; field_simp [Real.pi_ne_zero, hcos_pos.ne']
  have hsin_c : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hd_c : (akhmedievDenom φ X T t x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (akhmedievDenom_ne_zero (sin_lt_one_of_mem_Ioo hφ₀ hφ₁).ne X T t x)
  rw [harg, akhmedievBreather_eq, Complex.ofReal_inv, show ((akhmedievFourierB φ T t -
      Real.cos (akhmedievWavenumber φ * (x - X)) : ℝ) : ℂ) =
      (akhmedievDenom φ X T t x : ℂ) / (Real.sin φ : ℂ) by
    rw [akhmedievDenom_def, akhmedievFourierB_def]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hsin_c],
    akhmedievFourierA_def, akhmedievFourierB_def, Complex.ofReal_div]
  congr 1; field_simp [hsin_c, hd_c]
  simp only [akhmedievDenom_def, Complex.ofReal_sub, Complex.ofReal_mul]; ring

private lemma summable_norm_akhmedievFourierCoeff {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T t : ℝ) : Summable (fun n : ℤ ↦ ‖akhmedievFourierCoeff φ X T t n‖) := by
  have hB : 1 < akhmedievFourierB φ T t := one_lt_akhmedievFourierB hφ₀ hφ₁ T t
  have hr₀ : 0 ≤ trigResolventRatio (akhmedievFourierB φ T t) := (trigResolventRatio_pos hB).le
  let K : ℝ := ‖(akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
    (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)‖
  refine Summable.of_norm_bounded_eventually
    ((summable_pow_natAbs_of_lt_one hr₀ (trigResolventRatio_lt_one hB)).mul_left K) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), akhmedievFourierCoeff_of_ne_zero φ X T t hn,
    norm_mul, norm_mul,
    show 2 * Complex.I * (t : ℂ) - Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X) =
      ((2 * t - n * (akhmedievWavenumber φ * X) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hr₀ _)]

/-- Pointwise spatial Fourier `HasSum` expansion of the Akhmediev breather over $\mathbb{Z}$ for
$0 < \phi < \pi / 2$. -/
theorem hasSum_akhmedievBreather_fourier {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T t x : ℝ) :
    HasSum (fun n : ℤ ↦ akhmedievFourierCoeff φ X T t n *
      Complex.exp (Complex.I * n * (2 * Real.pi * x / (Real.pi / Real.cos φ))))
      (akhmedievBreather φ X T t x) := by
  have hB : 1 < akhmedievFourierB φ T t := one_lt_akhmedievFourierB hφ₀ hφ₁ T t
  let L := Real.pi / Real.cos φ
  let B := akhmedievFourierB φ T t
  let A := akhmedievFourierA φ T t
  let θ₀ := akhmedievWavenumber φ * X
  have hres := (hasSum_trigResolvent_int hB (2 * Real.pi * x / L - θ₀)).mul_left
    (Complex.exp (2 * Complex.I * t) * (A + B))
  have hconst := hasSum_ite_eq (0 : ℤ) (-Complex.exp (2 * Complex.I * t))
  rw [akhmedievBreather_eq_trigResolvent hφ₀ hφ₁ X T t x]
  change HasSum _ (Complex.exp (2 * Complex.I * t) *
    (-1 + (A + B) * (((B - Real.cos (2 * Real.pi * x / L - θ₀))⁻¹ : ℝ) : ℂ)))
  rw [show Complex.exp (2 * Complex.I * t) *
      (-1 + (A + B) * (((B - Real.cos (2 * Real.pi * x / L - θ₀))⁻¹ : ℝ) : ℂ)) =
      -Complex.exp (2 * Complex.I * t) + Complex.exp (2 * Complex.I * t) * (A + B) *
        (((B - Real.cos (2 * Real.pi * x / L - θ₀))⁻¹ : ℝ) : ℂ) by ring]
  refine (hconst.add hres).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [ite_true, akhmedievFourierCoeff_zero, Int.cast_zero, Int.natAbs_zero, pow_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one, one_div, Complex.ofReal_inv]
    dsimp only [A, B]; ring
  · simp only [hn, ite_false, zero_add, akhmedievFourierCoeff_of_ne_zero φ X T t hn,
      Complex.ofReal_div, Complex.ofReal_pow]
    have hexp_eq : Complex.exp (2 * Complex.I * t) *
        Complex.exp (Complex.I * (n : ℂ) * (2 * Real.pi * x / L - θ₀ : ℝ)) =
        Complex.exp
            (2 * Complex.I * t - Complex.I * (n : ℂ) * ((akhmedievWavenumber φ : ℂ) * X)) *
          Complex.exp (Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ) * x /
            ((Real.pi : ℂ) / Real.cos φ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [L, θ₀]; push_cast; ring
    dsimp only [A, B] at hexp_eq ⊢
    linear_combination ((akhmedievFourierA φ T t + akhmedievFourierB φ T t) /
      (Real.sqrt (akhmedievFourierB φ T t ^ 2 - 1) : ℂ)) *
      (trigResolventRatio (akhmedievFourierB φ T t) : ℂ) ^ n.natAbs * hexp_eq.symm

/-- Uniform spatial convergence on $\mathbb{R}$ of the Fourier partial sums of the Akhmediev
breather for $0 < \phi < \pi / 2$. -/
theorem tendstoUniformly_akhmedievBreather_fourier {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T t : ℝ) :
    TendstoUniformly (fun s : Finset ℤ ↦ fun x : ℝ ↦ ∑ n ∈ s, akhmedievFourierCoeff φ X T t n *
      Complex.exp (Complex.I * n * (2 * Real.pi * x / (Real.pi / Real.cos φ))))
      (akhmedievBreather φ X T t) atTop := by
  rw [← (funext fun x ↦ (hasSum_akhmedievBreather_fourier hφ₀ hφ₁ X T t x).tsum_eq :
    (fun x : ℝ ↦ ∑' n : ℤ, akhmedievFourierCoeff φ X T t n *
      Complex.exp (Complex.I * n * (2 * Real.pi * x / (Real.pi / Real.cos φ)))) =
      akhmedievBreather φ X T t)]
  refine tendstoUniformly_tsum (summable_norm_akhmedievFourierCoeff hφ₀ hφ₁ X T t) fun n x ↦ ?_
  rw [norm_mul, show Complex.I * (n : ℂ) * (2 * (Real.pi : ℂ) * x / (Real.pi / Real.cos φ)) =
    ((n * (2 * Real.pi * x / (Real.pi / Real.cos φ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact interval Fourier coefficients of the Akhmediev breather on one fundamental spatial period
$[0, \pi / \cos\phi]$ for $0 < \phi < \pi / 2$. -/
theorem fourierCoeffOn_akhmedievBreather {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (X T t : ℝ) (n : ℤ) :
    AddCircle.fourierCoeffOn (akhmedievPeriod_pos hφ₀ hφ₁) (akhmedievBreather φ X T t) n =
      akhmedievFourierCoeff φ X T t n :=
  fourierCoeffOn_of_hasSum_fourier (akhmedievPeriod_pos hφ₀ hφ₁)
    (contDiff_akhmedievBreather_space (sin_lt_one_of_mem_Ioo hφ₀ hφ₁).ne X T t).continuous
    (summable_norm_akhmedievFourierCoeff hφ₀ hφ₁ X T t)
    (fun x ↦ by simpa only [Complex.ofReal_div] using
      hasSum_akhmedievBreather_fourier hφ₀ hφ₁ X T t x) n

end PDE
