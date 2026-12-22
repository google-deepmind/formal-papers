module

public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic

import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hardy's 1914 Theorem and the Ascending Enumeration of Critical-Line Zeros of $\zeta(s)$

This module proves Hardy's 1914 theorem that the Riemann zeta function $\zeta(s)$ has infinitely
many zeros on the critical line $\mathrm{Re}(s) = 1/2$, establishes local finiteness and
closedness of the positive critical-line zero set, and constructs its canonical strictly
increasing enumeration:

1. **Fourier inversion and strip analytic continuation**:
   On the open horizontal strip $|\mathrm{Im}(z)| < \pi / 4$, the holomorphic function
   $g(z) = e^{z/2} + e^{-z/2} - e^{z/2}\theta(i e^{2z})$ agrees on $\mathbb{R}$ with
   $e^{-|u|/2} - 2 e^{|u|/2}\psi(e^{2|u|})$, whose Fourier transform is
   $-\Lambda(\frac{1}{2} + i t) = \frac{2\Xi(t)}{t^2 + 1/4}$. By Fourier inversion and the
   identity theorem, $\frac{1}{\pi}\int_{-\infty}^\infty \frac{\Xi(t)}{t^2 + 1/4} e^{-i t z}\,dt
   = g(z)$ throughout $|\mathrm{Im}(z)| < \pi / 4$, with termwise differentiation to all orders.
2. **Modular parity cancellation and boundary vanishing**:
   For every $u \in \mathbb{H}$, splitting the theta series by parity and applying Jacobi's
   modular transformation yields
   $\theta(u - 1) = (-i u)^{-1/2}\bigl(\theta(-1/(4u)) - \theta(-1/u)\bigr)$. Applying Cauchy's
   derivative estimate on discs centered at $i(\pi/4 - \varepsilon)$ shows that every derivative of
   $z \mapsto e^{z/2}\theta(i e^{2z})$ vanishes as $\alpha \to (\pi / 4)^-$.
3. **Hardy's 1914 theorem**:
   Assuming for contradiction that $\Xi(t)$ has constant sign for $t > T$, the even moments
   $\frac{1}{\pi}\int_{-\infty}^\infty t^{2k}\frac{\Xi(t)}{t^2 + 1/4} e^{\alpha t}\,dt$ grow
   unboundedly in $k$ uniformly in $\alpha \in (0, \pi / 4)$, whereas the analytic-continuation
   formula forces their $\alpha \to (\pi / 4)^-$ limit to have modulus at most $2$.
4. **Discreteness, closedness, and canonical ascending enumeration**:
   Isolatedness of zeros of the entire function $\Xi$ (with $\Xi(0) = \xi(\frac{1}{2}) \ne 0$)
   gives finiteness on $(0, R]$ and closedness of $\{t > 0 \mid \zeta(\frac{1}{2} + it) = 0\}$,
   allowing well-founded `sInf` recursion to define the complete strictly increasing enumeration
   `riemannZetaCriticalLineOrdinate : ℕ → ℝ` and `riemannZetaCriticalLineZero : ℕ → ℂ`.

## Main declarations

- `exists_gt_riemannBigXi_zero`, `exists_gt_riemannZeta_criticalLine_zero`,
  `infinite_hardyZ_pos_zeros`, `infinite_riemannZeta_criticalLine_zeros`
- `finite_riemannZeta_criticalLine_zeros_le`, `isClosed_riemannZeta_criticalLine_zeros`
- `riemannZetaCriticalLineOrdinate`, `riemannZetaCriticalLineOrdinate_zero`,
  `riemannZetaCriticalLineOrdinate_succ`, `riemannZetaCriticalLineZero`,
  `riemannZetaCriticalLineZero_def`, `riemannZetaCriticalLineZero_re`,
  `riemannZetaCriticalLineZero_im`, `riemannZetaCriticalLineOrdinate_pos`,
  `strictMono_riemannZetaCriticalLineOrdinate`, `tendsto_riemannZetaCriticalLineOrdinate_atTop`,
  `riemannZeta_criticalLineZero_eq_zero`, `riemannXi_criticalLineZero_eq_zero`,
  `riemannBigXi_criticalLineOrdinate_eq_zero`, `hardyZ_criticalLineOrdinate_eq_zero`,
  `mem_range_riemannZetaCriticalLineOrdinate_iff`
-/

@[expose] public section

open Complex Real Filter MeasureTheory Set Topology
open scoped FourierTransform UpperHalfPlane

/-! ### 1. Fourier Inversion and Analytic Continuation on $|\mathrm{Im}(z)| < \pi / 4$ -/

section HardyStripContinuation

private def hardyStrip : Set ℂ := {z : ℂ | |z.im| < Real.pi / 4}

private noncomputable def hardyThetaKernel (z : ℂ) : ℂ :=
  Complex.exp (z / 2) * jacobiTheta (I * Complex.exp (2 * z))

private noncomputable def hardyG (z : ℂ) : ℂ :=
  Complex.exp (z / 2) + Complex.exp (-z / 2) - hardyThetaKernel z

private noncomputable def hardyXiMoment (m : ℕ) (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
    (-I * (t : ℂ)) ^ m *
      (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (-I * (t : ℂ) * z)

private lemma isOpen_hardyStrip : IsOpen hardyStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma convex_hardyStrip : Convex ℝ hardyStrip := by
  intro z hz w hw a b ha hb hab
  change |z.im| < Real.pi / 4 at hz
  change |w.im| < Real.pi / 4 at hw
  change |((a • z + b • w : ℂ)).im| < Real.pi / 4
  have him : (a • z + b • w).im = a * z.im + b * w.im := by simp [Complex.real_smul]
  rw [him]
  have hle : |a * z.im + b * w.im| ≤ a * |z.im| + b * |w.im| := by
    calc |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
      _ = a * |z.im| + b * |w.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hlt : a * |z.im| + b * |w.im| < (a + b) * (Real.pi / 4) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · nlinarith
      · nlinarith
  rw [hab, one_mul] at hlt
  exact hle.trans_lt hlt

private lemma im_I_mul_exp_two_mul_pos {z : ℂ} (hz : z ∈ hardyStrip) :
    0 < (I * Complex.exp (2 * z)).im := by
  change |z.im| < Real.pi / 4 at hz
  have him : (I * Complex.exp (2 * z)).im = Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
    rw [Complex.I_mul_im, Complex.exp_re]; simp
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]

private lemma differentiableOn_hardyThetaKernel :
    DifferentiableOn ℂ hardyThetaKernel hardyStrip := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (w / 2)) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ I * Complex.exp (2 * w)) z := by fun_prop
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta (I * Complex.exp (2 * w))) z :=
    DifferentiableAt.comp (g := jacobiTheta) z
      (differentiableAt_jacobiTheta (im_I_mul_exp_two_mul_pos hz)) h2
  exact (h1.mul h3).differentiableWithinAt

private lemma differentiableOn_hardyG : DifferentiableOn ℂ hardyG hardyStrip :=
  ((Differentiable.differentiableOn (by fun_prop)).add
    (Differentiable.differentiableOn (by fun_prop))).sub differentiableOn_hardyThetaKernel

private lemma analyticOnNhd_hardyG : AnalyticOnNhd ℂ hardyG hardyStrip :=
  differentiableOn_hardyG.analyticOnNhd isOpen_hardyStrip

private lemma hardyG_ofReal_eq (u : ℝ) :
    hardyG (u : ℂ) =
      ((Real.exp (-u / 2) - 2 * Real.exp (u / 2) * Real.riemannPsi (Real.exp (2 * u)) : ℝ) :
        ℂ) := by
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
  have htheta : jacobiTheta (I * Complex.exp (2 * (u : ℂ))) =
      ((1 + 2 * Real.riemannPsi (Real.exp (2 * u)) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Real.ofReal_jacobiTheta₃ hexp_pos, Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hexp_pos]
  rw [hardyG, hardyThetaKernel, htheta]
  have h1 : Complex.exp ((u : ℂ) / 2) = (Real.exp (u / 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(u : ℂ) / 2) = (Real.exp (-u / 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h1, h2]; push_cast; ring

private lemma hardyG_neg_ofReal (u : ℝ) : hardyG ((-u : ℝ) : ℂ) = hardyG (u : ℂ) := by
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hinv_eq : Real.exp (2 * (-u)) = 1 / Real.exp (2 * u) := by
    rw [mul_neg, Real.exp_neg, one_div]
  have hsqrt : Real.sqrt (Real.exp (2 * u)) = Real.exp u := by
    rw [show (2 * u : ℝ) = u + u by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos u).le]
  have htheta_neg : jacobiTheta (I * Complex.exp (2 * ((-u : ℝ) : ℂ))) =
      (Real.exp u : ℂ) * jacobiTheta (I * Complex.exp (2 * (u : ℂ))) := by
    rw [show (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * ((-u : ℝ) : ℂ) = ((2 * (-u) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Real.ofReal_jacobiTheta₃ (Real.exp_pos _),
      ← Real.ofReal_jacobiTheta₃ hexp_pos, hinv_eq, Real.jacobiTheta₃_inv hexp_pos, hsqrt,
      Complex.ofReal_mul]
  rw [hardyG, hardyG, hardyThetaKernel, hardyThetaKernel, htheta_neg]
  have hmul : Complex.exp (((-u : ℝ) : ℂ) / 2) * (Real.exp u : ℂ) = Complex.exp ((u : ℂ) / 2) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← mul_assoc, hmul,
    show Complex.exp (((-u : ℝ) : ℂ) / 2) = Complex.exp (-(u : ℂ) / 2) by congr 1; push_cast; ring,
    show Complex.exp (-((-u : ℝ) : ℂ) / 2) = Complex.exp ((u : ℂ) / 2) by congr 1; push_cast; ring]
  ring

private lemma hardyG_ofReal (u : ℝ) :
    hardyG (u : ℂ) =
      ((Real.exp (-|u| / 2) - 2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|)) : ℝ) :
        ℂ) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, hardyG_ofReal_eq u]
  · rw [abs_of_nonpos hu, ← hardyG_neg_ofReal u, hardyG_ofReal_eq (-u)]

private lemma continuous_hardyG_ofReal : Continuous (fun u : ℝ ↦ hardyG (u : ℂ)) :=
  differentiableOn_hardyG.continuousOn.comp_continuous Complex.continuous_ofReal fun u ↦ by
    change |((u : ℂ)).im| < Real.pi / 4
    simpa using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * |u|)) := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) (0 : ℝ)
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |u|)) (Ioi 0) :=
    hpos.congr_fun (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |u|)) (Iic 0) := by
    open scoped Pointwise in
    have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |-u|)) (Iio 0) := by
      have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
      simpa only [hpre] using hIoi.comp_neg
    exact (hneg.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun u _ ↦ by simp) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_pow_abs_mul_exp_neg_abs (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-c * |t|)) := by
  set η : ℝ := c / 2
  have hη : 0 < η := half_pos hc
  refine ((integrable_exp_neg_mul_abs hη).const_mul ((m.factorial : ℝ) * η⁻¹ ^ m)).mono'
    (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow := Real.pow_div_factorial_le_exp (η * |t|) (mul_nonneg hη.le (abs_nonneg t)) m
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul : |t| ^ m ≤ (m.factorial : ℝ) * η⁻¹ ^ m * Real.exp (η * |t|) := by
    have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (m.factorial : ℝ) * η⁻¹ ^ m)
    have h2 : (m.factorial : ℝ) * η⁻¹ ^ m * ((η * |t|) ^ m / (m.factorial : ℝ)) = |t| ^ m := by
      rw [mul_pow]
      have hcanc : η⁻¹ ^ m * η ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
      field_simp [hfac]
      linear_combination |t| ^ m * hcanc
    linarith
  calc |t| ^ m * Real.exp (-c * |t|)
      ≤ ((m.factorial : ℝ) * η⁻¹ ^ m * Real.exp (η * |t|)) * Real.exp (-c * |t|) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * η⁻¹ ^ m * Real.exp (-η * |t|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [η]; ring

private lemma integrable_hardyG_ofReal : Integrable (fun u : ℝ ↦ hardyG (u : ℂ)) := by
  obtain ⟨C, hC, hpsi⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
  refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 + 2 * C)).mono'
    continuous_hardyG_ofReal.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [hardyG_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hpsi_u := hpsi (Real.exp (2 * |u|)) (Real.one_le_exp (by positivity))
  have hexp_ge : 2 * |u| ≤ Real.exp (2 * |u|) := by linarith [Real.add_one_le_exp (2 * |u|)]
  have hterm2 : 2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|)) ≤
      2 * C * Real.exp (-(1 / 2 : ℝ) * |u|) := by
    calc 2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|))
        ≤ 2 * Real.exp (|u| / 2) * (C * Real.exp (-Real.pi * Real.exp (2 * |u|))) := by gcongr
      _ = 2 * C * (Real.exp (|u| / 2) * Real.exp (-Real.pi * Real.exp (2 * |u|))) := by ring
      _ = 2 * C * Real.exp (|u| / 2 + -Real.pi * Real.exp (2 * |u|)) := by rw [← Real.exp_add]
      _ ≤ 2 * C * Real.exp (-(1 / 2 : ℝ) * |u|) := by
          gcongr; nlinarith [Real.pi_gt_three, abs_nonneg u]
  have hnn2 : 0 ≤ 2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|)) :=
    mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) (Real.riemannPsi_nonneg _)
  calc |Real.exp (-|u| / 2) - 2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|))|
      ≤ |Real.exp (-|u| / 2)| + |2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|))| :=
        abs_sub _ _
    _ = Real.exp (-(1 / 2 : ℝ) * |u|) +
          2 * Real.exp (|u| / 2) * Real.riemannPsi (Real.exp (2 * |u|)) := by
        rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn2, show -|u| / 2 = -(1 / 2) * |u| by ring]
    _ ≤ Real.exp (-(1 / 2 : ℝ) * |u|) + 2 * C * Real.exp (-(1 / 2 : ℝ) * |u|) := by gcongr
    _ = (1 + 2 * C) * Real.exp (-(1 / 2 : ℝ) * |u|) := by ring

private lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-a * (u : ℂ)) = 1 / a := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(1 / a) * Complex.exp (-a * (x : ℂ)))
        (Complex.exp (-a * (u : ℂ))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * (x : ℂ)) (-a) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-a)
    convert h1.cexp.const_mul (-(1 / a)) using 1; field_simp [ha0]
  have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-a.re * u)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)
  have hint : IntegrableOn (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ))) (Ioi 0) :=
    hbase.mono' (by fun_prop) (Eventually.of_forall fun u ↦ by rw [Complex.norm_exp]; simp)
  have htend : Tendsto (fun x : ℝ ↦ -(1 / a) * Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (fun x : ℝ ↦ ‖Complex.exp (-a * (x : ℂ))‖) = fun x : ℝ ↦ Real.exp (-a.re * x) := by
        ext x; rw [Complex.norm_exp]; simp
      rw [hre]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)
    simpa using h0.const_mul (-(1 / a))
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous fun x : ℝ ↦
    -(1 / a) * Complex.exp (-a * (x : ℂ))).continuousWithinAt hderiv hint htend

private lemma integral_Ioi_hardyPsi_cos (t : ℝ) :
    ∫ u in Ioi (0 : ℝ),
        2 * (Real.exp (u / 2) : ℂ) *
          (Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ))) *
          (Real.riemannPsi (Real.exp (2 * u)) : ℂ) =
      completedRiemannZeta₀ (1 / 2 + (t : ℂ) * I) := by
  rw [Real.completedRiemannZeta₀_eq_integral_Ioi_one]
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have himg : (fun u : ℝ ↦ Real.exp (2 * u)) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr (by linarith)
    · intro hx; refine ⟨Real.log x / 2, div_pos (Real.log_pos hx) two_pos, ?_⟩
      rw [show 2 * (Real.log x / 2) = Real.log x by ring, Real.exp_log (zero_lt_one.trans hx)]
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (2 * u)) (Ioi (0 : ℝ)) := fun u₁ _ u₂ _ h ↦ by
    have := Real.exp_injective h; linarith
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * u)) (Ioi 0) u :=
    fun u _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 : ℝ)).exp.hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun x : ℝ ↦ ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) * (Real.riemannPsi x : ℂ))
  rw [himg] at hchg; rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * u)), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hpow : ∀ w : ℂ, ((Real.exp (2 * u) : ℝ) : ℂ) ^ (w - 1) * (Real.exp (2 * u) : ℂ) =
      Complex.exp (2 * (u : ℂ) * w) := fun w ↦ by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : ((Real.exp (2 * u) : ℝ) : ℂ) ^ (s / 2 - 1) * (Real.exp (2 * u) : ℂ) =
      (Real.exp (u / 2) : ℂ) * Complex.exp (I * (t : ℂ) * (u : ℂ)) := by
    rw [hpow (s / 2), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [s]; push_cast; ring
  have h2 : ((Real.exp (2 * u) : ℝ) : ℂ) ^ ((1 - s) / 2 - 1) * (Real.exp (2 * u) : ℂ) =
      (Real.exp (u / 2) : ℂ) * Complex.exp (-I * (t : ℂ) * (u : ℂ)) := by
    rw [hpow ((1 - s) / 2), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [s]; push_cast; ring
  linear_combination -(2 * (Real.riemannPsi (Real.exp (2 * u)) : ℂ)) * h1 -
    (2 * (Real.riemannPsi (Real.exp (2 * u)) : ℂ)) * h2

private lemma integral_hardyG_mul_cexp (t : ℝ) :
    ∫ u : ℝ, Complex.exp (-I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ) =
      2 * riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4) := by
  have hint_cexp : ∀ c : ℝ,
      Integrable (fun u : ℝ ↦ Complex.exp (I * (c : ℂ) * (u : ℂ)) * hardyG (u : ℂ)) :=
    fun c ↦ integrable_hardyG_ofReal.norm.mono'
      (((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (I * (c : ℂ) * (u : ℂ))).mul
        continuous_hardyG_ofReal).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by rw [norm_mul, Complex.norm_exp]; simp)
  have hint_full :
      Integrable (fun u : ℝ ↦ Complex.exp (-I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ)) := by
    refine (hint_cexp (-t)).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_full, compl_Ioi]
  have hneg_int :
      ∫ u in Iic (0 : ℝ), Complex.exp (-I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ) := by
    have hcomp := integral_comp_neg_Ioi (f := fun u : ℝ ↦
      Complex.exp (-I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ)) (0 : ℝ)
    simp only [neg_zero] at hcomp; rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hardyG_neg_ofReal]; congr 1; congr 1; push_cast; ring
  rw [hneg_int, ← integral_add hint_full.integrableOn (hint_cexp t).integrableOn]
  have hint_e : ∀ a : ℂ, 0 < a.re → IntegrableOn (fun u : ℝ ↦ Complex.exp (-a * (u : ℂ))) (Ioi 0) :=
    fun a ha ↦ by
      have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-a.re * u)) (Ioi 0) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)
      exact hbase.mono' (by fun_prop) (Eventually.of_forall fun u ↦ by rw [Complex.norm_exp]; simp)
  have hint_e1 := hint_e (1 / 2 + (t : ℂ) * I) (by simp)
  have hint_e2 := hint_e (1 / 2 - (t : ℂ) * I) (by simp)
  have hint_psi : IntegrableOn (fun u : ℝ ↦
      2 * (Real.exp (u / 2) : ℂ) *
        (Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ))) *
        (Real.riemannPsi (Real.exp (2 * u)) : ℂ)) (Ioi 0) := by
    obtain ⟨C, hC, hpsi⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
    have hbase : IntegrableOn (fun u : ℝ ↦ 4 * C * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) (0 : ℝ)).congr_fun
        (fun u _ ↦ by ring_nf) measurableSet_Ioi).const_mul (4 * C)
    have hcont_psi : ContinuousOn (fun u : ℝ ↦ Real.riemannPsi (Real.exp (2 * u))) (Ioi 0) :=
      Real.contDiffOn_riemannPsi.continuousOn.comp (by fun_prop) fun u _ ↦ Real.exp_pos _
    have hcont_pre : Continuous (fun u : ℝ ↦ 2 * (Real.exp (u / 2) : ℂ) *
        (Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ)))) := by
      fun_prop
    refine hbase.mono'
      ((hcont_pre.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp hcont_psi
        (mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) ↦ ?_))
    have hpsi_u := hpsi (Real.exp (2 * u)) (Real.one_le_exp (by linarith))
    have hnorm_sum :
        ‖Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ))‖ ≤ 2 :=
      (norm_add_le _ _).trans (by simp [Complex.norm_exp]; norm_num)
    have hexp_ge : 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.riemannPsi_nonneg _)]
    calc 2 * Real.exp (u / 2) *
          ‖Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ))‖ *
          Real.riemannPsi (Real.exp (2 * u))
        ≤ 2 * Real.exp (u / 2) * 2 * (C * Real.exp (-Real.pi * Real.exp (2 * u))) := by
          gcongr; exact Real.riemannPsi_nonneg _
      _ = 4 * C * (Real.exp (u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by ring
      _ = 4 * C * Real.exp (u / 2 + -Real.pi * Real.exp (2 * u)) := by rw [← Real.exp_add]
      _ ≤ 4 * C * Real.exp (-(1 / 2 : ℝ) * u) := by gcongr; nlinarith [Real.pi_gt_three]
  have hsplit :
      ∫ u in Ioi (0 : ℝ),
          (Complex.exp (-I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ) +
            Complex.exp (I * (t : ℂ) * (u : ℂ)) * hardyG (u : ℂ)) =
        (∫ u in Ioi (0 : ℝ), Complex.exp (-(1 / 2 + (t : ℂ) * I) * (u : ℂ))) +
          (∫ u in Ioi (0 : ℝ), Complex.exp (-(1 / 2 - (t : ℂ) * I) * (u : ℂ))) -
          ∫ u in Ioi (0 : ℝ), 2 * (Real.exp (u / 2) : ℂ) *
            (Complex.exp (-I * (t : ℂ) * (u : ℂ)) + Complex.exp (I * (t : ℂ) * (u : ℂ))) *
            (Real.riemannPsi (Real.exp (2 * u)) : ℂ) := by
    have h12 : IntegrableOn (fun u : ℝ ↦
        Complex.exp (-(1 / 2 + (t : ℂ) * I) * (u : ℂ)) +
          Complex.exp (-(1 / 2 - (t : ℂ) * I) * (u : ℂ))) (Ioi 0) := hint_e1.add hint_e2
    rw [← integral_add hint_e1 hint_e2, ← integral_sub h12 hint_psi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hardyG_ofReal_eq u]
    have h1 : Complex.exp (-I * (t : ℂ) * (u : ℂ)) * (Real.exp (-u / 2) : ℂ) =
        Complex.exp (-(1 / 2 + (t : ℂ) * I) * (u : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (I * (t : ℂ) * (u : ℂ)) * (Real.exp (-u / 2) : ℂ) =
        Complex.exp (-(1 / 2 - (t : ℂ) * I) * (u : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← h1, ← h2, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; ring
  rw [hsplit, integral_Ioi_cexp_neg_mul (by simp), integral_Ioi_cexp_neg_mul (by simp),
    integral_Ioi_hardyPsi_cos]
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hden : (t : ℂ) ^ 2 + 1 / 4 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofNat_re,
      one_re, zero_re] at hre
    nlinarith [mul_self_nonneg t]
  have hprod : s * (s - 1) = -((t : ℂ) ^ 2 + 1 / 4) := by
    simp only [s]; ring_nf; rw [I_sq]; ring
  rw [show (1 / 2 : ℂ) - (t : ℂ) * I = 1 - s by simp only [s]; ring,
    show 1 / s + 1 / (1 - s) - completedRiemannZeta₀ s = -completedRiemannZeta s by
      rw [completedRiemannZeta_eq s]; ring,
    riemannBigXi_def, riemannXi_eq_mul_completedRiemannZeta hs0 hs1,
    mul_assoc (1 / 2 : ℂ) s (s - 1), hprod]
  calc -completedRiemannZeta s
      = (-completedRiemannZeta s * ((t : ℂ) ^ 2 + 1 / 4)) / ((t : ℂ) ^ 2 + 1 / 4) :=
        (mul_div_cancel_right₀ _ hden).symm
    _ = 2 * ((1 / 2 : ℂ) * -((t : ℂ) ^ 2 + 1 / 4) * completedRiemannZeta s) /
          ((t : ℂ) ^ 2 + 1 / 4) := by
        congr 1; ring

private lemma fourier_hardyG_ofReal (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ hardyG (u : ℂ)) ξ =
      2 * riemannBigXi ((2 * Real.pi * ξ : ℝ) : ℂ) / (((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 + 1 / 4) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • hardyG (v : ℂ)) =
      fun v : ℝ ↦ Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (v : ℂ)) * hardyG (v : ℂ) := by
    ext v; rw [smul_eq_mul]; congr 2; push_cast; ring
  rw [heq]; exact integral_hardyG_mul_cexp (2 * Real.pi * ξ)

private lemma norm_riemannBigXi_div_le (t : ℝ) :
    ‖riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)‖ ≤ 4 * ‖riemannBigXi (t : ℂ)‖ := by
  rw [norm_div]
  have hden : (1 / 4 : ℝ) ≤ ‖(t : ℂ) ^ 2 + 1 / 4‖ := by
    have hre : ((t : ℂ) ^ 2 + 1 / 4).re = t ^ 2 + 1 / 4 := by simp [sq]
    exact (by nlinarith : (1 / 4 : ℝ) ≤ t ^ 2 + 1 / 4).trans
      (hre ▸ Complex.re_le_norm _)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden).trans_eq (by ring)

private lemma hardyXiMoment_integrable (m : ℕ) {z : ℂ} (hz : z ∈ hardyStrip) :
    Integrable (fun t : ℝ ↦
      (-I * (t : ℂ)) ^ m *
        (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (-I * (t : ℂ) * z)) := by
  change |z.im| < Real.pi / 4 at hz
  set δ : ℝ := (|z.im| + Real.pi / 4) / 2
  obtain ⟨C, hC, hξ⟩ := exists_norm_riemannXi_le_exp_neg_mul (a := 1 / 2) (b := 1 / 2)
    (by dsimp only [δ]; linarith : δ < Real.pi / 4)
  have hden_ne : ∀ t : ℝ, (t : ℂ) ^ 2 + 1 / 4 ≠ 0 := fun t h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofNat_re,
      one_re, zero_re] at hre
    nlinarith [mul_self_nonneg t]
  have hcont : Continuous (fun t : ℝ ↦ (-I * (t : ℂ)) ^ m *
      (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (-I * (t : ℂ) * z)) :=
    (((by fun_prop : Continuous fun t : ℝ ↦ (-I * (t : ℂ)) ^ m).mul
      ((continuous_riemannBigXi.comp Complex.continuous_ofReal).div (by fun_prop) hden_ne)).mul
      (by fun_prop))
  refine ((integrable_pow_abs_mul_exp_neg_abs m
    (by dsimp only [δ]; linarith : 0 < δ - |z.im|)).const_mul
    (4 * C)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (-I * (t : ℂ) * z).re = t * z.im by simp]
  have hξt : ‖riemannBigXi (t : ℂ)‖ ≤ C * Real.exp (-δ * |t|) := by
    rw [riemannBigXi_def]; simpa using hξ (1 / 2 + (t : ℂ) * I) (by simp) (by simp)
  have hexp_le : Real.exp (t * z.im) ≤ Real.exp (|z.im| * |t|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm]))
  calc |t| ^ m * ‖riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)‖ * Real.exp (t * z.im)
      ≤ |t| ^ m * (4 * (C * Real.exp (-δ * |t|))) * Real.exp (|z.im| * |t|) := by
        gcongr
        exact (norm_riemannBigXi_div_le t).trans (mul_le_mul_of_nonneg_left hξt (by norm_num))
    _ = 4 * C * (|t| ^ m * (Real.exp (-δ * |t|) * Real.exp (|z.im| * |t|))) := by ring
    _ = 4 * C * (|t| ^ m * Real.exp (-(δ - |z.im|) * |t|)) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma hardyXiMoment_zero_ofReal (u : ℝ) : hardyXiMoment 0 (u : ℂ) = hardyG (u : ℂ) := by
  have h0_mem : (0 : ℂ) ∈ hardyStrip := by
    change |(0 : ℂ).im| < Real.pi / 4
    simpa using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)
  have hint_F : Integrable (𝓕 (fun v : ℝ ↦ hardyG (v : ℂ))) := by
    refine (((hardyXiMoment_integrable 0 h0_mem).const_mul (2 : ℂ)).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)).congr (Eventually.of_forall fun ξ ↦ ?_)
    rw [fourier_hardyG_ofReal]; simp [mul_div_assoc]
  have hinv := congrFun (continuous_hardyG_ofReal.fourierInv_fourier_eq integrable_hardyG_ofReal
    hint_F) u
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ u) * I)) •
      𝓕 (fun v : ℝ ↦ hardyG (v : ℂ)) ξ =
      (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
        (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (I * (t : ℂ) * (u : ℂ)) := by
    have hrew : (fun ξ : ℝ ↦ Complex.exp ((↑(2 * Real.pi * inner ℝ ξ u) * I)) •
        𝓕 (fun v : ℝ ↦ hardyG (v : ℂ)) ξ) =
        fun ξ : ℝ ↦ (2 : ℂ) *
          ((riemannBigXi ((2 * Real.pi * ξ : ℝ) : ℂ) /
              (((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 + 1 / 4)) *
            Complex.exp (I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ))) := by
      ext ξ
      rw [fourier_hardyG_ofReal, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp ((↑(2 * Real.pi * (u * ξ)) * I)) =
          Complex.exp (I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left
        (g := fun t : ℝ ↦ (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
          Complex.exp (I * (t : ℂ) * (u : ℂ))) (2 * Real.pi),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), Complex.real_smul, ← mul_assoc]
    congr 1; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hsub] at hinv
  rw [hardyXiMoment]; simp only [pow_zero, one_mul]
  have heven : ∫ t : ℝ, (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
        Complex.exp (-I * (t : ℂ) * (u : ℂ)) =
      ∫ t : ℝ, (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
        Complex.exp (I * (t : ℂ) * (u : ℂ)) := by
    have hneg := Measure.integral_comp_mul_left
      (g := fun t : ℝ ↦ (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
        Complex.exp (-I * (t : ℂ) * (u : ℂ))) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show ((-t : ℝ) : ℂ) = -(t : ℂ) by push_cast; ring, riemannBigXi_neg, neg_sq]
    congr 2; ring
  rw [heven, hinv]

private lemma hasDerivAt_hardyXiMoment (m : ℕ) {z₀ : ℂ} (hz₀ : z₀ ∈ hardyStrip) :
    HasDerivAt (hardyXiMoment m) (hardyXiMoment (m + 1) z₀) z₀ := by
  have hz₀_lt : |z₀.im| < Real.pi / 4 := hz₀
  set r : ℝ := (Real.pi / 4 - |z₀.im|) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  set δ : ℝ := (|z₀.im| + r + Real.pi / 4) / 2
  obtain ⟨C, hC, hξ⟩ := exists_norm_riemannXi_le_exp_neg_mul (a := 1 / 2) (b := 1 / 2)
    (by dsimp only [δ, r]; linarith : δ < Real.pi / 4)
  let F : ℂ → ℝ → ℂ := fun z t ↦ (-I * (t : ℂ)) ^ m *
    (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (-I * (t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (-I * (t : ℂ)) ^ (m + 1) *
    (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * Complex.exp (-I * (t : ℂ) * z)
  have hball_im : ∀ z ∈ Metric.ball z₀ r, |z.im| ≤ |z₀.im| + r := fun z hz ↦ by
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
    have h2 : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
  have hball_sub : Metric.ball z₀ r ⊆ hardyStrip := fun z hz ↦ by
    change |z.im| < Real.pi / 4; have := hball_im z hz; dsimp only [r] at this ⊢; linarith
  have h_bound : ∀ᵐ t : ℝ, ∀ z ∈ Metric.ball z₀ r,
      ‖F' z t‖ ≤ 4 * C * (|t| ^ (m + 1) * Real.exp (-(δ - (|z₀.im| + r)) * |t|)) :=
    Eventually.of_forall fun t z hz ↦ by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-I * (t : ℂ) * z).re = t * z.im by simp]
      have hξt : ‖riemannBigXi (t : ℂ)‖ ≤ C * Real.exp (-δ * |t|) := by
        rw [riemannBigXi_def]; simpa using hξ (1 / 2 + (t : ℂ) * I) (by simp) (by simp)
      have hexp_le : Real.exp (t * z.im) ≤ Real.exp ((|z₀.im| + r) * |t|) :=
        Real.exp_le_exp.mpr (((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])).trans
          (mul_le_mul_of_nonneg_right (hball_im z hz) (abs_nonneg t)))
      calc |t| ^ (m + 1) * ‖riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)‖ * Real.exp (t * z.im)
          ≤ |t| ^ (m + 1) * (4 * (C * Real.exp (-δ * |t|))) * Real.exp ((|z₀.im| + r) * |t|) := by
            gcongr
            exact (norm_riemannBigXi_div_le t).trans (mul_le_mul_of_nonneg_left hξt (by norm_num))
        _ = 4 * C * (|t| ^ (m + 1) *
              (Real.exp (-δ * |t|) * Real.exp ((|z₀.im| + r) * |t|))) := by ring
        _ = 4 * C * (|t| ^ (m + 1) * Real.exp (-(δ - (|z₀.im| + r)) * |t|)) := by
            rw [← Real.exp_add]; congr 3; ring
  have h_deriv : ∀ᵐ t : ℝ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w ↦ F w t) (F' z t) z :=
    Eventually.of_forall fun t z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -I * (t : ℂ) * w) (-I * (t : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-I * (t : ℂ))
      convert h1.cexp.const_mul
        ((-I * (t : ℂ)) ^ m * (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4))) using 1
      dsimp only [F']; rw [pow_succ]; ring
  have hmeas_ball : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    exact (hardyXiMoment_integrable m (hball_sub hz)).aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ ↦
      4 * C * (|t| ^ (m + 1) * Real.exp (-(δ - (|z₀.im| + r)) * |t|))) :=
    (integrable_pow_abs_mul_exp_neg_abs (m + 1) (by dsimp only [δ, r]; linarith)).const_mul (4 * C)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr) hmeas_ball
    (hardyXiMoment_integrable m hz₀) (hardyXiMoment_integrable (m + 1) hz₀).aestronglyMeasurable
    h_bound hbound_int h_deriv).2.const_mul (1 / (Real.pi : ℂ))

private lemma hardyXiMoment_zero_eq_hardyG {z : ℂ} (hz : z ∈ hardyStrip) :
    hardyXiMoment 0 z = hardyG z := by
  have hdiff : DifferentiableOn ℂ (hardyXiMoment 0) hardyStrip :=
    fun w hw ↦ (hasDerivAt_hardyXiMoment 0 hw).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (hardyXiMoment 0) hardyStrip := hdiff.analyticOnNhd isOpen_hardyStrip
  have h0 : (0 : ℂ) ∈ hardyStrip := by
    change |(0 : ℂ).im| < Real.pi / 4
    simpa using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), hardyXiMoment 0 w = hardyG w := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hardyXiMoment_zero_ofReal (ε / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]; linarith
  exact han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_hardyG
    convex_hardyStrip.isPreconnected h0 hfreq hz

private lemma hardyXiMoment_eq_iteratedDeriv (m : ℕ) :
    ∀ {z : ℂ}, z ∈ hardyStrip → hardyXiMoment m z = iteratedDeriv m hardyG z := by
  induction m with
  | zero => intro z hz; simpa using hardyXiMoment_zero_eq_hardyG hz
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m hardyG =ᶠ[𝓝 z] hardyXiMoment m := by
      filter_upwards [isOpen_hardyStrip.mem_nhds hz] with w hw; exact (ih hw).symm
    rw [heq.deriv_eq, (hasDerivAt_hardyXiMoment m hz).deriv]

end HardyStripContinuation

/-! ### 2. Modular Parity Cancellation and Boundary Vanishing of All Derivatives -/

section ThetaBoundaryVanishing

private lemma jacobiTheta_sub_one_eq {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta (u - 1) = 2 * jacobiTheta (4 * u) - jacobiTheta u := by
  have hu1 : 0 < (u - 1).im := by simpa using hu
  have hu4 : 0 < (4 * u).im := by simp [hu]
  let a : ℕ → ℂ := fun m ↦ Complex.exp (Real.pi * I * (m : ℂ) ^ 2 * u)
  have ha_sum : Summable a :=
    (summable_nat_add_iff 1).mp ((hasSum_nat_jacobiTheta hu).summable.congr fun n ↦ by
      dsimp only [a]; push_cast; rfl)
  have heven_sum : Summable (fun k : ℕ ↦ a (2 * k)) :=
    ha_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd_sum : Summable (fun k : ℕ ↦ a (2 * k + 1)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have hsign : ∀ m : ℕ, Complex.exp (Real.pi * I * (m : ℂ) ^ 2 * (u - 1)) =
      (-1 : ℂ) ^ m * a m := fun m ↦ by
    dsimp only [a]
    rw [show Real.pi * I * (m : ℂ) ^ 2 * (u - 1) =
        ((m ^ 2 : ℕ) : ℂ) * (-(Real.pi * I)) + Real.pi * I * (m : ℂ) ^ 2 * u by push_cast; ring,
      Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
          inv_one]
    congr 1
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(show Even (k + k) from ⟨k, rfl⟩).neg_one_pow,
        ((show Even (k + k) from ⟨k, rfl⟩).pow_of_ne_zero two_ne_zero).neg_one_pow]
    · rw [(show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow,
        ((show Odd (2 * k + 1) from ⟨k, rfl⟩).pow).neg_one_pow]
  have ha_alt_sum : Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * a m) :=
    (summable_nat_add_iff 1).mp ((hasSum_nat_jacobiTheta hu1).summable.congr fun n ↦ by
      rw [← hsign (n + 1)]; push_cast; rfl)
  have htheta_u : jacobiTheta u = -1 + 2 * ∑' m : ℕ, a m := by
    have hc : (∑' n : ℕ, a (n + 1)) =
        ∑' n : ℕ, Complex.exp (Real.pi * I * ((n : ℂ) + 1) ^ 2 * u) :=
      tsum_congr fun n ↦ by dsimp only [a]; push_cast; rfl
    rw [jacobiTheta_eq_tsum_nat hu, ha_sum.tsum_eq_zero_add, show a 0 = 1 by simp [a], hc]; ring
  have htheta_4u : jacobiTheta (4 * u) = -1 + 2 * ∑' k : ℕ, a (2 * k) := by
    have hc : (∑' k : ℕ, a (2 * (k + 1))) =
        ∑' k : ℕ, Complex.exp (Real.pi * I * ((k : ℂ) + 1) ^ 2 * (4 * u)) :=
      tsum_congr fun k ↦ by dsimp only [a]; congr 1; push_cast; ring
    rw [jacobiTheta_eq_tsum_nat hu4, heven_sum.tsum_eq_zero_add, show a (2 * 0) = 1 by simp [a], hc]
    ring
  have htheta_sub : jacobiTheta (u - 1) = -1 + 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * a m := by
    have hc : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * a (n + 1)) =
        ∑' n : ℕ, Complex.exp (Real.pi * I * ((n : ℂ) + 1) ^ 2 * (u - 1)) :=
      tsum_congr fun n ↦ by rw [← hsign (n + 1)]; push_cast; rfl
    rw [jacobiTheta_eq_tsum_nat hu1, ha_alt_sum.tsum_eq_zero_add,
      show (-1 : ℂ) ^ 0 * a 0 = 1 by simp [a], hc]; ring
  have hsum_alt : (∑' m : ℕ, (-1 : ℂ) ^ m * a m) =
      (∑' k : ℕ, a (2 * k)) - ∑' k : ℕ, a (2 * k + 1) := by
    have hc1 : (∑' k : ℕ, (-1 : ℂ) ^ (2 * k) * a (2 * k)) = ∑' k : ℕ, a (2 * k) :=
      tsum_congr fun k ↦ by simp [pow_mul]
    have hc2 : (∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * a (2 * k + 1)) = -(∑' k : ℕ, a (2 * k + 1)) := by
      rw [← tsum_neg]; exact tsum_congr fun k ↦ by simp [pow_succ, pow_mul]
    rw [← tsum_even_add_odd (heven_sum.congr fun k ↦ by simp [pow_mul])
      (hodd_sum.neg.congr fun k ↦ by simp [pow_succ, pow_mul]), hc1, hc2, sub_eq_add_neg]
  rw [htheta_sub, htheta_4u, htheta_u, (tsum_even_add_odd heven_sum hodd_sum).symm, hsum_alt]; ring

private lemma jacobiTheta_sub_one_modular {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta (u - 1) =
      ((-I * u) ^ (1 / 2 : ℂ))⁻¹ *
        ((jacobiTheta (-1 / (4 * u)) - 1) - (jacobiTheta (-1 / u) - 1)) := by
  have hu4 : 0 < (4 * u).im := by simp [hu]
  have hu0 : -I * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h ↦ by simp [h] at hu)
  have hne : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hu0
  have hS_val : ∀ τ : ℍ, (↑(ModularGroup.S • τ) : ℂ) = -1 / (τ : ℂ) := fun τ ↦ by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]; simp [div_eq_mul_inv]
  have hS1 : jacobiTheta (-1 / u) = (-I * u) ^ (1 / 2 : ℂ) * jacobiTheta u := by
    have h := jacobiTheta_S_smul ⟨u, hu⟩
    rw [hS_val ⟨u, hu⟩] at h; exact h
  have hS4 : jacobiTheta (-1 / (4 * u)) = (-I * (4 * u)) ^ (1 / 2 : ℂ) * jacobiTheta (4 * u) := by
    have h := jacobiTheta_S_smul ⟨4 * u, hu4⟩
    rw [hS_val ⟨4 * u, hu4⟩] at h; exact h
  have h4pow : (-I * (4 * u)) ^ (1 / 2 : ℂ) = 2 * (-I * u) ^ (1 / 2 : ℂ) := by
    have hmul : -I * (4 * u) = ((4 : ℝ) : ℂ) * (-I * u) := by push_cast; ring
    have h4ne : ((4 : ℝ) : ℂ) * (-I * u) ≠ 0 := mul_ne_zero (by norm_num) hu0
    rw [hmul, cpow_def_of_ne_zero h4ne, cpow_def_of_ne_zero hu0,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 4) hu0, add_mul, Complex.exp_add]
    congr 1
    rw [show (Real.log 4 : ℂ) * (1 / 2 : ℂ) = ((Real.log 4 * (1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.sqrt_eq_rpow,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    norm_num
  rw [h4pow] at hS4
  have h1 : jacobiTheta u = ((-I * u) ^ (1 / 2 : ℂ))⁻¹ * jacobiTheta (-1 / u) := by
    rw [hS1, inv_mul_cancel_left₀ hne]
  have h4 : 2 * jacobiTheta (4 * u) = ((-I * u) ^ (1 / 2 : ℂ))⁻¹ * jacobiTheta (-1 / (4 * u)) := by
    rw [hS4]
    calc 2 * jacobiTheta (4 * u)
        = ((-I * u) ^ (1 / 2 : ℂ))⁻¹ * ((-I * u) ^ (1 / 2 : ℂ) * (2 * jacobiTheta (4 * u))) := by
          rw [inv_mul_cancel_left₀ hne]
      _ = ((-I * u) ^ (1 / 2 : ℂ))⁻¹ * (2 * (-I * u) ^ (1 / 2 : ℂ) * jacobiTheta (4 * u)) := by ring
  rw [jacobiTheta_sub_one_eq hu, h1, h4]; ring

private lemma norm_hardyThetaKernel_le_on_sphere {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4000)
    {z : ℂ} (hz : z ∈ Metric.sphere (I * ((Real.pi / 4 - ε : ℝ) : ℂ)) (ε / 2)) :
    ‖hardyThetaKernel z‖ ≤ (32 / ε) * Real.exp (-(Real.pi / 4000) / ε) := by
  have hdist : ‖z - I * ((Real.pi / 4 - ε : ℝ) : ℂ)‖ = ε / 2 := mem_sphere_iff_norm.mp hz
  set x : ℝ := z.re
  set y : ℝ := z.im
  set δ : ℝ := Real.pi / 2 - 2 * y
  have hx_abs : |x| ≤ ε / 2 := by
    have := (Complex.abs_re_le_norm (z - I * ((Real.pi / 4 - ε : ℝ) : ℂ))).trans_eq hdist
    simpa [x] using this
  have hy_abs : |y - (Real.pi / 4 - ε)| ≤ ε / 2 := by
    have := (Complex.abs_im_le_norm (z - I * ((Real.pi / 4 - ε : ℝ) : ℂ))).trans_eq hdist
    simpa [y] using this
  have hδ_lo : ε ≤ δ := by dsimp only [δ]; linarith [(abs_le.mp hy_abs).2]
  have hδ_hi : δ ≤ 3 * ε := by dsimp only [δ]; linarith [(abs_le.mp hy_abs).1]
  have hexp_diff : |Real.exp (2 * x) - 1| ≤ 2 * ε := by
    have h2x : |2 * x| ≤ ε := by rw [abs_mul, abs_of_pos two_pos]; linarith
    have h := Real.exp_bound (x := 2 * x) (n := 1) (by linarith) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, pow_one,
      Nat.factorial_one, Nat.cast_succ] at h
    linarith
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * x) := by linarith [(abs_le.mp hexp_diff).1]
  have hexp_hi : Real.exp (2 * x) ≤ 2 := by linarith [(abs_le.mp hexp_diff).2]
  set u : ℂ := 1 + I * Complex.exp (2 * z)
  have hu_re : u.re = 1 - Real.exp (2 * x) * Real.cos δ := by
    simp only [u, add_re, one_re, I_mul_re, Complex.exp_im, show (2 * z).re = 2 * x by simp [x],
      show (2 * z).im = 2 * y by simp [y],
      show 2 * y = Real.pi / 2 - δ by dsimp only [δ]; ring, Real.sin_pi_div_two_sub]; ring
  have hu_im : u.im = Real.exp (2 * x) * Real.sin δ := by
    simp only [u, add_im, one_im, I_mul_im, Complex.exp_re, show (2 * z).re = 2 * x by simp [x],
      show (2 * z).im = 2 * y by simp [y],
      show 2 * y = Real.pi / 2 - δ by dsimp only [δ]; ring, Real.cos_pi_div_two_sub, zero_add]
  have hsin_lo : δ / 2 ≤ Real.sin δ := by
    have hmul := Real.mul_le_sin (by linarith : 0 ≤ δ)
      (by linarith [Real.pi_gt_three] : δ ≤ Real.pi / 2)
    have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith
  have hu_im_lo : ε / 4 ≤ u.im := by rw [hu_im]; nlinarith
  have hu_im_pos : 0 < u.im := by linarith
  have hu_norm_lo : ε / 4 ≤ ‖u‖ := hu_im_lo.trans ((le_abs_self _).trans (Complex.abs_im_le_norm u))
  have hu_norm_hi : ‖u‖ ≤ 14 * ε := by
    have him_hi : |u.im| ≤ 6 * ε := by
      rw [abs_of_pos hu_im_pos, hu_im]; nlinarith [Real.sin_le (by linarith : 0 ≤ δ)]
    have hre_hi : |u.re| ≤ 8 * ε := by
      rw [hu_re, show 1 - Real.exp (2 * x) * Real.cos δ =
          (1 - Real.exp (2 * x)) + Real.exp (2 * x) * (1 - Real.cos δ) by ring]
      have hcos : |1 - Real.cos δ| ≤ δ := by
        simpa [Real.cos_zero, abs_of_nonneg (by linarith : 0 ≤ δ)] using Real.abs_cos_sub_cos_le 0 δ
      calc |(1 - Real.exp (2 * x)) + Real.exp (2 * x) * (1 - Real.cos δ)|
          ≤ |1 - Real.exp (2 * x)| + |Real.exp (2 * x) * (1 - Real.cos δ)| := abs_add_le _ _
        _ = |Real.exp (2 * x) - 1| + Real.exp (2 * x) * |1 - Real.cos δ| := by
            rw [abs_sub_comm, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * ε + 2 * (3 * ε) := by nlinarith
        _ = 8 * ε := by ring
    linarith [Complex.norm_le_abs_re_add_abs_im u]
  have him_inv :
      ∀ c : ℝ, 0 < c → c ≤ 4 → 1 / (4000 * ε) ≤ (-1 / ((c : ℂ) * u)).im := fun c hc hc4 ↦ by
    have hformula : (-1 / ((c : ℂ) * u)).im = u.im / (c * ‖u‖ ^ 2) := by
      rw [show -1 / ((c : ℂ) * u) = -(((c : ℂ) * u)⁻¹) by ring, neg_im, Complex.inv_im,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_div, neg_neg]
      field_simp [hc.ne']
    rw [hformula]
    have hsq : c * ‖u‖ ^ 2 ≤ 4 * (14 * ε) ^ 2 := by nlinarith [norm_nonneg u]
    have hpos : 0 < c * ‖u‖ ^ 2 := mul_pos hc (sq_pos_of_pos (by linarith))
    calc 1 / (4000 * ε) ≤ (ε / 4) / (4 * (14 * ε) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ u.im / (c * ‖u‖ ^ 2) :=
          (div_le_div_of_nonneg_right hu_im_lo (by positivity)).trans
            (div_le_div_of_nonneg_left hu_im_pos.le hpos hsq)
  have htheta_bound : ∀ τ : ℂ, 1 / (4000 * ε) ≤ τ.im →
      ‖jacobiTheta τ - 1‖ ≤ 4 * Real.exp (-(Real.pi / 4000) / ε) := fun τ hτ ↦ by
    have h1lt : (1 : ℝ) < 1 / (4000 * ε) := by rw [one_lt_div (by positivity)]; linarith
    have hexp_half : Real.exp (-Real.pi * τ.im) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (show -Real.pi * τ.im ≤ -1 by nlinarith [Real.pi_gt_three])).trans
        (by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have hcoef : 2 / (1 - Real.exp (-Real.pi * τ.im)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖jacobiTheta τ - 1‖
        ≤ 2 / (1 - Real.exp (-Real.pi * τ.im)) * Real.exp (-Real.pi * τ.im) :=
          norm_jacobiTheta_sub_one_le (by linarith)
      _ ≤ 4 * Real.exp (-(Real.pi / 4000) / ε) :=
          mul_le_mul hcoef (Real.exp_le_exp.mpr (by
            calc -Real.pi * τ.im ≤ -Real.pi * (1 / (4000 * ε)) := by nlinarith [Real.pi_pos]
              _ = -(Real.pi / 4000) / ε := by ring)) (Real.exp_pos _).le (by norm_num)
  have hpow_norm : ‖((-I * u) ^ (1 / 2 : ℂ))⁻¹‖ ≤ 2 / ε := by
    have hu0 : -I * u ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h ↦ by simp [h] at hu_im_pos)
    have hncpow : ‖(-I * u) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖u‖ := by
      rw [cpow_def_of_ne_zero hu0, Complex.norm_exp, mul_re, Complex.log_re,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
        mul_zero, sub_zero, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
    rw [norm_inv, hncpow]
    have hsqrt_ge : ε / 2 ≤ Real.sqrt ‖u‖ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact (inv_anti₀ (by linarith) hsqrt_ge).trans_eq (inv_div ε 2)
  have hexp_z : ‖Complex.exp (z / 2)‖ ≤ 2 := by
    rw [Complex.norm_exp, show (z / 2).re = x / 2 by simp [x]]
    have hxhalf : |x / 2| ≤ 1 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have h := Real.exp_bound (x := x / 2) (n := 1) hxhalf (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, pow_one,
      Nat.factorial_one, Nat.cast_succ] at h
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    linarith [(abs_le.mp h).2]
  have hmod : jacobiTheta (I * Complex.exp (2 * z)) =
      ((-I * u) ^ (1 / 2 : ℂ))⁻¹ *
        ((jacobiTheta (-1 / (4 * u)) - 1) - (jacobiTheta (-1 / u) - 1)) := by
    rw [show I * Complex.exp (2 * z) = u - 1 by dsimp only [u]; ring]
    exact jacobiTheta_sub_one_modular hu_im_pos
  have hsub_norm : ‖(jacobiTheta (-1 / (4 * u)) - 1) - (jacobiTheta (-1 / u) - 1)‖ ≤
      8 * Real.exp (-(Real.pi / 4000) / ε) :=
    (norm_sub_le _ _).trans (by
      have h4 := htheta_bound _ (by simpa using him_inv 4 four_pos le_rfl)
      have h1 := htheta_bound _ (by simpa using him_inv 1 one_pos (by norm_num))
      linarith)
  rw [hardyThetaKernel, hmod, norm_mul, norm_mul]
  calc ‖Complex.exp (z / 2)‖ * (‖((-I * u) ^ (1 / 2 : ℂ))⁻¹‖ *
        ‖(jacobiTheta (-1 / (4 * u)) - 1) - (jacobiTheta (-1 / u) - 1)‖)
      ≤ 2 * ((2 / ε) * (8 * Real.exp (-(Real.pi / 4000) / ε))) := by gcongr
    _ = (32 / ε) * Real.exp (-(Real.pi / 4000) / ε) := by ring

private lemma tendsto_iteratedDeriv_hardyThetaKernel (m : ℕ) :
    Tendsto (fun α : ℝ ↦ iteratedDeriv m hardyThetaKernel (I * (α : ℂ)))
      (𝓝[<] (Real.pi / 4)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set c : ℝ := Real.pi / 4000
  have hc : 0 < c := by dsimp only [c]; positivity
  let bound : ℝ → ℝ := fun α ↦
    (m.factorial : ℝ) * 32 * 2 ^ m * (Real.pi / 4 - α)⁻¹ ^ (m + 1) *
      Real.exp (-c * (Real.pi / 4 - α)⁻¹)
  have hbound_tend : Tendsto bound (𝓝[<] (Real.pi / 4)) (𝓝 0) := by
    have hinv : Tendsto (fun α : ℝ ↦ (Real.pi / 4 - α)⁻¹) (𝓝[<] (Real.pi / 4)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have h : Tendsto (fun α : ℝ ↦ Real.pi / 4 - α) (𝓝[<] (Real.pi / 4))
            (𝓝 (Real.pi / 4 - Real.pi / 4)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        rwa [sub_self] at h
      · filter_upwards [self_mem_nhdsWithin] with α (hα : α < Real.pi / 4); exact sub_pos.mpr hα
    have hpow_exp : Tendsto (fun w : ℝ ↦ w ^ (m + 1) * Real.exp (-c * w)) atTop (𝓝 0) := by
      have hscale := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
        (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (c ^ (m + 1))⁻¹
      simp only [mul_zero] at hscale
      exact hscale.congr fun w ↦ by
        simp only [Function.comp_apply, id_eq]; rw [mul_pow, neg_mul]; field_simp [hc.ne']
    simpa only [bound, Function.comp_apply, mul_zero, mul_assoc] using
      (hpow_exp.comp hinv).const_mul ((m.factorial : ℝ) * 32 * 2 ^ m)
  refine squeeze_zero_norm' (a := bound) ?_ hbound_tend
  filter_upwards [Ioo_mem_nhdsLT (by linarith : Real.pi / 4 - 1 / 4000 < Real.pi / 4)]
    with α ⟨hα_lo, hα_hi⟩
  set ε : ℝ := Real.pi / 4 - α
  have hε0 : 0 < ε := sub_pos.mpr hα_hi
  have hε1 : ε < 1 / 4000 := by dsimp only [ε]; linarith
  rw [show α = Real.pi / 4 - ε by dsimp only [ε]; ring, Real.norm_of_nonneg (norm_nonneg _)]
  have hcl_sub :
      Metric.closedBall (I * ((Real.pi / 4 - ε : ℝ) : ℂ)) (ε / 2) ⊆ hardyStrip := fun z hz ↦ by
    have hy : |z.im - (Real.pi / 4 - ε)| ≤ ε / 2 := by
      simpa using (Complex.abs_im_le_norm (z - I * ((Real.pi / 4 - ε : ℝ) : ℂ))).trans
        (mem_closedBall_iff_norm.mp hz)
    change |z.im| < Real.pi / 4
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2, Real.pi_gt_three]
  have hdiff : DiffContOnCl ℂ hardyThetaKernel
      (Metric.ball (I * ((Real.pi / 4 - ε : ℝ) : ℂ)) (ε / 2)) :=
    ⟨differentiableOn_hardyThetaKernel.mono (Metric.ball_subset_closedBall.trans hcl_sub),
      by
        rw [closure_ball _ (by linarith)]
        exact differentiableOn_hardyThetaKernel.continuousOn.mono hcl_sub⟩
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (half_pos hε0) hdiff
    (fun z hz ↦ norm_hardyThetaKernel_le_on_sphere hε0 hε1 hz)).trans_eq ?_
  dsimp only [bound, c]
  rw [show Real.pi / 4 - (Real.pi / 4 - ε) = ε by ring, div_pow, pow_succ, inv_pow]
  field_simp [hε0.ne']

private lemma iteratedDeriv_exp_half_add_neg (k : ℕ) (z : ℂ) :
    iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.exp (w / 2) + Complex.exp (-w / 2)) z =
      (1 / 2 : ℂ) ^ (2 * k) * (Complex.exp (z / 2) + Complex.exp (-z / 2)) := by
  have hrew : (fun w : ℂ ↦ Complex.exp (w / 2) + Complex.exp (-w / 2)) =
      (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) +
        fun w : ℂ ↦ Complex.exp (-(1 / 2 : ℂ) * w) := by
    ext w; simp only [Pi.add_apply]; congr 2 <;> ring
  have hs1 : ContDiffAt ℂ (2 * k) (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) z := by fun_prop
  have hs2 : ContDiffAt ℂ (2 * k) (fun w : ℂ ↦ Complex.exp (-(1 / 2 : ℂ) * w)) z := by fun_prop
  rw [hrew, iteratedDeriv_add hs1 hs2, iteratedDeriv_cexp_const_mul, iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [(even_two_mul k).neg_pow (1 / 2 : ℂ),
    show (1 / 2 : ℂ) * z = z / 2 by ring, show -(1 / 2 : ℂ) * z = -z / 2 by ring]; ring

end ThetaBoundaryVanishing

/-! ### 3. Hardy's 1914 Theorem: Infinitely Many Critical-Line Zeros -/

section HardysTheorem

private lemma hardyXiMoment_even_I_mul_real (k : ℕ) {α σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα : I * (α : ℂ) ∈ hardyStrip) :
    Integrable (fun t : ℝ ↦ t ^ (2 * k) * (σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)) *
        Real.exp (α * t)) ∧
      ‖hardyXiMoment (2 * k) (I * (α : ℂ))‖ =
        (1 / Real.pi) * |∫ t : ℝ, t ^ (2 * k) * (σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)) *
          Real.exp (α * t)| := by
  have hσ_sq : (σ : ℂ) * (σ : ℂ) = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpt : ∀ t : ℝ,
      (-I * (t : ℂ)) ^ (2 * k) * (riemannBigXi (t : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
          Complex.exp (-I * (t : ℂ) * (I * (α : ℂ))) =
        ((-1 : ℂ) ^ k * (σ : ℂ)) *
          ((t ^ (2 * k) * (σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)) *
            Real.exp (α * t) : ℝ) : ℂ) := fun t ↦ by
    have hXi_real : riemannBigXi (t : ℂ) = ((riemannBigXi (t : ℂ)).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp
        (Complex.conj_eq_iff_im.mpr (riemannBigXi_ofReal_im_eq_zero t))).symm
    have hpow : (-I * (t : ℂ)) ^ (2 * k) = (-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) := by
      rw [mul_pow, pow_mul, neg_sq, I_sq]
    have hexp : Complex.exp (-I * (t : ℂ) * (I * (α : ℂ))) = (Real.exp (α * t) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      rw [show -I * (t : ℂ) * (I * (α : ℂ)) = -(I ^ 2) * ((t : ℂ) * (α : ℂ)) by ring, I_sq]
      push_cast; ring
    conv_lhs => rw [hpow, hexp, hXi_real]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    calc (-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) *
          (((riemannBigXi (t : ℂ)).re : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) * (Real.exp (α * t) : ℂ)
        = ((σ : ℂ) * (σ : ℂ)) * ((-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) *
            (((riemannBigXi (t : ℂ)).re : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
            (Real.exp (α * t) : ℂ)) := by
          rw [hσ_sq, one_mul]
      _ = (-1 : ℂ) ^ k * (σ : ℂ) * ((t : ℂ) ^ (2 * k) *
            ((σ : ℂ) * ((riemannBigXi (t : ℂ)).re : ℂ) / ((t : ℂ) ^ 2 + 1 / 4)) *
            (Real.exp (α * t) : ℂ)) := by ring
  have hint_c := hardyXiMoment_integrable (2 * k) hα
  have hint_r : Integrable (fun t : ℝ ↦
      t ^ (2 * k) * (σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)) * Real.exp (α * t)) := by
    have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    refine (Complex.reCLM.integrable_comp (hint_c.const_mul ((-1 : ℂ) ^ k * (σ : ℂ)))).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hpt t, ← mul_assoc,
      show (-1 : ℂ) ^ k * (σ : ℂ) * ((-1 : ℂ) ^ k * (σ : ℂ)) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((σ : ℂ) * (σ : ℂ)) by ring,
      hneg1, hσ_sq, one_mul, one_mul, Complex.ofReal_re]
  refine ⟨hint_r, ?_⟩
  have hrew : hardyXiMoment (2 * k) (I * (α : ℂ)) =
      (((-1 : ℂ) ^ k * (σ : ℂ)) / (Real.pi : ℂ)) *
        ((∫ t : ℝ, t ^ (2 * k) * (σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)) *
          Real.exp (α * t) : ℝ) : ℂ) := by
    rw [hardyXiMoment, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
      integral_complex_ofReal]; ring
  rw [hrew, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]

private lemma exists_alpha_norm_hardyXiMoment_lt_three (k : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi / 4 ∧ ‖hardyXiMoment (2 * k) (I * (α : ℂ))‖ < 3 := by
  have hev_lt : ∀ᶠ (α : ℝ) in 𝓝[<] (Real.pi / 4),
      ‖iteratedDeriv (2 * k) hardyThetaKernel (I * (α : ℂ))‖ < 1 := by
    filter_upwards [tendsto_iteratedDeriv_hardyThetaKernel (2 * k)
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with α hα
    simpa [Metric.mem_ball, dist_zero_right] using hα
  obtain ⟨α, hα_theta, hα_pos, hα_lt⟩ :=
    (hev_lt.and (Ioo_mem_nhdsLT (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)))).exists
  refine ⟨α, hα_pos, hα_lt, ?_⟩
  have hz_mem : I * (α : ℂ) ∈ hardyStrip := by
    change |(I * (α : ℂ)).im| < Real.pi / 4; simpa [abs_of_pos hα_pos] using hα_lt
  rw [hardyXiMoment_eq_iteratedDeriv (2 * k) hz_mem]
  have hsm1 : ContDiffAt ℂ (2 * k) (fun w : ℂ ↦ Complex.exp (w / 2) + Complex.exp (-w / 2))
      (I * (α : ℂ)) := by fun_prop
  have hsm2 : ContDiffAt ℂ (2 * k) hardyThetaKernel (I * (α : ℂ)) :=
    ((differentiableOn_hardyThetaKernel.analyticOnNhd isOpen_hardyStrip) _
      hz_mem).contDiffAt.of_le le_top
  rw [show iteratedDeriv (2 * k) hardyG (I * (α : ℂ)) =
      iteratedDeriv (2 * k) (fun w : ℂ ↦ Complex.exp (w / 2) + Complex.exp (-w / 2))
        (I * (α : ℂ)) -
      iteratedDeriv (2 * k) hardyThetaKernel (I * (α : ℂ)) from iteratedDeriv_sub hsm1 hsm2,
    iteratedDeriv_exp_half_add_neg]
  have hmain_le : ‖(1 / 2 : ℂ) ^ (2 * k) *
      (Complex.exp (I * (α : ℂ) / 2) + Complex.exp (-(I * (α : ℂ)) / 2))‖ ≤ 2 := by
    rw [norm_mul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ (2 * k) ≤ 1 := by
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hsum : ‖Complex.exp (I * (α : ℂ) / 2) + Complex.exp (-(I * (α : ℂ)) / 2)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by simp [Complex.norm_exp]; norm_num)
    nlinarith [norm_nonneg (Complex.exp (I * (α : ℂ) / 2) + Complex.exp (-(I * (α : ℂ)) / 2))]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- **Hardy's 1914 Theorem ($\Xi$-form):** For every real threshold $T$, there exists $t > T$
such that $\Xi(t) = 0$. -/
theorem exists_gt_riemannBigXi_zero (T : ℝ) : ∃ t > T, riemannBigXi (t : ℂ) = 0 := by
  by_contra hnone
  push Not at hnone
  set T' : ℝ := max T 1
  have hT'_ge : 1 ≤ T' := le_max_right T 1
  have hT'_pos : 0 < T' := zero_lt_one.trans_le hT'_ge
  have hne_re : ∀ t > T', (riemannBigXi (t : ℂ)).re ≠ 0 := fun t ht hre ↦
    hnone t (lt_of_le_of_lt (le_max_left T 1) ht)
      (Complex.ext hre (riemannBigXi_ofReal_im_eq_zero t))
  have hcont_re : Continuous (fun t : ℝ ↦ (riemannBigXi (t : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_riemannBigXi.comp Complex.continuous_ofReal)
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t > T', 0 < σ * (riemannBigXi (t : ℂ)).re := by
    have hconn : IsPreconnected ((fun s : ℝ ↦ (riemannBigXi (s : ℂ)).re) '' Ioi T') :=
      isPreconnected_Ioi.image _ hcont_re.continuousOn
    rcases lt_or_gt_of_ne (hne_re (T' + 1) (by linarith)) with hlt | hgt
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      by_contra hle; push Not at hle
      have hpos : 0 < (riemannBigXi (t : ℂ)).re := lt_of_le_of_ne (by linarith) (hne_re t ht).symm
      obtain ⟨s, hs, hs0⟩ := hconn.Icc_subset ⟨T' + 1, mem_Ioi.mpr (by linarith), rfl⟩
        ⟨t, ht, rfl⟩ ⟨hlt.le, hpos.le⟩
      exact hne_re s hs hs0
    · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
      by_contra hle; push Not at hle
      have hneg : (riemannBigXi (t : ℂ)).re < 0 := lt_of_le_of_ne (by linarith) (hne_re t ht)
      obtain ⟨s, hs, hs0⟩ := hconn.Icc_subset ⟨t, ht, rfl⟩
        ⟨T' + 1, mem_Ioi.mpr (by linarith), rfl⟩ ⟨hneg.le, hgt.le⟩
      exact hne_re s hs hs0
  obtain ⟨σ, hσ_pm, hσ_pos⟩ := hsign
  let f : ℝ → ℝ := fun t ↦ σ * (riemannBigXi (t : ℂ)).re / (t ^ 2 + 1 / 4)
  have hf_cont : Continuous f :=
    (continuous_const.mul hcont_re).div (by fun_prop) fun t ↦ by positivity
  have hf_pos : ∀ t : ℝ, T' < |t| → 0 < f t := fun t ht ↦ by
    have heven : f (-t) = f t := by
      dsimp only [f]
      rw [show ((-t : ℝ) : ℂ) = -(t : ℂ) by push_cast; ring, riemannBigXi_neg, neg_sq]
    have h1 : f t = f |t| := by
      rcases le_total 0 t with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, heven]
    rw [h1]; exact div_pos (hσ_pos |t| ht) (by positivity)
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : T' + 1 ≤ T' + 2)) hf_cont.continuousOn
  set m₀ : ℝ := f t_min
  have hm₀_pos : 0 < m₀ := hf_pos t_min (by
    rw [abs_of_pos (by linarith [ht_min_mem.1])]; linarith [ht_min_mem.1])
  have hM_int : IntegrableOn (fun t : ℝ ↦ |f t| * Real.exp (Real.pi / 4 * T')) (Icc (-T') T') :=
    ((hf_cont.abs).mul continuous_const).continuousOn.integrableOn_Icc
  set M : ℝ := ∫ t in Icc (-T') T', |f t| * Real.exp (Real.pi / 4 * T')
  have htend_pow : Tendsto (fun k : ℕ ↦ ((T' + 1) / T') ^ (2 * k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hT'_pos).mpr (by linarith))).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  obtain ⟨k, hk⟩ := (htend_pow.eventually_gt_atTop ((M + 4 * Real.pi + 1) / m₀)).exists
  have hlower_k : 4 * Real.pi < (T' + 1) ^ (2 * k) * m₀ - T' ^ (2 * k) * M := by
    have h1 : M + 4 * Real.pi + 1 < m₀ * ((T' + 1) / T') ^ (2 * k) := by
      have hk' := (div_lt_iff₀ hm₀_pos).mp hk
      linarith
    have hTpow : (1 : ℝ) ≤ T' ^ (2 * k) := one_le_pow₀ hT'_ge
    have hmul : T' ^ (2 * k) * (m₀ * ((T' + 1) / T') ^ (2 * k) - M) =
        (T' + 1) ^ (2 * k) * m₀ - T' ^ (2 * k) * M := by rw [div_pow]; field_simp [hT'_pos.ne']
    nlinarith [Real.pi_pos]
  obtain ⟨α, hα_pos, hα_lt, hupper⟩ := exists_alpha_norm_hardyXiMoment_lt_three k
  have hz_mem : I * (α : ℂ) ∈ hardyStrip := by
    change |(I * (α : ℂ)).im| < Real.pi / 4; simpa [abs_of_pos hα_pos] using hα_lt
  obtain ⟨hint_r, hnorm_eq⟩ := hardyXiMoment_even_I_mul_real k hσ_pm hz_mem
  have hint_lower : (T' + 1) ^ (2 * k) * m₀ - T' ^ (2 * k) * M ≤
      ∫ t : ℝ, t ^ (2 * k) * f t * Real.exp (α * t) := by
    rw [← integral_add_compl (measurableSet_Icc (a := -T') (b := T')) hint_r]
    have hmid : -(T' ^ (2 * k) * M) ≤
        ∫ t in Icc (-T') T', t ^ (2 * k) * f t * Real.exp (α * t) := by
      have habs_le :
          |∫ t in Icc (-T') T', t ^ (2 * k) * f t * Real.exp (α * t)| ≤ T' ^ (2 * k) * M :=
        abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint_r.integrableOn.abs
          (hM_int.const_mul _) measurableSet_Icc fun t ht ↦ by
            rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
            have hpow_le : |t| ^ (2 * k) ≤ T' ^ (2 * k) :=
              pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) (2 * k)
            have hexp_le : Real.exp (α * t) ≤ Real.exp (Real.pi / 4 * T') :=
              Real.exp_le_exp.mpr (by nlinarith [ht.2])
            calc |t| ^ (2 * k) * |f t| * Real.exp (α * t)
                ≤ T' ^ (2 * k) * |f t| * Real.exp (Real.pi / 4 * T') := by gcongr
              _ = T' ^ (2 * k) * (|f t| * Real.exp (Real.pi / 4 * T')) := by ring).trans_eq
          (integral_const_mul _ _))
      linarith [(abs_le.mp habs_le).1]
    have htail : (T' + 1) ^ (2 * k) * m₀ ≤
        ∫ t in (Icc (-T') T')ᶜ, t ^ (2 * k) * f t * Real.exp (α * t) := by
      have hsub : Icc (T' + 1) (T' + 2) ⊆ (Icc (-T') T')ᶜ :=
        fun t ht hmem ↦ by linarith [ht.1, hmem.2]
      have hnn : 0 ≤ᵐ[volume.restrict (Icc (-T') T')ᶜ]
          fun t ↦ t ^ (2 * k) * f t * Real.exp (α * t) :=
        (ae_restrict_iff' measurableSet_Icc.compl).mpr (Eventually.of_forall fun t ht ↦ by
          have hgt : T' < |t| := by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
          have hfpos : 0 < f t := hf_pos t hgt
          have hpow_nn : 0 ≤ t ^ (2 * k) := (even_two_mul k).pow_nonneg t
          positivity)
      have h1 := setIntegral_mono_set hint_r.integrableOn hnn (Eventually.of_forall hsub)
      have hconst : (T' + 1) ^ (2 * k) * m₀ =
          ∫ _ in Icc (T' + 1) (T' + 2), (T' + 1) ^ (2 * k) * m₀ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          show T' + 2 - (T' + 1) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
      have h2 : (T' + 1) ^ (2 * k) * m₀ ≤
          ∫ t in Icc (T' + 1) (T' + 2), t ^ (2 * k) * f t * Real.exp (α * t) := by
        rw [hconst]
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint_r.integrableOn
          measurableSet_Icc fun t ht ↦ ?_
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have hpow_ge : (T' + 1) ^ (2 * k) ≤ t ^ (2 * k) :=
          pow_le_pow_left₀ (by linarith) ht.1 (2 * k)
        have hf_ge : m₀ ≤ f t := ht_min ht
        have hft : 0 ≤ f t := hm₀_pos.le.trans hf_ge
        have hexp_ge : 1 ≤ Real.exp (α * t) := Real.one_le_exp (by nlinarith [ht.1])
        calc (T' + 1) ^ (2 * k) * m₀ = (T' + 1) ^ (2 * k) * m₀ * 1 := by ring
          _ ≤ t ^ (2 * k) * f t * Real.exp (α * t) := by gcongr
      exact h2.trans h1
    linarith
  have hlower : 4 < ‖hardyXiMoment (2 * k) (I * (α : ℂ))‖ := by
    rw [hnorm_eq]
    have habs_ge : 4 * Real.pi < |∫ t : ℝ, t ^ (2 * k) * f t * Real.exp (α * t)| :=
      (hlower_k.trans_le hint_lower).trans_le (le_abs_self _)
    have hmul := mul_lt_mul_of_pos_left habs_ge (one_div_pos.mpr Real.pi_pos)
    have h4 : (1 / Real.pi) * (4 * Real.pi) = 4 := by field_simp [Real.pi_ne_zero]
    rwa [h4] at hmul
  linarith

/-- **Hardy's 1914 Theorem ($\zeta$-form):** For every real threshold $T$, there exists $t > T$
such that $\zeta(\frac{1}{2} + i t) = 0$. -/
theorem exists_gt_riemannZeta_criticalLine_zero (T : ℝ) :
    ∃ t > T, riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
  obtain ⟨t, ht, hXi⟩ := exists_gt_riemannBigXi_zero T
  exact ⟨t, ht, by rwa [riemannBigXi_def,
    riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num)] at hXi⟩

/-- **Hardy's 1914 Theorem (Hardy $Z$-form):** Hardy's $Z$-function has infinitely many positive
real zeros. -/
theorem infinite_hardyZ_pos_zeros : Set.Infinite {t : ℝ | 0 < t ∧ hardyZ t = 0} := by
  refine Set.infinite_of_not_bddAbove fun ⟨T, hT⟩ ↦ ?_
  obtain ⟨t, ht, hζ⟩ := exists_gt_riemannZeta_criticalLine_zero (max T 0)
  have hle : t ≤ T := hT ⟨lt_of_le_of_lt (le_max_right T 0) ht, (hardyZ_eq_zero_iff t).mpr hζ⟩
  linarith [le_max_left T 0]

/-- **Hardy's 1914 Theorem (set-infinitude form):** The set of positive critical-line ordinates
$\{t > 0 \mid \zeta(\frac{1}{2} + i t) = 0\}$ is infinite. -/
theorem infinite_riemannZeta_criticalLine_zeros :
    Set.Infinite {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} := by
  convert infinite_hardyZ_pos_zeros using 1
  ext t; simp [hardyZ_eq_zero_iff]

end HardysTheorem

/-! ### 4. Discreteness, Closedness, and Canonical Ascending Enumeration -/

section CriticalLineEnumeration

/-- For every real bound $R$, there are only finitely many positive critical-line zeros of
$\zeta(s)$ with imaginary part at most $R$. -/
theorem finite_riemannZeta_criticalLine_zeros_le (R : ℝ) :
    Set.Finite {t : ℝ | 0 < t ∧ t ≤ R ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} := by
  have hne_zero : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, riemannBigXi w ≠ 0 := fun z ↦ by
    rcases (analyticOnNhd_riemannBigXi z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero with
      hzero | hne
    · exfalso
      have h0 : riemannBigXi 0 = 0 :=
        analyticOnNhd_riemannBigXi.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (mem_univ z) hzero (mem_univ 0)
      rw [riemannBigXi_def, zero_mul, add_zero] at h0
      exact riemannXi_half_ne_zero h0
    · exact hne
  have hcover : ∀ t : ℝ, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, riemannBigXi (s : ℂ) = 0 → s = t := fun t ↦ by
    obtain ⟨r, hr, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hne_zero t))
    refine ⟨Metric.ball t r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun s hs hs0 ↦ ?_⟩
    by_contra hst
    have hdist : dist (s : ℂ) (t : ℂ) < r := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      exact Metric.mem_ball.mp hs
    exact hball hdist (by simpa [Complex.ofReal_inj] using hst) hs0
  choose U hU_open hU_mem hU_uniq using hcover
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open
    (fun t _ ↦ mem_iUnion.mpr ⟨t, hU_mem t⟩)
  refine F.finite_toSet.subset fun s hs ↦ ?_
  obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hF ⟨hs.1.le, hs.2.1⟩)
  have hsXi : riemannBigXi (s : ℂ) = 0 := by
    rw [riemannBigXi_def, riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num)]
    exact hs.2.2
  rwa [hU_uniq t s hst hsXi]

/-- The set of positive critical-line ordinates $\{t > 0 \mid \zeta(\frac{1}{2} + i t) = 0\}$ is
closed in $\mathbb{R}$ (since $t = 0$ is not a zero of $\zeta(\frac{1}{2} + i t)$). -/
theorem isClosed_riemannZeta_criticalLine_zeros :
    IsClosed {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} := by
  have heq : {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} =
      Ici (0 : ℝ) ∩ (fun t : ℝ ↦ riemannBigXi (t : ℂ)) ⁻¹' {0} := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage, mem_singleton_iff]
    rw [riemannBigXi_def, riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num)]
    refine ⟨fun ⟨ht, hζ⟩ ↦ ⟨ht.le, hζ⟩, fun ⟨ht, hζ⟩ ↦ ⟨lt_of_le_of_ne ht fun h0 ↦ ?_, hζ⟩⟩
    subst h0
    have hXi : riemannXi (1 / 2) = 0 :=
      (riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num)).mpr
        (by simpa using hζ)
    exact riemannXi_half_ne_zero hXi
  rw [heq]
  exact isClosed_Ici.inter
    (isClosed_singleton.preimage (continuous_riemannBigXi.comp Complex.continuous_ofReal))

private lemma exists_isLeast_criticalLine_zero_gt {a : ℝ} (ha : 0 ≤ a) :
    ∃ m : ℝ, IsLeast {t : ℝ | a < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} m := by
  obtain ⟨t₁, ht₁, hζ₁⟩ := exists_gt_riemannZeta_criticalLine_zero a
  set B : Set ℝ := {t : ℝ | a < t ∧ t ≤ t₁ ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0}
  have hB_fin : B.Finite := (finite_riemannZeta_criticalLine_zeros_le t₁).subset
    fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.1, ht.2.2⟩
  have hB_ne : hB_fin.toFinset.Nonempty := ⟨t₁, hB_fin.mem_toFinset.mpr ⟨ht₁, le_rfl, hζ₁⟩⟩
  set m : ℝ := hB_fin.toFinset.min' hB_ne
  have hm_mem : m ∈ B := hB_fin.mem_toFinset.mp (Finset.min'_mem _ hB_ne)
  refine ⟨m, ⟨hm_mem.1, hm_mem.2.2⟩, fun t ht ↦ ?_⟩
  rcases le_or_gt t t₁ with hle | hgt
  · exact Finset.min'_le _ t (hB_fin.mem_toFinset.mpr ⟨ht.1, hle, ht.2⟩)
  · exact hm_mem.2.1.trans hgt.le

/-- The canonical strictly increasing enumeration of the positive critical-line ordinates of
$\zeta(s)$: $\tau_0 < \tau_1 < \tau_2 < \cdots$ with $\zeta(\frac{1}{2} + i \tau_n) = 0$. -/
noncomputable def riemannZetaCriticalLineOrdinate : ℕ → ℝ
  | 0 => sInf {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0}
  | n + 1 =>
      sInf {t : ℝ | riemannZetaCriticalLineOrdinate n < t ∧
        riemannZeta (1 / 2 + (t : ℂ) * I) = 0}

/-- Definitional unfolding of `riemannZetaCriticalLineOrdinate` at `0`. -/
lemma riemannZetaCriticalLineOrdinate_zero :
    riemannZetaCriticalLineOrdinate 0 =
      sInf {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0} := rfl

/-- Definitional unfolding of `riemannZetaCriticalLineOrdinate` at `n + 1`. -/
lemma riemannZetaCriticalLineOrdinate_succ (n : ℕ) :
    riemannZetaCriticalLineOrdinate (n + 1) =
      sInf {t : ℝ | riemannZetaCriticalLineOrdinate n < t ∧
        riemannZeta (1 / 2 + (t : ℂ) * I) = 0} := rfl

/-- The $n$-th critical-line zero $\rho_n = \frac{1}{2} + i \tau_n$ of $\zeta(s)$ in the upper
half-plane, ordered by strictly increasing positive imaginary part. -/
noncomputable def riemannZetaCriticalLineZero (n : ℕ) : ℂ :=
  1 / 2 + (riemannZetaCriticalLineOrdinate n : ℂ) * I

/-- Definitional unfolding of `riemannZetaCriticalLineZero`. -/
lemma riemannZetaCriticalLineZero_def (n : ℕ) :
    riemannZetaCriticalLineZero n = 1 / 2 + (riemannZetaCriticalLineOrdinate n : ℂ) * I := rfl

/-- The real part of `riemannZetaCriticalLineZero n` is `1 / 2`. -/
@[simp, grind =]
lemma riemannZetaCriticalLineZero_re (n : ℕ) :
    (riemannZetaCriticalLineZero n).re = 1 / 2 := by
  simp [riemannZetaCriticalLineZero_def]

/-- The imaginary part of `riemannZetaCriticalLineZero n` is `riemannZetaCriticalLineOrdinate n`. -/
@[simp, grind =]
lemma riemannZetaCriticalLineZero_im (n : ℕ) :
    (riemannZetaCriticalLineZero n).im = riemannZetaCriticalLineOrdinate n := by
  simp [riemannZetaCriticalLineZero_def]

private lemma isLeast_riemannZetaCriticalLineOrdinate :
    ∀ n : ℕ,
      (0 < riemannZetaCriticalLineOrdinate n ∧
        riemannZeta (1 / 2 + (riemannZetaCriticalLineOrdinate n : ℂ) * I) = 0) ∧
      (n = 0 → IsLeast {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0}
        (riemannZetaCriticalLineOrdinate 0)) ∧
      (∀ m : ℕ, n = m + 1 →
        IsLeast {t : ℝ | riemannZetaCriticalLineOrdinate m < t ∧
          riemannZeta (1 / 2 + (t : ℂ) * I) = 0} (riemannZetaCriticalLineOrdinate (m + 1))) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨m, hm⟩ := exists_isLeast_criticalLine_zero_gt (a := 0) le_rfl
    have heq : riemannZetaCriticalLineOrdinate 0 = m := by
      rw [riemannZetaCriticalLineOrdinate_zero, hm.csInf_eq]
    rw [heq]
    exact ⟨hm.1, fun _ ↦ hm, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := exists_isLeast_criticalLine_zero_gt (a := riemannZetaCriticalLineOrdinate m)
      ih.1.1.le
    have heq : riemannZetaCriticalLineOrdinate (m + 1) = x := by
      rw [riemannZetaCriticalLineOrdinate_succ, hx.csInf_eq]
    refine ⟨⟨ih.1.1.trans (heq ▸ hx.1.1), heq ▸ hx.1.2⟩, fun h ↦ absurd h (Nat.succ_ne_zero m),
      fun k hk ↦ ?_⟩
    cases Nat.succ.inj hk
    rwa [heq]

/-- Every enumerated critical-line ordinate is strictly positive. -/
theorem riemannZetaCriticalLineOrdinate_pos (n : ℕ) :
    0 < riemannZetaCriticalLineOrdinate n :=
  (isLeast_riemannZetaCriticalLineOrdinate n).1.1

/-- The enumerated critical-line ordinates are strictly increasing. -/
theorem strictMono_riemannZetaCriticalLineOrdinate :
    StrictMono riemannZetaCriticalLineOrdinate :=
  strictMono_nat_of_lt_succ fun n ↦
    ((isLeast_riemannZetaCriticalLineOrdinate (n + 1)).2.2 n rfl).1.1

/-- Every enumerated critical-line zero is a zero of `riemannZeta`. -/
theorem riemannZeta_criticalLineZero_eq_zero (n : ℕ) :
    riemannZeta (riemannZetaCriticalLineZero n) = 0 :=
  (isLeast_riemannZetaCriticalLineOrdinate n).1.2

/-- Every enumerated critical-line zero is a zero of `riemannXi`. -/
theorem riemannXi_criticalLineZero_eq_zero (n : ℕ) :
    riemannXi (riemannZetaCriticalLineZero n) = 0 := by
  rw [riemannXi_eq_zero_iff_riemannZeta_eq_zero (by simp) (by simp; norm_num)]
  exact riemannZeta_criticalLineZero_eq_zero n

/-- Every enumerated critical-line ordinate is a zero of `riemannBigXi`. -/
theorem riemannBigXi_criticalLineOrdinate_eq_zero (n : ℕ) :
    riemannBigXi (riemannZetaCriticalLineOrdinate n : ℂ) = 0 := by
  rw [riemannBigXi_def]
  exact riemannXi_criticalLineZero_eq_zero n

/-- Every enumerated critical-line ordinate is a zero of Hardy's $Z$-function. -/
theorem hardyZ_criticalLineOrdinate_eq_zero (n : ℕ) :
    hardyZ (riemannZetaCriticalLineOrdinate n) = 0 :=
  (hardyZ_eq_zero_iff _).mpr (riemannZeta_criticalLineZero_eq_zero n)

/-- The enumerated critical-line ordinates diverge to $+\infty$. -/
theorem tendsto_riemannZetaCriticalLineOrdinate_atTop :
    Tendsto riemannZetaCriticalLineOrdinate atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  have hfin : {n : ℕ | riemannZetaCriticalLineOrdinate n ≤ R}.Finite :=
    ((finite_riemannZeta_criticalLine_zeros_le R).preimage
      strictMono_riemannZetaCriticalLineOrdinate.injective.injOn).subset fun n hn ↦
      ⟨riemannZetaCriticalLineOrdinate_pos n, hn, riemannZeta_criticalLineZero_eq_zero n⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hle : n ≤ N := hN hlt.le
  omega

/-- **Completeness of the ascending enumeration:** A real number $t$ lies in the range of
`riemannZetaCriticalLineOrdinate` if and only if $t > 0$ and $\zeta(\frac{1}{2} + i t) = 0$. -/
theorem mem_range_riemannZetaCriticalLineOrdinate_iff {t : ℝ} :
    t ∈ Set.range riemannZetaCriticalLineOrdinate ↔
      0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
  classical
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨riemannZetaCriticalLineOrdinate_pos n, riemannZeta_criticalLineZero_eq_zero n⟩
  · rintro ⟨ht_pos, hζ⟩
    have hex : ∃ n : ℕ, t ≤ riemannZetaCriticalLineOrdinate n :=
      (tendsto_riemannZetaCriticalLineOrdinate_atTop.eventually_ge_atTop t).exists
    have hk_ge : t ≤ riemannZetaCriticalLineOrdinate (Nat.find hex) := Nat.find_spec hex
    refine ⟨Nat.find hex, le_antisymm ?_ hk_ge⟩
    cases hk_eq : Nat.find hex with
    | zero =>
      exact ((isLeast_riemannZetaCriticalLineOrdinate 0).2.1 rfl).2 ⟨ht_pos, hζ⟩
    | succ m =>
      have hm_lt : riemannZetaCriticalLineOrdinate m < t := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex (hk_eq ▸ Nat.lt_succ_self m) hle
      exact ((isLeast_riemannZetaCriticalLineOrdinate (m + 1)).2.2 m rfl).2 ⟨hm_lt, hζ⟩

end CriticalLineEnumeration
