module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Weighted Hardy Inequalities, Iterated Hardy Bounds, and Hilbert's Integral Inequality

This module collects three classical one-dimensional $L^p$ integral inequalities of Hardy–Hilbert
type that complement the radial Hardy identities in `PaperLib/Analysis/Sobolev/Hardy/`:

1. **Weighted Hardy inequalities on $(0, \infty)$** (Hardy–Littlewood–Pólya; Folland, Ch. 6): for
   $1 \le p < \infty$, $r > 0$, and measurable $h : \mathbb{R} \to [0, \infty]$, both the left-tail
   integral $\int_0^x h(y)\,dy$ with weight $x^{-r-1}$ and the right-tail integral
   $\int_x^\infty h(y)\,dy$ with weight $x^{r-1}$ are bounded in $L^p$ with sharp constant
   $(p/r)^p$.
2. **Iterated Hardy-type $L^p(\mathbb{R})$ preservation** (Leoni): if $f_0 \in L^p(\mathbb{R})$
   with $1 < p \le \infty$ and $f_{n+1}(x) = \int_0^x f_n(t)\,dt$, then
   $x \mapsto f_n(x) |x|^{-n}$ lies in $L^p(\mathbb{R})$ for every $n \in \mathbb{N}$.
3. **Hilbert's integral inequality on $L^p(0, \infty)$** (Hardy–Littlewood–Pólya; Folland): for
   $1 < p < \infty$, the Hilbert integral operator $Tf(x) = \int_0^\infty (x + y)^{-1} f(y)\,dy$
   is bounded on $L^p(0, \infty)$ with norm at most
   $C_p = \int_0^\infty x^{-1/p} (x + 1)^{-1}\,dx < \infty$.

## Main declarations

* `MeasureTheory.lintegral_rpow_mul_lintegral_Ioo_rpow_le`: left-tail weighted Hardy inequality
  on $(0, \infty)$.
* `MeasureTheory.lintegral_rpow_mul_lintegral_Ioi_rpow_le`: right-tail weighted Hardy inequality
  on $(0, \infty)$.
* `MeasureTheory.memLp_iteratedIntegral_mul_abs_inv_pow`: $L^p(\mathbb{R})$ membership of
  $f_n(x) |x|^{-n}$ for iterated primitives of $f_0 \in L^p(\mathbb{R})$ ($1 < p \le \infty$).
* `MeasureTheory.integrableOn_hilbertKernel`: integrability of $x \mapsto x^{-1/p} (x + 1)^{-1}$
  on $(0, \infty)$ for $1 < p$.
* `MeasureTheory.eLpNorm_hilbertIntegral_le`: Hilbert's $L^p(0, \infty)$ integral inequality
  $\|Tf\|_{L^p(0,\infty)} \le C_p \|f\|_{L^p(0,\infty)}$.
-/

public section

noncomputable section

namespace MeasureTheory

open Set
open scoped ENNReal

/-! ### Weighted Hardy inequalities on `(0, ∞)` -/

section WeightedHardy

private lemma ofReal_rpow_mul_ofReal_rpow {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    ENNReal.ofReal x ^ a * ENNReal.ofReal x ^ b = ENNReal.ofReal x ^ (a + b) := by
  rw [ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hx,
    ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
    ← Real.rpow_add hx]

private lemma setLIntegral_Ioi_ofReal_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫⁻ x in Ioi a, ENNReal.ofReal x ^ (-s - 1) =
      ENNReal.ofReal (1 / s) * ENNReal.ofReal a ^ (-s) := by
  have hcongr : ∫⁻ x in Ioi a, ENNReal.ofReal x ^ (-s - 1) =
      ∫⁻ x in Ioi a, ENNReal.ofReal (x ^ (-s - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      ENNReal.ofReal_rpow_of_pos (ha.trans hx)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith) ha)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        Real.rpow_nonneg (ha.trans hx).le _),
    integral_Ioi_rpow_of_lt (by linarith) ha]
  have heq : -a ^ (-s - 1 + 1) / (-s - 1 + 1) = (1 / s) * a ^ (-s) := by
    have h1 : -s - 1 + 1 = -s := by ring
    rw [h1]
    field_simp [hs.ne']
  rw [heq, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos ha]

private lemma setLIntegral_Ioo_ofReal_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal x ^ (s - 1) =
      ENNReal.ofReal (1 / s) * ENNReal.ofReal a ^ s := by
  have hcongr : ∫⁻ x in Ioo 0 a, ENNReal.ofReal x ^ (s - 1) =
      ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ (s - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      ENNReal.ofReal_rpow_of_pos hx.1
  have hint_iv : IntervalIntegrable (fun x ↦ x ^ (s - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_ioc : IntegrableOn (fun x ↦ x ^ (s - 1)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint_iv
  have hint_ioo : IntegrableOn (fun x ↦ x ^ (s - 1)) (Ioo 0 a) volume :=
    hint_ioc.mono_set Ioo_subset_Ioc_self
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_ioo
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ Real.rpow_nonneg hx.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by linarith))]
  have heq : (a ^ (s - 1 + 1) - 0 ^ (s - 1 + 1)) / (s - 1 + 1) = (1 / s) * a ^ s := by
    have h1 : s - 1 + 1 = s := by ring
    rw [h1, Real.zero_rpow hs.ne']
    field_simp [hs.ne']
    ring
  rw [heq, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos ha]

private lemma lintegral_Ioi_mul_lintegral_Ioo_swap {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x in Ioi (0 : ℝ), f x * ∫⁻ y in Ioo 0 x, g y =
      ∫⁻ y in Ioi (0 : ℝ), g y * ∫⁻ x in Ioi y, f x := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hioo (x : ℝ) : ∫⁻ y in Ioo 0 x, g y = ∫⁻ y, (Iio x).indicator g y ∂μ := by
    have hs : Ioo (0 : ℝ) x = Iio x ∩ Ioi 0 := by
      ext y; simp [and_comm]
    rw [hs, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
  have hioi (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      ∫⁻ x in Ioi y, f x = ∫⁻ x, (Ioi y).indicator f x ∂μ := by
    have hs : Ioi y = Ioi y ∩ Ioi 0 := by
      ext x
      simp only [mem_Ioi, mem_inter_iff, iff_self_and]
      exact fun hxy ↦ hy.trans hxy
    conv_lhs => rw [hs]
    rw [← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have ind_eq (x y : ℝ) :
      f x * (Iio x).indicator g y = g y * (Ioi y).indicator f x := by
    by_cases hxy : y < x
    · simp only [mem_Iio, hxy, indicator_of_mem, mem_Ioi, mul_comm]
    · simp only [mem_Iio, hxy, not_false_eq_true, indicator_of_notMem, mul_zero, mem_Ioi]
  have hm_ind : Measurable (fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ g p.2) := by
      ext p
      by_cases h : p.2 < p.1 <;> simp [h]
    rw [heq]
    exact (hg.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  calc
    ∫⁻ x in Ioi (0 : ℝ), f x * ∫⁻ y in Ioo 0 x, g y
        = ∫⁻ x, f x * (∫⁻ y, (Iio x).indicator g y ∂μ) ∂μ := by
            simp_rw [hioo]
            rfl
    _ = ∫⁻ x, (∫⁻ y, f x * (Iio x).indicator g y ∂μ) ∂μ := by
          congr with x
          rw [lintegral_const_mul _ (hg.indicator measurableSet_Iio)]
    _ = ∫⁻ y, (∫⁻ x, f x * (Iio x).indicator g y ∂μ) ∂μ :=
          lintegral_lintegral_swap ((hf.comp measurable_fst).mul hm_ind).aemeasurable
    _ = ∫⁻ y, (∫⁻ x, g y * (Ioi y).indicator f x ∂μ) ∂μ := by
          simp_rw [ind_eq]
    _ = ∫⁻ y, g y * (∫⁻ x, (Ioi y).indicator f x ∂μ) ∂μ := by
          congr with y
          rw [lintegral_const_mul _ (hf.indicator measurableSet_Ioi)]
    _ = ∫⁻ y in Ioi (0 : ℝ), g y * ∫⁻ x in Ioi y, f x :=
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [hioi y hy]

private lemma setLIntegral_rpow_le_weighted_holder {p : ℝ} (hp : 1 ≤ p)
    {h : ℝ → ℝ≥0∞} (hm : Measurable h) {S : Set ℝ} (hS : MeasurableSet S)
    (hS_pos : S ⊆ Ioi 0) (γ : ℝ) :
    (∫⁻ y in S, h y) ^ p ≤
      (∫⁻ y in S, ENNReal.ofReal y ^ (γ * (p - 1)) * h y ^ p) *
        (∫⁻ y in S, ENNReal.ofReal y ^ (-γ)) ^ (p - 1) := by
  have hp_pos : 0 < p := by linarith
  rcases hp.eq_or_lt with rfl | hp_gt
  · simp
  · let q : ℝ := p / (p - 1)
    have hp1_pos : 0 < p - 1 := by linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      dsimp [q]
      field_simp
      ring
    let f₁ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal y ^ (γ * (p - 1) / p) * h y
    let f₂ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal y ^ (-γ * (p - 1) / p)
    have hfg : ∫⁻ y in S, h y = ∫⁻ y in S, (f₁ * f₂) y :=
      setLIntegral_congr_fun hS fun y hy ↦ by
        dsimp [f₁, f₂]
        rw [mul_right_comm, ofReal_rpow_mul_ofReal_rpow (hS_pos hy)]
        have hz : γ * (p - 1) / p + -γ * (p - 1) / p = 0 := by ring
        rw [hz, ENNReal.rpow_zero, one_mul]
    have hstep : (∫⁻ y in S, (f₁ * f₂) y) ^ p ≤
        (∫⁻ y in S, f₁ y ^ p) * (∫⁻ y in S, f₂ y ^ q) ^ (p - 1) := by
      calc
        (∫⁻ y in S, (f₁ * f₂) y) ^ p
            ≤ ((∫⁻ y in S, f₁ y ^ p) ^ (1 / p) * (∫⁻ y in S, f₂ y ^ q) ^ (1 / q)) ^ p :=
              ENNReal.rpow_le_rpow
                (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
                  ((ENNReal.measurable_ofReal.pow_const _).mul hm).aemeasurable
                  (ENNReal.measurable_ofReal.pow_const _).aemeasurable)
                hp_pos.le
        _ = ((∫⁻ y in S, f₁ y ^ p) ^ (1 / p)) ^ p *
              ((∫⁻ y in S, f₂ y ^ q) ^ (1 / q)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
        _ = (∫⁻ y in S, f₁ y ^ p) * (∫⁻ y in S, f₂ y ^ q) ^ (p - 1) := by
              rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
              have hp_one : 1 / p * p = 1 := by field_simp
              have hq_p : 1 / q * p = p - 1 := by dsimp [q]; field_simp
              rw [hp_one, hq_p, ENNReal.rpow_one]
    have hf₁_eq : ∫⁻ y in S, f₁ y ^ p =
        ∫⁻ y in S, ENNReal.ofReal y ^ (γ * (p - 1)) * h y ^ p :=
      setLIntegral_congr_fun hS fun y _ ↦ by
        dsimp [f₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul]
        have he : γ * (p - 1) / p * p = γ * (p - 1) := by field_simp
        rw [he]
    have hf₂_eq : ∫⁻ y in S, f₂ y ^ q = ∫⁻ y in S, ENNReal.ofReal y ^ (-γ) :=
      setLIntegral_congr_fun hS fun y _ ↦ by
        dsimp [f₂]
        rw [← ENNReal.rpow_mul]
        have he : -γ * (p - 1) / p * q = -γ := by dsimp [q]; field_simp
        rw [he]
    rw [hfg, ← hf₁_eq, ← hf₂_eq]
    exact hstep

private lemma hardy_const_combine {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) :
    ENNReal.ofReal (1 / (r / p)) ^ (p - 1) * ENNReal.ofReal (1 / (r / p)) =
      ENNReal.ofReal (p / r) ^ p := by
  have hpr_pos : 0 < p / r := by positivity
  have hpr_eq : 1 / (r / p) = p / r := by field_simp
  rw [hpr_eq]
  calc
    ENNReal.ofReal (p / r) ^ (p - 1) * ENNReal.ofReal (p / r)
        = ENNReal.ofReal (p / r) ^ (p - 1) * ENNReal.ofReal (p / r) ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
    _ = ENNReal.ofReal (p / r) ^ (p - 1 + 1) :=
          ofReal_rpow_mul_ofReal_rpow hpr_pos (p - 1) 1
    _ = ENNReal.ofReal (p / r) ^ p := by
          congr 1
          ring

/-- **Left-tail weighted Hardy inequality on `(0, ∞)`.**
For `1 ≤ p`, `r > 0`, and any measurable `h : ℝ → ℝ≥0∞`,
$$\int_0^\infty x^{-r-1} \Bigl(\int_0^x h(y)\,dy\Bigr)^p dx
  \le \Bigl(\frac{p}{r}\Bigr)^p \int_0^\infty x^{p-r-1} h(x)^p\,dx.$$ -/
theorem lintegral_rpow_mul_lintegral_Ioo_rpow_le {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (-r - 1) * (∫⁻ y in Ioo 0 x, h y) ^ p ≤
      ENNReal.ofReal (p / r) ^ p *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (p - r - 1) * h x ^ p := by
  have hp_pos : 0 < p := by linarith
  have hrp_pos : 0 < r / p := by positivity
  have hc_ne_top : ENNReal.ofReal (1 / (r / p)) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hpt (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal x ^ (-r - 1) * (∫⁻ y in Ioo 0 x, h y) ^ p ≤
        ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          (ENNReal.ofReal x ^ (-(r / p) - 1) *
            ∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) := by
    calc
      ENNReal.ofReal x ^ (-r - 1) * (∫⁻ y in Ioo 0 x, h y) ^ p
          ≤ ENNReal.ofReal x ^ (-r - 1) *
              ((∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) *
                (∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ (-(1 - r / p))) ^ (p - 1)) := by
            gcongr
            exact setLIntegral_rpow_le_weighted_holder hp hm measurableSet_Ioo
              (fun y hy ↦ hy.1) (1 - r / p)
      _ = ENNReal.ofReal x ^ (-r - 1) *
            ((∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) *
              (ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
                ENNReal.ofReal x ^ (r / p * (p - 1)))) := by
            have he1 : -(1 - r / p) = r / p - 1 := by ring
            rw [he1, setLIntegral_Ioo_ofReal_rpow hx hrp_pos,
              ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul]
      _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            ((ENNReal.ofReal x ^ (-r - 1) * ENNReal.ofReal x ^ (r / p * (p - 1))) *
              ∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) := by
            ring
      _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            (ENNReal.ofReal x ^ (-(r / p) - 1) *
              ∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) := by
            rw [ofReal_rpow_mul_ofReal_rpow hx]
            have he2 : -r - 1 + r / p * (p - 1) = -(r / p) - 1 := by field_simp; ring
            rw [he2]
  calc
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (-r - 1) * (∫⁻ y in Ioo 0 x, h y) ^ p
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            (ENNReal.ofReal x ^ (-(r / p) - 1) *
              ∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) :=
          setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (-(r / p) - 1) *
            ∫⁻ y in Ioo 0 x, ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p :=
          lintegral_const_mul' _ _ hc_ne_top
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ y in Ioi (0 : ℝ),
            (ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) *
              ∫⁻ x in Ioi y, ENNReal.ofReal x ^ (-(r / p) - 1) := by
          rw [lintegral_Ioi_mul_lintegral_Ioo_swap (ENNReal.measurable_ofReal.pow_const _)
            (show Measurable fun y ↦ ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p from
              (ENNReal.measurable_ofReal.pow_const _).mul (hm.pow_const _))]
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (1 / (r / p)) * (ENNReal.ofReal y ^ (p - r - 1) * h y ^ p) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          rw [setLIntegral_Ioi_ofReal_rpow hy hrp_pos]
          have hcomm :
              (ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) * h y ^ p) *
                  (ENNReal.ofReal (1 / (r / p)) * ENNReal.ofReal y ^ (-(r / p))) =
                ENNReal.ofReal (1 / (r / p)) *
                  ((ENNReal.ofReal y ^ ((1 - r / p) * (p - 1)) *
                    ENNReal.ofReal y ^ (-(r / p))) * h y ^ p) := by
            ring
          rw [hcomm, ofReal_rpow_mul_ofReal_rpow hy]
          have he3 : (1 - r / p) * (p - 1) + -(r / p) = p - r - 1 := by field_simp; ring
          rw [he3]
    _ = ENNReal.ofReal (p / r) ^ p *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (p - r - 1) * h x ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            hardy_const_combine hp hr]

/-- **Right-tail weighted Hardy inequality on `(0, ∞)`.**
For `1 ≤ p`, `r > 0`, and any measurable `h : ℝ → ℝ≥0∞`,
$$\int_0^\infty x^{r-1} \Bigl(\int_x^\infty h(y)\,dy\Bigr)^p dx
  \le \Bigl(\frac{p}{r}\Bigr)^p \int_0^\infty x^{p+r-1} h(x)^p\,dx.$$ -/
theorem lintegral_rpow_mul_lintegral_Ioi_rpow_le {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (r - 1) * (∫⁻ y in Ioi x, h y) ^ p ≤
      ENNReal.ofReal (p / r) ^ p *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (p + r - 1) * h x ^ p := by
  have hp_pos : 0 < p := by linarith
  have hrp_pos : 0 < r / p := by positivity
  have hc_ne_top : ENNReal.ofReal (1 / (r / p)) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hpt (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal x ^ (r - 1) * (∫⁻ y in Ioi x, h y) ^ p ≤
        ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          (ENNReal.ofReal x ^ (r / p - 1) *
            ∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) := by
    calc
      ENNReal.ofReal x ^ (r - 1) * (∫⁻ y in Ioi x, h y) ^ p
          ≤ ENNReal.ofReal x ^ (r - 1) *
              ((∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) *
                (∫⁻ y in Ioi x, ENNReal.ofReal y ^ (-(1 + r / p))) ^ (p - 1)) := by
            gcongr
            exact setLIntegral_rpow_le_weighted_holder hp hm measurableSet_Ioi
              (fun y (hy : x < y) ↦ show (0 : ℝ) < y from hx.trans hy) (1 + r / p)
      _ = ENNReal.ofReal x ^ (r - 1) *
            ((∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) *
              (ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
                ENNReal.ofReal x ^ (-(r / p) * (p - 1)))) := by
            have he1 : -(1 + r / p) = -(r / p) - 1 := by ring
            rw [he1, setLIntegral_Ioi_ofReal_rpow hx hrp_pos,
              ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul]
      _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            ((ENNReal.ofReal x ^ (r - 1) * ENNReal.ofReal x ^ (-(r / p) * (p - 1))) *
              ∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) := by
            ring
      _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            (ENNReal.ofReal x ^ (r / p - 1) *
              ∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) := by
            rw [ofReal_rpow_mul_ofReal_rpow hx]
            have he2 : r - 1 + -(r / p) * (p - 1) = r / p - 1 := by field_simp; ring
            rw [he2]
  calc
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (r - 1) * (∫⁻ y in Ioi x, h y) ^ p
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
            (ENNReal.ofReal x ^ (r / p - 1) *
              ∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) :=
          setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (r / p - 1) *
            ∫⁻ y in Ioi x, ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p :=
          lintegral_const_mul' _ _ hc_ne_top
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ y in Ioi (0 : ℝ),
            (ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) *
              ∫⁻ x in Ioo 0 y, ENNReal.ofReal x ^ (r / p - 1) := by
          rw [← lintegral_Ioi_mul_lintegral_Ioo_swap
            (show Measurable fun y ↦ ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p from
              (ENNReal.measurable_ofReal.pow_const _).mul (hm.pow_const _))
            (ENNReal.measurable_ofReal.pow_const _)]
    _ = ENNReal.ofReal (1 / (r / p)) ^ (p - 1) *
          ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (1 / (r / p)) * (ENNReal.ofReal y ^ (p + r - 1) * h y ^ p) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          rw [setLIntegral_Ioo_ofReal_rpow hy hrp_pos]
          have hcomm :
              (ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) * h y ^ p) *
                  (ENNReal.ofReal (1 / (r / p)) * ENNReal.ofReal y ^ (r / p)) =
                ENNReal.ofReal (1 / (r / p)) *
                  ((ENNReal.ofReal y ^ ((1 + r / p) * (p - 1)) *
                    ENNReal.ofReal y ^ (r / p)) * h y ^ p) := by
            ring
          rw [hcomm, ofReal_rpow_mul_ofReal_rpow hy]
          have he3 : (1 + r / p) * (p - 1) + r / p = p + r - 1 := by field_simp; ring
          rw [he3]
    _ = ENNReal.ofReal (p / r) ^ p *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x ^ (p + r - 1) * h x ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            hardy_const_combine hp hr]

end WeightedHardy

/-! ### Iterated Hardy-type `L^p(ℝ)` integral bounds -/

section IteratedHardy

private lemma iteratedIntegral_step_meas_and_ptwise {p : ℝ≥0∞} (hp : 1 < p) (f : ℕ → ℝ → ℝ)
    (n : ℕ) (hfn : ∀ x, f (n + 1) x = ∫ t in (0 : ℝ)..x, f n t)
    (ih : MemLp (fun x ↦ f n x * (|x| ^ n)⁻¹) p volume) :
    AEStronglyMeasurable (fun x ↦ f (n + 1) x * (|x| ^ (n + 1))⁻¹) volume ∧
      ∀ᵐ x ∂volume, ‖f (n + 1) x * (|x| ^ (n + 1))⁻¹‖ₑ ≤
        ∫⁻ s in Ioc (0 : ℝ) 1, ‖f n (s * x) * (|s * x| ^ n)⁻¹‖ₑ ∂volume := by
  set g : ℝ → ℝ := fun x ↦ f n x * (|x| ^ n)⁻¹
  have h_fn_ae : f n =ᵐ[volume] fun t ↦ g t * |t| ^ n := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
    have ht' : |t| ^ n ≠ 0 := pow_ne_zero n (abs_ne_zero.mpr ht)
    simp only [mul_assoc, inv_mul_cancel₀ ht', mul_one, g]
  have h_fn_meas : AEStronglyMeasurable (f n) volume :=
    (ih.aestronglyMeasurable.mul (continuous_abs.pow n).aestronglyMeasurable).congr h_fn_ae.symm
  have h_int (a b : ℝ) : IntervalIntegrable (f n) volume a b := by
    rw [intervalIntegrable_iff]
    set M : ℝ := max |a| |b| ^ n
    have h_dom : MemLp (fun t ↦ M * g t) p (volume.restrict (uIoc a b)) :=
      (ih.restrict (uIoc a b)).const_mul M
    have h_le : ∀ᵐ t ∂(volume.restrict (uIoc a b)), ‖f n t‖ ≤ ‖M * g t‖ := by
      filter_upwards [ae_restrict_of_ae h_fn_ae, ae_restrict_mem measurableSet_uIoc] with
        t ht ht_mem
      rw [ht, norm_mul (g t), norm_mul M,
        Real.norm_of_nonneg (pow_nonneg (abs_nonneg t) n),
        Real.norm_of_nonneg (pow_nonneg (le_max_of_le_left (abs_nonneg a)) n),
        mul_comm ‖g t‖]
      gcongr
      rw [uIoc] at ht_mem
      rw [abs_le]
      constructor
      · have h1 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
        have h2 : -max |a| |b| ≤ -|b| := neg_le_neg (le_max_right |a| |b|)
        have h3 : -max |a| |b| ≤ min a b :=
          le_min (h1.trans (neg_abs_le a)) (h2.trans (neg_abs_le b))
        linarith [ht_mem.1]
      · have h1 : max a b ≤ max |a| |b| := max_le_max (le_abs_self a) (le_abs_self b)
        linarith [ht_mem.2]
    have h_memLp : MemLp (f n) p (volume.restrict (uIoc a b)) :=
      h_dom.mono h_fn_meas.restrict h_le
    have : Fact (volume (uIoc a b) < ⊤) := ⟨by rw [uIoc]; exact measure_Ioc_lt_top⟩
    exact h_memLp.integrable hp.le
  have h_cont : Continuous (f (n + 1)) := by
    rw [funext hfn]
    exact intervalIntegral.continuous_primitive h_int 0
  refine ⟨(h_cont.measurable.mul
    ((continuous_abs.pow (n + 1)).measurable.inv)).aestronglyMeasurable, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  have hx_ne : x ≠ 0 := hx
  have h1 : f (n + 1) x = ∫ t in (0 : ℝ)..x, g t * |t| ^ n := by
    rw [hfn x]
    exact intervalIntegral.integral_congr_ae (h_fn_ae.mono fun t ht _ ↦ ht)
  have h2 : ∫ t in (0 : ℝ)..x, g t * |t| ^ n =
      x * ∫ s in Ioc (0 : ℝ) 1, (g (s * x) * |s| ^ n) * |x| ^ n := by
    have h_sub := intervalIntegral.integral_comp_mul_right (fun t ↦ g t * |t| ^ n)
      (a := 0) (b := 1) hx_ne
    simp only [zero_mul, one_mul, smul_eq_mul] at h_sub
    rw [show (∫ t in (0 : ℝ)..x, g t * |t| ^ n) =
        x * (x⁻¹ * ∫ t in (0 : ℝ)..x, g t * |t| ^ n) by field_simp,
      ← h_sub, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [abs_mul, mul_pow]
    ring
  have h3 : |f (n + 1) x * (|x| ^ (n + 1))⁻¹| =
      |∫ s in Ioc (0 : ℝ) 1, g (s * x) * |s| ^ n| := by
    rw [h1, h2, integral_mul_const]
    have hx' : |x| ^ (n + 1) ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hx_ne)
    calc
      |x * ((∫ s in Ioc (0 : ℝ) 1, g (s * x) * |s| ^ n) * |x| ^ n) * (|x| ^ (n + 1))⁻¹|
          = |∫ s in Ioc (0 : ℝ) 1, g (s * x) * |s| ^ n| *
              (|x| ^ (n + 1) * (|x| ^ (n + 1))⁻¹) := by
            simp only [abs_mul, abs_inv, abs_pow, abs_abs, pow_succ]
            ring
      _ = |∫ s in Ioc (0 : ℝ) 1, g (s * x) * |s| ^ n| := by
            rw [mul_inv_cancel₀ hx', mul_one]
  have h4 : ‖f (n + 1) x * (|x| ^ (n + 1))⁻¹‖ₑ =
      ‖∫ s in Ioc (0 : ℝ) 1, g (s * x) * |s| ^ n‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs, h3]
  rw [h4]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [eNorm_mul]
  have hs_le : ‖|s| ^ n‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs, abs_of_pos hs.1, ENNReal.ofReal_le_one]
    exact pow_le_one₀ hs.1.le hs.2
  exact mul_le_of_le_one_right' hs_le

private lemma lintegral_Ioc_rpow_lt_top (β : ℝ) (hβ : -1 < β) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ β) ∂volume < ⊤ :=
  (lintegral_mono fun s ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
    (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := 1)).1.2

private lemma iteratedIntegral_step_holder_lintegral {r : ℝ} (hr : 1 < r)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_lp : ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂volume < ⊤) :
    ∫⁻ x, (∫⁻ s in Ioc (0 : ℝ) 1, ‖g₀ (s * x)‖ₑ ∂volume) ^ r ∂volume < ⊤ := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  set q : ℝ := r.conjExponent
  have hpq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hq_pos : 0 < q := hpq.symm.pos
  set α : ℝ := 1 / (2 * q)
  set μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set C₁ : ℝ≥0∞ := (∫⁻ s, ENNReal.ofReal (s ^ (-α)) ^ q ∂μ₁) ^ (r / q)
  have hC₁_lt_top : C₁ < ⊤ := by
    have h_eq : ∫⁻ s, ENNReal.ofReal (s ^ (-α)) ^ q ∂μ₁ =
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-α * q)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs.1 _), ← Real.rpow_mul hs.1.le]
    rw [show C₁ = (∫⁻ s, ENNReal.ofReal (s ^ (-α)) ^ q ∂μ₁) ^ (r / q) from rfl, h_eq]
    apply ENNReal.rpow_lt_top_of_nonneg (div_nonneg hr_pos.le hq_pos.le)
    have hβ1 : -1 < -α * q := by
      have hq0 : q ≠ 0 := hq_pos.ne'
      simp only [α]
      field_simp
      norm_num
    exact (lintegral_Ioc_rpow_lt_top (-α * q) hβ1).ne
  have h_step (x : ℝ) :
      (∫⁻ s, ‖g₀ (s * x)‖ₑ ∂μ₁) ^ r ≤
        (∫⁻ s, ENNReal.ofReal (s ^ (α * r)) * ‖g₀ (s * x)‖ₑ ^ r ∂μ₁) * C₁ := by
    set u : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ α) * ‖g₀ (s * x)‖ₑ
    set v : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-α))
    have h_congr : ∫⁻ s, ‖g₀ (s * x)‖ₑ ∂μ₁ = ∫⁻ s, (u * v) s ∂μ₁ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [u, v, Pi.mul_apply]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
        ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hu_meas : AEMeasurable u μ₁ :=
      ((measurable_id.pow_const α).ennreal_ofReal.mul
        (hg₀_meas.comp (measurable_mul_const x)).eNorm).aemeasurable
    have hv_meas : AEMeasurable v μ₁ :=
      (measurable_id.pow_const (-α)).ennreal_ofReal.aemeasurable
    have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₁ hpq hu_meas hv_meas
    rw [h_congr]
    refine (ENNReal.rpow_le_rpow h_holder hr_pos.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    have h_eq_u : ∫⁻ s, u s ^ r ∂μ₁ =
        ∫⁻ s, ENNReal.ofReal (s ^ (α * r)) * ‖g₀ (s * x)‖ₑ ^ r ∂μ₁ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [u]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs.1 _), ← Real.rpow_mul hs.1.le]
    rw [h_eq_u]
  have h_joint_meas :
      Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (α * r)) * ‖g₀ (p.1 * p.2)‖ₑ ^ r) :=
    ((measurable_fst.pow_const (α * r)).ennreal_ofReal).mul
      ((hg₀_meas.comp measurable_mul).eNorm.pow_const r)
  refine (lintegral_mono h_step).trans_lt ?_
  rw [lintegral_mul_const _ (h_joint_meas.lintegral_prod_left')]
  rw [(lintegral_lintegral_swap h_joint_meas.aemeasurable).symm]
  have hmeas_s : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (α * r - 1))) :=
    (measurable_id.pow_const (α * r - 1)).ennreal_ofReal
  have h_inner :
      ∫⁻ s, ∫⁻ x, ENNReal.ofReal (s ^ (α * r)) * ‖g₀ (s * x)‖ₑ ^ r ∂volume ∂μ₁ =
        (∫⁻ s, ENNReal.ofReal (s ^ (α * r - 1)) ∂μ₁) * ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂volume := by
    rw [← lintegral_mul_const _ hmeas_s]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hm_gx : Measurable (fun x : ℝ ↦ ‖g₀ (s * x)‖ₑ ^ r) :=
      (hg₀_meas.comp (measurable_const_mul s)).eNorm.pow_const r
    rw [lintegral_const_mul _ hm_gx]
    have h_sc : ∫⁻ x, ‖g₀ (s * x)‖ₑ ^ r ∂volume =
        ENNReal.ofReal s⁻¹ * ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂volume := by
      have h_map : ∫⁻ x, ‖g₀ (s * x)‖ₑ ^ r ∂volume =
          ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂Measure.map (fun x : ℝ ↦ s * x) volume :=
        (lintegral_map (hg₀_meas.eNorm.pow_const r) (measurable_const_mul s)).symm
      rw [h_map, Real.map_volume_mul_left hs.1.ne', lintegral_smul_measure, smul_eq_mul,
        abs_of_pos (inv_pos.mpr hs.1)]
    rw [h_sc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_neg_one, ← Real.rpow_add hs.1, ← sub_eq_add_neg]
  rw [h_inner]
  have hβ2 : -1 < α * r - 1 := by
    have hpos : 0 < α * r := mul_pos (div_pos one_pos (mul_pos two_pos hq_pos)) hr_pos
    linarith
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lintegral_Ioc_rpow_lt_top _ hβ2) hg₀_lp) hC₁_lt_top

private lemma memLp_iteratedIntegral_step {p : ℝ≥0∞} (hp : 1 < p) (f : ℕ → ℝ → ℝ) (n : ℕ)
    (hfn : ∀ x, f (n + 1) x = ∫ t in (0 : ℝ)..x, f n t)
    (ih : MemLp (fun x ↦ f n x * (|x| ^ n)⁻¹) p volume) :
    MemLp (fun x ↦ f (n + 1) x * (|x| ^ (n + 1))⁻¹) p volume := by
  set g : ℝ → ℝ := fun x ↦ f n x * (|x| ^ n)⁻¹
  obtain ⟨h_meas_succ, h_ptwise⟩ := iteratedIntegral_step_meas_and_ptwise hp f n hfn ih
  have qmp_mul_right (x : ℝ) (hx : x ≠ 0) :
      QuasiMeasurePreserving (· * x) volume volume :=
    ⟨(measurable_mul_const x).aemeasurable, by
      rw [Real.map_volume_mul_right hx]
      exact Measure.smul_absolutelyContinuous⟩
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top h_meas_succ]
    have h_bound : ∀ᵐ x ∂volume, ‖f (n + 1) x * (|x| ^ (n + 1))⁻¹‖ₑ ≤ eLpNorm g ⊤ volume := by
      filter_upwards [h_ptwise, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx_pt hx
      refine hx_pt.trans ?_
      have h_ae_s : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)),
          ‖g (s * x)‖ₑ ≤ eLpNorm g ⊤ volume := by
        rw [eLpNorm_exponent_top ih.aestronglyMeasurable]
        exact ae_restrict_of_ae ((qmp_mul_right x hx).ae ae_le_eLpNormEssSup)
      refine (lintegral_mono_ae h_ae_s).trans ?_
      simp
    exact (essSup_le_of_ae_le _ h_bound).trans_lt ih.eLpNorm_lt_top
  · set r : ℝ := p.toReal
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hr_pos : 0 < r := ENNReal.toReal_pos hp0 hp_top
    have hr : 1 < r := by
      have hp' : ENNReal.ofReal 1 < ENNReal.ofReal r := by
        rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hp'
    set g₀ : ℝ → ℝ := ih.aestronglyMeasurable.mk g
    have hg₀_meas : Measurable g₀ := ih.aestronglyMeasurable.measurable_mk
    have hg₀_ae : g =ᵐ[volume] g₀ := ih.aestronglyMeasurable.ae_eq_mk
    have hg₀_lp : ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂volume < ⊤ := by
      have h_eq_lp : ∫⁻ y, ‖g₀ y‖ₑ ^ r ∂volume = ∫⁻ y, ‖g y‖ₑ ^ r ∂volume :=
        lintegral_congr_ae (hg₀_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [h_eq_lp]
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr_pos)).mp
        (by simpa [eLpNorm, hp0, hp_top, eLpNorm', r, ih.aestronglyMeasurable] using
          ih.eLpNorm_lt_top)
    have h_ae_r : ∀ᵐ x ∂volume,
        ‖f (n + 1) x * (|x| ^ (n + 1))⁻¹‖ₑ ^ r ≤
          (∫⁻ s in Ioc (0 : ℝ) 1, ‖g₀ (s * x)‖ₑ ∂volume) ^ r := by
      filter_upwards [h_ptwise, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx_pt hx
      have h_eq_g₀ : ∫⁻ s in Ioc (0 : ℝ) 1, ‖g (s * x)‖ₑ ∂volume =
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖g₀ (s * x)‖ₑ ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae ((qmp_mul_right x hx).ae hg₀_ae)] with s hs
        rw [hs]
      exact ENNReal.rpow_le_rpow (hx_pt.trans_eq h_eq_g₀) hr_pos.le
    have h_int_bound : ∫⁻ x, ‖f (n + 1) x * (|x| ^ (n + 1))⁻¹‖ₑ ^ r ∂volume < ⊤ :=
      (lintegral_mono_ae h_ae_r).trans_lt
        (iteratedIntegral_step_holder_lintegral hr hg₀_meas hg₀_lp)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top h_meas_succ]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr_pos.le) h_int_bound.ne

/-- **Iterated Hardy-type `L^p(ℝ)` bound.**
Suppose `1 < p ≤ ∞`, `f 0 ∈ L^p(ℝ)`, and `f (n + 1) x = ∫ t in (0 : ℝ)..x, f n t` for every `n`
and `x`. Then `x ↦ f n x * (|x| ^ n)⁻¹` belongs to `L^p(ℝ)` for every `n : ℕ`. -/
theorem memLp_iteratedIntegral_mul_abs_inv_pow {p : ℝ≥0∞} (hp : 1 < p) (f : ℕ → ℝ → ℝ)
    (hf₀ : MemLp (f 0) p volume)
    (hf : ∀ n x, f (n + 1) x = ∫ t in (0 : ℝ)..x, f n t) (n : ℕ) :
    MemLp (fun x ↦ f n x * (|x| ^ n)⁻¹) p volume := by
  induction n with
  | zero => simpa using hf₀
  | succ n ih => exact memLp_iteratedIntegral_step hp f n (hf n) ih

end IteratedHardy

/-! ### Hilbert's integral inequality on `L^p(0, ∞)` -/

section HilbertIntegral

/-- For `1 < p`, the Hilbert kernel weight `x ↦ x ^ (-1 / p) * (x + 1)⁻¹` is integrable on
`(0, ∞)`. -/
theorem integrableOn_hilbertKernel {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-1 / p) * (x + 1)⁻¹) (Ioi 0) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / p)) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      apply intervalIntegral.intervalIntegrable_rpow'
      have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
      have h2 : -1 / p = -(1 / p) := by ring
      linarith
    refine h_rpow.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (inv_nonneg.mpr (by linarith)))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _) (inv_le_one_of_one_le₀ (by linarith))
  · have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / p - 1)) (Ioi 1) volume := by
      apply integrableOn_Ioi_rpow_of_lt _ zero_lt_one
      have h1 : 0 < 1 / p := one_div_pos.mpr hp0
      have h2 : -1 / p = -(1 / p) := by ring
      linarith
    refine h_rpow.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (inv_nonneg.mpr (by linarith))),
      Real.rpow_sub_one hx0.ne' (-1 / p), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hx0 (by linarith)) (Real.rpow_nonneg hx0.le _)

private lemma lintegral_Ioi_scale {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂(volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal c * ∫⁻ u, h (u * c) ∂(volume.restrict (Ioi (0 : ℝ))) := by
  let F : ℝ → ℝ≥0∞ := (Ioi 0).indicator h
  have hF : Measurable F := hh.indicator measurableSet_Ioi
  have hmap : Measure.map (· * c) volume = ENNReal.ofReal c⁻¹ • volume := by
    simpa [abs_of_pos (inv_pos.mpr hc)] using Real.map_volume_mul_right hc.ne'
  have h1 : ∫⁻ y, F y ∂(Measure.map (· * c) volume) = ∫⁻ u, F (u * c) ∂volume :=
    lintegral_map hF (measurable_id.mul_const c)
  rw [hmap, lintegral_smul_measure] at h1
  have h2 : (fun u ↦ F (u * c)) = (Ioi 0).indicator (fun u ↦ h (u * c)) := by
    ext u
    simp only [F, indicator, mem_Ioi, mul_pos_iff_of_pos_right hc]
  rw [h2, lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi,
    smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
    one_mul]

private lemma hilbertIntegral_pointwise_holder_bound {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hg : Measurable g) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    let k : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u ^ (-1 / p) * (u + 1)⁻¹)
    ‖∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y‖ₑ ^ p ≤
      (∫⁻ u, k u ∂μ) ^ (p / p.conjExponent) *
        ∫⁻ u, k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p ∂μ := by
  intro μ k
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  set q : ℝ := p.conjExponent
  have hq_pos : 0 < q := hpq.symm.pos
  have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hx0 : 0 < x := hx
  have hle1 : ‖∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (x + y)⁻¹ * ‖g y‖ₑ ∂μ := by
    rw [← ofReal_norm]
    calc
      ENNReal.ofReal ‖∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y‖
          ≤ ENNReal.ofReal (∫ y in Ioi (0 : ℝ), ‖(x + y)⁻¹ * g y‖) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ ≤ ∫⁻ y, ENNReal.ofReal ‖(x + y)⁻¹ * g y‖ ∂μ := by
            by_cases h_int : Integrable (fun y ↦ ‖(x + y)⁻¹ * g y‖) μ
            · rw [ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
            · rw [integral_undef h_int, ENNReal.ofReal_zero]
              exact zero_le
      _ = ∫⁻ y, ENNReal.ofReal (x + y)⁻¹ * ‖g y‖ₑ ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            have hy0 : 0 < y := hy
            rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
              ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), ofReal_norm]
  have hle2 : ∫⁻ y, ENNReal.ofReal (x + y)⁻¹ * ‖g y‖ₑ ∂μ =
      ∫⁻ u, ENNReal.ofReal (1 + u)⁻¹ * ‖g (u * x)‖ₑ ∂μ := by
    rw [lintegral_Ioi_scale hx0 (h := fun y ↦ ENNReal.ofReal (x + y)⁻¹ * ‖g y‖ₑ) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [← mul_assoc, ← ENNReal.ofReal_mul hx0.le]
    congr 2
    field_simp
  have hle3 : ∫⁻ u, ENNReal.ofReal (1 + u)⁻¹ * ‖g (u * x)‖ₑ ∂μ ≤
      (∫⁻ u, k u ∂μ) ^ (1 / q) *
        (∫⁻ u, k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p ∂μ) ^ (1 / p) := by
    have heq : ∀ᵐ u ∂μ, ENNReal.ofReal (1 + u)⁻¹ * ‖g (u * x)‖ₑ =
        (k u ^ (1 / q)) * (k u ^ (1 / p) * ENNReal.ofReal u ^ (1 / p) * ‖g (u * x)‖ₑ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hk_split : k u ^ (1 / q) * k u ^ (1 / p) = k u := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le)
          (one_div_nonneg.mpr hp0.le), add_comm, hinv, ENNReal.rpow_one]
      have hku : k u * ENNReal.ofReal u ^ (1 / p) = ENNReal.ofReal (1 + u)⁻¹ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hu0.le (one_div_nonneg.mpr hp0.le),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu0.le _)
            (inv_nonneg.mpr (by linarith)))]
        congr 1
        calc
          u ^ (-1 / p) * (u + 1)⁻¹ * u ^ (1 / p)
              = (u ^ (-1 / p) * u ^ (1 / p)) * (u + 1)⁻¹ := by ring
          _ = u ^ (-1 / p + 1 / p) * (u + 1)⁻¹ := by rw [← Real.rpow_add hu0]
          _ = (1 + u)⁻¹ := by
                have : -1 / p + 1 / p = 0 := by ring
                rw [this, Real.rpow_zero, one_mul, add_comm]
      calc
        ENNReal.ofReal (1 + u)⁻¹ * ‖g (u * x)‖ₑ
            = (k u * ENNReal.ofReal u ^ (1 / p)) * ‖g (u * x)‖ₑ := by rw [hku]
        _ = ((k u ^ (1 / q) * k u ^ (1 / p)) * ENNReal.ofReal u ^ (1 / p)) * ‖g (u * x)‖ₑ := by
              rw [hk_split]
        _ = (k u ^ (1 / q)) *
              (k u ^ (1 / p) * ENNReal.ofReal u ^ (1 / p) * ‖g (u * x)‖ₑ) := by
              ring
    rw [lintegral_congr_ae heq]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm (by fun_prop) (by fun_prop)).trans_eq ?_
    have hq_simp (u : ℝ) : (k u ^ (1 / q)) ^ q = k u := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hp_simp (u : ℝ) : (k u ^ (1 / p) * ENNReal.ofReal u ^ (1 / p) * ‖g (u * x)‖ₑ) ^ p =
        k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.rpow_one]
    simp_rw [hq_simp, hp_simp]
  refine (ENNReal.rpow_le_rpow (hle1.trans (hle2.le.trans hle3)) hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div]

/-- **Hilbert's integral inequality on `L^p(0, ∞)`.**
For `1 < p < ∞` and any `AEStronglyMeasurable` function `f : ℝ → ℝ` on `(0, ∞)`,
$$\|Tf\|_{L^p(0, \infty)} \le C_p \|f\|_{L^p(0, \infty)},$$
where $Tf(x) = \int_0^\infty (x + y)^{-1} f(y)\,dy$ and
$C_p = \int_0^\infty x^{-1/p} (x + 1)^{-1}\,dx$. -/
theorem eLpNorm_hilbertIntegral_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    eLpNorm (fun x ↦ ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * f y)
        (ENNReal.ofReal p) (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), x ^ (-1 / p) * (x + 1)⁻¹) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ofReal_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ofReal_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let g : ℝ → ℝ := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hTfg : (fun x ↦ ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * f y) =
      fun x ↦ ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y := by
    ext x
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [hTfg, eLpNorm_congr_ae hfg]
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  set q : ℝ := p.conjExponent
  have hq_pos : 0 < q := hpq.symm.pos
  have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hpq_div : p / q + 1 = p := by
    have h1 : p * (1 / p + 1 / q) = p * 1 := congrArg (p * ·) hinv
    field_simp [hp0.ne', hq_pos.ne'] at h1 ⊢
    linarith
  have hk_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / p) * (x + 1)⁻¹) (Ioi 0) volume :=
    integrableOn_hilbertKernel hp
  let k : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u ^ (-1 / p) * (u + 1)⁻¹)
  have hk_meas : Measurable k := by fun_prop
  have hC_eq : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), x ^ (-1 / p) * (x + 1)⁻¹) =
      ∫⁻ u, k u ∂μ := by
    refine ofReal_integral_eq_lintegral_ofReal hk_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    exact mul_nonneg (Real.rpow_nonneg hx0.le _) (inv_nonneg.mpr (by linarith))
  have hTg_meas : AEStronglyMeasurable (fun x ↦ ∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y) μ := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 + p.2)⁻¹ * g p.2) :=
      ((measurable_fst.add measurable_snd).inv.mul (hg.comp measurable_snd)).stronglyMeasurable
    exact hsm.integral_prod_right'.aestronglyMeasurable
  rw [hC_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ofReal_ne_zero hp_ofReal_ne_top hTg_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ofReal_ne_zero hp_ofReal_ne_top
      hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hint_bound : ∫⁻ x, ‖∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y‖ₑ ^ p ∂μ ≤
      (∫⁻ u, k u ∂μ) ^ p * ∫⁻ z, ‖g z‖ₑ ^ p ∂μ := by
    calc
      ∫⁻ x, ‖∫ y in Ioi (0 : ℝ), (x + y)⁻¹ * g y‖ₑ ^ p ∂μ
          ≤ ∫⁻ x, (∫⁻ u, k u ∂μ) ^ (p / q) *
              ∫⁻ u, k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p ∂μ ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact hilbertIntegral_pointwise_holder_bound hp hg hx
      _ = (∫⁻ u, k u ∂μ) ^ (p / q) *
            ∫⁻ x, ∫⁻ u, k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p ∂μ ∂μ := by
            rw [lintegral_const_mul _
              (Measurable.lintegral_prod_right' (f := fun p_xu : ℝ × ℝ ↦
                k p_xu.2 * ENNReal.ofReal p_xu.2 * ‖g (p_xu.2 * p_xu.1)‖ₑ ^ p)
                (by fun_prop))]
      _ = (∫⁻ u, k u ∂μ) ^ (p / q) *
            ∫⁻ u, ∫⁻ x, k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p ∂μ ∂μ := by
            rw [lintegral_lintegral_swap
              (f := fun x u ↦ k u * ENNReal.ofReal u * ‖g (u * x)‖ₑ ^ p) (by fun_prop)]
      _ = (∫⁻ u, k u ∂μ) ^ (p / q) * ∫⁻ u, k u * (∫⁻ z, ‖g z‖ₑ ^ p ∂μ) ∂μ := by
            congr 1
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 < u := hu
            have hswap_mul (x : ℝ) : ‖g (u * x)‖ₑ ^ p = ‖g (x * u)‖ₑ ^ p := by rw [mul_comm]
            simp_rw [hswap_mul, mul_assoc]
            rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
              ← lintegral_Ioi_scale hu0 (h := fun z ↦ ‖g z‖ₑ ^ p) (by fun_prop)]
      _ = (∫⁻ u, k u ∂μ) ^ (p / q) * ((∫⁻ u, k u ∂μ) * ∫⁻ z, ‖g z‖ₑ ^ p ∂μ) := by
            rw [lintegral_mul_const _ hk_meas]
      _ = (∫⁻ u, k u ∂μ) ^ p * ∫⁻ z, ‖g z‖ₑ ^ p ∂μ := by
            rw [← mul_assoc]
            congr 1
            conv_rhs => rw [← hpq_div]
            rw [ENNReal.rpow_add_of_nonneg _ _ (div_nonneg hp0.le hq_pos.le) zero_le_one,
              ENNReal.rpow_one]
  refine (ENNReal.rpow_le_rpow hint_bound (one_div_nonneg.mpr hp0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end HilbertIntegral

end MeasureTheory
