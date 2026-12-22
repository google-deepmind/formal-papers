module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Convex Chord Interpolation and Generalized Kantorovich Constants

For real power functions and positive power-convex profiles on intervals, this module develops:

1. **Power-convex chord interpolation**: for $t \in (0, 1)$, convexity of $s \mapsto s^{1/t}$ on
   $[0, \infty)$ yields the two-step interpolation
   $$f(u x + v y) \le \bigl(u f(x)^t + v f(y)^t\bigr)^{1/t} \le u f(x) + v f(y)$$
   whenever $f \ge 0$ and $f^t$ is convex on $J$, implying convexity of $f$ itself, together with
   convexity of $x \mapsto x^p$ on $(0, \infty)$ and $[m, M] \subseteq (0, \infty)$ for
   $p \in (-\infty, 0] \cup [1, \infty)$.
2. **Secant chord parameters and generalized Kantorovich constants**: the secant slope
   `PaperLib.Real.secantSlope`, secant intercept `PaperLib.Real.secantIntercept`, affine-convex
   chord identity, interval power-secant bounds on $[m, M]$, multiplicative Kantorovich constant
   `PaperLib.Real.kantorovichConstant` $K(m, M, r)$, and additive Kantorovich difference constant
   `PaperLib.Real.kantorovichDiffConstant` $C(m, M, r)$.
3. **Closed-form specializations, strict bounds, and exact supremum characterizations**:
   $K(m, M, -1) = K(m, M, 2) = (M + m)^2 / (4 M m)$, $C(m, M, 2) = (M - m)^2 / 4$, strict bounds
   $1 < K(m, M, r)$ and $0 < C(m, M, r)$ for $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
   and the exact interval suprema realizing $K(m, M, r)$, $0$, and $C(m, M, r)$.

## Main declarations

* `PaperLib.Real.rpow_inv_chord_le`, `PaperLib.Real.apply_le_rpow_inv_chord`,
  `PaperLib.ConvexOn.of_rpow_convexOn`, `PaperLib.Real.convexOn_rpow_Ioi`,
  `PaperLib.Real.convexOn_rpow_Icc`, `PaperLib.Real.convexOn_rpow_rpow_Ioi`,
  `PaperLib.Real.convexOn_rpow_rpow_Icc`: power-convex chord interpolation and ray/interval power
  convexity.
* `PaperLib.Real.secantSlope`, `PaperLib.Real.secantIntercept`,
  `PaperLib.Real.secantSlope_mul_add_secantIntercept`,
  `PaperLib.Real.apply_le_rpow_inv_secant_Icc`, `PaperLib.Real.kantorovichConstant`,
  `PaperLib.Real.kantorovichDiffConstant`: secant chord parameters and generalized Kantorovich
  constants.
* `PaperLib.Real.kantorovichConstant_neg_one`, `PaperLib.Real.kantorovichConstant_two`,
  `PaperLib.Real.kantorovichDiffConstant_two`, `PaperLib.Real.one_lt_kantorovichConstant`,
  `PaperLib.Real.kantorovichConstant_pos`, `PaperLib.Real.kantorovichDiffConstant_pos`,
  `PaperLib.Real.secant_div_rpow_le_kantorovichConstant`,
  `PaperLib.Real.secant_le_kantorovichConstant_mul_rpow`,
  `PaperLib.Real.secant_sub_rpow_le_kantorovichDiffConstant`,
  `PaperLib.Real.sSup_secant_div_rpow_eq_kantorovichConstant`,
  `PaperLib.Real.sSup_chord_div_rpow_eq_kantorovichConstant`,
  `PaperLib.Real.sSup_secant_sub_kantorovichConstant_rpow`,
  `PaperLib.Real.sSup_secant_sub_rpow_eq_kantorovichDiffConstant`,
  `PaperLib.Real.sSup_chord_sub_rpow_eq_kantorovichDiffConstant`: closed-form values, positivity,
  and supremum characterizations.

## References

* Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, Mohsen Shah Hosseini, *On Reversing
  Operator Choi-Davis-Jensen inequality*, arXiv:2104.02350 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Real Set

namespace PaperLib

/-! ### Power-convex chord interpolation and power convexity on positive rays -/

namespace Real

/-- For $0 < t < 1$, nonnegative $a, b \ge 0$, and convex weights $u, v \ge 0$ with $u + v = 1$,
convexity of $s \mapsto s^{1/t}$ on $[0, \infty)$ gives $(u a^t + v b^t)^{1/t} \le u a + v b$. -/
theorem rpow_inv_chord_le {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * a ^ t + v * b ^ t) ^ (1 / t) ≤ u * a + v * b := by
  have h1t : 1 ≤ 1 / t := ((one_lt_div ht₀).mpr ht₁).le
  have hconv := (convexOn_rpow h1t).2 (mem_Ici.mpr (rpow_nonneg ha t))
    (mem_Ici.mpr (rpow_nonneg hb t)) hu hv huv
  have ha_id : (a ^ t) ^ (1 / t) = a := by
    rw [← rpow_mul ha, mul_one_div_cancel ht₀.ne', rpow_one]
  have hb_id : (b ^ t) ^ (1 / t) = b := by
    rw [← rpow_mul hb, mul_one_div_cancel ht₀.ne', rpow_one]
  simpa only [smul_eq_mul, ha_id, hb_id] using hconv

/-- Two-step power-convex chord interpolation: if $t \in (0, 1)$, $f \ge 0$ on $J$, and $f^t$ is
convex on $J$, then for all $x, y \in J$ and convex weights $u, v \ge 0$ with $u + v = 1$,
$f(u x + v y) \le (u f(x)^t + v f(y)^t)^{1/t} \le u f(x) + v f(y)$. -/
theorem apply_le_rpow_inv_chord {f : ℝ → ℝ} {J : Set ℝ} {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hf : ∀ x ∈ J, 0 ≤ f x) (hft : ConvexOn ℝ J (fun x ↦ f x ^ t))
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    f (u * x + v * y) ≤ (u * f x ^ t + v * f y ^ t) ^ (1 / t) ∧
      (u * f x ^ t + v * f y ^ t) ^ (1 / t) ≤ u * f x + v * f y := by
  have hmem : u * x + v * y ∈ J := by simpa only [smul_eq_mul] using hft.1 hx hy hu hv huv
  have hfxy : 0 ≤ f (u * x + v * y) := hf _ hmem
  have hstep1 : f (u * x + v * y) ^ t ≤ u * f x ^ t + v * f y ^ t := by
    simpa only [smul_eq_mul] using hft.2 hx hy hu hv huv
  refine ⟨?_, rpow_inv_chord_le ht.1 ht.2 (hf x hx) (hf y hy) hu hv huv⟩
  calc f (u * x + v * y)
      = (f (u * x + v * y) ^ t) ^ (1 / t) := by
          rw [← rpow_mul hfxy, mul_one_div_cancel ht.1.ne', rpow_one]
    _ ≤ (u * f x ^ t + v * f y ^ t) ^ (1 / t) :=
          rpow_le_rpow (rpow_nonneg hfxy t) hstep1 (one_div_nonneg.mpr ht.1.le)

/-- Real power $x \mapsto x^p$ is convex on $(0, \infty)$ whenever $1 \le p$ or $p \le 0$. -/
theorem convexOn_rpow_Ioi {p : ℝ} (hp : 1 ≤ p ∨ p ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ p) := by
  rcases hp with hp | hp
  · exact (convexOn_rpow hp).subset Ioi_subset_Ici_self (convex_Ioi 0)
  · refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
      (fun x hx ↦ (differentiableAt_rpow_const_of_ne p hx.ne').differentiableWithinAt) ?_ ?_
    · rw [deriv_rpow_const']
      exact (differentiableOn_const p).mul
        (fun x hx ↦ (differentiableAt_rpow_const_of_ne (p - 1) hx.ne').differentiableWithinAt)
    · intro x hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, deriv_rpow_const' p, deriv_const_mul_field, deriv_rpow_const' (p - 1)]
      have hpp1 : 0 ≤ p * (p - 1) := mul_nonneg_of_nonpos_of_nonpos hp (by linarith)
      rw [← mul_assoc]
      exact mul_nonneg hpp1 (rpow_nonneg hx.le _)

/-- Real power $x \mapsto x^p$ is convex on $[m, M]$ whenever $0 < m$ and $1 \le p$ or $p \le 0$. -/
theorem convexOn_rpow_Icc {m M p : ℝ} (hm : 0 < m) (hp : 1 ≤ p ∨ p ≤ 0) :
    ConvexOn ℝ (Icc m M) (fun x : ℝ ↦ x ^ p) :=
  (convexOn_rpow_Ioi hp).subset (fun _ hx ↦ hm.trans_le hx.1) (convex_Icc m M)

/-- Iterated real power $x \mapsto (x^r)^t$ is convex on $(0, \infty)$ whenever $0 < t$ and
$1 / t \le r$ or $r \le 0$. -/
theorem convexOn_rpow_rpow_Ioi {r t : ℝ} (ht : 0 < t) (hr : 1 / t ≤ r ∨ r ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ (x ^ r) ^ t) := by
  have hrt : 1 ≤ r * t ∨ r * t ≤ 0 := by
    rcases hr with hr | hr
    · left
      calc (1 : ℝ) = (1 / t) * t := (one_div_mul_cancel ht.ne').symm
        _ ≤ r * t := mul_le_mul_of_nonneg_right hr ht.le
    · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg hr ht.le)
  exact (convexOn_rpow_Ioi hrt).congr fun x hx ↦ rpow_mul hx.le r t

/-- Iterated real power $x \mapsto (x^r)^t$ is convex on $[m, M]$ whenever $0 < m$, $0 < t$, and
$1 / t \le r$ or $r \le 0$. -/
theorem convexOn_rpow_rpow_Icc {m M r t : ℝ} (hm : 0 < m) (ht : 0 < t) (hr : 1 / t ≤ r ∨ r ≤ 0) :
    ConvexOn ℝ (Icc m M) (fun x : ℝ ↦ (x ^ r) ^ t) :=
  (convexOn_rpow_rpow_Ioi ht hr).subset (fun _ hx ↦ hm.trans_le hx.1) (convex_Icc m M)

end Real

/-- If $f \ge 0$ on $J$ and $f^t$ is convex on $J$ for some $t \in (0, 1)$, then $f$ is convex on
$J$. -/
theorem ConvexOn.of_rpow_convexOn {J : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hft : ConvexOn ℝ J (fun x ↦ f x ^ t)) (ht : t ∈ Ioo 0 1) (hf : ∀ x ∈ J, 0 ≤ f x) :
    ConvexOn ℝ J f := by
  refine ⟨hft.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simpa only [smul_eq_mul] using
    (Real.apply_le_rpow_inv_chord ht hf hft hx hy hu hv huv).1.trans
      (Real.apply_le_rpow_inv_chord ht hf hft hx hy hu hv huv).2

namespace Real

/-! ### Secant chord parameters and generalized Kantorovich constants -/

/-- Secant slope $a_f = (f(M) - f(m)) / (M - m)$ of $f : \mathbb{R} \to \mathbb{R}$ across the
endpoints $m, M$. -/
def secantSlope (f : ℝ → ℝ) (m M : ℝ) : ℝ :=
  (f M - f m) / (M - m)

/-- Definitional unfolding of `PaperLib.Real.secantSlope`. -/
theorem secantSlope_def (f : ℝ → ℝ) (m M : ℝ) :
    secantSlope f m M = (f M - f m) / (M - m) := by
  rfl

/-- Secant intercept $b_f = (M f(m) - m f(M)) / (M - m)$ of $f : \mathbb{R} \to \mathbb{R}$ across
the endpoints $m, M$. -/
def secantIntercept (f : ℝ → ℝ) (m M : ℝ) : ℝ :=
  (M * f m - m * f M) / (M - m)

/-- Definitional unfolding of `PaperLib.Real.secantIntercept`. -/
theorem secantIntercept_def (f : ℝ → ℝ) (m M : ℝ) :
    secantIntercept f m M = (M * f m - m * f M) / (M - m) := by
  rfl

/-- Degenerate diagonal evaluation of `PaperLib.Real.secantSlope` at $M = m$. -/
@[simp, grind =]
theorem secantSlope_self (f : ℝ → ℝ) (m : ℝ) : secantSlope f m m = 0 := by
  simp [secantSlope_def]

/-- Degenerate diagonal evaluation of `PaperLib.Real.secantIntercept` at $M = m$. -/
@[simp, grind =]
theorem secantIntercept_self (f : ℝ → ℝ) (m : ℝ) : secantIntercept f m m = 0 := by
  simp [secantIntercept_def]

/-- Symmetry of `PaperLib.Real.secantSlope` under swapping the endpoints $m$ and $M$. -/
theorem secantSlope_comm (f : ℝ → ℝ) (m M : ℝ) :
    secantSlope f M m = secantSlope f m M := by
  rw [secantSlope_def, secantSlope_def, show f m - f M = -(f M - f m) by ring,
    show m - M = -(M - m) by ring, neg_div_neg_eq]

/-- Symmetry of `PaperLib.Real.secantIntercept` under swapping the endpoints $m$ and $M$. -/
theorem secantIntercept_comm (f : ℝ → ℝ) (m M : ℝ) :
    secantIntercept f M m = secantIntercept f m M := by
  rw [secantIntercept_def, secantIntercept_def,
    show m * f M - M * f m = -(M * f m - m * f M) by ring,
    show m - M = -(M - m) by ring, neg_div_neg_eq]

/-- Convex-combination identity rewriting the affine secant chord $a_f s + b_f$ as
$\frac{M - s}{M - m} f(m) + \frac{s - m}{M - m} f(M)$. -/
theorem secantSlope_mul_add_secantIntercept (f : ℝ → ℝ) (m M s : ℝ) :
    secantSlope f m M * s + secantIntercept f m M =
      ((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M := by
  simp only [secantSlope_def, secantIntercept_def, div_eq_mul_inv]
  ring

/-- Left-endpoint evaluation of the affine secant chord: $a_f m + b_f = f(m)$ when $m \ne M$. -/
@[simp, grind =]
theorem secantSlope_mul_left_add_secantIntercept (f : ℝ → ℝ) {m M : ℝ} (hne : m ≠ M) :
    secantSlope f m M * m + secantIntercept f m M = f m := by
  have hsub : M - m ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [secantSlope_mul_add_secantIntercept, sub_self, zero_div, zero_mul, add_zero,
    div_self hsub, one_mul]

/-- Right-endpoint evaluation of the affine secant chord: $a_f M + b_f = f(M)$ when $m \ne M$. -/
@[simp, grind =]
theorem secantSlope_mul_right_add_secantIntercept (f : ℝ → ℝ) {m M : ℝ} (hne : m ≠ M) :
    secantSlope f m M * M + secantIntercept f m M = f M := by
  have hsub : M - m ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [secantSlope_mul_add_secantIntercept, sub_self, zero_div, zero_mul, zero_add,
    div_self hsub, one_mul]

/-- Interval power-convex secant bound on $[m, M]$ ($m < M$): if $t \in (0, 1)$, $f \ge 0$ on
$[m, M]$, and $f^t$ is convex on $[m, M]$, then for all $s \in [m, M]$,
$f(s) \le \bigl(\frac{M - s}{M - m} f(m)^t + \frac{s - m}{M - m} f(M)^t\bigr)^{1/t}
\le a_f s + b_f$. -/
theorem apply_le_rpow_inv_secant_Icc {f : ℝ → ℝ} {m M t : ℝ} (hmM : m < M) (ht : t ∈ Ioo 0 1)
    (hf : ∀ x ∈ Icc m M, 0 ≤ f x) (hft : ConvexOn ℝ (Icc m M) (fun x ↦ f x ^ t))
    {s : ℝ} (hs : s ∈ Icc m M) :
    f s ≤ (((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t) ^ (1 / t) ∧
      (((M - s) / (M - m)) * f m ^ t + ((s - m) / (M - m)) * f M ^ t) ^ (1 / t) ≤
        secantSlope f m M * s + secantIntercept f m M := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  have hu : 0 ≤ (M - s) / (M - m) := div_nonneg (sub_nonneg.mpr hs.2) hMm.le
  have hv : 0 ≤ (s - m) / (M - m) := div_nonneg (sub_nonneg.mpr hs.1) hMm.le
  have huv : (M - s) / (M - m) + (s - m) / (M - m) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hMm.ne']
  have hs_eq : ((M - s) / (M - m)) * m + ((s - m) / (M - m)) * M = s := by
    field_simp [hMm.ne']; ring
  obtain ⟨h1, h2⟩ := apply_le_rpow_inv_chord ht hf hft (left_mem_Icc.mpr hmM.le)
    (right_mem_Icc.mpr hmM.le) hu hv huv
  rw [hs_eq] at h1
  rw [← secantSlope_mul_add_secantIntercept f m M s] at h2
  exact ⟨h1, h2⟩

/-- Generalized multiplicative Kantorovich constant
$$K(m, M, r) = \frac{m M^r - M m^r}{(r - 1)(M - m)}
  \left(\frac{r - 1}{r} \frac{M^r - m^r}{m M^r - M m^r}\right)^r.$$ -/
@[pp_nodot]
def kantorovichConstant (m M r : ℝ) : ℝ :=
  ((m * M ^ r - M * m ^ r) / ((r - 1) * (M - m))) *
    (((r - 1) / r) * ((M ^ r - m ^ r) / (m * M ^ r - M * m ^ r))) ^ r

/-- Definitional unfolding of `PaperLib.Real.kantorovichConstant`. -/
theorem kantorovichConstant_def (m M r : ℝ) :
    kantorovichConstant m M r =
      ((m * M ^ r - M * m ^ r) / ((r - 1) * (M - m))) *
        (((r - 1) / r) * ((M ^ r - m ^ r) / (m * M ^ r - M * m ^ r))) ^ r := by
  rfl

/-- Generalized additive Kantorovich difference constant
$$C(m, M, r) = \frac{M m^r - m M^r}{M - m}
  + (r - 1)\left(\frac{M^r - m^r}{r(M - m)}\right)^{r/(r - 1)}.$$ -/
@[pp_nodot]
def kantorovichDiffConstant (m M r : ℝ) : ℝ :=
  (M * m ^ r - m * M ^ r) / (M - m) +
    (r - 1) * ((M ^ r - m ^ r) / (r * (M - m))) ^ (r / (r - 1))

/-- Definitional unfolding of `PaperLib.Real.kantorovichDiffConstant`. -/
theorem kantorovichDiffConstant_def (m M r : ℝ) :
    kantorovichDiffConstant m M r =
      (M * m ^ r - m * M ^ r) / (M - m) +
        (r - 1) * ((M ^ r - m ^ r) / (r * (M - m))) ^ (r / (r - 1)) := by
  rfl

/-! ### Closed-form specializations, strict bounds, and supremum characterizations -/

/-- Classical specialization $K(m, M, -1) = (M + m)^2 / (4 M m)$ for $0 < m < M$. -/
theorem kantorovichConstant_neg_one {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    kantorovichConstant m M (-1) = (M + m) ^ 2 / (4 * M * m) := by
  have hM : 0 < M := hm.trans hmM
  have hMm : M - m ≠ 0 := (sub_pos.mpr hmM).ne'
  have hadd : M + m ≠ 0 := (add_pos hM hm).ne'
  have hd1 : m * M⁻¹ - M * m⁻¹ = -(M - m) * (M + m) / (M * m) := by
    field_simp [hm.ne', hM.ne']; ring
  have hd2 : M⁻¹ - m⁻¹ = -(M - m) / (M * m) := by
    field_simp [hm.ne', hM.ne']; ring
  rw [kantorovichConstant_def, rpow_neg_one, rpow_neg_one, rpow_neg_one, hd1, hd2]
  field_simp [hm.ne', hM.ne', hMm, hadd]
  ring

/-- Classical quadratic specialization $K(m, M, 2) = (M + m)^2 / (4 M m)$ for $0 < m < M$. -/
theorem kantorovichConstant_two {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    kantorovichConstant m M 2 = (M + m) ^ 2 / (4 * M * m) := by
  have hM : 0 < M := hm.trans hmM
  have hMm : M - m ≠ 0 := (sub_pos.mpr hmM).ne'
  have hnum : m * M ^ 2 - M * m ^ 2 ≠ 0 := by
    have hfac : m * M ^ 2 - M * m ^ 2 = m * M * (M - m) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hm.ne' hM.ne') hMm
  rw [kantorovichConstant_def, rpow_two, rpow_two, rpow_two]
  field_simp [hm.ne', hM.ne', hMm, hnum]
  ring

/-- Quadratic specialization $C(m, M, 2) = (M - m)^2 / 4$ for $m < M$. -/
theorem kantorovichDiffConstant_two {m M : ℝ} (hmM : m < M) :
    kantorovichDiffConstant m M 2 = (M - m) ^ 2 / 4 := by
  have hMm : M - m ≠ 0 := (sub_pos.mpr hmM).ne'
  rw [kantorovichDiffConstant_def, show (2 : ℝ) / (2 - 1) = 2 by norm_num, rpow_two, rpow_two,
    rpow_two]
  field_simp [hMm]
  ring

/-- Unimodal maximum helper on $[a, b]$: if $\varphi$ is continuous on $[a, b]$ and has positive
derivative on $(a, c)$ and negative derivative on $(c, b)$ at some $c \in (a, b)$, then $\varphi$
attains its global maximum over $[a, b]$ at $c$, strictly exceeding $\varphi(a)$, with
$\sup (\varphi '' [a, b]) = \varphi(c)$. -/
private lemma unimodal_max_on_Icc {φ φ' : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s)
    (hpos : ∀ s ∈ Ioo a c, 0 < φ' s) (hneg : ∀ s ∈ Ioo c b, φ' s < 0) :
    φ a < φ c ∧ (∀ s ∈ Icc a b, φ s ≤ φ c) ∧ sSup (φ '' Icc a b) = φ c := by
  have hmono : StrictMonoOn φ (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a c)
      (hcont.mono (Icc_subset_Icc_right hcb.le)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hderiv s ⟨ hs.1, hs.2.trans hcb ⟩).deriv]
    exact hpos s hs
  have hanti : StrictAntiOn φ (Icc c b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c b)
      (hcont.mono (Icc_subset_Icc_left hac.le)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hderiv s ⟨ hac.trans hs.1, hs.2 ⟩).deriv]
    exact hneg s hs
  have hlt : φ a < φ c := hmono (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
  have hbound : ∀ s ∈ Icc a b, φ s ≤ φ c := by
    intro s hs
    rcases le_total s c with hsc | hcs
    · exact hmono.monotoneOn ⟨hs.1, hsc⟩ (right_mem_Icc.mpr hac.le) hsc
    · exact hanti.antitoneOn (left_mem_Icc.mpr hcb.le) ⟨hcs, hs.2⟩ hcs
  have hc_mem : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have hgreat : IsGreatest (φ '' Icc a b) (φ c) :=
    ⟨⟨c, hc_mem, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs⟩
  exact ⟨hlt, hbound, hgreat.isLUB.sSup_eq⟩

private lemma one_sub_mul_secantSlope_rpow_neg {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) : (1 - r) * secantSlope (· ^ r) m M < 0 := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  rw [secantSlope_def]
  rcases hr with hr | hr
  · have hpow : m ^ r < M ^ r := rpow_lt_rpow hm.le hmM (zero_lt_one.trans hr)
    exact mul_neg_of_neg_of_pos (by linarith) (div_pos (sub_pos.mpr hpow) hMm)
  · have hpow : M ^ r < m ^ r := rpow_lt_rpow_of_neg hm hmM hr
    exact mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos (sub_neg.mpr hpow) hMm)

/-- Core calculus characterization of the secant-to-power ratio on $[m, M]$: there is an interior
maximizer $s_0 \in (m, M)$ attaining `kantorovichConstant m M r`, strictly above the endpoint value
$1$. -/
private lemma exists_max_secant_div_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    let g := fun s : ℝ ↦ (secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M) / s ^ r
    1 < kantorovichConstant m M r ∧
      (∃ s₀ ∈ Icc m M, g s₀ = kantorovichConstant m M r) ∧
      (∀ s ∈ Icc m M, g s ≤ kantorovichConstant m M r) ∧
      sSup (g '' Icc m M) = kantorovichConstant m M r := by
  intro g
  have hM : 0 < M := hm.trans hmM
  have hMm : M - m ≠ 0 := (sub_pos.mpr hmM).ne'
  have hr0 : r ≠ 0 := by rcases hr with hr | hr <;> linarith
  have hr1 : r - 1 ≠ 0 := by rcases hr with hr | hr <;> linarith
  set A₀ := secantIntercept (· ^ r) m M
  set B₀ := secantSlope (· ^ r) m M
  have hslope_neg : (1 - r) * B₀ < 0 := one_sub_mul_secantSlope_rpow_neg hm hmM hr
  have hg_eq : ∀ {s : ℝ}, 0 < s → g s = (B₀ * s + A₀) * s ^ (-r) := by
    intro s hs
    simp only [g, A₀, B₀, div_eq_mul_inv, rpow_neg hs.le]
  have hderiv_pos : ∀ {s : ℝ}, 0 < s →
      HasDerivAt g (s ^ (-r - 1) * ((1 - r) * B₀ * s - r * A₀)) s := by
    intro s hs
    have hev : g =ᶠ[nhds s] fun x ↦ (B₀ * x + A₀) * x ^ (-r) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ hg_eq hx
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun x ↦ B₀ * x + A₀) B₀ s := by
      simpa using ((hasDerivAt_id s).const_mul B₀).add_const A₀
    have h2 : HasDerivAt (fun x ↦ x ^ (-r)) (-r * s ^ (-r - 1)) s :=
      hasDerivAt_rpow_const (Or.inl hs.ne')
    convert h1.mul h2 using 1
    have hpow : s ^ (-r) = s * s ^ (-r - 1) := by
      calc s ^ (-r) = s ^ (1 + (-r - 1)) := by ring_nf
        _ = s ^ (1 : ℝ) * s ^ (-r - 1) := rpow_add hs 1 (-r - 1)
        _ = s * s ^ (-r - 1) := by rw [rpow_one]
    rw [hpow]
    ring
  have hg_cont : ContinuousOn g (Icc m M) := fun s hs ↦
    (hderiv_pos (hm.trans_le hs.1)).continuousAt.continuousWithinAt
  have hgm : g m = 1 := by
    simp only [g, secantSlope_mul_left_add_secantIntercept (· ^ r) hmM.ne,
      div_self (rpow_pos_of_pos hm r).ne']
  have hgM : g M = 1 := by
    simp only [g, secantSlope_mul_right_add_secantIntercept (· ^ r) hmM.ne,
      div_self (rpow_pos_of_pos hM r).ne']
  obtain ⟨s₀, hs₀, hcrit⟩ := exists_hasDerivAt_eq_zero hmM hg_cont (hgm.trans hgM.symm)
    fun s hs ↦ hderiv_pos (hm.trans hs.1)
  have hs₀_pos : 0 < s₀ := hm.trans hs₀.1
  have hlin : (1 - r) * B₀ * s₀ - r * A₀ = 0 :=
    (mul_eq_zero.mp hcrit).resolve_left (rpow_pos_of_pos hs₀_pos (-r - 1)).ne'
  have hnum_ne : m * M ^ r - M * m ^ r ≠ 0 := by
    intro hzero
    have hA₀ : A₀ = 0 := by
      rw [show A₀ = (M * m ^ r - m * M ^ r) / (M - m) from rfl,
        show M * m ^ r - m * M ^ r = -(m * M ^ r - M * m ^ r) by ring, hzero, neg_zero, zero_div]
    rw [hA₀, mul_zero, sub_zero] at hlin
    exact absurd hlin (mul_ne_zero hslope_neg.ne hs₀_pos.ne')
  have hB₀s₀ : B₀ * s₀ + A₀ = (m * M ^ r - M * m ^ r) / ((r - 1) * (M - m)) := by
    have hBs : (r - 1) * (B₀ * s₀ + A₀) = -A₀ := by linarith
    have hdiv : B₀ * s₀ + A₀ = -A₀ / (r - 1) := by
      rw [← hBs, mul_div_cancel_left₀ _ hr1]
    rw [hdiv, show A₀ = (M * m ^ r - m * M ^ r) / (M - m) from rfl]
    field_simp [hr1, hMm]
    ring
  have hs₀_inv : s₀⁻¹ = ((r - 1) / r) * ((M ^ r - m ^ r) / (m * M ^ r - M * m ^ r)) := by
    have hrel : s₀ * ((r - 1) * (M ^ r - m ^ r)) = r * (m * M ^ r - M * m ^ r) := by
      have h1 : (r - 1) * B₀ * s₀ = -r * A₀ := by linarith
      have h2 : ((r - 1) * B₀ * s₀) * (M - m) = (-r * A₀) * (M - m) :=
        congrArg (· * (M - m)) h1
      rw [show B₀ = (M ^ r - m ^ r) / (M - m) from rfl,
        show A₀ = (M * m ^ r - m * M ^ r) / (M - m) from rfl] at h2
      calc s₀ * ((r - 1) * (M ^ r - m ^ r))
          = (r - 1) * ((M ^ r - m ^ r) / (M - m)) * s₀ * (M - m) := by field_simp [hMm]
        _ = -r * ((M * m ^ r - m * M ^ r) / (M - m)) * (M - m) := h2
        _ = r * (m * M ^ r - M * m ^ r) := by field_simp [hMm]; ring
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr0 hnum_ne), ← hrel,
      inv_mul_cancel_left₀ hs₀_pos.ne']
  have hgs₀ : g s₀ = kantorovichConstant m M r := by
    rw [kantorovichConstant_def, ← hB₀s₀, ← hs₀_inv, inv_rpow hs₀_pos.le, ← div_eq_mul_inv]
  have hfac : ∀ s, (1 - r) * B₀ * s - r * A₀ = ((1 - r) * B₀) * (s - s₀) := fun s ↦ by linarith
  obtain ⟨hlt, hbound, hsup⟩ := unimodal_max_on_Icc hs₀.1 hs₀.2 hg_cont
    (fun s hs ↦ hderiv_pos (hm.trans hs.1))
    (fun s hs ↦ by
      rw [hfac]
      exact mul_pos (rpow_pos_of_pos (hm.trans hs.1) _)
        (mul_pos_of_neg_of_neg hslope_neg (sub_neg.mpr hs.2)))
    (fun s hs ↦ by
      rw [hfac]
      exact mul_neg_of_pos_of_neg (rpow_pos_of_pos (hs₀_pos.trans hs.1) _)
        (mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hs.1)))
  rw [hgm, hgs₀] at hlt
  rw [hgs₀] at hbound hsup
  exact ⟨hlt, ⟨s₀, ⟨hs₀.1.le, hs₀.2.le⟩, hgs₀⟩, hbound, hsup⟩

/-- For $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$, the generalized Kantorovich constant
satisfies $1 < K(m, M, r)$. -/
theorem one_lt_kantorovichConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) : 1 < kantorovichConstant m M r :=
  (exists_max_secant_div_rpow hm hmM hr).1

/-- For $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$, the generalized Kantorovich constant
is strictly positive: $0 < K(m, M, r)$. -/
theorem kantorovichConstant_pos {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) : 0 < kantorovichConstant m M r :=
  zero_lt_one.trans (one_lt_kantorovichConstant hm hmM hr)

/-- Pointwise ratio bound on $[m, M]$: for $0 < m < M$, $r \in (-\infty, 0) \cup (1, \infty)$, and
$s \in [m, M]$, the secant-to-power ratio satisfies $(a_{x^r} s + b_{x^r}) / s^r \le K(m, M, r)$. -/
theorem secant_div_rpow_le_kantorovichConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) {s : ℝ} (hs : s ∈ Icc m M) :
    (secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M) / s ^ r ≤
      kantorovichConstant m M r :=
  (exists_max_secant_div_rpow hm hmM hr).2.2.1 s hs

/-- Pointwise multiplicative Kantorovich secant bound on $[m, M]$: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, and $s \in [m, M]$,
$a_{x^r} s + b_{x^r} \le K(m, M, r) s^r$. -/
theorem secant_le_kantorovichConstant_mul_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) {s : ℝ} (hs : s ∈ Icc m M) :
    secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M ≤
      kantorovichConstant m M r * s ^ r :=
  (div_le_iff₀ (rpow_pos_of_pos (hm.trans_le hs.1) r)).mp
    (secant_div_rpow_le_kantorovichConstant hm hmM hr hs)

/-- Exact supremum characterization of `PaperLib.Real.kantorovichConstant` on $[m, M]$: for
$0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
$$\sup_{s \in [m, M]} \frac{a_{x^r} s + b_{x^r}}{s^r} = K(m, M, r).$$ -/
theorem sSup_secant_div_rpow_eq_kantorovichConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    sSup ((fun s : ℝ ↦
      (secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M) / s ^ r) '' Icc m M) =
      kantorovichConstant m M r :=
  (exists_max_secant_div_rpow hm hmM hr).2.2.2

/-- Convex-weight supremum characterization of `PaperLib.Real.kantorovichConstant` on $[m, M]$:
for $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
$$\sup_{s \in [m, M]} \frac{\frac{M - s}{M - m} m^r + \frac{s - m}{M - m} M^r}{s^r}
  = K(m, M, r).$$ -/
theorem sSup_chord_div_rpow_eq_kantorovichConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    sSup ((fun s : ℝ ↦
      (((M - s) / (M - m)) * m ^ r + ((s - m) / (M - m)) * M ^ r) / s ^ r) '' Icc m M) =
      kantorovichConstant m M r := by
  simp_rw [← secantSlope_mul_add_secantIntercept (· ^ r) m M]
  exact sSup_secant_div_rpow_eq_kantorovichConstant hm hmM hr

/-- Zero-supremum characterization of `PaperLib.Real.kantorovichConstant` on $[m, M]$: for
$0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
$$\sup_{s \in [m, M]} \bigl(a_{x^r} s + b_{x^r} - K(m, M, r) s^r\bigr) = 0.$$ -/
theorem sSup_secant_sub_kantorovichConstant_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    sSup ((fun s : ℝ ↦ secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M -
      kantorovichConstant m M r * s ^ r) '' Icc m M) = 0 := by
  obtain ⟨_, ⟨s₀, hs₀, hs₀_eq⟩, _, _⟩ := exists_max_secant_div_rpow hm hmM hr
  set φ := fun s : ℝ ↦ secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M -
    kantorovichConstant m M r * s ^ r
  have hφ₀ : φ s₀ = 0 := by
    have hpos : 0 < s₀ ^ r := rpow_pos_of_pos (hm.trans_le hs₀.1) r
    have hmul : secantSlope (· ^ r) m M * s₀ + secantIntercept (· ^ r) m M =
        kantorovichConstant m M r * s₀ ^ r := (div_eq_iff hpos.ne').mp hs₀_eq
    exact sub_eq_zero.mpr hmul
  have hgreat : IsGreatest (φ '' Icc m M) 0 := by
    refine ⟨⟨s₀, hs₀, hφ₀⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact sub_nonpos.mpr (secant_le_kantorovichConstant_mul_rpow hm hmM hr hs)
  exact hgreat.isLUB.sSup_eq

private lemma strictMonoOn_mul_rpow_sub_one {r : ℝ} (hr : 1 < r ∨ r < 0) :
    StrictMonoOn (fun s : ℝ ↦ r * s ^ (r - 1)) (Ioi 0) := by
  intro x hx y _ hxy
  rcases hr with hr | hr
  · exact mul_lt_mul_of_pos_left (rpow_lt_rpow hx.out.le hxy (sub_pos.mpr hr))
      (zero_lt_one.trans hr)
  · exact mul_lt_mul_of_neg_left (rpow_lt_rpow_of_neg hx.out hxy (by linarith)) hr

/-- Core calculus characterization of the secant-minus-power difference on $[m, M]$: there is an
interior maximizer $s_1 \in (m, M)$ attaining `kantorovichDiffConstant m M r`, strictly above the
endpoint value $0$. -/
private lemma exists_max_secant_sub_rpow {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    let h := fun s : ℝ ↦ secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M - s ^ r
    0 < kantorovichDiffConstant m M r ∧
      (∀ s ∈ Icc m M, h s ≤ kantorovichDiffConstant m M r) ∧
      sSup (h '' Icc m M) = kantorovichDiffConstant m M r := by
  intro h
  have hr0 : r ≠ 0 := by rcases hr with hr | hr <;> linarith
  have hr1 : r - 1 ≠ 0 := by rcases hr with hr | hr <;> linarith
  set A₀ := secantIntercept (· ^ r) m M
  set B₀ := secantSlope (· ^ r) m M
  have hderiv_pos : ∀ {s : ℝ}, 0 < s → HasDerivAt h (B₀ - r * s ^ (r - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x ↦ B₀ * x + A₀) B₀ s := by
      simpa using ((hasDerivAt_id s).const_mul B₀).add_const A₀
    exact h1.sub (hasDerivAt_rpow_const (Or.inl hs.ne'))
  have hh_cont : ContinuousOn h (Icc m M) := fun s hs ↦
    (hderiv_pos (hm.trans_le hs.1)).continuousAt.continuousWithinAt
  have hhm : h m = 0 := by
    simp only [h, secantSlope_mul_left_add_secantIntercept (· ^ r) hmM.ne, sub_self]
  have hhM : h M = 0 := by
    simp only [h, secantSlope_mul_right_add_secantIntercept (· ^ r) hmM.ne, sub_self]
  obtain ⟨s₁, hs₁, hcrit⟩ := exists_hasDerivAt_eq_zero hmM hh_cont (hhm.trans hhM.symm)
    fun s hs ↦ hderiv_pos (hm.trans hs.1)
  have hs₁_pos : 0 < s₁ := hm.trans hs₁.1
  have hB₀_eq : B₀ = r * s₁ ^ (r - 1) := sub_eq_zero.mp hcrit
  have hs₁_r1 : s₁ ^ (r - 1) = (M ^ r - m ^ r) / (r * (M - m)) := by
    have hdiv : s₁ ^ (r - 1) = B₀ / r := by rw [hB₀_eq, mul_div_cancel_left₀ _ hr0]
    rw [hdiv, show B₀ = (M ^ r - m ^ r) / (M - m) from rfl, div_div, mul_comm (M - m) r]
  have hs₁_r : ((M ^ r - m ^ r) / (r * (M - m))) ^ (r / (r - 1)) = s₁ ^ r := by
    rw [← hs₁_r1, ← rpow_mul hs₁_pos.le, mul_div_cancel₀ r hr1]
  have hB₀s₁ : B₀ * s₁ = r * s₁ ^ r := by
    calc B₀ * s₁ = r * (s₁ ^ (r - 1) * s₁) := by rw [hB₀_eq, mul_assoc]
      _ = r * (s₁ ^ (r - 1) * s₁ ^ (1 : ℝ)) := by rw [rpow_one]
      _ = r * s₁ ^ (r - 1 + 1) := by rw [← rpow_add hs₁_pos]
      _ = r * s₁ ^ r := by ring_nf
  have hhs₁ : h s₁ = kantorovichDiffConstant m M r := by
    simp only [h, kantorovichDiffConstant_def, hs₁_r]
    change B₀ * s₁ + A₀ - s₁ ^ r = A₀ + (r - 1) * s₁ ^ r
    rw [hB₀s₁]
    ring
  have hmono := strictMonoOn_mul_rpow_sub_one hr
  obtain ⟨hlt, hbound, hsup⟩ := unimodal_max_on_Icc hs₁.1 hs₁.2 hh_cont
    (fun s hs ↦ hderiv_pos (hm.trans hs.1))
    (fun s hs ↦ by
      rw [hB₀_eq]
      exact sub_pos.mpr (hmono (hm.trans hs.1) hs₁_pos hs.2))
    (fun s hs ↦ by
      rw [hB₀_eq]
      exact sub_neg.mpr (hmono hs₁_pos (hs₁_pos.trans hs.1) hs.1))
  rw [hhm, hhs₁] at hlt
  rw [hhs₁] at hbound hsup
  exact ⟨hlt, hbound, hsup⟩

/-- For $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$, the Kantorovich difference constant
is strictly positive: $0 < C(m, M, r)$. -/
theorem kantorovichDiffConstant_pos {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) : 0 < kantorovichDiffConstant m M r :=
  (exists_max_secant_sub_rpow hm hmM hr).1

/-- Pointwise additive Kantorovich difference bound on $[m, M]$: for $0 < m < M$,
$r \in (-\infty, 0) \cup (1, \infty)$, and $s \in [m, M]$,
$a_{x^r} s + b_{x^r} - s^r \le C(m, M, r)$. -/
theorem secant_sub_rpow_le_kantorovichDiffConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) {s : ℝ} (hs : s ∈ Icc m M) :
    secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M - s ^ r ≤
      kantorovichDiffConstant m M r :=
  (exists_max_secant_sub_rpow hm hmM hr).2.1 s hs

/-- Exact supremum characterization of `PaperLib.Real.kantorovichDiffConstant` on $[m, M]$: for
$0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
$$\sup_{s \in [m, M]} \bigl(a_{x^r} s + b_{x^r} - s^r\bigr) = C(m, M, r).$$ -/
theorem sSup_secant_sub_rpow_eq_kantorovichDiffConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    sSup ((fun s : ℝ ↦
      secantSlope (· ^ r) m M * s + secantIntercept (· ^ r) m M - s ^ r) '' Icc m M) =
      kantorovichDiffConstant m M r :=
  (exists_max_secant_sub_rpow hm hmM hr).2.2

/-- Convex-weight supremum characterization of `PaperLib.Real.kantorovichDiffConstant` on
$[m, M]$: for $0 < m < M$ and $r \in (-\infty, 0) \cup (1, \infty)$,
$$\sup_{s \in [m, M]} \left(\frac{M - s}{M - m} m^r + \frac{s - m}{M - m} M^r - s^r\right)
  = C(m, M, r).$$ -/
theorem sSup_chord_sub_rpow_eq_kantorovichDiffConstant {m M r : ℝ} (hm : 0 < m) (hmM : m < M)
    (hr : 1 < r ∨ r < 0) :
    sSup ((fun s : ℝ ↦
      ((M - s) / (M - m)) * m ^ r + ((s - m) / (M - m)) * M ^ r - s ^ r) '' Icc m M) =
      kantorovichDiffConstant m M r := by
  simp_rw [← secantSlope_mul_add_secantIntercept (· ^ r) m M]
  exact sSup_secant_sub_rpow_eq_kantorovichDiffConstant hm hmM hr

end Real

end PaperLib
