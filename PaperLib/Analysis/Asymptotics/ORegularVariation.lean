module

public import PaperLib.Analysis.Asymptotics.ORegular.Equivalences
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# O-Regular Variation, Almost Decreasing Functions, and Subexponential Densities

Develops three classical heavy-tailed function classes on $\mathbb{R}$ complementing Karamata's
regular variation theory (`PaperLib.Analysis.Asymptotics.RegularVariation`) and building on
`PaperLib.Analysis.Asymptotics.ORegular.Basic` and
`PaperLib.Analysis.Asymptotics.ORegular.Equivalences`:
1. **Almost decreasing functions** (`Asymptotics.IsAlmostDecreasing`, class $\mathcal{AD}$):
   non-negativity on $(0, \infty)$ with $f(x) \ge c \, f(y)$ for large $y \ge x > 0$, closure under
   scaling and asymptotic equivalence, and inclusion of measurable regularly varying functions of
   negative index via Potter's bound.
2. **O-regularly varying functions** (`Asymptotics.IsORegularlyVarying`, Avakumović–Karamata class
   $\mathcal{OR}$): factored onto `Asymptotics.HasFiniteORegularIndices` ($f(x) > 0$ eventually and
   $0 < f_*(\lambda) \le f^*(\lambda) < \infty$ for all $\lambda \ge 1$, equivalent to
   `Asymptotics.IsORegular` and `Asymptotics.IsORegularAllRatios` for Borel measurable functions),
   together with eventual two-sided ratio bounds, algebraic closure, and uniform ratio bounds for
   monotone functions.
3. **Subexponential densities** (`Asymptotics.IsSubexponentialDensity`, Klüppelberg's class
   $\mathcal{S}d$): integrable densities on $(0, \infty)$ satisfying long-tailed shift invariance
   $f(x + y) \sim f(x)$ and self-convolution asymptotics
   $\int_0^x f(x - z) f(z)\,dz \sim 2 f(x) \int_0^\infty f(z)\,dz$, together with Pareto and
   exponential separation witnesses.

## Main declarations

- `Asymptotics.IsAlmostDecreasing`, `Asymptotics.IsRegularlyVarying.isAlmostDecreasing`
- `Asymptotics.IsORegularlyVarying`,
  `Asymptotics.isORegularlyVarying_iff_hasFiniteORegularIndices`,
  `Asymptotics.IsORegular.isORegularlyVarying`,
  `Asymptotics.IsORegularAllRatios.isORegularlyVarying`,
  `Asymptotics.isORegular_iff_isORegularlyVarying`,
  `Asymptotics.isORegularAllRatios_iff_isORegularlyVarying`,
  `Asymptotics.isORegularlyVarying_iff_eventually`,
  `Asymptotics.IsRegularlyVarying.isORegularlyVarying`,
  `Asymptotics.IsORegularlyVarying.exists_monotoneOn_ratio_bounds`,
  `Asymptotics.IsAlmostDecreasing.exists_upper_bound_Icc_of_rpow_mul_isORegularlyVarying`
- `Asymptotics.IsSubexponentialDensity`, `Asymptotics.IsSubexponentialDensity.setIntegral_pos`,
  `Asymptotics.isSubexponentialDensity_shifted_inv_sq`,
  `Asymptotics.not_isSubexponentialDensity_exp_neg`

## References

* Hao Wu, Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*,
  arXiv:2608.11637 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Almost Decreasing Functions ($\mathcal{AD}$) -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is **almost decreasing** ($\mathcal{AD}$) if
$f(x) \ge 0$ for all $x > 0$ and there exist $c > 0$ and $x_0 > 0$ such that $c \, f(y) \le f(x)$
whenever $y \ge x \ge x_0$. -/
@[expose]
def IsAlmostDecreasing (f : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 ≤ f x) ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ x, c * f y ≤ f x

@[simp, grind =]
lemma isAlmostDecreasing_iff {f : ℝ → ℝ} :
    IsAlmostDecreasing f ↔
      (∀ x > 0, 0 ≤ f x) ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ x, c * f y ≤ f x := Iff.rfl

lemma isAlmostDecreasing_def (f : ℝ → ℝ) :
    IsAlmostDecreasing f =
      ((∀ x > 0, 0 ≤ f x) ∧ ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ x, c * f y ≤ f x) := rfl

lemma IsAlmostDecreasing.nonneg_of_pos {f : ℝ → ℝ} (hf : IsAlmostDecreasing f) {x : ℝ}
    (hx : 0 < x) : 0 ≤ f x :=
  hf.1 x hx

lemma IsAlmostDecreasing.exists_bound {f : ℝ → ℝ} (hf : IsAlmostDecreasing f) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y ≥ x, c * f y ≤ f x :=
  hf.2

/-- Any function non-negative on $(0, \infty)$ and antitone on $[x_0, \infty)$ ($x_0 > 0$) is
almost decreasing with constant $c = 1$. -/
theorem isAlmostDecreasing_of_antitoneOn {f : ℝ → ℝ} (hnn : ∀ x > 0, 0 ≤ f x) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hant : AntitoneOn f (Ici x₀)) : IsAlmostDecreasing f :=
  ⟨hnn, 1, zero_lt_one, x₀, hx₀, fun _ hx _ hxy ↦ by
    simpa only [one_mul] using hant hx (hx.trans hxy) hxy⟩

/-- Scaling an almost decreasing function by a positive constant preserves `IsAlmostDecreasing`. -/
theorem IsAlmostDecreasing.const_mul {f : ℝ → ℝ} (hf : IsAlmostDecreasing f) {a : ℝ} (ha : 0 < a) :
    IsAlmostDecreasing (fun x ↦ a * f x) := by
  obtain ⟨c, hc, x₀, hx₀, hb⟩ := hf.2
  exact ⟨fun x hx ↦ mul_nonneg ha.le (hf.1 x hx), c, hc, x₀, hx₀, fun x hx y hxy ↦ by
    nlinarith [hb x hx y hxy]⟩

/-- Asymptotic equivalence at $+\infty$ transfers `IsAlmostDecreasing` among functions
non-negative on $(0, \infty)$. -/
theorem IsAlmostDecreasing.of_isEquivalent {f g : ℝ → ℝ} (hf : IsAlmostDecreasing f)
    (hgnn : ∀ x > 0, 0 ≤ g x) (hfg : g ~[atTop] f) : IsAlmostDecreasing g := by
  obtain ⟨c, hc, x₀, hx₀, hb⟩ := hf.2
  have h1 : ∀ᶠ x in atTop, ‖g x - f x‖ ≤ (1 / 2 : ℝ) * ‖f x‖ :=
    hfg.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp h1
  refine ⟨hgnn, c / 3, by positivity, max x₀ (max x₁ 1), by positivity, fun x hx y hxy ↦ ?_⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hxx₁ : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hyx₁ : x₁ ≤ y := hxx₁.trans hxy
  have hfx := hx₁ x hxx₁
  have hfy := hx₁ y hyx₁
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hf.1 x hx_pos)] at hfx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hf.1 y hy_pos)] at hfy
  have hgx_lb : (1 / 2 : ℝ) * f x ≤ g x := by linarith [(abs_le.mp hfx).1]
  have hgy_ub : g y ≤ (3 / 2 : ℝ) * f y := by linarith [(abs_le.mp hfy).2]
  have hcf := hb x hx0 y hxy
  nlinarith

/-- Every Borel measurable regularly varying function of negative index $\rho < 0$ that is
non-negative on $(0, \infty)$ is almost decreasing. -/
theorem IsRegularlyVarying.isAlmostDecreasing {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hnn : ∀ x > 0, 0 ≤ f x) (hρ : ρ < 0) :
    IsAlmostDecreasing f := by
  have hpot := (hf.hasPotterBound hmeas) (-ρ / 2) (by linarith)
  obtain ⟨A, hA, T, hT, hpos, hb⟩ := hpot
  refine ⟨hnn, A⁻¹, inv_pos.mpr hA, T, hT, fun x hx y hxy ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hT hx
  have hfx : 0 < f x := hpos x hx
  have hratio : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
  have h1 := hb x hx y (hx.trans hxy)
  have hmax : max ((y / x) ^ (-ρ / 2)) ((y / x) ^ (-(-ρ / 2))) = (y / x) ^ (-ρ / 2) :=
    max_eq_left (Real.rpow_le_rpow_of_exponent_le hratio (by linarith))
  rw [hmax, mul_assoc, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hratio)] at h1
  have hexp : ρ + -ρ / 2 = ρ / 2 := by ring
  rw [hexp] at h1
  have hrle : (y / x) ^ (ρ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hratio (by linarith)
  have hdiv : f y / f x ≤ A := h1.trans (mul_le_of_le_one_right hA.le hrle)
  have hfy : f y ≤ A * f x := (div_le_iff₀ hfx).mp hdiv
  exact (inv_mul_le_iff₀ hA).mpr hfy

/-! ### 2. O-Regularly Varying Functions ($\mathcal{OR}$) -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is **O-regularly varying** at $+\infty$
($\mathcal{OR}$) if $f(x) > 0$ eventually as $x \to +\infty$ and
$0 < f_*(\lambda) \le f^*(\lambda) < \infty$ for all $\lambda \ge 1$. Factored onto
`Asymptotics.HasFiniteORegularIndices` from `PaperLib.Analysis.Asymptotics.ORegular.Equivalences`,
which is equivalent to `Asymptotics.IsORegular` (`PaperLib.Analysis.Asymptotics.ORegular.Basic`)
and `Asymptotics.IsORegularAllRatios` for Borel measurable functions. -/
@[expose]
def IsORegularlyVarying (f : ℝ → ℝ) : Prop :=
  HasFiniteORegularIndices f

lemma isORegularlyVarying_iff_hasFiniteORegularIndices {f : ℝ → ℝ} :
    IsORegularlyVarying f ↔ HasFiniteORegularIndices f := Iff.rfl

/-- Every function satisfying `IsORegular` satisfies `IsORegularlyVarying`. -/
theorem IsORegular.isORegularlyVarying {f : ℝ → ℝ} (hf : IsORegular f) :
    IsORegularlyVarying f :=
  hf.hasFiniteORegularIndices

/-- Every function satisfying `IsORegularAllRatios` satisfies `IsORegularlyVarying`. -/
theorem IsORegularAllRatios.isORegularlyVarying {f : ℝ → ℝ} (hf : IsORegularAllRatios f) :
    IsORegularlyVarying f :=
  (isORegular_iff_isORegularAllRatios.mpr hf).hasFiniteORegularIndices

/-- Equivalence between `IsORegular f` and `IsORegularlyVarying f` for Borel measurable $f$. -/
theorem isORegular_iff_isORegularlyVarying {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegular f ↔ IsORegularlyVarying f :=
  isORegular_iff_hasFiniteORegularIndices hf

/-- Equivalence between `IsORegularAllRatios f` and `IsORegularlyVarying f` for Borel
measurable $f$. -/
theorem isORegularAllRatios_iff_isORegularlyVarying {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegularAllRatios f ↔ IsORegularlyVarying f :=
  isORegular_iff_isORegularAllRatios.symm.trans (isORegular_iff_hasFiniteORegularIndices hf)

lemma IsORegularlyVarying.eventually_pos {f : ℝ → ℝ} (hf : IsORegularlyVarying f) :
    ∀ᶠ x in atTop, 0 < f x :=
  (hasFiniteORegularIndices_iff.mp hf).1

lemma IsORegularlyVarying.eventually_ne_zero {f : ℝ → ℝ} (hf : IsORegularlyVarying f) :
    ∀ᶠ x in atTop, f x ≠ 0 :=
  hf.eventually_pos.mono fun _ hx ↦ hx.ne'

/-- Eventual two-sided positive ratio characterization of `IsORegularlyVarying`. -/
theorem isORegularlyVarying_iff_eventually {f : ℝ → ℝ} :
    IsORegularlyVarying f ↔
      (∀ᶠ x in atTop, 0 < f x) ∧ ∀ lam ≥ (1 : ℝ),
        (∃ c > 0, ∀ᶠ x in atTop, c ≤ f (lam * x) / f x) ∧
          (∃ C > 0, ∀ᶠ x in atTop, f (lam * x) / f x ≤ C) := by
  rw [IsORegularlyVarying, hasFiniteORegularIndices_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  exact and_congr pos_oRegularLowerIndex_iff oRegularUpperIndex_lt_top_iff

@[simp, grind =]
lemma isORegularlyVarying_iff {f : ℝ → ℝ} :
    IsORegularlyVarying f ↔
      (∀ᶠ x in atTop, 0 < f x) ∧ ∀ lam ≥ (1 : ℝ),
        (0 : EReal) < liminf (fun x ↦ ((f (lam * x) / f x : ℝ) : EReal)) atTop ∧
          limsup (fun x ↦ ((f (lam * x) / f x : ℝ) : EReal)) atTop < ⊤ := by
  rw [isORegularlyVarying_iff_eventually]
  refine and_congr_right fun _ ↦ forall₂_congr fun lam _ ↦ ?_
  constructor
  · rintro ⟨⟨c, hc, hevc⟩, ⟨C, _, hevC⟩⟩
    refine ⟨lt_of_lt_of_le (by exact_mod_cast hc : (0 : EReal) < c)
      (le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
        (hevc.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)),
      lt_of_le_of_lt
        (limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
          (hevC.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx))
        (EReal.coe_lt_top C)⟩
  · rintro ⟨hli, hls⟩
    obtain ⟨c', hc'0, hc'lt⟩ := EReal.exists_between_coe_real hli
    obtain ⟨C', hls_lt, _⟩ := EReal.exists_between_coe_real hls
    have hc_pos : 0 < c' := by exact_mod_cast hc'0
    have hev_c : ∀ᶠ x in atTop, (c' : EReal) < ((f (lam * x) / f x : ℝ) : EReal) :=
      eventually_lt_of_lt_liminf hc'lt
    have hev_C : ∀ᶠ x in atTop, ((f (lam * x) / f x : ℝ) : EReal) < (max C' 1 : ℝ) :=
      eventually_lt_of_limsup_lt
        (hls_lt.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left C' 1)))
    exact ⟨⟨c', hc_pos, hev_c.mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le⟩,
      ⟨max C' 1, lt_of_lt_of_le zero_lt_one (le_max_right C' 1),
        hev_C.mono fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx).le⟩⟩

lemma isORegularlyVarying_def (f : ℝ → ℝ) :
    IsORegularlyVarying f =
      ((∀ᶠ x in atTop, 0 < f x) ∧ ∀ lam ≥ (1 : ℝ),
        (0 : EReal) < liminf (fun x ↦ ((f (lam * x) / f x : ℝ) : EReal)) atTop ∧
          limsup (fun x ↦ ((f (lam * x) / f x : ℝ) : EReal)) atTop < ⊤) :=
  propext isORegularlyVarying_iff

lemma IsORegularlyVarying.exists_eventually_bounds {f : ℝ → ℝ} (hf : IsORegularlyVarying f)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    (∃ c > 0, ∀ᶠ x in atTop, c ≤ f (lam * x) / f x) ∧
      (∃ C > 0, ∀ᶠ x in atTop, f (lam * x) / f x ≤ C) :=
  (isORegularlyVarying_iff_eventually.mp hf).2 lam hlam

/-- Every regularly varying function belongs to `IsORegularlyVarying`. -/
theorem IsRegularlyVarying.isORegularlyVarying {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ) :
    IsORegularlyVarying f := by
  rw [isORegularlyVarying_iff_eventually]
  refine ⟨hf.eventually_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hp : 0 < lam ^ ρ := Real.rpow_pos_of_pos hlam_pos ρ
  have ht := hf.tendsto_div hlam_pos
  exact ⟨⟨lam ^ ρ / 2, half_pos hp, (ht.eventually (Ioo_mem_nhds (half_lt_self hp)
      (lt_two_mul_self hp))).mono fun _ hx ↦ hx.1.le⟩,
    ⟨2 * lam ^ ρ, by positivity, (ht.eventually (Ioo_mem_nhds (half_lt_self hp)
      (lt_two_mul_self hp))).mono fun _ hx ↦ hx.2.le⟩⟩

/-- Every slowly varying function belongs to `IsORegularlyVarying`. -/
theorem IsSlowlyVarying.isORegularlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    IsORegularlyVarying L :=
  hL.isRegularlyVarying.isORegularlyVarying

/-- Eventual equality preserves `IsORegularlyVarying`. -/
theorem IsORegularlyVarying.congr {f₁ f₂ : ℝ → ℝ} (hf : IsORegularlyVarying f₁)
    (heq : f₁ =ᶠ[atTop] f₂) : IsORegularlyVarying f₂ := by
  rw [isORegularlyVarying_iff_eventually] at hf ⊢
  refine ⟨hf.1.mp (heq.mono fun _ h h1 ↦ h ▸ h1), fun lam hlam ↦ ?_⟩
  obtain ⟨⟨c, hc, h1⟩, ⟨C, hC, h2⟩⟩ := hf.2 lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have heq_lam : ∀ᶠ x in atTop, f₁ (lam * x) = f₂ (lam * x) := by
    simpa only [id_eq] using (tendsto_id.const_mul_atTop' hlam_pos).eventually heq
  exact ⟨⟨c, hc, (h1.and (heq.and heq_lam)).mono fun _ ⟨hb, hx, hlx⟩ ↦ hx ▸ hlx ▸ hb⟩,
    ⟨C, hC, (h2.and (heq.and heq_lam)).mono fun _ ⟨hb, hx, hlx⟩ ↦ hx ▸ hlx ▸ hb⟩⟩

/-- Asymptotic equivalence at $+\infty$ preserves `IsORegularlyVarying`. -/
theorem IsORegularlyVarying.of_isEquivalent {f g : ℝ → ℝ} (hf : IsORegularlyVarying f)
    (hfg : g ~[atTop] f) : IsORegularlyVarying g := by
  rw [isORegularlyVarying_iff_eventually] at hf ⊢
  have hbound : ∀ᶠ x in atTop, ‖g x - f x‖ ≤ (1 / 2 : ℝ) * ‖f x‖ :=
    hfg.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hg_bounds : ∀ᶠ x in atTop, 0 < g x ∧ (1 / 2 : ℝ) * f x ≤ g x ∧ g x ≤ (3 / 2 : ℝ) * f x := by
    filter_upwards [hf.1, hbound] with x hfx hb
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hfx.le] at hb
    refine ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).1],
      by linarith [(abs_le.mp hb).2]⟩
  refine ⟨hg_bounds.mono fun _ h ↦ h.1, fun lam hlam ↦ ?_⟩
  obtain ⟨⟨c, hc, h1⟩, ⟨C, hC, h2⟩⟩ := hf.2 lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hglam : ∀ᶠ x in atTop,
      0 < g (lam * x) ∧ (1 / 2 : ℝ) * f (lam * x) ≤ g (lam * x) ∧
        g (lam * x) ≤ (3 / 2 : ℝ) * f (lam * x) := by
    simpa only [id_eq] using (tendsto_id.const_mul_atTop' hlam_pos).eventually hg_bounds
  refine ⟨⟨c / 3, by positivity, ?_⟩, ⟨3 * C, by positivity, ?_⟩⟩
  · filter_upwards [hf.1, hg_bounds, hglam, h1] with x hfx ⟨hgx, _, hgx_u⟩ ⟨_, hgl_l, _⟩ hfc
    rw [le_div_iff₀ hgx]
    have hfl : c * f x ≤ f (lam * x) := (le_div_iff₀ hfx).mp hfc
    nlinarith
  · filter_upwards [hf.1, hg_bounds, hglam, h2] with x hfx ⟨hgx, hgx_l, _⟩ ⟨_, _, hgl_u⟩ hfC
    rw [div_le_iff₀ hgx]
    have hfl : f (lam * x) ≤ C * f x := (div_le_iff₀ hfx).mp hfC
    nlinarith

/-- Pointwise product of two O-regularly varying functions is O-regularly varying. -/
theorem IsORegularlyVarying.mul {f g : ℝ → ℝ} (hf : IsORegularlyVarying f)
    (hg : IsORegularlyVarying g) : IsORegularlyVarying (fun x ↦ f x * g x) := by
  rw [isORegularlyVarying_iff_eventually] at hf hg ⊢
  refine ⟨(hf.1.and hg.1).mono fun _ ⟨h1, h2⟩ ↦ mul_pos h1 h2, fun lam hlam ↦ ?_⟩
  obtain ⟨⟨cf, hcf, hcf_ev⟩, ⟨Cf, hCf, hCf_ev⟩⟩ := hf.2 lam hlam
  obtain ⟨⟨cg, hcg, hcg_ev⟩, ⟨Cg, hCg, hCg_ev⟩⟩ := hg.2 lam hlam
  refine ⟨⟨cf * cg, mul_pos hcf hcg, (hcf_ev.and hcg_ev).mono fun _ ⟨h1, h2⟩ ↦ ?_⟩,
    ⟨Cf * Cg, mul_pos hCf hCg,
      (hcf_ev.and (hcg_ev.and (hCf_ev.and hCg_ev))).mono fun _ ⟨hf0, hg0, h1, h2⟩ ↦ ?_⟩⟩
  · rw [mul_div_mul_comm]; exact mul_le_mul h1 h2 hcg.le (hcf.le.trans h1)
  · rw [mul_div_mul_comm]
    exact mul_le_mul h1 h2 (hcg.le.trans hg0) hCf.le

/-- Pointwise reciprocal of an O-regularly varying function is O-regularly varying. -/
theorem IsORegularlyVarying.inv {f : ℝ → ℝ} (hf : IsORegularlyVarying f) :
    IsORegularlyVarying (fun x ↦ (f x)⁻¹) := by
  rw [isORegularlyVarying_iff_eventually] at hf ⊢
  refine ⟨hf.1.mono fun _ hx ↦ inv_pos.mpr hx, fun lam hlam ↦ ?_⟩
  obtain ⟨⟨c, hc, hc_ev⟩, ⟨C, hC, hC_ev⟩⟩ := hf.2 lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hflam : ∀ᶠ x in atTop, 0 < f (lam * x) := by
    simpa only [id_eq] using (tendsto_id.const_mul_atTop' hlam_pos).eventually hf.1
  refine ⟨⟨C⁻¹, inv_pos.mpr hC, (hf.1.and (hflam.and hC_ev)).mono fun x ⟨hfx, hfl, h2⟩ ↦ ?_⟩,
    ⟨c⁻¹, inv_pos.mpr hc, (hf.1.and (hflam.and hc_ev)).mono fun x ⟨hfx, hfl, h1⟩ ↦ ?_⟩⟩
  · rw [inv_div_inv, inv_le_comm₀ hC (div_pos hfx hfl), inv_div]
    exact h2
  · rw [inv_div_inv, le_inv_comm₀ (div_pos hfx hfl) hc, inv_div]
    exact h1

/-- Pointwise quotient of two O-regularly varying functions is O-regularly varying. -/
theorem IsORegularlyVarying.div {f g : ℝ → ℝ} (hf : IsORegularlyVarying f)
    (hg : IsORegularlyVarying g) : IsORegularlyVarying (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- Real power $x \mapsto f(x)^\alpha$ of an O-regularly varying function is O-regularly varying. -/
theorem IsORegularlyVarying.rpow_const {f : ℝ → ℝ} (hf : IsORegularlyVarying f) (α : ℝ) :
    IsORegularlyVarying (fun x ↦ (f x) ^ α) := by
  rw [isORegularlyVarying_iff_eventually] at hf ⊢
  refine ⟨hf.1.mono fun _ hx ↦ Real.rpow_pos_of_pos hx α, fun lam hlam ↦ ?_⟩
  obtain ⟨⟨c, hc, hc_ev⟩, ⟨C, hC, hC_ev⟩⟩ := hf.2 lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hflam : ∀ᶠ x in atTop, 0 < f (lam * x) := by
    simpa only [id_eq] using (tendsto_id.const_mul_atTop' hlam_pos).eventually hf.1
  refine ⟨⟨min (c ^ α) (C ^ α), lt_min (Real.rpow_pos_of_pos hc α) (Real.rpow_pos_of_pos hC α), ?_⟩,
    ⟨max (c ^ α) (C ^ α), lt_of_lt_of_le (Real.rpow_pos_of_pos hc α) (le_max_left _ _), ?_⟩⟩
  · filter_upwards [hf.1, hflam, hc_ev, hC_ev] with x hfx hfl h1 h2
    rw [← Real.div_rpow hfl.le hfx.le]
    rcases le_total 0 α with hα | hα
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow hc.le h1 hα)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (div_pos hfl hfx) h2 hα)
  · filter_upwards [hf.1, hflam, hc_ev, hC_ev] with x hfx hfl h1 h2
    rw [← Real.div_rpow hfl.le hfx.le]
    rcases le_total 0 α with hα | hα
    · exact (Real.rpow_le_rpow (div_nonneg hfl.le hfx.le) h2 hα).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc h1 hα).trans (le_max_left _ _)

/-- **Uniform monotone O-regularly varying ratio bounds**: if $b \in \mathcal{OR}$ is
non-decreasing on $[0, \infty)$ with $b(0) > 0$, then for every $\eta \ge 1$ there exist
$C \ge 1$ and $x_0 \ge 1$ such that for all $x \ge x_0$, $b(y) / b(x) \le C$ for $0 < y \le \eta x$
and $C^{-1} \le b(y) / b(x)$ for $x / \eta \le y \le x$. -/
theorem IsORegularlyVarying.exists_monotoneOn_ratio_bounds {b : ℝ → ℝ}
    (hb : IsORegularlyVarying b) (hmono : MonotoneOn b (Ici 0)) (hb0 : 0 < b 0) {η : ℝ}
    (hη : 1 ≤ η) :
    ∃ C ≥ 1, ∃ x₀ ≥ 1, ∀ x ≥ x₀,
      (∀ y ∈ Ioc 0 (η * x), b y / b x ≤ C) ∧
        (∀ y ∈ Icc (x / η) x, C⁻¹ ≤ b y / b x) := by
  obtain ⟨_, C', _, hC'_ev⟩ := hb.exists_eventually_bounds hη
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp hC'_ev
  let z₁ := max z₀ 1
  have hz₁_ge1 : 1 ≤ z₁ := le_max_right z₀ 1
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hb_pos : ∀ u ≥ 0, 0 < b u := fun u hu ↦
    lt_of_lt_of_le hb0 (hmono (mem_Ici.mpr le_rfl) hu hu)
  refine ⟨max C' 1, le_max_right C' 1, η * z₁, ?_, fun x hx ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · nlinarith
  · have hx_ge1 : 1 ≤ x := by nlinarith
    have hx_z₀ : z₀ ≤ x := (le_max_left z₀ 1).trans (by nlinarith : z₁ ≤ x)
    have hbx : 0 < b x := hb_pos x (by positivity)
    have hby : b y ≤ b (η * x) :=
      hmono hy.1.le (mul_nonneg hη_pos.le (by positivity)) hy.2
    exact (div_le_div_of_nonneg_right hby hbx.le).trans
      ((hz₀ x hx_z₀).trans (le_max_left C' 1))
  · have hxη_z₁ : z₁ ≤ x / η := (le_div_iff₀' hη_pos).mpr hx
    have hxη_z₀ : z₀ ≤ x / η := (le_max_left z₀ 1).trans hxη_z₁
    have hxη_nn : 0 ≤ x / η := le_trans (by positivity) hxη_z₁
    have hbx : 0 < b x := hb_pos x (hxη_nn.trans (hy.1.trans hy.2))
    have hbxη : 0 < b (x / η) := hb_pos (x / η) hxη_nn
    have hstep : b x / b (x / η) ≤ max C' 1 := by
      have heq : η * (x / η) = x := mul_div_cancel₀ x hη_pos.ne'
      simpa only [heq] using (hz₀ (x / η) hxη_z₀).trans (le_max_left C' 1)
    have hbx_le : b x ≤ max C' 1 * b y :=
      ((div_le_iff₀ hbxη).mp hstep).trans
        (mul_le_mul_of_nonneg_left (hmono hxη_nn (hxη_nn.trans hy.1) hy.1)
          (le_trans zero_le_one (le_max_right C' 1)))
    have hCpos : 0 < max C' 1 := lt_of_lt_of_le zero_lt_one (le_max_right C' 1)
    rw [inv_le_iff_one_le_mul₀' hCpos, mul_div_assoc', le_div_iff₀ hbx, one_mul]
    exact hbx_le

/-- Power functions $x \mapsto x^\rho$ are O-regularly varying for all $\rho \in \mathbb{R}$. -/
theorem isORegularlyVarying_rpow (ρ : ℝ) : IsORegularlyVarying (fun x : ℝ ↦ x ^ ρ) :=
  hasFiniteORegularIndices_rpow ρ

/-- If $g \in \mathcal{AD}$ and $x \mapsto x^\alpha g(x)$ is O-regularly varying, then $g$ itself
is O-regularly varying. -/
theorem IsAlmostDecreasing.isORegularlyVarying_of_rpow_mul {g : ℝ → ℝ} {α : ℝ}
    (_hg : IsAlmostDecreasing g) (h : IsORegularlyVarying (fun x ↦ x ^ α * g x)) :
    IsORegularlyVarying g := by
  refine ((isORegularlyVarying_rpow (-α)).mul h).congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]

/-- If $g \in \mathcal{AD}$ and $x \mapsto x^\alpha g(x)$ is O-regularly varying, then on every
linear window $[\theta x, x]$ ($\theta \in (0, 1)$), $g(u) \le C \, g(x)$ uniformly for large
$x$. -/
theorem IsAlmostDecreasing.exists_upper_bound_Icc_of_rpow_mul_isORegularlyVarying
    {g : ℝ → ℝ} {α : ℝ} (hg : IsAlmostDecreasing g)
    (h : IsORegularlyVarying (fun x ↦ x ^ α * g x)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ u ∈ Icc (θ * x) x, g u ≤ C * g x := by
  have hgor : IsORegularlyVarying g := hg.isORegularlyVarying_of_rpow_mul h
  obtain ⟨c, hc, x₁, hx₁, had⟩ := hg.2
  have hη : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.mpr hθ1.le
  obtain ⟨⟨c₂, hc₂, hc₂_ev⟩, _⟩ := hgor.exists_eventually_bounds hη
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp (hc₂_ev.and hgor.eventually_pos)
  let x₀ := max 1 (max (x₁ / θ) (x₂ / θ))
  refine ⟨(c * c₂)⁻¹, by positivity, x₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx u hu ↦ ?_⟩
  have hθx_x₁ : x₁ ≤ θ * x := (div_le_iff₀' hθ0).mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hθx_x₂ : x₂ ≤ θ * x := (div_le_iff₀' hθ0).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hu_le : c * g u ≤ g (θ * x) := had (θ * x) hθx_x₁ u hu.1
  obtain ⟨hratio, hgθ_pos⟩ := hx₂ (θ * x) hθx_x₂
  have heq : θ⁻¹ * (θ * x) = x := inv_mul_cancel_left₀ hθ0.ne' x
  rw [heq] at hratio
  have hgx_lb : c₂ * g (θ * x) ≤ g x := (le_div_iff₀ hgθ_pos).mp hratio
  have h1 : (c * c₂) * g u ≤ g x := by nlinarith
  exact (le_inv_mul_iff₀ (mul_pos hc hc₂)).mpr h1

/-! ### 3. Subexponential Densities ($\mathcal{S}d$) and Separation Witnesses -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a **subexponential density** ($\mathcal{S}d$) if
$f(x) \ge 0$ on $[0, \infty)$, $f(x) > 0$ eventually as $x \to +\infty$,
$\int_0^\infty f(z)\,dz < \infty$, $\int_0^x f(x - z) f(z)\,dz / f(x) \to 2 \int_0^\infty f(z)\,dz$,
and $f(x + y) / f(x) \to 1$ as $x \to +\infty$ for all $y \in \mathbb{R}$. -/
@[expose]
def IsSubexponentialDensity (f : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 ≤ f x) ∧ (∀ᶠ x in atTop, 0 < f x) ∧ IntegrableOn f (Ioi 0) volume ∧
    Tendsto (fun x ↦ (∫ z in (0 : ℝ)..x, f (x - z) * f z) / f x) atTop
      (𝓝 (2 * ∫ z in Ioi (0 : ℝ), f z)) ∧
    ∀ y : ℝ, Tendsto (fun x ↦ f (x + y) / f x) atTop (𝓝 1)

@[simp, grind =]
lemma isSubexponentialDensity_iff {f : ℝ → ℝ} :
    IsSubexponentialDensity f ↔
      (∀ x ≥ 0, 0 ≤ f x) ∧ (∀ᶠ x in atTop, 0 < f x) ∧ IntegrableOn f (Ioi 0) volume ∧
        Tendsto (fun x ↦ (∫ z in (0 : ℝ)..x, f (x - z) * f z) / f x) atTop
          (𝓝 (2 * ∫ z in Ioi (0 : ℝ), f z)) ∧
        ∀ y : ℝ, Tendsto (fun x ↦ f (x + y) / f x) atTop (𝓝 1) := Iff.rfl

lemma isSubexponentialDensity_def (f : ℝ → ℝ) :
    IsSubexponentialDensity f =
      ((∀ x ≥ 0, 0 ≤ f x) ∧ (∀ᶠ x in atTop, 0 < f x) ∧ IntegrableOn f (Ioi 0) volume ∧
        Tendsto (fun x ↦ (∫ z in (0 : ℝ)..x, f (x - z) * f z) / f x) atTop
          (𝓝 (2 * ∫ z in Ioi (0 : ℝ), f z)) ∧
        ∀ y : ℝ, Tendsto (fun x ↦ f (x + y) / f x) atTop (𝓝 1)) := rfl

/-- Every subexponential density has strictly positive total integral on $(0, \infty)$. -/
theorem IsSubexponentialDensity.setIntegral_pos {f : ℝ → ℝ} (hf : IsSubexponentialDensity f) :
    0 < ∫ z in Ioi (0 : ℝ), f z := by
  obtain ⟨hnn, hpos, hint, _, _⟩ := hf
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ hnn z hz.le) hint]
  obtain ⟨X, hX⟩ := eventually_atTop.mp hpos
  let a := max X 1
  have hsub : Ici a ⊆ Function.support f ∩ Ioi 0 := fun z hz ↦
    ⟨(hX z ((le_max_left X 1).trans hz)).ne', lt_of_lt_of_le (by positivity) hz⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ici]) (measure_mono hsub)

/-- Positive scalar multiples of subexponential densities are subexponential densities. -/
theorem IsSubexponentialDensity.const_mul {f : ℝ → ℝ} (hf : IsSubexponentialDensity f) {a : ℝ}
    (ha : 0 < a) : IsSubexponentialDensity (fun x ↦ a * f x) := by
  obtain ⟨hnn, hpos, hint, hconv, hlong⟩ := hf
  refine ⟨fun x hx ↦ mul_nonneg ha.le (hnn x hx), hpos.mono fun _ hx ↦ mul_pos ha hx,
    hint.const_mul a, ?_, fun y ↦ ?_⟩
  · have heq : (fun x ↦ (∫ z in (0 : ℝ)..x, (a * f (x - z)) * (a * f z)) / (a * f x)) =
        fun x ↦ a * ((∫ z in (0 : ℝ)..x, f (x - z) * f z) / f x) := by
      ext x
      have h1 : (fun z ↦ (a * f (x - z)) * (a * f z)) = fun z ↦ a ^ 2 * (f (x - z) * f z) := by
        ext z; ring
      rw [h1, intervalIntegral.integral_const_mul]
      field_simp [ha.ne']
    rw [heq, MeasureTheory.integral_const_mul, show 2 * (a * ∫ z in Ioi (0 : ℝ), f z) =
      a * (2 * ∫ z in Ioi (0 : ℝ), f z) by ring]
    exact hconv.const_mul a
  · exact (hlong y).congr (fun _ ↦ (mul_div_mul_left _ _ ha.ne').symm)

/-- `Real.exp` is not O-regularly varying. -/
theorem not_isORegularlyVarying_exp : ¬ IsORegularlyVarying Real.exp :=
  not_hasFiniteORegularIndices_exp

/-- For $\beta > 0$, $x \mapsto (\max x 1)^{-\beta}$ is almost decreasing. -/
theorem isAlmostDecreasing_max_rpow_neg {β : ℝ} (hβ : 0 < β) :
    IsAlmostDecreasing (fun x : ℝ ↦ (max x 1) ^ (-β)) :=
  isAlmostDecreasing_of_antitoneOn (fun _ _ ↦ by positivity) zero_lt_one fun x hx y hy hxy ↦ by
    rw [max_eq_left (mem_Ici.mp hx), max_eq_left (mem_Ici.mp hy)]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)

/-- The identity function $x \mapsto x$ is not almost decreasing. -/
theorem not_isAlmostDecreasing_id : ¬ IsAlmostDecreasing id := by
  rintro ⟨_, c, hc, x₀, hx₀, hb⟩
  have h1 := hb x₀ le_rfl ((c⁻¹ + 1) * x₀) (by nlinarith [inv_pos.mpr hc])
  dsimp only [id] at h1
  have h2 : c * ((c⁻¹ + 1) * x₀) = (1 + c) * x₀ := by field_simp
  nlinarith

/-- Positive witness for `IsSubexponentialDensity`: the shifted Pareto density
$f(x) = (1 + \max x 0)^{-2}$ belongs to $\mathcal{S}d$. -/
theorem isSubexponentialDensity_shifted_inv_sq :
    IsSubexponentialDensity (fun x : ℝ ↦ (1 + max x 0) ^ (-2 : ℝ)) := by
  let f : ℝ → ℝ := fun x ↦ (1 + max x 0) ^ (-2 : ℝ)
  have hf_eq_pos : ∀ x ≥ (0 : ℝ), f x = (1 + x)⁻¹ ^ 2 := fun x hx ↦ by
    dsimp only [f]
    rw [max_eq_left hx, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
  have hprim : ∀ b ≥ (0 : ℝ), ∫ z in (0 : ℝ)..b, f z = 1 - (1 + b)⁻¹ := by
    intro b hb
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun u : ℝ ↦ -(1 + u)⁻¹) (f z) z := by
      intro z hz
      rw [uIcc_of_le hb] at hz
      have hzpos : 0 < 1 + z := by linarith [hz.1]
      have hd : HasDerivAt (fun u : ℝ ↦ -(1 + u)⁻¹) (-(-1 / (1 + z) ^ 2)) z :=
        (((hasDerivAt_id' z).const_add 1).fun_inv hzpos.ne').fun_neg
      refine hd.congr_deriv ?_
      rw [hf_eq_pos z hz.1]
      field_simp [hzpos.ne']
    have hcont : ContinuousOn f (uIcc 0 b) := by
      refine ContinuousOn.congr (f := fun z ↦ (1 + z)⁻¹ ^ 2) ?_ fun z hz ↦ by
        rw [uIcc_of_le hb] at hz; exact hf_eq_pos z hz.1
      fun_prop (disch := intro z hz; rw [uIcc_of_le hb] at hz; linarith [hz.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring_nf
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact Continuous.rpow_const (continuous_const.add (continuous_id.max continuous_const))
      fun x ↦ Or.inl (by positivity)
  have hint : IntegrableOn f (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) 1 0
      (fun b ↦ hf_cont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id]
    have hnorm : ∫ z in (0 : ℝ)..b, ‖f z‖ = ∫ z in (0 : ℝ)..b, f z :=
      intervalIntegral.integral_congr fun z _ ↦ Real.norm_of_nonneg (by dsimp only [f]; positivity)
    rw [hnorm, hprim b hb]
    have : 0 ≤ (1 + b)⁻¹ := by positivity
    linarith
  have hI : ∫ z in Ioi (0 : ℝ), f z = 1 := by
    have htend : Tendsto (fun b : ℝ ↦ ∫ z in (0 : ℝ)..b, f z) atTop (𝓝 1) := by
      have hlim : Tendsto (fun b : ℝ ↦ 1 - (1 + b)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_const_nhds.add_atTop tendsto_id))
      rw [sub_zero] at hlim
      exact hlim.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
        exact (hprim b hb).symm)
    exact tendsto_nhds_unique
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) htend
  refine ⟨fun x _ ↦ by dsimp only [f]; positivity,
    (eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only [f]; positivity,
    hint, ?_, fun y ↦ ?_⟩
  · rw [hI, mul_one]
    have hconv_eq : ∀ x > (0 : ℝ), (∫ z in (0 : ℝ)..x, f (x - z) * f z) / f x =
        2 * x * (1 + x) / (x + 2) ^ 2 +
          4 * (1 + x) ^ 2 / (x + 2) ^ 3 * Real.log (1 + x) := by
      intro x hx
      let F : ℝ → ℝ := fun z ↦
        (x + 2) ^ (-2 : ℝ) * (-(1 + z)⁻¹ + (1 + x - z)⁻¹) +
          2 * (x + 2) ^ (-3 : ℝ) * (Real.log (1 + z) - Real.log (1 + x - z))
      have hx2 : 0 < x + 2 := by linarith
      have hderiv : ∀ z ∈ uIcc (0 : ℝ) x, HasDerivAt F (f (x - z) * f z) z := by
        intro z hz
        rw [uIcc_of_le hx.le] at hz
        have hz1 : 0 < 1 + z := by linarith [hz.1]
        have hz2 : 0 < 1 + x - z := by linarith [hz.2]
        have hd1 : HasDerivAt (fun u : ℝ ↦ -(1 + u)⁻¹) (-(-1 / (1 + z) ^ 2)) z :=
          (((hasDerivAt_id' z).const_add 1).fun_inv hz1.ne').fun_neg
        have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + x - u)⁻¹) (-(-1) / (1 + x - z) ^ 2) z :=
          ((hasDerivAt_id' z).const_sub (1 + x)).fun_inv hz2.ne'
        have hd3 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + z)) z :=
          ((hasDerivAt_id' z).const_add 1).log hz1.ne'
        have hd4 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + x - u)) ((-1) / (1 + x - z)) z :=
          ((hasDerivAt_id' z).const_sub (1 + x)).log hz2.ne'
        have hd := ((hd1.add hd2).const_mul ((x + 2) ^ (-2 : ℝ))).add
          ((hd3.sub hd4).const_mul (2 * (x + 2) ^ (-3 : ℝ)))
        refine hd.congr_deriv ?_
        rw [hf_eq_pos (x - z) (by linarith [hz.2]), hf_eq_pos z hz.1,
          show 1 + (x - z) = 1 + x - z by ring,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx2.le, Real.rpow_natCast,
          show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx2.le, Real.rpow_natCast]
        field_simp [hz1.ne', hz2.ne', hx2.ne']
        ring
      have hcont : ContinuousOn (fun z ↦ f (x - z) * f z) (uIcc 0 x) := by
        refine ContinuousOn.congr (f := fun z ↦ (1 + (x - z))⁻¹ ^ 2 * (1 + z)⁻¹ ^ 2) ?_
          fun z hz ↦ by
            rw [uIcc_of_le hx.le] at hz
            rw [hf_eq_pos (x - z) (by linarith [hz.2]), hf_eq_pos z hz.1]
        fun_prop (disch := intro z hz; rw [uIcc_of_le hx.le] at hz; linarith [hz.1, hz.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        hf_eq_pos x hx.le]
      dsimp only [F]
      rw [show 1 + x - x = (1 : ℝ) by ring, show 1 + (0 : ℝ) = 1 by ring,
        show 1 + x - (0 : ℝ) = 1 + x by ring, Real.log_one,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx2.le, Real.rpow_natCast,
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx2.le, Real.rpow_natCast]
      have hx1 : 0 < 1 + x := by linarith
      field_simp [hx1.ne', hx2.ne']
      ring
    have ht1 : Tendsto (fun x : ℝ ↦ 2 * x * (1 + x) / (x + 2) ^ 2) atTop (𝓝 2) := by
      have heq : (fun x : ℝ ↦ 2 * x * (1 + x) / (x + 2) ^ 2) =ᶠ[atTop]
          fun x : ℝ ↦ 2 * (1 + x⁻¹) / (1 + 2 * x⁻¹) ^ 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hx2 : x + 2 ≠ 0 := by linarith
        field_simp [hx.ne', hx2]
        ring
      refine Tendsto.congr' heq.symm ?_
      have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hnum : Tendsto (fun x : ℝ ↦ 2 * (1 + x⁻¹)) atTop (𝓝 (2 * (1 + 0))) :=
        (tendsto_const_nhds.add h0).const_mul 2
      have hden : Tendsto (fun x : ℝ ↦ (1 + 2 * x⁻¹) ^ 2) atTop (𝓝 ((1 + 2 * 0) ^ 2)) :=
        (tendsto_const_nhds.add (h0.const_mul 2)).pow 2
      have hdiv := hnum.div hden (by norm_num)
      norm_num at hdiv
      exact hdiv
    have ht2 : Tendsto (fun x : ℝ ↦ 4 * (1 + x) ^ 2 / (x + 2) ^ 3 * Real.log (1 + x))
        atTop (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / (1 + x)) atTop (𝓝 0) := by
        have h := isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log one_pos
        have hc : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_id
        refine (h.comp hc).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
        dsimp only [Function.comp_def]
        rw [Real.rpow_neg_one, inv_mul_eq_div]
      have hrat : Tendsto (fun x : ℝ ↦ 4 * (1 + x) ^ 3 / (x + 2) ^ 3) atTop (𝓝 4) := by
        have heq : (fun x : ℝ ↦ 4 * (1 + x) ^ 3 / (x + 2) ^ 3) =ᶠ[atTop]
            fun x : ℝ ↦ 4 * (1 + x⁻¹) ^ 3 / (1 + 2 * x⁻¹) ^ 3 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hx2 : x + 2 ≠ 0 := by linarith
          field_simp [hx.ne', hx2]
          ring
        refine Tendsto.congr' heq.symm ?_
        have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hnum : Tendsto (fun x : ℝ ↦ 4 * (1 + x⁻¹) ^ 3) atTop (𝓝 (4 * (1 + 0) ^ 3)) :=
          ((tendsto_const_nhds.add h0).pow 3).const_mul 4
        have hden : Tendsto (fun x : ℝ ↦ (1 + 2 * x⁻¹) ^ 3) atTop (𝓝 ((1 + 2 * 0) ^ 3)) :=
          (tendsto_const_nhds.add (h0.const_mul 2)).pow 3
        have hdiv := hnum.div hden (by norm_num)
        norm_num at hdiv
        exact hdiv
      have hmul : Tendsto (fun x : ℝ ↦ (4 * (1 + x) ^ 3 / (x + 2) ^ 3) *
          (Real.log (1 + x) / (1 + x))) atTop (𝓝 (4 * 0)) := hrat.mul hlog
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : 1 + x ≠ 0 := by linarith
      have hx2 : x + 2 ≠ 0 := by linarith
      field_simp [hx1, hx2]
    have hsum : Tendsto (fun x : ℝ ↦ 2 * x * (1 + x) / (x + 2) ^ 2 +
        4 * (1 + x) ^ 2 / (x + 2) ^ 3 * Real.log (1 + x)) atTop (𝓝 (2 + 0)) := ht1.add ht2
    rw [add_zero] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (hconv_eq x hx).symm)
  · have heq : (fun x : ℝ ↦ f (x + y) / f x) =ᶠ[atTop]
        fun x : ℝ ↦ ((1 + x⁻¹) / (1 + (1 + y) * x⁻¹)) ^ 2 := by
      filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxy : 0 ≤ x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
      rw [hf_eq_pos (x + y) hxy, hf_eq_pos x hx0.le]
      have hx1 : 1 + x ≠ 0 := by linarith
      have hxy1 : 1 + (x + y) ≠ 0 := by linarith
      have hxy_rw : 1 + (1 + y) * x⁻¹ = (1 + (x + y)) / x := by
        field_simp [hx0.ne']; ring
      rw [hxy_rw]
      field_simp [hx0.ne', hx1, hxy1]
      ring
    refine Tendsto.congr' heq.symm ?_
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add h0
    have hden : Tendsto (fun x : ℝ ↦ 1 + (1 + y) * x⁻¹) atTop (𝓝 (1 + (1 + y) * 0)) :=
      tendsto_const_nhds.add (h0.const_mul (1 + y))
    have hdiv := (hnum.div hden (by norm_num)).pow 2
    norm_num at hdiv
    exact hdiv

/-- Negative witness for `IsSubexponentialDensity`: $x \mapsto e^{-\max x 0}$ is integrable and
positive everywhere, yet fails $\mathcal{S}d$. -/
theorem not_isSubexponentialDensity_exp_neg :
    ¬ IsSubexponentialDensity (fun x : ℝ ↦ Real.exp (-max x 0)) := by
  intro h
  have ht := h.2.2.2.2 1
  have heq : (fun x : ℝ ↦ Real.exp (-max (x + 1) 0) / Real.exp (-max x 0)) =ᶠ[atTop]
      fun _ : ℝ ↦ Real.exp (-1) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [max_eq_left hx, max_eq_left (by linarith), ← Real.exp_sub]
    ring_nf
  have hlim : Tendsto (fun _ : ℝ ↦ Real.exp (-1)) atTop (𝓝 1) := ht.congr' heq
  have he1 : Real.exp (-1) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Asymptotics
