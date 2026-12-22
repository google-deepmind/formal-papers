module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Ma–Minda Functions, Extremal Maps, and Starlike Growth

Develops the Ma–Minda function class, extremal constructions (Lemma 3.1), and starlike
subordination, growth bounds, and rotation rigidity (Lemma 3.3) of Ma–Minda (1992) on
`Metric.ball (0 : ℂ) 1` under the standard Lean axioms:

1. **Ma–Minda functions (`Complex.IsMaMindaFunction`)**: univalent holomorphic maps $\Phi$ on
   $B(0, 1)$ with $\Phi(0) = 1$, $\Phi'(0) > 0$, $\mathrm{Re}\,\Phi > 0$, real-axis symmetry
   $\Phi(\overline{z}) = \overline{\Phi(z)}$, and image starlike with respect to $1$, together
   with upper-half-disc imaginary-part positivity and real-axis Taylor coefficients.
2. **Extremal constructions (`Complex.maMindaLogKernel`, `Complex.maMindaStarlikeExtremal`,
   `Complex.maMindaConvexExtremal`)**: existence, univalence, uniqueness, Alexander relation, and
   real Taylor coefficients for the extremal maps $h_\Phi \in \mathcal{S}^*(\Phi)$ and
   $k_\Phi \in \mathcal{C}(\Phi)$, together with strict radial and angular monotonicity of
   $\mathrm{Re}\,q_\Phi$.
3. **Starlike subordination, growth, and rotation rigidity**: $f(z)/z \prec h_\Phi(z)/z$, sharp
   upper and lower growth bounds for $f \in \mathcal{S}^*(\Phi)$, and equality characterization via
   rotations of $h_\Phi$.

## References

* Molla Basir Ahamed, Taimur Rahman, *Bohr inequality and Bohr-Rogosinski inequality for
  $K$-Quasiconformal harmonic mappings*, arXiv:2508.00012 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

namespace Complex

/-! ### Private analytic helpers -/

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).im) f'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma exists_holomorphic_log_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = Complex.log (g 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = g z := by
  obtain ⟨H, hH⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0 + Complex.log (g 0)
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z :=
    fun z hz ↦ ((hH z hz).sub_const (H 0)).add_const (Complex.log (g 0))
  have hL0 : L 0 = Complex.log (g 0) := by simp [L]
  let k : ℂ → ℂ := fun z ↦ g z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt k 0 z := fun z hz ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hg0 := hne 0 (mem_ball_self hr)
  have hkz : g z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hk w hw).deriv) hz
    (mem_ball_self hr)).trans (by
      simp only [k, hL0, Complex.exp_neg, Complex.exp_log hg0, mul_inv_cancel₀ hg0])
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma taylorCoeffZero_im_eq_zero_of_conj_symm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) (n : ℕ) :
    (taylorCoeffZero f n).im = 0 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ starRingEnd ℂ (taylorCoeffZero f k) * z ^ k) (f z) := fun z hz ↦ by
    have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    have hs := (hasSum_taylorCoeffZero_mul_pow hf hzc).map
      (starRingEnd ℂ : ℂ →+* ℂ) Complex.continuous_conj
    rw [hconj z hz, Complex.conj_conj] at hs
    exact hs.congr_fun fun k ↦ by simp
  exact Complex.conj_eq_iff_im.mp (taylorCoeffZero_eq_of_hasSum_on_ball hsum n).symm

private lemma deriv_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma ofReal_mem_ball {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx

private lemma ofReal_mul_mem_ball {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma pos_on_Ioo_of_deriv_pos_zero {u : ℝ → ℝ} {a b d : ℝ} (ha : a < 0)
    (hcont : ContinuousOn u (Set.Ioo a b)) (hu0 : u 0 = 0) (hd : HasDerivAt u d 0)
    (hdpos : 0 < d) (hne : ∀ x ∈ Set.Ioo a b, x ≠ 0 → u x ≠ 0) :
    ∀ x ∈ Set.Ioo 0 b, 0 < u x := by
  intro x hx
  have hslope : Tendsto (fun t : ℝ ↦ u t / t) (𝓝[>] 0) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ by
        simp [slope_def_field, hu0]
  have hev : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo 0 x ∧ 0 < u t / t :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hx.1) (hslope.eventually (lt_mem_nhds hdpos))
  obtain ⟨t₀, ⟨ht₀0, ht₀x⟩, ht₀pos⟩ := hev.exists
  have hut₀ : 0 < u t₀ := (div_pos_iff_of_pos_right ht₀0).mp ht₀pos
  by_contra hle; push Not at hle
  have hux : u x < 0 := lt_of_le_of_ne hle (hne x ⟨ha.trans hx.1, hx.2⟩ hx.1.ne')
  obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' ht₀x.le
    (hcont.mono fun t ht ↦ ⟨ha.trans (ht₀0.trans_le ht.1), ht.2.trans_lt hx.2⟩) ⟨hux.le, hut₀.le⟩
  exact hne c ⟨ha.trans (ht₀0.trans_le hc.1), hc.2.trans_lt hx.2⟩ (ht₀0.trans_le hc.1).ne' hcz

private lemma hasDerivAt_mul_integral {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ w * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * w)) (g z) z := by
  obtain ⟨G₀, hG₀⟩ := hg.isExactOn_ball
  let G : ℂ → ℂ := fun w ↦ G₀ w - G₀ 0
  have hG : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g w) w :=
    fun w hw ↦ (hG₀ w hw).sub_const (G₀ 0)
  have heq : Set.EqOn (fun w ↦ w * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * w)) G (Metric.ball 0 1) :=
    fun w hw ↦ by
      have hd_seg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ G ((s : ℂ) * w)) (w * g ((t : ℂ) * w)) t := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
        exact ((hG _ (ofReal_mul_mem_ball ht hw)).scomp t hc).congr_deriv (by rw [smul_eq_mul])
      have hcont : ContinuousOn (fun s : ℝ ↦ g ((s : ℂ) * w)) (Set.uIcc 0 1) :=
        hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun s hs ↦ by rw [Set.uIcc_of_le zero_le_one] at hs; exact ofReal_mul_mem_ball hs hw
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_seg
        (hcont.const_mul w).intervalIntegrable
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, G, sub_self, sub_zero] at hint
      dsimp only [G]; rw [← intervalIntegral.integral_const_mul, hint]
  exact (hG z hz).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

private lemma hasDerivAt_integral_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z :=
  (hasDerivAt_mul_integral hg hz).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    intervalIntegral.integral_const_mul w (fun t : ℝ ↦ g ((t : ℂ) * w)))

/-! ### Ma–Minda functions -/

section MaMindaFunction

/-- A Ma–Minda function $\Phi : \mathbb{C} \to \mathbb{C}$ on the open unit disc: univalent and
holomorphic on `Metric.ball (0 : ℂ) 1`, normalized by $\Phi(0) = 1$ and $\Phi'(0) > 0$, with
positive real part, conjugate symmetry $\Phi(\overline{z}) = \overline{\Phi(z)}$, and image
starlike with respect to $1$. -/
def IsMaMindaFunction (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ Set.InjOn Φ (Metric.ball 0 1) ∧ Φ 0 = 1 ∧
    0 < (deriv Φ 0).re ∧ (deriv Φ 0).im = 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Φ z).re) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
    StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1)

/-- Definitional formula for `Complex.IsMaMindaFunction`. -/
theorem isMaMindaFunction_def (Φ : ℂ → ℂ) :
    IsMaMindaFunction Φ ↔
      DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ Set.InjOn Φ (Metric.ball 0 1) ∧ Φ 0 = 1 ∧
        0 < (deriv Φ 0).re ∧ (deriv Φ 0).im = 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Φ z).re) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
        StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) := Iff.rfl

/-- Logical unfolding of `Complex.IsMaMindaFunction`. -/
@[simp, grind =]
theorem isMaMindaFunction_iff {Φ : ℂ → ℂ} :
    IsMaMindaFunction Φ ↔
      DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ Set.InjOn Φ (Metric.ball 0 1) ∧ Φ 0 = 1 ∧
        0 < (deriv Φ 0).re ∧ (deriv Φ 0).im = 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Φ z).re) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) ∧
        StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) := Iff.rfl

/-- A Ma–Minda function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.differentiableOn {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    DifferentiableOn ℂ Φ (Metric.ball 0 1) := hΦ.1

/-- A Ma–Minda function is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.injOn {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    Set.InjOn Φ (Metric.ball 0 1) := hΦ.2.1

/-- A Ma–Minda function sends `0` to `1`. -/
theorem IsMaMindaFunction.map_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) : Φ 0 = 1 := hΦ.2.2.1

/-- A Ma–Minda function has strictly positive real derivative at `0`. -/
theorem IsMaMindaFunction.deriv_zero_re_pos {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    0 < (deriv Φ 0).re := hΦ.2.2.2.1

/-- A Ma–Minda function has real derivative at `0`. -/
theorem IsMaMindaFunction.deriv_zero_im_eq {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    (deriv Φ 0).im = 0 := hΦ.2.2.2.2.1

/-- A Ma–Minda function has strictly positive real part on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.re_pos {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (Φ z).re := hΦ.2.2.2.2.2.1 z hz

/-- A Ma–Minda function satisfies `Φ (conj z) = conj (Φ z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.conj_symm {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z) :=
  hΦ.2.2.2.2.2.2.1 z hz

/-- The image of `Metric.ball (0 : ℂ) 1` under a Ma–Minda function is star-convex wrt `1`. -/
theorem IsMaMindaFunction.starConvex_one {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 1) := hΦ.2.2.2.2.2.2.2

/-- Every Ma–Minda function belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem IsMaMindaFunction.isNormalizedCaratheodory {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    IsNormalizedCaratheodory Φ :=
  isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hΦ.differentiableOn, fun _ hz ↦ (hΦ.re_pos hz).le⟩,
      hΦ.map_zero⟩

/-- Every Ma–Minda function is nowhere vanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.ne_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : Φ z ≠ 0 := hΦ.isNormalizedCaratheodory.ne_zero hz

/-- The derivative at `0` of a Ma–Minda function equals `((deriv Φ 0).re : ℂ)`. -/
theorem IsMaMindaFunction.deriv_zero_eq_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    deriv Φ 0 = ((deriv Φ 0).re : ℂ) := Complex.ext rfl hΦ.deriv_zero_im_eq

/-- The derivative at `0` of a Ma–Minda function is nonzero. -/
theorem IsMaMindaFunction.deriv_zero_ne_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    deriv Φ 0 ≠ 0 := fun h0 ↦ by
  have h := hΦ.deriv_zero_re_pos; rw [h0, zero_re] at h; exact lt_irrefl 0 h

/-- Membership in `Complex.IsMaMindaFunction` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsMaMindaFunction.congr {Φ₁ Φ₂ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ₁)
    (heq : Set.EqOn Φ₁ Φ₂ (Metric.ball 0 1)) : IsMaMindaFunction Φ₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv Φ₁ 0 = deriv Φ₂ 0 := (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq
  refine ⟨hΦ.differentiableOn.congr heq.symm, hΦ.injOn.congr heq, (heq h0).symm.trans hΦ.map_zero,
    hd0 ▸ hΦ.deriv_zero_re_pos, hd0 ▸ hΦ.deriv_zero_im_eq,
    fun z hz ↦ by rw [← heq hz]; exact hΦ.re_pos hz, fun z hz ↦ ?_, ?_⟩
  · have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    rw [← heq hzc, ← heq hz]; exact hΦ.conj_symm hz
  · simpa only [heq.image_eq] using hΦ.starConvex_one

/-- For a Ma–Minda function `Φ`, every real `x ∈ (-1, 1)` satisfies `(Φ x).im = 0`. -/
theorem IsMaMindaFunction.ofReal_im_eq_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : (Φ x).im = 0 := by
  have hsym := hΦ.conj_symm (ofReal_mem_ball hx)
  rw [Complex.conj_ofReal] at hsym; exact Complex.conj_eq_iff_im.mp hsym.symm

/-- Every Taylor coefficient at `0` of a Ma–Minda function `Φ` is real (`im = 0`). -/
theorem IsMaMindaFunction.taylorCoeffZero_im_eq_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (n : ℕ) : (taylorCoeffZero Φ n).im = 0 :=
  taylorCoeffZero_im_eq_zero_of_conj_symm hΦ.differentiableOn (fun _ hz ↦ hΦ.conj_symm hz) n

/-- Upper half-disc imaginary-part positivity: for `Φ ∈ IsMaMindaFunction` and
`z ∈ Metric.ball (0 : ℂ) 1`, if `0 < z.im`, then `0 < (Φ z).im`. -/
theorem IsMaMindaFunction.im_pos_of_im_pos {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzim : 0 < z.im) : 0 < (Φ z).im := by
  have him_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w.im ≠ 0 → (Φ w).im ≠ 0 := fun w hw hwim h0 ↦ by
    have hwc : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by simpa using hw
    have heq := hΦ.conj_symm hw; rw [Complex.conj_eq_iff_im.mpr h0] at heq
    have hww := congrArg Complex.im (hΦ.injOn hwc hw heq); simp only [Complex.conj_im] at hww
    exact hwim (by linarith)
  have hti_mem : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (t : ℂ) * I ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one, abs_lt]
    exact ht
  let u : ℝ → ℝ := fun t ↦ (Φ ((t : ℂ) * I)).im
  have hd_u : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt u (deriv Φ ((t : ℂ) * I)).re t := fun t ht ↦ by
    have hd := hΦ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hti_mem t ht))
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
    exact (hasDerivAt_im ((hd.hasDerivAt.scomp t hc).congr_deriv
      (by rw [smul_eq_mul, mul_comm]))).congr_deriv (by simp)
  have hu_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t := pos_on_Ioo_of_deriv_pos_zero (by norm_num)
    (fun t ht ↦ (hd_u t ht).continuousAt.continuousWithinAt) (by simp [u, hΦ.map_zero])
    (by simpa using hd_u 0 ⟨by norm_num, by norm_num⟩) hΦ.deriv_zero_re_pos
    (fun t ht ht0 ↦ him_ne ((t : ℂ) * I) (hti_mem t ht) (by simpa using ht0))
  let z₀ : ℂ := (1 / 2 : ℝ) * I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := hti_mem (1 / 2) ⟨by norm_num, by norm_num⟩
  by_contra hle; push Not at hle
  have hlt : (Φ z).im < 0 := lt_of_le_of_ne hle (him_ne z hz hzim.ne')
  let γ : ℝ → ℂ := fun s ↦ (1 - s) • z₀ + s • z
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball (0 : ℂ) 1 := fun s hs ↦
    (convex_ball (0 : ℂ) 1) hz₀_mem hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hγ_im : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).im ≠ 0 := fun s hs ↦ by
    have hpos : 0 < (γ s).im := by
      simp only [γ, Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hs.1 with rfl | _
      · simp [z₀]
      · have hz₀_im : 0 < z₀.im := by simp [z₀]
        nlinarith [hs.2, hz₀_im]
    exact hpos.ne'
  have hcont : ContinuousOn (fun s : ℝ ↦ (Φ (γ s)).im) (Set.Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (hΦ.differentiableOn.continuousOn.comp
      (((continuous_const.sub continuous_id).smul continuous_const).continuousOn.add
        (continuous_id.smul continuous_const).continuousOn) fun s hs ↦ hγ_mem s hs)
  obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc' zero_le_one hcont
    ⟨by simpa [γ] using hlt.le,
      by simpa [γ, u, z₀] using (hu_pos (1 / 2) ⟨by norm_num, by norm_num⟩).le⟩
  exact him_ne (γ s) (hγ_mem s hs_mem) (hγ_im s hs_mem) hs_zero

/-- The Cayley–Carathéodory kernel `z ↦ (1 + z) / (1 - z)` is a Ma–Minda function. -/
theorem isMaMindaFunction_cayleyCaratheodoryKernel :
    IsMaMindaFunction cayleyCaratheodoryKernel := by
  have hcar := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hcar_d := (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hcar).1).1
  have hd0 : deriv cayleyCaratheodoryKernel 0 = 2 := by
    simpa [iteratedDeriv_one] using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  refine ⟨hcar_d, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, cayleyCaratheodoryKernel_zero,
    by rw [hd0]; norm_num, by rw [hd0]; simp, fun _ hz ↦ hcar.re_pos hz, fun z _ ↦ ?_, ?_⟩
  · have hne1 : 1 - z₁ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)).ne_zero
    have hne2 : 1 - z₂ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)).ne_zero
    simp only [cayleyCaratheodoryKernel_apply] at heq; rw [div_eq_div_iff hne1 hne2] at heq
    have h2 : (2 : ℂ) * (z₁ - z₂) = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · simp [cayleyCaratheodoryKernel_apply]
  · rintro _ ⟨w, hw, rfl⟩ a b ha hb hab
    let u : ℂ := a • (1 : ℂ) + b • cayleyCaratheodoryKernel w
    have hre_pos : 0 < u.re := by
      simp only [u, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        mul_one]
      rcases eq_or_lt_of_le hb with rfl | _
      · linarith
      · nlinarith [hcar.re_pos hw]
    have hden : u + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at hre; linarith
    refine ⟨(u - 1) / (u + 1), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
      have hdiff : ‖u + 1‖ ^ 2 - ‖u - 1‖ ^ 2 = 4 * u.re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im,
          one_im]
        ring
      nlinarith [hre_pos, norm_nonneg (u - 1), norm_pos_iff.mpr hden]
    · have h1z : 1 - (u - 1) / (u + 1) ≠ 0 := by
        rw [show 1 - (u - 1) / (u + 1) = 2 / (u + 1) by field_simp [hden]; ring]
        exact div_ne_zero (by norm_num) hden
      rw [cayleyCaratheodoryKernel_apply]; field_simp [hden, h1z]; dsimp [u]; ring

/-- The constant function `1` is not a Ma–Minda function. -/
theorem not_isMaMindaFunction_const_one : ¬ IsMaMindaFunction (fun _ ↦ 1) := fun hΦ ↦ by
  have h := hΦ.deriv_zero_re_pos; rw [deriv_const, zero_re] at h; exact lt_irrefl 0 h

/-- Positive non-vacuity witness for `Complex.IsMaMindaFunction`. -/
theorem exists_isMaMindaFunction : ∃ Φ : ℂ → ℂ, IsMaMindaFunction Φ :=
  ⟨cayleyCaratheodoryKernel, isMaMindaFunction_cayleyCaratheodoryKernel⟩

/-- Negative non-tautology witness for `Complex.IsMaMindaFunction`. -/
theorem exists_not_isMaMindaFunction : ∃ Φ : ℂ → ℂ, ¬ IsMaMindaFunction Φ :=
  ⟨fun _ ↦ 1, not_isMaMindaFunction_const_one⟩

end MaMindaFunction

/-! ### Lemma 3.1: Ma–Minda extremal functions $h_\Phi$ and $k_\Phi$ -/

section MaMindaExtremals

/-- The Ma–Minda logarithmic primitive kernel
$q_\Phi(z) = \int_0^z \frac{\Phi(w) - 1}{w}\,dw = z \int_0^1 \mathrm{dslope}\,\Phi\,0\,(t z)\,dt$.
-/
noncomputable def maMindaLogKernel (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ t in (0 : ℝ)..1, dslope Φ 0 ((t : ℂ) * z)

/-- Definitional formula for `Complex.maMindaLogKernel`. -/
theorem maMindaLogKernel_def (Φ : ℂ → ℂ) :
    maMindaLogKernel Φ = fun z ↦ z * ∫ t in (0 : ℝ)..1, dslope Φ 0 ((t : ℂ) * z) := by rfl

/-- At `z = 0`, `Complex.maMindaLogKernel Φ 0 = 0`. -/
@[simp]
theorem maMindaLogKernel_zero (Φ : ℂ → ℂ) : maMindaLogKernel Φ 0 = 0 := by
  simp [maMindaLogKernel_def]

/-- Primitive property of `maMindaLogKernel`: for `Φ ∈ IsMaMindaFunction` and
`z ∈ Metric.ball (0 : ℂ) 1`, `HasDerivAt (maMindaLogKernel Φ) (dslope Φ 0 z) z`. -/
theorem IsMaMindaFunction.hasDerivAt_maMindaLogKernel {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (maMindaLogKernel Φ) (dslope Φ 0 z) z := by
  have hds : DifferentiableOn ℂ (dslope Φ 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hΦ.differentiableOn
  simpa [maMindaLogKernel_def] using hasDerivAt_mul_integral hds hz

/-- `Complex.maMindaLogKernel Φ` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.differentiableOn_maMindaLogKernel {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : DifferentiableOn ℂ (maMindaLogKernel Φ) (Metric.ball 0 1) :=
  fun _ hz ↦ (hΦ.hasDerivAt_maMindaLogKernel hz).differentiableAt.differentiableWithinAt

/-- Fundamental ODE relation for `maMindaLogKernel`: for `z ∈ Metric.ball (0 : ℂ) 1`,
`z * deriv (maMindaLogKernel Φ) z = Φ z - 1`. -/
theorem IsMaMindaFunction.mul_deriv_maMindaLogKernel {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (maMindaLogKernel Φ) z = Φ z - 1 := by
  rw [(hΦ.hasDerivAt_maMindaLogKernel hz).deriv]
  have h := sub_smul_dslope Φ 0 z; rwa [sub_zero, smul_eq_mul, hΦ.map_zero] at h

/-- Conjugate symmetry of `Complex.maMindaLogKernel`: for `z ∈ Metric.ball (0 : ℂ) 1`,
`maMindaLogKernel Φ (conj z) = conj (maMindaLogKernel Φ z)`. -/
theorem IsMaMindaFunction.maMindaLogKernel_conj {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaLogKernel Φ (starRingEnd ℂ z) = starRingEnd ℂ (maMindaLogKernel Φ z) := by
  have hd_conj : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      dslope Φ 0 ((t : ℂ) * starRingEnd ℂ z) = starRingEnd ℂ (dslope Φ 0 ((t : ℂ) * z)) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    by_cases htz : (t : ℂ) * z = 0
    · have htzc : (t : ℂ) * starRingEnd ℂ z = 0 := by
        rcases mul_eq_zero.mp htz with ht0 | rfl <;> simp_all
      rw [htz, htzc, dslope_same, hΦ.deriv_zero_eq_ofReal, Complex.conj_ofReal]
    · have htzc : (t : ℂ) * starRingEnd ℂ z ≠ 0 := fun h ↦ htz (by
        rcases mul_eq_zero.mp h with h1 | h2 <;> simp_all)
      rw [dslope_of_ne _ htz, dslope_of_ne _ htzc, slope_def_field, slope_def_field, sub_zero,
        sub_zero, hΦ.map_zero, show (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ ((t : ℂ) * z) by
          simp, hΦ.conj_symm (ofReal_mul_mem_ball ht hz)]
      simp
  rw [maMindaLogKernel_def]; dsimp only
  rw [intervalIntegral.integral_congr hd_conj, intervalIntegral.intervalIntegral_conj, ← map_mul]

/-- For `x ∈ (-1, 1)`, `maMindaLogKernel Φ x` is real (`im = 0`). -/
theorem IsMaMindaFunction.maMindaLogKernel_ofReal_im_eq_zero {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (maMindaLogKernel Φ x).im = 0 := by
  have hc := hΦ.maMindaLogKernel_conj (ofReal_mem_ball hx)
  rw [Complex.conj_ofReal] at hc; exact Complex.conj_eq_iff_im.mp hc.symm

/-- Real-axis monotonicity: `x ↦ (maMindaLogKernel Φ x).re` is strictly increasing on `(-1, 1)`.
-/
theorem IsMaMindaFunction.strictMonoOn_re_maMindaLogKernel_ofReal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun x : ℝ ↦ (maMindaLogKernel Φ x).re) (Set.Ioo (-1 : ℝ) 1) := by
  have hΦ_diff_re : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (Φ (t : ℂ)).re - 1) (deriv Φ (x : ℂ)).re x := fun x hx ↦
    (hasDerivAt_re (hΦ.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (ofReal_mem_ball hx))).hasDerivAt.comp_ofReal).sub_const 1
  have hΦ_re_ne : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≠ 0 → (Φ (x : ℂ)).re - 1 ≠ 0 := fun x hx hx0 h0 ↦ by
    have hΦx : Φ (x : ℂ) = 1 :=
      Complex.ext (by rw [Complex.one_re]; linarith) (hΦ.ofReal_im_eq_zero hx)
    have hxeq := congrArg Complex.re (hΦ.injOn (ofReal_mem_ball hx) (mem_ball_self one_pos)
      (hΦx.trans hΦ.map_zero.symm))
    simp only [ofReal_re, zero_re] at hxeq; exact hx0 hxeq
  have hpos_right : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < (Φ (x : ℂ)).re - 1 :=
    pos_on_Ioo_of_deriv_pos_zero (by norm_num)
      (fun t ht ↦ (hΦ_diff_re t ht).continuousAt.continuousWithinAt)
      (by simp [hΦ.map_zero]) (hΦ_diff_re 0 ⟨by norm_num, by norm_num⟩)
      hΦ.deriv_zero_re_pos hΦ_re_ne
  have hneg_left : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, (Φ (x : ℂ)).re - 1 < 0 := fun x hx ↦ by
    let v : ℝ → ℝ := fun t ↦ -((Φ ((-t : ℝ) : ℂ)).re - 1)
    have hd_v : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (deriv Φ ((-t : ℝ) : ℂ)).re t :=
      fun t ht ↦ (((hΦ_diff_re (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
        (hasDerivAt_neg t)).neg).congr_deriv (by ring)
    have hv_pos := pos_on_Ioo_of_deriv_pos_zero (by norm_num)
      (fun t ht ↦ (hd_v t ht).continuousAt.continuousWithinAt) (by simp [v, hΦ.map_zero])
      (by simpa using hd_v 0 ⟨by norm_num, by norm_num⟩) hΦ.deriv_zero_re_pos fun t ht ht0 ↦ by
        dsimp only [v]; rw [neg_ne_zero]
        exact hΦ_re_ne (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (neg_ne_zero.mpr ht0)
    simpa [v] using hv_pos (-x) ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (maMindaLogKernel Φ t).re) (dslope Φ 0 (x : ℂ)).re x :=
    fun x hx ↦ hasDerivAt_re (hΦ.hasDerivAt_maMindaLogKernel (ofReal_mem_ball hx)).comp_ofReal
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx_neg.ne), slope_def_field, sub_zero,
      hΦ.map_zero, div_ofReal_re, sub_re, one_re]
    exact div_pos_of_neg_of_neg (hneg_left x ⟨hx.1, hx_neg⟩) hx_neg
  · simpa [dslope_same] using hΦ.deriv_zero_re_pos
  · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), slope_def_field, sub_zero,
      hΦ.map_zero, div_ofReal_re, sub_re, one_re]
    exact div_pos (hpos_right x ⟨hx_pos, hx.2⟩) hx_pos

/-- Angular monotonicity: for `r ∈ (0, 1)`, `θ ↦ (maMindaLogKernel Φ (r * exp (θ * I))).re` is
strictly decreasing on `[0, π]`. -/
theorem IsMaMindaFunction.strictAntiOn_re_maMindaLogKernel_circle {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun θ : ℝ ↦ (maMindaLogKernel Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re)
      (Set.Icc 0 Real.pi) := by
  let γ : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  have hγ_ne : ∀ θ : ℝ, γ θ ≠ 0 := fun θ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Complex.exp_ne_zero _)
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (I * γ θ) θ := fun θ ↦
    (((by simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I θ).cexp).const_mul (r : ℂ)).congr_deriv
      (by dsimp [γ]; ring)
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ (maMindaLogKernel Φ (γ s)).re) (-(Φ (γ θ)).im) θ := fun θ ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ maMindaLogKernel Φ (γ s)) ((Φ (γ θ) - 1) * I) θ :=
      ((hΦ.hasDerivAt_maMindaLogKernel (hγ_mem θ)).scomp θ (hγ_deriv θ)).congr_deriv (by
        rw [smul_eq_mul, dslope_of_ne _ (hγ_ne θ), slope_def_field, sub_zero, hΦ.map_zero]
        have hne := hγ_ne θ; field_simp [hne])
    exact (hasDerivAt_re hq).congr_deriv (by simp)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
    (fun θ _ ↦ (hderiv θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; rw [(hderiv θ).deriv, neg_lt_zero]
  refine hΦ.im_pos_of_im_pos (hγ_mem θ) ?_
  dsimp [γ]; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma re_maMindaLogKernel_eq_abs_arg {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    (maMindaLogKernel Φ w).re =
      (maMindaLogKernel Φ ((‖w‖ : ℂ) * Complex.exp (((|Complex.arg w| : ℝ) : ℂ) * I))).re := by
  have hpolar : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  rcases le_total 0 (Complex.arg w) with hθ | hθ
  · nth_rw 1 [hpolar]; rw [abs_of_nonneg hθ]
  · rw [abs_of_nonpos hθ]
    have hc : (‖w‖ : ℂ) * Complex.exp (((-Complex.arg w : ℝ) : ℂ) * I) = starRingEnd ℂ w := by
      nth_rw 3 [hpolar]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, Complex.ofReal_neg]
    rw [hc, hΦ.maMindaLogKernel_conj (mem_ball_zero_iff.mpr hw)]; simp

/-- Sharp real-part bounds for `maMindaLogKernel Φ` on `Metric.closedBall (0 : ℂ) r` (`0 ≤ r < 1`).
-/
theorem IsMaMindaFunction.re_maMindaLogKernel_bounds {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    (maMindaLogKernel Φ (-r)).re ≤ (maMindaLogKernel Φ w).re ∧
      (maMindaLogKernel Φ w).re ≤ (maMindaLogKernel Φ r).re := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · obtain rfl : w = 0 := norm_le_zero_iff.mp hw; simp
  have hm := hΦ.strictMonoOn_re_maMindaLogKernel_ofReal
  have h0m : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · have h1 := (hm (⟨by linarith, by linarith⟩ : -r ∈ Set.Ioo (-1 : ℝ) 1) h0m (by linarith)).le
    have h2 := (hm h0m (⟨by linarith, hr1⟩ : r ∈ Set.Ioo (-1 : ℝ) 1) hr_pos).le
    simp only [ofReal_zero, maMindaLogKernel_zero, zero_re] at h1 h2
    exact ⟨by simpa [ofReal_neg] using h1, by simpa using h2⟩
  · let ρ : ℝ := ‖w‖; have hρ0 : 0 < ρ := norm_pos_iff.mpr hw0; have hρ1 : ρ < 1 := hw.trans_lt hr1
    have hα : |Complex.arg w| ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩⟩
    have hanti := hΦ.strictAntiOn_re_maMindaLogKernel_circle ⟨hρ0, hρ1⟩
    have hweq := re_maMindaLogKernel_eq_abs_arg hΦ hρ1
    have hρ_low : (maMindaLogKernel Φ ((-ρ : ℝ) : ℂ)).re ≤ (maMindaLogKernel Φ w).re := by
      have h1 := hanti.antitoneOn hα (Set.right_mem_Icc.mpr Real.pi_pos.le) hα.2
      rw [← hweq] at h1; simpa [Complex.exp_pi_mul_I, ofReal_neg] using h1
    have hρ_hi : (maMindaLogKernel Φ w).re ≤ (maMindaLogKernel Φ (ρ : ℂ)).re := by
      have h1 := hanti.antitoneOn (Set.left_mem_Icc.mpr Real.pi_pos.le) hα hα.1
      rw [← hweq] at h1; simpa using h1
    simpa [ofReal_neg] using And.intro
      ((hm.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (neg_le_neg hw)).trans hρ_low)
      (hρ_hi.trans (hm.monotoneOn ⟨by linarith, hρ1⟩ ⟨by linarith, hr1⟩ hw))

/-- Equality characterization in `IsMaMindaFunction.re_maMindaLogKernel_bounds` for `0 < r < 1`:
upper equality holds only at `w = r`, and lower equality holds only at `w = -r`. -/
theorem IsMaMindaFunction.eq_ofReal_of_re_maMindaLogKernel_eq {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ((maMindaLogKernel Φ w).re = (maMindaLogKernel Φ r).re → w = (r : ℂ)) ∧
      ((maMindaLogKernel Φ w).re = (maMindaLogKernel Φ (-r)).re → w = -(r : ℂ)) := by
  have hm := hΦ.strictMonoOn_re_maMindaLogKernel_ofReal
  have hnr : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0m : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrm : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hnorm_eq : ∀ s : ℝ, (maMindaLogKernel Φ w).re = (maMindaLogKernel Φ (s : ℂ)).re →
      s = r ∨ s = -r → ‖w‖ = r := fun s hs hsr ↦ by
    have hw0 : w ≠ 0 := by
      rintro rfl; rcases hsr with rfl | rfl
      · exact (hm h0m hrm hr0).ne (by simpa using hs)
      · exact (hm hnr h0m (by linarith)).ne (by simpa using hs.symm)
    have hρ0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0; have hρ1 : ‖w‖ < 1 := hw.trans_lt hr1
    have hbd := hΦ.re_maMindaLogKernel_bounds hρ0.le hρ1 (le_refl ‖w‖)
    by_contra hne; have hlt_r := lt_of_le_of_ne hw hne
    rcases hsr with rfl | rfl
    · have := hm ⟨by linarith, hρ1⟩ hrm hlt_r; linarith [hbd.2]
    · have := hm hnr ⟨by linarith, by linarith⟩ (by linarith : -r < -‖w‖)
      simp only [ofReal_neg] at this hs hbd; linarith [hbd.1]
  have hanti := hΦ.strictAntiOn_re_maMindaLogKernel_circle ⟨hr0, hr1⟩
  have hα : |Complex.arg w| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩⟩
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hwr := hnorm_eq r heq (Or.inl rfl)
    have hweq := re_maMindaLogKernel_eq_abs_arg hΦ (hw.trans_lt hr1); rw [hwr] at hweq
    have hα0 : |Complex.arg w| = 0 := by
      by_contra hne
      have hlt := hanti (Set.left_mem_Icc.mpr Real.pi_pos.le) hα (lt_of_le_of_ne hα.1 (Ne.symm hne))
      dsimp only at hlt; rw [← hweq] at hlt
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hlt; linarith
    simpa [hwr, abs_eq_zero.mp hα0] using (Complex.norm_mul_exp_arg_mul_I w).symm
  · have hwr := hnorm_eq (-r) (by simpa [ofReal_neg] using heq) (Or.inr rfl)
    have hweq := re_maMindaLogKernel_eq_abs_arg hΦ (hw.trans_lt hr1); rw [hwr] at hweq
    have hαπ : |Complex.arg w| = Real.pi := by
      by_contra hne
      have hlt := hanti hα (Set.right_mem_Icc.mpr Real.pi_pos.le) (lt_of_le_of_ne hα.2 hne)
      dsimp only at hlt; rw [← hweq] at hlt
      simp only [Complex.exp_pi_mul_I, mul_neg, mul_one] at hlt; linarith
    have hargπ : Complex.arg w = Real.pi :=
      (abs_eq Real.pi_pos.le |>.mp hαπ).elim id fun h ↦ by
        exfalso; linarith [Complex.neg_pi_lt_arg w]
    have hpol : w = (r : ℂ) * Complex.exp ((Real.pi : ℂ) * I) := by
      simpa [hwr, hargπ] using (Complex.norm_mul_exp_arg_mul_I w).symm
    simpa [Complex.exp_pi_mul_I] using hpol

/-- The Ma–Minda starlike extremal function $h_\Phi(z) = z \exp(q_\Phi(z))$. -/
noncomputable def maMindaStarlikeExtremal (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp (maMindaLogKernel Φ z)

/-- Definitional formula for `Complex.maMindaStarlikeExtremal`. -/
theorem maMindaStarlikeExtremal_def (Φ : ℂ → ℂ) :
    maMindaStarlikeExtremal Φ = fun z ↦ z * Complex.exp (maMindaLogKernel Φ z) := by rfl

/-- Pointwise evaluation formula for `Complex.maMindaStarlikeExtremal`. -/
@[simp, grind =]
theorem maMindaStarlikeExtremal_apply (Φ : ℂ → ℂ) (z : ℂ) :
    maMindaStarlikeExtremal Φ z = z * Complex.exp (maMindaLogKernel Φ z) := by rfl

/-- At `z = 0`, `Complex.maMindaStarlikeExtremal Φ 0 = 0`. -/
theorem maMindaStarlikeExtremal_zero (Φ : ℂ → ℂ) : maMindaStarlikeExtremal Φ 0 = 0 := by
  simp [maMindaStarlikeExtremal_apply]

/-- Derivative of `Complex.maMindaStarlikeExtremal Φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.hasDerivAt_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (maMindaStarlikeExtremal Φ) (Complex.exp (maMindaLogKernel Φ z) * Φ z) z := by
  refine ((hasDerivAt_id z).mul (hΦ.hasDerivAt_maMindaLogKernel hz).cexp).congr_deriv ?_
  have hode := sub_smul_dslope Φ 0 z; rw [sub_zero, smul_eq_mul, hΦ.map_zero] at hode
  calc 1 * Complex.exp (maMindaLogKernel Φ z) +
        z * (Complex.exp (maMindaLogKernel Φ z) * dslope Φ 0 z)
      = Complex.exp (maMindaLogKernel Φ z) * (1 + z * dslope Φ 0 z) := by ring
    _ = Complex.exp (maMindaLogKernel Φ z) * Φ z := by rw [hode]; ring

/-- Difference quotient of `maMindaStarlikeExtremal Φ` at `0`:
`dslope (maMindaStarlikeExtremal Φ) 0 z = Complex.exp (maMindaLogKernel Φ z)` on `ball 0 1`. -/
theorem IsMaMindaFunction.dslope_maMindaStarlikeExtremal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    Set.EqOn (dslope (maMindaStarlikeExtremal Φ) 0)
      (fun z ↦ Complex.exp (maMindaLogKernel Φ z)) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0; simp [(hΦ.hasDerivAt_maMindaStarlikeExtremal hz).deriv, hΦ.map_zero]
  · simp [dslope_of_ne _ hz0, slope_def_field, hz0]

/-- Normalized logarithmic derivative identity for `maMindaStarlikeExtremal Φ`:
`logDerivNormalized (maMindaStarlikeExtremal Φ) z = Φ z` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.logDerivNormalized_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (maMindaStarlikeExtremal Φ) z = Φ z := by
  have hnorm : IsNormalizedAnalytic (maMindaStarlikeExtremal Φ) := isNormalizedAnalytic_iff.mpr
    ⟨fun _ hw ↦ (hΦ.hasDerivAt_maMindaStarlikeExtremal hw).differentiableAt.differentiableWithinAt,
      maMindaStarlikeExtremal_zero Φ, by
        simp [(hΦ.hasDerivAt_maMindaStarlikeExtremal (mem_ball_self one_pos)).deriv, hΦ.map_zero]⟩
  have hdne : dslope (maMindaStarlikeExtremal Φ) 0 z ≠ 0 := by
    rw [hΦ.dslope_maMindaStarlikeExtremal hz]; exact Complex.exp_ne_zero _
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz hdne,
    (hΦ.hasDerivAt_maMindaStarlikeExtremal hz).deriv, hΦ.dslope_maMindaStarlikeExtremal hz,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- **Lemma 3.1(a):** For every Ma–Minda function `Φ`, `maMindaStarlikeExtremal Φ` belongs to
`Complex.IsMaMindaStarlike Φ`. -/
theorem IsMaMindaFunction.isMaMindaStarlike_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : IsMaMindaStarlike Φ (maMindaStarlikeExtremal Φ) :=
  isMaMindaStarlike_iff.mpr ⟨isNormalizedAnalytic_iff.mpr
    ⟨fun _ hz ↦ (hΦ.hasDerivAt_maMindaStarlikeExtremal hz).differentiableAt.differentiableWithinAt,
      maMindaStarlikeExtremal_zero Φ, by
        simp [(hΦ.hasDerivAt_maMindaStarlikeExtremal (mem_ball_self one_pos)).deriv, hΦ.map_zero]⟩,
    fun z hz ↦ by rw [hΦ.dslope_maMindaStarlikeExtremal hz]; exact Complex.exp_ne_zero _,
    (IsSubordinate.refl Φ).congr_left fun z hz ↦
      (hΦ.logDerivNormalized_maMindaStarlikeExtremal hz).symm⟩

/-- Every `maMindaStarlikeExtremal Φ` is normalized schlicht (`Complex.IsSchlicht`). -/
theorem IsMaMindaFunction.isSchlicht_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : IsSchlicht (maMindaStarlikeExtremal Φ) :=
  hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isSchlicht hΦ.isNormalizedCaratheodory

/-- **Uniqueness of $h_\Phi$ (Lemma 3.1):** any `h ∈ Complex.IsNormalizedAnalytic` with
nowhere-vanishing `dslope h 0` satisfying `logDerivNormalized h z = Φ z` on `Metric.ball 0 1`
agrees with `maMindaStarlikeExtremal Φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.eqOn_maMindaStarlikeExtremal_of_logDerivNormalized_eq {Φ h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hh : IsNormalizedAnalytic h)
    (hh_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope h 0 z ≠ 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized h z = Φ z) :
    Set.EqOn h (maMindaStarlikeExtremal Φ) (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ dslope h 0 z * Complex.exp (-maMindaLogKernel Φ z)
  have hmul_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (dslope h 0) z = z * (dslope Φ 0 z * dslope h 0 z) := fun z hz ↦ by
    have h1 := heq z hz; rw [logDerivNormalized_def] at h1
    have h2 : z * deriv (dslope h 0) z / dslope h 0 z = Φ z - 1 := by linear_combination h1
    rw [div_eq_iff (hh_ne z hz)] at h2
    have h3 := sub_smul_dslope Φ 0 z; rw [sub_zero, smul_eq_mul, hΦ.map_zero] at h3
    rw [h2, ← h3]; ring
  have hd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (dslope h 0) z = dslope Φ 0 z * dslope h 0 z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have hds_Φ : DifferentiableOn ℂ (dslope Φ 0) (Metric.ball 0 1) :=
        (_root_.Complex.differentiableOn_dslope
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hΦ.differentiableOn
      have h0n : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
      have hlim : Tendsto (fun w : ℂ ↦ deriv (dslope h 0) w - dslope Φ 0 w * dslope h 0 w)
          (𝓝[≠] 0) (𝓝 (deriv (dslope h 0) 0 - dslope Φ 0 0 * dslope h 0 0)) :=
        (((hh.differentiableOn_dslope.deriv isOpen_ball).differentiableAt h0n).continuousAt.sub
          ((hds_Φ.differentiableAt h0n).continuousAt.mul
            (hh.differentiableOn_dslope.differentiableAt h0n).continuousAt)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hzv : ∀ᶠ w : ℂ in 𝓝[≠] 0, 0 = deriv (dslope h 0) w - dslope Φ 0 w * dslope h 0 w := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h0n] with w hw0 hw
        exact (sub_eq_zero.mpr (mul_left_cancel₀ hw0 (hmul_eq w hw))).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzv))
    · exact mul_left_cancel₀ hz0 (hmul_eq z hz)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 z := fun z hz ↦
    (((hh.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hΦ.hasDerivAt_maMindaLogKernel hz).neg.cexp).congr_deriv (by rw [hd_eq z hz]; ring)
  intro z hz
  have hgz : g z = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hg_deriv w hw).deriv) hz (mem_ball_self one_pos)).trans (by
      simp [g, hh.deriv_zero])
  have hds := (mul_eq_one_iff_eq_inv₀ (Complex.exp_ne_zero (-maMindaLogKernel Φ z))).mp hgz
  rw [hh.eq_mul_dslope z, show dslope h 0 z = Complex.exp (maMindaLogKernel Φ z) by
    simpa [g, Complex.exp_neg] using hds, maMindaStarlikeExtremal_apply]

/-- Conjugate symmetry of `maMindaStarlikeExtremal Φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.maMindaStarlikeExtremal_conj {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaStarlikeExtremal Φ (starRingEnd ℂ z) =
      starRingEnd ℂ (maMindaStarlikeExtremal Φ z) := by
  simp only [maMindaStarlikeExtremal_apply, map_mul, hΦ.maMindaLogKernel_conj hz,
    ← Complex.exp_conj]

/-- Every Taylor coefficient at `0` of `maMindaStarlikeExtremal Φ` is real (`im = 0`). -/
theorem IsMaMindaFunction.taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (n : ℕ) :
    (taylorCoeffZero (maMindaStarlikeExtremal Φ) n).im = 0 :=
  taylorCoeffZero_im_eq_zero_of_conj_symm
    hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic.differentiableOn
    (fun _ hz ↦ hΦ.maMindaStarlikeExtremal_conj hz) n

/-- Real-axis values of `maMindaStarlikeExtremal Φ` for `x ∈ (-1, 1)`. -/
theorem IsMaMindaFunction.maMindaStarlikeExtremal_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    maMindaStarlikeExtremal Φ x = ((x * Real.exp (maMindaLogKernel Φ x).re : ℝ) : ℂ) := by
  have hq : maMindaLogKernel Φ x = ((maMindaLogKernel Φ x).re : ℂ) :=
    Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hx)
  rw [maMindaStarlikeExtremal_apply]
  conv_lhs => rw [hq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- The Ma–Minda convex extremal function
$k_\Phi(z) = \int_0^z \frac{h_\Phi(w)}{w}\,dw = \int_0^1 z \exp(q_\Phi(t z))\,dt$. -/
noncomputable def maMindaConvexExtremal (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * Complex.exp (maMindaLogKernel Φ ((t : ℂ) * z))

/-- Definitional formula for `Complex.maMindaConvexExtremal`. -/
theorem maMindaConvexExtremal_def (Φ : ℂ → ℂ) :
    maMindaConvexExtremal Φ =
      fun z ↦ ∫ t in (0 : ℝ)..1, z * Complex.exp (maMindaLogKernel Φ ((t : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula for `Complex.maMindaConvexExtremal`. -/
@[simp, grind =]
theorem maMindaConvexExtremal_apply (Φ : ℂ → ℂ) (z : ℂ) :
    maMindaConvexExtremal Φ z =
      ∫ t in (0 : ℝ)..1, z * Complex.exp (maMindaLogKernel Φ ((t : ℂ) * z)) := by rfl

/-- At `z = 0`, `Complex.maMindaConvexExtremal Φ 0 = 0`. -/
theorem maMindaConvexExtremal_zero (Φ : ℂ → ℂ) : maMindaConvexExtremal Φ 0 = 0 := by
  simp [maMindaConvexExtremal_apply]

/-- Derivative of `maMindaConvexExtremal Φ` on `Metric.ball (0 : ℂ) 1`:
`HasDerivAt (maMindaConvexExtremal Φ) (Complex.exp (maMindaLogKernel Φ z)) z`. -/
theorem IsMaMindaFunction.hasDerivAt_maMindaConvexExtremal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (maMindaConvexExtremal Φ) (Complex.exp (maMindaLogKernel Φ z)) z := by
  simpa [maMindaConvexExtremal_def] using
    hasDerivAt_integral_mul hΦ.differentiableOn_maMindaLogKernel.cexp hz

/-- `deriv (maMindaConvexExtremal Φ)` equals `dslope (maMindaStarlikeExtremal Φ) 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.deriv_maMindaConvexExtremal_eq_dslope {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (maMindaConvexExtremal Φ) z = dslope (maMindaStarlikeExtremal Φ) 0 z := by
  rw [(hΦ.hasDerivAt_maMindaConvexExtremal hz).deriv, hΦ.dslope_maMindaStarlikeExtremal hz]

/-- Alexander relation: `z * deriv (maMindaConvexExtremal Φ) z = maMindaStarlikeExtremal Φ z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.mul_deriv_maMindaConvexExtremal_eq {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (maMindaConvexExtremal Φ) z = maMindaStarlikeExtremal Φ z := by
  rw [(hΦ.hasDerivAt_maMindaConvexExtremal hz).deriv, maMindaStarlikeExtremal_apply]

/-- Convexity differential identity: for `z ∈ Metric.ball (0 : ℂ) 1`,
`1 + z * deriv (deriv (maMindaConvexExtremal Φ)) z / deriv (maMindaConvexExtremal Φ) z = Φ z`. -/
theorem IsMaMindaFunction.one_add_mul_deriv_div_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv (maMindaConvexExtremal Φ)) z / deriv (maMindaConvexExtremal Φ) z =
      Φ z := by
  have heq : Set.EqOn (deriv (maMindaConvexExtremal Φ))
      (fun w ↦ Complex.exp (maMindaLogKernel Φ w)) (Metric.ball 0 1) :=
    fun w hw ↦ (hΦ.hasDerivAt_maMindaConvexExtremal hw).deriv
  have hd2 : deriv (deriv (maMindaConvexExtremal Φ)) z =
      Complex.exp (maMindaLogKernel Φ z) * deriv (maMindaLogKernel Φ) z := by
    rw [deriv_eqOn_ball heq hz, ((hΦ.hasDerivAt_maMindaLogKernel hz).cexp).deriv,
      (hΦ.hasDerivAt_maMindaLogKernel hz).deriv]
  rw [heq hz, hd2]; dsimp only
  rw [← mul_assoc, mul_comm z _, mul_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hode := hΦ.mul_deriv_maMindaLogKernel hz; linear_combination hode

/-- **Lemma 3.1(b):** For every Ma–Minda function `Φ`, `maMindaConvexExtremal Φ` belongs to
`Complex.IsMaMindaConvex Φ`. -/
theorem IsMaMindaFunction.isMaMindaConvex_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : IsMaMindaConvex Φ (maMindaConvexExtremal Φ) :=
  isMaMindaConvex_iff.mpr ⟨isNormalizedAnalytic_iff.mpr
    ⟨fun _ hz ↦ (hΦ.hasDerivAt_maMindaConvexExtremal hz).differentiableAt.differentiableWithinAt,
      maMindaConvexExtremal_zero Φ, by
        simp [(hΦ.hasDerivAt_maMindaConvexExtremal (mem_ball_self one_pos)).deriv]⟩,
    fun z hz ↦ by rw [(hΦ.hasDerivAt_maMindaConvexExtremal hz).deriv]; exact Complex.exp_ne_zero _,
    (IsSubordinate.refl Φ).congr_left fun z hz ↦
      (hΦ.one_add_mul_deriv_div_maMindaConvexExtremal hz).symm⟩

/-- Every `maMindaConvexExtremal Φ` is normalized schlicht (`Complex.IsSchlicht`). -/
theorem IsMaMindaFunction.isSchlicht_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : IsSchlicht (maMindaConvexExtremal Φ) :=
  hΦ.isMaMindaConvex_maMindaConvexExtremal.isSchlicht hΦ.isNormalizedCaratheodory

/-- **Uniqueness of $k_\Phi$ (Lemma 3.1):** any `k ∈ Complex.IsNormalizedAnalytic` with
nowhere-vanishing `deriv k` satisfying `1 + z * deriv (deriv k) z / deriv k z = Φ z` on
`Metric.ball 0 1` agrees with `maMindaConvexExtremal Φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.eqOn_maMindaConvexExtremal_of_eq {Φ k : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hk : IsNormalizedAnalytic k)
    (hk_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv k z ≠ 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv (deriv k) z / deriv k z = Φ z) :
    Set.EqOn k (maMindaConvexExtremal Φ) (Metric.ball 0 1) := by
  let h : ℂ → ℂ := fun z ↦ z * deriv k z
  have hdiff_k' : DifferentiableOn ℂ (deriv k) (Metric.ball 0 1) :=
    hk.differentiableOn.deriv isOpen_ball
  have hh_norm : IsNormalizedAnalytic h := isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_id.mul hdiff_k', by simp [h], by
      have hd0 : HasDerivAt h (1 * deriv k 0 + 0 * deriv (deriv k) 0) 0 :=
        (hasDerivAt_id 0).mul
          (hdiff_k'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      simpa [hk.deriv_zero] using hd0.deriv⟩
  have hds_h : Set.EqOn (dslope h 0) (deriv k) (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hh_norm.deriv_zero, hk.deriv_zero]
    · simp [h, dslope_of_ne _ hz0, slope_def_field, hz0]
  have hh_eq : Set.EqOn h (maMindaStarlikeExtremal Φ) (Metric.ball 0 1) :=
    hΦ.eqOn_maMindaStarlikeExtremal_of_logDerivNormalized_eq hh_norm
      (fun z hz ↦ by rw [hds_h hz]; exact hk_ne z hz) fun z hz ↦ by
        rw [logDerivNormalized_def, deriv_eqOn_ball hds_h hz, hds_h hz]; exact heq z hz
  have hd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv k z = deriv (maMindaConvexExtremal Φ) z :=
    fun z hz ↦ by
      rw [← hds_h hz, hΦ.deriv_maMindaConvexExtremal_eq_dslope hz]
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, dslope_same, hh_norm.deriv_zero,
          (hΦ.hasDerivAt_maMindaStarlikeExtremal (mem_ball_self one_pos)).deriv]
        simp [hΦ.map_zero]
      · simp [dslope_of_ne _ hz0, slope_def_field, hh_eq hz, hh_norm.map_zero]
  have hd_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ k w - maMindaConvexExtremal Φ w) 0 z := fun z hz ↦
    ((hk.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub
      (hΦ.hasDerivAt_maMindaConvexExtremal hz)).congr_deriv (by
        rw [hd_eq z hz, (hΦ.hasDerivAt_maMindaConvexExtremal hz).deriv, sub_self])
  intro z hz
  exact sub_eq_zero.mp ((isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hd_diff w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd_diff w hw).deriv) hz (mem_ball_self one_pos)).trans (by simp [hk.map_zero]))

/-- Conjugate symmetry of `maMindaConvexExtremal Φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaFunction.maMindaConvexExtremal_conj {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaConvexExtremal Φ (starRingEnd ℂ z) = starRingEnd ℂ (maMindaConvexExtremal Φ z) := by
  have hconj : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      starRingEnd ℂ z * Complex.exp (maMindaLogKernel Φ ((t : ℂ) * starRingEnd ℂ z)) =
        starRingEnd ℂ (z * Complex.exp (maMindaLogKernel Φ ((t : ℂ) * z))) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ ((t : ℂ) * z) by simp,
      hΦ.maMindaLogKernel_conj (ofReal_mul_mem_ball ht hz), Complex.exp_conj, ← map_mul]
  rw [maMindaConvexExtremal_apply, intervalIntegral.integral_congr hconj,
    intervalIntegral.intervalIntegral_conj, maMindaConvexExtremal_apply]

/-- Every Taylor coefficient at `0` of `maMindaConvexExtremal Φ` is real (`im = 0`). -/
theorem IsMaMindaFunction.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (n : ℕ) :
    (taylorCoeffZero (maMindaConvexExtremal Φ) n).im = 0 :=
  taylorCoeffZero_im_eq_zero_of_conj_symm
    hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
    (fun _ hz ↦ hΦ.maMindaConvexExtremal_conj hz) n

/-- For `x ∈ (-1, 1)`, `maMindaConvexExtremal Φ x` is real (`im = 0`). -/
theorem IsMaMindaFunction.maMindaConvexExtremal_ofReal_im_eq_zero {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (maMindaConvexExtremal Φ x).im = 0 := by
  have hc := hΦ.maMindaConvexExtremal_conj (ofReal_mem_ball hx)
  rw [Complex.conj_ofReal] at hc; exact Complex.conj_eq_iff_im.mp hc.symm

/-- Real-axis monotonicity: `x ↦ (maMindaConvexExtremal Φ x).re` is strictly increasing on
`(-1, 1)`. -/
theorem IsMaMindaFunction.strictMonoOn_re_maMindaConvexExtremal_ofReal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun x : ℝ ↦ (maMindaConvexExtremal Φ x).re) (Set.Ioo (-1 : ℝ) 1) := by
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (maMindaConvexExtremal Φ t).re)
        (Real.exp (maMindaLogKernel Φ x).re) x := fun x hx ↦ by
    have hq : maMindaLogKernel Φ x = ((maMindaLogKernel Φ x).re : ℂ) :=
      Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hx)
    have hre : (Complex.exp (maMindaLogKernel Φ x)).re = Real.exp (maMindaLogKernel Φ x).re := by
      conv_lhs => rw [hq, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact (hasDerivAt_re (hΦ.hasDerivAt_maMindaConvexExtremal
      (ofReal_mem_ball hx)).comp_ofReal).congr_deriv hre
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]; exact Real.exp_pos _

/-- Real-axis norms and signed real-part identities for `maMindaConvexExtremal Φ` and
`maMindaStarlikeExtremal Φ` on `[0, 1)`. -/
theorem IsMaMindaFunction.extremal_ofReal_signs {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖maMindaStarlikeExtremal Φ r‖ = (maMindaStarlikeExtremal Φ r).re ∧
      ‖maMindaStarlikeExtremal Φ (-r)‖ = -(maMindaStarlikeExtremal Φ (-r)).re ∧
      ‖maMindaConvexExtremal Φ r‖ = (maMindaConvexExtremal Φ r).re ∧
      ‖maMindaConvexExtremal Φ (-r)‖ = -(maMindaConvexExtremal Φ (-r)).re ∧
      ‖deriv (maMindaConvexExtremal Φ) r‖ = Real.exp (maMindaLogKernel Φ r).re ∧
      ‖deriv (maMindaConvexExtremal Φ) (-r)‖ = Real.exp (maMindaLogKernel Φ (-r)).re := by
  have hr_m : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hnr_m : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0m : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm := hΦ.strictMonoOn_re_maMindaConvexExtremal_ofReal
  have hkr : 0 ≤ (maMindaConvexExtremal Φ r).re := by
    simpa using hm.monotoneOn h0m hr_m hr0
  have hknr : (maMindaConvexExtremal Φ (-r)).re ≤ 0 := by
    have h0 := hm.monotoneOn hnr_m h0m (by linarith)
    simp only [ofReal_neg, ofReal_zero, maMindaConvexExtremal_zero, zero_re] at h0; exact h0
  have hs_nr := hΦ.maMindaStarlikeExtremal_ofReal hnr_m
  rw [show ((-r : ℝ) : ℂ) = -(r : ℂ) from ofReal_neg r] at hs_nr
  have hk_nr_im := hΦ.maMindaConvexExtremal_ofReal_im_eq_zero hnr_m
  rw [show ((-r : ℝ) : ℂ) = -(r : ℂ) from ofReal_neg r] at hk_nr_im
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦ.maMindaStarlikeExtremal_ofReal hr_m, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (mul_nonneg hr0 (Real.exp_pos _).le)]
  · rw [hs_nr, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)]
  · rw [show maMindaConvexExtremal Φ r = ((maMindaConvexExtremal Φ r).re : ℂ) from
      Complex.ext rfl (hΦ.maMindaConvexExtremal_ofReal_im_eq_zero hr_m), Complex.norm_real,
      Real.norm_of_nonneg hkr, Complex.ofReal_re]
  · rw [show maMindaConvexExtremal Φ (-r) = ((maMindaConvexExtremal Φ (-r)).re : ℂ) from
      Complex.ext rfl hk_nr_im, Complex.norm_real, Real.norm_of_nonpos hknr, Complex.ofReal_re]
  · rw [(hΦ.hasDerivAt_maMindaConvexExtremal (ofReal_mem_ball hr_m)).deriv, Complex.norm_exp]
  · rw [(hΦ.hasDerivAt_maMindaConvexExtremal
      (by simpa [ofReal_neg] using ofReal_mem_ball hnr_m)).deriv, Complex.norm_exp]

end MaMindaExtremals

/-! ### Lemma 3.3: Ma–Minda starlike subordination, growth, and rotation rigidity -/

section StarlikeGrowth

private lemma norm_exp_neg_ofReal_mul_I (θ : ℝ) : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
  rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_mul_exp (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

private lemma rotation_witness_half (θ : ℝ) :
    let z₀ : ℂ := (1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I)
    z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ ‖z₀‖ = 1 / 2 ∧
      Complex.exp ((θ : ℂ) * I) * z₀ = (1 / 2 : ℝ) := by
  intro z₀
  have hnorm : ‖z₀‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_exp_neg_ofReal_mul_I,
      mul_one]
  refine ⟨⟨mem_ball_zero_iff.mpr (by linarith), fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩,
    hnorm, ?_⟩
  dsimp [z₀]
  rw [mul_left_comm, ← Complex.exp_add, show (θ : ℂ) * I + -(θ : ℂ) * I = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma maMindaLogKernel_injOn_and_starConvex_ball {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    Set.InjOn (maMindaLogKernel Φ) (Metric.ball 0 1) ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, StarConvex ℝ (1 : ℂ) (Φ '' Metric.ball 0 s) := by
  let c : ℝ := (deriv Φ 0).re
  have hc_pos : 0 < c := hΦ.deriv_zero_re_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let g : ℂ → ℂ := fun z ↦ (Φ z - 1) / (c : ℂ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hΦ.differentiableOn.sub_const 1).div_const (c : ℂ)
  have hgd0 : deriv g 0 = 1 := by
    have hd := ((hΦ.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.sub_const 1).div_const (c : ℂ)
    rw [hd.deriv, hΦ.deriv_zero_eq_ofReal, div_self hc_ne]
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr ⟨hg_diff, by simp [g, hΦ.map_zero], hgd0⟩
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ h12 ↦ by
    apply hΦ.injOn hz₁ hz₂
    have hm := congrArg (· * (c : ℂ)) h12
    dsimp [g] at hm; rw [div_mul_cancel₀ _ hc_ne, div_mul_cancel₀ _ hc_ne] at hm
    exact sub_left_inj.mp hm
  have hg_star : StarConvex ℝ (0 : ℂ) (g '' Metric.ball 0 1) := by
    rintro _ ⟨z, hz, rfl⟩ a b ha hb hab
    obtain ⟨w, hw, hweq⟩ := hΦ.starConvex_one ⟨z, hz, rfl⟩ ha hb hab
    refine ⟨w, hw, ?_⟩
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [Complex.real_smul, Complex.real_smul] at hweq
    change (Φ w - 1) / (c : ℂ) = a • (0 : ℂ) + b • ((Φ z - 1) / (c : ℂ))
    rw [smul_zero, zero_add, Complex.real_smul, ← mul_div_assoc]; congr 1
    linear_combination hweq + habc
  have hg_ord0 := (PaperLib.Complex.isStarlikeUnivalent_iff.mpr
    ⟨isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hg_norm, hg_inj⟩,
      hg_star⟩).isStarlikeOfOrder_zero
  have hg_ord0_d := (isStarlikeOfOrder_iff.mp hg_ord0).2.1
  have hg_ord0_pos := (isStarlikeOfOrder_iff.mp hg_ord0).2.2
  refine ⟨?_, fun s hs ↦ ?_⟩
  · let Q : ℂ → ℂ := fun z ↦ maMindaLogKernel Φ z / (c : ℂ)
    have hQ_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv Q z = dslope g 0 z := fun z hz ↦ by
      rw [((hΦ.hasDerivAt_maMindaLogKernel hz).div_const (c : ℂ)).deriv]
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, dslope_same, hgd0, div_eq_one_iff_eq hc_ne]
        exact hΦ.deriv_zero_eq_ofReal
      · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field]
        dsimp [g]; rw [sub_zero, hΦ.map_zero]; ring
    have hQ_conv : IsConvexAnalytic Q := isConvexAnalytic_iff.mpr ⟨isNormalizedAnalytic_iff.mpr
      ⟨hΦ.differentiableOn_maMindaLogKernel.div_const (c : ℂ), by simp [Q], by
        rw [hQ_d 0 (mem_ball_self one_pos), hg_norm.dslope_zero]⟩,
      fun z hz ↦ by rw [hQ_d z hz]; exact hg_ord0_d z hz, fun z hz ↦ by
        rw [deriv_eqOn_ball hQ_d hz, hQ_d z hz, ← logDerivNormalized_def]; exact hg_ord0_pos z hz⟩
    exact fun z₁ hz₁ z₂ hz₂ h12 ↦ hQ_conv.isSchlicht.injOn hz₁ hz₂ (by simp [Q, h12])
  · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
    let gs : ℂ → ℂ := fun z ↦ g ((s : ℂ) * z) / (s : ℂ)
    have hgs_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      fun hz ↦ ofReal_mul_mem_ball ⟨hs.1.le, hs.2⟩ hz
    have hgs_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt gs (deriv g ((s : ℂ) * z)) z := fun z hz ↦ by
      have hd := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hgs_mem hz))).hasDerivAt.comp z
        (by simpa using (hasDerivAt_id' z).const_mul (s : ℂ))
      exact (hd.div_const (s : ℂ)).congr_deriv (mul_div_cancel_right₀ _ hs_ne)
    have hgs_ds : Set.EqOn (dslope gs 0) (fun z ↦ dslope g 0 ((s : ℂ) * z)) (Metric.ball 0 1) :=
      fun z _ ↦ by
        dsimp only
        by_cases hz0 : z = 0
        · subst hz0; simp [dslope_same, (hgs_deriv 0 (mem_ball_self one_pos)).deriv, hgd0]
        · rw [dslope_of_ne _ hz0, dslope_of_ne _ (mul_ne_zero hs_ne hz0), slope_def_field,
            slope_def_field]; dsimp [gs]; rw [sub_zero, sub_zero, mul_zero, hg_norm.map_zero]; ring
    have hgs_ord0 : IsStarlikeOfOrder 0 gs := isStarlikeOfOrder_iff.mpr
      ⟨isNormalizedHolomorphicOn_ball_iff.mpr (isNormalizedAnalytic_iff.mpr
        ⟨fun z hz ↦ (hgs_deriv z hz).differentiableAt.differentiableWithinAt,
          by simp [gs, hg_norm.map_zero], by
            simpa [hgd0] using (hgs_deriv 0 (mem_ball_self one_pos)).deriv⟩),
        fun z hz ↦ by rw [hgs_ds hz]; exact hg_ord0_d _ (hgs_mem hz), fun z hz ↦ by
          have hds : deriv (dslope gs 0) z = (s : ℂ) * deriv (dslope g 0) ((s : ℂ) * z) := by
            rw [deriv_eqOn_ball hgs_ds hz]
            have hd := (hg_norm.differentiableOn_dslope.differentiableAt
              (isOpen_ball.mem_nhds (hgs_mem hz))).hasDerivAt.comp z
              (by simpa using (hasDerivAt_id' z).const_mul (s : ℂ))
            exact hd.deriv.trans (mul_comm _ _)
          rw [logDerivNormalized_def, hds, hgs_ds hz,
            show 1 + z * ((s : ℂ) * deriv (dslope g 0) ((s : ℂ) * z)) / dslope g 0 ((s : ℂ) * z) =
              logDerivNormalized g ((s : ℂ) * z) by rw [logDerivNormalized_def]; ring]
          exact hg_ord0_pos _ (hgs_mem hz)⟩
    have hgs_star :=
      (PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl hgs_ord0).starConvex_image_ball
    rintro _ ⟨w, hw, rfl⟩ a b ha hb hab
    have hw_b : w / (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
        div_lt_one hs.1]
      exact mem_ball_zero_iff.mp hw
    obtain ⟨u, hu, hueq⟩ := hgs_star ⟨w / (s : ℂ), hw_b, rfl⟩ ha hb hab
    refine ⟨(s : ℂ) * u, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hs.1).trans_eq (mul_one s)
    · dsimp [gs] at hueq
      simp only [mul_zero, zero_add] at hueq
      rw [mul_div_cancel₀ _ hs_ne] at hueq
      have hmul : g ((s : ℂ) * u) = (b : ℂ) * g w := by
        have hm := congrArg (· * (s : ℂ)) hueq
        rwa [div_mul_cancel₀ _ hs_ne, mul_assoc, div_mul_cancel₀ _ hs_ne] at hm
      have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      have hgw := congrArg (fun t ↦ 1 + (c : ℂ) * t) hmul
      dsimp [g] at hgw; rw [mul_div_cancel₀ _ hc_ne, mul_left_comm, mul_div_cancel₀ _ hc_ne] at hgw
      change Φ ((s : ℂ) * u) = a • (1 : ℂ) + b • Φ w
      rw [Complex.real_smul, Complex.real_smul]; linear_combination hgw - habc

private lemma eqOn_rotation_of_isSchwarzMap_norm_eq {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) (hnorm : ‖ω z‖ = ‖z‖) :
    ∃ α : ℝ, Set.EqOn ω (fun w ↦ Complex.exp ((α : ℂ) * I) * w) (Metric.ball 0 1) := by
  by_cases hrot : PaperLib.Complex.IsDiscRotation ω
  · exact PaperLib.Complex.isDiscRotation_iff.mp hrot
  · exfalso; exact (PaperLib.Complex.norm_lt_norm_of_not_isDiscRotation hω hrot hz hz0).ne hnorm

/-- **Lemma 3.3(a) (Ma–Minda starlike subordination):** for every `f ∈ IsMaMindaStarlike Φ`,
`dslope f 0` is subordinate to `dslope (maMindaStarlikeExtremal Φ) 0` on `Metric.ball 0 1`. -/
theorem IsMaMindaStarlike.dslope_isSubordinate_dslope_maMindaStarlikeExtremal {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaStarlike Φ f) :
    IsSubordinate (dslope f 0) (dslope (maMindaStarlikeExtremal Φ) 0) := by
  let q := maMindaLogKernel Φ
  obtain ⟨ψ, hψ, hlog_eq⟩ := isSubordinate_iff.mp hf.isSubordinate
  obtain ⟨L, hL_diff, hL0_log, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_on_ball one_pos hf.isNormalizedAnalytic.differentiableOn_dslope
      (fun z hz ↦ hf.dslope_ne_zero hz)
  have hL0 : L 0 = 0 := by rw [hL0_log, hf.isNormalizedAnalytic.dslope_zero, Complex.log_one]
  have hL_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv L z = Φ (ψ z) := fun z hz ↦ by
    have h1 := hlog_eq hz; dsimp only [Function.comp_def] at h1
    rw [← h1, logDerivNormalized_def, (hL_deriv z hz).deriv]; ring
  obtain ⟨hq_inj, hstar_s⟩ := maMindaLogKernel_injOn_and_starConvex_ball hΦ
  have hq_diff := hΦ.differentiableOn_maMindaLogKernel
  have hsub_L : L '' Metric.ball 0 1 ⊆ q '' Metric.ball 0 1 := by
    by_contra hnot
    have hq_open : IsOpen (q '' Metric.ball 0 1) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq_diff hq_inj
    let S : Set ℝ := { r : ℝ | r ∈ Set.Ioc (0 : ℝ) 1 ∧ L '' Metric.ball 0 r ⊆ q '' Metric.ball 0 1 }
    have hS_ne : S.Nonempty := by
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hq_open (L 0)
        ⟨0, mem_ball_self one_pos, by simp [hL0, q]⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
        ε hε_pos
      refine ⟨min δ 1, ⟨lt_min hδ_pos one_pos, min_le_right _ _⟩, fun _ ⟨w, hw, hweq⟩ ↦ ?_⟩
      rw [← hweq]; rw [mem_ball_zero_iff] at hw
      exact hε_ball (hδ (lt_of_lt_of_le (by simpa [dist_zero_right] using hw) (min_le_left _ _)))
    have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.1.2⟩
    let R : ℝ := sSup S
    have hR_pos : 0 < R := by
      obtain ⟨r₀, hr₀⟩ := hS_ne; exact hr₀.1.1.trans_le (le_csSup hS_bdd hr₀)
    have hR_le : R ≤ 1 := csSup_le hS_ne fun _ hr ↦ hr.1.2
    have hR_lt : R < 1 := lt_of_le_of_ne hR_le fun hR1 ↦ by
      rw [Set.subset_def] at hnot; push Not at hnot; obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_not⟩ := hnot
      obtain ⟨r, hr_mem, hr_lt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp
        (by dsimp only [R] at hR1; rw [hR1]; exact mem_ball_zero_iff.mp hz₁)
      exact hz₁_not (hr_mem.2 ⟨z₁, mem_ball_zero_iff.mpr hr_lt, rfl⟩)
    have hL_ballR : L '' Metric.ball 0 R ⊆ q '' Metric.ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨r, hr_mem, hr_lt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (mem_ball_zero_iff.mp hz)
      exact hr_mem.2 ⟨z, mem_ball_zero_iff.mpr hr_lt, rfl⟩
    have hz₀_ex : ∃ z₀ ∈ Metric.closedBall (0 : ℂ) R, L z₀ ∉ q '' Metric.ball 0 1 := by
      by_contra hno; push Not at hno
      obtain ⟨δ, hδ_pos, hδ_thick⟩ := (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open
        (hL_diff.continuousOn.isOpen_inter_preimage isOpen_ball hq_open) fun z hz ↦
          ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR_lt), hno z hz⟩
      let R' : ℝ := min (R + δ / 2) 1; have hR'_gt : R < R' := lt_min (by linarith) hR_lt
      have hR'_mem : R' ∈ S := ⟨⟨hR_pos.trans hR'_gt, min_le_right _ _⟩, by
        rintro _ ⟨z, hz, rfl⟩
        have hz_lt : ‖z‖ < R + δ / 2 := (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)
        refine (hδ_thick ?_).2
        rcases le_or_gt ‖z‖ R with hzR | hzR
        · exact Metric.self_subset_thickening hδ_pos (Metric.closedBall (0 : ℂ) R)
            (mem_closedBall_zero_iff.mpr hzR)
        · refine Metric.mem_thickening_iff.mpr ⟨((R / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hR_pos.le (norm_nonneg z)),
              div_mul_cancel₀ _ (hR_pos.trans hzR).ne']
          · rw [dist_eq_norm, show z - ((R / ‖z‖ : ℝ) : ℂ) * z =
                ((1 - R / ‖z‖ : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (hR_pos.trans hzR)).mpr hzR.le)),
              sub_mul, one_mul, div_mul_cancel₀ _ (hR_pos.trans hzR).ne']
            linarith⟩
      exact absurd (le_csSup hS_bdd hR'_mem) (not_le_of_gt hR'_gt)
    obtain ⟨z₀, hz₀_cl, hz₀_not⟩ := hz₀_ex
    let ρ : ℝ := (R + 1) / 2; have hRρ : R < ρ := by dsimp [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    let ω : ℂ → ℂ := Function.invFunOn q (Metric.ball 0 1) ∘ L
    have hω_ball : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) R →
        ω z ∈ Metric.ball (0 : ℂ) 1 ∧ q (ω z) = L z := fun hz ↦
      ⟨Function.invFunOn_mem (hL_ballR ⟨_, hz, rfl⟩), Function.invFunOn_eq (hL_ballR ⟨_, hz, rfl⟩)⟩
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
      (hq_diff.invFunOn isOpen_ball hq_inj).comp (hL_diff.mono (ball_subset_ball hR_lt.le))
        fun _ hz ↦ hL_ballR ⟨_, hz, rfl⟩
    have hω0 : ω 0 = 0 := by
      have ⟨hm, he⟩ := hω_ball (mem_ball_self hR_pos)
      exact hq_inj hm (mem_ball_self one_pos)
        (by change q (ω 0) = q 0; rw [he, hL0]; exact (maMindaLogKernel_zero Φ).symm)
    have hw₁_ex : ∃ w₁ ∈ Metric.ball (0 : ℂ) R, ρ < ‖ω w₁‖ := by
      by_contra hno; push Not at hno
      have hcomp_q : IsClosed (q '' Metric.closedBall 0 ρ) :=
        ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
          (hq_diff.continuousOn.mono (closedBall_subset_ball hρ1))).isClosed
      have hz₀_cl_img : L z₀ ∈ closure (L '' Metric.ball 0 R) := by
        have hz₀_at := hL_diff.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₀_cl).trans_lt hR_lt)))
        exact hz₀_at.continuousAt.continuousWithinAt.mem_closure_image
          (by rwa [closure_ball (0 : ℂ) hR_pos.ne'])
      obtain ⟨u, hu_cl, hu_eq⟩ := hcomp_q.closure_subset_iff.mpr (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨ω z, mem_closedBall_zero_iff.mpr (hno z hz), (hω_ball hz).2⟩) hz₀_cl_img
      exact hz₀_not ⟨u, closedBall_subset_ball hρ1 hu_cl, hu_eq⟩
    obtain ⟨w₁, hw₁_mem, hw₁_gt⟩ := hw₁_ex
    let T : Set ℂ := Metric.closedBall (0 : ℂ) ‖w₁‖ ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Ici ρ
    have hT_comp : IsCompact T := (isCompact_closedBall (0 : ℂ) ‖w₁‖).of_isClosed_subset
      ((continuous_norm.comp_continuousOn (hω_diff.continuousOn.mono (closedBall_subset_ball
        (mem_ball_zero_iff.mp hw₁_mem)))).preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_Ici) (fun _ hz ↦ hz.1)
    obtain ⟨z_star, hz_star_mem, hz_star_min⟩ :=
      hT_comp.exists_isMinOn ⟨w₁, mem_closedBall_zero_iff.mpr le_rfl, hw₁_gt.le⟩
        continuous_norm.continuousOn
    let r₀ : ℝ := ‖z_star‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr fun h0 ↦ by
      have h2 := hz_star_mem.2; change ρ ≤ ‖ω z_star‖ at h2
      rw [h0, hω0, norm_zero] at h2; linarith [hR_pos.trans hRρ]
    have hr₀_lt_R : r₀ < R :=
      (mem_closedBall_zero_iff.mp hz_star_mem.1).trans_lt (mem_ball_zero_iff.mp hw₁_mem)
    have hball_lt : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖ω z‖ < ρ := fun z hz ↦ by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hz_star_min ⟨mem_closedBall_zero_iff.mpr
        ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz_star_mem.1)), hge⟩)
        (mem_ball_zero_iff.mp hz)
    have hcl_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖ω z‖ ≤ ρ := fun z hz ↦ by
      have hz_at := hω_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hz).trans_lt hr₀_lt_R)))
      exact isClosed_Iic.closure_subset_iff.mpr (by rintro _ ⟨w, hw, rfl⟩; exact (hball_lt w hw).le)
        (hz_at.continuousAt.norm.continuousWithinAt.mem_closure_image
          (by rw [closure_ball (0 : ℂ) hr₀_pos.ne']; exact hz))
    have hω_norm_eq : ‖ω z_star‖ = ρ :=
      le_antisymm (hcl_le z_star (mem_closedBall_zero_iff.mpr le_rfl)) hz_star_mem.2
    have hω_ne : ω z_star ≠ 0 := norm_pos_iff.mp (hω_norm_eq ▸ hR_pos.trans hRρ)
    obtain ⟨k, hk1_nat, hk_div⟩ := jacks_lemma_of_order hr₀_pos hr₀_lt_R (le_refl 1) hω_diff
      (fun j hj ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simpa using hω0) rfl
      (fun z hz ↦ (hcl_le z hz).trans hz_star_mem.2) hω_ne
    have hk1 : (1 : ℝ) ≤ k := by simpa using hk1_nat
    have hk_eq : z_star * deriv ω z_star = (k : ℂ) * ω z_star := (div_eq_iff hω_ne).mp hk_div
    have hz_star_ball : z_star ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hr₀_lt_R
    have hL_at : HasDerivAt L (deriv q (ω z_star) * deriv ω z_star) z_star :=
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds (hω_ball hz_star_ball).1)).hasDerivAt.comp
        z_star (hω_diff.differentiableAt
          (isOpen_ball.mem_nhds hz_star_ball)).hasDerivAt).congr_of_eventuallyEq
        (Eventually.mono (isOpen_ball.mem_nhds hz_star_ball) fun w hw ↦ (hω_ball hw).2.symm)
    have hode_star := hL_ode z_star (ball_subset_ball hR_lt.le hz_star_ball)
    rw [hL_at.deriv, show z_star * (deriv q (ω z_star) * deriv ω z_star) =
        deriv q (ω z_star) * (z_star * deriv ω z_star) by ring, hk_eq,
      show 1 + deriv q (ω z_star) * ((k : ℂ) * ω z_star) =
        1 + (k : ℂ) * (ω z_star * deriv q (ω z_star)) by ring,
      hΦ.mul_deriv_maMindaLogKernel (hω_ball hz_star_ball).1] at hode_star
    have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
    have hΦ_star : Φ (ω z_star) = (1 - 1 / k) • (1 : ℂ) + (1 / k) • Φ (ψ z_star) := by
      have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_one]
      have hdiv := congrArg (· / (k : ℂ)) hode_star
      have hk1_eq : (1 + (k : ℂ) * (Φ (ω z_star) - 1)) / (k : ℂ) =
          1 / (k : ℂ) + Φ (ω z_star) - 1 := by field_simp [hk_ne]; ring
      rw [hk1_eq] at hdiv; linear_combination hdiv
    have hψ_mem : ψ z_star ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr
      ((hψ.norm_le_norm (ball_subset_ball hR_lt.le hz_star_ball)).trans_lt hr₀_lt_R)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := (hstar_s R ⟨hR_pos, hR_le⟩) ⟨ψ z_star, hψ_mem, rfl⟩
      (sub_nonneg.mpr ((div_le_one hk_pos).mpr hk1)) (div_nonneg zero_le_one hk_pos.le) (by ring)
    have hω_eq_ξ : ω z_star = ξ :=
      hΦ.injOn (hω_ball hz_star_ball).1 (ball_subset_ball hR_le hξ_mem) (hΦ_star.trans hξ_eq.symm)
    rw [hω_eq_ξ] at hω_norm_eq
    exact (mem_ball_zero_iff.mp hξ_mem).not_ge (hRρ.le.trans hω_norm_eq.ge)
  obtain ⟨ω, hω, hL_comp⟩ := isSubordinate_iff.mp
    (isSubordinate_of_injOn hL_diff hq_diff hq_inj
      (by rw [hL0]; exact (maMindaLogKernel_zero Φ).symm) hsub_L)
  refine isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩
  have hLc := hL_comp hz; dsimp only [Function.comp_def] at hLc ⊢
  rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz)]; dsimp only; rw [← hLc, hL_exp z hz]

/-- **Lemma 3.3(b) (Starlike growth upper bound on closed subdiscs):** for
`f ∈ IsMaMindaStarlike Φ` and `‖z‖ ≤ r < 1`, `‖f z‖ ≤ (maMindaStarlikeExtremal Φ r).re`. -/
theorem IsMaMindaStarlike.norm_le_of_norm_le {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaStarlike Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ (maMindaStarlikeExtremal Φ r).re := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr)
  have hωz_le : ‖ω z‖ ≤ r := (hω.norm_le_norm hz_ball).trans hz
  have hfz : f z = z * Complex.exp (maMindaLogKernel Φ (ω z)) := by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z, heq hz_ball]; dsimp only [Function.comp_def]
    rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz_ball)]
  rw [hfz, norm_mul, Complex.norm_exp,
    hΦ.maMindaStarlikeExtremal_ofReal ⟨by linarith, hr⟩, Complex.ofReal_re]
  exact mul_le_mul hz (Real.exp_le_exp.mpr (hΦ.re_maMindaLogKernel_bounds hr0 hr hωz_le).2)
    (Real.exp_pos _).le hr0

/-- **Lemma 3.3(b) (Sharp starlike growth bounds):** for `f ∈ IsMaMindaStarlike Φ` and
`‖z‖ = r < 1`, `-(maMindaStarlikeExtremal Φ (-r)).re ≤ ‖f z‖ ≤ (maMindaStarlikeExtremal Φ r).re`.
-/
theorem IsMaMindaStarlike.norm_bounds {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaStarlike Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ = r) :
    -(maMindaStarlikeExtremal Φ (-r)).re ≤ ‖f z‖ ∧
      ‖f z‖ ≤ (maMindaStarlikeExtremal Φ r).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  refine ⟨?_, hf.norm_le_of_norm_le hΦ hr hz.le⟩
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr)
  have hfz : f z = z * Complex.exp (maMindaLogKernel Φ (ω z)) := by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z, heq hz_ball]; dsimp only [Function.comp_def]
    rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz_ball)]
  rw [hfz, norm_mul, Complex.norm_exp, hz, show -(r : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
    hΦ.maMindaStarlikeExtremal_ofReal ⟨by linarith, (by linarith : -r < 1)⟩,
    Complex.ofReal_re, neg_mul, neg_neg]
  have hre :=
    (hΦ.re_maMindaLogKernel_bounds hr0 hr ((hω.norm_le_norm hz_ball).trans hz.le)).1
  rw [← ofReal_neg] at hre
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hr0

/-- **Lemma 3.3(c) (Rotation rigidity at a nonzero point):** if `f ∈ IsMaMindaStarlike Φ` attains
either growth extremum at some `z ∈ Metric.ball (0 : ℂ) 1 \ {0}`, then `f` is a rotation of
`maMindaStarlikeExtremal Φ`. -/
theorem IsMaMindaStarlike.eqOn_rotation_of_norm_eq {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaStarlike Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖f z‖ = -(maMindaStarlikeExtremal Φ (-‖z‖)).re ∨
      ‖f z‖ = (maMindaStarlikeExtremal Φ ‖z‖).re) :
    ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
      maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  let r : ℝ := ‖z‖; have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp
    (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ)
  have hnorm_fz : ‖f z‖ = r * Real.exp (maMindaLogKernel Φ (ω z)).re := by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z, hsub hz]; dsimp only [Function.comp_def]
    rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz), norm_mul, Complex.norm_exp]
  have hq_eq : (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ (-r)).re ∨
      (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ r).re := by
    rcases heq with h | h
    · left
      have hs := hΦ.maMindaStarlikeExtremal_ofReal ⟨by linarith, (by linarith : -r < 1)⟩
      rw [ofReal_neg] at hs; rw [hnorm_fz, hs, Complex.ofReal_re] at h
      exact Real.exp_injective (mul_left_cancel₀ hr0.ne' (by linarith))
    · right
      have hs := hΦ.maMindaStarlikeExtremal_ofReal ⟨by linarith, hr1⟩
      rw [hnorm_fz, hs, Complex.ofReal_re] at h
      exact Real.exp_injective (mul_left_cancel₀ hr0.ne' h)
  have hωz_norm : ‖ω z‖ = r := by
    rcases hq_eq with h | h
    · rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).2 h, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).1 h,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨θ, hθ⟩ := eqOn_rotation_of_isSchwarzMap_norm_eq hω hz hz0 hωz_norm
  refine ⟨θ, fun w hw ↦ ?_⟩
  rw [hf.isNormalizedAnalytic.eq_mul_dslope w, hsub hw]; dsimp only [Function.comp_def]
  rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hw), hθ hw, maMindaStarlikeExtremal_apply]
  dsimp only
  rw [← mul_assoc (Complex.exp (-(θ : ℂ) * I)), ← mul_assoc (Complex.exp (-(θ : ℂ) * I)),
    exp_neg_mul_exp, one_mul]

/-- **Lemma 3.3(c) (Rotation equality iff characterization for `IsMaMindaStarlike`):** equality in
either growth bound holds at some nonzero `z ∈ Metric.ball 0 1` if and only if `f` is a rotation
of `maMindaStarlikeExtremal Φ`. -/
theorem IsMaMindaStarlike.norm_eq_iff_rotation {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaStarlike Φ f) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ‖f z‖ = -(maMindaStarlikeExtremal Φ (-‖z‖)).re ∨
        ‖f z‖ = (maMindaStarlikeExtremal Φ ‖z‖).re) ↔
      ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
        maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  refine ⟨fun ⟨z, hz, heq⟩ ↦ hf.eqOn_rotation_of_norm_eq hΦ hz.1 hz.2 heq, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨hz₀_mem, hz₀_norm, hrot⟩ := rotation_witness_half θ
  refine ⟨_, hz₀_mem, Or.inr ?_⟩
  rw [hθ hz₀_mem.1, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul, hrot, hz₀_norm]
  exact (hΦ.extremal_ofReal_signs (by norm_num) (by norm_num)).1

end StarlikeGrowth

end Complex
