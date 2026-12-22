module

public import Mathlib.Analysis.Complex.Hadamard
public import PaperLib.Analysis.Complex.SectorPhragmenLindelof
public import PaperLib.Analysis.Complex.ThreeCircles

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hadamard Three-Lines, Three-Circles, and Phragmén–Lindelöf Growth Toolkit

This module collects quantitative vertical-strip and polar-sector Phragmén–Lindelöf principles,
Hadamard's three-lines and three-circles inequalities, logarithmic convexity of vertical-line
and concentric-circle suprema, and the Phragmén–Lindelöf convexity bound for polynomially or
sub-doubly-exponentially growing holomorphic maps with values in a complex normed space.

All proofs use standard Lean axioms.

## Main Results

- `Complex.GrowthToolkit.phragmen_lindelof_strip_subexp`: quantitative double-exponential
  Phragmén–Lindelöf maximum principle on vertical strips.
- `Complex.GrowthToolkit.phragmen_lindelof_strip_subexp_interp`: quantitative log-linear
  boundary interpolation on vertical strips under sub-critical double-exponential vertical growth.
- `Complex.GrowthToolkit.phragmen_lindelof_sector_subexp`: quantitative Phragmén–Lindelöf
  maximum principle on polar sectors.
- `Complex.GrowthToolkit.hadamard_three_lines`,
  `Complex.GrowthToolkit.hadamard_three_lines_of_subexp`,
  `Complex.GrowthToolkit.convexOn_log_sSupNormIm`: Hadamard three-lines theorem and logarithmic
  convexity of vertical-line suprema.
- `Complex.GrowthToolkit.phragmen_lindelof_convexity_exponent_of_subexp`,
  `Complex.GrowthToolkit.phragmen_lindelof_convexity_exponent`,
  `Complex.GrowthToolkit.phragmen_lindelof_convexity_exponent_at`: Phragmén–Lindelöf convexity
  bounds with linear exponent interpolation on vertical strips.
- `Complex.GrowthToolkit.hadamard_three_circles`,
  `Complex.GrowthToolkit.hadamard_three_circles_log_form`,
  `Complex.GrowthToolkit.hadamard_three_circles_log_convex`: Hadamard three-circles theorem in
  exponential, logarithmic, and convexity forms.
- `Complex.GrowthToolkit.hadamard_three_lines_exp_sharpness`,
  `Complex.GrowthToolkit.phragmen_lindelof_strip_subexp_sharpness`,
  `Complex.GrowthToolkit.hadamard_three_circles_zpow_sharpness`: sharpness and non-vacuity
  witnesses.

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Complex.GrowthToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Quantitative Phragmén–Lindelöf Principles on Strips and Sectors -/

/-- **Quantitative vertical-strip Phragmén–Lindelöf principle**: if `f : ℂ → E` is complex
differentiable on the open vertical strip `{z | a < z.re < b}`, continuous on its closure,
satisfies an explicit sub-critical double-exponential vertical growth bound
`‖f z‖ ≤ A * exp (c * exp (α * |z.im|))` with `α < π / (b - a)`, and satisfies `‖f z‖ ≤ M` on
both boundary lines `z.re = a` and `z.re = b`, then `‖f z‖ ≤ M` throughout `{z | a ≤ z.re ≤ b}`.
-/
theorem phragmen_lindelof_strip_subexp {a b M : ℝ} {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hgrowth : ∃ A c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ A * Real.exp (c * Real.exp (α * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ M)
    (hb : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ M)
    {z : ℂ} (hz : z.re ∈ Set.Icc a b) :
    ‖f z‖ ≤ M := by
  rcases hgrowth with ⟨A, c, α, hα, hbound⟩
  refine PhragmenLindelof.vertical_strip hf ⟨α, hα, c, ?_⟩ ha hb hz.1 hz.2
  refine Asymptotics.IsBigO.of_bound A ?_
  refine (Filter.eventually_principal.mpr ?_).filter_mono inf_le_right
  intro w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound w hw

/-- Helper bound for positive real powers on a closed interval `[u, v]`:
`x ^ t ≤ max (x ^ u) (x ^ v)` for all `x > 0` and `t ∈ [u, v]`. -/
private lemma rpow_le_max_endpoints {x u v t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Icc u v) :
    x ^ t ≤ max (x ^ u) (x ^ v) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ht.2) (le_max_right _ _)
  · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx hx1.le ht.1) (le_max_left _ _)

/-- **Quantitative vertical-strip Phragmén–Lindelöf interpolation**: if `a < b`, `f : ℂ → E` is
complex differentiable on `{z | a < z.re < b}`, continuous on its closure, satisfies a sub-critical
double-exponential vertical growth bound with exponent `α < π / (b - a)`, and satisfies
`‖f z‖ ≤ M_a` on `z.re = a` and `‖f z‖ ≤ M_b` on `z.re = b`, then for every `z` with
`z.re ∈ [a, b]`,
`‖f z‖ ≤ M_a ^ (1 - (z.re - a) / (b - a)) * M_b ^ ((z.re - a) / (b - a))`. -/
theorem phragmen_lindelof_strip_subexp_interp {a b M_a M_b : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hgrowth : ∃ A c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ A * Real.exp (c * Real.exp (α * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ M_a)
    (hb : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ M_b)
    {z : ℂ} (hz : z.re ∈ Set.Icc a b) :
    ‖f z‖ ≤ M_a ^ (1 - (z.re - a) / (b - a)) * M_b ^ ((z.re - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hMa : 0 ≤ M_a := le_trans (norm_nonneg (f (a : ℂ))) (ha (a : ℂ) (by simp))
  have hMb : 0 ≤ M_b := le_trans (norm_nonneg (f (b : ℂ))) (hb (b : ℂ) (by simp))
  rcases eq_or_lt_of_le hz.1 with hza | hza
  · rw [← hza, sub_self, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact ha z hza.symm
  rcases eq_or_lt_of_le hz.2 with hzb | hzb
  · rw [hzb, div_self hba.ne', sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    exact hb z hzb
  set θ : ℝ := (z.re - a) / (b - a)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hza) hba
  have h1θ_pos : 0 < 1 - θ := by
    rw [sub_pos, div_lt_one hba]
    linarith
  have hstep : ∀ ε : ℝ, 0 < ε →
      ‖f z‖ ≤ (ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ := by
    intro ε hε
    have hAε : 0 < ε + M_a := by linarith
    have hBε : 0 < ε + M_b := by linarith
    let u : ℂ → ℂ := fun w ↦ (w - (a : ℂ)) / ((b : ℂ) - (a : ℂ))
    let g : ℂ → ℂ := fun w ↦
      ((ε + M_a : ℝ) : ℂ) ^ (u w - 1) * ((ε + M_b : ℝ) : ℂ) ^ (-u w)
    have hu_re : ∀ w : ℂ, (u w).re = (w.re - a) / (b - a) := fun w ↦ by
      have hba_c : ((b : ℂ) - (a : ℂ)) = ((b - a : ℝ) : ℂ) := by push_cast; rfl
      simp only [u, hba_c, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    have hg_norm : ∀ w : ℂ,
        ‖g w‖ = (ε + M_a) ^ ((w.re - a) / (b - a) - 1) *
          (ε + M_b) ^ (-((w.re - a) / (b - a))) := fun w ↦ by
      simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hAε,
        Complex.norm_cpow_eq_rpow_re_of_pos hBε, Complex.sub_re, Complex.one_re,
        Complex.neg_re, hu_re]
    have hg_diff : Differentiable ℂ g := by
      have hu_diff : Differentiable ℂ u :=
        (differentiable_id.sub_const _).div_const _
      have hA_ne : ((ε + M_a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAε.ne'
      have hB_ne : ((ε + M_b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBε.ne'
      exact ((hu_diff.sub_const 1).const_cpow (Or.inl hA_ne)).mul
        (hu_diff.neg.const_cpow (Or.inl hB_ne))
    have hF_diff : DiffContOnCl ℂ (fun w ↦ g w • f w) (Complex.re ⁻¹' Set.Ioo a b) :=
      hg_diff.diffContOnCl.smul hf
    have hF_growth : ∃ A' c' : ℝ, ∃ α' < Real.pi / (b - a),
        ∀ w ∈ Complex.re ⁻¹' Set.Ioo a b,
          ‖g w • f w‖ ≤ A' * Real.exp (c' * Real.exp (α' * |w.im|)) := by
      rcases hgrowth with ⟨A, c, α, hα, hbound⟩
      set K : ℝ := max ((ε + M_a) ^ (-1 : ℝ)) ((ε + M_a) ^ (0 : ℝ)) *
        max ((ε + M_b) ^ (-1 : ℝ)) ((ε + M_b) ^ (0 : ℝ))
      have hK_nonneg : 0 ≤ K := by positivity
      refine ⟨K * max A 0, c, α, hα, fun w hw ↦ ?_⟩
      have htw : (w.re - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
        exact ⟨div_nonneg (sub_nonneg.mpr hw.1.le) hba.le,
          (div_le_one hba).mpr (sub_le_sub_right hw.2.le a)⟩
      have hgw_le : ‖g w‖ ≤ K := by
        rw [hg_norm w]
        refine mul_le_mul ?_ ?_ (Real.rpow_pos_of_pos hBε _).le (by positivity)
        · exact rpow_le_max_endpoints hAε ⟨by linarith [htw.1], by linarith [htw.2]⟩
        · exact rpow_le_max_endpoints hBε ⟨by linarith [htw.2], by linarith [htw.1]⟩
      rw [norm_smul]
      calc ‖g w‖ * ‖f w‖
          ≤ K * (A * Real.exp (c * Real.exp (α * |w.im|))) :=
            mul_le_mul hgw_le (hbound w hw) (norm_nonneg _) hK_nonneg
        _ ≤ K * (max A 0 * Real.exp (c * Real.exp (α * |w.im|))) := by
            gcongr; exact le_max_left A 0
        _ = (K * max A 0) * Real.exp (c * Real.exp (α * |w.im|)) := by ring
    have hF_a : ∀ w : ℂ, w.re = a → ‖g w • f w‖ ≤ 1 := fun w hw ↦ by
      rw [norm_smul, hg_norm w, hw, sub_self, zero_div, zero_sub, neg_zero,
        Real.rpow_neg_one, Real.rpow_zero, mul_one]
      calc (ε + M_a)⁻¹ * ‖f w‖
          ≤ (ε + M_a)⁻¹ * M_a := by gcongr; exact ha w hw
        _ ≤ (ε + M_a)⁻¹ * (ε + M_a) := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ hAε.ne'
    have hF_b : ∀ w : ℂ, w.re = b → ‖g w • f w‖ ≤ 1 := fun w hw ↦ by
      rw [norm_smul, hg_norm w, hw, div_self hba.ne', sub_self, Real.rpow_zero, one_mul,
        Real.rpow_neg_one]
      calc (ε + M_b)⁻¹ * ‖f w‖
          ≤ (ε + M_b)⁻¹ * M_b := by gcongr; exact hb w hw
        _ ≤ (ε + M_b)⁻¹ * (ε + M_b) := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ hBε.ne'
    have hFz : ‖g z • f z‖ ≤ 1 :=
      phragmen_lindelof_strip_subexp hF_diff hF_growth hF_a hF_b hz
    rw [norm_smul, hg_norm z] at hFz
    have hpos : 0 < (ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ :=
      mul_pos (Real.rpow_pos_of_pos hAε _) (Real.rpow_pos_of_pos hBε _)
    have hinv : ((ε + M_a) ^ (θ - 1) * (ε + M_b) ^ (-θ)) *
        ((ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ) = 1 := by
      have h1 : (ε + M_a) ^ (θ - 1) * (ε + M_a) ^ (1 - θ) = 1 := by
        rw [← Real.rpow_add hAε]; ring_nf; exact Real.rpow_zero _
      have h2 : (ε + M_b) ^ (-θ) * (ε + M_b) ^ θ = 1 := by
        rw [← Real.rpow_add hBε]; ring_nf; exact Real.rpow_zero _
      calc ((ε + M_a) ^ (θ - 1) * (ε + M_b) ^ (-θ)) *
            ((ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ)
          = ((ε + M_a) ^ (θ - 1) * (ε + M_a) ^ (1 - θ)) *
            ((ε + M_b) ^ (-θ) * (ε + M_b) ^ θ) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
    calc ‖f z‖
        = 1 * ‖f z‖ := (one_mul _).symm
      _ = ((ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ) *
          (((ε + M_a) ^ (θ - 1) * (ε + M_b) ^ (-θ)) * ‖f z‖) := by
          rw [← mul_assoc, mul_comm ((ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ), hinv, one_mul]
      _ ≤ ((ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ) * 1 := by
          gcongr
      _ = (ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ := mul_one _
  have htend : Tendsto (fun ε : ℝ ↦ (ε + M_a) ^ (1 - θ) * (ε + M_b) ^ θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (M_a ^ (1 - θ) * M_b ^ θ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε + M_a) (𝓝[>] (0 : ℝ)) (𝓝 M_a) := by
      have hc : Continuous (fun ε : ℝ ↦ ε + M_a) := continuous_id.add continuous_const
      simpa only [zero_add] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε + M_b) (𝓝[>] (0 : ℝ)) (𝓝 M_b) := by
      have hc : Continuous (fun ε : ℝ ↦ ε + M_b) := continuous_id.add continuous_const
      simpa only [zero_add] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact ((Real.continuous_rpow_const h1θ_pos.le).tendsto M_a |>.comp h1).mul
      ((Real.continuous_rpow_const hθ_pos.le).tendsto M_b |>.comp h2)
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hstep ε hε)

/-- **Quantitative polar-sector Phragmén–Lindelöf principle**: if `f : ℂ → E` is complex
differentiable on `Complex.openPolarSector a b`, continuous on `Complex.closedPolarSector a b`,
satisfies an explicit sub-critical exponential growth bound `‖f z‖ ≤ A * exp (B * ‖z‖ ^ c)` with
`c < π / (b - a)` on the open sector, and satisfies `‖f z‖ ≤ M` along both boundary rays at angles
`a` and `b`, then `‖f z‖ ≤ M` on the entire closed sector. -/
theorem phragmen_lindelof_sector_subexp {a b M : ℝ} {f : ℂ → E}
    (hd : DifferentiableOn ℂ f (Complex.openPolarSector a b))
    (hc : ContinuousOn f (Complex.closedPolarSector a b))
    (hgrowth : ∃ A B : ℝ, ∃ c < Real.pi / (b - a),
      ∀ z ∈ Complex.openPolarSector a b, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ c))
    (ha : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I))‖ ≤ M)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖f ((r : ℂ) * Complex.exp ((b : ℂ) * Complex.I))‖ ≤ M) :
    ∀ z ∈ Complex.closedPolarSector a b, ‖f z‖ ≤ M := by
  intro z hz
  rcases hgrowth with ⟨A, B, c, hc_lt, hbound⟩
  refine Complex.norm_le_of_phragmenLindelof_polarSector hd hc ⟨c, hc_lt, B, ?_⟩ ha hb hz
  refine Asymptotics.IsBigO.of_bound A ?_
  refine (Filter.eventually_principal.mpr ?_).filter_mono inf_le_right
  intro w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound w hw

/-! ### Hadamard's Three-Lines Theorem and Logarithmic Convexity on Strips -/

/-- **Hadamard's three-lines theorem** under sub-critical double-exponential vertical growth: if
`a < b`, `f : ℂ → E` is complex differentiable on `{z | a < z.re < b}`, continuous on its closure,
grows at most sub-doubly-exponentially in `|z.im|` with exponent `α < π / (b - a)`, and is bounded
on both boundary lines `z.re = a` and `z.re = b`, then for every `θ ∈ [0, 1]`,
`sSupNormIm f ((1 - θ) * a + θ * b) ≤ sSupNormIm f a ^ (1 - θ) * sSupNormIm f b ^ θ`. -/
theorem hadamard_three_lines_of_subexp {a b θ : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hgrowth : ∃ A c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ A * Real.exp (c * Real.exp (α * |z.im|)))
    (hBa : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' {a})))
    (hBb : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' {b})))
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Complex.HadamardThreeLines.sSupNormIm f ((1 - θ) * a + θ * b) ≤
      Complex.HadamardThreeLines.sSupNormIm f a ^ (1 - θ) *
        Complex.HadamardThreeLines.sSupNormIm f b ^ θ := by
  set σ : ℝ := (1 - θ) * a + θ * b
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hσ_mem : σ ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · nlinarith [hθ.1, hab]
    · nlinarith [hθ.2, hab]
  have hσ_frac : (σ - a) / (b - a) = θ := by
    have : σ - a = θ * (b - a) := by simp only [σ]; ring
    rw [this, mul_div_cancel_right₀ θ hba]
  have hne : ((norm ∘ f) '' (Complex.re ⁻¹' {σ})).Nonempty :=
    ⟨‖f (σ : ℂ)‖, (σ : ℂ), by simp, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_eq : z.re = σ := hz
  have hMa : ∀ w : ℂ, w.re = a → ‖f w‖ ≤ Complex.HadamardThreeLines.sSupNormIm f a :=
    fun w hw ↦ le_csSup hBa ⟨w, hw, rfl⟩
  have hMb : ∀ w : ℂ, w.re = b → ‖f w‖ ≤ Complex.HadamardThreeLines.sSupNormIm f b :=
    fun w hw ↦ le_csSup hBb ⟨w, hw, rfl⟩
  have hbound := phragmen_lindelof_strip_subexp_interp hab hf hgrowth hMa hMb (hz_eq ▸ hσ_mem)
  simpa only [Function.comp_apply, hz_eq, hσ_frac] using hbound

/-- **Hadamard's three-lines theorem** on bounded vertical strips: if `a < b`, `f : ℂ → E` is
complex differentiable on `{z | a < z.re < b}`, continuous on its closure, and bounded on the
closed strip `{z | a ≤ z.re ≤ b}`, then for every `θ ∈ [0, 1]`,
`sSupNormIm f ((1 - θ) * a + θ * b) ≤ sSupNormIm f a ^ (1 - θ) * sSupNormIm f b ^ θ`. -/
theorem hadamard_three_lines {a b θ : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hB : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' Set.Icc a b)))
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Complex.HadamardThreeLines.sSupNormIm f ((1 - θ) * a + θ * b) ≤
      Complex.HadamardThreeLines.sSupNormIm f a ^ (1 - θ) *
        Complex.HadamardThreeLines.sSupNormIm f b ^ θ := by
  rcases hB with ⟨M, hM⟩
  have hBa : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' {a})) :=
    ⟨M, fun y hy ↦ hM (by
      rcases hy with ⟨z, hz, rfl⟩
      have hza : z.re = a := hz
      exact ⟨z, ⟨hza.symm.le, hza.le.trans hab.le⟩, rfl⟩)⟩
  have hBb : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' {b})) :=
    ⟨M, fun y hy ↦ hM (by
      rcases hy with ⟨z, hz, rfl⟩
      have hzb : z.re = b := hz
      exact ⟨z, ⟨hab.le.trans hzb.symm.le, hzb.le⟩, rfl⟩)⟩
  have hgrowth : ∃ A c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ A * Real.exp (c * Real.exp (α * |z.im|)) := by
    refine ⟨M, 0, 0, div_pos Real.pi_pos (sub_pos.mpr hab), fun z hz ↦ ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact hM ⟨z, Set.Ioo_subset_Icc_self hz, rfl⟩
  exact hadamard_three_lines_of_subexp hab hf hgrowth hBa hBb hθ

/-- Helper lemma: the closure of the open vertical strip `re ⁻¹' (a, b)` is contained in the
closed vertical strip `re ⁻¹' [a, b]`, and equals it whenever `a < b`. -/
private lemma closure_preimage_re_Ioo_subset (a b : ℝ) :
    closure (Complex.re ⁻¹' Set.Ioo a b) ⊆ Complex.re ⁻¹' Set.Icc a b :=
  closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
    (isClosed_Icc.preimage Complex.continuous_re)

private lemma preimage_re_Icc_subset_closure_Ioo {a b : ℝ} (hab : a < b) :
    Complex.re ⁻¹' Set.Icc a b ⊆ closure (Complex.re ⁻¹' Set.Ioo a b) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) ((b - a) / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  by_cases hmid : z.re ≤ (a + b) / 2
  · refine ⟨z + (δ : ℂ), ?_, ?_⟩
    · simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Set.mem_Ioo]
      constructor
      · linarith [hz.1]
      · have : δ ≤ (b - a) / 4 := min_le_right _ _
        linarith
    · rw [dist_eq_norm, show z - (z + (δ : ℂ)) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt_ε
  · refine ⟨z - (δ : ℂ), ?_, ?_⟩
    · simp only [Set.mem_preimage, Complex.sub_re, Complex.ofReal_re, Set.mem_Ioo]
      constructor
      · have : δ ≤ (b - a) / 4 := min_le_right _ _
        linarith
      · linarith [hz.2]
    · rw [dist_eq_norm, show z - (z - (δ : ℂ)) = (δ : ℂ) by ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt_ε

private lemma log_sSupNormIm_combo_le_of_lt {a b x y p q : ℝ} {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hB : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' Set.Icc a b)))
    (hpos : ∀ σ ∈ Set.Icc a b, 0 < Complex.HadamardThreeLines.sSupNormIm f σ)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Real.log (Complex.HadamardThreeLines.sSupNormIm f (p * x + q * y)) ≤
      p * Real.log (Complex.HadamardThreeLines.sSupNormIm f x) +
        q * Real.log (Complex.HadamardThreeLines.sSupNormIm f y) := by
  have hab : a < b := lt_of_le_of_lt hx.1 (lt_of_lt_of_le hxy hy.2)
  have hf_sub : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo x y) := by
    refine ⟨hf.differentiableOn.mono (Set.preimage_mono (Set.Ioo_subset_Ioo hx.1 hy.2)), ?_⟩
    have hcl : closure (Complex.re ⁻¹' Set.Ioo x y) ⊆ closure (Complex.re ⁻¹' Set.Ioo a b) :=
      (closure_preimage_re_Ioo_subset x y).trans
        ((Set.preimage_mono (Set.Icc_subset_Icc hx.1 hy.2)).trans
          (preimage_re_Icc_subset_closure_Ioo hab))
    exact hf.continuousOn.mono hcl
  have hB_sub : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' Set.Icc x y)) :=
    hB.mono (Set.image_mono (Set.preimage_mono (Set.Icc_subset_Icc hx.1 hy.2)))
  have hp_eq : 1 - q = p := by linarith
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq, by linarith⟩
  have h3 := hadamard_three_lines hxy hf_sub hB_sub hq_mem
  rw [hp_eq] at h3
  have hmem : p * x + q * y ∈ Set.Icc a b :=
    convex_Icc a b hx hy hp hq hpq
  have hM_pos : 0 < Complex.HadamardThreeLines.sSupNormIm f (p * x + q * y) := hpos _ hmem
  have hMx_pos : 0 < Complex.HadamardThreeLines.sSupNormIm f x := hpos _ hx
  have hMy_pos : 0 < Complex.HadamardThreeLines.sSupNormIm f y := hpos _ hy
  have hlog := Real.log_le_log hM_pos h3
  rw [Real.log_mul (Real.rpow_pos_of_pos hMx_pos p).ne' (Real.rpow_pos_of_pos hMy_pos q).ne',
    Real.log_rpow hMx_pos, Real.log_rpow hMy_pos] at hlog
  exact hlog

/-- **Logarithmic convexity of vertical-line suprema**: if `f : ℂ → E` is complex differentiable
on `{z | a < z.re < b}`, continuous on its closure, bounded on `{z | a ≤ z.re ≤ b}`, and has
strictly positive `sSupNormIm f σ` for all `σ ∈ [a, b]`, then
`σ ↦ Real.log (sSupNormIm f σ)` is convex on `[a, b]`. -/
theorem convexOn_log_sSupNormIm {a b : ℝ} {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hB : BddAbove ((norm ∘ f) '' (Complex.re ⁻¹' Set.Icc a b)))
    (hpos : ∀ σ ∈ Set.Icc a b, 0 < Complex.HadamardThreeLines.sSupNormIm f σ) :
    ConvexOn ℝ (Set.Icc a b) (fun σ ↦ Real.log (Complex.HadamardThreeLines.sSupNormIm f σ)) := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa only [smul_eq_mul] using log_sSupNormIm_combo_le_of_lt hf hB hpos hx hy hxy hp hq hpq
  · have hsum : p * x + q * x = x := by linear_combination x * hpq
    have hgoal : p * Real.log (Complex.HadamardThreeLines.sSupNormIm f x) +
        q * Real.log (Complex.HadamardThreeLines.sSupNormIm f x) =
        Real.log (Complex.HadamardThreeLines.sSupNormIm f x) := by
      linear_combination Real.log (Complex.HadamardThreeLines.sSupNormIm f x) * hpq
    simp only [smul_eq_mul, hsum, hgoal, le_rfl]
  · have hswap := log_sSupNormIm_combo_le_of_lt hf hB hpos hy hx hyx hq hp (add_comm q p ▸ hpq)
    simpa only [smul_eq_mul, add_comm (q * y) (p * x),
      add_comm (q * Real.log (Complex.HadamardThreeLines.sSupNormIm f y))
        (p * Real.log (Complex.HadamardThreeLines.sSupNormIm f x))] using hswap

/-! ### Phragmén–Lindelöf Convexity Bound with Linear Exponent Interpolation -/

/-- Elementary Peetre-type inequality valid for all real exponents `k` (positive, zero, or
negative): `((1 + |t|) / (1 + |t₀|)) ^ k ≤ (1 + |t - t₀|) ^ |k|`. -/
private lemma one_add_abs_div_rpow_le (t t₀ k : ℝ) :
    ((1 + |t|) / (1 + |t₀|)) ^ k ≤ (1 + |t - t₀|) ^ |k| := by
  have ht_pos : 0 < 1 + |t| := by positivity
  have ht0_pos : 0 < 1 + |t₀| := by positivity
  have hmul1 : 1 + |t| ≤ (1 + |t - t₀|) * (1 + |t₀|) := by
    have htri : |t| ≤ |t₀| + |t - t₀| := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using abs_add_le (t - t₀) t₀
    nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]
  have hmul2 : 1 + |t₀| ≤ (1 + |t - t₀|) * (1 + |t|) := by
    have htri : |t₀| ≤ |t| + |t - t₀| := by
      have h := abs_add_le (t₀ - t) t
      rw [sub_add_cancel, abs_sub_comm] at h
      linarith
    nlinarith [abs_nonneg t, abs_nonneg (t - t₀)]
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht0_pos).mpr hmul1) hk
  · rw [abs_of_neg hk]
    have hinv : ((1 + |t|) / (1 + |t₀|)) ^ k = ((1 + |t₀|) / (1 + |t|)) ^ (-k) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hinv]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht_pos).mpr hmul2) (neg_pos.mpr hk).le

/-- Elementary Gaussian absorption bound: for every `r, y : ℝ`,
`(1 + |y|) ^ r * exp (-y ^ 2) ≤ 2 ^ ⌈r / 2⌉₊ * (⌈r / 2⌉₊.factorial : ℝ) * exp 1`. -/
private lemma one_add_abs_rpow_mul_exp_neg_sq_le (r y : ℝ) :
    (1 + |y|) ^ r * Real.exp (-(y ^ 2)) ≤
      (2 : ℝ) ^ ⌈r / 2⌉₊ * (⌈r / 2⌉₊.factorial : ℝ) * Real.exp 1 := by
  set m : ℕ := ⌈r / 2⌉₊
  have hrm : r ≤ (2 * m : ℕ) := by
    have hm : r / 2 ≤ (m : ℝ) := Nat.le_ceil (r / 2)
    push_cast
    linarith
  have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hpow1 : (1 + |y|) ^ r ≤ ((1 + |y|) ^ 2) ^ m := by
    calc (1 + |y|) ^ r
        ≤ (1 + |y|) ^ ((2 * m : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1y hrm
      _ = (1 + |y|) ^ (2 * m) := Real.rpow_natCast _ _
      _ = ((1 + |y|) ^ 2) ^ m := pow_mul (1 + |y|) 2 m
  have hsq : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
    nlinarith [sq_abs y, sq_nonneg (1 - |y|)]
  have hpow2 : ((1 + |y|) ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + y ^ 2) ^ m := by
    calc ((1 + |y|) ^ 2) ^ m
        ≤ (2 * (1 + y ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) hsq m
      _ = (2 : ℝ) ^ m * (1 + y ^ 2) ^ m := mul_pow 2 (1 + y ^ 2) m
  have hexp : (1 + y ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (1 + y ^ 2) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h := Real.pow_div_factorial_le_exp (1 + y ^ 2) (by positivity) m
    exact (div_le_iff₀ hfac_pos).mp h |>.trans_eq (mul_comm _ _)
  calc (1 + |y|) ^ r * Real.exp (-(y ^ 2))
      ≤ ((2 : ℝ) ^ m * (1 + y ^ 2) ^ m) * Real.exp (-(y ^ 2)) := by
        gcongr; exact hpow1.trans hpow2
    _ ≤ ((2 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp (1 + y ^ 2))) * Real.exp (-(y ^ 2)) := by
        gcongr
    _ = (2 : ℝ) ^ m * (m.factorial : ℝ) * (Real.exp (1 + y ^ 2) * Real.exp (-(y ^ 2))) := by
        ring
    _ = (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf

/-- **Phragmén–Lindelöf convexity principle** under sub-critical double-exponential vertical
growth: if `a < b`, `f : ℂ → E` is complex differentiable on `{z | a < z.re < b}`, continuous on
its closure, satisfies an explicit sub-critical double-exponential vertical growth bound with
exponent `α < π / (b - a)`, and satisfies polynomial vertical bounds
`‖f (a + i t)‖ ≤ M_a * (1 + |t|) ^ k_a` and `‖f (b + i t)‖ ≤ M_b * (1 + |t|) ^ k_b` for arbitrary
real exponents `k_a, k_b : ℝ`, then there exists `C > 0` such that for all `z` with
`z.re ∈ [a, b]`,
`‖f z‖ ≤ C * M_a ^ (1 - θ) * M_b ^ θ * (1 + |z.im|) ^ ((1 - θ) * k_a + θ * k_b)`
where `θ = (z.re - a) / (b - a)`. -/
theorem phragmen_lindelof_convexity_exponent_of_subexp {a b k_a k_b M_a M_b : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hgrowth : ∃ C₀ c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ C₀ * Real.exp (c * Real.exp (α * |z.im|)))
    (ha : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_a * (1 + |t|) ^ k_a)
    (hb : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_b * (1 + |t|) ^ k_b) :
    ∃ C > 0, ∀ z ∈ Complex.re ⁻¹' Set.Icc a b,
      ‖f z‖ ≤ C * M_a ^ (1 - (z.re - a) / (b - a)) * M_b ^ ((z.re - a) / (b - a)) *
        (1 + |z.im|) ^ ((1 - (z.re - a) / (b - a)) * k_a + ((z.re - a) / (b - a)) * k_b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hMa : 0 ≤ M_a := by
    have h0 := ha 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hMb : 0 ≤ M_b := by
    have h0 := hb 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set r : ℝ := max |k_a| |k_b|
  set m : ℕ := ⌈r / 2⌉₊
  set K : ℝ := (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp 1
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  set C : ℝ := Real.exp ((b - a) ^ 2) * K
  have hC_pos : 0 < C := mul_pos (Real.exp_pos _) hK_pos
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  set R : ℝ := 1 + |s.im|
  have hR_ge : 1 ≤ R := by linarith [abs_nonneg s.im]
  have hR_pos : 0 < R := by linarith
  let u : ℂ → ℂ := fun w ↦ (w - (a : ℂ)) / ((b : ℂ) - (a : ℂ))
  let q : ℂ → ℂ := fun w ↦ -((1 - u w) * (k_a : ℂ) + u w * (k_b : ℂ))
  let G : ℂ → ℂ := fun w ↦ Complex.exp ((w - s) ^ 2) * (R : ℂ) ^ (q w)
  have hu_re : ∀ w : ℂ, (u w).re = (w.re - a) / (b - a) := fun w ↦ by
    have hba_c : ((b : ℂ) - (a : ℂ)) = ((b - a : ℝ) : ℂ) := by push_cast; rfl
    simp only [u, hba_c, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
  have hq_re : ∀ w : ℂ,
      (q w).re = -((1 - (w.re - a) / (b - a)) * k_a + ((w.re - a) / (b - a)) * k_b) := fun w ↦ by
    simp only [q, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hu_re]
  have hG_norm : ∀ w : ℂ,
      ‖G w‖ = Real.exp ((w.re - s.re) ^ 2 - (w.im - s.im) ^ 2) * R ^ (q w).re := fun w ↦ by
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
    congr 2
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have hG_diff : Differentiable ℂ G := by
    have hu_diff : Differentiable ℂ u := (differentiable_id.sub_const _).div_const _
    have hq_diff : Differentiable ℂ q :=
      (((differentiable_const 1).sub hu_diff).mul_const _ |>.add (hu_diff.mul_const _)).neg
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    exact (Complex.differentiable_exp.comp ((differentiable_id.sub_const s).pow 2)).mul
      (hq_diff.const_cpow (Or.inl hR_ne))
  have hF_diff : DiffContOnCl ℂ (fun w ↦ G w • f w) (Complex.re ⁻¹' Set.Ioo a b) :=
    hG_diff.diffContOnCl.smul hf
  have hF_growth : ∃ A' c' : ℝ, ∃ α' < Real.pi / (b - a),
      ∀ w ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖G w • f w‖ ≤ A' * Real.exp (c' * Real.exp (α' * |w.im|)) := by
    rcases hgrowth with ⟨C₀, c, α, hα, hbound⟩
    refine ⟨Real.exp ((b - a) ^ 2) * R ^ r * max C₀ 0, c, α, hα, fun w hw ↦ ?_⟩
    have htw : (w.re - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hw.1.le) hba.le,
        (div_le_one hba).mpr (sub_le_sub_right hw.2.le a)⟩
    have hre_sq : (w.re - s.re) ^ 2 ≤ (b - a) ^ 2 := by
      have habs : |w.re - s.re| ≤ b - a := abs_le.mpr ⟨by linarith [hw.1, hs.2],
        by linarith [hw.2, hs.1]⟩
      nlinarith [sq_abs (w.re - s.re), abs_nonneg (w.re - s.re)]
    have hqw_le : (q w).re ≤ r := by
      rw [hq_re w]
      have h1 : -k_a ≤ r := (neg_le_abs k_a).trans (le_max_left _ _)
      have h2 : -k_b ≤ r := (neg_le_abs k_b).trans (le_max_right _ _)
      nlinarith [htw.1, htw.2]
    have hGw_le : ‖G w‖ ≤ Real.exp ((b - a) ^ 2) * R ^ r := by
      rw [hG_norm w]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hR_ge hqw_le)
        (Real.rpow_pos_of_pos hR_pos _).le (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (w.im - s.im)])
    rw [norm_smul]
    calc ‖G w‖ * ‖f w‖
        ≤ (Real.exp ((b - a) ^ 2) * R ^ r) *
            (C₀ * Real.exp (c * Real.exp (α * |w.im|))) :=
          mul_le_mul hGw_le (hbound w hw) (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp ((b - a) ^ 2) * R ^ r) *
            (max C₀ 0 * Real.exp (c * Real.exp (α * |w.im|))) := by
          gcongr; exact le_max_left C₀ 0
      _ = (Real.exp ((b - a) ^ 2) * R ^ r * max C₀ 0) *
            Real.exp (c * Real.exp (α * |w.im|)) := by ring
  have hF_a : ∀ w : ℂ, w.re = a → ‖G w • f w‖ ≤ C * M_a := fun w hw ↦ by
    have hw_eq : w = (a : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    have hfa : ‖f w‖ ≤ M_a * (1 + |w.im|) ^ k_a := by
      conv_lhs => rw [hw_eq]
      exact ha w.im
    have hre_sq : (w.re - s.re) ^ 2 ≤ (b - a) ^ 2 := by
      have habs : |w.re - s.re| ≤ b - a := abs_le.mpr ⟨by linarith [hw, hs.2],
        by linarith [hw, hs.1]⟩
      nlinarith [sq_abs (w.re - s.re), abs_nonneg (w.re - s.re)]
    have hqwa : (q w).re = -k_a := by simp [hq_re w, hw]
    have hratio : R ^ (-k_a) * (1 + |w.im|) ^ k_a ≤ (1 + |w.im - s.im|) ^ r := by
      have hdiv : R ^ (-k_a) * (1 + |w.im|) ^ k_a = ((1 + |w.im|) / R) ^ k_a := by
        rw [Real.div_rpow (by positivity) hR_pos.le, Real.rpow_neg hR_pos.le, div_eq_inv_mul]
      rw [hdiv]
      exact (one_add_abs_div_rpow_le w.im s.im k_a).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - s.im)])
          (le_max_left _ _))
    rw [norm_smul, hG_norm w, hqwa]
    calc Real.exp ((w.re - s.re) ^ 2 - (w.im - s.im) ^ 2) * R ^ (-k_a) * ‖f w‖
        ≤ Real.exp ((w.re - s.re) ^ 2 - (w.im - s.im) ^ 2) * R ^ (-k_a) *
            (M_a * (1 + |w.im|) ^ k_a) := by gcongr
      _ = M_a * Real.exp ((w.re - s.re) ^ 2) *
            ((R ^ (-k_a) * (1 + |w.im|) ^ k_a) * Real.exp (-((w.im - s.im) ^ 2))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ M_a * Real.exp ((b - a) ^ 2) *
            ((1 + |w.im - s.im|) ^ r * Real.exp (-((w.im - s.im) ^ 2))) := by
          gcongr
      _ ≤ M_a * Real.exp ((b - a) ^ 2) * K := by
          gcongr
          exact one_add_abs_rpow_mul_exp_neg_sq_le r (w.im - s.im)
      _ = C * M_a := by simp only [C]; ring
  have hF_b : ∀ w : ℂ, w.re = b → ‖G w • f w‖ ≤ C * M_b := fun w hw ↦ by
    have hw_eq : w = (b : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    have hfb : ‖f w‖ ≤ M_b * (1 + |w.im|) ^ k_b := by
      conv_lhs => rw [hw_eq]
      exact hb w.im
    have hre_sq : (w.re - s.re) ^ 2 ≤ (b - a) ^ 2 := by
      have habs : |w.re - s.re| ≤ b - a := abs_le.mpr ⟨by linarith [hw, hs.2],
        by linarith [hw, hs.1]⟩
      nlinarith [sq_abs (w.re - s.re), abs_nonneg (w.re - s.re)]
    have hqwb : (q w).re = -k_b := by
      simp [hq_re w, hw, div_self hba.ne']
    have hratio : R ^ (-k_b) * (1 + |w.im|) ^ k_b ≤ (1 + |w.im - s.im|) ^ r := by
      have hdiv : R ^ (-k_b) * (1 + |w.im|) ^ k_b = ((1 + |w.im|) / R) ^ k_b := by
        rw [Real.div_rpow (by positivity) hR_pos.le, Real.rpow_neg hR_pos.le, div_eq_inv_mul]
      rw [hdiv]
      exact (one_add_abs_div_rpow_le w.im s.im k_b).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - s.im)])
          (le_max_right _ _))
    rw [norm_smul, hG_norm w, hqwb]
    calc Real.exp ((w.re - s.re) ^ 2 - (w.im - s.im) ^ 2) * R ^ (-k_b) * ‖f w‖
        ≤ Real.exp ((w.re - s.re) ^ 2 - (w.im - s.im) ^ 2) * R ^ (-k_b) *
            (M_b * (1 + |w.im|) ^ k_b) := by gcongr
      _ = M_b * Real.exp ((w.re - s.re) ^ 2) *
            ((R ^ (-k_b) * (1 + |w.im|) ^ k_b) * Real.exp (-((w.im - s.im) ^ 2))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ M_b * Real.exp ((b - a) ^ 2) *
            ((1 + |w.im - s.im|) ^ r * Real.exp (-((w.im - s.im) ^ 2))) := by
          gcongr
      _ ≤ M_b * Real.exp ((b - a) ^ 2) * K := by
          gcongr
          exact one_add_abs_rpow_mul_exp_neg_sq_le r (w.im - s.im)
      _ = C * M_b := by simp only [C]; ring
  have hFs := phragmen_lindelof_strip_subexp_interp hab hF_diff hF_growth hF_a hF_b hs
  set θ : ℝ := (s.re - a) / (b - a)
  set κ : ℝ := (1 - θ) * k_a + θ * k_b
  have hFs' : R ^ (-κ) * ‖f s‖ ≤ C * M_a ^ (1 - θ) * M_b ^ θ := by
    rw [norm_smul, hG_norm s, sub_self, sub_self, zero_pow two_ne_zero, sub_self, Real.exp_zero,
      one_mul, hq_re s] at hFs
    have hsplit : (C * M_a) ^ (1 - θ) * (C * M_b) ^ θ = C * M_a ^ (1 - θ) * M_b ^ θ := by
      rw [Real.mul_rpow hC_pos.le hMa, Real.mul_rpow hC_pos.le hMb]
      calc C ^ (1 - θ) * M_a ^ (1 - θ) * (C ^ θ * M_b ^ θ)
          = (C ^ (1 - θ) * C ^ θ) * M_a ^ (1 - θ) * M_b ^ θ := by ring
        _ = C ^ ((1 - θ) + θ) * M_a ^ (1 - θ) * M_b ^ θ := by rw [← Real.rpow_add hC_pos]
        _ = C * M_a ^ (1 - θ) * M_b ^ θ := by rw [sub_add_cancel, Real.rpow_one]
    exact hFs.trans_eq hsplit
  calc ‖f s‖
      = (R ^ (-κ) * ‖f s‖) * R ^ κ := by
        rw [mul_right_comm, ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (C * M_a ^ (1 - θ) * M_b ^ θ) * R ^ κ := by
        gcongr

/-- **Phragmén–Lindelöf convexity principle** under polynomial vertical growth: if `a < b`,
`f : ℂ → E` is complex differentiable on `{z | a < z.re < b}`, continuous on its closure, has
polynomial vertical growth `‖f z‖ ≤ C₀ * (1 + |z.im|) ^ A` in the open strip, and satisfies
`‖f (a + i t)‖ ≤ M_a * (1 + |t|) ^ k_a` and `‖f (b + i t)‖ ≤ M_b * (1 + |t|) ^ k_b`, then there
exists `C > 0` such that for all `z` with `z.re ∈ [a, b]`,
`‖f z‖ ≤ C * M_a ^ (1 - θ) * M_b ^ θ * (1 + |z.im|) ^ ((1 - θ) * k_a + θ * k_b)`
where `θ = (z.re - a) / (b - a)`. -/
theorem phragmen_lindelof_convexity_exponent {a b k_a k_b M_a M_b : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hpoly : ∃ C₀ A : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
      ‖f z‖ ≤ C₀ * (1 + |z.im|) ^ A)
    (ha : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_a * (1 + |t|) ^ k_a)
    (hb : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_b * (1 + |t|) ^ k_b) :
    ∃ C > 0, ∀ z ∈ Complex.re ⁻¹' Set.Icc a b,
      ‖f z‖ ≤ C * M_a ^ (1 - (z.re - a) / (b - a)) * M_b ^ ((z.re - a) / (b - a)) *
        (1 + |z.im|) ^ ((1 - (z.re - a) / (b - a)) * k_a + ((z.re - a) / (b - a)) * k_b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hgrowth : ∃ C₀ c : ℝ, ∃ α < Real.pi / (b - a),
      ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
        ‖f z‖ ≤ C₀ * Real.exp (c * Real.exp (α * |z.im|)) := by
    rcases hpoly with ⟨C₀, A, hbound⟩
    set α : ℝ := Real.pi / (2 * (b - a))
    have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
    have hα_lt : α < Real.pi / (b - a) := by
      have : Real.pi / (2 * (b - a)) = (Real.pi / (b - a)) / 2 := by field_simp
      rw [show α = Real.pi / (2 * (b - a)) from rfl, this]
      exact half_lt_self (div_pos Real.pi_pos hba)
    set B : ℝ := max A 0
    have hB : 0 ≤ B := le_max_right A 0
    refine ⟨max C₀ 0, B / α, α, hα_lt, fun z hz ↦ ?_⟩
    have h1y : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    have hpowA : (1 + |z.im|) ^ A ≤ (1 + |z.im|) ^ B :=
      Real.rpow_le_rpow_of_exponent_le h1y (le_max_left A 0)
    have hexp1 : 1 + |z.im| ≤ Real.exp |z.im| := by
      linarith [Real.add_one_le_exp |z.im|]
    have hexp2 : (1 + |z.im|) ^ B ≤ Real.exp (|z.im| * B) := by
      calc (1 + |z.im|) ^ B
          ≤ (Real.exp |z.im|) ^ B := Real.rpow_le_rpow (by positivity) hexp1 hB
        _ = Real.exp (|z.im| * B) := (Real.exp_mul |z.im| B).symm
    have hlin : |z.im| * B ≤ (B / α) * Real.exp (α * |z.im|) := by
      have hαy : α * |z.im| ≤ Real.exp (α * |z.im|) := by
        linarith [Real.add_one_le_exp (α * |z.im|)]
      have hy : |z.im| ≤ Real.exp (α * |z.im|) / α := (le_div_iff₀ hα_pos).mpr (by linarith)
      calc |z.im| * B
          ≤ (Real.exp (α * |z.im|) / α) * B := by gcongr
        _ = (B / α) * Real.exp (α * |z.im|) := by ring
    calc ‖f z‖
        ≤ C₀ * (1 + |z.im|) ^ A := hbound z hz
      _ ≤ max C₀ 0 * (1 + |z.im|) ^ A := by
          gcongr; exact le_max_left C₀ 0
      _ ≤ max C₀ 0 * (1 + |z.im|) ^ B := by gcongr
      _ ≤ max C₀ 0 * Real.exp (|z.im| * B) := by gcongr
      _ ≤ max C₀ 0 * Real.exp ((B / α) * Real.exp (α * |z.im|)) := by
          gcongr
  exact phragmen_lindelof_convexity_exponent_of_subexp hab hf hgrowth ha hb

/-- **Phragmén–Lindelöf convexity principle** at a fixed interpolation line
`σ = (1 - θ) * a + θ * b` (`θ ∈ [0, 1]`): under the hypotheses of
`phragmen_lindelof_convexity_exponent`, there exists `C > 0` such that for all `t : ℝ`,
`‖f (((1 - θ) * a + θ * b) + i t)‖` is bounded by
`C * M_a ^ (1 - θ) * M_b ^ θ * (1 + |t|) ^ ((1 - θ) * k_a + θ * k_b)`. -/
theorem phragmen_lindelof_convexity_exponent_at {a b k_a k_b M_a M_b θ : ℝ} {f : ℂ → E}
    (hab : a < b)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b))
    (hpoly : ∃ C₀ A : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Ioo a b,
      ‖f z‖ ≤ C₀ * (1 + |z.im|) ^ A)
    (ha : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_a * (1 + |t|) ^ k_a)
    (hb : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_b * (1 + |t|) ^ k_b)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ t : ℝ,
      ‖f ((((1 - θ) * a + θ * b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * M_a ^ (1 - θ) * M_b ^ θ * (1 + |t|) ^ ((1 - θ) * k_a + θ * k_b) := by
  rcases phragmen_lindelof_convexity_exponent hab hf hpoly ha hb with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun t ↦ ?_⟩
  set z : ℂ := (((1 - θ) * a + θ * b : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hz_re : z.re = (1 - θ) * a + θ * b := by simp [z]
  have hz_im : z.im = t := by simp [z]
  have hz_mem : z ∈ Complex.re ⁻¹' Set.Icc a b := by
    simp only [Set.mem_preimage, hz_re, Set.mem_Icc]
    exact ⟨by nlinarith [hθ.1, hab], by nlinarith [hθ.2, hab]⟩
  have hfrac : (z.re - a) / (b - a) = θ := by
    rw [hz_re]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have : (1 - θ) * a + θ * b - a = θ * (b - a) := by ring
    rw [this, mul_div_cancel_right₀ θ hba]
  simpa only [hfrac, hz_im] using hbound z hz_mem

/-! ### Hadamard's Three-Circles Theorem in Exponential, Logarithmic, and Convexity Forms -/

/-- **Hadamard's three-circles theorem** (explicit logarithmic-exponent form): for `0 < r₁ < r₂`,
`r ∈ [r₁, r₂]`, and `f : ℂ → E` continuous on `Complex.closedAnnulusAt c r₁ r₂` and complex
differentiable on `Complex.openAnnulusAt c r₁ r₂`,
`circleMaxNorm f c r ≤ circleMaxNorm f c r₁ ^ (1 - θ) * circleMaxNorm f c r₂ ^ θ`
with `θ = Real.log (r / r₁) / Real.log (r₂ / r₁)`. -/
theorem hadamard_three_circles {f : ℂ → E} {c : ℂ} {r₁ r₂ r : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hf_cont : ContinuousOn f (Complex.closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (Complex.openAnnulusAt c r₁ r₂))
    (hmem : r ∈ Set.Icc r₁ r₂) :
    Complex.circleMaxNorm f c r ≤
      Complex.circleMaxNorm f c r₁ ^ (1 - Real.log (r / r₁) / Real.log (r₂ / r₁)) *
        Complex.circleMaxNorm f c r₂ ^ (Real.log (r / r₁) / Real.log (r₂ / r₁)) := by
  simpa only [Complex.annulusExponent_def] using
    Complex.circleMaxNorm_le_rpow_annulusExponent hr₁ hr hf_cont hf_diff hmem

/-- **Hadamard's three-circles theorem** (logarithmic determinant form): for `0 < r₁ < r₂`,
`r ∈ [r₁, r₂]`, `f : ℂ → E` continuous on `Complex.closedAnnulusAt c r₁ r₂` and complex
differentiable on `Complex.openAnnulusAt c r₁ r₂` with strictly positive circle maximum norms at
`r₁`, `r`, and `r₂`,
`log (r₂ / r₁) * log M(r) ≤ log (r₂ / r) * log M(r₁) + log (r / r₁) * log M(r₂)`. -/
theorem hadamard_three_circles_log_form {f : ℂ → E} {c : ℂ} {r₁ r₂ r : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hf_cont : ContinuousOn f (Complex.closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (Complex.openAnnulusAt c r₁ r₂))
    (hmem : r ∈ Set.Icc r₁ r₂)
    (hM₁ : 0 < Complex.circleMaxNorm f c r₁)
    (hM₂ : 0 < Complex.circleMaxNorm f c r₂)
    (hM : 0 < Complex.circleMaxNorm f c r) :
    Real.log (r₂ / r₁) * Real.log (Complex.circleMaxNorm f c r) ≤
      Real.log (r₂ / r) * Real.log (Complex.circleMaxNorm f c r₁) +
        Real.log (r / r₁) * Real.log (Complex.circleMaxNorm f c r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hr_pos : 0 < r := hr₁.trans_le hmem.1
  have hL : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  set θ : ℝ := Real.log (r / r₁) / Real.log (r₂ / r₁)
  have h3 := hadamard_three_circles hr₁ hr hf_cont hf_diff hmem
  have hlog := Real.log_le_log hM h3
  rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ _).ne' (Real.rpow_pos_of_pos hM₂ _).ne',
    Real.log_rpow hM₁, Real.log_rpow hM₂] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hL.le
  have hLθ : Real.log (r₂ / r₁) * θ = Real.log (r / r₁) := mul_div_cancel₀ _ hL.ne'
  have hL1θ : Real.log (r₂ / r₁) * (1 - θ) = Real.log (r₂ / r) := by
    rw [mul_sub, mul_one, hLθ, Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr_pos.ne' hr₁.ne',
      Real.log_div hr₂.ne' hr_pos.ne']
    ring
  calc Real.log (r₂ / r₁) * Real.log (Complex.circleMaxNorm f c r)
      ≤ Real.log (r₂ / r₁) * ((1 - θ) * Real.log (Complex.circleMaxNorm f c r₁) +
          θ * Real.log (Complex.circleMaxNorm f c r₂)) := hmul
    _ = (Real.log (r₂ / r₁) * (1 - θ)) * Real.log (Complex.circleMaxNorm f c r₁) +
          (Real.log (r₂ / r₁) * θ) * Real.log (Complex.circleMaxNorm f c r₂) := by ring
    _ = Real.log (r₂ / r) * Real.log (Complex.circleMaxNorm f c r₁) +
          Real.log (r / r₁) * Real.log (Complex.circleMaxNorm f c r₂) := by rw [hL1θ, hLθ]

/-- **Logarithmic convexity of concentric circle maximum norms**: if `I ⊆ ℝ` is convex, `f : ℂ → E`
is complex differentiable on `{z | z ≠ c ∧ Real.log ‖z - c‖ ∈ I}`, and
`circleMaxNorm f c (Real.exp t) > 0` for all `t ∈ I`, then
`t ↦ Real.log (circleMaxNorm f c (Real.exp t))` is convex on `I`. -/
theorem hadamard_three_circles_log_convex {f : ℂ → E} {c : ℂ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hf : DifferentiableOn ℂ f {z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I})
    (hpos : ∀ t ∈ I, 0 < Complex.circleMaxNorm f c (Real.exp t)) :
    ConvexOn ℝ I (fun t ↦ Real.log (Complex.circleMaxNorm f c (Real.exp t))) :=
  Complex.convexOn_log_circleMaxNorm_exp hI hf hpos

/-! ### Sharpness and Non-Vacuity Witnesses -/

private lemma sSupNormIm_exp_mul (α σ : ℝ) :
    Complex.HadamardThreeLines.sSupNormIm (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) σ =
      Real.exp (α * σ) := by
  have himg : (norm ∘ fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) '' (Complex.re ⁻¹' {σ}) =
      {Real.exp (α * σ)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Set.mem_singleton_iff]
      have hz_eq : z.re = σ := hz
      rw [hz_eq]
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      refine ⟨(σ : ℂ), by simp, ?_⟩
      simp only [Function.comp_apply, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hy]
  change sSup ((norm ∘ fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) '' (Complex.re ⁻¹' {σ})) =
    Real.exp (α * σ)
  rw [himg, csSup_singleton]

/-- **Sharpness witness for Hadamard's three-lines theorem**: for any real `α` and any `a, b, θ`,
the entire function `z ↦ Complex.exp (α * z)` attains exact equality in `hadamard_three_lines`. -/
theorem hadamard_three_lines_exp_sharpness (α a b θ : ℝ) :
    Complex.HadamardThreeLines.sSupNormIm
        (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) ((1 - θ) * a + θ * b) =
      Complex.HadamardThreeLines.sSupNormIm (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) a ^ (1 - θ) *
        Complex.HadamardThreeLines.sSupNormIm (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) b ^ θ := by
  rw [sSupNormIm_exp_mul, sSupNormIm_exp_mul, sSupNormIm_exp_mul,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- **Sharpness witness for the critical double-exponential threshold**: the entire function
`f(z) = Complex.exp (Complex.exp (-Complex.I * z))` on the strip `(-π / 2, π / 2)` has unit norm
on both vertical boundary lines `Re z = ±π / 2`, grows at the critical double-exponential rate
`α = 1 = π / (π / 2 - (-π / 2))`, and is unbounded along the imaginary axis `Re z = 0`. -/
theorem phragmen_lindelof_strip_subexp_sharpness :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp (-Complex.I * z))
    DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ z : ℂ, z.re = -(Real.pi / 2) → ‖f z‖ = 1) ∧
      (∀ z : ℂ, z.re = Real.pi / 2 → ‖f z‖ = 1) ∧
      (∀ z ∈ Complex.re ⁻¹' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ‖f z‖ ≤ 1 * Real.exp (1 * Real.exp
          ((Real.pi / (Real.pi / 2 - -(Real.pi / 2))) * |z.im|))) ∧
      (∀ M : ℝ, ∃ t : ℝ, M < ‖f ((t : ℂ) * Complex.I)‖) := by
  intro f
  have hnorm : ∀ z : ℂ, ‖f z‖ = Real.exp (Real.exp z.im * Real.cos z.re) := fun z ↦ by
    simp only [f, Complex.norm_exp, Complex.exp_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      zero_mul, Complex.neg_im, Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg,
      Complex.mul_im, zero_add, Real.cos_neg]
  have hcrit : Real.pi / (Real.pi / 2 - -(Real.pi / 2)) = 1 := by
    have : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
    rw [this, div_self Real.pi_pos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Complex.differentiable_exp.comp
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (-Complex.I)))).diffContOnCl
  · intro z hz
    rw [hnorm z, hz, Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · intro z hz
    rw [hnorm z, hz, Real.cos_pi_div_two, mul_zero, Real.exp_zero]
  · intro z _
    rw [hnorm z, hcrit, one_mul, one_mul, one_mul]
    refine Real.exp_le_exp.mpr ?_
    calc Real.exp z.im * Real.cos z.re
        ≤ Real.exp z.im * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one z.re) (Real.exp_pos _).le
      _ = Real.exp z.im := mul_one _
      _ ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  · intro M
    refine ⟨max M 0, ?_⟩
    have hre : (((max M 0 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    have him : (((max M 0 : ℝ) : ℂ) * Complex.I).im = max M 0 := by simp
    rw [hnorm, hre, him, Real.cos_zero, mul_one]
    have h1 : max M 0 + 1 ≤ Real.exp (max M 0) := by
      linarith [Real.add_one_le_exp (max M 0)]
    have h2 : Real.exp (max M 0) + 1 ≤ Real.exp (Real.exp (max M 0)) := by
      linarith [Real.add_one_le_exp (Real.exp (max M 0))]
    linarith [le_max_left M 0]

/-- **Sharpness witness for Hadamard's three-circles theorem**: for any center `c : ℂ`, integer
exponent `k : ℤ`, radii `0 < r₁ < r₂`, and `r ∈ [r₁, r₂]`, the Laurent monomial `z ↦ (z - c) ^ k`
attains exact equality in `hadamard_three_circles`. -/
theorem hadamard_three_circles_zpow_sharpness (c : ℂ) (k : ℤ) {r₁ r₂ r : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hmem : r ∈ Set.Icc r₁ r₂) :
    Complex.circleMaxNorm (fun z : ℂ ↦ (z - c) ^ k) c r =
      Complex.circleMaxNorm (fun z : ℂ ↦ (z - c) ^ k) c r₁ ^
          (1 - Real.log (r / r₁) / Real.log (r₂ / r₁)) *
        Complex.circleMaxNorm (fun z : ℂ ↦ (z - c) ^ k) c r₂ ^
          (Real.log (r / r₁) / Real.log (r₂ / r₁)) := by
  simpa only [one_mul, Complex.annulusExponent_def] using
    Complex.circleMaxNorm_const_mul_sub_zpow_eq_rpow_annulusExponent 1 c k hr₁ hr hmem

end Complex.GrowthToolkit
