/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Bloch–Bergman Duality $(A^1(\mathbb{D}))^* \simeq_{\mathrm{anti}} \mathscr{B}(\mathbb{D})$

Establishes the full continuous sesquilinear Bloch–Bergman pairing
`Complex.blochBergmanPairing` and the antilinear Banach-space isomorphism
`Complex.DiskBlochSpace.bergmanOneDualEquiv` identifying the continuous dual
`StrongDual ℂ (DiskBergmanSpace 1)` of the Bergman space $A^1(\mathbb{D})$ with the Bloch space
`Complex.DiskBlochSpace` ($\mathscr{B}(\mathbb{D})$).

## Main declarations

* `Complex.instFactOneLeOneReal`, `Complex.diskArea_eq_diskAreaMeasure`,
  `Complex.DiskBergmanSpace.integrable_diskArea`,
  `Complex.DiskBergmanSpace.norm_eq_integral_norm`,
  `Complex.DiskBergmanSpace.eq_of_eq_on_monomial`,
  `Complex.DiskBergmanSpace.taylorCoeffCLM_monomial`,
  `Complex.DiskBergmanSpace.conjInvolution_monomial`,
  `Complex.DiskBlochSpace.taylorCoeffCLM_conjInvolution`:
  $A^1(\mathbb{D})$ integrability, monomial density extensionality, and Taylor-coefficient
  identities.
* `Complex.blochBergmanPairing`, `Complex.blochBergmanPairing_def`,
  `Complex.norm_blochBergmanPairing_le`, `Complex.norm_blochBergmanPairing_apply_le`,
  `Complex.blochBergmanPairing_monomial`, `Complex.blochBergmanPairing_sum_smul_monomial`,
  `Complex.blochBergmanPairing_radDil`:
  continuous sesquilinear Bloch–Bergman pairing via `Complex.blochBergmanWeight`, explicit
  operator-norm bound, monomial formula, and radial-dilation Taylor-series formula.
* `Complex.tendsto_integral_ball_star_mul_blochBergmanPairing`,
  `Complex.tendsto_tsum_taylorCoeff_pow_two_mul_add_two_blochBergmanPairing`,
  `Complex.tendsto_tsum_taylorCoeff_pow_blochBergmanPairing`:
  radial area-integral and radial Taylor-series limit characterizations of
  `Complex.blochBergmanPairing`.
* `Complex.blochBergmanPairing_injective`, `Complex.blochBergmanPairing_surjective`,
  `Complex.norm_le_five_mul_norm_blochBergmanPairing`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_def`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_apply`,
  `Complex.DiskBlochSpace.norm_bergmanOneDualEquiv_le`,
  `Complex.DiskBlochSpace.norm_bergmanOneDualEquiv_symm_le`:
  full Bloch–Bergman antilinear Banach-space isomorphism
  `DiskBlochSpace ≃SL[starRingEnd ℂ] StrongDual ℂ (DiskBergmanSpace 1)` with explicit
  two-sided norm equivalence.
* `Complex.blochBergmanPairing_conjInvolution`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_conjInvolution`:
  compatibility of the Bloch–Bergman pairing and duality isomorphism with Schwarz conjugation.
* `Complex.blochBergmanPairing_monomial_monomial`,
  `Complex.blochBergmanPairing_monomial_zero_zero`,
  `Complex.blochBergmanPairing_monomial_zero_one`,
  `Complex.blochBergmanPairing_negLogOneSub_monomial_one`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_symm_taylorCoeffCLM`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_symm_evalCLM_zero`,
  `Complex.DiskBlochSpace.bergmanOneDualEquiv_symm_evalCLM_apply_of_mem`:
  concrete duality evaluations, reproducing-kernel identification, and nontrivial witnesses
  (including unbounded Bloch functions).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Measure Identification, $A^1(\mathbb{D})$ Integrability, and Monomial Helpers -/

section Setup

/-- Canonical witness `Fact (1 ≤ (1 : ℝ))` for the $p = 1$ Bergman space `DiskBergmanSpace 1`. -/
instance instFactOneLeOneReal : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-- `Complex.diskArea` and `Complex.diskAreaMeasure` coincide definitionally. -/
theorem diskArea_eq_diskAreaMeasure : diskArea = diskAreaMeasure := rfl

/-- Every element of `DiskBergmanSpace 1` is Bochner integrable against `Complex.diskArea`. -/
theorem DiskBergmanSpace.integrable_diskArea (g : DiskBergmanSpace 1) :
    Integrable (g : ℂ → ℂ) diskArea := by
  have hm := g.memLp
  rw [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure] at hm
  exact memLp_one_iff_integrable.mp hm

/-- The $A^1(\mathbb{D})$ norm equals the area integral of the pointwise norm. -/
theorem DiskBergmanSpace.norm_eq_integral_norm (g : DiskBergmanSpace 1) :
    ‖g‖ = ∫ z, ‖g z‖ ∂diskArea := by
  simpa [diskArea_eq_diskAreaMeasure] using g.norm_rpow_eq_integral

/-- Two continuous `ℂ`-linear maps out of `DiskBergmanSpace p` that agree on all monomials
`DiskBergmanSpace.monomial p n` are equal. -/
theorem DiskBergmanSpace.eq_of_eq_on_monomial {p : ℝ} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : DiskBergmanSpace p →L[ℂ] E}
    (h : ∀ n : ℕ, T₁ (DiskBergmanSpace.monomial p n) = T₂ (DiskBergmanSpace.monomial p n)) :
    T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (DiskBergmanSpace.monomial p)) : Set (DiskBergmanSpace p)) := by
    intro g hg
    refine Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩; exact h n
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact ContinuousLinearMap.ext fun g ↦
    congrFun (Continuous.ext_on (DiskBergmanSpace.dense_span_monomial (p := p))
      T₁.continuous T₂.continuous hspan) g

/-- The `n`-th Taylor coefficient of `DiskBergmanSpace.monomial p k` is `1` if `n = k` and `0`
otherwise. -/
theorem DiskBergmanSpace.taylorCoeffCLM_monomial {p : ℝ} [Fact (1 ≤ p)] (n k : ℕ) :
    DiskBergmanSpace.taylorCoeffCLM p n (DiskBergmanSpace.monomial p k) =
      if n = k then 1 else 0 := by
  rw [DiskBergmanSpace.taylorCoeffCLM_apply,
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
      isOpen_ball.mem_nhds (mem_ball_self one_pos),
      fun _ hz ↦ DiskBergmanSpace.monomial_apply_of_mem p k hz⟩).iteratedDeriv_eq n,
    iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp

/-- Schwarz conjugation fixes every monomial `DiskBergmanSpace.monomial p n`. -/
@[simp]
theorem DiskBergmanSpace.conjInvolution_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    DiskBergmanSpace.conjInvolution p (DiskBergmanSpace.monomial p n) =
      DiskBergmanSpace.monomial p n := by
  ext z hz
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  rw [DiskBergmanSpace.conjInvolution_apply_of_mem _ hz,
    DiskBergmanSpace.monomial_apply_of_mem p n hsz,
    DiskBergmanSpace.monomial_apply_of_mem p n hz, star_pow, star_star]

private lemma hasFPowerSeriesOnBall_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (f w)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]; norm_num
  have hlim : Tendsto (fun n : ℕ ↦ ‖c n * ((1 / 2 : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (h _ hhalf).summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ ‖c n * ((1 / 2 : ℝ) : ℂ) ^ n‖)
  have hbd : ∀ n : ℕ,
      ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ n ≤ C := by
    intro n
    have hnorm_ofS : ‖FormalMultilinearSeries.ofScalars ℂ c n‖ = ‖c n‖ := by simp
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hnorm_ofS, hcoe, ← Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← norm_pow,
      ← norm_mul]
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖c k * ((1 / 2 : ℝ) : ℂ) ^ k‖)
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hlt := hN n (by omega)
      rw [Real.dist_eq, sub_zero] at hlt
      exact ((le_abs_self _).trans hlt.le).trans (le_max_left _ _)
  refine ⟨?_, ENNReal.coe_pos.mpr (by norm_num), ?_⟩
  · exact FormalMultilinearSeries.le_radius_of_bound _ C hbd
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hy1 : y ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have hy_half : (‖y‖₊ : ℝ) < (1 / 2 : ℝ) := by exact_mod_cast hy
      exact hy_half.trans (by norm_num)
    rw [zero_add]
    exact (h y hy1).congr_fun fun n ↦ by
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma taylorCoeffCLM_eq_of_hasSum (f : DiskBlochSpace) {c : ℕ → ℂ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (f w)) (n : ℕ) :
    DiskBlochSpace.taylorCoeffCLM n f = c n := by
  have h1 := hasFPowerSeriesOnBall_of_hasSum_ball (fun w hw ↦ f.hasSum_taylorCoeffCLM_mul_pow hw)
  have h2 := hasFPowerSeriesOnBall_of_hasSum_ball h
  have heq := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ (1 : ℂ))) heq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hn

/-- Schwarz conjugation conjugates Taylor coefficients in `DiskBlochSpace`. -/
@[simp]
theorem DiskBlochSpace.taylorCoeffCLM_conjInvolution (n : ℕ) (f : DiskBlochSpace) :
    DiskBlochSpace.taylorCoeffCLM n (DiskBlochSpace.conjInvolution f) =
      star (DiskBlochSpace.taylorCoeffCLM n f) := by
  refine taylorCoeffCLM_eq_of_hasSum (DiskBlochSpace.conjInvolution f)
    (c := fun k ↦ star (DiskBlochSpace.taylorCoeffCLM k f)) (fun w hw ↦ ?_) n
  have hsw : star w ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hw
  have hs := (f.hasSum_taylorCoeffCLM_mul_pow hsw).map (starRingEnd ℂ) continuous_conj
  exact hs.congr_fun fun k ↦ by
    simp only [Function.comp_apply, map_mul, map_pow, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]

end Setup

/-! ### The Continuous Sesquilinear Bloch–Bergman Pairing -/

section Pairing

private lemma blochBergmanWeight_add (f₁ f₂ : DiskBlochSpace) (z : ℂ) :
    blochBergmanWeight (f₁ + f₂) z = blochBergmanWeight f₁ z + blochBergmanWeight f₂ z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [blochBergmanWeight_of_mem _ hz, blochBergmanWeight_of_mem _ hz,
      blochBergmanWeight_of_mem _ hz, DiskBlochSpace.add_apply]
    have hd1 := f₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hd2 := f₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hfun : ((f₁ + f₂ : DiskBlochSpace) : ℂ → ℂ) = fun w ↦ f₁ w + f₂ w := rfl
    rw [hfun, deriv_fun_add hd1 hd2]; ring
  · simp [blochBergmanWeight_of_notMem _ hz]

private lemma blochBergmanWeight_smul (c : ℂ) (f : DiskBlochSpace) (z : ℂ) :
    blochBergmanWeight (c • f) z = c * blochBergmanWeight f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [blochBergmanWeight_of_mem _ hz, blochBergmanWeight_of_mem _ hz,
      DiskBlochSpace.smul_apply]
    have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hfun : ((c • f : DiskBlochSpace) : ℂ → ℂ) = fun w ↦ c * f w := rfl
    rw [hfun, deriv_const_mul c hdf]; ring
  · simp [blochBergmanWeight_of_notMem _ hz]

private lemma integrable_star_blochBergmanWeight_mul (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    Integrable (fun z ↦ star (blochBergmanWeight f z) * g z) diskArea := by
  have hmeas : AEStronglyMeasurable (fun z ↦ star (blochBergmanWeight f z) * g z) diskArea := by
    rw [diskArea_eq_diskAreaMeasure]
    exact aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((continuousOn_blochBergmanWeight f).star.mul g.continuousOn)
  exact (g.integrable_diskArea.norm.const_mul (7 * ‖f‖)).mono' hmeas <|
    Eventually.of_forall fun z ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (norm_blochBergmanWeight_le f z) (norm_nonneg _)

/-- The continuous sesquilinear Bloch–Bergman duality pairing
$\langle f, g \rangle = \int_{\mathbb{D}} \overline{W f(z)}\, g(z)\, \mathrm{d}A(z)$
between `Complex.DiskBlochSpace` ($\mathscr{B}(\mathbb{D})$) and
`Complex.DiskBergmanSpace 1` ($A^1(\mathbb{D})$), antilinear in `f` and complex-linear in `g`. -/
def blochBergmanPairing :
    DiskBlochSpace →SL[starRingEnd ℂ] StrongDual ℂ (DiskBergmanSpace 1) :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∫ z, star (blochBergmanWeight f z) * g z ∂diskArea
          map_add' := fun g₁ g₂ ↦ by
            simp only [DiskBergmanSpace.add_apply, mul_add]
            exact integral_add (integrable_star_blochBergmanWeight_mul f g₁)
              (integrable_star_blochBergmanWeight_mul f g₂)
          map_smul' := fun c g ↦ by
            simp only [DiskBergmanSpace.smul_apply, RingHom.id_apply, smul_eq_mul,
              ← integral_const_mul]
            congr 1; ext z; ring }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, blochBergmanWeight_add,
          star_add, add_mul]
        exact integral_add (integrable_star_blochBergmanWeight_mul f₁ g)
          (integrable_star_blochBergmanWeight_mul f₂ g)
      map_smul' := fun c f ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          blochBergmanWeight_smul, star_mul', Complex.star_def, mul_assoc, integral_const_mul] }
    7 fun f g ↦ by
      change ‖∫ z, star (blochBergmanWeight f z) * g z ∂diskArea‖ ≤ 7 * ‖f‖ * ‖g‖
      rw [g.norm_eq_integral_norm]
      exact norm_integral_star_blochBergmanWeight_mul_le f g.integrable_diskArea

/-- Definitional expansion of `Complex.blochBergmanPairing` in terms of
`Complex.blochBergmanWeight`. -/
theorem blochBergmanPairing_def (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    blochBergmanPairing f g = ∫ z, star (blochBergmanWeight f z) * g z ∂diskArea :=
  rfl

/-- Quantitative joint norm bound `‖blochBergmanPairing f g‖ ≤ 7 * ‖f‖ * ‖g‖`. -/
theorem norm_blochBergmanPairing_le (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    ‖blochBergmanPairing f g‖ ≤ 7 * ‖f‖ * ‖g‖ := by
  rw [blochBergmanPairing_def, g.norm_eq_integral_norm]
  exact norm_integral_star_blochBergmanWeight_mul_le f g.integrable_diskArea

/-- Operator norm bound `‖blochBergmanPairing f‖ ≤ 7 * ‖f‖` in
`StrongDual ℂ (DiskBergmanSpace 1)`. -/
theorem norm_blochBergmanPairing_apply_le (f : DiskBlochSpace) :
    ‖blochBergmanPairing f‖ ≤ 7 * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ norm_blochBergmanPairing_le f g

/-- Exact monomial pairing formula:
`blochBergmanPairing f (DiskBergmanSpace.monomial 1 n) = star (taylorCoeffCLM n f) / (n + 1)`. -/
@[simp]
theorem blochBergmanPairing_monomial (f : DiskBlochSpace) (n : ℕ) :
    blochBergmanPairing f (DiskBergmanSpace.monomial 1 n) =
      star (DiskBlochSpace.taylorCoeffCLM n f) / (n + 1 : ℂ) := by
  rw [blochBergmanPairing_def, ← integral_star_blochBergmanWeight_mul_pow f n]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [DiskBergmanSpace.monomial_apply_of_mem 1 n hz]

/-- Exact finite-polynomial pairing formula for `Complex.blochBergmanPairing`. -/
theorem blochBergmanPairing_sum_smul_monomial (f : DiskBlochSpace) (s : Finset ℕ) (c : ℕ → ℂ) :
    blochBergmanPairing f (∑ n ∈ s, c n • DiskBergmanSpace.monomial 1 n) =
      ∑ n ∈ s, c n * (star (DiskBlochSpace.taylorCoeffCLM n f) / (n + 1 : ℂ)) := by
  simp [map_sum, map_smul, blochBergmanPairing_monomial]

/-! ### Radial Area-Integral and Taylor-Series Limit Characterizations -/

/-- Exact Taylor-series formula for the Bloch–Bergman pairing against radial dilations
`DiskBergmanSpace.radDil 1 r` (`0 ≤ r < 1`). -/
theorem blochBergmanPairing_radDil (f : DiskBlochSpace) (g : DiskBergmanSpace 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    blochBergmanPairing f (DiskBergmanSpace.radDil 1 r hr0 hr1.le g) =
      ∑' n : ℕ, (star (DiskBlochSpace.taylorCoeffCLM n f) *
        DiskBergmanSpace.taylorCoeffCLM 1 n g / (n + 1 : ℂ)) * (r : ℂ) ^ n := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · have hrad0 : DiskBergmanSpace.radDil 1 0 le_rfl (by norm_num) g =
        g 0 • DiskBergmanSpace.monomial 1 0 := by
      ext z hz; simp [hz]
    rw [hrad0, map_smul, blochBergmanPairing_monomial, smul_eq_mul]
    have hterm : (fun n : ℕ ↦ (star (DiskBlochSpace.taylorCoeffCLM n f) *
          DiskBergmanSpace.taylorCoeffCLM 1 n g / (n + 1 : ℂ)) * ((0 : ℝ) : ℂ) ^ n) =
        fun n : ℕ ↦ if n = 0 then star (DiskBlochSpace.taylorCoeffCLM 0 f) * g 0 else 0 := by
      ext n
      cases n with
      | zero => simp [DiskBergmanSpace.taylorCoeffCLM_apply]
      | succ k => simp
    rw [hterm, tsum_ite_eq 0]; ring
  · let s : ℝ := Real.sqrt r
    have hs0 : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hs1 : s < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt hr0 hr1
    have hssq : s ^ 2 = r := Real.sq_sqrt hr0
    have hcsq : (s : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast hssq
    have h1 := integral_ball_star_mul_eq_blochBergmanWeight f g.differentiableOn hs0 hs1
    have h2 := integral_ball_star_mul_eq_tsum f g.differentiableOn hs0 hs1
    have heq := h1.symm.trans h2
    have hrad_int : ∫ z, star (blochBergmanWeight f z) * g (((s ^ 2 : ℝ) : ℂ) * z) ∂diskArea =
        blochBergmanPairing f (DiskBergmanSpace.radDil 1 r hr0 hr1.le g) := by
      rw [blochBergmanPairing_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [DiskBergmanSpace.radDil_apply_of_mem _ _ _ _ hz, hssq]
    have htsum : (∑' n : ℕ, (star (DiskBlochSpace.taylorCoeffCLM n f) *
          ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) / (n + 1 : ℂ)) * (s : ℂ) ^ (2 * n + 2)) =
        (r : ℂ) * ∑' n : ℕ, (star (DiskBlochSpace.taylorCoeffCLM n f) *
          DiskBergmanSpace.taylorCoeffCLM 1 n g / (n + 1 : ℂ)) * (r : ℂ) ^ n := by
      rw [← tsum_mul_left]
      congr 1; ext n
      rw [DiskBergmanSpace.taylorCoeffCLM_apply, pow_add, pow_mul, hcsq]; ring
    rw [hrad_int, hcsq, htsum] at heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq

/-- Radial area-integral limit characterization of `Complex.blochBergmanPairing`:
$\langle f, g \rangle = \lim_{r \to 1^-} \int_{|z| < r} \overline{f(z)}\, g(z)\, \mathrm{d}A(z)$. -/
theorem tendsto_integral_ball_star_mul_blochBergmanPairing
    (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    Tendsto (fun r : ℝ ↦ ∫ z in ball (0 : ℂ) r, star (f z) * g z ∂diskArea)
      (𝓝[<] (1 : ℝ)) (𝓝 (blochBergmanPairing f g)) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact show r ^ 2 < 1 by nlinarith
  have hrad := ((blochBergmanPairing f).continuous.tendsto g).comp
    ((DiskBergmanSpace.tendsto_radDil g).comp hsq)
  have hrc : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (((Complex.continuous_ofReal.tendsto (1 : ℝ)).pow 2).mono_left nhdsWithin_le_nhds)
  have hprod : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 *
        blochBergmanPairing f (if h : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 then
          DiskBergmanSpace.radDil 1 (r ^ 2) h.1 h.2 g else g))
      (𝓝[<] (1 : ℝ)) (𝓝 (blochBergmanPairing f g)) := by
    simpa using hrc.mul hrad
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hcond : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 := ⟨sq_nonneg r, by nlinarith⟩
  split_ifs
  rw [integral_ball_star_mul_eq_blochBergmanWeight f g.differentiableOn hr0 hr1,
    blochBergmanPairing_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [DiskBergmanSpace.radDil_apply_of_mem _ _ _ _ hz]

/-- Radial Taylor-series limit characterization of `Complex.blochBergmanPairing` with factor
$r^{2n+2}$:
$\langle f, g \rangle = \lim_{r \to 1^-} \sum_{n=0}^{\infty} \frac{\overline{a_n} b_n}{n + 1}
r^{2n+2}$. -/
theorem tendsto_tsum_taylorCoeff_pow_two_mul_add_two_blochBergmanPairing
    (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
        (star (DiskBlochSpace.taylorCoeffCLM n f) *
          DiskBergmanSpace.taylorCoeffCLM 1 n g / (n + 1 : ℂ)) * (r : ℂ) ^ (2 * n + 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (blochBergmanPairing f g)) := by
  refine (tendsto_integral_ball_star_mul_blochBergmanPairing f g).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  simpa [DiskBergmanSpace.taylorCoeffCLM_apply] using
    integral_ball_star_mul_eq_tsum f g.differentiableOn hr0 hr1

/-- Radial Taylor-series limit characterization of `Complex.blochBergmanPairing` with factor
$r^n$:
$\langle f, g \rangle = \lim_{r \to 1^-} \sum_{n=0}^{\infty} \frac{\overline{a_n} b_n}{n + 1}
r^n$. -/
theorem tendsto_tsum_taylorCoeff_pow_blochBergmanPairing
    (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
        (star (DiskBlochSpace.taylorCoeffCLM n f) *
          DiskBergmanSpace.taylorCoeffCLM 1 n g / (n + 1 : ℂ)) * (r : ℂ) ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (blochBergmanPairing f g)) := by
  have hrad := ((blochBergmanPairing f).continuous.tendsto g).comp
    (DiskBergmanSpace.tendsto_radDil g)
  refine hrad.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hcond : 0 ≤ r ∧ r ≤ 1 := ⟨hr0.le, hr1.le⟩
  change blochBergmanPairing f (if h : 0 ≤ r ∧ r ≤ 1 then
      DiskBergmanSpace.radDil 1 r h.1 h.2 g else g) = _
  split_ifs
  exact blochBergmanPairing_radDil f g hr0.le hr1

end Pairing

/-! ### Bijectivity and the Full Bloch–Bergman Antilinear Isomorphism -/

section DualityIsomorphism

private lemma one_sub_sq_mul_sum_succ_mul_pow (u : ℂ) (N : ℕ) :
    (1 - u) ^ 2 * ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * u ^ n =
      1 - ((N + 1 : ℕ) : ℂ) * u ^ N + (N : ℂ) * u ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_smul_monomial_apply_one (s : Finset ℕ) (c : ℕ → ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ n ∈ s, c n • DiskBergmanSpace.monomial 1 n) z = ∑ n ∈ s, c n * z ^ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, DiskBergmanSpace.add_apply,
      DiskBergmanSpace.smul_apply, DiskBergmanSpace.monomial_apply_of_mem 1 a hz, ih]

private lemma differentiableOn_bergmanKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - star w * z) ^ 2)⁻¹) (ball (0 : ℂ) 1) := by
  refine (((differentiableOn_const (1 : ℂ)).fun_sub
    ((differentiableOn_const (star w)).fun_mul differentiableOn_id)).fun_pow 2).fun_inv
    fun z hz ↦ ?_
  have h1 : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (star w * z)
    rw [norm_one, norm_mul, norm_star] at this
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg w, norm_nonneg z]
  exact pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp hw)) h1))

private lemma memLp_bergmanKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MemLp (fun z : ℂ ↦ ((1 - star w * z) ^ 2)⁻¹) (ENNReal.ofReal 1) diskAreaMeasure := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  rw [ENNReal.ofReal_one]
  refine MemLp.of_bound
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_bergmanKernel hw).continuousOn)
    ((1 - ‖w‖) ^ 2)⁻¹ ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  have h1 : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (star w * z)
    rw [norm_one, norm_mul, norm_star] at this
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg w, norm_nonneg z]
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le h1 2)

private def bergmanKernelElement {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : DiskBergmanSpace 1 :=
  DiskBergmanSpace.mkOfDifferentiableOn 1 (fun z ↦ ((1 - star w * z) ^ 2)⁻¹)
    (differentiableOn_bergmanKernel hw) (memLp_bergmanKernel hw)

private lemma bergmanKernelElement_apply_of_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanKernelElement hw z = ((1 - star w * z) ^ 2)⁻¹ :=
  DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

private lemma hasSum_bergmanKernelElement {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * (star w) ^ n) • DiskBergmanSpace.monomial 1 n)
      (bergmanKernelElement hw) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hsumm_real : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖w‖ ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hw1 : ‖‖w‖‖ < 1)
    have h2 : Summable fun n : ℕ ↦ ‖w‖ ^ n :=
      summable_geometric_of_lt_one (norm_nonneg w) hw1
    exact (h1.add h2).congr fun n ↦ by push_cast; ring
  have hsumm_norm : Summable fun n : ℕ ↦
      ‖(((n + 1 : ℕ) : ℂ) * (star w) ^ n) • DiskBergmanSpace.monomial 1 n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsumm_real
    have hmon_le : ‖DiskBergmanSpace.monomial 1 n‖ ≤ 1 :=
      DiskBergmanSpace.norm_le_of_forall_mem_ball_norm_le zero_le_one fun z hz ↦ by
        rw [DiskBergmanSpace.monomial_apply_of_mem 1 n hz, norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_star]
    exact (mul_le_mul_of_nonneg_left hmon_le (by positivity)).trans_eq (mul_one _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range N,
          (((n + 1 : ℕ) : ℂ) * (star w) ^ n) • DiskBergmanSpace.monomial 1 n) -
        bergmanKernelElement hw‖ ≤
      ((1 - ‖w‖) ^ 2)⁻¹ * (2 * (((N + 1 : ℕ) : ℝ) * ‖w‖ ^ N)) := by
    intro N
    refine DiskBergmanSpace.norm_le_of_forall_mem_ball_norm_le (by positivity) fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (star w * z)
      rw [norm_one, norm_mul, norm_star] at this
      nlinarith [norm_nonneg w, norm_nonneg z]
    have hne : 1 - star w * z ≠ 0 := norm_pos_iff.mp (hpos.trans_le h1)
    rw [DiskBergmanSpace.sub_apply, sum_smul_monomial_apply_one _ _ hz,
      bergmanKernelElement_apply_of_mem hw hz]
    have halg : (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * (star w) ^ n * z ^ n) -
        ((1 - star w * z) ^ 2)⁻¹ =
        ((1 - star w * z) ^ 2)⁻¹ *
          ((N : ℂ) * (star w * z) ^ (N + 1) - ((N + 1 : ℕ) : ℂ) * (star w * z) ^ N) := by
      have hsum_eq : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * (star w) ^ n * z ^ n =
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * (star w * z) ^ n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [mul_pow]; ring
      rw [hsum_eq]
      have hkey := one_sub_sq_mul_sum_succ_mul_pow (star w * z) N
      have hsq_ne : (1 - star w * z) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      apply mul_left_cancel₀ hsq_ne
      rw [mul_sub, mul_inv_cancel₀ hsq_ne, hkey, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
      ring
    rw [halg, norm_mul, norm_inv, norm_pow]
    refine mul_le_mul (inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le h1 2)) ?_
      (norm_nonneg _) (by positivity)
    have hwu_le : ‖star w * z‖ ≤ ‖w‖ := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left hz1.le (norm_nonneg w)).trans_eq (mul_one _)
    have hpow1 : ‖(star w * z) ^ (N + 1)‖ ≤ ‖w‖ ^ N := by
      rw [norm_pow, pow_succ]
      calc ‖star w * z‖ ^ N * ‖star w * z‖
          ≤ ‖w‖ ^ N * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwu_le N)
            (hwu_le.trans hw1.le) (norm_nonneg _) (by positivity)
        _ = ‖w‖ ^ N := mul_one _
    have hpow2 : ‖(star w * z) ^ N‖ ≤ ‖w‖ ^ N := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwu_le N
    calc ‖(N : ℂ) * (star w * z) ^ (N + 1) - ((N + 1 : ℕ) : ℂ) * (star w * z) ^ N‖
        ≤ ‖(N : ℂ) * (star w * z) ^ (N + 1)‖ + ‖((N + 1 : ℕ) : ℂ) * (star w * z) ^ N‖ :=
          norm_sub_le _ _
      _ = (N : ℝ) * ‖(star w * z) ^ (N + 1)‖ + ((N + 1 : ℕ) : ℝ) * ‖(star w * z) ^ N‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ((N + 1 : ℕ) : ℝ) * ‖w‖ ^ N + ((N + 1 : ℕ) : ℝ) * ‖w‖ ^ N := by
          have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
          exact add_le_add
            (mul_le_mul hNle hpow1 (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = 2 * (((N + 1 : ℕ) : ℝ) * ‖w‖ ^ N) := by ring
  have hzero : Tendsto (fun N : ℕ ↦ ((1 - ‖w‖) ^ 2)⁻¹ * (2 * (((N + 1 : ℕ) : ℝ) * ‖w‖ ^ N)))
      atTop (𝓝 0) := by
    simpa using (hsumm_real.tendsto_atTop_zero.const_mul 2).const_mul ((1 - ‖w‖) ^ 2)⁻¹
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-- `Complex.blochBergmanPairing` is injective: if `blochBergmanPairing f = 0`, then `f = 0`. -/
theorem blochBergmanPairing_injective : Function.Injective blochBergmanPairing := by
  intro f₁ f₂ h
  refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun n ↦ ?_
  have hn := congrArg (fun Λ : StrongDual ℂ (DiskBergmanSpace 1) ↦
    Λ (DiskBergmanSpace.monomial 1 n)) h
  rw [blochBergmanPairing_monomial, blochBergmanPairing_monomial] at hn
  have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact star_injective (div_left_inj₀ hne |>.mp hn)

private lemma exists_preimage_with_bound (Λ : StrongDual ℂ (DiskBergmanSpace 1)) :
    ∃ f : DiskBlochSpace, blochBergmanPairing f = Λ ∧ ‖f‖ ≤ 5 * ‖Λ‖ := by
  classical
  let Λraw : (ℂ → ℂ) → ℂ := fun g ↦
    if h : DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ Integrable g diskArea then
      Λ (DiskBergmanSpace.mkOfDifferentiableOn 1 g h.1 (by
        rw [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure]
        exact memLp_one_iff_integrable.mpr h.2))
    else 0
  have hΛraw_eq : ∀ {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
      (hi : Integrable g diskArea),
      Λraw g = Λ (DiskBergmanSpace.mkOfDifferentiableOn 1 g hd (by
        rw [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure]
        exact memLp_one_iff_integrable.mpr hi)) := by
    intro g hd hi
    dsimp only [Λraw]
    split_ifs with h
    · rfl
    · exact absurd ⟨hd, hi⟩ h
  have hadd : ∀ g₁ g₂, DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) → Integrable g₁ diskArea →
      DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1) → Integrable g₂ diskArea →
      Λraw (fun z ↦ g₁ z + g₂ z) = Λraw g₁ + Λraw g₂ := by
    intro g₁ g₂ hd1 hi1 hd2 hi2
    rw [hΛraw_eq (hd1.fun_add hd2) (hi1.add hi2), hΛraw_eq hd1 hi1, hΛraw_eq hd2 hi2, ← map_add]
    congr 1; ext z hz; simp [hz]
  have hsmul : ∀ (c : ℂ) g, DifferentiableOn ℂ g (ball (0 : ℂ) 1) → Integrable g diskArea →
      Λraw (fun z ↦ c * g z) = c * Λraw g := by
    intro c g hd hi
    rw [hΛraw_eq ((differentiableOn_const c).fun_mul hd) (hi.const_mul c), hΛraw_eq hd hi,
      ← smul_eq_mul, ← map_smul]
    congr 1; ext z hz; simp [hz]
  have hbdd : ∀ g, DifferentiableOn ℂ g (ball (0 : ℂ) 1) → Integrable g diskArea →
      ‖Λraw g‖ ≤ ‖Λ‖ * ∫ z, ‖g z‖ ∂diskArea := by
    intro g hd hi
    rw [hΛraw_eq hd hi]
    let G : DiskBergmanSpace 1 := DiskBergmanSpace.mkOfDifferentiableOn 1 g hd (by
      rw [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure]
      exact memLp_one_iff_integrable.mpr hi)
    refine (Λ.le_opNorm G).trans_eq ?_
    rw [G.norm_eq_integral_norm]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    simp [G, hz]
  obtain ⟨hdiff, hbloch, hwt, h0⟩ :=
    differentiableOn_and_satisfiesBlochBound_bergmanKernelEval (norm_nonneg Λ) hadd hsmul hbdd
  let f : DiskBlochSpace :=
    DiskBlochSpace.mkOfDifferentiableOn (bergmanKernelEval Λraw) hdiff hbloch
  have hf_norm : ‖f‖ ≤ 5 * ‖Λ‖ := by
    rw [f.norm_eq_norm_zero_add_seminorm]
    have hf0 : ‖f 0‖ ≤ ‖Λ‖ := by
      simpa [f, mem_ball_self one_pos] using h0
    have hfsem : f.seminorm ≤ 4 * ‖Λ‖ := (f.seminorm_le_iff).mpr fun w hw ↦ by
      simpa [f, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hw] using hwt w hw
    linarith
  have hf_hasSum : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℂ) * star (Λ (DiskBergmanSpace.monomial 1 n))) * w ^ n) (f w) := by
    intro w hw
    have hfw : f w = star (Λ (bergmanKernelElement hw)) := by
      rw [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hw, bergmanKernelEval_def]
      congr 1
      have hi_k : Integrable (fun z ↦ ((1 - star w * z) ^ 2)⁻¹) diskArea := by
        have hm := memLp_bergmanKernel hw
        rw [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure] at hm
        exact memLp_one_iff_integrable.mp hm
      rw [hΛraw_eq (differentiableOn_bergmanKernel hw) hi_k]
      rfl
    rw [hfw]
    have hΛsum := (hasSum_bergmanKernelElement hw).map Λ Λ.continuous
    have hstarsum := hΛsum.map (starRingEnd ℂ) continuous_conj
    exact hstarsum.congr_fun fun n ↦ by
      simp only [Function.comp_apply, map_smul, smul_eq_mul, map_mul, map_natCast, map_pow,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  have hf_eq : blochBergmanPairing f = Λ := by
    refine DiskBergmanSpace.eq_of_eq_on_monomial fun n ↦ ?_
    rw [blochBergmanPairing_monomial, taylorCoeffCLM_eq_of_hasSum f hf_hasSum n]
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [star_mul', star_star, Complex.star_def, map_natCast, Nat.cast_add, Nat.cast_one]
    field_simp [hne]
  exact ⟨f, hf_eq, hf_norm⟩

/-- `Complex.blochBergmanPairing` is surjective onto `StrongDual ℂ (DiskBergmanSpace 1)`. -/
theorem blochBergmanPairing_surjective : Function.Surjective blochBergmanPairing := fun Λ ↦
  let ⟨f, hf, _⟩ := exists_preimage_with_bound Λ
  ⟨f, hf⟩

/-- Explicit quantitative lower norm bound for `Complex.blochBergmanPairing`:
`‖f‖ ≤ 5 * ‖blochBergmanPairing f‖` for every `f : DiskBlochSpace`. -/
theorem norm_le_five_mul_norm_blochBergmanPairing (f : DiskBlochSpace) :
    ‖f‖ ≤ 5 * ‖blochBergmanPairing f‖ := by
  obtain ⟨f', hf', hbd⟩ := exists_preimage_with_bound (blochBergmanPairing f)
  have hfeq : f = f' := blochBergmanPairing_injective hf'.symm
  exact (congrArg norm hfeq).trans_le hbd

namespace DiskBlochSpace

/-- **Full Bloch–Bergman Duality Theorem**: the canonical continuous antilinear isomorphism
`DiskBlochSpace ≃SL[starRingEnd ℂ] StrongDual ℂ (DiskBergmanSpace 1)` identifying
$\mathscr{B}(\mathbb{D})$ with $(A^1(\mathbb{D}))^*$ via `Complex.blochBergmanPairing`. -/
def bergmanOneDualEquiv :
    DiskBlochSpace ≃SL[starRingEnd ℂ] StrongDual ℂ (DiskBergmanSpace 1) :=
  ContinuousLinearEquiv.ofBijective blochBergmanPairing
    (LinearMap.ker_eq_bot.mpr blochBergmanPairing_injective)
    (LinearMap.range_eq_top.mpr blochBergmanPairing_surjective)

/-- Definitional characterization of `DiskBlochSpace.bergmanOneDualEquiv`. -/
theorem bergmanOneDualEquiv_def :
    (bergmanOneDualEquiv : DiskBlochSpace →SL[starRingEnd ℂ] StrongDual ℂ (DiskBergmanSpace 1)) =
      blochBergmanPairing :=
  rfl

@[simp, grind =]
theorem bergmanOneDualEquiv_apply (f : DiskBlochSpace) :
    bergmanOneDualEquiv f = blochBergmanPairing f :=
  rfl

/-- Upper norm bound for `DiskBlochSpace.bergmanOneDualEquiv`:
`‖bergmanOneDualEquiv f‖ ≤ 7 * ‖f‖`. -/
theorem norm_bergmanOneDualEquiv_le (f : DiskBlochSpace) :
    ‖bergmanOneDualEquiv f‖ ≤ 7 * ‖f‖ :=
  norm_blochBergmanPairing_apply_le f

/-- Upper norm bound for the inverse `DiskBlochSpace.bergmanOneDualEquiv.symm`:
`‖bergmanOneDualEquiv.symm Λ‖ ≤ 5 * ‖Λ‖`. -/
theorem norm_bergmanOneDualEquiv_symm_le (Λ : StrongDual ℂ (DiskBergmanSpace 1)) :
    ‖bergmanOneDualEquiv.symm Λ‖ ≤ 5 * ‖Λ‖ := by
  have h := norm_le_five_mul_norm_blochBergmanPairing (bergmanOneDualEquiv.symm Λ)
  simpa [← bergmanOneDualEquiv_apply] using h

end DiskBlochSpace

end DualityIsomorphism

/-! ### Compatibility with Schwarz Conjugation and Concrete Witnesses -/

section ConjugationAndWitnesses

/-- Compatibility of `Complex.blochBergmanPairing` with Schwarz conjugation on
`DiskBlochSpace` and `DiskBergmanSpace 1`:
$\langle J f, J g \rangle = \overline{\langle f, g \rangle}$. -/
theorem blochBergmanPairing_conjInvolution (f : DiskBlochSpace) (g : DiskBergmanSpace 1) :
    blochBergmanPairing (DiskBlochSpace.conjInvolution f)
      (DiskBergmanSpace.conjInvolution 1 g) = star (blochBergmanPairing f g) := by
  let L₁ : DiskBergmanSpace 1 →L[ℂ] ℂ :=
    ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp
      ((blochBergmanPairing (DiskBlochSpace.conjInvolution f)).comp
        ((DiskBergmanSpace.conjInvolution 1).toContinuousLinearEquiv :
          DiskBergmanSpace 1 →L⋆[ℂ] DiskBergmanSpace 1))
  have hL : L₁ = blochBergmanPairing f := by
    refine DiskBergmanSpace.eq_of_eq_on_monomial fun n ↦ ?_
    change star (blochBergmanPairing (DiskBlochSpace.conjInvolution f)
      (DiskBergmanSpace.conjInvolution 1 (DiskBergmanSpace.monomial 1 n))) =
      blochBergmanPairing f (DiskBergmanSpace.monomial 1 n)
    rw [DiskBergmanSpace.conjInvolution_monomial, blochBergmanPairing_monomial,
      blochBergmanPairing_monomial, DiskBlochSpace.taylorCoeffCLM_conjInvolution,
      star_div₀, star_star, Complex.star_def, map_add, map_natCast, map_one]
  have hg := congrArg (fun Λ : DiskBergmanSpace 1 →L[ℂ] ℂ ↦ star (Λ g)) hL
  simpa [L₁] using hg

/-- Compatibility of `DiskBlochSpace.bergmanOneDualEquiv` with Schwarz conjugation. -/
theorem DiskBlochSpace.bergmanOneDualEquiv_conjInvolution (f : DiskBlochSpace)
    (g : DiskBergmanSpace 1) :
    DiskBlochSpace.bergmanOneDualEquiv (DiskBlochSpace.conjInvolution f)
      (DiskBergmanSpace.conjInvolution 1 g) =
      star (DiskBlochSpace.bergmanOneDualEquiv f g) :=
  blochBergmanPairing_conjInvolution f g

/-- Monomial-monomial orthogonality for `Complex.blochBergmanPairing`. -/
theorem blochBergmanPairing_monomial_monomial (m n : ℕ) :
    blochBergmanPairing (DiskBlochSpace.monomial m) (DiskBergmanSpace.monomial 1 n) =
      if n = m then ((n + 1 : ℂ))⁻¹ else 0 := by
  rw [blochBergmanPairing_monomial, DiskBlochSpace.taylorCoeffCLM_monomial]
  split_ifs <;> simp [one_div]

/-- Positive nontriviality witness: `blochBergmanPairing (monomial 0) (monomial 1 0) = 1`. -/
theorem blochBergmanPairing_monomial_zero_zero :
    blochBergmanPairing (DiskBlochSpace.monomial 0) (DiskBergmanSpace.monomial 1 0) = 1 := by
  simp

/-- Orthogonality witness: `blochBergmanPairing (monomial 0) (monomial 1 1) = 0`. -/
theorem blochBergmanPairing_monomial_zero_one :
    blochBergmanPairing (DiskBlochSpace.monomial 0) (DiskBergmanSpace.monomial 1 1) = 0 := by
  simp

/-- Concrete duality evaluation on the unbounded Bloch witness `DiskBlochSpace.negLogOneSub`:
$\langle -\log(1 - z), z \rangle = 1 / 2$. -/
theorem blochBergmanPairing_negLogOneSub_monomial_one :
    blochBergmanPairing DiskBlochSpace.negLogOneSub (DiskBergmanSpace.monomial 1 1) =
      (2 : ℂ)⁻¹ := by
  rw [blochBergmanPairing_monomial, DiskBlochSpace.taylorCoeffCLM_one]
  have hderiv : deriv DiskBlochSpace.negLogOneSub 0 = 1 := by
    have hev : (DiskBlochSpace.negLogOneSub : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ -Complex.log (1 - z) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
        isOpen_ball.mem_nhds (mem_ball_self one_pos),
        fun _ hz ↦ DiskBlochSpace.negLogOneSub_apply_of_mem hz⟩
    rw [hev.deriv_eq]
    have hslit : (1 : ℂ) - 0 ∈ slitPlane := Or.inl (by simp)
    simpa [Function.comp_def] using
      ((Complex.hasDerivAt_log hslit).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_sub 1)).fun_neg.deriv
  rw [hderiv]
  norm_num

/-- Explicit preimage of the `n`-th Taylor coefficient functional under
`DiskBlochSpace.bergmanOneDualEquiv`:
`bergmanOneDualEquiv.symm (taylorCoeffCLM 1 n) = (n + 1) • monomial n`. -/
theorem DiskBlochSpace.bergmanOneDualEquiv_symm_taylorCoeffCLM (n : ℕ) :
    DiskBlochSpace.bergmanOneDualEquiv.symm (DiskBergmanSpace.taylorCoeffCLM 1 n) =
      ((n + 1 : ℕ) : ℂ) • DiskBlochSpace.monomial n := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine DiskBergmanSpace.eq_of_eq_on_monomial fun k ↦ ?_
  rw [DiskBlochSpace.bergmanOneDualEquiv_apply, map_smulₛₗ, _root_.smul_apply,
    smul_eq_mul, blochBergmanPairing_monomial_monomial, DiskBergmanSpace.taylorCoeffCLM_monomial]
  have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  split_ifs with h1 h2 h2
  · subst h1; simp [hne]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Explicit preimage of point evaluation at `0` under `DiskBlochSpace.bergmanOneDualEquiv`:
`bergmanOneDualEquiv.symm (evalCLM 1 0 _) = monomial 0`. -/
theorem DiskBlochSpace.bergmanOneDualEquiv_symm_evalCLM_zero :
    DiskBlochSpace.bergmanOneDualEquiv.symm
        (DiskBergmanSpace.evalCLM 1 0 (mem_ball_self one_pos)) =
      DiskBlochSpace.monomial 0 := by
  have heq : DiskBergmanSpace.evalCLM 1 0 (mem_ball_self one_pos) =
      DiskBergmanSpace.taylorCoeffCLM 1 0 := by
    ext g
    simp [DiskBergmanSpace.evalCLM_apply, DiskBergmanSpace.taylorCoeffCLM_apply]
  rw [heq, DiskBlochSpace.bergmanOneDualEquiv_symm_taylorCoeffCLM]
  simp

/-- Reproducing-kernel identification under Bloch–Bergman duality: for every `w, z ∈ ball 0 1`,
`bergmanOneDualEquiv.symm (evalCLM 1 w hw) z = ((1 - star w * z) ^ 2)⁻¹`. -/
theorem DiskBlochSpace.bergmanOneDualEquiv_symm_evalCLM_apply_of_mem {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DiskBlochSpace.bergmanOneDualEquiv.symm (DiskBergmanSpace.evalCLM 1 w hw) z =
      ((1 - star w * z) ^ 2)⁻¹ := by
  set f : DiskBlochSpace :=
    DiskBlochSpace.bergmanOneDualEquiv.symm (DiskBergmanSpace.evalCLM 1 w hw)
  have hf_eq : blochBergmanPairing f = DiskBergmanSpace.evalCLM 1 w hw :=
    DiskBlochSpace.bergmanOneDualEquiv.apply_symm_apply (DiskBergmanSpace.evalCLM 1 w hw)
  have hcoeff : ∀ n : ℕ, DiskBlochSpace.taylorCoeffCLM n f = ((n + 1 : ℕ) : ℂ) * (star w) ^ n := by
    intro n
    have hn := congrArg (fun Λ : StrongDual ℂ (DiskBergmanSpace 1) ↦
      Λ (DiskBergmanSpace.monomial 1 n)) hf_eq
    rw [blochBergmanPairing_monomial, DiskBergmanSpace.evalCLM_apply,
      DiskBergmanSpace.monomial_apply_of_mem 1 n hw] at hn
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hstar : star (DiskBlochSpace.taylorCoeffCLM n f) = w ^ n * (n + 1 : ℂ) :=
      (div_eq_iff hne).mp hn
    have hback := congrArg star hstar
    rw [star_star, star_mul', star_pow, Complex.star_def, map_add, map_natCast, map_one] at hback
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hback
  have hs1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (star w) ^ n * z ^ n) (f z) :=
    (f.hasSum_taylorCoeffCLM_mul_pow hz).congr_fun fun n ↦ by rw [hcoeff n]
  have hs2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (star w) ^ n * z ^ n)
      (((1 - star w * z) ^ 2)⁻¹) := by
    have hev := (hasSum_bergmanKernelElement hw).map (DiskBergmanSpace.evalCLM 1 z hz)
      (DiskBergmanSpace.evalCLM 1 z hz).continuous
    rw [DiskBergmanSpace.evalCLM_apply, bergmanKernelElement_apply_of_mem hw hz] at hev
    exact hev.congr_fun fun n ↦ by
      simp [DiskBergmanSpace.evalCLM_apply, DiskBergmanSpace.monomial_apply_of_mem 1 n hz]
  exact hs1.unique hs2

end ConjugationAndWitnesses

end Complex

end
