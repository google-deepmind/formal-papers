module

public import PaperLib.Probability.Independence.BlockFactor
public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Integration

/-!
# Maximal Correlation and $\rho$-Mixing for Stochastic Processes

This module develops the Hirschfeld–Gebelein–Rényi maximal correlation ($\rho$-mixing) coefficient
between sub-$\sigma$-algebras and along $\mathbb{Z}$-indexed discrete-time stochastic processes:

- Maximal correlation `ProbabilityTheory.rhoMixing` between sub-$\sigma$-algebras, its
  least-upper-bound and correlation-ratio characterizations, symmetry, monotonicity, universal
  $[0, 1]$ bounds, independence equivalence, and the quantitative comparison
  $4\,\alpha(\mathcal{A}, \mathcal{B}; \mu) \le \rho(\mathcal{A}, \mathcal{B}; \mu)$.
- The $L^2$ covariance inequality
  $|\mathrm{Cov}_\mu(f, g)| \le \rho(\mathcal{A}, \mathcal{B}; \mu)\,\sqrt{\mathrm{Var}_\mu(f)}\,
  \sqrt{\mathrm{Var}_\mu(g)}$ and the bounded complex-observable decoupling bound
  $\|\mathbb{E}[U V] - \mathbb{E}[U]\mathbb{E}[V]\| \le 4\,\rho(\mathcal{A}, \mathcal{B}; \mu)$.
- Process lag-$k$ $\rho$-mixing coefficients `ProbabilityTheory.processRhoMixing` and the
  asymptotic mixing predicate `ProbabilityTheory.IsRhoMixing`, together with antitonicity in the
  lag, vanishing for mutually independent sequences, contraction under coordinatewise measurable
  transformations, and shift invariance under stationary integer trajectory laws.
- Concrete extremal and process-level witnesses on `Bool` and `ℤ → Bool`.

## Main declarations

- `ProbabilityTheory.rhoMixing`: maximal correlation coefficient
  $\rho(\mathcal{A}, \mathcal{B}; \mu)$.
- `ProbabilityTheory.rhoMixing_eq_sSup_cov_div_sqrt_var`: correlation-ratio characterization on
  probability spaces.
- `ProbabilityTheory.rhoMixing_nonneg`, `ProbabilityTheory.rhoMixing_le_one`,
  `ProbabilityTheory.rhoMixing_comm`, `ProbabilityTheory.rhoMixing_mono`,
  `ProbabilityTheory.rhoMixing_eq_zero_iff_indep`,
  `ProbabilityTheory.four_mul_alphaMixing_le_rhoMixing`: order, bounds, independence, and
  $\alpha$-mixing comparison.
- `ProbabilityTheory.abs_cov_le_rhoMixing_mul_sqrt_var`,
  `ProbabilityTheory.norm_integral_mul_sub_mul_le_four_mul_rhoMixing`,
  `ProbabilityTheory.norm_integral_cexp_mul_sub_le_four_mul_rhoMixing`: $L^2$ covariance and
  bounded observable / characteristic-function decoupling inequalities.
- `ProbabilityTheory.processRhoMixing`, `ProbabilityTheory.IsRhoMixing`,
  `ProbabilityTheory.processRhoMixing_anti`, `ProbabilityTheory.processRhoMixing_comp_le`,
  `ProbabilityTheory.processRhoMixing_eq_of_isStationaryIntLaw`: process $\rho$-mixing
  coefficients and structural properties.
- `ProbabilityTheory.rhoMixing_top_bool`,
  `ProbabilityTheory.exists_nontrivial_processRhoMixing_witness`: nontrivial sharpness and
  process-level witnesses.

## References

* Muneya Matsui, *Can we further improve the central limit theorem for stationary $ρ$-mixing
  sequences $?$*, arXiv:2609.04638 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Maximal correlation between sub-$\sigma$-algebras -/

section SigmaAlgebraRhoMixing

/-- Hirschfeld–Gebelein–Rényi maximal correlation ($\rho$-mixing) coefficient between two
measurable space structures `mA` and `mB` on `Ω` with respect to a measure `μ`:
$$\rho(\mathcal{A}, \mathcal{B}; \mu) = \sup\Bigl\{\,\Bigl|\int_\Omega f g \, d\mu\Bigr| :
f \in L^2(\mathcal{A}, \mu),\; g \in L^2(\mathcal{B}, \mu),\;
\int f \, d\mu = \int g \, d\mu = 0,\; \int f^2 \, d\mu \le 1,\;
\int g^2 \, d\mu \le 1\,\Bigr\}.$$ -/
noncomputable def rhoMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ f g : Ω → ℝ,
    Measurable[mA] f ∧ Measurable[mB] g ∧
    MemLp f 2 μ ∧ MemLp g 2 μ ∧
    (∫ ω, f ω ∂μ = 0) ∧ (∫ ω, g ω ∂μ = 0) ∧
    (∫ ω, f ω ^ 2 ∂μ ≤ 1) ∧ (∫ ω, g ω ^ 2 ∂μ ≤ 1) ∧
    r = |∫ ω, f ω * g ω ∂μ|}

/-- Definitional equality for `ProbabilityTheory.rhoMixing`. -/
lemma rhoMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    rhoMixing mA mB μ =
      sSup {r : ℝ | ∃ f g : Ω → ℝ,
        Measurable[mA] f ∧ Measurable[mB] g ∧
        MemLp f 2 μ ∧ MemLp g 2 μ ∧
        (∫ ω, f ω ∂μ = 0) ∧ (∫ ω, g ω ∂μ = 0) ∧
        (∫ ω, f ω ^ 2 ∂μ ≤ 1) ∧ (∫ ω, g ω ^ 2 ∂μ ≤ 1) ∧
        r = |∫ ω, f ω * g ω ∂μ|} :=
  rfl

end SigmaAlgebraRhoMixing

section SigmaAlgebraRhoMixingBasic

variable {Ω : Type*} {mA mB mA₁ mA₂ mB₁ mB₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The defining set of `rhoMixing mA mB μ` is nonempty, witnessed by `f = 0` and `g = 0`. -/
lemma nonempty_rhoMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    {r : ℝ | ∃ f g : Ω → ℝ,
      Measurable[mA] f ∧ Measurable[mB] g ∧
      MemLp f 2 μ ∧ MemLp g 2 μ ∧
      (∫ ω, f ω ∂μ = 0) ∧ (∫ ω, g ω ∂μ = 0) ∧
      (∫ ω, f ω ^ 2 ∂μ ≤ 1) ∧ (∫ ω, g ω ^ 2 ∂μ ≤ 1) ∧
      r = |∫ ω, f ω * g ω ∂μ|}.Nonempty :=
  ⟨0, 0, 0, @measurable_const ℝ Ω _ mA 0, @measurable_const ℝ Ω _ mB 0,
    MemLp.zero, MemLp.zero, by simp, by simp, by simp, by simp, by simp⟩

private lemma abs_integral_mul_le_half_add_sq {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ ((∫ ω, f ω ^ 2 ∂μ) + (∫ ω, g ω ^ 2 ∂μ)) / 2 := by
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
  have hsq : Integrable (fun ω ↦ (f ω ^ 2 + g ω ^ 2) / 2) μ :=
    (hf.integrable_sq.add hg.integrable_sq).div_const 2
  have hpt : ∀ ω : Ω, ‖f ω * g ω‖ ≤ (f ω ^ 2 + g ω ^ 2) / 2 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ (|f ω| - |g ω|) ^ 2 := sq_nonneg _
    have hsq_eq : |f ω| ^ 2 = f ω ^ 2 ∧ |g ω| ^ 2 = g ω ^ 2 := ⟨sq_abs _, sq_abs _⟩
    linarith
  calc
    |∫ ω, f ω * g ω ∂μ| = ‖∫ ω, f ω * g ω ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖f ω * g ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (f ω ^ 2 + g ω ^ 2) / 2 ∂μ := integral_mono hfg.norm hsq hpt
    _ = ((∫ ω, f ω ^ 2 ∂μ) + (∫ ω, g ω ^ 2 ∂μ)) / 2 := by
      rw [integral_div, integral_add hf.integrable_sq hg.integrable_sq]

/-- The defining set of `rhoMixing mA mB μ` is bounded above by `1`. -/
lemma bddAbove_rhoMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    BddAbove {r : ℝ | ∃ f g : Ω → ℝ,
      Measurable[mA] f ∧ Measurable[mB] g ∧
      MemLp f 2 μ ∧ MemLp g 2 μ ∧
      (∫ ω, f ω ∂μ = 0) ∧ (∫ ω, g ω ∂μ = 0) ∧
      (∫ ω, f ω ^ 2 ∂μ ≤ 1) ∧ (∫ ω, g ω ^ 2 ∂μ ≤ 1) ∧
      r = |∫ ω, f ω * g ω ∂μ|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, g, _, _, hf, hg, _, _, hf2, hg2, rfl⟩
  linarith [abs_integral_mul_le_half_add_sq hf hg]

/-- Any pair of centered unit-ball $L^2$ functions measurable with respect to `mA` and `mB`
provides a lower bound on `rhoMixing mA mB μ`. -/
lemma le_rhoMixing {f g : Ω → ℝ}
    (hf_meas : Measurable[mA] f) (hg_meas : Measurable[mB] g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∫ ω, f ω ∂μ = 0) (hg0 : ∫ ω, g ω ∂μ = 0)
    (hf2 : ∫ ω, f ω ^ 2 ∂μ ≤ 1) (hg2 : ∫ ω, g ω ^ 2 ∂μ ≤ 1) :
    |∫ ω, f ω * g ω ∂μ| ≤ rhoMixing mA mB μ :=
  le_csSup (bddAbove_rhoMixing_set mA mB μ)
    ⟨f, g, hf_meas, hg_meas, hf, hg, hf0, hg0, hf2, hg2, rfl⟩

/-- Least-upper-bound characterization of `rhoMixing mA mB μ ≤ c`. -/
lemma rhoMixing_le_iff {c : ℝ} :
    rhoMixing mA mB μ ≤ c ↔
      ∀ f g : Ω → ℝ,
        Measurable[mA] f → Measurable[mB] g →
        MemLp f 2 μ → MemLp g 2 μ →
        (∫ ω, f ω ∂μ = 0) → (∫ ω, g ω ∂μ = 0) →
        (∫ ω, f ω ^ 2 ∂μ ≤ 1) → (∫ ω, g ω ^ 2 ∂μ ≤ 1) →
        |∫ ω, f ω * g ω ∂μ| ≤ c := by
  rw [rhoMixing_def, csSup_le_iff (bddAbove_rhoMixing_set mA mB μ) (nonempty_rhoMixing_set mA mB μ)]
  exact ⟨fun h f g hfm hgm hf hg hf0 hg0 hf2 hg2 ↦
      h _ ⟨f, g, hfm, hgm, hf, hg, hf0, hg0, hf2, hg2, rfl⟩,
    fun h _ ⟨f, g, hfm, hgm, hf, hg, hf0, hg0, hf2, hg2, hr⟩ ↦
      hr ▸ h f g hfm hgm hf hg hf0 hg0 hf2 hg2⟩

/-- The maximal correlation coefficient `rhoMixing mA mB 0` with respect to the zero measure
vanishes. -/
@[simp, grind =]
lemma rhoMixing_zero_measure (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    rhoMixing mA mB (0 : Measure Ω) = 0 := by
  refine le_antisymm (rhoMixing_le_iff.mpr fun _ _ _ _ _ _ _ _ _ _ ↦ by simp) ?_
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Nonnegativity of `rhoMixing mA mB μ`. -/
theorem rhoMixing_nonneg (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ rhoMixing mA mB μ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Universal upper bound `rhoMixing mA mB μ ≤ 1`. -/
theorem rhoMixing_le_one (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    rhoMixing mA mB μ ≤ 1 :=
  rhoMixing_le_iff.mpr fun _ _ _ _ hf hg _ _ hf2 hg2 ↦ by
    linarith [abs_integral_mul_le_half_add_sq hf hg]

/-- Symmetry of `rhoMixing` in its two $\sigma$-algebra arguments. -/
theorem rhoMixing_comm (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    rhoMixing mA mB μ = rhoMixing mB mA μ := by
  rw [rhoMixing_def, rhoMixing_def]
  congr 1; ext r
  constructor <;> rintro ⟨f, g, hfm, hgm, hf, hg, hf0, hg0, hf2, hg2, rfl⟩ <;>
    exact ⟨g, f, hgm, hfm, hg, hf, hg0, hf0, hg2, hf2, by simp_rw [mul_comm]⟩

/-- Monotonicity of `rhoMixing` with respect to coarsening/refining sub-$\sigma$-algebras. -/
theorem rhoMixing_mono (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    rhoMixing mA₁ mB₁ μ ≤ rhoMixing mA₂ mB₂ μ :=
  rhoMixing_le_iff.mpr fun _ _ hfm hgm hf hg hf0 hg0 hf2 hg2 ↦
    le_rhoMixing (hfm.mono hA le_rfl) (hgm.mono hB le_rfl) hf hg hf0 hg0 hf2 hg2

/-! ### $L^2$ covariance and bounded observable inequalities -/

/-- Centered $L^2$ product bound: for centered `f ∈ L^2(mA)` and `g ∈ L^2(mB)`,
`|\int f g \, d\mu| \le \rho(\mathcal{A}, \mathcal{B}; \mu) \sqrt{\int f^2 \, d\mu}
\sqrt{\int g^2 \, d\mu}`. -/
theorem abs_integral_mul_le_rhoMixing {f g : Ω → ℝ}
    (hf_meas : Measurable[mA] f) (hg_meas : Measurable[mB] g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∫ ω, f ω ∂μ = 0) (hg0 : ∫ ω, g ω ∂μ = 0) :
    |∫ ω, f ω * g ω ∂μ| ≤
      rhoMixing mA mB μ * √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hf_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hf_nn with hf_zero | hf_pos
  · have hfae : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hf.integrable_sq).mp hf_zero.symm
    have hprod : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := hfae.mono fun ω hω ↦ by
      simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hprod, Pi.zero_def, integral_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (rhoMixing_nonneg mA mB μ) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hg_nn with hg_zero | hg_pos
  · have hgae : (fun ω ↦ g ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hg.integrable_sq).mp hg_zero.symm
    have hprod : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := hgae.mono fun ω hω ↦ by
      simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hprod, Pi.zero_def, integral_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (rhoMixing_nonneg mA mB μ) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  set af : ℝ := √(∫ ω, f ω ^ 2 ∂μ)
  set ag : ℝ := √(∫ ω, g ω ^ 2 ∂μ)
  have haf_pos : 0 < af := Real.sqrt_pos.mpr hf_pos
  have hag_pos : 0 < ag := Real.sqrt_pos.mpr hg_pos
  let f' : Ω → ℝ := fun ω ↦ af⁻¹ * f ω
  let g' : Ω → ℝ := fun ω ↦ ag⁻¹ * g ω
  have hf'_meas : Measurable[mA] f' := (@measurable_const ℝ Ω _ mA af⁻¹).mul hf_meas
  have hg'_meas : Measurable[mB] g' := (@measurable_const ℝ Ω _ mB ag⁻¹).mul hg_meas
  have hf' : MemLp f' 2 μ := hf.const_mul af⁻¹
  have hg' : MemLp g' 2 μ := hg.const_mul ag⁻¹
  have hf'0 : ∫ ω, f' ω ∂μ = 0 := by
    rw [integral_const_mul, hf0, mul_zero]
  have hg'0 : ∫ ω, g' ω ∂μ = 0 := by
    rw [integral_const_mul, hg0, mul_zero]
  have hf'2 : ∫ ω, f' ω ^ 2 ∂μ ≤ 1 := by
    have hsq_eq : (fun ω ↦ f' ω ^ 2) = fun ω ↦ (af ^ 2)⁻¹ * f ω ^ 2 := by
      ext ω; dsimp only [f']; ring
    rw [hsq_eq, integral_const_mul, Real.sq_sqrt hf_nn, inv_mul_cancel₀ hf_pos.ne']
  have hg'2 : ∫ ω, g' ω ^ 2 ∂μ ≤ 1 := by
    have hsq_eq : (fun ω ↦ g' ω ^ 2) = fun ω ↦ (ag ^ 2)⁻¹ * g ω ^ 2 := by
      ext ω; dsimp only [g']; ring
    rw [hsq_eq, integral_const_mul, Real.sq_sqrt hg_nn, inv_mul_cancel₀ hg_pos.ne']
  have hle := le_rhoMixing hf'_meas hg'_meas hf' hg' hf'0 hg'0 hf'2 hg'2
  have hprod_eq : (fun ω ↦ f' ω * g' ω) = fun ω ↦ (af * ag)⁻¹ * (f ω * g ω) := by
    ext ω; dsimp only [f', g']; ring
  rw [hprod_eq, integral_const_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos haf_pos hag_pos))] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (mul_pos haf_pos hag_pos).le
  rw [← mul_assoc, mul_inv_cancel₀ (mul_pos haf_pos hag_pos).ne', one_mul] at hmul
  linarith [show rhoMixing mA mB μ * (af * ag) = rhoMixing mA mB μ * af * ag by ring]

/-- $L^2$ covariance inequality: on a probability space, for all `f ∈ L^2(mA)` and `g ∈ L^2(mB)`,
`|\mathrm{Cov}_\mu(f, g)| \le \rho(\mathcal{A}, \mathcal{B}; \mu) \sqrt{\mathrm{Var}_\mu(f)}
\sqrt{\mathrm{Var}_\mu(g)}`. -/
theorem abs_cov_le_rhoMixing_mul_sqrt_var [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf_meas : Measurable[mA] f) (hg_meas : Measurable[mB] g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |cov[f, g; μ]| ≤ rhoMixing mA mB μ * √Var[f; μ] * √Var[g; μ] := by
  let fc : Ω → ℝ := fun ω ↦ f ω - μ[f]
  let gc : Ω → ℝ := fun ω ↦ g ω - μ[g]
  have hfc_meas : Measurable[mA] fc := hf_meas.sub (@measurable_const ℝ Ω _ mA μ[f])
  have hgc_meas : Measurable[mB] gc := hg_meas.sub (@measurable_const ℝ Ω _ mB μ[g])
  have hfc : MemLp fc 2 μ := hf.sub (memLp_const _)
  have hgc : MemLp gc 2 μ := hg.sub (memLp_const _)
  have hfc0 : ∫ ω, fc ω ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hgc0 : ∫ ω, gc ω ∂μ = 0 := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hvar_f : Var[f; μ] = ∫ ω, fc ω ^ 2 ∂μ := variance_eq_integral hf.aemeasurable
  have hvar_g : Var[g; μ] = ∫ ω, gc ω ^ 2 ∂μ := variance_eq_integral hg.aemeasurable
  rw [hvar_f, hvar_g]
  exact abs_integral_mul_le_rhoMixing hfc_meas hgc_meas hfc hgc hfc0 hgc0

/-- Correlation-ratio characterization of `rhoMixing mA mB μ` on a probability space. -/
theorem rhoMixing_eq_sSup_cov_div_sqrt_var
    (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    rhoMixing mA mB μ =
      sSup {r : ℝ | ∃ f g : Ω → ℝ,
        Measurable[mA] f ∧ Measurable[mB] g ∧
        MemLp f 2 μ ∧ MemLp g 2 μ ∧
        0 < Var[f; μ] ∧ 0 < Var[g; μ] ∧
        r = |cov[f, g; μ]| / (√Var[f; μ] * √Var[g; μ])} := by
  set S₂ := {r : ℝ | ∃ f g : Ω → ℝ,
    Measurable[mA] f ∧ Measurable[mB] g ∧
    MemLp f 2 μ ∧ MemLp g 2 μ ∧
    0 < Var[f; μ] ∧ 0 < Var[g; μ] ∧
    r = |cov[f, g; μ]| / (√Var[f; μ] * √Var[g; μ])}
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨rhoMixing mA mB μ, ?_⟩
    rintro r ⟨f, g, hfm, hgm, hf, hg, hvf, hvg, rfl⟩
    rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hvf) (Real.sqrt_pos.mpr hvg))]
    linarith [abs_cov_le_rhoMixing_mul_sqrt_var hfm hgm hf hg]
  have hS₂_nn : 0 ≤ sSup S₂ := by
    rcases S₂.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]
    · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hvf, hvg, hr⟩ ↦
        hr ▸ div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine le_antisymm ?_ ?_
  · rw [rhoMixing_le_iff]
    intro f g hfm hgm hf hg hf0 hg0 hf2 hg2
    have hcov : cov[f, g; μ] = ∫ ω, f ω * g ω ∂μ := by
      rw [covariance_eq_sub hf hg, hf0, hg0, mul_zero, sub_zero]; rfl
    have hvf : Var[f; μ] = ∫ ω, f ω ^ 2 ∂μ := by
      rw [variance_eq_integral hf.aemeasurable]; simp [hf0]
    have hvg : Var[g; μ] = ∫ ω, g ω ^ 2 ∂μ := by
      rw [variance_eq_integral hg.aemeasurable]; simp [hg0]
    rcases eq_or_lt_of_le (variance_nonneg f μ) with hvf0 | hvf_pos
    · have hfae : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          hf.integrable_sq).mp (hvf ▸ hvf0.symm)
      have hprod : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := hfae.mono fun ω hω ↦ by
        simp [sq_eq_zero_iff.mp hω]
      rw [integral_congr_ae hprod]
      simpa using hS₂_nn
    rcases eq_or_lt_of_le (variance_nonneg g μ) with hvg0 | hvg_pos
    · have hgae : (fun ω ↦ g ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          hg.integrable_sq).mp (hvg ▸ hvg0.symm)
      have hprod : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := hgae.mono fun ω hω ↦ by
        simp [sq_eq_zero_iff.mp hω]
      rw [integral_congr_ae hprod]
      simpa using hS₂_nn
    have hmem : |cov[f, g; μ]| / (√Var[f; μ] * √Var[g; μ]) ∈ S₂ :=
      ⟨f, g, hfm, hgm, hf, hg, hvf_pos, hvg_pos, rfl⟩
    have hden_pos : 0 < √Var[f; μ] * √Var[g; μ] :=
      mul_pos (Real.sqrt_pos.mpr hvf_pos) (Real.sqrt_pos.mpr hvg_pos)
    have hden_le : √Var[f; μ] * √Var[g; μ] ≤ 1 := by
      have h1 : √Var[f; μ] ≤ 1 := by
        rw [hvf]; exact (Real.sqrt_le_sqrt hf2).trans_eq Real.sqrt_one
      have h2 : √Var[g; μ] ≤ 1 := by
        rw [hvg]; exact (Real.sqrt_le_sqrt hg2).trans_eq Real.sqrt_one
      nlinarith [Real.sqrt_nonneg Var[f; μ], Real.sqrt_nonneg Var[g; μ]]
    calc
      |∫ ω, f ω * g ω ∂μ| = |cov[f, g; μ]| := by rw [hcov]
      _ ≤ |cov[f, g; μ]| / (√Var[f; μ] * √Var[g; μ]) :=
        le_div_self (abs_nonneg _) hden_pos hden_le
      _ ≤ sSup S₂ := le_csSup hS₂_bdd hmem
  · rcases S₂.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]; exact rhoMixing_nonneg mA mB μ
    · refine csSup_le hne ?_
      rintro r ⟨f, g, hfm, hgm, hf, hg, hvf, hvg, rfl⟩
      rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hvf) (Real.sqrt_pos.mpr hvg))]
      linarith [abs_cov_le_rhoMixing_mul_sqrt_var hfm hgm hf hg]

private lemma memLp_two_of_measurable_abs_le_one [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) {f : Ω → ℝ} (hf_meas : Measurable[mA] f) (hb : ∀ ω, |f ω| ≤ 1) :
    MemLp f 2 μ := by
  have hf_int : Integrable (fun ω ↦ f ω ^ 2) μ := by
    refine Integrable.of_bound ((hf_meas.mono hmA le_rfl).pow_const 2).aestronglyMeasurable 1 ?_
    refine .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hb ω, abs_nonneg (f ω)]
  exact (memLp_two_iff_integrable_sq (hf_meas.mono hmA le_rfl).aestronglyMeasurable).mpr hf_int

/-- Bounded real covariance bound: if `|f| ≤ 1` and `|g| ≤ 1`, then
`|\mathrm{Cov}_\mu(f, g)| \le \rho(\mathcal{A}, \mathcal{B}; \mu)`. -/
theorem abs_cov_le_rhoMixing_of_abs_le_one [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {f g : Ω → ℝ}
    (hf_meas : Measurable[mA] f) (hg_meas : Measurable[mB] g)
    (hbf : ∀ ω, |f ω| ≤ 1) (hbg : ∀ ω, |g ω| ≤ 1) :
    |cov[f, g; μ]| ≤ rhoMixing mA mB μ := by
  have hf : MemLp f 2 μ := memLp_two_of_measurable_abs_le_one hmA hf_meas hbf
  have hg : MemLp g 2 μ := memLp_two_of_measurable_abs_le_one hmB hg_meas hbg
  have hvf : √Var[f; μ] ≤ 1 := by
    refine (Real.sqrt_le_sqrt
      ((variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_)).trans_eq Real.sqrt_one
    calc
      ∫ ω, f ω ^ 2 ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono hf.integrable_sq (integrable_const 1) fun ω ↦ by
          rw [← sq_abs]; nlinarith [hbf ω, abs_nonneg (f ω)]
      _ = 1 := by simp
  have hvg : √Var[g; μ] ≤ 1 := by
    refine (Real.sqrt_le_sqrt
      ((variance_le_expectation_sq hg.aestronglyMeasurable).trans ?_)).trans_eq Real.sqrt_one
    calc
      ∫ ω, g ω ^ 2 ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono hg.integrable_sq (integrable_const 1) fun ω ↦ by
          rw [← sq_abs]; nlinarith [hbg ω, abs_nonneg (g ω)]
      _ = 1 := by simp
  have hcov := abs_cov_le_rhoMixing_mul_sqrt_var hf_meas hg_meas hf hg
  have hrho_nn := rhoMixing_nonneg mA mB μ
  calc
    |cov[f, g; μ]| ≤ rhoMixing mA mB μ * √Var[f; μ] * √Var[g; μ] := hcov
    _ ≤ rhoMixing mA mB μ * 1 * 1 := by
      gcongr
    _ = rhoMixing mA mB μ := by ring

/-- Bounded complex observable decoupling inequality: if `U` is `mA`-measurable and `V` is
`mB`-measurable with `‖U ω‖ ≤ 1` and `‖V ω‖ ≤ 1` everywhere, then
`‖\int U V d\mu - (\int U d\mu)(\int V d\mu)‖ \le 4\,\rho(\mathcal{A}, \mathcal{B}; \mu)`. -/
theorem norm_integral_mul_sub_mul_le_four_mul_rhoMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {U V : Ω → ℂ}
    (hU : Measurable[mA] U) (hV : Measurable[mB] V)
    (hbU : ∀ ω, ‖U ω‖ ≤ 1) (hbV : ∀ ω, ‖V ω‖ ≤ 1) :
    ‖(∫ ω, U ω * V ω ∂μ) - (∫ ω, U ω ∂μ) * (∫ ω, V ω ∂μ)‖ ≤ 4 * rhoMixing mA mB μ := by
  let u₁ : Ω → ℝ := fun ω ↦ (U ω).re
  let u₂ : Ω → ℝ := fun ω ↦ (U ω).im
  let v₁ : Ω → ℝ := fun ω ↦ (V ω).re
  let v₂ : Ω → ℝ := fun ω ↦ (V ω).im
  have hu₁_m : Measurable[mA] u₁ := Complex.continuous_re.measurable.comp hU
  have hu₂_m : Measurable[mA] u₂ := Complex.continuous_im.measurable.comp hU
  have hv₁_m : Measurable[mB] v₁ := Complex.continuous_re.measurable.comp hV
  have hv₂_m : Measurable[mB] v₂ := Complex.continuous_im.measurable.comp hV
  have hu₁_b : ∀ ω, |u₁ ω| ≤ 1 := fun ω ↦ (Complex.abs_re_le_norm (U ω)).trans (hbU ω)
  have hu₂_b : ∀ ω, |u₂ ω| ≤ 1 := fun ω ↦ (Complex.abs_im_le_norm (U ω)).trans (hbU ω)
  have hv₁_b : ∀ ω, |v₁ ω| ≤ 1 := fun ω ↦ (Complex.abs_re_le_norm (V ω)).trans (hbV ω)
  have hv₂_b : ∀ ω, |v₂ ω| ≤ 1 := fun ω ↦ (Complex.abs_im_le_norm (V ω)).trans (hbV ω)
  have hu₁_l2 : MemLp u₁ 2 μ := memLp_two_of_measurable_abs_le_one hmA hu₁_m hu₁_b
  have hu₂_l2 : MemLp u₂ 2 μ := memLp_two_of_measurable_abs_le_one hmA hu₂_m hu₂_b
  have hv₁_l2 : MemLp v₁ 2 μ := memLp_two_of_measurable_abs_le_one hmB hv₁_m hv₁_b
  have hv₂_l2 : MemLp v₂ 2 μ := memLp_two_of_measurable_abs_le_one hmB hv₂_m hv₂_b
  have hu₁_i : Integrable u₁ μ := hu₁_l2.integrable one_le_two
  have hu₂_i : Integrable u₂ μ := hu₂_l2.integrable one_le_two
  have hv₁_i : Integrable v₁ μ := hv₁_l2.integrable one_le_two
  have hv₂_i : Integrable v₂ μ := hv₂_l2.integrable one_le_two
  have h11_i : Integrable (fun ω ↦ u₁ ω * v₁ ω) μ := hu₁_l2.integrable_mul hv₁_l2
  have h22_i : Integrable (fun ω ↦ u₂ ω * v₂ ω) μ := hu₂_l2.integrable_mul hv₂_l2
  have h21_i : Integrable (fun ω ↦ u₂ ω * v₁ ω) μ := hu₂_l2.integrable_mul hv₁_l2
  have h12_i : Integrable (fun ω ↦ u₁ ω * v₂ ω) μ := hu₁_l2.integrable_mul hv₂_l2
  have hEU : ∫ ω, U ω ∂μ =
      ((∫ ω, u₁ ω ∂μ : ℝ) : ℂ) + ((∫ ω, u₂ ω ∂μ : ℝ) : ℂ) * Complex.I := by
    have hpt : U = fun ω ↦ Complex.ofRealCLM (u₁ ω) + Complex.ofRealCLM (u₂ ω) * Complex.I := by
      ext ω; exact (Complex.re_add_im (U ω)).symm
    conv_lhs => rw [hpt]
    rw [integral_add (Complex.ofRealCLM.integrable_comp hu₁_i)
        ((Complex.ofRealCLM.integrable_comp hu₂_i).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hu₁_i,
      Complex.ofRealCLM.integral_comp_comm hu₂_i]; rfl
  have hEV : ∫ ω, V ω ∂μ =
      ((∫ ω, v₁ ω ∂μ : ℝ) : ℂ) + ((∫ ω, v₂ ω ∂μ : ℝ) : ℂ) * Complex.I := by
    have hpt : V = fun ω ↦ Complex.ofRealCLM (v₁ ω) + Complex.ofRealCLM (v₂ ω) * Complex.I := by
      ext ω; exact (Complex.re_add_im (V ω)).symm
    conv_lhs => rw [hpt]
    rw [integral_add (Complex.ofRealCLM.integrable_comp hv₁_i)
        ((Complex.ofRealCLM.integrable_comp hv₂_i).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hv₁_i,
      Complex.ofRealCLM.integral_comp_comm hv₂_i]; rfl
  have hEUV : ∫ ω, U ω * V ω ∂μ =
      (((∫ ω, u₁ ω * v₁ ω ∂μ) - ∫ ω, u₂ ω * v₂ ω ∂μ : ℝ) : ℂ) +
        (((∫ ω, u₂ ω * v₁ ω ∂μ) + ∫ ω, u₁ ω * v₂ ω ∂μ : ℝ) : ℂ) * Complex.I := by
    have hsub_i : Integrable (fun ω ↦ u₁ ω * v₁ ω - u₂ ω * v₂ ω) μ := h11_i.sub h22_i
    have hadd_i : Integrable (fun ω ↦ u₂ ω * v₁ ω + u₁ ω * v₂ ω) μ := h21_i.add h12_i
    have hpt : (fun ω ↦ U ω * V ω) =
        fun ω ↦ Complex.ofRealCLM (u₁ ω * v₁ ω - u₂ ω * v₂ ω) +
          Complex.ofRealCLM (u₂ ω * v₁ ω + u₁ ω * v₂ ω) * Complex.I := by
      ext ω
      apply Complex.ext
      · simp [u₁, u₂, v₁, v₂]
      · simp [u₁, u₂, v₁, v₂]; ring
    rw [hpt, integral_add (Complex.ofRealCLM.integrable_comp hsub_i)
        ((Complex.ofRealCLM.integrable_comp hadd_i).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hsub_i,
      Complex.ofRealCLM.integral_comp_comm hadd_i]
    have hsub : ∫ ω, (u₁ ω * v₁ ω - u₂ ω * v₂ ω) ∂μ =
        (∫ ω, u₁ ω * v₁ ω ∂μ) - ∫ ω, u₂ ω * v₂ ω ∂μ := integral_sub h11_i h22_i
    have hadd : ∫ ω, (u₂ ω * v₁ ω + u₁ ω * v₂ ω) ∂μ =
        (∫ ω, u₂ ω * v₁ ω ∂μ) + ∫ ω, u₁ ω * v₂ ω ∂μ := integral_add h21_i h12_i
    rw [hsub, hadd]; rfl
  have hdiff : (∫ ω, U ω * V ω ∂μ) - (∫ ω, U ω ∂μ) * (∫ ω, V ω ∂μ) =
      ((cov[u₁, v₁; μ] - cov[u₂, v₂; μ] : ℝ) : ℂ) +
        ((cov[u₂, v₁; μ] + cov[u₁, v₂; μ] : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [hEUV, hEU, hEV, covariance_eq_sub hu₁_l2 hv₁_l2, covariance_eq_sub hu₂_l2 hv₂_l2,
        covariance_eq_sub hu₂_l2 hv₁_l2, covariance_eq_sub hu₁_l2 hv₂_l2] <;>
      ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sub cov[u₁, v₁; μ] cov[u₂, v₂; μ], abs_add_le cov[u₂, v₁; μ] cov[u₁, v₂; μ],
    abs_cov_le_rhoMixing_of_abs_le_one (μ := μ) hmA hmB hu₁_m hv₁_m hu₁_b hv₁_b,
    abs_cov_le_rhoMixing_of_abs_le_one (μ := μ) hmA hmB hu₂_m hv₂_m hu₂_b hv₂_b,
    abs_cov_le_rhoMixing_of_abs_le_one (μ := μ) hmA hmB hu₂_m hv₁_m hu₂_b hv₁_b,
    abs_cov_le_rhoMixing_of_abs_le_one (μ := μ) hmA hmB hu₁_m hv₂_m hu₁_b hv₂_b]

/-- Complex-exponential decoupling inequality for `mA`-measurable `U : Ω → ℝ` and
`mB`-measurable `V : Ω → ℝ`. -/
theorem norm_integral_cexp_mul_sub_le_four_mul_rhoMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {U V : Ω → ℝ}
    (hU : Measurable[mA] U) (hV : Measurable[mB] V) :
    ‖(∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) * Complex.exp ((V ω : ℂ) * Complex.I) ∂μ) -
        (∫ ω, Complex.exp ((U ω : ℂ) * Complex.I) ∂μ) *
          (∫ ω, Complex.exp ((V ω : ℂ) * Complex.I) ∂μ)‖ ≤
      4 * rhoMixing mA mB μ := by
  have hexp_m : ∀ {W : Ω → ℝ} {m : MeasurableSpace Ω}, Measurable[m] W →
      Measurable[m] (fun ω ↦ Complex.exp ((W ω : ℂ) * Complex.I)) := fun hW ↦
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hW).mul_const Complex.I)
  exact norm_integral_mul_sub_mul_le_four_mul_rhoMixing hmA hmB (hexp_m hU) (hexp_m hV)
    (fun ω ↦ (Complex.norm_exp_ofReal_mul_I (U ω)).le)
    (fun ω ↦ (Complex.norm_exp_ofReal_mul_I (V ω)).le)

/-! ### Independence equivalence, trivial $\sigma$-algebras, and $\alpha$-mixing comparison -/

/-- Quantitative comparison `4 * alphaMixing mA mB μ ≤ rhoMixing mA mB μ` on a probability space
when `mA ≤ mΩ` and `mB ≤ mΩ`. -/
theorem four_mul_alphaMixing_le_rhoMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    4 * alphaMixing mA mB μ ≤ rhoMixing mA mB μ := by
  suffices h : alphaMixing mA mB μ ≤ rhoMixing mA mB μ / 4 by linarith
  rw [alphaMixing_le_iff]
  intro A B hA hB
  let f : Ω → ℝ := A.indicator 1
  let g : Ω → ℝ := B.indicator 1
  have hf_meas : Measurable[mA] f := (@measurable_const ℝ Ω _ mA 1).indicator hA
  have hg_meas : Measurable[mB] g := (@measurable_const ℝ Ω _ mB 1).indicator hB
  have hAm : MeasurableSet A := hmA A hA
  have hBm : MeasurableSet B := hmB B hB
  have hf_b : ∀ ω, |f ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [f, hω]
  have hg_b : ∀ ω, |g ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ B <;> simp [g, hω]
  have hf : MemLp f 2 μ := memLp_two_of_measurable_abs_le_one hmA hf_meas hf_b
  have hg : MemLp g 2 μ := memLp_two_of_measurable_abs_le_one hmB hg_meas hg_b
  have hcov_eq : cov[f, g; μ] = μ.real (A ∩ B) - μ.real A * μ.real B := by
    rw [covariance_eq_sub hf hg]
    have hfg : (fun ω ↦ f ω * g ω) = (A ∩ B).indicator 1 := by
      ext ω
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [f, g, h1, h2]
    change (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) = _
    rw [hfg, integral_indicator_one hAm, integral_indicator_one hBm,
      integral_indicator_one (hAm.inter hBm)]
  have hvar_f : Var[f; μ] ≤ 1 / 4 := by
    have h01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1 := .of_forall fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [f, hω]
    have h := variance_le_sq_of_bounded h01 (hf_meas.mono hmA le_rfl).aemeasurable
    linarith [show ((1 - (0 : ℝ)) / 2) ^ 2 = 1 / 4 by norm_num]
  have hvar_g : Var[g; μ] ≤ 1 / 4 := by
    have h01 : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1 := .of_forall fun ω ↦ by
      by_cases hω : ω ∈ B <;> simp [g, hω]
    have h := variance_le_sq_of_bounded h01 (hg_meas.mono hmB le_rfl).aemeasurable
    linarith [show ((1 - (0 : ℝ)) / 2) ^ 2 = 1 / 4 by norm_num]
  have hsqrt_f : √Var[f; μ] ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt hvar_f).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])
  have hsqrt_g : √Var[g; μ] ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt hvar_g).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])
  have hcov_le := abs_cov_le_rhoMixing_mul_sqrt_var hf_meas hg_meas hf hg
  have hrho_nn := rhoMixing_nonneg mA mB μ
  rw [← hcov_eq]
  calc
    |cov[f, g; μ]| ≤ rhoMixing mA mB μ * √Var[f; μ] * √Var[g; μ] := hcov_le
    _ ≤ rhoMixing mA mB μ * (1 / 2) * (1 / 2) := by gcongr
    _ = rhoMixing mA mB μ / 4 := by ring

/-- Maximal correlation vanishes if and only if `mA` and `mB` are independent under `μ`,
provided `mA ≤ mΩ` and `mB ≤ mΩ`. -/
theorem rhoMixing_eq_zero_iff_indep [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    rhoMixing mA mB μ = 0 ↔ Indep mA mB μ := by
  constructor
  · intro h0
    rw [← alphaMixing_eq_zero_iff_indep]
    have h4 := four_mul_alphaMixing_le_rhoMixing (μ := μ) hmA hmB
    have ha := alphaMixing_nonneg mA mB μ
    linarith
  · intro hindep
    refine le_antisymm (rhoMixing_le_iff.mpr fun f g hfm hgm hf hg hf0 hg0 _ _ ↦ ?_)
      (rhoMixing_nonneg mA mB μ)
    have hind : IndepFun f g μ := indep_of_indep_of_le hindep hfm.comap_le hgm.comap_le
    have hmul := hind.integral_mul_eq_mul_integral (hf.integrable one_le_two).aestronglyMeasurable
      (hg.integrable one_le_two).aestronglyMeasurable
    change |∫ ω, (f * g) ω ∂μ| ≤ 0
    rw [hmul, hf0, hg0, mul_zero, abs_zero]

/-- Maximal correlation `rhoMixing ⊥ mB μ` with the trivial $\sigma$-algebra on the left vanishes
on a probability space when `mB ≤ mΩ`. -/
@[simp, grind =]
lemma rhoMixing_bot_left (mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hmB : mB ≤ ‹MeasurableSpace Ω›) :
    rhoMixing ⊥ mB μ = 0 :=
  (rhoMixing_eq_zero_iff_indep bot_le hmB).mpr (indep_bot_left mB)

/-- Maximal correlation `rhoMixing mA ⊥ μ` with the trivial $\sigma$-algebra on the right vanishes
on a probability space when `mA ≤ mΩ`. -/
@[simp, grind =]
lemma rhoMixing_bot_right (mA : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hmA : mA ≤ ‹MeasurableSpace Ω›) :
    rhoMixing mA ⊥ μ = 0 :=
  (rhoMixing_eq_zero_iff_indep hmA bot_le).mpr (indep_bot_right mA)

end SigmaAlgebraRhoMixingBasic

/-! ### Pullback invariance and process $\rho$-mixing coefficients -/

section ProcessRhoMixing

/-- Pullback invariance of maximal correlation along a measurable map `Φ : Ω → Ω'`:
for sub-$\sigma$-algebras `m₁, m₂` on `Ω'`,
`rhoMixing (m₁.comap Φ) (m₂.comap Φ) μ = rhoMixing m₁ m₂ (μ.map Φ)`. -/
theorem rhoMixing_comap_eq {Ω Ω' : Type*} {m₁ m₂ : MeasurableSpace Ω'}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {Φ : Ω → Ω'} (hΦ : Measurable Φ)
    (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ') :
    rhoMixing (m₁.comap Φ) (m₂.comap Φ) μ = rhoMixing m₁ m₂ (μ.map Φ) := by
  let ν : Measure Ω' := μ.map Φ
  change rhoMixing (m₁.comap Φ) (m₂.comap Φ) μ = rhoMixing m₁ m₂ ν
  refine le_antisymm ?_ ?_
  · rw [rhoMixing_le_iff]
    intro f g hfm hgm hf hg hf0 hg0 hf2 hg2
    obtain ⟨f₀, hf₀m, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := m₁) hfm
    obtain ⟨g₀, hg₀m, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := m₂) hgm
    have hf₀_amb : @AEStronglyMeasurable Ω' ℝ _ mΩ' mΩ' f₀ ν :=
      (hf₀m.mono hm₁ le_rfl).aestronglyMeasurable
    have hg₀_amb : @AEStronglyMeasurable Ω' ℝ _ mΩ' mΩ' g₀ ν :=
      (hg₀m.mono hm₂ le_rfl).aestronglyMeasurable
    have hf₀ : MemLp f₀ 2 ν :=
      (memLp_map_measure_iff (f := Φ) (g := f₀) hf₀_amb hΦ.aemeasurable).mpr hf
    have hg₀ : MemLp g₀ 2 ν :=
      (memLp_map_measure_iff (f := Φ) (g := g₀) hg₀_amb hΦ.aemeasurable).mpr hg
    have hf₀0 : ∫ y, f₀ y ∂ν = 0 := by
      rw [integral_map hΦ.aemeasurable hf₀_amb]; exact hf0
    have hg₀0 : ∫ y, g₀ y ∂ν = 0 := by
      rw [integral_map hΦ.aemeasurable hg₀_amb]; exact hg0
    have hf₀2 : ∫ y, f₀ y ^ 2 ∂ν ≤ 1 := by
      change ∫ y, (f₀ ^ 2) y ∂ν ≤ 1
      rw [integral_map hΦ.aemeasurable (hf₀_amb.pow 2)]; exact hf2
    have hg₀2 : ∫ y, g₀ y ^ 2 ∂ν ≤ 1 := by
      change ∫ y, (g₀ ^ 2) y ∂ν ≤ 1
      rw [integral_map hΦ.aemeasurable (hg₀_amb.pow 2)]; exact hg2
    have hprod_amb : @AEStronglyMeasurable Ω' ℝ _ mΩ' mΩ' (fun y ↦ f₀ y * g₀ y) ν :=
      hf₀_amb.mul hg₀_amb
    have hle := le_rhoMixing hf₀m hg₀m hf₀ hg₀ hf₀0 hg₀0 hf₀2 hg₀2
    rwa [integral_map hΦ.aemeasurable hprod_amb] at hle
  · rw [rhoMixing_le_iff]
    intro f₀ g₀ hf₀m hg₀m hf₀ hg₀ hf₀0 hg₀0 hf₀2 hg₀2
    have hf₀_amb : @AEStronglyMeasurable Ω' ℝ _ mΩ' mΩ' f₀ ν :=
      (hf₀m.mono hm₁ le_rfl).aestronglyMeasurable
    have hg₀_amb : @AEStronglyMeasurable Ω' ℝ _ mΩ' mΩ' g₀ ν :=
      (hg₀m.mono hm₂ le_rfl).aestronglyMeasurable
    have hfm : Measurable[m₁.comap Φ] (f₀ ∘ Φ) := hf₀m.comp (comap_measurable Φ)
    have hgm : Measurable[m₂.comap Φ] (g₀ ∘ Φ) := hg₀m.comp (comap_measurable Φ)
    have hf : MemLp (f₀ ∘ Φ) 2 μ :=
      (memLp_map_measure_iff (f := Φ) (g := f₀) hf₀_amb hΦ.aemeasurable).mp hf₀
    have hg : MemLp (g₀ ∘ Φ) 2 μ :=
      (memLp_map_measure_iff (f := Φ) (g := g₀) hg₀_amb hΦ.aemeasurable).mp hg₀
    have hf0 : ∫ ω, (f₀ ∘ Φ) ω ∂μ = 0 := by
      rw [Function.comp_def, ← integral_map hΦ.aemeasurable hf₀_amb]; exact hf₀0
    have hg0 : ∫ ω, (g₀ ∘ Φ) ω ∂μ = 0 := by
      rw [Function.comp_def, ← integral_map hΦ.aemeasurable hg₀_amb]; exact hg₀0
    have hf2 : ∫ ω, (f₀ ∘ Φ) ω ^ 2 ∂μ ≤ 1 := by
      change ∫ ω, (f₀ ^ 2) (Φ ω) ∂μ ≤ 1
      rw [← integral_map hΦ.aemeasurable (hf₀_amb.pow 2)]; exact hf₀2
    have hg2 : ∫ ω, (g₀ ∘ Φ) ω ^ 2 ∂μ ≤ 1 := by
      change ∫ ω, (g₀ ^ 2) (Φ ω) ∂μ ≤ 1
      rw [← integral_map hΦ.aemeasurable (hg₀_amb.pow 2)]; exact hg₀2
    have hle := le_rhoMixing hfm hgm hf hg hf0 hg0 hf2 hg2
    change |∫ ω, (f₀ * g₀) (Φ ω) ∂μ| ≤ _ at hle
    rwa [← integral_map hΦ.aemeasurable (hf₀_amb.mul hg₀_amb)] at hle

/-- A finite sum over indices `i ≤ t` is measurable with respect to `pastSigma X t`. -/
lemma measurable_pastSigma_sum {Ω : Type*} {X : ℤ → Ω → ℝ} {s : Finset ℤ} {t : ℤ}
    (hs : ∀ i ∈ s, i ≤ t) :
    Measurable[pastSigma X t] (fun ω ↦ ∑ i ∈ s, X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@measurable_const ℝ Ω _ (pastSigma X t) 0]
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
        fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact Measurable.add (m := pastSigma X t)
      (measurable_pastSigma_of_le X (hs a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- A finite sum over indices `t ≤ i` is measurable with respect to `futureSigma X t`. -/
lemma measurable_futureSigma_sum {Ω : Type*} {X : ℤ → Ω → ℝ} {s : Finset ℤ} {t : ℤ}
    (hs : ∀ i ∈ s, t ≤ i) :
    Measurable[futureSigma X t] (fun ω ↦ ∑ i ∈ s, X i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@measurable_const ℝ Ω _ (futureSigma X t) 0]
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
        fun ω ↦ X a ω + ∑ i ∈ s, X i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact Measurable.add (m := futureSigma X t)
      (measurable_futureSigma_of_le X (hs a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- Process lag-$k$ maximal correlation ($\rho$-mixing) coefficient
$\rho_X(k) = \sup_{t \in \mathbb{Z}} \rho(\mathcal{F}_{-\infty}^t,
\mathcal{F}_{t+k}^{\infty}; \mu)$. -/
noncomputable def processRhoMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℤ ↦ rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ)

/-- Definitional equality for `ProbabilityTheory.processRhoMixing`. -/
lemma processRhoMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    processRhoMixing X μ k =
      sSup (Set.range fun t : ℤ ↦ rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  rfl

/-- A $\mathbb{Z}$-indexed stochastic process `X` is $\rho$-mixing with respect to `μ` if
$\lim_{k \to \infty} \rho_X(k) = 0$. -/
def IsRhoMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) : Prop :=
  Tendsto (processRhoMixing X μ) atTop (𝓝 0)

/-- Definitional equality for `ProbabilityTheory.IsRhoMixing`. -/
lemma isRhoMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) :
    IsRhoMixing X μ = Tendsto (processRhoMixing X μ) atTop (𝓝 0) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.IsRhoMixing`. -/
@[simp, grind =]
lemma isRhoMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} :
    IsRhoMixing X μ ↔ Tendsto (processRhoMixing X μ) atTop (𝓝 0) :=
  Iff.rfl

private lemma bddAbove_range_rhoMixing_pastSigma_futureSigma
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    BddAbove (Set.range fun t : ℤ ↦
      rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ) :=
  ⟨1, fun _ ⟨t, hr⟩ ↦ hr ▸ rhoMixing_le_one (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ⟩

/-- Every time-$t$ block maximal correlation coefficient at lag `k` is bounded by
`processRhoMixing X μ k`. -/
lemma rhoMixing_pastSigma_futureSigma_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (t : ℤ) (k : ℕ) :
    rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ processRhoMixing X μ k :=
  le_csSup (bddAbove_range_rhoMixing_pastSigma_futureSigma X μ k) ⟨t, rfl⟩

/-- Least-upper-bound characterization of `processRhoMixing X μ k ≤ c`. -/
lemma processRhoMixing_le_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} {k : ℕ} {c : ℝ} :
    processRhoMixing X μ k ≤ c ↔
      ∀ t : ℤ, rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ ≤ c := by
  rw [processRhoMixing_def, csSup_le_iff
    (bddAbove_range_rhoMixing_pastSigma_futureSigma X μ k) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Nonnegativity of `processRhoMixing X μ k`. -/
theorem processRhoMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ processRhoMixing X μ k :=
  Real.sSup_nonneg fun _ ⟨t, ht⟩ ↦
    ht ▸ rhoMixing_nonneg (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- Universal upper bound `processRhoMixing X μ k ≤ 1`. -/
theorem processRhoMixing_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    processRhoMixing X μ k ≤ 1 :=
  processRhoMixing_le_iff.mpr fun t ↦
    rhoMixing_le_one (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ

/-- Process maximal correlation coefficients `processRhoMixing X μ` are antitone in the lag `k`. -/
theorem processRhoMixing_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (μ : Measure Ω) :
    Antitone (processRhoMixing X μ) := fun _ _ hk ↦
  processRhoMixing_le_iff.mpr fun t ↦
    (rhoMixing_mono le_rfl (futureSigma_anti X (by omega))).trans
      (rhoMixing_pastSigma_futureSigma_le X μ t _)

/-- Every lag-$k$ $\rho$-mixing coefficient of a constant process vanishes on a probability
space. -/
@[simp]
lemma processRhoMixing_const {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (c : E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    processRhoMixing (fun _ _ ↦ c) μ k = 0 := by
  refine le_antisymm (processRhoMixing_le_iff.mpr fun t ↦ ?_) (processRhoMixing_nonneg _ μ k)
  rw [pastSigma_const, futureSigma_const]
  exact (rhoMixing_bot_left ⊥ μ bot_le).le

/-- Every lag-$k$ $\rho$-mixing coefficient of the time-invariant identity process
`fun _ ω ↦ ω` equals `rhoMixing mΩ mΩ μ`. -/
@[simp]
lemma processRhoMixing_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) :
    processRhoMixing (fun (_ : ℤ) (ω : Ω) ↦ ω) μ k = rhoMixing mΩ mΩ μ := by
  simp [processRhoMixing_def]

/-- Positive-lag $\rho$-mixing coefficients vanish for any mutually independent process. -/
theorem processRhoMixing_eq_zero_of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X μ) (hX : ∀ t : ℤ, Measurable (X t)) {k : ℕ} (hk : 1 ≤ k) :
    processRhoMixing X μ k = 0 := by
  refine le_antisymm (processRhoMixing_le_iff.mpr fun t ↦ ?_) (processRhoMixing_nonneg X μ k)
  refine le_of_eq ((rhoMixing_eq_zero_iff_indep (pastSigma_le hX t)
    (futureSigma_le hX (t + (k : ℤ)))).mpr ?_)
  have hpast_eq : pastSigma X t = ⨆ s ∈ Set.Iic t, MeasurableSpace.comap (X s) inferInstance := by
    rw [pastSigma_def]
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact le_iSup₂ (f := fun i (_ : i ≤ t) ↦ MeasurableSpace.comap (X i) inferInstance) s hs
  have hfut_eq : futureSigma X (t + (k : ℤ)) =
      ⨆ s ∈ Set.Ici (t + (k : ℤ)), MeasurableSpace.comap (X s) inferInstance := by
    rw [futureSigma_def]
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact le_iSup₂ (f := fun i (_ : t + (k : ℤ) ≤ i) ↦
      MeasurableSpace.comap (X i) inferInstance) s hs
  rw [hpast_eq, hfut_eq]
  refine indep_iSup_of_disjoint (fun s ↦ (hX s).comap_le) hindep.iIndep ?_
  rw [Set.disjoint_left]
  intro s hs1 hs2
  simp only [Set.mem_Iic, Set.mem_Ici] at hs1 hs2
  omega

/-- Coordinatewise measurable transformations contract $\rho$-mixing coefficients: if
`Y t ω = φ (X t ω)` with `Measurable φ`, then `processRhoMixing Y μ k ≤ processRhoMixing X μ k`. -/
theorem processRhoMixing_comp_le {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {X : ℤ → Ω → E} {φ : E → F}
    (hφ : Measurable φ) (μ : Measure Ω) (k : ℕ) :
    processRhoMixing (fun t ω ↦ φ (X t ω)) μ k ≤ processRhoMixing X μ k := by
  refine processRhoMixing_le_iff.mpr fun t ↦ ?_
  have hpast : pastSigma (fun s ω ↦ φ (X s ω)) t ≤ pastSigma X t := by
    rw [pastSigma_def]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcomp : MeasurableSpace.comap (fun ω ↦ φ (X s ω)) inferInstance =
        MeasurableSpace.comap (X s) (MeasurableSpace.comap φ inferInstance) :=
      MeasurableSpace.comap_comp.symm
    rw [hcomp]
    exact (MeasurableSpace.comap_mono hφ.comap_le).trans (le_sSup ⟨s, hs, rfl⟩)
  have hfut : futureSigma (fun s ω ↦ φ (X s ω)) (t + (k : ℤ)) ≤ futureSigma X (t + (k : ℤ)) := by
    rw [futureSigma_def]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcomp : MeasurableSpace.comap (fun ω ↦ φ (X s ω)) inferInstance =
        MeasurableSpace.comap (X s) (MeasurableSpace.comap φ inferInstance) :=
      MeasurableSpace.comap_comp.symm
    rw [hcomp]
    exact (MeasurableSpace.comap_mono hφ.comap_le).trans (le_sSup ⟨s, hs, rfl⟩)
  exact (rhoMixing_mono hpast hfut).trans (rhoMixing_pastSigma_futureSigma_le X μ t k)

private lemma pastSigma_comp_eq_comap {Ω Ω' E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω' → E) (Φ : Ω → Ω') (t : ℤ) :
    pastSigma (fun s ω ↦ Y s (Φ ω)) t = (pastSigma Y t).comap Φ := by
  rw [pastSigma_def, pastSigma_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcomp : MeasurableSpace.comap (fun ω ↦ Y s (Φ ω)) inferInstance =
        (MeasurableSpace.comap (Y s) inferInstance).comap Φ := MeasurableSpace.comap_comp.symm
    rw [hcomp]
    exact MeasurableSpace.comap_mono (le_sSup ⟨s, hs, rfl⟩)
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← MeasurableSpace.comap_le_iff_le_map]
    have hcomp : (MeasurableSpace.comap (Y s) inferInstance).comap Φ =
        MeasurableSpace.comap (fun ω ↦ Y s (Φ ω)) inferInstance := MeasurableSpace.comap_comp
    rw [hcomp]
    exact le_sSup ⟨s, hs, rfl⟩

private lemma futureSigma_comp_eq_comap {Ω Ω' E : Type*} [MeasurableSpace E]
    (Y : ℤ → Ω' → E) (Φ : Ω → Ω') (t : ℤ) :
    futureSigma (fun s ω ↦ Y s (Φ ω)) t = (futureSigma Y t).comap Φ := by
  rw [futureSigma_def, futureSigma_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcomp : MeasurableSpace.comap (fun ω ↦ Y s (Φ ω)) inferInstance =
        (MeasurableSpace.comap (Y s) inferInstance).comap Φ := MeasurableSpace.comap_comp.symm
    rw [hcomp]
    exact MeasurableSpace.comap_mono (le_sSup ⟨s, hs, rfl⟩)
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← MeasurableSpace.comap_le_iff_le_map]
    have hcomp : (MeasurableSpace.comap (Y s) inferInstance).comap Φ =
        MeasurableSpace.comap (fun ω ↦ Y s (Φ ω)) inferInstance := MeasurableSpace.comap_comp
    rw [hcomp]
    exact le_sSup ⟨s, hs, rfl⟩

/-- Under a stationary integer trajectory law `IsStationaryIntLaw (μ.map (fun ω t ↦ X t ω))`,
the past/future maximal correlation `rhoMixing (pastSigma X t) (futureSigma X (t + k)) μ` is
independent of the reference time `t : ℤ`. -/
theorem rhoMixing_pastSigma_futureSigma_eq_of_isStationaryIntLaw
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (t : ℤ) (k : ℕ) :
    rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ =
      rhoMixing (pastSigma X 0) (futureSigma X (k : ℤ)) μ := by
  let Φ : Ω → (ℤ → E) := fun ω s ↦ X s ω
  let Y : ℤ → (ℤ → E) → E := fun s x ↦ x s
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have hY : ∀ s : ℤ, Measurable (Y s) := fun s ↦ measurable_pi_apply s
  have hX_eq : ∀ s : ℤ, X s = fun ω ↦ Y s (Φ ω) := fun _ ↦ rfl
  have hpast_X : ∀ s : ℤ, pastSigma X s = (pastSigma Y s).comap Φ := fun s ↦ by
    simpa only [hX_eq] using pastSigma_comp_eq_comap Y Φ s
  have hfut_X : ∀ s : ℤ, futureSigma X s = (futureSigma Y s).comap Φ := fun s ↦ by
    simpa only [hX_eq] using futureSigma_comp_eq_comap Y Φ s
  have hpast_Y : pastSigma Y t = (pastSigma Y 0).comap (intCoordShift t) := by
    have hshift : (fun s (x : ℤ → E) ↦ Y s (intCoordShift t x)) = fun s x ↦ Y (s + t) x := rfl
    have heq : pastSigma (fun s x ↦ Y (s + t) x) 0 = pastSigma Y t := by
      rw [pastSigma_def, pastSigma_def]
      congr 1; ext m
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s + t, by omega, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s - t, by omega, ?_⟩
        rw [sub_add_cancel]
    rw [← heq, ← hshift, pastSigma_comp_eq_comap Y (intCoordShift t) 0]
  have hfut_Y : futureSigma Y (t + (k : ℤ)) = (futureSigma Y (k : ℤ)).comap (intCoordShift t) := by
    have hshift : (fun s (x : ℤ → E) ↦ Y s (intCoordShift t x)) = fun s x ↦ Y (s + t) x := rfl
    have heq : futureSigma (fun s x ↦ Y (s + t) x) (k : ℤ) = futureSigma Y (t + (k : ℤ)) := by
      rw [futureSigma_def, futureSigma_def]
      congr 1; ext m
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s + t, by omega, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s - t, by omega, ?_⟩
        rw [sub_add_cancel]
    rw [← heq, ← hshift, futureSigma_comp_eq_comap Y (intCoordShift t) (k : ℤ)]
  calc
    rhoMixing (pastSigma X t) (futureSigma X (t + (k : ℤ))) μ
        = rhoMixing ((pastSigma Y t).comap Φ) ((futureSigma Y (t + (k : ℤ))).comap Φ) μ := by
          rw [hpast_X t, hfut_X (t + (k : ℤ))]
    _ = rhoMixing (pastSigma Y t) (futureSigma Y (t + (k : ℤ))) (μ.map Φ) :=
          rhoMixing_comap_eq (μ := μ) hΦ (pastSigma_le hY t) (futureSigma_le hY (t + (k : ℤ)))
    _ = rhoMixing ((pastSigma Y 0).comap (intCoordShift t))
          ((futureSigma Y (k : ℤ)).comap (intCoordShift t)) (μ.map Φ) := by
          rw [hpast_Y, hfut_Y]
    _ = rhoMixing (pastSigma Y 0) (futureSigma Y (k : ℤ)) ((μ.map Φ).map (intCoordShift t)) :=
          rhoMixing_comap_eq (μ := μ.map Φ) (measurable_intCoordShift t)
            (pastSigma_le hY 0) (futureSigma_le hY (k : ℤ))
    _ = rhoMixing (pastSigma Y 0) (futureSigma Y (k : ℤ)) (μ.map Φ) := by
          rw [hstat.map_intShift t]
    _ = rhoMixing ((pastSigma Y 0).comap Φ) ((futureSigma Y (k : ℤ)).comap Φ) μ :=
          (rhoMixing_comap_eq (μ := μ) hΦ (pastSigma_le hY 0) (futureSigma_le hY (k : ℤ))).symm
    _ = rhoMixing (pastSigma X 0) (futureSigma X (k : ℤ)) μ := by
          rw [hpast_X 0, hfut_X (k : ℤ)]

/-- For a process `X : ℤ → Ω → E` with a stationary integer trajectory law,
`processRhoMixing X μ k` simplifies to `rhoMixing (pastSigma X 0) (futureSigma X k) μ`. -/
theorem processRhoMixing_eq_of_isStationaryIntLaw
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {μ : Measure Ω} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (k : ℕ) :
    processRhoMixing X μ k = rhoMixing (pastSigma X 0) (futureSigma X (k : ℤ)) μ := by
  refine le_antisymm (processRhoMixing_le_iff.mpr fun t ↦ ?_) ?_
  · rw [rhoMixing_pastSigma_futureSigma_eq_of_isStationaryIntLaw hX hstat t k]
  · simpa using rhoMixing_pastSigma_futureSigma_le X μ 0 k

end ProcessRhoMixing

/-! ### Sharpness and process-level witnesses on `Bool` -/

section Witnesses

private lemma bool_probReal_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [← hcompl, probReal_compl_eq_one_sub (MeasurableSet.singleton true)]

private lemma integral_bool (f : Bool → ℝ) (μ : Measure Bool) [IsFiniteMeasure μ] :
    ∫ b, f b ∂μ = f true * μ.real {true} + f false * μ.real {false} := by
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  rw [← setIntegral_univ, huniv, setIntegral_union hdisj (measurableSet_singleton false)
      (Integrable.of_finite.integrableOn) (Integrable.of_finite.integrableOn),
    MeasureTheory.integral_singleton, MeasureTheory.integral_singleton, smul_eq_mul, smul_eq_mul,
    mul_comm (μ.real _), mul_comm (μ.real _)]

/-- Exact evaluation `rhoMixing ⊤ ⊤ μ = 1` for any non-degenerate probability measure `μ` on
`Bool` (`0 < μ.real {true} < 1`). -/
theorem rhoMixing_top_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hp0 : 0 < μ.real {true}) (hp1 : μ.real {true} < 1) :
    rhoMixing (⊤ : MeasurableSpace Bool) ⊤ μ = 1 := by
  set p := μ.real {true}
  have hq : μ.real {false} = 1 - p := bool_probReal_false μ
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  let f : Bool → ℝ := fun b ↦ if b then √((1 - p) / p) else -√(p / (1 - p))
  have hf_meas : Measurable[(⊤ : MeasurableSpace Bool)] f := fun _ _ ↦ trivial
  have hf_l2 : MemLp f 2 μ := MemLp.of_discrete
  have hf0 : ∫ b, f b ∂μ = 0 := by
    rw [integral_bool, hq]
    dsimp only [f]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : √((1 - p) / p) * p = √(p * (1 - p)) := by
      calc √((1 - p) / p) * p
          = (√(1 - p) / √p) * (√p * √p) := by
            rw [Real.sqrt_div hq0.le, Real.mul_self_sqrt hp0.le]
        _ = √(1 - p) * √p := by
            field_simp [(Real.sqrt_pos.mpr hp0).ne']
        _ = √(p * (1 - p)) := by
            rw [mul_comm, ← Real.sqrt_mul hp0.le]
    have h2 : (-√(p / (1 - p))) * (1 - p) = -√(p * (1 - p)) := by
      calc (-√(p / (1 - p))) * (1 - p)
          = -((√p / √(1 - p)) * (√(1 - p) * √(1 - p))) := by
            rw [neg_mul, Real.sqrt_div hp0.le, Real.mul_self_sqrt hq0.le]
        _ = -(√p * √(1 - p)) := by
            congr 1
            field_simp [(Real.sqrt_pos.mpr hq0).ne']
        _ = -√(p * (1 - p)) := by
            rw [← Real.sqrt_mul hp0.le]
    change √((1 - p) / p) * p + (-√(p / (1 - p))) * (1 - p) = 0
    linarith
  have hf2 : ∫ b, f b ^ 2 ∂μ = 1 := by
    rw [integral_bool (fun b ↦ f b ^ 2), hq]
    dsimp only [f]
    simp only [↓reduceIte, Bool.false_eq_true, neg_sq,
      Real.sq_sqrt (div_nonneg hq0.le hp0.le), Real.sq_sqrt (div_nonneg hp0.le hq0.le)]
    change (1 - p) / p * p + p / (1 - p) * (1 - p) = 1
    field_simp
    ring
  refine le_antisymm (rhoMixing_le_one ⊤ ⊤ μ) ?_
  have hle := le_rhoMixing hf_meas hf_meas hf_l2 hf_l2 hf0 hf0 hf2.le hf2.le
  simpa only [← sq, hf2, abs_one] using hle

/-- On `Bool` equipped with the fair-coin measure, `rhoMixing ⊥ ⊤ μ_fair = 0`. -/
theorem rhoMixing_bot_top_fairCoinBool :
    rhoMixing (⊥ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 0 := by
  have := isProbabilityMeasure_fairCoinBool
  exact rhoMixing_bot_left ⊤ _ le_top

/-- On `Bool` equipped with the fair-coin measure, `rhoMixing ⊤ ⊤ μ_fair = 1`. -/
theorem rhoMixing_top_top_fairCoinBool :
    rhoMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 1 := by
  have := isProbabilityMeasure_fairCoinBool
  have hp : ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real
      {true} = 1 / 2 := by
    have hmeas : ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false)
        {true} = ENNReal.ofReal (1 / 2) := by
      simp [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hofReal : ENNReal.ofReal
        (((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {true}) =
        ENNReal.ofReal (1 / 2) := by rwa [ofReal_measureReal]
    exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (by norm_num)).mp hofReal
  exact rhoMixing_top_bool _ (by linarith) (by linarith)

/-- Packaging of `[Nontrivial]` probability-space process witnesses for `processRhoMixing` and
`IsRhoMixing`: an i.i.d. Bernoulli sequence on `ℤ → Bool` satisfies `IsRhoMixing` with
`processRhoMixing X₀ μ 0 = 1` and `processRhoMixing X₀ μ k = 0` for all `k ≥ 1`, while the
time-invariant process `X₁ _ ω = ω 0` has `processRhoMixing X₁ μ k = 1` for all `k`. -/
theorem exists_nontrivial_processRhoMixing_witness :
    ∃ Ω : Type, Nontrivial Ω ∧ ∃ (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (X₀ X₁ : ℤ → Ω → Bool),
      @IsProbabilityMeasure Ω mΩ μ ∧
        @IsRhoMixing Ω Bool mΩ _ X₀ μ ∧
        @processRhoMixing Ω Bool mΩ _ X₀ μ 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k → @processRhoMixing Ω Bool mΩ _ X₀ μ k = 0) ∧
        (∀ k : ℕ, @processRhoMixing Ω Bool mΩ _ X₁ μ k = 1) := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoinBool
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ν
  have : IsProbabilityMeasure μ := inferInstance
  let X₀ : ℤ → (ℤ → Bool) → Bool := fun t ω ↦ ω t
  let X₁ : ℤ → (ℤ → Bool) → Bool := fun _ ω ↦ ω 0
  have hX₀_meas : ∀ t : ℤ, Measurable (X₀ t) := fun t ↦ measurable_pi_apply t
  have hindep : iIndepFun X₀ μ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hstat₀ : IsStationaryIntLaw (μ.map fun ω t ↦ X₀ t ω) := by
    have hid : (fun ω (t : ℤ) ↦ X₀ t ω) = id := rfl
    rw [hid, Measure.map_id]
    exact isStationaryIntLaw_infinitePi ν
  have hlag0 : processRhoMixing X₀ μ 0 = 1 := by
    rw [processRhoMixing_eq_of_isStationaryIntLaw hX₀_meas hstat₀ 0]
    refine le_antisymm (rhoMixing_le_one _ _ _) ?_
    let f : (ℤ → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else -1
    have hf_past : Measurable[pastSigma X₀ 0] f := by
      have : f = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ X₀ 0 := rfl
      rw [this]
      exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pastSigma_self X₀ 0)
    have hf_fut : Measurable[futureSigma X₀ (0 : ℕ)] f := by
      have : f = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ X₀ 0 := rfl
      rw [this]
      exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_futureSigma_self X₀ 0)
    have hf_l2 : MemLp f 2 μ := by
      refine memLp_two_of_measurable_abs_le_one (pastSigma_le hX₀_meas 0) hf_past fun ω ↦ ?_
      dsimp only [f]; split_ifs <;> norm_num
    have hmap0 : μ.map (X₀ 0) = ν := Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) 0
    have hf0 : ∫ ω, f ω ∂μ = 0 := by
      let g : Bool → ℝ := fun b ↦ if b then 1 else -1
      have hfg : f = fun ω ↦ g (X₀ 0 ω) := rfl
      rw [hfg, ← integral_map (hX₀_meas 0).aemeasurable
          (Measurable.of_discrete.aestronglyMeasurable), hmap0, integral_bool]
      dsimp only [g]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hp : ν.real {true} = 1 / 2 := by
        have hmeas : ν {true} = ENNReal.ofReal (1 / 2) := by
          simp [ν, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hofReal : ENNReal.ofReal (ν.real {true}) = ENNReal.ofReal (1 / 2) := by
          rwa [ofReal_measureReal]
        exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (by norm_num)).mp hofReal
      rw [bool_probReal_false ν, hp]; norm_num
    have hf2 : ∫ ω, f ω ^ 2 ∂μ = 1 := by
      have h1 : (fun ω ↦ f ω ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; dsimp only [f]; split_ifs <;> norm_num
      rw [h1, integral_const, probReal_univ, one_smul]
    have hle := le_rhoMixing hf_past hf_fut hf_l2 hf_l2 hf0 hf0 hf2.le hf2.le
    simpa only [← sq, hf2, abs_one] using hle
  have hlag_pos : ∀ k : ℕ, 1 ≤ k → processRhoMixing X₀ μ k = 0 := fun k hk ↦
    processRhoMixing_eq_zero_of_iIndepFun hindep hX₀_meas hk
  have hmix₀ : IsRhoMixing X₀ μ := by
    rw [isRhoMixing_iff]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ hlag_pos k hk
  have hlag₁ : ∀ k : ℕ, processRhoMixing X₁ μ k = 1 := fun k ↦ by
    have hX₁_meas : ∀ t : ℤ, Measurable (X₁ t) := fun _ ↦ measurable_pi_apply 0
    have hstat₁ : IsStationaryIntLaw (μ.map fun ω t ↦ X₁ t ω) := by
      refine ⟨inferInstance, fun m ↦ ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_intCoordShift m) hs,
        Measure.map_apply (Measurable.of_eval hX₁_meas) ((measurable_intCoordShift m) hs),
        Measure.map_apply (Measurable.of_eval hX₁_meas) hs]
      congr 1
    rw [processRhoMixing_eq_of_isStationaryIntLaw hX₁_meas hstat₁ k]
    have htop_eq : (⊤ : MeasurableSpace Bool).comap (X₀ 0) =
        MeasurableSpace.comap (X₁ 0) inferInstance := rfl
    have hcomp_past : pastSigma X₁ 0 = (⊤ : MeasurableSpace Bool).comap (X₀ 0) := by
      rw [pastSigma_def]
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨s, -, rfl⟩
        exact MeasurableSpace.comap_mono le_top
      · exact le_sSup ⟨0, le_rfl, htop_eq⟩
    have hcomp_fut : futureSigma X₁ (k : ℤ) = (⊤ : MeasurableSpace Bool).comap (X₀ 0) := by
      rw [futureSigma_def]
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨s, -, rfl⟩
        exact MeasurableSpace.comap_mono le_top
      · exact le_sSup ⟨(k : ℤ), le_rfl, htop_eq⟩
    rw [hcomp_past, hcomp_fut, rhoMixing_comap_eq (hX₀_meas 0) le_top le_top,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) 0]
    exact rhoMixing_top_top_fairCoinBool
  exact ⟨ℤ → Bool, inferInstance, inferInstance, μ, X₀, X₁, inferInstance, hmix₀, hlag0,
    hlag_pos, hlag₁⟩

end Witnesses

end ProbabilityTheory
