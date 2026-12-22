module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Savchuk–Shkalikov Carathéodory Sturm–Liouville Solutions and Fundamental Solutions

This module develops the foundational direct theory of singular Sturm–Liouville differential
equations `-y'' + q(x) y = λ y` on a compact interval `[0, l]` (`0 ≤ l`) with distributional
potentials `q = σ' ∈ W₂⁻¹(0, l)` represented by real-valued square-integrable primitives
`σ ∈ L²(0, l)`. Using the Savchuk–Shkalikov quasi-derivative `y^[1] = y' - σ y`, the equation is
formulated as a global first-order linear Carathéodory integral system with `L¹(0, l)` drift
coefficients, requiring no smoothness or continuity of `σ`.

We establish linearity, conjugation symmetry, constant-shift gauge transformations, and
almost-everywhere congruence of Carathéodory solutions, prove global existence and uniqueness of
the initial-value problem on `[0, l]` via Picard iteration and weighted Volterra simplex estimates,
construct the canonical cosine-type and sine-type fundamental solution pairs `(fundC, fundCQuasi)`
and `(fundS, fundSQuasi)`, prove joint continuity on `[0, l] × ℂ` and entire analyticity in the
spectral parameter `λ ∈ ℂ`, evaluate closed-form trigonometric formulas for `σ = 0`, and define
Dirichlet eigenvalue sequences and Dirichlet norming constants.

## Main declarations

* `SingularSturmLiouville.IsSturmLiouvilleSol`, `SingularSturmLiouville.isSturmLiouvilleSol_iff`:
  Carathéodory integral formulation of `(y, y^[1])` on `[0, l]`, with linearity, conjugation,
  constant-shift, and almost-everywhere congruence APIs.
* `SingularSturmLiouville.eq_of_isSturmLiouvilleSol`,
  `SingularSturmLiouville.existsUnique_isSturmLiouvilleSol`: global uniqueness and existence on
  `[0, l]` for every `σ ∈ L²(0, l)`, `λ ∈ ℂ`, and `(y₀, yQ₀) ∈ ℂ²`.
* `SingularSturmLiouville.fundC`, `SingularSturmLiouville.fundCQuasi`,
  `SingularSturmLiouville.fundS`, `SingularSturmLiouville.fundSQuasi`: canonical fundamental
  solution pairs with `x = 0` evaluations, unconditional almost-everywhere congruence on `(0, l]`,
  and linear-combination basis expansions `eq_linear_comb_of_isSturmLiouvilleSol` and
  `quasi_eq_linear_comb_of_isSturmLiouvilleSol`.
* `SingularSturmLiouville.continuousOn_fundC`, `SingularSturmLiouville.continuousOn_fundS`,
  `SingularSturmLiouville.differentiable_fundC`, `SingularSturmLiouville.differentiable_fundCQuasi`,
  `SingularSturmLiouville.differentiable_fundS`, `SingularSturmLiouville.differentiable_fundSQuasi`,
  `SingularSturmLiouville.fundC_conj`, `SingularSturmLiouville.fundS_conj`,
  `SingularSturmLiouville.fundC_im_eq_zero`, `SingularSturmLiouville.fundS_im_eq_zero`: joint
  continuity, entire analyticity in `λ ∈ ℂ`, Schwarz reflection, and real-valuedness on `ℝ`.
* `SingularSturmLiouville.fundS_add_const`, `SingularSturmLiouville.fundSQuasi_add_const`,
  `SingularSturmLiouville.fundC_add_const`, `SingularSturmLiouville.fundCQuasi_add_const`: gauge
  transformation laws under `σ ↦ σ + c`.
* `SingularSturmLiouville.fundC_zero_potential`, `SingularSturmLiouville.fundCQuasi_zero_potential`,
  `SingularSturmLiouville.fundS_zero_potential`, `SingularSturmLiouville.fundS_zero_potential_zero`,
  `SingularSturmLiouville.fundSQuasi_zero_potential`: trigonometric closed forms for `σ = 0`.
* `SingularSturmLiouville.IsDirichletEigenvalueSeq`,
  `SingularSturmLiouville.dirichletNormingConstant`: Dirichlet eigenvalue sequence predicate and
  `L²(0, l)` Dirichlet norming constant functional.
-/

open Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

public section

/-! ### Carathéodory Sturm–Liouville Solution Pairs -/

/-- A pair `(y, yQ)` of complex-valued functions is a Carathéodory Sturm–Liouville solution of
`-y'' + σ' y = λ y` on `[0, l]` (with Savchuk–Shkalikov quasi-derivative `yQ = y^[1] = y' - σ y`)
if `0 ≤ l`, both `y` and `yQ` are continuous on `[0, l]`, and both integral equations hold on
`[0, l]`. -/
def IsSturmLiouvilleSol (l : ℝ) (σ : ℝ → ℝ) (lam : ℂ) (y yQ : ℝ → ℂ) : Prop :=
  0 ≤ l ∧ ContinuousOn y (Icc 0 l) ∧ ContinuousOn yQ (Icc 0 l) ∧
    (∀ x ∈ Icc 0 l, y x = y 0 + ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * y t + yQ t)) ∧
    (∀ x ∈ Icc 0 l,
      yQ x = yQ 0 - ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t))

@[simp, grind =]
theorem isSturmLiouvilleSol_iff {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ} :
    IsSturmLiouvilleSol l σ lam y yQ ↔
      0 ≤ l ∧ ContinuousOn y (Icc 0 l) ∧ ContinuousOn yQ (Icc 0 l) ∧
        (∀ x ∈ Icc 0 l, y x = y 0 + ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * y t + yQ t)) ∧
        (∀ x ∈ Icc 0 l,
          yQ x = yQ 0 - ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t)) := by
  rfl

/-- Interval length nonnegativity from a Carathéodory solution on `[0, l]`. -/
theorem IsSturmLiouvilleSol.nonneg_length {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) : 0 ≤ l := h.1

/-- Continuity of `y` on `[0, l]` for a Carathéodory solution `(y, yQ)`. -/
theorem IsSturmLiouvilleSol.continuousOn {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) : ContinuousOn y (Icc 0 l) := h.2.1

/-- Continuity of the quasi-derivative `yQ` on `[0, l]` for a Carathéodory solution `(y, yQ)`. -/
theorem IsSturmLiouvilleSol.continuousOn_quasi {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) : ContinuousOn yQ (Icc 0 l) := h.2.2.1

/-- First Carathéodory integral equation for `y` on `[0, l]`. -/
theorem IsSturmLiouvilleSol.eq_add_integral {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = y 0 + ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * y t + yQ t) :=
  h.2.2.2.1 x hx

/-- Second Carathéodory integral equation for `yQ` on `[0, l]`. -/
theorem IsSturmLiouvilleSol.quasi_eq_sub_integral {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    yQ x = yQ 0 - ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) :=
  h.2.2.2.2 x hx

private lemma isFiniteMeasure_Ioc (l : ℝ) : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (f t, g t)) volume a b :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

section IntegrabilityAndSol

variable {l : ℝ} {σ : ℝ → ℝ}

private lemma intervalIntegrable_of_memLp_two (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) : IntervalIntegrable σ volume 0 l := by
  have hfin := isFiniteMeasure_Ioc l
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hσ.integrable one_le_two)

private lemma intervalIntegrable_sq_of_memLp_two (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    IntervalIntegrable (fun t ↦ (σ t) ^ 2) volume 0 l :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hσ.integrable_sq

private lemma intervalIntegrable_sl_rhs₁ {y yQ : ℝ → ℂ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (hy : ContinuousOn y (Icc 0 l)) (hyQ : ContinuousOn yQ (Icc 0 l)) :
    IntervalIntegrable (fun t ↦ (σ t : ℂ) * y t + yQ t) volume 0 l :=
  ((intervalIntegrable_clm_comp Complex.ofRealCLM
    (intervalIntegrable_of_memLp_two hl hσ)).mul_continuousOn (uIcc_of_le hl ▸ hy)).add
    (hyQ.intervalIntegrable_of_Icc hl)

private lemma intervalIntegrable_sl_rhs₂ (lam : ℂ) {y yQ : ℝ → ℂ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (hy : ContinuousOn y (Icc 0 l)) (hyQ : ContinuousOn yQ (Icc 0 l)) :
    IntervalIntegrable (fun t ↦ (σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) volume 0 l := by
  have h1 := (intervalIntegrable_clm_comp Complex.ofRealCLM
    (intervalIntegrable_of_memLp_two hl hσ)).mul_continuousOn (uIcc_of_le hl ▸ hyQ)
  have hsq : IntervalIntegrable (fun t ↦ (σ t : ℂ) ^ 2) volume 0 l := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
      intervalIntegrable_clm_comp Complex.ofRealCLM (intervalIntegrable_sq_of_memLp_two hl hσ)
  exact h1.add ((hsq.add intervalIntegrable_const).mul_continuousOn (uIcc_of_le hl ▸ hy))

/-- Interval integrability of the first Carathéodory drift `σ y + yQ` on `[0, l]`. -/
theorem IsSturmLiouvilleSol.intervalIntegrable_drift {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ) :
    IntervalIntegrable (fun t ↦ (σ t : ℂ) * y t + yQ t) volume 0 l :=
  intervalIntegrable_sl_rhs₁ h.1 hσ h.2.1 h.2.2.1

/-- Interval integrability of the second Carathéodory drift `σ yQ + (σ² + λ) y` on `[0, l]`. -/
theorem IsSturmLiouvilleSol.intervalIntegrable_quasiDrift {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ) :
    IntervalIntegrable (fun t ↦ (σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) volume 0 l :=
  intervalIntegrable_sl_rhs₂ lam h.1 hσ h.2.1 h.2.2.1

/-- The zero pair `(0, 0)` is a Carathéodory Sturm–Liouville solution on any `[0, l]`. -/
theorem IsSturmLiouvilleSol.zero {lam : ℂ} (hl : 0 ≤ l) : IsSturmLiouvilleSol l σ lam 0 0 :=
  ⟨hl, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The sum of two Carathéodory Sturm–Liouville solutions for `σ ∈ L²(0, l)` is a solution. -/
theorem IsSturmLiouvilleSol.add {lam : ℂ} {y₁ yQ₁ y₂ yQ₂ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (h₁ : IsSturmLiouvilleSol l σ lam y₁ yQ₁) (h₂ : IsSturmLiouvilleSol l σ lam y₂ yQ₂) :
    IsSturmLiouvilleSol l σ lam (y₁ + y₂) (yQ₁ + yQ₂) := by
  rcases h₁ with ⟨hl, hy₁, hyQ₁, heq₁, heqQ₁⟩
  rcases h₂ with ⟨_, hy₂, hyQ₂, heq₂, heqQ₂⟩
  refine ⟨hl, hy₁.add hy₂, hyQ₁.add hyQ₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hs := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    rw [show (fun t ↦ (σ t : ℂ) * (y₁ + y₂) t + (yQ₁ + yQ₂) t) =
        fun t ↦ ((σ t : ℂ) * y₁ t + yQ₁ t) + ((σ t : ℂ) * y₂ t + yQ₂ t) by ext t; simp; ring,
      intervalIntegral.integral_add ((intervalIntegrable_sl_rhs₁ hl hσ hy₁ hyQ₁).mono_set hs)
        ((intervalIntegrable_sl_rhs₁ hl hσ hy₂ hyQ₂).mono_set hs)]
    simp only [Pi.add_apply]; rw [heq₁ x hx, heq₂ x hx]; ring
  · have hs := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    rw [show (fun t ↦ (σ t : ℂ) * (yQ₁ + yQ₂) t + ((σ t : ℂ) ^ 2 + lam) * (y₁ + y₂) t) =
        fun t ↦ ((σ t : ℂ) * yQ₁ t + ((σ t : ℂ) ^ 2 + lam) * y₁ t) +
          ((σ t : ℂ) * yQ₂ t + ((σ t : ℂ) ^ 2 + lam) * y₂ t) by ext t; simp; ring,
      intervalIntegral.integral_add ((intervalIntegrable_sl_rhs₂ lam hl hσ hy₁ hyQ₁).mono_set hs)
        ((intervalIntegrable_sl_rhs₂ lam hl hσ hy₂ hyQ₂).mono_set hs)]
    simp only [Pi.add_apply]; rw [heqQ₁ x hx, heqQ₂ x hx]; ring

/-- Any complex scalar multiple of a Carathéodory Sturm–Liouville solution is a solution. -/
theorem IsSturmLiouvilleSol.smul {lam : ℂ} {y yQ : ℝ → ℂ} (c : ℂ)
    (h : IsSturmLiouvilleSol l σ lam y yQ) : IsSturmLiouvilleSol l σ lam (c • y) (c • yQ) := by
  rcases h with ⟨hl, hy, hyQ, heq, heqQ⟩
  refine ⟨hl, hy.const_smul c, hyQ.const_smul c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show (fun t ↦ (σ t : ℂ) * (c • y) t + (c • yQ) t) =
        fun t ↦ c * ((σ t : ℂ) * y t + yQ t) by ext t; simp; ring,
      intervalIntegral.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [heq x hx]; ring
  · rw [show (fun t ↦ (σ t : ℂ) * (c • yQ) t + ((σ t : ℂ) ^ 2 + lam) * (c • y) t) =
        fun t ↦ c * ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) by ext t; simp; ring,
      intervalIntegral.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [heqQ x hx]; ring

/-- The difference of two Carathéodory Sturm–Liouville solutions for `σ ∈ L²(0, l)` is a
solution. -/
theorem IsSturmLiouvilleSol.sub {lam : ℂ} {y₁ yQ₁ y₂ yQ₂ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (h₁ : IsSturmLiouvilleSol l σ lam y₁ yQ₁) (h₂ : IsSturmLiouvilleSol l σ lam y₂ yQ₂) :
    IsSturmLiouvilleSol l σ lam (y₁ - y₂) (yQ₁ - yQ₂) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h₁.add hσ (h₂.smul (-1))

/-- Complex conjugation maps a Carathéodory solution at `lam` to one at `conj lam`. -/
theorem IsSturmLiouvilleSol.conj {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ lam y yQ) :
    IsSturmLiouvilleSol l σ (starRingEnd ℂ lam)
      (fun x ↦ starRingEnd ℂ (y x)) (fun x ↦ starRingEnd ℂ (yQ x)) := by
  rcases h with ⟨hl, hy, hyQ, heq, heqQ⟩
  refine ⟨hl, Complex.continuous_conj.comp_continuousOn hy,
    Complex.continuous_conj.comp_continuousOn hyQ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show (fun t ↦ (σ t : ℂ) * starRingEnd ℂ (y t) + starRingEnd ℂ (yQ t)) =
        fun t ↦ starRingEnd ℂ ((σ t : ℂ) * y t + yQ t) by ext t; simp,
      intervalIntegral.intervalIntegral_conj, ← map_add, ← heq x hx]
  · rw [show (fun t ↦ (σ t : ℂ) * starRingEnd ℂ (yQ t) +
          ((σ t : ℂ) ^ 2 + starRingEnd ℂ lam) * starRingEnd ℂ (y t)) =
        fun t ↦ starRingEnd ℂ ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) by ext t; simp,
      intervalIntegral.intervalIntegral_conj, ← map_sub, ← heqQ x hx]

/-- Carathéodory solutions depend on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem IsSturmLiouvilleSol.congr_ae {σ₁ σ₂ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (h : IsSturmLiouvilleSol l σ₁ lam y yQ) (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂) :
    IsSturmLiouvilleSol l σ₂ lam y yQ := by
  rcases h with ⟨hl, hy, hyQ, heq, heqQ⟩
  have hσ' := (ae_restrict_iff' measurableSet_Ioc).mp hσ
  refine ⟨hl, hy, hyQ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [heq x hx]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hσ'] with t ht htx
    rw [ht (Ioc_subset_Ioc_right hx.2 (uIoc_of_le hx.1 ▸ htx))]
  · rw [heqQ x hx]; congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hσ'] with t ht htx
    rw [ht (Ioc_subset_Ioc_right hx.2 (uIoc_of_le hx.1 ▸ htx))]

/-- Shifting `σ` by a real constant `c` maps a Carathéodory solution `(y, yQ)` to
`(y, yQ - c y)`. -/
theorem IsSturmLiouvilleSol.add_const {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (c : ℝ)
    (h : IsSturmLiouvilleSol l σ lam y yQ) :
    IsSturmLiouvilleSol l (fun t ↦ σ t + c) lam y (fun x ↦ yQ x - (c : ℂ) * y x) := by
  rcases h with ⟨hl, hy, hyQ, heq, heqQ⟩
  refine ⟨hl, hy, hyQ.sub (hy.const_mul (c : ℂ)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [heq x hx]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring
  · have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    dsimp only; rw [heqQ x hx, heq x hx,
      show (fun t ↦ ((σ t + c : ℝ) : ℂ) * (yQ t - (c : ℂ) * y t) +
          (((σ t + c : ℝ) : ℂ) ^ 2 + lam) * y t) =
        fun t ↦ ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + lam) * y t) +
          (c : ℂ) * ((σ t : ℂ) * y t + yQ t) by ext t; push_cast; ring,
      intervalIntegral.integral_add ((intervalIntegrable_sl_rhs₂ lam hl hσ hy hyQ).mono_set hsub)
        (((intervalIntegrable_sl_rhs₁ hl hσ hy hyQ).mono_set hsub).const_mul (c : ℂ)),
      intervalIntegral.integral_const_mul]; ring

end IntegrabilityAndSol

/-! ### Volterra Simplex Identity, Picard Iteration, Existence, Uniqueness, and Entirety -/

private lemma real_integral_mul_add_mul_eq_sub {l : ℝ} {f g f' g' : ℝ → ℝ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hAC (c : ℝ) {u' : ℝ → ℝ} (hu' : IntervalIntegrable u' volume 0 l) :
      AbsolutelyContinuousOnInterval (fun t ↦ c + ∫ s in (0 : ℝ)..t, u' s) 0 x :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hu'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod :=
    AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub (hAC (f 0) hf') (hAC (g 0) hg')
  simp only [intervalIntegral.integral_same, add_zero] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf'.mono_set hsub).ae_hasDerivAt_integral,
    (hg'.mono_set hsub).ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc 0 l := uIcc_of_le hl ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma integral_weight_mul_pow {l : ℝ} {w : ℝ → ℝ} (hl : 0 ≤ l)
    (hw : IntervalIntegrable w volume 0 l) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    (n + 1 : ℝ) * ∫ t in (0 : ℝ)..x, w t * (∫ s in (0 : ℝ)..t, w s) ^ n =
      (∫ s in (0 : ℝ)..x, w s) ^ (n + 1) := by
  let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, w s
  have hΦ_c : ContinuousOn Φ (uIcc 0 l) :=
    intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hg' : IntervalIntegrable (fun t ↦ (n + 1 : ℝ) * (w t * Φ t ^ n)) volume 0 l := by
      simpa only [Pi.pow_apply] using (hw.mul_continuousOn (hΦ_c.pow n)).const_mul (n + 1 : ℝ)
    have hprod := real_integral_mul_add_mul_eq_sub (f := Φ) (g := fun t ↦ Φ t ^ (n + 1)) hl hw
      hg' (fun t _ ↦ by simp [Φ])
      (fun t ht ↦ by rw [intervalIntegral.integral_const_mul, ih ht]; simp [Φ]) hx
    rw [show (fun t ↦ w t * Φ t ^ (n + 1) + Φ t * ((n + 1 : ℝ) * (w t * Φ t ^ n))) =
        fun t ↦ ((n + 1 : ℕ) + 1 : ℝ) * (w t * Φ t ^ (n + 1)) by ext t; push_cast; ring,
      intervalIntegral.integral_const_mul] at hprod
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero] at hprod
    simpa [Φ, pow_succ, mul_comm] using hprod

private def slA₀ (σ : ℝ → ℝ) (t : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((σ t : ℂ) * u.1 + u.2, -((σ t : ℂ) * u.2 + (σ t : ℂ) ^ 2 * u.1))

private def slA₁ (u : ℂ × ℂ) : ℂ × ℂ := (0, -u.1)

private def slStep (σ : ℝ → ℝ) (lam : ℂ) (t : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((σ t : ℂ) * u.1 + u.2, -((σ t : ℂ) * u.2 + ((σ t : ℂ) ^ 2 + lam) * u.1))

private lemma slStep_eq_add (σ : ℝ → ℝ) (lam : ℂ) (t : ℝ) (u : ℂ × ℂ) :
    slStep σ lam t u = slA₀ σ t u + lam • slA₁ u := by ext <;> simp [slStep, slA₀, slA₁]; ring

private lemma slStep_sub (σ : ℝ → ℝ) (lam : ℂ) (t : ℝ) (u v : ℂ × ℂ) :
    slStep σ lam t u - slStep σ lam t v = slStep σ lam t (u - v) := by
  ext <;> simp [slStep] <;> ring

private lemma norm_slStep_le (σ : ℝ → ℝ) {lam : ℂ} {R : ℝ} (hlam : ‖lam‖ ≤ R) (t : ℝ)
    (u : ℂ × ℂ) : ‖slStep σ lam t u‖ ≤ (1 + |σ t| + (σ t) ^ 2 + R) * ‖u‖ := by
  rw [Prod.norm_def, max_le_iff]
  have h1 : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have h2 : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  have hσ_abs : ‖(σ t : ℂ)‖ = |σ t| := Complex.norm_real (σ t)
  have hσ_sq : ‖(σ t : ℂ) ^ 2‖ = (σ t) ^ 2 := by rw [norm_pow, hσ_abs, sq_abs]
  have hR : 0 ≤ R := (norm_nonneg lam).trans hlam
  have htri : ‖(σ t : ℂ) ^ 2 + lam‖ ≤ (σ t) ^ 2 + R :=
    (norm_add_le _ _).trans (by rw [hσ_sq]; linarith)
  constructor
  · calc ‖(σ t : ℂ) * u.1 + u.2‖ ≤ |σ t| * ‖u.1‖ + ‖u.2‖ := by
          simpa [norm_mul, hσ_abs] using norm_add_le ((σ t : ℂ) * u.1) u.2
      _ ≤ |σ t| * ‖u‖ + ‖u‖ := by gcongr
      _ ≤ (1 + |σ t| + (σ t) ^ 2 + R) * ‖u‖ := by nlinarith [norm_nonneg u, sq_nonneg (σ t)]
  · dsimp only [slStep]; rw [norm_neg]
    calc ‖(σ t : ℂ) * u.2 + ((σ t : ℂ) ^ 2 + lam) * u.1‖
        ≤ ‖(σ t : ℂ) * u.2‖ + ‖((σ t : ℂ) ^ 2 + lam) * u.1‖ := norm_add_le _ _
      _ = |σ t| * ‖u.2‖ + ‖(σ t : ℂ) ^ 2 + lam‖ * ‖u.1‖ := by rw [norm_mul, norm_mul, hσ_abs]
      _ ≤ |σ t| * ‖u‖ + ((σ t) ^ 2 + R) * ‖u‖ := by gcongr
      _ ≤ (1 + |σ t| + (σ t) ^ 2 + R) * ‖u‖ := by nlinarith [norm_nonneg u]

private noncomputable def picardCoeff (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) : ℕ → ℕ → ℝ → ℂ × ℂ
  | 0, k, _ => if k = 0 then (y₀, yQ₀) else 0
  | n + 1, k, x =>
    (if k = 0 then (y₀, yQ₀) else 0) +
      ∫ t in (0 : ℝ)..x, (slA₀ σ t (picardCoeff σ y₀ yQ₀ n k t) +
        if 0 < k then slA₁ (picardCoeff σ y₀ yQ₀ n (k - 1) t) else 0)

private noncomputable def picard (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) (n : ℕ) (x : ℝ) (lam : ℂ) : ℂ × ℂ :=
  ∑ k ∈ Finset.range (n + 1), lam ^ k • picardCoeff σ y₀ yQ₀ n k x

private noncomputable def picardLim (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) (x : ℝ) (lam : ℂ) : ℂ × ℂ :=
  (y₀, yQ₀) + ∑' n : ℕ, (picard σ y₀ yQ₀ (n + 1) x lam - picard σ y₀ yQ₀ n x lam)

private lemma picard_at_zero (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) (n : ℕ) (lam : ℂ) :
    picard σ y₀ yQ₀ n 0 lam = (y₀, yQ₀) := by
  have hc : ∀ k, picardCoeff σ y₀ yQ₀ n k 0 = if k = 0 then (y₀, yQ₀) else 0 := fun k ↦ by
    cases n <;> simp [picardCoeff]
  simp only [picard, hc]; rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

private lemma picardLim_zero (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) (lam : ℂ) :
    picardLim σ y₀ yQ₀ 0 lam = (y₀, yQ₀) := by simp [picardLim, picard_at_zero]

private lemma picardCoeff_eq_zero_of_gt (σ : ℝ → ℝ) (y₀ yQ₀ : ℂ) :
    ∀ n k x, n < k → picardCoeff σ y₀ yQ₀ n k x = 0 := by
  intro n; induction n with
  | zero => intro k x hk; simp [picardCoeff, Nat.ne_of_gt hk]
  | succ n ih =>
    intro k x hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : 0 < k := by omega
    simp only [picardCoeff, hk0, hk1, ↓reduceIte, zero_add]
    rw [show (fun t ↦ slA₀ σ t (picardCoeff σ y₀ yQ₀ n k t) +
        slA₁ (picardCoeff σ y₀ yQ₀ n (k - 1) t)) = fun _ ↦ (0 : ℂ × ℂ) by
      ext t <;> rw [ih k t (by omega), ih (k - 1) t (by omega)] <;> simp [slA₀, slA₁],
      intervalIntegral.integral_zero]

section Picard

variable {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
include hl hσ

private lemma intervalIntegrable_weight (R : ℝ) :
    IntervalIntegrable (fun t ↦ 1 + |σ t| + (σ t) ^ 2 + R) volume 0 l :=
  ((intervalIntegrable_const.add (intervalIntegrable_of_memLp_two hl hσ).abs).add
    (intervalIntegrable_sq_of_memLp_two hl hσ)).add intervalIntegrable_const

private lemma intervalIntegrable_slStep (lam : ℂ) {u : ℝ → ℂ × ℂ} (hu : ContinuousOn u (Icc 0 l)) :
    IntervalIntegrable (fun t ↦ slStep σ lam t (u t)) volume 0 l :=
  intervalIntegrable_prodMk
    (intervalIntegrable_sl_rhs₁ hl hσ (continuous_fst.comp_continuousOn hu)
      (continuous_snd.comp_continuousOn hu))
    (intervalIntegrable_sl_rhs₂ lam hl hσ (continuous_fst.comp_continuousOn hu)
      (continuous_snd.comp_continuousOn hu)).neg

private lemma isSturmLiouvilleSol_of_prod_eq {lam : ℂ} {u : ℝ → ℂ × ℂ}
    (hu : ContinuousOn u (Icc 0 l))
    (heq : ∀ x ∈ Icc 0 l, u x = u 0 + ∫ t in (0 : ℝ)..x, slStep σ lam t (u t)) :
    IsSturmLiouvilleSol l σ lam (fun x ↦ (u x).1) (fun x ↦ (u x).2) := by
  refine ⟨hl, continuous_fst.comp_continuousOn hu, continuous_snd.comp_continuousOn hu,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hi := (intervalIntegrable_slStep hl hσ lam hu).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))
    have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.coe_fst'] at hfst
    have h1 := congrArg Prod.fst (heq x hx); simp only [Prod.fst_add] at h1
    dsimp only; rw [h1, ← hfst]; rfl
  · have hi := (intervalIntegrable_slStep hl hσ lam hu).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))
    have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.coe_snd'] at hsnd
    have h2 := congrArg Prod.snd (heq x hx); simp only [Prod.snd_add] at h2
    dsimp only; rw [h2, ← hsnd]; simp only [slStep, intervalIntegral.integral_neg, sub_eq_add_neg]

private lemma norm_integral_slStep_iter_le {R M : ℝ} {lam : ℂ} {v : ℝ → ℂ × ℂ} (hlam : ‖lam‖ ≤ R)
    (hv : ContinuousOn v (Icc 0 l)) (n : ℕ)
    (hvb : ∀ t ∈ Icc 0 l,
      ‖v t‖ ≤ M * (∫ s in (0 : ℝ)..t, (1 + |σ s| + (σ s) ^ 2 + R)) ^ n / (Nat.factorial n : ℝ))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ‖∫ t in (0 : ℝ)..x, slStep σ lam t (v t)‖ ≤
      M * (∫ s in (0 : ℝ)..x, (1 + |σ s| + (σ s) ^ 2 + R)) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ) := by
  let w (t : ℝ) : ℝ := 1 + |σ t| + (σ t) ^ 2 + R
  let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, w s
  have hw_int := intervalIntegrable_weight hl hσ R
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by
    have hR : 0 ≤ R := (norm_nonneg lam).trans hlam
    positivity
  have hΦ_c : ContinuousOn Φ (uIcc 0 l) :=
    intervalIntegral.continuousOn_primitive_interval' hw_int left_mem_uIcc
  have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  calc ‖∫ t in (0 : ℝ)..x, slStep σ lam t (v t)‖
      ≤ ∫ t in (0 : ℝ)..x, ‖slStep σ lam t (v t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (0 : ℝ)..x, w t * (M * Φ t ^ n / (Nat.factorial n : ℝ)) :=
        intervalIntegral.integral_mono_on hx.1
          ((intervalIntegrable_slStep hl hσ lam hv).mono_set hsub).norm
          ((hw_int.mul_continuousOn (((hΦ_c.pow n).const_mul M).div_const _)).mono_set hsub)
          fun t ht ↦ (norm_slStep_le σ hlam t (v t)).trans
            (mul_le_mul_of_nonneg_left (hvb t ⟨ht.1, ht.2.trans hx.2⟩) (hw_nn t))
    _ = M / (Nat.factorial n : ℝ) * ∫ t in (0 : ℝ)..x, w t * Φ t ^ n := by
        rw [show (fun t ↦ w t * (M * Φ t ^ n / (Nat.factorial n : ℝ))) =
            fun t ↦ (M / (Nat.factorial n : ℝ)) * (w t * Φ t ^ n) by ext t; ring,
          intervalIntegral.integral_const_mul]
    _ = M * Φ x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hint_eq : ∫ t in (0 : ℝ)..x, w t * Φ t ^ n = Φ x ^ (n + 1) / (n + 1 : ℝ) :=
          eq_div_of_mul_eq (by positivity)
            (by simpa [mul_comm] using integral_weight_mul_pow hl hw_int n hx)
        rw [hint_eq, hfac, div_mul_div_comm, mul_comm (Nat.factorial n : ℝ)]

private lemma intervalIntegrable_picardStep {u v : ℝ → ℂ × ℂ} (hu : ContinuousOn u (Icc 0 l))
    (hv : ContinuousOn v (Icc 0 l)) (k : ℕ) :
    IntervalIntegrable (fun t ↦ slA₀ σ t (u t) + if 0 < k then slA₁ (v t) else 0) volume 0 l := by
  have h1 : IntervalIntegrable (fun t ↦ slA₀ σ t (u t)) volume 0 l := by
    simpa only [slStep, add_zero, slA₀] using intervalIntegrable_slStep hl hσ (0 : ℂ) hu
  have h2 : IntervalIntegrable (fun t ↦ if 0 < k then slA₁ (v t) else 0) volume 0 l := by
    split_ifs
    · exact (continuousOn_const.prodMk
        (continuous_fst.comp_continuousOn hv).neg).intervalIntegrable_of_Icc hl
    · exact intervalIntegrable_const
  exact h1.add h2

private lemma continuousOn_picardCoeff (y₀ yQ₀ : ℂ) :
    ∀ n k, ContinuousOn (picardCoeff σ y₀ yQ₀ n k) (Icc 0 l) := by
  intro n; induction n with
  | zero => intro _; exact continuousOn_const
  | succ n ih =>
    intro k
    exact continuousOn_const.add <| uIcc_of_le hl ▸
      intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_picardStep hl hσ (ih k) (ih (k - 1)) k) left_mem_uIcc

private lemma picard_succ (y₀ yQ₀ : ℂ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    picard σ y₀ yQ₀ (n + 1) x lam =
      (y₀, yQ₀) + ∫ t in (0 : ℝ)..x, slStep σ lam t (picard σ y₀ yQ₀ n t lam) := by
  have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hterm_int : ∀ k ∈ Finset.range (n + 2),
      IntervalIntegrable (fun t ↦ lam ^ k •
        (slA₀ σ t (picardCoeff σ y₀ yQ₀ n k t) +
          if 0 < k then slA₁ (picardCoeff σ y₀ yQ₀ n (k - 1) t) else 0)) volume 0 x :=
    fun k _ ↦ ((intervalIntegrable_picardStep hl hσ (continuousOn_picardCoeff hl hσ y₀ yQ₀ n k)
      (continuousOn_picardCoeff hl hσ y₀ yQ₀ n (k - 1)) k).smul (lam ^ k)).mono_set hsub
  simp only [picard, picardCoeff, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [pow_zero, one_smul, ↓reduceIte]; congr 1
  simp_rw [← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_finsetSum hterm_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [slStep_eq_add]; simp_rw [smul_add, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_range_succ, picardCoeff_eq_zero_of_gt σ y₀ yQ₀ n (n + 1) t (Nat.lt_succ_self n),
      show lam ^ (n + 1) • slA₀ σ t 0 = 0 by simp [slA₀], add_zero]
    ext
    · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, slA₀, smul_eq_mul,
        Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
    · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, slA₀, smul_eq_mul,
        Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_neg, mul_add,
        mul_left_comm]
  · rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, smul_zero, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
    ext
    · simp [slA₁, Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, slA₁, smul_eq_mul,
        mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, pow_succ', mul_assoc]

private lemma continuousOn_picard (y₀ yQ₀ : ℂ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ picard σ y₀ yQ₀ n p.1 p.2) (Icc 0 l ×ˢ univ) :=
  continuousOn_finsetSum (Finset.range (n + 1)) fun k _ ↦
    (continuous_snd.pow k).continuousOn.smul
      ((continuousOn_picardCoeff hl hσ y₀ yQ₀ n k).comp continuous_fst.continuousOn
        (fun _ hp ↦ hp.1))

private lemma continuousOn_picard_space (y₀ yQ₀ : ℂ) (n : ℕ) (lam : ℂ) :
    ContinuousOn (fun t ↦ picard σ y₀ yQ₀ n t lam) (Icc 0 l) :=
  (continuousOn_picard hl hσ y₀ yQ₀ n).comp
    (g := fun p : ℝ × ℂ ↦ picard σ y₀ yQ₀ n p.1 p.2) (f := fun t : ℝ ↦ (t, lam))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨ht, trivial⟩)

private lemma norm_picard_sub_le (y₀ yQ₀ : ℂ) {R : ℝ} :
    ∀ n : ℕ, ∀ x ∈ Icc 0 l, ∀ lam ∈ Metric.closedBall (0 : ℂ) R,
      ‖picard σ y₀ yQ₀ (n + 1) x lam - picard σ y₀ yQ₀ n x lam‖ ≤
        ‖(y₀, yQ₀)‖ * (∫ t in (0 : ℝ)..x, (1 + |σ t| + (σ t) ^ 2 + R)) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ) := by
  intro n; induction n with
  | zero =>
    intro x hx lam hlam
    rw [picard_succ hl hσ y₀ yQ₀ 0 hx lam,
      show picard σ y₀ yQ₀ 0 x lam = (y₀, yQ₀) by simp [picard, picardCoeff], add_sub_cancel_left]
    simpa [picard, picardCoeff] using
      norm_integral_slStep_iter_le (M := ‖(y₀, yQ₀)‖) (v := fun _ ↦ (y₀, yQ₀))
        hl hσ (by simpa using hlam) continuousOn_const 0 (fun _ _ ↦ by simp) hx
  | succ n ih =>
    intro x hx lam hlam
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    have hc₁ := continuousOn_picard_space hl hσ y₀ yQ₀ (n + 1) lam
    have hc₀ := continuousOn_picard_space hl hσ y₀ yQ₀ n lam
    rw [picard_succ hl hσ y₀ yQ₀ (n + 1) hx lam, picard_succ hl hσ y₀ yQ₀ n hx lam,
      add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((intervalIntegrable_slStep hl hσ lam hc₁).mono_set hsub)
        ((intervalIntegrable_slStep hl hσ lam hc₀).mono_set hsub)]
    simp_rw [slStep_sub]
    exact norm_integral_slStep_iter_le hl hσ (by simpa using hlam) (hc₁.sub hc₀) (n + 1)
      (fun t ht ↦ ih t ht lam hlam) hx

private lemma tendstoUniformlyOn_picard (y₀ yQ₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n (p : ℝ × ℂ) ↦ picard σ y₀ yQ₀ n p.1 p.2)
      (fun p : ℝ × ℂ ↦ picardLim σ y₀ yQ₀ p.1 p.2) atTop
      (Icc 0 l ×ˢ Metric.closedBall (0 : ℂ) R) := by
  let w (t : ℝ) : ℝ := 1 + |σ t| + (σ t) ^ 2 + R
  let C : ℝ := ∫ t in (0 : ℝ)..l, w t
  have hw_int := intervalIntegrable_weight hl hσ R
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by positivity
  have hΦ_le : ∀ x ∈ Icc 0 l, 0 ≤ ∫ t in (0 : ℝ)..x, w t ∧ ∫ t in (0 : ℝ)..x, w t ≤ C := by
    intro x hx
    refine ⟨intervalIntegral.integral_nonneg hx.1 (fun t _ ↦ hw_nn t), ?_⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)))
      (hw_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hx)))
    linarith [intervalIntegral.integral_nonneg (μ := volume) hx.2 (fun t _ ↦ hw_nn t)]
  have hsum : Summable (fun n : ℕ ↦ ‖(y₀, yQ₀)‖ * C ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
    simpa only [mul_div_assoc] using
      (summable_nat_add_iff 1).mpr ((Real.summable_pow_div_factorial C).mul_left ‖(y₀, yQ₀)‖)
  have htsum := tendstoUniformlyOn_tsum_nat (s := Icc 0 l ×ˢ Metric.closedBall (0 : ℂ) R)
    (f := fun n (p : ℝ × ℂ) ↦ picard σ y₀ yQ₀ (n + 1) p.1 p.2 - picard σ y₀ yQ₀ n p.1 p.2)
    hsum fun n p hp ↦ by
      have ⟨h0, hle⟩ := hΦ_le p.1 hp.1
      exact (norm_picard_sub_le hl hσ y₀ yQ₀ n p.1 hp.1 p.2 hp.2).trans <|
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h0 hle _) (norm_nonneg _)) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro ε hε; filter_upwards [htsum ε hε] with N hN p hp
  have htel : ∑ n ∈ Finset.range N,
      (picard σ y₀ yQ₀ (n + 1) p.1 p.2 - picard σ y₀ yQ₀ n p.1 p.2) =
      picard σ y₀ yQ₀ N p.1 p.2 - (y₀, yQ₀) := by
    simpa [picard, picardCoeff] using Finset.sum_range_sub (fun n ↦ picard σ y₀ yQ₀ n p.1 p.2) N
  have hdist := hN p hp
  rw [htel, dist_eq_norm] at hdist; rw [picardLim, dist_eq_norm]; convert hdist using 2; abel

private lemma continuousOn_picardLim (y₀ yQ₀ : ℂ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ picardLim σ y₀ yQ₀ p.1 p.2) (Icc 0 l ×ˢ univ) := by
  intro p hp; let R : ℝ := ‖p.2‖ + 1
  have hcb : ContinuousOn (fun q : ℝ × ℂ ↦ picardLim σ y₀ yQ₀ q.1 q.2)
      (Icc 0 l ×ˢ Metric.closedBall (0 : ℂ) R) :=
    (tendstoUniformlyOn_picard hl hσ y₀ yQ₀ (by positivity)).continuousOn <|
      Frequently.of_forall fun n ↦
        (continuousOn_picard hl hσ y₀ yQ₀ n).mono (Set.prod_mono Subset.rfl (subset_univ _))
  exact (hcb p ⟨hp.1, by simp [R]⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨univ ×ˢ Metric.ball (0 : ℂ) R, isOpen_univ.prod Metric.isOpen_ball, ⟨trivial, by simp [R]⟩,
      fun _ ⟨⟨_, hq2⟩, ⟨hq1, _⟩⟩ ↦ ⟨hq1, Metric.ball_subset_closedBall hq2⟩⟩

private lemma isSturmLiouvilleSol_picardLim (y₀ yQ₀ : ℂ) (lam : ℂ) :
    IsSturmLiouvilleSol l σ lam
      (fun x ↦ (picardLim σ y₀ yQ₀ x lam).1) (fun x ↦ (picardLim σ y₀ yQ₀ x lam).2) := by
  have hcont : ContinuousOn (fun x ↦ picardLim σ y₀ yQ₀ x lam) (Icc 0 l) :=
    (continuousOn_picardLim hl hσ y₀ yQ₀).comp
      (g := fun p : ℝ × ℂ ↦ picardLim σ y₀ yQ₀ p.1 p.2) (f := fun x : ℝ ↦ (x, lam))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx ↦ ⟨hx, trivial⟩)
  refine isSturmLiouvilleSol_of_prod_eq hl hσ hcont fun x hx ↦ ?_
  rw [picardLim_zero]; have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hunif := tendstoUniformlyOn_picard hl hσ y₀ yQ₀ (norm_nonneg lam)
  have hlam_mem : lam ∈ Metric.closedBall (0 : ℂ) ‖lam‖ := by simp
  have h1' : Tendsto
      (fun n ↦ (y₀, yQ₀) + ∫ t in (0 : ℝ)..x, slStep σ lam t (picard σ y₀ yQ₀ n t lam))
      atTop (𝓝 (picardLim σ y₀ yQ₀ x lam)) :=
    ((hunif.tendsto_at (x := (x, lam)) ⟨hx, hlam_mem⟩).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ picard_succ hl hσ y₀ yQ₀ n hx lam
  let w (t : ℝ) : ℝ := 1 + |σ t| + (σ t) ^ 2 + ‖lam‖
  have hC : 0 ≤ ∫ t in (0 : ℝ)..x, w t :=
    intervalIntegral.integral_nonneg hx.1 (fun _ _ ↦ by positivity)
  refine tendsto_nhds_unique h1' (Tendsto.const_add _ (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_))
  let δ : ℝ := ε / ((∫ t in (0 : ℝ)..x, w t) + 1)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ (div_pos hε (by linarith)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hc_n := continuousOn_picard_space hl hσ y₀ yQ₀ n lam
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((intervalIntegrable_slStep hl hσ lam hc_n).mono_set hsub)
    ((intervalIntegrable_slStep hl hσ lam hcont).mono_set hsub)]
  simp_rw [slStep_sub]
  calc ‖∫ t in (0 : ℝ)..x, slStep σ lam t (picard σ y₀ yQ₀ n t lam - picardLim σ y₀ yQ₀ t lam)‖
      ≤ ∫ t in (0 : ℝ)..x, ‖slStep σ lam t (picard σ y₀ yQ₀ n t lam - picardLim σ y₀ yQ₀ t lam)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (0 : ℝ)..x, w t * δ :=
        intervalIntegral.integral_mono_on hx.1
          ((intervalIntegrable_slStep hl hσ lam (hc_n.sub hcont)).mono_set hsub).norm
          (((intervalIntegrable_weight hl hσ ‖lam‖).mul_const δ).mono_set hsub) fun t ht ↦ by
            have hd := hN n hn (t, lam) ⟨⟨ht.1, ht.2.trans hx.2⟩, hlam_mem⟩
            rw [dist_comm, dist_eq_norm] at hd
            exact (norm_slStep_le σ le_rfl t _).trans
              (mul_le_mul_of_nonneg_left hd.le (by positivity))
    _ = (∫ t in (0 : ℝ)..x, w t) * δ := intervalIntegral.integral_mul_const _ _
    _ < ε := by dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private lemma differentiable_picardLim_comp (y₀ yQ₀ : ℂ) (L : ℂ × ℂ →L[ℂ] ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 l) : Differentiable ℂ (fun lam ↦ L (picardLim σ y₀ yQ₀ x lam)) := by
  intro lam; let R : ℝ := ‖lam‖ + 1
  have hunif := tendstoUniformlyOn_picard hl hσ y₀ yQ₀ (R := R) (by positivity)
  have hunif_L : TendstoUniformlyOn (fun n z ↦ L (picard σ y₀ yQ₀ n x z))
      (fun z ↦ L (picardLim σ y₀ yQ₀ x z)) atTop (Metric.ball (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε; have hL : 0 < ‖L‖ + 1 := by positivity
    filter_upwards [hunif (ε / (‖L‖ + 1)) (div_pos hε hL)] with n hn z hz
    have hd := hn (x, z) ⟨hx, Metric.ball_subset_closedBall hz⟩
    rw [dist_eq_norm] at hd; rw [dist_eq_norm, ← map_sub]
    calc ‖L (picardLim σ y₀ yQ₀ x z - picard σ y₀ yQ₀ n x z)‖
        ≤ (‖L‖ + 1) * ‖picardLim σ y₀ yQ₀ x z - picard σ y₀ yQ₀ n x z‖ :=
          (L.le_opNorm _).trans (by gcongr; linarith)
      _ < ε := by rw [← mul_div_cancel₀ ε hL.ne']; gcongr
  have hdiff (n : ℕ) : Differentiable ℂ (fun z ↦ L (picard σ y₀ yQ₀ n x z)) := by
    rw [show (fun z ↦ L (picard σ y₀ yQ₀ n x z)) =
        fun z ↦ ∑ k ∈ Finset.range (n + 1), z ^ k * L (picardCoeff σ y₀ yQ₀ n k x) by
      ext z; simp [picard, map_sum, map_smul, smul_eq_mul]]
    exact Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow k).mul_const _
  exact (hunif_L.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ (hdiff n).differentiableOn)
    Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

end Picard

/-- Uniqueness of Carathéodory Sturm–Liouville solutions with prescribed initial data at `0`. -/
theorem eq_of_isSturmLiouvilleSol {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y₁ yQ₁ y₂ yQ₂ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (h₁ : IsSturmLiouvilleSol l σ lam y₁ yQ₁) (h₂ : IsSturmLiouvilleSol l σ lam y₂ yQ₂)
    (hy0 : y₁ 0 = y₂ 0) (hyQ0 : yQ₁ 0 = yQ₂ 0) :
    ∀ x ∈ Icc 0 l, y₁ x = y₂ x ∧ yQ₁ x = yQ₂ x := by
  rcases h₁.sub hσ h₂ with ⟨hl, hy, hyQ, heq, heqQ⟩
  let u (t : ℝ) : ℂ × ℂ := (y₁ t - y₂ t, yQ₁ t - yQ₂ t)
  have hu_c : ContinuousOn u (Icc 0 l) := hy.prodMk hyQ
  have hu_eq : ∀ x ∈ Icc 0 l, u x = ∫ t in (0 : ℝ)..x, slStep σ lam t (u t) := fun x hx ↦ by
    have hi := (intervalIntegrable_slStep hl hσ lam hu_c).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx))
    have h1 := heq x hx; have h2 := heqQ x hx
    simp only [Pi.sub_apply, hy0, hyQ0, sub_self, zero_add, zero_sub] at h1 h2
    ext
    · exact h1.trans (by simpa [u, slStep] using
        (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi)
    · dsimp only [u]; rw [h2, ← intervalIntegral.integral_neg]
      simpa [u, slStep] using (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  let M' : ℝ := max M 0
  have hbound : ∀ n : ℕ, ∀ x ∈ Icc 0 l,
      ‖u x‖ ≤ M' * (∫ s in (0 : ℝ)..x, (1 + |σ s| + (σ s) ^ 2 + ‖lam‖)) ^ n /
        (Nat.factorial n : ℝ) := by
    intro n; induction n with
    | zero => intro x hx; simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one] using (hM x hx).trans (le_max_left M 0)
    | succ n ih =>
      intro x hx; rw [hu_eq x hx]
      exact norm_integral_slStep_iter_le hl hσ le_rfl hu_c n ih hx
  intro x hx
  have htend : Tendsto
      (fun n : ℕ ↦ M' * (∫ s in (0 : ℝ)..x, (1 + |σ s| + (σ s) ^ 2 + ‖lam‖)) ^ n /
        (Nat.factorial n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using (Real.summable_pow_div_factorial
      (∫ s in (0 : ℝ)..x, (1 + |σ s| + (σ s) ^ 2 + ‖lam‖))).tendsto_atTop_zero.const_mul M'
  have hu0 : u x = 0 := norm_le_zero_iff.mp (ge_of_tendsto' htend (fun n ↦ hbound n x hx))
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hu0), sub_eq_zero.mp (congrArg Prod.snd hu0)⟩

/-- Global existence and uniqueness of Carathéodory Sturm–Liouville solutions on `[0, l]`
for every `σ ∈ L²(0, l)`, `lam ∈ ℂ`, and initial data `(y₀, yQ₀) ∈ ℂ²`. -/
theorem existsUnique_isSturmLiouvilleSol {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam y₀ yQ₀ : ℂ) :
    ∃ y yQ : ℝ → ℂ, IsSturmLiouvilleSol l σ lam y yQ ∧ y 0 = y₀ ∧ yQ 0 = yQ₀ ∧
      ∀ y' yQ' : ℝ → ℂ, IsSturmLiouvilleSol l σ lam y' yQ' → y' 0 = y₀ → yQ' 0 = yQ₀ →
        ∀ x ∈ Icc 0 l, y' x = y x ∧ yQ' x = yQ x :=
  ⟨fun x ↦ (picardLim σ y₀ yQ₀ x lam).1, fun x ↦ (picardLim σ y₀ yQ₀ x lam).2,
    isSturmLiouvilleSol_picardLim hl hσ y₀ yQ₀ lam,
    by simp [picardLim_zero], by simp [picardLim_zero],
    fun _ _ h' hy' hyQ' ↦ eq_of_isSturmLiouvilleSol hσ h'
      (isSturmLiouvilleSol_picardLim hl hσ y₀ yQ₀ lam)
      (by simp [hy', picardLim_zero]) (by simp [hyQ', picardLim_zero])⟩

/-! ### Canonical Fundamental Solutions `C(x, λ)` and `S(x, λ)` -/

private lemma indicator_Ioc_ae_eq_self (l : ℝ) (σ : ℝ → ℝ) :
    Set.indicator (Ioc 0 l) σ =ᵐ[volume.restrict (Ioc 0 l)] σ :=
  (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun _ ht ↦ Set.indicator_of_mem ht σ)

private lemma memLp_indicator_Ioc {l : ℝ} {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    MemLp (Set.indicator (Ioc 0 l) σ) 2 (volume.restrict (Ioc 0 l)) :=
  hσ.ae_eq (indicator_Ioc_ae_eq_self l σ).symm

/-- Canonical cosine-type fundamental solution `C(x, lam)` with `C(0, lam) = 1` and
`C^[1](0, lam) = 0`. -/
noncomputable def fundC (l : ℝ) (σ : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  (picardLim (Set.indicator (Ioc 0 l) σ) 1 0 x lam).1

/-- Savchuk–Shkalikov quasi-derivative `C^[1](x, lam)` of `fundC`. -/
noncomputable def fundCQuasi (l : ℝ) (σ : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  (picardLim (Set.indicator (Ioc 0 l) σ) 1 0 x lam).2

/-- Canonical sine-type fundamental solution `S(x, lam)` with `S(0, lam) = 0` and
`S^[1](0, lam) = 1`. -/
noncomputable def fundS (l : ℝ) (σ : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  (picardLim (Set.indicator (Ioc 0 l) σ) 0 1 x lam).1

/-- Savchuk–Shkalikov quasi-derivative `S^[1](x, lam)` of `fundS`. -/
noncomputable def fundSQuasi (l : ℝ) (σ : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  (picardLim (Set.indicator (Ioc 0 l) σ) 0 1 x lam).2

@[simp, grind =]
theorem fundC_zero (l : ℝ) (σ : ℝ → ℝ) (lam : ℂ) : fundC l σ 0 lam = 1 := by
  simp [fundC, picardLim_zero]

@[simp, grind =]
theorem fundCQuasi_zero (l : ℝ) (σ : ℝ → ℝ) (lam : ℂ) : fundCQuasi l σ 0 lam = 0 := by
  simp [fundCQuasi, picardLim_zero]

@[simp, grind =]
theorem fundS_zero (l : ℝ) (σ : ℝ → ℝ) (lam : ℂ) : fundS l σ 0 lam = 0 := by
  simp [fundS, picardLim_zero]

@[simp, grind =]
theorem fundSQuasi_zero (l : ℝ) (σ : ℝ → ℝ) (lam : ℂ) : fundSQuasi l σ 0 lam = 1 := by
  simp [fundSQuasi, picardLim_zero]

section FundamentalProperties

variable {l : ℝ} {σ : ℝ → ℝ}

private lemma picardLim_indicator_congr_ae {σ₁ σ₂ : ℝ → ℝ} (y₀ yQ₀ : ℂ)
    (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂) (x : ℝ) (lam : ℂ) :
    picardLim (Set.indicator (Ioc 0 l) σ₁) y₀ yQ₀ x lam =
      picardLim (Set.indicator (Ioc 0 l) σ₂) y₀ yQ₀ x lam := by
  have hae : Set.indicator (Ioc 0 l) σ₁ =ᵐ[volume] Set.indicator (Ioc 0 l) σ₂ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hσ] with t ht
    by_cases hmem : t ∈ Ioc 0 l <;> simp [hmem, ht]
  have hc : ∀ n k t, picardCoeff (Set.indicator (Ioc 0 l) σ₁) y₀ yQ₀ n k t =
      picardCoeff (Set.indicator (Ioc 0 l) σ₂) y₀ yQ₀ n k t := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k t; simp only [picardCoeff]; congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with s hs _; rw [ih k s, ih (k - 1) s, slA₀, slA₀, hs]
  have hp (n : ℕ) : picard (Set.indicator (Ioc 0 l) σ₁) y₀ yQ₀ n x lam =
      picard (Set.indicator (Ioc 0 l) σ₂) y₀ yQ₀ n x lam :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hc n k x]
  simp only [picardLim]
  exact congrArg _ (tsum_congr fun n ↦ by rw [hp (n + 1), hp n])

/-- `fundC` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem fundC_eq_of_ae_eq {σ₁ σ₂ : ℝ → ℝ} (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂)
    (x : ℝ) (lam : ℂ) : fundC l σ₁ x lam = fundC l σ₂ x lam :=
  congrArg Prod.fst (picardLim_indicator_congr_ae 1 0 hσ x lam)

/-- `fundCQuasi` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem fundCQuasi_eq_of_ae_eq {σ₁ σ₂ : ℝ → ℝ} (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂)
    (x : ℝ) (lam : ℂ) : fundCQuasi l σ₁ x lam = fundCQuasi l σ₂ x lam :=
  congrArg Prod.snd (picardLim_indicator_congr_ae 1 0 hσ x lam)

/-- `fundS` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem fundS_eq_of_ae_eq {σ₁ σ₂ : ℝ → ℝ} (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂)
    (x : ℝ) (lam : ℂ) : fundS l σ₁ x lam = fundS l σ₂ x lam :=
  congrArg Prod.fst (picardLim_indicator_congr_ae 0 1 hσ x lam)

/-- `fundSQuasi` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem fundSQuasi_eq_of_ae_eq {σ₁ σ₂ : ℝ → ℝ} (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂)
    (x : ℝ) (lam : ℂ) : fundSQuasi l σ₁ x lam = fundSQuasi l σ₂ x lam :=
  congrArg Prod.snd (picardLim_indicator_congr_ae 0 1 hσ x lam)

section WithRegularity

variable (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
include hl hσ

/-- `(fundC, fundCQuasi)` is a Carathéodory Sturm–Liouville solution on `[0, l]`. -/
theorem isSturmLiouvilleSol_fundC (lam : ℂ) :
    IsSturmLiouvilleSol l σ lam (fun x ↦ fundC l σ x lam) (fun x ↦ fundCQuasi l σ x lam) :=
  (isSturmLiouvilleSol_picardLim hl (memLp_indicator_Ioc hσ) 1 0 lam).congr_ae
    (indicator_Ioc_ae_eq_self l σ)

/-- `(fundS, fundSQuasi)` is a Carathéodory Sturm–Liouville solution on `[0, l]`. -/
theorem isSturmLiouvilleSol_fundS (lam : ℂ) :
    IsSturmLiouvilleSol l σ lam (fun x ↦ fundS l σ x lam) (fun x ↦ fundSQuasi l σ x lam) :=
  (isSturmLiouvilleSol_picardLim hl (memLp_indicator_Ioc hσ) 0 1 lam).congr_ae
    (indicator_Ioc_ae_eq_self l σ)

private lemma fundC_conj_pair {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundC l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundC l σ x lam) ∧
      fundCQuasi l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundCQuasi l σ x lam) :=
  eq_of_isSturmLiouvilleSol hσ (isSturmLiouvilleSol_fundC hl hσ (starRingEnd ℂ lam))
    (isSturmLiouvilleSol_fundC hl hσ lam).conj (by simp) (by simp) x hx

private lemma fundS_conj_pair {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundS l σ x lam) ∧
      fundSQuasi l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundSQuasi l σ x lam) :=
  eq_of_isSturmLiouvilleSol hσ (isSturmLiouvilleSol_fundS hl hσ (starRingEnd ℂ lam))
    (isSturmLiouvilleSol_fundS hl hσ lam).conj (by simp) (by simp) x hx

/-- `fundC` commutes with complex conjugation of `lam`. -/
theorem fundC_conj {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundC l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundC l σ x lam) :=
  (fundC_conj_pair hl hσ hx lam).1

/-- `fundCQuasi` commutes with complex conjugation of `lam`. -/
theorem fundCQuasi_conj {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundCQuasi l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundCQuasi l σ x lam) :=
  (fundC_conj_pair hl hσ hx lam).2

/-- `fundS` commutes with complex conjugation of `lam`. -/
theorem fundS_conj {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundS l σ x lam) :=
  (fundS_conj_pair hl hσ hx lam).1

/-- `fundSQuasi` commutes with complex conjugation of `lam`. -/
theorem fundSQuasi_conj {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundSQuasi l σ x (starRingEnd ℂ lam) = starRingEnd ℂ (fundSQuasi l σ x lam) :=
  (fundS_conj_pair hl hσ hx lam).2

/-- `fundC` is real-valued for real spectral parameters. -/
theorem fundC_im_eq_zero {x : ℝ} (hx : x ∈ Icc 0 l) (r : ℝ) : (fundC l σ x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (fundC_conj hl hσ hx (r : ℂ)).symm)

/-- `fundCQuasi` is real-valued for real spectral parameters. -/
theorem fundCQuasi_im_eq_zero {x : ℝ} (hx : x ∈ Icc 0 l) (r : ℝ) :
    (fundCQuasi l σ x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (fundCQuasi_conj hl hσ hx (r : ℂ)).symm)

/-- `fundS` is real-valued for real spectral parameters. -/
theorem fundS_im_eq_zero {x : ℝ} (hx : x ∈ Icc 0 l) (r : ℝ) : (fundS l σ x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (fundS_conj hl hσ hx (r : ℂ)).symm)

/-- `fundSQuasi` is real-valued for real spectral parameters. -/
theorem fundSQuasi_im_eq_zero {x : ℝ} (hx : x ∈ Icc 0 l) (r : ℝ) :
    (fundSQuasi l σ x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (fundSQuasi_conj hl hσ hx (r : ℂ)).symm)

/-- For every `x ∈ [0, l]`, `lam ↦ fundC l σ x lam` is entire on `ℂ`. -/
theorem differentiable_fundC {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun lam ↦ fundC l σ x lam) :=
  differentiable_picardLim_comp hl (memLp_indicator_Ioc hσ) 1 0 (ContinuousLinearMap.fst ℂ ℂ ℂ) hx

/-- For every `x ∈ [0, l]`, `lam ↦ fundCQuasi l σ x lam` is entire on `ℂ`. -/
theorem differentiable_fundCQuasi {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun lam ↦ fundCQuasi l σ x lam) :=
  differentiable_picardLim_comp hl (memLp_indicator_Ioc hσ) 1 0 (ContinuousLinearMap.snd ℂ ℂ ℂ) hx

/-- For every `x ∈ [0, l]`, `lam ↦ fundS l σ x lam` is entire on `ℂ`. -/
theorem differentiable_fundS {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun lam ↦ fundS l σ x lam) :=
  differentiable_picardLim_comp hl (memLp_indicator_Ioc hσ) 0 1 (ContinuousLinearMap.fst ℂ ℂ ℂ) hx

/-- For every `x ∈ [0, l]`, `lam ↦ fundSQuasi l σ x lam` is entire on `ℂ`. -/
theorem differentiable_fundSQuasi {x : ℝ} (hx : x ∈ Icc 0 l) :
    Differentiable ℂ (fun lam ↦ fundSQuasi l σ x lam) :=
  differentiable_picardLim_comp hl (memLp_indicator_Ioc hσ) 0 1 (ContinuousLinearMap.snd ℂ ℂ ℂ) hx

/-- `(x, lam) ↦ fundS l σ x lam` is jointly continuous on `[0, l] × ℂ`. -/
theorem continuousOn_fundS : ContinuousOn (fun p : ℝ × ℂ ↦ fundS l σ p.1 p.2) (Icc 0 l ×ˢ univ) :=
  continuous_fst.comp_continuousOn (continuousOn_picardLim hl (memLp_indicator_Ioc hσ) 0 1)

/-- `(x, lam) ↦ fundSQuasi l σ x lam` is jointly continuous on `[0, l] × ℂ`. -/
theorem continuousOn_fundSQuasi :
    ContinuousOn (fun p : ℝ × ℂ ↦ fundSQuasi l σ p.1 p.2) (Icc 0 l ×ˢ univ) :=
  continuous_snd.comp_continuousOn (continuousOn_picardLim hl (memLp_indicator_Ioc hσ) 0 1)

/-- `(x, lam) ↦ fundC l σ x lam` is jointly continuous on `[0, l] × ℂ`. -/
theorem continuousOn_fundC : ContinuousOn (fun p : ℝ × ℂ ↦ fundC l σ p.1 p.2) (Icc 0 l ×ˢ univ) :=
  continuous_fst.comp_continuousOn (continuousOn_picardLim hl (memLp_indicator_Ioc hσ) 1 0)

/-- `(x, lam) ↦ fundCQuasi l σ x lam` is jointly continuous on `[0, l] × ℂ`. -/
theorem continuousOn_fundCQuasi :
    ContinuousOn (fun p : ℝ × ℂ ↦ fundCQuasi l σ p.1 p.2) (Icc 0 l ×ˢ univ) :=
  continuous_snd.comp_continuousOn (continuousOn_picardLim hl (memLp_indicator_Ioc hσ) 1 0)

omit hl hσ in
private lemma tendstoUniformlyOn_of_joint_continuousOn {F : ℝ → ℂ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℂ ↦ F p.1 p.2) (Icc 0 l ×ˢ univ)) (ν : ℂ) :
    TendstoUniformlyOn (fun lam t ↦ F t lam) (fun t ↦ F t ν) (𝓝 ν) (Icc 0 l) := by
  have huc := (isCompact_Icc.prod (isCompact_closedBall ν 1)).uniformContinuousOn_of_continuous <|
    hF.mono (Set.prod_mono Subset.rfl (subset_univ _))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds ν (lt_min hδ zero_lt_one)] with lam hlam t ht
  have hcb : lam ∈ Metric.closedBall ν 1 :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hlam).le.trans (min_le_right _ _))
  refine hucδ (t, ν) ⟨ht, Metric.mem_closedBall_self zero_le_one⟩ (t, lam) ⟨ht, hcb⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [Metric.mem_ball, dist_comm] at hlam; exact hlam.trans_le (min_le_left _ _)

/-- As `lam → ν`, the spatial profiles `t ↦ fundS l σ t lam` converge uniformly on `[0, l]`. -/
theorem tendstoUniformlyOn_fundS (ν : ℂ) :
    TendstoUniformlyOn (fun lam t ↦ fundS l σ t lam) (fun t ↦ fundS l σ t ν) (𝓝 ν) (Icc 0 l) :=
  tendstoUniformlyOn_of_joint_continuousOn (continuousOn_fundS hl hσ) ν

/-- As `lam → ν`, the spatial profiles `t ↦ fundC l σ t lam` converge uniformly on `[0, l]`. -/
theorem tendstoUniformlyOn_fundC (ν : ℂ) :
    TendstoUniformlyOn (fun lam t ↦ fundC l σ t lam) (fun t ↦ fundC l σ t ν) (𝓝 ν) (Icc 0 l) :=
  tendstoUniformlyOn_of_joint_continuousOn (continuousOn_fundC hl hσ) ν

end WithRegularity

private lemma linear_comb_pair {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    y x = y 0 * fundC l σ x lam + yQ 0 * fundS l σ x lam ∧
      yQ x = y 0 * fundCQuasi l σ x lam + yQ 0 * fundSQuasi l σ x lam :=
  eq_of_isSturmLiouvilleSol hσ h
    (((isSturmLiouvilleSol_fundC h.1 hσ lam).smul (y 0)).add hσ
      ((isSturmLiouvilleSol_fundS h.1 hσ lam).smul (yQ 0))) (by simp) (by simp) x hx

/-- Every Carathéodory solution on `[0, l]` is a linear combination of `fundC` and `fundS`. -/
theorem eq_linear_comb_of_isSturmLiouvilleSol {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ)
    {x : ℝ} (hx : x ∈ Icc 0 l) : y x = y 0 * fundC l σ x lam + yQ 0 * fundS l σ x lam :=
  (linear_comb_pair hσ h hx).1

/-- The quasi-derivative of every Carathéodory solution on `[0, l]` is the linear combination of
`fundCQuasi` and `fundSQuasi`. -/
theorem quasi_eq_linear_comb_of_isSturmLiouvilleSol {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ)
    {x : ℝ} (hx : x ∈ Icc 0 l) : yQ x = y 0 * fundCQuasi l σ x lam + yQ 0 * fundSQuasi l σ x lam :=
  (linear_comb_pair hσ h hx).2

end FundamentalProperties

/-! ### Gauge Invariance under Constant Shifts `σ ↦ σ + c` -/

section GaugeInvariance

variable {l : ℝ} {σ : ℝ → ℝ}

private lemma memLp_add_const (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (c : ℝ) :
    MemLp (fun t ↦ σ t + c) 2 (volume.restrict (Ioc 0 l)) := by
  have hfin := isFiniteMeasure_Ioc l
  exact hσ.add (memLp_const c)

variable (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
include hl hσ

private lemma fundS_add_const_pair (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l (fun t ↦ σ t + c) x lam = fundS l σ x lam ∧
      fundSQuasi l (fun t ↦ σ t + c) x lam = fundSQuasi l σ x lam - (c : ℂ) * fundS l σ x lam :=
  eq_of_isSturmLiouvilleSol (memLp_add_const hσ c)
    (isSturmLiouvilleSol_fundS hl (memLp_add_const hσ c) lam)
    ((isSturmLiouvilleSol_fundS hl hσ lam).add_const hσ c)
    (by simp) (by simp) x hx

private lemma fundC_add_const_pair (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundC l (fun t ↦ σ t + c) x lam = fundC l σ x lam + (c : ℂ) * fundS l σ x lam ∧
      fundCQuasi l (fun t ↦ σ t + c) x lam =
        fundCQuasi l σ x lam + (c : ℂ) * fundSQuasi l σ x lam -
          (c : ℂ) * fundC l σ x lam - (c : ℂ) ^ 2 * fundS l σ x lam := by
  have hsol := (isSturmLiouvilleSol_fundC hl hσ lam).add hσ
    ((isSturmLiouvilleSol_fundS hl hσ lam).smul (c : ℂ))
  have h := eq_of_isSturmLiouvilleSol (memLp_add_const hσ c)
    (isSturmLiouvilleSol_fundC hl (memLp_add_const hσ c) lam)
    (hsol.add_const hσ c) (by simp) (by simp) x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  exact ⟨h.1, by rw [h.2]; ring⟩

/-- Shifting `σ` by a constant leaves `fundS` invariant on `[0, l]`. -/
theorem fundS_add_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l (fun t ↦ σ t + c) x lam = fundS l σ x lam := (fundS_add_const_pair hl hσ c hx lam).1

/-- Shifting `σ` by a constant shifts `fundSQuasi` by `-c * fundS` on `[0, l]`. -/
theorem fundSQuasi_add_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundSQuasi l (fun t ↦ σ t + c) x lam = fundSQuasi l σ x lam - (c : ℂ) * fundS l σ x lam :=
  (fundS_add_const_pair hl hσ c hx lam).2

/-- Shifting `σ` by a constant transforms `fundC` to `fundC + c * fundS` on `[0, l]`. -/
theorem fundC_add_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundC l (fun t ↦ σ t + c) x lam = fundC l σ x lam + (c : ℂ) * fundS l σ x lam :=
  (fundC_add_const_pair hl hσ c hx lam).1

/-- Shifting `σ` by a constant transforms `fundCQuasi` explicitly on `[0, l]`. -/
theorem fundCQuasi_add_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundCQuasi l (fun t ↦ σ t + c) x lam =
      fundCQuasi l σ x lam + (c : ℂ) * fundSQuasi l σ x lam -
        (c : ℂ) * fundC l σ x lam - (c : ℂ) ^ 2 * fundS l σ x lam :=
  (fundC_add_const_pair hl hσ c hx lam).2

end GaugeInvariance

/-! ### Unperturbed Closed Forms (`σ = 0`) and Singular-Potential Witnesses -/

private lemma isSturmLiouvilleSol_zero_of_hasDerivAt {l : ℝ} (hl : 0 ≤ l) {lam : ℂ}
    {y yQ : ℝ → ℂ} (hy : ∀ t, HasDerivAt y (yQ t) t) (hyQ : ∀ t, HasDerivAt yQ (-lam * y t) t)
    (hyc : Continuous y) (hyQc : Continuous yQ) : IsSturmLiouvilleSol l 0 lam y yQ := by
  refine ⟨hl, hyc.continuousOn, hyQc.continuousOn, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hy t)
      (hyQc.intervalIntegrable 0 x)]; ring
  · simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero, zero_add]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := yQ) (f' := fun t ↦ -(lam * y t)) (a := 0) (b := x)
      (fun t _ ↦ by simpa [neg_mul] using hyQ t) ((hyc.const_mul lam).neg.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_neg] at hi; linear_combination -hi

private lemma hasDerivAt_cos_mul (ρ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (ρ * (s : ℂ))) (-ρ * Complex.sin (ρ * (t : ℂ))) t := by
  simpa [Function.comp_def, mul_comm, mul_left_comm] using
    ((Complex.hasDerivAt_cos (ρ * (t : ℂ))).comp (t : ℂ)
      (by simpa using (hasDerivAt_id (t : ℂ)).const_mul ρ)).comp_ofReal

private lemma hasDerivAt_sin_mul (ρ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (ρ * (s : ℂ))) (ρ * Complex.cos (ρ * (t : ℂ))) t := by
  simpa [Function.comp_def, mul_comm] using
    ((Complex.hasDerivAt_sin (ρ * (t : ℂ))).comp (t : ℂ)
      (by simpa using (hasDerivAt_id (t : ℂ)).const_mul ρ)).comp_ofReal

private lemma isSturmLiouvilleSol_zero_cos {l : ℝ} (hl : 0 ≤ l) (ρ : ℂ) :
    IsSturmLiouvilleSol l 0 (ρ ^ 2)
      (fun x ↦ Complex.cos (ρ * (x : ℂ))) (fun x ↦ -ρ * Complex.sin (ρ * (x : ℂ))) :=
  isSturmLiouvilleSol_zero_of_hasDerivAt hl (hasDerivAt_cos_mul ρ)
    (fun t ↦ by convert (hasDerivAt_sin_mul ρ t).const_mul (-ρ) using 1; ring)
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))
    (continuous_const.mul
      (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)))

private lemma isSturmLiouvilleSol_zero_sin {l : ℝ} (hl : 0 ≤ l) {ρ : ℂ} (hρ : ρ ≠ 0) :
    IsSturmLiouvilleSol l 0 (ρ ^ 2)
      (fun x ↦ Complex.sin (ρ * (x : ℂ)) / ρ) (fun x ↦ Complex.cos (ρ * (x : ℂ))) :=
  isSturmLiouvilleSol_zero_of_hasDerivAt hl
    (fun t ↦ by simpa [mul_div_cancel_left₀ _ hρ] using (hasDerivAt_sin_mul ρ t).div_const ρ)
    (fun t ↦ by convert hasDerivAt_cos_mul ρ t using 1; field_simp)
    ((Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).div_const ρ)
    (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma isSturmLiouvilleSol_zero_id {l : ℝ} (hl : 0 ≤ l) :
    IsSturmLiouvilleSol l 0 0 (fun t : ℝ ↦ (t : ℂ)) (fun _ ↦ 1) :=
  isSturmLiouvilleSol_zero_of_hasDerivAt hl
    (fun t ↦ (hasDerivAt_id t).ofReal_comp) (fun t ↦ by simpa using hasDerivAt_const t (1 : ℂ))
    Complex.continuous_ofReal continuous_const

/-- For zero potential, `fundC l 0 x (ρ ^ 2) = cos (ρ x)` on `[0, l]`. -/
theorem fundC_zero_potential {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Icc 0 l) (ρ : ℂ) :
    fundC l 0 x (ρ ^ 2) = Complex.cos (ρ * (x : ℂ)) :=
  (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundC hl MemLp.zero (ρ ^ 2))
    (isSturmLiouvilleSol_zero_cos hl ρ) (by simp) (by simp) x hx).1

/-- For zero potential, `fundCQuasi l 0 x (ρ ^ 2) = -ρ * sin (ρ x)` on `[0, l]`. -/
theorem fundCQuasi_zero_potential {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Icc 0 l) (ρ : ℂ) :
    fundCQuasi l 0 x (ρ ^ 2) = -ρ * Complex.sin (ρ * (x : ℂ)) :=
  (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundC hl MemLp.zero (ρ ^ 2))
    (isSturmLiouvilleSol_zero_cos hl ρ) (by simp) (by simp) x hx).2

/-- For zero potential and `ρ ≠ 0`, `fundS l 0 x (ρ ^ 2) = sin (ρ x) / ρ` on `[0, l]`. -/
theorem fundS_zero_potential {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Icc 0 l) {ρ : ℂ}
    (hρ : ρ ≠ 0) : fundS l 0 x (ρ ^ 2) = Complex.sin (ρ * (x : ℂ)) / ρ :=
  (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundS hl MemLp.zero (ρ ^ 2))
    (isSturmLiouvilleSol_zero_sin hl hρ) (by simp) (by simp) x hx).1

/-- For zero potential and `lam = 0`, `fundS l 0 x 0 = x` on `[0, l]`. -/
theorem fundS_zero_potential_zero {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Icc 0 l) :
    fundS l 0 x 0 = (x : ℂ) :=
  (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundS hl MemLp.zero 0)
    (isSturmLiouvilleSol_zero_id hl) (by simp) (by simp) x hx).1

/-- For zero potential, `fundSQuasi l 0 x (ρ ^ 2) = cos (ρ x)` on `[0, l]`. -/
theorem fundSQuasi_zero_potential {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Icc 0 l) (ρ : ℂ) :
    fundSQuasi l 0 x (ρ ^ 2) = Complex.cos (ρ * (x : ℂ)) := by
  by_cases hρ : ρ = 0
  · subst hρ
    simpa using (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundS hl MemLp.zero 0)
      (isSturmLiouvilleSol_zero_id hl) (by simp) (by simp) x hx).2
  · exact (eq_of_isSturmLiouvilleSol MemLp.zero (isSturmLiouvilleSol_fundS hl MemLp.zero (ρ ^ 2))
      (isSturmLiouvilleSol_zero_sin hl hρ) (by simp) (by simp) x hx).2

/-- Discontinuous singular-potential witness: for any `0 ≤ l` and cutpoint `α ∈ ℝ`, the indicator
step primitive `Set.indicator (Ioc α l) 1` (representing a Dirac mass at `α` when `0 < α < l`)
produces a genuine Carathéodory Sturm–Liouville solution `(fundS, fundSQuasi)` on `[0, l]`. -/
theorem isSturmLiouvilleSol_fundS_indicator {l : ℝ} (hl : 0 ≤ l) (α : ℝ) (lam : ℂ) :
    IsSturmLiouvilleSol l (Set.indicator (Ioc α l) 1) lam
      (fun x ↦ fundS l (Set.indicator (Ioc α l) 1) x lam)
      (fun x ↦ fundSQuasi l (Set.indicator (Ioc α l) 1) x lam) := by
  have hfin := isFiniteMeasure_Ioc l
  have hmem : MemLp (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) 2 (volume.restrict (Ioc 0 l)) :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  exact isSturmLiouvilleSol_fundS hl hmem lam

/-- Negative witness: the constant pair `(1, 1)` is not a Carathéodory Sturm–Liouville solution
for `σ = 0` and `lam = 0` on `[0, 1]`. -/
theorem not_isSturmLiouvilleSol_const_one :
    ¬ IsSturmLiouvilleSol 1 0 0 (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro h
  have h1 := h.eq_add_integral ⟨zero_le_one, le_rfl⟩
  simp [intervalIntegral.integral_const] at h1

/-! ### Dirichlet Eigenvalue Sequences and Norming Constants -/

/-- A sequence `ν : ℕ → ℝ` is the Dirichlet eigenvalue sequence of `σ` on `(0, l)` if `ν` is
strictly increasing and `ν` enumerates all complex zeros of `lam ↦ fundS l σ l lam`. -/
def IsDirichletEigenvalueSeq (l : ℝ) (σ : ℝ → ℝ) (ν : ℕ → ℝ) : Prop :=
  StrictMono ν ∧ ∀ lam : ℂ, fundS l σ l lam = 0 ↔ ∃ n : ℕ, (ν n : ℂ) = lam

@[simp, grind =]
theorem isDirichletEigenvalueSeq_iff {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ} :
    IsDirichletEigenvalueSeq l σ ν ↔
      StrictMono ν ∧ ∀ lam : ℂ, fundS l σ l lam = 0 ↔ ∃ n : ℕ, (ν n : ℂ) = lam := by
  rfl

/-- Strict monotonicity of a Dirichlet eigenvalue sequence `ν`. -/
theorem IsDirichletEigenvalueSeq.strictMono {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ ν) : StrictMono ν := hν.1

/-- Every entry `ν n` of a Dirichlet eigenvalue sequence is a zero of `fundS l σ l`. -/
theorem IsDirichletEigenvalueSeq.apply_eq_zero {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ ν) (n : ℕ) :
    fundS l σ l (ν n) = 0 :=
  (hν.2 (ν n)).mpr ⟨n, rfl⟩

/-- Uniqueness of the strictly increasing Dirichlet eigenvalue sequence on `(0, l)`. -/
theorem IsDirichletEigenvalueSeq.unique {l : ℝ} {σ : ℝ → ℝ} {ν₁ ν₂ : ℕ → ℝ}
    (h₁ : IsDirichletEigenvalueSeq l σ ν₁) (h₂ : IsDirichletEigenvalueSeq l σ ν₂) :
    ν₁ = ν₂ := by
  have hle : ∀ {a b : ℕ → ℝ}, StrictMono a → StrictMono b →
      (∀ n, ∃ m, a n = b m) → ∀ n, b n ≤ a n := by
    intro a b ha hb hsub n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨m, hm⟩ := hsub n
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · linarith [ih m hmn, ha hmn, hm]
      · exact hm.symm.le
      · exact (hb hmn).le.trans hm.symm.le
  funext n
  have h12 : ∀ k, ∃ m, ν₁ k = ν₂ m := fun k ↦ by
    obtain ⟨m, hm⟩ := (h₂.2 (ν₁ k)).mp (h₁.apply_eq_zero k)
    exact ⟨m, Complex.ofReal_injective hm.symm⟩
  have h21 : ∀ k, ∃ m, ν₂ k = ν₁ m := fun k ↦ by
    obtain ⟨m, hm⟩ := (h₁.2 (ν₂ k)).mp (h₂.apply_eq_zero k)
    exact ⟨m, Complex.ofReal_injective hm.symm⟩
  exact le_antisymm (hle h₂.1 h₁.1 h21 n) (hle h₁.1 h₂.1 h12 n)

/-- `IsDirichletEigenvalueSeq` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem IsDirichletEigenvalueSeq.congr_ae {l : ℝ} {σ₁ σ₂ : ℝ → ℝ} {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ₁ ν)
    (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂) :
    IsDirichletEigenvalueSeq l σ₂ ν :=
  ⟨hν.1, fun lam ↦ by rw [← fundS_eq_of_ae_eq hσ l lam]; exact hν.2 lam⟩

/-- Constant additive shifts `σ ↦ σ + c` preserve the Dirichlet eigenvalue sequence on `(0, l)`. -/
theorem IsDirichletEigenvalueSeq.add_const {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ}
    (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (hν : IsDirichletEigenvalueSeq l σ ν) (c : ℝ) :
    IsDirichletEigenvalueSeq l (fun t ↦ σ t + c) ν :=
  ⟨hν.1, fun lam ↦ by
    rw [fundS_add_const hl hσ c ⟨hl, le_rfl⟩ lam]
    exact hν.2 lam⟩

/-- Dirichlet norming constant `β_σ(l, ν) = ∫₀ˡ (Re S_σ(x, ν))² dx` at a real spectral parameter
`ν ∈ ℝ`. -/
noncomputable def dirichletNormingConstant (l : ℝ) (σ : ℝ → ℝ) (ν : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..l, ((fundS l σ x ν).re) ^ 2

theorem dirichletNormingConstant_def (l : ℝ) (σ : ℝ → ℝ) (ν : ℝ) :
    dirichletNormingConstant l σ ν = ∫ x in (0 : ℝ)..l, ((fundS l σ x ν).re) ^ 2 := by
  rfl

@[simp, grind =]
theorem dirichletNormingConstant_zero_left (σ : ℝ → ℝ) (ν : ℝ) :
    dirichletNormingConstant 0 σ ν = 0 := by
  simp [dirichletNormingConstant_def]

/-- Nonnegativity of `dirichletNormingConstant l σ ν` whenever `0 ≤ l`. -/
theorem dirichletNormingConstant_nonneg {l : ℝ} (hl : 0 ≤ l) (σ : ℝ → ℝ) (ν : ℝ) :
    0 ≤ dirichletNormingConstant l σ ν :=
  intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _

/-- `dirichletNormingConstant` depends on `σ` only up to almost-everywhere equality on `(0, l]`. -/
theorem dirichletNormingConstant_eq_of_ae_eq {l : ℝ} {σ₁ σ₂ : ℝ → ℝ}
    (hσ : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂) (ν : ℝ) :
    dirichletNormingConstant l σ₁ ν = dirichletNormingConstant l σ₂ ν := by
  rw [dirichletNormingConstant_def, dirichletNormingConstant_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [fundS_eq_of_ae_eq hσ x ν]

/-- Constant additive shifts `σ ↦ σ + c` preserve `dirichletNormingConstant` on `[0, l]`. -/
theorem dirichletNormingConstant_add_const {l : ℝ} {σ : ℝ → ℝ}
    (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (c ν : ℝ) :
    dirichletNormingConstant l (fun t ↦ σ t + c) ν = dirichletNormingConstant l σ ν := by
  rw [dirichletNormingConstant_def, dirichletNormingConstant_def]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [fundS_add_const hl hσ c (uIcc_of_le hl ▸ hx) ν]

end

end SingularSturmLiouville
