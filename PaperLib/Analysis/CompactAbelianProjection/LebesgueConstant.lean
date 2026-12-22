module

public import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
public import PaperLib.Analysis.CompactAbelianProjection.Weissler
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetric and Analytic Lebesgue Constants and Lozinski–Kharshiladze Polytorus Cube Formulas

This module develops angular Haar integration on `Circle`, canonical character-spectrum embeddings
from `ℤ` and `Fin n → ℤ` into `PontryaginDual Circle` and `PontryaginDual (Fin n → Circle)`, the
classical symmetric and analytic Dirichlet kernels and Lebesgue constants $L_m$ and $L_m^+$ on
`Circle` (identified with the Banach-space projection constants of the corresponding trigonometric
polynomial subspaces via the Berman–Marcinkiewicz–Rudin formula), Fejér's quantitative two-sided
logarithmic bounds and exact $\frac{4}{\pi^2}\log(m + 1)$ asymptotics, and the
Lozinski–Kharshiladze anisotropic and isotropic cube formulas on `Fin n → Circle`.

## Main declarations

- `Circle.measurePreserving_homeomorphCircle'`, `Circle.integral_haarProb_eq_intervalIntegral`,
  `Circle.integral_haarProb_eq_zero_two_pi`, `Circle.integral_haarProb_eq_neg_pi_pi`: angular
  representation of normalized Haar probability integration on `Circle`.
- `PontryaginDual.circleSpectrum`, `PontryaginDual.torusSpectrum`,
  `PontryaginDual.dirichletKernel_circleSpectrum_apply`,
  `PontryaginDual.dirichletKernel_torusSpectrum_apply`,
  `PontryaginDual.relativeProjectionConstant_trigPolySubmodule_circleSpectrum`,
  `PontryaginDual.projectionConstant_trigPolySubmodule_circleSpectrum`,
  `PontryaginDual.relativeProjectionConstant_trigPolySubmodule_torusSpectrum`,
  `PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum`: canonical character-spectrum
  embeddings on `Circle` and `Fin n → Circle` and projection-constant formulas.
- `Circle.symDirichletKernel`, `Circle.analyticDirichletKernel`, `Circle.lebesgueConst`,
  `Circle.analyticLebesgueConst`, `Circle.lebesgueConst_eq_integral_neg_pi_pi`,
  `Circle.lebesgueConst_eq_integral`, `PontryaginDual.projectionConstant_symCircle`,
  `PontryaginDual.projectionConstant_analyticCircle`: symmetric and analytic Dirichlet kernels,
  Lebesgue constants, sine-quotient integral representations, and projection-constant bridges.
- `Circle.analyticDirichletKernel_two_mul`, `Circle.analyticLebesgueConst_two_mul`,
  `Circle.abs_analyticLebesgueConst_two_mul_add_one_sub_le`,
  `Circle.abs_analyticLebesgueConst_sub_lebesgueConst_div_two_le`: exact even-degree identity
  $L_{2m}^+ = L_m$ and odd-degree discrepancy bound $|L_{2m+1}^+ - L_m| \le 1$.
- `Circle.lebesgueConst_gt_four_div_pi_sq_mul_log`,
  `Circle.lebesgueConst_gt_four_div_pi_sq_mul_one_add_log`,
  `Circle.lebesgueConst_le_three_add_four_div_pi_sq_mul_log`,
  `Circle.abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le`,
  `Circle.isBounded_range_analyticLebesgueConst_sub_log`,
  `Circle.analyticLebesgueConst_two_mul_sub_log_gt`,
  `Circle.analyticLebesgueConst_two_mul_sub_log_pos`,
  `Circle.not_tendsto_analyticLebesgueConst_sub_log_zero`: Fejér's quantitative two-sided bounds and
  non-convergence of $L_m^+ - \frac{4}{\pi^2}\log(m + 1)$ to $0$.
- `Circle.tendsto_lebesgueConst_div_log`, `Circle.tendsto_analyticLebesgueConst_div_log`: exact
  logarithmic asymptotics $\lim_{m \to \infty} L_m / \log(m + 1) = 4 / \pi^2$ and
  $\lim_{m \to \infty} L_m^+ / \log(m + 1) = 4 / \pi^2$.
- `torusSymBox`, `torusAnalyticBox`, `MeasureTheory.integral_norm_torusSymBox`,
  `MeasureTheory.integral_norm_torusAnalyticBox`, `MeasureTheory.integral_norm_torusSymLInfBall`,
  `MeasureTheory.integral_norm_torusAnalyticLInfBall`,
  `PontryaginDual.projectionConstant_torusSymBox`,
  `PontryaginDual.projectionConstant_torusAnalyticBox`,
  `PontryaginDual.projectionConstant_torusSymLInfBall`,
  `PontryaginDual.projectionConstant_torusAnalyticLInfBall`,
  `MeasureTheory.tendsto_integral_norm_torusSymLInfBall_div_log_pow`,
  `MeasureTheory.tendsto_integral_norm_torusAnalyticLInfBall_div_log_pow`: Lozinski–Kharshiladze
  polytorus box and cube formulas and $(4 / \pi^2)^n$ asymptotics.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Real

/-! ### 1. Angular Haar Probability Integration on `Circle` -/

namespace Circle

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- `AddCircle.homeomorphCircle'` pushes normalized Haar probability measure on `AddCircle (2 * π)`
forward to `TauCeti.haarProb Circle`. -/
theorem measurePreserving_homeomorphCircle' :
    MeasurePreserving AddCircle.homeomorphCircle'
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) (TauCeti.haarProb Circle) := by
  let μ : Measure Circle :=
    (AddCircle.haarAddCircle (T := 2 * Real.pi)).map AddCircle.homeomorphCircle'
  have hmul : ∀ c : Circle, ∀ s : Set Circle, MeasurableSet s → μ ((c * ·) ⁻¹' s) = μ s := by
    intro c s hs
    obtain ⟨a, rfl⟩ := AddCircle.homeomorphCircle'.surjective c
    have hpre : AddCircle.homeomorphCircle' ⁻¹' ((AddCircle.homeomorphCircle' a * ·) ⁻¹' s) =
        (a + ·) ⁻¹' (AddCircle.homeomorphCircle' ⁻¹' s) := by
      ext x
      induction a using QuotientAddGroup.induction_on
      induction x using QuotientAddGroup.induction_on
      simp only [mem_preimage, ← QuotientAddGroup.mk_add, AddCircle.homeomorphCircle'_apply_mk,
        Circle.exp_add]
    dsimp only [μ]
    have hmeas_mul : Measurable (fun x : Circle ↦ AddCircle.homeomorphCircle' a * x) :=
      (by fun_prop : Continuous (fun x : Circle ↦ AddCircle.homeomorphCircle' a * x)).measurable
    rw [Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable
        (hs.preimage hmeas_mul),
      hpre, measure_preimage_add,
      ← Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable hs]
  have : IsMulLeftInvariant μ := ⟨fun c ↦ Measure.ext fun s hs ↦ by
    have hmeas_c : Measurable (fun x : Circle ↦ c * x) :=
      (by fun_prop : Continuous (fun x : Circle ↦ c * x)).measurable
    rw [Measure.map_apply hmeas_c hs]
    exact hmul c s hs⟩
  have huniv : μ univ = 1 := by
    dsimp only [μ]
    rw [Measure.map_apply AddCircle.homeomorphCircle'.continuous.measurable
      MeasurableSet.univ, preimage_univ, measure_univ]
  have heq : μ = TauCeti.haarProb Circle :=
    isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb Circle)
      (by rw [huniv, measure_univ])
  exact ⟨AddCircle.homeomorphCircle'.continuous.measurable, heq⟩

/-- Normalized Haar integral on `Circle` as an angular interval integral over `[θ₀, θ₀ + 2 * π]`. -/
theorem integral_haarProb_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ₀ : ℝ) (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      (2 * Real.pi)⁻¹ • ∫ θ in θ₀..(θ₀ + 2 * Real.pi), f (Circle.exp θ) := by
  rw [← measurePreserving_homeomorphCircle'.integral_comp
      AddCircle.homeomorphCircle'.measurableEmbedding f,
    AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) θ₀
      (fun x : AddCircle (2 * Real.pi) ↦ f (AddCircle.homeomorphCircle' x))]
  simp only [AddCircle.homeomorphCircle'_apply_mk]

/-- Normalized Haar integral on `Circle` as an interval integral over `[0, 2 * π]`. -/
theorem integral_haarProb_eq_zero_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Circle.exp θ) := by
  simpa using integral_haarProb_eq_intervalIntegral 0 f

/-- Normalized Haar integral on `Circle` as an interval integral over `[-π, π]`. -/
theorem integral_haarProb_eq_neg_pi_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f (Circle.exp θ) := by
  have h := integral_haarProb_eq_intervalIntegral (-Real.pi) f
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [hpi] at h

end Circle

/-! ### 2. Canonical Character-Spectrum Embeddings on `Circle` and `Fin n → Circle` -/

namespace PontryaginDual

open PaperLib.PontryaginDual

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Circle.coe_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

/-- Finite character spectrum $\{z \mapsto z^k : k \in S\} \subseteq \widehat{\mathbb{T}}$ on
`Circle` associated to `S : Finset ℤ`. -/
def circleSpectrum (S : Finset ℤ) : Finset (PontryaginDual Circle) :=
  S.map ⟨zpowHom, zpowHom_injective⟩

theorem circleSpectrum_def (S : Finset ℤ) :
    circleSpectrum S = S.map ⟨zpowHom, zpowHom_injective⟩ := by
  rw [circleSpectrum]

@[simp, grind =]
theorem mem_circleSpectrum_iff {S : Finset ℤ} {χ : PontryaginDual Circle} :
    χ ∈ circleSpectrum S ↔ ∃ k ∈ S, zpowHom k = χ := by
  rw [circleSpectrum_def, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk]

@[simp]
theorem card_circleSpectrum (S : Finset ℤ) : (circleSpectrum S).card = S.card := by
  rw [circleSpectrum_def, Finset.card_map]

@[simp]
theorem nontrivial_trigPolySubmodule_circleSpectrum_iff {S : Finset ℤ} :
    Nontrivial (trigPolySubmodule (circleSpectrum S)) ↔ S.Nonempty := by
  rw [nontrivial_trigPolySubmodule_iff, circleSpectrum_def, Finset.map_nonempty]

/-- Pointwise evaluation of the Dirichlet kernel of `circleSpectrum S` on `Circle`. -/
@[grind =]
theorem dirichletKernel_circleSpectrum_apply (S : Finset ℤ) (z : Circle) :
    dirichletKernel (circleSpectrum S) z = ∑ k ∈ S, (z : ℂ) ^ k := by
  rw [dirichletKernel_apply, circleSpectrum_def, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, zpowHom_apply, Circle.coe_zpow]

/-- Relative projection constant of `trigPolySubmodule (circleSpectrum S)` in `C(Circle, ℂ)`. -/
theorem relativeProjectionConstant_trigPolySubmodule_circleSpectrum (S : Finset ℤ) :
    (trigPolySubmodule (circleSpectrum S)).relativeProjectionConstant =
      ENNReal.ofReal (∫ z : Circle, ‖∑ k ∈ S, (z : ℂ) ^ k‖ ∂TauCeti.haarProb Circle) := by
  rw [relativeProjectionConstant_trigPolySubmodule]
  simp_rw [dirichletKernel_circleSpectrum_apply]

/-- Absolute projection constant of `trigPolySubmodule (circleSpectrum S)`. -/
theorem projectionConstant_trigPolySubmodule_circleSpectrum (S : Finset ℤ) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (circleSpectrum S)) =
      ENNReal.ofReal (∫ z : Circle, ‖∑ k ∈ S, (z : ℂ) ^ k‖ ∂TauCeti.haarProb Circle) := by
  rw [projectionConstant_trigPolySubmodule]
  simp_rw [dirichletKernel_circleSpectrum_apply]

/-- Injectivity of the multi-index character map `α ↦ piChar (fun j ↦ zpowHom (α j))` on
`Fin n → ℤ`. -/
theorem piChar_zpowHom_injective {n : ℕ} :
    Function.Injective (fun α : Fin n → ℤ ↦ piChar fun j ↦ zpowHom (α j)) :=
  fun _ _ h ↦ funext fun j ↦ zpowHom_injective (congrFun (piChar_injective h) j)

/-- Finite monomial character spectrum $\{z \mapsto z^\alpha : \alpha \in S\} \subseteq
\widehat{\mathbb{T}^n}$ on `Fin n → Circle` associated to `S : Finset (Fin n → ℤ)`. -/
def torusSpectrum {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Finset (PontryaginDual (Fin n → Circle)) :=
  S.map ⟨fun α ↦ piChar fun j ↦ zpowHom (α j), piChar_zpowHom_injective⟩

theorem torusSpectrum_def {n : ℕ} (S : Finset (Fin n → ℤ)) :
    torusSpectrum S =
      S.map ⟨fun α ↦ piChar fun j ↦ zpowHom (α j), piChar_zpowHom_injective⟩ := by
  rw [torusSpectrum]

@[simp, grind =]
theorem mem_torusSpectrum_iff {n : ℕ} {S : Finset (Fin n → ℤ)}
    {χ : PontryaginDual (Fin n → Circle)} :
    χ ∈ torusSpectrum S ↔ ∃ α ∈ S, (piChar fun j ↦ zpowHom (α j)) = χ := by
  rw [torusSpectrum_def, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk]

@[simp]
theorem card_torusSpectrum {n : ℕ} (S : Finset (Fin n → ℤ)) :
    (torusSpectrum S).card = S.card := by
  rw [torusSpectrum_def, Finset.card_map]

@[simp]
theorem nontrivial_trigPolySubmodule_torusSpectrum_iff {n : ℕ} {S : Finset (Fin n → ℤ)} :
    Nontrivial (trigPolySubmodule (torusSpectrum S)) ↔ S.Nonempty := by
  rw [nontrivial_trigPolySubmodule_iff, torusSpectrum_def, Finset.map_nonempty]

/-- Pointwise evaluation of the Dirichlet kernel of `torusSpectrum S` on `Fin n → Circle`. -/
@[grind =]
theorem dirichletKernel_torusSpectrum_apply {n : ℕ} (S : Finset (Fin n → ℤ))
    (z : Fin n → Circle) :
    dirichletKernel (torusSpectrum S) z = ∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j) := by
  rw [dirichletKernel_apply, torusSpectrum_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, piChar_apply, zpowHom_apply, circle_coe_prod,
    Circle.coe_zpow]

/-- Relative projection constant of `trigPolySubmodule (torusSpectrum S)` in
`C(Fin n → Circle, ℂ)`. -/
theorem relativeProjectionConstant_trigPolySubmodule_torusSpectrum {n : ℕ}
    (S : Finset (Fin n → ℤ)) :
    (trigPolySubmodule (torusSpectrum S)).relativeProjectionConstant =
      ENNReal.ofReal (∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) := by
  rw [relativeProjectionConstant_trigPolySubmodule]
  simp_rw [dirichletKernel_torusSpectrum_apply]

/-- Absolute projection constant of `trigPolySubmodule (torusSpectrum S)`. -/
theorem projectionConstant_trigPolySubmodule_torusSpectrum {n : ℕ}
    (S : Finset (Fin n → ℤ)) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (torusSpectrum S)) =
      ENNReal.ofReal (∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) := by
  rw [projectionConstant_trigPolySubmodule]
  simp_rw [dirichletKernel_torusSpectrum_apply]

end PontryaginDual

/-! ### 3. Symmetric and Analytic Dirichlet Kernels and Lebesgue Constants on `Circle` -/

namespace Circle

private lemma continuous_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k := funext fun z ↦ (coe_zpow z k).symm
  rw [h]; exact continuous_subtypeVal.comp (continuous_zpow k)

/-- Symmetric Dirichlet kernel $D_m(z) = \sum_{k = -m}^m z^k$ on `Circle`. -/
def symDirichletKernel (m : ℕ) (z : Circle) : ℂ :=
  ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (z : ℂ) ^ k

theorem symDirichletKernel_def (m : ℕ) (z : Circle) :
    symDirichletKernel m z = ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (z : ℂ) ^ k := by
  rw [symDirichletKernel]

@[simp, grind =]
theorem symDirichletKernel_zero (z : Circle) : symDirichletKernel 0 z = 1 := by
  simp [symDirichletKernel_def]

@[simp]
theorem symDirichletKernel_one (m : ℕ) : symDirichletKernel m 1 = 2 * (m : ℂ) + 1 := by
  have hc : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
  rw [symDirichletKernel_def]
  simp only [coe_one, one_zpow, Finset.sum_const, hc, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma continuous_symDirichletKernel (m : ℕ) : Continuous (symDirichletKernel m) := by
  have h : symDirichletKernel m =
      fun z : Circle ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (z : ℂ) ^ k :=
    funext (symDirichletKernel_def m)
  rw [h]
  classical
  induction (Finset.Icc (-(m : ℤ)) (m : ℤ)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Continuous.add (continuous_coe_zpow a) ih

private lemma norm_symDirichletKernel_le (m : ℕ) (z : Circle) :
    ‖symDirichletKernel m z‖ ≤ 2 * (m : ℝ) + 1 := by
  rw [symDirichletKernel_def]
  calc ‖∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (z : ℂ) ^ k‖
      ≤ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ‖(z : ℂ) ^ k‖ := norm_sum_le _ _
    _ = ((Finset.Icc (-(m : ℤ)) (m : ℤ)).card : ℝ) := by simp [Circle.norm_coe]
    _ = 2 * (m : ℝ) + 1 := by
        have hc : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
        rw [hc]; push_cast; ring

/-- Analytic Dirichlet kernel $D_m^+(z) = \sum_{k = 0}^m z^k$ on `Circle`. -/
def analyticDirichletKernel (m : ℕ) (z : Circle) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), (z : ℂ) ^ k

theorem analyticDirichletKernel_def (m : ℕ) (z : Circle) :
    analyticDirichletKernel m z = ∑ k ∈ Finset.range (m + 1), (z : ℂ) ^ k := by
  rw [analyticDirichletKernel]

@[simp, grind =]
theorem analyticDirichletKernel_zero (z : Circle) : analyticDirichletKernel 0 z = 1 := by
  simp [analyticDirichletKernel_def, Finset.range_one]

@[simp]
theorem analyticDirichletKernel_one (m : ℕ) : analyticDirichletKernel m 1 = (m : ℂ) + 1 := by
  simp [analyticDirichletKernel_def]

private lemma continuous_analyticDirichletKernel (m : ℕ) :
    Continuous (analyticDirichletKernel m) := by
  have h : analyticDirichletKernel m =
      fun z : Circle ↦ ∑ k ∈ Finset.range (m + 1), (z : ℂ) ^ k :=
    funext (analyticDirichletKernel_def m)
  rw [h]
  classical
  induction Finset.range (m + 1) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Continuous.add ((continuous_subtypeVal : Continuous fun z : Circle ↦ (z : ℂ)).pow a) ih

/-- Symmetric Lebesgue constant $L_m = \int_{\mathbb{T}} |D_m(z)|\,d\mu_{\mathbb{T}}(z)$. -/
def lebesgueConst (m : ℕ) : ℝ :=
  ∫ z : Circle, ‖symDirichletKernel m z‖ ∂TauCeti.haarProb Circle

theorem lebesgueConst_def (m : ℕ) :
    lebesgueConst m = ∫ z : Circle, ‖symDirichletKernel m z‖ ∂TauCeti.haarProb Circle := by
  rw [lebesgueConst]

@[simp, grind =]
theorem lebesgueConst_zero : lebesgueConst 0 = 1 := by
  simp [lebesgueConst_def]

theorem lebesgueConst_nonneg (m : ℕ) : 0 ≤ lebesgueConst m := by
  rw [lebesgueConst_def]; exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Analytic Lebesgue constant $L_m^+ = \int_{\mathbb{T}} |D_m^+(z)|\,d\mu_{\mathbb{T}}(z)$. -/
def analyticLebesgueConst (m : ℕ) : ℝ :=
  ∫ z : Circle, ‖analyticDirichletKernel m z‖ ∂TauCeti.haarProb Circle

theorem analyticLebesgueConst_def (m : ℕ) :
    analyticLebesgueConst m =
      ∫ z : Circle, ‖analyticDirichletKernel m z‖ ∂TauCeti.haarProb Circle := by
  rw [analyticLebesgueConst]

@[simp, grind =]
theorem analyticLebesgueConst_zero : analyticLebesgueConst 0 = 1 := by
  simp [analyticLebesgueConst_def]

theorem analyticLebesgueConst_nonneg (m : ℕ) : 0 ≤ analyticLebesgueConst m := by
  rw [analyticLebesgueConst_def]; exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Exact shift identity $D_{2m}^+(z) = z^m D_m(z)$ on `Circle`. -/
theorem analyticDirichletKernel_two_mul (m : ℕ) (z : Circle) :
    analyticDirichletKernel (2 * m) z = (z : ℂ) ^ m * symDirichletKernel m z := by
  rw [analyticDirichletKernel_def, symDirichletKernel_def, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - (m : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by grind [Finset.mem_range.mp hk],
      by grind [Finset.mem_range.mp hk]⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun j hj ↦ ⟨(j + (m : ℤ)).toNat, Finset.mem_range.mpr (by grind [Finset.mem_Icc.mp hj]),
      by grind [Finset.mem_Icc.mp hj]⟩)
    fun k _ ↦ ?_
  rw [← zpow_natCast (z : ℂ) m, ← zpow_add₀ (Circle.coe_ne_zero z)]
  have hexp : (m : ℤ) + ((k : ℤ) - (m : ℤ)) = (k : ℤ) := by ring
  rw [hexp, zpow_natCast]

/-- Exact equality $L_{2m}^+ = L_m$ for every $m \ge 0$. -/
theorem analyticLebesgueConst_two_mul (m : ℕ) :
    analyticLebesgueConst (2 * m) = lebesgueConst m := by
  rw [analyticLebesgueConst_def, lebesgueConst_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [analyticDirichletKernel_two_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

/-- Odd-degree analytic Lebesgue discrepancy bound $|L_{2m+1}^+ - L_m| \le 1$. -/
theorem abs_analyticLebesgueConst_two_mul_add_one_sub_le (m : ℕ) :
    |analyticLebesgueConst (2 * m + 1) - lebesgueConst m| ≤ 1 := by
  rw [← analyticLebesgueConst_two_mul]
  have h1 : Integrable (fun z : Circle ↦ ‖analyticDirichletKernel (2 * m + 1) z‖)
      (TauCeti.haarProb Circle) :=
    (continuous_analyticDirichletKernel (2 * m + 1)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun z : Circle ↦ ‖analyticDirichletKernel (2 * m) z‖)
      (TauCeti.haarProb Circle) :=
    (continuous_analyticDirichletKernel (2 * m)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [analyticLebesgueConst_def, analyticLebesgueConst_def, ← integral_sub h1 h2]
  calc |∫ z : Circle, (‖analyticDirichletKernel (2 * m + 1) z‖ -
          ‖analyticDirichletKernel (2 * m) z‖) ∂TauCeti.haarProb Circle|
      ≤ ∫ z : Circle, |‖analyticDirichletKernel (2 * m + 1) z‖ -
          ‖analyticDirichletKernel (2 * m) z‖| ∂TauCeti.haarProb Circle :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Circle, (1 : ℝ) ∂TauCeti.haarProb Circle := by
        refine integral_mono (h1.sub h2).abs (integrable_const 1) fun z ↦ ?_
        have hstep : analyticDirichletKernel (2 * m + 1) z =
            analyticDirichletKernel (2 * m) z + (z : ℂ) ^ (2 * m + 1) := by
          simp [analyticDirichletKernel_def, Finset.sum_range_succ]
        calc |‖analyticDirichletKernel (2 * m + 1) z‖ - ‖analyticDirichletKernel (2 * m) z‖|
            ≤ ‖analyticDirichletKernel (2 * m + 1) z - analyticDirichletKernel (2 * m) z‖ :=
              abs_norm_sub_norm_le _ _
          _ = ‖(z : ℂ) ^ (2 * m + 1)‖ := by rw [hstep, add_sub_cancel_left]
          _ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    _ = 1 := by simp

/-- Parity-uniform discrepancy bound $|L_k^+ - L_{\lfloor k / 2 \rfloor}| \le 1$ for every
$k \in \mathbb{N}$. -/
theorem abs_analyticLebesgueConst_sub_lebesgueConst_div_two_le (k : ℕ) :
    |analyticLebesgueConst k - lebesgueConst (k / 2)| ≤ 1 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 2 * m / 2 = m := by omega
    rw [hm, analyticLebesgueConst_two_mul, sub_self, abs_zero]
    exact zero_le_one
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    exact abs_analyticLebesgueConst_two_mul_add_one_sub_le m

private lemma ofReal_sin_eq_circle_exp (x : ℝ) :
    (Real.sin x : ℂ) = ((Circle.exp x : ℂ)⁻¹ - (Circle.exp x : ℂ)) * Complex.I / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Circle.coe_inv, ← Circle.exp_neg, Circle.coe_exp,
    Circle.coe_exp, Complex.ofReal_neg]

private lemma symDirichletKernel_exp_mul_sin (m : ℕ) (θ : ℝ) :
    symDirichletKernel m (Circle.exp θ) * (Real.sin (θ / 2) : ℂ) =
      (Real.sin ((2 * (m : ℝ) + 1) * (θ / 2)) : ℂ) := by
  set w : ℂ := (Circle.exp (θ / 2) : ℂ) with hw_def
  have hw_ne : w ≠ 0 := Circle.coe_ne_zero _
  have hw_sq : w ^ 2 = (Circle.exp θ : ℂ) := by
    have h2 : ((2 : ℕ) : ℝ) * (θ / 2) = θ := by push_cast; ring
    rw [hw_def, ← Circle.coe_pow, ← Circle.exp_natCast_mul, h2]
  have hshift : (Circle.exp θ : ℂ) ^ m * symDirichletKernel m (Circle.exp θ) =
      analyticDirichletKernel (2 * m) (Circle.exp θ) :=
    (analyticDirichletKernel_two_mul m (Circle.exp θ)).symm
  have hgeom : analyticDirichletKernel (2 * m) (Circle.exp θ) * ((Circle.exp θ : ℂ) - 1) =
      (Circle.exp θ : ℂ) ^ (2 * m + 1) - 1 := by
    rw [analyticDirichletKernel_def, geom_sum_mul]
  have hsin_half : (Real.sin (θ / 2) : ℂ) = (w⁻¹ - w) * Complex.I / 2 := by
    rw [ofReal_sin_eq_circle_exp, ← hw_def]
  have hsin_N : (Real.sin ((2 * (m : ℝ) + 1) * (θ / 2)) : ℂ) =
      ((w ^ (2 * m + 1))⁻¹ - w ^ (2 * m + 1)) * Complex.I / 2 := by
    have hN : (2 * (m : ℝ) + 1) * (θ / 2) = ((2 * m + 1 : ℕ) : ℝ) * (θ / 2) := by
      push_cast; ring
    have hpow : (Circle.exp (((2 * m + 1 : ℕ) : ℝ) * (θ / 2)) : ℂ) = w ^ (2 * m + 1) := by
      rw [Circle.exp_natCast_mul, Circle.coe_pow, ← hw_def]
    rw [hN, ofReal_sin_eq_circle_exp, hpow]
  have hexp_ne : (Circle.exp θ : ℂ) ^ m ≠ 0 := pow_ne_zero m (Circle.coe_ne_zero _)
  apply mul_left_cancel₀ hexp_ne
  have hlhs : (Circle.exp θ : ℂ) ^ m *
      (symDirichletKernel m (Circle.exp θ) * (Real.sin (θ / 2) : ℂ)) =
      -w⁻¹ * (analyticDirichletKernel (2 * m) (Circle.exp θ) * ((Circle.exp θ : ℂ) - 1)) *
        Complex.I / 2 := by
    rw [hsin_half, ← hw_sq]
    have h2 : (w ^ 2) ^ m * symDirichletKernel m (Circle.exp θ) =
        analyticDirichletKernel (2 * m) (Circle.exp θ) := by rw [hw_sq, hshift]
    calc (w ^ 2) ^ m * (symDirichletKernel m (Circle.exp θ) * ((w⁻¹ - w) * Complex.I / 2))
        = ((w ^ 2) ^ m * symDirichletKernel m (Circle.exp θ)) * ((w⁻¹ - w) * Complex.I / 2) := by
          ring
      _ = analyticDirichletKernel (2 * m) (Circle.exp θ) * ((w⁻¹ - w) * Complex.I / 2) := by
          rw [h2]
      _ = -w⁻¹ * (analyticDirichletKernel (2 * m) (Circle.exp θ) * (w ^ 2 - 1)) *
            Complex.I / 2 := by
          field_simp [hw_ne]; ring
  rw [hlhs, hgeom, hsin_N, ← hw_sq, ← pow_mul, ← pow_mul]
  field_simp [hw_ne]
  ring_nf

private lemma lebesgueConst_eq_integral_norm_exp_two_mul (m : ℕ) :
    lebesgueConst m =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
        ‖symDirichletKernel m (Circle.exp (2 * u))‖ := by
  rw [lebesgueConst_def, integral_haarProb_eq_neg_pi_pi]
  simp only [smul_eq_mul]
  let g : Circle → ℝ := fun z ↦ ‖symDirichletKernel m z‖
  have hg_cont : Continuous fun θ : ℝ ↦ g (Circle.exp θ) :=
    (continuous_symDirichletKernel m).norm.comp Circle.exp.continuous
  have heven : ∀ θ : ℝ, g (Circle.exp (-θ)) = g (Circle.exp θ) := fun θ ↦ by
    dsimp [g]
    have hconj : symDirichletKernel m (Circle.exp (-θ)) =
        star (symDirichletKernel m (Circle.exp θ)) := by
      rw [symDirichletKernel_def, symDirichletKernel_def, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Circle.coe_zpow, ← Circle.coe_zpow, Circle.exp_neg, inv_zpow,
        Circle.coe_inv_eq_conj]; rfl
    rw [hconj, norm_star]
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, g (Circle.exp θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, g (Circle.exp θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), g (Circle.exp θ) =
        ∫ θ in (0 : ℝ)..Real.pi, g (Circle.exp θ) := by
      have h1 := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ g (Circle.exp θ))
        (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero, heven] at h1
      exact h1.symm
    rw [hneg]; ring
  have hsub : ∫ θ in (0 : ℝ)..Real.pi, g (Circle.exp θ) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2), g (Circle.exp (2 * u)) := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (fun θ : ℝ ↦ g (Circle.exp θ)) (two_ne_zero : (2 : ℝ) ≠ 0)
    simp only [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at h1
    linarith
  rw [hsplit, hsub]; ring

/-- Full-period sine-quotient integral representation
$L_m = \frac{1}{2\pi}\int_{-\pi}^\pi |\frac{\sin((m + 1/2)\theta)}{\sin(\theta/2)}|\,d\theta$. -/
theorem lebesgueConst_eq_integral_neg_pi_pi (m : ℕ) :
    lebesgueConst m =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        |Real.sin (((m : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2)| := by
  rw [lebesgueConst_def, integral_haarProb_eq_neg_pi_pi, smul_eq_mul, ← one_div]
  congr 1
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi →
      ‖symDirichletKernel m (Circle.exp θ)‖ =
        |Real.sin (((m : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2)| := by
    have h0 : ({0} : Set ℝ)ᶜ ∈ ae volume :=
      mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 0)
    filter_upwards [h0] with θ hθ0 hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hθ0) with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ.1, Real.pi_pos])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, Real.pi_pos])).ne'
    have hid := congrArg norm (symDirichletKernel_exp_mul_sin m θ)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hid
    have harg : (2 * (m : ℝ) + 1) * (θ / 2) = ((m : ℝ) + 1 / 2) * θ := by ring
    rw [harg] at hid
    rw [abs_div]
    exact eq_div_of_mul_eq (abs_ne_zero.mpr hsin_ne) hid
  exact intervalIntegral.integral_congr_ae hae

/-- Quarter-period sine-quotient integral representation
$L_m = \frac{2}{\pi} \int_0^{\pi/2} \frac{|\sin((2m + 1)u)|}{\sin u}\,du$. -/
theorem lebesgueConst_eq_integral (m : ℕ) :
    lebesgueConst m =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
        |Real.sin ((2 * (m : ℝ) + 1) * u)| / Real.sin u := by
  rw [lebesgueConst_eq_integral_norm_exp_two_mul]
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hid := congrArg norm (symDirichletKernel_exp_mul_sin m (2 * u))
  simp only [show 2 * u / 2 = u by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsin_pos] at hid
  exact eq_div_of_mul_eq hsin_pos.ne' hid

end Circle

namespace PontryaginDual

open PaperLib.PontryaginDual

/-- Projection constant of the symmetric degree-`m` trigonometric subspace on `Circle`:
$\lambda_{\mathbb{C}}(C_{\{-m,\dots,m\}}(\mathbb{T})) = L_m$. -/
theorem projectionConstant_symCircle (m : ℕ) :
    NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (circleSpectrum (Finset.Icc (-(m : ℤ)) (m : ℤ)))) =
      ENNReal.ofReal (Circle.lebesgueConst m) := by
  rw [projectionConstant_trigPolySubmodule_circleSpectrum, Circle.lebesgueConst_def]
  simp_rw [Circle.symDirichletKernel_def]

/-- Projection constant of the analytic degree-`m` trigonometric subspace on `Circle`:
$\lambda_{\mathbb{C}}(C_{\{0,\dots,m\}}(\mathbb{T})) = L_m^+$. -/
theorem projectionConstant_analyticCircle (m : ℕ) :
    NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (circleSpectrum
          ((Finset.range (m + 1)).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩))) =
      ENNReal.ofReal (Circle.analyticLebesgueConst m) := by
  rw [projectionConstant_trigPolySubmodule_circleSpectrum, Circle.analyticLebesgueConst_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Finset.sum_map, Circle.analyticDirichletKernel_def]
  exact congrArg norm (Finset.sum_congr rfl fun k _ ↦ zpow_natCast (z : ℂ) k)

end PontryaginDual

/-! ### 4. Fejér's Quantitative Two-Sided Bounds and Exact Logarithmic Asymptotics -/

namespace Circle

private lemma sum_inv_Icc_two_le_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, (1 / (k : ℝ)) ≤ Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h
      have hinv : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
        rw [inv_div]; field_simp; ring
      push_cast at h ⊢; linarith
    linarith

private lemma inv_sin_sub_inv_le_div_three {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ Real.pi / 2) :
    1 / Real.sin u - 1 / u ≤ u / 3 := by
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hsin_lb : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu0
  have hsin_half : u / 2 ≤ Real.sin u := by
    have hu_sq : u ^ 2 < 3 := by
      have hpi_sq : (Real.pi / 2) ^ 2 < 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      nlinarith
    nlinarith
  rw [div_sub_div _ _ hsin_pos.ne' hu0.ne', div_le_div_iff₀ (mul_pos hsin_pos hu0) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hsin_half (sq_nonneg u)]

private lemma integral_abs_sin_div_le_log {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in Real.pi..(((m + 1 : ℕ) : ℝ) * Real.pi), |Real.sin t| / t ≤
      (2 / Real.pi) * (1 + Real.log ((m : ℝ) + 1)) := by
  have hint_t : ∀ c d : ℝ, 0 < c → c ≤ d →
      IntervalIntegrable (fun t : ℝ ↦ |Real.sin t| / t) volume c d := fun c d hc hcd ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact (Real.continuous_sin.abs.continuousOn.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le hc ht.1).ne')
  have htel : ∀ K : ℕ, 1 ≤ K →
      ∫ t in Real.pi..((K : ℝ) * Real.pi), |Real.sin t| / t ≤
        ∑ k ∈ Finset.Ico 1 K, 2 / ((k : ℝ) * Real.pi) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ K hK ih =>
      have hKpi : 0 < (K : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hK) Real.pi_pos
      have h1K : Real.pi ≤ (K : ℝ) * Real.pi := by
        nlinarith [Real.pi_pos, show (1 : ℝ) ≤ K by exact_mod_cast hK]
      have hKK1 : (K : ℝ) * Real.pi ≤ ((K + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; nlinarith [Real.pi_pos]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_t Real.pi ((K : ℝ) * Real.pi) Real.pi_pos h1K)
          (hint_t ((K : ℝ) * Real.pi) (((K + 1 : ℕ) : ℝ) * Real.pi) hKpi hKK1),
        Finset.sum_Ico_succ_top hK]
      have harch : ∫ t in ((K : ℝ) * Real.pi)..(((K + 1 : ℕ) : ℝ) * Real.pi),
          |Real.sin t| / t ≤ 2 / ((K : ℝ) * Real.pi) := by
        calc ∫ t in ((K : ℝ) * Real.pi)..(((K + 1 : ℕ) : ℝ) * Real.pi), |Real.sin t| / t
            ≤ ∫ t in ((K : ℝ) * Real.pi)..(((K + 1 : ℕ) : ℝ) * Real.pi),
                |Real.sin t| / ((K : ℝ) * Real.pi) := by
              refine intervalIntegral.integral_mono_on hKK1
                (hint_t _ _ hKpi hKK1)
                ((Real.continuous_sin.abs.div_const _).intervalIntegrable _ _) fun t ht ↦ ?_
              exact div_le_div_of_nonneg_left (abs_nonneg _) hKpi ht.1
          _ = (∫ s in (0 : ℝ)..Real.pi, |Real.sin (s + (K : ℝ) * Real.pi)|) /
                ((K : ℝ) * Real.pi) := by
              rw [intervalIntegral.integral_div]
              congr 1
              simpa [zero_add, show Real.pi + (K : ℝ) * Real.pi =
                ((K + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring] using
                (intervalIntegral.integral_comp_add_right
                  (fun t : ℝ ↦ |Real.sin t|) ((K : ℝ) * Real.pi)
                  (a := 0) (b := Real.pi)).symm
          _ = 2 / ((K : ℝ) * Real.pi) := by
              congr 1
              have hper : ∀ s ∈ uIcc (0 : ℝ) Real.pi,
                  |Real.sin (s + (K : ℝ) * Real.pi)| = Real.sin s := fun s hs ↦ by
                rw [uIcc_of_le Real.pi_pos.le] at hs
                rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
                  one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)]
              rw [intervalIntegral.integral_congr hper, integral_sin, Real.cos_zero,
                Real.cos_pi]
              norm_num
      linarith
  have htm := htel (m + 1) (by omega)
  have hIco : Finset.Ico 1 (m + 1) = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIco, Finset.sum_insert (by simp)] at htm
  have hsum_eq : ∑ k ∈ Finset.Icc 2 m, 2 / ((k : ℝ) * Real.pi) =
      (2 / Real.pi) * ∑ k ∈ Finset.Icc 2 m, (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlog_mono : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hm) (by linarith)
  calc ∫ t in Real.pi..(((m + 1 : ℕ) : ℝ) * Real.pi), |Real.sin t| / t
      ≤ 2 / (((1 : ℕ) : ℝ) * Real.pi) +
          (2 / Real.pi) * ∑ k ∈ Finset.Icc 2 m, (1 / (k : ℝ)) := by
        linarith [htm, hsum_eq]
    _ ≤ 2 / Real.pi + (2 / Real.pi) * Real.log ((m : ℝ) + 1) := by
        have h21 : 2 / (((1 : ℕ) : ℝ) * Real.pi) = 2 / Real.pi := by simp
        rw [h21]; gcongr; exact (sum_inv_Icc_two_le_log hm).trans hlog_mono
    _ = (2 / Real.pi) * (1 + Real.log ((m : ℝ) + 1)) := by ring

/-- Quantitative Fejér upper bound $L_m \le 3 + \frac{4}{\pi^2}\log(m + 1)$ for every $m \ge 0$. -/
theorem lebesgueConst_le_three_add_four_div_pi_sq_mul_log (m : ℕ) :
    lebesgueConst m ≤ 3 + 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  rw [lebesgueConst_eq_integral_norm_exp_two_mul]
  let N : ℕ := 2 * m + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let a : ℝ := Real.pi / N
  have ha_pos : 0 < a := div_pos Real.pi_pos hN_pos
  have ha_le : a ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos
      (by dsimp [N]; exact_mod_cast (by omega : 2 ≤ 2 * m + 1))
  let g : ℝ → ℝ := fun u ↦ ‖symDirichletKernel m (Circle.exp (2 * u))‖
  have hg_cont : Continuous g :=
    (continuous_symDirichletKernel m).norm.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  change (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), g u ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a (Real.pi / 2))]
  have hnear : (2 / Real.pi) * ∫ u in (0 : ℝ)..a, g u ≤ 2 := by
    have hleN : ∫ u in (0 : ℝ)..a, g u ≤ ∫ _ in (0 : ℝ)..a, (N : ℝ) := by
      refine intervalIntegral.integral_mono_on ha_pos.le
        (hg_cont.intervalIntegrable 0 a) intervalIntegrable_const fun u _ ↦ ?_
      have hbd := norm_symDirichletKernel_le m (Circle.exp (2 * u))
      have hNcast : (2 * (m : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
      rwa [hNcast] at hbd
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      div_mul_cancel₀ Real.pi hN_pos.ne'] at hleN
    calc (2 / Real.pi) * ∫ u in (0 : ℝ)..a, g u
        ≤ (2 / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left hleN (div_nonneg zero_le_two Real.pi_pos.le)
      _ = 2 := div_mul_cancel₀ 2 Real.pi_pos.ne'
  have hfar : (2 / Real.pi) * ∫ u in a..(Real.pi / 2), g u ≤
      Real.pi / 12 + 4 / Real.pi ^ 2 + 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) := by
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ |Real.sin ((N : ℝ) * u)| / u)
        volume a (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ha_le]
      exact ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).abs.continuousOn.div continuousOn_id
        fun u hu ↦ (lt_of_lt_of_le ha_pos hu.1).ne')
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ u / 3) volume a (Real.pi / 2) :=
      (continuous_id.div_const 3).intervalIntegrable a (Real.pi / 2)
    have hmono : ∫ u in a..(Real.pi / 2), g u ≤
        (∫ u in a..(Real.pi / 2), |Real.sin ((N : ℝ) * u)| / u) +
          ∫ u in a..(Real.pi / 2), u / 3 := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_mono_on ha_le
        (hg_cont.intervalIntegrable a (Real.pi / 2)) (hint1.add hint2) fun u hu ↦ ?_
      have hu0 : 0 < u := lt_of_lt_of_le ha_pos hu.1
      have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2, Real.pi_pos])
      have hgu : g u = |Real.sin ((N : ℝ) * u)| / Real.sin u := by
        have hid := congrArg norm (symDirichletKernel_exp_mul_sin m (2 * u))
        simp only [show 2 * u / 2 = u by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hsin_pos] at hid
        have hNcast : (2 * (m : ℝ) + 1) * u = (N : ℝ) * u := by dsimp [N]; push_cast; ring
        rw [hNcast] at hid
        exact eq_div_of_mul_eq hsin_pos.ne' hid
      rw [hgu]
      calc |Real.sin ((N : ℝ) * u)| / Real.sin u
          = |Real.sin ((N : ℝ) * u)| / u +
              |Real.sin ((N : ℝ) * u)| * (1 / Real.sin u - 1 / u) := by
            field_simp [hsin_pos.ne', hu0.ne']; ring
        _ ≤ |Real.sin ((N : ℝ) * u)| / u + 1 * (u / 3) := by
            gcongr
            · exact sub_nonneg.mpr (one_div_le_one_div_of_le hsin_pos (Real.sin_le hu0.le))
            · exact Real.abs_sin_le_one _
            · exact inv_sin_sub_inv_le_div_three hu0 hu.2
        _ = |Real.sin ((N : ℝ) * u)| / u + u / 3 := by ring
    have hrem : (2 / Real.pi) * ∫ u in a..(Real.pi / 2), u / 3 ≤ Real.pi / 12 := by
      have hint_lin : ∫ u in a..(Real.pi / 2), u / 3 = ((Real.pi / 2) ^ 2 - a ^ 2) / 6 := by
        have h1 : (fun u : ℝ ↦ u / 3) = fun u ↦ (1 / 3 : ℝ) * u ^ 1 := by ext u; ring
        rw [h1, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
      rw [hint_lin]
      have hle_pi : ((Real.pi / 2) ^ 2 - a ^ 2) / 6 ≤ Real.pi ^ 2 / 24 := by
        nlinarith [sq_nonneg a]
      calc (2 / Real.pi) * (((Real.pi / 2) ^ 2 - a ^ 2) / 6)
          ≤ (2 / Real.pi) * (Real.pi ^ 2 / 24) :=
            mul_le_mul_of_nonneg_left hle_pi (div_nonneg zero_le_two Real.pi_pos.le)
        _ = Real.pi / 12 := by field_simp [Real.pi_pos.ne']; ring
    have hsub_t : ∫ u in a..(Real.pi / 2), |Real.sin ((N : ℝ) * u)| / u =
        ∫ t in Real.pi..((N : ℝ) * (Real.pi / 2)), |Real.sin t| / t := by
      have h1 := intervalIntegral.integral_comp_mul_left (a := a) (b := Real.pi / 2)
        (fun t : ℝ ↦ |Real.sin t| / t) hN_pos.ne'
      have hNa : (N : ℝ) * a = Real.pi := mul_div_cancel₀ Real.pi hN_pos.ne'
      rw [hNa, smul_eq_mul] at h1
      have h2 : ∫ t in Real.pi..((N : ℝ) * (Real.pi / 2)), |Real.sin t| / t =
          (N : ℝ) * ∫ u in a..(Real.pi / 2), |Real.sin ((N : ℝ) * u)| / ((N : ℝ) * u) :=
        ((eq_inv_mul_iff_mul_eq₀ hN_pos.ne').mp h1).symm
      rw [h2, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        change |Real.sin ((N : ℝ) * u)| / u = (N : ℝ) * (|Real.sin ((N : ℝ) * u)| / ((N : ℝ) * u))
        field_simp [hN_pos.ne']
    have h_ext : ∫ t in Real.pi..((N : ℝ) * (Real.pi / 2)), |Real.sin t| / t ≤
        ∫ t in Real.pi..(((m + 1 : ℕ) : ℝ) * Real.pi), |Real.sin t| / t := by
      have hle1 : Real.pi ≤ (N : ℝ) * (Real.pi / 2) := by
        dsimp [N]; push_cast; nlinarith [Real.pi_pos, show (1 : ℝ) ≤ m by exact_mod_cast hm]
      have hle2 : (N : ℝ) * (Real.pi / 2) ≤ ((m + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [N]; push_cast; nlinarith [Real.pi_pos]
      refine intervalIntegral.integral_mono_interval le_rfl hle1 hle2 ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact div_nonneg (abs_nonneg _) (lt_of_lt_of_le Real.pi_pos ht.1.le).le
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (hle1.trans hle2)]
        exact (Real.continuous_sin.abs.continuousOn.div continuousOn_id fun t ht ↦
          (lt_of_lt_of_le Real.pi_pos ht.1).ne')
    have hsum_arches := integral_abs_sin_div_le_log hm
    have h2pi_pos : 0 ≤ 2 / Real.pi := by positivity
    calc (2 / Real.pi) * ∫ u in a..(Real.pi / 2), g u
        ≤ (2 / Real.pi) * (∫ u in a..(Real.pi / 2), |Real.sin ((N : ℝ) * u)| / u) +
            (2 / Real.pi) * ∫ u in a..(Real.pi / 2), u / 3 := by
          linarith [mul_le_mul_of_nonneg_left hmono h2pi_pos]
      _ ≤ (2 / Real.pi) * ((2 / Real.pi) * (1 + Real.log ((m : ℝ) + 1))) + Real.pi / 12 := by
          gcongr; exact (hsub_t.le.trans h_ext).trans hsum_arches
      _ = Real.pi / 12 + 4 / Real.pi ^ 2 + 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) := by ring
  have hnum : 2 + Real.pi / 12 + 4 / Real.pi ^ 2 ≤ 3 := by
    have h1 : Real.pi / 12 < 0.27 := by linarith [Real.pi_lt_d2]
    have h2 : 4 / Real.pi ^ 2 < 0.45 := by
      rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
    linarith
  linarith [mul_add (2 / Real.pi) (∫ u in (0 : ℝ)..a, g u) (∫ u in a..(Real.pi / 2), g u)]

private lemma oddHarmonicSum_gt_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log ((m : ℝ) + 1) <
      (∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one]
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    norm_num; linarith
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) <
        1 / (2 * (m : ℝ) + 1) + 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
      rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
      have hsub : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        push_cast; field_simp; ring
      rw [hsub] at hlog
      have hstrict : 1 / ((m : ℝ) + 1) <
          1 / (2 * (m : ℝ) + 1) + 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
        have hd1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_add_div _ _ hd1.ne' hd2.ne', div_lt_div_iff₀ hm1_pos (mul_pos hd1 hd2)]
        push_cast; nlinarith
      linarith
    have hdiff : ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1) + 2 / (2 * (m : ℝ) + 1)) +
          1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) -
        ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1)) =
        1 / (2 * (m : ℝ) + 1) + 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by ring
    linarith

private lemma integral_abs_sinc_le_lebesgueConst (m : ℕ) :
    (2 / Real.pi) * ∫ t in (0 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)), |Real.sinc t| ≤
      lebesgueConst m := by
  let N : ℕ := 2 * m + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  rw [lebesgueConst_eq_integral_norm_exp_two_mul]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun t : ℝ ↦ |Real.sinc t|) hN_pos.ne'
  simp only [mul_zero, smul_eq_mul] at hsub
  have hlhs : ∫ t in (0 : ℝ)..((N : ℝ) * (Real.pi / 2)), |Real.sinc t| =
      ∫ u in (0 : ℝ)..(Real.pi / 2), (N : ℝ) * |Real.sinc ((N : ℝ) * u)| := by
    have h2 : ∫ t in (0 : ℝ)..((N : ℝ) * (Real.pi / 2)), |Real.sinc t| =
        (N : ℝ) * ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.sinc ((N : ℝ) * u)| :=
      ((eq_inv_mul_iff_mul_eq₀ hN_pos.ne').mp hsub).symm
    rw [h2, ← intervalIntegral.integral_const_mul]
  change (2 / Real.pi) * ∫ t in (0 : ℝ)..((N : ℝ) * (Real.pi / 2)), |Real.sinc t| ≤ _
  rw [hlhs]; gcongr
  refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
    ((continuous_const.mul
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).abs).intervalIntegrable
      0 (Real.pi / 2))
    (((continuous_symDirichletKernel m).norm.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable
      0 (Real.pi / 2)) fun u hu ↦ ?_
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp only [N, mul_zero, Real.sinc_zero, abs_one, mul_one, Circle.exp_zero,
      symDirichletKernel_one]
    have hcast : (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; linarith
  · have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2, Real.pi_pos])
    have hid := congrArg norm (symDirichletKernel_exp_mul_sin m (2 * u))
    simp only [show 2 * u / 2 = u by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsin_pos] at hid
    rw [eq_div_of_mul_eq hsin_pos.ne' hid,
      Real.sinc_of_ne_zero (mul_ne_zero hN_pos.ne' hu0.ne'), abs_div,
      abs_of_pos (mul_pos hN_pos hu0)]
    have hsimp : (N : ℝ) * (|Real.sin ((N : ℝ) * u)| / ((N : ℝ) * u)) =
        |Real.sin ((2 * (m : ℝ) + 1) * u)| / u := by
      have hNcast1 : (N : ℝ) = 2 * (m : ℝ) + 1 := by dsimp [N]; push_cast; ring
      rw [hNcast1]; field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity, hu0.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsin_pos (Real.sin_le hu0.le)

private lemma four_div_odd_pi_le_integral_abs_sinc_arch (k : ℕ) :
    4 / ((2 * (k : ℝ) + 1) * Real.pi) ≤
      ∫ t in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sinc t| := by
  let f₁ : ℝ → ℝ := fun s ↦ |Real.sinc (s + (k : ℝ) * Real.pi)|
  let f₂ : ℝ → ℝ := fun s ↦ |Real.sinc (Real.pi - s + (k : ℝ) * Real.pi)|
  have hf₁ : Continuous f₁ := by
    dsimp [f₁]; exact (Real.continuous_sinc.comp (continuous_id.add continuous_const)).abs
  have hf₂ : Continuous f₂ := by
    dsimp [f₂]
    exact (Real.continuous_sinc.comp
      ((continuous_const.sub continuous_id).add continuous_const)).abs
  have hshift : ∫ t in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sinc t| =
      ∫ s in (0 : ℝ)..Real.pi, f₁ s := by
    simpa [f₁, zero_add, show Real.pi + (k : ℝ) * Real.pi =
      ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring] using
      (intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ |Real.sinc t|) ((k : ℝ) * Real.pi)
        (a := 0) (b := Real.pi)).symm
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hf₁.intervalIntegrable 0 (Real.pi / 2)) (hf₁.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hrefl : ∫ s in (Real.pi / 2)..Real.pi, f₁ s = ∫ s in (0 : ℝ)..(Real.pi / 2), f₂ s := by
    have h := intervalIntegral.integral_comp_sub_left f₁ Real.pi (a := 0) (b := Real.pi / 2)
    simp only [f₁, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  rw [hrefl, ← intervalIntegral.integral_add
    (hf₁.intervalIntegrable 0 (Real.pi / 2)) (hf₂.intervalIntegrable 0 (Real.pi / 2))]
  have hge : ∫ s in (0 : ℝ)..(Real.pi / 2), (4 / ((2 * (k : ℝ) + 1) * Real.pi)) * Real.sin s ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), (f₁ s + f₂ s) := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    refine setIntegral_mono_on
      ((continuous_const.mul Real.continuous_sin).integrableOn_Ioc)
      ((hf₁.add hf₂).integrableOn_Ioc) measurableSet_Ioc fun s hs ↦ ?_
    dsimp [f₁, f₂]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le
    have hs1 : 0 < s + (k : ℝ) * Real.pi := by linarith [hs.1]
    have hs2 : 0 < Real.pi - s + (k : ℝ) * Real.pi := by linarith [hs.2, Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])
    rw [Real.sinc_of_ne_zero hs1.ne', Real.sinc_of_ne_zero hs2.ne', Real.sin_add_nat_mul_pi,
      Real.sin_add_nat_mul_pi, Real.sin_pi_sub, abs_div, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg hsin_nn, abs_of_pos hs1, abs_of_pos hs2]
    have hconv : 4 / ((2 * (k : ℝ) + 1) * Real.pi) ≤
        1 / (s + (k : ℝ) * Real.pi) + 1 / (Real.pi - s + (k : ℝ) * Real.pi) := by
      have hd : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
      rw [div_add_div _ _ hs1.ne' hs2.ne', div_le_div_iff₀ hd (mul_pos hs1 hs2)]
      nlinarith [sq_nonneg (Real.pi - 2 * s)]
    calc 4 / ((2 * (k : ℝ) + 1) * Real.pi) * Real.sin s
        ≤ (1 / (s + (k : ℝ) * Real.pi) + 1 / (Real.pi - s + (k : ℝ) * Real.pi)) * Real.sin s :=
          mul_le_mul_of_nonneg_right hconv hsin_nn
      _ = Real.sin s / (s + (k : ℝ) * Real.pi) +
          Real.sin s / (Real.pi - s + (k : ℝ) * Real.pi) := by ring
  have heval : ∫ s in (0 : ℝ)..(Real.pi / 2),
      (4 / ((2 * (k : ℝ) + 1) * Real.pi)) * Real.sin s =
      4 / ((2 * (k : ℝ) + 1) * Real.pi) := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
    ring
  linarith

private lemma two_div_odd_pi_le_integral_abs_sinc_half_arch {m : ℕ} (hm : 1 ≤ m) :
    2 / ((2 * (m : ℝ) + 1) * Real.pi) ≤
      ∫ t in ((m : ℝ) * Real.pi)..(((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)), |Real.sinc t| := by
  let f : ℝ → ℝ := fun s ↦ |Real.sinc (s + (m : ℝ) * Real.pi)|
  have hf : Continuous f := by
    dsimp [f]; exact (Real.continuous_sinc.comp (continuous_id.add continuous_const)).abs
  have hshift : ∫ t in ((m : ℝ) * Real.pi)..(((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)),
      |Real.sinc t| = ∫ s in (0 : ℝ)..(Real.pi / 2), f s := by
    simpa [f, zero_add, show Real.pi / 2 + (m : ℝ) * Real.pi =
      ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring] using
      (intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ |Real.sinc t|) ((m : ℝ) * Real.pi)
        (a := 0) (b := Real.pi / 2)).symm
  rw [hshift]
  have hge : ∫ s in (0 : ℝ)..(Real.pi / 2), (2 / ((2 * (m : ℝ) + 1) * Real.pi)) * Real.sin s ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), f s := by
    refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun s hs ↦ ?_
    dsimp [f]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hs1 : 0 < s + (m : ℝ) * Real.pi := by nlinarith [hs.1, Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
    rw [Real.sinc_of_ne_zero hs1.ne', Real.sin_add_nat_mul_pi, abs_div, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hsin_nn, abs_of_pos hs1]
    have hbd : 2 / ((2 * (m : ℝ) + 1) * Real.pi) ≤ 1 / (s + (m : ℝ) * Real.pi) := by
      have hd : 0 < (2 * (m : ℝ) + 1) * Real.pi := by positivity
      rw [div_le_div_iff₀ hd hs1]; linarith [hs.2]
    calc 2 / ((2 * (m : ℝ) + 1) * Real.pi) * Real.sin s
        ≤ (1 / (s + (m : ℝ) * Real.pi)) * Real.sin s := mul_le_mul_of_nonneg_right hbd hsin_nn
      _ = Real.sin s / (s + (m : ℝ) * Real.pi) := by ring
  have heval : ∫ s in (0 : ℝ)..(Real.pi / 2),
      (2 / ((2 * (m : ℝ) + 1) * Real.pi)) * Real.sin s =
      2 / ((2 * (m : ℝ) + 1) * Real.pi) := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
    ring
  linarith

/-- Strict refined Fejér lower bound $L_m > \frac{4}{\pi^2}(1 + \log(m + 1))$ for every
$m \ge 1$. -/
theorem lebesgueConst_gt_four_div_pi_sq_mul_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    4 / Real.pi ^ 2 * (1 + Real.log ((m : ℝ) + 1)) < lebesgueConst m := by
  let N : ℕ := 2 * m + 1
  have hint_sinc : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |Real.sinc t|) volume a b :=
    fun a b ↦ Real.continuous_sinc.abs.intervalIntegrable a b
  have hmid : ∑ k ∈ Finset.range m, 4 / ((2 * (k : ℝ) + 1) * Real.pi) ≤
      ∫ t in (0 : ℝ)..((m : ℝ) * Real.pi), |Real.sinc t| := by
    have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K, 4 / ((2 * (k : ℝ) + 1) * Real.pi) ≤
        ∫ t in (0 : ℝ)..((K : ℝ) * Real.pi), |Real.sinc t| := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hint_sinc 0 ((K : ℝ) * Real.pi))
            (hint_sinc ((K : ℝ) * Real.pi) (((K + 1 : ℕ) : ℝ) * Real.pi))]
        linarith [four_div_odd_pi_le_integral_abs_sinc_arch K]
    exact htel m
  have htotal : (2 / Real.pi) *
      ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1)) ≤
      ∫ t in (0 : ℝ)..((N : ℝ) * (Real.pi / 2)), |Real.sinc t| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_sinc 0 ((m : ℝ) * Real.pi))
      (hint_sinc ((m : ℝ) * Real.pi) ((N : ℝ) * (Real.pi / 2)))]
    have hsum_rw : (2 / Real.pi) * ∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1) =
        ∑ k ∈ Finset.range m, 4 / ((2 * (k : ℝ) + 1) * Real.pi) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [Real.pi_pos.ne', hd]; ring
    have hlast_rw : (2 / Real.pi) * (1 / (2 * (m : ℝ) + 1)) =
        2 / ((2 * (m : ℝ) + 1) * Real.pi) := by
      have hd : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', hd]
    linarith [hmid, two_div_odd_pi_le_integral_abs_sinc_half_arch hm, hsum_rw, hlast_rw]
  have hstrict := oddHarmonicSum_gt_one_add_log hm
  have hpos_4pi : 0 < 4 / Real.pi ^ 2 := by positivity
  calc 4 / Real.pi ^ 2 * (1 + Real.log ((m : ℝ) + 1))
      < 4 / Real.pi ^ 2 *
          ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hstrict hpos_4pi
    _ = (2 / Real.pi) * ((2 / Real.pi) *
          ((∑ k ∈ Finset.range m, 2 / (2 * (k : ℝ) + 1)) + 1 / (2 * (m : ℝ) + 1))) := by ring
    _ ≤ (2 / Real.pi) * ∫ t in (0 : ℝ)..((N : ℝ) * (Real.pi / 2)), |Real.sinc t| := by gcongr
    _ ≤ lebesgueConst m := integral_abs_sinc_le_lebesgueConst m

/-- Strict lower bound $\frac{4}{\pi^2}\log(m + 1) < L_m$ for every $m \ge 0$. -/
theorem lebesgueConst_gt_four_div_pi_sq_mul_log (m : ℕ) :
    4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) < lebesgueConst m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  exact (mul_lt_mul_of_pos_left (by linarith) (by positivity : 0 < 4 / Real.pi ^ 2)).trans
    (lebesgueConst_gt_four_div_pi_sq_mul_one_add_log (Nat.one_le_iff_ne_zero.mpr hm0))

/-- Explicit uniform bound $|L_m^+ - \frac{4}{\pi^2}\log(m + 1)| \le 4$ for every $m \ge 0$. -/
theorem abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le (m : ℕ) :
    |analyticLebesgueConst m - 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)| ≤ 4 := by
  have h4pos : 0 < 4 / Real.pi ^ 2 := by positivity
  have h4lt1 : 4 / Real.pi ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [Nat.cast_mul, Nat.cast_two, analyticLebesgueConst_two_mul]
    have hlb := lebesgueConst_gt_four_div_pi_sq_mul_one_add_log hk
    have hub := lebesgueConst_le_three_add_four_div_pi_sq_mul_log k
    have hlog_ub : Real.log (2 * (k : ℝ) + 1) < Real.log 2 + Real.log ((k : ℝ) + 1) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_lt_log (by positivity) (by linarith)
    have hlog_lb : Real.log ((k : ℝ) + 1) ≤ Real.log (2 * (k : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hdisc := abs_analyticLebesgueConst_two_mul_add_one_sub_le 0
      simp only [mul_zero, zero_add, lebesgueConst_zero, abs_le] at hdisc
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      simp only [mul_zero, zero_add, Nat.cast_one]
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h12, abs_le]
      refine ⟨?_, ?_⟩ <;> nlinarith [hdisc.1, hdisc.2]
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hdisc := abs_le.mp (abs_analyticLebesgueConst_two_mul_add_one_sub_le k)
    have hlb := lebesgueConst_gt_four_div_pi_sq_mul_one_add_log hk
    have hub := lebesgueConst_le_three_add_four_div_pi_sq_mul_log k
    have hcast : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    have hlog_eq : Real.log (((2 * k + 1 : ℕ) : ℝ) + 1) =
        Real.log 2 + Real.log ((k : ℝ) + 1) := by
      rw [hcast, Real.log_mul two_ne_zero (by positivity)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [hlog_eq, abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [hdisc.1, hdisc.2]

/-- Boundedness of the sequence $m \mapsto L_m^+ - \frac{4}{\pi^2}\log(m + 1)$ in $\mathbb{R}$. -/
theorem isBounded_range_analyticLebesgueConst_sub_log :
    Bornology.IsBounded (Set.range fun m : ℕ ↦
      analyticLebesgueConst m - 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)) := by
  rw [Metric.isBounded_range_iff]
  refine ⟨8, fun m n ↦ ?_⟩
  rw [Real.dist_eq]
  have hm := abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le m
  have hn := abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le n
  linarith [abs_sub (analyticLebesgueConst m - 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1))
    (analyticLebesgueConst n - 4 / Real.pi ^ 2 * Real.log ((n : ℝ) + 1))]

/-- Uniform positive lower bound $L_{2m}^+ - \frac{4}{\pi^2}\log(2m + 1) >
\frac{4}{\pi^2}(1 - \log 2)$ for every $m \ge 1$. -/
theorem analyticLebesgueConst_two_mul_sub_log_gt {m : ℕ} (hm : 1 ≤ m) :
    4 / Real.pi ^ 2 * (1 - Real.log 2) <
      analyticLebesgueConst (2 * m) - 4 / Real.pi ^ 2 * Real.log ((2 * m : ℝ) + 1) := by
  rw [analyticLebesgueConst_two_mul]
  have h1 := lebesgueConst_gt_four_div_pi_sq_mul_one_add_log hm
  have hlog : Real.log ((2 * m : ℝ) + 1) < Real.log 2 + Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_lt_log (by positivity) (by linarith)
  have h4 : 0 < 4 / Real.pi ^ 2 := by positivity
  nlinarith

/-- Positivity chain $0 < \frac{4}{\pi^2}(1 - \log 2) < L_{2m}^+ - \frac{4}{\pi^2}\log(2m + 1)$ for
every $m \ge 1$. -/
theorem analyticLebesgueConst_two_mul_sub_log_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < 4 / Real.pi ^ 2 * (1 - Real.log 2) ∧
      4 / Real.pi ^ 2 * (1 - Real.log 2) <
        analyticLebesgueConst (2 * m) - 4 / Real.pi ^ 2 * Real.log ((2 * m : ℝ) + 1) :=
  ⟨mul_pos (by positivity) (by linarith [Real.log_two_lt_d9]),
    analyticLebesgueConst_two_mul_sub_log_gt hm⟩

/-- $L_m^+ - \frac{4}{\pi^2}\log(m + 1)$ does not tend to $0$ as $m \to \infty$. -/
theorem not_tendsto_analyticLebesgueConst_sub_log_zero :
    ¬ Tendsto (fun m : ℕ ↦ analyticLebesgueConst m - 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1))
      atTop (𝓝 0) := by
  intro ht
  have hsub : Tendsto
      (fun m : ℕ ↦
        analyticLebesgueConst (2 * m) - 4 / Real.pi ^ 2 * Real.log (((2 * m : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun m ↦ by dsimp; omega) tendsto_id)
  let c : ℝ := 4 / Real.pi ^ 2 * (1 - Real.log 2)
  obtain ⟨hc_pos, _⟩ := analyticLebesgueConst_two_mul_sub_log_pos (m := 1) le_rfl
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsub) c hc_pos
  have hm : 1 ≤ max N 1 := le_max_right _ _
  have hlt := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, Nat.cast_mul, Nat.cast_two] at hlt
  have hgtN := analyticLebesgueConst_two_mul_sub_log_gt hm
  dsimp only [c] at hlt
  linarith [le_abs_self (analyticLebesgueConst (2 * max N 1) -
    4 / Real.pi ^ 2 * Real.log (2 * ((max N 1 : ℕ) : ℝ) + 1))]

/-- Exact logarithmic asymptotic $\lim_{m \to \infty} \frac{L_m}{\log(m + 1)} = \frac{4}{\pi^2}$. -/
theorem tendsto_lebesgueConst_div_log :
    Tendsto (fun m : ℕ ↦ lebesgueConst m / Real.log ((m : ℝ) + 1)) atTop
      (𝓝 (4 / Real.pi ^ 2)) := by
  have hlog_atTop : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h30 : Tendsto (fun m : ℕ ↦ 4 / Real.pi ^ 2 + 3 / Real.log ((m : ℝ) + 1)) atTop
      (𝓝 (4 / Real.pi ^ 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h30 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hlog_pos : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    exact (le_div_iff₀ hlog_pos).mpr (lebesgueConst_gt_four_div_pi_sq_mul_log m).le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hlog_pos : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    rw [div_le_iff₀ hlog_pos]
    linarith [lebesgueConst_le_three_add_four_div_pi_sq_mul_log m,
      div_mul_cancel₀ (3 : ℝ) hlog_pos.ne']

/-- Exact logarithmic asymptotic $\lim_{m \to \infty} \frac{L_m^+}{\log(m + 1)} =
\frac{4}{\pi^2}$. -/
theorem tendsto_analyticLebesgueConst_div_log :
    Tendsto (fun m : ℕ ↦ analyticLebesgueConst m / Real.log ((m : ℝ) + 1)) atTop
      (𝓝 (4 / Real.pi ^ 2)) := by
  have hlog_atTop : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiv2_atTop : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 * B, fun k hk ↦ by omega⟩
  have hratio_log : Tendsto
      (fun k : ℕ ↦ Real.log (((k / 2 : ℕ) : ℝ) + 1) / Real.log ((k : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hlog_pos : 0 < Real.log ((k : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hmul : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by omega : k + 1 ≤ 2 * (k / 2 + 1))
      have hlg : Real.log ((k : ℝ) + 1) - Real.log 2 ≤ Real.log (((k / 2 : ℕ) : ℝ) + 1) := by
        have h := Real.log_le_log (by positivity) hmul
        rw [Real.log_mul two_ne_zero (by positivity)] at h; linarith
      have hdiv_le : (Real.log ((k : ℝ) + 1) - Real.log 2) / Real.log ((k : ℝ) + 1) ≤
          Real.log (((k / 2 : ℕ) : ℝ) + 1) / Real.log ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hlg hlog_pos.le
      rwa [sub_div, div_self hlog_pos.ne'] at hdiv_le
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hlog_pos : 0 < Real.log ((k : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      exact (div_le_one hlog_pos).mpr (Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : k / 2 + 1 ≤ k + 1)))
  have hmain : Tendsto
      (fun k : ℕ ↦ lebesgueConst (k / 2) / Real.log ((k : ℝ) + 1)) atTop
      (𝓝 (4 / Real.pi ^ 2)) := by
    have h1 := (tendsto_lebesgueConst_div_log.comp hdiv2_atTop).mul hratio_log
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog2 : Real.log (((k / 2 : ℕ) : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k / 2 + 1))).ne'
    dsimp [Function.comp_def]; field_simp [hlog2]
  have hdiff : Tendsto
      (fun k : ℕ ↦ (analyticLebesgueConst k - lebesgueConst (k / 2)) / Real.log ((k : ℝ) + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog_atTop :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / Real.log ((k : ℝ) + 1)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hlog_pos : 0 < Real.log ((k : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right
      (abs_analyticLebesgueConst_sub_lebesgueConst_div_two_le k) hlog_pos.le
  have hsum := hdiff.add hmain
  rw [zero_add] at hsum
  exact hsum.congr fun k ↦ by ring

end Circle

/-! ### 5. Lozinski–Kharshiladze Polytorus Box and Cube Formulas -/

/-- Anisotropic symmetric box $\prod_{j=1}^n \{-m_j, \dots, m_j\} \subseteq \mathbb{Z}^n$ in
`Fin n → ℤ`. -/
def torusSymBox {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (-(m j : ℤ)) (m j : ℤ)

theorem torusSymBox_def {n : ℕ} (m : Fin n → ℕ) :
    torusSymBox m = Fintype.piFinset fun j ↦ Finset.Icc (-(m j : ℤ)) (m j : ℤ) := by
  rw [torusSymBox]

@[simp, grind =]
theorem mem_torusSymBox {n : ℕ} {m : Fin n → ℕ} {α : Fin n → ℤ} :
    α ∈ torusSymBox m ↔ ∀ j : Fin n, |α j| ≤ (m j : ℤ) := by
  simp [torusSymBox_def, abs_le]

@[simp]
theorem card_torusSymBox {n : ℕ} (m : Fin n → ℕ) :
    (torusSymBox m).card = ∏ j : Fin n, (2 * m j + 1) := by
  rw [torusSymBox_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]; omega

@[simp]
theorem torusSymBox_const (m n : ℕ) :
    torusSymBox (fun _ : Fin n ↦ m) = torusSymLInfBall m n := by
  rw [torusSymBox_def, torusSymLInfBall_def]

/-- Anisotropic analytic box $\prod_{j=1}^n \{0, \dots, m_j\} \subseteq \mathbb{Z}^n$ in
`Fin n → ℤ`. -/
def torusAnalyticBox {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Icc 0 (m j : ℤ)

theorem torusAnalyticBox_def {n : ℕ} (m : Fin n → ℕ) :
    torusAnalyticBox m = Fintype.piFinset fun j ↦ Finset.Icc 0 (m j : ℤ) := by
  rw [torusAnalyticBox]

@[simp, grind =]
theorem mem_torusAnalyticBox {n : ℕ} {m : Fin n → ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticBox m ↔ ∀ j : Fin n, 0 ≤ α j ∧ α j ≤ (m j : ℤ) := by
  simp [torusAnalyticBox_def]

@[simp]
theorem card_torusAnalyticBox {n : ℕ} (m : Fin n → ℕ) :
    (torusAnalyticBox m).card = ∏ j : Fin n, (m j + 1) := by
  rw [torusAnalyticBox_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]; omega

@[simp]
theorem torusAnalyticBox_const (m n : ℕ) :
    torusAnalyticBox (fun _ : Fin n ↦ m) = torusAnalyticLInfBall m n := by
  rw [torusAnalyticBox_def, torusAnalyticLInfBall_def]

namespace MeasureTheory

/-- Lozinski–Kharshiladze anisotropic symmetric box $L^1$ formula
$\int_{\mathbb{T}^n} |\sum_{\alpha \in \prod_j \{-m_j,\dots,m_j\}} z^\alpha|\,d\mu =
\prod_{j=1}^n L_{m_j}$. -/
theorem integral_norm_torusSymBox {n : ℕ} (m : Fin n → ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusSymBox m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) =
      ∏ j : Fin n, Circle.lebesgueConst (m j) := by
  have hpt : ∀ z : Fin n → Circle,
      ‖∑ α ∈ torusSymBox m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖ =
        ∏ j : Fin n, ‖Circle.symDirichletKernel (m j) (z j)‖ := fun z ↦ by
    rw [torusSymBox_def,
      ← Finset.prod_univ_sum _ (fun (j : Fin n) (k : ℤ) ↦ (z j : ℂ) ^ k), norm_prod]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg norm (Circle.symDirichletKernel_def _ _).symm
  simp_rw [hpt, Circle.lebesgueConst_def]
  exact Circle.integral_haarProb_pi_prod_eq _ fun j ↦
    (Circle.continuous_symDirichletKernel (m j)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Lozinski–Kharshiladze anisotropic analytic box $L^1$ formula
$\int_{\mathbb{T}^n} |\sum_{\alpha \in \prod_j \{0,\dots,m_j\}} z^\alpha|\,d\mu =
\prod_{j=1}^n L_{m_j}^+$. -/
theorem integral_norm_torusAnalyticBox {n : ℕ} (m : Fin n → ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusAnalyticBox m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) =
      ∏ j : Fin n, Circle.analyticLebesgueConst (m j) := by
  have hkernel : ∀ k : ℕ, ∀ w : Circle,
      ∑ r ∈ Finset.Icc 0 (k : ℤ), (w : ℂ) ^ r = Circle.analyticDirichletKernel k w := fun k w ↦ by
    rw [Circle.analyticDirichletKernel_def]
    refine Finset.sum_bij (fun r _ ↦ r.toNat)
      (fun r hr ↦ Finset.mem_range.mpr (by grind [Finset.mem_Icc.mp hr]))
      (fun a ha b hb hab ↦ by grind [Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb])
      (fun s hs ↦ ⟨(s : ℤ), Finset.mem_Icc.mpr ⟨Nat.cast_nonneg s,
        by grind [Finset.mem_range.mp hs]⟩, Int.toNat_natCast s⟩)
      fun r hr ↦ by
        rw [← zpow_natCast (w : ℂ), Int.toNat_of_nonneg (Finset.mem_Icc.mp hr).1]
  have hpt : ∀ z : Fin n → Circle,
      ‖∑ α ∈ torusAnalyticBox m, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖ =
        ∏ j : Fin n, ‖Circle.analyticDirichletKernel (m j) (z j)‖ := fun z ↦ by
    rw [torusAnalyticBox_def,
      ← Finset.prod_univ_sum _ (fun (j : Fin n) (k : ℤ) ↦ (z j : ℂ) ^ k), norm_prod]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg norm (hkernel (m j) (z j))
  simp_rw [hpt, Circle.analyticLebesgueConst_def]
  exact Circle.integral_haarProb_pi_prod_eq _ fun j ↦
    (Circle.continuous_analyticDirichletKernel (m j)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Isotropic symmetric cube $L^1$ formula
$\int_{\mathbb{T}^n} |\sum_{\alpha \in J_\infty(\le m, n)} z^\alpha|\,d\mu = L_m^n$. -/
theorem integral_norm_torusSymLInfBall (m n : ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusSymLInfBall m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) =
      Circle.lebesgueConst m ^ n := by
  simpa [torusSymBox_const] using integral_norm_torusSymBox (fun _ : Fin n ↦ m)

/-- Isotropic analytic cube $L^1$ formula
$\int_{\mathbb{T}^n} |\sum_{\alpha \in \Lambda_\infty(\le m, n)} z^\alpha|\,d\mu = (L_m^+)^n$. -/
theorem integral_norm_torusAnalyticLInfBall (m n : ℕ) :
    (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusAnalyticLInfBall m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) =
      Circle.analyticLebesgueConst m ^ n := by
  simpa [torusAnalyticBox_const] using integral_norm_torusAnalyticBox (fun _ : Fin n ↦ m)

/-- Asymptotic $\lim_{m \to \infty} \int_{\mathbb{T}^n} |D_{J_\infty(\le m, n)}|\,d\mu /
(\log(m + 1))^n = (4 / \pi^2)^n$. -/
theorem tendsto_integral_norm_torusSymLInfBall_div_log_pow (n : ℕ) :
    Tendsto (fun m : ℕ ↦
      (∫ z : Fin n → Circle,
        ‖∑ α ∈ torusSymLInfBall m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin n → Circle)) /
        Real.log ((m : ℝ) + 1) ^ n)
      atTop (𝓝 ((4 / Real.pi ^ 2) ^ n)) := by
  simp_rw [integral_norm_torusSymLInfBall, ← div_pow]
  exact Circle.tendsto_lebesgueConst_div_log.pow n

/-- Asymptotic $\lim_{m \to \infty} \int_{\mathbb{T}^n} |D_{\Lambda_\infty(\le m, n)}|\,d\mu /
(\log(m + 1))^n = (4 / \pi^2)^n$. -/
theorem tendsto_integral_norm_torusAnalyticLInfBall_div_log_pow (n : ℕ) :
    Tendsto (fun m : ℕ ↦
      (∫ z : Fin n → Circle,
        ‖∑ α ∈ torusAnalyticLInfBall m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin n → Circle)) /
        Real.log ((m : ℝ) + 1) ^ n)
      atTop (𝓝 ((4 / Real.pi ^ 2) ^ n)) := by
  simp_rw [integral_norm_torusAnalyticLInfBall, ← div_pow]
  exact Circle.tendsto_analyticLebesgueConst_div_log.pow n

end MeasureTheory

namespace PontryaginDual

open PaperLib.PontryaginDual

/-- Lozinski–Kharshiladze projection-constant formula for the anisotropic symmetric box on
`Fin n → Circle`:
$\lambda_{\mathbb{C}}(C_{\prod_j \{-m_j, \dots, m_j\}}(\mathbb{T}^n)) = \prod_{j=1}^n L_{m_j}$. -/
theorem projectionConstant_torusSymBox {n : ℕ} (m : Fin n → ℕ) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusSymBox m))) =
      ∏ j : Fin n, ENNReal.ofReal (Circle.lebesgueConst (m j)) := by
  rw [projectionConstant_trigPolySubmodule_torusSpectrum, MeasureTheory.integral_norm_torusSymBox,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Circle.lebesgueConst_nonneg (m j)]

/-- Lozinski–Kharshiladze projection-constant formula for the anisotropic analytic box on
`Fin n → Circle`:
$\lambda_{\mathbb{C}}(C_{\prod_j \{0, \dots, m_j\}}(\mathbb{T}^n)) = \prod_{j=1}^n L_{m_j}^+$. -/
theorem projectionConstant_torusAnalyticBox {n : ℕ} (m : Fin n → ℕ) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusAnalyticBox m))) =
      ∏ j : Fin n, ENNReal.ofReal (Circle.analyticLebesgueConst (m j)) := by
  rw [projectionConstant_trigPolySubmodule_torusSpectrum,
    MeasureTheory.integral_norm_torusAnalyticBox,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Circle.analyticLebesgueConst_nonneg (m j)]

/-- Projection-constant formula for the isotropic symmetric cube $J_\infty(\le m, n)$ on
`Fin n → Circle`: $\lambda_{\mathbb{C}}(C_{J_\infty(\le m, n)}(\mathbb{T}^n)) = L_m^n$. -/
theorem projectionConstant_torusSymLInfBall (m n : ℕ) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusSymLInfBall m n))) =
      ENNReal.ofReal (Circle.lebesgueConst m) ^ n := by
  rw [← torusSymBox_const, projectionConstant_torusSymBox, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Projection-constant formula for the isotropic analytic cube $\Lambda_\infty(\le m, n)$ on
`Fin n → Circle`: $\lambda_{\mathbb{C}}(C_{\Lambda_\infty(\le m, n)}(\mathbb{T}^n)) = (L_m^+)^n$. -/
theorem projectionConstant_torusAnalyticLInfBall (m n : ℕ) :
    NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m n))) =
      ENNReal.ofReal (Circle.analyticLebesgueConst m) ^ n := by
  rw [← torusAnalyticBox_const, projectionConstant_torusAnalyticBox, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end PontryaginDual

end

end
