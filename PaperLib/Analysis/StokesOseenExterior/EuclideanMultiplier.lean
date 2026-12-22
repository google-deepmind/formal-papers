module

public import PaperLib.Analysis.StokesOseenExterior.LatticeAmplification
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Euclidean Fourier Multiplier Operators, Lizorkin Symbol Class, and Oseen Symbols

This module establishes the (under standard Lean axioms) harmonic-analytic foundations for Euclidean
$(L^q, L^s)$
Fourier multipliers, Lizorkin's anisotropic symbol class on $\mathbb{R}_*^d$, and $n$-dimensional
anisotropic Oseen scaling exponents and stationary dispersion symbols:

1. **Euclidean Fourier multiplier operators and $(L^q, L^s)$ boundedness**: the concrete operator
   $T_m g = \mathcal{F}_{\mathbb{R}^d}^{-1}[m \, \mathcal{F}_{\mathbb{R}^d} g]$ on Schwartz
   functions $\mathcal{S}(\mathbb{R}^d; \mathbb{C})$ (`TauCeti.PDE.euclideanFourierMultiplierOp`),
   algebraic linearity laws, exact Fourier inversion $T_1 g = g$, the $(L^q, L^s)$ multiplier
   predicate (`TauCeti.PDE.IsEuclideanLpMultiplier`), closure under scaling and addition, positive
   and negative witnesses, and the sharp dilation-scaling counterexample showing that the unit
   symbol $m \equiv 1$ is never an $(L^q, L^s)$ multiplier for $d \ge 1$ and $0 < q \ne s$.
2. **Anisotropic Lizorkin symbol class**: the open complement of the coordinate hyperplanes
   $\mathbb{R}_*^d = \{\xi \in \mathbb{R}^d \mid \forall i, \xi_i \ne 0\}$
   (`TauCeti.PDE.nonZeroCoordSet`), binary multi-indices $\{0, 1\}^d$
   (`TauCeti.PDE.IsBinaryMultiIndex`), Lizorkin's fractional symbol condition of order
   $\beta \in [0, 1)$ (`TauCeti.PDE.SatisfiesLizorkinSymbolBound`), constant-symbol bounds at
   $\beta = 0$, bound monotonicity, and sharpness counterexamples for unbounded linear symbols and
   nonzero constants at $\beta > 0$.
3. **$n$-dimensional Oseen exponents and stationary dispersion symbols**: general-dimension
   anisotropic Oseen gradient and velocity exponents $s_1(n, q) = \frac{(n + 1) q}{n + 1 - q}$ and
   $s_2(n, q) = \frac{(n + 1) q}{n + 1 - 2q}$ (`TauCeti.PDE.oseenGradExponentDim`,
   `TauCeti.PDE.oseenFctExponentDim`) reducing at $n = 3$ to `TauCeti.PDE.oseenGradExponent` and
   `TauCeti.PDE.oseenFctExponent`, together with the stationary Oseen dispersion, gradient, and
   velocity symbols (`TauCeti.PDE.oseenDispersionDim`, `TauCeti.PDE.oseenGradSymbol`,
   `TauCeti.PDE.oseenFctSymbol`) and their zero-order anisotropic Lizorkin weight bounds with exact
   $\lambda^{-1/(n+1)}$ and $\lambda^{-2/(n+1)}$ scaling.

## Main declarations

* `TauCeti.PDE.euclideanFourierMultiplierOp`, `TauCeti.PDE.IsEuclideanLpMultiplier`,
  `TauCeti.PDE.euclideanFourierMultiplierOp_const_one`,
  `TauCeti.PDE.isEuclideanLpMultiplier_const_one`,
  `TauCeti.PDE.IsEuclideanLpMultiplier.mono_const`,
  `TauCeti.PDE.IsEuclideanLpMultiplier.smul`, `TauCeti.PDE.IsEuclideanLpMultiplier.add`,
  `TauCeti.PDE.not_isEuclideanLpMultiplier_const_one_of_ne`: Euclidean Fourier multiplier operator,
  $(L^q, L^s)$ multiplier predicate, Fourier inversion, algebraic closure, and dilation-scaling
  sharpness counterexample.
* `TauCeti.PDE.nonZeroCoordSet`, `TauCeti.PDE.isOpen_nonZeroCoordSet`,
  `TauCeti.PDE.IsBinaryMultiIndex`, `TauCeti.PDE.SatisfiesLizorkinSymbolBound`,
  `TauCeti.PDE.satisfiesLizorkinSymbolBound_const`,
  `TauCeti.PDE.not_satisfiesLizorkinSymbolBound_coord`,
  `TauCeti.PDE.not_satisfiesLizorkinSymbolBound_const_of_pos`: open nonzero-coordinate domain,
  binary multi-indices, Lizorkin symbol bound, and positive/negative sharpness witnesses.
* `TauCeti.PDE.oseenGradExponentDim`, `TauCeti.PDE.oseenFctExponentDim`,
  `TauCeti.PDE.oseenDispersionDim`, `TauCeti.PDE.oseenGradSymbol`, `TauCeti.PDE.oseenFctSymbol`,
  `TauCeti.PDE.prod_abs_rpow_mul_norm_oseenGradSymbol_le`,
  `TauCeti.PDE.prod_abs_rpow_mul_norm_oseenFctSymbol_le`: general-dimension anisotropic Oseen
  exponents, stationary Oseen Fourier symbols, and zero-order Lizorkin weight estimates.
-/

public section

noncomputable section

namespace TauCeti.PDE

/-! ### Euclidean Fourier Multiplier Operators and $(L^q, L^s)$ Boundedness -/

section EuclideanFourierMultipliers

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap

/-- Concrete Euclidean Fourier multiplier operator
$T_m \varphi = \mathcal{F}_{\mathbb{R}^d}^{-1}[m \, \mathcal{F}_{\mathbb{R}^d} \varphi]$ acting on
Schwartz functions $\varphi \in \mathcal{S}(\mathbb{R}^d; \mathbb{C})$. -/
def euclideanFourierMultiplierOp {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕⁻ (fun ξ ↦ m ξ * 𝓕 φ ξ)

/-- Definitional unfolding of `euclideanFourierMultiplierOp`. -/
lemma euclideanFourierMultiplierOp_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp m φ = 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 φ ξ) := by rfl

/-- Pointwise evaluation of `euclideanFourierMultiplierOp` via the inverse Fourier transform. -/
@[simp, grind =]
lemma euclideanFourierMultiplierOp_apply {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanFourierMultiplierOp m φ x = 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 φ ξ) x := by rfl

/-- The zero symbol $m \equiv 0$ induces the zero Fourier multiplier operator on
$\mathcal{S}(\mathbb{R}^d; \mathbb{C})$. -/
@[simp]
theorem euclideanFourierMultiplierOp_zero {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp (0 : EuclideanSpace ℝ (Fin d) → ℂ) φ = 0 := by
  have hz : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (0 : EuclideanSpace ℝ (Fin d) → ℂ) ξ * 𝓕 φ ξ) =
      ((0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext ξ; simp
  rw [euclideanFourierMultiplierOp_def, hz, ← SchwartzMap.fourierInv_coe 0]
  simp

/-- Every Euclidean Fourier multiplier operator maps the zero Schwartz function to zero. -/
@[simp]
theorem euclideanFourierMultiplierOp_zero_right {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclideanFourierMultiplierOp m 0 = 0 := by
  have hz : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      m ξ * 𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ) =
      ((0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext ξ; simp
  rw [euclideanFourierMultiplierOp_def, hz, ← SchwartzMap.fourierInv_coe 0]
  simp

/-- Exact Fourier inversion for the constant unit symbol $m \equiv 1$: for every Schwartz function
$\varphi \in \mathcal{S}(\mathbb{R}^d; \mathbb{C})$, $T_1 \varphi = \varphi$. -/
@[simp]
theorem euclideanFourierMultiplierOp_const_one {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp (fun _ ↦ 1) φ = (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hmul : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ) * 𝓕 φ ξ) =
      ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext ξ; simp
  rw [euclideanFourierMultiplierOp_def, hmul, ← SchwartzMap.fourierInv_coe (𝓕 φ),
    FourierPair.fourierInv_fourier_eq φ]

/-- Scalar homogeneity of `euclideanFourierMultiplierOp` in the symbol $m$. -/
theorem euclideanFourierMultiplierOp_smul {d : ℕ} (c : ℂ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp (c • m) φ = c • euclideanFourierMultiplierOp m φ := by
  ext x
  rw [euclideanFourierMultiplierOp_apply, Pi.smul_apply, smul_eq_mul,
    euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul, Pi.smul_apply]
  rw [← integral_const_mul]
  congr 1; ext ξ; ring

/-- Action of a constant symbol $m \equiv c$: $T_c \varphi = c \cdot \varphi$. -/
theorem euclideanFourierMultiplierOp_const {d : ℕ} (c : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp (fun _ ↦ c) φ = c • (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have h : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = c • (fun _ ↦ (1 : ℂ)) := by
    ext ξ; simp
  rw [h, euclideanFourierMultiplierOp_smul, euclideanFourierMultiplierOp_const_one]

/-- Additivity of `euclideanFourierMultiplierOp` in the symbol for integrable frequency products. -/
theorem euclideanFourierMultiplierOp_add {d : ℕ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (h₁ : Integrable (fun ξ ↦ m₁ ξ * 𝓕 φ ξ) volume)
    (h₂ : Integrable (fun ξ ↦ m₂ ξ * 𝓕 φ ξ) volume) :
    euclideanFourierMultiplierOp (m₁ + m₂) φ =
      euclideanFourierMultiplierOp m₁ φ + euclideanFourierMultiplierOp m₂ φ := by
  ext x
  rw [euclideanFourierMultiplierOp_apply, Pi.add_apply, euclideanFourierMultiplierOp_apply,
    euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hint (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume) :
      Integrable (fun ξ ↦ Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 φ ξ)) volume := by
    refine hm.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable).smul
        hm.aestronglyMeasurable
    · simp [Circle.smul_def, Circle.norm_coe]
  rw [← integral_add (hint m₁ h₁) (hint m₂ h₂)]
  congr 1; ext ξ; simp only [Circle.smul_def, smul_eq_mul, Pi.add_apply]; ring

/-- Boundedness of a symbol $m : \mathbb{R}^d \to \mathbb{C}$ as an
$(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier multiplier on Schwartz functions with operator
norm bound $C \ge 0$, guarded by frequency integrability and output $L^s$ membership. -/
def IsEuclideanLpMultiplier (d : ℕ) (q s C : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  0 ≤ C ∧
    ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume ∧
      MemLp (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ∧
      lpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ≤
        C * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume

/-- Unfolding characterization of `IsEuclideanLpMultiplier`. -/
@[simp, grind =]
lemma isEuclideanLpMultiplier_iff {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsEuclideanLpMultiplier d q s C m ↔
      0 ≤ C ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume ∧
          MemLp (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ∧
          lpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ≤
            C * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := Iff.rfl

/-- The zero symbol is an $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier multiplier with constant
$C = 0$. -/
theorem isEuclideanLpMultiplier_zero (d : ℕ) (q s : ℝ) :
    IsEuclideanLpMultiplier d q s 0 0 := by
  refine ⟨le_rfl, fun φ ↦ ⟨by simp, ?_, ?_⟩⟩ <;>
    rw [euclideanFourierMultiplierOp_zero] <;> [exact MemLp.zero; simp]

/-- The unit symbol $m \equiv 1$ is an $(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$ Fourier multiplier
with constant $C = 1$ for every $q > 0$. -/
theorem isEuclideanLpMultiplier_const_one (d : ℕ) {q : ℝ} (hq : 0 < q) :
    IsEuclideanLpMultiplier d q q 1 (fun _ ↦ 1) := by
  refine ⟨zero_le_one, fun φ ↦ ⟨by simpa using (𝓕 φ).integrable (μ := volume), ?_, ?_⟩⟩ <;>
    rw [euclideanFourierMultiplierOp_const_one]
  · exact φ.memLp (ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr hq).ne' volume
  · simp

/-- Monotonicity of `IsEuclideanLpMultiplier` in the operator norm bound $C$. -/
theorem IsEuclideanLpMultiplier.mono_const {d : ℕ} {q s C₁ C₂ : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C₁ m)
    (hC : C₁ ≤ C₂) :
    IsEuclideanLpMultiplier d q s C₂ m :=
  ⟨hm.1.trans hC, fun φ ↦ ⟨(hm.2 φ).1, (hm.2 φ).2.1,
    (hm.2 φ).2.2.trans (mul_le_mul_of_nonneg_right hC lpNorm_nonneg)⟩⟩

/-- Scalar multiplication closure of `IsEuclideanLpMultiplier`. -/
theorem IsEuclideanLpMultiplier.smul {d : ℕ} {q s C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (c : ℂ) (hm : IsEuclideanLpMultiplier d q s C m) :
    IsEuclideanLpMultiplier d q s (‖c‖ * C) (c • m) := by
  refine ⟨mul_nonneg (norm_nonneg c) hm.1, fun φ ↦ ?_⟩
  obtain ⟨hint, hmem, hle⟩ := hm.2 φ
  refine ⟨?_, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hint.const_mul c
  · rw [euclideanFourierMultiplierOp_smul]; exact hmem.const_smul c
  · rw [euclideanFourierMultiplierOp_smul, lpNorm_const_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg c)

/-- Every constant complex symbol $m \equiv c$ is an $(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$
Fourier multiplier with bound $\|c\|$ for every $q > 0$. -/
theorem isEuclideanLpMultiplier_const (d : ℕ) {q : ℝ} (hq : 0 < q) (c : ℂ) :
    IsEuclideanLpMultiplier d q q ‖c‖ (fun _ ↦ c) := by
  have h := (isEuclideanLpMultiplier_const_one d hq).smul c
  simpa [mul_one, Pi.smul_def, smul_eq_mul] using h

/-- Additivity of `IsEuclideanLpMultiplier` for output exponent $s \ge 1$. -/
theorem IsEuclideanLpMultiplier.add {d : ℕ} {q s C₁ C₂ : ℝ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℂ} (hs : 1 ≤ s)
    (hm₁ : IsEuclideanLpMultiplier d q s C₁ m₁) (hm₂ : IsEuclideanLpMultiplier d q s C₂ m₂) :
    IsEuclideanLpMultiplier d q s (C₁ + C₂) (m₁ + m₂) := by
  have hs' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs
  refine ⟨add_nonneg hm₁.1 hm₂.1, fun φ ↦ ?_⟩
  obtain ⟨hint₁, hmem₁, hle₁⟩ := hm₁.2 φ
  obtain ⟨hint₂, hmem₂, hle₂⟩ := hm₂.2 φ
  refine ⟨?_, ?_, ?_⟩
  · exact (hint₁.add hint₂).congr (Filter.EventuallyEq.of_eq (funext fun ξ ↦ by
      simp only [Pi.add_apply, add_mul]))
  · rw [euclideanFourierMultiplierOp_add hint₁ hint₂]; exact hmem₁.add hmem₂
  · rw [euclideanFourierMultiplierOp_add hint₁ hint₂]
    calc lpNorm (euclideanFourierMultiplierOp m₁ φ + euclideanFourierMultiplierOp m₂ φ)
          (ENNReal.ofReal s) volume
        ≤ lpNorm (euclideanFourierMultiplierOp m₁ φ) (ENNReal.ofReal s) volume +
            lpNorm (euclideanFourierMultiplierOp m₂ φ) (ENNReal.ofReal s) volume :=
          lpNorm_add_le hmem₁ hs'
      _ ≤ C₁ * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume +
            C₂ * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
          add_le_add hle₁ hle₂
      _ = (C₁ + C₂) * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
          ring

/-- Non-degenerate positive witness: for every dimension $d \in \mathbb{N}$ and exponent
$q \in \mathbb{R}$, there exists a nonzero $(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$ Fourier
multiplier. -/
theorem exists_nonzero_isEuclideanLpMultiplier (d : ℕ) (q : ℝ) :
    ∃ m : EuclideanSpace ℝ (Fin d) → ℂ, m ≠ 0 ∧ IsEuclideanLpMultiplier d q q 1 m := by
  by_cases hq : 0 < q
  · exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), isEuclideanLpMultiplier_const_one d hq⟩
  · have hq0 : ENNReal.ofReal q = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hq)
    cases d with
    | zero =>
      refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), zero_le_one, fun φ ↦
        ⟨by simp, ?_, ?_⟩⟩
      · rw [euclideanFourierMultiplierOp_const_one, hq0, memLp_zero_iff]
        exact ⟨φ.continuous.aestronglyMeasurable,
          lt_of_le_of_lt (measure_mono (Set.subset_univ _)) isCompact_univ.measure_lt_top⟩
      · rw [euclideanFourierMultiplierOp_const_one]; simp
    | succ n =>
      let m : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := Set.indicator {0} 1
      have hm_ne : m ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [m] using congrFun h 0)
      have hm_ae : m =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) := by
        filter_upwards [compl_mem_ae_iff.mpr
          (measure_singleton (0 : EuclideanSpace ℝ (Fin (n + 1))))] with ξ hξ
        exact Set.indicator_of_notMem hξ _
      refine ⟨m, hm_ne, zero_le_one, fun φ ↦ ?_⟩
      have hprod : (fun ξ ↦ m ξ * 𝓕 φ ξ) =ᵐ[volume] 0 := by
        filter_upwards [hm_ae] with ξ hξ
        simp [hξ]
      have hop : euclideanFourierMultiplierOp m φ = 0 := by
        ext x
        rw [euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Pi.zero_apply]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hprod] with ξ hξ
        simp [hξ]
      refine ⟨(integrable_zero _ _ _).congr hprod.symm, ?_, ?_⟩
      · rw [hop]; exact MemLp.zero
      · rw [hop, lpNorm_zero, one_mul]; exact lpNorm_nonneg

/-- Non-degenerate negative witness: no symbol satisfies `IsEuclideanLpMultiplier` with a strictly
negative bound $C < 0$. -/
theorem not_isEuclideanLpMultiplier_neg_const {d : ℕ} {q s C : ℝ} (hC : C < 0)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) :
    ¬ IsEuclideanLpMultiplier d q s C m :=
  fun h ↦ (not_le_of_gt hC) h.1

private lemma lpNorm_comp_smul_euclidean {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    lpNorm (fun x ↦ f (r • x)) (ENNReal.ofReal p) volume =
      r ^ (-(d : ℝ) / p) * lpNorm f (ENNReal.ofReal p) volume := by
  let c : ℝ≥0 := ⟨(r ^ d)⁻¹, by positivity⟩
  have hc_ne : c ≠ 0 := by
    intro h0; have : (r ^ d)⁻¹ = 0 := congrArg NNReal.toReal h0
    exact (inv_ne_zero (pow_ne_zero d hr.ne')) this
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hmp : MeasurePreserving (r • ·) (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((c : ℝ≥0∞) • volume) := by
    refine ⟨measurable_const_smul r, ?_⟩
    rw [Measure.map_addHaar_smul volume hr.ne', hfin, abs_of_pos (inv_pos.mpr (pow_pos hr d)),
      ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (pow_nonneg hr.le d))]
    rfl
  have heq : eLpNorm (fun x ↦ f (r • x)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) ((c : ℝ≥0∞) • volume) :=
    eLpNorm_comp_measurePreserving (hf.mono_ac Measure.smul_absolutelyContinuous) hmp
  rw [← toReal_eLpNorm, heq, eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc_ne),
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, toReal_eLpNorm]
  congr 1
  change ((r ^ d)⁻¹ : ℝ) ^ ((1 / ENNReal.ofReal p).toReal) = r ^ (-(d : ℝ) / p)
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le,
    ← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
  congr 1; ring

/-- Scaling-failure sharpness counterexample: for $d \ge 1$ and positive exponents $0 < q \ne s$,
the unit symbol $m \equiv 1$ is never an $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier
multiplier for any constant $C \in \mathbb{R}$. -/
theorem not_isEuclideanLpMultiplier_const_one_of_ne {d : ℕ} (hd : 1 ≤ d) {q s : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hqs : q ≠ s) (C : ℝ) :
    ¬ IsEuclideanLpMultiplier d q s C (fun _ ↦ 1) := by
  intro hm
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let g₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (b x : ℂ)
  have hg₀_cd : ContDiff ℝ ∞ g₀ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg₀_cs : HasCompactSupport g₀ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hpos_lp (p : ℝ) (hp : 0 < p) : 0 < lpNorm g₀ (ENNReal.ofReal p) volume := by
    have hmem : MemLp g₀ (ENNReal.ofReal p) volume :=
      (hg₀_cs.toSchwartzMap hg₀_cd).memLp (ENNReal.ofReal p)
        (ENNReal.ofReal_pos.mpr hp).ne' volume
    refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm fun h0 ↦ ?_)
    have he0 : eLpNorm g₀ (ENNReal.ofReal p) volume = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hmem.eLpNorm_lt_top.ne
    have hae : g₀ =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp he0
    have h0eq := congrFun (Measure.eq_of_ae_eq hae hg₀_cd.continuous continuous_const) 0
    simp [g₀, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h0eq
  have ha_s : 0 < lpNorm g₀ (ENNReal.ofReal s) volume := hpos_lp s hs
  have ha_q : 0 < lpNorm g₀ (ENNReal.ofReal q) volume := hpos_lp q hq
  have hscale (r : ℝ) (hr : 0 < r) :
      r ^ ((d : ℝ) * (1 / q - 1 / s)) ≤
        C * lpNorm g₀ (ENNReal.ofReal q) volume / lpNorm g₀ (ENNReal.ofReal s) volume := by
    have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ g₀ (r • x)) :=
      hg₀_cd.comp (contDiff_id.const_smul r)
    have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ g₀ (r • x)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 / r)) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hnorm : 2 < ‖r • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact (div_lt_iff₀' hr).mp hgt
      have hb0 : b (r • x) = 0 :=
        b.zero_of_le_dist (by rw [dist_zero_right]; exact hnorm.le)
      exact hx (by simp [g₀, hb0])
    let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hcs.toSchwartzMap hcd
    have hle := (hm.2 φ).2.2
    rw [euclideanFourierMultiplierOp_const_one] at hle
    change lpNorm (fun x ↦ g₀ (r • x)) (ENNReal.ofReal s) volume ≤
      C * lpNorm (fun x ↦ g₀ (r • x)) (ENNReal.ofReal q) volume at hle
    rw [lpNorm_comp_smul_euclidean hg₀_cd.continuous.aestronglyMeasurable hs hr,
      lpNorm_comp_smul_euclidean hg₀_cd.continuous.aestronglyMeasurable hq hr] at hle
    rw [le_div_iff₀ ha_s]
    have hpos_rq : 0 < r ^ ((d : ℝ) / q) := Real.rpow_pos_of_pos hr _
    have hmul := mul_le_mul_of_nonneg_left hle hpos_rq.le
    have hlhs : r ^ ((d : ℝ) / q) * (r ^ (-(d : ℝ) / s) * lpNorm g₀ (ENNReal.ofReal s) volume) =
        r ^ ((d : ℝ) * (1 / q - 1 / s)) * lpNorm g₀ (ENNReal.ofReal s) volume := by
      rw [← mul_assoc, ← Real.rpow_add hr]; congr 2; ring
    have hrhs : r ^ ((d : ℝ) / q) * (C * (r ^ (-(d : ℝ) / q) *
        lpNorm g₀ (ENNReal.ofReal q) volume)) =
        C * lpNorm g₀ (ENNReal.ofReal q) volume := by
      have hcanc : r ^ ((d : ℝ) / q) * r ^ (-(d : ℝ) / q) = 1 := by
        rw [← Real.rpow_add hr, show (d : ℝ) / q + -(d : ℝ) / q = 0 by ring, Real.rpow_zero]
      calc r ^ ((d : ℝ) / q) * (C * (r ^ (-(d : ℝ) / q) * lpNorm g₀ (ENNReal.ofReal q) volume))
          = C * ((r ^ ((d : ℝ) / q) * r ^ (-(d : ℝ) / q)) *
              lpNorm g₀ (ENNReal.ofReal q) volume) := by ring
        _ = C * lpNorm g₀ (ENNReal.ofReal q) volume := by rw [hcanc, one_mul]
    rw [hlhs, hrhs] at hmul; exact hmul
  set M := max 1
    (C * lpNorm g₀ (ENNReal.ofReal q) volume / lpNorm g₀ (ENNReal.ofReal s) volume + 1)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases lt_or_gt_of_ne hqs with hlt | hgt
  · have hα : 0 < (d : ℝ) * (1 / q - 1 / s) :=
      mul_pos hd_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hq hlt))
    let r : ℝ := M ^ (((d : ℝ) * (1 / q - 1 / s))⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hM_pos _
    have hpow : r ^ ((d : ℝ) * (1 / q - 1 / s)) = M := by
      dsimp [r]; rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    linarith [hscale r hr_pos, le_max_right 1
      (C * lpNorm g₀ (ENNReal.ofReal q) volume / lpNorm g₀ (ENNReal.ofReal s) volume + 1)]
  · have hα : 0 < (d : ℝ) * (1 / s - 1 / q) :=
      mul_pos hd_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hs hgt))
    let r : ℝ := (M ^ (((d : ℝ) * (1 / s - 1 / q))⁻¹))⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
    have hpow : r ^ ((d : ℝ) * (1 / q - 1 / s)) = M := by
      dsimp [r]
      rw [Real.inv_rpow (Real.rpow_nonneg hM_pos.le _),
        ← Real.rpow_neg (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
        show ((d : ℝ) * (1 / s - 1 / q))⁻¹ * -((d : ℝ) * (1 / q - 1 / s)) = 1 by
          field_simp [hα.ne']; ring, Real.rpow_one]
    linarith [hscale r hr_pos, le_max_right 1
      (C * lpNorm g₀ (ENNReal.ofReal q) volume / lpNorm g₀ (ENNReal.ofReal s) volume + 1)]

end EuclideanFourierMultipliers

/-! ### Anisotropic Lizorkin Symbol Class -/

section LizorkinSymbolClass

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

/-- The open complement of the coordinate hyperplanes
$\mathbb{R}_*^d = \{\xi \in \mathbb{R}^d \mid \forall j,\, \xi_j \ne 0\}$. -/
def nonZeroCoordSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ∀ j : Fin d, ξ j ≠ 0}

/-- Definitional unfolding of `nonZeroCoordSet`. -/
lemma nonZeroCoordSet_def (d : ℕ) :
    nonZeroCoordSet d = {ξ : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, ξ j ≠ 0} := by rfl

/-- Membership in `nonZeroCoordSet d` means every coordinate is nonzero. -/
@[simp, grind =]
lemma mem_nonZeroCoordSet {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ nonZeroCoordSet d ↔ ∀ j : Fin d, ξ j ≠ 0 := Iff.rfl

/-- The nonzero-coordinate set $\mathbb{R}_*^d$ is open in $\mathbb{R}^d$. -/
theorem isOpen_nonZeroCoordSet (d : ℕ) : IsOpen (nonZeroCoordSet d) := by
  rw [show nonZeroCoordSet d = ⋂ j : Fin d, {ξ | ξ j ≠ 0} by ext; simp [nonZeroCoordSet_def]]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun (PiLp.continuous_apply 2 _ j) continuous_const

/-- Binary (square-free) multi-indices $\alpha \in \{0, 1\}^d$ appearing in the Marcinkiewicz and
Lizorkin Fourier multiplier conditions. -/
def IsBinaryMultiIndex {d : ℕ} (α : Fin d → ℕ) : Prop := ∀ j : Fin d, α j ≤ 1

/-- Unfolding characterization of `IsBinaryMultiIndex`. -/
@[simp, grind =]
lemma isBinaryMultiIndex_iff {d : ℕ} {α : Fin d → ℕ} :
    IsBinaryMultiIndex α ↔ ∀ j : Fin d, α j ≤ 1 := Iff.rfl

/-- The zero multi-index belongs to $\{0, 1\}^d$. -/
theorem isBinaryMultiIndex_zero (d : ℕ) : IsBinaryMultiIndex (0 : Fin d → ℕ) :=
  fun _ ↦ Nat.zero_le 1

/-- Every unit coordinate multi-index $e_j$ belongs to $\{0, 1\}^d$. -/
theorem isBinaryMultiIndex_unitMultiIndex {d : ℕ} (j : Fin d) :
    IsBinaryMultiIndex (unitMultiIndex j) := fun k ↦ by
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Non-degenerate negative witness: $2 e_0 \notin \{0, 1\}^{d + 1}$. -/
theorem not_isBinaryMultiIndex_two_unitMultiIndex (d : ℕ) :
    ¬ IsBinaryMultiIndex (2 • unitMultiIndex (0 : Fin (d + 1))) := fun h ↦
  absurd (h 0) (by simp)

/-- Lizorkin's anisotropic $(L^q, L^s)$ Fourier multiplier symbol condition with fractional shift
$\beta \in [0, 1)$ and constant $B \ge 0$ (reducing at $\beta = 0$ to the Marcinkiewicz multiplier
condition on $\mathbb{R}_*^d$):
$\bigl(\prod_{j=0}^{d-1} |\xi_j|^{\beta + \alpha_j}\bigr) \|\partial^\alpha m(\xi)\| \le B$ for
all $\alpha \in \{0, 1\}^d$ and $\xi \in \mathbb{R}_*^d$. -/
def SatisfiesLizorkinSymbolBound (d : ℕ) (β B : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  0 ≤ β ∧ β < 1 ∧ 0 ≤ B ∧
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume) ∧
    ContDiffOn ℝ (d : ℕ) m (nonZeroCoordSet d) ∧
    ∀ α : Fin d → ℕ, IsBinaryMultiIndex α → ∀ ξ ∈ nonZeroCoordSet d,
      (∏ j : Fin d, |ξ j| ^ (β + (α j : ℝ))) * ‖complexMultiIndexPartialDeriv α m ξ‖ ≤ B

/-- Unfolding characterization of `SatisfiesLizorkinSymbolBound`. -/
@[simp, grind =]
lemma satisfiesLizorkinSymbolBound_iff {d : ℕ} {β B : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} :
    SatisfiesLizorkinSymbolBound d β B m ↔
      0 ≤ β ∧ β < 1 ∧ 0 ≤ B ∧
        (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume) ∧
        ContDiffOn ℝ (d : ℕ) m (nonZeroCoordSet d) ∧
        ∀ α : Fin d → ℕ, IsBinaryMultiIndex α → ∀ ξ ∈ nonZeroCoordSet d,
          (∏ j : Fin d, |ξ j| ^ (β + (α j : ℝ))) *
            ‖complexMultiIndexPartialDeriv α m ξ‖ ≤ B := Iff.rfl

/-- The zero symbol satisfies `SatisfiesLizorkinSymbolBound` for every $\beta \in [0, 1)$ with
bound $B = 0$. -/
theorem satisfiesLizorkinSymbolBound_zero (d : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    SatisfiesLizorkinSymbolBound d β 0 0 := by
  refine ⟨hβ0, hβ1, le_rfl, fun _ ↦ by simp, contDiffOn_const, fun α _ ξ _ ↦ ?_⟩
  have hz : complexMultiIndexPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 := by
    by_cases hα : α = 0
    · subst hα; simp
    · exact complexMultiIndexPartialDeriv_const_of_ne_zero hα 0 ξ
  simp [hz]

/-- Every constant complex symbol $m \equiv c$ satisfies the Marcinkiewicz ($\beta = 0$) bound with
constant $B = \|c\|$. -/
theorem satisfiesLizorkinSymbolBound_const (d : ℕ) (c : ℂ) :
    SatisfiesLizorkinSymbolBound d 0 ‖c‖ (fun _ ↦ c) := by
  refine ⟨le_rfl, zero_lt_one, norm_nonneg c,
    fun φ ↦ ((𝓕 φ).integrable (μ := volume)).const_mul c,
    contDiffOn_const, fun α _ ξ _ ↦ ?_⟩
  by_cases hα : α = 0
  · subst hα; simp
  · rw [complexMultiIndexPartialDeriv_const_of_ne_zero hα c ξ, norm_zero, mul_zero]; positivity

/-- Monotonicity of `SatisfiesLizorkinSymbolBound` in the upper bound $B$. -/
theorem SatisfiesLizorkinSymbolBound.mono_bound {d : ℕ} {β B₁ B₂ : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : SatisfiesLizorkinSymbolBound d β B₁ m)
    (hB : B₁ ≤ B₂) :
    SatisfiesLizorkinSymbolBound d β B₂ m :=
  ⟨hm.1, hm.2.1, hm.2.2.1.trans hB, hm.2.2.2.1, hm.2.2.2.2.1,
    fun α hα ξ hξ ↦ (hm.2.2.2.2.2 α hα ξ hξ).trans hB⟩

/-- Non-degenerate positive witness: the unit symbol $m \equiv 1 \ne 0$ satisfies
`SatisfiesLizorkinSymbolBound` at $\beta = 0$ with $B = 1$. -/
theorem exists_nonzero_satisfiesLizorkinSymbolBound (d : ℕ) :
    ∃ m : EuclideanSpace ℝ (Fin d) → ℂ, m ≠ 0 ∧ SatisfiesLizorkinSymbolBound d 0 1 m :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0),
    by simpa only [norm_one] using satisfiesLizorkinSymbolBound_const d 1⟩

/-- Non-degenerate negative witness: no symbol satisfies `SatisfiesLizorkinSymbolBound` with a
strictly negative bound $B < 0$. -/
theorem not_satisfiesLizorkinSymbolBound_neg_bound {d : ℕ} {β B : ℝ} (hB : B < 0)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) :
    ¬ SatisfiesLizorkinSymbolBound d β B m :=
  fun h ↦ (not_le_of_gt hB) h.2.2.1

/-- Non-degenerate negative witness: the unbounded linear symbol $m(\xi) = \xi_0$ does not satisfy
`SatisfiesLizorkinSymbolBound` at $\beta = 0$ for any bound $B \in \mathbb{R}$. -/
theorem not_satisfiesLizorkinSymbolBound_coord (d : ℕ) (B : ℝ) :
    ¬ SatisfiesLizorkinSymbolBound (d + 1) 0 B (fun ξ ↦ (ξ 0 : ℂ)) := by
  intro hm
  let R : ℝ := max 1 (B + 1)
  have hR_pos : 0 < R := lt_max_of_lt_left zero_lt_one
  let ξ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun _ ↦ R
  have hξ : ξ ∈ nonZeroCoordSet (d + 1) := fun _ ↦ hR_pos.ne'
  have hb := hm.2.2.2.2.2 0 (isBinaryMultiIndex_zero _) ξ hξ
  simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Real.rpow_zero, Finset.prod_const_one,
    one_mul, complexMultiIndexPartialDeriv_zero, Complex.norm_real, Real.norm_eq_abs, ξ,
    abs_of_pos hR_pos] at hb
  linarith [le_max_right 1 (B + 1)]

/-- Sharpness witness for $\beta = 0$: in dimension $d \ge 1$, no nonzero constant symbol
$m \equiv c$ satisfies `SatisfiesLizorkinSymbolBound` for any strictly positive fractional order
$\beta > 0$. -/
theorem not_satisfiesLizorkinSymbolBound_const_of_pos {d : ℕ} (hd : 1 ≤ d) {β B : ℝ}
    (hβ : 0 < β) {c : ℂ} (hc : c ≠ 0) :
    ¬ SatisfiesLizorkinSymbolBound d β B (fun _ ↦ c) := by
  intro hm
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdβ : 0 < (d : ℝ) * β := mul_pos hd_pos hβ
  let M : ℝ := max 1 (B / ‖c‖ + 1)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  let R : ℝ := M ^ (((d : ℝ) * β)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hM_pos _
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ R
  have hξ : ξ ∈ nonZeroCoordSet d := fun _ ↦ hR_pos.ne'
  have hb := hm.2.2.2.2.2 0 (isBinaryMultiIndex_zero d) ξ hξ
  simp only [Pi.zero_apply, Nat.cast_zero, add_zero, complexMultiIndexPartialDeriv_zero, ξ,
    abs_of_pos hR_pos, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le] at hb
  have hRpow : R ^ (β * (d : ℝ)) = M := by
    dsimp [R]; rw [← Real.rpow_mul hM_pos.le,
      show ((d : ℝ) * β)⁻¹ * (β * (d : ℝ)) = 1 by field_simp [hdβ.ne'], Real.rpow_one]
  rw [hRpow] at hb
  have hlt : B < M * ‖c‖ := by
    have : B / ‖c‖ < M := lt_of_lt_of_le (by linarith) (le_max_right 1 (B / ‖c‖ + 1))
    exact (div_lt_iff₀ hc_pos).mp this
  linarith

end LizorkinSymbolClass

/-! ### General-$n$ Oseen Exponents and Stationary Dispersion Symbols -/

section OseenExponentsAndSymbols

/-- General-$n$ anisotropic Oseen gradient exponent
$s_1(n, q) = \frac{(n + 1) q}{n + 1 - q}$. -/
def oseenGradExponentDim (n : ℕ) (q : ℝ) : ℝ := ((n : ℝ) + 1) * q / ((n : ℝ) + 1 - q)

/-- Definitional unfolding of `oseenGradExponentDim`. -/
lemma oseenGradExponentDim_def (n : ℕ) (q : ℝ) :
    oseenGradExponentDim n q = ((n : ℝ) + 1) * q / ((n : ℝ) + 1 - q) := by rfl

/-- At $q = 0$, `oseenGradExponentDim n 0 = 0`. -/
@[simp, grind =]
theorem oseenGradExponentDim_zero (n : ℕ) : oseenGradExponentDim n 0 = 0 := by
  simp [oseenGradExponentDim_def]

/-- In dimension $n = 3$, `oseenGradExponentDim 3 q` coincides with `oseenGradExponent q`. -/
theorem oseenGradExponentDim_three (q : ℝ) :
    oseenGradExponentDim 3 q = oseenGradExponent q := by
  rw [oseenGradExponentDim_def, oseenGradExponent_def]; norm_num

/-- Strict exponent gain $q < s_1(n, q)$ for $0 < q < n + 1$. -/
theorem oseenGradExponentDim_gt (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hqn : q < (n : ℝ) + 1) :
    q < oseenGradExponentDim n q := by
  rw [oseenGradExponentDim_def, lt_div_iff₀ (by linarith)]; nlinarith

/-- Exact reciprocal-gap identity $\frac{1}{q} - \frac{1}{s_1(n, q)} = \frac{1}{n + 1}$ for
$q \ne 0, n + 1$. -/
theorem one_div_sub_one_div_oseenGradExponentDim (n : ℕ) {q : ℝ} (hq0 : q ≠ 0)
    (hqn : q ≠ (n : ℝ) + 1) :
    1 / q - 1 / oseenGradExponentDim n q = 1 / ((n : ℝ) + 1) := by
  rw [oseenGradExponentDim_def]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsub : (n : ℝ) + 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqn)
  field_simp [hq0, hden, hsub]; ring

/-- General-$n$ anisotropic Oseen velocity exponent
$s_2(n, q) = \frac{(n + 1) q}{n + 1 - 2q}$. -/
def oseenFctExponentDim (n : ℕ) (q : ℝ) : ℝ := ((n : ℝ) + 1) * q / ((n : ℝ) + 1 - 2 * q)

/-- Definitional unfolding of `oseenFctExponentDim`. -/
lemma oseenFctExponentDim_def (n : ℕ) (q : ℝ) :
    oseenFctExponentDim n q = ((n : ℝ) + 1) * q / ((n : ℝ) + 1 - 2 * q) := by rfl

/-- At $q = 0$, `oseenFctExponentDim n 0 = 0`. -/
@[simp, grind =]
theorem oseenFctExponentDim_zero (n : ℕ) : oseenFctExponentDim n 0 = 0 := by
  simp [oseenFctExponentDim_def]

/-- In dimension $n = 3$, `oseenFctExponentDim 3 q` coincides with `oseenFctExponent q`. -/
theorem oseenFctExponentDim_three (q : ℝ) :
    oseenFctExponentDim 3 q = oseenFctExponent q := by
  rw [oseenFctExponentDim_def, oseenFctExponent_def]
  have hnum : (((3 : ℕ) : ℝ) + 1) * q = 2 * (2 * q) := by norm_num; ring
  have hden : ((3 : ℕ) : ℝ) + 1 - 2 * q = 2 * (2 - q) := by norm_num; ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- Strict exponent gain $q < s_2(n, q)$ for $0 < q < (n + 1) / 2$. -/
theorem oseenFctExponentDim_gt (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hqn : q < ((n : ℝ) + 1) / 2) :
    q < oseenFctExponentDim n q := by
  rw [oseenFctExponentDim_def, lt_div_iff₀ (by linarith)]; nlinarith

/-- Exact reciprocal-gap identity $\frac{1}{q} - \frac{1}{s_2(n, q)} = \frac{2}{n + 1}$ for
$q \ne 0, (n + 1) / 2$. -/
theorem one_div_sub_one_div_oseenFctExponentDim (n : ℕ) {q : ℝ} (hq0 : q ≠ 0)
    (hqn : 2 * q ≠ (n : ℝ) + 1) :
    1 / q - 1 / oseenFctExponentDim n q = 2 / ((n : ℝ) + 1) := by
  rw [oseenFctExponentDim_def]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsub : (n : ℝ) + 1 - 2 * q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqn)
  field_simp [hq0, hden, hsub]; ring

/-- Stationary $n$-dimensional Oseen dispersion symbol
$D_\lambda(\xi) = \|\xi\|^2 + i \lambda \xi_0$ on $\mathbb{R}^n$ ($n \ge 1$). -/
def oseenDispersionDim {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.ofReal (‖ξ‖ ^ 2) + Complex.I * Complex.ofReal (lam * ξ 0)

/-- Definitional unfolding of `oseenDispersionDim`. -/
lemma oseenDispersionDim_def {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    oseenDispersionDim lam ξ =
      Complex.ofReal (‖ξ‖ ^ 2) + Complex.I * Complex.ofReal (lam * ξ 0) := by rfl

/-- Real part of `oseenDispersionDim`. -/
@[simp, grind =]
lemma re_oseenDispersionDim {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (oseenDispersionDim lam ξ).re = ‖ξ‖ ^ 2 := by
  simp [oseenDispersionDim_def, sq]

/-- Imaginary part of `oseenDispersionDim`. -/
@[simp, grind =]
lemma im_oseenDispersionDim {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (oseenDispersionDim lam ξ).im = lam * ξ 0 := by
  simp [oseenDispersionDim_def, sq]

/-- Squared modulus $\|D_\lambda(\xi)\|^2 = \|\xi\|^4 + (\lambda \xi_0)^2$. -/
theorem norm_oseenDispersionDim_sq {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖oseenDispersionDim lam ξ‖ ^ 2 = ‖ξ‖ ^ 4 + (lam * ξ 0) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_oseenDispersionDim, im_oseenDispersionDim]; ring

/-- For $\xi \ne 0$, the stationary Oseen dispersion modulus $\|D_\lambda(\xi)\|$ is strictly
positive. -/
theorem norm_oseenDispersionDim_pos_of_ne_zero {n : ℕ} [NeZero n] (lam : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    0 < ‖oseenDispersionDim lam ξ‖ := by
  have hre : ‖ξ‖ ^ 2 ≤ ‖oseenDispersionDim lam ξ‖ := by
    simpa [abs_of_nonneg (sq_nonneg ‖ξ‖)] using Complex.abs_re_le_norm (oseenDispersionDim lam ξ)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hξ)) hre

/-- Cauchy--Schwarz lower bound $\|\xi\|^2 + |\lambda \xi_0| \le \sqrt{2}\,\|D_\lambda(\xi)\|$. -/
theorem add_le_sqrt_two_mul_norm_oseenDispersionDim {n : ℕ} [NeZero n] (lam : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ 2 + |lam * ξ 0| ≤ Real.sqrt 2 * ‖oseenDispersionDim lam ξ‖ := by
  rw [← sq_le_sq₀ (add_nonneg (sq_nonneg _) (abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_oseenDispersionDim_sq]
  nlinarith [sq_nonneg (‖ξ‖ ^ 2 - |lam * ξ 0|), sq_abs (lam * ξ 0)]

/-- Stationary $n$-dimensional Oseen gradient multiplier symbol
$m^{\mathrm{grad}}_{\lambda, j}(\xi) = \frac{i \xi_j}{\|\xi\|^2 + i \lambda \xi_0}$. -/
def oseenGradSymbol {n : ℕ} [NeZero n] (lam : ℝ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Complex.I * Complex.ofReal (ξ j)) / oseenDispersionDim lam ξ

/-- Definitional unfolding of `oseenGradSymbol`. -/
lemma oseenGradSymbol_def {n : ℕ} [NeZero n] (lam : ℝ) (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    oseenGradSymbol lam j ξ =
      (Complex.I * Complex.ofReal (ξ j)) / oseenDispersionDim lam ξ := by rfl

/-- At $\xi = 0$, the Oseen gradient symbol vanishes. -/
@[simp]
theorem oseenGradSymbol_zero_right {n : ℕ} [NeZero n] (lam : ℝ) (j : Fin n) :
    oseenGradSymbol lam j 0 = 0 := by
  simp [oseenGradSymbol_def]

/-- Stationary $n$-dimensional Oseen velocity multiplier symbol
$m^{\mathrm{fct}}_\lambda(\xi) = \frac{1}{\|\xi\|^2 + i \lambda \xi_0}$. -/
def oseenFctSymbol {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  1 / oseenDispersionDim lam ξ

/-- Definitional unfolding of `oseenFctSymbol`. -/
lemma oseenFctSymbol_def {n : ℕ} [NeZero n] (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    oseenFctSymbol lam ξ = 1 / oseenDispersionDim lam ξ := by rfl

/-- At $\xi = 0$, the Oseen velocity symbol vanishes by division convention. -/
@[simp]
theorem oseenFctSymbol_zero_right {n : ℕ} [NeZero n] (lam : ℝ) :
    oseenFctSymbol (n := n) lam 0 = 0 := by
  simp [oseenFctSymbol_def, oseenDispersionDim_def]

/-- Zero-order anisotropic Lizorkin weight bound for `oseenGradSymbol` with $\lambda > 0$:
$\bigl(\prod_{i=0}^{n-1} |\xi_i|^{1/(n+1)}\bigr) \|m^{\mathrm{grad}}_{\lambda, j}(\xi)\| \le
\sqrt{2}\,\lambda^{-1/(n+1)}$. -/
theorem prod_abs_rpow_mul_norm_oseenGradSymbol_le {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * ‖oseenGradSymbol lam j ξ‖ ≤
      Real.sqrt 2 * lam ^ (-(1 / ((n : ℝ) + 1))) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [oseenGradSymbol_zero_right, norm_zero, mul_zero]; positivity
  · have hD_pos : 0 < ‖oseenDispersionDim lam ξ‖ :=
      norm_oseenDispersionDim_pos_of_ne_zero lam hξ
    rw [oseenGradSymbol_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← mul_div_assoc, div_le_iff₀ hD_pos]
    have hscaled := prod_abs_rpow_oseenGrad_le_denom j (lam⁻¹ • ξ)
    have hnorm : ‖lam⁻¹ • ξ‖ = lam⁻¹ * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hcoord (i : Fin n) : |(lam⁻¹ • ξ) i| = lam⁻¹ * |ξ i| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
    have hprod_eq : (∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j| =
        lam ^ (-(1 / ((n : ℝ) + 1))) *
          (lam ^ 2 * ((∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (1 / ((n : ℝ) + 1))) *
            |(lam⁻¹ • ξ) j|)) := by
      have hfactor : ∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (1 / ((n : ℝ) + 1)) =
          (lam⁻¹) ^ ((n : ℝ) / ((n : ℝ) + 1)) * ∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1)) := by
        simp_rw [hcoord, Real.mul_rpow (inv_nonneg.mpr hlam.le) (abs_nonneg _),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hlam.le)]
        congr 2; ring
      rw [hfactor, hcoord j, Real.inv_rpow hlam.le]
      have hl : lam ^ (-(1 / ((n : ℝ) + 1))) *
          (lam ^ 2 * ((lam ^ ((n : ℝ) / ((n : ℝ) + 1)))⁻¹ * lam⁻¹)) = 1 := by
        rw [← Real.rpow_neg hlam.le, ← Real.rpow_neg_one lam, ← Real.rpow_natCast lam 2,
          ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [show -(1 / ((n : ℝ) + 1)) + (((2 : ℕ) : ℝ) + (-((n : ℝ) / ((n : ℝ) + 1)) + -1)) = 0 by
          push_cast; field_simp [hden]; ring, Real.rpow_zero]
      calc (∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j|
          = 1 * ((∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j|) := (one_mul _).symm
        _ = (lam ^ (-(1 / ((n : ℝ) + 1))) *
              (lam ^ 2 * ((lam ^ ((n : ℝ) / ((n : ℝ) + 1)))⁻¹ * lam⁻¹))) *
              ((∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j|) := by rw [hl]
        _ = _ := by ring
    have hdenom_eq : lam ^ 2 * (‖lam⁻¹ • ξ‖ ^ 2 + |(lam⁻¹ • ξ) 0|) = ‖ξ‖ ^ 2 + |lam * ξ 0| := by
      rw [hnorm, hcoord 0, abs_mul, abs_of_pos hlam]
      field_simp [hlam.ne']
    rw [hprod_eq]
    calc lam ^ (-(1 / ((n : ℝ) + 1))) *
          (lam ^ 2 * ((∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (1 / ((n : ℝ) + 1))) * |(lam⁻¹ • ξ) j|))
        ≤ lam ^ (-(1 / ((n : ℝ) + 1))) *
            (lam ^ 2 * (‖lam⁻¹ • ξ‖ ^ 2 + |(lam⁻¹ • ξ) 0|)) := by gcongr
      _ = lam ^ (-(1 / ((n : ℝ) + 1))) * (‖ξ‖ ^ 2 + |lam * ξ 0|) := by rw [hdenom_eq]
      _ ≤ lam ^ (-(1 / ((n : ℝ) + 1))) * (Real.sqrt 2 * ‖oseenDispersionDim lam ξ‖) := by
          gcongr; exact add_le_sqrt_two_mul_norm_oseenDispersionDim lam ξ
      _ = Real.sqrt 2 * lam ^ (-(1 / ((n : ℝ) + 1))) * ‖oseenDispersionDim lam ξ‖ := by ring

/-- Zero-order anisotropic Lizorkin weight bound for `oseenFctSymbol` with $\lambda > 0$:
$\bigl(\prod_{i=0}^{n-1} |\xi_i|^{2/(n+1)}\bigr) \|m^{\mathrm{fct}}_\lambda(\xi)\| \le
\sqrt{2}\,\lambda^{-2/(n+1)}$. -/
theorem prod_abs_rpow_mul_norm_oseenFctSymbol_le {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1))) * ‖oseenFctSymbol lam ξ‖ ≤
      Real.sqrt 2 * lam ^ (-(2 / ((n : ℝ) + 1))) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [oseenFctSymbol_zero_right, norm_zero, mul_zero]; positivity
  · have hD_pos : 0 < ‖oseenDispersionDim lam ξ‖ :=
      norm_oseenDispersionDim_pos_of_ne_zero lam hξ
    rw [oseenFctSymbol_def, norm_div, norm_one, ← mul_div_assoc, mul_one, div_le_iff₀ hD_pos]
    have hscaled := prod_abs_rpow_oseenFct_le_denom (lam⁻¹ • ξ)
    have hnorm : ‖lam⁻¹ • ξ‖ = lam⁻¹ * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hcoord (i : Fin n) : |(lam⁻¹ • ξ) i| = lam⁻¹ * |ξ i| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
    have hprod_eq : (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1))) =
        lam ^ (-(2 / ((n : ℝ) + 1))) *
          (lam ^ 2 * ∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (2 / ((n : ℝ) + 1))) := by
      have hfactor : ∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (2 / ((n : ℝ) + 1)) =
          (lam⁻¹) ^ (2 * (n : ℝ) / ((n : ℝ) + 1)) * ∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1)) := by
        simp_rw [hcoord, Real.mul_rpow (inv_nonneg.mpr hlam.le) (abs_nonneg _),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hlam.le)]
        congr 2; ring
      rw [hfactor, Real.inv_rpow hlam.le]
      have hl : lam ^ (-(2 / ((n : ℝ) + 1))) *
          (lam ^ 2 * (lam ^ (2 * (n : ℝ) / ((n : ℝ) + 1)))⁻¹) = 1 := by
        rw [← Real.rpow_neg hlam.le, ← Real.rpow_natCast lam 2,
          ← Real.rpow_add hlam, ← Real.rpow_add hlam]
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [show -(2 / ((n : ℝ) + 1)) + (((2 : ℕ) : ℝ) + -(2 * (n : ℝ) / ((n : ℝ) + 1))) = 0 by
          push_cast; field_simp [hden]; ring, Real.rpow_zero]
      calc (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1)))
          = 1 * (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1))) := (one_mul _).symm
        _ = (lam ^ (-(2 / ((n : ℝ) + 1))) *
              (lam ^ 2 * (lam ^ (2 * (n : ℝ) / ((n : ℝ) + 1)))⁻¹)) *
              (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1))) := by rw [hl]
        _ = _ := by ring
    have hdenom_eq : lam ^ 2 * (‖lam⁻¹ • ξ‖ ^ 2 + |(lam⁻¹ • ξ) 0|) = ‖ξ‖ ^ 2 + |lam * ξ 0| := by
      rw [hnorm, hcoord 0, abs_mul, abs_of_pos hlam]
      field_simp [hlam.ne']
    rw [hprod_eq]
    calc lam ^ (-(2 / ((n : ℝ) + 1))) *
          (lam ^ 2 * ∏ i : Fin n, |(lam⁻¹ • ξ) i| ^ (2 / ((n : ℝ) + 1)))
        ≤ lam ^ (-(2 / ((n : ℝ) + 1))) *
            (lam ^ 2 * (‖lam⁻¹ • ξ‖ ^ 2 + |(lam⁻¹ • ξ) 0|)) := by gcongr
      _ = lam ^ (-(2 / ((n : ℝ) + 1))) * (‖ξ‖ ^ 2 + |lam * ξ 0|) := by rw [hdenom_eq]
      _ ≤ lam ^ (-(2 / ((n : ℝ) + 1))) * (Real.sqrt 2 * ‖oseenDispersionDim lam ξ‖) := by
          gcongr; exact add_le_sqrt_two_mul_norm_oseenDispersionDim lam ξ
      _ = Real.sqrt 2 * lam ^ (-(2 / ((n : ℝ) + 1))) * ‖oseenDispersionDim lam ξ‖ := by ring

end OseenExponentsAndSymbols

end TauCeti.PDE
