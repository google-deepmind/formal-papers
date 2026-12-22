module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Laplacians, Nonlocal Dirichlet Forms, and Nonlocal Maximum Principles

This module develops fractional Laplacian Fourier symbols $\sigma_s(\xi) = (2 \pi \|\xi\|)^{2 s}$,
symmetric nonnegative nonlocal jump kernels $K : X \to X \to \mathbb{R}$ and regularized fractional
kernels $K_{\varepsilon, s}(x, y) = (\|x - y\|^2 + \varepsilon^2)^{-s}$, pointwise nonlocal
operators, extended Gagliardo–Slobodeckij energies, and real bilinear nonlocal Dirichlet forms. It
proves symbol homogeneity and semigroup multiplicativity, nonlocal Green integration by parts,
Dirichlet Cauchy–Schwarz, Markovian normal contraction, positive/negative part truncation bounds,
and global and variational exterior-Dirichlet nonlocal maximum principles.

## Main declarations

* `TauCeti.PDE.fractionalLaplacianSymbol`: Fourier multiplier symbol
  $\sigma_s(\xi) = (2 \pi \|\xi\|)^{2 s}$ of $(-\Delta)^s$, together with continuity, positivity,
  scaling homogeneity, semigroup multiplicativity, and $s = 1/2, 1$ specializations.
* `TauCeti.PDE.IsSymmetricNonnegKernel`, `TauCeti.PDE.regularizedFractionalKernel`: symmetric
  nonnegative jump kernels and smooth regularized fractional kernels
  $(\|x - y\|^2 + \varepsilon^2)^{-s}$, with positive and negative witnesses on $\mathbb{R}$.
* `TauCeti.PDE.nonlocalOperator`, `TauCeti.PDE.nonlocalExtEnergy`,
  `TauCeti.PDE.nonlocalDirichletForm`: pointwise nonlocal operator $L_{\mu, K} u$, extended
  Gagliardo–Slobodeckij energy $\mathcal{E}_{\mu, K}^{\mathrm{ext}}(u) \in [0, \infty]$, and real
  bilinear nonlocal Dirichlet form $\mathcal{E}_{\mu, K}(u, v)$.
* `TauCeti.PDE.IsSymmetricNonnegKernel.integral_nonlocalOperator_mul_eq`: nonlocal Green integration
  by parts $\int_X (L_{\mu, K} u) v \, d\mu = \mathcal{E}_{\mu, K}(u, v)$ on $\sigma$-finite measure
  spaces, accompanied by integrability of both sides.
* `TauCeti.PDE.IsSymmetricNonnegKernel.sq_nonlocalDirichletForm_le`: symmetry, nonnegativity, and
  Cauchy–Schwarz inequality $\mathcal{E}_{\mu, K}(u, v)^2 \le
  \mathcal{E}_{\mu, K}(u, u) \mathcal{E}_{\mu, K}(v, v)$.
* `TauCeti.PDE.IsSymmetricNonnegKernel.nonlocalExtEnergy_comp_le`,
  `TauCeti.PDE.IsSymmetricNonnegKernel.nonlocalDirichletForm_comp_le`: Markovian normal contraction
  for $1$-Lipschitz maps $T : \mathbb{R} \to \mathbb{R}$, plus positive/negative part truncation
  inequalities.
* `TauCeti.PDE.IsSymmetricNonnegKernel.nonlocalOperator_nonneg_of_ae_le`,
  `TauCeti.PDE.IsSymmetricNonnegKernel.ae_eq_of_nonlocalOperator_nonpos_of_ae_le`: nonlocal strong
  maximum principle at a global maximum.
* `TauCeti.PDE.IsSymmetricNonnegKernel.ae_nonpos_of_nonlocalDirichletForm_posPart_nonpos`:
  variational exterior-Dirichlet nonlocal weak maximum principle, together with an active concrete
  witness on $(\mathbb{R}, \mathrm{volume}|_{[-1, 1]})$.

## References

* Bora Basa, Gabriele La Nave, Philip W. Phillips, *Nonlocal Conformal Field Theory*,
  arXiv:2011.04662 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Set
open scoped ENNReal

/-! ### Fractional Laplacian Fourier symbol and its algebraic/scaling calculus -/

section FractionalSymbol

/-- Fractional Laplacian Fourier symbol $\sigma_s(\xi) = (2 \pi \|\xi\|)^{2 s}$ of order
$s \in \mathbb{R}$ on a seminormed additive commutative group $E$. -/
def fractionalLaplacianSymbol {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (ξ : E) : ℝ :=
  (2 * Real.pi * ‖ξ‖) ^ (2 * s)

/-- Evaluation formula $\sigma_s(\xi) = (2 \pi \|\xi\|)^{2 s}$ for the fractional Laplacian
symbol. -/
@[simp, grind =]
theorem fractionalLaplacianSymbol_apply {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (ξ : E) :
    fractionalLaplacianSymbol s ξ = (2 * Real.pi * ‖ξ‖) ^ (2 * s) := rfl

/-- At order $s = 0$, the fractional Laplacian symbol is identically $1$. -/
theorem fractionalLaplacianSymbol_zero_order {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    fractionalLaplacianSymbol 0 ξ = 1 := by
  simp

/-- For $s \ge 0$, the fractional Laplacian symbol $\xi \mapsto (2 \pi \|\xi\|)^{2 s}$ is continuous
on $E$. -/
theorem continuous_fractionalLaplacianSymbol {E : Type*} [SeminormedAddCommGroup E]
    {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fractionalLaplacianSymbol (E := E) s) := by
  have hbase : Continuous (fun ξ : E ↦ 2 * Real.pi * ‖ξ‖) := continuous_const.mul continuous_norm
  exact hbase.rpow_const fun _ ↦ Or.inr (by positivity)

/-- Nonnegativity $\sigma_s(\xi) \ge 0$ of the fractional Laplacian symbol for every
$s \in \mathbb{R}$ and $\xi \in E$. -/
theorem fractionalLaplacianSymbol_nonneg {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (ξ : E) :
    0 ≤ fractionalLaplacianSymbol s ξ := by
  rw [fractionalLaplacianSymbol_apply]
  exact Real.rpow_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (norm_nonneg ξ)) (2 * s)

/-- For $s > 0$, $\sigma_s(0) = 0$. -/
theorem fractionalLaplacianSymbol_zero {E : Type*} [SeminormedAddCommGroup E]
    {s : ℝ} (hs : 0 < s) :
    fractionalLaplacianSymbol s (0 : E) = 0 := by
  rw [fractionalLaplacianSymbol_apply, norm_zero, mul_zero]
  exact Real.zero_rpow (by positivity)

/-- On a normed group $E$, for any $s \in \mathbb{R}$ and $\xi \ne 0$, the fractional Laplacian
symbol is strictly positive: $\sigma_s(\xi) > 0$. -/
theorem fractionalLaplacianSymbol_pos {E : Type*} [NormedAddCommGroup E]
    {s : ℝ} {ξ : E} (hξ : ξ ≠ 0) :
    0 < fractionalLaplacianSymbol s ξ := by
  rw [fractionalLaplacianSymbol_apply]
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  exact Real.rpow_pos_of_pos (mul_pos (by positivity [Real.pi_pos]) hnorm) (2 * s)

/-- On a normed group $E$, for $s > 0$, $\sigma_s(\xi) = 0$ if and only if $\xi = 0$. -/
theorem fractionalLaplacianSymbol_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {s : ℝ} (hs : 0 < s) {ξ : E} :
    fractionalLaplacianSymbol s ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hξ ↦ hξ ▸ fractionalLaplacianSymbol_zero hs⟩
  by_contra hne
  exact (fractionalLaplacianSymbol_pos (s := s) hne).ne' h0

/-- Scaling homogeneity $\sigma_s(c \cdot \xi) = |c|^{2 s} \sigma_s(\xi)$ for $s > 0$,
$c \in \mathbb{R}$, and $\xi \in E$. -/
theorem fractionalLaplacianSymbol_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (c : ℝ) (ξ : E) :
    fractionalLaplacianSymbol s (c • ξ) = |c| ^ (2 * s) * fractionalLaplacianSymbol s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, Real.zero_rpow (by positivity), zero_mul]
    exact fractionalLaplacianSymbol_zero hs
  · rw [fractionalLaplacianSymbol_apply, fractionalLaplacianSymbol_apply, norm_smul,
      Real.norm_eq_abs]
    have h1 : 2 * Real.pi * (|c| * ‖ξ‖) = |c| * (2 * Real.pi * ‖ξ‖) := by ring
    rw [h1]
    exact Real.mul_rpow (abs_pos.mpr hc).le
      (mul_nonneg (by positivity [Real.pi_pos]) (norm_nonneg ξ))

/-- Semigroup multiplicativity $\sigma_{s_1}(\xi) \sigma_{s_2}(\xi) = \sigma_{s_1 + s_2}(\xi)$ for
nonnegative orders $s_1, s_2 \ge 0$. -/
theorem fractionalLaplacianSymbol_mul {E : Type*} [SeminormedAddCommGroup E]
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ξ : E) :
    fractionalLaplacianSymbol s₁ ξ * fractionalLaplacianSymbol s₂ ξ =
      fractionalLaplacianSymbol (s₁ + s₂) ξ := by
  rw [fractionalLaplacianSymbol_apply, fractionalLaplacianSymbol_apply,
    fractionalLaplacianSymbol_apply, mul_add]
  set b := 2 * Real.pi * ‖ξ‖
  have hb : 0 ≤ b := mul_nonneg (by positivity [Real.pi_pos]) (norm_nonneg ξ)
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · rw [← hb0]
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
    · simp
    · have h1 : 2 * s₁ ≠ 0 := by positivity
      have h12 : 2 * s₁ + 2 * s₂ ≠ 0 := by positivity
      rw [Real.zero_rpow h1, zero_mul, Real.zero_rpow h12]
  · exact (Real.rpow_add hb_pos (2 * s₁) (2 * s₂)).symm

/-- At $s = 1 / 2$, $\sigma_{1/2}(\xi) = 2 \pi \|\xi\|$ (the Fourier symbol of $\sqrt{-\Delta}$). -/
theorem fractionalLaplacianSymbol_one_half {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    fractionalLaplacianSymbol (1 / 2 : ℝ) ξ = 2 * Real.pi * ‖ξ‖ := by
  rw [fractionalLaplacianSymbol_apply]
  have hexp : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- At $s = 1$, $\sigma_1(\xi) = 4 \pi^2 \|\xi\|^2$ (the Fourier symbol of $-\Delta$). -/
theorem fractionalLaplacianSymbol_one {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    fractionalLaplacianSymbol 1 ξ = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
  rw [fractionalLaplacianSymbol_apply, mul_one]
  have hnonneg : 0 ≤ 2 * Real.pi * ‖ξ‖ := mul_nonneg (by positivity [Real.pi_pos]) (norm_nonneg ξ)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

end FractionalSymbol

/-! ### Symmetric nonnegative nonlocal kernels and Gagliardo–Slobodeckij Dirichlet forms -/

section KernelsAndForms

/-- A kernel $K : X \to X \to \mathbb{R}$ is a symmetric nonnegative nonlocal kernel if
$K(x, y) = K(y, x)$ and $K(x, y) \ge 0$ for all $x, y \in X$. -/
def IsSymmetricNonnegKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧ ∀ x y, 0 ≤ K x y

/-- Characterizes `IsSymmetricNonnegKernel K` as pointwise symmetry and nonnegativity of $K$. -/
@[grind =]
theorem isSymmetricNonnegKernel_iff {X : Type*} {K : X → X → ℝ} :
    IsSymmetricNonnegKernel K ↔ (∀ x y, K x y = K y x) ∧ ∀ x y, 0 ≤ K x y := Iff.rfl

/-- Pointwise symmetry $K(x, y) = K(y, x)$ of a symmetric nonnegative nonlocal kernel. -/
theorem IsSymmetricNonnegKernel.symm {X : Type*} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) (x y : X) :
    K x y = K y x := hK.1 x y

/-- Pointwise nonnegativity $K(x, y) \ge 0$ of a symmetric nonnegative nonlocal kernel. -/
theorem IsSymmetricNonnegKernel.nonneg {X : Type*} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) (x y : X) :
    0 ≤ K x y := hK.2 x y

/-- The zero kernel is symmetric and nonnegative. -/
theorem isSymmetricNonnegKernel_zero (X : Type*) :
    IsSymmetricNonnegKernel (0 : X → X → ℝ) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩

/-- Any nonnegative constant kernel is symmetric and nonnegative. -/
theorem isSymmetricNonnegKernel_const (X : Type*) {c : ℝ} (hc : 0 ≤ c) :
    IsSymmetricNonnegKernel (fun _ _ : X ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ hc⟩

/-- The pointwise sum of two symmetric nonnegative kernels is symmetric and nonnegative. -/
theorem IsSymmetricNonnegKernel.add {X : Type*} {K₁ K₂ : X → X → ℝ}
    (h₁ : IsSymmetricNonnegKernel K₁) (h₂ : IsSymmetricNonnegKernel K₂) :
    IsSymmetricNonnegKernel (fun x y ↦ K₁ x y + K₂ x y) :=
  ⟨fun x y ↦ congrArg₂ (· + ·) (h₁.symm x y) (h₂.symm x y),
    fun x y ↦ add_nonneg (h₁.nonneg x y) (h₂.nonneg x y)⟩

/-- Scaling a symmetric nonnegative kernel by a nonnegative constant preserves the property. -/
theorem IsSymmetricNonnegKernel.smul {X : Type*} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) {c : ℝ} (hc : 0 ≤ c) :
    IsSymmetricNonnegKernel (fun x y ↦ c * K x y) :=
  ⟨fun x y ↦ congrArg (c * ·) (hK.symm x y), fun x y ↦ mul_nonneg hc (hK.nonneg x y)⟩

/-- Regularized fractional nonlocal kernel
$K_{\varepsilon, s}(x, y) = (\|x - y\|^2 + \varepsilon^2)^{-s}$ on a seminormed group $E$. -/
def regularizedFractionalKernel {E : Type*} [SeminormedAddCommGroup E]
    (ε s : ℝ) (x y : E) : ℝ :=
  (‖x - y‖ ^ 2 + ε ^ 2) ^ (-s)

/-- Evaluation formula $K_{\varepsilon, s}(x, y) = (\|x - y\|^2 + \varepsilon^2)^{-s}$ for the
regularized fractional kernel. -/
@[simp, grind =]
theorem regularizedFractionalKernel_apply {E : Type*} [SeminormedAddCommGroup E]
    (ε s : ℝ) (x y : E) :
    regularizedFractionalKernel ε s x y = (‖x - y‖ ^ 2 + ε ^ 2) ^ (-s) := rfl

/-- Symmetry of the regularized fractional kernel for all $\varepsilon, s \in \mathbb{R}$. -/
theorem regularizedFractionalKernel_symm {E : Type*} [SeminormedAddCommGroup E]
    (ε s : ℝ) (x y : E) :
    regularizedFractionalKernel ε s x y = regularizedFractionalKernel ε s y x := by
  simp only [regularizedFractionalKernel_apply, norm_sub_rev]

/-- Strict positivity of $K_{\varepsilon, s}(x, y)$ whenever $\varepsilon \ne 0$ (and in particular
whenever $\varepsilon > 0$). -/
theorem regularizedFractionalKernel_pos {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) (x y : E) :
    0 < regularizedFractionalKernel ε s x y := by
  rw [regularizedFractionalKernel_apply]
  have hbase : 0 < ‖x - y‖ ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  exact Real.rpow_pos_of_pos hbase (-s)

/-- For $\varepsilon > 0$ and $s \in \mathbb{R}$, the regularized fractional kernel
$K_{\varepsilon, s}$ is a symmetric nonnegative nonlocal kernel. -/
theorem isSymmetricNonnegKernel_regularizedFractionalKernel {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IsSymmetricNonnegKernel (regularizedFractionalKernel (E := E) ε s) :=
  ⟨regularizedFractionalKernel_symm ε s,
    fun x y ↦ (regularizedFractionalKernel_pos hε.ne' s x y).le⟩

/-- For $\varepsilon \ne 0$, $(x, y) \mapsto K_{\varepsilon, s}(x, y)$ is continuous on
$E \times E$. -/
theorem continuous_uncurry_regularizedFractionalKernel {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    Continuous (Function.uncurry (regularizedFractionalKernel (E := E) ε s)) := by
  have hbase : Continuous (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 + ε ^ 2) :=
    (((continuous_fst.sub continuous_snd).norm).pow 2).add continuous_const
  exact hbase.rpow_const fun z ↦ Or.inl
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)).ne'

/-- Non-symmetry witness on $\mathbb{R}$: the antisymmetric kernel $(x, y) \mapsto x - y$ is not a
symmetric nonnegative nonlocal kernel. -/
theorem not_isSymmetricNonnegKernel_sub :
    ¬ IsSymmetricNonnegKernel (fun x y : ℝ ↦ x - y) := by
  intro h
  have h1 := h.symm 1 0
  norm_num at h1

/-- Negative-sign witness on $\mathbb{R}$: the symmetric negative constant kernel
$(x, y) \mapsto -1$ is not a symmetric nonnegative nonlocal kernel. -/
theorem not_isSymmetricNonnegKernel_const_neg_one :
    ¬ IsSymmetricNonnegKernel (fun _ _ : ℝ ↦ (-1 : ℝ)) := by
  intro h
  have h0 := h.nonneg 0 0
  norm_num at h0

/-- Pointwise nonlocal operator
$(L_{\mu, K} u)(x) = \int_X (u(x) - u(y)) K(x, y) \, d\mu(y)$ on $(X, \mu)$. -/
def nonlocalOperator {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, (u x - u y) * K x y ∂μ

/-- Evaluation formula $(L_{\mu, K} u)(x) = \int_X (u(x) - u(y)) K(x, y) \, d\mu(y)$ for the
pointwise nonlocal operator. -/
@[simp, grind =]
theorem nonlocalOperator_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) (x : X) :
    nonlocalOperator μ K u x = ∫ y, (u x - u y) * K x y ∂μ := rfl

/-- The pointwise nonlocal operator vanishes identically on the zero function. -/
theorem nonlocalOperator_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (x : X) :
    nonlocalOperator μ K 0 x = 0 := by
  simp

/-- The pointwise nonlocal operator vanishes identically on every constant function. -/
theorem nonlocalOperator_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (c : ℝ) (x : X) :
    nonlocalOperator μ K (fun _ ↦ c) x = 0 := by
  simp

/-- Extended Gagliardo–Slobodeckij nonlocal energy
$\mathcal{E}_{\mu, K}^{\mathrm{ext}}(u) = \frac{1}{2} \int_X \int_X
(u(x) - u(y))^2 K(x, y) \, d\mu(y) \, d\mu(x)$ in $[0, \infty]$. -/
def nonlocalExtEnergy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2 * K x y) ∂μ ∂μ

/-- Evaluation formula for the extended Gagliardo–Slobodeckij nonlocal energy
$\mathcal{E}_{\mu, K}^{\mathrm{ext}}(u)$. -/
@[simp, grind =]
theorem nonlocalExtEnergy_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) :
    nonlocalExtEnergy μ K u =
      (1 / 2 : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2 * K x y) ∂μ ∂μ := rfl

/-- The extended Gagliardo–Slobodeckij nonlocal energy of the zero function is $0$. -/
theorem nonlocalExtEnergy_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) :
    nonlocalExtEnergy μ K 0 = 0 := by
  simp

/-- The extended Gagliardo–Slobodeckij nonlocal energy of any constant function is $0$. -/
theorem nonlocalExtEnergy_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (c : ℝ) :
    nonlocalExtEnergy μ K (fun _ ↦ c) = 0 := by
  simp

/-- Real nonlocal bilinear Dirichlet form
$\mathcal{E}_{\mu, K}(u, v) = \frac{1}{2} \int_{X \times X}
(u(x) - u(y))(v(x) - v(y)) K(x, y) \, d(\mu \otimes \mu)(x, y)$. -/
def nonlocalDirichletForm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u v : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 ∂(μ.prod μ)

/-- Evaluation formula for the real nonlocal bilinear Dirichlet form
$\mathcal{E}_{\mu, K}(u, v)$. -/
@[simp, grind =]
theorem nonlocalDirichletForm_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u v : X → ℝ) :
    nonlocalDirichletForm μ K u v =
      (1 / 2 : ℝ) * ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 ∂(μ.prod μ) := rfl

/-- The nonlocal Dirichlet form vanishes when its left argument is $0$. -/
theorem nonlocalDirichletForm_zero_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (v : X → ℝ) :
    nonlocalDirichletForm μ K 0 v = 0 := by
  simp

/-- The nonlocal Dirichlet form vanishes when its right argument is $0$. -/
theorem nonlocalDirichletForm_zero_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) :
    nonlocalDirichletForm μ K u 0 = 0 := by
  simp

/-- The nonlocal Dirichlet form vanishes when its left argument is constant. -/
theorem nonlocalDirichletForm_const_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (c : ℝ) (v : X → ℝ) :
    nonlocalDirichletForm μ K (fun _ ↦ c) v = 0 := by
  simp

/-- The nonlocal Dirichlet form vanishes when its right argument is constant. -/
theorem nonlocalDirichletForm_const_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u : X → ℝ) (c : ℝ) :
    nonlocalDirichletForm μ K u (fun _ ↦ c) = 0 := by
  simp

/-- Symmetry $\mathcal{E}_{\mu, K}(u, v) = \mathcal{E}_{\mu, K}(v, u)$ of the nonlocal Dirichlet
form for any kernel $K$. -/
theorem nonlocalDirichletForm_comm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (u v : X → ℝ) :
    nonlocalDirichletForm μ K u v = nonlocalDirichletForm μ K v u := by
  rw [nonlocalDirichletForm_apply, nonlocalDirichletForm_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

end KernelsAndForms

/-! ### Nonlocal Green integration by parts and Dirichlet Cauchy–Schwarz inequality -/

section GreenAndCauchySchwarz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}

/-- **Nonlocal Green integration by parts** (full integrability and identity bundle). If $(X, \mu)$
is $\sigma$-finite, $K$ is a symmetric nonnegative nonlocal kernel, and
$(x, y) \mapsto (u(x) - u(y)) v(x) K(x, y)$ is $(\mu \otimes \mu)$-integrable, then both the
Dirichlet integrand $(u(x) - u(y))(v(x) - v(y)) K(x, y)$ on $X \times X$ and the operator pairing
$(L_{\mu, K} u)(x) v(x)$ on $X$ are integrable, and
$\int_X (L_{\mu, K} u)(x) v(x) \, d\mu(x) = \mathcal{E}_{\mu, K}(u, v)$. -/
theorem IsSymmetricNonnegKernel.integrable_bilin_and_integral_nonlocalOperator_mul_eq
    [SigmaFinite μ] (hK : IsSymmetricNonnegKernel K) {u v : X → ℝ}
    (hF : Integrable (fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * K z.1 z.2) (μ.prod μ)) :
    Integrable (fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2) (μ.prod μ) ∧
    Integrable (fun x ↦ nonlocalOperator μ K u x * v x) μ ∧
    ∫ x, nonlocalOperator μ K u x * v x ∂μ = nonlocalDirichletForm μ K u v := by
  let F : X × X → ℝ := fun z ↦ (u z.1 - u z.2) * v z.1 * K z.1 z.2
  let G : X × X → ℝ := fun z ↦ (u z.1 - u z.2) * v z.2 * K z.1 z.2
  have hG_eq : G = fun z ↦ -F z.swap := by
    ext ⟨x, y⟩
    simp only [G, F, Prod.swap_prod_mk, hK.symm y x]
    ring
  have hG : Integrable G (μ.prod μ) := hG_eq ▸ hF.swap.neg
  have hFG : ∀ z : X × X,
      (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 = F z - G z := fun z ↦ by
    dsimp [F, G]
    ring
  have hint_bilin :
      Integrable (fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2) (μ.prod μ) := by
    refine (hF.sub hG).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (hFG z).symm
  have hint_G_val : ∫ z, G z ∂(μ.prod μ) = -∫ z, F z ∂(μ.prod μ) := by
    rw [hG_eq, integral_neg, integral_prod_swap]
  have hslice_eq : (fun x ↦ nonlocalOperator μ K u x * v x) = fun x ↦ ∫ y, F (x, y) ∂μ := by
    ext x
    rw [nonlocalOperator_apply]
    calc (∫ y, (u x - u y) * K x y ∂μ) * v x
        = ∫ y, ((u x - u y) * K x y) * v x ∂μ := (integral_mul_const (v x) _).symm
      _ = ∫ y, F (x, y) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp [F]
          ring
  have hint_lhs : Integrable (fun x ↦ nonlocalOperator μ K u x * v x) μ :=
    hslice_eq ▸ hF.integral_prod_left
  refine ⟨hint_bilin, hint_lhs, ?_⟩
  rw [hslice_eq, ← integral_prod F hF, nonlocalDirichletForm_apply]
  have hint_diff : ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 ∂(μ.prod μ) =
      (∫ z, F z ∂(μ.prod μ)) - ∫ z, G z ∂(μ.prod μ) := by
    simp_rw [hFG]
    exact integral_sub hF hG
  rw [hint_diff, hint_G_val]
  ring

/-- **Nonlocal Green integration by parts** (equation form): on a $\sigma$-finite measure space
$(X, \mu)$ with a symmetric nonnegative nonlocal kernel $K$, if
$(x, y) \mapsto (u(x) - u(y)) v(x) K(x, y)$ is $(\mu \otimes \mu)$-integrable, then
$\int_X (L_{\mu, K} u)(x) v(x) \, d\mu(x) = \mathcal{E}_{\mu, K}(u, v)$. -/
theorem IsSymmetricNonnegKernel.integral_nonlocalOperator_mul_eq
    [SigmaFinite μ] (hK : IsSymmetricNonnegKernel K) {u v : X → ℝ}
    (hF : Integrable (fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * K z.1 z.2) (μ.prod μ)) :
    ∫ x, nonlocalOperator μ K u x * v x ∂μ = nonlocalDirichletForm μ K u v :=
  (hK.integrable_bilin_and_integral_nonlocalOperator_mul_eq hF).2.2

/-- Nonnegativity $\mathcal{E}_{\mu, K}(u, u) \ge 0$ of the quadratic nonlocal Dirichlet form for a
symmetric nonnegative nonlocal kernel $K$. -/
theorem IsSymmetricNonnegKernel.nonlocalDirichletForm_self_nonneg
    (hK : IsSymmetricNonnegKernel K) (u : X → ℝ) :
    0 ≤ nonlocalDirichletForm μ K u u := by
  rw [nonlocalDirichletForm_apply]
  refine mul_nonneg (by norm_num) (integral_nonneg fun z ↦ ?_)
  have hsq : (u z.1 - u z.2) * (u z.1 - u z.2) = (u z.1 - u z.2) ^ 2 := (sq _).symm
  rw [hsq]
  exact mul_nonneg (sq_nonneg _) (hK.nonneg z.1 z.2)

/-- Square-integrability of the difference quotients of $u$ and $v$ against $K$ implies product
integrability of the bilinear Dirichlet integrand. -/
theorem IsSymmetricNonnegKernel.integrable_bilin_of_integrable_sq
    (hK : IsSymmetricNonnegKernel K) {u v : X → ℝ}
    (hu : Integrable (fun z : X × X ↦ (u z.1 - u z.2) ^ 2 * K z.1 z.2) (μ.prod μ))
    (hv : Integrable (fun z : X × X ↦ (v z.1 - v z.2) ^ 2 * K z.1 z.2) (μ.prod μ))
    (huv_meas : AEStronglyMeasurable
      (fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2) (μ.prod μ)) :
    Integrable (fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2) (μ.prod μ) := by
  refine Integrable.mono' ((hu.add hv).const_mul (1 / 2)) huv_meas
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg z.1 z.2)]
  have hsq : 0 ≤ (|u z.1 - u z.2| - |v z.1 - v z.2|) ^ 2 := sq_nonneg _
  have habs : 2 * (|u z.1 - u z.2| * |v z.1 - v z.2|) ≤
      (u z.1 - u z.2) ^ 2 + (v z.1 - v z.2) ^ 2 := by
    have h1 : |u z.1 - u z.2| ^ 2 = (u z.1 - u z.2) ^ 2 := sq_abs _
    have h2 : |v z.1 - v z.2| ^ 2 = (v z.1 - v z.2) ^ 2 := sq_abs _
    linarith
  have hmul := mul_le_mul_of_nonneg_right habs (hK.nonneg z.1 z.2)
  simp only [Pi.add_apply]
  linarith

/-- **Nonlocal Dirichlet Cauchy–Schwarz inequality.** If $(x, y) \mapsto (u(x) - u(y))^2 K(x, y)$
and $(x, y) \mapsto (v(x) - v(y))^2 K(x, y)$ are $(\mu \otimes \mu)$-integrable and the bilinear
integrand is almost everywhere strongly $(\mu \otimes \mu)$-measurable, then
$\mathcal{E}_{\mu, K}(u, v)^2 \le \mathcal{E}_{\mu, K}(u, u) \mathcal{E}_{\mu, K}(v, v)$. -/
theorem IsSymmetricNonnegKernel.sq_nonlocalDirichletForm_le
    (hK : IsSymmetricNonnegKernel K) {u v : X → ℝ}
    (hu : Integrable (fun z : X × X ↦ (u z.1 - u z.2) ^ 2 * K z.1 z.2) (μ.prod μ))
    (hv : Integrable (fun z : X × X ↦ (v z.1 - v z.2) ^ 2 * K z.1 z.2) (μ.prod μ))
    (huv_meas : AEStronglyMeasurable
      (fun z : X × X ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2) (μ.prod μ)) :
    nonlocalDirichletForm μ K u v ^ 2 ≤
      nonlocalDirichletForm μ K u u * nonlocalDirichletForm μ K v v := by
  have huv_int := hK.integrable_bilin_of_integrable_sq hu hv huv_meas
  have hu_eq : nonlocalDirichletForm μ K u u =
      (1 / 2 : ℝ) * ∫ z : X × X, (u z.1 - u z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ) := by
    rw [nonlocalDirichletForm_apply]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  have hv_eq : nonlocalDirichletForm μ K v v =
      (1 / 2 : ℝ) * ∫ z : X × X, (v z.1 - v z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ) := by
    rw [nonlocalDirichletForm_apply]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  set A := nonlocalDirichletForm μ K u u
  set B := nonlocalDirichletForm μ K u v
  set C := nonlocalDirichletForm μ K v v
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnonneg : 0 ≤ nonlocalDirichletForm μ K (fun x ↦ u x + t * v x)
        (fun x ↦ u x + t * v x) :=
      hK.nonlocalDirichletForm_self_nonneg _
    rw [nonlocalDirichletForm_apply] at hnonneg
    have hexp : ∀ z : X × X,
        ((u z.1 + t * v z.1) - (u z.2 + t * v z.2)) *
          ((u z.1 + t * v z.1) - (u z.2 + t * v z.2)) * K z.1 z.2 =
        ((u z.1 - u z.2) ^ 2 * K z.1 z.2 +
          (2 * t) * ((u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2)) +
          t ^ 2 * ((v z.1 - v z.2) ^ 2 * K z.1 z.2) := fun z ↦ by ring
    simp_rw [hexp] at hnonneg
    have h1 : Integrable (fun z : X × X ↦
        (u z.1 - u z.2) ^ 2 * K z.1 z.2 +
          2 * t * ((u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2)) (μ.prod μ) :=
      hu.add (huv_int.const_mul (2 * t))
    have h2 : Integrable (fun z : X × X ↦ t ^ 2 * ((v z.1 - v z.2) ^ 2 * K z.1 z.2))
        (μ.prod μ) :=
      hv.const_mul (t ^ 2)
    have hsplit : ∫ z : X × X,
        ((u z.1 - u z.2) ^ 2 * K z.1 z.2 +
          2 * t * ((u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2)) +
          t ^ 2 * ((v z.1 - v z.2) ^ 2 * K z.1 z.2) ∂(μ.prod μ) =
        (∫ z : X × X, (u z.1 - u z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ)) +
          2 * t * (∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 ∂(μ.prod μ)) +
          t ^ 2 * (∫ z : X × X, (v z.1 - v z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ)) := by
      rw [integral_add h1 h2, integral_add hu (huv_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hsplit] at hnonneg
    have hsum_eq : (1 / 2 : ℝ) *
        ((∫ z : X × X, (u z.1 - u z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ)) +
          2 * t * (∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * K z.1 z.2 ∂(μ.prod μ)) +
          t ^ 2 * (∫ z : X × X, (v z.1 - v z.2) ^ 2 * K z.1 z.2 ∂(μ.prod μ))) =
        A + 2 * t * B + t ^ 2 * C := by
      rw [hu_eq, hv_eq]
      dsimp [B]
      ring
    rwa [hsum_eq] at hnonneg
  have hC0 : 0 ≤ C := hK.nonlocalDirichletForm_self_nonneg v
  rcases eq_or_lt_of_le hC0 with hCeq | hCpos
  · rw [← hCeq, mul_zero]
    by_contra hB
    rw [not_le] at hB
    have hBne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB
    have hq := hquad (-(A + 1) / (2 * B))
    rw [← hCeq, mul_zero, add_zero] at hq
    have hsimp : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp
    linarith
  · have hq := hquad (-B / C)
    have hne : C ≠ 0 := hCpos.ne'
    have h1 : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp
      ring
    rw [h1] at hq
    have hnum : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg hq hCpos.le
      rwa [div_mul_cancel₀ _ hne] at this
    linarith

end GreenAndCauchySchwarz

/-! ### Markovian normal contraction and nonlocal strong and weak maximum principles -/

section MarkovAndMaximumPrinciples

/-- **Markovian normal contraction (extended energy).** For any $1$-Lipschitz map
$T : \mathbb{R} \to \mathbb{R}$ satisfying $|T(a) - T(b)| \le |a - b|$, postcomposition does not
increase the extended nonlocal energy $\mathcal{E}_{\mu, K}^{\mathrm{ext}}$. -/
theorem IsSymmetricNonnegKernel.nonlocalExtEnergy_comp_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) {T : ℝ → ℝ}
    (hT : ∀ a b : ℝ, |T a - T b| ≤ |a - b|) (u : X → ℝ) :
    nonlocalExtEnergy μ K (T ∘ u) ≤ nonlocalExtEnergy μ K u := by
  rw [nonlocalExtEnergy_apply, nonlocalExtEnergy_apply]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_)
    (by positivity)
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hT (u x) (u y))) (hK.nonneg x y)

/-- **Markovian normal contraction (real Dirichlet form).** Under product integrability of both
quadratic difference integrands, a $1$-Lipschitz map $T : \mathbb{R} \to \mathbb{R}$ satisfies
$\mathcal{E}_{\mu, K}(T \circ u, T \circ u) \le \mathcal{E}_{\mu, K}(u, u)$. -/
theorem IsSymmetricNonnegKernel.nonlocalDirichletForm_comp_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) {T : ℝ → ℝ}
    (hT : ∀ a b : ℝ, |T a - T b| ≤ |a - b|) {u : X → ℝ}
    (hu : Integrable (fun z : X × X ↦ (u z.1 - u z.2) ^ 2 * K z.1 z.2) (μ.prod μ))
    (hTu : Integrable (fun z : X × X ↦ (T (u z.1) - T (u z.2)) ^ 2 * K z.1 z.2) (μ.prod μ)) :
    nonlocalDirichletForm μ K (T ∘ u) (T ∘ u) ≤ nonlocalDirichletForm μ K u u := by
  rw [nonlocalDirichletForm_apply, nonlocalDirichletForm_apply]
  have hu' : Integrable (fun z : X × X ↦ (u z.1 - u z.2) * (u z.1 - u z.2) * K z.1 z.2)
      (μ.prod μ) :=
    hu.congr (Filter.Eventually.of_forall fun z ↦ by simp [sq])
  have hTu' : Integrable
      (fun z : X × X ↦ ((T ∘ u) z.1 - (T ∘ u) z.2) * ((T ∘ u) z.1 - (T ∘ u) z.2) * K z.1 z.2)
      (μ.prod μ) :=
    hTu.congr (Filter.Eventually.of_forall fun z ↦ by simp [sq])
  refine mul_le_mul_of_nonneg_left (integral_mono hTu' hu' fun z ↦ ?_) (by norm_num)
  simp only [Function.comp_apply, ← sq]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hT (u z.1) (u z.2))) (hK.nonneg z.1 z.2)

/-- Pointwise cross-sign nonpositivity $(a^+ - b^+)(a^- - b^-) \le 0$ for positive and negative
parts $a^+ = \max(a, 0)$, $a^- = \max(-a, 0)$. -/
theorem mul_posPart_sub_negPart_sub_nonpos (a b : ℝ) :
    (max a 0 - max b 0) * (max (-a) 0 - max (-b) 0) ≤ 0 := by
  have ha : max a 0 * max (-a) 0 = 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (neg_nonpos.mpr h)]
  have hb : max b 0 * max (-b) 0 = 0 := by
    rcases le_total b 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (neg_nonpos.mpr h)]
  have h1 : 0 ≤ max a 0 * max (-b) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have h2 : 0 ≤ max b 0 * max (-a) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  nlinarith

/-- Pointwise positive-part truncation bound $(a^+ - b^+)^2 \le (a - b)(a^+ - b^+)$. -/
theorem sq_posPart_sub_le_sub_mul_posPart_sub (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 ≤ (a - b) * (max a 0 - max b 0) := by
  have ha := (max_zero_sub_max_neg_zero_eq_self a).symm
  have hb := (max_zero_sub_max_neg_zero_eq_self b).symm
  have hcross := mul_posPart_sub_negPart_sub_nonpos a b
  have hsub : a - b = (max a 0 - max b 0) - (max (-a) 0 - max (-b) 0) := by linarith
  have hid : (a - b) * (max a 0 - max b 0) =
      (max a 0 - max b 0) ^ 2 - (max a 0 - max b 0) * (max (-a) 0 - max (-b) 0) := by
    rw [hsub]
    ring
  linarith

/-- **Nonlocal maximum-point sign condition.** At a point $x_0 \in X$ where $u(y) \le u(x_0)$ for
$\mu$-almost every $y \in X$ and $y \mapsto (u(x_0) - u(y)) K(x_0, y)$ is $\mu$-integrable, one has
$(L_{\mu, K} u)(x_0) \ge 0$. Note that integrability guards the Bochner integral, though
`integral_nonneg_of_ae` already yields nonnegativity. -/
theorem IsSymmetricNonnegKernel.nonlocalOperator_nonneg_of_ae_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) {u : X → ℝ} {x₀ : X}
    (hint : Integrable (fun y ↦ (u x₀ - u y) * K x₀ y) μ)
    (hmax : ∀ᵐ y ∂μ, u y ≤ u x₀) :
    0 ≤ nonlocalOperator μ K u x₀ := by
  rw [nonlocalOperator_apply, integral_eq_lintegral_of_nonneg_ae
    (hmax.mono fun y hy ↦ mul_nonneg (sub_nonneg.mpr hy) (hK.nonneg x₀ y))
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_nonneg

/-- **Nonlocal strong maximum principle at a global maximum.** If $y \mapsto (u(x_0) - u(y))
K(x_0, y)$ is $\mu$-integrable, $u(y) \le u(x_0)$ for $\mu$-almost every $y \in X$,
$(L_{\mu, K} u)(x_0) \le 0$, and $K(x_0, y) > 0$ for $\mu$-almost every $y \in X$, then
$u(y) = u(x_0)$ for $\mu$-almost every $y \in X$. -/
theorem IsSymmetricNonnegKernel.ae_eq_of_nonlocalOperator_nonpos_of_ae_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}
    (hK : IsSymmetricNonnegKernel K) {u : X → ℝ} {x₀ : X}
    (hint : Integrable (fun y ↦ (u x₀ - u y) * K x₀ y) μ)
    (hmax : ∀ᵐ y ∂μ, u y ≤ u x₀)
    (hop : nonlocalOperator μ K u x₀ ≤ 0)
    (hKpos : ∀ᵐ y ∂μ, 0 < K x₀ y) :
    ∀ᵐ y ∂μ, u y = u x₀ := by
  have h0 : nonlocalOperator μ K u x₀ = 0 :=
    le_antisymm hop (hK.nonlocalOperator_nonneg_of_ae_le hint hmax)
  rw [nonlocalOperator_apply] at h0
  have hae_nonneg : 0 ≤ᵐ[μ] fun y ↦ (u x₀ - u y) * K x₀ y :=
    hmax.mono fun y hy ↦ mul_nonneg (sub_nonneg.mpr hy) (hK.nonneg x₀ y)
  have hae_zero : (fun y ↦ (u x₀ - u y) * K x₀ y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint).mp h0
  filter_upwards [hae_zero, hKpos] with y hy hKy
  rcases mul_eq_zero.mp hy with hsub | hK0
  · exact (sub_eq_zero.mp hsub).symm
  · linarith

/-- **Variational exterior-Dirichlet nonlocal weak maximum principle.** On a $\sigma$-finite measure
space $(X, \mu)$, let $\Omega \subseteq X$ be measurable with $\mu(X \setminus \Omega) > 0$, let $K$
be a $(\mu \otimes \mu)$-almost everywhere strictly positive, product-measurable symmetric
nonnegative nonlocal kernel, and let $u : X \to \mathbb{R}$ be measurable with $u \le 0$ on
$X \setminus \Omega$. If $(x, y) \mapsto (u(x) - u(y))(u^+(x) - u^+(y)) K(x, y)$ is
$(\mu \otimes \mu)$-integrable and $\mathcal{E}_{\mu, K}(u, u^+) \le 0$, then $u(x) \le 0$ for
$\mu$-almost every $x \in X$. -/
theorem IsSymmetricNonnegKernel.ae_nonpos_of_nonlocalDirichletForm_posPart_nonpos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {K : X → X → ℝ} (hK : IsSymmetricNonnegKernel K)
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩc : 0 < μ Ωᶜ)
    (hKpos : ∀ᵐ z ∂(μ.prod μ), 0 < K z.1 z.2)
    (hKmeas : Measurable (Function.uncurry K))
    {u : X → ℝ} (hu_meas : Measurable u)
    (hext : ∀ x ∈ Ωᶜ, u x ≤ 0)
    (hint : Integrable
      (fun z : X × X ↦ (u z.1 - u z.2) * (max (u z.1) 0 - max (u z.2) 0) * K z.1 z.2) (μ.prod μ))
    (hform : nonlocalDirichletForm μ K u (fun x ↦ max (u x) 0) ≤ 0) :
    ∀ᵐ x ∂μ, u x ≤ 0 := by
  let up : X → ℝ := fun x ↦ max (u x) 0
  have hup_meas : Measurable up := hu_meas.max measurable_const
  let h : X × X → ℝ := fun z ↦ (up z.1 - up z.2) ^ 2 * K z.1 z.2
  have hh_meas : Measurable h :=
    (((hup_meas.comp measurable_fst).sub (hup_meas.comp measurable_snd)).pow_const 2).mul hKmeas
  have hh_nonneg : ∀ z, 0 ≤ h z := fun z ↦ mul_nonneg (sq_nonneg _) (hK.nonneg z.1 z.2)
  have hh_le : ∀ z, h z ≤ (u z.1 - u z.2) * (up z.1 - up z.2) * K z.1 z.2 := fun z ↦
    mul_le_mul_of_nonneg_right (sq_posPart_sub_le_sub_mul_posPart_sub (u z.1) (u z.2))
      (hK.nonneg z.1 z.2)
  have hh_int : Integrable h (μ.prod μ) := by
    refine Integrable.mono' hint hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg z)]
    exact hh_le z
  have h_int_nonpos : ∫ z, h z ∂(μ.prod μ) ≤ 0 := by
    rw [nonlocalDirichletForm_apply] at hform
    have hmono : ∫ z, h z ∂(μ.prod μ) ≤
        ∫ z : X × X, (u z.1 - u z.2) * (up z.1 - up z.2) * K z.1 z.2 ∂(μ.prod μ) :=
      integral_mono hh_int hint hh_le
    linarith
  have h_int_zero : ∫ z, h z ∂(μ.prod μ) = 0 :=
    le_antisymm h_int_nonpos (integral_nonneg hh_nonneg)
  have hh_ae_zero : h =ᵐ[μ.prod μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hh_nonneg hh_int).mp h_int_zero
  have hup_eq_ae : ∀ᵐ z ∂(μ.prod μ), up z.1 = up z.2 := by
    filter_upwards [hh_ae_zero, hKpos] with z hz hKz
    have hsq0 : (up z.1 - up z.2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact h1
      · linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  set P : Set X := {x | 0 < up x}
  have hP_meas : MeasurableSet P := measurableSet_lt measurable_const hup_meas
  have hΩc_meas : MeasurableSet Ωᶜ := hΩ.compl
  have hprod_sub : P ×ˢ Ωᶜ ⊆ {z : X × X | up z.1 ≠ up z.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ heq
    have hy0 : up y = 0 := max_eq_right (hext y hy)
    have hxpos : 0 < up x := hx
    rw [heq, hy0] at hxpos
    exact lt_irrefl 0 hxpos
  have hprod_zero : (μ.prod μ) (P ×ˢ Ωᶜ) = 0 :=
    measure_mono_null hprod_sub (ae_iff.mp hup_eq_ae)
  have hprod_eval : (μ.prod μ) (P ×ˢ Ωᶜ) = μ P * μ Ωᶜ := by
    rw [Measure.prod_apply (hP_meas.prod hΩc_meas)]
    have hmeas_ind : ∀ x : X, μ (Prod.mk x ⁻¹' (P ×ˢ Ωᶜ)) = P.indicator (fun _ ↦ μ Ωᶜ) x :=
      fun x ↦ by
        by_cases hx : x ∈ P
        · have hp : Prod.mk x ⁻¹' (P ×ˢ Ωᶜ) = Ωᶜ := by ext y; simp [hx]
          rw [hp, indicator_of_mem hx]
        · have hp : Prod.mk x ⁻¹' (P ×ˢ Ωᶜ) = ∅ := by ext y; simp [hx]
          rw [hp, measure_empty, indicator_of_notMem hx]
    simp_rw [hmeas_ind]
    rw [lintegral_indicator hP_meas, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, mul_comm]
  rw [hprod_eval] at hprod_zero
  have hP_zero : μ P = 0 := by
    rcases mul_eq_zero.mp hprod_zero with hP0 | hΩc0
    · exact hP0
    · exact absurd hΩc0 hΩc.ne'
  have hnotP : ∀ᵐ x ∂μ, x ∉ P := ae_iff.mpr (by simpa [P] using hP_zero)
  filter_upwards [hnotP] with x hx
  have hup_le : up x ≤ 0 := not_lt.mp hx
  exact (le_max_left (u x) 0).trans hup_le

/-- Concrete non-constant witness on $(\mathbb{R}, \mathrm{volume}|_{[-1, 1]})$ activating every
hypothesis of the variational exterior-Dirichlet nonlocal weak maximum principle with the
regularized fractional kernel $K_{1, 1}(x, y) = ((x - y)^2 + 1)^{-1}$, open interior domain
$\Omega = (-1/2, 1/2)$, and non-constant profile $u(x) = -x^2$. -/
theorem exists_witness_exterior_dirichlet_nonlocal_weak_max :
    ∃ (μ : Measure ℝ) (_ : SigmaFinite μ) (K : ℝ → ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ),
      IsSymmetricNonnegKernel K ∧
      MeasurableSet Ω ∧
      0 < μ Ωᶜ ∧
      (∀ᵐ z ∂(μ.prod μ), 0 < K z.1 z.2) ∧
      Measurable (Function.uncurry K) ∧
      Measurable u ∧
      u ≠ 0 ∧
      (∀ x ∈ Ωᶜ, u x ≤ 0) ∧
      Integrable
        (fun z : ℝ × ℝ ↦ (u z.1 - u z.2) * (max (u z.1) 0 - max (u z.2) 0) * K z.1 z.2)
        (μ.prod μ) ∧
      nonlocalDirichletForm μ K u (fun x ↦ max (u x) 0) ≤ 0 ∧
      (∀ᵐ x ∂μ, u x ≤ 0) := by
  let μ : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let K : ℝ → ℝ → ℝ := regularizedFractionalKernel 1 1
  let Ω : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  let u : ℝ → ℝ := fun x ↦ -(x ^ 2)
  have hσ : SigmaFinite μ := inferInstance
  have hK : IsSymmetricNonnegKernel K :=
    isSymmetricNonnegKernel_regularizedFractionalKernel one_pos 1
  have hΩ : MeasurableSet Ω := measurableSet_Ioo
  have hΩc : 0 < μ Ωᶜ := by
    have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Ωᶜ := fun x hx hmem ↦ by linarith [hx.1, hmem.2]
    have hsub_inter : Icc (1 / 2 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hx.1], hx.2⟩
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) := by norm_num
      _ = volume (Icc (1 / 2 : ℝ) 1) := Real.volume_Icc.symm
      _ = μ (Icc (1 / 2 : ℝ) 1) := by
          rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub_inter]
      _ ≤ μ Ωᶜ := measure_mono hsub
  have hKpos : ∀ᵐ z ∂(μ.prod μ), 0 < K z.1 z.2 :=
    Filter.Eventually.of_forall fun z ↦ regularizedFractionalKernel_pos one_ne_zero 1 z.1 z.2
  have hKmeas : Measurable (Function.uncurry K) :=
    (continuous_uncurry_regularizedFractionalKernel one_ne_zero 1).measurable
  have hu_meas : Measurable u := (continuous_id.pow 2).neg.measurable
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    norm_num [u] at h1
  have hu_nonpos : ∀ x : ℝ, u x ≤ 0 := fun x ↦ neg_nonpos.mpr (sq_nonneg x)
  have hup_zero : ∀ x : ℝ, max (u x) 0 = 0 := fun x ↦ max_eq_right (hu_nonpos x)
  have hint : Integrable
      (fun z : ℝ × ℝ ↦ (u z.1 - u z.2) * (max (u z.1) 0 - max (u z.2) 0) * K z.1 z.2)
      (μ.prod μ) := by
    simp only [hup_zero, sub_self, mul_zero, zero_mul]
    exact integrable_zero _ _ _
  have hform : nonlocalDirichletForm μ K u (fun x ↦ max (u x) 0) ≤ 0 := by
    simp [nonlocalDirichletForm_apply, hup_zero]
  refine ⟨μ, hσ, K, Ω, u, hK, hΩ, hΩc, hKpos, hKmeas, hu_meas, hu_ne,
    fun x _ ↦ hu_nonpos x, hint, hform, ?_⟩
  exact hK.ae_nonpos_of_nonlocalDirichletForm_posPart_nonpos hΩ hΩc hKpos hKmeas hu_meas
    (fun x _ ↦ hu_nonpos x) hint hform

end MarkovAndMaximumPrinciples

end TauCeti.PDE

end
