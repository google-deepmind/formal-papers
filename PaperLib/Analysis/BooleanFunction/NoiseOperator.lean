module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Beckner–Ornstein–Uhlenbeck Noise Semigroup on the Boolean Hypercube

Spectral and product-kernel representations of the Beckner–Ornstein–Uhlenbeck noise operator
$T_\rho$, the antipodal involution, noise stability $\mathrm{Stab}_\rho(f)$, semigroup composition,
self-adjointness, coordinate expectation and discrete derivative commutation, coordinate-slice
decompositions for inductive hypercontractivity, and Markov positivity and $L^p$ contractivity on
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations

- `BooleanFunction.antipodal`, `BooleanFunction.antipodalEquiv`,
  `BooleanFunction.walshChar_antipodal`, `BooleanFunction.cubeExpect_antipodal`: antipodal
  involution $\bar{x}_i = \neg x_i$ and its action on Walsh characters and uniform expectations.
- `BooleanFunction.noiseOp`, `BooleanFunction.noiseKernel`, `BooleanFunction.noiseStab`:
  Beckner–Ornstein–Uhlenbeck noise operator $T_\rho$, product noise kernel $K_\rho(x, y)$, and
  noise stability $\mathrm{Stab}_\rho(f) = \langle f, T_\rho f \rangle$.
- `BooleanFunction.noiseOp_eq_sum_noiseKernel`, `BooleanFunction.noiseOp_eq_sum_fourierLevelProj`,
  `BooleanFunction.fourierCoeff_noiseOp`, `BooleanFunction.noiseOp_walshChar`,
  `BooleanFunction.HasFourierDegreeLE.noiseOp`: equivalence of spectral and product-kernel
  representations, homogeneous level expansion, and spectral multiplier properties.
- `BooleanFunction.noiseOp_one`, `BooleanFunction.noiseOp_zero_param`,
  `BooleanFunction.noiseOp_neg_one`, `BooleanFunction.noiseOp_noiseOp`: special correlation
  parameters ($\rho \in \{1, 0, -1\}$) and the semigroup law
  $T_{\rho_1} T_{\rho_2} = T_{\rho_1 \rho_2}$.
- `BooleanFunction.cubeInner_noiseOp_left`, `BooleanFunction.cubeExpect_noiseOp`,
  `BooleanFunction.coordExpect_noiseOp`, `BooleanFunction.coordDiff_noiseOp`,
  `BooleanFunction.fourierLevelProj_noiseOp`, `BooleanFunction.noiseOp_fourierLevelProj`,
  `BooleanFunction.fourierTruncProj_noiseOp`, `BooleanFunction.fourierWeight_noiseOp`:
  self-adjointness, expectation preservation, and commutation with coordinate expectations,
  discrete derivatives, and level/truncated projections.
- `BooleanFunction.noiseStab_eq_sum_fourierCoeff_sq`,
  `BooleanFunction.noiseStab_eq_sum_fourierWeight`, `BooleanFunction.cubeExpect_noiseOp_sq`,
  `BooleanFunction.cubeLpNorm_two_noiseOp_sq`, `BooleanFunction.abs_noiseStab_le`,
  `BooleanFunction.IsBoolValued.abs_noiseStab_le_one`: spectral and $L^2$-energy identities and
  bounds for noise stability.
- `BooleanFunction.sliceBool`, `BooleanFunction.cubeExpect_eq_avg_sliceBool`,
  `BooleanFunction.noiseOp_sliceBool_false`, `BooleanFunction.noiseOp_sliceBool_true`: coordinate
  slice embeddings and inductive slice decompositions of uniform expectations and $T_\rho$.
- `BooleanFunction.noiseKernel_symm`, `BooleanFunction.sum_noiseKernel_right`,
  `BooleanFunction.sum_noiseKernel_left`, `BooleanFunction.noiseKernel_nonneg`,
  `BooleanFunction.noiseOp_nonneg`, `BooleanFunction.noiseOp_mono`,
  `BooleanFunction.cubeLpNorm_noiseOp_le`: doubly stochastic Markov kernel properties, positivity
  preservation, monotonicity, and $L^p$ contractivity for $|\rho| \le 1$ and $p \ge 1$.
- `BooleanFunction.noiseStab_eq_cubeExpect_sum_noiseKernel`,
  `BooleanFunction.IsBoolValued.cubeExpect_sum_noiseKernel_eq`,
  `BooleanFunction.noiseOp_exp_neg_add`, `BooleanFunction.cubeLaplacian`,
  `BooleanFunction.cubeLaplacian_eq_sum_sub_coordExpect`,
  `BooleanFunction.cubeInner_cubeLaplacian_eq_totalInf`,
  `BooleanFunction.hasDerivAt_noiseStab_one`,
  `BooleanFunction.hasDerivAt_noiseOp_exp_neg_zero`: $\rho$-correlated pair coupling identities,
  continuous-time Markov semigroup parameterization $P_t = T_{e^{-t}}$, normalized hypercube
  Laplacian $\mathcal{L}$, Dirichlet-form identity $\langle f, \mathcal{L} f \rangle =
  \mathrm{Inf}(f)$, and infinitesimal generator derivatives.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Antipodal Involution on the Boolean Hypercube -/

section Antipodal

variable {ι : Type*}

/-- Bitwise complement (antipodal map) $\bar{x}$ on $\iota \to \mathrm{Bool}$, negating every
coordinate: $(\bar{x})_i := \neg x_i$. -/
def antipodal (x : Ω[ι]) : Ω[ι] := fun i ↦ !x i

/-- Definitional unfolding of `BooleanFunction.antipodal`. -/
lemma antipodal_def (x : Ω[ι]) : antipodal x = fun i ↦ !x i := rfl

@[simp, grind =]
lemma antipodal_apply (x : Ω[ι]) (i : ι) : antipodal x i = !x i := rfl

/-- The antipodal map is an involution on $\iota \to \mathrm{Bool}$. -/
@[simp, grind =]
lemma antipodal_antipodal (x : Ω[ι]) : antipodal (antipodal x) = x := by
  ext i
  simp

/-- Self-inverse equivalence on $\iota \to \mathrm{Bool}$ given by the antipodal map. -/
def antipodalEquiv : Ω[ι] ≃ Ω[ι] where
  toFun := antipodal
  invFun := antipodal
  left_inv := antipodal_antipodal
  right_inv := antipodal_antipodal

/-- Definitional unfolding of `BooleanFunction.antipodalEquiv`. -/
lemma antipodalEquiv_def :
    (antipodalEquiv : Ω[ι] ≃ Ω[ι]) =
      ⟨antipodal, antipodal, antipodal_antipodal, antipodal_antipodal⟩ := rfl

@[simp, grind =]
lemma antipodalEquiv_apply (x : Ω[ι]) : antipodalEquiv x = antipodal x := rfl

@[simp, grind =]
lemma antipodalEquiv_symm_apply (x : Ω[ι]) : antipodalEquiv.symm x = antipodal x := rfl

/-- Action of the antipodal map on a Walsh–Fourier character:
$\chi_S(\bar{x}) = (-1)^{|S|}\,\chi_S(x)$. -/
theorem walshChar_antipodal (S : Finset ι) (x : Ω[ι]) :
    walshChar S (antipodal x) = (-1 : ℝ) ^ S.card * walshChar S x := by
  rw [walshChar_def, walshChar_def]
  have hneg : ∀ i ∈ S, σ (antipodal x i) = (-1 : ℝ) * σ (x i) := fun i _ ↦ by
    rw [antipodal_apply, boolSign_not]
    ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]

end Antipodal

section AntipodalExpect

variable {ι : Type*} [Fintype ι]

/-- Uniform expectation on $\iota \to \mathrm{Bool}$ is invariant under the antipodal map. -/
@[simp]
theorem cubeExpect_antipodal (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ f (antipodal x)) = cubeExpect f :=
  cubeExpect_comp_equiv antipodalEquiv f

/-- Walsh–Fourier coefficient of $x \mapsto f(\bar{x})$ equals $(-1)^{|S|}\,\widehat{f}(S)$. -/
theorem fourierCoeff_antipodal (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ f (antipodal x)) S = (-1 : ℝ) ^ S.card * fourierCoeff f S := by
  rw [fourierCoeff_def, cubeInner_def, ← cubeExpect_antipodal]
  simp only [antipodal_antipodal, walshChar_antipodal]
  simp_rw [mul_left_comm _ ((-1 : ℝ) ^ S.card) _, cubeExpect_smul, ← cubeInner_def,
    ← fourierCoeff_def]

end AntipodalExpect

/-! ### Noise Operator, Product Noise Kernel, and Noise Stability -/

section NoiseDefs

variable {ι : Type*} [Fintype ι]

/-- The Beckner–Ornstein–Uhlenbeck noise operator $T_\rho$ at correlation $\rho \in \mathbb{R}$,
defined spectrally by
$T_\rho f(x) := \sum_{S \subseteq \iota} \rho^{|S|}\,\widehat{f}(S)\,\chi_S(x)$. -/
def noiseOp (ρ : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  ∑ S : Finset ι, ρ ^ S.card * fourierCoeff f S * walshChar S x

/-- Definitional unfolding of `BooleanFunction.noiseOp`. -/
lemma noiseOp_def (ρ : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp ρ f x = ∑ S : Finset ι, ρ ^ S.card * fourierCoeff f S * walshChar S x := rfl

/-- The factorized product noise kernel
$K_\rho(x, y) := \prod_{i \in \iota} \frac{1 + \rho\,\sigma(x_i)\,\sigma(y_i)}{2}$ on
$(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$. -/
def noiseKernel (ρ : ℝ) (x y : Ω[ι]) : ℝ :=
  ∏ i : ι, (1 + ρ * σ (x i) * σ (y i)) / 2

/-- Definitional unfolding of `BooleanFunction.noiseKernel`. -/
lemma noiseKernel_def (ρ : ℝ) (x y : Ω[ι]) :
    noiseKernel ρ x y = ∏ i : ι, (1 + ρ * σ (x i) * σ (y i)) / 2 := rfl

/-- The noise stability $\mathrm{Stab}_\rho(f) := \langle f, T_\rho f \rangle$ of
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ at correlation $\rho \in \mathbb{R}$. -/
def noiseStab (ρ : ℝ) (f : Ω[ι] → ℝ) : ℝ :=
  cubeInner f (noiseOp ρ f)

/-- Definitional unfolding of `BooleanFunction.noiseStab`. -/
lemma noiseStab_def (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseStab ρ f = cubeInner f (noiseOp ρ f) := rfl

/-! ### Kernel Equivalence and Level-Projection Expansion -/

/-- Walsh–Fourier expansion of the product noise kernel:
$K_\rho(x, y) = 2^{-|\iota|} \sum_{S \subseteq \iota} \rho^{|S|}\,\chi_S(x)\,\chi_S(y)$. -/
theorem noiseKernel_eq_sum_walshChar (ρ : ℝ) (x y : Ω[ι]) :
    noiseKernel ρ x y =
      (∑ S : Finset ι, ρ ^ S.card * walshChar S x * walshChar S y) / (2 : ℝ) ^ Fintype.card ι := by
  classical
  rw [noiseKernel_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [walshChar_def, walshChar_def, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const]

/-- **Equivalence of spectral and product-kernel representations**:
$T_\rho f(x) = \sum_{y \in \{0, 1\}^\iota} K_\rho(x, y)\,f(y)$. -/
theorem noiseOp_eq_sum_noiseKernel (ρ : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp ρ f x = ∑ y : Ω[ι], noiseKernel ρ x y * f y := by
  have hexp : ∀ y : Ω[ι], noiseKernel ρ x y * f y =
      ∑ S : Finset ι,
        (ρ ^ S.card * walshChar S x) * (f y * walshChar S y) * ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
    fun y ↦ by
      rw [noiseKernel_eq_sum_walshChar, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, noiseOp_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv, fourierCoeff_def,
    cubeInner_def, cubeExpect_def]
  ring

/-- Expansion of `BooleanFunction.noiseOp` into homogeneous Walsh–Fourier levels:
$T_\rho f(x) = \sum_{k = 0}^{|\iota|} \rho^k\,f^{=k}(x)$. -/
theorem noiseOp_eq_sum_fourierLevelProj (ρ : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp ρ f x = ∑ k ∈ Finset.range (Fintype.card ι + 1), ρ ^ k * fourierLevelProj k f x := by
  rw [noiseOp_def, ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierLevelProj_def, Finset.mul_sum, ← Finset.univ_filter_card_eq]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2, mul_assoc]

/-! ### Spectral Multiplier Action, Linearity, Special Parameters, and Semigroup Law -/

/-- Spectral multiplier formula $\widehat{T_\rho f}(S) = \rho^{|S|}\,\widehat{f}(S)$. -/
@[simp, grind =]
theorem fourierCoeff_noiseOp (ρ : ℝ) (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  classical
  change fourierCoeff (fun x ↦ ∑ T : Finset ι, (ρ ^ T.card * fourierCoeff f T) * walshChar T x) S =
    _
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS]) (fun hS ↦ absurd (Finset.mem_univ S) hS)]
  simp

@[simp, grind =]
lemma noiseOp_zero_fun (ρ : ℝ) : noiseOp ρ (0 : Ω[ι] → ℝ) = 0 := by
  ext x
  simp [noiseOp_def]

@[simp]
lemma noiseOp_const (ρ c : ℝ) : noiseOp ρ (fun _ : Ω[ι] ↦ c) = fun _ ↦ c := by
  ext x
  rw [noiseOp_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
    simp [fourierCoeff_const, hne]
  · intro h
    exact absurd (Finset.mem_univ ∅) h

/-- Additivity of the noise operator $T_\rho(f + g) = T_\rho f + T_\rho g$. -/
theorem noiseOp_add (ρ : ℝ) (f g : Ω[ι] → ℝ) :
    noiseOp ρ (fun x ↦ f x + g x) = fun x ↦ noiseOp ρ f x + noiseOp ρ g x := by
  ext x
  simp only [noiseOp_def, fourierCoeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction law $T_\rho(f - g) = T_\rho f - T_\rho g$. -/
theorem noiseOp_sub (ρ : ℝ) (f g : Ω[ι] → ℝ) :
    noiseOp ρ (fun x ↦ f x - g x) = fun x ↦ noiseOp ρ f x - noiseOp ρ g x := by
  ext x
  simp only [noiseOp_def, fourierCoeff_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
lemma noiseOp_neg (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseOp ρ (fun x ↦ -f x) = fun x ↦ -noiseOp ρ f x := by
  ext x
  simp only [noiseOp_def, fourierCoeff_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity $T_\rho(c f) = c\,T_\rho f$. -/
theorem noiseOp_smul (ρ c : ℝ) (f : Ω[ι] → ℝ) :
    noiseOp ρ (fun x ↦ c * f x) = fun x ↦ c * noiseOp ρ f x := by
  ext x
  simp only [noiseOp_def, fourierCoeff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sum linearity of `BooleanFunction.noiseOp`. -/
theorem noiseOp_sum {α : Type*} (ρ : ℝ) (s : Finset α) (f : α → Ω[ι] → ℝ) :
    noiseOp ρ (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, noiseOp ρ (f a) x := by
  ext x
  simp_rw [noiseOp_def, fourierCoeff_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Walsh–Fourier characters are eigenfunctions of $T_\rho$ with eigenvalue $\rho^{|S|}$. -/
@[simp, grind =]
theorem noiseOp_walshChar (ρ : ℝ) (S : Finset ι) :
    noiseOp ρ (walshChar S) = fun x ↦ ρ ^ S.card * walshChar S x := by
  classical
  ext x
  rw [noiseOp_def]
  simp_rw [fourierCoeff_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [Ne.symm hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]
  simp

/-- The noise operator preserves bounded Walsh–Fourier degree. -/
theorem HasFourierDegreeLE.noiseOp {d : ℕ} {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) (ρ : ℝ) :
    HasFourierDegreeLE d (BooleanFunction.noiseOp ρ f) :=
  fun S hS ↦ by rw [fourierCoeff_noiseOp, hf S hS, mul_zero]

/-- At correlation $\rho = 1$, $T_1$ is the identity operator. -/
@[simp, grind =]
theorem noiseOp_one (f : Ω[ι] → ℝ) : noiseOp 1 f = f := by
  ext x
  simpa [noiseOp_def] using (fourier_inversion f x).symm

/-- At correlation $\rho = 0$, $T_0 f$ is the constant function $\mathbb{E}[f]$. -/
@[simp, grind =]
theorem noiseOp_zero_param (f : Ω[ι] → ℝ) : noiseOp 0 f = fun _ ↦ cubeExpect f := by
  ext x
  rw [noiseOp_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hS)
    simp [zero_pow hcard]
  · intro h
    exact absurd (Finset.mem_univ ∅) h

/-- At correlation $\rho = -1$, $T_{-1} f(x) = f(\bar{x})$ evaluates $f$ at the antipodal point. -/
theorem noiseOp_neg_one (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    noiseOp (-1) f x = f (antipodal x) := by
  rw [fourier_inversion f (antipodal x), noiseOp_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [walshChar_antipodal]
  ring

/-- **Semigroup composition law**: $T_{\rho_1}(T_{\rho_2} f) = T_{\rho_1 \rho_2} f$. -/
@[simp, grind =]
theorem noiseOp_noiseOp (ρ₁ ρ₂ : ℝ) (f : Ω[ι] → ℝ) :
    noiseOp ρ₁ (noiseOp ρ₂ f) = noiseOp (ρ₁ * ρ₂) f := by
  ext x
  simp only [noiseOp_def, fourierCoeff_noiseOp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_pow]
  ring

/-! ### Self-Adjointness, Expectation Preservation, and Coordinate Calculus Commutation -/

/-- **Self-adjointness of $T_\rho$** with respect to `BooleanFunction.cubeInner`:
$\langle T_\rho f, g \rangle = \langle f, T_\rho g \rangle$. -/
theorem cubeInner_noiseOp_left (ρ : ℝ) (f g : Ω[ι] → ℝ) :
    cubeInner (noiseOp ρ f) g = cubeInner f (noiseOp ρ g) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp]
  ring

/-- The noise operator preserves uniform expectation: $\mathbb{E}[T_\rho f] = \mathbb{E}[f]$. -/
@[simp, grind =]
theorem cubeExpect_noiseOp (ρ : ℝ) (f : Ω[ι] → ℝ) :
    cubeExpect (noiseOp ρ f) = cubeExpect f := by
  simpa using fourierCoeff_noiseOp ρ f ∅

/-- Commutation of coordinate expectation $E_i$ with the noise operator $T_\rho$:
$E_i(T_\rho f) = T_\rho(E_i f)$. -/
theorem coordExpect_noiseOp (i : ι) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    coordExpect i (noiseOp ρ f) = noiseOp ρ (coordExpect i f) := by
  classical
  ext x
  rw [fourier_inversion (coordExpect i (noiseOp ρ f)) x, noiseOp_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_coordExpect, fourierCoeff_noiseOp, fourierCoeff_coordExpect]
  split_ifs <;> ring

/-- Commutation of discrete coordinate differentiation $D_i$ with the noise operator $T_\rho$:
$D_i(T_\rho f) = \rho\,T_\rho(D_i f)$. -/
theorem coordDiff_noiseOp (i : ι) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    coordDiff i (noiseOp ρ f) = fun x ↦ ρ * noiseOp ρ (coordDiff i f) x := by
  classical
  ext x
  rw [fourier_inversion (coordDiff i (noiseOp ρ f)) x, noiseOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_coordDiff, fourierCoeff_noiseOp, fourierCoeff_coordDiff]
  split_ifs with hi
  · ring
  · rw [Finset.card_insert_of_notMem hi, pow_succ']
    ring

/-- Action of $T_\rho$ on homogeneous level-$k$ projections:
$(T_\rho f)^{=k}(x) = \rho^k\,f^{=k}(x)$. -/
theorem fourierLevelProj_noiseOp (k : ℕ) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    fourierLevelProj k (noiseOp ρ f) = fun x ↦ ρ ^ k * fourierLevelProj k f x := by
  ext x
  rw [fourierLevelProj_def, fourierLevelProj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [fourierCoeff_noiseOp, (Finset.mem_powersetCard.mp hS).2]
  ring

/-- Commutation of $T_\rho$ with homogeneous level-$k$ projections:
$T_\rho(f^{=k})(x) = \rho^k\,f^{=k}(x)$. -/
theorem noiseOp_fourierLevelProj (k : ℕ) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseOp ρ (fourierLevelProj k f) = fun x ↦ ρ ^ k * fourierLevelProj k f x := by
  have hsum : fourierLevelProj k f =
      fun x ↦ ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, fourierCoeff f S * walshChar S x :=
    funext fun x ↦ fourierLevelProj_def k f x
  ext x
  rw [fourierLevelProj_def, hsum, noiseOp_sum]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [noiseOp_smul, noiseOp_walshChar, (Finset.mem_powersetCard.mp hS).2]
  ring

/-- Commutation of $T_\rho$ with truncated degree-$\le d$ projections:
$(T_\rho f)^{\le d} = T_\rho(f^{\le d})$. -/
theorem fourierTruncProj_noiseOp (d : ℕ) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    fourierTruncProj d (noiseOp ρ f) = noiseOp ρ (fourierTruncProj d f) := by
  ext x
  rw [fourier_inversion (fourierTruncProj d (noiseOp ρ f)) x, noiseOp_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_fourierTruncProj, fourierCoeff_fourierTruncProj, fourierCoeff_noiseOp]
  split_ifs <;> ring

/-- Action of $T_\rho$ on level-$k$ Fourier weights:
$W^k[T_\rho f] = \rho^{2k}\,W^k[f]$. -/
theorem fourierWeight_noiseOp (k : ℕ) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    fourierWeight k (noiseOp ρ f) = ρ ^ (2 * k) * fourierWeight k f := by
  rw [fourierWeight_def, fourierWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [fourierCoeff_noiseOp, (Finset.mem_powersetCard.mp hS).2, pow_mul]
  ring

/-! ### Spectral Identities for Noise Stability and Noisy $L^2$ Energy -/

/-- Spectral formula
$\mathrm{Stab}_\rho(f) = \sum_{S \subseteq \iota} \rho^{|S|}\,\widehat{f}(S)^2$. -/
theorem noiseStab_eq_sum_fourierCoeff_sq (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseStab ρ f = ∑ S : Finset ι, ρ ^ S.card * fourierCoeff f S ^ 2 := by
  rw [noiseStab_def, plancherel]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_noiseOp]
  ring

/-- Level-weight formula $\mathrm{Stab}_\rho(f) = \sum_{k = 0}^{|\iota|} \rho^k\,W^k[f]$. -/
theorem noiseStab_eq_sum_fourierWeight (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseStab ρ f = ∑ k ∈ Finset.range (Fintype.card ι + 1), ρ ^ k * fourierWeight k f := by
  rw [noiseStab_eq_sum_fourierCoeff_sq, ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierWeight_def, Finset.mul_sum, ← Finset.univ_filter_card_eq]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]

/-- Noisy $L^2$ energy identity $\mathbb{E}[(T_\rho f)^2] = \mathrm{Stab}_{\rho^2}(f)$. -/
theorem cubeExpect_noiseOp_sq (ρ : ℝ) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ noiseOp ρ f x ^ 2) = noiseStab (ρ ^ 2) f := by
  calc
    cubeExpect (fun x ↦ noiseOp ρ f x ^ 2) = cubeInner (noiseOp ρ f) (noiseOp ρ f) := by
      simp_rw [cubeInner_def, sq]
    _ = cubeInner f (noiseOp ρ (noiseOp ρ f)) := cubeInner_noiseOp_left ρ f (noiseOp ρ f)
    _ = noiseStab (ρ ^ 2) f := by rw [noiseOp_noiseOp, ← sq, noiseStab_def]

/-- Squared $L^2$ norm of $T_\rho f$ equals $\mathrm{Stab}_{\rho^2}(f)$. -/
theorem cubeLpNorm_two_noiseOp_sq (ρ : ℝ) (f : Ω[ι] → ℝ) :
    cubeLpNorm 2 (noiseOp ρ f) ^ 2 = noiseStab (ρ ^ 2) f := by
  rw [cubeLpNorm_two_sq, cubeExpect_noiseOp_sq]

/-- At correlation $\rho = 1$, noise stability equals the second moment $\mathbb{E}_x[f(x)^2]$. -/
@[simp, grind =]
theorem noiseStab_one (f : Ω[ι] → ℝ) :
    noiseStab 1 f = cubeExpect (fun x ↦ f x ^ 2) := by
  simp_rw [noiseStab_def, noiseOp_one, cubeInner_def, sq]

/-- At correlation $\rho = 0$, noise stability equals the squared mean $(\mathbb{E}_x[f(x)])^2$. -/
@[simp, grind =]
theorem noiseStab_zero (f : Ω[ι] → ℝ) :
    noiseStab 0 f = cubeExpect f ^ 2 := by
  rw [noiseStab_def, noiseOp_zero_param, cubeInner_def,
    show (fun x : Ω[ι] ↦ f x * cubeExpect f) = fun x ↦ cubeExpect f * f x from
      funext fun _ ↦ mul_comm _ _,
    cubeExpect_smul, sq]

/-- For $\rho \ge 0$, noise stability $\mathrm{Stab}_\rho(f)$ is nonnegative. -/
theorem noiseStab_nonneg_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (f : Ω[ι] → ℝ) :
    0 ≤ noiseStab ρ f := by
  rw [noiseStab_eq_sum_fourierCoeff_sq]
  exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (pow_nonneg hρ S.card) (sq_nonneg _)

/-- At correlation $\rho = -1$, $\mathrm{Stab}_{-1}(f) = \mathbb{E}_x[f(x)\,f(\bar{x})]$. -/
theorem noiseStab_neg_one (f : Ω[ι] → ℝ) :
    noiseStab (-1) f = cubeExpect (fun x ↦ f x * f (antipodal x)) := by
  simp_rw [noiseStab_def, cubeInner_def, noiseOp_neg_one]

/-- Coordinate influence under noise:
$\mathrm{Inf}_i[T_\rho f] = \rho^2\,\mathrm{Stab}_{\rho^2}(D_i f)$. -/
theorem coordInf_noiseOp (i : ι) (ρ : ℝ) (f : Ω[ι] → ℝ) :
    coordInf i (noiseOp ρ f) = ρ ^ 2 * noiseStab (ρ ^ 2) (coordDiff i f) := by
  rw [coordInf_def, coordDiff_noiseOp]
  simp_rw [mul_pow]
  rw [cubeExpect_smul, cubeExpect_noiseOp_sq]

end NoiseDefs

/-! ### Coordinate-Slice Embeddings and Inductive Noise Decomposition -/

section SliceDefs

variable {ι : Type*} [DecidableEq ι]

/-- Coordinate-slice embedding inserting bit $b \in \mathrm{Bool}$ at coordinate $i \in \iota$ and
evaluating $y$ on `{j : ι // j ≠ i}`. -/
def sliceBool (i : ι) (b : Bool) (y : {j : ι // j ≠ i} → Bool) : Ω[ι] :=
  fun j ↦ if h : j = i then b else y ⟨j, h⟩

/-- Definitional unfolding of `BooleanFunction.sliceBool`. -/
lemma sliceBool_def (i : ι) (b : Bool) (y : {j : ι // j ≠ i} → Bool) :
    sliceBool i b y = fun j ↦ if h : j = i then b else y ⟨j, h⟩ := rfl

@[simp, grind =]
lemma sliceBool_same (i : ι) (b : Bool) (y : {j : ι // j ≠ i} → Bool) :
    sliceBool i b y i = b := by
  simp [sliceBool_def]

@[simp, grind =]
lemma sliceBool_of_ne (i : ι) (b : Bool) (y : {j : ι // j ≠ i} → Bool) {j : ι} (hj : j ≠ i) :
    sliceBool i b y j = y ⟨j, hj⟩ := by
  simp [sliceBool_def, hj]

@[simp]
lemma update_sliceBool (i : ι) (b c : Bool) (y : {j : ι // j ≠ i} → Bool) :
    Function.update (sliceBool i b y) i c = sliceBool i c y := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

end SliceDefs

section SliceCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def sliceSplitEquiv (i : ι) : Bool × ({j : ι // j ≠ i} → Bool) ≃ Ω[ι] where
  toFun p := sliceBool i p.1 p.2
  invFun x := (x i, fun j ↦ x j.val)
  left_inv p := by
    rcases p with ⟨b, y⟩
    refine Prod.ext (sliceBool_same i b y) (funext fun j ↦ sliceBool_of_ne i b y j.property)
  right_inv x := by
    ext j
    by_cases hj : j = i
    · subst hj
      exact sliceBool_same j (x j) _
    · exact sliceBool_of_ne i (x i) _ hj

private lemma card_sub_coord_add_one (i : ι) :
    Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
  have heq : Fintype.card {j : ι // j = i} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, heq]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)

private lemma sum_boolCube_sliceBool (i : ι) (g : Ω[ι] → ℝ) :
    (@Finset.sum Ω[ι] ℝ _ (@Finset.univ Ω[ι] instFintypeBoolCube) g) =
      (@Finset.sum ({j : ι // j ≠ i} → Bool) ℝ _
          (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube)
          (fun y ↦ g (sliceBool i false y))) +
        @Finset.sum ({j : ι // j ≠ i} → Bool) ℝ _
          (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube)
          (fun y ↦ g (sliceBool i true y)) := by
  have hu1 : (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
    ext x
    simp [@Finset.mem_univ _ Pi.instFintype]
  have hu2 : (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube) =
      (@Finset.univ ({j : ι // j ≠ i} → Bool) Pi.instFintype) := by
    ext y
    simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hu1, hu2, ← (sliceSplitEquiv i).sum_comp, Fintype.sum_prod_type]
  simp [sliceSplitEquiv, add_comm]

/-- Uniform expectation on $\iota \to \mathrm{Bool}$ splits as the average of uniform expectations
over the two codimension-one coordinate slices $x_i = \mathrm{false}$ and $x_i = \mathrm{true}$. -/
theorem cubeExpect_eq_avg_sliceBool (i : ι) (f : Ω[ι] → ℝ) :
    cubeExpect f =
      (cubeExpect (fun y ↦ f (sliceBool i false y)) +
        cubeExpect (fun y ↦ f (sliceBool i true y))) / 2 := by
  rw [cubeExpect_def, cubeExpect_def, cubeExpect_def, sum_boolCube_sliceBool i f,
    ← card_sub_coord_add_one i, pow_succ]
  ring

private lemma noiseKernel_sliceBool (i : ι) (ρ : ℝ) (b c : Bool)
    (y z : {j : ι // j ≠ i} → Bool) :
    noiseKernel ρ (sliceBool i b y) (sliceBool i c z) =
      ((1 + ρ * σ b * σ c) / 2) * noiseKernel ρ y z := by
  rw [noiseKernel_def, noiseKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ j.val⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ ?_)
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hne]

private lemma noiseOp_sliceBool_eq (i : ι) (ρ : ℝ) (b : Bool) (f : Ω[ι] → ℝ)
    (y : {j : ι // j ≠ i} → Bool) :
    noiseOp ρ f (sliceBool i b y) =
      ((1 + ρ * σ b) / 2) * noiseOp ρ (fun z ↦ f (sliceBool i false z)) y +
        ((1 - ρ * σ b) / 2) * noiseOp ρ (fun z ↦ f (sliceBool i true z)) y := by
  rw [noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel,
    sum_boolCube_sliceBool i (fun x ↦ noiseKernel ρ (sliceBool i b y) x * f x)]
  simp only [noiseKernel_sliceBool, boolSign_false, boolSign_true, mul_one, mul_neg_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Coordinate-slice recursion for `BooleanFunction.noiseOp` on the $x_i = \mathrm{false}$ slice,
expressing $T_\rho f(y^{i \mapsto 0})$ in terms of $T_\rho$ on the codimension-one slices. -/
theorem noiseOp_sliceBool_false (i : ι) (ρ : ℝ) (f : Ω[ι] → ℝ) (y : {j : ι // j ≠ i} → Bool) :
    noiseOp ρ f (sliceBool i false y) =
      (noiseOp ρ (fun z ↦ f (sliceBool i false z)) y +
        noiseOp ρ (fun z ↦ f (sliceBool i true z)) y) / 2 +
      ρ * ((noiseOp ρ (fun z ↦ f (sliceBool i false z)) y -
        noiseOp ρ (fun z ↦ f (sliceBool i true z)) y) / 2) := by
  rw [noiseOp_sliceBool_eq, boolSign_false]
  ring

/-- Coordinate-slice recursion for `BooleanFunction.noiseOp` on the $x_i = \mathrm{true}$ slice,
expressing $T_\rho f(y^{i \mapsto 1})$ in terms of $T_\rho$ on the codimension-one slices. -/
theorem noiseOp_sliceBool_true (i : ι) (ρ : ℝ) (f : Ω[ι] → ℝ) (y : {j : ι // j ≠ i} → Bool) :
    noiseOp ρ f (sliceBool i true y) =
      (noiseOp ρ (fun z ↦ f (sliceBool i false z)) y +
        noiseOp ρ (fun z ↦ f (sliceBool i true z)) y) / 2 -
      ρ * ((noiseOp ρ (fun z ↦ f (sliceBool i false z)) y -
        noiseOp ρ (fun z ↦ f (sliceBool i true z)) y) / 2) := by
  rw [noiseOp_sliceBool_eq, boolSign_true]
  ring

end SliceCalculus

/-! ### Markov Kernel Positivity and $L^p$ Contractivity -/

section MarkovAndContractivity

variable {ι : Type*} [Fintype ι]

/-- Symmetry of the product noise kernel: $K_\rho(x, y) = K_\rho(y, x)$. -/
theorem noiseKernel_symm (ρ : ℝ) (x y : Ω[ι]) :
    noiseKernel ρ x y = noiseKernel ρ y x := by
  rw [noiseKernel_def, noiseKernel_def]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Right stochasticity of the product noise kernel:
$\sum_{y \in \{0, 1\}^\iota} K_\rho(x, y) = 1$. -/
@[simp]
theorem sum_noiseKernel_right (ρ : ℝ) (x : Ω[ι]) :
    (∑ y : Ω[ι], noiseKernel ρ x y) = 1 := by
  have h1 := noiseOp_eq_sum_noiseKernel ρ (fun _ ↦ (1 : ℝ)) x
  simpa only [noiseOp_const, mul_one] using h1.symm

/-- Left stochasticity of the product noise kernel:
$\sum_{x \in \{0, 1\}^\iota} K_\rho(x, y) = 1$. -/
@[simp]
theorem sum_noiseKernel_left (ρ : ℝ) (y : Ω[ι]) :
    (∑ x : Ω[ι], noiseKernel ρ x y) = 1 := by
  simp_rw [noiseKernel_symm _ _ y]
  exact sum_noiseKernel_right ρ y

/-- When $|\rho| \le 1$, the product noise kernel $K_\rho(x, y)$ is pointwise nonnegative. -/
theorem noiseKernel_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Ω[ι]) :
    0 ≤ noiseKernel ρ x y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hρ
  rw [noiseKernel_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rcases boolSign_eq_one_or_neg_one (x i) with hxi | hxi <;>
    rcases boolSign_eq_one_or_neg_one (y i) with hyi | hyi <;>
    rw [hxi, hyi] <;> linarith

/-- **Positivity preservation**: when $|\rho| \le 1$, $f \ge 0$ pointwise implies
$T_\rho f \ge 0$ pointwise. -/
theorem noiseOp_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : Ω[ι] → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Ω[ι]) :
    0 ≤ noiseOp ρ f x := by
  rw [noiseOp_eq_sum_noiseKernel]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (noiseKernel_nonneg hρ x y) (hf y)

/-- Pointwise monotonicity of $T_\rho$ when $|\rho| \le 1$. -/
theorem noiseOp_mono {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : Ω[ι] → ℝ} (hfg : ∀ x, f x ≤ g x) (x : Ω[ι]) :
    noiseOp ρ f x ≤ noiseOp ρ g x := by
  have hsub := noiseOp_nonneg hρ (f := fun y ↦ g y - f y) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rw [noiseOp_sub] at hsub
  linarith

/-- Pointwise triangle inequality $|T_\rho f(x)| \le T_\rho(|f|)(x)$ when $|\rho| \le 1$. -/
theorem abs_noiseOp_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    |noiseOp ρ f x| ≤ noiseOp ρ (fun y ↦ |f y|) x := by
  refine abs_le.mpr ⟨?_, noiseOp_mono hρ (fun y ↦ le_abs_self (f y)) x⟩
  have hle := noiseOp_mono hρ (f := fun y ↦ -|f y|) (g := f) (fun y ↦ neg_abs_le (f y)) x
  simpa only [noiseOp_neg] using hle

/-- Pointwise Jensen inequality $|T_\rho f(x)|^p \le T_\rho(|f|^p)(x)$ for $p \ge 1$ and
$|\rho| \le 1$. -/
theorem abs_noiseOp_rpow_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    |noiseOp ρ f x| ^ p ≤ noiseOp ρ (fun y ↦ |f y| ^ p) x := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  calc
    |noiseOp ρ f x| ^ p ≤ (noiseOp ρ (fun y ↦ |f y|) x) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_noiseOp_le hρ f x) hp0
    _ = (∑ y : Ω[ι], noiseKernel ρ x y * |f y|) ^ p := by rw [noiseOp_eq_sum_noiseKernel]
    _ ≤ ∑ y : Ω[ι], noiseKernel ρ x y * |f y| ^ p :=
      Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (noiseKernel ρ x) (fun y ↦ |f y|)
        (fun y _ ↦ noiseKernel_nonneg hρ x y) (sum_noiseKernel_right ρ x)
        (fun y _ ↦ abs_nonneg (f y)) hp
    _ = noiseOp ρ (fun y ↦ |f y| ^ p) x := (noiseOp_eq_sum_noiseKernel ρ _ x).symm

/-- **$L^p$ contractivity of the noise semigroup**: for $p \ge 1$ and $|\rho| \le 1$,
$\|T_\rho f\|_p \le \|f\|_p$. -/
theorem cubeLpNorm_noiseOp_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) :
    cubeLpNorm p (noiseOp ρ f) ≤ cubeLpNorm p f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hexp : cubeExpect (fun x ↦ |noiseOp ρ f x| ^ p) ≤ cubeExpect (fun x ↦ |f x| ^ p) :=
    (cubeExpect_mono (abs_noiseOp_rpow_le hp hρ f)).trans_eq (cubeExpect_noiseOp ρ _)
  rw [cubeLpNorm_def, cubeLpNorm_def]
  exact Real.rpow_le_rpow
    (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p) hexp (by positivity)

/-- When $|\rho| \le 1$, $|\mathrm{Stab}_\rho(f)| \le \mathbb{E}[f^2]$. -/
theorem abs_noiseStab_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Ω[ι] → ℝ) :
    |noiseStab ρ f| ≤ cubeExpect (fun x ↦ f x ^ 2) := by
  rw [noiseStab_eq_sum_fourierCoeff_sq, parseval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (fourierCoeff f S))]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ)

/-- For Boolean-valued $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ and $|\rho| \le 1$,
$|\mathrm{Stab}_\rho(f)| \le 1$. -/
theorem IsBoolValued.abs_noiseStab_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) : |noiseStab ρ f| ≤ 1 :=
  (abs_noiseStab_le hρ f).trans_eq hf.cubeExpect_sq

end MarkovAndContractivity

/-! ### Correlated Hypercube Pairs, Hypercube Laplacian, and Infinitesimal Generator -/

section CorrelatedPairsAndGenerator

variable {ι : Type*} [Fintype ι]

/-- Bilinear transition-kernel expectation formula for noise stability:
$\mathrm{Stab}_\rho(f) =
\mathbb{E}_x\bigl[\sum_{y \in \{0, 1\}^\iota} K_\rho(x, y)\,f(x)\,f(y)\bigr]$. -/
theorem noiseStab_eq_cubeExpect_sum_noiseKernel (ρ : ℝ) (f : Ω[ι] → ℝ) :
    noiseStab ρ f = cubeExpect (fun x ↦ ∑ y : Ω[ι], noiseKernel ρ x y * (f x * f y)) := by
  rw [noiseStab_def, cubeInner_def]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rw [noiseOp_eq_sum_noiseKernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Under the $\rho$-correlated hypercube transition kernel $K_\rho(x, y)$, any Boolean-valued
function $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ satisfies
$\mathbb{E}_x\bigl[\sum_{y : f(x) = f(y)} K_\rho(x, y)\bigr] =
\frac{1 + \mathrm{Stab}_\rho(f)}{2}$. -/
theorem IsBoolValued.cubeExpect_sum_noiseKernel_eq {f : Ω[ι] → ℝ} (hf : IsBoolValued f)
    (ρ : ℝ) :
    cubeExpect (fun x ↦ ∑ y : Ω[ι], if f x = f y then noiseKernel ρ x y else 0) =
      (1 + noiseStab ρ f) / 2 := by
  have hpt : (fun x : Ω[ι] ↦ ∑ y : Ω[ι], if f x = f y then noiseKernel ρ x y else 0) =
      fun x ↦ (1 / 2 : ℝ) * ((∑ y : Ω[ι], noiseKernel ρ x y) +
        ∑ y : Ω[ι], noiseKernel ρ x y * (f x * f y)) := funext fun x ↦ by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rw [hx, hy] <;> norm_num <;> ring
  rw [hpt]
  simp_rw [sum_noiseKernel_right]
  rw [cubeExpect_smul, cubeExpect_add, cubeExpect_const, ← noiseStab_eq_cubeExpect_sum_noiseKernel]
  ring

/-- Continuous-time symmetric Markov semigroup composition
$T_{e^{-(t + s)}} f = T_{e^{-t}}(T_{e^{-s}} f)$. -/
theorem noiseOp_exp_neg_add (t s : ℝ) (f : Ω[ι] → ℝ) :
    noiseOp (Real.exp (-(t + s))) f = noiseOp (Real.exp (-t)) (noiseOp (Real.exp (-s)) f) := by
  rw [neg_add, Real.exp_add, noiseOp_noiseOp]

/-- Normalized hypercube Laplacian
$\mathcal{L} f(x) := \sum_{S \subseteq \iota} |S|\,\widehat{f}(S)\,\chi_S(x)$. -/
def cubeLaplacian (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff f S * walshChar S x

/-- Definitional unfolding of `BooleanFunction.cubeLaplacian`. -/
lemma cubeLaplacian_def (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    cubeLaplacian f x = ∑ S : Finset ι, (S.card : ℝ) * fourierCoeff f S * walshChar S x := rfl

@[simp, grind =]
lemma fourierCoeff_cubeLaplacian (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (cubeLaplacian f) S = (S.card : ℝ) * fourierCoeff f S := by
  classical
  change fourierCoeff
    (fun x ↦ ∑ T : Finset ι, ((T.card : ℝ) * fourierCoeff f T) * walshChar T x) S = _
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hm ↦ absurd (Finset.mem_univ S) hm)]
  simp

/-- Coordinate-expectation representation of the normalized hypercube Laplacian:
$\mathcal{L} f(x) = \sum_{i \in \iota} (f(x) - E_i f(x))$. -/
theorem cubeLaplacian_eq_sum_sub_coordExpect (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    cubeLaplacian f x = ∑ i : ι, (f x - coordExpect i f x) := by
  classical
  rw [fourier_inversion (cubeLaplacian f) x,
    fourier_inversion (fun y ↦ ∑ i : ι, (f y - coordExpect i f y)) x]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_cubeLaplacian, fourierCoeff_sum]
  simp_rw [fourierCoeff_sub, fourierCoeff_coordExpect]
  have hsum : (∑ i : ι, (fourierCoeff f S - if i ∈ S then 0 else fourierCoeff f S)) =
      (S.card : ℝ) * fourierCoeff f S := by
    have hite : ∀ i : ι, fourierCoeff f S - (if i ∈ S then 0 else fourierCoeff f S) =
        if i ∈ S then fourierCoeff f S else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]

/-- Dirichlet-form identity $\langle f, \mathcal{L} f \rangle = \mathrm{Inf}(f)$. -/
theorem cubeInner_cubeLaplacian_eq_totalInf (f : Ω[ι] → ℝ) :
    cubeInner f (cubeLaplacian f) = totalInf f := by
  rw [plancherel, totalInf_eq_sum_card_mul_fourierCoeff_sq]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_cubeLaplacian]
  ring

/-- Derivative of noise stability at $\rho = 1$:
$\frac{d}{d\rho}\big|_{\rho = 1} \mathrm{Stab}_\rho(f) = \mathrm{Inf}(f)$. -/
theorem hasDerivAt_noiseStab_one (f : Ω[ι] → ℝ) :
    HasDerivAt (fun ρ ↦ noiseStab ρ f) (totalInf f) 1 := by
  have hfun : (fun ρ : ℝ ↦ noiseStab ρ f) =
      fun ρ ↦ ∑ S : Finset ι, ρ ^ S.card * fourierCoeff f S ^ 2 :=
    funext fun ρ ↦ noiseStab_eq_sum_fourierCoeff_sq ρ f
  rw [hfun, totalInf_eq_sum_card_mul_fourierCoeff_sq]
  have hd : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      HasDerivAt (fun ρ : ℝ ↦ ρ ^ S.card * fourierCoeff f S ^ 2)
        ((S.card : ℝ) * fourierCoeff f S ^ 2) 1 := fun S _ ↦ by
    simpa only [one_pow, mul_one] using
      (hasDerivAt_pow S.card (1 : ℝ)).mul_const (fourierCoeff f S ^ 2)
  exact HasDerivAt.fun_sum hd

/-- Infinitesimal generator identity at $t = 0$:
$\frac{d}{dt}\big|_{t = 0} T_{e^{-t}} f(x) = -\mathcal{L} f(x)$. -/
theorem hasDerivAt_noiseOp_exp_neg_zero (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    HasDerivAt (fun t ↦ noiseOp (Real.exp (-t)) f x) (-cubeLaplacian f x) 0 := by
  have hfun : (fun t : ℝ ↦ noiseOp (Real.exp (-t)) f x) =
      fun t ↦ ∑ S : Finset ι, Real.exp (-(S.card : ℝ) * t) * (fourierCoeff f S * walshChar S x) :=
    funext fun t ↦ by
      rw [noiseOp_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Real.exp_natCast_mul, mul_neg, neg_mul, mul_assoc]
  rw [hfun, cubeLaplacian_def, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun S _ ↦ ?_
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(S.card : ℝ) * t)) (-(S.card : ℝ)) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-(S.card : ℝ))).exp
  simpa only [neg_mul, mul_assoc] using hexp.mul_const (fourierCoeff f S * walshChar S x)

end CorrelatedPairsAndGenerator

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2 → Bool` -/

section Witnesses

/-- Non-vacuity witness: `noiseOp (1 / 2)` strictly attenuates a degree-one character while
preserving positivity and $L^2$ contractivity on `Fin 2 → Bool`. -/
lemma exists_noiseOp_strict_contraction_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ noiseOp (1 / 2) f x) ∧
      cubeLpNorm 2 (noiseOp (1 / 2) f) < cubeLpNorm 2 f := by
  refine ⟨fun x ↦ 1 + walshChar {0} x, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rcases walshChar_eq_one_or_neg_one ({0} : Finset (Fin 2)) x with h | h <;> linarith
  · refine noiseOp_nonneg (by norm_num) (fun y ↦ ?_) x
    rcases walshChar_eq_one_or_neg_one ({0} : Finset (Fin 2)) y with h | h <;> linarith
  · let f : Ω[Fin 2] → ℝ := fun x ↦ 1 + walshChar {0} x
    have hf_op : noiseOp (1 / 2) f = fun x ↦ 1 + (1 / 2 : ℝ) * walshChar {0} x := by
      dsimp [f]
      rw [noiseOp_add, noiseOp_const, noiseOp_walshChar]
      simp
    have hE0 : cubeExpect (walshChar ({0} : Finset (Fin 2))) = 0 := by
      simp [cubeExpect_walshChar]
    have hsq1 : cubeExpect (fun x : Ω[Fin 2] ↦ f x ^ 2) = 2 := by
      have hexp : (fun x : Ω[Fin 2] ↦ f x ^ 2) =
          fun x ↦ (1 + 2 * walshChar {0} x) + 1 := funext fun x ↦ by
        dsimp [f]
        linear_combination walshChar_sq ({0} : Finset (Fin 2)) x
      rw [hexp, cubeExpect_add, cubeExpect_add, cubeExpect_const, cubeExpect_smul, hE0]
      norm_num
    have hsq2 : cubeExpect (fun x : Ω[Fin 2] ↦ noiseOp (1 / 2) f x ^ 2) = 5 / 4 := by
      have hexp : (fun x : Ω[Fin 2] ↦ noiseOp (1 / 2) f x ^ 2) =
          fun x ↦ (1 + walshChar {0} x) + 1 / 4 := funext fun x ↦ by
        rw [hf_op]
        linear_combination (1 / 4 : ℝ) * walshChar_sq ({0} : Finset (Fin 2)) x
      rw [hexp, cubeExpect_add, cubeExpect_add, cubeExpect_const, cubeExpect_const, hE0]
      norm_num
    have hlt_sq : cubeLpNorm 2 (noiseOp (1 / 2) f) ^ 2 < cubeLpNorm 2 f ^ 2 := by
      rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq, hsq1, hsq2]
      norm_num
    nlinarith [cubeLpNorm_nonneg 2 (noiseOp (1 / 2) f), cubeLpNorm_nonneg 2 f]

/-- Sharpness of $|\rho| \le 1$ for positivity preservation: at $\rho = 2$ on `Fin 2 → Bool`,
`BooleanFunction.noiseOp` sends a nonnegative function to a function taking negative values. -/
theorem exists_nonneg_noiseOp_two_neg_fin_two :
    ∃ (f : Ω[Fin 2] → ℝ) (x : Ω[Fin 2]), (∀ y, 0 ≤ f y) ∧ noiseOp 2 f x < 0 := by
  refine ⟨fun y ↦ 1 + walshChar {0} y, fun _ ↦ true, fun y ↦ ?_, ?_⟩
  · rcases walshChar_eq_one_or_neg_one ({0} : Finset (Fin 2)) y with h | h <;> linarith
  · rw [noiseOp_add, noiseOp_const, noiseOp_walshChar]
    norm_num [walshChar_singleton]

/-- Sharpness of $|\rho| \le 1$ for $L^2$ contractivity: at $\rho = 2$ on `Fin 2 → Bool`,
`BooleanFunction.noiseOp` strictly expands the $L^2$ norm of a degree-one Walsh character. -/
theorem exists_cubeLpNorm_two_lt_noiseOp_two_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, cubeLpNorm 2 f < cubeLpNorm 2 (noiseOp 2 f) := by
  refine ⟨walshChar {0}, ?_⟩
  have h1 : cubeLpNorm 2 (walshChar ({0} : Finset (Fin 2))) ^ 2 = 1 := by
    rw [cubeLpNorm_two_sq]
    simp_rw [walshChar_sq, cubeExpect_const]
  have h2 : cubeLpNorm 2 (noiseOp 2 (walshChar ({0} : Finset (Fin 2)))) ^ 2 = 4 := by
    rw [cubeLpNorm_two_sq, noiseOp_walshChar]
    simp only [Finset.card_singleton, pow_one, mul_pow, walshChar_sq, mul_one, cubeExpect_const]
    norm_num
  nlinarith [cubeLpNorm_nonneg 2 (walshChar ({0} : Finset (Fin 2))),
    cubeLpNorm_nonneg 2 (noiseOp 2 (walshChar ({0} : Finset (Fin 2))))]

end Witnesses

end BooleanFunction
