module

public import PaperLib.Analysis.Fourier.WienerNorm
public import PaperLib.Combinatorics.Additive.RegularBohr

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Expectation-Normalized Convolutions, Discrete $L^p(\nu)$ Norms, and Regular Bohr Approximation

This module develops probability-normalized discrete analysis on finite additive abelian groups
`G` together with the regular Bohr convolution approximation lemmas of Bloom and Sisask:

1. **Expectation-normalized operators**: indicator density `AddChar.indicatorFun`, normalized
   density `AddChar.normalizedDensity`, normalized subset indicator `AddChar.normalizedIndicator`,
   probability-measure predicate `AddChar.IsProbDist`, inner products `AddChar.expectInner` and
   `AddChar.expectInnerWeighted`, discrete norms `AddChar.expectLpNorm`,
   `AddChar.expectLpNormWeighted`, `AddChar.expectLpNormReal`,
   `AddChar.expectLpNormWeightedReal`, and `AddChar.expectLinfNorm`, additive convolution
   `AddChar.expectConv`, difference convolution `AddChar.diffConv`, iterated convolution
   `AddChar.iterExpectConv`, and translation `AddChar.translateFun`.
2. **Fourier and $L^p$ properties**: bridge to `AddChar.fourierTransform` and
   `AddChar.compactConv`, spectral nonnegativity `AddChar.IsSpectrallyNonneg`, self-difference
   spectral nonnegativity `AddChar.isSpectrallyNonneg_diffConv_self`, adjoint identities,
   $L^1$/$L^\infty$ and weighted Hölder inequalities, and $L^p(\nu)$ monotonicity.
3. **Regular Bohr convolution lemmas**:
   - `AddChar.BohrSpec.le_two_mul_expectConv_dilate` (pointwise domination
     `μ_B ≤ 2 * (μ_{B_{1+ρ}} ∗ ν)` for `0 ≤ ρ ≤ 1 / (200 * rank)`).
   - `AddChar.BohrSpec.expectLpNorm_one_expectConv_sub_le` (total-variation approximation
     `‖μ_B ∗ ν - μ_B‖₁ ≤ 200 * ρ * rank`).
   - `AddChar.BohrSpec.abs_expectInner_expectConv_sub_le` (inner-product approximation
     `|⟨f ∗ ν, μ_B⟩ - ⟨f, μ_B⟩| ≤ 200 * ‖f‖_∞ * ρ * rank`).

## Main declarations

- `AddChar.indicatorFun`, `AddChar.normalizedDensity`, `AddChar.normalizedIndicator`,
  `AddChar.IsProbDist`, `AddChar.expectInner`, `AddChar.expectInnerWeighted`,
  `AddChar.expectLpNorm`, `AddChar.expectLpNormWeighted`, `AddChar.expectLpNormReal`,
  `AddChar.expectLpNormWeightedReal`, `AddChar.expectLinfNorm`,
  `AddChar.expectConv`, `AddChar.diffConv`, `AddChar.iterExpectConv`, `AddChar.translateFun`
- `AddChar.IsSpectrallyNonneg`, `AddChar.isSpectrallyNonneg_diffConv_self`
- `AddChar.BohrSpec.le_two_mul_expectConv_dilate`,
  `AddChar.BohrSpec.expectLpNorm_one_expectConv_sub_le`,
  `AddChar.BohrSpec.abs_expectInner_expectConv_sub_le`

## References

* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace AddChar

/-! ### Expectation-Normalized Operators and Probability Distributions -/

section Indicator

variable {G : Type*}

/-- The real-valued indicator function of a finite subset `A ⊆ G`. -/
noncomputable def indicatorFun (A : Finset G) (x : G) : ℝ :=
  (A : Set G).indicator 1 x

theorem indicatorFun_def (A : Finset G) :
    indicatorFun A = fun x ↦ (A : Set G).indicator 1 x := by rfl

@[simp, grind =]
theorem indicatorFun_apply (A : Finset G) (x : G) :
    indicatorFun A x = (A : Set G).indicator 1 x := by rfl

theorem indicatorFun_nonneg (A : Finset G) (x : G) : 0 ≤ indicatorFun A x := by
  by_cases hx : x ∈ A <;> simp [indicatorFun_apply, hx]

theorem indicatorFun_le_one (A : Finset G) (x : G) : indicatorFun A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [indicatorFun_apply, hx]

theorem indicatorFun_eq_zero_of_notMem {A : Finset G} {x : G} (hx : x ∉ A) :
    indicatorFun A x = 0 := by
  simp [indicatorFun_apply, hx]

theorem indicatorFun_eq_one_of_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    indicatorFun A x = 1 := by
  simp [indicatorFun_apply, hx]

end Indicator

section FiniteOperators

variable {G : Type*} [Fintype G]

theorem expect_indicatorFun (A : Finset G) :
    𝔼 x : G, indicatorFun A x = (#A : ℝ) / Fintype.card G := by
  classical
  simp only [indicatorFun_apply]
  rw [Finset.expect_indicator_one, Finset.dens]
  push_cast
  rfl

/-- Normalization `f(x) / 𝔼[f]` scaling `f : G → ℝ` to expectation `1` when `𝔼[f] ≠ 0`. -/
noncomputable def normalizedDensity (f : G → ℝ) (x : G) : ℝ :=
  f x / 𝔼 y : G, f y

theorem normalizedDensity_def (f : G → ℝ) :
    normalizedDensity f = fun x ↦ f x / 𝔼 y : G, f y := by rfl

@[simp, grind =]
theorem normalizedDensity_apply (f : G → ℝ) (x : G) :
    normalizedDensity f x = f x / 𝔼 y : G, f y := by rfl

theorem normalizedDensity_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ normalizedDensity f x := by
  refine div_nonneg (hf x) ?_
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hf y) (Nat.cast_nonneg _)

theorem expect_normalizedDensity_eq_one {f : G → ℝ} (hf : 𝔼 y : G, f y ≠ 0) :
    𝔼 x : G, normalizedDensity f x = 1 := by
  simp_rw [normalizedDensity_apply, div_eq_mul_inv]
  rw [← Finset.expect_mul Finset.univ f (𝔼 y : G, f y)⁻¹]
  exact mul_inv_cancel₀ hf

/-- The expectation-normalized indicator `μ_A = (|G| / |A|) · 1_A` of `A : Finset G`. -/
noncomputable def normalizedIndicator (A : Finset G) (x : G) : ℝ :=
  normalizedDensity (indicatorFun A) x

theorem normalizedIndicator_def (A : Finset G) :
    normalizedIndicator A = normalizedDensity (indicatorFun A) := by rfl

@[simp, grind =]
theorem normalizedIndicator_apply (A : Finset G) (x : G) :
    normalizedIndicator A x = indicatorFun A x / ((#A : ℝ) / Fintype.card G) := by
  rw [normalizedIndicator, normalizedDensity_apply, expect_indicatorFun]

theorem normalizedIndicator_nonneg (A : Finset G) (x : G) :
    0 ≤ normalizedIndicator A x :=
  normalizedDensity_nonneg (indicatorFun_nonneg A) x

theorem normalizedIndicator_eq_of_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    normalizedIndicator A x = (Fintype.card G : ℝ) / (#A : ℝ) := by
  rw [normalizedIndicator_apply, indicatorFun_eq_one_of_mem hx, one_div, inv_div]

theorem normalizedIndicator_eq_zero_of_notMem {A : Finset G} {x : G} (hx : x ∉ A) :
    normalizedIndicator A x = 0 := by
  rw [normalizedIndicator_apply, indicatorFun_eq_zero_of_notMem hx, zero_div]

theorem normalizedIndicator_le_div {A : Finset G} (x : G) :
    normalizedIndicator A x ≤ (Fintype.card G : ℝ) / (#A : ℝ) := by
  by_cases hx : x ∈ A
  · rw [normalizedIndicator_eq_of_mem hx]
  · rw [normalizedIndicator_eq_zero_of_notMem hx]
    positivity

theorem expect_normalizedIndicator_eq_one {A : Finset G} (hA : A.Nonempty) :
    𝔼 x : G, normalizedIndicator A x = 1 := by
  refine expect_normalizedDensity_eq_one ?_
  rw [expect_indicatorFun]
  have hne : Nonempty G := ⟨hA.choose⟩
  have hcard : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  exact (div_pos hcard hG).ne'

/-- A nonnegative function `ν : G → ℝ` with uniform expectation `𝔼[ν] = 1`. -/
def IsProbDist (ν : G → ℝ) : Prop :=
  (∀ x : G, 0 ≤ ν x) ∧ 𝔼 x : G, ν x = 1

theorem isProbDist_def (ν : G → ℝ) :
    IsProbDist ν ↔ (∀ x : G, 0 ≤ ν x) ∧ 𝔼 x : G, ν x = 1 := by exact Iff.rfl

theorem isProbDist_normalizedDensity {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hf_pos : 𝔼 y, f y ≠ 0) :
    IsProbDist (normalizedDensity f) :=
  ⟨normalizedDensity_nonneg hf, expect_normalizedDensity_eq_one hf_pos⟩

theorem isProbDist_normalizedIndicator {A : Finset G} (hA : A.Nonempty) :
    IsProbDist (normalizedIndicator A) :=
  ⟨normalizedIndicator_nonneg A, expect_normalizedIndicator_eq_one hA⟩

theorem isProbDist_const_one [Nonempty G] : IsProbDist (fun _ : G ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_le_one, Fintype.expect_one⟩

/-- Expectation inner product `⟨f, g⟩ = 𝔼_{x ∈ G} f(x) g(x)`. -/
noncomputable def expectInner (f g : G → ℝ) : ℝ :=
  𝔼 x : G, f x * g x

theorem expectInner_def (f g : G → ℝ) : expectInner f g = 𝔼 x : G, f x * g x := by rfl

/-- Weighted inner product `⟨f, g⟩_ν = 𝔼_{x ∈ G} ν(x) f(x) g(x)`. -/
noncomputable def expectInnerWeighted (ν f g : G → ℝ) : ℝ :=
  𝔼 x : G, ν x * f x * g x

theorem expectInnerWeighted_def (ν f g : G → ℝ) :
    expectInnerWeighted ν f g = 𝔼 x : G, ν x * f x * g x := by rfl

@[simp]
theorem expectInnerWeighted_one (f g : G → ℝ) :
    expectInnerWeighted (fun _ ↦ 1) f g = expectInner f g := by
  simp [expectInnerWeighted_def, expectInner_def]

/-- Discrete expectation `L^p` norm `‖f‖_p = (𝔼_{x ∈ G} |f(x)|^p)^{1/p}`. -/
noncomputable def expectLpNorm (p : ℕ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, |f x| ^ p) ^ ((p : ℝ)⁻¹)

theorem expectLpNorm_def (p : ℕ) (f : G → ℝ) :
    expectLpNorm p f = (𝔼 x : G, |f x| ^ p) ^ ((p : ℝ)⁻¹) := by rfl

/-- Weighted discrete `L^p(ν)` norm `‖f‖_{p(ν)} = (𝔼_{x ∈ G} ν(x) |f(x)|^p)^{1/p}`. -/
noncomputable def expectLpNormWeighted (ν : G → ℝ) (p : ℕ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, ν x * |f x| ^ p) ^ ((p : ℝ)⁻¹)

theorem expectLpNormWeighted_def (ν : G → ℝ) (p : ℕ) (f : G → ℝ) :
    expectLpNormWeighted ν p f = (𝔼 x : G, ν x * |f x| ^ p) ^ ((p : ℝ)⁻¹) := by rfl

@[simp]
theorem expectLpNormWeighted_one (p : ℕ) (f : G → ℝ) :
    expectLpNormWeighted (fun _ ↦ 1) p f = expectLpNorm p f := by
  simp [expectLpNormWeighted_def, expectLpNorm_def]

@[simp]
theorem expectLpNorm_one (f : G → ℝ) :
    expectLpNorm 1 f = 𝔼 x : G, |f x| := by
  simp [expectLpNorm_def]

/-- Real-exponent discrete expectation `L^p` norm
`‖f‖_p = (𝔼_{x ∈ G} |f(x)|^p)^{1/p}`. -/
noncomputable def expectLpNormReal (p : ℝ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, |f x| ^ p) ^ p⁻¹

theorem expectLpNormReal_def (p : ℝ) (f : G → ℝ) :
    expectLpNormReal p f = (𝔼 x : G, |f x| ^ p) ^ p⁻¹ := by rfl

theorem expectLpNormReal_nonneg (p : ℝ) (f : G → ℝ) : 0 ≤ expectLpNormReal p f := by
  rw [expectLpNormReal_def]
  exact Real.rpow_nonneg
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) _

/-- Real-exponent weighted discrete `L^p(ν)` norm
`‖f‖_{p(ν)} = (𝔼_{x ∈ G} ν(x) |f(x)|^p)^{1/p}`. -/
noncomputable def expectLpNormWeightedReal (ν : G → ℝ) (p : ℝ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, ν x * |f x| ^ p) ^ p⁻¹

theorem expectLpNormWeightedReal_def (ν : G → ℝ) (p : ℝ) (f : G → ℝ) :
    expectLpNormWeightedReal ν p f = (𝔼 x : G, ν x * |f x| ^ p) ^ p⁻¹ := by rfl

theorem expectLpNormWeightedReal_nonneg {ν : G → ℝ} (hν : ∀ x, 0 ≤ ν x) (p : ℝ)
    (f : G → ℝ) : 0 ≤ expectLpNormWeightedReal ν p f := by
  rw [expectLpNormWeightedReal_def]
  exact Real.rpow_nonneg
    (Finset.expect_nonneg fun x _ ↦ mul_nonneg (hν x) (Real.rpow_nonneg (abs_nonneg _) _)) _

@[simp]
theorem expectLpNormWeightedReal_one (p : ℝ) (f : G → ℝ) :
    expectLpNormWeightedReal (fun _ ↦ 1) p f = expectLpNormReal p f := by
  simp [expectLpNormWeightedReal_def, expectLpNormReal_def]

theorem expectLpNorm_eq_expectLpNormReal (p : ℕ) (f : G → ℝ) :
    expectLpNorm p f = expectLpNormReal (p : ℝ) f := by
  simp [expectLpNorm_def, expectLpNormReal_def, Real.rpow_natCast]

theorem expectLpNormWeighted_eq_expectLpNormWeightedReal (ν : G → ℝ) (p : ℕ) (f : G → ℝ) :
    expectLpNormWeighted ν p f = expectLpNormWeightedReal ν (p : ℝ) f := by
  simp [expectLpNormWeighted_def, expectLpNormWeightedReal_def, Real.rpow_natCast]

/-- Discrete `L^∞` norm `‖f‖_∞ = max_{x ∈ G} |f(x)|`. -/
noncomputable def expectLinfNorm [Nonempty G] (f : G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ |f x|

theorem expectLinfNorm_def [Nonempty G] (f : G → ℝ) :
    expectLinfNorm f = Finset.univ.sup' Finset.univ_nonempty fun x ↦ |f x| := by rfl

theorem abs_apply_le_expectLinfNorm [Nonempty G] (f : G → ℝ) (x : G) :
    |f x| ≤ expectLinfNorm f :=
  Finset.le_sup' (fun y : G ↦ |f y|) (Finset.mem_univ x)

theorem expectLinfNorm_nonneg [Nonempty G] (f : G → ℝ) : 0 ≤ expectLinfNorm f :=
  let x := Classical.arbitrary G
  (abs_nonneg (f x)).trans (abs_apply_le_expectLinfNorm f x)

end FiniteOperators

section Translate

variable {G : Type*} [Sub G]

/-- Translate `f^g(x) = f(x - g)`. -/
@[expose] def translateFun (f : G → ℝ) (g x : G) : ℝ := f (x - g)

theorem translateFun_def (f : G → ℝ) (g : G) :
    translateFun f g = fun x ↦ f (x - g) := by rfl

@[simp, grind =]
theorem translateFun_apply (f : G → ℝ) (g x : G) :
    translateFun f g x = f (x - g) := by rfl

end Translate

section ConvOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Expectation-normalized convolution `(f ∗ g)(x) = 𝔼_{y ∈ G} f(y) g(x - y)`. -/
noncomputable def expectConv (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f y * g (x - y)

theorem expectConv_def (f g : G → ℝ) :
    expectConv f g = fun x ↦ 𝔼 y : G, f y * g (x - y) := by rfl

@[simp, grind =]
theorem expectConv_apply (f g : G → ℝ) (x : G) :
    expectConv f g x = 𝔼 y : G, f y * g (x - y) := by rfl

/-- Expectation-normalized difference convolution `(f ∘ g)(x) = 𝔼_{y ∈ G} f(y) g(x + y)`. -/
noncomputable def diffConv (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f y * g (x + y)

theorem diffConv_def (f g : G → ℝ) :
    diffConv f g = fun x ↦ 𝔼 y : G, f y * g (x + y) := by rfl

@[simp, grind =]
theorem diffConv_apply (f g : G → ℝ) (x : G) :
    diffConv f g x = 𝔼 y : G, f y * g (x + y) := by rfl

/-- `p`-fold iterated convolution `f^{(p)}` with `f^{(1)} = f` and `f^{(p+1)} = f ∗ f^{(p)}`. -/
noncomputable def iterExpectConv : ℕ → (G → ℝ) → (G → ℝ)
  | 0, _ => fun _ ↦ 0
  | 1, f => f
  | n + 2, f => expectConv f (iterExpectConv (n + 1) f)

@[simp]
theorem iterExpectConv_one (f : G → ℝ) : iterExpectConv 1 f = f := by rfl

@[simp]
theorem iterExpectConv_add_one {n : ℕ} (hn : 1 ≤ n) (f : G → ℝ) :
    iterExpectConv (n + 1) f = expectConv f (iterExpectConv n f) := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- Spectral nonnegativity of `f : G → ℝ`: all Fourier coefficients `f̂(γ)` are nonnegative
real numbers. -/
def IsSpectrallyNonneg (f : G → ℝ) : Prop :=
  ∀ γ : AddChar G ℂ, ∃ r : ℝ, 0 ≤ r ∧ fourierTransform (fun x ↦ (f x : ℂ)) γ = (r : ℂ)

theorem isSpectrallyNonneg_def (f : G → ℝ) :
    IsSpectrallyNonneg f ↔
      ∀ γ : AddChar G ℂ, ∃ r : ℝ, 0 ≤ r ∧ fourierTransform (fun x ↦ (f x : ℂ)) γ = (r : ℂ) := by
  exact Iff.rfl

end ConvOperators

/-! ### Algebraic, Fourier, and $L^p(\nu)$ Properties -/

section FiniteProperties

variable {G : Type*} [Fintype G]

private lemma expect_nonneg_real {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ 𝔼 x : G, f x := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ hf x) (Nat.cast_nonneg _)

theorem expectInner_comm (f g : G → ℝ) : expectInner f g = expectInner g f := by
  simp only [expectInner_def]
  exact Finset.expect_congr rfl fun x _ ↦ mul_comm (f x) (g x)

theorem expectInner_add_left (f₁ f₂ g : G → ℝ) :
    expectInner (f₁ + f₂) g = expectInner f₁ g + expectInner f₂ g := by
  simp only [expectInner_def, Pi.add_apply, add_mul]
  exact Finset.expect_add_distrib Finset.univ _ _

theorem expectInner_sub_left (f₁ f₂ g : G → ℝ) :
    expectInner (f₁ - f₂) g = expectInner f₁ g - expectInner f₂ g := by
  simp only [expectInner_def, Pi.sub_apply, sub_mul]
  exact Finset.expect_sub_distrib Finset.univ _ _

theorem expectInner_smul_left (c : ℝ) (f g : G → ℝ) :
    expectInner (fun x ↦ c * f x) g = c * expectInner f g := by
  simp only [expectInner_def, mul_assoc]
  exact (Finset.mul_expect Finset.univ (fun x ↦ f x * g x) c).symm

theorem expectInner_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ expectInner f g :=
  expect_nonneg_real fun x ↦ mul_nonneg (hf x) (hg x)

theorem expectInner_mono_left {f₁ f₂ g : G → ℝ} (h : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) :
    expectInner f₁ g ≤ expectInner f₂ g :=
  Finset.expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_right (h x) (hg x)

/-- $L^\infty$–$L^1$ duality bound `|⟨f, g⟩| ≤ ‖f‖_∞ · ‖g‖_1`. -/
theorem abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one [Nonempty G] (f g : G → ℝ) :
    |expectInner f g| ≤ expectLinfNorm f * expectLpNorm 1 g := by
  rw [expectInner_def, expectLpNorm_one]
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  calc
    |𝔼 x : G, f x * g x|
      ≤ 𝔼 x : G, |f x * g x| := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
            abs_of_pos hcard_pos]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard_pos.le
    _ = 𝔼 x : G, |f x| * |g x| :=
          Finset.expect_congr rfl fun x _ ↦ abs_mul (f x) (g x)
    _ ≤ 𝔼 x : G, expectLinfNorm f * |g x| :=
          Finset.expect_le_expect fun x _ ↦
            mul_le_mul_of_nonneg_right (abs_apply_le_expectLinfNorm f x) (abs_nonneg (g x))
    _ = expectLinfNorm f * 𝔼 x : G, |g x| :=
          (Finset.mul_expect Finset.univ (fun x ↦ |g x|) (expectLinfNorm f)).symm

/-- Monotonicity of real-exponent weighted `L^p(ν)` norms: if `ν` is a probability
distribution and `0 < p ≤ q`, then `‖f‖_{p(ν)} ≤ ‖f‖_{q(ν)}`. -/
theorem expectLpNormWeightedReal_mono {ν : G → ℝ} (hν : IsProbDist ν)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : G → ℝ) :
    expectLpNormWeightedReal ν p f ≤ expectLpNormWeightedReal ν q f := by
  rw [expectLpNormWeightedReal_def, expectLpNormWeightedReal_def]
  have hq_pos : 0 < q := hp.trans_le hpq
  set r : ℝ := q / p
  have hr : 1 ≤ r := (one_le_div hp).mpr hpq
  let w : G → ℝ := fun x ↦ ν x / (Fintype.card G : ℝ)
  have hw_nn : ∀ x ∈ Finset.univ, 0 ≤ w x := fun x _ ↦
    div_nonneg (hν.1 x) (Nat.cast_nonneg _)
  have hw_sum : ∑ x ∈ Finset.univ, w x = 1 := by
    rw [← Finset.sum_div, ← Fintype.expect_eq_sum_div_card]
    exact hν.2
  have hz_nn : ∀ x ∈ Finset.univ, 0 ≤ |f x| ^ p := fun x _ ↦
    Real.rpow_nonneg (abs_nonneg _) p
  have hjensen := Real.arith_mean_le_rpow_mean Finset.univ w (fun x ↦ |f x| ^ p)
    hw_nn hw_sum hz_nn hr
  have hlhs_eq : ∑ x ∈ Finset.univ, w x * |f x| ^ p = 𝔼 x : G, ν x * |f x| ^ p := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [w]
    ring
  have hrhs_eq : ∑ x ∈ Finset.univ, w x * (|f x| ^ p) ^ r = 𝔼 x : G, ν x * |f x| ^ q := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpow : (|f x| ^ p) ^ r = |f x| ^ q := by
      rw [← Real.rpow_mul (abs_nonneg _), show p * r = q by dsimp [r]; field_simp]
    rw [hpow]
    dsimp [w]
    ring
  rw [hlhs_eq, hrhs_eq] at hjensen
  have h1 : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p :=
    expect_nonneg_real fun x ↦ mul_nonneg (hν.1 x) (Real.rpow_nonneg (abs_nonneg _) _)
  have h2_base : 0 ≤ 𝔼 x : G, ν x * |f x| ^ q :=
    expect_nonneg_real fun x ↦ mul_nonneg (hν.1 x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hrpow := Real.rpow_le_rpow h1 hjensen (inv_pos.mpr hp).le
  rwa [← Real.rpow_mul h2_base,
    show (1 / r) * p⁻¹ = q⁻¹ by dsimp [r]; field_simp] at hrpow

/-- Monotonicity of weighted `L^p(ν)` norms: if `ν` is a probability distribution and
`1 ≤ p ≤ q`, then `‖f‖_{p(ν)} ≤ ‖f‖_{q(ν)}`. -/
theorem expectLpNormWeighted_mono {ν : G → ℝ} (hν : IsProbDist ν)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (f : G → ℝ) :
    expectLpNormWeighted ν p f ≤ expectLpNormWeighted ν q f := by
  rw [expectLpNormWeighted_eq_expectLpNormWeightedReal,
    expectLpNormWeighted_eq_expectLpNormWeightedReal]
  exact expectLpNormWeightedReal_mono hν (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpq) f

/-- Weighted Hölder bound for bounded weights `0 ≤ g ≤ 1`: for any `p ≥ 1`,
`|⟨f, g⟩_ν| ≤ ‖f‖_{p(ν)} · (𝔼_ν[g])^{1 - 1/p}`. -/
theorem abs_expectInnerWeighted_le_expectLpNormWeighted {ν f g : G → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) :
    |expectInnerWeighted ν f g| ≤
      expectLpNormWeighted ν p f * (𝔼 x : G, ν x * g x) ^ (1 - (p : ℝ)⁻¹) := by
  rcases isEmpty_or_nonempty G with hG | hG
  · simp only [expectInnerWeighted_def, expectLpNormWeighted_def, univ_eq_empty, expect_empty]
    rw [abs_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [Nat.cast_one, inv_one, sub_self, Real.rpow_zero, mul_one,
      expectLpNormWeighted_def, pow_one, Real.rpow_one]
    rw [expectInnerWeighted_def, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      abs_div, abs_of_pos hcard_pos]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    calc
      |∑ x : G, ν x * f x * g x| ≤ ∑ x : G, |ν x * f x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : G, ν x * |f x| * g x := Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hν x), abs_of_nonneg (hg0 x)]
      _ ≤ ∑ x : G, ν x * |f x| * 1 := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hg1 x) (mul_nonneg (hν x) (abs_nonneg _))
      _ = ∑ x : G, ν x * |f x| := Finset.sum_congr rfl fun _ _ ↦ mul_one _
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp1
  set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq_gt1 : 1 ≤ q := by
    dsimp [q]
    rw [one_le_div (by linarith)]
    linarith
  have hconj : Real.HolderConjugate (p : ℝ) q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp [q]
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
    (fun x ↦ (ν x / Fintype.card G) ^ ((p : ℝ)⁻¹) * |f x|)
    (fun x ↦ (ν x / Fintype.card G) ^ (q⁻¹) * g x) hconj
  have hinv_add : (p : ℝ)⁻¹ + q⁻¹ = 1 := hconj.inv_add_inv_eq_one
  have hlhs_eq : ∑ x : G, ((ν x / Fintype.card G) ^ ((p : ℝ)⁻¹) * |f x|) *
      ((ν x / Fintype.card G) ^ (q⁻¹) * g x) =
      𝔼 x : G, ν x * |f x| * g x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnn : 0 ≤ ν x / Fintype.card G := div_nonneg (hν x) (Nat.cast_nonneg _)
    calc
      ((ν x / Fintype.card G) ^ ((p : ℝ)⁻¹) * |f x|) *
          ((ν x / Fintype.card G) ^ (q⁻¹) * g x)
        = ((ν x / Fintype.card G) ^ ((p : ℝ)⁻¹) * (ν x / Fintype.card G) ^ (q⁻¹)) *
            (|f x| * g x) := by ring
      _ = (ν x / Fintype.card G) ^ ((p : ℝ)⁻¹ + q⁻¹) * (|f x| * g x) := by
            rw [← Real.rpow_add' hnn (by linarith)]
      _ = ν x * |f x| * g x / Fintype.card G := by
            rw [hinv_add, Real.rpow_one]
            ring
  have hrhs1 : (∑ x : G, abs ((ν x / Fintype.card G) ^ ((p : ℝ)⁻¹) * |f x|) ^ (p : ℝ)) ^
      (1 / (p : ℝ)) = expectLpNormWeighted ν p f := by
    rw [expectLpNormWeighted_def, Fintype.expect_eq_sum_div_card, Finset.sum_div, one_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnn : 0 ≤ ν x / Fintype.card G := div_nonneg (hν x) (Nat.cast_nonneg _)
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn _) (abs_nonneg _)), Real.mul_rpow
      (Real.rpow_nonneg hnn _) (abs_nonneg _), ← Real.rpow_mul hnn,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.rpow_natCast]
    ring
  have hrhs2 : (∑ x : G, abs ((ν x / Fintype.card G) ^ (q⁻¹) * g x) ^ q) ^ (1 / q) ≤
      (𝔼 x : G, ν x * g x) ^ (1 - (p : ℝ)⁻¹) := by
    have hq_pos : 0 < q := hconj.symm.pos
    have hsum_le :
        ∑ x : G, abs ((ν x / Fintype.card G) ^ (q⁻¹) * g x) ^ q ≤ 𝔼 x : G, ν x * g x := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hnn : 0 ≤ ν x / Fintype.card G := div_nonneg (hν x) (Nat.cast_nonneg _)
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn _) (hg0 x)), Real.mul_rpow
        (Real.rpow_nonneg hnn _) (hg0 x), ← Real.rpow_mul hnn,
        inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      have hgq : g x ^ q ≤ g x := Real.rpow_le_self_of_le_one (hg0 x) (hg1 x) hq_gt1
      simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hgq hnn
    have hsum_nn : 0 ≤ ∑ x : G, abs ((ν x / Fintype.card G) ^ (q⁻¹) * g x) ^ q :=
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hq_eq : 1 / q = 1 - (p : ℝ)⁻¹ := by
      rw [one_div]
      linarith
    rw [hq_eq]
    exact Real.rpow_le_rpow hsum_nn hsum_le (by rw [← hq_eq]; positivity)
  have habs_inner : |expectInnerWeighted ν f g| ≤ 𝔼 x : G, ν x * |f x| * g x := by
    rw [expectInnerWeighted_def, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      abs_div, abs_of_pos hcard_pos]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    calc
      |∑ x : G, ν x * f x * g x| ≤ ∑ x : G, |ν x * f x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : G, ν x * |f x| * g x := Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hν x), abs_of_nonneg (hg0 x)]
  rw [hlhs_eq, hrhs1] at hholder
  exact habs_inner.trans (hholder.trans (mul_le_mul_of_nonneg_left hrhs2
    (Real.rpow_nonneg (expect_nonneg_real fun x ↦
      mul_nonneg (hν x) (pow_nonneg (abs_nonneg _) _)) _)))

end FiniteProperties

section ConvProperties

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expectConv_comm (f g : G → ℝ) : expectConv f g = expectConv g f := by
  ext x
  simp only [expectConv_apply]
  refine Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact mul_comm (f y) (g (x - y))

theorem expectConv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ expectConv f g x :=
  expect_nonneg_real fun y ↦ mul_nonneg (hf y) (hg (x - y))

theorem diffConv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ diffConv f g x :=
  expect_nonneg_real fun y ↦ mul_nonneg (hf y) (hg (x + y))

theorem expect_expectConv (f g : G → ℝ) :
    𝔼 x : G, expectConv f g x = (𝔼 y : G, f y) * (𝔼 z : G, g z) := by
  simp only [expectConv_apply]
  rw [Finset.expect_comm]
  calc
    𝔼 y : G, 𝔼 x : G, f y * g (x - y)
      = 𝔼 y : G, f y * 𝔼 x : G, g (x - y) :=
          Finset.expect_congr rfl fun y _ ↦
            (Finset.mul_expect Finset.univ (fun x ↦ g (x - y)) (f y)).symm
    _ = 𝔼 y : G, f y * 𝔼 z : G, g z := by
          refine Finset.expect_congr rfl fun y _ ↦ congrArg (f y * ·) ?_
          exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
    _ = (𝔼 y : G, f y) * (𝔼 z : G, g z) :=
          (Finset.expect_mul Finset.univ f (𝔼 z : G, g z)).symm

theorem expect_diffConv (f g : G → ℝ) :
    𝔼 x : G, diffConv f g x = (𝔼 y : G, f y) * (𝔼 z : G, g z) := by
  simp only [diffConv_apply]
  rw [Finset.expect_comm]
  calc
    𝔼 y : G, 𝔼 x : G, f y * g (x + y)
      = 𝔼 y : G, f y * 𝔼 x : G, g (x + y) :=
          Finset.expect_congr rfl fun y _ ↦
            (Finset.mul_expect Finset.univ (fun x ↦ g (x + y)) (f y)).symm
    _ = 𝔼 y : G, f y * 𝔼 z : G, g z := by
          refine Finset.expect_congr rfl fun y _ ↦ congrArg (f y * ·) ?_
          exact Fintype.expect_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl
    _ = (𝔼 y : G, f y) * (𝔼 z : G, g z) :=
          (Finset.expect_mul Finset.univ f (𝔼 z : G, g z)).symm

theorem isProbDist_expectConv {μ ν : G → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (expectConv μ ν) :=
  ⟨expectConv_nonneg hμ.1 hν.1, by rw [expect_expectConv, hμ.2, hν.2, mul_one]⟩

theorem isProbDist_diffConv {μ ν : G → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsProbDist (diffConv μ ν) :=
  ⟨diffConv_nonneg hμ.1 hν.1, by rw [expect_diffConv, hμ.2, hν.2, mul_one]⟩

theorem isProbDist_neg {ν : G → ℝ} (hν : IsProbDist ν) : IsProbDist (fun x ↦ ν (-x)) :=
  ⟨fun x ↦ hν.1 (-x), by
    calc
      𝔼 x : G, ν (-x) = 𝔼 x : G, ν x := Fintype.expect_equiv (Equiv.neg G) _ _ fun _ ↦ rfl
      _ = 1 := hν.2⟩

/-- Adjoint identity `⟨f, g ∗ h⟩ = ⟨h ∘ f, g⟩`. -/
theorem expectInner_expectConv_right (f g h : G → ℝ) :
    expectInner f (expectConv g h) = expectInner (diffConv h f) g := by
  simp only [expectInner_def, expectConv_apply, diffConv_apply]
  simp_rw [Finset.mul_expect Finset.univ]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  calc
    𝔼 x : G, f x * (g y * h (x - y))
      = 𝔼 z : G, f (z + y) * (g y * h z) := by
          refine (Fintype.expect_equiv (Equiv.addRight y) _ _ fun z ↦ ?_).symm
          simp [add_sub_cancel_right]
    _ = 𝔼 z : G, h z * f (y + z) * g y := by
          refine Finset.expect_congr rfl fun z _ ↦ ?_
          rw [add_comm z y]
          ring
    _ = (𝔼 z : G, h z * f (y + z)) * g y :=
          (Finset.expect_mul Finset.univ (fun z ↦ h z * f (y + z)) (g y)).symm

/-- Adjoint identity `⟨f ∗ g, h⟩ = ⟨f, g ∘ h⟩`. -/
theorem expectInner_expectConv_left (f g h : G → ℝ) :
    expectInner (expectConv f g) h = expectInner f (diffConv g h) := by
  rw [expectInner_comm (expectConv f g) h, expectInner_expectConv_right,
    expectInner_comm _ f]

/-- Complex lift of `expectConv` matches `AddChar.compactConv`. -/
theorem ofReal_expectConv (f g : G → ℝ) (x : G) :
    (expectConv f g x : ℂ) =
      compactConv (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) x := by
  rw [expectConv_comm, expectConv_apply, compactConv_apply, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Fourier transform of `expectConv`: `(f ∗ g)̂(γ) = f̂(γ) · ĝ(γ)`. -/
theorem fourierTransform_expectConv (f g : G → ℝ) (γ : AddChar G ℂ) :
    fourierTransform (fun x ↦ (expectConv f g x : ℂ)) γ =
      fourierTransform (fun x ↦ (f x : ℂ)) γ *
        fourierTransform (fun x ↦ (g x : ℂ)) γ := by
  have heq : (fun x ↦ (expectConv f g x : ℂ)) =
      compactConv (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) :=
    funext (ofReal_expectConv f g)
  rw [heq, fourierTransform_compactConv, Pi.mul_apply]

/-- Fourier transform of `diffConv`: `(f ∘ g)̂(γ) = star(f̂(γ)) · ĝ(γ)`. -/
theorem fourierTransform_diffConv (f g : G → ℝ) (γ : AddChar G ℂ) :
    fourierTransform (fun x ↦ (diffConv f g x : ℂ)) γ =
      star (fourierTransform (fun x ↦ (f x : ℂ)) γ) *
        fourierTransform (fun x ↦ (g x : ℂ)) γ := by
  rw [fourierTransform_apply, fourierTransform_apply, fourierTransform_apply]
  simp_rw [diffConv_apply, Fintype.expect_eq_sum_div_card]
  push_cast
  have h1 : (∑ x : G, (∑ y : G, (f y : ℂ) * (g (x + y) : ℂ)) / (Fintype.card G : ℂ) * γ (-x)) /
      (Fintype.card G : ℂ) =
      ((∑ y : G, (f y : ℂ) * γ y) / (Fintype.card G : ℂ)) *
        ((∑ z : G, (g z : ℂ) * γ (-z)) / (Fintype.card G : ℂ)) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    have hcomm : ∑ x : G, ∑ y : G, (f y : ℂ) * (g (x + y) : ℂ) * (Fintype.card G : ℂ)⁻¹ *
        γ (-x) * (Fintype.card G : ℂ)⁻¹ =
        ∑ y : G, ∑ x : G, (f y : ℂ) * (g (x + y) : ℂ) * (Fintype.card G : ℂ)⁻¹ *
          γ (-x) * (Fintype.card G : ℂ)⁻¹ :=
      Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
    simp only [Equiv.coe_addRight]
    have hγ : γ (-x + -y) = γ (-x) * γ (-y) := γ.map_add_eq_mul _ _
    have hmul : γ y * γ (-y) = 1 := by
      rw [← γ.map_add_eq_mul, add_neg_cancel, map_zero_eq_one]
    calc
      (f y : ℂ) * (g (x + y) : ℂ) * (Fintype.card G : ℂ)⁻¹ * γ (-x) * (Fintype.card G : ℂ)⁻¹
        = (f y : ℂ) * (g (x + y) : ℂ) * (Fintype.card G : ℂ)⁻¹ * (γ (-x) * (γ y * γ (-y))) *
            (Fintype.card G : ℂ)⁻¹ := by rw [hmul, mul_one]
      _ = (f y : ℂ) * γ y * (Fintype.card G : ℂ)⁻¹ *
            ((g (x + y) : ℂ) * (γ (-x) * γ (-y)) * (Fintype.card G : ℂ)⁻¹) := by ring
      _ = (f y : ℂ) * γ y * (Fintype.card G : ℂ)⁻¹ *
            ((g (x + y) : ℂ) * γ (-(x + y)) * (Fintype.card G : ℂ)⁻¹) := by
          rw [← hγ, show -x + -y = -(x + y) by abel]
  have hstar : star ((∑ y : G, (f y : ℂ) * γ (-y)) / (Fintype.card G : ℂ)) =
      (∑ y : G, (f y : ℂ) * γ y) / (Fintype.card G : ℂ) := by
    rw [Complex.star_def, map_div₀, map_sum, map_natCast]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← γ.map_neg_eq_conj, neg_neg]
  simpa only [hstar] using h1

/-- Self-difference convolution `f ∘ f` is spectrally nonnegative. -/
theorem isSpectrallyNonneg_diffConv_self (f : G → ℝ) :
    IsSpectrallyNonneg (diffConv f f) := by
  intro γ
  refine ⟨‖fourierTransform (fun x ↦ (f x : ℂ)) γ‖ ^ 2, sq_nonneg _, ?_⟩
  rw [fourierTransform_diffConv, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Sums of spectrally nonnegative functions are spectrally nonnegative. -/
theorem isSpectrallyNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ)
    (hf : ∀ i ∈ s, IsSpectrallyNonneg (f i)) :
    IsSpectrallyNonneg (fun x ↦ ∑ i ∈ s, f i x) := by
  intro γ
  choose r hr_nn hr_eq using fun (i : s) ↦ hf i.val i.property γ
  refine ⟨∑ i : s, r i, Finset.sum_nonneg fun i _ ↦ hr_nn i, ?_⟩
  have hfn : (fun x ↦ ((∑ i ∈ s, f i x : ℝ) : ℂ)) =
      ∑ i ∈ s, fun x ↦ (f i x : ℂ) := by
    ext x
    simp
  rw [hfn, fourierTransform_sum, Finset.sum_apply, ← s.sum_coe_sort]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ hr_eq i

/-- Products (`expectConv`) of spectrally nonnegative functions are spectrally nonnegative. -/
theorem isSpectrallyNonneg_expectConv {f g : G → ℝ}
    (hf : IsSpectrallyNonneg f) (hg : IsSpectrallyNonneg g) :
    IsSpectrallyNonneg (expectConv f g) := by
  intro γ
  obtain ⟨r₁, hr₁, h₁⟩ := hf γ
  obtain ⟨r₂, hr₂, h₂⟩ := hg γ
  refine ⟨r₁ * r₂, mul_nonneg hr₁ hr₂, ?_⟩
  rw [fourierTransform_expectConv, h₁, h₂, Complex.ofReal_mul]

end ConvProperties

/-! ### Regular Bohr Set Convolution Lemmas (Bloom–Sisask) -/

namespace BohrSpec

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Dilation domination lemma** (Bloom–Sisask 2020, Lemma 4.6): if `B` is regular of rank `r`,
`0 ≤ ρ ≤ 1 / (200 * r)`, and `ν` is a probability distribution supported on `(B.dilate ρ).toFinset`,
then `μ_B ≤ 2 * (μ_{B_{1+ρ}} ∗ ν)` pointwise on `G`. -/
theorem le_two_mul_expectConv_dilate {B : BohrSpec G} (hB : B.IsRegular)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (200 * (B.rank : ℝ)))
    {ν : G → ℝ} (hν : IsProbDist ν) (hsupp : ∀ y, ν y ≠ 0 → y ∈ (B.dilate ρ).toFinset)
    (x : G) :
    normalizedIndicator B.toFinset x ≤
      2 * expectConv (normalizedIndicator (B.dilate (1 + ρ)).toFinset) ν x := by
  classical
  by_cases hx : x ∈ B.toFinset
  · have hmem : ∀ y, ν y ≠ 0 → x - y ∈ (B.dilate (1 + ρ)).toFinset := by
      intro y hy
      have hy_mem : y ∈ (B.dilate ρ).toFinset := hsupp y hy
      have hneg_y : -y ∈ (B.dilate ρ).toFinset := by
        simpa using (neg_mem_toFinset_iff).mpr hy_mem
      have hx1 : x ∈ (B.dilate 1).toFinset := by simpa [dilate_one] using hx
      have hadd := B.add_dilate_toFinset_subset zero_le_one hρ0 (Finset.add_mem_add hx1 hneg_y)
      simpa only [sub_eq_add_neg] using hadd
    have hconv_eq : expectConv (normalizedIndicator (B.dilate (1 + ρ)).toFinset) ν x =
        (Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ) := by
      rw [expectConv_comm, expectConv_apply]
      have hterm : ∀ y : G,
          ν y * normalizedIndicator (B.dilate (1 + ρ)).toFinset (x - y) =
            ν y * ((Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ)) := by
        intro y
        by_cases hy : ν y = 0
        · simp [hy]
        · rw [normalizedIndicator_eq_of_mem (hmem y hy)]
      calc
        𝔼 y : G, ν y * normalizedIndicator (B.dilate (1 + ρ)).toFinset (x - y)
          = 𝔼 y : G, ν y * ((Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ)) :=
              Finset.expect_congr rfl fun y _ ↦ hterm y
        _ = (𝔼 y : G, ν y) *
              ((Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ)) :=
              (Finset.expect_mul Finset.univ ν _).symm
        _ = (Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ) := by rw [hν.2, one_mul]
    have hrank_pos : (0 : ℝ) < B.rank := Nat.cast_pos.mpr B.rank_pos
    have hρ_reg : ρ ≤ 1 / (100 * (B.rank : ℝ)) :=
      hρ.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hcard_le := hB.card_dilate_add_le hρ0 hρ_reg
    have hprod_le : 100 * ρ * (B.rank : ℝ) ≤ 1 / 2 := by
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * B.rank)).mp hρ
      linarith
    have hdouble : (#(B.dilate (1 + ρ)).toFinset : ℝ) ≤ 2 * #B.toFinset := by
      have hc : (0 : ℝ) ≤ #B.toFinset := Nat.cast_nonneg _
      nlinarith
    have hpos_B : (0 : ℝ) < #B.toFinset := Nat.cast_pos.mpr B.card_toFinset_pos
    have hpos_dil : (0 : ℝ) < #(B.dilate (1 + ρ)).toFinset :=
      Nat.cast_pos.mpr (B.dilate (1 + ρ)).card_toFinset_pos
    rw [normalizedIndicator_eq_of_mem hx, hconv_eq]
    have hmul_eq : 2 * ((Fintype.card G : ℝ) / (#(B.dilate (1 + ρ)).toFinset : ℝ)) =
        (2 * (Fintype.card G : ℝ)) / (#(B.dilate (1 + ρ)).toFinset : ℝ) := by ring
    rw [hmul_eq, div_le_div_iff₀ hpos_B hpos_dil]
    have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
    nlinarith
  · rw [normalizedIndicator_eq_zero_of_notMem hx]
    exact mul_nonneg (by norm_num)
      (expectConv_nonneg (normalizedIndicator_nonneg _) hν.1 x)

/-- **Regular Bohr convolution `L^1` approximation** (Bloom–Sisask 2020, Lemma 4.5):
if `B` is regular of rank `r`, `0 ≤ ρ`, and `ν` is a probability distribution supported on
`(B.dilate ρ).toFinset`, then `‖μ_B ∗ ν - μ_B‖₁ ≤ 200 * ρ * r`. -/
theorem expectLpNorm_one_expectConv_sub_le {B : BohrSpec G} (hB : B.IsRegular)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {ν : G → ℝ} (hν : IsProbDist ν)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ (B.dilate ρ).toFinset) :
    expectLpNorm 1 (fun x ↦ expectConv (normalizedIndicator B.toFinset) ν x -
      normalizedIndicator B.toFinset x) ≤ 200 * ρ * (B.rank : ℝ) := by
  classical
  have hrank_pos : (0 : ℝ) < B.rank := Nat.cast_pos.mpr B.rank_pos
  have hrank1 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr B.rank_pos
  by_cases hρ_big : 1 / (100 * (B.rank : ℝ)) < ρ
  · have h2 : 2 ≤ 200 * ρ * (B.rank : ℝ) := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * B.rank)).mp hρ_big
      linarith
    have hconv_nn : ∀ x, 0 ≤ expectConv (normalizedIndicator B.toFinset) ν x :=
      expectConv_nonneg (normalizedIndicator_nonneg _) hν.1
    have hsum_conv : 𝔼 x : G, expectConv (normalizedIndicator B.toFinset) ν x = 1 := by
      rw [expect_expectConv, expect_normalizedIndicator_eq_one B.toFinset_nonempty, hν.2, mul_one]
    have hsum_B : 𝔼 x : G, normalizedIndicator B.toFinset x = 1 :=
      expect_normalizedIndicator_eq_one B.toFinset_nonempty
    rw [expectLpNorm_one]
    calc
      𝔼 x : G, |expectConv (normalizedIndicator B.toFinset) ν x - normalizedIndicator B.toFinset x|
        ≤ 𝔼 x : G, (expectConv (normalizedIndicator B.toFinset) ν x +
            normalizedIndicator B.toFinset x) := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (hconv_nn x), abs_of_nonneg (normalizedIndicator_nonneg _ x)])
      _ = (𝔼 x : G, expectConv (normalizedIndicator B.toFinset) ν x) +
            (𝔼 x : G, normalizedIndicator B.toFinset x) := Finset.expect_add_distrib Finset.univ _ _
      _ = 2 := by rw [hsum_conv, hsum_B]; norm_num
      _ ≤ 200 * ρ * (B.rank : ℝ) := h2
  push Not at hρ_big
  let μB := normalizedIndicator B.toFinset
  let M : ℝ := (Fintype.card G : ℝ) / (#B.toFinset : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  have hconv_le : ∀ x : G, expectConv μB ν x ≤ M := by
    intro x
    rw [expectConv_comm, expectConv_apply]
    calc
      𝔼 y : G, ν y * μB (x - y)
        ≤ 𝔼 y : G, ν y * M := Finset.expect_le_expect fun y _ ↦
            mul_le_mul_of_nonneg_left (normalizedIndicator_le_div _) (hν.1 y)
      _ = (𝔼 y : G, ν y) * M := (Finset.expect_mul Finset.univ ν M).symm
      _ = M := by rw [hν.2, one_mul]
  have hconv_nn : ∀ x : G, 0 ≤ expectConv μB ν x :=
    expectConv_nonneg (normalizedIndicator_nonneg _) hν.1
  have hρ_le_100 : ρ ≤ 1 / 100 :=
    hρ_big.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hinner_eq : ∀ x ∈ (B.dilate (1 - ρ)).toFinset, expectConv μB ν x = μB x := by
    intro x hx
    have hxB : x ∈ B.toFinset := by
      have hle : B.dilate (1 - ρ) ≤ B := by
        rw [le_def, dilate_freq]
        refine ⟨Subset.rfl, fun ψ _ ↦ ?_⟩
        rw [dilate_width_of_nonneg B (by linarith)]
        nlinarith [B.width_nonneg ψ]
      exact subBohr_toFinset_subset hle hx
    have hsub_nn : 0 ≤ 1 - ρ := by linarith
    have hmem : ∀ y, ν y ≠ 0 → x - y ∈ B.toFinset := by
      intro y hy
      have hneg_y : -y ∈ (B.dilate ρ).toFinset := by
        simpa using (neg_mem_toFinset_iff).mpr (hsupp y hy)
      have hadd := B.add_dilate_toFinset_subset hsub_nn hρ0 (Finset.add_mem_add hx hneg_y)
      rw [sub_add_cancel, dilate_one] at hadd
      simpa only [sub_eq_add_neg] using hadd
    dsimp only [μB]
    rw [expectConv_comm, expectConv_apply, normalizedIndicator_eq_of_mem hxB]
    calc
      𝔼 y : G, ν y * normalizedIndicator B.toFinset (x - y)
        = 𝔼 y : G, ν y * M := Finset.expect_congr rfl fun y _ ↦ by
            by_cases hy : ν y = 0
            · simp [hy]
            · rw [show normalizedIndicator B.toFinset (x - y) = M from
                normalizedIndicator_eq_of_mem (hmem y hy)]
      _ = (𝔼 y : G, ν y) * M := (Finset.expect_mul Finset.univ ν M).symm
      _ = M := by rw [hν.2, one_mul]
  have houter_eq : ∀ x ∉ (B.dilate (1 + ρ)).toFinset, expectConv μB ν x = 0 ∧ μB x = 0 := by
    intro x hx
    have hx_notB : x ∉ B.toFinset := by
      intro hxB
      apply hx
      exact B.dilate_toFinset_mono (by linarith : (1 : ℝ) ≤ 1 + ρ) (by simpa [dilate_one] using hxB)
    refine ⟨?_, normalizedIndicator_eq_zero_of_notMem hx_notB⟩
    rw [expectConv_comm, expectConv_apply]
    refine Finset.expect_eq_zero fun y _ ↦ ?_
    by_cases hy : ν y = 0
    · simp [hy]
    · have hnot : x - y ∉ B.toFinset := by
        intro hxy
        apply hx
        have hxy1 : x - y ∈ (B.dilate 1).toFinset := by simpa [dilate_one] using hxy
        have hadd := B.add_dilate_toFinset_subset zero_le_one hρ0
          (Finset.add_mem_add hxy1 (hsupp y hy))
        simpa [sub_add_cancel] using hadd
      dsimp only [μB]
      rw [normalizedIndicator_eq_zero_of_notMem hnot, mul_zero]
  set S : Finset G := (B.dilate (1 + ρ)).toFinset \ (B.dilate (1 - ρ)).toFinset
  have hdiff_zero : ∀ x ∉ S, |expectConv μB ν x - μB x| = 0 := by
    intro x hx
    simp only [S, mem_sdiff, not_and, not_not] at hx
    by_cases hx_in : x ∈ (B.dilate (1 + ρ)).toFinset
    · rw [hinner_eq x (hx hx_in), sub_self, abs_zero]
    · obtain ⟨h1, h2⟩ := houter_eq x hx_in
      rw [h1, h2, sub_self, abs_zero]
  have hdiff_le : ∀ x : G, |expectConv μB ν x - μB x| ≤ M := fun x ↦ by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hconv_le x, normalizedIndicator_nonneg B.toFinset x],
      by linarith [hconv_nn x, normalizedIndicator_le_div (A := B.toFinset) x]⟩
  have hsub_dil : (B.dilate (1 - ρ)).toFinset ⊆ (B.dilate (1 + ρ)).toFinset :=
    B.dilate_toFinset_mono (by linarith)
  have hcard_S : (#S : ℝ) ≤ 200 * ρ * (B.rank : ℝ) * #B.toFinset := by
    have hnat : #S = #(B.dilate (1 + ρ)).toFinset - #(B.dilate (1 - ρ)).toFinset :=
      card_sdiff_of_subset hsub_dil
    have h1 := hB.card_dilate_add_le hρ0 hρ_big
    have h2 := hB.card_dilate_sub_ge hρ0 hρ_big
    rw [hnat, Nat.cast_sub (card_le_card hsub_dil)]
    linarith
  rw [expectLpNorm_one, Fintype.expect_eq_sum_div_card]
  have hsum_S : ∑ x : G, |expectConv μB ν x - μB x| = ∑ x ∈ S, |expectConv μB ν x - μB x| := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro x _ hx
    exact hdiff_zero x hx
  rw [hsum_S]
  have hcard_G_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_B_pos : (0 : ℝ) < #B.toFinset := Nat.cast_pos.mpr B.card_toFinset_pos
  calc
    (∑ x ∈ S, |expectConv μB ν x - μB x|) / Fintype.card G
      ≤ (∑ _x ∈ S, M) / Fintype.card G :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hdiff_le x) hcard_G_pos.le
    _ = (#S : ℝ) * M / Fintype.card G := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (200 * ρ * (B.rank : ℝ) * #B.toFinset) * M / Fintype.card G := by
          gcongr
    _ = 200 * ρ * (B.rank : ℝ) := by
          dsimp [M]
          field_simp [hcard_G_pos.ne', hcard_B_pos.ne']

/-- **Regular Bohr inner-product approximation** (Jaber–Lovett–Ostuni Corollary 2.13):
if `B` is regular of rank `r`, `0 ≤ ρ`, `ν` is a probability distribution supported on
`(B.dilate ρ).toFinset`, and `f : G → ℝ`, then
`|⟨f ∗ ν, μ_B⟩ - ⟨f, μ_B⟩| ≤ 200 * ‖f‖_∞ * ρ * r`. -/
theorem abs_expectInner_expectConv_sub_le {B : BohrSpec G} (hB : B.IsRegular)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {ν : G → ℝ} (hν : IsProbDist ν)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ (B.dilate ρ).toFinset) (f : G → ℝ) :
    |expectInner (expectConv f ν) (normalizedIndicator B.toFinset) -
      expectInner f (normalizedIndicator B.toFinset)| ≤
      200 * expectLinfNorm f * ρ * (B.rank : ℝ) := by
  let νNeg : G → ℝ := fun y ↦ ν (-y)
  have hνNeg : IsProbDist νNeg := isProbDist_neg hν
  have hsuppNeg : ∀ y, νNeg y ≠ 0 → y ∈ (B.dilate ρ).toFinset := fun y hy ↦ by
    have hmem : -y ∈ (B.dilate ρ).toFinset := hsupp (-y) hy
    exact (neg_mem_toFinset_iff).mp hmem
  have hadj : expectInner (expectConv f ν) (normalizedIndicator B.toFinset) =
      expectInner f (expectConv (normalizedIndicator B.toFinset) νNeg) := by
    rw [expectInner_expectConv_left]
    congr 1
    ext x
    rw [diffConv_apply, expectConv_comm, expectConv_apply]
    refine Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_
    simp only [Equiv.neg_apply, νNeg, sub_neg_eq_add, neg_neg]
  have hadj_sub : expectInner (expectConv f ν) (normalizedIndicator B.toFinset) -
      expectInner f (normalizedIndicator B.toFinset) =
      expectInner (fun x ↦ expectConv (normalizedIndicator B.toFinset) νNeg x -
        normalizedIndicator B.toFinset x) f := by
    rw [hadj, expectInner_comm f, expectInner_comm f (normalizedIndicator B.toFinset),
      ← expectInner_sub_left]
    rfl
  rw [hadj_sub]
  have hcs := abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one f
    (fun x ↦ expectConv (normalizedIndicator B.toFinset) νNeg x -
      normalizedIndicator B.toFinset x)
  rw [expectInner_comm] at hcs
  have hl1 := expectLpNorm_one_expectConv_sub_le hB hρ0 hνNeg hsuppNeg
  have hmul : expectLinfNorm f * expectLpNorm 1 (fun x ↦
      expectConv (normalizedIndicator B.toFinset) νNeg x - normalizedIndicator B.toFinset x) ≤
      expectLinfNorm f * (200 * ρ * (B.rank : ℝ)) :=
    mul_le_mul_of_nonneg_left hl1 (expectLinfNorm_nonneg f)
  exact hcs.trans (hmul.trans_eq (by ring))

end BohrSpec

end AddChar
