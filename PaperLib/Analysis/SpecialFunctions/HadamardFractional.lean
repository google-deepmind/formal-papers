module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hadamard Fractional Integrals and Hadamard--Caputo Derivatives

Develops left-sided and right-sided Hadamard fractional integrals and left-sided Hadamard--Caputo
fractional derivatives on Banach spaces over $\mathbb{R}$:

- left-sided Hadamard fractional integral
  $(J_{a^+}^\sigma f)(t) =
  \int_{(a, t)} \frac{(\log(t / s))^{\sigma - 1}}{\Gamma(\sigma)\,s} f(s)\,\mathrm{d}s$,
  right-sided Hadamard fractional integral
  $(J_{T^-}^\sigma f)(t) =
  \int_{(t, T)} \frac{(\log(s / t))^{\sigma - 1}}{\Gamma(\sigma)\,s} f(s)\,\mathrm{d}s$,
  and left-sided Hadamard--Caputo fractional derivative
  $({}^H D_{a^+}^\alpha f)(t) = (J_{a^+}^{1 - \alpha}(s \mapsto s f'(s)))(t)$,
  together with integrability predicates, boundary vanishing, linearity, and locality APIs;
- logarithmic-exponential change-of-variables bridges identifying $J_{a^+}^\sigma f$ and
  $J_{T^-}^\sigma f$ with the left- and right-sided Riemann–Liouville fractional integrals of
  $f \circ \exp$ anchored at $\log a$ and $\log T$, plus right-hand and left-hand endpoint limits
  for continuous functions on $[a, T]$;
- fractional integration-by-parts (duality) identities for left- and right-sided Riemann–Liouville
  integrals on $(a, T)$ and for left- and right-sided Hadamard integrals against the scale-invariant
  measure $\mathrm{d}t / t$, both under joint kernel-product integrability and for continuous
  functions on $[a, T]$;
- exact Euler Beta/Gamma evaluation and differentiation of the right-sided Hadamard integral of the
  normalized logarithmic power $s \mapsto (\log(T / a))^{-\kappa} (\log(T / s))^\kappa$, plus
  positive nontriviality witnesses on every nontrivial real Banach space.

## Main declarations

- `MeasureTheory.hadamardIntegral`, `MeasureTheory.hadamardIntegralRight`,
  `MeasureTheory.hadamardCaputoDeriv`, `MeasureTheory.HadamardIntegrable`,
  `MeasureTheory.HadamardIntegrableRight`: left- and right-sided Hadamard fractional integrals,
  left-sided Hadamard--Caputo fractional derivative, and integrability predicates.
- `MeasureTheory.hadamardIntegral_eq_riemannLiouvilleIntegral`,
  `MeasureTheory.hadamardIntegralRight_eq_riemannLiouvilleIntegralRight`,
  `MeasureTheory.tendsto_hadamardIntegral_nhdsGT`,
  `MeasureTheory.tendsto_hadamardIntegralRight_nhdsLT`: logarithmic-exponential bridges to
  Riemann–Liouville integrals and endpoint vanishing limits.
- `MeasureTheory.integral_riemannLiouvilleIntegral_mul`,
  `MeasureTheory.integral_riemannLiouvilleIntegral_mul_of_continuousOn`,
  `MeasureTheory.integral_hadamardIntegral_mul_inv`,
  `MeasureTheory.integral_hadamardIntegral_mul_inv_of_continuousOn`: Riemann–Liouville and
  Hadamard fractional integration-by-parts duality formulas.
- `MeasureTheory.hadamardIntegralRight_log_div_rpow`,
  `MeasureTheory.hasDerivAt_hadamardIntegralRight_log_div_rpow`,
  `MeasureTheory.mul_deriv_hadamardIntegralRight_log_div_rpow`: exact Euler Beta/Gamma evaluation
  and derivative formulas for normalized logarithmic powers.
- `MeasureTheory.exists_hadamardIntegral_ne_zero`,
  `MeasureTheory.exists_hadamardIntegralRight_ne_zero`: nontriviality witnesses.

## References

* Munirah Alotaibi, Mohamed Jleli, Maria Alessandra Ragusa, Bessem Samet, *On the absence of
  global weak solutions for a nonlinear time-fractional Schrödinger equation*, arXiv:2201.11229
  (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Definitions, Integrability Predicates, and Algebraic API -/

section BanachDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Hadamard fractional integral
$(J_{a^+}^\sigma f)(t) =
\int_{(a, t)} \frac{(\log(t / s))^{\sigma - 1}}{\Gamma(\sigma)\,s} f(s)\,\mathrm{d}s$
of order $\sigma \in \mathbb{R}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def hadamardIntegral (σ a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo a t, ((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s

/-- Definitional unfolding of `MeasureTheory.hadamardIntegral`. -/
lemma hadamardIntegral_def (σ a : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegral σ a f t =
      ∫ s in Ioo a t, ((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s := rfl

/-- Right-sided Hadamard fractional integral
$(J_{T^-}^\sigma f)(t) =
\int_{(t, T)} \frac{(\log(s / t))^{\sigma - 1}}{\Gamma(\sigma)\,s} f(s)\,\mathrm{d}s$
of order $\sigma \in \mathbb{R}$ anchored at $T \in \mathbb{R}$. -/
noncomputable def hadamardIntegralRight (σ T : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo t T, ((Real.log (s / t)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s

/-- Definitional unfolding of `MeasureTheory.hadamardIntegralRight`. -/
lemma hadamardIntegralRight_def (σ T : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegralRight σ T f t =
      ∫ s in Ioo t T, ((Real.log (s / t)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s := rfl

/-- Left-sided Hadamard--Caputo fractional derivative
$({}^H D_{a^+}^\alpha f)(t) = (J_{a^+}^{1 - \alpha}(s \mapsto s f'(s)))(t)$
of order $\alpha \in \mathbb{R}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def hadamardCaputoDeriv (α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  hadamardIntegral (1 - α) a (fun s ↦ s • deriv f s) t

/-- Definitional unfolding of `MeasureTheory.hadamardCaputoDeriv`. -/
lemma hadamardCaputoDeriv_def (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardCaputoDeriv α a f t = hadamardIntegral (1 - α) a (fun s ↦ s • deriv f s) t := rfl

/-- Integrability predicate for `MeasureTheory.hadamardIntegral`. -/
def HadamardIntegrable (σ a : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ ((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s) (Ioo a t)

/-- Unfolding equivalence for `MeasureTheory.HadamardIntegrable`. -/
@[simp, grind =] theorem hadamardIntegrable_iff {σ a : ℝ} {f : ℝ → E} {t : ℝ} :
    HadamardIntegrable σ a f t ↔
      IntegrableOn (fun s ↦ ((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s) (Ioo a t) :=
  Iff.rfl

/-- Integrability predicate for `MeasureTheory.hadamardIntegralRight`. -/
def HadamardIntegrableRight (σ T : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ ((Real.log (s / t)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s) (Ioo t T)

/-- Unfolding equivalence for `MeasureTheory.HadamardIntegrableRight`. -/
@[simp, grind =] theorem hadamardIntegrableRight_iff {σ T : ℝ} {f : ℝ → E} {t : ℝ} :
    HadamardIntegrableRight σ T f t ↔
      IntegrableOn (fun s ↦ ((Real.log (s / t)) ^ (σ - 1) / (Real.Gamma σ * s)) • f s) (Ioo t T) :=
  Iff.rfl

/-- Whenever $t \le a$, every function is vacuously `HadamardIntegrable` at $(\sigma, a, t)$. -/
theorem hadamardIntegrable_of_le {σ a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    HadamardIntegrable σ a f t := by
  rw [hadamardIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function is `HadamardIntegrable` at every $(\sigma, a, t)$. -/
theorem hadamardIntegrable_zero (σ a t : ℝ) :
    HadamardIntegrable σ a (0 : ℝ → E) t := by simp [HadamardIntegrable]

/-- `HadamardIntegrable` is closed under negation. -/
theorem HadamardIntegrable.neg {σ a t : ℝ} {f : ℝ → E}
    (hf : HadamardIntegrable σ a f t) : HadamardIntegrable σ a (-f) t := by
  rw [hadamardIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `HadamardIntegrable` is closed under real scalar multiplication. -/
theorem HadamardIntegrable.smul {σ a t : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : HadamardIntegrable σ a f t) : HadamardIntegrable σ a (c • f) t := by
  rw [hadamardIntegrable_iff] at hf ⊢; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `HadamardIntegrable` is closed under addition. -/
theorem HadamardIntegrable.add {σ a t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable σ a f t) (hg : HadamardIntegrable σ a g t) :
    HadamardIntegrable σ a (f + g) t := by
  rw [hadamardIntegrable_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `HadamardIntegrable` is closed under subtraction. -/
theorem HadamardIntegrable.sub {σ a t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable σ a f t) (hg : HadamardIntegrable σ a g t) :
    HadamardIntegrable σ a (f - g) t := by
  rw [hadamardIntegrable_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

/-- Whenever $T \le t$, every function is vacuously `HadamardIntegrableRight` at
$(\sigma, T, t)$. -/
theorem hadamardIntegrableRight_of_le {σ T t : ℝ} (h : T ≤ t) (f : ℝ → E) :
    HadamardIntegrableRight σ T f t := by
  rw [hadamardIntegrableRight_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function is `HadamardIntegrableRight` at every $(\sigma, T, t)$. -/
theorem hadamardIntegrableRight_zero (σ T t : ℝ) :
    HadamardIntegrableRight σ T (0 : ℝ → E) t := by simp [HadamardIntegrableRight]

/-- `HadamardIntegrableRight` is closed under negation. -/
theorem HadamardIntegrableRight.neg {σ T t : ℝ} {f : ℝ → E}
    (hf : HadamardIntegrableRight σ T f t) : HadamardIntegrableRight σ T (-f) t := by
  rw [hadamardIntegrableRight_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `HadamardIntegrableRight` is closed under real scalar multiplication. -/
theorem HadamardIntegrableRight.smul {σ T t : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : HadamardIntegrableRight σ T f t) : HadamardIntegrableRight σ T (c • f) t := by
  rw [hadamardIntegrableRight_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `HadamardIntegrableRight` is closed under addition. -/
theorem HadamardIntegrableRight.add {σ T t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight σ T f t) (hg : HadamardIntegrableRight σ T g t) :
    HadamardIntegrableRight σ T (f + g) t := by
  rw [hadamardIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `HadamardIntegrableRight` is closed under subtraction. -/
theorem HadamardIntegrableRight.sub {σ T t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight σ T f t) (hg : HadamardIntegrableRight σ T g t) :
    HadamardIntegrableRight σ T (f - g) t := by
  rw [hadamardIntegrableRight_iff] at hf hg ⊢; simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

/-- Whenever $t \le a$, `hadamardIntegral σ a f t = 0`. -/
@[simp, grind =] theorem hadamardIntegral_of_le {σ a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    hadamardIntegral σ a f t = 0 := by
  rw [hadamardIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- `hadamardIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem hadamardIntegral_zero (σ a t : ℝ) :
    hadamardIntegral σ a (0 : ℝ → E) t = 0 := by simp [hadamardIntegral_def]

/-- `hadamardIntegral` commutes with negation. -/
@[simp, grind =] theorem hadamardIntegral_neg (σ a : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegral σ a (-f) t = -hadamardIntegral σ a f t := by
  simp [hadamardIntegral_def, integral_neg]

/-- `hadamardIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem hadamardIntegral_const_smul (σ a c : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegral σ a (c • f) t = c • hadamardIntegral σ a f t := by
  rw [hadamardIntegral_def, hadamardIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (f s)

/-- Additivity of `hadamardIntegral` on Hadamard-integrable functions. -/
theorem hadamardIntegral_add {σ a t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable σ a f t) (hg : HadamardIntegrable σ a g t) :
    hadamardIntegral σ a (f + g) t = hadamardIntegral σ a f t + hadamardIntegral σ a g t := by
  simp only [hadamardIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `hadamardIntegral` on Hadamard-integrable functions. -/
theorem hadamardIntegral_sub {σ a t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrable σ a f t) (hg : HadamardIntegrable σ a g t) :
    hadamardIntegral σ a (f - g) t = hadamardIntegral σ a f t - hadamardIntegral σ a g t := by
  simp only [hadamardIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `hadamardIntegral σ a f t` depends only on the values of `f` on `Set.Ioo a t`. -/
theorem hadamardIntegral_congr {σ a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a t)) :
    hadamardIntegral σ a f t = hadamardIntegral σ a g t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Whenever $T \le t$, `hadamardIntegralRight σ T f t = 0`. -/
@[simp, grind =] theorem hadamardIntegralRight_of_le {σ T t : ℝ} (h : T ≤ t) (f : ℝ → E) :
    hadamardIntegralRight σ T f t = 0 := by
  rw [hadamardIntegralRight_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- `hadamardIntegralRight` maps the zero function to `0`. -/
@[simp, grind =] theorem hadamardIntegralRight_zero (σ T t : ℝ) :
    hadamardIntegralRight σ T (0 : ℝ → E) t = 0 := by simp [hadamardIntegralRight_def]

/-- `hadamardIntegralRight` commutes with negation. -/
@[simp, grind =] theorem hadamardIntegralRight_neg (σ T : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegralRight σ T (-f) t = -hadamardIntegralRight σ T f t := by
  simp [hadamardIntegralRight_def, integral_neg]

/-- `hadamardIntegralRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem hadamardIntegralRight_const_smul (σ T c : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardIntegralRight σ T (c • f) t = c • hadamardIntegralRight σ T f t := by
  rw [hadamardIntegralRight_def, hadamardIntegralRight_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (f s)

/-- Additivity of `hadamardIntegralRight` on right-Hadamard-integrable functions. -/
theorem hadamardIntegralRight_add {σ T t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight σ T f t) (hg : HadamardIntegrableRight σ T g t) :
    hadamardIntegralRight σ T (f + g) t =
      hadamardIntegralRight σ T f t + hadamardIntegralRight σ T g t := by
  simp only [hadamardIntegralRight_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `hadamardIntegralRight` on right-Hadamard-integrable functions. -/
theorem hadamardIntegralRight_sub {σ T t : ℝ} {f g : ℝ → E}
    (hf : HadamardIntegrableRight σ T f t) (hg : HadamardIntegrableRight σ T g t) :
    hadamardIntegralRight σ T (f - g) t =
      hadamardIntegralRight σ T f t - hadamardIntegralRight σ T g t := by
  simp only [hadamardIntegralRight_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- `hadamardIntegralRight σ T f t` depends only on the values of `f` on `Set.Ioo t T`. -/
theorem hadamardIntegralRight_congr {σ T t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo t T)) :
    hadamardIntegralRight σ T f t = hadamardIntegralRight σ T g t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Whenever $t \le a$, `hadamardCaputoDeriv α a f t = 0`. -/
@[simp, grind =] theorem hadamardCaputoDeriv_of_le {α a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    hadamardCaputoDeriv α a f t = 0 :=
  hadamardIntegral_of_le h _

/-- `hadamardCaputoDeriv` maps the zero function to `0`. -/
@[simp, grind =] theorem hadamardCaputoDeriv_zero (α a t : ℝ) :
    hadamardCaputoDeriv α a (0 : ℝ → E) t = 0 := by
  rw [hadamardCaputoDeriv_def]
  have hd : deriv (0 : ℝ → E) = 0 := by ext s; exact deriv_const s (0 : E)
  simp only [hd, Pi.zero_apply, smul_zero]
  change hadamardIntegral (1 - α) a (0 : ℝ → E) t = 0
  exact hadamardIntegral_zero (1 - α) a t

/-- `hadamardCaputoDeriv` commutes with negation. -/
@[simp, grind =] theorem hadamardCaputoDeriv_neg (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardCaputoDeriv α a (-f) t = -hadamardCaputoDeriv α a f t := by
  rw [hadamardCaputoDeriv_def, hadamardCaputoDeriv_def, ← hadamardIntegral_neg]
  refine hadamardIntegral_congr fun s _ ↦ ?_
  have hd : deriv (-f) s = -deriv f s := by
    change deriv (fun y ↦ -f y) s = -deriv f s
    exact deriv.neg
  simp [hd]

/-- `hadamardCaputoDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem hadamardCaputoDeriv_const_smul (α a c : ℝ) (f : ℝ → E) (t : ℝ) :
    hadamardCaputoDeriv α a (c • f) t = c • hadamardCaputoDeriv α a f t := by
  rw [hadamardCaputoDeriv_def, hadamardCaputoDeriv_def, ← hadamardIntegral_const_smul]
  refine hadamardIntegral_congr fun s _ ↦ ?_
  have hd : deriv (c • f) s = c • deriv f s := by
    change deriv (fun y ↦ c • f y) s = c • deriv f s
    exact deriv_const_smul_field (f := f) c
  simp [hd, smul_comm s c]

/-- Additivity of `hadamardCaputoDeriv` for functions differentiable on $(a, t)$ with
Hadamard-integrable scale derivatives. -/
theorem hadamardCaputoDeriv_add {α a t : ℝ} {f g : ℝ → E}
    (hf_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ g s)
    (hf : HadamardIntegrable (1 - α) a (fun s ↦ s • deriv f s) t)
    (hg : HadamardIntegrable (1 - α) a (fun s ↦ s • deriv g s) t) :
    hadamardCaputoDeriv α a (f + g) t =
      hadamardCaputoDeriv α a f t + hadamardCaputoDeriv α a g t := by
  rw [hadamardCaputoDeriv_def, hadamardCaputoDeriv_def, hadamardCaputoDeriv_def,
    ← hadamardIntegral_add hf hg]
  refine hadamardIntegral_congr fun s hs ↦ ?_
  simp [deriv_add (hf_diff s hs) (hg_diff s hs), smul_add]

/-- Subtractivity of `hadamardCaputoDeriv` for functions differentiable on $(a, t)$ with
Hadamard-integrable scale derivatives. -/
theorem hadamardCaputoDeriv_sub {α a t : ℝ} {f g : ℝ → E}
    (hf_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ g s)
    (hf : HadamardIntegrable (1 - α) a (fun s ↦ s • deriv f s) t)
    (hg : HadamardIntegrable (1 - α) a (fun s ↦ s • deriv g s) t) :
    hadamardCaputoDeriv α a (f - g) t =
      hadamardCaputoDeriv α a f t - hadamardCaputoDeriv α a g t := by
  rw [hadamardCaputoDeriv_def, hadamardCaputoDeriv_def, hadamardCaputoDeriv_def,
    ← hadamardIntegral_sub hf hg]
  refine hadamardIntegral_congr fun s hs ↦ ?_
  simp [deriv_sub (hf_diff s hs) (hg_diff s hs), smul_sub]

/-- `hadamardCaputoDeriv α a f t` depends only on the values of `f` on `Set.Ioo a t`. -/
theorem hadamardCaputoDeriv_congr {α a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a t)) :
    hadamardCaputoDeriv α a f t = hadamardCaputoDeriv α a g t := by
  refine hadamardIntegral_congr fun s hs ↦ ?_
  have hev : f =ᶠ[𝓝 s] g := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) h
  rw [hev.deriv_eq]

/-- The Hadamard--Caputo fractional derivative of a constant function vanishes identically. -/
@[simp] theorem hadamardCaputoDeriv_const (α a : ℝ) (c : E) (t : ℝ) :
    hadamardCaputoDeriv α a (fun _ ↦ c) t = 0 := by
  rw [hadamardCaputoDeriv_def]
  have hd : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; exact deriv_const s c
  simp only [hd, Pi.zero_apply, smul_zero]
  change hadamardIntegral (1 - α) a (0 : ℝ → E) t = 0
  exact hadamardIntegral_zero (1 - α) a t

end BanachDefs

/-! ### Logarithmic-Exponential Bridge and Endpoint Limits -/

section LogExpBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma image_exp_Ioo_log {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.exp '' Ioo (Real.log x) (Real.log y) = Ioo x y := by
  ext s
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hxu, huy⟩, rfl⟩
    exact ⟨by simpa [Real.exp_log hx] using Real.exp_strictMono hxu,
      by simpa [Real.exp_log (hx.trans hxy)] using Real.exp_strictMono huy⟩
  · rintro ⟨hxs, hsy⟩
    have hs : 0 < s := hx.trans hxs
    exact ⟨Real.log s, ⟨Real.log_lt_log hx hxs, Real.log_lt_log hs hsy⟩, Real.exp_log hs⟩

/-- **Logarithmic-exponential bridge (left-sided)**: for $0 < a$ and $a \le t$, the left-sided
Hadamard fractional integral of $f$ equals the left-sided Riemann–Liouville fractional integral
of $f \circ \exp$ anchored at $\log a$ and evaluated at $\log t$:
$(J_{a^+}^\sigma f)(t) = (I_{(\log a)^+}^\sigma (f \circ \exp))(\log t)$. -/
theorem hadamardIntegral_eq_riemannLiouvilleIntegral (σ : ℝ) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (f : ℝ → E) :
    hadamardIntegral σ a f t =
      riemannLiouvilleIntegral σ (Real.log a) (f ∘ Real.exp) (Real.log t) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  · have ht : 0 < t := ha.trans hlt
    rw [hadamardIntegral_def, ← image_exp_Ioo_log ha hlt,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, Real.log_div ht.ne' hexp.ne', Real.log_exp, smul_smul, Function.comp_apply]
    congr 1
    field_simp [hexp.ne']

/-- **Logarithmic-exponential bridge (right-sided)**: for $0 < t$ and $t \le T$, the right-sided
Hadamard fractional integral of $f$ equals the right-sided Riemann–Liouville fractional integral
of $f \circ \exp$ anchored at $\log T$ and evaluated at $\log t$:
$(J_{T^-}^\sigma f)(t) = (I_{(\log T)^-}^\sigma (f \circ \exp))(\log t)$. -/
theorem hadamardIntegralRight_eq_riemannLiouvilleIntegralRight (σ : ℝ) {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ → E) :
    hadamardIntegralRight σ T f t =
      riemannLiouvilleIntegralRight σ (Real.log T) (f ∘ Real.exp) (Real.log t) := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · simp
  · rw [hadamardIntegralRight_def, ← image_exp_Ioo_log ht hlt,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
      riemannLiouvilleIntegralRight_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, Real.log_div hexp.ne' ht.ne', Real.log_exp, smul_smul, Function.comp_apply]
    congr 1
    field_simp [hexp.ne']

/-- Logarithmic-exponential integrability bridge for `HadamardIntegrable`. -/
theorem hadamardIntegrable_iff_riemannLiouvilleIntegrable (σ : ℝ) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (f : ℝ → E) :
    HadamardIntegrable σ a f t ↔
      RiemannLiouvilleIntegrable σ (Real.log a) (f ∘ Real.exp) (Real.log t) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrable_of_le le_rfl _,
      fun _ ↦ hadamardIntegrable_of_le le_rfl _⟩
  · have ht : 0 < t := ha.trans hlt
    rw [hadamardIntegrable_iff, riemannLiouvilleIntegrable_iff, ← image_exp_Ioo_log ha hlt,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, Real.log_div ht.ne' hexp.ne', Real.log_exp, smul_smul, Function.comp_apply]
    congr 1
    field_simp [hexp.ne']

/-- Logarithmic-exponential integrability bridge for `HadamardIntegrableRight`. -/
theorem hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight (σ : ℝ) {t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (f : ℝ → E) :
    HadamardIntegrableRight σ T f t ↔
      RiemannLiouvilleIntegrableRight σ (Real.log T) (f ∘ Real.exp) (Real.log t) := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · exact ⟨fun _ ↦ riemannLiouvilleIntegrableRight_of_le le_rfl _,
      fun _ ↦ hadamardIntegrableRight_of_le le_rfl _⟩
  · rw [hadamardIntegrableRight_iff, riemannLiouvilleIntegrableRight_iff,
      ← image_exp_Ioo_log ht hlt,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, Real.log_div hexp.ne' ht.ne', Real.log_exp, smul_smul, Function.comp_apply]
    congr 1
    field_simp [hexp.ne']

/-- Every continuous function on $[a, t]$ with $0 < a$ is `HadamardIntegrable` of order
$\sigma > 0$. -/
theorem ContinuousOn.hadamardIntegrable {σ a t : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hf : ContinuousOn f (Icc a t)) :
    HadamardIntegrable σ a f t := by
  rcases le_or_gt t a with hle | hlt
  · exact hadamardIntegrable_of_le hle f
  · rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable σ ha hlt.le f]
    refine ContinuousOn.riemannLiouvilleIntegrable hσ ?_
    refine hf.comp Real.continuous_exp.continuousOn fun u hu ↦ ?_
    exact ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
      by simpa [Real.exp_log (ha.trans hlt)] using Real.exp_le_exp.mpr hu.2⟩

/-- Every continuous function on $[t, T]$ with $0 < t$ is `HadamardIntegrableRight` of order
$\sigma > 0$. -/
theorem ContinuousOn.hadamardIntegrableRight {σ t T : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ht : 0 < t) (hf : ContinuousOn f (Icc t T)) :
    HadamardIntegrableRight σ T f t := by
  rcases le_or_gt T t with hle | hlt
  · exact hadamardIntegrableRight_of_le hle f
  · rw [hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight σ ht hlt.le f,
      riemannLiouvilleIntegrableRight_iff_left_comp_sub σ (Real.log t) (Real.log T)]
    refine ContinuousOn.riemannLiouvilleIntegrable hσ ?_
    have hcomp : Continuous fun u : ℝ ↦ Real.exp (Real.log t + Real.log T - u) :=
      Real.continuous_exp.comp (continuous_const.sub continuous_id)
    refine hf.comp hcomp.continuousOn fun u hu ↦ ?_
    have hlo : Real.log t ≤ Real.log t + Real.log T - u := by linarith [hu.2]
    have hhi : Real.log t + Real.log T - u ≤ Real.log T := by linarith [hu.1]
    exact ⟨by simpa [Real.exp_log ht] using Real.exp_le_exp.mpr hlo,
      by simpa [Real.exp_log (ht.trans hlt)] using Real.exp_le_exp.mpr hhi⟩

/-- **Left-endpoint vanishing of the left-sided Hadamard fractional integral**: for $0 < a < T$,
$\sigma > 0$, and $f : \mathbb{R} \to E$ continuous on $[a, T]$,
$\lim_{t \to a^+} (J_{a^+}^\sigma f)(t) = 0$. -/
theorem tendsto_hadamardIntegral_nhdsGT {σ a T : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a < T) (hf : ContinuousOn f (Icc a T)) :
    Tendsto (hadamardIntegral σ a f) (nhdsWithin a (Ioi a)) (nhds 0) := by
  have hcomp : ContinuousOn (f ∘ Real.exp) (Icc (Real.log a) (Real.log T)) :=
    hf.comp Real.continuous_exp.continuousOn fun u hu ↦
      ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
        by simpa [Real.exp_log (ha.trans haT)] using Real.exp_le_exp.mpr hu.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  have hM_nn : 0 ≤ M :=
    (norm_nonneg ((f ∘ Real.exp) (Real.log a))).trans
      (hM (Real.log a) ⟨le_rfl, Real.log_le_log ha haT.le⟩)
  have hG : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hbound_lim :
      Tendsto (fun t : ℝ ↦ M * (Real.log t - Real.log a) ^ σ / Real.Gamma (σ + 1))
        (nhdsWithin a (Ioi a)) (nhds 0) := by
    have hlog : Tendsto (fun t : ℝ ↦ Real.log t - Real.log a) (nhdsWithin a (Ioi a)) (nhds 0) := by
      have h1 : Tendsto Real.log (nhdsWithin a (Ioi a)) (nhds (Real.log a)) :=
        (Real.continuousAt_log ha.ne').continuousWithinAt
      simpa using h1.sub_const (Real.log a)
    have hrpow : Tendsto (fun t : ℝ ↦ (Real.log t - Real.log a) ^ σ)
        (nhdsWithin a (Ioi a)) (nhds 0) := by
      simpa [Function.comp_def, Real.zero_rpow hσ.ne'] using
        (Real.continuousAt_rpow_const 0 σ (Or.inr hσ.le)).tendsto.comp hlog
    simpa using (hrpow.const_mul M).div_const (Real.Gamma (σ + 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  filter_upwards [Ioo_mem_nhdsGT haT] with t ht
  rw [hadamardIntegral_eq_riemannLiouvilleIntegral σ ha ht.1.le f]
  refine norm_riemannLiouvilleIntegral_le hσ (Real.log_le_log ha ht.1.le) fun u hu ↦ ?_
  exact hM u ⟨hu.1.le, hu.2.le.trans (Real.log_le_log (ha.trans ht.1) ht.2.le)⟩

/-- **Right-endpoint vanishing of the right-sided Hadamard fractional integral**: for $0 < a < T$,
$\sigma > 0$, and $f : \mathbb{R} \to E$ continuous on $[a, T]$,
$\lim_{t \to T^-} (J_{T^-}^\sigma f)(t) = 0$. -/
theorem tendsto_hadamardIntegralRight_nhdsLT {σ a T : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a < T) (hf : ContinuousOn f (Icc a T)) :
    Tendsto (hadamardIntegralRight σ T f) (nhdsWithin T (Iio T)) (nhds 0) := by
  have hcomp : ContinuousOn (f ∘ Real.exp) (Icc (Real.log a) (Real.log T)) :=
    hf.comp Real.continuous_exp.continuousOn fun u hu ↦
      ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
        by simpa [Real.exp_log (ha.trans haT)] using Real.exp_le_exp.mpr hu.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  have hM_nn : 0 ≤ M :=
    (norm_nonneg ((f ∘ Real.exp) (Real.log a))).trans
      (hM (Real.log a) ⟨le_rfl, Real.log_le_log ha haT.le⟩)
  have hbound_lim :
      Tendsto (fun t : ℝ ↦ M * (Real.log T - Real.log t) ^ σ / Real.Gamma (σ + 1))
        (nhdsWithin T (Iio T)) (nhds 0) := by
    have hlog : Tendsto (fun t : ℝ ↦ Real.log T - Real.log t) (nhdsWithin T (Iio T)) (nhds 0) := by
      have h1 : Tendsto Real.log (nhdsWithin T (Iio T)) (nhds (Real.log T)) :=
        (Real.continuousAt_log (ha.trans haT).ne').continuousWithinAt
      simpa using (tendsto_const_nhds (x := Real.log T)).sub h1
    have hrpow : Tendsto (fun t : ℝ ↦ (Real.log T - Real.log t) ^ σ)
        (nhdsWithin T (Iio T)) (nhds 0) := by
      simpa [Function.comp_def, Real.zero_rpow hσ.ne'] using
        (Real.continuousAt_rpow_const 0 σ (Or.inr hσ.le)).tendsto.comp hlog
    simpa using (hrpow.const_mul M).div_const (Real.Gamma (σ + 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
  filter_upwards [Ioo_mem_nhdsLT haT] with t ht
  have ht_pos : 0 < t := ha.trans ht.1
  rw [hadamardIntegralRight_eq_riemannLiouvilleIntegralRight σ ht_pos ht.2.le f,
    riemannLiouvilleIntegralRight_eq_left_comp_sub σ (Real.log a) (Real.log T)]
  have hdiff : Real.log a + Real.log T - Real.log t - Real.log a = Real.log T - Real.log t := by
    ring
  rw [← hdiff]
  refine norm_riemannLiouvilleIntegral_le hσ (by linarith [Real.log_le_log ht_pos ht.2.le])
    fun u hu ↦ ?_
  refine hM (Real.log a + Real.log T - u) ⟨?_, ?_⟩
  · linarith [hu.2, Real.log_le_log ha ht.1.le]
  · linarith [hu.1]

end LogExpBridge

/-! ### Fractional Integration by Parts (Riemann–Liouville and Hadamard Duality) -/

section FractionalIBP

private lemma measurableSet_ordered_Ioo (a T : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a T} := measurableSet_Ioo.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < T} :=
    (isOpen_lt continuous_snd continuous_const).measurableSet
  convert h1.inter (h2.inter h3) using 1
  ext ⟨s, t⟩
  simp [and_assoc]

private lemma integrableOn_sub_rpow_Ioo' {σ a x : ℝ} (hσ : 0 < σ) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (σ - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (σ - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo' {σ a x : ℝ} (hσ : 0 < σ) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (σ - 1)) = (x - a) ^ σ / σ := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hσ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (σ - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hσ.ne', sub_zero]

private lemma integrableOn_sub_rpow_right_Ioo {σ t T : ℝ} (hσ : 0 < σ) (htT : t ≤ T) :
    IntegrableOn (fun x : ℝ ↦ (x - t) ^ (σ - 1)) (Ioo t T) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ - 1)) volume 0 (T - t) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (x - t) ^ (σ - 1)) volume t T := by
    simpa [sub_self, sub_add_cancel] using h0.comp_sub_right t
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le htT).mp h1

private lemma integral_sub_rpow_right_Ioo {σ t T : ℝ} (hσ : 0 < σ) (htT : t ≤ T) :
    (∫ x in Ioo t T, (x - t) ^ (σ - 1)) = (T - t) ^ σ / σ := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · simp [Real.zero_rpow hσ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htT,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (σ - 1)) t, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hσ.ne', sub_zero]

/-- **Riemann–Liouville fractional integration by parts**: for $\sigma > 0$ and $a \le T$, if the
joint kernel product $((x - t)^{\sigma - 1} / \Gamma(\sigma)) f(t) g(x)$ is integrable on
$\{(t, x) \mid t \in (a, T) \wedge x \in (t, T)\}$, then
$\int_{(a, T)} (I_{a^+}^\sigma f)(x) g(x)\,\mathrm{d}x =
\int_{(a, T)} f(t) (I_{T^-}^\sigma g)(t)\,\mathrm{d}t$. -/
theorem integral_riemannLiouvilleIntegral_mul {σ a T : ℝ} {f g : ℝ → ℝ}
    (_hσ : 0 < σ) (_haT : a ≤ T)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}) :
    ∫ x in Ioo a T, riemannLiouvilleIntegral σ a f x * g x =
      ∫ t in Ioo a T, f t * riemannLiouvilleIntegralRight σ T g t := by
  let μ : Measure ℝ := volume.restrict (Ioo a T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2
  have hS : MeasurableSet S := measurableSet_ordered_Ioo a T
  have hK_int : IntegrableOn K (Ioo a T ×ˢ Ioo a T) (volume.prod volume) :=
    (hint.integrable_indicator hS).integrableOn
  have hlhs : ∫ x in Ioo a T, ∫ t in Ioo a T, K (t, x) =
      ∫ x in Ioo a T, riemannLiouvilleIntegral σ a f x * g x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hsub : Ioo a x ⊆ Ioo a T := Ioo_subset_Ioo_right hx.2.le
    have hslice : ∫ t in Ioo a T, K (t, x) = ∫ t in Ioo a T, (Ioo a x).indicator
        (fun t ↦ (((x - t) ^ (σ - 1) / Real.Gamma σ) * f t) * g x) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      by_cases htx : t < x
      · have hmemS : (t, x) ∈ S := ⟨ht, ⟨htx, hx.2⟩⟩
        have hmemI : t ∈ Ioo a x := ⟨ht.1, htx⟩
        simp [K, indicator_of_mem hmemS, indicator_of_mem hmemI]
      · have hnotS : (t, x) ∉ S := fun h ↦ htx h.2.1
        have hnotI : t ∉ Ioo a x := fun h ↦ htx h.2
        simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, riemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul]
  have hrhs : ∫ t in Ioo a T, ∫ x in Ioo a T, K (t, x) =
      ∫ t in Ioo a T, f t * riemannLiouvilleIntegralRight σ T g t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : Ioo t T ⊆ Ioo a T := Ioo_subset_Ioo_left ht.1.le
    have hslice : ∫ x in Ioo a T, K (t, x) = ∫ x in Ioo a T, (Ioo t T).indicator
        (fun x ↦ f t * (((x - t) ^ (σ - 1) / Real.Gamma σ) * g x)) x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      by_cases htx : t < x
      · have hmemS : (t, x) ∈ S := ⟨ht, ⟨htx, hx.2⟩⟩
        have hmemI : x ∈ Ioo t T := ⟨htx, hx.2⟩
        simp [K, indicator_of_mem hmemS, indicator_of_mem hmemI]; ring
      · have hnotS : (t, x) ∉ S := fun h ↦ htx h.2.1
        have hnotI : x ∉ Ioo t T := fun h ↦ htx h.1
        simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_const_mul, riemannLiouvilleIntegralRight_def]
    simp_rw [smul_eq_mul]
  rw [← hlhs, ← hrhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
  rfl

/-- **Riemann–Liouville fractional integration by parts on continuous functions**: for $\sigma > 0$,
$a \le T$, and $f, g : \mathbb{R} \to \mathbb{R}$ continuous on $[a, T]$,
$\int_{(a, T)} (I_{a^+}^\sigma f)(x) g(x)\,\mathrm{d}x =
\int_{(a, T)} f(t) (I_{T^-}^\sigma g)(t)\,\mathrm{d}t$. -/
theorem integral_riemannLiouvilleIntegral_mul_of_continuousOn {σ a T : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (haT : a ≤ T) (hf : ContinuousOn f (Icc a T)) (hg : ContinuousOn g (Icc a T)) :
    ∫ x in Ioo a T, riemannLiouvilleIntegral σ a f x * g x =
      ∫ t in Ioo a T, f t * riemannLiouvilleIntegralRight σ T g t := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · simp
  · refine integral_riemannLiouvilleIntegral_mul hσ haT ?_
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hMf_nn : 0 ≤ Mf := (norm_nonneg (f a)).trans (hMf a ⟨le_rfl, haT⟩)
    have hMg_nn : 0 ≤ Mg := (norm_nonneg (g a)).trans (hMg a ⟨le_rfl, haT⟩)
    have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}
    let K : ℝ × ℝ → ℝ := fun p ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2
    have hS : MeasurableSet S := measurableSet_ordered_Ioo a T
    have hS_sub : S ⊆ Ioo a T ×ˢ Ioo a T := fun p hp ↦ ⟨hp.1, ⟨hp.1.1.trans hp.2.1, hp.2.2⟩⟩
    have hS_inter : S ∩ (Ioo a T ×ˢ Ioo a T) = S := inter_eq_left.mpr hS_sub
    change IntegrableOn K S volume
    rw [← hS_inter, ← integrableOn_indicator_iff hS.nullMeasurableSet]
    let μ : Measure ℝ := volume.restrict (Ioo a T)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hK_cont : ContinuousOn K S := by
      refine ((((continuousOn_snd.sub continuousOn_fst).rpow_const fun (p : ℝ × ℝ) (hp : p ∈ S) ↦
        Or.inl (sub_ne_zero.mpr hp.2.1.ne')).div_const _).mul
        (hf.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ S) ↦
          Ioo_subset_Icc_self hp.1)).mul
        (hg.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ S) ↦
          Ioo_subset_Icc_self ⟨hp.1.1.trans hp.2.1, hp.2.2⟩)
    have hK_meas : AEStronglyMeasurable (S.indicator K) (μ.prod μ) :=
      (aestronglyMeasurable_indicator_iff hS).mpr (hK_cont.aestronglyMeasurable hS)
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub : Ioo t T ⊆ Ioo a T := Ioo_subset_Ioo_left ht.1.le
      have hdom_x : IntegrableOn
          (fun x : ℝ ↦ (|f t| * Mg / Real.Gamma σ) * (x - t) ^ (σ - 1)) (Ioo t T) :=
        (integrableOn_sub_rpow_right_Ioo hσ ht.2.le).const_mul _
      have hslice_int : IntegrableOn
          (fun x : ℝ ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) * f t * g x) (Ioo t T) := by
        refine hdom_x.mono' ?_ ?_
        · refine ((((continuousOn_id.sub continuousOn_const).rpow_const
            fun (x : ℝ) (hx : x ∈ Ioo t T) ↦
              Or.inl (sub_ne_zero.mpr hx.1.ne')).div_const _).mul_const _).mul
            (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1.le)))
            |>.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hxt : 0 < x - t := sub_pos.mpr hx.1
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG]
          have hgx : |g x| ≤ Mg := by
            simpa [Real.norm_eq_abs] using hMg x ⟨ht.1.le.trans hx.1.le, hx.2.le⟩
          calc (x - t) ^ (σ - 1) / Real.Gamma σ * |f t| * |g x|
              ≤ (x - t) ^ (σ - 1) / Real.Gamma σ * |f t| * Mg :=
                mul_le_mul_of_nonneg_left hgx (by positivity)
            _ = |f t| * Mg / Real.Gamma σ * (x - t) ^ (σ - 1) := by ring
      have hind_int : Integrable ((Ioo t T).indicator
          (fun x : ℝ ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) * f t * g x)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact hslice_int
      refine hind_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases htx : t < x
      · have hmemS : (t, x) ∈ S := ⟨ht, ⟨htx, hx.2⟩⟩
        have hmemI : x ∈ Ioo t T := ⟨htx, hx.2⟩
        simp [K, indicator_of_mem hmemS, indicator_of_mem hmemI]
      · have hnotS : (t, x) ∉ S := fun h ↦ htx h.2.1
        have hnotI : x ∉ Ioo t T := fun h ↦ htx h.1
        simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
    · have hdom_t : Integrable
          (fun _ : ℝ ↦ Mf * Mg * (T - a) ^ σ / Real.Gamma (σ + 1)) μ :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine hdom_t.mono' hK_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub : Ioo t T ⊆ Ioo a T := Ioo_subset_Ioo_left ht.1.le
      have hnn : 0 ≤ ∫ x, ‖S.indicator K (t, x)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq_norm : ∫ x, ‖S.indicator K (t, x)‖ ∂μ =
          ∫ x in Ioo t T, ((x - t) ^ (σ - 1) / Real.Gamma σ) * |f t| * |g x| := by
        calc ∫ x, ‖S.indicator K (t, x)‖ ∂μ
            = ∫ x, (Ioo t T).indicator
                (fun x ↦ ((x - t) ^ (σ - 1) / Real.Gamma σ) * |f t| * |g x|) x ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              by_cases htx : t < x
              · have hxt : 0 < x - t := sub_pos.mpr htx
                have hmemS : (t, x) ∈ S := ⟨ht, ⟨htx, hx.2⟩⟩
                have hmemI : x ∈ Ioo t T := ⟨htx, hx.2⟩
                simp [K, indicator_of_mem hmemS, indicator_of_mem hmemI, Real.norm_eq_abs,
                  abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG]
              · have hnotS : (t, x) ∉ S := fun h ↦ htx h.2.1
                have hnotI : x ∉ Ioo t T := fun h ↦ htx h.1
                simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
          _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      rw [heq_norm]
      have hdom_x : IntegrableOn
          (fun x : ℝ ↦ (Mf * Mg / Real.Gamma σ) * (x - t) ^ (σ - 1)) (Ioo t T) :=
        (integrableOn_sub_rpow_right_Ioo hσ ht.2.le).const_mul _
      have h1 : ∫ x in Ioo t T, ((x - t) ^ (σ - 1) / Real.Gamma σ) * |f t| * |g x| ≤
          ∫ x in Ioo t T, (Mf * Mg / Real.Gamma σ) * (x - t) ^ (σ - 1) := by
        refine setIntegral_mono_on ?_ hdom_x measurableSet_Ioo fun x hx ↦ ?_
        · refine hdom_x.mono' ?_ ?_
          · refine ((((continuousOn_id.sub continuousOn_const).rpow_const
              fun (x : ℝ) (hx : x ∈ Ioo t T) ↦
                Or.inl (sub_ne_zero.mpr hx.1.ne')).div_const _).mul_const _).mul
              (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1.le))).abs
              |>.aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have hxt : 0 < x - t := sub_pos.mpr hx.1
            have hft : |f t| ≤ Mf := by
              simpa [Real.norm_eq_abs] using hMf t (Ioo_subset_Icc_self ht)
            have hgx : |g x| ≤ Mg := by
              simpa [Real.norm_eq_abs] using hMg x ⟨ht.1.le.trans hx.1.le, hx.2.le⟩
            rw [Real.norm_of_nonneg (by positivity)]
            calc (x - t) ^ (σ - 1) / Real.Gamma σ * |f t| * |g x|
                ≤ (x - t) ^ (σ - 1) / Real.Gamma σ * Mf * Mg := by gcongr
              _ = Mf * Mg / Real.Gamma σ * (x - t) ^ (σ - 1) := by ring
        · have hxt : 0 < x - t := sub_pos.mpr hx.1
          have hft : |f t| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf t (Ioo_subset_Icc_self ht)
          have hgx : |g x| ≤ Mg := by
            simpa [Real.norm_eq_abs] using hMg x ⟨ht.1.le.trans hx.1.le, hx.2.le⟩
          calc (x - t) ^ (σ - 1) / Real.Gamma σ * |f t| * |g x|
              ≤ (x - t) ^ (σ - 1) / Real.Gamma σ * Mf * Mg := by gcongr
            _ = Mf * Mg / Real.Gamma σ * (x - t) ^ (σ - 1) := by ring
      have h2 : ∫ x in Ioo t T, (Mf * Mg / Real.Gamma σ) * (x - t) ^ (σ - 1) =
          Mf * Mg * (T - t) ^ σ / Real.Gamma (σ + 1) := by
        rw [integral_const_mul, integral_sub_rpow_right_Ioo hσ ht.2.le, Real.Gamma_add_one hσ.ne']
        field_simp [hσ.ne', hG.ne']
      refine h1.trans (h2.trans_le ?_)
      have hTt : 0 ≤ T - t := (sub_pos.mpr ht.2).le
      have hG1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
      gcongr
      linarith [ht.1]

/-- **Hadamard fractional integration by parts**: for $\sigma > 0$ and $0 < a \le T$, if the
joint Hadamard kernel product $((\log(t / s))^{\sigma - 1} / (\Gamma(\sigma)\,s\,t)) f(s) g(t)$
is integrable on $\{(s, t) \mid s \in (a, T) \wedge t \in (s, T)\}$, then
$\int_{(a, T)} (J_{a^+}^\sigma f)(t) g(t) t^{-1}\,\mathrm{d}t =
\int_{(a, T)} f(s) (J_{T^-}^\sigma g)(s) s^{-1}\,\mathrm{d}s$. -/
theorem integral_hadamardIntegral_mul_inv {σ a T : ℝ} {f g : ℝ → ℝ}
    (_hσ : 0 < σ) (_ha : 0 < a) (_haT : a ≤ T)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((Real.log (p.2 / p.1)) ^ (σ - 1) / (Real.Gamma σ * p.1 * p.2)) *
        f p.1 * g p.2)
      {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}) :
    ∫ t in Ioo a T, hadamardIntegral σ a f t * g t * t⁻¹ =
      ∫ s in Ioo a T, f s * hadamardIntegralRight σ T g s * s⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioo a T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((Real.log (p.2 / p.1)) ^ (σ - 1) / (Real.Gamma σ * p.1 * p.2)) * f p.1 * g p.2
  have hS : MeasurableSet S := measurableSet_ordered_Ioo a T
  have hK_int : IntegrableOn K (Ioo a T ×ˢ Ioo a T) (volume.prod volume) :=
    (hint.integrable_indicator hS).integrableOn
  have hlhs : ∫ t in Ioo a T, ∫ s in Ioo a T, K (s, t) =
      ∫ t in Ioo a T, hadamardIntegral σ a f t * g t * t⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : Ioo a t ⊆ Ioo a T := Ioo_subset_Ioo_right ht.2.le
    have hslice : ∫ s in Ioo a T, K (s, t) = ∫ s in Ioo a T, (Ioo a t).indicator
        (fun s ↦ (((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) * f s) * (g t * t⁻¹)) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hst : s < t
      · have hmemS : (s, t) ∈ S := ⟨hs, ⟨hst, ht.2⟩⟩
        have hmemI : s ∈ Ioo a t := ⟨hs.1, hst⟩
        simp only [K, indicator_of_mem hmemS, indicator_of_mem hmemI]
        ring
      · have hnotS : (s, t) ∉ S := fun h ↦ hst h.2.1
        have hnotI : s ∉ Ioo a t := fun h ↦ hst h.2
        simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, hadamardIntegral_def]
    simp_rw [smul_eq_mul, mul_assoc]
  have hrhs : ∫ s in Ioo a T, ∫ t in Ioo a T, K (s, t) =
      ∫ s in Ioo a T, f s * hadamardIntegralRight σ T g s * s⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.1.le
    have hslice : ∫ t in Ioo a T, K (s, t) = ∫ t in Ioo a T, (Ioo s T).indicator
        (fun t ↦ (f s * s⁻¹) * (((Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * t)) * g t)) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      by_cases hst : s < t
      · have hmemS : (s, t) ∈ S := ⟨hs, ⟨hst, ht.2⟩⟩
        have hmemI : t ∈ Ioo s T := ⟨hst, ht.2⟩
        simp only [K, indicator_of_mem hmemS, indicator_of_mem hmemI]
        ring
      · have hnotS : (s, t) ∉ S := fun h ↦ hst h.2.1
        have hnotI : t ∉ Ioo s T := fun h ↦ hst h.1
        simp [K, indicator_of_notMem hnotS, indicator_of_notMem hnotI]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_const_mul, hadamardIntegralRight_def]
    simp_rw [smul_eq_mul]
    ring
  rw [← hlhs, ← hrhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
  rfl

/-- **Hadamard fractional integration by parts on continuous functions**: for $\sigma > 0$,
$0 < a \le T$, and $f, g : \mathbb{R} \to \mathbb{R}$ continuous on $[a, T]$,
$\int_{(a, T)} (J_{a^+}^\sigma f)(t) g(t) t^{-1}\,\mathrm{d}t =
\int_{(a, T)} f(s) (J_{T^-}^\sigma g)(s) s^{-1}\,\mathrm{d}s$. -/
theorem integral_hadamardIntegral_mul_inv_of_continuousOn {σ a T : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a ≤ T)
    (hf : ContinuousOn f (Icc a T)) (hg : ContinuousOn g (Icc a T)) :
    ∫ t in Ioo a T, hadamardIntegral σ a f t * g t * t⁻¹ =
      ∫ s in Ioo a T, f s * hadamardIntegralRight σ T g s * s⁻¹ := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · simp
  · have hlhs : ∫ t in Ioo a T, hadamardIntegral σ a f t * g t * t⁻¹ =
        ∫ u in Ioo (Real.log a) (Real.log T),
          riemannLiouvilleIntegral σ (Real.log a) (f ∘ Real.exp) u * (g ∘ Real.exp) u := by
      rw [← image_exp_Ioo_log ha hlt,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hexp_ge : a ≤ Real.exp u := by
        simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1.le
      rw [abs_of_pos hexp, smul_eq_mul,
        hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hexp_ge f, Real.log_exp,
        Function.comp_apply]
      field_simp [hexp.ne']
    have hrhs : ∫ s in Ioo a T, f s * hadamardIntegralRight σ T g s * s⁻¹ =
        ∫ v in Ioo (Real.log a) (Real.log T),
          (f ∘ Real.exp) v * riemannLiouvilleIntegralRight σ (Real.log T) (g ∘ Real.exp) v := by
      rw [← image_exp_Ioo_log ha hlt,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hexp : 0 < Real.exp v := Real.exp_pos v
      have hexp_le : Real.exp v ≤ T := by
        simpa [Real.exp_log (ha.trans hlt)] using Real.exp_le_exp.mpr hv.2.le
      rw [abs_of_pos hexp, smul_eq_mul,
        hadamardIntegralRight_eq_riemannLiouvilleIntegralRight σ hexp hexp_le g, Real.log_exp,
        Function.comp_apply]
      field_simp [hexp.ne']
    have hf_comp : ContinuousOn (f ∘ Real.exp) (Icc (Real.log a) (Real.log T)) :=
      hf.comp Real.continuous_exp.continuousOn fun u hu ↦
        ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
          by simpa [Real.exp_log (ha.trans hlt)] using Real.exp_le_exp.mpr hu.2⟩
    have hg_comp : ContinuousOn (g ∘ Real.exp) (Icc (Real.log a) (Real.log T)) :=
      hg.comp Real.continuous_exp.continuousOn fun u hu ↦
        ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
          by simpa [Real.exp_log (ha.trans hlt)] using Real.exp_le_exp.mpr hu.2⟩
    rw [hlhs, hrhs]
    exact integral_riemannLiouvilleIntegral_mul_of_continuousOn hσ
      (Real.log_le_log ha hlt.le) hf_comp hg_comp

end FractionalIBP

/-! ### Exact Beta/Gamma Evaluation on Logarithmic Powers and Nontriviality Witnesses -/

section LogPowerAndWitnesses

/-- **Euler Beta/Gamma evaluation of the right-sided Hadamard integral on normalized logarithmic
powers**: for $\sigma > 0$, $\kappa > 0$, $0 < a < T$, and $t \in [a, T]$,
$J_{T^-}^\sigma \bigl(s \mapsto (\log(T / a))^{-\kappa} (\log(T / s))^\kappa\bigr)(t) =
\frac{\Gamma(\kappa + 1)}{\Gamma(\sigma + \kappa + 1)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\sigma + \kappa}$. -/
theorem hadamardIntegralRight_log_div_rpow {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Icc a T) :
    hadamardIntegralRight σ T (fun s ↦ (Real.log (T / a)) ^ (-κ) * (Real.log (T / s)) ^ κ) t =
      (Real.Gamma (κ + 1) / Real.Gamma (σ + κ + 1)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hadamardIntegralRight_of_le le_rfl, div_self (ha.trans haT).ne', Real.log_one,
      Real.zero_rpow (by linarith), mul_zero]
  · have ht_pos : 0 < t := ha.trans_le ht.1
    have hT : 0 < T := ha.trans haT
    have hlog_lt : Real.log t < Real.log T := Real.log_lt_log ht_pos hlt
    rw [hadamardIntegralRight_eq_riemannLiouvilleIntegralRight σ ht_pos hlt.le]
    have hcongr : riemannLiouvilleIntegralRight σ (Real.log T)
        ((fun s ↦ (Real.log (T / a)) ^ (-κ) * (Real.log (T / s)) ^ κ) ∘ Real.exp) (Real.log t) =
        riemannLiouvilleIntegralRight σ (Real.log T)
          ((Real.log (T / a)) ^ (-κ) • fun u : ℝ ↦ (Real.log T - u) ^ κ) (Real.log t) := by
      refine riemannLiouvilleIntegralRight_congr fun u _ ↦ ?_
      have hexp : 0 < Real.exp u := Real.exp_pos u
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
        Real.log_div hT.ne' hexp.ne', Real.log_exp]
    rw [hcongr, riemannLiouvilleIntegralRight_smul, smul_eq_mul,
      riemannLiouvilleIntegralRight_eq_left_comp_sub σ (Real.log t) (Real.log T)]
    have hshift : riemannLiouvilleIntegral σ (Real.log t)
        (fun v ↦ (Real.log T - (Real.log t + Real.log T - v)) ^ κ)
        (Real.log t + Real.log T - Real.log t) =
        riemannLiouvilleIntegral σ (Real.log t) (fun v ↦ (v - Real.log t) ^ κ) (Real.log T) := by
      rw [show Real.log t + Real.log T - Real.log t = Real.log T by ring]
      refine riemannLiouvilleIntegral_congr fun v _ ↦ ?_
      rw [show Real.log T - (Real.log t + Real.log T - v) = v - Real.log t by ring]
    rw [hshift, riemannLiouvilleIntegral_sub_rpow hσ (by linarith) hlog_lt,
      ← Real.log_div hT.ne' ht_pos.ne']
    ring

/-- **Pointwise derivative of the right-sided Hadamard integral of a normalized logarithmic power**:
for $\sigma > 0$, $\kappa > 0$, $\sigma + \kappa > 1$, $0 < a < T$, and $t \in (a, T)$,
$\frac{\mathrm{d}}{\mathrm{d}t} J_{T^-}^\sigma
\bigl(s \mapsto (\log(T / a))^{-\kappa} (\log(T / s))^\kappa\bigr)(t) =
-\frac{\Gamma(\kappa + 1)}{\Gamma(\sigma + \kappa)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\sigma + \kappa - 1} t^{-1}$. -/
theorem hasDerivAt_hadamardIntegralRight_log_div_rpow {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hσκ : 1 < σ + κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Ioo a T) :
    HasDerivAt
      (hadamardIntegralRight σ T (fun s ↦ (Real.log (T / a)) ^ (-κ) * (Real.log (T / s)) ^ κ))
      (-(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ - 1) * t⁻¹) t := by
  have ht_pos : 0 < t := ha.trans ht.1
  have hT : 0 < T := ha.trans haT
  have hTt : 1 < T / t := (one_lt_div ht_pos).mpr ht.2
  have hlog_pos : 0 < Real.log (T / t) := Real.log_pos hTt
  have hdiv_deriv : HasDerivAt (fun y : ℝ ↦ T / y) (-(T / t ^ 2)) t := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht_pos.ne').const_mul T
  have hlog_deriv : HasDerivAt (fun y : ℝ ↦ Real.log (T / y)) (-t⁻¹) t := by
    have h1 := (Real.hasDerivAt_log (div_ne_zero hT.ne' ht_pos.ne')).comp t hdiv_deriv
    have hval : (T / t)⁻¹ * -(T / t ^ 2) = -t⁻¹ := by field_simp [hT.ne', ht_pos.ne']
    rwa [hval] at h1
  have hrpow_deriv : HasDerivAt (fun y : ℝ ↦ (Real.log (T / y)) ^ (σ + κ))
      ((-t⁻¹) * (σ + κ) * (Real.log (T / t)) ^ (σ + κ - 1)) t :=
    hlog_deriv.rpow_const (p := σ + κ) (Or.inl hlog_pos.ne')
  let C : ℝ := (Real.Gamma (κ + 1) / Real.Gamma (σ + κ + 1)) * (Real.log (T / a)) ^ (-κ)
  have hmul_deriv : HasDerivAt (fun y : ℝ ↦ C * (Real.log (T / y)) ^ (σ + κ))
      (-(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ - 1) * t⁻¹) t := by
    have h1 := hrpow_deriv.const_mul C
    have hσκ_pos : 0 < σ + κ := zero_lt_one.trans hσκ
    have hG : 0 < Real.Gamma (σ + κ) := Real.Gamma_pos_of_pos hσκ_pos
    have hσκ_ne : σ + κ ≠ 0 := hσκ_pos.ne'
    have hval : C * ((-t⁻¹) * (σ + κ) * (Real.log (T / t)) ^ (σ + κ - 1)) =
        -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
          (Real.log (T / t)) ^ (σ + κ - 1) * t⁻¹ := by
      dsimp only [C]
      rw [Real.Gamma_add_one hσκ_ne]
      field_simp [hσκ_ne, hG.ne']
    rwa [hval] at h1
  refine hmul_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact hadamardIntegralRight_log_div_rpow hσ hκ ha haT (Ioo_subset_Icc_self hy)

/-- **Logarithmic-derivative identity for the right-sided Hadamard integral of a normalized
logarithmic power**: for $\sigma > 0$, $\kappa > 0$, $\sigma + \kappa > 1$, $0 < a < T$, and
$t \in (a, T)$,
$t\,\frac{\mathrm{d}}{\mathrm{d}t} J_{T^-}^\sigma
\bigl(s \mapsto (\log(T / a))^{-\kappa} (\log(T / s))^\kappa\bigr)(t) =
-\frac{\Gamma(\kappa + 1)}{\Gamma(\sigma + \kappa)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\sigma + \kappa - 1}$. -/
theorem mul_deriv_hadamardIntegralRight_log_div_rpow {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hσκ : 1 < σ + κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Ioo a T) :
    t * deriv
        (hadamardIntegralRight σ T (fun s ↦ (Real.log (T / a)) ^ (-κ) * (Real.log (T / s)) ^ κ))
        t =
      -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ - 1) := by
  have ht_pos : 0 < t := ha.trans ht.1
  rw [(hasDerivAt_hadamardIntegralRight_log_div_rpow hσ hκ hσκ ha haT ht).deriv]
  calc t * (-(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
          (Real.log (T / t)) ^ (σ + κ - 1) * t⁻¹)
      = -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
          (Real.log (T / t)) ^ (σ + κ - 1) * (t * t⁻¹) := by ring
    _ = -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
          (Real.log (T / t)) ^ (σ + κ - 1) := by rw [mul_inv_cancel₀ ht_pos.ne', mul_one]

/-- Exact evaluation of `hadamardIntegral` on constant functions: for $\sigma > 0$,
$0 < a \le t$, and $c \in E$,
$(J_{a^+}^\sigma (s \mapsto c))(t) = \frac{(\log(t / a))^\sigma}{\Gamma(\sigma + 1)} c$. -/
theorem hadamardIntegral_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {σ a t : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hat : a ≤ t) (c : E) :
    hadamardIntegral σ a (fun _ ↦ c) t = ((Real.log (t / a)) ^ σ / Real.Gamma (σ + 1)) • c := by
  rw [hadamardIntegral_def, integral_smul_const]
  congr 1
  have h1 : (∫ s in Ioo a t, (Real.log (t / s)) ^ (σ - 1) / (Real.Gamma σ * s)) =
      hadamardIntegral σ a (fun _ : ℝ ↦ (1 : ℝ)) t := by
    simp [hadamardIntegral_def]
  rw [h1, hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hat]
  dsimp only [Function.comp_def]
  rw [riemannLiouvilleIntegral_const hσ (Real.log_le_log ha hat) (1 : ℝ), smul_eq_mul, mul_one,
    Real.log_div (ha.trans_le hat).ne' ha.ne']

/-- Exact evaluation of `hadamardIntegralRight` on constant functions: for $\sigma > 0$,
$0 < t \le T$, and $c \in E$,
$(J_{T^-}^\sigma (s \mapsto c))(t) = \frac{(\log(T / t))^\sigma}{\Gamma(\sigma + 1)} c$. -/
theorem hadamardIntegralRight_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {σ t T : ℝ} (hσ : 0 < σ) (ht : 0 < t) (htT : t ≤ T) (c : E) :
    hadamardIntegralRight σ T (fun _ ↦ c) t =
      ((Real.log (T / t)) ^ σ / Real.Gamma (σ + 1)) • c := by
  rw [hadamardIntegralRight_def, integral_smul_const]
  congr 1
  have h1 : (∫ s in Ioo t T, (Real.log (s / t)) ^ (σ - 1) / (Real.Gamma σ * s)) =
      hadamardIntegralRight σ T (fun _ : ℝ ↦ (1 : ℝ)) t := by
    simp [hadamardIntegralRight_def]
  rw [h1, hadamardIntegralRight_eq_riemannLiouvilleIntegralRight σ ht htT,
    riemannLiouvilleIntegralRight_eq_left_comp_sub σ (Real.log t) (Real.log T)]
  dsimp only [Function.comp_def]
  rw [riemannLiouvilleIntegral_const hσ (by linarith [Real.log_le_log ht htT]) (1 : ℝ),
    smul_eq_mul, mul_one, show Real.log t + Real.log T - Real.log t - Real.log t =
      Real.log T - Real.log t by ring, Real.log_div (ht.trans_le htT).ne' ht.ne']

/-- Positive non-vacuity witness for `hadamardIntegral`: on any nontrivial real Banach space, for
$\sigma > 0$ and $0 < a < t$, there exists $f : \mathbb{R} \to E$ with
`hadamardIntegral σ a f t ≠ 0`. -/
theorem exists_hadamardIntegral_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {σ a t : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hat : a < t) :
    ∃ f : ℝ → E, hadamardIntegral σ a f t ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, ?_⟩
  rw [hadamardIntegral_const hσ ha hat.le v]
  have hta : 1 < t / a := (one_lt_div ha).mpr hat
  have hpos : 0 < (Real.log (t / a)) ^ σ / Real.Gamma (σ + 1) :=
    div_pos (Real.rpow_pos_of_pos (Real.log_pos hta) σ) (Real.Gamma_pos_of_pos (by linarith))
  exact smul_ne_zero hpos.ne' hv

/-- Positive non-vacuity witness for `hadamardIntegralRight`: on any nontrivial real Banach space,
for $\sigma > 0$ and $0 < t < T$, there exists $f : \mathbb{R} \to E$ with
`hadamardIntegralRight σ T f t ≠ 0`. -/
theorem exists_hadamardIntegralRight_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {σ t T : ℝ} (hσ : 0 < σ) (ht : 0 < t) (htT : t < T) :
    ∃ f : ℝ → E, hadamardIntegralRight σ T f t ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, ?_⟩
  rw [hadamardIntegralRight_const hσ ht htT.le v]
  have hTt : 1 < T / t := (one_lt_div ht).mpr htT
  have hpos : 0 < (Real.log (T / t)) ^ σ / Real.Gamma (σ + 1) :=
    div_pos (Real.rpow_pos_of_pos (Real.log_pos hTt) σ) (Real.Gamma_pos_of_pos (by linarith))
  exact smul_ne_zero hpos.ne' hv

end LogPowerAndWitnesses

end MeasureTheory
