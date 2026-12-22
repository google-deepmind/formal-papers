module

public import PaperLib.Analysis.SpecialFunctions.HadamardFractional

import PaperLib.Analysis.FractionalCalculus.CaputoInversion

/-!
# Higher-Order Hadamard Fractional Derivatives, Semigroup Law, and Inversion

Develops higher-order left-sided Hadamard fractional derivatives on real Banach spaces via the
iterated scale-invariant differential operator $\delta = x \frac{\mathrm{d}}{\mathrm{d}x}$ and
the unital Hadamard fractional integral, establishing the logarithmic-exponential bridge to
Riemann–Liouville fractional derivatives, monotonicity of the Hadamard integral, the $L^1$ and
continuous Hadamard fractional semigroup laws, Euler Beta logarithmic-power evaluation and kernel
annihilation, right-inversion on $C((a, b)) \cap L^1_{\mathrm{loc}}([a, b))$ and $C([a, b])$,
explicit general solutions of the linear Hadamard fractional differential equation
${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma x + y = 0$, and general-order and order-$(1, 2]$
left-inversion and kernel characterizations.

## Main definitions

- `PaperLib.MeasureTheory.iteratedDeltaDeriv`: $n$-fold iterate of the Euler logarithmic
  differential operator $\delta = x \frac{\mathrm{d}}{\mathrm{d}x}$.
- `PaperLib.MeasureTheory.hadamardIntegralUnital`: unital left-sided Hadamard fractional integral
  (identity at order $0$, `MeasureTheory.hadamardIntegral` otherwise).
- `PaperLib.MeasureTheory.hadamardDeriv`: higher-order left-sided Hadamard fractional derivative
  of order $\sigma \ge 0$ anchored at $a$.

## Main results

- `PaperLib.MeasureTheory.hadamardIntegral_nonneg`,
  `PaperLib.MeasureTheory.hadamardIntegral_mono_on`: positivity and monotonicity of the left-sided
  Hadamard fractional integral on real-valued functions.
- `PaperLib.MeasureTheory.iteratedDeltaDeriv_exp`,
  `PaperLib.MeasureTheory.iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp`,
  `PaperLib.MeasureTheory.iteratedDeltaDeriv_comp_log`,
  `PaperLib.MeasureTheory.hadamardDeriv_eq_iteratedDeltaDeriv_hadamardIntegral`,
  `PaperLib.MeasureTheory.hadamardDeriv_eq_riemannLiouvilleDerivOrder`,
  `PaperLib.MeasureTheory.hadamardDeriv_natCast`: logarithmic-exponential bridges to ordinary and
  Riemann–Liouville derivatives.
- `PaperLib.MeasureTheory.hadamardIntegral_hadamardIntegral_of_integrableOn`,
  `PaperLib.MeasureTheory.hadamardIntegral_hadamardIntegral`,
  `PaperLib.MeasureTheory.continuousOn_hadamardIntegral`: $L^1$ and continuous Hadamard semigroup
  laws and continuity on compact intervals.
- `PaperLib.MeasureTheory.hadamardIntegral_log_div_rpow`,
  `PaperLib.MeasureTheory.hadamardDeriv_log_div_rpow_eq_zero`,
  `PaperLib.MeasureTheory.hadamardDeriv_hadamardIntegral_of_continuousOn_Ioo`,
  `PaperLib.MeasureTheory.hadamardDeriv_hadamardIntegral`: logarithmic power rule, kernel
  annihilation, and right-inversion.
- `PaperLib.MeasureTheory.hadamardDeriv_add_eq_zero_of_eq_sum_sub_hadamardIntegral`,
  `PaperLib.MeasureTheory.hadamardIntegral_hadamardDeriv_eq_add_sum`,
  `PaperLib.MeasureTheory.hadamardDeriv_eq_zero_iff_sum`,
  `PaperLib.MeasureTheory.hadamardDeriv_order_two_representation`: explicit linear Hadamard
  fractional differential equation solutions, general-order and order-$(1, 2]$ left-inversion, and
  kernel characterization.

## References

- A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional
  Differential Equations*, North-Holland Mathematics Studies 204, Elsevier, Amsterdam, 2006,
  `doi:10.1016/s0304-0208(06)x8001-5`.
- P. L. Butzer, A. A. Kilbas, and J. J. Trujillo, *Fractional calculus in the Mellin setting and
  Hadamard-type fractional integrals*, J. Math. Anal. Appl. 269 (2002), 1–27,
  `doi:10.1016/s0022-247x(02)00001-x`.
- P. L. Butzer, A. A. Kilbas, and J. J. Trujillo, *Mellin transform analysis and integration by
  parts for Hadamard-type fractional integrals*, J. Math. Anal. Appl. 270 (2002), 1–15,
  `doi:10.1016/s0022-247x(02)00066-5`.
- A. Erdélyi, *On fractional integration and its application to the theory of Hankel transforms*,
  Q. J. Math. os-11 (1940), 293–303, `doi:10.1093/qmath/os-11.1.293`.
- B. Ahmad, A. Alsaedi, S. K. Ntouyas, and J. Tariboon, *Hadamard-Type Fractional Differential
  Equations, Inclusions and Inequalities*, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-52141-1`.
- I. Podlubny, *Fractional Differential Equations*, Academic Press, San Diego, 1999,
  `doi:10.1016/s0076-5392(99)x8001-5`.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete 63, Springer, Cham, 2016,
  `doi:10.1007/978-3-319-48520-1`.
* Zaid Laadjal, Nacer Adjeroud, *Sharp estimates for the unique solution of the Hadamard-type
  two-point fractional boundary value problems*, arXiv:2008.05301 (2020) (source licensed under
  CC BY 4.0).

## Tags

fractional calculus, Hadamard fractional derivative, Hadamard fractional integral, Euler
logarithmic derivative, semigroup law, fractional differential equation
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace PaperLib.MeasureTheory

/-! ### Definitions, Basic Algebraic API, and Order Properties -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- $n$-fold iterate of the scale-invariant differential operator
$\delta = x \frac{\mathrm{d}}{\mathrm{d}x}$ applied to $f : \mathbb{R} \to E$ at $x$. -/
noncomputable def iteratedDeltaDeriv (n : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  ((fun (g : ℝ → E) (t : ℝ) ↦ t • deriv g t)^[n] f) x

/-- Definitional unfolding of `PaperLib.MeasureTheory.iteratedDeltaDeriv`. -/
lemma iteratedDeltaDeriv_def (n : ℕ) (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv n f x = ((fun (g : ℝ → E) (t : ℝ) ↦ t • deriv g t)^[n] f) x := by rfl

/-- Order-zero $\delta$-derivative is the identity. -/
@[simp, grind =] theorem iteratedDeltaDeriv_zero (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv 0 f x = f x := by rfl

/-- Step recurrence for `PaperLib.MeasureTheory.iteratedDeltaDeriv`. -/
theorem iteratedDeltaDeriv_succ (n : ℕ) (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv (n + 1) f x = x • deriv (iteratedDeltaDeriv n f) x := by
  rw [iteratedDeltaDeriv_def, Function.iterate_succ_apply']
  rfl

/-- First-order $\delta$-derivative is $x \cdot f'(x)$. -/
@[simp, grind =] theorem iteratedDeltaDeriv_one (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv 1 f x = x • deriv f x := by
  rw [iteratedDeltaDeriv_succ, show iteratedDeltaDeriv 0 f = f from funext fun _ ↦ rfl]

/-- Unital left-sided Hadamard fractional integral: equals $f(x)$ when $\sigma = 0$ and
`hadamardIntegral σ a f x` otherwise. -/
noncomputable def hadamardIntegralUnital (σ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if σ = 0 then f x else hadamardIntegral σ a f x

/-- Definitional unfolding of `PaperLib.MeasureTheory.hadamardIntegralUnital`. -/
lemma hadamardIntegralUnital_def (σ a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralUnital σ a f x = if σ = 0 then f x else hadamardIntegral σ a f x := by rfl

/-- Order-zero unital Hadamard integral is the identity. -/
@[simp, grind =] theorem hadamardIntegralUnital_zero (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralUnital 0 a f x = f x := by
  simp [hadamardIntegralUnital_def]

/-- For $\sigma \neq 0$, `hadamardIntegralUnital` agrees with `hadamardIntegral`. -/
theorem hadamardIntegralUnital_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardIntegralUnital σ a f x = hadamardIntegral σ a f x := by
  simp [hadamardIntegralUnital_def, hσ]

/-- Left-sided Hadamard fractional derivative of order $\sigma \ge 0$ anchored at $a$:
$({}^{\mathcal{H}}\mathfrak{D}_{a^+}^0 f)(x) = f(x)$, and for $\sigma > 0$ with
$n = \lceil \sigma \rceil_+$,
$({}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma f)(x) =
\delta^n (J_{a^+}^{n - \sigma} f)(x)$. -/
noncomputable def hadamardDeriv (σ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if σ = 0 then f x
  else iteratedDeltaDeriv (Nat.ceil σ)
    (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a f) x

/-- Definitional unfolding of `PaperLib.MeasureTheory.hadamardDeriv`. -/
lemma hadamardDeriv_def (σ a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardDeriv σ a f x =
      if σ = 0 then f x
      else iteratedDeltaDeriv (Nat.ceil σ)
        (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a f) x := by rfl

/-- Order-zero Hadamard derivative is the identity. -/
@[simp, grind =] theorem hadamardDeriv_zero (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardDeriv 0 a f x = f x := by
  simp [hadamardDeriv_def]

/-- Integer-order Hadamard derivative agrees with `iteratedDeltaDeriv`. -/
@[simp, grind =] theorem hadamardDeriv_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardDeriv (n : ℝ) a f x = iteratedDeltaDeriv n f x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn'), Nat.ceil_natCast, sub_self]
    have hfun : hadamardIntegralUnital 0 a f = f := funext fun t ↦ hadamardIntegralUnital_zero a f t
    rw [hfun]

/-- For $n \ge 1$ and $n - 1 < \sigma < n$, `hadamardDeriv` agrees with
$\delta^n (J_{a^+}^{n - \sigma} f)(x)$. -/
theorem hadamardDeriv_eq_iteratedDeltaDeriv_hadamardIntegral {n : ℕ} {σ a x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hσ1 : (n : ℝ) - 1 < σ) (hσ2 : σ < n) :
    hadamardDeriv σ a f x = iteratedDeltaDeriv n (hadamardIntegral ((n : ℝ) - σ) a f) x := by
  have hσ0 : 0 < σ := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hceil : Nat.ceil σ = n := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hn, Nat.cast_one]
    exact ⟨hσ1, hσ2.le⟩
  have hne : ((n : ℝ) - σ) ≠ 0 := sub_ne_zero.mpr hσ2.ne'
  rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ0.ne'), hceil]
  have hfun : hadamardIntegralUnital ((n : ℝ) - σ) a f = hadamardIntegral ((n : ℝ) - σ) a f :=
    funext fun t ↦ hadamardIntegralUnital_of_ne_zero hne a f t
  rw [hfun]

/-- For $\sigma > 0$ and $a > 0$, `hadamardIntegral` preserves nonnegativity of real-valued
functions on $(a, t)$. -/
theorem hadamardIntegral_nonneg {σ a t : ℝ} {f : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hf : ∀ τ ∈ Ioo a t, 0 ≤ f τ) :
    0 ≤ hadamardIntegral σ a f t := by
  rw [hadamardIntegral_def]
  refine setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := ha.trans hτ.1
  have hlog : 0 < Real.log (t / τ) := Real.log_pos ((one_lt_div hτ_pos).mpr hτ.2)
  have hfτ : 0 ≤ f τ := hf τ hτ
  rw [smul_eq_mul]
  positivity

/-- For $\sigma > 0$ and $a > 0$, `hadamardIntegral` is monotone on Hadamard-integrable
real-valued functions ordered pointwise on $(a, t)$. -/
theorem hadamardIntegral_mono_on {σ a t : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hf : HadamardIntegrable σ a f t)
    (hg : HadamardIntegrable σ a g t) (hfg : ∀ τ ∈ Ioo a t, f τ ≤ g τ) :
    hadamardIntegral σ a f t ≤ hadamardIntegral σ a g t := by
  rw [← sub_nonneg, ← hadamardIntegral_sub hg hf]
  exact hadamardIntegral_nonneg hσ ha fun τ hτ ↦ sub_nonneg.mpr (hfg τ hτ)

end Defs

/-! ### Logarithmic-Exponential Bridges -/

section LogBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mul_deriv_exp_eq_deriv_comp_exp (f : ℝ → E) (t : ℝ) :
    Real.exp t • deriv f (Real.exp t) = deriv (f ∘ Real.exp) t := by
  by_cases h : DifferentiableAt ℝ f (Real.exp t)
  · have hc : HasDerivAt (f ∘ Real.exp) (Real.exp t • deriv f (Real.exp t)) t :=
      h.hasDerivAt.scomp t (Real.hasDerivAt_exp t)
    exact hc.deriv.symm
  · have hc : ¬ DifferentiableAt ℝ (f ∘ Real.exp) t := by
      intro hcomp
      apply h
      have hlog : DifferentiableAt ℝ ((f ∘ Real.exp) ∘ Real.log) (Real.exp t) := by
        refine DifferentiableAt.comp (Real.exp t) ?_
          (Real.differentiableAt_log (Real.exp_pos t).ne')
        simpa [Real.log_exp] using hcomp
      refine hlog.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (Real.exp_pos t)] with y hy
      simp [Function.comp_apply, Real.exp_log hy]
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hc, smul_zero]

private lemma deriv_const_smul_uncond (c : ℝ) (g : ℝ → E) (x : ℝ) :
    deriv (c • g) x = c • deriv g x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [show (0 : ℝ) • g = fun _ ↦ (0 : E) from funext fun _ ↦ zero_smul ℝ _]
  · by_cases h : DifferentiableAt ℝ g x
    · exact (h.hasDerivAt.const_smul c).deriv
    · have h' : ¬ DifferentiableAt ℝ (c • g) x := by
        intro hcg
        apply h
        simpa [smul_smul, inv_mul_cancel₀ hc] using hcg.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', smul_zero]

/-- **Unconditional $\exp$-conjugation for $\delta^n$**: for every $n \in \mathbb{N}$,
$f : \mathbb{R} \to E$, and $t \in \mathbb{R}$,
$(\delta^n f)(e^t) = (f \circ \exp)^{(n)}(t)$. -/
theorem iteratedDeltaDeriv_exp (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedDeltaDeriv n f (Real.exp t) = iteratedDeriv n (f ∘ Real.exp) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeltaDeriv_succ, mul_deriv_exp_eq_deriv_comp_exp, iteratedDeriv_succ]
    have hfun : iteratedDeltaDeriv n f ∘ Real.exp = iteratedDeriv n (f ∘ Real.exp) :=
      funext ih
    rw [hfun]

/-- **Logarithmic-exponential bridge for $\delta^n$**: for $0 < x$,
$(\delta^n f)(x) = (f \circ \exp)^{(n)}(\log x)$. -/
theorem iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp (n : ℕ) (f : ℝ → E) {x : ℝ} (hx : 0 < x) :
    iteratedDeltaDeriv n f x = iteratedDeriv n (f ∘ Real.exp) (Real.log x) := by
  simpa [Real.exp_log hx] using iteratedDeltaDeriv_exp n f (Real.log x)

/-- **Unconditional $\log$-composition for $\delta^n$**: for every $n \in \mathbb{N}$,
$g : \mathbb{R} \to E$, and $x > 0$, $(\delta^n (g \circ \log))(x) = g^{(n)}(\log x)$. -/
theorem iteratedDeltaDeriv_comp_log (n : ℕ) (g : ℝ → E) {x : ℝ} (hx : 0 < x) :
    iteratedDeltaDeriv n (fun s ↦ g (Real.log s)) x = iteratedDeriv n g (Real.log x) := by
  have hfun : (fun s ↦ g (Real.log s)) ∘ Real.exp = g := funext fun u ↦ by
    simp [Function.comp_apply, Real.log_exp]
  rw [iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ hx, hfun]

/-- `iteratedDeltaDeriv` vanishes on the zero function. -/
@[simp, grind =] theorem iteratedDeltaDeriv_zero_fun (n : ℕ) (x : ℝ) :
    iteratedDeltaDeriv n (0 : ℝ → E) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeltaDeriv_succ, show iteratedDeltaDeriv n (0 : ℝ → E) = fun _ ↦ (0 : E) from
      funext ih, deriv_const', smul_zero]

/-- `iteratedDeltaDeriv` commutes with negation. -/
@[simp, grind =] theorem iteratedDeltaDeriv_neg (n : ℕ) (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv n (-f) x = -iteratedDeltaDeriv n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeltaDeriv_succ, iteratedDeltaDeriv_succ,
      show iteratedDeltaDeriv n (-f) = (-1 : ℝ) • iteratedDeltaDeriv n f from
        funext fun t ↦ by rw [ih t, Pi.smul_apply, neg_one_smul],
      deriv_const_smul_uncond, neg_one_smul, smul_neg]

/-- `iteratedDeltaDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem iteratedDeltaDeriv_smul (n : ℕ) (c : ℝ) (f : ℝ → E) (x : ℝ) :
    iteratedDeltaDeriv n (c • f) x = c • iteratedDeltaDeriv n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeltaDeriv_succ, iteratedDeltaDeriv_succ,
      show iteratedDeltaDeriv n (c • f) = c • iteratedDeltaDeriv n f from funext ih,
      deriv_const_smul_uncond, smul_comm]

/-- `iteratedDeltaDeriv` is local on open sets. -/
theorem iteratedDeltaDeriv_congr {n : ℕ} {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → E}
    (h : EqOn f g U) {x : ℝ} (hx : x ∈ U) :
    iteratedDeltaDeriv n f x = iteratedDeltaDeriv n g x := by
  induction n generalizing x with
  | zero => exact h hx
  | succ n ih =>
    rw [iteratedDeltaDeriv_succ, iteratedDeltaDeriv_succ]
    congr 1
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ih hy)

/-- **Logarithmic-exponential bridge for `hadamardDeriv`**: for $0 < \sigma < \lceil \sigma \rceil$
and $0 < a < x$, the Hadamard fractional derivative equals the Riemann--Liouville fractional
derivative of $f \circ \exp$ anchored at $\log a$ and evaluated at $\log x$. -/
theorem hadamardDeriv_eq_riemannLiouvilleDerivOrder {σ a x : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (hσ_lt : σ < (Nat.ceil σ : ℝ)) (ha : 0 < a) (hax : a < x) :
    hadamardDeriv σ a f x =
      riemannLiouvilleDerivOrder (Nat.ceil σ) σ (Real.log a) (f ∘ Real.exp) (Real.log x) := by
  have hx : 0 < x := ha.trans hax
  have hne : ((Nat.ceil σ : ℝ) - σ) ≠ 0 := sub_ne_zero.mpr hσ_lt.ne'
  rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ.ne'),
    iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp (Nat.ceil σ) _ hx,
    riemannLiouvilleDerivOrder_def]
  refine Filter.EventuallyEq.iteratedDeriv_eq (Nat.ceil σ) ?_
  filter_upwards [Ioi_mem_nhds (Real.log_lt_log ha hax)] with t ht
  have hat : a ≤ Real.exp t := by
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log ha] at hlt
    exact hlt.le
  simp only [Function.comp_apply, hadamardIntegralUnital_of_ne_zero hne,
    hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hat, Real.log_exp]

/-- `hadamardDeriv` vanishes on the zero function. -/
@[simp, grind =] theorem hadamardDeriv_zero_fun (σ a x : ℝ) :
    hadamardDeriv σ a (0 : ℝ → E) x = 0 := by
  rw [hadamardDeriv_def]
  split_ifs with hσ
  · rfl
  · have hfun : hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a (0 : ℝ → E) = 0 := by
      ext t; rw [hadamardIntegralUnital_def]; split_ifs <;> simp
    rw [hfun, iteratedDeltaDeriv_zero_fun]

/-- `hadamardDeriv` commutes with negation. -/
@[simp, grind =] theorem hadamardDeriv_neg (σ a : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardDeriv σ a (-f) x = -hadamardDeriv σ a f x := by
  rw [hadamardDeriv_def, hadamardDeriv_def]
  split_ifs with hσ
  · rfl
  · have hfun : hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a (-f) =
        -hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a f := by
      ext t
      simp only [hadamardIntegralUnital_def, Pi.neg_apply]
      split_ifs <;> simp
    rw [hfun, iteratedDeltaDeriv_neg]

/-- `hadamardDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem hadamardDeriv_smul (σ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    hadamardDeriv σ a (c • f) x = c • hadamardDeriv σ a f x := by
  rw [hadamardDeriv_def, hadamardDeriv_def]
  split_ifs with hσ
  · rfl
  · have hfun : hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a (c • f) =
        c • hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a f := by
      ext t
      simp only [hadamardIntegralUnital_def, Pi.smul_apply]
      split_ifs <;> simp
    rw [hfun, iteratedDeltaDeriv_smul]

/-- Locality of `hadamardDeriv` on $(a, b)$. -/
theorem hadamardDeriv_congr {σ a b x : ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    hadamardDeriv σ a f x = hadamardDeriv σ a g x := by
  rw [hadamardDeriv_def, hadamardDeriv_def]
  split_ifs with hσ
  · exact h hx
  · refine iteratedDeltaDeriv_congr isOpen_Ioo (fun y hy ↦ ?_) hx
    rw [hadamardIntegralUnital_def, hadamardIntegralUnital_def]
    split_ifs
    · exact h hy
    · exact hadamardIntegral_congr (h.mono (Ioo_subset_Ioo_right hy.2.le))

end LogBridge

/-! ### Semigroup Laws, Continuity, Power Rule, and Right-Inversion -/

section SemigroupAndRightInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exp_mem_Ioo_of_mem_Ioo_log {a b u : ℝ} (ha : 0 < a) (hab : a < b)
    (hu : u ∈ Ioo (Real.log a) (Real.log b)) : Real.exp u ∈ Ioo a b :=
  ⟨by simpa [Real.exp_log ha] using Real.exp_lt_exp.mpr hu.1,
    by simpa [Real.exp_log (ha.trans hab)] using Real.exp_lt_exp.mpr hu.2⟩

private lemma image_exp_Ioo_log' {a x : ℝ} (ha : 0 < a) (hax : a < x) :
    Real.exp '' Ioo (Real.log a) (Real.log x) = Ioo a x := by
  ext y
  simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨t, ht, hy⟩ ↦ hy ▸ exp_mem_Ioo_of_mem_Ioo_log ha hax ht,
    fun ⟨hy1, hy2⟩ ↦ ⟨Real.log y, ⟨Real.log_lt_log ha hy1, Real.log_lt_log (ha.trans hy1) hy2⟩,
      Real.exp_log (ha.trans hy1)⟩⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma continuousOn_comp_exp_log {a b : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (f ∘ Real.exp) (Icc (Real.log a) (Real.log b)) :=
  hf.comp Real.continuous_exp.continuousOn fun u hu ↦
    ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1,
      by simpa [Real.exp_log (ha.trans_le hab)] using Real.exp_le_exp.mpr hu.2⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma continuousOn_comp_exp_Ioo {a b : ℝ} {f : ℝ → E}
    (ha : 0 < a) (hab : a < b) (hf : ContinuousOn f (Ioo a b)) :
    ContinuousOn (f ∘ Real.exp) (Ioo (Real.log a) (Real.log b)) :=
  hf.comp Real.continuous_exp.continuousOn fun _ hu ↦ exp_mem_Ioo_of_mem_Ioo_log ha hab hu

omit [CompleteSpace E] in
private lemma riemannLiouvilleIntegral_hadamardIntegral_comp_exp (α β : ℝ) {a t : ℝ} (ha : 0 < a)
    (f : ℝ → E) :
    riemannLiouvilleIntegral α (Real.log a) (hadamardIntegral β a f ∘ Real.exp) t =
      riemannLiouvilleIntegral α (Real.log a)
        (riemannLiouvilleIntegral β (Real.log a) (f ∘ Real.exp)) t := by
  refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
  have hau : a ≤ Real.exp u := by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1.le
  simp only [Function.comp_apply, hadamardIntegral_eq_riemannLiouvilleIntegral β ha hau,
    Real.log_exp]

/-- **$L^1$ Hadamard fractional semigroup law** in the non-singular regime $\alpha + \beta \ge 1$:
for $\alpha, \beta > 0$ with $\alpha + \beta \ge 1$, $0 < a \le x$, and $s \mapsto s^{-1} f(s)$
integrable on $(a, x)$, $(J_{a^+}^\alpha (J_{a^+}^\beta f))(x) = (J_{a^+}^{\alpha+\beta} f)(x)$. -/
theorem hadamardIntegral_hadamardIntegral_of_integrableOn {α β a x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β) (ha : 0 < a) (hax : a ≤ x)
    (hf : IntegrableOn (fun s : ℝ ↦ s⁻¹ • f s) (Ioo a x)) :
    hadamardIntegral α a (hadamardIntegral β a f) x = hadamardIntegral (α + β) a f x := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · rw [hadamardIntegral_eq_riemannLiouvilleIntegral α ha hlt.le,
      hadamardIntegral_eq_riemannLiouvilleIntegral (α + β) ha hlt.le,
      riemannLiouvilleIntegral_hadamardIntegral_comp_exp α β ha f]
    have hf_exp : IntegrableOn (f ∘ Real.exp) (Ioo (Real.log a) (Real.log x)) := by
      rw [← image_exp_Ioo_log' ha hlt,
        integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn] at hf
      refine hf.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      have hexp : 0 < Real.exp u := Real.exp_pos u
      dsimp only
      rw [abs_of_pos hexp, smul_smul, mul_inv_cancel₀ hexp.ne', one_smul, Function.comp_apply]
    exact riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ h1
      (Real.log_le_log ha hlt.le) hf_exp

/-- **Continuous Hadamard fractional semigroup law**: for $\alpha, \beta > 0$, $0 < a \le x$, and
$f$ continuous on $[a, x]$,
$(J_{a^+}^\alpha (J_{a^+}^\beta f))(x) = (J_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem hadamardIntegral_hadamardIntegral {α β a x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hax : a ≤ x) (hf : ContinuousOn f (Icc a x)) :
    hadamardIntegral α a (hadamardIntegral β a f) x = hadamardIntegral (α + β) a f x := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · rw [hadamardIntegral_eq_riemannLiouvilleIntegral α ha hlt.le,
      hadamardIntegral_eq_riemannLiouvilleIntegral (α + β) ha hlt.le,
      riemannLiouvilleIntegral_hadamardIntegral_comp_exp α β ha f]
    exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ
      (continuousOn_comp_exp_log ha hlt.le hf) ⟨Real.log_le_log ha hlt.le, le_rfl⟩

omit [CompleteSpace E] in
/-- Continuity of $x \mapsto (J_{a^+}^\alpha f)(x)$ on $[a, b]$ for $\alpha > 0$, $0 < a \le b$,
and $f$ continuous on $[a, b]$. -/
theorem continuousOn_hadamardIntegral {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (hadamardIntegral α a f) (Icc a b) := by
  have hrl := continuousOn_riemannLiouvilleIntegral hα (Real.log_le_log ha hab)
    (continuousOn_comp_exp_log ha hab hf)
  have hlog : ContinuousOn Real.log (Icc a b) :=
    fun x hx ↦ (Real.continuousAt_log (ha.trans_le hx.1).ne').continuousWithinAt
  refine (hrl.comp hlog fun x hx ↦ ⟨Real.log_le_log ha hx.1,
    Real.log_le_log (ha.trans_le hx.1) hx.2⟩).congr fun x hx ↦ ?_
  exact hadamardIntegral_eq_riemannLiouvilleIntegral α ha hx.1 f

/-- **Euler Beta logarithmic power rule**: for $\alpha > 0$, $\beta > -1$, and $0 < a < x$,
$(J_{a^+}^\alpha (s \mapsto (\log(s / a))^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (\log(x / a))^{\alpha + \beta}$. -/
theorem hadamardIntegral_log_div_rpow {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (ha : 0 < a) (hax : a < x) :
    hadamardIntegral α a (fun s : ℝ ↦ (Real.log (s / a)) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (Real.log (x / a)) ^ (α + β) := by
  rw [hadamardIntegral_eq_riemannLiouvilleIntegral α ha hax.le]
  have hcongr : riemannLiouvilleIntegral α (Real.log a)
      ((fun s : ℝ ↦ (Real.log (s / a)) ^ β) ∘ Real.exp) (Real.log x) =
      riemannLiouvilleIntegral α (Real.log a)
        (fun u : ℝ ↦ (u - Real.log a) ^ β) (Real.log x) := by
    refine riemannLiouvilleIntegral_congr fun u _ ↦ ?_
    simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
  rw [hcongr, riemannLiouvilleIntegral_sub_rpow hα hβ (Real.log_lt_log ha hax),
    Real.log_div (ha.trans hax).ne' ha.ne']

/-- **Kernel annihilation for Hadamard derivatives**: for $\sigma > 0$,
$1 \le i \le \lceil \sigma \rceil_+$, and $0 < a < x$,
${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma (s \mapsto (\log(s / a))^{\sigma - i})(x) = 0$. -/
theorem hadamardDeriv_log_div_rpow_eq_zero {σ a x : ℝ} {i : ℕ}
    (hσ : 0 < σ) (hi1 : 1 ≤ i) (hi2 : i ≤ Nat.ceil σ) (ha : 0 < a) (hax : a < x) :
    hadamardDeriv σ a (fun s : ℝ ↦ (Real.log (s / a)) ^ (σ - (i : ℝ))) x = 0 := by
  have hx : 0 < x := ha.trans hax
  have hceil_pos : 0 < Nat.ceil σ := Nat.ceil_pos.mpr hσ
  have hlo : (Nat.ceil σ : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff hceil_pos.ne').mp rfl).1
    rw [Nat.cast_sub hceil_pos, Nat.cast_one] at h
    exact h
  have hle : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
  rcases hle.eq_or_lt with hEq | hlt
  · rw [hEq, hadamardDeriv_natCast,
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp (Nat.ceil σ) _ hx]
    have hfun : ((fun s : ℝ ↦ (Real.log (s / a)) ^ ((Nat.ceil σ : ℝ) - (i : ℝ))) ∘ Real.exp) =
        fun u : ℝ ↦ (u - Real.log a) ^ ((Nat.ceil σ - i : ℕ) : ℝ) := by
      ext u
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      rw [Nat.cast_sub hi2]
    rw [hfun, iteratedDeriv_sub_rpow (Nat.ceil σ) ((Nat.ceil σ - i : ℕ) : ℝ)
      (Real.log_lt_log ha hax),
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _), zero_mul]
  · rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder hσ hlt ha hax]
    have hcongr : riemannLiouvilleDerivOrder (Nat.ceil σ) σ (Real.log a)
        ((fun s : ℝ ↦ (Real.log (s / a)) ^ (σ - (i : ℝ))) ∘ Real.exp) (Real.log x) =
        riemannLiouvilleDerivOrder (Nat.ceil σ) σ (Real.log a)
          (fun u : ℝ ↦ (u - Real.log a) ^ (σ - (((i - 1 : ℕ) : ℝ) + 1))) (Real.log x) := by
      refine riemannLiouvilleDerivOrder_congr (a := Real.log a) (b := Real.log x + 1)
        ⟨Real.log_lt_log ha hax, by linarith⟩ fun u _ ↦ ?_
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      congr 1; rw [Nat.cast_sub hi1, Nat.cast_one]; ring
    rw [hcongr]
    refine riemannLiouvilleDerivOrder_sub_rpow_eq_zero (m := i - 1) (by omega) ?_ hlt
      (Real.log_lt_log ha hax)
    have hi_le : (i : ℝ) ≤ (Nat.ceil σ : ℝ) := Nat.cast_le.mpr hi2
    rw [Nat.cast_sub hi1, Nat.cast_one]; linarith

omit [CompleteSpace E] in
private lemma integrableOn_comp_exp_Ioo_log {a s : ℝ} {y : ℝ → E}
    (ha : 0 < a) (has : a < s) (hy : IntegrableOn y (Ioo a s)) :
    IntegrableOn (y ∘ Real.exp) (Ioo (Real.log a) (Real.log s)) := by
  rw [← image_exp_Ioo_log' ha has, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn] at hy
  have hmeas_y : AEStronglyMeasurable (y ∘ Real.exp)
      (volume.restrict (Ioo (Real.log a) (Real.log s))) := by
    refine ((measurable_id.neg.exp.aestronglyMeasurable).smul hy.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    change Real.exp (-u) • (|Real.exp u| • y (Real.exp u)) = y (Real.exp u)
    rw [smul_smul, abs_of_pos hexp_pos, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  refine (hy.norm.const_mul a⁻¹).mono' hmeas_y ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have ha_le : a ≤ Real.exp u := by
    simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp_pos, Function.comp_apply]
  calc ‖y (Real.exp u)‖ = a⁻¹ * (a * ‖y (Real.exp u)‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ a⁻¹ * (Real.exp u * ‖y (Real.exp u)‖) := by gcongr
    _ = a⁻¹ * (|Real.exp u| * ‖y (Real.exp u)‖) := by rw [abs_of_pos hexp_pos]

omit [CompleteSpace E] in
private lemma integrableOn_comp_exp_Ioo {a b : ℝ} {y : ℝ → E} (ha : 0 < a) (hab : a < b)
    (hy_int : ∀ s ∈ Ioo a b, IntegrableOn y (Ioo a s)) :
    ∀ R ∈ Ioo (Real.log a) (Real.log b), IntegrableOn (y ∘ Real.exp) (Ioo (Real.log a) R) := by
  intro R hR
  have hmem := exp_mem_Ioo_of_mem_Ioo_log ha hab hR
  simpa [Real.log_exp] using integrableOn_comp_exp_Ioo_log ha hmem.1 (hy_int _ hmem)

private lemma hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn_Ioo {A B R : ℝ} {Y : ℝ → E}
    (hy_cont : ContinuousOn Y (Ioo A B)) (hy_int : ∀ r ∈ Ioo A B, IntegrableOn Y (Ioo A r))
    (hR : R ∈ Ioo A B) :
    HasDerivAt (riemannLiouvilleIntegral 1 A Y) (Y R) R := by
  let A' : ℝ := (A + R) / 2; let R' : ℝ := (R + B) / 2
  have hAA' : A < A' := by dsimp only [A']; linarith [hR.1]
  have hA'R : A' < R := by dsimp only [A']; linarith [hR.1]
  have hRR' : R < R' := by dsimp only [R']; linarith [hR.2]
  have hR'B : R' < B := by dsimp only [R']; linarith [hR.2]
  let clamp : ℝ → ℝ := fun u ↦ max A' (min R' u)
  have hmem : ∀ u, clamp u ∈ Icc A' R' := fun u ↦
    ⟨le_max_left _ _, max_le (hA'R.le.trans hRR'.le) (min_le_left _ _)⟩
  let Yext : ℝ → E := fun u ↦ Y (clamp u)
  have hYext_cont : Continuous Yext :=
    (hy_cont.mono fun _ (hu : _ ∈ Icc A' R') ↦
      ⟨hAA'.trans_le hu.1, hu.2.trans_lt hR'B⟩).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hYext_eq : EqOn Yext Y (Icc A' R') := fun u hu ↦ by
    simp [Yext, clamp, min_eq_right hu.2, max_eq_right hu.1]
  have hderiv : HasDerivAt
      (fun r ↦ (∫ u in Ioo A A', Y u) + ∫ u in A'..r, Yext u) (Yext R) R :=
    (intervalIntegral.integral_hasDerivAt_right (hYext_cont.intervalIntegrable A' R)
      hYext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hYext_cont.continuousAt).const_add _
  rw [hYext_eq ⟨hA'R.le, hRR'.le⟩] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hA'R hRR'] with r hr
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hr.1.le,
    integral_Ioc_eq_integral_Ioo]
  have hr_mem : r ∈ Ioo A B := ⟨hAA'.trans hr.1, hr.2.trans hR'B⟩
  have hdisj : Disjoint (Ioo A A') (Ico A' r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [← Ioo_union_Ico_eq_Ioo hAA' hr.1.le, setIntegral_union hdisj measurableSet_Ico
    ((hy_int r hr_mem).mono_set (Ioo_subset_Ioo_right hr.1.le))
    ((hy_int r hr_mem).mono_set (Ico_subset_Ioo_left hAA')), integral_Ico_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
    (hYext_eq ⟨hu.1.le, hu.2.le.trans hr.2.le⟩).symm

omit [CompleteSpace E] in
private lemma integrableOn_riemannLiouvilleIntegral_nat_of_integrableOn (m : ℕ) {A B r : ℝ}
    {Y : ℝ → E} (hF_cont : ContinuousOn (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A Y) (Ioo A B))
    (hr : r ∈ Ioo A B) (hY : IntegrableOn Y (Ioo A r)) :
    IntegrableOn (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A Y) (Ioo A r) := by
  have hAr : 0 ≤ r - A := sub_nonneg.mpr hr.1.le
  let M : ℝ := ((r - A) ^ m / (m.factorial : ℝ)) * ∫ u in Ioo A r, ‖Y u‖
  refine (integrableOn_const (C := M) (hs := measure_Ioo_lt_top.ne)).mono'
    ((hF_cont.mono (Ioo_subset_Ioo_right hr.2.le)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [riemannLiouvilleIntegral_def]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hG : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hnorm_le : ‖∫ u in Ioo A s,
        ((s - u) ^ (((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma ((m + 1 : ℕ) : ℝ)) • Y u‖ ≤
      ∫ u in Ioo A s, ((r - A) ^ m / (m.factorial : ℝ)) * ‖Y u‖ := by
    refine norm_integral_le_of_norm_le
      (((hY.mono_set (Ioo_subset_Ioo_right hs.2.le)).norm).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2.le
    rw [hG, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hsu m) hfac.le)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsu (by linarith [hu.1, hs.2]) m) hfac.le)
      (norm_nonneg _)
  refine hnorm_le.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hY.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right hs.2.le)))
    (div_nonneg (pow_nonneg hAr m) hfac.le)

private lemma contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat_of_continuousOn_Ioo :
    ∀ (m : ℕ) {A B : ℝ} {Y : ℝ → E}, ContinuousOn Y (Ioo A B) →
      (∀ r ∈ Ioo A B, IntegrableOn Y (Ioo A r)) →
      ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A Y) (Ioo A B) ∧
      ∀ R ∈ Ioo A B,
        iteratedDeriv (m + 1) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A Y) R = Y R
  | 0, A, B, Y, hY_cont, hY_int => by
    have hd : ∀ r ∈ Ioo A B, HasDerivAt (riemannLiouvilleIntegral 1 A Y) (Y r) r :=
      fun _ hr ↦ hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn_Ioo hY_cont hY_int hr
    have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞)
        (riemannLiouvilleIntegral 1 A Y) (Ioo A B) := by
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
        by rw [Nat.cast_zero, contDiffOn_zero]; exact hY_cont.congr fun r hr ↦ (hd r hr).deriv⟩
    exact ⟨by simpa using hcd, fun R hR ↦ by simpa [iteratedDeriv_one] using (hd R hR).deriv⟩
  | m + 1, A, B, Y, hY_cont, hY_int => by
    obtain ⟨hcd_prev, hder_prev⟩ :=
      contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat_of_continuousOn_Ioo
        m hY_cont hY_int
    set F : ℝ → E := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A Y
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hF_int : ∀ r ∈ Ioo A B, IntegrableOn F (Ioo A r) := fun r hr ↦
      integrableOn_riemannLiouvilleIntegral_nat_of_integrableOn m hcd_prev.continuousOn hr
        (hY_int r hr)
    have hhd : ∀ r ∈ Ioo A B,
        HasDerivAt (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) A Y) (F r) r := fun r hr ↦ by
      refine (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn_Ioo
        hcd_prev.continuousOn hF_int hr).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      rw [show ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn one_pos hm1
          (by linarith) hs.1.le (hY_int s hs)]
    have hcd : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
        (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) A Y) (Ioo A B) := by
      rw [show ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun r hr ↦ (hhd r hr).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, hcd_prev.congr fun r hr ↦ (hhd r hr).deriv⟩
    refine ⟨hcd, fun R hR ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hev : deriv (riemannLiouvilleIntegral ((m + 2 : ℕ) : ℝ) A Y) =ᶠ[𝓝 R] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hR] with r hr using (hhd r hr).deriv
    rw [hev.iteratedDeriv_eq (m + 1), hder_prev R hR]

/-- **Right-inversion for Hadamard fractional calculus on $(a, b)$**: for $\sigma > 0$,
$0 < a < b$, $f : \mathbb{R} \to E$ continuous on $(a, b)$ and integrable on $(a, s)$ for every
$s \in (a, b)$, and $x \in (a, b)$,
$({}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma (J_{a^+}^\sigma f))(x) = f(x)$. -/
theorem hadamardDeriv_hadamardIntegral_of_continuousOn_Ioo {σ a b x : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hx : x ∈ Ioo a b) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : ∀ s ∈ Ioo a b, IntegrableOn f (Ioo a s)) :
    hadamardDeriv σ a (hadamardIntegral σ a f) x = f x := by
  have hab : a < b := hx.1.trans hx.2
  set n : ℕ := Nat.ceil σ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hσ).ne'
  have hY_cont := continuousOn_comp_exp_Ioo ha hab hf_cont
  have hY_int := integrableOn_comp_exp_Ioo ha hab hf_int
  have hlogx : Real.log x ∈ Ioo (Real.log a) (Real.log b) :=
    ⟨Real.log_lt_log ha hx.1, Real.log_lt_log (ha.trans hx.1) hx.2⟩
  have hiter_n : iteratedDeriv n (riemannLiouvilleIntegral (n : ℝ) (Real.log a) (f ∘ Real.exp))
      (Real.log x) = f x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [hm]
    simpa [Real.exp_log (ha.trans hx.1)] using
      (contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat_of_continuousOn_Ioo
        m hY_cont hY_int).2 (Real.log x) hlogx
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  rcases hle.eq_or_lt with hEq | hlt
  · rw [hEq, hadamardDeriv_natCast,
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ (ha.trans hx.1)]
    have hev : (hadamardIntegral (n : ℝ) a f ∘ Real.exp) =ᶠ[𝓝 (Real.log x)]
        riemannLiouvilleIntegral (n : ℝ) (Real.log a) (f ∘ Real.exp) := by
      filter_upwards [Ioo_mem_nhds hlogx.1 hlogx.2] with t ht
      have hat : a ≤ Real.exp t := (exp_mem_Ioo_of_mem_Ioo_log ha hab ht).1.le
      simp only [Function.comp_apply, hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hat,
        Real.log_exp]
    rw [hev.iteratedDeriv_eq n, hiter_n]
  · rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ.ne'),
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ (ha.trans hx.1)]
    have hev : (hadamardIntegralUnital ((n : ℝ) - σ) a (hadamardIntegral σ a f) ∘ Real.exp)
        =ᶠ[𝓝 (Real.log x)] riemannLiouvilleIntegral (n : ℝ) (Real.log a) (f ∘ Real.exp) := by
      filter_upwards [Ioo_mem_nhds hlogx.1 hlogx.2] with t ht
      have hat : a ≤ Real.exp t := (exp_mem_Ioo_of_mem_Ioo_log ha hab ht).1.le
      simp only [Function.comp_apply, hadamardIntegralUnital_of_ne_zero (sub_ne_zero.mpr hlt.ne')]
      rw [hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hat, Real.log_exp,
        riemannLiouvilleIntegral_hadamardIntegral_comp_exp _ _ ha f,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn (sub_pos.mpr hlt) hσ
          (by rw [sub_add_cancel]; exact_mod_cast hn) ht.1.le (hY_int t ht), sub_add_cancel]
    rw [hev.iteratedDeriv_eq n, hiter_n]

/-- **Right-inversion for Hadamard fractional calculus on $[a, b]$**: for $\sigma > 0$, $0 < a < b$,
$f \in C([a, b]; E)$, and $x \in (a, b)$,
$({}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma (J_{a^+}^\sigma f))(x) = f(x)$. -/
theorem hadamardDeriv_hadamardIntegral {σ a b x : ℝ} {f : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Icc a b)) :
    hadamardDeriv σ a (hadamardIntegral σ a f) x = f x :=
  hadamardDeriv_hadamardIntegral_of_continuousOn_Ioo hσ ha hx (hf.mono Ioo_subset_Icc_self)
    fun _ hs ↦ ((hf.mono (Icc_subset_Icc_right hs.2.le)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self

omit [CompleteSpace E] in
private lemma riemannLiouvilleIntegrable_riemannLiouvilleIntegral_of_integrableOn
    {α β A R : ℝ} {Y : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β)
    (hY : IntegrableOn Y (Ioo A R)) :
    RiemannLiouvilleIntegrable α A (riemannLiouvilleIntegral β A Y) R := by
  let μ : Measure ℝ := volume.restrict (Ioo A R)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let Φ (s u : ℝ) : ℝ :=
    ((R - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)
  let K : ℝ × ℝ → E := S.indicator fun p ↦ Φ p.1 p.2 • Y p.2
  have hGβ := Real.Gamma_pos_of_pos hβ
  have hGαβ := Real.Gamma_pos_of_pos (by linarith : 0 < α + β)
  have hres_left {u : ℝ} (hu : u ∈ Ioo A R) : μ.restrict (Ioo u R) = volume.restrict (Ioo u R) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
    (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
      (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.smul
      hY.aestronglyMeasurable.comp_snd)
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_u : ∀ u ∈ Ioo A R, ∀ s ∈ Ioo A R,
      K (s, u) = (Ioo u R).indicator (fun s ↦ Φ s u • Y u) s := fun u _ s hs ↦ by
    by_cases hus : u < s <;> simp [K, S, hus, indicator_of_mem, hs.2]
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hY.norm.const_mul
        ((R - A) ^ (α + β - 1) / Real.Gamma (α + β))).mono'
      hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hphi_int : IntegrableOn (fun s ↦ Φ s u) (Ioo u R) := by
        have hr := riemannLiouvilleIntegrable_sub_rpow hα (by linarith : -1 < β - 1) u R
        rw [riemannLiouvilleIntegrable_iff] at hr
        exact IntegrableOn.congr_fun (hr.div_const (Real.Gamma β))
          (fun s _ ↦ by dsimp only [Φ]; rw [smul_eq_mul]; ring) measurableSet_Ioo
      refine Integrable.congr (by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres_left hu]
        exact hphi_int.smul_const (Y u)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hK_u u hu s hs).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hinner : ∫ s in Ioo u R, Φ s u = (R - u) ^ (α + β - 1) / Real.Gamma (α + β) := by
        have hpull : ∫ s in Ioo u R, Φ s u =
            (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α u (fun s ↦ (s - u) ^ (β - 1)) R := by
          rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            dsimp only [Φ]; rw [smul_eq_mul]; ring
        rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hu.2,
          show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
          show α + (β - 1) = α + β - 1 by ring]
        field_simp [hGβ.ne']
      have hae : ∫ s, ‖K (s, u)‖ ∂μ = ∫ s, (Ioo u R).indicator (fun s ↦ Φ s u * ‖Y u‖) s ∂μ :=
        integral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [hK_u u hu s hs]
          by_cases hmem : s ∈ Ioo u R
          · rw [indicator_of_mem hmem, indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by
                have := sub_nonneg.mpr hmem.2.le; have := sub_nonneg.mpr hmem.1.le
                dsimp only [Φ]; positivity)]
          · simp [hmem]
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
        integral_indicator measurableSet_Ioo, hres_left hu, integral_mul_const, hinner]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) (by linarith)) hGαβ.le)
        (norm_nonneg _)
  have hK_prod := (integrable_prod_iff hK_meas).mp hK_swap.swap
  have hslice_eq : ∀ s ∈ Ioo A R,
      ((R - s) ^ (α - 1) / Real.Gamma α) • riemannLiouvilleIntegral β A Y s =
        ∫ u, K (s, u) ∂μ := fun s hs ↦ by
    have hslice : ∫ u, K (s, u) ∂μ = ∫ u, (Ioo A s).indicator
        (fun u ↦ ((R - s) ^ (α - 1) / Real.Gamma α) •
          (((s - u) ^ (β - 1) / Real.Gamma β) • Y u)) u ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hus : u < s <;> simp [K, S, Φ, hus, hu.1, smul_smul]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
      integral_smul, riemannLiouvilleIntegral_def]
  rw [riemannLiouvilleIntegrable_iff]
  refine hK_prod.2.mono' (hK_meas.integral_prod_right'.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hslice_eq s hs).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hslice_eq s hs]; exact norm_integral_le_integral_norm _

omit [CompleteSpace E] in
private lemma hadamardIntegral_finset_sum {ι : Type*} (s : Finset ι) {ν a r : ℝ}
    {φ : ι → ℝ → E} (hφ : ∀ i ∈ s, HadamardIntegrable ν a (φ i) r) :
    HadamardIntegrable ν a (∑ i ∈ s, φ i) r ∧
      hadamardIntegral ν a (∑ i ∈ s, φ i) r = ∑ i ∈ s, hadamardIntegral ν a (φ i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s' hi ih =>
    obtain ⟨hint_s', heq_s'⟩ := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hint_i := hφ i (Finset.mem_insert_self i s')
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hint_i.add hint_s', by rw [hadamardIntegral_add hint_i hint_s', heq_s']⟩

/-- **Explicit general solution of the linear Hadamard fractional differential equation**: on a
real Banach space $E$, for $\sigma > 0$, $n = \lceil \sigma \rceil_+$, $0 < a < b$, vectors
$c_0, \dots, c_{n - 1} \in E$, and $y : \mathbb{R} \to E$ continuous on $(a, b)$ and integrable on
$(a, s)$ for every $s \in (a, b)$, any function $x : \mathbb{R} \to E$ satisfying
$x(t) = \sum_{k = 0}^{n - 1} (\log(t / a))^{\sigma - (k + 1)} c_k - (J_{a^+}^\sigma y)(t)$ on
$(a, b)$ solves $({}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma x)(t) + y(t) = 0$ on $(a, b)$. -/
theorem hadamardDeriv_add_eq_zero_of_eq_sum_sub_hadamardIntegral {σ a b : ℝ} {y x : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (c : Fin (Nat.ceil σ) → E)
    (hy_cont : ContinuousOn y (Ioo a b)) (hy_int : ∀ s ∈ Ioo a b, IntegrableOn y (Ioo a s))
    (hx : ∀ t ∈ Ioo a b,
      x t = (∑ k : Fin (Nat.ceil σ),
          (Real.log (t / a)) ^ (σ - ((k : ℕ) + 1 : ℝ)) • c k) -
        hadamardIntegral σ a y t) :
    ∀ t ∈ Ioo a b, hadamardDeriv σ a x t + y t = 0 := by
  let n : ℕ := Nat.ceil σ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hσ).ne'
  have hlo : (n : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff (Nat.ceil_pos.mpr hσ).ne').mp rfl).1
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hσ), Nat.cast_one] at h; exact h
  let A : ℝ := Real.log a; let Y : ℝ → E := y ∘ Real.exp
  have hY_int := integrableOn_comp_exp_Ioo ha hab hy_int
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  obtain ⟨hcd_Y, hiter_Y⟩ :=
    contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat_of_continuousOn_Ioo m
      (continuousOn_comp_exp_Ioo ha hab hy_cont) hY_int
  have hpoly_solve : ∀ (coeff : Fin n → ℝ) (u : ℝ), u ∈ Ioo A (Real.log b) →
      iteratedDeriv n (fun v ↦ (∑ k : Fin n, (coeff k * (v - A) ^ (n - (k.val + 1))) • c k) -
        riemannLiouvilleIntegral (n : ℝ) A Y v) u + Y u = 0 := fun coeff u hu ↦ by
    have hcd_g : ∀ k : Fin n, ContDiffAt ℝ n
        (fun v ↦ (coeff k * (v - A) ^ (n - (k.val + 1))) • c k) u := fun k ↦
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow
        (n - (k.val + 1)))).contDiffAt.of_le le_top).smul_const (c k)
    have hcd_Yn : ContDiffAt ℝ n (riemannLiouvilleIntegral (n : ℝ) A Y) u := by
      rw [hm]; exact hcd_Y.contDiffAt (isOpen_Ioo.mem_nhds hu)
    rw [iteratedDeriv_fun_sub (ContDiffAt.sum fun k _ ↦ hcd_g k) hcd_Yn,
      iteratedDeriv_fun_sum fun k _ ↦ hcd_g k]
    have hzero : ∀ k : Fin n,
        iteratedDeriv n (fun v ↦ (coeff k * (v - A) ^ (n - (k.val + 1))) • c k) u = 0 := fun k ↦ by
      have hsc : ContDiff ℝ ⊤ (fun v : ℝ ↦ coeff k * (v - A) ^ (n - (k.val + 1))) :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).pow (n - (k.val + 1)))
      rw [iteratedDeriv_smul_const (hsc.contDiffAt.of_le le_top), iteratedDeriv_const_mul_field]
      change (coeff k *
        iteratedDeriv n (fun v ↦ (· ^ (n - (k.val + 1))) (v - A)) u) • c k = 0
      rw [congrFun (iteratedDeriv_comp_sub_const n (· ^ (n - (k.val + 1))) A) u,
        iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k, zero_sub, hm, hiter_Y u hu, neg_add_cancel]
  intro t ht
  have ht_pos : 0 < t := ha.trans ht.1
  have hlogt : Real.log t ∈ Ioo A (Real.log b) :=
    ⟨Real.log_lt_log ha ht.1, Real.log_lt_log ht_pos ht.2⟩
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  rcases hle.eq_or_lt with hEq | hlt
  · rw [hEq, hadamardDeriv_natCast, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ ht_pos]
    have hev : (x ∘ Real.exp) =ᶠ[𝓝 (Real.log t)]
        fun v ↦ (∑ k : Fin n, ((1 : ℝ) * (v - A) ^ (n - (k.val + 1))) • c k) -
          riemannLiouvilleIntegral (n : ℝ) A Y v := by
      filter_upwards [Ioo_mem_nhds hlogt.1 hlogt.2] with v hv
      have hmem := exp_mem_Ioo_of_mem_Ioo_log ha hab hv
      rw [Function.comp_apply, hx _ hmem]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.log_div (Real.exp_pos v).ne' ha.ne', Real.log_exp, one_mul,
          show σ - ((k : ℕ) + 1 : ℝ) = ((n - (k.val + 1) : ℕ) : ℝ) by
            have := Nat.cast_sub (R := ℝ) k.isLt; push_cast at this; linarith,
          Real.rpow_natCast]
      · rw [hEq, hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hmem.1.le, Real.log_exp]
    rw [hev.iteratedDeriv_eq n]
    simpa [Y, Real.exp_log ht_pos] using hpoly_solve (fun _ ↦ 1) (Real.log t) hlogt
  · let coeff : Fin n → ℝ := fun k ↦
      Real.Gamma (σ - (k.val + 1 : ℝ) + 1) / Real.Gamma (((n - (k.val + 1) : ℕ) : ℝ) + 1)
    let φ : Fin n → ℝ → E := fun k τ ↦ ((Real.log (τ / a)) ^ (σ - (k.val + 1 : ℝ))) • c k
    rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ.ne'),
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ ht_pos]
    have hev : (hadamardIntegralUnital ((n : ℝ) - σ) a x ∘ Real.exp) =ᶠ[𝓝 (Real.log t)]
        fun v ↦ (∑ k : Fin n, (coeff k * (v - A) ^ (n - (k.val + 1))) • c k) -
          riemannLiouvilleIntegral (n : ℝ) A Y v := by
      filter_upwards [Ioo_mem_nhds hlogt.1 hlogt.2] with v hv
      have hr := exp_mem_Ioo_of_mem_Ioo_log ha hab hv
      simp only [Function.comp_apply, hadamardIntegralUnital_of_ne_zero (sub_ne_zero.mpr hlt.ne')]
      have hcongr_x : hadamardIntegral ((n : ℝ) - σ) a x (Real.exp v) =
          hadamardIntegral ((n : ℝ) - σ) a ((∑ k : Fin n, φ k) - hadamardIntegral σ a y)
            (Real.exp v) :=
        hadamardIntegral_congr fun τ hτ ↦ by simpa [φ] using hx τ ⟨hτ.1, hτ.2.trans hr.2⟩
      have hβ_k : ∀ k : Fin n, -1 < σ - (k.val + 1 : ℝ) := fun k ↦ by
        have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr k.isLt
        push_cast at hk_le; linarith
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          HadamardIntegrable ((n : ℝ) - σ) a (φ k) (Real.exp v) := fun k _ ↦ by
        rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable _ ha hr.1.le, Real.log_exp,
          riemannLiouvilleIntegrable_iff]
        have hrl := riemannLiouvilleIntegrable_sub_rpow (sub_pos.mpr hlt) (hβ_k k) A v
        rw [riemannLiouvilleIntegrable_iff] at hrl
        exact IntegrableOn.congr_fun (hrl.smul_const (c k)) (fun u _ ↦ by
          simp only [Function.comp_apply, φ, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp,
            smul_eq_mul, smul_smul, A]) measurableSet_Ioo
      obtain ⟨hint_sum, hsum_eq⟩ := hadamardIntegral_finset_sum Finset.univ hint_k
      have hsum_eval : hadamardIntegral ((n : ℝ) - σ) a (∑ k : Fin n, φ k) (Real.exp v) =
          ∑ k : Fin n, (coeff k * (v - A) ^ (n - (k.val + 1))) • c k := by
        rw [hsum_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpull : hadamardIntegral ((n : ℝ) - σ) a (φ k) (Real.exp v) =
            hadamardIntegral ((n : ℝ) - σ) a
              (fun τ ↦ (Real.log (τ / a)) ^ (σ - (k.val + 1 : ℝ))) (Real.exp v) • c k := by
          rw [hadamardIntegral_def, hadamardIntegral_def, ← integral_smul_const]
          exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
            dsimp only [φ]; rw [smul_smul, smul_eq_mul]
        rw [hpull, hadamardIntegral_log_div_rpow (sub_pos.mpr hlt) (hβ_k k) ha hr.1,
          show (n : ℝ) - σ + (σ - (k.val + 1 : ℝ)) + 1 = ((n - (k.val + 1) : ℕ) : ℝ) + 1 by
            rw [Nat.cast_sub k.isLt]; push_cast; ring,
          show (n : ℝ) - σ + (σ - (k.val + 1 : ℝ)) = ((n - (k.val + 1) : ℕ) : ℝ) by
            rw [Nat.cast_sub k.isLt]; push_cast; ring,
          Real.rpow_natCast, Real.log_div (Real.exp_pos v).ne' ha.ne', Real.log_exp]
      have hint_y : HadamardIntegrable ((n : ℝ) - σ) a (hadamardIntegral σ a y) (Real.exp v) := by
        rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable _ ha hr.1.le, Real.log_exp]
        have hrl_i := riemannLiouvilleIntegrable_riemannLiouvilleIntegral_of_integrableOn
          (sub_pos.mpr hlt) hσ (by rw [sub_add_cancel]; exact_mod_cast hn) (hY_int v hv)
        rw [riemannLiouvilleIntegrable_iff] at hrl_i ⊢
        refine hrl_i.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
        have hau : a ≤ Real.exp u := by simpa [A, Real.exp_log ha] using Real.exp_le_exp.mpr hu.1.le
        simp only [Function.comp_apply, hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hau,
          Real.log_exp]
      have hy_eval : hadamardIntegral ((n : ℝ) - σ) a (hadamardIntegral σ a y) (Real.exp v) =
          riemannLiouvilleIntegral (n : ℝ) A Y v := by
        rw [hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hr.1.le, Real.log_exp,
          riemannLiouvilleIntegral_hadamardIntegral_comp_exp _ _ ha y,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn (sub_pos.mpr hlt) hσ
            (by rw [sub_add_cancel]; exact_mod_cast hn) hv.1.le (hY_int v hv), sub_add_cancel]
      rw [hcongr_x, hadamardIntegral_sub hint_sum hint_y, hsum_eval, hy_eval]
    rw [hev.iteratedDeriv_eq n]
    simpa [Y, Real.exp_log ht_pos] using hpoly_solve coeff (Real.log t) hlogt

end SemigroupAndRightInverse

/-! ### Left-Inversion, Kernel Characterization, and Order-$(1, 2]$ Representation -/

section InversionAndKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma eq_zero_of_continuousWithinAt_of_eq_zero_Ioo {a b x : ℝ} {w : ℝ → E}
    (hab : a < b) (hx : x ∈ Icc a b) (hc : ContinuousWithinAt w (Ioo a b) x)
    (h0 : ∀ y ∈ Ioo a b, w y = 0) : w x = 0 := by
  have : (nhdsWithin x (Ioo a b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (h0 y hy).symm))

private lemma eq_zero_of_rlIntegral_eq_zero_of_continuousOn_Ioc {β a b : ℝ} {w : ℝ → E}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hab : a < b)
    (hw_int : IntegrableOn w (Ioo a b)) (hw_cont : ContinuousOn w (Ioc a b))
    (hzero : ∀ t ∈ Ioo a b, riemannLiouvilleIntegral β a w t = 0) :
    ∀ t ∈ Ioc a b, w t = 0 := by
  have hint0 : ∀ t ∈ Ioo a b, riemannLiouvilleIntegral 1 a w t = 0 := fun t ht ↦ by
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
      (sub_pos.mpr hβ1) hβ0 (by linarith) ht.1.le (hw_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
    rw [sub_add_cancel] at hsemi
    rw [← hsemi, riemannLiouvilleIntegral_congr (g := (0 : ℝ → E))
      (fun s hs ↦ hzero s ⟨hs.1, hs.2.trans ht.2⟩), riemannLiouvilleIntegral_zero]
  have hIoo : ∀ t ∈ Ioo a b, w t = 0 := fun t ht ↦
    (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn_Ioo (hw_cont.mono Ioo_subset_Ioc_self)
      (fun r hr ↦ hw_int.mono_set (Ioo_subset_Ioo_right hr.2.le)) ht).unique
      ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy; exact hint0 y hy))
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · exact eq_zero_of_continuousWithinAt_of_eq_zero_Ioo hab (right_mem_Icc.mpr hab.le)
      ((hw_cont t ht).mono Ioo_subset_Ioc_self) hIoo
  · exact hIoo t ⟨ht.1, htb⟩

private lemma taylor_eq_sum_add_rlIntegral_nat {n : ℕ} {a b : ℝ} {h : ℝ → E}
    (hn : 1 ≤ n) (hab : a < b) (hh : ContDiffOn ℝ n h (Icc a b)) :
    ∀ t ∈ Icc a b,
      h t = (∑ k ∈ Finset.range n,
          ((t - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k h (Icc a b) a) +
        riemannLiouvilleIntegral (n : ℝ) a (iteratedDeriv n h) t := by
  intro t ht
  have h1 := riemannLiouvilleIntegral_caputoDerivCeil_within (γ := (n : ℝ))
    (Nat.cast_pos.mpr hn) hab (by simpa using hh) ht
  rw [Nat.ceil_natCast] at h1
  have hcap : riemannLiouvilleIntegral (n : ℝ) a (caputoDerivCeil (n : ℝ) a h) t =
      riemannLiouvilleIntegral (n : ℝ) a (iteratedDeriv n h) t := by
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [caputoDerivCeil_natCast]
  rw [hcap] at h1
  exact eq_add_of_sub_eq' h1.symm

/-- **General-order Hadamard left-inversion theorem**: for $\sigma > 0$, $n = \lceil \sigma \rceil$,
$0 < a < b$, $u \in C([a, b]; E)$ such that $J_{a^+}^{n - \sigma} u \in C^n([a, b]; E)$,
there exist constants $c_1, \dots, c_n \in E$ such that for every $x \in (a, b]$,
$(J_{a^+}^\sigma ({}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u))(x) =
u(x) + \sum_{i = 1}^n (\log(x / a))^{\sigma - i} \cdot c_i$. -/
theorem hadamardIntegral_hadamardDeriv_eq_add_sum {σ a b : ℝ} {u : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hg : ContDiffOn ℝ (Nat.ceil σ)
      (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) (Icc a b)) :
    ∃ c : Fin (Nat.ceil σ) → E, ∀ x ∈ Ioc a b,
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        u x + ∑ i : Fin (Nat.ceil σ),
          (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • c i := by
  set n : ℕ := Nat.ceil σ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hσ).ne'
  have hlo : (n : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff (Nat.ceil_pos.mpr hσ).ne').mp rfl).1
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hσ), Nat.cast_one] at h; exact h
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  let g : ℝ → E := hadamardIntegralUnital ((n : ℝ) - σ) a u
  let h : ℝ → E := g ∘ Real.exp
  have hlab : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hh_cd : ContDiffOn ℝ n h (Icc (Real.log a) (Real.log b)) :=
    hg.comp Real.contDiff_exp.contDiffOn fun t ht ↦
      ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr ht.1,
        by simpa [Real.exp_log (ha.trans hab)] using Real.exp_le_exp.mpr ht.2⟩
  have hD_eq : ∀ s ∈ Ioo a b, hadamardDeriv σ a u s = iteratedDeriv n h (Real.log s) := by
    intro s hs
    rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hσ.ne'),
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n g (ha.trans hs.1)]
  have hID_eq : ∀ x ∈ Ioc a b,
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h) (Real.log x) := fun x hx ↦ by
    rw [hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hx.1.le]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hexp := exp_mem_Ioo_of_mem_Ioo_log ha hab
      ⟨ht.1, ht.2.trans_le (Real.log_le_log (ha.trans hx.1) hx.2)⟩
    simp only [Function.comp_apply, hD_eq _ hexp, Real.log_exp]
  have htay := taylor_eq_sum_add_rlIntegral_nat hn hlab hh_cd
  let d : ℕ → E := fun k ↦
    (Real.Gamma (σ - (n : ℝ) + (k : ℝ) + 1))⁻¹ •
      iteratedDerivWithin k h (Icc (Real.log a) (Real.log b)) (Real.log a)
  refine ⟨fun i ↦ -d (n - 1 - i.val), fun x hx ↦ ?_⟩
  have hsum_eq :
      ∑ i : Fin n, (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • (-d (n - 1 - i.val)) =
        -(∑ k ∈ Finset.range n,
          (Real.log x - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) := by
    rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    have hrev := Equiv.sum_comp (Fin.revPerm (n := n))
      (fun i : Fin n ↦ (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • (-d (n - 1 - i.val)))
    rw [← hrev]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val < n := k.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev, smul_neg, Real.log_div (ha.trans hx.1).ne' ha.ne']
    congr 2
    · congr 1
      have hsub : ((n - (k.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((k.val : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hsub]; ring
    · rw [show n - 1 - (n - (k.val + 1)) = k.val by omega]
  rw [hID_eq x hx, hsum_eq]
  rcases hle.eq_or_lt with hEq | hlt
  · have hgu : g = u := by
      ext s; simp only [g, ← hEq, sub_self, hadamardIntegralUnital_zero]
    have hlogx : Real.log x ∈ Icc (Real.log a) (Real.log b) :=
      ⟨Real.log_le_log ha hx.1.le, Real.log_le_log (ha.trans hx.1) hx.2⟩
    have ht := htay (Real.log x) hlogx
    have hux : h (Real.log x) = u x := by
      simp [h, hgu, Real.exp_log (ha.trans hx.1)]
    rw [hux] at ht
    have hsum_nat :
        ∑ k ∈ Finset.range n, (Real.log x - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k =
          ∑ k ∈ Finset.range n, ((Real.log x - Real.log a) ^ k / (k.factorial : ℝ)) •
            iteratedDerivWithin k h (Icc (Real.log a) (Real.log b)) (Real.log a) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [d]
      rw [← hEq, sub_self, zero_add, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, smul_smul,
        div_eq_mul_inv]
    rw [hsum_nat, hEq]
    exact eq_add_neg_of_add_eq (by rw [add_comm]; exact ht.symm)
  · have hne : ((n : ℝ) - σ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hβ0 : 0 < (n : ℝ) - σ := sub_pos.mpr hlt
    have hβ1 : (n : ℝ) - σ < 1 := by linarith
    have hhn_cont : ContinuousOn (iteratedDerivWithin n h (Icc (Real.log a) (Real.log b)))
        (Icc (Real.log a) (Real.log b)) :=
      hh_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlab)
    have hhn_eq : ∀ s ∈ Ioo (Real.log a) (Real.log b),
        iteratedDeriv n h s = iteratedDerivWithin n h (Icc (Real.log a) (Real.log b)) s :=
      fun s hs ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlab)
        (hh_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs)).symm
    let w : ℝ → E := fun t ↦
      (u ∘ Real.exp) t -
        (∑ k ∈ Finset.range n, (t - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) -
        riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h) t
    have hI_hn_eq : ∀ t ∈ Icc (Real.log a) (Real.log b),
        riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h) t =
          riemannLiouvilleIntegral σ (Real.log a)
            (iteratedDerivWithin n h (Icc (Real.log a) (Real.log b))) t := fun t ht ↦
      riemannLiouvilleIntegral_congr fun s hs ↦ hhn_eq s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hw_cont : ContinuousOn w (Ioc (Real.log a) (Real.log b)) := by
      refine ((continuousOn_comp_exp_log ha hab.le hu).mono Ioc_subset_Icc_self).sub ?_ |>.sub ?_
      · refine Finset.induction_on (Finset.range n) (by simp [continuousOn_const])
          fun k s hk ih ↦ ?_
        simp_rw [Finset.sum_insert hk]
        exact (((continuousOn_id.sub continuousOn_const).rpow_const fun _
          (ht : _ ∈ Ioc (Real.log a) (Real.log b)) ↦ Or.inl (sub_pos.mpr ht.1).ne').smul
          continuousOn_const).add ih
      · refine (continuousOn_riemannLiouvilleIntegral hσ hlab.le hhn_cont).mono
            Ioc_subset_Icc_self |>.congr fun t ht ↦ hI_hn_eq t (Ioc_subset_Icc_self ht)
    have hw_int : IntegrableOn w (Ioo (Real.log a) (Real.log b)) := by
      have hu_int : IntegrableOn (u ∘ Real.exp) (Ioo (Real.log a) (Real.log b)) :=
        ((continuousOn_comp_exp_log ha hab.le hu).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hsum_int : IntegrableOn (fun t ↦ ∑ k ∈ Finset.range n,
          (t - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) (Ioo (Real.log a) (Real.log b)) := by
        refine Finset.induction_on (Finset.range n) (by simp) fun k s hk ih ↦ ?_
        have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hrpow : IntegrableOn (fun t ↦ (t - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)))
            (Ioo (Real.log a) (Real.log b)) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hlab.le).mp (by
            simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
              (a := 0) (b := Real.log b - Real.log a) hexp).comp_sub_right (Real.log a))
        simp_rw [Finset.sum_insert hk]
        exact (hrpow.smul_const (d k)).add ih
      have hI_int : IntegrableOn (riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h))
          (Ioo (Real.log a) (Real.log b)) :=
        (((continuousOn_riemannLiouvilleIntegral hσ hlab.le hhn_cont).integrableOn_Icc
          (μ := volume)).mono_set Ioo_subset_Icc_self).congr_fun
          (fun t ht ↦ (hI_hn_eq t (Ioo_subset_Icc_self ht)).symm) measurableSet_Ioo
      exact (hu_int.sub hsum_int).sub hI_int
    have hw_zero := eq_zero_of_rlIntegral_eq_zero_of_continuousOn_Ioc hβ0 hβ1 hlab hw_int hw_cont
      fun t ht ↦ by
        have hI_u : RiemannLiouvilleIntegrable ((n : ℝ) - σ) (Real.log a) (u ∘ Real.exp) t :=
          ContinuousOn.riemannLiouvilleIntegrable hβ0
            ((continuousOn_comp_exp_log ha hab.le hu).mono (Icc_subset_Icc_right ht.2.le))
        let ψ : ℕ → ℝ → E := fun k s ↦
          ((t - s) ^ ((n : ℝ) - σ - 1) / Real.Gamma ((n : ℝ) - σ)) •
            ((s - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k)
        have hI_sum_term : ∀ k : ℕ, IntegrableOn (ψ k) (Ioo (Real.log a) t) := fun k ↦ by
          have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hr := riemannLiouvilleIntegrable_sub_rpow hβ0 hexp (Real.log a) t
          rw [riemannLiouvilleIntegrable_iff] at hr
          exact IntegrableOn.congr_fun (hr.smul_const (d k))
            (fun _ _ ↦ by rw [smul_eq_mul, mul_smul]) measurableSet_Ioo
        have hsum_rl : IntegrableOn (fun s ↦ ∑ k ∈ Finset.range n, ψ k s) (Ioo (Real.log a) t) ∧
            (∫ s in Ioo (Real.log a) t, ∑ k ∈ Finset.range n, ψ k s) =
              ∑ k ∈ Finset.range n, ∫ s in Ioo (Real.log a) t, ψ k s := by
          refine Finset.induction_on (Finset.range n) (by simp) fun k s hk ⟨ih1, ih2⟩ ↦ ?_
          simp_rw [Finset.sum_insert hk]
          exact ⟨(hI_sum_term k).add ih1, by rw [integral_add (hI_sum_term k) ih1, ih2]⟩
        have hI_sum : RiemannLiouvilleIntegrable ((n : ℝ) - σ) (Real.log a)
            (fun s ↦ ∑ k ∈ Finset.range n, (s - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) t := by
          rw [riemannLiouvilleIntegrable_iff]; simp_rw [Finset.smul_sum]; exact hsum_rl.1
        have hI_rem : RiemannLiouvilleIntegrable ((n : ℝ) - σ) (Real.log a)
            (riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h)) t := by
          have h1 := ContinuousOn.riemannLiouvilleIntegrable hβ0
            ((continuousOn_riemannLiouvilleIntegral hσ hlab.le hhn_cont).mono
              (Icc_subset_Icc_right ht.2.le))
          rw [riemannLiouvilleIntegrable_iff] at h1 ⊢
          exact h1.congr_fun (fun s hs ↦ by
            rw [hI_hn_eq s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩]) measurableSet_Ioo
        rw [show riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a) w t =
              riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a) (u ∘ Real.exp) t -
              riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
                (fun s ↦ ∑ k ∈ Finset.range n,
                  (s - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) t -
              riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
                (riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h)) t from
          (riemannLiouvilleIntegral_sub (hI_u.sub hI_sum) hI_rem).trans
            (by rw [riemannLiouvilleIntegral_sub hI_u hI_sum])]
        have h1_val :
            riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a) (u ∘ Real.exp) t = h t := by
          have hat : a ≤ Real.exp t := (exp_mem_Ioo_of_mem_Ioo_log ha hab ht).1.le
          simp only [h, g, Function.comp_apply, hadamardIntegralUnital_of_ne_zero hne,
            hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hat, Real.log_exp]
        have h2_val : riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (fun s ↦ ∑ k ∈ Finset.range n, (s - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ)) • d k) t =
            ∑ k ∈ Finset.range n, ((t - Real.log a) ^ k / (k.factorial : ℝ)) •
              iteratedDerivWithin k h (Icc (Real.log a) (Real.log b)) (Real.log a) := by
          rw [riemannLiouvilleIntegral_def]
          simp_rw [Finset.smul_sum]
          rw [hsum_rl.2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hGpos : 0 < Real.Gamma (σ - (n : ℝ) + (k : ℝ) + 1) :=
            Real.Gamma_pos_of_pos (by linarith)
          have hpull : (∫ s in Ioo (Real.log a) t, ψ k s) =
              (riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
                (fun s : ℝ ↦ (s - Real.log a) ^ (σ - (n : ℝ) + (k : ℝ))) t) • d k := by
            rw [riemannLiouvilleIntegral_def, ← integral_smul_const]
            exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              dsimp only [ψ]; rw [smul_smul, smul_eq_mul]
          rw [hpull, riemannLiouvilleIntegral_sub_rpow hβ0 hexp ht.1,
            show (n : ℝ) - σ + (σ - (n : ℝ) + (k : ℝ)) + 1 = (k : ℝ) + 1 by ring,
            show (n : ℝ) - σ + (σ - (n : ℝ) + (k : ℝ)) = (k : ℝ) by ring,
            Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
          dsimp only [d]; rw [smul_smul]; congr 1; field_simp [hGpos.ne']
        have h3_val : riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (riemannLiouvilleIntegral σ (Real.log a) (iteratedDeriv n h)) t =
            riemannLiouvilleIntegral (n : ℝ) (Real.log a) (iteratedDeriv n h) t := by
          have hhn_int : IntegrableOn (iteratedDeriv n h) (Ioo (Real.log a) t) :=
            ((hhn_cont.integrableOn_Icc).mono_set
              (Ioo_subset_Ioo_right ht.2.le |>.trans Ioo_subset_Icc_self)).congr_fun
              (fun s hs ↦ (hhn_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm) measurableSet_Ioo
          have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
            hβ0 hσ (by rw [sub_add_cancel]; exact Nat.one_le_cast.mpr hn) ht.1.le hhn_int
          rwa [sub_add_cancel] at hsemi
        rw [h1_val, h2_val, h3_val, htay t (Ioo_subset_Icc_self ht)]
        abel
    have hw_x := hw_zero (Real.log x)
      ⟨Real.log_lt_log ha hx.1, Real.log_le_log (ha.trans hx.1) hx.2⟩
    dsimp only [w, Function.comp_apply] at hw_x
    rw [Real.exp_log (ha.trans hx.1), sub_eq_zero, sub_eq_iff_eq_add] at hw_x
    rw [hw_x]; abel

/-- **Kernel characterization for Hadamard fractional derivatives**: under the regularity hypotheses
of `hadamardIntegral_hadamardDeriv_eq_add_sum`, ${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u = 0$
on $(a, b)$ implies $u(x) = \sum_{i = 1}^{\lceil \sigma \rceil_+} c_i (\log(x / a))^{\sigma - i}$
on $(a, b]$. -/
theorem hadamardDeriv_eq_zero_iff_sum {σ a b : ℝ} {u : ℝ → E}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hg : ContDiffOn ℝ (Nat.ceil σ)
      (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) (Icc a b))
    (hzero : ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = 0) :
    ∃ c : Fin (Nat.ceil σ) → E, ∀ x ∈ Ioc a b,
      u x = ∑ i : Fin (Nat.ceil σ),
        (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • c i := by
  obtain ⟨c, hc⟩ := hadamardIntegral_hadamardDeriv_eq_add_sum hσ ha hab hu hg
  refine ⟨fun i ↦ -c i, fun x hx ↦ ?_⟩
  have hx' := hc x hx
  rw [hadamardIntegral_congr (g := (0 : ℝ → E))
    (fun s hs ↦ hzero s ⟨hs.1, hs.2.trans_le hx.2⟩), hadamardIntegral_zero] at hx'
  have hneg : ∑ i : Fin (Nat.ceil σ), (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • (-c i) =
      -(∑ i : Fin (Nat.ceil σ), (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) • c i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ smul_neg _ _
  rw [hneg]; exact eq_neg_of_add_eq_zero_left hx'.symm

private lemma exists_linear_add_double_integral_banach {a b : ℝ} {h g : ℝ → E}
    (hab : a < b) (hh_cont : ContinuousOn h (Icc a b))
    (hh_cd : ContDiffOn ℝ 2 h (Ioo a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hh2 : ∀ t ∈ Ioo a b, iteratedDeriv 2 h t = g t) :
    ∃ c : E, ∀ t ∈ Icc a b,
      h t = h a + (t - a) • c + riemannLiouvilleIntegral 2 a g t := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  let v : ℝ → E := fun t ↦ deriv h m + ∫ s in m..t, g s
  have hhd' : ∀ s ∈ Ioo a b, HasDerivAt (deriv h) (g s) s := fun s hs ↦ by
    have hd := ((hh_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have heq : deriv (deriv h) s = g s := by
      rw [← iteratedDeriv_one (f := h), ← iteratedDeriv_succ]; exact hh2 s hs
    exact heq ▸ hd.hasDerivAt
  have hv_eq : ∀ t ∈ Ioo a b, deriv h t = v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv h) (f' := g)
      (fun s hs ↦ hhd' s <| by
        rcases le_total m t with hmt | hmt
        · rw [uIcc_of_le hmt] at hs; exact ⟨by linarith [hm.1, hs.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge hmt] at hs; exact ⟨by linarith [ht.1, hs.1], by linarith [hm.2, hs.2]⟩)
      (hg_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hm.1.le hm.2.le)
        (mem_uIcc_of_le ht.1.le ht.2.le)))
    dsimp only [v]; rw [hftc, add_sub_cancel]
  have hv_cont : ContinuousOn v (Icc a b) := continuousOn_const.add <| by
    simpa [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval' hg_int
      (mem_uIcc_of_le hm.1.le hm.2.le)
  refine ⟨v a, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((continuousOn_const.sub continuousOn_id).smul (hv_cont.mono (Icc_subset_Icc_right ht.2))).add
      (hh_cont.mono (Icc_subset_Icc_right ht.2)))
    (fun s hs ↦ by
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hv_d : HasDerivAt v (g s) s := (hhd' s hs_ab).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with u hu; exact (hv_eq u hu).symm
      have hh_d : HasDerivAt h (v s) s := hv_eq s hs_ab ▸
        ((hh_cd.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt
      simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).smul hv_d).add hh_d)
    ((continuousOn_const.sub continuousOn_id).smul
      (hg_cont.mono (Icc_subset_Icc_right ht.2)) |>.intervalIntegrable_of_Icc ht.1)
  have hrl2 : riemannLiouvilleIntegral 2 a g t = ∫ s in a..t, (t - s) • g s := by
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG2, div_one]
  have hftc' : (∫ s in a..t, (t - s) • g s) = h t - ((t - a) • v a + h a) := by
    simpa [Pi.add_apply] using hftc
  rw [hrl2, hftc']; abel

/-- **Order-$(1, 2]$ Hadamard representation theorem** (requiring only interior $C^2$ regularity
of $J_{a^+}^{2 - \sigma} u$ on $(a, b)$): for $1 < \sigma \le 2$, $0 < a < b$,
$u, y \in C([a, b]; E)$, if $J_{a^+}^{2 - \sigma} u \in C^2((a, b); E)$ and
${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u = y$ on $(a, b)$, then there exists $c_1 \in E$
such that for every $x \in [a, b]$,
$u(x) = (J_{a^+}^\sigma y)(x) + (\log(x / a))^{\sigma - 1} \cdot c_1 +
(\text{if } \sigma = 2 \text{ then } u(a) \text{ else } 0)$.
In particular, if $u(a) = 0$ then
$u(x) = (J_{a^+}^\sigma y)(x) + (\log(x / a))^{\sigma - 1} \cdot c_1$ for all $x \in [a, b]$. -/
theorem hadamardDeriv_order_two_representation {σ a b : ℝ} {u y : ℝ → E}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hg : ContDiffOn ℝ 2 (hadamardIntegralUnital (2 - σ) a u) (Ioo a b))
    (heq : ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = y x) :
    ∃ c₁ : E, ∀ x ∈ Icc a b,
      u x = hadamardIntegral σ a y x + (Real.log (x / a)) ^ (σ - 1) • c₁ +
        (if σ = 2 then u a else 0) := by
  have hσ0 : 0 < σ := by linarith
  have hceil : Nat.ceil σ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num; exact ⟨hσ1, hσ2⟩
  have hlab : Real.log a < Real.log b := Real.log_lt_log ha hab
  let g : ℝ → E := hadamardIntegralUnital (2 - σ) a u
  let h : ℝ → E := g ∘ Real.exp
  have hh_cd : ContDiffOn ℝ 2 h (Ioo (Real.log a) (Real.log b)) :=
    hg.comp Real.contDiff_exp.contDiffOn fun _ ht ↦ exp_mem_Ioo_of_mem_Ioo_log ha hab ht
  have hh2 : ∀ t ∈ Ioo (Real.log a) (Real.log b), iteratedDeriv 2 h t = (y ∘ Real.exp) t := by
    intro t ht
    have hD := heq (Real.exp t) (exp_mem_Ioo_of_mem_Ioo_log ha hab ht)
    rw [hadamardDeriv_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hσ0.ne'), hceil] at hD
    have hcast : ((2 : ℕ) : ℝ) - σ = 2 - σ := by norm_num
    rw [hcast] at hD
    simpa [h, g, iteratedDeltaDeriv_exp] using hD
  rcases hσ2.eq_or_lt with rfl | hσ2_lt
  · have hgu : g = u := by
      ext s; simp only [g, sub_self, hadamardIntegralUnital_zero]
    have hh_cont : ContinuousOn h (Icc (Real.log a) (Real.log b)) := by
      simpa [h, hgu] using continuousOn_comp_exp_log ha hab.le hu
    obtain ⟨c, hc⟩ := exists_linear_add_double_integral_banach hlab hh_cont hh_cd
      (continuousOn_comp_exp_log ha hab.le hy) hh2
    refine ⟨c, fun x hx ↦ ?_⟩
    have hlogx : Real.log x ∈ Icc (Real.log a) (Real.log b) :=
      ⟨Real.log_le_log ha hx.1, Real.log_le_log (ha.trans_le hx.1) hx.2⟩
    have ht := hc (Real.log x) hlogx
    have hux : h (Real.log x) = u x := by simp [h, hgu, Real.exp_log (ha.trans_le hx.1)]
    have hua : h (Real.log a) = u a := by simp [h, hgu, Real.exp_log ha]
    rw [hux, hua, ← hadamardIntegral_eq_riemannLiouvilleIntegral 2 ha hx.1 y] at ht
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.log_div (ha.trans_le hx.1).ne' ha.ne']
    rw [ht]; abel
  · have hne : (2 - σ) ≠ 0 := sub_ne_zero.mpr hσ2_lt.ne'
    have hβ0 : 0 < 2 - σ := sub_pos.mpr hσ2_lt
    have hβ1 : 2 - σ < 1 := by linarith
    have hgu : g = hadamardIntegral (2 - σ) a u := by
      ext s; exact hadamardIntegralUnital_of_ne_zero hne a u s
    have hh_cont : ContinuousOn h (Icc (Real.log a) (Real.log b)) := by
      rw [show h = hadamardIntegral (2 - σ) a u ∘ Real.exp by simp [h, hgu]]
      exact continuousOn_comp_exp_log ha hab.le (continuousOn_hadamardIntegral hβ0 ha hab.le hu)
    obtain ⟨c, hc⟩ := exists_linear_add_double_integral_banach hlab hh_cont hh_cd
      (continuousOn_comp_exp_log ha hab.le hy) hh2
    have hha : h (Real.log a) = 0 := by simp [h, hgu, Real.exp_log ha]
    have hGσ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
    let c₁ : E := (Real.Gamma σ)⁻¹ • c
    let w : ℝ → E := fun t ↦
      (u ∘ Real.exp) t - riemannLiouvilleIntegral σ (Real.log a) (y ∘ Real.exp) t -
        (t - Real.log a) ^ (σ - 1) • c₁
    have hw_cont : ContinuousOn w (Icc (Real.log a) (Real.log b)) :=
      (continuousOn_comp_exp_log ha hab.le hu).sub
        (continuousOn_riemannLiouvilleIntegral hσ0 hlab.le
          (continuousOn_comp_exp_log ha hab.le hy)) |>.sub
        (((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (sub_nonneg.mpr hσ1.le)).continuousOn.smul continuousOn_const)
    have hw_zero := eq_zero_of_rlIntegral_eq_zero_of_continuousOn_Ioc hβ0 hβ1 hlab
      (hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hw_cont.mono Ioc_subset_Icc_self)
      fun t ht ↦ by
        have hI_u := ContinuousOn.riemannLiouvilleIntegrable hβ0
          ((continuousOn_comp_exp_log ha hab.le hu).mono (Icc_subset_Icc_right ht.2.le))
        have hI_Iy := ContinuousOn.riemannLiouvilleIntegrable hβ0
          ((continuousOn_riemannLiouvilleIntegral hσ0 hlab.le
            (continuousOn_comp_exp_log ha hab.le hy)).mono (Icc_subset_Icc_right ht.2.le))
        have hI_pow : RiemannLiouvilleIntegrable (2 - σ) (Real.log a)
            (fun s ↦ (s - Real.log a) ^ (σ - 1) • c₁) t :=
          ContinuousOn.riemannLiouvilleIntegrable hβ0
            ((((continuous_id.sub continuous_const).rpow_const
              fun _ ↦ Or.inr (sub_nonneg.mpr hσ1.le)).continuousOn.smul continuousOn_const).mono
              (Icc_subset_Icc_right ht.2.le))
        rw [show riemannLiouvilleIntegral (2 - σ) (Real.log a) w t =
              riemannLiouvilleIntegral (2 - σ) (Real.log a) (u ∘ Real.exp) t -
              riemannLiouvilleIntegral (2 - σ) (Real.log a)
                (riemannLiouvilleIntegral σ (Real.log a) (y ∘ Real.exp)) t -
              riemannLiouvilleIntegral (2 - σ) (Real.log a)
                (fun s ↦ (s - Real.log a) ^ (σ - 1) • c₁) t from
          (riemannLiouvilleIntegral_sub (hI_u.sub hI_Iy) hI_pow).trans
            (by rw [riemannLiouvilleIntegral_sub hI_u hI_Iy])]
        have h1_val : riemannLiouvilleIntegral (2 - σ) (Real.log a) (u ∘ Real.exp) t = h t := by
          have hat : a ≤ Real.exp t := by
            simpa [Real.exp_log ha] using Real.exp_le_exp.mpr ht.1.le
          simp only [h, hgu, Function.comp_apply,
            hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hat, Real.log_exp]
        have h2_val : riemannLiouvilleIntegral (2 - σ) (Real.log a)
            (riemannLiouvilleIntegral σ (Real.log a) (y ∘ Real.exp)) t =
            riemannLiouvilleIntegral 2 (Real.log a) (y ∘ Real.exp) t := by
          have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hβ0 hσ0
            (continuousOn_comp_exp_log ha hab.le hy) (Ioo_subset_Icc_self ht)
          rwa [sub_add_cancel] at hsemi
        have h3_val : riemannLiouvilleIntegral (2 - σ) (Real.log a)
            (fun s ↦ (s - Real.log a) ^ (σ - 1) • c₁) t = (t - Real.log a) • c := by
          have hpull : riemannLiouvilleIntegral (2 - σ) (Real.log a)
              (fun s ↦ (s - Real.log a) ^ (σ - 1) • c₁) t =
              (riemannLiouvilleIntegral (2 - σ) (Real.log a)
                (fun s : ℝ ↦ (s - Real.log a) ^ (σ - 1)) t) • c₁ := by
            rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
            refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [smul_smul, smul_eq_mul]
          have hG2 : Real.Gamma 2 = 1 := by
            rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
          rw [hpull, riemannLiouvilleIntegral_sub_rpow hβ0 (by linarith) ht.1,
            show σ - 1 + 1 = σ by ring, show 2 - σ + (σ - 1) + 1 = 2 by ring,
            show 2 - σ + (σ - 1) = 1 by ring, Real.rpow_one, hG2, div_one]
          dsimp only [c₁]; rw [smul_smul]; congr 1; field_simp [hGσ.ne']
        rw [h1_val, h2_val, h3_val, hc t (Ioo_subset_Icc_self ht), hha]
        abel
    have hw_a : w (Real.log a) = 0 :=
      eq_zero_of_continuousWithinAt_of_eq_zero_Ioo hlab (left_mem_Icc.mpr hlab.le)
        ((hw_cont (Real.log a) (left_mem_Icc.mpr hlab.le)).mono Ioo_subset_Icc_self)
        (fun t ht ↦ hw_zero t (Ioo_subset_Ioc_self ht))
    refine ⟨c₁, fun x hx ↦ ?_⟩
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hσ2_lt.ne), add_zero]
    have hw_x : w (Real.log x) = 0 := by
      rcases hx.1.eq_or_lt with rfl | hlt
      · exact hw_a
      · exact hw_zero (Real.log x)
          ⟨Real.log_lt_log ha hlt, Real.log_le_log (ha.trans hlt) hx.2⟩
    dsimp only [w, Function.comp_apply] at hw_x
    rw [Real.exp_log (ha.trans_le hx.1),
      ← hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hx.1 y,
      ← Real.log_div (ha.trans_le hx.1).ne' ha.ne'] at hw_x
    rw [sub_eq_zero, sub_eq_iff_eq_add] at hw_x
    rw [hw_x, add_comm]

-- Explicit order-$3/2$ non-vacuity and sharpness check on $[1, e^2]$:
-- the kernel function $s \mapsto (\log s)^{1/2}$ is annihilated by
-- ${}^{\mathcal{H}}\mathfrak{D}_{1^+}^{3/2}$, while the constant function $1$ is recovered by
-- ${}^{\mathcal{H}}\mathfrak{D}_{1^+}^{3/2} \circ J_{1^+}^{3/2}$ at $x = e$.
example :
    hadamardDeriv (3 / 2 : ℝ) 1 (fun s : ℝ ↦ (Real.log s) ^ (1 / 2 : ℝ)) (Real.exp 1) = 0 ∧
      hadamardDeriv (3 / 2 : ℝ) 1
        (hadamardIntegral (3 / 2 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ))) (Real.exp 1) = 1 := by
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have h := hadamardDeriv_log_div_rpow_eq_zero (σ := 3 / 2) (a := 1) (x := Real.exp 1)
      (i := 1) (by norm_num) le_rfl (by
        have hceil : Nat.ceil (3 / 2 : ℝ) = 2 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
        omega) one_pos he1
    simpa [div_one, show (3 / 2 : ℝ) - (1 : ℝ) = 1 / 2 by norm_num] using h
  · exact hadamardDeriv_hadamardIntegral (σ := 3 / 2) (a := 1) (b := Real.exp 2)
      (by norm_num) one_pos ⟨he1, he2⟩ continuousOn_const

end InversionAndKernel

end PaperLib.MeasureTheory
