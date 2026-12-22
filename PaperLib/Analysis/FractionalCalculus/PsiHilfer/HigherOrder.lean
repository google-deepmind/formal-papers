module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.HilferDerivative
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Tactic

/-!
# Higher-Order $\Psi$-Riemann–Liouville Fractional Derivatives and Inversion Theory

Develops higher-order left-sided $\Psi$-Riemann–Liouville fractional derivatives
$D_{a^+}^{n, \nu; \Psi}$ and $D_{a^+}^{\nu; \Psi}$ on real normed and Banach spaces $E$ for any
smooth strictly increasing profile $\Psi \in C^n([a, b])$ satisfying
`PaperLib.MeasureTheory.IsPsiScale` with $\Psi' > 0$ on $[a, b]$.

## Main declarations

- `PaperLib.MeasureTheory.psiDerivStep`, `PaperLib.MeasureTheory.iteratedPsiDerivStep`:
  weighted differentiation step $(\mathcal{D}_\Psi f)(t) = (\Psi'(t))^{-1} \bullet f'(t)$ and its
  $n$-fold iterate $\mathcal{D}_\Psi^n f$, together with locality, zero, negation, scalar
  multiplication, and $C^n$-linearity APIs.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleDeriv`: order-$n$ left-sided $\Psi$-Riemann–Liouville
  fractional derivative
  $D_{a^+}^{n, \nu; \Psi} f = \mathcal{D}_\Psi^n (\widetilde{I}_{a^+}^{n - \nu; \Psi} f)$ and
  canonical order-$\nu$ operator
  $D_{a^+}^{\nu; \Psi} f = D_{a^+}^{\lfloor \nu \rfloor_+ + 1, \nu; \Psi} f$.
- `PaperLib.MeasureTheory.iteratedPsiDerivStep_comp`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder_eq_riemannLiouvilleDerivOrder_comp_invFun`:
  chain-rule conjugation with classical `iteratedDeriv` and `riemannLiouvilleDerivOrder`.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder_psiRiemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral`: left-inversion
  $D_{a^+}^{n, \alpha; \Psi} (I_{a^+}^{\alpha; \Psi} u) = u$ for $0 < \alpha \le n$.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder_sub_rpow_eq_zero`,
  `PaperLib.MeasureTheory.eq_sum_sub_rpow_of_iteratedDeriv_eq_zero`,
  `PaperLib.MeasureTheory.eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn`,
  `PaperLib.MeasureTheory.eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero`,
  `PaperLib.MeasureTheory.eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq_of_eqOn`,
  `PaperLib.MeasureTheory.eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq`:
  kernel annihilation and kernel/nonhomogeneous inversion characterization for
  $n - 1 < \alpha \le n$.

## References

* Faouzi Haddouchi, *Existence results for a generalized fractional boundary value problem in
  $b$-metric space*, arXiv:2106.00045 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory Set
open scoped ContDiff Topology Interval

namespace PaperLib.MeasureTheory

/-! ### 1. Weighted Derivative Operators and Higher-Order $\Psi$-RL Derivatives -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted differentiation step $(\mathcal{D}_\Psi f)(t) = (\Psi'(t))^{-1} \bullet f'(t)$. -/
noncomputable def psiDerivStep (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (deriv Ψ t)⁻¹ • deriv f t

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiDerivStep`. -/
lemma psiDerivStep_def (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDerivStep Ψ f t = (deriv Ψ t)⁻¹ • deriv f t := by rfl

/-- Evaluation formula for `PaperLib.MeasureTheory.psiDerivStep`. -/
theorem psiDerivStep_apply (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDerivStep Ψ f t = (deriv Ψ t)⁻¹ • deriv f t := by rfl

/-- Pointwise congruence of `psiDerivStep` from neighborhood agreement `f =ᶠ[𝓝 t] g`. -/
theorem psiDerivStep_congr_of_eventuallyEq {Ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : psiDerivStep Ψ f t = psiDerivStep Ψ g t := by
  rw [psiDerivStep_def, psiDerivStep_def, h.deriv_eq]

/-- Neighborhood congruence of `psiDerivStep` from `f =ᶠ[𝓝 t] g`. -/
theorem psiDerivStep_eventuallyEq {Ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : psiDerivStep Ψ f =ᶠ[𝓝 t] psiDerivStep Ψ g := by
  obtain ⟨U, hU, hU_open, htU⟩ := mem_nhds_iff.mp h
  filter_upwards [hU_open.mem_nhds htU] with s hs
  exact psiDerivStep_congr_of_eventuallyEq (eventuallyEq_of_mem (hU_open.mem_nhds hs) hU)

/-- Locality of `psiDerivStep` on `Set.Ioo a b` at $t \in (a, b)$. -/
theorem psiDerivStep_congr {Ψ : ℝ → ℝ} {a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiDerivStep Ψ f t = psiDerivStep Ψ g t :=
  psiDerivStep_congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h)

/-- `psiDerivStep` maps the zero function to `0`. -/
@[simp, grind =]
theorem psiDerivStep_zero_fun (Ψ : ℝ → ℝ) (t : ℝ) :
    psiDerivStep Ψ (0 : ℝ → E) t = 0 := by
  simp [psiDerivStep_def]

/-- `psiDerivStep` commutes with pointwise negation. -/
@[simp, grind =]
theorem psiDerivStep_neg (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDerivStep Ψ (-f) t = -psiDerivStep Ψ f t := by
  simp [psiDerivStep_def]

/-- `psiDerivStep` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem psiDerivStep_const_smul (Ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    psiDerivStep Ψ (c • f) t = c • psiDerivStep Ψ f t := by
  rw [psiDerivStep_def, psiDerivStep_def, deriv_const_smul_field, smul_comm]

/-- Additivity of `psiDerivStep` at a point of differentiability. -/
theorem psiDerivStep_add {Ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    psiDerivStep Ψ (f + g) t = psiDerivStep Ψ f t + psiDerivStep Ψ g t := by
  simp [psiDerivStep_def, deriv_add hf hg, smul_add]

/-- Subtractivity of `psiDerivStep` at a point of differentiability. -/
theorem psiDerivStep_sub {Ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    psiDerivStep Ψ (f - g) t = psiDerivStep Ψ f t - psiDerivStep Ψ g t := by
  simp [psiDerivStep_def, deriv_sub hf hg, smul_sub]

/-- $n$-fold $\Psi$-weighted derivative $(\mathcal{D}_\Psi^n f)(t)$. -/
noncomputable def iteratedPsiDerivStep (Ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  (psiDerivStep Ψ)^[n] f t

/-- Definitional unfolding of `PaperLib.MeasureTheory.iteratedPsiDerivStep`. -/
lemma iteratedPsiDerivStep_def (Ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ n f t = (psiDerivStep Ψ)^[n] f t := by rfl

/-- Zeroth $\Psi$-weighted derivative equals evaluation. -/
@[simp, grind =]
theorem iteratedPsiDerivStep_zero (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ 0 f t = f t := by rfl

/-- Successor identity: $\mathcal{D}_\Psi^{n + 1} f = \mathcal{D}_\Psi (\mathcal{D}_\Psi^n f)$. -/
theorem iteratedPsiDerivStep_succ (Ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ (n + 1) f t = psiDerivStep Ψ (iteratedPsiDerivStep Ψ n f) t := by
  rw [iteratedPsiDerivStep_def, Function.iterate_succ_apply']
  rfl

/-- Successor identity: $\mathcal{D}_\Psi^{n + 1} f = \mathcal{D}_\Psi^n (\mathcal{D}_\Psi f)$. -/
theorem iteratedPsiDerivStep_succ' (Ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ (n + 1) f t = iteratedPsiDerivStep Ψ n (psiDerivStep Ψ f) t := by
  rw [iteratedPsiDerivStep_def, Function.iterate_succ_apply]
  rfl

/-- First $\Psi$-weighted derivative equals `psiDerivStep`. -/
@[simp, grind =]
theorem iteratedPsiDerivStep_one (Ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ 1 f t = psiDerivStep Ψ f t := by rfl

/-- Neighborhood congruence of `iteratedPsiDerivStep` from `f =ᶠ[𝓝 t] g`. -/
theorem iteratedPsiDerivStep_eventuallyEq {Ψ : ℝ → ℝ} (n : ℕ) {f g : ℝ → E} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) :
    iteratedPsiDerivStep Ψ n f =ᶠ[𝓝 t] iteratedPsiDerivStep Ψ n g := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    filter_upwards [ih (psiDerivStep_eventuallyEq h)] with s hs
    rw [iteratedPsiDerivStep_succ', iteratedPsiDerivStep_succ']
    exact hs

/-- Pointwise congruence of `iteratedPsiDerivStep` from `f =ᶠ[𝓝 t] g`. -/
theorem iteratedPsiDerivStep_congr_of_eventuallyEq {Ψ : ℝ → ℝ} (n : ℕ) {f g : ℝ → E} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : iteratedPsiDerivStep Ψ n f t = iteratedPsiDerivStep Ψ n g t :=
  (iteratedPsiDerivStep_eventuallyEq n h).eq_of_nhds

/-- Locality of `iteratedPsiDerivStep` on `Set.Ioo a b` at $t \in (a, b)$. -/
theorem iteratedPsiDerivStep_congr {Ψ : ℝ → ℝ} {n : ℕ} {a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    iteratedPsiDerivStep Ψ n f t = iteratedPsiDerivStep Ψ n g t :=
  iteratedPsiDerivStep_congr_of_eventuallyEq n (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h)

/-- `iteratedPsiDerivStep` maps the zero function to `0`. -/
@[simp, grind =]
theorem iteratedPsiDerivStep_zero_fun (Ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iteratedPsiDerivStep Ψ n (0 : ℝ → E) t = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedPsiDerivStep_succ']
    have h0 : psiDerivStep Ψ (0 : ℝ → E) = 0 := funext (psiDerivStep_zero_fun Ψ)
    rw [h0, ih]

/-- `iteratedPsiDerivStep` commutes with pointwise negation. -/
@[simp, grind =]
theorem iteratedPsiDerivStep_neg (Ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ n (-f) t = -iteratedPsiDerivStep Ψ n f t := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedPsiDerivStep_succ', iteratedPsiDerivStep_succ']
    have hneg : psiDerivStep Ψ (-f) = -psiDerivStep Ψ f := funext (psiDerivStep_neg Ψ f)
    rw [hneg, ih]

/-- `iteratedPsiDerivStep` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem iteratedPsiDerivStep_const_smul (Ψ : ℝ → ℝ) (n : ℕ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDerivStep Ψ n (c • f) t = c • iteratedPsiDerivStep Ψ n f t := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedPsiDerivStep_succ', iteratedPsiDerivStep_succ']
    have hsmul : psiDerivStep Ψ (c • f) = c • psiDerivStep Ψ f :=
      funext (psiDerivStep_const_smul Ψ c f)
    rw [hsmul, ih]

private lemma contDiffAt_psiDerivStep {Ψ : ℝ → ℝ} {n : ℕ} {f : ℝ → E} {t : ℝ}
    (hΨcd : ContDiffAt ℝ (n + 1 : ℕ) Ψ t) (hΨd : deriv Ψ t ≠ 0)
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f t) :
    ContDiffAt ℝ n (psiDerivStep Ψ f) t := by
  have hΨ_d : ContDiffAt ℝ n (deriv Ψ) t := by
    simpa [Nat.cast_add, Nat.cast_one] using
      hΨcd.derivWithin (m := (n : ℕ∞ω)) (by simp [Nat.cast_add, Nat.cast_one])
  have hf_d : ContDiffAt ℝ n (deriv f) t := by
    simpa [Nat.cast_add, Nat.cast_one] using
      hf.derivWithin (m := (n : ℕ∞ω)) (by simp [Nat.cast_add, Nat.cast_one])
  exact (hΨ_d.inv hΨd).smul hf_d

/-- Additivity of `iteratedPsiDerivStep` under local $C^n$-regularity of $\Psi, f, g$ and
$\Psi'(t) \neq 0$. -/
theorem iteratedPsiDerivStep_add_of_contDiffAt {Ψ : ℝ → ℝ} {n : ℕ} {f g : ℝ → E} {t : ℝ}
    (hΨcd : ContDiffAt ℝ n Ψ t) (hΨd : deriv Ψ t ≠ 0)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedPsiDerivStep Ψ n (f + g) t =
      iteratedPsiDerivStep Ψ n f t + iteratedPsiDerivStep Ψ n g t := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [iteratedPsiDerivStep_succ', iteratedPsiDerivStep_succ', iteratedPsiDerivStep_succ']
    have hev : psiDerivStep Ψ (f + g) =ᶠ[𝓝 t] psiDerivStep Ψ f + psiDerivStep Ψ g := by
      have hf_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n + 1 : ℕ) f s :=
        hf.eventually (by simp)
      have hg_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n + 1 : ℕ) g s :=
        hg.eventually (by simp)
      filter_upwards [hf_ev, hg_ev] with s hfs hgs
      exact psiDerivStep_add (hfs.differentiableAt (by simp)) (hgs.differentiableAt (by simp))
    rw [iteratedPsiDerivStep_congr_of_eventuallyEq n hev]
    exact ih (hΨcd.of_le (by exact_mod_cast Nat.le_succ n))
      (contDiffAt_psiDerivStep hΨcd hΨd hf) (contDiffAt_psiDerivStep hΨcd hΨd hg)

/-- Additivity of `iteratedPsiDerivStep` on $(a, b)$ for `IsPsiScale Ψ a b` with
$\Psi \in C^n([a, b])$ and $f, g \in C^n$ at $t \in (a, b)$. -/
theorem iteratedPsiDerivStep_add {Ψ : ℝ → ℝ} {n : ℕ} {a b t : ℝ} {f g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b)) (ht : t ∈ Ioo a b)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedPsiDerivStep Ψ n (f + g) t =
      iteratedPsiDerivStep Ψ n f t + iteratedPsiDerivStep Ψ n g t :=
  iteratedPsiDerivStep_add_of_contDiffAt (hΨcd.contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (hΨ.deriv_pos t (Ioo_subset_Icc_self ht)).ne' hf hg

/-- Subtractivity of `iteratedPsiDerivStep` under local $C^n$-regularity of $\Psi, f, g$ and
$\Psi'(t) \neq 0$. -/
theorem iteratedPsiDerivStep_sub_of_contDiffAt {Ψ : ℝ → ℝ} {n : ℕ} {f g : ℝ → E} {t : ℝ}
    (hΨcd : ContDiffAt ℝ n Ψ t) (hΨd : deriv Ψ t ≠ 0)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedPsiDerivStep Ψ n (f - g) t =
      iteratedPsiDerivStep Ψ n f t - iteratedPsiDerivStep Ψ n g t := by
  have hg_neg : ContDiffAt ℝ n (-g) t := hg.neg
  rw [sub_eq_add_neg, iteratedPsiDerivStep_add_of_contDiffAt hΨcd hΨd hf hg_neg,
    iteratedPsiDerivStep_neg, ← sub_eq_add_neg]

/-- Subtractivity of `iteratedPsiDerivStep` on $(a, b)$ for `IsPsiScale Ψ a b` with
$\Psi \in C^n([a, b])$ and $f, g \in C^n$ at $t \in (a, b)$. -/
theorem iteratedPsiDerivStep_sub {Ψ : ℝ → ℝ} {n : ℕ} {a b t : ℝ} {f g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b)) (ht : t ∈ Ioo a b)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedPsiDerivStep Ψ n (f - g) t =
      iteratedPsiDerivStep Ψ n f t - iteratedPsiDerivStep Ψ n g t :=
  iteratedPsiDerivStep_sub_of_contDiffAt (hΨcd.contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (hΨ.deriv_pos t (Ioo_subset_Icc_self ht)).ne' hf hg

@[simp, grind =]
theorem unitalPsiRiemannLiouvilleIntegral_zero (Ψ : ℝ → ℝ) (μ a t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a (0 : ℝ → E) t = 0 := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ, psiRiemannLiouvilleIntegral_zero]

@[simp, grind =]
theorem unitalPsiRiemannLiouvilleIntegral_neg (Ψ : ℝ → ℝ) (μ a : ℝ) (f : ℝ → E) (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a (-f) t =
      -unitalPsiRiemannLiouvilleIntegral Ψ μ a f t := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ, psiRiemannLiouvilleIntegral_def,
      psiRiemannLiouvilleIntegral_def]
    simp_rw [Pi.neg_apply, smul_neg, integral_neg]

@[simp, grind =]
theorem unitalPsiRiemannLiouvilleIntegral_const_smul (Ψ : ℝ → ℝ) (μ a c : ℝ) (f : ℝ → E)
    (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a (c • f) t =
      c • unitalPsiRiemannLiouvilleIntegral Ψ μ a f t := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ]
    exact psiRiemannLiouvilleIntegral_const_smul Ψ μ a c f t

theorem unitalPsiRiemannLiouvilleIntegral_congr {Ψ : ℝ → ℝ} {μ a t : ℝ} {f g : ℝ → E}
    (hat : a < t) (h : EqOn f g (Ioc a t)) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a f t =
      unitalPsiRiemannLiouvilleIntegral Ψ μ a g t := by
  by_cases hμ : μ = 0
  · subst hμ; simp [h ⟨hat, le_rfl⟩]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ]
    exact psiRiemannLiouvilleIntegral_congr (h.mono Ioo_subset_Ioc_self)

theorem unitalPsiRiemannLiouvilleIntegral_add {Ψ : ℝ → ℝ} {μ a t : ℝ} {f g : ℝ → E}
    (hf : μ = 0 ∨ PsiRiemannLiouvilleIntegrable Ψ μ a f t)
    (hg : μ = 0 ∨ PsiRiemannLiouvilleIntegrable Ψ μ a g t) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a (f + g) t =
      unitalPsiRiemannLiouvilleIntegral Ψ μ a f t +
        unitalPsiRiemannLiouvilleIntegral Ψ μ a g t := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ]
    exact psiRiemannLiouvilleIntegral_add (hf.resolve_left hμ) (hg.resolve_left hμ)

/-- Order-$n$ left-sided $\Psi$-Riemann–Liouville fractional derivative
$(D_{a^+}^{n, \nu; \Psi} f)(t) = (\mathcal{D}_\Psi^n (\widetilde{I}_{a^+}^{n - \nu; \Psi} f))(t)$.
-/
noncomputable def psiRiemannLiouvilleDerivOrder
    (Ψ : ℝ → ℝ) (n : ℕ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  iteratedPsiDerivStep Ψ n (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a f) t

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiRiemannLiouvilleDerivOrder`. -/
lemma psiRiemannLiouvilleDerivOrder_def (Ψ : ℝ → ℝ) (n : ℕ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a f t =
      iteratedPsiDerivStep Ψ n (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a f) t := by rfl

/-- At $n = 0$, `psiRiemannLiouvilleDerivOrder` reduces to `unitalPsiRiemannLiouvilleIntegral`. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDerivOrder_zero (Ψ : ℝ → ℝ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ 0 ν a f t =
      unitalPsiRiemannLiouvilleIntegral Ψ (-ν) a f t := by
  simp [psiRiemannLiouvilleDerivOrder_def]

/-- At $n = 1$, `psiRiemannLiouvilleDerivOrder` equals `psiDerivStep` of $\widetilde{I}^{1-\nu}$. -/
theorem psiRiemannLiouvilleDerivOrder_one (Ψ : ℝ → ℝ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ 1 ν a f t =
      psiDerivStep Ψ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - ν) a f) t := by
  simp [psiRiemannLiouvilleDerivOrder_def]

/-- At integer order $\nu = n$, `psiRiemannLiouvilleDerivOrder` reduces to
`iteratedPsiDerivStep`. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDerivOrder_self (Ψ : ℝ → ℝ) (n : ℕ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ n (n : ℝ) a f t = iteratedPsiDerivStep Ψ n f t := by
  simp [psiRiemannLiouvilleDerivOrder_def]

/-- `psiRiemannLiouvilleDerivOrder` maps the zero function to `0`. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDerivOrder_zero_fun (Ψ : ℝ → ℝ) (n : ℕ) (ν a t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a (0 : ℝ → E) t = 0 := by
  rw [psiRiemannLiouvilleDerivOrder_def,
    show unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a (0 : ℝ → E) = 0 from
      funext (unitalPsiRiemannLiouvilleIntegral_zero Ψ ((n : ℝ) - ν) a),
    iteratedPsiDerivStep_zero_fun]

/-- `psiRiemannLiouvilleDerivOrder` commutes with pointwise negation. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDerivOrder_neg (Ψ : ℝ → ℝ) (n : ℕ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a (-f) t =
      -psiRiemannLiouvilleDerivOrder Ψ n ν a f t := by
  rw [psiRiemannLiouvilleDerivOrder_def, psiRiemannLiouvilleDerivOrder_def,
    show unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a (-f) =
      -unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a f from
      funext (unitalPsiRiemannLiouvilleIntegral_neg Ψ ((n : ℝ) - ν) a f),
    iteratedPsiDerivStep_neg]

/-- `psiRiemannLiouvilleDerivOrder` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDerivOrder_const_smul (Ψ : ℝ → ℝ) (n : ℕ) (ν a c : ℝ) (f : ℝ → E)
    (t : ℝ) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a (c • f) t =
      c • psiRiemannLiouvilleDerivOrder Ψ n ν a f t := by
  rw [psiRiemannLiouvilleDerivOrder_def, psiRiemannLiouvilleDerivOrder_def,
    show unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a (c • f) =
      c • unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - ν) a f from
      funext (unitalPsiRiemannLiouvilleIntegral_const_smul Ψ ((n : ℝ) - ν) a c f),
    iteratedPsiDerivStep_const_smul]

/-- Locality of `psiRiemannLiouvilleDerivOrder` on `Set.Ioo a b` at $t \in (a, b)$. -/
theorem psiRiemannLiouvilleDerivOrder_congr {Ψ : ℝ → ℝ} {n : ℕ} {ν a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a f t = psiRiemannLiouvilleDerivOrder Ψ n ν a g t := by
  rw [psiRiemannLiouvilleDerivOrder_def, psiRiemannLiouvilleDerivOrder_def]
  refine iteratedPsiDerivStep_congr_of_eventuallyEq n ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact unitalPsiRiemannLiouvilleIntegral_congr hs.1 (h.mono (Ioc_subset_Ioo_right hs.2))

/-- Canonical left-sided $\Psi$-Riemann–Liouville fractional derivative of order
$\nu \in \mathbb{R}$ using $n = \lfloor \nu \rfloor_+ + 1$:
$(D_{a^+}^{\nu; \Psi} f)(t) = (D_{a^+}^{\lfloor \nu \rfloor_+ + 1, \nu; \Psi} f)(t)$. -/
noncomputable def psiRiemannLiouvilleDeriv (Ψ : ℝ → ℝ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  psiRiemannLiouvilleDerivOrder Ψ (Nat.floor ν + 1) ν a f t

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiRiemannLiouvilleDeriv`. -/
lemma psiRiemannLiouvilleDeriv_def (Ψ : ℝ → ℝ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv Ψ ν a f t =
      psiRiemannLiouvilleDerivOrder Ψ (Nat.floor ν + 1) ν a f t := by rfl

/-- `psiRiemannLiouvilleDeriv` maps the zero function to `0`. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDeriv_zero_fun (Ψ : ℝ → ℝ) (ν a t : ℝ) :
    psiRiemannLiouvilleDeriv Ψ ν a (0 : ℝ → E) t = 0 :=
  psiRiemannLiouvilleDerivOrder_zero_fun Ψ (Nat.floor ν + 1) ν a t

/-- `psiRiemannLiouvilleDeriv` commutes with pointwise negation. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDeriv_neg (Ψ : ℝ → ℝ) (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv Ψ ν a (-f) t = -psiRiemannLiouvilleDeriv Ψ ν a f t :=
  psiRiemannLiouvilleDerivOrder_neg Ψ (Nat.floor ν + 1) ν a f t

/-- `psiRiemannLiouvilleDeriv` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem psiRiemannLiouvilleDeriv_const_smul (Ψ : ℝ → ℝ) (ν a c : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv Ψ ν a (c • f) t = c • psiRiemannLiouvilleDeriv Ψ ν a f t :=
  psiRiemannLiouvilleDerivOrder_const_smul Ψ (Nat.floor ν + 1) ν a c f t

/-- Locality of `psiRiemannLiouvilleDeriv` on `Set.Ioo a b` at $t \in (a, b)$. -/
theorem psiRiemannLiouvilleDeriv_congr {Ψ : ℝ → ℝ} {ν a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiRiemannLiouvilleDeriv Ψ ν a f t = psiRiemannLiouvilleDeriv Ψ ν a g t :=
  psiRiemannLiouvilleDerivOrder_congr ht h

/-- For $0 \le \nu < 1$, `psiRiemannLiouvilleDeriv` agrees with type-$0$ `psiHilferDeriv`. -/
theorem psiRiemannLiouvilleDeriv_eq_psiHilferDeriv_zero_type {Ψ : ℝ → ℝ} {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleDeriv Ψ ν a f t = psiHilferDeriv Ψ ν 0 a f t := by
  have hfl : Nat.floor ν = 0 := (Nat.floor_eq_iff hν₀).mpr ⟨by simp [hν₀], by simpa using hν₁⟩
  rw [psiRiemannLiouvilleDeriv_def, hfl, zero_add, psiRiemannLiouvilleDerivOrder_one,
    psiHilferDeriv_def, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, sub_zero, one_mul,
    psiDerivStep_def]

end Operators

/-! ### 2. Chain-Rule Conjugation with Classical Derivatives -/

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local chain-rule conjugation: if $\Psi$ is $C^n$ at $t$ with $\Psi'(t) \neq 0$, $g$ is $C^n$
at $\Psi(t)$, and $f = g \circ \Psi$ near $t$, then $(\mathcal{D}_\Psi^n f)(t) = g^{(n)}(\Psi(t))$.
-/
theorem iteratedPsiDerivStep_comp_of_eventuallyEq
    {n : ℕ} {Ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hΨcd : ContDiffAt ℝ n Ψ t) (hΨd : deriv Ψ t ≠ 0)
    (hg : ContDiffAt ℝ n g (Ψ t)) (heq : ∀ᶠ s in 𝓝 t, f s = g (Ψ s)) :
    iteratedPsiDerivStep Ψ n f t = iteratedDeriv n g (Ψ t) := by
  induction n generalizing f g t with
  | zero =>
    simpa [iteratedPsiDerivStep_zero, iteratedDeriv_zero] using heq.self_of_nhds
  | succ n ih =>
    have hΨ_d_cont : ContinuousAt (deriv Ψ) t :=
      (hΨcd.derivWithin (m := (0 : ℕ∞ω)) (by simp [Nat.cast_add, Nat.cast_one])).continuousAt
    have hΨ_ne : ∀ᶠ s in 𝓝 t, deriv Ψ s ≠ 0 :=
      hΨ_d_cont.eventually_ne hΨd
    have hΨ_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Ψ s :=
      (hΨcd.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp)
    have hg_ev : ∀ᶠ w in 𝓝 (Ψ t), ContDiffAt ℝ (n + 1 : ℕ) g w :=
      hg.eventually (by simp)
    have hg_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (Ψ s) :=
      (hΨcd.continuousAt.tendsto.eventually hg_ev).mono fun s hs ↦ hs.differentiableAt (by simp)
    obtain ⟨U, hU, hU_open, htU⟩ := mem_nhds_iff.mp heq
    have hf_step : ∀ᶠ s in 𝓝 t, psiDerivStep Ψ f s = deriv g (Ψ s) := by
      filter_upwards [hU_open.mem_nhds htU, hΨ_ne, hΨ_diff, hg_diff] with
        s hs hne hΨs hgs
      have hfs : f =ᶠ[𝓝 s] g ∘ Ψ := eventuallyEq_of_mem (hU_open.mem_nhds hs) hU
      have hcomp : HasDerivAt (g ∘ Ψ) (deriv Ψ s • deriv g (Ψ s)) s :=
        hgs.hasDerivAt.scomp s hΨs.hasDerivAt
      rw [psiDerivStep_def, hfs.deriv_eq, hcomp.deriv, inv_smul_smul₀ hne]
    have hg_d : ContDiffAt ℝ n (deriv g) (Ψ t) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        hg.derivWithin (m := (n : ℕ∞ω)) (by simp [Nat.cast_add, Nat.cast_one])
    rw [iteratedPsiDerivStep_succ', iteratedDeriv_succ']
    exact ih (hΨcd.of_le (by exact_mod_cast Nat.le_succ n)) hΨd hg_d hf_step

/-- Chain-rule conjugation on $(a, b)$: if `IsPsiScale Ψ a b`, $\Psi \in C^n([a, b])$, $t \in
(a, b)$, $g$ is $C^n$ at $\Psi(t)$, and $f = g \circ \Psi$ on $(a, b)$, then
$(\mathcal{D}_\Psi^n f)(t) = g^{(n)}(\Psi(t))$. -/
theorem iteratedPsiDerivStep_comp
    {n : ℕ} {Ψ : ℝ → ℝ} {a b t : ℝ} {f g : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (ht : t ∈ Ioo a b) (hg : ContDiffAt ℝ n g (Ψ t))
    (heq : EqOn f (g ∘ Ψ) (Ioo a b)) :
    iteratedPsiDerivStep Ψ n f t = iteratedDeriv n g (Ψ t) :=
  iteratedPsiDerivStep_comp_of_eventuallyEq
    (hΨcd.contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (hΨ.deriv_pos t (Ioo_subset_Icc_self ht)).ne'
    hg (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) heq)

/-- Conjugation of `psiRiemannLiouvilleDerivOrder` with `iteratedDeriv` of the unital classical
fractional integral of $f \circ \Psi^{-1}$. -/
theorem psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun
    {n : ℕ} {Ψ : ℝ → ℝ} {ν a b t : ℝ} {f : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b)) (ht : t ∈ Ioo a b)
    (hg : ContDiffAt ℝ n
      (unitalRiemannLiouvilleIntegral ((n : ℝ) - ν) (Ψ a)
        (f ∘ IsPsiScale.invFun Ψ a b)) (Ψ t)) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a f t =
      iteratedDeriv n
        (unitalRiemannLiouvilleIntegral ((n : ℝ) - ν) (Ψ a)
          (f ∘ IsPsiScale.invFun Ψ a b)) (Ψ t) := by
  rw [psiRiemannLiouvilleDerivOrder_def]
  exact iteratedPsiDerivStep_comp hΨ hΨcd ht hg fun s hs ↦
    unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (Ioo_subset_Icc_self hs)

/-- Conjugation of `psiRiemannLiouvilleDerivOrder` with classical `riemannLiouvilleDerivOrder`
when $\nu < n$. -/
theorem psiRiemannLiouvilleDerivOrder_eq_riemannLiouvilleDerivOrder_comp_invFun
    {n : ℕ} {Ψ : ℝ → ℝ} {ν a b t : ℝ} {f : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hν : ν < (n : ℝ)) (ht : t ∈ Ioo a b)
    (hg : ContDiffAt ℝ n
      (riemannLiouvilleIntegral ((n : ℝ) - ν) (Ψ a)
        (f ∘ IsPsiScale.invFun Ψ a b)) (Ψ t)) :
    psiRiemannLiouvilleDerivOrder Ψ n ν a f t =
      riemannLiouvilleDerivOrder n ν (Ψ a) (f ∘ IsPsiScale.invFun Ψ a b) (Ψ t) := by
  have hfun : unitalRiemannLiouvilleIntegral ((n : ℝ) - ν) (Ψ a)
      (f ∘ IsPsiScale.invFun Ψ a b) =
      riemannLiouvilleIntegral ((n : ℝ) - ν) (Ψ a)
        (f ∘ IsPsiScale.invFun Ψ a b) :=
    funext fun w ↦ unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hν) _ _ w
  rw [psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht (by rwa [hfun]),
    hfun, riemannLiouvilleDerivOrder_def]

/-- Conjugation of `psiRiemannLiouvilleDeriv` with classical `riemannLiouvilleDerivGeneral`. -/
theorem psiRiemannLiouvilleDeriv_eq_riemannLiouvilleDerivGeneral_comp_invFun
    {Ψ : ℝ → ℝ} {ν a b t : ℝ} {f : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ (Nat.floor ν + 1) Ψ (Icc a b))
    (ht : t ∈ Ioo a b)
    (hg : ContDiffAt ℝ (Nat.floor ν + 1)
      (riemannLiouvilleIntegral (((Nat.floor ν + 1 : ℕ) : ℝ) - ν) (Ψ a)
        (f ∘ IsPsiScale.invFun Ψ a b)) (Ψ t)) :
    psiRiemannLiouvilleDeriv Ψ ν a f t =
      riemannLiouvilleDerivGeneral ν (Ψ a) (f ∘ IsPsiScale.invFun Ψ a b) (Ψ t) :=
  psiRiemannLiouvilleDerivOrder_eq_riemannLiouvilleDerivOrder_comp_invFun hΨ hΨcd
    (by exact_mod_cast Nat.lt_floor_add_one ν) ht hg

end Conjugation

/-! ### 3. Left-Inversion $D_{a^+}^{n, \alpha; \Psi} I_{a^+}^{\alpha; \Psi} u = u$ -/

section LeftInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma psiRiemannLiouvilleIntegral_comp_invFun_eqOn_Icc
    {Ψ : ℝ → ℝ} {α a b : ℝ} {u : ℝ → E} (hΨ : IsPsiScale Ψ a b) :
    EqOn (psiRiemannLiouvilleIntegral Ψ α a u ∘ IsPsiScale.invFun Ψ a b)
      (riemannLiouvilleIntegral α (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b)) (Icc (Ψ a) (Ψ b)) := by
  intro w hw
  simp only [Function.comp_apply,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ (hΨ.invFun_mem_Icc hw),
    hΨ.apply_invFun hw]

private lemma unitalRiemannLiouvilleIntegral_sub_psiRiemannLiouvilleIntegral_eqOn_Icc
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b : ℝ} {u : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ))
    (hu : ContinuousOn u (Icc a b)) :
    EqOn (unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
        (psiRiemannLiouvilleIntegral Ψ α a u ∘ IsPsiScale.invFun Ψ a b))
      (riemannLiouvilleIntegral (n : ℝ) (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b))
      (Icc (Ψ a) (Ψ b)) := by
  have hu_inv : ContinuousOn (u ∘ IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) :=
    hu.comp hΨ.continuousOn_invFun fun w hw ↦ hΨ.invFun_mem_Icc hw
  intro w hw
  rcases hαn.eq_or_lt with rfl | hα_lt
  · simp only [sub_self, unitalRiemannLiouvilleIntegral_zero_order]
    exact psiRiemannLiouvilleIntegral_comp_invFun_eqOn_Icc hΨ hw
  · have hna : 0 < (n : ℝ) - α := sub_pos.mpr hα_lt
    rw [unitalRiemannLiouvilleIntegral_of_pos hna]
    have hcongr : riemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
        (psiRiemannLiouvilleIntegral Ψ α a u ∘ IsPsiScale.invFun Ψ a b) w =
        riemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
          (riemannLiouvilleIntegral α (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b)) w := by
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      exact psiRiemannLiouvilleIntegral_comp_invFun_eqOn_Icc hΨ
        ⟨hz.1.le, hz.2.le.trans hw.2⟩
    rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral hna hα₀ hu_inv hw,
      sub_add_cancel]

/-- **Left-inversion for order-$n$ $\Psi$-Riemann–Liouville fractional derivatives**:
for $n \ge 1$, $0 < \alpha \le n$, $\Psi \in C^n([a, b])$ with $\Psi' > 0$,
$u \in C([a, b]; E)$, and $t \in (a, b)$,
$(D_{a^+}^{n, \alpha; \Psi} (I_{a^+}^{\alpha; \Psi} u))(t) = u(t)$. -/
theorem psiRiemannLiouvilleDerivOrder_psiRiemannLiouvilleIntegral
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hn : 1 ≤ n) (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ))
    (hu : ContinuousOn u (Icc a b)) (ht : t ∈ Ioo a b) :
    psiRiemannLiouvilleDerivOrder Ψ n α a (psiRiemannLiouvilleIntegral Ψ α a u) t = u t := by
  have hu_inv : ContinuousOn (u ∘ IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) :=
    hu.comp hΨ.continuousOn_invFun fun w hw ↦ hΨ.invFun_mem_Icc hw
  have hΨt : Ψ t ∈ Ioo (Ψ a) (Ψ b) :=
    hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
  have hev : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
      (psiRiemannLiouvilleIntegral Ψ α a u ∘ IsPsiScale.invFun Ψ a b) =ᶠ[𝓝 (Ψ t)]
      riemannLiouvilleIntegral (n : ℝ) (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b) := by
    filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
    exact unitalRiemannLiouvilleIntegral_sub_psiRiemannLiouvilleIntegral_eqOn_Icc
      hΨ hα₀ hαn hu (Ioo_subset_Icc_self hw)
  have hcd_rhs : ContDiffAt ℝ n
      (riemannLiouvilleIntegral (n : ℝ) (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b)) (Ψ t) :=
    (contDiffOn_riemannLiouvilleIntegral_nat hn hu_inv).contDiffAt
      (isOpen_Ioo.mem_nhds hΨt)
  rw [psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht
      (hcd_rhs.congr_of_eventuallyEq hev),
    hev.iteratedDeriv_eq n, iteratedDeriv_riemannLiouvilleIntegral_nat hn hu_inv hΨt,
    Function.comp_apply, hΨ.invFun_apply (Ioo_subset_Icc_self ht)]

/-- **Left-inversion for the canonical $\Psi$-Riemann–Liouville fractional derivative**:
for $\alpha > 0$, $\Psi \in C^{\lfloor \alpha \rfloor_+ + 1}([a, b])$ with $\Psi' > 0$,
$u \in C([a, b]; E)$, and $t \in (a, b)$,
$(D_{a^+}^{\alpha; \Psi} (I_{a^+}^{\alpha; \Psi} u))(t) = u(t)$. -/
theorem psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral
    {Ψ : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ (Nat.floor α + 1) Ψ (Icc a b))
    (hα₀ : 0 < α) (hu : ContinuousOn u (Icc a b)) (ht : t ∈ Ioo a b) :
    psiRiemannLiouvilleDeriv Ψ α a (psiRiemannLiouvilleIntegral Ψ α a u) t = u t :=
  psiRiemannLiouvilleDerivOrder_psiRiemannLiouvilleIntegral hΨ hΨcd
    (Nat.le_add_left 1 _) hα₀ (by exact_mod_cast (Nat.lt_floor_add_one α).le) hu ht

end LeftInversion

/-! ### 4. Kernel Annihilation and Kernel / Nonhomogeneous Inversion Characterization -/

section KernelAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma unitalRiemannLiouvilleIntegral_congr {μ a t : ℝ} {f g : ℝ → E}
    (hat : a < t) (h : EqOn f g (Ioc a t)) :
    unitalRiemannLiouvilleIntegral μ a f t =
      unitalRiemannLiouvilleIntegral μ a g t := by
  by_cases hμ : μ = 0
  · subst hμ; simp [h ⟨hat, le_rfl⟩]
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalRiemannLiouvilleIntegral_of_ne_zero hμ]
    exact riemannLiouvilleIntegral_congr (h.mono Ioo_subset_Ioc_self)

private lemma unitalRiemannLiouvilleIntegral_smul_const [CompleteSpace E]
    (μ a : ℝ) (c : ℝ → ℝ) (v : E) (w : ℝ) :
    unitalRiemannLiouvilleIntegral μ a (fun z ↦ c z • v) w =
      (unitalRiemannLiouvilleIntegral μ a c w) • v := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [unitalRiemannLiouvilleIntegral_zero_order, unitalRiemannLiouvilleIntegral_zero_order]
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalRiemannLiouvilleIntegral_of_ne_zero hμ, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    simp_rw [smul_smul]
    rw [integral_smul_const]
    simp_rw [smul_eq_mul]

/-- **Singular-kernel annihilation**: for $1 \le k \le n$, $n - 1 < \alpha \le n$,
`IsPsiScale Ψ a b` with $\Psi \in C^n([a, b])$, $v \in E$, and $t \in (a, b)$,
$(D_{a^+}^{n, \alpha; \Psi}(s \mapsto (\Psi(s) - \Psi(a))^{\alpha - k} \bullet v))(t) = 0$. -/
theorem psiRiemannLiouvilleDerivOrder_sub_rpow_eq_zero
    {k n : ℕ} {Ψ : ℝ → ℝ} {α a b t : ℝ} {v : E}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b)) (ht : t ∈ Ioo a b) :
    psiRiemannLiouvilleDerivOrder Ψ n α a
      (fun s ↦ (Ψ s - Ψ a) ^ (α - (k : ℝ)) • v) t = 0 := by
  let f : ℝ → E := fun s ↦ (Ψ s - Ψ a) ^ (α - (k : ℝ)) • v
  let C : ℝ := Real.Gamma (α - (k : ℝ) + 1) / Real.Gamma ((n : ℝ) - (k : ℝ) + 1)
  let g : ℝ → E := fun w ↦ (C * (w - Ψ a) ^ (n - k)) • v
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hna : 0 ≤ (n : ℝ) - α := sub_nonneg.mpr hα_hi
  have hβ : 0 < α - (k : ℝ) + 1 := by linarith
  have hΨt : Ψ t ∈ Ioo (Ψ a) (Ψ b) :=
    hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
  by_cases hE_and : CompleteSpace E ∨ α = (n : ℝ)
  · have heq : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
        (f ∘ IsPsiScale.invFun Ψ a b) =ᶠ[𝓝 (Ψ t)] g := by
      rcases hE_and with hE | rfl
      · filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
        have hcongr : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
            (f ∘ IsPsiScale.invFun Ψ a b) w =
            unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
              (fun z ↦ (z - Ψ a) ^ ((α - (k : ℝ) + 1) - 1) • v) w := by
          refine unitalRiemannLiouvilleIntegral_congr hw.1 fun z hz ↦ ?_
          have hz_cc : z ∈ Icc (Ψ a) (Ψ b) := ⟨hz.1.le, hz.2.trans hw.2.le⟩
          simp only [Function.comp_apply, f, hΨ.apply_invFun hz_cc, add_sub_cancel_right]
        rw [hcongr, unitalRiemannLiouvilleIntegral_smul_const,
          unitalRiemannLiouvilleIntegral_sub_rpow hna hβ hw.1]
        have hexp1 : α - (k : ℝ) + 1 + ((n : ℝ) - α) = (n : ℝ) - (k : ℝ) + 1 := by ring
        have hexp2 : (n : ℝ) - (k : ℝ) + 1 - 1 = ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkn]; ring
        rw [hexp1, hexp2, Real.rpow_natCast]
      · filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
        have hw_cc : w ∈ Icc (Ψ a) (Ψ b) := Ioo_subset_Icc_self hw
        have hG : Real.Gamma ((n : ℝ) - (k : ℝ) + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith)).ne'
        rw [sub_self, unitalRiemannLiouvilleIntegral_zero_order]
        simp only [Function.comp_apply, f, hΨ.apply_invFun hw_cc, g, C, div_self hG, one_mul]
        rw [show (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) by rw [Nat.cast_sub hkn],
          Real.rpow_natCast]
    have hg_cd : ContDiffAt ℝ n g (Ψ t) := by
      have hg_smooth : ContDiff ℝ n g :=
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow (n - k))).smul contDiff_const
      exact hg_smooth.contDiffAt
    rw [psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht
        (hg_cd.congr_of_eventuallyEq heq),
      heq.iteratedDeriv_eq n]
    have hev_rpow : g =ᶠ[𝓝 (Ψ t)]
        fun w ↦ (C * (w - Ψ a) ^ ((n - k : ℕ) : ℝ)) • v := by
      filter_upwards with w
      simp [g, Real.rpow_natCast]
    rw [hev_rpow.iteratedDeriv_eq n, iteratedDeriv_smul_const
        ((contDiffAt_const.mul (contDiffAt_sub_rpow (n := (n : ℕ∞ω)) hΨt.1))),
      iteratedDeriv_const_mul_field, iteratedDeriv_sub_rpow n ((n - k : ℕ) : ℝ) hΨt.1]
    have hprod : ∏ j ∈ Finset.range n, (((n - k : ℕ) : ℝ) - (j : ℝ)) = 0 :=
      Finset.prod_eq_zero (i := n - k) (Finset.mem_range.mpr (by omega)) (sub_self _)
    rw [hprod, zero_mul, mul_zero, zero_smul]
  · rw [not_or] at hE_and
    have hE : ¬ CompleteSpace E := hE_and.1
    have hne : (n : ℝ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hE_and.2)
    have hzero_int : unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a f = 0 := by
      ext s
      rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hne, psiRiemannLiouvilleIntegral_def,
        integral_of_not_completeSpace hE, Pi.zero_apply]
    rw [psiRiemannLiouvilleDerivOrder_def, hzero_int, iteratedPsiDerivStep_zero_fun]

private lemma eq_sum_sub_rpow_of_iteratedDeriv_eq_zero_aux
    {c d : ℝ} (hcd : c < d) :
    ∀ (m : ℕ) {g : ℝ → E},
      ContDiffOn ℝ m g (Icc c d) →
      ContDiffOn ℝ (m + 1 : ℕ) g (Ioo c d) →
      (∀ w ∈ Ioo c d, iteratedDeriv (m + 1) g w = 0) →
      ∃ coeff : Fin (m + 1) → E, ∀ w ∈ Icc c d,
        g w = ∑ k : Fin (m + 1), ((w - c) ^ (m - k.val)) • coeff k
  | 0, g, hg0, hg1, hzero => by
    have hg_cont : ContinuousOn g (Icc c d) := contDiffOn_zero.mp hg0
    have hg_diff : DifferentiableOn ℝ g (Ioo c d) := hg1.differentiableOn one_ne_zero
    have hfderiv : ∀ w ∈ Ioo c d, fderivWithin ℝ g (Ioo c d) w = 0 := fun w hw ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioo hw]
      refine ContinuousLinearMap.ext_ring ?_
      change deriv g w = 0
      rw [← iteratedDeriv_one, hzero w hw]
    let y₀ : ℝ := (c + d) / 2
    have hy₀ : y₀ ∈ Ioo c d := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    have hconst_oo : ∀ w ∈ Ioo c d, g w = g y₀ := fun w hw ↦
      (convex_Ioo c d).is_const_of_fderivWithin_eq_zero hg_diff hfderiv hw hy₀
    have hgc : g c = g y₀ :=
      tendsto_nhds_unique
        ((hg_cont c ⟨le_rfl, hcd.le⟩).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hcd) Ioo_subset_Icc_self)))
        (tendsto_const_nhds.congr'
          (eventuallyEq_of_mem (Ioo_mem_nhdsGT hcd) fun w hw ↦ (hconst_oo w hw).symm))
    have hgd : g d = g y₀ :=
      tendsto_nhds_unique
        ((hg_cont d ⟨hcd.le, le_rfl⟩).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hcd) Ioo_subset_Icc_self)))
        (tendsto_const_nhds.congr'
          (eventuallyEq_of_mem (Ioo_mem_nhdsLT hcd) fun w hw ↦ (hconst_oo w hw).symm))
    refine ⟨fun _ ↦ g c, fun w hw ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, tsub_zero, pow_zero, one_smul]
    rcases hw.1.eq_or_lt with rfl | hcw
    · rfl
    · rcases hw.2.eq_or_lt with rfl | hwd
      · exact hgd.trans hgc.symm
      · exact (hconst_oo w ⟨hcw, hwd⟩).trans hgc.symm
  | m + 1, g, hg0, hg1, hzero => by
    let g' : ℝ → E := derivWithin g (Icc c d)
    have hg'_0 : ContDiffOn ℝ m g' (Icc c d) :=
      hg0.derivWithin (uniqueDiffOn_Icc hcd) (by norm_cast)
    have hg_deriv_oo : ContDiffOn ℝ (m + 1 : ℕ) (deriv g) (Ioo c d) :=
      hg1.deriv_of_isOpen isOpen_Ioo (by norm_cast)
    have hg'_eq_deriv : EqOn g' (deriv g) (Ioo c d) := fun w hw ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2)
    have hg'_1 : ContDiffOn ℝ (m + 1 : ℕ) g' (Ioo c d) :=
      hg_deriv_oo.congr hg'_eq_deriv
    have hg'_zero : ∀ w ∈ Ioo c d, iteratedDeriv (m + 1) g' w = 0 := fun w hw ↦ by
      have hev : g' =ᶠ[𝓝 w] deriv g :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) hg'_eq_deriv
      rw [hev.iteratedDeriv_eq (m + 1), ← iteratedDeriv_succ']
      exact hzero w hw
    obtain ⟨coeff', hcoeff'⟩ :=
      eq_sum_sub_rpow_of_iteratedDeriv_eq_zero_aux hcd m hg'_0 hg'_1 hg'_zero
    let P : ℝ → E := fun w ↦
      g c + ∑ k : Fin (m + 1),
        ((w - c) ^ (m + 1 - k.val) / ((m + 1 - k.val : ℕ) : ℝ)) • coeff' k
    have hP_deriv : ∀ w : ℝ,
        HasDerivAt P (∑ k : Fin (m + 1), ((w - c) ^ (m - k.val)) • coeff' k) w := fun w ↦ by
      have hsum : HasDerivAt (fun x ↦ ∑ k : Fin (m + 1),
            ((x - c) ^ (m + 1 - k.val) / ((m + 1 - k.val : ℕ) : ℝ)) • coeff' k)
          (∑ k : Fin (m + 1), ((w - c) ^ (m - k.val)) • coeff' k) w := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hk_lt : k.val < m + 1 := k.isLt
        have hdeg : m + 1 - k.val = (m - k.val) + 1 := by omega
        have hden : ((m + 1 - k.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : HasDerivAt (fun x : ℝ ↦ (x - c) ^ (m + 1 - k.val))
            (((m + 1 - k.val : ℕ) : ℝ) * (w - c) ^ (m - k.val) * 1) w := by
          simpa [hdeg] using ((hasDerivAt_id' w).sub_const c).fun_pow (m + 1 - k.val)
        refine ((hpow.div_const _).smul_const (coeff' k)).congr_deriv ?_
        congr 1
        field_simp [hden]
      simpa [P] using (hasDerivAt_const w (g c)).fun_add hsum
    have hP_diff : DifferentiableOn ℝ P (Icc c d) := fun w _ ↦
      (hP_deriv w).differentiableAt.differentiableWithinAt
    have hg_diff : DifferentiableOn ℝ g (Icc c d) :=
      hg0.differentiableOn (by simp)
    have hderiv_eq : EqOn (derivWithin g (Icc c d)) (derivWithin P (Icc c d)) (Ico c d) := by
      intro w hw
      have hw_cc : w ∈ Icc c d := Ico_subset_Icc_self hw
      rw [(hP_deriv w).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd w hw_cc),
        ← hcoeff' w hw_cc]
    have hPc : g c = P c := by
      have hsum0 : ∑ k : Fin (m + 1),
          ((c - c) ^ (m + 1 - k.val) / ((m + 1 - k.val : ℕ) : ℝ)) • coeff' k = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hpos : m + 1 - k.val ≠ 0 := by omega
        rw [sub_self, zero_pow hpos, zero_div, zero_smul]
      dsimp only [P]
      rw [hsum0, add_zero]
    have hg_eq_P : ∀ w ∈ Icc c d, g w = P w := eq_of_derivWithin_eq hg_diff hP_diff hderiv_eq hPc
    let coeff : Fin (m + 2) → E :=
      Fin.snoc (fun k : Fin (m + 1) ↦ ((m + 1 - k.val : ℕ) : ℝ)⁻¹ • coeff' k) (g c)
    refine ⟨coeff, fun w hw ↦ ?_⟩
    rw [hg_eq_P w hw, Fin.sum_univ_castSucc]
    simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      tsub_self, pow_zero, one_smul, P]
    rw [add_comm (g c)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]

/-- Polynomial kernel characterization for `iteratedDeriv n g = 0` on $(c, d)$ when
$g \in C^{n - 1}([c, d]; E) \cap C^n((c, d); E)$ ($n \ge 1$). -/
theorem eq_sum_sub_rpow_of_iteratedDeriv_eq_zero
    {n : ℕ} {c d : ℝ} {g : ℝ → E}
    (hn : 1 ≤ n) (hcd : c < d)
    (hg0 : ContDiffOn ℝ (n - 1 : ℕ) g (Icc c d))
    (hg1 : ContDiffOn ℝ n g (Ioo c d))
    (hzero : ∀ w ∈ Ioo c d, iteratedDeriv n g w = 0) :
    ∃ coeff : Fin n → E, ∀ w ∈ Icc c d,
      g w = ∑ k : Fin n, ((w - c) ^ (n - 1 - k.val)) • coeff k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact eq_sum_sub_rpow_of_iteratedDeriv_eq_zero_aux hcd m (by simpa using hg0) hg1 hzero

private lemma continuousOn_Icc_riemannLiouvilleIntegral_one_aux
    [CompleteSpace E] {c d : ℝ} {v : ℝ → E} (hcd : c < d) (hv : ContinuousOn v (Icc c d)) :
    ∀ w ∈ Icc c d,
      HasDerivWithinAt (riemannLiouvilleIntegral 1 c v) (v w) (Icc c d) w := by
  let clamp : ℝ → ℝ := fun z ↦ max c (min d z)
  have hmem : ∀ z, clamp z ∈ Icc c d := fun z ↦ ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩
  have hv_ext_cont : Continuous fun z ↦ v (clamp z) :=
    hv.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hv_ext_eq : EqOn (fun z ↦ v (clamp z)) v (Icc c d) := fun z hz ↦ by
    simp [clamp, min_eq_right hz.2, max_eq_right hz.1]
  have hrl_eq : EqOn (riemannLiouvilleIntegral 1 c v) (fun y ↦ ∫ z in c..y, v (clamp z))
      (Icc c d) := fun y hy ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1]
    exact intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le hy.1] at hz
      exact (hv_ext_eq ⟨hz.1, hz.2.trans hy.2⟩).symm
  intro w hw
  have hderiv_ext : HasDerivWithinAt (fun y ↦ ∫ z in c..y, v (clamp z))
      (v (clamp w)) (Icc c d) w := by
    rcases hw.1.eq_or_lt with hcw_eq | _
    · rw [← hcw_eq]
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici c) (t := Ioi c)
        (hv_ext_cont.intervalIntegrable c c)
        hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hv_ext_cont.continuousAt.continuousWithinAt).mono Icc_subset_Ici_self
    · rcases hw.2.eq_or_lt with hwd_eq | _
      · rw [hwd_eq]
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic d) (t := Iic d)
          (hv_ext_cont.intervalIntegrable c d)
          hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hv_ext_cont.continuousAt.continuousWithinAt).mono Icc_subset_Iic_self
      · exact (intervalIntegral.integral_hasDerivAt_right
          (hv_ext_cont.intervalIntegrable c w)
          hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hv_ext_cont.continuousAt).hasDerivWithinAt
  have hvw : v (clamp w) = v w := hv_ext_eq hw
  rw [hvw] at hderiv_ext
  exact hderiv_ext.congr hrl_eq (hrl_eq hw)

private lemma contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux [CompleteSpace E]
    {c d : ℝ} (hcd : c < d) :
    ∀ (m : ℕ) {v : ℝ → E}, ContinuousOn v (Icc c d) →
      ContDiffOn ℝ (m + 1 : ℕ) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) c v) (Icc c d)
  | 0, v, hv => by
    simp only [zero_add, Nat.cast_one]
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    have hd := continuousOn_Icc_riemannLiouvilleIntegral_one_aux hcd hv
    refine ⟨fun w hw ↦ (hd w hw).differentiableWithinAt, ?_⟩
    exact hv.congr fun w hw ↦ (hd w hw).derivWithin (uniqueDiffOn_Icc hcd w hw)
  | m + 1, v, hv => by
    have ih := contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux hcd m hv
    let G : ℝ → E := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) c v
    have hG_cont : ContinuousOn G (Icc c d) :=
      continuousOn_riemannLiouvilleIntegral (by positivity) hcd.le hv
    have hG1_eq : EqOn (riemannLiouvilleIntegral ((m + 1 + 1 : ℕ) : ℝ) c v)
        (riemannLiouvilleIntegral 1 c G) (Icc c d) := fun y hy ↦ by
      rw [show ((m + 1 + 1 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by positivity) hv hy]
    have hd1 := continuousOn_Icc_riemannLiouvilleIntegral_one_aux hcd hG_cont
    have hd : ∀ w ∈ Icc c d,
        HasDerivWithinAt (riemannLiouvilleIntegral ((m + 1 + 1 : ℕ) : ℝ) c v)
          (G w) (Icc c d) w :=
      fun w hw ↦ (hd1 w hw).congr hG1_eq (hG1_eq hw)
    rw [show (((m + 1 + 1 : ℕ) : ℕ∞ω)) = ((m + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    refine ⟨fun w hw ↦ (hd w hw).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact ih.congr fun w hw ↦ (hd w hw).derivWithin (uniqueDiffOn_Icc hcd w hw)

private lemma contDiffOn_Icc_riemannLiouvilleIntegral_nat [CompleteSpace E]
    {n : ℕ} {c d : ℝ} {v : ℝ → E}
    (hn : 1 ≤ n) (hcd : c < d) (hv : ContinuousOn v (Icc c d)) :
    ContDiffOn ℝ n (riemannLiouvilleIntegral (n : ℝ) c v) (Icc c d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux hcd m hv

private lemma memWeightedContinuousOn_finset_sum {ι : Type*} (s : Finset ι)
    {μ c d : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, MemWeightedContinuousOn μ c d (f i)) :
    MemWeightedContinuousOn μ c d (fun w ↦ ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using MemWeightedContinuousOn.zero_fun (E := E) μ c d
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

private lemma riemannLiouvilleIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {μ c w : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable μ c (f i) w) :
    RiemannLiouvilleIntegrable μ c (fun z ↦ ∑ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change RiemannLiouvilleIntegrable μ c (0 : ℝ → E) w
    exact riemannLiouvilleIntegrable_zero μ c w
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    change RiemannLiouvilleIntegrable μ c (f i + fun z ↦ ∑ j ∈ s, f j z) w
    exact h1.add h2

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {μ c w : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable μ c (f i) w) :
    riemannLiouvilleIntegral μ c (fun z ↦ ∑ i ∈ s, f i z) w =
      ∑ i ∈ s, riemannLiouvilleIntegral μ c (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [riemannLiouvilleIntegral_def]
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, RiemannLiouvilleIntegrable μ c (f j) w :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int := riemannLiouvilleIntegrable_finset_sum s h2
    have hadd := riemannLiouvilleIntegral_add h1 hsum_int
    simp_rw [Finset.sum_insert hi]
    rw [show (fun z ↦ f i z + ∑ j ∈ s, f j z) = f i + fun z ↦ ∑ j ∈ s, f j z from rfl,
      hadd, ih h2]

/-- **Kernel characterization for $D_{a^+}^{n, \alpha; \Psi} u = 0$** (extension form):
if $n \ge 1$, $n - 1 < \alpha \le n$, `IsPsiScale Ψ a b`, $\Psi \in C^n([a, b])$,
$u \in C_{n - \alpha; \Psi}([a, b]; E)$, $g$ agrees with
$\widetilde{I}_{a^+}^{n - \alpha; \Psi} u \circ \Psi^{-1}$ on $(\Psi(a), \Psi(b)]$ with
$g \in C^{n - 1}([\Psi(a), \Psi(b)]; E) \cap C^n((\Psi(a), \Psi(b)); E)$, and
$(D_{a^+}^{n, \alpha; \Psi} u)(t) = 0$ on $(a, b)$, then
$u(t) = \sum_{k = 0}^{n - 1} (\Psi(t) - \Psi(a))^{\alpha - (k + 1)} \bullet c_k$ on $(a, b]$. -/
theorem eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn
    [CompleteSpace E]
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b : ℝ} {u g : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b u)
    (hg_eq : EqOn g
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Ioc (Ψ a) (Ψ b)))
    (hg_cd0 : ContDiffOn ℝ (n - 1 : ℕ) g (Icc (Ψ a) (Ψ b)))
    (hg_cdn : ContDiffOn ℝ n g (Ioo (Ψ a) (Ψ b)))
    (hzero : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder Ψ n α a u t = 0) :
    ∃ c : Fin n → E, ∀ t ∈ Ioc a b,
      u t = ∑ k : Fin n, (Ψ t - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ)) • c k := by
  let v : ℝ → E := u ∘ IsPsiScale.invFun Ψ a b
  have hg_unital : ∀ w ∈ Ioc (Ψ a) (Ψ b),
      g w = unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) v w := fun w hw ↦ by
    have hw_cc := Ioc_subset_Icc_self hw
    rw [hg_eq hw, Function.comp_apply,
      unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (hΨ.invFun_mem_Icc hw_cc),
      hΨ.apply_invFun hw_cc]
  have hg_deriv_zero : ∀ w ∈ Ioo (Ψ a) (Ψ b), iteratedDeriv n g w = 0 := fun w hw ↦ by
    have ht : IsPsiScale.invFun Ψ a b w ∈ Ioo a b := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    have hΨt : Ψ (IsPsiScale.invFun Ψ a b w) = w := hΨ.apply_invFun (Ioo_subset_Icc_self hw)
    have hev : g =ᶠ[𝓝 w] unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) v := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
      exact hg_unital z (Ioo_subset_Ioc_self hz)
    have hcd_g : ContDiffAt ℝ n g w := hg_cdn.contDiffAt (isOpen_Ioo.mem_nhds hw)
    have hcd_u : ContDiffAt ℝ n (unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) v)
        (Ψ (IsPsiScale.invFun Ψ a b w)) := by
      rw [hΨt]
      exact hcd_g.congr_of_eventuallyEq hev.symm
    rw [hev.iteratedDeriv_eq n, ← hΨt,
      ← psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht hcd_u, hzero _ ht]
  obtain ⟨coeff, hcoeff⟩ :=
    eq_sum_sub_rpow_of_iteratedDeriv_eq_zero hn hΨ.map_lt hg_cd0 hg_cdn hg_deriv_zero
  rcases hα_hi.eq_or_lt with rfl | hα_lt
  · refine ⟨coeff, fun t ht ↦ ?_⟩
    have hΨt_oc : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
      hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    have hu_eq : u t = g (Ψ t) := by
      rw [hg_unital _ hΨt_oc, sub_self, unitalRiemannLiouvilleIntegral_zero_order]
      dsimp only [v]
      rw [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)]
    rw [hu_eq, hcoeff _ (Ioc_subset_Icc_self hΨt_oc)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.val + 1 ≤ n := k.isLt
    have hexp : (n : ℝ) - ((k.val + 1 : ℕ) : ℝ) = ((n - 1 - k.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · have hna_pos : 0 < (n : ℝ) - α := sub_pos.mpr hα_lt
    have hna_lt : (n : ℝ) - α < 1 := by linarith
    let c : Fin n → E := fun k ↦
      (Real.Gamma ((n : ℝ) - (k.val : ℝ)) / Real.Gamma (α - (k.val : ℝ))) • coeff k
    let term : Fin n → ℝ → E := fun k w ↦ (w - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ)) • c k
    let s_fun : ℝ → E := fun w ↦ ∑ k : Fin n, term k w
    have hv_mem : MemWeightedContinuousOn ((n : ℝ) - α) (Ψ a) (Ψ b) v :=
      (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hu_mem
    have hterm_mem : ∀ k : Fin n,
        MemWeightedContinuousOn ((n : ℝ) - α) (Ψ a) (Ψ b) (term k) := fun k ↦ by
      have hk_le : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
        have hk1 : k.val ≤ n - 1 := by omega
        have h1 : (k.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
        rwa [Nat.cast_sub hn, Nat.cast_one] at h1
      refine (memWeightedContinuousOn_sub_rpow_smul (δ := α - (k.val : ℝ))
        (by linarith) (c k)).congr fun w _ ↦ ?_
      dsimp only [term]
      congr 2
      push_cast
      ring
    have hs_mem : MemWeightedContinuousOn ((n : ℝ) - α) (Ψ a) (Ψ b) s_fun :=
      memWeightedContinuousOn_finset_sum Finset.univ fun k _ ↦ hterm_mem k
    have hI_zero : ∀ w ∈ Ioc (Ψ a) (Ψ b),
        riemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (v - s_fun) w = 0 := fun w hw ↦ by
      have hw_cc := Ioc_subset_Icc_self hw
      have hv_int :=
        riemannLiouvilleIntegrable_of_memWeightedContinuousOn hna_pos hna_lt hv_mem hw_cc
      have hs_int :=
        riemannLiouvilleIntegrable_of_memWeightedContinuousOn hna_pos hna_lt hs_mem hw_cc
      have hterm_int : ∀ k : Fin n,
          RiemannLiouvilleIntegrable ((n : ℝ) - α) (Ψ a) (term k) w := fun k ↦
        riemannLiouvilleIntegrable_of_memWeightedContinuousOn hna_pos hna_lt (hterm_mem k) hw_cc
      have hrl_v : riemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) v w =
          ∑ k : Fin n, ((w - Ψ a) ^ (n - 1 - k.val)) • coeff k := by
        rw [← unitalRiemannLiouvilleIntegral_of_pos hna_pos, ← hg_unital w hw, hcoeff w hw_cc]
      have hrl_s : riemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) s_fun w =
          ∑ k : Fin n, ((w - Ψ a) ^ (n - 1 - k.val)) • coeff k := by
        rw [riemannLiouvilleIntegral_finset_sum Finset.univ fun k _ ↦ hterm_int k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hΨw : Ψ a < w := hw.1
        have hk_lt : k.val < n := k.isLt
        have hk_le_real : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
          have : k.val ≤ n - 1 := by omega
          have h1 : (k.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hn, Nat.cast_one] at h1
        have hαk_pos : 0 < α - (k.val : ℝ) := by linarith
        have hnk_pos : 0 < (n : ℝ) - (k.val : ℝ) := by linarith
        have hG1 : Real.Gamma (α - (k.val : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαk_pos).ne'
        have hG2 : Real.Gamma ((n : ℝ) - (k.val : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hnk_pos).ne'
        dsimp only [term]
        rw [riemannLiouvilleIntegral_def]
        simp_rw [smul_smul]
        rw [integral_smul_const]
        have hscal : (∫ z in Ioo (Ψ a) w, ((w - z) ^ ((n : ℝ) - α - 1) /
              Real.Gamma ((n : ℝ) - α)) * (z - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ))) =
            Real.Gamma (α - (k.val : ℝ)) / Real.Gamma ((n : ℝ) - (k.val : ℝ)) *
              (w - Ψ a) ^ (n - 1 - k.val) := by
          have hsub := riemannLiouvilleIntegral_sub_rpow hna_pos
            (β := α - ((k.val + 1 : ℕ) : ℝ)) (by push_cast; linarith) hΨw
          rw [riemannLiouvilleIntegral_def] at hsub
          simp_rw [smul_eq_mul] at hsub
          have h1 : α - ((k.val + 1 : ℕ) : ℝ) + 1 = α - (k.val : ℝ) := by push_cast; ring
          have h2 : (n : ℝ) - α + (α - ((k.val + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) - (k.val : ℝ) := by
            push_cast; ring
          have h3 : (n : ℝ) - α + (α - ((k.val + 1 : ℕ) : ℝ)) = ((n - 1 - k.val : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
            push_cast; ring
          rwa [h1, h2, h3, Real.rpow_natCast] at hsub
        rw [hscal]
        dsimp only [c]
        rw [smul_smul]
        congr 1
        field_simp [hG1, hG2]
      rw [riemannLiouvilleIntegral_sub hv_int hs_int, hrl_v, hrl_s, sub_self]
    have hzero_vs := eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn
      hna_pos hna_lt hna_lt (hv_mem.sub hs_mem) hI_zero
    refine ⟨c, fun t ht ↦ ?_⟩
    have hΨt_oc : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
      hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    have hsub := sub_eq_zero.mp (hzero_vs hΨt_oc)
    simpa [v, s_fun, term, hΨ.invFun_apply (Ioc_subset_Icc_self ht)] using hsub

/-- **Kernel characterization for $D_{a^+}^{n, \alpha; \Psi} u = 0$**:
for $n \ge 1$, $n - 1 < \alpha \le n$, `IsPsiScale Ψ a b` with $\Psi \in C^n([a, b])$,
$u \in C_{n - \alpha; \Psi}([a, b]; E)$, if
$\widetilde{I}_{a^+}^{n - \alpha; \Psi} u \circ \Psi^{-1}$ is $C^{n - 1}$ on
$[\Psi(a), \Psi(b)]$ and $C^n$ on $(\Psi(a), \Psi(b))$ and
$(D_{a^+}^{n, \alpha; \Psi} u)(t) = 0$ for all $t \in (a, b)$, then
$u(t) = \sum_{k = 0}^{n - 1} (\Psi(t) - \Psi(a))^{\alpha - (k + 1)} \bullet c_k$ on $(a, b]$. -/
theorem eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero
    [CompleteSpace E]
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b : ℝ} {u : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b u)
    (hg_cd0 : ContDiffOn ℝ (n - 1 : ℕ)
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Icc (Ψ a) (Ψ b)))
    (hg_cdn : ContDiffOn ℝ n
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Ioo (Ψ a) (Ψ b)))
    (hzero : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder Ψ n α a u t = 0) :
    ∃ c : Fin n → E, ∀ t ∈ Ioc a b,
      u t = ∑ k : Fin n, (Ψ t - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ)) • c k :=
  eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn
    hn hα_lo hα_hi hΨ hΨcd hu_mem (fun _ _ ↦ rfl) hg_cd0 hg_cdn hzero

/-- **Nonhomogeneous inversion characterization** (extension form):
under the regularity hypotheses of
`eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn`, if $h \in C([a, b]; E)$
satisfies $(D_{a^+}^{n, \alpha; \Psi} u)(t) + h(t) = 0$ for all $t \in (a, b)$, then there exists
$c : \mathrm{Fin}\,n \to E$ such that
$u(t) = -(I_{a^+}^{\alpha; \Psi} h)(t) +
\sum_{k = 0}^{n - 1} (\Psi(t) - \Psi(a))^{\alpha - (k + 1)} \bullet c_k$ for all $t \in (a, b]$. -/
theorem eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq_of_eqOn
    [CompleteSpace E]
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b : ℝ} {u g h : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b u)
    (hg_eq : EqOn g
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Ioc (Ψ a) (Ψ b)))
    (hg_cd0 : ContDiffOn ℝ (n - 1 : ℕ) g (Icc (Ψ a) (Ψ b)))
    (hg_cdn : ContDiffOn ℝ n g (Ioo (Ψ a) (Ψ b)))
    (hh : ContinuousOn h (Icc a b))
    (heq : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder Ψ n α a u t + h t = 0) :
    ∃ c : Fin n → E, ∀ t ∈ Ioc a b,
      u t = -psiRiemannLiouvilleIntegral Ψ α a h t +
        ∑ k : Fin n, (Ψ t - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ)) • c k := by
  have hα_pos : 0 < α := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let I_h : ℝ → E := psiRiemannLiouvilleIntegral Ψ α a h
  let u' : ℝ → E := u + I_h
  have hh_inv : ContinuousOn (h ∘ IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) :=
    hh.comp hΨ.continuousOn_invFun fun w hw ↦ hΨ.invFun_mem_Icc hw
  have hIh_cont : ContinuousOn I_h (Icc a b) := by
    have hc := continuousOn_riemannLiouvilleIntegral hα_pos hΨ.map_lt.le hh_inv
    refine (hc.comp hΨ.continuousOn fun t ht ↦ hΨ.image_Icc ▸ mem_image_of_mem Ψ ht).congr
      fun t ht ↦ ?_
    exact psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht
  have hIh_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b I_h :=
    MemPsiWeightedContinuousOn.of_continuousOn (sub_nonneg.mpr hα_hi) hΨ.continuousOn hIh_cont
  have hu'_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b u' :=
    hu_mem.add hIh_mem
  let G_h : ℝ → E := riemannLiouvilleIntegral (n : ℝ) (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b)
  have hGh_cd : ContDiffOn ℝ n G_h (Icc (Ψ a) (Ψ b)) :=
    contDiffOn_Icc_riemannLiouvilleIntegral_nat hn hΨ.map_lt hh_inv
  have hGh_cd0 : ContDiffOn ℝ (n - 1 : ℕ) G_h (Icc (Ψ a) (Ψ b)) :=
    hGh_cd.of_le (by exact_mod_cast Nat.sub_le n 1)
  have hGh_cdn : ContDiffOn ℝ n G_h (Ioo (Ψ a) (Ψ b)) :=
    hGh_cd.mono Ioo_subset_Icc_self
  have hIh_unital_eq : ∀ w ∈ Icc (Ψ a) (Ψ b),
      unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a I_h (IsPsiScale.invFun Ψ a b w) =
        G_h w := fun w hw ↦ by
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (hΨ.invFun_mem_Icc hw),
      hΨ.apply_invFun hw]
    exact unitalRiemannLiouvilleIntegral_sub_psiRiemannLiouvilleIntegral_eqOn_Icc
      hΨ hα_pos hα_hi hh hw
  have h_add_unital : ∀ t ∈ Icc a b,
      unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u' t =
        unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u t +
          unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a I_h t := fun t ht ↦ by
    rcases hα_hi.eq_or_lt with h_eq | h_lt
    · exact unitalPsiRiemannLiouvilleIntegral_add (Or.inl (sub_eq_zero.mpr h_eq.symm))
        (Or.inl (sub_eq_zero.mpr h_eq.symm))
    · have hna_pos : 0 < (n : ℝ) - α := sub_pos.mpr h_lt
      have hna_lt : (n : ℝ) - α < 1 := by linarith
      exact unitalPsiRiemannLiouvilleIntegral_add
        (Or.inr (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
          hΨ hna_pos hna_lt hu_mem ht))
        (Or.inr (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
          hΨ hna_pos hna_lt hIh_mem ht))
  let g' : ℝ → E := g + G_h
  have hg'_eq : EqOn g'
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u' ∘ IsPsiScale.invFun Ψ a b)
      (Ioc (Ψ a) (Ψ b)) := fun w hw ↦ by
    have hs : IsPsiScale.invFun Ψ a b w ∈ Icc a b :=
      hΨ.invFun_mem_Icc (Ioc_subset_Icc_self hw)
    dsimp only [g', Pi.add_apply, Function.comp_apply]
    rw [h_add_unital _ hs, hg_eq hw, Function.comp_apply, hIh_unital_eq w (Ioc_subset_Icc_self hw)]
  have hzero' : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder Ψ n α a u' t = 0 := fun t ht ↦ by
    have hΨt : Ψ t ∈ Ioo (Ψ a) (Ψ b) :=
      hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    have hcd_u_unital : ContDiffAt ℝ n
        (unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b))
        (Ψ t) := by
      have hev : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
          (u ∘ IsPsiScale.invFun Ψ a b) =ᶠ[𝓝 (Ψ t)] g := by
        filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
        have hw_cc := Ioo_subset_Icc_self hw
        rw [hg_eq (Ioo_subset_Ioc_self hw), Function.comp_apply,
          unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (hΨ.invFun_mem_Icc hw_cc),
          hΨ.apply_invFun hw_cc]
      exact (hg_cdn.contDiffAt (isOpen_Ioo.mem_nhds hΨt)).congr_of_eventuallyEq hev
    have hcd_Ih_unital : ContDiffAt ℝ n
        (unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (I_h ∘ IsPsiScale.invFun Ψ a b))
        (Ψ t) := by
      have hev : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
          (I_h ∘ IsPsiScale.invFun Ψ a b) =ᶠ[𝓝 (Ψ t)] G_h := by
        filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
        exact unitalRiemannLiouvilleIntegral_sub_psiRiemannLiouvilleIntegral_eqOn_Icc
          hΨ hα_pos hα_hi hh (Ioo_subset_Icc_self hw)
      exact (hGh_cdn.contDiffAt (isOpen_Ioo.mem_nhds hΨt)).congr_of_eventuallyEq hev
    have h_u'_unital : unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a)
        (u' ∘ IsPsiScale.invFun Ψ a b) =ᶠ[𝓝 (Ψ t)]
        unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (u ∘ IsPsiScale.invFun Ψ a b) +
          unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (I_h ∘ IsPsiScale.invFun Ψ a b) := by
      filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
      have hw_cc := Ioo_subset_Icc_self hw
      have hs := hΨ.invFun_mem_Icc hw_cc
      have hw_app := hΨ.apply_invFun hw_cc
      have h1 := unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun
        (h := u') (α := (n : ℝ) - α) hΨ hs
      have h2 := unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun
        (h := u) (α := (n : ℝ) - α) hΨ hs
      have h3 := unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun
        (h := I_h) (α := (n : ℝ) - α) hΨ hs
      rw [hw_app] at h1 h2 h3
      dsimp only [Pi.add_apply]
      rw [← h1, ← h2, ← h3, h_add_unital _ hs]
    have hcd_u'_unital : ContDiffAt ℝ n
        (unitalRiemannLiouvilleIntegral ((n : ℝ) - α) (Ψ a) (u' ∘ IsPsiScale.invFun Ψ a b))
        (Ψ t) :=
      (hcd_u_unital.add hcd_Ih_unital).congr_of_eventuallyEq h_u'_unital
    rw [psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht hcd_u'_unital,
      h_u'_unital.iteratedDeriv_eq n, iteratedDeriv_add hcd_u_unital hcd_Ih_unital,
      ← psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht hcd_u_unital,
      ← psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hΨ hΨcd ht hcd_Ih_unital,
      psiRiemannLiouvilleDerivOrder_psiRiemannLiouvilleIntegral hΨ hΨcd hn hα_pos hα_hi hh ht]
    exact heq t ht
  obtain ⟨c, hc⟩ := eq_sum_sub_rpow_of_psiRiemannLiouvilleDerivOrder_eq_zero_of_eqOn
    hn hα_lo hα_hi hΨ hΨcd hu'_mem hg'_eq (hg_cd0.add hGh_cd0) (hg_cdn.add hGh_cdn) hzero'
  refine ⟨c, fun t ht ↦ ?_⟩
  have ht_eq := hc t ht
  dsimp only [u', Pi.add_apply, I_h] at ht_eq
  exact eq_neg_add_of_add_eq (by rw [add_comm]; exact ht_eq)

/-- **Nonhomogeneous inversion characterization**:
for $n \ge 1$, $n - 1 < \alpha \le n$, `IsPsiScale Ψ a b` with $\Psi \in C^n([a, b])$,
$u \in C_{n - \alpha; \Psi}([a, b]; E)$ such that
$\widetilde{I}_{a^+}^{n - \alpha; \Psi} u \circ \Psi^{-1}$ is $C^{n - 1}$ on $[\Psi(a), \Psi(b)]$
and $C^n$ on $(\Psi(a), \Psi(b))$, and $h \in C([a, b]; E)$ satisfying
$(D_{a^+}^{n, \alpha; \Psi} u)(t) + h(t) = 0$ on $(a, b)$, there exists $c : \mathrm{Fin}\,n \to E$
such that
$u(t) = -(I_{a^+}^{\alpha; \Psi} h)(t) +
\sum_{k = 0}^{n - 1} (\Psi(t) - \Psi(a))^{\alpha - (k + 1)} \bullet c_k$ for all $t \in (a, b]$. -/
theorem eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq
    [CompleteSpace E]
    {n : ℕ} {Ψ : ℝ → ℝ} {α a b : ℝ} {u h : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α ≤ (n : ℝ))
    (hΨ : IsPsiScale Ψ a b) (hΨcd : ContDiffOn ℝ n Ψ (Icc a b))
    (hu_mem : MemPsiWeightedContinuousOn Ψ ((n : ℝ) - α) a b u)
    (hg_cd0 : ContDiffOn ℝ (n - 1 : ℕ)
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Icc (Ψ a) (Ψ b)))
    (hg_cdn : ContDiffOn ℝ n
      (unitalPsiRiemannLiouvilleIntegral Ψ ((n : ℝ) - α) a u ∘ IsPsiScale.invFun Ψ a b)
      (Ioo (Ψ a) (Ψ b)))
    (hh : ContinuousOn h (Icc a b))
    (heq : ∀ t ∈ Ioo a b, psiRiemannLiouvilleDerivOrder Ψ n α a u t + h t = 0) :
    ∃ c : Fin n → E, ∀ t ∈ Ioc a b,
      u t = -psiRiemannLiouvilleIntegral Ψ α a h t +
        ∑ k : Fin n, (Ψ t - Ψ a) ^ (α - ((k.val + 1 : ℕ) : ℝ)) • c k :=
  eq_neg_integral_add_sum_of_psiRiemannLiouvilleDerivOrder_eq_of_eqOn
    hn hα_lo hα_hi hΨ hΨcd hu_mem (fun _ _ ↦ rfl) hg_cd0 hg_cdn hh heq

end KernelAndInversion

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma isPsiScale_quad : IsPsiScale (fun t : ℝ ↦ t ^ 2 + t) 0 1 := by
  refine IsPsiScale.of_hasDerivAt zero_lt_one ?_ ?_ ?_
  · intro t _
    exact (differentiableAt_id.pow 2).add differentiableAt_id
  · have hd : deriv (fun t : ℝ ↦ t ^ 2 + t) = fun t : ℝ ↦ 2 * t + 1 := by
      ext t
      simp
    rw [hd]
    exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
  · intro t ht
    have hd : deriv (fun t : ℝ ↦ t ^ 2 + t) t = 2 * t + 1 := by
      simp
    rw [hd]
    linarith [ht.1]

/-- Concrete left-inversion witness on $[0, 1]$ at $\alpha = 5/2$ for $\Psi = \mathrm{id}$:
$(D_{0^+}^{5/2; \mathrm{id}} (I_{0^+}^{5/2; \mathrm{id}} 1))(1/2) = 1$. -/
private theorem psiRiemannLiouvilleDeriv_id_five_halves_witness :
    psiRiemannLiouvilleDeriv id (5 / 2) 0
      (psiRiemannLiouvilleIntegral id (5 / 2) 0 (fun _ ↦ (1 : ℝ))) (1 / 2) = 1 :=
  psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral (IsPsiScale.id zero_lt_one)
    contDiff_id.contDiffOn (by norm_num) continuousOn_const ⟨by norm_num, by norm_num⟩

/-- Concrete left-inversion witness on $[0, 1]$ at $\alpha = 5/2$ for the curved profile
$\Psi(t) = t^2 + t$:
$(D_{0^+}^{5/2; \Psi} (I_{0^+}^{5/2; \Psi} 1))(1/2) = 1$. -/
private theorem psiRiemannLiouvilleDeriv_quad_five_halves_witness :
    psiRiemannLiouvilleDeriv (fun t : ℝ ↦ t ^ 2 + t) (5 / 2) 0
      (psiRiemannLiouvilleIntegral (fun t : ℝ ↦ t ^ 2 + t) (5 / 2) 0 (fun _ ↦ (1 : ℝ)))
      (1 / 2) = 1 :=
  psiRiemannLiouvilleDeriv_psiRiemannLiouvilleIntegral isPsiScale_quad
    ((contDiff_id.pow 2).add contDiff_id).contDiffOn
    (by norm_num) continuousOn_const ⟨by norm_num, by norm_num⟩

/-- Concrete kernel annihilation and non-vacuity witness on $[0, 1]$ for $\Psi(t) = t^2 + t$,
$n = 2$, $\alpha = 3/2$: the kernel mode $u(s) = (\Psi(s) - \Psi(0))^{1/2}$ is nonzero,
belongs to $C_{1/2; \Psi}([0, 1]; \mathbb{R})$, and satisfies
$(D_{0^+}^{2, 3/2; \Psi} u)(1/2) = 0$. -/
private theorem psiRiemannLiouvilleDerivOrder_kernel_witness :
    let Ψ : ℝ → ℝ := fun t ↦ t ^ 2 + t
    let u : ℝ → ℝ := fun s ↦ (Ψ s - Ψ 0) ^ ((3 / 2 : ℝ) - (1 : ℕ))
    u (1 / 2) ≠ 0 ∧
      MemPsiWeightedContinuousOn Ψ ((2 : ℕ) - (3 / 2 : ℝ)) 0 1 u ∧
      psiRiemannLiouvilleDerivOrder Ψ 2 (3 / 2) 0 u (1 / 2) = 0 := by
  intro Ψ u
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u, Ψ]
    norm_num
  · have hm := memPsiWeightedContinuousOn_sub_rpow_smul (E := ℝ)
      isPsiScale_quad (γ := (2 : ℕ) - (3 / 2 : ℝ)) (δ := (3 / 2 : ℝ)) (by norm_num) (1 : ℝ)
    simpa [u, Ψ] using hm
  · have hz := psiRiemannLiouvilleDerivOrder_sub_rpow_eq_zero (E := ℝ) (v := (1 : ℝ))
      (k := 1) (n := 2) (α := 3 / 2) (t := 1 / 2) le_rfl (by omega) (by norm_num) (by norm_num)
      isPsiScale_quad ((contDiff_id.pow 2).add contDiff_id).contDiffOn
      ⟨by norm_num, by norm_num⟩
    simpa [u, Ψ] using hz

end Witnesses

end PaperLib.MeasureTheory
