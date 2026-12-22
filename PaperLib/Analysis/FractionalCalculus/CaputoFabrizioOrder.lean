module

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizio
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Higher-Order Caputo–Fabrizio Fractional Calculus and Exponential Smoothing

Extends `PaperLib.Analysis.FractionalCalculus.CaputoFabrizio` with the unit-normalized
Caputo–Fabrizio exponential smoothing operator, higher-order (ceiling-$m$ and integer-exact)
Caputo–Fabrizio fractional derivatives, and the integrated-by-parts $C^1$ operator for order
$1 < \alpha \le 2$ on real normed and Banach spaces $E$:

- `MeasureTheory.caputoFabrizioSmooth`, `MeasureTheory.integrableOn_caputoFabrizioKernel_smul`,
  `MeasureTheory.caputoFabrizioSmooth_add`, `MeasureTheory.caputoFabrizioSmooth_sub`,
  `MeasureTheory.caputoFabrizioSmooth_deriv_eq_caputoFabrizioDeriv`.
- `MeasureTheory.caputoFabrizioDerivOrder`, `MeasureTheory.caputoFabrizioDerivExact`,
  `MeasureTheory.caputoFabrizioC1DerivTwo`.
- `MeasureTheory.caputoFabrizioDerivExact_eq_caputoFabrizioC1DerivTwo`,
  `MeasureTheory.caputoFabrizioIntegral_caputoFabrizioSmooth`,
  `MeasureTheory.caputoFabrizioIntegral_caputoFabrizioDeriv_of_differentiableOn`,
  `MeasureTheory.double_integral_iteratedDeriv_two_eq_caputoFabrizio`.
- `MeasureTheory.tendsto_caputoFabrizioSmooth_nhdsLT_one`,
  `MeasureTheory.tendsto_caputoFabrizioDerivOrder_nhdsLT`,
  `MeasureTheory.tendsto_caputoFabrizioDeriv_nhdsLT_one`,
  `MeasureTheory.caputoFabrizioDeriv_half_zero_id_one`,
  `MeasureTheory.caputoFabrizioDeriv_half_zero_id_one_ne_deriv`.

## Main declarations

- `MeasureTheory.caputoFabrizioSmooth`: exponential smoothing operator $\mathcal{S}_{a^+}^\beta$.
- `MeasureTheory.caputoFabrizioDerivOrder`: ceiling-$m$ Caputo–Fabrizio derivative
  ${}^{\mathrm{CF}}D_{a^+}^{m, \alpha}$.
- `MeasureTheory.caputoFabrizioDerivExact`: integer-exact Caputo–Fabrizio derivative
  ${}^{\mathrm{CF}}D_{a^+}^\alpha$.
- `MeasureTheory.caputoFabrizioC1DerivTwo`: integrated-by-parts $C^1$ Caputo–Fabrizio derivative
  for $1 < \alpha \le 2$.
- `MeasureTheory.caputoFabrizioDerivExact_eq_caputoFabrizioC1DerivTwo`: integration-by-parts
  agreement for $1 < \alpha \le 2$.
- `MeasureTheory.caputoFabrizioIntegral_caputoFabrizioSmooth`,
  `MeasureTheory.caputoFabrizioIntegral_caputoFabrizioDeriv_of_differentiableOn`:
  Losada–Nieto Fubini right-inversion on $L^1$ and generalized left-inversion.
- `MeasureTheory.double_integral_iteratedDeriv_two_eq_caputoFabrizio`: unified order-$2$
  double-integral identity for $1 < \alpha \le 2$.
- `MeasureTheory.tendsto_caputoFabrizioSmooth_nhdsLT_one`,
  `MeasureTheory.tendsto_caputoFabrizioDerivOrder_nhdsLT`,
  `MeasureTheory.tendsto_caputoFabrizioDeriv_nhdsLT_one`: integer-order limit recovery
  $\alpha \to m^-$.

## References

* Zaid Laadjal, *Note on a Lyapunov-type inequality for a fractional boundary value problem with
  Caputo-Fabrizio derivative*, arXiv:1907.06599 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Exponential Smoothing and Higher-Order Caputo–Fabrizio Derivatives -/

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Caputo–Fabrizio exponential smoothing operator
$(\mathcal{S}_{a^+}^\beta g)(x) = \int_{(a, x)} \frac{1}{1 - \beta}
\exp\bigl(-\frac{\beta}{1 - \beta}(x - \tau)\bigr) g(\tau)\,\mathrm{d}\tau$
of parameter $\beta \in \mathbb{R}$ anchored at $a \in \mathbb{R}$ (with unit normalization
$M \equiv 1$). -/
noncomputable def caputoFabrizioSmooth (β a : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  ∫ τ in Ioo a x, ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • g τ

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioSmooth`. -/
lemma caputoFabrizioSmooth_def (β a : ℝ) (g : ℝ → E) (x : ℝ) :
    caputoFabrizioSmooth β a g x =
      ∫ τ in Ioo a x, ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • g τ := rfl

/-- Whenever $x \le a$, `caputoFabrizioSmooth β a g x = 0`. -/
@[grind =] theorem caputoFabrizioSmooth_of_le {β a x : ℝ} (h : x ≤ a) (g : ℝ → E) :
    caputoFabrizioSmooth β a g x = 0 := by
  rw [caputoFabrizioSmooth_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem caputoFabrizioSmooth_same (β a : ℝ) (g : ℝ → E) :
    caputoFabrizioSmooth β a g a = 0 := caputoFabrizioSmooth_of_le le_rfl g

@[simp, grind =] theorem caputoFabrizioSmooth_zero (β a x : ℝ) :
    caputoFabrizioSmooth β a (0 : ℝ → E) x = 0 := by simp [caputoFabrizioSmooth_def]

@[simp, grind =] theorem caputoFabrizioSmooth_neg (β a : ℝ) (g : ℝ → E) (x : ℝ) :
    caputoFabrizioSmooth β a (-g) x = -caputoFabrizioSmooth β a g x := by
  simp [caputoFabrizioSmooth_def, integral_neg]

@[simp, grind =] theorem caputoFabrizioSmooth_const_smul (β a c : ℝ) (g : ℝ → E) (x : ℝ) :
    caputoFabrizioSmooth β a (c • g) x = c • caputoFabrizioSmooth β a g x := by
  rw [caputoFabrizioSmooth_def, caputoFabrizioSmooth_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ smul_comm _ c (g τ)

/-- `caputoFabrizioSmooth β a g x` depends only on the values of `g` on `Set.Ioo a x`. -/
theorem caputoFabrizioSmooth_congr {β a x : ℝ} {g₁ g₂ : ℝ → E} (h : EqOn g₁ g₂ (Ioo a x)) :
    caputoFabrizioSmooth β a g₁ x = caputoFabrizioSmooth β a g₂ x :=
  setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [h hτ]

/-- For $0 \le \beta < 1$, the Caputo–Fabrizio exponential kernel preserves Bochner integrability
on `Set.Ioo a x`. -/
theorem integrableOn_caputoFabrizioKernel_smul {β a x : ℝ} {g : ℝ → E}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hg : IntegrableOn g (Ioo a x)) :
    IntegrableOn (fun τ ↦ ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • g τ)
      (Ioo a x) := by
  have hsub : 0 < 1 - β := sub_pos.mpr hβ₁
  have hcont : Continuous fun τ : ℝ ↦ (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  refine (hg.norm.const_mul (1 / (1 - β))).mono'
    (hcont.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hexp_le : Real.exp (-(β / (1 - β)) * (x - τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [div_nonneg hβ₀ hsub.le, sub_pos.mpr hτ.2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (one_div_pos.mpr hsub) (Real.exp_pos _))]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (one_div_nonneg.mpr hsub.le) hexp_le) (norm_nonneg _))

/-- For $0 \le \beta < 1$, `caputoFabrizioSmooth` is additive on functions integrable on
`Set.Ioo a x`. -/
theorem caputoFabrizioSmooth_add {β a x : ℝ} {g₁ g₂ : ℝ → E} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hg₁ : IntegrableOn g₁ (Ioo a x)) (hg₂ : IntegrableOn g₂ (Ioo a x)) :
    caputoFabrizioSmooth β a (g₁ + g₂) x =
      caputoFabrizioSmooth β a g₁ x + caputoFabrizioSmooth β a g₂ x := by
  rw [caputoFabrizioSmooth_def, caputoFabrizioSmooth_def, caputoFabrizioSmooth_def,
    ← integral_add (integrableOn_caputoFabrizioKernel_smul hβ₀ hβ₁ hg₁)
      (integrableOn_caputoFabrizioKernel_smul hβ₀ hβ₁ hg₂)]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ smul_add _ (g₁ τ) (g₂ τ)

/-- For $0 \le \beta < 1$, `caputoFabrizioSmooth` preserves subtraction on functions integrable on
`Set.Ioo a x`. -/
theorem caputoFabrizioSmooth_sub {β a x : ℝ} {g₁ g₂ : ℝ → E} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hg₁ : IntegrableOn g₁ (Ioo a x)) (hg₂ : IntegrableOn g₂ (Ioo a x)) :
    caputoFabrizioSmooth β a (g₁ - g₂) x =
      caputoFabrizioSmooth β a g₁ x - caputoFabrizioSmooth β a g₂ x := by
  rw [sub_eq_add_neg, caputoFabrizioSmooth_add hβ₀ hβ₁ hg₁ hg₂.neg, caputoFabrizioSmooth_neg,
    ← sub_eq_add_neg]

/-- Smoothing the derivative `deriv f` agrees with the unit-normalized first-order
Caputo–Fabrizio derivative `MeasureTheory.caputoFabrizioDeriv (fun _ ↦ 1)`. -/
theorem caputoFabrizioSmooth_deriv_eq_caputoFabrizioDeriv (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioSmooth α a (deriv f) x = caputoFabrizioDeriv (fun _ ↦ 1) α a f x := by
  rw [caputoFabrizioSmooth_def, caputoFabrizioDeriv_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ (smul_smul _ _ _).symm

/-- Higher-order left-sided Caputo–Fabrizio derivative
$({}^{CF}D_{a^+}^{m, \alpha} f)(x) = (\mathcal{S}_{a^+}^{\alpha - (m - 1)} f^{(m)})(x)$ of ceiling
$m \in \mathbb{N}$ and order $\alpha \in \mathbb{R}$, anchored at $a \in \mathbb{R}$ (with unit
normalization $M \equiv 1$). -/
noncomputable def caputoFabrizioDerivOrder (m : ℕ) (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  caputoFabrizioSmooth (α - ((m : ℝ) - 1)) a (iteratedDeriv m f) x

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioDerivOrder`. -/
lemma caputoFabrizioDerivOrder_def (m : ℕ) (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivOrder m α a f x =
      caputoFabrizioSmooth (α - ((m : ℝ) - 1)) a (iteratedDeriv m f) x := rfl

/-- At integer ceiling $m = 1$, `caputoFabrizioDerivOrder 1 α a f x` agrees with
`MeasureTheory.caputoFabrizioDeriv (fun _ ↦ 1) α a f x`. -/
@[simp, grind =] theorem caputoFabrizioDerivOrder_one (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivOrder 1 α a f x = caputoFabrizioDeriv (fun _ ↦ 1) α a f x := by
  rw [caputoFabrizioDerivOrder_def, Nat.cast_one, sub_self, sub_zero, iteratedDeriv_one,
    caputoFabrizioSmooth_deriv_eq_caputoFabrizioDeriv]

/-- At integer ceiling $m = 2$, `caputoFabrizioDerivOrder 2 α a f x` smooths $f''$ with parameter
$\alpha - 1$. -/
theorem caputoFabrizioDerivOrder_two (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivOrder 2 α a f x =
      caputoFabrizioSmooth (α - 1) a (iteratedDeriv 2 f) x := by
  rw [caputoFabrizioDerivOrder_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]

/-- Whenever $x \le a$, `caputoFabrizioDerivOrder m α a f x = 0`. -/
@[grind =] theorem caputoFabrizioDerivOrder_of_le {m : ℕ} {α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    caputoFabrizioDerivOrder m α a f x = 0 := caputoFabrizioSmooth_of_le h (iteratedDeriv m f)

@[simp, grind =] theorem caputoFabrizioDerivOrder_same (m : ℕ) (α a : ℝ) (f : ℝ → E) :
    caputoFabrizioDerivOrder m α a f a = 0 := caputoFabrizioDerivOrder_of_le le_rfl f

@[simp, grind =] theorem caputoFabrizioDerivOrder_zero_fun (m : ℕ) (α a x : ℝ) :
    caputoFabrizioDerivOrder m α a (0 : ℝ → E) x = 0 := by
  rw [caputoFabrizioDerivOrder_def,
    show iteratedDeriv m (0 : ℝ → E) = 0 from funext fun _ ↦ iteratedDeriv_const_zero,
    caputoFabrizioSmooth_zero]

@[simp, grind =] theorem caputoFabrizioDerivOrder_neg (m : ℕ) (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivOrder m α a (-f) x = -caputoFabrizioDerivOrder m α a f x := by
  rw [caputoFabrizioDerivOrder_def, caputoFabrizioDerivOrder_def,
    show iteratedDeriv m (-f) = -iteratedDeriv m f from funext fun t ↦ iteratedDeriv_neg m f t,
    caputoFabrizioSmooth_neg]

@[simp, grind =] theorem caputoFabrizioDerivOrder_const_smul
    (m : ℕ) (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivOrder m α a (c • f) x = c • caputoFabrizioDerivOrder m α a f x := by
  rw [caputoFabrizioDerivOrder_def, caputoFabrizioDerivOrder_def,
    show iteratedDeriv m (c • f) = c • iteratedDeriv m f from
      funext fun _ ↦ iteratedDeriv_const_smul_field c f, caputoFabrizioSmooth_const_smul]

/-- Integer-exact left-sided Caputo–Fabrizio derivative: $f^{(\lceil \alpha \rceil_+)}$ at integer
orders $\alpha = \lceil \alpha \rceil_+ \in \mathbb{N}$ and `caputoFabrizioDerivOrder ⌈α⌉₊ α a f`
otherwise. -/
noncomputable def caputoFabrizioDerivExact (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f x
  else caputoFabrizioDerivOrder (Nat.ceil α) α a f x

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioDerivExact`. -/
lemma caputoFabrizioDerivExact_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivExact α a f x =
      if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f x
      else caputoFabrizioDerivOrder (Nat.ceil α) α a f x := rfl

@[simp, grind =] theorem caputoFabrizioDerivExact_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivExact (n : ℝ) a f x = iteratedDeriv n f x := by
  simp [caputoFabrizioDerivExact_def]

/-- For $\alpha \in (m - 1, m)$, `caputoFabrizioDerivExact` equals
`caputoFabrizioDerivOrder m α a f x`. -/
theorem caputoFabrizioDerivExact_eq_caputoFabrizioDerivOrder_of_mem_Ioo {m : ℕ} {α a : ℝ}
    {f : ℝ → E} {x : ℝ} (hm1 : (m : ℝ) - 1 < α) (hm2 : α < m) :
    caputoFabrizioDerivExact α a f x = caputoFabrizioDerivOrder m α a f x := by
  have hceil : Nat.ceil α = m := by
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · exact Nat.ceil_eq_zero.mpr (by simpa using hm2.le)
    · rw [Nat.ceil_eq_iff hm_pos.ne', Nat.cast_sub hm_pos, Nat.cast_one]; exact ⟨hm1, hm2.le⟩
  simp [caputoFabrizioDerivExact_def, hceil, hm2.ne]

@[simp, grind =] theorem caputoFabrizioDerivExact_zero_fun (α a x : ℝ) :
    caputoFabrizioDerivExact α a (0 : ℝ → E) x = 0 := by
  rw [caputoFabrizioDerivExact_def]; split_ifs <;> simp

@[simp, grind =] theorem caputoFabrizioDerivExact_neg (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivExact α a (-f) x = -caputoFabrizioDerivExact α a f x := by
  rw [caputoFabrizioDerivExact_def, caputoFabrizioDerivExact_def]; split_ifs
  · exact iteratedDeriv_neg (Nat.ceil α) f x
  · exact caputoFabrizioDerivOrder_neg (Nat.ceil α) α a f x

@[simp, grind =] theorem caputoFabrizioDerivExact_const_smul (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioDerivExact α a (c • f) x = c • caputoFabrizioDerivExact α a f x := by
  rw [caputoFabrizioDerivExact_def, caputoFabrizioDerivExact_def]; split_ifs
  · exact iteratedDeriv_const_smul_field c f
  · exact caputoFabrizioDerivOrder_const_smul (Nat.ceil α) α a c f x

/-- Integrated-by-parts $C^1$ left-sided Caputo–Fabrizio fractional derivative of order
$\alpha \in (1, 2]$ anchored at $a \in \mathbb{R}$, equal to $f''(x)$ at $\alpha = 2$ and
expressing $({}^{CF}D_{a^+}^\alpha f)(x)$ through $f'$ and its right-hand endpoint slope
$f'_+(a)$ for $\alpha \neq 2$. -/
noncomputable def caputoFabrizioC1DerivTwo (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if α = 2 then iteratedDeriv 2 f x
  else (1 / (2 - α)) • (deriv f x -
    Real.exp (-((α - 1) / (2 - α)) * (x - a)) • derivWithin f (Ici a) a -
    ((α - 1) / (2 - α)) • ∫ τ in Ioo a x,
      Real.exp (-((α - 1) / (2 - α)) * (x - τ)) • deriv f τ)

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioC1DerivTwo`. -/
lemma caputoFabrizioC1DerivTwo_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioC1DerivTwo α a f x =
      if α = 2 then iteratedDeriv 2 f x
      else (1 / (2 - α)) • (deriv f x -
        Real.exp (-((α - 1) / (2 - α)) * (x - a)) • derivWithin f (Ici a) a -
        ((α - 1) / (2 - α)) • ∫ τ in Ioo a x,
          Real.exp (-((α - 1) / (2 - α)) * (x - τ)) • deriv f τ) := rfl

@[simp, grind =] theorem caputoFabrizioC1DerivTwo_two (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoFabrizioC1DerivTwo 2 a f x = iteratedDeriv 2 f x := by simp [caputoFabrizioC1DerivTwo_def]

end NormedDefs

/-! ### Integration-by-Parts Agreement, Losada–Nieto Inversion, and Order-2 Identity -/

section InversionAndOrderTwo

private lemma hasDerivAt_exp_sub_right (c x τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-c * (x - s))) (c * Real.exp (-c * (x - τ))) τ := by
  have h : HasDerivAt (fun s : ℝ ↦ -c * (x - s)) (-c * (0 - 1)) τ :=
    ((hasDerivAt_const τ x).sub (hasDerivAt_id τ)).const_mul (-c)
  exact h.exp.congr_deriv (by ring)

private lemma hasDerivAt_exp_sub_left (c t τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-c * (s - τ))) (-c * Real.exp (-c * (t - τ))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ -c * (s - τ)) (-c * (1 - 0)) t :=
    ((hasDerivAt_id t).sub (hasDerivAt_const t τ)).const_mul (-c)
  exact h.exp.congr_deriv (by ring)

private lemma setIntegral_triangle_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a x C : ℝ} {Φ : ℝ → ℝ → ℝ} {g : ℝ → E}
    (hΦ_cont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hΦ_nn : ∀ τ ∈ Ioo a x, ∀ t ∈ Ioo τ x, 0 ≤ Φ t τ)
    (hΦ_bdd : ∀ τ ∈ Ioo a x, ∫ t in Ioo τ x, Φ t τ ≤ C) (hg : IntegrableOn g (Ioo a x)) :
    ∫ t in Ioo a x, (∫ τ in Ioo a t, Φ t τ • g τ) =
      ∫ τ in Ioo a x, (∫ t in Ioo τ x, Φ t τ) • g τ := by
  let μ : Measure ℝ := volume.restrict (Ioo a x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K : ℝ × ℝ → E := S.indicator fun p ↦ Φ p.1 p.2 • g p.2
  have hres {τ} (hτ : τ ∈ Ioo a x) : μ.restrict (Ioo τ x) = volume.restrict (Ioo τ x) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (hΦ_cont.aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_τ : ∀ τ ∈ Ioo a x, ∀ t ∈ Ioo a x,
      K (t, τ) = (Ioo τ x).indicator (fun t ↦ Φ t τ • g τ) t := fun τ _ t ht ↦ by
    by_cases hτt : τ < t <;> simp [K, S, hτt, ht.2]
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hg.norm.const_mul C).mono' hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      refine Integrable.congr (by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres hτ]
        exact ((hΦ_cont.comp (Continuous.prodMk_left τ)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self).smul_const (g τ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Prod.swap]; rw [hK_τ τ hτ t ht]; rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hae : ∫ t, ‖K (t, τ)‖ ∂μ =
          ∫ t, (Ioo τ x).indicator (fun t ↦ Φ t τ * ‖g τ‖) t ∂μ :=
        integral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [hK_τ τ hτ t ht]
          by_cases hmem : t ∈ Ioo τ x
          · rw [indicator_of_mem hmem, indicator_of_mem hmem, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (hΦ_nn τ hτ t hmem)]
          · simp [hmem]
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
        integral_indicator measurableSet_Ioo, hres hτ, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd τ hτ) (norm_nonneg _)
  have hlhs : ∫ t in Ioo a x, (∫ τ in Ioo a t, Φ t τ • g τ) = ∫ t, (∫ τ, K (t, τ) ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo (fun τ hτ ↦ show
        K (t, τ) = (Ioo a t).indicator (fun τ ↦ Φ t τ • g τ) τ by
        by_cases hτt : τ < t <;> simp [K, S, hτt, hτ.1]),
      integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
  rw [hlhs, integral_integral_swap (f := fun t τ ↦ K (t, τ)) hK_swap.swap]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioo (hK_τ τ hτ), integral_indicator measurableSet_Ioo,
    hres hτ, integral_smul_const]

/-- **Integration-by-parts agreement for order $1 < \alpha \le 2$**: if
the restricted derivative `derivWithin f (Icc a b)` is continuous on $[a, b]$ and `deriv f` is
differentiable on $(a, b)$ with $f''$ integrable on $[a, b]$, then `caputoFabrizioDerivExact`
agrees with `caputoFabrizioC1DerivTwo` at every $x \in (a, b)$. -/
theorem caputoFabrizioDerivExact_eq_caputoFabrizioC1DerivTwo {α a b x : ℝ} {f : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hdf_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b))
    (hdf_diff : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hf2_int : IntervalIntegrable (iteratedDeriv 2 f) volume a b) (hx : x ∈ Ioo a b) :
    caputoFabrizioDerivExact α a f x = caputoFabrizioC1DerivTwo α a f x := by
  rcases hα₂.eq_or_lt with rfl | hα_lt
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, caputoFabrizioDerivExact_natCast,
      Nat.cast_ofNat, caputoFabrizioC1DerivTwo_two]
  · rw [caputoFabrizioDerivExact_eq_caputoFabrizioDerivOrder_of_mem_Ioo (m := 2)
        (by norm_num; exact hα₁) (by norm_num; exact hα_lt),
      caputoFabrizioDerivOrder_two, caputoFabrizioSmooth_def, show 1 - (α - 1) = 2 - α by ring]
    simp only [caputoFabrizioC1DerivTwo_def, hα_lt.ne, ↓reduceIte]
    set lam : ℝ := (α - 1) / (2 - α)
    let df : ℝ → ℝ := derivWithin f (Icc a b)
    have hdf_oo : ∀ τ ∈ Ioo a b, df τ = deriv f τ := fun τ hτ ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)
    have hdf_a : df a = derivWithin f (Ici a) a := by
      dsimp only [df]
      rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds (hx.1.trans hx.2))]
    let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (x - τ)) * df τ
    have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (-lam * (x - τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hderiv : ∀ τ ∈ Ioo a x, HasDerivAt Φ
        (lam * Real.exp (-lam * (x - τ)) * df τ +
          Real.exp (-lam * (x - τ)) * iteratedDeriv 2 f τ) τ := fun τ hτ ↦ by
      have hτ_ab : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans hx.2⟩
      have hdf_d : HasDerivAt df (iteratedDeriv 2 f τ) τ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hdf_diff.differentiableAt
          (isOpen_Ioo.mem_nhds hτ_ab)).hasDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ_ab) fun y hy ↦ hdf_oo y hy)
      exact (hasDerivAt_exp_sub_right lam x τ).mul hdf_d
    have hint1 : IntervalIntegrable (fun τ ↦ lam * Real.exp (-lam * (x - τ)) * df τ)
        volume a x :=
      ((continuousOn_const.mul hexp_cont.continuousOn).mul
        (hdf_cont.mono (Icc_subset_Icc_right hx.2.le))).intervalIntegrable_of_Icc hx.1.le
    have hint2 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (x - τ)) * iteratedDeriv 2 f τ)
        volume a x :=
      (hf2_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc_of_le hx.1.le hx.2.le))).continuousOn_mul
        (uIcc_of_le hx.1.le ▸ hexp_cont.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hexp_cont.continuousOn.mul (hdf_cont.mono (Icc_subset_Icc_right hx.2.le))) hderiv
      (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hI1 : ∫ τ in a..x, lam * Real.exp (-lam * (x - τ)) * df τ =
        lam * ∫ τ in Ioo a x, Real.exp (-lam * (x - τ)) * deriv f τ := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        rw [hdf_oo τ ⟨hτ.1, hτ.2.trans hx.2⟩]; ring
    rw [show ∫ τ in Ioo a x, ((1 / (2 - α)) * Real.exp (-lam * (x - τ))) • iteratedDeriv 2 f τ =
        (1 / (2 - α)) * ∫ τ in a..x, Real.exp (-lam * (x - τ)) * iteratedDeriv 2 f τ by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by simp [smul_eq_mul, mul_assoc]]
    simp only [smul_eq_mul]
    simp only [hI1, Pi.mul_apply, sub_self, mul_zero, Real.exp_zero, one_mul] at hftc
    rw [show derivWithin f (Icc a b) x = deriv f x from hdf_oo x hx,
      show derivWithin f (Icc a b) a = derivWithin f (Ici a) a from hdf_a] at hftc
    rw [show ∫ τ in a..x, Real.exp (-lam * (x - τ)) * iteratedDeriv 2 f τ =
        deriv f x - Real.exp (-lam * (x - a)) * derivWithin f (Ici a) a -
          lam * ∫ τ in Ioo a x, Real.exp (-lam * (x - τ)) * deriv f τ by linarith]

/-- **Losada–Nieto Fubini right-inversion theorem**: on a real Banach space $E$, for
$0 < \beta < 1$, $a \le x$, and $g \in L^1((a, x); E)$,
$({}^{CF}I_{a^+}^\beta (\mathcal{S}_{a^+}^\beta g))(x) = \int_{(a, x)} g(\tau)\,\mathrm{d}\tau$
(with unit normalization $M \equiv 1$). -/
theorem caputoFabrizioIntegral_caputoFabrizioSmooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {β a x : ℝ} {g : ℝ → E}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hax : a ≤ x) (hg : IntegrableOn g (Ioo a x)) :
    caputoFabrizioIntegral (fun _ ↦ 1) β a (caputoFabrizioSmooth β a g) x =
      ∫ τ in Ioo a x, g τ := by
  rcases hax.eq_or_lt with rfl | hax_lt
  · simp [caputoFabrizioIntegral_def]
  · have hsub : 0 < 1 - β := sub_pos.mpr hβ₁
    set lam : ℝ := β / (1 - β)
    have hlam_pos : 0 < lam := div_pos hβ₀ hsub
    let ψ : ℝ → ℝ → ℝ := fun t τ ↦ lam * Real.exp (-lam * (t - τ))
    have hψ_cont : Continuous fun p : ℝ × ℝ ↦ ψ p.1 p.2 :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd)))
    have hinner : ∀ τ ∈ Ioo a x, ∫ t in Ioo τ x, ψ t τ = 1 - Real.exp (-lam * (x - τ)) :=
      fun τ hτ ↦ by
        let F : ℝ → ℝ := fun t ↦ -Real.exp (-lam * (t - τ))
        have hF_cont : ContinuousOn F (Icc τ x) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).neg.continuousOn
        have hF_deriv : ∀ t ∈ Ioo τ x, HasDerivAt F (ψ t τ) t := fun t _ ↦
          (((hasDerivAt_exp_sub_left lam t τ).const_mul (-1)).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by dsimp only [F]; ring)).congr_deriv
            (by dsimp only [ψ]; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.2.le hF_cont hF_deriv
          ((hψ_cont.comp (Continuous.prodMk_left τ)).intervalIntegrable τ x)
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le, hftc]
        simp [F, sub_eq_add_neg, add_comm]
    have hterm2 : β • ∫ t in Ioo a x, caputoFabrizioSmooth β a g t =
        ∫ τ in Ioo a x, (1 - Real.exp (-lam * (x - τ))) • g τ := by
      have hlhs : β • ∫ t in Ioo a x, caputoFabrizioSmooth β a g t =
          ∫ t in Ioo a x, (∫ τ in Ioo a t, ψ t τ • g τ) := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [caputoFabrizioSmooth_def, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [smul_smul]; congr 1; dsimp only [ψ, lam]; field_simp [hsub.ne']
      rw [hlhs, setIntegral_triangle_swap (C := 1) hψ_cont
        (fun _ _ _ _ ↦ mul_nonneg hlam_pos.le (Real.exp_nonneg _))
        (fun τ hτ ↦ by rw [hinner τ hτ]; linarith [Real.exp_pos (-lam * (x - τ))]) hg]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hinner τ hτ]
    have hterm1 : (1 - β) • caputoFabrizioSmooth β a g x =
        ∫ τ in Ioo a x, Real.exp (-lam * (x - τ)) • g τ := by
      rw [caputoFabrizioSmooth_def, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [smul_smul]; congr 1; dsimp only [lam]; field_simp [hsub.ne']
    have hint_exp : IntegrableOn (fun τ ↦ Real.exp (-lam * (x - τ)) • g τ) (Ioo a x) :=
      ((integrableOn_caputoFabrizioKernel_smul hβ₀.le hβ₁ hg).smul (1 - β)).congr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
        rw [Pi.smul_apply, smul_smul]; congr 1; dsimp only [lam]; field_simp [hsub.ne']
    have hint_one_sub : IntegrableOn (fun τ ↦ (1 - Real.exp (-lam * (x - τ))) • g τ) (Ioo a x) :=
      (hg.sub hint_exp).congr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
        rw [Pi.sub_apply, sub_smul, one_smul]
    rw [caputoFabrizioIntegral_def, div_one, div_one, hterm1, hterm2,
      ← integral_add hint_exp hint_one_sub]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [← add_smul, add_sub_cancel, one_smul]

/-- **Generalized left-inversion of `caputoFabrizioDeriv`**: on a real Banach space $E$, for
$0 < \alpha < 1$, $M(\alpha) \ne 0$, $a \le x$, and $f : \mathbb{R} \to E$ continuous on
$[a, x]$, differentiable on $(a, x)$, with $f'$ Bochner integrable on $(a, x)$,
$({}^{CF}I_{a^+}^\alpha ({}^{CF}D_{a^+}^\alpha f))(x) = f(x) - f(a)$. -/
theorem caputoFabrizioIntegral_caputoFabrizioDeriv_of_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℝ → ℝ} {α a x : ℝ} {f : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : M α ≠ 0) (hax : a ≤ x)
    (hf_cont : ContinuousOn f (Icc a x)) (hf_diff : DifferentiableOn ℝ f (Ioo a x))
    (hdf_int : IntegrableOn (deriv f) (Ioo a x)) :
    caputoFabrizioIntegral M α a (caputoFabrizioDeriv M α a f) x = f x - f a := by
  have heq : caputoFabrizioDeriv M α a f = fun t ↦ M α • caputoFabrizioSmooth α a (deriv f) t := by
    ext t
    rw [caputoFabrizioSmooth_deriv_eq_caputoFabrizioDeriv, caputoFabrizioDeriv_def,
      caputoFabrizioDeriv_def, smul_smul]
    congr 1; ring
  have hint_sm :
      caputoFabrizioIntegral M α a (fun t ↦ M α • caputoFabrizioSmooth α a (deriv f) t) x =
        caputoFabrizioIntegral (fun _ ↦ 1) α a (caputoFabrizioSmooth α a (deriv f)) x := by
    rw [caputoFabrizioIntegral_def, caputoFabrizioIntegral_def, div_one, div_one, integral_smul,
      smul_smul, smul_smul, div_mul_cancel₀ _ hM, div_mul_cancel₀ _ hM]
  rw [heq, hint_sm, caputoFabrizioIntegral_caputoFabrizioSmooth hα₀ hα₁ hax hdf_int,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax hf_cont
    (fun τ hτ ↦ (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hτ)).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mpr hdf_int)

/-- **Unified scalar order-$2$ double-integral identity**: for $1 < \alpha \le 2$, $y''$ integrable
on $[a, b]$, and $t \in [a, b]$,
$\int_a^t (t - s) y''(s)\,\mathrm{d}s =
\int_a^t [(\alpha - 1)(t - s) + (2 - \alpha)] ({}^{CF}D_{a^+}^\alpha y)(s)\,\mathrm{d}s$. -/
theorem double_integral_iteratedDeriv_two_eq_caputoFabrizio {α a b t : ℝ} {y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (hy2 : IntervalIntegrable (iteratedDeriv 2 y) volume a b) (ht : t ∈ Icc a b) :
    ∫ s in a..t, (t - s) * iteratedDeriv 2 y s =
      ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * caputoFabrizioDerivExact α a y s := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp
  · rcases hα₂.eq_or_lt with rfl | hα_lt
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, caputoFabrizioDerivExact_natCast,
        Nat.cast_ofNat]; ring
    · set β : ℝ := α - 1
      have hβ₀ : 0 < β := sub_pos.mpr hα₁
      have hsub : 0 < 1 - β := by dsimp only [β]; linarith
      set lam : ℝ := β / (1 - β)
      have hy2_int : IntegrableOn (iteratedDeriv 2 y) (Ioo a t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
          (hy2.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)))
      let Φ : ℝ → ℝ → ℝ := fun s τ ↦
        (β * (t - s) + (1 - β)) * ((1 / (1 - β)) * Real.exp (-lam * (s - τ)))
      have hΦ_cont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2 :=
        ((continuous_const.mul (continuous_const.sub continuous_fst)).add continuous_const).mul
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_fst.sub continuous_snd))))
      have hinner : ∀ τ ∈ Ioo a t, ∫ s in Ioo τ t, Φ s τ = t - τ := fun τ hτ ↦ by
        let F : ℝ → ℝ := fun s ↦ -1 * (t - s) * Real.exp (-lam * (s - τ))
        have hF_cont : ContinuousOn F (Icc τ t) :=
          ((continuous_const.mul (continuous_const.sub continuous_id)).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
        have hF_deriv : ∀ s ∈ Ioo τ t, HasDerivAt F (Φ s τ) s := fun s _ ↦ by
          have hd1 : HasDerivAt (fun u : ℝ ↦ -1 * (t - u)) (-1 * (0 - 1)) s :=
            ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-1)
          exact ((hd1.mul (hasDerivAt_exp_sub_left lam s τ)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by dsimp only [Φ, lam]; field_simp [hsub.ne']; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.2.le hF_cont hF_deriv
          ((hΦ_cont.comp (Continuous.prodMk_left τ)).intervalIntegrable τ t)
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le, hftc]
        simp [F]
      have hrhs : ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * caputoFabrizioDerivExact α a y s =
          ∫ s in Ioo a t, (∫ τ in Ioo a s, Φ s τ • iteratedDeriv 2 y τ) := by
        rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [caputoFabrizioDerivExact_eq_caputoFabrizioDerivOrder_of_mem_Ioo (m := 2)
            (by norm_num; exact hα₁) (by norm_num; exact hα_lt),
          caputoFabrizioDerivOrder_two, caputoFabrizioSmooth_def,
          show (α - 1) * (t - s) + (2 - α) = β * (t - s) + (1 - β) by dsimp only [β]; ring,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          simp only [Φ, lam, β, smul_eq_mul, mul_assoc]
      rw [hrhs, setIntegral_triangle_swap (C := t - a) hΦ_cont
        (fun _ _ s hs ↦ mul_nonneg (add_nonneg (mul_nonneg hβ₀.le (sub_pos.mpr hs.2).le) hsub.le)
          (mul_nonneg (one_div_nonneg.mpr hsub.le) (Real.exp_nonneg _)))
        (fun τ hτ ↦ by rw [hinner τ hτ]; linarith [hτ.1]) hy2_int,
        intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        rw [hinner τ hτ, smul_eq_mul]).symm

end InversionAndOrderTwo

/-! ### Approximate-Identity Integer-Order Recovery and Benchmark Evaluations -/

section OrderLimitsAndBenchmarks

private lemma integral_caputoFabrizioKernel {β a x : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hax : a ≤ x) :
    ∫ τ in Ioo a x, (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ)) =
      (1 / β) * (1 - Real.exp (-(β / (1 - β)) * (x - a))) := by
  have hsub : 0 < 1 - β := sub_pos.mpr hβ₁
  let F : ℝ → ℝ := fun τ ↦ (1 / β) * Real.exp (-(β / (1 - β)) * (x - τ))
  have hcont : Continuous fun τ : ℝ ↦ (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hF_cont : ContinuousOn F (Icc a x) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  have hF_deriv : ∀ τ ∈ Ioo a x,
      HasDerivAt F ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) τ := fun τ _ ↦
    ((hasDerivAt_exp_sub_right (β / (1 - β)) x τ).const_mul (1 / β)).congr_deriv
      (by field_simp [hβ₀.ne', hsub.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax hF_cont hF_deriv
    (hcont.intervalIntegrable a x)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax, hftc]
  simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one]; ring

private lemma tendsto_inv_one_sub_nhdsLT_one :
    Tendsto (fun β : ℝ ↦ (1 - β)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h0 : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 1); exact sub_pos.mpr hβ

private lemma tendsto_exp_caputoFabrizio_nhdsLT_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun β : ℝ ↦ Real.exp (-(β / (1 - β)) * c)) (𝓝[<] 1) (𝓝 0) := by
  have hbc : Tendsto (fun β : ℝ ↦ β * c) (𝓝[<] 1) (𝓝 c) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const c).mono_left nhdsWithin_le_nhds
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.pos_mul_atTop hc hbc tendsto_inv_one_sub_nhdsLT_one)).congr fun β ↦ by
      dsimp only [Function.comp_def]; congr 1; ring

private lemma tendsto_kernel_tail_nhdsLT_one {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ ↦ (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ)) (𝓝[<] 1) (𝓝 0) := by
  have hu : Tendsto (fun β : ℝ ↦ (δ / 2) * (1 - β)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_one_sub_nhdsLT_one.const_mul_atTop (half_pos hδ)
  refine squeeze_zero' ?_ ?_ (by simpa using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul (2 / δ))
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with β hβ
    exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hβ.2).le) (Real.exp_nonneg _)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with β hβ
    have hsub : 0 < 1 - β := sub_pos.mpr hβ.2
    have hexp_le : Real.exp (-(β / (1 - β)) * δ) ≤ Real.exp (-((δ / 2) * (1 - β)⁻¹)) := by
      apply Real.exp_le_exp.mpr
      have h1 : (δ / 2) * (1 - β)⁻¹ ≤ (β * δ) * (1 - β)⁻¹ :=
        mul_le_mul_of_nonneg_right (by nlinarith [hβ.1]) (inv_pos.mpr hsub).le
      linarith [show -(β / (1 - β)) * δ = -((β * δ) * (1 - β)⁻¹) by ring]
    calc (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ)
        ≤ (1 / (1 - β)) * Real.exp (-((δ / 2) * (1 - β)⁻¹)) := by gcongr
      _ = (2 / δ) * ((δ / 2) * (1 - β)⁻¹ *
            Real.exp (-((δ / 2) * (1 - β)⁻¹))) := by field_simp [hδ.ne']

section BanachOrderLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Approximate-identity limit for `caputoFabrizioSmooth`**: on a real Banach space $E$, for
$a < x$ and $g : \mathbb{R} \to E$ Bochner integrable on $(a, x)$ and continuous at $x$,
$\lim_{\beta \to 1^-} (\mathcal{S}_{a^+}^\beta g)(x) = g(x)$. -/
theorem tendsto_caputoFabrizioSmooth_nhdsLT_one {a x : ℝ} {g : ℝ → E}
    (hax : a < x) (hg_int : IntegrableOn g (Ioo a x)) (hg_cont : ContinuousAt g x) :
    Tendsto (fun β ↦ caputoFabrizioSmooth β a g x) (𝓝[<] (1 : ℝ)) (𝓝 (g x)) := by
  let h : ℝ → E := fun τ ↦ g τ - g x
  have hh_int : IntegrableOn h (Ioo a x) :=
    hg_int.sub (integrableOn_const (by simp [Real.volume_Ioo]))
  have hconst_lim : Tendsto
      (fun β : ℝ ↦ ((1 / β) * (1 - Real.exp (-(β / (1 - β)) * (x - a)))) • g x)
      (𝓝[<] 1) (𝓝 (g x)) := by
    have h1 : Tendsto (fun β : ℝ ↦ 1 / β) (𝓝[<] 1) (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [div_one] at h1
    have h2 : Tendsto (fun β : ℝ ↦ 1 - Real.exp (-(β / (1 - β)) * (x - a))) (𝓝[<] 1) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_exp_caputoFabrizio_nhdsLT_one (sub_pos.mpr hax))
    simpa using (h1.mul h2).smul_const (g x)
  have hrem_lim : Tendsto (fun β ↦ caputoFabrizioSmooth β a h x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hg_cont (η / 3) (by positivity)
    let δ : ℝ := min (δ₁ / 2) ((x - a) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hax))
    have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hδ_lt_xa : δ < x - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hax))
    have haxδ : a < x - δ := by linarith
    let C : ℝ := ∫ τ in Ioo a (x - δ), ‖h τ‖
    have hfar_lim : Tendsto
        (fun β : ℝ ↦ (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ) * C) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_kernel_tail_nhdsLT_one hδ_pos).mul_const C
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1),
      hfar_lim.eventually (Iio_mem_nhds (by linarith : 0 < η / 2))] with β hβ hfar
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hβ₀ : 0 < β := by linarith [hβ.1]
    have hβ₁ : β < 1 := hβ.2
    have hsub : 0 < 1 - β := sub_pos.mpr hβ₁
    have hint_k := integrableOn_caputoFabrizioKernel_smul hβ₀.le hβ₁ hh_int
    have hdisj : Disjoint (Ioo a (x - δ)) (Ico (x - δ) x) :=
      disjoint_left.mpr fun _ hτ1 hτ2 ↦ not_lt_of_ge hτ2.1 hτ1.2
    have hsplit : caputoFabrizioSmooth β a h x =
        (∫ τ in Ioo a (x - δ), ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • h τ) +
        caputoFabrizioSmooth β (x - δ) h x := by
      rw [caputoFabrizioSmooth_def, caputoFabrizioSmooth_def,
        (Ioo_union_Ico_eq_Ioo haxδ (by linarith)).symm,
        setIntegral_union hdisj measurableSet_Ico
          (hint_k.mono_set (Ioo_subset_Ioo_right (by linarith : x - δ ≤ x)))
          (hint_k.mono_set (Ico_subset_Ioo_left haxδ)),
        integral_Ico_eq_integral_Ioo]
    have hbound_near : ‖caputoFabrizioSmooth β (x - δ) h x‖ < η / 2 := by
      have hdom := (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self :
        IntegrableOn (fun τ ↦ ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) * (η / 3))
          (Ioo (x - δ) x))
      have hle1 : ‖caputoFabrizioSmooth β (x - δ) h x‖ ≤
          ∫ τ in Ioo (x - δ) x,
            ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) * (η / 3) := by
        rw [caputoFabrizioSmooth_def]
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hd := hδ₁_spec (show dist τ x < δ₁ by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]; linarith [hτ.1])
        rw [dist_eq_norm] at hd
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (one_div_pos.mpr hsub) (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left hd.le
          (mul_nonneg (one_div_nonneg.mpr hsub.le) (Real.exp_nonneg _))
      rw [integral_mul_const, integral_caputoFabrizioKernel hβ₀ hβ₁ (by linarith),
        sub_sub_cancel] at hle1
      have hle2 : (1 / β) * (1 - Real.exp (-(β / (1 - β)) * δ)) * (η / 3) ≤
          (1 / β) * 1 * (η / 3) := by gcongr; linarith [Real.exp_pos (-(β / (1 - β)) * δ)]
      rw [mul_one] at hle2
      exact (hle1.trans hle2).trans_lt
        (by rw [one_div_mul_eq_div, div_lt_iff₀ hβ₀]; nlinarith [hβ.1])
    have hbound_far :
        ‖∫ τ in Ioo a (x - δ), ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • h τ‖ ≤
          (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ) * C := by
      have hh_far := (hh_int.mono_set (Ioo_subset_Ioo_right (by linarith : x - δ ≤ x))).norm
      rw [show (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ) * C =
          ∫ τ in Ioo a (x - δ), (1 / (1 - β)) * Real.exp (-(β / (1 - β)) * δ) * ‖h τ‖ from
          (integral_const_mul _ _).symm]
      refine norm_integral_le_of_norm_le (hh_far.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hexp_le : Real.exp (-(β / (1 - β)) * (x - τ)) ≤ Real.exp (-(β / (1 - β)) * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [div_pos hβ₀ hsub, hτ.2])
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (one_div_pos.mpr hsub) (Real.exp_pos _))]
      gcongr
    calc ‖caputoFabrizioSmooth β a h x‖
        ≤ ‖∫ τ in Ioo a (x - δ), ((1 / (1 - β)) * Real.exp (-(β / (1 - β)) * (x - τ))) • h τ‖ +
            ‖caputoFabrizioSmooth β (x - δ) h x‖ := by rw [hsplit]; exact norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hbound_far.trans_lt hfar) hbound_near
      _ = η := add_halves η
  have hsum : Tendsto (fun β ↦ ((1 / β) * (1 - Real.exp (-(β / (1 - β)) * (x - a)))) • g x +
      caputoFabrizioSmooth β a h x) (𝓝[<] 1) (𝓝 (g x)) := by simpa using hconst_lim.add hrem_lim
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
  have hg_eq : g = (fun _ ↦ g x) + h := by ext τ; simp [h]
  have hconst_eval : caputoFabrizioSmooth β a (fun _ ↦ g x) x =
      ((1 / β) * (1 - Real.exp (-(β / (1 - β)) * (x - a)))) • g x := by
    rw [caputoFabrizioSmooth_def, integral_smul_const,
      integral_caputoFabrizioKernel hβ.1 hβ.2 hax.le]
  rw [← hconst_eval, ← caputoFabrizioSmooth_add hβ.1.le hβ.2
    (integrableOn_const (by simp [Real.volume_Ioo])) hh_int, ← hg_eq]

/-- **Higher-order Caputo–Fabrizio integer-order limit theorem**: on a real Banach space $E$, for
$m \in \mathbb{N}$, $a < x$, $f^{(m)}$ Bochner integrable on $(a, x)$, and $f^{(m)}$ continuous at
$x$, $\lim_{\alpha \to m^-} ({}^{CF}D_{a^+}^{m, \alpha} f)(x) = f^{(m)}(x)$. -/
theorem tendsto_caputoFabrizioDerivOrder_nhdsLT {m : ℕ} {a x : ℝ} {f : ℝ → E}
    (hax : a < x) (hf_int : IntegrableOn (iteratedDeriv m f) (Ioo a x))
    (hf_cont : ContinuousAt (iteratedDeriv m f) x) :
    Tendsto (fun α ↦ caputoFabrizioDerivOrder m α a f x)
      (𝓝[<] (m : ℝ)) (𝓝 (iteratedDeriv m f x)) := by
  have hshift : Tendsto (fun α : ℝ ↦ α - ((m : ℝ) - 1)) (𝓝[<] (m : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun α : ℝ ↦ α - ((m : ℝ) - 1)) (𝓝 (m : ℝ)) (𝓝 1) := by
        simpa [sub_sub_cancel] using
          (tendsto_id (x := 𝓝 (m : ℝ))).sub (tendsto_const_nhds (x := (m : ℝ) - 1))
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α (hα : α < (m : ℝ)); rw [mem_Iio]; linarith
  simpa only [caputoFabrizioDerivOrder_def, Function.comp_def] using
    (tendsto_caputoFabrizioSmooth_nhdsLT_one hax hf_int hf_cont).comp hshift

/-- **Order-$1$ Caputo–Fabrizio integer-order limit theorem**: on a real Banach space $E$, for
$a < x$, $f'$ Bochner integrable on $(a, x)$, and $f'$ continuous at $x$,
$\lim_{\alpha \to 1^-} ({}^{CF}D_{a^+}^\alpha f)(x) = f'(x)$ (with unit normalization
$M \equiv 1$). -/
theorem tendsto_caputoFabrizioDeriv_nhdsLT_one {a x : ℝ} {f : ℝ → E}
    (hax : a < x) (hf_int : IntegrableOn (deriv f) (Ioo a x))
    (hf_cont : ContinuousAt (deriv f) x) :
    Tendsto (fun α ↦ caputoFabrizioDeriv (fun _ ↦ 1) α a f x) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x)) := by
  simpa only [caputoFabrizioDerivOrder_one, Nat.cast_one, iteratedDeriv_one] using
    tendsto_caputoFabrizioDerivOrder_nhdsLT (m := 1) hax
      (by rwa [iteratedDeriv_one]) (by rwa [iteratedDeriv_one])

end BanachOrderLimits

/-- Exact evaluation of `caputoFabrizioDeriv (fun _ ↦ 1)` at $\alpha = 1 / 2$, $a = 0$,
$f = \mathrm{id}$, and $x = 1$. -/
theorem caputoFabrizioDeriv_half_zero_id_one :
    caputoFabrizioDeriv (fun _ ↦ 1) (1 / 2) 0 (id : ℝ → ℝ) 1 = 2 * (1 - Real.exp (-1)) := by
  have hid : (id : ℝ → ℝ) = fun t : ℝ ↦ t - 0 := by ext t; simp
  rw [hid, caputoFabrizioDeriv_id_sub (fun _ ↦ 1) (by norm_num) (by norm_num) zero_le_one]
  norm_num

/-- At $\alpha = 1 / 2$, $a = 0$, and $x = 1$, the unit-normalized Caputo–Fabrizio derivative of
$\mathrm{id}$ strictly differs from the classical first derivative $\mathrm{id}'(1) = 1$. -/
theorem caputoFabrizioDeriv_half_zero_id_one_ne_deriv :
    caputoFabrizioDeriv (fun _ ↦ 1) (1 / 2) 0 (id : ℝ → ℝ) 1 ≠ deriv (id : ℝ → ℝ) 1 := by
  rw [caputoFabrizioDeriv_half_zero_id_one, deriv_id]
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  intro heq; nlinarith

end OrderLimitsAndBenchmarks

end MeasureTheory
