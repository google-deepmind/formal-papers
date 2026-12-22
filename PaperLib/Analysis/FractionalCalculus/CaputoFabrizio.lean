module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Caputo–Fabrizio Fractional Calculus

Develops the left-sided Caputo–Fabrizio fractional derivative ${}^{\mathrm{CF}} D_a^\alpha$ of
order $\alpha < 1$ anchored at $a \in \mathbb{R}$ and the associated Losada–Nieto fractional
integral ${}^{\mathrm{CF}} I_a^\alpha$ on real normed and Banach spaces $E$:

1. **Core definitions, integrability guards, and nontriviality witnesses**:
   `MeasureTheory.caputoFabrizioDeriv`, `MeasureTheory.CaputoFabrizioIntegrable`, closure under
   linearity (under interior differentiability for sums and differences), integrability of $C^1$ and
   continuous-derivative profiles, and `[Nontrivial E]` positive/negative witnesses.
2. **Boundary vanishing, algebraic calculus, translation, and $L^\infty$ bounds**:
   congruence on $(a, t)$, vanishing for $t \le a$ and on constants, negation and scalar
   homogeneity, additivity and subtractivity, exponential-factor factorization, translation
   invariance, and uniform/exponential $L^\infty$ norm estimates.
3. **Order-zero reduction and fundamental differential identity**:
   at $\alpha = 0$ the Caputo–Fabrizio derivative reduces to $M(0) \bullet (u(t) - u(a))$, and for
   $\alpha < 1$ and $u \in C^1([a, b]; E)$ (or continuous `deriv u`) it is continuous on $[a, b]$
   and satisfies the first-order differential identity
   $\frac{\mathrm{d}}{\mathrm{d}t} ({}^{\mathrm{CF}} D_a^\alpha u)(t) =
   \frac{M(\alpha)}{1 - \alpha} u'(t) -
   \frac{\alpha}{1 - \alpha} ({}^{\mathrm{CF}} D_a^\alpha u)(t)$
   on $(a, b)$ and $(a, \infty)$.
4. **ODE equivalence, compatibility defect, and Losada–Nieto inversion**:
   every solution $g$ of the associated ODE on $(a, b)$ satisfies the exponential compatibility
   defect identity
   ${}^{\mathrm{CF}} D_a^\alpha u(t) - g(t) = -\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr)
   \bullet g(a)$
   on $[a, b]$ (and $[a, \infty)$), yielding the equivalence
   ${}^{\mathrm{CF}} D_a^\alpha u = g$ iff $g(a) = 0$ and the ODE holds, together with two-sided
   inversion by the Losada–Nieto fractional integral `MeasureTheory.caputoFabrizioIntegral`.
5. **Explicit evaluations and sharpness witnesses on $\mathbb{R}$**:
   exact evaluation on $t \mapsto t - a$ for $0 < \alpha < 1$, non-realizability of functions with
   $g(a) \ne 0$, and an explicit $C^\infty$ ODE solution with $g \equiv 1$ exhibiting the
   compatibility defect.

## Main declarations

- `MeasureTheory.caputoFabrizioDeriv`, `MeasureTheory.caputoFabrizioDeriv_def`,
  `MeasureTheory.CaputoFabrizioIntegrable`, `MeasureTheory.caputoFabrizioIntegrable_iff`,
  `MeasureTheory.ContinuousOn.caputoFabrizioIntegrable`,
  `MeasureTheory.ContDiffOn.caputoFabrizioIntegrable`: core operator, integrability predicate, and
  sufficient conditions.
- `MeasureTheory.caputoFabrizioDeriv_of_le`, `MeasureTheory.caputoFabrizioDeriv_same`,
  `MeasureTheory.caputoFabrizioDeriv_zero`, `MeasureTheory.caputoFabrizioDeriv_const`,
  `MeasureTheory.caputoFabrizioDeriv_neg`, `MeasureTheory.caputoFabrizioDeriv_const_smul`,
  `MeasureTheory.caputoFabrizioDeriv_add`, `MeasureTheory.caputoFabrizioDeriv_sub`,
  `MeasureTheory.caputoFabrizioDeriv_congr`, `MeasureTheory.caputoFabrizioDeriv_comp_sub_right`,
  `MeasureTheory.norm_caputoFabrizioDeriv_le`: boundary, linearity, translation, and norm rules.
- `MeasureTheory.caputoFabrizioDeriv_zero_order`, `MeasureTheory.continuousOn_caputoFabrizioDeriv`,
  `MeasureTheory.hasDerivAt_caputoFabrizioDeriv`, `MeasureTheory.deriv_caputoFabrizioDeriv`:
  order-zero reduction, continuity on $[a, b]$, and fundamental differential identity.
- `MeasureTheory.caputoFabrizioDeriv_sub_eq_exp_smul`,
  `MeasureTheory.caputoFabrizioDeriv_sub_eq_exp_smul_Ici`,
  `MeasureTheory.caputoFabrizioDeriv_eq_iff_ode_Icc`,
  `MeasureTheory.caputoFabrizioDeriv_eq_iff_ode_Ici`,
  `MeasureTheory.caputoFabrizioIntegral`,
  `MeasureTheory.caputoFabrizioIntegral_caputoFabrizioDeriv`,
  `MeasureTheory.caputoFabrizioDeriv_caputoFabrizioIntegral`: compatibility defect, ODE
  equivalence, and Losada–Nieto two-sided inversion.
- `MeasureTheory.caputoFabrizioDeriv_id_sub`,
  `MeasureTheory.exists_not_caputoFabrizioDeriv_eq_nonzero_const`,
  `MeasureTheory.exists_ode_solution_not_caputoFabrizioDeriv_eq`: explicit evaluation and sharpness
  witnesses on $\mathbb{R}$.

## References

* Caterina Balzotti, Mirko D'Ovidio, Anna Chiara Lai, Paola Loreti, *Effects of fractional
  derivatives in epidemic models*, arXiv:2107.02877 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

/-! ### 1. Definitions, Integrability Guards, and Nontriviality Witnesses -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Caputo–Fabrizio fractional derivative
$({}^{\mathrm{CF}} D_a^\alpha u)(t) =
\frac{M(\alpha)}{1 - \alpha} \int_{(a, t)}
\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - s)\bigr) u'(s)\,\mathrm{d}s$
of order $\alpha < 1$ anchored at $a \in \mathbb{R}$, with normalization profile $M$. -/
noncomputable def caputoFabrizioDeriv (M : ℝ → ℝ) (α a : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  (M α / (1 - α)) • ∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioDeriv`. -/
lemma caputoFabrizioDeriv_def (M : ℝ → ℝ) (α a : ℝ) (u : ℝ → E) (t : ℝ) :
    caputoFabrizioDeriv M α a u t =
      (M α / (1 - α)) • ∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s := rfl

/-- Integrability predicate for the Caputo–Fabrizio kernel integral of `u` at `(α, a, t)`. -/
def CaputoFabrizioIntegrable (α a : ℝ) (u : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s) (Ioo a t)

/-- Unfolding equivalence for `MeasureTheory.CaputoFabrizioIntegrable`. -/
@[simp, grind =] theorem caputoFabrizioIntegrable_iff {α a : ℝ} {u : ℝ → E} {t : ℝ} :
    CaputoFabrizioIntegrable α a u t ↔
      IntegrableOn (fun s ↦ Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s) (Ioo a t) :=
  Iff.rfl

/-- Whenever $t \le a$, every function satisfies `CaputoFabrizioIntegrable α a u t`. -/
theorem caputoFabrizioIntegrable_of_le {α a t : ℝ} (h : t ≤ a) (u : ℝ → E) :
    CaputoFabrizioIntegrable α a u t := by
  rw [caputoFabrizioIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function satisfies `CaputoFabrizioIntegrable` at every `(α, a, t)`. -/
theorem caputoFabrizioIntegrable_zero (α a t : ℝ) :
    CaputoFabrizioIntegrable α a (0 : ℝ → E) t := by simp [CaputoFabrizioIntegrable]

/-- Every constant function satisfies `CaputoFabrizioIntegrable` at every `(α, a, t)`. -/
theorem caputoFabrizioIntegrable_const (α a : ℝ) (c : E) (t : ℝ) :
    CaputoFabrizioIntegrable α a (fun _ ↦ c) t := by
  simp [CaputoFabrizioIntegrable, deriv_const]

/-- `CaputoFabrizioIntegrable` is closed under negation. -/
theorem CaputoFabrizioIntegrable.neg {α a t : ℝ} {u : ℝ → E}
    (hu : CaputoFabrizioIntegrable α a u t) : CaputoFabrizioIntegrable α a (-u) t := by
  rw [caputoFabrizioIntegrable_iff] at hu ⊢
  simp_rw [deriv.neg', smul_neg]; exact hu.neg

/-- `CaputoFabrizioIntegrable` is closed under real scalar multiplication. -/
theorem CaputoFabrizioIntegrable.smul {α a t : ℝ} {u : ℝ → E} (c : ℝ)
    (hu : CaputoFabrizioIntegrable α a u t) : CaputoFabrizioIntegrable α a (c • u) t := by
  rw [caputoFabrizioIntegrable_iff] at hu ⊢
  have heq : (fun s ↦ Real.exp (-(α / (1 - α)) * (t - s)) • deriv (c • u) s) =
      fun s ↦ c • (Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s) := by
    ext s; rw [deriv_const_smul_field, smul_comm]
  rw [heq]; exact hu.smul c

/-- `CaputoFabrizioIntegrable` is closed under addition when both functions are differentiable on
$(a, t)$. -/
theorem CaputoFabrizioIntegrable.add {α a t : ℝ} {u v : ℝ → E}
    (hu : CaputoFabrizioIntegrable α a u t) (hv : CaputoFabrizioIntegrable α a v t)
    (hu_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s)
    (hv_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s) :
    CaputoFabrizioIntegrable α a (u + v) t := by
  rw [caputoFabrizioIntegrable_iff] at hu hv ⊢
  refine (hu.add hv).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  rw [Pi.add_apply, deriv_add (hu_diff s hs) (hv_diff s hs), smul_add]

/-- `CaputoFabrizioIntegrable` is closed under subtraction when both functions are differentiable on
$(a, t)$. -/
theorem CaputoFabrizioIntegrable.sub {α a t : ℝ} {u v : ℝ → E}
    (hu : CaputoFabrizioIntegrable α a u t) (hv : CaputoFabrizioIntegrable α a v t)
    (hu_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s)
    (hv_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s) :
    CaputoFabrizioIntegrable α a (u - v) t := by
  rw [caputoFabrizioIntegrable_iff] at hu hv ⊢
  refine (hu.sub hv).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  rw [Pi.sub_apply, deriv_sub (hu_diff s hs) (hv_diff s hs), smul_sub]

/-- Any function whose derivative `deriv u` is continuous on $[a, t]$ satisfies
`CaputoFabrizioIntegrable α a u t`. -/
theorem ContinuousOn.caputoFabrizioIntegrable {α a t : ℝ} {u : ℝ → E}
    (hu : ContinuousOn (deriv u) (Icc a t)) : CaputoFabrizioIntegrable α a u t := by
  rcases le_or_gt t a with hle | _
  · exact caputoFabrizioIntegrable_of_le hle u
  · rw [caputoFabrizioIntegrable_iff]
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.smul hu

/-- Any $C^1$ function on $[a, t]$ satisfies `CaputoFabrizioIntegrable α a u t`. -/
theorem ContDiffOn.caputoFabrizioIntegrable {α a t : ℝ} {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Icc a t)) : CaputoFabrizioIntegrable α a u t := by
  rcases le_or_gt t a with hle | hlt
  · exact caputoFabrizioIntegrable_of_le hle u
  · have hcont : ContinuousOn
        (fun s ↦ Real.exp (-(α / (1 - α)) * (t - s)) • derivWithin u (Icc a t) s) (Icc a t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.smul
        (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)
    rw [caputoFabrizioIntegrable_iff]
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

/-- Positive non-vacuity witness: on any `[Nontrivial E]` normed space, for all $\alpha, a, t$,
there exists a non-constant function with nonzero derivative satisfying
`CaputoFabrizioIntegrable α a u t`. -/
theorem exists_caputoFabrizioIntegrable [Nontrivial E] (α a t : ℝ) :
    ∃ u : ℝ → E, deriv u ≠ 0 ∧ CaputoFabrizioIntegrable α a u t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun s ↦ s • v, fun h ↦ hv ?_, ?_⟩
  · have h0 := congrFun h 0
    have hd : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rwa [hd.deriv, one_smul] at h0
  · refine ContinuousOn.caputoFabrizioIntegrable ?_
    have hd : deriv (fun s : ℝ ↦ s • v) = fun _ ↦ v := by
      ext s; simpa using ((hasDerivAt_id' s).smul_const v).deriv
    rw [hd]
    exact continuousOn_const

/-- Negative non-tautology witness: on any `[Nontrivial E]` normed space, for $a < t$, there
exists a function failing `CaputoFabrizioIntegrable α a u t`. -/
theorem exists_not_caputoFabrizioIntegrable [Nontrivial E] (α : ℝ) {a t : ℝ} (hat : a < t) :
    ∃ u : ℝ → E, ¬ CaputoFabrizioIntegrable α a u t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun s ↦ Real.log (t - s) • v, fun h ↦ ?_⟩
  rw [caputoFabrizioIntegrable_iff] at h
  let c := α / (1 - α)
  let C := Real.exp (-|c| * (t - a)) * ‖v‖
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hC : 0 < C := mul_pos (Real.exp_pos _) hv_pos
  have hnorm : IntegrableOn
      (fun s ↦ ‖Real.exp (-c * (t - s)) • deriv (fun r ↦ Real.log (t - r) • v) s‖)
      (Ioo a t) := h.norm
  have hinv_le : IntegrableOn (fun s : ℝ ↦ C * (t - s)⁻¹) (Ioo a t) := by
    refine hnorm.mono' ((Measurable.mul measurable_const
      ((measurable_const.sub measurable_id).inv)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsub_le : t - s ≤ t - a := sub_le_sub_left hs.1.le t
    have hd : HasDerivAt (fun r : ℝ ↦ Real.log (t - r) • v) ((-(t - s)⁻¹) • v) s := by
      have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (t - r)) (-1 / (t - s)) s :=
        ((hasDerivAt_id' s).const_sub t).log hts.ne'
      exact (hlog.congr_deriv (by ring)).smul_const v
    have hexp_ge : Real.exp (-|c| * (t - a)) ≤ Real.exp (-c * (t - s)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -|c| * (t - a) ≤ -|c| * (t - s) := by
        nlinarith [abs_nonneg c]
      have h2 : -|c| * (t - s) ≤ -c * (t - s) := by
        nlinarith [le_abs_self c]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hC, abs_of_pos (inv_pos.mpr hts), hd.deriv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (inv_pos.mpr hts)]
    calc C * (t - s)⁻¹
        = Real.exp (-|c| * (t - a)) * ((t - s)⁻¹ * ‖v‖) := by dsimp [C]; ring
      _ ≤ Real.exp (-c * (t - s)) * ((t - s)⁻¹ * ‖v‖) := by
          gcongr
  have hinv : IntegrableOn (fun s : ℝ ↦ (t - s)⁻¹) (Ioo a t) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp hinv_le
  have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 (t - a) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hinv
    simpa [sub_self] using (h1.comp_sub_left t).symm
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le (sub_pos.mpr hat).le]; exact ⟨le_rfl, (sub_pos.mpr hat).le⟩)

end Defs

/-! ### 2. Boundary Vanishing, Linearity, Translation, and Norm Bounds -/

section LinearProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `caputoFabrizioDeriv M α a u t` depends only on the values of `u` on `Set.Ioo a t`. -/
theorem caputoFabrizioDeriv_congr {M : ℝ → ℝ} {α a t : ℝ} {u v : ℝ → E}
    (h : EqOn u v (Ioo a t)) :
    caputoFabrizioDeriv M α a u t = caputoFabrizioDeriv M α a v t := by
  rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hev : u =ᶠ[𝓝 s] v := eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) h
  rw [hev.deriv_eq]

/-- `caputoFabrizioDeriv M α a u t` depends only on the values of `deriv u` on `Set.Ioo a t`. -/
theorem caputoFabrizioDeriv_congr_deriv {M : ℝ → ℝ} {α a t : ℝ} {u v : ℝ → E}
    (h : EqOn (deriv u) (deriv v) (Ioo a t)) :
    caputoFabrizioDeriv M α a u t = caputoFabrizioDeriv M α a v t := by
  rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Whenever $t \le a$, `caputoFabrizioDeriv M α a u t = 0`. -/
@[grind =] theorem caputoFabrizioDeriv_of_le {M : ℝ → ℝ} {α a t : ℝ} (h : t ≤ a) (u : ℝ → E) :
    caputoFabrizioDeriv M α a u t = 0 := by
  rw [caputoFabrizioDeriv_def, Ioo_eq_empty_of_le h, setIntegral_empty, smul_zero]

/-- At the basepoint `t = a`, `caputoFabrizioDeriv M α a u a = 0`. -/
@[simp, grind =] theorem caputoFabrizioDeriv_same (M : ℝ → ℝ) (α a : ℝ) (u : ℝ → E) :
    caputoFabrizioDeriv M α a u a = 0 := caputoFabrizioDeriv_of_le le_rfl u

/-- `caputoFabrizioDeriv` vanishes on the zero function. -/
@[simp, grind =] theorem caputoFabrizioDeriv_zero (M : ℝ → ℝ) (α a t : ℝ) :
    caputoFabrizioDeriv M α a (0 : ℝ → E) t = 0 := by
  simp [caputoFabrizioDeriv_def]

/-- `caputoFabrizioDeriv` vanishes identically on constant functions. -/
@[simp] theorem caputoFabrizioDeriv_const (M : ℝ → ℝ) (α a : ℝ) (c : E) (t : ℝ) :
    caputoFabrizioDeriv M α a (fun _ ↦ c) t = 0 := by
  simp [caputoFabrizioDeriv_def, deriv_const]

/-- `caputoFabrizioDeriv` commutes with negation. -/
@[simp, grind =] theorem caputoFabrizioDeriv_neg (M : ℝ → ℝ) (α a : ℝ) (u : ℝ → E) (t : ℝ) :
    caputoFabrizioDeriv M α a (-u) t = -caputoFabrizioDeriv M α a u t := by
  simp [caputoFabrizioDeriv_def, deriv.neg', integral_neg]

/-- `caputoFabrizioDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoFabrizioDeriv_const_smul (M : ℝ → ℝ) (α a c : ℝ) (u : ℝ → E)
    (t : ℝ) :
    caputoFabrizioDeriv M α a (c • u) t = c • caputoFabrizioDeriv M α a u t := by
  rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def]
  have heq : (∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv (c • u) s) =
      c • ∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [deriv_const_smul_field, smul_comm]
  rw [heq, smul_comm]

/-- Additivity of `caputoFabrizioDeriv` on integrable functions differentiable on $(a, t)$. -/
theorem caputoFabrizioDeriv_add {M : ℝ → ℝ} {α a t : ℝ} {u v : ℝ → E}
    (hu : CaputoFabrizioIntegrable α a u t) (hv : CaputoFabrizioIntegrable α a v t)
    (hu_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s)
    (hv_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s) :
    caputoFabrizioDeriv M α a (u + v) t =
      caputoFabrizioDeriv M α a u t + caputoFabrizioDeriv M α a v t := by
  rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def, caputoFabrizioDeriv_def, ← smul_add]
  congr 1
  rw [← integral_add hu hv]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [deriv_add (hu_diff s hs) (hv_diff s hs), smul_add]

/-- Subtractivity of `caputoFabrizioDeriv` on integrable functions differentiable on $(a, t)$. -/
theorem caputoFabrizioDeriv_sub {M : ℝ → ℝ} {α a t : ℝ} {u v : ℝ → E}
    (hu : CaputoFabrizioIntegrable α a u t) (hv : CaputoFabrizioIntegrable α a v t)
    (hu_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s)
    (hv_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ v s) :
    caputoFabrizioDeriv M α a (u - v) t =
      caputoFabrizioDeriv M α a u t - caputoFabrizioDeriv M α a v t := by
  rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def, caputoFabrizioDeriv_def, ← smul_sub]
  congr 1
  rw [← integral_sub hu hv]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [deriv_sub (hu_diff s hs) (hv_diff s hs), smul_sub]

/-- Factoring out the time-dependent exponential $\exp\bigl(-\frac{\alpha}{1 - \alpha} t\bigr)$
from `caputoFabrizioDeriv`. -/
theorem caputoFabrizioDeriv_eq_exp_smul_integral (M : ℝ → ℝ) (α a : ℝ) (u : ℝ → E) (t : ℝ) :
    caputoFabrizioDeriv M α a u t =
      ((M α / (1 - α)) * Real.exp (-(α / (1 - α)) * t)) •
        ∫ s in Ioo a t, Real.exp ((α / (1 - α)) * s) • deriv u s := by
  rw [caputoFabrizioDeriv_def, mul_smul]
  congr 1
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- Translation invariance of `caputoFabrizioDeriv`. -/
theorem caputoFabrizioDeriv_comp_sub_right (M : ℝ → ℝ) (α a c : ℝ) (u : ℝ → E) (t : ℝ) :
    caputoFabrizioDeriv M α (a + c) (fun s ↦ u (s - c)) (t + c) =
      caputoFabrizioDeriv M α a u t := by
  rcases le_or_gt t a with hle | hlt
  · rw [caputoFabrizioDeriv_of_le (by linarith), caputoFabrizioDeriv_of_le hle]
  · have hderiv : ∀ s : ℝ, deriv (fun r ↦ u (r - c)) s = deriv u (s - c) := by
      intro s
      by_cases hd : DifferentiableAt ℝ u (s - c)
      · exact ((hd.hasDerivAt.scomp s ((hasDerivAt_id' s).sub_const c)).congr_deriv
          (one_smul _ _)).deriv
      · have hd' : ¬ DifferentiableAt ℝ (fun r ↦ u (r - c)) s :=
          fun h ↦ hd (differentiableAt_comp_sub_const.mp h)
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
    rw [caputoFabrizioDeriv_def, caputoFabrizioDeriv_def]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : a + c ≤ t + c),
      ← intervalIntegral.integral_of_le hlt.le]
    have hcongr : (∫ s in a + c..t + c,
        Real.exp (-(α / (1 - α)) * (t + c - s)) • deriv (fun r ↦ u (r - c)) s) =
        ∫ s in a + c..t + c, Real.exp (-(α / (1 - α)) * (t - (s - c))) • deriv u (s - c) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hderiv s, show t + c - s = t - (s - c) by ring]
    rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun r ↦ Real.exp (-(α / (1 - α)) * (t - r)) • deriv u r) c,
      add_sub_cancel_right, add_sub_cancel_right]

/-- Elementary $L^\infty$ norm bound on `caputoFabrizioDeriv` for $0 \le \alpha < 1$: when
$\|u'(s)\| \le K$ on $(a, t)$ and $a \le t$,
$\|({}^{\mathrm{CF}} D_a^\alpha u)(t)\| \le \frac{|M(\alpha)|}{1 - \alpha} K (t - a)$. -/
theorem norm_caputoFabrizioDeriv_le {M : ℝ → ℝ} {α a t K : ℝ} {u : ℝ → E}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hat : a ≤ t) (hK : ∀ s ∈ Ioo a t, ‖deriv u s‖ ≤ K) :
    ‖caputoFabrizioDeriv M α a u t‖ ≤ (|M α| / (1 - α)) * K * (t - a) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  · have hK_nn : 0 ≤ K :=
      (norm_nonneg (deriv u ((a + t) / 2))).trans (hK _ ⟨by linarith, by linarith⟩)
    have h1α : 0 < 1 - α := sub_pos.mpr hα₁
    have hc : 0 ≤ α / (1 - α) := div_nonneg hα₀ h1α.le
    have hdom : IntegrableOn (fun _ : ℝ ↦ K) (Ioo a t) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hint : ‖∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s‖ ≤
        K * (t - a) := by
      calc ‖∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s‖
          ≤ ∫ _ in Ioo a t, K := by
            refine norm_integral_le_of_norm_le hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t - s := sub_pos.mpr hs.2
            have hexp_le : Real.exp (-(α / (1 - α)) * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (-(α / (1 - α)) * (t - s)) * ‖deriv u s‖
                ≤ 1 * K := mul_le_mul hexp_le (hK s hs) (norm_nonneg _) zero_le_one
              _ = K := one_mul K
        _ = K * (t - a) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlt.le, mul_comm]
    rw [caputoFabrizioDeriv_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h1α]
    calc (|M α| / (1 - α)) *
          ‖∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s‖
        ≤ (|M α| / (1 - α)) * (K * (t - a)) :=
          mul_le_mul_of_nonneg_left hint (div_nonneg (abs_nonneg _) h1α.le)
      _ = (|M α| / (1 - α)) * K * (t - a) := by ring

/-- Sharp exponential $L^\infty$ norm bound on `caputoFabrizioDeriv` for $0 < \alpha < 1$: when
$\|u'(s)\| \le K$ on $(a, t)$ and $a \le t$,
$\|({}^{\mathrm{CF}} D_a^\alpha u)(t)\| \le \frac{|M(\alpha)|}{\alpha} K
\bigl(1 - \exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr)\bigr)$. -/
private lemma integral_Ioo_exp_neg_mul {c a t : ℝ} (hc : 0 < c) (hat : a ≤ t) :
    ∫ s in Ioo a t, Real.exp (-c * (t - s)) = c⁻¹ * (1 - Real.exp (-c * (t - a))) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ ↦ Real.exp (-c * r)) t (a := a) (b := t)
  simp only [sub_self] at hcomp
  rw [hcomp]
  have hF : ∀ r ∈ uIcc (0 : ℝ) (t - a),
      HasDerivAt (fun x : ℝ ↦ (-c)⁻¹ * Real.exp (-c * x)) (Real.exp (-c * r)) r := by
    intro r _
    have hd := ((hasDerivAt_id' r).const_mul (-c)).exp.const_mul (-c)⁻¹
    refine hd.congr_deriv ?_
    field_simp [hc.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hftc, mul_zero, Real.exp_zero]
  ring

theorem norm_caputoFabrizioDeriv_le_exp {M : ℝ → ℝ} {α a t K : ℝ} {u : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hat : a ≤ t) (hK : ∀ s ∈ Ioo a t, ‖deriv u s‖ ≤ K) :
    ‖caputoFabrizioDeriv M α a u t‖ ≤
      (|M α| / α) * K * (1 - Real.exp (-(α / (1 - α)) * (t - a))) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  · have h1α : 0 < 1 - α := sub_pos.mpr hα₁
    let c := α / (1 - α)
    have hc : 0 < c := div_pos hα₀ h1α
    have hcont : Continuous fun s : ℝ ↦ K * Real.exp (-c * (t - s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))
    have hdom : IntegrableOn (fun s : ℝ ↦ K * Real.exp (-c * (t - s))) (Ioo a t) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint : ‖∫ s in Ioo a t, Real.exp (-c * (t - s)) • deriv u s‖ ≤
        ∫ s in Ioo a t, K * Real.exp (-c * (t - s)) := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK s hs) (Real.exp_pos _).le
    have heval : (∫ s in Ioo a t, K * Real.exp (-c * (t - s))) =
        K * (c⁻¹ * (1 - Real.exp (-c * (t - a)))) := by
      rw [integral_const_mul, integral_Ioo_exp_neg_mul hc hlt.le]
    rw [caputoFabrizioDeriv_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h1α]
    calc (|M α| / (1 - α)) *
          ‖∫ s in Ioo a t, Real.exp (-(α / (1 - α)) * (t - s)) • deriv u s‖
        ≤ (|M α| / (1 - α)) * (K * (c⁻¹ * (1 - Real.exp (-c * (t - a))))) := by
          rw [← heval]
          exact mul_le_mul_of_nonneg_left hint (div_nonneg (abs_nonneg _) h1α.le)
      _ = (|M α| / α) * K * (1 - Real.exp (-(α / (1 - α)) * (t - a))) := by
          dsimp [c]
          field_simp [hα₀.ne', h1α.ne']

end LinearProps

/-! ### 3. Order-Zero Reduction, Differential Identity, and Continuity -/

section BanachCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At order $\alpha = 0$, the Caputo–Fabrizio derivative reduces to $M(0) \bullet (u(t) - u(a))$
for every $u \in C^1([a, t]; E)$ and $a \le t$. -/
theorem caputoFabrizioDeriv_zero_order (M : ℝ → ℝ) {a t : ℝ} {u : ℝ → E}
    (hat : a ≤ t) (hu : ContDiffOn ℝ 1 u (Icc a t)) :
    caputoFabrizioDeriv M 0 a u t = M 0 • (u t - u a) := by
  rw [caputoFabrizioDeriv_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, sub_zero, div_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hu hat]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exists_continuous_eqOn_Icc {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine ⟨fun t ↦ f (clamp t),
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem,
    fun t ht ↦ ?_⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuousOn_setIntegral_Ioo_of_continuousOn {a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun y ↦ ∫ s in Ioo a y, f s) (Icc a b) := by
  obtain ⟨fext, hfext, hfext_eq⟩ := exists_continuous_eqOn_Icc hab hf
  have hcont : Continuous (fun y ↦ ∫ s in a..y, fext s) :=
    Differentiable.continuous fun y ↦
      (hfext.integral_hasStrictDerivAt a y).hasDerivAt.differentiableAt
  refine hcont.continuousOn.congr fun y hy ↦ ?_
  dsimp only
  rcases eq_or_lt_of_le hy.1 with rfl | hay
  · simp
  · rw [intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (hfext_eq ⟨hs.1.le, hs.2.le.trans hy.2⟩).symm

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ s in Ioo a y, f s) (f x) x := by
  obtain ⟨fext, hfext, hfext_eq⟩ := exists_continuous_eqOn_Icc (hx.1.le.trans hx.2.le) hf
  have hderiv : HasDerivAt (fun y ↦ ∫ s in a..y, fext s) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    (hfext_eq ⟨hs.1.le, hs.2.le.trans hy.2.le⟩).symm

private lemma caputoFabrizioKernel_continuousOn (M : ℝ → ℝ) (α a b : ℝ) {v : ℝ → E}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn
      (fun y ↦ ((M α / (1 - α)) * Real.exp (-(α / (1 - α)) * y)) •
        ∫ s in Ioo a y, Real.exp ((α / (1 - α)) * s) • v s)
      (Icc a b) := by
  have hcont_exp : Continuous (fun y : ℝ ↦ (M α / (1 - α)) * Real.exp (-(α / (1 - α)) * y)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hv_exp : ContinuousOn (fun s ↦ Real.exp ((α / (1 - α)) * s) • v s) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hv
  exact hcont_exp.continuousOn.smul (continuousOn_setIntegral_Ioo_of_continuousOn hab hv_exp)

private lemma caputoFabrizioKernel_hasDerivAt (M : ℝ → ℝ) (α a b t : ℝ) {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt
      (fun y ↦ ((M α / (1 - α)) * Real.exp (-(α / (1 - α)) * y)) •
        ∫ s in Ioo a y, Real.exp ((α / (1 - α)) * s) • v s)
      ((M α / (1 - α)) • v t -
        (α / (1 - α)) •
          (((M α / (1 - α)) * Real.exp (-(α / (1 - α)) * t)) •
            ∫ s in Ioo a t, Real.exp ((α / (1 - α)) * s) • v s))
      t := by
  let c := α / (1 - α)
  let B := M α / (1 - α)
  have hv_exp : ContinuousOn (fun s ↦ Real.exp (c * s) • v s) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hv
  have hI : HasDerivAt (fun y ↦ ∫ s in Ioo a y, Real.exp (c * s) • v s)
      (Real.exp (c * t) • v t) t :=
    hasDerivAt_setIntegral_Ioo_of_continuousOn hv_exp ht
  have hφ : HasDerivAt (fun y : ℝ ↦ B * Real.exp (-c * y))
      (B * (Real.exp (-c * t) * (-c))) t := by
    simpa [mul_assoc] using (((hasDerivAt_id' t).const_mul (-c)).exp.const_mul B)
  refine (hφ.smul hI).congr_deriv ?_
  have hexp_cancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]
  rw [smul_smul, show B * Real.exp (-c * t) * Real.exp (c * t) = B by
      rw [mul_assoc, hexp_cancel, mul_one]]
  rw [show B * (Real.exp (-c * t) * (-c)) = -(c * (B * Real.exp (-c * t))) by ring]
  rw [neg_smul, mul_smul, ← sub_eq_add_neg]

/-- Continuity of $t \mapsto ({}^{\mathrm{CF}} D_a^\alpha u)(t)$ on $[a, b]$ when `deriv u` is
continuous on $[a, b]$. -/
theorem continuousOn_caputoFabrizioDeriv_of_continuousOn {M : ℝ → ℝ} {α a b : ℝ} {u : ℝ → E}
    (hab : a ≤ b) (hu : ContinuousOn (deriv u) (Icc a b)) :
    ContinuousOn (caputoFabrizioDeriv M α a u) (Icc a b) := by
  refine (caputoFabrizioKernel_continuousOn M α a b hab hu).congr fun y _ ↦ ?_
  exact caputoFabrizioDeriv_eq_exp_smul_integral M α a u y

/-- Continuity of $t \mapsto ({}^{\mathrm{CF}} D_a^\alpha u)(t)$ on $[a, b]$ for
$u \in C^1([a, b]; E)$. -/
theorem continuousOn_caputoFabrizioDeriv {M : ℝ → ℝ} {α a b : ℝ} {u : ℝ → E}
    (hab : a ≤ b) (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ContinuousOn (caputoFabrizioDeriv M α a u) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [continuousOn_singleton]
  · let v := derivWithin u (Icc a b)
    have hv : ContinuousOn v (Icc a b) := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    refine (caputoFabrizioKernel_continuousOn M α a b hab hv).congr fun y hy ↦ ?_
    rw [caputoFabrizioDeriv_eq_exp_smul_integral]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le hy.2⟩
    dsimp only [v]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_ab.1 hs_ab.2)]

/-- **Fundamental Caputo–Fabrizio differential identity** (continuous-derivative version): for
`ContinuousOn (deriv u) (Icc a b)` and $t \in (a, b)$,
$\frac{\mathrm{d}}{\mathrm{d}t}({}^{\mathrm{CF}} D_a^\alpha u)(t) =
\frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} ({}^{\mathrm{CF}} D_a^\alpha u)(t)$.
-/
theorem hasDerivAt_caputoFabrizioDeriv_of_continuousOn {M : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hu : ContinuousOn (deriv u) (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (caputoFabrizioDeriv M α a u)
      ((M α / (1 - α)) • deriv u t - (α / (1 - α)) • caputoFabrizioDeriv M α a u t) t := by
  have hd := caputoFabrizioKernel_hasDerivAt M α a b t hu ht
  rw [← caputoFabrizioDeriv_eq_exp_smul_integral M α a u t] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    caputoFabrizioDeriv_eq_exp_smul_integral M α a u y)

/-- **Fundamental Caputo–Fabrizio differential identity** ($C^1$ version): for
$u \in C^1([a, b]; E)$ and $t \in (a, b)$,
$\frac{\mathrm{d}}{\mathrm{d}t}({}^{\mathrm{CF}} D_a^\alpha u)(t) =
\frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} ({}^{\mathrm{CF}} D_a^\alpha u)(t)$.
-/
theorem hasDerivAt_caputoFabrizioDeriv {M : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (caputoFabrizioDeriv M α a u)
      ((M α / (1 - α)) • deriv u t - (α / (1 - α)) • caputoFabrizioDeriv M α a u t) t := by
  have hab : a < b := ht.1.trans ht.2
  let v := derivWithin u (Icc a b)
  have hv : ContinuousOn v (Icc a b) := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hd := caputoFabrizioKernel_hasDerivAt M α a b t hv ht
  have hv_eq : ∀ y ∈ Ioo a b,
      caputoFabrizioDeriv M α a u y =
        ((M α / (1 - α)) * Real.exp (-(α / (1 - α)) * y)) •
          ∫ s in Ioo a y, Real.exp ((α / (1 - α)) * s) • v s := by
    intro y hy
    rw [caputoFabrizioDeriv_eq_exp_smul_integral]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans hy.2⟩
    dsimp only [v]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_ab.1 hs_ab.2)]
  have hvt : v t = deriv u t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  rw [hvt, ← hv_eq t ht] at hd
  exact hd.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hv_eq)

/-- Half-line differential identity for `caputoFabrizioDeriv`: for $u \in C^1([a, \infty); E)$
and $t > a$,
$\frac{\mathrm{d}}{\mathrm{d}t}({}^{\mathrm{CF}} D_a^\alpha u)(t) =
\frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} ({}^{\mathrm{CF}} D_a^\alpha u)(t)$.
-/
theorem hasDerivAt_caputoFabrizioDeriv_Ioi {M : ℝ → ℝ} {α a t : ℝ} {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Ici a)) (ht : t ∈ Ioi a) :
    HasDerivAt (caputoFabrizioDeriv M α a u)
      ((M α / (1 - α)) • deriv u t - (α / (1 - α)) • caputoFabrizioDeriv M α a u t) t :=
  hasDerivAt_caputoFabrizioDeriv (hu.mono Icc_subset_Ici_self) ⟨ht, lt_add_one t⟩

/-- Derivative formula for `caputoFabrizioDeriv` under continuous `deriv u` on $[a, b]$. -/
theorem deriv_caputoFabrizioDeriv_of_continuousOn {M : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hu : ContinuousOn (deriv u) (Icc a b)) (ht : t ∈ Ioo a b) :
    deriv (caputoFabrizioDeriv M α a u) t =
      (M α / (1 - α)) • deriv u t - (α / (1 - α)) • caputoFabrizioDeriv M α a u t :=
  (hasDerivAt_caputoFabrizioDeriv_of_continuousOn hu ht).deriv

/-- Derivative formula for `caputoFabrizioDeriv` for $u \in C^1([a, b]; E)$. -/
theorem deriv_caputoFabrizioDeriv {M : ℝ → ℝ} {α a b t : ℝ} {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (ht : t ∈ Ioo a b) :
    deriv (caputoFabrizioDeriv M α a u) t =
      (M α / (1 - α)) • deriv u t - (α / (1 - α)) • caputoFabrizioDeriv M α a u t :=
  (hasDerivAt_caputoFabrizioDeriv hu ht).deriv

end BanachCalculus

/-! ### 4. ODE Equivalence, Compatibility Defect, and Losada–Nieto Inversion -/

section ODEAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma caputoFabrizioDeriv_sub_eq_exp_smul_aux {M : ℝ → ℝ} {α a b t : ℝ} {u g : ℝ → E}
    (hcont : ContinuousOn (caputoFabrizioDeriv M α a u) (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt (caputoFabrizioDeriv M α a u)
      ((M α / (1 - α)) • deriv u s - (α / (1 - α)) • caputoFabrizioDeriv M α a u s) s)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hg_ode : ∀ s ∈ Ioo a b,
      deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s)
    (ht : t ∈ Icc a b) :
    caputoFabrizioDeriv M α a u t - g t =
      -(Real.exp (-(α / (1 - α)) * (t - a)) • g a) := by
  let c := α / (1 - α)
  let w : ℝ → E := fun s ↦ Real.exp (c * s) • (caputoFabrizioDeriv M α a u s - g s)
  have hw_cont : ContinuousOn w (Icc a t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((hcont.sub hg_cont).mono (Icc_subset_Icc_right ht.2))
  have hw_deriv : ∀ s ∈ Ioo a t, HasDerivAt w 0 s := by
    intro s hs
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hg_s : HasDerivAt g ((M α / (1 - α)) • deriv u s - c • g s) s := by
      rw [← hg_ode s hs_ab]; exact (hg_diff s hs_ab).hasDerivAt
    have hdiff_s : HasDerivAt (fun r ↦ caputoFabrizioDeriv M α a u r - g r)
        ((-c) • (caputoFabrizioDeriv M α a u s - g s)) s := by
      refine ((hderiv s hs_ab).sub hg_s).congr_deriv ?_
      rw [neg_smul, smul_sub]
      abel
    have hexp_s : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s :=
      ((hasDerivAt_id' s).const_mul c).exp.congr_deriv (by ring)
    refine (hexp_s.smul hdiff_s).congr_deriv ?_
    rw [smul_smul, ← add_smul]
    simp [mul_comm c]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hw_cont hw_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hw_eq : w t = w a := (sub_eq_zero.mp hftc.symm)
  have hwa : w a = -(Real.exp (c * a) • g a) := by
    dsimp [w]
    rw [caputoFabrizioDeriv_same, zero_sub, smul_neg]
  calc caputoFabrizioDeriv M α a u t - g t
      = (Real.exp (-c * t) * Real.exp (c * t)) • (caputoFabrizioDeriv M α a u t - g t) := by
        rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (-c * t) • w t := by dsimp [w]; rw [mul_smul]
    _ = Real.exp (-c * t) • (-(Real.exp (c * a) • g a)) := by rw [hw_eq, hwa]
    _ = -(Real.exp (-c * (t - a)) • g a) := by
        rw [smul_neg, smul_smul, ← Real.exp_add]
        congr 3
        ring

/-- **Compatibility defect identity** (continuous-derivative version): if $g$ is continuous on
$[a, b]$, differentiable on $(a, b)$, and satisfies the differential equation
$g'(s) = \frac{M(\alpha)}{1 - \alpha} u'(s) - \frac{\alpha}{1 - \alpha} g(s)$ on $(a, b)$, then
for all $t \in [a, b]$,
$({}^{\mathrm{CF}} D_a^\alpha u)(t) - g(t) =
-\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr) \bullet g(a)$. -/
theorem caputoFabrizioDeriv_sub_eq_exp_smul_of_continuousOn {M : ℝ → ℝ} {α a b t : ℝ}
    {u g : ℝ → E} (hu : ContinuousOn (deriv u) (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hg_ode : ∀ s ∈ Ioo a b,
      deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s)
    (ht : t ∈ Icc a b) :
    caputoFabrizioDeriv M α a u t - g t =
      -(Real.exp (-(α / (1 - α)) * (t - a)) • g a) :=
  caputoFabrizioDeriv_sub_eq_exp_smul_aux
    (continuousOn_caputoFabrizioDeriv_of_continuousOn (ht.1.trans ht.2) hu)
    (fun _ hs ↦ hasDerivAt_caputoFabrizioDeriv_of_continuousOn hu hs)
    hg_cont hg_diff hg_ode ht

/-- **Compatibility defect identity** on $[a, b]$ for $u \in C^1([a, b]; E)$: if $g$ is
continuous on $[a, b]$, differentiable on $(a, b)$, and solves
$g'(s) = \frac{M(\alpha)}{1 - \alpha} u'(s) - \frac{\alpha}{1 - \alpha} g(s)$ on $(a, b)$, then
for all $t \in [a, b]$,
$({}^{\mathrm{CF}} D_a^\alpha u)(t) - g(t) =
-\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr) \bullet g(a)$. -/
theorem caputoFabrizioDeriv_sub_eq_exp_smul {M : ℝ → ℝ} {α a b t : ℝ} {u g : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hg_ode : ∀ s ∈ Ioo a b,
      deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s)
    (ht : t ∈ Icc a b) :
    caputoFabrizioDeriv M α a u t - g t =
      -(Real.exp (-(α / (1 - α)) * (t - a)) • g a) :=
  caputoFabrizioDeriv_sub_eq_exp_smul_aux
    (continuousOn_caputoFabrizioDeriv (ht.1.trans ht.2) hu)
    (fun _ hs ↦ hasDerivAt_caputoFabrizioDeriv hu hs)
    hg_cont hg_diff hg_ode ht

/-- **Compatibility defect identity** on $[a, \infty)$ for $u \in C^1([a, \infty); E)$: if $g$ is
continuous on $[a, \infty)$, differentiable on $(a, \infty)$, and solves
$g'(s) = \frac{M(\alpha)}{1 - \alpha} u'(s) - \frac{\alpha}{1 - \alpha} g(s)$ on $(a, \infty)$,
then for all $t \ge a$,
$({}^{\mathrm{CF}} D_a^\alpha u)(t) - g(t) =
-\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr) \bullet g(a)$. -/
theorem caputoFabrizioDeriv_sub_eq_exp_smul_Ici {M : ℝ → ℝ} {α a t : ℝ} {u g : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Ici a))
    (hg_cont : ContinuousOn g (Ici a)) (hg_diff : ∀ s ∈ Ioi a, DifferentiableAt ℝ g s)
    (hg_ode : ∀ s ∈ Ioi a,
      deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s)
    (ht : t ∈ Ici a) :
    caputoFabrizioDeriv M α a u t - g t =
      -(Real.exp (-(α / (1 - α)) * (t - a)) • g a) :=
  caputoFabrizioDeriv_sub_eq_exp_smul (hu.mono Icc_subset_Ici_self)
    (hg_cont.mono Icc_subset_Ici_self) (fun _ hs ↦ hg_diff _ hs.1)
    (fun _ hs ↦ hg_ode _ hs.1) ⟨ht, (lt_add_one t).le⟩

/-- **Unconditional ODE equivalence on $[a, b]$** (`HasDerivAt` formulation): for $a \le b$ and
$u \in C^1([a, b]; E)$, we have ${}^{\mathrm{CF}} D_a^\alpha u = g$ on $[a, b]$ if and only if
$g$ is continuous on $[a, b]$, $g(a) = 0$, and $g$ solves the ODE
$g'(t) = \frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} g(t)$ on $(a, b)$. -/
theorem caputoFabrizioDeriv_eq_iff_hasDerivAt_Icc {M : ℝ → ℝ} {α a b : ℝ} {u g : ℝ → E}
    (hab : a ≤ b) (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    (∀ t ∈ Icc a b, caputoFabrizioDeriv M α a u t = g t) ↔
      ContinuousOn g (Icc a b) ∧ g a = 0 ∧
        ∀ t ∈ Ioo a b, HasDerivAt g
          ((M α / (1 - α)) • deriv u t - (α / (1 - α)) • g t) t := by
  constructor
  · intro h
    refine ⟨(continuousOn_caputoFabrizioDeriv hab hu).congr fun t ht ↦ (h t ht).symm, ?_, ?_⟩
    · rw [← h a (left_mem_Icc.mpr hab), caputoFabrizioDeriv_same]
    · intro t ht
      have hev : g =ᶠ[𝓝 t] caputoFabrizioDeriv M α a u :=
        eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ (h s (Ioo_subset_Icc_self hs)).symm
      rw [← h t (Ioo_subset_Icc_self ht)]
      exact (hasDerivAt_caputoFabrizioDeriv hu ht).congr_of_eventuallyEq hev
  · rintro ⟨hg_cont, hga, hg_deriv⟩ t ht
    have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s :=
      fun s hs ↦ (hg_deriv s hs).differentiableAt
    have hode : ∀ s ∈ Ioo a b,
        deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s :=
      fun s hs ↦ (hg_deriv s hs).deriv
    have hsub := caputoFabrizioDeriv_sub_eq_exp_smul hu hg_cont hdiff hode ht
    rw [hga, smul_zero, neg_zero] at hsub
    exact sub_eq_zero.mp hsub

/-- **ODE equivalence on $[a, b]$**: for $a \le b$, $u \in C^1([a, b]; E)$, and $g$ continuous on
$[a, b]$ and differentiable on $(a, b)$, we have ${}^{\mathrm{CF}} D_a^\alpha u = g$ on $[a, b]$
if and only if $g(a) = 0$ and
$g'(t) = \frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} g(t)$ for all
$t \in (a, b)$. -/
theorem caputoFabrizioDeriv_eq_iff_ode_Icc {M : ℝ → ℝ} {α a b : ℝ} {u g : ℝ → E}
    (hab : a ≤ b) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t) :
    (∀ t ∈ Icc a b, caputoFabrizioDeriv M α a u t = g t) ↔
      (g a = 0 ∧ ∀ t ∈ Ioo a b,
        deriv g t = (M α / (1 - α)) • deriv u t - (α / (1 - α)) • g t) := by
  rw [caputoFabrizioDeriv_eq_iff_hasDerivAt_Icc hab hu]
  refine ⟨fun ⟨_, hga, hd⟩ ↦ ⟨hga, fun t ht ↦ (hd t ht).deriv⟩,
    fun ⟨hga, hode⟩ ↦ ⟨hg_cont, hga, fun t ht ↦ ?_⟩⟩
  rw [← hode t ht]; exact (hg_diff t ht).hasDerivAt

/-- **Unconditional ODE equivalence on $[a, \infty)$** (`HasDerivAt` formulation): for
$u \in C^1([a, \infty); E)$, we have ${}^{\mathrm{CF}} D_a^\alpha u = g$ on $[a, \infty)$ if and
only if $g$ is continuous on $[a, \infty)$, $g(a) = 0$, and $g$ solves the ODE
$g'(t) = \frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} g(t)$ on $(a, \infty)$.
-/
theorem caputoFabrizioDeriv_eq_iff_hasDerivAt_Ici {M : ℝ → ℝ} {α a : ℝ} {u g : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Ici a)) :
    (∀ t ∈ Ici a, caputoFabrizioDeriv M α a u t = g t) ↔
      ContinuousOn g (Ici a) ∧ g a = 0 ∧
        ∀ t ∈ Ioi a, HasDerivAt g
          ((M α / (1 - α)) • deriv u t - (α / (1 - α)) • g t) t := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
    · have hc := (continuousOn_caputoFabrizioDeriv (show a ≤ t + 1 by linarith [mem_Ici.mp ht])
        (hu.mono Icc_subset_Ici_self)).congr fun s hs ↦ (h s hs.1).symm
      have hsub : Ico a (t + 1) ∈ 𝓝[Ici a] t :=
        mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t,
          fun s hs ↦ ⟨hs.2, hs.1⟩⟩
      exact (hc t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset hsub Ico_subset_Icc_self)
    · rw [← h a self_mem_Ici, caputoFabrizioDeriv_same]
    · intro t ht
      have hev : g =ᶠ[𝓝 t] caputoFabrizioDeriv M α a u :=
        eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (h s (Ioi_subset_Ici_self hs)).symm
      rw [← h t (Ioi_subset_Ici_self ht)]
      exact (hasDerivAt_caputoFabrizioDeriv_Ioi hu ht).congr_of_eventuallyEq hev
  · rintro ⟨hg_cont, hga, hg_deriv⟩ t ht
    have hdiff : ∀ s ∈ Ioi a, DifferentiableAt ℝ g s :=
      fun s hs ↦ (hg_deriv s hs).differentiableAt
    have hode : ∀ s ∈ Ioi a,
        deriv g s = (M α / (1 - α)) • deriv u s - (α / (1 - α)) • g s :=
      fun s hs ↦ (hg_deriv s hs).deriv
    have hsub := caputoFabrizioDeriv_sub_eq_exp_smul_Ici hu hg_cont hdiff hode ht
    rw [hga, smul_zero, neg_zero] at hsub
    exact sub_eq_zero.mp hsub

/-- **ODE equivalence on $[a, \infty)$**: for $u \in C^1([a, \infty); E)$, and $g$ continuous on
$[a, \infty)$ and differentiable on $(a, \infty)$, we have ${}^{\mathrm{CF}} D_a^\alpha u = g$ on
$[a, \infty)$ if and only if $g(a) = 0$ and
$g'(t) = \frac{M(\alpha)}{1 - \alpha} u'(t) - \frac{\alpha}{1 - \alpha} g(t)$ for all $t > a$.
-/
theorem caputoFabrizioDeriv_eq_iff_ode_Ici {M : ℝ → ℝ} {α a : ℝ} {u g : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Ici a))
    (hg_cont : ContinuousOn g (Ici a)) (hg_diff : ∀ t ∈ Ioi a, DifferentiableAt ℝ g t) :
    (∀ t ∈ Ici a, caputoFabrizioDeriv M α a u t = g t) ↔
      (g a = 0 ∧ ∀ t ∈ Ioi a,
        deriv g t = (M α / (1 - α)) • deriv u t - (α / (1 - α)) • g t) := by
  rw [caputoFabrizioDeriv_eq_iff_hasDerivAt_Ici hu]
  refine ⟨fun ⟨_, hga, hd⟩ ↦ ⟨hga, fun t ht ↦ (hd t ht).deriv⟩,
    fun ⟨hga, hode⟩ ↦ ⟨hg_cont, hga, fun t ht ↦ ?_⟩⟩
  rw [← hode t ht]; exact (hg_diff t ht).hasDerivAt

end ODEAndInversion

section IntegralDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Losada–Nieto left-sided Caputo–Fabrizio fractional integral
$({}^{\mathrm{CF}} I_a^\alpha g)(t) =
\frac{1 - \alpha}{M(\alpha)} g(t) + \frac{\alpha}{M(\alpha)} \int_{(a, t)} g(s)\,\mathrm{d}s$.
-/
noncomputable def caputoFabrizioIntegral (M : ℝ → ℝ) (α a : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  ((1 - α) / M α) • g t + (α / M α) • ∫ s in Ioo a t, g s

/-- Definitional unfolding of `MeasureTheory.caputoFabrizioIntegral`. -/
lemma caputoFabrizioIntegral_def (M : ℝ → ℝ) (α a : ℝ) (g : ℝ → E) (t : ℝ) :
    caputoFabrizioIntegral M α a g t =
      ((1 - α) / M α) • g t + (α / M α) • ∫ s in Ioo a t, g s := rfl

/-- At order $\alpha = 0$, the Losada–Nieto fractional integral reduces to
$(M(0))^{-1} \bullet g(t)$. -/
@[simp, grind =] theorem caputoFabrizioIntegral_zero_order (M : ℝ → ℝ) (a : ℝ) (g : ℝ → E)
    (t : ℝ) :
    caputoFabrizioIntegral M 0 a g t = (M 0)⁻¹ • g t := by
  simp [caputoFabrizioIntegral_def, one_div]

end IntegralDefs

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Caputo–Fabrizio Fundamental Theorem of Calculus (right-inverse)**: for $\alpha < 1$ with
$M(\alpha) \ne 0$, $a \le t$, and $u \in C^1([a, t]; E)$,
${}^{\mathrm{CF}} I_a^\alpha ({}^{\mathrm{CF}} D_a^\alpha u)(t) = u(t) - u(a)$. -/
theorem caputoFabrizioIntegral_caputoFabrizioDeriv {M : ℝ → ℝ} {α a t : ℝ} {u : ℝ → E}
    (hα : α < 1) (hM : M α ≠ 0) (hat : a ≤ t) (hu : ContDiffOn ℝ 1 u (Icc a t)) :
    caputoFabrizioIntegral M α a (caputoFabrizioDeriv M α a u) t = u t - u a := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp [caputoFabrizioIntegral_def]
  · let g := caputoFabrizioDeriv M α a u
    let v := derivWithin u (Icc a t)
    have hv_cont : ContinuousOn v (Icc a t) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hg_cont : ContinuousOn g (Icc a t) := continuousOn_caputoFabrizioDeriv hat hu
    have hderiv_v : ∀ s ∈ Ioo a t,
        HasDerivAt g ((M α / (1 - α)) • v s - (α / (1 - α)) • g s) s := by
      intro s hs
      have hvs : v s = deriv u s := derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      rw [hvs]
      exact hasDerivAt_caputoFabrizioDeriv hu hs
    have hint_rhs : IntervalIntegrable
        (fun s ↦ (M α / (1 - α)) • v s - (α / (1 - α)) • g s) volume a t := by
      have hc : ContinuousOn (fun s ↦ (M α / (1 - α)) • v s - (α / (1 - α)) • g s) (Icc a t) :=
        (continuousOn_const.smul hv_cont).sub (continuousOn_const.smul hg_cont)
      exact hc.intervalIntegrable_of_Icc hlt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hg_cont hderiv_v
      hint_rhs
    have hg_a : g a = 0 := caputoFabrizioDeriv_same M α a u
    have hsplit : (∫ s in a..t, (M α / (1 - α)) • v s - (α / (1 - α)) • g s) =
        (M α / (1 - α)) • (u t - u a) - (α / (1 - α)) • ∫ s in Ioo a t, g s := by
      have hv_int : IntervalIntegrable (fun s ↦ (M α / (1 - α)) • v s) volume a t :=
        (continuousOn_const.smul hv_cont).intervalIntegrable_of_Icc hlt.le
      have hg_int : IntervalIntegrable (fun s ↦ (α / (1 - α)) • g s) volume a t :=
        (continuousOn_const.smul hg_cont).intervalIntegrable_of_Icc hlt.le
      rw [intervalIntegral.integral_sub hv_int hg_int, intervalIntegral.integral_smul,
        intervalIntegral.integral_smul,
        intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hu hlt.le,
        intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    rw [hg_a, sub_zero, hsplit] at hftc
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
    have hscaled : ((1 - α) / M α) • g t =
        (u t - u a) - (α / M α) • ∫ s in Ioo a t, g s := by
      rw [← hftc, smul_sub, smul_smul, smul_smul]
      rw [show ((1 - α) / M α) * (M α / (1 - α)) = 1 by field_simp [hM, h1α],
        show ((1 - α) / M α) * (α / (1 - α)) = α / M α by field_simp [hM, h1α], one_smul]
    rw [caputoFabrizioIntegral_def]
    exact eq_sub_iff_add_eq.mp hscaled

/-- **Caputo–Fabrizio Fundamental Theorem of Calculus (left-inverse)**: for $\alpha < 1$ with
$M(\alpha) \ne 0$, $a < b$, $g \in C^1([a, b]; E)$ with $g(a) = 0$, and $u_0 \in E$, the function
$v(t) := u_0 + ({}^{\mathrm{CF}} I_a^\alpha g)(t)$ is $C^1$ on $[a, b]$, satisfies $v(a) = u_0$, and
satisfies ${}^{\mathrm{CF}} D_a^\alpha v(t) = g(t)$ for all $t \in [a, b]$. -/
theorem caputoFabrizioDeriv_caputoFabrizioIntegral {M : ℝ → ℝ} {α a b : ℝ} {g : ℝ → E}
    (hα : α < 1) (hM : M α ≠ 0) (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hga : g a = 0) (u₀ : E) :
    let v : ℝ → E := fun t ↦ u₀ + caputoFabrizioIntegral M α a g t
    ContDiffOn ℝ 1 v (Icc a b) ∧ v a = u₀ ∧
      ∀ t ∈ Icc a b, caputoFabrizioDeriv M α a v t = g t := by
  intro v
  let G : ℝ → E := fun t ↦ ∫ s in Ioo a t, g s
  obtain ⟨gext, hgext, hgext_eq⟩ := exists_continuous_eqOn_Icc hab.le hg.continuousOn
  have hG_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt G (g t) (Icc a b) t := by
    intro t ht
    have hd : HasDerivAt (fun y ↦ ∫ s in a..y, gext s) (g t) t := by
      rw [← hgext_eq ht]
      exact (hgext.integral_hasStrictDerivAt a t).hasDerivAt
    refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · rcases eq_or_lt_of_le hy.1 with rfl | hay
      · simp [G]
      · rw [intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          (hgext_eq ⟨hs.1.le, hs.2.le.trans hy.2⟩).symm
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · simp [G]
      · rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          (hgext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm
  have hG_c1 : ContDiffOn ℝ 1 G (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht ↦ (hG_deriv t ht).differentiableWithinAt, ?_⟩
    refine hg.continuousOn.congr fun t ht ↦ ?_
    exact (hG_deriv t ht).derivWithin ((uniqueDiffOn_Icc hab) t ht)
  have hv_c1 : ContDiffOn ℝ 1 v (Icc a b) := by
    change ContDiffOn ℝ 1 (fun t ↦ u₀ + (((1 - α) / M α) • g t + (α / M α) • G t)) (Icc a b)
    exact contDiffOn_const.add ((hg.const_smul _).add (hG_c1.const_smul _))
  have hv_a : v a = u₀ := by
    simp [v, caputoFabrizioIntegral_def, hga]
  refine ⟨hv_c1, hv_a, ?_⟩
  have hg_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
    ((hg t (Ioo_subset_Icc_self ht)).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  refine (caputoFabrizioDeriv_eq_iff_ode_Icc hab.le hv_c1 hg.continuousOn hg_diff).mpr
    ⟨hga, fun t ht ↦ ?_⟩
  have hG_t : HasDerivAt G (g t) t :=
    hasDerivAt_setIntegral_Ioo_of_continuousOn hg.continuousOn ht
  have hv_t : HasDerivAt v
      (((1 - α) / M α) • deriv g t + (α / M α) • g t) t := by
    change HasDerivAt (fun y ↦ u₀ + (((1 - α) / M α) • g y + (α / M α) • G y)) _ t
    exact (hasDerivAt_const t u₀).add
      (((hg_diff t ht).hasDerivAt.const_smul _).add (hG_t.const_smul _)) |>.congr_deriv
      (by simp)
  rw [hv_t.deriv, smul_add, smul_smul, smul_smul]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  rw [show (M α / (1 - α)) * ((1 - α) / M α) = 1 by field_simp [hM, h1α],
    show (M α / (1 - α)) * (α / M α) = α / (1 - α) by field_simp [hM, h1α],
    one_smul, add_sub_cancel_right]

end Inversion

/-! ### 5. Explicit Evaluations and Non-Vacuity / Sharpness Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Exact evaluation on the shifted linear profile $t \mapsto t - a$: for $0 < \alpha < 1$ and
$a \le t$,
$({}^{\mathrm{CF}} D_a^\alpha (s \mapsto s - a))(t) =
\frac{M(\alpha)}{\alpha}\Bigl(1 - \exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr)\Bigr)$. -/
theorem caputoFabrizioDeriv_id_sub (M : ℝ → ℝ) {α a t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hat : a ≤ t) :
    caputoFabrizioDeriv M α a (fun s ↦ s - a) t =
      (M α / α) * (1 - Real.exp (-(α / (1 - α)) * (t - a))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let c := α / (1 - α)
  have hc : 0 < c := div_pos hα₀ h1α
  have hderiv : ∀ s : ℝ, deriv (fun r : ℝ ↦ r - a) s = 1 := fun s ↦ by
    simp [((hasDerivAt_id' s).sub_const a).deriv]
  rw [caputoFabrizioDeriv_def, smul_eq_mul]
  have heq : (∫ s in Ioo a t, Real.exp (-c * (t - s)) • deriv (fun r : ℝ ↦ r - a) s) =
      ∫ s in Ioo a t, Real.exp (-c * (t - s)) :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [hderiv s, smul_eq_mul, mul_one]
  rw [heq, integral_Ioo_exp_neg_mul hc hat]
  dsimp [c]
  field_simp [hα₀.ne', h1α.ne']

/-- Any function $g$ with $g(a) \ne 0$ fails ${}^{\mathrm{CF}} D_a^\alpha u(a) = g(a)$ for every
$u : \mathbb{R} \to E$. -/
theorem not_caputoFabrizioDeriv_eq_of_apply_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : ℝ → ℝ} {α a : ℝ} {g : ℝ → E} (hga : g a ≠ 0) (u : ℝ → E) :
    caputoFabrizioDeriv M α a u a ≠ g a := by
  rw [caputoFabrizioDeriv_same]
  exact hga.symm

/-- Sharpness witness for the compatibility condition $g(a) = 0$: the constant function
$g \equiv 1$ on $\mathbb{R}$ cannot equal ${}^{\mathrm{CF}} D_a^\alpha u$ at $t = a$ for any
$u : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_not_caputoFabrizioDeriv_eq_nonzero_const (M : ℝ → ℝ) (α a : ℝ) :
    ∃ g : ℝ → ℝ, (∀ t, g t = 1) ∧ ∀ u : ℝ → ℝ, caputoFabrizioDeriv M α a u a ≠ g a :=
  ⟨fun _ ↦ 1, fun _ ↦ rfl,
    fun u ↦ not_caputoFabrizioDeriv_eq_of_apply_ne_zero (g := fun _ ↦ (1 : ℝ)) one_ne_zero u⟩

/-- Sharpness witness for the ODE compatibility condition: for $0 < \alpha < 1$, $M(\alpha) \ne 0$,
and $a < b$, taking $u(t) := \frac{\alpha}{M(\alpha)}(t - a)$ and $g \equiv 1$ gives a smooth
pair $(u, g)$ solving the Caputo–Fabrizio ODE on $(a, b)$ with nonzero exponential defect
${}^{\mathrm{CF}} D_a^\alpha u(t) - g(t) = -\exp\bigl(-\frac{\alpha}{1 - \alpha}(t - a)\bigr) \ne 0$
on $[a, b]$. -/
theorem exists_ode_solution_not_caputoFabrizioDeriv_eq {M : ℝ → ℝ} {α a b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : M α ≠ 0) :
    ∃ u g : ℝ → ℝ,
      ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ g ∧ (∀ t, g t = 1) ∧
        (∀ t ∈ Ioo a b, deriv g t = (M α / (1 - α)) * deriv u t - (α / (1 - α)) * g t) ∧
        (∀ t ∈ Icc a b,
          caputoFabrizioDeriv M α a u t - g t = -Real.exp (-(α / (1 - α)) * (t - a))) ∧
        (∀ t ∈ Icc a b, caputoFabrizioDeriv M α a u t ≠ g t) := by
  let u : ℝ → ℝ := fun t ↦ (α / M α) * (t - a)
  let g : ℝ → ℝ := fun _ ↦ 1
  have hu_sm : ContDiff ℝ ⊤ u := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hg_sm : ContDiff ℝ ⊤ g := contDiff_const
  have h1α : (1 : ℝ) - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have hdefect : ∀ t ∈ Icc a b,
      caputoFabrizioDeriv M α a u t - g t = -Real.exp (-(α / (1 - α)) * (t - a)) := by
    intro t ht
    change caputoFabrizioDeriv M α a ((α / M α) • fun s : ℝ ↦ s - a) t - g t = _
    rw [caputoFabrizioDeriv_const_smul, smul_eq_mul, caputoFabrizioDeriv_id_sub M hα₀ hα₁ ht.1]
    dsimp [g]
    field_simp [hα₀.ne', hM]
    ring
  refine ⟨u, g, hu_sm, hg_sm, fun _ ↦ rfl, ?_, hdefect, ?_⟩
  · intro t _
    have hdu : deriv u t = α / M α := by
      simp [u, (((hasDerivAt_id' t).sub_const a).const_mul (α / M α)).deriv]
    have hdg : deriv g t = 0 := deriv_const t 1
    rw [hdu, hdg]
    dsimp [g]
    field_simp [hM, h1α]
    ring
  · intro t ht h
    have hd := hdefect t ht
    rw [h, sub_self] at hd
    exact (Real.exp_pos _).ne' (neg_eq_zero.mp hd.symm)

end Witnesses

end MeasureTheory
