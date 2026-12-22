module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marchaud–Caputo Fractional Derivatives, Hölder Regularity, and Order Sensitivity

Develops the regularized Marchaud–Caputo fractional derivative on real normed vector spaces `E`,
quantitative Hölder integrability and supremum bounds, interior continuity, and uniform
fractional-order perturbation estimates:

1. **Marchaud–Caputo operator**: `MeasureTheory.marchaudCaputoRaw` and
   `MeasureTheory.marchaudCaputoDeriv`, defined for order $\mu \in (0, 1)$ anchored at $a \in
   \mathbb{R}$ by
   $$\bigl(D_{a^+, \mathrm{MC}}^\mu f\bigr)(t) =
     \frac{f(t) - f(a)}{\Gamma(1 - \mu)(t - a)^\mu} +
     \frac{\mu}{\Gamma(1 - \mu)} \int_{(a, t)} \frac{f(t) - f(s)}{(t - s)^{1 + \mu}}\,\mathrm{d}s,$$
   with full algebraic and locality APIs.
2. **Hölder integrability, continuity, and order-sensitivity**: for $0 < \mu < \gamma \le 1$ and
   `HolderOnWith C γ f (Set.Icc a b)`, `marchaudCaputoDeriv μ a f` is integrable, bounded by
   $O(C (t - a)^{\gamma - \mu})$, continuous on $(a, b)$, and satisfies the uniform
   order-sensitivity bound
   $\lVert D_{a^+, \mathrm{MC}}^{\hat\mu} f(t) - D_{a^+, \mathrm{MC}}^\mu f(t) \rVert \le
   K C T^{\gamma - \mu} (1 + \log T) \lvert \hat\mu - \mu \rvert$ when $1 \le t - a \le T$ and
   $\lvert \hat\mu - \mu \rvert \log T \le 1$.

## Main declarations

* `MeasureTheory.marchaudCaputoRaw`, `MeasureTheory.marchaudCaputoDeriv`: raw and normalized
  Marchaud–Caputo fractional derivatives.
* `MeasureTheory.integrableOn_marchaud_of_holderOnWith`,
  `MeasureTheory.norm_marchaudCaputoRaw_le_of_holderOnWith`,
  `MeasureTheory.norm_marchaudCaputoDeriv_le_of_holderOnWith`,
  `MeasureTheory.continuousOn_marchaudCaputoDeriv_of_holderOnWith`,
  `MeasureTheory.norm_marchaudCaputoDeriv_sub_le_of_holderOnWith`: Hölder regularity and order
  perturbation estimates.

## References

* Pauliina Ilmonen, Milla Laurikkala, Enrica Pirozzi, Luigia Caputo, Lauri Viitasaari,
  *Parameter estimation in generalized fractional neuronal models*, arXiv:2606.09328 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Real Topology

namespace MeasureTheory

/-! ### 1. Marchaud–Caputo Operator and Basic Algebraic API -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unnormalized Marchaud–Caputo fractional difference operator anchored at `a`:
`(t - a) ^ (-μ) • (f t - f a) + μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)`
when `a < t`, and `0` when `t ≤ a`. -/
noncomputable def marchaudCaputoRaw (μ a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if t ≤ a then 0
  else (t - a) ^ (-μ) • (f t - f a) + μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)

/-- Definitional unfolding of `MeasureTheory.marchaudCaputoRaw`. -/
lemma marchaudCaputoRaw_def (μ a : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoRaw μ a f t = if t ≤ a then 0
      else (t - a) ^ (-μ) • (f t - f a) + μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s) :=
  rfl

/-- Marchaud–Caputo fractional derivative of order `μ` anchored at `a`:
`(Real.Gamma (1 - μ))⁻¹ • marchaudCaputoRaw μ a f t`. -/
noncomputable def marchaudCaputoDeriv (μ a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (Real.Gamma (1 - μ))⁻¹ • marchaudCaputoRaw μ a f t

/-- Definitional unfolding of `MeasureTheory.marchaudCaputoDeriv`. -/
lemma marchaudCaputoDeriv_def (μ a : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoDeriv μ a f t = (Real.Gamma (1 - μ))⁻¹ • marchaudCaputoRaw μ a f t := rfl

/-- Vanishing of `marchaudCaputoRaw` to the left of the anchor `a`. -/
@[grind =] theorem marchaudCaputoRaw_of_le {μ a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    marchaudCaputoRaw μ a f t = 0 := by simp [marchaudCaputoRaw_def, ht]

@[simp, grind =] theorem marchaudCaputoRaw_same (μ a : ℝ) (f : ℝ → E) :
    marchaudCaputoRaw μ a f a = 0 := marchaudCaputoRaw_of_le le_rfl f

/-- Vanishing of `marchaudCaputoDeriv` to the left of the anchor `a`. -/
@[grind =] theorem marchaudCaputoDeriv_of_le {μ a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    marchaudCaputoDeriv μ a f t = 0 := by
  rw [marchaudCaputoDeriv_def, marchaudCaputoRaw_of_le ht, smul_zero]

@[simp, grind =] theorem marchaudCaputoDeriv_same (μ a : ℝ) (f : ℝ → E) :
    marchaudCaputoDeriv μ a f a = 0 := marchaudCaputoDeriv_of_le le_rfl f

@[simp, grind =] theorem marchaudCaputoRaw_zero (μ a t : ℝ) :
    marchaudCaputoRaw μ a (0 : ℝ → E) t = 0 := by
  rw [marchaudCaputoRaw_def]; split_ifs <;> simp

@[simp, grind =] theorem marchaudCaputoDeriv_zero (μ a t : ℝ) :
    marchaudCaputoDeriv μ a (0 : ℝ → E) t = 0 := by
  simp [marchaudCaputoDeriv_def]

@[simp] theorem marchaudCaputoRaw_const (μ a : ℝ) (c : E) (t : ℝ) :
    marchaudCaputoRaw μ a (fun _ ↦ c) t = 0 := by
  rw [marchaudCaputoRaw_def]; split_ifs <;> simp

@[simp] theorem marchaudCaputoDeriv_const (μ a : ℝ) (c : E) (t : ℝ) :
    marchaudCaputoDeriv μ a (fun _ ↦ c) t = 0 := by
  simp [marchaudCaputoDeriv_def]

@[simp, grind =] theorem marchaudCaputoRaw_neg (μ a : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoRaw μ a (-f) t = -marchaudCaputoRaw μ a f t := by
  rw [marchaudCaputoRaw_def, marchaudCaputoRaw_def]
  split_ifs
  · simp
  · have hint : (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • ((-f) t - (-f) s)) =
        -∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [Pi.neg_apply, ← smul_neg]; congr 1; abel
    rw [hint]
    simp only [Pi.neg_apply]
    rw [show -f t - -f a = -(f t - f a) by abel, smul_neg, smul_neg, neg_add]

@[simp, grind =] theorem marchaudCaputoDeriv_neg (μ a : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoDeriv μ a (-f) t = -marchaudCaputoDeriv μ a f t := by
  simp [marchaudCaputoDeriv_def]

@[simp, grind =] theorem marchaudCaputoRaw_const_smul (μ a c : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoRaw μ a (c • f) t = c • marchaudCaputoRaw μ a f t := by
  rw [marchaudCaputoRaw_def, marchaudCaputoRaw_def]
  split_ifs
  · simp
  · have hint : (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • ((c • f) t - (c • f) s)) =
        c • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s) := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c]
    rw [hint]
    simp only [Pi.smul_apply]
    rw [← smul_sub, smul_comm _ c, smul_comm μ c, smul_add]

@[simp, grind =] theorem marchaudCaputoDeriv_const_smul (μ a c : ℝ) (f : ℝ → E) (t : ℝ) :
    marchaudCaputoDeriv μ a (c • f) t = c • marchaudCaputoDeriv μ a f t := by
  rw [marchaudCaputoDeriv_def, marchaudCaputoDeriv_def, marchaudCaputoRaw_const_smul,
    smul_comm]

/-- Locality of `marchaudCaputoRaw` on `[a, t]`. -/
theorem marchaudCaputoRaw_congr {μ a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Icc a t)) :
    marchaudCaputoRaw μ a f t = marchaudCaputoRaw μ a g t := by
  rw [marchaudCaputoRaw_def, marchaudCaputoRaw_def]
  split_ifs with ht
  · rfl
  · have hat : a ≤ t := (not_le.mp ht).le
    have hint : (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)) =
        ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (g t - g s) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [h ⟨hat, le_rfl⟩, h (Ioo_subset_Icc_self hs)]
    rw [hint, h ⟨hat, le_rfl⟩, h ⟨le_rfl, hat⟩]

/-- Locality of `marchaudCaputoDeriv` on `[a, t]`. -/
theorem marchaudCaputoDeriv_congr {μ a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Icc a t)) :
    marchaudCaputoDeriv μ a f t = marchaudCaputoDeriv μ a g t := by
  rw [marchaudCaputoDeriv_def, marchaudCaputoDeriv_def, marchaudCaputoRaw_congr h]

/-- Additivity of `marchaudCaputoRaw` under kernel integrability. -/
theorem marchaudCaputoRaw_add {μ a t : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a t))
    (hg : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (g t - g s)) (Ioo a t)) :
    marchaudCaputoRaw μ a (f + g) t = marchaudCaputoRaw μ a f t + marchaudCaputoRaw μ a g t := by
  rw [marchaudCaputoRaw_def, marchaudCaputoRaw_def, marchaudCaputoRaw_def]
  split_ifs
  · simp
  · have hsum : (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • ((f + g) t - (f + g) s)) =
        (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)) +
          ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (g t - g s) := by
      rw [← integral_add hf hg]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [Pi.add_apply]; rw [← smul_add]; congr 1; abel
    rw [hsum]
    simp only [Pi.add_apply]
    have hv : ∀ (a₁ a₂ b₁ b₂ i₁ i₂ : E),
        (t - a) ^ (-μ) • (a₁ + b₁ - (a₂ + b₂)) + μ • (i₁ + i₂) =
          ((t - a) ^ (-μ) • (a₁ - a₂) + μ • i₁) +
            ((t - a) ^ (-μ) • (b₁ - b₂) + μ • i₂) := fun a₁ a₂ b₁ b₂ i₁ i₂ ↦ by
      rw [show a₁ + b₁ - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by abel, smul_add, smul_add]; abel
    exact hv (f t) (f a) (g t) (g a) _ _

/-- Additivity of `marchaudCaputoDeriv` under kernel integrability. -/
theorem marchaudCaputoDeriv_add {μ a t : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a t))
    (hg : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (g t - g s)) (Ioo a t)) :
    marchaudCaputoDeriv μ a (f + g) t =
      marchaudCaputoDeriv μ a f t + marchaudCaputoDeriv μ a g t := by
  rw [marchaudCaputoDeriv_def, marchaudCaputoDeriv_def, marchaudCaputoDeriv_def,
    marchaudCaputoRaw_add hf hg, smul_add]

/-- Subtractivity of `marchaudCaputoDeriv` under kernel integrability. -/
theorem marchaudCaputoDeriv_sub {μ a t : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a t))
    (hg : IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (g t - g s)) (Ioo a t)) :
    marchaudCaputoDeriv μ a (f - g) t =
      marchaudCaputoDeriv μ a f t - marchaudCaputoDeriv μ a g t := by
  rw [sub_eq_add_neg, marchaudCaputoDeriv_add hf (by
      refine hg.neg.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.neg_apply, ← smul_neg]; congr 1; abel),
    marchaudCaputoDeriv_neg, ← sub_eq_add_neg]

end BasicDefs

/-! ### 2. Hölder Integrability, Quantitative Bounds, Continuity, and Order Sensitivity -/

section HolderBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_sub_rpow_Ioo_of_neg_one_lt {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo a t) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ p) volume a t := by
    simpa [sub_self] using (h0.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp h1

private lemma integral_sub_rpow_Ioo_of_neg_one_lt {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    (∫ s in Ioo a t, (t - s) ^ p) = (t - a) ^ (p + 1) / (p + 1) := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) t, sub_self,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

/-- For $0 < \gamma$ and $\mu < \gamma$ with $f$ $\gamma$-Hölder on $[a, t]$, the Marchaud
difference quotient $s \mapsto (t - s)^{-1 - \mu} (f(t) - f(s))$ is Bochner integrable on
$(a, t)$. -/
theorem integrableOn_marchaud_of_holderOnWith {μ a t : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hγ0 : 0 < (γ : ℝ)) (hμγ : μ < (γ : ℝ)) (hat : a ≤ t)
    (hf : HolderOnWith C γ f (Icc a t)) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a t) := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp
  · have hdom : IntegrableOn (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
      (integrableOn_sub_rpow_Ioo_of_neg_one_lt (by linarith : -1 < (γ : ℝ) - 1 - μ) hat).const_mul _
    have hcont : ContinuousOn f (Icc a t) :=
      hf.uniformContinuousOn (by exact_mod_cast hγ0) |>.continuousOn
    have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - μ) • (f t - f s))
        (volume.restrict (Ioo a t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).smul
        (continuousOn_const.sub (hcont.mono Ioo_subset_Icc_self))
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hdist := hf.dist_le ⟨hat, le_rfl⟩ (Ioo_subset_Icc_self hs)
    rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hdist
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
    calc (t - s) ^ (-1 - μ) * ‖f t - f s‖
        ≤ (t - s) ^ (-1 - μ) * ((C : ℝ) * (t - s) ^ (γ : ℝ)) := by gcongr
      _ = (C : ℝ) * ((t - s) ^ (-1 - μ) * (t - s) ^ (γ : ℝ)) := by ring
      _ = (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
          rw [← Real.rpow_add hts]; congr 2; ring

/-- Quantitative Hölder bound on `marchaudCaputoRaw`: for $0 \le \mu < \gamma$ and $a \le t$,
$\lVert \mathrm{marchaudCaputoRaw}\ \mu\ a\ f\ t \rVert \le
C (t - a)^{\gamma - \mu} (1 + \mu / (\gamma - \mu))$. -/
theorem norm_marchaudCaputoRaw_le_of_holderOnWith {μ a t : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hμ0 : 0 ≤ μ) (hμγ : μ < (γ : ℝ)) (hat : a ≤ t) (hf : HolderOnWith C γ f (Icc a t)) :
    ‖marchaudCaputoRaw μ a f t‖ ≤
      (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ)) := by
  have hγ0 : 0 < (γ : ℝ) := lt_of_le_of_lt hμ0 hμγ
  rcases hat.eq_or_lt with rfl | hlt
  · simp [sub_self, Real.zero_rpow (sub_pos.mpr hμγ).ne']
  · rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr hlt)]
    have hta : 0 < t - a := sub_pos.mpr hlt
    have h1 : ‖(t - a) ^ (-μ) • (f t - f a)‖ ≤ (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) := by
      have hd := hf.dist_le ⟨hat, le_rfl⟩ ⟨le_rfl, hat⟩
      rw [dist_eq_norm, Real.dist_eq, abs_of_pos hta] at hd
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hta.le _)]
      calc (t - a) ^ (-μ) * ‖f t - f a‖
          ≤ (t - a) ^ (-μ) * ((C : ℝ) * (t - a) ^ (γ : ℝ)) := by gcongr
        _ = (C : ℝ) * ((t - a) ^ (-μ) * (t - a) ^ (γ : ℝ)) := by ring
        _ = (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) := by rw [← Real.rpow_add hta]; congr 2; ring
    have hdom : IntegrableOn (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
      (integrableOn_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat).const_mul _
    have h2 : ‖μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
        (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (μ / ((γ : ℝ) - μ)) := by
      rw [norm_smul, Real.norm_of_nonneg hμ0]
      have hint_le : ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
          ∫ s in Ioo a t, (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hd := hf.dist_le ⟨hat, le_rfl⟩ (Ioo_subset_Icc_self hs)
        rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
        calc (t - s) ^ (-1 - μ) * ‖f t - f s‖
            ≤ (t - s) ^ (-1 - μ) * ((C : ℝ) * (t - s) ^ (γ : ℝ)) := by gcongr
          _ = (C : ℝ) * ((t - s) ^ (-1 - μ) * (t - s) ^ (γ : ℝ)) := by ring
          _ = (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by rw [← Real.rpow_add hts]; congr 2; ring
      rw [integral_const_mul, integral_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat,
        show (γ : ℝ) - 1 - μ + 1 = (γ : ℝ) - μ by ring] at hint_le
      calc μ * ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖
          ≤ μ * ((C : ℝ) * ((t - a) ^ ((γ : ℝ) - μ) / ((γ : ℝ) - μ))) :=
            mul_le_mul_of_nonneg_left hint_le hμ0
        _ = (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (μ / ((γ : ℝ) - μ)) := by ring
    calc ‖(t - a) ^ (-μ) • (f t - f a) + μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖
        ≤ ‖(t - a) ^ (-μ) • (f t - f a)‖ +
            ‖μ • ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ := norm_add_le _ _
      _ ≤ (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) +
            (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (μ / ((γ : ℝ) - μ)) := add_le_add h1 h2
      _ = (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ)) := by ring

/-- Quantitative Hölder bound on `marchaudCaputoDeriv`: for $0 \le \mu < \gamma$ and $a \le t$,
$\lVert \mathrm{marchaudCaputoDeriv}\ \mu\ a\ f\ t \rVert \le
\lvert \Gamma(1 - \mu) \rvert^{-1} C (t - a)^{\gamma - \mu} (1 + \mu / (\gamma - \mu))$. -/
theorem norm_marchaudCaputoDeriv_le_of_holderOnWith {μ a t : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hμ0 : 0 ≤ μ) (hμγ : μ < (γ : ℝ)) (hat : a ≤ t) (hf : HolderOnWith C γ f (Icc a t)) :
    ‖marchaudCaputoDeriv μ a f t‖ ≤
      |Real.Gamma (1 - μ)|⁻¹ * ((C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ))) := by
  rw [marchaudCaputoDeriv_def, norm_smul, Real.norm_eq_abs, abs_inv]
  exact mul_le_mul_of_nonneg_left (norm_marchaudCaputoRaw_le_of_holderOnWith hμ0 hμγ hat hf)
    (inv_nonneg.mpr (abs_nonneg _))

/-- Continuity of `marchaudCaputoDeriv μ a f` on `(a, b)` for $0 < \mu < \gamma$ and $f$
$\gamma$-Hölder on $[a, b]$. -/
theorem continuousOn_marchaudCaputoDeriv_of_holderOnWith {μ a b : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hμ0 : 0 < μ) (hμγ : μ < (γ : ℝ)) (hab : a < b) (hf : HolderOnWith C γ f (Icc a b)) :
    ContinuousOn (marchaudCaputoDeriv μ a f) (Ioo a b) := by
  have hγ0 : 0 < (γ : ℝ) := lt_trans hμ0 hμγ
  have hf_cont : ContinuousOn f (Icc a b) :=
    (hf.uniformContinuousOn (by exact_mod_cast hγ0)).continuousOn
  let Φ : ℝ → ℝ → E := fun t u ↦ (Ioo 0 (t - a)).indicator
    (fun u ↦ u ^ (-1 - μ) • (f t - f (t - u))) u
  have hbound : IntegrableOn (fun u : ℝ ↦ (C : ℝ) * u ^ ((γ : ℝ) - 1 - μ)) (Ioo 0 (b - a)) := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (γ : ℝ) - 1 - μ)
      (a := 0) (b := b - a)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hab).le).mp h0).const_mul _
  have hcont_I : ContinuousOn (fun t : ℝ ↦ ∫ u in Ioo 0 (b - a), Φ t u) (Ioo a b) := by
    intro t₀ ht₀
    have hc_at : ContinuousAt (fun t : ℝ ↦ ∫ u in Ioo 0 (b - a), Φ t u) t₀ := by
      refine continuousAt_of_dominated (μ := volume.restrict (Ioo 0 (b - a))) ?_ ?_ hbound ?_
      · filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht_ab
        have hmeas_base : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-1 - μ) • (f t - f (t - u)))
            (volume.restrict (Ioo 0 (t - a))) := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
          refine (ContinuousOn.rpow_const continuousOn_id
            fun u hu ↦ Or.inl (mem_Ioo.mp hu).1.ne').smul
            (continuousOn_const.sub (hf_cont.comp (continuousOn_const.sub continuousOn_id)
              fun u hu ↦ ?_))
          exact ⟨by linarith [hu.2], by linarith [hu.1, ht_ab.2]⟩
        rw [show Φ t = (Ioo 0 (t - a)).indicator (fun u : ℝ ↦ u ^ (-1 - μ) • (f t - f (t - u)))
          from rfl, aestronglyMeasurable_indicator_iff measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [ht_ab.2]))]
        exact hmeas_base
      · filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht_ab
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        dsimp only [Φ]
        by_cases hut : u ∈ Ioo 0 (t - a)
        · rw [indicator_of_mem hut, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
          have hd : dist (f t) (f (t - u)) ≤ (C : ℝ) * dist t (t - u) ^ (γ : ℝ) :=
            hf.dist_le (Ioo_subset_Icc_self ht_ab)
              ⟨by linarith [hut.2], by linarith [hut.1, ht_ab.2]⟩
          rw [dist_eq_norm, Real.dist_eq, show t - (t - u) = u by ring, abs_of_pos hu.1] at hd
          calc u ^ (-1 - μ) * ‖f t - f (t - u)‖
              ≤ u ^ (-1 - μ) * ((C : ℝ) * u ^ (γ : ℝ)) :=
                mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hu.1.le _)
            _ = (C : ℝ) * (u ^ (-1 - μ) * u ^ (γ : ℝ)) := by ring
            _ = (C : ℝ) * u ^ ((γ : ℝ) - 1 - μ) := by rw [← Real.rpow_add hu.1]; congr 2; ring
        · rw [indicator_of_notMem hut, norm_zero]
          exact mul_nonneg C.coe_nonneg (Real.rpow_nonneg hu.1.le _)
      · have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ - a := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with u hu hne
        rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
        · have hmem_t0 : t₀ - u ∈ Ioo a b := ⟨by linarith, by linarith [hu.1, ht₀.2]⟩
          have hf_t0 : ContinuousAt f t₀ := hf_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
          have hf_tu : ContinuousAt (fun t : ℝ ↦ f (t - u)) t₀ := by
            have hcont_at : ContinuousAt f (t₀ - u) :=
              hf_cont.continuousAt (Icc_mem_nhds hmem_t0.1 hmem_t0.2)
            have hsub_at : ContinuousAt (fun t : ℝ ↦ t - u) t₀ :=
              continuousAt_id.sub continuousAt_const
            exact ContinuousAt.comp hcont_at hsub_at
          have hcont_in : ContinuousAt (fun t : ℝ ↦ u ^ (-1 - μ) • (f t - f (t - u))) t₀ :=
            continuousAt_const.smul (hf_t0.sub hf_tu)
          refine hcont_in.congr ?_
          filter_upwards [Ioi_mem_nhds (by linarith : u + a < t₀)] with t ht
          dsimp only [Φ]
          rw [indicator_of_mem (show u ∈ Ioo 0 (t - a) from ⟨hu.1, by linarith [mem_Ioi.mp ht]⟩)]
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds (by linarith : t₀ < u + a)] with t ht
          dsimp only [Φ]
          rw [indicator_of_notMem (fun h : u ∈ Ioo 0 (t - a) ↦ by linarith [h.2, mem_Iio.mp ht])]
    exact hc_at.continuousWithinAt
  have heq_int : EqOn (fun t : ℝ ↦ ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s))
      (fun t : ℝ ↦ ∫ u in Ioo 0 (b - a), Φ t u) (Ioo a b) := fun t ht ↦ by
    have hsub : Ioo 0 (t - a) ⊆ Ioo 0 (b - a) := Ioo_subset_Ioo_right (by linarith [ht.2])
    dsimp only [Φ]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sub_pos.mpr ht.1).le,
      ← intervalIntegral.integral_of_le ht.1.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ u ^ (-1 - μ) • (f t - f (t - u))) t (a := a) (b := t)
    simp only [sub_self] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show t - (t - s) = s by ring]
  have hcont_raw : ContinuousOn (marchaudCaputoRaw μ a f) (Ioo a b) := by
    have hpow_cont : ContinuousOn (fun t : ℝ ↦ (t - a) ^ (-μ) • (f t - f a)) (Ioo a b) :=
      (ContinuousOn.rpow_const
        (continuousOn_id.sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ a) (Ioo a b)))
        fun t ht ↦ Or.inl (sub_pos.mpr (mem_Ioo.mp ht).1).ne').smul
        ((hf_cont.mono Ioo_subset_Icc_self).sub continuousOn_const)
    have hint_cont : ContinuousOn
        (fun t : ℝ ↦ ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)) (Ioo a b) :=
      hcont_I.congr heq_int
    refine (hpow_cont.add
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ μ) (Ioo a b)).smul hint_cont)).congr
      fun t ht ↦ ?_
    rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr ht.1)]; rfl
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (Real.Gamma (1 - μ))⁻¹) (Ioo a b)).smul
    hcont_raw

private lemma integrableOn_sub_rpow_Ico_unit {q t : ℝ} (hq : -1 < q) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ q) (Ico (t - 1) t) ∧
      (∫ s in Ico (t - 1) t, (t - s) ^ q) = 1 / (q + 1) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ q) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ q) volume (t - 1) t := by
    simpa [show t - (t - 1) = (1 : ℝ) by ring, sub_self] using (h0.comp_sub_left t).symm
  have hIoo : IntegrableOn (fun s : ℝ ↦ (t - s) ^ q) (Ioo (t - 1) t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h1
  have hae : (Ioo (t - 1) t : Set ℝ) =ᵐ[volume] Ico (t - 1) t := Ioo_ae_eq_Ico
  have hIco : IntegrableOn (fun s : ℝ ↦ (t - s) ^ q) (Ico (t - 1) t) :=
    (integrableOn_congr_set_ae hae.symm).mpr hIoo
  refine ⟨hIco, ?_⟩
  rw [setIntegral_congr_set hae.symm,
    integral_sub_rpow_Ioo_of_neg_one_lt hq (by linarith),
    show t - (t - 1) = (1 : ℝ) by ring, Real.one_rpow]

private lemma abs_rpow_neg_sub_le_of_ge_one {μ μHat u T : ℝ}
    (hu1 : 1 ≤ u) (huT : u ≤ T) (hlog : |μHat - μ| * Real.log T ≤ 1) :
    |u ^ (-μHat) - u ^ (-μ)| ≤ Real.exp 1 * u ^ (-μ) * Real.log T * |μHat - μ| := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hdu : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ u ^ (-y)) (u ^ (-x) * Real.log u * (-1)) x :=
    fun x ↦ by
      have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
      exact ((hasDerivAt_const x u).rpow hneg hu0).congr_deriv (by ring)
  have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun x : ℝ ↦ u ^ (-x)) (s := Icc (min μ μHat) (max μ μHat))
    (fun x _ ↦ (hdu x).differentiableAt)
    (fun x hx ↦ by
      rw [(hdu x).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_one, mul_one,
        abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_nonneg (Real.log_nonneg hu1)]
      have hux : u ^ (-x) ≤ u ^ (-μ) * Real.exp 1 := by
        have he1 : u ^ (μ - x) ≤ Real.exp 1 := by
          have hle1 : |μ - x| * Real.log u ≤ 1 := by
            have hmx : |μ - x| ≤ |μHat - μ| := by
              rcases le_total μ μHat with h | h
              · rw [min_eq_left h, max_eq_right h] at hx
                rw [abs_of_nonpos (by linarith [hx.1]), abs_of_nonneg (by linarith)]
                linarith [hx.2]
              · rw [min_eq_right h, max_eq_left h] at hx
                rw [abs_of_nonneg (by linarith [hx.2]), abs_of_nonpos (by linarith)]
                linarith [hx.1]
            calc |μ - x| * Real.log u ≤ |μHat - μ| * Real.log T :=
                  mul_le_mul hmx (Real.log_le_log hu0 huT) (Real.log_nonneg hu1) (abs_nonneg _)
              _ ≤ 1 := hlog
          rw [Real.rpow_def_of_pos hu0]
          exact Real.exp_le_exp.mpr (by
            calc Real.log u * (μ - x) ≤ Real.log u * |μ - x| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg hu1)
              _ = |μ - x| * Real.log u := mul_comm _ _
              _ ≤ 1 := hle1)
        calc u ^ (-x) = u ^ (-μ) * u ^ (μ - x) := by
              rw [← Real.rpow_add hu0]; congr 1; ring
          _ ≤ u ^ (-μ) * Real.exp 1 := mul_le_mul_of_nonneg_left he1 (Real.rpow_nonneg hu0.le _)
      calc u ^ (-x) * Real.log u ≤ (u ^ (-μ) * Real.exp 1) * Real.log T :=
            mul_le_mul hux (Real.log_le_log hu0 huT) (Real.log_nonneg hu1) (by positivity)
        _ = Real.exp 1 * u ^ (-μ) * Real.log T := by ring)
    (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_mvt
  simpa [abs_sub_comm μ μHat, abs_sub_comm (u ^ (-μ))] using h_mvt

private lemma norm_marchaudCaputoRaw_sub_le_aux
    {μ₀ μ₁ μ μHat a t T : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hμ₀ : 0 < μ₀) (hμ₀₁ : μ₀ ≤ μ₁) (hμ₁γ : μ₁ < (γ : ℝ))
    (hμ : μ ∈ Icc μ₀ μ₁) (hμHat : μHat ∈ Icc μ₀ μ₁)
    (hta1 : 1 ≤ t - a) (htaT : t - a ≤ T) (hlog : |μHat - μ| * Real.log T ≤ 1)
    (hf : HolderOnWith C γ f (Icc a t)) :
    ‖marchaudCaputoRaw μHat a f t - marchaudCaputoRaw μ a f t‖ ≤
      (Real.exp 1 + 1 / ((γ : ℝ) - μ₁) +
          μ₁ * (4 / ((γ : ℝ) - μ₁) ^ 2 + Real.exp 1 / ((γ : ℝ) - μ₁))) *
        (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
  set δ : ℝ := (γ : ℝ) - μ₁
  have hδ : 0 < δ := sub_pos.mpr hμ₁γ
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le hμ₀ hμ₀₁
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀ hμ.1
  have hμHat_pos : 0 < μHat := lt_of_lt_of_le hμ₀ hμHat.1
  have hμ_γ : μ < (γ : ℝ) := lt_of_le_of_lt hμ.2 hμ₁γ
  have hμHat_γ : μHat < (γ : ℝ) := lt_of_le_of_lt hμHat.2 hμ₁γ
  have hta_pos : 0 < t - a := lt_of_lt_of_le zero_lt_one hta1
  have hat_le : a ≤ t := (sub_pos.mp hta_pos).le
  have hT_ge1 : 1 ≤ T := le_trans hta1 htaT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  rw [marchaudCaputoRaw_def, marchaudCaputoRaw_def,
    ite_eq_right (not_le.mpr (sub_pos.mp hta_pos)),
    ite_eq_right (not_le.mpr (sub_pos.mp hta_pos))]
  have hterm1 : ‖(t - a) ^ (-μHat) • (f t - f a) - (t - a) ^ (-μ) • (f t - f a)‖ ≤
      Real.exp 1 * (C : ℝ) * T ^ ((γ : ℝ) - μ) * Real.log T * |μHat - μ| := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hd := hf.dist_le ⟨hat_le, le_rfl⟩ ⟨le_rfl, hat_le⟩
    rw [dist_eq_norm, Real.dist_eq, abs_of_pos hta_pos] at hd
    have hpow_T : (t - a) ^ ((γ : ℝ) - μ) ≤ T ^ ((γ : ℝ) - μ) :=
      Real.rpow_le_rpow hta_pos.le htaT (sub_nonneg.mpr hμ_γ.le)
    have hpd := abs_rpow_neg_sub_le_of_ge_one hta1 htaT hlog
    have hpow_add : (t - a) ^ (-μ) * (t - a) ^ (γ : ℝ) = (t - a) ^ ((γ : ℝ) - μ) := by
      rw [← Real.rpow_add hta_pos]; congr 1; ring
    calc |(t - a) ^ (-μHat) - (t - a) ^ (-μ)| * ‖f t - f a‖
        ≤ (Real.exp 1 * (t - a) ^ (-μ) * Real.log T * |μHat - μ|) *
            ((C : ℝ) * (t - a) ^ (γ : ℝ)) := mul_le_mul hpd hd (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (C : ℝ) * ((t - a) ^ (-μ) * (t - a) ^ (γ : ℝ)) *
            Real.log T * |μHat - μ| := by ring
      _ = Real.exp 1 * (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * Real.log T * |μHat - μ| := by
            rw [hpow_add]
      _ ≤ Real.exp 1 * (C : ℝ) * T ^ ((γ : ℝ) - μ) * Real.log T * |μHat - μ| := by gcongr
  have hint_μ := integrableOn_marchaud_of_holderOnWith (hμ_pos.trans hμ_γ) hμ_γ hat_le hf
  have hint_μHat :=
    integrableOn_marchaud_of_holderOnWith (hμHat_pos.trans hμHat_γ) hμHat_γ hat_le hf
  have hI_μ_bd : ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
      (C : ℝ) / δ * T ^ ((γ : ℝ) - μ) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
      (integrableOn_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat_le).const_mul _
    have h1 : ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
        ∫ s in Ioo a t, (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hd := hf.dist_le ⟨hat_le, le_rfl⟩ (Ioo_subset_Icc_self hs)
      rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
      calc (t - s) ^ (-1 - μ) * ‖f t - f s‖
          ≤ (t - s) ^ (-1 - μ) * ((C : ℝ) * (t - s) ^ (γ : ℝ)) :=
            mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hts.le _)
        _ = (C : ℝ) * ((t - s) ^ (-1 - μ) * (t - s) ^ (γ : ℝ)) := by ring
        _ = (C : ℝ) * (t - s) ^ ((γ : ℝ) - 1 - μ) := by
            rw [← Real.rpow_add hts]; congr 2; ring
    rw [integral_const_mul, integral_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat_le,
      show (γ : ℝ) - 1 - μ + 1 = (γ : ℝ) - μ by ring] at h1
    have hpow_T : (t - a) ^ ((γ : ℝ) - μ) ≤ T ^ ((γ : ℝ) - μ) :=
      Real.rpow_le_rpow hta_pos.le htaT (sub_nonneg.mpr hμ_γ.le)
    have hden_ge : δ ≤ (γ : ℝ) - μ := by dsimp only [δ]; linarith [hμ.2]
    calc ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖
        ≤ (C : ℝ) * ((t - a) ^ ((γ : ℝ) - μ) / ((γ : ℝ) - μ)) := h1
      _ ≤ (C : ℝ) * (T ^ ((γ : ℝ) - μ) / δ) := by gcongr
      _ = (C : ℝ) / δ * T ^ ((γ : ℝ) - μ) := by ring
  have hsub_int : ‖(∫ s in Ioo a t, (t - s) ^ (-1 - μHat) • (f t - f s)) -
        (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s))‖ ≤
      (4 / δ ^ 2 + Real.exp 1 / δ) *
        (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    rw [← integral_sub hint_μHat hint_μ]
    let B' : ℝ → ℝ := fun s ↦
      |μHat - μ| * (C : ℝ) *
        ((2 / δ) * (Ico (t - 1) t).indicator (fun u ↦ (t - u) ^ (δ / 2 - 1)) s +
          Real.exp 1 * Real.log T * (t - s) ^ ((γ : ℝ) - 1 - μ))
    have hB_le : ∀ s ∈ Ioo a t,
        ‖(t - s) ^ (-1 - μHat) • (f t - f s) - (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤ B' s := by
      intro s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hd := hf.dist_le ⟨hat_le, le_rfl⟩ (Ioo_subset_Icc_self hs)
      rw [dist_eq_norm, Real.dist_eq, abs_of_pos hts] at hd
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hind_nn : 0 ≤ (Ico (t - 1) t).indicator (fun u ↦ (t - u) ^ (δ / 2 - 1)) s :=
        indicator_nonneg (s := Ico (t - 1) t)
          (fun u hu ↦ Real.rpow_nonneg (sub_nonneg.mpr (mem_Ico.mp hu).2.le) _) s
      have h1_nn : 0 ≤ (2 / δ) * (Ico (t - 1) t).indicator (fun u ↦ (t - u) ^ (δ / 2 - 1)) s :=
        mul_nonneg (by positivity) hind_nn
      have h2_nn : 0 ≤ Real.exp 1 * Real.log T * (t - s) ^ ((γ : ℝ) - 1 - μ) :=
        mul_nonneg (mul_nonneg (Real.exp_pos 1).le hlogT_nn) (Real.rpow_nonneg hts.le _)
      dsimp only [B']
      by_cases hle1 : t - s ≤ 1
      · have hmem : s ∈ Ico (t - 1) t := ⟨by linarith, hs.2⟩
        rw [indicator_of_mem hmem]
        have hd_ts : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (t - s) ^ (-1 - y))
            ((t - s) ^ (-1 - x) * Real.log (t - s) * (-1)) x := fun x ↦ by
          have hlin : HasDerivAt (fun y : ℝ ↦ -1 - y) (-1) x :=
            ((hasDerivAt_const x (-1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
          exact ((hasDerivAt_const x (t - s)).rpow hlin hts).congr_deriv (by ring)
        have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (f := fun x : ℝ ↦ (t - s) ^ (-1 - x)) (s := Icc μ₀ μ₁)
          (fun x _ ↦ (hd_ts x).differentiableAt)
          (fun x hx ↦ by
            rw [(hd_ts x).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_one, mul_one,
              abs_of_pos (Real.rpow_pos_of_pos hts _),
              abs_of_nonpos (Real.log_nonpos hts.le hle1)]
            have hpow_le : (t - s) ^ (-1 - x) ≤ (t - s) ^ (-1 - μ₁) :=
              Real.rpow_le_rpow_of_exponent_ge hts hle1 (by linarith [hx.2])
            exact mul_le_mul_of_nonneg_right hpow_le
              (neg_nonneg.mpr (Real.log_nonpos hts.le hle1)))
          (convex_Icc μ₀ μ₁) hμ hμHat
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h_mvt
        have h_mvt' : |(t - s) ^ (-1 - μHat) - (t - s) ^ (-1 - μ)| ≤
            (t - s) ^ (-1 - μ₁) * (-Real.log (t - s)) * |μHat - μ| := by
          simpa [abs_sub_comm μ μHat, abs_sub_comm ((t - s) ^ (-1 - μ))] using h_mvt
        have h_mvt_nn : 0 ≤ (t - s) ^ (-1 - μ₁) * (-Real.log (t - s)) * |μHat - μ| :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hts.le _)
            (neg_nonneg.mpr (Real.log_nonpos hts.le hle1))) (abs_nonneg _)
        have hlog_sub : -Real.log (t - s) ≤ (2 / δ) * (t - s) ^ (-(δ / 2)) := by
          have hpow : 0 < (t - s) ^ (-(δ / 2)) := Real.rpow_pos_of_pos hts _
          have hl := Real.log_le_sub_one_of_pos hpow
          rw [Real.log_rpow hts] at hl
          have hmul := mul_le_mul_of_nonneg_left
            (by linarith : -(δ / 2) * Real.log (t - s) ≤ (t - s) ^ (-(δ / 2)))
            (show 0 ≤ 2 / δ by positivity)
          have hcancel : 2 / δ * (-(δ / 2)) = -1 := by field_simp [hδ.ne']
          rw [← mul_assoc, hcancel, neg_one_mul] at hmul
          exact hmul
        have hstep : (t - s) ^ (δ - 1) * (-Real.log (t - s)) ≤
            (2 / δ) * (t - s) ^ (δ / 2 - 1) := by
          calc (t - s) ^ (δ - 1) * (-Real.log (t - s))
              ≤ (t - s) ^ (δ - 1) * ((2 / δ) * (t - s) ^ (-(δ / 2))) :=
                mul_le_mul_of_nonneg_left hlog_sub (Real.rpow_nonneg hts.le _)
            _ = (2 / δ) * ((t - s) ^ (δ - 1) * (t - s) ^ (-(δ / 2))) := by ring
            _ = (2 / δ) * (t - s) ^ (δ / 2 - 1) := by
                rw [← Real.rpow_add hts]; congr 2; ring
        have h1 : |(t - s) ^ (-1 - μHat) - (t - s) ^ (-1 - μ)| * ‖f t - f s‖ ≤
            |μHat - μ| * (C : ℝ) * ((2 / δ) * (t - s) ^ (δ / 2 - 1)) := by
          calc |(t - s) ^ (-1 - μHat) - (t - s) ^ (-1 - μ)| * ‖f t - f s‖
              ≤ ((t - s) ^ (-1 - μ₁) * (-Real.log (t - s)) * |μHat - μ|) *
                  ((C : ℝ) * (t - s) ^ (γ : ℝ)) :=
                mul_le_mul h_mvt' hd (norm_nonneg _) h_mvt_nn
            _ = |μHat - μ| * (C : ℝ) * (((t - s) ^ (-1 - μ₁) * (t - s) ^ (γ : ℝ)) *
                  (-Real.log (t - s))) := by ring
            _ = |μHat - μ| * (C : ℝ) * ((t - s) ^ (δ - 1) * (-Real.log (t - s))) := by
                rw [← Real.rpow_add hts]; congr 3; dsimp [δ]; ring
            _ ≤ |μHat - μ| * (C : ℝ) * ((2 / δ) * (t - s) ^ (δ / 2 - 1)) := by gcongr
        have hbase : 0 ≤ |μHat - μ| * (C : ℝ) := by positivity
        linarith [mul_nonneg hbase h2_nn]
      · push Not at hle1
        have hts_le_T : t - s ≤ T := by linarith [hs.1, htaT]
        have hpd := abs_rpow_neg_sub_le_of_ge_one hle1.le hts_le_T hlog
        have heq_p : (t - s) ^ (-1 - μHat) - (t - s) ^ (-1 - μ) =
            (t - s) ^ (-1 : ℝ) * ((t - s) ^ (-μHat) - (t - s) ^ (-μ)) := by
          rw [mul_sub, ← Real.rpow_add hts, ← Real.rpow_add hts]; ring_nf
        rw [heq_p, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _)]
        have h2 : (t - s) ^ (-1 : ℝ) * |(t - s) ^ (-μHat) - (t - s) ^ (-μ)| * ‖f t - f s‖ ≤
            |μHat - μ| * (C : ℝ) * (Real.exp 1 * Real.log T * (t - s) ^ ((γ : ℝ) - 1 - μ)) := by
          calc (t - s) ^ (-1 : ℝ) * |(t - s) ^ (-μHat) - (t - s) ^ (-μ)| * ‖f t - f s‖
              ≤ (t - s) ^ (-1 : ℝ) * (Real.exp 1 * (t - s) ^ (-μ) * Real.log T * |μHat - μ|) *
                  ((C : ℝ) * (t - s) ^ (γ : ℝ)) := by gcongr
            _ = |μHat - μ| * (C : ℝ) * (Real.exp 1 * Real.log T *
                  ((t - s) ^ (-1 : ℝ) * (t - s) ^ (-μ) * (t - s) ^ (γ : ℝ))) := by ring
            _ = |μHat - μ| * (C : ℝ) *
                  (Real.exp 1 * Real.log T * (t - s) ^ ((γ : ℝ) - 1 - μ)) := by
                rw [← Real.rpow_add hts, ← Real.rpow_add hts]; congr 3; ring
        have hbase : 0 ≤ |μHat - μ| * (C : ℝ) := by positivity
        linarith [mul_nonneg hbase h1_nn]
    obtain ⟨hIco_int, hIco_val⟩ := integrableOn_sub_rpow_Ico_unit (q := δ / 2 - 1) (t := t)
      (by linarith)
    have hint_ind : IntegrableOn
        ((Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1))) (Ioo a t) := by
      rw [integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet]
      exact hIco_int.mono_set inter_subset_left
    have hint_tail : IntegrableOn (fun s ↦ (t - s) ^ ((γ : ℝ) - 1 - μ)) (Ioo a t) :=
      integrableOn_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat_le
    have hint_B' : IntegrableOn B' (Ioo a t) :=
      ((hint_ind.const_mul (2 / δ)).add
        (hint_tail.const_mul (Real.exp 1 * Real.log T))).const_mul (|μHat - μ| * (C : ℝ))
    have hnorm_le : ‖∫ s in Ioo a t, ((t - s) ^ (-1 - μHat) • (f t - f s) -
          (t - s) ^ (-1 - μ) • (f t - f s))‖ ≤ ∫ s in Ioo a t, B' s :=
      norm_integral_le_of_norm_le hint_B' ((ae_restrict_mem measurableSet_Ioo).mono hB_le)
    have h_int_ind_le : ∫ s in Ioo a t,
          (Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1)) s ≤ 2 / δ := by
      rw [setIntegral_indicator measurableSet_Ico]
      have hnn : ∀ s ∈ Ico (t - 1) t, 0 ≤ (t - s) ^ (δ / 2 - 1) := fun s hs ↦
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      calc ∫ s in Ioo a t ∩ Ico (t - 1) t, (t - s) ^ (δ / 2 - 1)
          ≤ ∫ s in Ico (t - 1) t, (t - s) ^ (δ / 2 - 1) :=
            setIntegral_mono_set hIco_int (ae_restrict_of_forall_mem measurableSet_Ico hnn)
              inter_subset_right.eventuallySubset
        _ = 1 / (δ / 2 - 1 + 1) := hIco_val
        _ = 2 / δ := by field_simp [hδ.ne']; ring
    have h_int_tail_le : ∫ s in Ioo a t, (t - s) ^ ((γ : ℝ) - 1 - μ) ≤
        T ^ ((γ : ℝ) - μ) / δ := by
      rw [integral_sub_rpow_Ioo_of_neg_one_lt (by linarith) hat_le,
        show (γ : ℝ) - 1 - μ + 1 = (γ : ℝ) - μ by ring]
      have hpow_T : (t - a) ^ ((γ : ℝ) - μ) ≤ T ^ ((γ : ℝ) - μ) :=
        Real.rpow_le_rpow hta_pos.le htaT (sub_nonneg.mpr hμ_γ.le)
      have hden_ge : δ ≤ (γ : ℝ) - μ := by dsimp only [δ]; linarith [hμ.2]
      exact div_le_div₀ (by positivity) hpow_T hδ hden_ge
    have h_int_B' : ∫ s in Ioo a t, B' s =
        |μHat - μ| * (C : ℝ) *
          ((2 / δ) * (∫ s in Ioo a t,
              (Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1)) s) +
            Real.exp 1 * Real.log T * ∫ s in Ioo a t, (t - s) ^ ((γ : ℝ) - 1 - μ)) := by
      have h1 := hint_ind.const_mul (2 / δ)
      have h2 := hint_tail.const_mul (Real.exp 1 * Real.log T)
      change (∫ s in Ioo a t, (|μHat - μ| * (C : ℝ)) *
        ((2 / δ) * (Ico (t - 1) t).indicator (fun u ↦ (t - u) ^ (δ / 2 - 1)) s +
          Real.exp 1 * Real.log T * (t - s) ^ ((γ : ℝ) - 1 - μ))) = _
      rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have h1_le_T : 1 ≤ T ^ ((γ : ℝ) - μ) := Real.one_le_rpow hT_ge1 (sub_nonneg.mpr hμ_γ.le)
    refine hnorm_le.trans ?_
    rw [h_int_B']
    have h_ind_bd : (2 / δ) * (∫ s in Ioo a t,
        (Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1)) s) ≤
        (4 / δ ^ 2) * T ^ ((γ : ℝ) - μ) := by
      calc (2 / δ) * (∫ s in Ioo a t,
            (Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1)) s)
          ≤ (2 / δ) * (2 / δ) := mul_le_mul_of_nonneg_left h_int_ind_le (by positivity)
        _ = (4 / δ ^ 2) * 1 := by field_simp [hδ.ne']; ring
        _ ≤ (4 / δ ^ 2) * T ^ ((γ : ℝ) - μ) :=
            mul_le_mul_of_nonneg_left h1_le_T (by positivity)
    have h_tail_bd : Real.exp 1 * Real.log T * (∫ s in Ioo a t,
        (t - s) ^ ((γ : ℝ) - 1 - μ)) ≤
        (Real.exp 1 / δ) * Real.log T * T ^ ((γ : ℝ) - μ) := by
      calc Real.exp 1 * Real.log T * (∫ s in Ioo a t, (t - s) ^ ((γ : ℝ) - 1 - μ))
          ≤ Real.exp 1 * Real.log T * (T ^ ((γ : ℝ) - μ) / δ) :=
            mul_le_mul_of_nonneg_left h_int_tail_le (mul_nonneg (Real.exp_pos 1).le hlogT_nn)
        _ = (Real.exp 1 / δ) * Real.log T * T ^ ((γ : ℝ) - μ) := by ring
    have h_sum_bd :
        (4 / δ ^ 2) * T ^ ((γ : ℝ) - μ) + (Real.exp 1 / δ) * Real.log T * T ^ ((γ : ℝ) - μ) ≤
          (4 / δ ^ 2 + Real.exp 1 / δ) * (1 + Real.log T) * T ^ ((γ : ℝ) - μ) := by
      have hA : 0 ≤ 4 / δ ^ 2 * T ^ ((γ : ℝ) - μ) := by positivity
      have hB : 0 ≤ Real.exp 1 / δ * T ^ ((γ : ℝ) - μ) := by positivity
      nlinarith
    calc |μHat - μ| * (C : ℝ) *
          ((2 / δ) * (∫ s in Ioo a t,
              (Ico (t - 1) t).indicator (fun s ↦ (t - s) ^ (δ / 2 - 1)) s) +
            Real.exp 1 * Real.log T * ∫ s in Ioo a t, (t - s) ^ ((γ : ℝ) - 1 - μ))
        ≤ |μHat - μ| * (C : ℝ) *
            ((4 / δ ^ 2 + Real.exp 1 / δ) * (1 + Real.log T) * T ^ ((γ : ℝ) - μ)) :=
          mul_le_mul_of_nonneg_left ((add_le_add h_ind_bd h_tail_bd).trans h_sum_bd) (by positivity)
      _ = (4 / δ ^ 2 + Real.exp 1 / δ) *
            (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by ring
  have hnorm3 : ∀ (v₁ v₂ i₁ i₂ : E),
      ‖(v₁ + μHat • i₁) - (v₂ + μ • i₂)‖ ≤
        ‖v₁ - v₂‖ + (|μHat - μ| * ‖i₂‖ + μHat * ‖i₁ - i₂‖) := fun v₁ v₂ i₁ i₂ ↦ by
    have hv : (v₁ + μHat • i₁) - (v₂ + μ • i₂) =
        (v₁ - v₂) + ((μHat - μ) • i₂ + μHat • (i₁ - i₂)) := by
      rw [sub_smul, smul_sub]; abel
    rw [hv]
    have h1 := norm_add_le (v₁ - v₂) ((μHat - μ) • i₂ + μHat • (i₁ - i₂))
    have h2 := norm_add_le ((μHat - μ) • i₂) (μHat • (i₁ - i₂))
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hμHat_pos] at h2
    linarith
  have hstep := hnorm3 ((t - a) ^ (-μHat) • (f t - f a)) ((t - a) ^ (-μ) • (f t - f a))
    (∫ s in Ioo a t, (t - s) ^ (-1 - μHat) • (f t - f s))
    (∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s))
  have hmid : |μHat - μ| * ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
      (1 / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| := by
    calc |μHat - μ| * ‖∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖
        ≤ |μHat - μ| * ((C : ℝ) / δ * T ^ ((γ : ℝ) - μ)) :=
          mul_le_mul_of_nonneg_left hI_μ_bd (abs_nonneg _)
      _ = (1 / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| := by ring
  have htail : μHat * ‖(∫ s in Ioo a t, (t - s) ^ (-1 - μHat) • (f t - f s)) -
        ∫ s in Ioo a t, (t - s) ^ (-1 - μ) • (f t - f s)‖ ≤
      μ₁ * (4 / δ ^ 2 + Real.exp 1 / δ) *
        (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    have hm := mul_le_mul hμHat.2 hsub_int (norm_nonneg _) hμ₁_pos.le
    linarith
  have hC_nn : 0 ≤ (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| :=
    mul_nonneg (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hT_pos.le _)) (abs_nonneg _)
  have hterm1' : Real.exp 1 * (C : ℝ) * T ^ ((γ : ℝ) - μ) * Real.log T * |μHat - μ| ≤
      Real.exp 1 * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    have : 0 ≤ Real.exp 1 * ((C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ|) := by positivity
    nlinarith
  have hmid' : (1 / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| ≤
      (1 / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    have : 0 ≤ (1 / δ) * ((C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ|) := by positivity
    nlinarith
  dsimp only [δ] at hterm1' hmid' htail ⊢
  linarith [hstep, hterm1, hterm1', hmid, hmid', htail]

/-- Order-sensitivity of `marchaudCaputoDeriv` on Hölder functions: for
$0 < \mu_0 \le \mu, \hat\mu \le \mu_1 < \gamma \le 1$, $1 \le t - a \le T$,
$\lvert \hat\mu - \mu \rvert \log T \le 1$, and $f$ $\gamma$-Hölder on $[a, t]$ with constant
$C$,
$$\lVert D_{a^+, \mathrm{MC}}^{\hat\mu} f(t) - D_{a^+, \mathrm{MC}}^\mu f(t) \rVert \le
  K C T^{\gamma - \mu} (1 + \log T) \lvert \hat\mu - \mu \rvert,$$
with constant $K > 0$ depending only on $\mu_0, \mu_1, \gamma$. -/
theorem norm_marchaudCaputoDeriv_sub_le_of_holderOnWith
    {μ₀ μ₁ : ℝ} {γ : ℝ≥0} (hμ₀ : 0 < μ₀) (hμ₀₁ : μ₀ ≤ μ₁)
    (hμ₁γ : μ₁ < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1) :
    ∃ K > 0, ∀ {μ μHat a t T : ℝ} {C : ℝ≥0} {f : ℝ → E},
      μ ∈ Icc μ₀ μ₁ → μHat ∈ Icc μ₀ μ₁ → 1 ≤ t - a → t - a ≤ T →
      |μHat - μ| * Real.log T ≤ 1 → HolderOnWith C γ f (Icc a t) →
      ‖marchaudCaputoDeriv μHat a f t - marchaudCaputoDeriv μ a f t‖ ≤
        K * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le hμ₀ hμ₀₁
  have hμ₁_lt_one : μ₁ < 1 := lt_of_lt_of_le hμ₁γ hγ1
  have hcont_c1 : ContinuousOn (fun x : ℝ ↦ (Real.Gamma (1 - x))⁻¹) (Icc μ₀ μ₁) :=
    fun x hx ↦ by
      have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 hμ₁_lt_one)
      have hd : DifferentiableAt ℝ Real.Gamma (1 - x) :=
        Real.differentiableAt_Gamma fun m _ ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ((hd.continuousAt.comp (continuousAt_const.sub continuousAt_id)).inv₀
        (Real.Gamma_pos_of_pos hx1).ne').continuousWithinAt
  have hdG_Ioi : ContinuousOn (deriv Real.Gamma) (Ioi 0) := by
    have hopen_re : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff_c : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
      (Complex.differentiableAt_Gamma z fun m hm ↦ by
        have hzre : 0 < z.re := hz
        have hmre := congrArg Complex.re hm
        rw [Complex.neg_re, Complex.natCast_re] at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    have hcont_dc : ContinuousOn (deriv Complex.Gamma) {z : ℂ | 0 < z.re} :=
      (hdiff_c.analyticOnNhd hopen_re).deriv.continuousOn
    have hderiv_eq : ∀ x ∈ Ioi (0 : ℝ),
        deriv Real.Gamma x = (deriv Complex.Gamma (x : ℂ)).re := fun x hx ↦ by
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hc := (Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ by
        have hmre := congrArg Complex.re hm
        rw [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
      have hr : HasDerivAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re)
          (Complex.re (deriv Complex.Gamma (x : ℂ))) x := by
        rw [← hc.deriv]; exact hc.real_of_complex
      have hr' : HasDerivAt Real.Gamma (Complex.re (deriv Complex.Gamma (x : ℂ))) x :=
        hr.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Complex.Gamma_ofReal, Complex.ofReal_re])
      exact hr'.deriv
    have hcont_re : ContinuousOn (fun x : ℝ ↦ (deriv Complex.Gamma (x : ℂ)).re) (Ioi 0) :=
      Complex.continuous_re.comp_continuousOn
        (hcont_dc.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ hx)
    exact hcont_re.congr fun x hx ↦ hderiv_eq x hx
  have hderiv_invG : ∀ x < 1, HasDerivAt (fun y : ℝ ↦ (Real.Gamma (1 - y))⁻¹)
      (deriv Real.Gamma (1 - x) / Real.Gamma (1 - x) ^ 2) x := fun x hx ↦ by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx
    have hdG : HasDerivAt Real.Gamma (deriv Real.Gamma (1 - x)) (1 - x) :=
      (Real.differentiableAt_Gamma fun m _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((hdG.comp x hsub).inv (Real.Gamma_pos_of_pos hx1).ne').congr_deriv (by
      dsimp only [Function.comp_apply]; ring)
  have hd_c1 : ContinuousOn (fun x : ℝ ↦ deriv Real.Gamma (1 - x) / Real.Gamma (1 - x) ^ 2)
      (Icc μ₀ μ₁) := by
    have hmap : MapsTo (fun x : ℝ ↦ 1 - x) (Icc μ₀ μ₁) (Ioi 0) :=
      fun x hx ↦ sub_pos.mpr (lt_of_le_of_lt hx.2 hμ₁_lt_one)
    have hc_num : ContinuousOn (fun x : ℝ ↦ deriv Real.Gamma (1 - x)) (Icc μ₀ μ₁) :=
      hdG_Ioi.comp (continuousOn_const.sub continuousOn_id) hmap
    have hc_den : ContinuousOn (fun x : ℝ ↦ Real.Gamma (1 - x) ^ 2) (Icc μ₀ μ₁) :=
      (Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        (continuousOn_const.sub continuousOn_id) hmap).pow 2
    exact hc_num.div hc_den fun x hx ↦ pow_ne_zero 2 (Real.Gamma_pos_of_pos (hmap hx)).ne'
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_c1
  obtain ⟨L₁, hL₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_c1
  set M₁' : ℝ := max M₁ 0
  set L₁' : ℝ := max L₁ 0
  set δ : ℝ := (γ : ℝ) - μ₁
  have hδ : 0 < δ := sub_pos.mpr hμ₁γ
  have hM₁'_nn : 0 ≤ M₁' := le_max_right _ _
  have hL₁'_nn : 0 ≤ L₁' := le_max_right _ _
  have hR1 : ∀ μ ∈ Icc μ₀ μ₁,
      |Real.Gamma (1 - μ)|⁻¹ ≤ M₁' := fun μ hμ ↦ by
    have hb : ‖(Real.Gamma (1 - μ))⁻¹‖ ≤ M₁' := (hM₁ μ hμ).trans (le_max_left M₁ 0)
    rwa [Real.norm_eq_abs, abs_inv] at hb
  set K_raw : ℝ :=
    Real.exp 1 + 1 / δ + μ₁ * (4 / δ ^ 2 + Real.exp 1 / δ)
  have hK_raw_pos : 0 < K_raw := by dsimp only [K_raw]; positivity
  set K : ℝ := (L₁' * (1 + μ₁ / δ) + M₁' * K_raw) + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun {μ μHat a t T C f} hμ hμHat hta1 htaT hlog hf ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀ hμ.1
  have hμ_γ : μ < (γ : ℝ) := lt_of_le_of_lt hμ.2 hμ₁γ
  have hta_pos : 0 < t - a := lt_of_lt_of_le zero_lt_one hta1
  have hT_ge1 : 1 ≤ T := le_trans hta1 htaT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hG_diff : |(Real.Gamma (1 - μHat))⁻¹ - (Real.Gamma (1 - μ))⁻¹| ≤ L₁' * |μHat - μ| := by
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun x : ℝ ↦ (Real.Gamma (1 - x))⁻¹) (s := Icc μ₀ μ₁)
      (fun x hx ↦ (hderiv_invG x (lt_of_le_of_lt hx.2 hμ₁_lt_one)).differentiableAt)
      (fun x hx ↦ by
        rw [(hderiv_invG x (lt_of_le_of_lt hx.2 hμ₁_lt_one)).deriv]
        exact (hL₁ x hx).trans (le_max_left L₁ 0))
      (convex_Icc μ₀ μ₁) hμ hμHat
    simpa [Real.norm_eq_abs] using h_mvt
  have hraw_bd : ‖marchaudCaputoRaw μ a f t‖ ≤
      (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) := by
    have hb := norm_marchaudCaputoRaw_le_of_holderOnWith hμ_pos.le hμ_γ
      (sub_pos.mp hta_pos).le hf
    have hpow_T : (t - a) ^ ((γ : ℝ) - μ) ≤ T ^ ((γ : ℝ) - μ) :=
      Real.rpow_le_rpow hta_pos.le htaT (sub_nonneg.mpr hμ_γ.le)
    have hcoef : 1 + μ / ((γ : ℝ) - μ) ≤ 1 + μ₁ / δ := by
      have : μ / ((γ : ℝ) - μ) ≤ μ₁ / δ :=
        div_le_div₀ (by linarith) hμ.2 hδ (by dsimp [δ]; linarith [hμ.2])
      linarith
    calc ‖marchaudCaputoRaw μ a f t‖
        ≤ (C : ℝ) * (t - a) ^ ((γ : ℝ) - μ) * (1 + μ / ((γ : ℝ) - μ)) := hb
      _ ≤ (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + μ₁ / δ) := by gcongr
      _ = (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) := by ring
  have hraw_diff : ‖marchaudCaputoRaw μHat a f t - marchaudCaputoRaw μ a f t‖ ≤
      K_raw * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| :=
    norm_marchaudCaputoRaw_sub_le_aux hμ₀ hμ₀₁ hμ₁γ hμ hμHat hta1 htaT hlog hf
  have hnorm_all : ∀ (c₁ c₂ : ℝ) (r₁ r₂ : E),
      ‖c₁ • r₁ - c₂ • r₂‖ ≤ |c₁ - c₂| * ‖r₂‖ + |c₁| * ‖r₁ - r₂‖ := fun c₁ c₂ r₁ r₂ ↦ by
    have hv : c₁ • r₁ - c₂ • r₂ = (c₁ - c₂) • r₂ + c₁ • (r₁ - r₂) := by
      rw [sub_smul, smul_sub]; abel
    rw [hv]
    have h1 := norm_add_le ((c₁ - c₂) • r₂) (c₁ • (r₁ - r₂))
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at h1
    exact h1
  rw [marchaudCaputoDeriv_def, marchaudCaputoDeriv_def]
  have hstep := hnorm_all (Real.Gamma (1 - μHat))⁻¹ (Real.Gamma (1 - μ))⁻¹
    (marchaudCaputoRaw μHat a f t) (marchaudCaputoRaw μ a f t)
  have htermA :
      |(Real.Gamma (1 - μHat))⁻¹ - (Real.Gamma (1 - μ))⁻¹| * ‖marchaudCaputoRaw μ a f t‖ ≤
        L₁' * (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| := by
    calc |(Real.Gamma (1 - μHat))⁻¹ - (Real.Gamma (1 - μ))⁻¹| * ‖marchaudCaputoRaw μ a f t‖
        ≤ (L₁' * |μHat - μ|) * ((1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ)) :=
          mul_le_mul hG_diff hraw_bd (norm_nonneg _) (mul_nonneg hL₁'_nn (abs_nonneg _))
      _ = L₁' * (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| := by ring
  have htermB :
      |(Real.Gamma (1 - μHat))⁻¹| *
          ‖marchaudCaputoRaw μHat a f t - marchaudCaputoRaw μ a f t‖ ≤
        M₁' * K_raw * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    rw [abs_inv]
    calc |Real.Gamma (1 - μHat)|⁻¹ * ‖marchaudCaputoRaw μHat a f t - marchaudCaputoRaw μ a f t‖
        ≤ M₁' * (K_raw * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ|) :=
          mul_le_mul (hR1 μHat hμHat) hraw_diff (norm_nonneg _) hM₁'_nn
      _ = M₁' * K_raw * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by ring
  have hbase_nn : 0 ≤ (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| :=
    mul_nonneg (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hT_pos.le _)) (abs_nonneg _)
  have htermA' :
      L₁' * (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ| ≤
        L₁' * (1 + μ₁ / δ) * (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| := by
    have : 0 ≤ L₁' * (1 + μ₁ / δ) * ((C : ℝ) * T ^ ((γ : ℝ) - μ) * |μHat - μ|) :=
      mul_nonneg (mul_nonneg hL₁'_nn (by positivity)) hbase_nn
    nlinarith
  have hmul_nn : 0 ≤ (C : ℝ) * T ^ ((γ : ℝ) - μ) * (1 + Real.log T) * |μHat - μ| :=
    mul_nonneg (mul_nonneg (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hT_pos.le _))
      (by linarith)) (abs_nonneg _)
  have hK_le : L₁' * (1 + μ₁ / δ) + M₁' * K_raw ≤ K := by dsimp only [K]; linarith
  have htot := mul_le_mul_of_nonneg_right hK_le hmul_nn
  linarith [hstep, htermA, htermA', htermB, htot]

end HolderBounds

end MeasureTheory
