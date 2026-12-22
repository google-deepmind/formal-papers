module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Left-Sided Variable-Order Riemann–Liouville Fractional Calculus

Develops the left-sided Riemann–Liouville variable-order fractional integral
${}_a^{RL} I_t^{\alpha(\cdot, \cdot)} f(t)$ and fractional derivative
${}_a^{RL} D_t^{\alpha(\cdot, \cdot)} f(t)$ of Almeida, Tavares, and Torres (*The variable-order
fractional calculus of variations*, Springer Briefs in Applied Sciences and Technology, Springer,
Cham, 2019) for functions `f : ℝ → E` valued in a real normed vector space `E`, together with
integrability closure, linearity, monotonicity, continuity-based integrability and strict
positivity criteria, constant-order reductions to `MeasureTheory.riemannLiouvilleIntegral` and
`MeasureTheory.riemannLiouvilleDeriv`, and non-vacuity / non-tautology witnesses with genuinely
non-constant variable order.

## Main declarations

- `MeasureTheory.variableOrderRLIntegral`, `MeasureTheory.VariableOrderRLIntegrable`,
  `MeasureTheory.variableOrderRLDeriv`: Bochner left-sided variable-order Riemann–Liouville
  fractional integral, integrability predicate, and fractional derivative anchored at `a`.
- `MeasureTheory.variableOrderRLIntegrableSubmodule`, `MeasureTheory.variableOrderRLLinearMap`:
  $\mathbb{R}$-submodule of integrable functions and bundled $\mathbb{R}$-linear evaluation map.
- `MeasureTheory.ContinuousOn.variableOrderRLIntegrable`,
  `MeasureTheory.variableOrderRLIntegral_pos_of_pos`: integrability and strict positivity for
  continuous positive variable orders $\alpha(t, \cdot)$ and continuous integrands on $[a, t]$.
- `MeasureTheory.variableOrderRLIntegrable_const_order_iff`,
  `MeasureTheory.variableOrderRLIntegral_const_order`,
  `MeasureTheory.variableOrderRLIntegral_one`,
  `MeasureTheory.variableOrderRLDeriv_const_order`: exact reductions at constant order to
  `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDeriv`.
- `MeasureTheory.exists_variableOrderRLIntegrable_nonconst`,
  `MeasureTheory.exists_not_variableOrderRLIntegrable`: non-vacuity with genuinely non-constant
  variable order and negative integrability witness.

## References

* Dagnachew Jenber, Mollalign Haile, *Type of Leibniz Rule on Riemann-Liouville Variable-Order
  Fractional Integral and Derivative Operator*, arXiv:2101.07644 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### 1. Definitions, Integrability Guards, and Linear Structure -/

section BanachDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided variable-order Riemann–Liouville fractional integral
${}_a^{RL} I_t^{\alpha(\cdot,\cdot)} f(t) =
\int_{(a, t)} \frac{(t - s)^{\alpha(t, s) - 1}}{\Gamma(\alpha(t, s))} f(s)\,\mathrm{d}s$
of variable order $\alpha : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ anchored at
$a \in \mathbb{R}$. -/
@[expose]
noncomputable def variableOrderRLIntegral (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in Ioo a t, ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s

/-- Definitional unfolding of `MeasureTheory.variableOrderRLIntegral`. -/
lemma variableOrderRLIntegral_def (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    variableOrderRLIntegral α a f t =
      ∫ s in Ioo a t, ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s := rfl

/-- Integrability predicate for the left-sided variable-order Riemann–Liouville fractional
integral of variable order $\alpha$ anchored at $a$ and evaluated at $t$. -/
@[expose]
def VariableOrderRLIntegrable (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun s ↦ ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s) (Ioo a t)

/-- Unfolding equivalence for `MeasureTheory.VariableOrderRLIntegrable`. -/
@[simp, grind =]
theorem variableOrderRLIntegrable_iff {α : ℝ → ℝ → ℝ} {a : ℝ} {f : ℝ → E} {t : ℝ} :
    VariableOrderRLIntegrable α a f t ↔
      IntegrableOn (fun s ↦ ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s) (Ioo a t) :=
  Iff.rfl

/-- Left-sided variable-order Riemann–Liouville fractional derivative
${}_a^{RL} D_t^{\alpha(\cdot,\cdot)} f(t) =
\frac{\mathrm{d}}{\mathrm{d}t}\bigl({}_a^{RL} I_t^{1 - \alpha(\cdot,\cdot)} f(t)\bigr)$. -/
@[expose]
noncomputable def variableOrderRLDeriv (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  deriv (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f) t

/-- Definitional unfolding of `MeasureTheory.variableOrderRLDeriv`. -/
lemma variableOrderRLDeriv_def (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    variableOrderRLDeriv α a f t =
      deriv (variableOrderRLIntegral (fun u s ↦ 1 - α u s) a f) t := rfl

/-- Whenever $t \le a$, every function satisfies `VariableOrderRLIntegrable α a f t`. -/
theorem variableOrderRLIntegrable_of_le {α : ℝ → ℝ → ℝ} {a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    VariableOrderRLIntegrable α a f t := by
  rw [variableOrderRLIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function satisfies `VariableOrderRLIntegrable α a 0 t`. -/
theorem variableOrderRLIntegrable_zero (α : ℝ → ℝ → ℝ) (a t : ℝ) :
    VariableOrderRLIntegrable α a (0 : ℝ → E) t := by
  simp [VariableOrderRLIntegrable]

/-- `VariableOrderRLIntegrable` is closed under negation. -/
theorem VariableOrderRLIntegrable.neg {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → E}
    (hf : VariableOrderRLIntegrable α a f t) : VariableOrderRLIntegrable α a (-f) t := by
  rw [variableOrderRLIntegrable_iff] at hf ⊢
  simp_rw [Pi.neg_apply, smul_neg]
  exact hf.neg

/-- `VariableOrderRLIntegrable` is closed under real scalar multiplication. -/
theorem VariableOrderRLIntegrable.smul {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : VariableOrderRLIntegrable α a f t) : VariableOrderRLIntegrable α a (c • f) t := by
  rw [variableOrderRLIntegrable_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]
  exact hf.smul c

/-- `VariableOrderRLIntegrable` is closed under addition. -/
theorem VariableOrderRLIntegrable.add {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → E}
    (hf : VariableOrderRLIntegrable α a f t) (hg : VariableOrderRLIntegrable α a g t) :
    VariableOrderRLIntegrable α a (f + g) t := by
  rw [variableOrderRLIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]
  exact hf.add hg

/-- `VariableOrderRLIntegrable` is closed under subtraction. -/
theorem VariableOrderRLIntegrable.sub {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → E}
    (hf : VariableOrderRLIntegrable α a f t) (hg : VariableOrderRLIntegrable α a g t) :
    VariableOrderRLIntegrable α a (f - g) t := by
  rw [variableOrderRLIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]
  exact hf.sub hg

/-- `variableOrderRLIntegral α a f t` depends only on the values of `f` on `Set.Ioo a t`. -/
theorem variableOrderRLIntegral_congr {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a t)) :
    variableOrderRLIntegral α a f t = variableOrderRLIntegral α a g t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- `variableOrderRLIntegral α a f t` depends only on the values of `α t ·` on `Set.Ioo a t`. -/
theorem variableOrderRLIntegral_congr_order {α β : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → E}
    (h : EqOn (α t) (β t) (Ioo a t)) :
    variableOrderRLIntegral α a f t = variableOrderRLIntegral β a f t :=
  setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [h hs]

/-- Whenever $t \le a$, `variableOrderRLIntegral α a f t = 0`. -/
@[grind =] theorem variableOrderRLIntegral_of_le {α : ℝ → ℝ → ℝ} {a t : ℝ} (h : t ≤ a)
    (f : ℝ → E) : variableOrderRLIntegral α a f t = 0 := by
  rw [variableOrderRLIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the basepoint `t = a`, `variableOrderRLIntegral α a f a = 0`. -/
@[simp, grind =] theorem variableOrderRLIntegral_same (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E) :
    variableOrderRLIntegral α a f a = 0 :=
  variableOrderRLIntegral_of_le le_rfl f

/-- `variableOrderRLIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem variableOrderRLIntegral_zero (α : ℝ → ℝ → ℝ) (a t : ℝ) :
    variableOrderRLIntegral α a (0 : ℝ → E) t = 0 := by
  simp [variableOrderRLIntegral_def]

/-- `variableOrderRLIntegral` commutes with negation. -/
@[simp, grind =] theorem variableOrderRLIntegral_neg (α : ℝ → ℝ → ℝ) (a : ℝ) (f : ℝ → E)
    (t : ℝ) : variableOrderRLIntegral α a (-f) t = -variableOrderRLIntegral α a f t := by
  simp [variableOrderRLIntegral_def, integral_neg]

/-- `variableOrderRLIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem variableOrderRLIntegral_const_smul (α : ℝ → ℝ → ℝ) (a c : ℝ)
    (f : ℝ → E) (t : ℝ) :
    variableOrderRLIntegral α a (c • f) t = c • variableOrderRLIntegral α a f t := by
  rw [variableOrderRLIntegral_def, variableOrderRLIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ smul_comm _ c (f s)

/-- `variableOrderRLIntegral` commutes with left multiplication by a real constant. -/
theorem variableOrderRLIntegral_const_mul (α : ℝ → ℝ → ℝ) (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    variableOrderRLIntegral α a (fun s ↦ c * f s) t = c * variableOrderRLIntegral α a f t :=
  variableOrderRLIntegral_const_smul α a c f t

/-- `variableOrderRLIntegral` commutes with right multiplication by a real constant. -/
theorem variableOrderRLIntegral_mul_const (α : ℝ → ℝ → ℝ) (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    variableOrderRLIntegral α a (fun s ↦ f s * c) t = variableOrderRLIntegral α a f t * c := by
  rw [show (fun s ↦ f s * c) = fun s ↦ c * f s by ext s; ring,
    variableOrderRLIntegral_const_mul, mul_comm]

/-- Additivity of `variableOrderRLIntegral` on integrable functions. -/
theorem variableOrderRLIntegral_add {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → E}
    (hf : VariableOrderRLIntegrable α a f t) (hg : VariableOrderRLIntegrable α a g t) :
    variableOrderRLIntegral α a (f + g) t =
      variableOrderRLIntegral α a f t + variableOrderRLIntegral α a g t := by
  simp only [variableOrderRLIntegral_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of `variableOrderRLIntegral` on integrable functions. -/
theorem variableOrderRLIntegral_sub {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → E}
    (hf : VariableOrderRLIntegrable α a f t) (hg : VariableOrderRLIntegrable α a g t) :
    variableOrderRLIntegral α a (f - g) t =
      variableOrderRLIntegral α a f t - variableOrderRLIntegral α a g t := by
  simp only [variableOrderRLIntegral_def, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

end BanachDefs

/-- The $\mathbb{R}$-submodule of functions satisfying `VariableOrderRLIntegrable α a f t`. -/
@[expose]
def variableOrderRLIntegrableSubmodule (α : ℝ → ℝ → ℝ) (a : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {f | VariableOrderRLIntegrable α a f t}
  add_mem' hf hg := hf.add hg
  zero_mem' := variableOrderRLIntegrable_zero α a t
  smul_mem' c _ hf := hf.smul c

section NormedProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership characterization of `variableOrderRLIntegrableSubmodule`. -/
@[simp, grind =]
theorem mem_variableOrderRLIntegrableSubmodule_iff {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → E} :
    f ∈ variableOrderRLIntegrableSubmodule α a E t ↔ VariableOrderRLIntegrable α a f t :=
  Iff.rfl

/-- Bundled $\mathbb{R}$-linear evaluation map for `variableOrderRLIntegral` on
`variableOrderRLIntegrableSubmodule`. -/
@[expose]
noncomputable def variableOrderRLLinearMap (α : ℝ → ℝ → ℝ) (a t : ℝ) :
    variableOrderRLIntegrableSubmodule α a E t →ₗ[ℝ] E where
  toFun f := variableOrderRLIntegral α a f.val t
  map_add' f g := variableOrderRLIntegral_add f.property g.property
  map_smul' c f := by simp [variableOrderRLIntegral_const_smul]

/-- Evaluation formula for `variableOrderRLLinearMap`. -/
@[simp, grind =]
theorem variableOrderRLLinearMap_apply (α : ℝ → ℝ → ℝ) (a t : ℝ)
    (f : variableOrderRLIntegrableSubmodule α a E t) :
    variableOrderRLLinearMap α a t f = variableOrderRLIntegral α a f.val t := rfl

/-- For $\alpha(t, \cdot) > 0$ on $(a, t)$, `variableOrderRLIntegral` preserves nonnegativity of
real-valued functions on $(a, t)$. -/
theorem variableOrderRLIntegral_nonneg {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → ℝ}
    (hα : ∀ s ∈ Ioo a t, 0 < α t s) (hf : ∀ s ∈ Ioo a t, 0 ≤ f s) :
    0 ≤ variableOrderRLIntegral α a f t := by
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hG : 0 < Real.Gamma (α t s) := Real.Gamma_pos_of_pos (hα s hs)
  have hfs : 0 ≤ f s := hf s hs
  rw [smul_eq_mul]
  positivity

/-- For $\alpha(t, \cdot) > 0$ on $(a, t)$, `variableOrderRLIntegral` is monotone on integrable
real-valued functions ordered pointwise on $(a, t)$. -/
theorem variableOrderRLIntegral_mono_on {α : ℝ → ℝ → ℝ} {a t : ℝ} {f g : ℝ → ℝ}
    (hα : ∀ s ∈ Ioo a t, 0 < α t s) (hf : VariableOrderRLIntegrable α a f t)
    (hg : VariableOrderRLIntegrable α a g t) (hfg : ∀ s ∈ Ioo a t, f s ≤ g s) :
    variableOrderRLIntegral α a f t ≤ variableOrderRLIntegral α a g t := by
  rw [← sub_nonneg, ← variableOrderRLIntegral_sub hg hf]
  exact variableOrderRLIntegral_nonneg hα fun s hs ↦ sub_nonneg.mpr (hfg s hs)

/-! ### 2. Continuity-Based Integrability and Strict Positivity -/

private lemma integrableOn_sub_rpow_Ioo_var {δ a t : ℝ} (hδ : 0 < δ) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (δ - 1)) (Ioo a t) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (δ - 1)) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (δ - 1)) volume a t := by
    simpa [sub_self] using (h0.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp h1

/-- If $\alpha(t, \cdot)$ is continuous and strictly positive on $[a, t]$ and
$f : \mathbb{R} \to E$ is continuous on $[a, t]$, then `VariableOrderRLIntegrable α a f t`. -/
theorem ContinuousOn.variableOrderRLIntegrable {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a t))
    (hα_cont : ContinuousOn (fun s ↦ α t s) (Icc a t))
    (hα_pos : ∀ s ∈ Icc a t, 0 < α t s) :
    VariableOrderRLIntegrable α a f t := by
  rcases le_or_gt t a with hle | hlt
  · exact variableOrderRLIntegrable_of_le hle f
  · have hne : (Icc a t).Nonempty := ⟨a, left_mem_Icc.mpr hlt.le⟩
    obtain ⟨smin, hsmin, hsmin_le⟩ := isCompact_Icc.exists_isMinOn hne hα_cont
    obtain ⟨smax, hsmax, hsmax_ge⟩ := isCompact_Icc.exists_isMaxOn hne hα_cont
    set δ : ℝ := α t smin
    set M : ℝ := α t smax
    have hδ : 0 < δ := hα_pos smin hsmin
    have hδM : δ ≤ M := hsmin_le hsmax
    have hG_cont : ContinuousOn (fun s ↦ (Real.Gamma (α t s))⁻¹) (Icc a t) := by
      refine ContinuousOn.inv₀ ?_ fun s hs ↦ (Real.Gamma_pos_of_pos (hα_pos s hs)).ne'
      exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp hα_cont fun s hs ↦ hα_pos s hs
    obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hCG_nn : 0 ≤ CG := (norm_nonneg _).trans (hCG a (left_mem_Icc.mpr hlt.le))
    have hCf_nn : 0 ≤ Cf := (norm_nonneg _).trans (hCf a (left_mem_Icc.mpr hlt.le))
    have hdom : IntegrableOn
        (fun s : ℝ ↦ (CG * Cf) * ((t - s) ^ (δ - 1) + (t - s) ^ (M - 1))) (Ioo a t) :=
      ((integrableOn_sub_rpow_Ioo_var hδ hlt.le).add
        (integrableOn_sub_rpow_Ioo_var (hδ.trans_le hδM) hlt.le)).const_mul (CG * Cf)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s)
        (volume.restrict (Ioo a t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hrpow : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (α t s - 1)) (Ioo a t) :=
        ContinuousOn.rpow ((continuousOn_const (s := Ioo a t)).sub continuousOn_id)
          ((hα_cont.mono Ioo_subset_Icc_self).sub continuousOn_const)
          fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')
      exact (hrpow.mul (hG_cont.mono Ioo_subset_Icc_self)).smul (hf.mono Ioo_subset_Icc_self)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hcc : s ∈ Icc a t := Ioo_subset_Icc_self hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hG_pos : 0 < Real.Gamma (α t s) := Real.Gamma_pos_of_pos (hα_pos s hcc)
    have hrpow_le : (t - s) ^ (α t s - 1) ≤ (t - s) ^ (δ - 1) + (t - s) ^ (M - 1) := by
      rcases le_or_gt (t - s) 1 with hle1 | hgt1
      · have h1 : (t - s) ^ (α t s - 1) ≤ (t - s) ^ (δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hts hle1 (sub_le_sub_right (hsmin_le hcc) 1)
        exact le_add_of_le_of_nonneg h1 (Real.rpow_nonneg hts.le _)
      · have h2 : (t - s) ^ (α t s - 1) ≤ (t - s) ^ (M - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (sub_le_sub_right (hsmax_ge hcc) 1)
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg hts.le _) h2
    have hnorm_G : (Real.Gamma (α t s))⁻¹ ≤ CG := by
      have h := hCG s hcc
      rwa [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG_pos)] at h
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
      abs_of_pos hG_pos, div_eq_mul_inv, mul_assoc]
    calc (t - s) ^ (α t s - 1) * ((Real.Gamma (α t s))⁻¹ * ‖f s‖)
        ≤ ((t - s) ^ (δ - 1) + (t - s) ^ (M - 1)) * (CG * Cf) := by
          refine mul_le_mul hrpow_le
            (mul_le_mul hnorm_G (hCf s hcc) (norm_nonneg _) hCG_nn)
            (mul_nonneg (inv_nonneg.mpr hG_pos.le) (norm_nonneg _)) ?_
          positivity
      _ = (CG * Cf) * ((t - s) ^ (δ - 1) + (t - s) ^ (M - 1)) := by ring

/-- If $a < t$, $\alpha(t, \cdot)$ is continuous and strictly positive on $[a, t]$, and
$f : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, t]$ and strictly positive on $(a, t)$, then
$0 < {}_a^{RL} I_t^{\alpha(\cdot,\cdot)} f(t)$. -/
theorem variableOrderRLIntegral_pos_of_pos {α : ℝ → ℝ → ℝ} {a t : ℝ} {f : ℝ → ℝ}
    (hat : a < t) (hα_cont : ContinuousOn (fun s ↦ α t s) (Icc a t))
    (hα_pos : ∀ s ∈ Icc a t, 0 < α t s) (hf_cont : ContinuousOn f (Icc a t))
    (hf_pos : ∀ s ∈ Ioo a t, 0 < f s) :
    0 < variableOrderRLIntegral α a f t := by
  have hint : VariableOrderRLIntegrable α a f t :=
    ContinuousOn.variableOrderRLIntegrable hf_cont hα_cont hα_pos
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo a t)]
      fun s ↦ ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hG : 0 < Real.Gamma (α t s) := Real.Gamma_pos_of_pos (hα_pos s (Ioo_subset_Icc_self hs))
    have hfs : 0 < f s := hf_pos s hs
    rw [smul_eq_mul]
    positivity
  rw [variableOrderRLIntegral_def, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Ioo a t ⊆ Function.support
      (fun s ↦ ((t - s) ^ (α t s - 1) / Real.Gamma (α t s)) • f s) ∩ Ioo a t := by
    intro s hs
    refine ⟨?_, hs⟩
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hG : 0 < Real.Gamma (α t s) := Real.Gamma_pos_of_pos (hα_pos s (Ioo_subset_Icc_self hs))
    have hfs : 0 < f s := hf_pos s hs
    rw [Function.mem_support, smul_eq_mul]
    positivity
  exact (by simp [hat] : (0 : ENNReal) < volume (Ioo a t)).trans_le (measure_mono hsub)

/-! ### 3. Constant-Order Bridges to `riemannLiouvilleIntegral` and `riemannLiouvilleDeriv` -/

/-- At constant order $\alpha_0$, `VariableOrderRLIntegrable` coincides with
`RiemannLiouvilleIntegrable`. -/
theorem variableOrderRLIntegrable_const_order_iff (α₀ a : ℝ) (f : ℝ → E) (t : ℝ) :
    VariableOrderRLIntegrable (fun _ _ ↦ α₀) a f t ↔ RiemannLiouvilleIntegrable α₀ a f t :=
  Iff.rfl

/-- At constant order $\alpha_0$, `variableOrderRLIntegral` coincides with
`MeasureTheory.riemannLiouvilleIntegral`. -/
@[simp]
theorem variableOrderRLIntegral_const_order (α₀ a : ℝ) (f : ℝ → E) (t : ℝ) :
    variableOrderRLIntegral (fun _ _ ↦ α₀) a f t = riemannLiouvilleIntegral α₀ a f t :=
  rfl

/-- At constant order $1$, `variableOrderRLIntegral` reduces to
$\int_{(a, t)} f(s)\,\mathrm{d}s$. -/
theorem variableOrderRLIntegral_one (a : ℝ) (f : ℝ → E) (t : ℝ) :
    variableOrderRLIntegral (fun _ _ ↦ 1) a f t = ∫ s in Ioo a t, f s := by
  rw [variableOrderRLIntegral_const_order, riemannLiouvilleIntegral_one]

/-- At constant order $\alpha_0$, `variableOrderRLDeriv` coincides with
`MeasureTheory.riemannLiouvilleDeriv`. -/
@[simp]
theorem variableOrderRLDeriv_const_order (α₀ a : ℝ) (f : ℝ → E) (t : ℝ) :
    variableOrderRLDeriv (fun _ _ ↦ α₀) a f t = riemannLiouvilleDeriv α₀ a f t :=
  rfl

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive non-vacuity witness with genuinely non-constant variable order: on any
`[Nontrivial E]` normed space and any $a, t \in \mathbb{R}$, the non-constant order
$\alpha(u, s) = 1 + (u - s)^2$ and a nonzero constant function satisfy
`VariableOrderRLIntegrable`. -/
theorem exists_variableOrderRLIntegrable_nonconst [Nontrivial E] (a t : ℝ) :
    ∃ (α : ℝ → ℝ → ℝ) (f : ℝ → E),
      (∀ u s, 0 < α u s) ∧ α 0 0 ≠ α 0 1 ∧ f ≠ 0 ∧ VariableOrderRLIntegrable α a f t := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let α : ℝ → ℝ → ℝ := fun u s ↦ 1 + (u - s) ^ 2
  refine ⟨α, fun _ ↦ v, fun u s ↦ by positivity, ?_, fun h ↦ hv (congrFun h 0), ?_⟩
  · norm_num [α]
  · refine ContinuousOn.variableOrderRLIntegrable continuousOn_const ?_ (fun u _ ↦ by positivity)
    exact (continuous_const.add ((continuous_const.sub continuous_id).pow 2)).continuousOn

/-- Negative non-tautology witness: on any `[Nontrivial E]` normed space, for any $a < t$ and
order $\alpha$ constant equal to $\alpha_0 > 0$, there exists a function failing
`VariableOrderRLIntegrable α a f t`. -/
theorem exists_not_variableOrderRLIntegrable [Nontrivial E] {α₀ a t : ℝ} (hα : 0 < α₀)
    (hat : a < t) :
    ∃ f : ℝ → E, ¬ VariableOrderRLIntegrable (fun _ _ ↦ α₀) a f t := by
  obtain ⟨f, hf⟩ := exists_not_riemannLiouvilleIntegrable (E := E) hα hat
  exact ⟨f, by simpa using hf⟩

end NormedProps

end MeasureTheory
