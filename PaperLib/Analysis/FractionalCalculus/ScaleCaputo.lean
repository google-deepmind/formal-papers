module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Scale-Function Riemann–Liouville and Caputo Fractional Calculus

Develops left-sided Riemann–Liouville fractional integrals and Caputo fractional derivatives with
respect to a strictly increasing scale function $g : \mathbb{R} \to \mathbb{R}$ on normed and
Banach spaces over $\mathbb{R}$ (including scales whose endpoint derivatives may vanish, such as
$g(t) = t^2$ at $t = 0$), together with the exact Mittag-Leffler eigenfunction calculus and
left-half-plane $O(\|z\|^{-3})$ asymptotics of $E_{\alpha, \alpha}(z)$. The scale Riemann–Liouville
integral and integrability predicate are factored directly onto
`PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral` and
`PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable` from
`PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace`, with explicit bridges to
`MeasureTheory.psiCaputoDerivOrder` and `MeasureTheory.psiCaputoDeriv` from
`PaperLib.Analysis.FractionalCalculus.PsiCaputo`.

## Main declarations

- `MeasureTheory.scaleRiemannLiouvilleIntegral`, `MeasureTheory.ScaleRiemannLiouvilleIntegrable`,
  `MeasureTheory.scaleCaputoDeriv`, `MeasureTheory.ScaleCaputoIntegrable`, together with canonical
  bridges `MeasureTheory.scaleRiemannLiouvilleIntegral_eq_psiRiemannLiouvilleIntegral`,
  `MeasureTheory.scaleRiemannLiouvilleIntegrable_iff_psiRiemannLiouvilleIntegrable`,
  `MeasureTheory.scaleCaputoIntegrable_iff_psiRiemannLiouvilleIntegrable`,
  `MeasureTheory.scaleCaputoDeriv_eq_psiCaputoDerivOrder`,
  `MeasureTheory.scaleCaputoDeriv_eq_psiCaputoDeriv`.
- `MeasureTheory.scaleRiemannLiouvilleIntegral_comp`, `MeasureTheory.scaleCaputoDeriv_comp`,
  `MeasureTheory.ContinuousOn.scaleRiemannLiouvilleIntegrable`,
  `MeasureTheory.scaleRiemannLiouvilleIntegral_sub_rpow`,
  `MeasureTheory.scaleCaputoDeriv_sub_rpow`: Jacobian scale-conjugation identities and power rules.
- `MeasureTheory.scaleRiemannLiouvilleIntegral_scaleRiemannLiouvilleIntegral`,
  `MeasureTheory.scaleRiemannLiouvilleIntegral_scaleCaputoDeriv`,
  `MeasureTheory.tendsto_scaleCaputoDeriv_nhdsLT_one`: fractional semigroup law, Volterra
  right-inverse, and $\gamma \to 1^-$ derivative recovery, with benchmark and sharpness witnesses
  `MeasureTheory.scaleCaputoDeriv_half_sq_sq`, `MeasureTheory.scaleCaputoDeriv_comp_neg_id_ne`,
  and `MeasureTheory.scaleRiemannLiouvilleIntegral_scaleCaputoDeriv_const_zero_ne`.
- `MeasureTheory.scaleCaputoDeriv_mittagLefflerOne_sub_rpow`,
  `MeasureTheory.scaleCaputoDeriv_mittagLefflerOne_rpow`,
  `MeasureTheory.integral_scaleCaputoKernel_abs_deriv_mittagLefflerOne_neg`,
  `Real.hasDerivAt_mittagLefflerOne_neg`, `Real.neg_mul_deriv_mittagLefflerOne_neg`,
  `Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp`: Mittag-Leffler eigenfunction theorem,
  negative-argument differentiation, and positive-kernel integral of $|(E_\alpha(-r g^\alpha))'|$.
- `Complex.exists_norm_mittagLeffler_self_add_inv_Gamma_le`,
  `Complex.isBigO_mittagLeffler_self_sub_neg_inv_Gamma`,
  `Real.exists_abs_mittagLeffler_self_neg_add_inv_Gamma_le`,
  `Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq`,
  `Real.tendsto_sq_mul_mittagLeffler_self_neg_atTop`: left-half-plane $O(\|z\|^{-3})$ remainder
  bound and real negative-axis quadratic decay of $E_{\alpha, \alpha}$.

## References

* L. Angelani, R. Garra, *G-fractional diffusion on bounded domains in $\mathbb{R}^d$*,
  arXiv:2301.12501 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Filter Real Topology

namespace MeasureTheory

/-! ### Part 1: Scale-Function Riemann–Liouville & Caputo Operators -/

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Riemann–Liouville fractional integral with respect to a scale $g : \mathbb{R} \to
\mathbb{R}$ of order $\alpha$ anchored at $a$, factored onto
`PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`. -/
@[expose]
noncomputable def scaleRiemannLiouvilleIntegral (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral g α a f x

/-- Definitional bridge from `MeasureTheory.scaleRiemannLiouvilleIntegral` to the canonical
`PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`. -/
theorem scaleRiemannLiouvilleIntegral_eq_psiRiemannLiouvilleIntegral
    (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a g f x =
      PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral g α a f x := rfl

/-- Definitional unfolding of `MeasureTheory.scaleRiemannLiouvilleIntegral`. -/
lemma scaleRiemannLiouvilleIntegral_def (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a g f x =
      ∫ t in Ioo a x, (deriv g t * (g x - g t) ^ (α - 1) / Real.Gamma α) • f t := rfl

/-- Integrability predicate for `MeasureTheory.scaleRiemannLiouvilleIntegral`, factored onto
`PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable`. -/
@[expose]
def ScaleRiemannLiouvilleIntegrable (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable g α a f x

/-- Definitional bridge from `MeasureTheory.ScaleRiemannLiouvilleIntegrable` to the canonical
`PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable`. -/
theorem scaleRiemannLiouvilleIntegrable_iff_psiRiemannLiouvilleIntegrable
    {α a : ℝ} {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} :
    ScaleRiemannLiouvilleIntegrable α a g f x ↔
      PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable g α a f x := Iff.rfl

@[simp, grind =] theorem scaleRiemannLiouvilleIntegrable_iff
    {α a : ℝ} {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} :
    ScaleRiemannLiouvilleIntegrable α a g f x ↔
      IntegrableOn (fun t ↦ (deriv g t * (g x - g t) ^ (α - 1) / Real.Gamma α) • f t)
        (Ioo a x) := Iff.rfl

/-- Left-sided Caputo fractional derivative with respect to a scale $g : \mathbb{R} \to \mathbb{R}$
of order $\alpha$ anchored at $a$. -/
@[expose]
noncomputable def scaleCaputoDeriv (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x, ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) • deriv f t

/-- Definitional unfolding of `MeasureTheory.scaleCaputoDeriv`. -/
lemma scaleCaputoDeriv_def (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleCaputoDeriv α a g f x =
      ∫ t in Ioo a x, ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) • deriv f t := rfl

/-- Integrability predicate for `MeasureTheory.scaleCaputoDeriv`. -/
@[expose]
def ScaleCaputoIntegrable (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) • deriv f t) (Ioo a x)

@[simp, grind =] theorem scaleCaputoIntegrable_iff {α a : ℝ} {g : ℝ → ℝ} {f : ℝ → E} {x : ℝ} :
    ScaleCaputoIntegrable α a g f x ↔
      IntegrableOn (fun t ↦ ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) • deriv f t) (Ioo a x) :=
  Iff.rfl

/-- Bridge from `ScaleCaputoIntegrable` to `PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable`
of `psiDeriv g f` whenever $g' \neq 0$ on $(a, x)$. -/
theorem scaleCaputoIntegrable_iff_psiRiemannLiouvilleIntegrable
    {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E} (hg : ∀ t ∈ Ioo a x, deriv g t ≠ 0) :
    ScaleCaputoIntegrable α a g f x ↔
      PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable g (1 - α) a (psiDeriv g f) x := by
  rw [scaleCaputoIntegrable_iff, PaperLib.MeasureTheory.psiRiemannLiouvilleIntegrable_iff]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [psiDeriv_def, smul_smul, show (1 : ℝ) - α - 1 = -α by ring, div_mul_eq_mul_div,
    mul_right_comm, mul_inv_cancel₀ (hg t ht), one_mul]

/-- Bridge from `scaleCaputoDeriv` to `psiCaputoDerivOrder 1` whenever $g' \neq 0$ on $(a, x)$. -/
theorem scaleCaputoDeriv_eq_psiCaputoDerivOrder
    {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E} (hg : ∀ t ∈ Ioo a x, deriv g t ≠ 0) :
    scaleCaputoDeriv α a g f x = psiCaputoDerivOrder 1 α a g f x := by
  rw [scaleCaputoDeriv_def, psiCaputoDerivOrder_def, iteratedPsiDeriv_one, Nat.cast_one,
    PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [psiDeriv_def, smul_smul, show (1 : ℝ) - α - 1 = -α by ring, div_mul_eq_mul_div,
    mul_right_comm, mul_inv_cancel₀ (hg t ht), one_mul]

/-- Bridge from `scaleCaputoDeriv` to the canonical `psiCaputoDeriv` when $0 < \alpha < 1$ and
$g' \neq 0$ on $(a, x)$. -/
theorem scaleCaputoDeriv_eq_psiCaputoDeriv
    {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hg : ∀ t ∈ Ioo a x, deriv g t ≠ 0) :
    scaleCaputoDeriv α a g f x = psiCaputoDeriv α a g f x := by
  rw [scaleCaputoDeriv_eq_psiCaputoDerivOrder hg,
    psiCaputoDeriv_of_mem_Ioo (m := 1) (by simpa using hα0) (by simpa using hα1)]

/-- Whenever $x \le a$, every function is vacuously `ScaleRiemannLiouvilleIntegrable`. -/
theorem scaleRiemannLiouvilleIntegrable_of_le {α a x : ℝ} (h : x ≤ a) (g : ℝ → ℝ) (f : ℝ → E) :
    ScaleRiemannLiouvilleIntegrable α a g f x :=
  psiRiemannLiouvilleIntegrable_of_le h g f

/-- At $x = a$, every function is `ScaleRiemannLiouvilleIntegrable`. -/
theorem scaleRiemannLiouvilleIntegrable_same (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) :
    ScaleRiemannLiouvilleIntegrable α a g f a := scaleRiemannLiouvilleIntegrable_of_le le_rfl g f

/-- The zero function is `ScaleRiemannLiouvilleIntegrable` everywhere. -/
theorem scaleRiemannLiouvilleIntegrable_zero (α a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ScaleRiemannLiouvilleIntegrable α a g (0 : ℝ → E) x :=
  psiRiemannLiouvilleIntegrable_zero α a g x

/-- `ScaleRiemannLiouvilleIntegrable` is closed under negation. -/
theorem ScaleRiemannLiouvilleIntegrable.neg {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hf : ScaleRiemannLiouvilleIntegrable α a g f x) :
    ScaleRiemannLiouvilleIntegrable α a g (-f) x :=
  PsiRiemannLiouvilleIntegrable.neg hf

/-- `ScaleRiemannLiouvilleIntegrable` is closed under real scalar multiplication. -/
theorem ScaleRiemannLiouvilleIntegrable.const_smul {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E} (c : ℝ)
    (hf : ScaleRiemannLiouvilleIntegrable α a g f x) :
    ScaleRiemannLiouvilleIntegrable α a g (c • f) x :=
  PsiRiemannLiouvilleIntegrable.smul c hf

/-- `ScaleRiemannLiouvilleIntegrable` is closed under addition. -/
theorem ScaleRiemannLiouvilleIntegrable.add {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : ScaleRiemannLiouvilleIntegrable α a g f₁ x)
    (hf₂ : ScaleRiemannLiouvilleIntegrable α a g f₂ x) :
    ScaleRiemannLiouvilleIntegrable α a g (f₁ + f₂) x :=
  PsiRiemannLiouvilleIntegrable.add hf₁ hf₂

/-- `ScaleRiemannLiouvilleIntegrable` is closed under subtraction. -/
theorem ScaleRiemannLiouvilleIntegrable.sub {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : ScaleRiemannLiouvilleIntegrable α a g f₁ x)
    (hf₂ : ScaleRiemannLiouvilleIntegrable α a g f₂ x) :
    ScaleRiemannLiouvilleIntegrable α a g (f₁ - f₂) x :=
  PsiRiemannLiouvilleIntegrable.sub hf₁ hf₂

/-- Whenever $x \le a$, `scaleRiemannLiouvilleIntegral α a g f x = 0`. -/
@[grind =] theorem scaleRiemannLiouvilleIntegral_of_le {α a x : ℝ} (h : x ≤ a)
    (g : ℝ → ℝ) (f : ℝ → E) : scaleRiemannLiouvilleIntegral α a g f x = 0 :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_of_le h f

@[simp, grind =] theorem scaleRiemannLiouvilleIntegral_same (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) :
    scaleRiemannLiouvilleIntegral α a g f a = 0 :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_same g α a f

@[simp, grind =] theorem scaleRiemannLiouvilleIntegral_zero (α a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a g (0 : ℝ → E) x = 0 :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_zero g α a x

@[simp, grind =] theorem scaleRiemannLiouvilleIntegral_neg
    (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a g (-f) x = -scaleRiemannLiouvilleIntegral α a g f x :=
  psiRiemannLiouvilleIntegral_neg α a g f x

@[simp, grind =] theorem scaleRiemannLiouvilleIntegral_const_smul
    (α a c : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a g (c • f) x =
      c • scaleRiemannLiouvilleIntegral α a g f x :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_const_smul g α a c f x

/-- Additivity of `scaleRiemannLiouvilleIntegral` on integrable functions. -/
theorem scaleRiemannLiouvilleIntegral_add {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : ScaleRiemannLiouvilleIntegrable α a g f₁ x)
    (hf₂ : ScaleRiemannLiouvilleIntegrable α a g f₂ x) :
    scaleRiemannLiouvilleIntegral α a g (f₁ + f₂) x =
      scaleRiemannLiouvilleIntegral α a g f₁ x + scaleRiemannLiouvilleIntegral α a g f₂ x :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_add hf₁ hf₂

/-- Subtractivity of `scaleRiemannLiouvilleIntegral` on integrable functions. -/
theorem scaleRiemannLiouvilleIntegral_sub {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : ScaleRiemannLiouvilleIntegrable α a g f₁ x)
    (hf₂ : ScaleRiemannLiouvilleIntegrable α a g f₂ x) :
    scaleRiemannLiouvilleIntegral α a g (f₁ - f₂) x =
      scaleRiemannLiouvilleIntegral α a g f₁ x - scaleRiemannLiouvilleIntegral α a g f₂ x :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_sub hf₁ hf₂

/-- Whenever $x \le a$, every function is vacuously `ScaleCaputoIntegrable`. -/
theorem scaleCaputoIntegrable_of_le {α a x : ℝ} (h : x ≤ a) (g : ℝ → ℝ) (f : ℝ → E) :
    ScaleCaputoIntegrable α a g f x := by
  rw [scaleCaputoIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- At $x = a$, every function is `ScaleCaputoIntegrable`. -/
theorem scaleCaputoIntegrable_same (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) :
    ScaleCaputoIntegrable α a g f a := scaleCaputoIntegrable_of_le le_rfl g f

/-- Constant functions are `ScaleCaputoIntegrable` everywhere. -/
theorem scaleCaputoIntegrable_const (α a : ℝ) (g : ℝ → ℝ) (c : E) (x : ℝ) :
    ScaleCaputoIntegrable α a g (fun _ ↦ c) x := by simp [scaleCaputoIntegrable_iff]

/-- The zero function is `ScaleCaputoIntegrable` everywhere. -/
theorem scaleCaputoIntegrable_zero (α a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ScaleCaputoIntegrable α a g (0 : ℝ → E) x := scaleCaputoIntegrable_const α a g 0 x

/-- `ScaleCaputoIntegrable` is closed under negation. -/
theorem ScaleCaputoIntegrable.neg {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hf : ScaleCaputoIntegrable α a g f x) : ScaleCaputoIntegrable α a g (-f) x := by
  rw [scaleCaputoIntegrable_iff] at hf ⊢
  have hneg : deriv (-f) = -deriv f := by ext t; exact deriv.neg
  rw [hneg]; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `ScaleCaputoIntegrable` is closed under real scalar multiplication. -/
theorem ScaleCaputoIntegrable.const_smul {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E} (c : ℝ)
    (hf : ScaleCaputoIntegrable α a g f x) : ScaleCaputoIntegrable α a g (c • f) x := by
  rw [scaleCaputoIntegrable_iff] at hf ⊢
  have hsmul : deriv (c • f) = c • deriv f := by ext t; exact deriv_const_smul_field c f
  rw [hsmul]; simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `ScaleCaputoIntegrable` is closed under addition on functions differentiable on $(a, x)$. -/
theorem ScaleCaputoIntegrable.add {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hd₁ : DifferentiableOn ℝ f₁ (Ioo a x)) (hd₂ : DifferentiableOn ℝ f₂ (Ioo a x))
    (hf₁ : ScaleCaputoIntegrable α a g f₁ x) (hf₂ : ScaleCaputoIntegrable α a g f₂ x) :
    ScaleCaputoIntegrable α a g (f₁ + f₂) x := by
  rw [scaleCaputoIntegrable_iff] at hf₁ hf₂ ⊢
  refine (hf₁.add hf₂).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hmem := Ioo_mem_nhds ht.1 ht.2
  dsimp only [Pi.add_apply]
  rw [← smul_add, deriv_add (hd₁.differentiableAt hmem) (hd₂.differentiableAt hmem)]

/-- `ScaleCaputoIntegrable` is closed under subtraction on functions differentiable on $(a, x)$. -/
theorem ScaleCaputoIntegrable.sub {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hd₁ : DifferentiableOn ℝ f₁ (Ioo a x)) (hd₂ : DifferentiableOn ℝ f₂ (Ioo a x))
    (hf₁ : ScaleCaputoIntegrable α a g f₁ x) (hf₂ : ScaleCaputoIntegrable α a g f₂ x) :
    ScaleCaputoIntegrable α a g (f₁ - f₂) x := by
  rw [scaleCaputoIntegrable_iff] at hf₁ hf₂ ⊢
  refine (hf₁.sub hf₂).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hmem := Ioo_mem_nhds ht.1 ht.2
  dsimp only [Pi.sub_apply]
  rw [← smul_sub, deriv_sub (hd₁.differentiableAt hmem) (hd₂.differentiableAt hmem)]

/-- Whenever $x \le a$, `scaleCaputoDeriv α a g f x = 0`. -/
@[grind =] theorem scaleCaputoDeriv_of_le {α a x : ℝ} (h : x ≤ a) (g : ℝ → ℝ) (f : ℝ → E) :
    scaleCaputoDeriv α a g f x = 0 := by
  rw [scaleCaputoDeriv_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem scaleCaputoDeriv_same (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) :
    scaleCaputoDeriv α a g f a = 0 := scaleCaputoDeriv_of_le le_rfl g f

/-- `scaleCaputoDeriv` annihilates constant functions. -/
@[simp] theorem scaleCaputoDeriv_const (α a : ℝ) (g : ℝ → ℝ) (c : E) (x : ℝ) :
    scaleCaputoDeriv α a g (fun _ ↦ c) x = 0 := by simp [scaleCaputoDeriv_def]

@[simp, grind =] theorem scaleCaputoDeriv_zero (α a : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    scaleCaputoDeriv α a g (0 : ℝ → E) x = 0 := scaleCaputoDeriv_const α a g 0 x

@[simp, grind =] theorem scaleCaputoDeriv_neg (α a : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleCaputoDeriv α a g (-f) x = -scaleCaputoDeriv α a g f x := by
  rw [scaleCaputoDeriv_def, scaleCaputoDeriv_def, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [deriv.neg, smul_neg]

@[simp, grind =] theorem scaleCaputoDeriv_const_smul
    (α a c : ℝ) (g : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    scaleCaputoDeriv α a g (c • f) x = c • scaleCaputoDeriv α a g f x := by
  rw [scaleCaputoDeriv_def, scaleCaputoDeriv_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    rw [deriv_const_smul_field c f, smul_comm]

/-- Additivity of `scaleCaputoDeriv` on differentiable scale-Caputo integrable functions. -/
theorem scaleCaputoDeriv_add {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hd₁ : DifferentiableOn ℝ f₁ (Ioo a x)) (hd₂ : DifferentiableOn ℝ f₂ (Ioo a x))
    (hf₁ : ScaleCaputoIntegrable α a g f₁ x) (hf₂ : ScaleCaputoIntegrable α a g f₂ x) :
    scaleCaputoDeriv α a g (f₁ + f₂) x =
      scaleCaputoDeriv α a g f₁ x + scaleCaputoDeriv α a g f₂ x := by
  rw [scaleCaputoDeriv_def, scaleCaputoDeriv_def, scaleCaputoDeriv_def, ← integral_add hf₁ hf₂]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmem := Ioo_mem_nhds ht.1 ht.2
  rw [deriv_add (hd₁.differentiableAt hmem) (hd₂.differentiableAt hmem), smul_add]

/-- Subtractivity of `scaleCaputoDeriv` on differentiable scale-Caputo integrable functions. -/
theorem scaleCaputoDeriv_sub {α a x : ℝ} {g : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hd₁ : DifferentiableOn ℝ f₁ (Ioo a x)) (hd₂ : DifferentiableOn ℝ f₂ (Ioo a x))
    (hf₁ : ScaleCaputoIntegrable α a g f₁ x) (hf₂ : ScaleCaputoIntegrable α a g f₂ x) :
    scaleCaputoDeriv α a g (f₁ - f₂) x =
      scaleCaputoDeriv α a g f₁ x - scaleCaputoDeriv α a g f₂ x := by
  rw [scaleCaputoDeriv_def, scaleCaputoDeriv_def, scaleCaputoDeriv_def, ← integral_sub hf₁ hf₂]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmem := Ioo_mem_nhds ht.1 ht.2
  rw [deriv_sub (hd₁.differentiableAt hmem) (hd₂.differentiableAt hmem), smul_sub]

/-- At $g = \mathrm{id}$, `ScaleRiemannLiouvilleIntegrable` reduces to
`RiemannLiouvilleIntegrable`. -/
theorem scaleRiemannLiouvilleIntegrable_id_iff {α a : ℝ} {f : ℝ → E} {x : ℝ} :
    ScaleRiemannLiouvilleIntegrable α a id f x ↔ RiemannLiouvilleIntegrable α a f x :=
  psiRiemannLiouvilleIntegrable_id

@[simp, grind =] theorem scaleRiemannLiouvilleIntegral_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    scaleRiemannLiouvilleIntegral α a id f x = riemannLiouvilleIntegral α a f x :=
  psiRiemannLiouvilleIntegral_id α a f x

/-- At $g = \mathrm{id}$, `ScaleCaputoIntegrable` reduces to
`RiemannLiouvilleIntegrable (1 - α) a (deriv f) x`. -/
theorem scaleCaputoIntegrable_id_iff {α a : ℝ} {f : ℝ → E} {x : ℝ} :
    ScaleCaputoIntegrable α a id f x ↔ RiemannLiouvilleIntegrable (1 - α) a (deriv f) x := by
  rw [scaleCaputoIntegrable_iff, riemannLiouvilleIntegrable_iff]
  simp [show (1 : ℝ) - α - 1 = -α by ring]

@[simp, grind =] theorem scaleCaputoDeriv_id (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    scaleCaputoDeriv α a id f x = caputoDeriv α a f x := by
  rw [scaleCaputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def]
  simp [show (1 : ℝ) - α - 1 = -α by ring]

/-- Local congruence of `ScaleRiemannLiouvilleIntegrable` when scales agree on $[a, x]$ and
integrands agree on $(a, x)$. -/
theorem scaleRiemannLiouvilleIntegrable_congr {α a x : ℝ} {g₁ g₂ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hg : EqOn g₁ g₂ (Icc a x)) (hf : EqOn f₁ f₂ (Ioo a x)) :
    ScaleRiemannLiouvilleIntegrable α a g₁ f₁ x ↔
      ScaleRiemannLiouvilleIntegrable α a g₂ f₂ x :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegrable_congr_scale hg hf

/-- Local congruence of `scaleRiemannLiouvilleIntegral` when scales agree on $[a, x]$ and
integrands agree on $(a, x)$. -/
theorem scaleRiemannLiouvilleIntegral_congr {α a x : ℝ} {g₁ g₂ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hg : EqOn g₁ g₂ (Icc a x)) (hf : EqOn f₁ f₂ (Ioo a x)) :
    scaleRiemannLiouvilleIntegral α a g₁ f₁ x = scaleRiemannLiouvilleIntegral α a g₂ f₂ x :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_congr_scale hg hf

/-- Local congruence of `ScaleCaputoIntegrable` when scales agree on $[a, x]$ and functions agree
on $(a, x)$. -/
theorem scaleCaputoIntegrable_congr {α a x : ℝ} {g₁ g₂ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hg : EqOn g₁ g₂ (Icc a x)) (hf : EqOn f₁ f₂ (Ioo a x)) :
    ScaleCaputoIntegrable α a g₁ f₁ x ↔ ScaleCaputoIntegrable α a g₂ f₂ x := by
  rcases le_or_gt x a with hle | hax
  · exact iff_of_true (scaleCaputoIntegrable_of_le hle _ _) (scaleCaputoIntegrable_of_le hle _ _)
  · rw [scaleCaputoIntegrable_iff, scaleCaputoIntegrable_iff]
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    rw [hg ⟨hax.le, le_rfl⟩, hg (Ioo_subset_Icc_self ht), hf.deriv isOpen_Ioo ht]

/-- Local congruence of `scaleCaputoDeriv` when scales agree on $[a, x]$ and functions agree on
$(a, x)$. -/
theorem scaleCaputoDeriv_congr {α a x : ℝ} {g₁ g₂ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hg : EqOn g₁ g₂ (Icc a x)) (hf : EqOn f₁ f₂ (Ioo a x)) :
    scaleCaputoDeriv α a g₁ f₁ x = scaleCaputoDeriv α a g₂ f₂ x := by
  rcases le_or_gt x a with hle | hax
  · rw [scaleCaputoDeriv_of_le hle, scaleCaputoDeriv_of_le hle]
  · rw [scaleCaputoDeriv_def, scaleCaputoDeriv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hg ⟨hax.le, le_rfl⟩, hg (Ioo_subset_Icc_self ht), hf.deriv isOpen_Ioo ht]

end NormedDefs

/-! ### Part 2: Change-of-Variables & Scale-Conjugation Calculus -/

section ScaleConjugation

private lemma strictMonoOn_Icc_of_deriv_pos {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_pos : ∀ t ∈ Ioo a b, 0 < deriv g t) :
    StrictMonoOn g (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hg_cont (by rwa [interior_Icc])

private lemma image_Ioo_eq_of_deriv_pos {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_pos : ∀ t ∈ Ioo a b, 0 < deriv g t) :
    g '' Ioo a b = Ioo (g a) (g b) :=
  hg_cont.image_Ioo_of_strictMonoOn hab (strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos)

private lemma exists_orderIso_eqOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_mono : StrictMonoOn g (Icc a b)) :
    ∃ e : ℝ ≃o ℝ, EqOn (e : ℝ → ℝ) g (Icc a b) := by
  let G : ℝ → ℝ := fun t ↦ if t < a then g a + (t - a) else if b < t then g b + (t - b) else g t
  have hEq : EqOn G g (Icc a b) := fun t ht ↦ by simp [G, not_lt.mpr ht.1, not_lt.mpr ht.2]
  have hfab : g a ≤ g b := hg_mono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hmono : StrictMono G := fun x y hxy ↦ by
    by_cases hxa : x < a <;> by_cases hya : y < a <;> by_cases hxb : b < x <;> by_cases hyb : b < y
    all_goals simp only [G, hxa, hya, hxb, hyb, ↓reduceIte]
    all_goals try linarith
    · linarith [hg_mono.monotoneOn ⟨le_rfl, hab⟩ ⟨not_lt.mp hya, not_lt.mp hyb⟩ (not_lt.mp hya)]
    · linarith [hg_mono.monotoneOn ⟨not_lt.mp hxa, not_lt.mp hxb⟩ ⟨hab, le_rfl⟩ (not_lt.mp hxb)]
    · exact hg_mono ⟨not_lt.mp hxa, not_lt.mp hxb⟩ ⟨not_lt.mp hya, not_lt.mp hyb⟩ hxy
  have hsurj : Function.Surjective G := fun y ↦ by
    rcases lt_or_ge y (g a) with hlt | hge
    · exact ⟨a + (y - g a), by simp [G, show a + (y - g a) < a by linarith]⟩
    · rcases lt_or_ge (g b) y with hgt | hle
      · exact ⟨b + (y - g b), by simp [G, show ¬ b + (y - g b) < a by linarith, hgt]⟩
      · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab hg_cont ⟨hge, hle⟩
        exact ⟨t, hEq ht⟩
  exact ⟨hmono.orderIsoOfSurjective G hsurj, hEq⟩

section NormedConjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-dimensional Jacobian change-of-variables equivalence for
`ScaleRiemannLiouvilleIntegrable`. -/
theorem scaleRiemannLiouvilleIntegrable_comp_iff {α a x : ℝ} {g : ℝ → ℝ} {F : ℝ → E}
    (hab : a ≤ x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) :
    ScaleRiemannLiouvilleIntegrable α a g (F ∘ g) x ↔
      RiemannLiouvilleIntegrable α (g a) F (g x) :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegrable_comp_iff hab hg_cont hg_diff hg_pos

/-- **Scale-conjugation theorem for Riemann–Liouville fractional integrals**: for $a \le x$ and an
admissible scale $g$ on $[a, x]$,
$(I_{a^+}^{\alpha, g}(F \circ g))(x) = (I_{g(a)^+}^\alpha F)(g(x))$. -/
theorem scaleRiemannLiouvilleIntegral_comp {α a x : ℝ} {g : ℝ → ℝ} {F : ℝ → E}
    (hab : a ≤ x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) :
    scaleRiemannLiouvilleIntegral α a g (F ∘ g) x =
      riemannLiouvilleIntegral α (g a) F (g x) :=
  PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_comp hab hg_cont hg_diff hg_pos

private lemma scaleCaputo_integrand_comp_eq {α a x t : ℝ} {g : ℝ → ℝ} {F : ℝ → E}
    (hab : a ≤ x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ s ∈ Ioo a x, 0 < deriv g s)
    (hF : DifferentiableOn ℝ F (Ioo (g a) (g x))) (ht : t ∈ Ioo a x) :
    ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) • deriv (F ∘ g) t =
      (deriv g t * (g x - g t) ^ (1 - α - 1) / Real.Gamma (1 - α)) • (deriv F ∘ g) t := by
  have hgt : g t ∈ Ioo (g a) (g x) :=
    image_Ioo_eq_of_deriv_pos hab hg_cont hg_pos ▸ mem_image_of_mem g ht
  have hdF := (hF.differentiableAt (Ioo_mem_nhds hgt.1 hgt.2)).hasDerivAt
  have hdg := (hg_diff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  rw [(hdF.scomp t hdg).deriv, smul_smul, Function.comp_apply,
    show (1 : ℝ) - α - 1 = -α by ring, div_mul_eq_mul_div, mul_comm ((g x - g t) ^ (-α))]

/-- One-dimensional Jacobian change-of-variables equivalence for `ScaleCaputoIntegrable` on
compositions $F \circ g$ when $F$ is differentiable on $(g(a), g(x))$. -/
theorem scaleCaputoIntegrable_comp_iff {α a x : ℝ} {g : ℝ → ℝ} {F : ℝ → E}
    (hab : a ≤ x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t)
    (hF : DifferentiableOn ℝ F (Ioo (g a) (g x))) :
    ScaleCaputoIntegrable α a g (F ∘ g) x ↔
      RiemannLiouvilleIntegrable (1 - α) (g a) (deriv F) (g x) := by
  rw [← scaleRiemannLiouvilleIntegrable_comp_iff hab hg_cont hg_diff hg_pos,
    scaleCaputoIntegrable_iff, scaleRiemannLiouvilleIntegrable_iff]
  exact integrableOn_congr_fun
    (fun _ ht ↦ scaleCaputo_integrand_comp_eq hab hg_cont hg_diff hg_pos hF ht) measurableSet_Ioo

/-- **Scale-conjugation theorem for Caputo fractional derivatives**: for $a \le x$, an admissible
scale $g$ on $[a, x]$, and $F : \mathbb{R} \to E$ differentiable on $(g(a), g(x))$,
$({}^C D_{a^+}^{\alpha, g}(F \circ g))(x) = ({}^C D_{g(a)^+}^\alpha F)(g(x))$. -/
theorem scaleCaputoDeriv_comp {α a x : ℝ} {g : ℝ → ℝ} {F : ℝ → E}
    (hab : a ≤ x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t)
    (hF : DifferentiableOn ℝ F (Ioo (g a) (g x))) :
    scaleCaputoDeriv α a g (F ∘ g) x = caputoDeriv α (g a) F (g x) := by
  rw [caputoDeriv_def, ← scaleRiemannLiouvilleIntegral_comp hab hg_cont hg_diff hg_pos,
    scaleCaputoDeriv_def, scaleRiemannLiouvilleIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo
    fun _ ht ↦ scaleCaputo_integrand_comp_eq hab hg_cont hg_diff hg_pos hF ht

/-- For $\alpha > 0$ and an admissible scale $g$ on $[a, x]$, every function $f : \mathbb{R} \to E$
continuous on $[a, x]$ satisfies `ScaleRiemannLiouvilleIntegrable α a g f x`. -/
theorem ContinuousOn.scaleRiemannLiouvilleIntegrable {α a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn f (Icc a x)) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) :
    ScaleRiemannLiouvilleIntegrable α a g f x := by
  rcases le_or_gt x a with hle | hax
  · exact scaleRiemannLiouvilleIntegrable_of_le hle g f
  · obtain ⟨e, he⟩ :=
      exists_orderIso_eqOn_Icc hax.le hg_cont (strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos)
    have hmaps : MapsTo e.symm (Icc (g a) (g x)) (Icc a x) := fun u hu ↦ by
      rw [← he ⟨le_rfl, hax.le⟩, ← he ⟨hax.le, le_rfl⟩] at hu
      exact ⟨e.le_symm_apply.mpr hu.1, e.symm_apply_le.mpr hu.2⟩
    have hEq : EqOn ((f ∘ e.symm) ∘ g) f (Ioo a x) := fun t ht ↦ by
      simp only [Function.comp_apply, ← he (Ioo_subset_Icc_self ht), OrderIso.symm_apply_apply]
    rw [← scaleRiemannLiouvilleIntegrable_congr (eqOn_refl g _) hEq,
      scaleRiemannLiouvilleIntegrable_comp_iff hax.le hg_cont hg_diff hg_pos]
    exact ContinuousOn.riemannLiouvilleIntegrable hα (hf.comp e.symm.continuous.continuousOn hmaps)

end NormedConjugation

section BanachConjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Euler Beta power rule for `scaleRiemannLiouvilleIntegral` on a real Banach space $E$. -/
theorem scaleRiemannLiouvilleIntegral_sub_rpow {α β a x : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) (v : E) :
    scaleRiemannLiouvilleIntegral α a g (fun t ↦ (g t - g a) ^ β • v) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (g x - g a) ^ (α + β)) • v := by
  have hg_lt : g a < g x :=
    strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax
  change scaleRiemannLiouvilleIntegral α a g ((fun u ↦ (u - g a) ^ β • v) ∘ g) x = _
  rw [scaleRiemannLiouvilleIntegral_comp hax.le hg_cont hg_diff hg_pos,
    riemannLiouvilleIntegral_def]
  have hcongr : (∫ u in Ioo (g a) (g x),
        ((g x - u) ^ (α - 1) / Real.Gamma α) • ((u - g a) ^ β • v)) =
      ∫ u in Ioo (g a) (g x), (((g x - u) ^ (α - 1) / Real.Gamma α) • (u - g a) ^ β) • v :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_smul, smul_eq_mul]
  rw [hcongr, integral_smul_const, ← riemannLiouvilleIntegral_def (E := ℝ),
    riemannLiouvilleIntegral_sub_rpow hα hβ hg_lt]

/-- Power rule for `scaleCaputoDeriv` on a real Banach space $E$. -/
theorem scaleCaputoDeriv_sub_rpow {α β a x : ℝ} {g : ℝ → ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hax : a < x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) (v : E) :
    scaleCaputoDeriv α a g (fun t ↦ (g t - g a) ^ β • v) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (g x - g a) ^ (β - α)) • v := by
  have hg_lt : g a < g x :=
    strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax
  let F : ℝ → E := fun u ↦ (u - g a) ^ β • v
  have hF_diff : DifferentiableOn ℝ F (Ioo (g a) (g x)) := fun u hu ↦
    (((differentiableAt_id.sub_const (g a)).rpow_const
      (Or.inl (sub_pos.mpr hu.1).ne')).smul_const v).differentiableWithinAt
  change scaleCaputoDeriv α a g (F ∘ g) x = _
  rw [scaleCaputoDeriv_comp hax.le hg_cont hg_diff hg_pos hF_diff, caputoDeriv_def,
    riemannLiouvilleIntegral_def]
  have hcongr : (∫ u in Ioo (g a) (g x),
        ((g x - u) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv F u) =
      ∫ u in Ioo (g a) (g x),
        (((g x - u) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
          deriv (fun w : ℝ ↦ (w - g a) ^ β) u) • v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hd : HasDerivAt (fun w : ℝ ↦ (w - g a) ^ β) (1 * β * (u - g a) ^ (β - 1)) u :=
      ((hasDerivAt_id u).sub_const (g a)).rpow_const (Or.inl (sub_pos.mpr hu.1).ne')
    rw [(hd.smul_const v).deriv, hd.deriv, smul_smul, smul_eq_mul]
  rw [hcongr, integral_smul_const, ← riemannLiouvilleIntegral_def (E := ℝ),
    ← caputoDeriv_def (E := ℝ), caputoDeriv_sub_rpow hα1 hβ hg_lt]

/-- **Scale-function Riemann–Liouville fractional semigroup theorem** on a real Banach space $E$. -/
theorem scaleRiemannLiouvilleIntegral_scaleRiemannLiouvilleIntegral
    {α β a b x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg_pos : ∀ t ∈ Ioo a b, 0 < deriv g t) (hx : x ∈ Icc a b) :
    scaleRiemannLiouvilleIntegral α a g (scaleRiemannLiouvilleIntegral β a g f) x =
      scaleRiemannLiouvilleIntegral (α + β) a g f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hab : a ≤ b := hx.1.trans hx.2
    have hg_mono := strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos
    obtain ⟨e, he⟩ := exists_orderIso_eqOn_Icc hab hg_cont hg_mono
    let F : ℝ → E := f ∘ e.symm
    have hmaps : MapsTo e.symm (Icc (g a) (g b)) (Icc a b) := fun u hu ↦ by
      rw [← he ⟨le_rfl, hab⟩, ← he ⟨hab, le_rfl⟩] at hu
      exact ⟨e.le_symm_apply.mpr hu.1, e.symm_apply_le.mpr hu.2⟩
    have hF_cont : ContinuousOn F (Icc (g a) (g b)) := hf.comp e.symm.continuous.continuousOn hmaps
    have hFg : EqOn (F ∘ g) f (Icc a b) := fun t ht ↦ by
      simp only [F, Function.comp_apply, ← he ht, OrderIso.symm_apply_apply]
    have hinner : EqOn (scaleRiemannLiouvilleIntegral β a g f)
        (riemannLiouvilleIntegral β (g a) F ∘ g) (Ioo a x) := fun t ht ↦ by
      have ht_ab : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.le.trans hx.2)
      have ht_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right (ht.2.le.trans hx.2)
      rw [← scaleRiemannLiouvilleIntegral_congr (eqOn_refl g _)
          (hFg.mono (Ioo_subset_Icc_self.trans ht_ab)),
        scaleRiemannLiouvilleIntegral_comp ht.1.le (hg_cont.mono ht_ab) (hg_diff.mono ht_oo)
          (fun s hs ↦ hg_pos s (ht_oo hs)), Function.comp_apply]
    have hg_ax := hg_cont.mono (Icc_subset_Icc_right hx.2)
    have hgd_ax := hg_diff.mono (Ioo_subset_Ioo_right hx.2)
    have hgp_ax : ∀ t ∈ Ioo a x, 0 < deriv g t := fun t ht ↦
      hg_pos t (Ioo_subset_Ioo_right hx.2 ht)
    have hgx : g x ∈ Icc (g a) (g b) :=
      ⟨hg_mono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1, hg_mono.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩
    rw [scaleRiemannLiouvilleIntegral_congr (eqOn_refl g _) hinner,
      scaleRiemannLiouvilleIntegral_comp hx.1 hg_ax hgd_ax hgp_ax,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hF_cont hgx,
      ← scaleRiemannLiouvilleIntegral_comp hx.1 hg_ax hgd_ax hgp_ax,
      scaleRiemannLiouvilleIntegral_congr (eqOn_refl g _)
        (hFg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))]

/-- **Scale-Caputo Volterra right-inverse theorem**: on a real Banach space $E$, for
$0 < \alpha < 1$, $f \in C^1([a, b]; E)$, $g'$ continuous and strictly positive on $[a, b]$, and
$x \in [a, b]$, $(I_{a^+}^{\alpha, g}({}^C D_{a^+}^{\alpha, g} f))(x) = f(x) - f(a)$. -/
theorem scaleRiemannLiouvilleIntegral_scaleCaputoDeriv
    {α a b x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hg : ContinuousOn (deriv g) (Icc a b)) (hg_pos : ∀ t ∈ Icc a b, 0 < deriv g t)
    (hx : x ∈ Icc a b) :
    scaleRiemannLiouvilleIntegral α a g (scaleCaputoDeriv α a g f) x = f x - f a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hab : a < b := hax.trans_le hx.2
    have hg_diff_at : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t := fun t ht ↦
      of_not_not fun hnd ↦ (hg_pos t ht).ne' (deriv_zero_of_not_differentiableAt hnd)
    have hg_scale : PaperLib.MeasureTheory.IsPsiScale g a b :=
      PaperLib.MeasureTheory.IsPsiScale.of_hasDerivAt hab hg_diff_at hg hg_pos
    rw [scaleRiemannLiouvilleIntegral_congr (eqOn_refl g _) fun t ht ↦
      scaleCaputoDeriv_eq_psiCaputoDeriv hα0 hα1 fun s hs ↦
        (hg_pos s ⟨hs.1.le, (hs.2.trans (ht.2.trans_le hx.2)).le⟩).ne']
    exact psiRiemannLiouvilleIntegral_psiCaputoDeriv hα0 hα1.le hab
      (IsIncreasingC1On.of_isPsiScale hg_scale) hf hx

/-- **Order-$1$ scale-Caputo limit theorem**: on a real Banach space $E$, for $a < x$, $f'$
continuous on $[a, x]$, and $g'$ continuous and strictly positive on $[a, x]$,
$\lim_{\gamma \to 1^-} ({}^C D_{a^+}^{\gamma, g} f)(x) = g'(x)^{-1} \cdot f'(x)$. -/
theorem tendsto_scaleCaputoDeriv_nhdsLT_one {a x : ℝ} {g : ℝ → ℝ} {f : ℝ → E}
    (hax : a < x) (hf : ContinuousOn (deriv f) (Icc a x))
    (hg : ContinuousOn (deriv g) (Icc a x)) (hg_pos : ∀ t ∈ Icc a x, 0 < deriv g t) :
    Tendsto (fun γ ↦ scaleCaputoDeriv γ a g f x) (𝓝[<] (1 : ℝ))
      (𝓝 ((deriv g x)⁻¹ • deriv f x)) := by
  have hg_diff_at : ∀ t ∈ Icc a x, DifferentiableAt ℝ g t := fun t ht ↦
    of_not_not fun hnd ↦ (hg_pos t ht).ne' (deriv_zero_of_not_differentiableAt hnd)
  have hg_scale : PaperLib.MeasureTheory.IsPsiScale g a x :=
    PaperLib.MeasureTheory.IsPsiScale.of_hasDerivAt hax hg_diff_at hg hg_pos
  have hΨ_cont : ContinuousOn (psiDeriv g f ∘ PaperLib.MeasureTheory.IsPsiScale.invFun g a x)
      (Icc (g a) (g x)) :=
    ((hg.inv₀ fun t ht ↦ (hg_pos t ht).ne').smul hf).comp hg_scale.continuousOn_invFun
      fun _ hu ↦ hg_scale.invFun_mem_Icc hu
  have hsub : Tendsto (fun γ : ℝ ↦ (1 : ℝ) - γ) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [sub_self] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 1))).mono_left
          nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < 1); exact sub_pos.mpr hγ⟩
  have hlim := (tendsto_riemannLiouvilleIntegral_nhdsGT_zero hg_scale.map_lt hΨ_cont).comp hsub
  have hx_val : (psiDeriv g f ∘ PaperLib.MeasureTheory.IsPsiScale.invFun g a x) (g x) =
      (deriv g x)⁻¹ • deriv f x := by
    simp [psiDeriv_def, hg_scale.invFun_right]
  rw [hx_val] at hlim
  refine hlim.congr fun γ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun
      hg_scale (right_mem_Icc.mpr hax.le),
    scaleCaputoDeriv_eq_psiCaputoDerivOrder fun t ht ↦ (hg_pos t (Ioo_subset_Icc_self ht)).ne',
    psiCaputoDerivOrder_def, iteratedPsiDeriv_one, Nat.cast_one]

end BanachConjugation

/-! ### Concrete Benchmarks and Hypothesis-Sharpness Witnesses -/

/-- Explicit Erdelyi–Kober quadratic-scale benchmark at $\alpha = 1 / 2$: for $x > 0$,
$({}^C D_{0^+}^{1/2, t^2}(t \mapsto t^2))(x) = \frac{2 x}{\sqrt{\pi}}$. -/
theorem scaleCaputoDeriv_half_sq_sq {x : ℝ} (hx : 0 < x) :
    scaleCaputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t ^ 2) x =
      2 * x / Real.sqrt π := by
  have hcongr : scaleCaputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t ^ 2) x =
      scaleCaputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2)
        (fun t : ℝ ↦ ((t ^ 2 - (0 : ℝ) ^ 2) ^ (1 : ℝ)) • (1 : ℝ)) x :=
    scaleCaputoDeriv_congr (eqOn_refl _ _) fun _ _ ↦ by simp
  have hg_pos : ∀ t ∈ Ioo 0 x, 0 < deriv (fun s : ℝ ↦ s ^ 2) t := fun t ht ↦ by
    have hd : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp
    rw [hd]; linarith [ht.1]
  rw [hcongr, scaleCaputoDeriv_sub_rpow (by norm_num) one_pos hx (continuous_pow 2).continuousOn
    (differentiable_pow 2).differentiableOn hg_pos (1 : ℝ)]
  have hG2 : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG32 : Real.Gamma (1 + 1 - 1 / 2) = (1 / 2) * Real.sqrt π := by
    rw [show (1 : ℝ) + 1 - 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hrpow : (x ^ 2 - (0 : ℝ) ^ 2) ^ ((1 : ℝ) - 1 / 2) = x := by
    rw [zero_pow two_ne_zero, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  rw [hG2, hG32, hrpow, smul_eq_mul, mul_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Sharpness of the orientation condition $g' > 0$ in `scaleCaputoDeriv_comp` for $g(t) = -t$. -/
theorem scaleCaputoDeriv_comp_neg_id_ne :
    scaleCaputoDeriv 0 0 (fun t : ℝ ↦ -t) (id ∘ fun t : ℝ ↦ -t) 1 ≠
      caputoDeriv 0 ((fun t : ℝ ↦ -t) 0) (id : ℝ → ℝ) ((fun t : ℝ ↦ -t) 1) := by
  have hlhs : scaleCaputoDeriv 0 0 (fun t : ℝ ↦ -t) (id ∘ fun t : ℝ ↦ -t) 1 = -1 := by
    rw [scaleCaputoDeriv_def]
    have hcongr : (∫ t in Ioo (0 : ℝ) 1,
          (((-1 - -t) ^ (-(0 : ℝ)) / Real.Gamma (1 - 0)) •
            deriv (id ∘ fun s : ℝ ↦ -s) t)) = ∫ _ in Ioo (0 : ℝ) 1, (-1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hd : HasDerivAt (id ∘ fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      rw [hd.deriv, neg_zero, Real.rpow_zero, sub_zero, Real.Gamma_one, div_one, one_smul]
    rw [hcongr, setIntegral_const, Real.volume_real_Ioo]; norm_num
  have hrhs : caputoDeriv 0 ((fun t : ℝ ↦ -t) 0) (id : ℝ → ℝ) ((fun t : ℝ ↦ -t) 1) = 0 := by
    rw [caputoDeriv_def]; exact riemannLiouvilleIntegral_of_le (by norm_num) _
  rw [hlhs, hrhs]; norm_num

/-- Sharpness of $g' > 0$ in `scaleRiemannLiouvilleIntegral_scaleCaputoDeriv` for $g \equiv 0$. -/
theorem scaleRiemannLiouvilleIntegral_scaleCaputoDeriv_const_zero_ne :
    scaleRiemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ 0)
        (scaleCaputoDeriv (1 / 2) 0 (fun _ : ℝ ↦ 0) (id : ℝ → ℝ)) 1 ≠
      (id : ℝ → ℝ) 1 - (id : ℝ → ℝ) 0 := by
  have hlhs : scaleRiemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ 0)
      (scaleCaputoDeriv (1 / 2) 0 (fun _ : ℝ ↦ 0) (id : ℝ → ℝ)) 1 = 0 := by
    rw [scaleRiemannLiouvilleIntegral_def]; simp [deriv_const]
  rw [hlhs, id_eq, id_eq, sub_zero]; exact zero_ne_one

end ScaleConjugation

end MeasureTheory

/-! ### Part 3: Negative-Argument Mittag-Leffler Derivatives & Scale-Caputo Eigenfunction -/

namespace Real

/-- Derivative of $y \mapsto E_\alpha(-y)$ on all of $\mathbb{R}$ for $\alpha > 0$:
$\frac{\mathrm{d}}{\mathrm{d}y} E_\alpha(-y) = -\alpha^{-1} E_{\alpha, \alpha}(-x)$. -/
theorem hasDerivAt_mittagLefflerOne_neg {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.mittagLefflerOne α (-y))
      (-(α⁻¹ * Real.mittagLeffler α α (-x))) x := by
  have hd_pos : HasDerivAt (Real.mittagLefflerOne α) (α⁻¹ * Real.mittagLeffler α α (-x)) (-x) := by
    have hfun : Real.mittagLefflerOne α = Real.prabhakar α 1 1 := by
      ext z; rw [Real.mittagLefflerOne_def, Real.prabhakar_one_gamma]
    rw [hfun]; refine (Real.hasDerivAt_prabhakar hα 1 1 (-x)).congr_deriv ?_
    rw [one_mul, one_add_one_eq_two]
    rcases eq_or_ne (-x) 0 with hx0 | hx0
    · rw [hx0, Real.prabhakar_zero, Real.mittagLeffler_zero, Real.Gamma_add_one hα.ne', mul_inv]
    · have hrec := Real.sub_one_mul_prabhakar_add hα 1 1 (-x)
      rw [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two,
        Real.prabhakar_one_gamma] at hrec
      have hshift := Real.mul_mittagLeffler_add_left hα 0 (-x)
      rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at hshift
      have hcanc : α * Real.prabhakar α (α + 1) 2 (-x) = Real.mittagLeffler α α (-x) :=
        mul_left_cancel₀ hx0 (by linear_combination hrec.trans hshift.symm)
      rw [← hcanc, inv_mul_cancel_left₀ hα.ne']
  exact (hd_pos.comp x (hasDerivAt_id x).neg).congr_deriv (by ring)

/-- Scaled negative-argument derivative identity
$-\alpha\,\frac{\mathrm{d}}{\mathrm{d}x} E_\alpha(-x) = E_{\alpha, \alpha}(-x)$ for $\alpha > 0$. -/
theorem neg_mul_deriv_mittagLefflerOne_neg {α : ℝ} (hα : 0 < α) (x : ℝ) :
    -α * deriv (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) x = Real.mittagLeffler α α (-x) := by
  rw [(hasDerivAt_mittagLefflerOne_neg hα x).deriv, neg_mul_neg, mul_inv_cancel_left₀ hα.ne']

/-- Chain-rule derivative of $s \mapsto E_\alpha(-c\,g(s)^\alpha)$ at $t$ when $\alpha > 0$ and
$g(t) > 0$. -/
theorem hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp {α g' t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (c : ℝ) (hgt : 0 < g t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α (-(c * g s ^ α)))
      (-(c * g' * g t ^ (α - 1) * Real.mittagLeffler α α (-(c * g t ^ α)))) t := by
  have hd_in : HasDerivAt (fun s : ℝ ↦ c * g s ^ α) (c * (g' * α * g t ^ (α - 1))) t :=
    (hg.rpow_const (Or.inl hgt.ne')).const_mul c
  refine ((hasDerivAt_mittagLefflerOne_neg hα (c * g t ^ α)).comp t hd_in).congr_deriv ?_
  calc -(α⁻¹ * Real.mittagLeffler α α (-(c * g t ^ α))) * (c * (g' * α * g t ^ (α - 1)))
      = -(α⁻¹ * α) * (c * g' * g t ^ (α - 1) * Real.mittagLeffler α α (-(c * g t ^ α))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hα.ne', neg_one_mul]

end Real

namespace MeasureTheory

section MittagLefflerEigenfunction

private lemma hasDerivAt_mittagLefflerOne_sub_rpow_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α μ c u : ℝ} (hα : 0 < α) (v : E) (hu : c < u) :
    HasDerivAt (fun w : ℝ ↦ Real.mittagLefflerOne α (μ * (w - c) ^ α) • v)
      ((μ * (u - c) ^ (α - 1) * Real.mittagLeffler α α (μ * (u - c) ^ α)) • v) u := by
  have h1 := Real.hasDerivAt_mittagLefflerOne_mul_rpow (α := α) (t := u - c) hα μ (sub_pos.mpr hu)
  have h2 : HasDerivAt (fun w : ℝ ↦ w - c) 1 u := (hasDerivAt_id' u).sub_const c
  exact ((HasDerivAt.comp u h1 h2).congr_deriv (mul_one _)).smul_const v

private lemma integrableOn_betaKernel_mittagLeffler {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ (1 - s) ^ (1 - α - 1) * s ^ (α - 1) * Real.mittagLeffler α α (w * s ^ α))
      (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ ((1 - α) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα0, sub_pos.mpr hα1⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.mittagLeffler α α (w * s ^ α)) (Icc 0 1) :=
    (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (1 - s) ^ (1 - α - 1) * s ^ (α - 1) * Real.mittagLeffler α α (w * s ^ α))
      (volume.restrict (Ioo 0 1)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
      (hcont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine (hbase.const_mul (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  calc (1 - s) ^ (1 - α - 1) * s ^ (α - 1) * ‖Real.mittagLeffler α α (w * s ^ α)‖
      ≤ (1 - s) ^ (1 - α - 1) * s ^ (α - 1) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    _ = max M 0 * (s ^ (α - 1) * (1 - s) ^ ((1 - α) - 1)) := by ring

private lemma ml_eigen_scalar_eq {α μ L s : ℝ} (hL : 0 < L) (hs : s ∈ Ioo (0 : ℝ) 1) :
    L * ((L * (1 - s)) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        (μ * (L * s) ^ (α - 1) * Real.mittagLeffler α α (μ * (L * s) ^ α)) =
      μ * (Real.Gamma (1 - α))⁻¹ * ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) *
        Real.mittagLeffler α α ((μ * L ^ α) * s ^ α)) := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  rw [Real.mul_rpow hL.le hs1.le, Real.mul_rpow hL.le hs.1.le, Real.mul_rpow hL.le hs.1.le,
    show μ * (L ^ α * s ^ α) = μ * L ^ α * s ^ α by ring, div_eq_mul_inv]
  have hpow : L * L ^ (1 - α - 1) * L ^ (α - 1) = 1 := by
    calc L * L ^ (1 - α - 1) * L ^ (α - 1)
        = L ^ (1 : ℝ) * (L ^ (1 - α - 1) * L ^ (α - 1)) := by rw [Real.rpow_one, mul_assoc]
      _ = L ^ ((1 : ℝ) + ((1 - α - 1) + (α - 1))) := by rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      _ = 1 := by rw [show (1 : ℝ) + ((1 - α - 1) + (α - 1)) = 0 by ring, Real.rpow_zero]
  calc L * (L ^ (1 - α - 1) * (1 - s) ^ (1 - α - 1) * (Real.Gamma (1 - α))⁻¹) *
          (μ * (L ^ (α - 1) * s ^ (α - 1)) * Real.mittagLeffler α α (μ * L ^ α * s ^ α))
      = (L * L ^ (1 - α - 1) * L ^ (α - 1)) *
          (μ * (Real.Gamma (1 - α))⁻¹ * ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) *
            Real.mittagLeffler α α (μ * L ^ α * s ^ α))) := by ring
    _ = _ := by rw [hpow, one_mul]

private lemma ml_eigen_rescaled_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α μ c d s : ℝ} (hα0 : 0 < α) (v : E) (hcd : c < d) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |d - c| • (((d - (c + (d - c) * s)) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        deriv (fun w : ℝ ↦ Real.mittagLefflerOne α (μ * (w - c) ^ α) • v) (c + (d - c) * s)) =
      (μ * (Real.Gamma (1 - α))⁻¹ * ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) *
        Real.mittagLeffler α α ((μ * (d - c) ^ α) * s ^ α))) • v := by
  have hL : 0 < d - c := sub_pos.mpr hcd
  have hφs : c < c + (d - c) * s := by linarith [mul_pos hL hs.1]
  rw [(hasDerivAt_mittagLefflerOne_sub_rpow_smul (μ := μ) hα0 v hφs).deriv, abs_of_pos hL,
    smul_smul, smul_smul, show d - (c + (d - c) * s) = (d - c) * (1 - s) by ring,
    show c + (d - c) * s - c = (d - c) * s by ring, ml_eigen_scalar_eq hL hs]

private lemma image_Ioo_linear_rescale {c d : ℝ} (hcd : c < d) :
    (fun s : ℝ ↦ c + (d - c) * s) '' Ioo (0 : ℝ) 1 = Ioo c d ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ c + (d - c) * s) (d - c) (Ioo 0 1) s) ∧
      InjOn (fun s : ℝ ↦ c + (d - c) * s) (Ioo 0 1) := by
  have hL : 0 < d - c := sub_pos.mpr hcd
  refine ⟨?_, fun s _ ↦ (((hasDerivAt_id s).const_mul (d - c)).const_add c
    |>.congr_deriv (mul_one _)).hasDerivWithinAt,
    fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ hL.ne' (by linarith)⟩
  refine ContinuousOn.image_Ioo_of_strictMonoOn zero_le_one (by fun_prop)
    (fun _ _ _ _ hs ↦ by nlinarith) |>.trans ?_
  simp

/-- For $0 < \alpha < 1$, $\mu \in \mathbb{R}$, $v \in E$, $a < x$, and an admissible scale $g$ on
$[a, x]$, $t \mapsto E_\alpha(\mu (g(t) - g(a))^\alpha) \cdot v$ is scale-Caputo integrable. -/
theorem scaleCaputoIntegrable_mittagLefflerOne_sub_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (μ : ℝ) (v : E)
    (hax : a < x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) :
    ScaleCaputoIntegrable α a g (fun t ↦ Real.mittagLefflerOne α (μ * (g t - g a) ^ α) • v) x := by
  let F : ℝ → E := fun u ↦ Real.mittagLefflerOne α (μ * (u - g a) ^ α) • v
  have hF_diff : DifferentiableOn ℝ F (Ioo (g a) (g x)) := fun u hu ↦
    (hasDerivAt_mittagLefflerOne_sub_rpow_smul hα0 v hu.1).differentiableAt.differentiableWithinAt
  have hg_lt : g a < g x :=
    strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax
  obtain ⟨hφ_img, hφ_der, hφ_inj⟩ := image_Ioo_linear_rescale hg_lt
  change ScaleCaputoIntegrable α a g (F ∘ g) x
  rw [scaleCaputoIntegrable_comp_iff hax.le hg_cont hg_diff hg_pos hF_diff,
    riemannLiouvilleIntegrable_iff, ← hφ_img,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_der hφ_inj]
  have hbase : IntegrableOn (fun s : ℝ ↦ (μ * (Real.Gamma (1 - α))⁻¹ *
      ((1 - s) ^ (1 - α - 1) * s ^ (α - 1) *
        Real.mittagLeffler α α ((μ * (g x - g a) ^ α) * s ^ α))) • v) (Ioo 0 1) :=
    ((integrableOn_betaKernel_mittagLeffler hα0 hα1 (μ * (g x - g a) ^ α)).const_mul
      (μ * (Real.Gamma (1 - α))⁻¹)).smul_const v
  exact IntegrableOn.congr_fun hbase
    (fun s hs ↦ (ml_eigen_rescaled_eq hα0 v hg_lt hs).symm) measurableSet_Ioo

/-- **Scale-Caputo Mittag-Leffler eigenfunction theorem**: on a real Banach space $E$, for
$0 < \alpha < 1$, $\mu \in \mathbb{R}$, $v \in E$, $a < x$, and an admissible scale $g$ on $[a, x]$,
$({}^C D_{a^+}^{\alpha, g}(t \mapsto E_\alpha(\mu (g(t) - g(a))^\alpha) \cdot v))(x) =
\mu \cdot (E_\alpha(\mu (g(x) - g(a))^\alpha) \cdot v)$. -/
theorem scaleCaputoDeriv_mittagLefflerOne_sub_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (μ : ℝ) (v : E)
    (hax : a < x) (hg_cont : ContinuousOn g (Icc a x))
    (hg_diff : DifferentiableOn ℝ g (Ioo a x)) (hg_pos : ∀ t ∈ Ioo a x, 0 < deriv g t) :
    scaleCaputoDeriv α a g (fun t ↦ Real.mittagLefflerOne α (μ * (g t - g a) ^ α) • v) x =
      μ • (Real.mittagLefflerOne α (μ * (g x - g a) ^ α) • v) := by
  let F : ℝ → E := fun u ↦ Real.mittagLefflerOne α (μ * (u - g a) ^ α) • v
  have hF_diff : DifferentiableOn ℝ F (Ioo (g a) (g x)) := fun u hu ↦
    (hasDerivAt_mittagLefflerOne_sub_rpow_smul hα0 v hu.1).differentiableAt.differentiableWithinAt
  have hg_lt : g a < g x :=
    strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax
  obtain ⟨hφ_img, hφ_der, hφ_inj⟩ := image_Ioo_linear_rescale hg_lt
  change scaleCaputoDeriv α a g (F ∘ g) x = _
  rw [scaleCaputoDeriv_comp hax.le hg_cont hg_diff hg_pos hF_diff, caputoDeriv_def,
    riemannLiouvilleIntegral_def, ← hφ_img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_der hφ_inj,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ml_eigen_rescaled_eq hα0 v hg_lt hs,
    integral_smul_const, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, mul_assoc,
    ← Real.mittagLeffler_eq_integral_beta hα0 hα1 (μ * (g x - g a) ^ α),
    ← Real.mittagLefflerOne_def, smul_smul]

/-- Origin-anchored ($a = 0$, $g(0) = 0$) integrability of the Mittag-Leffler eigenfunction
$t \mapsto E_\alpha(\mu g(t)^\alpha) \cdot v$ for $0 < \alpha < 1$ and $x > 0$. -/
theorem scaleCaputoIntegrable_mittagLefflerOne_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (μ : ℝ) (v : E)
    (hx : 0 < x) (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 x))
    (hg_diff : DifferentiableOn ℝ g (Ioo 0 x)) (hg_pos : ∀ t ∈ Ioo 0 x, 0 < deriv g t) :
    ScaleCaputoIntegrable α 0 g (fun t ↦ Real.mittagLefflerOne α (μ * g t ^ α) • v) x := by
  simpa only [hg0, sub_zero] using
    scaleCaputoIntegrable_mittagLefflerOne_sub_rpow hα0 hα1 μ v hx hg_cont hg_diff hg_pos

/-- Origin-anchored ($a = 0$, $g(0) = 0$) scale-Caputo Mittag-Leffler eigenfunction identity on a
real Banach space $E$ for $0 < \alpha < 1$ and $x > 0$. -/
theorem scaleCaputoDeriv_mittagLefflerOne_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (μ : ℝ) (v : E)
    (hx : 0 < x) (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 x))
    (hg_diff : DifferentiableOn ℝ g (Ioo 0 x)) (hg_pos : ∀ t ∈ Ioo 0 x, 0 < deriv g t) :
    scaleCaputoDeriv α 0 g (fun t ↦ Real.mittagLefflerOne α (μ * g t ^ α) • v) x =
      μ • (Real.mittagLefflerOne α (μ * g x ^ α) • v) := by
  simpa only [hg0, sub_zero] using
    scaleCaputoDeriv_mittagLefflerOne_sub_rpow hα0 hα1 μ v hx hg_cont hg_diff hg_pos

private lemma abs_deriv_mittagLefflerOne_neg_rpow_eq {α r x t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hx : 0 < x) (hg0 : g 0 = 0)
    (hg_cont : ContinuousOn g (Icc 0 x)) (hg_diff : DifferentiableOn ℝ g (Ioo 0 x))
    (hg_pos : ∀ s ∈ Ioo 0 x, 0 < deriv g s) (ht : t ∈ Ioo 0 x) :
    |deriv (fun s ↦ Real.mittagLefflerOne α (-(r * g s ^ α))) t| =
      -deriv (fun s ↦ Real.mittagLefflerOne α ((-r) * g s ^ α)) t := by
  have hgt : 0 < g t := by
    rw [← hg0]
    exact strictMonoOn_Icc_of_deriv_pos hg_cont hg_pos ⟨le_rfl, hx.le⟩ (Ioo_subset_Icc_self ht) ht.1
  have hdg := (hg_diff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  have hd := (Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 r hgt hdg).deriv
  have hfun : (fun s ↦ Real.mittagLefflerOne α ((-r) * g s ^ α)) =
      fun s ↦ Real.mittagLefflerOne α (-(r * g s ^ α)) := by ext s; rw [neg_mul]
  rw [hfun, hd, abs_neg, neg_neg, abs_of_nonneg]
  exact mul_nonneg (mul_nonneg (mul_nonneg hr (hg_pos t ht).le) (Real.rpow_nonneg hgt.le _))
    (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl (mul_nonneg hr (Real.rpow_nonneg hgt.le _))).le

/-- Integrability of the positive scale-Caputo kernel against
$|\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(-r\,g(t)^\alpha)|$ on $(0, x)$ for $0 < \alpha < 1$ and
$r \ge 0$. -/
theorem integrableOn_scaleCaputoKernel_abs_deriv_mittagLefflerOne_neg
    {α r x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hx : 0 < x)
    (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 x))
    (hg_diff : DifferentiableOn ℝ g (Ioo 0 x)) (hg_pos : ∀ t ∈ Ioo 0 x, 0 < deriv g t) :
    IntegrableOn (fun t ↦ ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) *
      |deriv (fun s ↦ Real.mittagLefflerOne α (-(r * g s ^ α))) t|) (Ioo 0 x) := by
  have hint := (scaleCaputoIntegrable_mittagLefflerOne_rpow (E := ℝ) hα0 hα1 (-r) 1 hx hg0
    hg_cont hg_diff hg_pos).neg
  rw [scaleCaputoIntegrable_iff] at hint
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  have hf : (-fun s : ℝ ↦ Real.mittagLefflerOne α (-r * g s ^ α) • (1 : ℝ)) =
      -(fun s : ℝ ↦ Real.mittagLefflerOne α ((-r) * g s ^ α)) := by ext s; simp
  rw [hf, deriv.neg, smul_eq_mul,
    abs_deriv_mittagLefflerOne_neg_rpow_eq hα0 hα1 hr hx hg0 hg_cont hg_diff hg_pos ht]

/-- Exact evaluation of the scale-Caputo kernel against
$|\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(-r\,g(t)^\alpha)|$ on $(0, x)$ for $0 < \alpha < 1$ and
$r \ge 0$. -/
theorem integral_scaleCaputoKernel_abs_deriv_mittagLefflerOne_neg
    {α r x : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hx : 0 < x)
    (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 x))
    (hg_diff : DifferentiableOn ℝ g (Ioo 0 x)) (hg_pos : ∀ t ∈ Ioo 0 x, 0 < deriv g t) :
    (∫ t in Ioo 0 x, ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) *
      |deriv (fun s ↦ Real.mittagLefflerOne α (-(r * g s ^ α))) t|) =
      r * Real.mittagLefflerOne α (-(r * g x ^ α)) := by
  have hcongr : (∫ t in Ioo 0 x, ((g x - g t) ^ (-α) / Real.Gamma (1 - α)) *
        |deriv (fun s ↦ Real.mittagLefflerOne α (-(r * g s ^ α))) t|) =
      -scaleCaputoDeriv α 0 g
        (fun s ↦ Real.mittagLefflerOne α ((-r) * g s ^ α) • (1 : ℝ)) x := by
    rw [scaleCaputoDeriv_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hf : (fun s : ℝ ↦ Real.mittagLefflerOne α ((-r) * g s ^ α) • (1 : ℝ)) =
        fun s : ℝ ↦ Real.mittagLefflerOne α ((-r) * g s ^ α) := by ext s; simp
    rw [hf, smul_eq_mul, ← mul_neg,
      abs_deriv_mittagLefflerOne_neg_rpow_eq hα0 hα1 hr hx hg0 hg_cont hg_diff hg_pos ht]
  rw [hcongr, scaleCaputoDeriv_mittagLefflerOne_rpow hα0 hα1 (-r) (1 : ℝ) hx hg0 hg_cont
    hg_diff hg_pos]
  simp [neg_mul]

end MittagLefflerEigenfunction

end MeasureTheory

/-! ### Part 4: Left-Half-Plane $O(\|z\|^{-3})$ Asymptotics of $E_{\alpha, \alpha}$ -/

namespace Complex

/-- **Left-half-plane $O(\|z\|^{-3})$ asymptotic bound for $E_{\alpha, \alpha}(z)$**: for
$0 < \alpha < 1$, there exists $C > 0$ such that for all $z \in \mathbb{C}$ with
$\mathrm{Re}(z) < 0$,
$\|E_{\alpha, \alpha}(z) - (-z^{-2} / \Gamma(-\alpha))\| \le C / \|z\|^3$. -/
theorem exists_norm_mittagLeffler_self_add_inv_Gamma_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ z : ℂ, z.re < 0 →
      ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z -
        (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ))))‖ ≤ C / ‖z‖ ^ 3 := by
  let r : ℝ := (π * α / 2 + min (π / 2) (π * α)) / 2
  have hlt : π * α / 2 < min (π / 2) (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hr₁ : π * α / 2 < r := by dsimp only [r]; linarith
  have hr_pi2 : r < π / 2 := by dsimp only [r]; linarith [min_le_left (π / 2) (π * α)]
  have hr₂ : r < min π (π * α) := lt_min (by linarith [Real.pi_pos])
    (by dsimp only [r]; linarith [min_le_right (π / 2) (π * α)])
  obtain ⟨C, hC, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα0 (-(α : ℂ)) hr₁ hr₂
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have harg : π / 2 ≤ |Complex.arg z| := by
    by_contra hlt_arg; push Not at hlt_arg
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt_arg with hre | rfl
    · linarith
    · simp at hz
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα0
  have hrec0 := Complex.mul_mittagLeffler_add_left hα_re 0 z
  rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at hrec0
  have hrec1 := Complex.mul_mittagLeffler_add_left hα_re (-(α : ℂ)) z
  rw [add_neg_cancel, ← hrec0] at hrec1
  have hrem : Complex.mittagLeffler (α : ℂ) (α : ℂ) z -
      (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))) =
      (z ^ 2)⁻¹ * Complex.mittagLeffler (α : ℂ) (-(α : ℂ)) z := by
    have hsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hzne
    rw [sub_neg_eq_add, div_eq_mul_inv]
    apply mul_left_cancel₀ hsq
    calc z ^ 2 * (Complex.mittagLeffler (α : ℂ) (α : ℂ) z +
            (z ^ 2)⁻¹ * (Complex.Gamma (-(α : ℂ)))⁻¹)
        = z * (z * Complex.mittagLeffler (α : ℂ) (α : ℂ) z) +
            z ^ 2 * (z ^ 2)⁻¹ * (Complex.Gamma (-(α : ℂ)))⁻¹ := by ring
      _ = Complex.mittagLeffler (α : ℂ) (-(α : ℂ)) z := by rw [hrec1, mul_inv_cancel₀ hsq]; ring
      _ = z ^ 2 * ((z ^ 2)⁻¹ * Complex.mittagLeffler (α : ℂ) (-(α : ℂ)) z) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  rw [hrem, norm_mul, norm_inv, norm_pow]
  calc (‖z‖ ^ 2)⁻¹ * ‖Complex.mittagLeffler (α : ℂ) (-(α : ℂ)) z‖
      ≤ (‖z‖ ^ 2)⁻¹ * (C / (1 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hbd z (hr_pi2.le.trans harg)) (by positivity)
    _ ≤ (‖z‖ ^ 2)⁻¹ * (C / ‖z‖) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hC.le hz_pos (by linarith)) (by positivity)
    _ = C / ‖z‖ ^ 3 := by rw [inv_mul_eq_div, div_div, ← pow_succ']

/-- Big-$O$ form of the left-half-plane asymptotic expansion
$E_{\alpha, \alpha}(z) - (-z^{-2} / \Gamma(-\alpha)) = O(\|z\|^{-3})$ as $\|z\| \to \infty$ in
$\{\mathrm{Re}(z) < 0\}$ for $0 < \alpha < 1$. -/
theorem isBigO_mittagLeffler_self_sub_neg_inv_Gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Asymptotics.IsBigO (Filter.comap norm atTop ⊓ 𝓟 {z : ℂ | z.re < 0})
      (fun z : ℂ ↦ Complex.mittagLeffler (α : ℂ) (α : ℂ) z -
        (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))))
      (fun z : ℂ ↦ (‖z‖ ^ 3)⁻¹) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_mittagLeffler_self_add_inv_Gamma_le hα0 hα1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self {z : ℂ | z.re < 0})] with z hz
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact hbd z hz

end Complex

namespace Real

/-- Real negative-axis $O(\xi^{-3})$ asymptotic remainder bound for $E_{\alpha, \alpha}(-\xi)$ when
$0 < \alpha < 1$. -/
theorem exists_abs_mittagLeffler_self_neg_add_inv_Gamma_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ ξ : ℝ, 0 < ξ →
      |Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)| ≤ C / ξ ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_self_add_inv_Gamma_le hα0 hα1
  refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
  have hspec := hbd ((-ξ : ℝ) : ℂ) (by simpa using neg_lt_zero.mpr hξ)
  have hcast : ((Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α) : ℝ) : ℂ) =
      Complex.mittagLeffler (α : ℂ) (α : ℂ) ((-ξ : ℝ) : ℂ) -
        (-(((((-ξ : ℝ) : ℂ)) ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))) := by
    rw [← Complex.ofReal_neg α, Complex.Gamma_ofReal (-α), Complex.ofReal_add,
      Complex.ofReal_mittagLeffler, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_neg, neg_sq, sub_neg_eq_add]
  have hnorm_z : ‖((-ξ : ℝ) : ℂ)‖ = ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hξ]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, hnorm_z] at hspec
  exact hspec

/-- Global negative-axis quadratic decay of $E_{\alpha, \alpha}(-\xi)$ for $0 < \alpha < 1$: there
exists $C > 0$ such that $|E_{\alpha, \alpha}(-\xi)| \le C / (1 + \xi)^2$ for all $\xi \ge 0$. -/
theorem exists_abs_mittagLeffler_self_neg_le_div_one_add_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler α α (-ξ)| ≤ C / (1 + ξ) ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_mittagLeffler_self_neg_add_inv_Gamma_le hα0 hα1
  let K : ℝ := C₀ + |(Real.Gamma (-α))⁻¹|
  have hK : 0 < K := add_pos_of_pos_of_nonneg hC₀ (abs_nonneg _)
  let C : ℝ := max 4 (4 * K)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  rcases le_or_gt ξ 1 with hle1 | hgt1
  · have h1 := Real.abs_mittagLeffler_self_neg_le_one hα0 hα1.le hξ
    have hsq : (1 + ξ) ^ 2 ≤ 4 := by nlinarith
    calc |Real.mittagLeffler α α (-ξ)|
        ≤ 1 := h1
      _ ≤ 4 / (1 + ξ) ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ ≤ C / (1 + ξ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hξ0 : 0 < ξ := zero_lt_one.trans hgt1
    have htri : |Real.mittagLeffler α α (-ξ)| ≤
        |Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)| +
          |(ξ ^ 2)⁻¹ / Real.Gamma (-α)| := by
      calc |Real.mittagLeffler α α (-ξ)|
          = |(Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)) -
              (ξ ^ 2)⁻¹ / Real.Gamma (-α)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hrem : |Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)| ≤ C₀ / ξ ^ 2 :=
      (hbd ξ hξ0).trans (div_le_div_of_nonneg_left hC₀.le (by positivity) (by nlinarith))
    have hmain : |(ξ ^ 2)⁻¹ / Real.Gamma (-α)| = |(Real.Gamma (-α))⁻¹| / ξ ^ 2 := by
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (by positivity), mul_comm, div_eq_mul_inv]
    have hsq : (1 + ξ) ^ 2 ≤ 4 * ξ ^ 2 := by nlinarith
    calc |Real.mittagLeffler α α (-ξ)|
        ≤ C₀ / ξ ^ 2 + |(Real.Gamma (-α))⁻¹| / ξ ^ 2 := by linarith
      _ = K / ξ ^ 2 := by dsimp only [K]; ring
      _ = (4 * K) / (4 * ξ ^ 2) := by field_simp [hξ0.ne']
      _ ≤ (4 * K) / (1 + ξ) ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ ≤ C / (1 + ξ) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Exact quadratic scaling limit on the negative real axis for $0 < \alpha < 1$:
$\lim_{\xi \to +\infty} \xi^2 E_{\alpha, \alpha}(-\xi) = -\Gamma(-\alpha)^{-1}$. -/
theorem tendsto_sq_mul_mittagLeffler_self_neg_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ 2 * Real.mittagLeffler α α (-ξ)) atTop
      (𝓝 (-(Real.Gamma (-α))⁻¹)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_mittagLeffler_self_neg_add_inv_Gamma_le hα0 hα1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  have hfac : ξ ^ 2 * Real.mittagLeffler α α (-ξ) - -(Real.Gamma (-α))⁻¹ =
      ξ ^ 2 * (Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)) := by
    field_simp [hξ.ne']; ring
  rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (sq_pos_of_pos hξ)]
  calc ξ ^ 2 * |Real.mittagLeffler α α (-ξ) + (ξ ^ 2)⁻¹ / Real.Gamma (-α)|
      ≤ ξ ^ 2 * (C / ξ ^ 3) := mul_le_mul_of_nonneg_left (hbd ξ hξ) (sq_nonneg ξ)
    _ = C * ξ⁻¹ := by field_simp [hξ.ne']

end Real
