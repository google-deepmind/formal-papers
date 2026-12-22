module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# $\Psi$-Hilfer Fractional Derivatives and Cauchy–Volterra Equivalence

Develops the left-sided $\Psi$-Hilfer fractional derivative ${}^H D_{a^+}^{\mu, \nu; \Psi}$ of
order $0 < \mu < 1$ and type $0 \le \nu \le 1$ on general real Banach spaces $E$ for any smooth
strictly increasing profile $\Psi$ satisfying `PaperLib.MeasureTheory.IsPsiScale`. Establishes
chain-rule conjugation with `MeasureTheory.hilferDeriv`, the weighted $\Psi$-Hilfer spaces
$C_{1 - \rho; \Psi}^{\mu, \nu}([a, b]; E)$, the $\Psi$-Hilfer fundamental theorem of calculus
(Sousa–Oliveira Lemma 2.3), and the Cauchy–Volterra equivalence between $\Psi$-Hilfer initial value
problems and $\Psi$-Volterra integral equations.

## Main declarations

- `PaperLib.MeasureTheory.psiHilferDeriv`, `PaperLib.MeasureTheory.psiHilferDeriv_def`:
  left-sided $\Psi$-Hilfer fractional derivative ${}^H D_{a^+}^{\mu, \nu; \Psi}$.
- `PaperLib.MeasureTheory.MemPsiWeightedHilferSpace`,
  `PaperLib.MeasureTheory.memPsiWeightedHilferSpace_iff`:
  weighted $\Psi$-Hilfer space $C_{1 - \rho; \Psi}^{\mu, \nu}([a, b]; E)$.
- `PaperLib.MeasureTheory.IsPsiHilferVolterraSolution`,
  `PaperLib.MeasureTheory.IsPsiHilferCauchySolution`:
  Volterra and Cauchy solution predicates for $\Psi$-Hilfer fractional differential equations.
- `PaperLib.MeasureTheory.psiHilferDeriv_eq_hilferDeriv_comp_invFun`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_psiHilferDeriv_eq_sub`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_psiHilferDeriv_of_contDiffOn`,
  `PaperLib.MeasureTheory.psiHilferDeriv_psiRiemannLiouvilleIntegral_of_contDiffOn`,
`PaperLib.MeasureTheory.isPsiHilferVolterraSolution_of_cauchy_of_deriv_memPsiWeightedContinuousOn`,
`PaperLib.MeasureTheory.isPsiHilferCauchySolution_iff_volterra_of_deriv_memPsiWeightedContinuousOn`:
  conjugation, $\Psi$-Hilfer FTC identities, and Cauchy–Volterra equivalence.

## References

* Kishor D. Kucche, Jyoti P. Kharade, *Global Existence and Ulam--Hyers Stability of
  $\Psi$--Hilfer Fractional Differential Equations*, arXiv:1807.10105 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.MeasureTheory

/-! ### 1. $\Psi$-Hilfer Fractional Derivative and Conjugation -/

section PsiHilferDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided $\Psi$-Hilfer fractional derivative of order $\mu$ and type $\nu$ anchored at $a$:
$({}^H D_{a^+}^{\mu, \nu; \Psi} h)(t) =
(\widetilde{I}_{a^+}^{\nu(1 - \mu); \Psi}
(s \mapsto (\Psi'(s))^{-1} \bullet \frac{\mathrm{d}}{\mathrm{d}s}
(\widetilde{I}_{a^+}^{(1 - \nu)(1 - \mu); \Psi} h)(s)))(t)$. -/
noncomputable def psiHilferDeriv (Ψ : ℝ → ℝ) (μ ν a : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  unitalPsiRiemannLiouvilleIntegral Ψ (ν * (1 - μ)) a
    (fun s ↦ (deriv Ψ s)⁻¹ •
      deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h) s) t

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiHilferDeriv`. -/
lemma psiHilferDeriv_def (Ψ : ℝ → ℝ) (μ ν a : ℝ) (h : ℝ → E) (t : ℝ) :
    psiHilferDeriv Ψ μ ν a h t =
      unitalPsiRiemannLiouvilleIntegral Ψ (ν * (1 - μ)) a
        (fun s ↦ (deriv Ψ s)⁻¹ •
          deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h) s) t := by rfl

/-- Unital $\Psi$-integral conjugation on $[a, b]$:
$(\widetilde{I}_{a^+}^{\alpha; \Psi} h)(t) =
(\widetilde{I}_{\Psi(a)^+}^\alpha (h \circ \Psi^{-1}))(\Psi(t))$. -/
theorem unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun
    {Ψ : ℝ → ℝ} {α a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Icc a b) :
    unitalPsiRiemannLiouvilleIntegral Ψ α a h t =
      unitalRiemannLiouvilleIntegral α (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) := by
  by_cases hα : α = 0
  · subst hα
    rw [unitalPsiRiemannLiouvilleIntegral_zero_order, unitalRiemannLiouvilleIntegral_zero_order,
      Function.comp_apply, hΨ.invFun_apply ht]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hα,
      unitalRiemannLiouvilleIntegral_of_ne_zero hα,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht]

/-- Chain-rule transport of the $\Psi$-weighted derivative on $(a, b)$: if $u(s) = v(\Psi(s))$ on
$(a, b)$ and $u$ is differentiable at $s \in (a, b)$, then
$(\Psi'(s))^{-1} \bullet u'(s) = v'(\Psi(s))$. -/
theorem inv_deriv_smul_deriv_eq_deriv_comp_invFun
    {Ψ : ℝ → ℝ} {a b s : ℝ} {u v : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hs : s ∈ Ioo a b)
    (heq : ∀ r ∈ Ioo a b, u r = v (Ψ r))
    (hdiff : DifferentiableAt ℝ u s) :
    (deriv Ψ s)⁻¹ • deriv u s = deriv v (Ψ s) := by
  have hmem : Ψ s ∈ Ioo (Ψ a) (Ψ b) :=
    hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ hs
  have hs_inv : IsPsiScale.invFun Ψ a b (Ψ s) = s := hΨ.invFun_apply (Ioo_subset_Icc_self hs)
  have hinv_s : HasDerivAt (IsPsiScale.invFun Ψ a b) (deriv Ψ s)⁻¹ (Ψ s) := by
    simpa [hs_inv] using hΨ.hasDerivAt_invFun hmem
  have hv_ev : v =ᶠ[𝓝 (Ψ s)] u ∘ IsPsiScale.invFun Ψ a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with w hw
    have hr := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    rw [Function.comp_apply, heq _ hr, hΨ.apply_invFun (Ioo_subset_Icc_self hw)]
  have hcomp : HasDerivAt (u ∘ IsPsiScale.invFun Ψ a b) ((deriv Ψ s)⁻¹ • deriv u s) (Ψ s) :=
    hdiff.hasDerivAt.scomp_of_eq (Ψ s) hinv_s hs_inv.symm
  exact ((hcomp.congr_of_eventuallyEq hv_ev).deriv).symm

/-- Interior differentiability transport between $u$ on $(a, b)$ and $v$ on $(\Psi(a), \Psi(b))$
when $u(s) = v(\Psi(s))$ on $(a, b)$. -/
theorem differentiableAt_iff_comp_invFun
    {Ψ : ℝ → ℝ} {a b : ℝ} {u v : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (heq : ∀ r ∈ Ioo a b, u r = v (Ψ r)) :
    (∀ s ∈ Ioo a b, DifferentiableAt ℝ u s) ↔
      (∀ w ∈ Ioo (Ψ a) (Ψ b), DifferentiableAt ℝ v w) := by
  constructor
  · intro hu w hw
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    have hinv := hΨ.hasDerivAt_invFun hw
    have hv_ev : v =ᶠ[𝓝 w] u ∘ IsPsiScale.invFun Ψ a b := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with y hy
      rw [Function.comp_apply, heq _ (hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hy),
        hΨ.apply_invFun (Ioo_subset_Icc_self hy)]
    exact ((hu _ hs).comp w hinv.differentiableAt).congr_of_eventuallyEq hv_ev
  · intro hv s hs
    have hw : Ψ s ∈ Ioo (Ψ a) (Ψ b) :=
      hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ hs
    have hu_ev : u =ᶠ[𝓝 s] v ∘ Ψ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact heq r hr
    exact ((hv _ hw).comp s (hΨ.hasDerivAt_of_mem_Ioo hs).differentiableAt).congr_of_eventuallyEq
      hu_ev

/-- **Conjugation of $\Psi$-Hilfer fractional derivative**: for $t \in (a, b)$,
if $\widetilde{I}_{a^+}^{(1 - \nu)(1 - \mu); \Psi} h$ is differentiable on $(a, b)$, then
$({}^H D_{a^+}^{\mu, \nu; \Psi} h)(t) =
({}^H D_{\Psi(a)^+}^{\mu, \nu} (h \circ \Psi^{-1}))(\Psi(t))$. -/
theorem psiHilferDeriv_eq_hilferDeriv_comp_invFun
    {Ψ : ℝ → ℝ} {μ ν a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Ioo a b)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h) s) :
    psiHilferDeriv Ψ μ ν a h t =
      hilferDeriv μ ν (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) := by
  rw [psiHilferDeriv_def, hilferDeriv_apply]
  have h1 : ∀ s ∈ Ioo a b,
      (deriv Ψ s)⁻¹ • deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h) s =
        deriv (unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a)
          (h ∘ IsPsiScale.invFun Ψ a b)) (Ψ s) := fun s hs ↦
    inv_deriv_smul_deriv_eq_deriv_comp_invFun hΨ hs
      (fun r hr ↦ unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ
        (Ioo_subset_Icc_self hr))
      (hdiff s hs)
  by_cases h0 : ν * (1 - μ) = 0
  · rw [h0, unitalPsiRiemannLiouvilleIntegral_zero_order,
      unitalRiemannLiouvilleIntegral_zero_order]
    exact h1 t ht
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h0,
      unitalRiemannLiouvilleIntegral_of_ne_zero h0,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
        (Ioo_subset_Icc_self ht)]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw_ab : w ∈ Ioo (Ψ a) (Ψ b) :=
      ⟨hw.1, hw.2.trans (hΨ.strictMonoOn (Ioo_subset_Icc_self ht) ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw_ab
    simp only [Function.comp_apply, h1 _ hs, hΨ.apply_invFun (Ioo_subset_Icc_self hw_ab)]

end PsiHilferDeriv

/-! ### 2. Weighted $\Psi$-Hilfer Spaces, FTC, and Cauchy–Volterra Equivalence -/

section PsiCauchyVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in the weighted $\Psi$-Hilfer space $C_{1 - \rho; \Psi}^{\mu, \nu}([a, b]; E)$:
$y \in C_{1 - \rho; \Psi}([a, b]; E)$ and
${}^H D_{a^+}^{\mu, \nu; \Psi} y \in C_{1 - \rho; \Psi}([a, b]; E)$. -/
def MemPsiWeightedHilferSpace (Ψ : ℝ → ℝ) (μ ν a b : ℝ) (y : ℝ → E) : Prop :=
  MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b y ∧
    MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b (psiHilferDeriv Ψ μ ν a y)

@[simp, grind =]
theorem memPsiWeightedHilferSpace_iff {Ψ : ℝ → ℝ} {μ ν a b : ℝ} {y : ℝ → E} :
    MemPsiWeightedHilferSpace Ψ μ ν a b y ↔
      MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b y ∧
        MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b (psiHilferDeriv Ψ μ ν a y) := by
  rfl

/-- Solution predicate for the $\Psi$-Volterra integral equation associated with the $\Psi$-Hilfer
Cauchy problem of order $\mu$ and type $\nu$ on $(a, b]$. -/
def IsPsiHilferVolterraSolution (Ψ : ℝ → ℝ) (μ ν a b : ℝ)
    (f : ℝ × E → E) (y_a : E) (y : ℝ → E) : Prop :=
  ∀ t ∈ Ioc a b,
    y t = ((Ψ t - Ψ a) ^ (hilferParam μ ν - 1) / Real.Gamma (hilferParam μ ν)) • y_a +
      psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ f (η, y η)) t

/-- Solution predicate for the $\Psi$-Hilfer Cauchy-type initial value problem on $(a, b)$:
$({}^H D_{a^+}^{\mu, \nu; \Psi} y)(t) = f(t, y(t))$ for $t \in (a, b)$ and
$\lim_{s \to a^+} (\widetilde{I}_{a^+}^{1 - \rho; \Psi} y)(s) = y_a$. -/
def IsPsiHilferCauchySolution (Ψ : ℝ → ℝ) (μ ν a b : ℝ)
    (f : ℝ × E → E) (y_a : E) (y : ℝ → E) : Prop :=
  (∀ t ∈ Ioo a b, psiHilferDeriv Ψ μ ν a y t = f (t, y t)) ∧
    Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) (𝓝[>] a) (𝓝 y_a)

@[grind =]
theorem isPsiHilferVolterraSolution_iff {Ψ : ℝ → ℝ} {μ ν a b : ℝ}
    {f : ℝ × E → E} {y_a : E} {y : ℝ → E} :
    IsPsiHilferVolterraSolution Ψ μ ν a b f y_a y ↔
      ∀ t ∈ Ioc a b,
        y t = ((Ψ t - Ψ a) ^ (hilferParam μ ν - 1) / Real.Gamma (hilferParam μ ν)) • y_a +
          psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ f (η, y η)) t := by rfl

@[grind =]
theorem isPsiHilferCauchySolution_iff {Ψ : ℝ → ℝ} {μ ν a b : ℝ}
    {f : ℝ × E → E} {y_a : E} {y : ℝ → E} :
    IsPsiHilferCauchySolution Ψ μ ν a b f y_a y ↔
      (∀ t ∈ Ioo a b, psiHilferDeriv Ψ μ ν a y t = f (t, y t)) ∧
        Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y)
          (𝓝[>] a) (𝓝 y_a) := by rfl

/-- Conjugation of `IsPsiHilferVolterraSolution` with `IsHilferVolterraSolution`. -/
theorem isPsiHilferVolterraSolution_iff_comp_invFun
    {Ψ : ℝ → ℝ} {μ ν a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) :
    IsPsiHilferVolterraSolution Ψ μ ν a b f y_a y ↔
      IsHilferVolterraSolution μ ν (Ψ a) (Ψ b)
        (fun p ↦ f (IsPsiScale.invFun Ψ a b p.1, p.2)) y_a
        (y ∘ IsPsiScale.invFun Ψ a b) := by
  rw [isPsiHilferVolterraSolution_iff, isHilferVolterraSolution_iff]
  constructor
  · intro h u hu
    have ht := hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu
    have ht_cc := Ioc_subset_Icc_self ht
    have hΨt := hΨ.apply_invFun (Ioc_subset_Icc_self hu)
    have hspec := h _ ht
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht_cc, hΨt] at hspec
    exact hspec
  · intro h t ht
    have hu : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
      hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    have hspec := h (Ψ t) hu
    rw [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)] at hspec
    rw [hspec, psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
      (Ioc_subset_Icc_self ht)]
    rfl

/-- Conjugation of `IsPsiHilferCauchySolution` with `IsHilferCauchySolution` when
$\widetilde{I}_{a^+}^{1 - \rho; \Psi} y$ is differentiable on $(a, b)$. -/
theorem isPsiHilferCauchySolution_iff_comp_invFun
    {Ψ : ℝ → ℝ} {μ ν a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) s) :
    IsPsiHilferCauchySolution Ψ μ ν a b f y_a y ↔
      IsHilferCauchySolution μ ν (Ψ a) (Ψ b)
        (fun p ↦ f (IsPsiScale.invFun Ψ a b p.1, p.2)) y_a
        (y ∘ IsPsiScale.invFun Ψ a b) := by
  have hdiff' : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a y) s := by
    simpa [one_sub_hilferParam] using hdiff
  rw [isPsiHilferCauchySolution_iff, isHilferCauchySolution_iff]
  have hinit :
      Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) (𝓝[>] a) (𝓝 y_a) ↔
        Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
          (y ∘ IsPsiScale.invFun Ψ a b)) (𝓝[>] (Ψ a)) (𝓝 y_a) := by
    rw [hΨ.tendsto_nhdsGT_iff_comp_invFun]
    refine tendsto_congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hΨ.map_lt] with u hu
    have hu_cc := Ioc_subset_Icc_self hu
    simp only [Function.comp_apply,
      unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (hΨ.invFun_mem_Icc hu_cc),
      hΨ.apply_invFun hu_cc]
  refine and_congr ?_ hinit
  constructor
  · intro h u hu
    have ht := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hu
    have hΨt := hΨ.apply_invFun (Ioo_subset_Icc_self hu)
    have hspec := h _ ht
    rw [psiHilferDeriv_eq_hilferDeriv_comp_invFun hΨ ht hdiff', hΨt] at hspec
    exact hspec
  · intro h t ht
    have hu : Ψ t ∈ Ioo (Ψ a) (Ψ b) :=
      hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    rw [psiHilferDeriv_eq_hilferDeriv_comp_invFun hΨ ht hdiff']
    simpa [Function.comp_apply, hΨ.invFun_apply (Ioo_subset_Icc_self ht)] using h (Ψ t) hu

section Complete

variable [CompleteSpace E]

/-- **Forward Cauchy-to-Volterra implication** for $\Psi$-Hilfer FDEs across $0 < \mu < 1$,
$0 \le \nu \le 1$: if $y, f(\cdot, y(\cdot)) \in C_{1 - \rho; \Psi}([a, b]; E)$,
$\widetilde{I}_{a^+}^{1 - \rho; \Psi} y$ is differentiable on $(a, b)$, and
$(\Psi')^{-1}(\widetilde{I}_{a^+}^{1 - \rho; \Psi} y)'$ agrees on $(a, b)$ with some
$d \in C_{\gamma; \Psi}([a, b]; E)$ ($\gamma < 1$), then every $\Psi$-Hilfer Cauchy solution
satisfies the $\Psi$-Volterra integral equation. -/
theorem isPsiHilferVolterraSolution_of_cauchy_of_deriv_memPsiWeightedContinuousOn
    {Ψ : ℝ → ℝ} {μ ν γ a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hγ₁ : γ < 1)
    (hy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b y)
    (hfy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b (fun t ↦ f (t, y t)))
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) s)
    (hd_mem : ∃ d, MemPsiWeightedContinuousOn Ψ γ a b d ∧
      EqOn (fun s ↦ (deriv Ψ s)⁻¹ •
        deriv (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) s) d (Ioo a b))
    (hcauchy : IsPsiHilferCauchySolution Ψ μ ν a b f y_a y) :
    IsPsiHilferVolterraSolution Ψ μ ν a b f y_a y := by
  rw [isPsiHilferVolterraSolution_iff_comp_invFun hΨ]
  have heq_u : ∀ r ∈ Ioo a b,
      unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y r =
        unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
          (y ∘ IsPsiScale.invFun Ψ a b) (Ψ r) := fun r hr ↦
    unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (Ioo_subset_Icc_self hr)
  have hdiff_w : ∀ w ∈ Ioo (Ψ a) (Ψ b),
      DifferentiableAt ℝ (unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
        (y ∘ IsPsiScale.invFun Ψ a b)) w :=
    (differentiableAt_iff_comp_invFun hΨ heq_u).mp hdiff
  obtain ⟨d, hd_psi, hd_eq⟩ := hd_mem
  have hd_w : ∃ d', MemWeightedContinuousOn γ (Ψ a) (Ψ b) d' ∧
      EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
        (y ∘ IsPsiScale.invFun Ψ a b))) d' (Ioo (Ψ a) (Ψ b)) := by
    refine ⟨d ∘ IsPsiScale.invFun Ψ a b,
      (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hd_psi, fun w hw ↦ ?_⟩
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    have hΨs := hΨ.apply_invFun (Ioo_subset_Icc_self hw)
    have hch := inv_deriv_smul_deriv_eq_deriv_comp_invFun hΨ hs heq_u (hdiff _ hs)
    rw [hΨs] at hch
    rw [← hch, Function.comp_apply]
    exact hd_eq hs
  exact isHilferVolterraSolution_of_cauchy_of_deriv_memWeightedContinuousOn
    hμ₀ hμ₁ hν₀ hν₁ hγ₁
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hy)
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hfy)
    hdiff_w hd_w ((isPsiHilferCauchySolution_iff_comp_invFun hΨ hdiff).mp hcauchy)

/-- **$\Psi$-Hilfer Cauchy–Volterra equivalence** across $0 < \mu < 1$, $0 \le \nu \le 1$:
if $y \in C_{1 - \rho; \Psi}^{\mu, \nu}([a, b]; E)$ with $f(\cdot, y(\cdot)) \in
C_{1 - \rho; \Psi}([a, b]; E)$, $\widetilde{I}_{a^+}^{1 - \rho; \Psi} y$ differentiable on
$(a, b)$, and $(\Psi')^{-1}(\widetilde{I}_{a^+}^{1 - \rho; \Psi} y)'$ agreeing on $(a, b)$ with
some $d \in C_{\gamma; \Psi}([a, b]; E)$ ($\gamma < 1$), then `IsPsiHilferCauchySolution` holds
iff `IsPsiHilferVolterraSolution` holds. -/
theorem isPsiHilferCauchySolution_iff_volterra_of_deriv_memPsiWeightedContinuousOn
    {Ψ : ℝ → ℝ} {μ ν γ a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hγ₁ : γ < 1)
    (hy : MemPsiWeightedHilferSpace Ψ μ ν a b y)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) s)
    (hd_mem : ∃ d, MemPsiWeightedContinuousOn Ψ γ a b d ∧
      EqOn (fun s ↦ (deriv Ψ s)⁻¹ •
        deriv (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y) s) d (Ioo a b))
    (hfy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b (fun t ↦ f (t, y t))) :
    IsPsiHilferCauchySolution Ψ μ ν a b f y_a y ↔
      IsPsiHilferVolterraSolution Ψ μ ν a b f y_a y := by
  refine ⟨isPsiHilferVolterraSolution_of_cauchy_of_deriv_memPsiWeightedContinuousOn
    hΨ hμ₀ hμ₁ hν₀ hν₁ hγ₁ hy.1 hfy hdiff hd_mem, fun hvolt ↦ ?_⟩
  rw [isPsiHilferCauchySolution_iff_comp_invFun hΨ hdiff]
  have hvolt_w := (isPsiHilferVolterraSolution_iff_comp_invFun hΨ).mp hvolt
  have hdiff' : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a y) s := by
    simpa [one_sub_hilferParam] using hdiff
  have heq_u : ∀ r ∈ Ioo a b,
      unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y r =
        unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
          (y ∘ IsPsiScale.invFun Ψ a b) (Ψ r) := fun r hr ↦
    unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (Ioo_subset_Icc_self hr)
  have hdiff_w : ∀ w ∈ Ioo (Ψ a) (Ψ b),
      DifferentiableAt ℝ (unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
        (y ∘ IsPsiScale.invFun Ψ a b)) w :=
    (differentiableAt_iff_comp_invFun hΨ heq_u).mp hdiff
  obtain ⟨d, hd_psi, hd_eq⟩ := hd_mem
  have hd_w : ∃ d', MemWeightedContinuousOn γ (Ψ a) (Ψ b) d' ∧
      EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam μ ν) (Ψ a)
        (y ∘ IsPsiScale.invFun Ψ a b))) d' (Ioo (Ψ a) (Ψ b)) := by
    refine ⟨d ∘ IsPsiScale.invFun Ψ a b,
      (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hd_psi, fun w hw ↦ ?_⟩
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hw
    have hΨs := hΨ.apply_invFun (Ioo_subset_Icc_self hw)
    have hch := inv_deriv_smul_deriv_eq_deriv_comp_invFun hΨ hs heq_u (hdiff _ hs)
    rw [hΨs] at hch
    rw [← hch, Function.comp_apply]
    exact hd_eq hs
  have hinit_w := tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution
    hμ₀ hμ₁ hν₀ hν₁ hΨ.map_lt ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hfy) hvolt_w
  rw [isHilferCauchySolution_iff]
  refine ⟨fun w hw ↦ ?_, hinit_w⟩
  set w' := (w + Ψ b) / 2
  have hw'_gt : w < w' := by dsimp only [w']; linarith [hw.2]
  have hw'_lt : w' < Ψ b := by dsimp only [w']; linarith [hw.2]
  have hΨa_lt : Ψ a < w' := hw.1.trans hw'_gt
  have hsub_oc : Ioc (Ψ a) w' ⊆ Ioo (Ψ a) (Ψ b) := fun z hz ↦ ⟨hz.1, hz.2.trans_lt hw'_lt⟩
  have hsub_oo : Ioo (Ψ a) w' ⊆ Ioo (Ψ a) (Ψ b) := Ioo_subset_Ioo_right hw'_lt.le
  have hy_sub : MemWeightedHilferSpace μ ν (Ψ a) w' (y ∘ IsPsiScale.invFun Ψ a b) := by
    rw [memWeightedHilferSpace_iff]
    refine ⟨((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hy.1).mono_interval hw'_lt.le, ?_⟩
    refine (((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hy.2).mono_interval hw'_lt.le).congr
      fun z hz ↦ ?_
    have hz_oo : z ∈ Ioo (Ψ a) (Ψ b) := hsub_oc hz
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hz_oo
    have hΨs := hΨ.apply_invFun (Ioo_subset_Icc_self hz_oo)
    rw [Function.comp_apply, psiHilferDeriv_eq_hilferDeriv_comp_invFun hΨ hs hdiff', hΨs]
  have hvolt_sub : IsHilferVolterraSolution μ ν (Ψ a) w'
      (fun p ↦ f (IsPsiScale.invFun Ψ a b p.1, p.2)) y_a (y ∘ IsPsiScale.invFun Ψ a b) :=
    fun z hz ↦ hvolt_w z (Ioc_subset_Ioc_right hw'_lt.le hz)
  obtain ⟨d', hd'_mem, hd'_eq⟩ := hd_w
  have hfy_sub : MemWeightedContinuousOn (1 - hilferParam μ ν) (Ψ a) w'
      (fun t ↦ (fun p ↦ f (IsPsiScale.invFun Ψ a b p.1, p.2))
        (t, (y ∘ IsPsiScale.invFun Ψ a b) t)) :=
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hfy).mono_interval hw'_lt.le
  have hequiv := isHilferCauchySolution_iff_volterra_of_deriv_memWeightedContinuousOn
    (f := fun p ↦ f (IsPsiScale.invFun Ψ a b p.1, p.2)) (y_a := y_a)
    hμ₀ hμ₁ hν₀ hν₁ hγ₁ hΨa_lt hy_sub
    (fun z hz ↦ hdiff_w z (hsub_oo hz))
    ⟨d', hd'_mem.mono_interval hw'_lt.le, hd'_eq.mono hsub_oo⟩ hfy_sub
  exact ((hequiv.mpr hvolt_sub).1 w ⟨hw.1, hw'_gt⟩)

/-- **$\Psi$-Hilfer left-inversion on weighted Hilfer spaces**: for $0 < \mu < 1$,
$0 \le \nu \le 1$, $\rho = \mu + \nu(1 - \mu)$, and $h \in C_{1 - \rho; \Psi}^{\mu, \nu}([a, b]; E)$
with $\widetilde{I}_{a^+}^{1 - \rho; \Psi} h$ differentiable on $(a, b)$,
$(\Psi')^{-1}(\widetilde{I}_{a^+}^{1 - \rho; \Psi} h)'$ agreeing on $(a, b)$ with some
$d \in C_{\gamma; \Psi}([a, b]; E)$ ($\gamma < 1$), and
$\lim_{s \to a^+} (\widetilde{I}_{a^+}^{1 - \rho; \Psi} h)(s) = y_a$, every $t \in (a, b]$ satisfies
$(I_{a^+}^{\mu; \Psi} ({}^H D_{a^+}^{\mu, \nu; \Psi} h))(t) =
h(t) - \frac{(\Psi(t) - \Psi(a))^{\rho - 1}}{\Gamma(\rho)} \bullet y_a$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDeriv_eq_sub
    {Ψ : ℝ → ℝ} {μ ν γ a b t : ℝ} {h : ℝ → E} {y_a : E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hγ₁ : γ < 1)
    (hh : MemPsiWeightedHilferSpace Ψ μ ν a b h)
    (hdiff : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a h) s)
    (hd_mem : ∃ d, MemPsiWeightedContinuousOn Ψ γ a b d ∧
      EqOn (fun s ↦ (deriv Ψ s)⁻¹ •
        deriv (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a h) s) d (Ioo a b))
    (hinit : Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a h)
      (𝓝[>] a) (𝓝 y_a))
    (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (psiHilferDeriv Ψ μ ν a h) t =
      h t - ((Ψ t - Ψ a) ^ (hilferParam μ ν - 1) / Real.Gamma (hilferParam μ ν)) • y_a := by
  have hvolt := isPsiHilferVolterraSolution_of_cauchy_of_deriv_memPsiWeightedContinuousOn
    (f := fun p ↦ psiHilferDeriv Ψ μ ν a h p.1)
    hΨ hμ₀ hμ₁ hν₀ hν₁ hγ₁ hh.1 hh.2 hdiff hd_mem ⟨fun _ _ ↦ rfl, hinit⟩
  exact eq_sub_of_add_eq' (hvolt t ht).symm

/-- Every $\Psi$-Volterra solution with $f(\cdot, y(\cdot)) \in C_{1 - \rho; \Psi}([a, b]; E)$
satisfies the initial condition
$\lim_{s \to a^+} (\widetilde{I}_{a^+}^{1 - \rho; \Psi} y)(s) = y_a$. -/
theorem tendsto_unitalPsiRiemannLiouvilleIntegral_of_isPsiHilferVolterraSolution
    {Ψ : ℝ → ℝ} {μ ν a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hfy : MemPsiWeightedContinuousOn Ψ (1 - hilferParam μ ν) a b (fun t ↦ f (t, y t)))
    (hvolt : IsPsiHilferVolterraSolution Ψ μ ν a b f y_a y) :
    Tendsto (unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a y)
      (𝓝[>] a) (𝓝 y_a) := by
  rw [hΨ.tendsto_nhdsGT_iff_comp_invFun]
  have ht := tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution
    hμ₀ hμ₁ hν₀ hν₁ hΨ.map_lt
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hfy)
    ((isPsiHilferVolterraSolution_iff_comp_invFun hΨ).mp hvolt)
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.map_lt] with u hu
  have hu_cc := Ioc_subset_Icc_self hu
  simp only [Function.comp_apply,
    unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (hΨ.invFun_mem_Icc hu_cc),
    hΨ.apply_invFun hu_cc]

omit [CompleteSpace E] in
private lemma contDiffOn_comp_invFun_of_contDiffOn
    {Ψ : ℝ → ℝ} {a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    ContDiffOn ℝ 1 (h ∘ IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) := by
  have hdiff_inv : ContDiffOn ℝ 1 (IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hΨ.map_lt)]
    have hhas : ∀ u ∈ Icc (Ψ a) (Ψ b),
        HasDerivWithinAt (IsPsiScale.invFun Ψ a b)
          (deriv Ψ (IsPsiScale.invFun Ψ a b u))⁻¹ (Icc (Ψ a) (Ψ b)) u := by
      intro u hu
      have ht_cc : IsPsiScale.invFun Ψ a b u ∈ Icc a b := hΨ.invFun_mem_Icc hu
      have hΨt : HasDerivWithinAt Ψ (deriv Ψ (IsPsiScale.invFun Ψ a b u)) (Icc a b)
          (IsPsiScale.invFun Ψ a b u) := hΨ.hasDerivWithinAt _ ht_cc
      have hpos : deriv Ψ (IsPsiScale.invFun Ψ a b u) ≠ 0 := (hΨ.deriv_pos _ ht_cc).ne'
      have hmaps : MapsTo (IsPsiScale.invFun Ψ a b) (Icc (Ψ a) (Ψ b)) (Icc a b) :=
        fun w hw ↦ hΨ.invFun_mem_Icc hw
      have htend : Tendsto (IsPsiScale.invFun Ψ a b)
          (𝓝[Icc (Ψ a) (Ψ b)] u) (𝓝[Icc a b] (IsPsiScale.invFun Ψ a b u)) :=
        (hΨ.continuousOn_invFun u hu).tendsto_nhdsWithin hmaps
      have hfg : ∀ᶠ w in 𝓝[Icc (Ψ a) (Ψ b)] u, Ψ (IsPsiScale.invFun Ψ a b w) = w :=
        eventually_nhdsWithin_of_forall fun w hw ↦ hΨ.apply_invFun hw
      let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos)
      have he_eq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ
          (deriv Ψ (IsPsiScale.invFun Ψ a b u)) := by
        ext; simp [e]
      have hfd := HasFDerivWithinAt.of_local_left_inverse (f' := e) htend
        (he_eq.symm ▸ hΨt.hasFDerivWithinAt) hu hfg
      have hsymm : (e.symm : ℝ →L[ℝ] ℝ) 1 = (deriv Ψ (IsPsiScale.invFun Ψ a b u))⁻¹ := by
        simp [e]
      simpa [hsymm] using hfd.hasDerivWithinAt
    refine ⟨fun u hu ↦ (hhas u hu).differentiableWithinAt, ?_⟩
    have hcont_d : ContinuousOn (fun u ↦ (deriv Ψ (IsPsiScale.invFun Ψ a b u))⁻¹)
        (Icc (Ψ a) (Ψ b)) :=
      (hΨ.continuousOn_deriv.comp hΨ.continuousOn_invFun
        fun u hu ↦ hΨ.invFun_mem_Icc hu).inv₀
        fun u hu ↦ (hΨ.deriv_pos _ (hΨ.invFun_mem_Icc hu)).ne'
    exact hcont_d.congr fun u hu ↦
      (hhas u hu).derivWithin (uniqueDiffOn_Icc hΨ.map_lt u hu)
  exact hh.comp hdiff_inv fun u hu ↦ hΨ.invFun_mem_Icc hu

private lemma differentiableAt_riemannLiouvilleIntegral_of_contDiffOn
    {α c d w : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : ContDiffOn ℝ 1 f (Icc c d)) (hw : w ∈ Ioo c d) :
    DifferentiableAt ℝ (riemannLiouvilleIntegral α c f) w := by
  have hcd : c < d := hw.1.trans hw.2
  have hg_cont : ContinuousOn (derivWithin f (Icc c d)) (Icc c d) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)).mp hf).2
  have hftc : ∀ z ∈ Icc c d, f z = f c + ∫ s in c..z, derivWithin f (Icc c d) s := by
    intro z hz
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      (hf.continuousOn.mono (Icc_subset_Icc_right hz.2))
      (fun s hs ↦ by
        have hs_oo : s ∈ Ioo c d := ⟨hs.1, hs.2.trans_le hz.2⟩
        have hd := ((hf.differentiableOn one_ne_zero s
          (Ioo_subset_Icc_self hs_oo)).differentiableAt (Icc_mem_nhds hs_oo.1 hs_oo.2)).hasDerivAt
        have heq_d : derivWithin f (Icc c d) s = deriv f s :=
          derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)
        rw [heq_d]; exact hd)
      ((hg_cont.mono (Icc_subset_Icc_right hz.2)).intervalIntegrable_of_Icc hz.1)
    exact eq_add_of_sub_eq' hI.symm
  have hev_rl : riemannLiouvilleIntegral α c f =ᶠ[𝓝 w] fun y ↦
      ((y - c) ^ α / Real.Gamma (α + 1)) • f c +
        riemannLiouvilleIntegral (α + 1) c (derivWithin f (Icc c d)) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with y hy
    have hy_cc := Ioo_subset_Icc_self hy
    have hcongr : riemannLiouvilleIntegral α c f y =
        riemannLiouvilleIntegral α c
          ((fun _ ↦ f c) + riemannLiouvilleIntegral 1 c (derivWithin f (Icc c d))) y := by
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      have hz_cc : z ∈ Icc c d := ⟨hz.1.le, hz.2.le.trans hy.2.le⟩
      simp only [Pi.add_apply]
      rw [hftc z hz_cc, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hz.1.le]
    rw [hcongr, riemannLiouvilleIntegral_add
        (ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const)
        (ContinuousOn.riemannLiouvilleIntegrable hα
          ((continuousOn_riemannLiouvilleIntegral zero_lt_one hcd.le hg_cont).mono
            (Icc_subset_Icc_right hy.2.le))),
      riemannLiouvilleIntegral_const hα hy.1.le (f c),
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα zero_lt_one hg_cont hy_cc]
  have hdiff1 : DifferentiableAt ℝ (fun y ↦ ((y - c) ^ α / Real.Gamma (α + 1)) • f c) w :=
    ((((differentiableAt_id.sub (differentiableAt_const c)).rpow_const
      (Or.inl (sub_pos.mpr hw.1).ne')).div_const _).smul_const _)
  have hdiff2 : DifferentiableAt ℝ
      (riemannLiouvilleIntegral (α + 1) c (derivWithin f (Icc c d))) w := by
    have hev2 : riemannLiouvilleIntegral (α + 1) c (derivWithin f (Icc c d)) =ᶠ[𝓝 w]
        fun y ↦ ∫ s in c..y, riemannLiouvilleIntegral α c (derivWithin f (Icc c d)) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with y hy
      rw [add_comm α 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral zero_lt_one hα hg_cont
          (Ioo_subset_Icc_self hy),
        riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy.1.le]
    have hcont_I : ContinuousOn
        (riemannLiouvilleIntegral α c (derivWithin f (Icc c d))) (Icc c d) :=
      continuousOn_riemannLiouvilleIntegral hα hcd.le hg_cont
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      ((hcont_I.mono (Icc_subset_Icc_right hw.2.le)).intervalIntegrable_of_Icc hw.1.le)
      ((hcont_I.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw)
      (hcont_I.continuousAt (Icc_mem_nhds hw.1 hw.2))
    exact (hd_int.congr_of_eventuallyEq hev2).differentiableAt
  exact (hdiff1.add hdiff2).congr_of_eventuallyEq hev_rl

/-- **$\Psi$-Hilfer left-inversion for $C^1$ functions (Sousa–Oliveira Lemma 2.3(i))**:
for $h \in C^1([a, b]; E)$, $0 < \mu < 1$, $0 \le \nu \le 1$, $\rho = \mu + \nu(1 - \mu)$, and
$t \in (a, b]$,
$(I_{a^+}^{\mu; \Psi} ({}^H D_{a^+}^{\mu, \nu; \Psi} h))(t) =
h(t) - \frac{(\Psi(t) - \Psi(a))^{\rho - 1}}{\Gamma(\rho)} \bullet
(\widetilde{I}_{a^+}^{1 - \rho; \Psi} h)(a)$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDeriv_of_contDiffOn
    {Ψ : ℝ → ℝ} {μ ν a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (psiHilferDeriv Ψ μ ν a h) t =
      h t - ((Ψ t - Ψ a) ^ (hilferParam μ ν - 1) / Real.Gamma (hilferParam μ ν)) •
        unitalPsiRiemannLiouvilleIntegral Ψ (1 - hilferParam μ ν) a h a := by
  set ρ := hilferParam μ ν
  set hw := h ∘ IsPsiScale.invFun Ψ a b
  have hhw : ContDiffOn ℝ 1 hw (Icc (Ψ a) (Ψ b)) := contDiffOn_comp_invFun_of_contDiffOn hΨ hh
  have hg_cont : ContinuousOn (derivWithin hw (Icc (Ψ a) (Ψ b))) (Icc (Ψ a) (Ψ b)) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hΨ.map_lt)).mp hhw).2
  have hdiff_w : ∀ w ∈ Ioo (Ψ a) (Ψ b),
      DifferentiableAt ℝ (unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw) w := by
    intro w hw_mem
    rcases hν₁.eq_or_lt with rfl | hν_lt
    · simp only [sub_self, zero_mul, unitalRiemannLiouvilleIntegral_zero_order_fun]
      exact (hhw.differentiableOn one_ne_zero w (Ioo_subset_Icc_self hw_mem)).differentiableAt
        (Icc_mem_nhds hw_mem.1 hw_mem.2)
    · have hpos : 0 < (1 - ν) * (1 - μ) := mul_pos (sub_pos.mpr hν_lt) (sub_pos.mpr hμ₁)
      have hev : unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw =ᶠ[𝓝 w]
          riemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw :=
        Eventually.of_forall fun z ↦ unitalRiemannLiouvilleIntegral_of_pos hpos _ _ z
      exact (differentiableAt_riemannLiouvilleIntegral_of_contDiffOn hpos hhw hw_mem)
        |>.congr_of_eventuallyEq hev
  have heq_u : ∀ r ∈ Ioo a b,
      unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h r =
        unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw (Ψ r) := fun r hr ↦
    unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ (Ioo_subset_Icc_self hr)
  have hdiff_s : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a h) s :=
    (differentiableAt_iff_comp_invFun hΨ heq_u).mpr hdiff_w
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
    (Ioc_subset_Icc_self ht)]
  have hcongr_hilf : riemannLiouvilleIntegral μ (Ψ a)
      (psiHilferDeriv Ψ μ ν a h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) =
      riemannLiouvilleIntegral μ (Ψ a) (hilferDeriv μ ν (Ψ a) hw) (Ψ t) := by
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    have hu_ab : u ∈ Ioo (Ψ a) (Ψ b) :=
      ⟨hu.1, hu.2.trans_le (hΨ.strictMonoOn.monotoneOn (Ioc_subset_Icc_self ht)
        ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
    have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hu_ab
    simp only [Function.comp_apply, psiHilferDeriv_eq_hilferDeriv_comp_invFun hΨ hs hdiff_s,
      hΨ.apply_invFun (Ioo_subset_Icc_self hu_ab)]
    rfl
  rw [hcongr_hilf]
  have hΨt_cc : Ψ t ∈ Icc (Ψ a) (Ψ b) :=
    hΨ.image_Icc ▸ mem_image_of_mem Ψ (Ioc_subset_Icc_self ht)
  have hΨt_gt : Ψ a < Ψ t :=
    hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1
  rcases hν₁.eq_or_lt with rfl | hν_lt
  · have hcongr_cap : riemannLiouvilleIntegral μ (Ψ a) (hilferDeriv μ 1 (Ψ a) hw) (Ψ t) =
        riemannLiouvilleIntegral μ (Ψ a) (caputoDeriv μ (Ψ a) hw) (Ψ t) :=
      riemannLiouvilleIntegral_congr fun u _ ↦ hilferDeriv_one_type hμ₁.ne (Ψ a) hw u
    rw [hcongr_cap, riemannLiouvilleIntegral_caputoDeriv hμ₀ hμ₁ hhw hΨt_cc]
    simp only [ρ, hilferParam_one_right, sub_self, Real.rpow_zero, Real.Gamma_one, div_one,
      one_smul, unitalPsiRiemannLiouvilleIntegral_zero_order, hw, Function.comp_apply,
      hΨ.invFun_apply (Ioc_subset_Icc_self ht), hΨ.invFun_left]
  · have hρ_lt : ρ < 1 := hilferParam_lt_one hμ₁ hν_lt
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hinit_zero : unitalPsiRiemannLiouvilleIntegral Ψ (1 - ρ) a h a = 0 := by
      rw [unitalPsiRiemannLiouvilleIntegral_of_pos h1ρ_pos, psiRiemannLiouvilleIntegral_same]
    rw [hinit_zero, smul_zero, sub_zero]
    have hhilf_eq : ∀ u ∈ Ioo (Ψ a) (Ψ t),
        hilferDeriv μ ν (Ψ a) hw u =
          riemannLiouvilleIntegral (1 - μ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b))) u +
            ((u - Ψ a) ^ (-μ) / Real.Gamma (1 - μ)) • hw (Ψ a) := by
      intro u hu
      have hu_ab : u ∈ Ioo (Ψ a) (Ψ b) := ⟨hu.1, hu.2.trans_le hΨt_cc.2⟩
      rcases hν₀.eq_or_lt with rfl | hν_pos
      · rw [hilferDeriv_zero_type hμ₁, riemannLiouvilleDeriv_eq_caputoDeriv_add hμ₁ hhw hu_ab,
          caputoDeriv_def]
        congr 1
        refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
        exact (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 (hz.2.trans hu_ab.2))).symm
      · have hνμ : 0 < ν * (1 - μ) := mul_pos hν_pos (sub_pos.mpr hμ₁)
        rw [hilferDeriv_apply, unitalRiemannLiouvilleIntegral_of_pos hνμ]
        have hderiv_eq : ∀ z ∈ Ioo (Ψ a) u,
            deriv (unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw) z =
              riemannLiouvilleIntegral (1 - ρ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b))) z +
                ((z - Ψ a) ^ (-ρ) / Real.Gamma (1 - ρ)) • hw (Ψ a) := by
          intro z hz
          have hz_ab : z ∈ Ioo (Ψ a) (Ψ b) := ⟨hz.1, hz.2.trans hu_ab.2⟩
          have hev : unitalRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a) hw =ᶠ[𝓝 z]
              riemannLiouvilleIntegral (1 - ρ) (Ψ a) hw :=
            Eventually.of_forall fun y ↦ by
              rw [← one_sub_hilferParam, unitalRiemannLiouvilleIntegral_of_pos h1ρ_pos]
          rw [hev.deriv_eq, ← riemannLiouvilleDeriv_def,
            riemannLiouvilleDeriv_eq_caputoDeriv_add hρ_lt hhw hz_ab, caputoDeriv_def]
          congr 1
          refine riemannLiouvilleIntegral_congr fun y hy ↦ ?_
          exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (hy.2.trans hz_ab.2))).symm
        rw [riemannLiouvilleIntegral_congr hderiv_eq]
        have hint1 : RiemannLiouvilleIntegrable (ν * (1 - μ)) (Ψ a)
            (riemannLiouvilleIntegral (1 - ρ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b)))) u :=
          ContinuousOn.riemannLiouvilleIntegrable hνμ
            ((continuousOn_riemannLiouvilleIntegral h1ρ_pos hΨ.map_lt.le hg_cont).mono
              (Icc_subset_Icc_right hu_ab.2.le))
        have hint2 : RiemannLiouvilleIntegrable (ν * (1 - μ)) (Ψ a)
            (fun z ↦ ((z - Ψ a) ^ (-ρ) / Real.Gamma (1 - ρ)) • hw (Ψ a)) u :=
          riemannLiouvilleIntegrable_of_memWeightedContinuousOn hνμ hρ_lt
            ((memWeightedContinuousOn_sub_rpow_smul (δ := 1 - ρ) (by linarith)
              ((Real.Gamma (1 - ρ))⁻¹ • hw (Ψ a))).congr fun z _ ↦ by
                dsimp only; rw [smul_smul, div_eq_mul_inv, show 1 - ρ - 1 = -ρ by ring])
            (Ioo_subset_Icc_self hu_ab)
        change riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
          ((riemannLiouvilleIntegral (1 - ρ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b)))) +
            fun z ↦ ((z - Ψ a) ^ (-ρ) / Real.Gamma (1 - ρ)) • hw (Ψ a)) u = _
        rw [riemannLiouvilleIntegral_add hint1 hint2,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral hνμ h1ρ_pos hg_cont
            (Ioo_subset_Icc_self hu_ab),
          show ν * (1 - μ) + (1 - ρ) = 1 - μ by
            dsimp only [ρ]; rw [hilferParam_def]; ring]
        congr 1
        rw [riemannLiouvilleIntegral_def]; simp_rw [smul_smul]; rw [integral_smul_const]
        have hpull : (∫ z in Ioo (Ψ a) u,
            ((u - z) ^ (ν * (1 - μ) - 1) / Real.Gamma (ν * (1 - μ))) *
              ((z - Ψ a) ^ (-ρ) / Real.Gamma (1 - ρ))) =
            (Real.Gamma (1 - ρ))⁻¹ *
              riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a) (fun z ↦ (z - Ψ a) ^ (-ρ)) u := by
          rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
        rw [hpull, riemannLiouvilleIntegral_sub_rpow hνμ (by linarith) hu.1,
          show -ρ + 1 = 1 - ρ by ring,
          show ν * (1 - μ) + -ρ + 1 = 1 - μ by dsimp only [ρ]; rw [hilferParam_def]; ring,
          show ν * (1 - μ) + -ρ = -μ by dsimp only [ρ]; rw [hilferParam_def]; ring]
        congr 1
        have hG : Real.Gamma (1 - ρ) ≠ 0 := (Real.Gamma_pos_of_pos h1ρ_pos).ne'
        field_simp [hG]
    rw [riemannLiouvilleIntegral_congr hhilf_eq]
    have hint1 : RiemannLiouvilleIntegrable μ (Ψ a)
        (riemannLiouvilleIntegral (1 - μ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b)))) (Ψ t) :=
      ContinuousOn.riemannLiouvilleIntegrable hμ₀
        ((continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hμ₁) hΨ.map_lt.le hg_cont).mono
          (Icc_subset_Icc_right hΨt_cc.2))
    have hint2 : RiemannLiouvilleIntegrable μ (Ψ a)
        (fun u ↦ ((u - Ψ a) ^ (-μ) / Real.Gamma (1 - μ)) • hw (Ψ a)) (Ψ t) :=
      riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ₀ hμ₁
        ((memWeightedContinuousOn_sub_rpow_smul (δ := 1 - μ) (by linarith)
          ((Real.Gamma (1 - μ))⁻¹ • hw (Ψ a))).congr fun z _ ↦ by
            dsimp only; rw [smul_smul, div_eq_mul_inv, show 1 - μ - 1 = -μ by ring])
        hΨt_cc
    change riemannLiouvilleIntegral μ (Ψ a)
      ((riemannLiouvilleIntegral (1 - μ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b)))) +
        fun u ↦ ((u - Ψ a) ^ (-μ) / Real.Gamma (1 - μ)) • hw (Ψ a)) (Ψ t) = _
    rw [riemannLiouvilleIntegral_add hint1 hint2]
    have hcap_eq : riemannLiouvilleIntegral μ (Ψ a)
        (riemannLiouvilleIntegral (1 - μ) (Ψ a) (derivWithin hw (Icc (Ψ a) (Ψ b)))) (Ψ t) =
        hw (Ψ t) - hw (Ψ a) := by
      have h1 := riemannLiouvilleIntegral_caputoDeriv hμ₀ hμ₁ hhw hΨt_cc
      rw [← h1]
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      rw [caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 (hz.2.trans (hu.2.trans_le hΨt_cc.2))))
    have hterm2 : riemannLiouvilleIntegral μ (Ψ a)
        (fun u ↦ ((u - Ψ a) ^ (-μ) / Real.Gamma (1 - μ)) • hw (Ψ a)) (Ψ t) = hw (Ψ a) := by
      have h1 := riemannLiouvilleIntegral_sub_rpow_div_gamma_smul (γ := 1 - μ)
        (sub_pos.mpr hμ₁) (by linarith) hΨt_gt (hw (Ψ a))
      simpa [show 1 - (1 - μ) = μ by ring, show (1 - μ) - 1 = -μ by ring] using h1
    rw [hcap_eq, hterm2, sub_add_cancel]
    simp only [hw, Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)]

/-- **$\Psi$-Hilfer right-inversion for $C^1$ functions (Sousa–Oliveira Lemma 2.3(ii))**:
for $h \in C^1([a, b]; E)$, $0 < \mu < 1$, $0 \le \nu \le 1$, and $t \in (a, b)$,
$({}^H D_{a^+}^{\mu, \nu; \Psi} (I_{a^+}^{\mu; \Psi} h))(t) = h(t)$. -/
theorem psiHilferDeriv_psiRiemannLiouvilleIntegral_of_contDiffOn
    {Ψ : ℝ → ℝ} {μ ν a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (ht : t ∈ Ioo a b) :
    psiHilferDeriv Ψ μ ν a (psiRiemannLiouvilleIntegral Ψ μ a h) t = h t := by
  set hw := h ∘ IsPsiScale.invFun Ψ a b
  have hhw : ContDiffOn ℝ 1 hw (Icc (Ψ a) (Ψ b)) := contDiffOn_comp_invFun_of_contDiffOn hΨ hh
  have hhw_cont : ContinuousOn hw (Icc (Ψ a) (Ψ b)) := hhw.continuousOn
  set q := 1 - ν * (1 - μ)
  have hq_pos : 0 < q := by dsimp only [q]; nlinarith
  have hq_eq : (1 - ν) * (1 - μ) + μ = q := by dsimp only [q]; ring
  have hI_eq : ∀ s ∈ Icc a b,
      unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a
        (psiRiemannLiouvilleIntegral Ψ μ a h) s =
        riemannLiouvilleIntegral q (Ψ a) hw (Ψ s) := by
    intro s hs
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unital_comp_invFun hΨ hs]
    rcases hν₁.eq_or_lt with rfl | hν_lt
    · simp only [sub_self, zero_mul, unitalRiemannLiouvilleIntegral_zero_order,
        Function.comp_apply, hΨ.invFun_apply hs,
        psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ hs,
        show q = μ by dsimp only [q]; ring]
      rfl
    · have hpos : 0 < (1 - ν) * (1 - μ) := mul_pos (sub_pos.mpr hν_lt) (sub_pos.mpr hμ₁)
      rw [unitalRiemannLiouvilleIntegral_of_pos hpos]
      have hc : riemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a)
          (psiRiemannLiouvilleIntegral Ψ μ a h ∘ IsPsiScale.invFun Ψ a b) (Ψ s) =
          riemannLiouvilleIntegral ((1 - ν) * (1 - μ)) (Ψ a)
            (riemannLiouvilleIntegral μ (Ψ a) hw) (Ψ s) := by
        refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
        have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
          ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn hs ⟨hΨ.lt.le, le_rfl⟩ hs.2)⟩
        simp only [Function.comp_apply,
          psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
            (hΨ.invFun_mem_Icc hu_cc),
          hΨ.apply_invFun hu_cc]
        rfl
      rw [hc, riemannLiouvilleIntegral_riemannLiouvilleIntegral hpos hμ₀ hhw_cont
        (hΨ.image_Icc ▸ mem_image_of_mem Ψ hs), hq_eq]
  have hdiff_s : ∀ s ∈ Ioo a b,
      DifferentiableAt ℝ (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a
        (psiRiemannLiouvilleIntegral Ψ μ a h)) s := by
    refine (differentiableAt_iff_comp_invFun hΨ
      (fun r hr ↦ hI_eq r (Ioo_subset_Icc_self hr))).mpr ?_
    exact fun w hw_mem ↦ differentiableAt_riemannLiouvilleIntegral_of_contDiffOn hq_pos hhw hw_mem
  rw [psiHilferDeriv_def]
  have hd_eq : ∀ s ∈ Ioo a b,
      (deriv Ψ s)⁻¹ • deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a
        (psiRiemannLiouvilleIntegral Ψ μ a h)) s =
        deriv (riemannLiouvilleIntegral q (Ψ a) hw) (Ψ s) := fun s hs ↦
    inv_deriv_smul_deriv_eq_deriv_comp_invFun hΨ hs
      (fun r hr ↦ hI_eq r (Ioo_subset_Icc_self hr)) (hdiff_s s hs)
  have hΨt_oo : Ψ t ∈ Ioo (Ψ a) (Ψ b) :=
    hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · rw [zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, hd_eq t ht]
    have hq1 : q = 1 := by dsimp only [q]; ring
    rw [hq1]
    have hev : riemannLiouvilleIntegral 1 (Ψ a) hw =ᶠ[𝓝 (Ψ t)] fun y ↦ ∫ u in (Ψ a)..y, hw u := by
      filter_upwards [isOpen_Ioo.mem_nhds hΨt_oo] with y hy
      rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy.1.le]
    rw [hev.deriv_eq,
      (intervalIntegral.integral_hasDerivAt_right
        ((hhw_cont.mono (Icc_subset_Icc_right hΨt_oo.2.le)).intervalIntegrable_of_Icc hΨt_oo.1.le)
        ((hhw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (Ψ t) hΨt_oo)
        (hhw_cont.continuousAt (Icc_mem_nhds hΨt_oo.1 hΨt_oo.2))).deriv]
    simp only [hw, Function.comp_apply, hΨ.invFun_apply (Ioo_subset_Icc_self ht)]
  · have hνμ : 0 < ν * (1 - μ) := mul_pos hν_pos (sub_pos.mpr hμ₁)
    have hνμ_lt : ν * (1 - μ) < 1 := by nlinarith
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos hνμ,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
        (Ioo_subset_Icc_self ht)]
    have hc : riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
        ((fun s ↦ (deriv Ψ s)⁻¹ •
          deriv (unitalPsiRiemannLiouvilleIntegral Ψ ((1 - ν) * (1 - μ)) a
            (psiRiemannLiouvilleIntegral Ψ μ a h)) s) ∘ IsPsiScale.invFun Ψ a b) (Ψ t) =
        riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
          (riemannLiouvilleDeriv (ν * (1 - μ)) (Ψ a) hw) (Ψ t) := by
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      have hu_ab : u ∈ Ioo (Ψ a) (Ψ b) := ⟨hu.1, hu.2.trans hΨt_oo.2⟩
      have hs := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hu_ab
      simp only [Function.comp_apply, hd_eq _ hs, hΨ.apply_invFun (Ioo_subset_Icc_self hu_ab),
        riemannLiouvilleDeriv_def, q]
    rw [hc]
    have hcongr_rl : riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
        (riemannLiouvilleDeriv (ν * (1 - μ)) (Ψ a) hw) (Ψ t) =
        riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
          (fun u ↦ caputoDeriv (ν * (1 - μ)) (Ψ a) hw u +
            ((u - Ψ a) ^ (-(ν * (1 - μ))) / Real.Gamma (1 - ν * (1 - μ))) • hw (Ψ a)) (Ψ t) := by
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      exact riemannLiouvilleDeriv_eq_caputoDeriv_add hνμ_lt hhw ⟨hu.1, hu.2.trans hΨt_oo.2⟩
    rw [hcongr_rl]
    have hg_cont : ContinuousOn (derivWithin hw (Icc (Ψ a) (Ψ b))) (Icc (Ψ a) (Ψ b)) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hΨ.map_lt)).mp hhw).2
    have hcap_cont : ContinuousOn (caputoDeriv (ν * (1 - μ)) (Ψ a) hw) (Icc (Ψ a) (Ψ b)) := by
      refine (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hνμ_lt) hΨ.map_lt.le hg_cont).congr
        fun u hu ↦ ?_
      rw [caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun z hz ↦ ?_
      exact (derivWithin_of_mem_nhds (f := hw) (Icc_mem_nhds hz.1 (hz.2.trans_le hu.2))).symm
    have hint1 : RiemannLiouvilleIntegrable (ν * (1 - μ)) (Ψ a)
        (caputoDeriv (ν * (1 - μ)) (Ψ a) hw) (Ψ t) :=
      ContinuousOn.riemannLiouvilleIntegrable hνμ
        (hcap_cont.mono (Icc_subset_Icc_right hΨt_oo.2.le))
    have hint2 : RiemannLiouvilleIntegrable (ν * (1 - μ)) (Ψ a)
        (fun u ↦ ((u - Ψ a) ^ (-(ν * (1 - μ))) / Real.Gamma (1 - ν * (1 - μ))) • hw (Ψ a))
        (Ψ t) :=
      riemannLiouvilleIntegrable_of_memWeightedContinuousOn hνμ hνμ_lt
        ((memWeightedContinuousOn_sub_rpow_smul (δ := 1 - ν * (1 - μ)) (by linarith)
          ((Real.Gamma (1 - ν * (1 - μ)))⁻¹ • hw (Ψ a))).congr fun z _ ↦ by
            dsimp only
            rw [smul_smul, div_eq_mul_inv, show 1 - ν * (1 - μ) - 1 = -(ν * (1 - μ)) by ring])
        (Ioo_subset_Icc_self hΨt_oo)
    change riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
      (caputoDeriv (ν * (1 - μ)) (Ψ a) hw +
        fun u ↦ ((u - Ψ a) ^ (-(ν * (1 - μ))) / Real.Gamma (1 - ν * (1 - μ))) • hw (Ψ a))
      (Ψ t) = h t
    rw [riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_caputoDeriv hνμ hνμ_lt hhw (Ioo_subset_Icc_self hΨt_oo)]
    have hterm2 : riemannLiouvilleIntegral (ν * (1 - μ)) (Ψ a)
        (fun u ↦ ((u - Ψ a) ^ (-(ν * (1 - μ))) / Real.Gamma (1 - ν * (1 - μ))) • hw (Ψ a))
        (Ψ t) = hw (Ψ a) := by
      have h1 := riemannLiouvilleIntegral_sub_rpow_div_gamma_smul (E := E) (γ := 1 - ν * (1 - μ))
        (sub_pos.mpr hνμ_lt) (by linarith) hΨt_oo.1 (hw (Ψ a))
      simpa [show 1 - (1 - ν * (1 - μ)) = ν * (1 - μ) by ring,
        show (1 - ν * (1 - μ)) - 1 = -(ν * (1 - μ)) by ring] using h1
    rw [hterm2, sub_add_cancel]
    simp only [hw, Function.comp_apply, hΨ.invFun_apply (Ioo_subset_Icc_self ht)]

end Complete

end PsiCauchyVolterra

end PaperLib.MeasureTheory
