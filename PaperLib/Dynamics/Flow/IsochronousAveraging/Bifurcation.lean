module

public import PaperLib.Dynamics.Flow.IsochronousAveraging.ParametricFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Isochronous Averaging: Hadamard Desingularization and Malkin's Bifurcation Theorem

Hadamard divided-slope desingularization and the Malkin--Buic\u{a}--Fran\c{c}oise--Llibre
first-order isochronous averaging bifurcation theorem on Banach spaces:

1. **Hadamard divided-slope integral (`PaperLib.Dynamics.hadamardDividedSlope`)**: for a map
   $R : P \times \mathbb{R} \to Y$ vanishing along $P \times \{0\}$, the integral
   $G(p, \varepsilon) = \int_0^1 \partial_\varepsilon R(p, \tau\varepsilon)\,d\tau$ satisfies
   $\varepsilon \, G(p, \varepsilon) = R(p, \varepsilon)$ on open strips
   $W \times (-\delta, \delta)$ and retains $C^1$ regularity whenever $R$ is of class $C^2$.
2. **Malkin--Buic\u{a}--Fran\c{c}oise--Llibre bifurcation theorem
   (`PaperLib.Dynamics.exists_isOpen_malkinBifurcation`)**: treating the inverse monodromy
   operator $Q \in \mathcal{L}(E_1 \times E_2, E_1 \times E_2)$ as an independent auxiliary
   variable during the $C^2$ Lyapunov--Schmidt reduction preserves $C^2$ regularity of the reduced
   $E_1$-residual prior to Hadamard desingularization, allowing the $C^1$ family
   $\alpha \mapsto \mathcal{M}_\alpha(T)^{-1}$ to be substituted without loss of differentiability
   and yielding a $C^1$ branch of initial conditions $z(\varepsilon) \to (a, \beta_0(a))$ of unique
   local $C^2$ $T$-periodic orbits for $\varepsilon \in (0, \varepsilon_1)$.
3. **Full-dimensional specialization
   (`PaperLib.Dynamics.exists_isOpen_fullDimensionalAveraging`)**: specializing the split product
   $E_1 \times E_2$ to $E \times \mathrm{PUnit}$ eliminates the transverse monodromy block
   hypotheses and establishes persistence of $T$-periodic orbits from simple zeros of
   $\mathcal{F}_{\mathrm{full}}$ on open isochronous domains.

## Main declarations

- `PaperLib.Dynamics.hadamardDividedSlope`, `PaperLib.Dynamics.hadamardDividedSlope_def`,
  `PaperLib.Dynamics.hadamardDividedSlope_zero_right`,
  `PaperLib.Dynamics.hadamardDividedSlope_eq_integral_fderiv`,
  `PaperLib.Dynamics.smul_hadamardDividedSlope_eq`,
  `PaperLib.Dynamics.contDiffOn_one_hadamardDividedSlope`: Hadamard divided-slope integral,
  factorization $\varepsilon \, G(p, \varepsilon) = R(p, \varepsilon)$, and $C^2 \mapsto C^1$
  regularity preservation.
- `PaperLib.Dynamics.exists_isOpen_malkinBifurcation`: Malkin--Buic\u{a}--Fran\c{c}oise--Llibre
  first-order isochronous averaging bifurcation theorem on Banach spaces.
- `PaperLib.Dynamics.exists_isOpen_fullDimensionalAveraging`: full-dimensional specialization of
  Malkin's isochronous averaging bifurcation theorem on unsplit Banach spaces.

## References

* Clara Cufí-Cabré, Jaume Llibre, *Limit cycles of linear vector fields on $(\mathbb{S}^2)^m
  \times \mathbb{R}^n$*, arXiv:2207.07006 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContDiff Topology

namespace PaperLib.Dynamics

/-! ### Hadamard divided-slope integral -/

noncomputable section HadamardDividedSlope

section HadamardRaw

variable {P Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Hadamard divided-slope integral
$G(p, \varepsilon) = \int_0^1 \partial_\varepsilon R(p, \tau\varepsilon)\,d\tau$ desingularizing
a map $R : P \times \mathbb{R} \to Y$ vanishing at $\varepsilon = 0$. -/
def hadamardDividedSlope (R : P × ℝ → Y) (q : P × ℝ) : Y :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ (fun r : ℝ ↦ R (q.1, r)) (τ * q.2) 1

/-- Definitional unfolding of `PaperLib.Dynamics.hadamardDividedSlope`. -/
theorem hadamardDividedSlope_def (R : P × ℝ → Y) (q : P × ℝ) :
    hadamardDividedSlope R q =
      ∫ τ in (0 : ℝ)..1, fderiv ℝ (fun r : ℝ ↦ R (q.1, r)) (τ * q.2) 1 := by rfl

end HadamardRaw

private lemma prod_mul_mem_Ioo {P : Type*} {W : Set P} {δ τ ε : ℝ} {p : P}
    (hp : p ∈ W) (hε : ε ∈ Ioo (-δ) δ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (p, τ * ε) ∈ W ×ˢ Ioo (-δ) δ := by
  have hδ : 0 < δ := by linarith [hε.1, hε.2]
  refine ⟨hp, ?_, ?_⟩
  · rcases le_or_gt 0 ε with hge | hlt
    · exact (neg_lt_zero.2 hδ).trans_le (mul_nonneg hτ.1 hge)
    · have hmul : 1 * ε ≤ τ * ε := mul_le_mul_of_nonpos_right hτ.2 hlt.le
      linarith [hε.1]
  · rcases le_or_gt 0 ε with hge | hlt
    · have hmul : τ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hτ.2 hge
      linarith [hε.2]
    · exact (mul_nonpos_of_nonneg_of_nonpos hτ.1 hlt.le).trans_lt hδ

section HadamardNormed

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma fderiv_slice_right_eq {W : Set P} {δ r : ℝ} {R : P × ℝ → Y}
    (hW : IsOpen W) (hR : DifferentiableOn ℝ R (W ×ˢ Ioo (-δ) δ))
    {p : P} (hmem : (p, r) ∈ W ×ˢ Ioo (-δ) δ) :
    fderiv ℝ (fun t : ℝ ↦ R (p, t)) r 1 = fderiv ℝ R (p, r) (0, 1) := by
  have hd : DifferentiableAt ℝ R (p, r) :=
    (hR _ hmem).differentiableAt ((hW.prod isOpen_Ioo).mem_nhds hmem)
  have hcomp : HasFDerivAt (fun t : ℝ ↦ R (p, t))
      ((fderiv ℝ R (p, r)).comp (ContinuousLinearMap.inr ℝ P ℝ)) r :=
    hd.hasFDerivAt.comp r ((hasFDerivAt_const p r).prodMk (hasFDerivAt_id r))
  rw [hcomp.fderiv]
  rfl

/-- On an open strip $W \times (-\delta, \delta)$ where $R$ is differentiable, the directional
derivative in `PaperLib.Dynamics.hadamardDividedSlope` coincides with
$D R(p, \tau\varepsilon)(0, 1)$. -/
theorem hadamardDividedSlope_eq_integral_fderiv {W : Set P} {δ : ℝ} {R : P × ℝ → Y}
    (hW : IsOpen W) (hR : DifferentiableOn ℝ R (W ×ˢ Ioo (-δ) δ))
    {q : P × ℝ} (hq : q ∈ W ×ˢ Ioo (-δ) δ) :
    hadamardDividedSlope R q = ∫ τ in (0 : ℝ)..1, fderiv ℝ R (q.1, τ * q.2) (0, 1) := by
  rw [hadamardDividedSlope_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ
  exact fderiv_slice_right_eq hW hR (prod_mul_mem_Ioo hq.1 hq.2 hτ)

/-- **$C^1$ regularity of the Hadamard divided-slope integral.** If $W \subseteq P$ is open,
$\delta > 0$, and $R : P \times \mathbb{R} \to Y$ is of class $C^2$ on $W \times (-\delta, \delta)$,
then `PaperLib.Dynamics.hadamardDividedSlope R` is of class $C^1$ on
$W \times (-\delta, \delta)$. -/
theorem contDiffOn_one_hadamardDividedSlope {W : Set P} {δ : ℝ} {R : P × ℝ → Y}
    (hW : IsOpen W) (_hδ : 0 < δ) (hR : ContDiffOn ℝ 2 R (W ×ˢ Ioo (-δ) δ)) :
    ContDiffOn ℝ 1 (hadamardDividedSlope R) (W ×ˢ Ioo (-δ) δ) := by
  let Ω : Set (P × ℝ) := W ×ˢ Ioo (-δ) δ
  have hΩ : IsOpen Ω := hW.prod isOpen_Ioo
  have hDR : ContDiffOn ℝ 1 (fderiv ℝ R) Ω := hR.fderiv_of_isOpen hΩ (m := 1) (by norm_num)
  let f : (P × ℝ) → ℝ → Y := fun q τ ↦ fderiv ℝ R (q.1, τ * q.2) (0, 1)
  have hf_smooth : ContDiffOn ℝ 1 (Function.uncurry f) (Ω ×ˢ Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ Y ((0 : P), (1 : ℝ))).contDiff.comp_contDiffOn
      (hDR.comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn
        fun p hp ↦ prod_mul_mem_Ioo hp.1.1 hp.1.2 hp.2))
  have h_param : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ ∫ τ in Ioc (0 : ℝ) 1, f q τ) Ω :=
    hf_smooth.parametric_integral hΩ isCompact_Icc Ioc_subset_Icc_self (by simp)
  refine h_param.congr fun q hq ↦ ?_
  rw [hadamardDividedSlope_eq_integral_fderiv hW (hR.differentiableOn (by norm_num)) hq,
    intervalIntegral.integral_of_le zero_le_one]

end HadamardNormed

section HadamardComplete

variable {P Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- At $\varepsilon = 0$, the Hadamard divided-slope integral reduces to the right-slot partial
derivative $\partial_\varepsilon R(p, 0)$. -/
@[simp, grind =]
theorem hadamardDividedSlope_zero_right (R : P × ℝ → Y) (p : P) :
    hadamardDividedSlope R (p, 0) = fderiv ℝ (fun r : ℝ ↦ R (p, r)) 0 1 := by
  simp [hadamardDividedSlope]

section HadamardCompleteNormed

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Hadamard factorization identity.** If $W \subseteq P$ is open, $\delta > 0$,
$R : P \times \mathbb{R} \to Y$ is of class $C^1$ on $W \times (-\delta, \delta)$, and
$R(p, 0) = 0$ for all $p \in W$, then $\varepsilon \, G(p, \varepsilon) = R(p, \varepsilon)$ for
every $(p, \varepsilon) \in W \times (-\delta, \delta)$. -/
theorem smul_hadamardDividedSlope_eq {W : Set P} {δ : ℝ} {R : P × ℝ → Y}
    (hW : IsOpen W) (_hδ : 0 < δ) (hR : ContDiffOn ℝ 1 R (W ×ˢ Ioo (-δ) δ))
    (hR0 : ∀ p ∈ W, R (p, 0) = 0) {p : P} {ε : ℝ} (hp : p ∈ W) (hε : ε ∈ Ioo (-δ) δ) :
    ε • hadamardDividedSlope R (p, ε) = R (p, ε) := by
  let Ω : Set (P × ℝ) := W ×ˢ Ioo (-δ) δ
  have hΩ : IsOpen Ω := hW.prod isOpen_Ioo
  have hDR_cont : ContinuousOn (fderiv ℝ R) Ω :=
    (hR.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
  have hDiff : DifferentiableOn ℝ R Ω := hR.differentiableOn (by norm_num)
  have h_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ R (p, s * ε)) (ε • fderiv ℝ R (p, τ * ε) (0, 1)) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hmem := prod_mul_mem_Ioo hp hε hτ
    have hdR : DifferentiableAt ℝ R (p, τ * ε) :=
      (hR.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)
    have hφ : HasFDerivAt (fun r : ℝ ↦ R (p, r))
        ((fderiv ℝ R (p, τ * ε)).comp (ContinuousLinearMap.inr ℝ P ℝ)) (τ * ε) :=
      hdR.hasFDerivAt.comp (τ * ε)
        ((hasFDerivAt_const p (τ * ε)).prodMk (hasFDerivAt_id (τ * ε)))
    have hφ_deriv : HasDerivAt (fun r : ℝ ↦ R (p, r)) (fderiv ℝ R (p, τ * ε) (0, 1)) (τ * ε) := by
      have hd1 := hφ.hasDerivAt
      simpa using hd1
    have hcomp := hφ_deriv.scomp τ ((hasDerivAt_id τ).mul_const ε)
    refine hcomp.congr_deriv ?_
    change (1 * ε) • fderiv ℝ R (p, τ * ε) (0, 1) = _
    rw [one_mul]
  have hint_eq : (∫ τ in (0 : ℝ)..1, ε • fderiv ℝ (fun r : ℝ ↦ R (p, r)) (τ * ε) 1) =
      ∫ τ in (0 : ℝ)..1, ε • fderiv ℝ R (p, τ * ε) (0, 1) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    rw [fderiv_slice_right_eq hW hDiff (prod_mul_mem_Ioo hp hε hτ)]
  have hcont_int : ContinuousOn (fun τ : ℝ ↦ ε • fderiv ℝ R (p, τ * ε) (0, 1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.smul
      (((ContinuousLinearMap.apply ℝ Y ((0 : P), (1 : ℝ))).continuous.comp_continuousOn
        (hDR_cont.comp ((continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn)
          fun τ hτ ↦ prod_mul_mem_Ioo hp hε hτ)))
  rw [hadamardDividedSlope_def, ← intervalIntegral.integral_smul, hint_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hcont_int.intervalIntegrable]
  simp [hR0 p hp]

end HadamardCompleteNormed

end HadamardComplete

end HadamardDividedSlope

/-! ### Malkin--Buic\u{a}--Fran\c{c}oise--Llibre isochronous averaging bifurcation theorem -/

noncomputable section MalkinBifurcation

private lemma continuous_fderiv_fiber_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set F} {F₀ : ℝ × F → F} {γ : ℝ → F}
    (hU : IsOpen U) (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hγ_mem : ∀ s, γ s ∈ U) (hγ_deriv : ∀ s, HasDerivAt γ (F₀ (s, γ s)) s) :
    Continuous fun s ↦ fderiv ℝ (fun x ↦ F₀ (s, x)) (γ s) := by
  have hDF₀ := (hF₀.fderiv_of_isOpen (isOpen_univ.prod hU) (m := 0) (by simp)).continuousOn
  have hpt : ∀ s, fderiv ℝ (fun x ↦ F₀ (s, x)) (γ s) =
      (fderiv ℝ F₀ (s, γ s)).comp (ContinuousLinearMap.inr ℝ ℝ F) := fun s ↦ by
    have hd : DifferentiableAt ℝ F₀ (s, γ s) :=
      (hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hγ_mem s⟩)).differentiableAt
        (by simp)
    exact (hd.hasFDerivAt.comp (γ s)
      ((hasFDerivAt_const s (γ s)).prodMk (hasFDerivAt_id _))).fderiv
  simp_rw [hpt]
  exact ((ContinuousLinearMap.compL ℝ F (ℝ × F) F).flip
    (ContinuousLinearMap.inr ℝ ℝ F)).continuous.comp
      (hDF₀.comp_continuous (continuous_id.prodMk
        (continuous_iff_continuousAt.2 fun s ↦ (hγ_deriv s).continuousAt))
        fun s ↦ ⟨trivial, hγ_mem s⟩)

section ProductBifurcation

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

private lemma malkin_stroboscopic_jets
    {U : Set (E₁ × E₂)} {V : Set E₁} {T ε₀ : ℝ} {a : E₁}
    {β₀ : E₁ → E₂} {F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂} {F₂ : ℝ × (E₁ × E₂) × ℝ → E₁ × E₂}
    {x₀ : E₁ → ℝ → E₁ × E₂}
    (hU : IsOpen U) (hV : IsOpen V) (ha : a ∈ V) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hβ₀ : ContDiffOn ℝ 2 β₀ V)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_init : ∀ α ∈ V, x₀ α 0 = (α, β₀ α))
    (hx₀_per : ∀ α ∈ V, Function.Periodic (x₀ α) T)
    (hx₀_mem : ∀ α ∈ V, ∀ t, x₀ α t ∈ U)
    (hx₀_deriv : ∀ α ∈ V, ∀ t, HasDerivAt (x₀ α) (F₀ (t, x₀ α t)) t) :
    ∃ (W₀ : Set (E₁ × E₂)) (V₀ : Set E₁) (W₂ : Set E₂) (δ₀ : ℝ),
      IsOpen W₀ ∧ W₀ ⊆ U ∧ IsOpen V₀ ∧ a ∈ V₀ ∧ V₀ ⊆ V ∧
      IsOpen W₂ ∧ β₀ a ∈ W₂ ∧ V₀ ×ˢ W₂ ⊆ W₀ ∧ (∀ α ∈ V₀, β₀ α ∈ W₂) ∧
      δ₀ ∈ Ioo 0 ε₀ ∧
      ContDiffOn ℝ 2
        (fun q : E₁ × E₂ × ℝ ↦ poincareEndpoint F₀ F₁ F₂ T (x₀ a) ((q.1, q.2.1), q.2.2) -
          (q.1, q.2.1))
        (V₀ ×ˢ W₂ ×ˢ Ioo (-δ₀) δ₀) ∧
      (∀ α ∈ V₀,
        poincareEndpoint F₀ F₁ F₂ T (x₀ a) ((α, β₀ α), 0) - (α, β₀ α) = 0 ∧
        HasFDerivAt
          (fun z' : E₁ × E₂ ↦ poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z', 0) - z')
          (variationalPropagator F₀ (x₀ α) T - ContinuousLinearMap.id ℝ (E₁ × E₂))
          (α, β₀ α) ∧
        HasDerivAt
          (fun ε : ℝ ↦ poincareEndpoint F₀ F₁ F₂ T (x₀ a) ((α, β₀ α), ε) - (α, β₀ α))
          (variationalPropagator F₀ (x₀ α) T
            (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ x₀ α) (α, β₀ α))) 0) ∧
      (∀ (z : E₁ × E₂) (ε : ℝ), z ∈ W₀ → ε ∈ Ico 0 δ₀ →
        let x := parametricPerturbedCurve F₀ F₁ F₂ T (x₀ a) (z, ε)
        x 0 = z ∧ x T = poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z, ε) ∧
          (∀ t ∈ Icc 0 T, x t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
          (∀ t ∈ Ioo 0 T,
            HasDerivAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε)) t) ∧
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε))
              (Ici t) t) ∧
          (∀ y : ℝ → E₁ × E₂, y 0 = z → ContinuousOn y (Icc 0 T) →
            (∀ t ∈ Icc 0 T, y t ∈ U) →
            (∀ t ∈ Ico 0 T,
              HasDerivWithinAt y (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε))
                (Ici t) t) →
            EqOn y x (Icc 0 T) ∧ y T = poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z, ε))) := by
  obtain ⟨W₀, δ₀, hW₀_open, hx₀_W₀, hW₀_sub, hδ₀, -, hP_c2, htraj, -, hjets⟩ :=
    exists_isOpen_poincareEndpoint hU hT hε₀ hF₀ hF₁ hF₂ (hx₀_mem a ha) (hx₀_deriv a ha)
  have hza_W₀ : (a, β₀ a) ∈ W₀ := hx₀_init a ha ▸ hx₀_W₀
  have hnhds : W₀ ∈ 𝓝 (a, β₀ a) := hW₀_open.mem_nhds hza_W₀
  rw [nhds_prod_eq] at hnhds
  obtain ⟨V₀', hV₀', W₂', hW₂', hprod_sub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨W₂, hW₂_sub, hW₂_open, hβa_W₂⟩ := _root_.mem_nhds_iff.mp hW₂'
  have hβ_cont : ContinuousAt β₀ a := (hβ₀.contDiffAt (hV.mem_nhds ha)).continuousAt
  have hV_nhds : {α : E₁ | α ∈ V ∧ α ∈ V₀' ∧ β₀ α ∈ W₂} ∈ 𝓝 a :=
    Filter.inter_mem (hV.mem_nhds ha)
      (Filter.inter_mem hV₀' (hβ_cont.eventually (hW₂_open.mem_nhds hβa_W₂)))
  obtain ⟨V₀, hV₀_sub, hV₀_open, ha_V₀⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hV₀W₂_sub : V₀ ×ˢ W₂ ⊆ W₀ := fun q hq ↦
    hprod_sub ⟨(hV₀_sub hq.1).2.1, hW₂_sub hq.2⟩
  let P := poincareEndpoint F₀ F₁ F₂ T (x₀ a)
  have hH_c2 : ContDiffOn ℝ 2
      (fun q : E₁ × E₂ × ℝ ↦ P ((q.1, q.2.1), q.2.2) - (q.1, q.2.1))
      (V₀ ×ˢ W₂ ×ˢ Ioo (-δ₀) δ₀) := by
    have hmap : ContDiffOn ℝ 2 (fun q : E₁ × E₂ × ℝ ↦ ((q.1, q.2.1), q.2.2))
        (V₀ ×ˢ W₂ ×ˢ Ioo (-δ₀) δ₀) :=
      ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (hP_c2.comp hmap fun q hq ↦ ⟨hV₀W₂_sub ⟨hq.1, hq.2.1⟩, hq.2.2⟩).sub
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  refine ⟨W₀, V₀, W₂, δ₀, hW₀_open, hW₀_sub, hV₀_open, ha_V₀, fun α hα ↦ (hV₀_sub hα).1,
    hW₂_open, hβa_W₂, hV₀W₂_sub, fun α hα ↦ (hV₀_sub hα).2.2, hδ₀, hH_c2, ?_, htraj⟩
  intro α hα
  have hαV : α ∈ V := (hV₀_sub hα).1
  have hzα_W₀ : (α, β₀ α) ∈ W₀ := hV₀W₂_sub ⟨hα, (hV₀_sub hα).2.2⟩
  obtain ⟨hP0, hPz, hPε⟩ := hjets (α, β₀ α) hzα_W₀ (x₀ α) (hx₀_init α hαV)
    (hx₀_mem α hαV) (hx₀_deriv α hαV)
  have hxT : x₀ α T = (α, β₀ α) := by
    simpa [hx₀_init α hαV] using hx₀_per α hαV 0
  refine ⟨by rw [hP0, hxT, sub_self], ?_, ?_⟩
  · exact (hPz.sub (hasFDerivAt_id (α, β₀ α)))
  · exact hPε.sub_const (α, β₀ α)

private lemma malkin_reduced_bifurcation_c1
    {U : Set (E₁ × E₂)} {V : Set E₁} {T ε₀ : ℝ} {a : E₁}
    {β₀ : E₁ → E₂} {F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂} {F₂ : ℝ × (E₁ × E₂) × ℝ → E₁ × E₂}
    {x₀ : E₁ → ℝ → E₁ × E₂}
    (hU : IsOpen U) (hV : IsOpen V) (ha : a ∈ V) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hβ₀ : ContDiffOn ℝ 2 β₀ V)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_smooth : ContDiffOn ℝ 1 (Function.uncurry x₀) (V ×ˢ Icc 0 T))
    (hx₀_init : ∀ α ∈ V, x₀ α 0 = (α, β₀ α))
    (hx₀_per : ∀ α ∈ V, Function.Periodic (x₀ α) T)
    (hx₀_mem : ∀ α ∈ V, ∀ t, x₀ α t ∈ U)
    (hx₀_deriv : ∀ α ∈ V, ∀ t, HasDerivAt (x₀ α) (F₀ (t, x₀ α t)) t)
    (hUR : ∀ α ∈ V, monodromyUpperRight F₀ (x₀ α) T = 0)
    (hLR : (monodromyLowerRight F₀ (x₀ a) T).IsInvertible) :
    ∃ (W₀ : Set (E₁ × E₂)) (V₁ : Set E₁) (W₂ : Set E₂) (δ₀ δ₁ : ℝ)
      (B : (E₁ × ((E₁ × E₂) →L[ℝ] (E₁ × E₂))) × ℝ → E₂)
      (G : (E₁ × ((E₁ × E₂) →L[ℝ] (E₁ × E₂))) × ℝ → E₁),
      let Q₀ : E₁ → (E₁ × E₂) →L[ℝ] (E₁ × E₂) := fun α ↦ variationalPropagatorInv F₀ (x₀ α) T
      IsOpen W₀ ∧ W₀ ⊆ U ∧ IsOpen V₁ ∧ a ∈ V₁ ∧ V₁ ⊆ V ∧
      IsOpen W₂ ∧ β₀ a ∈ W₂ ∧ V₁ ×ˢ W₂ ⊆ W₀ ∧
      δ₀ ∈ Ioo 0 ε₀ ∧ 0 < δ₁ ∧ δ₁ < δ₀ ∧
      ContDiffOn ℝ 1 (fun q : E₁ × ℝ ↦ B ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ α ∈ V₁, B ((α, Q₀ α), 0) = β₀ α) ∧
      (∀ q ∈ V₁ ×ˢ Ioo (-δ₁) δ₁, B ((q.1, Q₀ q.1), q.2) ∈ W₂) ∧
      ContDiffOn ℝ 1 (fun q : E₁ × ℝ ↦ G ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ α ∈ V₁, G ((α, Q₀ α), 0) = malkinBifurcationMap F₀ F₁ T x₀ α) ∧
      (∀ (α' : E₁) (β' : E₂) (ε : ℝ), α' ∈ V₁ → β' ∈ W₂ → ε ∈ Ioo 0 δ₁ →
        (poincareEndpoint F₀ F₁ F₂ T (x₀ a) ((α', β'), ε) = (α', β') ↔
          β' = B ((α', Q₀ α'), ε) ∧ G ((α', Q₀ α'), ε) = 0)) ∧
      (∀ (z : E₁ × E₂) (ε : ℝ), z ∈ W₀ → ε ∈ Ico 0 δ₀ →
        let x := parametricPerturbedCurve F₀ F₁ F₂ T (x₀ a) (z, ε)
        x 0 = z ∧ x T = poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z, ε) ∧
          (∀ t ∈ Icc 0 T, x t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
          (∀ t ∈ Ioo 0 T,
            HasDerivAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε)) t) ∧
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε))
              (Ici t) t) ∧
          (∀ y : ℝ → E₁ × E₂, y 0 = z → ContinuousOn y (Icc 0 T) →
            (∀ t ∈ Icc 0 T, y t ∈ U) →
            (∀ t ∈ Ico 0 T,
              HasDerivWithinAt y (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε))
                (Ici t) t) →
            EqOn y x (Icc 0 T) ∧ y T = poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z, ε))) := by
  obtain ⟨W₀, V₀, W₂₀, δ₀, hW₀_open, hW₀_sub, hV₀_open, ha_V₀, hV₀_sub_V,
    hW₂₀_open, hβa_W₂₀, hV₀W₂₀_sub, hβ₀_V₀, hδ₀, hH_c2, hH_jets, htraj⟩ :=
    malkin_stroboscopic_jets hU hV ha hT hε₀ hβ₀ hF₀ hF₁ hF₂
      hx₀_init hx₀_per hx₀_mem hx₀_deriv
  let E := E₁ × E₂
  let Op := E →L[ℝ] E
  let Q₀ : E₁ → Op := fun α ↦ variationalPropagatorInv F₀ (x₀ α) T
  have hQ₀_c1 : ContDiffOn ℝ 1 Q₀ V :=
    contDiffOn_one_variationalPropagatorInv_family hV hU hT hF₀ hx₀_smooth hx₀_mem
      fun α hα ↦ continuous_iff_continuousAt.2 fun t ↦ (hx₀_deriv α hα t).continuousAt
  let P := poincareEndpoint F₀ F₁ F₂ T (x₀ a)
  let H : E₁ × E₂ × ℝ → E := fun q ↦ P ((q.1, q.2.1), q.2.2) - (q.1, q.2.1)
  let S_H : Set (E₁ × E₂ × ℝ) := V₀ ×ˢ W₂₀ ×ˢ Ioo (-δ₀) δ₀
  have hS_H_open : IsOpen S_H := hV₀_open.prod (hW₂₀_open.prod isOpen_Ioo)
  let Ψ : ((E₁ × Op) × ℝ) × E₂ → E₂ := fun q ↦ (q.1.1.2 (H (q.1.1.1, q.2, q.1.2))).2
  let S_Ψ : Set (((E₁ × Op) × ℝ) × E₂) := ((V₀ ×ˢ univ) ×ˢ Ioo (-δ₀) δ₀) ×ˢ W₂₀
  have hS_Ψ_open : IsOpen S_Ψ := (((hV₀_open.prod isOpen_univ).prod isOpen_Ioo).prod hW₂₀_open)
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ S_Ψ := by
    have hH_comp : ContDiffOn ℝ 2 (fun q : ((E₁ × Op) × ℝ) × E₂ ↦ H (q.1.1.1, q.2, q.1.2)) S_Ψ :=
      hH_c2.comp
        (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).contDiffOn)
        fun q hq ↦ ⟨hq.1.1.1, hq.2, hq.1.2⟩
    have happ : ContDiffOn ℝ 2
        (fun q : ((E₁ × Op) × ℝ) × E₂ ↦ q.1.1.2 (H (q.1.1.1, q.2, q.1.2))) S_Ψ :=
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).contDiffOn).clm_apply hH_comp
    exact contDiff_snd.contDiffOn.comp happ (mapsTo_univ _ _)
  let u_Ψ : ((E₁ × Op) × ℝ) × E₂ := (((a, Q₀ a), 0), β₀ a)
  have hu_Ψ_mem : u_Ψ ∈ S_Ψ :=
    ⟨⟨⟨ha_V₀, trivial⟩, neg_lt_zero.2 hδ₀.1, hδ₀.1⟩, hβa_W₂₀⟩
  have hΨ_base : Ψ u_Ψ = 0 := by
    dsimp [Ψ, u_Ψ, H]
    rw [(hH_jets a ha_V₀).1, map_zero]
    rfl
  have hΨ_inv : (fderiv ℝ Ψ u_Ψ ∘L ContinuousLinearMap.inr ℝ ((E₁ × Op) × ℝ) E₂).IsInvertible := by
    have hΨ_diff : DifferentiableAt ℝ Ψ u_Ψ :=
      (hΨ_c2.contDiffAt (hS_Ψ_open.mem_nhds hu_Ψ_mem)).differentiableAt (by simp)
    have hslice : HasFDerivAt (fun β' : E₂ ↦ Ψ (((a, Q₀ a), 0), β'))
        (fderiv ℝ Ψ u_Ψ ∘L ContinuousLinearMap.inr ℝ ((E₁ × Op) × ℝ) E₂) (β₀ a) :=
      hΨ_diff.hasFDerivAt.comp (β₀ a)
        ((hasFDerivAt_const ((a, Q₀ a), (0 : ℝ)) (β₀ a)).prodMk (hasFDerivAt_id (β₀ a)))
    have hHz := (hH_jets a ha_V₀).2.1
    have hHβ : HasFDerivAt (fun β' : E₂ ↦ H (a, β', 0))
        ((variationalPropagator F₀ (x₀ a) T - ContinuousLinearMap.id ℝ E).comp
          (ContinuousLinearMap.inr ℝ E₁ E₂)) (β₀ a) :=
      hHz.comp (β₀ a) ((hasFDerivAt_const a (β₀ a)).prodMk (hasFDerivAt_id (β₀ a)))
    have hlin : HasFDerivAt (fun w : E ↦ (Q₀ a w).2)
        ((ContinuousLinearMap.snd ℝ E₁ E₂).comp (Q₀ a)) (H (a, β₀ a, 0)) :=
      ((ContinuousLinearMap.snd ℝ E₁ E₂).comp (Q₀ a)).hasFDerivAt
    have heq_clm : fderiv ℝ Ψ u_Ψ ∘L ContinuousLinearMap.inr ℝ ((E₁ × Op) × ℝ) E₂ =
        monodromyLowerRight F₀ (x₀ a) T := by
      have hslice2 := hlin.comp (β₀ a) hHβ
      rw [hslice.unique hslice2]
      have hF₀_cont := continuous_fderiv_fiber_along hU hF₀ (hx₀_mem a ha) (hx₀_deriv a ha)
      ext v
      have h1 : (Q₀ a) ((variationalPropagator F₀ (x₀ a) T - ContinuousLinearMap.id ℝ E)
          (ContinuousLinearMap.inr ℝ E₁ E₂ v)) =
          (ContinuousLinearMap.id ℝ E - Q₀ a) (ContinuousLinearMap.inr ℝ E₁ E₂ v) := by
        simp only [sub_apply, map_sub]
        rw [variationalPropagatorInv_apply_apply hF₀_cont T]
        rfl
      rw [monodromyLowerRight_def, monodromyDefect_def]
      simp only [ContinuousLinearMap.comp_apply, h1]
      rfl
    rw [heq_clm]
    exact hLR
  have hΨ_at : ContDiffAt ℝ (2 : ℕ∞ω) Ψ u_Ψ := hΨ_c2.contDiffAt (hS_Ψ_open.mem_nhds hu_Ψ_mem)
  let B : (E₁ × Op) × ℝ → E₂ := hΨ_at.implicitFunction (by simp) hΨ_inv
  obtain ⟨O_B, hO_B_open, hu_O_B, hB_c2⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hΨ_c2 hS_Ψ_open hu_Ψ_mem (by simp) hΨ_inv
  have hB_base : B ((a, Q₀ a), 0) = β₀ a := hΨ_at.implicitFunction_apply_self (by simp) hΨ_inv
  have hB_cont : ContinuousAt B ((a, Q₀ a), 0) :=
    (hB_c2.contDiffAt (hO_B_open.mem_nhds hu_O_B)).continuousAt
  have hev_iff := hΨ_at.eventually_apply_eq_iff_implicitFunction (by simp) hΨ_inv
  rw [nhds_prod_eq] at hev_iff
  obtain ⟨W_αQ2, hW_αQ2, W_β2, hW_β2, hiff_sub⟩ := Filter.mem_prod_iff.mp hev_iff
  rw [nhds_prod_eq] at hW_αQ2
  obtain ⟨W_αQ2', hW_αQ2', E_ε2, hE_ε2, hW_αQ2'_sub⟩ := Filter.mem_prod_iff.mp hW_αQ2
  rw [nhds_prod_eq] at hW_αQ2'
  obtain ⟨W_α2, hW_α2, W_Q2, hW_Q2, hW_αQ2_sub⟩ := Filter.mem_prod_iff.mp hW_αQ2'
  obtain ⟨W₂, hW₂_sub, hW₂_open, hβa_W₂⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hW₂₀_open.mem_nhds hβa_W₂₀) hW_β2)
  have hev_B : ∀ᶠ p : (E₁ × Op) × ℝ in 𝓝 ((a, Q₀ a), 0),
      p ∈ O_B ∧ B p ∈ W₂ ∧ Ψ (p, B p) = 0 := by
    refine Filter.Eventually.and (hO_B_open.mem_nhds hu_O_B)
      (Filter.Eventually.and (hB_cont.eventually (hW₂_open.mem_nhds (hB_base ▸ hβa_W₂))) ?_)
    filter_upwards [hΨ_at.eventually_apply_implicitFunction (by simp) hΨ_inv] with p hp
    exact hp.trans hΨ_base
  rw [nhds_prod_eq] at hev_B
  obtain ⟨W_αQ, hW_αQ, E_ε, hE_ε, hW_αQE⟩ := Filter.mem_prod_iff.mp hev_B
  rw [nhds_prod_eq] at hW_αQ
  obtain ⟨W_α1, hW_α1, W_Q1, hW_Q1, hW_αQ_sub⟩ := Filter.mem_prod_iff.mp hW_αQ
  obtain ⟨E_ε', hE_ε'_sub, hE_ε'_open, h0_E_ε'⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem hE_ε hE_ε2)
  obtain ⟨U_Q, hU_Q_sub, hU_Q_open, hQa_UQ⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem hW_Q1 hW_Q2)
  have hQ₀_cont : ContinuousAt Q₀ a := (hQ₀_c1.contDiffAt (hV.mem_nhds ha)).continuousAt
  have hβ_cont : ContinuousAt β₀ a := (hβ₀.contDiffAt (hV.mem_nhds ha)).continuousAt
  have hV₁_nhds : {α : E₁ | α ∈ V₀ ∧ α ∈ W_α1 ∧ α ∈ W_α2 ∧
      Q₀ α ∈ U_Q ∧ β₀ α ∈ W₂} ∈ 𝓝 a :=
    Filter.inter_mem (hV₀_open.mem_nhds ha_V₀)
      (Filter.inter_mem hW_α1
        (Filter.inter_mem hW_α2
          (Filter.inter_mem (hQ₀_cont.eventually (hU_Q_open.mem_nhds hQa_UQ))
            (hβ_cont.eventually (hW₂_open.mem_nhds hβa_W₂)))))
  obtain ⟨V₁, hV₁_sub, hV₁_open, ha_V₁⟩ := _root_.mem_nhds_iff.mp hV₁_nhds
  obtain ⟨r_ε, hr_ε_pos, hr_ε_sub⟩ := Metric.mem_nhds_iff.mp (hE_ε'_open.mem_nhds h0_E_ε')
  let δ₁ := min (r_ε / 2) (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr_ε_pos) (half_pos hδ₀.1)
  have hδ₁_lt : δ₁ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀.1)
  have hε_in_E' : ∀ {ε}, ε ∈ Ioo (-δ₁) δ₁ → ε ∈ E_ε' := fun {ε} hε ↦ hr_ε_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : δ₁ ≤ r_ε / 2 := min_le_left _ _
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩)
  have hε_in_E : ∀ {ε}, ε ∈ Ioo (-δ₁) δ₁ → ε ∈ E_ε := fun hε ↦ (hE_ε'_sub (hε_in_E' hε)).1
  have hε_in_E2 : ∀ {ε}, ε ∈ Ioo (-δ₁) δ₁ → ε ∈ E_ε2 := fun hε ↦ (hE_ε'_sub (hε_in_E' hε)).2
  have hB_slice : ∀ α ∈ V₁, B ((α, Q₀ α), 0) = β₀ α := by
    intro α hα
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩
    have hiff := hiff_sub
      (⟨hW_αQ2'_sub ⟨hW_αQ2_sub ⟨(hV₁_sub hα).2.2.1, (hU_Q_sub (hV₁_sub hα).2.2.2.1).2⟩,
        hε_in_E2 h0_mem⟩,
      (hW₂_sub (hV₁_sub hα).2.2.2.2).2⟩ : (((α, Q₀ α), 0), β₀ α) ∈ W_αQ2 ×ˢ W_β2)
    have hΨ0 : Ψ (((α, Q₀ α), 0), β₀ α) = Ψ u_Ψ := by
      rw [hΨ_base]
      dsimp [Ψ, H]
      rw [(hH_jets α (hV₁_sub hα).1).1, map_zero]
      rfl
    exact hiff.1 hΨ0
  let R : (E₁ × Op) × ℝ → E₁ := fun q ↦ (q.1.2 (H (q.1.1, B q, q.2))).1
  let Ω_R : Set ((E₁ × Op) × ℝ) := (V₁ ×ˢ U_Q) ×ˢ Ioo (-δ₁) δ₁
  have hΩ_R_open : IsOpen Ω_R := (hV₁_open.prod hU_Q_open).prod isOpen_Ioo
  have hB_sub : ContDiffOn ℝ 2 B Ω_R := hB_c2.mono fun q hq ↦
    (hW_αQE ⟨hW_αQ_sub ⟨(hV₁_sub hq.1.1).2.1, (hU_Q_sub hq.1.2).1⟩, hε_in_E hq.2⟩).1
  have hR_c2 : ContDiffOn ℝ 2 R Ω_R := by
    have hH_comp : ContDiffOn ℝ 2 (fun q : (E₁ × Op) × ℝ ↦ H (q.1.1, B q, q.2)) Ω_R :=
      hH_c2.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (hB_sub.prodMk contDiffOn_snd))
        fun q hq ↦ ⟨(hV₁_sub hq.1.1).1,
          (hW₂_sub (hW_αQE ⟨hW_αQ_sub ⟨(hV₁_sub hq.1.1).2.1, (hU_Q_sub hq.1.2).1⟩,
            hε_in_E hq.2⟩).2.1).1,
          ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    exact contDiff_fst.contDiffOn.comp
      (((contDiff_snd.comp contDiff_fst).contDiffOn).clm_apply hH_comp) (mapsTo_univ _ _)
  have hR0 : ∀ p ∈ V₁ ×ˢ U_Q, R (p, 0) = 0 := by
    intro p hp
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩
    have hiff := hiff_sub
      (⟨hW_αQ2'_sub ⟨hW_αQ2_sub ⟨(hV₁_sub hp.1).2.2.1, (hU_Q_sub hp.2).2⟩, hε_in_E2 h0_mem⟩,
        (hW₂_sub (hV₁_sub hp.1).2.2.2.2).2⟩ : ((p, 0), β₀ p.1) ∈ W_αQ2 ×ˢ W_β2)
    have hΨ0 : Ψ ((p, 0), β₀ p.1) = Ψ u_Ψ := by
      rw [hΨ_base]
      dsimp [Ψ, H]
      rw [(hH_jets p.1 (hV₁_sub hp.1).1).1, map_zero]
      rfl
    have hBp : B (p, 0) = β₀ p.1 := hiff.1 hΨ0
    dsimp [R, H]
    rw [hBp, (hH_jets p.1 (hV₁_sub hp.1).1).1, map_zero]
    rfl
  let G : (E₁ × Op) × ℝ → E₁ := hadamardDividedSlope R
  have hG_c1 : ContDiffOn ℝ 1 G Ω_R :=
    contDiffOn_one_hadamardDividedSlope (hV₁_open.prod hU_Q_open) hδ₁_pos hR_c2
  have hG_base : ∀ α ∈ V₁, G ((α, Q₀ α), 0) = malkinBifurcationMap F₀ F₁ T x₀ α := by
    intro α hα
    dsimp [G]
    rw [hadamardDividedSlope_zero_right]
    let b : ℝ → E₂ := fun r ↦ B ((α, Q₀ α), r)
    have hbase_mem : ((α, Q₀ α), (0 : ℝ)) ∈ Ω_R :=
      ⟨⟨hα, (hV₁_sub hα).2.2.2.1⟩, neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩
    have hb_diff : DifferentiableAt ℝ b 0 :=
      ((hB_sub.contDiffAt (hΩ_R_open.mem_nhds hbase_mem)).differentiableAt (by simp)).comp (0 : ℝ)
        ((differentiableAt_const (α, Q₀ α)).prodMk differentiableAt_id)
    have hb0 : b 0 = β₀ α := hB_slice α hα
    have hH_base_mem : (α, β₀ α, (0 : ℝ)) ∈ S_H :=
      ⟨(hV₁_sub hα).1, hβ₀_V₀ α (hV₁_sub hα).1, neg_lt_zero.2 hδ₀.1, hδ₀.1⟩
    have hH_diff : DifferentiableAt ℝ H (α, β₀ α, 0) :=
      (hH_c2.contDiffAt (hS_H_open.mem_nhds hH_base_mem)).differentiableAt (by simp)
    have hH_diff' : DifferentiableAt ℝ H (α, b 0, 0) := hb0.symm ▸ hH_diff
    have hcurve_deriv : HasDerivAt (fun r : ℝ ↦ (α, b r, r)) (0, deriv b 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) α).prodMk (hb_diff.hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)))
    have hH_comp_deriv : HasDerivAt (fun r : ℝ ↦ H (α, b r, r))
        (fderiv ℝ H (α, β₀ α, 0) (0, deriv b 0, 1)) 0 := by
      have hd := hH_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve_deriv
      rw [hb0] at hd
      exact hd
    let projQ : E →L[ℝ] E₁ := (ContinuousLinearMap.fst ℝ E₁ E₂).comp (Q₀ α)
    have hR_deriv : HasDerivAt (fun r : ℝ ↦ R ((α, Q₀ α), r))
        (projQ (fderiv ℝ H (α, β₀ α, 0) (0, deriv b 0, 1))) 0 :=
      ((ContinuousLinearMap.fst ℝ E₁ E₂).comp (Q₀ α)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hH_comp_deriv
    have hsplit : ((0 : E₁), deriv b 0, (1 : ℝ)) =
        ((0 : E₁), deriv b 0, (0 : ℝ)) + ((0 : E₁), (0 : E₂), (1 : ℝ)) := by
      ext <;> simp
    have hHz := (hH_jets α (hV₁_sub hα).1).2.1
    have hH_z_comp : HasFDerivAt (fun z' : E₁ × E₂ ↦ H (z'.1, z'.2, 0))
        ((fderiv ℝ H (α, β₀ α, 0)).comp
          ((ContinuousLinearMap.fst ℝ E₁ E₂).prod
            ((ContinuousLinearMap.snd ℝ E₁ E₂).prod (0 : (E₁ × E₂) →L[ℝ] ℝ)))) (α, β₀ α) :=
      hH_diff.hasFDerivAt.comp (α, β₀ α)
        ((ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.prodMk
          ((ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.prodMk
            (hasFDerivAt_const (0 : ℝ) (α, β₀ α))))
    have h_dir1 : fderiv ℝ H (α, β₀ α, 0) (0, deriv b 0, 0) =
        (variationalPropagator F₀ (x₀ α) T - ContinuousLinearMap.id ℝ E)
          (ContinuousLinearMap.inr ℝ E₁ E₂ (deriv b 0)) :=
      DFunLike.congr_fun (hH_z_comp.unique hHz) (0, deriv b 0)
    have hcurve0 : HasDerivAt (fun r : ℝ ↦ (α, β₀ α, r)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) α).prodMk
        ((hasDerivAt_const (0 : ℝ) (β₀ α)).prodMk (hasDerivAt_id (0 : ℝ)))
    have hH_ε_comp : HasDerivAt (fun r : ℝ ↦ H (α, β₀ α, r))
        (fderiv ℝ H (α, β₀ α, 0) (0, 0, 1)) 0 :=
      hH_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve0
    have h_dir2 : fderiv ℝ H (α, β₀ α, 0) (0, 0, 1) =
        variationalPropagator F₀ (x₀ α) T
          (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ x₀ α) (α, β₀ α)) :=
      hH_ε_comp.unique (hH_jets α (hV₁_sub hα).1).2.2
    have hF₀_cont := continuous_fderiv_fiber_along hU hF₀
      (hx₀_mem α (hV₀_sub_V (hV₁_sub hα).1)) (hx₀_deriv α (hV₀_sub_V (hV₁_sub hα).1))
    rw [HasFDerivAt.fderiv hR_deriv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hsplit, map_add, map_add, h_dir1, h_dir2]
    have hterm1 : projQ ((variationalPropagator F₀ (x₀ α) T - ContinuousLinearMap.id ℝ E)
        (ContinuousLinearMap.inr ℝ E₁ E₂ (deriv b 0))) = 0 := by
      have hsub : Q₀ α ((variationalPropagator F₀ (x₀ α) T - ContinuousLinearMap.id ℝ E)
          (ContinuousLinearMap.inr ℝ E₁ E₂ (deriv b 0))) =
          monodromyDefect F₀ (x₀ α) T (ContinuousLinearMap.inr ℝ E₁ E₂ (deriv b 0)) := by
        rw [monodromyDefect_def]
        simp only [Q₀, sub_apply, map_sub]
        rw [variationalPropagatorInv_apply_apply hF₀_cont T]
        rfl
      have hur := DFunLike.congr_fun (hUR α (hV₀_sub_V (hV₁_sub hα).1)) (deriv b 0)
      rw [monodromyUpperRight_def] at hur
      change (Q₀ α ((variationalPropagator F₀ (x₀ α) T - ContinuousLinearMap.id ℝ E)
        (ContinuousLinearMap.inr ℝ E₁ E₂ (deriv b 0)))).1 = 0
      rw [hsub]
      simpa using hur
    have hterm2 : projQ (variationalPropagator F₀ (x₀ α) T
        (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ x₀ α) (α, β₀ α))) =
        malkinBifurcationMap F₀ F₁ T x₀ α := by
      change (Q₀ α (variationalPropagator F₀ (x₀ α) T
        (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ x₀ α) (α, β₀ α)))).1 = _
      rw [variationalPropagatorInv_apply_apply hF₀_cont T,
        malkinFullBifurcationMap_def, malkinBifurcationMap_def]
    rw [hterm1, hterm2, zero_add]
  have hQ₀_sub_c1 : ContDiffOn ℝ 1 Q₀ V₁ := hQ₀_c1.mono fun α hα ↦ hV₀_sub_V (hV₁_sub hα).1
  have hlift_c1 : ContDiffOn ℝ 1 (fun q : E₁ × ℝ ↦ ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) :=
    (contDiffOn_fst.prodMk (hQ₀_sub_c1.comp contDiffOn_fst
      fun (q : E₁ × ℝ) (hq : q ∈ V₁ ×ˢ Ioo (-δ₁) δ₁) ↦ hq.1)).prodMk contDiffOn_snd
  have hlift_maps : MapsTo (fun q : E₁ × ℝ ↦ ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) Ω_R :=
    fun (q : E₁ × ℝ) (hq : q ∈ V₁ ×ˢ Ioo (-δ₁) δ₁) ↦ ⟨⟨hq.1, (hV₁_sub hq.1).2.2.2.1⟩, hq.2⟩
  have hBQ_c1 : ContDiffOn ℝ 1 (fun q : E₁ × ℝ ↦ B ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) :=
    (hB_sub.of_le (by norm_num)).comp hlift_c1 hlift_maps
  have hGQ_c1 : ContDiffOn ℝ 1 (fun q : E₁ × ℝ ↦ G ((q.1, Q₀ q.1), q.2)) (V₁ ×ˢ Ioo (-δ₁) δ₁) :=
    hG_c1.comp hlift_c1 hlift_maps
  have hB_mem_W₂ : ∀ q ∈ V₁ ×ˢ Ioo (-δ₁) δ₁, B ((q.1, Q₀ q.1), q.2) ∈ W₂ := by
    intro (q : E₁ × ℝ) hq
    exact (hW_αQE
      (⟨hW_αQ_sub ⟨(hV₁_sub hq.1).2.1, (hU_Q_sub (hV₁_sub hq.1).2.2.2.1).1⟩,
        hε_in_E hq.2⟩ : ((q.1, Q₀ q.1), q.2) ∈ W_αQ ×ˢ E_ε)).2.1
  have hW₂_sub_W₂₀ : W₂ ⊆ W₂₀ := fun β hβ ↦ (hW₂_sub hβ).1
  refine ⟨W₀, V₁, W₂, δ₀, δ₁, B, G, hW₀_open, hW₀_sub, hV₁_open, ha_V₁,
    fun α hα ↦ hV₀_sub_V (hV₁_sub hα).1, hW₂_open, hβa_W₂,
    fun z hz ↦ hV₀W₂₀_sub ⟨(hV₁_sub hz.1).1, hW₂_sub_W₂₀ hz.2⟩,
    hδ₀, hδ₁_pos, hδ₁_lt, hBQ_c1, hB_slice, hB_mem_W₂, hGQ_c1, hG_base, ?_, htraj⟩
  intro α' β' ε hα' hβ' hε
  have hε_symm : ε ∈ Ioo (-δ₁) δ₁ := ⟨(neg_lt_zero.2 hδ₁_pos).trans hε.1, hε.2⟩
  have hiff_Ψ := hiff_sub
    (⟨hW_αQ2'_sub ⟨hW_αQ2_sub ⟨(hV₁_sub hα').2.2.1, (hU_Q_sub (hV₁_sub hα').2.2.2.1).2⟩,
      hε_in_E2 hε_symm⟩,
    (hW₂_sub hβ').2⟩ : (((α', Q₀ α'), ε), β') ∈ W_αQ2 ×ˢ W_β2)
  have hΨ_eq_iff : (Q₀ α' (H (α', β', ε))).2 = 0 ↔ B ((α', Q₀ α'), ε) = β' := by
    have : Ψ (((α', Q₀ α'), ε), β') = Ψ u_Ψ ↔ B ((α', Q₀ α'), ε) = β' := hiff_Ψ
    simpa [Ψ, hΨ_base] using this
  have hQ_inj : ∀ w : E, Q₀ α' w = 0 ↔ w = 0 := by
    intro w
    have hF₀_cont := continuous_fderiv_fiber_along hU hF₀
      (hx₀_mem α' (hV₀_sub_V (hV₁_sub hα').1)) (hx₀_deriv α' (hV₀_sub_V (hV₁_sub hα').1))
    constructor
    · intro hw
      have h1 := congrArg (variationalPropagator F₀ (x₀ α') T) hw
      rw [variationalPropagator_apply_inv_apply hF₀_cont T, map_zero] at h1
      exact h1
    · intro hw; simp [hw]
  have hR_sub : ContDiffOn ℝ 1 R Ω_R := hR_c2.of_le (by norm_num)
  have hsmul_G : ε • G ((α', Q₀ α'), ε) = R ((α', Q₀ α'), ε) :=
    smul_hadamardDividedSlope_eq (hV₁_open.prod hU_Q_open) hδ₁_pos hR_sub hR0
      ⟨hα', (hV₁_sub hα').2.2.2.1⟩ hε_symm
  constructor
  · intro hfix
    have hH0 : H (α', β', ε) = 0 := sub_eq_zero.2 hfix
    have hQ0 : Q₀ α' (H (α', β', ε)) = 0 := by rw [hH0, map_zero]
    have hβ_eq : β' = B ((α', Q₀ α'), ε) := (hΨ_eq_iff.1 (by rw [hQ0]; rfl)).symm
    have hR0' : R ((α', Q₀ α'), ε) = 0 := by
      change (Q₀ α' (H (α', B ((α', Q₀ α'), ε), ε))).1 = 0
      rw [← hβ_eq, hQ0]
      rfl
    rw [hR0', smul_eq_zero] at hsmul_G
    exact ⟨hβ_eq, hsmul_G.resolve_left hε.1.ne'⟩
  · rintro ⟨hβ_eq, hG0⟩
    have hR0' : R ((α', Q₀ α'), ε) = 0 := by rw [← hsmul_G, hG0, smul_zero]
    have hQ1 : (Q₀ α' (H (α', β', ε))).1 = 0 := by
      rw [hβ_eq]
      exact hR0'
    have hQ2 : (Q₀ α' (H (α', β', ε))).2 = 0 := hΨ_eq_iff.2 hβ_eq.symm
    have hQ0 : Q₀ α' (H (α', β', ε)) = 0 := Prod.ext hQ1 hQ2
    exact sub_eq_zero.1 ((hQ_inj _).1 hQ0)

/-- **Malkin--Buic\u{a}--Fran\c{c}oise--Llibre Isochronous Averaging Bifurcation Theorem.**
Let $E_1, E_2$ be real Banach spaces, $T > 0$, $\varepsilon_0 > 0$, and $U \subseteq E_1 \times E_2$
open. Suppose $F_0, F_1 : \mathbb{R} \times (E_1 \times E_2) \to E_1 \times E_2$ are of class $C^2$
on $\mathbb{R} \times U$ and $T$-periodic in $t$, and
$F_2 : \mathbb{R} \times (E_1 \times E_2) \times \mathbb{R} \to E_1 \times E_2$ is of class $C^2$ on
$\mathbb{R} \times U \times [0, \varepsilon_0)$ and $T$-periodic in $t$. Suppose $V \subseteq E_1$
is open, $a \in V$, $\beta_0 : E_1 \to E_2$ is $C^2$ on $V$ with $(\alpha, \beta_0(\alpha)) \in U$,
and $x_0 : E_1 \to \mathbb{R} \to E_1 \times E_2$ is a $C^1$-parametrized family of $T$-periodic
solutions of $\dot{x} = F_0(t, x)$ in $U$ starting at $x_0(\alpha, 0) = (\alpha, \beta_0(\alpha))$.
If the upper-right monodromy defect block vanishes along $V$, the lower-right monodromy defect
block $\Delta_a(T)$ at $a$ is invertible, $\mathcal{F}(a) = 0$, and $D\mathcal{F}(a)$ is
invertible, then there exist an open neighborhood $W \subseteq U$ of $(a, \beta_0(a))$,
a radius $\varepsilon_1 \in (0, \varepsilon_0)$, and a $C^1$ curve
$z : (-\varepsilon_1, \varepsilon_1) \to W$ with $z(0) = (a, \beta_0(a))$ such that for every
perturbed system admits a unique $T$-periodic solution $x_\varepsilon$ in $U$ with
$x_\varepsilon(0) \in W$, which is of class $C^2$ and satisfies
$x_\varepsilon(0) = z(\varepsilon)$. -/
theorem exists_isOpen_malkinBifurcation
    {U : Set (E₁ × E₂)} {V : Set E₁} {T ε₀ : ℝ} {a : E₁}
    {β₀ : E₁ → E₂} {F₀ F₁ : ℝ × (E₁ × E₂) → E₁ × E₂} {F₂ : ℝ × (E₁ × E₂) × ℝ → E₁ × E₂}
    {x₀ : E₁ → ℝ → E₁ × E₂}
    (hU : IsOpen U) (hV : IsOpen V) (ha : a ∈ V) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hβ₀ : ContDiffOn ℝ 2 β₀ V) (hz₀_mem : ∀ α ∈ V, (α, β₀ α) ∈ U)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hF₀_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₀ (t, x)) T)
    (hF₁_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₁ (t, x)) T)
    (hF₂_per : ∀ x ∈ U, ∀ ε ∈ Ico 0 ε₀, Function.Periodic (fun t ↦ F₂ (t, x, ε)) T)
    (hx₀_smooth : ContDiffOn ℝ 1 (Function.uncurry x₀) (V ×ˢ Icc 0 T))
    (hx₀_init : ∀ α ∈ V, x₀ α 0 = (α, β₀ α))
    (hx₀_per : ∀ α ∈ V, Function.Periodic (x₀ α) T)
    (hx₀_mem : ∀ α ∈ V, ∀ t, x₀ α t ∈ U)
    (hx₀_deriv : ∀ α ∈ V, ∀ t, HasDerivAt (x₀ α) (F₀ (t, x₀ α t)) t)
    (hUR : ∀ α ∈ V, monodromyUpperRight F₀ (x₀ α) T = 0)
    (hLR : (monodromyLowerRight F₀ (x₀ a) T).IsInvertible)
    (hF_zero : malkinBifurcationMap F₀ F₁ T x₀ a = 0)
    (hDF_inv : (fderiv ℝ (malkinBifurcationMap F₀ F₁ T x₀) a).IsInvertible) :
    ∃ (W : Set (E₁ × E₂)) (ε₁ : ℝ) (z : ℝ → E₁ × E₂),
      IsOpen W ∧ (a, β₀ a) ∈ W ∧ W ⊆ U ∧ ε₁ ∈ Ioo 0 ε₀ ∧
      ContDiffOn ℝ 1 z (Ioo (-ε₁) ε₁) ∧ z 0 = (a, β₀ a) ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, z ε ∈ W) ∧
      ∀ ε ∈ Ioo 0 ε₁, ∃ xε : ℝ → E₁ × E₂,
        xε 0 = z ε ∧ Function.Periodic xε T ∧ (∀ t, xε t ∈ U) ∧
        ContDiff ℝ 2 xε ∧
        (∀ t, HasDerivAt xε
          (F₀ (t, xε t) + ε • F₁ (t, xε t) + ε ^ 2 • F₂ (t, xε t, ε)) t) ∧
        ∀ y : ℝ → E₁ × E₂, y 0 ∈ W → Function.Periodic y T → (∀ t, y t ∈ U) →
          ContinuousOn y (Icc 0 T) →
          (∀ t ∈ Ico 0 T, HasDerivWithinAt y
            (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε)) (Ici t) t) →
          y = xε := by
  have _ := hz₀_mem
  obtain ⟨W₀, V₁, W₂, δ₀, δ₁, B, G, hW₀_open, hW₀_sub, hV₁_open, ha_V₁, _,
    hW₂_open, hβa_W₂, hV₁W₂_sub, hδ₀, hδ₁_pos, hδ₁_lt, hBQ_c1, hB_slice, hB_mem_W₂,
    hGQ_c1, hG_base, hfix_iff, htraj⟩ :=
    malkin_reduced_bifurcation_c1 hU hV ha hT hε₀ hβ₀ hF₀ hF₁ hF₂
      hx₀_smooth hx₀_init hx₀_per hx₀_mem hx₀_deriv hUR hLR
  let Q₀ : E₁ → (E₁ × E₂) →L[ℝ] (E₁ × E₂) := fun α ↦ variationalPropagatorInv F₀ (x₀ α) T
  let G_swap : ℝ × E₁ → E₁ := fun q ↦ G ((q.2, Q₀ q.2), q.1)
  let S_G : Set (ℝ × E₁) := Ioo (-δ₁) δ₁ ×ˢ V₁
  have hS_G_open : IsOpen S_G := isOpen_Ioo.prod hV₁_open
  have hG_swap_c1 : ContDiffOn ℝ 1 G_swap S_G :=
    hGQ_c1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have h0a_mem : ((0 : ℝ), a) ∈ S_G := ⟨⟨neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩, ha_V₁⟩
  have hG_swap_base : G_swap (0, a) = 0 := by
    dsimp [G_swap]
    rw [hG_base a ha_V₁, hF_zero]
  have hG_swap_inv : (fderiv ℝ G_swap (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ E₁).IsInvertible := by
    have hG_diff : DifferentiableAt ℝ G_swap (0, a) :=
      (hG_swap_c1.contDiffAt (hS_G_open.mem_nhds h0a_mem)).differentiableAt (by simp)
    have hslice : HasFDerivAt (fun α' : E₁ ↦ G_swap (0, α'))
        (fderiv ℝ G_swap (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ E₁) a :=
      hG_diff.hasFDerivAt.comp a ((hasFDerivAt_const (0 : ℝ) a).prodMk (hasFDerivAt_id a))
    have hev_eq : (fun α' : E₁ ↦ G_swap (0, α')) =ᶠ[𝓝 a] malkinBifurcationMap F₀ F₁ T x₀ := by
      filter_upwards [hV₁_open.mem_nhds ha_V₁] with α' hα'
      exact hG_base α' hα'
    have hF_deriv : HasFDerivAt (malkinBifurcationMap F₀ F₁ T x₀)
        (fderiv ℝ G_swap (0, a) ∘L ContinuousLinearMap.inr ℝ ℝ E₁) a :=
      hslice.congr_of_eventuallyEq hev_eq.symm
    rw [← hF_deriv.fderiv]
    exact hDF_inv
  have hG_swap_at : ContDiffAt ℝ (1 : ℕ∞ω) G_swap (0, a) :=
    hG_swap_c1.contDiffAt (hS_G_open.mem_nhds h0a_mem)
  let α_curve : ℝ → E₁ := hG_swap_at.implicitFunction (by simp) hG_swap_inv
  obtain ⟨O_α, hO_α_open, h0_O_α, hα_c1⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_swap_c1 hS_G_open h0a_mem
      (by simp) hG_swap_inv
  have hα_base : α_curve 0 = a := hG_swap_at.implicitFunction_apply_self (by simp) hG_swap_inv
  have hα_cont : ContinuousAt α_curve 0 :=
    (hα_c1.contDiffAt (hO_α_open.mem_nhds h0_O_α)).continuousAt
  have hev_iff_G := hG_swap_at.eventually_apply_eq_iff_implicitFunction (by simp) hG_swap_inv
  rw [nhds_prod_eq] at hev_iff_G
  obtain ⟨E_G, hE_G, W_α, hW_α, hiff_G_sub⟩ := Filter.mem_prod_iff.mp hev_iff_G
  obtain ⟨W_α_open, hW_α_sub, hW_α_isOpen, ha_W_α⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hV₁_open.mem_nhds ha_V₁) hW_α)
  let W : Set (E₁ × E₂) := W_α_open ×ˢ W₂
  have hW_open : IsOpen W := hW_α_isOpen.prod hW₂_open
  have hza_W : (a, β₀ a) ∈ W := ⟨ha_W_α, hβa_W₂⟩
  have hW_sub_W₀ : W ⊆ W₀ := fun q hq ↦ hV₁W₂_sub ⟨(hW_α_sub hq.1).1, hq.2⟩
  let z : ℝ → E₁ × E₂ := fun ε ↦ (α_curve ε, B ((α_curve ε, Q₀ (α_curve ε)), ε))
  have hz0 : z 0 = (a, β₀ a) := by
    dsimp [z]
    rw [hα_base, hB_slice a ha_V₁]
  have hev_ε : ∀ᶠ ε : ℝ in 𝓝 0,
      ε ∈ O_α ∧ ε ∈ E_G ∧ α_curve ε ∈ W_α_open :=
    Filter.Eventually.and (hO_α_open.mem_nhds h0_O_α)
      (Filter.Eventually.and hE_G
        (hα_cont.eventually (hW_α_isOpen.mem_nhds (hα_base.symm ▸ ha_W_α))))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hev_ε
  let ε₁ := min (r₁ / 2) (δ₁ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hr₁_pos) (half_pos hδ₁_pos)
  have hε₁_lt_δ₁ : ε₁ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  have hε₁_lt_ε₀ : ε₁ < ε₀ := hε₁_lt_δ₁.trans (hδ₁_lt.trans hδ₀.2)
  have hε_prop : ∀ {ε}, ε ∈ Ioo (-ε₁) ε₁ →
      ε ∈ O_α ∧ ε ∈ E_G ∧ α_curve ε ∈ W_α_open ∧ ε ∈ Ioo (-δ₁) δ₁ := by
    intro ε hε
    have hball : ε ∈ Metric.ball (0 : ℝ) r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle : ε₁ ≤ r₁ / 2 := min_le_left _ _
      exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    obtain ⟨h1, h2, h3⟩ := hr₁_sub hball
    exact ⟨h1, h2, h3, by linarith [hε.1], by linarith [hε.2]⟩
  have hz_c1 : ContDiffOn ℝ 1 z (Ioo (-ε₁) ε₁) := by
    have hα_sub : ContDiffOn ℝ 1 α_curve (Ioo (-ε₁) ε₁) :=
      hα_c1.mono fun ε hε ↦ (hε_prop hε).1
    have hB_comp : ContDiffOn ℝ 1
        (fun ε : ℝ ↦ B ((α_curve ε, Q₀ (α_curve ε)), ε)) (Ioo (-ε₁) ε₁) :=
      hBQ_c1.comp (hα_sub.prodMk contDiffOn_id) fun ε hε ↦
        ⟨(hW_α_sub (hε_prop hε).2.2.1).1, (hε_prop hε).2.2.2⟩
    exact hα_sub.prodMk hB_comp
  have hz_mem_W : ∀ ε ∈ Ioo (-ε₁) ε₁, z ε ∈ W := fun (ε : ℝ) (hε : ε ∈ Ioo (-ε₁) ε₁) ↦
    ⟨(hε_prop hε).2.2.1, hB_mem_W₂ (α_curve ε, ε)
      ⟨(hW_α_sub (hε_prop hε).2.2.1).1, (hε_prop hε).2.2.2⟩⟩
  refine ⟨W, ε₁, z, hW_open, hza_W, fun q hq ↦ hW₀_sub (hW_sub_W₀ hq),
    ⟨hε₁_pos, hε₁_lt_ε₀⟩, hz_c1, hz0, hz_mem_W, ?_⟩
  intro ε hε
  have hε_symm : ε ∈ Ioo (-ε₁) ε₁ := ⟨(neg_lt_zero.2 hε₁_pos).trans hε.1, hε.2⟩
  have hε_δ₁ : ε ∈ Ioo 0 δ₁ := ⟨hε.1, hε.2.trans hε₁_lt_δ₁⟩
  have hε_δ₀ : ε ∈ Ico 0 δ₀ := ⟨hε.1.le, hε_δ₁.2.trans hδ₁_lt⟩
  have hz_fix : poincareEndpoint F₀ F₁ F₂ T (x₀ a) (z ε, ε) = z ε := by
    have hzW := hz_mem_W ε hε_symm
    refine (hfix_iff (z ε).1 (z ε).2 ε (hW_α_sub hzW.1).1 hzW.2 hε_δ₁).2 ⟨rfl, ?_⟩
    have hiff := hiff_G_sub
      (⟨(hε_prop hε_symm).2.1, (hW_α_sub (hε_prop hε_symm).2.2.1).2⟩ :
        (ε, α_curve ε) ∈ E_G ×ˢ W_α)
    have hG0 : G_swap (ε, α_curve ε) = G_swap (0, a) := hiff.2 rfl
    rw [hG_swap_base] at hG0
    exact hG0
  obtain ⟨hu0, huT, hu_mem, hu_cont, -, hu_rderiv, hu_uniq⟩ :=
    htraj (z ε) ε (hW_sub_W₀ (hz_mem_W ε hε_symm)) hε_δ₀
  let Vε : ℝ × (E₁ × E₂) → E₁ × E₂ := fun q ↦
    F₀ (q.1, q.2) + ε • F₁ (q.1, q.2) + ε ^ 2 • F₂ (q.1, q.2, ε)
  have hε₀_symm : ε ∈ Ioo (-ε₀) ε₀ :=
    ⟨(neg_lt_zero.2 hε₀).trans hε.1, hε.2.trans hε₁_lt_ε₀⟩
  have hVε_c2 : ContDiffOn ℝ 2 Vε (univ ×ˢ U) := by
    have hsym := (contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).comp
      (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      fun (q : ℝ × (E₁ × E₂)) (hq : q ∈ univ ×ˢ U) ↦ ⟨hq.1, hq.2, hε₀_symm⟩
    refine hsym.congr fun q _ ↦ ?_
    simp [Vε, symmetrizedPerturbedField_of_nonneg F₀ F₁ F₂ q.1 q.2 hε.1.le]
  have hVε_per : ∀ w ∈ U, Function.Periodic (fun t ↦ Vε (t, w)) T := fun w hw t ↦ by
    simp [Vε, hF₀_per w hw t, hF₁_per w hw t, hF₂_per w hw ε ⟨hε.1.le, hε.2.trans hε₁_lt_ε₀⟩ t]
  obtain ⟨xε, hxε_c2, hxε_per, hxε_eq, hxε_mem, hxε_deriv⟩ :=
    exists_periodic_c2_of_hasDerivWithinAt_Ici hT hVε_c2 hVε_per hu_cont hu_mem hu_rderiv
      (huT.trans (hz_fix.trans hu0.symm))
  have hxε0 : xε 0 = z ε := (hxε_eq ⟨le_rfl, hT.le⟩).trans hu0
  refine ⟨xε, hxε0, hxε_per, hxε_mem, hxε_c2, hxε_deriv, ?_⟩
  intro y hy0 hy_per hy_mem hy_cont hy_rderiv
  obtain ⟨-, hyT_eq, -, -, -, -, hy_uniq⟩ := htraj (y 0) ε (hW_sub_W₀ hy0) hε_δ₀
  have hyT : y T = y 0 := by simpa using hy_per 0
  have hy_fix : poincareEndpoint F₀ F₁ F₂ T (x₀ a) (y 0, ε) = y 0 := by
    have h1 := (hy_uniq y rfl hy_cont (fun t _ ↦ hy_mem t) hy_rderiv).2
    exact h1.symm.trans hyT
  have hy0_eq : y 0 = z ε := by
    obtain ⟨hβ_eq, hG0⟩ := (hfix_iff (y 0).1 (y 0).2 ε (hW_α_sub hy0.1).1 hy0.2 hε_δ₁).1 hy_fix
    have hiff := hiff_G_sub
      (⟨(hε_prop hε_symm).2.1, (hW_α_sub hy0.1).2⟩ : (ε, (y 0).1) ∈ E_G ×ˢ W_α)
    have hα_eq : α_curve ε = (y 0).1 := hiff.1 (by simpa [G_swap, hG_swap_base] using hG0)
    ext
    · exact hα_eq.symm
    · dsimp [z]
      rw [hα_eq, hβ_eq]
  have heq_Icc : EqOn y xε (Icc 0 T) := by
    have h1 := (hu_uniq y hy0_eq hy_cont (fun t _ ↦ hy_mem t) hy_rderiv).1
    exact h1.trans hxε_eq.symm
  funext t
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - (k : ℝ) * T
  have hs_Icc : s ∈ Icc 0 T := by
    have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Int.floor_le (t / T))
    have hk_lt : t < (k : ℝ) * T + T := by
      have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
      linarith
    exact ⟨sub_nonneg.2 hk_le, (sub_lt_iff_lt_add'.2 hk_lt).le⟩
  have hy_per_t : y s = y t := by
    simpa [s, zsmul_eq_mul] using
      (hy_per.sub_zsmul_eq (x := t) k)
  have hx_per_t : xε s = xε t := by
    simpa [s, zsmul_eq_mul] using
      (hxε_per.sub_zsmul_eq (x := t) k)
  rw [← hy_per_t, ← hx_per_t, heq_Icc hs_Icc]

end ProductBifurcation

/-! ### Full-dimensional specialization on unsplit Banach spaces -/

section FullDimensionalAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Full-Dimensional Isochronous Averaging Bifurcation.** Let $E$ be a real Banach space,
$T > 0$, $\varepsilon_0 > 0$, and $V \subseteq U \subseteq E$ open subsets. Suppose
$F_0, F_1 : \mathbb{R} \times E \to E$ are $C^2$ on $\mathbb{R} \times U$ and $T$-periodic in
$t$, $F_2 : \mathbb{R} \times E \times \mathbb{R} \to E$ is $C^2$ on
$\mathbb{R} \times U \times [0, \varepsilon_0)$ and $T$-periodic in $t$, and
$x_0 : E \to \mathbb{R} \to E$ is a $C^1$-parametrized family of $T$-periodic unperturbed
solutions in $U$ starting at $x_0(z, 0) = z$ for all $z \in V$. If $a \in V$ satisfies
$\mathcal{F}_{\mathrm{full}}(a) = 0$ and $D\mathcal{F}_{\mathrm{full}}(a) \in \mathcal{L}(E, E)$
is invertible, then there exist an open neighborhood $W \subseteq V$ of $a$,
$\varepsilon_1 \in (0, \varepsilon_0)$, and a $C^1$ curve
$z : (-\varepsilon_1, \varepsilon_1) \to W$ with $z(0) = a$ such that for every
$\varepsilon \in (0, \varepsilon_1)$, the perturbed system admits a unique $T$-periodic
solution $x_\varepsilon$ in $U$ with $x_\varepsilon(0) \in W$, which is of class $C^2$ and
satisfies $x_\varepsilon(0) = z(\varepsilon)$. -/
theorem exists_isOpen_fullDimensionalAveraging
    {U V : Set E} {T ε₀ : ℝ} {a : E}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E}
    {x₀ : E → ℝ → E}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (ha : a ∈ V) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hF₀_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₀ (t, x)) T)
    (hF₁_per : ∀ x ∈ U, Function.Periodic (fun t ↦ F₁ (t, x)) T)
    (hF₂_per : ∀ x ∈ U, ∀ ε ∈ Ico 0 ε₀, Function.Periodic (fun t ↦ F₂ (t, x, ε)) T)
    (hx₀_smooth : ContDiffOn ℝ 1 (Function.uncurry x₀) (V ×ˢ Icc 0 T))
    (hx₀_init : ∀ z ∈ V, x₀ z 0 = z)
    (hx₀_per : ∀ z ∈ V, Function.Periodic (x₀ z) T)
    (hx₀_mem : ∀ z ∈ V, ∀ t, x₀ z t ∈ U)
    (hx₀_deriv : ∀ z ∈ V, ∀ t, HasDerivAt (x₀ z) (F₀ (t, x₀ z t)) t)
    (hF_zero : malkinFullBifurcationMap F₀ F₁ T x₀ a = 0)
    (hDF_inv : (fderiv ℝ (malkinFullBifurcationMap F₀ F₁ T x₀) a).IsInvertible) :
    ∃ (W : Set E) (ε₁ : ℝ) (z : ℝ → E),
      IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧ ε₁ ∈ Ioo 0 ε₀ ∧
      ContDiffOn ℝ 1 z (Ioo (-ε₁) ε₁) ∧ z 0 = a ∧
      (∀ ε ∈ Ioo (-ε₁) ε₁, z ε ∈ W) ∧
      ∀ ε ∈ Ioo 0 ε₁, ∃ xε : ℝ → E,
        xε 0 = z ε ∧ Function.Periodic xε T ∧ (∀ t, xε t ∈ U) ∧
        ContDiff ℝ 2 xε ∧
        (∀ t, HasDerivAt xε
          (F₀ (t, xε t) + ε • F₁ (t, xε t) + ε ^ 2 • F₂ (t, xε t, ε)) t) ∧
        ∀ y : ℝ → E, y 0 ∈ W → Function.Periodic y T → (∀ t, y t ∈ U) →
          ContinuousOn y (Icc 0 T) →
          (∀ t ∈ Ico 0 T, HasDerivWithinAt y
            (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε)) (Ici t) t) →
          y = xε := by
  let U' : Set (E × PUnit.{1}) := U ×ˢ univ
  let β₀' : E → PUnit.{1} := fun _ ↦ PUnit.unit
  let F₀' : ℝ × (E × PUnit.{1}) → E × PUnit.{1} := fun q ↦ (F₀ (q.1, q.2.1), PUnit.unit)
  let F₁' : ℝ × (E × PUnit.{1}) → E × PUnit.{1} := fun q ↦ (F₁ (q.1, q.2.1), PUnit.unit)
  let F₂' : ℝ × (E × PUnit.{1}) × ℝ → E × PUnit.{1} :=
    fun q ↦ (F₂ (q.1, q.2.1.1, q.2.2), PUnit.unit)
  let x₀' : E → ℝ → E × PUnit.{1} := fun α t ↦ (x₀ α t, PUnit.unit)
  have hU' : IsOpen U' := hU.prod isOpen_univ
  have hβ₀' : ContDiffOn ℝ 2 β₀' V := contDiffOn_const (c := PUnit.unit)
  let proj₁ : ℝ × (E × PUnit.{1}) → ℝ × E := fun q ↦ (q.1, q.2.1)
  have hproj₁ : ContDiff ℝ 2 proj₁ :=
    contDiff_fst.prodMk ((contDiff_fst : ContDiff ℝ 2 (fun p : E × PUnit.{1} ↦ p.1)).comp
      contDiff_snd)
  have hF₀' : ContDiffOn ℝ 2 F₀' (univ ×ˢ U') :=
    (hF₀.comp hproj₁.contDiffOn (fun q (hq : q ∈ univ ×ˢ (U ×ˢ (univ : Set PUnit.{1}))) ↦
      ⟨hq.1, hq.2.1⟩)).prodMk (contDiffOn_const (c := PUnit.unit))
  have hF₁' : ContDiffOn ℝ 2 F₁' (univ ×ˢ U') :=
    (hF₁.comp hproj₁.contDiffOn (fun q (hq : q ∈ univ ×ˢ (U ×ˢ (univ : Set PUnit.{1}))) ↦
      ⟨hq.1, hq.2.1⟩)).prodMk (contDiffOn_const (c := PUnit.unit))
  let proj₂ : ℝ × (E × PUnit.{1}) × ℝ → ℝ × E × ℝ := fun q ↦ (q.1, q.2.1.1, q.2.2)
  have hproj₂ : ContDiff ℝ 2 proj₂ :=
    contDiff_fst.prodMk
      (((contDiff_fst : ContDiff ℝ 2 (fun p : E × PUnit.{1} ↦ p.1)).comp
        (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
  have hF₂' : ContDiffOn ℝ 2 F₂' (univ ×ˢ U' ×ˢ Ico 0 ε₀) :=
    (hF₂.comp hproj₂.contDiffOn
      (fun q (hq : q ∈ univ ×ˢ (U ×ˢ (univ : Set PUnit.{1})) ×ˢ Ico (0 : ℝ) ε₀) ↦
        ⟨hq.1, hq.2.1.1, hq.2.2⟩)).prodMk (contDiffOn_const (c := PUnit.unit))
  have hx₀'_smooth : ContDiffOn ℝ 1 (Function.uncurry x₀') (V ×ˢ Icc 0 T) :=
    hx₀_smooth.prodMk (contDiffOn_const (c := PUnit.unit))
  have hx₀'_deriv : ∀ α ∈ V, ∀ t, HasDerivAt (x₀' α) (F₀' (t, x₀' α t)) t := fun α hα t ↦
    (hx₀_deriv α hα t).prodMk (hasDerivAt_const t PUnit.unit)
  have hmalkin_ev : malkinBifurcationMap F₀' F₁' T x₀' =ᶠ[𝓝 a]
      malkinFullBifurcationMap F₀ F₁ T x₀ := by
    filter_upwards [hV.mem_nhds ha] with α hα
    exact (malkinFullBifurcationMap_eq_malkinBifurcationMap_punit F₀ F₁ T x₀ α
      (continuous_fderiv_fiber_along hU hF₀ (hx₀_mem α hα) (hx₀_deriv α hα))).symm
  obtain ⟨W', ε₁, z', hW'_open, hza_W', _, hε₁, hz'_c1, hz'0, hz'_mem, horb⟩ :=
    exists_isOpen_malkinBifurcation (E₁ := E) (E₂ := PUnit.{1})
      hU' hV ha hT hε₀ hβ₀' (fun α hα ↦ ⟨hVU hα, trivial⟩) hF₀' hF₁' hF₂'
      (fun x hx t ↦ Prod.ext (hF₀_per x.1 hx.1 t) rfl)
      (fun x hx t ↦ Prod.ext (hF₁_per x.1 hx.1 t) rfl)
      (fun x hx ε hε t ↦ Prod.ext (hF₂_per x.1 hx.1 ε hε t) rfl)
      hx₀'_smooth (fun α hα ↦ Prod.ext (hx₀_init α hα) rfl)
      (fun α hα t ↦ Prod.ext (hx₀_per α hα t) rfl)
      (fun α hα t ↦ ⟨hx₀_mem α hα t, trivial⟩) hx₀'_deriv
      (fun _ _ ↦ Subsingleton.elim _ _)
      ⟨ContinuousLinearEquiv.refl ℝ PUnit.{1}, Subsingleton.elim _ _⟩
      (by rw [hmalkin_ev.eq_of_nhds]; exact hF_zero)
      (by rw [hmalkin_ev.fderiv_eq]; exact hDF_inv)
  let W : Set E := ((fun x : E ↦ (x, PUnit.unit)) ⁻¹' W') ∩ V
  have hW_open : IsOpen W :=
    (hW'_open.preimage (continuous_id.prodMk continuous_const)).inter hV
  have ha_W : a ∈ W := ⟨hza_W', ha⟩
  let z : ℝ → E := fun ε ↦ (z' ε).1
  have hz_c1 : ContDiffOn ℝ 1 z (Ioo (-ε₁) ε₁) :=
    contDiff_fst.contDiffOn.comp hz'_c1 (mapsTo_univ _ _)
  have hz0 : z 0 = a := congrArg Prod.fst hz'0
  have hev_V : ∀ᶠ ε : ℝ in 𝓝 0, z ε ∈ V :=
    ((hz_c1.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hε₁.1, hε₁.1⟩)).continuousAt).eventually
      (hV.mem_nhds (hz0 ▸ ha))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hev_V
  let ε₂ := min ε₁ (r₂ / 2)
  have hε₂_pos : 0 < ε₂ := lt_min hε₁.1 (half_pos hr₂_pos)
  have hε₂_le : ε₂ ≤ ε₁ := min_le_left _ _
  have hz_mem_W : ∀ ε ∈ Ioo (-ε₂) ε₂, z ε ∈ W := by
    intro ε hε
    have hε₁_mem : ε ∈ Ioo (-ε₁) ε₁ := by
      refine ⟨?_, hε.2.trans_le hε₂_le⟩
      linarith [hε.1, hε₂_le]
    have hball : ε ∈ Metric.ball (0 : ℝ) r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle : ε₂ ≤ r₂ / 2 := min_le_right _ _
      exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    exact ⟨by simpa [z] using hz'_mem ε hε₁_mem, hr₂_sub hball⟩
  refine ⟨W, ε₂, z, hW_open, ha_W, inter_subset_right,
    ⟨hε₂_pos, hε₂_le.trans_lt hε₁.2⟩,
    hz_c1.mono fun ε hε ↦ ⟨by linarith [hε.1, hε₂_le], hε.2.trans_le hε₂_le⟩,
    hz0, hz_mem_W, ?_⟩
  intro ε hε
  obtain ⟨xε', hxε'0, hxε'_per, hxε'_mem, hxε'_c2, hxε'_deriv, hxε'_uniq⟩ :=
    horb ε ⟨hε.1, hε.2.trans_le hε₂_le⟩
  let xε : ℝ → E := fun t ↦ (xε' t).1
  refine ⟨xε, congrArg Prod.fst hxε'0, fun t ↦ congrArg Prod.fst (hxε'_per t),
    fun t ↦ (hxε'_mem t).1, contDiff_fst.comp hxε'_c2, ?_, ?_⟩
  · intro t
    exact ((ContinuousLinearMap.fst ℝ E PUnit.{1}).hasFDerivAt
      (x := xε' t)).comp_hasDerivAt t (hxε'_deriv t)
  · intro y hy0 hy_per hy_mem hy_cont hy_rderiv
    let y' : ℝ → E × PUnit.{1} := fun t ↦ (y t, PUnit.unit)
    have hy'_eq := hxε'_uniq y' (by simpa [y'] using hy0.1)
      (fun t ↦ Prod.ext (hy_per t) rfl) (fun t ↦ ⟨hy_mem t, trivial⟩)
      (hy_cont.prodMk continuousOn_const)
      fun t ht ↦ (hy_rderiv t ht).prodMk (hasDerivWithinAt_const t (Ici t) PUnit.unit)
    funext t
    exact congrArg Prod.fst (congrFun hy'_eq t)

end FullDimensionalAveraging

end MalkinBifurcation

end PaperLib.Dynamics
