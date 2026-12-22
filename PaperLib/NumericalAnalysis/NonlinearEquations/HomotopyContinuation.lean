module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Global Implicit Homotopy Continuation on Banach and Euclidean Spaces

Banach-space and finite-dimensional Euclidean global homotopy continuation theory for parametrized
nonlinear equations $H(x, t) = 0$ ($t \in [0, 1]$), following Davidenko's differential continuation
framework and the global implicit function theorem of S. G. Krantz and H. R. Parks (*The Implicit
Function Theorem: History, Theory, and Applications*, Springer, 2013):

1. **Banach-space homotopy partial derivatives and Davidenko differential identity**:
   `homotopyPartialX` ($D_x H(x, t) \in \mathcal{L}(E, F)$) and `homotopyPartialT`
   ($D_t H(x, t) \in F$), exact decomposition of the total Fréchet derivative on
   $E \times \mathbb{R}$, chain rules along differentiable curves $\gamma : \mathbb{R} \to E$, and
   the Davidenko ODE identities `homotopyPartialX_derivWithin_add_homotopyPartialT_eq_zero` and
   `derivWithin_eq_neg_symm_homotopyPartialT` along zero branches $H(\gamma(t), t) = 0$.
2. **Local $C^1$ implicit curve and connectedness uniqueness**:
   `exists_local_contDiffOn_homotopy_zero` constructing a locally unique $C^1$ zero curve around any
   regular zero $(x^*, t^*) \in W$ via the Banach-space implicit function theorem, and
   `eq_on_Icc_of_homotopy_zero` proving global uniqueness of continuous zero curves on $[0, T]$ by
   connectedness.
3. **Krantz–Parks Banach-space global continuation theorem**:
   `exists_unique_contDiffOn_homotopy_zero` establishing global existence, confinement to the open
   ball $B(x_0, d)$, terminal root satisfaction $H(x(1), 1) = 0$, and global uniqueness in $U$ of a
   $C^1$ homotopy branch $x : [0, 1] \to E$ whenever $B(x_0, d) \subseteq U$ and
   $\|D_x H(x, t)^{-1} D_t H(x, t)\| < d$ throughout $U \times [0, 1]$.
4. **Euclidean Jacobian-matrix specialization**:
   `euclidHomotopyJacX` ($J_x H(x, t) \in M_n(\mathbb{R})$) and `euclidHomotopyPartT`
   ($\partial_t H(x, t) \in \mathbb{R}^n$), entrywise partial-derivative characterizations,
   invertibility bridge `exists_cle_homotopyPartialX_of_isUnit_det`, and
   `exists_contDiffOn_homotopy_zero_euclidean`.
5. **Newton homotopy continuation and hypothesis-sharpness counterexamples**:
   `newtonHomotopy` ($H_F(x, t) = F(x) - (1 - t) F(x_0)$), quantitative continuation
   `exists_unique_contDiffOn_newtonHomotopy_zero`, local continuation to a simple root
   `exists_local_newtonHomotopy_continuation_of_simple_root`, and concrete
   `EuclideanSpace ℝ (Fin 1)` sharpness counterexamples showing that neither strictness of $< d$
   nor global nonsingularity of $D_x H$ on $U \times [0, 1]$ can be weakened.

## Main declarations

- Partial derivatives & Davidenko ODE:
  `NumericalAnalysis.NonlinearEquations.homotopyPartialX`,
  `NumericalAnalysis.NonlinearEquations.homotopyPartialT`,
  `NumericalAnalysis.NonlinearEquations.fderiv_homotopy_apply`,
  `NumericalAnalysis.NonlinearEquations.hasDerivWithinAt_homotopy_comp`,
  `NumericalAnalysis.NonlinearEquations.derivWithin_homotopy_comp`,
  `NumericalAnalysis.NonlinearEquations.homotopyPartialX_derivWithin_add_homotopyPartialT_eq_zero`,
  `NumericalAnalysis.NonlinearEquations.derivWithin_eq_neg_symm_homotopyPartialT`.
- Local $C^1$ branch, global uniqueness & Krantz–Parks continuation:
  `NumericalAnalysis.NonlinearEquations.exists_local_contDiffOn_homotopy_zero`,
  `NumericalAnalysis.NonlinearEquations.eq_on_Icc_of_homotopy_zero`,
  `NumericalAnalysis.NonlinearEquations.exists_unique_contDiffOn_homotopy_zero`.
- Euclidean Jacobian specialization:
  `NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX`,
  `NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT`,
  `NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX_eq_fderiv_coord`,
  `NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT_eq_deriv_coord`,
  `NumericalAnalysis.NonlinearEquations.exists_cle_homotopyPartialX_of_isUnit_det`,
  `NumericalAnalysis.NonlinearEquations.exists_contDiffOn_homotopy_zero_euclidean`.
- Newton homotopy & sharpness counterexamples:
  `NumericalAnalysis.NonlinearEquations.newtonHomotopy`,
  `NumericalAnalysis.NonlinearEquations.exists_unique_contDiffOn_newtonHomotopy_zero`,
  `NumericalAnalysis.NonlinearEquations.exists_local_newtonHomotopy_continuation_of_simple_root`,
  `NumericalAnalysis.NonlinearEquations.exists_homotopy_sharpness_le_bound_counterexample`,
  `NumericalAnalysis.NonlinearEquations.exists_homotopy_sharpness_fold_counterexample`.

## References

* Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang, *HANN: Homotopy auxiliary neural network for
  solving nonlinear algebraic equations*, arXiv:2509.26358 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix NNReal Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Banach-Space Homotopy Partial Derivatives and Davidenko Velocity -/

section Partials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- State partial Fréchet derivative $D_x H(x, t) \in \mathcal{L}(E, F)$ of a homotopy
$H : E \times \mathbb{R} \to F$ at $(x, t)$, defined by composing `fderiv ℝ H (x, t)` with the
canonical left injection `ContinuousLinearMap.inl ℝ E ℝ`. -/
@[expose]
noncomputable def homotopyPartialX (H : E × ℝ → F) (x : E) (t : ℝ) : E →L[ℝ] F :=
  (fderiv ℝ H (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

lemma homotopyPartialX_def (H : E × ℝ → F) (x : E) (t : ℝ) :
    homotopyPartialX H x t = (fderiv ℝ H (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := rfl

@[simp, grind =]
lemma homotopyPartialX_apply (H : E × ℝ → F) (x : E) (t : ℝ) (v : E) :
    homotopyPartialX H x t v = fderiv ℝ H (x, t) (v, 0) := rfl

/-- Parameter partial derivative $D_t H(x, t) \in F$ of a homotopy $H : E \times \mathbb{R} \to F$
at $(x, t)$, defined as `fderiv ℝ H (x, t) (0, 1)`. -/
@[expose]
noncomputable def homotopyPartialT (H : E × ℝ → F) (x : E) (t : ℝ) : F :=
  (fderiv ℝ H (x, t)) (0, 1)

lemma homotopyPartialT_def (H : E × ℝ → F) (x : E) (t : ℝ) :
    homotopyPartialT H x t = (fderiv ℝ H (x, t)) (0, 1) := rfl

/-- Decomposition of the total Fréchet derivative `fderiv ℝ H (x, t)` on $E \times \mathbb{R}$ into
its state and parameter partial components. -/
theorem fderiv_homotopy_apply (H : E × ℝ → F) (x : E) (t : ℝ) (v : E) (τ : ℝ) :
    fderiv ℝ H (x, t) (v, τ) = homotopyPartialX H x t v + τ • homotopyPartialT H x t := by
  have hdecomp : (v, τ) = (v, (0 : ℝ)) + τ • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul]
  rfl

/-- When $H$ is Fréchet differentiable at $(x, t)$, the slice $z \mapsto H(z, t)$ has Fréchet
derivative `homotopyPartialX H x t` at $x$. -/
theorem hasFDerivAt_homotopyPartialX {H : E × ℝ → F} {x : E} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) :
    HasFDerivAt (fun z ↦ H (z, t)) (homotopyPartialX H x t) x :=
  hH.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

/-- When $H$ is Fréchet differentiable at $(x, t)$, `fderiv ℝ (fun z ↦ H (z, t)) x` equals
`homotopyPartialX H x t`. -/
theorem fderiv_slice_left_eq_homotopyPartialX {H : E × ℝ → F} {x : E} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) :
    fderiv ℝ (fun z ↦ H (z, t)) x = homotopyPartialX H x t :=
  (hasFDerivAt_homotopyPartialX hH).fderiv

/-- When $H$ is Fréchet differentiable at $(x, t)$, the parameter slice $s \mapsto H(x, s)$ has
derivative `homotopyPartialT H x t` at $t$. -/
theorem hasDerivAt_homotopyPartialT {H : E × ℝ → F} {x : E} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) :
    HasDerivAt (fun s ↦ H (x, s)) (homotopyPartialT H x t) t := by
  have hpair : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : E), (1 : ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t hH.hasFDerivAt hpair

/-- When $H$ is Fréchet differentiable at $(x, t)$, `deriv (fun s ↦ H (x, s)) t` equals
`homotopyPartialT H x t`. -/
theorem deriv_slice_right_eq_homotopyPartialT {H : E × ℝ → F} {x : E} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) :
    deriv (fun s ↦ H (x, s)) t = homotopyPartialT H x t :=
  (hasDerivAt_homotopyPartialT hH).deriv

/-- Chain rule for $\tau \mapsto H(\gamma(\tau), \tau)$ within a set $s \subseteq \mathbb{R}$ along
a curve $\gamma : \mathbb{R} \to E$ having derivative $v$ within $s$ at $t$. -/
theorem hasDerivWithinAt_homotopy_comp {H : E × ℝ → F} {γ : ℝ → E} {s : Set ℝ} {t : ℝ} {v : E}
    (hH : DifferentiableAt ℝ H (γ t, t)) (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ ↦ H (γ τ, τ))
      (homotopyPartialX H (γ t) t v + homotopyPartialT H (γ t) t) s t := by
  have hpair : HasDerivWithinAt (fun τ : ℝ ↦ (γ τ, τ)) (v, (1 : ℝ)) s t :=
    HasDerivWithinAt.prodMk hγ (hasDerivWithinAt_id t s)
  have hcomp := HasFDerivAt.comp_hasDerivWithinAt (f := fun τ : ℝ ↦ (γ τ, τ)) t
    hH.hasFDerivAt hpair
  have hval : fderiv ℝ H (γ t, t) (v, 1) =
      homotopyPartialX H (γ t) t v + homotopyPartialT H (γ t) t := by
    simpa using fderiv_homotopy_apply H (γ t) t v 1
  rwa [← hval]

/-- Chain rule for $\tau \mapsto H(\gamma(\tau), \tau)$ at $t$ along a differentiable curve
$\gamma : \mathbb{R} \to E$. -/
theorem hasDerivAt_homotopy_comp {H : E × ℝ → F} {γ : ℝ → E} {t : ℝ} {v : E}
    (hH : DifferentiableAt ℝ H (γ t, t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ ↦ H (γ τ, τ))
      (homotopyPartialX H (γ t) t v + homotopyPartialT H (γ t) t) t := by
  rw [← hasDerivWithinAt_univ] at hγ ⊢
  exact hasDerivWithinAt_homotopy_comp hH hγ

/-- Formula for `derivWithin (fun τ ↦ H (γ τ, τ)) s t` in terms of `homotopyPartialX` and
`homotopyPartialT`. -/
theorem derivWithin_homotopy_comp {H : E × ℝ → F} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hH : DifferentiableAt ℝ H (γ t, t))
    (hγ : DifferentiableWithinAt ℝ γ s t) :
    derivWithin (fun τ ↦ H (γ τ, τ)) s t =
      homotopyPartialX H (γ t) t (derivWithin γ s t) + homotopyPartialT H (γ t) t :=
  (hasDerivWithinAt_homotopy_comp hH hγ.hasDerivWithinAt).derivWithin hs

/-- **Davidenko differential identity**: if $\gamma : \mathbb{R} \to E$ satisfies
$H(\gamma(\tau), \tau) = 0$ for all $\tau \in s$ and is differentiable within $s$ at $t \in s$, then
$D_x H(\gamma(t), t)\,\gamma'_s(t) + D_t H(\gamma(t), t) = 0$. -/
theorem homotopyPartialX_derivWithin_add_homotopyPartialT_eq_zero
    {H : E × ℝ → F} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hH : DifferentiableAt ℝ H (γ t, t))
    (hγ : DifferentiableWithinAt ℝ γ s t) (hzero : ∀ τ ∈ s, H (γ τ, τ) = 0) :
    homotopyPartialX H (γ t) t (derivWithin γ s t) + homotopyPartialT H (γ t) t = 0 := by
  have hconst : HasDerivWithinAt (fun τ ↦ H (γ τ, τ)) 0 s t :=
    (hasDerivWithinAt_const t s (0 : F)).congr (fun τ hτ ↦ hzero τ hτ) (hzero t ht)
  have hchain := hasDerivWithinAt_homotopy_comp hH hγ.hasDerivWithinAt
  exact hs.eq_deriv s hchain hconst

/-- **Solved Davidenko velocity**: when $D_x H(\gamma(t), t)$ is represented by a continuous linear
equivalence $e : E \simeq_L F$ along a zero curve $H(\gamma(\tau), \tau) = 0$ on $s$, the curve
derivative within $s$ is $\gamma'_s(t) = -e^{-1}(D_t H(\gamma(t), t))$. -/
theorem derivWithin_eq_neg_symm_homotopyPartialT
    {H : E × ℝ → F} {γ : ℝ → E} {s : Set ℝ} {t : ℝ} {e : E ≃L[ℝ] F}
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hH : DifferentiableAt ℝ H (γ t, t))
    (hγ : DifferentiableWithinAt ℝ γ s t) (hzero : ∀ τ ∈ s, H (γ τ, τ) = 0)
    (he : (e : E →L[ℝ] F) = homotopyPartialX H (γ t) t) :
    derivWithin γ s t = -e.symm (homotopyPartialT H (γ t) t) := by
  have hdav := homotopyPartialX_derivWithin_add_homotopyPartialT_eq_zero hs ht hH hγ hzero
  rw [← he] at hdav
  have heq : e (derivWithin γ s t) = -homotopyPartialT H (γ t) t :=
    eq_neg_of_add_eq_zero_left hdav
  calc
    derivWithin γ s t = e.symm (e (derivWithin γ s t)) := (e.symm_apply_apply _).symm
    _ = e.symm (-homotopyPartialT H (γ t) t) := by rw [heq]
    _ = -e.symm (homotopyPartialT H (γ t) t) := map_neg e.symm _

/-- Auxiliary strict velocity maximum and Lipschitz bound on a compact subinterval `[0, T]`
($0 < T \le 1$) under the Krantz–Parks velocity condition. -/
private lemma exists_velocity_max_lt_on_Icc
    {H : E × ℝ → F} {U : Set E} {W : Set (E × ℝ)} {d T : ℝ} {γ : ℝ → E}
    (hW : IsOpen W) (hUW : U ×ˢ Set.Icc 0 1 ⊆ W) (hH : ContDiffOn ℝ 1 H W)
    (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hinv : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = homotopyPartialX H x t ∧
        ‖e.symm (homotopyPartialT H x t)‖ < d)
    (hγ_cd : ContDiffOn ℝ 1 γ (Set.Icc 0 T))
    (hγ : ∀ t ∈ Set.Icc 0 T, γ t ∈ U ∧ H (γ t, t) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ M < d ∧
      ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, ‖γ s₂ - γ s₁‖ ≤ M * ‖s₂ - s₁‖ := by
  have hUD : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT0
  have hderiv_cont : ContinuousOn (fun t ↦ ‖derivWithin γ (Set.Icc 0 T) t‖) (Set.Icc 0 T) :=
    continuous_norm.comp_continuousOn (hγ_cd.continuousOn_derivWithin hUD le_rfl)
  have hne : (Set.Icc 0 T).Nonempty := Set.nonempty_Icc.mpr hT0.le
  obtain ⟨tMax, htMax_mem, htMax⟩ := isCompact_Icc.exists_isMaxOn hne hderiv_cont
  let M : ℝ := ‖derivWithin γ (Set.Icc 0 T) tMax‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hM_lt : M < d := by
    have htMax_01 : tMax ∈ Set.Icc 0 1 := ⟨htMax_mem.1, htMax_mem.2.trans hT1⟩
    obtain ⟨e, he_eq, he_lt⟩ := hinv (γ tMax) (hγ tMax htMax_mem).1 tMax htMax_01
    have hpW : (γ tMax, tMax) ∈ W := hUW ⟨(hγ tMax htMax_mem).1, htMax_01⟩
    have hH_diff : DifferentiableAt ℝ H (γ tMax, tMax) :=
      (hH.contDiffAt (hW.mem_nhds hpW)).differentiableAt one_ne_zero
    have hγ_diff : DifferentiableWithinAt ℝ γ (Set.Icc 0 T) tMax :=
      (hγ_cd.differentiableOn one_ne_zero) tMax htMax_mem
    have hdav := derivWithin_eq_neg_symm_homotopyPartialT (hUD tMax htMax_mem) htMax_mem
      hH_diff hγ_diff (fun τ hτ ↦ (hγ τ hτ).2) he_eq
    simpa [M, hdav, norm_neg] using he_lt
  refine ⟨M, hM_nonneg, hM_lt, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  exact (convex_Icc 0 T).norm_image_sub_le_of_norm_derivWithin_le
    (hγ_cd.differentiableOn one_ne_zero) (fun t ht ↦ htMax ht) hs₁ hs₂

end Partials

/-! ### 2. Local $C^1$ Implicit Branch and Connectedness Uniqueness -/

section BanachContinuation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Local $C^1$ existence and uniqueness for homotopy zeros**: around any point $(x^*, t^*) \in W$
of an open set $W \subseteq E \times \mathbb{R}$ where $H$ is $C^1$, $H(x^*, t^*) = 0$, and
`homotopyPartialX H xStar tStar` is invertible, there exist $\delta > 0$, $r > 0$, and a $C^1$ curve
$\psi : \mathbb{R} \to E$ on `Metric.ball tStar δ` with $\psi(t^*) = x^*$ whose graph parameterizes
all zeros of $H$ inside `Metric.ball xStar r ×ˢ Metric.ball tStar δ`. -/
theorem exists_local_contDiffOn_homotopy_zero
    {H : E × ℝ → F} {W : Set (E × ℝ)} {xStar : E} {tStar : ℝ}
    (hW : IsOpen W) (hH : ContDiffOn ℝ 1 H W) (hp : (xStar, tStar) ∈ W)
    (hH0 : H (xStar, tStar) = 0)
    (he : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = homotopyPartialX H xStar tStar) :
    ∃ δ > 0, ∃ r > 0, ∃ ψ : ℝ → E,
      ContDiffOn ℝ 1 ψ (Metric.ball tStar δ) ∧
      ψ tStar = xStar ∧
      (∀ t ∈ Metric.ball tStar δ, ψ t ∈ Metric.ball xStar r ∧ (ψ t, t) ∈ W ∧ H (ψ t, t) = 0) ∧
      (∀ t ∈ Metric.ball tStar δ, ∀ x ∈ Metric.ball xStar r, H (x, t) = 0 → x = ψ t) := by
  obtain ⟨e, he_eq⟩ := he
  let swapCLE : (ℝ × E) ≃L[ℝ] E × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ E
  let f : ℝ × E → F := fun p ↦ H (swapCLE p)
  let s : Set (ℝ × E) := (fun p ↦ swapCLE p) ⁻¹' W
  have hs : IsOpen s := hW.preimage swapCLE.continuous
  have hu : (tStar, xStar) ∈ s := hp
  have hf : ContDiffOn ℝ 1 f s := hH.comp swapCLE.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hH_diff : DifferentiableAt ℝ H (xStar, tStar) :=
    (hH.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hf_fderiv : fderiv ℝ f (tStar, xStar) ∘L ContinuousLinearMap.inr ℝ ℝ E =
      (e : E →L[ℝ] F) := by
    have hcomp : HasFDerivAt f ((fderiv ℝ H (xStar, tStar)).comp (swapCLE : (ℝ × E) →L[ℝ] E × ℝ))
        (tStar, xStar) :=
      hH_diff.hasFDerivAt.comp (tStar, xStar) swapCLE.hasFDerivAt
    rw [hcomp.fderiv, he_eq, homotopyPartialX_def]
    ext v
    rfl
  have hi : (fderiv ℝ f (tStar, xStar) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    rw [hf_fderiv]
    exact ⟨e, rfl⟩
  let hfu : ContDiffAt ℝ 1 f (tStar, xStar) := hf.contDiffAt (hs.mem_nhds hu)
  let ψ : ℝ → E := hfu.implicitFunction one_ne_zero hi
  obtain ⟨Vt, hVt_open, htVt, hψ_cd⟩ :=
    hf.exists_isOpen_contDiffOn_implicitFunction hs hu one_ne_zero hi
  have hψ_self : ψ tStar = xStar := hfu.implicitFunction_apply_self one_ne_zero hi
  have hev_iff : ∀ᶠ p : ℝ × E in 𝓝 (tStar, xStar), H (p.2, p.1) = 0 ↔ ψ p.1 = p.2 := by
    filter_upwards [hfu.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with p hp_iff
    simpa [f, swapCLE, Prod.swap, hH0, ψ] using hp_iff
  have hev_W : ∀ᶠ p : ℝ × E in 𝓝 (tStar, xStar), (p.2, p.1) ∈ W :=
    hs.mem_nhds hu
  obtain ⟨ε₀, hε₀_pos, hball_iff⟩ := Metric.eventually_nhds_iff.mp (hev_iff.and hev_W)
  have hVt_nhds : Vt ∈ 𝓝 tStar := hVt_open.mem_nhds htVt
  have hψ_contAt : ContinuousAt ψ tStar :=
    (hψ_cd.contDiffAt hVt_nhds).continuousAt
  have hev_t : ∀ᶠ t in 𝓝 tStar, t ∈ Vt ∧ dist (ψ t) xStar < ε₀ := by
    refine Filter.Eventually.and hVt_nhds ?_
    have hball_x : Metric.ball xStar ε₀ ∈ 𝓝 (ψ tStar) := by
      rw [hψ_self]
      exact Metric.ball_mem_nhds xStar hε₀_pos
    exact hψ_contAt.eventually hball_x
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev_t
  let δ : ℝ := min δ₁ ε₀
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hε₀_pos
  refine ⟨δ, hδ_pos, ε₀, hε₀_pos, ψ, hψ_cd.mono (fun t ht ↦ (hδ₁ (lt_of_lt_of_le ht
      (min_le_left _ _))).1), hψ_self, ?_, ?_⟩
  · intro t ht
    have ht_δ₁ : dist t tStar < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)
    have ht_ε₀ : dist t tStar < ε₀ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)
    have hψ_dist : dist (ψ t) xStar < ε₀ := (hδ₁ ht_δ₁).2
    have hp_dist : dist (t, ψ t) (tStar, xStar) < ε₀ :=
      max_lt ht_ε₀ hψ_dist
    obtain ⟨hiff, hmemW⟩ := hball_iff hp_dist
    exact ⟨Metric.mem_ball.mpr hψ_dist, hmemW, hiff.mpr rfl⟩
  · intro t ht x hx hHx
    have ht_ε₀ : dist t tStar < ε₀ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)
    have hx_ε₀ : dist x xStar < ε₀ := Metric.mem_ball.mp hx
    have hp_dist : dist (t, x) (tStar, xStar) < ε₀ := max_lt ht_ε₀ hx_ε₀
    exact ((hball_iff hp_dist).1.mp hHx).symm

/-- **Global connectedness uniqueness on $[0, T]$**: if $D_x H(x, t)$ is invertible throughout
$U \times [0, T]$ ($T \ge 0$), any two continuous zero curves $x_1, x_2 : \mathbb{R} \to E$ on
$[0, T]$ remaining in $U$ and sharing the same initial point $x_1(0) = x_2(0)$ coincide identically
on $[0, T]$. -/
theorem eq_on_Icc_of_homotopy_zero
    {H : E × ℝ → F} {U : Set E} {W : Set (E × ℝ)} {T : ℝ} {x₁ x₂ : ℝ → E}
    (hW : IsOpen W) (hT : 0 ≤ T) (hUW : U ×ˢ Set.Icc 0 T ⊆ W)
    (hH : ContDiffOn ℝ 1 H W)
    (hinv : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 T, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = homotopyPartialX H x t)
    (hx₁_cont : ContinuousOn x₁ (Set.Icc 0 T))
    (hx₂_cont : ContinuousOn x₂ (Set.Icc 0 T))
    (h0 : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, x₁ t ∈ U ∧ H (x₁ t, t) = 0)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, x₂ t ∈ U ∧ H (x₂ t, t) = 0) :
    ∀ t ∈ Set.Icc 0 T, x₁ t = x₂ t := by
  let I : Set ℝ := Set.Icc 0 T
  have hConn : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc hT)
  let A : Set I := {t : I | x₁ t = x₂ t}
  have hA_ne : A.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩, h0⟩
  have h₁_sub : Continuous (fun t : I ↦ x₁ t) :=
    hx₁_cont.comp_continuous continuous_subtypeVal Subtype.prop
  have h₂_sub : Continuous (fun t : I ↦ x₂ t) :=
    hx₂_cont.comp_continuous continuous_subtypeVal Subtype.prop
  have hA_closed : IsClosed A := isClosed_eq h₁_sub h₂_sub
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have ht₀_eq : x₁ t₀ = x₂ t₀ := ht₀
    have ht₀_mem : (t₀ : ℝ) ∈ I := t₀.property
    have hxStar_U : x₁ t₀ ∈ U := (hx₁ t₀ ht₀_mem).1
    have hpW : (x₁ t₀, (t₀ : ℝ)) ∈ W := hUW ⟨hxStar_U, ht₀_mem⟩
    obtain ⟨δ, hδ_pos, r, hr_pos, ψ, _, _, _, hψ_uniq⟩ :=
      exists_local_contDiffOn_homotopy_zero hW hH hpW (hx₁ t₀ ht₀_mem).2
        (hinv (x₁ t₀) hxStar_U t₀ ht₀_mem)
    have h₁_near : ∀ᶠ t : I in 𝓝 t₀, x₁ t ∈ Metric.ball (x₁ t₀) r :=
      h₁_sub.continuousAt.eventually (Metric.ball_mem_nhds (x₁ t₀) hr_pos)
    have h₂_near : ∀ᶠ t : I in 𝓝 t₀, x₂ t ∈ Metric.ball (x₁ t₀) r := by
      have hball₂ : Metric.ball (x₁ t₀) r ∈ 𝓝 (x₂ t₀) := by
        rw [← ht₀_eq]
        exact Metric.ball_mem_nhds (x₁ t₀) hr_pos
      exact h₂_sub.continuousAt.eventually hball₂
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (h₁_near.and h₂_near)
    refine ⟨min δ η, lt_min hδ_pos hη_pos, fun t ht ↦ ?_⟩
    have ht_δ : (t : ℝ) ∈ Metric.ball (t₀ : ℝ) δ :=
      lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)
    have ht_η : dist t t₀ < η :=
      lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _)
    obtain ⟨h₁_ball, h₂_ball⟩ := hη ht_η
    have h₁_ψ := hψ_uniq t ht_δ (x₁ t) h₁_ball (hx₁ t t.property).2
    have h₂_ψ := hψ_uniq t ht_δ (x₂ t) h₂_ball (hx₂ t t.property).2
    exact h₁_ψ.trans h₂_ψ.symm
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : I) ∈ A := by simp [hA_univ]
  exact hmem

/-! ### 3. Krantz–Parks Banach-Space Global Continuation Theorem -/

/-- **Krantz–Parks Global Implicit Homotopy Continuation Theorem on Banach spaces**: let
$U \subseteq E$ and $W \subseteq E \times \mathbb{R}$ be open sets with $U \times [0, 1] \subseteq
W$, and let $H : E \times \mathbb{R} \to F$ be $C^1$ on $W$. If $x_0 \in U$, $H(x_0, 0) = 0$,
$d > 0$, $B(x_0, d) \subseteq U$, and at every $(x, t) \in U \times [0, 1]$ the partial Fréchet
derivative $D_x H(x, t)$ is invertible with $\|D_x H(x, t)^{-1} D_t H(x, t)\| < d$, then there
exists a unique continuous (and $C^1$) curve $x : [0, 1] \to E$ in $U$ starting at $x(0) = x_0$ with
$H(x(t), t) = 0$ on $[0, 1]$; moreover $x(t) \in B(x_0, d)$ for all $t \in [0, 1]$ and
$H(x(1), 1) = 0$. -/
theorem exists_unique_contDiffOn_homotopy_zero
    {H : E × ℝ → F} {U : Set E} {W : Set (E × ℝ)} {x₀ : E} {d : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ Set.Icc 0 1 ⊆ W)
    (hH : ContDiffOn ℝ 1 H W) (hx₀ : x₀ ∈ U) (hH0 : H (x₀, 0) = 0)
    (hd : 0 < d) (hball : Metric.ball x₀ d ⊆ U)
    (hinv : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = homotopyPartialX H x t ∧
        ‖e.symm (homotopyPartialT H x t)‖ < d) :
    ∃ x : ℝ → E,
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ Metric.ball x₀ d ∧ H (x t, t) = 0) ∧
      H (x 1, 1) = 0 ∧
      ∀ y : ℝ → E, ContinuousOn y (Set.Icc 0 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc 0 1, y t ∈ U ∧ H (y t, t) = 0) →
        ∀ t ∈ Set.Icc 0 1, y t = x t := by
  classical
  have hinv_only : ∀ T : ℝ, T ≤ 1 → ∀ x ∈ U, ∀ t ∈ Set.Icc 0 T,
      ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = homotopyPartialX H x t := by
    intro T hT x hxU t ht
    obtain ⟨e, he, _⟩ := hinv x hxU t ⟨ht.1, ht.2.trans hT⟩
    exact ⟨e, he⟩
  let Good : Set ℝ :=
    {T ∈ Set.Icc 0 1 | ∃ γ : ℝ → E, ContDiffOn ℝ 1 γ (Set.Icc 0 T) ∧ γ 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 T, γ t ∈ U ∧ H (γ t, t) = 0}
  have hGood_zero : (0 : ℝ) ∈ Good := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ x₀, contDiffOn_const, rfl, ?_⟩
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨hx₀, hH0⟩
  have hGood_ne : Good.Nonempty := ⟨0, hGood_zero⟩
  have hGood_bdd : BddAbove Good := ⟨1, fun _ hT ↦ hT.1.2⟩
  have hGood_down : ∀ {T T' : ℝ}, 0 ≤ T → T ≤ T' → T' ∈ Good → T ∈ Good := by
    intro T T' hT0 hTT' ⟨hT'01, γ, hγ_cd, hγ0, hγ⟩
    have hsub : Set.Icc 0 T ⊆ Set.Icc 0 T' := Set.Icc_subset_Icc_right hTT'
    exact ⟨⟨hT0, hTT'.trans hT'01.2⟩, γ, hγ_cd.mono hsub, hγ0, fun t ht ↦ hγ t (hsub ht)⟩
  -- Local IFT at `(x₀, 0)` shows `sSup Good > 0`.
  set TStar : ℝ := sSup Good
  have hTStar_le : TStar ≤ 1 := csSup_le hGood_ne (fun _ hT ↦ hT.1.2)
  have hTStar_pos : 0 < TStar := by
    have hp0 : (x₀, (0 : ℝ)) ∈ W := hUW ⟨hx₀, Set.left_mem_Icc.mpr zero_le_one⟩
    obtain ⟨δ₀, hδ₀_pos, _, _, ψ₀, hψ₀_cd, hψ₀_0, hψ₀_prop, _⟩ :=
      exists_local_contDiffOn_homotopy_zero hW hH hp0 hH0
        (hinv_only 1 le_rfl x₀ hx₀ 0 (Set.left_mem_Icc.mpr zero_le_one))
    have hψ₀_contAt : ContinuousAt ψ₀ 0 :=
      (hψ₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀_pos))).continuousAt
    have hψ₀_U : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t ∈ U := by
      refine hψ₀_contAt.eventually ?_
      rw [hψ₀_0]
      exact hU.mem_nhds hx₀
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp hψ₀_U
    set T₁ : ℝ := min (1 / 2) (min (δ₀ / 2) (η₀ / 2))
    have hT₁_pos : 0 < T₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hT₁_good : T₁ ∈ Good := by
      have hT₁_le_one : T₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hsub_ball : Set.Icc 0 T₁ ⊆ Metric.ball 0 δ₀ := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have hle : T₁ ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith [ht.2]
      refine ⟨⟨hT₁_pos.le, hT₁_le_one⟩, ψ₀, hψ₀_cd.mono hsub_ball, hψ₀_0, fun t ht ↦ ?_⟩
      have ht_η₀ : dist t 0 < η₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have hle : T₁ ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [ht.2]
      exact ⟨hη₀ ht_η₀, (hψ₀_prop t (hsub_ball ht)).2.2⟩
    exact hT₁_pos.trans_le (le_csSup hGood_bdd hT₁_good)
  -- Every `t ∈ [0, TStar)` lies in `Good`.
  have hIco_good : ∀ {t : ℝ}, t ∈ Set.Ico 0 TStar → t ∈ Good := by
    intro t ht
    obtain ⟨T', hT'_good, htT'⟩ := (lt_csSup_iff hGood_bdd hGood_ne).mp ht.2
    exact hGood_down ht.1 htT'.le hT'_good
  -- Glue witnesses into a single canonical curve `X : ℝ → E` on `[0, TStar)`.
  let X : ℝ → E := fun t ↦
    if ht : t ∈ Set.Ico 0 TStar then Classical.choose (hIco_good ht).2 t else x₀
  -- Any witness `γ` on `[0, T]` (`T < TStar`) agrees with `X` on `[0, T]`.
  have hX_eq_of_witness : ∀ {T : ℝ} {γ : ℝ → E}, T ∈ Set.Ico 0 TStar →
      ContDiffOn ℝ 1 γ (Set.Icc 0 T) → γ 0 = x₀ →
      (∀ s ∈ Set.Icc 0 T, γ s ∈ U ∧ H (γ s, s) = 0) →
      ∀ s ∈ Set.Icc 0 T, X s = γ s := by
    intro T γ hT hγ_cd hγ0 hγ s hs
    have hs_Ico : s ∈ Set.Ico 0 TStar := ⟨hs.1, hs.2.trans_lt hT.2⟩
    have hchoose := Classical.choose_spec (hIco_good hs_Ico).2
    have hs_le_one : s ≤ 1 := hs_Ico.2.le.trans hTStar_le
    have hUW_s : U ×ˢ Set.Icc 0 s ⊆ W :=
      (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc_right hs_le_one)).trans hUW
    have hsub_s : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hs.2
    have heq := eq_on_Icc_of_homotopy_zero hW hs.1 hUW_s hH (hinv_only s hs_le_one)
      hchoose.1.continuousOn (hγ_cd.mono hsub_s).continuousOn
      (hchoose.2.1.trans hγ0.symm) hchoose.2.2 (fun τ hτ ↦ hγ τ (hsub_s hτ))
      s (Set.right_mem_Icc.mpr hs.1)
    dsimp only [X]
    rw [dite_eq_left_of_eq_true (eq_true hs_Ico)]
    exact heq
  have hX_props_on_Icc : ∀ {T : ℝ}, T ∈ Set.Ico 0 TStar →
      ContDiffOn ℝ 1 X (Set.Icc 0 T) ∧ X 0 = x₀ ∧
      (∀ s ∈ Set.Icc 0 T, X s ∈ U ∧ H (X s, s) = 0) := by
    intro T hT
    obtain ⟨hγ_cd, hγ0, hγ⟩ := Classical.choose_spec (hIco_good hT).2
    have heq : Set.EqOn X (Classical.choose (hIco_good hT).2) (Set.Icc 0 T) :=
      fun s hs ↦ hX_eq_of_witness hT hγ_cd hγ0 hγ s hs
    refine ⟨hγ_cd.congr heq, ?_, fun s hs ↦ ?_⟩
    · exact (heq (Set.left_mem_Icc.mpr hT.1)).trans hγ0
    · rw [heq hs]
      exact hγ s hs
  -- `X` is `d`-Lipschitz on `[0, TStar)`.
  have hX_lip : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ico 0 TStar → s₂ ∈ Set.Ico 0 TStar →
      ‖X s₂ - X s₁‖ ≤ d * ‖s₂ - s₁‖ := by
    intro s₁ s₂ hs₁ hs₂
    set T : ℝ := (max s₁ s₂ + TStar) / 2 with hT_def
    have hmax_lt : max s₁ s₂ < TStar := max_lt hs₁.2 hs₂.2
    have hT_pos : 0 < T := by
      have h0 : 0 ≤ max s₁ s₂ := hs₁.1.trans (le_max_left _ _)
      linarith [hT_def]
    have hT_Ico : T ∈ Set.Ico 0 TStar := ⟨hT_pos.le, by linarith [hT_def]⟩
    obtain ⟨hX_cd, _, hX_UH⟩ := hX_props_on_Icc hT_Ico
    obtain ⟨M, _, hM_lt, hM_lip⟩ := exists_velocity_max_lt_on_Icc hW hUW hH hT_pos
      (hT_Ico.2.le.trans hTStar_le) hinv hX_cd hX_UH
    have hmax_le_T : max s₁ s₂ ≤ T := by linarith [hT_def]
    have hs₁_T : s₁ ∈ Set.Icc 0 T := ⟨hs₁.1, (le_max_left s₁ s₂).trans hmax_le_T⟩
    have hs₂_T : s₂ ∈ Set.Icc 0 T := ⟨hs₂.1, (le_max_right s₁ s₂).trans hmax_le_T⟩
    exact (hM_lip s₁ hs₁_T s₂ hs₂_T).trans
      (mul_le_mul_of_nonneg_right hM_lt.le (norm_nonneg _))
  -- Strict confinement at `δ₁ = TStar / 2` and Cauchy left-limit `xStar` at `TStar`.
  set δ₁ : ℝ := TStar / 2 with hδ₁_def
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_Ico : δ₁ ∈ Set.Ico 0 TStar := ⟨hδ₁_pos.le, by linarith [hδ₁_def]⟩
  have hX_δ₁_lt : ‖X δ₁ - x₀‖ < d * δ₁ := by
    obtain ⟨hX_cd, hX0, hX_UH⟩ := hX_props_on_Icc hδ₁_Ico
    obtain ⟨M₁, _, hM₁_lt, hM₁_lip⟩ := exists_velocity_max_lt_on_Icc hW hUW hH hδ₁_pos
      (hδ₁_Ico.2.le.trans hTStar_le) hinv hX_cd hX_UH
    have hle := hM₁_lip 0 (Set.left_mem_Icc.mpr hδ₁_pos.le) δ₁ (Set.right_mem_Icc.mpr hδ₁_pos.le)
    rw [hX0, sub_zero, Real.norm_of_nonneg hδ₁_pos.le] at hle
    exact hle.trans_lt (mul_lt_mul_of_pos_right hM₁_lt hδ₁_pos)
  set l : Filter ℝ := 𝓝[Set.Ico 0 TStar] TStar
  have hl_neBot : l.NeBot := by
    have hmem_cl : TStar ∈ closure (Set.Ico 0 TStar) := by
      rw [closure_Ico hTStar_pos.ne]
      exact Set.right_mem_Icc.mpr hTStar_pos.le
    exact mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have hCauchy : Cauchy (Filter.map X l) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    set ρ : ℝ := min (TStar / 2) (ε / (2 * d))
    have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
    set S : Set ℝ := Set.Ioo (TStar - ρ) TStar
    have hS_mem : S ∈ l := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioo (TStar - ρ) (TStar + ρ), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
      intro t ⟨ht_open, ht_Ico⟩
      exact ⟨ht_open.1, ht_Ico.2⟩
    refine ⟨X '' S, Filter.image_mem_map hS_mem, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hρ_le : ρ ≤ TStar / 2 := min_le_left _ _
    have hs₁_bounds : TStar - ρ < s₁ ∧ s₁ < TStar := hs₁
    have hs₂_bounds : TStar - ρ < s₂ ∧ s₂ < TStar := hs₂
    have hs₁_Ico : s₁ ∈ Set.Ico 0 TStar := ⟨by linarith, hs₁_bounds.2⟩
    have hs₂_Ico : s₂ ∈ Set.Ico 0 TStar := ⟨by linarith, hs₂_bounds.2⟩
    have hdist_s : ‖s₂ - s₁‖ < ρ := by
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hρ_ε : ρ ≤ ε / (2 * d) := min_le_right _ _
    calc
      dist (X s₁) (X s₂) = ‖X s₂ - X s₁‖ := dist_comm (X s₁) (X s₂) ▸ dist_eq_norm (X s₂) (X s₁)
      _ ≤ d * ‖s₂ - s₁‖ := hX_lip hs₁_Ico hs₂_Ico
      _ < d * ρ := mul_lt_mul_of_pos_left hdist_s hd
      _ ≤ d * (ε / (2 * d)) := mul_le_mul_of_nonneg_left hρ_ε hd.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨xStar, hxStar_lim⟩ := cauchy_map_iff_exists_tendsto.mp hCauchy
  -- Bound `‖xStar - X δ₁‖ ≤ d * (TStar - δ₁)` and deduce `xStar ∈ Metric.ball x₀ d ⊆ U`.
  have hxStar_sub_δ₁ : ‖xStar - X δ₁‖ ≤ d * (TStar - δ₁) := by
    have hev : ∀ᶠ t in l, ‖X t - X δ₁‖ ≤ d * (t - δ₁) := by
      have hmem : Set.Ioo δ₁ TStar ∈ l := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioo δ₁ (TStar + 1), isOpen_Ioo, ⟨by linarith [hδ₁_def], by linarith⟩, ?_⟩
        intro t ⟨ht1, ht2⟩
        exact ⟨ht1.1, ht2.2⟩
      filter_upwards [hmem] with t ht
      have ht_Ico : t ∈ Set.Ico 0 TStar := ⟨by linarith [ht.1], ht.2⟩
      have hlip := hX_lip hδ₁_Ico ht_Ico
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)] at hlip
    have hlim_lhs : Tendsto (fun t ↦ ‖X t - X δ₁‖) l (𝓝 ‖xStar - X δ₁‖) :=
      (hxStar_lim.sub tendsto_const_nhds).norm
    have hlim_rhs : Tendsto (fun t ↦ d * (t - δ₁)) l (𝓝 (d * (TStar - δ₁))) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).const_mul d
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  have hxStar_ball : xStar ∈ Metric.ball x₀ d := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖xStar - x₀‖ = ‖(xStar - X δ₁) + (X δ₁ - x₀)‖ := by abel_nf
      _ ≤ ‖xStar - X δ₁‖ + ‖X δ₁ - x₀‖ := norm_add_le _ _
      _ < d * (TStar - δ₁) + d * δ₁ := add_lt_add_of_le_of_lt hxStar_sub_δ₁ hX_δ₁_lt
      _ = d * TStar := by ring
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left hTStar_le hd.le
      _ = d := mul_one d
  have hxStar_U : xStar ∈ U := hball hxStar_ball
  have hTStar_01 : TStar ∈ Set.Icc 0 1 := ⟨hTStar_pos.le, hTStar_le⟩
  have hpStar_W : (xStar, TStar) ∈ W := hUW ⟨hxStar_U, hTStar_01⟩
  have hH_xStar : H (xStar, TStar) = 0 := by
    have hH_cont : ContinuousAt H (xStar, TStar) :=
      (hH.contDiffAt (hW.mem_nhds hpStar_W)).continuousAt
    have hpair_lim : Tendsto (fun t ↦ (X t, t)) l (𝓝 (xStar, TStar)) :=
      hxStar_lim.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have hlim1 : Tendsto (fun t ↦ H (X t, t)) l (𝓝 (H (xStar, TStar))) :=
      hH_cont.tendsto.comp hpair_lim
    have hev0 : (fun t ↦ H (X t, t)) =ᶠ[l] fun _ ↦ (0 : F) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_mem : t ∈ Set.Ico 0 TStar := ht
      exact ((hX_props_on_Icc ht_mem).2.2 t (Set.right_mem_Icc.mpr ht_mem.1)).2
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' hev0.symm)
  -- Extend across `TStar` using local IFT at `(xStar, TStar)`.
  obtain ⟨δ_loc, hδ_loc_pos, r_loc, hr_loc_pos, ψ, hψ_cd, hψ_TStar, hψ_prop, hψ_uniq⟩ :=
    exists_local_contDiffOn_homotopy_zero hW hH hpStar_W hH_xStar
      (hinv_only 1 le_rfl xStar hxStar_U TStar hTStar_01)
  have hψ_contAt : ContinuousAt ψ TStar :=
    (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ_loc_pos))).continuousAt
  have hψ_in_U : ∀ᶠ t in 𝓝 TStar, ψ t ∈ U := by
    refine hψ_contAt.eventually ?_
    rw [hψ_TStar]
    exact hU.mem_nhds hxStar_U
  obtain ⟨η_U, hη_U_pos, hη_U⟩ := Metric.eventually_nhds_iff.mp hψ_in_U
  have hX_in_r : ∀ᶠ t in l, X t ∈ Metric.ball xStar r_loc :=
    hxStar_lim.eventually (Metric.ball_mem_nhds xStar hr_loc_pos)
  obtain ⟨U_nhds, hU_nhds_open, hTStar_U_nhds, hU_nhds_sub⟩ :=
    mem_nhdsWithin.mp hX_in_r
  obtain ⟨η_X, hη_X_pos, hη_X⟩ :=
    Metric.isOpen_iff.mp hU_nhds_open TStar hTStar_U_nhds
  set δ : ℝ := min (TStar / 2) (min δ_loc (min η_U η_X))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (lt_min hδ_loc_pos (lt_min hη_U_pos hη_X_pos))
  have hδ_le_half : δ ≤ TStar / 2 := min_le_left _ _
  have hδ_le_loc : δ ≤ δ_loc := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_ηU : δ ≤ η_U :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_ηX : δ ≤ η_X :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hX_eq_ψ : ∀ t ∈ Set.Ioo (TStar - δ) TStar, X t = ψ t := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico 0 TStar := ⟨by linarith [ht.1], ht.2⟩
    have ht_dist : dist t TStar < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_ball_loc : t ∈ Metric.ball TStar δ_loc :=
      Metric.mem_ball.mpr (lt_of_lt_of_le ht_dist hδ_le_loc)
    have ht_ball_X : t ∈ Metric.ball TStar η_X :=
      Metric.mem_ball.mpr (lt_of_lt_of_le ht_dist hδ_le_ηX)
    have hXt_r : X t ∈ Metric.ball xStar r_loc :=
      hU_nhds_sub ⟨hη_X ht_ball_X, ht_Ico⟩
    have hHX : H (X t, t) = 0 :=
      ((hX_props_on_Icc ht_Ico).2.2 t (Set.right_mem_Icc.mpr ht_Ico.1)).2
    exact hψ_uniq t ht_ball_loc (X t) hXt_r hHX
  set Tmid : ℝ := TStar - δ / 2 with hTmid_def
  set Text : ℝ := min 1 (TStar + δ / 2)
  have hTmid_pos : 0 < Tmid := by linarith [hTmid_def]
  have hTmid_Ico : Tmid ∈ Set.Ico 0 TStar := ⟨hTmid_pos.le, by linarith [hTmid_def]⟩
  have hTmid_le_ext : Tmid ≤ Text := le_min (by linarith [hTmid_def]) (by linarith [hTmid_def])
  have hText_01 : Text ∈ Set.Icc 0 1 :=
    ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  let Xext : ℝ → E := fun t ↦ if t ≤ Tmid then X t else ψ t
  -- `Xext` agrees with `ψ` on all of `Metric.ball TStar δ`.
  have hXext_eq_ψ : Set.EqOn Xext ψ (Metric.ball TStar δ) := by
    intro s hs
    have hs_bounds : TStar - δ < s ∧ s < TStar + δ := by
      have habs : |s - TStar| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      obtain ⟨h1, h2⟩ := abs_lt.mp habs
      exact ⟨by linarith, by linarith⟩
    dsimp only [Xext]
    split_ifs with hs_le
    · exact hX_eq_ψ s ⟨hs_bounds.1, by linarith [hTmid_def]⟩
    · rfl
  have hXext_cd : ContDiffOn ℝ 1 Xext (Set.Icc 0 Text) := by
    intro t ht
    by_cases ht_lt : t < Tmid
    · obtain ⟨hX_cd_mid, _, _⟩ := hX_props_on_Icc hTmid_Ico
      have ht_mid : t ∈ Set.Icc 0 Tmid := ⟨ht.1, ht_lt.le⟩
      have hopen : Set.Iio Tmid ∈ 𝓝 t := isOpen_Iio.mem_nhds ht_lt
      have hset_eq : (Set.Icc 0 Text : Set ℝ) =ᶠ[𝓝 t] Set.Icc 0 Tmid := by
        filter_upwards [hopen] with s hs
        have hs_lt_mid : s < Tmid := hs
        exact ⟨fun h ↦ ⟨h.1, hs_lt_mid.le⟩, fun h ↦ ⟨h.1, h.2.trans hTmid_le_ext⟩⟩
      have hfun_eq : Xext =ᶠ[𝓝[Set.Icc 0 Tmid] t] X := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [Xext, hs.2]
      exact ((hX_cd_mid t ht_mid).congr_of_eventuallyEq hfun_eq
        (by simp [Xext, ht_lt.le])).congr_set hset_eq.symm
    · push Not at ht_lt
      have ht_ball : t ∈ Metric.ball TStar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have ht_le_add : t ≤ TStar + δ / 2 := ht.2.trans (min_le_right _ _)
        exact ⟨by linarith [hTmid_def], by linarith⟩
      have hcd_ball : ContDiffOn ℝ 1 Xext (Metric.ball TStar δ) :=
        (hψ_cd.mono (Metric.ball_subset_ball hδ_le_loc)).congr hXext_eq_ψ
      exact (hcd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds ht_ball)).contDiffWithinAt
  have hText_good : Text ∈ Good := by
    refine ⟨hText_01, Xext, hXext_cd, ?_, ?_⟩
    · have h0_le : (0 : ℝ) ≤ Tmid := hTmid_pos.le
      simp [Xext, h0_le, (hX_props_on_Icc hTmid_Ico).2.1]
    · intro t ht
      dsimp only [Xext]
      split_ifs with ht_le
      · exact (hX_props_on_Icc hTmid_Ico).2.2 t ⟨ht.1, ht_le⟩
      · push Not at ht_le
        have ht_ball : t ∈ Metric.ball TStar δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have ht_le_add : t ≤ TStar + δ / 2 := ht.2.trans (min_le_right _ _)
          exact ⟨by linarith [hTmid_def], by linarith⟩
        have ht_ηU : dist t TStar < η_U :=
          lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) hδ_le_ηU
        have ht_loc : t ∈ Metric.ball TStar δ_loc :=
          Metric.ball_subset_ball hδ_le_loc ht_ball
        exact ⟨hη_U ht_ηU, (hψ_prop t ht_loc).2.2⟩
  have hText_le : Text ≤ TStar := le_csSup hGood_bdd hText_good
  have hTStar_eq_one : TStar = 1 := by
    by_contra hne
    have hlt : TStar < 1 := lt_of_le_of_ne hTStar_le hne
    have hgt : TStar < Text := lt_min hlt (by linarith)
    linarith
  have hText_eq_one : Text = 1 := by
    have : (1 : ℝ) ≤ TStar + δ / 2 := by linarith
    exact min_eq_left this
  have hone_good : (1 : ℝ) ∈ Good := hText_eq_one ▸ hText_good
  obtain ⟨_, x, hx_cd, hx0, hx_UH⟩ := hone_good
  obtain ⟨M_all, hM_all_nonneg, hM_all_lt, hM_all_lip⟩ :=
    exists_velocity_max_lt_on_Icc hW hUW hH zero_lt_one le_rfl hinv hx_cd hx_UH
  refine ⟨x, hx_cd, hx0, ?_, (hx_UH 1 (Set.right_mem_Icc.mpr zero_le_one)).2, ?_⟩
  · intro t ht
    refine ⟨?_, (hx_UH t ht).2⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hx0]
    have hle := hM_all_lip 0 (Set.left_mem_Icc.mpr zero_le_one) t ht
    rw [sub_zero, Real.norm_of_nonneg ht.1] at hle
    have hMt_le : M_all * t ≤ M_all * 1 := mul_le_mul_of_nonneg_left ht.2 hM_all_nonneg
    linarith
  · intro y hy_cont hy0 hy_UH t ht
    exact eq_on_Icc_of_homotopy_zero hW zero_le_one hUW hH (hinv_only 1 le_rfl)
      hy_cont hx_cd.continuousOn (hy0.trans hx0.symm) hy_UH hx_UH t ht

end BanachContinuation

/-! ### 4. Finite-Dimensional Euclidean Jacobian Specialization -/

section EuclideanContinuation

variable {n : ℕ}

/-- State $n \times n$ Jacobian matrix $J_x H(x, t)$ of a Euclidean homotopy
$H : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times \mathbb{R} \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ at $(x, t)$, defined entrywise in the
standard orthonormal basis. -/
@[expose]
noncomputable def euclidHomotopyJacX
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (homotopyPartialX H x t (EuclideanSpace.single j 1)).ofLp i

lemma euclidHomotopyJacX_def
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidHomotopyJacX H x t =
      Matrix.of fun i j ↦ (homotopyPartialX H x t (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp, grind =]
lemma euclidHomotopyJacX_apply
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin n) :
    euclidHomotopyJacX H x t i j =
      (homotopyPartialX H x t (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Parameter partial derivative vector $\partial_t H(x, t) : \mathrm{Fin}\,n \to \mathbb{R}$ of a
Euclidean homotopy $H$ at $(x, t)$. -/
@[expose]
noncomputable def euclidHomotopyPartT
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ (homotopyPartialT H x t).ofLp i

lemma euclidHomotopyPartT_def
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidHomotopyPartT H x t = fun i ↦ (homotopyPartialT H x t).ofLp i := rfl

@[simp, grind =]
lemma euclidHomotopyPartT_apply
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    euclidHomotopyPartT H x t i = (homotopyPartialT H x t).ofLp i := rfl

/-- Entrywise equivalence between `euclidHomotopyJacX H x t i j` and the directional partial
derivative `fderiv ℝ (fun z ↦ (H (z, t)).ofLp i) x (EuclideanSpace.single j 1)` when $H$ is
differentiable at $(x, t)$. -/
theorem euclidHomotopyJacX_eq_fderiv_coord
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) (i j : Fin n) :
    euclidHomotopyJacX H x t i j =
      fderiv ℝ (fun z ↦ (H (z, t)).ofLp i) x (EuclideanSpace.single j 1) := by
  let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun z ↦ (H (z, t)).ofLp i)
      (proj_i.comp (homotopyPartialX H x t)) x :=
    proj_i.hasFDerivAt.comp x (hasFDerivAt_homotopyPartialX hH)
  rw [hcomp.fderiv]
  rfl

/-- Entrywise equivalence between `euclidHomotopyPartT H x t i` and the coordinate parameter
derivative `deriv (fun s ↦ (H (x, s)).ofLp i) t` when $H$ is differentiable at $(x, t)$. -/
theorem euclidHomotopyPartT_eq_deriv_coord
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x, t)) (i : Fin n) :
    euclidHomotopyPartT H x t i = deriv (fun s ↦ (H (x, s)).ofLp i) t := by
  let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasDerivAt (fun s ↦ (H (x, s)).ofLp i)
      (proj_i (homotopyPartialT H x t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s ↦ H (x, s)) t proj_i.hasFDerivAt
      (hasDerivAt_homotopyPartialT hH)
  exact hcomp.deriv.symm

/-- Matrix–vector representation of `homotopyPartialX H x t` on `EuclideanSpace ℝ (Fin n)`. -/
theorem homotopyPartialX_eq_toLp_mulVec
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homotopyPartialX H x t v = WithLp.toLp 2 ((euclidHomotopyJacX H x t) *ᵥ v.ofLp) := by
  have hv : v = ∑ j : Fin n, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  ext i
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Invertibility bridge for the Euclidean Jacobian**: if `(euclidHomotopyJacX H x t).det` is a
unit, `homotopyPartialX H x t` upgrades to a `ContinuousLinearEquiv` whose inverse maps
`homotopyPartialT H x t` to
`WithLp.toLp 2 ((euclidHomotopyJacX H x t)⁻¹ *ᵥ euclidHomotopyPartT H x t)`. -/
theorem exists_cle_homotopyPartialX_of_isUnit_det
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hdet : IsUnit (euclidHomotopyJacX H x t).det) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = homotopyPartialX H x t ∧
      e.symm (homotopyPartialT H x t) =
        WithLp.toLp 2 ((euclidHomotopyJacX H x t)⁻¹ *ᵥ euclidHomotopyPartT H x t) := by
  let J := euclidHomotopyJacX H x t
  let eLin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := homotopyPartialX H x t
      map_add' := map_add (homotopyPartialX H x t)
      map_smul' := map_smul (homotopyPartialX H x t)
      invFun := fun w ↦ WithLp.toLp 2 (J⁻¹ *ᵥ w.ofLp)
      left_inv := fun v ↦ by
        rw [homotopyPartialX_eq_toLp_mulVec]
        change WithLp.toLp 2 (J⁻¹ *ᵥ (J *ᵥ v.ofLp)) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        rw [homotopyPartialX_eq_toLp_mulVec]
        change WithLp.toLp 2 (J *ᵥ (J⁻¹ *ᵥ w.ofLp)) = w
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec] }
  refine ⟨eLin.toContinuousLinearEquiv, ?_, rfl⟩
  ext v
  rfl

/-- **Euclidean Global Implicit Homotopy Continuation Theorem**: under nonsingularity
`IsUnit (euclidHomotopyJacX H x t).det` and the strict Euclidean velocity bound
`‖WithLp.toLp 2 ((euclidHomotopyJacX H x t)⁻¹ *ᵥ euclidHomotopyPartT H x t)‖ < d` on
$U \times [0, 1]$ with $B(x_0, d) \subseteq U$, there exists a unique continuous (and $C^1$)
solution branch $x : [0, 1] \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ in $U$
starting at $x(0) = x_0$, staying inside $B(x_0, d)$, and solving $H(x(1), 1) = 0$. -/
theorem exists_contDiffOn_homotopy_zero_euclidean
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ Set.Icc 0 1 ⊆ W)
    (hH : ContDiffOn ℝ 1 H W) (hx₀ : x₀ ∈ U) (hH0 : H (x₀, 0) = 0)
    (hd : 0 < d) (hball : Metric.ball x₀ d ⊆ U)
    (hdet : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (euclidHomotopyJacX H x t).det)
    (hvel : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ‖WithLp.toLp 2 ((euclidHomotopyJacX H x t)⁻¹ *ᵥ euclidHomotopyPartT H x t)‖ < d) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ Metric.ball x₀ d ∧ H (x t, t) = 0) ∧
      H (x 1, 1) = 0 ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Set.Icc 0 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc 0 1, y t ∈ U ∧ H (y t, t) = 0) →
        ∀ t ∈ Set.Icc 0 1, y t = x t := by
  refine exists_unique_contDiffOn_homotopy_zero hU hW hUW hH hx₀ hH0 hd hball (fun x hx t ht ↦ ?_)
  obtain ⟨e, he_eq, he_symm⟩ := exists_cle_homotopyPartialX_of_isUnit_det (hdet x hx t ht)
  refine ⟨e, he_eq, ?_⟩
  rw [he_symm]
  exact hvel x hx t ht

end EuclideanContinuation

/-! ### 5. Newton Homotopy Continuation and Hypothesis-Sharpness Counterexamples -/

section NewtonHomotopyDefs

variable {E Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Newton (global-step) homotopy** $H_F(x, t) = F(x) - (1 - t) F(x_0)$ anchored at an initial
guess $x_0 \in E$. -/
@[expose]
def newtonHomotopy (F : E → Y) (x₀ : E) (p : E × ℝ) : Y :=
  F p.1 - (1 - p.2) • F x₀

lemma newtonHomotopy_def (F : E → Y) (x₀ : E) :
    newtonHomotopy F x₀ = fun p : E × ℝ ↦ F p.1 - (1 - p.2) • F x₀ := rfl

@[simp, grind =]
lemma newtonHomotopy_apply (F : E → Y) (x₀ x : E) (t : ℝ) :
    newtonHomotopy F x₀ (x, t) = F x - (1 - t) • F x₀ := rfl

@[grind =]
lemma newtonHomotopy_zero_self (F : E → Y) (x₀ : E) :
    newtonHomotopy F x₀ (x₀, 0) = 0 := by
  simp [newtonHomotopy]

@[grind =]
lemma newtonHomotopy_one (F : E → Y) (x₀ x : E) :
    newtonHomotopy F x₀ (x, 1) = F x := by
  simp [newtonHomotopy]

lemma newtonHomotopy_eq_zero_iff {F : E → Y} {x₀ x : E} {t : ℝ} :
    newtonHomotopy F x₀ (x, t) = 0 ↔ F x = (1 - t) • F x₀ :=
  sub_eq_zero

end NewtonHomotopyDefs

section NewtonHomotopyCalc

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- $C^1$ regularity of `newtonHomotopy F x₀` on $U \times \mathbb{R}$ when $F$ is $C^1$ on $U$. -/
theorem contDiffOn_newtonHomotopy {F : E → Y} {U : Set E} (x₀ : E)
    (hF : ContDiffOn ℝ 1 F U) :
    ContDiffOn ℝ 1 (newtonHomotopy F x₀) (U ×ˢ (Set.univ : Set ℝ)) := by
  have h1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F p.1) (U ×ˢ Set.univ) :=
    hF.comp contDiff_fst.contDiffOn (fun p hp ↦ hp.1)
  have h2 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ (1 - p.2) • F x₀) (U ×ˢ Set.univ) :=
    ((contDiff_const.sub contDiff_snd).smul contDiff_const).contDiffOn
  exact h1.sub h2

/-- Total Fréchet derivative of `newtonHomotopy F x₀` at $(x, t)$ when $F$ is differentiable at
$x$. -/
theorem hasFDerivAt_newtonHomotopy {F : E → Y} {x₀ x : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt (newtonHomotopy F x₀)
      ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F x₀)) (x, t) := by
  have h1 : HasFDerivAt (fun p : E × ℝ ↦ F p.1)
      ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, t) :=
    hF.hasFDerivAt.comp (x, t) (hasFDerivAt_fst (p := (x, t)))
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • F x₀) (-F x₀) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (F x₀)
  have h3 : HasFDerivAt (fun p : E × ℝ ↦ (1 - p.2) • F x₀)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-F x₀)).comp (ContinuousLinearMap.snd ℝ E ℝ))
      (x, t) :=
    HasFDerivAt.comp (f := Prod.snd) (x, t) h2.hasFDerivAt (hasFDerivAt_snd (p := (x, t)))
  have hsub := h1.sub h3
  have heq : (fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ (-F x₀)).comp (ContinuousLinearMap.snd ℝ E ℝ) =
      (fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F x₀) := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, τ⟩
    simp [sub_eq_add_neg]
  rw [heq] at hsub
  exact hsub

/-- State partial derivative of `newtonHomotopy F x₀` at $(x, t)$ equals `fderiv ℝ F x`. -/
theorem homotopyPartialX_newtonHomotopy {F : E → Y} {x₀ x : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F x) :
    homotopyPartialX (newtonHomotopy F x₀) x t = fderiv ℝ F x := by
  rw [homotopyPartialX_def, (hasFDerivAt_newtonHomotopy (x₀ := x₀) (t := t) hF).fderiv]
  ext v
  simp

/-- Parameter partial derivative of `newtonHomotopy F x₀` at $(x, t)$ equals $F(x_0)$. -/
theorem homotopyPartialT_newtonHomotopy {F : E → Y} {x₀ x : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F x) :
    homotopyPartialT (newtonHomotopy F x₀) x t = F x₀ := by
  rw [homotopyPartialT_def, (hasFDerivAt_newtonHomotopy (x₀ := x₀) (t := t) hF).fderiv]
  simp

section CompleteNewton

variable [CompleteSpace E] [CompleteSpace Y]

/-- **Quantitative Global Newton Homotopy Continuation**: if $F : E \to Y$ is $C^1$ on an open set
$U \subseteq E$ containing $B(x_0, d)$ ($d > 0$) and $DF(x)$ is invertible on $U$ with
$\|DF(x)^{-1} F(x_0)\| < d$, then there exists a unique continuous (and $C^1$) curve
$x : [0, 1] \to E$ in $U$ with $x(0) = x_0$ and $F(x(t)) = (1 - t)F(x_0)$ on $[0, 1]$; in
particular $x(1) \in B(x_0, d)$ solves $F(x(1)) = 0$. -/
theorem exists_unique_contDiffOn_newtonHomotopy_zero
    {F : E → Y} {U : Set E} {x₀ : E} {d : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx₀ : x₀ ∈ U)
    (hd : 0 < d) (hball : Metric.ball x₀ d ⊆ U)
    (hinv : ∀ x ∈ U, ∃ e : E ≃L[ℝ] Y,
      (e : E →L[ℝ] Y) = fderiv ℝ F x ∧ ‖e.symm (F x₀)‖ < d) :
    ∃ x : ℝ → E,
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ Metric.ball x₀ d ∧ newtonHomotopy F x₀ (x t, t) = 0) ∧
      F (x 1) = 0 ∧
      ∀ y : ℝ → E, ContinuousOn y (Set.Icc 0 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc 0 1, y t ∈ U ∧ newtonHomotopy F x₀ (y t, t) = 0) →
        ∀ t ∈ Set.Icc 0 1, y t = x t := by
  let W : Set (E × ℝ) := U ×ˢ Set.univ
  have hW : IsOpen W := hU.prod isOpen_univ
  have hUW : U ×ˢ Set.Icc 0 1 ⊆ W := Set.prod_mono Subset.rfl (Set.subset_univ _)
  obtain ⟨x, hx_cd, hx0, hx_ball, hx1, hx_uniq⟩ :=
    exists_unique_contDiffOn_homotopy_zero hU hW hUW (contDiffOn_newtonHomotopy x₀ hF)
      hx₀ (newtonHomotopy_zero_self F x₀) hd hball (fun z hz t _ ↦ by
        have hz_diff : DifferentiableAt ℝ F z :=
          (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
        obtain ⟨e, he_eq, he_lt⟩ := hinv z hz
        refine ⟨e, ?_, ?_⟩
        · rw [homotopyPartialX_newtonHomotopy hz_diff, he_eq]
        · rwa [homotopyPartialT_newtonHomotopy hz_diff])
  rw [newtonHomotopy_one] at hx1
  exact ⟨x, hx_cd, hx0, hx_ball, hx1, hx_uniq⟩

/-- **Local Newton homotopy continuation near a simple root**: if $F : E \to Y$ is $C^1$ on an open
set $U \subseteq E$ and $x^* \in U$ is a simple root ($F(x^*) = 0$ with $DF(x^*) \in
\mathrm{GL}(E, Y)$), there exists $r > 0$ with $B(x^*, r) \subseteq U$ such that from every initial
guess $x_0 \in B(x^*, r)$, a $C^1$ Newton-homotopy curve $x : [0, 1] \to U$ connects $x(0) = x_0$
to $x(1) = x^*$. -/
theorem exists_local_newtonHomotopy_continuation_of_simple_root
    {F : E → Y} {U : Set E} {xStar : E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hxStar : xStar ∈ U) (hF0 : F xStar = 0)
    (heStar : ∃ eStar : E ≃L[ℝ] Y, (eStar : E →L[ℝ] Y) = fderiv ℝ F xStar) :
    ∃ r > 0, Metric.ball xStar r ⊆ U ∧
      ∀ x₀ ∈ Metric.ball xStar r, ∃ x : ℝ → E,
        ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧
        x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ newtonHomotopy F x₀ (x t, t) = 0) ∧
        x 1 = xStar := by
  obtain ⟨eStar, heStar_eq⟩ := heStar
  have hF_cdAt : ContDiffAt ℝ 1 F xStar := hF.contDiffAt (hU.mem_nhds hxStar)
  have hF_strict : HasStrictFDerivAt F (eStar : E →L[ℝ] Y) xStar := by
    rw [heStar_eq]
    exact hF_cdAt.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨sInj, hsInj_nhds, hInj⟩ := hF_strict.exists_mem_nhds_injOn
  set M : ℝ := ‖(eStar.symm : Y →L[ℝ] E)‖ + 1
  have hM_pos : 0 < M := by positivity
  have hDF_contAt : ContinuousAt (fderiv ℝ F) xStar := by
    have hcd_fderiv := hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
    have hev_eq : fderivWithin ℝ F U =ᶠ[𝓝 xStar] fderiv ℝ F := by
      filter_upwards [hU.mem_nhds hxStar] with z hz
      exact fderivWithin_of_isOpen hU hz
    exact ((hcd_fderiv xStar hxStar).continuousAt (hU.mem_nhds hxStar)).congr hev_eq
  have hev_R : ∀ᶠ z in 𝓝 xStar,
      z ∈ U ∧ z ∈ sInj ∧ M * ‖fderiv ℝ F z - (eStar : E →L[ℝ] Y)‖ < 1 / 2 := by
    refine Filter.Eventually.and (hU.mem_nhds hxStar) (Filter.Eventually.and hsInj_nhds ?_)
    have hlim : Tendsto (fun z ↦ M * ‖fderiv ℝ F z - (eStar : E →L[ℝ] Y)‖) (𝓝 xStar) (𝓝 0) := by
      have hsub : Tendsto (fun z ↦ ‖fderiv ℝ F z - (eStar : E →L[ℝ] Y)‖) (𝓝 xStar) (𝓝 0) := by
        have hc : Tendsto (fun _ : E ↦ (eStar : E →L[ℝ] Y)) (𝓝 xStar) (𝓝 (eStar : E →L[ℝ] Y)) :=
          tendsto_const_nhds
        have hdiff := (hDF_contAt.tendsto.sub hc).norm
        rwa [← heStar_eq, sub_self, norm_zero] at hdiff
      simpa using hsub.const_mul M
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp hev_R
  set d : ℝ := R / 2 with hd_def
  have hd_pos : 0 < d := by positivity
  have hev_r : ∀ᶠ x₀ in 𝓝 xStar, 2 * M * ‖F x₀‖ < d := by
    have hlim : Tendsto (fun x₀ ↦ 2 * M * ‖F x₀‖) (𝓝 xStar) (𝓝 0) := by
      simpa [hF0] using (hF_cdAt.continuousAt.tendsto.norm).const_mul (2 * M)
    exact hlim.eventually (gt_mem_nhds hd_pos)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev_r
  set r : ℝ := min (R / 2) r₀
  have hr_pos : 0 < r := lt_min (by positivity) hr₀_pos
  have hr_sub_U : Metric.ball xStar r ⊆ U := by
    intro z hz
    have hzR : dist z xStar < R := by
      have : r ≤ R / 2 := min_le_left _ _
      linarith [Metric.mem_ball.mp hz]
    exact (hR hzR).1
  refine ⟨r, hr_pos, hr_sub_U, fun x₀ hx₀ ↦ ?_⟩
  let UR : Set E := Metric.ball xStar R
  have hUR_sub_U : UR ⊆ U := fun z hz ↦ (hR (Metric.mem_ball.mp hz)).1
  have hx₀_UR : x₀ ∈ UR := by
    rw [Metric.mem_ball] at hx₀ ⊢
    have : r ≤ R / 2 := min_le_left _ _
    linarith
  have hball_UR : Metric.ball x₀ d ⊆ UR := by
    intro z hz
    rw [Metric.mem_ball] at hz hx₀ ⊢
    have hr_le : r ≤ R / 2 := min_le_left _ _
    calc
      dist z xStar ≤ dist z x₀ + dist x₀ xStar := dist_triangle z x₀ xStar
      _ < d + r := add_lt_add hz hx₀
      _ ≤ R / 2 + R / 2 := by linarith [hd_def]
      _ = R := by ring
  have hF_small : 2 * M * ‖F x₀‖ < d :=
    hr₀ (lt_of_lt_of_le (Metric.mem_ball.mp hx₀) (min_le_right _ _))
  have hinv_UR : ∀ z ∈ UR, ∃ e : E ≃L[ℝ] Y,
      (e : E →L[ℝ] Y) = fderiv ℝ F z ∧ ‖e.symm (F x₀)‖ < d := by
    intro z hz
    obtain ⟨_, _, hpert⟩ := hR (Metric.mem_ball.mp hz)
    have hA_inv : (eStar : E →L[ℝ] Y).IsInvertible := ⟨eStar, rfl⟩
    have hA_norm : ‖(eStar : E →L[ℝ] Y).inverse‖ ≤ M := by
      rw [ContinuousLinearMap.inverse_equiv]
      linarith [show M = ‖(eStar.symm : Y →L[ℝ] E)‖ + 1 from rfl]
    have hpert1 : M * ‖fderiv ℝ F z - (eStar : E →L[ℝ] Y)‖ < 1 := by linarith
    obtain ⟨e, he_eq⟩ := hA_inv.of_mul_norm_sub_lt hA_norm hpert1
    have hnorm_inv := hA_inv.norm_inverse_le_of_mul_norm_sub_lt hA_norm hpert1
    rw [← he_eq, ContinuousLinearMap.inverse_equiv] at hnorm_inv
    have hden_pos : 0 < 1 - M * ‖(e : E →L[ℝ] Y) - (eStar : E →L[ℝ] Y)‖ := by
      rw [he_eq]
      linarith
    have he_le_2M : ‖(e.symm : Y →L[ℝ] E)‖ ≤ 2 * M := by
      have hden_ge : (1 : ℝ) / 2 ≤ 1 - M * ‖(e : E →L[ℝ] Y) - (eStar : E →L[ℝ] Y)‖ := by
        rw [he_eq]
        linarith
      refine hnorm_inv.trans ?_
      rw [div_le_iff₀ hden_pos]
      nlinarith
    refine ⟨e, he_eq, ?_⟩
    calc
      ‖e.symm (F x₀)‖ ≤ ‖(e.symm : Y →L[ℝ] E)‖ * ‖F x₀‖ :=
        ContinuousLinearMap.le_opNorm (e.symm : Y →L[ℝ] E) (F x₀)
      _ ≤ (2 * M) * ‖F x₀‖ := mul_le_mul_of_nonneg_right he_le_2M (norm_nonneg _)
      _ < d := hF_small
  obtain ⟨x, hx_cd, hx0, hx_ball, hx1_F, _⟩ :=
    exists_unique_contDiffOn_newtonHomotopy_zero Metric.isOpen_ball (hF.mono hUR_sub_U)
      hx₀_UR hd_pos hball_UR hinv_UR
  refine ⟨x, hx_cd, hx0, fun t ht ↦ ⟨hUR_sub_U (hball_UR (hx_ball t ht).1), (hx_ball t ht).2⟩, ?_⟩
  have hx1_UR : x 1 ∈ UR := hball_UR (hx_ball 1 (Set.right_mem_Icc.mpr zero_le_one)).1
  have hx1_sInj : x 1 ∈ sInj := (hR (Metric.mem_ball.mp hx1_UR)).2.1
  have hxStar_sInj : xStar ∈ sInj := (hR (by simpa using hR_pos)).2.1
  exact hInj hx1_sInj hxStar_sInj (hx1_F.trans hF0.symm)

end CompleteNewton

end NewtonHomotopyCalc

/-! ### 6. Hypothesis-Sharpness Counterexamples on `EuclideanSpace ℝ (Fin 1)` -/

section SharpnessCounterexamples

/-- **Sharpness of strictness `< d` in Krantz–Parks continuation**: on `EuclideanSpace ℝ (Fin 1)`,
with $U = B(0, 1)$, $W = U \times \mathbb{R}$, $d = 1$, and $x_0 = 0$, the piecewise-defined map
$H(x, t) = x - t e_0$ for $\|x\| < 1$ and $e_0$ otherwise is $C^1$ on $W$, satisfies $H(0, 0) = 0$,
$\det J_x H(x, t) = 1$ (unit), and $\|(J_x H(x, t))^{-1} \partial_t H(x, t)\|_2 = 1 \le d$
throughout $U \times [0, 1]$, yet $H(x, 1) \ne 0$ for every $x \in \mathrm{EuclideanSpace}\,
\mathbb{R}\,(\mathrm{Fin}\,1)$. -/
theorem exists_homotopy_sharpness_le_bound_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let e₀ : E1 := EuclideanSpace.single 0 1
    let U : Set E1 := Metric.ball 0 1
    let W : Set (E1 × ℝ) := U ×ˢ Set.univ
    let H : E1 × ℝ → E1 := fun p ↦ if ‖p.1‖ < 1 then p.1 - p.2 • e₀ else e₀
    IsOpen U ∧ IsOpen W ∧ U ×ˢ Set.Icc 0 1 ⊆ W ∧
      ContDiffOn ℝ 1 H W ∧
      (0 : E1) ∈ U ∧ H (0, 0) = 0 ∧ Metric.ball (0 : E1) 1 ⊆ U ∧
      (∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (euclidHomotopyJacX H x t).det ∧
        ‖WithLp.toLp 2 ((euclidHomotopyJacX H x t)⁻¹ *ᵥ euclidHomotopyPartT H x t)‖ = 1) ∧
      (∀ x : E1, H (x, 1) ≠ 0) := by
  intro E1 e₀ U W H
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hU : IsOpen U := Metric.isOpen_ball
  have hW : IsOpen W := hU.prod isOpen_univ
  have hUW : U ×ˢ Set.Icc 0 1 ⊆ W := Set.prod_mono Subset.rfl (Set.subset_univ _)
  let Hlin : E1 × ℝ → E1 := fun p ↦ p.1 - p.2 • e₀
  have hH_eq : Set.EqOn H Hlin W := by
    intro p hp
    have hp1 : ‖p.1‖ < 1 := by simpa [U, Metric.mem_ball] using hp.1
    simp [H, Hlin, hp1]
  have hHlin_cd : ContDiff ℝ 1 Hlin :=
    contDiff_fst.sub (contDiff_snd.smul contDiff_const)
  have hH_cd : ContDiffOn ℝ 1 H W := hHlin_cd.contDiffOn.congr hH_eq
  have h0_mem : (0 : E1) ∈ U := by simp [U]
  have hH0 : H (0, 0) = 0 := by simp [H]
  refine ⟨hU, hW, hUW, hH_cd, h0_mem, hH0, Subset.rfl, ?_, ?_⟩
  · intro x hx t _
    have hpW : (x, t) ∈ W := ⟨hx, Set.mem_univ t⟩
    have hev : H =ᶠ[𝓝 (x, t)] Hlin :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hpW) hH_eq
    have hfderiv_lin : HasFDerivAt Hlin
        ((ContinuousLinearMap.fst ℝ E1 ℝ) -
          (ContinuousLinearMap.toSpanSingleton ℝ e₀).comp (ContinuousLinearMap.snd ℝ E1 ℝ))
        (x, t) := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
        simpa using (hasDerivAt_id t).smul_const e₀
      exact (hasFDerivAt_fst (p := (x, t))).sub
        (HasFDerivAt.comp (f := Prod.snd) (x, t) h2.hasFDerivAt (hasFDerivAt_snd (p := (x, t))))
    have hfderiv_H : fderiv ℝ H (x, t) =
        (ContinuousLinearMap.fst ℝ E1 ℝ) -
          (ContinuousLinearMap.toSpanSingleton ℝ e₀).comp (ContinuousLinearMap.snd ℝ E1 ℝ) :=
      hev.fderiv_eq.trans hfderiv_lin.fderiv
    have hJac : euclidHomotopyJacX H x t = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [euclidHomotopyJacX_apply, homotopyPartialX_apply, hfderiv_H]
    have hPartT : euclidHomotopyPartT H x t = fun _ ↦ (-1 : ℝ) := by
      ext i
      fin_cases i
      simp [euclidHomotopyPartT_apply, homotopyPartialT_def, hfderiv_H, he₀_0]
    refine ⟨?_, ?_⟩
    · rw [hJac, Matrix.det_one]
      exact isUnit_one
    · rw [hJac, inv_one, Matrix.one_mulVec, hPartT]
      have hvec : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) : E1) = -e₀ := by
        apply PiLp.ext
        intro i
        fin_cases i
        change (-1 : ℝ) = -(e₀.ofLp 0)
        rw [he₀_0]
      rw [hvec, norm_neg, he₀_norm]
  · intro x hx1
    dsimp only [H] at hx1
    split_ifs at hx1 with hlt
    · have hxeq : x = e₀ := sub_eq_zero.mp (by simpa using hx1)
      rw [hxeq, he₀_norm] at hlt
      exact lt_irrefl 1 hlt
    · have h0 : e₀.ofLp 0 = 0 := congrArg (fun v : E1 ↦ v.ofLp 0) hx1
      linarith [he₀_0, h0]

/-- **Sharpness of global nonsingularity of `D_x H` (interior fold bifurcation)**: the smooth
polynomial homotopy $H(x, t) = (x_0^2 + t - 1/2) e_0$ on `EuclideanSpace ℝ (Fin 1)` satisfies
$H((1/\sqrt{2}) e_0, 0) = 0$ with invertible initial Jacobian $\det J_x H(x_0, 0) = \sqrt{2} \ne 0$
and is bounded on every bounded tube $B(x_0, d) \times [0, 1]$, yet has an interior fold point
$D_x H(0, 1/2) = 0$ and satisfies $H(x, 1) \ne 0$ for every $x$. -/
theorem exists_homotopy_sharpness_fold_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let e₀ : E1 := EuclideanSpace.single 0 1
    let x₀ : E1 := (1 / Real.sqrt 2) • e₀
    let H : E1 × ℝ → E1 := fun p ↦ ((p.1.ofLp 0) ^ 2 + p.2 - 1 / 2) • e₀
    ContDiff ℝ ⊤ H ∧
      H (x₀, 0) = 0 ∧
      IsUnit (euclidHomotopyJacX H x₀ 0).det ∧
      homotopyPartialX H 0 (1 / 2) = 0 ∧
      (∃ B > 0, ∀ p ∈ Metric.ball x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖H p‖ ≤ B) ∧
      (∀ x : E1, H (x, 1) ≠ 0) := by
  intro E1 e₀ x₀ H
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hx₀_0 : x₀.ofLp 0 = 1 / Real.sqrt 2 := by
    change (1 / Real.sqrt 2) * e₀.ofLp 0 = 1 / Real.sqrt 2
    rw [he₀_0, mul_one]
  let coord0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hH_cd : ContDiff ℝ ⊤ H := by
    have hcoord : ContDiff ℝ ⊤ (fun p : E1 × ℝ ↦ coord0 p.1) :=
      coord0.contDiff.comp contDiff_fst
    exact (((hcoord.pow 2).add contDiff_snd).sub contDiff_const).smul contDiff_const
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hH0 : H (x₀, 0) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    change ((x₀.ofLp 0) ^ 2 + 0 - 1 / 2) * e₀.ofLp 0 = 0
    rw [hx₀_0, hsq2, he₀_0]
    ring
  have hHasFDeriv : ∀ x : E1, ∀ t : ℝ,
      HasFDerivAt H
        ((ContinuousLinearMap.toSpanSingleton ℝ e₀).comp
          ((2 * x.ofLp 0) • (coord0.comp (ContinuousLinearMap.fst ℝ E1 ℝ)) +
            ContinuousLinearMap.snd ℝ E1 ℝ)) (x, t) := by
    intro x t
    have h1 : HasFDerivAt (fun p : E1 × ℝ ↦ coord0 p.1)
        (coord0.comp (ContinuousLinearMap.fst ℝ E1 ℝ)) (x, t) :=
      coord0.hasFDerivAt.comp (x, t) (hasFDerivAt_fst (p := (x, t)))
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * coord0 x) (coord0 x) := by
      have hp := hasDerivAt_pow 2 (coord0 x)
      have hval : ((2 : ℕ) : ℝ) * (coord0 x) ^ (2 - 1) = 2 * coord0 x := by norm_num
      rwa [hval] at hp
    have hsq : HasFDerivAt (fun p : E1 × ℝ ↦ (coord0 p.1) ^ 2)
        ((2 * coord0 x) • (coord0.comp (ContinuousLinearMap.fst ℝ E1 ℝ))) (x, t) :=
      HasDerivAt.comp_hasFDerivAt (f := fun p : E1 × ℝ ↦ coord0 p.1) (x, t) hpow h1
    have hsc : HasFDerivAt (fun p : E1 × ℝ ↦ (coord0 p.1) ^ 2 + p.2 - 1 / 2)
        ((2 * coord0 x) • (coord0.comp (ContinuousLinearMap.fst ℝ E1 ℝ)) +
          ContinuousLinearMap.snd ℝ E1 ℝ) (x, t) :=
      (hsq.add (hasFDerivAt_snd (p := (x, t)))).sub_const (1 / 2)
    have hsmul_d : HasDerivAt (fun r : ℝ ↦ r • e₀) e₀ ((coord0 x) ^ 2 + t - 1 / 2) := by
      have hs := (hasDerivAt_id' ((coord0 x) ^ 2 + t - 1 / 2)).smul_const e₀
      rwa [one_smul] at hs
    exact HasFDerivAt.comp (f := fun p : E1 × ℝ ↦ (coord0 p.1) ^ 2 + p.2 - 1 / 2)
      (x, t) hsmul_d.hasFDerivAt hsc
  refine ⟨hH_cd, hH0, ?_, ?_, ?_, ?_⟩
  · have hdet : (euclidHomotopyJacX H x₀ 0).det = Real.sqrt 2 := by
      rw [Matrix.det_fin_one]
      have hf := (hHasFDeriv x₀ 0).fderiv
      have hcalc : euclidHomotopyJacX H x₀ 0 0 0 = 2 * (1 / Real.sqrt 2) := by
        rw [euclidHomotopyJacX_apply, homotopyPartialX_apply, hf]
        change (((2 * x₀.ofLp 0) * e₀.ofLp 0 + 0) * e₀.ofLp 0) = 2 * (1 / Real.sqrt 2)
        rw [hx₀_0, he₀_0]
        ring
      rw [hcalc]
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp
      exact (Real.sq_sqrt (by norm_num)).symm
    rw [hdet]
    exact Ne.isUnit (Real.sqrt_ne_zero'.mpr (by norm_num))
  · have hf := (hHasFDeriv 0 (1 / 2)).fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    fin_cases i
    rw [homotopyPartialX_apply, hf]
    have h0_0 : (0 : E1).ofLp 0 = 0 := rfl
    change (((2 * (0 : E1).ofLp 0) * v.ofLp 0 + 0) * e₀.ofLp 0) = 0
    rw [h0_0]
    ring
  · refine ⟨(‖x₀‖ + 1) ^ 2 + 2, by positivity, fun p hp ↦ ?_⟩
    have hp1 : ‖p.1‖ < ‖x₀‖ + 1 := by
      have hdist : ‖p.1 - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
      calc
        ‖p.1‖ = ‖(p.1 - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖p.1 - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := add_comm _ _
    have hc0 : |p.1.ofLp 0| ≤ ‖p.1‖ := by
      simpa using PiLp.norm_apply_le p.1 0
    have hsq_le : (p.1.ofLp 0) ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := by
      have habs_le : |p.1.ofLp 0| ≤ ‖x₀‖ + 1 := hc0.trans hp1.le
      nlinarith [sq_abs (p.1.ofLp 0), abs_nonneg (p.1.ofLp 0)]
    have ht0 : 0 ≤ p.2 := hp.2.1
    have ht1 : p.2 ≤ 1 := hp.2.2
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1.ofLp 0)]
  · intro x hx1
    have h0 : (H (x, 1)).ofLp 0 = 0 := congrArg (fun v : E1 ↦ v.ofLp 0) hx1
    have hval : (H (x, 1)).ofLp 0 = (x.ofLp 0) ^ 2 + 1 / 2 := by
      change ((x.ofLp 0) ^ 2 + 1 - 1 / 2) * e₀.ofLp 0 = (x.ofLp 0) ^ 2 + 1 / 2
      rw [he₀_0]
      ring
    nlinarith [sq_nonneg (x.ofLp 0), h0, hval]

end SharpnessCounterexamples

end NumericalAnalysis.NonlinearEquations
