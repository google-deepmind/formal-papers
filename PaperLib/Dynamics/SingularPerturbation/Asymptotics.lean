module

public import PaperLib.Dynamics.SingularPerturbation.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall

/-!
# Singular Perturbation Asymptotic Expansions and Contraction Tracking

First-order invariance PDE differentiation, uniqueness of the $O(\epsilon)$ graph term, uniform
$O(\epsilon^2)$ Taylor bounds on compact base sets, uniform $O(|\epsilon|)$ reduced vector-field
bounds, and uniform-in-time Grönwall tracking under linear contraction:

1. **First-order invariance PDE (`Dynamics.deriv_eps_zero_of_invarianceResidualPDE`,
   `Dynamics.eq_of_firstOrderInvariance_of_zero_notMem_spectrum`)**: differentiating
   `Dynamics.invarianceResidualPDE` at $\epsilon = 0$ yields the linear first-order equation
   $\mathrm{d}_x f(h_0(y), y, 0)[\partial_\epsilon h(y, 0)] + \partial_\epsilon f(h_0(y), y, 0) =
   \mathrm{d}_y h_0(y)[g(h_0(y), y, 0)]$, which uniquely determines $\partial_\epsilon h(y, 0)$
   whenever $0 \notin \sigma_{\mathbb{C}}(\mathrm{d}_x f(h_0(y), y, 0))$.
2. **Uniform quadratic Taylor and reduced-field bounds
   (`Dynamics.exists_uniform_firstOrder_sq_bound_of_isCompact`,
   `Dynamics.exists_firstOrder_sq_bound_at`, `Dynamics.isBigO_sub_firstOrder_sq`,
   `Dynamics.exists_uniform_reducedField_bound_of_isCompact`)**: uniform $O(\epsilon^2)$ Taylor
   remainder estimates on compact subsets $K_s \subseteq V_s$, pointwise `Asymptotics.IsBigO`
   as $\epsilon \to 0$, and uniform $O(|\epsilon|)$ bounds on
   $g(h(y, \epsilon), y, \epsilon) - g(h_0(y), y, 0)$.
3. **Uniform linear contraction tracking (`Dynamics.norm_sub_linearDecay_le_of_perturbation`)**:
   Grönwall tracking bound $\|z(t) - (z^* + e^{-\lambda t}(z(0) - z^*))\| \le
   \frac{M}{\lambda}(1 - e^{-\lambda t}) \le \frac{M}{\lambda}$ for forced linear decay
   $\dot z = -\lambda(z - z^*) + r(t)$ with $\|r(t)\| \le M$.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Dynamics.deriv_eps_zero_of_invarianceResidualPDE`: first-order $\epsilon$-derivative identity
  from `Dynamics.invarianceResidualPDE`.
* `Dynamics.eq_of_firstOrderInvariance_of_zero_notMem_spectrum`: uniqueness of
  $\partial_\epsilon h(y, 0)$ when $0 \notin \sigma_{\mathbb{C}}(\mathrm{d}_x f(h_0(y), y, 0))$.
* `Dynamics.exists_uniform_firstOrder_sq_bound_of_isCompact`,
  `Dynamics.exists_firstOrder_sq_bound_at`, `Dynamics.isBigO_sub_firstOrder_sq`: compact and
  pointwise $O(\epsilon^2)$ Taylor expansions.
* `Dynamics.exists_uniform_reducedField_bound_of_isCompact`: compact $O(|\epsilon|)$ reduced
  vector-field approximation bound.
* `Dynamics.norm_sub_linearDecay_le_of_perturbation`: uniform-in-time Grönwall tracking under
  linear contraction.

## References

* Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert, *Slow-fast dynamics of strongly coupled
  adaptive frequency oscillators*, arXiv:2108.07423 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric Asymptotics

/-! ### First-order PDE differentiation, uniform $O(\epsilon^2)$ Taylor expansion, and tracking -/

section AsymptoticsAndTracking

variable {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]

private lemma deriv_smul_continuousAt_zero {A : ℝ → Ef} (hA : ContinuousAt A 0) :
    HasDerivAt (fun ε : ℝ ↦ ε • A ε) (A 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : (fun ε : ℝ ↦ ε⁻¹ • ((0 + ε) • A (0 + ε) - (0 : ℝ) • A 0)) =ᶠ[𝓝[≠] 0] A := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [smul_smul, inv_mul_cancel₀ hε]
  exact (hA.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

private lemma continuousAt_fderiv_y_slice {h : Es → ℝ → Ef} {Vs : Set Es} {ε₀ : ℝ}
    (hVs : IsOpen Vs) (hε₀ : 0 < ε₀)
    (hh : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    {y : Es} (hy : y ∈ Vs) :
    ContinuousAt (fun ε : ℝ ↦ fderiv ℝ (fun y' ↦ h y' ε) y) 0 := by
  have hΩ : IsOpen (Vs ×ˢ Metric.ball (0 : ℝ) ε₀) := hVs.prod Metric.isOpen_ball
  have hmem : (y, (0 : ℝ)) ∈ Vs ×ˢ Metric.ball (0 : ℝ) ε₀ := ⟨hy, Metric.mem_ball_self hε₀⟩
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : Es × ℝ ↦ h p.1 p.2))
      (Vs ×ˢ Metric.ball 0 ε₀) :=
    hh.fderiv_of_isOpen hΩ (by norm_num)
  have hfd_cont : ContinuousAt (fderiv ℝ (fun p : Es × ℝ ↦ h p.1 p.2)) (y, 0) :=
    hfd_cd.continuousOn.continuousAt (hΩ.mem_nhds hmem)
  have heval_cont : ContinuousAt (fun ε : ℝ ↦
      (fderiv ℝ (fun p : Es × ℝ ↦ h p.1 p.2) (y, ε)).comp
        (ContinuousLinearMap.inl ℝ Es ℝ)) 0 :=
    ((ContinuousLinearMap.compL ℝ Es (Es × ℝ) Ef).flip
      (ContinuousLinearMap.inl ℝ Es ℝ)).continuous.continuousAt.comp
      (hfd_cont.comp (continuousAt_const.prodMk continuousAt_id))
  refine heval_cont.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀)] with ε hε
  have hp_diff : DifferentiableAt ℝ (fun p : Es × ℝ ↦ h p.1 p.2) (y, ε) :=
    (hh.contDiffAt (hΩ.mem_nhds ⟨hy, hε⟩)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun y' : Es ↦ (y', ε)) (ContinuousLinearMap.inl ℝ Es ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const ε y)
  exact ((hp_diff.hasFDerivAt.comp y hinl).fderiv).symm

/-- **First-order PDE differentiation**: differentiating the invariance PDE
$\epsilon\,\mathrm{d}_y h(y, \epsilon)[g(h(y, \epsilon), y, \epsilon)] =
f(h(y, \epsilon), y, \epsilon)$
with respect to $\epsilon$ at $\epsilon = 0$ yields the linear first-order equation
$\mathrm{d}_x f(h_0(y), y, 0)[\partial_\epsilon h(y, 0)] + \partial_\epsilon f(h_0(y), y, 0) =
\mathrm{d}_y h_0(y)[g(h_0(y), y, 0)]$. -/
theorem deriv_eps_zero_of_invarianceResidualPDE {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Vs : Set Es} {h0 : Es → Ef} {h : Es → ℝ → Ef} {ε₀ : ℝ}
    (hVs : IsOpen Vs) (hε₀ : 0 < ε₀)
    (hh : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    (hh0 : ∀ y ∈ Vs, h y 0 = h0 y)
    (hpde : ∀ y ∈ Vs, ∀ ε ∈ Metric.ball 0 ε₀, invarianceResidualPDE f g h y ε = 0)
    {y : Es} (hy : y ∈ Vs)
    (hf : DifferentiableAt ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0))
    (hg : ContinuousAt (fun q : Ef × ℝ ↦ g q.1 y q.2) (h0 y, 0)) :
    fderiv ℝ (fun x ↦ f x y 0) (h0 y) (deriv (fun ε ↦ h y ε) 0) +
        deriv (fun ε ↦ f (h0 y) y ε) 0 =
      fderiv ℝ h0 y (g (h0 y) y 0) := by
  have hΩ : IsOpen (Vs ×ˢ Metric.ball (0 : ℝ) ε₀) := hVs.prod Metric.isOpen_ball
  have hmem : (y, (0 : ℝ)) ∈ Vs ×ˢ Metric.ball (0 : ℝ) ε₀ := ⟨hy, Metric.mem_ball_self hε₀⟩
  have hε_cd : ContDiffAt ℝ 2 (fun ε : ℝ ↦ h y ε) 0 :=
    (hh.contDiffAt (hΩ.mem_nhds hmem)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hε_diff : DifferentiableAt ℝ (fun ε ↦ h y ε) 0 := hε_cd.differentiableAt (by simp)
  have hpair : HasDerivAt (fun ε : ℝ ↦ (h y ε, ε)) (deriv (fun ε ↦ h y ε) 0, 1) 0 :=
    hε_diff.hasDerivAt.prodMk (hasDerivAt_id' 0)
  have hrhs_deriv : HasDerivAt (fun ε ↦ f (h y ε) y ε)
      (fderiv ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0)
        (deriv (fun ε ↦ h y ε) 0, 1)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (f := fun ε : ℝ ↦ (h y ε, ε)) hpair
      (by simp [hh0 y hy])
  have hx_der : fderiv ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0) (deriv (fun ε ↦ h y ε) 0, 0) =
      fderiv ℝ (fun x ↦ f x y 0) (h0 y) (deriv (fun ε ↦ h y ε) 0) := by
    have hinl : HasFDerivAt (fun x : Ef ↦ (x, (0 : ℝ))) (ContinuousLinearMap.inl ℝ Ef ℝ) (h0 y) :=
      (hasFDerivAt_id (h0 y)).prodMk (hasFDerivAt_const (0 : ℝ) (h0 y))
    have hcomp := (hf.hasFDerivAt.comp (h0 y) hinl).fderiv
    exact ContinuousLinearMap.ext_iff.mp hcomp.symm (deriv (fun ε ↦ h y ε) 0)
  have he_der : fderiv ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0) (0, 1) =
      deriv (fun ε ↦ f (h0 y) y ε) 0 := by
    have hinr : HasDerivAt (fun ε : ℝ ↦ (h0 y, ε)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (h0 y)).prodMk (hasDerivAt_id' 0)
    exact ((hf.hasFDerivAt.comp_hasDerivAt 0 hinr).deriv).symm
  have hrhs_eq : fderiv ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0)
      (deriv (fun ε ↦ h y ε) 0, 1) =
      fderiv ℝ (fun x ↦ f x y 0) (h0 y) (deriv (fun ε ↦ h y ε) 0) +
        deriv (fun ε ↦ f (h0 y) y ε) 0 := by
    rw [show (deriv (fun ε ↦ h y ε) 0, (1 : ℝ)) =
        (deriv (fun ε ↦ h y ε) 0, (0 : ℝ)) + ((0 : Ef), (1 : ℝ)) by ext <;> simp,
      map_add, hx_der, he_der]
  let A : ℝ → Ef := fun ε ↦ fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε)
  have hA_cont : ContinuousAt A 0 := by
    have hfd_cont := continuousAt_fderiv_y_slice hVs hε₀ hh hy
    have hg_cont : ContinuousAt (fun ε : ℝ ↦ g (h y ε) y ε) 0 :=
      hg.comp_of_eq (f := fun ε : ℝ ↦ (h y ε, ε))
        (hε_diff.continuousAt.prodMk continuousAt_id) (by simp [hh0 y hy])
    exact ContinuousAt.clm_apply hfd_cont hg_cont
  have hlhs_deriv : HasDerivAt (fun ε : ℝ ↦ ε • A ε) (A 0) 0 := deriv_smul_continuousAt_zero hA_cont
  have hev : (fun ε : ℝ ↦ ε • A ε) =ᶠ[𝓝 0] fun ε : ℝ ↦ f (h y ε) y ε := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀)] with ε hε
    exact invarianceResidualPDE_eq_zero_iff.mp (hpde y hy ε hε)
  have hA0 : A 0 = fderiv ℝ h0 y (g (h0 y) y 0) := by
    have hslice_eq : (fun y' : Es ↦ h y' 0) =ᶠ[𝓝 y] h0 := by
      filter_upwards [hVs.mem_nhds hy] with y' hy'
      exact hh0 y' hy'
    simp only [A, hh0 y hy, hslice_eq.fderiv_eq]
  rw [← hrhs_eq, ← hA0]
  exact ((hlhs_deriv.congr_of_eventuallyEq hev.symm).unique hrhs_deriv).symm

/-- **Uniqueness of the first-order term**: if $0 \notin \sigma_{\mathbb{C}}(L_y)$ for
$L_y = \mathrm{d}_x f(h_0(y), y, 0)$ (in finite dimension) and $h_1(y)$ satisfies the exact same
first-order linear equation as $\partial_\epsilon h(y, 0)$, then
$\partial_\epsilon h(y, 0) = h_1(y)$. -/
theorem eq_of_firstOrderInvariance_of_zero_notMem_spectrum [FiniteDimensional ℝ Ef]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {Vs : Set Es} {h0 h1 : Es → Ef}
    {h : Es → ℝ → Ef} {ε₀ : ℝ}
    (hVs : IsOpen Vs) (hε₀ : 0 < ε₀)
    (hh : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    (hh0 : ∀ y ∈ Vs, h y 0 = h0 y)
    (hpde : ∀ y ∈ Vs, ∀ ε ∈ Metric.ball 0 ε₀, invarianceResidualPDE f g h y ε = 0)
    {y : Es} (hy : y ∈ Vs)
    (hf : DifferentiableAt ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0))
    (hg : ContinuousAt (fun q : Ef × ℝ ↦ g q.1 y q.2) (h0 y, 0))
    (h0_notMem :
      (0 : ℂ) ∉ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap)
    (hh1 : fderiv ℝ (fun x ↦ f x y 0) (h0 y) (h1 y) + deriv (fun ε ↦ f (h0 y) y ε) 0 =
      fderiv ℝ h0 y (g (h0 y) y 0)) :
    deriv (fun ε ↦ h y ε) 0 = h1 y := by
  have heq := deriv_eps_zero_of_invarianceResidualPDE hVs hε₀ hh hh0 hpde hy hf hg
  have hsub : fderiv ℝ (fun x ↦ f x y 0) (h0 y) (deriv (fun ε ↦ h y ε) 0 - h1 y) = 0 := by
    rw [map_sub]
    have hdiff_zero :
        (fderiv ℝ (fun x ↦ f x y 0) (h0 y) (deriv (fun ε ↦ h y ε) 0) +
          deriv (fun ε ↦ f (h0 y) y ε) 0) -
        (fderiv ℝ (fun x ↦ f x y 0) (h0 y) (h1 y) +
          deriv (fun ε ↦ f (h0 y) y ε) 0) = 0 := by
      rw [heq, hh1, sub_self]
    abel_nf at hdiff_zero ⊢
    exact hdiff_zero
  by_contra hne
  exact h0_notMem (zero_mem_complexifiedSpectrum_of_ker_ne_bot (sub_ne_zero.mpr hne) hsub)

/-- **Uniform $O(\epsilon^2)$ Taylor bound on compact base sets**: if $h(y, \epsilon)$ is $C^2$
on $V_s \times B(0, \epsilon_0)$ with $h(y, 0) = h_0(y)$ and $\partial_\epsilon h(y, 0) = h_1(y)$
on $V_s$, then for every compact $K_s \subseteq V_s$ there exist $\epsilon_1 \in (0, \epsilon_0)$
and $C \ge 0$ such that $\|h(y, \epsilon) - (h_0(y) + \epsilon h_1(y))\| \le C \epsilon^2$
uniformly for $(y, \epsilon) \in K_s \times B(0, \epsilon_1)$. -/
theorem exists_uniform_firstOrder_sq_bound_of_isCompact {Vs Ks : Set Es} {h0 h1 : Es → Ef}
    {h : Es → ℝ → Ef} {ε₀ : ℝ} (hVs : IsOpen Vs) (hKs_comp : IsCompact Ks)
    (hKs_sub : Ks ⊆ Vs) (hε₀ : 0 < ε₀)
    (hh : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    (hh0 : ∀ y ∈ Vs, h y 0 = h0 y)
    (hh1 : ∀ y ∈ Vs, deriv (fun ε ↦ h y ε) 0 = h1 y) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∃ C ≥ 0, ∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      ‖h y ε - (h0 y + ε • h1 y)‖ ≤ C * ε ^ 2 := by
  let φ : Es × ℝ → Ef := fun p ↦ h p.1 p.2
  let D1 : Es × ℝ → Ef := fun p ↦ fderiv ℝ φ p (0, 1)
  let D2 : Es × ℝ → Ef := fun p ↦ fderiv ℝ D1 p (0, 1)
  have hΩ : IsOpen (Vs ×ˢ Metric.ball (0 : ℝ) ε₀) := hVs.prod Metric.isOpen_ball
  have hfd1_cd : ContDiffOn ℝ 1 (fderiv ℝ φ) (Vs ×ˢ Metric.ball 0 ε₀) :=
    hh.fderiv_of_isOpen hΩ (by norm_num)
  have heval_cd : ContDiff ℝ ⊤ (fun L : (Es × ℝ →L[ℝ] Ef) ↦ L ((0 : Es), (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ Ef ((0 : Es), (1 : ℝ))).contDiff
  have hD1_cd : ContDiffOn ℝ 1 D1 (Vs ×ˢ Metric.ball 0 ε₀) :=
    (heval_cd.of_le le_top).comp_contDiffOn hfd1_cd
  have hfd2_cd : ContDiffOn ℝ 0 (fderiv ℝ D1) (Vs ×ˢ Metric.ball 0 ε₀) :=
    hD1_cd.fderiv_of_isOpen hΩ (by norm_num)
  have hD2_cont : ContinuousOn D2 (Vs ×ˢ Metric.ball 0 ε₀) :=
    ((ContinuousLinearMap.apply ℝ Ef ((0 : Es), (1 : ℝ))).continuous.comp_continuousOn
      hfd2_cd.continuousOn)
  let ε₁ : ℝ := ε₀ / 2
  have hε₁_pos : 0 < ε₁ := half_pos hε₀
  have hε₁_lt : ε₁ < ε₀ := half_lt_self hε₀
  have hK_comp : IsCompact (Ks ×ˢ Metric.closedBall (0 : ℝ) ε₁) :=
    hKs_comp.prod (isCompact_closedBall 0 ε₁)
  have hK_sub : Ks ×ˢ Metric.closedBall (0 : ℝ) ε₁ ⊆ Vs ×ˢ Metric.ball (0 : ℝ) ε₀ :=
    Set.prod_mono hKs_sub (Metric.closedBall_subset_ball hε₁_lt)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hD2_cont.mono hK_sub)
  let M : ℝ := max M₀ 0
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, M, le_max_right M₀ 0, fun y hy ε hε ↦ ?_⟩
  let r : ℝ → Ef := fun t ↦ h y t - (h0 y + t • h1 y)
  let r' : ℝ → Ef := fun t ↦ D1 (y, t) - h1 y
  have hr_deriv : ∀ t ∈ Metric.closedBall (0 : ℝ) ε₁, HasDerivAt r (r' t) t := by
    intro t ht
    have ht_mem : (y, t) ∈ Vs ×ˢ Metric.ball (0 : ℝ) ε₀ := hK_sub ⟨hy, ht⟩
    have hφ_diff : DifferentiableAt ℝ φ (y, t) :=
      (hh.contDiffAt (hΩ.mem_nhds ht_mem)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : Es), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
    have hh_t : HasDerivAt (fun s : ℝ ↦ h y s) (D1 (y, t)) t :=
      hφ_diff.hasFDerivAt.comp_hasDerivAt t hcurve
    have hlin : HasDerivAt (fun s : ℝ ↦ h0 y + s • h1 y) (h1 y) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (h1 y)).const_add (h0 y)
    exact hh_t.sub hlin
  have hr'_deriv : ∀ t ∈ Metric.closedBall (0 : ℝ) ε₁, HasDerivAt r' (D2 (y, t)) t := by
    intro t ht
    have ht_mem : (y, t) ∈ Vs ×ˢ Metric.ball (0 : ℝ) ε₀ := hK_sub ⟨hy, ht⟩
    have hD1_diff : DifferentiableAt ℝ D1 (y, t) :=
      (hD1_cd.contDiffAt (hΩ.mem_nhds ht_mem)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : Es), (1 : ℝ)) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
    exact (hD1_diff.hasFDerivAt.comp_hasDerivAt t hcurve).sub_const (h1 y)
  have hD1_zero : D1 (y, 0) = h1 y := by
    have hr0 := (hr_deriv 0 (Metric.mem_closedBall_self hε₁_pos.le)).add
      (by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (h1 y)).const_add (h0 y))
    have hh_eq : (r + fun t ↦ h0 y + t • h1 y) = fun t ↦ h y t := by
      ext t; simp [r]
    rw [hh_eq] at hr0
    have hderiv0 := hr0.deriv
    rw [hh1 y (hKs_sub hy)] at hderiv0
    simpa [r'] using hderiv0.symm
  have hr'_zero : r' 0 = 0 := by simp [r', hD1_zero]
  have hr_zero : r 0 = 0 := by simp [r, hh0 y (hKs_sub hy)]
  have hseg_sub : segment ℝ 0 ε ⊆ Metric.closedBall (0 : ℝ) ε₁ :=
    (convex_closedBall (0 : ℝ) ε₁).segment_subset
      (Metric.mem_closedBall_self hε₁_pos.le) (Metric.ball_subset_closedBall hε)
  have hr'_bd : ∀ t ∈ segment ℝ 0 ε, ‖r' t‖ ≤ M * |ε| := by
    intro t ht
    have hseg_t : segment ℝ 0 t ⊆ Metric.closedBall (0 : ℝ) ε₁ :=
      (convex_closedBall (0 : ℝ) ε₁).segment_subset
        (Metric.mem_closedBall_self hε₁_pos.le) (hseg_sub ht)
    have hr'_le : ‖r' t - r' 0‖ ≤ M * ‖t - 0‖ :=
      (convex_segment 0 t).norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ (hr'_deriv s (hseg_t hs)).differentiableAt)
        (fun s hs ↦ by
          have hs_K : (y, s) ∈ Ks ×ˢ Metric.closedBall (0 : ℝ) ε₁ := ⟨hy, hseg_t hs⟩
          rw [(hr'_deriv s (hseg_t hs)).deriv]
          exact (hM₀ (y, s) hs_K).trans (le_max_left M₀ 0))
        (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    rw [hr'_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hr'_le
    have ht_le_ε : |t| ≤ |ε| := by
      have ht_ball : t ∈ Metric.closedBall (0 : ℝ) |ε| :=
        (convex_closedBall (0 : ℝ) |ε|).segment_subset
          (Metric.mem_closedBall_self (abs_nonneg ε))
          (by simp [Metric.mem_closedBall]) ht
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht_ball
    exact hr'_le.trans (mul_le_mul_of_nonneg_left ht_le_ε (le_max_right M₀ 0))
  have hr_le := (convex_segment 0 ε).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hr_deriv t (hseg_sub ht)).differentiableAt)
    (fun t ht ↦ by
      rw [(hr_deriv t (hseg_sub ht)).deriv]
      exact hr'_bd t ht)
    (left_mem_segment ℝ 0 ε) (right_mem_segment ℝ 0 ε)
  rw [hr_zero, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hr_le
  exact hr_le

/-- One-parameter quadratic Taylor bound: if $\varphi \colon \mathbb{R} \to E_f$ is $C^2$ at $0$
with $\varphi(0) = h_0$ and $\varphi'(0) = h_1$, then there exist $\epsilon_1 \in (0, \epsilon_0)$
and $C \ge 0$ such that $\|\varphi(\epsilon) - (h_0 + \epsilon h_1)\| \le C \epsilon^2$ for all
$\epsilon \in B(0, \epsilon_1)$. -/
theorem exists_firstOrder_sq_bound_at {φ : ℝ → Ef} {h0 h1 : Ef} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = h0) (hφ1 : deriv φ 0 = h1) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∃ C ≥ 0, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      ‖φ ε - (h0 + ε • h1)‖ ≤ C * ε ^ 2 := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let ε_loc : ℝ := min δ ε₀
  have hε_loc_pos : 0 < ε_loc := lt_min hδ hε₀
  have h2d_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ φ p.2)
      (Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℝ) ε_loc) :=
    (hu_cd.mono (Subset.trans (Metric.ball_subset_ball (min_le_left δ ε₀)) hδ_sub)).comp
      contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  obtain ⟨ε₁, hε₁, C, hC, hbd⟩ := exists_uniform_firstOrder_sq_bound_of_isCompact
    (Vs := Metric.ball (0 : ℝ) 1) (Ks := {(0 : ℝ)}) (h0 := fun _ ↦ h0) (h1 := fun _ ↦ h1)
    (h := fun _ t ↦ φ t) (ε₀ := ε_loc) Metric.isOpen_ball isCompact_singleton
    (singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one)) hε_loc_pos h2d_cd
    (fun _ _ ↦ hφ0) (fun _ _ ↦ hφ1)
  exact ⟨ε₁, ⟨hε₁.1, hε₁.2.trans_le (min_le_right δ ε₀)⟩, C, hC, fun ε hε ↦ hbd 0 rfl ε hε⟩

/-- Pointwise asymptotic $O(\epsilon^2)$ expansion of $h(y, \epsilon)$ around $h_0(y)$
derived under standard Lean axioms from PDE invariance and normal hyperbolicity. -/
theorem isBigO_sub_firstOrder_sq [FiniteDimensional ℝ Ef] {f : Ef → Es → ℝ → Ef}
    {g : Ef → Es → ℝ → Es} {Vs : Set Es} {h0 h1 : Es → Ef} {h : Es → ℝ → Ef} {ε₀ : ℝ}
    (hVs : IsOpen Vs) (hε₀ : 0 < ε₀)
    (hh : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀))
    (hh0 : ∀ y ∈ Vs, h y 0 = h0 y)
    (hpde : ∀ y ∈ Vs, ∀ ε ∈ Metric.ball 0 ε₀, invarianceResidualPDE f g h y ε = 0)
    {y : Es} (hy : y ∈ Vs)
    (hf : DifferentiableAt ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0))
    (hg : ContinuousAt (fun q : Ef × ℝ ↦ g q.1 y q.2) (h0 y, 0))
    (h0_notMem :
      (0 : ℂ) ∉ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap)
    (hh1 : fderiv ℝ (fun x ↦ f x y 0) (h0 y) (h1 y) + deriv (fun ε ↦ f (h0 y) y ε) 0 =
      fderiv ℝ h0 y (g (h0 y) y 0)) :
    (fun ε : ℝ ↦ h y ε - (h0 y + ε • h1 y)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  have hderiv_eq : deriv (fun ε ↦ h y ε) 0 = h1 y :=
    eq_of_firstOrderInvariance_of_zero_notMem_spectrum hVs hε₀ hh hh0 hpde hy hf hg h0_notMem hh1
  have hΩ : IsOpen (Vs ×ˢ Metric.ball (0 : ℝ) ε₀) := hVs.prod Metric.isOpen_ball
  have hcd_eps : ContDiffAt ℝ 2 (fun ε : ℝ ↦ h y ε) 0 :=
    (hh.contDiffAt (hΩ.mem_nhds ⟨hy, Metric.mem_ball_self hε₀⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨ε₁, hε₁, C, -, hbd⟩ := exists_firstOrder_sq_bound_at hε₀ hcd_eps (hh0 y hy) hderiv_eq
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁.1)] with ε hε
  simpa [Real.norm_of_nonneg (sq_nonneg ε)] using hbd ε hε

/-- **Uniform $O(\epsilon)$ reduced-field approximation on compact base sets**: if $g$ is $C^1$ on
$U_f \times V_s \times I$, $h_0 \colon K_s \to U_f$ is continuous on compact $K_s \subseteq V_s$,
and $\|h(y, \epsilon) - h_0(y)\| \le C_0 |\epsilon|$ on $K_s \times B(0, \epsilon_0)$ ($B(0,
\epsilon_0) \subseteq I$), then there exist $\epsilon_1 \in (0, \epsilon_0)$ and $C_g \ge 0$ such
that $h(y, \epsilon) \in U_f$ and $\|g(h(y, \epsilon), y, \epsilon) - g(h_0(y), y, 0)\| \le C_g
|\epsilon|$ for all $y \in K_s$ and $\epsilon \in B(0, \epsilon_1)$. -/
theorem exists_uniform_reducedField_bound_of_isCompact {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Vs Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {h : Es → ℝ → Ef} {ε₀ C₀ : ℝ}
    (hUf : IsOpen Uf) (hVs : IsOpen Vs) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Vs)
    (hg : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Vs ×ˢ I))
    (hε₀ : 0 < ε₀) (hC₀ : 0 ≤ C₀)
    (hh0_mem : ∀ y ∈ Ks, h0 y ∈ Uf) (hh0_cont : ContinuousOn h0 Ks)
    (hh_bd : ∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ‖h y ε - h0 y‖ ≤ C₀ * |ε|) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∃ Cg ≥ 0, ∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      h y ε ∈ Uf ∧ ‖g (h y ε) y ε - g (h0 y) y 0‖ ≤ Cg * |ε| := by
  rcases Ks.eq_empty_or_nonempty with rfl | hKs_ne
  · exact ⟨ε₀ / 2, ⟨half_pos hε₀, half_lt_self hε₀⟩, 0, le_rfl, fun _ hy ↦ False.elim hy⟩
  let G : Ef × Es × ℝ → Es := fun q ↦ g q.1 q.2.1 q.2.2
  have hP_open : IsOpen (Uf ×ˢ Vs ×ˢ I) := hUf.prod (hVs.prod hI)
  have hG_fd : ContinuousOn (fderiv ℝ G) (Uf ×ˢ Vs ×ˢ I) :=
    (hg.fderiv_of_isOpen (m := 0) hP_open (by norm_num)).continuousOn
  have hloc : ∀ y : Es, y ∈ Ks → ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
      Metric.ball (h0 y, y, (0 : ℝ)) r ⊆ Uf ×ˢ Vs ×ˢ I ∧
      (∀ q ∈ Metric.ball (h0 y, y, (0 : ℝ)) r,
        ‖fderiv ℝ G q‖ ≤ ‖fderiv ℝ G (h0 y, y, (0 : ℝ))‖ + 1) ∧
      ∀ y' ∈ Ks, dist y' y < η → dist (h0 y') (h0 y) < r / 2 ∧ dist y' y < r / 2 := by
    intro y hy
    have hpt : (h0 y, y, (0 : ℝ)) ∈ Uf ×ˢ Vs ×ˢ I := ⟨hh0_mem y hy, hKs_sub hy, h0I⟩
    have hfd_cont : ContinuousAt (fderiv ℝ G) (h0 y, y, (0 : ℝ)) :=
      hG_fd.continuousAt (hP_open.mem_nhds hpt)
    have hnorm_nhds :
        {q : Ef × Es × ℝ | ‖fderiv ℝ G q‖ < ‖fderiv ℝ G (h0 y, y, (0 : ℝ))‖ + 1} ∈
          𝓝 (h0 y, y, (0 : ℝ)) :=
      hfd_cont.norm.eventually (gt_mem_nhds (lt_add_one _))
    have hboth : (Uf ×ˢ Vs ×ˢ I) ∩
        {q : Ef × Es × ℝ | ‖fderiv ℝ G q‖ < ‖fderiv ℝ G (h0 y, y, (0 : ℝ))‖ + 1} ∈
          𝓝 (h0 y, y, (0 : ℝ)) :=
      Filter.inter_mem (hP_open.mem_nhds hpt) hnorm_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hboth
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp
      (hh0_cont.continuousWithinAt hy) (r / 2) (half_pos hr_pos)
    refine ⟨r, min δ (r / 2), hr_pos, lt_min hδ_pos (half_pos hr_pos),
      fun q hq ↦ (hr_sub hq).1, fun q hq ↦ (hr_sub hq).2.le, fun y' hy' hdist ↦ ?_⟩
    exact ⟨hδ_prop hy' (hdist.trans_le (min_le_left _ _)), hdist.trans_le (min_le_right _ _)⟩
  classical
  choose r η hr_pos hη_pos hr_sub hr_bd hη_prop using fun y (hy : y ∈ Ks) ↦ hloc y hy
  let Ucov : (y : Ks) → Set Es := fun y ↦ Metric.ball y.val (η y.val y.property)
  have hcover : Ks ⊆ ⋃ y : Ks, Ucov y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hη_pos y hy)⟩
  obtain ⟨s, hs⟩ := hKs_comp.elim_finite_subcover Ucov (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    rcases hKs_ne with ⟨y, hy⟩
    rcases mem_iUnion₂.mp (hs hy) with ⟨y₀, hy₀, _⟩
    exact ⟨y₀, hy₀⟩
  let r₀ : ℝ := s.inf' hs_ne (fun y ↦ r y.val y.property / 2)
  let Lg : ℝ := s.sup' hs_ne (fun y ↦ ‖fderiv ℝ G (h0 y.val, y.val, (0 : ℝ))‖ + 1)
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact half_pos (hr_pos y.val y.property)
  have hLg_nonneg : 0 ≤ Lg := by
    rcases hs_ne with ⟨y₀, hy₀⟩
    exact le_trans (add_nonneg (norm_nonneg _) zero_le_one)
      (Finset.le_sup' (fun z : Ks ↦ ‖fderiv ℝ G (h0 z.val, z.val, (0 : ℝ))‖ + 1) hy₀)
  let ε₁ : ℝ := min (ε₀ / 2) (min (r₀ / (2 * (C₀ + 1))) (r₀ / 2))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (half_pos hε₀) (lt_min (div_pos hr₀_pos (by linarith)) (half_pos hr₀_pos))
  have hε₁_lt : ε₁ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, Lg * max C₀ 1,
    mul_nonneg hLg_nonneg (le_trans zero_le_one (le_max_right _ _)), fun y hy ε hε ↦ ?_⟩
  rcases mem_iUnion₂.mp (hs hy) with ⟨y₀, hy₀, hy_ball⟩
  have hy₀_prop := hη_prop y₀.val y₀.property y hy hy_ball
  have hr₀_le : r₀ ≤ r y₀.val y₀.property / 2 :=
      Finset.inf'_le (fun z : Ks ↦ r z.val z.property / 2) hy₀
  have hε_abs : |ε| < ε₁ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hε
  have hε_lt_ε₀ : ε ∈ Metric.ball (0 : ℝ) ε₀ := Metric.ball_subset_ball hε₁_lt.le hε
  have hε_lt_half : |ε| < r₀ / 2 :=
    hε_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh_diff : dist (h y ε) (h0 y) < r₀ / 2 := by
    rw [dist_eq_norm]
    calc ‖h y ε - h0 y‖ ≤ C₀ * |ε| := hh_bd y hy ε hε_lt_ε₀
      _ ≤ (C₀ + 1) * |ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ε)
      _ < (C₀ + 1) * (r₀ / (2 * (C₀ + 1))) := by
        refine mul_lt_mul_of_pos_left ?_ (by linarith)
        exact hε_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      _ = r₀ / 2 := by field_simp
  have hpt0_ball : (h0 y, y, (0 : ℝ)) ∈ Metric.ball (h0 y₀.val, y₀.val, (0 : ℝ))
      (r y₀.val y₀.property) := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    refine ⟨hy₀_prop.1.trans_le (half_le_self (hr_pos y₀.val y₀.property).le),
      hy₀_prop.2.trans_le (half_le_self (hr_pos y₀.val y₀.property).le), ?_⟩
    simpa only [dist_self] using hr_pos y₀.val y₀.property
  have hptε_ball : (h y ε, y, ε) ∈ Metric.ball (h0 y₀.val, y₀.val, (0 : ℝ))
      (r y₀.val y₀.property) := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    refine ⟨?_, hy₀_prop.2.trans_le (half_le_self (hr_pos y₀.val y₀.property).le), ?_⟩
    · calc dist (h y ε) (h0 y₀.val)
        _ ≤ dist (h y ε) (h0 y) + dist (h0 y) (h0 y₀.val) := dist_triangle _ _ _
        _ < r₀ / 2 + r y₀.val y₀.property / 2 := add_lt_add hh_diff hy₀_prop.1
        _ ≤ r y₀.val y₀.property / 2 + r y₀.val y₀.property / 2 := by linarith
        _ = r y₀.val y₀.property := add_halves _
    · calc dist ε (0 : ℝ) = |ε| := by simp
        _ < r₀ / 2 := hε_lt_half
        _ < r y₀.val y₀.property :=
          (half_lt_self hr₀_pos).trans_le (hr₀_le.trans (half_le_self
              (hr_pos y₀.val y₀.property).le))
  refine ⟨(hr_sub y₀.val y₀.property hptε_ball).1, ?_⟩
  have hdiff_on : ∀ q ∈ Metric.ball (h0 y₀.val, y₀.val, (0 : ℝ)) (r y₀.val y₀.property),
      HasFDerivWithinAt G (fderiv ℝ G q)
        (Metric.ball (h0 y₀.val, y₀.val, (0 : ℝ)) (r y₀.val y₀.property)) q :=
    fun q hq ↦ ((hg.contDiffAt (hP_open.mem_nhds (hr_sub y₀.val y₀.property hq))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hmvt := (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff_on
    (fun q hq ↦ (hr_bd y₀.val y₀.property q hq).trans (Finset.le_sup'
      (fun z : Ks ↦ ‖fderiv ℝ G (h0 z.val, z.val, (0 : ℝ))‖ + 1) hy₀))
    hpt0_ball hptε_ball
  have hnorm_arg : ‖(h y ε, y, ε) - (h0 y, y, (0 : ℝ))‖ ≤ max C₀ 1 * |ε| := by
    have hsub_eq : (h y ε, y, ε) - (h0 y, y, (0 : ℝ)) = (h y ε - h0 y, (0 : Es), ε) := by
      ext <;> simp
    rw [hsub_eq]
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg ε)]
    calc max ‖h y ε - h0 y‖ |ε|
      _ ≤ max (C₀ * |ε|) (1 * |ε|) := max_le_max (hh_bd y hy ε hε_lt_ε₀) (by simp)
      _ = max C₀ 1 * |ε| := (max_mul_of_nonneg C₀ 1 (abs_nonneg ε)).symm
  calc ‖g (h y ε) y ε - g (h0 y) y 0‖
    _ = ‖G (h y ε, y, ε) - G (h0 y, y, 0)‖ := rfl
    _ ≤ Lg * ‖(h y ε, y, ε) - (h0 y, y, (0 : ℝ))‖ := hmvt
    _ ≤ Lg * (max C₀ 1 * |ε|) := mul_le_mul_of_nonneg_left hnorm_arg hLg_nonneg
    _ = (Lg * max C₀ 1) * |ε| := (mul_assoc _ _ _).symm

/-- **Uniform-in-time $O(\epsilon)$ tracking under linear contraction**: if $\lambda > 0$,
$M \ge 0$, $z \colon \mathbb{R} \to E$ is continuous on $[0, T]$ with right derivative
$\dot z(t) = -\lambda (z(t) - z^*) + r(t)$ and $\|r(t)\| \le M$ on $[0, T)$, then for all
$t \in [0, T]$,
$\|z(t) - (z^* + e^{-\lambda t}(z(0) - z^*))\| \le \frac{M}{\lambda}(1 - e^{-\lambda t}) \le
\frac{M}{\lambda}$. -/
theorem norm_sub_linearDecay_le_of_perturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {lam T M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {zStar : E} {z r : ℝ → E}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (-lam • (z t - zStar) + r t) (Ici t) t)
    (hr_bd : ∀ t ∈ Ico 0 T, ‖r t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z t - (zStar + Real.exp (-lam * t) • (z 0 - zStar))‖ ≤
        (M / lam) * (1 - Real.exp (-lam * t)) ∧
      ‖z t - (zStar + Real.exp (-lam * t) • (z 0 - zStar))‖ ≤ M / lam := by
  let e : ℝ → E := fun s ↦ z s - (zStar + Real.exp (-lam * s) • (z 0 - zStar))
  let e' : ℝ → E := fun s ↦ (-lam • (z s - zStar) + r s) -
    ((-lam * Real.exp (-lam * s)) • (z 0 - zStar))
  have he_cont : ContinuousOn e (Icc 0 T) := by
    have hcurve : Continuous fun s : ℝ ↦ zStar + Real.exp (-lam * s) • (z 0 - zStar) :=
      continuous_const.add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const)
    exact hz_cont.sub hcurve.continuousOn
  have he_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt e (e' s) (Ici s) s := by
    intro s hs
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * τ)) (-lam * Real.exp (-lam * s)) s := by
      simpa only [mul_one, mul_comm] using ((hasDerivAt_id' s).const_mul (-lam)).exp
    have hcurve : HasDerivAt (fun τ : ℝ ↦ zStar + Real.exp (-lam * τ) • (z 0 - zStar))
        ((-lam * Real.exp (-lam * s)) • (z 0 - zStar)) s :=
      (hexp.smul_const (z 0 - zStar)).const_add zStar
    exact (hz_deriv s hs).sub hcurve.hasDerivWithinAt
  have he'_eq : ∀ s : ℝ, e' s + lam • e s = r s := by
    intro s
    simp only [e', e, neg_smul, smul_add, smul_sub, mul_smul]
    abel
  have hlim : ∀ s ∈ Ico 0 T, ∀ ρ : ℝ, (-lam * ‖e s‖ + ‖r s‖) < ρ →
      ∃ᶠ u in 𝓝[>] s, (u - s)⁻¹ * (‖e u‖ - ‖e s‖) < ρ := by
    intro s hs ρ hρ
    have h_slope : Tendsto (slope e s) (𝓝[>] s) (𝓝 (e' s)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).1 (he_deriv s hs).Ioi_of_Ici
    have h_rhs : Tendsto (fun u ↦ -lam * ‖e s‖ + ‖slope e s u + lam • e s‖) (𝓝[>] s)
        (𝓝 (-lam * ‖e s‖ + ‖r s‖)) := by
      rw [← he'_eq s]
      exact tendsto_const_nhds.add (h_slope.add tendsto_const_nhds).norm
    have h_ev : ∀ᶠ u in 𝓝[>] s, (u - s)⁻¹ * (‖e u‖ - ‖e s‖) < ρ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s (inv_pos.mpr hlam)),
        h_rhs (isOpen_Iio.mem_nhds hρ)] with u hu hu_lt
      have hpos : 0 < u - s := sub_pos.mpr hu.1
      have hlt_one : (u - s) * lam < 1 := by
        calc (u - s) * lam < lam⁻¹ * lam := mul_lt_mul_of_pos_right (by linarith [hu.2]) hlam
          _ = 1 := inv_mul_cancel₀ hlam.ne'
      have heq : (1 - (u - s) * lam) • e s + (u - s) • (slope e s u + lam • e s) = e u := by
        calc (1 - (u - s) * lam) • e s + (u - s) • (slope e s u + lam • e s)
          _ = e s - ((u - s) * lam) • e s +
              ((u - s) • slope e s u + (u - s) • (lam • e s)) := by
            rw [sub_smul, one_smul, smul_add]
          _ = e s - ((u - s) * lam) • e s + ((e u - e s) + ((u - s) * lam) • e s) := by
            rw [slope_def_module, smul_inv_smul₀ hpos.ne', smul_smul]
          _ = e u := by abel
      have hnorm_u : ‖e u‖ ≤ (1 - (u - s) * lam) * ‖e s‖ +
          (u - s) * ‖slope e s u + lam • e s‖ := by
        have htri := (congrArg norm heq.symm).le.trans (norm_add_le _ _)
        rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hpos.le] at htri
      have hdiff_le : (u - s)⁻¹ * (‖e u‖ - ‖e s‖) ≤ -lam * ‖e s‖ + ‖slope e s u + lam • e s‖ := by
        have hstep : ‖e u‖ - ‖e s‖ ≤ (u - s) * (-lam * ‖e s‖ + ‖slope e s u + lam • e s‖) := by
          linarith
        calc (u - s)⁻¹ * (‖e u‖ - ‖e s‖)
          _ ≤ (u - s)⁻¹ * ((u - s) * (-lam * ‖e s‖ + ‖slope e s u + lam • e s‖)) :=
            mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
          _ = -lam * ‖e s‖ + ‖slope e s u + lam • e s‖ :=
            inv_mul_cancel_left₀ hpos.ne' _
      exact hdiff_le.trans_lt hu_lt
    exact h_ev.frequently
  have he0 : ‖e 0‖ = 0 := by simp [e]
  have hgr := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s ↦ ‖e s‖) (f' := fun s ↦ -lam * ‖e s‖ + ‖r s‖)
    (δ := 0) (K := -lam) (ε := M) he_cont.norm hlim he0.le
    (fun s hs ↦ by linarith [hr_bd s hs]) t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hlam.ne'), sub_zero] at hgr
  dsimp only at hgr
  have h1 : ‖e t‖ ≤ (M / lam) * (1 - Real.exp (-lam * t)) := by
    have hdiv : M / (-lam) * (Real.exp (-lam * t) - 1) = (M / lam) * (1 - Real.exp (-lam * t)) := by
      rw [div_neg]; ring
    linarith
  have h_le_one : 1 - Real.exp (-lam * t) ≤ 1 := by linarith [Real.exp_pos (-lam * t)]
  have hMdiv : 0 ≤ M / lam := div_nonneg hM hlam.le
  exact ⟨h1, h1.trans (mul_le_of_le_one_right hMdiv h_le_one)⟩

end AsymptoticsAndTracking

end Dynamics
