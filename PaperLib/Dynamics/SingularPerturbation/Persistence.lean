module

public import PaperLib.Dynamics.SingularPerturbation.Asymptotics
public import PaperLib.Dynamics.SingularPerturbation.Basic
public import PaperLib.Dynamics.SingularPerturbation.Charts

import PaperLib.Dynamics.SingularPerturbation.FastBranchDecay
import PaperLib.Dynamics.SingularPerturbation.LocalInvariantFoliations
import PaperLib.Dynamics.SingularPerturbation.SlowManifoldPersistence
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Fenichel Geometric Singular Perturbation Persistence and Invariant Foliations

Canonical finite-dimensional Fenichel Geometric Singular Perturbation Theory persistence theorem for
$\epsilon \dot x = f(x, y, \epsilon)$, $\dot y = g(x, y, \epsilon)$ on $(U_f \times U_s) \times I$
together with its five standard consequences:

1. **Canonical persistence pillar (`Dynamics.fenichel_slowManifold_persistence`)**: given $r \ge 1$,
   $C^{r+2}$ maps $(f, g, h_0)$, a compact subset $K_s \subseteq U_s$, and fast normal
   hyperbolicity along $x = h_0(y)$ over $U_s$, yields a $C^{r+1}$ persisting slow manifold
   `Dynamics.IsPersistingSlowManifold`, uniform fast-time exponential contraction/expansion
   (`Dynamics.HasFastAttractingDecay`, `Dynamics.HasFastRepellingDecay`), and local $C^{r+1}$
   center-stable and center-unstable invariant foliations (`Dynamics.HasLocalInvariantFoliations`).
2. **Standard specializations**:
   - `Dynamics.fenichel_slowManifold_taylor`: combines Fenichel persistence with first-order PDE
     uniqueness and compact Taylor/reduced-field bounds from
     `PaperLib.Dynamics.SingularPerturbation.Asymptotics`.
   - `Dynamics.fenichel_slowManifold_attracting`: attracting critical manifold specialization.
   - `Dynamics.fenichel_slowManifold_repelling`: repelling critical manifold specialization.
   - `Dynamics.fenichel_slowManifold_saddle`: local stable and unstable invariant manifold graphs
     $\sigma_s, \sigma_u$ for saddle and general normally hyperbolic critical manifolds.
   - `Dynamics.fenichel_isCkInvariantSubmanifold_partialGraphSet`: bridges $h(\cdot, \epsilon)$ to
     `Dynamics.IsCkSubmanifold` and `Dynamics.IsCkInvariantSubmanifold` for both
     `Dynamics.slowFastRescale` and `Dynamics.slowFastField` ($\epsilon \ne 0$).

## Main declarations

* `Dynamics.fenichel_slowManifold_persistence`: canonical Fenichel GSPT persistence theorem.
* `Dynamics.fenichel_slowManifold_taylor`: uniform $O(\epsilon^2)$ graph expansion and
  $O(|\epsilon|)$ reduced-field approximation corollary.
* `Dynamics.fenichel_slowManifold_attracting`: fast-attracting persistence and exponential decay
  corollary.
* `Dynamics.fenichel_slowManifold_repelling`: fast-repelling persistence and backward-decay
  corollary.
* `Dynamics.fenichel_slowManifold_saddle`: local $C^{r+1}$ stable/unstable manifold graph and
  $O(|\epsilon|)$ tangent-alignment corollary.
* `Dynamics.fenichel_isCkInvariantSubmanifold_partialGraphSet`: $C^{r+1}$-submanifold and
  invariance bridge for `Dynamics.partialGraphSet`.

## References

* Ludovic Righetti, Jonas Buchli, Auke J. Ijspeert, *Slow-fast dynamics of strongly coupled
  adaptive frequency oscillators*, arXiv:2108.07423 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric Asymptotics

/-! ### Canonical Fenichel GSPT persistence theorem -/

section FenichelPersistence

/-- **Fenichel Geometric Singular Perturbation Persistence** (Fenichel 1979, *J. Differential
Equations* 31, 53–98, Theorem 9.1; Jones 1995, *Geometric Singular Perturbation Theory*, Lecture
Notes in Math. 1609, Theorems 1 & 2; Wiggins 1994, *Normally Hyperbolic Invariant Manifolds in
Dynamical Systems*): for a $C^{r+2}$ ($r \ge 1$) finite-dimensional slow-fast system
$\epsilon \dot x = f(x, y, \epsilon)$, $\dot y = g(x, y, \epsilon)$ on open
$U_f \times U_s \times I$ ($0 \in I$) possessing a $C^{r+2}$ fast-normally-hyperbolic critical
manifold $x = h_0(y)$ over $U_s$ and a compact base set $K_s \subseteq U_s$, there exist an open
$K_s \subseteq V_s \subseteq U_s$, $\epsilon_0 > 0$, constants $C_0, \mu, C_{\mathrm{attr}},
\delta$, and a $C^{r+1}$ persisting slow manifold $h \colon V_s \times B(0, \epsilon_0) \to U_f$
with uniform fast-time contraction/expansion on the attracting/repelling branches and local
$C^{r+1}$ center-stable/unstable invariant foliations around every $y_0 \in K_s$. -/
theorem fenichel_slowManifold_persistence
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ (Vs : Set Es) (ε₀ C₀ μ Cattr δ : ℝ) (h : Es → ℝ → Ef),
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ∧
      (IsAttractingSlowFastCritical f Uf Us h0 →
        HasFastAttractingDecay f g Uf Vs h ε₀ μ Cattr δ) ∧
      (IsRepellingSlowFastCritical f Uf Us h0 →
        HasFastRepellingDecay f g Uf Vs h ε₀ μ Cattr δ) ∧
      HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr := by
  obtain ⟨Vs, Ws, ε₀, C₀, h, hVs_cpt, hVs_Ws, hWs_open, hWs_Us, hpers₀, hh_Ws⟩ :=
    exists_isPersistingSlowManifold_and_contDiff_succ
      hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0 hnh
  have hVs_cl_sub : closure Vs ⊆ Us := hVs_Ws.trans hWs_Us
  have hr1 : (1 : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ r + 2)
  obtain ⟨ε₁, μ₁, Cattr₁, δ, hε₁, hμ₁, hC₁, hδ, hattr₁, hrep₁⟩ :=
    exists_hasFastAttractingAndRepellingDecay_of_contDiffOn_superset
      hUf hUs hI h0I hf hg hh0 hVs_cpt hVs_cl_sub hWs_open hVs_Ws (hh_Ws.of_le hr1) hpers₀
  have hball_sub : Metric.ball (0 : ℝ) ε₁ ⊆ Metric.ball (0 : ℝ) ε₀ :=
    Metric.ball_subset_ball hε₁.2
  have hpers₁ : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₁ C₀ h := by
    rcases hpers₀ with ⟨hVs_open, hKs_V, hV_U, _, hε₀_I, hC₀_nn,
      hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
    exact ⟨hVs_open, hKs_V, hV_U, hε₁.1, hball_sub.trans hε₀_I, hC₀_nn,
      hh_cd.mono (Set.prod_mono Subset.rfl hball_sub), hh_zero,
      fun y hy ε hε ↦ hh_mem y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_pde y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_dist y hy ε (hball_sub hε)⟩
  have hh_Vs₁ : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₁) :=
    hh_Ws.mono (Set.prod_mono (subset_closure.trans hVs_Ws) hball_sub)
  obtain ⟨μ₂, Cattr₂, hfol₂⟩ :=
    exists_hasLocalInvariantFoliations_of_contDiff_succ
      hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0 hnh hpers₁ hh_Vs₁
  let μ : ℝ := min μ₁ μ₂
  let Cattr : ℝ := max Cattr₁ Cattr₂
  have hμ_pos : 0 < μ := lt_min hμ₁ hfol₂.1
  have hCattr_ge : 1 ≤ Cattr := le_max_of_le_left hC₁
  have hexp_mono : ∀ {C ν s N : ℝ}, 0 ≤ C → C ≤ Cattr → μ ≤ ν → 0 ≤ s → 0 ≤ N →
      C * Real.exp (-ν * s) * N ≤ Cattr * Real.exp (-μ * s) * N := by
    intro C ν s N hC0 hCC hμν hs0 hN0
    have hexp : Real.exp (-ν * s) ≤ Real.exp (-μ * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul1 : C * Real.exp (-ν * s) ≤ Cattr * Real.exp (-μ * s) :=
      mul_le_mul hCC hexp (Real.exp_nonneg _) (hC0.trans hCC)
    exact mul_le_mul_of_nonneg_right hmul1 hN0
  refine ⟨Vs, ε₁, C₀, μ, Cattr, δ, h, hpers₁, ?_, ?_, ?_⟩
  · intro hattr
    have hd := hattr₁ hattr
    refine ⟨hμ_pos, hCattr_ge, hδ, ?_⟩
    intro ε hε _ _ _ hsol τ hτ
    exact (hd.2.2.2 ε hε hsol τ hτ).trans
      (hexp_mono (zero_le_one.trans hC₁) (le_max_left _ _) (min_le_left _ _)
        hτ.1 (norm_nonneg _))
  · intro hrep
    have hd := hrep₁ hrep
    refine ⟨hμ_pos, hCattr_ge, hδ, ?_⟩
    intro ε hε _ _ _ hsol τ hτ
    exact (hd.2.2.2 ε hε hsol τ hτ).trans
      (hexp_mono (zero_le_one.trans hC₁) (le_max_left _ _) (min_le_left _ _)
        (sub_nonneg.mpr hτ.2) (norm_nonneg _))
  · refine ⟨hμ_pos, hCattr_ge, ?_⟩
    intro y₀ hy₀ _ _ hc hs_inv hu_inv
    obtain ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hball_V, hσs_cd, hσu_cd, hσs_mem, hσu_mem,
      hσ_zero, hσs_Uf, hσu_Uf, hσs_pde, hσu_pde, htan, hdec_s, hdec_u⟩ :=
      hfol₂.2.2 y₀ hy₀ hc hs_inv hu_inv
    refine ⟨ρ, hρ, ε₂, hε₂, Ctan, hCtan, σs, σu, hball_V, hσs_cd, hσu_cd, hσs_mem, hσu_mem,
      hσ_zero, hσs_Uf, hσu_Uf, hσs_pde, hσu_pde, htan, ?_, ?_⟩
    · intro ε hε _ _ _ hsol τ hτ
      exact (hdec_s ε hε hsol τ hτ).trans
        (hexp_mono (zero_le_one.trans hfol₂.2.1) (le_max_right _ _) (min_le_right _ _)
          hτ.1 (norm_nonneg _))
    · intro ε hε _ _ _ hsol τ hτ
      exact (hdec_u ε hε hsol τ hτ).trans
        (hexp_mono (zero_le_one.trans hfol₂.2.1) (le_max_right _ _) (min_le_right _ _)
          (sub_nonneg.mpr hτ.2) (norm_nonneg _))

end FenichelPersistence

/-! ### Standard consequences -/

section FenichelCorollaries

variable {Ef Es : Type*}
  [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]

/-- **Taylor & reduced-field approximation corollary**: given the unique solution $h_1(y)$ to
the linearized invariance equation over $U_s$, Fenichel's persisting slow manifold $h(y, \epsilon)$
satisfies uniform $O(\epsilon^2)$ Taylor approximation and uniform $O(|\epsilon|)$ reduced-field
approximation on compact $K_s \subseteq V_s \subseteq U_s$, as well as pointwise
$h(y, \epsilon) - (h_0(y) + \epsilon h_1(y)) = O(\epsilon^2)$ as $\epsilon \to 0$ on $V_s$. -/
theorem fenichel_slowManifold_taylor
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 h1 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0)
    (hh1 : ∀ y ∈ Us,
      fderiv ℝ (fun x ↦ f x y 0) (h0 y) (h1 y) + deriv (fun ε ↦ f (h0 y) y ε) 0 =
        fderiv ℝ h0 y (g (h0 y) y 0)) :
    ∃ (Vs : Set Es) (ε₁ C₀ C₁ Cg : ℝ) (h : Es → ℝ → Ef),
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₁ C₀ h ∧
      0 ≤ C₁ ∧ 0 ≤ Cg ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ‖h y ε - (h0 y + ε • h1 y)‖ ≤ C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs, (fun ε : ℝ ↦ h y ε - (h0 y + ε • h1 y)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        ‖g (h y ε) y ε - g (h0 y) y 0‖ ≤ Cg * |ε|) := by
  obtain ⟨Vs, ε₀, C₀, _, _, _, h, hpers, _⟩ :=
    fenichel_slowManifold_persistence hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0 hnh
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  have hr2 : (2 : WithTop ℕ∞) ≤ ((r + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ hr
  have hh_cd2 : ContDiffOn ℝ 2 (fun p : Es × ℝ ↦ h p.1 p.2) (Vs ×ˢ Metric.ball 0 ε₀) :=
    hh_cd.of_le hr2
  have hP_open : IsOpen (Uf ×ˢ Us ×ˢ I) := hUf.prod (hUs.prod hI)
  have hf_diff : ∀ y ∈ Vs, DifferentiableAt ℝ (fun q : Ef × ℝ ↦ f q.1 y q.2) (h0 y, 0) := by
    intro y hy
    have hpt : (h0 y, y, (0 : ℝ)) ∈ Uf ×ˢ Us ×ˢ I := ⟨hnh.1.2.2.1 y (hVs_subU hy), hVs_subU hy, h0I⟩
    have hf_diff3 : DifferentiableAt ℝ (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2)
        (h0 y, y, (0 : ℝ)) :=
      (hf.contDiffAt (hP_open.mem_nhds hpt)).differentiableAt (by positivity)
    have hmap : ContDiff ℝ ⊤ (fun q : Ef × ℝ ↦ (q.1, y, q.2)) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    exact hf_diff3.comp (h0 y, (0 : ℝ)) ((hmap.differentiable (by simp)) (h0 y, (0 : ℝ)))
  have hg_cont : ∀ y ∈ Vs, ContinuousAt (fun q : Ef × ℝ ↦ g q.1 y q.2) (h0 y, 0) := by
    intro y hy
    have hpt : (h0 y, y, (0 : ℝ)) ∈ Uf ×ˢ Us ×ˢ I := ⟨hnh.1.2.2.1 y (hVs_subU hy), hVs_subU hy, h0I⟩
    have hg_at3 : ContinuousAt (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (h0 y, y, (0 : ℝ)) :=
      hg.continuousOn.continuousAt (hP_open.mem_nhds hpt)
    have hg_pair : ContinuousAt (fun q : Ef × ℝ ↦ (q.1, y, q.2)) (h0 y, (0 : ℝ)) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    exact hg_at3.comp_of_eq (f := fun q : Ef × ℝ ↦ (q.1, y, q.2)) hg_pair rfl
  have h0_notMem : ∀ y ∈ Vs,
      (0 : ℂ) ∉ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap := by
    intro y hy h0_mem
    exact (hnh.2 y (hVs_subU hy)).2 0 h0_mem Complex.zero_re
  have hh_deriv1 : ∀ y ∈ Vs, deriv (fun ε ↦ h y ε) 0 = h1 y := by
    intro y hy
    exact eq_of_firstOrderInvariance_of_zero_notMem_spectrum hVs_open hε₀_pos hh_cd2 hh_zero
      hh_pde hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1 y (hVs_subU hy))
  obtain ⟨εa, hεa, C₁, hC₁, hbd_sq⟩ := exists_uniform_firstOrder_sq_bound_of_isCompact
    hVs_open hKs_comp hKs_subV hε₀_pos hh_cd2 hh_zero hh_deriv1
  have hr_ge1 : (1 : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ r + 2)
  have hg1 : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Vs ×ˢ I) :=
    (hg.of_le hr_ge1).mono (Set.prod_mono Subset.rfl (Set.prod_mono hVs_subU Subset.rfl))
  obtain ⟨εb, hεb, Cg, hCg, hbd_g⟩ := exists_uniform_reducedField_bound_of_isCompact
    hUf hVs_open hI h0I hKs_comp hKs_subV hg1 hε₀_pos hC₀_nn
    (fun y hy ↦ hnh.1.2.2.1 y (hKs_sub hy)) (hh0.mono hKs_sub).continuousOn
    (fun y hy ε hε ↦ hh_dist y (hKs_subV hy) ε hε)
  let ε₁ : ℝ := min εa εb
  have hε₁_pos : 0 < ε₁ := lt_min hεa.1 hεb.1
  have hε₁_le0 : ε₁ ≤ ε₀ := (min_le_left _ _).trans hεa.2.le
  have hball_sub0 : Metric.ball (0 : ℝ) ε₁ ⊆ Metric.ball (0 : ℝ) ε₀ :=
    Metric.ball_subset_ball hε₁_le0
  refine ⟨Vs, ε₁, C₀, C₁, Cg, h,
    ⟨hVs_open, hKs_subV, hVs_subU, hε₁_pos, hball_sub0.trans hε₀_subI, hC₀_nn,
      hh_cd.mono (Set.prod_mono Subset.rfl hball_sub0), hh_zero,
      fun y hy ε hε ↦ hh_mem y hy ε (hball_sub0 hε),
      fun y hy ε hε ↦ hh_pde y hy ε (hball_sub0 hε),
      fun y hy ε hε ↦ hh_dist y hy ε (hball_sub0 hε)⟩,
    hC₁, hCg,
    fun y hy ε hε ↦ hbd_sq y hy ε (Metric.ball_subset_ball (min_le_left _ _) hε),
    fun y hy ↦ isBigO_sub_firstOrder_sq hVs_open hε₀_pos hh_cd2 hh_zero hh_pde hy
      (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1 y (hVs_subU hy)),
    fun y hy ε hε ↦ (hbd_g y hy ε (Metric.ball_subset_ball (min_le_right _ _) hε)).2⟩

/-- **Attracting slow-manifold persistence corollary**: specialization of
`Dynamics.fenichel_slowManifold_persistence` to fast-attracting critical manifolds, giving
uniform exponential convergence toward $M_\epsilon = \Gamma_{V_s}(h(\cdot, \epsilon))$ along
fast-time solutions remaining inside $(U_f \times V_s) \cap \{\|x - h(y, \epsilon)\| \le \delta\}$.
-/
theorem fenichel_slowManifold_attracting
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hattr : IsAttractingSlowFastCritical f Uf Us h0) :
    ∃ (Vs : Set Es) (ε₀ C₀ μ Cattr δ : ℝ) (h : Es → ℝ → Ef),
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ∧
      HasFastAttractingDecay f g Uf Vs h ε₀ μ Cattr δ := by
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp, _⟩ :=
    fenichel_slowManifold_persistence hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0
      hattr.isNormallyHyperbolicFast
  exact ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp hattr⟩

/-- **Repelling slow-manifold persistence corollary**: specialization of
`Dynamics.fenichel_slowManifold_persistence` to fast-repelling critical manifolds, giving
backward-time exponential contraction toward $M_\epsilon$ along fast-time solutions remaining inside
$(U_f \times V_s) \cap \{\|x - h(y, \epsilon)\| \le \delta\}$. -/
theorem fenichel_slowManifold_repelling
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hrep : IsRepellingSlowFastCritical f Uf Us h0) :
    ∃ (Vs : Set Es) (ε₀ C₀ μ Cattr δ : ℝ) (h : Es → ℝ → Ef),
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ∧
      HasFastRepellingDecay f g Uf Vs h ε₀ μ Cattr δ := by
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, _, hrep_imp, _⟩ :=
    fenichel_slowManifold_persistence hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0
      hrep.isNormallyHyperbolicFast
  exact ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hrep_imp hrep⟩

/-- **Saddle / local stable-unstable manifold persistence corollary**: for any normally hyperbolic
(in particular, saddle-type) critical manifold, every basepoint $y_0 \in K_s$ with an
$L_{y_0}$-invariant stable/unstable spectral splitting $E_f = E_s^s \oplus E_s^u$ admits local
$C^{r+1}$ invariant manifold graphs $\sigma_s, \sigma_u$ around $(h(y_0, \epsilon), y_0)$ tangent
at $O(|\epsilon|)$ to $E_s^s$ and $E_s^u$. -/
theorem fenichel_slowManifold_saddle
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ (Vs : Set Es) (ε₀ C₀ μ Cattr : ℝ) (h : Es → ℝ → Ef),
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ∧
      HasLocalInvariantFoliations f g Uf Vs Ks h0 h r ε₀ μ Cattr := by
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, _, h, hpers, _, _, hfol⟩ :=
    fenichel_slowManifold_persistence hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0 hnh
  exact ⟨Vs, ε₀, C₀, μ, Cattr, h, hpers, hfol⟩

/-- **$C^{r+1}$ submanifold and invariance bridge**: the persisting slow manifold graph
$\Gamma_{V_s}(h(\cdot, \epsilon))$ is a $C^{r+1}$ submanifold of $U_f \times V_s$ of dimension
$\dim_{\mathbb{R}} E_s$ that is $C^{r+1}$-invariant under `Dynamics.slowFastRescale f g ε` for all
$\epsilon \in B(0, \epsilon_0)$ and under `Dynamics.slowFastField f g ε` for all
$\epsilon \in B(0, \epsilon_0) \setminus \{0\}$. -/
theorem fenichel_isCkInvariantSubmanifold_partialGraphSet
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ (Vs : Set Es) (ε₀ : ℝ) (h : Es → ℝ → Ef),
      IsOpen Vs ∧ Ks ⊆ Vs ∧ Vs ⊆ Us ∧ 0 < ε₀ ∧ Metric.ball (0 : ℝ) ε₀ ⊆ I ∧
      (∀ y ∈ Vs, h y 0 = h0 y) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Uf ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (Module.finrank ℝ Es)
          (slowFastRescale f g ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ε ≠ 0 →
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Uf ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (Module.finrank ℝ Es)
          (slowFastField f g ε)) := by
  obtain ⟨Vs, ε₀, _, _, _, _, h, hpers, _⟩ :=
    fenichel_slowManifold_persistence hr hUf hUs hI h0I hKs_comp hKs_sub hf hg hh0 hnh
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, _,
    hh_cd, hh_zero, hh_mem, hh_pde, _⟩
  have hk : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hslice_cd : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h y ε) Vs := by
    intro ε hε
    have hpair : ContDiff ℝ ⊤ (fun y : Es ↦ (y, ε)) := contDiff_id.prodMk contDiff_const
    have hcomp : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ h y ε) Vs :=
      hh_cd.comp (hpair.of_le le_top).contDiffOn (fun y hy ↦ ⟨hy, hε⟩)
    exact hcomp.of_le (le_of_eq (by push_cast; rfl))
  refine ⟨Vs, ε₀, h, hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hh_zero, ?_, ?_⟩
  · intro ε hε
    exact (isCkInvariantSubmanifold_slowFastRescale_iff hk hUf hVs_open ε
      (hslice_cd ε hε) (fun y hy ↦ hh_mem y hy ε hε)).mpr (fun y hy ↦ hh_pde y hy ε hε)
  · intro ε hε hε_ne
    exact (isCkInvariantSubmanifold_slowFastField_iff hk hUf hVs_open hε_ne
      (hslice_cd ε hε) (fun y hy ↦ hh_mem y hy ε hε)).mpr (fun y hy ↦ hh_pde y hy ε hε)

end FenichelCorollaries

end Dynamics
