module

public import PaperLib.Dynamics.SingularPerturbation.Basic

import PaperLib.Dynamics.CenterManifoldReduction.Attraction
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Fast-Attracting and Fast-Repelling Exponential Decay Along Persisting Slow Manifolds

Exponential transverse contraction and backward-time expansion along persisting Fenichel slow
manifolds on finite-dimensional slow-fast phase spaces $E_f \times E_s$:

1. **Uniform boundary-regular spatial derivative bounds
   (`Dynamics.exists_fderiv_bound_of_contDiffOn_open_superset`)**: uniform $C^1$ bounds
   $\|\mathrm{d}_y h(y, \epsilon)\| \le C_1$ on $V_s \times B(0, \epsilon')$ whenever $h$ is $C^1$
   on an open superset $W_s \times B(0, \epsilon_0)$ of $\overline{V_s} \times \{0\}$.
2. **Fast-attracting and fast-repelling exponential decay
   (`Dynamics.exists_hasFastAttractingAndRepellingDecay_of_isPersistingSlowManifold`,
   `Dynamics.exists_hasFastAttractingAndRepellingDecay_of_contDiffOn_superset`)**: finite-step
   frozen-base Duhamel--Gr\"onwall contraction and time-reversal duality $(-f, -g)$ on
   $s \mapsto T - s$ establishing `Dynamics.HasFastAttractingDecay` on fast-attracting critical
   manifolds and `Dynamics.HasFastRepellingDecay` on fast-repelling critical manifolds.
3. **Domain-authentic `[Nontrivial]` separation witness
   (`Dynamics.exists_nontrivial_fastAttractingDecay_and_not_repelling`)**: concrete slow-fast
   system on any nontrivial finite-dimensional fiber $E_f$ satisfying
   `Dynamics.HasFastAttractingDecay` while refuting `Dynamics.HasFastRepellingDecay`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Dynamics.exists_fderiv_bound_of_contDiffOn_open_superset`.
* `Dynamics.exists_hasFastAttractingAndRepellingDecay_of_isPersistingSlowManifold`.
* `Dynamics.exists_hasFastAttractingAndRepellingDecay_of_contDiffOn_superset`.
* `Dynamics.exists_nontrivial_fastAttractingDecay_and_not_repelling`.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Part 1: Uniform spatial derivative bounds and fast branch exponential decay -/

section FastExponentialDecay

/-- **Uniform spatial derivative bound on $V_s$ from $C^1$ regularity on an open superset of
$\overline{V_s}$.** If $\overline{V_s}$ is compact, $W_s$ is open with $\overline{V_s} \subseteq
W_s$, $\epsilon_0 > 0$, and $h$ is $C^1$ on $W_s \times B(0, \epsilon_0)$, then there exist
$\epsilon' \in (0, \epsilon_0]$ and $C_1 \ge 0$ bounding $\|\mathrm{d}_y h(y, \epsilon)\| \le C_1$
for all $y \in V_s$ and $\epsilon \in B(0, \epsilon')$. -/
theorem exists_fderiv_bound_of_contDiffOn_open_superset {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {Vs Ws : Set Es} (hVs_cpt : IsCompact (closure Vs)) (hWs_open : IsOpen Ws)
    (hVs_Ws : closure Vs ⊆ Ws) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {h : Es → ℝ → Ef}
    (hh_Ws : ContDiffOn ℝ 1 (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ Metric.ball 0 ε₀)) :
    ∃ ε' ∈ Ioc 0 ε₀, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε', ‖fderiv ℝ (fun y' ↦ h y' ε) y‖ ≤ C₁ := by
  let H : Es × ℝ → Ef := fun p ↦ h p.1 p.2
  let U_H : Set (Es × ℝ) := Ws ×ˢ Metric.ball 0 ε₀
  have hUH_open : IsOpen U_H := hWs_open.prod Metric.isOpen_ball
  let K_H : Set (Es × ℝ) := closure Vs ×ˢ Metric.closedBall (0 : ℝ) (ε₀ / 2)
  have hKH_cpt : IsCompact K_H := hVs_cpt.prod (isCompact_closedBall 0 (ε₀ / 2))
  have hKH_sub : K_H ⊆ U_H :=
    Set.prod_mono hVs_Ws (Metric.closedBall_subset_ball (half_lt_self hε₀))
  have hdH_cont : ContinuousOn (fun p : Es × ℝ ↦ fderiv ℝ H p) K_H := fun p hp ↦
    ((hh_Ws.contDiffAt (hUH_open.mem_nhds (hKH_sub hp))).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨M, hM⟩ := hKH_cpt.exists_bound_of_continuousOn hdH_cont
  let ι_y : Es →L[ℝ] Es × ℝ := ContinuousLinearMap.inl ℝ Es ℝ
  have hι_norm : ‖ι_y‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ι_y, Prod.norm_def]
  refine ⟨ε₀ / 2, ⟨half_pos hε₀, (half_lt_self hε₀).le⟩, max M 0, le_max_right _ _,
    fun y hy ε hε ↦ ?_⟩
  have hpK : (y, ε) ∈ K_H := ⟨subset_closure hy, Metric.ball_subset_closedBall hε⟩
  have hH_diff : DifferentiableAt ℝ H (y, ε) :=
    (hh_Ws.contDiffAt (hUH_open.mem_nhds (hKH_sub hpK))).differentiableAt one_ne_zero
  have hinj : HasFDerivAt (fun y' : Es ↦ (y', ε)) ι_y y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const ε y)
  have hslice : HasFDerivAt (fun y' ↦ h y' ε) ((fderiv ℝ H (y, ε)).comp ι_y) y :=
    HasFDerivAt.comp (g := H) y hH_diff.hasFDerivAt hinj
  rw [hslice.fderiv]
  calc ‖(fderiv ℝ H (y, ε)).comp ι_y‖
      ≤ ‖fderiv ℝ H (y, ε)‖ * ‖ι_y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ H (y, ε)‖ * 1 := mul_le_mul_of_nonneg_left hι_norm (norm_nonneg _)
    _ = ‖fderiv ℝ H (y, ε)‖ := mul_one _
    _ ≤ max M 0 := (hM (y, ε) hpK).trans (le_max_left _ _)

private lemma mem_complexifiedSpectrum_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (z : ℂ) :
    z ∈ complexifiedSpectrum (-A) ↔ -z ∈ complexifiedSpectrum A := by
  have hbc : (-A).baseChange ℂ = -A.baseChange ℂ := by
    apply LinearMap.restrictScalars_injective ℝ
    apply TensorProduct.ext'
    intro c v
    simp [LinearMap.baseChange_tmul]
  let M : Module.End ℂ (TensorProduct ℝ ℂ V) :=
    algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (-z) - A.baseChange ℂ
  have halg : algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - (-A).baseChange ℂ = -M := by
    dsimp only [M]
    rw [hbc, map_neg]
    abel
  have hunit : IsUnit (-M) ↔ IsUnit M := ⟨fun h ↦ neg_neg M ▸ h.neg, fun h ↦ h.neg⟩
  rw [mem_complexifiedSpectrum_iff, mem_complexifiedSpectrum_iff, spectrum.mem_iff,
    spectrum.mem_iff, halg, hunit]

private lemma norm_exp_perturb_le {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [CompleteSpace Ef] {A B : Ef →L[ℝ] Ef} {K₀ α₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hA : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • A)‖ ≤ K₀ * Real.exp (-α₀ * τ))
    {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • B)‖ ≤ K₀ * Real.exp (-(α₀ - K₀ * ‖B - A‖) * s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let w : ℝ → Ef := fun t ↦ NormedSpace.exp (t • B) v
  let g_p : ℝ → Ef := fun t ↦ (B - A) (w t)
  have hw_deriv : ∀ t ∈ Icc 0 s, HasDerivWithinAt w (A (w t) + g_p t) (Icc 0 s) t := by
    intro t _
    have hd : HasDerivAt w (B (w t)) t :=
      ((hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp [w])
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [g_p]
    rw [sub_apply]
    abel
  have hgp_le : ∀ t ∈ Icc 0 s, ‖g_p t‖ ≤ ‖B - A‖ * ‖w t‖ :=
    fun t _ ↦ (B - A).le_opNorm (w t)
  have hbd := norm_le_mul_exp_of_hasDerivWithinAt_add hK₀ (norm_nonneg (B - A)) hA
    hw_deriv hgp_le ⟨hs, le_rfl⟩
  simpa [w] using hbd

private lemma exists_uniform_attracting_semigroup_bound {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es]
    {K_cl : Set Es} (hK_cpt : IsCompact K_cl) (hK_ne : K_cl.Nonempty)
    {L : Es → (Ef →L[ℝ] Ef)} (hL_cont : ContinuousOn L K_cl)
    (hspec : ∀ y ∈ K_cl, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re < 0) :
    ∃ (K_u α_u : ℝ), 1 ≤ K_u ∧ 0 < α_u ∧
      ∀ y ∈ K_cl, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • L y)‖ ≤ K_u * Real.exp (-α_u * s) := by
  classical
  have hloc : ∀ x : K_cl, ∃ (U : Set Es) (Kx αx : ℝ),
      IsOpen U ∧ (x : Es) ∈ U ∧ 1 ≤ Kx ∧ 0 < αx ∧
      ∀ y ∈ K_cl ∩ U, ∀ s : ℝ, 0 ≤ s →
        ‖NormedSpace.exp (s • L y)‖ ≤ Kx * Real.exp (-αx * s) := by
    intro x
    have hchar : ∀ z : ℂ, Polynomial.aeval z (L x).toLinearMap.charpoly = 0 → z.re < 0 :=
      fun z hz ↦ hspec x x.property z ((mem_complexifiedSpectrum_iff_aeval_charpoly _ z).mpr hz)
    have hch_ann : Polynomial.aeval (L x) (L x).toLinearMap.charpoly = 0 := by
      refine ContinuousLinearMap.coe_injective ?_
      rw [ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.toLinearMap_zero]
      exact LinearMap.aeval_self_charpoly (L x).toLinearMap
    obtain ⟨K₀, α₀, hK₀_pos, hα₀_pos, hexp₀⟩ :=
      (L x).exists_norm_exp_smul_le_of_aeval_eq_zero hch_ann hchar
    let K₁ : ℝ := max K₀ 1
    have hK₁_ge : 1 ≤ K₁ := le_max_right _ _
    have hexp₁ : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • L x)‖ ≤ K₁ * Real.exp (-α₀ * τ) :=
      fun τ hτ ↦ (hexp₀ τ hτ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    obtain ⟨ρ, hρ_pos, hρ_bd⟩ := Metric.continuousWithinAt_iff.1 (hL_cont x x.property)
      (α₀ / (2 * K₁)) (by positivity)
    refine ⟨Metric.ball (x : Es) ρ, K₁, α₀ / 2, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos,
      hK₁_ge, half_pos hα₀_pos, fun y hy s hs ↦ ?_⟩
    have hdiff : ‖L y - L x‖ ≤ α₀ / (2 * K₁) := by
      simpa only [dist_eq_norm] using (hρ_bd hy.1 hy.2).le
    have hpert := norm_exp_perturb_le (by linarith) hexp₁ hs (B := L y)
    refine hpert.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
    have hmul : K₁ * ‖L y - L x‖ ≤ α₀ / 2 :=
      (mul_le_mul_of_nonneg_left hdiff (by linarith)).trans_eq
        (by field_simp [(lt_of_lt_of_le zero_lt_one hK₁_ge).ne'])
    nlinarith
  choose U Kx αx hU_open hxU hKx hαx hbd_loc using hloc
  obtain ⟨t, hcov⟩ := hK_cpt.elim_finite_subcover U hU_open
    (fun y hy ↦ Set.mem_iUnion_of_mem ⟨y, hy⟩ (hxU ⟨y, hy⟩))
  have ht_ne : t.Nonempty := by
    rcases hK_ne with ⟨y₀, hy₀⟩
    rcases Set.mem_iUnion₂.1 (hcov hy₀) with ⟨i, hit, _⟩
    exact ⟨i, hit⟩
  let K_u : ℝ := t.sup' ht_ne Kx
  let α_u : ℝ := t.inf' ht_ne αx
  have hKu_ge : 1 ≤ K_u := by
    rcases ht_ne with ⟨i₀, hi₀⟩
    exact (hKx i₀).trans (Finset.le_sup' Kx hi₀)
  refine ⟨K_u, α_u, hKu_ge, (Finset.lt_inf'_iff _).2 fun i _ ↦ hαx i, fun y hy s hs ↦ ?_⟩
  rcases Set.mem_iUnion₂.1 (hcov hy) with ⟨i, hit, hyU⟩
  refine (hbd_loc i y ⟨hy, hyU⟩ s hs).trans ?_
  refine mul_le_mul (Finset.le_sup' Kx hit) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
    (by linarith [hKx i])
  nlinarith [Finset.inf'_le αx hit]

private lemma comp_inl_sub_norm_le {Ef Y W : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T₁ T₂ : (Ef × Y) →L[ℝ] W) :
    ‖T₁.comp (ContinuousLinearMap.inl ℝ Ef Y) - T₂.comp (ContinuousLinearMap.inl ℝ Ef Y)‖ ≤
      ‖T₁ - T₂‖ := by
  let ι : Ef →L[ℝ] Ef × Y := ContinuousLinearMap.inl ℝ Ef Y
  have hι_norm : ‖ι‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ι, Prod.norm_def]
  have heq : T₁.comp ι - T₂.comp ι = (T₁ - T₂).comp ι := rfl
  rw [heq]
  exact ((T₁ - T₂).opNorm_comp_le ι).trans
    ((mul_le_mul_of_nonneg_left hι_norm (norm_nonneg _)).trans_eq (mul_one _))

private lemma exists_attracting_decay_core {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hVs_cpt : IsCompact (closure Vs)) (hVs_cl_sub : closure Vs ⊆ Us)
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h)
    (hh_deriv : ∃ ε' ∈ Ioc 0 ε₀, ∃ C₁ : ℝ,
      ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε', ‖fderiv ℝ (fun y' ↦ h y' ε) y‖ ≤ C₁)
    (hattr : IsAttractingSlowFastCritical f Uf Us h0) :
    ∃ (ε₁ μ Cattr δ : ℝ), ε₁ ∈ Ioc 0 ε₀ ∧
      HasFastAttractingDecay f g Uf Vs h ε₁ μ Cattr δ := by
  classical
  rw [isPersistingSlowManifold_iff] at hpers
  rcases hpers with ⟨hVs_open, _, _, hε₀_pos, _, hC₀_nn, hh_cd, _, _, hh_pde, hh_dist⟩
  rcases hh_deriv with ⟨ε', hε'_mem, C₁_raw, hh_fderiv⟩
  rcases Vs.eq_empty_or_nonempty with rfl | hVs_ne
  · refine ⟨ε₀, 1, 1, 1, ⟨hε₀_pos, le_rfl⟩, ?_⟩
    rw [hasFastAttractingDecay_iff]
    refine ⟨zero_lt_one, le_rfl, zero_lt_one, fun ε _ {x y T} htraj τ hτ ↦ False.elim ?_⟩
    exact (htraj τ hτ).2.2.1
  let K_cl : Set Es := closure Vs
  have hK_cl_ne : K_cl.Nonempty := hVs_ne.mono subset_closure
  rw [isAttractingSlowFastCritical_iff] at hattr
  rcases hattr with ⟨hcrit, hattr_spec⟩
  rw [isSlowFastCriticalManifold_iff] at hcrit
  rcases hcrit with ⟨_, _, hh0_Uf, _⟩
  let U_all : Set (Ef × Es × ℝ) := Uf ×ˢ Us ×ˢ I
  have hU_all : IsOpen U_all := hUf.prod (hUs.prod hI)
  let F_u : Ef × Es × ℝ → Ef := fun q ↦ f q.1 q.2.1 q.2.2
  let G_u : Ef × Es × ℝ → Es := fun q ↦ g q.1 q.2.1 q.2.2
  have hr1 : (1 : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ r + 2)
  have hf1 : ContDiffOn ℝ 1 F_u U_all := hf.of_le hr1
  have hg1 : ContDiffOn ℝ 1 G_u U_all := hg.of_le hr1
  let ι_x : Ef →L[ℝ] Ef × Es × ℝ := ContinuousLinearMap.inl ℝ Ef (Es × ℝ)
  let dxf : Ef × Es × ℝ → (Ef →L[ℝ] Ef) := fun q ↦ (fderiv ℝ F_u q).comp ι_x
  let dxg : Ef × Es × ℝ → (Ef →L[ℝ] Es) := fun q ↦ (fderiv ℝ G_u q).comp ι_x
  have hdxf_cont : ContinuousOn dxf U_all := by
    intro q hq
    have hc := ((hf1.contDiffAt (hU_all.mem_nhds hq)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt (s := U_all)
    rw [Metric.continuousWithinAt_iff] at hc ⊢
    intro ε_c hε_c
    obtain ⟨δ_c, hδ_c, hbd_c⟩ := hc ε_c hε_c
    refine ⟨δ_c, hδ_c, fun q' hq' hdist ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (comp_inl_sub_norm_le (fderiv ℝ F_u q') (fderiv ℝ F_u q))
      (by simpa only [dist_eq_norm] using hbd_c hq' hdist)
  have hdxg_cont : ContinuousOn dxg U_all := by
    intro q hq
    have hc := ((hg1.contDiffAt (hU_all.mem_nhds hq)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt (s := U_all)
    rw [Metric.continuousWithinAt_iff] at hc ⊢
    intro ε_c hε_c
    obtain ⟨δ_c, hδ_c, hbd_c⟩ := hc ε_c hε_c
    refine ⟨δ_c, hδ_c, fun q' hq' hdist ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (comp_inl_sub_norm_le (fderiv ℝ G_u q') (fderiv ℝ G_u q))
      (by simpa only [dist_eq_norm] using hbd_c hq' hdist)
  have hhas_dxf : ∀ q ∈ U_all, HasFDerivAt (fun x' ↦ f x' q.2.1 q.2.2) (dxf q) q.1 := by
    intro q hq
    have hd := (hf1.contDiffAt (hU_all.mem_nhds hq)).differentiableAt one_ne_zero
    have hinj_q : HasFDerivAt (fun x' : Ef ↦ (x', q.2)) ι_x q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact HasFDerivAt.comp (g := F_u) q.1 hd.hasFDerivAt hinj_q
  have hhas_dxg : ∀ q ∈ U_all, HasFDerivAt (fun x' ↦ g x' q.2.1 q.2.2) (dxg q) q.1 := by
    intro q hq
    have hd := (hg1.contDiffAt (hU_all.mem_nhds hq)).differentiableAt one_ne_zero
    have hinj_q : HasFDerivAt (fun x' : Ef ↦ (x', q.2)) ι_x q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact HasFDerivAt.comp (g := G_u) q.1 hd.hasFDerivAt hinj_q
  let L : Es → (Ef →L[ℝ] Ef) := fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)
  have hL_eq : ∀ y ∈ Us, L y = dxf (h0 y, y, 0) := fun y hy ↦
    (hhas_dxf (h0 y, y, 0) ⟨hh0_Uf y hy, hy, h0I⟩).fderiv
  have hh0_cont : ContinuousOn h0 Us := hh0.continuousOn
  have hL_cont : ContinuousOn L K_cl := by
    have hemb : ContinuousOn (fun y : Es ↦ (h0 y, y, (0 : ℝ))) K_cl :=
      (hh0_cont.mono hVs_cl_sub).prodMk (continuousOn_id.prodMk continuousOn_const)
    refine (hdxf_cont.comp hemb fun y hy ↦ ⟨hh0_Uf y (hVs_cl_sub hy), hVs_cl_sub hy, h0I⟩).congr ?_
    exact fun y hy ↦ hL_eq y (hVs_cl_sub hy)
  obtain ⟨K_u, α_u, hKu_ge, hαu_pos, hexp_L⟩ := exists_uniform_attracting_semigroup_bound
    hVs_cpt hK_cl_ne hL_cont fun y hy ↦ (hattr_spec y (hVs_cl_sub hy)).2
  have hKu_pos : 0 < K_u := lt_of_lt_of_le zero_lt_one hKu_ge
  let K_img : Set Ef := h0 '' K_cl
  have hK_img_cpt : IsCompact K_img :=
    hVs_cpt.image_of_continuousOn (hh0_cont.mono hVs_cl_sub)
  have hrad_f : ∀ z : K_img, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (z : Ef) (3 * ρ) ⊆ Uf := by
    intro z
    rcases z.property with ⟨y, hy, hzy⟩
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.1 hUf z
      (hzy ▸ hh0_Uf y (hVs_cl_sub hy))
    refine ⟨ρ₀ / 4, by positivity, fun w hw ↦ hρ₀_sub (Metric.mem_ball.2 ?_)⟩
    linarith [Metric.mem_closedBall.1 hw]
  choose ρf hρf_pos hρf_sub using hrad_f
  obtain ⟨tf, hcov_f⟩ := hK_img_cpt.elim_finite_subcover
    (fun z : K_img ↦ Metric.ball (z : Ef) (ρf z)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion_of_mem ⟨z, hz⟩ (Metric.mem_ball_self (hρf_pos ⟨z, hz⟩)))
  have htf_ne : tf.Nonempty := by
    rcases hK_cl_ne.image h0 with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.1 (hcov_f hz₀) with ⟨i, hit, _⟩
    exact ⟨i, hit⟩
  let K_x : Set Ef := ⋃ i ∈ tf, Metric.closedBall (i : Ef) (3 * ρf i)
  have hKx_cpt : IsCompact K_x :=
    tf.isCompact_biUnion fun i _ ↦ isCompact_closedBall (i : Ef) (3 * ρf i)
  have hKx_Uf : K_x ⊆ Uf := Set.iUnion₂_subset fun i _ ↦ hρf_sub i
  let r_tube : ℝ := tf.inf' htf_ne ρf
  have hr_tube_pos : 0 < r_tube := (Finset.lt_inf'_iff _).2 fun i _ ↦ hρf_pos i
  have hball_Kx : ∀ y ∈ K_cl, Metric.closedBall (h0 y) (2 * r_tube) ⊆ K_x := by
    intro y hy w hw
    rcases Set.mem_iUnion₂.1 (hcov_f (Set.mem_image_of_mem h0 hy)) with ⟨i, hit, hyi⟩
    refine Set.mem_biUnion hit (Metric.mem_closedBall.2 ?_)
    have hle : r_tube ≤ ρf i := Finset.inf'_le ρf hit
    exact (dist_triangle w (h0 y) i).trans
      ((add_le_add (Metric.mem_closedBall.1 hw) (Metric.mem_ball.1 hyi).le).trans (by linarith))
  have h0I_open : ∃ r_I : ℝ, 0 < r_I ∧ Metric.closedBall (0 : ℝ) r_I ⊆ I := by
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hI 0 h0I
    exact ⟨r₀ / 2, half_pos hr₀_pos,
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub⟩
  obtain ⟨r_I, hr_I_pos, hr_I_sub⟩ := h0I_open
  let r_ε : ℝ := min (ε' / 2) r_I
  have hr_ε_pos : 0 < r_ε := lt_min (half_pos hε'_mem.1) hr_I_pos
  have hr_ε_ball : Metric.closedBall (0 : ℝ) r_ε ⊆ Metric.ball (0 : ℝ) ε' :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
      (Metric.closedBall_subset_ball (half_lt_self hε'_mem.1))
  have hr_ε_I : Metric.closedBall (0 : ℝ) r_ε ⊆ I :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hr_I_sub
  let K_prod : Set (Ef × Es × ℝ) := K_x ×ˢ K_cl ×ˢ Metric.closedBall (0 : ℝ) r_ε
  have hKprod_cpt : IsCompact K_prod :=
    hKx_cpt.prod (hVs_cpt.prod (isCompact_closedBall 0 r_ε))
  have hKprod_sub : K_prod ⊆ U_all :=
    Set.prod_mono hKx_Uf (Set.prod_mono hVs_cl_sub hr_ε_I)
  obtain ⟨M_g_raw, hMg_raw⟩ :=
    hKprod_cpt.exists_bound_of_continuousOn (hg1.continuousOn.mono hKprod_sub)
  let M_g : ℝ := max M_g_raw 1
  have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L_gx_raw, hLgx_raw⟩ :=
    hKprod_cpt.exists_bound_of_continuousOn (hdxg_cont.mono hKprod_sub)
  let L_gx : ℝ := max L_gx_raw 0
  have hLgx_nn : 0 ≤ L_gx := le_max_right _ _
  let C₁ : ℝ := max C₁_raw 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨η_uc, hη_uc_pos, hη_uc_bd⟩ := Metric.uniformContinuousOn_iff.1
    (hKprod_cpt.uniformContinuousOn_of_continuous (hdxf_cont.mono hKprod_sub))
    (α_u / (4 * K_u)) (by positivity)
  obtain ⟨η_h0, hη_h0_pos, hη_h0_bd⟩ := Metric.uniformContinuousOn_iff.1
    (hVs_cpt.uniformContinuousOn_of_continuous (hh0_cont.mono hVs_cl_sub))
    (η_uc / 4) (by positivity)
  let T_step : ℝ := 4 * K_u / α_u
  have hTstep_pos : 0 < T_step := by positivity
  let δ : ℝ := min r_tube (η_uc / 4)
  have hδ_pos : 0 < δ := lt_min hr_tube_pos (by positivity)
  let ε₁ : ℝ := min
    (min (min r_ε (r_tube / (C₀ + 1)))
         (min ((η_uc / 4) / (C₀ + 1)) (η_uc / 2)))
    (min (min (η_uc / 2) (η_h0 / 2) / (M_g * T_step + 1))
         ((α_u / (4 * K_u)) / (C₁ * L_gx + 1)))
  have hε₁_pos : 0 < ε₁ := by
    refine lt_min (lt_min (lt_min hr_ε_pos (by positivity))
      (lt_min (by positivity) (by positivity))) (lt_min ?_ (by positivity))
    exact div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hε₁_le_rε : ε₁ ≤ r_ε :=
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε₁_le_ε₀ : ε₁ ≤ ε₀ :=
    hε₁_le_rε.trans ((min_le_left _ _).trans ((half_lt_self hε'_mem.1).le.trans hε'_mem.2))
  refine ⟨ε₁, α_u / 4, K_u, δ, ⟨hε₁_pos, hε₁_le_ε₀⟩, ?_⟩
  rw [hasFastAttractingDecay_iff]
  refine ⟨by positivity, hKu_ge, hδ_pos, fun ε hε {x y T} htraj ↦ ?_⟩
  have hε_abs_lt : |ε| < ε₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hε_rε : ε ∈ Metric.closedBall (0 : ℝ) r_ε :=
    Metric.mem_closedBall.2 (by simpa [Real.dist_eq] using hε_abs_lt.le.trans hε₁_le_rε)
  have hε_ε' : ε ∈ Metric.ball (0 : ℝ) ε' := hr_ε_ball hε_rε
  have hε_ε₀ : ε ∈ Metric.ball (0 : ℝ) ε₀ := Metric.ball_subset_ball hε'_mem.2 hε_ε'
  have hC₀_ε_tube : C₀ * |ε| ≤ r_tube := by
    have hle : |ε| ≤ r_tube / (C₀ + 1) :=
      hε_abs_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    calc C₀ * |ε| ≤ (C₀ + 1) * |ε| := by nlinarith [abs_nonneg ε]
      _ ≤ (C₀ + 1) * (r_tube / (C₀ + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = r_tube := mul_div_cancel₀ _ (by positivity)
  have hC₀_ε_uc : C₀ * |ε| < η_uc / 4 := by
    have hlt : |ε| < (η_uc / 4) / (C₀ + 1) :=
      lt_of_lt_of_le hε_abs_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    calc C₀ * |ε| ≤ (C₀ + 1) * |ε| := by nlinarith [abs_nonneg ε]
      _ < (C₀ + 1) * ((η_uc / 4) / (C₀ + 1)) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = η_uc / 4 := mul_div_cancel₀ _ (by positivity)
  have hy_cl_T : ∀ r_s ∈ Icc 0 T, y r_s ∈ K_cl :=
    fun r_s hr_s ↦ subset_closure (htraj r_s hr_s).2.2.1
  have hball_in_Kprod : ∀ r_s ∈ Icc 0 T, ∀ z ∈ Metric.closedBall (h (y r_s) ε) δ,
      (z, y r_s, ε) ∈ K_prod := by
    intro r_s hr_s z hz
    have hyV : y r_s ∈ Vs := (htraj r_s hr_s).2.2.1
    have hh_h0 : ‖h (y r_s) ε - h0 (y r_s)‖ ≤ r_tube :=
      (hh_dist (y r_s) hyV ε hε_ε₀).trans hC₀_ε_tube
    have hz_δ : ‖z - h (y r_s) ε‖ ≤ δ := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.1 hz
    have hz_h0 : dist z (h0 (y r_s)) ≤ 2 * r_tube := by
      rw [dist_eq_norm]
      calc ‖z - h0 (y r_s)‖
          ≤ ‖z - h (y r_s) ε‖ + ‖h (y r_s) ε - h0 (y r_s)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ + r_tube := add_le_add hz_δ hh_h0
        _ ≤ 2 * r_tube := by linarith [min_le_left r_tube (η_uc / 4)]
    exact ⟨hball_Kx _ (hy_cl_T r_s hr_s) (Metric.mem_closedBall.2 hz_h0),
      hy_cl_T r_s hr_s, hε_rε⟩
  have h_step : ∀ {τ₀ τ₁ : ℝ}, 0 ≤ τ₀ → τ₀ ≤ τ₁ → τ₁ ≤ T → τ₁ - τ₀ ≤ T_step →
      ‖x τ₁ - h (y τ₁) ε‖ ≤
        K_u * Real.exp (-(α_u / 2) * (τ₁ - τ₀)) * ‖x τ₀ - h (y τ₀) ε‖ := by
    intro τ₀ τ₁ hτ₀_nn hτ₀₁ hτ₁T hlen
    let S : ℝ := τ₁ - τ₀
    have hS_nn : 0 ≤ S := sub_nonneg.2 hτ₀₁
    have hτ₀_mem : τ₀ ∈ Icc 0 T := ⟨hτ₀_nn, hτ₀₁.trans hτ₁T⟩
    have hmem_Icc : ∀ s ∈ Icc 0 S, τ₀ + s ∈ Icc 0 T :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy_deriv : ∀ r_s ∈ Icc τ₀ τ₁,
        HasDerivWithinAt y (ε • g (x r_s) (y r_s) ε) (Icc τ₀ τ₁) r_s := by
      intro r_s hr
      have hd := (htraj r_s ⟨hτ₀_nn.trans hr.1, hr.2.trans hτ₁T⟩).1
      have hdy := (ContinuousLinearMap.snd ℝ Ef Es).hasFDerivAt.comp_hasDerivAt r_s hd
      rw [slowFastRescale_apply] at hdy
      exact hdy.hasDerivWithinAt
    have hy_norm_deriv : ∀ r_s ∈ Icc τ₀ τ₁, ‖ε • g (x r_s) (y r_s) ε‖ ≤ |ε| * M_g := by
      intro r_s hr
      have hr_T : r_s ∈ Icc 0 T := ⟨hτ₀_nn.trans hr.1, hr.2.trans hτ₁T⟩
      have hxin : x r_s ∈ Metric.closedBall (h (y r_s) ε) δ :=
        Metric.mem_closedBall.2 (by
          rw [dist_eq_norm]
          exact (htraj r_s hr_T).2.2.2)
      have hq : (x r_s, y r_s, ε) ∈ K_prod := hball_in_Kprod r_s hr_T (x r_s) hxin
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((hMg_raw (x r_s, y r_s, ε) hq).trans (le_max_left _ _)) (abs_nonneg ε)
    let w_sh : ℝ → Ef := fun s ↦ x (τ₀ + s) - h (y (τ₀ + s)) ε
    let g_rem : ℝ → Ef := fun s ↦
      (f (x (τ₀ + s)) (y (τ₀ + s)) ε - f (h (y (τ₀ + s)) ε) (y (τ₀ + s)) ε -
          L (y τ₀) (w_sh s)) -
        ε • fderiv ℝ (fun y' ↦ h y' ε) (y (τ₀ + s))
          (g (x (τ₀ + s)) (y (τ₀ + s)) ε - g (h (y (τ₀ + s)) ε) (y (τ₀ + s)) ε)
    have hw_ode : ∀ s ∈ Icc 0 S,
        HasDerivWithinAt w_sh (L (y τ₀) (w_sh s) + g_rem s) (Icc 0 S) s := by
      intro s hs
      let r_t : ℝ := τ₀ + s
      have hr_mem : r_t ∈ Icc 0 T := hmem_Icc s hs
      have hd_xy := (htraj r_t hr_mem).1
      rw [slowFastRescale_apply] at hd_xy
      have hdx : HasDerivAt x (f (x r_t) (y r_t) ε) r_t :=
        (ContinuousLinearMap.fst ℝ Ef Es).hasFDerivAt.comp_hasDerivAt r_t hd_xy
      have hdy : HasDerivAt y (ε • g (x r_t) (y r_t) ε) r_t :=
        (ContinuousLinearMap.snd ℝ Ef Es).hasFDerivAt.comp_hasDerivAt r_t hd_xy
      have hyV : y r_t ∈ Vs := (htraj r_t hr_mem).2.2.1
      have hh_diff_pair : DifferentiableAt ℝ (fun p : Es × ℝ ↦ h p.1 p.2) (y r_t, ε) :=
        (hh_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r + 1)) |>.contDiffAt
          ((hVs_open.prod Metric.isOpen_ball).mem_nhds ⟨hyV, hε_ε₀⟩)).differentiableAt one_ne_zero
      have hinj_y : DifferentiableAt ℝ (fun y' : Es ↦ (y', ε)) (y r_t) :=
        differentiableAt_id.prodMk (differentiableAt_const ε)
      have hh_diff_y : DifferentiableAt ℝ (fun y' ↦ h y' ε) (y r_t) :=
        DifferentiableAt.comp (g := fun p : Es × ℝ ↦ h p.1 p.2) (y r_t) hh_diff_pair hinj_y
      have hdh_t : HasDerivAt (fun t ↦ h (y t) ε)
          (fderiv ℝ (fun y' ↦ h y' ε) (y r_t) (ε • g (x r_t) (y r_t) ε)) r_t :=
        hh_diff_y.hasFDerivAt.comp_hasDerivAt r_t hdy
      have hshift : HasDerivAt (fun s' : ℝ ↦ τ₀ + s') 1 s :=
        ((hasDerivAt_const s τ₀).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
      have hw_at : HasDerivAt w_sh
          (f (x r_t) (y r_t) ε -
            fderiv ℝ (fun y' ↦ h y' ε) (y r_t) (ε • g (x r_t) (y r_t) ε)) s := by
        have hd_sub := (hdx.sub hdh_t).scomp s hshift
        exact hd_sub.congr_deriv (one_smul ℝ _)
      have hpde_eq : ε • fderiv ℝ (fun y' ↦ h y' ε) (y r_t) (g (h (y r_t) ε) (y r_t) ε) =
          f (h (y r_t) ε) (y r_t) ε :=
        invarianceResidualPDE_eq_zero_iff.mp (hh_pde (y r_t) hyV ε hε_ε₀)
      refine (hw_at.congr_deriv ?_).hasDerivWithinAt
      dsimp only [g_rem, w_sh, r_t] at hpde_eq ⊢
      simp only [map_smul, map_sub, smul_sub, ← hpde_eq]
      abel
    have hg_rem_le : ∀ s ∈ Icc 0 S, ‖g_rem s‖ ≤ (α_u / (2 * K_u)) * ‖w_sh s‖ := by
      intro s hs
      let r_t : ℝ := τ₀ + s
      have hr_mem : r_t ∈ Icc 0 T := hmem_Icc s hs
      have hr_sub : r_t ∈ Icc τ₀ τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hy_drift : ‖y r_t - y τ₀‖ ≤ |ε| * M_g * T_step := by
        have hmvt := (convex_Icc τ₀ τ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
          hy_deriv hy_norm_deriv ⟨le_rfl, hτ₀₁⟩ hr_sub
        have hsub_s : r_t - τ₀ = s := by
          dsimp only [r_t]
          ring
        rw [hsub_s, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left (hs.2.trans hlen) (by positivity))
      have hyd_lt : ‖y r_t - y τ₀‖ < min (η_uc / 2) (η_h0 / 2) := by
        have hlt_ε : |ε| < min (η_uc / 2) (η_h0 / 2) / (M_g * T_step + 1) :=
          lt_of_lt_of_le hε_abs_lt ((min_le_right _ _).trans (min_le_left _ _))
        calc ‖y r_t - y τ₀‖ ≤ (M_g * T_step + 1) * |ε| := by nlinarith [abs_nonneg ε]
          _ < (M_g * T_step + 1) * (min (η_uc / 2) (η_h0 / 2) / (M_g * T_step + 1)) :=
              mul_lt_mul_of_pos_left hlt_ε (by positivity)
          _ = min (η_uc / 2) (η_h0 / 2) := mul_div_cancel₀ _ (by positivity)
      have hh0_drift : ‖h0 (y r_t) - h0 (y τ₀)‖ < η_uc / 4 := by
        have hy_lt : dist (y r_t) (y τ₀) < η_h0 := by
          rw [dist_eq_norm]
          exact hyd_lt.trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_h0_pos))
        simpa only [dist_eq_norm] using hη_h0_bd _ (hy_cl_T r_t hr_mem) _ (hy_cl_T τ₀ hτ₀_mem) hy_lt
      let B_s : Set Ef := Metric.closedBall (h (y r_t) ε) δ
      have hBs_conv : Convex ℝ B_s := convex_closedBall _ _
      have hx_Bs : x r_t ∈ B_s :=
        Metric.mem_closedBall.2 (by
          rw [dist_eq_norm]
          exact (htraj r_t hr_mem).2.2.2)
      have hh_Bs : h (y r_t) ε ∈ B_s := Metric.mem_closedBall_self hδ_pos.le
      let φ_f : Ef → Ef := fun z ↦ f z (y r_t) ε - L (y τ₀) z
      have hφ_deriv : ∀ z ∈ B_s, HasFDerivWithinAt φ_f
          (dxf (z, y r_t, ε) - L (y τ₀)) B_s z := fun z hz ↦
        ((hhas_dxf (z, y r_t, ε) (hKprod_sub (hball_in_Kprod r_t hr_mem z hz))).sub
          (L (y τ₀)).hasFDerivAt).hasFDerivWithinAt
      have hφ_norm : ∀ z ∈ B_s, ‖dxf (z, y r_t, ε) - L (y τ₀)‖ ≤ α_u / (4 * K_u) := by
        intro z hz
        have hq₁ : (z, y r_t, ε) ∈ K_prod := hball_in_Kprod r_t hr_mem z hz
        have hq₂ : (h0 (y τ₀), y τ₀, (0 : ℝ)) ∈ K_prod :=
          ⟨hball_Kx (y τ₀) (hy_cl_T τ₀ hτ₀_mem)
            (Metric.mem_closedBall_self (mul_nonneg zero_le_two hr_tube_pos.le)),
            hy_cl_T τ₀ hτ₀_mem, Metric.mem_closedBall_self hr_ε_pos.le⟩
        have hL_eq₀ : L (y τ₀) = dxf (h0 (y τ₀), y τ₀, 0) :=
          hL_eq (y τ₀) (hVs_cl_sub (hy_cl_T τ₀ hτ₀_mem))
        rw [hL_eq₀]
        have hz_dist : dist z (h0 (y τ₀)) < η_uc := by
          rw [dist_eq_norm]
          have h1 : ‖z - h (y r_t) ε‖ ≤ η_uc / 4 := by
            have hd_z : ‖z - h (y r_t) ε‖ ≤ δ := by
              simpa only [dist_eq_norm] using Metric.mem_closedBall.1 hz
            exact hd_z.trans (min_le_right _ _)
          have h2 : ‖h (y r_t) ε - h0 (y r_t)‖ < η_uc / 4 :=
            lt_of_le_of_lt (hh_dist _ (htraj r_t hr_mem).2.2.1 ε hε_ε₀) hC₀_ε_uc
          have htri : ‖z - h0 (y τ₀)‖ ≤ ‖z - h (y r_t) ε‖ +
              ‖h (y r_t) ε - h0 (y r_t)‖ + ‖h0 (y r_t) - h0 (y τ₀)‖ := by
            calc ‖z - h0 (y τ₀)‖ ≤ ‖z - h0 (y r_t)‖ + ‖h0 (y r_t) - h0 (y τ₀)‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (‖z - h (y r_t) ε‖ + ‖h (y r_t) ε - h0 (y r_t)‖) +
                    ‖h0 (y r_t) - h0 (y τ₀)‖ :=
                  add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl
              _ = _ := by ring
          linarith
        have hprod_dist : dist (z, y r_t, ε) (h0 (y τ₀), y τ₀, (0 : ℝ)) < η_uc := by
          rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
          refine ⟨hz_dist, ?_, ?_⟩
          · rw [dist_eq_norm]
            exact hyd_lt.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_uc_pos))
          · rw [Real.dist_eq, sub_zero]
            exact lt_trans (lt_of_lt_of_le hε_abs_lt
              (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
              (half_lt_self hη_uc_pos)
        simpa only [dist_eq_norm] using (hη_uc_bd _ hq₁ _ hq₂ hprod_dist).le
      have hmvt_f : ‖f (x r_t) (y r_t) ε - f (h (y r_t) ε) (y r_t) ε - L (y τ₀) (w_sh s)‖ ≤
          (α_u / (4 * K_u)) * ‖w_sh s‖ := by
        have hm :=
          hBs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ_deriv hφ_norm hh_Bs hx_Bs
        have hφ_sub : φ_f (x r_t) - φ_f (h (y r_t) ε) =
            f (x r_t) (y r_t) ε - f (h (y r_t) ε) (y r_t) ε - L (y τ₀) (w_sh s) := by
          dsimp only [φ_f, w_sh, r_t]
          rw [map_sub]
          abel
        rwa [hφ_sub] at hm
      have hg_deriv_Bs : ∀ z ∈ B_s, HasFDerivWithinAt (fun x' ↦ g x' (y r_t) ε)
          (dxg (z, y r_t, ε)) B_s z := fun z hz ↦
        (hhas_dxg (z, y r_t, ε) (hKprod_sub (hball_in_Kprod r_t hr_mem z hz))).hasFDerivWithinAt
      have hg_norm_Bs : ∀ z ∈ B_s, ‖dxg (z, y r_t, ε)‖ ≤ L_gx := fun z hz ↦
        (hLgx_raw _ (hball_in_Kprod r_t hr_mem z hz)).trans (le_max_left _ _)
      have hmvt_g : ‖g (x r_t) (y r_t) ε - g (h (y r_t) ε) (y r_t) ε‖ ≤ L_gx * ‖w_sh s‖ :=
        hBs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv_Bs hg_norm_Bs hh_Bs hx_Bs
      have hdf_h : ‖fderiv ℝ (fun y' ↦ h y' ε) (y r_t)‖ ≤ C₁ :=
        (hh_fderiv _ (htraj r_t hr_mem).2.2.1 ε hε_ε').trans (le_max_left _ _)
      have hterm2 : ‖ε • fderiv ℝ (fun y' ↦ h y' ε) (y r_t)
          (g (x r_t) (y r_t) ε - g (h (y r_t) ε) (y r_t) ε)‖ ≤
          (α_u / (4 * K_u)) * ‖w_sh s‖ := by
        have hε_coeff : |ε| * C₁ * L_gx ≤ α_u / (4 * K_u) := by
          have hle_ε : |ε| ≤ (α_u / (4 * K_u)) / (C₁ * L_gx + 1) :=
            hε_abs_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
          calc |ε| * C₁ * L_gx ≤ (C₁ * L_gx + 1) * |ε| := by nlinarith [abs_nonneg ε]
            _ ≤ (C₁ * L_gx + 1) * ((α_u / (4 * K_u)) / (C₁ * L_gx + 1)) :=
                mul_le_mul_of_nonneg_left hle_ε (by positivity)
            _ = α_u / (4 * K_u) := mul_div_cancel₀ _ (by positivity)
        rw [norm_smul, Real.norm_eq_abs]
        calc |ε| * ‖fderiv ℝ (fun y' ↦ h y' ε) (y r_t)
              (g (x r_t) (y r_t) ε - g (h (y r_t) ε) (y r_t) ε)‖
            ≤ |ε| * (C₁ * (L_gx * ‖w_sh s‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
              exact ((fderiv ℝ (fun y' ↦ h y' ε) (y r_t)).le_opNorm _).trans
                (mul_le_mul hdf_h hmvt_g (norm_nonneg _) hC₁_nn)
          _ = (|ε| * C₁ * L_gx) * ‖w_sh s‖ := by ring
          _ ≤ (α_u / (4 * K_u)) * ‖w_sh s‖ :=
              mul_le_mul_of_nonneg_right hε_coeff (norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add hmvt_f hterm2).trans_eq (by ring))
    have hgr := norm_le_mul_exp_of_hasDerivWithinAt_add hKu_pos.le (by positivity)
      (hexp_L (y τ₀) (hy_cl_T τ₀ hτ₀_mem)) hw_ode hg_rem_le ⟨hS_nn, le_rfl⟩
    have hrate : α_u - K_u * (α_u / (2 * K_u)) = α_u / 2 := by
      field_simp [hKu_pos.ne']
      ring
    rw [hrate] at hgr
    simpa [w_sh, S, add_sub_cancel] using hgr
  have hfull_abs : K_u * Real.exp (-(α_u / 4) * T_step) ≤ 1 := by
    have hprod : -(α_u / 4) * T_step = -K_u := by
      dsimp only [T_step]
      field_simp [hαu_pos.ne']
    rw [hprod, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos K_u)).2 (by linarith [Real.add_one_le_exp K_u])
  intro τ hτ
  have hgrid : ∀ k : ℕ, (k : ℝ) * T_step ≤ τ →
      ‖x ((k : ℝ) * T_step) - h (y ((k : ℝ) * T_step)) ε‖ ≤
        Real.exp (-(α_u / 4) * ((k : ℝ) * T_step)) * ‖x 0 - h (y 0) ε‖ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hk : (k : ℝ) * T_step ≤ τ := by
        push_cast at hk1
        linarith
      have hstep_le : (k : ℝ) * T_step ≤ ((k + 1 : ℕ) : ℝ) * T_step := by
        push_cast
        linarith
      have hstep_len : ((k + 1 : ℕ) : ℝ) * T_step - (k : ℝ) * T_step ≤ T_step := by
        push_cast
        linarith
      have hstep_k := h_step (by positivity) hstep_le (hk1.trans hτ.2) hstep_len
      have hdiff_t : ((k + 1 : ℕ) : ℝ) * T_step - (k : ℝ) * T_step = T_step := by
        push_cast
        ring
      rw [hdiff_t] at hstep_k
      have hexp_split : K_u * Real.exp (-(α_u / 2) * T_step) ≤
          Real.exp (-(α_u / 4) * T_step) := by
        have heq : Real.exp (-(α_u / 2) * T_step) =
            Real.exp (-(α_u / 4) * T_step) * Real.exp (-(α_u / 4) * T_step) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [heq, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hfull_abs (Real.exp_nonneg _)).trans_eq (one_mul _)
      calc ‖x (((k + 1 : ℕ) : ℝ) * T_step) - h (y (((k + 1 : ℕ) : ℝ) * T_step)) ε‖
          ≤ (K_u * Real.exp (-(α_u / 2) * T_step)) *
              ‖x ((k : ℝ) * T_step) - h (y ((k : ℝ) * T_step)) ε‖ := hstep_k
        _ ≤ Real.exp (-(α_u / 4) * T_step) *
              (Real.exp (-(α_u / 4) * ((k : ℝ) * T_step)) * ‖x 0 - h (y 0) ε‖) :=
            mul_le_mul hexp_split (ih hk) (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-(α_u / 4) * (((k + 1 : ℕ) : ℝ) * T_step)) * ‖x 0 - h (y 0) ε‖ := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
  let n : ℕ := ⌊τ / T_step⌋₊
  have hn_le : (n : ℝ) * T_step ≤ τ :=
    (le_div_iff₀ hTstep_pos).1 (Nat.floor_le (div_nonneg hτ.1 hTstep_pos.le))
  have hrem_le : τ - (n : ℝ) * T_step ≤ T_step := by
    have hlt : τ / T_step < (n : ℝ) + 1 := Nat.lt_floor_add_one (τ / T_step)
    have hlt2 : τ < ((n : ℝ) + 1) * T_step := (div_lt_iff₀ hTstep_pos).1 hlt
    linarith
  have hlast := h_step (by positivity) hn_le hτ.2 hrem_le
  have hexp_rem : Real.exp (-(α_u / 2) * (τ - (n : ℝ) * T_step)) ≤
      Real.exp (-(α_u / 4) * (τ - (n : ℝ) * T_step)) :=
    Real.exp_le_exp.2 (by nlinarith [sub_nonneg.2 hn_le])
  calc ‖x τ - h (y τ) ε‖
      ≤ K_u * Real.exp (-(α_u / 2) * (τ - (n : ℝ) * T_step)) *
          ‖x ((n : ℝ) * T_step) - h (y ((n : ℝ) * T_step)) ε‖ := hlast
    _ ≤ K_u * Real.exp (-(α_u / 4) * (τ - (n : ℝ) * T_step)) *
          (Real.exp (-(α_u / 4) * ((n : ℝ) * T_step)) * ‖x 0 - h (y 0) ε‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_rem hKu_pos.le) (hgrid n hn_le)
          (norm_nonneg _) (by positivity)
    _ = K_u * Real.exp (-(α_u / 4) * τ) * ‖x 0 - h (y 0) ε‖ := by
        have hexp_eq : Real.exp (-(α_u / 4) * (τ - (n : ℝ) * T_step)) *
            Real.exp (-(α_u / 4) * ((n : ℝ) * T_step)) = Real.exp (-(α_u / 4) * τ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        linear_combination K_u * ‖x 0 - h (y 0) ε‖ * hexp_eq

/-- **Fast-attracting and fast-repelling exponential decay along a persisting slow manifold.**
Given $C^{r+2}$ maps $(f, g, h_0)$ on open $U_f \times U_s \times I$ ($0 \in I$), an open
precompact set $V_s$ with $\overline{V_s} \subseteq U_s$, and a persisting slow manifold $h$ over
$V_s \times B(0, \epsilon_0)$ whose spatial derivative $\mathrm{d}_y h(y, \epsilon)$ is uniformly
bounded on $V_s \times B(0, \epsilon')$ ($\epsilon' \in (0, \epsilon_0]$), there exist
$\epsilon_1 \in (0, \epsilon_0]$, $\mu > 0$, $C_{\mathrm{attr}} \ge 1$, and $\delta > 0$
establishing both `Dynamics.HasFastAttractingDecay` on the fast-attracting branch and
`Dynamics.HasFastRepellingDecay` on the fast-repelling branch. -/
theorem exists_hasFastAttractingAndRepellingDecay_of_isPersistingSlowManifold {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hVs_cpt : IsCompact (closure Vs)) (hVs_cl_sub : closure Vs ⊆ Us)
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h)
    (hh_deriv : ∃ ε' ∈ Ioc 0 ε₀, ∃ C₁ : ℝ,
      ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε', ‖fderiv ℝ (fun y' ↦ h y' ε) y‖ ≤ C₁) :
    ∃ (ε₁ μ Cattr δ : ℝ), ε₁ ∈ Ioc 0 ε₀ ∧ 0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
      (IsAttractingSlowFastCritical f Uf Us h0 →
        HasFastAttractingDecay f g Uf Vs h ε₁ μ Cattr δ) ∧
      (IsRepellingSlowFastCritical f Uf Us h0 →
        HasFastRepellingDecay f g Uf Vs h ε₁ μ Cattr δ) := by
  have hε₀_pos : 0 < ε₀ := (isPersistingSlowManifold_iff.mp hpers).2.2.2.1
  have hattr_branch : ∃ (ε_a μ_a C_a δ_a : ℝ),
      ε_a ∈ Ioc 0 ε₀ ∧ 0 < μ_a ∧ 1 ≤ C_a ∧ 0 < δ_a ∧
      (IsAttractingSlowFastCritical f Uf Us h0 →
        HasFastAttractingDecay f g Uf Vs h ε_a μ_a C_a δ_a) := by
    by_cases ha : IsAttractingSlowFastCritical f Uf Us h0
    · obtain ⟨ε_a, μ_a, C_a, δ_a, hε_a, hdec⟩ := exists_attracting_decay_core
        hUf hUs hI h0I hf hg hh0 hVs_cpt hVs_cl_sub hpers hh_deriv ha
      have hdec_iff := hasFastAttractingDecay_iff.mp hdec
      exact ⟨ε_a, μ_a, C_a, δ_a, hε_a, hdec_iff.1, hdec_iff.2.1, hdec_iff.2.2.1, fun _ ↦ hdec⟩
    · exact ⟨ε₀, 1, 1, 1, ⟨hε₀_pos, le_rfl⟩, zero_lt_one, le_rfl, zero_lt_one,
        fun h_abs ↦ False.elim (ha h_abs)⟩
  have hrep_branch : ∃ (ε_r μ_r C_r δ_r : ℝ),
      ε_r ∈ Ioc 0 ε₀ ∧ 0 < μ_r ∧ 1 ≤ C_r ∧ 0 < δ_r ∧
      (IsRepellingSlowFastCritical f Uf Us h0 →
        HasFastRepellingDecay f g Uf Vs h ε_r μ_r C_r δ_r) := by
    by_cases hr_hyp : IsRepellingSlowFastCritical f Uf Us h0
    · let fn : Ef → Es → ℝ → Ef := fun x y ε ↦ -f x y ε
      let gn : Ef → Es → ℝ → Es := fun x y ε ↦ -g x y ε
      have hpers_n : IsPersistingSlowManifold fn gn Uf Us Ks I h0 r Vs ε₀ C₀ h := by
        have hp := isPersistingSlowManifold_iff.mp hpers
        rw [isPersistingSlowManifold_iff]
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2.2.2.2⟩
        intro y hy ε hε
        rw [invarianceResidualPDE_eq_zero_iff]
        have hpde0 := invarianceResidualPDE_eq_zero_iff.mp (hp.2.2.2.2.2.2.2.2.2.1 y hy ε hε)
        dsimp only [fn, gn]
        rw [map_neg, smul_neg, hpde0]
      have hattr_n : IsAttractingSlowFastCritical fn Uf Us h0 := by
        have hr_iff := isRepellingSlowFastCritical_iff.mp hr_hyp
        have hcr := isSlowFastCriticalManifold_iff.mp hr_iff.1
        rw [isAttractingSlowFastCritical_iff, isSlowFastCriticalManifold_iff]
        refine ⟨⟨hcr.1, hcr.2.1, hcr.2.2.1, fun y hy ↦ by simp [fn, hcr.2.2.2 y hy]⟩,
          fun y hy ↦ ⟨(hr_iff.2 y hy).1.neg, fun z hz ↦ ?_⟩⟩
        have hfd : fderiv ℝ (fun x ↦ fn x y 0) (h0 y) = -fderiv ℝ (fun x ↦ f x y 0) (h0 y) :=
          fderiv_neg
        rw [hfd, ContinuousLinearMap.toLinearMap_neg, mem_complexifiedSpectrum_neg_iff] at hz
        have hpos := (hr_iff.2 y hy).2 (-z) hz
        rw [Complex.neg_re] at hpos
        linarith
      obtain ⟨ε_r, μ_r, C_r, δ_r, hε_r, hdec_n⟩ := exists_attracting_decay_core
        hUf hUs hI h0I hf.neg hg.neg hh0 hVs_cpt hVs_cl_sub hpers_n hh_deriv hattr_n
      have hdn := hasFastAttractingDecay_iff.mp hdec_n
      refine ⟨ε_r, μ_r, C_r, δ_r, hε_r, hdn.1, hdn.2.1, hdn.2.2.1, fun _ ↦ ?_⟩
      rw [hasFastRepellingDecay_iff]
      refine ⟨hdn.1, hdn.2.1, hdn.2.2.1, fun ε hε {x y T} htraj τ hτ ↦ ?_⟩
      let xr : ℝ → Ef := fun s ↦ x (T - s)
      let yr : ℝ → Es := fun s ↦ y (T - s)
      have htraj_r : ∀ s ∈ Icc 0 T,
          HasDerivAt (fun r_s ↦ (xr r_s, yr r_s)) (slowFastRescale fn gn ε (xr s, yr s)) s ∧
            xr s ∈ Uf ∧ yr s ∈ Vs ∧ ‖xr s - h (yr s) ε‖ ≤ δ_r := by
        intro s hs
        have hTs : T - s ∈ Icc 0 T := ⟨sub_nonneg.2 hs.2, sub_le_self T hs.1⟩
        have ht := htraj (T - s) hTs
        have hd_rev := ht.1.scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s))
        refine ⟨hd_rev.congr_deriv ?_, ht.2.1, ht.2.2.1, ht.2.2.2⟩
        rw [slowFastRescale_apply, slowFastRescale_apply]
        simp only [xr, yr, fn, gn, zero_sub, neg_one_smul, Prod.neg_mk, smul_neg]
      have hbd := hdn.2.2.2 ε hε htraj_r (T - τ) ⟨sub_nonneg.2 hτ.2, sub_le_self T hτ.1⟩
      simpa only [xr, yr, sub_sub_cancel, sub_zero] using hbd
    · exact ⟨ε₀, 1, 1, 1, ⟨hε₀_pos, le_rfl⟩, zero_lt_one, le_rfl, zero_lt_one,
        fun h_abs ↦ False.elim (hr_hyp h_abs)⟩
  rcases hattr_branch with ⟨ε_a, μ_a, C_a, δ_a, hε_a, hμ_a, hC_a, hδ_a, ha_imp⟩
  rcases hrep_branch with ⟨ε_r, μ_r, C_r, δ_r, hε_r, hμ_r, hC_r, hδ_r, hr_imp⟩
  let ε₁ : ℝ := min ε_a ε_r
  let μ : ℝ := min μ_a μ_r
  let Cattr : ℝ := max C_a C_r
  let δ : ℝ := min δ_a δ_r
  have hε₁ : ε₁ ∈ Ioc 0 ε₀ := ⟨lt_min hε_a.1 hε_r.1, (min_le_left _ _).trans hε_a.2⟩
  have hμ : 0 < μ := lt_min hμ_a hμ_r
  have hCattr : 1 ≤ Cattr := hC_a.trans (le_max_left _ _)
  have hδ : 0 < δ := lt_min hδ_a hδ_r
  refine ⟨ε₁, μ, Cattr, δ, hε₁, hμ, hCattr, hδ, fun ha ↦ ?_, fun hr_h ↦ ?_⟩
  · have hda := hasFastAttractingDecay_iff.mp (ha_imp ha)
    rw [hasFastAttractingDecay_iff]
    refine ⟨hμ, hCattr, hδ, fun ε hε {x y T} htraj τ hτ ↦ ?_⟩
    have hbd := hda.2.2.2 ε (Metric.ball_subset_ball (min_le_left _ _) hε)
      (fun s hs ↦ ⟨(htraj s hs).1, (htraj s hs).2.1, (htraj s hs).2.2.1,
        ((htraj s hs).2.2.2).trans (min_le_left _ _)⟩) τ hτ
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
      (by linarith)
    nlinarith [hτ.1, min_le_left μ_a μ_r]
  · have hdr := hasFastRepellingDecay_iff.mp (hr_imp hr_h)
    rw [hasFastRepellingDecay_iff]
    refine ⟨hμ, hCattr, hδ, fun ε hε {x y T} htraj τ hτ ↦ ?_⟩
    have hbd := hdr.2.2.2 ε (Metric.ball_subset_ball (min_le_right _ _) hε)
      (fun s hs ↦ ⟨(htraj s hs).1, (htraj s hs).2.1, (htraj s hs).2.2.1,
        ((htraj s hs).2.2.2).trans (min_le_right _ _)⟩) τ hτ
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
      (by linarith)
    nlinarith [sub_nonneg.2 hτ.2, min_le_right μ_a μ_r]

/-- **Fast-attracting and fast-repelling exponential decay when $h$ extends $C^1$ across an open
superset $W_s \supseteq \overline{V_s}$.** Combines
`Dynamics.exists_fderiv_bound_of_contDiffOn_open_superset` with
`Dynamics.exists_hasFastAttractingAndRepellingDecay_of_isPersistingSlowManifold`. -/
theorem exists_hasFastAttractingAndRepellingDecay_of_contDiffOn_superset {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks Vs Ws : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hVs_cpt : IsCompact (closure Vs)) (hVs_cl_sub : closure Vs ⊆ Us)
    (hWs_open : IsOpen Ws) (hVs_Ws : closure Vs ⊆ Ws)
    (hh_Ws : ContDiffOn ℝ 1 (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ Metric.ball 0 ε₀))
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h) :
    ∃ (ε₁ μ Cattr δ : ℝ), ε₁ ∈ Ioc 0 ε₀ ∧ 0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
      (IsAttractingSlowFastCritical f Uf Us h0 →
        HasFastAttractingDecay f g Uf Vs h ε₁ μ Cattr δ) ∧
      (IsRepellingSlowFastCritical f Uf Us h0 →
        HasFastRepellingDecay f g Uf Vs h ε₁ μ Cattr δ) := by
  have hε₀_pos : 0 < ε₀ := (isPersistingSlowManifold_iff.mp hpers).2.2.2.1
  obtain ⟨ε', hε', C₁, _, hbd⟩ :=
    exists_fderiv_bound_of_contDiffOn_open_superset hVs_cpt hWs_open hVs_Ws hε₀_pos hh_Ws
  exact exists_hasFastAttractingAndRepellingDecay_of_isPersistingSlowManifold
    hUf hUs hI h0I hf hg hh0 hVs_cpt hVs_cl_sub hpers ⟨ε', hε', C₁, hbd⟩

end FastExponentialDecay

/-! ### Part 2: Domain-authentic `[Nontrivial]` separation witness -/

section Witness

/-- **Nontrivial fast-attracting vs fast-repelling separation witness.** On any nontrivial
finite-dimensional real normed space $E_f$ with $f(x, y, \epsilon) = -x$, $g(x, y, \epsilon) = y$,
$U_s = B(0, 2) \subseteq \mathbb{R}$, $V_s = B(0, 1)$, and $h \equiv 0$, there exist
$\epsilon_1, \mu, \delta > 0$ and $C_{\mathrm{attr}} \ge 1$ such that
`Dynamics.HasFastAttractingDecay` holds while `Dynamics.HasFastRepellingDecay` fails. -/
theorem exists_nontrivial_fastAttractingDecay_and_not_repelling (Ef : Type*)
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef] :
    ∃ (ε₁ μ Cattr δ : ℝ), 0 < ε₁ ∧ 0 < μ ∧ 1 ≤ Cattr ∧ 0 < δ ∧
      HasFastAttractingDecay (fun (x : Ef) (_ : ℝ) (_ : ℝ) ↦ -x)
        (fun (_ : Ef) (y : ℝ) (_ : ℝ) ↦ y) univ (Metric.ball (0 : ℝ) 1)
        (fun (_ : ℝ) (_ : ℝ) ↦ (0 : Ef)) ε₁ μ Cattr δ ∧
      ¬ HasFastRepellingDecay (fun (x : Ef) (_ : ℝ) (_ : ℝ) ↦ -x)
        (fun (_ : Ef) (y : ℝ) (_ : ℝ) ↦ y) univ (Metric.ball (0 : ℝ) 1)
        (fun (_ : ℝ) (_ : ℝ) ↦ (0 : Ef)) ε₁ μ Cattr δ := by
  let f : Ef → ℝ → ℝ → Ef := fun x _ _ ↦ -x
  let g : Ef → ℝ → ℝ → ℝ := fun _ y _ ↦ y
  let Us : Set ℝ := Metric.ball (0 : ℝ) 2
  let Vs : Set ℝ := Metric.ball (0 : ℝ) 1
  let Ks : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let h0 : ℝ → Ef := fun _ ↦ 0
  let h : ℝ → ℝ → Ef := fun _ _ ↦ 0
  have hf_cd : ContDiffOn ℝ ((1 + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (univ ×ˢ Us ×ˢ univ) :=
    contDiff_fst.neg.contDiffOn
  have hg_cd : ContDiffOn ℝ ((1 + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) (univ ×ˢ Us ×ˢ univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hh0_cd : ContDiffOn ℝ ((1 + 2 : ℕ) : WithTop ℕ∞) h0 Us := contDiffOn_const
  have hVs_cl_eq : closure Vs = Metric.closedBall (0 : ℝ) 1 :=
    closure_ball (0 : ℝ) one_ne_zero
  have hVs_cpt : IsCompact (closure Vs) := hVs_cl_eq ▸ isCompact_closedBall (0 : ℝ) 1
  have hVs_cl_sub : closure Vs ⊆ Us :=
    hVs_cl_eq ▸ Metric.closedBall_subset_ball one_lt_two
  have hKs_Vs : Ks ⊆ Vs := fun y hy ↦ Metric.mem_ball.2 (by
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hpers : IsPersistingSlowManifold f g univ Us Ks univ h0 1 Vs 1 0 h := by
    rw [isPersistingSlowManifold_iff]
    refine ⟨Metric.isOpen_ball, hKs_Vs, Metric.ball_subset_ball one_lt_two.le, zero_lt_one,
      subset_univ _, le_rfl, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ _ _ ↦ mem_univ _,
      fun y _ ε _ ↦ ?_, fun _ _ _ _ ↦ by simp [h, h0]⟩
    rw [invarianceResidualPDE_eq_zero_iff]
    simp [h, f]
  have hattr : IsAttractingSlowFastCritical f univ Us h0 := by
    rw [isAttractingSlowFastCritical_iff, isSlowFastCriticalManifold_iff]
    refine ⟨⟨isOpen_univ, Metric.isOpen_ball, fun _ _ ↦ mem_univ _, fun _ _ ↦ by simp [f, h0]⟩,
      fun y _ ↦ ⟨differentiableAt_id.neg, fun z hz ↦ ?_⟩⟩
    dsimp only [f, h0] at hz
    have hneg : HasFDerivAt (fun x : Ef ↦ -x) (-ContinuousLinearMap.id ℝ Ef) 0 :=
      (hasFDerivAt_id (0 : Ef)).neg
    have hfd : fderiv ℝ (fun x : Ef ↦ -x) 0 = (-1 : ℝ) • ContinuousLinearMap.id ℝ Ef := by
      rw [hneg.fderiv, neg_one_smul]
    rw [hfd] at hz
    have hlin : ((-1 : ℝ) • ContinuousLinearMap.id ℝ Ef).toLinearMap =
        (-1 : ℝ) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := rfl
    rw [hlin] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    norm_num
  obtain ⟨ε₁, μ, Cattr, δ, hε₁, hμ, hCattr, hδ, ha_imp, _⟩ :=
    exists_hasFastAttractingAndRepellingDecay_of_contDiffOn_superset
      isOpen_univ Metric.isOpen_ball isOpen_univ (mem_univ 0) hf_cd hg_cd hh0_cd
      hVs_cpt hVs_cl_sub Metric.isOpen_ball hVs_cl_sub contDiffOn_const hpers
  refine ⟨ε₁, μ, Cattr, δ, hε₁.1, hμ, hCattr, hδ, ha_imp hattr, fun hrep_dec ↦ ?_⟩
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : Ef)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀_ne
  let c₀ : ℝ := (δ / 2) / ‖v₀‖
  have hc₀_pos : 0 < c₀ := div_pos (half_pos hδ) hv₀_pos
  let x_tr : ℝ → Ef := fun τ ↦ (c₀ * Real.exp (-τ)) • v₀
  let y_tr : ℝ → ℝ := fun _ ↦ 0
  let T : ℝ := Cattr
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hCattr
  have htraj : ∀ τ ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (x_tr s, y_tr s)) (slowFastRescale f g 0 (x_tr τ, y_tr τ)) τ ∧
        x_tr τ ∈ (univ : Set Ef) ∧ y_tr τ ∈ Vs ∧ ‖x_tr τ - h (y_tr τ) 0‖ ≤ δ := by
    intro τ hτ
    have hd_exp : HasDerivAt (fun s : ℝ ↦ c₀ * Real.exp (-s)) (-(c₀ * Real.exp (-τ))) τ := by
      simpa [mul_neg] using ((Real.hasDerivAt_exp (-τ)).scomp τ (hasDerivAt_neg τ)).const_mul c₀
    have hd_x : HasDerivAt x_tr (-x_tr τ) τ := by
      simpa only [x_tr, neg_smul] using hd_exp.smul_const v₀
    have hd_xy : HasDerivAt (fun s ↦ (x_tr s, y_tr s))
        (slowFastRescale f g 0 (x_tr τ, y_tr τ)) τ := by
      rw [slowFastRescale_apply]
      simpa [f, g, y_tr] using hd_x.prodMk (hasDerivAt_const τ (0 : ℝ))
    have hnorm_le : ‖x_tr τ - h (y_tr τ) 0‖ ≤ δ := by
      simp only [x_tr, h, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc₀_pos (Real.exp_pos (-τ)))]
      have hexp_le1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ.1])
      calc c₀ * Real.exp (-τ) * ‖v₀‖
          ≤ c₀ * 1 * ‖v₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 hc₀_pos.le) hv₀_pos.le
        _ = δ / 2 := by
            dsimp only [c₀]
            rw [mul_one, div_mul_cancel₀ _ hv₀_pos.ne']
        _ ≤ δ := (half_lt_self hδ).le
    exact ⟨hd_xy, mem_univ _, Metric.mem_ball_self zero_lt_one, hnorm_le⟩
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε₁ := Metric.mem_ball_self hε₁.1
  have hbd := (hasFastRepellingDecay_iff.mp hrep_dec).2.2.2 0 h0_ball htraj 0 ⟨le_rfl, hT_pos.le⟩
  dsimp only [x_tr, h] at hbd
  simp only [sub_zero, neg_zero, Real.exp_zero, mul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc₀_pos, abs_of_pos (mul_pos hc₀_pos (Real.exp_pos (-T)))] at hbd
  have hcancel : 1 ≤ Cattr * Real.exp (-μ * T) * Real.exp (-T) := by
    have hpos_rhs : 0 < c₀ * ‖v₀‖ := mul_pos hc₀_pos hv₀_pos
    nlinarith
  have hexp_prod : Cattr * Real.exp (-μ * T) * Real.exp (-T) < 1 := by
    rw [mul_assoc, ← Real.exp_add, show -μ * T + -T = -((μ + 1) * T) by ring, Real.exp_neg]
    rw [mul_inv_lt_iff₀ (Real.exp_pos ((μ + 1) * T)), one_mul]
    have hgt : T < (μ + 1) * T := by nlinarith
    have hexp_ge : (μ + 1) * T + 1 ≤ Real.exp ((μ + 1) * T) := Real.add_one_le_exp _
    dsimp only [T] at hgt hexp_ge
    linarith
  linarith

end Witness

end Dynamics
