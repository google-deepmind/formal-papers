module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Maximal Infinity-Eigenfunction and Exact Boundary-Distance Solutions

This module establishes the monotonicity in $\ell \in (0, 1)$, dominance over normalized
$\ell = 1$ viscosity subsolutions, uniform convergence as $\ell \nearrow 1$, Lipschitz regularity,
viscosity stability, maximality, and uniqueness of the maximal normalized $\infty$-eigenfunction
$\hat{v} = \inf_{\ell \in (0, 1)} v_\ell$ on bounded open subsets $\Omega$ of finite-dimensional
real inner product spaces, together with exact boundary-distance viscosity solutions when
$\mathrm{ridge}(\Omega) \subseteq \mathrm{maxDist}(\Omega)$, the unit-ball cone witness, and
sharpness counterexamples.

## Main declarations

* `TauCeti.PDE.le_of_isInftyEigenSubsolOn`, `TauCeti.PDE.antitoneOn_sublinearInfty_sol`,
  `TauCeti.PDE.maximalInftyEigenfunction`, `TauCeti.PDE.maximalInftyEigenfunction_def`,
  `TauCeti.PDE.maximalInftyEigenfunction_of_mem_closure`,
  `TauCeti.PDE.maximalInftyEigenfunction_of_notMem_closure`,
  `TauCeti.PDE.tendstoUniformlyOn_maximalInftyEigenfunction`,
  `TauCeti.PDE.lipschitzOnWith_maximalInftyEigenfunction`,
  `TauCeti.PDE.isInftyEigenSolOn_maximalInftyEigenfunction`,
  `TauCeti.PDE.le_maximalInftyEigenfunction`, `TauCeti.PDE.maximalInftyEigenfunction_unique`.
* `TauCeti.PDE.boundaryDist_div_inradius_isSublinearInftySolOn`,
  `TauCeti.PDE.cone_isSublinearInftySolOn_unitBall`,
  `TauCeti.PDE.not_isSublinearInftySupersolOn_const_pos`,
  `TauCeti.PDE.not_isSublinearInftySubsolOn_paraboloid`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace TauCeti.PDE

/-! ### Section 1: Monotonicity in $\ell$, Dominance, and Maximal $\infty$-Eigenfunction -/

section MaximalEigenfunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma nonneg_closure_of_nonneg_open {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) (h0 : ∀ x ∈ Ω, 0 ≤ u x) :
    ∀ x ∈ closure Ω, 0 ≤ u x := fun _ hx ↦
  (closure_minimal (t := closure Ω ∩ u ⁻¹' Ici 0) (fun y hy ↦ ⟨subset_closure hy, h0 y hy⟩)
    (hu.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) hx).2

/-- Dominance of positive sublinear supersolutions ($0 < \ell < 1$) over normalized $\ell = 1$
subsolutions ($u \le 1$ on $\Omega$, $u \le 0$ on $\partial\Omega$, no sign hypothesis on $u$). -/
theorem le_of_isInftyEigenSubsolOn {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {lam ell : ℝ} (hlam : 0 < lam) (hell0 : 0 < ell) (hell1 : ell < 1) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_le1 : ∀ x ∈ Ω, u x ≤ 1) (hu_bdry : ∀ x ∈ frontier Ω, u x ≤ 0)
    (hu_sub : IsInftyEigenSubsolOn Ω lam u)
    (hv_pos : ∀ x ∈ Ω, 0 < v x) (hv_bdry : ∀ x ∈ frontier Ω, 0 ≤ v x)
    (hv_sup : IsSublinearInftySupersolOn Ω lam ell v) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hv_cl0 := nonneg_closure_of_nonneg_open hv_cont fun x hx ↦ (hv_pos x hx).le
  set U : Set E := {x ∈ Ω | 0 < u x}; have hU_sub : U ⊆ Ω := fun _ hx ↦ hx.1
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x ⟨hxΩ, hxpos⟩ ↦
    Filter.inter_mem (hΩ_open.mem_nhds hxΩ)
      (((hu_cont x (subset_closure hxΩ)).continuousAt
        (Filter.mem_of_superset (hΩ_open.mem_nhds hxΩ) subset_closure)).preimage_mem_nhds
          (Ioi_mem_nhds hxpos))
  have hU_subsol : IsSublinearInftySubsolOn U lam ell u :=
    isSublinearInftySubsolOn_iff.mpr fun x₀ hx₀ φ hφ ht ↦ by
      rcases isInftyEigenSubsolOn_iff.mp hu_sub x₀ hx₀.1 φ hφ
        (touchesFromAboveOn_iff.mpr ⟨hx₀.1, (touchesFromAboveOn_iff.mp ht).2.1,
          nhdsWithin_le_nhds (hU_open.nhdsWithin_eq hx₀ ▸ (touchesFromAboveOn_iff.mp ht).2.2)⟩)
        with h1 | h2
      · exact Or.inl h1
      · right
        have hrpow : φ x₀ ≤ (φ x₀) ^ ell := by
          rw [(touchesFromAboveOn_iff.mp ht).2.1.symm]
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hx₀.2 (hu_le1 x₀ hx₀.1) hell1.le
        nlinarith
  have hU_bdry : ∀ x ∈ frontier U, u x ≤ v x := fun x hx ↦ by
    have hx_clΩ : x ∈ closure Ω := closure_mono hU_sub hx.1
    by_cases hxΩ : x ∈ Ω
    · exact (not_lt.mp fun hp ↦ hx.2 (hU_open.interior_eq.symm ▸ ⟨hxΩ, hp⟩)).trans (hv_cl0 x hx_clΩ)
    · exact (hu_bdry x ⟨hx_clΩ, by rwa [hΩ_open.interior_eq]⟩).trans
        (hv_bdry x ⟨hx_clΩ, by rwa [hΩ_open.interior_eq]⟩)
  have hcmp := sublinearInfty_comparison hU_open (hΩ_bdd.subset hU_sub) hlam hell0 hell1
    (hu_cont.mono (closure_mono hU_sub)) (hv_cont.mono (closure_mono hU_sub))
    hU_subsol (hv_sup.mono_open hU_open hU_sub) (fun x hx ↦ hx.2.le)
    (fun x hx ↦ hv_pos x hx.1) hU_bdry
  intro x hx; by_cases hxU : x ∈ U
  · exact hcmp x (subset_closure hxU)
  · by_cases hxΩ : x ∈ Ω
    · exact (not_lt.mp fun hpos ↦ hxU ⟨hxΩ, hpos⟩).trans (hv_pos x hxΩ).le
    · exact (hu_bdry x ⟨hx, by rwa [hΩ_open.interior_eq]⟩).trans
        (hv_bdry x ⟨hx, by rwa [hΩ_open.interior_eq]⟩)

/-- Antitonicity in the exponent $\ell \in (0, 1)$ for normalized sublinear solutions. -/
theorem antitoneOn_sublinearInfty_sol {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {lam ell₁ ell₂ : ℝ} (hlam : 0 < lam) (hell₁ : 0 < ell₁) (h12 : ell₁ ≤ ell₂) (hell₂ : ell₂ < 1)
    {v₁ v₂ : E → ℝ} (hv₁_cont : ContinuousOn v₁ (closure Ω))
    (hv₂_cont : ContinuousOn v₂ (closure Ω)) (hv₁_pos : ∀ x ∈ Ω, 0 < v₁ x)
    (hv₂_range : ∀ x ∈ Ω, 0 ≤ v₂ x ∧ v₂ x ≤ 1) (hbdry : ∀ x ∈ frontier Ω, v₂ x ≤ v₁ x)
    (hv₁_sup : IsSublinearInftySupersolOn Ω lam ell₁ v₁)
    (hv₂_sub : IsSublinearInftySubsolOn Ω lam ell₂ v₂) :
    ∀ x ∈ closure Ω, v₂ x ≤ v₁ x := by
  have hv₂_sub₁ : IsSublinearInftySubsolOn Ω lam ell₁ v₂ :=
    isSublinearInftySubsolOn_iff.mpr fun x₀ hx₀ φ hφ ht ↦ by
      rcases isSublinearInftySubsolOn_iff.mp hv₂_sub x₀ hx₀ φ hφ ht with h1 | h2
      · exact Or.inl h1
      · right
        have hrpow : (φ x₀) ^ ell₂ ≤ (φ x₀) ^ ell₁ := by
          rw [(touchesFromAboveOn_iff.mp ht).2.1.symm]
          rcases eq_or_lt_of_le (hv₂_range x₀ hx₀).1 with h0 | hpos
          · rw [← h0, Real.zero_rpow (lt_of_lt_of_le hell₁ h12).ne', Real.zero_rpow hell₁.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge hpos (hv₂_range x₀ hx₀).2 h12
        nlinarith
  exact sublinearInfty_comparison hΩ_open hΩ_bdd hlam hell₁ (lt_of_le_of_lt h12 hell₂)
    hv₂_cont hv₁_cont hv₂_sub₁ hv₁_sup (fun x hx ↦ (hv₂_range x hx).1) hv₁_pos hbdry

/-- Pointwise infimum $\hat{v}(x) = \inf_{\ell \in (0, 1)} v_\ell(x)$ on $\overline{\Omega}$
(extended by $0$ outside $\overline{\Omega}$). -/
def maximalInftyEigenfunction (Ω : Set E) (v : ℝ → E → ℝ) (x : E) : ℝ :=
  Set.indicator (closure Ω) (fun y ↦ ⨅ ell : Ioo (0 : ℝ) 1, v ell.val y) x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `maximalInftyEigenfunction`. -/
theorem maximalInftyEigenfunction_def (Ω : Set E) (v : ℝ → E → ℝ) (x : E) :
    maximalInftyEigenfunction Ω v x =
      Set.indicator (closure Ω) (fun y ↦ ⨅ ell : Ioo (0 : ℝ) 1, v ell.val y) x := by
  rw [maximalInftyEigenfunction]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Evaluation of `maximalInftyEigenfunction` on $\overline{\Omega}$. -/
@[simp, grind =]
theorem maximalInftyEigenfunction_of_mem_closure {Ω : Set E} {v : ℝ → E → ℝ} {x : E}
    (hx : x ∈ closure Ω) :
    maximalInftyEigenfunction Ω v x = ⨅ ell : Ioo (0 : ℝ) 1, v ell.val x := by
  rw [maximalInftyEigenfunction_def, Set.indicator_of_mem hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Evaluation of `maximalInftyEigenfunction` outside $\overline{\Omega}$. -/
@[simp, grind =]
theorem maximalInftyEigenfunction_of_notMem_closure {Ω : Set E} {v : ℝ → E → ℝ} {x : E}
    (hx : x ∉ closure Ω) :
    maximalInftyEigenfunction Ω v x = 0 := by
  rw [maximalInftyEigenfunction_def, Set.indicator_of_notMem hx]

private lemma tendsto_rpow_of_eventually_nonneg_of_tendsto_one {r : ℕ → ℝ} {e : ℕ → ℝ} {r₀ : ℝ}
    (hr_nonneg : ∀ᶠ n in atTop, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 r₀))
    (he : Tendsto e atTop (𝓝 (1 : ℝ))) :
    Tendsto (fun n ↦ (r n) ^ (e n)) atTop (𝓝 r₀) := by
  rcases eq_or_lt_of_le (ge_of_tendsto hr hr_nonneg) with rfl | hr₀_pos
  · have hhalf : Tendsto (fun n ↦ (r n) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hr
    refine squeeze_zero' (hr_nonneg.mono fun n hn ↦ Real.rpow_nonneg hn _) ?_ hhalf
    filter_upwards [hr_nonneg, hr.eventually (Iio_mem_nhds zero_lt_one),
      he.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn hr1 he12
    rcases eq_or_lt_of_le hn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hr1.le he12.le
  · simpa [Real.rpow_one] using hr.rpow he (Or.inl hr₀_pos.ne')

private lemma continuousAt_grad_and_neg_infinityLaplacian {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    ContinuousAt (∇ φ) x₀ ∧ ContinuousAt (fun y ↦ -infinityLaplacian φ y) x₀ := by
  have hgrad_cd : ContDiffAt ℝ 1 (∇ φ) x₀ :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x₀
      (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hgrad_cont : ContinuousAt (∇ φ) x₀ := hgrad_cd.continuousAt
  have hhess_cont : ContinuousAt (hessianOperator φ) x₀ :=
    (hgrad_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.congr
      (.of_forall fun y ↦ fderiv_gradient φ y)
  have heq : (fun y ↦ -infinityLaplacian φ y) = fun y ↦ -⟪hessianOperator φ y (∇ φ y), ∇ φ y⟫_ℝ :=
    funext fun y ↦ by rw [infinityLaplacian_def]
  exact ⟨hgrad_cont, heq ▸ ((hhess_cont.clm_apply hgrad_cont).inner (𝕜 := ℝ) hgrad_cont).neg⟩

/-- Uniform convergence $v_\ell \to \hat{v}$ on $\overline{\Omega}$ as $\ell \nearrow 1$. -/
theorem tendstoUniformlyOn_maximalInftyEigenfunction {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam) {v : ℝ → E → ℝ}
    (hv_cont : ∀ ell ∈ Ioo (0 : ℝ) 1, ContinuousOn (v ell) (closure Ω))
    (hv_pos : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, 0 < v ell x)
    (hv_le1 : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, v ell x ≤ 1)
    (hv_bdry : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ frontier Ω, v ell x = 0)
    (hv_sol : ∀ ell ∈ Ioo (0 : ℝ) 1, IsSublinearInftySolOn Ω lam ell (v ell)) :
    TendstoUniformlyOn v (maximalInftyEigenfunction Ω v) (𝓝[<] (1 : ℝ)) (closure Ω) := by
  have hanti : ∀ ⦃e₁ e₂ : ℝ⦄, e₁ ∈ Ioo (0 : ℝ) 1 → e₂ ∈ Ioo (0 : ℝ) 1 → e₁ ≤ e₂ →
      ∀ x ∈ closure Ω, v e₂ x ≤ v e₁ x := fun e₁ e₂ he₁ he₂ h12 ↦
    antitoneOn_sublinearInfty_sol hΩ_open hΩ_bdd hlam he₁.1 h12 he₂.2
      (hv_cont e₁ he₁) (hv_cont e₂ he₂) (hv_pos e₁ he₁)
      (fun x hx ↦ ⟨(hv_pos e₂ he₂ x hx).le, hv_le1 e₂ he₂ x hx⟩)
      (fun x hx ↦ by rw [hv_bdry e₂ he₂ x hx, hv_bdry e₁ he₁ x hx])
      (isSublinearInftySolOn_iff.mp (hv_sol e₁ he₁)).2
      (isSublinearInftySolOn_iff.mp (hv_sol e₂ he₂)).1
  have hlip : ∀ ell ∈ Ioo (0 : ℝ) 1, LipschitzOnWith (Real.toNNReal lam) (v ell) (closure Ω) :=
    fun ell hell ↦ lipschitzOnWith_of_isSublinearInftySubsolOn hΩ_open hΩ_bdd hlam.le hell.1.le
      (hv_cont ell hell) (fun x hx ↦ ⟨(hv_pos ell hell x hx).le, hv_le1 ell hell x hx⟩)
      (fun x hx ↦ (hv_bdry ell hell x hx).le) (isSublinearInftySolOn_iff.mp (hv_sol ell hell)).1
  have hv_cl0 : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closure Ω, 0 ≤ v ell x := fun ell hell ↦
    nonneg_closure_of_nonneg_open (hv_cont ell hell) fun x hx ↦ (hv_pos ell hell x hx).le
  have hpt : ∀ x ∈ closure Ω,
      Tendsto (fun ell ↦ v ell x) (𝓝[<] (1 : ℝ)) (𝓝 (maximalInftyEigenfunction Ω v x)) := by
    intro x hx; rw [maximalInftyEigenfunction_of_mem_closure hx, Metric.tendsto_nhds]; intro ε hε
    have hbdd : BddBelow (range fun ell : Ioo (0 : ℝ) 1 ↦ v ell.val x) :=
      ⟨0, by rintro _ ⟨ell, rfl⟩; exact hv_cl0 ell.val ell.property x hx⟩
    have hne : (range fun ell : Ioo (0 : ℝ) 1 ↦ v ell.val x).Nonempty :=
      ⟨v (1 / 2) x, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩⟩
    obtain ⟨_, ⟨⟨e₀, he₀⟩, rfl⟩, he₀_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (⨅ ell : Ioo (0 : ℝ) 1, v ell.val x) hε)
    filter_upwards [Ioo_mem_nhdsLT he₀.2] with e ⟨he_gt, he_lt⟩
    have he_mem : e ∈ Ioo (0 : ℝ) 1 := ⟨he₀.1.trans he_gt, he_lt⟩
    have hge : (⨅ ell : Ioo (0 : ℝ) 1, v ell.val x) ≤ v e x := ciInf_le hbdd ⟨e, he_mem⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [hanti he₀ he_mem he_gt.le x hx]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set δ : ℝ := ε / (3 * lam); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hΩ_bdd.isCompact_closure.elim_finite_subcover_image
    (c := fun y : E ↦ ball y δ) (fun _ _ ↦ isOpen_ball)
    (fun y hy ↦ mem_biUnion hy (mem_ball_self hδ))
  have hev_F : ∀ᶠ ell in 𝓝[<] (1 : ℝ),
      ell ∈ Ioo (0 : ℝ) 1 ∧ ∀ y ∈ F, dist (maximalInftyEigenfunction Ω v y) (v ell y) < ε / 3 :=
    Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT zero_lt_one, hF_fin.eventually_all.mpr fun y hy ↦
      (Metric.tendsto_nhds.mp (hpt y (hF_sub hy)) (ε / 3) (by linarith)).mono fun _ h ↦ by
        rwa [dist_comm]⟩
  filter_upwards [hev_F] with ell ⟨hell, hF_close⟩ x hx
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF_cov hx)
  have hlip_v : dist (v ell x) (v ell y) ≤ lam * dist x y := by
    simpa [Real.coe_toNNReal lam hlam.le] using (hlip ell hell).dist_le_mul x hx y (hF_sub hyF)
  have hlip_hat : dist (maximalInftyEigenfunction Ω v x) (maximalInftyEigenfunction Ω v y) ≤
      lam * dist x y := by
    refine le_of_tendsto (Tendsto.dist (hpt x hx) (hpt y (hF_sub hyF))) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with e he
    simpa [Real.coe_toNNReal lam hlam.le] using (hlip e he).dist_le_mul x hx y (hF_sub hyF)
  have hlamδ : lam * dist x y < ε / 3 := (mul_lt_mul_of_pos_left (mem_ball.mp hxy) hlam).trans_eq
    (by dsimp only [δ]; field_simp [hlam.ne'])
  have htri := dist_triangle4 (maximalInftyEigenfunction Ω v x) (maximalInftyEigenfunction Ω v y)
    (v ell y) (v ell x)
  rw [dist_comm (v ell y) (v ell x)] at htri; linarith [hF_close y hyF]

/-- The maximal $\infty$-eigenfunction limit is $\lambda$-Lipschitz on $\overline{\Omega}$. -/
theorem lipschitzOnWith_maximalInftyEigenfunction {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam) {v : ℝ → E → ℝ}
    (hv_cont : ∀ ell ∈ Ioo (0 : ℝ) 1, ContinuousOn (v ell) (closure Ω))
    (hv_pos : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, 0 < v ell x)
    (hv_le1 : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, v ell x ≤ 1)
    (hv_bdry : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ frontier Ω, v ell x = 0)
    (hv_sol : ∀ ell ∈ Ioo (0 : ℝ) 1, IsSublinearInftySolOn Ω lam ell (v ell)) :
    LipschitzOnWith (Real.toNNReal lam) (maximalInftyEigenfunction Ω v) (closure Ω) := by
  have hunif := tendstoUniformlyOn_maximalInftyEigenfunction hΩ_open hΩ_bdd hlam hv_cont hv_pos
    hv_le1 hv_bdry hv_sol
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  refine le_of_tendsto (Tendsto.dist (hunif.tendsto_at hx) (hunif.tendsto_at hy)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ell hell
  exact (lipschitzOnWith_of_isSublinearInftySubsolOn hΩ_open hΩ_bdd hlam.le hell.1.le
    (hv_cont ell hell) (fun z hz ↦ ⟨(hv_pos ell hell z hz).le, hv_le1 ell hell z hz⟩)
    (fun z hz ↦ (hv_bdry ell hell z hz).le)
    (isSublinearInftySolOn_iff.mp (hv_sol ell hell)).1).dist_le_mul x hx y hy

/-- Viscosity stability as $\ell \nearrow 1$: `maximalInftyEigenfunction Ω v` solves the
$\ell = 1$ $\infty$-eigenvalue equation with $0 \le \hat{v} \le 1$ on $\Omega$ and
$\hat{v} = 0$ on $\partial\Omega$. -/
theorem isInftyEigenSolOn_maximalInftyEigenfunction {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) {lam : ℝ} (hlam : 0 < lam) {v : ℝ → E → ℝ}
    (hv_cont : ∀ ell ∈ Ioo (0 : ℝ) 1, ContinuousOn (v ell) (closure Ω))
    (hv_pos : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, 0 < v ell x)
    (hv_le1 : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, v ell x ≤ 1)
    (hv_bdry : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ frontier Ω, v ell x = 0)
    (hv_sol : ∀ ell ∈ Ioo (0 : ℝ) 1, IsSublinearInftySolOn Ω lam ell (v ell)) :
    IsInftyEigenSolOn Ω lam (maximalInftyEigenfunction Ω v) ∧
      ContinuousOn (maximalInftyEigenfunction Ω v) (closure Ω) ∧
      (∀ x ∈ Ω, 0 ≤ maximalInftyEigenfunction Ω v x ∧ maximalInftyEigenfunction Ω v x ≤ 1) ∧
      (∀ x ∈ frontier Ω, maximalInftyEigenfunction Ω v x = 0) := by
  have hunif := tendstoUniformlyOn_maximalInftyEigenfunction hΩ_open hΩ_bdd hlam hv_cont hv_pos
    hv_le1 hv_bdry hv_sol
  have hcont : ContinuousOn (maximalInftyEigenfunction Ω v) (closure Ω) :=
    (lipschitzOnWith_maximalInftyEigenfunction hΩ_open hΩ_bdd hlam hv_cont hv_pos hv_le1 hv_bdry
      hv_sol).continuousOn
  have hrange : ∀ x ∈ Ω,
      0 ≤ maximalInftyEigenfunction Ω v x ∧ maximalInftyEigenfunction Ω v x ≤ 1 := fun x hx ↦
    ⟨ge_of_tendsto (hunif.tendsto_at (subset_closure hx))
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with e he; exact (hv_pos e he x hx).le),
     le_of_tendsto (hunif.tendsto_at (subset_closure hx))
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with e he; exact hv_le1 e he x hx)⟩
  have hbdry : ∀ x ∈ frontier Ω, maximalInftyEigenfunction Ω v x = 0 := fun x hx ↦
    tendsto_nhds_unique (hunif.tendsto_at hx.1) (tendsto_const_nhds.congr'
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with e he; exact (hv_bdry e he x hx).symm))
  set e : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have he_mem : ∀ k, e k ∈ Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [e]; linarith,
     by dsimp only [e]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
  have he_lim : Tendsto e atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, .of_forall fun k ↦ (he_mem k).2⟩
    simpa [e] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0))
  have hunif_seq : TendstoUniformlyOn (fun k ↦ v (e k)) (maximalInftyEigenfunction Ω v) atTop Ω :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      he_lim.eventually (Metric.tendstoUniformlyOn_iff.mp (hunif.mono subset_closure) ε hε)
  have hloc_unif := hunif_seq.tendstoLocallyUniformlyOn
  have hrpow_lim_of : ∀ {x₀ : E} {xs : ℕ → E} {r : ℝ}, x₀ ∈ Ω → Tendsto xs atTop (𝓝 x₀) →
      maximalInftyEigenfunction Ω v x₀ = r →
      Tendsto (fun k ↦ (v (e k) (xs k)) ^ (e k)) atTop (𝓝 r) := fun {x₀ xs r} hx₀ hxs hr ↦ by
    have hval : Tendsto (fun k ↦ v (e k) (xs k)) atTop (𝓝 r) := by
      rw [← hr, Metric.tendsto_nhds]; intro ε hε
      have hcont_at := (hcont x₀ (subset_closure hx₀)).continuousAt
        (Filter.mem_of_superset (hΩ_open.mem_nhds hx₀) subset_closure)
      filter_upwards [hxs.eventually (hΩ_open.mem_nhds hx₀),
        Metric.tendstoUniformlyOn_iff.mp hunif_seq (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (hcont_at.tendsto.comp hxs) (ε / 2) (half_pos hε)]
        with k hxsΩ hunif_k hcont_k
      have h1 := hunif_k (xs k) hxsΩ; rw [dist_comm] at h1
      dsimp only [Function.comp_apply] at hcont_k
      linarith [dist_triangle (v (e k) (xs k)) (maximalInftyEigenfunction Ω v (xs k))
        (maximalInftyEigenfunction Ω v x₀)]
    exact tendsto_rpow_of_eventually_nonneg_of_tendsto_one
      ((hxs.eventually (hΩ_open.mem_nhds hx₀)).mono fun k hk ↦ (hv_pos (e k) (he_mem k) _ hk).le)
      hval (tendsto_nhdsWithin_iff.mp he_lim).1
  have hsub_hat : IsInftyEigenSubsolOn Ω lam (maximalInftyEigenfunction Ω v) := by
    rw [isInftyEigenSubsolOn_def, isSublinearInftySubsolOn_iff_strict]; intro x₀ hx₀ φ hφ ht
    obtain ⟨N, xs, hxs_lim, hxs_ev⟩ := exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn
      hΩ_open (fun k ↦ (hv_cont (e k) (he_mem k)).mono subset_closure) hloc_unif
      ((hφ.eventually (by norm_num)).mono fun _ h ↦ h.continuousAt) ht
    have h_ev : ∀ᶠ k in atTop, -infinityLaplacian φ (xs k) ≤ 0 ∨
        ‖∇ φ (xs k)‖ - lam * (v (e k) (xs k)) ^ (e k) ≤ 0 := by
      filter_upwards [eventually_ge_atTop N,
        hxs_lim.eventually (hφ.eventually (by norm_num))] with k hk hcd
      have hres := isSublinearInftySubsolOn_iff.mp
        (isSublinearInftySolOn_iff.mp (hv_sol (e k) (he_mem k))).1 (xs k)
        (hxs_ev k hk).1 (fun y ↦ φ y + (v (e k) (xs k) - φ (xs k)))
        (hcd.add contDiffAt_const) (hxs_ev k hk).2
      simpa only [infinityLaplacian_add_const, gradient, fderiv_add_const, add_sub_cancel]
        using hres
    obtain ⟨hgrad_cont, hinf_cont⟩ := continuousAt_grad_and_neg_infinityLaplacian hφ
    by_cases h1 : ∀ᶠ k in atTop, ¬ (-infinityLaplacian φ (xs k) ≤ 0)
    · right
      have hrpow := hrpow_lim_of hx₀ hxs_lim (strictTouchesFromAboveOn_iff.mp ht).2.1
      simpa only [Real.rpow_one] using le_of_tendsto
        ((hgrad_cont.norm.tendsto.comp hxs_lim).sub (tendsto_const_nhds.mul hrpow))
        (by filter_upwards [h_ev, h1] with k hk hnot; exact hk.resolve_left hnot)
    · exact Or.inl (le_of_tendsto_of_frequently (hinf_cont.tendsto.comp hxs_lim)
        ((Filter.not_eventually.mp h1).mono fun _ hk ↦ not_not.mp hk))
  have hsup_hat : IsInftyEigenSupersolOn Ω lam (maximalInftyEigenfunction Ω v) := by
    rw [isInftyEigenSupersolOn_def, isSublinearInftySupersolOn_iff_strict]; intro x₀ hx₀ φ hφ ht
    obtain ⟨N, xs, hxs_lim, hxs_ev⟩ := exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn
      hΩ_open (fun k ↦ (hv_cont (e k) (he_mem k)).mono subset_closure) hloc_unif
      ((hφ.eventually (by norm_num)).mono fun _ h ↦ h.continuousAt) ht
    have h_ev : ∀ᶠ k in atTop, 0 ≤ -infinityLaplacian φ (xs k) ∧
        0 ≤ ‖∇ φ (xs k)‖ - lam * (v (e k) (xs k)) ^ (e k) := by
      filter_upwards [eventually_ge_atTop N,
        hxs_lim.eventually (hφ.eventually (by norm_num))] with k hk hcd
      have hres := isSublinearInftySupersolOn_iff.mp
        (isSublinearInftySolOn_iff.mp (hv_sol (e k) (he_mem k))).2 (xs k)
        (hxs_ev k hk).1 (fun y ↦ φ y + (v (e k) (xs k) - φ (xs k)))
        (hcd.add contDiffAt_const) (hxs_ev k hk).2
      simpa only [infinityLaplacian_add_const, gradient, fderiv_add_const, add_sub_cancel]
        using hres
    obtain ⟨hgrad_cont, hinf_cont⟩ := continuousAt_grad_and_neg_infinityLaplacian hφ
    have hrpow := hrpow_lim_of hx₀ hxs_lim (strictTouchesFromBelowOn_iff.mp ht).2.1
    exact ⟨ge_of_tendsto (hinf_cont.tendsto.comp hxs_lim) (h_ev.mono fun _ h ↦ h.1), by
      simpa only [Real.rpow_one] using ge_of_tendsto
        ((hgrad_cont.norm.tendsto.comp hxs_lim).sub (tendsto_const_nhds.mul hrpow))
        (h_ev.mono fun _ h ↦ h.2)⟩
  exact ⟨isInftyEigenSolOn_iff.mpr ⟨hsub_hat, hsup_hat⟩, hcont, hrange, hbdry⟩

/-- Maximality of `maximalInftyEigenfunction` over all normalized $\ell = 1$ subsolutions. -/
theorem le_maximalInftyEigenfunction {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {lam : ℝ} (hlam : 0 < lam) {v : ℝ → E → ℝ} {u : E → ℝ}
    (hv_cont : ∀ ell ∈ Ioo (0 : ℝ) 1, ContinuousOn (v ell) (closure Ω))
    (hv_pos : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, 0 < v ell x)
    (hv_bdry : ∀ ell ∈ Ioo (0 : ℝ) 1, ∀ x ∈ frontier Ω, 0 ≤ v ell x)
    (hv_sup : ∀ ell ∈ Ioo (0 : ℝ) 1, IsSublinearInftySupersolOn Ω lam ell (v ell))
    (hu_cont : ContinuousOn u (closure Ω)) (hu_le1 : ∀ x ∈ Ω, u x ≤ 1)
    (hu_bdry : ∀ x ∈ frontier Ω, u x ≤ 0) (hu_sub : IsInftyEigenSubsolOn Ω lam u) :
    ∀ x ∈ closure Ω, u x ≤ maximalInftyEigenfunction Ω v x := fun x hx ↦ by
  rw [maximalInftyEigenfunction_of_mem_closure hx]
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact le_ciInf fun ell ↦ le_of_isInftyEigenSubsolOn hΩ_open hΩ_bdd hlam ell.property.1
      ell.property.2 hu_cont
    (hv_cont ell.val ell.property) hu_le1 hu_bdry hu_sub (hv_pos ell.val ell.property)
        (hv_bdry ell.val ell.property)
    (hv_sup ell.val ell.property) x hx

/-- Uniqueness of any maximal normalized $\infty$-eigenfunction on $\overline{\Omega}$. -/
theorem maximalInftyEigenfunction_unique {Ω : Set E} {lam : ℝ} {v₁ v₂ : E → ℝ}
    (hv₁ : ContinuousOn v₁ (closure Ω) ∧ (∀ x ∈ Ω, v₁ x ≤ 1) ∧ (∀ x ∈ frontier Ω, v₁ x ≤ 0) ∧
      IsInftyEigenSubsolOn Ω lam v₁)
    (hv₂ : ContinuousOn v₂ (closure Ω) ∧ (∀ x ∈ Ω, v₂ x ≤ 1) ∧ (∀ x ∈ frontier Ω, v₂ x ≤ 0) ∧
      IsInftyEigenSubsolOn Ω lam v₂)
    (hmax₁ : ∀ u : E → ℝ, ContinuousOn u (closure Ω) → (∀ x ∈ Ω, u x ≤ 1) →
      (∀ x ∈ frontier Ω, u x ≤ 0) → IsInftyEigenSubsolOn Ω lam u →
      ∀ x ∈ closure Ω, u x ≤ v₁ x)
    (hmax₂ : ∀ u : E → ℝ, ContinuousOn u (closure Ω) → (∀ x ∈ Ω, u x ≤ 1) →
      (∀ x ∈ frontier Ω, u x ≤ 0) → IsInftyEigenSubsolOn Ω lam u →
      ∀ x ∈ closure Ω, u x ≤ v₂ x) :
    ∀ x ∈ closure Ω, v₁ x = v₂ x := fun x hx ↦
  le_antisymm (hmax₂ v₁ hv₁.1 hv₁.2.1 hv₁.2.2.1 hv₁.2.2.2 x hx)
    (hmax₁ v₂ hv₂.1 hv₂.2.1 hv₂.2.2.1 hv₂.2.2.2 x hx)

end MaximalEigenfunction

/-! ### Section 2: Exact Boundary-Distance Solutions, Unit-Ball Cone, and Sharpness Witnesses -/

section DistanceFunctionSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma iteratedDeriv_two_nonneg_of_nonneg_nhdsLT {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0) (hd1 : deriv g 0 = 0) (hnonneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 ≤ g s) :
    0 ≤ iteratedDeriv 2 g 0 := by
  have hd2_at : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      |>.differentiableAt one_ne_zero).hasDerivAt
  by_contra hneg; push Not at hneg
  have hslope : Tendsto (fun s : ℝ ↦ (s - 0)⁻¹ * (deriv g s - deriv g 0)) (𝓝[<] 0)
      (𝓝 (iteratedDeriv 2 g 0)) := ((hasDerivAt_iff_tendsto_slope.mp hd2_at).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun s hs ↦ ne_of_lt hs)).congr fun s ↦ by
    simp [slope_def_module, smul_eq_mul]
  have hderiv_pos : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < deriv g s := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with s hs hs0
    rw [hd1, sub_zero, sub_zero, inv_mul_eq_div, div_lt_iff_of_neg hs0] at hs
    linarith [mul_pos_of_neg_of_neg hneg hs0]
  have hg_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s :=
    (hg.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (hg_diff.and (eventually_nhdsWithin_iff.mp (hnonneg.and hderiv_pos)))
  set a : ℝ := -(δ / 2); have ha_neg : a < 0 := by dsimp [a]; linarith
  have hdist_lt : ∀ t : ℝ, a ≤ t → t ≤ 0 → dist t 0 < δ := fun t ht1 ht2 ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos ht2]; dsimp [a] at ht1; linarith
  obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope g ha_neg
    (fun t ht ↦ (hδ_prop (hdist_lt t ht.1 ht.2)).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hδ_prop (hdist_lt t ht.1.le ht.2.le)).1.differentiableWithinAt)
  have hc_pos := ((hδ_prop (hdist_lt c hc.1.le hc.2.le)).2 hc.2).2
  have ha_ge0 := ((hδ_prop (hdist_lt a le_rfl ha_neg.le)).2 ha_neg).1
  linarith [div_nonpos_of_nonpos_of_nonneg (show g 0 - g a ≤ 0 by linarith [hg0])
    (show 0 ≤ 0 - a by linarith)]

omit [FiniteDimensional ℝ E] in
private lemma boundaryDist_add_smul_eq {Ω : Set E} {x₀ y₀ : E} (hy₀ : y₀ ∈ Ωᶜ)
    (hdist : dist x₀ y₀ = Metric.boundaryDist Ω x₀) (hpos : 0 < Metric.boundaryDist Ω x₀)
    {s : ℝ} (hs0 : -Metric.boundaryDist Ω x₀ ≤ s) (hs1 : s ≤ 0) :
    Metric.boundaryDist Ω (x₀ + s • ((Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀))) =
      Metric.boundaryDist Ω x₀ + s := by
  set d := Metric.boundaryDist Ω x₀; set e := d⁻¹ • (x₀ - y₀)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← dist_eq_norm, hdist,
      inv_mul_cancel₀ hpos.ne']
  have hle : Metric.boundaryDist Ω (x₀ + s • e) ≤ d + s := by
    calc Metric.boundaryDist Ω (x₀ + s • e) ≤ dist (x₀ + s • e) y₀ :=
          Metric.boundaryDist_le_dist_of_notMem hy₀
      _ = ‖(d + s) • e‖ := by rw [dist_eq_norm, show x₀ + s • e - y₀ = (d + s) • e by
          rw [add_sub_right_comm, show x₀ - y₀ = d • e by
            simp [e, smul_smul, mul_inv_cancel₀ hpos.ne'], ← add_smul]]
      _ = d + s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), he_norm, mul_one]
  have hge : d + s ≤ Metric.boundaryDist Ω (x₀ + s • e) := by
    have hlip := (Metric.lipschitzWith_one_boundaryDist Ω).dist_le_mul x₀ (x₀ + s • e)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      show x₀ - (x₀ + s • e) = (-s) • e by module, norm_smul,
      Real.norm_of_nonneg (by linarith), he_norm, mul_one] at hlip
    linarith [(abs_le.mp hlip).2]
  exact le_antisymm hle hge

/-- Exact boundary-distance solution when `ridgeSet Ω ⊆ maxDistSet Ω`: for every $\ell \ge 0$,
$R(\Omega)^{-1} \delta_\Omega$ solves $\min\{-\Delta_\infty v, \|\nabla v\| - \lambda_{1,\infty}
v^\ell\} = 0$ on $\Omega$. -/
theorem boundaryDist_div_inradius_isSublinearInftySolOn [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω)
    (hridge : ridgeSet Ω ⊆ maxDistSet Ω) {ell : ℝ} (hell : 0 ≤ ell) :
    IsSublinearInftySolOn Ω (infinityFirstEigenvalue Ω) ell
      (fun x ↦ infinityFirstEigenvalue Ω * Metric.boundaryDist Ω x) := by
  set R : ℝ := domainInradius Ω; have hR_pos : 0 < R := domainInradius_pos hΩ_open hΩ_ne hΩ_bdd
  set lam : ℝ := infinityFirstEigenvalue Ω
  have hlam_eq : lam = R⁻¹ := infinityFirstEigenvalue_def Ω
  have hlam_pos : 0 < lam := infinityFirstEigenvalue_pos hΩ_open hΩ_ne hΩ_bdd
  set v : E → ℝ := fun x ↦ lam * Metric.boundaryDist Ω x
  have hcompl_ne : Ωᶜ.Nonempty := by
    obtain ⟨M, hM⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hΩ_bdd
    obtain ⟨w, hw⟩ := exists_ne (0 : E); have hwn := norm_pos_iff.mpr hw
    refine ⟨((max M 0 + 1) / ‖w‖) • w, fun hx ↦ ?_⟩
    have hm := mem_closedBall_zero_iff.mp (hM hx)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwn.ne'] at hm
    linarith [le_max_left M 0]
  have hnearest : ∀ x₀ ∈ Ω, ∃ y₀ ∈ Ωᶜ, dist x₀ y₀ = Metric.boundaryDist Ω x₀ ∧
      0 < Metric.boundaryDist Ω x₀ ∧
      ‖(Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)‖ = 1 ∧
      HasFDerivAt (fun x ↦ ‖x - y₀‖) (innerSL ℝ ((Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀))) x₀ := by
    intro x₀ hx₀
    obtain ⟨y₀, hy₀, hdist_raw⟩ := hΩ_open.isClosed_compl.exists_infDist_eq_dist hcompl_ne x₀
    have hdist : dist x₀ y₀ = Metric.boundaryDist Ω x₀ := by rw [Metric.boundaryDist_def, hdist_raw]
    have hd_pos := Metric.boundaryDist_pos_of_isOpen hΩ_open hcompl_ne hx₀
    have hne : x₀ ≠ y₀ := fun h ↦ hy₀ (h ▸ hx₀)
    refine ⟨y₀, hy₀, hdist, hd_pos, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, hdist,
        inv_mul_cancel₀ hd_pos.ne'], ?_⟩
    have h1 := (hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne)).comp x₀
      ((hasFDerivAt_id x₀).sub_const y₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [← dist_eq_norm, hdist])
  have hray_hess : ∀ {x₀ y₀ : E} {φ : E → ℝ} (s : ℝ), x₀ ∈ Ω → y₀ ∈ Ωᶜ →
      dist x₀ y₀ = Metric.boundaryDist Ω x₀ → 0 < Metric.boundaryDist Ω x₀ →
      ‖(Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)‖ = 1 → ContDiffAt ℝ 2 φ x₀ →
      ∇ φ x₀ = lam • ((Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)) → φ x₀ = v x₀ →
      (∀ᶠ y in 𝓝 x₀, 0 ≤ s * (φ y - v y)) →
      0 ≤ s * ⟪hessianOperator φ x₀ ((Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)),
        (Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)⟫_ℝ := by
    intro x₀ y₀ φ s hx₀ hy₀ hdist hd_pos he_norm hφ hφ_grad hφ_eq htouch
    set e : E := (Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)
    set g : ℝ → ℝ := fun t ↦ s * (φ (x₀ + t • e) - (v x₀ + lam * t))
    have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ φ (x₀ + t • e)) 0 :=
      (show ContDiffAt ℝ 2 φ (x₀ + (0 : ℝ) • e) by simpa using hφ).comp 0
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hline_d1 : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • e)) lam 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • e) e 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x₀
      have hc := (show HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • e) by
        simpa using (hφ.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt 0 hline
      rwa [show fderiv ℝ φ x₀ e = lam by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, hφ_grad,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]] at hc
    have hlin_d1 : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ v x₀ + lam * r) lam t := fun t ↦ by
      have h1 := ((hasDerivAt_id' t).const_mul lam).const_add (v x₀); rwa [mul_one] at h1
    have hg_nonneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ g t := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • e) 0 := by fun_prop
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hd_pos),
        (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using htouch)]
        with t ⟨ht1, ht2⟩ ht_ge
      have hv_val : v (x₀ + t • e) = v x₀ + lam * t := by
        dsimp only [v]; rw [boundaryDist_add_smul_eq hy₀ hdist hd_pos ht1.le ht2.le]; ring
      simpa only [g, hv_val] using ht_ge
    have hg_cd : ContDiffAt ℝ 2 g 0 := contDiffAt_const.mul
      (hline_cd.sub (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
    have hd2_ge := iteratedDeriv_two_nonneg_of_nonneg_nhdsLT hg_cd (by simp [g, hφ_eq])
      ((show s * (lam - lam) = 0 by ring) ▸ (hline_d1.sub (hlin_d1 0)).const_mul s |>.deriv)
      hg_nonneg
    have h1 : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ s * (deriv (fun r ↦ φ (x₀ + r • e)) t - lam) :=
      ((hline_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)).mono
        fun t ht ↦ ((ht.hasDerivAt.sub (hlin_d1 t)).const_mul s).deriv
    have h2 := iteratedDeriv_two_line_eq_inner_hessianOperator hφ e
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2 hd2_ge
    rwa [h1.deriv_eq, deriv_const_mul_field, deriv_sub_const, h2] at hd2_ge
  rw [isSublinearInftySolOn_iff, isSublinearInftySubsolOn_iff, isSublinearInftySupersolOn_iff]
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ φ hφ ht
    rw [touchesFromAboveOn_iff, hΩ_open.nhdsWithin_eq hx₀] at ht
    by_cases hmax : x₀ ∈ maxDistSet Ω
    · right
      have hv_eq1 : φ x₀ = 1 := by
        rw [← ht.2.1]; dsimp only [v]
        rw [(mem_maxDistSet_iff.mp hmax).2, hlam_eq, inv_mul_cancel₀ hR_pos.ne']
      rw [hv_eq1, Real.one_rpow, mul_one]
      have hgrad_le : ‖∇ φ x₀‖ ≤ lam := by
        by_cases hg0 : ∇ φ x₀ = 0
        · rw [hg0, norm_zero]; exact hlam_pos.le
        · set w : E := ‖∇ φ x₀‖⁻¹ • ∇ φ x₀
          have hw_norm : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
          have hγ : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • (-w))) (-‖∇ φ x₀‖) 0 := by
            have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (-w)) (-w) 0 := by
              simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (-w)).const_add x₀
            have hc := (show HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • (-w)) by
              simpa using (hφ.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt 0 hline
            rwa [show fderiv ℝ φ x₀ (-w) = -‖∇ φ x₀‖ by
              rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, inner_neg_right]
              simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
                inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hg0)]] at hc
          have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, -lam ≤ t⁻¹ * (φ (x₀ + t • (-w)) - φ x₀) := by
            have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • (-w)) 0 := by fun_prop
            filter_upwards [self_mem_nhdsWithin,
              (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
                (by simpa using ht.2.2)] with t ht0 htouch
            have hlip := (Metric.lipschitzWith_one_boundaryDist Ω).dist_le_mul x₀ (x₀ + t • (-w))
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
              show x₀ - (x₀ + t • (-w)) = t • w by module, norm_smul,
              Real.norm_of_nonneg ht0.le, hw_norm, mul_one] at hlip
            have hv_ge : v x₀ - lam * t ≤ v (x₀ + t • (-w)) := by
              dsimp only [v]; nlinarith [(abs_le.mp hlip).2, hlam_pos]
            exact (show t⁻¹ * (-lam * t) = -lam by field_simp [ht0.ne']) ▸
              mul_le_mul_of_nonneg_left (show -lam * t ≤ φ (x₀ + t • (-w)) - φ x₀ by
                linarith [ht.2.1]) (inv_nonneg.mpr ht0.le)
          linarith [ge_of_tendsto (by simpa [zero_add, zero_smul, add_zero, smul_eq_mul] using
            hγ.tendsto_slope_zero_right) hge]
      linarith
    · left
      have hdiff : DifferentiableAt ℝ (Metric.boundaryDist Ω) x₀ := by
        by_contra hnd; exact hmax (hridge (mem_ridgeSet_iff.mpr ⟨hx₀, hnd⟩))
      obtain ⟨y₀, hy₀, hdist, hd_pos, he_norm, hfd_norm⟩ := hnearest x₀ hx₀
      set e : E := (Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)
      have hmin_d : IsLocalMin (fun x ↦ ‖x - y₀‖ - Metric.boundaryDist Ω x) x₀ :=
        .of_forall fun x ↦ by
          have h1 : Metric.boundaryDist Ω x ≤ ‖x - y₀‖ :=
            dist_eq_norm x y₀ ▸ Metric.boundaryDist_le_dist_of_notMem hy₀
          have h2 : ‖x₀ - y₀‖ = Metric.boundaryDist Ω x₀ := by rw [← dist_eq_norm, hdist]
          linarith
      have hfd_d : fderiv ℝ (Metric.boundaryDist Ω) x₀ = innerSL ℝ e := by
        have h0 := hmin_d.fderiv_eq_zero
        rw [fderiv_fun_sub hfd_norm.differentiableAt hdiff, hfd_norm.fderiv, sub_eq_zero] at h0
        exact h0.symm
      have hfd_v : HasFDerivAt v (InnerProductSpace.toDual ℝ E (lam • e)) x₀ :=
        ((hdiff.hasFDerivAt.congr_fderiv hfd_d).const_mul lam).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
      have hφ_grad : ∇ φ x₀ = lam • e := by
        have h0 := (show IsLocalMin (fun x ↦ φ x - v x) x₀ from
          ht.2.2.mono fun _ hy ↦ by linarith [ht.2.1]).fderiv_eq_zero
        rw [fderiv_fun_sub (hφ.differentiableAt (by norm_num)) hfd_v.differentiableAt,
          sub_eq_zero] at h0
        simpa only [gradient, h0] using (hasGradientAt_iff_hasFDerivAt.mpr hfd_v).gradient
      have hhess := hray_hess 1 hx₀ hy₀ hdist hd_pos he_norm hφ hφ_grad ht.2.1.symm
        (ht.2.2.mono fun _ h ↦ by linarith)
      rw [infinityLaplacian_def, hφ_grad, map_smul, real_inner_smul_left, real_inner_smul_right]
      nlinarith [sq_nonneg lam]
  · intro x₀ hx₀ φ hφ ht
    rw [touchesFromBelowOn_iff, hΩ_open.nhdsWithin_eq hx₀] at ht
    obtain ⟨y₀, hy₀, hdist, hd_pos, he_norm, hfd_norm⟩ := hnearest x₀ hx₀
    set e : E := (Metric.boundaryDist Ω x₀)⁻¹ • (x₀ - y₀)
    have hfd_upper : HasFDerivAt (fun x ↦ lam * ‖x - y₀‖)
        (InnerProductSpace.toDual ℝ E (lam • e)) x₀ :=
      (hfd_norm.const_mul lam).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
    have hφ_grad : ∇ φ x₀ = lam • e := by
      have hmin : IsLocalMin (fun x ↦ lam * ‖x - y₀‖ - φ x) x₀ :=
        ht.2.2.mono fun y hy ↦ by
          have h1 : v y ≤ lam * ‖y - y₀‖ := mul_le_mul_of_nonneg_left
            (dist_eq_norm y y₀ ▸ Metric.boundaryDist_le_dist_of_notMem hy₀) hlam_pos.le
          have h2 : lam * ‖x₀ - y₀‖ = φ x₀ := by
            rw [← ht.2.1]; dsimp only [v]; rw [← dist_eq_norm, hdist]
          linarith
      have h0 := hmin.fderiv_eq_zero
      rw [fderiv_fun_sub hfd_upper.differentiableAt (hφ.differentiableAt (by norm_num)),
        hfd_upper.fderiv, sub_eq_zero] at h0
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        ((hφ.differentiableAt (by norm_num)).hasFDerivAt.congr_fderiv h0.symm)).gradient
    refine ⟨?_, ?_⟩
    · have hhess := hray_hess (-1) hx₀ hy₀ hdist hd_pos he_norm hφ hφ_grad ht.2.1.symm
        (ht.2.2.mono fun _ h ↦ by linarith)
      rw [infinityLaplacian_def, hφ_grad, map_smul, real_inner_smul_left, real_inner_smul_right]
      nlinarith [sq_nonneg lam]
    · have hv_le1 : φ x₀ ≤ 1 := by
        rw [← ht.2.1]; dsimp only [v]; rw [hlam_eq, inv_mul_le_iff₀ hR_pos, mul_one]
        exact boundaryDist_le_domainInradius hΩ_bdd hx₀
      have hpow : (φ x₀) ^ ell ≤ 1 := Real.rpow_le_one
        (by rw [← ht.2.1]; exact mul_nonneg hlam_pos.le (Metric.boundaryDist_nonneg Ω x₀))
        hv_le1 hell
      rw [hφ_grad, norm_smul, Real.norm_of_nonneg hlam_pos.le, he_norm, mul_one]; nlinarith

/-- Unit-ball cone witness: $x \mapsto 1 - \|x\|$ solves $\min\{-\Delta_\infty u,
\|\nabla u\| - u^\ell\} = 0$ on $B(0, 1)$ for every $\ell \ge 0$. -/
theorem cone_isSublinearInftySolOn_unitBall [Nontrivial E] {ell : ℝ} (hell : 0 ≤ ell) :
    IsSublinearInftySolOn (ball (0 : E) 1) 1 ell (fun x ↦ 1 - ‖x‖) := by
  have hsol := boundaryDist_div_inradius_isSublinearInftySolOn (E := E) (Ω := ball (0 : E) 1)
    isOpen_ball (nonempty_ball.mpr zero_lt_one) isBounded_ball
    ridgeSet_eq_maxDistSet_unitBall.subset hell
  rw [infinityFirstEigenvalue_unitBall, isSublinearInftySolOn_iff,
    isSublinearInftySubsolOn_iff, isSublinearInftySupersolOn_iff] at hsol
  rw [isSublinearInftySolOn_iff, isSublinearInftySubsolOn_iff, isSublinearInftySupersolOn_iff]
  have heq : ∀ x ∈ ball (0 : E) 1, 1 * Metric.boundaryDist (ball (0 : E) 1) x = 1 - ‖x‖ :=
    fun x hx ↦ by rw [one_mul, Metric.boundaryDist_unitBall (mem_ball_zero_iff.mp hx)]
  refine ⟨fun x₀ hx₀ φ hφ ht ↦ ?_, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  · rw [touchesFromAboveOn_iff] at ht
    exact hsol.1 x₀ hx₀ φ hφ (touchesFromAboveOn_iff.mpr
      ⟨ht.1, (heq x₀ hx₀).trans ht.2.1, by
        filter_upwards [self_mem_nhdsWithin, ht.2.2] with y hy hle; rwa [heq y hy]⟩)
  · rw [touchesFromBelowOn_iff] at ht
    exact hsol.2 x₀ hx₀ φ hφ (touchesFromBelowOn_iff.mpr
      ⟨ht.1, (heq x₀ hx₀).trans ht.2.1, by
        filter_upwards [self_mem_nhdsWithin, ht.2.2] with y hy hle; rwa [heq y hy]⟩)

/-- Sharpness witness: a positive constant $c > 0$ fails to be a viscosity supersolution on
$B(0, 1)$ for every $\lambda > 0$. -/
theorem not_isSublinearInftySupersolOn_const_pos {lam ell c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) :
    ¬ IsSublinearInftySupersolOn (ball (0 : E) 1) lam ell (fun _ ↦ c) := fun hsup ↦ by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hres := isSublinearInftySupersolOn_iff.mp hsup 0 h0 (fun _ ↦ c) contDiffAt_const
    (touchesFromBelowOn_iff.mpr ⟨h0, rfl, .of_forall fun _ ↦ le_rfl⟩)
  rw [show ∇ (fun _ : E ↦ c) 0 = 0 by simp [gradient, fderiv_const_apply], norm_zero,
    zero_sub] at hres
  linarith [mul_pos hlam (Real.rpow_pos_of_pos hc ell)]

/-- Sharpness witness: $u(x) = 1 - \|x\|^2$ fails to be a viscosity subsolution on $B(0, 1)$
when $0 \le \lambda < 1$ and $\ell \ge 0$. -/
theorem not_isSublinearInftySubsolOn_paraboloid [Nontrivial E] {lam ell : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hell : 0 ≤ ell) :
    ¬ IsSublinearInftySubsolOn (ball (0 : E) 1) lam ell (fun x ↦ 1 - ‖x‖ ^ 2) := fun hsub ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn := norm_pos_iff.mpr hv
  set x₀ : E := ((1 / 2 : ℝ) / ‖v‖) • v
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  have hx₀_mem : x₀ ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff, hx₀_norm]; norm_num
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; norm_num)
  set f : ℝ → ℝ := fun r ↦ 1 - r ^ 2
  have hf_d1 : ∀ r : ℝ, deriv f r = -2 * r := fun r ↦
    (show (0 : ℝ) - ((2 : ℕ) : ℝ) * r ^ (2 - 1) = -2 * r by push_cast; ring) ▸
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)) |>.deriv
  have hf_d2 : iteratedDeriv 2 f ‖x₀‖ = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun r ↦ -2 * r from funext hf_d1]
    exact (show (-2 : ℝ) * 1 = -2 by ring) ▸ ((hasDerivAt_id' ‖x₀‖).const_mul (-2)) |>.deriv
  obtain ⟨hcd, hgrad, hinf⟩ := radial_gradient_and_infinityLaplacian (y := (0 : E)) hx₀_ne
    ((by fun_prop : ContDiff ℝ ⊤ f).contDiffAt.of_le (by simp))
  have hfun : (fun x : E ↦ f ‖x - 0‖) = fun x : E ↦ 1 - ‖x‖ ^ 2 := funext fun x ↦ by simp [f]
  rw [hfun] at hcd hgrad hinf; rw [sub_zero] at hgrad hinf
  have hres := isSublinearInftySubsolOn_iff.mp hsub x₀ hx₀_mem (fun x ↦ 1 - ‖x‖ ^ 2) hcd
    (touchesFromAboveOn_iff.mpr ⟨hx₀_mem, rfl, .of_forall fun _ ↦ le_rfl⟩)
  rw [hinf, hgrad, hf_d1, hf_d2, hx₀_norm] at hres
  have hgn : ‖(-2 * (1 / 2 : ℝ)) • (1 / 2 : ℝ)⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, norm_smul, hx₀_norm]; norm_num
  have hpow : (1 - (1 / 2 : ℝ) ^ 2) ^ ell ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) hell
  rcases hres with h1 | h2
  · norm_num at h1
  · rw [hgn] at h2; nlinarith

end DistanceFunctionSolutions

end TauCeti.PDE
