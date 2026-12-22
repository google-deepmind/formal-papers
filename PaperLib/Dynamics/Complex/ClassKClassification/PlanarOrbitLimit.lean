module

public import PaperLib.Dynamics.Complex.ClassKClassification.RotationDomain

import PaperLib.Analysis.Complex.WolffDenjoy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Planar Orbit Confinement, Rotation Extraction, and Attracting Basins for Class $\mathbb{K}$

Interior-limit branches of the Baker–Domínguez–Herring invariant-component classification on a
planar hyperbolic Fatou component $U' = \iota(\Omega)$ ($\Omega \subseteq \mathbb{C}$):

1. **Planar locally uniform lifting and hyperbolic-ball orbit confinement**
   (`Dynamics.tendstoLocallyUniformlyOn_planar_of_sphere`,
   `Dynamics.planar_limit_of_meets_component`): Schwarz–Pick non-expansion of
   `Complex.domainHyperbolicDist` confines every forward subsequence meeting $U'$ to compact
   subsets of $\Omega$, lifting spherical locally uniform convergence on $U'$ to holomorphic
   planar locally uniform convergence on $\Omega$.
2. **Nonconstant interior limit yields a Siegel disk or Herman ring**
   (`Dynamics.isSiegelDisk_or_isHermanRing_of_nonconst_limit`): Rouché's theorem around an
   unramified point $h_{\mathrm{plan}}'(z_1) \ne 0$ constructs strictly increasing return-time
   differences $m_j$ admitting a subsequence with $F^{[m_{j_r}]} \to \mathrm{id}$ locally
   uniformly on $\Omega$, proving $F \colon \Omega \to \Omega$ is a holomorphic bijection and
   invoking `Dynamics.isSiegelDisk_or_isHermanRing_of_planar_rotation`.
3. **Constant interior limit yields an attracting basin**
   (`Dynamics.isAttractingBasin_of_const_interior_limit`): lifting $F$ along a holomorphic
   universal covering $p \colon \mathbb{D} \to \Omega$ sending $0 \mapsto c_0$ to a self-map
   $G \colon \mathbb{D} \to \mathbb{D}$ fixing $0$, local inversion of $p$ gives
   $(G^{[\varphi(k)]})'(0) \to 0$, ruling out elliptic automorphisms and yielding
   $\lvert F'(c_0) \rvert = \lvert G'(0) \rvert < 1$ and $f'^{[n]} \to \iota(c_0)$ on $U'$ by the
   Denjoy–Wolff dichotomy.

## Main declarations

* `Dynamics.tendstoLocallyUniformlyOn_planar_of_sphere`
* `Dynamics.planar_limit_of_meets_component`
* `Dynamics.isSiegelDisk_or_isHermanRing_of_nonconst_limit`
* `Dynamics.isAttractingBasin_of_const_interior_limit`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold OnePoint

/-! ### Section 1: Planar Lifting and Hyperbolic-Ball Orbit Confinement -/

section PlanarHelpers

private lemma isOpen_image_coe_orb {S : Set ℂ} (hS : IsOpen S) :
    IsOpen (OnePoint.some '' S) := by
  have heq : OnePoint.some '' S = OnePoint.affineChart.symm '' S := by
    ext x
    simp [OnePoint.affineChart_symm_apply]
  rw [heq]
  exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hS fun _ _ ↦ by simp

private lemma mfderiv_apply_coe_eq_deriv_orb {g : OnePoint ℂ → OnePoint ℂ} {x y : ℂ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (x : OnePoint ℂ))
    (hxy : g (x : OnePoint ℂ) = (y : OnePoint ℂ)) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) g (x : OnePoint ℂ) (1 : ℂ) : ℂ) =
      deriv (fun z : ℂ ↦ OnePoint.affineChart (g (z : OnePoint ℂ))) x := by
  rw [hg.mfderiv, OnePoint.writtenInExtChartAt_coe_of_ne_infty (hxy ▸ OnePoint.coe_ne_infty y)]
  simp only [mfld_simps, OnePoint.chartAt_coe, OnePoint.affineChart_coe, fderivWithin_univ]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℂ) (F := ℂ)

private lemma iterate_diffOn_orb {F : ℂ → ℂ} {Ω : Set ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hm : MapsTo F Ω Ω) : ∀ n : ℕ, DifferentiableOn ℂ (F^[n]) Ω
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hF.comp (iterate_diffOn_orb hF hm n) (hm.iterate n)

/-- **Planar locally uniform lifting from spherical uniform convergence on compacta**: if
`G_seq k z` converges uniformly on compact subsets of an open set `S ⊆ ℂ` to a continuous function
`g_lim` with respect to the spherical embedding `riemannSphereEquiv ∘ OnePoint.some`, then `G_seq`
converges locally uniformly to `g_lim` on `S` in the Euclidean metric. -/
lemma tendstoLocallyUniformlyOn_planar_of_sphere {S : Set ℂ} (hS_open : IsOpen S)
    {G_seq : ℕ → ℂ → ℂ} {g_lim : ℂ → ℂ} (hg_cont : ContinuousOn g_lim S)
    (hconv : ∀ K ⊆ S, IsCompact K →
      TendstoUniformlyOn (fun k z ↦ riemannSphereEquiv ((G_seq k z : ℂ) : OnePoint ℂ))
        (fun z ↦ riemannSphereEquiv ((g_lim z : ℂ) : OnePoint ℂ)) atTop K) :
    TendstoLocallyUniformlyOn G_seq g_lim atTop S := by
  let α : ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun w ↦ riemannSphereEquiv (w : OnePoint ℂ)
  have hα_emb : Topology.IsEmbedding α :=
    riemannSphereEquiv.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS_open]
  intro K hKS hK
  have hunifK := hconv K hKS hK
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hex_N : ∀ N : ℕ, ∃ k ≥ N, ∃ z ∈ K, ε ≤ dist (g_lim z) (G_seq k z) := by
    simpa [Filter.frequently_atTop] using hex
  choose k_seq hk_ge z_seq hz_K hdist_ge using hex_N
  obtain ⟨z_star, hz_star_K, ψ, hψ_mono, hz_lim⟩ := hK.isSeqCompact hz_K
  have hg_lim_seq : Tendsto (fun j ↦ g_lim (z_seq (ψ j))) atTop (𝓝 (g_lim z_star)) :=
    ((hg_cont.mono hKS) z_star hz_star_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (Eventually.of_forall fun j ↦ hz_K (ψ j)))
  have hαg_lim : Tendsto (fun j ↦ α (g_lim (z_seq (ψ j)))) atTop (𝓝 (α (g_lim z_star))) :=
    hα_emb.continuous.continuousAt.tendsto.comp hg_lim_seq
  have hαG_lim : Tendsto (fun j ↦ α (G_seq (k_seq (ψ j)) (z_seq (ψ j)))) atTop
      (𝓝 (α (g_lim z_star))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hαg_lim (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunifK (δ / 2) (half_pos hδ))
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have hj₁ : N₁ ≤ j := (le_max_left N₁ N₂).trans hj
    have hj₂ : N₂ ≤ k_seq (ψ j) :=
      ((le_max_right N₁ N₂).trans hj).trans ((hψ_mono.id_le j).trans (hk_ge (ψ j)))
    have hd1 : dist (α (g_lim (z_seq (ψ j)))) (α (G_seq (k_seq (ψ j)) (z_seq (ψ j)))) < δ / 2 :=
      hN₂ (k_seq (ψ j)) hj₂ (z_seq (ψ j)) (hz_K (ψ j))
    have hd2 : dist (α (g_lim (z_seq (ψ j)))) (α (g_lim z_star)) < δ / 2 := hN₁ j hj₁
    calc dist (α (G_seq (k_seq (ψ j)) (z_seq (ψ j)))) (α (g_lim z_star))
        ≤ dist (α (G_seq (k_seq (ψ j)) (z_seq (ψ j)))) (α (g_lim (z_seq (ψ j)))) +
          dist (α (g_lim (z_seq (ψ j)))) (α (g_lim z_star)) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [dist_comm (α (G_seq (k_seq (ψ j)) (z_seq (ψ j))))]
          exact add_lt_add hd1 hd2
      _ = δ := add_halves δ
  have hG_lim : Tendsto (fun j ↦ G_seq (k_seq (ψ j)) (z_seq (ψ j))) atTop (𝓝 (g_lim z_star)) :=
    hα_emb.tendsto_nhds_iff.mpr hαG_lim
  have hdist0 : Tendsto (fun j ↦ dist (g_lim (z_seq (ψ j))) (G_seq (k_seq (ψ j)) (z_seq (ψ j))))
      atTop (𝓝 0) := by
    simpa [dist_self] using hg_lim_seq.dist hG_lim
  obtain ⟨j₀, hj₀⟩ := (hdist0.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hdist_ge (ψ j₀))) hj₀

/-- **Hyperbolic-ball orbit confinement**: if a subsequential locally uniform limit `h` of
`f'^[φ k]` on `U' = OnePoint.some '' Ω` meets `U'`, then `h` maps all of `U'` into `U'` and its
planar projection `h_plan z := OnePoint.affineChart (h ↑z)` is a holomorphic self-map of `Ω` to
which `F^[φ k]` converges locally uniformly on `Ω`. -/
lemma planar_limit_of_meets_component {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {f' : OnePoint ℂ → OnePoint ℂ} {F : ℂ → ℂ}
    (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    {φ : ℕ → ℕ} {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h (OnePoint.some '' Ω))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
      (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω))
    (hmeet : (h '' (OnePoint.some '' Ω) ∩ OnePoint.some '' Ω).Nonempty) :
    let h_plan : ℂ → ℂ := fun z ↦ OnePoint.affineChart (h (z : OnePoint ℂ))
    MapsTo h_plan Ω Ω ∧
      (∀ z ∈ Ω, (h_plan z : OnePoint ℂ) = h (z : OnePoint ℂ)) ∧
      DifferentiableOn ℂ h_plan Ω ∧
      TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) h_plan atTop Ω := by
  intro h_plan
  have hU'_open : IsOpen (OnePoint.some '' Ω) := isOpen_image_coe_orb hΩ.isOpen
  obtain ⟨_, ⟨⟨_, ⟨z₀, hz₀, rfl⟩, hhz₀_eq⟩, ⟨w₀, hw₀, hw₀_eq⟩⟩⟩ := hmeet
  have hhz₀ : h (z₀ : OnePoint ℂ) = (w₀ : OnePoint ℂ) := hhz₀_eq.trans hw₀_eq.symm
  have hz₀_lim : Tendsto (fun k ↦ F^[φ k] z₀) atTop (𝓝 w₀) := by
    have hsph : Tendsto (fun k ↦ f'^[φ k] (z₀ : OnePoint ℂ)) atTop
        (𝓝 (h (z₀ : OnePoint ℂ))) := by
      simpa [Function.comp_def] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
          (hconv.tendsto_at ⟨z₀, hz₀, rfl⟩)
    have hcoe : Tendsto (fun k ↦ ((F^[φ k] z₀ : ℂ) : OnePoint ℂ)) atTop
        (𝓝 (w₀ : OnePoint ℂ)) := by
      rw [← hhz₀]
      exact hsph.congr fun k ↦ hFn_coe (φ k) z₀ hz₀
    exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr hcoe
  have hh_in_U' : ∀ z ∈ Ω, h (z : OnePoint ℂ) ∈ OnePoint.some '' Ω := fun z hz ↦ by
    have hz_comp : z ∈ connectedComponentIn Ω z₀ := by
      rw [hΩ.isConnected.isPreconnected.connectedComponentIn hz₀]
      exact hz
    let d₀ : ℝ≥0∞ := Complex.domainHyperbolicDist Ω z₀ z
    have hd₀_lt : d₀ < ⊤ :=
      (Complex.domainHyperbolicDist_lt_top_iff hΩ.isHyperbolicOpen).mpr ⟨hz₀, hz_comp⟩
    have hd₀_eq : d₀ = ENNReal.ofReal d₀.toReal := (ENNReal.ofReal_toReal hd₀_lt.ne).symm
    let R : ℝ := d₀.toReal + 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨δ, hδ, hball_δ⟩ :=
      Complex.exists_ball_subset_domainHyperbolicBall hΩ.isHyperbolicOpen hw₀ zero_lt_one
    have hC_w₀ := hΩ.isHyperbolicOpen.isHyperbolicDomain_connectedComponentIn hw₀
    obtain ⟨p, hmaps_p, hp_diff, hp_cov, hp0⟩ :=
      Complex.exists_isCoveringMap_zero_eq hC_w₀ (mem_connectedComponentIn hw₀)
    let K_R : Set ℂ := p '' closedBall (0 : ℂ) (Real.tanh (R / 2))
    have hKR_sub : K_R ⊆ Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact connectedComponentIn_subset Ω w₀
        (hmaps_p (closedBall_subset_ball (Real.tanh_lt_one _) hu))
    have hKR_cpt : IsCompact K_R :=
      (isCompact_closedBall (0 : ℂ) (Real.tanh (R / 2))).image_of_continuousOn
        (hp_diff.continuousOn.mono (closedBall_subset_ball (Real.tanh_lt_one _)))
    have hball_eq : Complex.domainHyperbolicBall Ω w₀ R =
        p '' ball (0 : ℂ) (Real.tanh (R / 2)) := by
      rw [Complex.domainHyperbolicBall_eq_image_of_isCoveringMap hC_w₀ hp_diff hp_cov
        (mem_ball_self one_pos) hp0 R, Complex.disc_hyperbolicBall_eq_ball]
    have hev_KR : ∀ᶠ k in atTop, F^[φ k] z ∈ K_R := by
      filter_upwards [hz₀_lim.eventually (ball_mem_nhds w₀ hδ)] with k hk_b
      have hd1 : Complex.domainHyperbolicDist Ω w₀ (F^[φ k] z₀) ≤ ENNReal.ofReal 1 :=
        (hball_δ hk_b).2.le
      have hd2 : Complex.domainHyperbolicDist Ω (F^[φ k] z₀) (F^[φ k] z) ≤
          ENNReal.ofReal d₀.toReal := by
        rw [← hd₀_eq]
        exact Complex.domainHyperbolicDist_map_le hΩ.isHyperbolicOpen hΩ.isHyperbolicOpen
          (iterate_diffOn_orb hF_diff hF_maps (φ k)) (hF_maps.iterate (φ k)) hz₀ z
      have htri : Complex.domainHyperbolicDist Ω w₀ (F^[φ k] z) ≤
          ENNReal.ofReal (1 + d₀.toReal) := by
        calc Complex.domainHyperbolicDist Ω w₀ (F^[φ k] z)
            ≤ Complex.domainHyperbolicDist Ω w₀ (F^[φ k] z₀) +
                Complex.domainHyperbolicDist Ω (F^[φ k] z₀) (F^[φ k] z) :=
              Complex.domainHyperbolicDist_triangle Ω w₀ (F^[φ k] z₀) (F^[φ k] z)
          _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal d₀.toReal := add_le_add hd1 hd2
          _ = ENNReal.ofReal (1 + d₀.toReal) :=
              (ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg).symm
      have hlt_R : ENNReal.ofReal (1 + d₀.toReal) < ENNReal.ofReal R :=
        (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by
          dsimp only [R]
          linarith)
      have hmem_hb : F^[φ k] z ∈ Complex.domainHyperbolicBall Ω w₀ R :=
        ⟨(hF_maps.iterate (φ k)) hz, htri.trans_lt hlt_R⟩
      rw [hball_eq] at hmem_hb
      obtain ⟨u, hu, hpu⟩ := hmem_hb
      exact ⟨u, ball_subset_closedBall hu, hpu⟩
    have hclosed_img : IsClosed (OnePoint.some '' K_R) :=
      (hKR_cpt.image OnePoint.continuous_coe).isClosed
    have hlim_z : Tendsto (fun k ↦ f'^[φ k] (z : OnePoint ℂ)) atTop (𝓝 (h (z : OnePoint ℂ))) := by
      simpa [Function.comp_def] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
          (hconv.tendsto_at ⟨z, hz, rfl⟩)
    have hmem_img : h (z : OnePoint ℂ) ∈ OnePoint.some '' K_R :=
      hclosed_img.mem_of_tendsto hlim_z (hev_KR.mono fun k hk ↦
        ⟨F^[φ k] z, hk, (hFn_coe (φ k) z hz).symm⟩)
    exact image_mono hKR_sub hmem_img
  have hh_coe : ∀ z ∈ Ω, h_plan z ∈ Ω ∧ (h_plan z : OnePoint ℂ) = h (z : OnePoint ℂ) :=
    fun z hz ↦ by
      obtain ⟨w, hwΩ, hw_eq⟩ := hh_in_U' z hz
      have hplan_eq : h_plan z = w := by simp [h_plan, ← hw_eq]
      exact ⟨hplan_eq ▸ hwΩ, by rw [hplan_eq, hw_eq]⟩
  have hh_plan_maps : MapsTo h_plan Ω Ω := fun z hz ↦ (hh_coe z hz).1
  have hh_plan_cont : ContinuousOn h_plan Ω :=
    OnePoint.affineChart.continuousOn.comp
      (hh_cont.comp OnePoint.continuous_coe.continuousOn fun z hz ↦ ⟨z, hz, rfl⟩)
      fun z hz ↦ by
        have hne : h (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
          rw [← (hh_coe z hz).2]
          exact OnePoint.coe_ne_infty _
        simpa using hne
  have hconv_plan : TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) h_plan atTop Ω := by
    refine tendstoLocallyUniformlyOn_planar_of_sphere hΩ.isOpen hh_plan_cont fun K hKΩ hK ↦ ?_
    have hunif_img := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU'_open).mp hconv
      (OnePoint.some '' K) (image_mono hKΩ) (hK.image OnePoint.continuous_coe)
    rw [Metric.tendstoUniformlyOn_iff] at hunif_img ⊢
    intro ε hε
    filter_upwards [hunif_img ε hε] with k hk z hzK
    have hx := hk (z : OnePoint ℂ) ⟨z, hzK, rfl⟩
    simpa [Function.comp_apply, (hh_coe z (hKΩ hzK)).2, hFn_coe (φ k) z (hKΩ hzK)] using hx
  have hh_plan_diff : DifferentiableOn ℂ h_plan Ω :=
    hconv_plan.differentiableOn
      (Eventually.of_forall fun k ↦ iterate_diffOn_orb hF_diff hF_maps (φ k)) hΩ.isOpen
  exact ⟨hh_plan_maps, fun z hz ↦ (hh_coe z hz).2, hh_plan_diff, hconv_plan⟩

end PlanarHelpers

/-! ### Section 2: Nonconstant Interior Limit Yields a Siegel Disk or Herman Ring -/

section NonconstantInteriorLimit

private lemma strictMono_add_le_nat {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ) :
    ∀ d : ℕ, φ a + d ≤ φ (a + d)
  | 0 => le_rfl
  | d + 1 => by
      have ih := strictMono_add_le_nat hφ a d
      rw [← Nat.add_assoc a d 1]
      have hlt : φ (a + d) < φ (a + d + 1) := hφ (Nat.lt_succ_self (a + d))
      omega

private lemma eqOn_id_of_eqOn_nonempty_isOpen {Ω W : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L Ω)
    (hWO : IsOpen W) (hW_sub : W ⊆ Ω) (hW_ne : W.Nonempty)
    (hW_id : ∀ w ∈ W, L w = w) : ∀ z ∈ Ω, L z = z := by
  have hL_an : AnalyticOnNhd ℂ L Ω := hL_diff.analyticOnNhd hΩo
  let A : Set ℂ := {z ∈ Ω | L =ᶠ[𝓝 z] id}
  let B : Set ℂ := {z ∈ Ω | ¬ L =ᶠ[𝓝 z] id}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΩ, hzev⟩
    filter_upwards [hΩo.mem_nhds hzΩ, hzev.eventually_nhds] with y hyΩ hyev
    exact ⟨hyΩ, hyev⟩
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΩ, hnz⟩
    by_cases hfix : L z = z
    · have hpunct : ∀ᶠ y in 𝓝[≠] z, L y ≠ y := by
        have hsub_ne : ∀ᶠ y in 𝓝[≠] z, L y - y ≠ 0 :=
          (((hL_an z hzΩ).sub analyticAt_id).eventually_eq_or_eventually_ne
            analyticAt_const).resolve_left fun hz0 ↦ hnz (hz0.mono fun y hy ↦ sub_eq_zero.mp hy)
        exact hsub_ne.mono fun y hy heq ↦ hy (sub_eq_zero.mpr heq)
      filter_upwards [hΩo.mem_nhds hzΩ, eventually_nhdsWithin_iff.mp hpunct] with y hyΩ hy_ne
      refine ⟨hyΩ, ?_⟩
      by_cases hyz : y = z
      · exact hyz ▸ hnz
      · exact fun hev ↦ hy_ne hyz hev.self_of_nhds
    · have hcont : ContinuousAt L z := (hL_an z hzΩ).continuousAt
      have hne_ev : ∀ᶠ y in 𝓝 z, L y ≠ y :=
        ((hcont.sub continuousAt_id).eventually_ne (sub_ne_zero.mpr hfix)).mono
          fun _ hy ↦ sub_ne_zero.mp hy
      filter_upwards [hΩo.mem_nhds hzΩ, hne_ev] with y hyΩ hy_ne
      exact ⟨hyΩ, fun hev ↦ hy_ne hev.self_of_nhds⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hcov : Ω ⊆ A ∪ B := fun z hzΩ ↦
    (Classical.em (L =ᶠ[𝓝 z] id)).elim (fun h ↦ Or.inl ⟨hzΩ, h⟩) (fun h ↦ Or.inr ⟨hzΩ, h⟩)
  obtain ⟨w₀, hw₀W⟩ := hW_ne
  have hw₀A : w₀ ∈ A := ⟨hW_sub hw₀W,
    Filter.mem_of_superset (hWO.mem_nhds hw₀W) fun y hy ↦ hW_id y hy⟩
  have hΩA : Ω ⊆ A := hΩc.isPreconnected.subset_left_of_subset_union hA_open hB_open hdisj hcov
    ⟨w₀, hW_sub hw₀W, hw₀A⟩
  exact fun z hzΩ ↦ (hΩA hzΩ).2.self_of_nhds

/-- **Nonconstant interior subsequential limit yields a Siegel disk or Herman ring**: if
`F^[φ k] → h_plan` locally uniformly on `Ω` for a nonconstant holomorphic map `h_plan : Ω → Ω`,
then `U' = OnePoint.some '' Ω` is either a Siegel disk or a Herman ring. -/
theorem isSiegelDisk_or_isHermanRing_of_nonconst_limit
    {E' : Set (OnePoint ℂ)} {f' : OnePoint ℂ → OnePoint ℂ}
    (hf' : IsClassK E' f') (hnm' : ¬ IsMobiusSphere f')
    {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    (hU' : IsInvariantFatouComponent E' f' (OnePoint.some '' Ω))
    {F : ℂ → ℂ} (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_coe : ∀ z ∈ Ω, f' (z : OnePoint ℂ) = (F z : OnePoint ℂ))
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {h_plan : ℂ → ℂ} (hh_maps : MapsTo h_plan Ω Ω) (hh_diff : DifferentiableOn ℂ h_plan Ω)
    (hconv_plan : TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) h_plan atTop Ω)
    (hnc : ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, h_plan x₁ ≠ h_plan x₂) :
    IsSiegelDisk E' f' (OnePoint.some '' Ω) ∨ IsHermanRing E' f' (OnePoint.some '' Ω) := by
  classical
  -- Step 1: Find `z₁ ∈ Ω` with `deriv h_plan z₁ ≠ 0`.
  have hex_unram : ∃ z₁ ∈ Ω, deriv h_plan z₁ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := hnc
    let A : Set ℂ := {z ∈ Ω | h_plan z = h_plan x₁}
    let B : Set ℂ := {z ∈ Ω | h_plan z ≠ h_plan x₁}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzΩ, hzeq⟩
      obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp hΩ.isOpen z hzΩ
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
      have hnorm0 : ‖h_plan y - h_plan z‖ ≤ 0 * ‖y - z‖ :=
        (convex_ball z r).norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ (hh_diff w (hball_r hw)).differentiableAt (hΩ.isOpen.mem_nhds (hball_r hw)))
          (fun w hw ↦ by simp [hall0 w (hball_r hw)]) (mem_ball_self hr) hy
      rw [zero_mul] at hnorm0
      have hyz_eq : h_plan y = h_plan z :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))
      exact ⟨hball_r hy, hyz_eq.trans hzeq⟩
    have hB_open : IsOpen B := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzΩ, hzne⟩
      have hcont : ContinuousAt h_plan z :=
        (hh_diff z hzΩ).differentiableAt (hΩ.isOpen.mem_nhds hzΩ) |>.continuousAt
      filter_upwards [hΩ.isOpen.mem_nhds hzΩ, hcont.eventually_ne hzne] with y hyΩ hyne
      exact ⟨hyΩ, hyne⟩
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hcov : Ω ⊆ A ∪ B := fun z hzΩ ↦
      if h : h_plan z = h_plan x₁ then Or.inl ⟨hzΩ, h⟩ else Or.inr ⟨hzΩ, h⟩
    have hΩA : Ω ⊆ A := hΩ.isConnected.isPreconnected.subset_left_of_subset_union hA_open hB_open
      hdisj hcov ⟨x₁, hx₁, hx₁, rfl⟩
    exact hne12 (hΩA hx₂).2.symm
  obtain ⟨z₁, hz₁, hd_ne0⟩ := hex_unram
  let w₁ : ℂ := h_plan z₁
  have hw₁_Ω : w₁ ∈ Ω := hh_maps hz₁
  -- Step 2: Local injectivity of `h_plan` on `ball z₁ δ₁` (`closedBall z₁ δ₁ ⊆ Ω`).
  let d₁ : ℂ := deriv h_plan z₁
  have hd₁_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd_ne0
  have hh_an : AnalyticOnNhd ℂ h_plan Ω := hh_diff.analyticOnNhd hΩ.isOpen
  let q_lin : ℂ → ℂ := fun z ↦ h_plan z - d₁ * z
  have hq_an : AnalyticOnNhd ℂ q_lin Ω :=
    hh_an.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  have hdq_eq : ∀ z ∈ Ω, deriv q_lin z = deriv h_plan z - d₁ := fun z hz ↦ by
    have hd := (((hh_diff z hz).differentiableAt (hΩ.isOpen.mem_nhds hz)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul d₁)).deriv
    simpa [q_lin, Pi.sub_def] using hd
  have hdq_z₁ : ‖deriv q_lin z₁‖ < ‖d₁‖ / 2 := by
    rw [hdq_eq z₁ hz₁, sub_self, norm_zero]
    exact half_pos hd₁_pos
  obtain ⟨δ₀, hδ₀, hball_δ₀⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hΩ.isOpen.mem_nhds hz₁)
      (((hq_an z₁ hz₁).deriv.continuousAt.norm).eventually (gt_mem_nhds hdq_z₁)))
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  have hcb_δ₁_Ω : closedBall z₁ δ₁ ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hδ₀)).trans fun _ hz ↦ (hball_δ₀ hz).1
  have hinj_δ₁ : InjOn h_plan (ball z₁ δ₁) := fun u hu v hv huv ↦ by
    have hlip : ‖q_lin u - q_lin v‖ ≤ (‖d₁‖ / 2) * ‖u - v‖ :=
      (convex_ball z₁ δ₁).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hq_an z (hcb_δ₁_Ω (ball_subset_closedBall hz))).differentiableAt)
        (fun z hz ↦ ((hball_δ₀ (ball_subset_ball (half_lt_self hδ₀).le hz)).2).le) hv hu
    have hq_diff : q_lin u - q_lin v = -(d₁ * (u - v)) := by
      dsimp only [q_lin]
      rw [huv]
      ring
    rw [hq_diff, norm_neg, norm_mul] at hlip
    have h0 : ‖u - v‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  -- Step 3: Rouché root existence for every radius `δ₁ / (j + 2)`.
  have hrouche_rad : ∀ j : ℕ, ∃ K_j : ℕ, ∀ k ≥ K_j,
      ∃ ζ ∈ ball z₁ (δ₁ / (j + 2 : ℝ)), F^[φ k] ζ = w₁ := fun j ↦ by
    let r_j : ℝ := δ₁ / (j + 2 : ℝ)
    have hr_pos : 0 < r_j := div_pos hδ₁ (by positivity)
    have hr_lt : r_j < δ₁ := div_lt_self hδ₁ (by linarith : (1 : ℝ) < (j : ℝ) + 2)
    have hcb_rj_Ω : closedBall z₁ r_j ⊆ Ω :=
      (closedBall_subset_closedBall hr_lt.le).trans hcb_δ₁_Ω
    let Φ₀ : ℂ → ℂ := fun z ↦ h_plan z - w₁
    have hΦ₀_an : AnalyticOnNhd ℂ Φ₀ (closedBall z₁ r_j) := fun z hz ↦
      (hh_an z (hcb_rj_Ω hz)).sub analyticAt_const
    have hsph_ne : (sphere z₁ r_j).Nonempty :=
      ⟨z₁ + (r_j : ℂ), by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]⟩
    obtain ⟨z_min, hz_min_s, hz_min⟩ := (isCompact_sphere z₁ r_j).exists_isMinOn hsph_ne
      ((hΦ₀_an.continuousOn.mono sphere_subset_closedBall).norm)
    have hm_pos : 0 < ‖Φ₀ z_min‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
      have hz_in_b : z_min ∈ ball z₁ δ₁ :=
        closedBall_subset_ball hr_lt (sphere_subset_closedBall hz_min_s)
      have hzeq : z_min = z₁ := hinj_δ₁ hz_in_b (mem_ball_self hδ₁) heq
      have hr0 := mem_sphere.mp hz_min_s
      rw [hzeq, dist_self] at hr0
      linarith
    have hunif_rj : TendstoUniformlyOn (fun k z ↦ F^[φ k] z) h_plan atTop (closedBall z₁ r_j) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall z₁ r_j)).mp (hconv_plan.mono hcb_rj_Ω)
    obtain ⟨K_j, hK_j⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif_rj ‖Φ₀ z_min‖ hm_pos)
    refine ⟨K_j, fun k hk ↦ ?_⟩
    let Φ_k : ℂ → ℂ := fun z ↦ F^[φ k] z - w₁
    have hΦ_k_an : AnalyticOnNhd ℂ Φ_k (closedBall z₁ r_j) := fun z hz ↦
      (((iterate_diffOn_orb hF_diff hF_maps (φ k)).analyticOnNhd hΩ.isOpen) z
        (hcb_rj_Ω hz)).sub analyticAt_const
    have hsph_lt : ∀ z ∈ sphere z₁ r_j, ‖Φ₀ z - Φ_k z‖ < ‖Φ₀ z‖ := fun z hz ↦ by
      have h1 : ‖Φ₀ z - Φ_k z‖ = dist (h_plan z) (F^[φ k] z) := by
        dsimp only [Φ₀, Φ_k]
        rw [sub_sub_sub_cancel_right, dist_eq_norm]
      rw [h1]
      exact (hK_j k hk z (sphere_subset_closedBall hz)).trans_le (isMinOn_iff.mp hz_min z hz)
    obtain ⟨ζ, hζ_b, hζ0⟩ := (TauCeti.rouche_exists_eq_zero_iff hΦ₀_an hΦ_k_an hsph_lt).mp
      ⟨z₁, mem_ball_self hr_pos, sub_self w₁⟩
    exact ⟨ζ, hζ_b, sub_eq_zero.mp hζ0⟩
  choose K_seq hK_seq using hrouche_rad
  -- Step 4: Construct pairs `(a_seq j, b_seq j)` with `m_seq j := φ (b_seq j) - φ (a_seq j)`
  -- strictly increasing.
  let ab : ℕ → ℕ × ℕ := fun j ↦
    Nat.recOn j (max (K_seq 0) 0, max (K_seq 0) 0 + 1) fun n prev ↦
      let a_next : ℕ := max (K_seq (n + 1)) (n + 1)
      (a_next, a_next + (φ prev.2 - φ prev.1) + 1)
  let a_seq : ℕ → ℕ := fun j ↦ (ab j).1
  let b_seq : ℕ → ℕ := fun j ↦ (ab j).2
  let m_seq : ℕ → ℕ := fun j ↦ φ (b_seq j) - φ (a_seq j)
  have ha_ge_K : ∀ j : ℕ, K_seq j ≤ a_seq j := by
    intro j
    cases j with
    | zero => exact le_max_left _ _
    | succ n => exact le_max_left _ _
  have ha_ge_id : ∀ j : ℕ, j ≤ a_seq j := by
    intro j
    cases j with
    | zero => exact Nat.zero_le _
    | succ n => exact le_max_right _ _
  have hab_lt : ∀ j : ℕ, a_seq j < b_seq j := by
    intro j
    cases j with
    | zero =>
      change max (K_seq 0) 0 < max (K_seq 0) 0 + 1
      omega
    | succ n =>
      change max (K_seq (n + 1)) (n + 1) <
        max (K_seq (n + 1)) (n + 1) + (φ (ab n).2 - φ (ab n).1) + 1
      omega
  have hm_add : ∀ j : ℕ, m_seq j + φ (a_seq j) = φ (b_seq j) := fun j ↦
    Nat.sub_add_cancel (hφ (hab_lt j)).le
  have hm_ge1 : ∀ j : ℕ, 1 ≤ m_seq j := fun j ↦ by
    have hlt : φ (a_seq j) < φ (b_seq j) := hφ (hab_lt j)
    dsimp only [m_seq]
    omega
  have hm_step : ∀ j : ℕ, m_seq j < m_seq (j + 1) := fun j ↦ by
    have hb_def : b_seq (j + 1) = a_seq (j + 1) + (φ (b_seq j) - φ (a_seq j) + 1) := by
      dsimp only [b_seq, a_seq, ab]
      omega
    have hle := strictMono_add_le_nat hφ (a_seq (j + 1)) (φ (b_seq j) - φ (a_seq j) + 1)
    dsimp only [m_seq]
    rw [hb_def]
    omega
  have hm_strict : StrictMono m_seq := strictMono_nat_of_lt_succ hm_step
  choose ζ_seq hζ_ball hζ_eq using fun j : ℕ ↦ hK_seq j (a_seq j) (ha_ge_K j)
  -- Step 5: `F^[m_seq j] w₁ → w₁`.
  have hζ_lim : Tendsto ζ_seq atTop (𝓝 z₁) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (δ₁ / ε)
    refine ⟨N, fun j hj ↦ ?_⟩
    have hlt_r : dist (ζ_seq j) z₁ < δ₁ / (j + 2 : ℝ) := mem_ball.mp (hζ_ball j)
    have hden_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hr_lt_ε : δ₁ / (j + 2 : ℝ) < ε := by
      rw [div_lt_iff₀ hden_pos]
      have hj_gt : δ₁ / ε < (j : ℝ) + 2 := by
        have hcast : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        linarith
      have hmul := mul_lt_mul_of_pos_right hj_gt hε
      rw [div_mul_cancel₀ δ₁ hε.ne'] at hmul
      linarith
    exact hlt_r.trans hr_lt_ε
  have hw₁_ret : Tendsto (fun j ↦ F^[m_seq j] w₁) atTop (𝓝 w₁) := by
    let r_half : ℝ := δ₁ / 2
    have hr_half : 0 < r_half := half_pos hδ₁
    have hcb_half_Ω : closedBall z₁ r_half ⊆ Ω :=
      (closedBall_subset_closedBall (half_lt_self hδ₁).le).trans hcb_δ₁_Ω
    have hunif_half : TendstoUniformlyOn (fun k z ↦ F^[φ k] z) h_plan atTop
        (closedBall z₁ r_half) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall z₁ r_half)).mp (hconv_plan.mono hcb_half_Ω)
    have hh_at_z₁ : ContinuousAt h_plan z₁ := (hh_an z₁ hz₁).continuousAt
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif_half (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((hζ_lim.eventually (ball_mem_nhds z₁ hr_half)).and
        ((hh_at_z₁.tendsto.comp hζ_lim).eventually (ball_mem_nhds w₁ (half_pos hε))))
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have hj₁ : N₁ ≤ b_seq j :=
      ((le_max_left N₁ N₂).trans hj).trans ((ha_ge_id j).trans (hab_lt j).le)
    obtain ⟨hζ_in, hhζ_close⟩ := hN₂ j ((le_max_right N₁ N₂).trans hj)
    have hiter_eq : F^[m_seq j] w₁ = F^[φ (b_seq j)] (ζ_seq j) := by
      rw [← hζ_eq j, ← Function.iterate_add_apply, hm_add j]
    rw [hiter_eq]
    have hd1 : dist (h_plan (ζ_seq j)) (F^[φ (b_seq j)] (ζ_seq j)) < ε / 2 :=
      hN₁ (b_seq j) hj₁ (ζ_seq j) (ball_subset_closedBall hζ_in)
    have hd2 : dist (h_plan (ζ_seq j)) w₁ < ε / 2 := mem_ball.mp hhζ_close
    calc dist (F^[φ (b_seq j)] (ζ_seq j)) w₁
        ≤ dist (F^[φ (b_seq j)] (ζ_seq j)) (h_plan (ζ_seq j)) + dist (h_plan (ζ_seq j)) w₁ :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (F^[φ (b_seq j)] (ζ_seq j))]
          exact add_lt_add hd1 hd2
      _ = ε := add_halves ε
  -- Step 6: Extract normal subsequence `m_seq ∘ ψ` with planar limit `L_plan = id`.
  have hN_U' : IsNormalIterateOn E' f' (OnePoint.some '' Ω) :=
    (isNormalIterateOn_sphereFatouSet E' f').mono hU'.1.subset_sphereFatouSet
  obtain ⟨ψ, L_sph, hψ_mono, hL_cont, hL_conv⟩ :=
    hN_U'.exists_tendstoLocallyUniformlyOn hU'.1.isOpen m_seq
  have hL_w₁ : L_sph (w₁ : OnePoint ℂ) = (w₁ : OnePoint ℂ) := by
    have h1 : Tendsto (fun r ↦ f'^[m_seq (ψ r)] (w₁ : OnePoint ℂ)) atTop
        (𝓝 (L_sph (w₁ : OnePoint ℂ))) := by
      simpa [Function.comp_def] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
          (hL_conv.tendsto_at ⟨w₁, hw₁_Ω, rfl⟩)
    have h2 : Tendsto (fun r ↦ f'^[m_seq (ψ r)] (w₁ : OnePoint ℂ)) atTop
        (𝓝 (w₁ : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto.comp
        (hw₁_ret.comp hψ_mono.tendsto_atTop)).congr fun r ↦
          (hFn_coe (m_seq (ψ r)) w₁ hw₁_Ω).symm
    exact tendsto_nhds_unique h1 h2
  have hL_meet : (L_sph '' (OnePoint.some '' Ω) ∩ OnePoint.some '' Ω).Nonempty :=
    ⟨(w₁ : OnePoint ℂ), ⟨(w₁ : OnePoint ℂ), ⟨w₁, hw₁_Ω, rfl⟩, hL_w₁⟩, ⟨w₁, hw₁_Ω, rfl⟩⟩
  obtain ⟨-, -, hL_plan_diff, hL_plan_conv⟩ :=
    planar_limit_of_meets_component hΩ hF_maps hF_diff hFn_coe hL_cont hL_conv hL_meet
  let L_plan : ℂ → ℂ := fun z ↦ OnePoint.affineChart (L_sph (z : OnePoint ℂ))
  have hL_id_near : ∀ z ∈ ball z₁ (δ₁ / 2), L_plan (h_plan z) = h_plan z := fun z hz ↦ by
    have hz_Ω : z ∈ Ω :=
      hcb_δ₁_Ω (ball_subset_closedBall (ball_subset_ball (half_lt_self hδ₁).le hz))
    let y : ℂ := h_plan z
    have hy_Ω : y ∈ Ω := hh_maps hz_Ω
    obtain ⟨ρ₀, hρ₀, hball_y⟩ := Metric.isOpen_iff.mp hΩ.isOpen y hy_Ω
    let ρ : ℝ := ρ₀ / 2
    have hρ : 0 < ρ := half_pos hρ₀
    have hcb_y_Ω : closedBall y ρ ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hρ₀)).trans hball_y
    have hunif_y : TendstoUniformlyOn (fun r w ↦ F^[m_seq (ψ r)] w) L_plan atTop
        (closedBall y ρ) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall y ρ)).mp (hL_plan_conv.mono hcb_y_Ω)
    have ha_top : Tendsto (fun r ↦ a_seq (ψ r)) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ (hψ_mono.id_le r).trans (ha_ge_id (ψ r))) tendsto_id
    have hb_top : Tendsto (fun r ↦ b_seq (ψ r)) atTop atTop :=
      tendsto_atTop_mono
        (fun r ↦ ((hψ_mono.id_le r).trans (ha_ge_id (ψ r))).trans (hab_lt (ψ r)).le) tendsto_id
    have hFa_lim : Tendsto (fun r ↦ F^[φ (a_seq (ψ r))] z) atTop (𝓝 y) :=
      (hconv_plan.tendsto_at hz_Ω).comp ha_top
    have hFb_lim : Tendsto (fun r ↦ F^[φ (b_seq (ψ r))] z) atTop (𝓝 y) :=
      (hconv_plan.tendsto_at hz_Ω).comp hb_top
    have hL_at_y : ContinuousAt L_plan y :=
      (hL_plan_diff y hy_Ω).differentiableAt (hΩ.isOpen.mem_nhds hy_Ω) |>.continuousAt
    have hcomp_lim : Tendsto (fun r ↦ F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z)) atTop
        (𝓝 (L_plan y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_y (ε / 2) (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        ((hFa_lim.eventually (ball_mem_nhds y hρ)).and
          ((hL_at_y.tendsto.comp hFa_lim).eventually (ball_mem_nhds (L_plan y) (half_pos hε))))
      refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩
      obtain ⟨hFa_in, hLFa_close⟩ := hN₂ r ((le_max_right N₁ N₂).trans hr)
      have hd1 : dist (L_plan (F^[φ (a_seq (ψ r))] z))
          (F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z)) < ε / 2 :=
        hN₁ r ((le_max_left N₁ N₂).trans hr) _ (ball_subset_closedBall hFa_in)
      have hd2 : dist (L_plan (F^[φ (a_seq (ψ r))] z)) (L_plan y) < ε / 2 :=
        mem_ball.mp hLFa_close
      calc dist (F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z)) (L_plan y)
          ≤ dist (F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z)) (L_plan (F^[φ (a_seq (ψ r))] z)) +
              dist (L_plan (F^[φ (a_seq (ψ r))] z)) (L_plan y) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [dist_comm (F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z))]
            exact add_lt_add hd1 hd2
        _ = ε := add_halves ε
    have hcomp_eq : (fun r ↦ F^[m_seq (ψ r)] (F^[φ (a_seq (ψ r))] z)) =
        fun r ↦ F^[φ (b_seq (ψ r))] z := by
      ext r
      rw [← Function.iterate_add_apply, hm_add (ψ r)]
    rw [hcomp_eq] at hcomp_lim
    exact tendsto_nhds_unique hcomp_lim hFb_lim
  let W_img : Set ℂ := h_plan '' ball z₁ (δ₁ / 2)
  have hball_sub_Ω : ball z₁ (δ₁ / 2) ⊆ Ω :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (half_lt_self hδ₁).le)).trans hcb_δ₁_Ω
  have hW_open : IsOpen W_img :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hh_diff.mono hball_sub_Ω) (hinj_δ₁.mono (ball_subset_ball (half_lt_self hδ₁).le))
  have hW_sub : W_img ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hh_maps (hball_sub_Ω hz)
  have hW_ne : W_img.Nonempty := ⟨w₁, z₁, mem_ball_self (half_pos hδ₁), rfl⟩
  have hW_id : ∀ w ∈ W_img, L_plan w = w := by
    rintro _ ⟨z, hz, rfl⟩
    exact hL_id_near z hz
  have hL_eq_id : ∀ z ∈ Ω, L_plan z = z :=
    eqOn_id_of_eqOn_nonempty_isOpen hΩ.isOpen hΩ.isConnected hL_plan_diff hW_open hW_sub hW_ne
      hW_id
  have hF_rot : TendstoLocallyUniformlyOn (fun r z ↦ F^[m_seq (ψ r)] z) id atTop Ω :=
    hL_plan_conv.congr_right fun z hz ↦ hL_eq_id z hz
  -- Step 7: Deduce `BijOn F Ω Ω` and invoke `isSiegelDisk_or_isHermanRing_of_planar_rotation`.
  have hF_inj : InjOn F Ω := fun u hu v hv hFuv ↦ by
    have hiter_eq : ∀ r : ℕ, F^[m_seq (ψ r)] u = F^[m_seq (ψ r)] v := fun r ↦ by
      have hm1 : m_seq (ψ r) = (m_seq (ψ r) - 1) + 1 :=
        (Nat.sub_add_cancel (hm_ge1 (ψ r))).symm
      rw [hm1, Function.iterate_succ_apply, Function.iterate_succ_apply, hFuv]
    have hu_lim : Tendsto (fun r ↦ F^[m_seq (ψ r)] u) atTop (𝓝 u) := hF_rot.tendsto_at hu
    have hv_lim : Tendsto (fun r ↦ F^[m_seq (ψ r)] u) atTop (𝓝 v) :=
      (hF_rot.tendsto_at hv).congr fun r ↦ (hiter_eq r).symm
    exact tendsto_nhds_unique hu_lim hv_lim
  have hF_surj : SurjOn F Ω Ω := fun y hyΩ ↦ by
    obtain ⟨ρ₀, hρ₀, hball_y⟩ := Metric.isOpen_iff.mp hΩ.isOpen y hyΩ
    let ρ : ℝ := ρ₀ / 2
    have hρ : 0 < ρ := half_pos hρ₀
    have hcb_y_Ω : closedBall y ρ ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hρ₀)).trans hball_y
    have hunif_y : TendstoUniformlyOn (fun r z ↦ F^[m_seq (ψ r)] z) id atTop (closedBall y ρ) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall y ρ)).mp (hF_rot.mono hcb_y_Ω)
    obtain ⟨r, hr⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif_y ρ hρ).exists
    let Ψ₀ : ℂ → ℂ := fun z ↦ z - y
    let Ψ_r : ℂ → ℂ := fun z ↦ F^[m_seq (ψ r)] z - y
    have hΨ₀_an : AnalyticOnNhd ℂ Ψ₀ (closedBall y ρ) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have hΨ_r_an : AnalyticOnNhd ℂ Ψ_r (closedBall y ρ) := fun z hz ↦
      (((iterate_diffOn_orb hF_diff hF_maps (m_seq (ψ r))).analyticOnNhd hΩ.isOpen) z
        (hcb_y_Ω hz)).sub analyticAt_const
    have hsph_lt : ∀ z ∈ sphere y ρ, ‖Ψ₀ z - Ψ_r z‖ < ‖Ψ₀ z‖ := fun z hz ↦ by
      have hnorm_ρ : ‖Ψ₀ z‖ = ρ := by
        dsimp only [Ψ₀]
        rw [← dist_eq_norm]
        exact mem_sphere.mp hz
      have hdiff_eq : ‖Ψ₀ z - Ψ_r z‖ = dist (id z) (F^[m_seq (ψ r)] z) := by
        dsimp only [Ψ₀, Ψ_r, id]
        rw [sub_sub_sub_cancel_right, dist_eq_norm]
      rw [hnorm_ρ, hdiff_eq]
      exact hr z (sphere_subset_closedBall hz)
    obtain ⟨x, hx_b, hx0⟩ := (TauCeti.rouche_exists_eq_zero_iff hΨ₀_an hΨ_r_an hsph_lt).mp
      ⟨y, mem_ball_self hρ, sub_self y⟩
    have hx_Ω : x ∈ Ω := hcb_y_Ω (ball_subset_closedBall hx_b)
    have hx_eq : F^[m_seq (ψ r)] x = y := sub_eq_zero.mp hx0
    have hm1 : m_seq (ψ r) = (m_seq (ψ r) - 1) + 1 :=
      (Nat.sub_add_cancel (hm_ge1 (ψ r))).symm
    refine ⟨F^[m_seq (ψ r) - 1] x, (hF_maps.iterate _) hx_Ω, ?_⟩
    rw [← Function.iterate_succ_apply' F (m_seq (ψ r) - 1) x, Nat.succ_eq_add_one, ← hm1, hx_eq]
  exact isSiegelDisk_or_isHermanRing_of_planar_rotation hf' hnm' hΩ.isOpen hΩ.isConnected hU'
    ⟨hF_maps, hF_inj, hF_surj⟩ hF_diff hF_coe (hm_strict.comp hψ_mono) hF_rot

end NonconstantInteriorLimit

/-! ### Section 3: Constant Interior Limit Yields an Attracting Basin -/

section ConstantInteriorLimit

private lemma deriv_iterate_fixedPt_zero {G : ℂ → ℂ} (hG_diff : DifferentiableOn ℂ G (ball 0 1))
    (hG_maps : MapsTo G (ball 0 1) (ball 0 1)) (hG0 : G 0 = 0) :
    ∀ n : ℕ, G^[n] 0 = 0 ∧ deriv (G^[n]) 0 = (deriv G 0) ^ n
  | 0 => ⟨rfl, by simp⟩
  | n + 1 => by
      obtain ⟨hn0, hnd⟩ := deriv_iterate_fixedPt_zero hG_diff hG_maps hG0 n
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hG_at : DifferentiableAt ℂ G (G^[n] 0) := by
        rw [hn0]
        exact (hG_diff 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hGn_at : DifferentiableAt ℂ (G^[n]) 0 :=
        ((iterate_diffOn_orb hG_diff hG_maps n) 0 h0_mem).differentiableAt
          (isOpen_ball.mem_nhds h0_mem)
      refine ⟨by rw [Function.iterate_succ_apply', hn0, hG0], ?_⟩
      rw [Function.iterate_succ', (hG_at.hasDerivAt.comp 0 hGn_at.hasDerivAt).deriv, hn0, hnd,
        pow_succ']

/-- **Constant interior subsequential limit yields an attracting basin**: if `F^[φ k] → const c₀`
locally uniformly on `Ω` for some `c₀ ∈ Ω`, then `U' = OnePoint.some '' Ω` is an attracting basin
of `(E', f')`. -/
theorem isAttractingBasin_of_const_interior_limit
    {E' : Set (OnePoint ℂ)} {f' : OnePoint ℂ → OnePoint ℂ}
    (hf' : IsClassK E' f')
    {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    (hU' : IsInvariantFatouComponent E' f' (OnePoint.some '' Ω))
    {F : ℂ → ℂ} (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hF_coe : ∀ z ∈ Ω, f' (z : OnePoint ℂ) = (F z : OnePoint ℂ))
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    {φ : ℕ → ℕ} (_hφ : StrictMono φ) {c₀ : ℂ} (hc₀ : c₀ ∈ Ω)
    (hconv_plan : TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) (fun _ ↦ c₀) atTop Ω) :
    IsAttractingBasin E' f' (OnePoint.some '' Ω) := by
  have hFc₀ : F c₀ = c₀ := by
    have hF_cont : ContinuousAt F c₀ :=
      (hF_diff c₀ hc₀).differentiableAt (hΩ.isOpen.mem_nhds hc₀) |>.continuousAt
    have h1 : Tendsto (fun k ↦ F (F^[φ k] c₀)) atTop (𝓝 (F c₀)) :=
      hF_cont.tendsto.comp (hconv_plan.tendsto_at hc₀)
    have h2 : Tendsto (fun k ↦ F (F^[φ k] c₀)) atTop (𝓝 c₀) :=
      (hconv_plan.tendsto_at (hF_maps hc₀)).congr fun k ↦ by
        rw [← Function.iterate_succ_apply' F (φ k) c₀, Function.iterate_succ_apply]
    exact tendsto_nhds_unique h1 h2
  obtain ⟨p, hmaps_p, hp_diff, hp_cov, hp0⟩ := Complex.exists_isCoveringMap_zero_eq hΩ hc₀
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨G, hG_diff, hG_maps, hG0, hpG⟩ :=
    Complex.exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball
      (hF_diff.comp hp_diff hmaps_p) (hF_maps.comp hmaps_p) Subset.rfl
      hmaps_p hp_diff hp_cov h0_mem h0_mem (by simp [hp0, hFc₀])
  have hpGn : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) 1, p (G^[n] w) = F^[n] (p w) := by
    intro n
    induction n with
    | zero =>
      intro w _
      rfl
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hpG _ ((hG_maps.iterate n) hw)]
      dsimp only [Function.comp_apply]
      rw [ih w hw]
  obtain ⟨U₀, hU₀_open, hU₀_sub, h0_U₀, hU₀_inj, hpU₀_open, hs_diff⟩ :=
    localInverse_covering_ball hp_diff hp_cov ⟨0, h0_mem⟩
  change (0 : ℂ) ∈ U₀ at h0_U₀
  let s_inv : ℂ → ℂ := Function.invFunOn p U₀
  have hs_left : ∀ w ∈ U₀, s_inv (p w) = w := fun _ hw ↦ hU₀_inj.leftInvOn_invFunOn hw
  have hs_right : ∀ y ∈ p '' U₀, p (s_inv y) = y := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hs_left w hw]
  have hs_maps : MapsTo s_inv (p '' U₀) U₀ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hs_left w hw]
    exact hw
  have hs_c₀ : s_inv c₀ = 0 := by
    rw [← hp0]
    exact hs_left 0 h0_U₀
  obtain ⟨r₀, hr₀, hball_U₀⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0_U₀
  let r₁ : ℝ := min (r₀ / 2) (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (by norm_num)
  have hr₁_lt1 : r₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hp_r₁_cpt : IsCompact (p '' closedBall (0 : ℂ) r₁) :=
    (isCompact_closedBall (0 : ℂ) r₁).image_of_continuousOn
      (hp_diff.continuousOn.mono (closedBall_subset_ball hr₁_lt1))
  have hp_r₁_Ω : p '' closedBall (0 : ℂ) r₁ ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmaps_p (closedBall_subset_ball hr₁_lt1 hw)
  obtain ⟨ε₀, hε₀, hball_pU₀⟩ := Metric.isOpen_iff.mp hpU₀_open c₀ ⟨0, h0_U₀, hp0⟩
  have hunif_pr₁ : TendstoUniformlyOn (fun k y ↦ F^[φ k] y) (fun _ ↦ c₀) atTop
      (p '' closedBall (0 : ℂ) r₁) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hp_r₁_cpt).mp
      (hconv_plan.mono hp_r₁_Ω)
  have hev_G_eq : ∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℂ) r₁,
      F^[φ k] (p w) ∈ ball c₀ ε₀ ∧ G^[φ k] w = s_inv (F^[φ k] (p w)) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_pr₁ ε₀ hε₀] with k hk
    have hFk_in : ∀ w ∈ ball (0 : ℂ) r₁, F^[φ k] (p w) ∈ ball c₀ ε₀ := fun w hw ↦ by
      rw [mem_ball, dist_comm]
      exact hk (p w) ⟨w, ball_subset_closedBall hw, rfl⟩
    refine fun w hw ↦ ⟨hFk_in w hw, ?_⟩
    have : PreconnectedSpace (ball (0 : ℂ) r₁) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) r₁).isPreconnected
    let L₁ : ball (0 : ℂ) r₁ → ball (0 : ℂ) 1 :=
      fun u ↦ ⟨G^[φ k] u.val, (hG_maps.iterate (φ k)) (ball_subset_ball hr₁_lt1.le u.property)⟩
    let L₂ : ball (0 : ℂ) r₁ → ball (0 : ℂ) 1 :=
      fun u ↦ ⟨s_inv (F^[φ k] (p u.val)),
        hU₀_sub (hs_maps (hball_pU₀ (hFk_in u.val u.property)))⟩
    have hL₁_cont : Continuous L₁ := Continuous.subtype_mk
      (((iterate_diffOn_orb hG_diff hG_maps (φ k)).continuousOn.mono
        (ball_subset_ball hr₁_lt1.le)).comp_continuous continuous_subtypeVal (·.property)) _
    have hFp_cont : ContinuousOn (fun u : ℂ ↦ F^[φ k] (p u)) (ball (0 : ℂ) r₁) :=
      ((iterate_diffOn_orb hF_diff hF_maps (φ k)).continuousOn).comp
        (hp_diff.continuousOn.mono (ball_subset_ball hr₁_lt1.le))
        fun u hu ↦ hmaps_p (ball_subset_ball hr₁_lt1.le hu)
    have hL₂_cont : Continuous L₂ := Continuous.subtype_mk
      ((hs_diff.continuousOn.comp hFp_cont
        fun u hu ↦ hball_pU₀ (hFk_in u hu)).comp_continuous continuous_subtypeVal (·.property)) _
    have hcomp_eq : hmaps_p.restrict p (ball (0 : ℂ) 1) Ω ∘ L₁ =
        hmaps_p.restrict p (ball (0 : ℂ) 1) Ω ∘ L₂ := by
      ext u
      change p (G^[φ k] u.val) = p (s_inv (F^[φ k] (p u.val)))
      rw [hpGn (φ k) u.val (ball_subset_ball hr₁_lt1.le u.property),
        hs_right _ (hball_pU₀ (hFk_in u.val u.property))]
    have h0_eq : L₁ ⟨0, mem_ball_self hr₁_pos⟩ = L₂ ⟨0, mem_ball_self hr₁_pos⟩ := by
      apply Subtype.ext
      change G^[φ k] 0 = s_inv (F^[φ k] (p 0))
      rw [(deriv_iterate_fixedPt_zero hG_diff hG_maps hG0 (φ k)).1, hp0,
        Function.IsFixedPt.iterate hFc₀ (φ k), hs_c₀]
    have hL_eq : L₁ = L₂ := hp_cov.eq_of_comp_eq hL₁_cont hL₂_cont hcomp_eq
      ⟨0, mem_ball_self hr₁_pos⟩ h0_eq
    exact congrArg Subtype.val (congrFun hL_eq ⟨w, hw⟩)
  have hG_conv_r₁ : TendstoLocallyUniformlyOn (fun k w ↦ G^[φ k] w) (fun _ ↦ (0 : ℂ)) atTop
      (ball (0 : ℂ) r₁) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hs_at_c₀ : ContinuousAt s_inv c₀ :=
      (hs_diff c₀ ⟨0, h0_U₀, hp0⟩).differentiableAt (hpU₀_open.mem_nhds ⟨0, h0_U₀, hp0⟩)
        |>.continuousAt
    have hs_nhds : ball (0 : ℂ) ε ∈ 𝓝 (s_inv c₀) := by
      rw [hs_c₀]
      exact ball_mem_nhds 0 hε
    obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hs_at_c₀.eventually hs_nhds)
    filter_upwards [hev_G_eq, Metric.tendstoUniformlyOn_iff.mp hunif_pr₁ δ_s hδ_s] with
      k hk_eq hk_δ w hwK
    have hw_b : w ∈ ball (0 : ℂ) r₁ := hK_sub hwK
    have hF_in : F^[φ k] (p w) ∈ ball c₀ δ_s := by
      rw [mem_ball, dist_comm]
      exact hk_δ (p w) ⟨w, ball_subset_closedBall hw_b, rfl⟩
    have hs_lt : dist (s_inv (F^[φ k] (p w))) 0 < ε := hball_s hF_in
    rw [(hk_eq w hw_b).2, dist_comm]
    exact hs_lt
  have hder_G_zero : Tendsto (fun k ↦ deriv (G^[φ k]) 0) atTop (𝓝 0) := by
    have hconv_d := hG_conv_r₁.deriv
      (Eventually.of_forall fun k ↦
        (iterate_diffOn_orb hG_diff hG_maps (φ k)).mono (ball_subset_ball hr₁_lt1.le))
      isOpen_ball
    simpa [deriv_const] using hconv_d.tendsto_at (mem_ball_self hr₁_pos)
  have hnorm_dG_lt1 : ‖deriv G 0‖ < 1 := by
    by_contra hge1
    have hle1 : (1 : ℝ) ≤ ‖deriv G 0‖ := not_lt.mp hge1
    have hder_norm0 : Tendsto (fun k ↦ ‖deriv (G^[φ k]) 0‖) atTop (𝓝 0) := by
      simpa using hder_G_zero.norm
    have hpow_zero : Tendsto (fun k ↦ ‖deriv G 0‖ ^ φ k) atTop (𝓝 0) := by
      refine hder_norm0.congr fun k ↦ ?_
      rw [(deriv_iterate_fixedPt_zero hG_diff hG_maps hG0 (φ k)).2, norm_pow]
    obtain ⟨k, hk⟩ := (hpow_zero.eventually (gt_mem_nhds zero_lt_one)).exists
    exact (not_lt_of_ge (one_le_pow₀ hle1)) hk
  have hnot_ell : ¬ Complex.IsEllipticAut G := fun hell ↦ by
    obtain ⟨-, hG_bij, -⟩ := Complex.isEllipticAut_iff.mp hell
    let ψ_inv : ℂ → ℂ := Function.invFunOn G (ball 0 1)
    have hψ_diff : DifferentiableOn ℂ ψ_inv (ball 0 1) := by
      rw [← hG_bij.image_eq]
      exact DifferentiableOn.invFunOn hG_diff isOpen_ball hG_bij.injOn
    have hψ_maps : MapsTo ψ_inv (ball 0 1) (ball 0 1) := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hG_bij.surjOn hy
      dsimp only [ψ_inv]
      rw [hG_bij.injOn.leftInvOn_invFunOn hx]
      exact hx
    have hψ_0 : ψ_inv 0 = 0 := by
      nth_rw 1 [← hG0]
      exact hG_bij.injOn.leftInvOn_invFunOn h0_mem
    have hψ_norm_le1 : ‖deriv ψ_inv 0‖ ≤ 1 := by
      have h1 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hψ_maps h0_mem
      simpa [hψ_0] using h1
    have hψG_id : ψ_inv ∘ G =ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
      exact hG_bij.injOn.leftInvOn_invFunOn hw
    have hprod1 : deriv ψ_inv 0 * deriv G 0 = 1 := by
      have hG_at : DifferentiableAt ℂ G 0 :=
        (hG_diff 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hψ_at : DifferentiableAt ℂ ψ_inv (G 0) := by
        rw [hG0]
        exact (hψ_diff 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hd_eq := (hψ_at.hasDerivAt.comp 0 hG_at.hasDerivAt).deriv
      rw [hG0, hψG_id.deriv_eq, deriv_id 0] at hd_eq
      exact hd_eq.symm
    have hnorm1 : ‖deriv ψ_inv 0‖ * ‖deriv G 0‖ = 1 := by
      rw [← norm_mul, hprod1, norm_one]
    nlinarith [norm_nonneg (deriv G 0)]
  rcases Complex.exists_fixedPt_or_denjoy_wolff_sphere hG_diff hG_maps hnot_ell with
    ⟨z_dw, _, _, _, hG_dw⟩ | ⟨hno_fix, _⟩
  · have hzdw_0 : z_dw = 0 := tendsto_nhds_unique (hG_dw.tendsto_at h0_mem)
      (tendsto_const_nhds.congr fun n ↦
        ((deriv_iterate_fixedPt_zero hG_diff hG_maps hG0 n).1).symm)
    subst hzdw_0
    have hp_at0 : DifferentiableAt ℂ p 0 :=
      (hp_diff 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hdp0_ne : deriv p 0 ≠ 0 := by
      have hs_at_p0 : DifferentiableAt ℂ s_inv (p 0) :=
        (hs_diff (p 0) ⟨0, h0_U₀, rfl⟩).differentiableAt (hpU₀_open.mem_nhds ⟨0, h0_U₀, rfl⟩)
      have hsp_id : s_inv ∘ p =ᶠ[𝓝 0] id := by
        filter_upwards [hU₀_open.mem_nhds h0_U₀] with w hw
        exact hs_left w hw
      have hd1 := (hs_at_p0.hasDerivAt.comp 0 hp_at0.hasDerivAt).deriv
      rw [hsp_id.deriv_eq, deriv_id 0] at hd1
      exact right_ne_zero_of_mul_eq_one hd1.symm
    have hdF_eq_dG : deriv F c₀ = deriv G 0 := by
      have hG_at0 : DifferentiableAt ℂ G 0 :=
        (hG_diff 0 h0_mem).differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hF_atc₀ : DifferentiableAt ℂ F (p 0) := by
        rw [hp0]
        exact (hF_diff c₀ hc₀).differentiableAt (hΩ.isOpen.mem_nhds hc₀)
      have hp_atG0 : DifferentiableAt ℂ p (G 0) := by
        rw [hG0]
        exact hp_at0
      have hev_pG : p ∘ G =ᶠ[𝓝 0] F ∘ p := by
        filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
        exact hpG w hw
      have hd_lhs := (hp_atG0.hasDerivAt.comp 0 hG_at0.hasDerivAt).deriv
      have hd_rhs := (hF_atc₀.hasDerivAt.comp 0 hp_at0.hasDerivAt).deriv
      rw [hev_pG.deriv_eq, hd_rhs, hG0, hp0] at hd_lhs
      exact mul_left_cancel₀ hdp0_ne (hd_lhs.symm.trans (mul_comm _ _)).symm
    have hmf_lt1 : @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) f' (c₀ : OnePoint ℂ) (1 : ℂ)) < 1 := by
      have hf'_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f' (c₀ : OnePoint ℂ) :=
        hf'.mdifferentiableAt (hU'.1.subset_compl ⟨c₀, hc₀, rfl⟩)
      have hf'_c₀ : f' (c₀ : OnePoint ℂ) = (c₀ : OnePoint ℂ) := by
        rw [hF_coe c₀ hc₀, hFc₀]
      have hev_F : (fun z : ℂ ↦ OnePoint.affineChart (f' (z : OnePoint ℂ))) =ᶠ[𝓝 c₀] F := by
        filter_upwards [hΩ.isOpen.mem_nhds hc₀] with z hz
        rw [hF_coe z hz, OnePoint.affineChart_coe]
      have hmf_eq : (mfderiv 𝓘(ℂ) 𝓘(ℂ) f' (c₀ : OnePoint ℂ) (1 : ℂ) : ℂ) = deriv F c₀ :=
        (mfderiv_apply_coe_eq_deriv_orb hf'_md hf'_c₀).trans hev_F.deriv_eq
      rwa [hmf_eq, hdF_eq_dG]
    refine ⟨hU', (c₀ : OnePoint ℂ), ⟨c₀, hc₀, rfl⟩, by rw [hF_coe c₀ hc₀, hFc₀], hmf_lt1, ?_⟩
    rintro _ ⟨z, hzΩ, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Complex.surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov z hzΩ
    have hp_cont0 : ContinuousAt p 0 := hp_at0.continuousAt
    have hFn_lim : Tendsto (fun n ↦ F^[n] (p w)) atTop (𝓝 c₀) := by
      rw [← hp0]
      exact (hp_cont0.tendsto.comp (hG_dw.tendsto_at hw)).congr fun n ↦ hpGn n w hw
    exact (OnePoint.continuous_coe.continuousAt.tendsto.comp hFn_lim).congr fun n ↦
      (hFn_coe n (p w) hzΩ).symm
  · exact absurd hG0 (hno_fix 0 h0_mem)

end ConstantInteriorLimit

end Dynamics
