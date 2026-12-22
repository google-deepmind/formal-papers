module

public import PaperLib.Dynamics.Complex.ClassKClassification.PlanarOrbitLimit

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Five-Way Classification of Invariant Fatou Components for Class $\mathbb{K}$

Completes the constructive proof of the Baker–Domínguez–Herring five-way classification of
invariant Fatou components (Theorem C) for non-Möbius maps $f \in \mathbb{K}$, combining the
interior-limit engines of `PlanarOrbitLimit` with the boundary-only limit analysis and Möbius
transport back to arbitrary invariant Fatou components on `OnePoint ℂ`:

1. **Boundary-only subsequential limits**
   (`isParabolicBasin_or_isBakerDomain_of_no_interior_limit`):
   when every subsequential locally uniform limit $h$ of $f'^{[n]}|_{U'}$ avoids $U'$, open-mapping
   constancy on $U'$ shows every subsequential limit is a constant in the countable set
   $\partial U' \cap (E' \cup \mathrm{Fix}(f'))$; applying the intermediate value theorem to
   spherical distance along a continuous orbit curve $\Gamma \colon [0, \infty) \to U'$ forces
   $f'^{[n]}(z) \to z_0 \in \partial U'$ for all $z \in U'$, yielding a Baker domain ($z_0 \in E'$)
   or a parabolic basin ($z_0 \in (E')^c$).
2. **Global five-way classification (`Dynamics.bakerDominguezHerring_classification_core`)**:
   conjugating a Julia point to $\infty$, classifying the planar hyperbolic domain $\Omega$, and
   transporting all five invariant-component classes back by `Homeomorph.smul m⁻¹`.

## Main declarations

* `Dynamics.bakerDominguezHerring_classification_core`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint

/-! ### Section 1: Boundary-Only Limits Yield a Parabolic Basin or Baker Domain -/

section BoundaryOnlyLimits

private lemma mdifferentiable_smul_gl_inv (m : GL (Fin 2) ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ m • x) :=
  (contMDiff_const_smul (I := 𝓘(ℂ)) (M := OnePoint ℂ) (n := ω) m).mdifferentiable (by simp)

private lemma exists_gl_smul_eq_infty_inv (c₀ : OnePoint ℂ) :
    ∃ m : GL (Fin 2) ℂ, Homeomorph.smul m c₀ = (∞ : OnePoint ℂ) := by
  induction c₀ using OnePoint.rec with
  | infty =>
    exact ⟨1, by simp⟩
  | coe c =>
    have h12 : ((c + 1 : ℂ) : OnePoint ℂ) ≠ ((c + 2 : ℂ) : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ (by norm_num : (1 : ℂ) ≠ 2) (add_left_cancel h)
    have h1c : ((c + 1 : ℂ) : OnePoint ℂ) ≠ (c : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ one_ne_zero (add_left_cancel (h.trans (add_zero c).symm))
    have h2c : ((c + 2 : ℂ) : OnePoint ℂ) ≠ (c : OnePoint ℂ) :=
      OnePoint.coe_injective.ne fun h ↦ two_ne_zero (add_left_cancel (h.trans (add_zero c).symm))
    obtain ⟨g₀, -, -, hginf⟩ := OnePoint.exists_smul_zero_one_infty_eq h12 h1c h2c
    refine ⟨g₀⁻¹, ?_⟩
    change g₀⁻¹ • (c : OnePoint ℂ) = (∞ : OnePoint ℂ)
    rw [← hginf, inv_smul_smul]

private lemma mdifferentiableAt_coe_inv (z : ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ)) z :=
  OnePoint.mdifferentiableAt_coe_comp_iff.mpr
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id)

private lemma isOpen_image_coe_inv {S : Set ℂ} (hS : IsOpen S) :
    IsOpen (OnePoint.some '' S) := by
  have heq : OnePoint.some '' S = OnePoint.affineChart.symm '' S := by
    ext x
    simp [OnePoint.affineChart_symm_apply]
  rw [heq]
  exact OnePoint.affineChart.symm.isOpen_image_of_subset_source hS fun _ _ ↦ by simp

private lemma coe_affineChart_of_ne_infty_inv {x : OnePoint ℂ} (hx : x ≠ (∞ : OnePoint ℂ)) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => simp

private lemma not_countable_ball_complex_inv (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball c r).Countable := by
  intro hcnt
  have hinj : Function.Injective (fun t : ℝ ↦ c + (t : ℂ)) :=
    fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  have hmaps : MapsTo (fun t : ℝ ↦ c + (t : ℂ)) (Set.Ioo 0 r) (Metric.ball c r) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact ht.2
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr ((hcnt.preimage hinj).mono hmaps)
  rw [Cardinal.mk_Ioo_real hr] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma not_countable_isOpen_onePoint_inv {V : Set (OnePoint ℂ)} (hV : IsOpen V)
    (hVne : V.Nonempty) : ¬ V.Countable := by
  intro hVcnt
  obtain ⟨z, hz⟩ := hVne
  let c := chartAt ℂ z
  have hzc : z ∈ c.source := mem_chart_source ℂ z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_image_of_subset_source (hV.inter c.open_source) inter_subset_right)
    (c z) ⟨z, ⟨hz, hzc⟩, rfl⟩
  have hsub : c.symm '' Metric.ball (c z) r ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, ⟨huV, huc⟩, rfl⟩ := hball hw
    rwa [c.left_inv huc]
  have hball_t : Metric.ball (c z) r ⊆ c.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, huc⟩, rfl⟩ := hball hw
    exact c.map_source huc
  exact not_countable_ball_complex_inv (c z) hr
    ((Equiv.Set.imageOfInjOn c.symm _ (c.symm.injOn.mono hball_t)).countable_iff.mpr
      (hVcnt.mono hsub).to_subtype)

private lemma iterate_diffOn_inv {F : ℂ → ℂ} {Ω : Set ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hm : MapsTo F Ω Ω) : ∀ n : ℕ, DifferentiableOn ℂ (F^[n]) Ω
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hF.comp (iterate_diffOn_inv hF hm n) (hm.iterate n)

private lemma exists_strictMono_subseq_of_tendsto_atTop {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ StrictMono (a ∘ ν) := by
  choose N hN using fun B : ℕ ↦ eventually_atTop.mp (ha (eventually_ge_atTop B))
  let ν : ℕ → ℕ := fun k ↦ Nat.recOn k 0 fun _ prev ↦ max (prev + 1) (N (a prev + 1))
  have hν_step : ∀ k : ℕ, ν k < ν (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ν k)) (le_max_left _ _)
  have ha_step : ∀ k : ℕ, a (ν k) < a (ν (k + 1)) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (a (ν k)))
      (hN (a (ν k) + 1) (ν (k + 1)) (le_max_right _ _))
  exact ⟨ν, strictMono_nat_of_lt_succ hν_step, strictMono_nat_of_lt_succ ha_step⟩

private lemma mdifferentiableOn_boundary_limit {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {a_omit : ℂ} (ha_omit : a_omit ∉ Ω)
    {f' : OnePoint ℂ → OnePoint ℂ} {F : ℂ → ℂ}
    (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    {φ : ℕ → ℕ} {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h (OnePoint.some '' Ω))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
      (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (OnePoint.some '' Ω) := by
  have hU'_open : IsOpen (OnePoint.some '' Ω) := isOpen_image_coe_inv hΩ.isOpen
  rintro _ ⟨z₀, hz₀, rfl⟩
  by_cases hfin : h (z₀ : OnePoint ℂ) ≠ (∞ : OnePoint ℂ)
  · have hh_at : ContinuousAt (fun z : ℂ ↦ h (z : OnePoint ℂ)) z₀ :=
      ((hh_cont (z₀ : OnePoint ℂ) ⟨z₀, hz₀, rfl⟩).continuousAt
        (hU'_open.mem_nhds ⟨z₀, hz₀, rfl⟩)).comp OnePoint.continuous_coe.continuousAt
    obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem (hΩ.isOpen.mem_nhds hz₀) (hh_at.eventually (isOpen_ne.mem_nhds hfin)))
    let g_loc : ℂ → ℂ := fun z ↦ OnePoint.affineChart (h (z : OnePoint ℂ))
    have hg_cont : ContinuousOn g_loc (ball z₀ r) :=
      OnePoint.affineChart.continuousOn.comp
        ((hh_cont.comp OnePoint.continuous_coe.continuousOn
          fun z hz ↦ ⟨z, (hball_r hz).1, rfl⟩))
        fun z hz ↦ by simpa using (hball_r hz).2
    have hg_conv : TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) g_loc atTop (ball z₀ r) := by
      refine tendstoLocallyUniformlyOn_planar_of_sphere isOpen_ball hg_cont fun K hKB hK ↦ ?_
      have hunif_K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU'_open).mp hconv
        (OnePoint.some '' K) (image_mono fun z hz ↦ (hball_r (hKB hz)).1)
        (hK.image OnePoint.continuous_coe)
      rw [Metric.tendstoUniformlyOn_iff] at hunif_K ⊢
      intro ε hε
      filter_upwards [hunif_K ε hε] with k hk z hzK
      have hx := hk (z : OnePoint ℂ) ⟨z, hzK, rfl⟩
      have hg_coe : ((g_loc z : ℂ) : OnePoint ℂ) = h (z : OnePoint ℂ) :=
        coe_affineChart_of_ne_infty_inv (hball_r (hKB hzK)).2
      simpa [Function.comp_apply, hg_coe, hFn_coe (φ k) z (hball_r (hKB hzK)).1] using hx
    have hg_diff : DifferentiableOn ℂ g_loc (ball z₀ r) :=
      hg_conv.differentiableOn
        (Eventually.of_forall fun k ↦
          (iterate_diffOn_inv hF_diff hF_maps (φ k)).mono fun z hz ↦ (hball_r hz).1) isOpen_ball
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (g_loc z : OnePoint ℂ)) z₀ :=
      (mdifferentiableAt_coe_inv (g_loc z₀)).comp z₀
        (mdifferentiableAt_iff_differentiableAt.mpr
          ((hg_diff z₀ (mem_ball_self hr)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self hr))))
    have haff_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (z₀ : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by simp)
    have hcomp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((fun z : ℂ ↦ (g_loc z : OnePoint ℂ)) ∘ OnePoint.affineChart) (z₀ : OnePoint ℂ) :=
      ((OnePoint.affineChart_coe z₀).symm ▸ hg_at).comp (z₀ : OnePoint ℂ) (by simpa using haff_at)
    have hev_h : ((fun z : ℂ ↦ (g_loc z : OnePoint ℂ)) ∘ OnePoint.affineChart) =ᶠ[
        𝓝 (z₀ : OnePoint ℂ)] h := by
      filter_upwards [(isOpen_image_coe_inv isOpen_ball).mem_nhds ⟨z₀, mem_ball_self hr, rfl⟩]
        with x hx
      obtain ⟨z, hz, rfl⟩ := hx
      dsimp only [Function.comp_apply, g_loc]
      rw [OnePoint.affineChart_coe]
      exact coe_affineChart_of_ne_infty_inv (hball_r hz).2
    exact (hcomp_md.congr_of_eventuallyEq hev_h.symm).mdifferentiableWithinAt
  · push Not at hfin
    obtain ⟨m_a, hm_a⟩ := exists_gl_smul_eq_infty_inv (a_omit : OnePoint ℂ)
    let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m_a
    let ψ_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      riemannSphereEquiv.symm.trans (hm.trans riemannSphereEquiv)
    have hmz₀_fin : hm (h (z₀ : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ) := by
      rw [hfin]
      nth_rw 2 [← hm_a]
      exact hm.injective.ne (OnePoint.infty_ne_coe a_omit)
    have hh_at : ContinuousAt (fun z : ℂ ↦ hm (h (z : OnePoint ℂ))) z₀ :=
      hm.continuous.continuousAt.comp
        (((hh_cont (z₀ : OnePoint ℂ) ⟨z₀, hz₀, rfl⟩).continuousAt
          (hU'_open.mem_nhds ⟨z₀, hz₀, rfl⟩)).comp OnePoint.continuous_coe.continuousAt)
    obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem (hΩ.isOpen.mem_nhds hz₀) (hh_at.eventually (isOpen_ne.mem_nhds hmz₀_fin)))
    let G_seq : ℕ → ℂ → ℂ := fun k z ↦ OnePoint.affineChart (hm ((F^[φ k] z : ℂ) : OnePoint ℂ))
    let g_loc : ℂ → ℂ := fun z ↦ OnePoint.affineChart (hm (h (z : OnePoint ℂ)))
    have hG_fin : ∀ k : ℕ, ∀ z ∈ Ω, hm ((F^[φ k] z : ℂ) : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) :=
      fun k z hz ↦ by
        rw [← hm_a]
        exact hm.injective.ne (OnePoint.coe_injective.ne fun heq ↦
          ha_omit (heq ▸ (hF_maps.iterate (φ k)) hz))
    have hG_diff : ∀ k : ℕ, DifferentiableOn ℂ (G_seq k) (ball z₀ r) := fun k ↦
      Complex.differentiableOn_affineChart_comp isOpen_ball
        (fun z hz ↦ ((mdifferentiable_smul_gl_inv m_a _).comp z
          ((mdifferentiableAt_coe_inv (F^[φ k] z)).comp z
            (mdifferentiableAt_iff_differentiableAt.mpr
              (((iterate_diffOn_inv hF_diff hF_maps (φ k)) z (hball_r hz).1).differentiableAt
                (hΩ.isOpen.mem_nhds (hball_r hz).1))))).mdifferentiableWithinAt)
        fun z hz ↦ hG_fin k z (hball_r hz).1
    have hg_cont : ContinuousOn g_loc (ball z₀ r) :=
      OnePoint.affineChart.continuousOn.comp
        ((hm.continuous.comp_continuousOn hh_cont).comp OnePoint.continuous_coe.continuousOn
          fun z hz ↦ ⟨z, (hball_r hz).1, rfl⟩)
        fun z hz ↦ by simpa using (hball_r hz).2
    have hg_conv : TendstoLocallyUniformlyOn G_seq g_loc atTop (ball z₀ r) := by
      refine tendstoLocallyUniformlyOn_planar_of_sphere isOpen_ball hg_cont fun K hKB hK ↦ ?_
      have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      have hunif_K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU'_open).mp hconv
        (OnePoint.some '' K) (image_mono fun z hz ↦ (hball_r (hKB hz)).1)
        (hK.image OnePoint.continuous_coe)
      rw [Metric.tendstoUniformlyOn_iff] at hunif_K ⊢
      intro ε hε
      obtain ⟨δ, hδ, hψ_uc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous ψ_sph.continuous) ε hε
      filter_upwards [hunif_K δ hδ] with k hk z hzK
      have hz_b : z ∈ ball z₀ r := hKB hzK
      have hx := hψ_uc (hk (z : OnePoint ℂ) ⟨z, hzK, rfl⟩)
      have hg_coe : ((g_loc z : ℂ) : OnePoint ℂ) = hm (h (z : OnePoint ℂ)) :=
        coe_affineChart_of_ne_infty_inv (hball_r hz_b).2
      have hG_coe : ((G_seq k z : ℂ) : OnePoint ℂ) = hm (f'^[φ k] (z : OnePoint ℂ)) := by
        rw [hFn_coe (φ k) z (hball_r hz_b).1]
        exact coe_affineChart_of_ne_infty_inv (hG_fin k z (hball_r hz_b).1)
      simpa [ψ_sph, Function.comp_apply, hg_coe, hG_coe] using hx
    have hg_diff : DifferentiableOn ℂ g_loc (ball z₀ r) :=
      hg_conv.differentiableOn (Eventually.of_forall hG_diff) isOpen_ball
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z : ℂ ↦ Homeomorph.smul m_a⁻¹ (g_loc z : OnePoint ℂ)) z₀ :=
      (mdifferentiable_smul_gl_inv m_a⁻¹ _).comp z₀
        ((mdifferentiableAt_coe_inv (g_loc z₀)).comp z₀
          (mdifferentiableAt_iff_differentiableAt.mpr
            ((hg_diff z₀ (mem_ball_self hr)).differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_self hr)))))
    have haff_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (z₀ : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by simp)
    have hcomp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((fun z : ℂ ↦ Homeomorph.smul m_a⁻¹ (g_loc z : OnePoint ℂ)) ∘ OnePoint.affineChart)
        (z₀ : OnePoint ℂ) :=
      ((OnePoint.affineChart_coe z₀).symm ▸ hg_at).comp (z₀ : OnePoint ℂ) (by simpa using haff_at)
    have hev_h : ((fun z : ℂ ↦ Homeomorph.smul m_a⁻¹ (g_loc z : OnePoint ℂ)) ∘
        OnePoint.affineChart) =ᶠ[𝓝 (z₀ : OnePoint ℂ)] h := by
      filter_upwards [(isOpen_image_coe_inv isOpen_ball).mem_nhds ⟨z₀, mem_ball_self hr, rfl⟩]
        with x hx
      obtain ⟨z, hz, rfl⟩ := hx
      dsimp only [Function.comp_apply, g_loc]
      rw [OnePoint.affineChart_coe, coe_affineChart_of_ne_infty_inv (hball_r hz).2]
      change m_a⁻¹ • (m_a • h (z : OnePoint ℂ)) = h (z : OnePoint ℂ)
      exact inv_smul_smul m_a _
    exact (hcomp_md.congr_of_eventuallyEq hev_h.symm).mdifferentiableWithinAt

private lemma const_and_frontier_of_no_interior_limit
    {E' : Set (OnePoint ℂ)} {f' : OnePoint ℂ → OnePoint ℂ} (hf' : IsClassK E' f')
    {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω) {a_omit : ℂ} (ha_omit : a_omit ∉ Ω)
    (hU' : IsInvariantFatouComponent E' f' (OnePoint.some '' Ω))
    {F : ℂ → ℂ} (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    {φ : ℕ → ℕ} {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h (OnePoint.some '' Ω))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
      (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω))
    (hdisj : ∀ x ∈ OnePoint.some '' Ω, h x ∉ OnePoint.some '' Ω) :
    ∃ w ∈ frontier (OnePoint.some '' Ω),
      (w ∈ E' ∨ (w ∈ (E')ᶜ ∧ f' w = w)) ∧ ∀ x ∈ OnePoint.some '' Ω, h x = w := by
  let U' : Set (OnePoint ℂ) := OnePoint.some '' Ω
  have hU'_open : IsOpen U' := hU'.1.isOpen
  have hh_fr : ∀ x ∈ U', h x ∈ frontier U' := fun x hx ↦ by
    have hlim : Tendsto (fun k ↦ f'^[φ k] x) atTop (𝓝 (h x)) := by
      simpa [Function.comp_def] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp (hconv.tendsto_at hx)
    have hcl : h x ∈ closure U' :=
      mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ hU'.2.iterate (φ k) hx)
    rw [frontier, hU'_open.interior_eq]
    exact ⟨hcl, hdisj x hx⟩
  have hint_fr : interior (frontier U') = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy_int
    have hy_nhds : frontier U' ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy_int
    have hy_cl : y ∈ closure U' := (interior_subset hy_int).1
    obtain ⟨u, hu_fr, hu_U'⟩ := mem_closure_iff_nhds.mp hy_cl (frontier U') hy_nhds
    rw [frontier, hU'_open.interior_eq] at hu_fr
    exact hu_fr.2 hu_U'
  have hh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U' :=
    mdifferentiableOn_boundary_limit hΩ ha_omit hF_maps hF_diff hFn_coe hh_cont hconv
  obtain ⟨u₀, hu₀⟩ := hU'.1.nonempty
  have hh_const : ∀ x ∈ U', h x = h u₀ := by
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨u₁, hu₁, hne⟩ := hnot_all
    have hfib_cnt : {x ∈ U' | h x = h u₀}.Countable := by
      rcases eqOn_or_countable_eq_of_mdifferentiableOn hU'_open hU'.1.isConnected.isPreconnected
        hh_md (mdifferentiable_const (c := h u₀)).mdifferentiableOn with heq | hcnt
      · exact absurd (heq hu₁) hne
      · exact hcnt
    have hnot_ec : ¬ EventuallyConst h (𝓝 u₀) := fun hec ↦ by
      obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hec
      have hc_eq : c = h u₀ := hc.self_of_nhds.symm
      subst hc_eq
      obtain ⟨V, hV_sub, hV_open, hu₀V⟩ :=
        _root_.mem_nhds_iff.mp (inter_mem (hU'_open.mem_nhds hu₀) hc)
      have hV_fib : V ⊆ {x ∈ U' | h x = h u₀} := fun x hxV ↦
        ⟨(hV_sub hxV).1, (hV_sub hxV).2⟩
      exact not_countable_isOpen_onePoint_inv hV_open ⟨u₀, hu₀V⟩ (hfib_cnt.mono hV_fib)
    have hnhds_le : 𝓝 (h u₀) ≤ Filter.map h (𝓝 u₀) :=
      TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst
        (Filter.mem_of_superset (hU'_open.mem_nhds hu₀) fun x hx ↦
          (hh_md x hx).mdifferentiableAt (hU'_open.mem_nhds hx)) hnot_ec
    have himg_nhds : h '' U' ∈ 𝓝 (h u₀) :=
      hnhds_le (mem_map.mpr
        (Filter.mem_of_superset (hU'_open.mem_nhds hu₀) (subset_preimage_image h U')))
    have hfr_nhds : frontier U' ∈ 𝓝 (h u₀) :=
      Filter.mem_of_superset himg_nhds fun _ ⟨x, hx, hxh⟩ ↦ hxh ▸ hh_fr x hx
    have hmem_int : h u₀ ∈ interior (frontier U') := mem_interior_iff_mem_nhds.mpr hfr_nhds
    rw [hint_fr] at hmem_int
    exact hmem_int
  let w : OnePoint ℂ := h u₀
  refine ⟨w, hh_fr u₀ hu₀, ?_, hh_const⟩
  by_cases hw_E : w ∈ E'
  · exact Or.inl hw_E
  · refine Or.inr ⟨hw_E, ?_⟩
    have hu₀_lim : Tendsto (fun k ↦ f'^[φ k] u₀) atTop (𝓝 w) := by
      simpa [Function.comp_def, w] using
        riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
          (hconv.tendsto_at hu₀)
    have hfu₀_lim : Tendsto (fun k ↦ f'^[φ k] (f' u₀)) atTop (𝓝 w) := by
      have h1 : Tendsto (fun k ↦ f'^[φ k] (f' u₀)) atTop (𝓝 (h (f' u₀))) := by
        simpa [Function.comp_def] using
          riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
            (hconv.tendsto_at (hU'.2 hu₀))
      rwa [hh_const (f' u₀) (hU'.2 hu₀)] at h1
    have hf_cont_w : ContinuousAt f' w := hf'.continuousAt hw_E
    have hlhs : Tendsto (fun k ↦ f' (f'^[φ k] u₀)) atTop (𝓝 (f' w)) :=
      hf_cont_w.tendsto.comp hu₀_lim
    have hrhs : Tendsto (fun k ↦ f' (f'^[φ k] u₀)) atTop (𝓝 w) :=
      hfu₀_lim.congr fun k ↦ by
        rw [← Function.iterate_succ_apply' f' (φ k) u₀, Function.iterate_succ_apply]
    exact tendsto_nhds_unique hlhs hrhs

private lemma tendsto_atTop_of_countable_seq_cluster {M : Type*} [MetricSpace M] [CompactSpace M]
    {γ : ℝ → M} (hγ_cont : ContinuousOn γ (Set.Ici 0)) {S : Set M} (hS_cnt : S.Countable)
    (hcluster_S : ∀ (τ : ℕ → ℝ) (y : M),
      Tendsto τ atTop atTop → Tendsto (γ ∘ τ) atTop (𝓝 y) → y ∈ S) :
    ∃ y₀ ∈ S, Tendsto γ atTop (𝓝 y₀) := by
  obtain ⟨y₀, -, φ, hφ, hy₀_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n : ℕ ↦ mem_univ (γ (n : ℝ)))
  have hφ_top : Tendsto (fun k : ℕ ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hy₀_S : y₀ ∈ S := hcluster_S (fun k ↦ (φ k : ℝ)) y₀ hφ_top hy₀_lim
  refine ⟨y₀, hy₀_S, ?_⟩
  by_contra hnot_lim
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨ε₀, hε₀, hex_far⟩ := hnot_lim
  have hIoo_sub : Set.Ioo (0 : ℝ) ε₀ ⊆ (fun y : M ↦ dist y y₀) '' S := by
    intro r ⟨hr_pos, hr_lt⟩
    have hex_t : ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) ≤ t ∧ dist (γ t) y₀ = r := fun N ↦ by
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hy₀_lim r hr_pos
      let k : ℕ := max N K₀
      let a : ℝ := (φ k : ℝ)
      have ha_ge_N : (N : ℝ) ≤ a :=
        Nat.cast_le.mpr ((le_max_left N K₀).trans (hφ.id_le k))
      have ha_nonneg : 0 ≤ a := (Nat.cast_nonneg N).trans ha_ge_N
      have hda_lt : dist (γ a) y₀ < r := hK₀ k (le_max_right N K₀)
      obtain ⟨b, hab, hdb_ge⟩ := hex_far a
      have hd_cont : ContinuousOn (fun t : ℝ ↦ dist (γ t) y₀) (Set.Icc a b) := fun t ht ↦
        Tendsto.dist (hγ_cont t (ha_nonneg.trans ht.1) |>.mono
          fun _ h ↦ ha_nonneg.trans h.1) tendsto_const_nhds
      have hr_in : r ∈ Set.Icc (dist (γ a) y₀) (dist (γ b) y₀) :=
        ⟨hda_lt.le, hr_lt.le.trans hdb_ge⟩
      obtain ⟨t, ht_Icc, hdt_eq⟩ := intermediate_value_Icc hab hd_cont hr_in
      exact ⟨t, ha_ge_N.trans ht_Icc.1, hdt_eq⟩
    choose t_seq ht_ge hdt_eq using hex_t
    have ht_top : Tendsto t_seq atTop atTop :=
      tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
    obtain ⟨y_r, -, ψ, hψ_mono, hy_r_lim⟩ :=
      isCompact_univ.isSeqCompact (fun N : ℕ ↦ mem_univ (γ (t_seq N)))
    have hy_r_S : y_r ∈ S :=
      hcluster_S (t_seq ∘ ψ) y_r (ht_top.comp hψ_mono.tendsto_atTop) hy_r_lim
    have hdist_yr : dist y_r y₀ = r := by
      have hd_lim : Tendsto (fun j ↦ dist (γ (t_seq (ψ j))) y₀) atTop (𝓝 (dist y_r y₀)) :=
        hy_r_lim.dist tendsto_const_nhds
      have hd_const : Tendsto (fun j ↦ dist (γ (t_seq (ψ j))) y₀) atTop (𝓝 r) :=
        tendsto_const_nhds.congr fun j ↦ (hdt_eq (ψ j)).symm
      exact tendsto_nhds_unique hd_lim hd_const
    exact ⟨y_r, hy_r_S, hdist_yr⟩
  have hcnt_img : ((fun y : M ↦ dist y y₀) '' S).Countable := hS_cnt.image _
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr (hcnt_img.mono hIoo_sub)
  rw [Cardinal.mk_Ioo_real hε₀] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma isParabolicBasin_or_isBakerDomain_of_no_interior_limit
    {E' : Set (OnePoint ℂ)} {f' : OnePoint ℂ → OnePoint ℂ}
    (hf' : IsClassK E' f') (hnm' : ¬ IsMobiusSphere f')
    {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω) {a_omit : ℂ} (ha_omit : a_omit ∉ Ω)
    (hU' : IsInvariantFatouComponent E' f' (OnePoint.some '' Ω))
    {F : ℂ → ℂ} (hF_maps : MapsTo F Ω Ω) (hF_diff : DifferentiableOn ℂ F Ω)
    (hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ))
    (hno_int : ∀ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
      StrictMono φ → ContinuousOn h (OnePoint.some '' Ω) →
      TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
        (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω) →
      ∀ x ∈ OnePoint.some '' Ω, h x ∉ OnePoint.some '' Ω) :
    IsParabolicBasin E' f' (OnePoint.some '' Ω) ∨ IsBakerDomain E' f' (OnePoint.some '' Ω) := by
  let U' : Set (OnePoint ℂ) := OnePoint.some '' Ω
  have hN_U' : IsNormalIterateOn E' f' U' :=
    (isNormalIterateOn_sphereFatouSet E' f').mono hU'.1.subset_sphereFatouSet
  have hΩ_pc : IsPathConnected Ω :=
    hΩ.isOpen.isConnected_iff_isPathConnected.mp hΩ.isConnected
  have hU'_pc : IsPathConnected U' := hΩ_pc.image OnePoint.continuous_coe
  obtain ⟨u₀, hu₀⟩ := hU'.1.nonempty
  obtain ⟨p_path, hp_mem⟩ := hU'_pc.joinedIn u₀ hu₀ (f' u₀) (hU'.2 hu₀)
  let clampI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let Γ : ℝ → OnePoint ℂ := fun s ↦ f'^[Nat.floor s] (p_path (clampI (s - (Nat.floor s : ℝ))))
  have hfn_cont : ∀ n : ℕ, ContinuousOn (f'^[n]) U' := fun n ↦ by
    have heq : ContinuousOn (riemannSphereEquiv ∘ f'^[n]) U' := fun x hx ↦
      (hN_U'.equicontinuousOn x hx).continuousWithinAt n
    exact (riemannSphereEquiv.symm.continuous.comp_continuousOn heq).congr
      fun _ _ ↦ (riemannSphereEquiv.left_inv _).symm
  have hΓ_piece : ∀ n : ℕ, EqOn Γ (fun s ↦ f'^[n] (p_path (clampI (s - (n : ℝ)))))
      (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun n s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have hfl : Nat.floor s = n :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, hlt⟩
      simp [Γ, hfl]
    · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
        rw [← Nat.cast_succ, Nat.floor_natCast]
      have h0 : clampI (((n : ℝ) + 1) - ((n + 1 : ℕ) : ℝ)) = 0 := by
        ext
        simp [clampI]
      have h1 : clampI (((n : ℝ) + 1) - (n : ℝ)) = 1 := by
        ext
        simp [clampI]
      simp only [Γ, hfl, h0, h1, Path.source, Path.target, Function.iterate_succ_apply]
  have hΓ_cont_piece : ∀ n : ℕ, ContinuousOn Γ (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun n ↦
    ((hfn_cont n).comp
      ((p_path.continuous.comp
        (continuous_projIcc.comp (continuous_id.sub continuous_const))).continuousOn)
      fun _ _ ↦ hp_mem _).congr (hΓ_piece n)
  have hΓ_cont : ContinuousOn Γ (Set.Ici 0) := by
    intro s hs
    let n : ℕ := Nat.floor s
    have hs_lt : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
    by_cases h0 : n = 0
    · have hs_lt1 : s < 1 := by simpa [h0] using hs_lt
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] s := by
        refine Metric.mem_nhdsWithin_iff.mpr ?_
        refine ⟨(1 - s) / 2, by linarith, fun y ⟨hy_ball, hy_ge⟩ ↦ ⟨hy_ge, ?_⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
        linarith
      have hsub_icc : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) := by
        intro x hx
        simp only [Nat.cast_zero, zero_add]
        exact hx
      exact (((hΓ_cont_piece 0).mono hsub_icc).continuousWithinAt
        ⟨hs, hs_lt1.le⟩).mono_of_mem_nhdsWithin hmem
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hs_ge : (n : ℝ) ≤ s := Nat.floor_le hs
      have hs_ge' : (m : ℝ) + 1 ≤ s := by
        have hcast : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hm]
        push_cast at hcast
        linarith
      have hs_lt' : s < (m : ℝ) + 2 := by
        have hcast : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hm]
        push_cast at hcast
        linarith
      have hcomb : ContinuousOn Γ (Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1)) :=
        (hΓ_cont_piece m).union_of_isClosed (hΓ_cont_piece (m + 1)) isClosed_Icc isClosed_Icc
      have hunion_eq : Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) =
          Set.Icc (m : ℝ) ((m : ℝ) + 2) := by
        ext x
        push_cast
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          rcases le_total x ((m : ℝ) + 1) with hle | hge
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hge, by linarith⟩
      rw [hunion_eq] at hcomb
      have hs_in : s ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2) := ⟨by linarith, hs_lt'⟩
      exact (hcomb.continuousAt (Icc_mem_nhds hs_in.1 hs_in.2)).continuousWithinAt
  have hΓ_nat : ∀ n : ℕ, Γ (n : ℝ) = f'^[n] u₀ := fun n ↦ by
    have h0 : clampI 0 = 0 := by
      ext
      simp [clampI]
    simp [Γ, Nat.floor_natCast, h0]
  let B_set : Set (OnePoint ℂ) :=
    frontier U' ∩ (E' ∪ {z ∈ (E')ᶜ | f' z = z})
  have hB_cnt : B_set.Countable := by
    have hfix_sub : {z ∈ (E')ᶜ | f' z = z} ⊆ {z ∈ iterateDom E' f' 1 | f'^[1] z = z} :=
      fun z ⟨hzEc, hzfix⟩ ↦
        ⟨mem_iterateDom_iff.mpr fun i hi ↦ by
          have hi0 : i = 0 := by omega
          simpa [hi0] using hzEc, hzfix⟩
    exact ((hf'.countable.union
      ((hf'.countable_fixedPts_iterateDom hnm' le_rfl).mono hfix_sub))).mono inter_subset_right
  let M_sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M_sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcluster_B : ∀ (τ : ℕ → ℝ) (y : M_sph),
      Tendsto τ atTop atTop → Tendsto ((riemannSphereEquiv ∘ Γ) ∘ τ) atTop (𝓝 y) →
      y ∈ riemannSphereEquiv '' B_set := by
    intro τ y hτ_top hy_lim
    let n_seq : ℕ → ℕ := fun j ↦ Nat.floor (τ j)
    have hn_top : Tendsto n_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [hτ_top (eventually_ge_atTop (b : ℝ))] with j hj
      exact Nat.le_floor hj
    obtain ⟨ν, hν_mono, hnν_mono⟩ := exists_strictMono_subseq_of_tendsto_atTop hn_top
    obtain ⟨ψ, h_sub, hψ_mono, hh_cont, hh_conv⟩ :=
      hN_U'.exists_tendstoLocallyUniformlyOn hU'.1.isOpen (n_seq ∘ ν)
    have hh_disj := hno_int (n_seq ∘ ν ∘ ψ) h_sub (hnν_mono.comp hψ_mono) hh_cont hh_conv
    obtain ⟨w_star, hw_fr, hw_cases, hh_eq⟩ :=
      const_and_frontier_of_no_interior_limit hf' hΩ ha_omit hU' hF_maps hF_diff hFn_coe hh_cont
        hh_conv hh_disj
    have hK_path_cpt : IsCompact (Set.range p_path) := isCompact_range p_path.continuous
    have hK_path_U' : Set.range p_path ⊆ U' := by
      rintro _ ⟨t, rfl⟩
      exact hp_mem t
    have hunif_path := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU'.1.isOpen).mp hh_conv
      (Set.range p_path) hK_path_U' hK_path_cpt
    have hγ_sub_w : Tendsto (fun r ↦ riemannSphereEquiv (Γ (τ (ν (ψ r))))) atTop
        (𝓝 (riemannSphereEquiv w_star)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_path ε hε)
      refine ⟨R₀, fun r hr ↦ ?_⟩
      let x_r : OnePoint ℂ :=
        p_path (clampI (τ (ν (ψ r)) - (Nat.floor (τ (ν (ψ r))) : ℝ)))
      have hx_mem : x_r ∈ Set.range p_path := ⟨_, rfl⟩
      have hd := hR₀ r hr x_r hx_mem
      rw [dist_comm]
      simpa [Γ, n_seq, x_r, Function.comp_apply, hh_eq x_r (hK_path_U' hx_mem)] using hd
    have hγ_sub_y : Tendsto (fun r ↦ riemannSphereEquiv (Γ (τ (ν (ψ r))))) atTop (𝓝 y) :=
      hy_lim.comp (hν_mono.comp hψ_mono).tendsto_atTop
    have hy_eq : y = riemannSphereEquiv w_star := tendsto_nhds_unique hγ_sub_y hγ_sub_w
    exact ⟨w_star, ⟨hw_fr, hw_cases⟩, hy_eq.symm⟩
  obtain ⟨y₀, ⟨z₀_lim, ⟨hz₀_fr, hz₀_cases⟩, rfl⟩, hγ_lim⟩ :=
    tendsto_atTop_of_countable_seq_cluster
      (riemannSphereEquiv.continuous.comp_continuousOn hΓ_cont) (hB_cnt.image riemannSphereEquiv)
      hcluster_B
  have hΓ_lim : Tendsto Γ atTop (𝓝 z₀_lim) := by
    simpa [Function.comp_def] using
      riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp hγ_lim
  have hu₀_lim : Tendsto (fun n : ℕ ↦ f'^[n] u₀) atTop (𝓝 z₀_lim) :=
    (hΓ_lim.comp tendsto_natCast_atTop_atTop).congr hΓ_nat
  have hlim_all : ∀ z ∈ U', Tendsto (fun n ↦ f'^[n] z) atTop (𝓝 z₀_lim) := fun z hz ↦ by
    by_contra hnot_z
    have hnot_sph : ¬ Tendsto (fun n ↦ riemannSphereEquiv (f'^[n] z)) atTop
        (𝓝 (riemannSphereEquiv z₀_lim)) := fun h ↦
      hnot_z (by
        simpa [Function.comp_def] using
          riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp h)
    rw [Metric.tendsto_atTop] at hnot_sph
    push Not at hnot_sph
    obtain ⟨ε, hε, hex_far⟩ := hnot_sph
    choose N_far hN_ge hN_dist using hex_far
    let k_seq : ℕ → ℕ := fun j ↦ Nat.recOn j (N_far 0) fun _ prev ↦ N_far (prev + 1)
    have hk_step : ∀ j : ℕ, k_seq j < k_seq (j + 1) := fun j ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (k_seq j)) (hN_ge (k_seq j + 1))
    have hk_mono : StrictMono k_seq := strictMono_nat_of_lt_succ hk_step
    have hk_dist : ∀ j : ℕ, ε ≤ dist (riemannSphereEquiv (f'^[k_seq j] z))
        (riemannSphereEquiv z₀_lim) := by
      intro j
      cases j with
      | zero => exact hN_dist 0
      | succ n => exact hN_dist (k_seq n + 1)
    obtain ⟨ψ, h_sub, hψ_mono, hh_cont, hh_conv⟩ :=
      hN_U'.exists_tendstoLocallyUniformlyOn hU'.1.isOpen k_seq
    have hh_disj := hno_int (k_seq ∘ ψ) h_sub (hk_mono.comp hψ_mono) hh_cont hh_conv
    obtain ⟨w_sub, -, -, hh_eq⟩ :=
      const_and_frontier_of_no_interior_limit hf' hΩ ha_omit hU' hF_maps hF_diff hFn_coe hh_cont
        hh_conv hh_disj
    have hw_eq_z₀ : w_sub = z₀_lim := by
      have h1 : Tendsto (fun r ↦ f'^[k_seq (ψ r)] u₀) atTop (𝓝 w_sub) := by
        rw [← hh_eq u₀ hu₀]
        simpa [Function.comp_def] using
          riemannSphereEquiv.symm.continuous.continuousAt.tendsto.comp
            (hh_conv.tendsto_at hu₀)
      have h2 : Tendsto (fun r ↦ f'^[k_seq (ψ r)] u₀) atTop (𝓝 z₀_lim) :=
        hu₀_lim.comp (hk_mono.comp hψ_mono).tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hz_sub_lim : Tendsto (fun r ↦ riemannSphereEquiv (f'^[k_seq (ψ r)] z)) atTop
        (𝓝 (riemannSphereEquiv z₀_lim)) := by
      simpa [Function.comp_apply, hh_eq z hz, hw_eq_z₀] using hh_conv.tendsto_at hz
    obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp hz_sub_lim ε hε
    exact (not_lt_of_ge (hk_dist (ψ r₀))) (hr₀ r₀ le_rfl)
  rcases hz₀_cases with hz₀_E | ⟨hz₀_Ec, hz₀_fix⟩
  · exact Or.inr (isBakerDomain_iff.mpr ⟨hU', z₀_lim, ⟨hz₀_fr, hz₀_E⟩, hlim_all⟩)
  · exact Or.inl (isParabolicBasin_iff.mpr ⟨hU', z₀_lim, ⟨hz₀_fr, hz₀_Ec⟩, hz₀_fix, hlim_all⟩)

end BoundaryOnlyLimits

/-! ### Section 2: Core Five-Way Classification Theorem -/

/-- **Core Baker–Domínguez–Herring Five-Way Classification of Invariant Fatou Components**: every
invariant Fatou component $U$ of a non-Möbius map $f \in \mathbb{K}$ with singularity set $E$ is an
attracting basin, a parabolic basin, a Siegel disk, a Herman ring, or a Baker domain. -/
theorem bakerDominguezHerring_classification_core
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    (hU : IsInvariantFatouComponent E f U) :
    IsAttractingBasin E f U ∨ IsParabolicBasin E f U ∨ IsSiegelDisk E f U ∨
      IsHermanRing E f U ∨ IsBakerDomain E f U := by
  classical
  -- Step 1: Conjugate a point `q_∞ ∈ sphereJuliaSet E f` to `∞` by `m : GL (Fin 2) ℂ`.
  obtain ⟨q_inf, hq_inf⟩ := (hf.infinite_sphereJuliaSet hnm).nonempty
  obtain ⟨m, hm_q⟩ := exists_gl_smul_eq_infty_inv q_inf
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m
  let E' : Set (OnePoint ℂ) := hm '' E
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  let U' : Set (OnePoint ℂ) := hm '' U
  have hf' : IsClassK E' f' := hf.conj_smul m
  have hnm' : ¬ IsMobiusSphere f' := fun h ↦ hnm ((isMobiusSphere_conj_smul_iff m).mp h)
  have hU' : IsInvariantFatouComponent E' f' U' := hU.conj_smul m
  have hinf_J' : (∞ : OnePoint ℂ) ∈ sphereJuliaSet E' f' := by
    rw [sphereJuliaSet_conj_smul E f m]
    exact ⟨q_inf, hq_inf, hm_q⟩
  have hinf_not_U' : (∞ : OnePoint ℂ) ∉ U' := fun hmem ↦
    hinf_J' (hU'.1.subset_sphereFatouSet hmem)
  -- Step 2: Identify `U' = OnePoint.some '' Ω` for a planar hyperbolic domain `Ω ⊆ ℂ`.
  let Ω : Set ℂ := OnePoint.some ⁻¹' U'
  have hU'_eq : U' = OnePoint.some '' Ω := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp [hinf_not_U', OnePoint.coe_ne_infty]
    | coe z =>
      simp [Ω]
  have hΩ_open : IsOpen Ω := hU'.1.isOpen.preimage OnePoint.continuous_coe
  have hΩ_conn : IsConnected Ω := by
    have hΩ_img : OnePoint.affineChart '' U' = Ω := by
      rw [hU'_eq]
      ext z
      simp
    rw [← hΩ_img]
    exact hU'.1.isConnected.image OnePoint.affineChart
      (OnePoint.affineChart.continuousOn.mono fun x hx ↦ by
        have hne : x ≠ (∞ : OnePoint ℂ) := fun hinf ↦ hinf_not_U' (hinf ▸ hx)
        simpa using hne)
  have hex_two : ∃ a b : ℂ, a ≠ b ∧ a ∉ Ω ∧ b ∉ Ω := by
    have hdiff_inf : (sphereJuliaSet E' f' \ {(∞ : OnePoint ℂ)}).Infinite :=
      (hf'.infinite_sphereJuliaSet hnm').sdiff (finite_singleton _)
    let emb := hdiff_inf.natEmbedding _
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp (emb 0).property.2
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp (emb 1).property.2
    have hab : a ≠ b := fun h ↦ (by decide : (0 : ℕ) ≠ 1) (emb.injective (Subtype.ext (by
      rw [← ha, ← hb, h])))
    have haΩ : a ∉ Ω := fun hmem ↦ (emb 0).property.1 (ha ▸ hU'.1.subset_sphereFatouSet hmem)
    have hbΩ : b ∉ Ω := fun hmem ↦ (emb 1).property.1 (hb ▸ hU'.1.subset_sphereFatouSet hmem)
    exact ⟨a, b, hab, haΩ, hbΩ⟩
  obtain ⟨a_omit, b_omit, hab_omit, ha_omit, hb_omit⟩ := hex_two
  have hΩ : Complex.IsHyperbolicDomain Ω :=
    Complex.isHyperbolicDomain_of_omits_two hΩ_open hΩ_conn hab_omit ha_omit hb_omit
  -- Step 3: Planar restriction `F : Ω → Ω` of `f'`.
  let F : ℂ → ℂ := fun z ↦ OnePoint.affineChart (f' (z : OnePoint ℂ))
  have hF_coe : ∀ z ∈ Ω, f' (z : OnePoint ℂ) = (F z : OnePoint ℂ) := fun z hz ↦ by
    have hf'_mem : f' (z : OnePoint ℂ) ∈ U' := hU'.2 hz
    exact (coe_affineChart_of_ne_infty_inv fun hinf ↦ hinf_not_U' (hinf ▸ hf'_mem)).symm
  have hF_maps : MapsTo F Ω Ω := fun z hz ↦ by
    change ((F z : ℂ) : OnePoint ℂ) ∈ U'
    rw [← hF_coe z hz]
    exact hU'.2 hz
  have hFn_coe : ∀ n : ℕ, ∀ z ∈ Ω, f'^[n] (z : OnePoint ℂ) = (F^[n] z : OnePoint ℂ) := by
    intro n
    induction n with
    | zero =>
      intro z _
      rfl
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hz,
        hF_coe _ ((hF_maps.iterate n) hz)]
  have hF_diff : DifferentiableOn ℂ F Ω :=
    Complex.differentiableOn_affineChart_comp hΩ_open
      (fun z hz ↦ ((hf'.mdifferentiableAt (hU'.1.subset_compl hz)).comp z
        (mdifferentiableAt_coe_inv z)).mdifferentiableWithinAt)
      fun z hz hinf ↦ hinf_not_U' (hinf ▸ hU'.2 hz)
  have hU'_img : IsInvariantFatouComponent E' f' (OnePoint.some '' Ω) := hU'_eq ▸ hU'
  -- Step 4: Three-way classification on `(E', f', OnePoint.some '' Ω)`.
  have hclass' :
      IsAttractingBasin E' f' U' ∨ IsParabolicBasin E' f' U' ∨ IsSiegelDisk E' f' U' ∨
        IsHermanRing E' f' U' ∨ IsBakerDomain E' f' U' := by
    rw [hU'_eq]
    by_cases hcase1 : ∃ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
        StrictMono φ ∧ ContinuousOn h (OnePoint.some '' Ω) ∧
        TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
          (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω) ∧
        (h '' (OnePoint.some '' Ω) ∩ OnePoint.some '' Ω).Nonempty ∧
        ∃ x₁ ∈ OnePoint.some '' Ω, ∃ x₂ ∈ OnePoint.some '' Ω, h x₁ ≠ h x₂
    · obtain ⟨φ, h, hφ, hh_cont, hconv, hmeet, x₁, hx₁, x₂, hx₂, hne12⟩ := hcase1
      obtain ⟨hh_maps, hh_coe, hh_diff, hconv_plan⟩ :=
        planar_limit_of_meets_component hΩ hF_maps hF_diff hFn_coe hh_cont hconv hmeet
      obtain ⟨z₁, hz₁, rfl⟩ := hx₁
      obtain ⟨z₂, hz₂, rfl⟩ := hx₂
      have hnc : ∃ u₁ ∈ Ω, ∃ u₂ ∈ Ω,
          OnePoint.affineChart (h (u₁ : OnePoint ℂ)) ≠
            OnePoint.affineChart (h (u₂ : OnePoint ℂ)) :=
        ⟨z₁, hz₁, z₂, hz₂, fun heq ↦ hne12 (by
          dsimp only at hh_coe
          rw [← hh_coe z₁ hz₁, ← hh_coe z₂ hz₂, heq])⟩
      rcases isSiegelDisk_or_isHermanRing_of_nonconst_limit hf' hnm' hΩ hU'_img hF_maps hF_diff
          hF_coe hFn_coe hφ hh_maps hh_diff hconv_plan hnc with hS | hH
      · exact Or.inr (Or.inr (Or.inl hS))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hH)))
    · by_cases hcase2 : ∃ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
          StrictMono φ ∧ ContinuousOn h (OnePoint.some '' Ω) ∧
          TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
            (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω) ∧
          (h '' (OnePoint.some '' Ω) ∩ OnePoint.some '' Ω).Nonempty
      · obtain ⟨φ, h, hφ, hh_cont, hconv, hmeet⟩ := hcase2
        obtain ⟨hh_maps, hh_coe, -, hconv_plan⟩ :=
          planar_limit_of_meets_component hΩ hF_maps hF_diff hFn_coe hh_cont hconv hmeet
        obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
        let c₀ : ℂ := OnePoint.affineChart (h (z₀ : OnePoint ℂ))
        have hc₀ : c₀ ∈ Ω := hh_maps hz₀
        have hh_const : ∀ z ∈ Ω, OnePoint.affineChart (h (z : OnePoint ℂ)) = c₀ := fun z hz ↦ by
          by_contra hne_c₀
          refine hcase1 ⟨φ, h, hφ, hh_cont, hconv, hmeet, (z : OnePoint ℂ), ⟨z, hz, rfl⟩,
            (z₀ : OnePoint ℂ), ⟨z₀, hz₀, rfl⟩, fun heq ↦ hne_c₀ (congrArg OnePoint.affineChart heq)⟩
        have hconv_const : TendstoLocallyUniformlyOn (fun k z ↦ F^[φ k] z) (fun _ ↦ c₀)
            atTop Ω := hconv_plan.congr_right hh_const
        exact Or.inl (isAttractingBasin_of_const_interior_limit hf' hΩ hU'_img hF_maps hF_diff
          hF_coe hFn_coe hφ hc₀ hconv_const)
      · have hno_int : ∀ (φ : ℕ → ℕ) (h : OnePoint ℂ → OnePoint ℂ),
            StrictMono φ → ContinuousOn h (OnePoint.some '' Ω) →
            TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f'^[φ k])
              (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' Ω) →
            ∀ x ∈ OnePoint.some '' Ω, h x ∉ OnePoint.some '' Ω :=
          fun φ h hφ hh_cont hconv x hx hhx ↦
            hcase2 ⟨φ, h, hφ, hh_cont, hconv, ⟨h x, ⟨x, hx, rfl⟩, hhx⟩⟩
        rcases isParabolicBasin_or_isBakerDomain_of_no_interior_limit hf' hnm' hΩ ha_omit hU'_img
            hF_maps hF_diff hFn_coe hno_int with hP | hB
        · exact Or.inr (Or.inl hP)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hB)))
  -- Step 5: Transport back to `(E, f, U)` via `Homeomorph.smul m⁻¹`.
  have hm_inv_img : ∀ S : Set (OnePoint ℂ), Homeomorph.smul m⁻¹ '' (hm '' S) = S := fun S ↦ by
    ext x
    simp only [mem_image, Homeomorph.smul_apply, hm]
    refine ⟨?_, fun hx ↦ ⟨m • x, ⟨x, hx, rfl⟩, inv_smul_smul m x⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    rw [inv_smul_smul] at hxy
    exact hxy ▸ hy
  have hm_inv_f' : Homeomorph.smul m⁻¹ ∘ f' ∘ (Homeomorph.smul m⁻¹).symm = f := by
    ext x
    simp [f', hm]
  rcases hclass' with hA | hP | hS | hH | hB
  · have h := IsAttractingBasin.conj_smul hf' hA m⁻¹
    rw [hm_inv_img E, hm_inv_img U, hm_inv_f'] at h
    exact Or.inl h
  · have h := hP.conj_smul m⁻¹
    rw [hm_inv_img E, hm_inv_img U, hm_inv_f'] at h
    exact Or.inr (Or.inl h)
  · have h := hS.conj_smul m⁻¹
    rw [hm_inv_img E, hm_inv_img U, hm_inv_f'] at h
    exact Or.inr (Or.inr (Or.inl h))
  · have h := hH.conj_smul m⁻¹
    rw [hm_inv_img E, hm_inv_img U, hm_inv_f'] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have h := hB.conj_smul m⁻¹
    rw [hm_inv_img E, hm_inv_img U, hm_inv_f'] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Dynamics
