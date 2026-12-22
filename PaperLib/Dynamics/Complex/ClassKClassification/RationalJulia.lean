module

public import PaperLib.Dynamics.Complex.ClassK.Connectivity
public import PaperLib.Dynamics.Complex.ClassK.Properties
public import PaperLib.Dynamics.Complex.ClassKClassification.MobiusSphere
public import PaperLib.Dynamics.Complex.ClassKClassification.RosenbloomFixed

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Rational Julia Infinitude and Planar Normal-Limit Exclusion for Singleton Julia Sets

This module establishes holomorphicity of spherical locally uniform limits into `OnePoint ℂ`,
nonemptiness and infinitude of the spherical Julia set for globally holomorphic non-Möbius maps
(`E = ∅`), planar normal-limit and right-inverse extraction on preconnected domains `U_c ⊆ ℂ`
with two fixed points, and exclusion of singleton Julia sets (`ncard ≠ 1`) for transcendental
entire class-$\mathbb{K}$ maps (`E ≠ ∅`).

## Main declarations

* `Dynamics.mdifferentiableOn_limit_of_tendstoLocallyUniformlyOn`
* `Dynamics.IsClassK.nonempty_sphereJuliaSet_of_empty`,
  `Dynamics.IsClassK.infinite_sphereJuliaSet_of_empty`
* `Dynamics.exists_planar_limit_of_isNormalIterateOn`,
  `Dynamics.exists_rightInverse_of_two_fixedPts_normal`
* `Dynamics.IsClassK.not_ncard_sphereJuliaSet_eq_one`
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped ContDiff Manifold OnePoint Polynomial

section RationalAndSingletonJulia

private lemma not_countable_ball_complex_local (c : ℂ) {r : ℝ} (hr : 0 < r) :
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

private lemma exists_smul_infty_eq (z₀ : OnePoint ℂ) :
    ∃ m : GL (Fin 2) ℂ, m • (∞ : OnePoint ℂ) = z₀ := by
  by_cases hz0 : z₀ = ((0 : ℂ) : OnePoint ℂ)
  · obtain ⟨m, _, _, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq
      (x := ((1 : ℂ) : OnePoint ℂ)) (y := (∞ : OnePoint ℂ)) (z := z₀)
      (OnePoint.coe_ne_infty 1)
      (by
        rw [hz0]
        exact OnePoint.coe_injective.ne one_ne_zero)
      (by
        rw [hz0]
        exact (OnePoint.coe_ne_infty 0).symm)
    exact ⟨m, hminf⟩
  · by_cases hz1 : z₀ = ((1 : ℂ) : OnePoint ℂ)
    · obtain ⟨m, _, _, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq
        (x := ((0 : ℂ) : OnePoint ℂ)) (y := (∞ : OnePoint ℂ)) (z := z₀)
        (OnePoint.coe_ne_infty 0)
        (by
          rw [hz1]
          exact OnePoint.coe_injective.ne zero_ne_one)
        (by
          rw [hz1]
          exact (OnePoint.coe_ne_infty 1).symm)
      exact ⟨m, hminf⟩
    · obtain ⟨m, _, _, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq
        (x := ((0 : ℂ) : OnePoint ℂ)) (y := ((1 : ℂ) : OnePoint ℂ)) (z := z₀)
        (OnePoint.coe_injective.ne zero_ne_one) (Ne.symm hz0) (Ne.symm hz1)
      exact ⟨m, hminf⟩

private lemma exists_smul_zero_infty_eq {p₁ p₂ : OnePoint ℂ} (hp : p₁ ≠ p₂) :
    ∃ m : GL (Fin 2) ℂ, m • ((0 : ℂ) : OnePoint ℂ) = p₁ ∧ m • (∞ : OnePoint ℂ) = p₂ := by
  have hex_q : ∃ q : OnePoint ℂ, q ≠ p₁ ∧ q ≠ p₂ := by
    by_cases h0 : ((0 : ℂ) : OnePoint ℂ) ≠ p₁ ∧ ((0 : ℂ) : OnePoint ℂ) ≠ p₂
    · exact ⟨((0 : ℂ) : OnePoint ℂ), h0⟩
    · by_cases h1 : ((1 : ℂ) : OnePoint ℂ) ≠ p₁ ∧ ((1 : ℂ) : OnePoint ℂ) ≠ p₂
      · exact ⟨((1 : ℂ) : OnePoint ℂ), h1⟩
      · refine ⟨((2 : ℂ) : OnePoint ℂ), ?_, ?_⟩
        · intro h21
          rcases not_and_or.mp h0 with h0p1 | h0p2
          · have h20 := OnePoint.coe_injective (h21.trans (Classical.not_not.mp h0p1).symm)
            norm_num at h20
          · rcases not_and_or.mp h1 with h1p1 | h1p2
            · have h21' := OnePoint.coe_injective (h21.trans (Classical.not_not.mp h1p1).symm)
              norm_num at h21'
            · exact absurd ((Classical.not_not.mp h0p2).trans (Classical.not_not.mp h1p2).symm)
                (OnePoint.coe_injective.ne zero_ne_one)
        · intro h22
          rcases not_and_or.mp h0 with h0p1 | h0p2
          · rcases not_and_or.mp h1 with h1p1 | h1p2
            · exact absurd ((Classical.not_not.mp h0p1).trans (Classical.not_not.mp h1p1).symm)
                (OnePoint.coe_injective.ne zero_ne_one)
            · have h21' := OnePoint.coe_injective (h22.trans (Classical.not_not.mp h1p2).symm)
              norm_num at h21'
          · have h20 := OnePoint.coe_injective (h22.trans (Classical.not_not.mp h0p2).symm)
            norm_num at h20
  obtain ⟨q, hqp1, hqp2⟩ := hex_q
  obtain ⟨m, hm0, _, hminf⟩ :=
    OnePoint.exists_smul_zero_one_infty_eq (x := p₁) (y := q) (z := p₂) hqp1.symm hp hqp2
  exact ⟨m, hm0, hminf⟩

private lemma connectedSpace_onePoint_complex : ConnectedSpace (OnePoint ℂ) := by
  have hfin : (1 : Cardinal) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : Cardinal) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    exact hfin
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrk 0 zero_le_one)
  exact riemannSphereEquiv.symm.surjective.connectedSpace riemannSphereEquiv.symm.continuous

/-- Spherical locally uniform limits of holomorphic maps into `OnePoint ℂ` on an open set `U`
are holomorphic on `U`. -/
theorem mdifferentiableOn_limit_of_tendstoLocallyUniformlyOn {U : Set (OnePoint ℂ)}
    (hU : IsOpen U) {g : ℕ → OnePoint ℂ → OnePoint ℂ}
    (hg : ∀ k : ℕ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g k) U) {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h U)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ g k)
      (riemannSphereEquiv ∘ h) atTop U) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U := by
  intro x₀ hx₀
  let e := chartAt ℂ x₀
  let e' := chartAt ℂ (h x₀)
  have hx₀e : x₀ ∈ e.source := mem_chart_source ℂ x₀
  have hhx₀e' : h x₀ ∈ e'.source := mem_chart_source ℂ (h x₀)
  have hK_open : IsOpen (riemannSphereEquiv '' e'.source) :=
    riemannSphereEquiv.isOpenMap _ e'.open_source
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hK_open (riemannSphereEquiv (h x₀))
    ⟨h x₀, hhx₀e', rfl⟩
  have hh_near : ∀ᶠ x in 𝓝 x₀, x ∈ U ∩ e.source ∧
      dist (riemannSphereEquiv (h x)) (riemannSphereEquiv (h x₀)) < ε / 2 := by
    have hcont_at : ContinuousAt (riemannSphereEquiv ∘ h) x₀ :=
      riemannSphereEquiv.continuous.continuousAt.comp (hh_cont.continuousAt (hU.mem_nhds hx₀))
    exact inter_mem ((hU.inter e.open_source).mem_nhds ⟨hx₀, hx₀e⟩)
      (Metric.tendsto_nhds.mp hcont_at.tendsto (ε / 2) (half_pos hε))
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    ((e.tendsto_symm hx₀e).eventually hh_near |>.and
      (e.open_target.mem_nhds (e.map_source hx₀e)))
  let D : Set ℂ := Metric.ball (e x₀) (r / 2)
  have hD_pos : 0 < r / 2 := half_pos hr
  have hcl_sub : Metric.closedBall (e x₀) (r / 2) ⊆ Metric.ball (e x₀) r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  let K_sp : Set (OnePoint ℂ) := e.symm '' Metric.closedBall (e x₀) (r / 2)
  have hK_cpt : IsCompact K_sp := (isCompact_closedBall (e x₀) (r / 2)).image_of_continuousOn
    (e.continuousOn_symm.mono fun w hw ↦ (hr_ball (hcl_sub hw)).2)
  have hK_sub_U : K_sp ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hr_ball (hcl_sub hw)).1.1.1
  have hunif_K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv
    K_sp hK_sub_U hK_cpt
  have hev_in_e' : ∀ᶠ k : ℕ in atTop, ∀ w ∈ D, g k (e.symm w) ∈ e'.source := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_K (ε / 2) (half_pos hε)] with k hk w hw
    have hw_cl : w ∈ Metric.closedBall (e x₀) (r / 2) := Metric.ball_subset_closedBall hw
    have hd1 := hk (e.symm w) ⟨w, hw_cl, rfl⟩
    have hd2 := (hr_ball (hcl_sub hw_cl)).1.2
    have hlt : dist (riemannSphereEquiv (g k (e.symm w))) (riemannSphereEquiv (h x₀)) < ε := by
      calc dist (riemannSphereEquiv (g k (e.symm w))) (riemannSphereEquiv (h x₀))
          ≤ dist (riemannSphereEquiv (h (e.symm w))) (riemannSphereEquiv (g k (e.symm w))) +
            dist (riemannSphereEquiv (h (e.symm w))) (riemannSphereEquiv (h x₀)) := by
            rw [dist_comm (riemannSphereEquiv (h (e.symm w)))]
            exact dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
        _ = ε := add_halves ε
    obtain ⟨u, hue', hu_eq⟩ := hball_ε hlt
    exact riemannSphereEquiv.injective hu_eq.symm ▸ hue'
  have hF_diff : ∀ᶠ k : ℕ in atTop, DifferentiableOn ℂ (fun w ↦ e' (g k (e.symm w))) D := by
    filter_upwards [hev_in_e'] with k hk w hw
    have hw_r := hcl_sub (Metric.ball_subset_closedBall hw)
    have hcs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀) (hr_ball hw_r).2
    have hgk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g k) (e.symm w) :=
      (hg k (e.symm w) (hr_ball hw_r).1.1.1).mdifferentiableAt
        (hU.mem_nhds (hr_ball hw_r).1.1.1)
    have he'_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e' (g k (e.symm w)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (h x₀)) (hk w hw)
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (he'_at.comp w (hgk.comp w hcs))).differentiableWithinAt
  have hF_conv : TendstoLocallyUniformlyOn (fun k w ↦ e' (g k (e.symm w)))
      (fun w ↦ e' (h (e.symm w))) atTop D := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    let M_sp := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have : CompactSpace M_sp := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let K_cl : Set M_sp := Metric.closedBall (riemannSphereEquiv (h x₀)) (3 * ε / 4)
    have hK_cl_sub : K_cl ⊆ riemannSphereEquiv '' e'.source := fun p hp ↦
      hball_ε ((Metric.mem_closedBall.mp hp).trans_lt (by linarith))
    have hψ_cont : ContinuousOn (e' ∘ riemannSphereEquiv.symm) K_cl :=
      e'.continuousOn_toFun.comp riemannSphereEquiv.symm.continuous.continuousOn fun p hp ↦ by
        obtain ⟨u, hue', rfl⟩ := hK_cl_sub hp
        simpa using hue'
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (Metric.isClosed_closedBall.isCompact.uniformContinuousOn_of_continuous hψ_cont) δ hδ
    let η' := min η (ε / 4)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_K η' (lt_min hη (by positivity))] with
      k hk w hw
    have hw_cl := Metric.ball_subset_closedBall hw
    have hd_lt := hk (e.symm w) ⟨w, hw_cl, rfl⟩
    have hp1 : riemannSphereEquiv (h (e.symm w)) ∈ K_cl :=
      Metric.mem_closedBall.mpr ((hr_ball (hcl_sub hw_cl)).1.2.le.trans (by linarith))
    have hp2 : riemannSphereEquiv (g k (e.symm w)) ∈ K_cl := by
      rw [Metric.mem_closedBall]
      calc dist (riemannSphereEquiv (g k (e.symm w))) (riemannSphereEquiv (h x₀))
          ≤ dist (riemannSphereEquiv (h (e.symm w))) (riemannSphereEquiv (g k (e.symm w))) +
            dist (riemannSphereEquiv (h (e.symm w))) (riemannSphereEquiv (h x₀)) := by
            rw [dist_comm (riemannSphereEquiv (h (e.symm w)))]
            exact dist_triangle _ _ _
        _ ≤ η' + ε / 2 := add_le_add hd_lt.le (hr_ball (hcl_sub hw_cl)).1.2.le
        _ ≤ 3 * ε / 4 := by linarith [min_le_right η (ε / 4)]
    simpa using huc _ hp1 _ hp2 (hd_lt.trans_le (min_le_left _ _))
  have hlim_diff : DifferentiableOn ℂ (fun w ↦ e' (h (e.symm w))) D :=
    hF_conv.differentiableOn hF_diff Metric.isOpen_ball
  have hlim_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ e' (h (e.symm w))) (e x₀) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((hlim_diff (e x₀) (Metric.mem_ball_self hD_pos)).differentiableAt
        (Metric.ball_mem_nhds (e x₀) hD_pos))
  have he_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x₀ :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ x₀) hx₀e
  have he's_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e'.symm (e' (h x₀)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (h x₀)) (e'.map_source hhx₀e')
  have hcomp1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ e' (h (e.symm (e x)))) x₀ :=
    hlim_at.comp x₀ he_at
  have hcomp2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ e'.symm (e' (h (e.symm (e x))))) x₀ := by
    have hev_eq : e' (h (e.symm (e x₀))) = e' (h x₀) := by rw [e.left_inv hx₀e]
    exact (hev_eq ▸ he's_at).comp x₀ hcomp1
  have hev_h : h =ᶠ[𝓝 x₀] fun x ↦ e'.symm (e' (h (e.symm (e x)))) := by
    filter_upwards [e.open_source.mem_nhds hx₀e,
      (hh_cont.continuousAt (hU.mem_nhds hx₀)).eventually (e'.open_source.mem_nhds hhx₀e')] with
      x hxe hhxe'
    rw [e.left_inv hxe, e'.left_inv hhxe']
  exact (hcomp2.congr_of_eventuallyEq hev_h).mdifferentiableWithinAt

private noncomputable def rationalFiniteMap {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun _ ↦ hf.mdifferentiableAt (by simp)
  have hne : ∃ x x' : OnePoint ℂ, f x ≠ f x' := by
    by_contra hall
    push Not at hall
    exact hf.not_eventuallyConst (z := (∞ : OnePoint ℂ)) (by simp)
      (eventuallyConst_iff_exists_eventuallyEq.mpr
        ⟨f (∞ : OnePoint ℂ), Eventually.of_forall fun z ↦ hall z (∞ : OnePoint ℂ)⟩)
  TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hmd hne

private lemma coe_rationalFiniteMap {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    (rationalFiniteMap hf : OnePoint ℂ → OnePoint ℂ) = f := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  exact TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _

private noncomputable def rationalFiniteIterate {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ℕ → TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)
  | 0 =>
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable mdifferentiable_id
      ⟨((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ), OnePoint.coe_ne_infty 0⟩
  | k + 1 =>
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    (rationalFiniteMap hf).comp (rationalFiniteIterate hf k)

private lemma coe_rationalFiniteIterate {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ∀ k : ℕ, (rationalFiniteIterate hf k : OnePoint ℂ → OnePoint ℂ) = f^[k]
  | 0 => by
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    exact TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  | k + 1 => by
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    dsimp only [rationalFiniteIterate]
    rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_comp, coe_rationalFiniteMap hf,
      coe_rationalFiniteIterate hf k, Function.iterate_succ']

private lemma two_le_degree_rationalFiniteMap {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f)
    (hnm : ¬ IsMobiusSphere f) :
    2 ≤ TauCeti.RiemannSurface.degree (rationalFiniteMap hf) := by
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  set F := rationalFiniteMap hf
  have hpos : 0 < TauCeti.RiemannSurface.degree F := TauCeti.RiemannSurface.degree_pos F
  by_contra hlt2
  have hd1 : TauCeti.RiemannSurface.degree F = 1 := by omega
  have hinj : Function.Injective f := by
    have h := EquivLike.injective (TauCeti.RiemannSurface.biholomorphOfDegreeEqOne F hd1)
    rwa [TauCeti.RiemannSurface.biholomorphOfDegreeEqOne_toFun, coe_rationalFiniteMap hf] at h
  exact hnm (hf.isMobiusSphere_iff_empty_and_injective.mpr ⟨rfl, hinj⟩)

private lemma degree_rationalFiniteIterate {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ∀ k : ℕ, TauCeti.RiemannSurface.degree (rationalFiniteIterate hf k) =
      TauCeti.RiemannSurface.degree (rationalFiniteMap hf) ^ k
  | 0 => by
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    let F₀ := rationalFiniteIterate hf 0
    have hF0 : (F₀ : OnePoint ℂ → OnePoint ℂ) = id := coe_rationalFiniteIterate hf 0
    rw [pow_zero, TauCeti.RiemannSurface.degree_eq_fiber_sum F₀ ((0 : ℂ) : OnePoint ℂ)]
    have hfib : (F₀.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset = {((0 : ℂ) : OnePoint ℂ)} := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
      change (F₀ : OnePoint ℂ → OnePoint ℂ) x = ((0 : ℂ) : OnePoint ℂ) ↔ x = ((0 : ℂ) : OnePoint ℂ)
      rw [hF0]
      rfl
    rw [hfib, Finset.sum_singleton, hF0]
    exact (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff (.of_forall fun _ ↦
      mdifferentiable_id _)).mpr ⟨Set.univ, univ_mem, injective_id.injOn⟩
  | k + 1 => by
    have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
    change TauCeti.RiemannSurface.degree
      ((rationalFiniteMap hf).comp (rationalFiniteIterate hf k)) = _
    rw [TauCeti.RiemannSurface.degree_comp, degree_rationalFiniteIterate hf k, pow_succ']

/-- Every globally holomorphic non-Möbius class-$\mathbb{K}$ map (`E = ∅`) has nonempty
spherical Julia set. -/
theorem IsClassK.nonempty_sphereJuliaSet_of_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f) :
    (sphereJuliaSet ∅ f).Nonempty := by
  classical
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, sphereJuliaSet_def, compl_empty_iff] at hemp
  have hN : IsNormalIterateOn ∅ f Set.univ := hemp ▸ isNormalIterateOn_sphereFatouSet ∅ f
  obtain ⟨φ, h, hφ, hh_cont, hconv⟩ :=
    hN.exists_tendstoLocallyUniformlyOn isOpen_univ (fun n ↦ n + 1)
  have hunif : TendstoUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f^[φ k + 1])
      (riemannSphereEquiv ∘ h) atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconv
      Set.univ (subset_refl _) isCompact_univ
  let F_it := rationalFiniteIterate hf
  by_cases hconst : ∀ x : OnePoint ℂ, h x = h (∞ : OnePoint ℂ)
  · let w₀ : OnePoint ℂ :=
      if h (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) then ((1 : ℂ) : OnePoint ℂ)
      else ((0 : ℂ) : OnePoint ℂ)
    have hw₀_ne : w₀ ≠ h (∞ : OnePoint ℂ) := by
      dsimp only [w₀]
      split_ifs with h0
      · rw [h0]
        exact OnePoint.coe_injective.ne one_ne_zero
      · exact Ne.symm h0
    have hε : 0 < dist (riemannSphereEquiv w₀) (riemannSphereEquiv (h (∞ : OnePoint ℂ))) :=
      dist_pos.mpr (riemannSphereEquiv.injective.ne hw₀_ne)
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif _ hε).exists
    obtain ⟨x, hx⟩ := (F_it (φ k + 1)).surjective w₀
    rw [coe_rationalFiniteIterate] at hx
    have hlt := hk x (mem_univ x)
    simp only [Function.comp_apply] at hlt
    rw [hconst x, hx, dist_comm] at hlt
    exact lt_irrefl _ hlt
  · push Not at hconst
    obtain ⟨x₁, hx₁_ne⟩ := hconst
    have hh_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
      have hmd_on := mdifferentiableOn_limit_of_tendstoLocallyUniformlyOn isOpen_univ
        (fun k ↦ (F_it (φ k + 1)).holomorphic.mdifferentiableOn.congr
          fun _ _ ↦ coe_rationalFiniteIterate hf (φ k + 1) ▸ rfl)
        hh_cont hconv
      exact fun x ↦ (hmd_on x (mem_univ x)).mdifferentiableAt univ_mem
    let H := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hh_md ⟨x₁, ∞, hx₁_ne⟩
    let a₀ : ℂ := if h (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) then 1 else 0
    have ha₀_ne_inf : ((a₀ : ℂ) : OnePoint ℂ) ≠ h (∞ : OnePoint ℂ) := by
      dsimp only [a₀]
      split_ifs with h0
      · rw [h0]
        exact OnePoint.coe_injective.ne one_ne_zero
      · exact Ne.symm h0
    let S_sp : Set (OnePoint ℂ) := h ⁻¹' {((a₀ : ℂ) : OnePoint ℂ)}
    have hH_coe : (H : OnePoint ℂ → OnePoint ℂ) = h :=
      TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
    have hS_fin : S_sp.Finite := by
      dsimp only [S_sp]
      rw [← hH_coe]
      exact H.finite_fiber ((a₀ : ℂ) : OnePoint ℂ)
    let S₀ : Finset ℂ := (hS_fin.preimage OnePoint.coe_injective.injOn).toFinset
    have hS₀_iff : ∀ z : ℂ, z ∈ S₀ ↔ h (z : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := fun z ↦ by
      simp [S₀, S_sp]
    obtain ⟨O, hO_open_mem, hO_disj⟩ := S₀.finite_toSet.t2_separation
    have hex_rad : ∀ z : ℂ, ∃ r > 0, z ∈ S₀ →
        Metric.closedBall z r ⊆ O z ∧
        (∀ w ∈ Metric.closedBall z r, h (w : OnePoint ℂ) ≠ (∞ : OnePoint ℂ)) ∧
        (∀ w ∈ Metric.sphere z r, h (w : OnePoint ℂ) ≠ ((a₀ : ℂ) : OnePoint ℂ)) := by
      intro z
      by_cases hz : z ∈ S₀
      · have hz_a₀ : h (z : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := (hS₀_iff z).mp hz
        have hno_inf : ∀ᶠ w : ℂ in 𝓝 z, w ∈ O z ∧ h (w : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
          have hc1 : ContinuousAt (fun w : ℂ ↦ h (w : OnePoint ℂ)) z :=
            hh_md.continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
          exact inter_mem ((hO_open_mem z).2.mem_nhds (hO_open_mem z).1)
            (hc1.eventually_ne (hz_a₀ ▸ OnePoint.coe_ne_infty a₀))
        have hiso : ∀ᶠ w : ℂ in 𝓝 z, w ≠ z → h (w : OnePoint ℂ) ≠ ((a₀ : ℂ) : OnePoint ℂ) := by
          have hopen_compl : IsOpen ((S₀.erase z : Finset ℂ) : Set ℂ)ᶜ :=
            (S₀.erase z).finite_toSet.isClosed.isOpen_compl
          filter_upwards [hopen_compl.mem_nhds (by simp)] with w hw hne hwa₀
          exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, (hS₀_iff w).mpr hwa₀⟩))
        obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hno_inf hiso)
        exact ⟨r, hr, fun _ ↦ ⟨fun w hw ↦ (hrb hw).1.1, fun w hw ↦ (hrb hw).1.2,
          fun w hw ↦ (hrb (Metric.sphere_subset_closedBall hw)).2 (ne_of_mem_sphere hw hr.ne')⟩⟩
      · exact ⟨1, zero_lt_one, fun hz' ↦ False.elim (hz hz')⟩
    choose rad hrad_pos hrad_spec using hex_rad
    have hrad_O : ∀ z ∈ S₀, Metric.closedBall z (rad z) ⊆ O z :=
      fun z hz ↦ (hrad_spec z hz).1
    have hrad_ninf : ∀ z ∈ S₀, ∀ w ∈ Metric.closedBall z (rad z),
        h (w : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) :=
      fun z hz ↦ (hrad_spec z hz).2.1
    have hrad_sph : ∀ z ∈ S₀, ∀ w ∈ Metric.sphere z (rad z),
        h (w : OnePoint ℂ) ≠ ((a₀ : ℂ) : OnePoint ℂ) :=
      fun z hz ↦ (hrad_spec z hz).2.2
    let U_in : Set (OnePoint ℂ) := ⋃ z ∈ S₀, OnePoint.some '' Metric.ball z (rad z)
    have hU_in_open : IsOpen U_in := isOpen_biUnion fun z _ ↦
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hK_out_cpt : IsCompact U_inᶜ := hU_in_open.isClosed_compl.isCompact
    have hout_ne : ∀ x ∈ U_inᶜ, h x ≠ ((a₀ : ℂ) : OnePoint ℂ) := by
      intro x hx hxa₀
      induction x using OnePoint.rec with
      | infty => exact ha₀_ne_inf hxa₀.symm
      | coe z =>
        have hzS₀ : z ∈ S₀ := (hS₀_iff z).mpr hxa₀
        exact hx (mem_iUnion₂.mpr ⟨z, hzS₀, z, Metric.mem_ball_self (hrad_pos z), rfl⟩)
    have hev_out : ∀ᶠ k : ℕ in atTop, ∀ x ∈ U_inᶜ, f^[φ k + 1] x ≠ ((a₀ : ℂ) : OnePoint ℂ) := by
      rcases U_inᶜ.eq_empty_or_nonempty with hemp_c | hne_c
      · exact Eventually.of_forall fun _ x hx ↦ by
          rw [hemp_c] at hx
          exact False.elim hx
      · obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hK_out_cpt.exists_isMinOn hne_c
          ((riemannSphereEquiv.continuous.comp hh_md.continuous).dist continuous_const).continuousOn
        have hδ_out : 0 < dist (riemannSphereEquiv (h x_min))
            (riemannSphereEquiv ((a₀ : ℂ) : OnePoint ℂ)) :=
          dist_pos.mpr (riemannSphereEquiv.injective.ne (hout_ne x_min hx_min_mem))
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ hδ_out] with k hk x hx heq_x
        have hlt := hk x (mem_univ x)
        simp only [Function.comp_apply] at hlt
        rw [heq_x] at hlt
        have hmin_x : dist (riemannSphereEquiv (h x_min))
            (riemannSphereEquiv ((a₀ : ℂ) : OnePoint ℂ)) ≤
            dist (riemannSphereEquiv (h x)) (riemannSphereEquiv ((a₀ : ℂ) : OnePoint ℂ)) :=
          isMinOn_iff.mp hx_min_le x hx
        exact lt_irrefl _ (hmin_x.trans_lt hlt)
    let g_lim : ℂ → ℂ := fun w ↦ OnePoint.affineChart (h (w : OnePoint ℂ)) - a₀
    let g_seq (k : ℕ) : ℂ → ℂ := fun w ↦ OnePoint.affineChart (f^[φ k + 1] (w : OnePoint ℂ)) - a₀
    have hev_ball : ∀ z ∈ S₀, ∀ᶠ k : ℕ in atTop,
        (∀ w ∈ Metric.closedBall z (rad z), f^[φ k + 1] (w : OnePoint ℂ) ≠ (∞ : OnePoint ℂ)) ∧
        (∑ᶠ w ∈ Metric.ball z (rad z), analyticOrderNatAt (g_seq k) w) =
          ∑ᶠ w ∈ Metric.ball z (rad z), analyticOrderNatAt g_lim w := by
      intro z hz
      let B_cl := Metric.closedBall z (rad z)
      have hB_ne : B_cl.Nonempty := Metric.nonempty_closedBall.mpr (hrad_pos z).le
      have hB_cpt : IsCompact B_cl := isCompact_closedBall z (rad z)
      obtain ⟨w_inf, hw_inf_mem, hw_inf_le⟩ := hB_cpt.exists_isMinOn hB_ne
        (((riemannSphereEquiv.continuous.comp hh_md.continuous).comp
          OnePoint.continuous_coe).dist continuous_const).continuousOn
      let δ_inf : ℝ := dist (riemannSphereEquiv (h (w_inf : OnePoint ℂ)))
        (riemannSphereEquiv (∞ : OnePoint ℂ)) / 2
      have hδ_inf_pos : 0 < δ_inf := half_pos (dist_pos.mpr
        (riemannSphereEquiv.injective.ne (hrad_ninf z hz w_inf hw_inf_mem)))
      have hg_an : AnalyticOnNhd ℂ g_lim B_cl := by
        intro w hw
        have han_chart := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm
          (Eventually.of_forall fun u ↦ hh_md u) (x := (w : OnePoint ℂ))
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp (hrad_ninf z hz w hw)
        rw [OnePoint.chartAt_coe w, ← hv, OnePoint.chartAt_coe v,
          OnePoint.affineChart_coe] at han_chart
        simp only [OnePoint.affineChart_symm_apply] at han_chart
        exact han_chart.sub analyticAt_const
      have hev_ninf : ∀ᶠ k : ℕ in atTop, ∀ w ∈ B_cl,
          δ_inf ≤ dist (riemannSphereEquiv (f^[φ k + 1] (w : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ_inf hδ_inf_pos] with k hk w hw
        have hmin_w : dist (riemannSphereEquiv (h (w_inf : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) ≤
            dist (riemannSphereEquiv (h (w : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) :=
          isMinOn_iff.mp hw_inf_le w hw
        have h2δ : 2 * δ_inf ≤ dist (riemannSphereEquiv (h (w : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) := by
          dsimp only [δ_inf]
          linarith
        have hlt := hk (w : OnePoint ℂ) (mem_univ _)
        simp only [Function.comp_apply] at hlt
        have htri := dist_triangle (riemannSphereEquiv (h (w : OnePoint ℂ)))
          (riemannSphereEquiv (f^[φ k + 1] (w : OnePoint ℂ))) (riemannSphereEquiv (∞ : OnePoint ℂ))
        linarith
      have hev_an : ∀ᶠ k : ℕ in atTop, AnalyticOnNhd ℂ (g_seq k) B_cl := by
        filter_upwards [hev_ninf] with k hk w hw
        have hninf_w : f^[φ k + 1] (w : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := fun h_eq ↦ by
          have hd0 := hk w hw
          rw [h_eq, dist_self] at hd0
          linarith
        have hmd_fk : ∀ᶠ u : OnePoint ℂ in 𝓝 (w : OnePoint ℂ),
            MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[φ k + 1]) u :=
          Eventually.of_forall fun u ↦ by
            rw [← coe_rationalFiniteIterate hf (φ k + 1)]
            exact (F_it (φ k + 1)).holomorphic u
        have han_fk := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_fk
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hninf_w
        rw [OnePoint.chartAt_coe w, ← hv, OnePoint.chartAt_coe v,
          OnePoint.affineChart_coe] at han_fk
        simp only [OnePoint.affineChart_symm_apply] at han_fk
        exact han_fk.sub analyticAt_const
      have hconv_sph : TendstoUniformlyOn g_seq g_lim atTop (Metric.sphere z (rad z)) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let M_sp := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        have : CompactSpace M_sp := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
        let K_away : Set M_sp :=
          {p : M_sp | δ_inf ≤ dist p (riemannSphereEquiv (∞ : OnePoint ℂ))}
        have hK_away_cpt : IsCompact K_away :=
          (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
        have haff_cont : ContinuousOn (OnePoint.affineChart ∘ riemannSphereEquiv.symm) K_away :=
          OnePoint.affineChart.continuousOn_toFun.comp
            riemannSphereEquiv.symm.continuous.continuousOn
            fun p hp ↦ by
              rw [OnePoint.affineChart_source, mem_compl_singleton_iff]
              intro h_eq
              have hp_eq : p = riemannSphereEquiv (∞ : OnePoint ℂ) := by
                rw [← h_eq, riemannSphereEquiv.apply_symm_apply]
              have hd0 : δ_inf ≤ 0 := by
                change δ_inf ≤ dist p (riemannSphereEquiv (∞ : OnePoint ℂ)) at hp
                simpa [hp_eq] using hp
              linarith
        obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
          (hK_away_cpt.uniformContinuousOn_of_continuous haff_cont) ε hε
        filter_upwards [hev_ninf, Metric.tendstoUniformlyOn_iff.mp hunif η hη] with k hk_inf hk_u
          w hw_sph
        have hw_cl : w ∈ B_cl := Metric.sphere_subset_closedBall hw_sph
        have hmin_w : dist (riemannSphereEquiv (h (w_inf : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) ≤
            dist (riemannSphereEquiv (h (w : OnePoint ℂ)))
            (riemannSphereEquiv (∞ : OnePoint ℂ)) :=
          isMinOn_iff.mp hw_inf_le w hw_cl
        have hp1 : riemannSphereEquiv (h (w : OnePoint ℂ)) ∈ K_away := by
          change δ_inf ≤ _
          dsimp only [δ_inf] at hδ_inf_pos ⊢
          linarith [hδ_inf_pos]
        have hp2 : riemannSphereEquiv (f^[φ k + 1] (w : OnePoint ℂ)) ∈ K_away := hk_inf w hw_cl
        simpa [g_lim, g_seq, dist_sub_right] using
          huc _ hp1 _ hp2 (hk_u (w : OnePoint ℂ) (mem_univ _))
      have hsph_nz : ∀ w ∈ Metric.sphere z (rad z), g_lim w ≠ 0 := by
        intro w hw h0
        obtain ⟨v, hv⟩ :=
          OnePoint.ne_infty_iff_exists.mp (hrad_ninf z hz w (Metric.sphere_subset_closedBall hw))
        have hva₀ : v = a₀ := by
          have h1 : OnePoint.affineChart (h (w : OnePoint ℂ)) = a₀ := sub_eq_zero.mp h0
          simpa [← hv] using h1
        exact hrad_sph z hz w hw (hv.symm.trans (congrArg OnePoint.some hva₀))
      filter_upwards [hev_ninf, TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
        hg_an hev_an hconv_sph hsph_nz] with k hk_inf hk_eq
      refine ⟨fun w hw h_eq ↦ ?_, hk_eq⟩
      have hd0 := hk_inf w hw
      rw [h_eq, dist_self] at hd0
      linarith
    let M_deg : ℕ := ∑ z ∈ S₀, ∑ᶠ w ∈ Metric.ball z (rad z), analyticOrderNatAt g_lim w
    have hd_ge2 : 2 ≤ TauCeti.RiemannSurface.degree (rationalFiniteMap hf) :=
      two_le_degree_rationalFiniteMap hf hnm
    have hpow_gt : ∀ᶠ k : ℕ in atTop,
        M_deg < TauCeti.RiemannSurface.degree (rationalFiniteMap hf) ^ (φ k + 1) := by
      filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop M_deg] with k hk
      calc M_deg < φ k + 1 := by omega
        _ < 2 ^ (φ k + 1) := Nat.lt_two_pow_self
        _ ≤ TauCeti.RiemannSurface.degree (rationalFiniteMap hf) ^ (φ k + 1) :=
          Nat.pow_le_pow_left hd_ge2 _
    obtain ⟨k, hout_k, hball_k, hgt_k⟩ :=
      (hev_out.and (((Filter.eventually_all_finset S₀).mpr hev_ball).and hpow_gt)).exists
    have hdeg_le : TauCeti.RiemannSurface.degree (F_it (φ k + 1)) ≤ M_deg := by
      rw [TauCeti.RiemannSurface.degree_eq_fiber_sum (F_it (φ k + 1)) ((a₀ : ℂ) : OnePoint ℂ)]
      let Fib := ((F_it (φ k + 1)).finite_fiber ((a₀ : ℂ) : OnePoint ℂ)).toFinset
      have hFib_coe : ∀ x ∈ Fib, x ≠ (∞ : OnePoint ℂ) := by
        intro x hx h_eq
        have hfx : f^[φ k + 1] x = ((a₀ : ℂ) : OnePoint ℂ) := by
          rw [← coe_rationalFiniteIterate hf (φ k + 1)]
          exact ((F_it (φ k + 1)).finite_fiber _).mem_toFinset.mp hx
        have h_in : x ∈ U_in := by_contra fun hnot ↦ hout_k x hnot hfx
        obtain ⟨_, _, w, _, hw_eq⟩ := mem_iUnion₂.mp h_in
        exact OnePoint.coe_ne_infty w (hw_eq.trans h_eq)
      let Fib_c : Finset ℂ := (Fib.finite_toSet.preimage OnePoint.coe_injective.injOn).toFinset
      have hsum_fib : ∑ x ∈ Fib, TauCeti.RiemannSurface.localMultiplicity (F_it (φ k + 1)) x =
          ∑ w ∈ Fib_c, analyticOrderNatAt (g_seq k) w := by
        have hbij : Fib = Fib_c.image OnePoint.some := by
          ext x
          simp only [Finset.mem_image, Fib_c, Set.Finite.mem_toFinset, mem_preimage, Finset.mem_coe]
          refine ⟨fun hx ↦ ?_, ?_⟩
          · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hFib_coe x hx)
            exact ⟨w, hx, rfl⟩
          · rintro ⟨w, hw, rfl⟩
            exact hw
        rw [hbij, Finset.sum_image fun _ _ _ _ h ↦ OnePoint.coe_injective h]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hfw : f^[φ k + 1] (w : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by
          rw [← coe_rationalFiniteIterate hf (φ k + 1)]
          exact ((F_it (φ k + 1)).finite_fiber _).mem_toFinset.mp
            ((Fib.finite_toSet.preimage OnePoint.coe_injective.injOn).mem_toFinset.mp hw)
        rw [TauCeti.RiemannSurface.localMultiplicity_def, coe_rationalFiniteIterate hf (φ k + 1)]
        simp only [hfw, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
          OnePoint.affineChart_symm_apply]
        rfl
      rw [hsum_fib]
      have hFib_c_sub : (Fib_c : Set ℂ) ⊆ ⋃ z ∈ S₀, Metric.ball z (rad z) := by
        intro w hw
        have hx : (w : OnePoint ℂ) ∈ Fib :=
          (Fib.finite_toSet.preimage OnePoint.coe_injective.injOn).mem_toFinset.mp hw
        have hfw : f^[φ k + 1] (w : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by
          rw [← coe_rationalFiniteIterate hf (φ k + 1)]
          exact ((F_it (φ k + 1)).finite_fiber _).mem_toFinset.mp hx
        have h_in : (w : OnePoint ℂ) ∈ U_in :=
          by_contra fun hnot ↦ hout_k (w : OnePoint ℂ) hnot hfw
        obtain ⟨z, hzS₀, u, hu, huw⟩ := mem_iUnion₂.mp h_in
        exact mem_iUnion₂.mpr ⟨z, hzS₀, OnePoint.coe_injective huw ▸ hu⟩
      let part (z : ℂ) : Finset ℂ := Fib_c.filter (· ∈ Metric.ball z (rad z))
      have hpart_disj : (S₀ : Set ℂ).PairwiseDisjoint part := by
        intro z₁ hz₁ z₂ hz₂ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        have h1 := hrad_O z₁ hz₁ (Metric.ball_subset_closedBall (Finset.mem_filter.mp hw₁).2)
        have h2 := hrad_O z₂ hz₂ (Metric.ball_subset_closedBall (Finset.mem_filter.mp hw₂).2)
        exact (hO_disj hz₁ hz₂ hne).le_bot ⟨h1, h2⟩
      have hFib_c_eq : Fib_c = S₀.biUnion part := by
        ext w
        simp only [Finset.mem_biUnion, part, Finset.mem_filter]
        refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw⟩ ↦ hw.1⟩
        obtain ⟨z, hzS₀, hwb⟩ := mem_iUnion₂.mp (hFib_c_sub hw)
        exact ⟨z, hzS₀, hw, hwb⟩
      rw [hFib_c_eq, Finset.sum_biUnion hpart_disj]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      rw [← (hball_k z hz).2]
      dsimp only [part]
      let ind_f : ℂ → ℕ := (Metric.ball z (rad z)).indicator (analyticOrderNatAt (g_seq k))
      have hfin_supp : (Function.support ind_f).Finite := by
        refine Fib_c.finite_toSet.subset fun w hw ↦ ?_
        rw [Function.mem_support] at hw
        dsimp only [ind_f] at hw
        by_cases hwb : w ∈ Metric.ball z (rad z)
        · rw [Set.indicator_of_mem hwb] at hw
          have hninf := (hball_k z hz).1 w (Metric.ball_subset_closedBall hwb)
          have hgw0 : g_seq k w = 0 := by
            by_contra hne0
            have hmd_fk : ∀ᶠ u : OnePoint ℂ in 𝓝 (w : OnePoint ℂ),
                MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[φ k + 1]) u :=
              Eventually.of_forall fun u ↦ by
                rw [← coe_rationalFiniteIterate hf (φ k + 1)]
                exact (F_it (φ k + 1)).holomorphic u
            have han_fk := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_fk
            obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hninf
            rw [OnePoint.chartAt_coe w, ← hv, OnePoint.chartAt_coe v,
              OnePoint.affineChart_coe] at han_fk
            simp only [OnePoint.affineChart_symm_apply] at han_fk
            have han_g : AnalyticAt ℂ (g_seq k) w := han_fk.sub analyticAt_const
            exact hw (by
              rw [analyticOrderNatAt, han_g.analyticOrderAt_eq_zero.mpr hne0]
              rfl)
          obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hninf
          have hva₀ : v = a₀ := by
            have h1 : OnePoint.affineChart (f^[φ k + 1] (w : OnePoint ℂ)) = a₀ :=
              sub_eq_zero.mp hgw0
            simpa [← hv] using h1
          have hfw_a₀ : (F_it (φ k + 1)) (w : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by
            rw [coe_rationalFiniteIterate hf (φ k + 1), ← hv, hva₀]
          exact Finset.mem_coe.mpr
            ((Fib.finite_toSet.preimage OnePoint.coe_injective.injOn).mem_toFinset.mpr
              (((F_it (φ k + 1)).finite_fiber _).mem_toFinset.mpr hfw_a₀))
        · exact False.elim (hw (Set.indicator_of_notMem hwb _))
      rw [finsum_mem_def, show (fun w ↦ (Metric.ball z (rad z)).indicator
          (analyticOrderNatAt (g_seq k)) w) = ind_f from rfl, finsum_eq_sum ind_f hfin_supp]
      calc ∑ x ∈ Fib_c.filter (· ∈ Metric.ball z (rad z)), analyticOrderNatAt (g_seq k) x
          = ∑ x ∈ Fib_c.filter (· ∈ Metric.ball z (rad z)), ind_f x :=
            Finset.sum_congr rfl fun w hw ↦
              (Set.indicator_of_mem (Finset.mem_filter.mp hw).2 _).symm
        _ ≤ ∑ x ∈ hfin_supp.toFinset, ind_f x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
            obtain ⟨hwFib, hwb⟩ := Finset.mem_filter.mp hw
            have hfw : f^[φ k + 1] (w : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by
              rw [← coe_rationalFiniteIterate hf (φ k + 1)]
              exact ((F_it (φ k + 1)).finite_fiber _).mem_toFinset.mp
                ((Fib.finite_toSet.preimage OnePoint.coe_injective.injOn).mem_toFinset.mp hwFib)
            have hloc_pos := TauCeti.RiemannSurface.localMultiplicity_pos (F_it (φ k + 1))
              (w : OnePoint ℂ)
            rw [TauCeti.RiemannSurface.localMultiplicity_def,
              coe_rationalFiniteIterate hf (φ k + 1), hfw] at hloc_pos
            simp only [OnePoint.chartAt_coe, OnePoint.affineChart_coe,
              OnePoint.affineChart_symm_apply] at hloc_pos
            exact hfin_supp.mem_toFinset.mpr (by
              rw [Function.mem_support]
              dsimp only [ind_f]
              rw [Set.indicator_of_mem hwb]
              exact hloc_pos.ne')
    rw [degree_rationalFiniteIterate hf (φ k + 1)] at hdeg_le
    exact hgt_k.not_ge hdeg_le

/-- Every globally holomorphic non-Möbius class-$\mathbb{K}$ map (`E = ∅`) has infinite
spherical Julia set. -/
theorem IsClassK.infinite_sphereJuliaSet_of_empty {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) (hnm : ¬ IsMobiusSphere f) :
    (sphereJuliaSet ∅ f).Infinite := by
  classical
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_complex
  intro hfin
  obtain ⟨z₀, hz₀⟩ := hf.nonempty_sphereJuliaSet_of_empty hnm
  let J := sphereJuliaSet ∅ f
  have hF_surj : Function.Surjective f :=
    coe_rationalFiniteMap hf ▸ (rationalFiniteMap hf).surjective
  have hmaps_J : MapsTo f J J := fun _ hz ↦
    hf.mapsTo_sphereJuliaSet_inter_compl ⟨hz, by simp⟩
  have hback_J : ∀ x : OnePoint ℂ, f x ∈ J → x ∈ J := fun _ hfx ↦
    (hf.mem_sphereJuliaSet_iff_apply_mem (by simp)).mpr hfx
  have _ : Finite J := hfin.to_subtype
  let gJ : J → J := fun x ↦ ⟨f x.val, hmaps_J x.property⟩
  have hgJ_surj : Function.Surjective gJ := fun y ↦ by
    obtain ⟨x, hx⟩ := hF_surj y.val
    exact ⟨⟨x, hback_J x (hx ▸ y.property)⟩, Subtype.ext hx⟩
  let permJ : Equiv.Perm J :=
    Equiv.ofBijective gJ ⟨Finite.injective_iff_surjective.mpr hgJ_surj, hgJ_surj⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ ↦ (permJ^[n]) ⟨z₀, hz₀⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  let q : ℕ := j - i
  have hq_pos : 0 < q := Nat.sub_pos_of_lt hij
  have hperm_iter : ∀ n : ℕ, ∀ x : J, ((permJ^[n] x).val : OnePoint ℂ) = f^[n] x.val := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg f (ih x)
  have hfix_q : permJ^[q] ⟨z₀, hz₀⟩ = ⟨z₀, hz₀⟩ := by
    have hj_eq : j = q + i := (Nat.sub_add_cancel hij.le).symm
    rw [hj_eq, Function.iterate_add_apply] at hij_eq
    exact (permJ.injective.iterate i) (by
      rw [← Function.iterate_add_apply, Nat.add_comm i q, Function.iterate_add_apply]
      exact hij_eq.symm)
  have hfq_z₀ : f^[q] z₀ = z₀ := by
    have h1 := congrArg Subtype.val hfix_q
    rwa [hperm_iter q ⟨z₀, hz₀⟩] at h1
  have hfib_single : f^[q] ⁻¹' {z₀} = {z₀} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hfx ↦ ?_, fun hx ↦ hx ▸ hfq_z₀⟩
    have hxJ : x ∈ J := by
      have hf_q_cls := hf.iterate q
      have hdom_empty : (iterateDom (∅ : Set (OnePoint ℂ)) f q)ᶜ = ∅ := by
        ext u
        simp [iterateDom_def]
      have hz₀_Jq : z₀ ∈ sphereJuliaSet ∅ (f^[q]) := by
        rwa [hf.sphereJuliaSet_iterate_eq_of_empty hq_pos]
      change x ∈ sphereJuliaSet ∅ f
      rw [← hf.sphereJuliaSet_iterate_eq_of_empty hq_pos]
      exact ((hdom_empty ▸ hf_q_cls).mem_sphereJuliaSet_iff_apply_mem (by simp)).mpr (hfx ▸ hz₀_Jq)
    have hperm_eq : permJ^[q] ⟨x, hxJ⟩ = permJ^[q] ⟨z₀, hz₀⟩ := by
      apply Subtype.ext
      rw [hperm_iter, hfix_q, hfx]
    exact congrArg Subtype.val ((permJ.injective.iterate q) hperm_eq)
  let G_q := rationalFiniteIterate hf q
  have hdeg_Gq : 2 ≤ TauCeti.RiemannSurface.degree G_q := by
    rw [degree_rationalFiniteIterate]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq_pos
      _ ≤ TauCeti.RiemannSurface.degree (rationalFiniteMap hf) ^ q :=
        Nat.pow_le_pow_left (two_le_degree_rationalFiniteMap hf hnm) q
  have hmult_ge2 : 2 ≤ TauCeti.RiemannSurface.localMultiplicity (f^[q]) z₀ := by
    have hdeg_sum := TauCeti.RiemannSurface.degree_eq_fiber_sum G_q z₀
    have htoFin : (G_q.finite_fiber z₀).toFinset = {z₀} := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
      change (G_q : OnePoint ℂ → OnePoint ℂ) x = z₀ ↔ x = z₀
      rw [coe_rationalFiniteIterate hf q]
      exact Set.ext_iff.mp hfib_single x
    rw [htoFin, Finset.sum_singleton] at hdeg_sum
    rw [hdeg_sum, coe_rationalFiniteIterate hf q] at hdeg_Gq
    exact hdeg_Gq
  let e := chartAt ℂ z₀
  have hz₀e : z₀ ∈ e.source := mem_chart_source ℂ z₀
  let φ_loc : ℂ → ℂ := fun w ↦ e (f^[q] (e.symm w)) - e z₀
  have hmd_fq : ∀ᶠ u in 𝓝 z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[q]) u :=
    Eventually.of_forall fun u ↦ by
      rw [← coe_rationalFiniteIterate hf q]
      exact G_q.holomorphic u
  have han_φ : AnalyticAt ℂ φ_loc (e z₀) := by
    have h1 := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_fq
    rw [hfq_z₀] at h1
    exact h1.sub analyticAt_const
  have hφ0 : φ_loc (e z₀) = 0 := by simp [φ_loc, e.left_inv hz₀e, hfq_z₀]
  have hderiv0 : deriv φ_loc (e z₀) = 0 := by
    by_contra hd_nz
    have hord1 : analyticOrderAt φ_loc (e z₀) = 1 := by
      have h1 := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hmd_fq
      rw [hfq_z₀] at h1
      have hd_eq : deriv (fun w ↦ e (f^[q] (e.symm w))) (e z₀) ≠ 0 := by
        simpa [φ_loc, deriv_sub_const] using hd_nz
      simpa [φ_loc, e.left_inv hz₀e, hfq_z₀] using
        h1.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd_eq
    have hm1 : TauCeti.RiemannSurface.localMultiplicity (f^[q]) z₀ = 1 := by
      rw [TauCeti.RiemannSurface.localMultiplicity_def, hfq_z₀]
      change analyticOrderNatAt φ_loc (e z₀) = 1
      rw [analyticOrderNatAt, hord1]
      rfl
    omega
  have hslope_small : ∀ᶠ w : ℂ in 𝓝 (e z₀), ‖φ_loc w‖ ≤ (1 / 2) * ‖w - e z₀‖ := by
    filter_upwards [(hderiv0 ▸ han_φ.differentiableAt.hasDerivAt).isLittleO.bound
      (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
    simpa [hφ0] using hw
  obtain ⟨m_z₀, hm_z₀⟩ := exists_smul_infty_eq z₀
  let a₁ : OnePoint ℂ := m_z₀ • ((0 : ℂ) : OnePoint ℂ)
  let a₂ : OnePoint ℂ := m_z₀ • ((1 : ℂ) : OnePoint ℂ)
  let a₃ : OnePoint ℂ := m_z₀ • ((2 : ℂ) : OnePoint ℂ)
  have ha12 : a₁ ≠ a₂ := (MulAction.injective m_z₀).ne (OnePoint.coe_injective.ne zero_ne_one)
  have ha13 : a₁ ≠ a₃ := (MulAction.injective m_z₀).ne (OnePoint.coe_injective.ne (by norm_num))
  have ha23 : a₂ ≠ a₃ := (MulAction.injective m_z₀).ne (OnePoint.coe_injective.ne (by norm_num))
  have hz_ne1 : z₀ ≠ a₁ := hm_z₀ ▸ (MulAction.injective m_z₀).ne (OnePoint.coe_ne_infty 0).symm
  have hz_ne2 : z₀ ≠ a₂ := hm_z₀ ▸ (MulAction.injective m_z₀).ne (OnePoint.coe_ne_infty 1).symm
  have hz_ne3 : z₀ ≠ a₃ := hm_z₀ ▸ (MulAction.injective m_z₀).ne (OnePoint.coe_ne_infty 2).symm
  have havoid : ∀ᶠ w : ℂ in 𝓝 (e z₀),
      w ∈ e.target ∧ e.symm w ∈ e.source ∧ f^[q] (e.symm w) ∈ e.source ∧
      e.symm w ≠ a₁ ∧ e.symm w ≠ a₂ ∧ e.symm w ≠ a₃ := by
    have hfq_cont : ContinuousAt (fun w ↦ f^[q] (e.symm w)) (e z₀) := by
      have hc : Continuous (f^[q]) := by
        rw [← coe_rationalFiniteIterate hf q]
        exact G_q.holomorphic.continuous
      exact hc.continuousAt.comp (e.continuousAt_symm (e.map_source hz₀e))
    filter_upwards [e.open_target.mem_nhds (e.map_source hz₀e),
      (e.tendsto_symm hz₀e).eventually (e.open_source.mem_nhds hz₀e),
      hfq_cont.eventually (by
        dsimp only
        rw [e.left_inv hz₀e, hfq_z₀]
        exact e.open_source.mem_nhds hz₀e),
      (e.tendsto_symm hz₀e).eventually (isOpen_ne.mem_nhds hz_ne1),
      (e.tendsto_symm hz₀e).eventually (isOpen_ne.mem_nhds hz_ne2),
      (e.tendsto_symm hz₀e).eventually (isOpen_ne.mem_nhds hz_ne3)] with
      w h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r, hr, hr_spec⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hslope_small havoid)
  let B : Set (OnePoint ℂ) := e.symm '' Metric.ball (e z₀) r
  have hB_open : IsOpen B := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    fun w hw ↦ (hr_spec hw).2.1
  have hz₀B : z₀ ∈ B := ⟨e z₀, Metric.mem_ball_self hr, e.left_inv hz₀e⟩
  have hB_maps : MapsTo (f^[q]) B B := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hsl, _, _, hfq_src, _, _, _⟩ := hr_spec hw
    refine ⟨e (f^[q] (e.symm w)), ?_, e.left_inv hfq_src⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    change ‖φ_loc w‖ < r
    calc ‖φ_loc w‖ ≤ (1 / 2) * ‖w - e z₀‖ := hsl
      _ < (1 / 2) * r := mul_lt_mul_of_pos_left hw (by norm_num)
      _ < r := by linarith
  have hB_iter : ∀ m : ℕ, MapsTo ((f^[q])^[m]) B B := by
    intro m
    induction m with
    | zero => exact fun _ hx ↦ hx
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hB_maps (ih hx)
  have hN_B : IsNormalIterateOn ∅ (f^[q]) B :=
    isNormalIterateOn_of_omits_three (E := ∅) (by simp)
      (by
        rw [← coe_rationalFiniteIterate hf q]
        exact G_q.holomorphic.mdifferentiableOn)
      hB_open (by simp) (fun _ ↦ by simp) ha12 ha13 ha23 (N₀ := 0) fun m _ x hx ↦ by
        obtain ⟨w, hw, hw_eq⟩ := hB_iter m hx
        rw [← hw_eq]
        obtain ⟨_, _, _, _, h4, h5, h6⟩ := hr_spec hw
        exact ⟨h4, h5, h6⟩
  have hz₀_Fatou : z₀ ∈ sphereFatouSet ∅ f := by
    rw [← hf.sphereFatouSet_iterate_eq_of_empty hq_pos]
    exact subset_sphereFatouSet_of_isNormalIterateOn hB_open hN_B hz₀B
  exact hz₀ hz₀_Fatou

/-- From spherical normality of `f` on `OnePoint.some '' U_c` and an interior fixed point
`g_c a = a` on an open preconnected `U_c ⊆ ℂ`, every sequence of iterate indices admits a
subsequence converging locally uniformly on `U_c` to a holomorphic planar map `L`. -/
theorem exists_planar_limit_of_isNormalIterateOn {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} {U_c : Set ℂ} (hUc_open : IsOpen U_c)
    (hUc_conn : IsPreconnected U_c) {g_c : ℂ → ℂ} (hgc_diff : DifferentiableOn ℂ g_c U_c)
    (hgc_maps : MapsTo g_c U_c U_c) {m₀ : ℕ}
    (hcoe : ∀ n : ℕ, ∀ z ∈ U_c, (f^[m₀ * n]) (z : OnePoint ℂ) = ((g_c^[n] z : ℂ) : OnePoint ℂ))
    (hN : IsNormalIterateOn E f (OnePoint.some '' U_c))
    {a : ℂ} (ha_mem : a ∈ U_c) (hfix_a : g_c a = a) (ψ : ℕ → ℕ) :
    ∃ (φ : ℕ → ℕ) (L : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ L U_c ∧ L a = a ∧
      TendstoLocallyUniformlyOn (fun k z ↦ g_c^[ψ (φ k)] z) L atTop U_c := by
  let U_sp : Set (OnePoint ℂ) := OnePoint.some '' U_c
  have hUsp_open : IsOpen U_sp := OnePoint.isOpenEmbedding_coe.isOpenMap _ hUc_open
  have ha_iter : ∀ n : ℕ, g_c^[n] a = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix_a]
  have hgc_iter_maps : ∀ n : ℕ, MapsTo (g_c^[n]) U_c U_c := by
    intro n
    induction n with
    | zero => exact fun _ hz ↦ hz
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact hgc_maps (ih hz)
  have hgc_iter_diff : ∀ n : ℕ, DifferentiableOn ℂ (g_c^[n]) U_c := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ']
      exact (hgc_diff _ (hgc_iter_maps n hz)).comp z (ih z hz) (hgc_iter_maps n)
  obtain ⟨φ, h_sp, hφ, hh_cont, hconv_sp⟩ :=
    hN.exists_tendstoLocallyUniformlyOn hUsp_open (fun k ↦ m₀ * ψ k)
  have hh_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h_sp U_sp :=
    mdifferentiableOn_limit_of_tendstoLocallyUniformlyOn hUsp_open
      (fun k x hx ↦ by
        obtain ⟨z, hz, rfl⟩ := hx
        have hc_at :
            DifferentiableAt ℂ (g_c^[ψ (φ k)]) (OnePoint.affineChart (z : OnePoint ℂ)) := by
          simpa using (hgc_iter_diff (ψ (φ k)) z hz).differentiableAt (hUc_open.mem_nhds hz)
        have h_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
            (fun y : OnePoint ℂ ↦ ((g_c^[ψ (φ k)] (OnePoint.affineChart y) : ℂ) : OnePoint ℂ))
            (z : OnePoint ℂ) :=
          (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
            (mdifferentiableAt_iff_differentiableAt.mpr hc_at)).comp (z : OnePoint ℂ)
            (mdifferentiableAt_atlas (chart_mem_atlas ℂ (z : OnePoint ℂ))
              (mem_chart_source ℂ (z : OnePoint ℂ)))
        have hev : f^[m₀ * ψ (φ k)] =ᶠ[𝓝 (z : OnePoint ℂ)]
            fun y ↦ ((g_c^[ψ (φ k)] (OnePoint.affineChart y) : ℂ) : OnePoint ℂ) := by
          filter_upwards [hUsp_open.mem_nhds ⟨z, hz, rfl⟩] with y hy
          obtain ⟨w, hw, rfl⟩ := hy
          simp [hcoe (ψ (φ k)) w hw]
        exact (h_at.congr_of_eventuallyEq hev).mdifferentiableWithinAt)
      hh_cont hconv_sp
  have hha : h_sp (a : OnePoint ℂ) = (a : OnePoint ℂ) := by
    have hpt := hconv_sp.tendsto_at ⟨a, ha_mem, rfl⟩
    simp only [Function.comp_apply] at hpt
    have hconst : (fun k ↦ riemannSphereEquiv (f^[m₀ * ψ (φ k)] (a : OnePoint ℂ))) =
        fun _ ↦ riemannSphereEquiv (a : OnePoint ℂ) := funext fun k ↦ by
      rw [hcoe (ψ (φ k)) a ha_mem, ha_iter]
    rw [hconst] at hpt
    exact riemannSphereEquiv.injective (tendsto_nhds_unique hpt tendsto_const_nhds)
  -- Hurwitz at `∞` in `OnePoint.invChart` rules out `h_sp (z : OnePoint ℂ) = ∞` on `U_c`.
  have hh_ninf : ∀ z ∈ U_c, h_sp (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := by
    intro z₀ hz₀ hz₀_inf
    let H : ℂ → OnePoint ℂ := fun z ↦ h_sp (z : OnePoint ℂ)
    have hH_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H U_c := fun z hz ↦
      (((hh_md (z : OnePoint ℂ) ⟨z, hz, rfl⟩).mdifferentiableAt
        (hUsp_open.mem_nhds ⟨z, hz, rfl⟩)).comp z
        (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)).mdifferentiableWithinAt
    have hHz₀_src : H z₀ ∈ OnePoint.invChart.source := by
      change h_sp (z₀ : OnePoint ℂ) ∈ OnePoint.invChart.source
      rw [hz₀_inf, OnePoint.invChart_source, mem_compl_singleton_iff]
      exact (OnePoint.coe_ne_infty 0).symm
    have hK_open : IsOpen (riemannSphereEquiv '' OnePoint.invChart.source) :=
      riemannSphereEquiv.isOpenMap _ OnePoint.invChart.open_source
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hK_open (riemannSphereEquiv (H z₀))
      ⟨H z₀, hHz₀_src, rfl⟩
    have hH_cont : ContinuousAt H z₀ :=
      (hH_md z₀ hz₀).mdifferentiableAt (hUc_open.mem_nhds hz₀) |>.continuousAt
    obtain ⟨r, hr, hr_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (hUc_open.mem_nhds hz₀)
        (Metric.tendsto_nhds.mp (riemannSphereEquiv.continuous.continuousAt.comp hH_cont).tendsto
          (ε / 2) (half_pos hε)))
    let B : Set ℂ := Metric.ball z₀ r
    have hB_sub : Metric.closedBall z₀ r ⊆ U_c := fun w hw ↦ (hr_ball hw).1
    have hunif_B := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUsp_open).mp
      hconv_sp (OnePoint.some '' Metric.closedBall z₀ r) (image_mono hB_sub)
      ((isCompact_closedBall z₀ r).image OnePoint.continuous_coe)
    let q_lim : ℂ → ℂ := fun w ↦ OnePoint.invChart (H w)
    let q_seq (k : ℕ) : ℂ → ℂ := fun w ↦ OnePoint.invChart ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ)
    have hev_src : ∀ᶠ k : ℕ in atTop, ∀ w ∈ Metric.closedBall z₀ r,
        ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ) ∈ OnePoint.invChart.source := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_B (ε / 2) (half_pos hε)] with k hk w hw
      have hd1 := hk (w : OnePoint ℂ) ⟨w, hw, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, hcoe (ψ (φ k)) w (hB_sub hw)] at hd1
      have hd2 := (hr_ball hw).2
      have hlt : dist (riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ))
          (riemannSphereEquiv (H z₀)) < ε := by
        calc dist (riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ))
              (riemannSphereEquiv (H z₀))
            ≤ dist (riemannSphereEquiv (H w))
                (riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ)) +
              dist (riemannSphereEquiv (H w)) (riemannSphereEquiv (H z₀)) := by
              rw [dist_comm (riemannSphereEquiv (H w))]
              exact dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
          _ = ε := add_halves ε
      obtain ⟨u, hue, hu_eq⟩ := hball_ε hlt
      exact riemannSphereEquiv.injective hu_eq.symm ▸ hue
    have hq_seq_diff : ∀ᶠ k : ℕ in atTop, DifferentiableOn ℂ (q_seq k) B := by
      filter_upwards [hev_src] with k hk w hw
      have hw_cl := Metric.ball_subset_closedBall hw
      have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart
          ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ) := by
        rw [← OnePoint.chartAt_infty (𝕜 := ℂ)]
        exact mdifferentiableAt_atlas (chart_mem_atlas ℂ (∞ : OnePoint ℂ)) (hk w hw_cl)
      have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun u : ℂ ↦ ((g_c^[ψ (φ k)] u : ℂ) : OnePoint ℂ)) w :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr (mdifferentiableAt_iff_differentiableAt.mpr
          ((hgc_iter_diff (ψ (φ k)) w (hB_sub hw_cl)).differentiableAt
            (hUc_open.mem_nhds (hB_sub hw_cl))))
      exact (mdifferentiableAt_iff_differentiableAt.mp
        (hinv_md.comp w hcoe_md)).differentiableWithinAt
    have hq_conv : TendstoLocallyUniformlyOn q_seq q_lim atTop B := by
      refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      let M_sp := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      have : CompactSpace M_sp := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      let K_cl : Set M_sp := Metric.closedBall (riemannSphereEquiv (H z₀)) (3 * ε / 4)
      have hK_cl_sub : K_cl ⊆ riemannSphereEquiv '' OnePoint.invChart.source := fun p hp ↦
        hball_ε ((Metric.mem_closedBall.mp hp).trans_lt (by linarith))
      have hinv_cont : ContinuousOn (OnePoint.invChart ∘ riemannSphereEquiv.symm) K_cl :=
        OnePoint.invChart.continuousOn_toFun.comp riemannSphereEquiv.symm.continuous.continuousOn
          fun p hp ↦ by
            obtain ⟨u, hue, rfl⟩ := hK_cl_sub hp
            simpa using hue
      obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
        (Metric.isClosed_closedBall.isCompact.uniformContinuousOn_of_continuous hinv_cont) δ hδ
      let η' := min η (ε / 4)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_B η' (lt_min hη (by positivity))] with
        k hk w hw
      have hw_cl := Metric.ball_subset_closedBall hw
      have hd_lt := hk (w : OnePoint ℂ) ⟨w, hw_cl, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, hcoe (ψ (φ k)) w (hB_sub hw_cl)] at hd_lt
      have hp1 : riemannSphereEquiv (H w) ∈ K_cl :=
        Metric.mem_closedBall.mpr ((hr_ball hw_cl).2.le.trans (by linarith))
      have hp2 : riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ) ∈ K_cl := by
        rw [Metric.mem_closedBall]
        calc dist (riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ))
              (riemannSphereEquiv (H z₀))
            ≤ dist (riemannSphereEquiv (H w))
                (riemannSphereEquiv ((g_c^[ψ (φ k)] w : ℂ) : OnePoint ℂ)) +
              dist (riemannSphereEquiv (H w)) (riemannSphereEquiv (H z₀)) := by
              rw [dist_comm (riemannSphereEquiv (H w))]
              exact dist_triangle _ _ _
          _ ≤ η' + ε / 2 := add_le_add hd_lt.le (hr_ball hw_cl).2.le
          _ ≤ 3 * ε / 4 := by linarith [min_le_right η (ε / 4)]
      simpa [q_lim, q_seq] using huc _ hp1 _ hp2 (hd_lt.trans_le (min_le_left _ _))
    have hq_nz : ∃ᶠ k : ℕ in atTop, ∀ w ∈ B, q_seq k w ≠ 0 := by
      refine (hev_src.mono fun k hk w hw h0 ↦ ?_).frequently
      have hw_src := hk w (Metric.ball_subset_closedBall hw)
      rw [OnePoint.invChart_source, mem_compl_singleton_iff] at hw_src
      simp only [q_seq, OnePoint.invChart_coe] at h0
      exact inv_ne_zero (fun h0_c ↦ hw_src (congrArg OnePoint.some h0_c)) h0
    have hq_all0 : ∀ w ∈ B, q_lim w = 0 := by
      by_contra hnc_B
      exact TauCeti.hurwitz_forall_ne Metric.isOpen_ball (convex_ball z₀ r).isPreconnected
        hq_seq_diff hq_conv hq_nz hnc_B z₀ (Metric.mem_ball_self hr)
        (by simp [q_lim, H, hz₀_inf])
    have hH_const : ∀ w ∈ B, H w = (∞ : OnePoint ℂ) := fun w hw ↦ by
      have hw_src : H w ∈ OnePoint.invChart.source := by
        obtain ⟨u, hue, hu_eq⟩ := hball_ε
          ((hr_ball (Metric.ball_subset_closedBall hw)).2.trans (half_lt_self hε))
        exact riemannSphereEquiv.injective hu_eq.symm ▸ hue
      have h1 := congrArg OnePoint.invChart.symm (hq_all0 w hw)
      rw [OnePoint.invChart.left_inv hw_src] at h1
      simpa using h1
    have hUsp_conn : IsPreconnected U_sp :=
      hUc_conn.image OnePoint.some OnePoint.continuous_coe.continuousOn
    rcases eqOn_or_countable_eq_of_mdifferentiableOn hUsp_open hUsp_conn
        hh_md (mdifferentiable_const (c := (∞ : OnePoint ℂ))).mdifferentiableOn with heq_all | hcnt
    · exact OnePoint.coe_ne_infty a (hha.symm.trans (heq_all ⟨a, ha_mem, rfl⟩))
    · have hcnt_ball : (Metric.ball z₀ r).Countable := by
        refine (hcnt.preimage OnePoint.coe_injective).mono fun w hw ↦ ?_
        exact ⟨⟨w, hB_sub (Metric.ball_subset_closedBall hw), rfl⟩, hH_const w hw⟩
      exact not_countable_ball_complex_local z₀ hr hcnt_ball
  let L : ℂ → ℂ := fun z ↦ OnePoint.affineChart (h_sp (z : OnePoint ℂ))
  have hL_coe : ∀ z ∈ U_c, h_sp (z : OnePoint ℂ) = (L z : OnePoint ℂ) := fun z hz ↦ by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hh_ninf z hz)
    simp [L, ← hw]
  have hL_diff : DifferentiableOn ℂ L U_c := fun z hz ↦ by
    have hH_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ h_sp (w : OnePoint ℂ)) z :=
      ((hh_md (z : OnePoint ℂ) ⟨z, hz, rfl⟩).mdifferentiableAt
        (hUsp_open.mem_nhds ⟨z, hz, rfl⟩)).comp z
        (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)
    have hev : (fun w : ℂ ↦ h_sp (w : OnePoint ℂ)) =ᶠ[𝓝 z] fun w ↦ (L w : OnePoint ℂ) := by
      filter_upwards [hUc_open.mem_nhds hz] with w hw
      exact hL_coe w hw
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (OnePoint.mdifferentiableAt_coe_comp_iff.mp (hH_at.congr_of_eventuallyEq hev.symm))
      ).differentiableWithinAt
  have hLa : L a = a := OnePoint.coe_injective ((hL_coe a ha_mem).symm.trans hha)
  refine ⟨φ, L, hφ, hL_diff, hLa, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUc_open]
  intro K hKUc hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M_sp := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace M_sp := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact Eventually.of_forall fun _ _ hx ↦ False.elim hx
  · have hLK_cpt : IsCompact ((fun z : ℂ ↦ riemannSphereEquiv (L z : OnePoint ℂ)) '' K) :=
      hK.image_of_continuousOn (riemannSphereEquiv.continuous.comp_continuousOn
        (OnePoint.continuous_coe.comp_continuousOn (hL_diff.continuousOn.mono hKUc)))
    obtain ⟨_, ⟨z_m, _, rfl⟩, hz_min⟩ := hLK_cpt.exists_isMinOn (hK_ne.image _)
      (continuous_id.dist continuous_const).continuousOn
    let δ_inf : ℝ :=
      dist (riemannSphereEquiv (L z_m : OnePoint ℂ)) (riemannSphereEquiv (∞ : OnePoint ℂ)) / 2
    have hδ_pos : 0 < δ_inf := half_pos (dist_pos.mpr
      (riemannSphereEquiv.injective.ne (OnePoint.coe_ne_infty (L z_m))))
    let K_away : Set M_sp := {p : M_sp | δ_inf ≤ dist p (riemannSphereEquiv (∞ : OnePoint ℂ))}
    have haff_cont : ContinuousOn (OnePoint.affineChart ∘ riemannSphereEquiv.symm) K_away :=
      OnePoint.affineChart.continuousOn_toFun.comp riemannSphereEquiv.symm.continuous.continuousOn
        fun p hp ↦ by
          rw [OnePoint.affineChart_source, mem_compl_singleton_iff]
          intro h_eq
          have hp_eq : p = riemannSphereEquiv (∞ : OnePoint ℂ) := by
            rw [← h_eq, riemannSphereEquiv.apply_symm_apply]
          have hd0 : δ_inf ≤ 0 := by
            change δ_inf ≤ dist p (riemannSphereEquiv (∞ : OnePoint ℂ)) at hp
            simpa [hp_eq] using hp
          linarith
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
        |>.uniformContinuousOn_of_continuous haff_cont) ε hε
    let η' := min η δ_inf
    have hunif_K := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUsp_open).mp
      hconv_sp (OnePoint.some '' K) (image_mono hKUc) (hK.image OnePoint.continuous_coe)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_K η' (lt_min hη hδ_pos)] with
      k hk z hzK
    have hd_lt := hk (z : OnePoint ℂ) ⟨z, hzK, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, hcoe (ψ (φ k)) z (hKUc hzK),
      hL_coe z (hKUc hzK)] at hd_lt
    have hmin_z : dist (riemannSphereEquiv (L z_m : OnePoint ℂ))
        (riemannSphereEquiv (∞ : OnePoint ℂ)) ≤
        dist (riemannSphereEquiv (L z : OnePoint ℂ))
        (riemannSphereEquiv (∞ : OnePoint ℂ)) :=
      isMinOn_iff.mp hz_min (riemannSphereEquiv (L z : OnePoint ℂ)) ⟨z, hzK, rfl⟩
    have hp1 : riemannSphereEquiv (L z : OnePoint ℂ) ∈ K_away := by
      change δ_inf ≤ _
      dsimp only [δ_inf] at hδ_pos ⊢
      linarith [hδ_pos]
    have hp2 : riemannSphereEquiv ((g_c^[ψ (φ k)] z : ℂ) : OnePoint ℂ) ∈ K_away := by
      change δ_inf ≤ _
      have htri := dist_triangle (riemannSphereEquiv (L z : OnePoint ℂ))
        (riemannSphereEquiv ((g_c^[ψ (φ k)] z : ℂ) : OnePoint ℂ))
        (riemannSphereEquiv (∞ : OnePoint ℂ))
      have h2δ : 2 * δ_inf ≤ dist (riemannSphereEquiv (L z : OnePoint ℂ))
          (riemannSphereEquiv (∞ : OnePoint ℂ)) := by
        dsimp only [δ_inf]
        linarith
      linarith [hd_lt.le.trans (min_le_right η δ_inf)]
    simpa using huc _ hp1 _ hp2 (hd_lt.trans_le (min_le_left _ _))

/-- If `g_c : ℂ → ℂ` maps a preconnected open `U_c` into itself with two distinct fixed points
`a ≠ b` in `U_c` and normal subsequence extraction into `U_c`, then `g_c` admits a holomorphic
right-inverse `ψ₀ : U_c → U_c`. -/
theorem exists_rightInverse_of_two_fixedPts_normal {U_c : Set ℂ} (hUc_open : IsOpen U_c)
    (hUc_conn : IsPreconnected U_c) {g_c : ℂ → ℂ} (hgc_diff : DifferentiableOn ℂ g_c U_c)
    (_hgc_maps : MapsTo g_c U_c U_c) {a b : ℂ} (ha : a ∈ U_c) (hb : b ∈ U_c) (hab : a ≠ b)
    (_hfix_a : g_c a = a) (hfix_b : g_c b = b)
    (hextr : ∀ ψ : ℕ → ℕ, ∃ (φ : ℕ → ℕ) (L : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ L U_c ∧ MapsTo L U_c U_c ∧ L a = a ∧
      TendstoLocallyUniformlyOn (fun k z ↦ g_c^[ψ (φ k)] z) L atTop U_c) :
    ∃ ψ₀ : ℂ → ℂ, DifferentiableOn ℂ ψ₀ U_c ∧ MapsTo ψ₀ U_c U_c ∧ ∀ w ∈ U_c, g_c (ψ₀ w) = w := by
  obtain ⟨φ₁, h₀, hφ₁, hh₀_diff, hh₀_maps, hh₀_a, hconv₁⟩ := hextr id
  have hb_iter : ∀ n : ℕ, g_c^[n] b = b := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix_b]
  have hh₀_b : h₀ b = b := by
    have hpt := hconv₁.tendsto_at hb
    have hconst : (fun i ↦ g_c^[id (φ₁ i)] b) = fun _ ↦ b := funext fun i ↦ hb_iter (φ₁ i)
    rw [hconst] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  let d (k : ℕ) : ℕ := φ₁ (k + 1) - φ₁ k - 1
  have hd_eq : ∀ k : ℕ, (d k + 1) + φ₁ k = φ₁ (k + 1) := fun k ↦ by
    have hlt := hφ₁ (lt_add_one k)
    dsimp only [d]
    omega
  obtain ⟨φ₂, ψ₀, hφ₂, hψ₀_diff, hψ₀_maps, _, hconv₂⟩ := hextr d
  have hcomp_eq : ∀ z ∈ U_c, g_c (ψ₀ (h₀ z)) = h₀ z := fun z hz ↦ by
    have hhz_mem : h₀ z ∈ U_c := hh₀_maps hz
    obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUc_open.mem_nhds hhz_mem)
    have hunif_B := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUc_open).mp
      hconv₂ (Metric.closedBall (h₀ z) r) hrb (isCompact_closedBall (h₀ z) r)
    have hz_seq : Tendsto (fun k ↦ g_c^[φ₁ (φ₂ k)] z) atTop (𝓝 (h₀ z)) :=
      (hconv₁.tendsto_at hz).comp hφ₂.tendsto_atTop
    have hz_next : Tendsto (fun k ↦ g_c^[φ₁ (φ₂ k + 1)] z) atTop (𝓝 (h₀ z)) :=
      (hconv₁.tendsto_at hz).comp (StrictMono.tendsto_atTop fun i j hij ↦
        Nat.add_lt_add_right (hφ₂ hij) 1)
    have hψ_lim : Tendsto (fun k ↦ ψ₀ (g_c^[φ₁ (φ₂ k)] z)) atTop (𝓝 (ψ₀ (h₀ z))) :=
      ((hψ₀_diff _ hhz_mem).differentiableAt (hUc_open.mem_nhds hhz_mem)).continuousAt.tendsto.comp
        hz_seq
    have hdiff_zero : Tendsto (fun k ↦ dist (g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z))
        (ψ₀ (g_c^[φ₁ (φ₂ k)] z))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hz_seq.eventually (Metric.closedBall_mem_nhds (h₀ z) hr),
        Metric.tendstoUniformlyOn_iff.mp hunif_B ε hε] with k hzk hku
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg, dist_comm] using hku _ hzk
    have hinner_lim : Tendsto (fun k ↦ g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z)) atTop
        (𝓝 (ψ₀ (h₀ z))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hdiff_zero (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp hψ_lim (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk1
      calc dist (g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z)) (ψ₀ (h₀ z))
          ≤ dist (g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z)) (ψ₀ (g_c^[φ₁ (φ₂ k)] z)) +
            dist (ψ₀ (g_c^[φ₁ (φ₂ k)] z)) (ψ₀ (h₀ z)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hk1 hk2
        _ = ε := add_halves ε
    have houter_lim : Tendsto (fun k ↦ g_c (g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z))) atTop
        (𝓝 (g_c (ψ₀ (h₀ z)))) :=
      ((hgc_diff _ (hψ₀_maps hhz_mem)).differentiableAt
        (hUc_open.mem_nhds (hψ₀_maps hhz_mem))).continuousAt.tendsto.comp hinner_lim
    have hseq_eq : (fun k ↦ g_c (g_c^[d (φ₂ k)] (g_c^[φ₁ (φ₂ k)] z))) =
        fun k ↦ g_c^[φ₁ (φ₂ k + 1)] z := funext fun k ↦ by
      rw [← Function.iterate_succ_apply' g_c (d (φ₂ k)), ← Function.iterate_add_apply, hd_eq]
    rw [hseq_eq] at houter_lim
    exact tendsto_nhds_unique houter_lim hz_next
  -- `h₀ '' U_c` is a neighborhood of `h₀ a = a` since `h₀` is nonconstant (`h₀ a ≠ h₀ b`).
  have hh₀_an : AnalyticOnNhd ℂ h₀ U_c := hh₀_diff.analyticOnNhd hUc_open
  have hh₀_nc : ¬ EventuallyConst h₀ (𝓝 a) := by
    intro hconst
    obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
    have heq := hh₀_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc_conn ha hc
    have hca : c = a := by simpa [hh₀_a] using (heq ha).symm
    have hcb : c = b := by simpa [hh₀_b] using (heq hb).symm
    exact hab (hca.symm.trans hcb)
  have hnhds_im : h₀ '' U_c ∈ 𝓝 (h₀ a) := by
    have hmd_nhds : ∀ᶠ z in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h₀ z :=
      Filter.mem_of_superset (hUc_open.mem_nhds ha) fun z hz ↦
        mdifferentiableAt_iff_differentiableAt.mpr ((hh₀_an z hz).differentiableAt)
    exact TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hmd_nhds hh₀_nc
      (mem_map.mpr (mem_of_superset (hUc_open.mem_nhds ha) (subset_preimage_image h₀ U_c)))
  have hcomp_an : AnalyticOnNhd ℂ (g_c ∘ ψ₀) U_c :=
    ((hgc_diff.comp hψ₀_diff hψ₀_maps).analyticOnNhd hUc_open)
  have hev_id : g_c ∘ ψ₀ =ᶠ[𝓝 a] id := by
    rw [← hh₀_a]
    filter_upwards [hnhds_im] with w hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact hcomp_eq z hz
  refine ⟨ψ₀, hψ₀_diff, hψ₀_maps, fun w hw ↦ ?_⟩
  exact hcomp_an.eqOn_of_preconnected_of_eventuallyEq
    (differentiableOn_id.analyticOnNhd hUc_open) hUc_conn ha hev_id hw

/-- No map of class $\mathbb{K}$ with nonempty singularity set $E$ has a singleton spherical
Julia set (`(sphereJuliaSet E f).ncard ≠ 1`). -/
theorem IsClassK.not_ncard_sphereJuliaSet_eq_one {E : Set (OnePoint ℂ)}
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK E f) (hE : E.Nonempty) :
    (sphereJuliaSet E f).ncard ≠ 1 := by
  intro hcard1
  obtain ⟨z₀, hz₀E⟩ := hE
  obtain ⟨m, hm_inf⟩ := exists_smul_infty_eq z₀
  let hm : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul m⁻¹
  let E' : Set (OnePoint ℂ) := hm '' E
  let f' : OnePoint ℂ → OnePoint ℂ := hm ∘ f ∘ hm.symm
  have hf' : IsClassK E' f' := hf.conj_smul m⁻¹
  have hinf_E' : (∞ : OnePoint ℂ) ∈ E' := ⟨z₀, hz₀E, by simp [hm, ← hm_inf]⟩
  have hJ'_eq : sphereJuliaSet E' f' = {(∞ : OnePoint ℂ)} := by
    have hcard_J' : (sphereJuliaSet E' f').ncard = 1 := by
      rw [sphereJuliaSet_conj_smul, Set.ncard_image_of_injective _ hm.injective, hcard1]
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard_J'
    have hinf_J' : (∞ : OnePoint ℂ) ∈ sphereJuliaSet E' f' :=
      singularitySet_subset_sphereJuliaSet E' f' hinf_E'
    rw [hu] at hinf_J' ⊢
    rw [mem_singleton_iff.mp hinf_J']
  have hE'_eq : E' = {(∞ : OnePoint ℂ)} :=
    Subset.antisymm (hJ'_eq ▸ singularitySet_subset_sphereJuliaSet E' f')
      (singleton_subset_iff.mpr hinf_E')
  have hF'_eq : sphereFatouSet E' f' = OnePoint.some '' Set.univ := by
    rw [← compl_sphereJuliaSet E' f', hJ'_eq]
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp
  have hf'_finite : ∀ z : ℂ, f' (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := fun z hz_inf ↦ by
    have hzF : (z : OnePoint ℂ) ∈ sphereFatouSet E' f' := hF'_eq ▸ ⟨z, mem_univ z, rfl⟩
    have hfzF := hf'.mapsTo_sphereFatouSet hzF
    rw [hF'_eq, hz_inf] at hfzF
    obtain ⟨w, -, hw⟩ := hfzF
    exact OnePoint.coe_ne_infty w hw
  let G : ℂ → ℂ := fun z ↦ OnePoint.affineChart (f' (z : OnePoint ℂ))
  have hG_coe : ∀ z : ℂ, f' (z : OnePoint ℂ) = (G z : OnePoint ℂ) := fun z ↦ by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hf'_finite z)
    simp [G, ← hw]
  have hG_diff : Differentiable ℂ G := fun z ↦ by
    have hzEc : (z : OnePoint ℂ) ∈ E'ᶜ := by simp [hE'_eq]
    have hmd_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ f' (w : OnePoint ℂ)) z :=
      (hf'.mdifferentiableAt hzEc).comp z
        (OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id)
    rw [show (fun w : ℂ ↦ f' (w : OnePoint ℂ)) = fun w ↦ (G w : OnePoint ℂ) from
      funext hG_coe] at hmd_at
    exact mdifferentiableAt_iff_differentiableAt.mp
      (OnePoint.mdifferentiableAt_coe_comp_iff.mp hmd_at)
  have hG_tr : Complex.IsTranscendentalEntire G := by
    rw [Complex.isTranscendentalEntire_iff]
    refine ⟨hG_diff, ?_⟩
    intro p hp
    by_cases hdeg0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp
      exact hf'.not_eventuallyConst (z := ((0 : ℂ) : OnePoint ℂ)) (by simp [hE'_eq])
        (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨(p.coeff 0 : OnePoint ℂ), by
          filter_upwards [(isOpen_sphereFatouSet E' f').mem_nhds
            (hF'_eq ▸ ⟨0, mem_univ 0, rfl⟩)] with y hy
          obtain ⟨w, -, rfl⟩ := hF'_eq ▸ hy
          simp [hG_coe, hp]⟩)
    · have hp_deg_pos : 0 < p.degree := by
        by_contra hle
        push Not at hle
        rw [Polynomial.degree_le_zero_iff.mp hle, Polynomial.natDegree_C] at hdeg0
        exact hdeg0 rfl
      have h1 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 3 < ‖p.eval z‖ :=
        (p.tendsto_norm_atTop hp_deg_pos tendsto_norm_cobounded_atTop).eventually_gt_atTop 3
      obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp
        (Bornology.isBounded_compl_iff.mpr h1)
      let R : ℝ := max R₀ 1
      let V : Set (OnePoint ℂ) := (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ
      have hV_open : IsOpen V :=
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hinf_V : (∞ : OnePoint ℂ) ∈ V := fun ⟨w, _, hw⟩ ↦ OnePoint.coe_ne_infty w hw
      obtain ⟨w, ⟨hwV, hwEc⟩, hfw0 | hfw1 | hfw2⟩ :=
        hf'.exists_mem_inter_compl_eq_of_three hinf_E' hV_open hinf_V
          (a := ((0 : ℂ) : OnePoint ℂ)) (b := ((1 : ℂ) : OnePoint ℂ))
          (c := ((2 : ℂ) : OnePoint ℂ))
          (OnePoint.coe_injective.ne zero_ne_one)
          (OnePoint.coe_injective.ne (by norm_num))
          (OnePoint.coe_injective.ne (by norm_num))
      · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa [hE'_eq] using hwEc)
        have hgt : 3 < ‖p.eval z‖ := by
          by_contra hle
          exact hwV ⟨z, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₀ hle)).trans
            (le_max_left R₀ 1)), rfl⟩
        rw [← congrFun hp z, OnePoint.coe_injective ((hG_coe z).symm.trans hfw0),
          norm_zero] at hgt
        linarith
      · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa [hE'_eq] using hwEc)
        have hgt : 3 < ‖p.eval z‖ := by
          by_contra hle
          exact hwV ⟨z, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₀ hle)).trans
            (le_max_left R₀ 1)), rfl⟩
        rw [← congrFun hp z, OnePoint.coe_injective ((hG_coe z).symm.trans hfw1),
          norm_one] at hgt
        linarith
      · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa [hE'_eq] using hwEc)
        have hgt : 3 < ‖p.eval z‖ := by
          by_contra hle
          exact hwV ⟨z, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₀ hle)).trans
            (le_max_left R₀ 1)), rfl⟩
        have h2 : G z = 2 := OnePoint.coe_injective ((hG_coe z).symm.trans hfw2)
        rw [← congrFun hp z, h2] at hgt
        norm_num at hgt
  let G₂ : ℂ → ℂ := G ∘ G
  have hG₂_tr : Complex.IsTranscendentalEntire G₂ := hG_tr.comp hG_tr
  have hG₂_diff : Differentiable ℂ G₂ := ((Complex.isTranscendentalEntire_def G₂).mp hG₂_tr).1
  obtain ⟨a, ha_fix⟩ := hG_tr.infinite_fixedPts_iterate_two.nonempty
  obtain ⟨b, hb_fix⟩ := (hG_tr.infinite_fixedPts_iterate_two.sdiff (finite_singleton a)).nonempty
  have hf'_iter2 : ∀ n : ℕ, ∀ z ∈ (Set.univ : Set ℂ),
      (f'^[2 * n]) (z : OnePoint ℂ) = ((G₂^[n] z : ℂ) : OnePoint ℂ) := by
    have h1 : ∀ k : ℕ, ∀ z : ℂ, f'^[k] (z : OnePoint ℂ) = ((G^[k] z : ℂ) : OnePoint ℂ) := by
      intro k
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, hG_coe, Function.iterate_succ_apply']
    have h2 : ∀ n : ℕ, G^[2 * n] = G₂^[n] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ, Function.iterate_add, ih, Function.iterate_succ']
        rfl
    intro n z _
    rw [h1, h2]
  have hN_f' : IsNormalIterateOn E' f' (OnePoint.some '' Set.univ) :=
    hF'_eq ▸ isNormalIterateOn_sphereFatouSet E' f'
  obtain ⟨ψ₀, hψ₀_diff_on, _, hrinv⟩ := exists_rightInverse_of_two_fixedPts_normal
    isOpen_univ isPreconnected_univ hG₂_diff.differentiableOn (mapsTo_univ _ _)
    (mem_univ a) (mem_univ b) (Ne.symm hb_fix.2) ha_fix hb_fix.1 fun ψ ↦ by
      obtain ⟨φ, L, hφ, hL_diff, hLa, hL_conv⟩ :=
        exists_planar_limit_of_isNormalIterateOn isOpen_univ isPreconnected_univ
          hG₂_diff.differentiableOn (mapsTo_univ _ _) hf'_iter2 hN_f' (mem_univ a) ha_fix ψ
      exact ⟨φ, L, hφ, hL_diff, mapsTo_univ _ _, hLa, hL_conv⟩
  have hψ₀_diff : Differentiable ℂ ψ₀ := differentiableOn_univ.mp hψ₀_diff_on
  have hψ₀_inj : Function.Injective ψ₀ :=
    Function.LeftInverse.injective fun w ↦ hrinv w (mem_univ w)
  have hψ₀_poly : ∃ p : ℂ[X], ψ₀ = p.eval := by
    by_contra hnp
    push Not at hnp
    exact (Complex.isTranscendentalEntire_iff.mpr ⟨hψ₀_diff, fun p hp ↦ hnp p hp⟩).not_injective
      hψ₀_inj
  obtain ⟨p, hp⟩ := hψ₀_poly
  have hp_surj : Function.Surjective ψ₀ := by
    rw [hp]
    intro y
    have hdeg_pos : 0 < (p - Polynomial.C y).degree := by
      by_contra hle
      push Not at hle
      let c₀ : ℂ := (p - Polynomial.C y).coeff 0
      have hle' : p - Polynomial.C y = Polynomial.C c₀ :=
        Polynomial.degree_le_zero_iff.mp hle
      have hp_eq : p = Polynomial.C (c₀ + y) := by
        calc p = (p - Polynomial.C y) + Polynomial.C y := (sub_add_cancel _ _).symm
          _ = Polynomial.C c₀ + Polynomial.C y := by rw [hle']
          _ = Polynomial.C (c₀ + y) := by rw [Polynomial.C_add]
      have h01 := hψ₀_inj.ne zero_ne_one
      rw [hp, hp_eq] at h01
      simp at h01
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C] at hw
    exact ⟨w, sub_eq_zero.mp hw⟩
  have hG₂_inj : Function.Injective G₂ := fun u v huv ↦ by
    obtain ⟨w₁, rfl⟩ := hp_surj u
    obtain ⟨w₂, rfl⟩ := hp_surj v
    have hw_eq : w₁ = w₂ := by
      rw [← hrinv w₁ (mem_univ w₁), ← hrinv w₂ (mem_univ w₂), huv]
    rw [hw_eq]
  exact hG₂_tr.not_injective hG₂_inj


end RationalAndSingletonJulia

end Dynamics
