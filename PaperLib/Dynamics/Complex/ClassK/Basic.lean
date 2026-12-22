module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap

/-!
# Class $\mathbb{K}$ Maps and Iterate Domains

Foundational definitions and regularity theory for maps of class $\mathbb{K}$ on `OnePoint ℂ`:
1. Sphere extension (`Dynamics.onePointExtend`) and class $\mathbb{K}$ maps (`Dynamics.IsClassK`),
   open mapping on $E^c$, Casorati–Weierstrass density at isolated singularities, and witnesses;
2. Co-countable iterate domains (`Dynamics.iterateDom`), holomorphicity and local nonconstancy of
   $f^{[n]}$ on $\Omega_n(f)$, and local biholomorphicity along noncritical orbits.

## Main declarations

* `Dynamics.onePointExtend`, `Dynamics.IsClassK`, `Dynamics.isClassK_def`, `Dynamics.isClassK_iff`
* `Dynamics.IsClassK.isOpen_image`, `Dynamics.IsClassK.dense_image_of_isolated`,
  `Dynamics.isClassK_of_dense_image`
* `Dynamics.isClassK_empty_of_mdifferentiable_of_ne`,
  `Dynamics.isClassK_onePointExtend_of_isTranscendentalEntire`,
  `Dynamics.not_isClassK_const`, `Dynamics.not_isClassK_of_not_countable`,
  `Dynamics.not_isClassK_univ`, `Dynamics.not_isClassK_unitCircle`,
  `Dynamics.not_isClassK_singleton_infty_id`
* `Dynamics.iterateDom`, `Dynamics.IsClassK.isOpen_iterateDom`,
  `Dynamics.IsClassK.countable_compl_iterateDom`,
  `Dynamics.IsClassK.mdifferentiableOn_iterate_iterateDom`,
  `Dynamics.IsClassK.not_eventuallyConst_iterateDom`,
  `Dynamics.IsClassK.exists_localBiholomorph_iterate`

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric OnePoint Set Topology
open scoped Manifold OnePoint

section PrivateHelpers

private lemma not_countable_ball_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball c r).Countable := by
  intro hcnt
  have hinj : Function.Injective (fun t : ℝ ↦ c + (t : ℂ)) :=
    fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  have hmaps : MapsTo (fun t : ℝ ↦ c + (t : ℂ)) (Set.Ioo 0 r) (Metric.ball c r) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1]; exact ht.2
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr ((hcnt.preimage hinj).mono hmaps)
  rw [Cardinal.mk_Ioo_real hr] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

private lemma not_countable_of_nonempty_isOpen {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUne : U.Nonempty) : ¬ U.Countable := by
  intro hUcnt
  obtain ⟨z, hz⟩ := hUne
  let c := chartAt ℂ z; have hzc : z ∈ c.source := mem_chart_source ℂ z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right)
    (c z) ⟨z, ⟨hz, hzc⟩, rfl⟩
  have hsub : c.symm '' Metric.ball (c z) r ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨u, ⟨huU, huc⟩, rfl⟩ := hball hw; rwa [c.left_inv huc]
  have hball_t : Metric.ball (c z) r ⊆ c.target := fun w hw ↦ by
    obtain ⟨u, ⟨_, huc⟩, rfl⟩ := hball hw; exact c.map_source huc
  exact not_countable_ball_complex (c z) hr
    ((Equiv.Set.imageOfInjOn c.symm _ (c.symm.injOn.mono hball_t)).countable_iff.mpr
      (hUcnt.mono hsub).to_subtype)

private lemma not_eventuallyConst_id_onePoint (z : OnePoint ℂ) :
    ¬ EventuallyConst (id : OnePoint ℂ → OnePoint ℂ) (𝓝 z) := by
  intro hconst; obtain ⟨w, hw⟩ := hconst.eventuallyEq_const
  obtain ⟨U, hUw, hUo, hzU⟩ := _root_.mem_nhds_iff.mp hw
  exact not_countable_of_nonempty_isOpen hUo ⟨z, hzU⟩ ((Set.countable_singleton w).mono hUw)

end PrivateHelpers

/-! ### Sphere Extension and Class $\mathbb{K}$ Maps -/

section ClassKDefs

/-- Extend a planar map `f : ℂ → ℂ` to `OnePoint ℂ` by sending `∞` to `∞`. -/
def onePointExtend (f : ℂ → ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ∞ fun z ↦ (f z : OnePoint ℂ)

theorem onePointExtend_def (f : ℂ → ℂ) :
    onePointExtend f = fun x ↦ x.elim ∞ fun z ↦ (f z : OnePoint ℂ) := rfl

@[simp, grind =]
theorem onePointExtend_coe (f : ℂ → ℂ) (z : ℂ) :
    onePointExtend f (z : OnePoint ℂ) = (f z : OnePoint ℂ) := rfl

@[simp, grind =]
theorem onePointExtend_infty (f : ℂ → ℂ) : onePointExtend f ∞ = ∞ := rfl

/-- A map $f : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ belongs to **class $\mathbb{K}$**
with singularity set $E \subseteq \widehat{\mathbb{C}}$ if $E$ is closed and countable, $f$ is
holomorphic into `OnePoint ℂ` and locally nonconstant on $E^c$, and $E$ is maximal. -/
def IsClassK (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  IsClosed E ∧ E.Countable ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧
    (∀ z ∈ Eᶜ, ¬ EventuallyConst f (𝓝 z)) ∧
    ∀ z ∈ E, ∀ (V : Set (OnePoint ℂ)) (g : OnePoint ℂ → OnePoint ℂ),
      IsOpen V → z ∈ V → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V → ¬ EqOn g f (V ∩ Eᶜ)

theorem isClassK_def (E : Set (OnePoint ℂ)) (f : OnePoint ℂ → OnePoint ℂ) :
    IsClassK E f =
      (IsClosed E ∧ E.Countable ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧
        (∀ z ∈ Eᶜ, ¬ EventuallyConst f (𝓝 z)) ∧
        ∀ z ∈ E, ∀ (V : Set (OnePoint ℂ)) (g : OnePoint ℂ → OnePoint ℂ),
          IsOpen V → z ∈ V → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V → ¬ EqOn g f (V ∩ Eᶜ)) := rfl

@[simp, grind =]
theorem isClassK_iff {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} :
    IsClassK E f ↔
      IsClosed E ∧ E.Countable ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ ∧
        (∀ z ∈ Eᶜ, ¬ EventuallyConst f (𝓝 z)) ∧
        ∀ z ∈ E, ∀ (V : Set (OnePoint ℂ)) (g : OnePoint ℂ → OnePoint ℂ),
          IsOpen V → z ∈ V → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V → ¬ EqOn g f (V ∩ Eᶜ) := Iff.rfl

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

theorem isClosed (hf : IsClassK E f) : IsClosed E := hf.1

theorem countable (hf : IsClassK E f) : E.Countable := hf.2.1

theorem mdifferentiableOn (hf : IsClassK E f) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ := hf.2.2.1

theorem not_eventuallyConst (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    ¬ EventuallyConst f (𝓝 z) := hf.2.2.2.1 z hz

theorem maximal (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ E) {V : Set (OnePoint ℂ)}
    {g : OnePoint ℂ → OnePoint ℂ} (hV : IsOpen V) (hzV : z ∈ V)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V) : ¬ EqOn g f (V ∩ Eᶜ) :=
  hf.2.2.2.2 z hz V g hV hzV hg

theorem isOpen_compl (hf : IsClassK E f) : IsOpen Eᶜ := hf.isClosed.isOpen_compl

theorem interior_eq_empty (hf : IsClassK E f) : interior E = ∅ := by
  by_contra hne
  exact not_countable_of_nonempty_isOpen isOpen_interior (ne_empty_iff_nonempty.mp hne)
    (hf.countable.mono interior_subset)

theorem dense_compl (hf : IsClassK E f) : Dense Eᶜ :=
  interior_eq_empty_iff_dense_compl.mp hf.interior_eq_empty

theorem nonempty_compl (hf : IsClassK E f) : Eᶜ.Nonempty := hf.dense_compl.nonempty

theorem mdifferentiableAt (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
  (hf.mdifferentiableOn z hz).mdifferentiableAt (hf.isOpen_compl.mem_nhds hz)

theorem continuousOn (hf : IsClassK E f) : ContinuousOn f Eᶜ := hf.mdifferentiableOn.continuousOn

theorem continuousAt (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) : ContinuousAt f z :=
  (hf.mdifferentiableAt hz).continuousAt

/-- Local open mapping on $E^c$: every neighborhood of $z \in E^c$ maps onto a neighborhood of
$f(z)$. -/
theorem nhds_le_map_nhds (hf : IsClassK E f) {z : OnePoint ℂ} (hz : z ∈ Eᶜ) :
    𝓝 (f z) ≤ map f (𝓝 z) :=
  TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst
    (Filter.mem_of_superset (hf.isOpen_compl.mem_nhds hz) fun _ hy ↦ hf.mdifferentiableAt hy)
    (hf.not_eventuallyConst hz)

/-- **Open mapping theorem on $E^c$**: $f$ maps every open $U \subseteq E^c$ to an open set. -/
theorem isOpen_image (hf : IsClassK E f) {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUE : U ⊆ Eᶜ) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hzU, rfl⟩
  exact hf.nhds_le_map_nhds (hUE hzU)
    (mem_map.mpr (mem_of_superset (hU.mem_nhds hzU) (subset_preimage_image f U)))

private lemma mdifferentiableAt_inv_sub (a : ℂ) : ∀ y : OnePoint ℂ, y ≠ (a : OnePoint ℂ) →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ x.elim 0 fun w ↦ (w - a)⁻¹) y := by
  intro y hy
  induction y using OnePoint.rec with
  | infty =>
    have hsub : (fun x : OnePoint ℂ ↦ OnePoint.invChart x *
        (1 - a * OnePoint.invChart x)⁻¹) =ᶠ[𝓝 (∞ : OnePoint ℂ)]
        fun x ↦ x.elim 0 fun w ↦ (w - a)⁻¹ := by
      have hopen : IsOpen ({((0 : ℂ) : OnePoint ℂ), (a : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
        (Set.Finite.isClosed (by simp)).isOpen_compl
      filter_upwards [hopen.mem_nhds (by simp [OnePoint.infty_ne_coe])] with x hx
      induction x using OnePoint.rec with
      | infty => simp
      | coe w =>
        have h0 : w ≠ 0 := fun h ↦ hx (Or.inl (congrArg OnePoint.some h))
        have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Or.inr (congrArg OnePoint.some h))
        have h1 : 1 - a * w⁻¹ ≠ 0 := fun h ↦ hwa (by
          have := congrArg (w * ·) h
          rw [mul_sub, mul_one, mul_zero, ← mul_assoc, mul_comm w a, mul_assoc,
            mul_inv_cancel₀ h0, mul_one] at this; exact this)
        simp only [OnePoint.invChart_coe, OnePoint.elim_some]; field_simp [h0, hwa, h1]
    have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart : OnePoint ℂ → ℂ) ∞ :=
      mdifferentiableAt_atlas (Or.inr rfl) (by simp)
    exact (hinv_md.mul ((mdifferentiableAt_const.sub
      (mdifferentiableAt_const.mul hinv_md)).inv (by simp))).congr_of_eventuallyEq hsub.symm
  | coe w =>
    have hwa : w ≠ a := fun h ↦ hy (congrArg OnePoint.some h)
    have hsub : (fun x : OnePoint ℂ ↦ (OnePoint.affineChart x - a)⁻¹) =ᶠ[𝓝 (w : OnePoint ℂ)]
        fun x ↦ x.elim 0 fun u ↦ (u - a)⁻¹ := by
      filter_upwards [OnePoint.isClosed_infty.isOpen_compl.mem_nhds
        (OnePoint.coe_ne_infty w)] with x hx
      induction x using OnePoint.rec with
      | infty => exact absurd rfl hx
      | coe u => simp
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ) w :=
      mdifferentiableAt_atlas (Or.inl rfl) (by simp)
    exact ((haff.sub mdifferentiableAt_const).inv
      (by simpa using sub_ne_zero.mpr hwa)).congr_of_eventuallyEq hsub.symm

/-- **Casorati–Weierstrass density at an isolated singularity**: if $c \in E$ is isolated in $E$,
then $f(V \cap E^c)$ is dense in `OnePoint ℂ` for every open neighborhood $V \ni c$. -/
theorem dense_image_of_isolated (hf : IsClassK E f) {c : OnePoint ℂ} (hc : c ∈ E)
    {V₀ : Set (OnePoint ℂ)} (hV₀ : IsOpen V₀) (hiso : V₀ ∩ E = {c})
    {V : Set (OnePoint ℂ)} (hV : IsOpen V) (hcV : c ∈ V) : Dense (f '' (V ∩ Eᶜ)) := by
  rw [dense_iff_inter_open]; intro W hW hWne; by_contra hdisj
  have hdisj' : Disjoint (f '' (V ∩ Eᶜ)) W :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ hdisj ⟨y, hy2, hy1⟩
  have hW_fin : (W ∩ Set.range (OnePoint.some : ℂ → OnePoint ℂ)).Nonempty := by
    by_contra hemp
    exact not_countable_of_nonempty_isOpen hW hWne ((Set.countable_singleton ∞).mono fun x hx ↦ by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z => exact False.elim (hemp ⟨↑z, hx, ⟨z, rfl⟩⟩))
  obtain ⟨_, haW, a, rfl⟩ := hW_fin
  obtain ⟨ε, hε, hball_W⟩ := Metric.isOpen_iff.mp (hW.preimage OnePoint.continuous_coe) a haW
  let e := chartAt ℂ c; have hce : c ∈ e.source := mem_chart_source ℂ c
  let V₁ : Set (OnePoint ℂ) := V ∩ V₀ ∩ e.source
  have hcV₁ : c ∈ V₁ := ⟨⟨hcV, (hiso.symm ▸ mem_singleton c).1⟩, hce⟩
  obtain ⟨r, hr, hball_e⟩ := Metric.isOpen_iff.mp (e.isOpen_image_of_subset_source
    ((hV.inter hV₀).inter e.open_source) inter_subset_right) (e c) ⟨c, hcV₁, rfl⟩
  let ψ : OnePoint ℂ → ℂ := fun y ↦ y.elim 0 fun w ↦ (w - a)⁻¹
  let F : ℂ → ℂ := fun z ↦ ψ (f (e.symm z))
  have hsub_V₁ : ∀ z ∈ Metric.ball (e c) r \ {e c},
      e.symm z ∈ V₁ \ {c} ∧ z ∈ e.target := fun z hz ↦ by
    obtain ⟨u, huV₁, rfl⟩ := hball_e hz.1
    refine ⟨⟨by rwa [e.left_inv huV₁.2], fun huc ↦ hz.2 (congrArg e (by
      rwa [e.left_inv huV₁.2] at huc))⟩, e.map_source huV₁.2⟩
  have hsub_VE : ∀ z ∈ Metric.ball (e c) r \ {e c}, e.symm z ∈ V ∩ Eᶜ := fun z hz ↦
    ⟨(hsub_V₁ z hz).1.1.1.1, fun hE ↦
      (hsub_V₁ z hz).1.2 (mem_singleton_iff.mp (hiso ▸ ⟨(hsub_V₁ z hz).1.1.1.2, hE⟩))⟩
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (e c) r \ {e c}) := fun z hz ↦ by
    have hz_mem := hsub_VE z hz
    have hfz_ne : f (e.symm z) ≠ (a : OnePoint ℂ) := fun h ↦
      hdisj'.notMem_of_mem_left ⟨e.symm z, hz_mem, h⟩ haW
    have hes : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ c) (hsub_V₁ z hz).2
    exact (mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_inv_sub a _ hfz_ne).comp z
      ((hf.mdifferentiableAt hz_mem.2).comp z hes))).differentiableWithinAt
  have hF_bdd : BddAbove (norm ∘ F '' (Metric.ball (e c) r \ {e c})) := by
    refine ⟨ε⁻¹, ?_⟩; rintro _ ⟨z, hz, rfl⟩; simp only [Function.comp_apply, F]
    have hfz_notW : f (e.symm z) ∉ W := fun hWmem ↦
      hdisj'.notMem_of_mem_left ⟨e.symm z, hsub_VE z hz, rfl⟩ hWmem
    cases hfx : f (e.symm z) with
    | infty => simp [ψ, inv_nonneg.mpr hε.le]
    | coe u =>
      have hu_ge : ε ≤ ‖u - a‖ := not_lt.mp fun hlt ↦
        hfz_notW (by simpa [hfx] using hball_W (mem_ball_iff_norm.mpr hlt))
      simpa [ψ, norm_inv] using inv_anti₀ hε hu_ge
  let H : ℂ → ℂ := Function.update F (e c) (limUnder (𝓝[≠] (e c)) F)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (e c) r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds (e c) hr)
      hF_diff hF_bdd
  have hH_an : AnalyticAt ℂ H (e c) := hH_diff.analyticAt (Metric.ball_mem_nhds (e c) hr)
  have hH_not_zero : ¬ H =ᶠ[𝓝 (e c)] 0 := by
    intro hzero; obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hzero
    let ρ' := min r ρ; have hρ' : 0 < ρ' := lt_min hr hρ; let w₀ : ℂ := e c + (ρ' / 2 : ℝ)
    have hw₀_ne : w₀ ≠ e c := fun h ↦
      (half_pos hρ').ne' <| Complex.ofReal_eq_zero.mp (by simpa [w₀] using congrArg (· - e c) h)
    have hw₀_ball : w₀ ∈ Metric.ball (e c) ρ' \ {e c} := by
      refine ⟨?_, hw₀_ne⟩
      rw [Metric.mem_ball, dist_eq_norm, show w₀ - e c = ((ρ' / 2 : ℝ) : ℂ) by simp [w₀],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ')]; exact half_lt_self hρ'
    have hw₀_r : w₀ ∈ Metric.ball (e c) r \ {e c} :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hw₀_ball.1, hw₀_ne⟩
    have hw₀_t : w₀ ∈ e.target := (hsub_V₁ w₀ hw₀_r).2
    have hball_nhds : e ⁻¹' (Metric.ball (e c) ρ' \ {e c}) ∈ 𝓝 (e.symm w₀) := by
      rw [← e.right_inv hw₀_t] at hw₀_ball
      exact (e.continuousAt (e.map_target hw₀_t)).preimage_mem_nhds
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hw₀_ball)
    have heq_inf : ∀ᶠ z in 𝓝 (e.symm w₀), f z = ∞ := by
      filter_upwards [hball_nhds, e.open_source.mem_nhds (e.map_target hw₀_t)] with y hy_b hy_s
      have hFy : F (e y) = 0 := by
        simpa [H, Function.update_of_ne hy_b.2] using
          hρ_sub (Metric.ball_subset_ball (min_le_right _ _) hy_b.1)
      dsimp only [F] at hFy; rw [e.left_inv hy_s] at hFy
      cases hfy : f y with
      | infty => rfl
      | coe u =>
        simp only [hfy, ψ, OnePoint.elim_some, inv_eq_zero, sub_eq_zero] at hFy
        have hy_VE := (e.left_inv hy_s) ▸ hsub_VE (e y)
          ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b.1, hy_b.2⟩
        exact absurd (by rw [hfy, hFy]; exact haW) (hdisj'.notMem_of_mem_left ⟨y, hy_VE, rfl⟩)
    exact hf.not_eventuallyConst (hsub_VE w₀ hw₀_r).2
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨∞, heq_inf⟩)
  have hH_ne : ∀ᶠ z in 𝓝[≠] (e c), H z ≠ 0 :=
    (hH_an.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hH_not_zero
  let Φ : ℂ → ℂ := fun z ↦ a + (H z)⁻¹
  let g_loc : ℂ → OnePoint ℂ := TauCeti.RiemannSurface.sphereMap Φ
  have hg_loc_md : ∀ᶠ z in 𝓝 (e c), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g_loc z :=
    hH_an.eventually_analyticAt.mono fun z hz ↦ TauCeti.RiemannSurface.mdifferentiableAt_sphereMap
      ((TauCeti.RiemannSurface.meromorphicAt_def Φ z).2
        ((MeromorphicAt.const a z).add hz.meromorphicAt.inv))
  have h_eq_loc : ∀ᶠ z in 𝓝[≠] (e c), g_loc z = f (e.symm z) := by
    filter_upwards [hH_ne, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (e c) hr)] with z hz0 hzne hzr
    have hHz_eq : H z = F z := Function.update_of_ne hzne _ _
    cases hfz : f (e.symm z) with
    | infty => exact absurd (by simp [F, hfz, ψ] : F z = 0) (hHz_eq ▸ hz0)
    | coe u =>
      have hH_cont : ContinuousAt H z :=
        (hH_diff.analyticAt (Metric.isOpen_ball.mem_nhds hzr)).continuousAt
      exact (by simp [Φ, hHz_eq, F, hfz, ψ, inv_inv] : Φ z = u) ▸
        TauCeti.RiemannSurface.sphereMap_of_continuousAt (continuousAt_const.add (hH_cont.inv₀ hz0))
  obtain ⟨r', hr', hr'_spec⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.Eventually.and hg_loc_md (Filter.Eventually.and (Metric.ball_mem_nhds (e c) hr)
      (eventually_nhdsWithin_iff.mp h_eq_loc)))
  refine hf.maximal hc
    (e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    ⟨hce, Metric.mem_ball_self hr'⟩
    (fun y hy ↦ ((hr'_spec hy.2).1.comp y
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ c) hy.1)).mdifferentiableWithinAt)
    fun y hy ↦ ?_
  simpa [e.left_inv hy.1.1] using
    (hr'_spec hy.1.2).2.2 fun h ↦ hy.2 ((e.injOn hy.1.1 hce h) ▸ hc)

end IsClassK

/-- **Sufficient condition for class $\mathbb{K}$ via density** on $f(V \cap E^c)$ near $E$. -/
theorem isClassK_of_dense_image {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hE_cl : IsClosed E) (hE_cnt : E.Countable) (hf_diff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f Eᶜ)
    (hf_nc : ∀ z ∈ Eᶜ, ¬ EventuallyConst f (𝓝 z))
    (hdense : ∀ z ∈ E, ∀ V : Set (OnePoint ℂ), IsOpen V → z ∈ V → Dense (f '' (V ∩ Eᶜ))) :
    IsClassK E f := by
  refine ⟨hE_cl, hE_cnt, hf_diff, hf_nc, fun z hz V g hV hzV hg heq ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_ne (g z)
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hgzW₁, hwW₂, hdisj⟩ := t2_separation hw.symm
  obtain ⟨y, hyW₂, x, hx, rfl⟩ := (hdense z hz (V ∩ g ⁻¹' W₁)
    (hg.continuousOn.isOpen_inter_preimage hV hW₁_open) ⟨hzV, hgzW₁⟩).inter_open_nonempty
    W₂ hW₂_open ⟨w, hwW₂⟩
  exact hdisj.notMem_of_mem_left (heq ⟨hx.1.1, hx.2⟩ ▸ hx.1.2) hyW₂

section ClassKWitnesses

/-- Any globally holomorphic sphere map taking at least two distinct values lies in class
$\mathbb{K}$ with $E = \emptyset$. -/
theorem isClassK_empty_of_mdifferentiable_of_ne {f : OnePoint ℂ → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x₁ x₂ : OnePoint ℂ} (hne : f x₁ ≠ f x₂) :
    IsClassK ∅ f :=
  ⟨isClosed_empty, countable_empty, fun z _ ↦ (hf z).mdifferentiableWithinAt,
    fun z _ ↦ TauCeti.RiemannSurface.not_eventuallyConst_of_ne hf hne z, fun _ hz ↦ False.elim hz⟩

/-- Any transcendental entire function extended to `OnePoint ℂ` by $\infty \mapsto \infty$ lies
in class $\mathbb{K}$ with $E = \{\infty\}$. -/
theorem isClassK_onePointExtend_of_isTranscendentalEntire {f : ℂ → ℂ}
    (hf : Complex.IsTranscendentalEntire f) :
    IsClassK {(∞ : OnePoint ℂ)} (onePointExtend f) := by
  refine isClassK_of_dense_image isClosed_singleton (Set.countable_singleton ∞) ?_ ?_ ?_
  · intro z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w =>
      have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ (f u : OnePoint ℂ))
          (OnePoint.affineChart (w : OnePoint ℂ)) := by
        simpa using OnePoint.mdifferentiableAt_coe_comp_iff.mpr
          (mdifferentiableAt_iff_differentiableAt.mpr (hf.differentiable w))
      have hev : onePointExtend f =ᶠ[𝓝 (w : OnePoint ℂ)]
          (fun u : ℂ ↦ (f u : OnePoint ℂ)) ∘ OnePoint.affineChart := by
        filter_upwards [OnePoint.isClosed_infty.isOpen_compl.mem_nhds
          (OnePoint.coe_ne_infty w)] with x hx
        induction x using OnePoint.rec with
        | infty => exact absurd rfl hx
        | coe u => simp
      exact ((hmd.comp (w : OnePoint ℂ) (mdifferentiableAt_atlas (Or.inl rfl)
        (by simp))).congr_of_eventuallyEq hev).mdifferentiableWithinAt
  · intro z hz hconst
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w =>
      obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
      have hc' : ∀ᶠ u in 𝓝 w, (f u : OnePoint ℂ) = c :=
        (OnePoint.continuous_coe.continuousAt.tendsto.eventually hc).mono fun _ hu ↦ by
          simpa using hu
      have h_an : AnalyticOnNhd ℂ f Set.univ :=
        hf.differentiable.differentiableOn.analyticOnNhd isOpen_univ
      have heq := h_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ (mem_univ w)
        (hc'.mono fun _ hu ↦ OnePoint.coe_injective (hu.trans hc'.self_of_nhds.symm))
      exact hf.ne_polynomial_eval (Polynomial.C (f w)) (funext fun u ↦ by simp [heq (mem_univ u)])
  · intro z hz V hV hzV
    obtain rfl : z = ∞ := hz
    have him : onePointExtend f '' (V ∩ {(∞ : OnePoint ℂ)}ᶜ) =
        (OnePoint.some ∘ f) '' (OnePoint.some ⁻¹' V) := by
      ext y; constructor
      · rintro ⟨x, ⟨hxV, hxne⟩, rfl⟩
        induction x using OnePoint.rec with
        | infty => exact absurd rfl hxne
        | coe u => exact ⟨u, hxV, rfl⟩
      · rintro ⟨u, huV, rfl⟩; exact ⟨↑u, ⟨huV, OnePoint.coe_ne_infty u⟩, rfl⟩
    rw [him]; exact hf.dense_onePoint_image_nhds_infty (hV.mem_nhds hzV)

/-- No constant map on `OnePoint ℂ` belongs to class $\mathbb{K}$. -/
theorem not_isClassK_const (E : Set (OnePoint ℂ)) (c : OnePoint ℂ) :
    ¬ IsClassK E (fun _ ↦ c) := fun hf ↦ by
  obtain ⟨z, hz⟩ := hf.nonempty_compl
  exact hf.not_eventuallyConst hz
    (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨c, Eventually.of_forall fun _ ↦ rfl⟩)

/-- No map with an uncountable singularity set belongs to class $\mathbb{K}$. -/
theorem not_isClassK_of_not_countable {E : Set (OnePoint ℂ)} (hE : ¬ E.Countable)
    (f : OnePoint ℂ → OnePoint ℂ) : ¬ IsClassK E f := fun hf ↦ hE hf.countable

/-- `Set.univ` is never a valid class-$\mathbb{K}$ singularity set. -/
theorem not_isClassK_univ (f : OnePoint ℂ → OnePoint ℂ) : ¬ IsClassK Set.univ f :=
  not_isClassK_of_not_countable (not_countable_of_nonempty_isOpen isOpen_univ ⟨∞, mem_univ ∞⟩) f

/-- The unit circle is uncountable and hence never a class-$\mathbb{K}$ singularity set. -/
theorem not_isClassK_unitCircle (f : OnePoint ℂ → OnePoint ℂ) :
    ¬ IsClassK (OnePoint.some '' Metric.sphere (0 : ℂ) 1) f := by
  refine not_isClassK_of_not_countable (fun hcnt ↦ ?_) f
  have hinj : InjOn (fun θ : ℝ ↦ (Complex.exp (θ * Complex.I) : OnePoint ℂ)) (Set.Ioo 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (OnePoint.coe_injective h)
    have hc : ((θ₁ : ℂ) - θ₂) * Complex.I = (k * (2 * Real.pi)) * Complex.I := by
      rw [sub_mul, hk]; ring
    have hkr : θ₁ - θ₂ = k * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc
    have h1 : (-1 : ℝ) < (k : ℝ) := by
      by_contra hle; nlinarith [not_lt.mp hle, hθ₁.1, hθ₂.2, Real.two_le_pi]
    have h2 : (k : ℝ) < 1 := by
      by_contra hge; nlinarith [not_lt.mp hge, hθ₁.2, hθ₂.1, Real.two_le_pi]
    have hk0 : k = 0 := by
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
      have hk2 : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    linarith [show (k : ℝ) * (2 * Real.pi) = 0 by simp [hk0]]
  have hmaps : MapsTo (fun θ : ℝ ↦ (Complex.exp (θ * Complex.I) : OnePoint ℂ))
      (Set.Ioo 0 1) (OnePoint.some '' Metric.sphere (0 : ℂ) 1) := fun θ _ ↦
    ⟨_, by rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I], rfl⟩
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr
    ((Equiv.Set.imageOfInjOn _ _ hinj).countable_iff.mpr (hcnt.mono hmaps.image_subset).to_subtype)
  rw [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

/-- `id` on `OnePoint ℂ` is not in class $\mathbb{K}$ with singularity set `{∞}`. -/
theorem not_isClassK_singleton_infty_id :
    ¬ IsClassK {(∞ : OnePoint ℂ)} (id : OnePoint ℂ → OnePoint ℂ) := fun hf ↦
  hf.maximal (mem_singleton ∞) isOpen_univ (mem_univ ∞) mdifferentiable_id.mdifferentiableOn
    fun _ _ ↦ rfl

end ClassKWitnesses

end ClassKDefs

/-! ### Iterates of Class $\mathbb{K}$ Maps -/

section Iterates

/-- The domain of points whose iterates $f^{[0]}, \dots, f^{[n-1]}$ avoid $E$. -/
def iterateDom {α : Type*} (E : Set α) (f : α → α) (n : ℕ) : Set α :=
  {z | ∀ j < n, f^[j] z ∈ Eᶜ}

theorem iterateDom_def {α : Type*} (E : Set α) (f : α → α) (n : ℕ) :
    iterateDom E f n = {z | ∀ j < n, f^[j] z ∈ Eᶜ} := rfl

@[simp, grind =]
theorem mem_iterateDom_iff {α : Type*} {E : Set α} {f : α → α} {n : ℕ} {z : α} :
    z ∈ iterateDom E f n ↔ ∀ j < n, f^[j] z ∈ Eᶜ := Iff.rfl

@[simp]
theorem iterateDom_zero {α : Type*} (E : Set α) (f : α → α) : iterateDom E f 0 = Set.univ := by
  ext; simp

@[simp]
theorem iterateDom_one {α : Type*} (E : Set α) (f : α → α) : iterateDom E f 1 = Eᶜ := by
  ext; simp

theorem iterateDom_succ {α : Type*} (E : Set α) (f : α → α) (n : ℕ) :
    iterateDom E f (n + 1) = Eᶜ ∩ f ⁻¹' iterateDom E f n := by
  ext z; simp only [mem_iterateDom_iff, mem_inter_iff, mem_preimage]; constructor
  · exact fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun j hj ↦ by
      simpa [Function.iterate_succ_apply] using h (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨hz, hfz⟩ j hj
    cases j with
    | zero => simpa using hz
    | succ k => simpa [Function.iterate_succ_apply] using hfz k (Nat.lt_of_succ_lt_succ hj)

theorem iterateDom_succ' {α : Type*} (E : Set α) (f : α → α) (n : ℕ) :
    iterateDom E f (n + 1) = iterateDom E f n ∩ (f^[n]) ⁻¹' Eᶜ := by
  ext z; simp only [mem_iterateDom_iff, mem_inter_iff, mem_preimage]; constructor
  · exact fun h ↦ ⟨fun j hj ↦ h j (hj.trans (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> [exact h1 j hlt; exact h2]

theorem iterateDom_antitone {α : Type*} (E : Set α) (f : α → α) :
    Antitone (iterateDom E f) := fun _ _ hmn _ hz j hj ↦ hz j (hj.trans_le hmn)

namespace IsClassK

variable {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}

/-- Each iterate domain `iterateDom E f n` is open and $f^{[n]}$ is complex differentiable on it. -/
theorem isOpen_and_mdifferentiableOn_iterateDom (hf : IsClassK E f) (n : ℕ) :
    IsOpen (iterateDom E f n) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f^[n]) (iterateDom E f n) := by
  induction n with
  | zero => rw [iterateDom_zero]; exact ⟨isOpen_univ, mdifferentiable_id.mdifferentiableOn⟩
  | succ n ih =>
    rw [iterateDom_succ']
    refine ⟨ih.2.continuousOn.isOpen_inter_preimage ih.1 hf.isOpen_compl, fun z hz ↦ ?_⟩
    rw [Function.iterate_succ']
    exact ((hf.mdifferentiableAt hz.2).comp z
      ((ih.2 z hz.1).mdifferentiableAt (ih.1.mem_nhds hz.1))).mdifferentiableWithinAt

theorem isOpen_iterateDom (hf : IsClassK E f) (n : ℕ) : IsOpen (iterateDom E f n) :=
  (hf.isOpen_and_mdifferentiableOn_iterateDom n).1

theorem mdifferentiableOn_iterate_iterateDom (hf : IsClassK E f) (n : ℕ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f^[n]) (iterateDom E f n) :=
  (hf.isOpen_and_mdifferentiableOn_iterateDom n).2

/-- For a class-$\mathbb{K}$ map, $f^{[n]}$ is locally nonconstant on `iterateDom E f n`. -/
theorem not_eventuallyConst_iterateDom (hf : IsClassK E f) :
    ∀ (n : ℕ) {z : OnePoint ℂ}, z ∈ iterateDom E f n → ¬ EventuallyConst (f^[n]) (𝓝 z)
  | 0, z, _ => not_eventuallyConst_id_onePoint z
  | n + 1, z, hz => by
    rw [Function.iterate_succ']
    have hz' : z ∈ iterateDom E f n ∧ f^[n] z ∈ Eᶜ := by simpa [iterateDom_succ'] using hz
    refine TauCeti.RiemannSurface.not_eventuallyConst_comp ?_
      (hf.not_eventuallyConst_iterateDom n hz'.1) (hf.not_eventuallyConst hz'.2)
    exact Filter.mem_of_superset ((hf.isOpen_iterateDom n).mem_nhds hz'.1) fun w hw ↦
      ((hf.mdifferentiableOn_iterate_iterateDom n) w hw).mdifferentiableAt
        ((hf.isOpen_iterateDom n).mem_nhds hw)

/-- The complement of `iterateDom E f n` is countable for every $n \in \mathbb{N}$. -/
theorem countable_compl_iterateDom (hf : IsClassK E f) (n : ℕ) :
    (iterateDom E f n)ᶜ.Countable := by
  induction n with
  | zero => simp [iterateDom_zero]
  | succ n ih =>
    have hde : (iterateDom E f (n + 1))ᶜ =
        (iterateDom E f n)ᶜ ∪ (iterateDom E f n ∩ (f^[n]) ⁻¹' E) := by
      rw [iterateDom_succ']; ext; simp only [mem_compl_iff, mem_inter_iff, mem_preimage, mem_union]
      tauto
    rw [hde]; refine ih.union ?_
    have : SecondCountableTopology (OnePoint ℂ) :=
      (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex] :
        Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3))).isInducing.secondCountableTopology
    have hfib_cnt : ∀ w ∈ E, ({z ∈ iterateDom E f n | f^[n] z = w}).Countable := fun w _ ↦ by
      have hdisc : DiscreteTopology {z ∈ iterateDom E f n | f^[n] z = w} := by
        rw [discreteTopology_iff_isOpen_singleton]
        rintro ⟨z, hz⟩
        have hfn_md : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[n]) y :=
          Filter.mem_of_superset ((hf.isOpen_iterateDom n).mem_nhds hz.1) fun y hy ↦
            ((hf.mdifferentiableOn_iterate_iterateDom n) y hy).mdifferentiableAt
              ((hf.isOpen_iterateDom n).mem_nhds hy)
        obtain ⟨V, hVne, hVo, hzV⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          (TauCeti.RiemannSurface.isLocalPowerAt_localMultiplicity hfn_md
            (hf.not_eventuallyConst_iterateDom n hz.1)).eventually_ne)
        refine ⟨V, hVo, ?_⟩
        ext ⟨y, hy⟩; simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
        exact ⟨fun hyV ↦ by_contra fun hyz ↦ hVne hyV hyz (hy.2.trans hz.2.symm), fun h ↦ h ▸ hzV⟩
      exact (TopologicalSpace.separableSpace_iff_countable.mp inferInstance).to_set
    have hun : iterateDom E f n ∩ (f^[n]) ⁻¹' E =
        ⋃ w ∈ E, {z ∈ iterateDom E f n | f^[n] z = w} := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨hz, hfz⟩ ↦ ⟨f^[n] z, hfz, hz, rfl⟩, fun ⟨_, hw, hz, hfz⟩ ↦ ⟨hz, hfz ▸ hw⟩⟩
    rw [hun]; exact hf.countable.biUnion hfib_cnt

/-- Open mapping of $f^{[n]}$ on open subsets of `iterateDom E f n`. -/
theorem isOpen_image_iterateDom (hf : IsClassK E f) {n : ℕ} {U : Set (OnePoint ℂ)}
    (hU : IsOpen U) (hUE : U ⊆ iterateDom E f n) : IsOpen (f^[n] '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hzU, rfl⟩
  have hfn_md : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[n]) y :=
    Filter.mem_of_superset ((hf.isOpen_iterateDom n).mem_nhds (hUE hzU)) fun y hy ↦
      ((hf.mdifferentiableOn_iterate_iterateDom n) y hy).mdifferentiableAt
        ((hf.isOpen_iterateDom n).mem_nhds hy)
  exact (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hfn_md
    (hf.not_eventuallyConst_iterateDom n (hUE hzU)))
    (mem_map.mpr (mem_of_superset (hU.mem_nhds hzU) (subset_preimage_image (f^[n]) U)))

/-- Along a noncritical orbit avoiding $E$, the derivative of $f^{[n]}$ is nonzero. -/
theorem mfderiv_iterate_ne_zero (hf : IsClassK E f) {n : ℕ} {z₀ : OnePoint ℂ}
    (hz₀ : z₀ ∈ iterateDom E f n) (hder : ∀ j < n, mfderiv 𝓘(ℂ) 𝓘(ℂ) f (f^[j] z₀) ≠ 0) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z₀ ≠ 0 := by
  induction n with
  | zero =>
    intro h; rw [Function.iterate_zero, mfderiv_id] at h
    have h1 := DFunLike.congr_fun h (1 : ℂ)
    change (1 : ℂ) = (0 : ℂ) at h1; exact one_ne_zero h1
  | succ n ih =>
    have hz₀' : z₀ ∈ iterateDom E f n ∧ f^[n] z₀ ∈ Eᶜ := by simpa [iterateDom_succ'] using hz₀
    have hih := ih hz₀'.1 fun j hj ↦ hder j (hj.trans (Nat.lt_succ_self n))
    have hcomp : mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n + 1]) z₀ =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (f^[n] z₀)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z₀) := by
      rw [Function.iterate_succ']
      exact mfderiv_comp z₀ (hf.mdifferentiableAt hz₀'.2)
        (((hf.mdifferentiableOn_iterate_iterateDom n) z₀ hz₀'.1).mdifferentiableAt
          ((hf.isOpen_iterateDom n).mem_nhds hz₀'.1))
    intro h0
    let L₁ : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f (f^[n] z₀)
    let L₂ : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z₀
    have hval : L₁ (L₂ (1 : ℂ)) = 0 := by
      have h := DFunLike.congr_fun h0 (1 : ℂ)
      change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n + 1]) z₀) (1 : ℂ) = (0 : ℂ) at h; rwa [hcomp] at h
    have h_eq_zero : ∀ (L : ℂ →L[ℂ] ℂ), L (1 : ℂ) = 0 → L = 0 := fun L hL1 ↦
      ContinuousLinearMap.ext fun v ↦ by
        rw [← mul_one v, ← smul_eq_mul, L.map_smul, hL1, smul_zero, zero_apply]
    rcases mul_eq_zero.mp (by simpa [smul_eq_mul, hval] using
        (L₁.map_smul (L₂ (1 : ℂ)) (1 : ℂ)).symm : L₂ 1 * L₁ 1 = 0) with h2 | h1
    · exact hih (h_eq_zero L₂ h2)
    · exact hder n (Nat.lt_succ_self n) (h_eq_zero L₁ h1)

/-- **Local biholomorphism along a noncritical orbit**: $f^{[n]}$ restricts to a local
biholomorphism on an open neighborhood of $z_0$ contained in `iterateDom E f n`. -/
theorem exists_localBiholomorph_iterate (hf : IsClassK E f) {n : ℕ} {z₀ : OnePoint ℂ}
    (hz₀ : z₀ ∈ iterateDom E f n) (hder : ∀ j < n, mfderiv 𝓘(ℂ) 𝓘(ℂ) f (f^[j] z₀) ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (OnePoint ℂ) (OnePoint ℂ),
      z₀ ∈ φ.source ∧ φ.source ⊆ iterateDom E f n ∧ EqOn φ (f^[n]) φ.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ φ.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ.symm φ.target := by
  let c := chartAt ℂ z₀; let c' := chartAt ℂ (f^[n] z₀)
  have hzc : z₀ ∈ c.source := mem_chart_source ℂ z₀
  have hfzc' : f^[n] z₀ ∈ c'.source := mem_chart_source ℂ (f^[n] z₀)
  have hfn_md : ∀ᶠ y in 𝓝 z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[n]) y :=
    Filter.mem_of_superset ((hf.isOpen_iterateDom n).mem_nhds hz₀) fun y hy ↦
      ((hf.mdifferentiableOn_iterate_iterateDom n) y hy).mdifferentiableAt
        ((hf.isOpen_iterateDom n).mem_nhds hy)
  let F : ℂ → ℂ := fun z ↦ c' (f^[n] (c.symm z))
  have hF_an : AnalyticAt ℂ F (c z₀) := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm hfn_md
  have hfn_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z₀ := hfn_md.self_of_nhds
  have hmf : mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[n]) z₀ = fderiv ℂ F (c z₀) := by
    rw [hfn_at.mfderiv_abuse]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, writtenInExtChartAt, c]; rfl
  have hF_ne : fderiv ℂ F (c z₀) ≠ 0 := hmf ▸ hf.mfderiv_iterate_ne_zero hz₀ hder
  have hderiv_ne : deriv F (c z₀) ≠ 0 := fun hd ↦ hF_ne (ContinuousLinearMap.ext fun v ↦ by
    rw [← mul_one v, ← smul_eq_mul, (fderiv ℂ F (c z₀)).map_smul,
      show fderiv ℂ F (c z₀) 1 = deriv F (c z₀) from rfl, hd, smul_zero, zero_apply])
  let L : ℂ ≃L[ℂ] ℂ :=
    ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F (c z₀)) hderiv_ne)
  have hL : fderiv ℂ F (c z₀) = L := ContinuousLinearMap.ext fun v ↦ by
    rw [← mul_one v, ← smul_eq_mul, (fderiv ℂ F (c z₀)).map_smul,
      show fderiv ℂ F (c z₀) 1 = deriv F (c z₀) from rfl]; simp [L]
  have hS : c.symm ⁻¹' (iterateDom E f n ∩ c.source ∩ (f^[n]) ⁻¹' c'.source) ∈ 𝓝 (c z₀) := by
    refine (c.continuousAt_symm (c.map_source hzc)).preimage_mem_nhds ?_
    rw [c.left_inv hzc]
    exact inter_mem (inter_mem ((hf.isOpen_iterateDom n).mem_nhds hz₀)
      (c.open_source.mem_nhds hzc)) (hfn_at.continuousAt.preimage_mem_nhds
        (c'.open_source.mem_nhds hfzc'))
  obtain ⟨Θ, hΘ_eq, hΘ_mem, hΘ_sub, -, hΘ_symm_an⟩ := hF_an.exists_openPartialHomeomorph hL hS
  let φ : OpenPartialHomeomorph (OnePoint ℂ) (OnePoint ℂ) := (c.trans Θ).trans c'.symm
  have hφ_src : φ.source ⊆ iterateDom E f n ∩ c.source ∩ (f^[n]) ⁻¹' c'.source := fun y hy ↦ by
    have h := hΘ_sub hy.1.2
    simp only [mem_preimage, OpenPartialHomeomorph.symm_symm] at h; rwa [c.left_inv hy.1.1] at h
  have hφ_eq : EqOn φ (f^[n]) φ.source := fun y hy ↦ by
    have hy' := hφ_src hy; change c'.symm ((c.trans Θ) y) = f^[n] y
    rw [show (c.trans Θ) y = F (c y) by simp [OpenPartialHomeomorph.trans_apply, hΘ_eq]]
    simp [F, c.left_inv hy'.1.2, c'.left_inv hy'.2]
  have hz₀_src : z₀ ∈ φ.source := by
    refine ⟨⟨hzc, hΘ_mem⟩, ?_⟩
    have hΘ0 : Θ (c z₀) = c' (f^[n] z₀) := by simpa [F, c.left_inv hzc] using congrFun hΘ_eq (c z₀)
    change Θ (c z₀) ∈ c'.symm.source
    rw [hΘ0, OpenPartialHomeomorph.symm_source]; exact c'.map_source hfzc'
  refine ⟨φ, hz₀_src, fun y hy ↦ (hφ_src hy).1.1, hφ_eq,
    (hf.mdifferentiableOn_iterate_iterateDom n).mono (fun y hy ↦ (hφ_src hy).1.1) |>.congr hφ_eq,
    fun y hy ↦ ?_⟩
  have hy_mem : y ∈ c'.symm.target ∧ c' y ∈ (c.trans Θ).target := by
    simpa [φ, OpenPartialHomeomorph.trans_target] using hy
  exact ((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z₀) hy_mem.2.2).comp y
    ((mdifferentiableAt_iff_differentiableAt.mpr
      (hΘ_symm_an _ hy_mem.2.1).differentiableAt).comp y
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f^[n] z₀))
        (by simpa using hy_mem.1)))).mdifferentiableWithinAt

end IsClassK

end Iterates

end Dynamics
