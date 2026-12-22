module

public import PaperLib.Analysis.ODE.LyapunovLimit.FirstOrder
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.LyapunovLimit.HypersurfaceCover
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transverse Zero Loci and Yorke's Second-Derivative Lyapunov Theorem

On an arbitrary real normed vector space `E`, if `g : E → ℝ` is `C¹` on an open set `U ⊆ E` and
transverse to a vector field `F : E → E` along its zero locus `Z_g = {x ∈ U | g x = 0}` in the
sense that `fderiv ℝ g x (F x) ≠ 0` for all `x ∈ Z_g`, then directional intermediate-value
retractions show that `Z_g` is locally connected inside `U`: every point `p ∈ Z_g` has a ball
`Metric.ball p r ⊆ U` whose intersection with `Z_g` lies inside `connectedComponentIn Z_g p`.
Consequently, every connected component `Q` of `Z_g` and its complement `Z_g \ Q` are both closed
in the subspace topology of `U`, and when `F` is continuous on `U`, `x ↦ fderiv ℝ g x (F x)` has
strict constant sign on `Q`.

Combining this transverse geometry with first-order tail-monotone exclusion
(`PaperLib.Analysis.ODE.LyapunovLimit.FirstOrder`) and the two-chart integer crossing-index
covering space (`PaperLib.Analysis.ODE.LyapunovLimit.HypersurfaceCover`) proves Yorke's
second-derivative Lyapunov theorem under standard Lean axioms: on any simply connected open subset
`U` of a real Banach space `E`, if `F` is `C¹` on `U`, `V` is `C²` on `U`, and
`orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0` for every `x ∈ U`, then no forward
trajectory of `x' = F(x)` in `U` admits an `ω`-limit point in `U`. We also establish
positive-orthant minimum decay on `Fin d → ℝ`, an oscillatory scalar witness `V(x) = sin x`, and a
punctured-plane sharpness counterexample demonstrating that simple connectedness of `U` is
essential.

## Main declarations

- `ODE.exists_ball_subset_connectedComponentIn_zeroLocus`: directional retraction ball
  `Metric.ball p r ⊆ U` with `Metric.ball p r ∩ Z_g ⊆ connectedComponentIn Z_g p`.
- `ODE.isClosed_connectedComponentIn_zeroLocus_and_sdiff`: closedness of both `Q` and `Z_g \ Q`
  in `↥U`, together with preconnectedness of `Q`.
- `ODE.orbitalDeriv_const_sign_on_connectedComponentIn_zeroLocus`: strict constant sign of
  `x ↦ fderiv ℝ g x (F x)` on each connected component of `Z_g`.
- `ODE.not_mapClusterPt_atTop_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero`: Yorke's
  second-derivative Lyapunov theorem on simply connected open subsets of real Banach spaces.
- `ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero`: positive-orthant
  minimum decay `lim_{t → ∞} min_i γ_i(t) = 0` under the second-order non-degeneracy hypothesis.
- `ODE.orbitalDeriv_sin`, `ODE.secondOrbitalDeriv_sin`, `ODE.not_mapClusterPt_sin_of_ne_zero`:
  oscillatory scalar witness with `V(x) = sin x`.
- `ODE.puncturedPlane_rotation_sharpness_witness`: sharpness counterexample on
  `ℝ × ℝ \ {(0, 0)}` showing that simple connectedness of `U` cannot be omitted.

## References

* Naghmeh Akhavan, James A. Yorke, *Extinction of multiple populations and a team of Die-out
  Lyapunov functions*, arXiv:2203.01432 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace ODE

section Helpers

/-- A continuous nowhere-vanishing real-valued function on a preconnected set has strict constant
sign. -/
private theorem const_sign_of_isPreconnected_ne_zero {X : Type*} [TopologicalSpace X]
    {S : Set X} {h : X → ℝ} (hS : IsPreconnected S) (hh : ContinuousOn h S)
    (hne : ∀ x ∈ S, h x ≠ 0) :
    (∀ x ∈ S, 0 < h x) ∨ (∀ x ∈ S, h x < 0) := by
  by_cases hpos : ∃ x ∈ S, 0 < h x
  · left
    intro y hy
    by_contra! hyle
    have hylt : h y < 0 := lt_of_le_of_ne hyle (hne y hy)
    obtain ⟨x, hxS, hxpos⟩ := hpos
    have himg : IsPreconnected (h '' S) := hS.image h hh
    have hsub : h '' S ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
      rintro _ ⟨z, hzS, rfl⟩
      exact (hne z hzS).lt_or_gt
    obtain ⟨v, _, hvneg, hvpos⟩ := himg (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hsub
      ⟨h y, ⟨y, hy, rfl⟩, hylt⟩ ⟨h x, ⟨x, hxS, rfl⟩, hxpos⟩
    exact lt_asymm hvneg hvpos
  · right
    push Not at hpos
    intro y hy
    exact lt_of_le_of_ne (hpos y hy) (hne y hy)

/-- Any real normed vector space is locally path-connected (via convex open balls). -/
private theorem locallyPathConnectedSpace_of_normedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LocallyPathConnectedSpace E := by
  have h1 : LocallyPathConnectedSpace (univ : Set E) :=
    (convex_univ : Convex ℝ (univ : Set E)).locallyPathConnectedSpace
  exact (Homeomorph.Set.univ E).locallyPathConnectedSpace

end Helpers

section TransverseZeroLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional intermediate-value retraction near a transverse zero `p ∈ {x ∈ U | g x = 0}`:
if `g : E → ℝ` is `C¹` on an open set `U` and `fderiv ℝ g x (F x) ≠ 0` along the zero locus, then
there exists `r > 0` with `Metric.ball p r ⊆ U` and
`Metric.ball p r ∩ {x ∈ U | g x = 0} ⊆ connectedComponentIn {x ∈ U | g x = 0} p`. -/
theorem exists_ball_subset_connectedComponentIn_zeroLocus {U : Set E} {g : E → ℝ} {F : E → E}
    {p : E} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hF : ∀ x ∈ U, g x = 0 → fderiv ℝ g x (F x) ≠ 0)
    (hp : p ∈ {x ∈ U | g x = 0}) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      Metric.ball p r ∩ {x ∈ U | g x = 0} ⊆ connectedComponentIn {x ∈ U | g x = 0} p := by
  let Z : Set E := {x ∈ U | g x = 0}
  have hpU : p ∈ U := hp.1
  have hgp : g p = 0 := hp.2
  have hFp_ne : fderiv ℝ g p (F p) ≠ 0 := hF p hpU hgp
  let v₀ : E := if 0 < fderiv ℝ g p (F p) then F p else -F p
  have hc_pos : 0 < fderiv ℝ g p v₀ := by
    by_cases hpos : 0 < fderiv ℝ g p (F p)
    · simpa only [v₀, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)] using hpos
    · have hneg : fderiv ℝ g p (F p) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hFp_ne
      simp only [v₀, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim), map_neg, neg_pos]
      exact hneg
  have hdf_cont : ContinuousOn (fun y ↦ fderiv ℝ g y v₀) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdf_contAt : ContinuousAt (fun y ↦ fderiv ℝ g y v₀) p :=
    hdf_cont.continuousAt (hU.mem_nhds hpU)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hpU) (hdf_contAt.preimage_mem_nhds (Ioi_mem_nhds hc_pos)))
  have hr₁_sub : ball p r₁ ⊆ U := fun y hy ↦ (hr₁_prop hy).1
  have hr₁_pos_deriv : ∀ y ∈ ball p r₁, 0 < fderiv ℝ g y v₀ := fun y hy ↦ (hr₁_prop hy).2
  let δ : ℝ := r₁ / (4 * (‖v₀‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_norm : δ * ‖v₀‖ < r₁ / 2 := by
    have hdenom : (0 : ℝ) < 4 * (‖v₀‖ + 1) := by positivity
    have hstep : ‖v₀‖ < 2 * (‖v₀‖ + 1) := by linarith [norm_nonneg v₀]
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hdenom zero_lt_two]
    nlinarith [norm_nonneg v₀]
  have hray_in : ∀ x ∈ ball p (r₁ / 2), ∀ s ∈ Icc (-δ) δ, x + s • v₀ ∈ ball p r₁ := by
    intro x hx s hs
    rw [mem_ball] at hx ⊢
    calc dist (x + s • v₀) p
        ≤ dist (x + s • v₀) x + dist x p := dist_triangle _ _ _
      _ = ‖s • v₀‖ + dist x p := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = |s| * ‖v₀‖ + dist x p := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ * ‖v₀‖ + dist x p := by
          gcongr
          exact abs_le.mpr hs
      _ < r₁ / 2 + r₁ / 2 := add_lt_add hδ_norm hx
      _ = r₁ := add_halves r₁
  have hg_diff : DifferentiableOn ℝ g U := hg.differentiableOn one_ne_zero
  have hray_deriv : ∀ x ∈ ball p (r₁ / 2), ∀ s ∈ Icc (-δ) δ,
      HasDerivAt (fun t : ℝ ↦ g (x + t • v₀)) (fderiv ℝ g (x + s • v₀) v₀) s := by
    intro x hx s hs
    have hmem : x + s • v₀ ∈ U := hr₁_sub (hray_in x hx s hs)
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • v₀) v₀ s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const v₀).const_add x
    exact (hg_diff.differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt s hlin
  have hray_cont : ∀ x ∈ ball p (r₁ / 2),
      ContinuousOn (fun t : ℝ ↦ g (x + t • v₀)) (Icc (-δ) δ) :=
    fun x hx s hs ↦ (hray_deriv x hx s hs).continuousAt.continuousWithinAt
  have hray_mono : ∀ x ∈ ball p (r₁ / 2),
      StrictMonoOn (fun t : ℝ ↦ g (x + t • v₀)) (Icc (-δ) δ) :=
    fun x hx ↦ strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-δ) δ) (hray_cont x hx)
      (fun s hs ↦ (hray_deriv x hx s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hr₁_pos_deriv _ (hray_in x hx s (interior_subset hs)))
  have hp_half : p ∈ ball p (r₁ / 2) := mem_ball_self (half_pos hr₁_pos)
  have h0_Icc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hneg_p : g (p + (-δ) • v₀) < 0 := by
    have h := hray_mono p hp_half (a := -δ) (b := 0) ⟨le_rfl, by linarith⟩ h0_Icc (by linarith)
    simpa [hgp] using h
  have hpos_p : 0 < g (p + δ • v₀) := by
    have h := hray_mono p hp_half (a := 0) (b := δ) h0_Icc ⟨by linarith, le_rfl⟩ hδ_pos
    simpa [hgp] using h
  have hcont_shift : ∀ s ∈ Icc (-δ) δ, ContinuousAt (fun x : E ↦ g (x + s • v₀)) p := fun s hs ↦
    ContinuousAt.comp (f := fun x : E ↦ x + s • v₀)
      (hg.continuousOn.continuousAt (hU.mem_nhds (hr₁_sub (hray_in p hp_half s hs))))
      (continuous_id.add continuous_const).continuousAt
  obtain ⟨r, hr_pos, hr_prop⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds p (half_pos hr₁_pos))
      (inter_mem
        ((hcont_shift (-δ) ⟨le_rfl, by linarith⟩).preimage_mem_nhds (Iio_mem_nhds hneg_p))
        ((hcont_shift δ ⟨by linarith, le_rfl⟩).preimage_mem_nhds (Ioi_mem_nhds hpos_p))))
  have hr_half : ball p r ⊆ ball p (r₁ / 2) := fun x hx ↦ (hr_prop hx).1
  have hr_sub : ball p r ⊆ U :=
    hr_half.trans ((ball_subset_ball (half_lt_self hr₁_pos).le).trans hr₁_sub)
  have hroot_exists : ∀ x : ↥(ball p r), ∃ s ∈ Ioo (-δ) δ, g (x.val + s • v₀) = 0 := by
    intro x
    have hneg_x : g (x.val + (-δ) • v₀) < 0 := (hr_prop x.property).2.1
    have hpos_x : 0 < g (x.val + δ • v₀) := (hr_prop x.property).2.2
    obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ)
      (hray_cont x.val (hr_half x.property)) ⟨hneg_x.le, hpos_x.le⟩
    dsimp only at hs_eq
    refine ⟨s, ⟨lt_of_le_of_ne hs_Icc.1 ?_, lt_of_le_of_ne hs_Icc.2 ?_⟩, hs_eq⟩
    · intro heq; rw [← heq] at hs_eq; linarith
    · intro heq; rw [heq] at hs_eq; linarith
  let τ : ↥(ball p r) → ℝ := fun x ↦ (hroot_exists x).choose
  have hτ_mem : ∀ x : ↥(ball p r), τ x ∈ Ioo (-δ) δ := fun x ↦ (hroot_exists x).choose_spec.1
  have hτ_zero : ∀ x : ↥(ball p r), g (x.val + τ x • v₀) = 0 :=
    fun x ↦ (hroot_exists x).choose_spec.2
  have hτ_cont : Continuous τ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (min (τ x₀ - (-δ)) (δ - τ x₀))
    have hε'_pos : 0 < ε' :=
      lt_min (half_pos hε) (lt_min (by linarith [(hτ_mem x₀).1]) (by linarith [(hτ_mem x₀).2]))
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hlo_Icc : τ x₀ - ε' ∈ Icc (-δ) δ :=
      ⟨by linarith [((min_le_right _ _).trans (min_le_left _ _) : ε' ≤ τ x₀ - (-δ))],
       by linarith [(hτ_mem x₀).2]⟩
    have hhi_Icc : τ x₀ + ε' ∈ Icc (-δ) δ :=
      ⟨by linarith [(hτ_mem x₀).1],
       by linarith [((min_le_right _ _).trans (min_le_right _ _) : ε' ≤ δ - τ x₀)]⟩
    have hlo_neg : g (x₀.val + (τ x₀ - ε') • v₀) < 0 := by
      rw [← hτ_zero x₀]
      exact hray_mono x₀.val (hr_half x₀.property) hlo_Icc
        (Ioo_subset_Icc_self (hτ_mem x₀)) (by linarith)
    have hhi_pos : 0 < g (x₀.val + (τ x₀ + ε') • v₀) := by
      rw [← hτ_zero x₀]
      exact hray_mono x₀.val (hr_half x₀.property)
        (Ioo_subset_Icc_self (hτ_mem x₀)) hhi_Icc (by linarith)
    have hcont_at : ∀ s ∈ Icc (-δ) δ,
        ContinuousAt (fun x : ↥(ball p r) ↦ g (x.val + s • v₀)) x₀ := fun s hs ↦
      ContinuousAt.comp (f := fun x : ↥(ball p r) ↦ x.val + s • v₀)
        (hg.continuousOn.continuousAt
          (hU.mem_nhds (hr₁_sub (hray_in x₀.val (hr_half x₀.property) s hs))))
        (continuous_subtypeVal.add continuous_const).continuousAt
    obtain ⟨η, hη_pos, hη_prop⟩ := Metric.mem_nhds_iff.mp
      (inter_mem ((hcont_at _ hlo_Icc).preimage_mem_nhds (Iio_mem_nhds hlo_neg))
        ((hcont_at _ hhi_Icc).preimage_mem_nhds (Ioi_mem_nhds hhi_pos)))
    refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
    have hx_lo : g (x.val + (τ x₀ - ε') • v₀) < g (x.val + τ x • v₀) := by
      rw [hτ_zero x]
      exact (hη_prop hx).1
    have hx_hi : g (x.val + τ x • v₀) < g (x.val + (τ x₀ + ε') • v₀) := by
      rw [hτ_zero x]
      exact (hη_prop hx).2
    have hmono_x := hray_mono x.val (hr_half x.property)
    have hlt1 : τ x₀ - ε' < τ x :=
      hmono_x.lt_iff_lt hlo_Icc (Ioo_subset_Icc_self (hτ_mem x)) |>.mp hx_lo
    have hlt2 : τ x < τ x₀ + ε' :=
      hmono_x.lt_iff_lt (Ioo_subset_Icc_self (hτ_mem x)) hhi_Icc |>.mp hx_hi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let ρ : ↥(ball p r) → E := fun x ↦ x.val + τ x • v₀
  have hρ_cont : Continuous ρ := continuous_subtypeVal.add (hτ_cont.smul continuous_const)
  have hρ_mem_Z : ∀ x : ↥(ball p r), ρ x ∈ Z := fun x ↦
    ⟨hr₁_sub (hray_in x.val (hr_half x.property) (τ x) (Ioo_subset_Icc_self (hτ_mem x))), hτ_zero x⟩
  have hρ_fix : ∀ x : ↥(ball p r), g x.val = 0 → ρ x = x.val := by
    intro x hgx
    have h0_Icc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have hτ0 : τ x = 0 := by
      have hinj := (hray_mono x.val (hr_half x.property)).injOn
      exact hinj (Ioo_subset_Icc_self (hτ_mem x)) h0_Icc (by simp [hτ_zero x, hgx])
    simp [ρ, hτ0]
  have hball_preconn : PreconnectedSpace ↥(ball p r) :=
    Subtype.preconnectedSpace (convex_ball p r).isPreconnected
  have hrange_preconn : IsPreconnected (range ρ) := isPreconnected_range hρ_cont
  have hrange_sub_Z : range ρ ⊆ Z := by
    rintro _ ⟨x, rfl⟩
    exact hρ_mem_Z x
  have hp_range : p ∈ range ρ := ⟨⟨p, mem_ball_self hr_pos⟩, hρ_fix ⟨p, mem_ball_self hr_pos⟩ hgp⟩
  have hrange_sub_Q : range ρ ⊆ connectedComponentIn Z p :=
    hrange_preconn.subset_connectedComponentIn hp_range hrange_sub_Z
  refine ⟨r, hr_pos, hr_sub, ?_⟩
  rintro q ⟨hq_ball, hq_Z⟩
  exact hrange_sub_Q ⟨⟨q, hq_ball⟩, hρ_fix ⟨q, hq_ball⟩ hq_Z.2⟩

/-- For a transverse zero locus `Z = {x ∈ U | g x = 0}` of a `C¹` function `g` on an open set `U`,
the preimage `Q_U` in `↥U` of any connected component `connectedComponentIn Z p` (`p ∈ Z`) is
preconnected, and both `Q_U` and `{x : ↥U | g x.1 = 0} \ Q_U` are closed in `↥U`. -/
theorem isClosed_connectedComponentIn_zeroLocus_and_sdiff {U : Set E} {g : E → ℝ} {F : E → E}
    {p : E} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hF : ∀ x ∈ U, g x = 0 → fderiv ℝ g x (F x) ≠ 0)
    (hp : p ∈ {x ∈ U | g x = 0}) :
    IsClosed (((↑) : ↥U → E) ⁻¹' connectedComponentIn {x ∈ U | g x = 0} p) ∧
    IsClosed ({x : ↥U | g x.val = 0} \
      (((↑) : ↥U → E) ⁻¹' connectedComponentIn {x ∈ U | g x = 0} p)) ∧
    IsPreconnected (((↑) : ↥U → E) ⁻¹' connectedComponentIn {x ∈ U | g x = 0} p) := by
  let Z : Set E := {x ∈ U | g x = 0}
  let Q : Set E := connectedComponentIn Z p
  let Z_U : Set ↥U := {x : ↥U | g x.val = 0}
  let Q_U : Set ↥U := ((↑) : ↥U → E) ⁻¹' Q
  have hQ_sub_Z : Q ⊆ Z := connectedComponentIn_subset Z p
  have hQ_U_sub_Z_U : Q_U ⊆ Z_U := fun x hx ↦ (hQ_sub_Z hx).2
  have hval_img : ((↑) : ↥U → E) '' Q_U = Q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, (hQ_sub_Z hx).1⟩, hx, rfl⟩
  have hQ_U_preconn : IsPreconnected Q_U := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hval_img]
    exact isPreconnected_connectedComponentIn
  have hg_U_cont : Continuous (fun x : ↥U ↦ g x.val) :=
    hg.continuousOn.comp_continuous continuous_subtypeVal Subtype.coe_prop
  have hZ_U_closed : IsClosed Z_U := isClosed_singleton.preimage hg_U_cont
  have hQ_U_closed : IsClosed Q_U := by
    rw [← closure_subset_iff_isClosed]
    have hcl_sub_Z_U : closure Q_U ⊆ Z_U := closure_minimal hQ_U_sub_Z_U hZ_U_closed
    have himg_preconn : IsPreconnected (((↑) : ↥U → E) '' closure Q_U) :=
      hQ_U_preconn.closure.image Subtype.val continuous_subtypeVal.continuousOn
    have himg_sub_Z : ((↑) : ↥U → E) '' closure Q_U ⊆ Z := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, hcl_sub_Z_U hx⟩
    have hp_mem : p ∈ ((↑) : ↥U → E) '' closure Q_U :=
      ⟨⟨p, hp.1⟩, subset_closure (mem_connectedComponentIn hp), rfl⟩
    have himg_sub_Q : ((↑) : ↥U → E) '' closure Q_U ⊆ Q :=
      himg_preconn.subset_connectedComponentIn hp_mem himg_sub_Z
    intro x hx
    exact himg_sub_Q ⟨x, hx, rfl⟩
  have hZc_closed : IsClosed (Z_U \ Q_U) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxZ : x ∈ Z_U
    · have hxQ : x ∈ Q_U := by
        by_contra hnot
        exact hx ⟨hxZ, hnot⟩
      have hcomp_eq : connectedComponentIn Z x.val = Q := (connectedComponentIn_eq hxQ).symm
      obtain ⟨r, hr_pos, -, hr_sub⟩ :=
        exists_ball_subset_connectedComponentIn_zeroLocus hU hg hF ⟨x.property, hxZ⟩
      refine Filter.mem_of_superset
        ((isOpen_ball.preimage continuous_subtypeVal).mem_nhds (mem_ball_self hr_pos)) ?_
      intro y hy hy_sdiff
      have hyQ : y.val ∈ Q := hcomp_eq ▸ hr_sub ⟨hy, y.property, hy_sdiff.1⟩
      exact hy_sdiff.2 hyQ
    · exact Filter.mem_of_superset (hZ_U_closed.isOpen_compl.mem_nhds hxZ) fun y hy hy_sdiff ↦
        hy hy_sdiff.1
  exact ⟨hQ_U_closed, hZc_closed, hQ_U_preconn⟩

/-- When `F` is continuous on `U`, the directional derivative `x ↦ fderiv ℝ g x (F x)` has strict
constant sign on every connected component of `{x ∈ U | g x = 0}`. -/
theorem orbitalDeriv_const_sign_on_connectedComponentIn_zeroLocus {U : Set E} {g : E → ℝ}
    {F : E → E} {p : E} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (hF_cont : ContinuousOn F U)
    (hF : ∀ x ∈ U, g x = 0 → fderiv ℝ g x (F x) ≠ 0) :
    (∀ x ∈ connectedComponentIn {x ∈ U | g x = 0} p, 0 < fderiv ℝ g x (F x)) ∨
    (∀ x ∈ connectedComponentIn {x ∈ U | g x = 0} p, fderiv ℝ g x (F x) < 0) := by
  let Q : Set E := connectedComponentIn {x ∈ U | g x = 0} p
  have hQ_sub : Q ⊆ {x ∈ U | g x = 0} := connectedComponentIn_subset _ _
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ g x (F x)) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hF_cont
  exact const_sign_of_isPreconnected_ne_zero isPreconnected_connectedComponentIn
    (hcont.mono fun x hx ↦ (hQ_sub hx).1) (fun x hx ↦ hF x (hQ_sub hx).1 (hQ_sub hx).2)

end TransverseZeroLocus

section SecondOrderLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- From `orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0` on `U`,
`fderiv ℝ (orbitalDeriv V F) x (F x)` is nonzero wherever `orbitalDeriv V F x = 0`. -/
private theorem fderiv_orbitalDeriv_ne_zero_of_eq_zero {U : Set E} {F : E → E} {V : E → ℝ}
    (hnd : ∀ x ∈ U, orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0) :
    ∀ x ∈ U, orbitalDeriv V F x = 0 → fderiv ℝ (orbitalDeriv V F) x (F x) ≠ 0 := by
  intro x hxU hgx
  rcases hnd x hxU with h1 | h2
  · exact (h1 hgx).elim
  · rw [← secondOrbitalDeriv_def]
    exact h2

omit [CompleteSpace E] in
/-- Lift a forward trajectory `γ` in `U` starting at `a` to a map `ℝ → ↥U` continuous on `(a, ∞)`
with strictly positive derivative of `orbitalDeriv V F` at hits of `Q`. -/
private theorem exists_lifted_trajectory_pos_deriv {U : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a : ℝ} {xStar : E} {Q : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : ContDiffOn ℝ 2 V U) (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U)
    (hpos : ∀ y ∈ Q, 0 < secondOrbitalDeriv V F y) :
    ∃ γ_U : ℝ → ↥U,
      (∀ {t : ℝ}, a ≤ t → (γ_U t).val = γ t) ∧
      ContinuousOn γ_U (Ioi a) ∧
      (∀ t > a, γ_U t ∈ ((↑) : ↥U → E) ⁻¹' Q →
        ∃ d > 0, HasDerivAt ((fun x : ↥U ↦ orbitalDeriv V F x.val) ∘ γ_U) d t) := by
  let γ_U : ℝ → ↥U := fun t ↦ if ht : a ≤ t then ⟨γ t, hγ.mem ht⟩ else ⟨xStar, hx⟩
  have hval : ∀ {t : ℝ}, a ≤ t → (γ_U t).val = γ t := fun ht ↦ by simp [γ_U, ht]
  refine ⟨γ_U, hval, ?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hγ.continuousOn.mono Ioi_subset_Ici_self).congr fun t ht ↦ hval (mem_Ioi.mp ht).le
  · intro t ht hmem
    have hγtQ : γ t ∈ Q := by simpa only [mem_preimage, hval ht.le] using hmem
    refine ⟨secondOrbitalDeriv V F (γ t), hpos (γ t) hγtQ, ?_⟩
    refine (hγ.hasDerivAt_comp_secondOrbitalDeriv hU hF hV ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [hval (mem_Ioi.mp hs).le]

/-- Case 1 (positive-sign specialization) of Yorke's second-derivative theorem: if `xStar ∈ U`
satisfies `orbitalDeriv V F xStar = 0` and `0 < secondOrbitalDeriv V F y` on the connected
component of `{x ∈ U | orbitalDeriv V F x = 0}` containing `xStar`, then `xStar` cannot be an
`ω`-limit point. -/
private theorem not_mapClusterPt_atTop_case_zero_pos {U : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a : ℝ} {xStar : E} (hU : IsOpen U) [SimplyConnectedSpace ↥U]
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U)
    (hnd : ∀ x ∈ U, orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0)
    (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U)
    (hg0 : orbitalDeriv V F xStar = 0)
    (hpos : ∀ y ∈ connectedComponentIn {x ∈ U | orbitalDeriv V F x = 0} xStar,
      0 < secondOrbitalDeriv V F y) :
    ¬ MapClusterPt xStar atTop γ := by
  intro hcl
  have : LocallyPathConnectedSpace E := locallyPathConnectedSpace_of_normedSpace
  have : LocallyPathConnectedSpace ↥U := hU.locallyPathConnectedSpace
  let g : E → ℝ := orbitalDeriv V F
  let Z : Set E := {x ∈ U | g x = 0}
  let Q : Set E := connectedComponentIn Z xStar
  let g_U : ↥U → ℝ := fun x ↦ g x.val
  let Q_U : Set ↥U := ((↑) : ↥U → E) ⁻¹' Q
  have hg : ContDiffOn ℝ 1 g U := contDiffOn_orbitalDeriv hU hF hV
  have htrans := fderiv_orbitalDeriv_ne_zero_of_eq_zero hnd
  have hxZ : xStar ∈ Z := ⟨hx, hg0⟩
  obtain ⟨hQ_U_closed, hZc_closed, hQ_U_preconn⟩ :=
    isClosed_connectedComponentIn_zeroLocus_and_sdiff hU hg htrans hxZ
  have hg_U_cont : Continuous g_U :=
    hg.continuousOn.comp_continuous continuous_subtypeVal Subtype.coe_prop
  have hQ_U_sub : Q_U ⊆ {x : ↥U | g_U x = 0} :=
    fun x hxQ ↦ (connectedComponentIn_subset Z xStar hxQ).2
  obtain ⟨γ_U, hγ_U_val, hγ_U_cont, hγ_U_pos⟩ :=
    exists_lifted_trajectory_pos_deriv hU hF hV hγ hx hpos
  have hsubsing : {t ∈ Ioi a | γ_U t ∈ Q_U}.Subsingleton :=
    subsingleton_mem_of_isPreconnected hg_U_cont hQ_U_sub hQ_U_closed hZc_closed hγ_U_cont
      hγ_U_pos hQ_U_preconn
  obtain ⟨r_Q, hr_Q_pos, hr_Q_subU, hr_Q_subQ⟩ :=
    exists_ball_subset_connectedComponentIn_zeroLocus hU hg htrans hxZ
  obtain ⟨r, r₀, δ₀, Φ, -, hr₀_pos, -, hδ₀_pos, -, hΦ_cont, hΦ_zero, -, hΦ_sol, hΦ_agree⟩ :=
    exists_localFlow_agreement hU hF hx
  have hΦ0_mem : Φ xStar 0 ∈ ball xStar r_Q := by
    rw [hΦ_zero]
    exact mem_ball_self hr_Q_pos
  obtain ⟨ε_Q, hε_Q_pos, hε_Q_ball⟩ := Metric.mem_nhds_iff.mp
    ((hΦ_cont.continuousAt (x := (xStar, 0))).preimage_mem_nhds (isOpen_ball.mem_nhds hΦ0_mem))
  have hΦ_in_rQ : ∀ {y : E} {s : ℝ}, y ∈ ball xStar ε_Q → |s| < ε_Q →
      Φ y s ∈ ball xStar r_Q := by
    intro y s hy hs
    refine @hε_Q_ball (y, s) ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hy, by simpa [Real.dist_0_eq_abs] using hs⟩
  have hgΦ_deriv0 : HasDerivAt (fun s : ℝ ↦ g (Φ xStar s)) (secondOrbitalDeriv V F xStar) 0 := by
    have hΦ_d0 : HasDerivAt (Φ xStar) (F xStar) 0 := by
      simpa only [hΦ_zero] using
        (hΦ_sol xStar (mem_ball_self hr₀_pos) 0 ⟨by linarith, by linarith⟩).2
    have hg_d0 : HasFDerivAt g (fderiv ℝ g xStar) (Φ xStar 0) := by
      rw [hΦ_zero]
      exact ((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hcomp := hg_d0.comp_hasDerivAt 0 hΦ_d0
    rwa [← secondOrbitalDeriv_def] at hcomp
  have hd0_pos : 0 < secondOrbitalDeriv V F xStar := hpos xStar (mem_connectedComponentIn hxZ)
  have hg0' : g xStar = 0 := hg0
  obtain ⟨hleft_sl, hright_sl⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hgΦ_deriv0
  have hleft_ev : ∀ᶠ s in 𝓝[<] (0 : ℝ), g (Φ xStar s) < 0 := by
    filter_upwards [hleft_sl.eventually (Ioi_mem_nhds hd0_pos), eventually_mem_nhdsWithin]
      with s hs hs_neg
    rw [slope_def_field, hΦ_zero, hg0', sub_zero, sub_zero, div_pos_iff] at hs
    rcases hs with ⟨_, hgt⟩ | ⟨hlt, _⟩
    · linarith [mem_Iio.mp hs_neg]
    · exact hlt
  have hright_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g (Φ xStar s) := by
    filter_upwards [hright_sl.eventually (Ioi_mem_nhds hd0_pos), eventually_mem_nhdsWithin]
      with s hs hs_pos
    rw [slope_def_field, hΦ_zero, hg0', sub_zero, sub_zero, div_pos_iff] at hs
    rcases hs with ⟨hgt, _⟩ | ⟨_, hlt⟩
    · exact hgt
    · linarith [mem_Ioi.mp hs_pos]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hleft_ev)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hright_ev)
  let δ : ℝ := min (min δ₀ (ε_Q / 2)) (min (η₁ / 2) (η₂ / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₀_pos (half_pos hε_Q_pos)) (lt_min (half_pos hη₁_pos) (half_pos hη₂_pos))
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_εQ : δ < ε_Q :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε_Q_pos)
  have hneg_xStar : g (Φ xStar (-δ)) < 0 := by
    refine hη₁ ?_ (by simp [hδ_pos])
    rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos hδ_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁_pos)
  have hpos_xStar : 0 < g (Φ xStar δ) := by
    refine hη₂ ?_ hδ_pos
    rw [Real.dist_0_eq_abs, abs_of_pos hδ_pos]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂_pos)
  have hcont_neg : ContinuousAt (fun y : E ↦ g (Φ y (-δ))) xStar := by
    have hmem : Φ xStar (-δ) ∈ U :=
      hr_Q_subU (hΦ_in_rQ (mem_ball_self hε_Q_pos) (by rwa [abs_neg, abs_of_pos hδ_pos]))
    exact ContinuousAt.comp (f := fun y : E ↦ Φ y (-δ))
      (hg.continuousOn.continuousAt (hU.mem_nhds hmem))
      (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_pos : ContinuousAt (fun y : E ↦ g (Φ y δ)) xStar := by
    have hmem : Φ xStar δ ∈ U :=
      hr_Q_subU (hΦ_in_rQ (mem_ball_self hε_Q_pos) (by rwa [abs_of_pos hδ_pos]))
    exact ContinuousAt.comp (f := fun y : E ↦ Φ y δ)
      (hg.continuousOn.continuousAt (hU.mem_nhds hmem))
      (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds xStar (lt_min hr₀_pos hε_Q_pos))
      (inter_mem (hcont_neg.preimage_mem_nhds (Iio_mem_nhds hneg_xStar))
        (hcont_pos.preimage_mem_nhds (Ioi_mem_nhds hpos_xStar))))
  have hhit : ∀ t ≥ a + 2 * δ₀, γ t ∈ ball xStar r₁ →
      ∃ s ∈ Ioo (t - δ) (t + δ), γ s ∈ Q := by
    intro t ht hγt
    have hγt_r₀ : γ t ∈ ball xStar r₀ := ball_subset_ball (min_le_left _ _) (hr₁_prop hγt).1
    have hγt_εQ : γ t ∈ ball xStar ε_Q := ball_subset_ball (min_le_right _ _) (hr₁_prop hγt).1
    have ht_δ₀ : t ≥ a + δ₀ := by linarith
    have hneg_t : g (γ (t - δ)) < 0 := by
      have hag := hΦ_agree hγ t ht_δ₀ hγt_r₀ (-δ) ⟨by linarith, by linarith⟩
      rw [sub_eq_add_neg, hag]
      exact (hr₁_prop hγt).2.1
    have hpos_t : 0 < g (γ (t + δ)) := by
      have hag := hΦ_agree hγ t ht_δ₀ hγt_r₀ δ ⟨by linarith, hδ_le_δ₀⟩
      rw [hag]
      exact (hr₁_prop hγt).2.2
    have hsub_Ici : Icc (t - δ) (t + δ) ⊆ Ici a := fun u hu ↦ by
      simp only [mem_Ici]
      linarith [hu.1]
    have hgγ_cont : ContinuousOn (g ∘ γ) (Icc (t - δ) (t + δ)) :=
      hg.continuousOn.comp (hγ.continuousOn.mono hsub_Ici) fun u hu ↦ hγ.mem (hsub_Ici hu)
    obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith : t - δ ≤ t + δ) hgγ_cont
      ⟨hneg_t.le, hpos_t.le⟩
    have hs_Ioo : s ∈ Ioo (t - δ) (t + δ) := by
      refine ⟨lt_of_le_of_ne hs_Icc.1 ?_, lt_of_le_of_ne hs_Icc.2 ?_⟩
      · intro heq; rw [← heq] at hs_eq; dsimp only [Function.comp_apply] at hs_eq; linarith
      · intro heq; rw [heq] at hs_eq; dsimp only [Function.comp_apply] at hs_eq; linarith
    have hst_abs : |s - t| < ε_Q := by
      rw [abs_lt]
      exact ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
    have hγs_eq : γ s = Φ (γ t) (s - t) := by
      have hag := hΦ_agree hγ t ht_δ₀ hγt_r₀ (s - t)
        ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
      simpa only [add_sub_cancel] using hag
    have hγs_ball : γ s ∈ ball xStar r_Q := by
      rw [hγs_eq]
      exact hΦ_in_rQ hγt_εQ hst_abs
    exact ⟨s, hs_Ioo, hr_Q_subQ ⟨hγs_ball, hγ.mem (hsub_Ici hs_Icc), hs_eq⟩⟩
  have hfreq := mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds xStar hr₁_pos)
  obtain ⟨t₁, ht₁_ge, ht₁_ball⟩ := frequently_atTop.mp hfreq (a + 2 * δ₀)
  obtain ⟨t₂, ht₂_ge, ht₂_ball⟩ := frequently_atTop.mp hfreq (t₁ + 3 * δ)
  obtain ⟨s₁, hs₁_Ioo, hs₁_Q⟩ := hhit t₁ ht₁_ge ht₁_ball
  obtain ⟨s₂, hs₂_Ioo, hs₂_Q⟩ := hhit t₂ (by linarith) ht₂_ball
  have ha_s₁ : a < s₁ := by linarith [hs₁_Ioo.1]
  have ha_s₂ : a < s₂ := by linarith [hs₂_Ioo.1]
  have hs₁_mem : s₁ ∈ {t ∈ Ioi a | γ_U t ∈ Q_U} := by
    refine ⟨ha_s₁, ?_⟩
    simpa only [Q_U, mem_preimage, hγ_U_val ha_s₁.le] using hs₁_Q
  have hs₂_mem : s₂ ∈ {t ∈ Ioi a | γ_U t ∈ Q_U} := by
    refine ⟨ha_s₂, ?_⟩
    simpa only [Q_U, mem_preimage, hγ_U_val ha_s₂.le] using hs₂_Q
  have hs_eq : s₁ = s₂ := hsubsing hs₁_mem hs₂_mem
  linarith [hs₁_Ioo.2, hs₂_Ioo.1]

omit [CompleteSpace E] in
/-- Subcase 2b (positive-sign specialization): if `xStar ∈ U` satisfies
`orbitalDeriv V F xStar ≠ 0`, `γ` hits `orbitalDeriv V F = 0` at `τ > t₁ > a` with `γ t₁` in a
non-vanishing ball around `xStar`, and `0 < secondOrbitalDeriv V F` on the connected component of
`γ τ`, we reach a contradiction via the crossing-index jump. -/
private theorem not_mapClusterPt_atTop_case_nonzero_recurrent_pos {U : Set E} {F : E → E}
    {V : E → ℝ} {γ : ℝ → E} {a t₁ τ r : ℝ} {xStar : E} (hU : IsOpen U) [SimplyConnectedSpace ↥U]
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U)
    (hnd : ∀ x ∈ U, orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0)
    (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U)
    (hr_pos : 0 < r) (hr_sub : ball xStar r ⊆ U)
    (hr_ne : ∀ y ∈ ball xStar r, orbitalDeriv V F y ≠ 0)
    (ht₁_gt : a < t₁) (hγt₁ : γ t₁ ∈ ball xStar r)
    (hτ_gt : t₁ < τ) (hγτ_zero : orbitalDeriv V F (γ τ) = 0)
    (hpos : ∀ y ∈ connectedComponentIn {x ∈ U | orbitalDeriv V F x = 0} (γ τ),
      0 < secondOrbitalDeriv V F y) :
    ¬ MapClusterPt xStar atTop γ := by
  intro hcl
  have : LocallyPathConnectedSpace E := locallyPathConnectedSpace_of_normedSpace
  have : LocallyPathConnectedSpace ↥U := hU.locallyPathConnectedSpace
  let g : E → ℝ := orbitalDeriv V F
  let Z : Set E := {x ∈ U | g x = 0}
  let p : E := γ τ
  let Q : Set E := connectedComponentIn Z p
  let g_U : ↥U → ℝ := fun x ↦ g x.val
  let Q_U : Set ↥U := ((↑) : ↥U → E) ⁻¹' Q
  have hg : ContDiffOn ℝ 1 g U := contDiffOn_orbitalDeriv hU hF hV
  have htrans := fderiv_orbitalDeriv_ne_zero_of_eq_zero hnd
  have ha_τ : a < τ := ht₁_gt.trans hτ_gt
  have hpZ : p ∈ Z := ⟨hγ.mem ha_τ.le, hγτ_zero⟩
  obtain ⟨hQ_U_closed, hZc_closed, -⟩ :=
    isClosed_connectedComponentIn_zeroLocus_and_sdiff hU hg htrans hpZ
  have hg_U_cont : Continuous g_U :=
    hg.continuousOn.comp_continuous continuous_subtypeVal Subtype.coe_prop
  have hQ_U_sub : Q_U ⊆ {x : ↥U | g_U x = 0} :=
    fun x hxQ ↦ (connectedComponentIn_subset Z p hxQ).2
  obtain ⟨γ_U, hγ_U_val, hγ_U_cont, hγ_U_pos⟩ :=
    exists_lifted_trajectory_pos_deriv hU hF hV hγ hx hpos
  let B_U : Set ↥U := ((↑) : ↥U → E) ⁻¹' ball xStar r
  have hB_img : ((↑) : ↥U → E) '' B_U = ball xStar r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy; exact ⟨⟨y, hr_sub hy⟩, hy, rfl⟩
  have hB_preconn : IsPreconnected B_U := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hB_img]
    exact (convex_ball xStar r).isPreconnected
  have hB_disj : Disjoint B_U Q_U := by
    rw [Set.disjoint_left]
    intro y hyB hyQ
    exact hr_ne y.val hyB (hQ_U_sub hyQ)
  have hfreq := mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds xStar hr_pos)
  obtain ⟨t₂, ht₂_ge, ht₂_ball⟩ := frequently_atTop.mp hfreq (τ + 1)
  have hτ_lt_t₂ : τ < t₂ := by linarith
  have ha_t₂ : a < t₂ := ha_τ.trans hτ_lt_t₂
  let N : ↥U → ℤ := crossingIndex hg_U_cont hQ_U_sub hQ_U_closed hZc_closed
  have hN_t₁ : N (γ_U t₁) = N ⟨xStar, hx⟩ := by
    refine crossingIndex_eq_of_isPreconnected_disjoint hg_U_cont hQ_U_sub hQ_U_closed hZc_closed
      hB_preconn hB_disj ?_ (mem_ball_self hr_pos)
    simpa only [B_U, mem_preimage, hγ_U_val ht₁_gt.le] using hγt₁
  have hN_t₂ : N (γ_U t₂) = N ⟨xStar, hx⟩ := by
    refine crossingIndex_eq_of_isPreconnected_disjoint hg_U_cont hQ_U_sub hQ_U_closed hZc_closed
      hB_preconn hB_disj ?_ (mem_ball_self hr_pos)
    simpa only [B_U, mem_preimage, hγ_U_val ha_t₂.le] using ht₂_ball
  have hmono : N (γ_U t₁) ≤ N (γ_U τ) :=
    monotoneOn_crossingIndex_comp hg_U_cont hQ_U_sub hQ_U_closed hZc_closed hγ_U_cont hγ_U_pos
      ht₁_gt ha_τ hτ_gt.le
  have hγτ_mem : γ_U τ ∈ Q_U := by
    simpa only [Q_U, mem_preimage, hγ_U_val ha_τ.le] using mem_connectedComponentIn hpZ
  have hjump : N (γ_U τ) + 1 ≤ N (γ_U t₂) :=
    crossingIndex_add_one_le_of_mem hg_U_cont hQ_U_sub hQ_U_closed hZc_closed hγ_U_cont hγ_U_pos
      ha_τ hτ_lt_t₂ hγτ_mem
  omega

/-- Yorke's second-derivative Lyapunov theorem: on any simply connected open subset `U` of a real
Banach space `E`, if `F` is `C¹` on `U`, `V` is `C²` on `U`, and at every `x ∈ U` either
`orbitalDeriv V F x ≠ 0` or `secondOrbitalDeriv V F x ≠ 0`, then no forward trajectory `γ` of `F`
in `U` admits an `ω`-limit point `xStar ∈ U`. -/
theorem not_mapClusterPt_atTop_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero {U : Set E} {F : E → E}
    {V : E → ℝ} {γ : ℝ → E} {a : ℝ} {xStar : E} (hU : IsOpen U) [SimplyConnectedSpace ↥U]
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U)
    (hnd : ∀ x ∈ U, orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0)
    (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U) :
    ¬ MapClusterPt xStar atTop γ := by
  let g : E → ℝ := orbitalDeriv V F
  have hg : ContDiffOn ℝ 1 g U := contDiffOn_orbitalDeriv hU hF hV
  have htrans := fderiv_orbitalDeriv_ne_zero_of_eq_zero hnd
  have hV_neg : ContDiffOn ℝ 2 (-V) U := hV.neg
  have hZ_neg : {x ∈ U | orbitalDeriv (-V) F x = 0} = {x ∈ U | g x = 0} := by
    ext x
    simp [g, orbitalDeriv_neg]
  have hnd_neg : ∀ x ∈ U, orbitalDeriv (-V) F x ≠ 0 ∨ secondOrbitalDeriv (-V) F x ≠ 0 := by
    intro x hxU
    simpa [orbitalDeriv_neg, secondOrbitalDeriv_neg] using hnd x hxU
  by_cases hg0 : g xStar = 0
  · rcases orbitalDeriv_const_sign_on_connectedComponentIn_zeroLocus hU hg hF.continuousOn htrans
        (p := xStar) with hpos | hneg
    · exact not_mapClusterPt_atTop_case_zero_pos hU hF hV hnd hγ hx hg0 fun y hy ↦ by
        rw [secondOrbitalDeriv_def]
        exact hpos y hy
    · refine not_mapClusterPt_atTop_case_zero_pos hU hF hV_neg hnd_neg hγ hx
        (by rw [orbitalDeriv_neg, show orbitalDeriv V F xStar = 0 from hg0, neg_zero]) ?_
      intro y hy
      rw [hZ_neg] at hy
      rw [secondOrbitalDeriv_neg, neg_pos, secondOrbitalDeriv_def]
      exact hneg y hy
  · intro hcl
    by_cases hev : ∃ T > a, ∀ t ≥ T, g (γ t) ≠ 0
    · obtain ⟨T, hT_gt, hT_ne⟩ := hev
      have hgγ_cont : ContinuousOn (g ∘ γ) (Ici T) :=
        hg.continuousOn.comp (hγ.continuousOn.mono (Ici_subset_Ici.mpr hT_gt.le))
          fun t ht ↦ hγ.mem (hT_gt.le.trans ht)
      have hsign := const_sign_of_isPreconnected_ne_zero (convex_Ici T).isPreconnected hgγ_cont
        (fun t ht ↦ hT_ne t ht)
      have htail_neg : ∀ {W : E → ℝ}, ContDiffOn ℝ 2 W U →
          orbitalDeriv W F xStar ≠ 0 →
          (∀ t ≥ T, orbitalDeriv W F (γ t) < 0) → False := by
        intro W hW hW_ne hW_neg
        have hW_diff : DifferentiableOn ℝ W U := hW.differentiableOn (by norm_num)
        have hWg : ContDiffOn ℝ 1 (orbitalDeriv W F) U := contDiffOn_orbitalDeriv hU hF hW
        have hWγ_cont : ContinuousOn (W ∘ γ) (Ici T) := fun t ht ↦
          (hγ.hasDerivWithinAt_comp_orbitalDeriv hU hW_diff
            (hT_gt.le.trans ht)).continuousWithinAt.mono (Ici_subset_Ici.mpr hT_gt.le)
        have hanti : AntitoneOn (W ∘ γ) (Ici T) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hWγ_cont
            (fun t ht ↦ (hγ.hasDerivWithinAt_comp_orbitalDeriv hU hW_diff
              (hT_gt.le.trans (interior_subset ht))).mono
              (interior_subset.trans (Ici_subset_Ici.mpr hT_gt.le)))
            (fun t ht ↦ (hW_neg t (interior_subset ht)).le)
        have hcl_g : MapClusterPt (orbitalDeriv W F xStar) atTop (orbitalDeriv W F ∘ γ) :=
          hcl.continuousAt_comp (hWg.continuousOn.continuousAt (hU.mem_nhds hx))
        have hev_nonpos : ∀ᶠ t in atTop, (orbitalDeriv W F ∘ γ) t ∈ Iic (0 : ℝ) := by
          filter_upwards [eventually_ge_atTop T] with t ht using (hW_neg t ht).le
        have hle0 : orbitalDeriv W F xStar ≤ 0 := by
          have hmem := clusterPt_iff_forall_mem_closure.mp hcl_g (Iic (0 : ℝ)) hev_nonpos
          rwa [isClosed_Iic.closure_eq] at hmem
        have hlt0 : orbitalDeriv W F xStar < 0 := lt_of_le_of_ne hle0 hW_ne
        let O : Set E := U ∩ orbitalDeriv W F ⁻¹' Iio 0
        have hO_open : IsOpen O := hWg.continuousOn.isOpen_inter_preimage hU isOpen_Iio
        exact not_mapClusterPt_atTop_of_antitoneOn_of_orbitalDeriv_lt_zero hU hF hW_diff hγ hT_gt.le
          hanti hO_open inter_subset_left ⟨hx, hlt0⟩ (fun _ hy ↦ hy.2) hcl
      rcases hsign with hpos | hneg
      · exact htail_neg hV_neg (by simpa [orbitalDeriv_neg] using hg0) fun t ht ↦ by
          rw [orbitalDeriv_neg, neg_lt_zero]
          exact hpos t ht
      · exact htail_neg hV hg0 hneg
    · push Not at hev
      have hW_open : IsOpen (U ∩ g ⁻¹' {0}ᶜ) :=
        hg.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
      obtain ⟨r, hr_pos, hr_prop⟩ :=
        Metric.mem_nhds_iff.mp (hW_open.mem_nhds ⟨hx, hg0⟩)
      have hr_sub : ball xStar r ⊆ U := fun y hy ↦ (hr_prop hy).1
      have hr_ne : ∀ y ∈ ball xStar r, g y ≠ 0 := fun y hy ↦ (hr_prop hy).2
      have hfreq := mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds xStar hr_pos)
      obtain ⟨t₁, ht₁_ge, ht₁_ball⟩ := frequently_atTop.mp hfreq (a + 1)
      have ht₁_gt : a < t₁ := by linarith
      obtain ⟨τ, hτ_ge, hτ_zero⟩ := hev t₁ ht₁_gt
      have hτ_gt : t₁ < τ := lt_of_le_of_ne hτ_ge fun heq ↦
        hr_ne (γ t₁) ht₁_ball (heq ▸ hτ_zero)
      rcases orbitalDeriv_const_sign_on_connectedComponentIn_zeroLocus hU hg hF.continuousOn htrans
          (p := γ τ) with hpos | hneg
      · exact not_mapClusterPt_atTop_case_nonzero_recurrent_pos hU hF hV hnd hγ hx hr_pos hr_sub
          hr_ne ht₁_gt ht₁_ball hτ_gt hτ_zero
          (fun y hy ↦ by rw [secondOrbitalDeriv_def]; exact hpos y hy) hcl
      · refine not_mapClusterPt_atTop_case_nonzero_recurrent_pos hU hF hV_neg hnd_neg hγ hx
          hr_pos hr_sub (fun y hy ↦ by simpa [orbitalDeriv_neg] using hr_ne y hy)
          ht₁_gt ht₁_ball hτ_gt
          (by rw [orbitalDeriv_neg, show orbitalDeriv V F (γ τ) = 0 from hτ_zero, neg_zero]) ?_ hcl
        intro y hy
        rw [hZ_neg] at hy
        rw [secondOrbitalDeriv_neg, neg_pos, secondOrbitalDeriv_def]
        exact hneg y hy

end SecondOrderLyapunov

section PosOrthant

/-- Second-order positive-orthant minimum decay: if `d ≥ 1` (`[NeZero d]`), `F` is `C¹`, `V` is
`C²`, and `orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0` on the open positive orthant
`{x : Fin d → ℝ | ∀ i, 0 < x i}`, then every coordinatewise upper-bounded forward trajectory `γ`
in the open positive orthant satisfies `lim_{t → ∞} min_i γ_i(t) = 0`. -/
theorem tendsto_inf_atTop_zero_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {γ : ℝ → Fin d → ℝ} {a β : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | ∀ i, 0 < x i})
    (hV : ContDiffOn ℝ 2 V {x | ∀ i, 0 < x i})
    (hnd : ∀ x : Fin d → ℝ, (∀ i, 0 < x i) →
      orbitalDeriv V F x ≠ 0 ∨ secondOrbitalDeriv V F x ≠ 0)
    (hγ : IsForwardTrajectoryOn F {x | ∀ i, 0 < x i} a γ)
    (hbdd : ∀ t ≥ a, ∀ i, γ t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (γ t)) atTop (𝓝 0) := by
  let U : Set (Fin d → ℝ) := {x | ∀ i, 0 < x i}
  have hU : IsOpen U := by
    have heq : U = ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Ioi 0 := by
      ext x
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hconv : Convex ℝ U := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
    have hpos : 0 < c₁ ∨ 0 < c₂ := by
      rcases hc₁.eq_or_lt with rfl | h1
      · right; linarith
      · left; exact h1
    rcases hpos with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 (hx i)) (mul_nonneg hc₂ (hy i).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc₁ (hx i).le) (mul_pos h2 (hy i))
  have hne : U.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  have : ContractibleSpace ↥U := hconv.contractibleSpace hne
  exact tendsto_inf_atTop_zero_of_not_mapClusterPt_posOrthant (fun _ ht ↦ hγ.mem ht) hbdd
    fun _ hx ↦
      not_mapClusterPt_atTop_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero hU hF hV hnd hγ hx

end PosOrthant

section Witnesses

/-- First Lie derivative of `Real.sin` along a scalar vector field `f : ℝ → ℝ`. -/
theorem orbitalDeriv_sin (f : ℝ → ℝ) (x : ℝ) :
    orbitalDeriv Real.sin f x = f x * Real.cos x := by
  rw [orbitalDeriv_real, Real.deriv_sin, mul_comm]

/-- Second Lie derivative of `Real.sin` along a differentiable scalar vector field `f : ℝ → ℝ`. -/
theorem secondOrbitalDeriv_sin {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    secondOrbitalDeriv Real.sin f x = (-f x * Real.sin x + deriv f x * Real.cos x) * f x := by
  have hfun : orbitalDeriv Real.sin f = fun y ↦ f y * Real.cos y := funext (orbitalDeriv_sin f)
  rw [secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv, hfun, orbitalDeriv_real]
  have hd : HasDerivAt (fun y ↦ f y * Real.cos y)
      (deriv f x * Real.cos x + f x * (-Real.sin x)) x :=
    hf.hasDerivAt.mul (Real.hasDerivAt_cos x)
  rw [hd.deriv]
  ring

/-- Oscillatory scalar witness: for any `C¹` nowhere-vanishing scalar vector field `f : ℝ → ℝ`,
the bounded oscillatory observable `V(x) = sin x` satisfies `V̇_f ≠ 0 ∨ V̈_f ≠ 0` everywhere on
`ℝ`, so no forward trajectory of `x' = f(x)` admits an `ω`-limit point in `ℝ`. -/
theorem not_mapClusterPt_sin_of_ne_zero {f : ℝ → ℝ} {γ : ℝ → ℝ} {a : ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf : ∀ x, f x ≠ 0)
    (hγ : IsForwardTrajectoryOn f Set.univ a γ) (xStar : ℝ) :
    ¬ MapClusterPt xStar atTop γ := by
  have : ContractibleSpace (Set.univ : Set ℝ) :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).contractibleSpace ⟨0, mem_univ 0⟩
  have hV : ContDiffOn ℝ 2 Real.sin Set.univ := Real.contDiff_sin.contDiffOn
  have hnd : ∀ x ∈ (Set.univ : Set ℝ),
      orbitalDeriv Real.sin f x ≠ 0 ∨ secondOrbitalDeriv Real.sin f x ≠ 0 := by
    intro x _
    by_cases h1 : orbitalDeriv Real.sin f x = 0
    · right
      have hcos : Real.cos x = 0 := by
        rw [orbitalDeriv_sin, mul_eq_zero] at h1
        exact h1.resolve_left (hf x)
      have hsin_ne : Real.sin x ≠ 0 := by
        intro hsin
        have hsq := Real.sin_sq_add_cos_sq x
        rw [hsin, hcos] at hsq
        norm_num at hsq
      rw [secondOrbitalDeriv_sin ((hf_c1.differentiable one_ne_zero) x), hcos, mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hf x)) hsin_ne) (hf x)
    · exact Or.inl h1
  exact not_mapClusterPt_atTop_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero isOpen_univ
    hf_c1.contDiffOn hV hnd hγ (mem_univ xStar)

/-- Sharpness of simple connectedness: on the punctured plane `U = ℝ × ℝ \ {(0, 0)}`, the linear
rotation `F(x₁, x₂) = (-x₂, x₁)` and `V(x₁, x₂) = x₁` satisfy `V̇_F(x) ≠ 0 ∨ V̈_F(x) ≠ 0` at every
`x ∈ U`, yet the periodic forward trajectory `γ(t) = (cos t, sin t)` admits `(1, 0) ∈ U` as an
`ω`-limit point as `t → ∞`. -/
theorem puncturedPlane_rotation_sharpness_witness :
    IsOpen ({((0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ)) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ (-x.2, x.1)) ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∧
    ContDiffOn ℝ 2 (fun x : ℝ × ℝ ↦ x.1) ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∧
    (∀ x ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)),
      orbitalDeriv (fun y : ℝ × ℝ ↦ y.1) (fun y : ℝ × ℝ ↦ (-y.2, y.1)) x ≠ 0 ∨
      secondOrbitalDeriv (fun y : ℝ × ℝ ↦ y.1) (fun y : ℝ × ℝ ↦ (-y.2, y.1)) x ≠ 0) ∧
    IsForwardTrajectoryOn (fun y : ℝ × ℝ ↦ (-y.2, y.1)) ({(0, 0)}ᶜ : Set (ℝ × ℝ)) 0
      (fun t ↦ (Real.cos t, Real.sin t)) ∧
    ((1 : ℝ), (0 : ℝ)) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∧
    MapClusterPt ((1 : ℝ), (0 : ℝ)) atTop (fun t ↦ (Real.cos t, Real.sin t)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun x ↦ (-x.2, x.1)
  let V : ℝ × ℝ → ℝ := fun x ↦ x.1
  have hlie : ∀ x : ℝ × ℝ, orbitalDeriv V F x = -x.2 := fun x ↦ by
    have hd : HasFDerivAt V (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    rw [orbitalDeriv_def, hd.fderiv]
    rfl
  have hlie2 : ∀ x : ℝ × ℝ, secondOrbitalDeriv V F x = -x.1 := fun x ↦ by
    have hfun : orbitalDeriv V F = fun y : ℝ × ℝ ↦ -y.2 := funext hlie
    have hd : HasFDerivAt (fun y : ℝ × ℝ ↦ -y.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    rw [secondOrbitalDeriv_def, hfun, hd.fderiv]
    rfl
  refine ⟨isClosed_singleton.isOpen_compl, (contDiff_snd.neg.prodMk contDiff_fst).contDiffOn,
    contDiff_fst.contDiffOn, ?_, ?_, by simp, ?_⟩
  · intro x hx
    rw [hlie x, hlie2 x]
    by_cases hx2 : x.2 = 0
    · right
      intro hx1
      have hx1' : x.1 = 0 := neg_eq_zero.mp hx1
      exact hx (Prod.ext hx1' hx2)
    · exact Or.inl (neg_ne_zero.mpr hx2)
  · refine IsForwardTrajectoryOn.of_hasDerivAt (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · intro h0
      obtain ⟨hc, hs⟩ := Prod.mk.inj h0
      have hsq := Real.sin_sq_add_cos_sq t
      rw [hc, hs] at hsq
      norm_num at hsq
    · exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [frequently_atTop]
    intro T
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    refine ⟨(n : ℝ) * (2 * Real.pi), ((div_lt_iff₀ h2pi).mp hn).le, ?_⟩
    have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      have hmul : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [hmul, Real.sin_nat_mul_pi]
    change (Real.cos ((n : ℝ) * (2 * Real.pi)), Real.sin ((n : ℝ) * (2 * Real.pi))) ∈ s
    rw [Real.cos_nat_mul_two_pi, hsin]
    exact mem_of_mem_nhds hs

end Witnesses

end ODE
