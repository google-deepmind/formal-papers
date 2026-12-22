/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WolffDenjoy
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Orbit-Rescaled Normal Families and Uniform Hyperbolic-Ball Injectivity

Develops the normal-family, Hurwitz local-injectivity, and Schwarz-rigidity machinery used to
construct a fundamental set for any holomorphic self-map of `Metric.ball (0 : ℂ) 1` with boundary
Denjoy–Wolff point:

1. **Cayley transport to `UpperHalfPlane.upperHalfPlaneSet`**: transports holomorphic self-maps `g`
of `ball 0 1`
with boundary Denjoy–Wolff point `p ∈ sphere 0 1` to `h` on `UpperHalfPlane.upperHalfPlaneSet`
   tending to `cobounded ℂ`,
   and transfers fundamental sets back to `ball 0 1`.
2. **Hurwitz local injectivity (`Complex.eventually_injOn_of_tendstoLocallyUniformlyOn`)**:
   if a sequence of holomorphic maps converges locally uniformly on an open set `Ω` to a
   holomorphic injection `F_lim`, then the approximants are eventually injective on every compact
   subset of `Ω`.
3. **Orbit-rescaled family (`Complex.uhpRescaled`) and uniform hyperbolic ball injectivity
   (`Complex.exists_injOn_uhpBall`)**: rescaling `h` around its orbit `w_n = h^[n] I` yields a
   locally bounded normal family whose subsequential limits equal `id` when `c = inf d_n = 0` and
   fixed-point-free automorphisms of `ℍ` when `c > 0`, forcing uniform injectivity of all iterates
   `h^[j]` on every fixed-radius hyperbolic ball around `w_n` for sufficiently large `n`.

## Main declarations

* `Complex.uhpCayley`, `Complex.uhpInvCayley`,
  `Complex.tendsto_cobounded_uhp_conj`, `Complex.isFundamentalSet_uhp_to_ball`
* `Complex.tendsto_comp_of_tendstoLocallyUniformlyOn`,
  `Complex.eventually_injOn_of_tendstoLocallyUniformlyOn`
* `Complex.uhpBall`, `Complex.uhpClosedBall`, `Complex.uhpOrbitPt`, `Complex.uhpOrbitStep`,
  `Complex.uhpOrbitInfStep`, `Complex.uhpOrbitAffine`, `Complex.uhpOrbitAffineInv`,
`Complex.uhpRescaled`, `Complex.dist_uhp_map_le`,
  `Complex.iterate_differentiableOn_upperHalfPlaneSet`,
  `Complex.mapsTo_uhpBall_h`, `Complex.mapsTo_uhpBall_iterate_h`,
  `Complex.exists_uhpClosedBall_I_superset`, `Complex.mem_uhpBall_orbitPt_of_index_diff_le`,
  `Complex.uhpOrbitAffine_apply_I`, `Complex.uhpOrbitAffineInv_uhpOrbitAffine`,
  `Complex.uhpOrbitAffine_uhpOrbitAffineInv`, `Complex.mapsTo_uhpOrbitAffine`,
  `Complex.mapsTo_uhpOrbitAffineInv`, `Complex.dist_uhpOrbitAffine`,
  `Complex.dist_uhpOrbitAffineInv`, `Complex.isLocallyBoundedOn_uhpRescaled`,
  `Complex.uhp_eq_id_of_im_le_of_fixedPt`, `Complex.uhpRescaled_tendsto_id_of_infStep_zero`,
  `Complex.uhpRescaled_subseq_limit_of_infStep_pos`, `Complex.exists_injOn_uhpBall`,
  `Complex.eq_id_of_mapsTo_uhp_fix_two`
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ComplexConjugate Real UpperHalfPlane
open UpperHalfPlane (upperHalfPlaneSet)

namespace Complex

/-! ### Section 1: Cayley Transport to `UpperHalfPlane.upperHalfPlaneSet` -/

/-- Cayley map sending `ball 0 1` onto `UpperHalfPlane.upperHalfPlaneSet` and `p ∈ sphere 0 1` to
`∞`. -/
noncomputable def uhpCayley (p z : ℂ) : ℂ := I * (p + z) / (p - z)

/-- Definitional unfolding of `Complex.uhpCayley`. -/
theorem uhpCayley_def (p z : ℂ) : uhpCayley p z = I * (p + z) / (p - z) := by rfl

/-- Inverse Cayley map sending `UpperHalfPlane.upperHalfPlaneSet` onto `ball 0 1`. -/
noncomputable def uhpInvCayley (p w : ℂ) : ℂ := p * (w - I) / (w + I)

/-- Definitional unfolding of `Complex.uhpInvCayley`. -/
theorem uhpInvCayley_def (p w : ℂ) : uhpInvCayley p w = p * (w - I) / (w + I) := by rfl

@[simp]
theorem uhpCayley_neg_self (p : ℂ) : uhpCayley p (-p) = 0 := by
  rw [uhpCayley_def, add_neg_cancel, mul_zero, zero_div]

@[simp]
theorem uhpCayley_zero {p : ℂ} (hp : p ≠ 0) : uhpCayley p 0 = I := by
  rw [uhpCayley_def, add_zero, sub_zero, mul_div_cancel_right₀ _ hp]

@[simp]
theorem uhpInvCayley_I (p : ℂ) : uhpInvCayley p I = 0 := by
  rw [uhpInvCayley_def, sub_self, mul_zero, zero_div]

@[simp]
theorem uhpInvCayley_zero (p : ℂ) : uhpInvCayley p 0 = -p := by
  rw [uhpInvCayley_def, zero_sub, zero_add, mul_neg, neg_div, mul_div_cancel_right₀ _ I_ne_zero]

private lemma mul_conj_eq_one_of_mem_sphere {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    p * starRingEnd ℂ p = 1 := by
  rw [mul_comm, Complex.conj_mul', mem_sphere_zero_iff_norm.mp hp]
  norm_num

private lemma ne_zero_of_mem_sphere {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) : p ≠ 0 := fun h ↦ by
  have hn := mem_sphere_zero_iff_norm.mp hp
  simp [h] at hn

private lemma uhpCayley_eq_rot {p z : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    uhpCayley p z = I * (1 + starRingEnd ℂ p * z) / (1 - starRingEnd ℂ p * z) := by
  have hp0 := ne_zero_of_mem_sphere hp
  have hpc := mul_conj_eq_one_of_mem_sphere hp
  dsimp only [uhpCayley]
  rw [← show p * (1 + starRingEnd ℂ p * z) = p + z by linear_combination z * hpc,
    ← show p * (1 - starRingEnd ℂ p * z) = p - z by linear_combination -z * hpc]
  field_simp [hp0]

/-- Left-inverse identity for `uhpInvCayley p` and `uhpCayley p` on `ball (0 : ℂ) 1`. -/
theorem uhpInvCayley_uhpCayley {p z : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    uhpInvCayley p (uhpCayley p z) = z := by
  have hp_norm := mem_sphere_zero_iff_norm.mp hp
  have hpz : p - z ≠ 0 := fun h ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h, hp_norm])
  have hden : uhpCayley p z + I ≠ 0 := by
    have him : 0 < (uhpCayley p z).im := by
      rw [uhpCayley_eq_rot hp]
      refine TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp_norm, one_mul]
      exact mem_ball_zero_iff.mp hz
    exact TauCeti.add_I_ne_zero_of_im_nonneg him.le
  dsimp only [uhpInvCayley] at *
  rw [div_eq_iff hden]
  dsimp only [uhpCayley]
  field_simp [hpz]
  ring

/-- Right-inverse identity for `uhpCayley p` and `uhpInvCayley p` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpCayley_uhpInvCayley {p w : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hw : w ∈ upperHalfPlaneSet) :
    uhpCayley p (uhpInvCayley p w) = w := by
  have hp0 := ne_zero_of_mem_sphere hp
  have hwI : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)
  have hden : p - uhpInvCayley p w ≠ 0 := by
    dsimp only [uhpInvCayley]
    have h2I : p * (2 * I) ≠ 0 := mul_ne_zero hp0 (mul_ne_zero two_ne_zero I_ne_zero)
    rw [show p - p * (w - I) / (w + I) = p * (2 * I) / (w + I) by field_simp [hwI]; ring]
    exact div_ne_zero h2I hwI
  dsimp only [uhpCayley]
  rw [div_eq_iff hden]
  dsimp only [uhpInvCayley]
  field_simp [hwI]
  ring

/-- `uhpCayley p` maps `ball (0 : ℂ) 1` bijectively onto `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem bijOn_uhpCayley {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    BijOn (uhpCayley p) (ball (0 : ℂ) 1) upperHalfPlaneSet := by
  have hp_norm := mem_sphere_zero_iff_norm.mp hp
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · rw [uhpCayley_eq_rot hp]
    refine TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  · rw [← uhpInvCayley_uhpCayley hp hz₁, ← uhpInvCayley_uhpCayley hp hz₂, heq]
  · refine ⟨uhpInvCayley p w, ?_, uhpCayley_uhpInvCayley hp hw⟩
    dsimp only [uhpInvCayley]
    rw [mem_ball_zero_iff, norm_div, norm_mul, hp_norm, one_mul, ← norm_div]
    exact mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hw))

/-- `uhpInvCayley p` maps `UpperHalfPlane.upperHalfPlaneSet` bijectively onto `ball (0 : ℂ) 1`. -/
theorem bijOn_uhpInvCayley {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    BijOn (uhpInvCayley p) upperHalfPlaneSet (ball (0 : ℂ) 1) :=
  (bijOn_uhpCayley hp).symm
    ⟨fun _ hw ↦ uhpCayley_uhpInvCayley hp hw, fun _ hz ↦ uhpInvCayley_uhpCayley hp hz⟩

/-- `uhpCayley p` is complex-differentiable on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_uhpCayley {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    DifferentiableOn ℂ (uhpCayley p) (ball (0 : ℂ) 1) := by
  have hp_norm := mem_sphere_zero_iff_norm.mp hp
  exact (((differentiableOn_const p |>.add differentiableOn_id).const_mul I).div
    (differentiableOn_const p |>.sub differentiableOn_id) fun _ hu h0 ↦
      (mem_ball_zero_iff.mp hu).ne (by rw [← sub_eq_zero.mp h0, hp_norm]))

/-- `uhpInvCayley p` is complex-differentiable on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_uhpInvCayley (p : ℂ) :
    DifferentiableOn ℂ (uhpInvCayley p) upperHalfPlaneSet :=
  (((differentiableOn_id.sub (differentiableOn_const I)).const_mul p).div
    (differentiableOn_id.add (differentiableOn_const I)) fun _ hu ↦
      TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hu))

/-- Conjugation by `uhpCayley p` sends a holomorphic self-map `g` of `ball (0 : ℂ) 1` with
boundary Denjoy–Wolff point `p ∈ sphere 0 1` to a holomorphic self-map of
`UpperHalfPlane.upperHalfPlaneSet` whose iterates
escape to `cobounded ℂ`. -/
theorem tendsto_cobounded_uhp_conj {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p)) :
    let h := fun w ↦ uhpCayley p (g (uhpInvCayley p w))
    DifferentiableOn ℂ h upperHalfPlaneSet ∧ MapsTo h upperHalfPlaneSet upperHalfPlaneSet ∧
      ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ) := by
  intro h
  have hmaps_c := (bijOn_uhpCayley hp).mapsTo
  have hmaps_i := (bijOn_uhpInvCayley hp).mapsTo
  have hh : DifferentiableOn ℂ h upperHalfPlaneSet :=
    (differentiableOn_uhpCayley hp).comp (hg.comp (differentiableOn_uhpInvCayley p) hmaps_i)
      (hmaps.comp hmaps_i)
  have hm : MapsTo h upperHalfPlaneSet upperHalfPlaneSet := hmaps_c.comp (hmaps.comp hmaps_i)
  have hit : ∀ (n : ℕ) (w : ℂ), w ∈ upperHalfPlaneSet → h^[n] w = uhpCayley p (g^[n]
    (uhpInvCayley p w)) := by
    intro n; induction n with
    | zero => intro w hw; simp [uhpCayley_uhpInvCayley hp hw]
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih w hw]
      change uhpCayley p (g (uhpInvCayley p (uhpCayley p (g^[n] (uhpInvCayley p w))))) = _
      rw [uhpInvCayley_uhpCayley hp (hmaps.iterate n (hmaps_i hw))]
  refine ⟨hh, hm, fun w hw ↦ ?_⟩
  have hrot_tend : Tendsto (fun n : ℕ ↦ starRingEnd ℂ p * g^[n] (uhpInvCayley p w))
      atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : starRingEnd ℂ p * p = 1 := by
        rw [mul_comm]; exact mul_conj_eq_one_of_mem_sphere hp
      simpa [h1] using
        (tendsto_const_nhds (x := starRingEnd ℂ p)).mul (hconv (uhpInvCayley p w) (hmaps_i hw))
    · refine Eventually.of_forall fun n heq ↦ ?_
      have hnorm : ‖starRingEnd ℂ p * g^[n] (uhpInvCayley p w)‖ < 1 := by
        rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hp, one_mul]
        exact mem_ball_zero_iff.mp (hmaps.iterate n (hmaps_i hw))
      rw [heq, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
  have hcay_tend := TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp hrot_tend
  refine hcay_tend.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← uhpCayley_eq_rot hp, hit n w hw]

/-- `uhpInvCayley p` transports a fundamental set `V` for the Cayley conjugate in
`UpperHalfPlane.upperHalfPlaneSet` to a
fundamental set for `g` in `ball (0 : ℂ) 1`. -/
theorem isFundamentalSet_uhp_to_ball {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) {V : Set ℂ}
    (hV : IsFundamentalSet (fun w ↦ uhpCayley p (g (uhpInvCayley p w))) upperHalfPlaneSet V) :
    IsFundamentalSet g (ball (0 : ℂ) 1) (uhpInvCayley p '' V) := by
  let h := fun w ↦ uhpCayley p (g (uhpInvCayley p w))
  have hVo := hV.isAbsorbingDomain.isOpen
  have hVsub := hV.isAbsorbingDomain.subset
  have hVmaps := hV.isAbsorbingDomain.mapsTo
  have hi_diff := (differentiableOn_uhpInvCayley p).mono hVsub
  have hi_inj := (bijOn_uhpInvCayley hp).injOn.mono hVsub
  have hopen : IsOpen (uhpInvCayley p '' V) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo hi_diff hi_inj
  have hconn : IsConnected (uhpInvCayley p '' V) :=
    hV.isAbsorbingDomain.isConnected.image _ hi_diff.continuousOn
  have hsc : IsSimplyConnected (uhpInvCayley p '' V) :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hVo hV.isSimplyConnected
      hi_diff hi_inj
  have hsub : uhpInvCayley p '' V ⊆ ball (0 : ℂ) 1 :=
    (Set.image_mono hVsub).trans (bijOn_uhpInvCayley hp).mapsTo.image_subset
  have hm : MapsTo g (uhpInvCayley p '' V) (uhpInvCayley p '' V) := by
    rintro _ ⟨w, hw, rfl⟩
    have hgw : g (uhpInvCayley p w) = uhpInvCayley p (h w) :=
      (uhpInvCayley_uhpCayley hp (hmaps ((bijOn_uhpInvCayley hp).mapsTo (hVsub hw)))).symm
    rw [hgw]
    exact mem_image_of_mem _ (hVmaps hw)
  have hinj : InjOn g (uhpInvCayley p '' V) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
    have heq' : h w₁ = h w₂ := congrArg (uhpCayley p) heq
    rw [hV.injOn hw₁ hw₂ heq']
  have habs : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
      ∃ n : ℕ, MapsTo (g^[n]) K (uhpInvCayley p '' V) := fun K hKc hKsub ↦ by
    have hKc' : IsCompact (uhpCayley p '' K) :=
      hKc.image_of_continuousOn ((differentiableOn_uhpCayley hp).continuousOn.mono hKsub)
    have hKsub' : uhpCayley p '' K ⊆ upperHalfPlaneSet :=
      (Set.image_mono hKsub).trans (bijOn_uhpCayley hp).mapsTo.image_subset
    obtain ⟨n, hn⟩ := hV.isAbsorbingDomain.exists_iterate_mapsTo hKc' hKsub'
    refine ⟨n, fun z hz ↦ ?_⟩
    have hconj_n : ∀ m : ℕ, ∀ u ∈ ball (0 : ℂ) 1,
        h^[m] (uhpCayley p u) = uhpCayley p (g^[m] u) := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro u hu
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm u hu]
        dsimp only [h]
        rw [uhpInvCayley_uhpCayley hp (hmaps.iterate m hu)]
    have hw_mem := hn (mem_image_of_mem (uhpCayley p) hz)
    rw [hconj_n n z (hKsub hz)] at hw_mem
    exact ⟨uhpCayley p (g^[n] z), hw_mem,
      uhpInvCayley_uhpCayley hp (hmaps.iterate n (hKsub hz))⟩
  rw [isFundamentalSet_iff, isAbsorbingDomain_iff]
  exact ⟨⟨hopen, hconn, hsub, hm, habs⟩, hsc, hinj⟩

/-! ### Section 2: Hurwitz Local Injectivity Under Locally Uniform Convergence -/

/-- Composing a locally uniformly convergent sequence of holomorphic maps `F (ψ k)` with a
convergent sequence `x k → x₀` inside the open domain `Ω` converges to `F_lim x₀`. -/
theorem tendsto_comp_of_tendstoLocallyUniformlyOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} {F_lim : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F F_lim atTop Ω)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {x : ℕ → ℂ} {x₀ : ℂ} (hx₀ : x₀ ∈ Ω)
    (hx_lim : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ F (ψ k) (x k)) atTop (𝓝 (F_lim x₀)) := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hcl : closedBall x₀ (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  have hu : TendstoUniformlyOn F F_lim atTop (closedBall x₀ (r / 2)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall x₀ (r / 2))).mp (hconv.mono hcl)
  have hlim_diff : DifferentiableOn ℂ F_lim Ω :=
    hconv.differentiableOn (Eventually.of_forall hF) hΩ
  have hcont : ContinuousAt F_lim x₀ :=
    (hlim_diff.differentiableAt (hΩ.mem_nhds hx₀)).continuousAt
  have hFx : Tendsto (fun k ↦ F_lim (x k)) atTop (𝓝 (F_lim x₀)) :=
    hcont.tendsto.comp hx_lim
  rw [Metric.tendsto_nhds] at hFx ⊢
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hx_lim (closedBall_mem_nhds x₀ (half_pos hr)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)))
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.mp (hFx (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨max k₁ (max N₂ k₃), fun k hk ↦ ?_⟩
  have h1 := hN₂ k (le_trans (le_max_left N₂ k₃) (le_of_max_le_right hk)) (x k)
    (hk₁ k (le_of_max_le_left hk))
  have h2 := hk₃ k (le_trans (le_max_right N₂ k₃) (le_of_max_le_right hk))
  rw [dist_comm] at h1
  exact (dist_triangle _ _ _).trans_lt (by linarith)

private lemma false_of_same_limit_of_tendstoLocallyUniformlyOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} {F_lim : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F F_lim atTop Ω) (hinj_lim : InjOn F_lim Ω)
    {φ ψ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hψ_mono : StrictMono ψ) {x y : ℕ → ℂ} {x₀ : ℂ}
    (hx₀ : x₀ ∈ Ω) (hne : ∀ k, x k ≠ y k) (heq : ∀ k, F (φ k) (x k) = F (φ k) (y k))
    (hx_conv : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 x₀))
    (hy_conv : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 x₀)) : False := by
  have hlim_diff : DifferentiableOn ℂ F_lim Ω :=
    hconv.differentiableOn (Eventually.of_forall hF) hΩ
  have hc_x : Tendsto (fun k ↦ F (φ (ψ k)) (x (ψ k))) atTop (𝓝 (F_lim x₀)) :=
    tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hF hconv (hφ_mono.comp hψ_mono) hx₀ hx_conv
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hcl_sub : closedBall x₀ (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  let g₀ : ℂ → ℂ := fun w ↦ F_lim w - F_lim x₀
  let G : ℕ → ℂ → ℂ := fun k w ↦ F (φ (ψ k)) w - F (φ (ψ k)) (x (ψ k))
  have hg₀_an : AnalyticOnNhd ℂ g₀ (closedBall x₀ (r / 2)) :=
    ((hlim_diff.analyticOnNhd hΩ).sub analyticOnNhd_const).mono hcl_sub
  have hG_an : ∀ k, AnalyticOnNhd ℂ (G k) (closedBall x₀ (r / 2)) := fun k ↦
    (((hF (φ (ψ k))).analyticOnNhd hΩ).sub analyticOnNhd_const).mono hcl_sub
  have hG_conv : TendstoUniformlyOn G g₀ atTop (closedBall x₀ (r / 2)) := by
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall x₀ (r / 2))).mp (hconv.mono hcl_sub)
    have hu_sub : TendstoUniformlyOn (fun k w ↦ F (φ (ψ k)) w) F_lim atTop
        (closedBall x₀ (r / 2)) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (hφ_mono.comp hψ_mono).tendsto_atTop.eventually
          (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    have hc_unif : TendstoUniformlyOn (fun k _ ↦ F (φ (ψ k)) (x (ψ k))) (fun _ ↦ F_lim x₀)
        atTop (closedBall x₀ (r / 2)) :=
      hc_x.tendstoUniformlyOn_const _
    exact hu_sub.sub hc_unif
  have hsph_ne : ∀ z ∈ sphere x₀ (r / 2), g₀ z ≠ 0 := fun z hz h0 ↦ by
    have hzx : z ≠ x₀ := ne_of_mem_sphere hz (half_pos hr).ne'
    exact hzx (hinj_lim (hcl_sub (sphere_subset_closedBall hz)) hx₀ (sub_eq_zero.mp h0))
  have hcount_g₀ : (∑ᶠ z ∈ ball x₀ (r / 2), analyticOrderNatAt g₀ z) = 1 := by
    have hd_ne : deriv g₀ x₀ ≠ 0 := by
      simpa [g₀, deriv_sub_const] using TauCeti.deriv_ne_zero_of_injOn hlim_diff hΩ hinj_lim hx₀
    have hord_x₀ : analyticOrderNatAt g₀ x₀ = 1 := by
      have h1 := (hg₀_an x₀ (mem_closedBall_self (half_pos hr).le))
        |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [g₀]) hd_ne
      simp [analyticOrderNatAt, h1]
    have heq_single : (∑ᶠ z ∈ ball x₀ (r / 2), analyticOrderNatAt g₀ z) =
        analyticOrderNatAt g₀ x₀ := by
      let a₀ : ℂ := x₀ + ((r / 2 : ℝ) : ℂ)
      have ha₀_sph : a₀ ∈ sphere x₀ (r / 2) := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_real,
          Real.norm_of_nonneg (half_pos hr).le]
      obtain ⟨S, hS_mem, hS_sum⟩ := hg₀_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        (sphere_subset_closedBall ha₀_sph) (hsph_ne a₀ ha₀_sph)
      have hS_eq : S = {x₀} := by
        ext z
        simp only [hS_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hz, hgz⟩ ↦
            hinj_lim (hcl_sub (ball_subset_closedBall hz)) hx₀ (sub_eq_zero.mp hgz),
          by rintro rfl; exact ⟨mem_ball_self (half_pos hr), by simp [g₀]⟩⟩
      rw [hS_sum, hS_eq, Finset.sum_singleton]
    rw [heq_single, hord_x₀]
  have hev_eq := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg₀_an
    (Eventually.of_forall hG_an) (hG_conv.mono sphere_subset_closedBall) hsph_ne
  have hsph_ne_Gk : ∀ᶠ k in atTop, ∃ a ∈ closedBall x₀ (r / 2), G k a ≠ 0 := by
    let a₀ : ℂ := x₀ + ((r / 2 : ℝ) : ℂ)
    have ha₀_sph : a₀ ∈ sphere x₀ (r / 2) := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
    have ha₀_ne : g₀ a₀ ≠ 0 := hsph_ne a₀ ha₀_sph
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hG_conv (‖g₀ a₀‖ / 2)
        (half_pos (norm_pos_iff.mpr ha₀_ne)))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    refine ⟨a₀, sphere_subset_closedBall ha₀_sph, fun h0 ↦ ?_⟩
    have hd := hN k hk a₀ (sphere_subset_closedBall ha₀_sph)
    rw [h0, dist_comm, dist_zero_left] at hd
    linarith [norm_pos_iff.mpr ha₀_ne]
  have hev_in : ∀ᶠ k in atTop, x (ψ k) ∈ ball x₀ (r / 2) ∧ y (ψ k) ∈ ball x₀ (r / 2) :=
    (hx_conv.eventually (ball_mem_nhds x₀ (half_pos hr))).and
      (hy_conv.eventually (ball_mem_nhds x₀ (half_pos hr)))
  obtain ⟨k, heq_cnt, ⟨a, ha_cl, hGka⟩, hx_in, hy_in⟩ :=
    (hev_eq.and (hsph_ne_Gk.and hev_in)).exists
  obtain ⟨S, hS_mem, hS_sum⟩ := (hG_an k).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    ha_cl hGka
  have hGx_zero : G k (x (ψ k)) = 0 := by simp [G]
  have hGy_zero : G k (y (ψ k)) = 0 := by simp [G, heq (ψ k)]
  have hxS : x (ψ k) ∈ S := (hS_mem _).mpr ⟨hx_in, hGx_zero⟩
  have hyS : y (ψ k) ∈ S := (hS_mem _).mpr ⟨hy_in, hGy_zero⟩
  have hord_pos : ∀ z ∈ ball x₀ (r / 2), G k z = 0 → 1 ≤ analyticOrderNatAt (G k) z := by
    intro z hz hGz
    have htop : analyticOrderAt (G k) z ≠ ⊤ := by
      have hpc := (convex_closedBall x₀ (r / 2)).isPreconnected
      have hne_a := ((hG_an k) a ha_cl).analyticOrderAt_eq_zero.2 hGka
      exact (hG_an k).analyticOrderAt_ne_top_of_isPreconnected hpc ha_cl
        (ball_subset_closedBall hz) (by simp [hne_a])
    have hne0 : analyticOrderAt (G k) z ≠ 0 := by
      simpa [((hG_an k) z (ball_subset_closedBall hz)).analyticOrderAt_eq_zero] using hGz
    have hle : 1 ≤ analyticOrderAt (G k) z := by
      cases h : analyticOrderAt (G k) z with
      | top => exact absurd h htop
      | coe n =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact absurd h hne0
        · exact_mod_cast hn
    cases h : analyticOrderAt (G k) z with
    | top => exact absurd h htop
    | coe n =>
      simp only [analyticOrderNatAt, h, ENat.toNat_natCast]
      exact_mod_cast (h ▸ hle)
  have hsub_pair : ({x (ψ k), y (ψ k)} : Finset ℂ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h2 : 2 ≤ ∑ z ∈ S, analyticOrderNatAt (G k) z := by
    calc 2 = 1 + 1 := rfl
      _ ≤ analyticOrderNatAt (G k) (x (ψ k)) + analyticOrderNatAt (G k) (y (ψ k)) :=
          add_le_add (hord_pos _ hx_in hGx_zero) (hord_pos _ hy_in hGy_zero)
      _ = ∑ z ∈ ({x (ψ k), y (ψ k)} : Finset ℂ), analyticOrderNatAt (G k) z := by
          rw [Finset.sum_pair (hne (ψ k))]
      _ ≤ ∑ z ∈ S, analyticOrderNatAt (G k) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pair fun _ _ _ ↦ Nat.zero_le _
  rw [← hS_sum, heq_cnt, hcount_g₀] at h2
  omega

/-- If holomorphic maps `F n` on an open set `Ω` converge locally uniformly to a holomorphic
injection `F_lim` on `Ω`, then on every compact subset `K ⊆ Ω`, `F n` is eventually injective. -/
theorem eventually_injOn_of_tendstoLocallyUniformlyOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} {F_lim : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F F_lim atTop Ω) (hinj_lim : InjOn F_lim Ω)
    {K : Set ℂ} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ᶠ n in atTop, InjOn (F n) K := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ InjOn (F n) K := not_eventually.mp hnot
  obtain ⟨φ, hφ_mono, hφ_not⟩ := extraction_of_frequently_atTop hfreq
  have hxy : ∀ k : ℕ, ∃ p : ℂ × ℂ, p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧
      F (φ k) p.1 = F (φ k) p.2 := fun k ↦ by
    have hkn := hφ_not k
    dsimp only [InjOn] at hkn
    push Not at hkn
    obtain ⟨x, hx, y, hy, heq, hne⟩ := hkn
    exact ⟨(x, y), hx, hy, hne, heq⟩
  choose p hp using hxy
  let x : ℕ → ℂ := fun k ↦ (p k).1
  let y : ℕ → ℂ := fun k ↦ (p k).2
  have hne : ∀ k, x k ≠ y k := fun k ↦ (hp k).2.2.1
  have heq : ∀ k, F (φ k) (x k) = F (φ k) (y k) := fun k ↦ (hp k).2.2.2
  obtain ⟨⟨x₀, y₀⟩, hmem₀, ψ, hψ_mono, hψ_conv⟩ :=
    (hKc.prod hKc).tendsto_subseq fun k ↦ mem_prod.mpr ⟨(hp k).1, (hp k).2.1⟩
  have hx₀ : x₀ ∈ K := hmem₀.1
  have hy₀ : y₀ ∈ K := hmem₀.2
  have hx_conv : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 x₀) :=
    (continuous_fst.tendsto _).comp hψ_conv
  have hy_conv : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 y₀) :=
    (continuous_snd.tendsto _).comp hψ_conv
  by_cases hxy0 : x₀ = y₀
  · exact false_of_same_limit_of_tendstoLocallyUniformlyOn hΩ hF hconv hinj_lim hφ_mono hψ_mono
      (hKΩ hx₀) hne heq hx_conv (hxy0 ▸ hy_conv)
  · have hc_x : Tendsto (fun k ↦ F (φ (ψ k)) (x (ψ k))) atTop (𝓝 (F_lim x₀)) :=
      tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hF hconv (hφ_mono.comp hψ_mono) (hKΩ hx₀) hx_conv
    have hc_y : Tendsto (fun k ↦ F (φ (ψ k)) (y (ψ k))) atTop (𝓝 (F_lim y₀)) :=
      tendsto_comp_of_tendstoLocallyUniformlyOn hΩ hF hconv (hφ_mono.comp hψ_mono) (hKΩ hy₀) hy_conv
    have heq_lim : F_lim x₀ = F_lim y₀ :=
      tendsto_nhds_unique hc_x (hc_y.congr fun k ↦ (heq (ψ k)).symm)
    exact hxy0 (hinj_lim (hKΩ hx₀) (hKΩ hy₀) heq_lim)

/-! ### Section 3: Orbit Rescaling on `ℍ` and Uniform Hyperbolic-Ball Injectivity -/

/-- The open hyperbolic ball `{w ∈ UpperHalfPlane.upperHalfPlaneSet | dist ⟨w, hw⟩ c < R}` in `ℂ`.
-/
def uhpBall (c : ℍ) (R : ℝ) : Set ℂ :=
  {w : ℂ | ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c < R}

/-- Definitional unfolding of `Complex.uhpBall`. -/
theorem uhpBall_def (c : ℍ) (R : ℝ) :
    uhpBall c R = {w : ℂ | ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c < R} := by rfl

/-- The closed hyperbolic ball `{w ∈ UpperHalfPlane.upperHalfPlaneSet | dist ⟨w, hw⟩ c ≤ R}` in `ℂ`.
-/
def uhpClosedBall (c : ℍ) (R : ℝ) : Set ℂ :=
  {w : ℂ | ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c ≤ R}

/-- Definitional unfolding of `Complex.uhpClosedBall`. -/
theorem uhpClosedBall_def (c : ℍ) (R : ℝ) :
    uhpClosedBall c R = {w : ℂ | ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c ≤ R} := by rfl

@[simp, grind =]
theorem mem_uhpBall_iff {c : ℍ} {R : ℝ} {w : ℂ} :
    w ∈ uhpBall c R ↔ ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c < R := Iff.rfl

@[simp, grind =]
theorem mem_uhpClosedBall_iff {c : ℍ} {R : ℝ} {w : ℂ} :
    w ∈ uhpClosedBall c R ↔ ∃ hw : 0 < w.im, dist (⟨w, hw⟩ : ℍ) c ≤ R := Iff.rfl

/-- Every open hyperbolic ball in `ℍ` is contained in its closed hyperbolic ball. -/
theorem uhpBall_subset_uhpClosedBall (c : ℍ) (R : ℝ) : uhpBall c R ⊆ uhpClosedBall c R :=
  fun _ ⟨hw, hd⟩ ↦ ⟨hw, hd.le⟩

/-- Every open hyperbolic ball `uhpBall c R` is a subset of `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpBall_subset_upperHalfPlaneSet (c : ℍ) (R : ℝ) : uhpBall c R ⊆ upperHalfPlaneSet :=
  fun _ ⟨hw, _⟩ ↦ hw

/-- Every closed hyperbolic ball `uhpClosedBall c R` is a subset of
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpClosedBall_subset_upperHalfPlaneSet (c : ℍ) (R : ℝ) : uhpClosedBall c R ⊆
    upperHalfPlaneSet :=
  fun _ ⟨hw, _⟩ ↦ hw

/-- Euclidean-ball description of the open hyperbolic ball `uhpBall c R`. -/
theorem uhpBall_eq_ball (c : ℍ) (R : ℝ) :
    uhpBall c R = ball (c.center R : ℂ) (c.im * Real.sinh R) := by
  have himg : ((↑) : ℍ → ℂ) '' ball c R = uhpBall c R := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.im_pos, hz⟩
    · rintro ⟨hw, hd⟩; exact ⟨⟨w, hw⟩, hd, rfl⟩
  rw [← himg, UpperHalfPlane.image_coe_ball]

/-- Euclidean closed-ball description of `uhpClosedBall c R`. -/
theorem uhpClosedBall_eq_closedBall (c : ℍ) (R : ℝ) :
    uhpClosedBall c R = closedBall (c.center R : ℂ) (c.im * Real.sinh R) := by
  have himg : ((↑) : ℍ → ℂ) '' closedBall c R = uhpClosedBall c R := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.im_pos, hz⟩
    · rintro ⟨hw, hd⟩; exact ⟨⟨w, hw⟩, hd, rfl⟩
  rw [← himg, UpperHalfPlane.image_coe_closedBall]

/-- `uhpBall c R` is open in `ℂ`. -/
theorem isOpen_uhpBall (c : ℍ) (R : ℝ) : IsOpen (uhpBall c R) := by
  rw [uhpBall_eq_ball]; exact isOpen_ball

/-- `uhpBall c R` is connected for `0 < R`. -/
theorem isConnected_uhpBall (c : ℍ) {R : ℝ} (hR : 0 < R) : IsConnected (uhpBall c R) := by
  rw [uhpBall_eq_ball]
  exact (convex_ball _ _).isConnected
    ⟨c, (uhpBall_eq_ball c R) ▸ ⟨c.im_pos, by simpa using hR⟩⟩

/-- `uhpClosedBall c R` is compact in `ℂ`. -/
theorem isCompact_uhpClosedBall (c : ℍ) (R : ℝ) : IsCompact (uhpClosedBall c R) := by
  rw [uhpClosedBall_eq_closedBall]; exact isCompact_closedBall _ _

/-- Schwarz–Pick contraction in the hyperbolic metric on `ℍ` for holomorphic self-maps of
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem dist_uhp_map_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (u v : ℍ) :
    dist (⟨f u, (hmaps (u.im_pos))⟩ : ℍ)
      ⟨f v, (hmaps (v.im_pos))⟩ ≤ dist u v :=
  Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hf hmaps u v

/-- Every iterate `h^[n]` of a holomorphic self-map `h` of `UpperHalfPlane.upperHalfPlaneSet` is
complex-differentiable on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem iterate_differentiableOn_upperHalfPlaneSet {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) : ∀ n : ℕ, DifferentiableOn ℂ
      (h^[n]) upperHalfPlaneSet
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hh.comp (iterate_differentiableOn_upperHalfPlaneSet hh hmaps n) (hmaps.iterate n)

/-- Every compact subset `K ⊆ UpperHalfPlane.upperHalfPlaneSet` lies inside `uhpClosedBall
UpperHalfPlane.I R₀` for some
nonnegative radius `R₀`. -/
theorem exists_uhpClosedBall_I_superset {K : Set ℂ} (hKc : IsCompact K)
    (hKsub : K ⊆ upperHalfPlaneSet) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ K ⊆ uhpClosedBall UpperHalfPlane.I R₀ := by
  let K_H : Set ℍ := UpperHalfPlane.coe ⁻¹' K
  have hK_H_comp : IsCompact K_H := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have himg : UpperHalfPlane.coe '' K_H = K := by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hw; exact ⟨⟨w, (hKsub hw)⟩, hw, rfl⟩
    rwa [himg]
  obtain ⟨R, hR⟩ := hK_H_comp.isBounded.subset_closedBall (UpperHalfPlane.I : ℍ)
  refine ⟨max R 0, le_max_right R 0, fun w hw ↦ ?_⟩
  exact mem_uhpClosedBall_iff.mpr
    ⟨(hKsub hw), (mem_closedBall.mp (hR hw)).trans (le_max_left R 0)⟩

/-- Orbit point `h^[n] I` in `ℍ`. -/
noncomputable def uhpOrbitPt (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) : ℍ :=
  ⟨h^[n] I, (hmaps.iterate n (by simp [upperHalfPlaneSet]))⟩

/-- Definitional unfolding of `Complex.uhpOrbitPt`. -/
theorem uhpOrbitPt_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    uhpOrbitPt h hmaps n =
      ⟨h^[n] I, (hmaps.iterate n (by simp [upperHalfPlaneSet]))⟩ := by rfl

@[simp]
theorem uhpOrbitPt_coe (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    (uhpOrbitPt h hmaps n : ℂ) = h^[n] I := by rfl

@[simp]
theorem uhpOrbitPt_zero (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) :
    uhpOrbitPt h hmaps 0 = UpperHalfPlane.I := UpperHalfPlane.ext rfl

/-- Hyperbolic step length `dist (h^[n+1] I) (h^[n] I)` in `ℍ`. -/
noncomputable def uhpOrbitStep (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) : ℝ :=
  dist (uhpOrbitPt h hmaps (n + 1)) (uhpOrbitPt h hmaps n)

/-- Definitional unfolding of `Complex.uhpOrbitStep`. -/
theorem uhpOrbitStep_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    uhpOrbitStep h hmaps n = dist (uhpOrbitPt h hmaps (n + 1)) (uhpOrbitPt h hmaps n) := by rfl

/-- Every hyperbolic orbit step `uhpOrbitStep h hmaps n` is strictly positive when orbits of `h`
tend to `cobounded ℂ`. -/
theorem uhpOrbitStep_pos {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ)) (n : ℕ) :
    0 < uhpOrbitStep h hmaps n := by
  refine dist_pos.mpr fun heq ↦ ?_
  have hfix : h (uhpOrbitPt h hmaps n : ℂ) = (uhpOrbitPt h hmaps n : ℂ) := by
    have := congrArg (fun u : ℍ ↦ (u : ℂ)) heq
    simpa [uhpOrbitPt, Function.iterate_succ_apply'] using this
  have hbd : Tendsto (fun m : ℕ ↦ h^[m] (uhpOrbitPt h hmaps n : ℂ)) atTop (cobounded ℂ) :=
    hinf _ ((uhpOrbitPt h hmaps n).im_pos)
  have hconst := hbd.congr (fun m ↦ Function.IsFixedPt.iterate hfix m)
  exact absurd (hconst (isBounded_def.mp (isBounded_singleton (x := (uhpOrbitPt h hmaps n : ℂ)))))
    (by simp)

/-- Hyperbolic orbit step lengths `uhpOrbitStep h hmaps n` are nonincreasing in `n`. -/
theorem uhpOrbitStep_antitone {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) : Antitone (uhpOrbitStep h hmaps) :=
  antitone_nat_of_succ_le fun n ↦ by
    have hsp := dist_uhp_map_le hh hmaps (uhpOrbitPt h hmaps (n + 1)) (uhpOrbitPt h hmaps n)
    have e1 : (⟨h (uhpOrbitPt h hmaps (n + 1)),
        (hmaps ((uhpOrbitPt h hmaps (n + 1)).im_pos))⟩ : ℍ) =
        uhpOrbitPt h hmaps (n + 2) :=
      UpperHalfPlane.ext (Function.iterate_succ_apply' h (n + 1) I).symm
    have e2 : (⟨h (uhpOrbitPt h hmaps n),
        (hmaps ((uhpOrbitPt h hmaps n).im_pos))⟩ : ℍ) =
        uhpOrbitPt h hmaps (n + 1) :=
      UpperHalfPlane.ext (Function.iterate_succ_apply' h n I).symm
    rwa [e1, e2] at hsp

/-- Asymptotic hyperbolic step `inf_n d_n ≥ 0`. -/
noncomputable def uhpOrbitInfStep (h : ℂ → ℂ)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) : ℝ :=
  ⨅ n : ℕ, uhpOrbitStep h hmaps n

/-- Definitional unfolding of `Complex.uhpOrbitInfStep`. -/
theorem uhpOrbitInfStep_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) :
    uhpOrbitInfStep h hmaps = ⨅ n : ℕ, uhpOrbitStep h hmaps n := by rfl

/-- `uhpOrbitInfStep h hmaps` is nonnegative. -/
theorem uhpOrbitInfStep_nonneg {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) :
    0 ≤ uhpOrbitInfStep h hmaps :=
  le_ciInf fun _ ↦ dist_nonneg

/-- `uhpOrbitStep h hmaps n` converges to `uhpOrbitInfStep h hmaps` as `n → ∞`. -/
theorem tendsto_uhpOrbitStep {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) :
    Tendsto (uhpOrbitStep h hmaps) atTop (𝓝 (uhpOrbitInfStep h hmaps)) :=
  tendsto_atTop_ciInf (uhpOrbitStep_antitone hh hmaps) ⟨0, fun _ ⟨_, hn⟩ ↦ hn ▸ dist_nonneg⟩

/-- Hyperbolic distance between orbit points `uhpOrbitPt h hmaps m` and `uhpOrbitPt h hmaps n` is
bounded by `(m - n) * uhpOrbitStep h hmaps 0`. -/
theorem dist_uhpOrbitPt_le {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) {n m : ℕ} (hnm : n ≤ m) :
    dist (uhpOrbitPt h hmaps m) (uhpOrbitPt h hmaps n) ≤
      ((m - n : ℕ) : ℝ) * uhpOrbitStep h hmaps 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have htri := dist_triangle (uhpOrbitPt h hmaps (n + (k + 1)))
      (uhpOrbitPt h hmaps (n + k)) (uhpOrbitPt h hmaps n)
    have hstep : dist (uhpOrbitPt h hmaps (n + (k + 1))) (uhpOrbitPt h hmaps (n + k)) ≤
        uhpOrbitStep h hmaps 0 := by
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact uhpOrbitStep_antitone hh hmaps (Nat.zero_le (n + k))
    have hih := ih (n.le_add_right k)
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Any point of `uhpBall (uhpOrbitPt h hmaps a₁) R₁` lies in `uhpBall (uhpOrbitPt h hmaps a₂) R₂`
whenever `|(a₁ : ℝ) - a₂| ≤ B` and `R₁ + B * uhpOrbitStep h hmaps 0 ≤ R₂`. -/
theorem mem_uhpBall_orbitPt_of_index_diff_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) {a₁ a₂ : ℕ} {x : ℂ} {R₁ R₂ B : ℝ}
    (hx : x ∈ uhpBall (uhpOrbitPt h hmaps a₁) R₁)
    (hdiff : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ B)
    (hR : R₁ + B * uhpOrbitStep h hmaps 0 ≤ R₂) :
    x ∈ uhpBall (uhpOrbitPt h hmaps a₂) R₂ := by
  obtain ⟨hx_im, hx_d⟩ := mem_uhpBall_iff.mp hx
  refine mem_uhpBall_iff.mpr ⟨hx_im, ?_⟩
  have hd0_nn : 0 ≤ uhpOrbitStep h hmaps 0 := dist_nonneg
  have horb : dist (uhpOrbitPt h hmaps a₁) (uhpOrbitPt h hmaps a₂) ≤
      B * uhpOrbitStep h hmaps 0 := by
    rcases le_total a₁ a₂ with hle | hle
    · rw [dist_comm]
      have hd := dist_uhpOrbitPt_le hh hmaps hle
      have hsub : ((a₂ - a₁ : ℕ) : ℝ) = |(a₁ : ℝ) - (a₂ : ℝ)| := by
        rw [Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), neg_sub]
      rw [hsub] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hdiff hd0_nn)
    · have hd := dist_uhpOrbitPt_le hh hmaps hle
      have hsub : ((a₁ - a₂ : ℕ) : ℝ) = |(a₁ : ℝ) - (a₂ : ℝ)| := by
        rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      rw [hsub] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hdiff hd0_nn)
  have htri := dist_triangle (⟨x, hx_im⟩ : ℍ) (uhpOrbitPt h hmaps a₁) (uhpOrbitPt h hmaps a₂)
  linarith

/-- One-step hyperbolic ball invariance: `h` maps `uhpBall (uhpOrbitPt h hmaps m) R` into
`uhpBall (uhpOrbitPt h hmaps (m + 1)) R`. -/
theorem mapsTo_uhpBall_h {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (m : ℕ) (R : ℝ) :
    MapsTo h (uhpBall (uhpOrbitPt h hmaps m) R) (uhpBall (uhpOrbitPt h hmaps (m + 1)) R) := by
  intro z hz
  obtain ⟨hz_im, hz_d⟩ := mem_uhpBall_iff.mp hz
  refine mem_uhpBall_iff.mpr ⟨(hmaps (hz_im)), ?_⟩
  have hsp := dist_uhp_map_le hh hmaps ⟨z, hz_im⟩ (uhpOrbitPt h hmaps m)
  have hm1 : (⟨h (uhpOrbitPt h hmaps m),
      (hmaps ((uhpOrbitPt h hmaps m).im_pos))⟩ : ℍ) =
      uhpOrbitPt h hmaps (m + 1) :=
    UpperHalfPlane.ext (Function.iterate_succ_apply' h m I).symm
  rw [hm1] at hsp
  exact hsp.trans_lt hz_d

/-- Multi-step hyperbolic ball invariance: `h^[k]` maps `uhpBall (uhpOrbitPt h hmaps m) R` into
`uhpBall (uhpOrbitPt h hmaps (m + k)) R`. -/
theorem mapsTo_uhpBall_iterate_h {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (m k : ℕ) (R : ℝ) :
    MapsTo (h^[k]) (uhpBall (uhpOrbitPt h hmaps m) R) (uhpBall (uhpOrbitPt h hmaps (m + k)) R) := by
  induction k with
  | zero => simpa using mapsTo_id _
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', show m + (k + 1) = (m + k) + 1 by omega]
    exact mapsTo_uhpBall_h hh hmaps (m + k) R (ih hz)

/-- Affine normalization `M_n(ζ) = w_n.re + w_n.im * ζ` sending `I` to `w_n`. -/
noncomputable def uhpOrbitAffine (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (ζ : ℂ) : ℂ :=
  ((uhpOrbitPt h hmaps n).re : ℂ) + ((uhpOrbitPt h hmaps n).im : ℂ) * ζ

/-- Definitional unfolding of `Complex.uhpOrbitAffine`. -/
theorem uhpOrbitAffine_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (ζ : ℂ) :
    uhpOrbitAffine h hmaps n ζ =
      ((uhpOrbitPt h hmaps n).re : ℂ) + ((uhpOrbitPt h hmaps n).im : ℂ) * ζ := by rfl

/-- Inverse affine normalization `(w - w_n.re) / w_n.im` sending `w_n` to `I`. -/
noncomputable def uhpOrbitAffineInv (h : ℂ → ℂ)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ)
    (w : ℂ) : ℂ :=
  (w - ((uhpOrbitPt h hmaps n).re : ℂ)) / ((uhpOrbitPt h hmaps n).im : ℂ)

/-- Definitional unfolding of `Complex.uhpOrbitAffineInv`. -/
theorem uhpOrbitAffineInv_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (w : ℂ) :
    uhpOrbitAffineInv h hmaps n w =
      (w - ((uhpOrbitPt h hmaps n).re : ℂ)) / ((uhpOrbitPt h hmaps n).im : ℂ) := by rfl

/-- Orbit-rescaled holomorphic map `Φ_n = M_n⁻¹ ∘ h ∘ M_n` on `UpperHalfPlane.upperHalfPlaneSet`. -/
noncomputable def uhpRescaled (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (ζ : ℂ) : ℂ :=
  uhpOrbitAffineInv h hmaps n (h (uhpOrbitAffine h hmaps n ζ))

/-- Definitional unfolding of `Complex.uhpRescaled`. -/
theorem uhpRescaled_def (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ)
    (ζ : ℂ) :
    uhpRescaled h hmaps n ζ = uhpOrbitAffineInv h hmaps n (h (uhpOrbitAffine h hmaps n ζ)) := by rfl

/-- `uhpOrbitAffine h hmaps n` maps `I` to the orbit point `uhpOrbitPt h hmaps n`. -/
theorem uhpOrbitAffine_apply_I {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    uhpOrbitAffine h hmaps n I = (uhpOrbitPt h hmaps n : ℂ) := by
  dsimp only [uhpOrbitAffine]
  exact Complex.re_add_im (uhpOrbitPt h hmaps n : ℂ)

/-- Left-inverse identity for `uhpOrbitAffineInv` and `uhpOrbitAffine`. -/
theorem uhpOrbitAffineInv_uhpOrbitAffine {h : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ)
    (ζ : ℂ) :
    uhpOrbitAffineInv h hmaps n (uhpOrbitAffine h hmaps n ζ) = ζ := by
  have him : ((uhpOrbitPt h hmaps n).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uhpOrbitPt h hmaps n).im_pos.ne'
  dsimp only [uhpOrbitAffineInv, uhpOrbitAffine]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ him]

/-- Right-inverse identity for `uhpOrbitAffine` and `uhpOrbitAffineInv`. -/
theorem uhpOrbitAffine_uhpOrbitAffineInv {h : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ)
    (w : ℂ) :
    uhpOrbitAffine h hmaps n (uhpOrbitAffineInv h hmaps n w) = w := by
  have him : ((uhpOrbitPt h hmaps n).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uhpOrbitPt h hmaps n).im_pos.ne'
  dsimp only [uhpOrbitAffineInv, uhpOrbitAffine]
  rw [mul_div_cancel₀ _ him, add_sub_cancel]

/-- `uhpOrbitAffine h hmaps n` maps `UpperHalfPlane.upperHalfPlaneSet` into
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem mapsTo_uhpOrbitAffine {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    MapsTo (uhpOrbitAffine h hmaps n) upperHalfPlaneSet upperHalfPlaneSet := fun ζ hζ ↦ by
  simp only [upperHalfPlaneSet, Set.mem_ofPred_eq, uhpOrbitAffine, Complex.add_im,
    Complex.ofReal_im, zero_add,
    Complex.im_ofReal_mul]
  exact mul_pos (uhpOrbitPt h hmaps n).im_pos (hζ)

/-- `uhpOrbitAffineInv h hmaps n` maps `UpperHalfPlane.upperHalfPlaneSet` into
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem mapsTo_uhpOrbitAffineInv {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    MapsTo (uhpOrbitAffineInv h hmaps n) upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
  simp only [upperHalfPlaneSet, Set.mem_ofPred_eq, uhpOrbitAffineInv, Complex.div_ofReal_im,
    Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact div_pos (hw) (uhpOrbitPt h hmaps n).im_pos

/-- `uhpOrbitAffine h hmaps n` is an isometry for the hyperbolic metric on `ℍ`. -/
theorem dist_uhpOrbitAffine {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (u v : ℍ)
    (hu : 0 < (uhpOrbitAffine h hmaps n u).im :=
      (mapsTo_uhpOrbitAffine hmaps n (u.im_pos)))
    (hv : 0 < (uhpOrbitAffine h hmaps n v).im :=
      (mapsTo_uhpOrbitAffine hmaps n (v.im_pos))) :
    dist (⟨uhpOrbitAffine h hmaps n u, hu⟩ : ℍ) ⟨uhpOrbitAffine h hmaps n v, hv⟩ = dist u v := by
  let t : ℝ := (uhpOrbitPt h hmaps n).re
  let a : {x : ℝ // 0 < x} := ⟨(uhpOrbitPt h hmaps n).im, (uhpOrbitPt h hmaps n).im_pos⟩
  have heq : ∀ (z : ℍ) (hz : 0 < (uhpOrbitAffine h hmaps n z).im),
      (⟨uhpOrbitAffine h hmaps n z, hz⟩ : ℍ) = t +ᵥ (a • z) := fun z _ ↦
    UpperHalfPlane.ext <| by
      simp [uhpOrbitAffine, t, a, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul,
        add_comm]
  rw [heq u hu, heq v hv, (UpperHalfPlane.isometry_real_vadd t).dist_eq,
    (UpperHalfPlane.isometry_pos_mul a).dist_eq]

/-- `uhpOrbitAffineInv h hmaps n` is an isometry for the hyperbolic metric on `ℍ`. -/
theorem dist_uhpOrbitAffineInv {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (u v : ℍ)
    (hu : 0 < (uhpOrbitAffineInv h hmaps n u).im :=
      (mapsTo_uhpOrbitAffineInv hmaps n (u.im_pos)))
    (hv : 0 < (uhpOrbitAffineInv h hmaps n v).im :=
      (mapsTo_uhpOrbitAffineInv hmaps n (v.im_pos))) :
    dist (⟨uhpOrbitAffineInv h hmaps n u, hu⟩ : ℍ)
      ⟨uhpOrbitAffineInv h hmaps n v, hv⟩ = dist u v := by
  have h1 : 0 < (uhpOrbitAffine h hmaps n (uhpOrbitAffineInv h hmaps n u)).im := by
    rw [uhpOrbitAffine_uhpOrbitAffineInv]; exact u.im_pos
  have h2 : 0 < (uhpOrbitAffine h hmaps n (uhpOrbitAffineInv h hmaps n v)).im := by
    rw [uhpOrbitAffine_uhpOrbitAffineInv]; exact v.im_pos
  have e1 : (⟨uhpOrbitAffine h hmaps n (uhpOrbitAffineInv h hmaps n u), h1⟩ : ℍ) = u :=
    UpperHalfPlane.ext (uhpOrbitAffine_uhpOrbitAffineInv hmaps n u)
  have e2 : (⟨uhpOrbitAffine h hmaps n (uhpOrbitAffineInv h hmaps n v), h2⟩ : ℍ) = v :=
    UpperHalfPlane.ext (uhpOrbitAffine_uhpOrbitAffineInv hmaps n v)
  rw [← dist_uhpOrbitAffine hmaps n ⟨uhpOrbitAffineInv h hmaps n u, hu⟩
    ⟨uhpOrbitAffineInv h hmaps n v, hv⟩ h1 h2, e1, e2]

/-- `uhpRescaled h hmaps n` is complex-differentiable on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_uhpRescaled {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    DifferentiableOn ℂ (uhpRescaled h hmaps n) upperHalfPlaneSet := by
  have hd_M : Differentiable ℂ (uhpOrbitAffine h hmaps n) :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hd_Minv : Differentiable ℂ (uhpOrbitAffineInv h hmaps n) :=
    (differentiable_id.sub (differentiable_const _)).div_const _
  exact hd_Minv.comp_differentiableOn
    (hh.comp hd_M.differentiableOn (mapsTo_uhpOrbitAffine hmaps n))

/-- `uhpRescaled h hmaps n` maps `UpperHalfPlane.upperHalfPlaneSet` into
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem mapsTo_uhpRescaled {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    MapsTo (uhpRescaled h hmaps n) upperHalfPlaneSet upperHalfPlaneSet := fun _ hζ ↦
  mapsTo_uhpOrbitAffineInv hmaps n (hmaps (mapsTo_uhpOrbitAffine hmaps n hζ))

/-- Every rescaled map `uhpRescaled h hmaps n` satisfies `ζ.im ≤ (uhpRescaled h hmaps n ζ).im`
on `UpperHalfPlane.upperHalfPlaneSet` when orbits escape to `cobounded ℂ`. -/
theorem im_le_uhpRescaled_im {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ upperHalfPlaneSet) :
    ζ.im ≤ (uhpRescaled h hmaps n ζ).im := by
  have hwolff := uhp_im_le_of_tendsto_cobounded hh hmaps hinf (mapsTo_uhpOrbitAffine hmaps n hζ)
  have him_pos := (uhpOrbitPt h hmaps n).im_pos
  have him1 : (uhpOrbitAffine h hmaps n ζ).im = (uhpOrbitPt h hmaps n).im * ζ.im := by
    simp [uhpOrbitAffine]
  have him2 : (uhpRescaled h hmaps n ζ).im =
      (h (uhpOrbitAffine h hmaps n ζ)).im / (uhpOrbitPt h hmaps n).im := by
    simp [uhpRescaled, uhpOrbitAffineInv, Complex.div_ofReal_im]
  rw [him2, le_div_iff₀ him_pos]
  linarith [him1]

/-- The rescaled family `uhpRescaled h hmaps` is locally bounded on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isLocallyBoundedOn_uhpRescaled {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) :
    TauCeti.IsLocallyBoundedOn (uhpRescaled h hmaps) upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hKc
  obtain ⟨R₀, hR₀_nn, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  let R : ℝ := R₀ + uhpOrbitStep h hmaps 0
  let C : ℝ := ‖(UpperHalfPlane.I.center R : ℂ)‖ + UpperHalfPlane.I.im * Real.sinh R
  refine ⟨C, fun n z hz ↦ ?_⟩
  obtain ⟨hz_im, hz_dist⟩ := mem_uhpClosedBall_iff.mp (hK_ball hz)
  let zH : ℍ := ⟨z, hz_im⟩
  let ΦzH : ℍ :=
    ⟨uhpRescaled h hmaps n z, (mapsTo_uhpRescaled hmaps n (hKsub hz))⟩
  let ΦIH : ℍ :=
    ⟨uhpRescaled h hmaps n I, (mapsTo_uhpRescaled hmaps n (by simp [upperHalfPlaneSet]))⟩
  have hsp : dist ΦzH ΦIH ≤ dist zH (UpperHalfPlane.I : ℍ) :=
    dist_uhp_map_le (differentiableOn_uhpRescaled hh hmaps n) (mapsTo_uhpRescaled hmaps n)
      zH UpperHalfPlane.I
  have hdΦI : dist ΦIH (UpperHalfPlane.I : ℍ) = uhpOrbitStep h hmaps n := by
    have hΦI_eq : uhpRescaled h hmaps n I =
        uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps (n + 1)) := by
      dsimp only [uhpRescaled, uhpOrbitPt]
      rw [uhpOrbitAffine_apply_I]
      change uhpOrbitAffineInv h hmaps n (h (h^[n] I)) = uhpOrbitAffineInv h hmaps n (h^[n + 1] I)
      rw [← Function.iterate_succ_apply' h]
    have hI_eq : (UpperHalfPlane.I : ℂ) = uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps n) := by
      rw [← uhpOrbitAffine_apply_I hmaps n, uhpOrbitAffineInv_uhpOrbitAffine]; rfl
    have h1 : ΦIH = ⟨uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps (n + 1)),
        (mapsTo_uhpOrbitAffineInv hmaps n
          ((uhpOrbitPt h hmaps (n + 1)).im_pos))⟩ :=
      UpperHalfPlane.ext hΦI_eq
    have h2 : (UpperHalfPlane.I : ℍ) = ⟨uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps n),
        (mapsTo_uhpOrbitAffineInv hmaps n
          ((uhpOrbitPt h hmaps n).im_pos))⟩ :=
      UpperHalfPlane.ext hI_eq
    rw [h1, h2, dist_uhpOrbitAffineInv]; rfl
  have hΦz_dist : dist ΦzH (UpperHalfPlane.I : ℍ) ≤ R := calc
    dist ΦzH UpperHalfPlane.I ≤ dist ΦzH ΦIH + dist ΦIH UpperHalfPlane.I := dist_triangle _ _ _
    _ ≤ dist zH UpperHalfPlane.I + uhpOrbitStep h hmaps n := by rw [hdΦI]; gcongr
    _ ≤ R₀ + uhpOrbitStep h hmaps 0 :=
        add_le_add hz_dist (uhpOrbitStep_antitone hh hmaps (Nat.zero_le n))
  have hcoe_mem : uhpRescaled h hmaps n z ∈
      closedBall (UpperHalfPlane.I.center R : ℂ) (UpperHalfPlane.I.im * Real.sinh R) := by
    have hm : (uhpRescaled h hmaps n z : ℂ) ∈
        ((↑) : ℍ → ℂ) '' closedBall (UpperHalfPlane.I : ℍ) R :=
      ⟨ΦzH, hΦz_dist, rfl⟩
    rwa [UpperHalfPlane.image_coe_closedBall] at hm
  have htri := dist_triangle (uhpRescaled h hmaps n z) (UpperHalfPlane.I.center R : ℂ) 0
  simp only [Complex.dist_eq, sub_zero] at htri
  rw [mem_closedBall, Complex.dist_eq] at hcoe_mem
  linarith

/-- Any holomorphic self-map `F` of `UpperHalfPlane.upperHalfPlaneSet` with `w.im ≤ (F w).im`
everywhere and a fixed point
`z₀ ∈ UpperHalfPlane.upperHalfPlaneSet` is identically `id` on `UpperHalfPlane.upperHalfPlaneSet`.
-/
theorem uhp_eq_id_of_im_le_of_fixedPt {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hle : ∀ w ∈ upperHalfPlaneSet, w.im ≤ (F w).im) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
      (hfix : F z₀ = z₀) :
    EqOn F id upperHalfPlaneSet := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp (I * (F w - w))
  have hE_diff : DifferentiableOn ℂ E upperHalfPlaneSet :=
    ((hF.sub differentiableOn_id).const_mul I).cexp
  have hEz₀ : ‖E z₀‖ = 1 := by simp [E, hfix]
  have hE_max : IsMaxOn (norm ∘ E) upperHalfPlaneSet z₀ := fun w hw ↦ by
    change ‖E w‖ ≤ ‖E z₀‖
    rw [hEz₀, show E w = Complex.exp (I * (F w - w)) from rfl, Complex.norm_exp]
    have hre : (I * (F w - w)).re = w.im - (F w).im := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by linarith [hle w hw])
  have hE_const : EqOn E (Function.const ℂ (E z₀)) upperHalfPlaneSet :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_halfSpace_im_gt 0).isPreconnected UpperHalfPlane.isOpen_upperHalfPlaneSet
      hE_diff hz₀ hE_max
  have hd_zero : ∀ w ∈ upperHalfPlaneSet, deriv (fun u ↦ F u - u) w = 0 := fun w hw ↦ by
    have hdF : HasDerivAt (fun u ↦ F u - u) (deriv F w - 1) w :=
      ((hF.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt.sub
        (hasDerivAt_id w))
    have hdE1 : HasDerivAt E (E w * (I * deriv (fun u ↦ F u - u) w)) w := by
      have h1 := (((hF.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt.sub
        (hasDerivAt_id w)).const_mul I).cexp
      exact h1.congr_deriv (by rw [hdF.deriv]; rfl)
    have hdE2 : HasDerivAt E 0 w :=
      (hasDerivAt_const w (E z₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw) hE_const)
    have h0 := hdE1.unique hdE2
    rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), mul_eq_zero,
      or_iff_right Complex.I_ne_zero] at h0
    exact h0
  intro w hw
  have hconst := UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (hF.sub differentiableOn_id) hd_zero hw hz₀
  change F w - w = F z₀ - z₀ at hconst
  rw [hfix, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- Any holomorphic self-map of `UpperHalfPlane.upperHalfPlaneSet` fixing `I` and a second point `w₀
∈ UpperHalfPlane.upperHalfPlaneSet` is `id` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem eq_id_of_mapsTo_uhp_fix_two {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hmaps : MapsTo F upperHalfPlaneSet upperHalfPlaneSet) (hI : F I = I) {w₀ : ℂ}
      (hw₀ : w₀ ∈ upperHalfPlaneSet) (hne : w₀ ≠ I)
    (hfix : F w₀ = w₀) : EqOn F id upperHalfPlaneSet := by
  let c : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  let cinv : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  let G : ℂ → ℂ := c ∘ F ∘ cinv
  have hc_maps := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcinv_maps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hc_diff : DifferentiableOn ℂ c upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
      fun w (hw : w ∈ upperHalfPlaneSet) ↦ le_of_lt (show 0 < w.im from hw)
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    hc_diff.comp (hF.comp (fun z hz ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      fun h0 ↦ by simp [h0] at hz).differentiableAt.differentiableWithinAt) hcinv_maps)
      (hmaps.comp hcinv_maps)
  have hG_maps : MapsTo G (ball 0 1) (ball 0 1) := hc_maps.comp (hmaps.comp hcinv_maps)
  have hcinv_c : ∀ w ∈ upperHalfPlaneSet, cinv (c w) = w := fun w hw ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw))
  set z₀ : ℂ := c w₀
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := hc_maps (hw₀)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have hcw : w₀ = cinv 0 := by rw [← hcinv_c w₀ hw₀]; exact congrArg cinv h0
    have hcinv0 : cinv 0 = I := by simp [cinv]
    exact hne (hcw.trans hcinv0)
  have hGz₀ : G z₀ = z₀ := by
    dsimp only [G, Function.comp_apply, z₀]
    rw [hcinv_c w₀ hw₀, hfix]
  have hG0 : G 0 = 0 := by
    dsimp only [G, Function.comp_apply]
    have hcinv0 : cinv 0 = I := by simp [cinv]
    rw [hcinv0, hI]
    simp [c]
  have hpeq : TauCeti.pseudoHyperbolicExpr (G z₀) (G 0) = TauCeti.pseudoHyperbolicExpr z₀ 0 := by
    rw [hGz₀, hG0]
  obtain ⟨C, -, hCeq⟩ := TauCeti.exists_norm_eq_one_forall_eq_of_pseudoHyperbolicExpr_map_eq
    hG_diff hG_maps hz₀ (mem_ball_self one_pos) hz₀_ne hpeq
  have hC1 : C = 1 := by
    have h1 := hCeq z₀ hz₀
    rw [hGz₀, hG0] at h1
    simp only [sub_zero, map_zero, zero_mul, div_one] at h1
    exact mul_right_cancel₀ hz₀_ne (h1.symm.trans (one_mul z₀).symm)
  intro w hw
  have hGcw : G (c w) = c w := by
    have h1 := hCeq (c w) (hc_maps (hw))
    rw [hG0, hC1] at h1
    simp only [sub_zero, map_zero, zero_mul, div_one, one_mul] at h1
    exact h1
  dsimp only [G, Function.comp_apply] at hGcw
  rw [hcinv_c w hw] at hGcw
  exact TauCeti.injOn_sub_I_div_add_I
    (TauCeti.add_I_ne_zero_of_im_nonneg ((hmaps hw)).le)
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)) hGcw

/-- When `uhpOrbitInfStep h hmaps = 0`, any locally uniform subsequential limit of
`uhpRescaled h hmaps` on `UpperHalfPlane.upperHalfPlaneSet` equals `id` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpRescaled_tendsto_id_of_infStep_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc0 : uhpOrbitInfStep h hmaps = 0)
    {φ : ℕ → ℕ} {Φ_lim : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ uhpRescaled h hmaps
      (φ k)) Φ_lim atTop upperHalfPlaneSet)
    (hφ_top : Tendsto φ atTop atTop) :
    EqOn Φ_lim id upperHalfPlaneSet := by
  have hlim_diff : DifferentiableOn ℂ Φ_lim upperHalfPlaneSet :=
    hconv.differentiableOn
      (Eventually.of_forall fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ k))
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hlim_im : ∀ w ∈ upperHalfPlaneSet, w.im ≤ (Φ_lim w).im := fun w hw ↦
    ge_of_tendsto ((Complex.continuous_im.tendsto (Φ_lim w)).comp (hconv.tendsto_at hw))
      (Eventually.of_forall fun k ↦ im_le_uhpRescaled_im hh hmaps hinf (φ k) hw)
  have hlim_I : Φ_lim I = I := by
    have hc_lim : Tendsto (fun k ↦ uhpOrbitStep h hmaps (φ k)) atTop (𝓝 0) :=
      hc0 ▸ (tendsto_uhpOrbitStep hh hmaps).comp hφ_top
    have hcoe_le : ∀ k : ℕ,
        dist (uhpRescaled h hmaps (φ k) I) I ≤
          Real.exp (uhpOrbitStep h hmaps (φ k)) - 1 := fun k ↦ by
      let ΦIH : ℍ := ⟨uhpRescaled h hmaps (φ k) I,
        (mapsTo_uhpRescaled hmaps (φ k) (by simp [upperHalfPlaneSet]))⟩
      have hd : dist ΦIH (UpperHalfPlane.I : ℍ) = uhpOrbitStep h hmaps (φ k) := by
        have hΦI_eq : uhpRescaled h hmaps (φ k) I =
            uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)) := by
          dsimp only [uhpRescaled, uhpOrbitPt]
          rw [uhpOrbitAffine_apply_I]
          change uhpOrbitAffineInv h hmaps (φ k) (h (h^[φ k] I)) =
            uhpOrbitAffineInv h hmaps (φ k) (h^[φ k + 1] I)
          rw [← Function.iterate_succ_apply' h]
        have hI_eq : (UpperHalfPlane.I : ℂ) =
            uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)) := by
          rw [← uhpOrbitAffine_apply_I hmaps (φ k), uhpOrbitAffineInv_uhpOrbitAffine]; rfl
        have h1 : ΦIH = ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)),
            (mapsTo_uhpOrbitAffineInv hmaps (φ k)
              ((uhpOrbitPt h hmaps (φ k + 1)).im_pos))⟩ :=
          UpperHalfPlane.ext hΦI_eq
        have h2 : (UpperHalfPlane.I : ℍ) =
            ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)),
              (mapsTo_uhpOrbitAffineInv hmaps (φ k)
                ((uhpOrbitPt h hmaps (φ k)).im_pos))⟩ :=
          UpperHalfPlane.ext hI_eq
        rw [h1, h2, dist_uhpOrbitAffineInv]; rfl
      simpa [ΦIH, UpperHalfPlane.coe_I, Complex.I_im, one_mul, hd] using
        UpperHalfPlane.dist_coe_le ΦIH UpperHalfPlane.I
    have hzero : Tendsto (fun k ↦ Real.exp (uhpOrbitStep h hmaps (φ k)) - 1) atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.tendsto 0).comp hc_lim |>.sub_const 1
    have hΦI_tend : Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) I) atTop (𝓝 I) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hcoe_le hzero)
    exact tendsto_nhds_unique (hconv.tendsto_at (by simp [upperHalfPlaneSet])) hΦI_tend
  exact uhp_eq_id_of_im_le_of_fixedPt hlim_diff hlim_im (by simp [upperHalfPlaneSet]) hlim_I

private lemma uhpRescaled_bijOn_of_dist_eq {Φ_lim : ℂ → ℂ}
    (hlim_diff : DifferentiableOn ℂ Φ_lim upperHalfPlaneSet)
      (hlim_maps : MapsTo Φ_lim upperHalfPlaneSet upperHalfPlaneSet)
    {c : ℝ} (hc_pos : 0 < c)
    (hΦI_im : 0 < (Φ_lim I).im) (hΦII_im : 0 < (Φ_lim (Φ_lim I)).im)
    (hqI_dist : dist (⟨Φ_lim I, hΦI_im⟩ : ℍ) UpperHalfPlane.I = c)
    (hqII_dist : dist (⟨Φ_lim (Φ_lim I), hΦII_im⟩ : ℍ) ⟨Φ_lim I, hΦI_im⟩ = c) :
    BijOn Φ_lim upperHalfPlaneSet upperHalfPlaneSet := by
  let cMap : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  let cinv : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  let F : ℂ → ℂ := cMap ∘ Φ_lim ∘ cinv
  have hc_maps := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcinv_maps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hc_diff : DifferentiableOn ℂ cMap upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
      fun w (hw : w ∈ upperHalfPlaneSet) ↦ le_of_lt (show 0 < w.im from hw)
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    hc_diff.comp (hlim_diff.comp (fun z hz ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      fun h0 ↦ by simp [h0] at hz).differentiableAt.differentiableWithinAt) hcinv_maps)
      (hlim_maps.comp hcinv_maps)
  have hF_maps : MapsTo F (ball 0 1) (ball 0 1) := hc_maps.comp (hlim_maps.comp hcinv_maps)
  have hcinv_c : ∀ w ∈ upperHalfPlaneSet, cinv (cMap w) = w := fun w hw ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw))
  let z₁ : ℂ := cMap (Φ_lim I)
  have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := hc_maps hΦI_im
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    have hq_eq : (⟨Φ_lim I, hΦI_im⟩ : ℍ) = UpperHalfPlane.I := UpperHalfPlane.ext <| by
      change Φ_lim I = I
      rw [← hcinv_c (Φ_lim I) (hΦI_im)]
      simpa [z₁, cinv] using congrArg cinv h0
    rw [hq_eq, dist_self] at hqI_dist
    linarith
  have hhd : TauCeti.hyperbolicDist (F z₁) (F 0) = TauCeti.hyperbolicDist z₁ 0 := by
    have hF0 : F 0 = z₁ := by
      dsimp only [F, Function.comp_apply, z₁]
      rw [show cinv 0 = I by simp [cinv]]
    have hFz₁ : F z₁ = cMap (Φ_lim (Φ_lim I)) := by
      dsimp only [F, Function.comp_apply, z₁]
      rw [hcinv_c (Φ_lim I) (hΦI_im)]
    have hd1 := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley
      ⟨Φ_lim (Φ_lim I), hΦII_im⟩ ⟨Φ_lim I, hΦI_im⟩
    have hd2 := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley
      ⟨Φ_lim I, hΦI_im⟩ UpperHalfPlane.I
    have hcI : cMap (UpperHalfPlane.I : ℂ) = 0 := by simp [cMap]
    rw [hqII_dist] at hd1
    rw [hqI_dist] at hd2
    change c = 2 * TauCeti.hyperbolicDist (cMap (Φ_lim (Φ_lim I))) z₁ at hd1
    change c = 2 * TauCeti.hyperbolicDist z₁ (cMap (UpperHalfPlane.I : ℂ)) at hd2
    rw [hcI] at hd2
    rw [hFz₁, hF0]
    linarith
  have hp_eq : TauCeti.pseudoHyperbolicExpr (F z₁) (F 0) = TauCeti.pseudoHyperbolicExpr z₁ 0 :=
    (TauCeti.pseudoHyperbolicExpr_eq_iff_hyperbolicDist_eq (hF_maps hz₁_ball)
      (hF_maps (mem_ball_self one_pos)) hz₁_ball (mem_ball_self one_pos)).mpr hhd
  have hF_bij := TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hF_diff hF_maps hz₁_ball
    (mem_ball_self one_pos) hz₁_ne hp_eq
  have hbij_cinv : BijOn cinv (ball 0 1) upperHalfPlaneSet :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
  have hbij_c : BijOn cMap upperHalfPlaneSet (ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  exact ((hbij_cinv.comp hF_bij).comp hbij_c).congr fun w hw ↦ by
    simp [F, hcinv_c w hw, hcinv_c (Φ_lim w) (hlim_maps hw)]

/-- When `0 < uhpOrbitInfStep h hmaps`, any locally uniform subsequential limit `Φ_lim` of
`uhpRescaled h hmaps` is a fixed-point-free biholomorphism of `UpperHalfPlane.upperHalfPlaneSet`
satisfying
`w.im ≤ (Φ_lim w).im` and moving `I` by hyperbolic distance `uhpOrbitInfStep h hmaps`. -/
theorem uhpRescaled_subseq_limit_of_infStep_pos {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc_pos : 0 < uhpOrbitInfStep h hmaps)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Φ_lim : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ uhpRescaled h hmaps
      (φ k)) Φ_lim atTop upperHalfPlaneSet) :
    DifferentiableOn ℂ Φ_lim upperHalfPlaneSet ∧ BijOn Φ_lim upperHalfPlaneSet upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, Φ_lim w ≠ w) ∧ (∀ w ∈ upperHalfPlaneSet, w.im ≤ (Φ_lim w).im) ∧
      ∃ hΦI : 0 < (Φ_lim I).im,
        dist (⟨Φ_lim I, hΦI⟩ : ℍ) UpperHalfPlane.I = uhpOrbitInfStep h hmaps := by
  have hlim_diff : DifferentiableOn ℂ Φ_lim upperHalfPlaneSet :=
    hconv.differentiableOn
      (Eventually.of_forall fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ k))
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hlim_im : ∀ w ∈ upperHalfPlaneSet, w.im ≤ (Φ_lim w).im := fun w hw ↦
    ge_of_tendsto ((Complex.continuous_im.tendsto (Φ_lim w)).comp (hconv.tendsto_at hw))
      (Eventually.of_forall fun k ↦ im_le_uhpRescaled_im hh hmaps hinf (φ k) hw)
  have hlim_maps : MapsTo Φ_lim upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦
    (lt_of_lt_of_le (hw) (hlim_im w hw))
  have hΦI : Φ_lim I ∈ upperHalfPlaneSet := hlim_maps (by simp [upperHalfPlaneSet])
  have hΦI_im : 0 < (Φ_lim I).im := hΦI
  have hΦII_im : 0 < (Φ_lim (Φ_lim I)).im := (hlim_maps hΦI)
  have hI_conv : Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) I) atTop (𝓝 (Φ_lim I)) :=
    hconv.tendsto_at (by simp [upperHalfPlaneSet])
  have hII_conv : Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) (uhpRescaled h hmaps (φ k) I))
      atTop (𝓝 (Φ_lim (Φ_lim I))) :=
    tendsto_comp_of_tendstoLocallyUniformlyOn UpperHalfPlane.isOpen_upperHalfPlaneSet
      (fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ k)) hconv strictMono_id hΦI hI_conv
  let qI : ℍ := ⟨Φ_lim I, hΦI_im⟩
  let qII : ℍ := ⟨Φ_lim (Φ_lim I), hΦII_im⟩
  let a₁ : ℕ → ℍ := fun k ↦
    ⟨uhpRescaled h hmaps (φ k) I, (mapsTo_uhpRescaled hmaps (φ k) (by simp [upperHalfPlaneSet]))⟩
  let a₂ : ℕ → ℍ := fun k ↦
    ⟨uhpRescaled h hmaps (φ k) (uhpRescaled h hmaps (φ k) I),
      (mapsTo_uhpRescaled hmaps (φ k)
        (mapsTo_uhpRescaled hmaps (φ k) (by simp [upperHalfPlaneSet])))⟩
  have ha₁_tend : Tendsto a₁ atTop (𝓝 qI) :=
    UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hI_conv
  have ha₂_tend : Tendsto a₂ atTop (𝓝 qII) :=
    UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hII_conv
  have ha₁_eq : ∀ k : ℕ,
      (a₁ k : ℂ) = uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)) := fun k ↦ by
    dsimp only [a₁, UpperHalfPlane.coe_mk, uhpRescaled, uhpOrbitPt]
    rw [uhpOrbitAffine_apply_I]
    change uhpOrbitAffineInv h hmaps (φ k) (h (h^[φ k] I)) =
      uhpOrbitAffineInv h hmaps (φ k) (h^[φ k + 1] I)
    rw [← Function.iterate_succ_apply' h]
  have ha₂_eq : ∀ k : ℕ,
      (a₂ k : ℂ) = uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 2)) := fun k ↦ by
    dsimp only [a₂, UpperHalfPlane.coe_mk, uhpRescaled, uhpOrbitPt]
    rw [uhpOrbitAffine_uhpOrbitAffineInv, uhpOrbitAffine_apply_I]
    change uhpOrbitAffineInv h hmaps (φ k) (h (h (h^[φ k] I))) =
      uhpOrbitAffineInv h hmaps (φ k) (h^[φ k + 2] I)
    rw [← Function.iterate_succ_apply' h, ← Function.iterate_succ_apply' h]
  have hqI_dist : dist qI UpperHalfPlane.I = uhpOrbitInfStep h hmaps := by
    have hdist_tend : Tendsto (fun k ↦ dist (a₁ k) UpperHalfPlane.I) atTop
        (𝓝 (dist qI UpperHalfPlane.I)) := ha₁_tend.dist tendsto_const_nhds
    have hdist_step : ∀ k : ℕ, dist (a₁ k) UpperHalfPlane.I = uhpOrbitStep h hmaps (φ k) :=
      fun k ↦ by
        have hI_eq : (UpperHalfPlane.I : ℂ) =
            uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)) := by
          rw [← uhpOrbitAffine_apply_I hmaps (φ k), uhpOrbitAffineInv_uhpOrbitAffine]; rfl
        have h1 : a₁ k = ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)),
            (mapsTo_uhpOrbitAffineInv hmaps (φ k)
              ((uhpOrbitPt h hmaps (φ k + 1)).im_pos))⟩ :=
          UpperHalfPlane.ext (ha₁_eq k)
        have h2 : (UpperHalfPlane.I : ℍ) =
            ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)),
              (mapsTo_uhpOrbitAffineInv hmaps (φ k)
                ((uhpOrbitPt h hmaps (φ k)).im_pos))⟩ :=
          UpperHalfPlane.ext hI_eq
        rw [h1, h2, dist_uhpOrbitAffineInv]; rfl
    exact tendsto_nhds_unique (hdist_tend.congr hdist_step)
      ((tendsto_uhpOrbitStep hh hmaps).comp hφ.tendsto_atTop)
  have hqII_dist : dist qII qI = uhpOrbitInfStep h hmaps := by
    have hdist_tend : Tendsto (fun k ↦ dist (a₂ k) (a₁ k)) atTop (𝓝 (dist qII qI)) :=
      ha₂_tend.dist ha₁_tend
    have hdist_step : ∀ k : ℕ, dist (a₂ k) (a₁ k) = uhpOrbitStep h hmaps (φ k + 1) := fun k ↦ by
      have h1 : a₂ k = ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 2)),
          (mapsTo_uhpOrbitAffineInv hmaps (φ k)
            ((uhpOrbitPt h hmaps (φ k + 2)).im_pos))⟩ :=
        UpperHalfPlane.ext (ha₂_eq k)
      have h2 : a₁ k = ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)),
          (mapsTo_uhpOrbitAffineInv hmaps (φ k)
            ((uhpOrbitPt h hmaps (φ k + 1)).im_pos))⟩ :=
        UpperHalfPlane.ext (ha₁_eq k)
      rw [h1, h2, dist_uhpOrbitAffineInv]; rfl
    have hstep_lim : Tendsto (fun k ↦ uhpOrbitStep h hmaps (φ k + 1)) atTop
        (𝓝 (uhpOrbitInfStep h hmaps)) :=
      (tendsto_uhpOrbitStep hh hmaps).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique (hdist_tend.congr hdist_step) hstep_lim
  have hbij := uhpRescaled_bijOn_of_dist_eq hlim_diff hlim_maps hc_pos hΦI_im hΦII_im
    hqI_dist hqII_dist
  have hnofix : ∀ w ∈ upperHalfPlaneSet, Φ_lim w ≠ w := fun w hw hfix ↦ by
    have heq := uhp_eq_id_of_im_le_of_fixedPt hlim_diff hlim_im hw hfix
    have hq_eq : qI = UpperHalfPlane.I := UpperHalfPlane.ext (heq (by simp [upperHalfPlaneSet]))
    rw [hq_eq, dist_self] at hqI_dist
    linarith
  exact ⟨hlim_diff, hbij, hnofix, hlim_im, hΦI_im, hqI_dist⟩

/-- For every hyperbolic radius `R`, all iterates `h^[j]` are eventually injective on
`uhpBall (uhpOrbitPt h hmaps n) R` for sufficiently large `n`. -/
theorem exists_injOn_uhpBall {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, InjOn (h^[j]) (uhpBall (uhpOrbitPt h hmaps n) R) := by
  have hsingle : ∃ N : ℕ, ∀ n ≥ N, InjOn h (uhpBall (uhpOrbitPt h hmaps n) R) := by
    by_contra hnot
    push Not at hnot
    have hfreq : ∃ᶠ n in atTop, ¬ InjOn h (uhpBall (uhpOrbitPt h hmaps n) R) :=
      frequently_atTop.mpr hnot
    obtain ⟨φ, hφ_mono, hφ_not⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, Φ_lim, hψ_mono, -, hconv⟩ := TauCeti.montel UpperHalfPlane.isOpen_upperHalfPlaneSet
      (fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ k))
      ((isLocallyBoundedOn_uhpRescaled hh hmaps).comp (fun k ↦ φ k))
    have hinj_lim : InjOn Φ_lim upperHalfPlaneSet := by
      rcases eq_or_lt_of_le (uhpOrbitInfStep_nonneg hmaps) with hc0 | hc_pos
      · have hid := uhpRescaled_tendsto_id_of_infStep_zero hh hmaps hinf hc0.symm hconv
          (hφ_mono.comp hψ_mono).tendsto_atTop
        exact (injOn_id upperHalfPlaneSet).congr (fun _ hz ↦ (hid hz).symm)
      · exact (uhpRescaled_subseq_limit_of_infStep_pos hh hmaps hinf hc_pos
          (hφ_mono.comp hψ_mono) hconv).2.1.injOn
    have hev := eventually_injOn_of_tendstoLocallyUniformlyOn
      UpperHalfPlane.isOpen_upperHalfPlaneSet
      (fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ (ψ k))) hconv hinj_lim
      (isCompact_uhpClosedBall UpperHalfPlane.I R)
      (uhpClosedBall_subset_upperHalfPlaneSet UpperHalfPlane.I R)
    obtain ⟨k, hkinj⟩ := hev.exists
    refine hφ_not (ψ k) fun z₁ hz₁ z₂ hz₂ heq ↦ ?_
    let n := φ (ψ k)
    have hM_inv : ∀ z ∈ uhpBall (uhpOrbitPt h hmaps n) R,
        uhpOrbitAffineInv h hmaps n z ∈ uhpClosedBall UpperHalfPlane.I R := fun z ⟨hz_im, hz_d⟩ ↦ by
      have him_inv : 0 < (uhpOrbitAffineInv h hmaps n z).im :=
        (mapsTo_uhpOrbitAffineInv hmaps n (hz_im))
      refine ⟨him_inv, ?_⟩
      let hp_im : 0 < (uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps n)).im :=
        (mapsTo_uhpOrbitAffineInv hmaps n
          ((uhpOrbitPt h hmaps n).im_pos))
      let qI : ℍ := ⟨uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps n), hp_im⟩
      have hI_eq : qI = UpperHalfPlane.I :=
        UpperHalfPlane.ext (by
          change uhpOrbitAffineInv h hmaps n (uhpOrbitPt h hmaps n) = I
          rw [← uhpOrbitAffine_apply_I hmaps n, uhpOrbitAffineInv_uhpOrbitAffine])
      have hd_inv := dist_uhpOrbitAffineInv hmaps n ⟨z, hz_im⟩ (uhpOrbitPt h hmaps n) him_inv hp_im
      change dist (⟨uhpOrbitAffineInv h hmaps n z, him_inv⟩ : ℍ) qI = _ at hd_inv
      rw [hI_eq] at hd_inv
      exact hd_inv.le.trans hz_d.le
    have hΦeq : uhpRescaled h hmaps n (uhpOrbitAffineInv h hmaps n z₁) =
        uhpRescaled h hmaps n (uhpOrbitAffineInv h hmaps n z₂) := by
      dsimp only [uhpRescaled]
      rw [uhpOrbitAffine_uhpOrbitAffineInv, uhpOrbitAffine_uhpOrbitAffineInv, heq]
    have hinj_inv := hkinj (hM_inv z₁ hz₁) (hM_inv z₂ hz₂) hΦeq
    rw [← uhpOrbitAffine_uhpOrbitAffineInv hmaps n z₁,
      ← uhpOrbitAffine_uhpOrbitAffineInv hmaps n z₂, hinj_inv]
  obtain ⟨N, hN⟩ := hsingle
  refine ⟨N, fun n hn j ↦ ?_⟩
  induction j with
  | zero => exact injOn_id _
  | succ j ih =>
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    have hj_maps := mapsTo_uhpBall_iterate_h hh hmaps n j R
    have hnj := hN (n + j) (by omega) (hj_maps hz₁) (hj_maps hz₂) heq
    exact ih hz₁ hz₂ hnj

end Complex
