/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Probability.Distributions.Cauchy.ApproximateIdentity

/-!
# Harmonic Boundary Minimum Principle, Berg--Pick Representation, and Stieltjes Inversion

This module develops the boundary minimum principle on `UpperHalfPlane.upperHalfPlaneSet`, the
Berg-normalized Nevanlinna--Pick representation and Stieltjes--Perron boundary inversion theory,
and boundary density and atom recovery for holomorphic extensions of Stieltjes functions.

## Main declarations

* `Complex.nonneg_upperHalfPlane_of_liminf_nonneg`,
  `Complex.eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg`: boundary minimum on `ℍ`.
* `Complex.IsPickFunction`, `Complex.bergPickKernel`, `Complex.upperHalfPlanePoissonKernel`,
  `Complex.RepresentsBergPick`: Pick cone, dichotomy, and Berg-normalized Pick representation.
* `Complex.IsPickFunction.existsUnique_representsBergPick`,
  `Complex.RepresentsBergPick.measure_restrict_eq_withDensity_of_tendstoUniformlyOn`,
  `Complex.RepresentsBergPick.measureReal_singleton_eq_iff_tendsto_mul_im`: uniqueness & recovery.
* `Complex.representsBergPick_neg_stieltjesExtension`,
  `Complex.measure_map_restrict_eq_withDensity_of_tendstoUniformlyOn`,
  `Complex.measureReal_singleton_eq_iff_tendsto_neg_mul_im`: Stieltjes boundary inversion.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace Complex

/-! ### Part 1: Harmonic Boundary Minimum Principle on `ℍ` -/

section HarmonicBoundaryMinimum

/-- The imaginary part of a complex-differentiable function on an open subset of `ℂ` is harmonic in
a neighborhood of every point of that subset. -/
theorem harmonicOnNhd_im_of_differentiableOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    HarmonicOnNhd (fun z ↦ (f z).im) U :=
  fun z hz ↦ (hf.analyticOnNhd hU z hz).harmonicAt_im

/-- The real part of a complex-differentiable function on an open subset of `ℂ` is harmonic in a
neighborhood of every point of that subset. -/
theorem harmonicOnNhd_re_of_differentiableOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    HarmonicOnNhd (fun z ↦ (f z).re) U :=
  fun z hz ↦ (hf.analyticOnNhd hU z hz).harmonicAt_re

/-- Along a filter `F`, the `EReal`-valued lower limit of a real-valued function `u` is
nonnegative if and only if `u` is eventually bounded below by `-ε` for every `ε > 0`. -/
theorem ereal_zero_le_liminf_iff {α : Type*} {F : Filter α} {u : α → ℝ} :
    (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal)) F ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z in F, -ε ≤ u z := by
  constructor
  · intro h ε hε
    have hlt : ((-ε : ℝ) : EReal) < Filter.liminf (fun z ↦ (u z : EReal)) F :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
    exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun z hz ↦ (EReal.coe_lt_coe_iff.mp hz).le
  · intro h
    by_contra! hlt
    rcases eq_or_ne (Filter.liminf (fun z ↦ (u z : EReal)) F) ⊥ with hbot | hnebot
    · have hle : ((-1 : ℝ) : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal)) F :=
        Filter.le_liminf_of_le (by isBoundedDefault)
          ((h 1 one_pos).mono fun z hz ↦ EReal.coe_le_coe_iff.mpr hz)
      exact not_le_of_gt (EReal.bot_lt_coe (-1)) (hbot ▸ hle)
    · have hne_top : Filter.liminf (fun z ↦ (u z : EReal)) F ≠ ⊤ :=
        (lt_trans hlt (EReal.coe_lt_top 0)).ne
      lift Filter.liminf (fun z ↦ (u z : EReal)) F to ℝ using ⟨hne_top, hnebot⟩ with r hr
      have hrneg : r < 0 := EReal.coe_lt_coe_iff.mp hlt
      have hle : ((-(-r / 2) : ℝ) : EReal) ≤ (r : EReal) := by
        rw [hr]
        exact Filter.le_liminf_of_le (by isBoundedDefault)
          ((h (-r / 2) (by linarith)).mono fun z hz ↦ EReal.coe_le_coe_iff.mpr hz)
      linarith [EReal.coe_le_coe_iff.mp hle]

/-- If `u` converges to a nonnegative real number `c` along a filter `F`, then its
`EReal`-valued lower limit along `F` is nonnegative. -/
theorem ereal_zero_le_liminf_of_tendsto_real {α : Type*} {F : Filter α} {u : α → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : Tendsto u F (𝓝 c)) :
    (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal)) F :=
  ereal_zero_le_liminf_iff.mpr fun _ hε ↦ h.eventually (Ici_mem_nhds (by linarith))

/-- If `u` tends to `+∞` along a filter `F`, then its `EReal`-valued lower limit along
`F` is nonnegative. -/
theorem ereal_zero_le_liminf_of_tendsto_top {α : Type*} {F : Filter α} {u : α → ℝ}
    (h : Tendsto u F atTop) :
    (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal)) F :=
  ereal_zero_le_liminf_iff.mpr fun ε _ ↦ h.eventually (eventually_ge_atTop (-ε))

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
  ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected

/-- **Harmonic boundary minimum principle on the open upper half-plane.** If `u : ℂ → ℝ` is
harmonic on `UpperHalfPlane.upperHalfPlaneSet` and its `EReal`-valued lower limit is nonnegative
along `𝓝[ℍ] (t : ℂ)` for every `t : ℝ` and along `cobounded ℂ ⊓ 𝓟 ℍ`, then `0 ≤ u z` for every
`z ∈ ℍ`. -/
theorem nonneg_upperHalfPlane_of_liminf_nonneg {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u UpperHalfPlane.upperHalfPlaneSet)
    (hbdry : ∀ t : ℝ,
      (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)))
    (hinf : (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal))
        (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet)) :
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ u z := by
  intro z₀ hz₀
  have hz₀im : 0 < z₀.im := hz₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R₀, -, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp
    (eventually_inf_principal.mp ((ereal_zero_le_liminf_iff.mp hinf) ε hε))
  set R : ℝ := max (max R₀ ‖z₀‖) 1 + 1
  have hRpos : 0 < R := by positivity
  have hz₀R : ‖z₀‖ < R := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
    (lt_add_one _)
  have hR₀lt : R₀ < R := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
    (lt_add_one _)
  have hlocal : ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ z : ℂ, dist z (t : ℂ) < r → z ∈ UpperHalfPlane.upperHalfPlaneSet → -ε ≤ u z := fun t ↦ by
    obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      ((ereal_zero_le_liminf_iff.mp (hbdry t)) ε hε)
    exact ⟨r, hrpos, fun z hdist hzH ↦ hr ⟨hdist, hzH⟩⟩
  choose r hrpos hr using hlocal
  obtain ⟨s, -, hscover⟩ := (isCompact_Icc (a := -R) (b := R)).elim_nhds_subcover
    (fun t ↦ Ioo (t - r t / 2) (t + r t / 2))
    (fun t _ ↦ Ioo_mem_nhds (by linarith [hrpos t]) (by linarith [hrpos t]))
  have hsne : s.Nonempty := by
    obtain ⟨t, hts, -⟩ := mem_iUnion₂.mp (hscover ⟨neg_nonpos.mpr hRpos.le, hRpos.le⟩)
    exact ⟨t, hts⟩
  set δ₁ : ℝ := s.inf' hsne (fun t ↦ r t / 2)
  have hδ₁pos : 0 < δ₁ := (Finset.lt_inf'_iff hsne).mpr fun t _ ↦ half_pos (hrpos t)
  set δ : ℝ := min z₀.im δ₁
  have hδpos : 0 < δ := lt_min hz₀im hδ₁pos
  set K : Set ℂ := closedBall 0 R ∩ {z : ℂ | δ / 2 ≤ z.im}
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const continuous_im)
  have hKH : K ⊆ UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ lt_of_lt_of_le (half_pos hδpos) hz.2
  have hz₀K : z₀ ∈ K := ⟨mem_closedBall_zero_iff.mpr hz₀R.le,
    (half_le_self hδpos.le).trans (min_le_left _ _)⟩
  have hge : -ε ≤ u z₀ :=
    TauCeti.ge_of_laplacian_nonpos_ge_frontier hKcomp (hu.continuousOn.mono hKH)
      (fun z hz ↦ (hu z (hKH (interior_subset hz))).1)
      (fun z hz ↦ (hu z (hKH (interior_subset hz))).2.self_of_nhds.le)
      (fun z hzfr ↦ by
        have hzK : z ∈ K := hKcomp.isClosed.frontier_subset hzfr
        have hnotint : ¬ (‖z‖ < R ∧ δ / 2 < z.im) := fun ⟨hn, hi⟩ ↦
          hzfr.2 (mem_interior.mpr ⟨ball (0 : ℂ) R ∩ {w : ℂ | δ / 2 < w.im},
            fun w hw ↦ ⟨ball_subset_closedBall hw.1, mem_ofPred.mpr (le_of_lt hw.2)⟩,
            isOpen_ball.inter (isOpen_lt continuous_const continuous_im),
            mem_ball_zero_iff.mpr hn, hi⟩)
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hzK.1) with hnorm | hnorm
        · exact hR₀ (by simp [hnorm, hR₀lt]) (hKH hzK)
        · have hzim_eq : z.im = δ / 2 := le_antisymm (not_lt.mp fun hi ↦ hnotint ⟨hnorm, hi⟩) hzK.2
          obtain ⟨t, hts, htmem⟩ := mem_iUnion₂.mp
            (hscover (abs_le.mp ((abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hzK.1))))
          have hzim_lt : |z.im| < r t / 2 := by
            rw [hzim_eq, abs_of_pos (half_pos hδpos)]
            exact (half_lt_self hδpos).trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hts))
          have hzre_lt : |z.re - t| < r t / 2 :=
            abs_lt.mpr ⟨by linarith [htmem.1], by linarith [htmem.2]⟩
          have hdist : dist z (t : ℂ) < r t := by
            rw [dist_eq_norm]
            calc ‖z - (t : ℂ)‖ ≤ |(z - (t : ℂ)).re| + |(z - (t : ℂ)).im| :=
                  norm_le_abs_re_add_abs_im _
              _ = |z.re - t| + |z.im| := by simp
              _ < r t / 2 + r t / 2 := add_lt_add hzre_lt hzim_lt
              _ = r t := add_halves _
          exact hr t z hdist (hKH hzK))
      hz₀K
  linarith

/-- **Strong harmonic boundary minimum dichotomy on the open upper half-plane.** Under the same
extended-real boundary `liminf` hypotheses as `Complex.nonneg_upperHalfPlane_of_liminf_nonneg`,
either `u` vanishes identically on `ℍ` or `u` is strictly positive everywhere on `ℍ`. -/
theorem eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u UpperHalfPlane.upperHalfPlaneSet)
    (hbdry : ∀ t : ℝ,
      (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal))
        (𝓝[UpperHalfPlane.upperHalfPlaneSet] (t : ℂ)))
    (hinf : (0 : EReal) ≤ Filter.liminf (fun z ↦ (u z : EReal))
        (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet)) :
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, u z = 0) ∨
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < u z) := by
  rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg
      UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_upperHalfPlaneSet hu
      (nonneg_upperHalfPlane_of_liminf_nonneg hu hbdry hinf) with hzero | hpos
  · exact Or.inl fun z hz ↦ hzero hz
  · exact Or.inr hpos

end HarmonicBoundaryMinimum

/-! ### Part 2: Pick Functions and Dichotomy -/

section PickFunction

/-- A function `f : ℂ → ℂ` is a **Pick function** (or Nevanlinna--Herglotz function) if it is
complex differentiable on `UpperHalfPlane.upperHalfPlaneSet` and has nonnegative imaginary part
there. -/
@[expose] def IsPickFunction (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z).im

/-- Definitional expansion of `Complex.IsPickFunction`. -/
theorem isPickFunction_def (f : ℂ → ℂ) :
    IsPickFunction f =
      (DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z).im) := rfl

@[simp, grind =]
theorem isPickFunction_iff {f : ℂ → ℂ} :
    IsPickFunction f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z).im := Iff.rfl

namespace IsPickFunction

variable {f g : ℂ → ℂ}

/-- A Pick function is complex differentiable on `ℍ`. -/
theorem differentiableOn (hf : IsPickFunction f) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet := hf.1

/-- A Pick function has nonnegative imaginary part at every point of `ℍ`. -/
theorem im_nonneg (hf : IsPickFunction f) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ (f z).im := hf.2 z hz

/-- Pick functions are closed under addition. -/
theorem add (hf : IsPickFunction f) (hg : IsPickFunction g) : IsPickFunction (f + g) :=
  ⟨hf.differentiableOn.add hg.differentiableOn, fun z hz ↦ by
    simpa [Pi.add_apply] using add_nonneg (hf.im_nonneg hz) (hg.im_nonneg hz)⟩

/-- Pick functions are closed under nonnegative real scalar multiplication. -/
theorem smul (hf : IsPickFunction f) {c : ℝ} (hc : 0 ≤ c) : IsPickFunction (c • f) :=
  ⟨hf.differentiableOn.const_smul c, fun z hz ↦ by
    simpa [Pi.smul_apply, real_smul, im_ofReal_mul] using mul_nonneg hc (hf.im_nonneg hz)⟩

/-- **Dichotomy for Pick functions**: every Pick function is either equal on `ℍ` to a real constant
or maps `ℍ` strictly into `ℍ`. -/
theorem exists_real_const_or_forall_im_pos (hf : IsPickFunction f) :
    (∃ c : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = c) ∨
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (f z).im) := by
  have hharm : HarmonicOnNhd (fun z ↦ (f z).im) UpperHalfPlane.upperHalfPlaneSet :=
    harmonicOnNhd_im_of_differentiableOn UpperHalfPlane.isOpen_upperHalfPlaneSet
      hf.differentiableOn
  rcases TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg
      UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_upperHalfPlaneSet hharm
      (fun _ hz ↦ hf.im_nonneg hz) with hzero | hpos
  · left
    obtain ⟨ρ, b, hρ, hb, hrep⟩ :=
      TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hf.differentiableOn
        (fun _ hz ↦ hf.im_nonneg hz)
    have hρfin : IsFiniteMeasure ρ := hρ
    have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
    have himI : (f I).im = 0 := hzero hI
    have hkerI : ∀ x : ℝ, (TauCeti.nevanlinnaKernel I x).im = 1 := fun x ↦ by
      rw [TauCeti.nevanlinnaKernel_im]
      have hnsq : normSq ((x : ℂ) - I) = 1 + x ^ 2 := by simp [normSq_apply]; ring
      rw [hnsq, I_im, one_mul, div_self (by positivity)]
    have hint : Integrable (TauCeti.nevanlinnaKernel I) ρ :=
      TauCeti.integrable_nevanlinnaKernel hI ρ
    have hswap : (∫ x, TauCeti.nevanlinnaKernel I x ∂ρ).im = ρ.real univ := by
      have hcomm : (∫ x, TauCeti.nevanlinnaKernel I x ∂ρ).im =
          ∫ x, (TauCeti.nevanlinnaKernel I x).im ∂ρ := by
        simpa using (Complex.imCLM.integral_comp_comm hint).symm
      rw [hcomm]; simp only [hkerI, integral_const, smul_eq_mul, mul_one]
    have hsum : b + ρ.real univ = 0 := by
      simpa [hswap, himI] using (congrArg im (hrep I hI)).symm
    have hb0 : b = 0 := by linarith [@measureReal_nonneg ℝ _ ρ univ]
    have hρ0 : ρ = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top ρ univ)).mp (by linarith))
    exact ⟨(f I).re, fun z hz ↦ by simpa [hb0, hρ0] using hrep z hz⟩
  · exact Or.inr hpos

end IsPickFunction

/-- Every real constant function is a Pick function. -/
theorem isPickFunction_const (c : ℝ) : IsPickFunction (fun _ : ℂ ↦ (c : ℂ)) :=
  ⟨differentiableOn_const (c : ℂ), fun _ _ ↦ by simp⟩

/-- The identity map `z ↦ z` is a Pick function. -/
theorem isPickFunction_id : IsPickFunction (fun z : ℂ ↦ z) :=
  ⟨differentiableOn_id, fun _ hz ↦ le_of_lt hz⟩

/-- The negative reciprocal `z ↦ -z⁻¹` is a Pick function. -/
theorem isPickFunction_neg_inv : IsPickFunction (fun z : ℂ ↦ -z⁻¹) :=
  ⟨(differentiableOn_inv.mono fun _ hz ↦ ne_of_apply_ne im (ne_of_gt hz)).neg,
    fun _ hz ↦ (TauCeti.im_neg_inv_pos.mpr hz).le⟩

end PickFunction

/-! ### Part 3: Berg-Normalized Pick Representation and Stieltjes--Perron Inversion -/

section BergPickRepresentation

/-- The Berg-normalized Nevanlinna--Pick kernel `((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)`. -/
@[expose] def bergPickKernel (t : ℝ) (z : ℂ) : ℂ :=
  ((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2)

/-- Definitional formula for `Complex.bergPickKernel`. -/
theorem bergPickKernel_def (t : ℝ) (z : ℂ) :
    bergPickKernel t z = ((t : ℂ) - z)⁻¹ - (t : ℂ) / (1 + (t : ℂ) ^ 2) := rfl

private lemma one_add_ofReal_sq_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)

/-- Away from the boundary pole `z = t`, the Berg--Pick kernel equals
`(1 + t z) / ((t - z) (1 + t ^ 2))`. -/
theorem bergPickKernel_eq_div_one_add_sq {t : ℝ} {z : ℂ} (h : (t : ℂ) - z ≠ 0) :
    bergPickKernel t z = (1 + (t : ℂ) * z) / (((t : ℂ) - z) * (1 + (t : ℂ) ^ 2)) := by
  have ht2 := one_add_ofReal_sq_ne_zero t
  rw [bergPickKernel_def]; field_simp [h, ht2]; ring

private lemma bergPickKernel_eq_smul_nevanlinnaKernel {t : ℝ} {z : ℂ} (h : (t : ℂ) - z ≠ 0) :
    bergPickKernel t z = ((1 + t ^ 2)⁻¹ : ℝ) • TauCeti.nevanlinnaKernel z t := by
  have ht2 := one_add_ofReal_sq_ne_zero t
  rw [bergPickKernel_eq_div_one_add_sq h, TauCeti.nevanlinnaKernel_def, real_smul]
  push_cast; field_simp [h, ht2]

@[simp, grind =]
theorem bergPickKernel_zero_left (z : ℂ) : bergPickKernel 0 z = -z⁻¹ := by simp [bergPickKernel_def]

@[simp, grind =]
theorem bergPickKernel_I (t : ℝ) :
    bergPickKernel t I = (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * I := by
  have hne : (t : ℂ) - I ≠ 0 := fun h ↦ by simpa using congrArg im h
  have hnum : (1 : ℂ) + (t : ℂ) * I = I * ((t : ℂ) - I) := by
    calc (1 : ℂ) + (t : ℂ) * I = -(I * I) + (t : ℂ) * I := by rw [I_mul_I, neg_neg]
      _ = I * ((t : ℂ) - I) := by ring
  have ht2 := one_add_ofReal_sq_ne_zero t
  rw [bergPickKernel_eq_div_one_add_sq hne, hnum]; push_cast; field_simp [hne, ht2]

@[simp, grind =]
theorem bergPickKernel_im (t : ℝ) (z : ℂ) :
    (bergPickKernel t z).im = z.im / normSq ((t : ℂ) - z) := by
  have hreal : ((t : ℂ) / (1 + (t : ℂ) ^ 2)).im = 0 := by
    have heq : (t : ℂ) / (1 + (t : ℂ) ^ 2) = (((t / (1 + t ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, ofReal_im]
  rw [bergPickKernel_def, sub_im, hreal, sub_zero, inv_im, sub_im, ofReal_im, zero_sub, neg_neg]

private lemma ofReal_sub_ne_zero_of_mem_upperHalfPlane {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  have hzim : 0 < z.im := hz
  intro h; have := congrArg im h; simp only [sub_im, ofReal_im, zero_sub, zero_im] at this; linarith

private lemma one_add_sq_le_mul_sq_add_sq {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {u v : ℝ}
    (hu : |u| ≤ M) (hv : δ ≤ v) (t : ℝ) :
    1 + t ^ 2 ≤ (2 + (1 + 2 * M ^ 2) / δ ^ 2) * ((t - u) ^ 2 + v ^ 2) := by
  have hu2 : u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have hv2 : δ ^ 2 ≤ v ^ 2 := sq_le_sq' (by linarith) hv
  have hterm : 1 + 2 * M ^ 2 ≤ (1 + 2 * M ^ 2) / δ ^ 2 * v ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]; nlinarith
  calc 1 + t ^ 2 ≤ (1 + 2 * M ^ 2) + 2 * (t - u) ^ 2 := by nlinarith [sq_nonneg (t - 2 * u)]
    _ ≤ (1 + 2 * M ^ 2) / δ ^ 2 * v ^ 2 + 2 * (t - u) ^ 2 := add_le_add_left hterm _
    _ ≤ (2 + (1 + 2 * M ^ 2) / δ ^ 2) * ((t - u) ^ 2 + v ^ 2) := by
      linarith [show 0 ≤ (1 + 2 * M ^ 2) / δ ^ 2 * (t - u) ^ 2 by positivity,
        show 0 ≤ 2 * v ^ 2 by positivity]

private lemma inv_sq_add_sq_le_mul_inv_one_add_sq {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    {u v : ℝ} (hu : |u| ≤ M) (hv : δ ≤ v) (t : ℝ) :
    ((t - u) ^ 2 + v ^ 2)⁻¹ ≤ (2 + (1 + 2 * M ^ 2) / δ ^ 2) * (1 + t ^ 2)⁻¹ := by
  have hv0 : 0 < v := lt_of_lt_of_le hδ hv
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ ((2 + (1 + 2 * M ^ 2) / δ ^ 2) * ((t - u) ^ 2 + v ^ 2)) * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (one_add_sq_le_mul_sq_add_sq hM hδ hu hv t) (by positivity)
    _ = (2 + (1 + 2 * M ^ 2) / δ ^ 2) * (1 + t ^ 2)⁻¹ * ((t - u) ^ 2 + v ^ 2) := by ring

/-- The upper-half-plane Poisson kernel `(1 / π) * (y / (x ^ 2 + y ^ 2))`. -/
@[expose] def upperHalfPlanePoissonKernel (y x : ℝ) : ℝ :=
  (1 / Real.pi) * (y / (x ^ 2 + y ^ 2))

/-- Definitional formula for `Complex.upperHalfPlanePoissonKernel`. -/
theorem upperHalfPlanePoissonKernel_def (y x : ℝ) :
    upperHalfPlanePoissonKernel y x = (1 / Real.pi) * (y / (x ^ 2 + y ^ 2)) := rfl

@[simp, grind =]
theorem upperHalfPlanePoissonKernel_zero_left (x : ℝ) :
    upperHalfPlanePoissonKernel 0 x = 0 := by simp [upperHalfPlanePoissonKernel_def]

@[simp, grind =]
theorem upperHalfPlanePoissonKernel_neg_left (y x : ℝ) :
    upperHalfPlanePoissonKernel (-y) x = -upperHalfPlanePoissonKernel y x := by
  simp [upperHalfPlanePoissonKernel_def, neg_div]

@[simp, grind =]
theorem upperHalfPlanePoissonKernel_neg_right (y x : ℝ) :
    upperHalfPlanePoissonKernel y (-x) = upperHalfPlanePoissonKernel y x := by
  simp [upperHalfPlanePoissonKernel_def]

private lemma upperHalfPlanePoissonKernel_eq_cauchyPDFReal (γ : ℝ≥0) (x : ℝ) :
    upperHalfPlanePoissonKernel (γ : ℝ) x = ProbabilityTheory.cauchyPDFReal 0 γ x := by
  rw [upperHalfPlanePoissonKernel_def, ProbabilityTheory.cauchyPDFReal_def, sub_zero]; ring

private lemma upperHalfPlanePoissonKernel_sub_eq_cauchyPDFReal (t : ℝ) (γ : ℝ≥0) :
    (fun x ↦ upperHalfPlanePoissonKernel (γ : ℝ) (x - t)) =
      ProbabilityTheory.cauchyPDFReal t γ := by
  funext x
  rw [upperHalfPlanePoissonKernel_def, ProbabilityTheory.cauchyPDFReal_def]; ring

private lemma upperHalfPlanePoissonKernel_le_mul_inv_one_add_sq {M : ℝ} (hM : 0 ≤ M)
    {x y : ℝ} (hx : |x| ≤ M) (hy : 0 < y) (t : ℝ) :
    upperHalfPlanePoissonKernel y (x - t) ≤
      ((1 / Real.pi) * y * (2 + (1 + 2 * M ^ 2) / y ^ 2)) * (1 + t ^ 2)⁻¹ := by
  rw [upperHalfPlanePoissonKernel_def, show (x - t) ^ 2 = (t - x) ^ 2 by ring, div_eq_mul_inv]
  calc (1 / Real.pi) * (y * ((t - x) ^ 2 + y ^ 2)⁻¹)
      = (1 / Real.pi) * y * ((t - x) ^ 2 + y ^ 2)⁻¹ := by ring
    _ ≤ (1 / Real.pi) * y * ((2 + (1 + 2 * M ^ 2) / y ^ 2) * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (inv_sq_add_sq_le_mul_inv_one_add_sq hM hy hx le_rfl t) (by positivity)
    _ = ((1 / Real.pi) * y * (2 + (1 + 2 * M ^ 2) / y ^ 2)) * (1 + t ^ 2)⁻¹ := by ring

/-- A triple `(α, β, μ)` **represents `f` in Berg--Pick form** if `0 ≤ β`, `(1 + t ^ 2)⁻¹` is
`μ`-integrable on `ℝ`, and `f z = α + β z + ∫ t, bergPickKernel t z ∂μ` for every `z ∈ ℍ`. -/
@[expose] def RepresentsBergPick (α β : ℝ) (μ : Measure ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ β ∧ Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      f z = (α : ℂ) + (β : ℂ) * z + ∫ t : ℝ, bergPickKernel t z ∂μ

/-- Definitional expansion of `Complex.RepresentsBergPick`. -/
theorem representsBergPick_def (α β : ℝ) (μ : Measure ℝ) (f : ℂ → ℂ) :
    RepresentsBergPick α β μ f =
      (0 ≤ β ∧ Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          f z = (α : ℂ) + (β : ℂ) * z + ∫ t : ℝ, bergPickKernel t z ∂μ) := rfl

@[simp, grind =]
theorem representsBergPick_iff {α β : ℝ} {μ : Measure ℝ} {f : ℂ → ℂ} :
    RepresentsBergPick α β μ f ↔
      0 ≤ β ∧ Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          f z = (α : ℂ) + (β : ℂ) * z + ∫ t : ℝ, bergPickKernel t z ∂μ := Iff.rfl

private lemma integrable_bergPickKernel_of_integrable_weight {μ : Measure ℝ}
    (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ bergPickKernel t z) μ := by
  set C := (‖z + I‖ + ‖z - I‖) / (‖z + I‖ - ‖z - I‖)
  have hmeas : Measurable (fun t : ℝ ↦ bergPickKernel t z) := by unfold bergPickKernel; fun_prop
  refine (hμ.const_mul C).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [bergPickKernel_eq_smul_nevanlinnaKernel (ofReal_sub_ne_zero_of_mem_upperHalfPlane hz t),
    norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (TauCeti.norm_nevanlinnaKernel_le hz t) (by positivity)

namespace RepresentsBergPick

variable {α β : ℝ} {μ : Measure ℝ} {f : ℂ → ℂ}

/-- Nonnegativity of the linear slope `β` in a Berg--Pick representation. -/
theorem beta_nonneg (h : RepresentsBergPick α β μ f) : 0 ≤ β := h.1

/-- Integrability of `(1 + t ^ 2)⁻¹` with respect to the Berg--Pick measure `μ`. -/
theorem integrable_weight (h : RepresentsBergPick α β μ f) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ := h.2.1

/-- Evaluation of `f` on `ℍ` via its Berg--Pick representation. -/
theorem apply_eq (h : RepresentsBergPick α β μ f) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    f z = (α : ℂ) + (β : ℂ) * z + ∫ t : ℝ, bergPickKernel t z ∂μ := h.2.2 z hz

/-- Integrability of `t ↦ bergPickKernel t z` at any `z ∈ ℍ`. -/
theorem integrable_bergPickKernel (h : RepresentsBergPick α β μ f) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ bergPickKernel t z) μ :=
  integrable_bergPickKernel_of_integrable_weight h.integrable_weight hz

/-- Every measure carrying an integrable `(1 + t ^ 2)⁻¹` weight is locally finite on `ℝ`. -/
theorem isLocallyFiniteMeasure (h : RepresentsBergPick α β μ f) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  set C : ℝ := 1 + (|x| + 1) ^ 2
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (x - 1) (x + 1)) μ := by
    refine (h.integrable_weight.const_mul C).integrableOn.mono'
      measurable_const.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have htabs : |t| ≤ |x| + 1 := by
      have h1 : |t - x| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith [abs_sub_abs_le_abs_sub t x]
    rw [norm_one, ← div_eq_mul_inv, one_le_div (by positivity)]
    linarith [sq_le_sq.mpr (htabs.trans (le_abs_self _))]
  simpa [HasFiniteIntegral] using hint.2

/-- Every function represented in Berg--Pick form is a Pick function. -/
theorem isPickFunction (h : RepresentsBergPick α β μ f) : IsPickFunction f := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hker_diff : DifferentiableOn ℂ (fun z ↦ ∫ t : ℝ, bergPickKernel t z ∂μ)
        UpperHalfPlane.upperHalfPlaneSet := fun z₀ hz₀ ↦ by
      have hz₀im : 0 < z₀.im := hz₀
      set δ : ℝ := z₀.im / 2
      have hδ : 0 < δ := half_pos hz₀im
      set M : ℝ := ‖z₀‖ + δ
      set C : ℝ := 2 + (1 + 2 * M ^ 2) / δ ^ 2
      have hball : ∀ w ∈ ball z₀ δ,
          w ∈ UpperHalfPlane.upperHalfPlaneSet ∧ |w.re| ≤ M ∧ δ ≤ w.im := fun w hw ↦ by
        rw [mem_ball, dist_eq_norm] at hw
        have hwim : δ < w.im := by
          have := (abs_lt.mp (lt_of_le_of_lt (abs_im_le_norm (w - z₀)) hw)).1
          simp only [sub_im] at this; linarith [show δ = z₀.im / 2 from rfl]
        exact ⟨lt_trans hδ hwim, (abs_re_le_norm w).trans
          ((norm_le_norm_add_norm_sub' w z₀).trans (by linarith)), hwim.le⟩
      have hmeas_ker : ∀ w : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ bergPickKernel t w) μ :=
        fun w ↦ (by unfold bergPickKernel; fun_prop :
          Measurable fun t : ℝ ↦ bergPickKernel t w).aestronglyMeasurable
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (w : ℂ) (t : ℝ) ↦ bergPickKernel t w)
        (F' := fun (w : ℂ) (t : ℝ) ↦ (((t : ℂ) - w) ^ 2)⁻¹)
        (bound := fun t : ℝ ↦ C * (1 + t ^ 2)⁻¹)
        (ball_mem_nhds z₀ hδ) (Eventually.of_forall hmeas_ker) (h.integrable_bergPickKernel hz₀)
        (by fun_prop)
        (ae_of_all _ fun t w hw ↦ by
          obtain ⟨_, hwre, hwim⟩ := hball w hw
          have hnsq_eq : normSq ((t : ℂ) - w) = (t - w.re) ^ 2 + w.im ^ 2 := by
            simp [normSq_apply]; ring
          rw [norm_inv, norm_pow, ← normSq_eq_norm_sq, hnsq_eq]
          exact inv_sq_add_sq_le_mul_inv_one_add_sq (by positivity) hδ hwre hwim t)
        (h.integrable_weight.const_mul C)
        (ae_of_all _ fun t w hw ↦ by
          have hne := ofReal_sub_ne_zero_of_mem_upperHalfPlane (hball w hw).1 t
          have hd1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) - w) (-1) w := by
            simpa using (hasDerivAt_id w).const_sub (t : ℂ)
          exact (((hasDerivAt_inv hne).comp w hd1).sub_const
            ((t : ℂ) / (1 + (t : ℂ) ^ 2)) |>.congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by ring))).2.differentiableAt.differentiableWithinAt
    exact (((differentiableOn_const (α : ℂ)).add
      ((differentiableOn_const (β : ℂ)).mul differentiableOn_id)).add hker_diff).congr
      fun _ hz ↦ h.apply_eq hz
  · have hzim : 0 < z.im := hz
    have hcomm : (∫ t : ℝ, bergPickKernel t z ∂μ).im = ∫ t : ℝ, (bergPickKernel t z).im ∂μ := by
      simpa using (Complex.imCLM.integral_comp_comm (h.integrable_bergPickKernel hz)).symm
    rw [h.apply_eq hz]; simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, hcomm]
    refine add_nonneg (mul_nonneg h.beta_nonneg hzim.le) (integral_nonneg fun t ↦ ?_)
    rw [bergPickKernel_im]; exact div_nonneg hzim.le (normSq_nonneg _)

/-- In a Berg--Pick representation, `α` equals the real part of `f I`. -/
theorem re_I_eq (h : RepresentsBergPick α β μ f) : (f I).re = α := by
  have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have hcomm : (∫ t : ℝ, bergPickKernel t I ∂μ).re = ∫ t : ℝ, (bergPickKernel t I).re ∂μ := by
    simpa using (Complex.reCLM.integral_comp_comm (h.integrable_bergPickKernel hI)).symm
  have hre0 : ∀ t : ℝ, (bergPickKernel t I).re = 0 := fun t ↦ by
    rw [bergPickKernel_I]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]
  rw [h.apply_eq hI, add_re, add_re, hcomm]
  simp only [ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, hre0,
    integral_zero, add_zero]

/-- In a Berg--Pick representation, `f (i y) / (i y) → β` as `y → +∞`. -/
theorem tendsto_div_mul_I (h : RepresentsBergPick α β μ f) :
    Tendsto (fun y : ℝ ↦ f ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (β : ℂ)) := by
  have hα : Tendsto (fun y : ℝ ↦ (α : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ (-I * (α : ℂ)) * ((y⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 ((-I * (α : ℂ)) * ((0 : ℝ) : ℂ))) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.const_mul (-I * (α : ℂ))
    simp only [ofReal_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    push_cast; field_simp [hy0, I_ne_zero]; rw [I_sq]; ring
  have hker : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, bergPickKernel t ((y : ℂ) * I) / ((y : ℂ) * I) ∂μ)
      atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _t : ℝ, (0 : ℂ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ 2 * (1 + t ^ 2)⁻¹) ?_ ?_ (h.integrable_weight.const_mul 2) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyH : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
      exact ((h.integrable_bergPickKernel hyH).div_const _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      filter_upwards with t
      have hypos : 0 < y := lt_of_lt_of_le one_pos hy
      have hyH : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hypos
      have hne := ofReal_sub_ne_zero_of_mem_upperHalfPlane hyH t
      rw [bergPickKernel_eq_div_one_add_sq hne, div_div]
      have hnum : ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖ ≤ y * (1 + |t|) := by
        calc ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖
            ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * ((y : ℂ) * I)‖ := norm_add_le _ _
          _ = 1 + |t| * y := by simp [abs_of_pos hypos]
          _ ≤ y * (1 + |t|) := by linarith
      have hden_norm : 1 + |t| ≤ 2 * ‖(t : ℂ) - (y : ℂ) * I‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, ← normSq_eq_norm_sq]
        simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im,
          I_re, I_im, mul_one, mul_zero, add_zero, zero_sub]
        nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
      have hpos_den : 0 < ‖(t : ℂ) - (y : ℂ) * I‖ := norm_pos_iff.mpr hne
      have ht2_norm : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
        have heq : (1 : ℂ) + (t : ℂ) ^ 2 = (((1 + t ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hyI_norm : ‖(y : ℂ) * I‖ = y := by simp [abs_of_pos hypos]
      rw [norm_div, norm_mul, norm_mul, ht2_norm, hyI_norm, div_le_iff₀ (by positivity)]
      calc ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖
          ≤ y * (1 + |t|) := hnum
        _ ≤ y * (2 * ‖(t : ℂ) - (y : ℂ) * I‖) := by gcongr
        _ = 2 * (1 + t ^ 2)⁻¹ * (‖(t : ℂ) - (y : ℂ) * I‖ * (1 + t ^ 2) * y) := by field_simp
    · filter_upwards with t
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (1 + ‖(t : ℂ) / (1 + (t : ℂ) ^ 2)‖)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hypos : 0 < y := lt_of_lt_of_le one_pos hy
      have hge : 1 ≤ ‖(t : ℂ) - (y : ℂ) * I‖ := by
        linarith [show y ≤ ‖(t : ℂ) - (y : ℂ) * I‖ by
          simpa [abs_of_pos hypos] using abs_im_le_norm ((t : ℂ) - (y : ℂ) * I)]
      have hinv_le : ‖((t : ℂ) - (y : ℂ) * I)⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
      rw [norm_div, show ‖(y : ℂ) * I‖ = y by simp [abs_of_pos hypos], div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hypos.le)
      rw [bergPickKernel_def]; exact (norm_sub_le _ _).trans (add_le_add_left hinv_le _)
  refine (by simpa using (hα.add tendsto_const_nhds).add hker : Tendsto (fun y : ℝ ↦
      (α : ℂ) / ((y : ℂ) * I) + (β : ℂ) +
        ∫ t : ℝ, bergPickKernel t ((y : ℂ) * I) / ((y : ℂ) * I) ∂μ) atTop (𝓝 (β : ℂ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyH : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have hyI0 : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  rw [h.apply_eq hyH, add_div, add_div, mul_div_cancel_right₀ _ hyI0, integral_div]

/-- **Poisson integral formula for the imaginary part of a Berg--Pick function.** For every
`x : ℝ` and `y > 0`, `(1 / π) Im f(x + i y) = β y / π + ∫ t, P_y(x - t) ∂μ`. -/
theorem im_div_pi_eq (h : RepresentsBergPick α β μ f) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi =
      β * y / Real.pi + ∫ t : ℝ, upperHalfPlanePoissonKernel y (x - t) ∂μ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet, z] using hy
  have hcomm : (∫ t : ℝ, bergPickKernel t z ∂μ).im = ∫ t : ℝ, (bergPickKernel t z).im ∂μ := by
    simpa using (Complex.imCLM.integral_comp_comm (h.integrable_bergPickKernel hz)).symm
  rw [h.apply_eq hz]
  simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, hcomm, add_div, ← integral_div]
  have hzim : z.im = y := by simp [z]
  rw [hzim]; congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  rw [bergPickKernel_im, hzim, upperHalfPlanePoissonKernel_def, show normSq ((t : ℂ) - z) =
      (x - t) ^ 2 + y ^ 2 by
    simp only [z, normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re,
      mul_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add]; ring]; ring

/-- Every continuous compactly supported function into a normed additive commutative group is
integrable with respect to a Berg--Pick measure. -/
theorem integrable_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    (h : RepresentsBergPick α β μ f) {g : ℝ → E} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) : Integrable g μ := by
  obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  refine (h.integrable_weight.const_mul (|M| * (1 + R ^ 2))).mono'
    hg_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ tsupport g
  · have htabs : |t| ≤ R :=
      (by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR₀ ht) : |t| ≤ R₀).trans
        (le_max_left _ _)
    have ht2 : 1 + t ^ 2 ≤ 1 + R ^ 2 := by
      have : t ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR0])
      linarith
    have h1 : 1 ≤ (1 + R ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact ht2
    calc ‖g t‖ ≤ |M| * 1 := by linarith [hM t, le_abs_self M]
      _ ≤ |M| * ((1 + R ^ 2) * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
      _ = |M| * (1 + R ^ 2) * (1 + t ^ 2)⁻¹ := (mul_assoc _ _ _).symm
  · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; positivity

private lemma norm_poisson_conv_le_of_compactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {M R : ℝ} (hM_nn : 0 ≤ M) (hR_nn : 0 ≤ R)
    (hM : ∀ x, ‖g x‖ ≤ M) (hg_zero : ∀ x, R < |x| → g x = 0)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (t : ℝ) :
    ‖∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x‖ ≤
      max (M * (1 + (2 * R + 2) ^ 2)) (8 * R * M / Real.pi + 1) * (1 + t ^ 2)⁻¹ := by
  set C_dom : ℝ := max (M * (1 + (2 * R + 2) ^ 2)) (8 * R * M / Real.pi + 1)
  set γ : ℝ≥0 := Real.toNNReal y
  have hγ_coe : (γ : ℝ) = y := Real.coe_toNNReal y hy0.le
  have hγne : γ ≠ 0 := (Real.toNNReal_pos.mpr hy0).ne'
  by_cases ht : |t| ≤ 2 * R + 2
  · have hP_eq : (fun x ↦ upperHalfPlanePoissonKernel y (x - t)) =
        ProbabilityTheory.cauchyPDFReal t γ := by
      rw [← hγ_coe]; exact upperHalfPlanePoissonKernel_sub_eq_cauchyPDFReal t γ
    have hP_int : Integrable (fun x ↦ upperHalfPlanePoissonKernel y (x - t)) volume := by
      rw [hP_eq]; exact ProbabilityTheory.integrable_cauchyPDFReal t
    have hP_one : ∫ x, upperHalfPlanePoissonKernel y (x - t) = 1 := by
      rw [hP_eq]; exact ProbabilityTheory.integral_cauchyPDFReal_eq_one t hγne
    have hGM : ‖∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x‖ ≤ M := by
      calc ‖∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x‖
          ≤ ∫ x, upperHalfPlanePoissonKernel y (x - t) * M :=
            norm_integral_le_of_norm_le (hP_int.mul_const M) (ae_of_all _ fun x ↦ by
              have hnn : 0 ≤ upperHalfPlanePoissonKernel y (x - t) := by
                rw [upperHalfPlanePoissonKernel_def]; positivity
              rw [norm_smul, Real.norm_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left (hM x) hnn)
        _ = (∫ x, upperHalfPlanePoissonKernel y (x - t)) * M := integral_mul_const M _
        _ = M := by rw [hP_one, one_mul]
    have ht2 : 1 + t ^ 2 ≤ 1 + (2 * R + 2) ^ 2 := by
      have : t ^ 2 ≤ (2 * R + 2) ^ 2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
      linarith
    have h1 : 1 ≤ (1 + (2 * R + 2) ^ 2) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact ht2
    calc ‖∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x‖ ≤ M * 1 := by linarith
      _ ≤ M * ((1 + (2 * R + 2) ^ 2) * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 hM_nn
      _ = (M * (1 + (2 * R + 2) ^ 2)) * (1 + t ^ 2)⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at ht
    have hpt_le : ∀ x : ℝ, ‖upperHalfPlanePoissonKernel y (x - t) • g x‖ ≤
        (Icc (-R) R).indicator (fun _ ↦ (4 * M / Real.pi) * (1 + t ^ 2)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx, norm_smul]
        have hxabs : |x| ≤ R := abs_le.mpr hx
        have hxt : |t| / 2 + 1 ≤ |x - t| := by
          have := abs_sub_abs_le_abs_sub t x
          rw [abs_sub_comm] at this; linarith
        have hden : (1 / 4) * (1 + t ^ 2) ≤ (x - t) ^ 2 + y ^ 2 := by
          have hsq : (|t| / 2 + 1) ^ 2 ≤ |x - t| ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_abs])
          rw [sq_abs] at hsq
          nlinarith [sq_abs t, sq_nonneg y, sq_nonneg |t|]
        have hy_le : y / ((x - t) ^ 2 + y ^ 2) ≤ 4 * (1 + t ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          calc y ≤ 1 := hy1.le
            _ = 4 * (1 + t ^ 2)⁻¹ * ((1 / 4) * (1 + t ^ 2)) := by field_simp
            _ ≤ 4 * (1 + t ^ 2)⁻¹ * ((x - t) ^ 2 + y ^ 2) :=
                mul_le_mul_of_nonneg_left hden (by positivity)
        have hP_le : upperHalfPlanePoissonKernel y (x - t) ≤ (4 / Real.pi) * (1 + t ^ 2)⁻¹ := by
          rw [upperHalfPlanePoissonKernel_def]
          calc (1 / Real.pi) * (y / ((x - t) ^ 2 + y ^ 2))
              ≤ (1 / Real.pi) * (4 * (1 + t ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hy_le (by positivity)
            _ = (4 / Real.pi) * (1 + t ^ 2)⁻¹ := by ring
        rw [Real.norm_of_nonneg (by rw [upperHalfPlanePoissonKernel_def]; positivity)]
        calc upperHalfPlanePoissonKernel y (x - t) * ‖g x‖
            ≤ ((4 / Real.pi) * (1 + t ^ 2)⁻¹) * M :=
              mul_le_mul hP_le (hM x) (norm_nonneg _) (by positivity)
          _ = (4 * M / Real.pi) * (1 + t ^ 2)⁻¹ := by ring
      · rw [indicator_of_notMem hx, hg_zero x (not_le.mp (hx ∘ abs_le.mp)), smul_zero, norm_zero]
    have hind_int : Integrable
        ((Icc (-R) R).indicator (fun _ ↦ (4 * M / Real.pi) * (1 + t ^ 2)⁻¹)) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    calc ‖∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x‖
        ≤ ∫ x, (Icc (-R) R).indicator (fun _ ↦ (4 * M / Real.pi) * (1 + t ^ 2)⁻¹) x :=
          norm_integral_le_of_norm_le hind_int (ae_of_all _ hpt_le)
      _ = volume.real (Icc (-R) R) * ((4 * M / Real.pi) * (1 + t ^ 2)⁻¹) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
      _ = (8 * R * M / Real.pi) * (1 + t ^ 2)⁻¹ := by
          rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      _ ≤ C_dom * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity)

/-- **Stieltjes--Perron vague boundary convergence (Banach-space form).** For any continuous
compactly supported `g : ℝ → E` into a real Banach space `E`,
`∫ x, ((Im f(x + i y)) / π) • g x → ∫ t, g t ∂μ` as `y → 0⁺`. -/
theorem tendsto_integral_im_div_pi_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : RepresentsBergPick α β μ f) {g : ℝ → E}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) • g x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, g t ∂μ)) := by
  have hμloc : IsLocallyFiniteMeasure μ := h.isLocallyFiniteMeasure
  have hg_vol : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
  set M : ℝ := max M₀ 0
  have hM : ∀ x, ‖g x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0
  have hg_zero : ∀ x : ℝ, R < |x| → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hle : |x| ≤ R₀ := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR₀ hmem)
      linarith [le_max_left R₀ 0]
  have hlin : Tendsto (fun y : ℝ ↦ (β * y / Real.pi) • ∫ x : ℝ, g x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ β * y / Real.pi) := by fun_prop
    simpa using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).smul_const (∫ x : ℝ, g x)
  set G : ℝ → ℝ → E := fun y t ↦ ∫ x : ℝ, upperHalfPlanePoissonKernel y (x - t) • g x
  have hG_shift : ∀ (γ : ℝ≥0) (t : ℝ),
      G (γ : ℝ) t = ∫ s : ℝ, ProbabilityTheory.cauchyPDFReal 0 γ s • g (t - s) := fun γ t ↦ by
    simp only [G]
    rw [← integral_sub_left_eq_self
      (fun x ↦ upperHalfPlanePoissonKernel (γ : ℝ) (x - t) • g x) volume t]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only
      rw [show t - s - t = -s by ring, upperHalfPlanePoissonKernel_neg_right,
        upperHalfPlanePoissonKernel_eq_cauchyPDFReal γ])
  have hG_unif : TendstoUniformly (fun (γ : ℝ≥0) (t : ℝ) ↦ G (γ : ℝ) t) g (𝓝[≠] 0) := by
    have hu := TauCeti.Probability.tendstoUniformly_integral_mul_cauchyPDFReal_smul
      (hg_supp.uniformContinuous_of_continuous hg_cont) hM continuous_const
      (H := 1) (fun _ ↦ by simp) rfl
    have hfun : (fun (γ : ℝ≥0) (t : ℝ) ↦
        ∫ s : ℝ, (1 * ProbabilityTheory.cauchyPDFReal 0 γ s) • g (t - s)) =
        fun (γ : ℝ≥0) (t : ℝ) ↦ G (γ : ℝ) t := by
      funext γ t; simpa only [one_mul] using (hG_shift γ t).symm
    rwa [hfun] at hu
  have hG_pt : ∀ t : ℝ, Tendsto (fun y : ℝ ↦ G y t) (𝓝[>] 0) (𝓝 (g t)) := fun t ↦ by
    have htoNN : Continuous Real.toNNReal := by fun_prop
    have hmap : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ≥0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (htoNN.tendsto 0).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
           exact (Real.toNNReal_pos.mpr hy).ne'⟩
    refine ((hG_unif.tendsto_at t).comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp [Function.comp_apply, Real.coe_toNNReal y hy.le]
  set C_dom : ℝ := max (M * (1 + (2 * R + 2) ^ 2)) (8 * R * M / Real.pi + 1)
  have hG_tendsto : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, G y t ∂μ) (𝓝[>] 0) (𝓝 (∫ t : ℝ, g t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ C_dom * (1 + t ^ 2)⁻¹) ?_ ?_ (h.integrable_weight.const_mul C_dom)
      (ae_of_all _ hG_pt)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with y ⟨hy0, _⟩
      set γ : ℝ≥0 := Real.toNNReal y
      have hγ_coe : (γ : ℝ) = y := Real.coe_toNNReal y hy0.le
      have hγne : γ ≠ 0 := (Real.toNNReal_pos.mpr hy0).ne'
      have hcontG : Continuous (G y) := by
        rw [← hγ_coe, funext (hG_shift γ)]
        refine continuous_iff_continuousAt.mpr fun t₀ ↦
          tendsto_integral_filter_of_dominated_convergence
            (fun s ↦ ProbabilityTheory.cauchyPDFReal 0 γ s * M)
            (Eventually.of_forall fun _ ↦ by fun_prop)
            (Eventually.of_forall fun _ ↦ ae_of_all _ fun s ↦ by
              have hpdf := (ProbabilityTheory.cauchyPDF_pos 0 hγne s).le
              rw [norm_smul, Real.norm_of_nonneg hpdf]
              exact mul_le_mul_of_nonneg_left (hM _) hpdf)
            ((ProbabilityTheory.integrable_cauchyPDFReal 0).mul_const M)
            (ae_of_all _ fun s ↦ ((by fun_prop :
              Continuous fun t ↦ ProbabilityTheory.cauchyPDFReal 0 γ s • g (t - s)).tendsto t₀))
      exact hcontG.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with y ⟨hy0, hy1⟩
      exact ae_of_all _ (norm_poisson_conv_le_of_compactSupport
        (le_max_right _ _) (le_max_right _ _) hM hg_zero hy0 hy1)
  have hsum := hlin.add hG_tendsto
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with y ⟨hy0, _⟩
  set C_y : ℝ := 2 + (1 + 2 * R ^ 2) / y ^ 2
  have hprod_int : Integrable
      (Function.uncurry fun (x t : ℝ) ↦ upperHalfPlanePoissonKernel y (x - t) • g x)
      (volume.prod μ) := by
    have hφ : Integrable ((Icc (-R) R).indicator (fun _ : ℝ ↦ M)) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hcont2 : Continuous (Function.uncurry fun (x t : ℝ) ↦
        upperHalfPlanePoissonKernel y (x - t) • g x) := by
      have hp : Continuous (fun p : ℝ × ℝ ↦ upperHalfPlanePoissonKernel y (p.1 - p.2)) := by
        unfold upperHalfPlanePoissonKernel
        exact continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
      exact hp.smul (hg_cont.comp continuous_fst)
    refine (hφ.mul_prod (h.integrable_weight.const_mul ((1 / Real.pi) * y * C_y))).mono'
      hcont2.aestronglyMeasurable (ae_of_all _ fun ⟨x, t⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx, norm_smul,
        Real.norm_of_nonneg (by rw [upperHalfPlanePoissonKernel_def]; positivity), mul_comm M]
      exact mul_le_mul (upperHalfPlanePoissonKernel_le_mul_inv_one_add_sq
        (le_max_right _ _) (abs_le.mpr hx) hy0 t) (hM x) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem hx, hg_zero x (not_le.mp (hx ∘ abs_le.mp)), smul_zero,
        norm_zero, zero_mul]
  have hfub : ∫ x : ℝ, (∫ t : ℝ, upperHalfPlanePoissonKernel y (x - t) ∂μ) • g x =
      ∫ t : ℝ, G y t ∂μ := by
    simp_rw [← integral_smul_const]; exact integral_integral_swap hprod_int
  have hslice_int : Integrable
      (fun x : ℝ ↦ (∫ t : ℝ, upperHalfPlanePoissonKernel y (x - t) ∂μ) • g x) volume := by
    refine hprod_int.integral_norm_prod_left.mono' ?_
      (ae_of_all _ fun x ↦ by rw [← integral_smul_const]; exact norm_integral_le_integral_norm _)
    have hcontF : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
      h.isPickFunction.differentiableOn.continuousOn.comp_continuous
        (by fun_prop) (fun x ↦ by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy0)
    rw [show (fun x : ℝ ↦ (∫ t : ℝ, upperHalfPlanePoissonKernel y (x - t) ∂μ) • g x) =
        fun x : ℝ ↦ ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi - β * y / Real.pi) • g x by
      funext x; rw [h.im_div_pi_eq x hy0, add_sub_cancel_left]]
    exact ((((continuous_im.comp hcontF).div_const Real.pi).sub
      continuous_const).smul hg_cont).aestronglyMeasurable
  have h1_int : Integrable (fun x : ℝ ↦ (β * y / Real.pi) • g x) volume :=
    hg_vol.smul (β * y / Real.pi)
  change ((β * y / Real.pi) • ∫ x : ℝ, g x) + ∫ t : ℝ, G y t ∂μ =
    ∫ x : ℝ, ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) • g x
  rw [show (fun x : ℝ ↦ ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) • g x) =
      fun x : ℝ ↦ (β * y / Real.pi) • g x +
        (∫ t : ℝ, upperHalfPlanePoissonKernel y (x - t) ∂μ) • g x by
      funext x; rw [h.im_div_pi_eq x hy0, add_smul],
    integral_add h1_int hslice_int, integral_smul, hfub]

/-- **Stieltjes--Perron vague boundary convergence (`ℝ`-valued test functions).** -/
theorem tendsto_integral_im_div_pi_mul (h : RepresentsBergPick α β μ f) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) * g x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, g t ∂μ)) := by
  simpa only [smul_eq_mul] using h.tendsto_integral_im_div_pi_smul hg_cont hg_supp

/-- **Stieltjes--Perron vague boundary convergence (`ℂ`-valued test functions).** -/
theorem tendsto_integral_im_div_pi_mul_complex (h : RepresentsBergPick α β μ f) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, (((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi : ℝ) : ℂ) * g x)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, g t ∂μ)) := by
  simpa only [real_smul] using h.tendsto_integral_im_div_pi_smul hg_cont hg_supp

/-- **Uniqueness of the Berg--Pick representation.** A function on `ℍ` uniquely determines its
representing triple `(α, β, μ)`. -/
protected theorem unique {α₁ β₁ α₂ β₂ : ℝ} {μ₁ μ₂ : Measure ℝ} {f : ℂ → ℂ}
    (h₁ : RepresentsBergPick α₁ β₁ μ₁ f) (h₂ : RepresentsBergPick α₂ β₂ μ₂ f) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ μ₁ = μ₂ := by
  have hloc₁ : IsLocallyFiniteMeasure μ₁ := h₁.isLocallyFiniteMeasure
  have hloc₂ : IsLocallyFiniteMeasure μ₂ := h₂.isLocallyFiniteMeasure
  exact ⟨h₁.re_I_eq.symm.trans h₂.re_I_eq,
    ofReal_injective (tendsto_nhds_unique h₁.tendsto_div_mul_I h₂.tendsto_div_mul_I),
    Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ tendsto_nhds_unique
      (h₁.tendsto_integral_im_div_pi_mul g.continuous g.hasCompactSupport)
      (h₂.tendsto_integral_im_div_pi_mul g.continuous g.hasCompactSupport)⟩

/-- **Locally uniform boundary density recovery.** If `(Im f(x + i y)) / π` converges uniformly on
every compact subset of an open set `U ⊆ ℝ` to `φ` as `y → 0⁺`, then `φ` is continuous and
nonnegative on `U`, and `μ.restrict U = (volume.restrict U).withDensity (ENNReal.ofReal ∘ φ)`. -/
theorem measure_restrict_eq_withDensity_of_tendstoUniformlyOn (h : RepresentsBergPick α β μ f)
    {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hconv : ∀ K : Set ℝ, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun (y : ℝ) (x : ℝ) ↦ (f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi)
        φ (𝓝[>] 0) K) :
    ContinuousOn φ U ∧ (∀ t ∈ U, 0 ≤ φ t) ∧
      μ.restrict U = (volume.restrict U).withDensity (fun t ↦ ENNReal.ofReal (φ t)) := by
  have hloc_unif : TendstoLocallyUniformlyOn
      (fun (y : ℝ) (x : ℝ) ↦ (f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) φ (𝓝[>] 0) U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hconv
  have hφ_cont : ContinuousOn φ U := by
    refine hloc_unif.continuousOn (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hcontF : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
      h.isPickFunction.differentiableOn.continuousOn.comp_continuous
        (by fun_prop) (fun x ↦ by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy)
    exact ((continuous_im.comp hcontF).div_const Real.pi).continuousOn
  have hφ_nonneg : ∀ t ∈ U, 0 ≤ φ t := fun t ht ↦ by
    refine ge_of_tendsto
      ((hconv {t} (singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (mem_singleton t))
      ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_nonneg
      (h.isPickFunction.im_nonneg (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy))
      Real.pi_pos.le
  refine ⟨hφ_cont, hφ_nonneg, ?_⟩
  set ν : Measure ℝ := (volume.restrict U).withDensity (fun t ↦ ENNReal.ofReal (φ t))
  set ι : U → ℝ := Subtype.val
  have hemb : MeasurableEmbedding ι := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hμloc : IsLocallyFiniteMeasure μ := h.isLocallyFiniteMeasure
  have hloc_sub : LocallyCompactSpace U := hU.locallyCompactSpace
  set μ_U : Measure U := μ.comap ι
  set ν_U : Measure U := ν.comap ι
  have hμU_loc : IsLocallyFiniteMeasure μ_U := ⟨fun u ↦ by
    obtain ⟨V, hVnhds, hVfin⟩ := hμloc.finiteAtNhds (ι u)
    refine ⟨ι ⁻¹' V, continuous_subtypeVal.continuousAt.preimage_mem_nhds hVnhds, ?_⟩
    rw [hemb.comap_apply]
    exact lt_of_le_of_lt (measure_mono (image_preimage_subset ι V)) hVfin⟩
  have hνU_loc : IsLocallyFiniteMeasure ν_U := ⟨fun u ↦ by
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds u
    refine ⟨K, hKnhds, ?_⟩
    rw [hemb.comap_apply]
    set K' : Set ℝ := ι '' K
    have hK'comp : IsCompact K' := hKcomp.image continuous_subtypeVal
    have hK'U : K' ⊆ U := Subtype.coe_image_subset U K
    obtain ⟨C, hC⟩ := hK'comp.exists_bound_of_continuousOn (hφ_cont.mono hK'U)
    rw [withDensity_apply _ hK'comp.measurableSet,
      Measure.restrict_restrict hK'comp.measurableSet, inter_eq_self_of_subset_left hK'U]
    calc ∫⁻ t in K', ENNReal.ofReal (φ t) ∂volume
        ≤ ∫⁻ _t in K', ENNReal.ofReal |C| ∂volume :=
          setLIntegral_mono (by fun_prop) fun t ht ↦
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hC t ht).trans (le_abs_self C)))
      _ = ENNReal.ofReal |C| * volume K' := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'comp.measure_lt_top⟩
  have hμν_U : μ_U = ν_U := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g₀ ↦ ?_
    set g : ℝ → ℝ := Function.extend ι g₀ 0
    have hg_cont : Continuous g := g₀.hasCompactSupport.continuous_extend_zero hU g₀.continuous
    have hg_supp : HasCompactSupport g := g₀.hasCompactSupport.extend_zero continuous_subtypeVal
    set K : Set ℝ := ι '' tsupport g₀
    have hKcomp : IsCompact K := g₀.hasCompactSupport.image continuous_subtypeVal
    have hKU : K ⊆ U := Subtype.coe_image_subset U _
    have htsupp : tsupport g = K :=
      g₀.hasCompactSupport.tsupport_extend_zero continuous_subtypeVal Subtype.val_injective
    have hg_out : ∀ x ∉ K, g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (htsupp.symm ▸ hx)
    have hg_outU : ∀ x ∉ U, g x = 0 := fun x hx ↦ hg_out x fun hxK ↦ hx (hKU hxK)
    have hcongr_g : ∀ u : U, g₀ u = g (ι u) := fun u ↦
      (Subtype.val_injective.extend_apply g₀ 0 u).symm
    have hint_μ : ∫ u : U, g₀ u ∂μ_U = ∫ t : ℝ, g t ∂μ := by
      simp_rw [hcongr_g]; rw [integral_subtype_comap hU.measurableSet g,
        setIntegral_eq_integral_of_forall_compl_eq_zero hg_outU]
    have hint_ν : ∫ u : U, g₀ u ∂ν_U = ∫ x in K, φ x * g x := by
      simp_rw [hcongr_g]; rw [integral_subtype_comap hU.measurableSet g,
        setIntegral_eq_integral_of_forall_compl_eq_zero hg_outU]; dsimp only [ν]
      have hmeas_φ : AEMeasurable (fun t ↦ ENNReal.ofReal (φ t)) (volume.restrict U) :=
        (ENNReal.continuous_ofReal.comp_continuousOn hφ_cont).aemeasurable hU.measurableSet
      rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_φ
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict U)
          (s := K) (fun x hx ↦ by simp [hg_out x hx]),
        Measure.restrict_restrict hKcomp.measurableSet, inter_eq_self_of_subset_left hKU]
      exact setIntegral_congr_fun hKcomp.measurableSet fun t ht ↦ by
        rw [ENNReal.toReal_ofReal (hφ_nonneg t (hKU ht)), smul_eq_mul]
    have hvolK : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKcomp.measure_lt_top⟩
    obtain ⟨Cφ, hCφ⟩ := hKcomp.exists_bound_of_continuousOn (hφ_cont.mono hKU)
    obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
    have hlimK : Tendsto
        (fun y : ℝ ↦ ∫ x in K, ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) * g x)
        (𝓝[>] 0) (𝓝 (∫ x in K, φ x * g x)) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ (|Cφ| + 1) * |Cg|)
        (by
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          have hcontF : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
            h.isPickFunction.differentiableOn.continuousOn.comp_continuous
              (by fun_prop) (fun x ↦ by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy)
          exact ((((continuous_im.comp hcontF).div_const Real.pi).mul
            hg_cont).continuousOn.integrableOn_compact hKcomp).aestronglyMeasurable)
        ((Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hKcomp) 1 one_pos).mono fun y hy ↦
          (ae_restrict_mem hKcomp.measurableSet).mono fun x hxK ↦ by
            have hd : |φ x - (f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi| < 1 := by
              simpa [Real.dist_eq] using hy x hxK
            have hφx : |φ x| ≤ |Cφ| := by
              simpa [Real.norm_eq_abs] using (hCφ x hxK).trans (le_abs_self Cφ)
            have hfx : |(f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi| ≤ |Cφ| + 1 := by
              have := abs_sub_abs_le_abs_sub ((f ((x : ℂ) + (y : ℂ) * I)).im / Real.pi) (φ x)
              rw [abs_sub_comm] at hd; linarith
            have hgx : |g x| ≤ |Cg| := by
              simpa [Real.norm_eq_abs] using (hCg x).trans (le_abs_self Cg)
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul hfx hgx (abs_nonneg _) (by positivity))
        (integrable_const _)
        ((ae_restrict_mem hKcomp.measurableSet).mono fun x hxK ↦
          ((hconv K hKU hKcomp).tendsto_at hxK).mul_const (g x))
    rw [hint_μ, hint_ν]
    exact tendsto_nhds_unique (h.tendsto_integral_im_div_pi_mul hg_cont hg_supp)
      (hlimK.congr' (Eventually.of_forall fun _ ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hg_out x hx]))
  have hpush := congrArg (Measure.map ι) hμν_U
  rw [hemb.map_comap, hemb.map_comap, Subtype.range_coe] at hpush
  have hν_compl : ν Uᶜ = 0 := by
    rw [withDensity_apply _ hU.measurableSet.compl,
      Measure.restrict_restrict hU.measurableSet.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hν_rest : ν.restrict U = ν :=
    Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.mp hν_compl).mono fun _ hx ↦ not_not.mp hx)
  rwa [hν_rest] at hpush

/-- **Vertical residue limit for a Berg--Pick representation.** For every `a : ℝ`,
`y * Im f(a + i y) → μ.real {a}` as `y → 0⁺`. -/
theorem tendsto_mul_im_nhdsGT_zero (h : RepresentsBergPick α β μ f) (a : ℝ) :
    Tendsto (fun y : ℝ ↦ y * (f ((a : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (μ.real {a})) := by
  have hlin : Tendsto (fun y : ℝ ↦ β * y ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ β * y ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hker : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, y ^ 2 / ((a - t) ^ 2 + y ^ 2) ∂μ)
      (𝓝[>] 0) (𝓝 (μ.real {a})) := by
    have hμloc : IsLocallyFiniteMeasure μ := h.isLocallyFiniteMeasure
    rw [show μ.real {a} = ∫ t : ℝ, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) t ∂μ by
      rw [integral_indicator (measurableSet_singleton a), setIntegral_const, smul_eq_mul, mul_one]]
    set C : ℝ := 2 + (1 + 2 * |a| ^ 2) / 1 ^ 2
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ C * (1 + t ^ 2)⁻¹) ?_ ?_ (h.integrable_weight.const_mul C) ?_
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with y ⟨hy0, _⟩
      exact (continuous_const.div (by fun_prop) fun _ ↦ by positivity :
        Continuous fun t : ℝ ↦ y ^ 2 / ((a - t) ^ 2 + y ^ 2)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with y ⟨hy0, hy1⟩
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : y ^ 2 / ((a - t) ^ 2 + y ^ 2) ≤ ((t - a) ^ 2 + 1 ^ 2)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(sq_le_one_iff₀ hy0.le).mpr hy1, sq_nonneg (t - a)]
      exact h1.trans (inv_sq_add_sq_le_mul_inv_one_add_sq (abs_nonneg a) one_pos le_rfl le_rfl t)
    · filter_upwards with t
      by_cases hta : t = a
      · subst hta; rw [indicator_of_mem (mem_singleton t)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simp [hy.ne']
      · rw [indicator_of_notMem hta]
        have hne : (a - t) ^ 2 + 0 ^ 2 ≠ 0 := by
          have : a - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hta); positivity
        have hc : ContinuousAt (fun y : ℝ ↦ y ^ 2 / ((a - t) ^ 2 + y ^ 2)) 0 :=
          (continuous_pow 2).continuousAt.div
            ((continuous_const.add (continuous_pow 2)).continuousAt) hne
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (by simpa using hlin.add hker : Tendsto
    (fun y : ℝ ↦ β * y ^ 2 + ∫ t : ℝ, y ^ 2 / ((a - t) ^ 2 + y ^ 2) ∂μ)
    (𝓝[>] 0) (𝓝 (μ.real {a}))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hpi := congrArg (fun r : ℝ ↦ y * Real.pi * r) (h.im_div_pi_eq a hy)
  change y * Real.pi * ((f ((a : ℂ) + (y : ℂ) * I)).im / Real.pi) =
    y * Real.pi * (β * y / Real.pi + ∫ t : ℝ, upperHalfPlanePoissonKernel y (a - t) ∂μ) at hpi
  rw [mul_assoc y Real.pi, mul_div_cancel₀ _ Real.pi_ne_zero] at hpi
  rw [hpi, mul_add, show y * Real.pi * (β * y / Real.pi) = β * y ^ 2 by
    field_simp [Real.pi_ne_zero], ← integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  rw [upperHalfPlanePoissonKernel_def]; field_simp [Real.pi_ne_zero]

/-- **Point-mass characterization for a Berg--Pick representation.** For any `a, m : ℝ`,
`μ.real {a} = m` if and only if `y * Im f(a + i y) → m` as `y → 0⁺`. -/
theorem measureReal_singleton_eq_iff_tendsto_mul_im (h : RepresentsBergPick α β μ f) {a m : ℝ} :
    μ.real {a} = m ↔
      Tendsto (fun y : ℝ ↦ y * (f ((a : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 m) :=
  ⟨fun hm ↦ hm ▸ h.tendsto_mul_im_nhdsGT_zero a,
    fun hlim ↦ tendsto_nhds_unique (h.tendsto_mul_im_nhdsGT_zero a) hlim⟩

end RepresentsBergPick

/-- **Existence of the Berg--Pick representation.** Every Pick function admits a Berg--Pick
representing triple `(α, β, μ)`. -/
theorem IsPickFunction.exists_representsBergPick {f : ℂ → ℂ} (hf : IsPickFunction f) :
    ∃ (α β : ℝ) (μ : Measure ℝ), RepresentsBergPick α β μ f := by
  obtain ⟨ρ, β, hρ, hβ, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hf.differentiableOn
      (fun _ hz ↦ hf.im_nonneg hz)
  have hρfin : IsFiniteMeasure ρ := hρ
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 + t ^ 2)
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hw_lt_top : ∀ᵐ t ∂ρ, w t < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  set μ : Measure ℝ := ρ.withDensity w
  have hμ_weight : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ := by
    rw [integrable_withDensity_iff_integrable_smul' hw_meas hw_lt_top]
    refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun t ↦ ?_); dsimp only [w]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_inv_cancel₀ (by positivity)]
  refine ⟨(f I).re, β, μ, hβ, hμ_weight, fun z hz ↦ ?_⟩
  have hint : ∫ t : ℝ, bergPickKernel t z ∂μ = ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only [w]
    rw [ENNReal.toReal_ofReal (by positivity),
      bergPickKernel_eq_smul_nevanlinnaKernel (ofReal_sub_ne_zero_of_mem_upperHalfPlane hz t),
      smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hrep z hz, hint]; ring

/-- **Unique existence of the Berg--Pick representation.** Every Pick function admits a unique
representing triple `(α, β, μ)`. -/
theorem IsPickFunction.existsUnique_representsBergPick {f : ℂ → ℂ} (hf : IsPickFunction f) :
    ∃! p : ℝ × ℝ × Measure ℝ, RepresentsBergPick p.1 p.2.1 p.2.2 f := by
  obtain ⟨α, β, μ, hrep⟩ := hf.exists_representsBergPick
  exact ⟨(α, β, μ), hrep, fun ⟨_, _, _⟩ hrep' ↦ by obtain ⟨rfl, rfl, rfl⟩ := hrep'.unique hrep; rfl⟩

end BergPickRepresentation

/-! ### Part 4: Stieltjes Boundary Recovery -/

section StieltjesBoundaryRecovery

private lemma mem_slitPlane_of_mem_upperHalfPlane {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))

/-- For any measure `ν` on `ℝ≥0` with integrable Stieltjes weight and any `a, b : ℝ≥0`, the negated
holomorphic Stieltjes extension `z ↦ -TauCeti.stieltjesExtension ν a b z` is a Pick function. -/
theorem isPickFunction_neg_stieltjesExtension {ν : Measure ℝ≥0}
    (_hν : Integrable TauCeti.stieltjesWeight ν) (a b : ℝ≥0) :
    IsPickFunction (fun z : ℂ ↦ -TauCeti.stieltjesExtension ν a b z) := by
  refine ⟨((TauCeti.differentiableOn_stieltjesExtension (μ := ν) (a := a) (b := b)).mono fun _ hz ↦
      mem_slitPlane_of_mem_upperHalfPlane hz).neg, fun z hz ↦ ?_⟩
  have hzim : 0 < z.im := hz
  have hle := TauCeti.im_mul_im_stieltjesExtension_nonpos ν a b z
  simpa using neg_nonneg.mpr (by by_contra! hpos; linarith [mul_pos hzim hpos] :
    (TauCeti.stieltjesExtension ν a b z).im ≤ 0)

/-- **Poisson formula for the negated complex Stieltjes transform.** For every `c : ℝ` and `y > 0`,
`-(Im F(-c + i y)) / π = a * P_y(c) + ∫ x, P_y(x - c) ∂ν`. -/
theorem neg_im_stieltjesExtension_neg_add_div_pi {ν : Measure ℝ≥0}
    (hν : Integrable TauCeti.stieltjesWeight ν) (a b : ℝ≥0) (c : ℝ) {y : ℝ} (_hy : 0 < y) :
    -(TauCeti.stieltjesExtension ν a b ((-c : ℂ) + (y : ℂ) * I)).im / Real.pi =
      (a : ℝ) * upperHalfPlanePoissonKernel y c +
        ∫ x : ℝ≥0, upperHalfPlanePoissonKernel y ((x : ℝ) - c) ∂ν := by
  set z : ℂ := (-c : ℂ) + (y : ℂ) * I
  have hzim : z.im = y := by simp [z]
  have hznsq : normSq z = c ^ 2 + y ^ 2 := by
    simp only [z, normSq_apply, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
      mul_re, mul_im, I_re, I_im, mul_one, mul_zero, add_zero]; ring
  rw [TauCeti.im_stieltjesExtension (a := a) (b := b) (z := z) hν, hzim, hznsq,
    show -(-y * ((a : ℝ) / (c ^ 2 + y ^ 2) +
      ∫ x : ℝ≥0, (normSq (z + ((x : ℝ) : ℂ)))⁻¹ ∂ν)) / Real.pi =
      (a : ℝ) * upperHalfPlanePoissonKernel y c +
        (y / Real.pi) * ∫ x : ℝ≥0, (normSq (z + ((x : ℝ) : ℂ)))⁻¹ ∂ν by
    rw [upperHalfPlanePoissonKernel_def]; ring, ← integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [show normSq (z + ((x : ℝ) : ℂ)) = ((x : ℝ) - c) ^ 2 + y ^ 2 by
    simp only [z, normSq_apply, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_re,
      mul_im, I_re, I_im, mul_one, mul_zero, add_zero]; ring, upperHalfPlanePoissonKernel_def]
  ring

/-- **Berg--Pick representation of a negated complex Stieltjes transform.** If `ν` has integrable
Stieltjes weight on `ℝ≥0`, then `z ↦ -TauCeti.stieltjesExtension ν a b z` is represented in
Berg--Pick form with `α = -(TauCeti.stieltjesExtension ν a b I).re`, `β = 0`, and
`μ = a • δ₀ + ν.map (fun x ↦ -(x : ℝ))`. -/
theorem representsBergPick_neg_stieltjesExtension {ν : Measure ℝ≥0}
    (hν : Integrable TauCeti.stieltjesWeight ν) (a b : ℝ≥0) :
    RepresentsBergPick (-(TauCeti.stieltjesExtension ν a b I).re) 0
      ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ) + ν.map (fun x : ℝ≥0 ↦ -(x : ℝ)))
      (fun z : ℂ ↦ -TauCeti.stieltjesExtension ν a b z) := by
  set μ₀ : Measure ℝ := (a : ℝ≥0∞) • Measure.dirac (0 : ℝ) + ν.map (fun x : ℝ≥0 ↦ -(x : ℝ))
  have hmeas_neg : Measurable (fun x : ℝ≥0 ↦ -(x : ℝ)) := by fun_prop
  have hmap_weight : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (ν.map (fun x : ℝ≥0 ↦ -(x : ℝ))) := by
    rw [integrable_map_measure (by fun_prop) hmeas_neg.aemeasurable]
    refine (hν.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have hx : (0 : ℝ) ≤ x := x.coe_nonneg; dsimp only [Function.comp_def]
    rw [Real.norm_of_nonneg (by positivity), TauCeti.stieltjesWeight_apply,
      show (-(x : ℝ)) ^ 2 = (x : ℝ) ^ 2 by ring, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 + (x : ℝ)) * (1 + (x : ℝ))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (2 * (1 + (x : ℝ) ^ 2)) * (1 + (x : ℝ))⁻¹ := mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg ((x : ℝ) - 1 / 4)]) (by positivity)
      _ = (2 * (1 + (x : ℝ))⁻¹) * (1 + (x : ℝ) ^ 2) := by ring
  have hμ₀_weight : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ₀ :=
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top).add_measure hmap_weight
  set f₀ : ℂ → ℂ := fun z ↦ ∫ t : ℝ, bergPickKernel t z ∂μ₀
  have hrep₀ : RepresentsBergPick 0 0 μ₀ f₀ := ⟨le_rfl, hμ₀_weight, fun z _ ↦ by simp [f₀]⟩
  obtain ⟨α, β, μ, hrep⟩ := (isPickFunction_neg_stieltjesExtension hν a b).exists_representsBergPick
  have him_eq : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      ((-TauCeti.stieltjesExtension ν a b ((x : ℂ) + (y : ℂ) * I)).im) / Real.pi =
        (f₀ ((x : ℂ) + (y : ℂ) * I)).im / Real.pi := fun x y hy ↦ by
    have h1 := neg_im_stieltjesExtension_neg_add_div_pi hν a b (-x) hy
    simp only [neg_neg, ofReal_neg, upperHalfPlanePoissonKernel_neg_right, sub_neg_eq_add] at h1
    have h2 := hrep₀.im_div_pi_eq x hy; simp only [zero_mul, zero_div, zero_add] at h2
    have hP_cont : Continuous (fun t : ℝ ↦ upperHalfPlanePoissonKernel y (x - t)) := by
      unfold upperHalfPlanePoissonKernel
      exact continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
    have hP_dirac : Integrable (fun t : ℝ ↦ upperHalfPlanePoissonKernel y (x - t))
        ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
    have hP_map : Integrable (fun t : ℝ ↦ upperHalfPlanePoissonKernel y (x - t))
        (ν.map (fun u : ℝ≥0 ↦ -(u : ℝ))) :=
      (hmap_weight.const_mul ((1 / Real.pi) * y * (2 + (1 + 2 * |x| ^ 2) / y ^ 2))).mono'
        hP_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (by rw [upperHalfPlanePoissonKernel_def]; positivity)]
          exact upperHalfPlanePoissonKernel_le_mul_inv_one_add_sq (abs_nonneg x) le_rfl hy t)
    rw [neg_im, h1, h2,
      show μ₀ = (a : ℝ≥0∞) • Measure.dirac (0 : ℝ) + ν.map (fun u : ℝ≥0 ↦ -(u : ℝ)) from rfl,
      integral_add_measure hP_dirac hP_map, integral_smul_measure, integral_dirac,
      ENNReal.coe_toReal, smul_eq_mul, sub_zero,
      integral_map hmeas_neg.aemeasurable hP_cont.aestronglyMeasurable]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [show (u : ℝ) + x = x - -(u : ℝ) by ring]
  have hμ_eq : μ = μ₀ := by
    have hloc : IsLocallyFiniteMeasure μ := hrep.isLocallyFiniteMeasure
    have hloc₀ : IsLocallyFiniteMeasure μ₀ := hrep₀.isLocallyFiniteMeasure
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g_test ↦
      tendsto_nhds_unique ((hrep.tendsto_integral_im_div_pi_mul (g := ⇑g_test) (by fun_prop)
        g_test.hasCompactSupport).congr' ?_)
        (hrep₀.tendsto_integral_im_div_pi_mul (g := ⇑g_test) (by fun_prop)
          g_test.hasCompactSupport)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; rw [him_eq x hy]
  have hβ_eq : β = 0 := by
    have heq1 := him_eq 0 one_pos
    rw [hrep.im_div_pi_eq 0 one_pos, hrep₀.im_div_pi_eq 0 one_pos, hμ_eq] at heq1
    simp only [mul_one, zero_div, zero_add] at heq1
    exact (div_eq_zero_iff.mp (by linarith : β / Real.pi = 0)).resolve_right Real.pi_ne_zero
  have hα_eq : α = -(TauCeti.stieltjesExtension ν a b I).re := by simpa using hrep.re_I_eq.symm
  rwa [← hα_eq, ← hβ_eq, ← hμ_eq]

/-- **Stieltjes--Perron continuous density recovery on open subsets of `(0, ∞)`.** If `h` is a
Stieltjes representation and `-(Im F(-c + i y)) / π` converges uniformly on compact subsets of an
open set `U ⊆ (0, ∞)` to `φ` as `y → 0⁺`, then `φ` is continuous and nonnegative on `U`, and
`(ν.map NNReal.toReal).restrict U = (volume.restrict U).withDensity (ENNReal.ofReal ∘ φ)`. -/
theorem measure_map_restrict_eq_withDensity_of_tendstoUniformlyOn
    {ν : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ} (h : TauCeti.RepresentsStieltjes ν a b g)
    {U : Set ℝ} (hU : IsOpen U) (hUpos : U ⊆ Ioi 0) {φ : ℝ → ℝ}
    (hconv : ∀ K : Set ℝ, K ⊆ U → IsCompact K →
      TendstoUniformlyOn
        (fun (y : ℝ) (c : ℝ) ↦
          -(TauCeti.stieltjesExtension ν a b ((-c : ℂ) + (y : ℂ) * I)).im / Real.pi)
        φ (𝓝[>] 0) K) :
    ContinuousOn φ U ∧ (∀ c ∈ U, 0 ≤ φ c) ∧
      (ν.map NNReal.toReal).restrict U =
        (volume.restrict U).withDensity (fun c ↦ ENNReal.ofReal (φ c)) := by
  have hrep := representsBergPick_neg_stieltjesExtension h.integrable_weight a b
  set U_neg : Set ℝ := Neg.neg ⁻¹' U
  have hU_neg_open : IsOpen U_neg := hU.preimage continuous_neg
  have hconv_neg : ∀ K : Set ℝ, K ⊆ U_neg → IsCompact K →
      TendstoUniformlyOn
        (fun (y : ℝ) (t : ℝ) ↦
          ((-TauCeti.stieltjesExtension ν a b ((t : ℂ) + (y : ℂ) * I)).im) / Real.pi)
        (fun t : ℝ ↦ φ (-t)) (𝓝[>] 0) K := fun K hKU hKcomp ↦ by
    have hu := hconv (Neg.neg '' K) (by rintro _ ⟨t, htK, rfl⟩; exact hKU htK)
      (hKcomp.image continuous_neg)
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    exact fun ε hε ↦ (hu ε hε).mono fun y hy t htK ↦ by simpa [neg_im] using hy (-t) ⟨t, htK, rfl⟩
  obtain ⟨hψ_cont, hψ_nonneg, hμ_rest⟩ :=
    hrep.measure_restrict_eq_withDensity_of_tendstoUniformlyOn hU_neg_open hconv_neg
  have hφ_cont : ContinuousOn φ U :=
    (hψ_cont.comp continuous_neg.continuousOn (fun c hc ↦ by simpa [U_neg] using hc)).congr
      fun _ _ ↦ by simp
  have hφ_nonneg : ∀ c ∈ U, 0 ≤ φ c := fun c hc ↦ by
    simpa using hψ_nonneg (-c) (by simpa [U_neg] using hc)
  refine ⟨hφ_cont, hφ_nonneg, ?_⟩
  ext S hS
  have hnegS : MeasurableSet (Neg.neg ⁻¹' S) := measurable_neg hS
  have heval := congrArg (fun m : Measure ℝ ↦ m (Neg.neg ⁻¹' S)) hμ_rest
  have h0_notMem : (0 : ℝ) ∉ U_neg := fun h0 ↦ lt_irrefl 0 (hUpos (by simpa [U_neg] using h0))
  have hlhs : (((a : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      ν.map (fun x : ℝ≥0 ↦ -(x : ℝ))).restrict U_neg) (Neg.neg ⁻¹' S) =
      ((ν.map NNReal.toReal).restrict U) S := by
    rw [Measure.restrict_apply hnegS, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, Measure.dirac_apply' _ (hnegS.inter hU_neg_open.measurableSet),
      indicator_of_notMem (fun (h0 : (0 : ℝ) ∈ Neg.neg ⁻¹' S ∩ U_neg) ↦ h0_notMem h0.2),
      smul_zero, zero_add,
      Measure.map_apply (by fun_prop) (hnegS.inter hU_neg_open.measurableSet),
      Measure.restrict_apply hS,
      Measure.map_apply (by fun_prop) (hS.inter hU.measurableSet)]
    congr 1; ext x; simp [U_neg]
  have hrhs : ((volume.restrict U_neg).withDensity (fun t ↦ ENNReal.ofReal (φ (-t))))
      (Neg.neg ⁻¹' S) =
      ((volume.restrict U).withDensity (fun c ↦ ENNReal.ofReal (φ c))) S := by
    rw [withDensity_apply _ hnegS, Measure.restrict_restrict hnegS,
      withDensity_apply _ hS, Measure.restrict_restrict hS,
      ← lintegral_indicator (hS.inter hU.measurableSet),
      ← lintegral_indicator (hnegS.inter hU_neg_open.measurableSet)]
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [measurableEmbedding_neg.lintegral_map]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : -t ∈ S ∩ U
    · rw [indicator_of_mem (show t ∈ Neg.neg ⁻¹' S ∩ U_neg from ⟨ht.1, ht.2⟩), indicator_of_mem ht]
    · rw [indicator_of_notMem (fun h' : t ∈ Neg.neg ⁻¹' S ∩ U_neg ↦ ht ⟨h'.1, h'.2⟩),
        indicator_of_notMem ht]
  exact hlhs.symm.trans (heval.trans hrhs)

/-- **Stieltjes point-mass characterization at `c > 0` (`ℝ≥0` parameter).** For `c : ℝ≥0` with
`0 < c`, `ν.real {c} = m` if and only if `-(y * Im F(-c + i y)) → m` as `y → 0⁺`. -/
theorem measureReal_singleton_eq_iff_tendsto_neg_mul_im
    {ν : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ} (h : TauCeti.RepresentsStieltjes ν a b g)
    {c : ℝ≥0} (hc : 0 < c) {m : ℝ} :
    ν.real {c} = m ↔
      Tendsto (fun y : ℝ ↦
        -(y * (TauCeti.stieltjesExtension ν a b ((-(c : ℝ) : ℂ) + (y : ℂ) * I)).im))
        (𝓝[>] 0) (𝓝 m) := by
  have hrep := representsBergPick_neg_stieltjesExtension h.integrable_weight a b
  have hiff := hrep.measureReal_singleton_eq_iff_tendsto_mul_im (a := -(c : ℝ)) (m := m)
  have hc_ne : (0 : ℝ) ≠ -(c : ℝ) := (neg_ne_zero.mpr (NNReal.coe_pos.mpr hc).ne').symm
  have hsing : ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      ν.map (fun x : ℝ≥0 ↦ -(x : ℝ))).real {-(c : ℝ)} = ν.real {c} := by
    rw [measureReal_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (mem_singleton_iff.not.mpr hc_ne), smul_zero, zero_add,
      Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show (fun x : ℝ≥0 ↦ -(x : ℝ)) ⁻¹' {-(c : ℝ)} = {c} by ext x; simp [NNReal.coe_inj],
      ← measureReal_def]
  rw [← hsing, hiff]
  refine ⟨fun ht ↦ ht.congr fun _ ↦ ?_, fun ht ↦ ht.congr fun _ ↦ ?_⟩ <;> simp [neg_im, mul_neg]

/-- **Stieltjes point-mass characterization at `c > 0` (`ℝ` parameter).** For `c : ℝ` with `0 < c`,
`(ν.map NNReal.toReal).real {c} = m` if and only if `-(y * Im F(-c + i y)) → m` as `y → 0⁺`. -/
theorem measureReal_map_singleton_eq_iff_tendsto_neg_mul_im
    {ν : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ} (h : TauCeti.RepresentsStieltjes ν a b g)
    {c : ℝ} (hc : 0 < c) {m : ℝ} :
    (ν.map NNReal.toReal).real {c} = m ↔
      Tendsto (fun y : ℝ ↦
        -(y * (TauCeti.stieltjesExtension ν a b ((-c : ℂ) + (y : ℂ) * I)).im)) (𝓝[>] 0) (𝓝 m) := by
  let c₀ : ℝ≥0 := Real.toNNReal c
  have hc₀_coe : (c₀ : ℝ) = c := Real.coe_toNNReal c hc.le
  rw [show (ν.map NNReal.toReal).real {c} = ν.real {c₀} by
    rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton c),
      show NNReal.toReal ⁻¹' {c} = {c₀} by ext x; simp [← hc₀_coe, NNReal.coe_inj],
      ← measureReal_def]]
  have hiff := measureReal_singleton_eq_iff_tendsto_neg_mul_im h (Real.toNNReal_pos.mpr hc) (m := m)
  rwa [hc₀_coe] at hiff

/-- **Stieltjes singular-coefficient characterization at `0`.** Since `ν {0} = 0`, `(a : ℝ) = m` if
and only if `-(y * Im F(i y)) → m` as `y → 0⁺`. -/
theorem coe_eq_iff_tendsto_neg_mul_im_zero
    {ν : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ} (h : TauCeti.RepresentsStieltjes ν a b g) {m : ℝ} :
    (a : ℝ) = m ↔
      Tendsto (fun y : ℝ ↦ -(y * (TauCeti.stieltjesExtension ν a b ((y : ℂ) * I)).im))
        (𝓝[>] 0) (𝓝 m) := by
  have hrep := representsBergPick_neg_stieltjesExtension h.integrable_weight a b
  have hiff := hrep.measureReal_singleton_eq_iff_tendsto_mul_im (a := 0) (m := m)
  rw [← show ((a : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      ν.map (fun x : ℝ≥0 ↦ -(x : ℝ))).real {0} = (a : ℝ) by
    rw [measureReal_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      indicator_of_mem (mem_singleton 0), Pi.one_apply, smul_eq_mul, mul_one,
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      show (fun x : ℝ≥0 ↦ -(x : ℝ)) ⁻¹' {(0 : ℝ)} = {0} by ext x; simp [NNReal.coe_eq_zero],
      h.measure_singleton_zero, add_zero, ENNReal.coe_toReal], hiff]
  refine ⟨fun ht ↦ ht.congr fun _ ↦ ?_, fun ht ↦ ht.congr fun _ ↦ ?_⟩ <;> simp [neg_im, mul_neg]

end StieltjesBoundaryRecovery

/-! ### Part 5: Benchmark Witnesses and Sharpness Counterexample -/

section Witnesses

/-- The negated identity `z ↦ -z` is **not** a Pick function on `ℍ`. -/
theorem not_isPickFunction_neg_id : ¬ IsPickFunction (fun z : ℂ ↦ -z) := fun h ↦ by
  have him := h.im_nonneg (by simp [UpperHalfPlane.upperHalfPlaneSet] :
    I ∈ UpperHalfPlane.upperHalfPlaneSet)
  simp only [neg_im, I_im] at him; linarith

/-- The negative reciprocal `z ↦ -z⁻¹` has Berg--Pick representation `(0, 0, δ₀)`, whose vertical
residue `lim_{y → 0⁺} y Im(-(i y)⁻¹) = 1` recovers `(Measure.dirac 0).real {0} = 1`. -/
theorem representsBergPick_neg_inv :
    RepresentsBergPick 0 0 (Measure.dirac 0) (fun z : ℂ ↦ -z⁻¹) ∧
      (Measure.dirac (0 : ℝ)).real {0} = 1 := by
  have hrep : RepresentsBergPick 0 0 (Measure.dirac 0) (fun z : ℂ ↦ -z⁻¹) :=
    ⟨le_rfl, integrable_dirac (by simp), fun _ _ ↦ by simp [integral_dirac]⟩
  refine ⟨hrep, hrep.measureReal_singleton_eq_iff_tendsto_mul_im.mpr
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show -(((0 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ = ((y⁻¹ : ℝ) : ℂ) * I by
    rw [ofReal_zero, zero_add]; push_cast; field_simp [hy0, I_ne_zero]; rw [I_sq]]
  simp [hy.ne']

/-- Scaling by `π > 0`, the function `z ↦ -π / z` has Berg--Pick representation `(0, 0, π • δ₀)`,
whose vertical residue `lim_{y → 0⁺} y Im(-π / (i y)) = π` recovers `(π • δ₀).real {0} = π`. -/
theorem representsBergPick_neg_pi_div :
    RepresentsBergPick 0 0 (ENNReal.ofReal Real.pi • Measure.dirac 0)
      (fun z : ℂ ↦ -(Real.pi : ℂ) / z) ∧
      (ENNReal.ofReal Real.pi • Measure.dirac (0 : ℝ)).real {0} = Real.pi := by
  have hrep : RepresentsBergPick 0 0 (ENNReal.ofReal Real.pi • Measure.dirac 0)
      (fun z : ℂ ↦ -(Real.pi : ℂ) / z) :=
    ⟨le_rfl, (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, fun z _ ↦ by
      rw [ofReal_zero, zero_mul, add_zero, zero_add, integral_smul_measure, integral_dirac,
        bergPickKernel_zero_left, ENNReal.toReal_ofReal Real.pi_pos.le, real_smul]; ring⟩
  refine ⟨hrep, hrep.measureReal_singleton_eq_iff_tendsto_mul_im.mpr
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show -(Real.pi : ℂ) / (((0 : ℝ) : ℂ) + (y : ℂ) * I) = (((Real.pi / y) : ℝ) : ℂ) * I by
    rw [ofReal_zero, zero_add, div_eq_iff (mul_ne_zero hy0 I_ne_zero)]
    push_cast; field_simp [hy0]; rw [I_sq]]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  field_simp [hy.ne']

end Witnesses

end Complex
