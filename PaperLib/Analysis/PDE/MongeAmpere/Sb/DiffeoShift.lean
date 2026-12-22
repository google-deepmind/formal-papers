/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartPullback

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global domain-preserving diffeomorphism shifts and difference-quotient regularity

To bootstrap classical `C^{2,α}` Schauder theory to `C^{3,α}` and `C^{4,α}` on bounded uniformly
convex `C⁵` domains `Ω ⊆ ℝ^{m+1}` (both for linear elliptic operators and for Monge–Ampère), this
module constructs explicit 1-parameter families `Ψ_h` (`|h| ≤ h0`) of global `C⁵` diffeomorphisms
preserving `Ω`, `closure Ω`, and `frontier Ω` without invoking any inverse function theorem:

1. **`DomainShiftFamily` and rank-1 Sherman–Morrison shifts**:
   - `exists_interior_domainShiftFamily`: around any interior point `x₀ ∈ Ω` with
     `closedBall x₀ (2 * r) ⊆ Ω` and any coordinate `k`, `Ψ_h(x) = x + h · η(x) · e_k` has an
     explicit rank-1 Sherman–Morrison derivative inverse `J_h(x) = (DΨ_h(x))⁻¹` and velocity field
     `X(x) = e_k` on `ball x₀ r`.
   - `exists_boundary_domainShiftFamily`: around any boundary point `x₀ ∈ frontier Ω` with a
     `GraphBoundaryChart m 5 Ω x₀` and any tangential index `k ≠ 0`, conjugating the flat shift
     `z ↦ z + h · η(z) · e_k` by `(c.Φ, c.Ψ)` yields a global `C⁵` family preserving `Ω`,
     `closure Ω`, and `frontier Ω`, with explicit inverse `J_h` and velocity `X(c.Φ z) = DΦ(z) e_k`
     on `ball 0 (c.R / 4)`.
2. **Uniform FTC quotient bounds**:
   - `exists_ftc_quotient_bounds` and `DomainShiftFamily.exists_uniform_bounds`: uniform bounds and
     Lipschitz constants on `closure Ω` (independent of `h ∈ [-h0, h0] \ {0}`) for `Ψ_h`, `DΨ_h`,
     `D²Ψ_h`, `J_h`, `h⁻¹ • (DΨ_h - I)`, `h⁻¹ • (J_h - I)`, `h⁻¹ • D²Ψ_h`, and `∂_h Ψ_h`.
   - `DomainShiftFamily.exists_diffQuot_holder_of_c1Alpha`: for any `C^{1,α}(closure Ω)` map `f`,
     the difference quotient `h⁻¹ • (f ∘ Ψ_h - f)` has uniform `C^{0,α}(closure Ω)` bounds linear
     in the `C^{1,α}` bounds of `f`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass dense_open_in_closure)
open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private abbrev prodInr (m : ℕ) : Euc m →L[ℝ] ℝ × Euc m :=
  (0 : Euc m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Euc m))

/-! ## Section 1: Global domain-preserving shift families and Sherman–Morrison inverses -/

section ShiftFamilies

/-- A `C⁵` 1-parameter family of global domain-preserving diffeomorphisms `Ψ h` (`|h| ≤ h0`) on
`ℝ^{m+1}` with `Ψ 0 = id`, mapping `Ω → Ω`, `closure Ω → closure Ω`, and `frontier Ω → frontier Ω`,
together with explicit smooth derivative inverses `J h x = (D_x Ψ h x)⁻¹` and velocity field
`X x = ∂_h|_{h=0} Ψ h x`. -/
structure DomainShiftFamily (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) where
  /-- Positive half-width of the admissible parameter interval `[-h0, h0]`. -/
  h0 : ℝ
  /-- Positivity of `h0`. -/
  h0_pos : 0 < h0
  /-- The 1-parameter shift map `Ψ h : ℝ^{m+1} → ℝ^{m+1}`. -/
  Ψ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Explicit inverse linear map `J h x = (D_x (Ψ h) x)⁻¹`. -/
  J : ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
    (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
  /-- Infinitesimal generator / velocity vector field `X x = ∂_h|_{h=0} Ψ h x`. -/
  X : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Uniform operator-norm bound on `J h x` over `[-h0, h0] × closure Ω`. -/
  boundJ : ℝ
  /-- `Ψ 0 = id`. -/
  Ψ_zero : ∀ x, Ψ 0 x = x
  /-- `J 0 x = id`. -/
  J_zero : ∀ x, J 0 x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  /-- `Ψ h` maps `Ω` into `Ω`. -/
  mapsTo_Ω : ∀ h ∈ Icc (-h0) h0, MapsTo (Ψ h) Ω Ω
  /-- `Ψ h` maps `closure Ω` into `closure Ω`. -/
  mapsTo_closure : ∀ h ∈ Icc (-h0) h0, MapsTo (Ψ h) (closure Ω) (closure Ω)
  /-- `Ψ h` maps `frontier Ω` into `frontier Ω`. -/
  mapsTo_frontier : ∀ h ∈ Icc (-h0) h0, MapsTo (Ψ h) (frontier Ω) (frontier Ω)
  /-- Joint `C⁵` smoothness of `(h, x) ↦ Ψ h x` on `(-2 * h0, 2 * h0) × ℝ^{m+1}`. -/
  contDiffOn_joint :
    ContDiffOn ℝ 5 (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ Ψ p.1 p.2)
      (Ioo (-2 * h0) (2 * h0) ×ˢ univ)
  /-- Uniform norm bound on `J h x` over `[-h0, h0] × closure Ω`. -/
  norm_J_le : ∀ h ∈ Icc (-h0) h0, ∀ x ∈ closure Ω, ‖J h x‖ ≤ boundJ
  /-- Left inverse identity `J h x ∘ D_x (Ψ h) x = id`. -/
  J_comp_fderiv : ∀ h ∈ Icc (-h0) h0, ∀ x,
    (J h x).comp (fderiv ℝ (Ψ h) x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  /-- Right inverse identity `D_x (Ψ h) x ∘ J h x = id`. -/
  fderiv_comp_J : ∀ h ∈ Icc (-h0) h0, ∀ x,
    (fderiv ℝ (Ψ h) x).comp (J h x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  /-- Velocity field identity `∂_h|_{h=0} Ψ h x = X x`. -/
  hasDerivAt_zero : ∀ x, HasDerivAt (fun h ↦ Ψ h x) (X x) 0
  /-- Global `C⁴` smoothness of the velocity field `X`. -/
  contDiff_X : ContDiff ℝ 4 X

@[simp]
theorem DomainShiftFamily.Ψ_zero_apply {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (S : DomainShiftFamily m Ω) (x : EuclideanSpace ℝ (Fin (m + 1))) : S.Ψ 0 x = x :=
  S.Ψ_zero x

@[simp]
theorem DomainShiftFamily.J_zero_apply {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (S : DomainShiftFamily m Ω) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    S.J 0 x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  S.J_zero x

/-- For fixed `h ∈ (-2 * S.h0, 2 * S.h0)`, `S.Ψ h` is globally `C⁵` on `ℝ^{m+1}`. -/
theorem DomainShiftFamily.contDiff_Ψ {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Ioo (-2 * S.h0) (2 * S.h0)) :
    ContDiff ℝ 5 (S.Ψ h) := by
  rw [← contDiffOn_univ]
  have hinj : ContDiff ℝ 5 (fun x : Euc m ↦ (h, x)) := contDiff_const.prodMk contDiff_id
  exact S.contDiffOn_joint.comp hinj.contDiffOn fun x _ ↦ ⟨hh, mem_univ x⟩

/-- Any `h ∈ [-S.h0, S.h0]` lies in the open interval `(-2 * S.h0, 2 * S.h0)`. -/
theorem DomainShiftFamily.mem_Ioo_of_mem_Icc {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0) :
    h ∈ Ioo (-2 * S.h0) (2 * S.h0) :=
  ⟨by linarith [hh.1, S.h0_pos], by linarith [hh.2, S.h0_pos]⟩

/-- Rank-1 coordinate shift `T h z = z + (h * η z) • e_k`. -/
private def rankOneShift {m : ℕ} {c : Euc m} (η : ContDiffBump c) (k : Fin (m + 1))
    (h : ℝ) (z : Euc m) : Euc m :=
  z + (h * η z) • EuclideanSpace.single k 1

/-- Explicit Sherman–Morrison derivative inverse for `rankOneShift η k h`. -/
private def rankOneShiftInv {m : ℕ} {c : Euc m} (η : ContDiffBump c) (k : Fin (m + 1))
    (h : ℝ) (z : Euc m) : Euc m →L[ℝ] Euc m :=
  let ek : Euc m := EuclideanSpace.single k 1
  ContinuousLinearMap.id ℝ (Euc m) -
    (h / (1 + h * fderiv ℝ η z ek)) • (fderiv ℝ η z).smulRight ek

private lemma contDiff_rankOneShift_joint {m : ℕ} {c : Euc m} (η : ContDiffBump c)
    (k : Fin (m + 1)) :
    ContDiff ℝ 5 (fun p : ℝ × Euc m ↦ rankOneShift η k p.1 p.2) := by
  unfold rankOneShift
  exact contDiff_snd.add
    ((contDiff_fst.mul ((η.contDiff (n := 5)).comp contDiff_snd)).smul contDiff_const)

private lemma hasFDerivAt_rankOneShift {m : ℕ} {c : Euc m} (η : ContDiffBump c)
    (k : Fin (m + 1)) (h : ℝ) (z : Euc m) :
    HasFDerivAt (rankOneShift η k h)
      (ContinuousLinearMap.id ℝ (Euc m) +
        h • (fderiv ℝ η z).smulRight (EuclideanSpace.single k 1)) z := by
  unfold rankOneShift
  have hη : HasFDerivAt (fun w ↦ η w) (fderiv ℝ η z) z :=
    (η.contDiffAt (n := 1)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hmul : HasFDerivAt (fun w ↦ h * η w) (h • fderiv ℝ η z) z := hη.const_mul h
  have hsmul : HasFDerivAt (fun w ↦ (h * η w) • EuclideanSpace.single k (1 : ℝ))
      ((h • fderiv ℝ η z).smulRight (EuclideanSpace.single k 1)) z :=
    hmul.smul_const (EuclideanSpace.single k 1)
  have hsum : HasFDerivAt (fun w ↦ w + (h * η w) • EuclideanSpace.single k (1 : ℝ))
      (ContinuousLinearMap.id ℝ (Euc m) +
        (h • fderiv ℝ η z).smulRight (EuclideanSpace.single k 1)) z :=
    (hasFDerivAt_id z).add hsmul
  have heq : ContinuousLinearMap.id ℝ (Euc m) +
      h • (fderiv ℝ η z).smulRight (EuclideanSpace.single k (1 : ℝ)) =
      ContinuousLinearMap.id ℝ (Euc m) +
      (h • fderiv ℝ η z).smulRight (EuclideanSpace.single k 1) := by
    ext w
    simp [ContinuousLinearMap.smulRight_apply, smul_smul]
  rwa [heq]

private lemma rankOneShift_shermanMorrison {m : ℕ} {c : Euc m} (η : ContDiffBump c)
    (k : Fin (m + 1)) {h : ℝ} {z : Euc m}
    (hden : 1 + h * fderiv ℝ η z (EuclideanSpace.single k 1) ≠ 0) :
    (rankOneShiftInv η k h z).comp (fderiv ℝ (rankOneShift η k h) z) =
      ContinuousLinearMap.id ℝ (Euc m) ∧
    (fderiv ℝ (rankOneShift η k h) z).comp (rankOneShiftInv η k h z) =
      ContinuousLinearMap.id ℝ (Euc m) := by
  rw [(hasFDerivAt_rankOneShift η k h z).fderiv]
  constructor
  · ext w i
    simp only [rankOneShiftInv, ContinuousLinearMap.comp_apply, _root_.sub_apply,
      _root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply]
    field_simp [hden]
    ring
  · ext w i
    simp only [rankOneShiftInv, ContinuousLinearMap.comp_apply, _root_.sub_apply,
      _root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply]
    field_simp [hden]
    ring

private lemma exists_fderiv_bump_bound {m : ℕ} {c : Euc m} (η : ContDiffBump c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Euc m, ‖fderiv ℝ η x‖ ≤ M := by
  have hcont : Continuous (fun x : Euc m ↦ ‖fderiv ℝ η x‖) :=
    ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall c η.rOut).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0 + 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall c η.rOut
  · have h1 : ‖fderiv ℝ η x‖ ≤ M₀ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₀ x hx
    linarith [le_max_left M₀ 0]
  · have hzero : fderiv ℝ η x = 0 := by
      have hev : Filter.EventuallyEq (𝓝 x) (fun y ↦ η y) (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hx] with y hy
        exact η.zero_of_le_dist (not_le.1 hy).le
      rw [hev.fderiv_eq, fderiv_const_apply]
    rw [hzero, norm_zero]
    positivity

private lemma norm_rankOneShiftInv_le {m : ℕ} {c : Euc m} (η : ContDiffBump c) (k : Fin (m + 1))
    {M h0 h : ℝ} (hM : ∀ x, ‖fderiv ℝ η x‖ ≤ M) (hsmall : 2 * h0 * M ≤ 1 / 2)
    (h0_pos : 0 < h0) (hh : h ∈ Icc (-h0) h0) (z : Euc m) :
    ‖rankOneShiftInv η k h z‖ ≤ 2 ∧
      1 / 2 ≤ 1 + h * fderiv ℝ η z (EuclideanSpace.single k 1) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM z)
  have habs_h : |h| ≤ h0 := abs_le.2 hh
  let ek : Euc m := EuclideanSpace.single k (1 : ℝ)
  have hek : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
  have hℓ : |fderiv ℝ η z ek| ≤ M := by
    have h1 := (fderiv ℝ η z).le_opNorm ek
    rw [hek, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans (hM z)
  have hprod : |h * fderiv ℝ η z ek| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |h| * |fderiv ℝ η z ek|
        ≤ h0 * M := mul_le_mul habs_h hℓ (abs_nonneg _) h0_pos.le
      _ ≤ 1 / 4 := by linarith
  have hden : 1 / 2 ≤ 1 + h * fderiv ℝ η z ek := by
    linarith [(abs_le.1 hprod).1]
  refine ⟨?_, hden⟩
  unfold rankOneShiftInv
  change ‖ContinuousLinearMap.id ℝ (Euc m) -
      (h / (1 + h * fderiv ℝ η z ek)) • (fderiv ℝ η z).smulRight ek‖ ≤ 2
  have hsr : ‖(fderiv ℝ η z).smulRight ek‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun w ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, hek, mul_one, Real.norm_eq_abs]
    have h1 := (fderiv ℝ η z).le_opNorm w
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg w))
  have hfrac : |h / (1 + h * fderiv ℝ η z ek)| ≤ 2 * h0 := by
    rw [abs_div, abs_of_pos (show 0 < 1 + h * fderiv ℝ η z ek by linarith)]
    calc |h| / (1 + h * fderiv ℝ η z ek)
        ≤ h0 / (1 / 2) := div_le_div₀ h0_pos.le habs_h (by norm_num) hden
      _ = 2 * h0 := by ring
  calc ‖ContinuousLinearMap.id ℝ (Euc m) -
          (h / (1 + h * fderiv ℝ η z ek)) • (fderiv ℝ η z).smulRight ek‖
      ≤ ‖ContinuousLinearMap.id ℝ (Euc m)‖ +
          ‖(h / (1 + h * fderiv ℝ η z ek)) • (fderiv ℝ η z).smulRight ek‖ := norm_sub_le _ _
    _ ≤ 1 + |h / (1 + h * fderiv ℝ η z ek)| * ‖(fderiv ℝ η z).smulRight ek‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ ≤ 1 + (2 * h0) * M := by
        gcongr
    _ ≤ 2 := by linarith

/-- **Interior shift family**: around `x₀ ∈ Ω` with `closedBall x₀ (2 * r) ⊆ Ω` (`r > 0`) and any
coordinate `k`, there exists a `DomainShiftFamily m Ω` whose velocity field `X` equals the standard
basis vector `e_k` identically on `ball x₀ r`. -/
theorem exists_interior_domainShiftFamily {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ (2 * r) ⊆ Ω) (k : Fin (m + 1)) :
    ∃ S : DomainShiftFamily m Ω, ∀ x ∈ ball x₀ r, S.X x = EuclideanSpace.single k 1 := by
  let η : ContDiffBump x₀ :=
    { rIn := r
      rOut := 3 * r / 2
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  obtain ⟨M, hM_pos, hM⟩ := exists_fderiv_bump_bound η
  let h0 : ℝ := min (r / 8) (1 / (4 * M))
  have hh0_pos : 0 < h0 := lt_min (by positivity) (by positivity)
  have hsmall : 2 * h0 * M ≤ 1 / 2 := by
    have h1 : h0 ≤ 1 / (4 * M) := min_le_right _ _
    have h2 : 2 * h0 * M ≤ 2 * (1 / (4 * M)) * M := by gcongr
    have h3 : 2 * (1 / (4 * M)) * M = 1 / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  have hball_maps : ∀ h ∈ Icc (-h0) h0, ∀ x ∈ ball x₀ (3 * r / 2),
      rankOneShift η k h x ∈ Ω := fun h hh x hx ↦ by
    apply hsub
    rw [mem_closedBall, dist_eq_norm]
    have hx' : ‖x - x₀‖ < 3 * r / 2 := by simpa [mem_ball, dist_eq_norm] using hx
    have hη_le : |η x| ≤ 1 := by
      rw [abs_of_nonneg η.nonneg]; exact η.le_one
    have habs_h : |h| ≤ r / 8 := (abs_le.2 hh).trans (min_le_left _ _)
    have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have hstep : rankOneShift η k h x - x₀ = (x - x₀) + (h * η x) • EuclideanSpace.single k 1 := by
      simp [rankOneShift]; abel
    rw [hstep]
    calc ‖(x - x₀) + (h * η x) • EuclideanSpace.single k 1‖
        ≤ ‖x - x₀‖ + ‖(h * η x) • EuclideanSpace.single k 1‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |h| * |η x| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hek, mul_one]
      _ ≤ ‖x - x₀‖ + (r / 8) * 1 := by
          gcongr
      _ ≤ 2 * r := by linarith
  have hfix_out : ∀ h x, x ∉ ball x₀ (3 * r / 2) → rankOneShift η k h x = x := fun h x hx ↦ by
    have hdist : η.rOut ≤ dist x x₀ := not_lt.1 (by simpa [mem_ball, η] using hx)
    simp [rankOneShift, η.zero_of_le_dist hdist]
  let S : DomainShiftFamily m Ω :=
    { h0 := h0
      h0_pos := hh0_pos
      Ψ := rankOneShift η k
      J := rankOneShiftInv η k
      X := fun x ↦ η x • EuclideanSpace.single k 1
      boundJ := 2
      Ψ_zero := fun x ↦ by simp [rankOneShift]
      J_zero := fun x ↦ by simp [rankOneShiftInv]
      mapsTo_Ω := fun h hh x hx ↦ by
        by_cases hxb : x ∈ ball x₀ (3 * r / 2)
        · exact hball_maps h hh x hxb
        · rwa [hfix_out h x hxb]
      mapsTo_closure := fun h hh x hx ↦ by
        by_cases hxb : x ∈ ball x₀ (3 * r / 2)
        · exact subset_closure (hball_maps h hh x hxb)
        · rwa [hfix_out h x hxb]
      mapsTo_frontier := fun h hh x hx ↦ by
        have hnot : x ∉ ball x₀ (3 * r / 2) := fun hxb ↦ by
          have hxΩ : x ∈ Ω := hsub (ball_subset_closedBall
            (ball_subset_ball (by linarith) hxb))
          exact hx.2 (by rwa [hΩ_open.interior_eq])
        rwa [hfix_out h x hnot]
      contDiffOn_joint := (contDiff_rankOneShift_joint η k).contDiffOn
      norm_J_le := fun h hh x _ ↦ (norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh x).1
      J_comp_fderiv := fun h hh x ↦
        (rankOneShift_shermanMorrison η k
          (by linarith [(norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh x).2])).1
      fderiv_comp_J := fun h hh x ↦
        (rankOneShift_shermanMorrison η k
          (by linarith [(norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh x).2])).2
      hasDerivAt_zero := fun x ↦ by
        unfold rankOneShift
        have h1 : HasDerivAt (fun h : ℝ ↦ h * η x) (1 * η x) 0 := (hasDerivAt_id 0).mul_const (η x)
        rw [one_mul] at h1
        exact (h1.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
      contDiff_X := (η.contDiff (n := 4)).smul contDiff_const }
  refine ⟨S, fun x hx ↦ ?_⟩
  change η x • EuclideanSpace.single k 1 = EuclideanSpace.single k 1
  rw [η.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]

/-- **Boundary tangential shift family**: given `c : GraphBoundaryChart m 5 Ω x₀` and any tangential
index `k ≠ 0`, conjugating the flat shift `z ↦ z + h · η(z) · e_k` by `(c.Φ, c.Ψ)` produces a global
`C⁵` `DomainShiftFamily m Ω` whose velocity field satisfies `S.X (c.Φ z) = DΦ(z) e_k` for all
`z ∈ ball 0 (c.R / 4)` and vanishes outside `c.V`. -/
theorem exists_boundary_domainShiftFamily {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {k : Fin (m + 1)} (hk : k ≠ 0) :
    ∃ S : DomainShiftFamily m Ω,
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (c.R / 4),
        S.X (c.Φ z) = fderiv ℝ c.Φ z (EuclideanSpace.single k 1)) ∧
      (∀ x, x ∉ c.V → S.X x = 0) := by
  classical
  let η : ContDiffBump (0 : Euc m) :=
    { rIn := c.R / 4
      rOut := c.R / 2
      rIn_pos := by linarith [c.R_pos]
      rIn_lt_rOut := by linarith [c.R_pos] }
  obtain ⟨M, hM_pos, hM⟩ := exists_fderiv_bump_bound η
  let h0 : ℝ := min (c.R / 8) (1 / (4 * M))
  have hh0_pos : 0 < h0 := lt_min (by linarith [c.R_pos]) (by positivity)
  have hsmall : 2 * h0 * M ≤ 1 / 2 := by
    have h1 : h0 ≤ 1 / (4 * M) := min_le_right _ _
    have h2 : 2 * h0 * M ≤ 2 * (1 / (4 * M)) * M := by gcongr
    have h3 : 2 * (1 / (4 * M)) * M = 1 / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  let T : ℝ → Euc m → Euc m := rankOneShift η k
  let JT : ℝ → Euc m → (Euc m →L[ℝ] Euc m) := rankOneShiftInv η k
  have hT_maps : ∀ h ∈ Ioo (-2 * h0) (2 * h0), MapsTo (T h) (ball 0 c.R) (ball 0 c.R) := by
    intro h hh z hz
    by_cases hzb : z ∈ ball (0 : Euc m) (c.R / 2)
    · rw [mem_ball, dist_zero_right]
      have hz' : ‖z‖ < c.R / 2 := by simpa [mem_ball, dist_zero_right] using hzb
      have habs_h : |h| < c.R / 4 := by
        have h1 : |h| < 2 * h0 := abs_lt.2 ⟨by linarith [hh.1], hh.2⟩
        have h2 : h0 ≤ c.R / 8 := min_le_left _ _
        linarith
      have hη_le : |η z| ≤ 1 := by rw [abs_of_nonneg η.nonneg]; exact η.le_one
      have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      calc ‖z + (h * η z) • EuclideanSpace.single k 1‖
          ≤ ‖z‖ + ‖(h * η z) • EuclideanSpace.single k 1‖ := norm_add_le _ _
        _ = ‖z‖ + |h| * |η z| := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hek, mul_one]
        _ ≤ ‖z‖ + |h| * 1 := by gcongr
        _ < c.R := by linarith [c.R_pos]
    · have hdist : η.rOut ≤ dist z 0 := not_lt.1 (by simpa [mem_ball, η] using hzb)
      simpa [T, rankOneShift, η.zero_of_le_dist hdist] using hz
  have hT_coord0 : ∀ h z, (T h z) 0 = z 0 := fun h z ↦ by
    simp [T, rankOneShift, hk.symm]
  have hT_fix_out : ∀ h z, z ∉ ball (0 : Euc m) (c.R / 2) → T h z = z := fun h z hz ↦ by
    have hdist : η.rOut ≤ dist z 0 := not_lt.1 (by simpa [mem_ball, η] using hz)
    simp [T, rankOneShift, η.zero_of_le_dist hdist]
  let Ψ : ℝ → Euc m → Euc m := fun h x ↦ if x ∈ c.V then c.Φ (T h (c.Ψ x)) else x
  let K : Set (Euc m) := c.Φ '' closedBall (0 : Euc m) (c.R / 2)
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : Euc m) (c.R / 2)).image_of_continuousOn
      (c.contDiffOn_Φ.continuousOn.mono
        (closedBall_subset_ball (by linarith [c.R_pos])))).isClosed
  have hΨ_eq_id_compl : ∀ h, ∀ x ∈ Kᶜ, Ψ h x = x := fun h x hx ↦ by
    dsimp only [Ψ]
    split_ifs with hxV
    · have hnot : c.Ψ x ∉ ball (0 : Euc m) (c.R / 2) := fun hmem ↦
        hx ⟨c.Ψ x, ball_subset_closedBall hmem, c.rightInvOn hxV⟩
      rw [hT_fix_out h (c.Ψ x) hnot, c.rightInvOn hxV]
    · rfl
  have hΨ_joint : ContDiffOn ℝ 5 (fun p : ℝ × Euc m ↦ Ψ p.1 p.2)
      (Ioo (-2 * h0) (2 * h0) ×ˢ univ) := by
    intro ⟨h, x⟩ ⟨hh, _⟩
    by_cases hxV : x ∈ c.V
    · have hopen : IsOpen (Ioo (-2 * h0) (2 * h0) ×ˢ c.V) := isOpen_Ioo.prod c.isOpen_V
      have heq : EqOn (fun p : ℝ × Euc m ↦ Ψ p.1 p.2)
          (fun p : ℝ × Euc m ↦ c.Φ (T p.1 (c.Ψ p.2))) (Ioo (-2 * h0) (2 * h0) ×ˢ c.V) :=
        fun p hp ↦ by simp only [Ψ, hp.2, ↓reduceIte]
      have hcd_loc : ContDiffOn ℝ 5 (fun p : ℝ × Euc m ↦ c.Φ (T p.1 (c.Ψ p.2)))
          (Ioo (-2 * h0) (2 * h0) ×ˢ c.V) := by
        have hΨ_cd : ContDiffOn ℝ 5 (fun p : ℝ × Euc m ↦ (p.1, c.Ψ p.2))
            (Ioo (-2 * h0) (2 * h0) ×ˢ c.V) :=
          contDiffOn_fst.prodMk (c.contDiffOn_Ψ.comp contDiffOn_snd (fun _ hp ↦ hp.2))
        have hT_cd : ContDiffOn ℝ 5 (fun p : ℝ × Euc m ↦ T p.1 (c.Ψ p.2))
            (Ioo (-2 * h0) (2 * h0) ×ˢ c.V) :=
          (contDiff_rankOneShift_joint η k).contDiffOn.comp hΨ_cd (mapsTo_univ _ _)
        exact c.contDiffOn_Φ.comp hT_cd fun p hp ↦ hT_maps p.1 hp.1 (c.mapsTo_Ψ hp.2)
      exact ((hcd_loc.congr heq).contDiffAt (hopen.mem_nhds ⟨hh, hxV⟩)).contDiffWithinAt
    · have hxK : x ∈ Kᶜ := fun ⟨z, hz, hzx⟩ ↦
        hxV (hzx ▸ c.mapsTo_Φ (closedBall_subset_ball (by linarith [c.R_pos]) hz))
      have hopen : IsOpen (Ioo (-2 * h0) (2 * h0) ×ˢ Kᶜ) := isOpen_Ioo.prod hK_closed.isOpen_compl
      have heq : EqOn (fun p : ℝ × Euc m ↦ Ψ p.1 p.2) (fun p : ℝ × Euc m ↦ p.2)
          (Ioo (-2 * h0) (2 * h0) ×ˢ Kᶜ) := fun p hp ↦ hΨ_eq_id_compl p.1 p.2 hp.2
      exact ((contDiffOn_snd.congr heq).contDiffAt (hopen.mem_nhds ⟨hh, hxK⟩)).contDiffWithinAt
  -- Explicit inverse `J h x`.
  let J : ℝ → Euc m → (Euc m →L[ℝ] Euc m) := fun h x ↦
    if x ∈ c.V then
      (fderiv ℝ c.Φ (c.Ψ x)).comp ((JT h (c.Ψ x)).comp (fderiv ℝ c.Ψ (Ψ h x)))
    else ContinuousLinearMap.id ℝ (Euc m)
  have hDΦ_comp_DΨ : ∀ y ∈ c.V,
      (fderiv ℝ c.Φ (c.Ψ y)).comp (fderiv ℝ c.Ψ y) = ContinuousLinearMap.id ℝ (Euc m) := by
    intro y hy
    have hΦd := ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero (c.Ψ y)
      (c.mapsTo_Ψ hy)).differentiableAt (isOpen_ball.mem_nhds (c.mapsTo_Ψ hy))
    have hΨd := ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero y
      hy).differentiableAt (c.isOpen_V.mem_nhds hy)
    have hcomp := (hΦd.hasFDerivAt.comp y hΨd.hasFDerivAt).fderiv
    have hev : Filter.EventuallyEq (𝓝 y) (c.Φ ∘ c.Ψ) id :=
      Filter.eventually_of_mem (c.isOpen_V.mem_nhds hy) fun w hw ↦ c.rightInvOn hw
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm
  have hDΨ_comp_DΦ : ∀ z ∈ ball (0 : Euc m) c.R,
      (fderiv ℝ c.Ψ (c.Φ z)).comp (fderiv ℝ c.Φ z) = ContinuousLinearMap.id ℝ (Euc m) := by
    intro z hz
    have hΨd := ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero (c.Φ z)
      (c.mapsTo_Φ hz)).differentiableAt (c.isOpen_V.mem_nhds (c.mapsTo_Φ hz))
    have hΦd := ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
      hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcomp := (hΨd.hasFDerivAt.comp z hΦd.hasFDerivAt).fderiv
    have hev : Filter.EventuallyEq (𝓝 z) (c.Ψ ∘ c.Φ) id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ c.leftInvOn hw
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact hcomp.symm
  have hfderiv_Ψ : ∀ h ∈ Icc (-h0) h0, ∀ x,
      fderiv ℝ (Ψ h) x =
        if x ∈ c.V then
          (fderiv ℝ c.Φ (T h (c.Ψ x))).comp ((fderiv ℝ (T h) (c.Ψ x)).comp (fderiv ℝ c.Ψ x))
        else ContinuousLinearMap.id ℝ (Euc m) := by
    intro h hh x
    have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    split_ifs with hxV
    · have hev : Filter.EventuallyEq (𝓝 x) (Ψ h) (fun y ↦ c.Φ (T h (c.Ψ y))) :=
        Filter.eventually_of_mem (c.isOpen_V.mem_nhds hxV) fun y hy ↦ by
          simp only [Ψ, hy, ↓reduceIte]
      rw [hev.fderiv_eq]
      have hΨd := ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero x
        hxV).differentiableAt (c.isOpen_V.mem_nhds hxV)
      have hTd := (hasFDerivAt_rankOneShift η k h (c.Ψ x)).differentiableAt
      have hΦd := ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero
        (T h (c.Ψ x)) (hT_maps h hh_oo (c.mapsTo_Ψ hxV))).differentiableAt
        (isOpen_ball.mem_nhds (hT_maps h hh_oo (c.mapsTo_Ψ hxV)))
      exact (hΦd.hasFDerivAt.comp x (hTd.hasFDerivAt.comp x hΨd.hasFDerivAt)).fderiv
    · have hxK : x ∈ Kᶜ := fun ⟨z, hz, hzx⟩ ↦
        hxV (hzx ▸ c.mapsTo_Φ (closedBall_subset_ball (by linarith [c.R_pos]) hz))
      have hev : Filter.EventuallyEq (𝓝 x) (Ψ h) id :=
        Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxK) fun y hy ↦
          hΨ_eq_id_compl h y hy
      rw [hev.fderiv_eq, fderiv_id]
  let X : Euc m → Euc m := fun x ↦
    if x ∈ c.V then η (c.Ψ x) • fderiv ℝ c.Φ (c.Ψ x) (EuclideanSpace.single k 1) else 0
  have hX_zero_compl : ∀ x ∈ Kᶜ, X x = 0 := fun x hx ↦ by
    dsimp only [X]
    split_ifs with hxV
    · have hnot : c.Ψ x ∉ ball (0 : Euc m) (c.R / 2) := fun hmem ↦
        hx ⟨c.Ψ x, ball_subset_closedBall hmem, c.rightInvOn hxV⟩
      have hdist : η.rOut ≤ dist (c.Ψ x) 0 := not_lt.1 (by simpa [mem_ball, η] using hnot)
      simp [η.zero_of_le_dist hdist]
    · rfl
  have hX_cd : ContDiff ℝ 4 X := by
    rw [← contDiffOn_univ]
    intro x _
    by_cases hxV : x ∈ c.V
    · have heq : EqOn X (fun y ↦ η (c.Ψ y) • fderiv ℝ c.Φ (c.Ψ y) (EuclideanSpace.single k 1))
          c.V := fun y hy ↦ by simp only [X, hy, ↓reduceIte]
      have hDΦ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
        c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
      have hev_cd : ContDiff ℝ 4
          (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single k (1 : ℝ)) :
            (Euc m →L[ℝ] Euc m) → Euc m) :=
        (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single k (1 : ℝ))).contDiff
      have hloc : ContDiffOn ℝ 4
          (fun y ↦ η (c.Ψ y) • fderiv ℝ c.Φ (c.Ψ y) (EuclideanSpace.single k 1)) c.V :=
        ((η.contDiff (n := 4)).comp_contDiffOn (c.contDiffOn_Ψ.of_le (by norm_num))).smul
          (hev_cd.comp_contDiffOn
            (hDΦ_cd.comp (c.contDiffOn_Ψ.of_le (by norm_num)) c.mapsTo_Ψ))
      exact ((hloc.congr heq).contDiffAt (c.isOpen_V.mem_nhds hxV)).contDiffWithinAt
    · have hxK : x ∈ Kᶜ := fun ⟨z, hz, hzx⟩ ↦
        hxV (hzx ▸ c.mapsTo_Φ (closedBall_subset_ball (by linarith [c.R_pos]) hz))
      have heq : EqOn X (fun _ ↦ (0 : Euc m)) Kᶜ := fun y hy ↦ hX_zero_compl y hy
      exact ((contDiffOn_const.congr heq).contDiffAt
        (hK_closed.isOpen_compl.mem_nhds hxK)).contDiffWithinAt
  have hM_J_nn : 0 ≤ max 1 (max c.L 0 * (2 * max c.L' 0)) := le_trans zero_le_one (le_max_left _ _)
  let S : DomainShiftFamily m Ω :=
    { h0 := h0
      h0_pos := hh0_pos
      Ψ := Ψ
      J := J
      X := X
      boundJ := max 1 (max c.L 0 * (2 * max c.L' 0))
      Ψ_zero := fun x ↦ by
        dsimp only [Ψ]
        split_ifs with hxV
        · simp only [T, rankOneShift, zero_mul, zero_smul, add_zero, c.rightInvOn hxV]
        · rfl
      J_zero := fun x ↦ by
        dsimp only [J]
        split_ifs with hxV
        · have hΨ0 : Ψ 0 x = x := by
            simp only [Ψ, hxV, ↓reduceIte, T, rankOneShift, zero_mul, zero_smul, add_zero,
              c.rightInvOn hxV]
          rw [hΨ0]
          simp only [JT, rankOneShiftInv, zero_div, zero_smul, sub_zero,
            ContinuousLinearMap.id_comp, hDΦ_comp_DΨ x hxV]
        · rfl
      mapsTo_Ω := fun h hh x hx ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        dsimp only [Ψ]
        split_ifs with hxV
        · have hzR : c.Ψ x ∈ ball (0 : Euc m) c.R := c.mapsTo_Ψ hxV
          have hTR : T h (c.Ψ x) ∈ ball (0 : Euc m) c.R := hT_maps h hh_oo hzR
          rw [c.mem_Ω_iff _ hTR, hT_coord0]
          exact (c.mem_Ω_iff _ hzR).1 (by rwa [c.rightInvOn hxV])
        · exact hx
      mapsTo_closure := fun h hh x hx ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        dsimp only [Ψ]
        split_ifs with hxV
        · have hzR : c.Ψ x ∈ ball (0 : Euc m) c.R := c.mapsTo_Ψ hxV
          have hTR : T h (c.Ψ x) ∈ ball (0 : Euc m) c.R := hT_maps h hh_oo hzR
          rw [c.mem_closure_iff hTR, hT_coord0]
          exact (c.mem_closure_iff hzR).1 (by rwa [c.rightInvOn hxV])
        · exact hx
      mapsTo_frontier := fun h hh x hx ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        dsimp only [Ψ]
        split_ifs with hxV
        · have hzR : c.Ψ x ∈ ball (0 : Euc m) c.R := c.mapsTo_Ψ hxV
          have hTR : T h (c.Ψ x) ∈ ball (0 : Euc m) c.R := hT_maps h hh_oo hzR
          have hcl : c.Φ (T h (c.Ψ x)) ∈ closure Ω := by
            rw [c.mem_closure_iff hTR, hT_coord0]
            exact (c.mem_closure_iff hzR).1 (by rw [c.rightInvOn hxV]; exact hx.1)
          have hnot : c.Φ (T h (c.Ψ x)) ∉ Ω := by
            intro hmem
            have hpos : 0 < (c.Ψ x) 0 := by
              rw [← hT_coord0 h (c.Ψ x)]
              exact (c.mem_Ω_iff _ hTR).1 hmem
            have hxΩ : x ∈ Ω := by
              rw [← c.rightInvOn hxV]
              exact (c.mem_Ω_iff _ hzR).2 hpos
            exact hx.2 (by rwa [hΩ.isOpen.interior_eq])
          exact ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
        · exact hx
      contDiffOn_joint := hΨ_joint
      norm_J_le := fun h hh x _ ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        dsimp only [J]
        split_ifs with hxV
        · have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ c.Φ (c.Ψ x))
            ((JT h (c.Ψ x)).comp (fderiv ℝ c.Ψ (Ψ h x)))
          have h2 := ContinuousLinearMap.opNorm_comp_le (JT h (c.Ψ x)) (fderiv ℝ c.Ψ (Ψ h x))
          have hΦn : ‖fderiv ℝ c.Φ (c.Ψ x)‖ ≤ max c.L 0 :=
            (c.norm_fderiv_Φ_le (c.Ψ x) (c.mapsTo_Ψ hxV)).trans (le_max_left _ _)
          have hJTn : ‖JT h (c.Ψ x)‖ ≤ 2 :=
            (norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh (c.Ψ x)).1
          have hΨV : Ψ h x ∈ c.V := by
            simp only [Ψ, hxV, ↓reduceIte]
            exact c.mapsTo_Φ (hT_maps h hh_oo (c.mapsTo_Ψ hxV))
          have hΨn : ‖fderiv ℝ c.Ψ (Ψ h x)‖ ≤ max c.L' 0 :=
            (c.norm_fderiv_Ψ_le (Ψ h x) hΨV).trans (le_max_left _ _)
          have h3 : ‖(JT h (c.Ψ x)).comp (fderiv ℝ c.Ψ (Ψ h x))‖ ≤ 2 * max c.L' 0 :=
            h2.trans (mul_le_mul hJTn hΨn (norm_nonneg _) (by norm_num))
          exact (h1.trans (mul_le_mul hΦn h3 (norm_nonneg _) (le_max_right _ _))).trans
            (le_max_right _ _)
        · exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
      J_comp_fderiv := fun h hh x ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        rw [hfderiv_Ψ h hh x]
        dsimp only [J]
        split_ifs with hxV
        · have hΨeq : Ψ h x = c.Φ (T h (c.Ψ x)) := by simp only [Ψ, hxV, ↓reduceIte]
          rw [hΨeq]
          have hTR : T h (c.Ψ x) ∈ ball (0 : Euc m) c.R := hT_maps h hh_oo (c.mapsTo_Ψ hxV)
          have hsm := (rankOneShift_shermanMorrison η k (h := h) (z := c.Ψ x)
            (by linarith [(norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh (c.Ψ x)).2])).1
          calc (fderiv ℝ c.Φ (c.Ψ x)).comp (((JT h (c.Ψ x)).comp
                  (fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x))))).comp
                  ((fderiv ℝ c.Φ (T h (c.Ψ x))).comp
                    ((fderiv ℝ (T h) (c.Ψ x)).comp (fderiv ℝ c.Ψ x))))
              = (fderiv ℝ c.Φ (c.Ψ x)).comp ((JT h (c.Ψ x)).comp
                  (((fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x)))).comp (fderiv ℝ c.Φ (T h (c.Ψ x)))).comp
                    ((fderiv ℝ (T h) (c.Ψ x)).comp (fderiv ℝ c.Ψ x)))) := by
                  simp only [ContinuousLinearMap.comp_assoc]
            _ = (fderiv ℝ c.Φ (c.Ψ x)).comp (((JT h (c.Ψ x)).comp
                  (fderiv ℝ (T h) (c.Ψ x))).comp (fderiv ℝ c.Ψ x)) := by
                  rw [hDΨ_comp_DΦ _ hTR, ContinuousLinearMap.id_comp,
                    ContinuousLinearMap.comp_assoc]
            _ = (fderiv ℝ c.Φ (c.Ψ x)).comp (fderiv ℝ c.Ψ x) := by
                  rw [hsm, ContinuousLinearMap.id_comp]
            _ = ContinuousLinearMap.id ℝ (Euc m) := hDΦ_comp_DΨ x hxV
        · exact ContinuousLinearMap.id_comp _
      fderiv_comp_J := fun h hh x ↦ by
        have hh_oo : h ∈ Ioo (-2 * h0) (2 * h0) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        rw [hfderiv_Ψ h hh x]
        dsimp only [J]
        split_ifs with hxV
        · have hΨeq : Ψ h x = c.Φ (T h (c.Ψ x)) := by simp only [Ψ, hxV, ↓reduceIte]
          rw [hΨeq]
          have hTR : T h (c.Ψ x) ∈ ball (0 : Euc m) c.R := hT_maps h hh_oo (c.mapsTo_Ψ hxV)
          have hΨV : c.Φ (T h (c.Ψ x)) ∈ c.V := c.mapsTo_Φ hTR
          have hsm := (rankOneShift_shermanMorrison η k (h := h) (z := c.Ψ x)
            (by linarith [(norm_rankOneShiftInv_le η k hM hsmall hh0_pos hh (c.Ψ x)).2])).2
          calc ((fderiv ℝ c.Φ (T h (c.Ψ x))).comp
                  ((fderiv ℝ (T h) (c.Ψ x)).comp (fderiv ℝ c.Ψ x))).comp
                ((fderiv ℝ c.Φ (c.Ψ x)).comp ((JT h (c.Ψ x)).comp
                  (fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x))))))
              = (fderiv ℝ c.Φ (T h (c.Ψ x))).comp ((fderiv ℝ (T h) (c.Ψ x)).comp
                  (((fderiv ℝ c.Ψ x).comp (fderiv ℝ c.Φ (c.Ψ x))).comp
                    ((JT h (c.Ψ x)).comp (fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x))))))) := by
                  simp only [ContinuousLinearMap.comp_assoc]
            _ = (fderiv ℝ c.Φ (T h (c.Ψ x))).comp (((fderiv ℝ (T h) (c.Ψ x)).comp
                  (JT h (c.Ψ x))).comp (fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x))))) := by
                  have hlinv : (fderiv ℝ c.Ψ x).comp (fderiv ℝ c.Φ (c.Ψ x)) =
                      ContinuousLinearMap.id ℝ (Euc m) := by
                    have h := hDΨ_comp_DΦ (c.Ψ x) (c.mapsTo_Ψ hxV)
                    rwa [c.rightInvOn hxV] at h
                  rw [hlinv, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
            _ = (fderiv ℝ c.Φ (T h (c.Ψ x))).comp (fderiv ℝ c.Ψ (c.Φ (T h (c.Ψ x)))) := by
                  rw [hsm, ContinuousLinearMap.id_comp]
            _ = ContinuousLinearMap.id ℝ (Euc m) := by
                  have h := hDΦ_comp_DΨ (c.Φ (T h (c.Ψ x))) hΨV
                  rwa [c.leftInvOn hTR] at h
        · exact ContinuousLinearMap.id_comp _
      hasDerivAt_zero := fun x ↦ by
        by_cases hxV : x ∈ c.V
        · simp only [Ψ, X, hxV, ↓reduceIte]
          have hTd : HasDerivAt (fun h : ℝ ↦ T h (c.Ψ x))
              (η (c.Ψ x) • EuclideanSpace.single k (1 : ℝ)) 0 := by
            unfold T rankOneShift
            have h1 : HasDerivAt (fun h : ℝ ↦ h * η (c.Ψ x)) (1 * η (c.Ψ x)) 0 :=
              (hasDerivAt_id 0).mul_const (η (c.Ψ x))
            rw [one_mul] at h1
            exact (h1.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add (c.Ψ x)
          have hT0 : T 0 (c.Ψ x) = c.Ψ x := by simp [T, rankOneShift]
          have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ (c.Ψ x)) (T 0 (c.Ψ x)) := by
            rw [hT0]
            exact (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero (c.Ψ x)
              (c.mapsTo_Ψ hxV)).differentiableAt
              (isOpen_ball.mem_nhds (c.mapsTo_Ψ hxV))).hasFDerivAt
          have hcomp : HasDerivAt (fun h ↦ c.Φ (T h (c.Ψ x)))
              (fderiv ℝ c.Φ (c.Ψ x) (η (c.Ψ x) • EuclideanSpace.single k (1 : ℝ))) 0 :=
            hΦd.comp_hasDerivAt 0 hTd
          simpa only [map_smul] using hcomp
        · simp only [Ψ, X, hxV, ↓reduceIte]
          exact hasDerivAt_const (0 : ℝ) x
      contDiff_X := hX_cd }
  refine ⟨S, ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hzR : z ∈ ball (0 : Euc m) c.R := ball_subset_ball (by linarith [c.R_pos]) hz
    have hΦV : c.Φ z ∈ c.V := c.mapsTo_Φ hzR
    change (if c.Φ z ∈ c.V then
      η (c.Ψ (c.Φ z)) • fderiv ℝ c.Φ (c.Ψ (c.Φ z)) (EuclideanSpace.single k 1) else 0) = _
    simp only [hΦV, ↓reduceIte, c.leftInvOn hzR,
      η.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  · change (if x ∈ c.V then
      η (c.Ψ x) • fderiv ℝ c.Φ (c.Ψ x) (EuclideanSpace.single k 1) else 0) = 0
    simp only [hx, ↓reduceIte]

end ShiftFamilies

/-! ## Section 2: Uniform FTC quotient bounds and `C^{1,α}` difference-quotient estimates -/

section UniformBounds

/-- **Generic joint-`C²` FTC quotient lemma**: if `G : ℝ × Euc m → F` is `C²` on
`(-2 * h0, 2 * h0) × univ` and vanishes at `h = 0` on a compact convex set `K`, then
`x ↦ h⁻¹ • G (h, x)` is uniformly bounded and uniformly Lipschitz on `K`, uniformly over all
`h ∈ [-h0, h0] \ {0}`. -/
theorem exists_ftc_quotient_bounds {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {h0 : ℝ} (hh0 : 0 < h0) {K : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {G : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hG_cd : ContDiffOn ℝ 2 G (Ioo (-2 * h0) (2 * h0) ×ˢ univ))
    (hG_zero : ∀ x ∈ K, G (0, x) = 0) :
    ∃ B L : ℝ≥0, ∀ h ∈ Icc (-h0) h0, h ≠ 0 →
      (∀ x ∈ K, ‖h⁻¹ • G (h, x)‖ ≤ B) ∧
      LipschitzOnWith L (fun x ↦ h⁻¹ • G (h, x)) K := by
  let U : Set (ℝ × Euc m) := Ioo (-2 * h0) (2 * h0) ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let d1G : ℝ × Euc m → F := fun p ↦ fderiv ℝ G p (1, 0)
  have hd1G_cd : ContDiffOn ℝ 1 d1G U :=
    (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : Euc m))).contDiff.comp_contDiffOn
      (hG_cd.fderiv_of_isOpen (m := 1) hU_open (by norm_num))
  let Cset : Set (ℝ × Euc m) := Icc (-h0) h0 ×ˢ K
  have hCset_cpt : IsCompact Cset := isCompact_Icc.prod hK_cpt
  have hCset_sub : Cset ⊆ U := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ p.2⟩
  obtain ⟨B₀, hB₀⟩ := hCset_cpt.exists_bound_of_continuousOn
    (hd1G_cd.continuousOn.mono hCset_sub)
  obtain ⟨L₀, hL₀⟩ := hCset_cpt.exists_bound_of_continuousOn
    ((hd1G_cd.fderiv_of_isOpen (m := 0) hU_open (by norm_num)).continuousOn.mono hCset_sub)
  refine ⟨B₀.toNNReal, L₀.toNNReal, fun h hh hne ↦ ?_⟩
  have hrepr : ∀ x ∈ K, h⁻¹ • G (h, x) = ∫ s in (0 : ℝ)..1, d1G (s * h, x) := fun x hx ↦ by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ G (t * h, x)) (h • d1G (s * h, x)) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hsh : s * h ∈ Icc (-h0) h0 := by
        constructor
        · nlinarith [hs.1, hs.2, hh.1, hh.2]
        · nlinarith [hs.1, hs.2, hh.1, hh.2]
      have hG_at : HasFDerivAt G (fderiv ℝ G (s * h, x)) (s * h, x) :=
        ((hG_cd.of_le (by norm_num)).differentiableOn one_ne_zero (s * h, x)
          (hCset_sub ⟨hsh, hx⟩)).differentiableAt (hU_open.mem_nhds (hCset_sub ⟨hsh, hx⟩))
          |>.hasFDerivAt
      have hγ : HasDerivAt (fun t : ℝ ↦ (t * h, x)) ((h : ℝ), (0 : Euc m)) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * h) (1 * h) s := (hasDerivAt_id s).mul_const h
        rw [one_mul] at h1
        exact h1.prodMk (hasDerivAt_const s x)
      have hcomp := hG_at.comp_hasDerivAt s hγ
      have hvec : ((h : ℝ), (0 : Euc m)) = h • ((1 : ℝ), (0 : Euc m)) := by
        ext <;> simp
      rw [hvec, map_smul] at hcomp
      exact hcomp
    have hint : IntervalIntegrable (fun s : ℝ ↦ h • d1G (s * h, x)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.smul (hd1G_cd.continuousOn.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const) fun s hs ↦ ?_)
      exact hCset_sub ⟨⟨by nlinarith [hs.1, hs.2, hh.1, hh.2],
        by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩, hx⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, hG_zero x hx, sub_zero] at hftc
    rw [intervalIntegral.integral_smul] at hftc
    rw [← hftc, inv_smul_smul₀ hne]
  constructor
  · intro x hx
    rw [hrepr x hx]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (B₀.toNNReal : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hsh : s * h ∈ Icc (-h0) h0 :=
          ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
        exact (hB₀ (s * h, x) ⟨hsh, hx⟩).trans (Real.le_coe_toNNReal B₀)
    simpa [sub_zero, abs_one, mul_one] using hle
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hrepr x hx, hrepr y hy]
    have hint_x : IntervalIntegrable (fun s : ℝ ↦ d1G (s * h, x)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hd1G_cd.continuousOn.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const) fun s hs ↦
        hCset_sub ⟨⟨by nlinarith [hs.1, hs.2, hh.1, hh.2],
          by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩, hx⟩
    have hint_y : IntervalIntegrable (fun s : ℝ ↦ d1G (s * h, y)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hd1G_cd.continuousOn.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const) fun s hs ↦
        hCset_sub ⟨⟨by nlinarith [hs.1, hs.2, hh.1, hh.2],
          by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩, hy⟩
    rw [← intervalIntegral.integral_sub hint_x hint_y]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (L₀.toNNReal : ℝ) * dist x y) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hsh : s * h ∈ Icc (-h0) h0 :=
          ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
        have hlip : LipschitzOnWith L₀.toNNReal (fun z ↦ d1G (s * h, z)) K :=
          hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le
            (fun z hz ↦ by
              have h1 := ((hd1G_cd.differentiableOn one_ne_zero (s * h, z)
                (hCset_sub ⟨hsh, hz⟩)).differentiableAt
                (hU_open.mem_nhds (hCset_sub ⟨hsh, hz⟩)))
              exact h1.comp z ((differentiableAt_const (s * h)).prodMk differentiableAt_id))
            (fun z hz ↦ by
              have h1 := ((hd1G_cd.differentiableOn one_ne_zero (s * h, z)
                (hCset_sub ⟨hsh, hz⟩)).differentiableAt
                (hU_open.mem_nhds (hCset_sub ⟨hsh, hz⟩))).hasFDerivAt
              have h2 : HasFDerivAt (fun w : Euc m ↦ (s * h, w)) (prodInr m) z :=
                (hasFDerivAt_const (s * h) z).prodMk (hasFDerivAt_id z)
              have hcomp : HasFDerivAt (fun w : Euc m ↦ d1G (s * h, w))
                  ((fderiv ℝ d1G (s * h, z)).comp (prodInr m)) z := h1.comp z h2
              rw [hcomp.fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
              have hprod_le : ‖prodInr m‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
                simp [prodInr, Prod.norm_def]
              calc ‖(fderiv ℝ d1G (s * h, z)).comp (prodInr m)‖
                  ≤ ‖fderiv ℝ d1G (s * h, z)‖ * ‖prodInr m‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ ‖fderiv ℝ d1G (s * h, z)‖ * 1 :=
                    mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
                _ = ‖fderiv ℝ d1G (s * h, z)‖ := mul_one _
                _ ≤ L₀ := hL₀ (s * h, z) ⟨hsh, hz⟩
                _ ≤ L₀.toNNReal := Real.le_coe_toNNReal L₀)
        simpa [dist_eq_norm] using hlip.dist_le_mul x hx y hy
    simpa [sub_zero, abs_one, mul_one] using hle

/-- Joint `C⁴` / `C³` representations of `x ↦ fderiv ℝ (S.Ψ h) x` and
`x ↦ fderiv ℝ (fderiv ℝ (S.Ψ h)) x` on `(-2 * S.h0, 2 * S.h0) × univ`. -/
theorem DomainShiftFamily.contDiffOn_fderiv_joint {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (S : DomainShiftFamily m Ω) :
    ContDiffOn ℝ 4
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ fderiv ℝ (S.Ψ p.1) p.2)
      (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) ∧
    ContDiffOn ℝ 3
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ fderiv ℝ (fderiv ℝ (S.Ψ p.1)) p.2)
      (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) := by
  let U : Set (ℝ × Euc m) := Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let G : ℝ × Euc m → Euc m := fun p ↦ S.Ψ p.1 p.2
  let F1 : ℝ × Euc m → (Euc m →L[ℝ] Euc m) := fun p ↦ (fderiv ℝ G p).comp (prodInr m)
  have hF1_cd : ContDiffOn ℝ 4 F1 U := by
    have hD := S.contDiffOn_joint.fderiv_of_isOpen (m := 4) hU_open (by norm_num)
    exact ((ContinuousLinearMap.compL ℝ (Euc m) (ℝ × Euc m) (Euc m)).flip
      (prodInr m)).contDiff.comp_contDiffOn hD
  have hF1_eq : EqOn (fun p : ℝ × Euc m ↦ fderiv ℝ (S.Ψ p.1) p.2) F1 U := by
    intro ⟨h, x⟩ hp
    have hGd := ((S.contDiffOn_joint.of_le (by norm_num)).differentiableOn one_ne_zero (h, x)
      hp).differentiableAt (hU_open.mem_nhds hp)
    have h2 : HasFDerivAt (fun w : Euc m ↦ (h, w)) (prodInr m) x :=
      (hasFDerivAt_const h x).prodMk (hasFDerivAt_id x)
    exact (hGd.hasFDerivAt.comp x h2).fderiv
  have h1_cd : ContDiffOn ℝ 4 (fun p : ℝ × Euc m ↦ fderiv ℝ (S.Ψ p.1) p.2) U :=
    hF1_cd.congr hF1_eq
  let F2 : ℝ × Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) :=
    fun p ↦ (fderiv ℝ F1 p).comp (prodInr m)
  have hF2_cd : ContDiffOn ℝ 3 F2 U := by
    have hD := hF1_cd.fderiv_of_isOpen (m := 3) hU_open (by norm_num)
    exact ((ContinuousLinearMap.compL ℝ (Euc m) (ℝ × Euc m) (Euc m →L[ℝ] Euc m)).flip
      (prodInr m)).contDiff.comp_contDiffOn hD
  have hF2_eq : EqOn (fun p : ℝ × Euc m ↦ fderiv ℝ (fderiv ℝ (S.Ψ p.1)) p.2) F2 U := by
    intro ⟨h, x⟩ hp
    have heq_x : Filter.EventuallyEq (𝓝 x) (fderiv ℝ (S.Ψ h)) (fun y ↦ F1 (h, y)) :=
      Filter.eventually_of_mem Filter.univ_mem fun y _ ↦
        hF1_eq (show (h, y) ∈ U from ⟨hp.1, mem_univ y⟩)
    change fderiv ℝ (fderiv ℝ (S.Ψ h)) x = F2 (h, x)
    rw [heq_x.fderiv_eq]
    have hF1d := ((hF1_cd.of_le (by norm_num)).differentiableOn one_ne_zero (h, x)
      hp).differentiableAt (hU_open.mem_nhds hp)
    have h2 : HasFDerivAt (fun w : Euc m ↦ (h, w)) (prodInr m) x :=
      (hasFDerivAt_const h x).prodMk (hasFDerivAt_id x)
    have hcomp : HasFDerivAt (fun y : Euc m ↦ F1 (h, y))
        ((fderiv ℝ F1 (h, x)).comp (prodInr m)) x := hF1d.hasFDerivAt.comp x h2
    exact hcomp.fderiv
  exact ⟨h1_cd, hF2_cd.congr hF2_eq⟩

/-- Compact-convex uniform sup and Lipschitz bounds for a `C¹` joint map `F : ℝ × Euc m → Y`
over `[-h0, h0] × K`. -/
private lemma exists_uniform_bound_lip_joint {m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {h0 : ℝ} (hh0 : 0 < h0) {K : Set (Euc m)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {F : ℝ × Euc m → Y} (hF : ContDiffOn ℝ 1 F (Ioo (-2 * h0) (2 * h0) ×ˢ univ)) :
    ∃ B L : ℝ≥0, ∀ h ∈ Icc (-h0) h0,
      (∀ x ∈ K, ‖F (h, x)‖ ≤ B) ∧ LipschitzOnWith L (fun x ↦ F (h, x)) K := by
  let U : Set (ℝ × Euc m) := Ioo (-2 * h0) (2 * h0) ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let Cset : Set (ℝ × Euc m) := Icc (-h0) h0 ×ˢ K
  have hCset_cpt : IsCompact Cset := isCompact_Icc.prod hK_cpt
  have hCset_sub : Cset ⊆ U := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ p.2⟩
  obtain ⟨B₀, hB₀⟩ := hCset_cpt.exists_bound_of_continuousOn (hF.continuousOn.mono hCset_sub)
  obtain ⟨L₀, hL₀⟩ := hCset_cpt.exists_bound_of_continuousOn
    ((hF.fderiv_of_isOpen (m := 0) hU_open (by norm_num)).continuousOn.mono hCset_sub)
  refine ⟨B₀.toNNReal, L₀.toNNReal, fun h hh ↦
    ⟨fun x hx ↦ (hB₀ (h, x) ⟨hh, hx⟩).trans (Real.le_coe_toNNReal B₀), ?_⟩⟩
  refine hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z hz ↦ by
      have h1 := (hF.differentiableOn one_ne_zero (h, z) (hCset_sub ⟨hh, hz⟩)).differentiableAt
        (hU_open.mem_nhds (hCset_sub ⟨hh, hz⟩))
      exact h1.comp z ((differentiableAt_const h).prodMk differentiableAt_id))
    (fun z hz ↦ by
      have h1 := ((hF.differentiableOn one_ne_zero (h, z) (hCset_sub ⟨hh, hz⟩)).differentiableAt
        (hU_open.mem_nhds (hCset_sub ⟨hh, hz⟩))).hasFDerivAt
      have h2 : HasFDerivAt (fun w : Euc m ↦ (h, w)) (prodInr m) z :=
        (hasFDerivAt_const h z).prodMk (hasFDerivAt_id z)
      have hcomp : HasFDerivAt (fun w : Euc m ↦ F (h, w))
          ((fderiv ℝ F (h, z)).comp (prodInr m)) z := h1.comp z h2
      rw [hcomp.fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
      have hprod_le : ‖prodInr m‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        simp [prodInr, Prod.norm_def]
      calc ‖(fderiv ℝ F (h, z)).comp (prodInr m)‖
          ≤ ‖fderiv ℝ F (h, z)‖ * ‖prodInr m‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ F (h, z)‖ * 1 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = ‖fderiv ℝ F (h, z)‖ := mul_one _
        _ ≤ L₀ := hL₀ (h, z) ⟨hh, hz⟩
        _ ≤ L₀.toNNReal := Real.le_coe_toNNReal L₀)

/-- Uniform sup-norm and Lipschitz bounds on `closure Ω` (independent of `h ∈ [-S.h0, S.h0]`) for
`S.Ψ h`, `D(S.Ψ h)`, `D²(S.Ψ h)`, `S.J h`, `h⁻¹ • (S.J h - I)`, `h⁻¹ • D²(S.Ψ h)`, and the
parameter velocity `∂_h (S.Ψ)`. -/
theorem DomainShiftFamily.exists_uniform_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω) (S : DomainShiftFamily m Ω) :
    ∃ (L_Ψ B_DΨ L_DΨ B_D2Ψ L_D2Ψ B_J L_J B_qJ L_qJ B_qD2Ψ L_qD2Ψ B_V L_V : ℝ≥0),
      (∀ h ∈ Icc (-S.h0) S.h0,
        LipschitzOnWith L_Ψ (S.Ψ h) (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖fderiv ℝ (S.Ψ h) x‖ ≤ B_DΨ) ∧
        LipschitzOnWith L_DΨ (fderiv ℝ (S.Ψ h)) (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ (S.Ψ h)) x‖ ≤ B_D2Ψ) ∧
        LipschitzOnWith L_D2Ψ (fderiv ℝ (fderiv ℝ (S.Ψ h))) (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖S.J h x‖ ≤ B_J) ∧
        LipschitzOnWith L_J (S.J h) (closure Ω) ∧
        (∀ x ∈ closure Ω,
          ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ S.Ψ p.1 p.2) (h, x) (1, 0)‖ ≤
            B_V) ∧
        LipschitzOnWith L_V
          (fun x ↦ fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ S.Ψ p.1 p.2)
            (h, x) (1, 0)) (closure Ω)) ∧
      (∀ h ∈ Icc (-S.h0) S.h0, h ≠ 0 →
        (∀ x ∈ closure Ω,
          ‖h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))))‖ ≤ B_qJ) ∧
        LipschitzOnWith L_qJ
          (fun x ↦ h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))))
          (closure Ω) ∧
        (∀ x ∈ closure Ω, ‖h⁻¹ • fderiv ℝ (fderiv ℝ (S.Ψ h)) x‖ ≤ B_qD2Ψ) ∧
        LipschitzOnWith L_qD2Ψ
          (fun x ↦ h⁻¹ • fderiv ℝ (fderiv ℝ (S.Ψ h)) x) (closure Ω)) := by
  have hK_cpt : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hK_conv : Convex ℝ (closure Ω) := hΩ_conv.closure
  obtain ⟨hD1_cd, hD2_cd⟩ := S.contDiffOn_fderiv_joint
  obtain ⟨_, L_Ψ, hΨ_bl⟩ := exists_uniform_bound_lip_joint S.h0_pos hK_cpt hK_conv
    (S.contDiffOn_joint.of_le (by norm_num))
  obtain ⟨B_DΨ, L_DΨ, hD1_bl⟩ := exists_uniform_bound_lip_joint S.h0_pos hK_cpt hK_conv
    (hD1_cd.of_le (by norm_num))
  obtain ⟨B_D2Ψ, L_D2Ψ, hD2_bl⟩ := exists_uniform_bound_lip_joint S.h0_pos hK_cpt hK_conv
    (hD2_cd.of_le (by norm_num))
  let U : Set (ℝ × Euc m) := Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hV_cd : ContDiffOn ℝ 1
      (fun p : ℝ × Euc m ↦ fderiv ℝ (fun q : ℝ × Euc m ↦ S.Ψ q.1 q.2) p (1, 0)) U :=
    ((ContinuousLinearMap.apply ℝ (Euc m) ((1 : ℝ), (0 : Euc m))).contDiff.comp_contDiffOn
      (S.contDiffOn_joint.fderiv_of_isOpen (m := 4) hU_open (by norm_num))).of_le (by norm_num)
  obtain ⟨B_V, L_V, hV_bl⟩ := exists_uniform_bound_lip_joint S.h0_pos hK_cpt hK_conv hV_cd
  have hD1_zero : ∀ x ∈ closure Ω,
      fderiv ℝ (S.Ψ 0) x - ContinuousLinearMap.id ℝ (Euc m) = 0 := fun x _ ↦ by
    have heq : S.Ψ 0 = id := funext S.Ψ_zero
    rw [heq, fderiv_id, sub_self]
  obtain ⟨B_qD1, L_qD1, hqD1⟩ := exists_ftc_quotient_bounds S.h0_pos hK_cpt hK_conv
    ((hD1_cd.of_le (by norm_num)).sub contDiffOn_const) hD1_zero
  have hD2_zero : ∀ x ∈ closure Ω, fderiv ℝ (fderiv ℝ (S.Ψ 0)) x = 0 := fun x _ ↦ by
    have heq : fderiv ℝ (S.Ψ 0) = fun _ ↦ ContinuousLinearMap.id ℝ (Euc m) := by
      funext y
      have h0 : S.Ψ 0 = id := funext S.Ψ_zero
      rw [h0, fderiv_id]
    rw [heq, fderiv_const_apply]
  obtain ⟨B_qD2Ψ, L_qD2Ψ, hqD2⟩ := exists_ftc_quotient_bounds S.h0_pos hK_cpt hK_conv
    (hD2_cd.of_le (by norm_num)) hD2_zero
  let B_J : ℝ≥0 := S.boundJ.toNNReal
  let L_J : ℝ≥0 := B_J * B_J * L_DΨ
  let B_qJ : ℝ≥0 := B_J * B_qD1
  let L_qJ : ℝ≥0 := B_J * L_qD1 + L_J * B_qD1
  have hJ_bdd : ∀ h ∈ Icc (-S.h0) S.h0, ∀ x ∈ closure Ω, ‖S.J h x‖ ≤ B_J := fun h hh x hx ↦
    (S.norm_J_le h hh x hx).trans (Real.le_coe_toNNReal S.boundJ)
  have hJ_lip : ∀ h ∈ Icc (-S.h0) S.h0, LipschitzOnWith L_J (S.J h) (closure Ω) := fun h hh ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hdiff : S.J h x - S.J h y =
        (S.J h x).comp ((fderiv ℝ (S.Ψ h) y - fderiv ℝ (S.Ψ h) x).comp (S.J h y)) := by
      ext w
      have h1 := congrArg (fun T : Euc m →L[ℝ] Euc m ↦ T (S.J h y w)) (S.J_comp_fderiv h hh x)
      have h2 := congrArg (fun T : Euc m →L[ℝ] Euc m ↦ T w) (S.fderiv_comp_J h hh y)
      simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
        ContinuousLinearMap.id_apply, map_sub] at h1 h2 ⊢
      rw [h2, h1]
    rw [hdiff]
    have hd := (hD1_bl h hh).2.dist_le_mul y hy x hx
    rw [dist_eq_norm, dist_comm] at hd
    calc ‖(S.J h x).comp ((fderiv ℝ (S.Ψ h) y - fderiv ℝ (S.Ψ h) x).comp (S.J h y))‖
        ≤ ‖S.J h x‖ * (‖fderiv ℝ (S.Ψ h) y - fderiv ℝ (S.Ψ h) x‖ * ‖S.J h y‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (B_J : ℝ) * (((L_DΨ : ℝ) * dist x y) * (B_J : ℝ)) := by
          gcongr
          · exact hJ_bdd h hh x hx
          · exact hJ_bdd h hh y hy
      _ = ((L_J : ℝ)) * dist x y := by push_cast [L_J]; ring
  refine ⟨L_Ψ, B_DΨ, L_DΨ, B_D2Ψ, L_D2Ψ, B_J, L_J, B_qJ, L_qJ, B_qD2Ψ, L_qD2Ψ, B_V, L_V,
    fun h hh ↦ ⟨(hΨ_bl h hh).2, (hD1_bl h hh).1, (hD1_bl h hh).2, (hD2_bl h hh).1, (hD2_bl h hh).2,
      hJ_bdd h hh, hJ_lip h hh, (hV_bl h hh).1, (hV_bl h hh).2⟩, fun h hh hne ↦ ?_⟩
  have hqJ_eq : ∀ x, h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (Euc m)) =
      -(S.J h x).comp (h⁻¹ • (fderiv ℝ (S.Ψ h) x - ContinuousLinearMap.id ℝ (Euc m))) := fun x ↦ by
    ext w
    have h1 := congrArg (fun T : Euc m →L[ℝ] Euc m ↦ T w) (S.J_comp_fderiv h hh x)
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub] at h1 ⊢
    rw [h1, ← smul_neg, neg_sub]
  refine ⟨fun x hx ↦ ?_, ?_, (hqD2 h hh hne).1, (hqD2 h hh hne).2⟩
  · rw [hqJ_eq x, norm_neg]
    calc ‖(S.J h x).comp (h⁻¹ • (fderiv ℝ (S.Ψ h) x - ContinuousLinearMap.id ℝ (Euc m)))‖
        ≤ ‖S.J h x‖ * ‖h⁻¹ • (fderiv ℝ (S.Ψ h) x - ContinuousLinearMap.id ℝ (Euc m))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B_J : ℝ) * (B_qD1 : ℝ) :=
          mul_le_mul (hJ_bdd h hh x hx) ((hqD1 h hh hne).1 x hx) (norm_nonneg _)
            (NNReal.coe_nonneg _)
      _ = (B_qJ : ℝ) := by push_cast [B_qJ]; rfl
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hqJ_eq x, hqJ_eq y, neg_sub_neg]
    let Q : Euc m → (Euc m →L[ℝ] Euc m) :=
      fun z ↦ h⁻¹ • (fderiv ℝ (S.Ψ h) z - ContinuousLinearMap.id ℝ (Euc m))
    have hsplit : (S.J h y).comp (Q y) - (S.J h x).comp (Q x) =
        (S.J h y).comp (Q y - Q x) + (S.J h y - S.J h x).comp (Q x) := by
      ext w
      simp [ContinuousLinearMap.comp_apply, _root_.sub_apply]
    rw [hsplit]
    have h1 := (hqD1 h hh hne).2.dist_le_mul y hy x hx
    have h2 := (hJ_lip h hh).dist_le_mul y hy x hx
    rw [dist_eq_norm, dist_comm] at h1 h2
    calc ‖(S.J h y).comp (Q y - Q x) + (S.J h y - S.J h x).comp (Q x)‖
        ≤ ‖(S.J h y).comp (Q y - Q x)‖ + ‖(S.J h y - S.J h x).comp (Q x)‖ := norm_add_le _ _
      _ ≤ ‖S.J h y‖ * ‖Q y - Q x‖ + ‖S.J h y - S.J h x‖ * ‖Q x‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (B_J : ℝ) * ((L_qD1 : ℝ) * dist x y) + ((L_J : ℝ) * dist x y) * (B_qD1 : ℝ) := by
          gcongr
          · exact hJ_bdd h hh y hy
          · exact (hqD1 h hh hne).1 x hx
      _ = (L_qJ : ℝ) * dist x y := by push_cast [L_qJ]; ring

/-- **Uniform `C^{0,α}` difference-quotient bound for `C^{1,α}` functions**:
for any bounded convex open `Ω`, `S : DomainShiftFamily m Ω`, and `0 < α ≤ 1`, there exists
`C_S : ℝ≥0` depending only on `(Ω, S, α)` such that for every `f : Euc m → F` (`F` Banach) which is
continuous on `closure Ω` and `C¹` on `Ω` with continuous extension `f₁` of `fderiv ℝ f` satisfying
`‖f₁ x‖ ≤ M₁` and `HolderOnWith K₁ α f₁ (closure Ω)`, the difference quotient
`x ↦ h⁻¹ • (f (S.Ψ h x) - f x)` is bounded by `C_S * M₁` and `α`-Hölder with constant
`C_S * (M₁ + K₁)` on `closure Ω`, uniformly over all `h ∈ [-S.h0, S.h0] \ {0}`. -/
theorem DomainShiftFamily.exists_diffQuot_holder_of_c1Alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ≥0} (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) :
    ∃ C_S : ℝ≥0,
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
        {f₁ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F)}
        {M₁ K₁ : ℝ≥0},
        ContinuousOn f (closure Ω) →
        ContDiffOn ℝ 1 f Ω →
        ContinuousOn f₁ (closure Ω) →
        (∀ x ∈ Ω, fderiv ℝ f x = f₁ x) →
        (∀ x ∈ closure Ω, ‖f₁ x‖ ≤ M₁) →
        HolderOnWith K₁ α f₁ (closure Ω) →
        ∀ h ∈ Icc (-S.h0) S.h0, h ≠ 0 →
          (∀ x ∈ closure Ω, ‖h⁻¹ • (f (S.Ψ h x) - f x)‖ ≤ (C_S * M₁ : ℝ≥0)) ∧
          HolderOnWith (C_S * (M₁ + K₁)) α (fun x ↦ h⁻¹ • (f (S.Ψ h x) - f x)) (closure Ω) := by
  obtain ⟨L_Ψ, _, _, _, _, _, _, _, _, _, _, B_V, L_V, hbl, _⟩ :=
    S.exists_uniform_bounds hΩ_bdd hΩ_conv
  let D : ℝ≥0 := (Metric.diam (closure Ω)).toNNReal ^ ((1 : ℝ) - (α : ℝ))
  let L_Ψα : ℝ≥0 := L_Ψ ^ (α : ℝ)
  let C_S : ℝ≥0 := B_V + L_V * D + B_V * L_Ψα
  refine ⟨C_S, fun {F} _ _ _ {f f₁ M₁ K₁} hf_cont hf_cd hf1_cont hf1_eq hM₁ hK₁ h hh hne ↦ ?_⟩
  let V : ℝ → Euc m → Euc m :=
    fun t x ↦ fderiv ℝ (fun p : ℝ × Euc m ↦ S.Ψ p.1 p.2) (t, x) (1, 0)
  have hU_open : IsOpen (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ (univ : Set (Euc m))) :=
    isOpen_Ioo.prod isOpen_univ
  have hV_cont : ContinuousOn (fun p : ℝ × Euc m ↦ V p.1 p.2)
      (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ (Euc m) ((1 : ℝ), (0 : Euc m))).continuous.comp_continuousOn
      (S.contDiffOn_joint.fderiv_of_isOpen (m := 4) hU_open (by norm_num)).continuousOn
  have hrepr_Ω : ∀ x ∈ Ω, h⁻¹ • (f (S.Ψ h x) - f x) =
      ∫ s in (0 : ℝ)..1, f₁ (S.Ψ (s * h) x) (V (s * h) x) := fun x hx ↦ by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ f (S.Ψ (t * h) x))
          (h • f₁ (S.Ψ (s * h) x) (V (s * h) x)) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hsh : s * h ∈ Icc (-S.h0) S.h0 :=
        ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
      have hsh_oo := S.mem_Ioo_of_mem_Icc hsh
      have hΨ_Ω : S.Ψ (s * h) x ∈ Ω := S.mapsTo_Ω (s * h) hsh hx
      have hfd : HasFDerivAt f (f₁ (S.Ψ (s * h) x)) (S.Ψ (s * h) x) := by
        rw [← hf1_eq _ hΨ_Ω]
        exact ((hf_cd.differentiableOn one_ne_zero _ hΨ_Ω).differentiableAt
          (hΩ_open.mem_nhds hΨ_Ω)).hasFDerivAt
      have hG_at : HasFDerivAt (fun p : ℝ × Euc m ↦ S.Ψ p.1 p.2)
          (fderiv ℝ (fun p : ℝ × Euc m ↦ S.Ψ p.1 p.2) (s * h, x)) (s * h, x) :=
        (((S.contDiffOn_joint.of_le (by norm_num)).differentiableOn one_ne_zero (s * h, x)
          ⟨hsh_oo, mem_univ x⟩).differentiableAt
          (hU_open.mem_nhds ⟨hsh_oo, mem_univ x⟩)).hasFDerivAt
      have hγ : HasDerivAt (fun t : ℝ ↦ (t * h, x)) ((h : ℝ), (0 : Euc m)) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * h) (1 * h) s := (hasDerivAt_id s).mul_const h
        rw [one_mul] at h1
        exact h1.prodMk (hasDerivAt_const s x)
      have hΨd : HasDerivAt (fun t : ℝ ↦ S.Ψ (t * h) x) (h • V (s * h) x) s := by
        have hcomp := hG_at.comp_hasDerivAt s hγ
        have hvec : ((h : ℝ), (0 : Euc m)) = h • ((1 : ℝ), (0 : Euc m)) := by ext <;> simp
        rw [hvec, map_smul] at hcomp
        exact hcomp
      simpa only [Function.comp_def, map_smul] using hfd.comp_hasDerivAt s hΨd
    have hint : IntervalIntegrable (fun s : ℝ ↦ h • f₁ (S.Ψ (s * h) x) (V (s * h) x))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hmap_I : MapsTo (fun s : ℝ ↦ (s * h, x)) (Icc 0 1)
          (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) := fun s hs ↦
        ⟨S.mem_Ioo_of_mem_Icc ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2],
          by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩, mem_univ x⟩
      have hγ_cont : ContinuousOn (fun s : ℝ ↦ (s * h, x)) (Icc 0 1) :=
        (continuousOn_id.mul continuousOn_const).prodMk continuousOn_const
      have hΨc : ContinuousOn (fun s : ℝ ↦ S.Ψ (s * h) x) (Icc 0 1) :=
        S.contDiffOn_joint.continuousOn.comp hγ_cont hmap_I
      have hVc : ContinuousOn (fun s : ℝ ↦ V (s * h) x) (Icc 0 1) := hV_cont.comp hγ_cont hmap_I
      have hf1c : ContinuousOn (fun s : ℝ ↦ f₁ (S.Ψ (s * h) x)) (Icc 0 1) :=
        hf1_cont.comp hΨc fun s hs ↦ S.mapsTo_closure (s * h)
          ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
          (subset_closure hx)
      exact continuousOn_const.smul (hf1c.clm_apply hVc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, S.Ψ_zero] at hftc
    rw [intervalIntegral.integral_smul] at hftc
    rw [← hftc, inv_smul_smul₀ hne]
  have hI_cont : ∀ x ∈ closure Ω,
      ContinuousOn (fun s : ℝ ↦ f₁ (S.Ψ (s * h) x) (V (s * h) x)) (Icc 0 1) := fun x hx ↦ by
    have hmap_I : MapsTo (fun s : ℝ ↦ (s * h, x)) (Icc 0 1)
        (Ioo (-2 * S.h0) (2 * S.h0) ×ˢ univ) := fun s hs ↦
      ⟨S.mem_Ioo_of_mem_Icc ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2],
        by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩, mem_univ x⟩
    have hγ_cont : ContinuousOn (fun s : ℝ ↦ (s * h, x)) (Icc 0 1) :=
      (continuousOn_id.mul continuousOn_const).prodMk continuousOn_const
    have hΨc : ContinuousOn (fun s : ℝ ↦ S.Ψ (s * h) x) (Icc 0 1) :=
      S.contDiffOn_joint.continuousOn.comp hγ_cont hmap_I
    have hVc : ContinuousOn (fun s : ℝ ↦ V (s * h) x) (Icc 0 1) := hV_cont.comp hγ_cont hmap_I
    have hf1c : ContinuousOn (fun s : ℝ ↦ f₁ (S.Ψ (s * h) x)) (Icc 0 1) :=
      hf1_cont.comp hΨc fun s hs ↦ S.mapsTo_closure (s * h)
        ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩ hx
    exact hf1c.clm_apply hVc
  have hI_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure Ω,
      ‖f₁ (S.Ψ (s * h) x) (V (s * h) x)‖ ≤ (C_S * M₁ : ℝ≥0) := fun s hs x hx ↦ by
    have hsh : s * h ∈ Icc (-S.h0) S.h0 :=
      ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
    have h1 := (f₁ (S.Ψ (s * h) x)).le_opNorm (V (s * h) x)
    have h2 := hM₁ (S.Ψ (s * h) x) (S.mapsTo_closure (s * h) hsh hx)
    have h3 := (hbl (s * h) hsh).2.2.2.2.2.2.2.1 x hx
    have hBV_le : (B_V : ℝ) ≤ C_S := by
      dsimp only [C_S]
      exact_mod_cast le_trans (le_self_add (a := B_V) (b := L_V * D))
        (le_self_add (b := B_V * L_Ψα))
    calc ‖f₁ (S.Ψ (s * h) x) (V (s * h) x)‖
        ≤ ‖f₁ (S.Ψ (s * h) x)‖ * ‖V (s * h) x‖ := h1
      _ ≤ (M₁ : ℝ) * (B_V : ℝ) := mul_le_mul h2 h3 (norm_nonneg _) (NNReal.coe_nonneg _)
      _ ≤ (M₁ : ℝ) * (C_S : ℝ) := mul_le_mul_of_nonneg_left hBV_le (NNReal.coe_nonneg _)
      _ = ((C_S * M₁ : ℝ≥0) : ℝ) := by push_cast; ring
  have hI_hol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖f₁ (S.Ψ (s * h) x) (V (s * h) x) - f₁ (S.Ψ (s * h) y) (V (s * h) y)‖ ≤
        ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := fun s hs x hx y hy ↦ by
    have hsh : s * h ∈ Icc (-S.h0) S.h0 :=
      ⟨by nlinarith [hs.1, hs.2, hh.1, hh.2], by nlinarith [hs.1, hs.2, hh.1, hh.2]⟩
    have hsplit : f₁ (S.Ψ (s * h) x) (V (s * h) x) - f₁ (S.Ψ (s * h) y) (V (s * h) y) =
        f₁ (S.Ψ (s * h) x) (V (s * h) x - V (s * h) y) +
        (f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)) (V (s * h) y) := by
      rw [map_sub, _root_.sub_apply]; abel
    rw [hsplit]
    have hV_hol : HolderOnWith (L_V * D) α (fun z ↦ V (s * h) z) (closure Ω) :=
      holderOnWith_of_lipschitzOnWith_bounded hΩ_bdd.closure hα1
        (hbl (s * h) hsh).2.2.2.2.2.2.2.2
    have hf1Ψ_hol : HolderOnWith (K₁ * L_Ψα) α (fun z ↦ f₁ (S.Ψ (s * h) z)) (closure Ω) := by
      have hcomp := hK₁.comp ((hbl (s * h) hsh).1.holderOnWith) (S.mapsTo_closure (s * h) hsh)
      simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Ψα] using hcomp
    have h1 := (f₁ (S.Ψ (s * h) x)).le_opNorm (V (s * h) x - V (s * h) y)
    have h2 := (f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)).le_opNorm (V (s * h) y)
    have hdV : ‖V (s * h) x - V (s * h) y‖ ≤ ((L_V * D : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hV_hol.dist_le hx hy
    have hdf1 : ‖f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)‖ ≤
        ((K₁ * L_Ψα : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hf1Ψ_hol.dist_le hx hy
    have hM1x := hM₁ (S.Ψ (s * h) x) (S.mapsTo_closure (s * h) hsh hx)
    have hBVy := (hbl (s * h) hsh).2.2.2.2.2.2.2.1 y hy
    calc ‖f₁ (S.Ψ (s * h) x) (V (s * h) x - V (s * h) y) +
            (f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)) (V (s * h) y)‖
        ≤ ‖f₁ (S.Ψ (s * h) x) (V (s * h) x - V (s * h) y)‖ +
            ‖(f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)) (V (s * h) y)‖ := norm_add_le _ _
      _ ≤ ‖f₁ (S.Ψ (s * h) x)‖ * ‖V (s * h) x - V (s * h) y‖ +
            ‖f₁ (S.Ψ (s * h) x) - f₁ (S.Ψ (s * h) y)‖ * ‖V (s * h) y‖ := add_le_add h1 h2
      _ ≤ (M₁ : ℝ) * (((L_V * D : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) +
            (((K₁ * L_Ψα : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) * (B_V : ℝ) := by
          gcongr
      _ = ((M₁ * (L_V * D) + K₁ * (B_V * L_Ψα) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; ring
      _ ≤ ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          gcongr
          dsimp only [C_S]
          have h1 : M₁ * (L_V * D) + K₁ * (B_V * L_Ψα) ≤
              (B_V + L_V * D + B_V * L_Ψα) * (M₁ + K₁) := by
            have heq : (B_V + L_V * D + B_V * L_Ψα) * (M₁ + K₁) =
                (M₁ * (L_V * D) + K₁ * (B_V * L_Ψα)) +
                (B_V * M₁ + B_V * K₁ + L_V * D * K₁ + B_V * L_Ψα * M₁) := by ring
            rw [heq]
            exact le_self_add
          exact_mod_cast h1
  -- Extend bounds from `Ω` to `closure Ω` by density and continuity.
  have hq_cont : ContinuousOn (fun x ↦ h⁻¹ • (f (S.Ψ h x) - f x)) (closure Ω) :=
    continuousOn_const.smul
      ((hf_cont.comp ((S.contDiff_Ψ (S.mem_Ioo_of_mem_Icc hh)).continuous.continuousOn)
        (S.mapsTo_closure h hh)).sub hf_cont)
  have hbdd_Ω : ∀ x ∈ Ω, ‖h⁻¹ • (f (S.Ψ h x) - f x)‖ ≤ (C_S * M₁ : ℝ≥0) := fun x hx ↦ by
    rw [hrepr_Ω x hx]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ((C_S * M₁ : ℝ≥0) : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        exact hI_bound s ⟨hs.1.le, hs.2⟩ x (subset_closure hx)
    simpa [sub_zero, abs_one, mul_one] using hle
  have hhol_Ω : HolderOnWith (C_S * (M₁ + K₁)) α (fun x ↦ h⁻¹ • (f (S.Ψ h x) - f x)) Ω := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hrepr_Ω x hx, hrepr_Ω y hy, ← intervalIntegral.integral_sub
      ((hI_cont x (subset_closure hx)).intervalIntegrable_of_Icc zero_le_one)
      ((hI_cont y (subset_closure hy)).intervalIntegrable_of_Icc zero_le_one)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        exact hI_hol s ⟨hs.1.le, hs.2⟩ x (subset_closure hx) y (subset_closure hy)
    simpa [sub_zero, abs_one, mul_one] using hle
  have hdense_cl : ∀ {t : Set (closure Ω)}, IsClosed t →
      (∀ z : closure Ω, z.val ∈ Ω → z ∈ t) → ∀ z : closure Ω, z ∈ t := fun hcl hsub z ↦
    ((dense_open_in_closure Ω).closure_eq ▸
      closure_minimal (s := {w : closure Ω | w.val ∈ Ω}) hsub hcl) (mem_univ z)
  constructor
  · intro x hx
    have hclosed : IsClosed {z : closure Ω | ‖h⁻¹ • (f (S.Ψ h z.val) - f z.val)‖ ≤
        (C_S * M₁ : ℝ≥0)} :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.1 hq_cont).norm continuous_const
    exact hdense_cl hclosed (fun z hz ↦ hbdd_Ω z.val hz) ⟨x, hx⟩
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hstep1 : ∀ u ∈ Ω, ∀ v ∈ closure Ω,
        dist (h⁻¹ • (f (S.Ψ h u) - f u)) (h⁻¹ • (f (S.Ψ h v) - f v)) ≤
          ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist u v ^ (α : ℝ) := fun u hu v hv ↦ by
      have hcl : IsClosed {z : closure Ω |
          dist (h⁻¹ • (f (S.Ψ h u) - f u)) (h⁻¹ • (f (S.Ψ h z.val) - f z.val)) ≤
            ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist u z.val ^ (α : ℝ)} :=
        isClosed_le (continuous_const.dist (continuousOn_iff_continuous_domRestrict.1 hq_cont))
          (continuous_const.mul ((continuous_const.dist continuous_subtypeVal).rpow_const
            fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
      exact hdense_cl hcl (fun z hz ↦ hhol_Ω.dist_le hu hz) ⟨v, hv⟩
    have hcl2 : IsClosed {z : closure Ω |
        dist (h⁻¹ • (f (S.Ψ h z.val) - f z.val)) (h⁻¹ • (f (S.Ψ h y) - f y)) ≤
          ((C_S * (M₁ + K₁) : ℝ≥0) : ℝ) * dist z.val y ^ (α : ℝ)} :=
      isClosed_le ((continuousOn_iff_continuous_domRestrict.1 hq_cont).dist continuous_const)
        (continuous_const.mul ((continuous_subtypeVal.dist continuous_const).rpow_const
          fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
    exact hdense_cl hcl2 (fun z hz ↦ hstep1 z.val hz y hy) ⟨x, hx⟩

end UniformBounds

end TauCeti.PDE

end
