module

public import PaperLib.Dynamics.Flow.Fenichel.Defs
public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Complex.Polynomial.ImaginaryAxis
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Smooth Spectral Splittings and Tubular Retractions for Normally Hyperbolic Manifolds

This module develops the geometric and spectral bundle infrastructure needed for Fenichel's
persistence theorem on finite-dimensional real normed vector spaces, under standard Lean axioms:

1. **Smooth partition-of-unity approximation (`exists_contDiff_approx_of_continuousOn`)**:
   any continuous map on a compact subset $K \subseteq E$ can be approximated uniformly on $K$ by a
   globally $C^\infty$ map.
2. **Smooth idempotent retraction (`exists_contDiffOn_idempotentRetraction`)**:
   via the implicit function theorem applied to $Y^2(1 + X) - 1 = 0$ in `E →L[ℝ] E`, an analytic
   retraction $R(A) = \tfrac{1}{2}(1 + (2A - 1)Y(4(A^2 - A)))$ onto exact idempotents preserving
   commutation and annihilation by orthogonal idempotents.
3. **Spectral trichotomy uniqueness and existence from normal hyperbolicity**:
   uniqueness of exponential trichotomy projections, exact identification of `Pc*` with the
   projection onto $T_x^{(1)} M_0$ along the hyperbolic normal bundle, and uniform exponential
   decay under continuous perturbation.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, Cham, 2015, Chapter 3.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff

/-! ### Smooth Partition-of-Unity Approximation on Compact Sets -/

section SmoothApprox

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every continuous function `f : E → F` on a compact subset `K ⊆ E` of a finite-dimensional real
normed space can be uniformly approximated on `K` within any `ε > 0` by a globally $C^\infty$ map
`g : E → F`. -/
theorem exists_contDiff_approx_of_continuousOn
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ ↦ 0, contDiff_const, by simp⟩
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, dist y x < 2 * r → ‖f y - f x‖ < ε := by
    intro x hx
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.mp hf x hx ε hε
    exact ⟨δ / 2, half_pos hδ, fun y hy hyx ↦ by
      rw [← dist_eq_norm]
      exact hδf y hy (by linarith)⟩
  choose r hr_pos hr_bound using hrad
  have hcut : ∀ x : K, ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
      closedBall x.val (r x.val x.property) ⊆ interior (ψ ⁻¹' {1}) ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ ball x.val (2 * r x.val x.property) := fun x ↦
    (isCompact_closedBall x.val (r x.val x.property)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith [hr_pos x.val x.property]))
  choose ψ hψ_cd hψ_rng hψ_one _ hψ_supp using hcut
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x.val x.property) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x.val x.property))
    (fun _ ↦ isOpen_ball) hcov
  let S : E → ℝ := fun y ↦ ∑ i ∈ s, ψ i y
  have hS_cd : ContDiff ℝ ∞ S :=
    ContDiff.sum fun i _ ↦ hψ_cd i
  have hψ_nn : ∀ (i : K) (y : E), 0 ≤ ψ i y := fun i y ↦ (hψ_rng i ⟨y, rfl⟩).1
  have hS_pos_K : ∀ y ∈ K, 0 < S y := by
    intro y hy
    obtain ⟨i, his, hyi⟩ := mem_iUnion₂.mp (hs hy)
    have h1 : ψ i y = 1 :=
      interior_subset (hψ_one i (ball_subset_closedBall hyi))
    have hle : ψ i y ≤ S y :=
      Finset.single_le_sum (fun j _ ↦ hψ_nn j y) his
    linarith
  let U : Set E := {y : E | 0 < S y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hS_cd.continuous
  have hKU : K ⊆ U := hS_pos_K
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_supp⟩ := hK.exists_contDiff_cutoff hU_open hKU
  let h : E → F := fun y ↦ (S y)⁻¹ • ∑ i ∈ s, ψ i y • f i.val
  have hh_cd : ContDiffOn ℝ ∞ h U := by
    have hinv : ContDiffOn ℝ ∞ (fun y ↦ (S y)⁻¹) U :=
      hS_cd.contDiffOn.inv fun y hy ↦ ne_of_gt hy
    have hsum : ContDiffOn ℝ ∞ (fun y ↦ ∑ i ∈ s, ψ i y • f i.val) U :=
      ContDiffOn.sum fun i _ ↦ (hψ_cd i).contDiffOn.smul contDiffOn_const
    exact hinv.smul hsum
  let g : E → F := fun y ↦ χ y • h y
  have hg_cd : ContDiff ℝ ∞ g :=
    hh_cd.contDiff_smul_of_tsupport_subset hU_open hχ_cd.contDiffOn hχ_supp
  refine ⟨g, hg_cd, fun y hy ↦ ?_⟩
  have hχy : χ y = 1 := interior_subset (hχ_one hy)
  have hSy : 0 < S y := hS_pos_K y hy
  have hgy : g y - f y = (S y)⁻¹ • ∑ i ∈ s, ψ i y • (f i.val - f y) := by
    simp only [g, hχy, one_smul, h]
    have hsum_f : ∑ i ∈ s, ψ i y • f y = S y • f y := by
      rw [← Finset.sum_smul]
    rw [Finset.sum_congr rfl (fun i _ ↦ smul_sub (ψ i y) (f i.val) (f y)),
      Finset.sum_sub_distrib, hsum_f, smul_sub, inv_smul_smul₀ hSy.ne']
  rw [hgy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSy.le)]
  have hnorm_sum : ‖∑ i ∈ s, ψ i y • (f i.val - f y)‖ ≤ ∑ i ∈ s, ψ i y * ‖f i.val - f y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hψ_nn i y)]
  have hterm_le : ∀ i ∈ s, ψ i y * ‖f i.val - f y‖ ≤ ψ i y * ε := fun i _ ↦ by
    by_cases h0 : ψ i y = 0
    · simp [h0]
    · have hy_supp : y ∈ tsupport (ψ i) := subset_tsupport _ h0
      have hy_ball : dist y i.val < 2 * r i.val i.property := hψ_supp i hy_supp
      have hlt : ‖f i.val - f y‖ < ε := by
        rw [norm_sub_rev]
        exact hr_bound i.val i.property y hy hy_ball
      exact mul_le_mul_of_nonneg_left hlt.le (hψ_nn i y)
  obtain ⟨i₀, hi₀s, hyi₀⟩ := mem_iUnion₂.mp (hs hy)
  have hψi₀ : ψ i₀ y = 1 := interior_subset (hψ_one i₀ (ball_subset_closedBall hyi₀))
  have hstrict : ψ i₀ y * ‖f i₀.val - f y‖ < ψ i₀ y * ε := by
    rw [hψi₀, one_mul, one_mul, norm_sub_rev]
    exact hr_bound i₀.val i₀.property y hy
        (by linarith [mem_ball.mp hyi₀, hr_pos i₀.val i₀.property])
  have hsum_lt : ∑ i ∈ s, ψ i y * ‖f i.val - f y‖ < ∑ i ∈ s, ψ i y * ε :=
    Finset.sum_lt_sum hterm_le ⟨i₀, hi₀s, hstrict⟩
  have hsum_eq : ∑ i ∈ s, ψ i y * ε = S y * ε := by
    rw [← Finset.sum_mul]
  calc
    (S y)⁻¹ * ‖∑ i ∈ s, ψ i y • (f i.val - f y)‖
        ≤ (S y)⁻¹ * ∑ i ∈ s, ψ i y * ‖f i.val - f y‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hSy.le)
    _ < (S y)⁻¹ * (S y * ε) := by
          rw [← hsum_eq]
          exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSy)
    _ = ε := inv_mul_cancel_left₀ hSy.ne' ε

end SmoothApprox

/-! ### Smooth Idempotent Retraction via Implicit Function Theorem -/

section IdempotentRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Noncommutative local uniqueness of square roots near `1` in a normed ring: if `Z² = Y²` and
both `Z` and `Y` lie strictly within distance `1 / 2` of `1`, then `Z = Y`. -/
private lemma eq_of_sq_eq_of_norm_sub_one_lt {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {Z Y : R} (hsq : Z * Z = Y * Y) (hZ : ‖Z - 1‖ < 1 / 2) (hY : ‖Y - 1‖ < 1 / 2) :
    Z = Y := by
  let a : R := Z - 1
  let b : R := Y - 1
  have hZa : Z = 1 + a := by simp [a]
  have hYb : Y = 1 + b := by simp [b]
  have hid : (a - b) + (a - b) = -(a * (a - b) + (a - b) * b) := by
    have h0 : Z * Z - Y * Y = 0 := sub_eq_zero.mpr hsq
    rw [hZa, hYb] at h0
    have hexp : (1 + a) * (1 + a) - (1 + b) * (1 + b) =
        ((a - b) + (a - b)) + (a * (a - b) + (a - b) * b) := by
      noncomm_ring
    rw [hexp] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : 2 * ‖a - b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
    have htwo : ‖(a - b) + (a - b)‖ = 2 * ‖a - b‖ := by
      rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      2 * ‖a - b‖ = ‖(a - b) + (a - b)‖ := htwo.symm
      _ = ‖-(a * (a - b) + (a - b) * b)‖ := by rw [hid]
      _ = ‖a * (a - b) + (a - b) * b‖ := norm_neg _
      _ ≤ ‖a * (a - b)‖ + ‖(a - b) * b‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a - b‖ + ‖a - b‖ * ‖b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (‖a‖ + ‖b‖) * ‖a - b‖ := by ring
  have hnorm0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rw [hZa, hYb, hab]

/-- **Smooth idempotent retraction** on `E →L[ℝ] E`: there exist `ρ > 0` and a $C^\infty$ map
`ret` on `{A | ‖A * A - A‖ < ρ}` such that `ret A` is idempotent, `ret P = P` for every idempotent
`P`, `ret` preserves commutation (`Commute B A → Commute B (ret A)`), and `ret` preserves
annihilation by orthogonal idempotents (`Q² = Q`, `Q * A = 0`, `A * Q = 0` implies `Q * ret A = 0`
and `ret A * Q = 0`). -/
theorem exists_contDiffOn_idempotentRetraction :
    ∃ (ρ : ℝ) (ret : (E →L[ℝ] E) → (E →L[ℝ] E)),
      0 < ρ ∧
      ContDiffOn ℝ ∞ ret {A | ‖A * A - A‖ < ρ} ∧
      (∀ A, ‖A * A - A‖ < ρ → IsIdempotentElem (ret A)) ∧
      (∀ P, IsIdempotentElem P → ret P = P) ∧
      (∀ A B, ‖A * A - A‖ < ρ → Commute B A → Commute B (ret A)) ∧
      (∀ A Q, ‖A * A - A‖ < ρ → IsIdempotentElem Q → Q * A = 0 → A * Q = 0 →
        Q * ret A = 0 ∧ ret A * Q = 0) := by
  let R := E →L[ℝ] E
  let Φ : R × R → R := fun p ↦ p.2 * p.2 * (1 + p.1) - 1
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    ((contDiff_snd.mul contDiff_snd).mul (contDiff_const.add contDiff_fst)).sub contDiff_const
  have hΦ0 : Φ (0, 1) = 0 := by simp [Φ]
  have hD₂Φ : HasFDerivAt (fun Y : R ↦ Φ (0, Y)) ((2 : ℝ) • ContinuousLinearMap.id ℝ R) 1 := by
    have hdiag : HasFDerivAt (fun Y : R ↦ (Y, Y))
        ((ContinuousLinearMap.id ℝ R).prod (ContinuousLinearMap.id ℝ R)) 1 :=
      (hasFDerivAt_id (1 : R)).prodMk (hasFDerivAt_id (1 : R))
    have hbil := (ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.hasFDerivAt ((1 : R), (1 : R))
    have hmul : HasFDerivAt (fun Y : R ↦ Y * Y)
        (((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv ((1 : R), (1 : R))).comp
          ((ContinuousLinearMap.id ℝ R).prod (ContinuousLinearMap.id ℝ R))) 1 :=
      hbil.comp (f := fun Y : R ↦ (Y, Y)) (1 : R) hdiag
    have hsub := hmul.sub_const (1 : R)
    have hfun : (fun Y : R ↦ Φ (0, Y)) = fun Y : R ↦ Y * Y - 1 := by
      ext Y; simp [Φ]
    rw [hfun]
    convert hsub using 1
    ext H
    simp [two_smul]
  have hcomp_deriv : fderiv ℝ Φ (0, 1) ∘L ContinuousLinearMap.inr ℝ R R =
      (2 : ℝ) • ContinuousLinearMap.id ℝ R := by
    have h1 : HasFDerivAt (fun Y : R ↦ Φ (0, Y))
        (fderiv ℝ Φ (0, 1) ∘L ContinuousLinearMap.inr ℝ R R) 1 := by
      have hd := (hΦ_cd.differentiable (by simp) (0, 1)).hasFDerivAt
      have hinr : HasFDerivAt (fun Y : R ↦ ((0 : R), Y)) (ContinuousLinearMap.inr ℝ R R) 1 :=
        (hasFDerivAt_const (0 : R) (1 : R)).prodMk (hasFDerivAt_id (1 : R))
      exact hd.comp 1 hinr
    exact h1.unique hD₂Φ
  have hinv2 : (fderiv ℝ Φ (0, 1) ∘L ContinuousLinearMap.inr ℝ R R).IsInvertible := by
    rw [hcomp_deriv]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ R) ?_ ?_
    · ext H; simp [smul_smul]
    · ext H; simp [smul_smul]
  have hΦ_at : ContDiffAt ℝ ∞ Φ (0, 1) := hΦ_cd.contDiffAt
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨W, hW_open, h0W, hY_cd⟩ :=
    hΦ_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ (0, 1)) hne0
      hinv2
  let Y : R → R := hΦ_at.implicitFunction hne0 hinv2
  have hY0 : Y 0 = 1 := hΦ_at.implicitFunction_apply_self hne0 hinv2
  have hY_eq_ev : ∀ᶠ X in 𝓝 (0 : R), Φ (X, Y X) = 0 := by
    simpa [hΦ0] using hΦ_at.eventually_apply_implicitFunction hne0 hinv2
  have hY_cont0 : ContinuousAt Y 0 :=
    (hY_cd.continuousOn.continuousAt (hW_open.mem_nhds h0W))
  have hY_near1 : ∀ᶠ X in 𝓝 (0 : R), ‖Y X - 1‖ < 1 / 4 := by
    have hlt : ‖Y 0 - 1‖ < 1 / 4 := by rw [hY0, sub_self, norm_zero]; norm_num
    exact (hY_cont0.sub continuousAt_const).norm.eventually (gt_mem_nhds hlt)
  have hgood : ∀ᶠ X in 𝓝 (0 : R),
      X ∈ W ∧ ‖X‖ < 1 / 2 ∧ ‖Y X - 1‖ < 1 / 4 ∧ Y X * Y X * (1 + X) = 1 := by
    filter_upwards [hW_open.mem_nhds h0W,
      Metric.ball_mem_nhds (0 : R) (by norm_num : (0 : ℝ) < 1 / 2),
      hY_near1, hY_eq_ev] with X hXW hXb hYn hYeq
    refine ⟨hXW, by simpa [mem_ball_zero_iff] using hXb, hYn, ?_⟩
    exact sub_eq_zero.mp hYeq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hgood
  have hY_prop : ∀ X : R, ‖X‖ < r →
      X ∈ W ∧ ‖X‖ < 1 / 2 ∧ ‖Y X - 1‖ < 1 / 4 ∧ Y X * Y X * (1 + X) = 1 := fun X hX ↦
    hr_sub (by simpa [dist_zero_right] using hX)
  have hY_comm : ∀ X B : R, ‖X‖ < r → Commute B X → Commute B (Y X) := by
    intro X B hX hBX
    obtain ⟨_, hXhalf, hY4, hYsq⟩ := hY_prop X hX
    let f_u : ℝ → R := fun t ↦ 1 + t • B
    have hf_cont : Continuous f_u := continuous_const.add (continuous_id.smul continuous_const)
    have hf_at0 : ContinuousAt f_u 0 := hf_cont.continuousAt
    have hfu0 : f_u 0 = 1 := by simp [f_u]
    have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (f_u t) := by
      have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ‖-(t • B)‖ < 1 := by
        have h0 : ‖-((0 : ℝ) • B)‖ < 1 := by simp
        exact ((continuous_id.smul continuous_const).neg.norm.continuousAt).eventually
          (gt_mem_nhds h0)
      filter_upwards [hlt] with t ht
      have hu := (Units.oneSub (-(t • B)) ht).isUnit
      simpa [Units.val_oneSub, f_u, sub_neg_eq_add] using hu
    have hconj_cont : ContinuousAt (fun t : ℝ ↦ f_u t * Y X * Ring.inverse (f_u t) - 1) 0 := by
      have hinv_at : ContinuousAt (fun t : ℝ ↦ Ring.inverse (f_u t)) 0 := by
        have h1 : ContinuousAt (Ring.inverse : R → R) (f_u 0) := by
          rw [hfu0]
          exact (contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) (1 : Rˣ)).continuousAt
        exact h1.comp hf_at0
      exact ((hf_at0.mul continuousAt_const).mul hinv_at).sub continuousAt_const
    have hconj_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f_u t * Y X * Ring.inverse (f_u t) - 1‖ < 1 / 2 := by
      have h0 : ‖f_u 0 * Y X * Ring.inverse (f_u 0) - 1‖ < 1 / 2 := by
        simp [f_u]; linarith
      exact hconj_cont.norm.eventually (gt_mem_nhds h0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hu_ev.and hconj_ev)
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    obtain ⟨⟨u, hu⟩, hZ_lt⟩ := hδ (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith)
    have hu_eq : (u : R) = 1 + t • B := hu
    have hu_inv : Ring.inverse (f_u t) = (u⁻¹ : Rˣ) := by
      rw [← hu, Ring.inverse_unit]
    let Z : R := (u : R) * Y X * (u⁻¹ : Rˣ)
    have hZ_lt' : ‖Z - 1‖ < 1 / 2 := by
      simpa [Z, ← hu, hu_inv] using hZ_lt
    have hu_commX : Commute (u : R) X := by
      rw [hu_eq]
      exact (Commute.one_left X).add_left (hBX.smul_left t)
    have hu_comm1X : Commute (u : R) (1 + X) := (Commute.one_right _).add_right hu_commX
    have huinv_comm1X : Commute ((u⁻¹ : Rˣ) : R) (1 + X) :=
      hu_comm1X.units_inv_left
    have hZsq : Z * Z * (1 + X) = Y X * Y X * (1 + X) := by
      have h1 : Z * Z = (u : R) * (Y X * Y X) * (u⁻¹ : Rˣ) := by
        simp only [Z, mul_assoc, Units.inv_mul_cancel_left]
      calc
        Z * Z * (1 + X)
            = (u : R) * (Y X * Y X) * ((u⁻¹ : Rˣ) * (1 + X)) := by rw [h1]; simp only [mul_assoc]
        _ = (u : R) * (Y X * Y X) * ((1 + X) * (u⁻¹ : Rˣ)) := by rw [huinv_comm1X.eq]
        _ = (u : R) * (Y X * Y X * (1 + X)) * (u⁻¹ : Rˣ) := by simp only [mul_assoc]
        _ = (u : R) * 1 * (u⁻¹ : Rˣ) := by rw [hYsq]
        _ = 1 := by rw [mul_one, Units.mul_inv]
        _ = Y X * Y X * (1 + X) := hYsq.symm
    have h1X_unit : IsUnit (1 + X) := by
      have h := (Units.oneSub (-X) (by rw [norm_neg]; linarith)).isUnit
      simpa [Units.val_oneSub, sub_neg_eq_add] using h
    have hZsq_eq : Z * Z = Y X * Y X := h1X_unit.mul_right_cancel hZsq
    have hZY : Z = Y X := eq_of_sq_eq_of_norm_sub_one_lt hZsq_eq hZ_lt' (by linarith)
    have huY : (u : R) * Y X = Y X * (u : R) := by
      have := congrArg (· * (u : R)) hZY
      simpa [Z, mul_assoc] using this
    rw [hu_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at huY
    have hsmul : t • (B * Y X) = t • (Y X * B) := add_left_cancel huY
    exact smul_right_injective R ht_pos.ne' hsmul
  let ρ : ℝ := r / 4
  have hρ_pos : 0 < ρ := by positivity
  let ret : R → R := fun A ↦ (1 / 2 : ℝ) • (1 + (2 • A - 1) * Y (4 • (A * A - A)))
  refine ⟨ρ, ret, hρ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · have hX_cd : ContDiff ℝ ∞ (fun A : R ↦ (4 : ℝ) • (A * A - A)) := by
      have hid : ContDiff ℝ ∞ (fun A : R ↦ A) := contDiff_id
      exact (contDiff_const (c := (4 : ℝ))).smul ((hid.mul hid).sub hid)
    have hmaps : MapsTo (fun A : R ↦ (4 : ℝ) • (A * A - A)) {A : R | ‖A * A - A‖ < ρ} W := by
      intro A hA
      have h4 : ‖(4 : ℝ) • (A * A - A)‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        change ‖A * A - A‖ < r / 4 at hA
        linarith
      exact (hY_prop _ h4).1
    have hS_cd : ContDiffOn ℝ ∞ (fun A : R ↦ (2 : ℝ) • A - 1) {A : R | ‖A * A - A‖ < ρ} := by
      have hid : ContDiff ℝ ∞ (fun A : R ↦ A) := contDiff_id
      exact (((contDiff_const (c := (2 : ℝ))).smul hid).sub contDiff_const).contDiffOn
    have hYcomp : ContDiffOn ℝ ∞ (fun A : R ↦ Y ((4 : ℝ) • (A * A - A)))
        {A : R | ‖A * A - A‖ < ρ} :=
      hY_cd.comp hX_cd.contDiffOn hmaps
    have hret_eq : ret = fun A : R ↦
        (1 / 2 : ℝ) • (1 + ((2 : ℝ) • A - 1) * Y ((4 : ℝ) • (A * A - A))) := by
      funext A
      dsimp only [ret]
      rw [show (2 : ℕ) • A = (2 : ℝ) • A by norm_cast,
        show (4 : ℕ) • (A * A - A) = (4 : ℝ) • (A * A - A) by norm_cast]
    rw [hret_eq]
    exact (contDiffOn_const (c := (1 / 2 : ℝ))).smul
      ((contDiffOn_const (c := (1 : R))).add (hS_cd.mul hYcomp))
  · intro A hA
    have h4 : ‖4 • (A * A - A)‖ < r := by
      rw [show (4 : ℕ) • (A * A - A) = (4 : ℝ) • (A * A - A) by norm_cast,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      dsimp [ρ] at hA; linarith
    obtain ⟨_, _, _, hYsq⟩ := hY_prop _ h4
    let S : R := 2 • A - 1
    let X : R := 4 • (A * A - A)
    have hSsq : S * S = 1 + X := by
      dsimp [S, X]
      simp only [two_smul, show (4 : ℕ) • (A * A - A) = (A * A - A) + (A * A - A) +
        (A * A - A) + (A * A - A) by module]
      noncomm_ring
    have hSX : Commute S X := by
      have h1 : S * (S * S - 1) = (S * S - 1) * S := by noncomm_ring
      have hX_eq : X = S * S - 1 := by rw [hSsq]; abel
      rw [hX_eq]
      exact h1
    have hSY : Commute S (Y X) := hY_comm X S h4 hSX
    have hXY : Commute X (Y X) := hY_comm X X h4 (Commute.refl X)
    have h1XY : Commute (1 + X) (Y X) := (Commute.one_left _).add_left hXY
    have hSYsq : (S * Y X) * (S * Y X) = 1 := by
      calc
        (S * Y X) * (S * Y X) = S * (Y X * S) * Y X := by simp only [mul_assoc]
        _ = S * (S * Y X) * Y X := by rw [hSY.eq]
        _ = (S * S) * (Y X * Y X) := by simp only [mul_assoc]
        _ = (1 + X) * (Y X * Y X) := by rw [hSsq]
        _ = (Y X * Y X) * (1 + X) := (h1XY.mul_right h1XY).eq
        _ = 1 := hYsq
    change ret A * ret A = ret A
    simp only [ret, smul_mul_smul_comm]
    have hprod : (1 + S * Y X) * (1 + S * Y X) = (2 : ℝ) • (1 + S * Y X) := by
      rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hSYsq, two_smul]
      abel
    rw [show (2 • A - 1) * Y (4 • (A * A - A)) = S * Y X from rfl, hprod, smul_smul]
    norm_num
  · intro P hP
    have h0 : P * P - P = 0 := sub_eq_zero.mpr hP.eq
    simp only [ret, h0, smul_zero, hY0, mul_one]
    rw [add_sub_cancel, show (2 : ℕ) • P = (2 : ℝ) • P by norm_cast, smul_smul]
    norm_num
  · intro A B hA hBA
    have h4 : ‖4 • (A * A - A)‖ < r := by
      rw [show (4 : ℕ) • (A * A - A) = (4 : ℝ) • (A * A - A) by norm_cast,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      dsimp [ρ] at hA; linarith
    have hBX : Commute B (4 • (A * A - A)) :=
      ((hBA.mul_right hBA).sub_right hBA).smul_right 4
    have hBS : Commute B (2 • A - 1) :=
      (hBA.smul_right 2).sub_right (Commute.one_right B)
    have hBY : Commute B (Y (4 • (A * A - A))) := hY_comm _ B h4 hBX
    exact ((Commute.one_right B).add_right (hBS.mul_right hBY)).smul_right (1 / 2 : ℝ)
  · intro A Q hA hQ hQA hAQ
    have h4 : ‖4 • (A * A - A)‖ < r := by
      rw [show (4 : ℕ) • (A * A - A) = (4 : ℝ) • (A * A - A) by norm_cast,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      dsimp [ρ] at hA; linarith
    obtain ⟨_, _, hY4, hYsq⟩ := hY_prop _ h4
    let X : R := 4 • (A * A - A)
    have hQA_comm : Commute Q A := by rw [Commute, SemiconjBy, hQA, hAQ]
    have hQX : Q * X = 0 := by
      dsimp [X]
      rw [mul_smul_comm, mul_sub, ← mul_assoc, hQA, zero_mul, sub_self, smul_zero]
    have hQY_comm : Commute Q (Y X) :=
      hY_comm X Q h4 (((hQA_comm.mul_right hQA_comm).sub_right hQA_comm).smul_right 4)
    have hQ_sq : Q * (Y X * Y X - 1) = 0 := by
      have h1 : Q * (Y X * Y X * (1 + X)) = Q * (Y X * Y X) := by
        have hQ_slide : Q * (Y X * Y X) * X = (Y X * Y X) * (Q * X) := by
          rw [(hQY_comm.mul_right hQY_comm).eq, mul_assoc]
        calc
          Q * (Y X * Y X * (1 + X))
              = Q * (Y X * Y X) * (1 + X) := by simp only [mul_assoc]
          _ = Q * (Y X * Y X) + Q * (Y X * Y X) * X := by rw [mul_add, mul_one]
          _ = Q * (Y X * Y X) + (Y X * Y X) * (Q * X) := by rw [hQ_slide]
          _ = Q * (Y X * Y X) := by rw [hQX, mul_zero, add_zero]
      rw [mul_sub, mul_one, ← h1, hYsq, mul_one, sub_self]
    have hfact : Q * (Y X - 1) * (Y X + 1) = 0 := by
      have heq : (Y X - 1) * (Y X + 1) = Y X * Y X - 1 := by noncomm_ring
      rw [mul_assoc, heq, hQ_sq]
    have hYp1_unit : IsUnit (Y X + 1) := by
      have hnorm : ‖(-(1 / 2 : ℝ)) • (Y X - 1)‖ < 1 := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hu := (Units.oneSub ((-(1 / 2 : ℝ)) • (Y X - 1)) hnorm).isUnit
      have heq : (1 : R) - (-(1 / 2 : ℝ)) • (Y X - 1) = (1 / 2 : ℝ) • (Y X + 1) := by
        rw [neg_smul, sub_neg_eq_add, smul_sub, smul_add]
        have h1 : (1 : R) - (1 / 2 : ℝ) • (1 : R) = (1 / 2 : ℝ) • (1 : R) := by
          nth_rw 1 [← one_smul ℝ (1 : R)]
          rw [← sub_smul]; norm_num
        rw [add_sub_assoc', ← sub_add_eq_add_sub, h1, add_comm]
      rw [Units.val_oneSub, heq] at hu
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (Y X + 1)) = Y X + 1 := by
        rw [smul_smul]; norm_num
      rw [← h2]
      rcases hu with ⟨u, hu⟩
      refine ⟨⟨(2 : ℝ) • (u : R), (1 / 2 : ℝ) • ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, ?_⟩
      · rw [smul_mul_smul_comm, Units.mul_inv]; norm_num
      · rw [smul_mul_smul_comm, Units.inv_mul]; norm_num
      · simpa using congrArg ((2 : ℝ) • ·) hu
    have hQY1 : Q * (Y X - 1) = 0 :=
      hYp1_unit.mul_right_cancel (hfact.trans (zero_mul _).symm)
    have hQY : Q * Y X = Q := sub_eq_zero.mp (by simpa [mul_sub] using hQY1)
    have hQret : Q * ret A = 0 := by
      simp only [ret, mul_smul_comm, mul_add, mul_one, ← mul_assoc]
      have hQS : Q * (2 • A - 1) = -Q := by
        rw [mul_sub, mul_one, mul_smul_comm, hQA, smul_zero, zero_sub]
      rw [hQS, neg_mul, hQY, add_neg_cancel, smul_zero]
    have hcommret : Commute Q (ret A) := by
      have hBX : Commute Q (4 • (A * A - A)) :=
        ((hQA_comm.mul_right hQA_comm).sub_right hQA_comm).smul_right 4
      have hBS : Commute Q (2 • A - 1) :=
        (hQA_comm.smul_right 2).sub_right (Commute.one_right Q)
      exact ((Commute.one_right Q).add_right (hBS.mul_right (hY_comm _ Q h4 hBX))).smul_right _
    exact ⟨hQret, hcommret.eq.symm.trans hQret⟩

end IdempotentRetraction

/-! ### Exponential Trichotomy Uniqueness and Local Smooth Block-Diagonalization -/

section SpectralSplittingSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `P`, `Q`, `X` commute with `A` and `‖exp(t A) P‖ ≤ C₁ e^{r₁ t}`,
`‖exp(-t A) Q‖ ≤ C₂ e^{r₂ t}` for all `t ≥ 0` with `r₁ + r₂ < 0`, then `P * X * Q = 0`. -/
lemma clm_mul_eq_zero_of_exp_decay {A P Q X : E →L[ℝ] E}
    (hAP : Commute A P) (_hAQ : Commute A Q) (hAX : Commute A X)
    {C₁ C₂ r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (hr : r₁ + r₂ < 0)
    (hP : ∀ t : ℝ, 0 ≤ t → ∀ w : E, ‖NormedSpace.exp (t • A) (P w)‖ ≤ C₁ * Real.exp (r₁ * t) * ‖w‖)
    (hQ : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp ((-t) • A) (Q v)‖ ≤ C₂ * Real.exp (r₂ * t) * ‖v‖) :
    P * X * Q = 0 := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  ext v
  have hle : ∀ t : ℝ, 0 ≤ t →
      ‖(P * X * Q) v‖ ≤ (C₁ * ‖X‖ * C₂ * ‖v‖) * Real.exp ((r₁ + r₂) * t) := by
    intro t ht
    have hcomm_exp : Commute (NormedSpace.exp (t • A)) (P * X) :=
      ((hAP.smul_left t).exp_left).mul_right ((hAX.smul_left t).exp_left)
    have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left t |>.smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have hid : (P * X * Q) v =
        NormedSpace.exp (t • A) (P (X (NormedSpace.exp ((-t) • A) (Q v)))) := by
      have h1 : NormedSpace.exp (t • A) * P * X * NormedSpace.exp ((-t) • A) * Q =
          P * X * Q := by
        calc
          NormedSpace.exp (t • A) * P * X * NormedSpace.exp ((-t) • A) * Q
              = (NormedSpace.exp (t • A) * (P * X)) * NormedSpace.exp ((-t) • A) * Q := by
                simp only [mul_assoc]
          _ = ((P * X) * NormedSpace.exp (t • A)) * NormedSpace.exp ((-t) • A) * Q := by
                rw [hcomm_exp.eq]
          _ = (P * X) * (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * Q := by
                simp only [mul_assoc]
          _ = P * X * Q := by rw [hcancel, mul_one]
      simpa only [mul_apply_eq_comp] using congrArg (· v) h1.symm
    rw [hid]
    calc
      ‖NormedSpace.exp (t • A) (P (X (NormedSpace.exp ((-t) • A) (Q v))))‖
          ≤ C₁ * Real.exp (r₁ * t) * ‖X (NormedSpace.exp ((-t) • A) (Q v))‖ := hP t ht _
      _ ≤ C₁ * Real.exp (r₁ * t) * (‖X‖ * ‖NormedSpace.exp ((-t) • A) (Q v)‖) := by
            gcongr; exact X.le_opNorm _
      _ ≤ C₁ * Real.exp (r₁ * t) * (‖X‖ * (C₂ * Real.exp (r₂ * t) * ‖v‖)) := by
            gcongr; exact hQ t ht v
      _ = (C₁ * ‖X‖ * C₂ * ‖v‖) * (Real.exp (r₁ * t) * Real.exp (r₂ * t)) := by ring
      _ = (C₁ * ‖X‖ * C₂ * ‖v‖) * Real.exp ((r₁ + r₂) * t) := by
            rw [← Real.exp_add, add_mul]
  have htend : Tendsto (fun t : ℝ ↦ (C₁ * ‖X‖ * C₂ * ‖v‖) * Real.exp ((r₁ + r₂) * t))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (r₁ + r₂) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (C₁ * ‖X‖ * C₂ * ‖v‖)
  have hle0 : ‖(P * X * Q) v‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨0, hle⟩)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- **Uniqueness of exponential trichotomy projections**: if the same operator `A` admits two
exponential trichotomies whose growth/decay gaps overlap (`γ₁ < α₂` and `γ₂ < α₁`), then the
projections coincide identically. -/
theorem hasExponentialTrichotomy_unique_projs
    {A Pc₁ Ps₁ Pu₁ Pc₂ Ps₂ Pu₂ : E →L[ℝ] E} {Kc₁ Kh₁ γ₁ α₁ Kc₂ Kh₂ γ₂ α₂ : ℝ}
    (h₁ : _root_.Dynamics.HasExponentialTrichotomy A Pc₁ Ps₁ Pu₁ Kc₁ Kh₁ γ₁ α₁)
    (h₂ : _root_.Dynamics.HasExponentialTrichotomy A Pc₂ Ps₂ Pu₂ Kc₂ Kh₂ γ₂ α₂)
    (hγ₁α₂ : γ₁ < α₂) (hγ₂α₁ : γ₂ < α₁) :
    Pc₁ = Pc₂ ∧ Ps₁ = Ps₂ ∧ Pu₁ = Pu₂ := by
  rcases h₁ with ⟨_, _, _, _, _, _, _, _, _, hsum₁, hcA₁, hsA₁, huA₁, hKc₁, hKh₁, hγ₁, hγα₁,
    hbc₁, hbs₁, hbu₁⟩
  rcases h₂ with ⟨_, _, _, _, _, _, _, _, _, hsum₂, hcA₂, hsA₂, huA₂, hKc₂, hKh₂, hγ₂, hγα₂,
    hbc₂, hbs₂, hbu₂⟩
  have hα₁ : 0 < α₁ := lt_of_le_of_lt hγ₁ hγα₁
  have hα₂ : 0 < α₂ := lt_of_le_of_lt hγ₂ hγα₂
  have hzero {P Q : E →L[ℝ] E} (hAP : Commute A P) (hAQ : Commute A Q)
      {C₁ C₂ r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : r₁ + r₂ < 0)
      (hP : ∀ t ≥ 0, ∀ w, ‖NormedSpace.exp (t • A) (P w)‖ ≤ C₁ * Real.exp (r₁ * t) * ‖w‖)
      (hQ : ∀ t ≥ 0, ∀ v, ‖NormedSpace.exp ((-t) • A) (Q v)‖ ≤ C₂ * Real.exp (r₂ * t) * ‖v‖) :
      P * Q = 0 := by
    simpa using clm_mul_eq_zero_of_exp_decay hAP hAQ (Commute.one_right A) hC₁ hC₂ hr hP hQ
  have hzero_neg {P Q : E →L[ℝ] E} (hAP : Commute A P) (hAQ : Commute A Q)
      {C₁ C₂ r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : r₁ + r₂ < 0)
      (hP : ∀ t ≥ 0, ∀ w, ‖NormedSpace.exp ((-t) • A) (P w)‖ ≤ C₁ * Real.exp (r₁ * t) * ‖w‖)
      (hQ : ∀ t ≥ 0, ∀ v, ‖NormedSpace.exp (t • A) (Q v)‖ ≤ C₂ * Real.exp (r₂ * t) * ‖v‖) :
      P * Q = 0 := by
    have := clm_mul_eq_zero_of_exp_decay (A := -A) hAP.neg_left hAQ.neg_left (Commute.one_right _)
      hC₁ hC₂ hr (fun t ht w ↦ by simpa [smul_neg, neg_smul] using hP t ht w)
      (fun t ht v ↦ by simpa [smul_neg, neg_smul] using hQ t ht v)
    simpa using this
  have hbc₁' : ∀ t ≥ 0, ∀ w, ‖NormedSpace.exp (t • A) (Pc₁ w)‖ ≤ Kc₁ * Real.exp (γ₁ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [abs_of_nonneg ht] using hbc₁ t w
  have hbc₁_neg : ∀ t ≥ 0, ∀ w,
      ‖NormedSpace.exp ((-t) • A) (Pc₁ w)‖ ≤ Kc₁ * Real.exp (γ₁ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [abs_neg, abs_of_nonneg ht] using hbc₁ (-t) w
  have hbc₂' : ∀ t ≥ 0, ∀ w, ‖NormedSpace.exp (t • A) (Pc₂ w)‖ ≤ Kc₂ * Real.exp (γ₂ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [abs_of_nonneg ht] using hbc₂ t w
  have hbc₂_neg : ∀ t ≥ 0, ∀ w,
      ‖NormedSpace.exp ((-t) • A) (Pc₂ w)‖ ≤ Kc₂ * Real.exp (γ₂ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [abs_neg, abs_of_nonneg ht] using hbc₂ (-t) w
  have hbu₁' : ∀ t ≥ 0, ∀ w,
      ‖NormedSpace.exp ((-t) • A) (Pu₁ w)‖ ≤ Kh₁ * Real.exp (-α₁ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [mul_neg, neg_mul] using hbu₁ (-t) (by linarith) w
  have hbu₂' : ∀ t ≥ 0, ∀ w,
      ‖NormedSpace.exp ((-t) • A) (Pu₂ w)‖ ≤ Kh₂ * Real.exp (-α₂ * t) * ‖w‖ :=
    fun t ht w ↦ by simpa [mul_neg, neg_mul] using hbu₂ (-t) (by linarith) w
  have hs₁c₂ : Ps₁ * Pc₂ = 0 := hzero hsA₁ hcA₂ hKh₁.le hKc₂.le (by linarith) hbs₁ hbc₂_neg
  have hs₁u₂ : Ps₁ * Pu₂ = 0 := hzero hsA₁ huA₂ hKh₁.le hKh₂.le (by linarith) hbs₁ hbu₂'
  have hc₁s₂ : Pc₁ * Ps₂ = 0 := hzero_neg hcA₁ hsA₂ hKc₁.le hKh₂.le (by linarith) hbc₁_neg hbs₂
  have hu₁s₂ : Pu₁ * Ps₂ = 0 := hzero_neg huA₁ hsA₂ hKh₁.le hKh₂.le (by linarith) hbu₁' hbs₂
  have hu₁c₂ : Pu₁ * Pc₂ = 0 := hzero_neg huA₁ hcA₂ hKh₁.le hKc₂.le (by linarith) hbu₁' hbc₂'
  have hc₁u₂ : Pc₁ * Pu₂ = 0 := hzero hcA₁ huA₂ hKc₁.le hKh₂.le (by linarith) hbc₁' hbu₂'
  have hPs : Ps₁ = Ps₂ := by
    have hL : Ps₁ = Ps₁ * Ps₂ := by
      have := congrArg (Ps₁ * ·) hsum₂
      rw [mul_one, mul_add, mul_add, hs₁c₂, hs₁u₂, zero_add, add_zero] at this
      exact this.symm
    have hR : Ps₂ = Ps₁ * Ps₂ := by
      have := congrArg (· * Ps₂) hsum₁
      rw [one_mul, add_mul, add_mul, hc₁s₂, hu₁s₂, zero_add, add_zero] at this
      exact this.symm
    exact hL.trans hR.symm
  have hPu : Pu₁ = Pu₂ := by
    have hL : Pu₁ = Pu₁ * Pu₂ := by
      have := congrArg (Pu₁ * ·) hsum₂
      rw [mul_one, mul_add, mul_add, hu₁c₂, hu₁s₂, zero_add, zero_add] at this
      exact this.symm
    have hR : Pu₂ = Pu₁ * Pu₂ := by
      have := congrArg (· * Pu₂) hsum₁
      rw [one_mul, add_mul, add_mul, hc₁u₂, hs₁u₂, add_zero, zero_add] at this
      exact this.symm
    exact hL.trans hR.symm
  have hPc : Pc₁ = Pc₂ := by
    have h1 : Pc₁ = 1 - Ps₁ - Pu₁ := by rw [← hsum₁]; abel
    have h2 : Pc₂ = 1 - Ps₂ - Pu₂ := by rw [← hsum₂]; abel
    rw [h1, h2, hPs, hPu]
  exact ⟨hPc, hPs, hPu⟩

/-- If `A * P = 0`, then `exp (t • A) (P v) = P v` for all `t : ℝ` and `v : E`. -/
lemma exp_apply_eq_self_of_mul_eq_zero {A P : E →L[ℝ] E} (hAP : A * P = 0)
    (t : ℝ) (v : E) : NormedSpace.exp (t • A) (P v) = P v := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hsc : SemiconjBy P (0 : E →L[ℝ] E) (t • A) := by
    rw [SemiconjBy, mul_zero, smul_mul_assoc, hAP, smul_zero]
  have hexp : NormedSpace.exp (t • A) * P = P := by
    have h := hsc.exp_right.eq
    rw [NormedSpace.exp_zero, mul_one] at h
    exact h.symm
  simpa only [mul_apply_eq_comp] using congrArg (· v) hexp

/-- At every point `x ∈ M₀` of a normally hyperbolic equilibrium submanifold
(`Dynamics.IsNormallyHyperbolicEquilSet F M₀ d`), `A = fderiv ℝ F x` admits an exponential
trichotomy whose center projection `Pc` satisfies `A * Pc = 0`, `range Pc = T_x^{(1)} M₀`, and
`ker Pc = N` for the hyperbolic normal complement `N`. -/
theorem exists_hasExponentialTrichotomy_of_normallyHyperbolic
    {F : E → E} {M₀ : Set E} {d : ℕ}
    (hnh : _root_.Dynamics.IsNormallyHyperbolicEquilSet F M₀ d)
    {x : E} (hx : x ∈ M₀) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ),
      0 < Kh ∧ 0 < α ∧
      fderiv ℝ F x * Pc = 0 ∧
      LinearMap.range Pc.toLinearMap =
        _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x ∧
      ∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧
          _root_.Dynamics.HasExponentialTrichotomy (fderiv ℝ F x) Pc Ps Pu Kc Kh γ α := by
  let A : E →L[ℝ] E := fderiv ℝ F x
  let T : Submodule ℝ E := _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x
  have hT_ker : T ≤ LinearMap.ker A.toLinearMap :=
    _root_.Dynamics.geomTangentSubspace_le_ker_of_eq_zero
      (fun y hy ↦ (hnh.2.1 y hy).1) (hnh.2.1 x hx).2
  obtain ⟨N, hTN, hN_inv, hN_spec⟩ := hnh.2.2 x hx
  let L_N : ↥N →ₗ[ℝ] ↥N := A.toLinearMap.restrict hN_inv
  let pN : Polynomial ℝ := L_N.charpoly
  have hpN_roots : ∀ z : ℂ, Polynomial.aeval z pN = 0 → z.re ≠ 0 := fun z hz ↦
    hN_spec z ((_root_.Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly L_N z).mpr hz)
  have hpN_ann_N : ∀ w : E, w ∈ N → Polynomial.aeval A pN w = 0 := by
    intro w hw
    have hch : Polynomial.aeval L_N pN = 0 := LinearMap.aeval_self_charpoly L_N
    have hpow : ∀ (n : ℕ) (u : ↥N), ((L_N ^ n) u : E) = (A ^ n) (u : E) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg A (ih u)
    have hrel : ∀ (q : Polynomial ℝ) (u : ↥N),
        (Polynomial.aeval L_N q u : E) = Polynomial.aeval A q (u : E) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        intro u
        simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_apply, ih₁, ih₂]
      | monomial n c =>
        intro u
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, LinearMap.smul_apply, Submodule.coe_smul, smul_apply]
        exact congrArg (c • ·) (hpow n u)
    have h0 := congrArg (fun f : ↥N →ₗ[ℝ] ↥N ↦ (f ⟨w, hw⟩ : E)) hch
    simpa [hrel pN ⟨w, hw⟩] using h0
  let p : Polynomial ℝ := Polynomial.X * pN
  have hpA : Polynomial.aeval A p = 0 := by
    ext v
    have hv : v ∈ T ⊔ N := by rw [hTN.sup_eq_top]; trivial
    obtain ⟨t, ht, n, hn, rfl⟩ := Submodule.mem_sup.mp hv
    simp only [p, map_mul, Polynomial.aeval_X, mul_apply_eq_comp, zero_apply, map_add]
    have hAt : A (Polynomial.aeval A pN t) = 0 := by
      have hcomm : Commute A (Polynomial.aeval A pN) := by
        simpa only [Polynomial.aeval_X] using
          (Commute.all Polynomial.X pN).map (Polynomial.aeval A)
      have h1 : A (Polynomial.aeval A pN t) = Polynomial.aeval A pN (A t) :=
        congrArg (· t) hcomm.eq
      have hAt0 : A t = 0 := LinearMap.mem_ker.mp (hT_ker ht)
      rw [h1, hAt0, map_zero]
    rw [hAt, hpN_ann_N n hn, map_zero, add_zero]
  obtain ⟨ps, pu, hcop_su, hmul_su, hps_roots, hpu_roots⟩ :=
    pN.exists_isCoprime_mul_eq_of_re_ne_zero hpN_roots
  have hcop_cs : IsCoprime (Polynomial.X : Polynomial ℝ) ps :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦
      if hz : Polynomial.aeval z (Polynomial.X : Polynomial ℝ) = 0 then
        .inr fun hz' ↦ (hps_roots z hz').ne (by simpa using congrArg Complex.re hz)
      else .inl hz
  have hcop_cu : IsCoprime (Polynomial.X : Polynomial ℝ) pu :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦
      if hz : Polynomial.aeval z (Polynomial.X : Polynomial ℝ) = 0 then
        .inr fun hz' ↦ (hpu_roots z hz').ne' (by simpa using congrArg Complex.re hz)
      else .inl hz
  obtain ⟨ec, es, eu, hbez⟩ := Polynomial.exists_bezout_three hcop_cs hcop_cu hcop_su
  have hmul : Polynomial.X * ps * pu = p := by rw [mul_assoc, hmul_su]
  let Pc : E →L[ℝ] E := Polynomial.aeval A (ec * (ps * pu))
  let Ps : E →L[ℝ] E := Polynomial.aeval A (es * (Polynomial.X * pu))
  let Pu : E →L[ℝ] E := Polynomial.aeval A (eu * (Polynomial.X * ps))
  have hvan (q : Polynomial ℝ) : Polynomial.aeval A (q * p) = 0 := by rw [map_mul, hpA, mul_zero]
  have hann {q₁ q₂ r : Polynomial ℝ} (hr : q₁ * q₂ = r * p) :
      Polynomial.aeval A q₁ * Polynomial.aeval A q₂ = 0 := by
    rw [← map_mul, hr, hvan]
  have hsum : Pc + Ps + Pu = 1 := by
    change Polynomial.aeval A (ec * (ps * pu)) + Polynomial.aeval A (es * (Polynomial.X * pu)) +
      Polynomial.aeval A (eu * (Polynomial.X * ps)) = 1
    rw [← map_add, ← map_add, hbez, map_one]
  have hcs : Pc * Ps = 0 := hann (r := ec * es * pu) (by rw [← hmul]; ring)
  have hsc : Ps * Pc = 0 := hann (r := ec * es * pu) (by rw [← hmul]; ring)
  have hcu : Pc * Pu = 0 := hann (r := ec * eu * ps) (by rw [← hmul]; ring)
  have huc : Pu * Pc = 0 := hann (r := ec * eu * ps) (by rw [← hmul]; ring)
  have hsu : Ps * Pu = 0 := hann (r := es * eu * Polynomial.X) (by rw [← hmul]; ring)
  have hus : Pu * Ps = 0 := hann (r := es * eu * Polynomial.X) (by rw [← hmul]; ring)
  have hidem {P Q R : E →L[ℝ] E} (hPQR : P + Q + R = 1) (hPQ : P * Q = 0) (hPR : P * R = 0) :
      IsIdempotentElem P := by
    have h1 := congrArg (P * ·) hPQR
    rwa [mul_add, mul_add, mul_one, hPQ, hPR, add_zero, add_zero] at h1
  have hPc : IsIdempotentElem Pc := hidem hsum hcs hcu
  have hPs : IsIdempotentElem Ps := hidem (by rw [← hsum]; abel) hsc hsu
  have hPu : IsIdempotentElem Pu := hidem (by rw [← hsum]; abel) huc hus
  have hcomm (q : Polynomial ℝ) : Commute A (Polynomial.aeval A q) := by
    simpa only [Polynomial.aeval_X] using (Commute.all Polynomial.X q).map (Polynomial.aeval A)
  have hcA : Commute A Pc := hcomm _
  have hsA : Commute A Ps := hcomm _
  have huA : Commute A Pu := hcomm _
  have hAPc : A * Pc = 0 := by
    simpa only [Polynomial.aeval_X] using
      hann (q₁ := Polynomial.X) (q₂ := ec * (ps * pu)) (r := ec) (by rw [← hmul]; ring)
  have hPc_T : ∀ t ∈ T, Pc t = t := by
    intro t ht
    have hAt : A t = 0 := LinearMap.mem_ker.mp (hT_ker ht)
    have hPs_t : Ps t = 0 := by
      have hfac : es * (Polynomial.X * pu) = (es * pu) * Polynomial.X := by ring
      change Polynomial.aeval A (es * (Polynomial.X * pu)) t = 0
      rw [hfac, map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hAt, map_zero]
    have hPu_t : Pu t = 0 := by
      have hfac : eu * (Polynomial.X * ps) = (eu * ps) * Polynomial.X := by ring
      change Polynomial.aeval A (eu * (Polynomial.X * ps)) t = 0
      rw [hfac, map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hAt, map_zero]
    have h1 := congrArg (· t) hsum
    simp only [add_apply, one_apply_eq_self, hPs_t, hPu_t, add_zero] at h1
    exact h1
  have hPc_N : ∀ n ∈ N, Pc n = 0 := by
    intro n hn
    change Polynomial.aeval A (ec * (ps * pu)) n = 0
    rw [hmul_su, map_mul, mul_apply_eq_comp, hpN_ann_N n hn, map_zero]
  have hrange : LinearMap.range Pc.toLinearMap = T := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ T ⊔ N := by rw [hTN.sup_eq_top]; trivial
      obtain ⟨t, ht, n, hn, rfl⟩ := Submodule.mem_sup.mp hv
      change Pc (t + n) ∈ T
      rw [map_add, hPc_T t ht, hPc_N n hn, add_zero]
      exact ht
    · intro t ht
      exact ⟨t, hPc_T t ht⟩
  have hdecay_of_ann : ∀ (B₀ P₀ : E →L[ℝ] E) (q₀ : Polynomial ℝ),
      IsIdempotentElem P₀ → Commute B₀ P₀ → Polynomial.aeval B₀ q₀ * P₀ = 0 →
      (∀ z : ℂ, Polynomial.aeval z q₀ = 0 → z.re < 0) →
      ∃ K₀ α₀ : ℝ, 0 < K₀ ∧ 0 < α₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : E,
        ‖NormedSpace.exp (t • B₀) (P₀ v)‖ ≤ K₀ * Real.exp (-α₀ * t) * ‖v‖ := by
    intro B₀ P₀ q₀ hP₀ hB₀P₀ hq₀ hq₀_r
    let B : E →L[ℝ] E := B₀ * P₀ - (1 - P₀)
    have hBP₀ : B * P₀ = B₀ * P₀ := by
      dsimp [B]; rw [sub_mul, mul_assoc, hP₀.eq, sub_mul, one_mul, hP₀.eq, sub_self, sub_zero]
    have hBc : Commute B P₀ :=
      (hB₀P₀.mul_left (Commute.refl P₀)).sub_left
        ((Commute.one_left P₀).sub_left (Commute.refl P₀))
    have hqB : Polynomial.aeval B (q₀ * (Polynomial.X + 1)) = 0 := by
      have h1 : B + 1 = P₀ * (B₀ + 1) := by dsimp [B]; rw [mul_add, mul_one, ← hB₀P₀.eq]; abel
      have hsc : SemiconjBy P₀ B₀ B := hB₀P₀.eq.symm.trans hBP₀.symm
      have hqBP : Polynomial.aeval B q₀ * P₀ = Polynomial.aeval B₀ q₀ * P₀ := by
        rw [Polynomial.aeval_eq_smeval, Polynomial.aeval_eq_smeval, ← (hsc.smeval_right q₀).eq,
          (hB₀P₀.symm.smeval_right q₀).eq]
      rw [map_mul, map_add, Polynomial.aeval_X, map_one, h1, ← mul_assoc, hqBP, hq₀, zero_mul]
    have hqB_r (z : ℂ) (hz : Polynomial.aeval z (q₀ * (Polynomial.X + 1)) = 0) : z.re < 0 := by
      rw [map_mul, map_add, Polynomial.aeval_X, map_one, mul_eq_zero] at hz
      exact hz.elim (hq₀_r z) fun h1 ↦ by rw [eq_neg_of_add_eq_zero_left h1]; norm_num
    obtain ⟨K, α, hK, hα, h⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hqB hqB_r
    refine ⟨K * (‖P₀‖ + 1), α, mul_pos hK (by positivity), hα, fun t ht v ↦ ?_⟩
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    have hsc : SemiconjBy P₀ (t • B) (t • B₀) :=
      (hBc.smul_left t).eq.symm.trans (by rw [smul_mul_assoc, smul_mul_assoc, hBP₀])
    have hexp : NormedSpace.exp (t • B₀) * P₀ = NormedSpace.exp (t • B) * P₀ := by
      rw [← hsc.exp_right.eq, (hBc.smul_left t).exp_left.eq]
    have hPv : ‖P₀ v‖ ≤ (‖P₀‖ + 1) * ‖v‖ :=
      (P₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
    calc
      ‖NormedSpace.exp (t • B₀) (P₀ v)‖
          = ‖(NormedSpace.exp (t • B) * P₀) v‖ := by
            rw [← mul_apply_eq_comp, hexp]
      _ ≤ ‖NormedSpace.exp (t • B)‖ * ‖P₀ v‖ := (NormedSpace.exp (t • B)).le_opNorm _
      _ ≤ (K * Real.exp (-α * t)) * ((‖P₀‖ + 1) * ‖v‖) :=
            mul_le_mul (h t ht) hPv (norm_nonneg _) (by positivity)
      _ = K * (‖P₀‖ + 1) * Real.exp (-α * t) * ‖v‖ := by ring
  have hps_ann : Polynomial.aeval A ps * Ps = 0 := hann (r := es) (by rw [← hmul]; ring)
  have hpu_ann : Polynomial.aeval (-A) (pu.comp (-Polynomial.X)) * Pu = 0 := by
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg]
    exact hann (q₁ := pu) (q₂ := eu * (Polynomial.X * ps)) (r := eu) (by rw [← hmul]; ring)
  have hpu_neg_r (z : ℂ) (hz : Polynomial.aeval z (pu.comp (-Polynomial.X)) = 0) : z.re < 0 := by
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
    simpa using hpu_roots (-z) hz
  obtain ⟨K₁, α₁, hK₁, hα₁, hbound_s⟩ := hdecay_of_ann A Ps ps hPs hsA hps_ann hps_roots
  obtain ⟨K₂, α₂, hK₂, hα₂, hbound_u⟩ :=
    hdecay_of_ann (-A) Pu (pu.comp (-Polynomial.X)) hPu huA.neg_left hpu_ann hpu_neg_r
  have hexp_c : ∀ t : ℝ, ∀ v : E, NormedSpace.exp (t • A) (Pc v) = Pc v :=
    exp_apply_eq_self_of_mul_eq_zero hAPc
  refine ⟨Pc, Ps, Pu, max K₁ K₂, min α₁ α₂, lt_max_of_lt_left hK₁, lt_min hα₁ hα₂, hAPc, hrange,
    fun γ hγ hγα ↦ ⟨‖Pc‖ + 1, by positivity, hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum,
      hcA, hsA, huA, by positivity, lt_max_of_lt_left hK₁, hγ.le, hγα, ?_, ?_, ?_⟩⟩
  · intro t v
    rw [hexp_c t v]
    have hexp1 : (1 : ℝ) ≤ Real.exp (γ * |t|) := Real.one_le_exp (by positivity)
    calc
      ‖Pc v‖ ≤ ‖Pc‖ * ‖v‖ := Pc.le_opNorm v
      _ ≤ (‖Pc‖ + 1) * 1 * ‖v‖ := by nlinarith [norm_nonneg v]
      _ ≤ (‖Pc‖ + 1) * Real.exp (γ * |t|) * ‖v‖ := by gcongr
  · intro t ht v
    refine (hbound_s t ht v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ α₂]))
      (Real.exp_nonneg _) (by positivity)
  · intro t ht v
    rw [show t • A = (-t) • (-A) by rw [neg_smul_neg]]
    refine (hbound_u (-t) (by linarith) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ α₂]))
      (Real.exp_nonneg _) (by positivity)

/-- **Uniform exponential decay under continuous perturbation** (via the discrete power trick at a
fixed contraction time `T₀ > 0`): if `B x` and idempotent `P x` vary continuously at `x₀`, commute
near `x₀`, and satisfy `‖exp (t • B x₀) (P x₀ v)‖ ≤ K₀ e^{-α₀ t} ‖v‖` for `t ≥ 0`, then uniform
constants `K', α' > 0` hold on a neighborhood of `x₀`. -/
lemma exists_uniform_exp_decay_of_cont {X : Type*} [TopologicalSpace X]
    {B P : X → (E →L[ℝ] E)} {x₀ : X} {K₀ α₀ : ℝ}
    (hB_cont : ContinuousAt B x₀) (hP_cont : ContinuousAt P x₀)
    (hP_idem : ∀ᶠ x in 𝓝 x₀, IsIdempotentElem (P x))
    (hBP_comm : ∀ᶠ x in 𝓝 x₀, Commute (B x) (P x))
    (hK₀ : 0 < K₀) (hα₀ : 0 < α₀)
    (hdecay₀ : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • B x₀) (P x₀ v)‖ ≤ K₀ * Real.exp (-α₀ * t) * ‖v‖) :
    ∃ K' α' : ℝ, 0 < K' ∧ 0 < α' ∧
      ∀ᶠ x in 𝓝 x₀, ∀ t : ℝ, 0 ≤ t → ∀ v : E,
        ‖NormedSpace.exp (t • B x) (P x v)‖ ≤ K' * Real.exp (-α' * t) * ‖v‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let T₀ : ℝ := max 1 ((Real.log (4 * K₀) + 1) / α₀)
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by linarith
  have hT₀_bound : K₀ * Real.exp (-α₀ * T₀) ≤ 1 / 4 := by
    have h1 : (Real.log (4 * K₀) + 1) / α₀ ≤ T₀ := le_max_right _ _
    have h2 : Real.log (4 * K₀) + 1 ≤ α₀ * T₀ := by
      have := (div_le_iff₀ hα₀).mp h1; linarith
    have h3 : -α₀ * T₀ ≤ -Real.log (4 * K₀) := by linarith
    have hexp : Real.exp (-α₀ * T₀) ≤ (4 * K₀)⁻¹ := by
      calc
        Real.exp (-α₀ * T₀) ≤ Real.exp (-Real.log (4 * K₀)) := Real.exp_le_exp.mpr h3
        _ = (Real.exp (Real.log (4 * K₀)))⁻¹ := Real.exp_neg _
        _ = (4 * K₀)⁻¹ := by rw [Real.exp_log (by positivity)]
    calc
      K₀ * Real.exp (-α₀ * T₀) ≤ K₀ * (4 * K₀)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp
  have hop0 : ‖NormedSpace.exp (T₀ • B x₀) * P x₀‖ < 1 / 2 := by
    have hle : ‖NormedSpace.exp (T₀ • B x₀) * P x₀‖ ≤ 1 / 4 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      rw [mul_apply_eq_comp]
      exact (hdecay₀ T₀ hT₀_pos.le v).trans (mul_le_mul_of_nonneg_right hT₀_bound (norm_nonneg v))
    linarith
  have hcont_T : ContinuousAt (fun x ↦ NormedSpace.exp (T₀ • B x) * P x) x₀ := by
    have h0 : ContinuousAt (fun x ↦ T₀ • B x) x₀ := hB_cont.const_smul T₀
    have h1 : ContinuousAt (fun x ↦ NormedSpace.exp (T₀ • B x)) x₀ :=
      (NormedSpace.exp_continuous.continuousAt).comp h0
    exact h1.mul hP_cont
  have hev_half : ∀ᶠ x in 𝓝 x₀, ‖NormedSpace.exp (T₀ • B x) * P x‖ < 1 / 2 :=
    hcont_T.norm.eventually (gt_mem_nhds hop0)
  have hev_B : ∀ᶠ x in 𝓝 x₀, ‖B x‖ < ‖B x₀‖ + 1 :=
    hB_cont.norm.eventually (gt_mem_nhds (by linarith))
  have hev_P : ∀ᶠ x in 𝓝 x₀, ‖P x‖ < ‖P x₀‖ + 1 :=
    hP_cont.norm.eventually (gt_mem_nhds (by linarith))
  let M : ℝ := Real.exp (T₀ * (‖B x₀‖ + 1)) * (‖P x₀‖ + 1) + 1
  have hM_pos : 0 < M := by positivity
  let α' : ℝ := Real.log 2 / T₀
  have hα'_pos : 0 < α' := div_pos (Real.log_pos (by norm_num)) hT₀_pos
  refine ⟨2 * M, α', by positivity, hα'_pos, ?_⟩
  filter_upwards [hP_idem, hBP_comm, hev_half, hev_B, hev_P] with x hPx hBPx hhalf hBx hPx_b
  intro t ht v
  let n : ℕ := Nat.floor (t / T₀)
  let r : ℝ := t - (n : ℝ) * T₀
  have hn_le : (n : ℝ) ≤ t / T₀ := Nat.floor_le (div_nonneg ht hT₀_pos.le)
  have hlt_succ : t / T₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T₀)
  have hr_nn : 0 ≤ r := by
    dsimp [r]
    have := (le_div_iff₀ hT₀_pos).mp hn_le
    linarith
  have hr_le : r ≤ T₀ := by
    dsimp [r]
    have := (div_lt_iff₀ hT₀_pos).mp hlt_succ
    linarith
  have hpow_eq : ∀ k : ℕ,
      NormedSpace.exp (((k : ℝ) * T₀) • B x) * P x =
        (NormedSpace.exp (T₀ • B x) * P x) ^ k * P x := by
    intro k
    induction k with
    | zero => simp [NormedSpace.exp_zero]
    | succ k ih =>
      have hcomm_k : Commute (T₀ • B x) (((k : ℝ) * T₀) • B x) :=
        ((Commute.refl (B x)).smul_left T₀).smul_right ((k : ℝ) * T₀)
      have hexp_split : NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * T₀) • B x) =
          NormedSpace.exp (T₀ • B x) * NormedSpace.exp (((k : ℝ) * T₀) • B x) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, add_smul,
          NormedSpace.exp_add_of_commute hcomm_k]
      have hcomm_P : Commute (NormedSpace.exp (((k : ℝ) * T₀) • B x)) (P x) :=
        (hBPx.smul_left _).exp_left
      rw [hexp_split, mul_assoc, ih, pow_succ', mul_assoc]
      have h1 : NormedSpace.exp (T₀ • B x) * ((NormedSpace.exp (T₀ • B x) * P x) ^ k * P x) =
          (NormedSpace.exp (T₀ • B x) * P x) * ((NormedSpace.exp (T₀ • B x) * P x) ^ k * P x) := by
        have hP_comm_pow : Commute (P x) ((NormedSpace.exp (T₀ • B x) * P x) ^ k) := by
          have hP_e : Commute (P x) (NormedSpace.exp (T₀ • B x) * P x) :=
            ((hBPx.symm.smul_right T₀).exp_right).mul_right (Commute.refl (P x))
          exact hP_e.pow_right k
        calc
          NormedSpace.exp (T₀ • B x) * ((NormedSpace.exp (T₀ • B x) * P x) ^ k * P x)
              = NormedSpace.exp (T₀ • B x) *
                ((NormedSpace.exp (T₀ • B x) * P x) ^ k * (P x * P x)) := by rw [hPx.eq]
          _ = NormedSpace.exp (T₀ • B x) *
                (((NormedSpace.exp (T₀ • B x) * P x) ^ k * P x) * P x) := by simp only [mul_assoc]
          _ = NormedSpace.exp (T₀ • B x) *
                ((P x * (NormedSpace.exp (T₀ • B x) * P x) ^ k) * P x) := by
                  rw [← hP_comm_pow.eq]
          _ = (NormedSpace.exp (T₀ • B x) * P x) *
                ((NormedSpace.exp (T₀ • B x) * P x) ^ k * P x) := by simp only [mul_assoc]
      exact h1
  have hsplit_t : NormedSpace.exp (t • B x) * P x =
      (NormedSpace.exp (r • B x) * P x) * (NormedSpace.exp (T₀ • B x) * P x) ^ n := by
    have hcomm_r : Commute (r • B x) (((n : ℝ) * T₀) • B x) :=
      ((Commute.refl (B x)).smul_left r).smul_right ((n : ℝ) * T₀)
    have ht_eq : t = r + (n : ℝ) * T₀ := by dsimp [r]; ring
    have hP_comm_pow : Commute (P x) ((NormedSpace.exp (T₀ • B x) * P x) ^ n) :=
      (((hBPx.symm.smul_right T₀).exp_right).mul_right (Commute.refl (P x))).pow_right n
    rw [ht_eq, add_smul, NormedSpace.exp_add_of_commute hcomm_r, mul_assoc, hpow_eq n]
    calc
      NormedSpace.exp (r • B x) * ((NormedSpace.exp (T₀ • B x) * P x) ^ n * P x)
          = NormedSpace.exp (r • B x) * (P x * (NormedSpace.exp (T₀ • B x) * P x) ^ n) := by
              rw [hP_comm_pow.eq]
      _ = (NormedSpace.exp (r • B x) * P x) * (NormedSpace.exp (T₀ • B x) * P x) ^ n := by
              simp only [mul_assoc]
  have hnorm_r : ‖NormedSpace.exp (r • B x) * P x‖ ≤ M := by
    have h1 : ‖NormedSpace.exp (r • B x)‖ ≤ Real.exp (T₀ * (‖B x₀‖ + 1)) := by
      refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le (r • B x)).trans
        (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_of_nonneg hr_nn]
      exact mul_le_mul hr_le hBx.le (norm_nonneg _) hT₀_pos.le
    calc
      ‖NormedSpace.exp (r • B x) * P x‖ ≤ ‖NormedSpace.exp (r • B x)‖ * ‖P x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.exp (T₀ * (‖B x₀‖ + 1)) * (‖P x₀‖ + 1) :=
        mul_le_mul h1 hPx_b.le (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ M := by dsimp [M]; linarith
  have hnorm_pow : ‖(NormedSpace.exp (T₀ • B x) * P x) ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hhalf.le (norm_nonneg _) (by positivity))
  have hhalf_exp : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-α' * t) := by
    have h1 : (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [h1]
    have h2 : 2 * Real.exp (-α' * t) = Real.exp (Real.log 2 - α' * t) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    rw [h2]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hαt : α' * t = Real.log 2 * (t / T₀) := by dsimp [α']; ring
    rw [hαt]
    nlinarith
  have hnorm_tot : ‖NormedSpace.exp (t • B x) * P x‖ ≤ 2 * M * Real.exp (-α' * t) := by
    rw [hsplit_t]
    calc
      ‖(NormedSpace.exp (r • B x) * P x) * (NormedSpace.exp (T₀ • B x) * P x) ^ n‖
          ≤ ‖NormedSpace.exp (r • B x) * P x‖ * ‖(NormedSpace.exp (T₀ • B x) * P x) ^ n‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (1 / 2 : ℝ) ^ n := mul_le_mul hnorm_r hnorm_pow (norm_nonneg _) hM_pos.le
      _ ≤ M * (2 * Real.exp (-α' * t)) := mul_le_mul_of_nonneg_left hhalf_exp hM_pos.le
      _ = 2 * M * Real.exp (-α' * t) := by ring
  rw [← mul_apply_eq_comp]
  exact ((NormedSpace.exp (t • B x) * P x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hnorm_tot (norm_nonneg v))

end SpectralSplittingSmooth

end PaperLib.Dynamics
