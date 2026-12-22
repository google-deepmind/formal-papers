module

public import PaperLib.Geometry.Convex.InnerParallel.LambdaLens

import PaperLib.Geometry.SpaceForm.CutoffVariation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Euclidean Reverse Inradius Inequality, Perimeter Matching, and Polytope Approximation

This module proves the Euclidean reverse inradius inequality with lens equality rigidity,
establishes the existence of a perimeter-matched $\lambda$-convex lens for every Euclidean
$\lambda$-convex body in $\mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$), and proves Hausdorff
approximation from outside by an antitone sequence of $\lambda$-convex polytopes.

## Main declarations

- `Convex.exists_theta_of_isLambdaConvexBody`: Carathéodory touching set and continuous angular
  profile $\Theta \colon \mathbb{S}^{n-1} \to [0, \pi / 2]$ on the origin-centered inscribed
  ball.
- `Convex.euclidean_reverse_inradius_area_le`, `Convex.euclidean_reverse_inradius`: equal-inradius
  and equal-perimeter Euclidean reverse inradius inequalities with full $\lambda$-lens rigidity.
- `Convex.frontier_pos_of_isLambdaConvexBody`, `Convex.exists_isLambdaLens_same_perimeter`:
  positivity of boundary Hausdorff measure and existence of a perimeter-matched $\lambda$-convex
  lens.
- `Convex.exists_antitone_isLambdaPolytope_tendsto_hausdorffDist`: antitone Hausdorff approximation
  from outside by $\lambda$-convex polytopes.
- `Convex.isLambdaConvexBody_not_isLambdaLens_witness`: strict-separation witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

section ReverseInradiusAndApprox

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h] at h1

private def translateIso {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.addLeft v

private lemma translateIso_apply {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    translateIso v x = v + x := rfl

private lemma isometryEquiv_image_frontier {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (K : Set E) : Φ '' frontier K = frontier (Φ '' K) :=
  Φ.toHomeomorph.image_frontier K

private lemma isometryEquiv_image_interior {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (K : Set E) : Φ '' interior K = interior (Φ '' K) :=
  Φ.toHomeomorph.image_interior K

private lemma radialA_zero_eq (lam s : ℝ) : SpaceForm.radialA 0 lam s = 1 - lam * s := by
  simp [SpaceForm.radialA_def]

private lemma radialB_zero_eq (lam s : ℝ) : SpaceForm.radialB 0 lam s = lam := by
  simp [SpaceForm.radialB_def]

private lemma radialLen_zero_eq (lam s θ : ℝ) :
    SpaceForm.radialLen 0 lam s θ =
      (Real.sqrt (1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2) - (1 - lam * s) * Real.cos θ) / lam := by
  simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def]

private lemma cosPhi_zero_eq (lam s θ : ℝ) :
    SpaceForm.cosPhi 0 lam s θ = Real.sqrt (1 - (1 - lam * s) ^ 2 * Real.sin θ ^ 2) := by
  simp [SpaceForm.cosPhi_def, SpaceForm.radialA_def]

private lemma areaDensity_zero_eq (n : ℕ) (lam s θ : ℝ) :
    SpaceForm.areaDensity n 0 lam s θ =
      SpaceForm.radialLen 0 lam s θ ^ (n - 1) / SpaceForm.cosPhi 0 lam s θ := by
  simp [SpaceForm.areaDensity_def]

private lemma volDensity_zero_eq {n : ℕ} (hn : 1 ≤ n) (lam s θ : ℝ) :
    SpaceForm.volDensity n 0 lam s θ = SpaceForm.radialLen 0 lam s θ ^ n / (n : ℝ) := by
  rw [SpaceForm.volDensity_def]
  simp only [TauCeti.curvatureSine_zero_left]
  rw [integral_pow]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
  rw [hsub, hcast, zero_pow (by omega : n ≠ 0), sub_zero]

private lemma admissibleRadius_zero {lam s : ℝ} (hs0 : 0 < s) (hs : s < 1 / lam) :
    SpaceForm.AdmissibleRadius 0 lam s :=
  (SpaceForm.admissibleRadius_iff 0 lam s).mpr ⟨hs0, fun _ ↦ by
    simpa [SpaceForm.lambdaBallRadius_def] using hs⟩

private lemma euclideanLens_translate {n : ℕ} (lam : ℝ) (o : EuclideanSpace ℝ (Fin n))
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    (translateIso o) '' euclideanLens lam 0 e r = euclideanLens lam o e r := by
  ext x
  simp only [mem_image, mem_euclideanLens, translateIso_apply, zero_add, zero_sub, dist_eq_norm]
  set v : EuclideanSpace ℝ (Fin n) := (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))
  refine ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨x - o, ⟨?_, ?_⟩, add_sub_cancel o x⟩⟩
  · subst hy
    refine ⟨?_, ?_⟩
    · rwa [show o + y - (o + v) = y - v by abel]
    · rwa [show o + y - (o - v) = y - -v by abel]
  · rwa [show x - o - v = x - (o + v) by abel]
  · rwa [show x - o - -v = x - (o - v) by abel]

private lemma radialFun_shifted_ball_eq {n : ℕ} {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (q u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialFun (closedBall ((1 / lam - r) • (q : EuclideanSpace ℝ (Fin n))) (1 / lam))
        (u : EuclideanSpace ℝ (Fin n)) =
      (Real.sqrt (1 - (1 - lam * r) ^ 2 * Real.sin (Metric.sphericalDist u q) ^ 2) +
        (1 - lam * r) * ⟪(u : EuclideanSpace ℝ (Fin n)), (q : EuclideanSpace ℝ (Fin n))⟫) /
        lam := by
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  set d : ℝ := R - r
  have hd0 : 0 ≤ d := sub_nonneg.mpr hr
  set a : ℝ := 1 - lam * r
  have ha_eq : a = lam * d := by simp only [a, d, R]; field_simp [hlam.ne']
  have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
  have ha1 : a < 1 := by linarith [mul_pos hlam hr0]
  set c : ℝ := ⟪(u : E), (q : E)⟫
  set θ : ℝ := Metric.sphericalDist u q
  have hcos : Real.cos θ = c := Metric.cos_sphericalDist u q
  have hsin2 : Real.sin θ ^ 2 = 1 - c ^ 2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
  have hrad_pos : 0 < 1 - a ^ 2 * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ), sq_nonneg a]
  set sroot : ℝ := Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) / lam
  have hsroot_pos : 0 < sroot := div_pos (Real.sqrt_pos.mpr hrad_pos) hlam
  set ρ : ℝ := (Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) + a * c) / lam
  have hρ_pos : 0 < ρ := by
    have hsq_gt : (a * c) ^ 2 < 1 - a ^ 2 * Real.sin θ ^ 2 := by rw [hsin2]; nlinarith [sq_nonneg a]
    have h1 : |a * c| < Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
    exact div_pos (by linarith [neg_abs_le (a * c)]) hlam
  have hquad : ∀ t : ℝ, ‖t • (u : E) - d • (q : E)‖ ^ 2 - R ^ 2 = (t - d * c) ^ 2 - sroot ^ 2 :=
    fun t ↦ by
      have hsroot_sq : sroot ^ 2 = (1 - a ^ 2 * Real.sin θ ^ 2) / lam ^ 2 := by
        dsimp only [sroot]; rw [div_pow, Real.sq_sqrt hrad_pos.le]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hd0,
        norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere q, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, sq_abs, hsroot_sq, hsin2, ha_eq]
      dsimp only [R]; field_simp [hlam.ne']; ring
  have hρ_eq : ρ = d * c + sroot := by
    dsimp only [ρ, sroot]; rw [ha_eq]; field_simp [hlam.ne']; ring
  have hset : {t : ℝ | 0 ≤ t ∧ t • (u : E) ∈ closedBall (d • (q : E)) R} = Icc 0 ρ := by
    ext t
    simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    refine and_congr_right fun ht0 ↦ ?_
    have hiff : ‖t • (u : E) - d • (q : E)‖ ≤ R ↔ ‖t • (u : E) - d • (q : E)‖ ^ 2 - R ^ 2 ≤ 0 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg (t • (u : E) - d • (q : E)), one_div_pos.mpr hlam],
       fun h ↦ by nlinarith [norm_nonneg (t • (u : E) - d • (q : E)), one_div_pos.mpr hlam]⟩
    rw [hiff, hquad t, sub_nonpos]
    have hlow : -sroot ≤ t - d * c := by
      have hroot : d * c ≤ sroot := by
        dsimp only [sroot]
        rw [le_div_iff₀ hlam, mul_comm (d * c) lam, ← mul_assoc, ← ha_eq]
        have hsq : (a * c) ^ 2 ≤ 1 - a ^ 2 * Real.sin θ ^ 2 := by rw [hsin2]; nlinarith
        exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs (a * c)) ▸ Real.sqrt_le_sqrt hsq)
      linarith
    have hsq_iff : (t - d * c) ^ 2 ≤ sroot ^ 2 ↔ |t - d * c| ≤ sroot := by
      rw [sq_le_sq, abs_of_pos hsroot_pos]
    rw [hsq_iff, abs_le, hρ_eq]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hlow, by linarith⟩⟩
  rw [radialFun_def, hset, csSup_Icc hρ_pos.le]

private lemma radialCos_eq_cosPhi_zero {lam r θ ρ : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (hρ_pos : 0 < ρ) (hρ_eq : ρ = SpaceForm.radialLen 0 lam r θ) :
    (lam ^ 2 * ρ ^ 2 + 1 - (1 - lam * r) ^ 2) / (2 * lam * ρ) = SpaceForm.cosPhi 0 lam r θ := by
  set a := 1 - lam * r
  set p := SpaceForm.cosPhi 0 lam r θ
  have hℓ : ρ = (p - a * Real.cos θ) / lam := by
    dsimp only [p, a]; rw [hρ_eq, radialLen_zero_eq, cosPhi_zero_eq]
  have hp_sq : p ^ 2 = 1 - a ^ 2 * Real.sin θ ^ 2 := by
    dsimp only [p, a]; rw [cosPhi_zero_eq, Real.sq_sqrt]
    have ha0 : 0 ≤ 1 - lam * r := by
      have := mul_le_mul_of_nonneg_left hr hlam.le
      rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have ha1 : 1 - lam * r < 1 := by linarith [mul_pos hlam hr0]
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  rw [div_eq_iff (by positivity : 2 * lam * ρ ≠ 0), hℓ]
  field_simp [hlam.ne']
  linear_combination (a ^ 2 * Real.sin_sq_add_cos_sq θ) - hp_sq

private lemma areaDensity_zero_strictMono_theta {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 < r) (hr : r < 1 / lam) :
    StrictMonoOn (SpaceForm.areaDensity n 0 lam r) (Icc 0 (Real.pi / 2)) := by
  have hadm := admissibleRadius_zero hr0 hr
  have hb : 0 < SpaceForm.radialB 0 lam r := by simpa [radialB_zero_eq] using hlam
  have htm : SpaceForm.thetaMax 0 lam r = Real.pi / 2 := SpaceForm.thetaMax_of_radialB_nonneg hb.le
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun θ hθ ↦ (SpaceForm.hasDerivAt_areaDensity_theta hn hlam hadm hθ.1
      (by rw [htm]; exact hθ.2) (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt)
    fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      exact SpaceForm.deriv_areaDensity_pos hn hlam hadm hθ.1 (by rw [htm]; exact hθ.2.le)
        (fun h ↦ absurd h hb.not_ge)

/-- Carathéodory touching set and continuous angular profile for a Euclidean $\lambda$-convex body
$K \subseteq \mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$) containing its maximal inscribed ball
$\overline{B}(0, r(K))$ with $r(K) < 1 / \lambda$. -/
theorem exists_theta_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (SpaceForm.inradius K) ⊆ K)
    (hr_lt : SpaceForm.inradius K < 1 / lam) :
    ∃ (Q : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
      Q.Nonempty ∧
      (∀ q ∈ Q, SpaceForm.inradius K • (q : EuclideanSpace ℝ (Fin n)) ∈ frontier K) ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ¬ (Q : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          Metric.openHemisphere (u : EuclideanSpace ℝ (Fin n))) ∧
      Continuous Θ ∧
      (∀ ω, Θ ω ∈ Icc 0 (Real.pi / 2)) ∧
      (∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        radialFun K (ω : EuclideanSpace ℝ (Fin n)) =
          SpaceForm.radialLen 0 lam (SpaceForm.inradius K) (Θ ω)) ∧
      (∀ ω, Θ ω ≤ Metric.sphereSetDist Q ω) ∧
      (∀ q ∈ Q, K ⊆ Metric.closedBall
        ((1 / lam - SpaceForm.inradius K) • (-(q : EuclideanSpace ℝ (Fin n)))) (1 / lam)) ∧
      (μHE[n - 1] (frontier K)).toReal ≤
        ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          SpaceForm.areaDensity n 0 lam (SpaceForm.inradius K) (Θ ω)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∧
      volume.real K =
        ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          SpaceForm.volDensity n 0 lam (SpaceForm.inradius K) (Θ ω)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  set r : ℝ := SpaceForm.inradius K
  set R : ℝ := 1 / lam
  have hr0 : 0 < r := inradius_pos_of_isLambdaConvexBody (by omega) hK
  have hr : r ≤ R := hr_lt.le
  have h0_int : (0 : E) ∈ interior K :=
    interior_mono hball (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  have hadm := admissibleRadius_zero hr0 hr_lt
  have hb : 0 < SpaceForm.radialB 0 lam r := by simpa [radialB_zero_eq] using hlam
  have htm : SpaceForm.thetaMax 0 lam r = Real.pi / 2 := SpaceForm.thetaMax_of_radialB_nonneg hb.le
  have hglob := hK.isGloballyLambdaConvex hn hlam
  obtain ⟨Q, hQ_touch, hQne, -, hQ_hemi⟩ :=
    SpaceForm.exists_finset_touching_euclidean (by omega) hK.1 hr0 hball rfl
  simp only [zero_add] at hQ_touch
  have hQ_supp : ∀ q ∈ Q, K ⊆ closedBall ((R - r) • (-(q : E))) R := by
    intro q hq
    obtain ⟨z, hpz, hKz⟩ := hglob (r • (q : E)) (hQ_touch q hq)
    have hzn : ‖z‖ ≤ R - r := by
      have h1 : closedBall (0 : E) r ⊆ closedBall z R := hball.trans hKz
      by_cases hz0 : z = 0
      · rw [hz0, norm_zero]; linarith
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let w : E := (-(r / ‖z‖)) • z
        have hwB : w ∈ closedBall (0 : E) r := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (div_pos hr0 hz_pos), div_mul_cancel₀ r hz_pos.ne']
        have hwz : ‖w - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using h1 hwB
        rw [show w - z = (-(r / ‖z‖ + 1)) • z by simp only [w]; module, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < r / ‖z‖ + 1), add_mul,
          div_mul_cancel₀ r hz_pos.ne', one_mul] at hwz
        linarith
    have hpz_norm : ‖r • (q : E) - z‖ = R := by rw [mem_sphere, dist_eq_norm] at hpz; exact hpz
    have hz_eq : z = (R - r) • (-(q : E)) := by
      have hsq : ‖z + (R - r) • (q : E)‖ ^ 2 ≤ 0 := by
        have h1 : ‖r • (q : E) - z‖ ^ 2 = r ^ 2 - 2 * r * ⟪(q : E), z⟫ + ‖z‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere q,
            mul_one, real_inner_smul_left]; ring
        rw [hpz_norm] at h1
        have h2 : ‖z + (R - r) • (q : E)‖ ^ 2 =
            ‖z‖ ^ 2 + 2 * (R - r) * ⟪(q : E), z⟫ + (R - r) ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr),
            norm_eq_of_mem_sphere q, mul_one, real_inner_smul_right, real_inner_comm]; ring
        have h3 : ‖z‖ ^ 2 ≤ (R - r) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn 2
        have h4 : 2 * r * (-(R - r)) ≤ 2 * r * ⟪(q : E), z⟫ := by
          have := neg_le_of_abs_le (abs_real_inner_le_norm (q : E) z)
          rw [norm_eq_of_mem_sphere q, one_mul] at this
          nlinarith
        nlinarith [sub_nonneg.mpr hr]
      have hzero : z + (R - r) • (q : E) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hzero
    rwa [← hz_eq]
  have hρ_ge_r : ∀ ω : sphere (0 : E) 1, r ≤ radialFun K (ω : E) := fun ω ↦
    le_csSup (bddAbove_radialSet hK.1 (ne_zero_of_sphere ω))
      ⟨hr0.le, hball (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere ω, mul_one])⟩
  have hρ_le_dist : ∀ ω : sphere (0 : E) 1,
      radialFun K (ω : E) ≤ SpaceForm.radialLen 0 lam r (Metric.sphereSetDist Q ω) := by
    intro ω
    obtain ⟨q, hq, hdist_eq⟩ := Metric.exists_mem_sphereSetDist_eq hQne ω
    have hmem := hQ_supp q hq (radialFun_smul_mem hK.1 (interior_subset h0_int)
      (ne_zero_of_sphere ω))
    have hle_ball : radialFun K (ω : E) ≤
        radialFun (closedBall ((R - r) • (-(q : E))) R) (ω : E) :=
      le_csSup (bddAbove_radialSet (isCompact_closedBall _ R) (ne_zero_of_sphere ω))
        ⟨radialFun_nonneg K _, hmem⟩
    have hball_eq : radialFun (closedBall ((R - r) • (-(q : E))) R) (ω : E) =
        SpaceForm.radialLen 0 lam r (Metric.sphericalDist ω q) := by
      have h1 := radialFun_shifted_ball_eq hlam hr0 hr (-q) ω
      simp only [coe_neg_sphere] at h1
      rw [h1, radialLen_zero_eq, Metric.sphericalDist_neg_right, Real.sin_pi_sub,
        inner_neg_right, Metric.cos_sphericalDist]; ring
    rw [hdist_eq] at hball_eq
    exact hle_ball.trans_eq hball_eq
  have hstrict : StrictMonoOn (SpaceForm.radialLen 0 lam r) (Icc 0 (Real.pi / 2)) :=
    SpaceForm.radialLen_strictMono_theta hlam hadm hb
  have hcont_len : ContinuousOn (SpaceForm.radialLen 0 lam r) (Icc 0 (Real.pi / 2)) :=
    fun θ hθ ↦ (SpaceForm.hasDerivAt_radialLen_theta hlam hadm hθ.1 (by rw [htm]; exact hθ.2)
      (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt
  have hlen0 : SpaceForm.radialLen 0 lam r 0 = r := SpaceForm.radialLen_zero hlam hadm
  have hρ_range : ∀ ω : sphere (0 : E) 1,
      radialFun K (ω : E) ∈
        Icc (SpaceForm.radialLen 0 lam r 0) (SpaceForm.radialLen 0 lam r (Real.pi / 2)) := by
    intro ω
    have hqle := Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hQ_hemi ω
    exact ⟨by rw [hlen0]; exact hρ_ge_r ω, (hρ_le_dist ω).trans
      (hstrict.monotoneOn ⟨Metric.sphereSetDist_nonneg Q ω, hqle⟩ ⟨by positivity, le_rfl⟩ hqle)⟩
  choose Θ hΘ_mem hΘ_eq using fun ω : sphere (0 : E) 1 ↦
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont_len (hρ_range ω)
  have hΘ_cont : Continuous Θ := by
    rw [continuous_iff_continuousAt]
    intro ω₀
    by_contra hnot
    rw [Metric.continuousAt_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hseq⟩ := hnot
    choose ω hω_dist hΘ_dist using fun k : ℕ ↦ hseq (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hθ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (fun k ↦ hΘ_mem (ω k))
    have hω_tend : Tendsto (fun k ↦ ω (φ k)) atTop (𝓝 ω₀) := Metric.tendsto_atTop.mpr fun δ hδ ↦
      let ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      ⟨N, fun k hk ↦ lt_trans (hω_dist (φ k)) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1)) hN)⟩
    have hsb := isStarBody_of_isCompact_convex hK.1 hK.2.1 h0_int
    have hlen_tend1 : Tendsto (fun k ↦ SpaceForm.radialLen 0 lam r (Θ (ω (φ k)))) atTop
        (𝓝 (SpaceForm.radialLen 0 lam r θ₀)) :=
      (hcont_len.continuousWithinAt hθ₀_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_tend
          (Eventually.of_forall fun k ↦ hΘ_mem (ω (φ k))))
    have hlen_tend2 : Tendsto (fun k ↦ SpaceForm.radialLen 0 lam r (Θ (ω (φ k)))) atTop
        (𝓝 (radialFun K (ω₀ : E))) :=
      (hsb.continuous_radialFun.tendsto ω₀ |>.comp hω_tend).congr
        fun k ↦ (hΘ_eq (ω (φ k))).symm
    have hθ_eq : θ₀ = Θ ω₀ := hstrict.injOn hθ₀_mem (hΘ_mem ω₀)
      ((tendsto_nhds_unique hlen_tend1 hlen_tend2).trans (hΘ_eq ω₀).symm)
    have hge : ε ≤ dist θ₀ (Θ ω₀) :=
      ge_of_tendsto (hθ_tend.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ hΘ_dist (φ k))
    rw [hθ_eq, dist_self] at hge; linarith
  have hΘ_le : ∀ ω, Θ ω ≤ Metric.sphereSetDist Q ω := fun ω ↦ by
    have hqle := Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hQ_hemi ω
    exact (hstrict.le_iff_le (hΘ_mem ω) ⟨Metric.sphereSetDist_nonneg Q ω, hqle⟩).mp
      (hΘ_eq ω ▸ hρ_le_dist ω)
  have harea_le : (μHE[n - 1] (frontier K)).toReal ≤
      ∫ ω : sphere (0 : E) 1, SpaceForm.areaDensity n 0 lam r (Θ ω)
        ∂(volume : Measure E).toSphere := by
    rw [euclideanHausdorffMeasure_frontier_eq_integral_radial hn hK.1 hK.2.1 h0_int]
    have hint_lhs := integrable_radial_surface_density hn hK.1 hK.2.1 h0_int
    have hcont_A : ContinuousOn (SpaceForm.areaDensity n 0 lam r) (Icc 0 (Real.pi / 2)) :=
      fun θ hθ ↦ (SpaceForm.hasDerivAt_areaDensity_theta hn hlam hadm hθ.1
        (by rw [htm]; exact hθ.2) (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt
    have hint_rhs : Integrable (fun ω : sphere (0 : E) 1 ↦ SpaceForm.areaDensity n 0 lam r (Θ ω))
        (volume : Measure E).toSphere :=
      (hcont_A.comp_continuous hΘ_cont hΘ_mem).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_differentiableAt_radialExt hK.1 hK.2.1 h0_int] with ω hd
    have hfr_ω : radialBoundaryMap K ω ∈ frontier K := by
      rw [← range_radialBoundaryMap hK.1 hK.2.1 h0_int]; exact mem_range_self ω
    obtain ⟨z, hxz, hKz⟩ := hglob (radialBoundaryMap K ω) hfr_ω
    have hcos_ge := (radialCosAngle_ge_of_subset_closedBall hK.1 hlam hr0 hball hKz hd hxz).2
    have hρ_pos := radialFun_pos_of_zero_mem_interior hK.1 h0_int (ne_zero_of_sphere ω)
    have hp_pos := SpaceForm.cosPhi_pos hlam hadm (hΘ_mem ω).1 (by rw [htm]; exact (hΘ_mem ω).2)
    rw [radialCos_eq_cosPhi_zero hlam hr0 hr hρ_pos (hΘ_eq ω).symm] at hcos_ge
    rw [areaDensity_zero_eq, hΘ_eq ω]
    exact div_le_div_of_nonneg_left (pow_nonneg hρ_pos.le _) hp_pos hcos_ge
  have hvol_eq : volume.real K =
      ∫ ω : sphere (0 : E) 1, SpaceForm.volDensity n 0 lam r (Θ ω)
        ∂(volume : Measure E).toSphere := by
    rw [volume_real_eq_integral_radialFun (by omega) hK.1 hK.2.1 h0_int]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [volDensity_zero_eq (by omega : 1 ≤ n), hΘ_eq ω])
  exact ⟨Q, Θ, hQne, hQ_touch, hQ_hemi, hΘ_cont, hΘ_mem, fun ω ↦ (hΘ_eq ω).symm,
    hΘ_le, hQ_supp, harea_le, hvol_eq⟩

/-- **Euclidean Reverse Inradius Inequality (equal-inradius form with rigidity)**: for $n \ge 2$,
$\lambda > 0$, a $\lambda$-convex body $K \subseteq \mathbb{R}^n$, and a $\lambda$-convex lens
$L \subseteq \mathbb{R}^n$ with $r(K) = r(L)$, we have
$(\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal} \le
  (\mu_{\mathrm{HE}}^{n-1}(\partial L)).\mathrm{toReal}$, with equality if and only if $K$ is a
$\lambda$-convex lens. -/
theorem euclidean_reverse_inradius_area_le {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L) (hinr : SpaceForm.inradius K = SpaceForm.inradius L) :
    (μHE[n - 1] (frontier K)).toReal ≤ (μHE[n - 1] (frontier L)).toReal ∧
      ((μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal ↔
        IsLambdaLens lam K) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfin : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  obtain ⟨hr0, o, -, hball⟩ := exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
  have hr_le : SpaceForm.inradius K ≤ 1 / lam :=
    inradius_le_one_div_of_isLambdaConvexBody hn hlam hK
  rcases hr_le.lt_or_eq with hr_lt | hr_eq
  · let K₀ : Set E := (translateIso (-o)) '' K
    have hK₀ : IsLambdaConvexBody lam K₀ :=
      (isLambdaConvexBody_image_isometryEquiv (translateIso (-o))).mpr hK
    have hinr₀ : SpaceForm.inradius K₀ = SpaceForm.inradius K :=
      SpaceForm.inradius_image_isometryEquiv (translateIso (-o)) K
    have hball₀ : closedBall (0 : E) (SpaceForm.inradius K₀) ⊆ K₀ := by
      rw [hinr₀]
      exact fun x hx ↦ ⟨o + x, hball (by simpa [mem_closedBall, dist_eq_norm] using hx),
        by simp [translateIso_apply]⟩
    have harea₀ : (μHE[n - 1] (frontier K₀)).toReal = (μHE[n - 1] (frontier K)).toReal := by
      rw [show frontier K₀ = (translateIso (-o)) '' frontier K from
        (isometryEquiv_image_frontier (translateIso (-o)) K).symm,
        (translateIso (-o)).isometry.euclideanHausdorffMeasure_image]
    obtain ⟨Q, Θ, hQne, -, hQ_hemi, hΘ_cont, hΘ_mem, hΘ_eq, hΘ_le, -, harea_le, -⟩ :=
      exists_theta_of_isLambdaConvexBody hn hlam hK₀ hball₀ (hinr₀.symm ▸ hr_lt)
    set r := SpaceForm.inradius K₀
    have hadm := admissibleRadius_zero (hinr₀ ▸ hr0) (hinr₀.symm ▸ hr_lt)
    have hb : 0 < SpaceForm.radialB 0 lam r := by simpa [radialB_zero_eq] using hlam
    have htm : SpaceForm.thetaMax 0 lam r = Real.pi / 2 :=
      SpaceForm.thetaMax_of_radialB_nonneg hb.le
    have hcontA : ContinuousOn (SpaceForm.areaDensity n 0 lam r) (Icc 0 (Real.pi / 2)) :=
      fun θ hθ ↦ (SpaceForm.hasDerivAt_areaDensity_theta hn hlam hadm hθ.1
        (by rw [htm]; exact hθ.2) (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt
    have hstrictA := areaDensity_zero_strictMono_theta hn hlam (hinr₀ ▸ hr0) (hinr₀.symm ▸ hr_lt)
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have hQ_mem : ∀ ω, Metric.sphereSetDist Q ω ∈ Icc 0 (Real.pi / 2) := fun ω ↦
      ⟨Metric.sphereSetDist_nonneg Q ω,
        Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hQ_hemi ω⟩
    have hint_Θ : Integrable (fun ω ↦ SpaceForm.areaDensity n 0 lam r (Θ ω))
        (volume : Measure E).toSphere :=
      (hcontA.comp_continuous hΘ_cont hΘ_mem).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_Q : Integrable (fun ω ↦ SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω))
        (volume : Measure E).toSphere :=
      (hcontA.comp_continuous (Metric.continuous_sphereSetDist Q) hQ_mem
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hstep1 : ∫ ω, SpaceForm.areaDensity n 0 lam r (Θ ω) ∂(volume : Measure E).toSphere ≤
        ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω)
          ∂(volume : Measure E).toSphere :=
      integral_mono hint_Θ hint_Q fun ω ↦ hstrictA.monotoneOn (hΘ_mem ω) (hQ_mem ω) (hΘ_le ω)
    have hstep2 : ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω)
          ∂(volume : Measure E).toSphere ≤
        ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.antipodalDist e₀ ω)
          ∂(volume : Measure E).toSphere :=
      Metric.integral_sphereSetDist_le_antipodalDist hfin hQne hQ_hemi e₀ hstrictA.monotoneOn
    have hL_area : (μHE[n - 1] (frontier L)).toReal =
        ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.antipodalDist e₀ ω)
          ∂(volume : Measure E).toSphere := by
      rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL, ← hinr, ← hinr₀,
        SpaceForm.cutoffArea_pi_div_two,
        Metric.integral_antipodalDist_eq hfin e₀ hstrictA.monotoneOn, finrank_euclideanSpace_fin]
    have hle : (μHE[n - 1] (frontier K)).toReal ≤ (μHE[n - 1] (frontier L)).toReal := by
      rw [← harea₀, hL_area]; exact harea_le.trans (hstep1.trans hstep2)
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hK_lens ↦
      (frontier_and_volume_eq_of_isLambdaLens_eq_inradius hn hlam hK_lens hL hinr).1⟩⟩
    rw [← harea₀, hL_area] at heq
    have hEq1 : ∫ ω, SpaceForm.areaDensity n 0 lam r (Θ ω) ∂(volume : Measure E).toSphere =
        ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω)
          ∂(volume : Measure E).toSphere := le_antisymm hstep1 (by linarith)
    have hEq2 : ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω)
          ∂(volume : Measure E).toSphere =
        ∫ ω, SpaceForm.areaDensity n 0 lam r (Metric.antipodalDist e₀ ω)
          ∂(volume : Measure E).toSphere := le_antisymm hstep2 (by linarith)
    obtain ⟨e', hQ_eq⟩ := Metric.eq_antipodal_pair_of_integral_sphereSetDist_eq hfin hQne hQ_hemi
      e₀ hstrictA hEq2
    have hΘ_eq_dist : ∀ ω, Θ ω = Metric.sphereSetDist Q ω := by
      intro ω
      set f : sphere (0 : E) 1 → ℝ := fun ω' ↦
        SpaceForm.areaDensity n 0 lam r (Metric.sphereSetDist Q ω') -
          SpaceForm.areaDensity n 0 lam r (Θ ω')
      have hdiff_zero : ∫ ω', f ω' ∂(volume : Measure E).toSphere = 0 := by
        dsimp only [f]; rw [integral_sub hint_Q hint_Θ, hEq1, sub_self]
      have hdiff_cont : Continuous f :=
        (hcontA.comp_continuous (Metric.continuous_sphereSetDist Q) hQ_mem).sub
          (hcontA.comp_continuous hΘ_cont hΘ_mem)
      have hdiff_nn : ∀ ω', 0 ≤ f ω' := fun ω' ↦
        sub_nonneg.mpr (hstrictA.monotoneOn (hΘ_mem ω') (hQ_mem ω') (hΘ_le ω'))
      have hval_zero : f ω = 0 := by
        by_contra hne
        have hpos : 0 < f ω := lt_of_le_of_ne (hdiff_nn ω) (Ne.symm hne)
        have hU_open : IsOpen {ω' | f ω / 2 < f ω'} := isOpen_lt continuous_const hdiff_cont
        have hU_pos : 0 < ((volume : Measure E).toSphere).real {ω' | f ω / 2 < f ω'} :=
          ENNReal.toReal_pos_iff.mpr
            ⟨hU_open.measure_pos _ ⟨ω, half_lt_self hpos⟩, measure_lt_top _ _⟩
        have hge_pos : (f ω / 2) * ((volume : Measure E).toSphere).real {ω' | f ω / 2 < f ω'} ≤
            ∫ ω', f ω' ∂(volume : Measure E).toSphere :=
          calc (f ω / 2) * ((volume : Measure E).toSphere).real {ω' | f ω / 2 < f ω'}
              = ∫ _ω' in {ω' | f ω / 2 < f ω'}, (f ω / 2) ∂(volume : Measure E).toSphere := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω' in {ω' | f ω / 2 < f ω'}, f ω' ∂(volume : Measure E).toSphere :=
                  setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
                    (hint_Q.sub hint_Θ).integrableOn hU_open.measurableSet fun _ h' ↦ le_of_lt h'
            _ ≤ ∫ ω', f ω' ∂(volume : Measure E).toSphere :=
                  setIntegral_le_integral (hint_Q.sub hint_Θ) (ae_of_all _ hdiff_nn)
        linarith [mul_pos (half_pos hpos) hU_pos]
      exact hstrictA.injOn (hΘ_mem ω) (hQ_mem ω) (sub_eq_zero.mp hval_zero).symm
    have hK₀_eq : K₀ = euclideanLens lam 0 e' r := by
      have h0_int₀ : (0 : E) ∈ interior K₀ :=
        interior_mono hball₀ (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (hinr₀ ▸ hr0)))
      have hL'_lens := isLambdaLens_euclideanLens hlam (hinr₀ ▸ hr0) (hinr₀ ▸ hr_le) 0 e'
      have h0_intL' : (0 : E) ∈ interior (euclideanLens lam 0 e' r) :=
        interior_mono (closedBall_subset_euclideanLens (hinr₀ ▸ hr_le) 0 e')
          (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (hinr₀ ▸ hr0)))
      refine (isStarBody_of_isCompact_convex hK₀.1 hK₀.2.1 h0_int₀).eq_of_radialFun_eq
        (isStarBody_of_isCompact_convex hL'_lens.1.1 hL'_lens.1.2.1 h0_intL') fun ω ↦ ?_
      rw [hΘ_eq ω, hΘ_eq_dist ω, hQ_eq, ← Metric.antipodalDist_def,
        radialFun_euclideanLens_zero hlam (hinr₀ ▸ hr0) (hinr₀ ▸ hr_le) e' ω]
    have hK_eq : K = euclideanLens lam o e' r := by
      have : K = (translateIso o) '' K₀ := by
        ext x
        simp only [K₀, mem_image, translateIso_apply]
        exact ⟨fun hx ↦ ⟨(-o) + x, ⟨x, hx, rfl⟩, add_neg_cancel_left o x⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ by
            have : y = x := by calc y = o + ((-o) + y) := by abel
              _ = x := hxy
            rwa [← this]⟩
      rw [this, hK₀_eq, euclideanLens_translate]
    rw [hK_eq]
    exact isLambdaLens_euclideanLens hlam (hinr₀ ▸ hr0) (hinr₀ ▸ hr_le) o e'
  · obtain ⟨o', hK_eq⟩ := (inradius_eq_one_div_iff_exists_closedBall hn hlam hK).mp hr_eq
    have hK_lens : IsLambdaLens lam K := hK_eq ▸ isLambdaLens_closedBall hlam o'
    have heq := (frontier_and_volume_eq_of_isLambdaLens_eq_inradius hn hlam hK_lens hL hinr).1
    exact ⟨heq.le, ⟨fun _ ↦ hK_lens, fun _ ↦ heq⟩⟩

/-- **Euclidean Reverse Inradius Inequality and Rigidity**: for $n \ge 2$, $\lambda > 0$, a
$\lambda$-convex body $K \subseteq \mathbb{R}^n$, and a $\lambda$-convex lens
$L \subseteq \mathbb{R}^n$ with
$(\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal} =
  (\mu_{\mathrm{HE}}^{n-1}(\partial L)).\mathrm{toReal}$, we have $r(L) \le r(K)$, with equality
$r(K) = r(L)$ if and only if $K$ is a $\lambda$-convex lens. -/
theorem euclidean_reverse_inradius {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L)
    (hperim : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal) :
    SpaceForm.inradius L ≤ SpaceForm.inradius K ∧
      (SpaceForm.inradius K = SpaceForm.inradius L ↔ IsLambdaLens lam K) := by
  have hrK0 := inradius_pos_of_isLambdaConvexBody (by omega) hK
  have hrK := inradius_le_one_div_of_isLambdaConvexBody hn hlam hK
  obtain ⟨hrL0, hrL, -, e, -⟩ := exists_euclideanLens_of_isLambdaLens (by omega) hlam hL
  let L_K := euclideanLens lam 0 e (SpaceForm.inradius K)
  have hLK_lens := isLambdaLens_euclideanLens hlam hrK0 hrK 0 e
  have hinr_LK : SpaceForm.inradius K = SpaceForm.inradius L_K :=
    (inradius_euclideanLens (by omega) hlam hrK0 hrK 0 e).symm
  have hle_LK := (euclidean_reverse_inradius_area_le hn hlam hK hLK_lens hinr_LK).1
  rw [hperim, euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL,
    euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hLK_lens, ← hinr_LK] at hle_LK
  have hstrict := strictMonoOn_cutoffArea_zero_pi_div_two hn hlam
  have hinr_le : SpaceForm.inradius L ≤ SpaceForm.inradius K :=
    (hstrict.le_iff_le ⟨hrL0, hrL⟩ ⟨hrK0, hrK⟩).mp hle_LK
  refine ⟨hinr_le, ⟨fun heq ↦ (euclidean_reverse_inradius_area_le hn hlam hK hL heq).2.mp hperim,
    fun hK_lens ↦ ?_⟩⟩
  rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hK_lens,
    euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL] at hperim
  exact hstrict.injOn ⟨hrK0, hrK⟩ ⟨hrL0, hrL⟩ hperim

/-- Every $\lambda$-convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$) has strictly positive
boundary Hausdorff measure $(\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal} > 0$. -/
theorem frontier_pos_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    0 < (μHE[n - 1] (frontier K)).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hr0, o, -, hball⟩ := exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
  let K₀ : Set E := (translateIso (-o)) '' K
  have hK₀ : IsLambdaConvexBody lam K₀ :=
    (isLambdaConvexBody_image_isometryEquiv (translateIso (-o))).mpr hK
  have hball₀ : closedBall (0 : E) (SpaceForm.inradius K) ⊆ K₀ := fun x hx ↦
    ⟨o + x, hball (by simpa [mem_closedBall, dist_eq_norm] using hx), by simp [translateIso_apply]⟩
  have h0_int : (0 : E) ∈ interior K₀ :=
    interior_mono hball₀ (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  have harea₀ : (μHE[n - 1] (frontier K₀)).toReal = (μHE[n - 1] (frontier K)).toReal := by
    rw [show frontier K₀ = (translateIso (-o)) '' frontier K from
      (isometryEquiv_image_frontier (translateIso (-o)) K).symm,
      (translateIso (-o)).isometry.euclideanHausdorffMeasure_image]
  rw [← harea₀, euclideanHausdorffMeasure_frontier_eq_integral_radial hn hK₀.1 hK₀.2.1 h0_int]
  have hlo : ∫ _ω : sphere (0 : E) 1, SpaceForm.inradius K ^ (n - 1) ∂(volume : Measure E).toSphere
      ≤ ∫ ω : sphere (0 : E) 1, radialFun K₀ (ω : E) ^ (n - 1) / radialCosAngle K₀ ω
        ∂(volume : Measure E).toSphere := by
    refine integral_mono (integrable_const _)
      (integrable_radial_surface_density hn hK₀.1 hK₀.2.1 h0_int) fun ω ↦ ?_
    have hρ_ge : SpaceForm.inradius K ≤ radialFun K₀ (ω : E) :=
      le_csSup (bddAbove_radialSet hK₀.1 (ne_zero_of_sphere ω)) ⟨hr0.le, hball₀ (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
          norm_eq_of_mem_sphere ω, mul_one])⟩
    exact (pow_le_pow_left₀ hr0.le hρ_ge (n - 1)).trans
      ((le_div_iff₀ (radialCosAngle_pos hK₀.1 h0_int ω)).mpr
        (mul_le_of_le_one_right (pow_nonneg (hr0.le.trans hρ_ge) _) (radialCosAngle_le_one K₀ ω)))
  rw [integral_const, smul_eq_mul] at hlo
  have huniv_pos : 0 < ((volume : Measure E).toSphere).real univ := by
    rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (by positivity)]
    positivity
  exact lt_of_lt_of_le (mul_pos huniv_pos (pow_pos hr0 _)) hlo

private lemma cutoffArea_zero_pi_div_two_le_of_three_le {n : ℕ} (hn : 3 ≤ n) {lam s : ℝ}
    (hlam : 0 < lam) (hs0 : 0 < s) (hs : s ≤ 1 / (2 * lam)) :
    SpaceForm.cutoffArea n 0 lam s (Real.pi / 2) ≤
      2 * TauCeti.roundSphereVolume (n - 2) * (Real.pi / 2) * (1 / lam) ^ (n - 1) *
        Real.sqrt (2 * lam * s) := by
  have hs_lt : s < 1 / lam := lt_of_le_of_lt hs (by
    rw [one_div_lt_one_div (by positivity) hlam]; linarith)
  have hstrict := areaDensity_zero_strictMono_theta (n := n) (by omega) hlam hs0 hs_lt
  have hcont : ContinuousOn (fun θ ↦ SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2))
      (Icc 0 (Real.pi / 2)) := by
    have hadm := admissibleRadius_zero hs0 hs_lt
    have hb : 0 < SpaceForm.radialB 0 lam s := by simpa [radialB_zero_eq] using hlam
    have htm := SpaceForm.thetaMax_of_radialB_nonneg hb.le
    exact ContinuousOn.mul (fun θ hθ ↦
      (SpaceForm.hasDerivAt_areaDensity_theta (by omega) hlam hadm hθ.1 (by rw [htm]; exact hθ.2)
        (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt)
      (Real.continuous_sin.pow _).continuousOn
  set a := 1 - lam * s
  have ha_sq : 1 - a ^ 2 ≤ 2 * lam * s := by dsimp only [a]; nlinarith [sq_nonneg (lam * s)]
  have ha_pos : 0 < 1 - a ^ 2 := by
    have h1 : lam * s < 1 := by
      have := mul_lt_mul_of_pos_left hs_lt hlam; rwa [mul_one_div_cancel hlam.ne'] at this
    dsimp only [a]; nlinarith [mul_pos hlam hs0]
  have h2ls_le1 : 2 * lam * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * lam)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hrt_le1 : Real.sqrt (1 - a ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (ha_sq.trans h2ls_le1)).trans_eq Real.sqrt_one
  have hpow_le : Real.sqrt (1 - a ^ 2) ^ (n - 2) ≤ Real.sqrt (2 * lam * s) :=
    (pow_le_of_le_one (Real.sqrt_nonneg _) hrt_le1 (by omega : n - 2 ≠ 0)).trans
      (Real.sqrt_le_sqrt ha_sq)
  have hval_top : SpaceForm.areaDensity n 0 lam s (Real.pi / 2) =
      (1 / lam) ^ (n - 1) * Real.sqrt (1 - a ^ 2) ^ (n - 2) := by
    rw [areaDensity_zero_eq, radialLen_zero_eq, cosPhi_zero_eq, Real.sin_pi_div_two,
      Real.cos_pi_div_two, one_pow, mul_one, mul_zero, sub_zero]
    set rt := Real.sqrt (1 - a ^ 2)
    have hrt_pos : 0 < rt := Real.sqrt_pos.mpr ha_pos
    have hrt_pow : rt ^ (n - 1) = rt ^ (n - 2) * rt := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    change (rt / lam) ^ (n - 1) / rt = (1 / lam) ^ (n - 1) * rt ^ (n - 2)
    rw [div_pow, hrt_pow, div_div, mul_comm (lam ^ (n - 1)) rt, ← div_div,
      mul_div_cancel_right₀ _ hrt_pos.ne', one_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [SpaceForm.cutoffArea_pi_div_two]
  have h1lam_nn : 0 ≤ (1 / lam) ^ (n - 1) := by positivity
  have hbound : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2) ≤
      (Real.pi / 2) * ((1 / lam) ^ (n - 1) * Real.sqrt (2 * lam * s)) := by
    calc ∫ θ in (0 : ℝ)..(Real.pi / 2), SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2)
        ≤ ∫ _θ in (0 : ℝ)..(Real.pi / 2), (1 / lam) ^ (n - 1) * Real.sqrt (2 * lam * s) :=
          intervalIntegral.integral_mono_on (by positivity)
            (hcont.intervalIntegrable_of_Icc (by positivity)) intervalIntegrable_const fun θ hθ ↦ by
              have hA_le := hstrict.monotoneOn hθ ⟨by positivity, le_rfl⟩ hθ.2
              rw [hval_top] at hA_le
              have hadm := admissibleRadius_zero hs0 hs_lt
              have hb : 0 < SpaceForm.radialB 0 lam s := by simpa [radialB_zero_eq] using hlam
              have htm := SpaceForm.thetaMax_of_radialB_nonneg hb.le
              have hℓ_nn : 0 ≤ SpaceForm.radialLen 0 lam s θ :=
                (SpaceForm.radialLen_pos hlam hadm hθ.1 (by rw [htm]; exact hθ.2)
                  (fun h ↦ absurd h hb.not_ge)).le
              have hp_pos := SpaceForm.cosPhi_pos hlam hadm hθ.1 (by rw [htm]; exact hθ.2)
              have hA_nn : 0 ≤ SpaceForm.areaDensity n 0 lam s θ := by
                rw [areaDensity_zero_eq]; exact div_nonneg (pow_nonneg hℓ_nn _) hp_pos.le
              have hsin_nn : 0 ≤ Real.sin θ :=
                Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
              have hsin_le1 : Real.sin θ ^ (n - 2) ≤ 1 := pow_le_one₀ hsin_nn (Real.sin_le_one θ)
              calc SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2)
                  ≤ SpaceForm.areaDensity n 0 lam s θ * 1 :=
                    mul_le_mul_of_nonneg_left hsin_le1 hA_nn
                _ = SpaceForm.areaDensity n 0 lam s θ := mul_one _
                _ ≤ (1 / lam) ^ (n - 1) * Real.sqrt (1 - a ^ 2) ^ (n - 2) := hA_le
                _ ≤ (1 / lam) ^ (n - 1) * Real.sqrt (2 * lam * s) :=
                  mul_le_mul_of_nonneg_left hpow_le h1lam_nn
      _ = (Real.pi / 2) * ((1 / lam) ^ (n - 1) * Real.sqrt (2 * lam * s)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hc_pos : 0 ≤ 2 * TauCeti.roundSphereVolume (n - 2) :=
    mul_nonneg zero_le_two (TauCeti.roundSphereVolume_pos (n - 2)).le
  calc 2 * TauCeti.roundSphereVolume (n - 2) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), SpaceForm.areaDensity n 0 lam s θ * Real.sin θ ^ (n - 2)
      ≤ 2 * TauCeti.roundSphereVolume (n - 2) *
          ((Real.pi / 2) * ((1 / lam) ^ (n - 1) * Real.sqrt (2 * lam * s))) :=
        mul_le_mul_of_nonneg_left hbound hc_pos
    _ = 2 * TauCeti.roundSphereVolume (n - 2) * (Real.pi / 2) * (1 / lam) ^ (n - 1) *
          Real.sqrt (2 * lam * s) := by ring

/-- Every Euclidean $\lambda$-convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$)
admits a $\lambda$-convex lens $L \subseteq \mathbb{R}^n$ with the same boundary surface area:
$(\mu_{\mathrm{HE}}^{n-1}(\partial L)).\mathrm{toReal} =
  (\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal}$. -/
theorem exists_isLambdaLens_same_perimeter {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    ∃ L : Set (EuclideanSpace ℝ (Fin n)),
      IsLambdaLens lam L ∧
        (μHE[n - 1] (frontier L)).toReal = (μHE[n - 1] (frontier K)).toReal := by
  set r := SpaceForm.inradius K
  have hr0 : 0 < r := inradius_pos_of_isLambdaConvexBody (by omega) hK
  have hr : r ≤ 1 / lam := inradius_le_one_div_of_isLambdaConvexBody hn hlam hK
  rcases hr.eq_or_lt with hr_eq | hr_lt
  · obtain ⟨o, rfl⟩ := (inradius_eq_one_div_iff_exists_closedBall hn hlam hK).mp hr_eq
    exact ⟨closedBall o (1 / lam), isLambdaLens_closedBall hlam o, rfl⟩
  · let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    let L_r := euclideanLens lam 0 e₀ r
    have hLr := isLambdaLens_euclideanLens hlam hr0 hr 0 e₀
    have hinr_Lr : SpaceForm.inradius K = SpaceForm.inradius L_r :=
      (inradius_euclideanLens (by omega) hlam hr0 hr 0 e₀).symm
    have hA_le_Lr := (euclidean_reverse_inradius_area_le hn hlam hK hLr hinr_Lr).1
    have hA_pos := frontier_pos_of_isLambdaConvexBody hn hK
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have hLr_mem := frontier_planar_isLambdaLens_mem_Ioc hlam hLr
      exact exists_planar_isLambdaLens_with_perimeter hlam ⟨hA_pos, hA_le_Lr.trans hLr_mem.2⟩
    · set A₀ := (μHE[n - 1] (frontier K)).toReal
      set C := 2 * TauCeti.roundSphereVolume (n - 2) * (Real.pi / 2) * (1 / lam) ^ (n - 1)
      have hC_pos : 0 < C := by
        dsimp only [C]; have := TauCeti.roundSphereVolume_pos (n - 2); positivity
      set s₁ := min r (min (1 / (2 * lam)) ((A₀ / C) ^ 2 / (2 * lam)))
      have hs₁_pos : 0 < s₁ := lt_min hr0 (lt_min (by positivity) (by positivity))
      have hs₁_le_r : s₁ ≤ r := min_le_left _ _
      have hs₁_le_half : s₁ ≤ 1 / (2 * lam) := (min_le_right _ _).trans (min_le_left _ _)
      have hs₁_le_A : 2 * lam * s₁ ≤ (A₀ / C) ^ 2 := by
        have h1 : s₁ ≤ (A₀ / C) ^ 2 / (2 * lam) := (min_le_right _ _).trans (min_le_right _ _)
        exact (le_div_iff₀' (by positivity)).mp h1
      have hlo : SpaceForm.cutoffArea n 0 lam s₁ (Real.pi / 2) ≤ A₀ := by
        calc SpaceForm.cutoffArea n 0 lam s₁ (Real.pi / 2)
            ≤ C * Real.sqrt (2 * lam * s₁) :=
              cutoffArea_zero_pi_div_two_le_of_three_le hn3 hlam hs₁_pos hs₁_le_half
          _ ≤ C * (A₀ / C) := mul_le_mul_of_nonneg_left
              ((Real.sqrt_le_sqrt hs₁_le_A).trans_eq (Real.sqrt_sq (by positivity))) hC_pos.le
          _ = A₀ := mul_div_cancel₀ A₀ hC_pos.ne'
      have hhi : A₀ ≤ SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) := by
        rwa [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hLr, ← hinr_Lr] at hA_le_Lr
      have hcont : ContinuousOn (fun s ↦ SpaceForm.cutoffArea n 0 lam s (Real.pi / 2))
          (Icc s₁ r) :=
        (SpaceForm.continuousOn_cutoffArea_pi_div_two hn hlam).mono fun s hs ↦
          ⟨admissibleRadius_zero (lt_of_lt_of_le hs₁_pos hs.1) (lt_of_le_of_lt hs.2 hr_lt),
            by simpa [radialB_zero_eq] using hlam⟩
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hs₁_le_r hcont ⟨hlo, hhi⟩
      have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hs₁_pos hr₀_mem.1
      have hr₀_le : r₀ ≤ 1 / lam := hr₀_mem.2.trans hr
      have hL₀ := isLambdaLens_euclideanLens hlam hr₀_pos hr₀_le 0 e₀
      refine ⟨euclideanLens lam 0 e₀ r₀, hL₀, ?_⟩
      dsimp only at hr₀_eq
      rw [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL₀,
        inradius_euclideanLens (by omega) hlam hr₀_pos hr₀_le 0 e₀, hr₀_eq]

/-- **Hausdorff Approximation by $\lambda$-Convex Polytopes**: for $n \ge 2$, $\lambda > 0$, and
any $\lambda$-convex body $K \subseteq \mathbb{R}^n$, there exists an antitone sequence
$(P_m)_{m \in \mathbb{N}}$ of $\lambda$-convex polytopes containing $K$ such that
$d_{\mathrm{H}}(P_m, K) \to 0$ as $m \to \infty$. -/
theorem exists_antitone_isLambdaPolytope_tendsto_hausdorffDist {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    ∃ P : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      Antitone P ∧
      (∀ m, K ⊆ P m) ∧
      (∀ m, IsLambdaPolytope lam (P m)) ∧
      Filter.Tendsto (fun m ↦ Metric.hausdorffDist (P m) K) Filter.atTop (nhds 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  have hglob := hK.isGloballyLambdaConvex hn hlam
  have hsInter := (isGloballyLambdaConvex_iff_eq_sInter hlam hK.1.isClosed hK.2.2.1).mp hglob
  let Z : Set E := {z : E | K ⊆ closedBall z R}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨hr_pos, o, -, hball⟩ := exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
    let e : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have h0_int : (0 : E) ∈ interior ((translateIso (-o)) '' K) := by
      rw [show (0 : E) = translateIso (-o) o by simp [translateIso_apply],
        ← isometryEquiv_image_interior]
      exact mem_image_of_mem _ (interior_mono hball
        (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hr_pos)))
    have hfr : (frontier ((translateIso (-o)) '' K)).Nonempty := by
      rw [← range_radialBoundaryMap (hK.1.image (translateIso (-o)).continuous)
        (hK.2.1.translate (-o)) h0_int]
      exact ⟨radialBoundaryMap _ ⟨e, mem_sphere_zero_iff_norm.mpr (by simp [e])⟩,
        mem_range_self _⟩
    rw [← isometryEquiv_image_frontier] at hfr
    obtain ⟨p, hp⟩ := hfr.of_image
    obtain ⟨z, -, hKz⟩ := hglob p hp
    exact ⟨z, hKz⟩
  have : Nonempty ↥Z := hZ_ne.to_subtype
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq (α := ↥Z)
  let z : ℕ → E := fun j ↦ (u j : E)
  let S : ℕ → Finset E := fun m ↦ (Finset.range (m + 1)).image z
  let P : ℕ → Set E := fun m ↦ ⋂ w ∈ S m, closedBall w R
  have hS_ne : ∀ m, (S m).Nonempty := fun m ↦ (Finset.nonempty_range_iff.mpr (by omega)).image z
  have hK_sub : ∀ m, K ⊆ P m := fun m x hx ↦ mem_iInter₂.mpr fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact (u j).property hx
  have hP_anti : Antitone P := fun m₁ m₂ hm x hx ↦ mem_iInter₂.mpr fun w hw ↦
    mem_iInter₂.mp hx w (by
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      exact Finset.mem_image_of_mem z (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega)))
  have hP_poly : ∀ m, IsLambdaPolytope lam (P m) := fun m ↦
    isLambdaPolytope_biInter_closedBall hlam (hS_ne m)
      (hK.2.2.1.mono (interior_mono (hK_sub m)))
  have hiInter : (⋂ m, P m) = K := by
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_iInter hK_sub)
    rw [hsInter]
    rintro B ⟨w, rfl, hwZ⟩
    refine mem_closedBall.mpr (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hu_dense ⟨w, hwZ⟩) ε hε
    have hxj : x ∈ P j := mem_iInter.mp hx j
    have hxz : dist x (z j) ≤ R := mem_closedBall.mp (mem_iInter₂.mp hxj (z j)
      (Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.lt_succ_self j))))
    have hwz : dist w (z j) < ε := hj
    calc dist x w ≤ dist x (z j) + dist (z j) w := dist_triangle x (z j) w
      _ = dist x (z j) + dist w (z j) := by rw [dist_comm (z j) w]
      _ < R + ε := add_lt_add_of_le_of_lt hxz hwz
  refine ⟨P, hP_anti, hK_sub, hP_poly, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let U : Set E := Metric.thickening (ε / 2) K
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hK_U : K ⊆ U := Metric.self_subset_thickening (half_pos hε) K
  have hex_N : ∃ N : ℕ, P N ⊆ U := by
    by_contra hnot; push Not at hnot
    have hne_seq : ∀ m, (P m ∩ Uᶜ).Nonempty := fun m ↦ Set.not_subset.mp (hnot m)
    have hanti_seq : Antitone (fun m ↦ P m ∩ Uᶜ) := fun m₁ m₂ hm ↦
      inter_subset_inter_left _ (hP_anti hm)
    have hcpt0 : IsCompact (P 0 ∩ Uᶜ) := (hP_poly 0).1.1.inter_right hU_open.isClosed_compl
    have hcl_seq : ∀ m, IsClosed (P m ∩ Uᶜ) := fun m ↦
      (hP_poly m).1.1.isClosed.inter hU_open.isClosed_compl
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ P m ∩ Uᶜ) (fun m ↦ hanti_seq (Nat.le_succ m)) hne_seq hcpt0 hcl_seq
    have hyP : y ∈ ⋂ m, P m := mem_iInter.mpr fun m ↦ (mem_iInter.mp hy m).1
    have hyUc : y ∈ Uᶜ := (mem_iInter.mp hy 0).2
    exact hyUc (hK_U (hiInter ▸ hyP))
  obtain ⟨N, hPN⟩ := hex_N
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hle : Metric.hausdorffDist (P m) K ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
      (fun x hx ↦ by
        obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp (hPN (hP_anti hm hx))
        exact ⟨y, hyK, hxy.le⟩)
      (fun y hy ↦ ⟨y, hK_sub m hy, by simp [(half_pos hε).le]⟩)
  linarith

/-- Strict-separation witness on `EuclideanSpace ℝ (Fin 2)`: the closed disk of radius $1 / 2$ is
a $1$-convex body that is not a $1$-convex lens, and admits a perimeter-matched $1$-convex lens of
strictly smaller inradius. -/
theorem isLambdaConvexBody_not_isLambdaLens_witness :
    let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
    IsLambdaConvexBody 1 K ∧ ¬ IsLambdaLens 1 K ∧
      ∃ L : Set (EuclideanSpace ℝ (Fin 2)),
        IsLambdaLens 1 L ∧
        (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal ∧
        SpaceForm.inradius L < SpaceForm.inradius K := by
  let E := EuclideanSpace ℝ (Fin 2)
  set K : Set E := Metric.closedBall 0 (1 / 2)
  have hK_body : IsLambdaConvexBody 1 K := by
    have hglob : IsGloballyLambdaConvex 1 K := fun p hp ↦ by
      have hp_norm : ‖p‖ = 1 / 2 := by
        rw [frontier_closedBall (0 : E) (by norm_num), mem_sphere_zero_iff_norm] at hp; exact hp
      refine ⟨-p, ?_, fun x hx ↦ ?_⟩
      · rw [mem_sphere, dist_eq_norm, sub_neg_eq_add, show p + p = (2 : ℝ) • p by module,
          norm_smul, Real.norm_of_nonneg two_pos.le, hp_norm]; norm_num
      · have hx_norm : ‖x‖ ≤ 1 / 2 := by simpa [K, mem_closedBall_zero_iff] using hx
        rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        exact (norm_add_le x p).trans (by linarith)
    exact ⟨isCompact_closedBall 0 (1 / 2), convex_closedBall 0 (1 / 2),
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (by norm_num))⟩,
      hglob.isLocallyLambdaConvex isClosed_closedBall⟩
  have h2K : (2 : ℝ) • K = Metric.closedBall 0 1 := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
    simp [K, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hinr_K : SpaceForm.inradius K = 1 / 2 := by
    have h1 := inradius_smul_pos two_pos K
    have hball1 : IsLambdaConvexBody 1 (Metric.closedBall (0 : E) 1) := by
      have h := (isLambdaLens_closedBall zero_lt_one (0 : E)).1
      rwa [div_self one_ne_zero] at h
    have h2 : SpaceForm.inradius (Metric.closedBall (0 : E) 1) = 1 := by
      have h := (inradius_eq_one_div_iff_exists_closedBall (n := 2) le_rfl zero_lt_one hball1).mpr
        ⟨0, by simp⟩
      simpa using h
    rw [h2K, h2] at h1; linarith
  have hperim_K : (μHE[1] (frontier K)).toReal = Real.pi := by
    have h := euclideanHausdorffMeasure_frontier_closedBall_fin_two (R := 1 / 2) (by norm_num)
    linarith
  have hnot_lens : ¬ IsLambdaLens 1 K := fun hKl ↦ by
    have h := frontier_planar_isLambdaLens_eq zero_lt_one hKl
    rw [hinr_K, hperim_K] at h
    have hcos : (1 - 1 * (1 / 2) : ℝ) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h
    linarith [Real.pi_pos]
  obtain ⟨L, hL, hLP⟩ := exists_isLambdaLens_same_perimeter (n := 2) le_rfl zero_lt_one hK_body
  obtain ⟨hle, hiff⟩ := euclidean_reverse_inradius (n := 2) le_rfl zero_lt_one hK_body hL hLP.symm
  exact ⟨hK_body, hnot_lens, L, hL, hLP.symm,
    lt_of_le_of_ne hle fun heq ↦ hnot_lens (hiff.mp heq.symm)⟩

end ReverseInradiusAndApprox

end Convex

end
