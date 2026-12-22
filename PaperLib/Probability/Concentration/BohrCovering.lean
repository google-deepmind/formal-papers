module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.ArakInequality.Progressions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.Matrix.SpectralSparsification
import PaperLib.NumberTheory.DiophantineApproximation.EllipsoidCounting
import PaperLib.Probability.Concentration.BohrSeparatedNet
import PaperLib.Probability.Concentration.BohrSublattice
import PaperLib.Probability.Concentration.BohrTerminalCovering
import PaperLib.Probability.Concentration.CovarianceEllipsoid

/-!
# Deterministic Bohr-Set Covering by Convex Progressions

Establishes the deterministic Fourier-analytic covering lemma underlying Arak's convex generalized
arithmetic progression (CGAP) bound unconditionally under standard Lean axioms, combining the
rank-zero and half-separated net bounds of `BohrSeparatedNet`, the $L^2$-covariance ellipsoid
estimates of `CovarianceEllipsoid`, the Babai ellipsoid lattice-point bound of
`EllipsoidCounting`, the rational hyperplane descent and CGAP embedding of `BohrSublattice`, and
the quadratic-form sparsification of `SpectralSparsification`.

## Main definitions

None (all definitions are imported from `Progressions`, `CovarianceEllipsoid`, `BohrSublattice`,
and `EllipsoidCounting`).

## Main results

* `PaperLib.ProbabilityTheory.leb_le_of_not_subset_CGAP`:
  Deterministic Bohr-set CGAP structural lemma bounding `volume.real A` when the cosine
  level set `X_η` is not contained in `closedNhbd K 1` for any `K` with `IsCGAP r m K`.

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 26 (1981), 219–239.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Submodule
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Ellipsoid Volume, Schur Complement, Cross-Polytope, and Logarithm Helpers -/

section EllipsoidAndPolytope

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev qForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) : ℝ :=
  v.ofLp ⬝ᵥ Matrix.mulVec M v.ofLp

private abbrev td (x : ℝ) : ℝ := _root_.ProbabilityTheory.torusDist x

private abbrev roundSpan {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) : Submodule ℤ (Euc d) :=
  Submodule.span ℤ (Set.range fun u : B ↦ WithLp.toLp 2 (fun j ↦ (roundingVec z u.val j : ℝ)))

private abbrev unitBallVol (n : ℕ) : ℝ := volume.real (ConvexBody.euclideanUnitBall n : Set (Euc n))

private abbrev wVec {d : ℕ} (q : ℝ → Fin d → ℚ) (z : Fin d → ℝ) (y : ℝ) : Euc (d + 1) :=
  WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q y j : ℝ) * z j) (fun j ↦ (q y j : ℝ)))

private abbrev torusSqAvg (A : Set ℝ) (y : ℝ) : ℝ := (volume.real A)⁻¹ * ∫ u in A, td (u * y) ^ 2

private abbrev cgapUncov (Y : Finset ℝ) (r m : ℕ) : Prop :=
  ∀ K : Set ℝ, _root_.ProbabilityTheory.IsCGAP r m K →
    ¬ ((Y : Set ℝ) ⊆ _root_.ProbabilityTheory.closedNhbd K (1 / 2))

private lemma r_nn (r : ℕ) : (0 : ℝ) ≤ r := Nat.cast_nonneg r

private lemma r1_ge1 (r : ℕ) : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [r_nn r]

private lemma ne_top_Icc {S : Set ℝ} (hS : S ⊆ Set.Icc (-1 : ℝ) 1) : volume S ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono hS) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

private lemma vol_union_le {X Y Z : Set ℝ} (hsub : X ⊆ Y ∪ Z) (hY : volume Y ≠ ⊤)
    (hZ : volume Z ≠ ⊤) : volume.real X ≤ volume.real Y + volume.real Z :=
  (measureReal_mono hsub (measure_union_lt_top hY.lt_top hZ.lt_top).ne).trans
    (measureReal_union_le Y Z)

private lemma vol_sdiff_triangle {A B C D : Set ℝ} (hA : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hB : B ⊆ A) (hC : C ⊆ A) :
    volume.real (B \ D) ≤ volume.real (B \ C) + volume.real (C \ D) :=
  vol_union_le (fun x hu ↦ by by_cases hc : x ∈ C <;> [exact Or.inr ⟨hc, hu.2⟩; exact Or.inl ⟨hu.1,
    hc⟩])
    (ne_top_Icc (Set.sdiff_subset.trans hB |>.trans hA))
    (ne_top_Icc (Set.sdiff_subset.trans hC |>.trans hA))

private lemma integrableOn_torusDist_mul_sq (y : ℝ) {S : Set ℝ} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun u ↦ td (u * y) ^ 2) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
  refine (integrable_const (1 / 4 : ℝ)).mono' ((_root_.ProbabilityTheory.continuous_torusDist.comp
    (continuous_id.mul continuous_const)).measurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [_root_.ProbabilityTheory.torusDist_le_half (u * y),
    _root_.ProbabilityTheory.torusDist_nonneg (u * y)]

private lemma finsupp_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (xf : Fin n →₀ ℝ) :
    (xf.sum fun i xi ↦ xf.sum fun j xj ↦ star xi * M i j * xj) =
      (xf : Fin n → ℝ) ⬝ᵥ Matrix.mulVec M xf := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by change xf i * M i j * xf j = xf i * (M i j * xf j); ring


private lemma sq_div_log_monoOn : MonotoneOn (fun x : ℝ ↦ x ^ 2 / Real.log x) (Set.Ici 2) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
    (ContinuousOn.div (continuous_pow 2).continuousOn
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [Set.mem_Ici.mp hx]))
      fun x hx ↦ ne_of_gt (Real.log_pos (by linarith [Set.mem_Ici.mp hx])))
    (DifferentiableOn.div (differentiable_pow 2).differentiableOn
      (fun x hx ↦ (Real.differentiableAt_log (by
        rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx])).differentiableWithinAt)
      fun x hx ↦ ne_of_gt (Real.log_pos (by
        rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx]))) fun x hx ↦ by
    rw [interior_Ici] at hx; have hx_gt : 2 < x := hx
    have hlog_gt : 1 / 2 < Real.log x := by
      have hexp : Real.exp (1 / 2) < 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos _) (hexp.trans hx_gt)
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2 / Real.log t)
        ((2 * x * Real.log x - x ^ 2 * x⁻¹) / (Real.log x) ^ 2) x :=
      ((hasDerivAt_pow 2 x).div (Real.hasDerivAt_log (by linarith))
        (Real.log_pos (by linarith)).ne').congr_deriv (by simp [pow_one])
    rw [hderiv.deriv]; refine div_nonneg ?_ (sq_nonneg _)
    rw [show x ^ 2 * x⁻¹ = x by field_simp [show x ≠ 0 by linarith]]
    nlinarith [mul_lt_mul_of_pos_right (by linarith : 1 < 2 * Real.log x) (by linarith : 0 < x)]

private lemma smallM_sq_le_log {M : ℕ} (hM : 2 ≤ M) {M₀ : ℝ} (hM_le : (M : ℝ) ≤ M₀) :
    (M : ℝ) ^ 2 ≤ (M₀ ^ 2 / Real.log M₀) * Real.log M :=
  (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < M)))).mp
    (sq_div_log_monoOn (Set.mem_Ici.mpr (by exact_mod_cast hM))
      (Set.mem_Ici.mpr ((by exact_mod_cast hM : (2 : ℝ) ≤ M).trans hM_le)) hM_le)

private lemma nat_add_one_pow_four_le (r : ℕ) : ((r : ℝ) + 1) ^ 4 ≤ 8 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r _ =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      calc (((r + 1 : ℕ) : ℝ) + 1) ^ 4 = ((r : ℝ) + 2) ^ 4 := by push_cast; ring
        _ ≤ ((3 / 2 : ℝ) * ((r : ℝ) + 1)) ^ 4 := by gcongr; linarith
        _ = (81 / 16 : ℝ) * ((r : ℝ) + 1) ^ 4 := by ring
        _ ≤ 8 * 8 ^ (r + 1) := by gcongr; norm_num
        _ = 8 ^ (r + 1 + 1) := by ring

end EllipsoidAndPolytope

/-! ### 2. Thresholds, Greedy Extraction, and Rational Hyperplanes -/

section ThresholdsAndInit

private def covConst : ℝ := Classical.choose leb_le_of_robustFullRank_covariance

private abbrev targetRhs (r m : ℕ) (η : ℝ) : ℝ :=
  (10 ^ 8 * covConst ^ 2) ^ (r + 1) * (Real.sqrt η / (m : ℝ) + ((r : ℝ) +
    1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2))

private lemma le_targetRhs_of_sqrt {r m : ℕ} {η μ : ℝ} (hη : 0 ≤ η)
    (h : μ ≤ (10 ^ 8 * covConst ^ 2) ^ (r + 1) * (Real.sqrt η / (m : ℝ))) : μ ≤ targetRhs r m η :=
  h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma le_targetRhs_of_pow {r m : ℕ} {η μ : ℝ}
    (h : μ ≤ (10 ^ 8 * covConst ^ 2) ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) +
      1) / 2))) :
    μ ≤ targetRhs r m η :=
  h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

private lemma covConst_spec : 1 ≤ covConst ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ Set.Icc (-1 : ℝ) 1 →
      0 < volume.real B → ∀ (z : Fin d → ℝ) {ϑ : ℝ}, 0 < ϑ → ϑ < volume.real B →
      IsRobustFullRank B z ϑ → ∀ {η₁ : ℝ}, 0 < η₁ →
      (∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η₁) →
      let Λ := roundSpan B z; let M_cov := covMatrix B z
      (M_cov.PosDef ∧ M_cov.det ≤ η₁ ^ d) ∧
      unitBallVol (d + 1) / Real.sqrt M_cov.det ≤
        covConst ^ (d +
          1) / (ZLattice.covolume Λ volume * volume.real B) * (volume.real B / ϑ) ^ (((d : ℝ) +
            1) / 2) ∧
      volume.real B ≤ covConst ^ (d + 1) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
        (volume.real B / ϑ) ^ (((d : ℝ) +
          1) / 2) * (η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume) :=
  Classical.choose_spec leb_le_of_robustFullRank_covariance

private def theta (r k : ℕ) : ℝ :=
  (1 / (1000 * ((r : ℝ) + 1) ^ 2)) * (1 + ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1))

private def thetaTilde (r k : ℕ) : ℝ := (theta r k + theta r (k + 1)) / 2

private abbrev byProp (B_curr A : Set ℝ) (r d d_init : ℕ) (z : Fin d → ℝ)
    (q : ℝ → Fin d → ℚ) (B_y : ℝ → Set ℝ) (y : ℝ) : Prop :=
  MeasurableSet (B_y y) ∧ B_y y ⊆ B_curr ∧
    volume.real (B_curr \ B_y y) ≤ theta r (d_init + 1) * volume.real A ∧
    ∀ u ∈ B_y y, (round (u * y) : ℝ) = ∑ j : Fin d, (q y j : ℝ) * (roundingVec z u j : ℝ)

private lemma theta_ge (r k : ℕ) (hk : k ≤ r + 1) : 1 / (1000 * ((r : ℝ) + 1) ^ 2) ≤ theta r k := by
  have hk' : (k : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hk
  have : 0 ≤ ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
  simpa [theta] using mul_le_mul_of_nonneg_left (by linarith : 1 ≤
    1 + ((r : ℝ) + 1 - k) / ((r : ℝ) + 1))
    (by positivity : 0 ≤ 1 / (1000 * ((r : ℝ) + 1) ^ 2))

private lemma theta_le (r k : ℕ) : theta r k ≤ 2 / (1000 * ((r : ℝ) + 1) ^ 2) := by
  have hle : ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  calc theta r k ≤ (1 / (1000 * ((r : ℝ) + 1) ^ 2)) * 2 := by dsimp [theta]; gcongr; linarith
    _ = 2 / (1000 * ((r : ℝ) + 1) ^ 2) := by ring

private lemma theta_succ_lt (r k : ℕ) : theta r (k + 1) < theta r k :=
  mul_lt_mul_of_pos_left (by
    have : ((r : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) / ((r : ℝ) + 1) < ((r : ℝ) + 1 - (k : ℝ)) / ((r : ℝ) +
      1) := by
      gcongr; linarith
    linarith) (by positivity)

private lemma thetaTilde_lt (r k : ℕ) : thetaTilde r k < theta r k := by
  dsimp only [thetaTilde]; linarith [theta_succ_lt r k]

private lemma thetaTilde_ge (r k : ℕ) (hk : k ≤ r) : 1 / (1000 * ((r : ℝ) + 1) ^ 2) ≤
    thetaTilde r k := by
  dsimp only [thetaTilde]; linarith [theta_ge r k (by omega), theta_ge r (k + 1) (by omega)]

private lemma thetaTilde_pos (r k : ℕ) (hk : k ≤ r) : 0 < thetaTilde r k :=
    lt_of_lt_of_le (by positivity) (thetaTilde_ge r k hk)

private lemma thetaTilde_le (r k : ℕ) : thetaTilde r k ≤ 2 / (1000 * ((r : ℝ) + 1) ^ 2) := by
  dsimp only [thetaTilde]; linarith [theta_le r k, theta_le r (k + 1)]

private lemma exists_greedy_robustFullRank (r : ℕ) {A : Set ℝ} (_hA_pos : 0 < volume.real A)
    (Y : Finset ℝ) :
    ∃ (d_init : ℕ) (_hd : d_init ≤ r + 1) (z : Fin d_init → ℝ), (∀ i : Fin d_init, z i ∈ Y) ∧
      IsRobustFullRank A z (theta r d_init * volume.real A) ∧
      (d_init ≤ r → ∀ y ∈ Y, ¬ IsRobustFullRank A (Fin.snoc z y) (theta r (d_init +
        1) * volume.real A)) := by
  classical
  let S : Set ℕ :=
    {d | d ≤ r + 1 ∧ ∃ z : Fin d →
      ℝ, (∀ i, z i ∈ Y) ∧ IsRobustFullRank A z (theta r d * volume.real A)}
  have h0 : 0 ∈ S := ⟨Nat.zero_le _, Fin.elim0, fun i ↦ Fin.elim0 i, fun H hH ↦
    absurd (eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _) hH⟩
  have hbdd : BddAbove S := ⟨r + 1, fun _ hd ↦ hd.1⟩
  obtain ⟨hd_le, z, hzY, hz_full⟩ := Nat.sSup_mem ⟨0, h0⟩ hbdd
  refine ⟨sSup S, hd_le, z, hzY, hz_full, fun hd_r y hy hfull ↦ ?_⟩
  have hle := le_csSup hbdd ⟨by omega, Fin.snoc z y, fun i ↦
    Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hzY j) i, hfull⟩; omega

private lemma init_hyperplane_eqs {r d_init : ℕ} (hd : d_init ≤ r) {A : Set ℝ}
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume.real A) (z : Fin d_init → ℝ)
    (hz_full : IsRobustFullRank A z (theta r d_init * volume.real A)) {Y : Finset ℝ}
    (hmax : ∀ y ∈ Y, ¬ IsRobustFullRank A (Fin.snoc z y) (theta r (d_init + 1) * volume.real A)) :
    ∃ (q : ℝ → Fin d_init → ℚ) (B_y : ℝ →
      Set ℝ), ∀ y ∈ Y, byProp A A r d_init d_init z q B_y y := by
  classical
  have hex_y : ∀ y : ℝ, y ∈ Y → ∃ (q : Fin d_init → ℚ) (B_y : Set ℝ), MeasurableSet B_y ∧ B_y ⊆ A ∧
      volume.real (A \ B_y) ≤ theta r (d_init + 1) * volume.real A ∧
      ∀ u ∈ B_y, (round (u * y) : ℝ) = ∑ j : Fin d_init, (q j : ℝ) * (roundingVec z u j : ℝ) := by
    intro y hy
    obtain ⟨H, hH_ne, hH_vol⟩ : ∃ H : Submodule ℝ (Euc (d_init + 1)), H ≠ ⊤ ∧
        volume.real {u ∈ A | WithLp.toLp 2 (fun j ↦ (roundingVec (Fin.snoc z y) u j : ℝ)) ∉ H} ≤
          theta r (d_init + 1) * volume.real A := by by_contra! h; exact hmax y hy fun H hH ↦ h H hH
    let E : Set ℝ := {u ∈ A | WithLp.toLp 2 (fun j ↦ (roundingVec (Fin.snoc z y) u j : ℝ)) ∉ H}
    have hmap_meas : Measurable (fun u : ℝ ↦
        WithLp.toLp 2 (fun j ↦ (roundingVec (Fin.snoc z y) u j : ℝ))) := by
      have hcont : Continuous (fun s : Fin (d_init + 1) → ℤ ↦ WithLp.toLp 2 (fun j ↦ (s j : ℝ))) :=
        (EuclideanSpace.equiv (Fin (d_init + 1)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_of_discreteTopology)
      exact hcont.measurable.comp (measurable_roundingVec (Fin.snoc z y))
    have hE_meas : MeasurableSet E :=
      hA_meas.inter (H.isClosed_of_finiteDimensional.measurableSet.preimage hmap_meas).compl
    have hmem : ∀ u ∈ A \ E,
      WithLp.toLp 2 (Fin.snoc (fun j ↦ (roundingVec z u j : ℝ)) (round (u * y) : ℝ)) ∈ H := by
      intro u ⟨huA, huE⟩
      have huH : WithLp.toLp 2 (fun j ↦ (roundingVec (Fin.snoc z y) u j : ℝ)) ∈ H := by
        by_contra h; exact huE ⟨huA, h⟩
      rwa [show Fin.snoc (fun j ↦ (roundingVec z u j : ℝ)) (round (u * y) : ℝ) =
        fun j ↦ (roundingVec (Fin.snoc z y) u j : ℝ) from by
        ext j; exact Fin.lastCases (by simp [roundingVec_apply])
          (fun k ↦ by simp [roundingVec_apply]) j]
    have hθ_pos := lt_of_lt_of_le (by positivity) (theta_ge r (d_init + 1) (by omega))
    obtain ⟨q, hq⟩ := exists_rat_dotProduct_eq_roundingVec hA_meas hE_meas (fun _ h ↦ h.1) z
      (mul_nonneg hθ_pos.le hA_pos.le) (mul_lt_mul_of_pos_right (theta_succ_lt r d_init) hA_pos)
      hz_full hH_vol y H hH_ne hmem
    refine ⟨q, A \ E, hA_meas.diff hE_meas, Set.sdiff_subset, ?_, hq⟩
    rwa [show A \ (A \ E) =
      E from by ext u; exact ⟨fun ⟨_, hu⟩ ↦ by by_contra h; exact hu ⟨‹_›, h⟩, fun hu ↦ ⟨hu.1,
        fun h ↦ h.2 hu⟩⟩]
  let q : ℝ → Fin d_init → ℚ := fun y ↦ if hy : y ∈ Y then Classical.choose (hex_y y hy) else 0
  let B_y : ℝ → Set ℝ :=
    fun y ↦ if hy : y ∈ Y then Classical.choose (Classical.choose_spec (hex_y y hy)) else ∅
  refine ⟨q, B_y, fun y hy ↦ ?_⟩; dsimp only [byProp]
  rw [show q y = Classical.choose (hex_y y hy) from (by dsimp [q]; split_ifs; rfl),
    show B_y y = Classical.choose (Classical.choose_spec (hex_y y hy)) from
      (by dsimp [B_y]; split_ifs; rfl)]
  exact Classical.choose_spec (Classical.choose_spec (hex_y y hy))

end ThresholdsAndInit


private lemma avg_roundingErrVec_sq_le {A B : Set ℝ} (_hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) (hB_sub : B ⊆ A)
    (hB_vol : (3 / 4 : ℝ) * volume.real A ≤ volume.real B) {η : ℝ} (_hη_pos : 0 < η) {d : ℕ}
    (z : Fin d → ℝ) (hz_avg : ∀ j : Fin d, torusSqAvg A (z j) ≤ η / 8) (j : Fin d) :
    (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η / 4 := by
  have hint_eq : (fun u : ℝ ↦ (roundingErrVec z u j) ^ 2) = fun u ↦ td (u * z j) ^ 2 :=
    funext fun u ↦ by
      rw [roundingErrVec_apply, roundingVec_apply, td, _root_.ProbabilityTheory.torusDist_def,
        sq_abs]
  rw [hint_eq]
  have hint_mono := setIntegral_mono_set (integrableOn_torusDist_mul_sq (z j) (ne_top_Icc hA_sub))
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall fun _ hu ↦ hB_sub hu)
  have hint_A_le : ∫ u in A, td (u * z j) ^ 2 ≤ volume.real A * (η / 8) := by
    have h := mul_le_mul_of_nonneg_left (hz_avg j) hA_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at h
  have _hB_pos : 0 < volume.real B := by linarith
  calc (volume.real B)⁻¹ * ∫ u in B, td (u * z j) ^ 2
      ≤ ((3 / 4 : ℝ) * volume.real A)⁻¹ * (volume.real A * (η / 8)) := by
        gcongr; exact hint_mono.trans hint_A_le
    _ = η / 6 := by field_simp [hA_pos.ne']; ring
    _ ≤ η / 4 := by linarith

/-! ### 4. Outer Rank Descent, Inner Sublattice Refinement, and Main Theorem -/

section DescentAndMain

private lemma covMatrix_posSemidef {d : ℕ} {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (z : Fin d → ℝ) : (covMatrix B z).PosSemidef :=
  ⟨covMatrix_isSymm B z, fun xf ↦ by
    rw [finsupp_quad_eq, dotProduct_covMatrix_mulVec hB_sub]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)⟩

private lemma case_a_covol_bound_gen {r m d : ℕ} (hd_pos : 1 ≤ d) (hdr : d ≤ r + 1)
    {η η₁ ϑ : ℝ} (hη_pos : 0 < η) (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ η)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A)
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ A) (hB_vol : (3 / 4 : ℝ) * volume.real A ≤
      volume.real B)
    (hϑ_ge : (1 / (1000 * ((r : ℝ) + 1) ^ 2)) * volume.real A ≤ ϑ) (hϑ_lt : ϑ < volume.real B)
    (z : Fin d → ℝ) (hfull : IsRobustFullRank B z ϑ)
    (hη₁ : ∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η₁)
    (hD_ge : η ^ (-(((r : ℝ) + 1 - (d : ℝ)) / 2)) ≤ ZLattice.covolume (roundSpan B z) volume) :
    volume.real A ≤ targetRhs r m η := by
  have hC_cov := covConst_spec.1; set μ : ℝ := volume.real A; set C₀ : ℝ := 10 ^ 8 * covConst ^ 2
  have hB_le_μ : volume.real B ≤ μ := measureReal_mono hB_sub (ne_top_Icc hA_sub)
  have hB_pos : 0 < volume.real B := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by positivity) hϑ_ge
  obtain ⟨_, _, hvol_le⟩ := covConst_spec.2 hd_pos hB_meas (hB_sub.trans hA_sub) hB_pos z
    hϑ_pos hϑ_lt hfull hη₁_pos hη₁
  let Λ := roundSpan B z
  have hD_pos : 0 < ZLattice.covolume Λ volume := lt_of_lt_of_le (by positivity) hD_ge
  have hratio : (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) ≤
      (1000 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) ^ (d + 1) := by
    have hr1 : volume.real B / ϑ ≤ 1000 * ((r : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ hϑ_pos]; calc volume.real B ≤ μ := hB_le_μ
        _ = 1000 * ((r : ℝ) + 1) ^ 2 * ((1 / (1000 * ((r : ℝ) + 1) ^ 2)) * μ) := by
            have hne : 1000 * ((r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ 1000 * ((r : ℝ) + 1) ^ 2 * ϑ := by gcongr
    have h1000 : (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (1000 : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast (1000 : ℝ) (r + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (d : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hdr
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
    calc (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2)
        ≤ (1000 * ((r : ℝ) + 1) ^ 2) ^ (((d : ℝ) + 1) / 2) :=
          Real.rpow_le_rpow (by positivity) hr1 (by positivity)
      _ = (1000 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (d + 1) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((r : ℝ) + 1) 2,
            ← Real.rpow_mul (by positivity), show (2 : ℕ) * (((d : ℝ) + 1) / 2) =
              ((d + 1 : ℕ) : ℝ) by
              push_cast; ring, Real.rpow_natCast]
      _ ≤ (1000 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) ^ (d + 1) := by gcongr
  have hη_term : η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume ≤ η ^ (((r : ℝ) + 1) / 2) := by
    have h1 : η₁ ^ ((d : ℝ) / 2) ≤ η ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hη₁_pos.le hη₁_le (by positivity)
    have h2 : (ZLattice.covolume Λ volume)⁻¹ ≤ η ^ (((r : ℝ) + 1 - (d : ℝ)) / 2) := by
      have hinv := inv_anti₀ (by positivity) hD_ge; rwa [← Real.rpow_neg hη_pos.le, neg_neg] at hinv
    calc η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume
        = η₁ ^ ((d : ℝ) / 2) * (ZLattice.covolume Λ volume)⁻¹ := div_eq_mul_inv _ _
      _ ≤ η ^ ((d : ℝ) / 2) * η ^ (((r : ℝ) + 1 - (d : ℝ)) / 2) :=
          mul_le_mul h1 h2 (inv_nonneg.mpr hD_pos.le) (by positivity)
      _ = η ^ (((r : ℝ) + 1) / 2) := by rw [← Real.rpow_add hη_pos]; congr 1; ring
  have hr_exp : ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) * ((r : ℝ) + 1) ^ (d + 1) ≤
      4 ^ (r + 1) * 8 ^ (r + 1) * ((r : ℝ) + 1) ^ (2 * r) := by
    have hdd : (d : ℝ) + 1 ≤ 2 * ((r : ℝ) + 1) := by
      have : (d : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hdr
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have h1 : ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) ≤
      (2 * ((r : ℝ) + 1)) ^ (((r : ℝ) + 2) / 2 + 1) := by
      have hdr' : (d : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hdr
      exact (Real.rpow_le_rpow (by positivity) hdd (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith))
    have h2 : ((r : ℝ) + 1) ^ (d + 1) ≤ ((r : ℝ) + 1) ^ (r + 2) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by omega)
    have h2pow : (2 : ℝ) ^ (((r : ℝ) + 2) / 2 + 1) ≤ 4 ^ (r + 1) := by
      rw [show (4 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (2 * (r + 1)) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul], ← Real.rpow_natCast (2 : ℝ) (2 * (r + 1))]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    have hpow_r : ((r : ℝ) + 1) ^ (((r : ℝ) + 2) / 2 + 1) * ((r : ℝ) + 1) ^ (r + 2) ≤
        ((r : ℝ) + 1) ^ (2 * r + 4) := by
      rw [← Real.rpow_natCast ((r : ℝ) + 1) (r + 2), ← Real.rpow_natCast ((r : ℝ) + 1) (2 * r + 4),
        ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [r_nn r]) (by push_cast; linarith)
    calc ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) * ((r : ℝ) + 1) ^ (d + 1)
        ≤ (2 * ((r : ℝ) + 1)) ^ (((r : ℝ) + 2) / 2 + 1) * ((r : ℝ) + 1) ^ (r + 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((r : ℝ) + 2) / 2 + 1) *
            (((r : ℝ) + 1) ^ (((r : ℝ) + 2) / 2 + 1) * ((r : ℝ) + 1) ^ (r + 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ 4 ^ (r + 1) * ((r : ℝ) + 1) ^ (2 * r + 4) :=
          mul_le_mul h2pow hpow_r (by positivity) (by positivity)
      _ = 4 ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) * ((r : ℝ) + 1) ^ 4) := by rw [pow_add]; ring
      _ ≤ 4 ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) * 8 ^ (r + 1)) := by
          gcongr; exact nat_add_one_pow_four_le r
      _ = 4 ^ (r + 1) * 8 ^ (r + 1) * ((r : ℝ) + 1) ^ (2 * r) := by ring
  have h2 : (2 : ℝ) ≤ 2 ^ (r + 1) := le_self_pow₀ one_le_two (by omega)
  have hC : covConst ^ (d + 1) ≤ (covConst ^ 2) ^ (r + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hC_cov (by omega)
  have hconst : 2 * covConst ^ (d + 1) * (1000 : ℝ) ^ (r + 1) * 4 ^ (r + 1) * 8 ^ (r + 1) ≤
    C₀ ^ (r + 1) :=
    calc 2 * covConst ^ (d + 1) * (1000 : ℝ) ^ (r + 1) * 4 ^ (r + 1) * 8 ^ (r + 1)
        ≤ 2 ^ (r + 1) * (covConst ^ 2) ^ (r + 1) * (1000 : ℝ) ^ (r + 1) * 4 ^ (r + 1) * 8 ^ (r +
          1) := by gcongr
      _ = (64000 * covConst ^ 2) ^ (r + 1) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ C₀ ^ (r + 1) := by gcongr; nlinarith [sq_nonneg covConst]
  have hμ_le : μ ≤ C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2)) :=
    calc μ ≤ 2 * volume.real B := by linarith
      _ ≤ 2 * (covConst ^ (d + 1) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
            (volume.real B / ϑ) ^ (((d : ℝ) +
              1) / 2) * (η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume)) :=
          mul_le_mul_of_nonneg_left hvol_le (by positivity)
      _ ≤ 2 * (covConst ^ (d + 1) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
            ((1000 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) ^ (d + 1)) * η ^ (((r : ℝ) + 1) / 2)) := by gcongr
      _ = 2 * covConst ^ (d + 1) * (1000 : ℝ) ^ (r + 1) *
            (((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) * ((r : ℝ) + 1) ^ (d + 1)) * η ^ (((r : ℝ) +
              1) / 2) := by ring
      _ ≤ 2 * covConst ^ (d + 1) * (1000 : ℝ) ^ (r + 1) *
            (4 ^ (r + 1) * 8 ^ (r + 1) * ((r : ℝ) + 1) ^ (2 * r)) * η ^ (((r : ℝ) + 1) / 2) := by
              gcongr
      _ = (2 * covConst ^ (d + 1) * (1000 : ℝ) ^ (r + 1) * 4 ^ (r + 1) * 8 ^ (r + 1)) *
            (((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2)) := by ring
      _ ≤ _ := by gcongr
  exact le_targetRhs_of_pow hμ_le

private lemma integrable_linear_roundingErr_sq {d : ℕ} {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1) (hB_fin : volume B ≠ ⊤) (z : Fin d → ℝ) (w : Euc (d + 1)) :
    IntegrableOn (fun u : ℝ ↦ (w.ofLp ⬝ᵥ Fin.cons (α :=
      fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2) B volume := by
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  let C_w : ℝ := |w.ofLp 0| + ∑ j : Fin d, |w.ofLp j.succ|
  refine (integrable_const (C_w ^ 2)).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · simp_rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact ((measurable_const.mul measurable_id).add (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_roundingErrVec_coord z j))).pow_const 2
  · filter_upwards [ae_restrict_mem hB_meas] with u hu; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbound : |w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)| ≤ C_w := by
      rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
      change |w.ofLp 0 * u + ∑ i : Fin d, w.ofLp i.succ * roundingErrVec z u i| ≤ C_w
      refine (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hB_sub hu)))
        ((Finset.abs_sum_le_sum_abs (f :=
          fun j : Fin d ↦ w.ofLp j.succ * roundingErrVec z u j) Finset.univ).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
              ((abs_roundingErrVec_le_half z u j).trans (by norm_num)))))
    exact (sq_abs (w.ofLp ⬝ᵥ Fin.cons (α :=
      fun _ ↦ ℝ) u (roundingErrVec z u))).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hbound 2

private lemma covMatrix_subset_le {d : ℕ} {A B_star B_s : Set ℝ} {η : ℝ}
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) (hA_fin : volume A ≠ ⊤)
    (hBstar_meas : MeasurableSet B_star) (hBstar_A : B_star ⊆ A) (hBs_sub : B_s ⊆ B_star)
    (hBs_lb : (3 / 4 : ℝ) * volume.real A ≤ volume.real B_s) (hBs_pos : 0 < volume.real B_s)
    (hBstar_fin : volume B_star ≠ ⊤) (z : Fin d → ℝ) (w : Euc (d + 1))
    (hQ_star : qForm (covMatrix B_star z) w ≤ (9 / 4 : ℝ) * ((d : ℝ) + 1) * η) :
    qForm (covMatrix B_s z) w ≤ 3 * ((d : ℝ) + 1) * η := by
  have hmono := setIntegral_mono_set (integrable_linear_roundingErr_sq hBstar_meas (hBstar_A.trans
    hA_sub) hBstar_fin z w)
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall fun _ hu ↦ hBs_sub hu)
  have hBstar_le : volume.real B_star ≤ volume.real A := measureReal_mono hBstar_A hA_fin
  have hBstar_pos : 0 < volume.real B_star :=
    lt_of_lt_of_le hBs_pos (measureReal_mono hBs_sub hBstar_fin)
  rw [qForm, dotProduct_covMatrix_mulVec (hBs_sub.trans (hBstar_A.trans hA_sub))]
  rw [qForm, dotProduct_covMatrix_mulVec (hBstar_A.trans hA_sub)] at hQ_star
  have hint_le : ∫ u in B_star, (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 ≤
      volume.real B_star * ((9 / 4 : ℝ) * ((d : ℝ) + 1) * η) := by
    have h := mul_le_mul_of_nonneg_left hQ_star hBstar_pos.le; rwa [← mul_assoc,
      mul_inv_cancel₀ hBstar_pos.ne', one_mul] at h
  have hη_nn : 0 ≤ η := by
    have hnn := mul_nonneg (inv_nonneg.mpr hBstar_pos.le) (integral_nonneg (μ :=
      volume.restrict B_star)
      fun u ↦ sq_nonneg (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)))
    nlinarith [hQ_star, show (0 : ℝ) < (d : ℝ) + 1 by positivity]
  calc (volume.real B_s)⁻¹ * ∫ u in B_s, (w.ofLp ⬝ᵥ Fin.cons (α :=
      fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2
      ≤ ((3 / 4 : ℝ) * volume.real A)⁻¹ * (volume.real A * ((9 / 4 : ℝ) * ((d : ℝ) + 1) * η)) := by
        gcongr; exact hmono.trans (hint_le.trans (mul_le_mul_of_nonneg_right hBstar_le (by
          positivity)))
    _ = 3 * ((d : ℝ) + 1) * η := by field_simp [hA_pos.ne']; ring

private lemma smallM_loss_step {d r M : ℕ} (hM_pos : (0 : ℝ) < M) {η μ : ℝ} (hη_pos : 0 < η)
    {A B_s : Set ℝ} (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_fin : volume A ≠ ⊤)
    (hA_pos : 0 < μ) (hA_eq : μ = volume.real A) (hBs_meas : MeasurableSet B_s)
    (hBs_sub_A : B_s ⊆ A) (hBs_fin : volume B_s ≠ ⊤) (hBs_pos : 0 < volume.real B_s)
    (z : Fin d → ℝ) (y : ℝ) (q_y : Fin d → ℚ) (hy_avg : torusSqAvg A y ≤ η / 8)
    (hQ_s_y : qForm (covMatrix B_s z) (WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q_y j : ℝ) * z j)
      (fun j ↦ (q_y j : ℝ)))) ≤ 3 * ((d : ℝ) + 1) * η)
    (hM_td : ∀ u : Euc d, u ∈ roundSpan B_s z → (¬ ∃ k : ℤ, (∑ j : Fin d, (q_y j : ℝ) * u j) = k) →
      (1 : ℝ) / M ≤ td (∑ j : Fin d, (q_y j : ℝ) * u j)) (hdr : d ≤ r) :
    let B_next : Set ℝ :=
      {u ∈ B_s | ∃ k : ℤ, (∑ j : Fin d, (q_y j : ℝ) * (roundingVec z u j : ℝ)) = k}
    MeasurableSet B_next ∧
      volume.real (B_s \ B_next) ≤ 7 * ((r : ℝ) + 1) * η * (M : ℝ) ^ 2 * μ := by
  intro B_next; let f : ℝ → ℝ := fun u ↦ ∑ j : Fin d, (q_y j : ℝ) * (roundingVec z u j : ℝ)
  have hf_meas : Measurable f := Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_pi_apply j).comp (measurable_roundingVec z)))
  have hBnext_meas : MeasurableSet B_next :=
    hBs_meas.inter (show MeasurableSet {u : ℝ | ∃ k : ℤ, f u = k} from by
    rw [show {u : ℝ | ∃ k : ℤ, f u = k} = ⋃ k : ℤ, f ⁻¹' {(k : ℝ)} from by ext u; simp [eq_comm]]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_singleton (k : ℝ)).preimage hf_meas)
  refine ⟨hBnext_meas, ?_⟩
  let w : Euc (d + 1) :=
    WithLp.toLp 2 (Fin.cons (y - ∑ j : Fin d, (q_y j : ℝ) * z j) (fun j ↦ (q_y j : ℝ)))
  have hdiff_fin : volume (B_s \ B_next) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hBs_fin.lt_top).ne
  have hi_td : ∀ S : Set ℝ, volume S ≠ ⊤ → IntegrableOn (fun u : ℝ ↦ td (f u) ^ 2) S volume :=
    fun S hS ↦ by
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
    refine (integrable_const (1 / 4 : ℝ)).mono'
      ((_root_.ProbabilityTheory.continuous_torusDist.measurable.comp
      hf_meas).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; have := _root_.ProbabilityTheory.torusDist_le_half (f u)
    have := _root_.ProbabilityTheory.torusDist_nonneg (f u); nlinarith
  have hmarkov : (1 / (M : ℝ) ^ 2) * volume.real (B_s \ B_next) ≤
    ∫ u in B_s \ B_next, td (f u) ^ 2 := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const hdiff_fin) (hi_td _ hdiff_fin)
      (hBs_meas.diff hBnext_meas) fun u hu ↦ ?_
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (by positivity)
      (hM_td _ (Submodule.subset_span ⟨⟨u, hu.1⟩, rfl⟩) (fun h ↦ hu.2 ⟨hu.1, h⟩)) 2
  have hi1 := (integrableOn_torusDist_mul_sq y hBs_fin).const_mul 2
  have hi2 := (integrable_linear_roundingErr_sq hBs_meas (hBs_sub_A.trans hA_sub) hBs_fin z
    w).const_mul 2
  have hint_td_Bs : ∫ u in B_s, td (f u) ^ 2 ≤ (2 * ∫ u in B_s, td (u * y) ^ 2) +
      (2 * ∫ u in B_s, (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2) := by
    have hsplit : ∫ u in B_s, ((2 * td (u * y) ^ 2) +
          (2 * (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2)) =
        (2 * ∫ u in B_s, td (u * y) ^ 2) +
          (2 * ∫ u in B_s, (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2) := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    refine (setIntegral_mono_on (hi_td B_s hBs_fin)
      (hi1.add hi2) hBs_meas fun u _ ↦ ?_).trans_eq hsplit
    have heq_u : f u = u * y - (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) := by
      rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
      change f u = u * y - (w.ofLp 0 * u + ∑ i : Fin d, w.ofLp i.succ * roundingErrVec z u i)
      simp_rw [roundingErrVec_apply]
      have hsum : ∑ j : Fin d, (q_y j : ℝ) * (u * z j - (roundingVec z u j : ℝ)) =
          u * ∑ j : Fin d, (q_y j : ℝ) * z j - f u := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change f u = u * y - ((y - ∑ j : Fin d, (q_y j : ℝ) * z j) * u +
        ∑ i : Fin d, (q_y i : ℝ) * (u * z i - (roundingVec z u i : ℝ))); rw [hsum]; ring
    rw [heq_u]
    have htri := (_root_.ProbabilityTheory.torusDist_sub_le (u * y)
      (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u))).trans
      (add_le_add (le_refl _) (_root_.ProbabilityTheory.torusDist_le_abs _))
    have hsq := pow_le_pow_left₀ (_root_.ProbabilityTheory.torusDist_nonneg _) htri 2
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (td (u * y) -
      |w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)|), sq_abs
      (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u))]
  have hint_uy : ∫ u in B_s, td (u * y) ^ 2 ≤ μ * (η / 8) := by
    have h1 := setIntegral_mono_set (integrableOn_torusDist_mul_sq y hA_fin)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hu ↦ hBs_sub_A hu)
    dsimp only [torusSqAvg] at hy_avg; have h2 := mul_le_mul_of_nonneg_left hy_avg hA_pos.le
    rw [← hA_eq, ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at h2; exact h1.trans h2
  have hint_err : ∫ u in B_s, (w.ofLp ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 ≤
      volume.real B_s * (3 * ((d : ℝ) + 1) * η) := by
    dsimp only [qForm] at hQ_s_y
    rw [dotProduct_covMatrix_mulVec (hBs_sub_A.trans hA_sub)] at hQ_s_y
    have h := mul_le_mul_of_nonneg_left hQ_s_y hBs_pos.le; rwa [← mul_assoc,
      mul_inv_cancel₀ hBs_pos.ne', one_mul] at h
  have hmono_diff := setIntegral_mono_set (hi_td B_s hBs_fin) (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun _ (hu : _ ∈ B_s \ B_next) ↦ hu.1)
  have hBs_le_μ : volume.real B_s ≤ μ := hA_eq ▸ measureReal_mono hBs_sub_A hA_fin
  have h_rhs : 2 * (μ * (η / 8)) + 2 * (volume.real B_s * (3 * ((d : ℝ) + 1) * η)) ≤
    7 * ((r : ℝ) + 1) * η * μ := by
    have hdr' : (d : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : d + 1 ≤ r + 1)
    have h1 : 2 * (μ * (η / 8)) ≤ 1 * ((r : ℝ) + 1) * η * μ := by
      calc 2 * (μ * (η / 8)) = (1 / 4) * (η * μ) := by ring
        _ ≤ ((r : ℝ) + 1) * (η * μ) :=
          mul_le_mul_of_nonneg_right (by linarith [r1_ge1 r]) (mul_nonneg hη_pos.le hA_pos.le)
        _ = 1 * ((r : ℝ) + 1) * η * μ := by ring
    have h2 : 2 * (volume.real B_s * (3 * ((d : ℝ) + 1) * η)) ≤ 6 * ((r : ℝ) + 1) * η * μ :=
      calc 2 * (volume.real B_s * (3 * ((d : ℝ) + 1) * η))
          ≤ 2 * (μ * (3 * ((r : ℝ) + 1) * η)) := by gcongr
        _ = 6 * ((r : ℝ) + 1) * η * μ := by ring
    linarith
  have htot := hmarkov.trans (hmono_diff.trans (hint_td_Bs.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hint_uy (by norm_num))
    (mul_le_mul_of_nonneg_left hint_err (by norm_num))).trans h_rhs)))
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  calc volume.real (B_s \ B_next) =
    (M : ℝ) ^ 2 * ((1 / (M : ℝ) ^ 2) * volume.real (B_s \ B_next)) := by field_simp [hM2_pos.ne']
    _ ≤ (M : ℝ) ^ 2 * (7 * ((r : ℝ) + 1) * η * μ) := by gcongr
    _ = 7 * ((r : ℝ) + 1) * η * (M : ℝ) ^ 2 * μ := by ring

private lemma sublattice_fuel_covol_step {d r M fuel' : ℕ} (hM_ge2 : 2 ≤ M) {c μ η : ℝ}
    (_hc : 0 ≤ c) (hA_pos : 0 < μ) (hdr : d ≤ r) {B_s B_next : Set ℝ} {z : Fin d → ℝ}
    (L' : Submodule ℤ (Euc d)) [DiscreteTopology L'] [IsZLattice ℝ L']
    (hfull_s : IsRobustFullRank B_s z (thetaTilde r d * μ))
      (hfull_n : IsRobustFullRank B_next z (thetaTilde r d * μ))
    (hΛn_le_L' : roundSpan B_next z ≤ L') (hc_le : c ≤
      (M : ℝ) * ZLattice.covolume (roundSpan B_s z) volume)
    (hcov_L' : (M : ℝ) * ZLattice.covolume (roundSpan B_s z) volume ≤ ZLattice.covolume L' volume)
    (hfuel_s : Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) +
      1 - Nat.floor (ZLattice.covolume (roundSpan B_s z) volume) ≤ fuel' + 1) :
    c ≤ ZLattice.covolume (roundSpan B_next z) volume ∧
    Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) +
      1 - Nat.floor (ZLattice.covolume (roundSpan B_next z) volume) ≤ fuel' := by
  let Λ_s := roundSpan B_s z; let Λ_n := roundSpan B_next z
  have hϑ_nn := (mul_pos (thetaTilde_pos r d hdr) hA_pos).le
  have hΛs_disc := discreteTopology_span_roundingVec B_s z; have hΛs_lat :=
    isZLattice_span_roundingVec hϑ_nn hfull_s
  have hΛn_disc := discreteTopology_span_roundingVec B_next z; have hΛn_lat :=
    isZLattice_span_roundingVec hϑ_nn hfull_n
  have hDs_ge1 : 1 ≤ ZLattice.covolume Λ_s volume := one_le_covolume_span_roundingVec hϑ_nn hfull_s
  have hDs_pos : 0 < ZLattice.covolume Λ_s volume := ZLattice.covolume_pos Λ_s volume
  have hL'_le_n : ZLattice.covolume L' volume ≤ ZLattice.covolume Λ_n volume := by
    have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' Λ_n L' hΛn_le_L'
    have hne : (Λ_n.toAddSubgroup.relIndex L'.toAddSubgroup : ℝ) ≠ 0 := by
      rw [← hdiv]
      exact (div_pos (ZLattice.covolume_pos Λ_n volume) (ZLattice.covolume_pos L' volume)).ne'
    have hge1 : (1 : ℝ) ≤ (Λ_n.toAddSubgroup.relIndex L'.toAddSubgroup : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne)
    have hq := (div_eq_iff (ZLattice.covolume_pos L' volume).ne').mp hdiv
    nlinarith [ZLattice.covolume_pos L' volume]
  have h2 : (2 : ℝ) * ZLattice.covolume Λ_s volume ≤ (M : ℝ) * ZLattice.covolume Λ_s volume := by
    gcongr; exact_mod_cast hM_ge2
  have hcov_L'' : (M : ℝ) * ZLattice.covolume Λ_s volume ≤ ZLattice.covolume L' volume := by
    convert hcov_L'
  have hfl : Nat.floor (ZLattice.covolume Λ_s volume) + 1 ≤
    Nat.floor (ZLattice.covolume Λ_n volume) :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le hDs_pos.le, hDs_ge1, hcov_L'', hL'_le_n])
  exact ⟨hc_le.trans (hcov_L'.trans hL'_le_n), by
    have : ∀ a b c : ℕ, a + 1 - b ≤ fuel' + 1 → b + 1 ≤ c → a + 1 - c ≤ fuel' :=
      fun _ _ _ h1 h2 ↦ by omega
    exact this _ _ _ hfuel_s (by convert hfl)⟩

private lemma inner_dual_terminal_step
    {r m d : ℕ} (hr_pos : 1 ≤ r) (hm : 1 ≤ m) (hd_pos : 1 ≤ d) (hdr : d ≤ r)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (10 ^ 10 * ((r : ℝ) + 1) ^ 4))
    {A B_star B_s : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A) (hA_fin : volume A ≠ ⊤)
    (hBstar_meas : MeasurableSet B_star) (hBstar_A : B_star ⊆ A) (hBstar_fin : volume B_star ≠ ⊤)
    (hBs_meas : MeasurableSet B_s) (hBs_sub : B_s ⊆ B_star)
    (hBs_lb : (3 / 4 : ℝ) * volume.real A ≤ volume.real B_s) (hBs_pos : 0 < volume.real B_s)
    {Y : Finset ℝ} (hY_avg : ∀ y ∈ Y, torusSqAvg A y ≤ η / 8) (hY_ncov : cgapUncov Y r m)
    (z : Fin d → ℝ) (hz_Y : ∀ i : Fin d, z i ∈ Y)
    (hfull_s : IsRobustFullRank B_s z (thetaTilde r d * volume.real A))
    (hη₁ : ∀ j : Fin d, (volume.real B_s)⁻¹ * ∫ u in B_s, (roundingErrVec z u j) ^ 2 ≤ η / 4)
    (q : ℝ → Fin d → ℚ)
    (hdual_all : ∀ y ∈ Y, WithLp.toLp 2 (fun j ↦ (q y j : ℝ)) ∈ ZLattice.dual (roundSpan B_s z))
    (hQ_star : ∀ y ∈ Y, qForm (covMatrix B_star z) (wVec q z y) ≤ (9 / 4 : ℝ) * ((d : ℝ) + 1) * η) :
    volume.real A ≤ targetRhs r m η := by
  set μ : ℝ := volume.real A
  have hϑ_pos : 0 < thetaTilde r d * μ := mul_pos (thetaTilde_pos r d hdr) hA_pos
  have hϑ_lt : thetaTilde r d * μ < volume.real B_s := by
    have h1 : thetaTilde r d ≤ 2 / 1000 :=
      (thetaTilde_le r d).trans (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (by nlinarith [r_nn r]))
    nlinarith
  obtain ⟨⟨hM_posDef, _⟩, hω_le, _⟩ := covConst_spec.2 hd_pos hBs_meas
    ((hBs_sub.trans hBstar_A).trans hA_sub) hBs_pos z hϑ_pos hϑ_lt hfull_s
    (by positivity : (0 : ℝ) < η / 4) hη₁
  exact leb_le_of_dualLattice_covering covConst_spec.1 (by norm_num : (200 : ℝ) ≤ 10 ^ 10)
    hr_pos hm hd_pos hdr hη_pos hη_le hA_meas hA_sub hA_pos hBs_meas (hBs_sub.trans hBstar_A)
    hBs_lb hY_avg hY_ncov z hz_Y
    (mul_le_mul_of_nonneg_right (thetaTilde_ge r d hdr) hA_pos.le)
    (mul_le_mul_of_nonneg_right (thetaTilde_le r d) hA_pos.le)
    hfull_s hM_posDef hω_le q hdual_all fun y hy ↦
    covMatrix_subset_le hA_sub hA_pos hA_fin hBstar_meas hBstar_A hBs_sub hBs_lb hBs_pos
      hBstar_fin z _ (hQ_star y hy)

private lemma inner_sublattice_loop
    {r m d d_init : ℕ} (hd_pos : 1 ≤ d) (hdr : d ≤ r) (hdi_r : d_init ≤ r) (hm : 1 ≤ m)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (10 ^ 10 * ((r : ℝ) + 1) ^ 4))
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
      (hA_pos : 0 < volume.real A)
    {Y : Finset ℝ} (hY_avg : ∀ y ∈ Y, torusSqAvg A y ≤ η / 8) (hY_ncov : cgapUncov Y r m)
    {B_curr : Set ℝ} (hBcurr_sub : B_curr ⊆ A) (z : Fin d → ℝ) (hz_Y : ∀ i : Fin d, z i ∈ Y)
    (q : ℝ → Fin d → ℚ) (B_y : ℝ → Set ℝ) (hBy : ∀ y ∈ Y, byProp B_curr A r d d_init z q B_y y)
    {B_star : Set ℝ} (hBstar_meas : MeasurableSet B_star) (hBstar_sub : B_star ⊆ B_curr)
    (hBstar_lb : (3 / 4 + 8 * ((r : ℝ) + 1) * theta r (d_init + 1) +
      63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) * volume.real A ≤ volume.real B_star)
    (hQ_star : ∀ y ∈ Y, qForm (covMatrix B_star z) (wVec q z y) ≤ (9 / 4 : ℝ) * ((d : ℝ) + 1) * η) :
    volume.real A ≤ targetRhs r m η ∨
    (∃ B_drop : Set ℝ, MeasurableSet B_drop ∧ B_drop ⊆ B_star ∧
      ¬ IsRobustFullRank B_drop z (thetaTilde r d * volume.real A) ∧
      volume.real (B_star \ B_drop) ≤ (8 * ((r : ℝ) + 1) * theta r (d_init + 1) +
        63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) * volume.real A) := by
  classical
  set μ : ℝ := volume.real A; have hr_pos : 1 ≤ r := by omega
  have hBstar_A : B_star ⊆ A := hBstar_sub.trans hBcurr_sub
  have hA_fin := ne_top_Icc hA_sub
  have hBstar_fin := ne_top_Icc (hBstar_A.trans hA_sub)
  have h_exit_loss : ∀ (B' : Set ℝ) (nL' : ℕ) (S_sq' : ℝ), nL' ≤ 8 * (r + 1) →
      S_sq' ≤ 9 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ) →
      volume.real (B_star \ B') ≤
        ((nL' : ℝ) * theta r (d_init + 1) + 7 * ((r : ℝ) + 1) * η * S_sq') * μ →
      volume.real (B_star \ B') ≤ (8 * ((r : ℝ) + 1) * theta r (d_init + 1) +
        63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) * μ := fun B' nL' S_sq' hnL' hS' hloss' ↦ by
    have hnL_r : (nL' : ℝ) ≤ 8 * ((r : ℝ) + 1) := by exact_mod_cast hnL'
    have hθ_nn : 0 ≤ theta r (d_init + 1) :=
      le_trans (by positivity) (theta_ge r (d_init + 1) (by omega))
    have h1 : 7 * ((r : ℝ) + 1) * η * S_sq' ≤ 63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ) :=
      calc 7 * ((r : ℝ) + 1) * η * S_sq' ≤
        7 * ((r : ℝ) + 1) * η * (9 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ)) := by gcongr
        _ = 63 * ((r : ℝ) + 1) ^ 2 * (η * η ^ (-1 / 8 : ℝ)) := by ring
        _ = 63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ) := by
            rw [show η * η ^ (-1 / 8 : ℝ) = η ^ (7 / 8 : ℝ) from by
              nth_rw 1 [← Real.rpow_one η]; rw [← Real.rpow_add hη_pos]; congr 1; ring]
    exact hloss'.trans (mul_le_mul_of_nonneg_right (add_le_add (by gcongr) h1) hA_pos.le)
  have hM₀_ge2 : (2 : ℝ) ≤ η ^ (-1 / 16 : ℝ) := by
    have hη_inv : (2 : ℝ) ^ (16 : ℕ) ≤ η⁻¹ := by
      have h1 : η ≤ (10 ^ 10 : ℝ)⁻¹ := (one_div (10 ^ 10 : ℝ)) ▸ hη_le.trans
        (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))))
      linarith [show (2 : ℝ) ^ (16 : ℕ) ≤ 10 ^ 10 by norm_num,
        show (10 ^ 10 : ℝ) ≤ η⁻¹ from by rw [← inv_inv (10 ^ 10 : ℝ)]; exact inv_anti₀ hη_pos h1]
    calc (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 16, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (η⁻¹) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hη_inv (by norm_num)
      _ = η ^ (-1 / 16 : ℝ) := by
        rw [← Real.rpow_neg_one η, ← Real.rpow_mul hη_pos.le]; congr 1; norm_num
  have hM₀_gt1 : 1 < η ^ (-1 / 16 : ℝ) := lt_of_lt_of_le one_lt_two hM₀_ge2
  have hM₀_sq : (η ^ (-1 / 16 : ℝ)) ^ 2 = η ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (η ^ (-1 / 16 : ℝ)) 2, ← Real.rpow_mul hη_pos.le]; congr 1; ring
  let rec go (fuel : ℕ) (B_s : Set ℝ) (hBs_meas : MeasurableSet B_s) (hBs_sub : B_s ⊆ B_star)
      (nL : ℕ) (S_sq P_small : ℝ) (hP_ge1 : 1 ≤ P_small) (hnL_le : nL ≤ 8 * (r + 1))
      (hS_sq_cap : S_sq ≤ 9 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ))
      (hBs_loss : volume.real (B_star \ B_s) ≤
        ((nL : ℝ) * theta r (d_init + 1) + 7 * ((r : ℝ) + 1) * η * S_sq) * μ)
      (h_cov_lb : IsRobustFullRank B_s z (thetaTilde r d * μ) →
        (η ^ (-1 / 16 : ℝ)) ^ nL * P_small ≤ ZLattice.covolume (roundSpan B_s z) volume)
      (hS_sq_le : S_sq ≤
        ((η ^ (-1 / 16 : ℝ)) ^ 2 / Real.log (η ^ (-1 / 16 : ℝ))) * Real.log P_small)
      (h_fuel : IsRobustFullRank B_s z (thetaTilde r d * μ) →
        Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) +
          1 - Nat.floor (ZLattice.covolume (roundSpan B_s z) volume) ≤ fuel) :
      μ ≤ targetRhs r m η ∨ (∃ B_drop : Set ℝ, MeasurableSet B_drop ∧ B_drop ⊆ B_star ∧
        ¬ IsRobustFullRank B_drop z (thetaTilde r d * μ) ∧
        volume.real (B_star \ B_drop) ≤
          (8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
            1) ^ 2 * η ^ (7 / 8 : ℝ)) * μ) := by
    by_cases hfull_s : IsRobustFullRank B_s z (thetaTilde r d * μ)
    swap; · exact Or.inr ⟨B_s, hBs_meas, hBs_sub, hfull_s,
      h_exit_loss B_s nL S_sq hnL_le hS_sq_cap hBs_loss⟩
    have hBs_fin := ne_top_Icc (hBs_sub.trans (hBstar_A.trans hA_sub))
    have hBs_lb : (3 / 4 : ℝ) * μ ≤ volume.real B_s := by
      have h1 := vol_union_le
        (fun u hu ↦ if hu' : u ∈ B_s then Or.inr hu' else Or.inl ⟨hu, hu'⟩ :
          B_star ⊆ (B_star \ B_s) ∪ B_s)
        (ne_top_Icc (Set.sdiff_subset.trans (hBstar_A.trans hA_sub))) hBs_fin
      linarith [hBstar_lb, h_exit_loss B_s nL S_sq hnL_le hS_sq_cap hBs_loss]
    have hBs_pos : 0 < volume.real B_s := by linarith
    have hη₁ : ∀ j : Fin d, (volume.real B_s)⁻¹ * ∫ u in B_s, (roundingErrVec z u j) ^ 2 ≤ η / 4 :=
      avg_roundingErrVec_sq_le hA_meas hA_sub hA_pos (hBs_sub.trans hBstar_A) hBs_lb hη_pos z (fun
        j ↦ hY_avg (z j) (hz_Y j))
    let Λ_s := roundSpan B_s z; have hΛs_disc := discreteTopology_span_roundingVec B_s z
    have hΛs_lat := isZLattice_span_roundingVec (mul_pos (thetaTilde_pos r d hdr) hA_pos).le hfull_s
    have hDs_pos : 0 < ZLattice.covolume Λ_s volume := ZLattice.covolume_pos Λ_s volume
    by_cases hDa : η ^ (-(((r : ℝ) + 1 - (d : ℝ)) / 2)) ≤ ZLattice.covolume Λ_s volume
    · have hϑ_lt : thetaTilde r d * μ < volume.real B_s := by
        have h1 : thetaTilde r d ≤ 2 / 1000 :=
          (thetaTilde_le r d).trans (div_le_div_of_nonneg_left (by norm_num)
          (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) r])); nlinarith
      exact Or.inl (case_a_covol_bound_gen hd_pos (by omega) hη_pos (by positivity) (by linarith)
        hA_sub
        hA_pos hBs_meas (hBs_sub.trans hBstar_A) hBs_lb (mul_le_mul_of_nonneg_right (thetaTilde_ge
          r d hdr) hA_pos.le)
        hϑ_lt z hfull_s hη₁ hDa)
    · push Not at hDa
      have hD_lt_max : ZLattice.covolume Λ_s volume < η ^ (-(((r : ℝ) + 1) / 2)) :=
        hDa.trans_le (Real.rpow_le_rpow_of_exponent_ge hη_pos (by
          have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          exact hη_le.trans (div_le_one_of_le₀ (by nlinarith) (by positivity)))
            (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith))
      have hnL_lt : nL < 8 * (r + 1) := by
        have h1 : (η ^ (-1 / 16 : ℝ)) ^ nL ≤ ZLattice.covolume Λ_s volume :=
          (le_mul_of_one_le_right (pow_nonneg (by positivity) nL) hP_ge1).trans (h_cov_lb hfull_s)
        have h2 : (η ^ (-1 / 16 : ℝ)) ^ (8 * (r + 1)) = η ^ (-(((r : ℝ) + 1) / 2)) := by
          rw [← Real.rpow_natCast (η ^ (-1 / 16 : ℝ)) (8 * (r +
            1)), ← Real.rpow_mul hη_pos.le]; congr 1; push_cast; ring
        exact (pow_lt_pow_iff_right₀ hM₀_gt1).mp (h2 ▸ h1.trans_lt hD_lt_max)
      have hP_lt_max : P_small < η ^ (-(((r : ℝ) + 1) / 2)) :=
        ((le_mul_of_one_le_left (zero_le_one.trans hP_ge1)
          (one_le_pow₀ hM₀_gt1.le)).trans (h_cov_lb hfull_s)).trans_lt hD_lt_max
      have hS_sq_tight : S_sq ≤ 8 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ) := by
        have hlog_pos : 0 < Real.log (η ^ (-1 / 16 : ℝ)) := Real.log_pos hM₀_gt1
        have hlog_P : Real.log P_small ≤ Real.log (η ^ (-(((r : ℝ) + 1) / 2))) :=
          Real.log_le_log (by positivity) hP_lt_max.le
        have hlog_ratio : Real.log (η ^ (-(((r : ℝ) + 1) / 2))) / Real.log (η ^ (-1 / 16 : ℝ)) =
          8 * ((r : ℝ) + 1) := by
          rw [Real.log_rpow hη_pos, Real.log_rpow hη_pos]
          have hlogη_ne : Real.log η ≠ 0 := (Real.log_neg hη_pos (by
            have hr1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := one_le_pow₀ (r1_ge1 r)
            exact hη_le.trans_lt (div_lt_one (by positivity) |>.mpr (by nlinarith)))).ne
          field_simp [hlogη_ne]; ring
        calc S_sq ≤ ((η ^ (-1 / 16 : ℝ)) ^ 2 / Real.log (η ^ (-1 / 16 : ℝ))) * Real.log P_small :=
          hS_sq_le
          _ ≤ ((η ^ (-1 / 16 : ℝ)) ^ 2 / Real.log (η ^ (-1 / 16 : ℝ))) * Real.log (η ^ (-(((r : ℝ) +
            1) / 2))) := by gcongr
          _ = (η ^ (-1 / 16 : ℝ)) ^ 2 * (Real.log (η ^ (-(((r : ℝ) +
            1) / 2))) / Real.log (η ^ (-1 / 16 : ℝ))) := by ring
          _ = 8 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ) := by rw [hM₀_sq, hlog_ratio]; ring
      by_cases hdual_all : ∀ y ∈ Y, WithLp.toLp 2 (fun j ↦ (q y j : ℝ)) ∈ ZLattice.dual Λ_s
      · exact Or.inl (inner_dual_terminal_step hr_pos hm hd_pos hdr hη_pos hη_le hA_meas hA_sub
          hA_pos hA_fin hBstar_meas hBstar_A hBstar_fin hBs_meas hBs_sub hBs_lb hBs_pos hY_avg
          hY_ncov z hz_Y hfull_s hη₁ q hdual_all hQ_star)
      · push Not at hdual_all; obtain ⟨y, hyY, hy_nmem⟩ := hdual_all
        cases fuel with
        | zero =>
          have hf0 := h_fuel hfull_s
          change Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) +
            1 - Nat.floor (ZLattice.covolume Λ_s volume) ≤ 0 at hf0
          have hcast : (Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) : ℝ) + 1 ≤
            (Nat.floor (ZLattice.covolume Λ_s volume) : ℝ) := by
            exact_mod_cast (by omega : Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) + 1 ≤
              Nat.floor (ZLattice.covolume Λ_s volume))
          exact absurd ((Nat.lt_floor_add_one _).trans_le (hcast.trans (Nat.floor_le hDs_pos.le)))
            hD_lt_max.not_gt
        | succ fuel' =>
          obtain ⟨M, L', hM_ge2, _, _, hM_td, _, _, hL'_of, hL'disc, hL'lat, hcov_L'⟩ :=
            exists_min_pos_nat_smul_mem_dual hd_pos Λ_s
              (span_roundingVec_le_euclideanColLattice_one B_s z) (q y) hy_nmem
          have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
          by_cases hM_small : (M : ℝ) ≤ η ^ (-1 / 16 : ℝ)
          · have hQ_s_y :=
            covMatrix_subset_le hA_sub hA_pos hA_fin hBstar_meas hBstar_A hBs_sub hBs_lb hBs_pos
              hBstar_fin z _ (hQ_star y hyY)
            obtain ⟨hBnext_meas, hBnext_loss_step⟩ :=
              smallM_loss_step hM_pos hη_pos hA_sub hA_fin hA_pos rfl hBs_meas
              (hBs_sub.trans hBstar_A) hBs_fin hBs_pos z y (q y) (hY_avg y hyY) hQ_s_y hM_td hdr
            let B_next : Set ℝ :=
              {u ∈ B_s | ∃ k : ℤ, (∑ j : Fin d, (q y j : ℝ) * (roundingVec z u j : ℝ)) = k}
            have hBnext_loss : volume.real (B_star \ B_next) ≤
                ((nL : ℝ) * theta r (d_init + 1) + 7 * ((r : ℝ) + 1) * η * (S_sq +
                  (M : ℝ) ^ 2)) * μ := by
              have hm1 := vol_sdiff_triangle hA_sub hBstar_A (hBs_sub.trans hBstar_A) (D :=
                B_next); linarith
            have hS_sq_next_cap : S_sq + (M : ℝ) ^ 2 ≤ 9 * ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ) := by
              have hM2_le : (M : ℝ) ^ 2 ≤ η ^ (-1 / 8 : ℝ) := by
                rw [← hM₀_sq]; exact pow_le_pow_left₀ hM_pos.le hM_small 2
              have h1 : η ^ (-1 / 8 : ℝ) ≤ ((r : ℝ) + 1) * η ^ (-1 / 8 : ℝ) :=
                le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
              linarith [hS_sq_tight]
            have hS_sq_next_le : S_sq + (M : ℝ) ^ 2 ≤
              ((η ^ (-1 / 16 : ℝ)) ^ 2 / Real.log (η ^ (-1 / 16 : ℝ))) * Real.log (P_small * (M :
                ℝ)) := by
              rw [Real.log_mul (by positivity) hM_pos.ne',
                mul_add]; exact add_le_add hS_sq_le (smallM_sq_le_log hM_ge2 hM_small)
            have hc_le : (η ^ (-1 / 16 : ℝ)) ^ nL * (P_small * (M : ℝ)) ≤
              (M : ℝ) * ZLattice.covolume Λ_s volume := by
              rw [show (η ^ (-1 / 16 : ℝ)) ^ nL * (P_small * (M : ℝ)) =
                (M : ℝ) * ((η ^ (-1 / 16 : ℝ)) ^ nL * P_small) by ring]
              exact mul_le_mul_of_nonneg_left (h_cov_lb hfull_s) hM_pos.le
            have hsub_L' : roundSpan B_next z ≤ L' := Submodule.span_le.mpr (by
              rintro _ ⟨⟨u, hu⟩, rfl⟩; exact hL'_of _ (Submodule.subset_span ⟨⟨u, hu.1⟩, rfl⟩) hu.2)
            exact go fuel' B_next hBnext_meas ((Set.sep_subset _ _).trans hBs_sub) nL (S_sq +
              (M : ℝ) ^ 2) (P_small * (M : ℝ))
              (one_le_mul_of_one_le_of_one_le hP_ge1 (by exact_mod_cast (by omega : 1 ≤
                M))) hnL_le hS_sq_next_cap hBnext_loss
              (fun h ↦ (sublattice_fuel_covol_step hM_ge2 (by positivity) hA_pos hdr L' hfull_s h
                hsub_L' hc_le hcov_L'.ge (h_fuel hfull_s)).1)
              hS_sq_next_le
              (fun h ↦ (sublattice_fuel_covol_step hM_ge2 (by positivity) hA_pos hdr L' hfull_s h
                hsub_L' hc_le hcov_L'.ge (h_fuel hfull_s)).2)
          · push Not at hM_small; let B_next : Set ℝ := B_s ∩ B_y y
            have hBnext_loss_step : volume.real (B_s \ B_next) ≤ theta r (d_init + 1) * μ :=
              (measureReal_mono (show B_s \ B_next ⊆ B_curr \ B_y y from fun u ⟨hus, hun⟩ ↦
                ⟨hBstar_sub (hBs_sub hus), fun h ↦ hun ⟨hus, h⟩⟩)
                (ne_top_Icc (Set.sdiff_subset.trans (hBcurr_sub.trans hA_sub)))).trans (hBy y
                  hyY).2.2.1
            have hBnext_loss : volume.real (B_star \ B_next) ≤
                (((nL + 1 : ℕ) : ℝ) * theta r (d_init + 1) + 7 * ((r : ℝ) + 1) * η * S_sq) * μ := by
              have hm1 := vol_sdiff_triangle hA_sub hBstar_A (hBs_sub.trans hBstar_A) (D :=
                B_next); push_cast; linarith
            have hc_le : (η ^ (-1 / 16 : ℝ)) ^ (nL + 1) * P_small ≤
              (M : ℝ) * ZLattice.covolume Λ_s volume :=
              calc (η ^ (-1 / 16 : ℝ)) ^ (nL + 1) * P_small =
                (η ^ (-1 / 16 : ℝ)) * ((η ^ (-1 / 16 : ℝ)) ^ nL * P_small) := by
                    rw [pow_succ']; ring
                _ ≤ (M : ℝ) * ZLattice.covolume Λ_s volume :=
                  mul_le_mul hM_small.le (h_cov_lb hfull_s) (by positivity) hM_pos.le
            have hsub_L' : roundSpan B_next z ≤ L' := Submodule.span_le.mpr (by
              rintro _ ⟨⟨u, hu⟩, rfl⟩; exact hL'_of _ (Submodule.subset_span ⟨⟨u, hu.1⟩,
                rfl⟩) ⟨round (u * y), ((hBy y hyY).2.2.2 u hu.2).symm⟩)
            exact go fuel' B_next (hBs_meas.inter (hBy y hyY).1)
              (Set.inter_subset_left.trans hBs_sub) (nL + 1) S_sq P_small
              hP_ge1 (by omega) hS_sq_cap hBnext_loss
              (fun h ↦ (sublattice_fuel_covol_step hM_ge2 (by positivity) hA_pos hdr L' hfull_s h
                hsub_L' hc_le hcov_L'.ge (h_fuel hfull_s)).1)
              hS_sq_le
              (fun h ↦ (sublattice_fuel_covol_step hM_ge2 (by positivity) hA_pos hdr L' hfull_s h
                hsub_L' hc_le hcov_L'.ge (h_fuel hfull_s)).2)
  exact go (Nat.floor (η ^ (-(((r : ℝ) + 1) / 2))) +
    1) B_star hBstar_meas Subset.rfl 0 0 1 le_rfl (Nat.zero_le _)
    (by positivity) (by simp) (fun hfull0 ↦ by
      simpa using one_le_covolume_span_roundingVec (mul_pos (thetaTilde_pos r d hdr) hA_pos).le
        hfull0)
    (by simp) (fun _ ↦ by omega)

private lemma descent_budget_le {r d d_init : ℕ} (hd_init : d ≤ d_init) (hdi_r : d_init ≤ r)
    {η : ℝ} (hη_pos : 0 < η) (h_small_eta : 63 * ((r : ℝ) + 1) ^ 3 * η ^ (7 / 8 : ℝ) ≤ 1 / 100)
    (cnt : ℕ) (hcnt : cnt ≤ r + 1) :
    ∑ k ∈ Finset.Ioc d d_init, thetaTilde r k +
      (cnt : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
        1) ^ 2 * η ^ (7 / 8 : ℝ)) ≤ 1 / 10 := by
  have hcnt_r : (cnt : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hcnt
  have hcard_le : ((Finset.Ioc d d_init).card : ℝ) ≤ (r : ℝ) + 1 := by
    exact_mod_cast (show (Finset.Ioc d d_init).card ≤ r + 1 by rw [Nat.card_Ioc]; omega)
  have hsum_tt : ∑ k ∈ Finset.Ioc d d_init, thetaTilde r k ≤ 2 / 1000 :=
    calc ∑ k ∈ Finset.Ioc d d_init, thetaTilde r k
        ≤ ∑ _k ∈ Finset.Ioc d d_init, (2 / (1000 * ((r : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ thetaTilde_le r k
      _ = ((Finset.Ioc d d_init).card : ℝ) * (2 / (1000 * ((r : ℝ) + 1) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) * (2 / (1000 * ((r : ℝ) + 1) ^ 2)) := by gcongr
      _ = 2 / (1000 * ((r : ℝ) + 1)) := by field_simp
      _ ≤ 2 / 1000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hθ_16 : (cnt : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1)) ≤ 32 / 1000 := by
    have hθ_le := theta_le r (d_init + 1)
    have hθ_nn : 0 ≤ theta r (d_init + 1) :=
      le_trans (by positivity) (theta_ge r (d_init + 1) (by omega))
    calc (cnt : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1))
        ≤ ((r : ℝ) + 1) * (16 * ((r : ℝ) + 1) * (2 / (1000 * ((r : ℝ) + 1) ^ 2))) := by gcongr
      _ = 32 / 1000 := by field_simp; ring
  have hη_63 : (cnt : ℝ) * (63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) ≤ 1 / 100 :=
    calc (cnt : ℝ) * (63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))
        ≤ ((r : ℝ) + 1) * (63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) := by gcongr
      _ = 63 * ((r : ℝ) + 1) ^ 3 * η ^ (7 / 8 : ℝ) := by ring
      _ ≤ 1 / 100 := h_small_eta
  rw [mul_add]; linarith

private lemma outer_descent_d0_step {r m d d_init : ℕ} (hr_pos : 1 ≤ r) (hdi_r : d_init ≤ r)
    (hm : 1 ≤ m) {η : ℝ} (hη_pos : 0 < η) {A B_curr B' : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) (hB_sub : B_curr ⊆ A)
    (hB'_meas : MeasurableSet B') (hB'_sub_Bcurr : B' ⊆ B_curr) (hB'_A : B' ⊆ A)
    {Y : Finset ℝ} (hY_ne : Y.Nonempty) (hY_avg : ∀ y ∈ Y, torusSqAvg A y ≤ η / 8)
    (hY_ncov : cgapUncov Y r m) (z : Fin d → ℝ) (q : ℝ → Fin d → ℚ) (B_y : ℝ → Set ℝ)
    (hBy : ∀ y ∈ Y, byProp B_curr A r d d_init z q B_y y)
    (hB'_zero : ∀ u ∈ B', ∀ j : Fin d, roundingVec z u j = 0)
    (hA_B'_loss : volume.real (A \ B') ≤ (∑ k ∈ Finset.Ioc 0 d_init, thetaTilde r k +
      (d_init : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1) +
        63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))) * volume.real A)
    (h_small_eta : 63 * ((r : ℝ) + 1) ^ 3 * η ^ (7 / 8 : ℝ) ≤ 1 / 100) :
    volume.real A ≤ targetRhs r m η := by
  set μ : ℝ := volume.real A; have hC_cov := covConst_spec.1
  have h_tot := descent_budget_le (Nat.zero_le d_init) hdi_r hη_pos h_small_eta d_init (by omega)
  have hY_zero : ∀ y ∈ Y, ∃ B₀ ⊆ A, MeasurableSet B₀ ∧ (1 / 2 : ℝ) * μ ≤ volume.real B₀ ∧
      ∀ u ∈ B₀, roundingVec (fun _ : Fin 1 ↦ y) u 0 = 0 := fun y hy ↦ by
    refine ⟨B' ∩ B_y y, Set.inter_subset_left.trans hB'_A, hB'_meas.inter (hBy y hy).1, ?_,
      fun u hu ↦ ?_⟩
    · have hm1 := vol_union_le (fun u hu ↦ by
        by_cases h1 : u ∈ B'
        · exact Or.inr ⟨hB'_sub_Bcurr h1, fun h2 ↦ hu.2 ⟨h1, h2⟩⟩
        · exact Or.inl ⟨hu.1, h1⟩ :
        A \ (B' ∩ B_y y) ⊆ (A \ B') ∪ (B_curr \ B_y y))
        (ne_top_Icc (Set.sdiff_subset.trans hA_sub))
        (ne_top_Icc (Set.sdiff_subset.trans (hB_sub.trans hA_sub)))
      have hθ_le : theta r (d_init + 1) ≤ 2 / 1000 := (theta_le r (d_init + 1)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
      have hsum1 : volume.real (A \ B') ≤ (1 / 10) * μ :=
        hA_B'_loss.trans (mul_le_mul_of_nonneg_right h_tot hA_pos.le)
      have hsum2 : volume.real (B_curr \ B_y y) ≤ (2 / 1000) * μ :=
        (hBy y hy).2.2.1.trans (mul_le_mul_of_nonneg_right hθ_le hA_pos.le)
      have hmA := vol_union_le (fun u hu ↦ by
        by_cases h1 : u ∈ B' ∩ B_y y
        · exact Or.inr h1
        · exact Or.inl ⟨hu, h1⟩ : A ⊆ (A \ (B' ∩ B_y y)) ∪ (B' ∩ B_y y))
        (ne_top_Icc (Set.sdiff_subset.trans hA_sub))
        (ne_top_Icc (Set.inter_subset_left.trans (hB'_A.trans hA_sub)))
      linarith
    · have h1 := (hBy y hy).2.2.2 u hu.2
      simp_rw [hB'_zero u hu.1, Int.cast_zero, mul_zero, Finset.sum_const_zero] at h1
      rw [roundingVec_apply]; exact Int.cast_eq_zero.mp h1
  have h96 := leb_le_of_roundingVec_zero hr_pos hm hA_meas hA_sub hA_pos hη_pos hY_ne hY_avg
    hY_ncov hY_zero
  have hC_sq : (1 : ℝ) ≤ covConst ^ 2 := one_le_pow₀ hC_cov
  have hC₀_ge : (96 : ℝ) ≤ (10 ^ 8 * covConst ^ 2) ^ (r + 1) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  exact le_targetRhs_of_sqrt hη_pos.le
    (h96.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hC₀_ge (by positivity)))

private lemma outer_descent_loop {r m d_init : ℕ} (hdi_r : d_init ≤ r) (hm : 1 ≤ m)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (10 ^ 10 * ((r : ℝ) + 1) ^ 4))
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A)
    {Y : Finset ℝ} (hY_ne : Y.Nonempty) (hY_avg : ∀ y ∈ Y, torusSqAvg A y ≤ η / 8)
    (hY_ncov : cgapUncov Y r m) (d : ℕ) (hd_pos : 1 ≤ d) (hd_init : d ≤ d_init)
    {B_curr : Set ℝ} (hB_meas : MeasurableSet B_curr) (hB_sub : B_curr ⊆ A)
    (hB_loss : volume.real (A \ B_curr) ≤ (∑ k ∈ Finset.Ioc d d_init, thetaTilde r k +
      ((d_init - d : ℕ) : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1) +
        63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))) * volume.real A)
    (z : Fin d → ℝ) (hz_Y : ∀ i : Fin d, z i ∈ Y)
    (hfull_curr : IsRobustFullRank B_curr z (thetaTilde r d * volume.real A))
    (q : ℝ → Fin d → ℚ) (B_y : ℝ → Set ℝ) (hBy : ∀ y ∈ Y, byProp B_curr A r d d_init z q B_y y) :
    volume.real A ≤ targetRhs r m η := by
  classical
  set μ : ℝ := volume.real A; have hA_fin := ne_top_Icc hA_sub
  have h_small_eta : 63 * ((r : ℝ) + 1) ^ 3 * η ^ (7 / 8 : ℝ) ≤ 1 / 100 := by
    have h1 : η ≤ (10 ^ 8 * ((r : ℝ) + 1) ^ 4)⁻¹ := by
      rw [← one_div]; exact hη_le.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    have h2 : η ^ (7 / 8 : ℝ) ≤ (10 ^ 8 * ((r : ℝ) + 1) ^ 4) ^ (-7 / 8 : ℝ) := by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_rpow hη_pos.le h1 (by norm_num)
    have h3 : (10 ^ 8 * ((r : ℝ) + 1) ^ 4) ^ (-7 / 8 : ℝ) =
        (1 / 10 ^ 7 : ℝ) * ((r : ℝ) + 1) ^ (-7 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        show ((10 ^ 8 : ℝ)) ^ (-7 / 8 : ℝ) = 1 / 10 ^ 7 from by
          rw [show (10 ^ 8 : ℝ) = (10 : ℝ) ^ (8 : ℕ) by norm_num,
            ← Real.rpow_natCast (10 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num,
        show (((r : ℝ) + 1) ^ 4) ^ (-7 / 8 : ℝ) = ((r : ℝ) + 1) ^ (-7 / 2 : ℝ) from by
          rw [← Real.rpow_natCast ((r : ℝ) + 1) 4, ← Real.rpow_mul (by positivity)]; congr 1; ring]
    have hrp : ((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 1) ^ (-7 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_natCast ((r : ℝ) + 1) 3, ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) r])
        (by norm_num)
    calc 63 * ((r : ℝ) + 1) ^ 3 * η ^ (7 / 8 : ℝ)
        ≤ 63 * ((r : ℝ) + 1) ^ 3 * ((1 / 10 ^ 7 : ℝ) * ((r : ℝ) + 1) ^ (-7 / 2 : ℝ)) := by
          gcongr; exact h2.trans_eq h3
      _ = (63 / 10 ^ 7 : ℝ) * (((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 1) ^ (-7 / 2 : ℝ)) := by ring
      _ ≤ 1 / 100 := by nlinarith
  induction d using Nat.strong_induction_on generalizing B_curr B_y with
  | ind d ih =>
    have hB_fin := ne_top_Icc (hB_sub.trans hA_sub)
    let S_vecs : Finset (Euc (d + 1)) := Y.image (wVec q z)
    obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_quad⟩ :=
      PaperLib.Matrix.exists_quadraticForm_johnSparsifier S_vecs
    let pickY : Euc (d + 1) → ℝ :=
      fun v ↦ if hv : v ∈ S_vecs then Classical.choose (Finset.mem_image.mp hv) else
        Classical.choose hY_ne
    have hpickY : ∀ v ∈ S₀, pickY v ∈ Y ∧ wVec q z (pickY v) = v := fun v hv ↦ by
      have hv' := hS₀_sub hv; simpa [pickY,
        hv'] using Classical.choose_spec (Finset.mem_image.mp hv')
    let Y₀ : Finset ℝ := S₀.image pickY
    have hY₀_sub : Y₀ ⊆ Y := fun y hy ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact (hpickY v hv).1
    have hfin_rk : Module.finrank ℝ (Submodule.span ℝ (S_vecs : Set (Euc (d + 1)))) ≤ d + 1 :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    have hY₀_card : Y₀.card ≤ 8 * (r + 1) :=
      Finset.card_image_le.trans (hS₀_card.trans (Nat.mul_le_mul_left 8 (hfin_rk.trans (by omega))))
    let B_star : Set ℝ := B_curr ∩ ⋂ y₀ ∈ Y₀, B_y y₀
    have hBstar_sub : B_star ⊆ B_curr := Set.inter_subset_left
    have hBstar_meas : MeasurableSet B_star :=
      hB_meas.inter (MeasurableSet.biInter Y₀.countable_toSet fun y₀ hy₀ ↦ (hBy y₀ (hY₀_sub hy₀)).1)
    have hBstar_step_loss : volume.real (B_curr \ B_star) ≤
      8 * ((r : ℝ) + 1) * theta r (d_init + 1) * μ := by
      have hsub : B_curr \ B_star ⊆ ⋃ y₀ ∈ Y₀, (B_curr \ B_y y₀) := fun u ⟨huc, hubs⟩ ↦ by
        rw [Set.mem_iUnion₂]; by_contra! hnot; exact hubs ⟨huc,
          Set.mem_iInter₂.mpr fun y₀ hy₀ ↦ by by_contra hn; exact hnot y₀ hy₀ ⟨huc, hn⟩⟩
      have hfin_U : volume (⋃ y₀ ∈ Y₀, (B_curr \ B_y y₀)) ≠ ⊤ :=
        ((measure_biUnion_finset_le Y₀ _).trans_lt (ENNReal.sum_lt_top.mpr fun y₀ _ ↦
          (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_fin.lt_top))).ne
      have hY₀_r : (Y₀.card : ℝ) ≤ 8 * ((r : ℝ) + 1) := by exact_mod_cast hY₀_card
      have hθ_nn : 0 ≤ theta r (d_init + 1) :=
        le_trans (by positivity) (theta_ge r (d_init + 1) (by omega))
      calc volume.real (B_curr \ B_star) ≤ volume.real (⋃ y₀ ∈ Y₀, (B_curr \ B_y y₀)) :=
        measureReal_mono hsub hfin_U
        _ ≤ ∑ y₀ ∈ Y₀, volume.real (B_curr \ B_y y₀) := measureReal_biUnion_finset_le Y₀ _
        _ ≤ ∑ _y₀ ∈ Y₀, theta r (d_init + 1) * μ :=
          Finset.sum_le_sum fun y₀ hy₀ ↦ (hBy y₀ (hY₀_sub hy₀)).2.2.1
        _ = (Y₀.card : ℝ) * (theta r (d_init + 1) * μ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 8 * ((r : ℝ) + 1) * theta r (d_init + 1) * μ := by
          have := mul_le_mul_of_nonneg_right hY₀_r (mul_nonneg hθ_nn hA_pos.le); linarith
    have h_total_budget :=
      descent_budget_le hd_init hdi_r hη_pos h_small_eta (d_init - d + 1) (by omega)
    have hBstar_lb : (3 / 4 + 8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
      1) ^ 2 * η ^ (7 / 8 : ℝ)) * μ ≤ volume.real B_star := by
      have hm1 := vol_sdiff_triangle hA_sub Subset.rfl hB_sub (D := B_star)
      have hmA := vol_union_le
        (fun u hu ↦ by
          by_cases hus : u ∈ B_star
          · exact Or.inr hus
          · exact Or.inl ⟨hu, hus⟩ : A ⊆ (A \ B_star) ∪ B_star)
        (ne_top_Icc (Set.sdiff_subset.trans hA_sub))
        (ne_top_Icc (hBstar_sub.trans (hB_sub.trans hA_sub)))
      have h1 : (∑ k ∈ Finset.Ioc d d_init, thetaTilde r k +
        ((d_init - d : ℕ) : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1) +
            63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ)) + 8 * ((r : ℝ) + 1) * theta r (d_init + 1) +
          (8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))) =
          (∑ k ∈ Finset.Ioc d d_init, thetaTilde r k + ((d_init - d + 1 : ℕ) : ℝ) * (16 * ((r : ℝ) +
            1) * theta r (d_init + 1) +
            63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))) := by push_cast; ring
      nlinarith [hA_pos]
    have hQ_star : ∀ y ∈ Y, qForm (covMatrix B_star z) (wVec q z y) ≤
      (9 / 4 : ℝ) * ((d : ℝ) + 1) * η := fun y hy ↦ by
      have hJ := hS₀_quad (covMatrix B_star z)
        (covMatrix_posSemidef (hBstar_sub.trans (hB_sub.trans hA_sub)) z)
        (wVec q z y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have hsup_le : (if h : S₀.Nonempty then S₀.sup' h (fun v ↦ v.ofLp ⬝ᵥ Matrix.mulVec
        (covMatrix B_star z) v.ofLp) else 0) ≤ η / 4 := by
        split_ifs with hne
        · rw [Finset.sup'_le_iff]; intro v hv
          let y₀ := pickY v; obtain ⟨hy₀Y, hy₀_eq⟩ := hpickY v hv
          have hy₀Y₀ : y₀ ∈ Y₀ := Finset.mem_image.mpr ⟨v, hv, rfl⟩
          rw [← hy₀_eq, dotProduct_covMatrix_mulVec (hBstar_sub.trans (hB_sub.trans hA_sub))]
          have h_eq_td : ∫ u in B_star, ((wVec q z y₀).ofLp ⬝ᵥ Fin.cons (α :=
            fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 =
              ∫ u in B_star, td (u * y₀) ^ 2 := by
            refine setIntegral_congr_fun hBstar_meas fun u hu ↦ ?_
            have heq_round := (hBy y₀ hy₀Y).2.2.2 u (Set.mem_iInter₂.mp hu.2 y₀ hy₀Y₀)
            have hdot : (wVec q z y₀).ofLp ⬝ᵥ Fin.cons (α :=
              fun _ ↦ ℝ) u (roundingErrVec z u) = u * y₀ - (round (u * y₀) : ℝ) := by
              rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
              change (wVec q z y₀).ofLp 0 * u +
                ∑ i : Fin d, (wVec q z y₀).ofLp i.succ * roundingErrVec z u i =
                  u * y₀ - (round (u * y₀) : ℝ)
              simp_rw [roundingErrVec_apply]
              have hsum : ∑ j : Fin d, (q y₀ j : ℝ) * (u * z j - (roundingVec z u j : ℝ)) =
                  u * ∑ j : Fin d, (q y₀ j : ℝ) * z j -
                    ∑ j : Fin d, (q y₀ j : ℝ) * (roundingVec z u j : ℝ) := by
                rw [Finset.mul_sum,
                  ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              change (y₀ - ∑ j : Fin d, (q y₀ j : ℝ) * z j) * u +
                ∑ i : Fin d, (q y₀ i : ℝ) * (u * z i - (roundingVec z u i : ℝ)) =
                  u * y₀ - (round (u * y₀) : ℝ)
              rw [hsum, ← heq_round]; ring
            rw [hdot, td, _root_.ProbabilityTheory.torusDist_def, sq_abs]
          have hint_mono := setIntegral_mono_set (integrableOn_torusDist_mul_sq y₀ hA_fin)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall fun _ hu ↦ hB_sub (hBstar_sub hu))
          have hint_A : ∫ u in A, td (u * y₀) ^ 2 ≤ μ * (η / 8) := by
            have h := mul_le_mul_of_nonneg_left (hY_avg y₀ hy₀Y) hA_pos.le; rwa [← mul_assoc,
              mul_inv_cancel₀ hA_pos.ne', one_mul] at h
          have hBstar_34 : (3 / 4 : ℝ) * μ ≤ volume.real B_star := by
            have : 0 ≤ 8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
              1) ^ 2 * η ^ (7 / 8 : ℝ) :=
              add_nonneg (mul_nonneg (by positivity) (le_trans (by positivity) (theta_ge r (d_init +
                1) (by omega)))) (by positivity)
            nlinarith
          calc (volume.real B_star)⁻¹ * ∫ u in B_star, ((wVec q z y₀).ofLp ⬝ᵥ Fin.cons (α :=
            fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2
              ≤ ((3 / 4 : ℝ) * μ)⁻¹ * (μ * (η / 8)) := by
                rw [h_eq_td]; gcongr; exact hint_mono.trans hint_A
            _ = η / 6 := by field_simp [hA_pos.ne']; ring
            _ ≤ η / 4 := by linarith
        · positivity
      have hfin_rk' : (Module.finrank ℝ (Submodule.span ℝ (S_vecs : Set (Euc (d + 1)))) : ℝ) ≤
        (d : ℝ) + 1 := by exact_mod_cast hfin_rk
      calc qForm (covMatrix B_star z) (wVec q z y) ≤
        9 * (Module.finrank ℝ (Submodule.span ℝ (S_vecs : Set (Euc (d + 1)))) : ℝ) * (η / 4) :=
            hJ.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
        _ ≤ 9 * ((d : ℝ) + 1) * (η / 4) := by gcongr
        _ = (9 / 4 : ℝ) * ((d : ℝ) + 1) * η := by ring
    have h_res : μ ≤ targetRhs r m η ∨ (∃ B_drop : Set ℝ, MeasurableSet B_drop ∧ B_drop ⊆ B_star ∧
        ¬ IsRobustFullRank B_drop z (thetaTilde r d * μ) ∧
        volume.real (B_star \ B_drop) ≤
          (8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
            1) ^ 2 * η ^ (7 / 8 : ℝ)) * μ) := by
      by_cases hfull_star : IsRobustFullRank B_star z (thetaTilde r d * μ)
      · exact inner_sublattice_loop hd_pos (hd_init.trans hdi_r) hdi_r hm hη_pos hη_le hA_meas
          hA_sub hA_pos hY_avg hY_ncov hB_sub z hz_Y q B_y hBy hBstar_meas hBstar_sub hBstar_lb
          hQ_star
      · exact Or.inr ⟨B_star, hBstar_meas, Subset.rfl, hfull_star, by
          simp only [Set.sdiff_self, measureReal_empty]
          exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (le_trans (by positivity)
            (theta_ge r (d_init + 1) (by omega)))) (by positivity)) hA_pos.le⟩
    rcases h_res with hbound | ⟨B_drop, hBdrop_meas, hBdrop_sub, hBdrop_nfull, hBdrop_loss⟩
    · exact hbound
    · have hBdrop_A : B_drop ⊆ A := hBdrop_sub.trans (hBstar_sub.trans hB_sub)
      have hBdrop_fin := ne_top_Icc (hBdrop_A.trans hA_sub)
      let θ : ℕ → ℝ := fun k ↦ if k ≤ r then thetaTilde r k * μ else 0
      have hθ_nn : ∀ k, 0 ≤ θ k :=
        fun k ↦ by dsimp only [θ]; split_ifs with hk <;> [exact (mul_pos (thetaTilde_pos r k hk)
          hA_pos).le; exact le_rfl]
      obtain ⟨d', hd', ι, B', C, hB'_meas, hB'_sub, hB'_full, hB'_loss, hC_eq, hdrop_lt⟩ :=
        exists_robustFullRank_descent hBdrop_meas hBdrop_fin z θ hθ_nn
      have hd'_lt : d' < d := hdrop_lt (by simpa [θ, show d ≤ r by omega] using hBdrop_nfull)
      have hB'_A : B' ⊆ A := hB'_sub.trans hBdrop_A
      have hA_B'_loss : volume.real (A \ B') ≤ (∑ k ∈ Finset.Ioc d' d_init, thetaTilde r k +
          ((d_init - d' : ℕ) : ℝ) * (16 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
            1) ^ 2 * η ^ (7 / 8 : ℝ))) * μ := by
        have hIoc_disj : Disjoint (Finset.Ioc d' d) (Finset.Ioc d d_init) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦ (Finset.mem_Ioc.mp hk1).2.not_gt
            (Finset.mem_Ioc.mp hk2).1
        have hsum_split : ∑ k ∈ Finset.Ioc d' d_init, thetaTilde r k =
          ∑ k ∈ Finset.Ioc d' d, thetaTilde r k + ∑ k ∈ Finset.Ioc d d_init, thetaTilde r k := by
          rw [← Finset.Ioc_union_Ioc_eq_Ioc hd' hd_init, Finset.sum_union hIoc_disj]
        have hθ_sum : ∑ k ∈ Finset.Ioc d' d, θ k = (∑ k ∈ Finset.Ioc d' d, thetaTilde r k) * μ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_; simp [θ,
            (Finset.mem_Ioc.mp hk).2.trans (hd_init.trans hdi_r)]
        have hm1 := vol_sdiff_triangle hA_sub Subset.rfl hB_sub (D := B')
        have hm2 := vol_sdiff_triangle hA_sub hB_sub (hBstar_sub.trans hB_sub) (D := B')
        have hm3 := vol_sdiff_triangle hA_sub (hBstar_sub.trans hB_sub) hBdrop_A (D := B')
        have h_d_le : ((d_init - d : ℕ) : ℝ) + 1 ≤ ((d_init - d' : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d_init - d + 1 ≤ d_init - d')
        have hper_nn : 0 ≤
          16 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ) :=
          add_nonneg (mul_nonneg (by positivity) (le_trans (by positivity) (theta_ge r (d_init +
            1) (by omega)))) (by positivity)
        calc volume.real (A \ B') ≤
          volume.real (A \ B_curr) + (volume.real (B_curr \ B_star) +
            (volume.real (B_star \ B_drop) + volume.real (B_drop \ B'))) := by linarith
          _ ≤ (∑ k ∈ Finset.Ioc d d_init, thetaTilde r k + ((d_init - d : ℕ) : ℝ) * (16 * ((r : ℝ) +
            1) * theta r (d_init + 1) +
                  63 * ((r : ℝ) + 1) ^ 2 * η ^ (7 / 8 : ℝ))) * μ + (8 * ((r : ℝ) +
                    1) * theta r (d_init + 1) * μ +
                  ((8 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
                    1) ^ 2 * η ^ (7 / 8 : ℝ)) * μ +
                    (∑ k ∈ Finset.Ioc d' d, thetaTilde r k) * μ)) := by
                      gcongr; exact hB'_loss.trans_eq hθ_sum
          _ = (∑ k ∈ Finset.Ioc d' d_init, thetaTilde r k + (((d_init - d : ℕ) : ℝ) + 1) *
                (16 * ((r : ℝ) + 1) * theta r (d_init + 1) + 63 * ((r : ℝ) +
                  1) ^ 2 * η ^ (7 / 8 : ℝ))) * μ := by rw [hsum_split]; ring
          _ ≤ _ := by gcongr
      rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
      · have hB'_zero : ∀ u ∈ B', ∀ j : Fin d, roundingVec z u j = 0 := fun u hu j ↦ by
          have h := hC_eq u hu j; simp only [Finset.univ_eq_empty,
            Finset.sum_empty] at h; exact Int.cast_eq_zero.mp h
        exact outer_descent_d0_step (by omega : 1 ≤ r) hdi_r hm hη_pos hA_meas hA_sub hA_pos hB_sub
          hB'_meas (hB'_sub.trans (hBdrop_sub.trans hBstar_sub)) hB'_A hY_ne hY_avg hY_ncov z q
            B_y hBy hB'_zero
          (by simpa only [Nat.sub_zero] using hA_B'_loss) h_small_eta
      · let q' : ℝ → Fin d' → ℚ := fun y i ↦ ∑ j : Fin d, q y j * C j i; let B'_y : ℝ → Set ℝ :=
        fun y ↦ B' ∩ B_y y
        have hBy' : ∀ y ∈ Y, byProp B' A r d' d_init (z ∘ ι) q' B'_y y := fun y hy ↦ by
          refine ⟨hB'_meas.inter (hBy y hy).1, Set.inter_subset_left,
            (measureReal_mono (show B' \ B'_y y ⊆ B_curr \ B_y y from fun u ⟨huB', hun⟩ ↦
              ⟨hBstar_sub (hBdrop_sub (hB'_sub huB')), fun h ↦ hun ⟨huB', h⟩⟩)
              (ne_top_Icc (Set.sdiff_subset.trans (hB_sub.trans hA_sub)))).trans (hBy y hy).2.2.1,
            fun u ⟨huB', huBy⟩ ↦ ?_⟩
          rw [(hBy y hy).2.2.2 u huBy]; simp_rw [hC_eq u huB', Finset.mul_sum, q', Rat.cast_sum,
            Rat.cast_mul, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _
            ↦ by ring
        exact ih d' hd'_lt hd'_pos (hd'.trans hd_init) hB'_meas hB'_A (z ∘ ι)
          (fun i ↦ hz_Y (ι i)) q' B'_y hBy' hA_B'_loss
          (by simpa [θ, show d' ≤ r by omega] using hB'_full)

end DescentAndMain

/-- **Deterministic Bohr-Set CGAP Structural Lemma**:
there exist absolute constants `C₀, C₁ ≥ 1` such that for every rank `r: ℕ`, integer `m ≥ 1`,
scale `0 < η ≤ 1 / (C₁ * (r + 1)^4)`, and measurable `A ⊆ [-1, 1]` with `μ:= volume.real A > 0`,
if the cosine Bohr level set `X_η` is not contained in `closedNhbd K 1` for any `K` with
`IsCGAP r m K`, then `volume.real A ≤
  C₀ ^ (r + 1) * (√η / m + (r + 1) ^ (2 * r) * η ^ ((r + 1) / 2))`. -/
theorem leb_le_of_not_subset_CGAP :
    ∃ (C₀ C₁ : ℝ), 1 ≤ C₀ ∧ 1 ≤ C₁ ∧
      ∀ (r : ℕ) {m : ℕ}, 1 ≤ m → ∀ {η : ℝ}, 0 < η → η ≤ 1 / (C₁ * ((r : ℝ) + 1) ^ 4) →
        ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Set.Icc (-1 : ℝ) 1 → 0 < volume.real A →
        (∀ K : Set ℝ, _root_.ProbabilityTheory.IsCGAP r m K →
          ¬ ({x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η} ⊆
            _root_.ProbabilityTheory.closedNhbd K 1)) →
        volume.real A ≤
          C₀ ^ (r + 1) * (Real.sqrt η / (m : ℝ) + ((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) +
            1) / 2)) := by
  have hC_cov := covConst_spec.1
  refine ⟨10 ^ 8 * covConst ^ 2, 10 ^ 10, by nlinarith, by norm_num, ?_⟩
  intro r m hm η hη_pos hη_le A hA_meas hA_sub hA_pos hnot_cov
  set μ : ℝ := volume.real A; set C₀ : ℝ := 10 ^ 8 * covConst ^ 2
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hnot0 : ¬ ({x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤
    η} ⊆ Set.Icc (-1 : ℝ) 1) := by
      rw [← _root_.ProbabilityTheory.closedNhbd_zero_singleton 1]; exact hnot_cov {0}
        (_root_.ProbabilityTheory.isCGAP_singleton_zero 0 hm)
    have h12 := leb_le_of_not_subset_closedNhbd_zero hA_meas hA_sub hA_pos hη_pos hnot0
    have hC12 : (12 : ℝ) ≤ C₀ := by nlinarith
    calc μ ≤ 12 * Real.sqrt η := h12
      _ ≤ C₀ * Real.sqrt η := by gcongr
      _ = C₀ ^ (0 + 1) * (0 + ((0 : ℕ) + 1 : ℝ) ^ (2 * 0) * η ^ (((0 : ℕ) + 1 : ℝ) / 2)) := by
        rw [Real.sqrt_eq_rpow η]; norm_num
      _ ≤ C₀ ^ (0 + 1) * (Real.sqrt η / (m : ℝ) + ((0 : ℕ) + 1 : ℝ) ^ (2 * 0) * η ^ (((0 : ℕ) +
        1 : ℝ) / 2)) := by gcongr; positivity
  · have hη_200 : η ≤ 1 / 200 := hη_le.trans (one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
      nlinarith))
    obtain ⟨Y, hY_ne, _, _, hX_sub_Y, _, hY_avg⟩ :=
      exists_halfSeparated_net_le hA_meas hA_sub hA_pos hη_pos hη_200
    have hY_ncov : cgapUncov Y r m := fun K hK hYK ↦ hnot_cov K hK fun x hx ↦ by
      obtain ⟨y, hyY, hxy⟩ := _root_.ProbabilityTheory.mem_closedNhbd_iff.mp (hX_sub_Y hx)
      obtain ⟨k, hkK, hyk⟩ := _root_.ProbabilityTheory.mem_closedNhbd_iff.mp (hYK hyY)
      refine _root_.ProbabilityTheory.mem_closedNhbd_iff.mpr ⟨k, hkK, ?_⟩
      calc |x - k| = |(x - y) + (y - k)| := by ring_nf
        _ ≤ |x - y| + |y - k| := abs_add_le _ _
        _ ≤ 1 := by linarith
    obtain ⟨d_init, hd_le, z, hz_Y, hfull_init, hmax_init⟩ :=
      exists_greedy_robustFullRank r hA_pos Y
    rcases hd_le.lt_or_eq with hd_lt | rfl
    · have hdi_r : d_init ≤ r := by omega
      obtain ⟨q, B_y, hBy⟩ :=
        init_hyperplane_eqs hdi_r hA_meas hA_pos z hfull_init (hmax_init hdi_r)
      rcases Nat.eq_zero_or_pos d_init with rfl | hd_pos
      · have hY_zero : ∀ y ∈ Y, ∃ B₀ ⊆ A, MeasurableSet B₀ ∧ (1 / 2 : ℝ) * μ ≤ volume.real B₀ ∧
            ∀ u ∈ B₀, roundingVec (fun _ : Fin 1 ↦ y) u 0 = 0 := fun y hy ↦ by
          refine ⟨B_y y, (hBy y hy).2.1, (hBy y hy).1, ?_, fun u hu ↦ ?_⟩
          · have h_loss := (hBy y hy).2.2.1
            have hθ_le : theta r 1 ≤ 2 / 1000 := (theta_le r 1).trans (div_le_div_of_nonneg_left
              (by norm_num) (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
            have hmA := vol_union_le (fun u hu ↦ by
              by_cases hb : u ∈ B_y y <;> [exact Or.inr hb; exact Or.inl ⟨hu,
                hb⟩] : A ⊆ (A \ B_y y) ∪ B_y y)
              (ne_top_Icc (Set.sdiff_subset.trans hA_sub))
                (ne_top_Icc ((hBy y hy).2.1.trans hA_sub))
            nlinarith
          · have h1 := (hBy y hy).2.2.2 u hu; simp only [Finset.univ_eq_empty,
            Finset.sum_empty] at h1
            rw [roundingVec_apply]; exact Int.cast_eq_zero.mp h1
        have h96 := leb_le_of_roundingVec_zero hr_pos hm hA_meas hA_sub hA_pos hη_pos hY_ne hY_avg
          hY_ncov hY_zero
        have hC₀_ge : (96 : ℝ) ≤ C₀ ^ (r + 1) :=
          le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))
        exact le_targetRhs_of_sqrt hη_pos.le
          (h96.trans (by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hC₀_ge (by positivity)))
      · exact outer_descent_loop hdi_r hm hη_pos hη_le hA_meas hA_sub hA_pos hY_ne hY_avg
          hY_ncov d_init hd_pos le_rfl hA_meas Subset.rfl (by simp) z hz_Y
          (fun H hH ↦ lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (thetaTilde_lt r d_init).le hA_pos.le)
            (hfull_init H hH)) q B_y hBy
    · have hϑ_lt : theta r (r + 1) * μ < μ := by
        have h1 : theta r (r + 1) ≤ 2 / 1000 :=
          (theta_le r (r + 1)).trans (div_le_div_of_nonneg_left
          (by norm_num) (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) r])); nlinarith
      have hη₁ : ∀ j : Fin (r + 1), (volume.real A)⁻¹ * ∫ u in A, (roundingErrVec z u j) ^ 2 ≤
        η / 8 := fun j ↦ by
        simp_rw [fun u : ℝ ↦ show (roundingErrVec z u j) ^ 2 = td (u * z j) ^ 2 by
          rw [roundingErrVec_apply, roundingVec_apply, td, _root_.ProbabilityTheory.torusDist_def,
            sq_abs]]
        exact hY_avg (z j) (hz_Y j)
      have hϑ_pos : 0 < theta r (r + 1) * μ :=
        mul_pos (lt_of_lt_of_le (by positivity) (theta_ge r (r + 1) le_rfl)) hA_pos
      have hD_ge : η ^ (-(((r : ℝ) + 1 - ((r + 1 : ℕ) : ℝ)) / 2)) ≤
        ZLattice.covolume (roundSpan A z) volume := by
        rw [show -(((r : ℝ) + 1 - ((r + 1 : ℕ) : ℝ)) / 2) = 0 by push_cast; ring, Real.rpow_zero]
        exact one_le_covolume_span_roundingVec hϑ_pos.le hfull_init
      exact case_a_covol_bound_gen (m :=
        m) (by omega) le_rfl hη_pos (by positivity) (by linarith) hA_sub
        hA_pos hA_meas Subset.rfl (by linarith) (mul_le_mul_of_nonneg_right (theta_ge r (r +
          1) le_rfl) hA_pos.le)
        hϑ_lt z hfull_init hη₁ hD_ge

end PaperLib.ProbabilityTheory

end
