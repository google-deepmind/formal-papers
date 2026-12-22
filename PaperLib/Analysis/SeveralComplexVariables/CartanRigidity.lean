module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Cartan's Uniqueness and Linearity Theorems, Rigidity, and Poincaré's Theorem

Building on `PaperLib.Analysis.SeveralComplexVariables.Biholomorphism`, this module establishes
H. Cartan's uniqueness theorem (`Complex.cartan_uniqueness`) for bounded connected open subsets of
complex Banach spaces, Cartan's linearity theorem (`Complex.cartan_linearity`) for origin-fixing
partial biholomorphisms between circular open domains, jet rigidity of partial biholomorphisms onto
bounded open domains (`Complex.PartialBiholomorphism.eqOn_of_fderiv_eq`), the linear-isometry
classification of origin-fixing open unit ball automorphisms
(`Complex.ballOriginLinearIsometryEquiv`), and Poincaré's 1907 biholomorphic inequivalence theorem
(`Complex.not_isBiholomorphicEquiv_euclidean_ball_pi_ball`) between the open Euclidean unit ball
`ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the open unit polydisc `ball (0 : Fin n → ℂ) 1` for
`2 ≤ n` (alongside the low-dimensional equivalence for `n ≤ 1`).

## Main declarations

* `Complex.cartan_uniqueness`, `Complex.cartan_uniqueness_of_finiteDimensional`: Cartan's
  uniqueness theorem on complex Banach spaces and finite-dimensional complex normed spaces.
* `Complex.cartan_linearity`, `Complex.cartan_linearity_of_finiteDimensional`: Cartan's linearity
  theorem for origin-fixing partial biholomorphisms between circular open domains.
* `Complex.norm_eq_of_bijOn_ball`, `Complex.PartialBiholomorphism.eqOn_of_fderiv_eq`,
  `Complex.PartialBiholomorphism.eqOn_of_fderiv_eq_of_finiteDimensional`: unit-ball norm
  preservation and jet rigidity of partial biholomorphisms onto bounded open domains.
* `Complex.ball_automorphism_eq_fderiv_and_norm`,
  `Complex.ball_automorphism_eq_fderiv_and_norm_of_finiteDimensional`,
  `Complex.ballOriginLinearIsometryEquiv`,
  `Complex.ballOriginLinearIsometryEquivOfFiniteDimensional`: origin-fixing open unit ball
  automorphisms are surjective `ℂ`-linear isometries.
* `Complex.euclideanBallLinearIsometryEquivOfLeOne`,
  `Complex.isBiholomorphicEquiv_euclidean_ball_pi_ball_of_le_one`,
  `Complex.not_isBiholomorphicEquiv_euclidean_ball_pi_ball`,
  `Complex.isBiholomorphicEquiv_euclidean_ball_pi_ball_iff`: Poincaré's biholomorphic equivalence
  (`n ≤ 1`) and inequivalence (`2 ≤ n`) between the Euclidean unit ball and the unit polydisc.
-/

public section

open Asymptotics Filter Function Metric Set
open scoped Topology ENNReal NNReal

namespace Complex

/-! ### Cartan's uniqueness theorem -/

section CartanUniquenessHelpers

private lemma isLittleO_finset_sum_pow {E : Type*} [NormedAddCommGroup E]
    {s : Finset ℕ} {A : ℕ → ℂ → E} {j : ℕ}
    (hA : ∀ m ∈ s, A m =o[𝓝 (0 : ℂ)] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) :
    (fun ζ : ℂ ↦ ∑ m ∈ s, A m ζ) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hA a (Finset.mem_insert_self a s)).add (ih fun m hm ↦ hA m (Finset.mem_insert_of_mem hm))

private lemma isLittleO_norm_pow_succ {X : Type*} [NormedAddCommGroup X] (k : ℕ) :
    (fun w : X ↦ ‖w‖ ^ (k + 1)) =o[𝓝 (0 : X)] (fun w : X ↦ ‖w‖ ^ k) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : X) hε] with w hw
  rw [mem_ball_zero_iff] at hw
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _), pow_succ, mul_comm (‖w‖ ^ k) ‖w‖]
  exact mul_le_mul_of_nonneg_right hw.le (pow_nonneg (norm_nonneg w) k)

end CartanUniquenessHelpers

section CartanUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma smul_pow_eq_zero_of_isLittleO {d : E} {j : ℕ}
    (h : (fun ζ : ℂ ↦ (ζ ^ j) • d) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) : d = 0 := by
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h.def (half_pos hd))
  let ζ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hζ_pos : 0 < ‖ζ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_pos hr_pos
  have hineq := hr (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm, mul_comm (‖ζ‖ ^ j) ‖d‖] at hineq
  nlinarith [mul_lt_mul_of_pos_right (half_lt_self hd) (pow_pos hζ_pos j)]

private lemma isLittleO_cauchy_coeff_bound [CompleteSpace E]
    {h : ℂ → E} {v u : E} {k : ℕ} {M : ℝ} (hk : 2 ≤ k)
    (hh_diff : DifferentiableOn ℂ h (closedBall 0 1))
    (hh_bound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖h ζ‖ ≤ M)
    (hh_asymp : (fun ζ : ℂ ↦ h ζ - (ζ • v + (ζ ^ k) • u)) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k)) :
    ‖u‖ ≤ M := by
  have hp : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 (1 : ℝ≥0)) 0 ((1 : ℝ≥0) : ℝ≥0∞) :=
    hh_diff.hasFPowerSeriesOnBall (R := 1) zero_lt_one
  have hQ_bound : ‖cauchyPowerSeries h 0 1 k‖ ≤ M := by
    refine (norm_cauchyPowerSeries_le h 0 1 k).trans ?_
    rw [abs_of_nonneg zero_le_one, inv_one, one_pow, mul_one]
    have hint : ∫ θ : ℝ in 0..2 * Real.pi, ‖h (circleMap 0 1 θ)‖ ≤
        ∫ _ : ℝ in 0..2 * Real.pi, M :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hh_diff.continuousOn.comp_continuous (continuous_circleMap 0 1) fun θ ↦
          sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)).norm.intervalIntegrable
          _ _) intervalIntegrable_const
        fun θ _ ↦ hh_bound _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
    calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖h (circleMap 0 1 θ)‖
      _ ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 Real.two_pi_pos.le)
      _ = M := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hbig : (fun ζ : ℂ ↦ h (0 + ζ) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
      =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ (k + 1)) :=
    hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (k + 1)
  have htail_little : (fun ζ : ℂ ↦ h ζ - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
      =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
    simpa only [zero_add] using hbig.trans_isLittleO (isLittleO_norm_pow_succ k)
  have hdiff_little :
      (fun ζ : ℂ ↦ (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
        =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
    simpa only [sub_sub_sub_cancel_left] using htail_little.sub hh_asymp
  let c : ℕ → E := fun j ↦ if j = 1 then v else if j = k then u else 0
  have hpoly_eq : ∀ ζ : ℂ, ζ • v + (ζ ^ k) • u = ∑ j ∈ Finset.range (k + 1), (ζ ^ j) • c j := by
    intro ζ
    have h1_mem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have h1_ne_k : 1 ≠ k := by omega
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hk_mem' : k ∈ (Finset.range (k + 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨h1_ne_k.symm, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hk_mem']
    have hrest : ∑ j ∈ ((Finset.range (k + 1)).erase 1).erase k, (ζ ^ j) • c j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [c, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    rw [hrest, add_zero]
    simp [c, h1_ne_k.symm, pow_one]
  have hP_apply : ∀ (j : ℕ) (ζ : ℂ),
      cauchyPowerSeries h 0 1 j (fun _ ↦ ζ) =
        (ζ ^ j) • cauchyPowerSeries h 0 1 j (fun _ ↦ 1) := fun j ζ ↦ by
    rw [(show (fun _ : Fin j ↦ ζ) = fun _ : Fin j ↦ ζ • (1 : ℂ) by funext _; simp),
      (cauchyPowerSeries h 0 1 j).map_smul_univ]
    simp
  have hcoeff_eq : ∀ j, j ≤ k → c j = cauchyPowerSeries h 0 1 j (fun _ ↦ 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hsum_split : ∀ ζ : ℂ,
          (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ =
            (ζ ^ j) • (c j - cauchyPowerSeries h 0 1 j (fun _ ↦ 1)) +
              ∑ m ∈ Finset.Ico (j + 1) (k + 1),
                (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) := fun ζ ↦ by
        rw [hpoly_eq ζ, FormalMultilinearSeries.partialSum, ← Finset.sum_sub_distrib]
        have hcongr : ∑ m ∈ Finset.range (k + 1),
            ((ζ ^ m) • c m - cauchyPowerSeries h 0 1 m (fun _ ↦ ζ)) =
            ∑ m ∈ Finset.range (k + 1),
              (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hP_apply m ζ, smul_sub]
        rw [hcongr]
        have hsplit : Finset.range (k + 1) =
            Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (k + 1)) := by
          ext m
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · have hzero : ∑ m ∈ Finset.range j,
              (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              have hm_lt : m < j := Finset.mem_range.mp hm
              rw [ih m hm_lt (hm_lt.le.trans hj), sub_self, smul_zero]
          rw [hzero, zero_add]
        · simp
        · rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
            at hm1 hm2
          omega
      have hlhs_little :
          (fun ζ : ℂ ↦ (ζ • v + (ζ ^ k) • u) - (cauchyPowerSeries h 0 1).partialSum (k + 1) ζ)
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        rcases eq_or_lt_of_le hj with rfl | hjk
        · exact hdiff_little
        · refine hdiff_little.trans_isBigO (isBigO_iff.mpr ⟨1, ?_⟩)
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
          rw [mem_ball_zero_iff] at hζ
          simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
          exact pow_le_pow_of_le_one (norm_nonneg ζ) hζ.le (by omega)
      have htail_sum_little :
          (fun ζ : ℂ ↦ ∑ m ∈ Finset.Ico (j + 1) (k + 1),
            (ζ ^ m) • (c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        refine isLittleO_finset_sum_pow fun m hm ↦ isLittleO_iff.mpr fun ε hε ↦ ?_
        rw [Finset.mem_Ico] at hm
        let D : ℝ := ‖c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)‖ + 1
        have hD : 0 < D := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one (div_pos hε hD))] with ζ hζ
        rw [mem_ball_zero_iff] at hζ
        have hζ1 : ‖ζ‖ ≤ 1 := (hζ.trans_le (min_le_left _ _)).le
        have hζD : ‖ζ‖ * D ≤ ε := ((lt_div_iff₀ hD).mp (hζ.trans_le (min_le_right _ _))).le
        have hpow_le : ‖ζ‖ ^ m ≤ ‖ζ‖ ^ (j + 1) := pow_le_pow_of_le_one (norm_nonneg ζ) hζ1 hm.1
        rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm]
        calc ‖ζ‖ ^ m * ‖c m - cauchyPowerSeries h 0 1 m (fun _ ↦ 1)‖
          _ ≤ ‖ζ‖ ^ (j + 1) * D :=
              mul_le_mul hpow_le (by linarith) (norm_nonneg _) (pow_nonneg (norm_nonneg ζ) _)
          _ = (‖ζ‖ * D) * ‖ζ‖ ^ j := by rw [pow_succ]; ring
          _ ≤ ε * ‖ζ‖ ^ j := mul_le_mul_of_nonneg_right hζD (pow_nonneg (norm_nonneg ζ) _)
      have hterm_little :
          (fun ζ : ℂ ↦ (ζ ^ j) • (c j - cauchyPowerSeries h 0 1 j (fun _ ↦ 1)))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) :=
        (hlhs_little.sub htail_sum_little).congr'
          (Eventually.of_forall fun ζ ↦ by dsimp only; rw [hsum_split ζ, add_sub_cancel_right])
          EventuallyEq.rfl
      exact sub_eq_zero.mp (smul_pow_eq_zero_of_isLittleO hterm_little)
  have hu_eq : u = cauchyPowerSeries h 0 1 k (fun _ ↦ 1) := by
    have hk_eq := hcoeff_eq k le_rfl
    have h1_ne_k : k ≠ 1 := by omega
    simpa [c, h1_ne_k] using hk_eq
  rw [hu_eq]
  exact ((cauchyPowerSeries h 0 1 k).unit_le_opNorm
    (pi_norm_const_le 1 |>.trans (by simp))).trans hQ_bound

private lemma iterate_isLittleO_expansion
    {k : ℕ} {f : E → E} {Q : E [×k]→L[ℂ] E} (hk : 2 ≤ k)
    (hf1 : (fun w : E ↦ f w - (w + Q (fun _ ↦ w))) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k)) (m : ℕ) :
    (fun w : E ↦ f^[m] w - (w + (m : ℂ) • Q (fun _ ↦ w)))
      =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_smul, add_zero, sub_self]
    exact isLittleO_zero _ _
  | succ m ih =>
    have hQ_bigO : (fun w : E ↦ Q (fun _ ↦ w)) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      isBigO_iff.mpr ⟨‖Q‖, Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k)]
        exact Q.le_opNorm_mul_pow_of_le (pi_norm_const_le w)⟩
    have hmQ_bigO : (fun w : E ↦ (m : ℂ) • Q (fun _ ↦ w)) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      hQ_bigO.const_smul_left (m : ℂ)
    have hdiff_m_bigO : (fun w : E ↦ f^[m] w - w) =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      (ih.isBigO.add hmQ_bigO).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
    have hpow_le_one : (fun w : E ↦ ‖w‖ ^ k) =O[𝓝 (0 : E)] (fun w : E ↦ ‖w‖) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with w hw
      rw [mem_ball_zero_iff] at hw
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k),
        Real.norm_of_nonneg (norm_nonneg w), one_mul]
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg w) hw.le (by omega : 1 ≤ k)
    have hfm_bigO : (fun w : E ↦ f^[m] w) =O[𝓝 0] (fun w : E ↦ ‖w‖) :=
      ((hdiff_m_bigO.trans hpow_le_one).add (isBigO_norm_right.2 (isBigO_refl _ _))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
    have hfm_tendsto : Tendsto (f^[m]) (𝓝 0) (𝓝 0) :=
      hfm_bigO.trans_tendsto (continuous_norm.tendsto' 0 0 norm_zero)
    have hE1_comp :
        (fun w : E ↦ f (f^[m] w) - (f^[m] w + Q (fun _ ↦ f^[m] w)))
          =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      (hf1.comp_tendsto hfm_tendsto).trans_isBigO (hfm_bigO.norm_left.pow k)
    have hQ_diff :
        (fun w : E ↦ Q (fun _ ↦ f^[m] w) - Q (fun _ ↦ w))
          =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) := by
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := hfm_bigO.exists_pos
      obtain ⟨C₂, hC₂_pos, hC₂⟩ := hdiff_m_bigO.exists_pos
      rw [isBigOWith_iff] at hC₁ hC₂
      let M₁ : ℝ := max C₁ 1
      have hM₁_pos : 0 < M₁ := lt_max_of_lt_right zero_lt_one
      let L : ℝ := (‖Q‖ + 1) * (k : ℝ) * M₁ ^ (k - 1) * C₂
      have hL_pos : 0 < L := by positivity
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hC₁, hC₂,
        Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hε hL_pos))] with w hw1 hw2 hwb
      rw [mem_ball_zero_iff] at hwb
      have hw_le_one : ‖w‖ ≤ 1 := (hwb.trans_le (min_le_left _ _)).le
      have hwL : L * ‖w‖ ≤ ε := by
        nlinarith [(lt_div_iff₀ hL_pos).mp (hwb.trans_le (min_le_right _ _))]
      rw [Real.norm_of_nonneg (norm_nonneg w)] at hw1
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) k)] at hw2 ⊢
      have hlip := Q.norm_image_sub_le (fun _ ↦ f^[m] w) (fun _ ↦ w)
      simp only [Fintype.card_fin] at hlip
      have hmax_le : max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ≤ M₁ * ‖w‖ :=
        max_le ((pi_norm_const_le (f^[m] w)).trans
            (hw1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (norm_nonneg w))))
          ((pi_norm_const_le w).trans
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (le_max_right C₁ 1) (norm_nonneg w)))
      have hsub_pi : ‖(fun _ : Fin k ↦ f^[m] w) - (fun _ : Fin k ↦ w)‖ ≤ C₂ * ‖w‖ ^ k :=
        (pi_norm_const_le (f^[m] w - w)).trans hw2
      have hmax_nonneg : 0 ≤ max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ :=
        le_max_of_le_left (norm_nonneg _)
      have hpow_max : max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ^ (k - 1) ≤
          (M₁ * ‖w‖) ^ (k - 1) := pow_le_pow_left₀ hmax_nonneg hmax_le (k - 1)
      have hpow_w_le : ‖w‖ ^ (k - 1) ≤ ‖w‖ := by
        simpa only [pow_one] using
          pow_le_pow_of_le_one (norm_nonneg w) hw_le_one (by omega : 1 ≤ k - 1)
      calc ‖Q (fun _ ↦ f^[m] w) - Q (fun _ ↦ w)‖
        _ ≤ ‖Q‖ * (k : ℝ) * max ‖fun _ : Fin k ↦ f^[m] w‖ ‖fun _ : Fin k ↦ w‖ ^ (k - 1) *
              ‖(fun _ : Fin k ↦ f^[m] w) - (fun _ : Fin k ↦ w)‖ := hlip
        _ ≤ ((‖Q‖ + 1) * (k : ℝ)) * (M₁ * ‖w‖) ^ (k - 1) * (C₂ * ‖w‖ ^ k) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k))
              hpow_max (pow_nonneg hmax_nonneg _) (by positivity))
              hsub_pi (norm_nonneg _) (by positivity)
        _ = (L * ‖w‖ ^ (k - 1)) * ‖w‖ ^ k := by rw [mul_pow]; dsimp only [L]; ring
        _ ≤ (L * ‖w‖) * ‖w‖ ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_w_le hL_pos.le)
              (pow_nonneg (norm_nonneg w) k)
        _ ≤ ε * ‖w‖ ^ k := mul_le_mul_of_nonneg_right hwL (pow_nonneg (norm_nonneg w) k)
    refine ((hE1_comp.add hQ_diff).add ih).congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_smul, one_smul]
    abel

private lemma cartan_eventuallyEq_id_zero [CompleteSpace E]
    {Ω₀ : Set E} {F : E → E}
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_open : IsOpen Ω₀) (h0_mem : (0 : E) ∈ Ω₀)
    (hF_an : AnalyticOnNhd ℂ F Ω₀) (hF_maps : MapsTo F Ω₀ Ω₀)
    (hF0 : F 0 = 0) (hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E) :
    F =ᶠ[𝓝 0] id := by
  obtain ⟨P, r, hP⟩ := hF_an 0 h0_mem
  obtain ⟨r_open, hr_open_pos, hr_ball_Ω₀⟩ := Metric.isOpen_iff.mp hΩ₀_open 0 h0_mem
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  let ρ : ℝ := min r_open (r₁ : ℝ)
  have hρ_pos : 0 < ρ := lt_min hr_open_pos (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₁_pos))
  have hball_Ω₀ : ball (0 : E) ρ ⊆ Ω₀ := (ball_subset_ball (min_le_left _ _)).trans hr_ball_Ω₀
  have hP0 : ∀ v : Fin 0 → E, P 0 v = 0 := fun v ↦ by rw [hP.coeff_zero v, hF0]
  have hP1 : ∀ w : E, P 1 (fun _ ↦ w) = w := fun w ↦ by
    have happ := DFunLike.congr_fun (hP.hasFPowerSeriesAt.fderiv_eq.symm.trans hF_fderiv) w
    rw [continuousMultilinearCurryFin1_apply, ContinuousLinearMap.id_apply] at happ
    have hsnoc : Fin.snoc (0 : Fin 0 → E) w = fun _ : Fin 1 ↦ w :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rwa [hsnoc] at happ
  have hPn_zero : ∀ n ≥ 2, ∀ v : E, P n (fun _ ↦ v) = 0 := by
    by_contra hnot
    push Not at hnot
    classical
    have hex : ∃ n, 2 ≤ n ∧ ∃ v : E, P n (fun _ ↦ v) ≠ 0 := hnot
    let k : ℕ := Nat.find hex
    have hk_spec : 2 ≤ k ∧ ∃ v : E, P k (fun _ ↦ v) ≠ 0 := Nat.find_spec hex
    have hk_ge : 2 ≤ k := hk_spec.1
    have hk_min : ∀ j, 2 ≤ j → j < k → ∀ v : E, P j (fun _ ↦ v) = 0 := fun j hj2 hjk v ↦ by
      by_contra hjv; exact Nat.find_min hex hjk ⟨hj2, v, hjv⟩
    obtain ⟨v₀, hv₀_ne⟩ := hk_spec.2
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      apply hv₀_ne
      rw [h0]
      exact (P k).map_coord_zero (⟨0, by omega⟩ : Fin k) rfl
    let scale : ℝ := ρ / (4 * ‖v₀‖)
    have hscale_pos : 0 < scale := div_pos hρ_pos (by positivity)
    let v : E := (scale : ℂ) • v₀
    have hv_norm : ‖v‖ < ρ / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
      calc ρ / (4 * ‖v₀‖) * ‖v₀‖ = ρ / 4 := by field_simp
        _ < ρ / 2 := by linarith
    have hPk_v_ne : P k (fun _ ↦ v) ≠ 0 := by
      have hsmul : P k (fun _ ↦ v) = ((scale : ℂ) ^ k) • P k (fun _ ↦ v₀) := by
        rw [(show (fun _ : Fin k ↦ v) = fun _ : Fin k ↦ (scale : ℂ) • v₀ from rfl),
          (P k).map_smul_univ]
        simp
      rw [hsmul]
      exact smul_ne_zero (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hscale_pos.ne')) hv₀_ne
    have hpartial : ∀ w : E, P.partialSum (k + 1) w = w + P k (fun _ ↦ w) := fun w ↦ by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      congr 1
      have hsplit : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert]
      · have hIco : ∑ j ∈ Finset.Ico 2 k, P j (fun _ ↦ w) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hk_min j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 w
        rw [hP0, zero_add, hP1, hIco, add_zero]
      · simp
      · simp
    have hF_little : (fun w : E ↦ F w - (w + P k (fun _ ↦ w))) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) :=
      ((hP.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (k + 1)).trans_isLittleO
        (isLittleO_norm_pow_succ k)).congr'
        (Eventually.of_forall fun w ↦ by dsimp only; rw [zero_add, hpartial w]) EventuallyEq.rfl
    obtain ⟨M, hM⟩ := hΩ₀_bdd.subset_closedBall 0
    have hiter_maps : ∀ m : ℕ, MapsTo (F^[m]) Ω₀ Ω₀ := fun m ↦ hF_maps.iterate m
    have h_cauchy : ∀ m : ℕ, (m : ℝ) * ‖P k (fun _ ↦ v)‖ ≤ M := fun m ↦ by
      let hm_slice : ℂ → E := fun ζ ↦ F^[m] (ζ • v)
      have hF_iter_an : AnalyticOnNhd ℂ (F^[m]) Ω₀ := by
        induction m with
        | zero => exact analyticOnNhd_id
        | succ m ihm =>
          intro z hz; rw [Function.iterate_succ']; exact (hF_an _ (hiter_maps m hz)).comp (ihm z hz)
      have hζv_Ω₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ • v ∈ Ω₀ := fun ζ hζ ↦ by
        rw [mem_closedBall_zero_iff] at hζ
        apply hball_Ω₀
        rw [mem_ball_zero_iff, norm_smul]
        calc ‖ζ‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg v)
          _ < ρ := by linarith
      have hslice_diff : DifferentiableOn ℂ hm_slice (closedBall 0 1) := fun ζ hζ ↦
        ((hF_iter_an _ (hζv_Ω₀ ζ hζ)).differentiableAt.comp ζ
          (differentiableAt_id.smul_const v)).differentiableWithinAt
      have hslice_bound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖hm_slice ζ‖ ≤ M := fun ζ hζ ↦ by
        simpa [mem_closedBall_zero_iff] using hM (hiter_maps m (hζv_Ω₀ ζ hζ))
      have hiter_o := iterate_isLittleO_expansion hk_ge hF_little m
      have hlin_tendsto : Tendsto (fun ζ : ℂ ↦ ζ • v) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)
      have hnorm_smul_bigO : (fun ζ : ℂ ↦ ‖ζ • v‖ ^ k) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
        isBigO_iff.mpr ⟨‖v‖ ^ k, Eventually.of_forall fun ζ ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k),
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) k),
            norm_smul, mul_pow, mul_comm (‖ζ‖ ^ k)]⟩
      have hslice_asymp :
          (fun ζ : ℂ ↦ hm_slice ζ - (ζ • v + (ζ ^ k) • ((m : ℂ) • P k (fun _ ↦ v))))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
        ((hiter_o.comp_tendsto hlin_tendsto).trans_isBigO hnorm_smul_bigO).congr'
          (Eventually.of_forall fun ζ ↦ by
            dsimp only [hm_slice, Function.comp_def]
            have hsmul_P : P k (fun _ ↦ ζ • v) = (ζ ^ k) • P k (fun _ ↦ v) := by
              rw [(P k).map_smul_univ]; simp
            rw [hsmul_P, smul_comm (m : ℂ) (ζ ^ k)]) EventuallyEq.rfl
      simpa [norm_smul, Complex.norm_natCast] using
        isLittleO_cauchy_coeff_bound hk_ge hslice_diff hslice_bound hslice_asymp
    have hPk_pos : 0 < ‖P k (fun _ ↦ v)‖ := norm_pos_iff.mpr hPk_v_ne
    obtain ⟨m, hm⟩ := exists_nat_gt (M / ‖P k (fun _ ↦ v)‖)
    linarith [(div_lt_iff₀ hPk_pos).mp hm, h_cauchy m]
  filter_upwards [Metric.eball_mem_nhds (0 : E) hr₁_pos] with w hw
  have hsum := hP.hasSum (Metric.eball_subset_eball hr₁_lt.le hw)
  rw [zero_add] at hsum
  have hs := hasSum_single (f := fun n : ℕ ↦ P n (fun _ ↦ w)) 1 fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hP0 _
    · exact hPn_zero n (by omega) w
  rw [hP1 w] at hs
  exact hsum.unique hs

/-- **Cartan's Uniqueness Theorem** on complex Banach spaces: if `Ω ⊆ E` is a bounded connected open
set, `p ∈ Ω`, and `f : E → E` is complex-analytic on a neighborhood of each point of `Ω` with
`MapsTo f Ω Ω`, `f p = p`, and `fderiv ℂ f p = ContinuousLinearMap.id ℂ E`, then `f z = z` for all
`z ∈ Ω`. -/
theorem cartan_uniqueness [CompleteSpace E]
    {Ω : Set E} {p : E} {f : E → E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) (hΩ_open : IsOpen Ω)
    (hp : p ∈ Ω) (hf_an : AnalyticOnNhd ℂ f Ω) (hf_maps : MapsTo f Ω Ω)
    (hfp : f p = p) (hfderiv : fderiv ℂ f p = ContinuousLinearMap.id ℂ E) :
    EqOn f id Ω := by
  let Ω₀ : Set E := (fun w ↦ p + w) ⁻¹' Ω
  let F : E → E := fun w ↦ f (p + w) - p
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall p
    exact (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun w hw ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hR hw
  have hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E := by
    have h1 : HasFDerivAt (fun w : E ↦ p + w) (ContinuousLinearMap.id ℂ E) 0 := by
      simpa using (hasFDerivAt_id (0 : E)).const_add p
    have h2 : HasFDerivAt f (fderiv ℂ f p) (p + 0) := by
      rw [add_zero]; exact (hf_an p hp).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt F ((fderiv ℂ f p).comp (ContinuousLinearMap.id ℂ E)) 0 :=
      (h2.comp 0 h1).sub_const p
    rw [h3.fderiv, hfderiv, ContinuousLinearMap.id_comp]
  have hF_loc : F =ᶠ[𝓝 0] id :=
    cartan_eventuallyEq_id_zero hΩ₀_bdd (hΩ_open.preimage (continuous_const.add continuous_id))
      (by simpa [Ω₀] using hp)
      (fun w hw ↦ ((hf_an (p + w) hw).comp (analyticAt_const.add analyticAt_id)).sub
        analyticAt_const)
      (fun w hw ↦ by change p + (f (p + w) - p) ∈ Ω; rw [add_sub_cancel]; exact hf_maps hw)
      (by simp [F, hfp]) hF_fderiv
  have hf_loc : f =ᶠ[𝓝 p] id := by
    have hsub_t : Tendsto (fun z : E ↦ z - p) (𝓝 p) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' p 0 (sub_self p)
    filter_upwards [hsub_t.eventually hF_loc] with z hz
    dsimp only [F, id] at hz ⊢
    rw [add_comm p (z - p), sub_add_cancel] at hz
    exact (sub_eq_iff_eq_add.mp hz).trans (sub_add_cancel z p)
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hΩ_conn.isPreconnected hp hf_loc

/-- **Cartan's Uniqueness Theorem** (finite-dimensional specialization): on a finite-dimensional
complex normed space `E`, complex differentiability on `Ω` suffices in place of `AnalyticOnNhd`. -/
theorem cartan_uniqueness_of_finiteDimensional [FiniteDimensional ℂ E]
    {Ω : Set E} {p : E} {f : E → E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) (hΩ_open : IsOpen Ω)
    (hp : p ∈ Ω) (hf_diff : DifferentiableOn ℂ f Ω) (hf_maps : MapsTo f Ω Ω)
    (hfp : f p = p) (hfderiv : fderiv ℂ f p = ContinuousLinearMap.id ℂ E) :
    EqOn f id Ω := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact cartan_uniqueness hΩ_bdd hΩ_conn hΩ_open hp
    (hf_diff.analyticOnNhd_of_finiteDimensional hΩ_open) hf_maps hfp hfderiv

end CartanUniqueness

/-! ### Cartan's linearity theorem for circular domains -/

section CartanLinearity

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

private lemma eq_fderiv_zero_on_ball_of_circle_homog [CompleteSpace E₂]
    {f : E₁ → E₂} {r : ℝ} (hr : 0 < r)
    (hf_diff : DifferentiableOn ℂ f (ball 0 r))
    (hcirc_eq : ∀ w ∈ ball (0 : E₁) r, ∀ c : ℂ, ‖c‖ = 1 → f (c • w) = c • f w) :
    ∀ z ∈ ball (0 : E₁) r, f z = fderiv ℂ f 0 z := by
  intro z hz
  let h : ℂ → E₂ := fun ζ ↦ f (ζ • z)
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ • z ∈ ball (0 : E₁) r := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff] at hζ; rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul]
    calc ‖ζ‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg z)
      _ < r := by simpa using hz
  have hh_diff : DifferentiableOn ℂ h (closedBall 0 1) := fun ζ hζ ↦
    ((hf_diff.differentiableAt (isOpen_ball.mem_nhds (hmem ζ hζ))).comp ζ
      (differentiableAt_id.smul_const z)).differentiableWithinAt
  have hh_deriv : HasDerivAt h (fderiv ℂ f 0 z) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • z) := by
      rw [zero_smul]; exact (hf_diff.differentiableAt (ball_mem_nhds 0 hr)).hasFDerivAt
    have hsmul : HasDerivAt (fun ζ : ℂ ↦ ζ • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const z
    exact hf0.comp_hasDerivAt 0 hsmul
  let k : ℂ → E₂ := fun ζ ↦ h ζ - ζ • f z
  have hk_diff : DifferentiableOn ℂ k (closedBall 0 1) :=
    hh_diff.sub (differentiable_id.smul_const (f z)).differentiableOn
  have hk_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, k ζ = 0 := fun ζ hζ ↦ by
    have hnorm : ‖ζ‖ = 1 := by simpa using hζ
    dsimp only [k, h]; rw [hcirc_eq z hz ζ hnorm, sub_self]
  have hk_ball : ∀ w ∈ ball (0 : ℂ) 1, k w = 0 := fun w hw ↦ by
    have hcauchy := hk_diff.circleIntegral_sub_inv_smul hw
    have hcongr : EqOn (fun ζ : ℂ ↦ (ζ - w)⁻¹ • k ζ) (fun _ ↦ 0) (sphere (0 : ℂ) 1) :=
      fun ζ hζ ↦ by dsimp only; rw [hk_sphere ζ hζ, smul_zero]
    rw [circleIntegral.integral_congr zero_le_one hcongr] at hcauchy
    simp only [circleIntegral, smul_zero, intervalIntegral.integral_zero] at hcauchy
    exact (smul_eq_zero.mp hcauchy.symm).resolve_left two_pi_I_ne_zero
  have hid_smul : HasDerivAt (fun ζ : ℂ ↦ ζ • f z) (f z) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (f z)
  have hk_deriv0 : HasDerivAt k (fderiv ℂ f 0 z - f z) 0 := hh_deriv.sub hid_smul
  have hk_deriv_zero : HasDerivAt k 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : E₂)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hk_ball)
  exact (sub_eq_zero.mp (hk_deriv0.unique hk_deriv_zero)).symm

/-- **Cartan's Linearity Theorem for Circular Domains** on complex Banach spaces: if `Ω₁ ⊆ E₁` and
`Ω₂ ⊆ E₂` are open circular sets with `Ω₁` bounded and connected, `0 ∈ Ω₁`, and
`e : PartialBiholomorphism E₁ E₂` has source `Ω₁`, target `Ω₂`, complex-analytic forward and inverse
maps, and `e 0 = 0`, then `e z = fderiv ℂ e 0 z` for every `z ∈ Ω₁`, and the complex Jacobian
isomorphism `e.fderivEquiv` maps `Ω₁` bijectively onto `Ω₂`. -/
theorem cartan_linearity [CompleteSpace E₁] [CompleteSpace E₂]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} (e : PartialBiholomorphism E₁ E₂)
    (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_conn : IsConnected Ω₁)
    (hΩ₁_circ : IsCircular Ω₁)
    (hΩ₂_circ : IsCircular Ω₂)
    (h0₁ : (0 : E₁) ∈ Ω₁)
    (hsrc : e.source = Ω₁) (htgt : e.target = Ω₂)
    (he_an : AnalyticOnNhd ℂ e Ω₁) (hsym_an : AnalyticOnNhd ℂ e.symm Ω₂)
    (he0 : e 0 = 0) :
    (∀ z ∈ Ω₁, e z = fderiv ℂ e 0 z) ∧
      BijOn (e.fderivEquiv (hsrc.symm ▸ h0₁)) Ω₁ Ω₂ := by
  have hΩ₁_open : IsOpen Ω₁ := hsrc ▸ e.open_source
  have h0_src : (0 : E₁) ∈ e.source := hsrc.symm ▸ h0₁
  have hΩ₁_c := isCircular_iff.mp hΩ₁_circ
  have hΩ₂_c := isCircular_iff.mp hΩ₂_circ
  have hsym0 : e.symm 0 = 0 := by simpa only [he0] using e.left_inv h0_src
  have hcirc_homog : ∀ z ∈ Ω₁, ∀ c : ℂ, ‖c‖ = 1 → e (c • z) = c • e z := by
    intro z hz c hc
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hcinv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
    let Lc : E₁ →L[ℂ] E₁ := c • ContinuousLinearMap.id ℂ E₁
    let Lcinv : E₂ →L[ℂ] E₂ := c⁻¹ • ContinuousLinearMap.id ℂ E₂
    let F : E₁ → E₁ := fun x ↦ e.symm (c⁻¹ • e (c • x))
    have hF_maps : MapsTo F Ω₁ Ω₁ := fun x hx ↦
      hsrc ▸ e.map_target (htgt.symm ▸ hΩ₂_c
        (htgt ▸ e.map_source (hsrc.symm ▸ hΩ₁_c hx hc)) hcinv_norm)
    have hF_an : AnalyticOnNhd ℂ F Ω₁ := fun x hx ↦ by
      have hcx_Ω₁ : c • x ∈ Ω₁ := hΩ₁_c hx hc
      have hecx_Ω₂ : e (c • x) ∈ Ω₂ := htgt ▸ e.map_source (hsrc.symm ▸ hcx_Ω₁)
      have ha1 : AnalyticAt ℂ (fun y : E₁ ↦ c • y) x := Lc.analyticAt x
      have ha2 : AnalyticAt ℂ (e ∘ fun y : E₁ ↦ c • y) x := (he_an (c • x) hcx_Ω₁).comp ha1
      have ha3 : AnalyticAt ℂ (fun y : E₂ ↦ c⁻¹ • y) (e (c • x)) := Lcinv.analyticAt (e (c • x))
      have ha4 : AnalyticAt ℂ ((fun y : E₂ ↦ c⁻¹ • y) ∘ e ∘ fun y : E₁ ↦ c • y) x :=
        AnalyticAt.comp (g := fun y : E₂ ↦ c⁻¹ • y) (f := e ∘ fun y : E₁ ↦ c • y) ha3 ha2
      have ha5 : AnalyticAt ℂ e.symm (c⁻¹ • e (c • x)) :=
        hsym_an _ (hΩ₂_c hecx_Ω₂ hcinv_norm)
      exact AnalyticAt.comp (g := e.symm)
        (f := (fun y : E₂ ↦ c⁻¹ • y) ∘ e ∘ fun y : E₁ ↦ c • y) ha5 ha4
    have hF0 : F 0 = 0 := by simp [F, he0, hsym0]
    have hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E₁ := by
      have hd1 : HasFDerivAt (fun x : E₁ ↦ c • x) Lc 0 := Lc.hasFDerivAt
      have hd2 : HasFDerivAt e (fderiv ℂ e 0) (c • (0 : E₁)) := by
        rw [smul_zero]; exact (e.differentiableAt h0_src).hasFDerivAt
      have hd3 : HasFDerivAt (fun y : E₂ ↦ c⁻¹ • y) Lcinv (e (c • (0 : E₁))) := Lcinv.hasFDerivAt
      have hd4 : HasFDerivAt e.symm (fderiv ℂ e.symm 0) (c⁻¹ • e (c • (0 : E₁))) := by
        rw [smul_zero, he0, smul_zero]
        exact (e.differentiableAt_symm (he0 ▸ e.map_source h0_src)).hasFDerivAt
      have hdF : HasFDerivAt F
          ((fderiv ℂ e.symm 0).comp (Lcinv.comp ((fderiv ℂ e 0).comp Lc))) 0 :=
        hd4.comp 0 (hd3.comp 0 (hd2.comp 0 hd1))
      rw [hdF.fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Lc, Lcinv,
        FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      have hcomp := e.fderiv_symm_comp_fderiv h0_src
      rw [he0] at hcomp
      exact DFunLike.congr_fun hcomp v
    have hFz : e.symm (c⁻¹ • e (c • z)) = z :=
      cartan_uniqueness hΩ₁_bdd hΩ₁_conn hΩ₁_open h0₁ hF_an hF_maps hF0 hF_fderiv hz
    have hcinv_mem : c⁻¹ • e (c • z) ∈ e.target :=
      htgt.symm ▸ hΩ₂_c (htgt ▸ e.map_source (hsrc.symm ▸ hΩ₁_c hz hc)) hcinv_norm
    have happ := congrArg e hFz
    rw [e.right_inv hcinv_mem] at happ
    calc e (c • z) = c • (c⁻¹ • e (c • z)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • e z := by rw [happ]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ₁_open 0 h0₁
  have hball_eq : ∀ z ∈ ball (0 : E₁) r, e z = fderiv ℂ e 0 z :=
    eq_fderiv_zero_on_ball_of_circle_homog hr_pos
      (e.differentiableOn.mono (hr_sub.trans hsrc.symm.subset))
      fun w hw c hc ↦ hcirc_homog w (hr_sub hw) c hc
  have he_lin : ∀ z ∈ Ω₁, e z = fderiv ℂ e 0 z :=
    he_an.eqOn_of_preconnected_of_eventuallyEq ((fderiv ℂ e 0).analyticOnNhd Ω₁)
      hΩ₁_conn.isPreconnected h0₁ (Filter.eventually_of_mem (ball_mem_nhds 0 hr_pos) hball_eq)
  have hbij_e : BijOn e Ω₁ Ω₂ := by simpa only [hsrc, htgt] using e.bijOn
  refine ⟨he_lin, hbij_e.congr fun z hz ↦ ?_⟩
  rw [PartialBiholomorphism.fderivEquiv_apply, he_lin z hz]

/-- **Cartan's Linearity Theorem for Circular Domains** (finite-dimensional specialization): when
`E₁` and `E₂` are finite-dimensional over `ℂ`, analyticity is automatic from complex
differentiability of `e` and `e.symm`. -/
theorem cartan_linearity_of_finiteDimensional
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} (e : PartialBiholomorphism E₁ E₂)
    (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (hΩ₁_conn : IsConnected Ω₁)
    (hΩ₁_circ : IsCircular Ω₁)
    (hΩ₂_circ : IsCircular Ω₂)
    (h0₁ : (0 : E₁) ∈ Ω₁)
    (hsrc : e.source = Ω₁) (htgt : e.target = Ω₂)
    (he0 : e 0 = 0) :
    (∀ z ∈ Ω₁, e z = fderiv ℂ e 0 z) ∧
      BijOn (e.fderivEquiv (hsrc.symm ▸ h0₁)) Ω₁ Ω₂ := by
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace ℂ E₁
  have : CompleteSpace E₂ := FiniteDimensional.completeSpace ℂ E₂
  exact cartan_linearity e hΩ₁_bdd hΩ₁_conn hΩ₁_circ hΩ₂_circ h0₁ hsrc htgt
    ((hsrc ▸ e.differentiableOn).analyticOnNhd_of_finiteDimensional (hsrc ▸ e.open_source))
    ((htgt ▸ e.differentiableOn_symm).analyticOnNhd_of_finiteDimensional (htgt ▸ e.open_target))
    he0

end CartanLinearity

/-! ### Jet rigidity and unit-ball norm preservation -/

section RigidityAndBallIsometry

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Continuous `ℂ`-linear equivalences mapping `ball 0 1` bijectively onto `ball 0 1` preserve
norms everywhere. -/
theorem norm_eq_of_bijOn_ball (L : E₁ ≃L[ℂ] E₂)
    (hbij : BijOn L (ball (0 : E₁) 1) (ball (0 : E₂) 1)) (v : E₁) : ‖L v‖ = ‖v‖ := by
  have h1 : ‖L v‖ ≤ ‖v‖ :=
    (L.toContinuousLinearMap.le_of_opNorm_le
      (L.toContinuousLinearMap.opNorm_le_one_of_mapsTo_ball zero_lt_one hbij.mapsTo) v).trans_eq
      (one_mul _)
  refine le_antisymm h1 ?_
  have hsymm_maps : MapsTo L.symm.toContinuousLinearMap (ball (0 : E₂) 1) (ball (0 : E₁) 1) :=
    fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn hw
      simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using hu
  have h2 := (L.symm.toContinuousLinearMap.le_of_opNorm_le
    (L.symm.toContinuousLinearMap.opNorm_le_one_of_mapsTo_ball zero_lt_one hsymm_maps)
    (L v)).trans_eq (one_mul _)
  simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using h2

/-- **Jet Rigidity of Partial Biholomorphisms** on complex Banach spaces: if `e₁, e₂` are partial
biholomorphisms from a connected open set `U ⊆ E₁` onto a bounded open set `Ω ⊆ E₂` with complex-
analytic forward and inverse maps, and `e₁ p = e₂ p` and `fderiv ℂ e₁ p = fderiv ℂ e₂ p` at some
`p ∈ U`, then `EqOn e₁ e₂ U`. -/
theorem PartialBiholomorphism.eqOn_of_fderiv_eq [CompleteSpace E₂]
    {U : Set E₁} {Ω : Set E₂} {p : E₁}
    (e₁ e₂ : PartialBiholomorphism E₁ E₂)
    (hU_conn : IsConnected U) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsrc₁ : e₁.source = U) (htgt₁ : e₁.target = Ω)
    (hsrc₂ : e₂.source = U) (htgt₂ : e₂.target = Ω)
    (he₁_an : AnalyticOnNhd ℂ e₁ U) (hsym₂_an : AnalyticOnNhd ℂ e₂.symm Ω)
    (hp : p ∈ U) (hp_eq : e₁ p = e₂ p) (hfderiv_eq : fderiv ℂ e₁ p = fderiv ℂ e₂ p) :
    EqOn e₁ e₂ U := by
  have hΩ_open : IsOpen Ω := htgt₁ ▸ e₁.open_target
  have hΩ_conn : IsConnected Ω := by
    have himg : e₁ '' U = Ω := by
      simpa only [hsrc₁, htgt₁] using e₁.image_source_eq_target
    rw [← himg]; exact hU_conn.image e₁ (hsrc₁ ▸ e₁.continuousOn)
  let q : E₂ := e₁ p
  have hq_Ω : q ∈ Ω := htgt₁ ▸ e₁.map_source (hsrc₁.symm ▸ hp)
  have hsym₂_q : e₂.symm q = p := by
    dsimp only [q]; rw [hp_eq]; exact e₂.left_inv (hsrc₂.symm ▸ hp)
  let h : E₂ → E₂ := e₁ ∘ e₂.symm
  have hh_maps : MapsTo h Ω Ω := fun w hw ↦
    htgt₁ ▸ e₁.map_source (hsrc₁.symm ▸ (hsrc₂ ▸ e₂.map_target (htgt₂.symm ▸ hw)))
  have hh_an : AnalyticOnNhd ℂ h Ω := fun w hw ↦
    (he₁_an _ (hsrc₂ ▸ e₂.map_target (htgt₂.symm ▸ hw))).comp (hsym₂_an w hw)
  have hhq : h q = q := by simp [h, hsym₂_q, q]
  have hh_fderiv : fderiv ℂ h q = ContinuousLinearMap.id ℂ E₂ := by
    have hd_sym : HasFDerivAt e₂.symm (fderiv ℂ e₂.symm q) q :=
      (e₂.differentiableAt_symm (htgt₂.symm ▸ hq_Ω)).hasFDerivAt
    have hd_e₁ : HasFDerivAt e₁ (fderiv ℂ e₁ p) (e₂.symm q) := by
      rw [hsym₂_q]; exact (e₁.differentiableAt (hsrc₁.symm ▸ hp)).hasFDerivAt
    rw [(hd_e₁.comp q hd_sym).fderiv, hfderiv_eq]
    simpa only [q, hp_eq] using e₂.fderiv_comp_fderiv_symm (hsrc₂.symm ▸ hp)
  have hh_id : EqOn h id Ω :=
    cartan_uniqueness hΩ_bdd hΩ_conn hΩ_open hq_Ω hh_an hh_maps hhq hh_fderiv
  intro z hz
  have hz_eq := hh_id (htgt₂ ▸ e₂.map_source (hsrc₂.symm ▸ hz))
  dsimp only [h, Function.comp_apply, id_eq] at hz_eq
  rwa [e₂.left_inv (hsrc₂.symm ▸ hz)] at hz_eq

/-- **Jet Rigidity of Partial Biholomorphisms** (finite-dimensional specialization). -/
theorem PartialBiholomorphism.eqOn_of_fderiv_eq_of_finiteDimensional
    [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]
    {U : Set E₁} {Ω : Set E₂} {p : E₁}
    (e₁ e₂ : PartialBiholomorphism E₁ E₂)
    (hU_conn : IsConnected U) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsrc₁ : e₁.source = U) (htgt₁ : e₁.target = Ω)
    (hsrc₂ : e₂.source = U) (htgt₂ : e₂.target = Ω)
    (hp : p ∈ U) (hp_eq : e₁ p = e₂ p) (hfderiv_eq : fderiv ℂ e₁ p = fderiv ℂ e₂ p) :
    EqOn e₁ e₂ U := by
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace ℂ E₁
  have : CompleteSpace E₂ := FiniteDimensional.completeSpace ℂ E₂
  exact e₁.eqOn_of_fderiv_eq e₂ hU_conn hΩ_bdd hsrc₁ htgt₁ hsrc₂ htgt₂
    ((hsrc₁ ▸ e₁.differentiableOn).analyticOnNhd_of_finiteDimensional (hsrc₁ ▸ e₁.open_source))
    ((htgt₂ ▸ e₂.differentiableOn_symm).analyticOnNhd_of_finiteDimensional (htgt₂ ▸ e₂.open_target))
    hp hp_eq hfderiv_eq

/-- **Origin-Fixing Open Unit Ball Automorphisms Are Linear Isometries** (complex Banach spaces):
if `e : PartialBiholomorphism E E` is a complex-analytic automorphism of `ball (0 : E) 1` fixing
`0`, then `e z = fderiv ℂ e 0 z` on `ball 0 1` and `‖fderiv ℂ e 0 v‖ = ‖v‖` for all `v : E`. -/
theorem ball_automorphism_eq_fderiv_and_norm [CompleteSpace E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1)
    (he_an : AnalyticOnNhd ℂ e (ball (0 : E) 1))
    (hsym_an : AnalyticOnNhd ℂ e.symm (ball (0 : E) 1))
    (he0 : e 0 = 0) :
    (∀ z ∈ ball (0 : E) 1, e z = fderiv ℂ e 0 z) ∧ ∀ v : E, ‖fderiv ℂ e 0 v‖ = ‖v‖ := by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hconn : IsConnected (ball (0 : E) 1) :=
    ⟨⟨0, h0⟩, (convex_ball (0 : E) 1).isPreconnected⟩
  have hcirc : IsCircular (ball (0 : E) 1) := isCircular_iff.mpr fun _ hz _ hc ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_smul, hc, one_mul]
  obtain ⟨hlin, hbij⟩ := cartan_linearity e isBounded_ball hconn hcirc hcirc h0 hsrc htgt
    he_an hsym_an he0
  refine ⟨hlin, fun v ↦ ?_⟩
  simpa only [PartialBiholomorphism.fderivEquiv_apply] using
    norm_eq_of_bijOn_ball (e.fderivEquiv (hsrc.symm ▸ h0)) hbij v

/-- **Origin-Fixing Open Unit Ball Automorphisms** (finite-dimensional specialization). -/
theorem ball_automorphism_eq_fderiv_and_norm_of_finiteDimensional [FiniteDimensional ℂ E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1) (he0 : e 0 = 0) :
    (∀ z ∈ ball (0 : E) 1, e z = fderiv ℂ e 0 z) ∧ ∀ v : E, ‖fderiv ℂ e 0 v‖ = ‖v‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact ball_automorphism_eq_fderiv_and_norm e hsrc htgt
    ((hsrc ▸ e.differentiableOn).analyticOnNhd_of_finiteDimensional isOpen_ball)
    ((htgt ▸ e.differentiableOn_symm).analyticOnNhd_of_finiteDimensional isOpen_ball) he0

/-- Surjective `ℂ`-linear isometry `E ≃ₗᵢ[ℂ] E` induced by the Fréchet derivative at `0` of an
origin-fixing complex-analytic automorphism `e` of `ball (0 : E) 1`. -/
noncomputable def ballOriginLinearIsometryEquiv [CompleteSpace E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1)
    (he_an : AnalyticOnNhd ℂ e (ball (0 : E) 1))
    (hsym_an : AnalyticOnNhd ℂ e.symm (ball (0 : E) 1)) (he0 : e 0 = 0) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := (e.fderivEquiv (hsrc.symm ▸ mem_ball_self zero_lt_one)).toLinearEquiv
  norm_map' v := by
    change ‖e.fderivEquiv (hsrc.symm ▸ mem_ball_self zero_lt_one) v‖ = ‖v‖
    rw [PartialBiholomorphism.fderivEquiv_apply]
    exact (ball_automorphism_eq_fderiv_and_norm e hsrc htgt he_an hsym_an he0).2 v

/-- Evaluation of `Complex.ballOriginLinearIsometryEquiv` equals `fderiv ℂ e 0`. -/
@[simp] lemma ballOriginLinearIsometryEquiv_apply [CompleteSpace E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1)
    (he_an : AnalyticOnNhd ℂ e (ball (0 : E) 1))
    (hsym_an : AnalyticOnNhd ℂ e.symm (ball (0 : E) 1)) (he0 : e 0 = 0) (v : E) :
    ballOriginLinearIsometryEquiv e hsrc htgt he_an hsym_an he0 v = fderiv ℂ e 0 v := by
  exact PartialBiholomorphism.fderivEquiv_apply e (hsrc.symm ▸ mem_ball_self zero_lt_one) v

/-- Evaluation of the inverse of `Complex.ballOriginLinearIsometryEquiv` equals
`fderiv ℂ e.symm (e 0)`. -/
@[simp] lemma ballOriginLinearIsometryEquiv_symm_apply [CompleteSpace E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1)
    (he_an : AnalyticOnNhd ℂ e (ball (0 : E) 1))
    (hsym_an : AnalyticOnNhd ℂ e.symm (ball (0 : E) 1)) (he0 : e 0 = 0) (w : E) :
    (ballOriginLinearIsometryEquiv e hsrc htgt he_an hsym_an he0).symm w =
      fderiv ℂ e.symm (e 0) w := by
  exact PartialBiholomorphism.fderivEquiv_symm_apply e (hsrc.symm ▸ mem_ball_self zero_lt_one) w

/-- Surjective `ℂ`-linear isometry `E ≃ₗᵢ[ℂ] E` induced by an origin-fixing partial biholomorphism
of `ball (0 : E) 1` on a finite-dimensional complex normed space `E`. -/
noncomputable def ballOriginLinearIsometryEquivOfFiniteDimensional [FiniteDimensional ℂ E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1) (he0 : e 0 = 0) :
    E ≃ₗᵢ[ℂ] E :=
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  ballOriginLinearIsometryEquiv e hsrc htgt
    ((hsrc ▸ e.differentiableOn).analyticOnNhd_of_finiteDimensional isOpen_ball)
    ((htgt ▸ e.differentiableOn_symm).analyticOnNhd_of_finiteDimensional isOpen_ball) he0

/-- Evaluation of `Complex.ballOriginLinearIsometryEquivOfFiniteDimensional` equals
`fderiv ℂ e 0`. -/
@[simp] lemma ballOriginLinearIsometryEquivOfFiniteDimensional_apply [FiniteDimensional ℂ E]
    (e : PartialBiholomorphism E E)
    (hsrc : e.source = ball (0 : E) 1) (htgt : e.target = ball (0 : E) 1)
    (he0 : e 0 = 0) (v : E) :
    ballOriginLinearIsometryEquivOfFiniteDimensional e hsrc htgt he0 v = fderiv ℂ e 0 v := by
  simp [ballOriginLinearIsometryEquivOfFiniteDimensional]

end RigidityAndBallIsometry

/-! ### Poincaré's biholomorphic inequivalence theorem -/

section PoincareTheorem

/-- Explicit `ℂ`-linear isometry equivalence `EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] (Fin n → ℂ)` when
`n ≤ 1`. -/
noncomputable def euclideanBallLinearIsometryEquivOfLeOne {n : ℕ} (hn : n ≤ 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] (Fin n → ℂ) where
  toLinearEquiv := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  norm_map' x := by
    interval_cases n
    · simp [Subsingleton.elim x 0]
    · rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one]
      rw [Real.sqrt_sq (norm_nonneg _)]
      refine le_antisymm ?_ (norm_le_pi_norm x.ofLp 0)
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x.ofLp 0))).2 fun i ↦ by
        rw [Subsingleton.elim i 0]; exact le_rfl

/-- Coordinate evaluation of `Complex.euclideanBallLinearIsometryEquivOfLeOne`. -/
@[simp] lemma euclideanBallLinearIsometryEquivOfLeOne_apply {n : ℕ} (hn : n ≤ 1)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    euclideanBallLinearIsometryEquivOfLeOne hn x i = x i := by rfl

/-- Coordinate evaluation of the inverse of `Complex.euclideanBallLinearIsometryEquivOfLeOne`. -/
@[simp] lemma euclideanBallLinearIsometryEquivOfLeOne_symm_apply {n : ℕ} (hn : n ≤ 1)
    (y : Fin n → ℂ) (i : Fin n) :
    (euclideanBallLinearIsometryEquivOfLeOne hn).symm y i = y i := by rfl

/-- Image of `ball 0 1` under `euclideanBallLinearIsometryEquivOfLeOne` is `ball 0 1`. -/
theorem image_euclideanBallLinearIsometryEquivOfLeOne_ball {n : ℕ} (hn : n ≤ 1) :
    euclideanBallLinearIsometryEquivOfLeOne hn '' ball (0 : EuclideanSpace ℂ (Fin n)) 1 =
      ball (0 : Fin n → ℂ) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.mp hx
  · intro hy
    refine ⟨(euclideanBallLinearIsometryEquivOfLeOne hn).symm y, ?_,
      (euclideanBallLinearIsometryEquivOfLeOne hn).apply_symm_apply y⟩
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.mp hy

/-- **Poincaré's Theorem (low-dimensional equivalence, `n ≤ 1`)**: when `n ≤ 1`, the open Euclidean
unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the open unit polydisc
`ball (0 : Fin n → ℂ) 1` are biholomorphically equivalent. -/
theorem isBiholomorphicEquiv_euclidean_ball_pi_ball_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsBiholomorphicEquiv
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball (0 : Fin n → ℂ) 1) := by
  let L := (euclideanBallLinearIsometryEquivOfLeOne hn).toContinuousLinearEquiv
  have himg : L '' ball (0 : EuclideanSpace ℂ (Fin n)) 1 = ball (0 : Fin n → ℂ) 1 :=
    image_euclideanBallLinearIsometryEquivOfLeOne_ball hn
  rw [← himg]; exact L.isBiholomorphicEquiv_image _

/-- **Poincaré's Biholomorphic Inequivalence Theorem (`2 ≤ n`)**: for every `2 ≤ n`, the open
Euclidean unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the open unit polydisc
`ball (0 : Fin n → ℂ) 1` are not biholomorphically equivalent. -/
theorem not_isBiholomorphicEquiv_euclidean_ball_pi_ball {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsBiholomorphicEquiv
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball (0 : Fin n → ℂ) 1) := by
  intro hequiv
  rw [isBiholomorphicEquiv_iff] at hequiv
  obtain ⟨f, hf_on⟩ := hequiv
  rw [isBiholomorphicOn_iff] at hf_on
  obtain ⟨hf_diff, hbij, g, hg_diff, hleft, hright⟩ := hf_on
  have hg_maps : MapsTo g (ball (0 : Fin n → ℂ) 1) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    fun w hw ↦ by obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa only [hleft hz] using hz
  let e₀ : PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (Fin n → ℂ) :=
    PartialBiholomorphism.mkOfOpen f g
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball (0 : Fin n → ℂ) 1)
      isOpen_ball isOpen_ball hbij.mapsTo hg_maps hleft hright hf_diff hg_diff
  have h0_B : (0 : EuclideanSpace ℂ (Fin n)) ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mem_ball_self zero_lt_one
  let φ := polydiscMoebiusPartialBiholomorphism (f 0) (hbij.mapsTo h0_B)
  let e := e₀.trans φ
  have h_match : e₀.target = φ.source := by simp [e₀, φ]
  have he_src : e.source = ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    dsimp only [e]
    rw [PartialBiholomorphism.trans_source_of_eq e₀ φ h_match]
    simp [e₀]
  have he_tgt : e.target = ball (0 : Fin n → ℂ) 1 := by
    dsimp only [e]
    rw [PartialBiholomorphism.trans_target_of_eq e₀ φ h_match]
    simp [φ]
  have hB_conn : IsConnected (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ⟨⟨0, h0_B⟩, (convex_ball (0 : EuclideanSpace ℂ (Fin n)) 1).isPreconnected⟩
  have hB_circ : IsCircular (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCircular_iff.mpr fun _ hz _ hc ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_smul, hc, one_mul]
  have hD_circ : IsCircular (ball (0 : Fin n → ℂ) 1) :=
    isCircular_iff.mpr fun _ hw _ hc ↦ by
      rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_smul, hc, one_mul]
  obtain ⟨-, hL_bij⟩ := cartan_linearity_of_finiteDimensional e isBounded_ball hB_conn
    hB_circ hD_circ h0_B he_src he_tgt (by simp [e, φ, e₀])
  let L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) := e.fderivEquiv (he_src.symm ▸ h0_B)
  have hiso : ∀ v : EuclideanSpace ℂ (Fin n), ‖L v‖ = ‖v‖ := norm_eq_of_bijOn_ball L hL_bij
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  let b₀ : Fin n → ℂ := Pi.single i₀ 1
  let b₁ : Fin n → ℂ := Pi.single i₁ 1
  have hb₀_norm : ‖b₀‖ = 1 := by simp [b₀, Pi.norm_single]
  have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁, Pi.norm_single]
  have hcomb_norm : ∀ c : ℂ, ‖c‖ = 1 → ‖b₀ + c • b₁‖ = 1 := fun c hc ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
    · by_cases hj0 : j = i₀
      · subst hj0; simp [b₀, b₁, hi]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [b₀, b₁, hi.symm, hc]
        · simp [b₀, b₁, hj0, hj1]
    · calc (1 : ℝ) = ‖(b₀ + c • b₁) i₀‖ := by simp [b₀, b₁, hi]
        _ ≤ ‖b₀ + c • b₁‖ := norm_le_pi_norm (b₀ + c • b₁) i₀
  have hadd_norm : ‖b₀ + b₁‖ = 1 := by simpa using hcomb_norm 1 norm_one
  have hsub_norm : ‖b₀ - b₁‖ = 1 := by
    simpa [sub_eq_add_neg] using hcomb_norm (-1) (by simp)
  let u₀ : EuclideanSpace ℂ (Fin n) := L.symm b₀
  let u₁ : EuclideanSpace ℂ (Fin n) := L.symm b₁
  have hu₀ : ‖u₀‖ = 1 := by rw [← hiso u₀, L.apply_symm_apply, hb₀_norm]
  have hu₁ : ‖u₁‖ = 1 := by rw [← hiso u₁, L.apply_symm_apply, hb₁_norm]
  have hu_add : ‖u₀ + u₁‖ = 1 := by
    rw [← hiso (u₀ + u₁), map_add, L.apply_symm_apply, L.apply_symm_apply, hadd_norm]
  have hu_sub : ‖u₀ - u₁‖ = 1 := by
    rw [← hiso (u₀ - u₁), map_sub, L.apply_symm_apply, L.apply_symm_apply, hsub_norm]
  have hpara := parallelogram_law_with_norm ℝ u₀ u₁
  rw [hu₀, hu₁, hu_add, hu_sub] at hpara
  norm_num at hpara

/-- Complete dimension classification for Poincaré's ball-vs.-polydisc problem: the open Euclidean
unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1` and the open unit polydisc
`ball (0 : Fin n → ℂ) 1` are biholomorphically equivalent if and only if `n ≤ 1`. -/
theorem isBiholomorphicEquiv_euclidean_ball_pi_ball_iff {n : ℕ} :
    IsBiholomorphicEquiv
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball (0 : Fin n → ℂ) 1) ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, isBiholomorphicEquiv_euclidean_ball_pi_ball_of_le_one⟩
  by_contra hn
  exact not_isBiholomorphicEquiv_euclidean_ball_pi_ball (by omega) h

end PoincareTheorem

end Complex
