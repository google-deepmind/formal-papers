module

public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Circular Parseval Identity, Clunie's Method, and Robertson's Starlike Coefficient Bound

This module develops the concentric-circle $L^2$ orthogonality, Bessel inequality, and Parseval
identity for holomorphic functions on the open unit disc `Metric.ball (0 : ℂ) 1`, establishes
Clunie's subordination-product coefficient inequality (J. Clunie, *J. London Math. Soc.* 34
(1959), 215–216), and deduces Robertson's sharp Taylor coefficient bound for the class
`Complex.IsStarlikeOfOrder α` (`0 ≤ α`) together with Nevanlinna's bound `‖a_n‖ ≤ n` at `α = 0`
(M. S. Robertson, *Ann. of Math.* 37 (1936), 374–408) and sharpness witnesses on
`Complex.koebeFun` and `Complex.ruscheweyhKernel`.

## Main declarations

- `Complex.circleAverage_norm_sum_pow_sq`,
  `Complex.sum_norm_taylorCoeffZero_sq_mul_pow_le_circleAverage`,
  `Complex.circleParseval_hasSum_norm_sq`,
  `Complex.circleParseval_summable_norm_sq`,
  `Complex.circleAverage_norm_sq_eq_tsum_norm_taylorCoeffZero_sq_mul_pow`: concentric-circle
  polynomial $L^2$ identity, Bessel's inequality, and Parseval's identity on `Metric.ball 0 1`.
- `Complex.sum_norm_taylorCoeffZero_sq_le_of_eqOn_schwarz_mul`,
  `Complex.norm_taylorCoeffZero_sq_le_sum_Icc_sub_of_eqOn_schwarz_mul`,
  `Complex.sum_norm_taylorCoeffZero_sq_eq_of_eqOn_id_mul`: Clunie's subordination-product
  inequalities and equality witness for `ω = id`.
- `Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_le`,
  `Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_le_nat`,
  `Complex.IsMaMindaStarlike.norm_taylorCoeffZero_le_nat`,
  `Complex.norm_taylorCoeffZero_koebeFun`,
  `Complex.norm_taylorCoeffZero_ruscheweyhKernel_two_mul_one_sub`,
  `Complex.exists_isStarlikeOfOrder_norm_taylorCoeffZero_eq`: Robertson's starlike-of-order-`α`
  coefficient bound, Nevanlinna's `α = 0` bound, Ma–Minda corollary, and sharpness witnesses.

## References

* Ming Li, Ao-Li Zhu, *Coefficient estimates for the class of q-starlike functions*,
  arXiv:2508.03223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Complex

/-! ### Concentric-circle Bessel and Parseval identities on `Metric.ball (0 : ℂ) 1` -/

section CircleParseval

private lemma circleAverage_conj_sum_mul_pow_mul_eq_zero {r : ℝ} (hr0 : 0 ≤ r) (c : ℕ → ℂ)
    (m : ℕ) {h : ℂ → ℂ} (hh : DiffContOnCl ℂ h (Metric.ball 0 |r|)) :
    Real.circleAverage
        (fun z ↦ starRingEnd ℂ (∑ k ∈ Finset.range m, c k * z ^ k) * (z ^ m * h z)) 0 r = 0 := by
  let P : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range m, starRingEnd ℂ (c k) * ((r ^ (2 * k) : ℝ) : ℂ) * z ^ (m - k)
  let G : ℂ → ℂ := fun z ↦ P z * h z
  have hP_diff : Differentiable ℂ P := fun z ↦
    DifferentiableAt.fun_sum fun k _ ↦
      ((differentiableAt_const _).mul (differentiableAt_id.pow (m - k)))
  have hG_dc : DiffContOnCl ℂ G (Metric.ball 0 |r|) := by
    simpa [G, smul_eq_mul] using hP_diff.diffContOnCl.smul hh
  have hG0 : G 0 = 0 := by
    have hP0 : P 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
    simp [G, hP0]
  have hcongr : Set.EqOn
      (fun z ↦ starRingEnd ℂ (∑ k ∈ Finset.range m, c k * z ^ k) * (z ^ m * h z)) G
      (Metric.sphere 0 |r|) := fun z hz ↦ by
    have hznorm : ‖z‖ = r := by
      simpa [abs_of_nonneg hr0] using mem_sphere_zero_iff_norm.mp hz
    have hzz : starRingEnd ℂ z * z = ((r ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hznorm]
    dsimp only [G, P]
    rw [map_sum, ← mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_range.mp hk).le
    have hzm : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [map_mul, map_pow, hzm]
    calc starRingEnd ℂ (c k) * (starRingEnd ℂ z) ^ k * (z ^ k * z ^ (m - k))
        = starRingEnd ℂ (c k) * (starRingEnd ℂ z * z) ^ k * z ^ (m - k) := by rw [mul_pow]; ring
      _ = starRingEnd ℂ (c k) * ((r ^ (2 * k) : ℝ) : ℂ) * z ^ (m - k) := by
        rw [hzz, ← ofReal_pow, ← pow_mul]
  exact (Real.circleAverage_congr_sphere hcongr).trans (hG_dc.circleAverage.trans hG0)

private lemma norm_add_sq_eq_re_conj_mul (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have hconj : (a * starRingEnd ℂ b).re = (starRingEnd ℂ a * b).re := by
    rw [← Complex.conj_re (a * starRingEnd ℂ b), map_mul, Complex.conj_conj]
  rw [hconj]

private lemma circleAverage_norm_add_pow_mul_sq {r : ℝ} (hr0 : 0 ≤ r) (c : ℕ → ℂ) (m : ℕ)
    {h : ℂ → ℂ} (hh : DiffContOnCl ℂ h (Metric.ball 0 |r|)) :
    Real.circleAverage (fun z ↦ ‖(∑ k ∈ Finset.range m, c k * z ^ k) + z ^ m * h z‖ ^ 2) 0 r =
      Real.circleAverage (fun z ↦ ‖∑ k ∈ Finset.range m, c k * z ^ k‖ ^ 2) 0 r +
        Real.circleAverage (fun z ↦ ‖z ^ m * h z‖ ^ 2) 0 r := by
  let S : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range m, c k * z ^ k
  let R : ℂ → ℂ := fun z ↦ z ^ m * h z
  have hS_cont : ContinuousOn S (Metric.sphere 0 |r|) :=
    (by fun_prop : Continuous S).continuousOn
  have hh_sph : ContinuousOn h (Metric.sphere 0 |r|) :=
    hh.continuousOn_ball.mono sphere_subset_closedBall
  have hR_cont : ContinuousOn R (Metric.sphere 0 |r|) := (continuousOn_pow m).mul hh_sph
  have hci_S : CircleIntegrable (fun z ↦ ‖S z‖ ^ 2) 0 r := (hS_cont.norm.pow 2).circleIntegrable'
  have hci_R : CircleIntegrable (fun z ↦ ‖R z‖ ^ 2) 0 r := (hR_cont.norm.pow 2).circleIntegrable'
  have hci_SR : CircleIntegrable (fun z ↦ ‖S z‖ ^ 2 + ‖R z‖ ^ 2) 0 r := hci_S.add hci_R
  have hci_cross_c : CircleIntegrable (fun z ↦ starRingEnd ℂ (S z) * R z) 0 r :=
    ((Complex.continuous_conj.comp_continuousOn hS_cont).mul hR_cont).circleIntegrable'
  have hci_cross : CircleIntegrable (fun z ↦ 2 * (starRingEnd ℂ (S z) * R z).re) 0 r :=
    (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hS_cont).mul hR_cont))).circleIntegrable'
  have hcross_re : Real.circleAverage (fun z ↦ (starRingEnd ℂ (S z) * R z).re) 0 r = 0 := by
    have hcomm := Complex.reCLM.circleAverage_comp_comm hci_cross_c
    change Real.circleAverage (fun z ↦ (starRingEnd ℂ (S z) * R z).re) 0 r =
      (Real.circleAverage (fun z ↦ starRingEnd ℂ (S z) * R z) 0 r).re at hcomm
    rw [hcomm, circleAverage_conj_sum_mul_pow_mul_eq_zero hr0 c m hh, zero_re]
  have hsplit : (fun z ↦ ‖S z + R z‖ ^ 2) =
      fun z ↦ (‖S z‖ ^ 2 + ‖R z‖ ^ 2) + 2 * (starRingEnd ℂ (S z) * R z).re :=
    funext fun z ↦ norm_add_sq_eq_re_conj_mul (S z) (R z)
  have hsmul : Real.circleAverage (fun z ↦ 2 * (starRingEnd ℂ (S z) * R z).re) 0 r =
      2 * Real.circleAverage (fun z ↦ (starRingEnd ℂ (S z) * R z).re) 0 r := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (2 : ℝ))
      (f := fun z ↦ (starRingEnd ℂ (S z) * R z).re) (c := 0) (R := r)
  change Real.circleAverage (fun z ↦ ‖S z + R z‖ ^ 2) 0 r =
    Real.circleAverage (fun z ↦ ‖S z‖ ^ 2) 0 r + Real.circleAverage (fun z ↦ ‖R z‖ ^ 2) 0 r
  rw [hsplit, Real.circleAverage_fun_add hci_SR hci_cross,
    Real.circleAverage_fun_add hci_S hci_R, hsmul, hcross_re, mul_zero, add_zero]

private lemma circleAverage_norm_sum_range_pow_sq {r : ℝ} (hr : 0 ≤ r) (c : ℕ → ℂ) (m : ℕ) :
    Real.circleAverage (fun z ↦ ‖∑ k ∈ Finset.range m, c k * z ^ k‖ ^ 2) 0 r =
      ∑ k ∈ Finset.range m, ‖c k‖ ^ 2 * r ^ (2 * k) := by
  induction m with
  | zero => simp [Real.circleAverage_const]
  | succ m ih =>
    have hfun : (fun z : ℂ ↦ ‖∑ k ∈ Finset.range (m + 1), c k * z ^ k‖ ^ 2) =
        fun z : ℂ ↦ ‖(∑ k ∈ Finset.range m, c k * z ^ k) + z ^ m * c m‖ ^ 2 :=
      funext fun z ↦ by rw [Finset.sum_range_succ, mul_comm (c m) (z ^ m)]
    have hterm : Real.circleAverage (fun z : ℂ ↦ ‖z ^ m * c m‖ ^ 2) 0 r =
        ‖c m‖ ^ 2 * r ^ (2 * m) := by
      refine Real.circleAverage_const_on_circle fun z hz ↦ ?_
      have hznorm : ‖z‖ = r := by
        simpa [abs_of_nonneg hr] using mem_sphere_zero_iff_norm.mp hz
      rw [norm_mul, norm_pow, hznorm, mul_pow, ← pow_mul, mul_comm, mul_comm m 2]
    rw [hfun, circleAverage_norm_add_pow_mul_sq hr c m diffContOnCl_const, ih, hterm,
      Finset.sum_range_succ]

/-- **Concentric-circle polynomial Parseval identity.** For `0 ≤ r`, `c : ℕ → ℂ`, and `n : ℕ`,
the circle average of `‖∑_{k=0}^n c_k z^k‖^2` on `Metric.sphere (0 : ℂ) r` equals
`∑_{k=0}^n ‖c_k‖^2 r^{2k}`. -/
theorem circleAverage_norm_sum_pow_sq {r : ℝ} (hr : 0 ≤ r) (c : ℕ → ℂ) (n : ℕ) :
    Real.circleAverage (fun z ↦ ‖∑ k ∈ Finset.range (n + 1), c k * z ^ k‖ ^ 2) 0 r =
      ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 * r ^ (2 * k) :=
  circleAverage_norm_sum_range_pow_sq hr c (n + 1)

private noncomputable def dslopeIter (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | m + 1 => dslope (dslopeIter f m) 0

private lemma differentiableOn_dslopeIter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    DifferentiableOn ℂ (dslopeIter f m) (Metric.ball 0 1) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    exact (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr ih

private lemma eq_sum_add_pow_mul_dslopeIter (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    f z = (∑ k ∈ Finset.range m, dslopeIter f k 0 * z ^ k) + z ^ m * dslopeIter f m z := by
  induction m with
  | zero => simp [dslopeIter]
  | succ m ih =>
    have hs : dslopeIter f m z = dslopeIter f m 0 + z * dslopeIter f (m + 1) z := by
      have h := sub_smul_dslope (dslopeIter f m) 0 z
      rw [sub_zero, smul_eq_mul] at h
      dsimp only [dslopeIter]
      linear_combination -h
    rw [ih, hs, Finset.sum_range_succ, pow_succ]
    ring

private lemma taylorCoeffZero_eq_of_eqOn_sum_add_pow_mul {f g : ℂ → ℂ} {c : ℕ → ℂ} {m : ℕ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = (∑ k ∈ Finset.range m, c k * z ^ k) + z ^ m * g z)
    {k : ℕ} (hk : k < m) : taylorCoeffZero f k = c k := by
  let a : ℕ → ℂ := fun j ↦ if j < m then c j else taylorCoeffZero g (j - m)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ a j * z ^ j) (f z) :=
    fun z hz ↦ by
      have htail : HasSum (fun j : ℕ ↦ a (j + m) * z ^ (j + m)) (z ^ m * g z) :=
        ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left (z ^ m)).congr_fun fun j ↦ by
          have hlt : ¬ j + m < m := by omega
          simp only [a, hlt, ↓reduceIte, Nat.add_sub_cancel, pow_add]
          ring
      have hinit : ∑ j ∈ Finset.range m, a j * z ^ j = ∑ j ∈ Finset.range m, c j * z ^ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [a, Finset.mem_range.mp hj]
      rw [heq z hz, ← hinit]
      exact (hasSum_nat_add_iff' (f := fun j : ℕ ↦ a j * z ^ j) m).mp
        (by simpa [add_sub_cancel_left] using htail)
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
  simp [a, hk]

private lemma dslopeIter_zero_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    dslopeIter f k 0 = taylorCoeffZero f k :=
  (taylorCoeffZero_eq_of_eqOn_sum_add_pow_mul (differentiableOn_dslopeIter hf (k + 1))
    (fun z _ ↦ eq_sum_add_pow_mul_dslopeIter f (k + 1) z) (Nat.lt_succ_self k)).symm

private lemma eq_sum_taylorCoeffZero_add_pow_mul_dslopeIter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) (z : ℂ) :
    f z = (∑ k ∈ Finset.range m, taylorCoeffZero f k * z ^ k) + z ^ m * dslopeIter f m z := by
  rw [eq_sum_add_pow_mul_dslopeIter f m z]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dslopeIter_zero_eq_taylorCoeffZero hf k]

private lemma circleAverage_norm_sq_eq_sum_add_rem {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r =
      (∑ k ∈ Finset.range m, ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k)) +
        Real.circleAverage (fun z ↦ ‖z ^ m * dslopeIter W m z‖ ^ 2) 0 r := by
  have hh_dc : DiffContOnCl ℂ (dslopeIter W m) (Metric.ball 0 |r|) :=
    (differentiableOn_dslopeIter hW m).diffContOnCl_ball
      (by rw [abs_of_nonneg hr0]; exact closedBall_subset_ball hr1)
  have hfun : (fun z ↦ ‖W z‖ ^ 2) =
      fun z ↦ ‖(∑ k ∈ Finset.range m, taylorCoeffZero W k * z ^ k) +
        z ^ m * dslopeIter W m z‖ ^ 2 :=
    funext fun z ↦ by rw [← eq_sum_taylorCoeffZero_add_pow_mul_dslopeIter hW m z]
  rw [hfun, circleAverage_norm_add_pow_mul_sq hr0 (taylorCoeffZero W) m hh_dc,
    circleAverage_norm_sum_range_pow_sq hr0]

/-- **Concentric-circle Bessel inequality on `Metric.ball (0 : ℂ) 1`.** For any holomorphic `W` on
`Metric.ball (0 : ℂ) 1`, radius `0 ≤ r < 1`, and truncation degree `n : ℕ`, the weighted squared
Taylor sum `∑_{k=0}^n ‖taylorCoeffZero W k‖^2 r^{2k}` is bounded above by the circle average of
`‖W‖^2` on `Metric.sphere (0 : ℂ) r`. -/
theorem sum_norm_taylorCoeffZero_sq_mul_pow_le_circleAverage {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k) ≤
      Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r := by
  rw [circleAverage_norm_sq_eq_sum_add_rem hW hr0 hr1 (n + 1)]
  linarith [Real.circleAverage_nonneg_of_nonneg (c := 0) (R := r)
    (f := fun z ↦ ‖z ^ (n + 1) * dslopeIter W (n + 1) z‖ ^ 2) fun _ _ ↦ sq_nonneg _]

private lemma summable_norm_taylorCoeffZero_mul_pow {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffZero W k‖ * r ^ k) := by
  let R : ℝ := (r + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hrR_lt : r / R < 1 := (div_lt_one hR_pos).mpr (by dsimp [R]; linarith)
  have hR_mem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    exact hR_lt
  have hlim : Tendsto (fun k : ℕ ↦ ‖taylorCoeffZero W k * (R : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (hasSum_taylorCoeffZero_mul_pow hW hR_mem).summable.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
    (fun k ↦ ?_) ((summable_geometric_of_lt_one (div_nonneg hr0 hR_pos.le) hrR_lt).mul_left C)
  have hk : ‖taylorCoeffZero W k‖ * R ^ k ≤ C := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] using
      mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)
  calc ‖taylorCoeffZero W k‖ * r ^ k
      = (‖taylorCoeffZero W k‖ * R ^ k) * (r / R) ^ k := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hR_pos.ne']
    _ ≤ C * (r / R) ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg (div_nonneg hr0 hR_pos.le) k)

/-- **Concentric-circle Parseval identity (`HasSum` form).** For any holomorphic `W` on
`Metric.ball (0 : ℂ) 1` and radius `r ∈ Set.Ico 0 1` (`0 ≤ r` and `r < 1`), the series
`∑_{k=0}^∞ ‖taylorCoeffZero W k‖^2 r^{2k}` converges to the circle average of `‖W‖^2` on
`Metric.sphere (0 : ℂ) r`. -/
theorem circleParseval_hasSum_norm_sq {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 (2 * k)))]
  have habs : Summable (fun k : ℕ ↦ ‖taylorCoeffZero W k‖ * r ^ k) :=
    summable_norm_taylorCoeffZero_mul_pow hW hr0 hr1
  let Stot : ℝ := ∑' k : ℕ, ‖taylorCoeffZero W k‖ * r ^ k
  let τ : ℕ → ℝ := fun m ↦ Stot - ∑ k ∈ Finset.range m, ‖taylorCoeffZero W k‖ * r ^ k
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := Stot)).sub habs.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hrem_le : ∀ m : ℕ,
      Real.circleAverage (fun z ↦ ‖z ^ m * dslopeIter W m z‖ ^ 2) 0 r ≤ (τ m) ^ 2 := fun m ↦ by
    have hh_dc : DiffContOnCl ℂ (dslopeIter W m) (Metric.ball 0 |r|) :=
      (differentiableOn_dslopeIter hW m).diffContOnCl_ball
        (by rw [abs_of_nonneg hr0]; exact closedBall_subset_ball hr1)
    have hci : CircleIntegrable (fun z ↦ ‖z ^ m * dslopeIter W m z‖ ^ 2) 0 r :=
      (((continuousOn_pow m).mul
        (hh_dc.continuousOn_ball.mono sphere_subset_closedBall)).norm.pow 2).circleIntegrable'
    refine Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_
    have hznorm : ‖z‖ = r := by
      simpa [abs_of_nonneg hr0] using mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hznorm]; exact hr1
    have htail_c : HasSum (fun k : ℕ ↦ taylorCoeffZero W (k + m) * z ^ (k + m))
        (z ^ m * dslopeIter W m z) := by
      have hs := (hasSum_nat_add_iff' m).mpr (hasSum_taylorCoeffZero_mul_pow hW hz_ball)
      rwa [eq_sum_taylorCoeffZero_add_pow_mul_dslopeIter hW m z, add_sub_cancel_left] at hs
    have htail_r : HasSum (fun k : ℕ ↦ ‖taylorCoeffZero W (k + m)‖ * r ^ (k + m)) (τ m) :=
      (hasSum_nat_add_iff' m).mpr habs.hasSum
    have hnorm_le : ‖z ^ m * dslopeIter W m z‖ ≤ τ m := by
      rw [← htail_c.tsum_eq, ← htail_r.tsum_eq]
      exact (norm_tsum_le_tsum_norm (by
        simpa [norm_mul, norm_pow, hznorm] using htail_r.summable)).trans_eq
        (tsum_congr fun k ↦ by rw [norm_mul, norm_pow, hznorm])
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hrem_lim : Tendsto
      (fun m : ℕ ↦ Real.circleAverage (fun z ↦ ‖z ^ m * dslopeIter W m z‖ ^ 2) 0 r)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hτ_lim.pow 2)
      (fun m ↦ Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _) hrem_le
  have heq : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k)) =
      fun m : ℕ ↦ Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r -
        Real.circleAverage (fun z ↦ ‖z ^ m * dslopeIter W m z‖ ^ 2) 0 r :=
    funext fun m ↦ by linarith [circleAverage_norm_sq_eq_sum_add_rem hW hr0 hr1 m]
  rw [heq]
  simpa using tendsto_const_nhds.sub hrem_lim

/-- Summability of the concentric-circle Parseval series
`∑_{k=0}^∞ ‖taylorCoeffZero W k‖^2 r^{2k}` for holomorphic `W` on `Metric.ball (0 : ℂ) 1` and
`0 ≤ r < 1`. -/
theorem circleParseval_summable_norm_sq {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k)) :=
  (circleParseval_hasSum_norm_sq hW hr0 hr1).summable

/-- **Concentric-circle Parseval identity (`tsum` form).** For any holomorphic `W` on
`Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`, the circle average of `‖W‖^2` on
`Metric.sphere (0 : ℂ) r` equals `∑' k : ℕ, ‖taylorCoeffZero W k‖^2 r^{2k}`. -/
theorem circleAverage_norm_sq_eq_tsum_norm_taylorCoeffZero_sq_mul_pow {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r =
      ∑' k : ℕ, ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k) :=
  (circleParseval_hasSum_norm_sq hW hr0 hr1).tsum_eq.symm

end CircleParseval

/-! ### Clunie's subordination-product inequality -/

section ClunieInequality

private lemma taylorCoeffZero_sub {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (f₁ - f₂) k = taylorCoeffZero f₁ k - taylorCoeffZero f₂ k :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦
    ((hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
      (hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by rw [sub_mul]) k

private lemma taylorCoeffZero_eq_of_sub_eqOn_pow_mul {f₁ f₂ g : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {m : ℕ}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z - f₂ z = z ^ m * g z)
    {k : ℕ} (hk : k < m) : taylorCoeffZero f₁ k = taylorCoeffZero f₂ k := by
  have hzero : taylorCoeffZero (f₁ - f₂) k = 0 := by
    simpa using taylorCoeffZero_eq_of_eqOn_sum_add_pow_mul (c := fun _ ↦ 0) hg
      (fun z hz ↦ by simp [Pi.sub_apply, heq z hz]) hk
  exact sub_eq_zero.mp ((taylorCoeffZero_sub hf₁ hf₂ k).symm.trans hzero)

/-- **Clunie's subordination-product inequality** (J. Clunie, *J. London Math. Soc.* 34 (1959),
215–216). If `u` and `v` are holomorphic on `Metric.ball (0 : ℂ) 1`, `ω` belongs to the Schwarz
class `Complex.IsSchwarzMap`, and `u z = ω z * v z` for all `z ∈ Metric.ball (0 : ℂ) 1`, then
for every `n : ℕ`,
`∑_{k=0}^n ‖taylorCoeffZero u k‖^2 ≤ ∑_{k=0}^{n-1} ‖taylorCoeffZero v k‖^2`. -/
theorem sum_norm_taylorCoeffZero_sq_le_of_eqOn_schwarz_mul {u v ω : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1))
    (hω : IsSchwarzMap ω)
    (heq : Set.EqOn u (fun z ↦ ω z * v z) (Metric.ball 0 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero u k‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, ‖taylorCoeffZero v k‖ ^ 2 := by
  let vTrunc : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range n, taylorCoeffZero v k * z ^ k
  let W : ℂ → ℂ := fun z ↦ ω z * vTrunc z
  have hvT_cont : Continuous vTrunc := by fun_prop
  have hvT_diff : DifferentiableOn ℂ vTrunc (Metric.ball 0 1) := fun z _ ↦
    (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_const _).mul (differentiableAt_id.pow k)).differentiableWithinAt
  have hW_diff : DifferentiableOn ℂ W (Metric.ball 0 1) := hω.differentiableOn.mul hvT_diff
  have hdω_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hω_mul : ∀ z : ℂ, ω z = z * dslope ω 0 z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hcoeff_eq : ∀ k ∈ Finset.range (n + 1), taylorCoeffZero u k = taylorCoeffZero W k :=
    fun k hk ↦ taylorCoeffZero_eq_of_sub_eqOn_pow_mul hu hW_diff
      (hdω_diff.mul (differentiableOn_dslopeIter hv n))
      (fun z hz ↦ by
        have huz : u z = ω z * v z := heq hz
        change u z - W z = z ^ (n + 1) * (dslope ω 0 z * dslopeIter v n z)
        dsimp only [W]
        rw [huz, eq_sum_taylorCoeffZero_add_pow_mul_dslopeIter hv n z]
        change ω z * (vTrunc z + z ^ n * dslopeIter v n z) - ω z * vTrunc z =
          z ^ (n + 1) * (dslope ω 0 z * dslopeIter v n z)
        rw [hω_mul z, pow_succ]
        ring)
      (Finset.mem_range.mp hk)
  have hrad : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k) ≤
        ∑ k ∈ Finset.range n, ‖taylorCoeffZero v k‖ ^ 2 * r ^ (2 * k) :=
    fun r hr0 hr1 ↦ by
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k) =
          ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero W k‖ ^ 2 * r ^ (2 * k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff_eq k hk]
      have hsph_sub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
        rw [abs_of_nonneg hr0]
        exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
      have hci_W : CircleIntegrable (fun z ↦ ‖W z‖ ^ 2) 0 r :=
        ((hW_diff.continuousOn.mono hsph_sub).norm.pow 2).circleIntegrable'
      have hci_vT : CircleIntegrable (fun z ↦ ‖vTrunc z‖ ^ 2) 0 r :=
        ((hvT_cont.continuousOn).norm.pow 2).circleIntegrable'
      have hmono : Real.circleAverage (fun z ↦ ‖W z‖ ^ 2) 0 r ≤
          Real.circleAverage (fun z ↦ ‖vTrunc z‖ ^ 2) 0 r :=
        Real.circleAverage_mono hci_W hci_vT fun z hz ↦ by
          have hω1 : ‖ω z‖ ≤ 1 :=
            (hω.norm_le_norm (hsph_sub hz)).trans (mem_ball_zero_iff.mp (hsph_sub hz)).le
          dsimp only [W]
          rw [norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) hω1 2)
      exact (hsum_eq.trans_le
        (sum_norm_taylorCoeffZero_sq_mul_pow_le_circleAverage hW_diff hr0 hr1 n)).trans
        (hmono.trans_eq (circleAverage_norm_sum_range_pow_sq hr0 (taylorCoeffZero v) n))
  let Φ : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero u k‖ ^ 2 * r ^ (2 * k)
  let Ψ : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range n, ‖taylorCoeffZero v k‖ ^ 2 * r ^ (2 * k)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΨ_cont : Continuous Ψ := by fun_prop
  have h1 := le_of_tendsto_of_tendsto
    (hΦ_cont.continuousWithinAt (s := Iio (1 : ℝ)))
    (hΨ_cont.continuousWithinAt (s := Iio (1 : ℝ)))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ hrad r hr.1.le hr.2)
  simpa [Φ, Ψ] using h1

/-- **Isolated-coefficient form of Clunie's inequality** for origin-vanishing `v`. When `v 0 = 0`
(so `u 0 = 0` as well) and `1 ≤ n`, `‖taylorCoeffZero u n‖^2` is bounded above by
`∑_{k=1}^{n-1} (‖taylorCoeffZero v k‖^2 - ‖taylorCoeffZero u k‖^2)`. -/
theorem norm_taylorCoeffZero_sq_le_sum_Icc_sub_of_eqOn_schwarz_mul {u v ω : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (hv0 : v 0 = 0)
    (hω : IsSchwarzMap ω)
    (heq : Set.EqOn u (fun z ↦ ω z * v z) (Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero u n‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (‖taylorCoeffZero v k‖ ^ 2 - ‖taylorCoeffZero u k‖ ^ 2) := by
  have hmain := sum_norm_taylorCoeffZero_sq_le_of_eqOn_schwarz_mul hu hv hω heq n
  rw [Finset.sum_range_succ] at hmain
  have hsub : ‖taylorCoeffZero u n‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, (‖taylorCoeffZero v k‖ ^ 2 - ‖taylorCoeffZero u k‖ ^ 2) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hu0 : u 0 = 0 := by
    have h0 : u 0 = ω 0 * v 0 := heq (mem_ball_self one_pos)
    rw [h0, hv0, mul_zero]
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), taylorCoeffZero_zero, taylorCoeffZero_zero, hv0, hu0]
    at hsub
  simpa using hsub

/-- **Equality witness for Clunie's inequality (`ω = id`).** When `u z = z * v z` on
`Metric.ball (0 : ℂ) 1`, Clunie's bound holds with exact equality for every `n : ℕ`. -/
theorem sum_norm_taylorCoeffZero_sq_eq_of_eqOn_id_mul {u v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1))
    (heq : Set.EqOn u (fun z ↦ z * v z) (Metric.ball 0 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero u k‖ ^ 2 =
      ∑ k ∈ Finset.range n, ‖taylorCoeffZero v k‖ ^ 2 := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | k + 1 => taylorCoeffZero v k
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (u z) :=
    fun z hz ↦ by
      rw [heq hz]
      have hs : HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (z * v z) :=
        ((hasSum_taylorCoeffZero_mul_pow hv hz).mul_left z).congr_fun fun k ↦ by
          simp only [a, pow_succ]
          ring
      exact (hasSum_nat_add_iff' 1).mp (by simpa [a, Finset.sum_range_one] using hs)
  have hu0 : taylorCoeffZero u 0 = 0 := taylorCoeffZero_eq_of_hasSum_on_ball hsum 0
  have husucc : ∀ k : ℕ, taylorCoeffZero u (k + 1) = taylorCoeffZero v k := fun k ↦
    taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)
  rw [Finset.sum_range_succ', hu0, norm_zero, zero_pow two_ne_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [husucc k]

end ClunieInequality

/-! ### Robertson's starlike-of-order-`α` coefficient theorem and sharpness witnesses -/

section RobertsonBound

private lemma ascPochhammer_eval_two_div_factorial_eq (m : ℕ) :
    (ascPochhammer ℝ m).eval (2 : ℝ) / (m.factorial : ℝ) = ((m + 1 : ℕ) : ℝ) := by
  have hpoch : (ascPochhammer ℝ m).eval (2 : ℝ) = ((m + 1).factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 1)]
      push_cast
      ring
  rw [hpoch, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

private lemma taylorCoeffZero_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv f z) k = (k : ℂ) * taylorCoeffZero f k := by
  have heq := ruscheweyhOp_two_eqOn hf
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ ((j : ℂ) * taylorCoeffZero f j) * z ^ j) (z * deriv f z) :=
    fun z hz ↦ by
      have hz_eq : z * deriv f z = ruscheweyhOp 2 f z := (heq hz).symm
      rw [hz_eq]
      have hs : HasSum
          (fun m : ℕ ↦ (((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1)) * z ^ (m + 1))
          (ruscheweyhOp 2 f z) :=
        (hasSum_ruscheweyhOp 2 hf hz).congr_fun fun m ↦ by
          rw [ascPochhammer_eval_two_div_factorial_eq, ofReal_natCast]
      exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hs)
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma taylorCoeffZero_add {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (f₁ + f₂) k = taylorCoeffZero f₁ k + taylorCoeffZero f₂ k :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦
    ((hasSum_taylorCoeffZero_mul_pow hf₁ hz).add
      (hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by rw [add_mul]) k

private lemma taylorCoeffZero_const_mul (c : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) k = c * taylorCoeffZero f k :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦
    ((hasSum_taylorCoeffZero_mul_pow hf hz).mul_left c).congr_fun fun _ ↦ by rw [mul_assoc]) k

private noncomputable def robertsonProd (α : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 2 n, (((k : ℝ) - 2 * α) / ((k : ℝ) - 1))

private lemma robertsonProd_one (α : ℝ) : robertsonProd α 1 = 1 := by
  simp [robertsonProd]

private lemma robertsonProd_succ (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    robertsonProd α (m + 1) = robertsonProd α m * (((m : ℝ) + 1 - 2 * α) / (m : ℝ)) := by
  have hset : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
  dsimp only [robertsonProd]
  rw [hset, Finset.prod_insert hnotmem, mul_comm]
  congr 2 <;> push_cast <;> ring

private lemma robertsonProd_nonneg {α : ℝ} (hα : α < 1) (n : ℕ) : 0 ≤ robertsonProd α n :=
  Finset.prod_nonneg fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_nonneg (by linarith) (by linarith)

private lemma sum_Icc_robertsonProd_sq (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, 4 * (1 - α) * ((k : ℝ) - α) * robertsonProd α k ^ 2 =
      (m : ℝ) ^ 2 * robertsonProd α (m + 1) ^ 2 := by
  refine Nat.le_induction ?_ (fun j hj ih ↦ ?_) m hm
  · have h2 : robertsonProd α 2 = ((1 : ℝ) + 1 - 2 * α) / (1 : ℝ) := by
      simpa [robertsonProd_one] using robertsonProd_succ α le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, robertsonProd_one, h2]
    ring
  · have hset : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : j + 1 ∉ Finset.Icc 1 j := by simp
    have hj1 : 1 ≤ j + 1 := by omega
    have hrec : ((j + 1 : ℕ) : ℝ) * robertsonProd α (j + 2) =
        (((j + 1 : ℕ) : ℝ) + 1 - 2 * α) * robertsonProd α (j + 1) := by
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [robertsonProd_succ α hj1]
      field_simp [hj1_ne]
    calc ∑ k ∈ Finset.Icc 1 (j + 1), 4 * (1 - α) * ((k : ℝ) - α) * robertsonProd α k ^ 2
        = (j : ℝ) ^ 2 * robertsonProd α (j + 1) ^ 2 +
            4 * (1 - α) * (((j + 1 : ℕ) : ℝ) - α) * robertsonProd α (j + 1) ^ 2 := by
          rw [hset, Finset.sum_insert hnotmem, ih, add_comm]
      _ = ((((j + 1 : ℕ) : ℝ) + 1 - 2 * α) * robertsonProd α (j + 1)) ^ 2 := by
          push_cast; ring
      _ = ((j + 1 : ℕ) : ℝ) ^ 2 * robertsonProd α (j + 2) ^ 2 := by
          rw [← hrec, mul_pow]

/-- **Robertson's starlike coefficient bound** (M. S. Robertson, *Ann. of Math.* 37 (1936),
374–408). For every `f` in `Complex.IsStarlikeOfOrder α` with `0 ≤ α` and every `1 ≤ n`,
`‖taylorCoeffZero f n‖ ≤ ∏_{k=2}^n ((k - 2α) / (k - 1))`. -/
theorem IsStarlikeOfOrder.norm_taylorCoeffZero_le {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤
      ∏ k ∈ Finset.Icc 2 n, (((k : ℝ) - 2 * α) / ((k : ℝ) - 1)) := by
  change ‖taylorCoeffZero f n‖ ≤ robertsonProd α n
  have hsch : IsSchlicht f := hf.isSchlicht hα
  have hA : IsNormalizedAnalytic f := hsch.isNormalizedAnalytic
  have hα1 : α < 1 := hf.lt_one
  let p : ℂ → ℂ := fun z ↦ (logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  let ω : ℂ → ℂ := cayleySchwarzMap p
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hf.isNormalizedCaratheodory.cayleySchwarzMap_spec
  have hω : IsSchwarzMap ω :=
    isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
      ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  let zf' : ℂ → ℂ := fun z ↦ z * deriv f z
  let cf : ℂ → ℂ := fun z ↦ ((1 - 2 * α : ℝ) : ℂ) * f z
  let u : ℂ → ℂ := zf' - f
  let v : ℂ → ℂ := zf' + cf
  have hzf'_diff : DifferentiableOn ℂ zf' (Metric.ball 0 1) :=
    differentiableOn_id.mul (hA.differentiableOn.deriv isOpen_ball)
  have hcf_diff : DifferentiableOn ℂ cf (Metric.ball 0 1) := hA.differentiableOn.const_mul _
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := hzf'_diff.sub hA.differentiableOn
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) := hzf'_diff.add hcf_diff
  have hv0 : v 0 = 0 := by simp [v, zf', cf, hA.map_zero]
  have heq : Set.EqOn u (fun z ↦ ω z * v z) (Metric.ball 0 1) := fun z hz ↦ by
    have hlog_mul : logDerivNormalized f z * f z = z * deriv f z := by
      rw [hsch.logDerivNormalized_eq_deriv_div_dslope hz, hA.eq_mul_dslope z]
      have hd := hsch.dslope_ne_zero hz
      field_simp [hd]
    have hω_lt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1ω : 1 - ω z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      rw [← h1, norm_one] at hω_lt
      exact lt_irrefl 1 hω_lt
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hα1).ne'
    have hpz : (logDerivNormalized f z - (α : ℂ)) * (1 - ω z) =
        ((1 - α : ℝ) : ℂ) * (1 + ω z) := by
      have h : (logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ) =
          (1 + ω z) / (1 - ω z) := hp_eq z hz
      field_simp [h1α_ne, h1ω] at h
      exact h
    have hmul_f := congrArg (· * f z) hpz
    dsimp only [u, v, zf', cf, Pi.sub_apply, Pi.add_apply]
    push_cast at hmul_f ⊢
    linear_combination hmul_f - (1 - ω z) * hlog_mul
  have hu_coeff : ∀ k : ℕ,
      ‖taylorCoeffZero u k‖ ^ 2 = ((k : ℝ) - 1) ^ 2 * ‖taylorCoeffZero f k‖ ^ 2 := fun k ↦ by
    have hc : taylorCoeffZero u k = (((k : ℝ) - 1 : ℝ) : ℂ) * taylorCoeffZero f k := by
      rw [taylorCoeffZero_sub hzf'_diff hA.differentiableOn k,
        taylorCoeffZero_mul_deriv hA.differentiableOn k]
      push_cast
      ring
    rw [hc, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hv_sub_u : ∀ k : ℕ,
      ‖taylorCoeffZero v k‖ ^ 2 - ‖taylorCoeffZero u k‖ ^ 2 =
        4 * (1 - α) * ((k : ℝ) - α) * ‖taylorCoeffZero f k‖ ^ 2 := fun k ↦ by
    have hc : taylorCoeffZero v k = (((k : ℝ) + 1 - 2 * α : ℝ) : ℂ) * taylorCoeffZero f k := by
      rw [taylorCoeffZero_add hzf'_diff hcf_diff k,
        taylorCoeffZero_mul_deriv hA.differentiableOn k,
        taylorCoeffZero_const_mul _ hA.differentiableOn k]
      push_cast
      ring
    have hv_sq : ‖taylorCoeffZero v k‖ ^ 2 =
        ((k : ℝ) + 1 - 2 * α) ^ 2 * ‖taylorCoeffZero f k‖ ^ 2 := by
      rw [hc, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hv_sq, hu_coeff k]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [taylorCoeffZero_one, hA.deriv_zero, norm_one, robertsonProd_one]
    · let m : ℕ := n - 1
      have hm1 : 1 ≤ m := by omega
      have hnm : n = m + 1 := by omega
      have hclunie := norm_taylorCoeffZero_sq_le_sum_Icc_sub_of_eqOn_schwarz_mul
        hu_diff hv_diff hv0 hω heq hn
      rw [show n - 1 = m from rfl, hu_coeff n] at hclunie
      have hsum_le : ∑ k ∈ Finset.Icc 1 m, (‖taylorCoeffZero v k‖ ^ 2 - ‖taylorCoeffZero u k‖ ^ 2) ≤
          (m : ℝ) ^ 2 * robertsonProd α (m + 1) ^ 2 := by
        rw [← sum_Icc_robertsonProd_sq α hm1]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        have hkn : k < n := by omega
        have hk_ih : ‖taylorCoeffZero f k‖ ≤ robertsonProd α k := ih k hkn hk1
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hcoef_nn : 0 ≤ 4 * (1 - α) * ((k : ℝ) - α) :=
          mul_nonneg (by linarith) (by linarith)
        rw [hv_sub_u k]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_ih 2) hcoef_nn
      have hsq_m : (m : ℝ) ^ 2 * ‖taylorCoeffZero f (m + 1)‖ ^ 2 ≤
          (m : ℝ) ^ 2 * robertsonProd α (m + 1) ^ 2 := by
        have hcast : ((n : ℝ) - 1) ^ 2 = (m : ℝ) ^ 2 := by rw [hnm]; push_cast; ring
        rw [hcast, hnm] at hclunie
        exact hclunie.trans hsum_le
      have hm_pos : 0 < (m : ℝ) ^ 2 := by positivity
      have hsq : ‖taylorCoeffZero f n‖ ^ 2 ≤ robertsonProd α n ^ 2 := by
        rw [hnm]
        exact le_of_mul_le_mul_left hsq_m hm_pos
      exact (abs_le_of_sq_le_sq' hsq (robertsonProd_nonneg hα1 n)).2

/-- **Nevanlinna's starlike coefficient bound (`α = 0`).** Every function `f` in
`Complex.IsStarlikeOfOrder 0` satisfies `‖taylorCoeffZero f n‖ ≤ n` for all `n : ℕ`. -/
theorem IsStarlikeOfOrder.norm_taylorCoeffZero_le_nat {f : ℂ → ℂ} (hf : IsStarlikeOfOrder 0 f)
    (n : ℕ) : ‖taylorCoeffZero f n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [taylorCoeffZero_zero, hf.1.2.1, norm_zero, Nat.cast_zero]
  · refine (hf.norm_taylorCoeffZero_le le_rfl hn).trans_eq ?_
    change robertsonProd 0 n = (n : ℝ)
    refine Nat.le_induction (by simp [robertsonProd_one]) (fun m hm ih ↦ ?_) n hn
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [robertsonProd_succ 0 hm, ih]
    push_cast
    field_simp [hm_ne]
    ring

/-- Every function `f ∈ Complex.IsMaMindaStarlike Φ` subordinate to a normalized Carathéodory
majorant `Φ ∈ Complex.IsNormalizedCaratheodory` satisfies `‖taylorCoeffZero f n‖ ≤ n` for all
`n : ℕ`. -/
theorem IsMaMindaStarlike.norm_taylorCoeffZero_le_nat {Φ f : ℂ → ℂ}
    (hΦ : IsNormalizedCaratheodory Φ) (hf : IsMaMindaStarlike Φ f) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ n :=
  (hf.isStarlikeOfOrder_zero hΦ).norm_taylorCoeffZero_le_nat n

private lemma koebeFun_taylorCoeffZero_eq (n : ℕ) : taylorCoeffZero koebeFun n = n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦ by
    rw [koebeFun_apply]
    exact hasSum_coe_mul_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)) n

/-- Every `n`-th Taylor coefficient at the origin of `Complex.koebeFun` has norm `n`, witnessing
sharpness of `Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_le_nat` at every degree `n : ℕ`. -/
theorem norm_taylorCoeffZero_koebeFun (n : ℕ) : ‖taylorCoeffZero koebeFun n‖ = n := by
  rw [koebeFun_taylorCoeffZero_eq, Complex.norm_natCast]

/-- Sharpness of Robertson's starlike coefficient bound at every order `α < 1` and degree `1 ≤ n`:
the extremal starlike function `Complex.ruscheweyhKernel (2 * (1 - α))` attains equality in
`Complex.IsStarlikeOfOrder.norm_taylorCoeffZero_le`. -/
theorem norm_taylorCoeffZero_ruscheweyhKernel_two_mul_one_sub {α : ℝ} (hα : α < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖taylorCoeffZero (ruscheweyhKernel (2 * (1 - α))) n‖ =
      ∏ k ∈ Finset.Icc 2 n, (((k : ℝ) - 2 * α) / ((k : ℝ) - 1)) := by
  change ‖taylorCoeffZero (ruscheweyhKernel (2 * (1 - α))) n‖ = robertsonProd α n
  have hpoch_eq : ∀ m : ℕ,
      (ascPochhammer ℝ m).eval (2 * (1 - α)) / (m.factorial : ℝ) = robertsonProd α (m + 1) := by
    intro m
    induction m with
    | zero => simp [robertsonProd_one]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [robertsonProd_succ α hm1, ← ih, ascPochhammer_succ_eval, Nat.factorial_succ,
        Nat.cast_mul]
      push_cast
      field_simp [hm_fac, hm1_ne]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [taylorCoeffZero_ruscheweyhKernel_succ, Complex.norm_real, hpoch_eq m,
    Real.norm_of_nonneg (robertsonProd_nonneg hα (m + 1))]

/-- Extremal sharpness witness for Robertson's starlike coefficient bound: for every `α < 1`,
there exists a single function `f ∈ Complex.IsStarlikeOfOrder α` attaining equality
`‖taylorCoeffZero f n‖ = ∏_{k=2}^n ((k - 2α) / (k - 1))` simultaneously for all `1 ≤ n`. -/
theorem exists_isStarlikeOfOrder_norm_taylorCoeffZero_eq {α : ℝ} (hα : α < 1) :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder α f ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖taylorCoeffZero f n‖ =
          ∏ k ∈ Finset.Icc 2 n, (((k : ℝ) - 2 * α) / ((k : ℝ) - 1)) :=
  ⟨ruscheweyhKernel (2 * (1 - α)), isStarlikeOfOrder_ruscheweyhKernel hα,
    fun _ hn ↦ norm_taylorCoeffZero_ruscheweyhKernel_two_mul_one_sub hα hn⟩

end RobertsonBound

end Complex
