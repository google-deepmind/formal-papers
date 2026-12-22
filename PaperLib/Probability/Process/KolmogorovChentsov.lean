module

public import PaperLib.Probability.Process.Modification
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Dyadic Chaining and the Kolmogorov–Chentsov Continuous Modification Theorem

Dyadic floor projections on `ℝ≥0`, deterministic dyadic chaining and local/global Hölder bounds in
pseudometric spaces, maximal dyadic increment moment and Borel–Cantelli tail bounds for
`IsAEKolmogorovProcess`, the Kolmogorov–Chentsov continuous and locally `γ`-Hölder modification
theorem (almost-sure, universal, Borel-measurable, and raw-filtration `StronglyAdapted`), and
sharpness at the critical exponent `q = 1`.

## Main declarations

* `ProbabilityTheory.dyadicFloorTime`, `ProbabilityTheory.dist_dyadicFloorTime_succ_le`,
  `ProbabilityTheory.dist_le_of_tendsto_dyadicFloorTime`,
  `ProbabilityTheory.exists_tendstoUniformlyOn_dyadicFloorTime`,
  `ProbabilityTheory.holderOnWith_of_tendsto_dyadicFloorTime`.
* `ProbabilityTheory.IsKolmogorovProcess.lintegral_iSup_dyadic_edist_rpow_le`,
  `ProbabilityTheory.IsAEKolmogorovProcess.lintegral_iSup_dyadic_edist_rpow_le`,
  `ProbabilityTheory.IsAEKolmogorovProcess.tsum_measure_iSup_dyadic_edist_gt_ne_top`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_ae_holderOnWith_isModification`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_forall_holderOnWith_isModification`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_measurable_forall_holderOnWith_isModification`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_stronglyAdapted_ae_holderOnWith_isModification`.
* `ProbabilityTheory.unitJumpProcess`, `ProbabilityTheory.isKolmogorovProcess_unitJumpProcess`,
  `ProbabilityTheory.not_exists_ae_continuous_isModification_unitJumpProcess`,
  `ProbabilityTheory.exists_isKolmogorovProcess_gt_one_Icc`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Dyadic Floor Projections on `ℝ≥0` -/

section DyadicFloor

/-- Downward rounding `π_n(t) = ⌊t * 2 ^ n⌋₊ / 2 ^ n` to the level-`n` nonnegative dyadic grid. -/
noncomputable def dyadicFloorTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

/-- Definitional equation for the dyadic floor projection `dyadicFloorTime`. -/
lemma dyadicFloorTime_def (n : ℕ) (t : ℝ≥0) :
    dyadicFloorTime n t = (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n := by rfl

/-- At `t = 0`, `dyadicFloorTime n 0 = 0` at every dyadic level `n`. -/
@[simp, grind =]
lemma dyadicFloorTime_zero (n : ℕ) : dyadicFloorTime n 0 = 0 := by simp [dyadicFloorTime_def]

/-- Every natural number `k : ℝ≥0` is fixed by `dyadicFloorTime n`. -/
@[simp, grind =]
lemma dyadicFloorTime_natCast (n k : ℕ) : dyadicFloorTime n (k : ℝ≥0) = k := by
  rw [dyadicFloorTime_def, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_two, mul_div_cancel_right₀ _ (by positivity)]

/-- Any level-`m` dyadic grid point `k / 2 ^ m` is fixed by `dyadicFloorTime n` for `m ≤ n`. -/
lemma dyadicFloorTime_dyadic {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    dyadicFloorTime n ((k : ℝ≥0) / 2 ^ m) = (k : ℝ≥0) / 2 ^ m := by
  have hpow : (2 : ℝ≥0) ^ n = (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hmul : (k : ℝ≥0) / 2 ^ m * 2 ^ n = ((k * 2 ^ (n - m) : ℕ) : ℝ≥0) := by
    rw [hpow, div_mul_eq_mul_div, mul_comm ((2 : ℝ≥0) ^ m), ← mul_assoc,
      mul_div_cancel_right₀ _ (by positivity)]; push_cast; rfl
  rw [dyadicFloorTime_def, hmul, Nat.floor_natCast, hpow]
  push_cast; exact mul_div_mul_right _ _ (by positivity)

/-- Every level-`n` dyadic grid point `k / 2 ^ n` is fixed by `dyadicFloorTime n`. -/
@[simp, grind =]
lemma dyadicFloorTime_dyadic_self (n k : ℕ) :
    dyadicFloorTime n ((k : ℝ≥0) / 2 ^ n) = (k : ℝ≥0) / 2 ^ n := dyadicFloorTime_dyadic le_rfl k

/-- `dyadicFloorTime n t` never exceeds `t`. -/
lemma dyadicFloorTime_le (n : ℕ) (t : ℝ≥0) : dyadicFloorTime n t ≤ t := by
  rw [dyadicFloorTime_def, div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)

/-- `t` lies strictly within `1 / 2 ^ n` above `dyadicFloorTime n t`. -/
lemma lt_dyadicFloorTime_add (n : ℕ) (t : ℝ≥0) : t < dyadicFloorTime n t + 1 / 2 ^ n := by
  rw [dyadicFloorTime_def, ← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one (t * 2 ^ n)

/-- Distance between `dyadicFloorTime n t` and `t` is strictly less than `2 ^ (-n)`. -/
lemma dist_dyadicFloorTime_lt (n : ℕ) (t : ℝ≥0) :
    dist (dyadicFloorTime n t) t < (2 : ℝ) ^ (-(n : ℝ)) := by
  have hle : (dyadicFloorTime n t : ℝ) ≤ (t : ℝ) := by exact_mod_cast dyadicFloorTime_le n t
  have hlt : (t : ℝ) < (dyadicFloorTime n t : ℝ) + 1 / (2 : ℝ) ^ n := by
    exact_mod_cast lt_dyadicFloorTime_add n t
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, Real.rpow_neg zero_le_two,
    Real.rpow_natCast, one_div] at *; linarith

/-- `dyadicFloorTime n` is monotone in the time argument `t`. -/
lemma monotone_dyadicFloorTime (n : ℕ) : Monotone (dyadicFloorTime n) := fun a b hst ↦
  div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity)))
    (by positivity)

/-- Doubling the grid resolution either doubles `⌊t * 2 ^ n⌋₊` or doubles it and adds `1`. -/
lemma floor_mul_two_pow_succ_eq (n : ℕ) (t : ℝ≥0) :
    ⌊t * 2 ^ (n + 1)⌋₊ = 2 * ⌊t * 2 ^ n⌋₊ ∨ ⌊t * 2 ^ (n + 1)⌋₊ = 2 * ⌊t * 2 ^ n⌋₊ + 1 := by
  let j := ⌊t * 2 ^ n⌋₊
  have hlo : (2 * j : ℕ) ≤ t * 2 ^ (n + 1) := by
    calc ((2 * j : ℕ) : ℝ≥0) = 2 * (j : ℝ≥0) := by push_cast; rfl
      _ ≤ 2 * (t * 2 ^ n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) bot_le
      _ = t * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hhi : t * 2 ^ (n + 1) < (2 * j + 2 : ℕ) := by
    calc t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by rw [pow_succ]; ring
      _ < 2 * ((j : ℝ≥0) + 1) := by gcongr; exact Nat.lt_floor_add_one _
      _ = ((2 * j + 2 : ℕ) : ℝ≥0) := by push_cast; ring
  have hge := (Nat.le_floor_iff (by positivity)).mpr hlo
  have hlt := (Nat.floor_lt (by positivity)).mpr hhi; omega

/-- Step dichotomy for `dyadicFloorTime`: refining from level `n` to `n + 1` either leaves the
projection unchanged or advances it by `1 / 2 ^ (n + 1)`. -/
lemma dyadicFloorTime_succ_eq_or (n : ℕ) (t : ℝ≥0) :
    dyadicFloorTime (n + 1) t = dyadicFloorTime n t ∨
      dyadicFloorTime (n + 1) t = dyadicFloorTime n t + 1 / 2 ^ (n + 1) := by
  have hdbl (j : ℕ) : ((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1) = (j : ℝ≥0) / 2 ^ n := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_two, mul_div_mul_left _ _ two_ne_zero]
  rcases floor_mul_two_pow_succ_eq n t with h | h
  · exact Or.inl (by rw [dyadicFloorTime_def, dyadicFloorTime_def, h, hdbl])
  · exact Or.inr (by
      rw [dyadicFloorTime_def, dyadicFloorTime_def, h, Nat.cast_add, Nat.cast_one, add_div, hdbl])

/-- Refining the dyadic grid level increases `dyadicFloorTime n t`. -/
lemma monotone_level_dyadicFloorTime (t : ℝ≥0) : Monotone (fun n ↦ dyadicFloorTime n t) :=
  monotone_nat_of_le_succ fun n ↦ by
    rcases dyadicFloorTime_succ_eq_or n t with h | h
    · exact h.symm.le
    · exact h ▸ le_self_add

/-- As `n → ∞`, `dyadicFloorTime n t` converges to `t`. -/
lemma tendsto_dyadicFloorTime (t : ℝ≥0) : Tendsto (fun n ↦ dyadicFloorTime n t) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).congr
      fun n ↦ by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨N, fun n hn ↦ (dist_dyadicFloorTime_lt n t).trans_le ?_⟩
  simpa [Real.dist_eq, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)] using (hN n hn).le

end DyadicFloor

/-! ### 2. Deterministic Dyadic Chaining and Hölder Estimate -/

section DyadicChaining

private lemma two_rpow_neg_lt_one {γ : ℝ} (hγ : 0 < γ) : (2 : ℝ) ^ (-γ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)

private lemma summable_two_rpow_neg_succ {γ : ℝ} (hγ : 0 < γ) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ))) := by
  refine ((summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
    (two_rpow_neg_lt_one hγ)).mul_left (C * (2 : ℝ) ^ (-γ))).congr fun n ↦ ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) n, ← Real.rpow_mul zero_le_two, mul_assoc,
    ← Real.rpow_add zero_lt_two]; congr 2; push_cast; ring

private lemma tsum_shift_two_rpow_neg_succ {γ : ℝ} (hγ : 0 < γ) (C : ℝ) (N : ℕ) :
    (∑' m : ℕ, C * (2 : ℝ) ^ (-γ * ((N + m + 1 : ℕ) : ℝ))) =
      C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) / (1 - (2 : ℝ) ^ (-γ)) := by
  have hterm (m : ℕ) : C * (2 : ℝ) ^ (-γ * ((N + m + 1 : ℕ) : ℝ)) =
      (C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ m := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) m, ← Real.rpow_mul zero_le_two, mul_assoc,
      ← Real.rpow_add zero_lt_two]; congr 2; push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
    (two_rpow_neg_lt_one hγ), div_eq_mul_inv]

private lemma exists_nat_two_pow_bracket {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) < δ ∧ δ ≤ (2 : ℝ) ^ (-(N : ℝ)) := by
  let N := Nat.log 2 ⌊δ⁻¹⌋₊
  have hfl_ne : ⌊δ⁻¹⌋₊ ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr ((one_le_inv₀ hδ0).mpr hδ1))
  refine ⟨N, ?_, ?_⟩
  · have hlt : δ⁻¹ < ((2 ^ (N + 1) : ℕ) : ℝ) := (Nat.lt_floor_add_one δ⁻¹).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two ⌊δ⁻¹⌋₊))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ0) (by simpa using hlt)
  · have hle : ((2 ^ N : ℕ) : ℝ) ≤ δ⁻¹ :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : ((2 ^ N : ℕ) : ℝ) ≤ ⌊δ⁻¹⌋₊).trans
        (Nat.floor_le (by positivity))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact inv_inv δ ▸ inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) (by simpa using hle)

variable {E : Type*} [PseudoMetricSpace E]
private lemma holderOnWith_of_dist_le {f : ℝ≥0 → E} {s : Set ℝ≥0} {C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * (dist x y) ^ γ) :
    HolderOnWith (NNReal.mk C hC) (NNReal.mk γ hγ) f s := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist]
  refine (ENNReal.ofReal_le_ofReal (h x hx y hy)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ]
  exact congrArg (· * _) (ENNReal.ofReal_coe_nnreal (p := NNReal.mk C hC))

/-- **Deterministic Dyadic Chaining — Step Bound**: adjacent dyadic control `≤ C * 2 ^ (-γ n)` for
`k < K * 2 ^ n` (`0 ≤ C`) implies `dist (f (dyadicFloorTime (n + 1) t)) (f (dyadicFloorTime n t))`
`≤ C * 2 ^ (-γ (n + 1))` for all `t ∈ Set.Icc 0 K` and `n : ℕ`. -/
theorem dist_dyadicFloorTime_succ_le {f : ℝ≥0 → E} {K : ℕ} {C γ : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
      dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        C * (2 : ℝ) ^ (-γ * (n : ℝ)))
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) K) (n : ℕ) :
    dist (f (dyadicFloorTime (n + 1) t)) (f (dyadicFloorTime n t)) ≤
      C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) := by
  have hrhs : 0 ≤ C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) :=
    mul_nonneg hC (Real.rpow_nonneg zero_le_two _)
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simpa only [dyadicFloorTime_natCast, dist_self] using hrhs
  · rcases dyadicFloorTime_succ_eq_or n t with heq | hstep
    · simpa only [heq, dist_self] using hrhs
    · let k := 2 * ⌊t * 2 ^ n⌋₊
      have hk_lt : k < K * 2 ^ (n + 1) := by
        have hfl : ⌊t * 2 ^ n⌋₊ < K * 2 ^ n := by
          rw [Nat.floor_lt (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
          exact mul_lt_mul_of_pos_right hlt (by positivity)
        calc 2 * ⌊t * 2 ^ n⌋₊ < 2 * (K * 2 ^ n) := Nat.mul_lt_mul_of_pos_left hfl zero_lt_two
          _ = K * 2 ^ (n + 1) := by rw [pow_succ']; ring
      have h2 : dyadicFloorTime n t = (k : ℝ≥0) / 2 ^ (n + 1) := by
        rw [dyadicFloorTime_def, pow_succ', Nat.cast_mul, Nat.cast_two,
          mul_div_mul_left _ _ two_ne_zero]
      rw [hstep, h2, ← add_div, ← Nat.cast_one, ← Nat.cast_add, dist_comm]
      exact hinc (n + 1) k hk_lt

private lemma local_chaining_ordered {f g : ℝ≥0 → E} {K : ℕ} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
      dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        C * (2 : ℝ) ^ (-γ * (n : ℝ)))
    (htail : ∀ {t : ℝ≥0}, t ∈ Set.Icc (0 : ℝ≥0) K → ∀ N : ℕ,
      dist (f (dyadicFloorTime N t)) (g t) ≤
        C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) / (1 - (2 : ℝ) ^ (-γ)))
    {s t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) K) (ht : t ∈ Set.Icc (0 : ℝ≥0) K)
    (hst : s < t) (hdist1 : dist s t ≤ 1) :
    dist (g s) (g t) ≤ ((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)) * C * (dist s t) ^ γ := by
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr (two_rpow_neg_lt_one hγ)
  have hdist_eq : dist s t = (t : ℝ) - (s : ℝ) := by
    rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (by exact_mod_cast hst)), neg_sub]
  obtain ⟨N, hN_lo, hN_hi⟩ :=
    exists_nat_two_pow_bracket (hdist_eq ▸ sub_pos.mpr (by exact_mod_cast hst)) hdist1
  let j := ⌊s * 2 ^ N⌋₊; let m := ⌊t * 2 ^ N⌋₊
  have hj_lt : j < K * 2 ^ N := by
    dsimp [j]; rw [Nat.floor_lt (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hst ht.2) (by positivity)
  have hjm_le : j ≤ m := Nat.floor_mono (mul_le_mul_of_nonneg_right hst.le (by positivity))
  have hm_lt : m < j + 2 := by
    dsimp [m]; rw [Nat.floor_lt (by positivity)]
    have hts_pow : ((t : ℝ) - (s : ℝ)) * (2 : ℝ) ^ N ≤ 1 := by
      calc ((t : ℝ) - (s : ℝ)) * (2 : ℝ) ^ N
          ≤ (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right (hdist_eq ▸ hN_hi) (by positivity)
        _ = 1 := by rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    have hs_nn : s * 2 ^ N < (j : ℝ≥0) + 1 := Nat.lt_floor_add_one (s * 2 ^ N)
    have hs_fl : (s : ℝ) * (2 : ℝ) ^ N < (j : ℝ) + 1 := by exact_mod_cast hs_nn
    exact_mod_cast (show (t : ℝ) * (2 : ℝ) ^ N < ((j + 2 : ℕ) : ℝ) by push_cast; linarith)
  have hmid : dist (f (dyadicFloorTime N s)) (f (dyadicFloorTime N t)) ≤
      C * (2 : ℝ) ^ (-γ * (N : ℝ)) := by
    rcases (by omega : m = j ∨ m = j + 1) with hmj | hmj
    · have heq : dyadicFloorTime N s = dyadicFloorTime N t := by
        rw [dyadicFloorTime_def, dyadicFloorTime_def]
        exact congrArg (fun x : ℕ ↦ (x : ℝ≥0) / 2 ^ N) hmj.symm
      simpa only [heq, dist_self] using mul_nonneg hC (Real.rpow_nonneg zero_le_two _)
    · rw [dyadicFloorTime_def, dyadicFloorTime_def]
      change dist (f ((j : ℝ≥0) / 2 ^ N)) (f ((m : ℝ≥0) / 2 ^ N)) ≤ _; exact hmj ▸ hinc N j hj_lt
  have hscale_le : (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) ≤ (dist s t) ^ γ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hN_lo.le hγ.le
    rw [← Real.rpow_mul zero_le_two] at h1
    rwa [show -((N + 1 : ℕ) : ℝ) * γ = -γ * ((N + 1 : ℕ) : ℝ) by ring] at h1
  have htri : dist (g s) (g t) ≤ dist (f (dyadicFloorTime N s)) (g s) +
      dist (f (dyadicFloorTime N s)) (f (dyadicFloorTime N t)) +
      dist (f (dyadicFloorTime N t)) (g t) := by
    linarith [dist_triangle (g s) (f (dyadicFloorTime N s)) (g t),
      dist_triangle (f (dyadicFloorTime N s)) (f (dyadicFloorTime N t)) (g t),
      dist_comm (g s) (f (dyadicFloorTime N s))]
  have hcomb : 2 * (C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) / (1 - (2 : ℝ) ^ (-γ))) +
      C * (2 : ℝ) ^ (-γ * (N : ℝ)) =
      ((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)) * C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) := by
    have hp : (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    have hs1 : (2 : ℝ) ^ (-γ * (N : ℝ)) = (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    rw [hs1, mul_div_assoc', div_add' _ _ _ h1sub.ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact congrArg (· / (1 - (2 : ℝ) ^ (-γ)))
      (by linear_combination -C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) * hp)
  exact (by linarith [htail hs N, htail ht N, hmid, htri] : dist (g s) (g t) ≤ _).trans
    (hcomb.trans_le (mul_le_mul_of_nonneg_left hscale_le
      (mul_nonneg (div_nonneg (by positivity) h1sub.le) hC)))

private lemma subdiv_holder_le {g : ℝ≥0 → E} {K : ℕ} (hK : 1 ≤ K) {L γ : ℝ}
    (hloc : ∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K → dist s t ≤ 1 →
      dist (g s) (g t) ≤ L * (dist s t) ^ γ)
    {s t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) K) (ht : t ∈ Set.Icc (0 : ℝ≥0) K) :
    dist (g s) (g t) ≤ (K : ℝ) ^ (1 - γ) * L * (dist s t) ^ γ := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hord : ∀ {a b : ℝ≥0}, a ∈ Set.Icc (0 : ℝ≥0) K → b ∈ Set.Icc (0 : ℝ≥0) K → a ≤ b →
      dist (g a) (g b) ≤ (K : ℝ) ^ (1 - γ) * L * (dist a b) ^ γ := fun {a b} ha hb hab ↦ by
    let u : ℕ → ℝ≥0 := fun i ↦ a + ((min i K : ℕ) : ℝ≥0) / (K : ℝ≥0) * (b - a)
    have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) K := fun i ↦ ⟨bot_le, by
      have hfrac : ((min i K : ℕ) : ℝ≥0) / (K : ℝ≥0) ≤ 1 := by
        rw [div_le_one₀ (by positivity)]; exact_mod_cast min_le_right i K
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hfrac bot_le) a).trans
        (by rw [one_mul, add_tsub_cancel_of_le hab]; exact hb.2)⟩
    have hu_step : ∀ i < K, dist (u i) (u (i + 1)) = dist a b / (K : ℝ) := fun i hi ↦ by
      have hui : u i = a + (i : ℝ≥0) / (K : ℝ≥0) * (b - a) := by dsimp [u]; rw [min_eq_left hi.le]
      have hui1 : u (i + 1) = a + ((i + 1 : ℕ) : ℝ≥0) / (K : ℝ≥0) * (b - a) := by
        dsimp [u]; rw [min_eq_left (Nat.succ_le_of_lt hi)]
      have hle_u : u i ≤ u (i + 1) := by rw [hui, hui1]; gcongr; exact Nat.le_succ i
      have hdist_ab : dist a b = (b : ℝ) - (a : ℝ) := by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab)), neg_sub]
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle_u)), neg_sub,
        hui, hui1]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_sub hab, hdist_ab]; push_cast; field_simp [hK_pos.ne']; ring
    have hdist_ab_le : dist a b ≤ K := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (mod_cast hab))]
      linarith [a.coe_nonneg, (show (b : ℝ) ≤ K from mod_cast hb.2)]
    have hK_exp : (K : ℝ) * (K : ℝ) ^ (-γ) = (K : ℝ) ^ (1 - γ) :=
      (by rw [Real.rpow_one] : (K : ℝ) * (K : ℝ) ^ (-γ) = (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-γ)).trans
        (by rw [← Real.rpow_add hK_pos, sub_eq_add_neg])
    have hu0 : u 0 = a := by simp [u]
    have huK : u K = b := by
      simp only [u, min_self, div_self (by positivity : (K : ℝ≥0) ≠ 0), one_mul,
        add_tsub_cancel_of_le hab]
    calc dist (g a) (g b)
        ≤ ∑ i ∈ Finset.range K, dist (g (u i)) (g (u (i + 1))) := by
          rw [← hu0, ← huK]; exact dist_le_range_sum_dist (fun i ↦ g (u i)) K
      _ ≤ ∑ i ∈ Finset.range K, L * (dist a b / (K : ℝ)) ^ γ := Finset.sum_le_sum fun i hi ↦ by
          have hi_lt : i < K := Finset.mem_range.mp hi
          exact (hu_step i hi_lt) ▸ hloc (hu_mem i) (hu_mem (i + 1))
            ((hu_step i hi_lt).trans_le ((div_le_one hK_pos).mpr hdist_ab_le))
      _ = (K : ℝ) ^ (1 - γ) * L * (dist a b) ^ γ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Real.div_rpow dist_nonneg hK_pos.le, div_eq_mul_inv, ← Real.rpow_neg hK_pos.le,
            ← hK_exp]; ring
  rcases le_total s t with hst | hts
  · exact hord hs ht hst
  · rw [dist_comm (g s), dist_comm s t]; exact hord ht hs hts

/-- Core deterministic chaining estimate for any pointwise limit `g : ℝ≥0 → E` of
`n ↦ f (dyadicFloorTime n t)` on `[0, K]`, establishing uniform convergence, the sharp local
Hölder bound (`dist s t ≤ 1`), and the `K`-subdivision global Hölder bound (`1 ≤ K`). -/
theorem dist_le_of_tendsto_dyadicFloorTime {f g : ℝ≥0 → E} {K : ℕ} {C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
      dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        C * (2 : ℝ) ^ (-γ * (n : ℝ)))
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ≥0) K, Tendsto (fun n ↦ f (dyadicFloorTime n t)) atTop (𝓝 (g t))) :
    TendstoUniformlyOn (fun n t ↦ f (dyadicFloorTime n t)) g atTop (Set.Icc (0 : ℝ≥0) K) ∧
      (∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K → dist s t ≤ 1 →
        dist (g s) (g t) ≤ ((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)) * C * (dist s t) ^ γ) ∧
      (1 ≤ K → ∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K →
        dist (g s) (g t) ≤
          (K : ℝ) ^ (1 - γ) * (((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ))) * C * (dist s t) ^ γ) := by
  have htail : ∀ {t : ℝ≥0}, t ∈ Set.Icc (0 : ℝ≥0) K → ∀ N : ℕ,
      dist (f (dyadicFloorTime N t)) (g t) ≤
        C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) / (1 - (2 : ℝ) ^ (-γ)) := fun ht N ↦ by
    refine (dist_le_tsum_of_dist_le_of_tendsto _ (fun n ↦ ?_) (summable_two_rpow_neg_succ hγ C)
      (hlim _ ht) N).trans_eq (tsum_shift_two_rpow_neg_succ hγ C N)
    rw [dist_comm]; exact dist_dyadicFloorTime_succ_le hC hinc ht n
  have hunif :
      TendstoUniformlyOn (fun n t ↦ f (dyadicFloorTime n t)) g atTop (Set.Icc (0 : ℝ≥0) K) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have htend0 : Tendsto (fun N : ℕ ↦
        C * (2 : ℝ) ^ (-γ * ((N + 1 : ℕ) : ℝ)) / (1 - (2 : ℝ) ^ (-γ))) atTop (𝓝 0) := by
      simpa [zero_div] using
        (summable_two_rpow_neg_succ hγ C).tendsto_atTop_zero.div_const (1 - (2 : ℝ) ^ (-γ))
    filter_upwards [(tendsto_order.mp htend0).2 ε hε] with N hN t ht
    exact dist_comm (g t) _ ▸ (htail ht N).trans_lt hN
  have hloc : ∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K → dist s t ≤ 1 →
      dist (g s) (g t) ≤ ((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)) * C * (dist s t) ^ γ := by
    intro s t hs ht hdist1
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact local_chaining_ordered hC hγ hinc htail hs ht hst hdist1
    · simp [Real.zero_rpow hγ.ne']
    · rw [dist_comm (g s), dist_comm s t]
      exact local_chaining_ordered hC hγ hinc htail ht hs hts (dist_comm s t ▸ hdist1)
  exact ⟨hunif, hloc, fun hK {s t} hs ht ↦ by
    simpa only [mul_assoc] using subdiv_holder_le hK hloc hs ht⟩

/-- `HolderOnWith` consequence for any pointwise limit `g : ℝ≥0 → E` of `f (dyadicFloorTime n t)`
on `[0, K]` when `1 ≤ K`. -/
theorem holderOnWith_of_tendsto_dyadicFloorTime {f g : ℝ≥0 → E} {K : ℕ} (hK : 1 ≤ K)
    {C γ : ℝ≥0} (hγ : 0 < γ)
    (hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
      dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        (C : ℝ) * (2 : ℝ) ^ (-(γ : ℝ) * (n : ℝ)))
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ≥0) K, Tendsto (fun n ↦ f (dyadicFloorTime n t)) atTop (𝓝 (g t))) :
    ∃ C' : ℝ≥0, HolderOnWith C' γ g (Set.Icc (0 : ℝ≥0) K) := by
  have hγr : 0 < (γ : ℝ) := hγ
  obtain ⟨-, -, hglob⟩ := dist_le_of_tendsto_dyadicFloorTime C.coe_nonneg hγr hinc hlim
  have hM : 0 ≤ (K : ℝ) ^ (1 - (γ : ℝ)) *
      (((2 : ℝ) ^ (γ : ℝ) + 1) / (1 - (2 : ℝ) ^ (-(γ : ℝ)))) * (C : ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)
      (div_nonneg (by positivity) (sub_nonneg.mpr (two_rpow_neg_lt_one hγr).le))) C.coe_nonneg
  exact ⟨_, holderOnWith_of_dist_le hM γ.coe_nonneg fun s hs t ht ↦ hglob hK hs ht⟩

/-- **Deterministic Dyadic Chaining and Hölder Estimate**: in a complete pseudometric space,
dyadic increment bounds `≤ C * 2 ^ (-γ n)` (`0 ≤ C`, `0 < γ`) yield uniform convergence of
`f ∘ dyadicFloorTime n` on `[0, K]` to a continuous limit `g` agreeing with `f` on dyadics and
satisfying sharp local (`dist s t ≤ 1`) and global (`1 ≤ K`) `γ`-Hölder bounds. -/
theorem exists_tendstoUniformlyOn_dyadicFloorTime [CompleteSpace E] {f : ℝ≥0 → E} {K : ℕ}
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
      dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        C * (2 : ℝ) ^ (-γ * (n : ℝ))) :
    ∃ g : ℝ≥0 → E,
      TendstoUniformlyOn (fun n t ↦ f (dyadicFloorTime n t)) g atTop (Set.Icc (0 : ℝ≥0) K) ∧
      ContinuousOn g (Set.Icc (0 : ℝ≥0) K) ∧
      (∀ (m k : ℕ), k ≤ K * 2 ^ m → g ((k : ℝ≥0) / 2 ^ m) = f ((k : ℝ≥0) / 2 ^ m)) ∧
      (∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K → dist s t ≤ 1 →
        dist (g s) (g t) ≤ ((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ)) * C * (dist s t) ^ γ) ∧
      (1 ≤ K → ∀ {s t : ℝ≥0}, s ∈ Set.Icc (0 : ℝ≥0) K → t ∈ Set.Icc (0 : ℝ≥0) K →
        dist (g s) (g t) ≤
          (K : ℝ) ^ (1 - γ) * (((2 : ℝ) ^ γ + 1) / (1 - (2 : ℝ) ^ (-γ))) * C * (dist s t) ^ γ) := by
  classical
  have hcauchy : ∀ t ∈ Set.Icc (0 : ℝ≥0) K, CauchySeq (fun n ↦ f (dyadicFloorTime n t)) :=
    fun t ht ↦ cauchySeq_of_dist_le_of_summable _ (fun n ↦ by
      rw [dist_comm]; exact dist_dyadicFloorTime_succ_le hC hinc ht n)
      (summable_two_rpow_neg_succ hγ C)
  let IsDyadicInK : ℝ≥0 → Prop := fun t ↦ ∃ m k : ℕ, k ≤ K * 2 ^ m ∧ t = (k : ℝ≥0) / 2 ^ m
  let g : ℝ≥0 → E := fun t ↦
    if IsDyadicInK t then f t
    else if hI : t ∈ Set.Icc (0 : ℝ≥0) K then
      Classical.choose (cauchySeq_tendsto_of_complete (hcauchy t hI))
    else f t
  have hlim : ∀ t ∈ Set.Icc (0 : ℝ≥0) K,
      Tendsto (fun n ↦ f (dyadicFloorTime n t)) atTop (𝓝 (g t)) := fun t ht ↦ by
    by_cases hD : IsDyadicInK t
    · simp only [g, ite_eq_left_iff.mpr fun h ↦ (h hD).elim]
      obtain ⟨m, k, -, rfl⟩ := hD
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (dyadicFloorTime_dyadic hn k).symm ▸ rfl
    · simp only [g, ite_eq_right_iff.mpr fun h ↦ (hD h).elim, dite_eq_left ht]
      exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy t ht))
  obtain ⟨hunif, hloc, hglob⟩ := dist_le_of_tendsto_dyadicFloorTime hC hγ hinc hlim
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ≥0) K) := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · refine Set.Subsingleton.continuousOn (fun x hx y hy ↦ ?_) g
      exact (le_antisymm (by simpa using hx.2) hx.1).trans
        (le_antisymm (by simpa using hy.2) hy.1).symm
    · obtain ⟨C', hC'⟩ := holderOnWith_of_tendsto_dyadicFloorTime hKpos
        (C := NNReal.mk C hC) (γ := NNReal.mk γ hγ.le) (NNReal.mk_pos.mpr hγ) hinc hlim
      exact hC'.continuousOn (NNReal.mk_pos.mpr hγ)
  exact ⟨g, hunif, hcont, fun m k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨m, k, hk, rfl⟩).elim,
    hloc, hglob⟩

end DyadicChaining

/-! ### 3. Maximal Dyadic Increment Bound for Kolmogorov Processes -/

section DyadicMaximal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E]
  {P : Measure Ω} {p q : ℝ} {M : ℝ≥0} {X : ℝ≥0 → Ω → E}
private lemma edist_dyadic_succ_eq (k n : ℕ) :
    edist ((k : ℝ≥0) / 2 ^ n) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hle : (k : ℝ≥0) / 2 ^ n ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by gcongr; exact Nat.le_succ k
  rw [edist_dist, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast]; push_cast
  rw [← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

private lemma tsum_measure_ne_top_of_le_geometric {s : ℕ → Set Ω} {c r : ℝ≥0∞}
    (hc : c ≠ ⊤) (hr : r < 1) (hle : ∀ n, P (s n) ≤ c * r ^ n) :
    (∑' n : ℕ, P (s n)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne')) ?_
  calc (∑' n : ℕ, P (s n)) ≤ ∑' n : ℕ, c * r ^ n := tsum_le_tsum hle
    _ = c * ∑' n : ℕ, r ^ n := ENNReal.tsum_mul_left
    _ = c * (1 - r)⁻¹ := by rw [ENNReal.tsum_geometric]

private lemma two_pow_inv_rpow_div_ofReal_eq (q α : ℝ) (n : ℕ) :
    ((2 : ℝ≥0∞) ^ n)⁻¹ ^ q / ENNReal.ofReal ((2 : ℝ) ^ (-α * (n : ℝ))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(q - α))) ^ n := by
  have h1 : ((2 : ℝ≥0∞) ^ n)⁻¹ ^ q = ENNReal.ofReal ((2 : ℝ) ^ (-q * (n : ℝ))) := by
    rw [show ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _), ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have h2 : (ENNReal.ofReal ((2 : ℝ) ^ (-α * (n : ℝ))))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ (α * (n : ℝ))) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_neg zero_le_two]; congr 2; ring
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ (-(q - α))) ^ n =
      ENNReal.ofReal ((2 : ℝ) ^ (-(q - α) * (n : ℝ))) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - α))) n, ← Real.rpow_mul zero_le_two]
  rw [div_eq_mul_inv, h1, h2, h3, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_add zero_lt_two]; congr 2; ring

/-- **Maximal Dyadic Increment Moment Bound** for `IsKolmogorovProcess`: the `p`-th lower Lebesgue
integral of the maximal level-`n` dyadic increment over `k : Fin (K * 2 ^ n)` is at most
`K * M * ((2 ^ n)⁻¹) ^ (q - 1)`. -/
theorem IsKolmogorovProcess.lintegral_iSup_dyadic_edist_rpow_le
    (hX : IsKolmogorovProcess X P p q M) (K n : ℕ) :
    ∫⁻ ω, (⨆ k : Fin (K * 2 ^ n),
        edist (X ((k.val : ℝ≥0) / 2 ^ n) ω) (X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)) ^ p ∂P ≤
      (K : ℝ≥0∞) * (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ (q - 1) := by
  let D (k : Fin (K * 2 ^ n)) (ω : Ω) : ℝ≥0∞ :=
    edist (X ((k.val : ℝ≥0) / 2 ^ n) ω) (X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)
  have hpoint (ω : Ω) : (⨆ k, D k ω) ^ p ≤ ∑ k, D k ω ^ p := by
    rw [ENNReal.iSup_rpow_of_pos hX.p_pos]
    exact iSup_le fun k ↦ Finset.single_le_sum (f := fun j ↦ D j ω ^ p)
      (fun j hj ↦ bot_le) (Finset.mem_univ k)
  have hgrid : ((2 : ℝ≥0∞) ^ n) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ q = ((2 : ℝ≥0∞) ^ n)⁻¹ ^ (q - 1) := by
    nth_rw 1 [← inv_inv ((2 : ℝ≥0∞) ^ n), ← ENNReal.rpow_neg_one]
    rw [← ENNReal.rpow_add (-1) q
      (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero n two_ne_zero))]; congr 1; ring
  calc ∫⁻ ω, (⨆ k, D k ω) ^ p ∂P
      ≤ ∫⁻ ω, ∑ k, D k ω ^ p ∂P := lintegral_mono hpoint
    _ = ∑ k, ∫⁻ ω, D k ω ^ p ∂P :=
        lintegral_finsetSum Finset.univ fun k hk ↦ hX.measurable_edist.pow_const p
    _ ≤ ∑ k : Fin (K * 2 ^ n), (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ q :=
        Finset.sum_le_sum fun k hk ↦ by
          simpa only [D, edist_dyadic_succ_eq] using
            hX.kolmogorovCondition ((k.val : ℝ≥0) / 2 ^ n) (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n)
    _ = (K : ℝ≥0∞) * (M : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ n) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ q) := by
        simp [Finset.sum_const]; ac_rfl
    _ = (K : ℝ≥0∞) * (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ (q - 1) := by rw [hgrid]

/-- **Maximal Dyadic Increment Moment Bound** for `IsAEKolmogorovProcess`: for any measure `P` and
any `K, n : ℕ`,
`∫⁻ ω, (⨆ k : Fin (K * 2 ^ n), edist (X (k / 2 ^ n) ω) (X ((k + 1) / 2 ^ n) ω)) ^ p ∂P`
`≤ K * M * ((2 ^ n)⁻¹) ^ (q - 1)`. -/
theorem IsAEKolmogorovProcess.lintegral_iSup_dyadic_edist_rpow_le
    (hX : IsAEKolmogorovProcess X P p q M) (K n : ℕ) :
    ∫⁻ ω, (⨆ k : Fin (K * 2 ^ n),
        edist (X ((k.val : ℝ≥0) / 2 ^ n) ω) (X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)) ^ p ∂P ≤
      (K : ℝ≥0∞) * (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ^ (q - 1) := by
  have hae : (fun ω ↦ (⨆ k : Fin (K * 2 ^ n),
      edist (X ((k.val : ℝ≥0) / 2 ^ n) ω) (X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)) ^ p) =ᵐ[P]
    (fun ω ↦ (⨆ k : Fin (K * 2 ^ n), edist (hX.mk X ((k.val : ℝ≥0) / 2 ^ n) ω)
      (hX.mk X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)) ^ p) := by
    filter_upwards [ae_all_iff.mpr fun j : Fin (K * 2 ^ n + 1) ↦
      hX.ae_eq_mk ((j.val : ℝ≥0) / 2 ^ n)] with ω hω
    refine congrArg (· ^ p) (iSup_congr fun k ↦ ?_)
    have hk0 := hω ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hk1 := hω ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    dsimp at hk0 hk1; rw [hk0, hk1]
  rw [lintegral_congr_ae hae]
  exact hX.IsKolmogorovProcess_mk.lintegral_iSup_dyadic_edist_rpow_le K n

private lemma measure_two_rpow_lt_le {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (γ : ℝ) (n : ℕ) (hInt : ∫⁻ ω, f ω ^ p ∂P ≤ B) :
    P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-γ * (n : ℝ))) < f ω} ≤
      B / ENNReal.ofReal ((2 : ℝ) ^ (-(γ * p) * (n : ℝ))) := by
  let ε : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(γ * p) * (n : ℝ)))
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)).ne'
  have hsub : {ω | ENNReal.ofReal ((2 : ℝ) ^ (-γ * (n : ℝ))) < f ω} ⊆ {ω | ε ≤ f ω ^ p} :=
    fun ω hω ↦ by
      have heq : ENNReal.ofReal ((2 : ℝ) ^ (-γ * (n : ℝ))) ^ p = ε := by
        dsimp [ε]
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
          ← Real.rpow_mul zero_le_two]; congr 2; ring
      exact heq ▸ (ENNReal.rpow_lt_rpow hω hp).le
  exact ((measure_mono hsub).trans
    (meas_ge_le_lintegral_div (hf.pow_const p) hε0 ENNReal.ofReal_ne_top)).trans
    (ENNReal.div_le_div_right hInt ε)

/-- **Summable Maximal Dyadic Tail Probabilities** for `IsAEKolmogorovProcess`: for any
`γ < (q - 1) / p` (in particular when `1 < q` and `0 < γ < (q - 1) / p`), the outer-measure series
`∑' n, P {ω | 2 ^ (-γ n) < ⨆ k : Fin (K * 2 ^ n), edist (X (k / 2 ^ n) ω) (X ((k + 1) / 2 ^ n) ω)}`
is finite (`≠ ⊤`), without requiring finiteness of `P`. -/
theorem IsAEKolmogorovProcess.tsum_measure_iSup_dyadic_edist_gt_ne_top
    (hX : IsAEKolmogorovProcess X P p q M) {γ : ℝ} (hγ : γ < (q - 1) / p) (K : ℕ) :
    (∑' n : ℕ, P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-γ * (n : ℝ))) <
      ⨆ k : Fin (K * 2 ^ n),
        edist (X ((k.val : ℝ≥0) / 2 ^ n) ω) (X (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)}) ≠ ⊤ := by
  have hr : ENNReal.ofReal ((2 : ℝ) ^ (-(q - 1 - γ * p))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (two_rpow_neg_lt_one (sub_pos.mpr ((lt_div_iff₀ hX.p_pos).mp hγ)))
  refine tsum_measure_ne_top_of_le_geometric (c := (K : ℝ≥0∞) * (M : ℝ≥0∞))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.coe_ne_top) hr fun n ↦ ?_
  exact (measure_two_rpow_lt_le (AEMeasurable.iSup fun k ↦ hX.aemeasurable_edist) hX.p_pos γ n
    (hX.lintegral_iSup_dyadic_edist_rpow_le K n)).trans_eq
    (by rw [mul_div_assoc, two_pow_inv_rpow_div_ofReal_eq (q - 1) (γ * p) n])

end DyadicMaximal

/-! ### 4. The Kolmogorov–Chentsov Continuous and Locally Hölder Modification Theorem -/

section KolmogorovChentsov

private noncomputable def kcExponentSeq (p q : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * ((q - 1) / p)

private lemma kcExponentSeq_pos {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (m : ℕ) :
    0 < kcExponentSeq p q m :=
  mul_pos (div_pos (by positivity) (by positivity)) (div_pos (sub_pos.mpr hq) hp)

private lemma kcExponentSeq_lt {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (m : ℕ) :
    kcExponentSeq p q m < (q - 1) / p := by
  dsimp [kcExponentSeq]
  have hfrac : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self (m + 1))
  nlinarith [div_pos (sub_pos.mpr hq) hp]

private lemma exists_le_kcExponentSeq {p q γ : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hγ : γ < (q - 1) / p) : ∃ m : ℕ, γ ≤ kcExponentSeq p q m := by
  have hqp : 0 < (q - 1) / p := div_pos (sub_pos.mpr hq) hp
  have hgap : 0 < 1 - γ / ((q - 1) / p) := sub_pos.mpr ((div_lt_one hqp).mpr hγ)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - γ / ((q - 1) / p)))
  refine ⟨m, (div_le_iff₀ hqp).mp ((le_div_iff₀ (by positivity)).mpr ?_)⟩
  have h1 : 1 < ((m + 2 : ℕ) : ℝ) * (1 - γ / ((q - 1) / p)) :=
    (div_lt_iff₀ hgap).mp (hm.trans (by exact_mod_cast Nat.lt_add_of_pos_right zero_lt_two))
  linarith [show ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 by push_cast; ring]

private def kcGoodSet {Ω E : Type*} [PseudoEMetricSpace E] (p q : ℝ) (Z : ℝ≥0 → Ω → E) : Set Ω :=
  {ω | ∀ (K m : ℕ), 1 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ k : Fin (K * 2 ^ n),
    edist (Z ((k.val : ℝ≥0) / 2 ^ n) ω) (Z (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-kcExponentSeq p q m * (n : ℝ)))}

private lemma IsAEKolmogorovProcess.ae_mem_kcGoodSet
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoEMetricSpace E]
    {p q : ℝ} {M : ℝ≥0} {X : ℝ≥0 → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) : ∀ᵐ ω ∂P, ω ∈ kcGoodSet p q X := by
  change ∀ᵐ ω ∂P, ∀ (K m : ℕ), 1 ≤ K → _
  refine ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun m ↦ ?_
  by_cases hK : 1 ≤ K
  · filter_upwards [ae_eventually_notMem (hX.tsum_measure_iSup_dyadic_edist_gt_ne_top
      (kcExponentSeq_lt hX.p_pos hq m) K)] with ω hω hK'
    exact hω.mono fun n hn k ↦ (le_iSup (fun j : Fin (K * 2 ^ n) ↦
      edist (X ((j.val : ℝ≥0) / 2 ^ n) ω) (X (((j.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)) k).trans
      (le_of_not_gt hn)
  · exact Eventually.of_forall fun ω hK' ↦ (hK hK').elim

private lemma IsKolmogorovProcess.measurableSet_kcGoodSet
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoEMetricSpace E]
    {p q : ℝ} {M : ℝ≥0} {Z : ℝ≥0 → Ω → E} (hZ : IsKolmogorovProcess Z P p q M) :
    MeasurableSet (kcGoodSet p q Z) := by
  have heq : kcGoodSet p q Z =
      ⋂ (K : ℕ) (m : ℕ) (hK : 1 ≤ K), ⋃ (N : ℕ), ⋂ (n : ℕ) (hn : N ≤ n) (k : Fin (K * 2 ^ n)),
        {ω | edist (Z ((k.val : ℝ≥0) / 2 ^ n) ω) (Z (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-kcExponentSeq p q m * (n : ℝ)))} := by
    ext ω
    simp only [kcGoodSet, Set.mem_ofPred_eq, eventually_atTop, Set.mem_iInter, Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hK ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
    MeasurableSet.iInter fun k ↦ measurableSet_le hZ.measurable_edist measurable_const

private lemma continuous_and_holderOnWith_limUnder_of_eventually_le
    {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {p q : ℝ} (hp : 0 < p) (hq : 1 < q) {f : ℝ≥0 → E}
    (hgood : ∀ (K m : ℕ), 1 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ k : Fin (K * 2 ^ n),
      edist (f ((k.val : ℝ≥0) / 2 ^ n)) (f (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-kcExponentSeq p q m * (n : ℝ)))) :
    Continuous (fun t ↦ limUnder atTop (fun n ↦ f (dyadicFloorTime n t))) ∧
    (∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
      ∃ C : ℝ≥0, HolderOnWith C γ
        (fun t ↦ limUnder atTop (fun n ↦ f (dyadicFloorTime n t))) (Set.Icc 0 T)) := by
  have hhold_m : ∀ {K : ℕ} (hK : 1 ≤ K) (m : ℕ),
      ∃ C : ℝ≥0, HolderOnWith C (NNReal.mk (kcExponentSeq p q m) (kcExponentSeq_pos hp hq m).le)
        (fun t ↦ limUnder atTop (fun n ↦ f (dyadicFloorTime n t))) (Set.Icc (0 : ℝ≥0) K) :=
    fun {K} hK m ↦ by
      let γ := kcExponentSeq p q m
      have hγ : 0 < γ := kcExponentSeq_pos hp hq m
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hgood K m hK)
      let Cset : Finset ℝ≥0 := insert 1 ((Finset.range N).biUnion fun n ↦
        (Finset.univ : Finset (Fin (K * 2 ^ n))).image fun k ↦
          nnDist (f ((k.val : ℝ≥0) / 2 ^ n)) (f (((k.val + 1 : ℕ) : ℝ≥0) / 2 ^ n)) *
            NNReal.mk ((2 : ℝ) ^ (γ * (n : ℝ))) (Real.rpow_nonneg zero_le_two _))
      let C : ℝ≥0 := Cset.max' (Finset.insert_nonempty 1 _)
      have h1_le_C : (1 : ℝ) ≤ (C : ℝ) :=
        mod_cast Finset.le_max' Cset 1 (Finset.mem_insert_self 1 _)
      have hinc : ∀ (n k : ℕ), k < K * 2 ^ n →
          dist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) ≤
            (C : ℝ) * (2 : ℝ) ^ (-γ * (n : ℝ)) := fun n k hk ↦ by
        by_cases hn : N ≤ n
        · have hed := hN n hn ⟨k, hk⟩; rw [edist_dist] at hed
          exact ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg zero_le_two _)).mp hed).trans
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right h1_le_C (Real.rpow_nonneg zero_le_two _))
        · let term : ℝ≥0 := nnDist (f ((k : ℝ≥0) / 2 ^ n)) (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) *
              NNReal.mk ((2 : ℝ) ^ (γ * (n : ℝ))) (Real.rpow_nonneg zero_le_two _)
          have hterm_le : (term : ℝ) ≤ (C : ℝ) := mod_cast Finset.le_max' Cset term
            (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n,
              Finset.mem_range.mpr (lt_of_not_ge hn),
              Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩⟩))
          have hcancel : (2 : ℝ) ^ (γ * (n : ℝ)) * (2 : ℝ) ^ (-γ * (n : ℝ)) = 1 := by
            rw [← Real.rpow_add zero_lt_two, show γ * (n : ℝ) + -γ * (n : ℝ) = 0 by ring,
              Real.rpow_zero]
          have hcoe : (term : ℝ) = dist (f ((k : ℝ≥0) / 2 ^ n))
              (f (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) * (2 : ℝ) ^ (γ * (n : ℝ)) := by
            rw [NNReal.coe_mul, ← dist_nnDist]; rfl
          exact (by rw [hcoe, mul_assoc, hcancel, mul_one] : dist _ _ =
            (term : ℝ) * (2 : ℝ) ^ (-γ * (n : ℝ))).trans_le
            (mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg zero_le_two _))
      obtain ⟨g₀, hunif₀, -, -, -, -⟩ :=
        exists_tendstoUniformlyOn_dyadicFloorTime C.coe_nonneg hγ hinc
      exact holderOnWith_of_tendsto_dyadicFloorTime hK (γ := NNReal.mk γ hγ.le)
        (NNReal.mk_pos.mpr hγ) hinc fun t ht ↦
        (hunif₀.tendsto_at ht).limUnder_eq ▸ hunif₀.tendsto_at ht
  have hhold : ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
      ∃ C : ℝ≥0, HolderOnWith C γ
        (fun t ↦ limUnder atTop (fun n ↦ f (dyadicFloorTime n t))) (Set.Icc 0 T) :=
    fun T γ hγlt ↦ by
      obtain ⟨K, hTK⟩ := exists_nat_gt T
      have hK1 : 1 ≤ K := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hTK
      obtain ⟨m, hm⟩ := exists_le_kcExponentSeq hp hq hγlt
      obtain ⟨Cm, hCm⟩ := hhold_m hK1 m
      have hbd : ∀ x ∈ Set.Icc (0 : ℝ≥0) K, ∀ y ∈ Set.Icc (0 : ℝ≥0) K, edist x y ≤ (K : ℝ≥0) :=
        fun x hx y hy ↦ by
          rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ← dist_nnDist,
            NNReal.dist_eq, NNReal.coe_natCast]
          have hxK : (x : ℝ) ≤ K := mod_cast hx.2; have hyK : (y : ℝ) ≤ K := mod_cast hy.2
          exact abs_le.mpr ⟨by linarith [x.coe_nonneg], by linarith [y.coe_nonneg]⟩
      exact ⟨_, (hCm.of_le hbd (NNReal.coe_le_coe.mp hm)).mono (Set.Icc_subset_Icc_right hTK.le)⟩
  refine ⟨continuous_iff_continuousAt.mpr fun t ↦ ?_, hhold⟩
  obtain ⟨K, hK⟩ := exists_nat_gt t
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hK
  obtain ⟨Cm, hCm⟩ := hhold_m hK1 0
  refine ((hCm.continuousOn (NNReal.mk_pos.mpr (kcExponentSeq_pos hp hq 0))) t
    ⟨bot_le, hK.le⟩).continuousAt ?_
  filter_upwards [Iic_mem_nhds hK] with s hs using ⟨bot_le, hs⟩

private lemma IsAEKolmogorovProcess.ae_tendsto_dyadicFloorTime
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoMetricSpace E] {p q : ℝ} {M : ℝ≥0} {X : ℝ≥0 → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (dyadicFloorTime n t) ω) atTop (𝓝 (X t ω)) := by
  have hp : 0 < p := hX.p_pos; have hq : 0 < q := hX.q_pos
  let εexp : ℝ := q / (2 * p)
  have hr : ENNReal.ofReal ((2 : ℝ) ^ (-(q - εexp * p))) < 1 := by
    rw [← ENNReal.ofReal_one]
    have hexp : 0 < q - εexp * p := by dsimp [εexp]; field_simp [hp.ne']; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (two_rpow_neg_lt_one hexp)
  have htsum : (∑' n : ℕ, P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-εexp * (n : ℝ))) <
      edist (X (dyadicFloorTime n t) ω) (X t ω)}) ≠ ⊤ := by
    refine tsum_measure_ne_top_of_le_geometric (c := (M : ℝ≥0∞)) ENNReal.coe_ne_top hr fun n ↦ ?_
    have hed_le : edist (dyadicFloorTime n t) t ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      rw [edist_dist, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((dist_dyadicFloorTime_lt n t).le.trans_eq
        (by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]))
    have hkol := (hX.kolmogorovCondition (dyadicFloorTime n t) t).trans
      (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hed_le hq.le) bot_le)
    exact (measure_two_rpow_lt_le hX.aemeasurable_edist hp εexp n hkol).trans_eq
      (by rw [mul_div_assoc, two_pow_inv_rpow_div_ofReal_eq q (εexp * p) n])
  have hεexp_pos : 0 < εexp := div_pos hq (by positivity)
  have hpow0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-εexp * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (two_rpow_neg_lt_one hεexp_pos)).congr fun n ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-εexp)) n, ← Real.rpow_mul zero_le_two]
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hpow0).2 δ hδ)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := le_of_not_gt (hN₁ n ((le_max_left N₁ N₂).trans hn))
  rw [edist_dist] at hn1
  exact ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg zero_le_two _)).mp hn1).trans_lt
    (hN₂ n ((le_max_right N₁ N₂).trans hn))

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] {p q : ℝ} {M : ℝ≥0} {X : ℝ≥0 → Ω → E}
private noncomputable def kcUnivMod (hX : IsAEKolmogorovProcess X P p q M) (x₀ : E) :
    ℝ≥0 → Ω → E := by
  classical
  let hE : Nonempty E := ⟨x₀⟩
  exact fun t ω ↦ if ω ∈ kcGoodSet p q (hX.mk X)
    then limUnder atTop (fun n ↦ hX.mk X (dyadicFloorTime n t) ω) else x₀

private lemma kcUnivMod_spec (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) (x₀ : E) :
    IsModification P (kcUnivMod hX x₀) X ∧
      ∀ ω : Ω, Continuous (fun t ↦ kcUnivMod hX x₀ t ω) ∧
        ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ kcUnivMod hX x₀ t ω) (Set.Icc 0 T) := by
  classical
  have hE : Nonempty E := ⟨x₀⟩
  refine ⟨isModification_iff.mpr fun t ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [hX.IsKolmogorovProcess_mk.IsAEKolmogorovProcess.ae_mem_kcGoodSet hq,
      hX.IsKolmogorovProcess_mk.IsAEKolmogorovProcess.ae_tendsto_dyadicFloorTime t,
      hX.ae_eq_mk t] with ω hωG hωlim hωeq
    simpa only [kcUnivMod, ite_eq_left_iff.mpr fun h ↦ (h hωG).elim] using
      hωlim.limUnder_eq.trans hωeq.symm
  · by_cases hω : ω ∈ kcGoodSet p q (hX.mk X)
    · simpa only [kcUnivMod, ite_eq_left_iff.mpr fun h ↦ (h hω).elim] using
        continuous_and_holderOnWith_limUnder_of_eventually_le
          (f := fun t ↦ hX.mk X t ω) hX.p_pos hq hω
    · simpa only [kcUnivMod, ite_eq_right_iff.mpr fun h ↦ (hω h).elim] using
        ⟨continuous_const, fun T γ hγlt ↦
          ⟨NNReal.mk ((q - 1) / p - (γ : ℝ)) (sub_nonneg.mpr hγlt.le),
            (HolderWith.const.holderOnWith (Set.Icc 0 T)).mono_const bot_le⟩⟩

/-- **Kolmogorov–Chentsov Theorem (Raw-Filtration Strongly Adapted Form)**: an
`IsAEKolmogorovProcess` (`1 < q`) into a complete metric space `E` that is `StronglyAdapted ℱ`
admits a `StronglyAdapted ℱ` modification with `P`-almost surely continuous, locally `γ`-Hölder
paths for all `(γ : ℝ) < (q - 1) / p` simultaneously (including `0 < γ < (q - 1) / p`). -/
theorem IsAEKolmogorovProcess.exists_stronglyAdapted_ae_holderOnWith_isModification
    {ℱ : Filtration ℝ≥0 mΩ} (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q)
    (hadapt : StronglyAdapted ℱ X) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧ IsModification P Y X ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧
        ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, hadapt, IsModification.refl P X,
      Eventually.of_forall fun ω ↦ (IsEmpty.false ω).elim⟩
  have hE : Nonempty E := ⟨X 0 (Classical.choice hΩ)⟩
  let Y : ℝ≥0 → Ω → E := fun t ω ↦ limUnder atTop (fun n ↦ X (dyadicFloorTime n t) ω)
  have hY_adapt : StronglyAdapted ℱ Y := fun t ↦ by
    let mℱ : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun n ↦
      (hadapt (dyadicFloorTime n t)).mono (ℱ.mono (dyadicFloorTime_le n t))
  have hmod : IsModification P Y X := isModification_iff.mpr fun t ↦ by
    filter_upwards [hX.ae_tendsto_dyadicFloorTime t] with ω hω using hω.limUnder_eq
  refine ⟨Y, hY_adapt, hmod, ?_⟩
  filter_upwards [hX.ae_mem_kcGoodSet hq] with ω hω
  exact continuous_and_holderOnWith_limUnder_of_eventually_le (f := fun t ↦ X t ω) hX.p_pos hq hω

/-- **Kolmogorov–Chentsov Theorem (Universal Pathwise Form)**: any `IsAEKolmogorovProcess` (`1 < q`)
into a complete metric space `E` admits a modification whose sample paths are continuous on `ℝ≥0`
and `γ`-Hölder on `[0, T]` (`(γ : ℝ) < (q - 1) / p`) for **every** `ω : Ω`. -/
theorem IsAEKolmogorovProcess.exists_forall_holderOnWith_isModification
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → E, IsModification P Y X ∧
      ∀ ω : Ω, Continuous (fun t ↦ Y t ω) ∧
        ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, IsModification.refl P X, fun ω ↦ (IsEmpty.false ω).elim⟩
  exact ⟨kcUnivMod hX (X 0 (Classical.choice hΩ)),
    kcUnivMod_spec hX hq (X 0 (Classical.choice hΩ))⟩

/-- **Kolmogorov–Chentsov Theorem (Almost-Sure Form)**: any `IsAEKolmogorovProcess` (`1 < q`) into
a complete metric space `E` admits a modification with `P`-almost surely continuous sample paths
that are simultaneously `γ`-Hölder on `[0, T]` for all `T : ℝ≥0` and `(γ : ℝ) < (q - 1) / p`. -/
theorem IsAEKolmogorovProcess.exists_ae_holderOnWith_isModification
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → E, IsModification P Y X ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧
        ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  obtain ⟨Y, hmod, hpaths⟩ := hX.exists_forall_holderOnWith_isModification hq
  exact ⟨Y, hmod, Eventually.of_forall hpaths⟩

/-- **Kolmogorov–Chentsov Theorem (Borel-Measurable Universal Pathwise Form)**: when `E` is a
complete, second-countable metric space equipped with its Borel σ-algebra, the universal pathwise
continuous and locally `γ`-Hölder modification `Y` can be chosen so that each coordinate `Y t` is
`Measurable`. -/
theorem IsAEKolmogorovProcess.exists_measurable_forall_holderOnWith_isModification
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ IsModification P Y X ∧
      ∀ ω : Ω, Continuous (fun t ↦ Y t ω) ∧
        ∀ (T : ℝ≥0) (γ : ℝ≥0), (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ Y t ω) (Set.Icc 0 T) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨X, fun t s hs ↦ Subsingleton.measurableSet, IsModification.refl P X,
      fun ω ↦ (IsEmpty.false ω).elim⟩
  classical
  let x₀ : E := X 0 (Classical.choice hΩ)
  have hE : Nonempty E := ⟨x₀⟩
  have hmeas : ∀ t, Measurable (kcUnivMod hX x₀ t) := fun t ↦ by
    have hsm : StronglyMeasurable (fun ω ↦
        limUnder atTop (fun n ↦ hX.mk X (dyadicFloorTime n t) ω)) :=
      StronglyMeasurable.limUnder fun n ↦
        (hX.IsKolmogorovProcess_mk.measurable (dyadicFloorTime n t)).stronglyMeasurable
    exact Measurable.ite hX.IsKolmogorovProcess_mk.measurableSet_kcGoodSet
      hsm.measurable measurable_const
  obtain ⟨hmod, hpaths⟩ := kcUnivMod_spec hX hq x₀
  exact ⟨kcUnivMod hX x₀, hmeas, hmod, hpaths⟩

end KolmogorovChentsov

/-! ### 5. Sharpness at the Critical Exponent `q = 1` and Nontrivial Witnesses -/

section SharpnessAndWitnesses

/-- The **unit-step jump process** `J_t(ω) = 1_{ω ≤ t}` (`t : ℝ≥0`, `ω : ℝ`), jumping from `0` to
`1` at `t = ω` when `ω ≥ 0`. -/
noncomputable def unitJumpProcess : ℝ≥0 → ℝ → ℝ := fun t ω ↦ if ω ≤ (t : ℝ) then 1 else 0

/-- Definitional equation for `unitJumpProcess`. -/
lemma unitJumpProcess_def :
    unitJumpProcess = fun (t : ℝ≥0) (ω : ℝ) ↦ if ω ≤ (t : ℝ) then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `unitJumpProcess` at time `t` and sample `ω`. -/
@[simp, grind =]
lemma unitJumpProcess_apply (t : ℝ≥0) (ω : ℝ) :
    unitJumpProcess t ω = if ω ≤ (t : ℝ) then 1 else 0 := by rfl

/-- Whenever `ω ≤ t`, `unitJumpProcess t ω` evaluates to `1`. -/
lemma unitJumpProcess_of_le {t : ℝ≥0} {ω : ℝ} (h : ω ≤ (t : ℝ)) :
    unitJumpProcess t ω = 1 := by simp [h]

/-- Whenever `t < ω`, `unitJumpProcess t ω` evaluates to `0`. -/
lemma unitJumpProcess_of_gt {t : ℝ≥0} {ω : ℝ} (h : (t : ℝ) < ω) : unitJumpProcess t ω = 0 := by
  simp [not_le.mpr h]

/-- Each time coordinate `unitJumpProcess t` is Borel measurable on `ℝ`. -/
lemma measurable_unitJumpProcess (t : ℝ≥0) : Measurable (unitJumpProcess t) := by
  have hind : unitJumpProcess t = (Set.Iic (t : ℝ)).indicator (Function.const ℝ (1 : ℝ)) := by
    ext ω; by_cases h : ω ≤ (t : ℝ) <;> simp [h]
  exact hind ▸ measurable_const.indicator measurableSet_Iic

/-- Every sample path `t ↦ unitJumpProcess t ω` is right-continuous on `ℝ≥0`. -/
lemma isRightContinuous_unitJumpProcess (ω : ℝ) :
    IsRightContinuous (fun t : ℝ≥0 ↦ unitJumpProcess t ω) := fun t₀ ↦ by
  by_cases hle : ω ≤ (t₀ : ℝ)
  · refine continuousWithinAt_const.congr (fun t ht ↦ ?_) (unitJumpProcess_of_le hle)
    exact unitJumpProcess_of_le (hle.trans (show (t₀ : ℝ) < (t : ℝ) by exact_mod_cast ht).le)
  · have hgt : (t₀ : ℝ) < ω := not_le.mp hle
    have hω_pos : 0 < ω := lt_of_le_of_lt t₀.coe_nonneg hgt
    have ht₀_lt : t₀ < NNReal.mk ω hω_pos.le := by exact_mod_cast hgt
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (unitJumpProcess_of_gt hgt)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht₀_lt)] with t ht
    exact unitJumpProcess_of_gt (by exact_mod_cast ht)

/-- For any `ω > 0`, the sample path `t ↦ unitJumpProcess t ω` is discontinuous at `t = ω`. -/
lemma not_continuousAt_unitJumpProcess {ω : ℝ} (hω : 0 < ω) :
    ¬ ContinuousAt (fun t : ℝ≥0 ↦ unitJumpProcess t ω) (NNReal.mk ω hω.le) := fun hcont ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let s : ℝ≥0 := NNReal.mk (max 0 (ω - δ / 2)) (le_max_left _ _)
  have hs_lt : (s : ℝ) < ω := max_lt hω (by linarith)
  have hdist : dist s (NNReal.mk ω hω.le) < δ := by
    change |(s : ℝ) - ω| < δ; rw [abs_of_nonpos (sub_nonpos.mpr hs_lt.le), neg_sub]
    exact (sub_le_sub_left (le_max_right 0 (ω - δ / 2)) ω).trans_lt (by linarith)
  have hlt := hball hdist
  rw [unitJumpProcess_of_gt hs_lt, unitJumpProcess_of_le (le_refl ω), Real.dist_eq] at hlt
  norm_num at hlt

/-- **Kolmogorov Condition at Critical Exponent `q = 1`**: for every `0 < p`, `unitJumpProcess`
satisfies `IsKolmogorovProcess` under `volume.restrict [0, 1]` with `q = 1` and `M = 1`. -/
theorem isKolmogorovProcess_unitJumpProcess {p : ℝ} (hp : 0 < p) :
    IsKolmogorovProcess unitJumpProcess (volume.restrict (Set.Icc (0 : ℝ) 1)) p 1 1 := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology measurable_unitJumpProcess ?_ hp
    zero_lt_one
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hord : ∀ {s t : ℝ≥0}, s ≤ t →
      ∫⁻ ω, edist (unitJumpProcess s ω) (unitJumpProcess t ω) ^ p ∂P ≤
        (1 : ℝ≥0) * edist s t ^ (1 : ℝ) := fun {s t} hst ↦ by
    have hpoint (ω : ℝ) : edist (unitJumpProcess s ω) (unitJumpProcess t ω) ^ p ≤
        (Set.Ioc (s : ℝ) (t : ℝ)).indicator 1 ω := by
      by_cases h1 : ω ≤ (s : ℝ)
      · rw [unitJumpProcess_of_le h1, unitJumpProcess_of_le (h1.trans (mod_cast hst)),
          edist_self, ENNReal.zero_rpow_of_pos hp]; exact bot_le
      · by_cases h2 : ω ≤ (t : ℝ)
        · rw [unitJumpProcess_of_gt (not_le.mp h1), unitJumpProcess_of_le h2,
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨not_le.mp h1, h2⟩), edist_dist]; simp
        · rw [unitJumpProcess_of_gt (not_le.mp h1), unitJumpProcess_of_gt (not_le.mp h2),
            edist_self, ENNReal.zero_rpow_of_pos hp]; exact bot_le
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_indicator_one measurableSet_Ioc, ENNReal.coe_one, one_mul, ENNReal.rpow_one,
      edist_dist, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (mod_cast hst)), neg_sub]
    exact (Measure.restrict_apply_le _ _).trans_eq Real.volume_Ioc
  intro s t
  rcases le_total s t with hst | hts
  · exact hord hst
  · simp_rw [edist_comm (unitJumpProcess s _) (unitJumpProcess t _), edist_comm s t]
    exact hord hts

/-- **Failure of Continuous Modification at `q = 1`**: `unitJumpProcess` admits **no** modification
under `volume.restrict [0, 1]` with almost-surely continuous sample paths on `ℝ≥0`. -/
theorem not_exists_ae_continuous_isModification_unitJumpProcess :
    ¬ ∃ Y : ℝ≥0 → ℝ → ℝ,
      IsModification (volume.restrict (Set.Icc (0 : ℝ) 1)) Y unitJumpProcess ∧
        ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Continuous (fun t ↦ Y t ω) := by
  rintro ⟨Y, hmod, hYcont⟩
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hind : Y ≡ᵐ[P] unitJumpProcess :=
    hmod.indistinguishable_of_ae_isRightContinuous
      (hYcont.mono fun ω hω t ↦ hω.continuousAt.continuousWithinAt)
      (Eventually.of_forall isRightContinuous_unitJumpProcess)
  have hJcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ unitJumpProcess t ω) := by
    filter_upwards [hYcont, hind] with ω hYω hYJ using funext hYJ ▸ hYω
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {ω : ℝ | ¬ Continuous (fun t ↦ unitJumpProcess t ω)} :=
    fun ω hω hc ↦ not_continuousAt_unitJumpProcess hω.1 hc.continuousAt
  have hnull : P (Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null hsub (ae_iff.mp hJcont)
  have hmeas : P (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Icc_self, Real.volume_Ioo]; norm_num
  exact one_ne_zero (hmeas.symm.trans hnull)

/-- Non-vacuity witness for `IsKolmogorovProcess` with supercritical exponent `q = 2 > 1` on
`volume.restrict [0, 1]`. -/
theorem exists_isKolmogorovProcess_gt_one_Icc :
    ∃ X : ℝ≥0 → ℝ → ℝ, X ≠ 0 ∧
      IsKolmogorovProcess X (volume.restrict (Set.Icc (0 : ℝ) 1)) 2 2 1 := by
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ (t : ℝ) * ω
  refine ⟨X, fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [X] using congrFun (congrFun h0 1) 1), ?_⟩
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ measurable_const.mul measurable_id) (fun s t ↦ ?_) zero_lt_two zero_lt_two
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_le_one : P Set.univ ≤ 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hae : ∀ᵐ ω ∂P, edist (X s ω) (X t ω) ^ (2 : ℝ) ≤ edist s t ^ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    refine ENNReal.rpow_le_rpow ?_ zero_le_two
    rw [edist_dist, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp [X]; rw [Real.dist_eq, NNReal.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hω.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hω.2
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const, ENNReal.coe_one, one_mul]
  exact mul_le_of_le_one_right bot_le hP_le_one

end SharpnessAndWitnesses

end ProbabilityTheory
