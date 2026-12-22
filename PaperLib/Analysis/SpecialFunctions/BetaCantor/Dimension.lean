/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BetaCantor.Basic
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Similarity IFS Structure and Fractal Dimensions of the $\beta$-Cantor Set

This module realizes the middle-$\beta$ Cantor set $\Omega_\beta$ ($\beta \in (0, 1)$) as the limit
set of a two-branch similarity conformal iterated function system (`Real.betaCantorSim`,
`Real.isConformalIFS_betaCantor`) satisfying the Open Set Condition on $[0, 1]$, and proves the
exact Hausdorff, lower box-counting, and upper box-counting dimension identities:
$$\dim_{\mathrm{H}}(\Omega_\beta) = \underline{\dim}_{\mathrm{B}}(\Omega_\beta) =
  \overline{\dim}_{\mathrm{B}}(\Omega_\beta) = \frac{\log 2}{\log(2 / (1 - \beta))}.$$

## Main declarations

- `Real.betaCantorSim`: the two affine contractions $S_{\mathrm{false}}(x) = \frac{1-\beta}{2} x$
  and $S_{\mathrm{true}}(x) = \frac{1-\beta}{2} x + \frac{1+\beta}{2}$ on $\mathbb{R}$.
- `Real.isConformalIFS_betaCantor`: proof that `Real.betaCantorSim β` forms a
  `Dynamics.IsConformalIFS` on $[0, 1]$ with ambient open neighborhood $(-1/2, 3/2)$ for every
  $\beta \in (0, 1)$.
- `Real.limitSet_isConformalIFS_betaCantor`: identification of the CIFS limit set with
  `Real.betaCantorSet β`.
- `Real.dimH_betaCantorSet`, `Real.lowerBoxDim_betaCantorSet`,
  `Real.upperBoxDim_betaCantorSet`: exact Hausdorff, lower box-counting, and upper box-counting
  dimensions of $\Omega_\beta$ for $\beta \in (0, 1)$.

## References

* Javier Rodríguez-Cuadrado, Jesús San Martín, *The Takagi Curve and the $\beta$-Cantor Function
  from Mechanical Laws*, arXiv:2012.01005 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Real

/-! ### Section 1: Conformal IFS Structure for $\Omega_\beta$ -/

section BetaCantorIFS

/-- The two affine contraction branches generating the middle-$\beta$ Cantor set $\Omega_\beta$:
$S_{\mathrm{false}}(x) = \frac{1-\beta}{2} x$ and
$S_{\mathrm{true}}(x) = \frac{1-\beta}{2} x + \frac{1+\beta}{2}$. -/
noncomputable def betaCantorSim (β : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  if b then ((1 - β) / 2) * x + (1 + β) / 2 else ((1 - β) / 2) * x

/-- Definitional expansion of `Real.betaCantorSim`. -/
theorem betaCantorSim_def (β : ℝ) (b : Bool) (x : ℝ) :
    betaCantorSim β b x =
      if b then ((1 - β) / 2) * x + (1 + β) / 2 else ((1 - β) / 2) * x :=
  rfl

/-- Evaluation of the left branch `Real.betaCantorSim β false`. -/
@[simp]
theorem betaCantorSim_false (β x : ℝ) :
    betaCantorSim β false x = ((1 - β) / 2) * x :=
  rfl

/-- Evaluation of the right branch `Real.betaCantorSim β true`. -/
@[simp]
theorem betaCantorSim_true (β x : ℝ) :
    betaCantorSim β true x = ((1 - β) / 2) * x + (1 + β) / 2 :=
  rfl

private lemma fderiv_betaCantorSim_norm {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) (x : ℝ) :
    ‖fderiv ℝ (betaCantorSim β b) x‖ = (1 - β) / 2 := by
  let r : ℝ := (1 - β) / 2
  let c : ℝ := if b then (1 + β) / 2 else 0
  have hr0 : 0 < r := by dsimp [r]; linarith [hβ.2]
  have hSf : HasFDerivAt (betaCantorSim β b) (r • ContinuousLinearMap.id ℝ ℝ) x :=
    (((hasFDerivAt_id x).const_smul r).add_const c).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by cases b <;> simp [betaCantorSim, r, c])
  rw [hSf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hr0.le]

/-- For every $\beta \in (0, 1)$, the two-branch similarity system `Real.betaCantorSim β` on
$[0, 1]$ with open ambient neighborhood $(-1/2, 3/2)$ is a conformal iterated function system
(`Dynamics.IsConformalIFS`) satisfying the Open Set Condition. -/
theorem isConformalIFS_betaCantor {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Dynamics.IsConformalIFS (betaCantorSim β) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  let r : ℝ := (1 - β) / 2
  let c : Bool → ℝ := fun b ↦ if b then (1 + β) / 2 else 0
  have hr0 : 0 < r := by dsimp [r]; linarith [hβ.2]
  have hr12 : r < 1 / 2 := by dsimp [r]; linarith [hβ.1]
  have hSc : ∀ b x, betaCantorSim β b x = r * x + c b := fun b x ↦ by
    cases b <;> simp [betaCantorSim, r, c]
  let L : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have hSf : ∀ b x, HasFDerivAt (betaCantorSim β b) L x := fun b x ↦
    (((hasFDerivAt_id x).const_smul r).add_const (c b)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hSc]; simp)
  have hSe : ∀ b x, fderiv ℝ (betaCantorSim β b) x = L := fun b x ↦ (hSf b x).fderiv
  have hWf : ∀ w : Dynamics.Word Bool, ∀ x : ℝ,
      HasFDerivAt (Dynamics.wordMap (betaCantorSim β) w)
        ((r ^ w.length) • ContinuousLinearMap.id ℝ ℝ) x := by
    intro w
    induction w with
    | nil => intro x; simpa using hasFDerivAt_id x
    | cons b u ih =>
      intro x
      rw [Dynamics.wordMap_cons]
      exact (show L.comp ((r ^ u.length) • ContinuousLinearMap.id ℝ ℝ) =
          (r ^ (b :: u).length) • ContinuousLinearMap.id ℝ ℝ by
        ext; simp [L, pow_succ']; ring) ▸
          (hSf b (Dynamics.wordMap (betaCantorSim β) u x)).comp x (ih x)
  refine ⟨inferInstance, ⟨false⟩, isCompact_Icc, isConnected_Icc zero_le_one,
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩,
    fun b x hx ↦ ?_,
    fun b x hx ↦ ?_,
    fun i j hij ↦ ?_,
    ⟨1 / 2, by norm_num, fun x hx r' hr' ↦ ?_⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun b x hx ↦ ?_,
    fun b ↦ ?_,
    fun b x _ y _ hxy ↦ ?_,
    fun b ↦ (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hSf b x).differentiableAt, by
      change Continuous (fun x ↦ fderiv ℝ (betaCantorSim β b) x)
      simpa [hSe] using continuous_const⟩).contDiffOn,
    ⟨1, zero_lt_one, fun b ↦ ⟨0, fun x _ y _ ↦ by
      change edist (fderiv ℝ (betaCantorSim β b) x) (fderiv ℝ (betaCantorSim β b) y) ≤ _
      simp [hSe]⟩⟩,
    fun b x _ ↦ ⟨L, hSf b x, r, hr0.ne', LinearIsometry.id, rfl⟩,
    ⟨1 / 2, by norm_num, fun b x _ ↦ by
      change ‖fderiv ℝ (betaCantorSim β b) x‖ < 1 / 2
      rw [hSe]
      simp only [L, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hr0.le]
      exact hr12⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ by rw [(hWf w y).fderiv, (hWf w x).fderiv, one_mul]⟩⟩
  · rw [hSc]
    cases b <;> simp only [c, r, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
      constructor <;> nlinarith [hx.1, hx.2, hβ.1, hβ.2]
  · rw [interior_Icc] at hx ⊢
    rw [hSc]
    cases b <;> simp only [c, r, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
      constructor <;> nlinarith [hx.1, hx.2, hβ.1, hβ.2]
  · dsimp only
    rw [interior_Icc, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    cases i <;> cases j
    all_goals simp only [betaCantorSim, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hx hy hxy hij
    · exact (hij rfl).elim
    · have h1 : r * x < r := mul_lt_of_lt_one_right hr0 hx.2
      have h2 : 0 < r * y := mul_pos hr0 hy.1
      dsimp [r] at h1 h2
      linarith [hxy, h1, h2, hβ.1]
    · have h1 : r * y < r := mul_lt_of_lt_one_right hr0 hy.2
      have h2 : 0 < r * x := mul_pos hr0 hx.1
      dsimp [r] at h1 h2
      linarith [hxy, h1, h2, hβ.1]
    · exact (hij rfl).elim
  · rw [Module.finrank_self, pow_one, interior_Icc]
    have hvol : ∀ a b : ℝ, Ioo a b ⊆ ball x r' ∩ Ioo (0 : ℝ) 1 → b - a = r' / 2 →
        (1 / 2 : ℝ) * r' ≤ (volume (ball x r' ∩ Ioo (0 : ℝ) 1)).toReal := fun a b hs hba ↦ by
      have htr : (volume (Ioo a b)).toReal ≤ (volume (ball x r' ∩ Ioo (0 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono inter_subset_left)) (measure_mono hs)
      rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by linarith [hr'.1])] at htr
      linarith
    rcases le_or_gt x (1 / 2) with hx_le | hx_gt
    · exact hvol x (x + r' / 2) (fun y hy ↦ ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr'.1],
        ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr'.2]⟩⟩) (by ring)
    · exact hvol (x - r' / 2) x (fun y hy ↦ ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr'.1],
        ⟨by linarith [hy.1, hr'.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)
  · rw [hSc]
    have hlo : -r / 2 < r * x := by nlinarith [hx.1, hr0]
    have hhi : r * x < 3 * r / 2 := by nlinarith [hx.2, hr0]
    cases b <;> simp only [c, r, Bool.false_eq_true, ↓reduceIte, add_zero] at hlo hhi ⊢ <;>
      constructor <;> linarith [hβ.1, hβ.2]
  · convert isOpen_Ioo (a := -r / 2 + c b) (b := 3 * r / 2 + c b) using 1
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(y - c b) / r, ?_, ?_⟩⟩
    · have hy_eq : y = r * x + c b := hxy.symm.trans (hSc b x)
      have hlo : -r / 2 < r * x := by nlinarith [hx.1, hr0]
      have hhi : r * x < 3 * r / 2 := by nlinarith [hx.2, hr0]
      exact ⟨by linarith, by linarith⟩
    · constructor
      · rw [lt_div_iff₀ hr0]; linarith [hy.1]
      · rw [div_lt_iff₀ hr0]; linarith [hy.2]
    · rw [hSc]
      field_simp [hr0.ne']
      ring
  · change betaCantorSim β b x = betaCantorSim β b y at hxy
    rw [hSc, hSc] at hxy
    exact mul_left_cancel₀ hr0.ne' (add_right_cancel hxy)

/-- The CIFS coding map of `Real.isConformalIFS_betaCantor` coincides pointwise with
`Real.betaCantorCoding β`. -/
theorem codingMap_isConformalIFS_betaCantor {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ω : ℕ → Bool) :
    (isConformalIFS_betaCantor hβ).codingMap ω = betaCantorCoding β ω := by
  symm
  refine (isConformalIFS_betaCantor hβ).existsUnique_mem_iInter_wordMap_seqRestrict ω
    |>.choose_spec.2 _ (mem_iInter.mpr fun n ↦ ?_)
  induction n generalizing ω with
  | zero => simpa using betaCantorCoding_mem_Icc hβ ω
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons, Set.image_comp]
    refine ⟨betaCantorCoding β (Dynamics.seqShift ω), ih (Dynamics.seqShift ω), ?_⟩
    rw [betaCantorCoding_shift hβ ω]
    cases ω 0 <;> simp [betaCantorSim, Dynamics.seqShift_def]

/-- The limit set of `Real.isConformalIFS_betaCantor` equals `Real.betaCantorSet β`. -/
theorem limitSet_isConformalIFS_betaCantor {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (isConformalIFS_betaCantor hβ).limitSet = betaCantorSet β := by
  rw [Dynamics.IsConformalIFS.limitSet_def, betaCantorSet_eq_range_coding hβ]
  ext x
  simp [codingMap_isConformalIFS_betaCantor hβ]

end BetaCantorIFS

/-! ### Section 2: Hausdorff and Box-Counting Dimensions of $\Omega_\beta$ -/

section BetaCantorDimensions

private lemma abs_betaCantorCoding_sub_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {s s' : ℕ → Bool} {m : ℕ} (hpre : ∀ j < m, s j = s' j) :
    |betaCantorCoding β s - betaCantorCoding β s'| ≤ ((1 - β) / 2) ^ m := by
  let t : ℝ := (1 - β) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hβ.2]
  have ht1 : t < 1 := by dsimp [t]; linarith [hβ.1]
  have h1b : 0 ≤ (1 + β) / 2 := by linarith [hβ.1]
  have hsum : Summable (fun n : ℕ ↦ ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * t ^ n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ by cases s n <;> simp [mul_nonneg h1b (pow_nonneg ht0 n)])
      (fun n ↦ by cases s n <;> simp [mul_nonneg h1b (pow_nonneg ht0 n)])
      ((summable_geometric_of_lt_one ht0 ht1).mul_left ((1 + β) / 2))
  have hsum' : Summable (fun n : ℕ ↦ ((1 + β) / 2) * (cond (s' n) (1 : ℝ) 0) * t ^ n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ by cases s' n <;> simp [mul_nonneg h1b (pow_nonneg ht0 n)])
      (fun n ↦ by cases s' n <;> simp [mul_nonneg h1b (pow_nonneg ht0 n)])
      ((summable_geometric_of_lt_one ht0 ht1).mul_left ((1 + β) / 2))
  have hsplit := hsum.sum_add_tsum_nat_add m
  have hsplit' := hsum'.sum_add_tsum_nat_add m
  have hpref :
      (∑ j ∈ Finset.range m, ((1 + β) / 2) * (cond (s j) (1 : ℝ) 0) * t ^ j) =
        ∑ j ∈ Finset.range m, ((1 + β) / 2) * (cond (s' j) (1 : ℝ) 0) * t ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]
  have hts : Summable (fun k : ℕ ↦
      ((1 + β) / 2) * (cond (s (k + m)) (1 : ℝ) 0) * t ^ (k + m)) :=
    (summable_nat_add_iff m).mpr hsum
  have hts' : Summable (fun k : ℕ ↦
      ((1 + β) / 2) * (cond (s' (k + m)) (1 : ℝ) 0) * t ^ (k + m)) :=
    (summable_nat_add_iff m).mpr hsum'
  have hdiff : betaCantorCoding β s - betaCantorCoding β s' =
      ∑' k : ℕ, (((1 + β) / 2) * (cond (s (k + m)) (1 : ℝ) 0) * t ^ (k + m) -
        ((1 + β) / 2) * (cond (s' (k + m)) (1 : ℝ) 0) * t ^ (k + m)) := by
    rw [betaCantorCoding_def, betaCantorCoding_def, ← hsplit, ← hsplit', hpref,
      add_sub_add_left_eq_sub, hts.tsum_sub hts']
  have hgeom : Summable (fun k : ℕ ↦ ((1 + β) / 2) * t ^ m * t ^ k) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left (((1 + β) / 2) * t ^ m)
  have hnorm_sum : Summable (fun k : ℕ ↦
      ‖((1 + β) / 2) * (cond (s (k + m)) (1 : ℝ) 0) * t ^ (k + m) -
        ((1 + β) / 2) * (cond (s' (k + m)) (1 : ℝ) 0) * t ^ (k + m)‖) :=
    (hts.sub hts').norm
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_mono hgeom fun k ↦ ?_).trans_eq ?_)
  · dsimp only
    rw [Real.norm_eq_abs, show k + m = m + k by omega, pow_add]
    have hpos : 0 ≤ ((1 + β) / 2) * (t ^ m * t ^ k) :=
      mul_nonneg h1b (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg ht0 _))
    cases s (m + k) <;> cases s' (m + k)
    · simp only [Bool.cond_false, mul_zero, zero_mul, sub_self, abs_zero, mul_assoc, hpos]
    · simp only [Bool.cond_false, Bool.cond_true, mul_zero, zero_mul, zero_sub, mul_one, abs_neg]
      exact (abs_of_nonneg hpos).le.trans_eq (by ring)
    · simp only [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, zero_mul, sub_zero]
      exact (abs_of_nonneg hpos).le.trans_eq (by ring)
    · simp only [Bool.cond_true, mul_one, sub_self, abs_zero, mul_assoc, hpos]
  · rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1]
    have h1t : (1 : ℝ) - t = (1 + β) / 2 := by dsimp [t]; ring
    rw [h1t, mul_right_comm, mul_inv_cancel₀ (by linarith [hβ.1]), one_mul]

private lemma coveringNumber_betaCantorSet_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    Metric.coveringNumber (Real.toNNReal (((1 - β) / 2) ^ m)) (betaCantorSet β) ≤ 2 ^ m := by
  let r : ℝ := (1 - β) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [hβ.2]
  let center : (Fin m → Bool) → ℝ :=
    fun w ↦ betaCantorCoding β (fun j ↦ if hj : j < m then w ⟨j, hj⟩ else false)
  let D : Finset ℝ := Finset.univ.image center
  have hD_sub : (D : Set ℝ) ⊆ betaCantorSet β := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w, _, rfl⟩
    rw [betaCantorSet_eq_range_coding hβ]
    exact mem_range_self _
  have hcov : Metric.IsCover (Real.toNNReal (r ^ m)) (betaCantorSet β) D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rw [betaCantorSet_eq_range_coding hβ] at hx
    rcases hx with ⟨s, rfl⟩
    let w : Fin m → Bool := fun j ↦ s j
    refine mem_iUnion₂.mpr
      ⟨center w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w)), ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, Real.coe_toNNReal _ (pow_pos hr0 m).le]
    exact abs_betaCantorCoding_sub_le hβ fun j hj ↦ by simp [w, hj]
  calc
    Metric.coveringNumber (Real.toNNReal (r ^ m)) (betaCantorSet β)
      ≤ (D : Set ℝ).encard := hcov.coveringNumber_le_encard hD_sub
    _ = (D.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard D
    _ ≤ ((Finset.univ : Finset (Fin m → Bool)).card : ℕ∞) :=
        (Nat.cast_le (α := ℕ∞)).mpr Finset.card_image_le
    _ = 2 ^ m := by simp

/-- Exact Hausdorff dimension of the middle-$\beta$ Cantor set $\Omega_\beta$ for
$\beta \in (0, 1)$:
$$\dim_{\mathrm{H}}(\Omega_\beta) = \frac{\log 2}{\log(2 / (1 - \beta))}.$$ -/
theorem dimH_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    dimH (betaCantorSet β) = ENNReal.ofReal (Real.log 2 / Real.log (2 / (1 - β))) := by
  have h1lt : 1 < 2 / (1 - β) := by
    rw [one_lt_div (by linarith [hβ.2])]
    linarith [hβ.1]
  have hlog_pos : 0 < Real.log (2 / (1 - β)) := Real.log_pos h1lt
  let s : ℝ := Real.log 2 / Real.log (2 / (1 - β))
  have hs_nonneg : 0 ≤ s := div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le
  rw [← limitSet_isConformalIFS_betaCantor hβ]
  refine (isConformalIFS_betaCantor hβ).dimH_limitSet_eq_of_similarity_tsum_eq_one
    (c := fun _ : Bool ↦ (1 - β) / 2)
    (fun b x _ ↦ fderiv_betaCantorSim_norm hβ b x) hs_nonneg ?_
  have hr_inv : ((1 - β) / 2) = (2 / (1 - β))⁻¹ := by field_simp
  rw [tsum_fintype, Fintype.sum_bool, ← two_mul, hr_inv, Real.inv_rpow (by positivity),
    Real.rpow_def_of_pos (by positivity : 0 < 2 / (1 - β)), mul_div_cancel₀ _ hlog_pos.ne',
    Real.exp_log (by norm_num)]
  norm_num

/-- Exact upper box-counting dimension of the middle-$\beta$ Cantor set $\Omega_\beta$ for
$\beta \in (0, 1)$:
$$\overline{\dim}_{\mathrm{B}}(\Omega_\beta) = \frac{\log 2}{\log(2 / (1 - \beta))}.$$ -/
theorem upperBoxDim_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.upperBoxDim (betaCantorSet β) =
      ENNReal.ofReal (Real.log 2 / Real.log (2 / (1 - β))) := by
  refine le_antisymm ?_
    (le_of_eq_of_le (dimH_betaCantorSet hβ).symm
      ((Metric.dimH_le_lowerBoxDim (betaCantorSet β)).trans
        (Metric.lowerBoxDim_le_upperBoxDim (betaCantorSet β))))
  let r : ℝ := (1 - β) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [hβ.2]
  have hr1 : r < 1 := by dsimp [r]; linarith [hβ.1]
  have hlog_r_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  let N : ℝ → ℕ := fun ρ ↦ 2 ^ (Nat.floor (Real.log ρ / Real.log r) + 1)
  have hN_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₁₂ hρ₂
    have hdiv : Real.log ρ₂ / Real.log r ≤ Real.log ρ₁ / Real.log r := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (Real.log_le_log hρ₁ hρ₁₂)
        (inv_nonpos.mpr hlog_r_neg.le)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.floor_mono hdiv) 1)
  have hN_cov : ∀ ρ ∈ Ioo 0 (1 : ℝ),
      Metric.coveringNumber (Real.toNNReal (1 * ρ)) (betaCantorSet β) ≤ N ρ := by
    intro ρ hρ
    rw [one_mul]
    let m : ℕ := Nat.floor (Real.log ρ / Real.log r) + 1
    have hlt_m : Real.log ρ / Real.log r < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (Real.log ρ / Real.log r)
    have hpow_lt : r ^ m < ρ := by
      rw [← Real.exp_log (pow_pos hr0 m), ← Real.exp_log hρ.1, Real.log_pow]
      exact Real.exp_lt_exp.mpr ((div_lt_iff_of_neg hlog_r_neg).mp hlt_m)
    have hnn_le : Real.toNNReal (r ^ m) ≤ Real.toNNReal ρ :=
      Real.toNNReal_le_toNNReal hpow_lt.le
    exact (Metric.coveringNumber_anti hnn_le).trans (coveringNumber_betaCantorSet_le hβ m)
  have hup := Metric.upperBoxDim_le_limsup_log_div_neg_log (isBounded_betaCantorSet β)
    zero_lt_one zero_lt_one hN_cov
  rw [Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hN_anti] at hup
  have hlim : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))))
      atTop (𝓝 (ENNReal.ofReal (Real.log 2 / Real.log (2 / (1 - β))))) := by
    have hneg_log_eq : -Real.log r = Real.log (2 / (1 - β)) := by
      rw [← Real.log_inv]
      congr 1
      dsimp [r]
      field_simp
    have hratio : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ) * (Real.log 2 / Real.log (2 / (1 - β))))
        atTop (𝓝 (Real.log 2 / Real.log (2 / (1 - β)))) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      simpa using h1'.mul_const (Real.log 2 / Real.log (2 / (1 - β)))
    have hreal : Tendsto
        (fun n : ℕ ↦ Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r)))
        atTop (𝓝 (Real.log 2 / Real.log (2 / (1 - β)))) := by
      refine hratio.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hfloor : Nat.floor (Real.log (r ^ n) / Real.log r) = n := by
        rw [Real.log_pow, mul_div_cancel_right₀ _ hlog_r_neg.ne]
        exact Nat.floor_natCast n
      have hN_val : (N (r ^ n) : ℝ) = (2 : ℝ) ^ (n + 1) := by
        simp only [N, hfloor]
        push_cast
        rfl
      rw [hN_val, Real.log_pow, hneg_log_eq]
      push_cast
      field_simp [hn0]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  exact hup.trans_eq hlim.limsup_eq

/-- Exact lower box-counting dimension of the middle-$\beta$ Cantor set $\Omega_\beta$ for
$\beta \in (0, 1)$:
$$\underline{\dim}_{\mathrm{B}}(\Omega_\beta) = \frac{\log 2}{\log(2 / (1 - \beta))}.$$ -/
theorem lowerBoxDim_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.lowerBoxDim (betaCantorSet β) =
      ENNReal.ofReal (Real.log 2 / Real.log (2 / (1 - β))) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim (betaCantorSet β)).trans_eq (upperBoxDim_betaCantorSet hβ))
    (le_of_eq_of_le (dimH_betaCantorSet hβ).symm (Metric.dimH_le_lowerBoxDim (betaCantorSet β)))

end BetaCantorDimensions

end Real
