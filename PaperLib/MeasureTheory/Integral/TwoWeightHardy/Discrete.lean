module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Count

/-!
# Discrete Two-Weight Hardy Inequalities

Extended sequence $\ell^p$ seminorms (`seqELpNorm`, `weightedSeqELpNorm`, `weightScale`), discrete
Muckenhoupt–Bradley two-weight constants (`discreteBradleyConst`), optimal-constant factor bounds
(`discreteHardyFactor`), and the complete characterization of discrete two-weight Hardy
inequalities across `1 ≤ p ≤ q ≤ ∞`.

## Main declarations

- Sequence $\ell^p$ seminorms & discrete Bradley constants: `seqELpNorm`, `weightScale`,
  `weightedSeqELpNorm`, `discreteBradleyConst`, `discreteHardyFactor`,
  `weightedSeqELpNorm_eq_seqELpNorm`, `discreteBradleyConst_one_eq`, `one_le_discreteHardyFactor`,
  `discreteHardyFactor_le_diag`, `discreteHardyFactor_le_two`, `discreteHardyFactor_eq_two_iff`
- Discrete Muckenhoupt–Bradley characterization (`1 ≤ p ≤ q ≤ ∞`): `seqELpNorm_discreteHardy_le`,
  `seqELpNorm_norm_discreteHardy_le`, `discreteBradleyConst_le_of_bound`,
  `discreteBradleyConst_le_of_norm_bound`, `exists_discreteHardy_bound_iff`

## References

* Ludovick Bouthat, Pierre-Olivier Parisé, *Weighted Hardy Inequalities for Nested Averages*,
  arXiv:2606.24044 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Extended Sequence $\ell^p$ Seminorms and Discrete Bradley Constants -/

/-- Extended-nonnegative $\ell^r$ seminorm (for `r ∈ [1, ∞]`, quasi-seminorm for `r ∈ (0, 1)`)
of a sequence `x : ℕ → ℝ≥0∞`; at `r = 0` it evaluates to `1` via real `1 / 0 = 0`. -/
@[expose] noncomputable def seqELpNorm (x : ℕ → ℝ≥0∞) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then ⨆ n, x n else (∑' n, x n ^ r.toReal) ^ (1 / r.toReal)

/-- Weight scaling factor `b_n^(1/r)` for `0 < r < ∞` and indicator `1_{b_n ≠ 0}` for `r = ∞`
(evaluating to `1` at `r = 0`). -/
@[expose] noncomputable def weightScale (b : ℕ → ℝ≥0∞) (r : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if r = ∞ then (if b n = 0 then 0 else 1) else b n ^ (1 / r.toReal)

/-- Weighted sequence $\ell^r$ seminorm (for `r ∈ [1, ∞]`, quasi-seminorm for `r ∈ (0, 1)`) of
`x : ℕ → ℝ≥0∞` with weight `b : ℕ → ℝ≥0∞`; evaluates to `1` at `r = 0`. -/
@[expose] noncomputable def weightedSeqELpNorm (b x : ℕ → ℝ≥0∞) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then ⨆ n, (if b n = 0 then 0 else x n)
  else (∑' n, b n * x n ^ r.toReal) ^ (1 / r.toReal)

/-- Discrete Muckenhoupt–Bradley two-weight testing constant for `u, v : ℕ → ℝ≥0∞`. -/
@[expose] noncomputable def discreteBradleyConst (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ N : ℕ, seqELpNorm ((Ici N).indicator u) q *
    seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent p)

/-- Optimal-constant comparison factor `p^{1/q} (p')^{1/p'}` across `1 ≤ p ≤ q ≤ ∞`. -/
@[expose] noncomputable def discreteHardyFactor (p q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal p.toReal ^ (1 / q.toReal) *
    ENNReal.ofReal (ENNReal.conjExponent p).toReal ^ (1 / (ENNReal.conjExponent p).toReal)

theorem seqELpNorm_def (x : ℕ → ℝ≥0∞) (r : ℝ≥0∞) :
    seqELpNorm x r = if r = ∞ then ⨆ n, x n else (∑' n, x n ^ r.toReal) ^ (1 / r.toReal) :=
  rfl

theorem weightScale_def (b : ℕ → ℝ≥0∞) (r : ℝ≥0∞) (n : ℕ) :
    weightScale b r n = if r = ∞ then (if b n = 0 then 0 else 1) else b n ^ (1 / r.toReal) :=
  rfl

theorem weightedSeqELpNorm_def (b x : ℕ → ℝ≥0∞) (r : ℝ≥0∞) :
    weightedSeqELpNorm b x r = if r = ∞ then ⨆ n, (if b n = 0 then 0 else x n)
      else (∑' n, b n * x n ^ r.toReal) ^ (1 / r.toReal) :=
  rfl

theorem discreteBradleyConst_def (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) :
    discreteBradleyConst p q u v = ⨆ N : ℕ, seqELpNorm ((Ici N).indicator u) q *
      seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent p) :=
  rfl

theorem discreteHardyFactor_def (p q : ℝ≥0∞) :
    discreteHardyFactor p q = ENNReal.ofReal p.toReal ^ (1 / q.toReal) *
      ENNReal.ofReal (ENNReal.conjExponent p).toReal ^
        (1 / (ENNReal.conjExponent p).toReal) :=
  rfl

@[simp]
theorem seqELpNorm_top (x : ℕ → ℝ≥0∞) : seqELpNorm x ∞ = ⨆ n, x n := by
  simp [seqELpNorm_def]

/-- For a finite exponent `r ≠ ∞`, `seqELpNorm x r` equals
`(∑' n, x n ^ r.toReal) ^ (1 / r.toReal)`. -/
theorem seqELpNorm_of_ne_top (x : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    seqELpNorm x r = (∑' n, x n ^ r.toReal) ^ (1 / r.toReal) := by
  simp [seqELpNorm_def, hr]

@[simp]
theorem weightedSeqELpNorm_top (b x : ℕ → ℝ≥0∞) :
    weightedSeqELpNorm b x ∞ = ⨆ n, (if b n = 0 then 0 else x n) := by
  simp [weightedSeqELpNorm_def]

/-- For a finite exponent `r ≠ ∞`, `weightedSeqELpNorm b x r` equals
`(∑' n, b n * x n ^ r.toReal) ^ (1 / r.toReal)`. -/
theorem weightedSeqELpNorm_of_ne_top (b x : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    weightedSeqELpNorm b x r = (∑' n, b n * x n ^ r.toReal) ^ (1 / r.toReal) := by
  simp [weightedSeqELpNorm_def, hr]

/-- For `1 ≤ r`, the `b`-weighted sequence norm `weightedSeqELpNorm b x r` coincides with the
unweighted norm `seqELpNorm` applied to `n ↦ weightScale b r n * x n`. -/
theorem weightedSeqELpNorm_eq_seqELpNorm (b x : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    weightedSeqELpNorm b x r = seqELpNorm (fun n ↦ weightScale b r n * x n) r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp only [weightedSeqELpNorm_top, seqELpNorm_top, weightScale_def, ↓reduceIte]
    refine iSup_congr fun n ↦ ?_
    split_ifs <;> simp
  · have hrp : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    rw [weightedSeqELpNorm_of_ne_top _ _ hrt, seqELpNorm_of_ne_top _ hrt]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [weightScale_def, hrt, ↓reduceIte, ENNReal.mul_rpow_of_nonneg _ _ hrp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hrp.ne', ENNReal.rpow_one]

@[simp]
theorem seqELpNorm_one (x : ℕ → ℝ≥0∞) : seqELpNorm x 1 = ∑' n, x n := by
  simp [seqELpNorm_of_ne_top _ ENNReal.one_ne_top]

@[simp]
theorem seqELpNorm_zero {r : ℝ≥0∞} (hr : 1 ≤ r) : seqELpNorm 0 r = 0 := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp
  · have hrp : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    rw [seqELpNorm_of_ne_top _ hrt]
    simp_rw [Pi.zero_apply]
    rw [ENNReal.zero_rpow_of_pos hrp, tsum_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hrp)]

/-- Pointwise monotonicity of `seqELpNorm` in its sequence argument. -/
theorem seqELpNorm_mono {x y : ℕ → ℝ≥0∞} (h : x ≤ y) (r : ℝ≥0∞) :
    seqELpNorm x r ≤ seqELpNorm y r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · exact iSup_mono h
  · rw [seqELpNorm_of_ne_top _ hrt, seqELpNorm_of_ne_top _ hrt]
    gcongr with n
    exact h n

/-- Pointwise monotonicity of `weightedSeqELpNorm b` in its sequence argument for `1 ≤ r`. -/
theorem weightedSeqELpNorm_mono (b : ℕ → ℝ≥0∞) {x y : ℕ → ℝ≥0∞} (h : x ≤ y) {r : ℝ≥0∞}
    (hr : 1 ≤ r) :
    weightedSeqELpNorm b x r ≤ weightedSeqELpNorm b y r := by
  rw [weightedSeqELpNorm_eq_seqELpNorm b x hr, weightedSeqELpNorm_eq_seqELpNorm b y hr]
  exact seqELpNorm_mono (fun n ↦ mul_le_mul_right (h n) _) r

/-- Positive homogeneity of `seqELpNorm` under scalar multiplication in `ℝ≥0∞` for `1 ≤ r`. -/
theorem seqELpNorm_const_mul (c : ℝ≥0∞) (x : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    seqELpNorm (fun n ↦ c * x n) r = c * seqELpNorm x r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp [ENNReal.mul_iSup]
  · have hrp : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    rw [seqELpNorm_of_ne_top _ hrt, seqELpNorm_of_ne_top _ hrt]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hrp.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hrp).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hrp.ne', ENNReal.rpow_one]

/-- Positive homogeneity of `weightedSeqELpNorm b` under scalar multiplication in `ℝ≥0∞` for
`1 ≤ r`. -/
theorem weightedSeqELpNorm_const_mul (b : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (x : ℕ → ℝ≥0∞) {r : ℝ≥0∞}
    (hr : 1 ≤ r) :
    weightedSeqELpNorm b (fun n ↦ c * x n) r = c * weightedSeqELpNorm b x r := by
  rw [weightedSeqELpNorm_eq_seqELpNorm b _ hr, weightedSeqELpNorm_eq_seqELpNorm b x hr,
    ← seqELpNorm_const_mul c _ hr]
  congr 1
  ext n
  ring

/-- At `r = ∞`, `seqELpNorm` of a set indicator `S.indicator x` equals the supremum over `n ∈ S`. -/
theorem seqELpNorm_indicator_eq_iSup (x : ℕ → ℝ≥0∞) (S : Set ℕ) :
    seqELpNorm (S.indicator x) ∞ = ⨆ n ∈ S, x n := by
  classical
  rw [seqELpNorm_top]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun n hn ↦ ?_)
  · by_cases hn : n ∈ S
    · simp only [indicator_of_mem hn]
      exact le_iSup₂_of_le n hn le_rfl
    · simp [indicator_of_notMem hn]
  · exact le_iSup_of_le n (by simp [indicator_of_mem hn])

/-- For `r ≠ ∞`, `seqELpNorm (S.indicator x) r` commutes the set indicator inside the `r.toReal`
power series. -/
theorem seqELpNorm_indicator_eq_tsum (x : ℕ → ℝ≥0∞) (S : Set ℕ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    seqELpNorm (S.indicator x) r =
      (∑' n, S.indicator (fun k ↦ x k ^ r.toReal) n) ^ (1 / r.toReal) := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [seqELpNorm_of_ne_top _ hr]
  · have hrp : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    rw [seqELpNorm_of_ne_top _ hr]
    congr 1
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n ∈ S
    · simp [indicator_of_mem hn]
    · simp [indicator_of_notMem hn, ENNReal.zero_rpow_of_pos hrp]

/-- Every coordinate `x n` is bounded above by `seqELpNorm x r` whenever `1 ≤ r`. -/
theorem single_le_seqELpNorm (x : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) (n : ℕ) :
    x n ≤ seqELpNorm x r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · exact le_iSup x n
  · have hrp : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    rw [seqELpNorm_of_ne_top _ hrt, one_div, ENNReal.le_rpow_inv_iff hrp]
    exact le_tsum (fun m ↦ x m ^ r.toReal) n

/-- Subadditivity (Minkowski's inequality for two sequences) of `seqELpNorm` for `1 ≤ r`. -/
theorem seqELpNorm_add_le (x y : ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    seqELpNorm (x + y) r ≤ seqELpNorm x r + seqELpNorm y r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp only [seqELpNorm_top, Pi.add_apply]
    exact iSup_le fun n ↦ add_le_add (le_iSup x n) (le_iSup y n)
  · have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
    rw [seqELpNorm_of_ne_top _ hrt, seqELpNorm_of_ne_top _ hrt, seqELpNorm_of_ne_top _ hrt]
    simp_rw [← lintegral_count]
    exact ENNReal.lintegral_Lp_add_le Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hr1

/-- Minkowski's inequality for countable series of sequences in `seqELpNorm`. -/
theorem seqELpNorm_tsum_le (f : ℕ → ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    seqELpNorm (fun n ↦ ∑' k, f k n) r ≤ ∑' k, seqELpNorm (f k) r := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp only [seqELpNorm_top]
    exact iSup_le fun n ↦ tsum_le_tsum (fun k ↦ le_iSup (f k) n)
  · have hr0 : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    have hfin (K : ℕ) : seqELpNorm (fun n ↦ ∑ k ∈ Finset.range K, f k n) r ≤
        ∑ k ∈ Finset.range K, seqELpNorm (f k) r := by
      induction K with
      | zero =>
        change seqELpNorm 0 r ≤ 0
        exact (seqELpNorm_zero hr).le
      | succ K ih =>
        simp_rw [Finset.sum_range_succ]
        exact (seqELpNorm_add_le _ _ hr).trans (add_le_add ih le_rfl)
    rw [seqELpNorm_of_ne_top _ hrt]
    have hsup : ∑' n, (∑' k, f k n) ^ r.toReal =
        ⨆ K : ℕ, ∑' n, (∑ k ∈ Finset.range K, f k n) ^ r.toReal := by
      have hpt (n : ℕ) : (∑' k, f k n) ^ r.toReal =
          ⨆ K : ℕ, (∑ k ∈ Finset.range K, f k n) ^ r.toReal := by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine le_antisymm ?_ (iSup_le fun K ↦
          ENNReal.rpow_le_rpow (le_iSup (fun M : ℕ ↦ ∑ k ∈ Finset.range M, f k n) K) hr0.le)
        have hmono : Monotone fun K : ℕ ↦ ∑ k ∈ Finset.range K, f k n :=
          fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
        have htend : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, f k n) ^ r.toReal)
            atTop (𝓝 ((⨆ K : ℕ, ∑ k ∈ Finset.range K, f k n) ^ r.toReal)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (tendsto_atTop_iSup hmono)
        exact le_of_tendsto htend (Eventually.of_forall fun K ↦ le_iSup
          (fun M : ℕ ↦ (∑ k ∈ Finset.range M, f k n) ^ r.toReal) K)
      simp_rw [hpt, ← lintegral_count]
      let G : ℕ → ℕ → ℝ≥0∞ := fun K n ↦ (∑ k ∈ Finset.range K, f k n) ^ r.toReal
      have hG_mono : Monotone G := fun _ _ h n ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hr0.le
      rw [← lintegral_iSup (μ := Measure.count) (fun _ ↦ Measurable.of_discrete) hG_mono]
    rw [hsup, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hr0)]
    refine iSup_le fun K ↦ ?_
    rw [← seqELpNorm_of_ne_top _ hrt]
    exact (hfin K).trans (sum_le_tsum _)

/-- Every split index `N` bounds the product of tail `ℓ^q` and prefix `ℓ^{p'}` norms by
`discreteBradleyConst p q u v`. -/
theorem mul_le_discreteBradleyConst (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) (N : ℕ) :
    seqELpNorm ((Ici N).indicator u) q *
      seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent p) ≤
      discreteBradleyConst p q u v :=
  le_iSup_of_le N le_rfl

theorem discreteBradleyConst_le_iff (p q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) {C : ℝ≥0∞} :
    discreteBradleyConst p q u v ≤ C ↔ ∀ N : ℕ,
      seqELpNorm ((Ici N).indicator u) q *
        seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent p) ≤ C :=
  iSup_le_iff

/-- Endpoint simplification `β = β'` when `p = 1`: the prefix essential supremum reduces to
evaluating `(v N)⁻¹` at the right endpoint `N`. -/
theorem discreteBradleyConst_one_eq (q : ℝ≥0∞) (u v : ℕ → ℝ≥0∞) :
    discreteBradleyConst 1 q u v = ⨆ N : ℕ, seqELpNorm ((Ici N).indicator u) q * (v N)⁻¹ := by
  have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
  rw [discreteBradleyConst_def, hconj]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_mono fun N ↦ ?_)
  · rw [seqELpNorm_indicator_eq_iSup]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun k ↦ iSup_le fun (hk : k ≤ N) ↦ ?_
    refine le_trans ?_ (le_iSup_of_le k le_rfl)
    gcongr
    exact seqELpNorm_mono (indicator_le_indicator_of_subset (Ici_subset_Ici.mpr hk)
      (fun _ ↦ bot_le)) q
  · gcongr
    rw [seqELpNorm_indicator_eq_iSup]
    exact le_iSup₂_of_le N (le_rfl : N ≤ N) le_rfl

/-- Explicit real-power formula for `discreteHardyFactor p q` in the interior regime `1 < p < ∞`. -/
theorem discreteHardyFactor_of_one_lt_of_ne_top {p : ℝ≥0∞} (q : ℝ≥0∞) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    discreteHardyFactor p q = ENNReal.ofReal
      (p.toReal ^ (1 / q.toReal) * (p.toReal / (p.toReal - 1)) ^ (1 - 1 / p.toReal)) := by
  have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
  have hp_sub : 0 < p.toReal - 1 := sub_pos.mpr hp1
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp.le
  have hcr : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hp1
  have hconj_eq : (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) := by
    have hinv : (ENNReal.conjExponent p).toReal⁻¹ = (p.toReal - 1) / p.toReal := by
      rw [sub_div, div_self hp0.ne', one_div]
      linarith [hcr.inv_add_inv_eq_one]
    rw [← inv_inv (ENNReal.conjExponent p).toReal, hinv, inv_div]
  have h1p : 1 / (ENNReal.conjExponent p).toReal = 1 - 1 / p.toReal := by
    rw [one_div, one_div]
    linarith [hcr.inv_add_inv_eq_one]
  rw [discreteHardyFactor_def, h1p, hconj_eq,
    ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
    ENNReal.ofReal_rpow_of_pos hp0,
    ENNReal.ofReal_rpow_of_pos (div_pos hp0 hp_sub)]

/-- Universal lower bound `1 ≤ p^{1/q} (p')^{1/p'}` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem one_le_discreteHardyFactor {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    1 ≤ discreteHardyFactor p q := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp [discreteHardyFactor_def, ENNReal.conjExponent]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    simp [discreteHardyFactor_def, ENNReal.conjExponent]
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp
  have hcr : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hpr
  have hcr' : (ENNReal.conjExponent p).toReal.HolderConjugate p.toReal := hcr.symm
  have hy1 : 1 < (ENNReal.conjExponent p).toReal := by
    rw [← inv_inv (ENNReal.conjExponent p).toReal]
    exact one_lt_inv_iff₀.mpr ⟨inv_pos.mpr hcr'.pos,
      by linarith [inv_pos.mpr hp0, hcr.inv_add_inv_eq_one]⟩
  have h1 : 1 ≤ ENNReal.ofReal p.toReal ^ (1 / q.toReal) := by
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp
    · rw [ENNReal.ofReal_rpow_of_pos hp0, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hpr.le (by positivity))
  have h2 : 1 ≤ ENNReal.ofReal (ENNReal.conjExponent p).toReal ^
      (1 / (ENNReal.conjExponent p).toReal) := by
    rw [ENNReal.ofReal_rpow_of_pos hcr'.pos, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hy1.le (by positivity))
  rw [discreteHardyFactor_def]
  simpa using mul_le_mul' h1 h2

/-- Monotonicity of `discreteHardyFactor p q` in `q` relative to the diagonal `q = p` for
`1 ≤ p ≤ q ≤ ∞`. -/
theorem discreteHardyFactor_le_diag {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    discreteHardyFactor p q ≤ discreteHardyFactor p p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp [discreteHardyFactor_def, ENNReal.conjExponent]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    exact le_rfl
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  rw [discreteHardyFactor_def, discreteHardyFactor_def]
  refine mul_le_mul' ?_ le_rfl
  rcases eq_or_ne q ∞ with rfl | hqt
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    rw [ENNReal.ofReal_rpow_of_pos hp0, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hpr.le (one_div_pos.mpr hp0).le)
  · have hqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hpq
    rw [ENNReal.ofReal_rpow_of_pos hp0, ENNReal.ofReal_rpow_of_pos hp0]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hpr.le (one_div_le_one_div_of_le hp0 hqr))

/-- Universal factor-of-two upper bound `p^{1/q} (p')^{1/p'} ≤ 2` for `1 ≤ p ≤ q ≤ ∞`,
proved via weighted AM–GM `p^{1/p} (p')^{1/p'} ≤ (1/p) p + (1/p') p' = 2`. -/
theorem discreteHardyFactor_le_two {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    discreteHardyFactor p q ≤ 2 := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp [discreteHardyFactor_def, ENNReal.conjExponent]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    simp [discreteHardyFactor_def, ENNReal.conjExponent]
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp
  have hcr : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hpr
  set x := p.toReal
  set y := (ENNReal.conjExponent p).toReal
  have hamgm : x ^ (1 / x) * y ^ (1 / y) ≤ 2 := by
    have hle := Real.geom_mean_le_arith_mean2_weighted hcr.inv_nonneg hcr.symm.inv_nonneg
      hp0.le hcr.symm.pos.le hcr.inv_add_inv_eq_one
    have hid : x⁻¹ * x + y⁻¹ * y = 2 := by
      rw [inv_mul_cancel₀ hp0.ne', inv_mul_cancel₀ hcr.symm.pos.ne']
      norm_num
    simpa only [one_div] using hle.trans_eq hid
  rw [discreteHardyFactor_def]
  rcases eq_or_ne q ∞ with rfl | hqt
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [ENNReal.ofReal_rpow_of_pos hcr.symm.pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx1 : 1 ≤ x ^ (1 / x) := Real.one_le_rpow hpr.le (by positivity)
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hcr.symm.pos.le _) hx1).trans hamgm
  · have hqr : x ≤ q.toReal := ENNReal.toReal_mono hqt hpq
    rw [ENNReal.ofReal_rpow_of_pos hp0, ENNReal.ofReal_rpow_of_pos hcr.symm.pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxp : x ^ (1 / q.toReal) ≤ x ^ (1 / x) :=
      Real.rpow_le_rpow_of_exponent_le hpr.le (one_div_le_one_div_of_le hp0 hqr)
    exact (mul_le_mul_of_nonneg_right hxp (Real.rpow_nonneg hcr.symm.pos.le _)).trans hamgm

/-- Sharp equality characterization: `discreteHardyFactor p q = 2` if and only if `p = q = 2`. -/
theorem discreteHardyFactor_eq_two_iff {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    discreteHardyFactor p q = 2 ↔ p = 2 ∧ q = 2 := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp [discreteHardyFactor_def, ENNReal.conjExponent] at heq
    rcases eq_or_ne p ∞ with rfl | hp_top
    · obtain rfl : q = ∞ := top_le_iff.mp hpq
      simp [discreteHardyFactor_def, ENNReal.conjExponent] at heq
    have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
    have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
    have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp
    have hcr : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hpr
    set x := p.toReal
    set y := (ENNReal.conjExponent p).toReal
    have hamgm : x ^ (1 / x) * y ^ (1 / y) ≤ 2 := by
      have hle := Real.geom_mean_le_arith_mean2_weighted hcr.inv_nonneg hcr.symm.inv_nonneg
        hp0.le hcr.symm.pos.le hcr.inv_add_inv_eq_one
      have hid : x⁻¹ * x + y⁻¹ * y = 2 := by
        rw [inv_mul_cancel₀ hp0.ne', inv_mul_cancel₀ hcr.symm.pos.ne']
        norm_num
      simpa only [one_div] using hle.trans_eq hid
    have hstrict_amgm : x ≠ y → x ^ (1 / x) * y ^ (1 / y) < 2 := by
      intro hxy
      let w : Fin 2 → ℝ := ![x⁻¹, y⁻¹]
      let z : Fin 2 → ℝ := ![x, y]
      have hlt := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z
        (fun i _ ↦ by fin_cases i <;> simp [w, hp0, hcr.symm.pos])
        (by simpa [w, Fin.sum_univ_two, one_div] using hcr.inv_add_inv_eq_one)
        (fun i _ ↦ by fin_cases i <;> simp [z, hp0.le, hcr.symm.pos.le])).mpr
        ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by simpa [z]⟩
      simpa [w, z, Fin.prod_univ_two, Fin.sum_univ_two, one_div,
        inv_mul_cancel₀ hp0.ne', inv_mul_cancel₀ hcr.symm.pos.ne',
        show (1 : ℝ) + 1 = 2 by norm_num] using hlt
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp only [discreteHardyFactor_def, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero,
        one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at heq
      rw [ENNReal.ofReal_rpow_of_pos hcr.symm.pos] at heq
      have hy2 : y ^ (1 / y) = 2 := (ENNReal.ofReal_eq_ofReal_iff
        (Real.rpow_nonneg hcr.symm.pos.le _) zero_le_two).mp heq
      have hx_gt : 1 < x ^ (1 / x) := Real.one_lt_rpow hpr (by positivity)
      have hlt2 : y ^ (1 / y) < 2 := by
        calc y ^ (1 / y) = 1 * y ^ (1 / y) := (one_mul _).symm
          _ < x ^ (1 / x) * y ^ (1 / y) :=
              mul_lt_mul_of_pos_right hx_gt (Real.rpow_pos_of_pos hcr.symm.pos _)
          _ ≤ 2 := hamgm
      exact False.elim (hlt2.ne hy2)
    · have hqr : x ≤ q.toReal := ENNReal.toReal_mono hqt hpq
      rw [discreteHardyFactor_def, ENNReal.ofReal_rpow_of_pos hp0,
        ENNReal.ofReal_rpow_of_pos hcr.symm.pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at heq
      have hreal : x ^ (1 / q.toReal) * y ^ (1 / y) = 2 :=
        (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.rpow_nonneg hp0.le _)
          (Real.rpow_nonneg hcr.symm.pos.le _)) zero_le_two).mp heq
      have hxp : x ^ (1 / q.toReal) ≤ x ^ (1 / x) :=
        Real.rpow_le_rpow_of_exponent_le hpr.le (one_div_le_one_div_of_le hp0 hqr)
      have hdiag : x ^ (1 / x) * y ^ (1 / y) = 2 := le_antisymm hamgm
        (hreal ▸ mul_le_mul_of_nonneg_right hxp (Real.rpow_nonneg hcr.symm.pos.le _))
      have hxy : x = y := by_contra fun hne ↦ (hstrict_amgm hne).ne hdiag
      have hx2 : x = 2 := by
        have hinv := hcr.inv_add_inv_eq_one
        rw [← hxy] at hinv
        have hx0 : x ≠ 0 := hp0.ne'
        field_simp at hinv
        linarith
      have hq_eq_x : 1 / q.toReal = 1 / x := by
        have hxp_eq : x ^ (1 / q.toReal) = x ^ (1 / x) := by
          have hy_pos : 0 < y ^ (1 / y) := Real.rpow_pos_of_pos hcr.symm.pos _
          exact mul_right_cancel₀ hy_pos.ne' (hreal.trans hdiag.symm)
        exact (Real.rpow_right_inj hp0 hpr.ne').mp hxp_eq
      have hq2 : q.toReal = 2 := by
        have hq0 : q.toReal ≠ 0 := (hp0.trans_le hqr).ne'
        field_simp at hq_eq_x
        linarith
      have hp_eq : p = 2 := by
        rw [← ENNReal.ofReal_toReal hp_top]
        change ENNReal.ofReal x = 2
        rw [hx2]
        norm_num
      have hq_eq : q = 2 := by
        rw [← ENNReal.ofReal_toReal hqt, hq2]
        norm_num
      exact ⟨hp_eq, hq_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [discreteHardyFactor_of_one_lt_of_ne_top 2 (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)]
    have h2 : (2 : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (1 - 1 / (2 : ℝ)) = 2 := by
      norm_num [← Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_ofNat, h2]
    norm_num

/-! ### Section 2: Discrete Muckenhoupt–Bradley Characterization (`1 ≤ p ≤ q ≤ ∞`) -/

private lemma lintegral_Ioi_zero_eq_tsum_Ioo (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), g s = ∑' k : ℕ, ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), g s := by
  let U : Set ℝ := ⋃ k : ℕ, Ioo (k : ℝ) ((k : ℝ) + 1)
  have hsub : U ⊆ Ioi (0 : ℝ) := iUnion_subset fun k _ hx ↦
    lt_of_le_of_lt (Nat.cast_nonneg k) hx.1
  have hdiff : Ioi (0 : ℝ) \ U ⊆ Set.range (Nat.cast : ℕ → ℝ) := by
    intro s ⟨hs0, hsU⟩
    by_contra hnat
    set k := Nat.floor s
    have hle : (k : ℝ) ≤ s := Nat.floor_le hs0.le
    have hlt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    have hne : (k : ℝ) ≠ s := fun h ↦ hnat ⟨k, h⟩
    exact hsU (mem_iUnion.mpr ⟨k, lt_of_le_of_ne hle hne, hlt⟩)
  have hae : Ioi (0 : ℝ) =ᵐ[volume] U := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff ((Set.countable_range (Nat.cast : ℕ → ℝ)).measure_zero volume),
      measure_mono_null (fun x hx ↦ absurd (hsub hx.1) hx.2) measure_empty⟩
  rw [setLIntegral_congr hae, lintegral_iUnion (fun _ ↦ measurableSet_Ioo)]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦
      by linarith [h1.2, h2.1, show ((i : ℝ) + 1 ≤ j) by exact_mod_cast Nat.succ_le_of_lt h]
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦
      by linarith [h2.2, h1.1, show ((j : ℝ) + 1 ≤ i) by exact_mod_cast Nat.succ_le_of_lt h]

private lemma lintegral_Ioi_eq_tsum_Ioo {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi a, g s =
      ∑' k : ℕ, ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), (Ioi a).indicator g s := by
  have hioi : ∫⁻ s in Ioi a, g s = ∫⁻ s in Ioi (0 : ℝ), (Ioi a).indicator g s := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    ext s
    by_cases hs : a < s
    · simp [hs, ha.trans_lt hs]
    · simp only [indicator, mem_Ioi, hs, ↓reduceIte, ite_self]
  rw [hioi, lintegral_Ioi_zero_eq_tsum_Ioo]

private lemma tsum_Iic_indicator (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, (Iic n).indicator f k = ∑ k ∈ Finset.Iic n, f k := by
  rw [tsum_eq_sum (s := Finset.Iic n) fun k hk ↦ indicator_of_notMem (by simpa using hk) _]
  exact Finset.sum_congr rfl fun k hk ↦ indicator_of_mem (by simpa using hk) _

private lemma lintegral_Ioo_eq_of_eqOn_sub {a b : ℝ} {k : ℕ}
    (hsub : Ioo a b ⊆ Ioo (k : ℝ) ((k : ℝ) + 1)) (hvol : volume (Ioo a b) = (4⁻¹ : ℝ≥0∞))
    (c : ℝ≥0∞) {g : ℝ → ℝ≥0∞}
    (hg : ∀ s ∈ Ioo (k : ℝ) ((k : ℝ) + 1), g s = (Ioo a b).indicator (fun _ ↦ 4 * c) s) :
    ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), g s = c := by
  have h4_mul : (4 : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [setLIntegral_congr_fun measurableSet_Ioo hg, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
    setLIntegral_const, hvol, mul_assoc, mul_comm c, ← mul_assoc, h4_mul, one_mul]

private lemma seqELpNorm_discreteHardy_le_interior {p q : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hq_top : q ≠ ∞) (hpq : p ≤ q) (u v a : ℕ → ℝ≥0∞)
    (hB : discreteBradleyConst p q u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) p < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
      discreteHardyFactor p q * discreteBradleyConst p q u v *
        seqELpNorm (fun k ↦ v k * a k) p := by
  set pr := p.toReal
  set qr := q.toReal
  have hpr : 1 < pr := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < pr := zero_lt_one.trans hpr
  have hpr1 : 0 < pr - 1 := sub_pos.mpr hpr
  have hpqr : pr ≤ qr := ENNReal.toReal_mono hq_top hpq
  have hqr0 : 0 < qr := hpr0.trans_le hpqr
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp1.le
  have hcr : pr.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hpr
  have hconj_eq : (ENNReal.conjExponent p).toReal = pr / (pr - 1) := by
    have hinv : (ENNReal.conjExponent p).toReal⁻¹ = (pr - 1) / pr := by
      rw [sub_div, div_self hpr0.ne', one_div]
      linarith [hcr.inv_add_inv_eq_one]
    rw [← inv_inv (ENNReal.conjExponent p).toReal, hinv, inv_div]
  have h1p : 1 - 1 / pr = 1 / (ENNReal.conjExponent p).toReal := by
    rw [one_div, one_div]
    linarith [hcr.inv_add_inv_eq_one]
  let f_cont : ℝ → ℝ≥0∞ := fun s ↦
    if s < (Nat.floor s : ℝ) + 1 / 4 then 4 * a (Nat.floor s) else 0
  let ω_cont : ℝ → ℝ≥0∞ := fun s ↦
    if s < (Nat.floor s : ℝ) + 1 / 4 then (4⁻¹ : ℝ≥0∞) ^ (pr - 1) * v (Nat.floor s) ^ pr else ⊤
  let h_cont : ℝ → ℝ≥0∞ := fun t ↦
    if (Nat.floor t : ℝ) + 3 / 4 < t then 4 * u (Nat.floor t) ^ qr else 0
  have hf_meas : Measurable f_cont :=
    Measurable.ite (measurableSet_lt measurable_id
      ((measurable_from_top.comp Nat.measurable_floor).add measurable_const))
      (measurable_const.mul (measurable_from_top.comp Nat.measurable_floor)) measurable_const
  have hω_meas : Measurable ω_cont :=
    Measurable.ite (measurableSet_lt measurable_id
      ((measurable_from_top.comp Nat.measurable_floor).add measurable_const))
      (measurable_const.mul ((measurable_from_top.comp Nat.measurable_floor).pow_const pr))
      measurable_const
  have hh_meas : Measurable h_cont :=
    Measurable.ite (measurableSet_lt
      ((measurable_from_top.comp Nat.measurable_floor).add measurable_const) measurable_id)
      (measurable_const.mul ((measurable_from_top.comp Nat.measurable_floor).pow_const qr))
      measurable_const
  have hfloor_cell (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
      Nat.floor s = k :=
    Nat.floor_eq_on_Ico k s ⟨hs.1.le, hs.2⟩
  have hvol_left (k : ℕ) : volume (Ioo (k : ℝ) ((k : ℝ) + 1 / 4)) = (4⁻¹ : ℝ≥0∞) := by
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hvol_right (k : ℕ) : volume (Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 1)) = (4⁻¹ : ℝ≥0∞) := by
    rw [Real.volume_Ioo, show (k : ℝ) + 1 - ((k : ℝ) + 3 / 4) = 1 / 4 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hcell_f (k : ℕ) : ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), f_cont s = a k := by
    refine lintegral_Ioo_eq_of_eqOn_sub
      (Ioo_subset_Ioo_right (by linarith)) (hvol_left k) (a k) fun s hs ↦ ?_
    by_cases hlt : s < (k : ℝ) + 1 / 4
    · have hs' : s ∈ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := ⟨hs.1, hlt⟩
      rw [indicator_of_mem hs' (fun _ ↦ 4 * a k)]
      simp only [f_cont, hfloor_cell k hs, hlt, ↓reduceIte]
    · have hs' : s ∉ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := fun h ↦ hlt h.2
      rw [indicator_of_notMem hs' (fun _ ↦ 4 * a k)]
      simp only [f_cont, hfloor_cell k hs, hlt, ↓reduceIte]
  have hcell_σ (k : ℕ) :
      ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), dualPowerWeightENNReal pr ω_cont s =
        v k ^ (-(ENNReal.conjExponent p).toReal) := by
    refine lintegral_Ioo_eq_of_eqOn_sub
      (Ioo_subset_Ioo_right (by linarith)) (hvol_left k) _ fun s hs ↦ ?_
    by_cases hlt : s < (k : ℝ) + 1 / 4
    · have hs' : s ∈ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := ⟨hs.1, hlt⟩
      rw [indicator_of_mem hs' (fun _ ↦ 4 * v k ^ (-(ENNReal.conjExponent p).toReal))]
      simp only [dualPowerWeightENNReal_def, ω_cont, hfloor_cell k hs, hlt, ↓reduceIte]
      set r := 1 / (pr - 1)
      have hr0 : 0 ≤ r := (one_div_pos.mpr hpr1).le
      rw [show -(1 / (pr - 1)) = -r by rfl, ENNReal.rpow_neg,
        ENNReal.mul_rpow_of_nonneg _ _ hr0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (pr - 1) * r = 1 by simp only [r]; field_simp [hpr1.ne'], ENNReal.rpow_one,
        show pr * r = (ENNReal.conjExponent p).toReal by
          rw [hconj_eq]; simp only [r, div_eq_mul_inv, one_mul],
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show ((4⁻¹ : ℝ≥0∞))⁻¹ = 4 by rw [inv_inv],
        ← ENNReal.rpow_neg, mul_comm]
    · have hs' : s ∉ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := fun h ↦ hlt h.2
      rw [indicator_of_notMem hs' (fun _ ↦ 4 * v k ^ (-(ENNReal.conjExponent p).toReal))]
      simp only [dualPowerWeightENNReal_def, ω_cont, hfloor_cell k hs, hlt, ↓reduceIte]
      exact ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hpr1))
  have hcell_fpω (k : ℕ) :
      ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), f_cont s ^ pr * ω_cont s = (v k * a k) ^ pr := by
    refine lintegral_Ioo_eq_of_eqOn_sub
      (Ioo_subset_Ioo_right (by linarith)) (hvol_left k) _ fun s hs ↦ ?_
    by_cases hlt : s < (k : ℝ) + 1 / 4
    · have hs' : s ∈ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := ⟨hs.1, hlt⟩
      rw [indicator_of_mem hs' (fun _ ↦ 4 * (v k * a k) ^ pr)]
      simp only [f_cont, ω_cont, hfloor_cell k hs, hlt, ↓reduceIte,
        ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
      have hpow4 : (4 : ℝ≥0∞) ^ pr * (4⁻¹ : ℝ≥0∞) ^ (pr - 1) = 4 := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (by norm_num)
          (by norm_num), show pr + -(pr - 1) = 1 by ring, ENNReal.rpow_one]
      calc (4 : ℝ≥0∞) ^ pr * a k ^ pr * ((4⁻¹ : ℝ≥0∞) ^ (pr - 1) * v k ^ pr)
          = ((4 : ℝ≥0∞) ^ pr * (4⁻¹ : ℝ≥0∞) ^ (pr - 1)) * (v k ^ pr * a k ^ pr) := by ring
        _ = 4 * (v k ^ pr * a k ^ pr) := by rw [hpow4]
    · have hs' : s ∉ Ioo (k : ℝ) ((k : ℝ) + 1 / 4) := fun h ↦ hlt h.2
      rw [indicator_of_notMem hs' (fun _ ↦ 4 * (v k * a k) ^ pr)]
      simp only [f_cont, ω_cont, hfloor_cell k hs, hlt, ↓reduceIte,
        ENNReal.zero_rpow_of_pos hpr0, zero_mul]
  have hhardy_val (n : ℕ) {t : ℝ} (ht : t ∈ Ioo ((n : ℝ) + 3 / 4) ((n : ℝ) + 1)) :
      eHardyOp f_cont t = ∑ k ∈ Finset.Iic n, a k := by
    have hioo_eq : ∫⁻ s in Ioo (0 : ℝ) t, f_cont s =
        ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) t).indicator f_cont s := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      congr 1
      ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp [hs, mem_Ioi.mpr hs.1]
      · simp only [indicator, mem_Ioi, hs, ↓reduceIte, ite_self]
    rw [eHardyOp_def, hioo_eq, lintegral_Ioi_zero_eq_tsum_Ioo]
    have hterm_le (k : ℕ) (hkn : k ≤ n) :
        ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), (Ioo 0 t).indicator f_cont s = a k := by
      have hsub : Ioo (k : ℝ) ((k : ℝ) + 1 / 4) ⊆ Ioo 0 t := by
        intro s hs
        have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
        exact ⟨lt_of_le_of_lt (Nat.cast_nonneg k) hs.1, by linarith [hs.2, hk_le, ht.1]⟩
      have hcongr : ∀ s ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
          (Ioo 0 t).indicator f_cont s = f_cont s := by
        intro s hs
        by_cases hlt : s < (k : ℝ) + 1 / 4
        · exact indicator_of_mem (hsub ⟨hs.1, hlt⟩) f_cont
        · have hf0 : f_cont s = 0 := by
            dsimp only [f_cont]
            rw [hfloor_cell k hs]
            split_ifs
            rfl
          rw [hf0]
          by_cases hmem : s ∈ Ioo (0 : ℝ) t
          · rw [indicator_of_mem hmem f_cont, hf0]
          · exact indicator_of_notMem hmem f_cont
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, hcell_f k]
    have hterm_gt (k : ℕ) (hk : k ∉ Finset.Iic n) :
        ∫⁻ s in Ioo (k : ℝ) ((k : ℝ) + 1), (Ioo 0 t).indicator f_cont s = 0 := by
      have hnk : (n : ℝ) + 1 ≤ k := by
        exact_mod_cast Nat.lt_of_not_ge (fun h ↦ hk (Finset.mem_Iic.mpr h))
      have hdisj : Disjoint (Ioo (k : ℝ) ((k : ℝ) + 1)) (Ioo 0 t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          False.elim (lt_irrefl _ (lt_of_lt_of_le h2.2 (le_trans ht.2.le (le_trans hnk h1.1.le))))
      refine (setLIntegral_congr_fun measurableSet_Ioo (fun s hs ↦
        indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj hs) _)).trans ?_
      simp
    rw [tsum_eq_sum (s := Finset.Iic n) hterm_gt]
    exact Finset.sum_congr rfl fun k hk ↦ hterm_le k (Finset.mem_Iic.mp hk)
  have hLHS_eq : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f_cont t) ^ qr * h_cont t =
      ∑' n : ℕ, (u n * ∑ k ∈ Finset.Iic n, a k) ^ qr := by
    rw [lintegral_Ioi_zero_eq_tsum_Ioo]
    refine tsum_congr fun n ↦ ?_
    refine lintegral_Ioo_eq_of_eqOn_sub
      (Ioo_subset_Ioo_left (by linarith)) (hvol_right n) _ fun t ht ↦ ?_
    by_cases hgt : (n : ℝ) + 3 / 4 < t
    · have ht' : t ∈ Ioo ((n : ℝ) + 3 / 4) ((n : ℝ) + 1) := ⟨hgt, ht.2⟩
      rw [hhardy_val n ht', indicator_of_mem ht']
      simp only [h_cont, hfloor_cell n ht, hgt, ↓reduceIte,
        ENNReal.mul_rpow_of_nonneg _ _ hqr0.le]
      ring
    · simp [h_cont, hfloor_cell n ht, hgt]
  have hRHS_eq : ∫⁻ s in Ioi (0 : ℝ), f_cont s ^ pr * ω_cont s =
      ∑' k : ℕ, (v k * a k) ^ pr := by
    rw [lintegral_Ioi_zero_eq_tsum_Ioo]
    exact tsum_congr hcell_fpω
  have hRHS_fin : ∫⁻ s in Ioi (0 : ℝ), f_cont s ^ pr * ω_cont s < ⊤ := by
    rw [hRHS_eq]
    rw [seqELpNorm_of_ne_top _ hp_top] at hR
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr0)] at hR
    exact lt_irrefl ⊤ hR
  have hB_le : hardyBradleyConst pr qr h_cont ω_cont ≤ discreteBradleyConst p q u v := by
    rw [hardyBradleyConst_le_iff]
    intro t ht0
    set N := Nat.floor t
    have hNt : (N : ℝ) ≤ t := Nat.floor_le ht0.le
    have htN : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
    have htail : ∫⁻ s in Ioi (N : ℝ), h_cont s =
        ∑' n : ℕ, (Ici N).indicator (fun j ↦ u j ^ qr) n := by
      rw [lintegral_Ioi_eq_tsum_Ioo (Nat.cast_nonneg N)]
      refine tsum_congr fun n ↦ ?_
      by_cases hNn : N ≤ n
      · have hNn' : n ∈ Ici N := hNn
        simp only [indicator_of_mem hNn']
        have hsub : Ioo ((n : ℝ) + 3 / 4) ((n : ℝ) + 1) ⊆ Ioi (N : ℝ) := by
          intro s hs
          have hNn_r : (N : ℝ) ≤ n := Nat.cast_le.mpr hNn
          exact lt_of_le_of_lt (by linarith [hNn_r]) hs.1
        refine lintegral_Ioo_eq_of_eqOn_sub
          (Ioo_subset_Ioo_left (by linarith)) (hvol_right n) (u n ^ qr) fun s hs ↦ ?_
        by_cases hgt : (n : ℝ) + 3 / 4 < s
        · have hs' : s ∈ Ioo ((n : ℝ) + 3 / 4) ((n : ℝ) + 1) := ⟨hgt, hs.2⟩
          rw [indicator_of_mem (hsub hs'), indicator_of_mem hs']
          simp [h_cont, hfloor_cell n hs, hgt]
        · simp [h_cont, hfloor_cell n hs, hgt]
      · have hNn' : n ∉ Ici N := hNn
        simp only [indicator_of_notMem hNn']
        have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast Nat.lt_of_not_ge hNn
        have hdisj : Disjoint (Ioo (n : ℝ) ((n : ℝ) + 1)) (Ioi (N : ℝ)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦
            False.elim (lt_irrefl _ (lt_of_lt_of_le h1.2 (le_trans hnN (le_of_lt h2))))
        refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj hs) _).trans ?_
        simp
    have hhead : ∫⁻ s in Ioo (0 : ℝ) ((N : ℝ) + 1), dualPowerWeightENNReal pr ω_cont s =
        ∑' k : ℕ, (Iic N).indicator (fun j ↦ (v j)⁻¹ ^ (ENNReal.conjExponent p).toReal) k := by
      have hioo_eq : ∫⁻ s in Ioo (0 : ℝ) ((N : ℝ) + 1), dualPowerWeightENNReal pr ω_cont s =
          ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) ((N : ℝ) + 1)).indicator
            (dualPowerWeightENNReal pr ω_cont) s := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
        congr 1
        ext s
        by_cases hs : s ∈ Ioo (0 : ℝ) ((N : ℝ) + 1)
        · simp [hs, mem_Ioi.mpr hs.1]
        · simp only [indicator, mem_Ioi, hs, ↓reduceIte, ite_self]
      rw [hioo_eq, lintegral_Ioi_zero_eq_tsum_Ioo]
      refine tsum_congr fun k ↦ ?_
      by_cases hkN : k ≤ N
      · have hkN' : k ∈ Iic N := hkN
        simp only [indicator_of_mem hkN']
        have hsub : Ioo (k : ℝ) ((k : ℝ) + 1) ⊆ Ioo (0 : ℝ) ((N : ℝ) + 1) :=
          Ioo_subset_Ioo (Nat.cast_nonneg k) (by exact_mod_cast Nat.succ_le_succ hkN)
        refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          indicator_of_mem (hsub hs) _).trans ?_
        rw [hcell_σ k]
        simp_rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
      · have hkN' : k ∉ Iic N := hkN
        simp only [indicator_of_notMem hkN']
        have hNk : (N : ℝ) + 1 ≤ k := by exact_mod_cast Nat.lt_of_not_ge hkN
        have hdisj : Disjoint (Ioo (k : ℝ) ((k : ℝ) + 1)) (Ioo (0 : ℝ) ((N : ℝ) + 1)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦
            False.elim (lt_irrefl _ (lt_of_lt_of_le h2.2 (le_trans hNk h1.1.le)))
        refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj hs) _).trans ?_
        simp
    have h1 : (∫⁻ s in Ioi t, h_cont s) ^ (1 / qr) ≤
        seqELpNorm ((Ici N).indicator u) q := by
      rw [seqELpNorm_indicator_eq_tsum _ _ hq_top, ← htail]
      exact ENNReal.rpow_le_rpow (lintegral_mono_set (Ioi_subset_Ioi hNt))
        (one_div_pos.mpr hqr0).le
    have hp'1 : ENNReal.conjExponent p ≠ ∞ := fun h ↦
      hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
    have h2 : (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal pr ω_cont s) ^ (1 - 1 / pr) ≤
        seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent p) := by
      rw [h1p, seqELpNorm_indicator_eq_tsum _ _ hp'1, ← hhead]
      exact ENNReal.rpow_le_rpow (lintegral_mono_set (Ioo_subset_Ioo_right htN.le))
        (one_div_pos.mpr hcr.symm.pos).le
    exact (mul_le_mul' h1 h2).trans (mul_le_discreteBradleyConst p q u v N)
  have hmain := lintegral_eHardyOp_rpow_mul_le hpr hpqr hh_meas.aemeasurable
    hω_meas.aemeasurable hf_meas.aemeasurable (hB_le.trans_lt hB) hRHS_fin
  rw [hLHS_eq, hRHS_eq, ← seqELpNorm_of_ne_top _ hq_top, ← seqELpNorm_of_ne_top _ hp_top,
    ← discreteHardyFactor_of_one_lt_of_ne_top q hp1 hp_top] at hmain
  refine hmain.trans ?_
  gcongr

private lemma discreteHardyFactor_one (q : ℝ≥0∞) : discreteHardyFactor 1 q = 1 := by
  simp [discreteHardyFactor_def, ENNReal.conjExponent]

private lemma discreteHardyFactor_top : discreteHardyFactor ∞ ∞ = 1 := by
  simp [discreteHardyFactor_def, ENNReal.conjExponent]

private lemma mul_le_mul_inv_mul_of_le_top (u v a C : ℝ≥0∞)
    (huv : u * v⁻¹ ≤ C) (hC : C < ∞) (hva : v * a < ∞) :
    u * a ≤ C * (v * a) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [ENNReal.inv_zero, ENNReal.mul_top'] at huv
    split_ifs at huv with hu0
    · simp [hu0]
    · exact absurd (top_unique huv) hC.ne
  rcases eq_or_ne v ⊤ with rfl | hvt
  · have ha0 : a = 0 := by
      by_contra ha0
      rw [ENNReal.top_mul ha0] at hva
      exact hva.ne rfl
    simp [ha0]
  calc u * a = u * (v⁻¹ * v) * a := by rw [ENNReal.inv_mul_cancel hv0 hvt, mul_one]
    _ = (u * v⁻¹) * (v * a) := by ring
    _ ≤ C * (v * a) := by gcongr

private lemma seqELpNorm_discreteHardy_le_one_top (u v a : ℕ → ℝ≥0∞)
    (hB : discreteBradleyConst 1 ∞ u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) 1 < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) ∞ ≤
      discreteHardyFactor 1 ∞ * discreteBradleyConst 1 ∞ u v *
        seqELpNorm (fun k ↦ v k * a k) 1 := by
  rw [discreteHardyFactor_one, one_mul, seqELpNorm_top, seqELpNorm_one]
  refine iSup_le fun n ↦ ?_
  rw [Finset.mul_sum]
  have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
  calc ∑ k ∈ Finset.Iic n, u n * a k
      ≤ ∑ k ∈ Finset.Iic n, discreteBradleyConst 1 ∞ u v * (v k * a k) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_inv_mul_of_le_top _ _ _ _ ?_ hB ?_
          · have hu : u n ≤ seqELpNorm ((Ici n).indicator u) ∞ :=
              le_trans (by simp) (single_le_seqELpNorm ((Ici n).indicator u) le_top n)
            have hv : (v k)⁻¹ ≤
                seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) (ENNReal.conjExponent 1) := by
              have hk' : k ∈ Iic n := Finset.mem_Iic.mp hk
              rw [hconj]
              exact le_trans (by simp [hk'])
                (single_le_seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) le_top k)
            exact (mul_le_mul' hu hv).trans (mul_le_discreteBradleyConst 1 ∞ u v n)
          · rw [seqELpNorm_one] at hR
            exact (le_tsum (fun j ↦ v j * a j) k).trans_lt hR
    _ = discreteBradleyConst 1 ∞ u v * ∑ k ∈ Finset.Iic n, v k * a k :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ discreteBradleyConst 1 ∞ u v * ∑' k, v k * a k := by
          gcongr
          exact sum_le_tsum _

private lemma seqELpNorm_discreteHardy_le_one_lt_top {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (u v a : ℕ → ℝ≥0∞) (hB : discreteBradleyConst 1 q u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) 1 < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
      discreteHardyFactor 1 q * discreteBradleyConst 1 q u v *
        seqELpNorm (fun k ↦ v k * a k) 1 := by
  rw [discreteHardyFactor_one, one_mul, seqELpNorm_one]
  have hsum_eq (n : ℕ) :
      u n * ∑ k ∈ Finset.Iic n, a k = ∑' k : ℕ, (Ici k).indicator u n * a k := by
    rw [Finset.mul_sum]
    have hts : ∑' k : ℕ, (Ici k).indicator u n * a k = ∑ k ∈ Finset.Iic n, u n * a k := by
      rw [tsum_eq_sum fun k hk ↦ by
        have hnk : n ∉ Ici k := fun h ↦ hk (Finset.mem_Iic.mpr h)
        simp [hnk]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n ∈ Ici k := Finset.mem_Iic.mp hk
      simp [hnk]
    exact hts.symm
  simp_rw [hsum_eq]
  refine (seqELpNorm_tsum_le _ hq1).trans ?_
  calc ∑' k : ℕ, seqELpNorm (fun n ↦ (Ici k).indicator u n * a k) q
      = ∑' k : ℕ, a k * seqELpNorm ((Ici k).indicator u) q := by
          refine tsum_congr fun k ↦ ?_
          simp_rw [mul_comm _ (a k)]
          exact seqELpNorm_const_mul (a k) ((Ici k).indicator u) hq1
    _ ≤ ∑' k : ℕ, discreteBradleyConst 1 q u v * (v k * a k) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [mul_comm (a k)]
          refine mul_le_mul_inv_mul_of_le_top _ _ _ _ ?_ hB ?_
          · rw [discreteBradleyConst_one_eq]
            exact le_iSup_of_le k le_rfl
          · rw [seqELpNorm_one] at hR
            exact (le_tsum (fun j ↦ v j * a j) k).trans_lt hR
    _ = discreteBradleyConst 1 q u v * ∑' k : ℕ, v k * a k := ENNReal.tsum_mul_left

private lemma seqELpNorm_discreteHardy_le_top_top (u v a : ℕ → ℝ≥0∞)
    (hB : discreteBradleyConst ∞ ∞ u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) ∞ < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) ∞ ≤
      discreteHardyFactor ∞ ∞ * discreteBradleyConst ∞ ∞ u v *
        seqELpNorm (fun k ↦ v k * a k) ∞ := by
  rw [discreteHardyFactor_top, one_mul, seqELpNorm_top]
  refine iSup_le fun n ↦ ?_
  rw [Finset.mul_sum]
  set M := seqELpNorm (fun k ↦ v k * a k) ∞
  have hconj : ENNReal.conjExponent ∞ = 1 := by simp [ENNReal.conjExponent]
  have hterm (k : ℕ) (hk : k ∈ Finset.Iic n) : u n * a k ≤ (u n * (v k)⁻¹) * M := by
    rcases eq_or_ne (v k) 0 with hvk0 | hvk0
    · have hu0 : u n = 0 := by
        have hu : u n ≤ seqELpNorm ((Ici n).indicator u) ∞ :=
          le_trans (by simp) (single_le_seqELpNorm ((Ici n).indicator u) le_top n)
        have hv : (v k)⁻¹ ≤
            seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) (ENNReal.conjExponent ∞) := by
          have hk' : k ∈ Iic n := Finset.mem_Iic.mp hk
          rw [hconj]
          exact le_trans (by simp [hk'])
            (single_le_seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) le_rfl k)
        have hle := (mul_le_mul' hu hv).trans (mul_le_discreteBradleyConst ∞ ∞ u v n)
        rw [hvk0, ENNReal.inv_zero, ENNReal.mul_top'] at hle
        split_ifs at hle with hu_zero
        · exact hu_zero
        · exact absurd (top_unique hle) hB.ne
      simp [hu0]
    rcases eq_or_ne (v k) ⊤ with hvkt | hvkt
    · have ha0 : a k = 0 := by
        by_contra ha0
        have hvk_le : v k * a k ≤ M := by
          simpa [M] using single_le_seqELpNorm (fun j ↦ v j * a j) le_top k
        rw [hvkt, ENNReal.top_mul ha0] at hvk_le
        exact hR.ne (top_unique hvk_le)
      simp [ha0]
    · calc u n * a k = u n * ((v k)⁻¹ * v k) * a k := by
            rw [ENNReal.inv_mul_cancel hvk0 hvkt, mul_one]
        _ = (u n * (v k)⁻¹) * (v k * a k) := by ring
        _ ≤ (u n * (v k)⁻¹) * M := by
            gcongr
            simpa [M] using single_le_seqELpNorm (fun j ↦ v j * a j) le_top k
  calc ∑ k ∈ Finset.Iic n, u n * a k
      ≤ ∑ k ∈ Finset.Iic n, (u n * (v k)⁻¹) * M := Finset.sum_le_sum hterm
    _ = (u n * ∑ k ∈ Finset.Iic n, (v k)⁻¹) * M := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (seqELpNorm ((Ici n).indicator u) ∞ *
          seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) (ENNReal.conjExponent ∞)) * M := by
          gcongr
          · simpa using single_le_seqELpNorm ((Ici n).indicator u) le_top n
          · rw [hconj, seqELpNorm_one, tsum_Iic_indicator]
    _ ≤ discreteBradleyConst ∞ ∞ u v * M := by
          gcongr
          exact mul_le_discreteBradleyConst ∞ ∞ u v n

private lemma seqELpNorm_discreteHardy_le_interior_top {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v a : ℕ → ℝ≥0∞) (hB : discreteBradleyConst p ∞ u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) p < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) ∞ ≤
      discreteHardyFactor p ∞ * discreteBradleyConst p ∞ u v *
        seqELpNorm (fun k ↦ v k * a k) p := by
  have hfac : 1 ≤ discreteHardyFactor p ∞ := one_le_discreteHardyFactor hp1.le le_top
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left bot_le hfac) bot_le)
  rw [seqELpNorm_top]
  refine iSup_le fun n ↦ ?_
  set p' := ENNReal.conjExponent p
  have hc : p.HolderConjugate p' := .conjExponent hp1.le
  have hp'1 : p' ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hcr : p'.toReal.HolderConjugate p.toReal := (hc.toReal hpr).symm
  have hp'0 : 0 < p'.toReal := hcr.pos
  have hterm (k : ℕ) (hk : k ∈ Finset.Iic n) :
      u n * a k ≤ u n * ((v k)⁻¹ * (v k * a k)) := by
    rcases eq_or_ne (v k) 0 with hvk0 | hvk0
    · have hu0 : u n = 0 := by
        have hu : u n ≤ seqELpNorm ((Ici n).indicator u) ∞ :=
          le_trans (by simp) (single_le_seqELpNorm ((Ici n).indicator u) le_top n)
        have hv : (v k)⁻¹ ≤ seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) p' := by
          have hk' : k ∈ Iic n := Finset.mem_Iic.mp hk
          simpa [hk'] using single_le_seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹))
            hc.symm.one_le k
        have hle := (mul_le_mul' hu hv).trans (mul_le_discreteBradleyConst p ∞ u v n)
        rw [hvk0, ENNReal.inv_zero, ENNReal.mul_top'] at hle
        split_ifs at hle with hu_zero
        · exact hu_zero
        · exact absurd (top_unique hle) hB.ne
      simp [hu0]
    rcases eq_or_ne (v k) ⊤ with hvkt | hvkt
    · have ha0 : a k = 0 := by
        by_contra ha0
        have hvk_le : v k * a k ≤ seqELpNorm (fun j ↦ v j * a j) p :=
          single_le_seqELpNorm (fun j ↦ v j * a j) hp1.le k
        rw [hvkt, ENNReal.top_mul ha0] at hvk_le
        exact hR.ne (top_unique hvk_le)
      simp [ha0]
    · rw [ENNReal.inv_mul_cancel_left hvk0 hvkt]
  calc u n * ∑ k ∈ Finset.Iic n, a k
      = ∑ k ∈ Finset.Iic n, u n * a k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.Iic n, u n * ((v k)⁻¹ * (v k * a k)) := Finset.sum_le_sum hterm
    _ = u n * ∑ k ∈ Finset.Iic n, (v k)⁻¹ * (v k * a k) := (Finset.mul_sum _ _ _).symm
    _ ≤ u n * ((∑ k ∈ Finset.Iic n, (v k)⁻¹ ^ p'.toReal) ^ (1 / p'.toReal) *
          (∑ k ∈ Finset.Iic n, (v k * a k) ^ p.toReal) ^ (1 / p.toReal)) := by
          gcongr
          exact ENNReal.inner_le_Lp_mul_Lq (Finset.Iic n) (fun k ↦ (v k)⁻¹)
            (fun k ↦ v k * a k) hcr
    _ ≤ (seqELpNorm ((Ici n).indicator u) ∞ *
          seqELpNorm ((Iic n).indicator (fun j ↦ (v j)⁻¹)) p') *
          seqELpNorm (fun k ↦ v k * a k) p := by
          rw [← mul_assoc]
          gcongr
          · simpa using single_le_seqELpNorm ((Ici n).indicator u) le_top n
          · rw [seqELpNorm_indicator_eq_tsum _ _ hp'1, tsum_Iic_indicator]
          · rw [seqELpNorm_of_ne_top _ hp_top]
            exact ENNReal.rpow_le_rpow (sum_le_tsum _) (one_div_pos.mpr hpr0).le
    _ ≤ discreteBradleyConst p ∞ u v * seqELpNorm (fun k ↦ v k * a k) p := by
          gcongr
          exact mul_le_discreteBradleyConst p ∞ u v n

/-- **Discrete Muckenhoupt–Bradley two-weight Hardy inequality** across the full mixed-norm
range `1 ≤ p ≤ q ≤ ∞`. -/
theorem seqELpNorm_discreteHardy_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (u v a : ℕ → ℝ≥0∞) (hB : discreteBradleyConst p q u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * a k) p < ∞) :
    seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
      discreteHardyFactor p q * discreteBradleyConst p q u v *
        seqELpNorm (fun k ↦ v k * a k) p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rcases eq_or_ne q ∞ with rfl | _
    · exact seqELpNorm_discreteHardy_le_one_top u v a hB hR
    · exact seqELpNorm_discreteHardy_le_one_lt_top hpq u v a hB hR
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    exact seqELpNorm_discreteHardy_le_top_top u v a hB hR
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact seqELpNorm_discreteHardy_le_interior_top hp1 hp_top u v a hB hR
  · exact seqELpNorm_discreteHardy_le_interior hp1 hp_top hq_top hpq u v a hB hR

/-- Normed-group form of the discrete Muckenhoupt–Bradley inequality (`1 ≤ p ≤ q ≤ ∞`). -/
theorem seqELpNorm_norm_discreteHardy_le {E : Type*} [NormedAddCommGroup E]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (u v : ℕ → ℝ≥0∞) (a : ℕ → E)
    (hB : discreteBradleyConst p q u v < ∞)
    (hR : seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p < ∞) :
    seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
      discreteHardyFactor p q * discreteBradleyConst p q u v *
        seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p := by
  refine le_trans (seqELpNorm_mono (fun n ↦ ?_) q)
    (seqELpNorm_discreteHardy_le hp hpq u v (fun k ↦ ‖a k‖ₑ) hB hR)
  gcongr
  exact eNorm_sum_le _ _

private lemma discreteBradleyConst_le_of_bound_finite {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u v : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ a : ℕ → ℝ≥0∞, (∀ k, a k < ∞) → seqELpNorm (fun k ↦ v k * a k) p < ∞ →
      seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
        C * seqELpNorm (fun k ↦ v k * a k) p) :
    discreteBradleyConst p q u v ≤ C := by
  have hq : 1 ≤ q := hp.trans hpq
  rw [discreteBradleyConst_le_iff]
  intro N
  have hlow (a : ℕ → ℝ≥0∞) (ha_fin : ∀ k, a k < ∞)
      (ha_lt : seqELpNorm (fun k ↦ v k * a k) p < ∞) :
      seqELpNorm ((Ici N).indicator u) q * (∑ k ∈ Finset.Iic N, a k) ≤
        C * seqELpNorm (fun k ↦ v k * a k) p := by
    refine le_trans ?_ (hC a ha_fin ha_lt)
    rw [mul_comm _ (∑ k ∈ Finset.Iic N, a k),
      ← seqELpNorm_const_mul (∑ k ∈ Finset.Iic N, a k) _ hq]
    refine seqELpNorm_mono (fun n ↦ ?_) q
    by_cases hn : n ∈ Ici N
    · rw [indicator_of_mem hn, mul_comm (∑ k ∈ Finset.Iic N, a k)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (mem_Ici.mp hn))) bot_le
    · simp [indicator_of_notMem hn]
  by_cases hv_zero : ∃ k ≤ N, v k = 0
  · obtain ⟨k₀, hk₀N, hvk₀⟩ := hv_zero
    let a : ℕ → ℝ≥0∞ := Pi.single k₀ 1
    have ha_fin (k : ℕ) : a k < ∞ := by
      by_cases hk : k = k₀
      · rw [hk]; simp [a]
      · simp [a, Pi.single_eq_of_ne hk]
    have ha_sum : ∑ k ∈ Finset.Iic N, a k = 1 := by
      rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_Iic.mpr hk₀N)
        (fun k _ hne ↦ Pi.single_eq_of_ne hne 1)]
      exact Pi.single_eq_same k₀ 1
    have hva_zero : (fun k ↦ v k * a k) = 0 := by
      ext k
      by_cases hk : k = k₀
      · rw [hk]; simp only [a, Pi.single_eq_same, hvk₀, zero_mul, Pi.zero_apply]
      · simp [a, Pi.single_eq_of_ne hk]
    have ha_lt : seqELpNorm (fun k ↦ v k * a k) p < ∞ := by
      rw [hva_zero, seqELpNorm_zero hp]
      exact ENNReal.zero_lt_top
    have hbd := hlow a ha_fin ha_lt
    rw [ha_sum, mul_one, hva_zero, seqELpNorm_zero hp, mul_zero] at hbd
    have hu_zero : seqELpNorm ((Ici N).indicator u) q = 0 := le_antisymm hbd bot_le
    rw [hu_zero, zero_mul]
    exact bot_le
  · push Not at hv_zero
    rcases eq_or_lt_of_le hp with rfl | hp1
    · have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
      rw [hconj, seqELpNorm_indicator_eq_iSup]
      simp_rw [ENNReal.mul_iSup]
      refine iSup₂_le fun (k₀ : ℕ) (hk₀N : k₀ ∈ Iic N) ↦ ?_
      change k₀ ≤ N at hk₀N
      rcases eq_or_ne (v k₀) ⊤ with hvkt | hvkt
      · simp [hvkt]
      · let a : ℕ → ℝ≥0∞ := Pi.single k₀ (v k₀)⁻¹
        have ha_fin (k : ℕ) : a k < ∞ := by
          by_cases hk : k = k₀
          · rw [hk]
            simpa [a] using ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hv_zero k₀ hk₀N))
          · simp [a, Pi.single_eq_of_ne hk]
        have ha_sum : ∑ k ∈ Finset.Iic N, a k = (v k₀)⁻¹ := by
          rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_Iic.mpr hk₀N)
            (fun k _ hne ↦ Pi.single_eq_of_ne hne _)]
          exact Pi.single_eq_same k₀ _
        have hva_eq : (fun k ↦ v k * a k) = Pi.single k₀ 1 := by
          ext k
          by_cases hk : k = k₀
          · rw [hk]
            simp [a, ENNReal.mul_inv_cancel (hv_zero k₀ hk₀N) hvkt]
          · simp [a, Pi.single_eq_of_ne hk]
        have ha_lt : seqELpNorm (fun k ↦ v k * a k) 1 < ∞ := by
          rw [hva_eq, seqELpNorm_one, tsum_pi_single]
          exact ENNReal.one_lt_top
        have hbd := hlow a ha_fin ha_lt
        rw [ha_sum, hva_eq, seqELpNorm_one, tsum_pi_single, mul_one] at hbd
        exact hbd
    rcases eq_or_ne p ∞ with rfl | hp_top
    · obtain rfl : q = ∞ := top_le_iff.mp hpq
      have hconj : ENNReal.conjExponent ∞ = 1 := by simp [ENNReal.conjExponent]
      rw [hconj, seqELpNorm_one, tsum_Iic_indicator]
      let a : ℕ → ℝ≥0∞ := fun k ↦ if k ≤ N then (v k)⁻¹ else 0
      have ha_fin (k : ℕ) : a k < ∞ := by
        by_cases hk : k ≤ N
        · simpa [a, hk] using ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hv_zero k hk))
        · simp [a, hk]
      have ha_sum : ∑ k ∈ Finset.Iic N, a k = ∑ k ∈ Finset.Iic N, (v k)⁻¹ :=
        Finset.sum_congr rfl fun k hk ↦ by simp [a, Finset.mem_Iic.mp hk]
      have hva_le : seqELpNorm (fun k ↦ v k * a k) ∞ ≤ 1 := by
        rw [seqELpNorm_top]
        refine iSup_le fun k ↦ ?_
        by_cases hk : k ≤ N
        · rcases eq_or_ne (v k) ⊤ with hvkt | hvkt
          · simp [a, hk, hvkt]
          · simp [a, hk, ENNReal.mul_inv_cancel (hv_zero k hk) hvkt]
        · simp [a, hk]
      have hbd := hlow a ha_fin (hva_le.trans_lt ENNReal.one_lt_top)
      rw [ha_sum] at hbd
      exact hbd.trans (mul_le_of_le_one_right' hva_le)
    · set p' := ENNReal.conjExponent p
      have hc : p.HolderConjugate p' := .conjExponent hp1.le
      have hp'1 : p' ≠ ∞ := fun h ↦
        hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
      have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
      have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
      have hcr : p.toReal.HolderConjugate p'.toReal := hc.toReal hpr
      have hp'0 : 0 < p'.toReal := hcr.symm.pos
      let a : ℕ → ℝ≥0∞ := fun k ↦ if k ≤ N then (v k)⁻¹ ^ p'.toReal else 0
      have ha_fin (k : ℕ) : a k < ∞ := by
        by_cases hk : k ≤ N
        · simpa [a, hk] using ENNReal.rpow_lt_top_of_nonneg hp'0.le
            (ENNReal.inv_ne_top.mpr (hv_zero k hk))
        · simp [a, hk]
      set S : ℝ≥0∞ := ∑ k ∈ Finset.Iic N, (v k)⁻¹ ^ p'.toReal
      have hS_lt : S < ∞ := ENNReal.sum_lt_top.mpr fun k hk ↦ by
        rcases eq_or_ne (v k) ⊤ with hvkt | hvkt
        · rw [hvkt, ENNReal.inv_top, ENNReal.zero_rpow_of_pos hp'0]
          exact ENNReal.zero_lt_top
        · exact ENNReal.rpow_lt_top_of_nonneg hp'0.le
            (ENNReal.inv_ne_top.mpr (hv_zero k (Finset.mem_Iic.mp hk)))
      have hva_term (k : ℕ) : (v k * a k) ^ p.toReal = a k := by
        by_cases hk : k ≤ N
        · rcases eq_or_ne (v k) ⊤ with hvkt | hvkt
          · simp [a, hk, hvkt, ENNReal.zero_rpow_of_pos hp'0,
              ENNReal.zero_rpow_of_pos hpr0]
          · simp only [a, hk, ↓reduceIte]
            have hvk0 := hv_zero k hk
            have hv_pow : v k ^ p.toReal * ((v k)⁻¹ ^ p'.toReal) ^ p.toReal =
                (v k)⁻¹ ^ p'.toReal := by
              rw [← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
                ← ENNReal.rpow_add _ _ hvk0 hvkt,
                show p.toReal + -(p'.toReal * p.toReal) = -p'.toReal by
                  have := hcr.inv_add_inv_eq_one
                  field_simp [hpr0.ne', hp'0.ne'] at this ⊢
                  linarith,
                ENNReal.rpow_neg, ENNReal.inv_rpow]
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le, hv_pow]
        · simp [a, hk, ENNReal.zero_rpow_of_pos hpr0]
      have ha_sum : ∑ k ∈ Finset.Iic N, a k = S :=
        Finset.sum_congr rfl fun k hk ↦ by simp [a, Finset.mem_Iic.mp hk]
      have hRHS_eq : seqELpNorm (fun k ↦ v k * a k) p = S ^ (1 / p.toReal) := by
        rw [seqELpNorm_of_ne_top _ hp_top]
        congr 1
        simp_rw [hva_term]
        have hts : ∑' n : ℕ, a n = ∑ k ∈ Finset.Iic N, a k :=
          tsum_eq_sum fun k hk ↦ by simp [a, Finset.mem_Iic.not.mp hk]
        exact hts.trans ha_sum
      have hhead_eq : seqELpNorm ((Iic N).indicator (fun j ↦ (v j)⁻¹)) p' =
          S ^ (1 / p'.toReal) := by
        rw [seqELpNorm_indicator_eq_tsum _ _ hp'1, tsum_Iic_indicator]
      have ha_lt : seqELpNorm (fun k ↦ v k * a k) p < ∞ := by
        rw [hRHS_eq]
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpr0).le hS_lt.ne
      have hbd := hlow a ha_fin ha_lt
      rw [ha_sum, hRHS_eq] at hbd
      rw [hhead_eq]
      rcases eq_or_ne S 0 with hS0 | hS0
      · rw [hS0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp'0), mul_zero]
        exact bot_le
      · have hsplit : S = S ^ (1 / p'.toReal) * S ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_add _ _ hS0 hS_lt.ne, one_div, one_div, add_comm,
            hcr.inv_add_inv_eq_one, ENNReal.rpow_one]
        have hbd' :
            (seqELpNorm ((Ici N).indicator u) q * S ^ (1 / p'.toReal)) * S ^ (1 / p.toReal) ≤
              C * S ^ (1 / p.toReal) := by
          calc (seqELpNorm ((Ici N).indicator u) q * S ^ (1 / p'.toReal)) * S ^ (1 / p.toReal)
              = seqELpNorm ((Ici N).indicator u) q *
                  (S ^ (1 / p'.toReal) * S ^ (1 / p.toReal)) := by ring
            _ = seqELpNorm ((Ici N).indicator u) q * S := by rw [← hsplit]
            _ ≤ C * S ^ (1 / p.toReal) := hbd
        exact (ENNReal.mul_le_mul_iff_left
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hS_lt.ne).ne'
          (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpr0).le hS_lt.ne).ne).mp hbd'

/-- **Discrete Muckenhoupt–Bradley necessity** for `1 ≤ p ≤ q ≤ ∞`: any valid weighted Hardy
constant `C` dominates `discreteBradleyConst p q u v`. -/
theorem discreteBradleyConst_le_of_bound {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u v : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ a : ℕ → ℝ≥0∞, seqELpNorm (fun k ↦ v k * a k) p < ∞ →
      seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
        C * seqELpNorm (fun k ↦ v k * a k) p) :
    discreteBradleyConst p q u v ≤ C :=
  discreteBradleyConst_le_of_bound_finite hp hpq fun a _ ha_lt ↦ hC a ha_lt

/-- Real-valued necessity of `discreteBradleyConst p q u v` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem discreteBradleyConst_le_of_norm_bound {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u v : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ a : ℕ → ℝ, seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p < ∞ →
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q ≤
        C * seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p) :
    discreteBradleyConst p q u v ≤ C := by
  refine discreteBradleyConst_le_of_bound_finite hp hpq fun a ha_fin ha_lt ↦ ?_
  let b : ℕ → ℝ := fun k ↦ (a k).toReal
  have hb_enorm (k : ℕ) : ‖b k‖ₑ = a k := by
    simp only [b, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_fin k).ne]
  have hsum_enorm (n : ℕ) : ‖∑ k ∈ Finset.Iic n, b k‖ₑ = ∑ k ∈ Finset.Iic n, a k := by
    rw [Real.eNorm_eq_ofReal (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal (ha_fin k).ne
  simpa [hb_enorm, hsum_enorm] using hC b (by simpa [hb_enorm] using ha_lt)

/-- **Discrete Muckenhoupt–Bradley exact characterization** for `1 ≤ p ≤ q ≤ ∞`. -/
theorem exists_discreteHardy_bound_iff {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (u v : ℕ → ℝ≥0∞) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a : ℕ → ℝ≥0∞,
      seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) q ≤
        C * seqELpNorm (fun k ↦ v k * a k) p) ↔
      discreteBradleyConst p q u v < ∞ := by
  refine ⟨fun ⟨C, hCtop, hC⟩ ↦
    (discreteBradleyConst_le_of_bound hp hpq fun a _ ↦ hC a).trans_lt hCtop, fun hB ↦ ?_⟩
  refine ⟨max (discreteHardyFactor p q * discreteBradleyConst p q u v) 1,
    max_lt (ENNReal.mul_lt_top (lt_of_le_of_lt (discreteHardyFactor_le_two hp hpq) (by norm_num))
      hB) ENNReal.one_lt_top, fun a ↦ ?_⟩
  rcases eq_or_ne (seqELpNorm (fun k ↦ v k * a k) p) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    exact le_top
  · refine (seqELpNorm_discreteHardy_le hp hpq u v a hB (lt_top_iff_ne_top.mpr hfin)).trans ?_
    gcongr
    exact le_max_left _ _

end MeasureTheory
