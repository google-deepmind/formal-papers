module

public import PaperLib.Analysis.Vilenkin.Filtration

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Probability.Martingale.Convergence

/-!
# Weisz Atomic Decomposition and $\sigma$-Sublinear Boundedness on Vilenkin Hardy Spaces

Atomic decomposition of the Vilenkin martingale Hardy spaces $H_p(G_m)$ ($0 < p \le 1$) for bounded
Vilenkin sequences $2 \le m_k \le B$, converse atomic synthesis for general nonzero Vilenkin
sequences, and $\sigma$-sublinear $(H_p, L_p)$ boundedness criteria.

## Main declarations

* `VilenkinHarmonic.tendstoUniformly_sum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.martingale_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.eVilenkinHardyNorm_tsum_vilenkinIntervalAvg_le`,
  `VilenkinHarmonic.memVilenkinHardy_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.vilenkinHardyNorm_tsum_vilenkinIntervalAvg_le`:
  converse synthesis and $H_p$ quasi-norm bounds for $\ell^p$-weighted series of simple Vilenkin
  $p$-atoms ($0 < p \le 1$).
* `VilenkinHarmonic.vilenkinAtomicConst`,
  `VilenkinHarmonic.exists_isMeanZeroVilenkinAtom_tsum_of_memVilenkinHardy_eq_zero`,
  `VilenkinHarmonic.exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy`,
  `VilenkinHarmonic.exists_real_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy`,
  `VilenkinHarmonic.memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_tsum`:
  Weisz's predictable look-ahead stopping-time atomic decomposition (mean-zero, general, and
  real-valued refinements) and atomic characterization of $H_p(G_m)$ for $0 < p \le 1$.
* `VilenkinHarmonic.eLpNorm_le_of_isSimpleVilenkinAtom_bound`,
  `VilenkinHarmonic.eLpNorm_le_of_l2_and_compl_atom_bound`,
  `VilenkinHarmonic.eLpNorm_le_of_onSupport_and_compl_atom_bound`:
  $\sigma$-sublinear $(H_p, L_p)$ boundedness criteria via uniform simple-$p$-atom bounds, $L^2$
  plus off-support bounds, and pointwise on-support plus off-support bounds.
* `VilenkinHarmonic.walshPaley_const_one_atomic_benchmark`:
  Walsh–Paley benchmark witnessing simple-$p$-atom representability and non-representability by
  mean-zero $p$-atoms for the constant martingale $1$.

## References

* George Tephnadze, *On the maximal operators of Riesz logarithmic means of Vilenkin-Fourier
  series*, arXiv:1410.7975 (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace VilenkinHarmonic

open MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Converse Atomic Synthesis and Quasi-Norm Bounds -/

private lemma summable_norm_of_rpow {ι : Type*} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ι → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p) : Summable fun j ↦ ‖μseq j‖ := by
  refine Summable.of_norm_bounded_eventually hμ ?_
  filter_upwards [hμ.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with j hj
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  rcases eq_or_lt_of_le (norm_nonneg (μseq j)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp₀.ne']
  · have hle : ‖μseq j‖ ≤ 1 := by
      by_contra! hgt
      exact ((Real.one_rpow p).symm.trans_lt (Real.rpow_lt_rpow zero_le_one hgt hp₀)).not_gt hj
    exact (Real.rpow_one ‖μseq j‖).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos hle hp₁)

private lemma ennreal_tsum_rpow_le {ι : Type*} (c : ι → ℝ≥0∞) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) : (∑' j : ι, c j) ^ p ≤ ∑' j : ι, c j ^ p := by
  refine le_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp
    CompleteLattice.summable.hasSum) fun s ↦ (?_ : (∑ j ∈ s, c j) ^ p ≤ _).trans (sum_le_tsum s)
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp₀]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp₀.le hp₁).trans (add_le_add le_rfl ih)

private lemma tsum_enorm_rpow_eq_ofReal {p : ℝ} (hp₀ : 0 < p) {μseq : ℕ → ℂ}
    (hμ : Summable fun j ↦ ‖μseq j‖ ^ p) :
    (∑' j, ‖μseq j‖ₑ ^ p) = ENNReal.ofReal (∑' j, ‖μseq j‖ ^ p) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ]; refine tsum_congr fun j ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]

/-- Uniform level-`n` convergence on `VilenkinGroup m` of complex-weighted series of simple
Vilenkin `p`-atoms when `0 < p ≤ 1` and `∑' j, ‖μseq j‖ ^ p` converges. -/
theorem tendstoUniformly_sum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom
    (m : ℕ → ℕ) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ℕ → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p)
    {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) (n : ℕ) :
    TendstoUniformly (fun N x ↦ ∑ j ∈ Finset.range N, μseq j * vilenkinIntervalAvg m n (a j) x)
      (fun x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) atTop :=
  tendstoUniformly_tsum_nat
    ((summable_norm_of_rpow hp₀ hp₁ hμ).mul_right ((vilenkinModulus m n : ℝ) ^ (1 / p)))
    fun j x ↦ (norm_mul _ _).le.trans <| mul_le_mul_of_nonneg_left
      (norm_vilenkinIntervalAvg_le_of_isSimpleVilenkinAtom m hp₀ (ha j) n x) (norm_nonneg _)

/-- Every `ℓ^p`-weighted series (`0 < p ≤ 1`) of interval-average martingales of simple Vilenkin
`p`-atoms defines a Vilenkin martingale. -/
theorem martingale_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom
    (m : ℕ → ℕ) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ℕ → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p)
    {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) :
    Martingale (fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x)
      (vilenkinFiltration m) (vilenkinMeasure m) := by
  rw [martingale_vilenkinFiltration_iff]
  refine ⟨fun n _ _ hy ↦ tsum_congr fun j ↦ by rw [vilenkinIntervalAvg_eq_of_mem (a j) hy],
    fun n x ↦ ?_⟩
  have hchild : ∀ j, μseq j * vilenkinIntervalAvg m n (a j) x = (m n : ℂ)⁻¹ *
      ∑ u : ZMod (m n), μseq j * vilenkinIntervalAvg m (n + 1) (a j) (Function.update x n u) :=
    fun j ↦ by
      rw [vilenkinMartingale_eq_inv_mul_sum_update
        (martingale_vilenkinIntervalAvg m (ha j).integrable) n x,
        ← mul_assoc, mul_comm (μseq j) (m n : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
  simp_rw [hchild, tsum_mul_left]
  rw [Summable.tsum_finsetSum fun u _ ↦ summable_mul_vilenkinIntervalAvg_of_isSimpleVilenkinAtom
    m hp₀ hp₁ hμ ha (n + 1) (Function.update x n u)]

/-- Extended `H_p` quasi-norm synthesis inequality
`eVilenkinHardyNorm m p (∑' j, μ_j a_j^{(n)}) ≤ (∑' j, ‖μ_j‖ₑ ^ p) ^ (1 / p)` for `0 < p ≤ 1`. -/
theorem eVilenkinHardyNorm_tsum_vilenkinIntervalAvg_le
    (m : ℕ → ℕ) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ℕ → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p)
    {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) :
    eVilenkinHardyNorm m p (fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) ≤
      (∑' j, ‖μseq j‖ₑ ^ p) ^ (1 / p) := by
  set F : ℕ → VilenkinGroup m → ℂ := fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x
  have hmF := measurable_vilenkinMartingaleMax_of_martingale
    (martingale_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁ hμ ha)
  have hma : ∀ j, Measurable (vilenkinMartingaleMax (fun n ↦ vilenkinIntervalAvg m n (a j))) :=
    fun j ↦ measurable_vilenkinMartingaleMax_of_martingale
      (martingale_vilenkinIntervalAvg m (ha j).integrable)
  have hmax_le : ∀ x, vilenkinMartingaleMax F x ≤
      ∑' j, ‖μseq j‖ₑ * vilenkinMartingaleMax (fun n ↦ vilenkinIntervalAvg m n (a j)) x := by
    intro x; rw [vilenkinMartingaleMax_apply]; refine iSup_le fun n ↦ ?_
    have hsum := summable_mul_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁ hμ ha n x
    have h1 : ‖F n x‖ₑ ≤ ∑' j, ‖μseq j * vilenkinIntervalAvg m n (a j) x‖ₑ := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum.norm)).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum.norm]
      exact tsum_le_tsum fun _ ↦ by rw [ofReal_norm]
    refine h1.trans (tsum_le_tsum fun j ↦ ?_)
    rw [eNorm_mul]
    have := le_vilenkinMartingaleMax (fun k ↦ vilenkinIntervalAvg m k (a j)) n x; gcongr
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  rw [eVilenkinHardyNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hmF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp₀.le]; simp_rw [eNorm_eq_self]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, vilenkinMartingaleMax F x ^ p ∂(vilenkinMeasure m)
      ≤ ∫⁻ x, (∑' j, (‖μseq j‖ₑ *
          vilenkinMartingaleMax (fun n ↦ vilenkinIntervalAvg m n (a j)) x) ^ p)
          ∂(vilenkinMeasure m) :=
        lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (hmax_le x) hp₀.le).trans
          (ennreal_tsum_rpow_le _ hp₀ hp₁)
    _ = ∑' j, ∫⁻ x, (‖μseq j‖ₑ *
          vilenkinMartingaleMax (fun n ↦ vilenkinIntervalAvg m n (a j)) x) ^ p
          ∂(vilenkinMeasure m) :=
        lintegral_tsum fun j ↦ (((hma j).const_mul _).pow_const p).aemeasurable
    _ ≤ ∑' j, ‖μseq j‖ₑ ^ p := tsum_le_tsum fun j ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
        rw [lintegral_const_mul _ ((hma j).pow_const p)]
        have hb := eVilenkinHardyNorm_vilenkinIntervalAvg_le_one_of_isSimpleVilenkinAtom m hp₀
          (ha j)
        rw [eVilenkinHardyNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
          (hma j).aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le] at hb
        simp_rw [eNorm_eq_self] at hb
        have haj : ∫⁻ x, vilenkinMartingaleMax (fun n ↦ vilenkinIntervalAvg m n (a j)) x ^ p
            ∂(vilenkinMeasure m) ≤ 1 := by
          rw [← ENNReal.rpow_one (∫⁻ x, _ ∂_), ← one_div_mul_cancel hp₀.ne', ENNReal.rpow_mul]
          exact (ENNReal.rpow_le_rpow hb hp₀.le).trans_eq (ENNReal.one_rpow p)
        exact (mul_le_mul_right haj (‖μseq j‖ₑ ^ p)).trans_eq (mul_one _)

/-- Every `ℓ^p`-weighted series (`0 < p ≤ 1`) of simple Vilenkin `p`-atoms defines a martingale in
`MemVilenkinHardy m p`. -/
theorem memVilenkinHardy_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom
    (m : ℕ → ℕ) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ℕ → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p)
    {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) :
    MemVilenkinHardy m p (fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) :=
  ⟨martingale_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁ hμ ha,
    (eVilenkinHardyNorm_tsum_vilenkinIntervalAvg_le m hp₀ hp₁ hμ ha).trans_lt <| by
      rw [tsum_enorm_rpow_eq_ofReal hp₀ hμ]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩

/-- Real-valued `H_p` quasi-norm synthesis inequality
`vilenkinHardyNorm m p (∑' j, μ_j a_j^{(n)}) ≤ (∑' j, ‖μ_j‖ ^ p) ^ (1 / p)` for `0 < p ≤ 1`. -/
theorem vilenkinHardyNorm_tsum_vilenkinIntervalAvg_le
    (m : ℕ → ℕ) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {μseq : ℕ → ℂ} (hμ : Summable fun j ↦ ‖μseq j‖ ^ p)
    {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) :
    vilenkinHardyNorm m p (fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) ≤
      (∑' j, ‖μseq j‖ ^ p) ^ (1 / p) := by
  rw [vilenkinHardyNorm_def]
  have hle := eVilenkinHardyNorm_tsum_vilenkinIntervalAvg_le m hp₀ hp₁ hμ ha
  rw [tsum_enorm_rpow_eq_ofReal hp₀ hμ,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)] at hle
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-! ### 2. Predictable Look-Ahead Stopping Times and Weisz Atomic Decomposition -/

/-- The atomic decomposition constant
`vilenkinAtomicConst p B = (1 + 6 ^ p * B / (1 - 2 ^ (-p))) ^ (1 / p)` for bounded Vilenkin
martingale Hardy spaces $H_p(G_m)$ ($0 < p \le 1$, $m_k \le B$). -/
noncomputable def vilenkinAtomicConst (p : ℝ) (B : ℕ) : ℝ :=
  (1 + (6 : ℝ) ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p))) ^ (1 / p)

/-- Unfolding equation for `vilenkinAtomicConst`. -/
theorem vilenkinAtomicConst_def (p : ℝ) (B : ℕ) : vilenkinAtomicConst p B =
    (1 + (6 : ℝ) ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p))) ^ (1 / p) := rfl

/-- Positivity of `vilenkinAtomicConst p B` for `0 < p`. -/
theorem vilenkinAtomicConst_pos {p : ℝ} (hp : 0 < p) (B : ℕ) : 0 < vilenkinAtomicConst p B := by
  rw [vilenkinAtomicConst_def]
  have : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
  positivity

private abbrev VilenkinPrefix (m : ℕ → ℕ) (r : ℕ) : Type := ∀ i : Fin r, ZMod (m i.val)

private def vilenkinPrefixLiftAt (m : ℕ → ℕ) (r : ℕ) (q : VilenkinPrefix m r) : VilenkinGroup m :=
  fun i ↦ if hi : i < r then q ⟨i, hi⟩ else 0

private lemma mem_vilenkinInterval_prefixLiftAt (m : ℕ → ℕ) (r : ℕ) (x : VilenkinGroup m) :
    x ∈ vilenkinInterval m r (vilenkinPrefixLiftAt m r fun i ↦ x i.val) :=
  fun i hi ↦ by simp [vilenkinPrefixLiftAt, hi]

private lemma eq_of_vilenkinInterval_prefixLiftAt_nonempty {m : ℕ → ℕ} {r : ℕ}
    {q₁ q₂ : VilenkinPrefix m r} (hne : (vilenkinInterval m r (vilenkinPrefixLiftAt m r q₁) ∩
      vilenkinInterval m r (vilenkinPrefixLiftAt m r q₂)).Nonempty) : q₁ = q₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := hne; ext ⟨i, hi⟩
  have h1 := mem_vilenkinInterval.mp hz₁ i hi; have h2 := mem_vilenkinInterval.mp hz₂ i hi
  simp only [vilenkinPrefixLiftAt, hi, ↓reduceDIte] at h1 h2; exact h1.symm.trans h2

private lemma mem_vilenkinInterval_iff_of_mem {m : ℕ → ℕ} {r : ℕ} {z x y : VilenkinGroup m}
    (hy : y ∈ vilenkinInterval m r x) :
    y ∈ vilenkinInterval m r z ↔ x ∈ vilenkinInterval m r z :=
  ⟨fun hyz i hi ↦ (mem_vilenkinInterval.mp hy i hi).symm.trans (mem_vilenkinInterval.mp hyz i hi),
   fun hxz i hi ↦ (mem_vilenkinInterval.mp hy i hi).trans (mem_vilenkinInterval.mp hxz i hi)⟩

private def exceedsAt {m : ℕ → ℕ} (f : ℕ → VilenkinGroup m → ℂ) (k : ℤ) (r : ℕ)
    (x : VilenkinGroup m) : Prop :=
  ∃ j : ZMod (m r), (2 : ℝ) ^ k < ‖f (r + 1) (Function.update x r j)‖

private lemma exceedsAt_congr {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) {r : ℕ} {x y : VilenkinGroup m} (hy : y ∈ vilenkinInterval m r x) :
    exceedsAt f k r y ↔ exceedsAt f k r x := exists_congr fun j ↦ by
  have hmem : Function.update y r j ∈ vilenkinInterval m (r + 1) (Function.update x r j) :=
    fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hir | rfl
      · rw [Function.update_of_ne hir.ne, Function.update_of_ne hir.ne]
        exact mem_vilenkinInterval.mp hy i hir
      · rw [Function.update_self, Function.update_self]
  rw [vilenkinMartingale_eq_of_mem_vilenkinInterval hf hmem]

private noncomputable def vilenkinTau {m : ℕ → ℕ} (f : ℕ → VilenkinGroup m → ℂ) (k : ℤ)
    (x : VilenkinGroup m) : ℕ∞ := sInf {n : ℕ∞ | ∃ r : ℕ, n = r ∧ exceedsAt f k r x}

private lemma vilenkinTau_le_natCast_iff {m : ℕ → ℕ} {f : ℕ → VilenkinGroup m → ℂ}
    {k : ℤ} {r : ℕ} {x : VilenkinGroup m} :
    vilenkinTau f k x ≤ (r : ℕ∞) ↔ ∃ s ≤ r, exceedsAt f k s x := by
  refine ⟨fun hle ↦ ?_, fun ⟨s, hsr, hs⟩ ↦
    (sInf_le (s := {n : ℕ∞ | ∃ t : ℕ, n = t ∧ exceedsAt f k t x}) ⟨s, rfl, hs⟩).trans
      (Nat.cast_le.mpr hsr)⟩
  have hlt := hle.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self r))
  rw [vilenkinTau, sInf_lt_iff] at hlt; obtain ⟨_, ⟨s, rfl, hs⟩, hslt⟩ := hlt
  exact ⟨s, Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hslt), hs⟩

private lemma natCast_lt_vilenkinTau_iff {m : ℕ → ℕ} {f : ℕ → VilenkinGroup m → ℂ}
    {k : ℤ} {r : ℕ} {x : VilenkinGroup m} :
    (r : ℕ∞) < vilenkinTau f k x ↔ ∀ s ≤ r, ¬exceedsAt f k s x := by
  rw [← not_le, vilenkinTau_le_natCast_iff]; push Not; rfl

private lemma vilenkinTau_eq_natCast_iff {m : ℕ → ℕ} {f : ℕ → VilenkinGroup m → ℂ}
    {k : ℤ} {r : ℕ} {x : VilenkinGroup m} :
    vilenkinTau f k x = (r : ℕ∞) ↔ exceedsAt f k r x ∧ ∀ s < r, ¬exceedsAt f k s x := by
  refine ⟨fun heq ↦ ?_, fun ⟨hr, hlt⟩ ↦ ?_⟩
  · obtain ⟨s, hsr, hs⟩ := vilenkinTau_le_natCast_iff.mp heq.le
    have hnot : ∀ t < r, ¬exceedsAt f k t x := fun t htr ht ↦ by
      have hle_t : vilenkinTau f k x ≤ (t : ℕ∞) :=
        sInf_le (s := {n : ℕ∞ | ∃ u : ℕ, n = u ∧ exceedsAt f k u x}) ⟨t, rfl, ht⟩
      exact htr.not_ge (Nat.cast_le.mp (heq ▸ hle_t))
    obtain rfl : s = r := le_antisymm hsr (by by_contra! hlt; exact hnot s hlt hs)
    exact ⟨hs, hnot⟩
  · refine le_antisymm
      (sInf_le (s := {n : ℕ∞ | ∃ u : ℕ, n = u ∧ exceedsAt f k u x}) ⟨r, rfl, hr⟩) (le_sInf ?_)
    rintro _ ⟨s, rfl, hs⟩; exact Nat.cast_le.mpr (by by_contra! h; exact hlt s h hs)

private lemma vilenkinTau_mono {m : ℕ → ℕ} (f : ℕ → VilenkinGroup m → ℂ)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (x : VilenkinGroup m) :
    vilenkinTau f k₁ x ≤ vilenkinTau f k₂ x := by
  refine sInf_le_sInf ?_; rintro _ ⟨r, rfl, j, hj⟩
  exact ⟨r, rfl, j, (zpow_le_zpow_right₀ one_le_two hk).trans_lt hj⟩

private lemma vilenkinTau_le_congr {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) {r : ℕ} {x y : VilenkinGroup m} (hy : y ∈ vilenkinInterval m r x) :
    vilenkinTau f k y ≤ (r : ℕ∞) ↔ vilenkinTau f k x ≤ (r : ℕ∞) := by
  rw [vilenkinTau_le_natCast_iff, vilenkinTau_le_natCast_iff]
  exact exists_congr fun s ↦ and_congr_right fun hsr ↦
    exceedsAt_congr hf k (vilenkinInterval_subset_of_le hsr x hy)

private lemma vilenkinTau_eq_congr {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) {r : ℕ} {x y : VilenkinGroup m} (hy : y ∈ vilenkinInterval m r x) :
    vilenkinTau f k y = (r : ℕ∞) ↔ vilenkinTau f k x = (r : ℕ∞) := by
  rw [vilenkinTau_eq_natCast_iff, vilenkinTau_eq_natCast_iff]
  exact and_congr (exceedsAt_congr hf k hy) (forall₂_congr fun _ hsr ↦
    not_congr (exceedsAt_congr hf k (vilenkinInterval_subset_of_le hsr.le x hy)))

private noncomputable def vilenkinStopped {m : ℕ → ℕ} (f : ℕ → VilenkinGroup m → ℂ)
    (k : ℤ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  match vilenkinTau f k x with | ⊤ => f n x | (r : ℕ) => f (min n r) x

private lemma vilenkinStopped_of_lt {m : ℕ → ℕ} {f : ℕ → VilenkinGroup m → ℂ}
    {k : ℤ} {n : ℕ} {x : VilenkinGroup m} (h : (n : ℕ∞) ≤ vilenkinTau f k x) :
    vilenkinStopped f k n x = f n x := by
  rw [vilenkinStopped]; cases hτ : vilenkinTau f k x with
  | top => rfl | coe r => exact congrArg (f · x) (Nat.min_eq_left (Nat.cast_le.mp (hτ ▸ h)))

private lemma vilenkinStopped_of_eq {m : ℕ → ℕ} {f : ℕ → VilenkinGroup m → ℂ}
    {k : ℤ} {n r : ℕ} {x : VilenkinGroup m} (h : vilenkinTau f k x = (r : ℕ∞)) :
    vilenkinStopped f k n x = f (min n r) x := by simp [vilenkinStopped, h]

private lemma martingale_vilenkinStopped {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) : Martingale (vilenkinStopped f k) (vilenkinFiltration m) (vilenkinMeasure m) := by
  rw [martingale_vilenkinFiltration_iff]; refine ⟨fun n x y hy ↦ ?_, fun n x ↦ ?_⟩
  · by_cases hle : vilenkinTau f k x ≤ (n : ℕ∞)
    · obtain ⟨r, hr, hrx⟩ := ENat.le_natCast_iff.mp hle
      have hry := (vilenkinTau_eq_congr hf k (vilenkinInterval_subset_of_le hrx x hy)).mpr hr
      rw [vilenkinStopped_of_eq hr, vilenkinStopped_of_eq hry, Nat.min_eq_right hrx]
      exact vilenkinMartingale_eq_of_mem_vilenkinInterval hf
        (vilenkinInterval_subset_of_le hrx x hy)
    · rw [vilenkinStopped_of_lt (le_of_not_ge hle),
        vilenkinStopped_of_lt (le_of_not_ge (mt (vilenkinTau_le_congr hf k hy).mp hle))]
      exact vilenkinMartingale_eq_of_mem_vilenkinInterval hf hy
  · by_cases hle : vilenkinTau f k x ≤ (n : ℕ∞)
    · obtain ⟨r, hr, hrx⟩ := ENat.le_natCast_iff.mp hle
      have hterm : ∀ j : ZMod (m n),
          vilenkinStopped f k (n + 1) (Function.update x n j) = f r x := fun j ↦ by
        have hupd : Function.update x n j ∈ vilenkinInterval m n x := fun i hi ↦ by simp [hi.ne]
        have hmem := vilenkinInterval_subset_of_le hrx x hupd
        rw [vilenkinStopped_of_eq ((vilenkinTau_eq_congr hf k hmem).mpr hr),
          Nat.min_eq_right (hrx.trans (Nat.le_succ n))]
        exact vilenkinMartingale_eq_of_mem_vilenkinInterval hf hmem
      rw [vilenkinStopped_of_eq hr, Nat.min_eq_right hrx]; simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (m n)) : (m n : ℂ) ≠ 0), one_mul]
    · have hgt : (n : ℕ∞) < vilenkinTau f k x := lt_of_not_ge hle
      have hterm : ∀ j : ZMod (m n), vilenkinStopped f k (n + 1) (Function.update x n j) =
          f (n + 1) (Function.update x n j) := fun j ↦ by
        apply vilenkinStopped_of_lt
        rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top n)]
        exact lt_of_not_ge (mt (vilenkinTau_le_congr hf k (fun i hi ↦ by simp [hi.ne])).mp hle)
      rw [vilenkinStopped_of_lt hgt.le]; simp_rw [hterm]
      exact vilenkinMartingale_eq_inv_mul_sum_update hf n x

private lemma norm_vilenkinStopped_le {m : ℕ → ℕ}
    {f : ℕ → VilenkinGroup m → ℂ} (hf0 : f 0 = 0) (k : ℤ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinStopped f k n x‖ ≤ (2 : ℝ) ^ k := by
  have hstep : ∀ s : ℕ, (s : ℕ∞) ≤ vilenkinTau f k x → ‖f s x‖ ≤ (2 : ℝ) ^ k := by
    rintro (_ | s) hs
    · rw [hf0, Pi.zero_apply, norm_zero]; positivity
    · have hlt := (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)).trans_le hs
      have hnot := (natCast_lt_vilenkinTau_iff.mp hlt) s le_rfl
      rw [exceedsAt, not_exists] at hnot
      have hx := le_of_not_gt (hnot (x s)); rwa [Function.update_eq_self] at hx
  rw [vilenkinStopped]; cases hτ : vilenkinTau f k x with
  | top => exact hstep n (hτ ▸ le_top)
  | coe r => exact hstep (min n r) (hτ ▸ Nat.cast_le.mpr (Nat.min_le_right n r))

private lemma ennreal_dyadic_sum_le_rpow {p : ℝ} (hp₀ : 0 < p) (y : ℝ≥0∞) :
    ENNReal.ofReal (1 - (2 : ℝ) ^ (-p)) *
      (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        if ENNReal.ofReal ((2 : ℝ) ^ k) < y then 1 else 0) ≤ y ^ p := by
  have hsub : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp₀))
  rcases eq_or_ne y ∞ with rfl | hy_top
  · rw [ENNReal.top_rpow_of_pos hp₀]; exact le_top
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [hp₀]
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hy_top
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top
  let u : ℤ → ℝ := fun k ↦ min (((2 : ℝ) ^ k) ^ p) (y.toReal ^ p)
  let g : ℤ → ℝ := fun k ↦
    (1 - (2 : ℝ) ^ (-p)) * if (2 : ℝ) ^ k < y.toReal then ((2 : ℝ) ^ k) ^ p else 0
  have hu_mono : Monotone u := fun _ _ hab ↦ min_le_min_right _
    (Real.rpow_le_rpow (by positivity) (zpow_le_zpow_right₀ one_le_two hab) hp₀.le)
  have hg_le : ∀ k : ℤ, g k ≤ u k - u (k - 1) := fun k ↦ by
    dsimp only [g, u]; split_ifs with hlt
    · have hk1 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [min_eq_left (Real.rpow_le_rpow (by positivity) hlt.le hp₀.le),
        min_eq_left (Real.rpow_le_rpow (by positivity) (hk1.trans hlt.le) hp₀.le),
        sub_eq_add_neg k 1, zpow_add₀ two_ne_zero, zpow_neg_one,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
      exact le_of_eq (by ring)
    · rw [mul_zero, sub_nonneg]; exact hu_mono (by omega)
  rw [← ENNReal.tsum_mul_left, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  have hterm : ∀ k : ℤ, ENNReal.ofReal (1 - (2 : ℝ) ^ (-p)) *
      (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * if ENNReal.ofReal ((2 : ℝ) ^ k) < y then 1 else 0) =
      ENNReal.ofReal (g k) := fun k ↦ by
    have hiff : ENNReal.ofReal ((2 : ℝ) ^ k) < y ↔ (2 : ℝ) ^ k < y.toReal := by
      conv_rhs => rw [← ENNReal.ofReal_lt_ofReal_iff hy_pos, hy_eq]
    dsimp only [g]; by_cases hk : (2 : ℝ) ^ k < y.toReal
    · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, mul_one, ENNReal.ofReal_mul hsub.le]
    · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk, mul_zero, mul_zero, mul_zero,
        ENNReal.ofReal_zero]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nn k]
  rw [← hy_eq, ENNReal.ofReal_rpow_of_pos hy_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  let N : ℕ := s.sup Int.natAbs + 1
  have hsub_s : s ⊆ (Finset.range (2 * N)).image (fun m : ℕ ↦ -(N : ℤ) + m + 1) := fun k hk ↦ by
    have : k.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hk
    exact Finset.mem_image.mpr ⟨(k + N - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun k _ _ ↦ hg_nn k).trans ?_
  rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
  refine (Finset.sum_le_sum fun m _ ↦ hg_le _).trans ?_
  have hcongr : ∑ m ∈ Finset.range (2 * N), (u (-(N : ℤ) + m + 1) - u (-(N : ℤ) + m + 1 - 1)) =
      u (-(N : ℤ) + (2 * N : ℕ)) - u (-(N : ℤ) + (0 : ℕ)) :=
    (Finset.sum_congr rfl fun m _ ↦ by
      rw [add_sub_cancel_right,
        show -(N : ℤ) + (m : ℤ) + 1 = -(N : ℤ) + ((m + 1 : ℕ) : ℤ) by omega]).trans
      (Finset.sum_range_sub (fun m : ℕ ↦ u (-(N : ℤ) + m)) (2 * N))
  have hu_nn : 0 ≤ u (-(N : ℤ) + (0 : ℕ)) := le_min (by positivity) (by positivity)
  linarith [min_le_right (((2 : ℝ) ^ (-(N : ℤ) + (2 * N : ℕ))) ^ p) (y.toReal ^ p)]

private lemma dyadic_measure_tsum_le {m : ℕ → ℕ} {p : ℝ} (hp₀ : 0 < p)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
      vilenkinMeasure m {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x}) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * vilenkinHardyNorm m p f ^ p) := by
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp₀))
  have hmf := measurable_vilenkinMartingaleMax_of_martingale hf.1
  have hlint : ∀ k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
      vilenkinMeasure m {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x} =
      ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        (if ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x then 1 else 0)
        ∂(vilenkinMeasure m) := fun k ↦ by
    have hind : (fun x ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          if ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x then 1 else 0) =
        {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x}.indicator
          (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) := by
      ext x; by_cases hx : ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x
      · rw [ite_eq_left hx, mul_one, Set.indicator_of_mem hx]
      · rw [ite_eq_right hx, mul_zero, Set.indicator_of_notMem hx]
    rw [hind, lintegral_indicator_const (measurableSet_lt measurable_const hmf)]
  have hmul_le : ENNReal.ofReal (1 - (2 : ℝ) ^ (-p)) *
      (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        vilenkinMeasure m {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x}) ≤
      ENNReal.ofReal (vilenkinHardyNorm m p f ^ p) := by
    simp_rw [hlint]
    rw [← lintegral_tsum fun k ↦ ((Measurable.ite (measurableSet_lt measurable_const hmf)
      measurable_const measurable_const).const_mul _).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun x ↦ ennreal_dyadic_sum_le_rpow hp₀ _).trans_eq ?_
    have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
    rw [← ENNReal.ofReal_rpow_of_nonneg (vilenkinHardyNorm_nonneg m p f) hp₀.le,
      hf.ofReal_vilenkinHardyNorm, eVilenkinHardyNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hmf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₀.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne',
      ENNReal.rpow_one]; simp_rw [eNorm_eq_self]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hsub_pos, mul_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hsub_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hmul_le

private lemma uniformIntegrable_of_norm_le {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {g : ℕ → VilenkinGroup m → ℝ} (hg : ∀ n, AEStronglyMeasurable (g n) (vilenkinMeasure m))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n x, ‖g n x‖ ≤ M) :
    UniformIntegrable g 1 (vilenkinMeasure m) := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hg fun _ _ ↦ ?_
  let C : ℝ≥0 := ⟨M + 1, by linarith⟩; refine ⟨C, fun n ↦ ?_⟩
  have hempty : {x : VilenkinGroup m | C ≤ ‖g n x‖₊}.indicator (g n) = 0 := by
    ext x; refine Set.indicator_of_notMem (fun hx ↦ ?_) _
    have : M + 1 ≤ ‖g n x‖ := by exact_mod_cast hx
    linarith [hbdd n x]
  rw [hempty, eLpNorm_zero]; exact zero_le

private lemma martingale_comp_clm {m : ℕ → ℕ} {g : ℕ → VilenkinGroup m → ℂ}
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (L : ℂ →L[ℝ] ℝ) :
    Martingale (fun n ↦ L ∘ g n) (vilenkinFiltration m) (vilenkinMeasure m) :=
  ⟨fun n ↦ L.continuous.comp_stronglyMeasurable (hg.stronglyMeasurable n), fun {_ j} hij ↦
    (L.comp_condExp_comm (hg.integrable j)).symm.trans
      ((hg.condExp_ae_eq hij).mono fun _ hx ↦ congrArg L hx)⟩

private lemma exists_measurable_limit_of_bounded_vilenkinMartingale {m : ℕ → ℕ}
    [∀ i, NeZero (m i)] {g : ℕ → VilenkinGroup m → ℂ}
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m))
    {I : Set (VilenkinGroup m)} (hI : MeasurableSet I) (hsupp : ∀ n, ∀ x ∉ I, g n x = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n x, ‖g n x‖ ≤ M) :
    ∃ g_inf : VilenkinGroup m → ℂ, Measurable g_inf ∧ (∀ x ∉ I, g_inf x = 0) ∧
      (∀ x, ‖g_inf x‖ ≤ M) ∧ ((∀ n y, (g n y).im = 0) → ∀ x, (g_inf x).im = 0) ∧
      (∀ n x, vilenkinIntervalAvg m n g_inf x = g n x) := by
  classical
  let gRe : ℕ → VilenkinGroup m → ℝ := fun n ↦ Complex.reCLM ∘ g n
  let gIm : ℕ → VilenkinGroup m → ℝ := fun n ↦ Complex.imCLM ∘ g n
  have hmRe := martingale_comp_clm hg Complex.reCLM
  have hmIm := martingale_comp_clm hg Complex.imCLM
  have huiRe := uniformIntegrable_of_norm_le
    (fun n ↦ ((hmRe.stronglyMeasurable n).mono ((vilenkinFiltration m).le n)).aestronglyMeasurable)
    hM fun n x ↦ (Complex.abs_re_le_norm (g n x)).trans (hbdd n x)
  have huiIm := uniformIntegrable_of_norm_le
    (fun n ↦ ((hmIm.stronglyMeasurable n).mono ((vilenkinFiltration m).le n)).aestronglyMeasurable)
    hM fun n x ↦ (Complex.abs_im_le_norm (g n x)).trans (hbdd n x)
  let lRe : VilenkinGroup m → ℝ := (vilenkinFiltration m).limitProcess gRe (vilenkinMeasure m)
  let lIm : VilenkinGroup m → ℝ := if ∀ n y, (g n y).im = 0 then 0
    else (vilenkinFiltration m).limitProcess gIm (vilenkinMeasure m)
  have hlRe_meas : Measurable lRe := Filtration.stronglyMeasurable_limit_process'.measurable
  have hlIm_meas : Measurable lIm := by
    dsimp only [lIm]; split_ifs
    · exact measurable_const
    · exact Filtration.stronglyMeasurable_limit_process'.measurable
  have htRe := hmRe.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable huiRe
  have htIm : ∀ᵐ x ∂(vilenkinMeasure m), Tendsto (fun n ↦ gIm n x) atTop (𝓝 (lIm x)) := by
    dsimp only [lIm]; split_ifs with hre
    · exact ae_of_all _ fun x ↦ by simp [gIm, hre]
    · exact hmIm.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable huiIm
  have hceRe : ∀ n, gRe n =ᵐ[vilenkinMeasure m]
      (vilenkinMeasure m)[lRe | vilenkinFiltration m n] := hmRe.ae_eq_condExp_limitProcess huiRe
  have hceIm : ∀ n, gIm n =ᵐ[vilenkinMeasure m]
      (vilenkinMeasure m)[lIm | vilenkinFiltration m n] := fun n ↦ by
    dsimp only [lIm]; split_ifs with hre
    · rw [condExp_zero]; exact ae_of_all _ fun x ↦ hre n x
    · exact hmIm.ae_eq_condExp_limitProcess huiIm n
  let raw : VilenkinGroup m → ℂ := fun x ↦ ⟨lRe x, lIm x⟩
  have hraw_eq : raw = fun x ↦ (lRe x : ℂ) + (lIm x : ℂ) * Complex.I :=
    funext fun x ↦ (Complex.re_add_im ⟨lRe x, lIm x⟩).symm
  have hraw_meas : Measurable raw := by
    rw [hraw_eq]; exact (Complex.continuous_ofReal.measurable.comp hlRe_meas).add
      ((Complex.continuous_ofReal.measurable.comp hlIm_meas).mul measurable_const)
  let S : Set (VilenkinGroup m) := I ∩ {x | ‖raw x‖ ≤ M}
  let g_inf : VilenkinGroup m → ℂ := S.indicator raw
  have hg_inf_meas : Measurable g_inf := hraw_meas.indicator
    (hI.inter (measurableSet_Iic.preimage (continuous_norm.measurable.comp hraw_meas)))
  have hg_inf_bdd : ∀ x, ‖g_inf x‖ ≤ M := fun x ↦ by
    dsimp only [g_inf]; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hx.2
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM
  have hae_raw : g_inf =ᵐ[vilenkinMeasure m] raw := by
    filter_upwards [htRe, htIm] with x hxRe hxIm
    have htg : Tendsto (fun n ↦ g n x) atTop (𝓝 (raw x)) := by
      rw [show (fun n ↦ g n x) = fun n ↦ (gRe n x : ℂ) + (gIm n x : ℂ) * Complex.I from
        funext fun n ↦ (Complex.re_add_im (g n x)).symm, hraw_eq]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hxRe).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hxIm).mul tendsto_const_nhds)
    have hnorm_le := le_of_tendsto' ((continuous_norm.tendsto _).comp htg) fun n ↦ hbdd n x
    dsimp only [g_inf]; by_cases hxI : x ∈ I
    · exact Set.indicator_of_mem (s := S) ⟨hxI, hnorm_le⟩ raw
    · rw [Set.indicator_of_notMem (s := S) (fun h ↦ hxI h.1)]
      have h0 : Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
        simp_rw [hsupp _ x hxI]; exact tendsto_const_nhds
      exact (tendsto_nhds_unique htg h0).symm
  have hg_inf_int : Integrable g_inf (vilenkinMeasure m) :=
    Integrable.of_bound hg_inf_meas.aestronglyMeasurable M (ae_of_all _ hg_inf_bdd)
  have hraw_int : Integrable raw (vilenkinMeasure m) := hg_inf_int.congr hae_raw
  have hlRe_int := Complex.reCLM.integrable_comp hraw_int
  have hlIm_int := Complex.imCLM.integrable_comp hraw_int
  refine ⟨g_inf, hg_inf_meas, fun _ hx ↦ Set.indicator_of_notMem (s := S) (fun h ↦ hx h.1) raw,
    hg_inf_bdd, fun hre x ↦ ?_, fun n x ↦ ?_⟩
  · dsimp only [g_inf]; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; dsimp only [raw, lIm]; rw [ite_eq_left hre]; rfl
    · rw [Set.indicator_of_notMem hx]; rfl
  · let L₁ : ℝ →L[ℝ] ℂ := Complex.ofRealCLM; let L₂ : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    have hraw_clm : raw = (L₁ ∘ lRe) + (L₂ ∘ lIm) := by ext y; simp [raw, L₁, L₂, Complex.ext_iff]
    have hae_n : vilenkinIntervalAvg m n g_inf =ᵐ[vilenkinMeasure m] g n := by
      have h1 := (condExp_vilenkinFiltration_ae_eq m n hg_inf_int).symm
      have h2 : (vilenkinMeasure m)[g_inf | vilenkinFiltration m n] =ᵐ[vilenkinMeasure m]
          (vilenkinMeasure m)[raw | vilenkinFiltration m n] := condExp_congr_ae hae_raw
      have h3 : (vilenkinMeasure m)[raw | vilenkinFiltration m n] =ᵐ[vilenkinMeasure m]
          (L₁ ∘ (vilenkinMeasure m)[lRe | vilenkinFiltration m n]) +
          (L₂ ∘ (vilenkinMeasure m)[lIm | vilenkinFiltration m n]) := by
        rw [hraw_clm]
        exact (condExp_add (L₁.integrable_comp hlRe_int) (L₂.integrable_comp hlIm_int) _).trans
          ((L₁.comp_condExp_comm hlRe_int).symm.add (L₂.comp_condExp_comm hlIm_int).symm)
      refine (h1.trans (h2.trans h3)).trans ?_
      filter_upwards [hceRe n, hceIm n] with y hyRe hyIm
      simp only [Pi.add_apply, Function.comp_apply, ← hyRe, ← hyIm]
      simp [gRe, gIm, L₁, L₂, Complex.ext_iff]
    exact congrFun (eq_of_ae_eq_of_stronglyMeasurable_vilenkinMeasurableSpace m n
      (stronglyMeasurable_vilenkinIntervalAvg m n g_inf) (hg.stronglyMeasurable n) hae_n) x

private lemma isMeanZeroVilenkinAtom_zero (m : ℕ → ℕ) (p : ℝ) : IsMeanZeroVilenkinAtom m p 0 :=
  ⟨measurable_const, 0, 0, fun _ _ ↦ rfl, by simp, fun _ ↦ by simp⟩

private abbrev ActiveIndex (m : ℕ → ℕ) : Type := ℤ × Σ r : ℕ, VilenkinPrefix m r

private lemma isActiveCell_disjoint {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) {c₁ c₂ : Σ r : ℕ, VilenkinPrefix m r} (hne : c₁ ≠ c₂)
    (hc₁ : vilenkinTau f k (vilenkinPrefixLiftAt m c₁.1 c₁.2) = (c₁.1 : ℕ∞))
    (hc₂ : vilenkinTau f k (vilenkinPrefixLiftAt m c₂.1 c₂.2) = (c₂.1 : ℕ∞)) :
    Disjoint (vilenkinInterval m c₁.1 (vilenkinPrefixLiftAt m c₁.1 c₁.2))
      (vilenkinInterval m c₂.1 (vilenkinPrefixLiftAt m c₂.1 c₂.2)) := by
  rw [Set.disjoint_iff_inter_eq_empty]; by_contra! hnonempty; obtain ⟨z, hz₁, hz₂⟩ := hnonempty
  have hr : c₁.1 = c₂.1 := Nat.cast_injective
    (((vilenkinTau_eq_congr hf k hz₁).mpr hc₁).symm.trans ((vilenkinTau_eq_congr hf k hz₂).mpr hc₂))
  rcases c₁ with ⟨r₁, q₁⟩; rcases c₂ with ⟨r₂, q₂⟩; dsimp only at hr; subst hr
  exact hne (congrArg (Sigma.mk r₁) (eq_of_vilenkinInterval_prefixLiftAt_nonempty ⟨z, hz₁, hz₂⟩))

private lemma martingale_indicator_stopped_diff {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (k : ℤ) {r : ℕ} {q : VilenkinPrefix m r}
    (hc : vilenkinTau f k (vilenkinPrefixLiftAt m r q) = (r : ℕ∞)) :
    let I := vilenkinInterval m r (vilenkinPrefixLiftAt m r q)
    Martingale (fun n x ↦ I.indicator (fun y ↦ vilenkinStopped f (k + 1) n y -
      vilenkinStopped f k n y) x) (vilenkinFiltration m) (vilenkinMeasure m) := by
  intro I; set d : ℕ → VilenkinGroup m → ℂ :=
    fun n y ↦ vilenkinStopped f (k + 1) n y - vilenkinStopped f k n y
  have hd := (martingale_vilenkinStopped hf (k + 1)).sub (martingale_vilenkinStopped hf k)
  have hind_zero : ∀ n ≤ r, ∀ x, I.indicator (d n) x = 0 := fun n hnr x ↦ by
    by_cases hxI : x ∈ I
    · rw [Set.indicator_of_mem hxI]; dsimp only [d]
      have hle_k : (n : ℕ∞) ≤ vilenkinTau f k x :=
        ((vilenkinTau_eq_congr hf k hxI).mpr hc) ▸ Nat.cast_le.mpr hnr
      rw [vilenkinStopped_of_lt (hle_k.trans (vilenkinTau_mono f (by omega) x)),
        vilenkinStopped_of_lt hle_k, sub_self]
    · exact Set.indicator_of_notMem hxI _
  rw [martingale_vilenkinFiltration_iff]; refine ⟨fun n x y hy ↦ ?_, fun n x ↦ ?_⟩
  · rcases le_or_gt n r with hnr | hrn
    · rw [hind_zero n hnr y, hind_zero n hnr x]
    · have hiff := mem_vilenkinInterval_iff_of_mem (z := vilenkinPrefixLiftAt m r q)
        (vilenkinInterval_subset_of_le hrn.le x hy)
      by_cases hxI : x ∈ I
      · rw [Set.indicator_of_mem (hiff.mpr hxI), Set.indicator_of_mem hxI]
        exact vilenkinMartingale_eq_of_mem_vilenkinInterval hd hy
      · rw [Set.indicator_of_notMem (mt hiff.mp hxI), Set.indicator_of_notMem hxI]
  · change I.indicator (d n) x = (m n : ℂ)⁻¹ *
      ∑ j : ZMod (m n), I.indicator (d (n + 1)) (Function.update x n j)
    rcases lt_or_ge n r with hnr | hrn
    · rw [hind_zero n hnr.le x]
      have hj0 : ∀ j : ZMod (m n), I.indicator (d (n + 1)) (Function.update x n j) = 0 :=
        fun _ ↦ hind_zero (n + 1) hnr _
      simp_rw [hj0]; simp
    · have hmem_upd : ∀ j : ZMod (m n), Function.update x n j ∈ I ↔ x ∈ I := fun j ↦
        mem_vilenkinInterval_iff_of_mem
          (vilenkinInterval_subset_of_le hrn x fun i hi ↦ by simp [hi.ne])
      by_cases hxI : x ∈ I
      · rw [Set.indicator_of_mem hxI]
        have hterm : ∀ j : ZMod (m n),
            I.indicator (d (n + 1)) (Function.update x n j) = d (n + 1) (Function.update x n j) :=
          fun j ↦ Set.indicator_of_mem ((hmem_upd j).mpr hxI) _
        simp_rw [hterm]; exact vilenkinMartingale_eq_inv_mul_sum_update hd n x
      · rw [Set.indicator_of_notMem hxI]
        have hterm : ∀ j : ZMod (m n), I.indicator (d (n + 1)) (Function.update x n j) = 0 :=
          fun j ↦ Set.indicator_of_notMem (mt (hmem_upd j).mp hxI) _
        simp_rw [hterm]; simp

private lemma exists_activeCell_atom {m : ℕ → ℕ} [∀ i, NeZero (m i)] {p : ℝ}
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hf0 : f 0 = 0) (k : ℤ) {r : ℕ} {q : VilenkinPrefix m r}
    (hc : vilenkinTau f k (vilenkinPrefixLiftAt m r q) = (r : ℕ∞)) :
    let lam : ℝ := 3 * (2 : ℝ) ^ k * ((vilenkinModulus m r : ℝ)⁻¹) ^ (1 / p)
    ∃ a_idx : VilenkinGroup m → ℂ, IsMeanZeroVilenkinAtom m p a_idx ∧
      ((∀ n y, (f n y).im = 0) → ∀ x, (a_idx x).im = 0) ∧
      ∀ n x, (lam : ℂ) * vilenkinIntervalAvg m n a_idx x =
        (vilenkinInterval m r (vilenkinPrefixLiftAt m r q)).indicator
          (fun y ↦ vilenkinStopped f (k + 1) n y - vilenkinStopped f k n y) x := by
  intro lam; set I := vilenkinInterval m r (vilenkinPrefixLiftAt m r q)
  set g : ℕ → VilenkinGroup m → ℂ := fun n x ↦
    I.indicator (fun y ↦ vilenkinStopped f (k + 1) n y - vilenkinStopped f k n y) x
  have hg_bdd : ∀ n x, ‖g n x‖ ≤ 3 * (2 : ℝ) ^ k := fun n x ↦ by
    dsimp only [g]; by_cases hxI : x ∈ I
    · rw [Set.indicator_of_mem hxI]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_vilenkinStopped_le hf0 (k + 1) n x)
        (norm_vilenkinStopped_le hf0 k n x))).trans_eq (by rw [zpow_add_one₀ two_ne_zero]; ring)
    · rw [Set.indicator_of_notMem hxI, norm_zero]; positivity
  obtain ⟨g_inf, hg_meas, hg_supp, hg_norm, hg_im, hg_avg⟩ :=
    exists_measurable_limit_of_bounded_vilenkinMartingale
      (martingale_indicator_stopped_diff hf k hc) (measurableSet_vilenkinInterval m r _)
      (fun _ _ hx ↦ Set.indicator_of_notMem hx _) (by positivity) hg_bdd
  have hMr_pos : 0 < (vilenkinModulus m r : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m r)
  have hlam_pos : 0 < lam := by positivity
  let a_idx : VilenkinGroup m → ℂ := fun x ↦ ((lam⁻¹ : ℝ) : ℂ) * g_inf x
  refine ⟨a_idx, ⟨hg_meas.const_mul _, r, vilenkinPrefixLiftAt m r q,
    fun x hx ↦ by dsimp only [a_idx]; rw [hg_supp x hx, mul_zero], ?_, fun x ↦ ?_⟩,
    fun hre x ↦ ?_, fun n x ↦ ?_⟩
  · have hg0 : g 0 = 0 := by
      ext y; simp only [g, Pi.zero_apply]; by_cases hyI : y ∈ I
      · rw [Set.indicator_of_mem hyI, vilenkinStopped_of_lt zero_le,
          vilenkinStopped_of_lt zero_le, sub_self]
      · exact Set.indicator_of_notMem hyI _
    have hint_g : ∫ x in I, g_inf x ∂(vilenkinMeasure m) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp]
      have havg0 := hg_avg 0 0; rw [vilenkinIntervalAvg_zero] at havg0
      exact havg0.trans (congrFun hg0 0)
    dsimp only [a_idx]; rw [integral_const_mul, hint_g, mul_zero]
  · dsimp only [a_idx]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    refine (mul_le_mul_of_nonneg_left (hg_norm x) (inv_nonneg.mpr hlam_pos.le)).trans_eq ?_
    dsimp only [lam]; rw [Real.inv_rpow hMr_pos.le, mul_inv_rev, inv_inv]
    have h3pos : (3 * (2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h3pos]
  · have hg_re : ∀ n y, (g n y).im = 0 := fun n y ↦ by
      dsimp only [g]; by_cases hyI : y ∈ I
      · rw [Set.indicator_of_mem hyI, Complex.sub_im]
        have hst : ∀ j : ℤ, (vilenkinStopped f j n y).im = 0 := fun j ↦ by
          rw [vilenkinStopped]; cases vilenkinTau f j y <;> exact hre _ y
        rw [hst, hst, sub_self]
      · rw [Set.indicator_of_notMem hyI]; rfl
    dsimp only [a_idx]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hg_im hg_re x,
      mul_zero, zero_mul, add_zero]
  · have hsmul : a_idx = ((lam⁻¹ : ℝ) : ℂ) • g_inf := rfl
    rw [hsmul, vilenkinIntervalAvg_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_mul, hg_avg]

private lemma tsum_activeCell_measure_le {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k)
    (hB : ∀ k, m k ≤ B) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (k : ℤ) :
    (∑' c : Σ r : ℕ, VilenkinPrefix m r,
      if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
      then vilenkinMeasure m (vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2)) else 0) ≤
    (B : ℝ≥0∞) * vilenkinMeasure m
      {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x} := by
  classical
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  have : Countable (Σ r : ℕ, VilenkinPrefix m r) := by infer_instance
  let E : Set (VilenkinGroup m) := {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x}
  let J : (Σ r : ℕ, VilenkinPrefix m r) → Set (VilenkinGroup m) := fun c ↦
    if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
    then vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2) ∩ E else ∅
  have hJ_meas : ∀ c, MeasurableSet (J c) := fun c ↦ by
    dsimp only [J]; split_ifs
    · exact (measurableSet_vilenkinInterval m c.1 _).inter
        (measurableSet_lt measurable_const (measurable_vilenkinMartingaleMax_of_martingale hf))
    · exact MeasurableSet.empty
  have hJ_disj : Pairwise (Disjoint on J) := fun c₁ c₂ hne ↦ by
    dsimp only [J, Function.onFun]; split_ifs with h1 h2
    · exact (isActiveCell_disjoint hf k hne h1 h2).mono inter_subset_left inter_subset_left
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hcell_bound : ∀ c : Σ r : ℕ, VilenkinPrefix m r,
      (if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
       then vilenkinMeasure m (vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2))
       else 0) ≤ (B : ℝ≥0∞) * vilenkinMeasure m (J c) := fun c ↦ by
    dsimp only [J]; split_ifs with hc
    · obtain ⟨⟨j, hj⟩, _⟩ := vilenkinTau_eq_natCast_iff.mp hc
      set z := vilenkinPrefixLiftAt m c.1 c.2
      set child := vilenkinInterval m (c.1 + 1) (Function.update z c.1 j)
      have hchild_sub : child ⊆ vilenkinInterval m c.1 z ∩ E := fun y hy ↦ by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have hyi := mem_vilenkinInterval.mp hy i (Nat.lt_succ_of_lt hi)
          rwa [Function.update_of_ne hi.ne] at hyi
        · dsimp only [E]; rw [Set.mem_ofPred_eq]
          have hlt : ENNReal.ofReal ((2 : ℝ) ^ k) < ‖f (c.1 + 1) y‖ₑ := by
            rw [vilenkinMartingale_eq_of_mem_vilenkinInterval hf hy, ← ofReal_norm]
            exact (ENNReal.ofReal_lt_ofReal_iff
              ((by positivity : (0 : ℝ) < (2 : ℝ) ^ k).trans hj)).mpr hj
          exact hlt.trans_le (le_vilenkinMartingaleMax f (c.1 + 1) y)
      calc vilenkinMeasure m (vilenkinInterval m c.1 z)
          = (m c.1 : ℝ≥0∞) * (vilenkinModulus m (c.1 + 1) : ℝ≥0∞)⁻¹ := by
            rw [vilenkinMeasure_vilenkinInterval, vilenkinModulus_succ, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
                (Or.inl (ENNReal.natCast_ne_top _)),
              ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne _))
                (ENNReal.natCast_ne_top _), one_mul]
        _ ≤ (B : ℝ≥0∞) * vilenkinMeasure m child := by
            rw [vilenkinMeasure_vilenkinInterval]; gcongr; exact Nat.cast_le.mpr (hB c.1)
        _ ≤ (B : ℝ≥0∞) * vilenkinMeasure m (vilenkinInterval m c.1 z ∩ E) := by gcongr
    · simp
  calc (∑' c, if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
          then vilenkinMeasure m (vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2)) else 0)
      ≤ ∑' c, (B : ℝ≥0∞) * vilenkinMeasure m (J c) := tsum_le_tsum hcell_bound
    _ = (B : ℝ≥0∞) * vilenkinMeasure m (⋃ c, J c) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hJ_disj hJ_meas]
    _ ≤ (B : ℝ≥0∞) * vilenkinMeasure m E := by
        gcongr; refine iUnion_subset fun c ↦ ?_
        dsimp only [J]; split_ifs
        · exact inter_subset_right
        · exact empty_subset _

private lemma tsum_int_telescoping {s : ℤ → ℂ} {c : ℂ} {K : ℕ}
    (hK_eq : s (K : ℤ) = c) (hK_zero : ∀ k : ℤ, (K : ℤ) ≤ k → s (k + 1) - s k = 0)
    (hbdd : ∀ k : ℤ, ‖s k‖ ≤ (2 : ℝ) ^ k) : (∑' k : ℤ, (s (k + 1) - s k)) = c := by
  have hsum_pos : Summable (fun u : ℕ ↦ s ((u : ℤ) + 1) - s (u : ℤ)) :=
    summable_of_ne_finset_zero (s := Finset.range K) fun u hu ↦
      hK_zero (u : ℤ) (Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hu)))
  have hsum_neg : Summable (fun u : ℕ ↦ s (-((u : ℤ) + 1) + 1) - s (-((u : ℤ) + 1))) := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left (3 / 2)) fun u ↦ ?_
    rw [show -((u : ℤ) + 1) + 1 = -(u : ℤ) by omega, show -((u : ℤ) + 1) = -(u : ℤ) - 1 by omega]
    refine ((norm_sub_le _ _).trans (add_le_add (hbdd _) (hbdd _))).trans_eq ?_
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow,
      zpow_neg_one]; ring
  rw [tsum_of_nat_of_neg_add_one hsum_pos hsum_neg]
  have hpos_eval : (∑' u : ℕ, (s ((u : ℤ) + 1) - s (u : ℤ))) = c - s 0 := by
    rw [tsum_eq_sum (s := Finset.range K) fun u hu ↦
      hK_zero (u : ℤ) (Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hu)))]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      ((Finset.sum_range_sub (fun u : ℕ ↦ s (u : ℤ)) K).trans ?_)
    · rw [Nat.cast_add, Nat.cast_one]
    · rw [hK_eq, Int.natCast_zero]
  have hneg_eval : (∑' u : ℕ, (s (-((u : ℤ) + 1) + 1) - s (-((u : ℤ) + 1)))) = s 0 := by
    have htend_zero : Tendsto (fun M : ℕ ↦ s (-(M : ℤ))) atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      refine squeeze_zero_norm (fun M ↦ (hbdd (-(M : ℤ))).trans_eq ?_) hpow0
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    refine ((hasSum_iff_tendsto_nat_of_summable_norm hsum_neg.norm).mpr ?_).tsum_eq
    have htel : ∀ M : ℕ, ∑ u ∈ Finset.range M, (s (-((u : ℤ) + 1) + 1) - s (-((u : ℤ) + 1))) =
        s 0 - s (-(M : ℤ)) := fun M ↦
      (Finset.sum_congr rfl fun u _ ↦ by
        rw [show -((u : ℤ) + 1) + 1 = -(u : ℤ) by omega,
          show -((u : ℤ) + 1) = -((u + 1 : ℕ) : ℤ) by omega]).trans
        (Finset.sum_range_sub' (fun u : ℕ ↦ s (-(u : ℤ))) M)
    simp_rw [htel]; conv_rhs => rw [← sub_zero (s 0)]
    exact tendsto_const_nhds.sub htend_zero
  rw [hpos_eval, hneg_eval, sub_add_cancel]

private lemma tsum_stopped_diff_eq {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hf0 : f 0 = 0) (n : ℕ) (x : VilenkinGroup m) :
    (∑' k : ℤ, (vilenkinStopped f (k + 1) n x - vilenkinStopped f k n x)) = f n x := by
  choose C_step hC_step using fun s : Fin (n + 1) ↦ vilenkinMartingale_exists_norm_le hf (s.val + 1)
  let M_max : ℝ := (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty C_step
  obtain ⟨K, hK⟩ := exists_nat_gt M_max
  have hgt_at : ∀ k : ℤ, (K : ℤ) ≤ k → (n : ℕ∞) < vilenkinTau f k x := fun k hk ↦ by
    rw [natCast_lt_vilenkinTau_iff]; intro s hsn ⟨j, hj⟩
    have hs_fin : s < n + 1 := Nat.lt_succ_of_le hsn
    have hnorm_le : ‖f (s + 1) (Function.update x s j)‖ ≤ M_max :=
      ((hC_step ⟨s, hs_fin⟩).2 _).trans (Finset.le_sup' C_step (Finset.mem_univ ⟨s, hs_fin⟩))
    have hpow_ge : M_max < (2 : ℝ) ^ k := calc
      M_max < (K : ℝ) := hK
      _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      _ = (2 : ℝ) ^ (K : ℤ) := by rw [zpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
    linarith
  exact tsum_int_telescoping (s := fun k ↦ vilenkinStopped f k n x)
    (vilenkinStopped_of_lt (hgt_at (K : ℤ) le_rfl).le)
    (fun k hk ↦ by
      rw [vilenkinStopped_of_lt (hgt_at (k + 1) (by omega)).le,
        vilenkinStopped_of_lt (hgt_at k hk).le, sub_self])
    (fun k ↦ norm_vilenkinStopped_le hf0 k n x)

private theorem exists_meanZeroAtom_tsum_aux {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) (hf0 : f 0 = 0) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℝ),
      (∀ j, 0 ≤ μseq j) ∧ (∀ j, IsMeanZeroVilenkinAtom m p (a j)) ∧
      ((∀ n y, (f n y).im = 0) → ∀ j x, (a j x).im = 0) ∧ Summable (fun j ↦ μseq j ^ p) ∧
      (∑' j, μseq j ^ p) ^ (1 / p) ≤
        3 * (B : ℝ) ^ (1 / p) * (1 - (2 : ℝ) ^ (-p)) ^ (-(1 / p)) * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' j, (μseq j : ℂ) * vilenkinIntervalAvg m n (a j) x := by
  classical
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp₀))
  have hcell : ∀ idx : ActiveIndex m, ∃ (a_idx : VilenkinGroup m → ℂ) (lam : ℝ),
      0 ≤ lam ∧ IsMeanZeroVilenkinAtom m p a_idx ∧
      ((∀ n y, (f n y).im = 0) → ∀ x, (a_idx x).im = 0) ∧
      (if vilenkinTau f idx.1 (vilenkinPrefixLiftAt m idx.2.1 idx.2.2) = (idx.2.1 : ℕ∞) then
        lam = 3 * (2 : ℝ) ^ idx.1 * ((vilenkinModulus m idx.2.1 : ℝ)⁻¹) ^ (1 / p) ∧
        ∀ n x, (lam : ℂ) * vilenkinIntervalAvg m n a_idx x =
          (vilenkinInterval m idx.2.1 (vilenkinPrefixLiftAt m idx.2.1 idx.2.2)).indicator
            (fun y ↦ vilenkinStopped f (idx.1 + 1) n y - vilenkinStopped f idx.1 n y) x
       else lam = 0) := by
    rintro ⟨k, r, q⟩
    by_cases hc : vilenkinTau f k (vilenkinPrefixLiftAt m r q) = (r : ℕ∞)
    · obtain ⟨a_idx, ha, him, havg⟩ := exists_activeCell_atom (p := p) hf.1 hf0 k hc
      have : 0 < (vilenkinModulus m r : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m r)
      refine ⟨a_idx, 3 * (2 : ℝ) ^ k * ((vilenkinModulus m r : ℝ)⁻¹) ^ (1 / p), by positivity,
        ha, him, ?_⟩
      rw [ite_eq_left hc]; exact ⟨rfl, havg⟩
    · refine ⟨0, 0, le_rfl, isMeanZeroVilenkinAtom_zero m p, fun _ _ ↦ rfl, ?_⟩
      rw [ite_eq_right hc]
  choose a_cell lam_cell hlam_nonneg ha_cell ha_cell_im hcell_spec using hcell
  have hennreal_bound : (∑' idx : ActiveIndex m, ENNReal.ofReal (lam_cell idx ^ p)) ≤
      ENNReal.ofReal (3 ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p)) * vilenkinHardyNorm m p f ^ p) := by
    have hidx_eq : ∀ k : ℤ, ∀ c : Σ r : ℕ, VilenkinPrefix m r,
        ENNReal.ofReal (lam_cell (k, c) ^ p) = ENNReal.ofReal (3 ^ p * ((2 : ℝ) ^ k) ^ p) *
          if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
          then vilenkinMeasure m (vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2))
          else 0 := fun k c ↦ by
      have hsp := hcell_spec (k, c); dsimp only at hsp
      by_cases hc : vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
      · rw [ite_eq_left hc] at hsp ⊢; rw [hsp.1, vilenkinMeasure_vilenkinInterval]
        have hMr_pos : 0 < (vilenkinModulus m c.1 : ℝ) :=
          Nat.cast_pos.mpr (vilenkinModulus_pos m c.1)
        have hpow : (3 * (2 : ℝ) ^ k * ((vilenkinModulus m c.1 : ℝ)⁻¹) ^ (1 / p)) ^ p =
            (3 ^ p * ((2 : ℝ) ^ k) ^ p) * (vilenkinModulus m c.1 : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hp₀.ne', Real.rpow_one]
        rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hMr_pos,
          ENNReal.ofReal_natCast]
      · rw [ite_eq_right hc] at hsp ⊢
        rw [hsp, Real.zero_rpow hp₀.ne', ENNReal.ofReal_zero, mul_zero]
    rw [tsum_prod']
    calc (∑' k : ℤ, ∑' c : Σ r : ℕ, VilenkinPrefix m r, ENNReal.ofReal (lam_cell (k, c) ^ p))
        = ∑' k : ℤ, ENNReal.ofReal (3 ^ p * ((2 : ℝ) ^ k) ^ p) *
            ∑' c : Σ r : ℕ, VilenkinPrefix m r,
              if vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
              then vilenkinMeasure m (vilenkinInterval m c.1 (vilenkinPrefixLiftAt m c.1 c.2))
              else 0 := tsum_congr fun k ↦ by simp_rw [hidx_eq k, ENNReal.tsum_mul_left]
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (3 ^ p * ((2 : ℝ) ^ k) ^ p) *
            ((B : ℝ≥0∞) * vilenkinMeasure m
              {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x}) :=
          tsum_le_tsum fun k ↦ by gcongr; exact tsum_activeCell_measure_le hm hB hf.1 k
      _ = ENNReal.ofReal (3 ^ p * (B : ℝ)) * ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
            vilenkinMeasure m {x | ENNReal.ofReal ((2 : ℝ) ^ k) < vilenkinMartingaleMax f x} := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
          rw [show (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) from (ENNReal.ofReal_natCast B).symm,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ENNReal.ofReal (3 ^ p * (B : ℝ)) *
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * vilenkinHardyNorm m p f ^ p) := by
          gcongr; exact dyadic_measure_tsum_le hp₀ hf
      _ = ENNReal.ofReal (3 ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p)) *
            vilenkinHardyNorm m p f ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have : Countable (ActiveIndex m) := by infer_instance
  obtain ⟨enc, henc⟩ := exists_injective_nat (ActiveIndex m)
  let a : ℕ → VilenkinGroup m → ℂ := fun j ↦
    if h : ∃ idx : ActiveIndex m, enc idx = j then a_cell h.choose else 0
  let μseq : ℕ → ℝ := fun j ↦
    if h : ∃ idx : ActiveIndex m, enc idx = j then lam_cell h.choose else 0
  have ha_enc : ∀ idx, a (enc idx) = a_cell idx := fun idx ↦ by
    have hex : ∃ idx', enc idx' = enc idx := ⟨idx, rfl⟩
    dsimp only [a]; rw [dite_eq_left hex, henc hex.choose_spec]
  have hμ_enc : ∀ idx, μseq (enc idx) = lam_cell idx := fun idx ↦ by
    have hex : ∃ idx', enc idx' = enc idx := ⟨idx, rfl⟩
    dsimp only [μseq]; rw [dite_eq_left hex, henc hex.choose_spec]
  have hμ_nonneg : ∀ j, 0 ≤ μseq j := fun j ↦ by
    dsimp only [μseq]; split_ifs with h
    · exact hlam_nonneg h.choose
    · exact le_rfl
  have ha_atom : ∀ j, IsMeanZeroVilenkinAtom m p (a j) := fun j ↦ by
    dsimp only [a]; split_ifs with h
    · exact ha_cell h.choose
    · exact isMeanZeroVilenkinAtom_zero m p
  have ha_im : (∀ n y, (f n y).im = 0) → ∀ j x, (a j x).im = 0 := fun hre j x ↦ by
    dsimp only [a]; split_ifs with h
    · exact ha_cell_im h.choose hre x
    · rfl
  have hennreal_nat : (∑' j : ℕ, ENNReal.ofReal (μseq j ^ p)) =
      ∑' idx : ActiveIndex m, ENNReal.ofReal (lam_cell idx ^ p) := by
    refine (henc.tsum_eq (f := fun j ↦ ENNReal.ofReal (μseq j ^ p)) fun j hj ↦ ?_).symm.trans
      (tsum_congr fun idx ↦ by rw [hμ_enc])
    rw [Function.mem_support] at hj; by_contra hnot
    rw [show μseq j = 0 from dite_eq_right hnot, Real.zero_rpow hp₀.ne', ENNReal.ofReal_zero] at hj
    exact hj rfl
  have hsum_μ : Summable (fun j : ℕ ↦ μseq j ^ p) :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hennreal_nat ▸ hennreal_bound))).congr
      fun j ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (hμ_nonneg j) p)
  have hnorm_bound : (∑' j, μseq j ^ p) ^ (1 / p) ≤
      3 * (B : ℝ) ^ (1 / p) * (1 - (2 : ℝ) ^ (-p)) ^ (-(1 / p)) * vilenkinHardyNorm m p f := by
    have hfn := vilenkinHardyNorm_nonneg m p f
    have htsum_le : ∑' j, μseq j ^ p ≤
        3 ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p)) * vilenkinHardyNorm m p f ^ p :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (hμ_nonneg j) p) hsum_μ,
          hennreal_nat]; exact hennreal_bound
    refine (Real.rpow_le_rpow (tsum_nonneg fun j ↦ Real.rpow_nonneg (hμ_nonneg j) p)
      htsum_le (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hfn,
      mul_one_div_cancel hp₀.ne', Real.rpow_one, Real.rpow_one,
      Real.inv_rpow hsub_pos.le, Real.rpow_neg hsub_pos.le]
  refine ⟨a, μseq, hμ_nonneg, ha_atom, ha_im, hsum_μ, hnorm_bound, fun n x ↦ ?_⟩
  have hsum_nat := summable_coe_mul_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁
    (hsum_μ.congr fun j ↦ by rw [abs_of_nonneg (hμ_nonneg j)])
    (fun j ↦ (ha_atom j).isSimpleVilenkinAtom) n x
  have hsum_idx : Summable (fun idx : ActiveIndex m ↦
      (lam_cell idx : ℂ) * vilenkinIntervalAvg m n (a_cell idx) x) :=
    (hsum_nat.comp_injective henc).congr fun idx ↦ by
      dsimp only [Function.comp_apply]; rw [hμ_enc, ha_enc]
  have htsum_eq_idx : (∑' j : ℕ, (μseq j : ℂ) * vilenkinIntervalAvg m n (a j) x) =
      ∑' idx : ActiveIndex m, (lam_cell idx : ℂ) * vilenkinIntervalAvg m n (a_cell idx) x := by
    refine (henc.tsum_eq (f := fun j ↦ (μseq j : ℂ) * vilenkinIntervalAvg m n (a j) x)
      fun j hj ↦ ?_).symm.trans (tsum_congr fun idx ↦ by rw [hμ_enc, ha_enc])
    rw [Function.mem_support] at hj; by_contra hnot
    rw [show μseq j = 0 from dite_eq_right hnot, Complex.ofReal_zero, zero_mul] at hj; exact hj rfl
  rw [htsum_eq_idx, hsum_idx.tsum_prod]
  have hinner_eq : ∀ k : ℤ, (∑' c : Σ r : ℕ, VilenkinPrefix m r,
      (lam_cell (k, c) : ℂ) * vilenkinIntervalAvg m n (a_cell (k, c)) x) =
      vilenkinStopped f (k + 1) n x - vilenkinStopped f k n x := fun k ↦ by
    by_cases hτ : vilenkinTau f k x = ⊤
    · have hτ1 : vilenkinTau f (k + 1) x = ⊤ :=
        top_unique (hτ ▸ vilenkinTau_mono f (by omega) x)
      rw [vilenkinStopped_of_lt (hτ1 ▸ le_top), vilenkinStopped_of_lt (hτ ▸ le_top), sub_self]
      have h0c : ∀ c : Σ r : ℕ, VilenkinPrefix m r,
          (lam_cell (k, c) : ℂ) * vilenkinIntervalAvg m n (a_cell (k, c)) x = 0 := fun c ↦ by
        have hsp := hcell_spec (k, c); dsimp only at hsp
        by_cases hc : vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
        · rw [ite_eq_left hc] at hsp; rw [hsp.2 n x]
          exact Set.indicator_of_notMem
            (fun hxI ↦ ENat.top_ne_natCast c.1 (hτ ▸ (vilenkinTau_eq_congr hf.1 k hxI).mpr hc)) _
        · rw [ite_eq_right hc] at hsp; rw [hsp, Complex.ofReal_zero, zero_mul]
      simp_rw [h0c]; exact tsum_zero
    · obtain ⟨r₀, hr₀⟩ := ENat.ne_top_iff_exists.mp hτ
      let c₀ : Σ r : ℕ, VilenkinPrefix m r := ⟨r₀, fun i ↦ x i.val⟩
      have hx_mem := mem_vilenkinInterval_prefixLiftAt m r₀ x
      have hc₀ : vilenkinTau f k (vilenkinPrefixLiftAt m c₀.1 c₀.2) = (c₀.1 : ℕ∞) :=
        (vilenkinTau_eq_congr hf.1 k hx_mem).mp hr₀.symm
      rw [tsum_eq_single c₀]
      · have hsp := hcell_spec (k, c₀); dsimp only at hsp; rw [ite_eq_left hc₀] at hsp
        rw [hsp.2 n x, Set.indicator_of_mem hx_mem]
      · intro c hne; have hsp := hcell_spec (k, c); dsimp only at hsp
        by_cases hc : vilenkinTau f k (vilenkinPrefixLiftAt m c.1 c.2) = (c.1 : ℕ∞)
        · rw [ite_eq_left hc] at hsp; rw [hsp.2 n x]
          exact Set.indicator_of_notMem (fun hxI ↦
            Set.disjoint_left.mp (isActiveCell_disjoint hf.1 k hne.symm hc₀ hc) hx_mem hxI) _
        · rw [ite_eq_right hc] at hsp; rw [hsp, Complex.ofReal_zero, zero_mul]
  simp_rw [hinner_eq]; exact (tsum_stopped_diff_eq hf.1 hf0 n x).symm

/-- **Weisz's stopping-time atomic decomposition (mean-zero case)**:
if `2 ≤ m k ≤ B`, `0 < p ≤ 1`, `f ∈ H_p(G_m)`, and `f 0 = 0`, then `f` decomposes as an
`ℓ^p`-weighted series of mean-zero Vilenkin `p`-atoms with explicit constant
`3 * B ^ (1 / p) * (1 - 2 ^ (-p)) ^ (-(1 / p))`. -/
theorem exists_isMeanZeroVilenkinAtom_tsum_of_memVilenkinHardy_eq_zero
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) (hf0 : f 0 = 0) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsMeanZeroVilenkinAtom m p (a j)) ∧ Summable (fun j ↦ ‖μseq j‖ ^ p) ∧
      (∑' j, ‖μseq j‖ ^ p) ^ (1 / p) ≤
        3 * (B : ℝ) ^ (1 / p) * (1 - (2 : ℝ) ^ (-p)) ^ (-(1 / p)) * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x := by
  obtain ⟨a, μr, hμ_nn, ha, _, hsum, hbound, hrep⟩ :=
    exists_meanZeroAtom_tsum_aux hm hB hp₀ hp₁ hf hf0
  have heq : (fun j ↦ ‖(μr j : ℂ)‖ ^ p) = fun j ↦ μr j ^ p :=
    funext fun j ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hμ_nn j)]
  exact ⟨a, fun j ↦ (μr j : ℂ), ha, heq ▸ hsum, by simpa only [heq] using hbound, hrep⟩

private def prependSeq {α : Type*} (x₀ : α) (xs : ℕ → α) : ℕ → α | 0 => x₀ | j + 1 => xs j

private theorem exists_simpleAtom_tsum_aux {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) ∧
      ((∀ n x, (f n x).im = 0) → (∀ j x, (a j x).im = 0) ∧ ∀ j, (μseq j).im = 0) ∧
      Summable (fun j ↦ ‖μseq j‖ ^ p) ∧
      (∑' j, ‖μseq j‖ ^ p) ^ (1 / p) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp₀))
  set f_tilde : ℕ → VilenkinGroup m → ℂ := f - fun _ _ ↦ f 0 0
  have hf_tilde_mem := hf.sub (memVilenkinHardy_const m p (f 0 0))
  have hf_tilde0 : f_tilde 0 = 0 := by
    ext x; simp only [f_tilde, Pi.sub_apply, Pi.zero_apply]
    rw [vilenkinMartingale_eq_of_mem_vilenkinInterval hf.1 (x := 0)
      (by rw [vilenkinInterval_zero]; exact Set.mem_univ x), sub_self]
  obtain ⟨a_mz, μr, hμ_nn, ha_mz, ha_mz_im, hsum, hbound, hrep⟩ :=
    exists_meanZeroAtom_tsum_aux hm hB hp₀ hp₁ hf_tilde_mem hf_tilde0
  let a : ℕ → VilenkinGroup m → ℂ := prependSeq (fun _ ↦ 1) a_mz
  let μseq : ℕ → ℂ := prependSeq (f 0 0) (fun k ↦ (μr k : ℂ))
  have ha_simple : ∀ j, IsSimpleVilenkinAtom m p (a j) := by
    rintro (_ | j)
    · exact isSimpleVilenkinAtom_const_one m p
    · exact (ha_mz j).isSimpleVilenkinAtom
  have hnorm_tail : ∀ j, ‖μseq (j + 1)‖ ^ p = μr j ^ p := fun j ↦ by
    dsimp only [μseq, prependSeq]; rw [Complex.norm_real, Real.norm_of_nonneg (hμ_nn j)]
  have hsum_full : Summable (fun j ↦ ‖μseq j‖ ^ p) :=
    (summable_nat_add_iff 1).mp (hsum.congr fun j ↦ (hnorm_tail j).symm)
  have hconst_0 : ∀ x, ‖f 0 0‖ₑ ≤ vilenkinMartingaleMax f x := fun x ↦ by
    rw [vilenkinMartingale_eq_of_mem_vilenkinInterval hf.1 (x := x)
      (by rw [vilenkinInterval_zero]; exact Set.mem_univ 0)]
    exact le_vilenkinMartingaleMax f 0 x
  have hc_le : ‖f 0 0‖ₑ ≤ eVilenkinHardyNorm m p f := by
    rw [← eVilenkinHardyNorm_const m hp₀ (f 0 0), eVilenkinHardyNorm_def, eVilenkinHardyNorm_def]
    exact eLpNorm_mono_eNorm (measurable_vilenkinMartingaleMax_of_martingale
      (martingale_const (vilenkinFiltration m) (vilenkinMeasure m)
        (f 0 0))).aestronglyMeasurable fun x ↦ by
        rw [eNorm_eq_self, eNorm_eq_self, vilenkinMartingaleMax_const]; exact hconst_0 x
  have hc_real : ‖f 0 0‖ ≤ vilenkinHardyNorm m p f := by
    rw [vilenkinHardyNorm_def, ← toReal_eNorm (f 0 0)]; exact ENNReal.toReal_mono hf.2.ne hc_le
  have h2_enorm : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
  have htilde_norm : vilenkinHardyNorm m p f_tilde ≤ 2 * vilenkinHardyNorm m p f := by
    have he_le : eVilenkinHardyNorm m p f_tilde ≤ 2 * eVilenkinHardyNorm m p f := by
      rw [show (2 : ℝ≥0∞) * eVilenkinHardyNorm m p f = eVilenkinHardyNorm m p ((2 : ℂ) • f) by
        rw [eVilenkinHardyNorm_smul, h2_enorm], eVilenkinHardyNorm_def, eVilenkinHardyNorm_def]
      refine eLpNorm_mono_eNorm (measurable_vilenkinMartingaleMax_of_martingale
        hf_tilde_mem.1).aestronglyMeasurable fun x ↦ ?_
      rw [eNorm_eq_self, eNorm_eq_self, vilenkinMartingaleMax_smul, h2_enorm, two_mul,
        vilenkinMartingaleMax_apply]
      exact iSup_le fun n ↦ eNorm_sub_le.trans
        (add_le_add (le_vilenkinMartingaleMax f n x) (hconst_0 x))
    rw [vilenkinHardyNorm_def, vilenkinHardyNorm_def, ← ENNReal.toReal_ofNat 2,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.2.ne) he_le
  have htail_tsum : ∑' j, μr j ^ p ≤
      (6 : ℝ) ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p)) * vilenkinHardyNorm m p f ^ p := by
    have hbound2 : (∑' j, μr j ^ p) ^ (1 / p) ≤
        6 * (B : ℝ) ^ (1 / p) * (1 - (2 : ℝ) ^ (-p)) ^ (-(1 / p)) * vilenkinHardyNorm m p f :=
      hbound.trans ((mul_le_mul_of_nonneg_left htilde_norm (by positivity)).trans_eq (by ring))
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (tsum_nonneg fun j ↦ Real.rpow_nonneg (hμ_nn j) p) (1 / p)) hbound2 hp₀.le
    rw [← Real.rpow_mul (tsum_nonneg fun j ↦ Real.rpow_nonneg (hμ_nn j) p),
      one_div_mul_cancel hp₀.ne', Real.rpow_one] at h1
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (vilenkinHardyNorm_nonneg _ _ _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg B), one_div_mul_cancel hp₀.ne', Real.rpow_one,
      ← Real.rpow_mul hsub_pos.le, neg_mul, one_div_mul_cancel hp₀.ne',
      Real.rpow_neg_one, div_eq_mul_inv]
  have hbound_full : (∑' j, ‖μseq j‖ ^ p) ^ (1 / p) ≤
      vilenkinAtomicConst p B * vilenkinHardyNorm m p f := by
    have htot : ∑' j, ‖μseq j‖ ^ p ≤
        (1 + (6 : ℝ) ^ p * (B : ℝ) / (1 - (2 : ℝ) ^ (-p))) * vilenkinHardyNorm m p f ^ p := by
      rw [hsum_full.tsum_eq_zero_add, tsum_congr hnorm_tail, add_mul, one_mul]
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hc_real hp₀.le) htail_tsum
    have hfn := vilenkinHardyNorm_nonneg m p f
    refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htot (by positivity)).trans_eq ?_
    rw [vilenkinAtomicConst_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hfn, mul_one_div_cancel hp₀.ne', Real.rpow_one]
  refine ⟨a, μseq, ha_simple, fun hre ↦ ⟨?_, ?_⟩, hsum_full, hbound_full, fun n x ↦ ?_⟩
  · rintro (_ | j) x
    · simp [a, prependSeq]
    · exact ha_mz_im (fun n y ↦ by simp [hre n y, hre 0 0]) j x
  · rintro (_ | j)
    · exact hre 0 0
    · exact Complex.ofReal_im _
  · rw [(summable_mul_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁
      hsum_full ha_simple n x).tsum_eq_zero_add]
    change f n x = f 0 0 * vilenkinIntervalAvg m n (fun _ ↦ 1) x +
      ∑' j, (μr j : ℂ) * vilenkinIntervalAvg m n (a_mz j) x
    rw [vilenkinIntervalAvg_const, mul_one, ← hrep n x]; simp

/-- **Weisz's stopping-time atomic decomposition (general case)**:
every `f ∈ H_p(G_m)` ($0 < p \le 1$, $2 \le m_k \le B$) decomposes as an `ℓ^p`-weighted series of
simple Vilenkin `p`-atoms with `(∑' j, ‖μ_j‖ ^ p) ^ (1 / p) ≤ C_{\mathrm{at}}(p, B) ‖f‖_{H_p}`. -/
theorem exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) ∧ Summable (fun j ↦ ‖μseq j‖ ^ p) ∧
      (∑' j, ‖μseq j‖ ^ p) ^ (1 / p) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x := by
  obtain ⟨a, μseq, ha, _, hsum, hbound, hrep⟩ := exists_simpleAtom_tsum_aux hm hB hp₀ hp₁ hf
  exact ⟨a, μseq, ha, hsum, hbound, hrep⟩

/-- **Real-valued refinement of Weisz's atomic decomposition**:
if `f ∈ H_p(G_m)` ($0 < p \le 1$, $2 \le m_k \le B$) has vanishing imaginary part everywhere, then
the simple Vilenkin `p`-atoms can be chosen real-valued (`(a j x).im = 0`) with real scalars. -/
theorem exists_real_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) (hre : ∀ n x, (f n x).im = 0) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℝ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) ∧ (∀ j x, (a j x).im = 0) ∧
      Summable (fun j ↦ |μseq j| ^ p) ∧
      (∑' j, |μseq j| ^ p) ^ (1 / p) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' j, (μseq j : ℂ) * vilenkinIntervalAvg m n (a j) x := by
  obtain ⟨a, μc, ha, hreal, hsum, hbound, hrep⟩ := exists_simpleAtom_tsum_aux hm hB hp₀ hp₁ hf
  obtain ⟨ha_im, hμ_im⟩ := hreal hre
  have hμ_coe : ∀ j, (((μc j).re : ℝ) : ℂ) = μc j := fun j ↦ Complex.ext rfl (by simp [hμ_im j])
  have heq : (fun j ↦ |(μc j).re| ^ p) = fun j ↦ ‖μc j‖ ^ p := funext fun j ↦ by
    rw [← hμ_coe j, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨a, fun j ↦ (μc j).re, ha, ha_im, heq ▸ hsum, by simpa only [heq] using hbound,
    fun n x ↦ ?_⟩
  simp_rw [hμ_coe]; exact hrep n x

/-- **Atomic characterization of $H_p(G_m)$**:
for a bounded Vilenkin sequence ($2 \le m_k \le B$) and $0 < p \le 1$, a sequence `f` belongs to
`MemVilenkinHardy m p` if and only if it is the pointwise sum of an `ℓ^p`-weighted series of
simple Vilenkin `p`-atoms. -/
theorem memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_tsum
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {f : ℕ → VilenkinGroup m → ℂ} :
    MemVilenkinHardy m p f ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
        (∀ j, IsSimpleVilenkinAtom m p (a j)) ∧ Summable (fun j ↦ ‖μseq j‖ ^ p) ∧
        ∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  refine ⟨fun hf ↦ ?_, fun ⟨a, μseq, ha, hμ, hrep⟩ ↦ ?_⟩
  · obtain ⟨a, μseq, ha, hμ, _, hrep⟩ :=
      exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy hm hB hp₀ hp₁ hf
    exact ⟨a, μseq, ha, hμ, hrep⟩
  · rw [show f = fun n x ↦ ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x from
      funext fun n ↦ funext (hrep n)]
    exact memVilenkinHardy_tsum_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁ hμ ha

/-! ### 3. $\sigma$-Sublinear Atomic $(H_p, L_p)$ Boundedness Criteria -/

/-- **$\sigma$-sublinear atomic $(H_p, L_p)$ boundedness criterion (Part (i))**:
if an operator `T` into `ℝ≥0∞`-valued functions is $\sigma$-sublinear on simple-$p$-atom
representations of `f ∈ H_p(G_m)` ($0 < p \le 1$, $2 \le m_k \le B$) and uniformly bounded by `C₀`
in $L^p(G_m)$ on simple $p$-atoms, then `‖T f‖_{L^p} ≤ C₀ C_{\mathrm{at}}(p, B) ‖f‖_{H_p}`. -/
theorem eLpNorm_le_of_isSimpleVilenkinAtom_bound
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {T : (ℕ → VilenkinGroup m → ℂ) → VilenkinGroup m → ℝ≥0∞}
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f)
    (hTf : AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hT_sub : ∀ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) → Summable (fun j ↦ ‖μseq j‖ ^ p) →
      (∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) →
      ∀ᵐ x ∂(vilenkinMeasure m),
        T f x ≤ ∑' j, ‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hT_atom : ∀ a, IsSimpleVilenkinAtom m p a →
      eLpNorm (T (fun n ↦ vilenkinIntervalAvg m n a)) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
        ENNReal.ofReal C₀) :
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (C₀ * vilenkinAtomicConst p B) * eVilenkinHardyNorm m p f := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  obtain ⟨a, μseq, ha, hμ, hμ_bound, hrep⟩ :=
    exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy hm hB hp₀ hp₁ hf
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hTa_meas : ∀ j,
      AEStronglyMeasurable (T (fun n ↦ vilenkinIntervalAvg m n (a j))) (vilenkinMeasure m) :=
    fun j ↦ aestronglyMeasurable_of_eLpNorm_ne_top
      ((hT_atom (a j) (ha j)).trans_lt ENNReal.ofReal_lt_top).ne
  have hTa_lint : ∀ j,
      ∫⁻ x, T (fun n ↦ vilenkinIntervalAvg m n (a j)) x ^ p ∂(vilenkinMeasure m) ≤
        ENNReal.ofReal C₀ ^ p := fun j ↦ by
    have hb := hT_atom (a j) (ha j)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top (hTa_meas j),
      ENNReal.toReal_ofReal hp₀.le] at hb; simp_rw [eNorm_eq_self] at hb
    rw [← ENNReal.rpow_one (∫⁻ x, _ ∂_), ← one_div_mul_cancel hp₀.ne', ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow hb hp₀.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hTf,
    ENNReal.toReal_ofReal hp₀.le]; simp_rw [eNorm_eq_self]
  have hlint_le : ∫⁻ x, T f x ^ p ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal C₀ ^ p * ∑' j, ‖μseq j‖ₑ ^ p := by
    calc ∫⁻ x, T f x ^ p ∂(vilenkinMeasure m)
        ≤ ∫⁻ x, (∑' j, (‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x) ^ p)
            ∂(vilenkinMeasure m) := lintegral_mono_ae <| (hT_sub a μseq ha hμ hrep).mono fun _ hx ↦
              (ENNReal.rpow_le_rpow hx hp₀.le).trans (ennreal_tsum_rpow_le _ hp₀ hp₁)
      _ = ∑' j, ∫⁻ x, (‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x) ^ p
            ∂(vilenkinMeasure m) :=
          lintegral_tsum fun j ↦ (((hTa_meas j).aemeasurable.const_mul _).pow_const p)
      _ ≤ ∑' j, ‖μseq j‖ₑ ^ p * ENNReal.ofReal C₀ ^ p := tsum_le_tsum fun j ↦ by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
          rw [lintegral_const_mul'' _ ((hTa_meas j).aemeasurable.pow_const p)]
          gcongr; exact hTa_lint j
      _ = ENNReal.ofReal C₀ ^ p * ∑' j, ‖μseq j‖ₑ ^ p := by rw [ENNReal.tsum_mul_right, mul_comm]
  calc (∫⁻ x, T f x ^ p ∂(vilenkinMeasure m)) ^ (1 / p)
      ≤ (ENNReal.ofReal C₀ ^ p * ∑' j, ‖μseq j‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal C₀ * (∑' j, ‖μseq j‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C₀ *
          ENNReal.ofReal (vilenkinAtomicConst p B * vilenkinHardyNorm m p f) := by
        gcongr
        rw [tsum_enorm_rpow_eq_ofReal hp₀ hμ,
          ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hμ_bound
    _ = ENNReal.ofReal (C₀ * vilenkinAtomicConst p B) * eVilenkinHardyNorm m p f := by
        rw [ENNReal.ofReal_mul (vilenkinAtomicConst_pos hp₀ B).le, ← mul_assoc,
          ← ENNReal.ofReal_mul hC₀, hf.ofReal_vilenkinHardyNorm]

private lemma eLpNorm_le_of_setLIntegral_and_compl_atom_bound
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {T : (ℕ → VilenkinGroup m → ℂ) → VilenkinGroup m → ℝ≥0∞}
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f)
    (hTf : AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hT_sub : ∀ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) → Summable (fun j ↦ ‖μseq j‖ ^ p) →
      (∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) →
      ∀ᵐ x ∂(vilenkinMeasure m),
        T f x ≤ ∑' j, ‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x)
    {A A₀ A₁ : ℝ} (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hT_one : eLpNorm (T (fun _ _ ↦ 1)) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal A₁)
    (hTa_meas : ∀ a, IsMeanZeroVilenkinAtom m p a →
      AEStronglyMeasurable (T (fun n ↦ vilenkinIntervalAvg m n a)) (vilenkinMeasure m))
    (hT_on_lint : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0 →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      ∫⁻ x in vilenkinInterval m N z,
        T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ∂(vilenkinMeasure m) ≤ ENNReal.ofReal (A ^ p))
    (hT_compl : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0 →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      ∫⁻ x in (vilenkinInterval m N z)ᶜ,
        T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ∂(vilenkinMeasure m) ≤
          ENNReal.ofReal (A₀ ^ p)) :
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (max A₁ ((A ^ p + A₀ ^ p) ^ (1 / p)) * vilenkinAtomicConst p B) *
        eVilenkinHardyNorm m p f := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  refine eLpNorm_le_of_isSimpleVilenkinAtom_bound hm hB hp₀ hp₁ hf hTf hT_sub
    (hA₁.trans (le_max_left _ _)) fun a ha ↦ ?_
  rcases (isSimpleVilenkinAtom_iff m p a).mp ha with ha_mz | rfl
  · obtain ⟨hma, N, z, hsupp, hmean, hbdd⟩ := (isMeanZeroVilenkinAtom_iff m p a).mp ha_mz
    have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top (hTa_meas a ha_mz),
      ENNReal.toReal_ofReal hp₀.le]; simp_rw [eNorm_eq_self]
    have htot : ∫⁻ x, T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ∂(vilenkinMeasure m) ≤
        ENNReal.ofReal (A ^ p + A₀ ^ p) := by
      rw [← lintegral_add_compl _ (measurableSet_vilenkinInterval m N z),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add (hT_on_lint a N z hma hsupp hmean hbdd)
        (hT_compl a N z hma hsupp hmean hbdd)
    refine (ENNReal.rpow_le_rpow htot (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · simp_rw [vilenkinIntervalAvg_const]
    exact hT_one.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- **$\sigma$-sublinear atomic $(H_p, L_p)$ boundedness (Part (ii): $L^2$ + off-support)**:
if `T` is bounded on the constant atom `1` in $L^p$, satisfies `‖T(a^{(n)})‖_{L^2} ≤ A₂ ‖a‖_{L^2}`
for mean-zero $p$-atoms `a`, and satisfies `∫_{I_N(z)ᶜ} |T(a^{(n)})|^p dμ ≤ A₀^p` off each atom's
supporting interval, then
`‖T f‖_{L^p} ≤ max(A₁, (A₂^p + A₀^p)^{1/p}) C_{\mathrm{at}}(p, B) ‖f‖_{H_p}`. -/
theorem eLpNorm_le_of_l2_and_compl_atom_bound
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {T : (ℕ → VilenkinGroup m → ℂ) → VilenkinGroup m → ℝ≥0∞}
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f)
    (hTf : AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hT_sub : ∀ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) → Summable (fun j ↦ ‖μseq j‖ ^ p) →
      (∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) →
      ∀ᵐ x ∂(vilenkinMeasure m),
        T f x ≤ ∑' j, ‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x)
    {A₀ A₁ A₂ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hT_one : eLpNorm (T (fun _ _ ↦ 1)) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal A₁)
    (hT_l2 : ∀ a, IsMeanZeroVilenkinAtom m p a →
      eLpNorm (T (fun n ↦ vilenkinIntervalAvg m n a)) 2 (vilenkinMeasure m) ≤
        ENNReal.ofReal A₂ * eLpNorm a 2 (vilenkinMeasure m))
    (hT_compl : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0 →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      ∫⁻ x in (vilenkinInterval m N z)ᶜ,
        T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ∂(vilenkinMeasure m) ≤
          ENNReal.ofReal (A₀ ^ p)) :
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (max A₁ ((A₂ ^ p + A₀ ^ p) ^ (1 / p)) * vilenkinAtomicConst p B) *
        eVilenkinHardyNorm m p f := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  have ha_l2_bound : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      eLpNorm a 2 (vilenkinMeasure m) ≤ (vilenkinModulus m N : ℝ≥0∞) ^ (1 / p) *
        ((vilenkinModulus m N : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) := fun a N z hma hsupp hbdd ↦ by
    have hMN_pos : 0 < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
    refine (eLpNorm_mono_eNorm
      (g := (vilenkinInterval m N z).indicator fun _ ↦ (vilenkinModulus m N : ℝ≥0∞) ^ (1 / p))
      hma.aestronglyMeasurable fun x ↦ ?_).trans ?_
    · rw [eNorm_eq_self]; by_cases hx : x ∈ vilenkinInterval m N z
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hbdd x)).trans_eq ?_
        rw [← ENNReal.ofReal_rpow_of_pos hMN_pos, ENNReal.ofReal_natCast]
      · rw [Set.indicator_of_notMem hx, hsupp x hx, eNorm_zero]
    · rw [eLpNorm_indicator_const (measurableSet_vilenkinInterval m N z).nullMeasurableSet
        two_ne_zero ENNReal.ofNat_ne_top, eNorm_eq_self, ENNReal.toReal_ofNat,
        vilenkinMeasure_vilenkinInterval]
  have hTa_meas : ∀ a, IsMeanZeroVilenkinAtom m p a →
      AEStronglyMeasurable (T (fun n ↦ vilenkinIntervalAvg m n a)) (vilenkinMeasure m) :=
    fun a ha_mz ↦ by
      obtain ⟨hma, N, z, hsupp, _, hbdd⟩ := (isMeanZeroVilenkinAtom_iff m p a).mp ha_mz
      have hMN_nz : (vilenkinModulus m N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      have hMN_nt : (vilenkinModulus m N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      exact aestronglyMeasurable_of_eLpNorm_ne_top ((hT_l2 a ha_mz).trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ((ha_l2_bound a N z hma hsupp hbdd).trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hMN_nt)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hMN_nz)))))).ne
  refine eLpNorm_le_of_setLIntegral_and_compl_atom_bound hm hB hp₀ hp₁ hf hTf hT_sub
    hA₂ hA₀ hA₁ hT_one hTa_meas (fun a N z hma hsupp hmean hbdd ↦ ?_) hT_compl
  have ha_mz := (isMeanZeroVilenkinAtom_iff m p a).mpr ⟨hma, N, z, hsupp, hmean, hbdd⟩
  set I := vilenkinInterval m N z; set Ta := T (fun n ↦ vilenkinIntervalAvg m n a)
  have hMN_nz : (vilenkinModulus m N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hMN_nt : (vilenkinModulus m N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpq : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (hp₁.trans one_le_two)
  have h_on_lp : eLpNorm Ta (ENNReal.ofReal p) ((vilenkinMeasure m).restrict I) ≤
      ENNReal.ofReal A₂ := by
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
      ((hTa_meas a ha_mz).restrict (s := I))
    rw [ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofNat, Measure.restrict_apply_univ,
      vilenkinMeasure_vilenkinInterval] at hholder
    refine hholder.trans ?_
    calc eLpNorm Ta 2 ((vilenkinMeasure m).restrict I) *
            ((vilenkinModulus m N : ℝ≥0∞)⁻¹) ^ (1 / p - 1 / 2)
        ≤ (ENNReal.ofReal A₂ * ((vilenkinModulus m N : ℝ≥0∞) ^ (1 / p) *
            ((vilenkinModulus m N : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ))) *
            ((vilenkinModulus m N : ℝ≥0∞)⁻¹) ^ (1 / p - 1 / 2) := by
          gcongr
          exact (eLpNorm_mono_measure Ta Measure.restrict_le_self).trans
            ((hT_l2 a ha_mz).trans (by have := ha_l2_bound a N z hma hsupp hbdd; gcongr))
      _ = ENNReal.ofReal A₂ := by
          rw [mul_assoc (ENNReal.ofReal A₂), mul_assoc ((vilenkinModulus m N : ℝ≥0∞) ^ (1 / p)),
            ← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hMN_nt)
              (ENNReal.inv_ne_top.mpr hMN_nz), add_sub_cancel,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_inv_cancel hMN_nz hMN_nt, ENNReal.one_rpow, mul_one]
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
    ((hTa_meas a ha_mz).restrict (s := I)), ENNReal.toReal_ofReal hp₀.le] at h_on_lp
  simp_rw [eNorm_eq_self] at h_on_lp
  rw [← ENNReal.rpow_one (∫⁻ x in I, Ta x ^ p ∂_), ← one_div_mul_cancel hp₀.ne', ENNReal.rpow_mul]
  exact (ENNReal.rpow_le_rpow h_on_lp hp₀.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hA₂ hp₀.le)

/-- **$\sigma$-sublinear atomic $(H_p, L_p)$ boundedness (pointwise on-support + off-support)**:
if `T` is bounded on the constant atom `1` in $L^p$, satisfies the pointwise on-support bound
`T(a^{(n)})(x) ≤ A_on M_N^{1/p}` on `I_N(z)`, and satisfies `∫_{I_N(z)ᶜ} |T(a^{(n)})|^p dμ ≤ A₀^p`
off `I_N(z)` for every mean-zero $p$-atom `a`, then
`‖T f‖_{L^p} ≤ max(A₁, (A_on^p + A₀^p)^{1/p}) C_{\mathrm{at}}(p, B) ‖f‖_{H_p}`. -/
theorem eLpNorm_le_of_onSupport_and_compl_atom_bound
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {T : (ℕ → VilenkinGroup m → ℂ) → VilenkinGroup m → ℝ≥0∞}
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f)
    (hTf : AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hTa_meas : ∀ a, IsMeanZeroVilenkinAtom m p a →
      AEStronglyMeasurable (T (fun n ↦ vilenkinIntervalAvg m n a)) (vilenkinMeasure m))
    (hT_sub : ∀ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom m p (a j)) → Summable (fun j ↦ ‖μseq j‖ ^ p) →
      (∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) →
      ∀ᵐ x ∂(vilenkinMeasure m),
        T f x ≤ ∑' j, ‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x)
    {A_on A₀ A₁ : ℝ} (hA_on : 0 ≤ A_on) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hT_one : eLpNorm (T (fun _ _ ↦ 1)) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal A₁)
    (hT_on : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0 →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) → ∀ x ∈ vilenkinInterval m N z,
        T (fun n ↦ vilenkinIntervalAvg m n a) x ≤
          ENNReal.ofReal (A_on * (vilenkinModulus m N : ℝ) ^ (1 / p)))
    (hT_compl : ∀ (a : VilenkinGroup m → ℂ) (N : ℕ) (z : VilenkinGroup m),
      Measurable a → (∀ x ∉ vilenkinInterval m N z, a x = 0) →
      ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0 →
      (∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      ∫⁻ x in (vilenkinInterval m N z)ᶜ,
        T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ∂(vilenkinMeasure m) ≤
          ENNReal.ofReal (A₀ ^ p)) :
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (max A₁ ((A_on ^ p + A₀ ^ p) ^ (1 / p)) * vilenkinAtomicConst p B) *
        eVilenkinHardyNorm m p f := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨by have := hm i; omega⟩
  refine eLpNorm_le_of_setLIntegral_and_compl_atom_bound hm hB hp₀ hp₁ hf hTf hT_sub
    hA_on hA₀ hA₁ hT_one hTa_meas (fun a N z hma hsupp hmean hbdd ↦ ?_) hT_compl
  have hpt : ∀ x ∈ vilenkinInterval m N z,
      T (fun n ↦ vilenkinIntervalAvg m n a) x ^ p ≤
        ENNReal.ofReal (A_on ^ p) * (vilenkinModulus m N : ℝ≥0∞) := fun x hx ↦ by
    refine (ENNReal.rpow_le_rpow (hT_on a N z hma hsupp hmean hbdd x hx) hp₀.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le,
      Real.mul_rpow hA_on (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hp₀.ne', Real.rpow_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (setLIntegral_mono' (measurableSet_vilenkinInterval m N z) hpt).trans_eq ?_
  rw [setLIntegral_const, vilenkinMeasure_vilenkinInterval, mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne _)) (ENNReal.natCast_ne_top _), mul_one]

/-! ### 4. Concrete Benchmark and Sharpness Witness on the Walsh–Paley Group -/

/-- Positive and negative benchmark on the Walsh–Paley group (`m = fun _ ↦ 2`) for `0 < p ≤ 1`:
the constant martingale `1` belongs to $H_p(G_2)$ and admits a simple Vilenkin `p`-atom series
representation, whereas it admits **no** representation as a pointwise series of mean-zero
Vilenkin `p`-atoms (confirming the necessity of `f 0 = 0` for mean-zero decompositions and of the
constant atom `1` in `IsSimpleVilenkinAtom`). -/
theorem walshPaley_const_one_atomic_benchmark {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    MemVilenkinHardy (fun _ ↦ 2) p (fun _ _ ↦ 1) ∧
    (∃ (a : ℕ → VilenkinGroup (fun _ ↦ 2) → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsSimpleVilenkinAtom (fun _ ↦ 2) p (a j)) ∧ Summable (fun j ↦ ‖μseq j‖ ^ p) ∧
      ∀ n x, (1 : ℂ) = ∑' j, μseq j * vilenkinIntervalAvg (fun _ ↦ 2) n (a j) x) ∧
    ¬∃ (a : ℕ → VilenkinGroup (fun _ ↦ 2) → ℂ) (μseq : ℕ → ℂ),
      (∀ j, IsMeanZeroVilenkinAtom (fun _ ↦ 2) p (a j)) ∧
      ∀ n x, (1 : ℂ) = ∑' j, μseq j * vilenkinIntervalAvg (fun _ ↦ 2) n (a j) x := by
  have hm : MemVilenkinHardy (fun _ ↦ 2) p (fun _ _ ↦ 1) := memVilenkinHardy_const (fun _ ↦ 2) p 1
  refine ⟨hm, (memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_tsum
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hp₀ hp₁).mp hm, ?_⟩
  rintro ⟨a, μseq, ha, hrep⟩; have h0 := hrep 0 0
  have hterm : ∀ j, μseq j * vilenkinIntervalAvg (fun _ ↦ 2) 0 (a j) 0 = 0 := fun j ↦ by
    rw [vilenkinIntervalAvg_zero, (ha j).integral_eq_zero, mul_zero]
  simp_rw [hterm, tsum_zero] at h0; exact one_ne_zero h0

end VilenkinHarmonic
