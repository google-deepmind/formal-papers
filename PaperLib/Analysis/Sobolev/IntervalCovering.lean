module

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.WkpReflexive
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Sobolev.GraphStep.Coordinates

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative $L^2$-Covering Numbers and Compactness of One-Dimensional $H^1$ Balls

Quantitative Birman--Solomjak $L^2$-covering bounds ($\log_2 \mathcal{N}(\nu) \lesssim \nu^{-1}$),
norm closedness, and Rellich--Kondrachov compactness of closed Sobolev balls on $(0, 1) \subset
\mathbb{R}$ for scalar $H^1(0, 1)$ (`TauCeti.W1p`) and vector-valued $W^{1,2}(0, 1; \mathbb{R}^m)$
(`TauCeti.WeakDerivStep`) under standard Lean axioms, via Lipschitz/homothety covering calculus,
uniform-grid integer walk quantization (`MeasureTheory.sobolevIntervalCoveringConst = 84`),
coordinate Parseval identities, reflexivity, and weak sequential compactness.

## Main declarations

* Covering calculus: `Metric.externalCoveringNumber_image_le_of_lipschitzWith`,
  `Metric.coveringNumber_toNNReal_image_le_of_lipschitzOnWith`, `Metric.coveringNumber_smul_set_eq`,
  `Metric.coveringNumber_toNNReal_smul_set_eq`, `Metric.totallyBounded_iff_coveringNumber_lt_top`.
* Scalar $H^1(0, 1)$ covering: `MeasureTheory.sobolevIntervalCoveringConst`,
  `MeasureTheory.externalCoveringNumber_w1pValue_closedBall_unitInterval_lt_top`,
  `MeasureTheory.externalCoveringNumber_w1pValue_closedBall_unitInterval_le`,
  `MeasureTheory.coveringNumber_w1pValue_closedBall_unitInterval_lt_top`,
  `MeasureTheory.coveringNumber_w1pValue_closedBall_unitInterval_le`,
  `MeasureTheory.logb_coveringNumber_w1pValue_closedBall_unitInterval_le`.
* Vector $W^{1,2}(0, 1; \mathbb{R}^m)$ coordinates, reflexivity, covering & compactness:
  `TauCeti.WeakDerivStep.sum_norm_coordinatesL_sq`, `TauCeti.WeakDerivStep.norm_coordinatesL_le`,
  `MeasureTheory.surjective_inclusionInDoubleDual_weakDerivStep`, `MeasureTheory.w12BallInL2`,
  `MeasureTheory.coveringNumber_w12BallInL2_le`, `MeasureTheory.logb_coveringNumber_w12BallInL2_le`,
  `MeasureTheory.isClosed_w12BallInL2`, `MeasureTheory.isCompact_w12BallInL2`,
  `MeasureTheory.exists_nonconst_mem_w12BallInL2`,
  `MeasureTheory.exists_mem_closedBall_notMem_w12BallInL2`.

## References

* Olena Melnikov, Johannes Milz, *Convergence Rates for Ensemble-Based Solutions to Optimal
  Control of Uncertain Dynamical Systems*, arXiv:2407.18182 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Metric Covering-Number Calculus -/

namespace Metric

section CoveringCalculus

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pushing an external cover forward along a globally $K$-Lipschitz map scales external covering
radii by $K$. -/
theorem externalCoveringNumber_image_le_of_lipschitzWith {K ε : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzWith K f) :
    externalCoveringNumber (K * ε) (f '' A) ≤ externalCoveringNumber ε A := by
  refine le_iInf₂ fun C hC_cov ↦ ?_
  have himg_cov : IsCover (K * ε) (f '' A) (f '' C) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC_cov ⊢
    rintro _ ⟨a, haA, rfl⟩
    rcases mem_iUnion₂.mp (hC_cov haA) with ⟨c, hcC, hac⟩
    refine mem_iUnion₂.mpr ⟨f c, mem_image_of_mem f hcC, ?_⟩
    rw [mem_closedBall, NNReal.coe_mul]; rw [mem_closedBall] at hac
    exact (hf.dist_le_mul a c).trans (mul_le_mul_of_nonneg_left hac K.coe_nonneg)
  exact himg_cov.externalCoveringNumber_le_encard.trans (encard_image_le f C)

/-- Real-radius corollary of `Metric.coveringNumber_image_le_of_lipschitzOnWith` for `Real.toNNReal`
radii when $0 \le K$. -/
theorem coveringNumber_toNNReal_image_le_of_lipschitzOnWith {K : ℝ} (hK : 0 ≤ K) (ν : ℝ)
    {f : X → Y} {A : Set X} (hf : LipschitzOnWith (Real.toNNReal K) f A) :
    coveringNumber (Real.toNNReal (K * ν)) (f '' A) ≤ coveringNumber (Real.toNNReal ν) A := by
  rw [Real.toNNReal_mul hK]; exact coveringNumber_image_le_of_lipschitzOnWith hf

/-- Positive scalar dilation in a real seminormed space scales internal covering radii identically:
the $(r \varepsilon)$-covering number of $r \cdot A$ equals the $\varepsilon$-covering number of
$A$. -/
theorem coveringNumber_smul_set_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (ε : ℝ≥0) (A : Set E) :
    coveringNumber (Real.toNNReal r * ε) (r • A) = coveringNumber ε A := by
  have hlip_r : LipschitzOnWith (Real.toNNReal r) (fun x : E ↦ r • x) A :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.coe_toNNReal r hr.le, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
  have hlip_inv : LipschitzOnWith (Real.toNNReal r⁻¹) (fun x : E ↦ r⁻¹ • x) (r • A) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.coe_toNNReal r⁻¹ (inv_pos.mpr hr).le, dist_eq_norm, dist_eq_norm, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have himg_r : (fun x : E ↦ r • x) '' A = r • A := rfl
  have himg_inv : (fun x : E ↦ r⁻¹ • x) '' (r • A) = A := by
    ext x; simp only [mem_image, mem_smul_set]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ by rw [← hxy, inv_smul_smul₀ hr.ne']; exact hy,
      fun hx ↦ ⟨r • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hr.ne' x⟩⟩
  refine le_antisymm
    (by simpa only [himg_r] using coveringNumber_image_le_of_lipschitzOnWith hlip_r (ε := ε)) ?_
  have hmul : Real.toNNReal r⁻¹ * (Real.toNNReal r * ε) = ε := by
    rw [← mul_assoc, ← Real.toNNReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne',
      Real.toNNReal_one, one_mul]
  have h := coveringNumber_image_le_of_lipschitzOnWith hlip_inv (ε := Real.toNNReal r * ε)
  rwa [hmul, himg_inv] at h

/-- Real-radius positive homothety invariance of internal covering numbers on a real seminormed
space. -/
theorem coveringNumber_toNNReal_smul_set_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (ν : ℝ) (A : Set E) :
    coveringNumber (Real.toNNReal (r * ν)) (r • A) = coveringNumber (Real.toNNReal ν) A := by
  rw [Real.toNNReal_mul hr.le, coveringNumber_smul_set_eq hr]

/-- A subset of a pseudometric space is totally bounded if and only if its internal covering number
is finite at every positive real radius. -/
theorem totallyBounded_iff_coveringNumber_lt_top {A : Set X} :
    TotallyBounded A ↔ ∀ ν : ℝ, 0 < ν → coveringNumber (Real.toNNReal ν) A < ⊤ := by
  rw [Metric.totallyBounded_iff]
  constructor
  · intro hA ν hν
    obtain ⟨t, ht_fin, ht_sub⟩ := hA (ν / 2) (half_pos hν)
    have hcov : IsCover (Real.toNNReal (ν / 2)) A t := by
      rw [isCover_iff_subset_iUnion_closedBall]; intro a ha
      rcases mem_iUnion₂.mp (ht_sub ha) with ⟨y, hyt, hay⟩
      refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
      rw [mem_closedBall, Real.coe_toNNReal _ (half_pos hν).le]; exact (mem_ball.mp hay).le
    have htwo : Real.toNNReal ν = 2 * Real.toNNReal (ν / 2) := by
      ext; simp [Real.coe_toNNReal _ hν.le, Real.coe_toNNReal _ (half_pos hν).le]; ring
    rw [htwo]
    exact (coveringNumber_two_mul_le_externalCoveringNumber _ A).trans_lt <|
      hcov.externalCoveringNumber_le_encard.trans_lt ht_fin.encard_lt_top
  · intro h ε hε
    obtain ⟨C, _, hC_fin, hC_cov, _⟩ :=
      exists_set_encard_eq_coveringNumber (h (ε / 2) (half_pos hε)).ne
    refine ⟨C, hC_fin, ?_⟩
    rw [isCover_iff_subset_iUnion_closedBall] at hC_cov; intro a ha
    rcases mem_iUnion₂.mp (hC_cov ha) with ⟨c, hcC, hac⟩
    refine mem_iUnion₂.mpr ⟨c, hcC, ?_⟩
    rw [mem_ball]; rw [mem_closedBall, Real.coe_toNNReal _ (half_pos hε).le] at hac; linarith

end CoveringCalculus

end Metric

/-! ### 2. Scalar 1D Birman--Solomjak $H^1(0, 1) \hookrightarrow L^2(0, 1)$ Covering Bound -/

namespace MeasureTheory

/-- Explicit universal covering constant `84` governing both the scalar $H^1(0, 1) \hookrightarrow
L^2(0, 1)$ and vector-valued $W^{1,2}(0, 1; \mathbb{R}^m) \hookrightarrow L^2(0, 1; \mathbb{R}^m)$
metric entropy bounds. -/
def sobolevIntervalCoveringConst : ℝ := 84

/-- Unfolding identity for `MeasureTheory.sobolevIntervalCoveringConst`. -/
theorem sobolevIntervalCoveringConst_def : sobolevIntervalCoveringConst = 84 := by
  unfold sobolevIntervalCoveringConst; rfl

/-- Strict positivity of `MeasureTheory.sobolevIntervalCoveringConst`. -/
theorem sobolevIntervalCoveringConst_pos : 0 < sobolevIntervalCoveringConst := by
  rw [sobolevIntervalCoveringConst_def]; norm_num

/-- Nonnegativity of `MeasureTheory.sobolevIntervalCoveringConst`. -/
theorem sobolevIntervalCoveringConst_nonneg : 0 ≤ sobolevIntervalCoveringConst :=
  sobolevIntervalCoveringConst_pos.le

open TauCeti (W1p)
open TauCeti.W1p
local instance instIsFiniteMeasureUnitOpens : IsFiniteMeasure
    (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private abbrev μ₀₁_s : Measure ℝ :=
  volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)

private lemma toNNReal_eq_two_mul_half {ν : ℝ} (hν : 0 < ν) :
    Real.toNNReal ν = 2 * Real.toNNReal (ν / 2) := by
  ext; simp [Real.coe_toNNReal _ hν.le, Real.coe_toNNReal _ (half_pos hν).le]; ring

private def consNat {m : ℕ} (x : ℕ) (v : Fin m → ℕ) (i : Fin (m + 1)) : ℕ := Fin.cases x v i

private def boundedNatTuples : (m : ℕ) → ℕ → Set (Fin m → ℕ)
  | 0, _ => {0}
  | m + 1, B => ⋃ x ∈ Finset.range (B + 1), consNat x '' boundedNatTuples m (B - x)

private lemma finite_boundedNatTuples (m B : ℕ) : (boundedNatTuples m B).Finite := by
  induction m generalizing B with
  | zero => exact finite_singleton 0
  | succ m ih =>
    exact (Finset.range (B + 1)).finite_toSet.biUnion fun x _ ↦ (ih (B - x)).image _

private lemma mem_boundedNatTuples {m B : ℕ} {v : Fin m → ℕ} (hv : ∑ i : Fin m, v i ≤ B) :
    v ∈ boundedNatTuples m B := by
  induction m generalizing B with
  | zero => rw [Subsingleton.elim v 0]; exact mem_singleton 0
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hv
    refine mem_iUnion₂.mpr ⟨v 0, Finset.mem_range.mpr (by omega), Fin.tail v,
      ih (by simp only [Fin.tail]; omega), ?_⟩
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma sum_two_pow_range_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma encard_boundedNatTuples_le (m B : ℕ) :
    (boundedNatTuples m B).encard ≤ ((2 ^ (m + B) : ℕ) : ℕ∞) := by
  induction m generalizing B with
  | zero =>
    rw [boundedNatTuples, Set.encard_singleton]
    exact_mod_cast Nat.one_le_two_pow
  | succ m ih =>
    rw [boundedNatTuples]
    have h1 := Finset.set_encard_biUnion_le (Finset.range (B + 1))
      (fun x ↦ consNat x '' boundedNatTuples m (B - x))
    have h2 : ∑ x ∈ Finset.range (B + 1), (consNat x '' boundedNatTuples m (B - x)).encard ≤
        ∑ x ∈ Finset.range (B + 1), ((2 ^ (m + (B - x)) : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun x _ ↦ (Set.encard_image_le _ _).trans (ih (B - x))
    have h3 : ∑ x ∈ Finset.range (B + 1), 2 ^ (m + (B - x)) ≤ 2 ^ (m + 1 + B) := calc
      ∑ x ∈ Finset.range (B + 1), 2 ^ (m + (B - x))
          = ∑ k ∈ Finset.range (B + 1), 2 ^ (m + k) := by
            simpa only [Nat.add_sub_cancel] using
              Finset.sum_range_reflect (fun k ↦ 2 ^ (m + k)) (B + 1)
      _ = 2 ^ m * ∑ k ∈ Finset.range (B + 1), 2 ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add 2 m k
      _ ≤ 2 ^ m * 2 ^ (B + 1) := Nat.mul_le_mul_left _ (sum_two_pow_range_lt (B + 1)).le
      _ = 2 ^ (m + 1 + B) := by rw [← pow_add]; ring_nf
    refine (h1.trans h2).trans ?_
    rw [← Nat.cast_sum]; exact_mod_cast h3

private def signedIntTuple {m : ℕ} (v : Fin m → ℕ) (s : Fin m → Bool) (i : Fin m) : ℤ :=
  if s i then (v i : ℤ) else -(v i : ℤ)

private def boolTuplesSet (m : ℕ) : Set (Fin m → Bool) :=
  ((Finset.univ : Finset (Fin m → Bool)) : Set (Fin m → Bool))

private def boundedIntTuples (m B : ℕ) : Set (Fin m → ℤ) :=
  (fun p : (Fin m → ℕ) × (Fin m → Bool) ↦ signedIntTuple p.1 p.2) ''
    (boundedNatTuples m B ×ˢ boolTuplesSet m)

private lemma finite_boundedIntTuples (m B : ℕ) : (boundedIntTuples m B).Finite :=
  ((finite_boundedNatTuples m B).prod (Finset.univ.finite_toSet)).image _

private lemma mem_boundedIntTuples {m B : ℕ} {d : Fin m → ℤ}
    (hd : ∑ i : Fin m, (d i).natAbs ≤ B) : d ∈ boundedIntTuples m B := by
  refine ⟨(fun i ↦ (d i).natAbs, fun i ↦ decide (0 ≤ d i)),
    ⟨mem_boundedNatTuples hd, Finset.mem_coe.mpr (Finset.mem_univ _)⟩, ?_⟩
  ext i; simp only [signedIntTuple, decide_eq_true_eq]
  split_ifs with h
  · exact Int.natAbs_of_nonneg h
  · push Not at h; have := Int.ofNat_natAbs_of_nonpos h.le; omega

private lemma encard_boundedIntTuples_le (m B : ℕ) :
    (boundedIntTuples m B).encard ≤ ((2 ^ (2 * m + B) : ℕ) : ℕ∞) := by
  have hbool : (boolTuplesSet m).encard = ((2 ^ m : ℕ) : ℕ∞) := by
    rw [boolTuplesSet, Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  calc
    (boundedIntTuples m B).encard
        ≤ (boundedNatTuples m B ×ˢ boolTuplesSet m).encard := Set.encard_image_le _ _
    _ = (boundedNatTuples m B).encard * (boolTuplesSet m).encard := Set.encard_prod
    _ ≤ ((2 ^ (m + B) : ℕ) : ℕ∞) * ((2 ^ m : ℕ) : ℕ∞) := by
          rw [hbool]; exact mul_le_mul' (encard_boundedNatTuples_le m B) le_rfl
    _ = ((2 ^ (2 * m + B) : ℕ) : ℕ∞) := by rw [← Nat.cast_mul, ← pow_add]; ring_nf

private lemma four_mul_add_one_le_two_pow {N : ℕ} (hN : 1 ≤ N) : 4 * N + 1 ≤ 2 ^ (3 * N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (3 * (1 + (k + 1))) = 8 * 2 ^ (3 * (1 + k)) := by
      rw [show 3 * (1 + (k + 1)) = 3 + 3 * (1 + k) by ring, pow_add]; norm_num
    rw [hpow]; omega

private def walkLevel {N : ℕ} (k₀ : ℤ) (d : Fin N → ℤ) (j : Fin N) : ℝ :=
  ((k₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < j.val), d r : ℤ) : ℝ) / (N : ℝ)

private def stepPanel (N : ℕ) (j : Fin N) : Set ℝ :=
  Ico ((j.val : ℝ) / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (N : ℝ))

private def stepApproxLp (N : ℕ) (w : Fin N → ℝ) : Lp ℝ 2 μ₀₁_s :=
  ∑ j : Fin N, indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (stepPanel N j))
    (measure_ne_top _ _) (w j)

private def initLevelSet (N : ℕ) : Set ℤ :=
  ((Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) : Set ℤ)

private def walkIdxSet (N : ℕ) : Set (ℤ × (Fin N → ℤ)) :=
  initLevelSet N ×ˢ boundedIntTuples N (2 * N)

private def quantizedWalkSet (N : ℕ) : Set (Lp ℝ 2 μ₀₁_s) :=
  (fun p : ℤ × (Fin N → ℤ) ↦ stepApproxLp N (walkLevel p.1 p.2)) '' walkIdxSet N

private lemma finite_quantizedWalkSet (N : ℕ) : (quantizedWalkSet N).Finite :=
  ((Finset.Icc _ _).finite_toSet.prod (finite_boundedIntTuples N (2 * N))).image _

private lemma encard_walkIdxSet_le {N : ℕ} (hN : 1 ≤ N) :
    (walkIdxSet N).encard ≤ ((2 ^ (7 * N) : ℕ) : ℕ∞) := by
  have hIcc : (initLevelSet N).encard = ((4 * N + 1 : ℕ) : ℕ∞) := by
    rw [initLevelSet, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
    exact_mod_cast (by omega : (2 * (N : ℤ) + 1 - -(2 * (N : ℤ))).toNat = 4 * N + 1)
  have hIcc_le : (initLevelSet N).encard ≤ ((2 ^ (3 * N) : ℕ) : ℕ∞) := by
    rw [hIcc]; exact_mod_cast four_mul_add_one_le_two_pow hN
  calc
    (walkIdxSet N).encard = (initLevelSet N).encard * (boundedIntTuples N (2 * N)).encard :=
      Set.encard_prod
    _ ≤ ((2 ^ (3 * N) : ℕ) : ℕ∞) * ((2 ^ (2 * N + 2 * N) : ℕ) : ℕ∞) :=
      mul_le_mul' hIcc_le (encard_boundedIntTuples_le N (2 * N))
    _ = ((2 ^ (7 * N) : ℕ) : ℕ∞) := by rw [← Nat.cast_mul, ← pow_add]; ring_nf

private lemma stepApproxLp_ae_eq (N : ℕ) (w : Fin N → ℝ) :
    (stepApproxLp N w : ℝ → ℝ) =ᵐ[μ₀₁_s]
      fun t ↦ ∑ j : Fin N, (stepPanel N j).indicator (fun _ ↦ w j) t := by
  unfold stepApproxLp
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin N ↦
      indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (stepPanel N j))
        (measure_ne_top _ _) (w j)),
    ae_all_iff.mpr (fun j : Fin N ↦ indicatorConstLp_coeFn (μ := μ₀₁_s)
      (p := 2) (hs := measurableSet_Ico) (hμs := measure_ne_top _ _) (c := w j))]
    with t hsum hind
  rw [hsum]; exact Finset.sum_congr rfl fun j _ ↦ hind j

private lemma sum_stepPanel_indicator_of_mem {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (j : Fin N)
    {t : ℝ} (ht : t ∈ Ioo ((j.val : ℝ) / (N : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (N : ℝ))) :
    ∑ i : Fin N, (stepPanel N i).indicator (fun _ ↦ w i) t = w j := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem (show t ∈ stepPanel N j from ⟨ht.1.le, ht.2⟩) _
  · intro i _ hij
    refine indicator_of_notMem (fun hti ↦ hij ?_) _
    have hj1 : j.val < i.val + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp (ht.1.trans hti.2)
    have hi1 : i.val < j.val + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp (lt_of_le_of_lt hti.1 ht.2)
    exact Fin.ext (by omega)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma walk_telescope {N : ℕ} (k : Fin (N + 1) → ℤ) (j : Fin N) :
    k 0 + ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < j.val), (k r.succ - k r.castSucc) =
      k j.castSucc := by
  obtain ⟨m, hm⟩ := j
  have hrec : ∀ n : ℕ, (hn : n ≤ N) →
      k 0 + ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < n),
        (k r.succ - k r.castSucc) = k ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n hn
    induction n with
    | zero =>
      have hempty : Finset.univ.filter (fun r : Fin N ↦ r.val < 0) = ∅ := by ext r; simp
      rw [hempty, Finset.sum_empty, add_zero]; rfl
    | succ n ih =>
      have hn_lt : n < N := Nat.lt_of_succ_le hn
      let r₀ : Fin N := ⟨n, hn_lt⟩
      have hsplit : Finset.univ.filter (fun r : Fin N ↦ r.val < n + 1) =
          insert r₀ (Finset.univ.filter (fun r : Fin N ↦ r.val < n)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r₀,
          Fin.ext_iff]; omega
      have hnotmem : r₀ ∉ Finset.univ.filter (fun r : Fin N ↦ r.val < n) := by simp [r₀]
      rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc, add_comm (k 0), add_assoc, ih hn_lt.le]
      have hcs : r₀.castSucc = ⟨n, Nat.lt_succ_of_le hn_lt.le⟩ := rfl
      have hsu : r₀.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      rw [hcs, hsu]; ring
  exact hrec m hm.le

private lemma sq_intervalIntegral_le_panel {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hab : a < b) {g : ℝ → ℝ}
    (hg_abs : IntervalIntegrable (fun r ↦ |g r|) volume a b)
    (hg_sq : IntervalIntegrable (fun r ↦ g r ^ 2) volume a b) :
    (∫ r in a..t, g r) ^ 2 ≤ (b - a) * ∫ r in a..b, g r ^ 2 := by
  set h := b - a
  have hh : 0 < h := sub_pos.mpr hab
  set I := |∫ r in a..t, g r|
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl htb
  have hg_abs_at : IntervalIntegrable (fun r ↦ |g r|) volume a t := hg_abs.mono_set hsub
  have hg_sq_at : IntervalIntegrable (fun r ↦ g r ^ 2) volume a t := hg_sq.mono_set hsub
  have hI_le : I ≤ ∫ r in a..t, |g r| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := g) hat
  have hconst_at : IntervalIntegrable (fun _ : ℝ ↦ (I / h) ^ 2) volume a t :=
    intervalIntegrable_const
  have hmono_pt : ∫ r in a..t, 2 * (I / h) * |g r| ≤
      ∫ r in a..t, (g r ^ 2 + (I / h) ^ 2) :=
    intervalIntegral.integral_mono_on hat (hg_abs_at.const_mul (2 * (I / h)))
      (hg_sq_at.add hconst_at) fun r _ ↦ by nlinarith [sq_nonneg (|g r| - I / h), sq_abs (g r)]
  have hlin : 2 * (I ^ 2 / h) ≤ ∫ r in a..t, (g r ^ 2 + (I / h) ^ 2) := by
    calc 2 * (I ^ 2 / h) = 2 * (I / h) * I := by ring
      _ ≤ 2 * (I / h) * ∫ r in a..t, |g r| := mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = ∫ r in a..t, 2 * (I / h) * |g r| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ r in a..t, (g r ^ 2 + (I / h) ^ 2) := hmono_pt
  rw [intervalIntegral.integral_add hg_sq_at hconst_at, intervalIntegral.integral_const,
    smul_eq_mul] at hlin
  have hsq_mono : ∫ r in a..t, g r ^ 2 ≤ ∫ r in a..b, g r ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hat htb
      (Eventually.of_forall fun r ↦ sq_nonneg (g r)) hg_sq
  have hta_le : t - a ≤ h := by simp only [h]; linarith
  have hlen : (t - a) * (I / h) ^ 2 ≤ I ^ 2 / h := by
    calc (t - a) * (I / h) ^ 2 ≤ h * (I / h) ^ 2 :=
          mul_le_mul_of_nonneg_right hta_le (sq_nonneg _)
      _ = I ^ 2 / h := by
          rw [eq_div_iff hh.ne', div_pow, mul_right_comm, ← sq,
            mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]
  rw [(sq_abs _).symm, mul_comm h]
  exact (div_le_iff₀ hh).mp (by linarith)

private lemma sum_panel_integral_eq {N : ℕ} (hN : 0 < N) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 1) :
    (∑ j : Fin N, ∫ t in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)), F t) =
      ∫ t in (0 : ℝ)..1, F t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F t) N]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (n := N) fun k hk ↦ by
      refine hF.mono_set ?_
      rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le),
        Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by positivity) ((div_le_one hN_pos).mpr (by exact_mod_cast hk))
  simpa only [Nat.cast_zero, zero_div, div_self hN_pos.ne'] using h

private lemma norm_sub_stepApproxLp_le_two_div {N : ℕ} (hN : 1 ≤ N)
    {u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2} (hu : ‖u‖ ≤ 1) :
    ∃ g ∈ quantizedWalkSet N, ‖value u - g‖ ≤ 2 / (N : ℝ) := by
  have hN_pos_nat : 0 < N := hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  let f : C(Icc (0 : ℝ) 1, ℝ) := intervalRepresentativeL zero_lt_one u
  let node : Fin (N + 1) → Icc (0 : ℝ) 1 := fun j ↦
    ⟨(j.val : ℝ) / (N : ℝ),
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩⟩
  let a : Fin (N + 1) → ℝ := fun j ↦ f (node j)
  let k : Fin (N + 1) → ℤ := fun j ↦ Int.floor ((N : ℝ) * a j)
  let d : Fin N → ℤ := fun j ↦ k j.succ - k j.castSucc
  have ha_abs : ∀ j : Fin (N + 1), |a j| ≤ 2 := fun j ↦ by
    have h1 := abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one u (node j)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [sub_zero, TauCeti.sobolevIntervalConst_one] at h1
    exact h1.trans (by nlinarith [norm_nonneg u])
  have hk0_mem : k 0 ∈ initLevelSet N := by
    have ha0 := abs_le.mp (ha_abs 0)
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; nlinarith),
      Int.floor_le_iff.mpr (by push_cast; nlinarith)⟩)
  have hg_sq_int : IntegrableOn (fun r ↦ gradient u r ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (gradient u)).integrable_sq
  have hg_sq_ivl : IntervalIntegrable (fun r ↦ gradient u r ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]; exact hg_sq_int
  have hg_abs_int : IntegrableOn (fun r ↦ |gradient u r|) (Ioo (0 : ℝ) 1) volume := by
    change Integrable (fun r ↦ ‖gradient u r‖) μ₀₁_s
    exact ((Lp.memLp (gradient u)).integrable one_le_two).norm
  have hg_abs_ivl : IntervalIntegrable (fun r ↦ |gradient u r|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]; exact hg_abs_int
  have hint_abs_le_one : ∫ r in (0 : ℝ)..1, |gradient u r| ≤ 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hfin : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hdom : IntegrableOn (fun r ↦ (gradient u r ^ 2 + 1) / 2) (Ioo (0 : ℝ) 1) volume :=
      (hg_sq_int.add (integrableOn_const hfin)).div_const 2
    have hmono := setIntegral_mono_on hg_abs_int hdom measurableSet_Ioo fun r _ ↦ by
      nlinarith [sq_nonneg (|gradient u r| - 1), sq_abs (gradient u r)]
    rw [integral_div, integral_add hg_sq_int (integrableOn_const hfin), setIntegral_const,
      smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, mul_one] at hmono
    have hgsq : ∫ r in Ioo (0 : ℝ) 1, gradient u r ^ 2 = ‖gradient u‖ ^ 2 := by
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
        integral_norm_gradient_sq_eq_norm_gradient_sq u
    have hgnorm : ‖gradient u‖ ≤ 1 := (norm_gradient_le u).trans hu
    nlinarith [norm_nonneg (gradient u)]
  have hsum_diff : ∑ j : Fin N, |a j.succ - a j.castSucc| ≤ 1 := by
    have hpanel : ∀ j : Fin N, |a j.succ - a j.castSucc| ≤
        ∫ r in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)), |gradient u r| := by
      intro j
      have hle : (j.val : ℝ) / (N : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) hN_pos.le
      have hftc := integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u
        (node j.castSucc) (node j.succ)
      change ∫ r in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)), gradient u r =
        a j.succ - a j.castSucc at hftc
      rw [← hftc]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := gradient u) hle
    exact (Finset.sum_le_sum fun j _ ↦ hpanel j).trans
      ((sum_panel_integral_eq hN_pos_nat hg_abs_ivl).trans_le hint_abs_le_one)
  have hd_mem : d ∈ boundedIntTuples N (2 * N) := by
    refine mem_boundedIntTuples ?_
    have hpt : ∀ j : Fin N, ((d j).natAbs : ℝ) ≤ (N : ℝ) * |a j.succ - a j.castSucc| + 1 := by
      intro j
      have h1 := Int.floor_le ((N : ℝ) * a j.succ)
      have h2 := Int.lt_floor_add_one ((N : ℝ) * a j.succ)
      have h3 := Int.floor_le ((N : ℝ) * a j.castSucc)
      have h4 := Int.lt_floor_add_one ((N : ℝ) * a j.castSucc)
      have hd_cast : ((d j).natAbs : ℝ) = |(k j.succ : ℝ) - (k j.castSucc : ℝ)| := by
        rw [← Int.cast_sub]
        rcases le_total 0 (d j) with hnn | hnp
        · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn, abs_of_nonneg (by exact_mod_cast hnn)]
        · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hnp, Int.cast_neg,
            abs_of_nonpos (by exact_mod_cast hnp)]
      rw [hd_cast, ← abs_of_pos hN_pos, ← abs_mul, mul_sub]
      rcases le_total ((N : ℝ) * a j.succ - (N : ℝ) * a j.castSucc) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg, abs_le]; constructor <;> linarith
      · rw [abs_of_nonneg hpos, abs_le]; constructor <;> linarith
    have hsum_real : ((∑ j : Fin N, (d j).natAbs : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast
      calc ∑ j : Fin N, ((d j).natAbs : ℝ)
          ≤ ∑ j : Fin N, ((N : ℝ) * |a j.succ - a j.castSucc| + 1) :=
            Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (N : ℝ) * (∑ j : Fin N, |a j.succ - a j.castSucc|) + (N : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_one]
        _ ≤ 2 * (N : ℝ) := by nlinarith
    exact Nat.cast_le.mp hsum_real
  let w : Fin N → ℝ := walkLevel (k 0) d
  refine ⟨stepApproxLp N w, ⟨(k 0, d), ⟨hk0_mem, hd_mem⟩, rfl⟩, ?_⟩
  have hw_eq : ∀ j : Fin N, w j = (k j.castSucc : ℝ) / (N : ℝ) := fun j ↦ by
    simp only [w, walkLevel, d, walk_telescope k j]
  have hw_err : ∀ j : Fin N, |a j.castSucc - w j| ≤ 1 / (N : ℝ) := fun j ↦ by
    rw [hw_eq j, show a j.castSucc - (k j.castSucc : ℝ) / (N : ℝ) =
      ((N : ℝ) * a j.castSucc - (k j.castSucc : ℝ)) / (N : ℝ) by field_simp,
      abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    rw [abs_le]; constructor <;> linarith [Int.floor_le ((N : ℝ) * a j.castSucc),
      Int.lt_floor_add_one ((N : ℝ) * a j.castSucc)]
  let fext : ℝ → ℝ := fun t ↦ f (projIcc 0 1 zero_le_one t)
  let stepFn : ℝ → ℝ := fun t ↦ ∑ j : Fin N, (stepPanel N j).indicator (fun _ ↦ w j) t
  have hfext_cont : Continuous fext := f.continuous.comp continuous_projIcc
  have hstep_meas : Measurable stepFn :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator measurableSet_Ico
  have hdiff_ae : (value u - stepApproxLp N w : Lp ℝ 2 μ₀₁_s)
      =ᵐ[μ₀₁_s] fun t ↦ fext t - stepFn t := by
    filter_upwards [Lp.coeFn_sub (value u) (stepApproxLp N w),
      value_ae_eq_intervalRepresentativeL zero_lt_one u, stepApproxLp_ae_eq N w] with t hsub hv hs
    rw [hsub, Pi.sub_apply, hv, hs]
  have hnorm_sq : ‖value u - stepApproxLp N w‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, (fext t - stepFn t) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    change ∫ x in Ioo (0 : ℝ) 1, ‖(value u - stepApproxLp N w : Lp ℝ 2 μ₀₁_s) x‖ ^ 2 = _
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with t ht; rw [ht, Real.norm_eq_abs, sq_abs]
  have hdiff_sq_ivl : IntervalIntegrable (fun t ↦ (fext t - stepFn t) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      ((hfext_cont.aestronglyMeasurable.sub hstep_meas.aestronglyMeasurable).pow 2)
      ((‖f‖ + ∑ j : Fin N, |w j|) ^ 2) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hf_t : |fext t| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
    have hs_t : |stepFn t| ≤ ∑ j : Fin N, |w j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        by_cases h : t ∈ stepPanel N j <;> simp [h])
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hf_t hs_t)) 2
  have hpanel_err : ∀ j : Fin N,
      ∫ t in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)),
        (fext t - stepFn t) ^ 2 ≤
      (2 / (N : ℝ) ^ 2) *
        (∫ r in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)),
          gradient u r ^ 2) + 2 / (N : ℝ) ^ 3 := by
    intro j
    set s_j := (j.val : ℝ) / (N : ℝ)
    set t_j := ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)
    have hs_nn : 0 ≤ s_j := by positivity
    have ht_le1 : t_j ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast j.isLt)
    have hlen : t_j - s_j = 1 / (N : ℝ) := by simp only [s_j, t_j]; push_cast; ring
    have hlt_panel : s_j < t_j := by linarith [div_pos zero_lt_one hN_pos]
    have hsub_uIcc : Set.uIcc s_j t_j ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hlt_panel.le, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hs_nn ht_le1
    have hcongr_panel : ∫ t in s_j..t_j, (fext t - stepFn t) ^ 2 =
        ∫ t in s_j..t_j, (fext t - w j) ^ 2 := by
      rw [intervalIntegral.integral_of_le hlt_panel.le,
        intervalIntegral.integral_of_le hlt_panel.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      change (fext t - ∑ i : Fin N, (stepPanel N i).indicator (fun _ ↦ w i) t) ^ 2 = _
      rw [sum_stepPanel_indicator_of_mem hN_pos_nat w j ht]
    rw [hcongr_panel]
    set G_j := ∫ r in s_j..t_j, gradient u r ^ 2
    have hpt_panel : ∀ t ∈ Icc s_j t_j,
        (fext t - w j) ^ 2 ≤ (2 / (N : ℝ)) * G_j + 2 / (N : ℝ) ^ 2 := by
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hs_nn.trans ht.1, ht.2.trans ht_le1⟩
      have hfext_t : fext t = f ⟨t, ht01⟩ := by simp only [fext, projIcc_of_mem zero_le_one ht01]
      have hftc := integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u
        (node j.castSucc) ⟨t, ht01⟩
      change ∫ r in s_j..t, gradient u r = f ⟨t, ht01⟩ - a j.castSucc at hftc
      have hcs := sq_intervalIntegral_le_panel ht.1 ht.2 hlt_panel
        (hg_abs_ivl.mono_set hsub_uIcc) (hg_sq_ivl.mono_set hsub_uIcc)
      rw [hlen, hftc] at hcs
      have hquant_sq : (a j.castSucc - w j) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
        simpa only [sq_abs, one_pow, div_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw_err j) 2
      calc (fext t - w j) ^ 2 = ((f ⟨t, ht01⟩ - a j.castSucc) + (a j.castSucc - w j)) ^ 2 := by
            rw [hfext_t]; ring
        _ ≤ 2 * (f ⟨t, ht01⟩ - a j.castSucc) ^ 2 + 2 * (a j.castSucc - w j) ^ 2 := by
            nlinarith [sq_nonneg ((f ⟨t, ht01⟩ - a j.castSucc) - (a j.castSucc - w j))]
        _ ≤ 2 * ((1 / (N : ℝ)) * G_j) + 2 * (1 / (N : ℝ) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs zero_le_two)
              (mul_le_mul_of_nonneg_left hquant_sq zero_le_two)
        _ = (2 / (N : ℝ)) * G_j + 2 / (N : ℝ) ^ 2 := by ring
    have hcont_lhs : IntervalIntegrable (fun t ↦ (fext t - w j) ^ 2) volume s_j t_j :=
      ((hfext_cont.sub continuous_const).pow 2).intervalIntegrable s_j t_j
    have hmono := intervalIntegral.integral_mono_on hlt_panel.le hcont_lhs
      intervalIntegrable_const (fun t ht ↦ hpt_panel t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hmono
    exact hmono.trans_eq (by ring)
  have hgsq_le_one : ∫ r in (0 : ℝ)..1, gradient u r ^ 2 ≤ 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hgsq : ∫ r in Ioo (0 : ℝ) 1, gradient u r ^ 2 = ‖gradient u‖ ^ 2 := by
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
        integral_norm_gradient_sq_eq_norm_gradient_sq u
    rw [hgsq]; have hgnorm : ‖gradient u‖ ≤ 1 := (norm_gradient_le u).trans hu
    nlinarith [norm_nonneg (gradient u)]
  have htotal_sq : ‖value u - stepApproxLp N w‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
    rw [hnorm_sq, ← sum_panel_integral_eq hN_pos_nat hdiff_sq_ivl]
    calc
      ∑ j : Fin N, ∫ t in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)),
          (fext t - stepFn t) ^ 2
          ≤ ∑ j : Fin N, ((2 / (N : ℝ) ^ 2) *
              (∫ r in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)),
                gradient u r ^ 2) + 2 / (N : ℝ) ^ 3) :=
            Finset.sum_le_sum fun j _ ↦ hpanel_err j
      _ = (2 / (N : ℝ) ^ 2) *
            (∑ j : Fin N,
              ∫ r in ((j.val : ℝ) / (N : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (N : ℝ)),
                gradient u r ^ 2) + (N : ℝ) * (2 / (N : ℝ) ^ 3) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
      _ = (2 / (N : ℝ) ^ 2) * (∫ r in (0 : ℝ)..1, gradient u r ^ 2) + 2 / (N : ℝ) ^ 2 := by
            rw [sum_panel_integral_eq hN_pos_nat hg_sq_ivl]; field_simp
      _ ≤ (2 / (N : ℝ) ^ 2) * 1 + 2 / (N : ℝ) ^ 2 := by gcongr
      _ = (2 / (N : ℝ)) ^ 2 := by ring
  exact le_of_sq_le_sq htotal_sq (by positivity)

private lemma exists_nat_isCover_value_closedBall {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (S : Set (Lp ℝ 2
        (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)))),
      S.Finite ∧ S.encard ≤ (M : ℕ∞) ∧
      Metric.IsCover (Real.toNNReal ε)
        (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1) S ∧
      (M : ℝ) ≤ (2 : ℝ) ^ ((MeasureTheory.sobolevIntervalCoveringConst / 4) / ε) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, {0}, finite_singleton 0, by simp, ?_, ?_⟩
    · rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨u, hu, rfl⟩
      refine mem_iUnion₂.mpr ⟨0, mem_singleton 0, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal ε hε.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      exact (norm_value_le u).trans (hu.trans hε1)
    · rw [Nat.cast_one]
      exact Real.one_le_rpow one_le_two
        (div_nonneg (div_nonneg MeasureTheory.sobolevIntervalCoveringConst_nonneg (by norm_num))
          hε.le)
  · push Not at hε1
    let N : ℕ := max 1 (Nat.ceil (2 / ε))
    have hN1 : 1 ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hceil_le : 2 / ε ≤ (N : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / ε)))
    have htwo_div_le : 2 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN_pos]; exact ((div_le_iff₀ hε).mp hceil_le).trans_eq (mul_comm _ _)
    refine ⟨2 ^ (7 * N), quantizedWalkSet N, finite_quantizedWalkSet N, ?_, ?_, ?_⟩
    · exact (Set.encard_image_le _ _).trans (encard_walkIdxSet_le hN1)
    · rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      obtain ⟨g, hgS, hdist⟩ := norm_sub_stepApproxLp_le_two_div hN1 hu
      refine mem_iUnion₂.mpr ⟨g, hgS, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, Real.coe_toNNReal ε hε.le]
      exact hdist.trans htwo_div_le
    · have hceil_pos : 1 ≤ Nat.ceil (2 / ε) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hN_lt : (N : ℝ) < 3 / ε := by
        rw [show N = Nat.ceil (2 / ε) from max_eq_right hceil_pos]
        have hlt1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / ε)
        have hone_lt : 1 < 1 / ε := (lt_div_iff₀ hε).mpr (by linarith)
        have hadd : 2 / ε + 1 / ε = 3 / ε := by ring
        linarith
      have h7N : 7 * (N : ℝ) ≤ (MeasureTheory.sobolevIntervalCoveringConst / 4) / ε := by
        rw [MeasureTheory.sobolevIntervalCoveringConst_def]
        have h21 : 7 * (3 / ε) = (84 / 4) / ε := by ring
        linarith
      calc ((2 ^ (7 * N) : ℕ) : ℝ) = (2 : ℝ) ^ (7 * (N : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ ((MeasureTheory.sobolevIntervalCoveringConst / 4) / ε) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two h7N

/-- **Finiteness of external $L^2$-covering numbers of the scalar unit $H^1(0, 1)$ ball** for
every $\varepsilon > 0$. -/
theorem externalCoveringNumber_w1pValue_closedBall_unitInterval_lt_top {ε : ℝ} (hε : 0 < ε) :
    Metric.externalCoveringNumber (Real.toNNReal ε)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1) < ⊤ := by
  obtain ⟨M, S, _, hS_encard, hS_cov, _⟩ := exists_nat_isCover_value_closedBall hε
  exact (hS_cov.externalCoveringNumber_le_encard.trans hS_encard).trans_lt (ENat.natCast_lt_top M)

/-- **Quantitative external $L^2$-covering bound for the scalar unit $H^1(0, 1)$ ball**: for every
$\varepsilon > 0$, $\mathcal{N}_{\mathrm{ext}}(\varepsilon, B_{H^1(0, 1)}) \le
2^{(\varrho / 4) / \varepsilon}$ with `ϱ = MeasureTheory.sobolevIntervalCoveringConst = 84`. -/
theorem externalCoveringNumber_w1pValue_closedBall_unitInterval_le {ε : ℝ} (hε : 0 < ε) :
    ((Metric.externalCoveringNumber (Real.toNNReal ε)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1)).toNat : ℝ) ≤
      (2 : ℝ) ^ ((MeasureTheory.sobolevIntervalCoveringConst / 4) / ε) := by
  obtain ⟨M, S, _, hS_encard, hS_cov, hM_le⟩ := exists_nat_isCover_value_closedBall hε
  have hle := hS_cov.externalCoveringNumber_le_encard.trans hS_encard
  have hnat := (ENat.toNat_le_toNat hle (ENat.natCast_ne_top M)).trans_eq (ENat.toNat_natCast M)
  exact (Nat.cast_le.mpr hnat).trans hM_le

/-- **Finiteness of internal $L^2$-covering numbers of the scalar unit $H^1(0, 1)$ ball** for every
$\nu > 0$. -/
theorem coveringNumber_w1pValue_closedBall_unitInterval_lt_top {ν : ℝ} (hν : 0 < ν) :
    Metric.coveringNumber (Real.toNNReal ν)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1) < ⊤ := by
  rw [toNNReal_eq_two_mul_half hν]
  exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans_lt
    (externalCoveringNumber_w1pValue_closedBall_unitInterval_lt_top (half_pos hν))

/-- **Birman--Solomjak quantitative internal $L^2$-covering bound for the scalar unit $H^1(0, 1)$
ball**: for every $\nu > 0$,
$\mathcal{N}(\nu, B_{H^1(0, 1)}) \le 2^{(\varrho / 2) / \nu}$ with
`ϱ = MeasureTheory.sobolevIntervalCoveringConst = 84`. -/
theorem coveringNumber_w1pValue_closedBall_unitInterval_le {ν : ℝ} (hν : 0 < ν) :
    ((Metric.coveringNumber (Real.toNNReal ν)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1)).toNat : ℝ) ≤
      (2 : ℝ) ^ ((MeasureTheory.sobolevIntervalCoveringConst / 2) / ν) := by
  obtain ⟨M, S, _, hS_encard, hS_cov, hM_le⟩ := exists_nat_isCover_value_closedBall (half_pos hν)
  have hle : Metric.coveringNumber (Real.toNNReal ν)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1) ≤ (M : ℕ∞) := by
    rw [toNNReal_eq_two_mul_half hν]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
      (hS_cov.externalCoveringNumber_le_encard.trans hS_encard)
  have hnat := (ENat.toNat_le_toNat hle (ENat.natCast_ne_top M)).trans_eq (ENat.toNat_natCast M)
  have hexp_eq : (MeasureTheory.sobolevIntervalCoveringConst / 4) / (ν / 2) =
      (MeasureTheory.sobolevIntervalCoveringConst / 2) / ν := by ring
  rw [← hexp_eq]; exact (Nat.cast_le.mpr hnat).trans hM_le

/-- **Binary metric entropy bound for the scalar unit $H^1(0, 1)$ ball**: for every $\nu > 0$,
$\log_2 \mathcal{N}(\nu, B_{H^1(0, 1)}) \le (\varrho / 2) / \nu$. -/
theorem logb_coveringNumber_w1pValue_closedBall_unitInterval_le {ν : ℝ} (hν : 0 < ν) :
    Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν)
      (value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1)).toNat : ℝ) ≤
      (MeasureTheory.sobolevIntervalCoveringConst / 2) / ν := by
  set B₁ := value '' Metric.closedBall (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) 1
  have hv0 : value (0 : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 := map_zero value
  have hpos_enat : 0 < Metric.coveringNumber (Real.toNNReal ν) B₁ :=
    Metric.coveringNumber_pos_iff.mpr ⟨0, 0, Metric.mem_closedBall_self zero_le_one, hv0⟩
  have hpos_nat : 0 < (Metric.coveringNumber (Real.toNNReal ν) B₁).toNat :=
    ENat.toNat_pos hpos_enat.ne' (coveringNumber_w1pValue_closedBall_unitInterval_lt_top hν).ne
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos_nat)).mpr
    (coveringNumber_w1pValue_closedBall_unitInterval_le hν)

end MeasureTheory

/-! ### 3. Vector-Valued Coordinate Norm Identity & Reflexivity (`TauCeti.WeakDerivStep`) -/

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [hs_eq, ← integral_add ha_int hs_int]⟩

private lemma sum_sq_orthonormalBasis_coord {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis ι ℝ F) (v : F) :
    ∑ i : ι, ‖b.toBasis.coord i v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hrepr : ‖v‖ ^ 2 = ‖b.repr v‖ ^ 2 := (b.repr.norm_map v).symm ▸ rfl
  rw [hrepr, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply]

namespace TauCeti.WeakDerivStep

section VectorCoordinates

private lemma norm_apply_one_eq_opNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) : ‖L 1‖ = ‖L‖ := by
  refine le_antisymm (by simpa using L.le_opNorm (1 : ℝ)) ?_
  refine L.opNorm_le_bound (norm_nonneg (L 1)) fun t ↦ ?_
  have ht : L t = t • L 1 := by simpa using L.map_smul t (1 : ℝ)
  rw [ht, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs, mul_comm]

/-- **Parseval coordinate norm identity for 1D vector-valued $H^1$ graph steps**: for any open set
$\Omega \subset \mathbb{R}$, Add-Haar measure $\mu$ on $\mathbb{R}$, finite-dimensional real inner
product space $F$ with orthonormal basis $b$, and
$u \in W^{1,2}(\Omega; F) = \mathrm{WeakDerivStep}\,\mu\,\Omega\,2\,\mathrm{id}$,
the squared Sobolev norms of the scalar coordinate projections sum identically to $\|u\|^2$. -/
theorem sum_norm_coordinatesL_sq {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure ℝ} [μ.IsAddHaarMeasure] {Ω : Opens ℝ}
    (b : OrthonormalBasis ι ℝ F)
    (u : WeakDerivStep μ Ω 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict Ω)))) :
    ∑ i : ι, ‖coordinatesL b.toBasis u i‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsplit : ∀ i : ι, ‖coordinatesL b.toBasis u i‖ ^ 2 =
      ‖W1p.value (coordinatesL b.toBasis u i)‖ ^ 2 +
        ‖W1p.gradient (coordinatesL b.toBasis u i)‖ ^ 2 :=
    fun i ↦ W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq]
  congr 1
  · have hval_int : ∀ i : ι,
        Integrable (fun x ↦ ‖W1p.value (coordinatesL b.toBasis u i) x‖ ^ 2)
          (μ.restrict Ω) := fun i ↦
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.value (coordinatesL b.toBasis u i))).aestronglyMeasurable).mp
        (Lp.memLp (W1p.value (coordinatesL b.toBasis u i)))
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    rw [(integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hval_int i)).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (fun i : ι ↦ value_coordinatesL_ae b.toBasis u i)] with x hx
    simp_rw [hx]; exact sum_sq_orthonormalBasis_coord b _
  · have hgrad_int : ∀ i : ι,
        Integrable (fun x ↦ ‖W1p.gradient (coordinatesL b.toBasis u i) x‖ ^ 2)
          (μ.restrict Ω) := fun i ↦
      (Lp.memLp (W1p.gradient (coordinatesL b.toBasis u i))).norm.integrable_sq
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    rw [(integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hgrad_int i)).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (fun i : ι ↦ inner_gradient_coordinatesL_ae b.toBasis u i)]
      with x hx
    have hx1 : ∀ i : ι, W1p.gradient (coordinatesL b.toBasis u i) x =
        b.toBasis.coord i
          (weakFDeriv (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict Ω))) u x 1) := fun i ↦ by
      have h := hx i 1
      rwa [real_inner_comm, RCLike.inner_apply, conj_trivial, mul_one] at h
    simp_rw [hx1]
    rw [sum_sq_orthonormalBasis_coord b, norm_apply_one_eq_opNorm]

/-- Each scalar coordinate of a 1D vector-valued $H^1$ graph step along an orthonormal basis has
$W^{1,2}$ norm bounded by $\|u\|$. -/
theorem norm_coordinatesL_le {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure ℝ} [μ.IsAddHaarMeasure] {Ω : Opens ℝ}
    (b : OrthonormalBasis ι ℝ F)
    (u : WeakDerivStep μ Ω 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict Ω)))) (i : ι) :
    ‖coordinatesL b.toBasis u i‖ ≤ ‖u‖ := by
  have hle : ‖coordinatesL b.toBasis u i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← sum_norm_coordinatesL_sq b u]
    exact Finset.single_le_sum (f := fun j ↦ ‖coordinatesL b.toBasis u j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hle (norm_nonneg u)

end VectorCoordinates

end TauCeti.WeakDerivStep

/-! ### 4. Vector-Valued $W^{1,2}(0, 1; \mathbb{R}^m)$ Balls in $L^2(0, 1; \mathbb{R}^m)$ -/

namespace MeasureTheory

/-- **Reflexivity of vector-valued `WeakDerivStep` spaces** for $1 < p < \infty$ when the base
space $X$ is reflexive and both the domain $E$ and fiber $F$ are finite-dimensional. -/
theorem surjective_inclusionInDoubleDual_weakDerivStep
    {E X F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (base : X →L[ℝ] Lp F p (μ.restrict Ω))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (TauCeti.WeakDerivStep μ Ω p base)) := by
  have hderiv : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (E →L[ℝ] F) p (μ.restrict Ω))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional hp hp_top
  have hprod : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (TauCeti.WeakDerivStepJetLp μ Ω p X F)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X
      (Lp (E →L[ℝ] F) p (μ.restrict Ω))).surjective_inclusionInDoubleDual_iff.mpr
      (Prod.surjective_inclusionInDoubleDual hX hderiv)
  exact (TauCeti.weakDerivStepSubmodule μ Ω p base).toSubmodule.surjective_inclusionInDoubleDual
    (TauCeti.weakDerivStepSubmodule μ Ω p base).isClosed hprod

section VectorIntervalBall

local instance instIsFiniteMeasureUnitOpensVec : IsFiniteMeasure
    (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

local instance instIsFiniteMeasureUnitIooVec : IsFiniteMeasure
    (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private abbrev Ω₀₁ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

private abbrev VecLp (m : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω₀₁ : Set ℝ))

private abbrev VecW12 (m : ℕ) : Type :=
  TauCeti.WeakDerivStep volume Ω₀₁ 2 (ContinuousLinearMap.id ℝ (VecLp m))

private lemma isClosed_image_closedBall_of_reflexive {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hW : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    (T : W →L[ℝ] V) (R : ℝ) : IsClosed (T '' Metric.closedBall (0 : W) R) := by
  refine IsSeqClosed.isClosed fun v v₀ hv hlim ↦ ?_
  choose u huB huv using hv
  have hB_cpt : IsCompact (closure (toWeakSpace ℝ W '' Metric.closedBall (0 : W) R)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hW Metric.isBounded_closedBall
  obtain ⟨u₀, φ, hφ, hu_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hB_cpt huB
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : W) R := by
    have hmem_cl : toWeakSpace ℝ W u₀ ∈
        closure (toWeakSpace ℝ W '' Metric.closedBall (0 : W) R) :=
      mem_closure_of_tendsto hu_weak
        (Eventually.of_forall fun k ↦ mem_image_of_mem _ (huB (φ k)))
    rw [← (convex_closedBall (0 : W) R).toWeakSpace_closure (𝕜 := ℝ),
      Metric.isClosed_closedBall.closure_eq] at hmem_cl
    rcases hmem_cl with ⟨w, hwB, hw_eq⟩
    exact (toWeakSpace ℝ W).injective hw_eq ▸ hwB
  have hTu₀ : T u₀ = v₀ := SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).mpr fun ℓ ↦ by
    have h1 : Tendsto (fun k ↦ ℓ (v (φ k))) atTop (𝓝 (ℓ v₀)) :=
      (ℓ.continuous.tendsto v₀).comp (hlim.comp hφ.tendsto_atTop)
    have hcont : Continuous (fun w : WeakSpace ℝ W ↦ (ℓ.comp T) ((toWeakSpace ℝ W).symm w)) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ W) (ℓ.comp T)
    have h2 := (hcont.tendsto (toWeakSpace ℝ W u₀)).comp hu_weak
    simp only [Function.comp_def, LinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
      huv] at h2
    exact tendsto_nhds_unique h2 h1
  exact ⟨u₀, hu₀_mem, hTu₀⟩

/-- The image inside $L^2((0, 1); \mathbb{R}^m)$ of the closed radius-$R$ ball of the vector-valued
first-order Sobolev space $W^{1,2}((0, 1); \mathbb{R}^m)$. -/
def w12BallInL2 (m : ℕ) (R : ℝ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      (ContinuousLinearMap.id ℝ
        (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))) ''
    Metric.closedBall
      (0 : TauCeti.WeakDerivStep volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
        (ContinuousLinearMap.id ℝ
          (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))))) R

/-- Unfolding identity for `MeasureTheory.w12BallInL2`. -/
theorem w12BallInL2_def (m : ℕ) (R : ℝ) :
    w12BallInL2 m R =
      TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
          (ContinuousLinearMap.id ℝ
            (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))) ''
        Metric.closedBall
          (0 : TauCeti.WeakDerivStep volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
            (ContinuousLinearMap.id ℝ
              (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))))) R := by
  unfold w12BallInL2; rfl

/-- Membership characterization for `MeasureTheory.w12BallInL2`. -/
@[simp]
theorem mem_w12BallInL2_iff {m : ℕ} {R : ℝ}
    {v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))} :
    v ∈ w12BallInL2 m R ↔
      ∃ u : TauCeti.WeakDerivStep volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
          (ContinuousLinearMap.id ℝ
            (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))),
        ‖u‖ ≤ R ∧
          TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
            (ContinuousLinearMap.id ℝ
              (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))) u = v := by
  simp only [w12BallInL2_def, mem_image, Metric.mem_closedBall, dist_zero_right]

/-- The origin belongs to `MeasureTheory.w12BallInL2 m R` whenever $0 \le R$. -/
theorem zero_mem_w12BallInL2 {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∈ w12BallInL2 m R :=
  mem_w12BallInL2_iff.mpr ⟨0, by simpa using hR,
    TauCeti.WeakDerivStep.prev_zero (mu := volume) (Omega := Ω₀₁) (p := 2) _⟩

/-- `MeasureTheory.w12BallInL2 m R` is nonempty whenever $0 \le R$. -/
theorem w12BallInL2_nonempty {m : ℕ} {R : ℝ} (hR : 0 ≤ R) : (w12BallInL2 m R).Nonempty :=
  ⟨0, zero_mem_w12BallInL2 hR⟩

/-- `MeasureTheory.w12BallInL2 m R` is convex in $L^2((0, 1); \mathbb{R}^m)$ for all $m$ and $R$. -/
theorem convex_w12BallInL2 (m : ℕ) (R : ℝ) : Convex ℝ (w12BallInL2 m R) := by
  have heq : w12BallInL2 m R =
      (TauCeti.WeakDerivStep.prevL (mu := volume) (Omega := Ω₀₁) (p := 2)
        (ContinuousLinearMap.id ℝ
          (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))))).toLinearMap ''
        Metric.closedBall 0 R := by ext v; simp [w12BallInL2_def]
  rw [heq]; exact (convex_closedBall 0 R).linear_image _

/-- Every element of `MeasureTheory.w12BallInL2 m R` has $L^2$ norm at most $R$. -/
theorem norm_le_of_mem_w12BallInL2 {m : ℕ} {R : ℝ}
    {v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hv : v ∈ w12BallInL2 m R) : ‖v‖ ≤ R := by
  obtain ⟨u, hu, rfl⟩ := mem_w12BallInL2_iff.mp hv
  exact (TauCeti.WeakDerivStep.norm_prev_le (mu := volume) (Omega := Ω₀₁) (p := 2) _ u).trans hu

/-- At radius $R = 0$, `MeasureTheory.w12BallInL2 m 0` reduces to the singleton $\{0\}$. -/
theorem w12BallInL2_zero_radius (m : ℕ) :
    w12BallInL2 m 0 = ({0} : Set (Lp (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))) := by
  ext v
  exact ⟨fun hv ↦ mem_singleton_iff.mpr (norm_le_zero_iff.mp (norm_le_of_mem_w12BallInL2 hv)),
    fun hv ↦ mem_singleton_iff.mp hv ▸ zero_mem_w12BallInL2 le_rfl⟩

/-- Positive radius scaling: for $0 < R$, `w12BallInL2 m R = R • w12BallInL2 m 1`. -/
theorem w12BallInL2_eq_smul (m : ℕ) {R : ℝ} (hR : 0 < R) :
    w12BallInL2 m R = R • w12BallInL2 m 1 := by
  ext v; simp only [mem_w12BallInL2_iff, mem_smul_set]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨TauCeti.WeakDerivStep.prev (mu := volume) (Omega := Ω₀₁) (p := 2) _ (R⁻¹ • u),
      ⟨R⁻¹ • u, ?_, rfl⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀' hR).mpr (by simpa using hu)
    · rw [TauCeti.WeakDerivStep.prev_smul (mu := volume) (Omega := Ω₀₁) (p := 2),
        smul_inv_smul₀ hR.ne']
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨R • w, ?_,
      TauCeti.WeakDerivStep.prev_smul (mu := volume) (Omega := Ω₀₁) (p := 2) _ R w⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; exact mul_le_of_le_one_right hR.le hw

private def assembleVecLp (m : ℕ) (g : Fin m → Lp ℝ 2 (volume.restrict (Ω₀₁ : Set ℝ))) : VecLp m :=
  ∑ i : Fin m, (ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single i (1 : ℝ))).compLpL 2 (volume.restrict (Ω₀₁ : Set ℝ)) (g i)

private lemma assembleVecLp_ae_eq (m : ℕ) (g : Fin m → Lp ℝ 2 (volume.restrict (Ω₀₁ : Set ℝ))) :
    (assembleVecLp m g : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Ω₀₁ : Set ℝ)]
      fun t ↦ ∑ i : Fin m, g i t • EuclideanSpace.single i (1 : ℝ) := by
  unfold assembleVecLp
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single i (1 : ℝ))).compLpL 2 (volume.restrict (Ω₀₁ : Set ℝ)) (g i)),
    ae_all_iff.mpr (fun i : Fin m ↦
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (g i))] with t hsum hcomp
  rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcomp i, ContinuousLinearMap.toSpanSingleton_apply]

private lemma exists_nat_isCover_w12BallInL2_one (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ (K : ℕ) (G : Set (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))),
      G.encard ≤ (K : ℕ∞) ∧ Metric.IsCover (Real.toNNReal (ν / 2)) (w12BallInL2 m 1) G ∧
      (K : ℝ) ≤ (2 : ℝ) ^ (sobolevIntervalCoveringConst * Real.sqrt m * (m / ν)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, {0}, by simp, ?_, by simp⟩
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro v _
    refine mem_iUnion₂.mpr ⟨0, mem_singleton 0, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal _ (half_pos hν).le]
    have hv0 : v = 0 := Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
    rw [hv0, norm_zero]; exact (half_pos hν).le
  · let ε : ℝ := ν / (2 * Real.sqrt m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hε : 0 < ε := div_pos hν (by positivity)
    obtain ⟨M, S, hS_fin, hS_encard, hS_cov, hM_card⟩ := exists_nat_isCover_value_closedBall hε
    classical
    let F : Finset (Lp ℝ 2 (volume.restrict (Ω₀₁ : Set ℝ))) := hS_fin.toFinset
    have hF_card : F.card ≤ M := Nat.cast_le.mp <| by
      simpa only [hS_fin.encard_eq_coe_toFinset_card] using hS_encard
    let P : Finset (Fin m → Lp ℝ 2 (volume.restrict (Ω₀₁ : Set ℝ))) :=
      Fintype.piFinset fun _ : Fin m ↦ F
    let Pset : Set (Fin m → Lp ℝ 2 (volume.restrict (Ω₀₁ : Set ℝ))) := (P : Set _)
    let G₀ : Set (VecLp m) := assembleVecLp m '' Pset
    refine ⟨M ^ m, G₀, ?_, ?_, ?_⟩
    · calc
        G₀.encard ≤ Pset.encard := Set.encard_image_le (assembleVecLp m) Pset
        _ = (P.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard P
        _ = ((F.card ^ m : ℕ) : ℕ∞) := by simp [P, Fintype.card_piFinset]
        _ ≤ ((M ^ m : ℕ) : ℕ∞) := by exact_mod_cast Nat.pow_le_pow_left hF_card m
    · change Metric.IsCover (Real.toNNReal (ν / 2))
        (TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp m)) ''
          Metric.closedBall (0 : VecW12 m) 1) G₀
      rw [Metric.isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      let b := EuclideanSpace.basisFun (Fin m) ℝ
      have hcoord_cover : ∀ i : Fin m, ∃ gi ∈ F,
          ‖TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) - gi‖ ≤ ε := by
        intro i
        have hui := (TauCeti.WeakDerivStep.norm_coordinatesL_le b u i).trans hu
        have hmem_B1 : TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) ∈
            TauCeti.W1p.value '' Metric.closedBall (0 : TauCeti.W1p volume Ω₀₁ 2) 1 :=
          ⟨_, by simpa [Metric.mem_closedBall] using hui, rfl⟩
        rw [Metric.isCover_iff_subset_iUnion_closedBall] at hS_cov
        rcases mem_iUnion₂.mp (hS_cov hmem_B1) with ⟨gi, hgiS, hdist⟩
        rw [Metric.mem_closedBall, dist_eq_norm, Real.coe_toNNReal ε hε.le] at hdist
        exact ⟨gi, hS_fin.mem_toFinset.mpr hgiS, hdist⟩
      choose g hgF hg_err using hcoord_cover
      have hgP : g ∈ Pset := Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hgF)
      refine mem_iUnion₂.mpr ⟨assembleVecLp m g, mem_image_of_mem _ hgP, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, Real.coe_toNNReal _ (half_pos hν).le]
      let prevU := TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp m)) u
      let diff : VecLp m := prevU - assembleVecLp m g
      have hdiff_int : ∀ i : Fin m, Integrable
          (fun t ↦ ‖(TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) -
            g i) t‖ ^ 2) (volume.restrict (Ω₀₁ : Set ℝ)) := fun i ↦
        (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
      have hnorm_sq : ‖diff‖ ^ 2 = ∑ i : Fin m,
          ‖TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) - g i‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]; simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
        rw [(integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hdiff_int i)).2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub prevU (assembleVecLp m g), assembleVecLp_ae_eq m g,
          ae_all_iff.mpr (fun i : Fin m ↦
            TauCeti.WeakDerivStep.value_coordinatesL_ae b.toBasis u i),
          ae_all_iff.mpr (fun i : Fin m ↦ Lp.coeFn_sub
            (TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i))
            (g i))] with t hsub hasm hval hsub_i
        have hsub_t : diff t = prevU t - assembleVecLp m g t := hsub
        rw [← sum_sq_orthonormalBasis_coord b (diff t)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hasm_coord : b.toBasis.coord i (assembleVecLp m g t) = g i t := by
          rw [hasm, map_sum, Finset.sum_eq_single i]
          · rw [map_smul, smul_eq_mul, ← EuclideanSpace.basisFun_apply,
              ← OrthonormalBasis.coe_toBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_same, mul_one]
          · intro j _ hji
            rw [map_smul, smul_eq_mul, ← EuclideanSpace.basisFun_apply,
              ← OrthonormalBasis.coe_toBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne' hji, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hv_i : TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) t =
            b.toBasis.coord i (prevU t) := hval i
        have h1 : b.toBasis.coord i (diff t) =
            b.toBasis.coord i (prevU t) - b.toBasis.coord i (assembleVecLp m g t) :=
          (congrArg (b.toBasis.coord i) hsub_t).trans ((b.toBasis.coord i).map_sub _ _)
        have h2 : b.toBasis.coord i (prevU t) - b.toBasis.coord i (assembleVecLp m g t) =
            TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) t - g i t :=
          congrArg₂ Sub.sub hv_i.symm hasm_coord
        have h3 : (TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) - g i) t =
            TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) t - g i t :=
          hsub_i i
        exact congrArg (fun x : ℝ ↦ ‖x‖ ^ 2) ((h1.trans h2).trans h3.symm)
      have hsq_le : ‖diff‖ ^ 2 ≤ (ν / 2) ^ 2 := by
        rw [hnorm_sq]
        calc
          ∑ i : Fin m,
              ‖TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis u i) - g i‖ ^ 2
              ≤ ∑ _i : Fin m, ε ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_err i) 2
          _ = (m : ℝ) * ε ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = (ν / 2) ^ 2 := by simp only [ε, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp
      exact le_of_sq_le_sq hsq_le (by positivity)
    · have hexp_le : ((sobolevIntervalCoveringConst / 4) / ε) * (m : ℝ) ≤
          sobolevIntervalCoveringConst * Real.sqrt m * (m / ν) := by
        have hid : ((sobolevIntervalCoveringConst / 4) / ε) * (m : ℝ) =
            (sobolevIntervalCoveringConst / 2) * Real.sqrt m * (m / ν) := by
          simp only [ε]; field_simp; ring
        rw [hid]; have hfac : 0 ≤ Real.sqrt m * (m / ν) := by positivity
        nlinarith [sobolevIntervalCoveringConst_pos]
      calc ((M ^ m : ℕ) : ℝ) = (M : ℝ) ^ m := Nat.cast_pow _ _
        _ ≤ ((2 : ℝ) ^ ((sobolevIntervalCoveringConst / 4) / ε)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hM_card m
        _ = (2 : ℝ) ^ (((sobolevIntervalCoveringConst / 4) / ε) * (m : ℝ)) := by
            rw [← Real.rpow_natCast _ m, ← Real.rpow_mul zero_le_two]
        _ ≤ (2 : ℝ) ^ (sobolevIntervalCoveringConst * Real.sqrt m * (m / ν)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le

/-- **Finiteness of internal $L^2$-covering numbers of `MeasureTheory.w12BallInL2 m 1`** for all
$m \in \mathbb{N}$ and $\nu > 0$. -/
theorem coveringNumber_w12BallInL2_one_lt_top (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1) < ⊤ := by
  obtain ⟨K, G, hG_encard, hG_cov, _⟩ := exists_nat_isCover_w12BallInL2_one m hν
  have htwo : Real.toNNReal ν = 2 * Real.toNNReal (ν / 2) := by
    ext; simp [Real.coe_toNNReal _ hν.le, Real.coe_toNNReal _ (half_pos hν).le]; ring
  rw [htwo]
  exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans_lt <|
    (hG_cov.externalCoveringNumber_le_encard.trans hG_encard).trans_lt (ENat.natCast_lt_top K)

/-- **Quantitative internal $L^2$-covering bound for `MeasureTheory.w12BallInL2 m 1`**: for all
$m \in \mathbb{N}$ and $\nu > 0$,
$\mathcal{N}(\nu, B_{W^{1,2}(0, 1; \mathbb{R}^m)}(1)) \le 2^{\varrho \sqrt{m} (m / \nu)}$ with
`ϱ = MeasureTheory.sobolevIntervalCoveringConst = 84`. -/
theorem coveringNumber_w12BallInL2_one_le (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ((Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1)).toNat : ℝ) ≤
      (2 : ℝ) ^ (sobolevIntervalCoveringConst * Real.sqrt m * (m / ν)) := by
  obtain ⟨K, G, hG_encard, hG_cov, hK_card⟩ := exists_nat_isCover_w12BallInL2_one m hν
  have htwo : Real.toNNReal ν = 2 * Real.toNNReal (ν / 2) := by
    ext; simp [Real.coe_toNNReal _ hν.le, Real.coe_toNNReal _ (half_pos hν).le]; ring
  have hle : Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1) ≤ (K : ℕ∞) := by
    rw [htwo]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
      (hG_cov.externalCoveringNumber_le_encard.trans hG_encard)
  have hnat := (ENat.toNat_le_toNat hle (ENat.natCast_ne_top K)).trans_eq (ENat.toNat_natCast K)
  exact (Nat.cast_le.mpr hnat).trans hK_card

/-- **Binary metric entropy bound for `MeasureTheory.w12BallInL2 m 1`**: for all $m \in \mathbb{N}$
and $\nu > 0$,
$\log_2 \mathcal{N}(\nu, B_{W^{1,2}(0, 1; \mathbb{R}^m)}(1)) \le \varrho \sqrt{m} (m / \nu)$. -/
theorem logb_coveringNumber_w12BallInL2_one_le (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1)).toNat : ℝ) ≤
      sobolevIntervalCoveringConst * Real.sqrt m * (m / ν) := by
  have hpos_enat : 0 < Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1) :=
    Metric.coveringNumber_pos_iff.mpr (w12BallInL2_nonempty zero_le_one)
  have hpos_nat : 0 < (Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m 1)).toNat :=
    ENat.toNat_pos hpos_enat.ne' (coveringNumber_w12BallInL2_one_lt_top m hν).ne
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos_nat)).mpr
    (coveringNumber_w12BallInL2_one_le m hν)

/-- **Finiteness of internal $L^2$-covering numbers of `MeasureTheory.w12BallInL2 m R`** for all
$m \in \mathbb{N}$, $R \in \mathbb{R}$, and $\nu > 0$. -/
theorem coveringNumber_w12BallInL2_lt_top (m : ℕ) (R : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R) < ⊤ := by
  rcases lt_trichotomy R 0 with hneg | rfl | hpos
  · have hempty : w12BallInL2 m R = ∅ := by
      ext v; simp only [mem_empty_iff_false, iff_false]
      intro hv; linarith [norm_nonneg v, norm_le_of_mem_w12BallInL2 hv]
    rw [hempty, Metric.coveringNumber_empty]; exact ENat.natCast_lt_top 0
  · rw [w12BallInL2_zero_radius, Metric.coveringNumber_singleton]; exact ENat.natCast_lt_top 1
  · have hνR : ν = R * (ν / R) := by field_simp
    rw [w12BallInL2_eq_smul m hpos, hνR, Metric.coveringNumber_toNNReal_smul_set_eq hpos]
    exact coveringNumber_w12BallInL2_one_lt_top m (div_pos hν hpos)

/-- **Quantitative internal $L^2$-covering bound for `MeasureTheory.w12BallInL2 m R`** at arbitrary
positive radius $R > 0$. -/
theorem coveringNumber_w12BallInL2_le (m : ℕ) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    ((Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R)).toNat : ℝ) ≤
      (2 : ℝ) ^ (sobolevIntervalCoveringConst * Real.sqrt m * (m * R / ν)) := by
  have hνR : ν = R * (ν / R) := by field_simp
  have hcov_eq : Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R) =
      Metric.coveringNumber (Real.toNNReal (ν / R)) (w12BallInL2 m 1) := by
    conv_lhs => rw [w12BallInL2_eq_smul m hR, hνR]
    exact Metric.coveringNumber_toNNReal_smul_set_eq hR (ν / R) (w12BallInL2 m 1)
  have hexp_eq : sobolevIntervalCoveringConst * Real.sqrt m * ((m : ℝ) / (ν / R)) =
      sobolevIntervalCoveringConst * Real.sqrt m * ((m : ℝ) * R / ν) := by field_simp
  rw [hcov_eq, ← hexp_eq]
  exact coveringNumber_w12BallInL2_one_le m (div_pos hν hR)

/-- **Binary metric entropy bound for `MeasureTheory.w12BallInL2 m R`** at arbitrary positive
radius $R > 0$. -/
theorem logb_coveringNumber_w12BallInL2_le (m : ℕ) {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) :
    Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R)).toNat : ℝ) ≤
      sobolevIntervalCoveringConst * Real.sqrt m * (m * R / ν) := by
  have hpos_enat : 0 < Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R) :=
    Metric.coveringNumber_pos_iff.mpr (w12BallInL2_nonempty hR.le)
  have hpos_nat : 0 < (Metric.coveringNumber (Real.toNNReal ν) (w12BallInL2 m R)).toNat :=
    ENat.toNat_pos hpos_enat.ne' (coveringNumber_w12BallInL2_lt_top m R hν).ne
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos_nat)).mpr
    (coveringNumber_w12BallInL2_le m hR hν)

/-- **Norm closedness of `MeasureTheory.w12BallInL2 m R` in $L^2((0, 1); \mathbb{R}^m)$**: the
closed Sobolev ball is weakly sequentially compact and weakly closed by reflexivity and Mazur's
theorem, so its image under the continuous linear projection into $L^2$ is norm closed. -/
theorem isClosed_w12BallInL2 (m : ℕ) (R : ℝ) : IsClosed (w12BallInL2 m R) := by
  have hp12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VecLp m)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional hp12 hp2_top
  have hW_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VecW12 m)) :=
    surjective_inclusionInDoubleDual_weakDerivStep (μ := volume) (Ω := Ω₀₁)
      hp12 hp2_top (ContinuousLinearMap.id ℝ (VecLp m)) hV_refl
  have hdef : w12BallInL2 m R =
      TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp m)) ''
        Metric.closedBall (0 : VecW12 m) R := rfl
  have heq : TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp m)) ''
        Metric.closedBall (0 : VecW12 m) R =
      TauCeti.WeakDerivStep.prevL (ContinuousLinearMap.id ℝ (VecLp m)) ''
        Metric.closedBall (0 : VecW12 m) R := by ext v; simp
  rw [hdef, heq]; exact isClosed_image_closedBall_of_reflexive hW_refl _ R

/-- **Total boundedness of `MeasureTheory.w12BallInL2 m R`** in $L^2((0, 1); \mathbb{R}^m)$. -/
theorem totallyBounded_w12BallInL2 (m : ℕ) (R : ℝ) : TotallyBounded (w12BallInL2 m R) :=
  Metric.totallyBounded_iff_coveringNumber_lt_top.mpr fun _ hν ↦
    coveringNumber_w12BallInL2_lt_top m R hν

/-- **Norm compactness of `MeasureTheory.w12BallInL2 m R` in $L^2((0, 1); \mathbb{R}^m)$**
(1D vector-valued Rellich--Kondrachov compactness of closed balls). -/
theorem isCompact_w12BallInL2 (m : ℕ) (R : ℝ) : IsCompact (w12BallInL2 m R) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_w12BallInL2 m R, (isClosed_w12BallInL2 m R).isComplete⟩

/-- **Nonconstant positive witness in `MeasureTheory.w12BallInL2 m R`**: whenever $1 \le m$ and
$0 < R$, `w12BallInL2 m R` contains a nonzero, genuinely nonconstant vector field (namely a scaled
linear coordinate ramp $t \mapsto (R / 2)\, t\, e_0$). -/
theorem exists_nonconst_mem_w12BallInL2 {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ v ∈ w12BallInL2 m R, v ≠ 0 ∧
      ∀ c : EuclideanSpace ℝ (Fin m), v ≠ Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c := by
  obtain ⟨u₀, hu₀_val, hu₀_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω₀₁)
      (p := 2) (Metric.isBounded_Ioo 0 1) (ContinuousLinearMap.id ℝ ℝ)
  have hu₀_norm_sq : ‖u₀‖ ^ 2 = 4 / 3 := by
    rw [TauCeti.W1p.norm_sq_eq_setIntegral_Ioo u₀]
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.value u₀ t ^ 2 +
        TauCeti.W1p.gradient u₀ t ^ 2) = ∫ t in (0 : ℝ)..1, (t ^ 2 + 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hu₀_val, hu₀_grad] with t htv htg
      have hid1 : (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) = 1 := by
        apply ext_inner_right ℝ; intro x; rw [InnerProductSpace.toDual_symm_apply]; simp
      rw [htv, htg, ContinuousLinearMap.id_apply, hid1]; ring
    rw [hcongr]
    have hpow : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
    rw [intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable 0 1)
      intervalIntegrable_const, hpow, intervalIntegral.integral_const]; norm_num
  have hu₀_norm_le : ‖u₀‖ ≤ 2 := le_of_sq_le_sq (by linarith : ‖u₀‖ ^ 2 ≤ 2 ^ 2) zero_le_two
  let i₀ : Fin m := ⟨0, hm⟩
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let w : VecW12 m := (TauCeti.WeakDerivStep.coordinatesEquiv b.toBasis).symm
    (fun i ↦ if i = i₀ then (R / 2) • u₀ else 0)
  have hw_coord : ∀ i : Fin m,
      TauCeti.WeakDerivStep.coordinatesL b.toBasis w i =
        if i = i₀ then (R / 2) • u₀ else 0 := fun i ↦ by
    rw [← TauCeti.WeakDerivStep.coordinatesEquiv_apply]
    exact congrFun ((TauCeti.WeakDerivStep.coordinatesEquiv b.toBasis).apply_symm_apply _) i
  have hw_norm_sq : ‖w‖ ^ 2 = ((R / 2) * ‖u₀‖) ^ 2 := by
    rw [← TauCeti.WeakDerivStep.sum_norm_coordinatesL_sq b w]; simp_rw [hw_coord]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
    · intro i _ hi; simp [hi]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have hw_norm : ‖w‖ ≤ R :=
    le_of_sq_le_sq (by rw [hw_norm_sq]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
      hR.le
  let v := TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp m)) w
  refine ⟨v, ⟨w, by simpa [Metric.mem_closedBall] using hw_norm, rfl⟩, ?_, ?_⟩
  · intro hv0
    have hcoord0 : TauCeti.WeakDerivStep.coordinatesL b.toBasis w i₀ = 0 := by
      have hw0 : w = 0 :=
        TauCeti.WeakDerivStep.ext (mu := volume) (Omega := Ω₀₁) (p := 2) (by simpa [v] using hv0)
      simp [hw0]
    have hcoord_i0 := hw_coord i₀; simp only [↓reduceIte] at hcoord_i0
    rw [hcoord_i0] at hcoord0
    have hu0_zero : u₀ = 0 := (smul_eq_zero.mp hcoord0).resolve_left (half_pos hR).ne'
    rw [hu0_zero, norm_zero] at hu₀_norm_sq; norm_num at hu₀_norm_sq
  · intro c hvc
    have hrep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one ((R / 2) • u₀) =
        ContinuousMap.const (Icc (0 : ℝ) 1) (c i₀) := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hc0 : TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis w i₀)
          =ᵐ[volume.restrict (Ω₀₁ : Set ℝ)] fun _ ↦ c i₀ := by
        filter_upwards [TauCeti.WeakDerivStep.value_coordinatesL_ae b.toBasis w i₀,
          Lp.coeFn_const 2 (volume.restrict (Ω₀₁ : Set ℝ)) c] with t hvc_ae hc_ae
        have hvc_t : TauCeti.W1p.value (TauCeti.WeakDerivStep.coordinatesL b.toBasis w i₀) t =
            b.toBasis.coord i₀ (v t) := hvc_ae
        have hvc' : v = Lp.const 2 (volume.restrict (Ω₀₁ : Set ℝ)) c := hvc
        rw [hvc_t, hvc', hc_ae, Function.const_apply, Module.Basis.coord_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have hcoord_i0 := hw_coord i₀; simp only [↓reduceIte] at hcoord_i0
      rwa [hcoord_i0] at hc0
    have hrep_id : TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀ =
        ⟨fun x : Icc (0 : ℝ) 1 ↦ x.val, continuous_subtypeVal⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      filter_upwards [hu₀_val, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht, ContinuousLinearMap.id_apply]
      exact (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht_mem))).symm
    have h0 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, left_mem_Icc.mpr zero_le_one⟩) hrep_eq
    have h1 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, right_mem_Icc.mpr zero_le_one⟩) hrep_eq
    simp only [map_smul, smul_apply, smul_eq_mul, hrep_id, ContinuousMap.coe_mk,
      ContinuousMap.const_apply, mul_zero, mul_one] at h0 h1
    linarith [half_pos hR]

/-- **Discontinuous step-function separation witness**: the step indicator
$\mathbf{1}_{(0, 1/2)} e_0$ lies in the closed unit ball of $L^2((0, 1); \mathbb{R}^1)$ yet belongs
to `MeasureTheory.w12BallInL2 1 R` for **no** radius $R \in \mathbb{R}$, witnessing that every
Sobolev ball is a strict subset of $L^2((0, 1); \mathbb{R}^1)$. -/
theorem exists_mem_closedBall_notMem_w12BallInL2 :
    ∃ v ∈ Metric.closedBall
        (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) 1,
      ∀ R : ℝ, v ∉ w12BallInL2 1 R := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : VecLp 1 := indicatorConstLp 2
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) (1 / 2))) (measure_ne_top _ _) e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hv_norm_sq : ‖v‖ ^ 2 = 1 / 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, ‖v t‖ ^ 2 =
        ∫ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) t := by
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict (Ω₀₁ : Set ℝ))
        (p := 2) (hs := measurableSet_Ioo) (hμs := measure_ne_top _ _) (c := e₀)] with t ht
      rw [ht]
      by_cases hmem : t ∈ Ioo (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, he₀_norm, one_pow]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero]
    change ∫ t in Ioo (0 : ℝ) 1, ‖v t‖ ^ 2 = 1 / 2
    rw [hcongr, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]; norm_num
  have hv_ball : (v : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∈
      Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_sq_le_sq (by exact_mod_cast (by linarith : ‖v‖ ^ 2 ≤ 1 ^ 2)) zero_le_one
  refine ⟨v, hv_ball, fun R hvR ↦ ?_⟩
  rcases hvR with ⟨u', _, huv'⟩
  let u : VecW12 1 := u'
  have huv : TauCeti.WeakDerivStep.prev (ContinuousLinearMap.id ℝ (VecLp 1)) u = v := huv'
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let u₀ := TauCeti.WeakDerivStep.coordinatesL b.toBasis u 0
  let f : C(Icc (0 : ℝ) 1, ℝ) := TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀
  have hf_ae : (fun t ↦ f (projIcc 0 1 zero_le_one t)) =ᵐ[volume.restrict (Ω₀₁ : Set ℝ)]
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u₀).symm,
      TauCeti.WeakDerivStep.value_coordinatesL_ae b.toBasis u 0,
      indicatorConstLp_coeFn (μ := volume.restrict (Ω₀₁ : Set ℝ))
        (p := 2) (hs := measurableSet_Ioo) (hμs := measure_ne_top _ _) (c := e₀)]
      with t hf_eq hvc hind
    rw [hf_eq, hvc, huv, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, hind]
    by_cases hmem : t ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; simp [e₀]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]; simp
  let x_half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuous_iff.mp f.continuous x_half (1 / 3) (by norm_num)
  let r := min δ (1 / 4)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_q : r ≤ 1 / 4 := min_le_right _ _
  let J₁ := Ioo (1 / 2 - r) (1 / 2)
  let J₂ := Ioo (1 / 2 : ℝ) (1 / 2 + r)
  have hJ₁_sub : J₁ ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ₂_sub : J₂ ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let eqSet := {t | f (projIcc 0 1 zero_le_one t) =
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) t}
  have hpos_inter : ∀ J : Set ℝ, MeasurableSet J → J ⊆ Ioo (0 : ℝ) 1 → 0 < volume J →
      0 < volume (J ∩ eqSet) := fun J hJ_meas hJ_sub hJ_pos ↦ by
    have hae_J : ∀ᵐ t ∂volume.restrict J, t ∈ eqSet :=
      ae_mono (Measure.restrict_mono hJ_sub le_rfl) hf_ae
    have huniv : eqSet =ᵐ[volume.restrict J] univ := ae_eq_univ.mpr hae_J
    rw [inter_comm, ← Measure.restrict_apply' hJ_meas, measure_congr huniv,
      Measure.restrict_apply_univ]
    exact hJ_pos
  have hJ₁_pos : 0 < volume (J₁ ∩ eqSet) :=
    hpos_inter J₁ measurableSet_Ioo hJ₁_sub
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
  have hJ₂_pos : 0 < volume (J₂ ∩ eqSet) :=
    hpos_inter J₂ measurableSet_Ioo hJ₂_sub
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨t₁, ht₁J₁, ht₁_eq⟩ := nonempty_of_measure_ne_zero hJ₁_pos.ne'
  obtain ⟨t₂, ht₂J₂, ht₂_eq⟩ := nonempty_of_measure_ne_zero hJ₂_pos.ne'
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hJ₁_sub ht₁J₁)
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hJ₂_sub ht₂J₂)
  have hc₁ := hδ_cont ⟨t₁, ht₁_Icc⟩ (by
    change |t₁ - 1 / 2| < δ; rw [abs_lt]; constructor <;> linarith [ht₁J₁.1, ht₁J₁.2])
  have hc₂ := hδ_cont ⟨t₂, ht₂_Icc⟩ (by
    change |t₂ - 1 / 2| < δ; rw [abs_lt]; constructor <;> linarith [ht₂J₂.1, ht₂J₂.2])
  have hf₁ : f ⟨t₁, ht₁_Icc⟩ = 1 := by
    have hp : projIcc 0 1 zero_le_one t₁ = ⟨t₁, ht₁_Icc⟩ := projIcc_of_mem zero_le_one ht₁_Icc
    change f (projIcc 0 1 zero_le_one t₁) =
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) t₁ at ht₁_eq
    rw [← hp, ht₁_eq,
      indicator_of_mem (show t₁ ∈ Ioo (0 : ℝ) (1 / 2) from ⟨by linarith [ht₁J₁.1], ht₁J₁.2⟩)]
  have hf₂ : f ⟨t₂, ht₂_Icc⟩ = 0 := by
    have hp : projIcc 0 1 zero_le_one t₂ = ⟨t₂, ht₂_Icc⟩ := projIcc_of_mem zero_le_one ht₂_Icc
    change f (projIcc 0 1 zero_le_one t₂) =
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) t₂ at ht₂_eq
    rw [← hp, ht₂_eq, indicator_of_notMem
      (fun (h : t₂ ∈ Ioo (0 : ℝ) (1 / 2)) ↦ (lt_irrefl (1 / 2 : ℝ)) (ht₂J₂.1.trans h.2))]
  rw [hf₁, Real.dist_eq] at hc₁
  rw [hf₂, Real.dist_eq] at hc₂
  linarith [abs_lt.mp hc₁, abs_lt.mp hc₂]

end VectorIntervalBall

end MeasureTheory
