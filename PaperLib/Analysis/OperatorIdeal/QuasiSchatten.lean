module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import TauCeti.Order.DecreasingMerge
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.BlockSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Quasi-Normed Schatten Classes for $0 < p < \infty$, Orthogonal Direct Sums, and Smooth Kernels

Extends the Schatten scale to $p \in (0, \infty)$ on `ContinuousLinearMap.singularValue`:
quasi-Schatten gauge/class/submodule bridging to `TauCeti.OperatorIdealFamily.schatten` ($1 \le p$),
direct-sum power-sum identity, algebraic $O(B k^{-m})$ decay and $\mathcal{S}_p$ membership
($p > 1 / m$) for $C^m$-smooth-left integral kernels, and separation witnesses on `ℓ²(ℕ, ℂ)`.

## Main declarations
- `ContinuousLinearMap.schattenQuasiGauge`, `ContinuousLinearMap.MemSchatten`,
  `ContinuousLinearMap.schattenSubmodule`, `tsum_singularValue_add_rpow_le_of_le_one`,
  `schattenQuasiGauge_eq_gauge_schatten`, `memSchatten_iff_mem_finiteSubmodule_schatten`.
- `lp.tsum_decreasingMerge_rpow`, `lp.tsum_singularValue_mapCLM_rpow`,
  `lp.memSchatten_mapCLM_iff`, `lp.summable_norm_rpow_of_memSchatten_mapCLM`.
- `MeasureTheory.exists_const_singularValue_hilbertSchmidtIntegralCLM_le_of_contDiffOn`,
  `MeasureTheory.exists_const_memSchatten_hilbertSchmidtIntegralCLM_of_contDiffOn`.
- `lp.exists_memSchatten_two_not_one`, `lp.exists_memSchatten_one_not_two_thirds`,
  `lp.exists_ne_zero_memSchatten_two_thirds`.
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace lp Topology

namespace ContinuousLinearMap
section Basic
variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The **quasi-Schatten $p$-gauge**: $(\sum_n a_n(T)^p)^{1/p}$ for $p > 0$, and $\infty$ else. -/
def schattenQuasiGauge (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) else ⊤

theorem schattenQuasiGauge_def (p : ℝ) (T : E →L[𝕜] F) : T.schattenQuasiGauge p =
    if 0 < p then (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) else ⊤ := by
  rw [schattenQuasiGauge]

theorem schattenQuasiGauge_of_pos {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.schattenQuasiGauge p = (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) := by
  rw [schattenQuasiGauge_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp, grind =] theorem schattenQuasiGauge_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    T.schattenQuasiGauge p = ⊤ := by
  rw [schattenQuasiGauge_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

/-- Membership in the **quasi-Schatten class $\mathcal{S}_p$** ($0 < p < \infty$), guarded by
`0 < p` so nonpositive exponents yield `False`. -/
def MemSchatten (p : ℝ) (T : E →L[𝕜] F) : Prop :=
  0 < p ∧ Summable fun n : ℕ ↦ (T.singularValue n : ℝ) ^ p

theorem memSchatten_def (p : ℝ) (T : E →L[𝕜] F) : T.MemSchatten p ↔
    0 < p ∧ Summable fun n : ℕ ↦ (T.singularValue n : ℝ) ^ p := by rw [MemSchatten]

@[simp, grind =] theorem memSchatten_iff {p : ℝ} {T : E →L[𝕜] F} : T.MemSchatten p ↔
    0 < p ∧ Summable fun n : ℕ ↦ (T.singularValue n : ℝ) ^ p := memSchatten_def p T

theorem MemSchatten.pos {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) : 0 < p :=
  (memSchatten_def p T).mp hT |>.1

theorem MemSchatten.summable {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    Summable fun n : ℕ ↦ (T.singularValue n : ℝ) ^ p := (memSchatten_def p T).mp hT |>.2

theorem MemSchatten.summable_nnreal {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    Summable fun n : ℕ ↦ T.singularValue n ^ p := by
  rw [← NNReal.summable_coe]; simpa only [NNReal.coe_rpow] using hT.summable

theorem memSchatten_iff_tsum_ne_top {p : ℝ} {T : E →L[𝕜] F} :
    T.MemSchatten p ↔ 0 < p ∧ (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ≠ ⊤ := by
  rw [memSchatten_iff]; refine and_congr_right fun hp ↦ ?_
  rw [show (fun n : ℕ ↦ (T.singularValue n : ℝ≥0∞) ^ p) =
      fun n : ℕ ↦ ((T.singularValue n ^ p : ℝ≥0) : ℝ≥0∞) from
      funext fun n ↦ (ENNReal.coe_rpow_of_nonneg _ hp.le).symm,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; simp only [NNReal.coe_rpow]

theorem MemSchatten.tsum_ne_top {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ≠ ⊤ := (memSchatten_iff_tsum_ne_top.mp hT).2

theorem memSchatten_iff_schattenQuasiGauge_lt_top (p : ℝ) (T : E →L[𝕜] F) :
    T.MemSchatten p ↔ T.schattenQuasiGauge p < ⊤ := by
  by_cases hp : 0 < p
  · rw [memSchatten_iff_tsum_ne_top, schattenQuasiGauge_of_pos hp, lt_top_iff_ne_top, ne_eq, ne_eq,
      ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hp)]; simp [hp]
  · rw [memSchatten_iff, schattenQuasiGauge_of_nonpos (not_lt.mp hp)]; simp [hp]

theorem not_memSchatten_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) : ¬ T.MemSchatten p :=
  fun h ↦ (not_lt.mpr hp) h.pos

theorem schattenQuasiGauge_zero {p : ℝ} (hp : 0 < p) :
    (0 : E →L[𝕜] F).schattenQuasiGauge p = 0 := by
  rw [schattenQuasiGauge_of_pos hp]; simp [ENNReal.zero_rpow_of_pos hp, hp]

theorem memSchatten_zero {p : ℝ} (hp : 0 < p) : (0 : E →L[𝕜] F).MemSchatten p :=
  (memSchatten_iff_schattenQuasiGauge_lt_top p 0).mpr <|
    (schattenQuasiGauge_zero hp).trans_lt ENNReal.zero_lt_top

/-- The quasi-Schatten $p$-gauge dominates the extended operator norm for all $p \in \mathbb{R}$. -/
theorem enorm_le_schattenQuasiGauge (p : ℝ) (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.schattenQuasiGauge p := by
  by_cases hp : 0 < p
  · rw [schattenQuasiGauge_of_pos hp, one_div, ENNReal.le_rpow_inv_iff hp]
    simpa [eNorm_eq_nnNorm, singularValue_zero] using
      le_tsum (f := fun n : ℕ ↦ (T.singularValue n : ℝ≥0∞) ^ p) 0
  · rw [schattenQuasiGauge_of_nonpos (not_lt.mp hp)]; exact le_top

/-- Scalar homogeneity of `schattenQuasiGauge p` for $p > 0$. -/
theorem schattenQuasiGauge_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).schattenQuasiGauge p = ‖c‖ₑ * T.schattenQuasiGauge p := by
  rw [schattenQuasiGauge_of_pos hp, schattenQuasiGauge_of_pos hp,
    show (fun n : ℕ ↦ ((c • T).singularValue n : ℝ≥0∞) ^ p) =
      fun n : ℕ ↦ ‖c‖ₑ ^ p * (T.singularValue n : ℝ≥0∞) ^ p from funext fun n ↦ by
        rw [singularValue_smul, ENNReal.coe_mul, eNorm_eq_nnNorm,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le],
    ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem MemSchatten.smul {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) (c : 𝕜) :
    (c • T).MemSchatten p := by
  rw [memSchatten_iff_schattenQuasiGauge_lt_top, schattenQuasiGauge_smul hT.pos]
  exact ENNReal.mul_lt_top eNorm_lt_top ((memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT)

@[simp, grind =] theorem schattenQuasiGauge_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).schattenQuasiGauge p = T.schattenQuasiGauge p := by
  by_cases hp : 0 < p
  · rw [← neg_one_smul 𝕜 T, schattenQuasiGauge_smul hp, eNorm_neg, eNorm_one, one_mul]
  · simp [not_lt.mp hp]

theorem MemSchatten.neg {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) : (-T).MemSchatten p := by
  simpa only [memSchatten_iff_schattenQuasiGauge_lt_top, schattenQuasiGauge_neg] using hT

private theorem schattenQuasiGauge_le_mul_of_sv_le {p : ℝ} (hp : 0 < p) {c : ℝ≥0}
    {S : E →L[𝕜] F} {T : G →L[𝕜] H} (h : ∀ n, S.singularValue n ≤ c * T.singularValue n) :
    S.schattenQuasiGauge p ≤ (c : ℝ≥0∞) * T.schattenQuasiGauge p := by
  rw [schattenQuasiGauge_of_pos hp, schattenQuasiGauge_of_pos hp]
  refine (ENNReal.rpow_le_rpow ((tsum_le_tsum fun n ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.coe_mul]
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (h n)) hp.le).trans_eq
      ENNReal.tsum_mul_left) (one_div_nonneg.mpr hp.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem schattenQuasiGauge_comp_le_left {p : ℝ} (hp : 0 < p) (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A.comp T).schattenQuasiGauge p ≤ ‖A‖ₑ * T.schattenQuasiGauge p :=
  eNorm_eq_nnNorm A ▸ schattenQuasiGauge_le_mul_of_sv_le hp (A.singularValue_comp_le_left T)

theorem schattenQuasiGauge_comp_le_right {p : ℝ} (hp : 0 < p) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T.comp B).schattenQuasiGauge p ≤ T.schattenQuasiGauge p * ‖B‖ₑ := by
  rw [mul_comm, eNorm_eq_nnNorm]; exact schattenQuasiGauge_le_mul_of_sv_le hp fun n ↦
    (T.singularValue_comp_le_right B n).trans_eq (mul_comm _ _)

/-- Two-sided ideal inequality for `schattenQuasiGauge p` ($p > 0$). -/
theorem schattenQuasiGauge_comp_comp_le {p : ℝ} (hp : 0 < p) (A : G →L[𝕜] H) (T : F →L[𝕜] G)
    (B : E →L[𝕜] F) : (A.comp (T.comp B)).schattenQuasiGauge p ≤
      ‖A‖ₑ * T.schattenQuasiGauge p * ‖B‖ₑ :=
  (schattenQuasiGauge_comp_le_left hp A (T.comp B)).trans <| by
    rw [mul_assoc]; exact mul_le_mul_right (schattenQuasiGauge_comp_le_right hp T B) ‖A‖ₑ

theorem MemSchatten.comp_left {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) (A : F →L[𝕜] G) :
    (A.comp T).MemSchatten p := (memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr <|
  (schattenQuasiGauge_comp_le_left hT.pos A T).trans_lt <|
    ENNReal.mul_lt_top eNorm_lt_top ((memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT)

theorem MemSchatten.comp_right {p : ℝ} {T : F →L[𝕜] G} (hT : T.MemSchatten p) (B : E →L[𝕜] F) :
    (T.comp B).MemSchatten p := (memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr <|
  (schattenQuasiGauge_comp_le_right hT.pos T B).trans_lt <|
    ENNReal.mul_lt_top ((memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT) eNorm_lt_top

theorem MemSchatten.comp_comp {p : ℝ} {T : F →L[𝕜] G} (hT : T.MemSchatten p) (A : G →L[𝕜] H)
    (B : E →L[𝕜] F) : (A.comp (T.comp B)).MemSchatten p := (hT.comp_right B).comp_left A

/-- Invariance of `schattenQuasiGauge p` under linear isometric equivalences. -/
@[simp, grind =] theorem schattenQuasiGauge_comp_linearIsometryEquiv (p : ℝ) (T : E →L[𝕜] F)
    (e : G ≃ₗᵢ[𝕜] E) (f : F ≃ₗᵢ[𝕜] H) : (f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.toLinearIsometry.toContinuousLinearMap).schattenQuasiGauge p = T.schattenQuasiGauge p := by
  simp only [schattenQuasiGauge_def, singularValue_comp_linearIsometryEquiv]

@[grind =] theorem memSchatten_comp_linearIsometryEquiv_iff (p : ℝ) (T : E →L[𝕜] F)
    (e : G ≃ₗᵢ[𝕜] E) (f : F ≃ₗᵢ[𝕜] H) : (f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.toLinearIsometry.toContinuousLinearMap).MemSchatten p ↔ T.MemSchatten p := by
  simp only [memSchatten_iff_schattenQuasiGauge_lt_top, schattenQuasiGauge_comp_linearIsometryEquiv]

/-- Every finite-rank operator belongs to $\mathcal{S}_p$ for every $p > 0$. -/
theorem memSchatten_of_rank_le {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.MemSchatten p := (memSchatten_def p T).mpr ⟨hp,
  summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
    rw [singularValue_eq_zero_of_rank_le
      (hT.trans (by exact_mod_cast (not_lt.mp (Finset.mem_range.not.mp hk)))),
      NNReal.coe_zero, Real.zero_rpow hp.ne']⟩

private theorem tsum_singularValue_add_rpow_le_of_mul {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (hpow : ∀ a b : ℝ≥0∞, (a + b) ^ p ≤ C * (a ^ p + b ^ p)) (S T : E →L[𝕜] F) :
    ∑' k : ℕ, ((S + T).singularValue k : ℝ≥0∞) ^ p ≤ 2 * C *
      ((∑' n : ℕ, (S.singularValue n : ℝ≥0∞) ^ p) + ∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) := by
  have heven (k : ℕ) : ((S + T).singularValue (2 * k) : ℝ≥0∞) ^ p ≤
      C * ((S.singularValue k : ℝ≥0∞) ^ p + (T.singularValue k : ℝ≥0∞) ^ p) :=
    (ENNReal.rpow_le_rpow
      (by exact_mod_cast (by simpa only [two_mul] using S.singularValue_add_index_le T k k))
      hp.le).trans (hpow _ _)
  have hodd (k : ℕ) : ((S + T).singularValue (2 * k + 1) : ℝ≥0∞) ^ p ≤
      C * ((S.singularValue k : ℝ≥0∞) ^ p + (T.singularValue k : ℝ≥0∞) ^ p) :=
    (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr
      ((S + T).antitone_singularValue (Nat.le_succ (2 * k)))) hp.le).trans (heven k)
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  refine (add_le_add (tsum_le_tsum heven) (tsum_le_tsum hodd)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_add, ← two_mul, mul_assoc]

/-- **Quasi-triangle $p$-power sum inequality ($0 < p \le 1$)**:
$\sum_k a_k(S + T)^p \le 2 (\sum_n a_n(S)^p + \sum_n a_n(T)^p)$. -/
theorem tsum_singularValue_add_rpow_le_of_le_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (S T : E →L[𝕜] F) : ∑' k : ℕ, ((S + T).singularValue k : ℝ≥0∞) ^ p ≤
      2 * ((∑' n : ℕ, (S.singularValue n : ℝ≥0∞) ^ p) +
        ∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) := by
  simpa only [mul_one] using tsum_singularValue_add_rpow_le_of_mul hp (C := 1)
    (fun a b ↦ by simpa only [one_mul] using ENNReal.rpow_add_le_add_rpow a b hp.le hp1) S T

/-- General quasi-triangle $p$-power sum inequality valid for all $p > 0$. -/
theorem tsum_singularValue_add_rpow_le {p : ℝ} (hp : 0 < p) (S T : E →L[𝕜] F) :
    ∑' k : ℕ, ((S + T).singularValue k : ℝ≥0∞) ^ p ≤ 2 * (2 : ℝ≥0∞) ^ p *
      ((∑' n : ℕ, (S.singularValue n : ℝ≥0∞) ^ p) + ∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) :=
  tsum_singularValue_add_rpow_le_of_mul hp (fun a b ↦
    (ENNReal.rpow_le_rpow (y := 2 * max a b)
      (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) hp.le).trans <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; gcongr
        rcases le_total a b with h | h <;> simp [h]) S T

theorem MemSchatten.add {p : ℝ} {S T : E →L[𝕜] F} (hS : S.MemSchatten p) (hT : T.MemSchatten p) :
    (S + T).MemSchatten p := memSchatten_iff_tsum_ne_top.mpr ⟨hS.pos, ne_top_of_le_ne_top
  (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hS.pos.le ENNReal.ofNat_ne_top))
    (ENNReal.add_ne_top.mpr ⟨hS.tsum_ne_top, hT.tsum_ne_top⟩))
  (tsum_singularValue_add_rpow_le hS.pos S T)⟩

theorem MemSchatten.sub {p : ℝ} {S T : E →L[𝕜] F} (hS : S.MemSchatten p) (hT : T.MemSchatten p) :
    (S - T).MemSchatten p := by rw [sub_eq_add_neg]; exact hS.add hT.neg

variable (𝕜 E F) in
/-- The **quasi-Schatten submodule** $\mathcal{S}_p(E, F) \subseteq \mathcal{L}(E, F)$ ($p > 0$). -/
def schattenSubmodule (p : ℝ) (hp : 0 < p) : Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {T | T.MemSchatten p}
  zero_mem' := memSchatten_zero hp
  add_mem' hS hT := hS.add hT
  smul_mem' c _ hT := hT.smul c

@[simp, grind =] theorem mem_schattenSubmodule_iff {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T ∈ schattenSubmodule 𝕜 E F p hp ↔ T.MemSchatten p := Iff.rfl

/-- **Exponent monotonicity**: $\|T\|_{\mathcal{S}_q} \le \|T\|_{\mathcal{S}_p}$ ($0 < p \le q$). -/
theorem schattenQuasiGauge_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (T : E →L[𝕜] F) :
    T.schattenQuasiGauge q ≤ T.schattenQuasiGauge p := by
  rw [schattenQuasiGauge_of_pos (hp.trans_le hpq), schattenQuasiGauge_of_pos hp]
  exact ENNReal.Lq_le_Lp_tsum (fun n ↦ (T.singularValue n : ℝ≥0∞)) hp hpq

theorem MemSchatten.mono_exponent {p q : ℝ} {T : E →L[𝕜] F} (hpq : p ≤ q) (hT : T.MemSchatten p) :
    T.MemSchatten q := (memSchatten_iff_schattenQuasiGauge_lt_top q T).mpr <|
  (schattenQuasiGauge_le_of_le hT.pos hpq T).trans_lt
    ((memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT)

/-- Lower semicontinuity of `schattenQuasiGauge p` in the operator-norm topology ($p > 0$). -/
theorem lowerSemicontinuous_schattenQuasiGauge {p : ℝ} (hp : 0 < p) :
    LowerSemicontinuous (schattenQuasiGauge p : (E →L[𝕜] F) → ℝ≥0∞) := by
  rw [show (schattenQuasiGauge p : (E →L[𝕜] F) → ℝ≥0∞) =
      fun T ↦ (∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) from
    funext (schattenQuasiGauge_of_pos hp)]
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
    (lowerSemicontinuous_tsum fun n ↦ (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_coe.comp (continuous_singularValue n))).lowerSemicontinuous)
    fun _ _ hle ↦ ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp.le)

/-- The approximation numbers of any quasi-Schatten operator tend to zero. -/
theorem MemSchatten.tendsto_singularValue {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    Tendsto T.singularValue atTop (𝓝 0) := by
  have hinv := ((Real.continuous_rpow_const (one_div_nonneg.mpr hT.pos.le)).tendsto 0).comp
    hT.summable.tendsto_atTop_zero
  rw [Real.zero_rpow (one_div_pos.mpr hT.pos).ne'] at hinv
  exact NNReal.tendsto_coe.mp <| hinv.congr fun n ↦ by
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (T.singularValue n).coe_nonneg, mul_one_div_cancel hT.pos.ne',
      Real.rpow_one]
end Basic
section Compact
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
/-- Over a locally compact field and Banach codomain, every quasi-Schatten operator is compact. -/
theorem MemSchatten.isCompactOperator {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemSchatten p) :
    IsCompactOperator T := isCompactOperator_of_tendsto_singularValue hT.tendsto_singularValue
end Compact
section HilbertBridge
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
/-- For $1 \le p < \infty$, `schattenQuasiGauge p` coincides with `TauCeti`'s Schatten gauge. -/
theorem schattenQuasiGauge_eq_gauge_schatten {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    T.schattenQuasiGauge p = (TauCeti.OperatorIdealFamily.schatten 𝕜 p hp).gauge T := by
  rw [schattenQuasiGauge_of_pos (zero_lt_one.trans_le hp),
    TauCeti.OperatorIdealFamily.gauge_schatten]

/-- For $1 \le p < \infty$, `MemSchatten p` coincides with `TauCeti`'s Schatten submodule. -/
theorem memSchatten_iff_mem_finiteSubmodule_schatten {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    T.MemSchatten p ↔
      T ∈ ((TauCeti.OperatorIdealFamily.schatten 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff, memSchatten_iff,
    ← NNReal.summable_coe]; simp only [NNReal.coe_rpow, zero_lt_one.trans_le hp, true_and]

/-- Adjoint invariance of `schattenQuasiGauge p` on Hilbert spaces. -/
@[simp, grind =] theorem schattenQuasiGauge_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    (T†).schattenQuasiGauge p = T.schattenQuasiGauge p := by
  simp only [schattenQuasiGauge_def, singularValue_adjoint]

@[grind =] theorem memSchatten_adjoint_iff (p : ℝ) (T : E →L[𝕜] F) :
    (T†).MemSchatten p ↔ T.MemSchatten p := by
  simp only [memSchatten_iff_schattenQuasiGauge_lt_top, schattenQuasiGauge_adjoint]
end HilbertBridge
end ContinuousLinearMap

namespace lp
section DecreasingMergeSum
private theorem le_decreasingMerge_left {a b : ℕ → ℝ≥0} (ha : Antitone a) (hb : Antitone b)
    (n : ℕ) : a n ≤ TauCeti.decreasingMerge a b n :=
  (TauCeti.le_decreasingMerge_iff ha hb).mpr
    ⟨n + 1, 0, rfl, fun _ hk ↦ ha (Nat.lt_succ_iff.mp hk), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

private theorem count_setOf_le_decreasingMerge {a b : ℕ → ℝ≥0} (ha : Antitone a) (hb : Antitone b)
    (s : ℝ≥0) : Measure.count {n : ℕ | s ≤ TauCeti.decreasingMerge a b n} =
      Measure.count {n : ℕ | s ≤ a n} + Measure.count {n : ℕ | s ≤ b n} := by
  have hall {c : ℕ → ℝ≥0} (hc : Antitone c) (hinf : ¬ {n : ℕ | s ≤ c n}.Finite) (n : ℕ) :
      s ≤ c n := by obtain ⟨k, hk, hnk⟩ := Set.Infinite.exists_gt hinf n; exact hk.trans (hc hnk.le)
  have hiff_lt {c : ℕ → ℝ≥0} (hc : Antitone c) (hf : {n : ℕ | s ≤ c n}.Finite) (k : ℕ) :
      s ≤ c k ↔ k < hf.toFinset.card := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ by_contra fun h ↦ ?_⟩
    · have := Finset.card_le_card (s := Finset.range (k + 1)) (t := hf.toFinset) fun j hj ↦
        hf.mem_toFinset.mpr (hk.trans (hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
      rw [Finset.card_range] at this; omega
    · have := Finset.card_le_card (s := hf.toFinset) (t := Finset.range k) fun j hj ↦
        Finset.mem_range.mpr (by_contra fun hkj ↦
          h ((hf.mem_toFinset.mp hj).trans (hc (not_lt.mp hkj))))
      rw [Finset.card_range] at this; omega
  by_cases hfa : {n : ℕ | s ≤ a n}.Finite
  · by_cases hfb : {n : ℕ | s ≤ b n}.Finite
    · set Ia := hfa.toFinset.card; set Ib := hfb.toFinset.card
      have hM : {n : ℕ | s ≤ TauCeti.decreasingMerge a b n} = ↑(Finset.range (Ia + Ib)) := by
        ext n; rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range,
          TauCeti.le_decreasingMerge_iff ha hb]
        refine ⟨fun ⟨i, j, hij, hi, hj⟩ ↦ ?_, fun hn ↦
          ⟨min (n + 1) Ia, n + 1 - min (n + 1) Ia, by omega,
            fun k hk ↦ (hiff_lt ha hfa k).mpr (by omega),
            fun k hk ↦ (hiff_lt hb hfb k).mpr (by omega)⟩⟩
        have : i ≤ Ia := by_contra fun h ↦
          absurd ((hiff_lt ha hfa Ia).mp (hi Ia (not_le.mp h))) (lt_irrefl _)
        have : j ≤ Ib := by_contra fun h ↦
          absurd ((hiff_lt hb hfb Ib).mp (hj Ib (not_le.mp h))) (lt_irrefl _)
        omega
      rw [hM, Measure.count_apply_finset, Measure.count_apply_finite _ hfa,
        Measure.count_apply_finite _ hfb, Finset.card_range]; exact_mod_cast rfl
    · rw [Measure.count_apply_infinite hfb, add_top, Measure.count_apply_infinite]
      exact Set.infinite_univ.mono fun n _ ↦ by
        rw [Set.mem_ofPred_eq, TauCeti.decreasingMerge_comm]
        exact (hall hb hfb n).trans (le_decreasingMerge_left hb ha n)
  · rw [Measure.count_apply_infinite hfa, top_add, Measure.count_apply_infinite]
    exact Set.infinite_univ.mono fun n _ ↦ (hall ha hfa n).trans (le_decreasingMerge_left ha hb n)

/-- **Additivity of power sums under generalized decreasing merge**: for any antitone sequences
`a b : ℕ → ℝ≥0` and $p > 0$, $\sum_n (a \sqcup_\downarrow b)_n^p = \sum_n a_n^p + \sum_n b_n^p$. -/
theorem tsum_decreasingMerge_rpow {a b : ℕ → ℝ≥0} (ha : Antitone a) (hb : Antitone b)
    {p : ℝ} (hp : 0 < p) : ∑' n : ℕ, (↑(TauCeti.decreasingMerge a b n) : ℝ≥0∞) ^ p =
      (∑' n : ℕ, (a n : ℝ≥0∞) ^ p) + ∑' n : ℕ, (b n : ℝ≥0∞) ^ p := by
  have hlayer (c : ℕ → ℝ≥0) : ∑' n : ℕ, (c n : ℝ≥0∞) ^ p =
      ∫⁻ t in Ioi (0 : ℝ), Measure.count {n : ℕ | t ≤ (c n : ℝ) ^ p} := by
    rw [← lintegral_count, ← lintegral_eq_lintegral_meas_le Measure.count
      (.of_forall fun n ↦ Real.rpow_nonneg (c n).coe_nonneg p) Measurable.of_discrete.aemeasurable]
    exact lintegral_congr fun n ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (c n).coe_nonneg hp.le, ENNReal.ofReal_coe_nnreal]
  rw [hlayer, hlayer, hlayer, ← lintegral_add_left
    (Antitone.measurable fun s t hst ↦ measure_mono fun n hn ↦ hst.trans hn)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  set s : ℝ≥0 := ⟨t ^ p⁻¹, Real.rpow_nonneg (mem_Ioi.mp ht).le _⟩
  have hiff (c : ℕ → ℝ≥0) : {n : ℕ | t ≤ (c n : ℝ) ^ p} = {n : ℕ | s ≤ c n} := by
    ext n; simp only [Set.mem_ofPred_eq]; rw [← NNReal.coe_le_coe]
    exact (Real.rpow_inv_le_iff_of_pos (mem_Ioi.mp ht).le (c n).coe_nonneg hp).symm
  change Measure.count {n : ℕ | t ≤ (↑(TauCeti.decreasingMerge a b n) : ℝ) ^ p} =
    Measure.count {n : ℕ | t ≤ (a n : ℝ) ^ p} + Measure.count {n : ℕ | t ≤ (b n : ℝ) ^ p}
  rw [hiff, hiff, hiff, count_setOf_le_decreasingMerge ha hb s]
end DecreasingMergeSum
section DirectSum
private theorem two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private theorem lp_two_norm_sq {α : Type*} {G : α → Type*} [∀ a, NormedAddCommGroup (G a)]
    (z : lp G 2) : ‖z‖ ^ 2 = ∑' a, ‖z a‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum two_toReal_pos z

private theorem eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private theorem summable_rpow_of_tsum_coe_ne_top {α : Type*} {f : α → ℝ≥0} {p : ℝ} (hp : 0 < p)
    (h : ∑' a : α, (f a : ℝ≥0∞) ^ p ≠ ⊤) : Summable fun a : α ↦ (f a : ℝ) ^ p := by
  rw [show (fun a : α ↦ (f a : ℝ≥0∞) ^ p) = fun a : α ↦ ((f a ^ p : ℝ≥0) : ℝ≥0∞) from
      funext fun a ↦ (ENNReal.coe_rpow_of_nonneg _ hp.le).symm,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at h
  simpa only [NNReal.coe_rpow] using h

private def splitSingleEquiv {α 𝕜 : Type*} [RCLike 𝕜] [DecidableEq α] (G : α → Type*)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)] (a : α) :
    lp G 2 ≃ₗᵢ[𝕜] WithLp 2 (G a × lp (fun i : {i : α // i ≠ a} ↦ G i.val) 2) where
  toFun x := WithLp.toLp 2 (x a, ⟨fun i ↦ x i.val, (memℓp_gen_iff two_toReal_pos).mpr <|
    ((memℓp_gen_iff two_toReal_pos).mp (lp.memℓp x)).comp_injective Subtype.val_injective⟩)
  invFun y :=
    let f : ∀ i : α, G i := fun i ↦ if h : i = a then h ▸ y.fst else y.snd ⟨i, h⟩
    ⟨f, by
      rw [memℓp_gen_iff two_toReal_pos]
      refine (Equiv.sumCompl (· = a)).summable_iff.mp <| Summable.sum
        (f := fun w ↦ ‖f (Equiv.sumCompl (· = a) w)‖ ^ (2 : ℝ≥0∞).toReal)
        (hasSum_fintype _).summable
        (((memℓp_gen_iff two_toReal_pos).mp (lp.memℓp y.snd)).congr fun ⟨i, hi⟩ ↦
          congrArg (‖·‖ ^ (2 : ℝ≥0∞).toReal) <| by
            dsimp only [Function.comp_apply, Equiv.sumCompl_apply_inr, f]; simp [hi])⟩
  left_inv x := by ext i; simp only [lp.coe_mk]; split_ifs with h <;> [subst h; skip] <;> rfl
  right_inv y := (WithLp.ext_iff 2).mpr <|
    Prod.ext (by simp) (lp.ext <| funext fun ⟨i, hi⟩ ↦ by simp [hi])
  map_add' _ _ := (WithLp.ext_iff 2).mpr <| Prod.ext rfl (lp.ext rfl)
  map_smul' _ _ := (WithLp.ext_iff 2).mpr <| Prod.ext rfl (lp.ext rfl)
  norm_map' x := by
    refine eq_of_sq_eq_of_nonneg (WithLp.prod_norm_nonneg _) (norm_nonneg x) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, lp_two_norm_sq, lp_two_norm_sq]
    have hs : Summable fun i : α ↦ ‖x i‖ ^ 2 := by
      simpa [Real.rpow_two] using (memℓp_gen_iff two_toReal_pos).mp (lp.memℓp x)
    have h1 : Summable ((fun z ↦ ‖x (Equiv.sumCompl (· = a) z)‖ ^ 2) ∘ Sum.inl) :=
      (hasSum_fintype _).summable
    have h2 : Summable ((fun z ↦ ‖x (Equiv.sumCompl (· = a) z)‖ ^ 2) ∘ Sum.inr) :=
      hs.comp_injective Subtype.val_injective
    rw [← (Equiv.sumCompl (· = a)).tsum_eq (fun i ↦ ‖x i‖ ^ 2), Summable.tsum_sum h1 h2]
    congr 1; exact ((tsum_fintype _).trans <| by simp [Finset.univ_unique]; rfl).symm

private theorem tsum_singularValue_mapCLM_trunc_card {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p) :
    ∀ (n : ℕ) {α : Type*} [DecidableEq α] {G₁ G₂ : α → Type*}
      [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, InnerProductSpace 𝕜 (G₁ i)]
      [∀ i, CompleteSpace (G₁ i)] [∀ i, NormedAddCommGroup (G₂ i)]
      [∀ i, InnerProductSpace 𝕜 (G₂ i)] (T : ∀ i, G₁ i →L[𝕜] G₂ i) {K : ℝ} (hK : 0 ≤ K)
      (hTK : ∀ i, ‖T i‖ ≤ K) (s : Finset α), s.card = n →
      ∑' k : ℕ, ((lp.mapCLM 2 (fun i ↦ if i ∈ s then T i else 0) hK fun i ↦ by
          split_ifs <;> [exact hTK i; simpa using hK]).singularValue k : ℝ≥0∞) ^ p =
        ∑ i ∈ s, ∑' k : ℕ, ((T i).singularValue k : ℝ≥0∞) ^ p
  | 0, α, _, G₁, G₂, _, _, _, _, _, T, K, hK, hTK, s, hs => by
    rw [Finset.card_eq_zero.mp hs,
      show lp.mapCLM 2 (fun i : α ↦ if i ∈ (∅ : Finset α) then T i else 0) hK (fun i ↦ by
        split_ifs <;> [exact hTK i; simpa using hK]) = 0 by ext x i; simp]
    simp [ENNReal.zero_rpow_of_pos hp]
  | n + 1, α, _, G₁, G₂, _, _, _, _, _, T, K, hK, hTK, s, hs => by
    obtain ⟨a, t, ha, rfl, hcard⟩ := Finset.card_eq_succ.mp hs
    set e₁ := splitSingleEquiv (𝕜 := 𝕜) G₁ a; set e₂ := splitSingleEquiv (𝕜 := 𝕜) G₂ a
    set M := lp.mapCLM 2 (fun i ↦ if i ∈ insert a t then T i else 0) hK fun i ↦ by
      split_ifs <;> [exact hTK i; simpa using hK]
    let t' : Finset {i : α // i ≠ a} := t.subtype (· ≠ a)
    set Mt := lp.mapCLM 2 (fun i : {i : α // i ≠ a} ↦ if i ∈ t' then T i.val else 0) hK fun i ↦ by
      split_ifs <;> [exact hTK i.val; simpa using hK]
    have hconj : e₂.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
        e₁.symm.toLinearIsometry.toContinuousLinearMap = (T a).withLpProdMap 2 Mt := by
      refine ContinuousLinearMap.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := e₁.surjective y
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
      refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ (lp.ext <| funext fun ⟨i, hi⟩ ↦ ?_))
      · dsimp only [e₁, e₂, splitSingleEquiv, ContinuousLinearMap.withLpProdMap_apply,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]; simp [M]
      · dsimp only [e₁, e₂, splitSingleEquiv, ContinuousLinearMap.withLpProdMap_apply,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]; simp [M, Mt, t', hi]
    have hsv (k : ℕ) : M.singularValue k =
        TauCeti.decreasingMerge (T a).singularValue Mt.singularValue k := by
      have h1 := ContinuousLinearMap.singularValue_comp_linearIsometryEquiv M e₁.symm e₂ k
      rw [hconj, ContinuousLinearMap.singularValue_withLpProdMap] at h1; exact h1.symm
    have ht' : t'.card = n := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx ↦ ne_of_mem_of_not_mem hx ha,
        hcard]
    simp_rw [hsv]; rw [tsum_decreasingMerge_rpow (T a).antitone_singularValue
      Mt.antitone_singularValue hp, tsum_singularValue_mapCLM_trunc_card hp n
        (fun i : {i : α // i ≠ a} ↦ T i.val) hK (fun i ↦ hTK i.val) t' ht', Finset.sum_insert ha]
    exact congrArg _ <| Finset.sum_subtype_of_mem
      (fun x ↦ ∑' k : ℕ, ((T x).singularValue k : ℝ≥0∞) ^ p) fun x hx ↦ ne_of_mem_of_not_mem hx ha
variable {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
/-- **Exact quasi-Schatten direct-sum identity**: for any uniformly bounded family of Hilbert-space
operators `T i : E i →L[𝕜] F i` and $p > 0$,
$\sum_n a_n(\bigoplus_i T_i)^p = \sum_i \sum_n a_n(T_i)^p$. -/
theorem tsum_singularValue_mapCLM_rpow (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) {p : ℝ} (hp : 0 < p) :
    ∑' n : ℕ, ((lp.mapCLM 2 T hK hTK).singularValue n : ℝ≥0∞) ^ p =
      ∑' i : ι, ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p := by
  classical
  set M := lp.mapCLM 2 T hK hTK
  let trunc (s : Finset ι) : lp E 2 →L[𝕜] lp F 2 :=
    lp.mapCLM 2 (fun i ↦ if i ∈ s then T i else 0) hK fun i ↦ by
      split_ifs <;> [exact hTK i; simpa using hK]
  have htrunc_eq (s : Finset ι) : ∑' n : ℕ, ((trunc s).singularValue n : ℝ≥0∞) ^ p =
      ∑ i ∈ s, ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p :=
    tsum_singularValue_mapCLM_trunc_card hp s.card T hK hTK s rfl
  have htrunc_le (s : Finset ι) (n : ℕ) : (trunc s).singularValue n ≤ M.singularValue n := by
    let P : lp F 2 →L[𝕜] lp F 2 := lp.mapCLM 2
      (fun i ↦ if i ∈ s then ContinuousLinearMap.id 𝕜 (F i) else 0) zero_le_one
        fun i ↦ by split_ifs <;> [exact ContinuousLinearMap.norm_id_le; simp]
    have hPM : trunc s = P.comp M := by ext x i; by_cases hi : i ∈ s <;> simp [trunc, P, M, hi]
    have hP1 : ‖P‖₊ ≤ 1 := by
      exact_mod_cast lp.norm_mapCLM_le 2 _ zero_le_one (fun i ↦ by
        split_ifs <;> [exact ContinuousLinearMap.norm_id_le; simp])
    rw [hPM]; exact (P.singularValue_comp_le_left M n).trans
      ((mul_le_mul_of_nonneg_right hP1 zero_le).trans_eq (one_mul _))
  refine le_antisymm ?_ ?_
  · set R := ∑' i : ι, ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p
    by_cases hR : R = ⊤
    · rw [hR]; exact le_top
    · have hsumm : Summable fun i : ι ↦ ‖T i‖ ^ p :=
        summable_rpow_of_tsum_coe_ne_top (f := fun i ↦ ‖T i‖₊) hp <|
          ne_top_of_le_ne_top hR <| tsum_le_tsum fun i ↦ by
            simpa [ContinuousLinearMap.singularValue_zero] using
              le_tsum (f := fun n : ℕ ↦ ((T i).singularValue n : ℝ≥0∞) ^ p) 0
      have htend_op : Tendsto trunc atTop (𝓝 M) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hfin : {i : ι | ε / 2 ≤ ‖T i‖}.Finite :=
          (Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hsumm.tendsto_cofinite_zero
            ((ε / 2) ^ p) (Real.rpow_pos_of_pos (half_pos hε) p))).subset fun i hi ↦ by
            simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), not_lt]
            exact Real.rpow_le_rpow (half_pos hε).le hi hp.le
        refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
        have hsub : M - trunc s = lp.mapCLM 2 (fun i ↦ if i ∈ s then 0 else T i)
            (half_pos hε).le fun i ↦ by
              split_ifs with hi
              · simp [(half_pos hε).le]
              · by_contra hgt; exact hi (hs (hfin.mem_toFinset.mpr (not_le.mp hgt).le)) := by
          ext x i; by_cases hi : i ∈ s <;> simp [M, trunc, hi]
        rw [hsub]; exact (lp.norm_mapCLM_le 2 _ (half_pos hε).le _).trans_lt (half_lt_self hε)
      refine ENNReal.tsum_le_of_sum_range_le fun N ↦ le_of_tendsto (tendsto_finsetSum _ fun n _ ↦
          ((ENNReal.continuous_rpow_const.comp (ENNReal.continuous_coe.comp
            (ContinuousLinearMap.continuous_singularValue n))).tendsto M).comp htend_op)
        (Eventually.of_forall fun s ↦ (sum_le_tsum _).trans <|
          (htrunc_eq s).trans_le (sum_le_tsum _))
  · rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_; rw [← htrunc_eq s]
    exact tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (htrunc_le s n)) hp.le

/-- Exact quasi-Schatten $p$-gauge formula for an orthogonal Hilbert direct sum ($p > 0$). -/
theorem schattenQuasiGauge_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) {p : ℝ} (hp : 0 < p) : (lp.mapCLM 2 T hK hTK).schattenQuasiGauge p =
      (∑' i : ι, ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) := by
  rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp, tsum_singularValue_mapCLM_rpow T hK hTK hp]

/-- Finite lower bound: $\sum_{i \in s} \|T_i\|^p \le \sum_n a_n(\bigoplus_i T_i)^p$. -/
theorem sum_nnnorm_rpow_le_tsum_singularValue_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) {p : ℝ} (hp : 0 < p) (s : Finset ι) : ∑ i ∈ s, (‖T i‖₊ : ℝ≥0∞) ^ p ≤
      ∑' n : ℕ, ((lp.mapCLM 2 T hK hTK).singularValue n : ℝ≥0∞) ^ p := by
  rw [tsum_singularValue_mapCLM_rpow T hK hTK hp]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simpa [ContinuousLinearMap.singularValue_zero] using
      le_tsum (f := fun n : ℕ ↦ ((T i).singularValue n : ℝ≥0∞) ^ p) 0).trans (sum_le_tsum s)

/-- **Direct-sum lower bound**: $\bigoplus_i T_i \in \mathcal{S}_p \implies
\sum_i \|T_i\|^p < \infty$. -/
theorem summable_norm_rpow_of_memSchatten_mapCLM {T : ∀ i, E i →L[𝕜] F i} {K : ℝ} {hK : 0 ≤ K}
    {hTK : ∀ i, ‖T i‖ ≤ K} {p : ℝ} (hM : (lp.mapCLM 2 T hK hTK).MemSchatten p) :
    Summable fun i : ι ↦ ‖T i‖ ^ p :=
  summable_rpow_of_tsum_coe_ne_top (f := fun i ↦ ‖T i‖₊) hM.pos <|
    ne_top_of_le_ne_top hM.tsum_ne_top <| by
      rw [tsum_eq_iSup_sum]
      exact iSup_le (sum_nnnorm_rpow_le_tsum_singularValue_mapCLM T hK hTK hM.pos)

/-- **Direct-sum membership characterization**: $\bigoplus_i T_i \in \mathcal{S}_p$ iff $p > 0$,
every $T_i \in \mathcal{S}_p$, and $\sum_i \sum_n a_n(T_i)^p < \infty$. -/
theorem memSchatten_mapCLM_iff (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (p : ℝ) : (lp.mapCLM 2 T hK hTK).MemSchatten p ↔
      0 < p ∧ (∀ i, (T i).MemSchatten p) ∧
        Summable fun i : ι ↦ ∑' n : ℕ, ((T i).singularValue n : ℝ) ^ p := by
  rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top]; refine and_congr_right fun hp ↦ ?_
  rw [tsum_singularValue_mapCLM_rpow T hK hTK hp]
  have hconv (hTi : ∀ i, (T i).MemSchatten p) :
      (fun i : ι ↦ ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p) =
        fun i : ι ↦ ((∑' n : ℕ, (T i).singularValue n ^ p : ℝ≥0) : ℝ≥0∞) := funext fun i ↦ by
    rw [ENNReal.coe_tsum (hTi i).summable_nnreal]
    exact tsum_congr fun n ↦ (ENNReal.coe_rpow_of_nonneg _ hp.le).symm
  refine ⟨fun hne ↦ ?_, fun ⟨hTi, hsum⟩ ↦ ?_⟩
  · have hTi (i : ι) : (T i).MemSchatten p :=
      ContinuousLinearMap.memSchatten_iff_tsum_ne_top.mpr ⟨hp, ne_top_of_le_ne_top hne
        (le_tsum (f := fun i ↦ ∑' n : ℕ, ((T i).singularValue n : ℝ≥0∞) ^ p) i)⟩
    rw [hconv hTi, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hne
    exact ⟨hTi, hne.congr fun i ↦ by
      rw [NNReal.coe_tsum]; exact tsum_congr fun n ↦ NNReal.coe_rpow _ _⟩
  · rw [hconv hTi, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    exact hsum.congr fun i ↦ by
      rw [NNReal.coe_tsum]; exact (tsum_congr fun n ↦ NNReal.coe_rpow _ _).symm

/-- **Direct-sum upper bound**: if $p > 0$, every $T_i \in \mathcal{S}_p$, and
$\sum_i \sum_n a_n(T_i)^p < \infty$, then $\bigoplus_i T_i \in \mathcal{S}_p$. -/
theorem memSchatten_mapCLM_of_summable {T : ∀ i, E i →L[𝕜] F i} {K : ℝ} {hK : 0 ≤ K}
    {hTK : ∀ i, ‖T i‖ ≤ K} {p : ℝ} (hp : 0 < p) (hTi : ∀ i, (T i).MemSchatten p)
    (hsum : Summable fun i : ι ↦ ∑' n : ℕ, ((T i).singularValue n : ℝ) ^ p) :
    (lp.mapCLM 2 T hK hTK).MemSchatten p := (memSchatten_mapCLM_iff T hK hTK p).mpr ⟨hp, hTi, hsum⟩
end DirectSum
end lp

namespace MeasureTheory
section SmoothKernel
private theorem iteratedDerivWithin_clm_comp {f : ℝ → ℂ} (L : ℂ →L[ℝ] ℝ) :
    ∀ (m : ℕ), ContDiffOn ℝ m f (Set.Icc (0 : ℝ) 1) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin m (fun x ↦ L (f x)) (Set.Icc (0 : ℝ) 1) t =
        L (iteratedDerivWithin m f (Set.Icc (0 : ℝ) 1) t)
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero]
  | m + 1, hf, t, ht => by
    have hEq := iteratedDerivWithin_clm_comp L m (hf.of_le (by exact_mod_cast Nat.le_succ m))
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr hEq (hEq t ht)]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t
      ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self m)
        (uniqueDiffOn_Icc zero_lt_one)) t ht).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)

private theorem ac_of_le_smul_volume_Icc {μ : Measure ℝ} {Cμ : ℝ≥0}
    (hμ : μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) :
    μ ≪ volume.restrict (Set.Icc (0 : ℝ) 1) :=
  fun s hs ↦ le_antisymm ((hμ s).trans (by simp [hs])) zero_le

private theorem ae_mem_Icc_of_le_smul_volume_Icc {μ : Measure ℝ} {Cμ : ℝ≥0}
    (hμ : μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 :=
  (ac_of_le_smul_volume_Icc hμ) (ae_restrict_mem measurableSet_Icc)

/-- A jointly measurable kernel bounded by `M₀` on `[0, 1] × Y` belongs to `L²(μ ⊗ ν)` whenever
`μ ≤ Cμ • volume.restrict [0, 1]` and `ν` is a finite measure. -/
theorem memLp_uncurry_of_norm_le_Icc {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ}
    {ν : Measure Y} [IsFiniteMeasure ν] {Cμ : ℝ≥0}
    (hμ : μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) {K : ℝ → Y → ℂ} {M₀ : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν))
    (hK_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, ‖K t y‖ ≤ M₀) :
    MemLp (Function.uncurry K) 2 (μ.prod ν) := by
  have : IsFiniteMeasure μ := ⟨(hμ Set.univ).trans_lt (by simp [Real.volume_Icc])⟩
  exact MemLp.of_bound
    (hK_meas.mono_ac ((ac_of_le_smul_volume_Icc hμ).prod Measure.AbsolutelyContinuous.rfl)) M₀ <|
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually
      (ae_mem_Icc_of_le_smul_volume_Icc hμ)).mono fun p hp ↦ hK_bd p.1 hp p.2

private theorem norm_Lp_prod_le_of_lintegral {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ}
    {ν : Measure Y} [IsFiniteMeasure ν] {Cμ : ℝ≥0} {F : Lp ℂ 2 (μ.prod ν)} {D : ℝ} (hD : 0 ≤ D)
    (hlint : ∫⁻ p : ℝ × Y, ‖F p‖ₑ ^ (2 : ℝ) ∂(μ.prod ν) ≤
      (Cμ : ℝ≥0∞) * ν Set.univ * ENNReal.ofReal (D ^ 2)) :
    ‖F‖ ≤ Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) * D := by
  have heLp : eLpNorm F 2 (μ.prod ν) ≤
      ((Cμ : ℝ≥0∞) * ν Set.univ * ENNReal.ofReal (D ^ 2)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable F), eLpNorm',
      ENNReal.toReal_ofNat]; exact ENNReal.rpow_le_rpow hlint (by positivity)
  rw [Lp.norm_def]; refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) <|
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν Set.univ))
      ENNReal.ofReal_ne_top) heLp).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← Measure.real_def, ENNReal.toReal_ofReal (sq_nonneg D), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hD]

private theorem norm_toLp_uncurry_le_of_norm_le_Icc {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ}
    {ν : Measure Y} [IsFiniteMeasure ν] {Cμ : ℝ≥0}
    (hμ : μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) {K : ℝ → Y → ℂ} {M₀ : ℝ}
    (hM₀_nn : 0 ≤ M₀) {K_L2 : Lp ℂ 2 (μ.prod ν)} (hK_ae : K_L2 =ᵐ[μ.prod ν] Function.uncurry K)
    (hK_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, ‖K t y‖ ≤ M₀) :
    ‖K_L2‖ ≤ Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) * M₀ := by
  have : IsFiniteMeasure μ := ⟨(hμ Set.univ).trans_lt (by simp [Real.volume_Icc])⟩
  refine norm_Lp_prod_le_of_lintegral hM₀_nn ?_
  have hbound : ∀ᵐ p : ℝ × Y ∂(μ.prod ν), ‖K_L2 p‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (M₀ ^ 2) := by
    filter_upwards [hK_ae, (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae
      |>.eventually (ae_mem_Icc_of_le_smul_volume_Icc hμ)] with p hp hIcc
    rw [hp, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK_bd p.1 hIcc p.2) 2)
  refine (lintegral_mono_ae hbound).trans ?_
  rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, mul_comm (ENNReal.ofReal _)]
  gcongr; exact (hμ Set.univ).trans_eq (by simp [Real.volume_Icc])

private theorem intervalIntegral_eq_setIntegral_Icc {f : ℝ → ℝ} :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem rank_sum_smulRight_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ℓ : ℕ → E →L[𝕜] 𝕜) (u : ℕ → F) (N : ℕ) :
    (∑ j ∈ Finset.range N, (ℓ j).smulRight (u j)).rank ≤ N := by
  classical
  have hsub : LinearMap.range
      ((∑ j ∈ Finset.range N, (ℓ j).smulRight (u j) : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤
      Submodule.span 𝕜 (↑((Finset.range N).image u) : Set F) := by
    rintro _ ⟨x, rfl⟩; simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hj)))
  exact (Submodule.rank_mono hsub).trans ((rank_span_finset_le _).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_range N).le)))

private theorem aestronglyMeasurable_legendreCoeff_comp {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {K : ℝ → Y → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν)) (j : ℕ) :
    AEStronglyMeasurable (fun y : Y ↦ Polynomial.legendreCoeff (fun t ↦ L (K t y)) j) ν := by
  have hprod : AEStronglyMeasurable
      (fun p : ℝ × Y ↦ L (K p.1 p.2) * Polynomial.shiftedLegendreOrthonormal j p.1)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) :=
    (L.continuous.comp_aestronglyMeasurable hK_meas).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal j).aestronglyMeasurable.comp_fst
  exact hprod.prod_swap.integral_prod_right'.congr <| .of_forall fun y ↦ by
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [Polynomial.legendreCoeff_def, intervalIntegral_eq_setIntegral_Icc]

private theorem abs_legendreCoeff_le_of_bound {f : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M₀) (j : ℕ) :
    |Polynomial.legendreCoeff f j| ≤ M₀ * Real.sqrt (2 * (j : ℝ) + 1) := by
  rw [Polynomial.legendreCoeff_def]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  by_cases hint : IntervalIntegrable
      (fun t ↦ |f t * Polynomial.shiftedLegendreOrthonormal j t|) volume 0 1
  · refine (intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t ht ↦
      by rw [abs_mul]; exact mul_le_mul (hf t ht)
          (Polynomial.abs_shiftedLegendreOrthonormal_le j ht) (abs_nonneg _) hM₀).trans_eq (by simp)
  · rw [intervalIntegral.integral_undef hint]; positivity

private theorem hilbertSchmidtIntegralCLM_prodMul {Y : Type*} [MeasurableSpace Y]
    {μ : Measure ℝ} {ν : Measure Y} [SFinite ν] (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    hilbertSchmidtIntegralCLM (Lp.prodMul u v) = (innerSL ℂ (star v)).smulRight u := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; rw [hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul u v),
    Lp.coeFn_smul (⟪star v, f⟫_ℂ) u] with x hprod hsmul
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    L2.inner_def]
  calc ∫ y, Lp.prodMul u v (x, y) * f y ∂ν
      = ∫ y, u x * (v y * f y) ∂ν := integral_congr_ae (hprod.mono fun y hy ↦ by
          dsimp only; rw [hy, mul_assoc])
    _ = (∫ y, v y * f y ∂ν) * u x := by rw [integral_const_mul, mul_comm]
    _ = (∫ y, ⟪(star v : Lp ℂ 2 ν) y, f y⟫_ℂ ∂ν) * u x := congrArg (· * u x) <|
        integral_congr_ae ((Lp.coeFn_star v).mono fun y hy ↦ by
          dsimp only; rw [hy, Pi.star_apply, RCLike.inner_apply, RCLike.star_def,
            RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])

private theorem norm_sub_legendreApprox_le {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ}
    {ν : Measure Y} [IsFiniteMeasure ν] {Cμ : ℝ≥0}
    (hμ : μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)) {K : ℝ → Y → ℂ} {k : ℕ}
    {E : ℝ} (hE : 0 ≤ E) (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν))
    (hK_cont : ∀ y : Y, ContinuousOn (fun t ↦ K t y) (Set.Icc (0 : ℝ) 1))
    {φ : ℕ → ℝ → ℂ} (hφ : ∀ j, Continuous (φ j))
    {c : ℕ → Y → ℂ} (hc : ∀ j, AEStronglyMeasurable (c j) ν) {F : Lp ℂ 2 (μ.prod ν)}
    (hF_ae : F =ᵐ[μ.prod ν] fun p : ℝ × Y ↦ K p.1 p.2 - ∑ j ∈ Finset.range k, φ j p.1 * c j p.2)
    (hfiber : ∀ y : Y, ∫ t in (0 : ℝ)..1,
      ‖K t y - ∑ j ∈ Finset.range k, φ j t * c j y‖ ^ 2 ≤ 2 * E ^ 2) :
    ‖F‖ ≤ Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) * (Real.sqrt 2 * E) := by
  let KN : ℝ → Y → ℂ := fun t y ↦ ∑ j ∈ Finset.range k, φ j t * c j y
  have hdiff_meas : AEStronglyMeasurable (fun p : ℝ × Y ↦ K p.1 p.2 - KN p.1 p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) :=
    hK_meas.sub <| (Finset.aestronglyMeasurable_sum (Finset.range k) fun j _ ↦
      (hφ j).aestronglyMeasurable.comp_fst.mul (hc j).comp_snd).congr
        (.of_forall fun p ↦ by simp [KN])
  refine norm_Lp_prod_le_of_lintegral (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two,
    lintegral_congr_ae (hF_ae.mono fun p hp ↦ congrArg (‖·‖ₑ ^ (2 : ℝ)) hp)]
  have hsmul_prod : ((Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν =
      (Cμ : ℝ≥0∞) • (volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν := by
    ext s hs; rw [Measure.prod_apply hs, FunLike.coe_smul, Pi.smul_apply, Measure.prod_apply hs,
      lintegral_smul_measure, smul_eq_mul]
  calc ∫⁻ p : ℝ × Y, ‖K p.1 p.2 - KN p.1 p.2‖ₑ ^ (2 : ℝ) ∂(μ.prod ν)
      ≤ (Cμ : ℝ≥0∞) * ∫⁻ y : Y, ∫⁻ t : ℝ, ‖K t y - KN t y‖ₑ ^ (2 : ℝ)
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ∂ν := by
        refine (hsmul_prod ▸ lintegral_mono' (Measure.prod_mono hμ le_rfl) le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_prod_symm _ (hdiff_meas.eNorm.pow_const (2 : ℝ))]
    _ ≤ (Cμ : ℝ≥0∞) * ∫⁻ _ : Y, ENNReal.ofReal (2 * E ^ 2) ∂ν := by
        gcongr with y
        have hint_y : Integrable (fun t ↦ ‖K t y - KN t y‖ ^ 2)
            (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          (((hK_cont y).sub (continuous_finsetSum _ fun j _ ↦
            (hφ j).mul continuous_const).continuousOn).norm.pow 2).integrableOn_Icc
        rw [show ∫⁻ t : ℝ, ‖K t y - KN t y‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
              ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖K t y - KN t y‖ ^ 2) by
            rw [intervalIntegral_eq_setIntegral_Icc,
              ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ sq_nonneg _)]
            exact lintegral_congr fun t ↦ by
              rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]]
        exact ENNReal.ofReal_le_ofReal (hfiber y)
    _ = (Cμ : ℝ≥0∞) * ν Set.univ * ENNReal.ofReal (2 * E ^ 2) := by
        rw [lintegral_const, mul_comm (ENNReal.ofReal _), mul_assoc]

/-- **Algebraic singular-value decay for $C^m$-smooth-left integral kernels**: for every $m \ge 1$,
there exists $C_m > 0$ such that for any finite measure space $(Y, \nu)$, $\mu \le C_\mu \cdot
\mathrm{vol}|_{[0, 1]}$, and bounded jointly measurable $K$ with $t \mapsto K(t, y) \in C^m([0, 1])$
and $\|\partial_t^m K(t, y)\| \le B$, $a_k(\mathcal{T}_K) \le C_m \sqrt{C_\mu \nu(Y)}\, B\, k^{-m}$
for all $k \ge \max(2, m)$. -/
theorem exists_const_singularValue_hilbertSchmidtIntegralCLM_le_of_contDiffOn (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ} {ν : Measure Y}
      [IsFiniteMeasure ν] {Cμ : ℝ≥0}, μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1) →
      ∀ {K : ℝ → Y → ℂ} {M₀ B : ℝ}, 0 ≤ M₀ → 0 ≤ B →
      AEStronglyMeasurable (Function.uncurry K) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, ‖K t y‖ ≤ M₀) →
      (∀ y : Y, ContDiffOn ℝ m (fun t ↦ K t y) (Set.Icc (0 : ℝ) 1)) →
      (∀ y : Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin m (fun t ↦ K t y) (Set.Icc (0 : ℝ) 1) t‖ ≤ B) →
      ∀ {K_L2 : Lp ℂ 2 (μ.prod ν)}, K_L2 =ᵐ[μ.prod ν] Function.uncurry K →
      ∀ k : ℕ, max 2 m ≤ k → ((hilbertSchmidtIntegralCLM K_L2).singularValue k : ℝ) ≤
        C * Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) * B * (k : ℝ) ^ (-(m : ℝ)) := by
  obtain ⟨CJ, hCJ_pos, hCJ⟩ := Polynomial.sqrt_integral_sub_legendreProj_sq_le_of_contDiffOn m
  refine ⟨(2 : ℝ) ^ m * CJ * Real.sqrt 2, by positivity, ?_⟩
  intro Y _ μ ν _ Cμ hμ K M₀ B hM₀ hB hK_meas hK_bd hK_cd hK_deriv K_L2 hK_ae k hk
  have : IsFiniteMeasure μ := ⟨(hμ Set.univ).trans_lt (by simp [Real.volume_Icc])⟩
  set n : ℕ := k - 1; have hn1 : 1 ≤ n := by omega
  have hmn : m ≤ n + 1 := by omega
  have hkn : n + 1 = k := by omega
  let φ : ℕ → ℝ → ℂ := fun j t ↦ (Polynomial.shiftedLegendreOrthonormal j t : ℂ)
  let c : ℕ → Y → ℂ := fun j y ↦ (Polynomial.legendreCoeff (fun t ↦ (K t y).re) j : ℂ) +
    Complex.I * (Polynomial.legendreCoeff (fun t ↦ (K t y).im) j : ℂ)
  have hφ_cont (j : ℕ) : Continuous (φ j) :=
    Complex.continuous_ofReal.comp (Polynomial.continuous_shiftedLegendreOrthonormal j)
  have hφ_memLp (j : ℕ) : MemLp (φ j) 2 μ :=
    MemLp.of_bound (hφ_cont j).aestronglyMeasurable (Real.sqrt (2 * (j : ℝ) + 1)) <|
      (ae_mem_Icc_of_le_smul_volume_Icc hμ).mono fun t ht ↦ by
        simpa only [φ, Complex.norm_real, Real.norm_eq_abs] using
          Polynomial.abs_shiftedLegendreOrthonormal_le j ht
  have hc_meas (j : ℕ) : AEStronglyMeasurable (c j) ν :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_legendreCoeff_comp Complex.reCLM hK_meas j)).add
      (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_legendreCoeff_comp Complex.imCLM hK_meas j)))
  have hc_memLp (j : ℕ) : MemLp (c j) 2 ν :=
    MemLp.of_bound (hc_meas j) (2 * M₀ * Real.sqrt (2 * (j : ℝ) + 1)) <| .of_forall fun y ↦ by
      have hre := abs_legendreCoeff_le_of_bound hM₀ (fun t ht ↦
        (Complex.abs_re_le_norm (K t y)).trans (hK_bd t ht y)) j
      have him := abs_legendreCoeff_le_of_bound hM₀ (fun t ht ↦
        (Complex.abs_im_le_norm (K t y)).trans (hK_bd t ht y)) j
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
  set KN_L2 : Lp ℂ 2 (μ.prod ν) :=
    ∑ j ∈ Finset.range k, Lp.prodMul ((hφ_memLp j).toLp (φ j)) ((hc_memLp j).toLp (c j))
  set E : ℝ := CJ * B * (n : ℝ) ^ (-(m : ℤ))
  have hfiber (y : Y) : ∫ t in (0 : ℝ)..1,
      ‖K t y - ∑ j ∈ Finset.range k, φ j t * c j y‖ ^ 2 ≤ 2 * E ^ 2 := by
    have hcomp_sq (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
        ∫ t in (0 : ℝ)..1, (L (K t y) - Polynomial.legendreProj k (fun s ↦ L (K s y)) t) ^ 2 ≤
          E ^ 2 := by
      have hsup : sSup ((fun t ↦ |iteratedDerivWithin m (fun s ↦ L (K s y))
          (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) ≤ B := by
        refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
        rintro _ ⟨t, ht, rfl⟩; dsimp only
        rw [iteratedDerivWithin_clm_comp L m (hK_cd y) t ht]; exact (hL _).trans (hK_deriv y t ht)
      rw [← hkn]; exact (Real.sqrt_le_iff.mp <|
        (hCJ (fun t ↦ L (K t y)) (L.contDiff.comp_contDiffOn (hK_cd y)) n hn1 hmn).trans
          (show CJ * sSup _ * (n : ℝ) ^ (-(m : ℤ)) ≤ E by dsimp only [E]; gcongr)).2
    have hpt (t : ℝ) : ‖K t y - ∑ j ∈ Finset.range k, φ j t * c j y‖ ^ 2 =
        (Complex.reCLM (K t y) - Polynomial.legendreProj k (fun s ↦ Complex.reCLM (K s y)) t) ^ 2 +
        (Complex.imCLM (K t y) -
          Polynomial.legendreProj k (fun s ↦ Complex.imCLM (K s y)) t) ^ 2 := by
      have hre : (∑ j ∈ Finset.range k, φ j t * c j y).re =
          Polynomial.legendreProj k (fun s ↦ (K s y).re) t := by
        simp only [φ, c, Polynomial.legendreProj_apply, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
          Complex.I_im, sub_zero, zero_mul, add_zero, mul_comm]
      have him : (∑ j ∈ Finset.range k, φ j t * c j y).im =
          Polynomial.legendreProj k (fun s ↦ (K s y).im) t := by
        simp only [φ, c, Polynomial.legendreProj_apply, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_comm]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, sq, sq]
      rfl
    have hint_comp (L : ℂ →L[ℝ] ℝ) : IntervalIntegrable
        (fun t ↦ (L (K t y) - Polynomial.legendreProj k (fun s ↦ L (K s y)) t) ^ 2) volume 0 1 :=
      (((L.contDiff.comp_contDiffOn (hK_cd y)).continuousOn.sub
        (Polynomial.continuous_legendreProj k _).continuousOn).pow 2).intervalIntegrable_of_Icc
          zero_le_one
    simp_rw [hpt]; rw [intervalIntegral.integral_add (hint_comp Complex.reCLM)
      (hint_comp Complex.imCLM)]
    linarith [hcomp_sq Complex.reCLM Complex.abs_re_le_norm,
      hcomp_sq Complex.imCLM Complex.abs_im_le_norm]
  have hdiff_ae : (K_L2 - KN_L2 : Lp ℂ 2 (μ.prod ν)) =ᵐ[μ.prod ν]
      fun p : ℝ × Y ↦ K p.1 p.2 - ∑ j ∈ Finset.range k, φ j p.1 * c j p.2 := by
    have hterm : ∀ j ∈ Finset.range k, (Lp.prodMul ((hφ_memLp j).toLp (φ j))
        ((hc_memLp j).toLp (c j)) : ℝ × Y → ℂ) =ᵐ[μ.prod ν] fun p ↦ φ j p.1 * c j p.2 :=
      fun j _ ↦ by
        filter_upwards [Lp.coeFn_prodMul ((hφ_memLp j).toLp (φ j)) ((hc_memLp j).toLp (c j)),
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually
            (hφ_memLp j).coeFn_toLp,
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae.eventually
            (hc_memLp j).coeFn_toLp] with p hp h1 h2
        rw [hp, h1, h2]
    filter_upwards [Lp.coeFn_sub K_L2 KN_L2, hK_ae, Lp.coeFn_fun_finsetSum (Finset.range k)
      (fun j ↦ Lp.prodMul ((hφ_memLp j).toLp (φ j)) ((hc_memLp j).toLp (c j))),
      (ae_ball_iff (Finset.range k).countable_toSet).mpr hterm] with p hp h1 h2 h3
    rw [hp, Pi.sub_apply, h1, h2]; exact congrArg (K p.1 p.2 - ·) (Finset.sum_congr rfl h3)
  have hnorm_diff := norm_sub_legendreApprox_le hμ (by positivity) hK_meas
    (fun y ↦ (hK_cd y).continuousOn) hφ_cont hc_meas hdiff_ae hfiber
  have hR_rank : (hilbertSchmidtIntegralCLM KN_L2).rank ≤ k := by
    dsimp only [KN_L2]; rw [map_sum]; simp_rw [hilbertSchmidtIntegralCLM_prodMul]
    exact rank_sum_smulRight_le _ _ k
  have hsv_le : ((hilbertSchmidtIntegralCLM K_L2).singularValue k : ℝ) ≤ ‖K_L2 - KN_L2‖ :=
    (NNReal.coe_le_coe.mpr ((hilbertSchmidtIntegralCLM K_L2).singularValue_le_nnnorm_sub
      hR_rank)).trans <| by rw [← map_sub]; exact norm_hilbertSchmidtIntegralCLM_apply_le _
  have hpow_nk : (n : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ m * (k : ℝ) ^ (-(m : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [zpow_neg, zpow_natCast, Real.rpow_neg hk_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (pow_pos hn_pos m) (pow_pos hk_pos m), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hk_pos.le (by exact_mod_cast (by omega : k ≤ 2 * n)) m
  calc ((hilbertSchmidtIntegralCLM K_L2).singularValue k : ℝ)
      ≤ Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) *
          (Real.sqrt 2 * (CJ * B * (n : ℝ) ^ (-(m : ℤ)))) := hsv_le.trans hnorm_diff
    _ ≤ Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) *
          (Real.sqrt 2 * (CJ * B * ((2 : ℝ) ^ m * (k : ℝ) ^ (-(m : ℝ))))) := by gcongr
    _ = (2 : ℝ) ^ m * CJ * Real.sqrt 2 * Real.sqrt ((Cμ : ℝ) * ν.real Set.univ) * B *
          (k : ℝ) ^ (-(m : ℝ)) := by ring

/-- **Quasi-Schatten criterion for $C^m$-smooth-left integral kernels ($p > 1 / m$, including
$0 < p < 1$ for $m \ge 2$)**: under the hypotheses of
`exists_const_singularValue_hilbertSchmidtIntegralCLM_le_of_contDiffOn`, $\mathcal{T}_K \in
\mathcal{S}_p$ with $\sum_k a_k(\mathcal{T}_K)^p \le C_{m,p}(C_\mu \nu(Y))^{p/2}(M_0^p + B^p)$. -/
theorem exists_const_memSchatten_hilbertSchmidtIntegralCLM_of_contDiffOn
    (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp : 1 / (m : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [MeasurableSpace Y] {μ : Measure ℝ} {ν : Measure Y}
      [IsFiniteMeasure ν] {Cμ : ℝ≥0}, μ ≤ (Cμ : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1) →
      ∀ {K : ℝ → Y → ℂ} {M₀ B : ℝ}, 0 ≤ M₀ → 0 ≤ B →
      AEStronglyMeasurable (Function.uncurry K) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, ‖K t y‖ ≤ M₀) →
      (∀ y : Y, ContDiffOn ℝ m (fun t ↦ K t y) (Set.Icc (0 : ℝ) 1)) →
      (∀ y : Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin m (fun t ↦ K t y) (Set.Icc (0 : ℝ) 1) t‖ ≤ B) →
      ∀ {K_L2 : Lp ℂ 2 (μ.prod ν)}, K_L2 =ᵐ[μ.prod ν] Function.uncurry K →
        (hilbertSchmidtIntegralCLM K_L2).MemSchatten p ∧
          ∑' k : ℕ, ((hilbertSchmidtIntegralCLM K_L2).singularValue k : ℝ) ^ p ≤
            C * ((Cμ : ℝ) * ν.real Set.univ) ^ (p / 2) * (M₀ ^ p + B ^ p) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := (one_div_pos.mpr hm_pos).trans hp
  have hmp : 1 < (m : ℝ) * p := (div_lt_iff₀ hm_pos).mp hp |>.trans_eq (mul_comm p (m : ℝ))
  obtain ⟨Cd, hCd_pos, hCd⟩ :=
    exists_const_singularValue_hilbertSchmidtIntegralCLM_le_of_contDiffOn m hm
  have hpsumm : Summable fun k : ℕ ↦ ((k : ℝ) ^ ((m : ℝ) * p))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hmp
  set K₀ : ℕ := max 2 m; set C : ℝ := max (K₀ : ℝ) (Cd ^ p * ∑' k : ℕ, ((k : ℝ) ^ ((m : ℝ) * p))⁻¹)
  refine ⟨C, lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (le_max_left _ _), ?_⟩
  intro Y _ μ ν _ Cμ hμ K M₀ B hM₀ hB hK_meas hK_bd hK_cd hK_deriv K_L2 hK_ae
  set T := hilbertSchmidtIntegralCLM K_L2; set W : ℝ := (Cμ : ℝ) * ν.real Set.univ
  have hsqrt_pow : (Real.sqrt W) ^ p = W ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  let g : ℕ → ℝ := fun k ↦ (if k < K₀ then W ^ (p / 2) * M₀ ^ p else 0) +
    Cd ^ p * W ^ (p / 2) * B ^ p * ((k : ℝ) ^ ((m : ℝ) * p))⁻¹
  have hhead_summ : Summable fun k : ℕ ↦ if k < K₀ then W ^ (p / 2) * M₀ ^ p else 0 :=
    summable_of_ne_finset_zero (s := Finset.range K₀) fun k hk ↦
      ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk
  have htail_summ := hpsumm.mul_left (Cd ^ p * W ^ (p / 2) * B ^ p)
  have hterm_le (k : ℕ) : (T.singularValue k : ℝ) ^ p ≤ g k := by
    dsimp only [g]; by_cases hk : k < K₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hle := ((NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm k)).trans
        (norm_hilbertSchmidtIntegralCLM_apply_le K_L2)).trans
          (norm_toLp_uncurry_le_of_norm_le_Icc hμ hM₀ hK_ae hK_bd)
      exact (Real.rpow_le_rpow (T.singularValue k).coe_nonneg hle hp_pos.le).trans <| by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) hM₀, hsqrt_pow]
        exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_add]
      refine (Real.rpow_le_rpow (T.singularValue k).coe_nonneg
        (hCd hμ hM₀ hB hK_meas hK_bd hK_cd hK_deriv hK_ae k (not_lt.mp hk)) hp_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hB,
        Real.mul_rpow hCd_pos.le (Real.sqrt_nonneg _), hsqrt_pow,
        ← Real.rpow_mul (Nat.cast_nonneg k), neg_mul, Real.rpow_neg (Nat.cast_nonneg k)]
  have hT_summ : Summable fun k : ℕ ↦ (T.singularValue k : ℝ) ^ p :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (T.singularValue k).coe_nonneg _)
      hterm_le (hhead_summ.add htail_summ)
  refine ⟨(ContinuousLinearMap.memSchatten_def p T).mpr ⟨hp_pos, hT_summ⟩, ?_⟩
  have hhead_tsum : ∑' k : ℕ, (if k < K₀ then W ^ (p / 2) * M₀ ^ p else 0) =
      (K₀ : ℝ) * (W ^ (p / 2) * M₀ ^ p) := by
    rw [tsum_eq_sum (s := Finset.range K₀) fun k hk ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk,
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑' k : ℕ, (T.singularValue k : ℝ) ^ p
      ≤ ∑' k : ℕ, g k := hT_summ.tsum_le_tsum hterm_le (hhead_summ.add htail_summ)
    _ = (K₀ : ℝ) * (W ^ (p / 2) * M₀ ^ p) +
          (Cd ^ p * ∑' k : ℕ, ((k : ℝ) ^ ((m : ℝ) * p))⁻¹) * (W ^ (p / 2) * B ^ p) := by
        rw [hhead_summ.tsum_add htail_summ, hhead_tsum, tsum_mul_left]; ring
    _ ≤ C * (W ^ (p / 2) * M₀ ^ p) + C * (W ^ (p / 2) * B ^ p) := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = C * W ^ (p / 2) * (M₀ ^ p + B ^ p) := by ring
end SmoothKernel
end MeasureTheory

namespace lp
/-- Membership of an antitone diagonal operator on `ℓ²(ℕ, 𝕜)` in $\mathcal{S}_p$. -/
theorem memSchatten_diagonalCLM_ofAntitone_iff {𝕜 : Type*} [RCLike 𝕜] {c : ℕ → ℝ≥0}
    (hc : Antitone c) (p : ℝ) : (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)).MemSchatten p ↔
      0 < p ∧ Summable fun n : ℕ ↦ (c n : ℝ) ^ p := by
  simp only [ContinuousLinearMap.memSchatten_iff, singularValue_diagonalCLM_ofAntitone]

private def pSeriesSeq (α : ℝ) : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) ^ (-α)

private theorem antitone_pSeriesSeq {α : ℝ} (hα : 0 ≤ α) : Antitone (pSeriesSeq α) := by
  intro m n hmn; dsimp only [pSeriesSeq]
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]; push_cast
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hm.le, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hm α)
    (Real.rpow_le_rpow hm.le (by exact_mod_cast Nat.add_le_add_right hmn 1) hα)

private theorem summable_pSeriesSeq_rpow_iff {α p : ℝ} :
    (Summable fun n : ℕ ↦ (pSeriesSeq α n : ℝ) ^ p) ↔ 1 < α * p := by
  have heq : (fun n : ℕ ↦ (pSeriesSeq α n : ℝ) ^ p) =
      fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (α * p))⁻¹ := funext fun n ↦ by
    dsimp only [pSeriesSeq]
    rw [NNReal.coe_rpow, ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity)]
    push_cast; rfl
  rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (α * p))⁻¹) 1,
    Real.summable_nat_rpow_inv]

/-- Separation witness between Hilbert–Schmidt ($\mathcal{S}_2$) and trace-class ($\mathcal{S}_1$)
on `ℓ²(ℕ, ℂ)`. -/
theorem exists_memSchatten_two_not_one :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T.MemSchatten 2 ∧ ¬ T.MemSchatten 1 :=
  ⟨lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_pSeriesSeq zero_le_one)),
    by rw [memSchatten_diagonalCLM_ofAntitone_iff, summable_pSeriesSeq_rpow_iff]; norm_num,
    by rw [memSchatten_diagonalCLM_ofAntitone_iff, summable_pSeriesSeq_rpow_iff]; norm_num⟩

/-- Separation witness between $\mathcal{S}_1$ and $\mathcal{S}_{2/3}$ on `ℓ²(ℕ, ℂ)`. -/
theorem exists_memSchatten_one_not_two_thirds :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T.MemSchatten 1 ∧ ¬ T.MemSchatten (2 / 3) :=
  ⟨lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ (antitone_pSeriesSeq (by norm_num : (0 : ℝ) ≤ 3 / 2))),
    by rw [memSchatten_diagonalCLM_ofAntitone_iff, summable_pSeriesSeq_rpow_iff]; norm_num,
    by rw [memSchatten_diagonalCLM_ofAntitone_iff, summable_pSeriesSeq_rpow_iff]; norm_num⟩

/-- Nonzero witness belonging to $\mathcal{S}_{2/3}$ on `ℓ²(ℕ, ℂ)`. -/
theorem exists_ne_zero_memSchatten_two_thirds :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T ≠ 0 ∧ T.MemSchatten (2 / 3) := by
  set T := lp.diagonalCLM (p := 2)
    (lp.ofAntitone ℂ (antitone_pSeriesSeq (by norm_num : (0 : ℝ) ≤ 2)))
  refine ⟨T, fun h0 ↦ (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_,
    by rw [memSchatten_diagonalCLM_ofAntitone_iff, summable_pSeriesSeq_rpow_iff]; norm_num⟩
  have hsv := congrArg (fun S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ S.singularValue 0) h0
  simpa only [T, singularValue_diagonalCLM_ofAntitone, ContinuousLinearMap.zero_singularValue,
    pSeriesSeq, Nat.cast_zero, zero_add, NNReal.one_rpow] using hsv
end lp
