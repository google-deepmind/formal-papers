module

public import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `(q, p)`-Summing Operators, Finite `ℓ_p ↪ ℓ_∞` Factorization, and Cotype Obstructions

This module develops the proved under standard Lean axioms foundational infrastructure connecting
two-exponent
`(q, p)`-summing operators, the `(q, 1)`-summing identity index, finite factorization of
`ℓ_p ↪ ℓ_∞`, and Rademacher cotype:

1. **Two-exponent `(q, p)`-summing gauge and `(q, 1)`-summing identity index**:
   `ContinuousLinearMap.qpSummingENorm`, `TauCeti.IsQPSumming`, `TauCeti.summingOneIdentityIndex`,
   ideal/monotonicity API, `summingOneIdentityIndex 𝕜 X ≤ cotypeIndex X`, and equivalence
   invariance.
2. **Finite factorization of `ℓ_p ↪ ℓ_∞` and bridge from finite representability**:
   `TauCeti.FinitelyFactorsLpInftyWith`, `TauCeti.FinitelyFactorsLpInfty`, exponent
   anti-monotonicity, bi-Lipschitz finite sequence characterization via Hahn--Banach, and the
   bridge `FinitelyRepresentable → FinitelyFactorsLpInftyWith` for every `C > 1`.
3. **Under standard Lean axioms, dimension, cotype, and `(q, 1)`-summing obstructions**: infinite
   dimensionality,
   `cotypeIndex X = 2` in finite dimensions, refutation of the factorization supremum formula in
   finite dimensions, and `p ≤ summingOneIdentityIndex 𝕜 Y ≤ cotypeIndex Y`.
4. **Unconditional (under standard Lean axioms) evaluations and witnesses**: exact evaluations on
   `ℝ`,
   infinite-dimensional inner product spaces, `ℓ_1(ℕ, 𝕜)` (cotype `2` with constant `√2` and
   Rademacher obstruction for `q < 2`), `ℓ_p(ℕ, 𝕜)` (`2 ≤ p < ∞`), `ℓ_∞(ℕ, 𝕜)`, and `C₀(ℕ, 𝕜)`.

## Main declarations

- `ContinuousLinearMap.qpSummingENorm`, `TauCeti.IsQPSumming`, `TauCeti.summingOneIdentityIndex`,
  `TauCeti.HasCotype.qpSummingENorm_id_le`, `TauCeti.HasCotype.isQPSumming_id`,
  `TauCeti.summingOneIdentityIndex_le_cotypeIndex`,
  `TauCeti.summingOneIdentityIndex_eq_of_continuousLinearEquiv`.
- `TauCeti.FinitelyFactorsLpInftyWith`, `TauCeti.FinitelyFactorsLpInfty`,
  `TauCeti.finitelyFactorsLpInfty_ofReal_iff_exists_seq_bounds`,
  `TauCeti.FinitelyRepresentable.finitelyFactorsLpInftyWith`,
  `TauCeti.FinitelyRepresentable.finitelyFactorsLpInfty`.
- `TauCeti.FinitelyFactorsLpInfty.not_finiteDimensional`,
  `TauCeti.cotypeIndex_eq_two_of_finiteDimensional`,
  `TauCeti.not_cotypeIndex_eq_sSup_finitelyFactorsLpInfty_of_finiteDimensional`,
  `TauCeti.FinitelyFactorsLpInfty.not_isQPSumming_id_of_lt`,
  `TauCeti.FinitelyFactorsLpInfty.le_summingOneIdentityIndex`,
  `TauCeti.FinitelyFactorsLpInfty.le_cotypeIndex`.
- `TauCeti.summingOneIdentityIndex_real`, `TauCeti.not_cotypeIndex_le_summingOneIdentityIndex_real`,
  `TauCeti.finitelyFactorsLpInftyWith_two_one_of_innerProductSpace`,
  `TauCeti.summingOneIdentityIndex_of_innerProductSpace`, `TauCeti.hasCotype_lp_one`,
  `TauCeti.cotypeIndex_lp_one`, `TauCeti.not_isQPSumming_id_lp_one_of_lt_two`,
  `TauCeti.summingOneIdentityIndex_lp_one`, `TauCeti.finitelyFactorsLpInftyWith_lp_self`,
  `TauCeti.summingOneIdentityIndex_lp`, `TauCeti.summingOneIdentityIndex_lp_top`,
  `TauCeti.isQPSumming_id_lp_iff_of_two_le`, `TauCeti.finitelyFactorsLpInftyWith_zeroAtInfty`,
  `TauCeti.cotypeIndex_zeroAtInfty`, `TauCeti.summingOneIdentityIndex_zeroAtInfty`.
-/

public section

noncomputable section

open Filter Finset Module
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ZeroAtInfty

/-! ### Private `PiLp` helpers valid for all `q > 0` (including `0 < q < 1`) -/

private lemma piLp_norm_rpow_of_pos {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {q : ℝ≥0∞} (hq : 0 < q.toReal) (x : PiLp q G) :
    ‖x‖ ^ q.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ q.toReal := by
  rw [PiLp.norm_eq_sum hq,
    ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma piLp_norm_zero_all {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (q : ℝ≥0∞) : ‖WithLp.toLp q (fun _ : ι ↦ (0 : E))‖ = 0 := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [PiLp.norm_eq_card]; simp
  · rw [PiLp.norm_eq_ciSup]; simp
  · rw [PiLp.norm_eq_sum hq]; simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

private lemma piLp_norm_smul_of_ne_zero {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {q : ℝ≥0∞} (hq : q ≠ 0) (c : 𝕜) (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ c • x i)‖ = ‖c‖ * ‖WithLp.toLp q x‖ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · simp only [norm_smul]; exact (Real.mul_iSup_of_nonneg (norm_nonneg c) fun i ↦ ‖x i‖).symm
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hq_pos]
    simp only [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← mul_sum,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq_pos.ne', Real.rpow_one]

private lemma piLp_norm_comp_le_of_ne_zero {ι E F : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {q : ℝ≥0∞} (hq : q ≠ 0)
    {g : E → F} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ v, ‖g v‖ ≤ C * ‖v‖) (x : ι → E) :
    ‖WithLp.toLp q (fun i ↦ g (x i))‖ ≤ C * ‖WithLp.toLp q x‖ := by
  refine (PiLp.norm_mono (y := WithLp.toLp q fun i ↦ C • ‖x i‖) fun i ↦ by
    simpa only [PiLp.toLp_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC (norm_nonneg _))] using hg (x i)).trans_eq ?_
  rw [piLp_norm_smul_of_ne_zero hq C (fun i ↦ ‖x i‖), Real.norm_of_nonneg hC,
    PiLp.norm_norm (WithLp.toLp q x)]

private lemma piLp_norm_le_of_exponent_le {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] {q₁ q₂ : ℝ≥0∞} (hq₁ : q₁ ≠ 0) (hq : q₁ ≤ q₂)
    (x : ∀ i, G i) : ‖WithLp.toLp q₂ x‖ ≤ ‖WithLp.toLp q₁ x‖ := by
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp [PiLp.norm_nonneg']
    rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
    · rw [PiLp.norm_eq_ciSup]
    · have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁ hq₁_top
      refine ciSup_le fun i ↦ (Real.rpow_le_rpow_iff (norm_nonneg _)
        (PiLp.norm_nonneg' _) hq₁_pos).1 ?_
      rw [piLp_norm_rpow_of_pos hq₁_pos]
      exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  · have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁ (ne_top_of_le_ne_top hq₂_top hq)
    have hq₁₂ : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hq
    have hq₂_pos : 0 < q₂.toReal := hq₁_pos.trans_le hq₁₂
    set N₁ := ‖WithLp.toLp q₁ x‖
    have hN₁_nn : 0 ≤ N₁ := PiLp.norm_nonneg' _
    have hN₁_pow : ∑ i : ι, ‖x i‖ ^ q₁.toReal = N₁ ^ q₁.toReal :=
      (piLp_norm_rpow_of_pos hq₁_pos (WithLp.toLp q₁ x)).symm
    have hle_coord (i : ι) : ‖x i‖ ≤ N₁ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hq₁_pos).1
        (hN₁_pow ▸ single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i))
    have hsplit (t : ℝ) (ht : 0 ≤ t) :
        t ^ q₂.toReal = t ^ (q₂.toReal - q₁.toReal) * t ^ q₁.toReal := by
      rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hq₂_pos.ne'), sub_add_cancel]
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) hN₁_nn hq₂_pos).1 ?_
    rw [piLp_norm_rpow_of_pos hq₂_pos]
    calc ∑ i : ι, ‖(WithLp.toLp q₂ x).ofLp i‖ ^ q₂.toReal
        ≤ ∑ i : ι, N₁ ^ (q₂.toReal - q₁.toReal) * ‖x i‖ ^ q₁.toReal := sum_le_sum fun i _ ↦ by
            change ‖x i‖ ^ q₂.toReal ≤ _; rw [hsplit _ (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (hle_coord i) (sub_nonneg.2 hq₁₂))
              (Real.rpow_nonneg (norm_nonneg _) _)
      _ = N₁ ^ q₂.toReal := by rw [← mul_sum, hN₁_pow, ← hsplit _ hN₁_nn]

/-! ### Part 1: Two-exponent `(q, p)`-summing gauge and `(q, 1)`-summing identity index -/

namespace ContinuousLinearMap

section QPSumming

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The extended `(q, p)`-summing gauge `π_{q, p}(T) ∈ [0, ∞]` of `T : E →L[𝕜] F` (`1 ≤ p`). -/
def qpSummingENorm (q p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E),
    ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ /
      ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x)

/-- Defining supremum formula for `qpSummingENorm`. -/
theorem qpSummingENorm_def (q p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    T.qpSummingENorm q p =
      ⨆ (n : ℕ) (x : Fin n → E),
        ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ /
          ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x) := (rfl)

/-- On the diagonal `q = p` (`1 ≤ p`), `qpSummingENorm p p` agrees with `summingENorm p`. -/
theorem qpSummingENorm_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) :
    T.qpSummingENorm p p = T.summingENorm p := by
  simp only [qpSummingENorm_def, summingENorm_def, ofReal_norm]

variable {q p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Extended-real characterization of `T.qpSummingENorm q p ≤ C` for `C ≠ ∞`. -/
theorem qpSummingENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} (hC : C ≠ ∞) :
    T.qpSummingENorm q p ≤ C ↔
      ∀ (n : ℕ) (x : Fin n → E),
        ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤
          C * ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x) := by
  simp only [qpSummingENorm_def, iSup_le_iff]
  exact forall₂_congr fun _ _ ↦ ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

/-- Real characterization of `T.qpSummingENorm q p ≤ ENNReal.ofReal C` for `0 ≤ C`. -/
theorem qpSummingENorm_le_ofReal_iff {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C) :
    T.qpSummingENorm q p ≤ ENNReal.ofReal C ↔
      ∀ (n : ℕ) (x : Fin n → E),
        ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤ C * TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
  rw [qpSummingENorm_le_iff ENNReal.ofReal_ne_top]
  exact forall₂_congr fun _ _ ↦ by
    rw [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (apply_nonneg _ _))]

/-- The zero operator has zero `(q, p)`-summing gauge. -/
@[simp]
theorem qpSummingENorm_zero : (0 : E →L[𝕜] F).qpSummingENorm q p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, qpSummingENorm_le_ofReal_iff le_rfl]
  intro _ _; simp [piLp_norm_zero_all]

/-- Positive homogeneity of `qpSummingENorm` for `q ≠ 0`. -/
theorem qpSummingENorm_smul (hq : q ≠ 0) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).qpSummingENorm q p = ‖c‖ₑ * T.qpSummingENorm q p := by
  have h (n : ℕ) (x : Fin n → E) :
      ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ (c • T) (x i))‖ =
        ‖c‖ₑ * ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ := by
    simp only [smul_apply, piLp_norm_smul_of_ne_zero hq, ENNReal.ofReal_mul (norm_nonneg c),
      ofReal_norm]
  simp only [qpSummingENorm_def, h, mul_div_assoc, ENNReal.mul_iSup]

/-- Left ideal inequality `π_{q, p}(A ∘ T) ≤ ‖A‖ * π_{q, p}(T)` for `q ≠ 0`. -/
theorem qpSummingENorm_comp_left_le (hq : q ≠ 0) (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).qpSummingENorm q p ≤ ‖A‖ₑ * T.qpSummingENorm q p := by
  refine iSup₂_le fun n x ↦ ?_
  have hle : ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ (A ∘L T) (x i))‖ ≤
      ‖A‖ₑ * ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg A)]
    exact ENNReal.ofReal_le_ofReal
      (piLp_norm_comp_le_of_ne_zero hq (norm_nonneg A) A.le_opNorm fun i ↦ T (x i))
  calc ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ (A ∘L T) (x i))‖ /
        ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x)
      ≤ ‖A‖ₑ * ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ /
          ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x) := by gcongr
    _ = ‖A‖ₑ * (ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ /
          ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x)) := mul_div_assoc _ _ _
    _ ≤ ‖A‖ₑ * T.qpSummingENorm q p := by
        gcongr
        exact le_iSup₂ (f := fun (n : ℕ) (x : Fin n → E) ↦
          ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ T (x i))‖ /
            ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x)) n x

/-- Right ideal inequality `π_{q, p}(T ∘ B) ≤ π_{q, p}(T) * ‖B‖` for `q ≠ 0`. -/
theorem qpSummingENorm_comp_right_le (hq : q ≠ 0) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).qpSummingENorm q p ≤ T.qpSummingENorm q p * ‖B‖ₑ := by
  rcases eq_or_ne (T.qpSummingENorm q p) ∞ with hT | hT
  · rcases eq_or_ne ‖B‖ₑ 0 with hB | hB
    · have hB' : ‖B‖ = 0 := by simpa using congrArg ENNReal.toReal hB
      have hTB : ‖T ∘L B‖ = 0 :=
        le_antisymm ((opNorm_comp_le T B).trans (by simp [hB'])) (norm_nonneg _)
      have hzero : (T ∘L B).qpSummingENorm q p = 0 := by
        refine le_antisymm ?_ bot_le
        rw [← ENNReal.ofReal_zero, qpSummingENorm_le_ofReal_iff le_rfl]
        intro _ x
        simpa [hTB] using piLp_norm_comp_le_of_ne_zero hq (norm_nonneg _) (T ∘L B).le_opNorm x
      simp [hzero]
    · simp [hT, ENNReal.top_mul hB]
  · rw [qpSummingENorm_le_iff (ENNReal.mul_ne_top hT eNorm_ne_top)]
    intro n x
    calc ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ (T ∘L B) (x i))‖
        ≤ T.qpSummingENorm q p * ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p (B ∘ x)) :=
          (qpSummingENorm_le_iff hT).1 le_rfl n (B ∘ x)
      _ ≤ T.qpSummingENorm q p * (‖B‖ₑ * ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B)]
          gcongr; exact TauCeti.weakLpNorm_comp_le p B x
      _ = T.qpSummingENorm q p * ‖B‖ₑ * ENNReal.ofReal (TauCeti.weakLpNorm (𝕜 := 𝕜) p x) :=
          (mul_assoc _ _ _).symm

/-- Anti-monotonicity of `qpSummingENorm` in the left exponent (`0 < q₁ ≤ q₂`). -/
theorem qpSummingENorm_anti_left {q₁ q₂ : ℝ≥0∞} (hq₁ : q₁ ≠ 0) (hq : q₁ ≤ q₂) (T : E →L[𝕜] F) :
    T.qpSummingENorm q₂ p ≤ T.qpSummingENorm q₁ p :=
  iSup₂_mono fun _ x ↦ by gcongr; exact piLp_norm_le_of_exponent_le hq₁ hq fun i ↦ T (x i)

end QPSumming

end ContinuousLinearMap

namespace TauCeti

section QPSummingPredicate

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- `T : E →L[𝕜] F` is *`(q, p)`-summing* if its extended `(q, p)`-summing gauge is finite. -/
def IsQPSumming (q p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[𝕜] F) : Prop :=
  T.qpSummingENorm q p < ∞

variable {q p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Quantitative characterization of `IsQPSumming`. -/
theorem isQPSumming_iff {T : E →L[𝕜] F} :
    IsQPSumming q p T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
        ‖WithLp.toLp q (fun i ↦ T (x i))‖ ≤ C * weakLpNorm (𝕜 := 𝕜) p x := by
  constructor
  · intro hT
    refine ⟨(T.qpSummingENorm q p).toReal, ENNReal.toReal_nonneg, ?_⟩
    rw [← ContinuousLinearMap.qpSummingENorm_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hT.ne]
  · rintro ⟨C, hC, h⟩
    exact ((ContinuousLinearMap.qpSummingENorm_le_ofReal_iff hC).2 h).trans_lt ENNReal.ofReal_lt_top

/-- On the diagonal `q = p`, `IsQPSumming p p T` is membership in `absolutelySummingOperators`. -/
theorem isQPSumming_self_iff {T : E →L[𝕜] F} :
    IsQPSumming p p T ↔ T ∈ absolutelySummingOperators 𝕜 p E F := by
  rw [IsQPSumming, ContinuousLinearMap.qpSummingENorm_self, mem_absolutelySummingOperators]

/-- Upward monotonicity of `IsQPSumming` in the left exponent (`0 < q₁ ≤ q₂`). -/
theorem IsQPSumming.mono_left {q₁ q₂ : ℝ≥0∞} {T : E →L[𝕜] F}
    (hq₁ : q₁ ≠ 0) (hq : q₁ ≤ q₂) (hT : IsQPSumming q₁ p T) : IsQPSumming q₂ p T :=
  (T.qpSummingENorm_anti_left hq₁ hq).trans_lt hT

/-- Stability of `IsQPSumming` under left composition (`q ≠ 0`). -/
theorem IsQPSumming.comp_left {T : E →L[𝕜] F} (hq : q ≠ 0) (A : F →L[𝕜] G)
    (hT : IsQPSumming q p T) : IsQPSumming q p (A ∘L T) :=
  (A.qpSummingENorm_comp_left_le hq T).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hT)

/-- Stability of `IsQPSumming` under right composition (`q ≠ 0`). -/
theorem IsQPSumming.comp_right {T : F →L[𝕜] G} (hq : q ≠ 0) (hT : IsQPSumming q p T)
    (B : E →L[𝕜] F) : IsQPSumming q p (T ∘L B) :=
  (T.qpSummingENorm_comp_right_le hq B).trans_lt (ENNReal.mul_lt_top hT eNorm_lt_top)

end QPSummingPredicate

section CotypeToSumming

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma rademacherSecondMoment_le_weakLpNorm_one {n : ℕ} (x : Fin n → X) :
    rademacherSecondMoment x ≤ weakLpNorm (𝕜 := 𝕜) 1 x := by
  refine rademacherSecondMoment_le_of_sq_le (apply_nonneg _ _) ?_
  refine expect_le univ_nonempty fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hsum : ∑ i : Fin n, ε i • x i = ∑ i : Fin n, ((ε i : ℤ) : 𝕜) • x i :=
    sum_congr rfl fun i _ ↦ by rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜]
  rw [hsum]
  exact norm_sum_smul_le_weakLpNorm_one x fun i ↦ by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- **Rademacher cotype bounds the `(q, 1)`-summing gauge of the identity.** -/
theorem HasCotype.qpSummingENorm_id_le {q : ℝ≥0∞} {C : ℝ≥0} (h : HasCotype X q C) :
    (ContinuousLinearMap.id 𝕜 X).qpSummingENorm q 1 ≤ ENNReal.ofReal C := by
  rw [ContinuousLinearMap.qpSummingENorm_le_ofReal_iff C.coe_nonneg]
  exact fun n x ↦ (hasCotype_iff.1 h n x).trans
    (mul_le_mul_of_nonneg_left (rademacherSecondMoment_le_weakLpNorm_one (𝕜 := 𝕜) x) C.coe_nonneg)

/-- If `X` has Rademacher cotype `q` with constant `C`, then `id_X` is `(q, 1)`-summing. -/
theorem HasCotype.isQPSumming_id {q : ℝ≥0∞} {C : ℝ≥0} (h : HasCotype X q C) :
    IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X) :=
  (h.qpSummingENorm_id_le (𝕜 := 𝕜)).trans_lt ENNReal.ofReal_lt_top

end CotypeToSumming

section SummingOneIdentityIndex

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **`(q, 1)`-summing identity index** of `X`: the infimum of finite positive `q` for which
`id_X` is `(q, 1)`-summing. -/
def summingOneIdentityIndex : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | 0 < q ∧ q ≠ ∞ ∧ IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)}

/-- Defining infimum formula for `summingOneIdentityIndex`. -/
theorem summingOneIdentityIndex_def :
    summingOneIdentityIndex 𝕜 X =
      sInf {q : ℝ≥0∞ | 0 < q ∧ q ≠ ∞ ∧ IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)} := (rfl)

variable {𝕜 X}

/-- Any finite positive `q` with `IsQPSumming q 1 (id_X)` bounds `summingOneIdentityIndex 𝕜 X`. -/
theorem summingOneIdentityIndex_le_of_isQPSumming_id {q : ℝ≥0∞}
    (hq0 : 0 < q) (hq_top : q ≠ ∞) (hsum : IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)) :
    summingOneIdentityIndex 𝕜 X ≤ q := sInf_le ⟨hq0, hq_top, hsum⟩

/-- The `(q, 1)`-summing identity index is invariant under continuous linear equivalences. -/
theorem summingOneIdentityIndex_eq_of_continuousLinearEquiv {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (U : X ≃L[𝕜] Y) :
    summingOneIdentityIndex 𝕜 X = summingOneIdentityIndex 𝕜 Y := by
  refine congrArg sInf (Set.ext fun q ↦ ⟨?_, ?_⟩)
  · rintro ⟨hq0, hq_top, hsum⟩
    have hid : ContinuousLinearMap.id 𝕜 Y =
        (U : X →L[𝕜] Y) ∘L (ContinuousLinearMap.id 𝕜 X) ∘L (U.symm : Y →L[𝕜] X) := by ext y; simp
    exact ⟨hq0, hq_top, hid ▸ (hsum.comp_right hq0.ne' _).comp_left hq0.ne' _⟩
  · rintro ⟨hq0, hq_top, hsum⟩
    have hid : ContinuousLinearMap.id 𝕜 X =
        (U.symm : Y →L[𝕜] X) ∘L (ContinuousLinearMap.id 𝕜 Y) ∘L (U : X →L[𝕜] Y) := by ext x; simp
    exact ⟨hq0, hq_top, hid ▸ (hsum.comp_right hq0.ne' _).comp_left hq0.ne' _⟩

end SummingOneIdentityIndex

/-- For every seminormed space `X` over `ℝ` or `ℂ`, `summingOneIdentityIndex 𝕜 X ≤ cotypeIndex X`.
-/
theorem summingOneIdentityIndex_le_cotypeIndex (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    summingOneIdentityIndex 𝕜 X ≤ cotypeIndex X := by
  rw [cotypeIndex_def]
  refine le_sInf fun q ⟨hq₂, _, hC⟩ ↦ ?_
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact le_top
  · exact summingOneIdentityIndex_le_of_isQPSumming_id
      (zero_lt_one.trans_le (one_le_two.trans hq₂)) hq_top hC.isQPSumming_id

/-! ### Part 2: Finite factorization of `ℓ_p ↪ ℓ_∞` and bridge from `FinitelyRepresentable` -/

section FinitelyFactorsLpInfty

variable (𝕜 Y : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Quantitative finite factorization of `ℓ_p ↪ ℓ_∞` through `Y` with constant `C > 0`. -/
def FinitelyFactorsLpInftyWith (p : ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ p ∧ 0 < C ∧ ∀ n : ℕ, ∃ (R : (Fin n → 𝕜) →L[𝕜] Y) (S : Y →L[𝕜] (Fin n → 𝕜)),
    (∀ a, S (R a) = a) ∧ (∀ a, ‖R a‖ ≤ ‖WithLp.toLp p a‖) ∧ ‖S‖ ≤ C

/-- `Y` *finitely factors `ℓ_p ↪ ℓ_∞`* if `FinitelyFactorsLpInftyWith 𝕜 Y p C` holds for some
constant `C > 0`. -/
def FinitelyFactorsLpInfty (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, FinitelyFactorsLpInftyWith 𝕜 Y p C

variable {𝕜 Y}

/-- Definitional characterization of `FinitelyFactorsLpInftyWith`. -/
theorem finitelyFactorsLpInftyWith_iff {p : ℝ≥0∞} {C : ℝ} :
    FinitelyFactorsLpInftyWith 𝕜 Y p C ↔
      1 ≤ p ∧ 0 < C ∧ ∀ n : ℕ, ∃ (R : (Fin n → 𝕜) →L[𝕜] Y) (S : Y →L[𝕜] (Fin n → 𝕜)),
        (∀ a, S (R a) = a) ∧ (∀ a, ‖R a‖ ≤ ‖WithLp.toLp p a‖) ∧ ‖S‖ ≤ C := Iff.rfl

/-- Definitional characterization of `FinitelyFactorsLpInfty`. -/
theorem finitelyFactorsLpInfty_iff {p : ℝ≥0∞} :
    FinitelyFactorsLpInfty 𝕜 Y p ↔ ∃ C : ℝ, FinitelyFactorsLpInftyWith 𝕜 Y p C := Iff.rfl

/-- Any exponent admitting finite factorization of `ℓ_p ↪ ℓ_∞` satisfies `1 ≤ p`. -/
theorem FinitelyFactorsLpInfty.one_le {p : ℝ≥0∞} (h : FinitelyFactorsLpInfty 𝕜 Y p) : 1 ≤ p :=
  let ⟨_, hC⟩ := h; hC.1

/-- Forgetting the explicit constant in `FinitelyFactorsLpInftyWith`. -/
theorem FinitelyFactorsLpInftyWith.finitelyFactorsLpInfty {p : ℝ≥0∞} {C : ℝ}
    (h : FinitelyFactorsLpInftyWith 𝕜 Y p C) : FinitelyFactorsLpInfty 𝕜 Y p := ⟨C, h⟩

/-- Anti-monotonicity of `FinitelyFactorsLpInftyWith` in the exponent (`1 ≤ p₁ ≤ p₂`). -/
theorem FinitelyFactorsLpInftyWith.anti_exponent {p₁ p₂ : ℝ≥0∞} {C : ℝ}
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (h : FinitelyFactorsLpInftyWith 𝕜 Y p₂ C) :
    FinitelyFactorsLpInftyWith 𝕜 Y p₁ C :=
  ⟨hp₁, h.2.1, fun n ↦ let ⟨R, S, hSR, hR, hS⟩ := h.2.2 n
    ⟨R, S, hSR, fun a ↦
      (hR a).trans (piLp_norm_le_of_exponent_le (zero_lt_one.trans_le hp₁).ne' hp a), hS⟩⟩

/-- Anti-monotonicity of `FinitelyFactorsLpInfty` in the exponent (`1 ≤ p₁ ≤ p₂`). -/
theorem FinitelyFactorsLpInfty.anti_exponent {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (h : FinitelyFactorsLpInfty 𝕜 Y p₂) :
    FinitelyFactorsLpInfty 𝕜 Y p₁ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.anti_exponent hp₁ hp⟩

/-- Explicit power-sum characterization of `FinitelyFactorsLpInfty` at finite real `p ≥ 1`. -/
theorem finitelyFactorsLpInfty_ofReal_iff {p : ℝ} (hp1 : 1 ≤ p) :
    FinitelyFactorsLpInfty 𝕜 Y (ENNReal.ofReal p) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ (R : (Fin n → 𝕜) →L[𝕜] Y) (S : Y →L[𝕜] (Fin n → 𝕜)),
        (∀ a, S (R a) = a) ∧
        (∀ a, ‖R a‖ ≤ (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p)) ∧ ‖S‖ ≤ C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hnorm (n : ℕ) (a : Fin n → 𝕜) :
      ‖WithLp.toLp (ENNReal.ofReal p) a‖ = (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (by rwa [htoReal]), htoReal]
  simp only [finitelyFactorsLpInfty_iff, finitelyFactorsLpInftyWith_iff,
    ENNReal.one_le_ofReal.2 hp1, true_and, hnorm]

/-- Finite factorization at real `p ≥ 1` produces uniformly bi-Lipschitz finite sequences. -/
theorem FinitelyFactorsLpInfty.exists_seq_bounds_ofReal {p : ℝ} (hp1 : 1 ≤ p)
    (hfac : FinitelyFactorsLpInfty 𝕜 Y (ENNReal.ofReal p)) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ n : ℕ, ∃ y : Fin n → Y, ∀ a : Fin n → 𝕜,
      C₁ * ‖a‖ ≤ ‖∑ j : Fin n, a j • y j‖ ∧
        ‖∑ j : Fin n, a j • y j‖ ≤ C₂ * (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, hRS⟩ := (finitelyFactorsLpInfty_ofReal_iff hp1).1 hfac
  refine ⟨C⁻¹, inv_pos.2 hC_pos, 1, one_pos, fun n ↦ ?_⟩
  obtain ⟨R, S, hSR, hR, hS⟩ := hRS n
  refine ⟨fun j ↦ R (Pi.single j 1), fun a ↦ ?_⟩
  have hRa : R a = ∑ j : Fin n, a j • R (Pi.single j 1) := by
    conv_lhs => rw [show a = ∑ j : Fin n, a j • Pi.single j (1 : 𝕜) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact sum_congr rfl fun j _ ↦ R.map_smul (a j) (Pi.single j 1)
  rw [← hRa, one_mul]
  refine ⟨(inv_mul_le_iff₀ hC_pos).2 ?_, hR a⟩
  calc ‖a‖ = ‖S (R a)‖ := by rw [hSR a]
    _ ≤ ‖S‖ * ‖R a‖ := S.le_opNorm (R a)
    _ ≤ C * ‖R a‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)

end FinitelyFactorsLpInfty

section FinitelyFactorsRCLike

private lemma exists_leftInverse_of_norm_le_mul {𝕜 Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ} (R : (Fin n → 𝕜) →L[𝕜] Y)
    {K : ℝ} (hK : 0 < K) (hlb : ∀ a : Fin n → 𝕜, ‖a‖ ≤ K * ‖R a‖) :
    ∃ S : Y →L[𝕜] (Fin n → 𝕜), (∀ a, S (R a) = a) ∧ ‖S‖ ≤ K := by
  have hR_inj : Function.Injective R.toLinearMap := fun a₁ a₂ heq ↦ by
    have hheq : R a₁ = R a₂ := heq
    have h0 : ‖R (a₁ - a₂)‖ = 0 := by rw [map_sub, sub_eq_zero.2 hheq, norm_zero]
    have ha0 : ‖a₁ - a₂‖ ≤ 0 := by have h := hlb (a₁ - a₂); rwa [h0, mul_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ha0 (norm_nonneg _)))
  let E : Submodule 𝕜 Y := LinearMap.range R.toLinearMap
  have hmem (a : Fin n → 𝕜) : R a ∈ E := LinearMap.mem_range_self R.toLinearMap a
  let e : (Fin n → 𝕜) ≃ₗ[𝕜] E := LinearEquiv.ofInjective R.toLinearMap hR_inj
  have he_symm (a : Fin n → 𝕜) : e.symm ⟨R a, hmem a⟩ = a := e.symm_apply_eq.2 (Subtype.ext rfl)
  have hext (i : Fin n) : ∃ F : StrongDual 𝕜 Y, (∀ a, F (R a) = a i) ∧ ‖F‖ ≤ K := by
    let f₀ : E →ₗ[𝕜] 𝕜 := (LinearMap.proj i).comp e.symm.toLinearMap
    have hf₀_bdd (z : E) : ‖f₀ z‖ ≤ K * ‖z‖ := by
      obtain ⟨a, ha⟩ := LinearMap.mem_range.1 z.property
      rw [show z = ⟨R a, hmem a⟩ from Subtype.ext ha.symm]
      change ‖(e.symm ⟨R a, hmem a⟩) i‖ ≤ K * ‖R a‖
      rw [he_symm a]; exact (norm_le_pi_norm a i).trans (hlb a)
    obtain ⟨F, hF_eq, hF_norm⟩ := exists_extension_norm_eq E (f₀.mkContinuous K hf₀_bdd)
    exact ⟨F, fun a ↦ by rw [hF_eq ⟨R a, hmem a⟩]; simp [f₀, he_symm a],
      hF_norm.trans_le (f₀.mkContinuous_norm_le hK.le _)⟩
  choose F hF_eval hF_norm using hext
  refine ⟨ContinuousLinearMap.pi F, fun a ↦ funext fun i ↦ hF_eval i a,
    ContinuousLinearMap.opNorm_le_bound _ hK.le fun y ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (norm_nonneg y))).2 fun i ↦
        ((F i).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hF_norm i) (norm_nonneg y))⟩

/-- **Bi-Lipschitz finite sequence characterization of `FinitelyFactorsLpInfty`** over `ℝ` or `ℂ`
for finite real exponents `p ≥ 1`. -/
theorem finitelyFactorsLpInfty_ofReal_iff_exists_seq_bounds {𝕜 Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ} (hp1 : 1 ≤ p) :
    FinitelyFactorsLpInfty 𝕜 Y (ENNReal.ofReal p) ↔
      ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ n : ℕ, ∃ y : Fin n → Y, ∀ a : Fin n → 𝕜,
        C₁ * ‖a‖ ≤ ‖∑ j : Fin n, a j • y j‖ ∧
          ‖∑ j : Fin n, a j • y j‖ ≤ C₂ * (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) := by
  refine ⟨fun h ↦ h.exists_seq_bounds_ofReal hp1, ?_⟩
  rintro ⟨C₁, hC₁, C₂, hC₂, hy⟩
  rw [finitelyFactorsLpInfty_ofReal_iff hp1]
  refine ⟨C₂ / C₁, div_pos hC₂ hC₁, fun n ↦ ?_⟩
  obtain ⟨y, hbounds⟩ := hy n
  let R : (Fin n → 𝕜) →L[𝕜] Y :=
    ((C₂ : 𝕜)⁻¹) • ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight (y j)
  have hR_norm (a : Fin n → 𝕜) : ‖R a‖ = C₂⁻¹ * ‖∑ j : Fin n, a j • y j‖ := by
    simp [R, ContinuousLinearMap.smulRight_apply, norm_smul, abs_of_pos hC₂]
  have hR_ub (a : Fin n → 𝕜) : ‖R a‖ ≤ (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) := by
    rw [hR_norm a, inv_mul_le_iff₀ hC₂]; exact (hbounds a).2
  have hR_lb (a : Fin n → 𝕜) : ‖a‖ ≤ (C₂ / C₁) * ‖R a‖ := by
    rw [hR_norm a, show (C₂ / C₁) * (C₂⁻¹ * ‖∑ j : Fin n, a j • y j‖) =
      C₁⁻¹ * ‖∑ j : Fin n, a j • y j‖ by field_simp [hC₁.ne', hC₂.ne'], le_inv_mul_iff₀ hC₁]
    exact (hbounds a).1
  obtain ⟨S, hSR, hS⟩ := exists_leftInverse_of_norm_le_mul R (div_pos hC₂ hC₁) hR_lb
  exact ⟨R, S, hSR, hR_ub, hS⟩

/-- **Bridge from finite representability to quantitative finite factorization.** If
`lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) is finitely representable in `Y`, then `Y` finitely factors
`ℓ_p ↪ ℓ_∞` with every constant `C > 1`. -/
theorem FinitelyRepresentable.finitelyFactorsLpInftyWith {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hFR : FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) Y) {C : ℝ} (hC : 1 < C) :
    FinitelyFactorsLpInftyWith 𝕜 Y p C := by
  refine ⟨Fact.out, zero_lt_one.trans hC, fun n ↦ ?_⟩
  set ε : ℝ := (C - 1) / (C + 1)
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have h1ε_pos : 0 < 1 - ε := by
    rw [show 1 - ε = 2 / (C + 1) by dsimp [ε]; field_simp [show C + 1 ≠ 0 by linarith]; ring]
    positivity
  have h1ε_add : 0 < 1 + ε := by linarith
  have hratio : (1 + ε) / (1 - ε) = C := by
    dsimp [ε]; field_simp [show C + 1 ≠ 0 by linarith]; ring
  obtain ⟨T, hT⟩ := finitelyRepresentable_lp_iff.1 hFR n hε0
  let R : (Fin n → 𝕜) →L[𝕜] Y :=
    (((1 + ε : ℝ)⁻¹ : ℝ) : 𝕜) •
      (T.comp (PiLp.continuousLinearEquiv p 𝕜 (fun _ : Fin n ↦ 𝕜)).symm.toContinuousLinearMap)
  have hR_norm (a : Fin n → 𝕜) : ‖R a‖ = (1 + ε)⁻¹ * ‖T (WithLp.toLp p a)‖ := by
    simp only [R, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.2 h1ε_add)]
  have hR_ub (a : Fin n → 𝕜) : ‖R a‖ ≤ ‖WithLp.toLp p a‖ := by
    rw [hR_norm a, inv_mul_le_iff₀ h1ε_add]; exact (hT (WithLp.toLp p a)).2
  have hR_lb (a : Fin n → 𝕜) : ‖a‖ ≤ C * ‖R a‖ := by
    calc ‖a‖ ≤ ‖WithLp.toLp p a‖ := (pi_norm_le_iff_of_nonneg (PiLp.norm_nonneg' _)).2 fun i ↦
            PiLp.norm_apply_le (WithLp.toLp p a) i
      _ = C * ((1 + ε)⁻¹ * ((1 - ε) * ‖WithLp.toLp p a‖)) := by
          rw [← hratio]; field_simp [h1ε_pos.ne', h1ε_add.ne']
      _ ≤ C * ((1 + ε)⁻¹ * ‖T (WithLp.toLp p a)‖) := by gcongr; exact (hT (WithLp.toLp p a)).1
      _ = C * ‖R a‖ := by rw [hR_norm a]
  obtain ⟨S, hSR, hS⟩ := exists_leftInverse_of_norm_le_mul R (zero_lt_one.trans hC) hR_lb
  exact ⟨R, S, hSR, hR_ub, hS⟩

/-- If `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) is finitely representable in `Y`, then `Y` finitely
factors `ℓ_p ↪ ℓ_∞`. -/
theorem FinitelyRepresentable.finitelyFactorsLpInfty {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hFR : FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) Y) :
    FinitelyFactorsLpInfty 𝕜 Y p :=
  (hFR.finitelyFactorsLpInftyWith one_lt_two).finitelyFactorsLpInfty

end FinitelyFactorsRCLike

/-! ### Part 3: Under standard Lean axioms, dimension, cotype, and `(q, 1)`-summing obstructions
-/

section Obstructions

section DimObstruction

variable {𝕜 Y : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Any seminormed space `Y` finitely factoring `ℓ_p ↪ ℓ_∞` is infinite-dimensional. -/
theorem FinitelyFactorsLpInfty.not_finiteDimensional {p : ℝ≥0∞}
    (hfac : FinitelyFactorsLpInfty 𝕜 Y p) : ¬FiniteDimensional 𝕜 Y := by
  intro hfin
  obtain ⟨_, _, _, hRS⟩ := hfac
  obtain ⟨R, S, hSR, _, _⟩ := hRS (Module.finrank 𝕜 Y + 1)
  have hle := LinearMap.finrank_le_finrank_of_injective
    (Function.LeftInverse.injective (g := S.toLinearMap) hSR)
  rw [Module.finrank_fin_fun] at hle; omega

/-- Finite-dimensional seminormed spaces fail `FinitelyFactorsLpInfty` at every exponent `p`. -/
theorem not_finitelyFactorsLpInfty_of_finiteDimensional [FiniteDimensional 𝕜 Y] (p : ℝ≥0∞) :
    ¬FinitelyFactorsLpInfty 𝕜 Y p := fun hfac ↦ hfac.not_finiteDimensional inferInstance

end DimObstruction

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has Rademacher cotype `2`. -/
theorem exists_hasCotype_two_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    ∃ C : ℝ≥0, HasCotype X 2 C := by
  let e : X ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 X)) :=
    ((Module.finBasis 𝕜 X).equivFun.trans
      (WithLp.linearEquiv 2 𝕜 (Fin (Module.finrank 𝕜 X) → 𝕜)).symm).toContinuousLinearEquiv
  exact ⟨_, (hasCotype_two_of_innerProductSpace 𝕜 _).of_continuousLinearEquiv e⟩

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has Rademacher cotype index `2`. -/
theorem cotypeIndex_eq_two_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    cotypeIndex X = 2 := by
  obtain ⟨C, hC⟩ := exists_hasCotype_two_of_finiteDimensional (𝕜 := 𝕜) (X := X)
  exact le_antisymm (hC.cotypeIndex_le le_rfl) (two_le_cotypeIndex X)

/-- On every finite-dimensional normed space over `ℝ` or `ℂ`, `cotypeIndex Y = 2` whereas the
factorization supremum over `2 ≤ p ≤ ∞` is `0`. -/
theorem not_cotypeIndex_eq_sSup_finitelyFactorsLpInfty_of_finiteDimensional {𝕜 Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] :
    cotypeIndex Y ≠ sSup {p : ℝ≥0∞ | 2 ≤ p ∧ FinitelyFactorsLpInfty 𝕜 Y p} := by
  have hempty : {p : ℝ≥0∞ | 2 ≤ p ∧ FinitelyFactorsLpInfty 𝕜 Y p} = ∅ := Set.ext fun p ↦
    ⟨fun hp ↦ (not_finitelyFactorsLpInfty_of_finiteDimensional (𝕜 := 𝕜) (Y := Y) p hp.2).elim,
      False.elim⟩
  rw [cotypeIndex_eq_two_of_finiteDimensional (𝕜 := 𝕜), hempty, sSup_empty]; norm_num

section SummingObstruction

variable {𝕜 Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **`(q, 1)`-summing identity obstruction from finite factorization.** If `Y` finitely factors
`ℓ_p ↪ ℓ_∞` over `ℝ` or `ℂ` and `0 < q < p`, then `id_Y` is not `(q, 1)`-summing. -/
theorem FinitelyFactorsLpInfty.not_isQPSumming_id_of_lt {p q : ℝ≥0∞}
    (hfac : FinitelyFactorsLpInfty 𝕜 Y p) (hq0 : 0 < q) (hq : q < p) :
    ¬IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 Y) := by
  intro hsum
  obtain ⟨K, hK0, hK⟩ := isQPSumming_iff.1 hsum
  set q' : ℝ := q.toReal
  have hq'_pos : 0 < q' := ENNReal.toReal_pos hq0.ne' hq.ne_top
  obtain ⟨r, hqr, hr1, hrp⟩ : ∃ r : ℝ, q' < r ∧ 1 ≤ r ∧ ENNReal.ofReal r ≤ p := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · exact ⟨max 1 (q' + 1), (lt_add_one q').trans_le (le_max_right _ _), le_max_left _ _, le_top⟩
    · exact ⟨p.toReal, ENNReal.toReal_strict_mono hp_top hq,
        by simpa using ENNReal.toReal_mono hp_top hfac.one_le, ENNReal.ofReal_toReal_le⟩
  have hr_pos : 0 < r := hq'_pos.trans hqr
  obtain ⟨C, hC_pos, hRS⟩ := (finitelyFactorsLpInfty_ofReal_iff hr1).1
    (hfac.anti_exponent (ENNReal.one_le_ofReal.2 hr1) hrp)
  have hinv_le : 1 / q' ≤ 1 / r := le_of_forall_rpow_le_mul_rpow (C := C * K) fun n ↦ by
    obtain ⟨R, S, hSR, hR, hS⟩ := hRS (n + 1)
    let e : Fin (n + 1) → (Fin (n + 1) → 𝕜) := fun j ↦ Pi.single j 1
    let y : Fin (n + 1) → Y := fun j ↦ R (e j)
    have hy_lb (j : Fin (n + 1)) : 1 ≤ C * ‖y j‖ :=
      calc (1 : ℝ) = ‖(S (y j)) j‖ := by simp [y, hSR (e j), e]
        _ ≤ ‖S (y j)‖ := norm_le_pi_norm (S (y j)) j
        _ ≤ ‖S‖ * ‖y j‖ := S.le_opNorm (y j)
        _ ≤ C * ‖y j‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    have hlhs : ((n : ℝ) + 1) ^ (1 / q') ≤ C * ‖WithLp.toLp q y‖ := by
      rw [PiLp.norm_eq_sum hq'_pos]
      have hsum_n : (n : ℝ) + 1 ≤ ∑ j : Fin (n + 1), (C * ‖y j‖) ^ q' :=
        (by simp [Nat.cast_add] : (n : ℝ) + 1 = ∑ _j : Fin (n + 1), (1 : ℝ)).trans_le
          (sum_le_sum fun j _ ↦ Real.one_le_rpow (hy_lb j) hq'_pos.le)
      refine (Real.rpow_le_rpow (by positivity) hsum_n (by positivity)).trans_eq ?_
      simp_rw [Real.mul_rpow hC_pos.le (norm_nonneg _), ← mul_sum,
        Real.mul_rpow (Real.rpow_nonneg hC_pos.le _)
          (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hq'_pos.ne', Real.rpow_one]
      rfl
    have hw_ub : weakLpNorm (𝕜 := 𝕜) 1 y ≤ ((n : ℝ) + 1) ^ (1 / r) := by
      rw [weakLpNorm_one_le_iff]; intro c hc
      have hRc : R c = ∑ j : Fin (n + 1), c j • y j := by
        conv_lhs => rw [show c = ∑ j : Fin (n + 1), c j • e j by
          ext i; simp [e, Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; exact sum_congr rfl fun j _ ↦ R.map_smul (c j) (e j)
      rw [← hRc]
      refine (hR c).trans (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) ?_
        (by positivity))
      exact (sum_le_sum fun j _ ↦ Real.rpow_le_one (norm_nonneg _) (hc j) hr_pos.le).trans_eq
        (by simp [Nat.cast_add])
    have hid := hK (n + 1) y
    simp only [ContinuousLinearMap.id_apply] at hid
    calc ((n : ℝ) + 1) ^ (1 / q') ≤ C * ‖WithLp.toLp q y‖ := hlhs
      _ ≤ C * (K * weakLpNorm (𝕜 := 𝕜) 1 y) := mul_le_mul_of_nonneg_left hid hC_pos.le
      _ ≤ C * (K * ((n : ℝ) + 1) ^ (1 / r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_ub hK0) hC_pos.le
      _ = C * K * ((n : ℝ) + 1) ^ (1 / r) := (mul_assoc _ _ _).symm
  exact not_lt_of_ge hinv_le (one_div_lt_one_div_of_lt hq'_pos hqr)

/-- Finite factorization of `ℓ_p ↪ ℓ_∞` bounds `summingOneIdentityIndex` from below. -/
theorem FinitelyFactorsLpInfty.le_summingOneIdentityIndex {p : ℝ≥0∞}
    (hfac : FinitelyFactorsLpInfty 𝕜 Y p) : p ≤ summingOneIdentityIndex 𝕜 Y := by
  rw [summingOneIdentityIndex_def]
  refine le_sInf fun q ⟨hq0, _, hsum⟩ ↦ ?_
  by_contra! hlt
  exact hfac.not_isQPSumming_id_of_lt hq0 hlt hsum

/-- Finite factorization of `ℓ_p ↪ ℓ_∞` bounds `cotypeIndex` from below. -/
theorem FinitelyFactorsLpInfty.le_cotypeIndex {p : ℝ≥0∞}
    (hfac : FinitelyFactorsLpInfty 𝕜 Y p) : p ≤ cotypeIndex Y :=
  hfac.le_summingOneIdentityIndex.trans (summingOneIdentityIndex_le_cotypeIndex 𝕜 Y)

end SummingObstruction

end Obstructions

/-! ### Part 4: Unconditional (under standard Lean axioms) evaluations and witnesses -/

section RealWitnesses

/-- The identity on `ℝ` is `(q, 1)`-summing for every `q ≥ 1`. -/
theorem isQPSumming_id_real_of_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) :
    IsQPSumming q 1 (ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : IsQPSumming 1 1 (ContinuousLinearMap.id ℝ ℝ) := isQPSumming_iff.2
    ⟨1, zero_le_one, fun n x ↦
      (norm_eval_le_weakLpNorm (𝕜 := ℝ) 1 x (ContinuousLinearMap.id ℝ ℝ)).trans
        ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (apply_nonneg _ _)).trans_eq
          (mul_comm _ _))⟩
  exact h1.mono_left one_ne_zero hq

/-- The identity on `ℝ` is not `(q, 1)`-summing for any `0 < q < 1`. -/
theorem not_isQPSumming_id_real_of_lt_one {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q < 1) :
    ¬IsQPSumming q 1 (ContinuousLinearMap.id ℝ ℝ) := by
  intro hsum
  obtain ⟨C, _, hC⟩ := isQPSumming_iff.1 hsum
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' (ne_top_of_lt hq)
  have hq_lt : q.toReal < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hq
  have hle : 1 / q.toReal ≤ 1 := le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
    have hlhs : ‖WithLp.toLp q (fun _ : Fin (n + 1) ↦ (1 : ℝ))‖ =
        ((n : ℝ) + 1) ^ (1 / q.toReal) := by rw [PiLp.norm_eq_sum hq_pos]; simp [Nat.cast_add]
    have hrhs : weakLpNorm (𝕜 := ℝ) 1 (fun _ : Fin (n + 1) ↦ (1 : ℝ)) =
        ((n : ℝ) + 1) ^ (1 : ℝ) := by
      have hw := weakLpNorm_smul_const (𝕜 := ℝ) 1 (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (1 : ℝ)
      simp only [smul_eq_mul, mul_one, norm_one] at hw
      rw [hw, PiLp.norm_eq_of_L1]; simp [Nat.cast_add]
    simpa [hlhs, hrhs] using hC (n + 1) (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  exact not_lt_of_ge hle ((one_lt_div hq_pos).2 hq_lt)

/-- On `ℝ`, the `(q, 1)`-summing identity index equals `1`. -/
theorem summingOneIdentityIndex_real : summingOneIdentityIndex ℝ ℝ = 1 := by
  refine le_antisymm (summingOneIdentityIndex_le_of_isQPSumming_id zero_lt_one ENNReal.one_ne_top
    (isQPSumming_id_real_of_one_le le_rfl)) ?_
  rw [summingOneIdentityIndex_def]
  refine le_sInf fun q ⟨hq0, _, hsum⟩ ↦ ?_
  by_contra! hlt
  exact not_isQPSumming_id_real_of_lt_one hq0 hlt hsum

/-- Sharpness witness: `cotypeIndex ℝ = 2` exceeds `summingOneIdentityIndex ℝ ℝ = 1`. -/
theorem not_cotypeIndex_le_summingOneIdentityIndex_real :
    ¬(cotypeIndex ℝ ≤ summingOneIdentityIndex ℝ ℝ) := by
  rw [cotypeIndex_of_innerProductSpace ℝ ℝ, summingOneIdentityIndex_real]; norm_num

end RealWitnesses

section InnerProductWitnesses

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every infinite-dimensional inner product space `H` over `ℝ` or `ℂ` finitely factors
`ℓ_2 ↪ ℓ_∞` with constant `1`. -/
theorem finitelyFactorsLpInftyWith_two_one_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    FinitelyFactorsLpInftyWith 𝕜 H 2 1 := by
  refine ⟨one_le_two, one_pos, fun n ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_orthonormal_fin_of_not_finiteDimensional hH n
  let R : (Fin n → 𝕜) →L[𝕜] H := ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight (v j)
  let S : H →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi fun j : Fin n ↦ innerSL 𝕜 (v j)
  have hR_apply (a : Fin n → 𝕜) : R a = ∑ j : Fin n, a j • v j := by
    simp [R, ContinuousLinearMap.smulRight_apply]
  refine ⟨R, S, fun a ↦ ?_, fun a ↦ ?_, ?_⟩
  · ext i
    simp only [S, ContinuousLinearMap.pi_apply, innerSL_apply_apply, hR_apply a, inner_sum,
      inner_smul_right, orthonormal_iff_ite.1 hv i, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [hR_apply a]
    have hpyth : ‖∑ j : Fin n, a j • v j‖ ^ 2 = ∑ j : Fin n, ‖a j‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv i,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [mul_comm (a i), RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg _), hpyth]
  · refine ContinuousLinearMap.opNorm_le_bound S zero_le_one fun y ↦ ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j ↦ by
      simpa [S, hv.norm_eq_one j] using norm_inner_le_norm (v j) y

/-- Every infinite-dimensional inner product space `H` over `ℝ` or `ℂ` finitely factors
`ℓ_2 ↪ ℓ_∞`. -/
theorem finitelyFactorsLpInfty_two_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    FinitelyFactorsLpInfty 𝕜 H 2 :=
  (finitelyFactorsLpInftyWith_two_one_of_innerProductSpace hH).finitelyFactorsLpInfty

/-- Every infinite-dimensional inner product space `H` over `ℝ` or `ℂ` has
`summingOneIdentityIndex 𝕜 H = 2`. -/
theorem summingOneIdentityIndex_of_innerProductSpace (hH : ¬FiniteDimensional 𝕜 H) :
    summingOneIdentityIndex 𝕜 H = 2 :=
  le_antisymm
    ((summingOneIdentityIndex_le_cotypeIndex 𝕜 H).trans_eq (cotypeIndex_of_innerProductSpace 𝕜 H))
    (finitelyFactorsLpInfty_two_of_innerProductSpace hH).le_summingOneIdentityIndex

end InnerProductWitnesses

private lemma sum_fin_single_nat {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} (a : Fin n → 𝕜) (k : ℕ) :
    ∑ j : Fin n, a j * (if k = (j : ℕ) then (1 : 𝕜) else 0) =
      if hk : k < n then a ⟨k, hk⟩ else 0 := by
  by_cases hk : k < n
  · simp only [dite_eq_left, hk]
    rw [sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
    · intro hmem; exact absurd (mem_univ _) hmem
  · simp only [hk]
    exact sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) from fun h ↦ hk (h ▸ j.isLt)]

section LpWitnesses

/-- **Rademacher cotype `2` of `ℓ_1(ℕ, 𝕜)` with sharp constant `√2`.** -/
theorem hasCotype_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    HasCotype (lp (fun _ : ℕ ↦ 𝕜) 1) 2 (Real.toNNReal √2) := by
  rw [hasCotype_iff]; intro n y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have htrunc (s : Finset ℕ) :
      ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤ √2 * rademacherSecondMoment y := by
    have hmink : ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤
        ∑ k ∈ s, ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ := by
      rw [show WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖) =
        ∑ k ∈ s, WithLp.toLp 2 (fun i : Fin n ↦ ‖y i k‖) by ext i; simp]
      exact (norm_sum_le s _).trans_eq
        (sum_congr rfl fun k _ ↦ PiLp.norm_norm (WithLp.toLp 2 fun i ↦ y i k))
    have hkhin (k : ℕ) : ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ ≤
        √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ := by
      have h1 := one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one (fun i ↦ y i k)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2_pos, mul_comm] at h1
      simpa [rademacherMoment_def_khintchine] using h1
    have hcoord_sum (ε : Fin n → ℤˣ) :
        ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ ≤ ‖∑ i : Fin n, ε i • y i‖ := by
      have happly (k : ℕ) : (∑ i : Fin n, ε i • y i) k = ∑ i : Fin n, ε i • y i k := by
        let evalK : lp (fun _ : ℕ ↦ 𝕜) 1 →+ 𝕜 :=
          { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        change evalK (∑ i : Fin n, ε i • y i) = _
        rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, map_zsmul]; rfl
      have hle := lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos (∑ i : Fin n, ε i • y i) s
      simp only [ENNReal.toReal_one, Real.rpow_one] at hle
      exact (sum_congr rfl fun k _ ↦ by rw [← happly k]).trans_le hle
    calc ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖
        ≤ ∑ k ∈ s, ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ := hmink
      _ ≤ ∑ k ∈ s, √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ :=
          sum_le_sum fun k _ ↦ hkhin k
      _ = √2 * 𝔼 ε : Fin n → ℤˣ, ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ := by
          rw [← mul_sum, ← expect_sum_comm]
      _ ≤ √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i‖ :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦ hcoord_sum ε) hsqrt2_pos.le
      _ = √2 * rademacherMomentKhintchine 1 y := by simp [rademacherMoment_def_khintchine]
      _ ≤ √2 * rademacherSecondMoment y :=
          mul_le_mul_of_nonneg_left (rademacherMoment_one_le_rademacherSecondMoment y) hsqrt2_pos.le
  have htend_coord (i : Fin n) :
      Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, ‖y i k‖) atTop (𝓝 ‖y i‖) := by
    have hsum : Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, ‖y i k‖ ^ (1 : ℝ≥0∞).toReal)
        atTop (𝓝 (‖y i‖ ^ (1 : ℝ≥0∞).toReal)) := by
      rw [lp.norm_rpow_eq_tsum (by simp)]; exact ((lp.memℓp (y i)).summable (by simp)).hasSum
    simpa [ENNReal.toReal_one, Real.rpow_one] using hsum
  have htend : Tendsto (fun s : Finset ℕ ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖)
      atTop (𝓝 ‖WithLp.toLp 2 y‖) := by
    rw [← PiLp.norm_norm (WithLp.toLp 2 y)]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).norm.tendsto _).comp
      (tendsto_pi_nhds.2 htend_coord)
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-- The Rademacher cotype index of `ℓ_1(ℕ, 𝕜)` equals `2`. -/
theorem cotypeIndex_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    cotypeIndex (lp (fun _ : ℕ ↦ 𝕜) 1) = 2 :=
  le_antisymm ((hasCotype_lp_one 𝕜).cotypeIndex_le le_rfl) (two_le_cotypeIndex _)

/-- **Weak Dvoretzky--Rogers `(q, 1)`-summing obstruction on `ℓ_1(ℕ, 𝕜)`.** For every
`0 < q < 2`, `id_{ℓ_1}` is not `(q, 1)`-summing. -/
theorem not_isQPSumming_id_lp_one_of_lt_two (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞}
    (hq0 : 0 < q) (hq : q < 2) :
    ¬IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) := by
  intro hsum
  obtain ⟨K, hK0, hK⟩ := isQPSumming_iff.1 hsum
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' (ne_top_of_lt hq)
  have hq_lt2 : q.toReal < 2 := by simpa using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hq
  have hle : 1 / q.toReal ≤ 1 / 2 := le_of_forall_rpow_le_mul_rpow (C := K) fun n ↦ by
    let Ω := Fin (n + 1) → ℤˣ
    let N : ℕ := Fintype.card Ω
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
    let e : Ω ≃ Fin N := Fintype.equivFin Ω
    let w : 𝕜 := (((N : ℝ)⁻¹ : ℝ) : 𝕜)
    let y : Fin (n + 1) → lp (fun _ : ℕ ↦ 𝕜) 1 := fun j ↦
      ∑ ε : Ω, (w * ((ε j : ℤ) : 𝕜)) •
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 ((e ε : Fin N) : ℕ) (1 : 𝕜)
    have hnorm_lincomb (c : Fin (n + 1) → 𝕜) :
        ‖∑ j : Fin (n + 1), c j • y j‖ = rademacherMomentKhintchine 1 c := by
      set g : ℕ → 𝕜 := fun k ↦
        if hk : k < N then w * ∑ j : Fin (n + 1), c j * ((e.symm ⟨k, hk⟩ j : ℤ) : 𝕜) else 0
      have hg (ε : Ω) : g ((e ε : Fin N) : ℕ) = w * ∑ j : Fin (n + 1), c j * ((ε j : ℤ) : 𝕜) := by
        simp [g, (e ε).isLt]
      have hvec : ∑ j : Fin (n + 1), c j • y j =
          ∑ k ∈ range N, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (g k) := by
        calc ∑ j : Fin (n + 1), c j • y j
            = ∑ ε : Ω, (w * ∑ j : Fin (n + 1), c j * ((ε j : ℤ) : 𝕜)) •
                lp.single (E := fun _ : ℕ ↦ 𝕜) 1 ((e ε : Fin N) : ℕ) (1 : 𝕜) := by
              simp_rw [y, smul_sum, smul_smul]; rw [sum_comm]
              refine sum_congr rfl fun ε _ ↦ ?_
              rw [← sum_smul, mul_sum]; congr 1; exact sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (i : ℕ) (g (i : ℕ)) :=
              Fintype.sum_equiv e _ _ fun ε ↦ by rw [hg ε, ← lp.single_smul, smul_eq_mul, mul_one]
          _ = ∑ k ∈ range N, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (g k) :=
              Fin.sum_univ_eq_sum_range (fun k ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (g k)) N
      have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := (1 : ℝ≥0∞)) one_pos g (range N)
      simp only [ENNReal.toReal_one, Real.rpow_one] at hpow
      rw [hvec, hpow, ← Fin.sum_univ_eq_sum_range (fun k ↦ ‖g k‖) N,
        ← Fintype.sum_equiv e (fun ε ↦ ‖g ((e ε : Fin N) : ℕ)‖) (fun i ↦ ‖g (i : ℕ)‖)
          (fun _ ↦ rfl), rademacherMoment_def_khintchine, inv_one, Real.rpow_one,
        Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
      refine sum_congr rfl fun ε _ ↦ ?_
      rw [hg ε, norm_mul, Real.rpow_one, show ‖w‖ = (N : ℝ)⁻¹ by
        dsimp only [w]; rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hN_pos)]]
      congr 2; exact sum_congr rfl fun j _ ↦ by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, mul_comm]
    have hy_norm (j : Fin (n + 1)) : ‖y j‖ = 1 := by
      have h1 := hnorm_lincomb (Pi.single j 1)
      have hsum_single : ∑ i : Fin (n + 1), (Pi.single j (1 : 𝕜) : Fin (n + 1) → 𝕜) i • y i = y j :=
        by simp
      rw [hsum_single] at h1
      rw [h1, rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
      have hterm (ε : Ω) : ‖∑ i : Fin (n + 1), ε i • (Pi.single j (1 : 𝕜) : Fin (n + 1) → 𝕜) i‖ ^
          (1 : ℝ) = 1 := by
        rw [sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
          (fun hj ↦ absurd (mem_univ j) hj), Pi.single_eq_same, Real.rpow_one, norm_units_zsmul,
          norm_one]
      simp_rw [hterm]; exact expect_const univ_nonempty (1 : ℝ)
    have hlhs : ‖WithLp.toLp q y‖ = ((n : ℝ) + 1) ^ (1 / q.toReal) := by
      rw [PiLp.norm_eq_sum hq_pos]; simp [hy_norm, Nat.cast_add]
    have hw_ub : weakLpNorm (𝕜 := 𝕜) 1 y ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [weakLpNorm_one_le_iff]; intro c hc
      rw [hnorm_lincomb c]
      refine (rademacherMoment_one_le_norm_toLp_two c).trans ?_
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (by positivity)
      exact (sum_le_sum fun j _ ↦ by
        change ‖c j‖ ^ 2 ≤ (1 : ℝ); nlinarith [norm_nonneg (c j), hc j]).trans_eq
        (by simp [Nat.cast_add])
    have hid := hK (n + 1) y
    simp only [ContinuousLinearMap.id_apply, hlhs] at hid
    exact hid.trans (mul_le_mul_of_nonneg_left hw_ub hK0)
  have h2_le : 2 ≤ q.toReal := (one_div_le_one_div hq_pos two_pos).1 hle
  linarith

/-- The `(q, 1)`-summing identity index of `ℓ_1(ℕ, 𝕜)` equals `2`. -/
theorem summingOneIdentityIndex_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    summingOneIdentityIndex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) = 2 := by
  refine le_antisymm
    ((summingOneIdentityIndex_le_cotypeIndex 𝕜 _).trans_eq (cotypeIndex_lp_one 𝕜)) ?_
  rw [summingOneIdentityIndex_def]
  refine le_sInf fun q ⟨hq0, _, hsum⟩ ↦ ?_
  by_contra! hlt
  exact not_isQPSumming_id_lp_one_of_lt_two 𝕜 hq0 hlt hsum

/-- Every sequence space `ℓ_p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`) finitely factors `ℓ_p ↪ ℓ_∞` with constant `1`.
-/
theorem finitelyFactorsLpInftyWith_lp_self (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    FinitelyFactorsLpInftyWith 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) p 1 := by
  refine ⟨Fact.out, one_pos, fun n ↦ ?_⟩
  let R : (Fin n → 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight
      (lp.single (E := fun _ : ℕ ↦ 𝕜) p (j : ℕ) (1 : 𝕜))
  let S₀ : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun f j ↦ f (j : ℕ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let S : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] (Fin n → 𝕜) :=
    S₀.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun j ↦
        lp.norm_apply_le_norm hp0 f (j : ℕ)
  have hRa_apply (a : Fin n → 𝕜) (k : ℕ) : (R a) k = if hk : k < n then a ⟨k, hk⟩ else 0 := by
    let evalK : lp (fun _ : ℕ ↦ 𝕜) p →+ 𝕜 :=
      { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hRa : R a = ∑ j : Fin n, a j • lp.single (E := fun _ : ℕ ↦ 𝕜) p (j : ℕ) (1 : 𝕜) := by
      simp [R, ContinuousLinearMap.smulRight_apply]
    have hsum : (R a) k = ∑ j : Fin n, a j * (if k = (j : ℕ) then (1 : 𝕜) else 0) := by
      rw [hRa]
      change evalK (∑ j : Fin n, a j • lp.single (E := fun _ : ℕ ↦ 𝕜) p (j : ℕ) (1 : 𝕜)) = _
      rw [map_sum]
      exact sum_congr rfl fun j _ ↦ by
        change a j * lp.single (E := fun _ : ℕ ↦ 𝕜) p (j : ℕ) (1 : 𝕜) k = _
        simp [lp.single_apply, Pi.single_apply]
    rw [hsum, sum_fin_single_nat]
  refine ⟨R, S, fun a ↦ funext fun j ↦ by change (R a) (j : ℕ) = a j; simp [hRa_apply, j.isLt],
    fun a ↦ ?_, S₀.mkContinuous_norm_le zero_le_one _⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (PiLp.norm_nonneg' _) fun k ↦ ?_
    rw [hRa_apply]; split_ifs with hk
    · exact PiLp.norm_apply_le (WithLp.toLp ∞ a) ⟨k, hk⟩
    · simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [lp.norm_eq_tsum_rpow hp_pos, PiLp.norm_eq_sum hp_pos]
    refine le_of_eq (congrArg (· ^ (1 / p.toReal)) ?_)
    rw [tsum_eq_sum (s := range n) fun k hk ↦ ?_, ← Fin.sum_univ_eq_sum_range _ n]
    · exact sum_congr rfl fun j _ ↦ by simp [hRa_apply, j.isLt]
    · have hnot : ¬k < n := by simpa [mem_range] using hk
      simp [hRa_apply, hnot, Real.zero_rpow hp_pos.ne']

/-- Every sequence space `ℓ_p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`) finitely factors `ℓ_p ↪ ℓ_∞`. -/
theorem finitelyFactorsLpInfty_lp_self (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : FinitelyFactorsLpInfty 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) p :=
  (finitelyFactorsLpInftyWith_lp_self 𝕜).finitelyFactorsLpInfty

/-- For `2 ≤ p < ∞`, the `(q, 1)`-summing identity index of `ℓ_p(ℕ, 𝕜)` equals `p`. -/
theorem summingOneIdentityIndex_lp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) : summingOneIdentityIndex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) = p :=
  le_antisymm
    ((summingOneIdentityIndex_le_cotypeIndex 𝕜 _).trans_eq (cotypeIndex_lp 𝕜 hp₂ hp_top))
    (finitelyFactorsLpInfty_lp_self 𝕜).le_summingOneIdentityIndex

/-- The `(q, 1)`-summing identity index of `ℓ_∞(ℕ, 𝕜)` equals `∞`. -/
theorem summingOneIdentityIndex_lp_top (𝕜 : Type*) [RCLike 𝕜] :
    summingOneIdentityIndex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) = ∞ :=
  eq_top_iff.2 (finitelyFactorsLpInfty_lp_self 𝕜 (p := ∞)).le_summingOneIdentityIndex

/-- Exact `(r, 1)`-summing characterization of the identity on `ℓ_p(ℕ, 𝕜)` (`2 ≤ p < ∞`): for
every `0 < r ≤ ∞`, `id_{ℓ_p}` is `(r, 1)`-summing iff `p ≤ r`. -/
theorem isQPSumming_id_lp_iff_of_two_le (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) {r : ℝ≥0∞} (hr0 : 0 < r) :
    IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) ↔ p ≤ r :=
  ⟨fun hsum ↦ by
    by_contra! hlt; exact (finitelyFactorsLpInfty_lp_self 𝕜).not_isQPSumming_id_of_lt hr0 hlt hsum,
   fun hpr ↦ ((hasCotype_lp (𝕜 := 𝕜) (κ := ℕ) hp₂ hp_top).isQPSumming_id).mono_left
     (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpr⟩

end LpWitnesses

section ZeroAtInftyWitnesses

/-- The null sequence space `C₀(ℕ, 𝕜)` finitely factors `ℓ_∞ ↪ ℓ_∞` with constant `1`. -/
theorem finitelyFactorsLpInftyWith_zeroAtInfty (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    FinitelyFactorsLpInftyWith 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) ∞ 1 := by
  refine ⟨le_top, one_pos, fun n ↦ ?_⟩
  let R : (Fin n → 𝕜) →L[𝕜] ZeroAtInftyContinuousMap ℕ 𝕜 :=
    ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight
      (ZeroAtInftyContinuousMap.single (j : ℕ) (1 : 𝕜))
  let S : ZeroAtInftyContinuousMap ℕ 𝕜 →L[𝕜] (Fin n → 𝕜) :=
    ContinuousLinearMap.pi fun j : Fin n ↦ ZeroAtInftyContinuousMap.evalCLM 𝕜 (j : ℕ)
  have hRa_apply (a : Fin n → 𝕜) (k : ℕ) : (R a) k = if hk : k < n then a ⟨k, hk⟩ else 0 := by
    have hsum : (R a) k = ∑ j : Fin n, a j * (if k = (j : ℕ) then (1 : 𝕜) else 0) := by
      simp [R, ContinuousLinearMap.smulRight_apply, ZeroAtInftyContinuousMap.single_apply]
    rw [hsum, sum_fin_single_nat]
  refine ⟨R, S, fun a ↦ funext fun j ↦ by simp [S, hRa_apply, j.isLt], fun a ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound S zero_le_one fun f ↦ by
      rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun j ↦ by
        simpa [S] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (j : ℕ)⟩
  refine (ZeroAtInftyContinuousMap.norm_le (PiLp.norm_nonneg' _)).2 fun k ↦ ?_
  rw [hRa_apply]; split_ifs with hk
  · exact PiLp.norm_apply_le (WithLp.toLp ∞ a) ⟨k, hk⟩
  · simp

/-- The null sequence space `C₀(ℕ, 𝕜)` finitely factors `ℓ_∞ ↪ ℓ_∞`. -/
theorem finitelyFactorsLpInfty_zeroAtInfty (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    FinitelyFactorsLpInfty 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) ∞ :=
  (finitelyFactorsLpInftyWith_zeroAtInfty 𝕜).finitelyFactorsLpInfty

/-- The Rademacher cotype index of `C₀(ℕ, 𝕜)` equals `∞`. -/
theorem cotypeIndex_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    cotypeIndex (ZeroAtInftyContinuousMap ℕ 𝕜) = ∞ :=
  eq_top_iff.2 (finitelyFactorsLpInfty_zeroAtInfty 𝕜).le_cotypeIndex

/-- The `(q, 1)`-summing identity index of `C₀(ℕ, 𝕜)` equals `∞`. -/
theorem summingOneIdentityIndex_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    summingOneIdentityIndex 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) = ∞ :=
  eq_top_iff.2 (finitelyFactorsLpInfty_zeroAtInfty 𝕜).le_summingOneIdentityIndex

end ZeroAtInftyWitnesses

end TauCeti

end
