/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General Talagrand $\gamma_\alpha$ Functionals, Dudley Integral, and Splicing Transfer

Extends `PaperLib.Probability.GenericChaining.Defs` to general Talagrand functionals
$\gamma_\alpha(T, d)$ ($\alpha > 0$) on pseudo-$K$-quasimetric spaces.

## Main declarations

* **General $\gamma_\alpha$ functional**: `ennrealCellCostAlpha`, `ennrealGammaAlpha`, `gammaAlpha`,
  `quasiEDiam_le_ennrealGammaAlpha`, `ennrealGammaAlpha_mono`, `ennrealGammaAlpha_le_of_lipschitz`,
  `ennrealGammaAlpha_const_mul`, `IsPseudoQuasiMetric.ennrealGammaAlpha_le_dyadicEntropy`.
* **Dudley integral & counterexample**: `metricEntropyIntegrand`, `dudleyAlphaConst`,
  `ennrealGammaAlpha_dist_le_const_mul_lintegral_metricEntropy`,
  `ennrealGammaAlpha_dist_le_const_mul_lintegral_metricEntropy_Ioo`,
  `not_lintegral_metricEntropy_le_const_mul_gammaAlpha`.
* **Splicing transfer & witnesses**: `localPolyConst`, `splicingTransferConst`,
  `ennrealGammaAlpha_le_of_near_localPolyCover`,
  `ennrealGammaAlpha_le_of_cthickening_localPolyCover`,
  `ennrealGammaAlpha_univ_fin2_discrete`, `gammaAlpha_univ_fin2_discrete`.

## References

* Shih-Yu Chang, *Geometric Approach For Majorizing Measures*, arXiv:2208.03398 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. General Talagrand $\gamma_\alpha$ Functional ($\alpha > 0$) -/

section GammaAlpha
variable {X Y : Type*} {d d₁ d₂ : X → X → ℝ}

private lemma two_rpow_div_pos (α : ℝ) (h : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ((h : ℝ) / α) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma two_rpow_div_eq_pow (α : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) / α) = ((2 : ℝ) ^ (1 / α)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (1 / α), mul_one_div]

private lemma two_rpow_neg_div_eq_inv_pow (α : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / α) = (((2 : ℝ) ^ (1 / α)) ^ k)⁻¹ := by
  rw [neg_div, Real.rpow_neg zero_le_two, two_rpow_div_eq_pow]

private lemma tsum_nat_shift (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' m : ℕ, f m) = (∑ m ∈ Finset.range n, f m) + ∑' j : ℕ, f (j + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, tsum_eq_zero_add' CompleteLattice.summable, zero_add]
    congr 2; exact tsum_congr fun j ↦ by rw [show j + 1 + k = j + (k + 1) by omega]

/-- Generalized Talagrand chaining cost of `x` for partition sequence `A` and exponent `α`. -/
noncomputable def ennrealCellCostAlpha (d : X → X → ℝ) (α : ℝ) (A : ℕ → Finset (Set X))
    (x : X) : ℝ≥0∞ :=
  ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) * quasiEDiam d (cellOf A h x)

lemma ennrealCellCostAlpha_def (d : X → X → ℝ) (α : ℝ) (A : ℕ → Finset (Set X)) (x : X) :
    ennrealCellCostAlpha d α A x =
      ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) * quasiEDiam d (cellOf A h x) := rfl

/-- Extended-real-valued general Talagrand functional $\gamma_\alpha(T, d)$. -/
noncomputable def ennrealGammaAlpha (d : X → X → ℝ) (α : ℝ) (T : Set X) : ℝ≥0∞ :=
  ⨅ (A : ℕ → Finset (Set X)) (_ : IsAdmissiblePartitionSeq T A),
    ⨆ x ∈ T, ennrealCellCostAlpha d α A x

lemma ennrealGammaAlpha_def (d : X → X → ℝ) (α : ℝ) (T : Set X) :
    ennrealGammaAlpha d α T = ⨅ (A : ℕ → Finset (Set X)) (_ : IsAdmissiblePartitionSeq T A),
      ⨆ x ∈ T, ennrealCellCostAlpha d α A x := rfl

/-- Real-valued general Talagrand functional `(ennrealGammaAlpha d α T).toReal` (`0` if `⊤`). -/
noncomputable def gammaAlpha (d : X → X → ℝ) (α : ℝ) (T : Set X) : ℝ :=
  (ennrealGammaAlpha d α T).toReal

lemma gammaAlpha_def (d : X → X → ℝ) (α : ℝ) (T : Set X) :
    gammaAlpha d α T = (ennrealGammaAlpha d α T).toReal := rfl

theorem gammaAlpha_nonneg (d : X → X → ℝ) (α : ℝ) (T : Set X) : 0 ≤ gammaAlpha d α T :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem ennrealCellCostAlpha_two_eq (d : X → X → ℝ)
    (A : ℕ → Finset (Set X)) (x : X) : ennrealCellCostAlpha d 2 A x = ennrealCellCost d A x := rfl

@[simp, grind =] theorem ennrealGammaAlpha_two_eq_ennrealGamma2 (d : X → X → ℝ) (T : Set X) :
    ennrealGammaAlpha d 2 T = ennrealGamma2 T d := rfl

@[simp, grind =] theorem gammaAlpha_two_eq_gamma2 (d : X → X → ℝ) (T : Set X) :
    gammaAlpha d 2 T = gamma2 T d := rfl

theorem ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq {α : ℝ} {T : Set X}
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq T A) :
    ennrealGammaAlpha d α T ≤ ⨆ x ∈ T, ennrealCellCostAlpha d α A x := iInf₂_le A hA

theorem ennrealGammaAlpha_le_of_forall {α : ℝ} {T : Set X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq T A) {c : ℝ≥0∞}
    (hc : ∀ x ∈ T, ennrealCellCostAlpha d α A x ≤ c) : ennrealGammaAlpha d α T ≤ c :=
  (ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq hA).trans (iSup₂_le hc)

@[simp, grind =] theorem ennrealGammaAlpha_empty (d : X → X → ℝ) (α : ℝ) :
    ennrealGammaAlpha d α (∅ : Set X) = 0 :=
  le_antisymm (ennrealGammaAlpha_le_of_forall isAdmissiblePartitionSeq_empty fun _ h ↦ h.elim)
    bot_le

@[simp, grind =] theorem gammaAlpha_empty (d : X → X → ℝ) (α : ℝ) :
    gammaAlpha d α (∅ : Set X) = 0 := by simp [gammaAlpha_def]

/-- On a singleton `{x}` with `d x x ≤ 0`, `ennrealGammaAlpha d α {x} = 0`. -/
theorem ennrealGammaAlpha_singleton {α : ℝ} {x : X} (hx : d x x ≤ 0) :
    ennrealGammaAlpha d α {x} = 0 :=
  le_antisymm (ennrealGammaAlpha_le_of_forall (isAdmissiblePartitionSeq_const {x}) fun y hy ↦ by
    rw [mem_singleton_iff.mp hy, ennrealCellCostAlpha_def]
    simp [(isAdmissiblePartitionSeq_const {x}).cellOf_eq_of_mem (Finset.mem_singleton_self _) rfl,
      quasiEDiam_singleton hx]) bot_le

theorem gammaAlpha_singleton {α : ℝ} {x : X} (hx : d x x ≤ 0) : gammaAlpha d α {x} = 0 := by
  simp [gammaAlpha_def, ennrealGammaAlpha_singleton hx]

/-- The `h = 0` term of any admissible partition sequence gives `quasiEDiam d T ≤ γ_α(T, d)`. -/
theorem quasiEDiam_le_ennrealGammaAlpha (d : X → X → ℝ) (α : ℝ) (T : Set X) :
    quasiEDiam d T ≤ ennrealGammaAlpha d α T :=
  le_iInf₂ fun A hA ↦ by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
    refine le_trans ?_ (le_iSup₂_of_le x₀ hx₀ le_rfl)
    simpa [ennrealCellCostAlpha_def, hA.cellOf_zero hx₀] using le_tsum (fun h : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) * quasiEDiam d (cellOf A h x₀)) 0

/-- Subset monotonicity of `ennrealGammaAlpha`. -/
theorem ennrealGammaAlpha_mono {S T : Set X} (hST : S ⊆ T) (d : X → X → ℝ) (α : ℝ) :
    ennrealGammaAlpha d α S ≤ ennrealGammaAlpha d α T :=
  le_iInf₂ fun _ hA ↦ let ⟨_, hB, hsub⟩ := hA.exists_restrict hST
    (ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq hB).trans <| iSup₂_le fun x hx ↦
      (tsum_le_tsum fun h ↦ mul_le_mul_right (quasiEDiam_mono (hsub h x hx)) _).trans
        (le_iSup₂_of_le x (hST hx) le_rfl)

/-- Pointwise distance monotonicity of `ennrealGammaAlpha` on `T`. -/
theorem ennrealGammaAlpha_mono_dist {T : Set X} (α : ℝ)
    (h : ∀ x ∈ T, ∀ y ∈ T, d₁ x y ≤ d₂ x y) :
    ennrealGammaAlpha d₁ α T ≤ ennrealGammaAlpha d₂ α T :=
  le_iInf₂ fun _ hA ↦ (ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq hA).trans <|
    iSup₂_le fun x hx ↦ (tsum_le_tsum fun k ↦ mul_le_mul_right (quasiEDiam_mono_dist
      fun u hu v hv ↦ h u (hA.cellOf_subset k x hu) v (hA.cellOf_subset k x hv)) _).trans
      (le_iSup₂_of_le x hx le_rfl)

/-- Lipschitz contraction for `ennrealGammaAlpha` under an arbitrary map `f : X → Y`. -/
theorem ennrealGammaAlpha_le_of_lipschitz {d' : Y → Y → ℝ} {α : ℝ} {T : Set X} {f : X → Y}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x ∈ T, ∀ y ∈ T, d' (f x) (f y) ≤ L * d x y) :
    ennrealGammaAlpha d' α (f '' T) ≤ ENNReal.ofReal L * ennrealGammaAlpha d α T := by
  rcases T.eq_empty_or_nonempty with rfl | hTne; · simp
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · rw [ENNReal.ofReal_zero, zero_mul]
    refine ennrealGammaAlpha_le_of_forall (isAdmissiblePartitionSeq_const (f '' T)) fun y _ ↦ ?_
    have hz : ∀ h, quasiEDiam d' (cellOf (fun _ ↦ {f '' T}) h y) = 0 := fun h ↦
      le_antisymm (quasiEDiam_le_iff.mpr fun u hu v hv ↦ by
        obtain ⟨_, hx₁, rfl⟩ := (isAdmissiblePartitionSeq_const _).cellOf_subset h y hu
        obtain ⟨_, hx₂, rfl⟩ := (isAdmissiblePartitionSeq_const _).cellOf_subset h y hv
        exact (ENNReal.ofReal_eq_zero.mpr (by linarith [hlip _ hx₁ _ hx₂])).le) bot_le
    simp [ennrealCellCostAlpha_def, hz]
  · conv_rhs =>
      rw [ennrealGammaAlpha_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
    refine le_iInf fun A ↦ ?_; by_cases hA : IsAdmissiblePartitionSeq T A
    · simp only [hA, iInf_pos]
      obtain ⟨B, g, hB, hg, hcell⟩ := hA.exists_image_of_nonempty hTne f
      refine (ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq hB).trans <| iSup₂_le fun y hy ↦
        le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le (g y) (hg y hy).1 le_rfl) _)
      rw [ennrealCellCostAlpha_def, ennrealCellCostAlpha_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun h ↦ by
        rw [mul_left_comm]; refine mul_le_mul_right (quasiEDiam_le_iff.mpr fun u hu v hv ↦ ?_) _
        have hu' := hB.cellOf_subset h y hu; have hv' := hB.cellOf_subset h y hv
        rw [← (hg u hu').2, ← (hg v hv').2]
        exact (ENNReal.ofReal_le_ofReal (hlip _ (hg u hu').1 _ (hg v hv').1)).trans <|
          (ENNReal.ofReal_mul hL).trans_le (mul_le_mul_right
            (ofReal_le_quasiEDiam (hcell h y hy u hu) (hcell h y hy v hv)) _)
    · simp only [hA, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hLpos).ne']; exact le_top

/-- Positive homogeneity of `ennrealGammaAlpha` under nonnegative scalar multiplication `c * d`. -/
theorem ennrealGammaAlpha_const_mul (d : X → X → ℝ) (α : ℝ) (T : Set X) {c : ℝ} (hc : 0 ≤ c) :
    ennrealGammaAlpha (fun x y ↦ c * d x y) α T = ENNReal.ofReal c * ennrealGammaAlpha d α T := by
  refine le_antisymm (by simpa only [image_id] using
    ennrealGammaAlpha_le_of_lipschitz (α := α) (f := id) hc fun _ _ _ _ ↦ le_rfl) ?_
  rcases eq_or_lt_of_le hc with rfl | hcpos; · simp
  have hge : ennrealGammaAlpha d α T ≤
      ENNReal.ofReal c⁻¹ * ennrealGammaAlpha (fun x y ↦ c * d x y) α T := by
    simpa only [image_id] using ennrealGammaAlpha_le_of_lipschitz (α := α) (f := id)
      (inv_nonneg.mpr hc) (d := fun x y ↦ c * d x y) (d' := d)
      fun _ _ _ _ ↦ by simp [inv_mul_cancel_left₀ hcpos.ne']
  exact (mul_le_mul_right hge _).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc, mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one,
      one_mul]

/-- Every finite set `T` on which `d x x ≤ 0` has finite `ennrealGammaAlpha d α T < ⊤`. -/
theorem ennrealGammaAlpha_lt_top_of_finite {α : ℝ} {T : Set X} (hT : T.Finite)
    (hdiag : ∀ x ∈ T, d x x ≤ 0) : ennrealGammaAlpha d α T < ⊤ := by
  obtain ⟨h₀, A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail hT
  refine lt_of_le_of_lt (b := (∑ h ∈ Finset.range h₀,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α))) * quasiEDiam d T)
    (ennrealGammaAlpha_le_of_forall hA fun x hx ↦ ?_) <| ENNReal.mul_lt_top
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top) (quasiEDiam_lt_top_of_finite hT)
  rw [ennrealCellCostAlpha_def, tsum_eq_sum (s := Finset.range h₀), Finset.sum_mul]
  · exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_right (quasiEDiam_mono (hA.cellOf_subset h x)) _
  · exact fun h hh ↦ by rw [htail h (not_lt.mp (Finset.mem_range.not.mp hh)) x hx,
      quasiEDiam_singleton (hdiag x hx), mul_zero]

end GammaAlpha

/-! ### 2. Dyadic Entropy Bound, Dudley Continuous Integral, and Reverse-Dudley Counterexample -/

section DudleyAlpha

private noncomputable abbrev powW (α : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α))

/-- Exact cover-sequence upper bound for `ennrealGammaAlpha` from external `2^(2^k)`-covers. -/
theorem IsPseudoQuasiMetric.ennrealGammaAlpha_le_of_externalCovers {X : Type*} {d : X → X → ℝ}
    {K : ℝ} (hd : IsPseudoQuasiMetric d K) (α : ℝ) {T : Set X} {r : ℕ → ℝ}
    (hcov : ∀ k : ℕ, HasExternalQuasiCover T d (2 ^ (2 ^ k)) (r k)) :
    ennrealGammaAlpha d α T ≤ quasiEDiam d T + ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / α) * K) *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) * ENNReal.ofReal (r k) := by
  obtain ⟨A, hA, hdiam⟩ := hd.exists_isAdmissiblePartitionSeq_of_externalCovers hcov
  refine ennrealGammaAlpha_le_of_forall hA fun x hx ↦ ?_
  rw [ennrealCellCostAlpha_def, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    hA.cellOf_zero hx]
  refine add_le_add_right (by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ (mul_le_mul_right (hdiam k x hx) _).trans_eq ?_
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / α) := (Real.rpow_pos_of_pos zero_lt_two _).le
    rw [two_rpow_div_eq_pow, pow_succ', ← two_rpow_div_eq_pow, ENNReal.ofReal_mul h2,
      ENNReal.ofReal_mul (by linarith [hd.one_le]),
      show 2 * (2 : ℝ) ^ (1 / α) * K = (2 : ℝ) ^ (1 / α) * (2 * K) by ring,
      ENNReal.ofReal_mul h2]; ring) _

/-- **Dyadic entropy upper bound for $\gamma_\alpha$** on a pseudo-`K`-quasimetric space. -/
theorem IsPseudoQuasiMetric.ennrealGammaAlpha_le_dyadicEntropy {X : Type*} {d : X → X → ℝ}
    {K : ℝ} (hd : IsPseudoQuasiMetric d K) (α : ℝ) (T : Set X) :
    ennrealGammaAlpha d α T ≤ ENNReal.ofReal ((2 + 2 * (2 : ℝ) ^ (1 / α)) * K) *
      ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) *
        ennrealEntropyNumber T d (admissibleCard h) := by
  set C : ℝ := 2 * (2 : ℝ) ^ (1 / α) * K with hCeq
  have hCpos : 0 < C := mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos zero_lt_two _))
    hd.pos_const
  set S : ℝ≥0∞ := ∑' k : ℕ, powW α k * ennrealEntropyNumber T d (2 ^ (2 ^ k)) with hSeq
  have haug : ennrealGammaAlpha d α T ≤ quasiEDiam d T + ENNReal.ofReal C * S := by
    by_cases htop : quasiEDiam d T + ENNReal.ofReal C * S = ⊤; · exact htop ▸ le_top
    have het : ∀ k : ℕ, ennrealEntropyNumber T d (2 ^ (2 ^ k)) ≠ ⊤ := fun k hk ↦ htop <| by
      have hS : S = ⊤ := top_unique <| by
        have hle := le_tsum (fun j : ℕ ↦ powW α j * ennrealEntropyNumber T d (2 ^ (2 ^ j))) k
        rwa [← hSeq, hk, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (two_rpow_div_pos α k)).ne'] at hle
      rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact add_top _
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let ε : ℝ := (η : ℝ) / C; have hεpos : 0 < ε := div_pos (by exact_mod_cast hη) hCpos
    let δ : ℕ → ℝ := fun k ↦ ε / (2 * ((2 : ℝ) ^ (1 / α + 1)) ^ k)
    have hδpos : ∀ k, 0 < δ k := fun k ↦
      div_pos hεpos (mul_pos zero_lt_two (pow_pos (Real.rpow_pos_of_pos zero_lt_two _) k))
    have hcov : ∀ k, HasExternalQuasiCover T d (2 ^ (2 ^ k))
        (entropyNumber T d (2 ^ (2 ^ k)) + δ k) := fun k ↦
      (hasQuasiCover_of_ennrealEntropyNumber_lt <| by
        rw [← ENNReal.ofReal_toReal (het k)]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos (entropyNumber_nonneg _ _ _) (hδpos k))).mpr
          (lt_add_of_pos_right _ (hδpos k))).toExternal
    have hgeom : (∑' k : ℕ, powW α k * ENNReal.ofReal (δ k)) ≤ ENNReal.ofReal ε := by
      have ht : ∀ k : ℕ, powW α k * ENNReal.ofReal (δ k) =
          ENNReal.ofReal (ε / 2) * (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦ by
        have hpow : ((2 : ℝ) ^ (1 / α + 1)) ^ k = (2 : ℝ) ^ ((k : ℝ) / α) * (2 : ℝ) ^ k := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_pow, two_rpow_div_eq_pow]
        have hreal : (2 : ℝ) ^ ((k : ℝ) / α) * δ k = (ε / 2) * (1 / 2 : ℝ) ^ k := by
          dsimp only [δ]; rw [hpow, one_div_pow]; have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [(two_rpow_div_pos α k).ne', h2k]
        rw [← ENNReal.ofReal_mul (two_rpow_div_pos α k).le, hreal,
          ENNReal.ofReal_mul (div_nonneg hεpos.le zero_le_two), ENNReal.ofReal_pow (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
            rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by simp) (by rw [← one_div, ENNReal.add_halves])
      simp_rw [ht]; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub, inv_inv,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (div_nonneg hεpos.le zero_le_two), div_mul_cancel₀ _ two_ne_zero]
    have hsum : (∑' k : ℕ, powW α k * ENNReal.ofReal (entropyNumber T d (2 ^ (2 ^ k)) + δ k)) ≤
        S + ENNReal.ofReal ε := by
      have ht : ∀ k : ℕ, powW α k * ENNReal.ofReal (entropyNumber T d (2 ^ (2 ^ k)) + δ k) =
          powW α k * ennrealEntropyNumber T d (2 ^ (2 ^ k)) + powW α k * ENNReal.ofReal (δ k) :=
        fun k ↦ by rw [ENNReal.ofReal_add (entropyNumber_nonneg _ _ _) (hδpos k).le,
          entropyNumber_def, ENNReal.ofReal_toReal (het k), mul_add]
      simp_rw [ht]; rw [tsum_add, hSeq]; exact add_le_add_right hgeom _
    exact ((hd.ennrealGammaAlpha_le_of_externalCovers α hcov).trans
      (add_le_add_right (mul_le_mul_right hsum _) _)).trans_eq <| by
        rw [mul_add, ← ENNReal.ofReal_mul hCpos.le, mul_div_cancel₀ _ hCpos.ne',
          ENNReal.ofReal_coe_nnreal, add_assoc]
  have h1 : quasiEDiam d T ≤ ENNReal.ofReal (2 * K) *
      ∑' h : ℕ, powW α h * ennrealEntropyNumber T d (admissibleCard h) :=
    (hd.quasiEDiam_le_two_mul_entropyNumber_one T).trans (mul_le_mul_right (by
      simpa [powW, admissibleCard_zero] using
        le_tsum (fun h : ℕ ↦ powW α h * ennrealEntropyNumber T d (admissibleCard h)) 0) _)
  exact (haug.trans (add_le_add h1 (mul_le_mul_right (tsum_le_tsum fun k ↦
    mul_le_mul_right (ennrealEntropyNumber_anti T d (admissibleCard_le_two_pow_two_pow k)) _)
    _))).trans_eq <| by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hd.nonneg_const]) hCpos.le]
    congr 2; rw [hCeq]; ring

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

/-- Metric entropy integrand `(log N(T, dist, ε))^(1/α)` on a pseudometric space, guarded against
nonpositive scales (`0` for `ε ≤ 0`) and infinite covering numbers (`⊤`). -/
noncomputable def metricEntropyIntegrand (T : Set X) (α ε : ℝ) : ℝ≥0∞ :=
  if ε ≤ 0 then 0 else if Metric.coveringNumber (Real.toNNReal ε) T = ⊤ then ⊤
  else ENNReal.ofReal
    ((Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)) ^ (1 / α))

lemma metricEntropyIntegrand_def (T : Set X) (α ε : ℝ) :
    metricEntropyIntegrand T α ε =
      if ε ≤ 0 then 0 else if Metric.coveringNumber (Real.toNNReal ε) T = ⊤ then ⊤
      else ENNReal.ofReal
        ((Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)) ^ (1 / α)) := rfl

@[simp, grind =] theorem metricEntropyIntegrand_of_nonpos (T : Set X) (α : ℝ) {ε : ℝ}
    (hε : ε ≤ 0) : metricEntropyIntegrand T α ε = 0 := by simp [metricEntropyIntegrand_def, hε]

theorem metricEntropyIntegrand_of_top (T : Set X) (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (htop : Metric.coveringNumber (Real.toNNReal ε) T = ⊤) :
    metricEntropyIntegrand T α ε = ⊤ := by simp [metricEntropyIntegrand_def, not_le.mpr hε, htop]

theorem metricEntropyIntegrand_of_ne_top (T : Set X) (α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hne : Metric.coveringNumber (Real.toNNReal ε) T ≠ ⊤) :
    metricEntropyIntegrand T α ε = ENNReal.ofReal
      ((Real.log ((Metric.coveringNumber (Real.toNNReal ε) T).toNat : ℝ)) ^ (1 / α)) := by
  simp [metricEntropyIntegrand_def, not_le.mpr hε, hne]

/-- `metricEntropyIntegrand T α` is antitone on `(0, ∞)` when `0 < α`. -/
theorem metricEntropyIntegrand_antiOn (T : Set X) {α : ℝ} (hα : 0 < α) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    metricEntropyIntegrand T α ε₂ ≤ metricEntropyIntegrand T α ε₁ := by
  have hcov := Metric.coveringNumber_anti (A := T) (Real.toNNReal_le_toNNReal hle)
  by_cases htop₁ : Metric.coveringNumber (Real.toNNReal ε₁) T = ⊤
  · rw [metricEntropyIntegrand_of_top T α hε₁ htop₁]; exact le_top
  · rw [metricEntropyIntegrand_of_ne_top T α hε₁ htop₁,
      metricEntropyIntegrand_of_ne_top T α (hε₁.trans_le hle) (ne_top_of_le_ne_top htop₁ hcov)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε₂) T).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero, Real.zero_rpow (one_div_pos.mpr hα).ne']
      exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
    · exact Real.rpow_le_rpow (Real.log_natCast_nonneg _)
        (Real.log_le_log (by exact_mod_cast hpos)
          (by exact_mod_cast ENat.toNat_le_toNat hcov htop₁)) (one_div_nonneg.mpr hα.le)

/-- `metricEntropyIntegrand T α ε = 0` when `Metric.ediam T ≤ ENNReal.ofReal ε` (`0 < α`). -/
theorem metricEntropyIntegrand_eq_zero_of_ediam_le {T : Set X} {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hd : Metric.ediam T ≤ ENNReal.ofReal ε) : metricEntropyIntegrand T α ε = 0 := by
  have hle1 := Metric.coveringNumber_le_one_of_ediam_le (by simpa [ENNReal.ofReal] using hd)
  rw [metricEntropyIntegrand_of_ne_top T α hε (ne_top_of_le_ne_top (by simp) hle1)]
  have hnat : (Metric.coveringNumber (Real.toNNReal ε) T).toNat ≤ 1 := by
    simpa using ENat.toNat_le_toNat hle1 (by simp : (1 : ℕ∞) ≠ ⊤)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat with h0 | h1
  · simp [h0, Real.zero_rpow (inv_ne_zero hα.ne')]
  · simp [h1, Real.zero_rpow (inv_ne_zero hα.ne')]

/-- Explicit positive constant for the continuous Dudley integral upper bound on $\gamma_\alpha$. -/
noncomputable def dudleyAlphaConst (α : ℝ) : ℝ :=
  (2 + 2 * (2 : ℝ) ^ (1 / α)) * ((2 : ℝ) ^ (1 / α) / ((2 : ℝ) ^ (1 / α) - 1)) /
    (Real.log 2) ^ (1 / α)

lemma dudleyAlphaConst_def (α : ℝ) :
    dudleyAlphaConst α = (2 + 2 * (2 : ℝ) ^ (1 / α)) *
      ((2 : ℝ) ^ (1 / α) / ((2 : ℝ) ^ (1 / α) - 1)) / (Real.log 2) ^ (1 / α) := rfl

theorem dudleyAlphaConst_pos {α : ℝ} (hα : 0 < α) : 0 < dudleyAlphaConst α := by
  have h1 : 0 < (2 : ℝ) ^ (1 / α) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα))
  have h2 : 0 < (Real.log 2) ^ (1 / α) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  rw [dudleyAlphaConst_def]; positivity

private lemma hasQuasiCover_of_coveringNumber_le {T : Set X} {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (hcov : Metric.coveringNumber (Real.toNNReal ε) T ≤ n) : HasQuasiCover T dist n ε := by
  classical
  obtain ⟨C, hCT, hCfin, hCcov, hCcard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hcov)
  refine ⟨hCfin.toFinset, by exact_mod_cast
      (by rwa [← hCfin.encard_eq_coe_toFinset_card, hCcard] : (hCfin.toFinset.card : ℕ∞) ≤ n),
    by simpa using hCT, fun x hx ↦ let ⟨y, hyC, hxy⟩ := hCcov hx; ⟨y, hCfin.mem_toFinset.mpr hyC,
      (ENNReal.ofReal_le_ofReal_iff hε).mp (by simpa [ENNReal.ofReal, edist_dist] using hxy)⟩⟩

private lemma metricEntropyIntegrand_lower_of_two_pow_le {T : Set X} {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) {m : ℕ} (hm : ((2 ^ m : ℕ) : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal ε) T) :
    ENNReal.ofReal (((m : ℝ) * Real.log 2) ^ (1 / α)) ≤ metricEntropyIntegrand T α ε := by
  by_cases htop : Metric.coveringNumber (Real.toNNReal ε) T = ⊤
  · rw [metricEntropyIntegrand_of_top T α hε htop]; exact le_top
  · rw [metricEntropyIntegrand_of_ne_top T α hε htop]
    have hnat : 2 ^ m ≤ (Metric.coveringNumber (Real.toNNReal ε) T).toNat := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]; exact hm
    exact ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow
      (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg one_le_two))
      ((by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] :
        (m : ℝ) * Real.log 2 = Real.log (((2 ^ m : ℕ) : ℝ))).trans_le
        (Real.log_le_log (by positivity) (by exact_mod_cast hnat))) (one_div_nonneg.mpr hα.le)

private lemma metricEntropyIntegrand_lower_of_lt_entropyNumber {T : Set X} {α : ℝ} (hα : 0 < α)
    {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hlt : ENNReal.ofReal ε < ennrealEntropyNumber T dist (admissibleCard h)) :
    ENNReal.ofReal ((2 ^ (h : ℝ) * Real.log 2) ^ (1 / α)) ≤ metricEntropyIntegrand T α ε := by
  have hgt : (admissibleCard h : ℕ∞) < Metric.coveringNumber (Real.toNNReal ε) T := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hlt (ennrealEntropyNumber_le_of_hasQuasiCover hε.le
      (hasQuasiCover_of_coveringNumber_le hε.le hle))
  have hpow : ((2 ^ (2 ^ h) : ℕ) : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal ε) T := by
    cases h with
    | zero =>
      rw [admissibleCard_zero] at hgt
      exact (Order.succ_le_of_lt hgt).trans_eq' (by norm_num)
    | succ k => rw [admissibleCard_succ] at hgt; exact hgt.le
  simpa [Real.rpow_natCast] using metricEntropyIntegrand_lower_of_two_pow_le hα hε hpow

private lemma geom_partial_sum_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (∑ h ∈ Finset.range (k + 1), q ^ h) ≤ (q / (q - 1)) * q ^ k := by
  have hle : (∑ h ∈ Finset.range (k + 1), q ^ h) * (q - 1) ≤ q * q ^ k := by
    rw [geom_sum_mul, pow_succ']; linarith
  exact ((le_div_iff₀ (sub_pos.mpr hq)).mpr hle).trans_eq (by ring)

private lemma tsum_dyadic_entropy_le_lintegral (T : Set X) {α : ℝ} (hα : 0 < α) :
    (∑' h : ℕ, powW α h * ennrealEntropyNumber T dist (admissibleCard h)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 / α) / ((2 : ℝ) ^ (1 / α) - 1)) / (Real.log 2) ^ (1 / α)) *
        ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand T α ε := by
  set q : ℝ := (2 : ℝ) ^ (1 / α)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have hqpos : 0 < q := zero_lt_one.trans hq; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogp : 0 < (Real.log 2) ^ (1 / α) := Real.rpow_pos_of_pos hlog2 _
  have hCpos : 0 < (q / (q - 1)) / (Real.log 2) ^ (1 / α) :=
    div_pos (div_pos hqpos (sub_pos.mpr hq)) hlogp
  set e : ℕ → ℝ≥0∞ := fun h ↦ ennrealEntropyNumber T dist (admissibleCard h)
  have he_anti : Antitone e := fun _ _ h ↦ ennrealEntropyNumber_anti T dist (admissibleCard_mono h)
  by_cases h0top : e 0 = ⊤
  · have htop : ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand T α ε = ⊤ := top_unique <| by
      have h1 : ENNReal.ofReal ((Real.log 2) ^ (1 / α)) * volume (Set.Ioi (0 : ℝ)) ≤
          ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand T α ε := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioi fun ε hε ↦ by
          simpa using metricEntropyIntegrand_lower_of_lt_entropyNumber hα hε
            (show ENNReal.ofReal ε < e 0 from h0top ▸ ENNReal.ofReal_lt_top)
      rwa [Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlogp).ne'] at h1
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top
  have hfin : ∀ h, e h ≠ ⊤ := fun h ↦ ne_top_of_le_ne_top h0top (he_anti (Nat.zero_le h))
  let r : ℕ → ℝ := fun h ↦ (e h).toReal
  have hr_nn : ∀ h, 0 ≤ r h := fun _ ↦ ENNReal.toReal_nonneg
  have hr_anti : Antitone r := fun m _ hmn ↦ ENNReal.toReal_mono (hfin m) (he_anti hmn)
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  refine (Finset.sum_le_sum_of_subset hN).trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hNpos; · simp
  let a : ℕ → ℝ := fun k ↦ if k < N then r (k + 1) else 0
  let b : ℕ → ℝ := fun k ↦ if k < N then r k else r N
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioo (a k) (b k); let idx : ℕ → ℕ := fun k ↦ min k (N - 1)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; split_ifs <;> [exact hr_nn _; exact le_rfl]
  have hJ_disj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint J := fun i hi j hj hij ↦ by
    have hlt : ∀ {u v : ℕ}, u < v → v ≤ N → Disjoint (J u) (J v) := fun {u v} huv hvN ↦
      Set.disjoint_left.mpr fun x hxu hxv ↦ by
        have huN : u < N := lt_of_lt_of_le huv hvN
        dsimp only [J, a, b] at hxu hxv; simp only [huN, ↓reduceIte] at hxu
        by_cases hv : v < N <;> simp only [hv, ↓reduceIte] at hxv <;>
          linarith [hxu.1, hxv.2, hr_anti (Nat.succ_le_of_lt huv), hr_anti (Nat.succ_le_of_lt huN)]
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (fun h ↦ (hlt h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm)
  have hJ_lb : ∀ k ∈ Finset.range (N + 1),
      ENNReal.ofReal ((Real.log 2) ^ (1 / α) * (q ^ idx k * (b k - a k))) ≤
        ∫⁻ ε in J k, metricEntropyIntegrand T α ε := fun k _ ↦ by
    have hfact : (2 ^ (idx k : ℝ) * Real.log 2) ^ (1 / α) = (Real.log 2) ^ (1 / α) * q ^ idx k := by
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hlog2.le, ← Real.rpow_mul zero_le_two,
        mul_one_div, two_rpow_div_eq_pow, mul_comm]
    rw [← mul_assoc, ← hfact, ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo,
      ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun ε hε ↦
      metricEntropyIntegrand_lower_of_lt_entropyNumber hα (lt_of_le_of_lt (ha_nn k) hε.1) ?_
    change ENNReal.ofReal ε < e (idx k); rw [← ENNReal.ofReal_toReal (hfin (idx k))]
    have hble : b k ≤ r (idx k) := by
      dsimp only [b, idx]; split_ifs with hkN
      · rw [min_eq_left (by omega : k ≤ N - 1)]
      · exact hr_anti ((min_le_right _ _).trans (Nat.sub_le N 1))
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((lt_of_le_of_lt (ha_nn k) hε.1).trans (hε.2.trans_le hble))).mpr (hε.2.trans_le hble)
  have habel : (∑ h ∈ Finset.range N, q ^ h * r h) ≤ (q / (q - 1)) *
      ∑ k ∈ Finset.range (N + 1), q ^ idx k * (b k - a k) := by
    have hsum : ∀ m : ℕ, (∑ h ∈ Finset.range m, q ^ h * r h) =
        (∑ k ∈ Finset.range m, (∑ h ∈ Finset.range (k + 1), q ^ h) * (r k - r (k + 1))) +
          (∑ h ∈ Finset.range m, q ^ h) * r m := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i ↦ _ * (r i - r (i + 1))),
          Finset.sum_range_succ (fun h ↦ q ^ h)]; ring
    rw [hsum N, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
    · simp only [a, b, idx, Finset.mem_range.mp hk, ↓reduceIte,
        min_eq_left (by have := Finset.mem_range.mp hk; omega : k ≤ N - 1)]
      exact (mul_le_mul_of_nonneg_right (geom_partial_sum_le hq k)
        (sub_nonneg.mpr (hr_anti (Nat.le_succ k)))).trans_eq (by ring)
    · have hgp := geom_partial_sum_le hq (N - 1); rw [Nat.sub_add_cancel hNpos] at hgp
      simp only [a, b, idx, lt_irrefl, ↓reduceIte, sub_zero, min_eq_right (Nat.sub_le N 1)]
      exact (mul_le_mul_of_nonneg_right hgp (hr_nn N)).trans_eq (by ring)
  have hsum_int : ENNReal.ofReal ((Real.log 2) ^ (1 / α) *
      ∑ k ∈ Finset.range (N + 1), q ^ idx k * (b k - a k)) ≤
      ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand T α ε := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg hlogp.le (mul_nonneg (pow_nonneg hqpos.le _) (by
        dsimp only [a, b]; split_ifs
        · exact sub_nonneg.mpr (hr_anti (Nat.le_succ k))
        · linarith [hr_nn N]))]
    exact (Finset.sum_le_sum hJ_lb).trans <|
      (lintegral_biUnion_finset hJ_disj (fun _ _ ↦ measurableSet_Ioo) _).symm.trans_le
        (lintegral_mono_set (Set.iUnion₂_subset fun k _ _ hx ↦ lt_of_le_of_lt (ha_nn k) hx.1))
  have hLHS : (∑ h ∈ Finset.range N, powW α h * e h) =
      ENNReal.ofReal (∑ h ∈ Finset.range N, q ^ h * r h) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ mul_nonneg (pow_nonneg hqpos.le h) (hr_nn h)]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [powW, two_rpow_div_eq_pow, ← ENNReal.ofReal_toReal (hfin h),
        ENNReal.ofReal_mul (pow_nonneg hqpos.le h)]
  rw [hLHS]; exact (ENNReal.ofReal_le_ofReal habel).trans <| (show ENNReal.ofReal ((q / (q - 1)) *
      ∑ k ∈ Finset.range (N + 1), q ^ idx k * (b k - a k)) =
      ENNReal.ofReal ((q / (q - 1)) / (Real.log 2) ^ (1 / α)) * ENNReal.ofReal
        ((Real.log 2) ^ (1 / α) * ∑ k ∈ Finset.range (N + 1), q ^ idx k * (b k - a k)) by
    rw [← ENNReal.ofReal_mul hCpos.le]; congr 1; field_simp [hlogp.ne']).trans_le
    (mul_le_mul_right hsum_int _)

/-- **Dudley's continuous metric-entropy integral upper bound for $\gamma_\alpha$** on any
pseudometric space (`0 < α`). -/
theorem ennrealGammaAlpha_dist_le_const_mul_lintegral_metricEntropy (T : Set X) {α : ℝ}
    (hα : 0 < α) :
    ennrealGammaAlpha (dist : X → X → ℝ) α T ≤ ENNReal.ofReal (dudleyAlphaConst α) *
        ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand T α ε := by
  have hdy := (isPseudoQuasiMetric_dist (X := X)).ennrealGammaAlpha_le_dyadicEntropy α T
  rw [mul_one] at hdy
  have h1 : 0 ≤ 2 + 2 * (2 : ℝ) ^ (1 / α) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _; positivity
  exact hdy.trans <| (mul_le_mul_right (tsum_dyadic_entropy_le_lintegral T hα) _).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.ofReal_mul h1, dudleyAlphaConst_def]; congr 2; ring

/-- Truncated Dudley continuous metric-entropy integral bound over `(0, D)` whenever
`Metric.ediam T ≤ ENNReal.ofReal D` (`0 < α`). -/
theorem ennrealGammaAlpha_dist_le_const_mul_lintegral_metricEntropy_Ioo {T : Set X} {α D : ℝ}
    (hα : 0 < α) (hdiam : Metric.ediam T ≤ ENNReal.ofReal D) :
    ennrealGammaAlpha (dist : X → X → ℝ) α T ≤ ENNReal.ofReal (dudleyAlphaConst α) *
        ∫⁻ ε in Set.Ioo (0 : ℝ) D, metricEntropyIntegrand T α ε := by
  refine (ennrealGammaAlpha_dist_le_const_mul_lintegral_metricEntropy T hα).trans <|
    mul_le_mul_right ?_ _
  have hzero : ∫⁻ ε in Set.Ioi (0 : ℝ) ∩ Set.Ici D, metricEntropyIntegrand T α ε = 0 :=
    le_antisymm ((setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Ici) fun ε hε ↦
      (metricEntropyIntegrand_eq_zero_of_ediam_le hα hε.1
        (hdiam.trans (ENNReal.ofReal_le_ofReal hε.2))).le).trans_eq (by simp)) bot_le
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 D ∪ (Set.Ioi 0 ∩ Set.Ici D) := fun x hx ↦
    (lt_or_ge x D).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
  exact (lintegral_mono_set hsub).trans <|
    (lintegral_union_le _ _ _).trans_eq (by rw [hzero, add_zero])

end PseudoMetric

/-! #### Multi-shell ultrametric counterexample to reverse Dudley -/

private abbrev ShellSpace (M : ℕ) := Σ j : Fin M, Fin (2 ^ 2 ^ (j.val + 1))

@[instance_reducible]
private noncomputable def shellMetricSpace (α : ℝ) (M : ℕ) : MetricSpace (ShellSpace M) :=
  let _ : TopologicalSpace (ShellSpace M) := ⊥
  let w : Fin M → ℝ := fun a ↦ (2 : ℝ) ^ (-(a.val : ℝ) / α)
  let d : ShellSpace M → ShellSpace M → ℝ := fun x y ↦ if x = y then 0 else max (w x.1) (w y.1)
  MetricSpace.ofDistTopology d (fun _ ↦ by simp [d])
    (fun x y ↦ by by_cases h : x = y <;> simp [d, h, Ne.symm, max_comm])
    (fun x y z ↦ by
      have hp : ∀ a : Fin M, 0 < w a := fun _ ↦ Real.rpow_pos_of_pos zero_lt_two _
      have hnn : ∀ a b, 0 ≤ d a b := fun a b ↦ by
        dsimp only [d]; split_ifs <;> [exact le_rfl; exact (hp a.1).le.trans (le_max_left _ _)]
      by_cases hxz : x = z
      · subst hxz; simp only [d, ↓reduceIte]; exact add_nonneg (hnn _ _) (hnn _ _)
      by_cases hxy : x = y; · subst hxy; simp [d, hxz]
      by_cases hyz : y = z; · subst hyz; simp [d, hxz]
      simp only [d, hxz, hxy, hyz, ↓reduceIte]
      exact max_le
        (by linarith [le_max_left (w x.1) (w y.1), le_max_left (w y.1) (w z.1), hp y.1])
        (by linarith [le_max_right (w y.1) (w z.1), le_max_left (w x.1) (w y.1), hp x.1]))
    (fun s ↦ ⟨fun _ x hx ↦ ⟨w x.1, Real.rpow_pos_of_pos zero_lt_two _, fun y hy ↦ by
        by_cases hxy : x = y; · exact hxy ▸ hx
        simp only [d, hxy, ↓reduceIte] at hy; exact absurd (le_max_left _ _) (not_le_of_gt hy)⟩,
      fun _ ↦ trivial⟩)
    (fun x y h ↦ by
      by_contra hne; simp only [d, hne, ↓reduceIte] at h
      linarith [lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-(x.1.val : ℝ) / α))
        (le_max_left _ (w y.1))])

private lemma sum_two_pow_two_pow_le (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ (2 ^ (j + 1))) + 1 ≤ 2 ^ (2 ^ (m + 1)) := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsq : 2 ^ (2 ^ (k + 1)) + 2 ^ (2 ^ (k + 1)) ≤ 2 ^ (2 ^ (k + 1 + 1)) := by
      rw [← two_mul, mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := Nat.one_le_two_pow (n := k + 1); rw [pow_succ]; omega)
    omega

private lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero => decide
  | succ j ih => rw [show 4 + (j + 1) = (4 + j) + 1 by omega, pow_succ']; nlinarith

private lemma shellSpace_gammaAlpha_le {α : ℝ} (hα : 0 < α) {k₀ : ℕ} (hk₀ : 4 ≤ k₀) :
    let _ : MetricSpace (ShellSpace (2 ^ 2 ^ k₀)) := shellMetricSpace α (2 ^ 2 ^ k₀)
    ennrealGammaAlpha (dist : ShellSpace (2 ^ 2 ^ k₀) → _ → ℝ) α Set.univ ≤
      ENNReal.ofReal ((((2 : ℝ) ^ (1 / α)) / ((2 : ℝ) ^ (1 / α) - 1)) *
        (((2 : ℝ) ^ (1 / α)) ^ k₀ + ((2 : ℝ) ^ (1 / α)) ^ 2)) := by
  classical
  let M : ℕ := 2 ^ 2 ^ k₀; let _ : MetricSpace (ShellSpace M) := shellMetricSpace α M
  set q : ℝ := (2 : ℝ) ^ (1 / α)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have hqpos : 0 < q := zero_lt_one.trans hq
  let shell : Fin M → Set (ShellSpace M) := fun j ↦ {x | x.1 = j}
  let A : ℕ → Finset (Set (ShellSpace M)) := fun h ↦
    if h ≤ k₀ then {Set.univ} else
      (Finset.univ.filter fun j : Fin M ↦ j.val + 2 < h).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin (2 ^ 2 ^ (j.val + 1)))).image fun i ↦ {⟨j, i⟩}) ∪
      (Finset.univ.filter fun j : Fin M ↦ h ≤ j.val + 2).image shell
  have hmemA : ∀ {h} (_ : ¬ h ≤ k₀) {V}, V ∈ A h ↔
      (∃ x : ShellSpace M, x.1.val + 2 < h ∧ V = {x}) ∨
      ∃ j : Fin M, h ≤ j.val + 2 ∧ V = shell j := fun {h} hn V ↦ by
    simp only [A, hn, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr ⟨fun ⟨j, hj, i, hi⟩ ↦ ⟨⟨j, i⟩, hj, hi.symm⟩,
      fun ⟨⟨j, i⟩, hj, hV⟩ ↦ ⟨j, hj, i, hV.symm⟩⟩
      ⟨fun ⟨j, hj, hV⟩ ↦ ⟨j, hj, hV.symm⟩, fun ⟨j, hj, hV⟩ ↦ ⟨j, hj, hV.symm⟩⟩
  have hA : IsAdmissiblePartitionSeq (Set.univ : Set (ShellSpace M)) A := by
    refine ⟨fun h ↦ ?_, fun _ _ _ ↦ subset_univ _, fun h ↦ ?_, fun h ↦ ?_, fun h S hS ↦ ?_⟩
    · dsimp only [A]; split_ifs with h1; · simpa using one_le_admissibleCard h
      have hc1 : ((Finset.univ.filter fun j : Fin M ↦ j.val + 2 < h).biUnion fun j ↦
          (Finset.univ : Finset (Fin (2 ^ 2 ^ (j.val + 1)))).image fun i ↦
            ({⟨j, i⟩} : Set (ShellSpace M))).card ≤ 2 ^ (2 ^ (h - 1)) := by
        have hstep : ((Finset.univ.filter fun j : Fin M ↦ j.val + 2 < h).biUnion fun j ↦
            (Finset.univ : Finset (Fin (2 ^ 2 ^ (j.val + 1)))).image fun i ↦
              ({⟨j, i⟩} : Set (ShellSpace M))).card ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val + 2 < h), 2 ^ (2 ^ (j.val + 1)) :=
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun j _ ↦
            Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
        have hsub : (Finset.univ.filter fun j : Fin M ↦ j.val + 2 < h).map Fin.valEmbedding ⊆
            Finset.range (h - 2) := fun a ha ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
          exact Finset.mem_range.mpr (by have :=
              (Finset.mem_filter.mp hj).2; change j.val < _; omega)
        have hle := (Finset.sum_le_sum_of_subset (f := fun j ↦ 2 ^ (2 ^ (j + 1))) hsub).trans
          ((Nat.le_succ _).trans (sum_two_pow_two_pow_le (h - 2)))
        refine hstep.trans ?_; simpa [show h - 2 + 1 = h - 1 by omega] using hle
      have hc2 : ((Finset.univ.filter fun j : Fin M ↦ h ≤ j.val + 2).image shell).card ≤
          2 ^ (2 ^ (h - 1)) := (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans <| by
        simpa [M] using Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by omega : k₀ ≤ h - 1))
      have hsq : 2 ^ (2 ^ (h - 1)) + 2 ^ (2 ^ (h - 1)) ≤ admissibleCard h := by
        rw [← two_mul, mul_comm, ← pow_succ]
        have hle : 2 ^ (2 ^ (h - 1) + 1) ≤ 2 ^ (2 ^ ((h - 1) + 1)) :=
          Nat.pow_le_pow_right (by norm_num)
            (by have := Nat.one_le_two_pow (n := h - 1); rw [pow_succ]; omega)
        rwa [← admissibleCard_succ, Nat.sub_add_cancel (by omega)] at hle
      exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hc1 hc2)).trans hsq
    · ext x; simp only [mem_iUnion, mem_univ, iff_true, exists_prop]
      by_cases h1 : h ≤ k₀; · exact ⟨Set.univ, by simp [A, h1], mem_univ x⟩
      by_cases hx : x.1.val + 2 < h
      · exact ⟨{x}, (hmemA h1).mpr (Or.inl ⟨x, hx, rfl⟩), rfl⟩
      · exact ⟨shell x.1, (hmemA h1).mpr (Or.inr ⟨x.1, Nat.le_of_not_lt hx, rfl⟩), rfl⟩
    · by_cases h1 : h ≤ k₀; · simp [A, h1]
      intro S₁ hS₁ S₂ hS₂ hne
      rcases (hmemA h1).mp hS₁ with ⟨x₁, hx₁, rfl⟩ | ⟨j₁, _, rfl⟩ <;>
        rcases (hmemA h1).mp hS₂ with ⟨x₂, hx₂, rfl⟩ | ⟨j₂, _, rfl⟩
      · exact Set.disjoint_singleton.mpr fun heq ↦ hne (by rw [heq])
      · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
          rw [mem_singleton_iff.mp hy1] at hy2; have : x₁.1 = j₂ := hy2; rw [this] at hx₁; omega
      · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
          rw [mem_singleton_iff.mp hy2] at hy1; have : x₂.1 = j₁ := hy1; rw [this] at hx₂; omega
      · exact Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne (by rw [← hy1, hy2])
    · by_cases h1 : h ≤ k₀; · exact ⟨Set.univ, by simp [A, h1], subset_univ _⟩
      rcases (hmemA (show ¬ h + 1 ≤ k₀ by omega)).mp hS with ⟨x, _, rfl⟩ | ⟨j, hj, rfl⟩
      · by_cases hx : x.1.val + 2 < h
        · exact ⟨{x}, (hmemA h1).mpr (Or.inl ⟨x, hx, rfl⟩), subset_rfl⟩
        · exact ⟨shell x.1, (hmemA h1).mpr (Or.inr ⟨x.1, Nat.le_of_not_lt hx, rfl⟩),
            singleton_subset_iff.mpr rfl⟩
      · exact ⟨shell j, (hmemA h1).mpr (Or.inr ⟨j, by omega, rfl⟩), subset_rfl⟩
  have hsd : ∀ j : Fin M, quasiEDiam (dist : ShellSpace M → _ → ℝ) (shell j) ≤
      ENNReal.ofReal ((q ^ j.val)⁻¹) := fun j ↦ quasiEDiam_le_iff.mpr fun u hu v hv ↦ by
    change ENNReal.ofReal (if u = v then 0 else _) ≤ _; split_ifs; · simp
    change u.1 = j at hu; change v.1 = j at hv
    dsimp only; rw [hu, hv, two_rpow_neg_div_eq_inv_pow, max_self]
  have hud : quasiEDiam (dist : ShellSpace M → _ → ℝ) Set.univ ≤ 1 :=
    quasiEDiam_le_iff.mpr fun u _ v _ ↦ by
      change ENNReal.ofReal (if u = v then 0 else _) ≤ _; split_ifs; · simp
      dsimp only; exact ENNReal.ofReal_le_one.mpr (max_le
        (by rw [two_rpow_neg_div_eq_inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le))
        (by rw [two_rpow_neg_div_eq_inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)))
  refine ennrealGammaAlpha_le_of_forall hA fun x _ ↦ ?_
  let H : ℕ := max (k₀ + 1) (x.1.val + 3)
  rw [ennrealCellCostAlpha_def, tsum_eq_sum (s := Finset.range H)]
  · have htl : ∀ h ∈ Finset.range H, powW α h * quasiEDiam dist (cellOf A h x) ≤
        ENNReal.ofReal ((if h ≤ k₀ then q ^ h else 0) +
          (if x.1.val + 2 ≥ h then q ^ h * (q ^ x.1.val)⁻¹ else 0)) := fun h _ ↦ by
      rw [powW, two_rpow_div_eq_pow]; by_cases h1 : h ≤ k₀
      · simp only [h1, ↓reduceIte]; rw [hA.cellOf_eq_of_mem (by simp [A, h1]) (mem_univ x)]
        exact ((mul_le_mul_right hud _).trans_eq (mul_one _)).trans (ENNReal.ofReal_le_ofReal
          (le_add_of_nonneg_right (by split_ifs <;> positivity)))
      · simp only [h1, ↓reduceIte, zero_add]; by_cases hx : x.1.val + 2 < h
        · rw [hA.cellOf_eq_of_mem ((hmemA h1).mpr (Or.inl ⟨x, hx, rfl⟩)) rfl,
            quasiEDiam_singleton (dist_self x).le, mul_zero]; exact bot_le
        · simp only [show x.1.val + 2 ≥ h by omega, ↓reduceIte]
          rw [hA.cellOf_eq_of_mem ((hmemA h1).mpr (Or.inr ⟨x.1, Nat.le_of_not_lt hx, rfl⟩)) rfl,
            ENNReal.ofReal_mul (pow_nonneg hqpos.le h)]
          exact mul_le_mul_right (hsd x.1) _
    refine (Finset.sum_le_sum htl).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by split_ifs <;> positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have h1 : (∑ h ∈ Finset.range H with h ≤ k₀, q ^ h) ≤ (q / (q - 1)) * q ^ k₀ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hh).2; omega)) fun _ _ _ ↦ by positivity).trans
        (geom_partial_sum_le hq k₀)
    have h2 : (∑ h ∈ Finset.range H with x.1.val + 2 ≥ h, q ^ h * (q ^ x.1.val)⁻¹) ≤
        (q / (q - 1)) * q ^ 2 :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hh).2; omega)) fun _ _ _ ↦ by positivity).trans_eq
        (Finset.sum_mul _ _ _).symm).trans <|
        (mul_le_mul_of_nonneg_right (geom_partial_sum_le hq (x.1.val + 2)) (by positivity)).trans_eq
          (by rw [pow_add]; field_simp [(pow_pos hqpos x.1.val).ne'])
    linarith
  · exact fun h hh ↦ by
      have hge : H ≤ h := not_lt.mp (Finset.mem_range.not.mp hh)
      rw [hA.cellOf_eq_of_mem ((hmemA (by dsimp only [H] at hge; omega)).mpr
        (Or.inl ⟨x, by dsimp only [H] at hge; omega, rfl⟩)) rfl,
        quasiEDiam_singleton (dist_self x).le, mul_zero]

private lemma shellSpace_lintegral_ge {α : ℝ} (hα : 0 < α) (M : ℕ) :
    let _ : MetricSpace (ShellSpace M) := shellMetricSpace α M
    ENNReal.ofReal ((M : ℝ) * ((1 - ((2 : ℝ) ^ (1 / α))⁻¹) * (2 * Real.log 2) ^ (1 / α))) ≤
      ∫⁻ ε in Set.Ioi (0 : ℝ),
        metricEntropyIntegrand (Set.univ : Set (ShellSpace M)) α ε := by
  let _ : MetricSpace (ShellSpace M) := shellMetricSpace α M
  set q : ℝ := (2 : ℝ) ^ (1 / α)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have hqpos : 0 < q := zero_lt_one.trans hq
  let I : Fin M → Set ℝ := fun j ↦ Set.Ioo ((q ^ (j.val + 1))⁻¹) ((q ^ j.val)⁻¹)
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint I :=
    fun i _ j _ hij ↦ by
      have hlt : ∀ {a b : Fin M}, a.val < b.val → Disjoint (I a) (I b) := fun {a b} hab ↦
        Set.disjoint_left.mpr fun x hxa hxb ↦ by
          have h1 : (q ^ (a.val + 1))⁻¹ < x := hxa.1; have h2 : x < (q ^ b.val)⁻¹ := hxb.2
          have h3 : (q ^ b.val)⁻¹ ≤ (q ^ (a.val + 1))⁻¹ :=
            inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ hq.le (Nat.succ_le_of_lt hab))
          linarith
      exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim hlt fun h ↦ (hlt h).symm
  have hI_lb : ∀ j : Fin M, ENNReal.ofReal ((1 - q⁻¹) * (2 * Real.log 2) ^ (1 / α)) ≤
      ∫⁻ ε in I j, metricEntropyIntegrand (Set.univ : Set (ShellSpace M)) α ε := fun j ↦ by
    have hprod : ENNReal.ofReal ((1 - q⁻¹) * (2 * Real.log 2) ^ (1 / α)) =
        ENNReal.ofReal (q ^ j.val * (2 * Real.log 2) ^ (1 / α)) * volume (I j) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [pow_succ]; field_simp [(pow_pos hqpos j.val).ne', hqpos.ne']
    rw [hprod, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun ε hε ↦ ?_
    have hεpos : 0 < ε := lt_trans (inv_pos.mpr (pow_pos hqpos _)) hε.1
    have hcov : ((2 ^ (2 ^ (j.val + 1)) : ℕ) : ℕ∞) ≤
        Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set (ShellSpace M)) := by
      rw [Metric.coveringNumber]; refine le_iInf fun C ↦ le_iInf fun _ ↦ le_iInf fun hC ↦ ?_
      have hsub : Set.range (fun i : Fin (2 ^ 2 ^ (j.val + 1)) ↦ (⟨j, i⟩ : ShellSpace M)) ⊆ C := by
        rintro _ ⟨i, rfl⟩; obtain ⟨y, hyC, hxy⟩ := hC (mem_univ ⟨j, i⟩)
        by_cases heq : (⟨j, i⟩ : ShellSpace M) = y
        · exact show (⟨j, i⟩ : ShellSpace M) ∈ C by rwa [heq]
        exfalso
        have hdle : dist (⟨j, i⟩ : ShellSpace M) y ≤ ε := (ENNReal.ofReal_le_ofReal_iff hεpos.le).mp
          (by simpa [ENNReal.ofReal, edist_dist] using hxy)
        have hge : (q ^ j.val)⁻¹ ≤ dist (⟨j, i⟩ : ShellSpace M) y := by
          change (q ^ j.val)⁻¹ ≤ if _ = y then 0 else max ((2 : ℝ) ^ (-(j.val : ℝ) / α)) _
          simp only [heq, ↓reduceIte, two_rpow_neg_div_eq_inv_pow]; exact le_max_left _ _
        linarith [hε.2]
      have hinj : Function.Injective (fun i : Fin (2 ^ 2 ^ (j.val +
          1)) ↦ (⟨j, i⟩ : ShellSpace M)) :=
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
      simpa [hinj.encard_range] using Set.encard_le_encard hsub
    have hlb := metricEntropyIntegrand_lower_of_two_pow_le hα hεpos hcov
    rwa [show (((2 ^ (j.val + 1) : ℕ) : ℝ) * Real.log 2) ^ (1 / α) =
        q ^ j.val * (2 * Real.log 2) ^ (1 / α) by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_assoc,
        Real.mul_rpow (pow_nonneg zero_le_two _) (by positivity),
        ← two_rpow_div_eq_pow, ← Real.rpow_natCast (2 : ℝ) j.val, ← Real.rpow_mul zero_le_two,
        mul_one_div]] at hlb
  exact (show ENNReal.ofReal ((M : ℝ) * ((1 - q⁻¹) * (2 * Real.log 2) ^ (1 / α))) =
      ∑ _j : Fin M, ENNReal.ofReal ((1 - q⁻¹) * (2 * Real.log 2) ^ (1 / α)) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]).trans_le <|
    (Finset.sum_le_sum fun j _ ↦ hI_lb j).trans <|
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm.trans_le
        (lintegral_mono_set (Set.iUnion₂_subset fun j _ _ hx ↦
          lt_trans (inv_pos.mpr (pow_pos hqpos _)) hx.1))

/-- **Multi-shell ultrametric counterexample to the reverse Dudley inequality**: for every `0 < α`
and every `C : ℝ`, there exists a finite metric space `(X, d)` whose Dudley metric-entropy
integral strictly exceeds `ENNReal.ofReal C * ennrealGammaAlpha dist α Set.univ`. -/
theorem not_lintegral_metricEntropy_le_const_mul_gammaAlpha {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X),
      ENNReal.ofReal C * ennrealGammaAlpha (dist : X → X → ℝ) α (Set.univ : Set X) <
        ∫⁻ ε in Set.Ioi (0 : ℝ), metricEntropyIntegrand (Set.univ : Set X) α ε := by
  set q : ℝ := (2 : ℝ) ^ (1 / α)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have hqpos : 0 < q := zero_lt_one.trans hq
  set c_lo : ℝ := (1 - q⁻¹) * (2 * Real.log 2) ^ (1 / α)
  have hclo : 0 < c_lo := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
    (Real.rpow_pos_of_pos (mul_pos zero_lt_two (Real.log_pos one_lt_two)) _)
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hq_le : q ≤ (2 : ℝ) ^ n :=
    hn.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ (2 : ℝ) ^ n)
  set D : ℝ := max C 0 * (2 * (q / (q - 1))) / c_lo
  obtain ⟨m, hm⟩ := exists_nat_gt (max D 1)
  have hD_lt : D < (2 : ℝ) ^ m := ((le_max_left _ _).trans_lt hm).trans_le
    (by exact_mod_cast Nat.lt_two_pow_self.le : (m : ℝ) ≤ (2 : ℝ) ^ m)
  let k₀ : ℕ := n + m + 4; let M : ℕ := 2 ^ (2 ^ k₀)
  let _ : MetricSpace (ShellSpace M) := shellMetricSpace α M
  refine ⟨ShellSpace M, inferInstance, inferInstance, ?_⟩
  have hexp : n * (k₀ + 1) + m ≤ 2 ^ k₀ :=
    (by dsimp only [k₀]; nlinarith : n * (k₀ + 1) + m ≤ k₀ * k₀).trans (sq_le_two_pow (by omega))
  have hM_gt : max C 0 * ((q / (q - 1)) * (q ^ k₀ + q ^ 2)) < (M : ℝ) * c_lo := by
    have hq_sum : q ^ k₀ + q ^ 2 ≤ 2 * q ^ (k₀ + 1) := by
      linarith [pow_le_pow_right₀ hq.le (show k₀ ≤ k₀ + 1 by omega),
        pow_le_pow_right₀ hq.le (show 2 ≤ k₀ + 1 by omega)]
    have hprod : q ^ (k₀ + 1) * (2 : ℝ) ^ m ≤ (M : ℝ) :=
      ((mul_le_mul_of_nonneg_right
        (by rw [pow_mul]; exact pow_le_pow_left₀ hqpos.le hq_le _) (by positivity)).trans_eq
        (pow_add 2 _ _).symm).trans (by simpa [M] using pow_le_pow_right₀ one_le_two hexp)
    have hb : max C 0 * ((q / (q - 1)) * (q ^ k₀ + q ^ 2)) ≤ D * c_lo * q ^ (k₀ + 1) := by
      rw [show D * c_lo = max C 0 * (2 * (q / (q - 1))) from div_mul_cancel₀ _ hclo.ne']
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq_sum (div_pos hqpos (sub_pos.mpr hq)).le) (le_max_right C 0)]
    exact hb.trans_lt <| (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hD_lt hclo)
      (pow_pos hqpos _)).trans_le (by linarith [mul_le_mul_of_nonneg_right hprod hclo.le])
  exact ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    (shellSpace_gammaAlpha_le hα (k₀ := k₀) (by omega))).trans_eq
    (ENNReal.ofReal_mul (le_max_right _ _)).symm).trans_lt
    (((ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hclo)).mpr hM_gt).trans_le
      (shellSpace_lintegral_ge hα M))

end DudleyAlpha

/-! ### 3. Coarse-Neighborhood + Local Polynomial Covering $\gamma_\alpha$-Splicing Transfer -/

section SplicingTransfer

/-- Local polynomial covering constant appearing in the multiscale splicing transfer bound. -/
noncomputable def localPolyConst (α A β : ℝ) : ℝ :=
  2 + 2 * (2 : ℝ) ^ (1 / α) *
    ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β)

lemma localPolyConst_def (α A β : ℝ) :
    localPolyConst α A β = 2 + 2 * (2 : ℝ) ^ (1 / α) *
      ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) := rfl

private lemma localPolyTerm_nonneg {α A β : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    0 ≤ (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) :=
  mul_nonneg (two_rpow_div_pos α k).le (Real.rpow_nonneg (div_nonneg hA (by positivity)) _)

private lemma localPolyTerm_summable {α A β : ℝ} (hA : 1 ≤ A) (hβ : 0 < β) :
    Summable fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 4 (β * (1 / α + 1)))
  refine (summable_nat_add_iff K₀).mp <|
    Summable.of_nonneg_of_le (fun m ↦ localPolyTerm_nonneg hApos.le _) (fun m ↦ ?_)
      ((summable_geometric_two).mul_left (A ^ (1 / β)))
  set k : ℕ := m + K₀
  have hk4 : 4 ≤ k := by
    have : 4 ≤ K₀ := by exact_mod_cast ((le_max_left _ _).trans_lt hK₀).le
    omega
  have hexp : (k : ℝ) / α + (k : ℝ) ≤ (2 : ℝ) ^ k / β := by
    rw [le_div_iff₀ hβ]
    have hk_ge : β * (1 / α + 1) ≤ (k : ℝ) :=
      ((le_max_right _ _).trans_lt hK₀).le.trans (by exact_mod_cast Nat.le_add_left K₀ m)
    exact ((show ((k : ℝ) / α + k) * β = k * (β * (1 / α + 1)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hk_ge (Nat.cast_nonneg k))).trans
      (by exact_mod_cast sq_le_two_pow hk4)
  have hdiv : ((2 ^ (2 ^ k) : ℕ) : ℝ) ^ (1 / β) = (2 : ℝ) ^ ((2 : ℝ) ^ k / β) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      mul_one_div, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ ((k : ℝ) / α) / (2 : ℝ) ^ ((2 : ℝ) ^ k / β) ≤ (1 / 2 : ℝ) ^ m := by
    refine (?_ : _ ≤ (1 / 2 : ℝ) ^ k).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right m K₀))
    rw [← Real.rpow_sub zero_lt_two, one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [Real.div_rpow hApos.le (by positivity), hdiv]
  exact (show _ = A ^ (1 / β) * ((2 : ℝ) ^ ((k : ℝ) / α) / (2 : ℝ) ^ ((2 : ℝ) ^ k / β)) by
    ring).trans_le (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hApos.le _))

theorem localPolyConst_pos {α A β : ℝ} (hA : 1 ≤ A) : 0 < localPolyConst α A β := by
  have h1 : 0 ≤ ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) :=
    tsum_nonneg (localPolyTerm_nonneg (zero_le_one.trans hA))
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _
  rw [localPolyConst_def]; positivity

/-- Explicit scale-invariant transfer constant for the coarse-neighborhood + local polynomial
covering $\gamma_\alpha$-splicing theorem (depends only on `α, C_diam, A, β`). -/
noncomputable def splicingTransferConst (α C_diam A β : ℝ) : ℝ :=
  max (localPolyConst α A β * C_diam)
    ((1 + (2 : ℝ) ^ (1 / α) + (2 : ℝ) ^ (2 / α)) * C_diam +
      3 * (2 : ℝ) ^ (2 / α) + 2 * (2 : ℝ) ^ (3 / α) * localPolyConst α A β)

lemma splicingTransferConst_def (α C_diam A β : ℝ) :
    splicingTransferConst α C_diam A β = max (localPolyConst α A β * C_diam)
      ((1 + (2 : ℝ) ^ (1 / α) + (2 : ℝ) ^ (2 / α)) * C_diam +
        3 * (2 : ℝ) ^ (2 / α) + 2 * (2 : ℝ) ^ (3 / α) * localPolyConst α A β) := rfl

theorem splicingTransferConst_pos {α C_diam A β : ℝ} (hCd : 1 ≤ C_diam) (hA : 1 ≤ A) :
    0 < splicingTransferConst α C_diam A β :=
  lt_of_lt_of_le (mul_pos (localPolyConst_pos hA) (zero_lt_one.trans_le hCd)) (le_max_left _ _)

private lemma splicing_card_bound (h : ℕ) (hh : 1 ≤ h) :
    admissibleCard h + ∑ k ∈ Finset.Icc 1 h, admissibleCard k * admissibleCard (h - k) ≤
      admissibleCard (h + 2) := by
  have hterm : ∀ k ∈ Finset.Icc 1 h,
      admissibleCard k * admissibleCard (h - k) ≤ 2 ^ (2 ^ h + 1) := fun k hk ↦ by
    have ⟨hk1, hkh⟩ := Finset.mem_Icc.mp hk
    refine ((Nat.mul_le_mul (admissibleCard_le_two_pow_two_pow _)
      (admissibleCard_le_two_pow_two_pow _)).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rcases eq_or_lt_of_le hkh with rfl | hlt; · simp
    have h1 : 2 ^ k ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (h - k) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (h - 1) + 2 ^ (h - 1) = 2 ^ h := by
      rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel hh]
    omega
  have hsum : ∑ k ∈ Finset.Icc 1 h, admissibleCard k * admissibleCard (h - k) ≤
      h * 2 ^ (2 ^ h + 1) := (Finset.sum_le_sum hterm).trans_eq (by simp)
  have h2h1 : 2 * h + 1 ≤ 2 ^ (3 * 2 ^ h) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by have := Nat.lt_two_pow_self (n := h); omega))
  have h2 : h * 2 ^ (2 ^ h + 1) = (2 * h) * 2 ^ (2 ^ h) := by rw [pow_succ]; ring
  have h1 := admissibleCard_le_two_pow_two_pow h
  exact (by linarith : _ ≤ (2 * h + 1) * 2 ^ (2 ^ h)).trans <|
    (Nat.mul_le_mul_right _ h2h1).trans_eq <| by
      rw [← pow_add, show 3 * 2 ^ h + 2 ^ h = 2 ^ (h + 2) by rw [pow_succ, pow_succ]; ring]; rfl

section SplicingSpace
variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_localPoly_partition {S : Set X} {x₀ : X} {α A β r : ℝ} (hA : 1 ≤ A)
    (hβ : 0 < β) (hr : 0 < r)
    (hpoly : ∀ ε : ℝ, 0 < ε → ε ≤ r →
      (Metric.coveringNumber (Real.toNNReal ε) (S ∩ Metric.closedBall x₀ r) : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (r / ε) ^ β)) :
    ∃ B : ℕ → Finset (Set X), IsAdmissiblePartitionSeq (S ∩ Metric.closedBall x₀ r) B ∧
      ∀ y ∈ S ∩ Metric.closedBall x₀ r,
        ennrealCellCostAlpha (dist : X → X → ℝ) α B y ≤
          ENNReal.ofReal (localPolyConst α A β * r) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let rad : ℕ → ℝ := fun k ↦ min r (r * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β))
  have hcov : ∀ k : ℕ,
      HasExternalQuasiCover (S ∩ Metric.closedBall x₀ r) dist (2 ^ (2 ^ k)) (rad k) := fun k ↦ by
    have h2pos : (0 : ℝ) < ((2 ^ (2 ^ k) : ℕ) : ℝ) := by positivity
    by_cases hge : r ≤ r * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β)
    · rw [show rad k = r from min_eq_left hge]
      exact ⟨{x₀}, by simp [Nat.one_le_two_pow], fun _ hy ↦ ⟨x₀, Finset.mem_singleton_self _, hy.2⟩⟩
    · push Not at hge
      have heq : rad k = r * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) := min_eq_right hge.le
      have hεpos : 0 < rad k := by rw [heq]; positivity
      have hbd := hpoly (rad k) hεpos (min_le_left _ _)
      have hcalc : A * (r / rad k) ^ β = ((2 ^ (2 ^ k) : ℕ) : ℝ) := by
        rw [heq, div_mul_eq_div_div, div_self hr.ne', one_div,
          Real.inv_rpow (Real.rpow_nonneg (div_nonneg hApos.le h2pos.le) _),
          ← Real.rpow_mul (div_nonneg hApos.le h2pos.le), one_div_mul_cancel hβ.ne',
          Real.rpow_one, inv_div, mul_div_cancel₀ _ hApos.ne']
      rw [hcalc, ENNReal.ofReal_natCast] at hbd
      exact (hasQuasiCover_of_coveringNumber_le hεpos.le
        (ENat.toENNReal_le.mp (by simpa using hbd))).toExternal
  obtain ⟨B, hB, hdiam⟩ :=
    (isPseudoQuasiMetric_dist (X := X)).exists_isAdmissiblePartitionSeq_of_externalCovers hcov
  refine ⟨B, hB, fun y hy ↦ ?_⟩
  rw [ennrealCellCostAlpha_def, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    hB.cellOf_zero hy]
  have hd0 : quasiEDiam (dist : X → X → ℝ) (S ∩ Metric.closedBall x₀ r) ≤
      ENNReal.ofReal (2 * r) := (quasiEDiam_mono inter_subset_right).trans <| by
    simpa [quasiClosedBall_dist_eq] using
      (isPseudoQuasiMetric_dist (X := X)).quasiEDiam_closedBall_le x₀ r
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _
  have hterm : ∀ k : ℕ, powW α (k + 1) * quasiEDiam (dist : X → X → ℝ) (cellOf B (k + 1) y) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / α) * r) * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α) *
        (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β)) := fun k ↦ by
    have hd := hdiam k y hy; rw [mul_one] at hd; refine (mul_le_mul_right hd _).trans ?_
    rw [powW, two_rpow_div_eq_pow, pow_succ', ← two_rpow_div_eq_pow,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h1 : rad k ≤ r * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) := min_le_right _ _
    have h2k : 0 < (2 : ℝ) ^ ((k : ℝ) / α) := two_rpow_div_pos α k
    exact ENNReal.ofReal_le_ofReal <| (by gcongr :
      (2 : ℝ) ^ (1 / α) * (2 : ℝ) ^ ((k : ℝ) / α) * (2 * rad k) ≤
        (2 : ℝ) ^ (1 / α) * (2 : ℝ) ^ ((k : ℝ) / α) *
          (2 * (r * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β)))).trans_eq (by ring)
  have htail : (∑' k : ℕ, powW α (k + 1) * quasiEDiam (dist : X → X → ℝ) (cellOf B (k + 1) y)) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / α) *
        (∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β)) * r) := by
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (localPolyTerm_nonneg hApos.le)
      (localPolyTerm_summable hA hβ), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by congr 1; ring)
  have hsnn : 0 ≤ ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) * (A / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (1 / β) :=
    tsum_nonneg (localPolyTerm_nonneg hApos.le)
  exact (add_le_add hd0 htail).trans_eq <| by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; rw [localPolyConst_def]; ring

private abbrev smallCell (R₀ : ℝ) (U : Set X) : Prop := Metric.ediam U ≤ ENNReal.ofReal R₀

private abbrev isFirstHit (R₀ : ℝ) (𝒜 : ℕ → Finset (Set X)) (k : ℕ) (U : Set X) : Prop :=
  1 ≤ k ∧ U ∈ 𝒜 k ∧ smallCell R₀ U ∧ ∀ P ∈ 𝒜 (k - 1), U ⊆ P → ¬ smallCell R₀ P

private noncomputable def splicedSeq (S : Set X) (R₀ : ℝ) (𝒜 : ℕ → Finset (Set X)) (π : X → X)
    (locPart : Set X → ℕ → Finset (Set X)) (n : ℕ) : Finset (Set X) :=
  let _ := Classical.propDecidable
  if n ≤ 2 then {S} else
    ((𝒜 (n - 2)).filter fun U ↦ ¬ smallCell R₀ U).image (fun U ↦ {y ∈ S | π y ∈ U}) ∪
    (Finset.Icc 1 (n - 2)).biUnion fun k ↦
      ((𝒜 k).filter (isFirstHit R₀ 𝒜 k)).biUnion fun U ↦ locPart U (n - 2 - k)

private lemma mem_splicedSeq_iff {S : Set X} {R₀ : ℝ} {𝒜 : ℕ → Finset (Set X)} {π : X → X}
    {locPart : Set X → ℕ → Finset (Set X)} {n : ℕ} (hn : ¬ n ≤ 2) {V : Set X} :
    V ∈ splicedSeq S R₀ 𝒜 π locPart n ↔
      (∃ U ∈ 𝒜 (n - 2), ¬ smallCell R₀ U ∧ {y ∈ S | π y ∈ U} = V) ∨
      ∃ k ∈ Finset.Icc 1 (n - 2), ∃ U ∈ 𝒜 k,
        isFirstHit R₀ 𝒜 k U ∧ V ∈ locPart U (n - 2 - k) := by
  simp only [splicedSeq, hn, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_biUnion, and_assoc]

private lemma splicedSeq_admissible {T S : Set X} {R₀ : ℝ} {𝒜 : ℕ → Finset (Set X)}
    (h𝒜 : IsAdmissiblePartitionSeq T 𝒜) (hTcoarse : ¬ smallCell R₀ T) {π : X → X}
    (hπT : ∀ y ∈ S, π y ∈ T) {locPart : Set X → ℕ → Finset (Set X)}
    (hloc : ∀ U, smallCell R₀ U → IsAdmissiblePartitionSeq {y ∈ S | π y ∈ U} (locPart U)) :
    IsAdmissiblePartitionSeq S (splicedSeq S R₀ 𝒜 π locPart) := by
  classical
  have hsm_mono : ∀ {x}, x ∈ T → ∀ {k₁ k₂}, k₁ ≤ k₂ →
      smallCell R₀ (cellOf 𝒜 k₁ x) → smallCell R₀ (cellOf 𝒜 k₂ x) := fun hx _ _ hle hs ↦
    (Metric.ediam_mono (h𝒜.cellOf_anti hx hle)).trans hs
  have hfh_iff : ∀ {k x}, 1 ≤ k → x ∈ T →
      (isFirstHit R₀ 𝒜 k (cellOf 𝒜 k x) ↔
        smallCell R₀ (cellOf 𝒜 k x) ∧ ¬ smallCell R₀ (cellOf 𝒜 (k - 1) x)) := fun {k x} hk hx ↦
    ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2 _ (h𝒜.cellOf_mem (k - 1) hx) (h𝒜.cellOf_anti hx (Nat.sub_le k 1))⟩,
      fun ⟨hs, hns⟩ ↦ ⟨hk, h𝒜.cellOf_mem k hx, hs, fun P hP hUP ↦ by
        rwa [← h𝒜.cellOf_eq_of_mem hP (hUP (h𝒜.mem_cellOf_self k hx))]⟩⟩
  have hsubS : ∀ {n V}, V ∈ splicedSeq S R₀ 𝒜 π locPart n → V ⊆ S := fun {n V} hV ↦ by
    by_cases hn : n ≤ 2
    · exact (Finset.mem_singleton.mp (by simpa [splicedSeq, hn] using hV)).le
    rcases (mem_splicedSeq_iff hn).mp hV with ⟨_, _, _, rfl⟩ | ⟨_, _, U, _, hfh, hVU⟩
    · exact fun _ hy ↦ hy.1
    · exact ((hloc U hfh.2.2.1).subset_self _ V hVU).trans fun _ hy ↦ hy.1
  refine ⟨fun n ↦ ?_, fun _ _ hV ↦ hsubS hV, fun n ↦ ?_, fun n ↦ ?_, fun n V hV ↦ ?_⟩
  · have h𝒞eq : splicedSeq S R₀ 𝒜 π locPart n = if n ≤ 2 then {S} else
        ((𝒜 (n - 2)).filter fun U ↦ ¬ smallCell R₀ U).image (fun U ↦ {y ∈ S | π y ∈ U}) ∪
        (Finset.Icc 1 (n - 2)).biUnion fun k ↦
          ((𝒜 k).filter (isFirstHit R₀ 𝒜 k)).biUnion fun U ↦ locPart U (n - 2 - k) := by
      unfold splicedSeq; convert rfl
    rw [h𝒞eq]; split_ifs with hn; · simpa using one_le_admissibleCard n
    have hc1 : (((𝒜 (n - 2)).filter fun U ↦ ¬ smallCell R₀ U).image
        (fun U ↦ {y ∈ S | π y ∈ U})).card ≤ admissibleCard (n - 2) :=
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (h𝒜.card_le _)
    have hc2 : ((Finset.Icc 1 (n - 2)).biUnion fun k ↦
        ((𝒜 k).filter (isFirstHit R₀ 𝒜 k)).biUnion fun U ↦ locPart U (n - 2 - k)).card ≤
        ∑ k ∈ Finset.Icc 1 (n - 2), admissibleCard k * admissibleCard (n - 2 - k) :=
      Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun k _ ↦ Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun U hU ↦
          (hloc U (Finset.mem_filter.mp hU).2.2.2.1).card_le _).trans <| by
            simpa using Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (h𝒜.card_le k))
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hc1 hc2)).trans <|
      (splicing_card_bound (n - 2) (by omega)).trans_eq (by rw [Nat.sub_add_cancel (by omega)])
  · ext y; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨V, hV, hyV⟩ ↦ hsubS hV hyV, fun hy ↦ ?_⟩
    by_cases hn : n ≤ 2; · exact ⟨S, by simp [splicedSeq, hn], hy⟩
    by_cases hsm : smallCell R₀ (cellOf 𝒜 (n - 2) (π y))
    · let p : ℕ → Prop := fun j ↦ smallCell R₀ (cellOf 𝒜 j (π y))
      let k : ℕ := Nat.find (p := p) ⟨n - 2, hsm⟩
      have hks : smallCell R₀ (cellOf 𝒜 k (π y)) := Nat.find_spec (p := p) ⟨n - 2, hsm⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        rw [show k = 0 by omega, h𝒜.cellOf_zero (hπT y hy)] at hks; exact hTcoarse hks
      have hfh := (hfh_iff hk1 (hπT y hy)).mpr ⟨hks, Nat.find_min (p := p) ⟨n - 2, hsm⟩ (by omega)⟩
      set U := cellOf 𝒜 k (π y); have hB := hloc U hks
      have hyU : y ∈ {y ∈ S | π y ∈ U} := ⟨hy, h𝒜.mem_cellOf_self k (hπT y hy)⟩
      exact ⟨cellOf (locPart U) (n - 2 - k) y, (mem_splicedSeq_iff hn).mpr (Or.inr ⟨k,
        Finset.mem_Icc.mpr ⟨hk1, Nat.find_min' (p := p) ⟨n - 2, hsm⟩ hsm⟩,
        U, hfh.2.1, hfh, hB.cellOf_mem _ hyU⟩), hB.mem_cellOf_self _ hyU⟩
    · exact ⟨{z ∈ S | π z ∈ cellOf 𝒜 (n - 2) (π y)},
        (mem_splicedSeq_iff hn).mpr (Or.inl ⟨_, h𝒜.cellOf_mem _ (hπT y hy), hsm, rfl⟩),
        ⟨hy, h𝒜.mem_cellOf_self _ (hπT y hy)⟩⟩
  · by_cases hn : n ≤ 2; · simp [splicedSeq, hn]
    intro V₁ hV₁ V₂ hV₂ hne; refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    change y ∈ V₁ at hy₁; change y ∈ V₂ at hy₂
    have himp : ∀ {V}, V ∈ splicedSeq S R₀ 𝒜 π locPart n → y ∈ V → y ∈ S ∧
        ((¬ smallCell R₀ (cellOf 𝒜 (n - 2) (π y)) ∧
            V = {z ∈ S | π z ∈ cellOf 𝒜 (n - 2) (π y)}) ∨
         (∃ k ∈ Finset.Icc 1 (n - 2), isFirstHit R₀ 𝒜 k (cellOf 𝒜 k (π y)) ∧
            V = cellOf (locPart (cellOf 𝒜 k (π y))) (n - 2 - k) y)) := fun {V} hV hyV ↦ by
      rcases (mem_splicedSeq_iff hn).mp hV with ⟨U, hUA, hUns, rfl⟩ | ⟨k, hk, U, hUA, hUfh, hVU⟩
      · have hUeq := h𝒜.cellOf_eq_of_mem hUA hyV.2
        exact ⟨hyV.1, Or.inl ⟨hUeq.symm ▸ hUns, by rw [hUeq]⟩⟩
      · have hB := hloc U hUfh.2.2.1; have hyp := hB.subset_self _ V hVU hyV
        have hUeq := h𝒜.cellOf_eq_of_mem hUA hyp.2
        exact ⟨hyp.1, Or.inr ⟨k, hk, hUeq.symm ▸ hUfh,
          by rw [hUeq, hB.cellOf_eq_of_mem hVU hyV]⟩⟩
    obtain ⟨hyS, h1⟩ := himp hV₁ hy₁; obtain ⟨_, h2⟩ := himp hV₂ hy₂
    rcases h1 with ⟨hns, h1eq⟩ | ⟨k₁, hk₁, hfh₁, h1eq⟩ <;>
      rcases h2 with ⟨hns', h2eq⟩ | ⟨k₂, hk₂, hfh₂, h2eq⟩
    · rw [h1eq, h2eq]
    · exact absurd (hsm_mono (hπT y hyS) (Finset.mem_Icc.mp hk₂).2 hfh₂.2.2.1) hns
    · exact absurd (hsm_mono (hπT y hyS) (Finset.mem_Icc.mp hk₁).2 hfh₁.2.2.1) hns'
    · have hk_eq : k₁ = k₂ := by
        by_contra hkne; rcases lt_or_gt_of_ne hkne with hlt | hgt
        · exact ((hfh_iff hfh₂.1 (hπT y hyS)).mp hfh₂).2
            (hsm_mono (hπT y hyS) (by omega) ((hfh_iff hfh₁.1 (hπT y hyS)).mp hfh₁).1)
        · exact ((hfh_iff hfh₁.1 (hπT y hyS)).mp hfh₁).2
            (hsm_mono (hπT y hyS) (by omega) ((hfh_iff hfh₂.1 (hπT y hyS)).mp hfh₂).1)
      subst hk_eq; rw [h1eq, h2eq]
  · by_cases hn2 : n ≤ 2; · exact ⟨S, by simp [splicedSeq, hn2], hsubS hV⟩
    rcases (mem_splicedSeq_iff (show ¬ n + 1 ≤ 2 by omega)).mp hV with
      ⟨U, hUA, hUns, rfl⟩ | ⟨k, hk, U, hUA, hUfh, hVU⟩
    · rw [show n + 1 - 2 = (n - 2) + 1 by omega] at hUA
      obtain ⟨P, hPA, hUP⟩ := h𝒜.nested (n - 2) U hUA
      exact ⟨{y ∈ S | π y ∈ P}, (mem_splicedSeq_iff hn2).mpr (Or.inl ⟨P, hPA,
        fun hPs ↦ hUns ((Metric.ediam_mono hUP).trans hPs), rfl⟩), fun _ hy ↦ ⟨hy.1, hUP hy.2⟩⟩
    · have hB := hloc U hUfh.2.2.1; rw [show n + 1 - 2 = (n - 2) + 1 by omega] at hk hVU
      by_cases hktop : k = (n - 2) + 1
      · subst hktop; obtain ⟨P, hPA, hUP⟩ := h𝒜.nested (n - 2) U hUA
        exact ⟨{y ∈ S | π y ∈ P}, (mem_splicedSeq_iff hn2).mpr
          (Or.inl ⟨P, hPA, hUfh.2.2.2 P (by simpa using hPA) hUP, rfl⟩),
          (hB.subset_self _ V hVU).trans fun _ hy ↦ ⟨hy.1, hUP hy.2⟩⟩
      · rw [show (n - 2) + 1 - k = (n - 2 - k) + 1 by
            have := (Finset.mem_Icc.mp hk).2; omega] at hVU
        obtain ⟨Q, hQ, hVQ⟩ := hB.nested (n - 2 - k) V hVU
        exact ⟨Q, (mem_splicedSeq_iff hn2).mpr (Or.inr ⟨k, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
          U, hUA, hUfh, hQ⟩), hVQ⟩

private lemma splicedSeq_coarse_step {T S : Set X} {α R₀ : ℝ} {𝒜 : ℕ → Finset (Set X)}
    (h𝒜 : IsAdmissiblePartitionSeq T 𝒜) {π : X → X} (hπ : ∀ y ∈ S, π y ∈ T ∧ dist y (π y) ≤ R₀)
    {locPart : Set X → ℕ → Finset (Set X)}
    (h𝒞 : IsAdmissiblePartitionSeq S (splicedSeq S R₀ 𝒜 π locPart)) {y : X} (hy : y ∈ S)
    {m : ℕ} (hm : 1 ≤ m) (hns : ¬ smallCell R₀ (cellOf 𝒜 m (π y))) :
    powW α (m + 2) * quasiEDiam (dist : X → X → ℝ)
        (cellOf (splicedSeq S R₀ 𝒜 π locPart) (m + 2) y) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α)) *
        (powW α m * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 m (π y))) := by
  have hxT := (hπ y hy).1
  have hmemC : {z ∈ S | π z ∈ cellOf 𝒜 m (π y)} ∈ splicedSeq S R₀ 𝒜 π locPart (m + 2) :=
    (mem_splicedSeq_iff (show ¬ m + 2 ≤ 2 by omega)).mpr
      (Or.inl ⟨_, by simpa using h𝒜.cellOf_mem m hxT, hns, rfl⟩)
  rw [h𝒞.cellOf_eq_of_mem hmemC ⟨hy, h𝒜.mem_cellOf_self m hxT⟩]
  have hpd : quasiEDiam (dist : X → X → ℝ) {z ∈ S | π z ∈ cellOf 𝒜 m (π y)} ≤
      ENNReal.ofReal 3 * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 m (π y)) :=
    quasiEDiam_le_iff.mpr fun u hu v hv ↦ by
      have hR := (not_le.mp hns).le
      have huR := (ENNReal.ofReal_le_ofReal (hπ u hu.1).2).trans hR
      have hvR : ENNReal.ofReal (dist (π v) v) ≤ Metric.ediam (cellOf 𝒜 m (π y)) := by
        rw [dist_comm]; exact (ENNReal.ofReal_le_ofReal (hπ v hv.1).2).trans hR
      have huv : ENNReal.ofReal (dist (π u) (π v)) ≤ Metric.ediam (cellOf 𝒜 m (π y)) := by
        rw [← edist_dist]; exact Metric.edist_le_ediam_of_mem hu.2 hv.2
      have htri : dist u v ≤ dist u (π u) + dist (π u) (π v) + dist (π v) v := by
        linarith [dist_triangle u (π u) v, dist_triangle (π u) (π v) v]
      rw [quasiEDiam_dist_eq]
      exact ((ENNReal.ofReal_le_ofReal htri).trans_eq (by
        rw [ENNReal.ofReal_add (by positivity) dist_nonneg,
          ENNReal.ofReal_add dist_nonneg dist_nonneg])).trans
        ((add_le_add (add_le_add huR huv) hvR).trans_eq (by
          rw [show ENNReal.ofReal 3 = (3 : ℝ≥0∞) by norm_num]; ring))
  refine (mul_le_mul_right hpd _).trans_eq ?_
  have h2p2 : (0 : ℝ) < (2 : ℝ) ^ (2 / α) := Real.rpow_pos_of_pos zero_lt_two _
  rw [powW, powW, show (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) / α) =
      (2 : ℝ) ^ (2 / α) * (2 : ℝ) ^ ((m : ℝ) / α) by
      rw [Nat.cast_add, Nat.cast_ofNat, add_div, Real.rpow_add zero_lt_two, mul_comm],
    ENNReal.ofReal_mul h2p2.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring

private lemma splicedSeq_cellCost_le {T S : Set X} {α R₀ C_diam A β : ℝ} (hCd : 1 ≤ C_diam)
    (hA : 1 ≤ A) {𝒜 : ℕ → Finset (Set X)} (h𝒜 : IsAdmissiblePartitionSeq T 𝒜)
    (hdiam : Metric.ediam S ≤ ENNReal.ofReal C_diam * Metric.ediam T)
    (hTcoarse : ¬ smallCell R₀ T) {π : X → X} (hπ : ∀ y ∈ S, π y ∈ T ∧ dist y (π y) ≤ R₀)
    {locPart : Set X → ℕ → Finset (Set X)}
    (hlocPart : ∀ U, smallCell R₀ U → IsAdmissiblePartitionSeq {y ∈ S | π y ∈ U} (locPart U) ∧
      ∀ y ∈ {y ∈ S | π y ∈ U}, ennrealCellCostAlpha (dist : X → X → ℝ) α (locPart U) y ≤
        ENNReal.ofReal (localPolyConst α A β * (2 * R₀))) {y : X} (hy : y ∈ S) :
    ennrealCellCostAlpha (dist : X → X → ℝ) α (splicedSeq S R₀ 𝒜 π locPart) y ≤
      ENNReal.ofReal (splicingTransferConst α C_diam A β) *
        ennrealCellCostAlpha (dist : X → X → ℝ) α 𝒜 (π y) := by
  classical
  set 𝒞 := splicedSeq S R₀ 𝒜 π locPart; set x := π y
  have hxT : x ∈ T := (hπ y hy).1; have hR₀nn : 0 ≤ R₀ := dist_nonneg.trans (hπ y hy).2
  have h𝒞_adm := splicedSeq_admissible h𝒜 hTcoarse (fun y hy ↦ (hπ y hy).1)
    fun U hU ↦ (hlocPart U hU).1
  have hloc_pos : 0 < localPolyConst α A β := localPolyConst_pos hA
  have h2p1 : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos zero_lt_two _
  have h2p2 : (0 : ℝ) < (2 : ℝ) ^ (2 / α) := Real.rpow_pos_of_pos zero_lt_two _
  have h2p3 : (0 : ℝ) < (2 : ℝ) ^ (3 / α) := Real.rpow_pos_of_pos zero_lt_two _
  have hcost012 : (∑ n ∈ Finset.range 3, powW α n * quasiEDiam dist (cellOf 𝒞 n y)) ≤
      ENNReal.ofReal ((1 + (2 : ℝ) ^ (1 / α) + (2 : ℝ) ^ (2 / α)) * C_diam) *
        ennrealCellCostAlpha (dist : X → X → ℝ) α 𝒜 x := by
    have hd0 : quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 0 x) ≤
        ennrealCellCostAlpha (dist : X → X → ℝ) α 𝒜 x := by
      simpa [ennrealCellCostAlpha_def, powW] using
        le_tsum (fun h : ℕ ↦ powW α h * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 h x)) 0
    have h012 : ∀ n ∈ Finset.range 3, quasiEDiam (dist : X → X → ℝ) (cellOf 𝒞 n y) ≤
        ENNReal.ofReal C_diam * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 0 x) := fun n hn ↦ by
      have hSmem : S ∈ 𝒞 n := by
        simp [𝒞, splicedSeq, show n ≤ 2 by have := Finset.mem_range.mp hn; omega]
      rw [h𝒞_adm.cellOf_eq_of_mem hSmem hy, h𝒜.cellOf_zero hxT,
        quasiEDiam_dist_eq, quasiEDiam_dist_eq]; exact hdiam
    refine (Finset.sum_le_sum fun n hn ↦ mul_le_mul_right (h012 n hn) _).trans ?_
    rw [← Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [powW, Nat.cast_zero, zero_div, Real.rpow_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_add zero_le_one h2p1.le, ← ENNReal.ofReal_add (by positivity) h2p2.le,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hd0 _
  let fA : ℕ → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α)) *
    (powW α h * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 h x))
  have hfA_sum : (∑' h : ℕ, fA h) =
      ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α)) * ennrealCellCostAlpha dist α 𝒜 x := by
    rw [ennrealCellCostAlpha_def, ← ENNReal.tsum_mul_left]
  have htail : (∑' j : ℕ, powW α (j + 3) * quasiEDiam dist (cellOf 𝒞 (j + 3) y)) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α) + 2 * (2 : ℝ) ^ (3 / α) * localPolyConst α A β) *
        ennrealCellCostAlpha (dist : X → X → ℝ) α 𝒜 x := by
    by_cases hever : ∃ h : ℕ, smallCell R₀ (cellOf 𝒜 h x)
    · let k : ℕ := Nat.find (p := fun h ↦ smallCell R₀ (cellOf 𝒜 h x)) hever
      have hks : smallCell R₀ (cellOf 𝒜 k x) := Nat.find_spec hever
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        rw [show k = 0 by omega, h𝒜.cellOf_zero hxT] at hks; exact hTcoarse hks
      have hprev : ¬ smallCell R₀ (cellOf 𝒜 (k - 1) x) := Nat.find_min hever (by omega)
      rw [tsum_nat_shift _ (k - 1)]
      have hc_part : (∑ m ∈ Finset.range (k - 1),
          powW α (m + 3) * quasiEDiam dist (cellOf 𝒞 (m + 3) y)) ≤
          ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α)) * ennrealCellCostAlpha dist α 𝒜 x := by
        rw [← hfA_sum, tsum_nat_shift fA 1]
        exact ((Finset.sum_le_sum fun m hm ↦ by
          simpa [fA, show m + 1 + 2 = m + 3 by omega] using
            splicedSeq_coarse_step h𝒜 hπ h𝒞_adm hy (by omega : 1 ≤ m + 1)
              (Nat.find_min hever (by have := Finset.mem_range.mp hm; omega : m + 1 < k))).trans
          (sum_le_tsum (Finset.range (k - 1)) (f := fun m ↦ fA (m + 1)))).trans le_add_self
      have hf_part : (∑' j : ℕ, powW α (j + (k - 1) + 3) *
          quasiEDiam dist (cellOf 𝒞 (j + (k - 1) + 3) y)) ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ (3 / α) * localPolyConst α A β) *
            ennrealCellCostAlpha dist α 𝒜 x := by
        set U := cellOf 𝒜 k x; have hloc := hlocPart U hks
        have hyU : y ∈ {z ∈ S | π z ∈ U} := ⟨hy, h𝒜.mem_cellOf_self k hxT⟩
        have hfh : isFirstHit R₀ 𝒜 k U := ⟨hk1, h𝒜.cellOf_mem k hxT, hks, fun P hP hUP ↦ by
          rwa [← h𝒜.cellOf_eq_of_mem hP (hUP (h𝒜.mem_cellOf_self k hxT))]⟩
        have hceq : ∀ j : ℕ, cellOf 𝒞 (j + (k - 1) + 3) y = cellOf (locPart U) j y := fun j ↦
          h𝒞_adm.cellOf_eq_of_mem ((mem_splicedSeq_iff (by omega)).mpr (Or.inr ⟨k,
            Finset.mem_Icc.mpr ⟨hk1, by omega⟩, U, hfh.2.1, hfh,
            (show j + (k - 1) + 3 - 2 - k = j by omega).symm ▸ hloc.1.cellOf_mem j hyU⟩))
            (hloc.1.mem_cellOf_self j hyU)
        have hseq : (∑' j : ℕ, powW α (j + (k - 1) + 3) *
            quasiEDiam dist (cellOf 𝒞 (j + (k - 1) + 3) y)) =
            powW α (k + 2) * ennrealCellCostAlpha dist α (locPart U) y := by
          rw [ennrealCellCostAlpha_def, ← ENNReal.tsum_mul_left]; congr 1; ext j
          rw [hceq j, powW, powW, ← mul_assoc, ← ENNReal.ofReal_mul (two_rpow_div_pos α _).le,
            ← Real.rpow_add zero_lt_two, show j + (k - 1) + 3 = k + 2 + j by omega]
          congr 3; push_cast; ring
        rw [hseq]
        have hpow3 : (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / α) =
            (2 : ℝ) ^ (3 / α) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / α) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1
          rw [Nat.cast_sub hk1, Nat.cast_one]; push_cast; ring
        have h2km : (0 : ℝ) < (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / α) := two_rpow_div_pos α _
        have hrew : powW α (k + 2) * ENNReal.ofReal (localPolyConst α A β * (2 * R₀)) =
            ENNReal.ofReal (2 * (2 : ℝ) ^ (3 / α) * localPolyConst α A β) *
              (powW α (k - 1) * ENNReal.ofReal R₀) := by
          rw [powW, powW, hpow3, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        exact ((mul_le_mul_right (hloc.2 y hyU) _).trans_eq hrew).trans <|
          (mul_le_mul_right (mul_le_mul_right
            (by rw [quasiEDiam_dist_eq]; exact (not_le.mp hprev).le) _) _).trans <|
          mul_le_mul_right (le_tsum (fun h : ℕ ↦
            powW α h * quasiEDiam (dist : X → X → ℝ) (cellOf 𝒜 h x)) (k - 1)) _
      exact (add_le_add hc_part hf_part).trans_eq <| by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · have hnever : ∀ h : ℕ, ¬ smallCell R₀ (cellOf 𝒜 h x) := fun h hs ↦ hever ⟨h, hs⟩
      have hcr : (∑' j : ℕ, powW α (j + 3) * quasiEDiam dist (cellOf 𝒞 (j + 3) y)) ≤
          ENNReal.ofReal (3 * (2 : ℝ) ^ (2 / α)) * ennrealCellCostAlpha dist α 𝒜 x := by
        rw [← hfA_sum, tsum_nat_shift fA 1]
        exact (tsum_le_tsum fun m ↦ by
          simpa [fA, show m + 1 + 2 = m + 3 by omega] using
            splicedSeq_coarse_step h𝒜 hπ h𝒞_adm hy (by omega : 1 ≤ m + 1)
              (hnever (m + 1))).trans le_add_self
      exact hcr.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (by linarith [mul_pos (mul_pos zero_lt_two h2p3) hloc_pos])) _)
  rw [ennrealCellCostAlpha_def, tsum_nat_shift _ 3]
  refine (add_le_add hcost012 htail).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal <| by
    rw [splicingTransferConst_def, ← add_assoc]; exact le_max_right _ _) _

/-- **Coarse-neighborhood + local polynomial covering $\gamma_\alpha$-splicing transfer theorem**:
if every point of `S` lies within distance `R₀` of `T`, `Metric.ediam S ≤ C_diam * Metric.ediam T`,
and `S` has local polynomial covering numbers on balls of radius `≤ max C_diam 3 * R₀`, then
`ennrealGammaAlpha dist α S ≤ ENNReal.ofReal (splicingTransferConst α C_diam A β) * γ_α(T)`,
with constant independent of `T`, `S`, and `R₀` (valid for all `α : ℝ`, in particular `α > 0`). -/
theorem ennrealGammaAlpha_le_of_near_localPolyCover {T S : Set X} {α R₀ C_diam A β : ℝ}
    (hR₀ : 0 < R₀) (hCd : 1 ≤ C_diam) (hA : 1 ≤ A) (hβ : 0 < β)
    (hnear : ∀ y ∈ S, ∃ x ∈ T, dist y x ≤ R₀)
    (hdiam : Metric.ediam S ≤ ENNReal.ofReal C_diam * Metric.ediam T)
    (hpoly : ∀ (x : X) (r ε : ℝ), 0 < r → r ≤ max C_diam 3 * R₀ → 0 < ε → ε ≤ r →
      (Metric.coveringNumber (Real.toNNReal ε) (S ∩ Metric.closedBall x r) : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (r / ε) ^ β)) :
    ennrealGammaAlpha (dist : X → X → ℝ) α S ≤
      ENNReal.ofReal (splicingTransferConst α C_diam A β) *
        ennrealGammaAlpha (dist : X → X → ℝ) α T := by
  classical
  have hCpos : 0 < splicingTransferConst α C_diam A β := splicingTransferConst_pos hCd hA
  have hloc_pos : 0 < localPolyConst α A β := localPolyConst_pos hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩; · simp
  by_cases hT0 : Metric.ediam T = 0
  · have hS0 : Metric.ediam S = 0 := le_antisymm (by simpa [hT0] using hdiam) bot_le
    refine (ennrealGammaAlpha_le_of_forall (isAdmissiblePartitionSeq_const S) fun y _ ↦ ?_).trans
      bot_le
    have hz : ∀ h, quasiEDiam (dist : X → X → ℝ) (cellOf (fun _ ↦ {S}) h y) = 0 := fun h ↦ by
      rw [quasiEDiam_dist_eq]
      exact le_antisymm ((Metric.ediam_mono
        ((isAdmissiblePartitionSeq_const S).cellOf_subset h y)).trans hS0.le) bot_le
    simp [ennrealCellCostAlpha_def, hz]
  by_cases hTtop : Metric.ediam T = ⊤
  · have hgt : ennrealGammaAlpha (dist : X → X → ℝ) α T = ⊤ := top_unique <| by
      simpa [quasiEDiam_dist_eq, hTtop] using
        quasiEDiam_le_ennrealGammaAlpha (dist : X → X → ℝ) α T
    rw [hgt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top
  set D : ℝ := (Metric.ediam T).toReal
  have hDpos : 0 < D := ENNReal.toReal_pos hT0 hTtop
  have hTeq : Metric.ediam T = ENNReal.ofReal D := (ENNReal.ofReal_toReal hTtop).symm
  by_cases hDR : D ≤ R₀
  · have hr_pos : 0 < C_diam * D := by positivity
    have hr_le : C_diam * D ≤ max C_diam 3 * R₀ :=
      mul_le_mul (le_max_left _ _) hDR hDpos.le (by positivity)
    have hSsub : S ⊆ Metric.closedBall y₀ (C_diam * D) := fun y hy ↦ by
      rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr_pos.le, ← edist_dist]
      exact (Metric.edist_le_ediam_of_mem hy hy₀).trans <|
        hdiam.trans_eq (by rw [hTeq, ENNReal.ofReal_mul (by linarith)])
    obtain ⟨B, hB, hBc⟩ := exists_localPoly_partition (X := X) (S := S) (x₀ := y₀)
      (r := C_diam * D) hA hβ hr_pos fun ε hε hεr ↦ hpoly y₀ _ ε hr_pos hr_le hε hεr
    rw [inter_eq_left.mpr hSsub] at hB hBc
    have hmul : ENNReal.ofReal (localPolyConst α A β * (C_diam * D)) =
        ENNReal.ofReal (localPolyConst α A β * C_diam) * Metric.ediam T := by
      rw [hTeq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact ((ennrealGammaAlpha_le_of_forall hB hBc).trans_eq hmul).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (by rw [splicingTransferConst_def]; exact le_max_left _ _))
        (by simpa [quasiEDiam_dist_eq] using
          quasiEDiam_le_ennrealGammaAlpha (dist : X → X → ℝ) α T))
  push Not at hDR
  conv_rhs =>
    rw [ennrealGammaAlpha_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
  refine le_iInf fun 𝒜 ↦ ?_; by_cases h𝒜 : IsAdmissiblePartitionSeq T 𝒜
  · simp only [h𝒜, iInf_pos]
    obtain ⟨x_def, _, _⟩ := hnear y₀ hy₀
    choose π hπ using (fun y : X ↦ if hy : y ∈ S then
      let ⟨x, hxT, hd⟩ := hnear y hy; ⟨x, fun _ ↦ ⟨hxT, hd⟩⟩
      else ⟨x_def, fun h ↦ (hy h).elim⟩ :
        ∀ y : X, ∃ x : X, y ∈ S → x ∈ T ∧ dist y x ≤ R₀)
    have hloc_ex : ∀ U : Set X, ∃ B : ℕ → Finset (Set X),
        (smallCell R₀ U → IsAdmissiblePartitionSeq {y ∈ S | π y ∈ U} B ∧
          ∀ y ∈ {y ∈ S | π y ∈ U}, ennrealCellCostAlpha (dist : X → X → ℝ) α B y ≤
            ENNReal.ofReal (localPolyConst α A β * (2 * R₀))) := fun U ↦ by
      by_cases hU : smallCell R₀ U
      · rcases ({y ∈ S | π y ∈ U}).eq_empty_or_nonempty with hE | ⟨y₁, hy₁⟩
        · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨hE ▸ isAdmissiblePartitionSeq_empty,
            fun _ h ↦ (hE ▸ h).elim⟩⟩
        · have hsub : {y ∈ S | π y ∈ U} ⊆ S ∩ Metric.closedBall (π y₁) (2 * R₀) :=
            fun y hy ↦ ⟨hy.1, by
              rw [Metric.mem_closedBall]
              have h2 : dist (π y) (π y₁) ≤ R₀ := (ENNReal.ofReal_le_ofReal_iff hR₀.le).mp
                (by rw [← edist_dist]; exact (Metric.edist_le_ediam_of_mem hy.2 hy₁.2).trans hU)
              linarith [dist_triangle y (π y) (π y₁), (hπ y hy.1).2]⟩
          have hr2 : 2 * R₀ ≤ max C_diam 3 * R₀ :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right C_diam 3]) hR₀.le
          obtain ⟨B₀, hB₀, hB₀c⟩ := exists_localPoly_partition (X := X) (S := S)
            (x₀ := π y₁) (r := 2 * R₀) hA hβ (by positivity)
            fun ε hε hεr ↦ hpoly _ _ ε (by positivity) hr2 hε hεr
          obtain ⟨B, hB, hBsub⟩ := hB₀.exists_restrict hsub
          exact ⟨B, fun _ ↦ ⟨hB, fun y hy ↦ (tsum_le_tsum fun j ↦
            mul_le_mul_right (quasiEDiam_mono (hBsub j y hy)) _).trans (hB₀c y (hsub hy))⟩⟩
      · exact ⟨fun _ ↦ ∅, fun h ↦ (hU h).elim⟩
    choose locPart hlocPart using hloc_ex
    have hTcoarse : ¬ smallCell R₀ T := by
      rw [smallCell, hTeq, ENNReal.ofReal_le_ofReal_iff hR₀.le]; linarith
    have h𝒞_adm := splicedSeq_admissible h𝒜 hTcoarse (fun y hy ↦ (hπ y hy).1)
      fun U hU ↦ (hlocPart U hU).1
    refine (ennrealGammaAlpha_le_of_isAdmissiblePartitionSeq h𝒞_adm).trans <| iSup₂_le fun y hy ↦
      (splicedSeq_cellCost_le hCd hA h𝒜 hdiam hTcoarse hπ hlocPart hy).trans <|
        mul_le_mul_right (le_iSup₂_of_le (π y) (hπ y hy).1 (le_rfl :
          ennrealCellCostAlpha (dist : X → X → ℝ) α 𝒜 (π y) ≤ _)) _
  · simp only [h𝒜, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top

/-- Corollary of `ennrealGammaAlpha_le_of_near_localPolyCover` for a subset `S` of the closed
thickening `Metric.cthickening R₀ T` (valid for all `α : ℝ`, in particular `α > 0`). -/
theorem ennrealGammaAlpha_le_of_cthickening_localPolyCover {T S : Set X} {α R₀ C_diam A β : ℝ}
    (hR₀ : 0 < R₀) (hCd : 1 ≤ C_diam) (hA : 1 ≤ A) (hβ : 0 < β)
    (hthick : S ⊆ Metric.cthickening R₀ T)
    (hdiam : Metric.ediam S ≤ ENNReal.ofReal C_diam * Metric.ediam T)
    (hpoly : ∀ (x : X) (r ε : ℝ), 0 < r → r ≤ max C_diam 3 * (2 * R₀) → 0 < ε → ε ≤ r →
      (Metric.coveringNumber (Real.toNNReal ε) (S ∩ Metric.closedBall x r) : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (r / ε) ^ β)) :
    ennrealGammaAlpha (dist : X → X → ℝ) α S ≤
      ENNReal.ofReal (splicingTransferConst α C_diam A β) *
        ennrealGammaAlpha (dist : X → X → ℝ) α T :=
  ennrealGammaAlpha_le_of_near_localPolyCover (by positivity : 0 < 2 * R₀) hCd hA hβ
    (fun _ hy ↦ by
      obtain ⟨x, hxT, hd⟩ := Set.mem_iUnion₂.mp
        (Metric.cthickening_subset_iUnion_closedBall_of_lt T (by positivity : 0 < 2 * R₀)
          (by linarith) (hthick hy))
      exact ⟨x, hxT, Metric.mem_closedBall.mp hd⟩) hdiam hpoly

end SplicingSpace
end SplicingTransfer

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact calculation on `Fin 2` with the discrete `0`/`1` metric: `ennrealGammaAlpha = 1`. -/
theorem ennrealGammaAlpha_univ_fin2_discrete (α : ℝ) :
    ennrealGammaAlpha (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) α
      (Set.univ : Set (Fin 2)) = 1 := by
  have hdiam : quasiEDiam (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) Set.univ = 1 :=
    le_antisymm (quasiEDiam_le_iff.mpr fun x _ y _ ↦ by by_cases hxy : x = y <;> simp [hxy]) <| by
      simpa using ofReal_le_quasiEDiam (d := fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
        (A := Set.univ) (mem_univ (0 : Fin 2)) (mem_univ 1)
  refine le_antisymm ?_
    (hdiam ▸ quasiEDiam_le_ennrealGammaAlpha
      (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) α _)
  obtain ⟨A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail_of_le
    (Set.toFinite (Set.univ : Set (Fin 2))) (h₀ := 1) (by rw [admissibleCard_succ]; simp)
  refine ennrealGammaAlpha_le_of_forall hA fun x _ ↦ ?_
  rw [ennrealCellCostAlpha_def, tsum_eq_single 0]
  · simp [hA.cellOf_zero (mem_univ x), hdiam]
  · exact fun h hh ↦ by
      rw [htail h (Nat.one_le_iff_ne_zero.mpr hh) x (mem_univ x),
        quasiEDiam_singleton (by simp), mul_zero]

/-- Exact real-valued calculation on `Fin 2` with the discrete `0`/`1` metric: `gammaAlpha = 1`. -/
theorem gammaAlpha_univ_fin2_discrete (α : ℝ) :
    gammaAlpha (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) α
      (Set.univ : Set (Fin 2)) = 1 := by
  simp [gammaAlpha_def, ennrealGammaAlpha_univ_fin2_discrete]

end Witnesses

end ProbabilityTheory
