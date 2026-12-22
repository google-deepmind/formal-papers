module

public import PaperLib.Analysis.Sobolev.LocalField.FrechetSpace
public import PaperLib.Analysis.HarmonicAnalysis.LocalField.RiemannLebesgue

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Continuous Embeddings and Hölder Regularity for Local Field Sobolev Spaces

This module establishes sharp integrability of negative bracket powers
$\langle \xi \rangle_K^{-s}$ ($s > n$), weighted Fourier $L^1$ estimates, the continuous Sobolev
embedding $\mathcal{H}_\ell(K^n) \hookrightarrow C_0(K^n, \mathbb{C})$ for $\ell \ge n + 1$,
arbitrary-order global Hölder continuity on $\mathcal{H}_\ell(K^n)$ ($\ell > n + 2\beta$) and on
the smooth Fréchet space $\mathcal{H}_\infty(K^n)$, the real Fréchet subspace
$\mathcal{H}_\infty^{\mathbb{R}}(K^n)$, and a concrete non-vacuity witness on $\mathbb{Q}_2^2$.
All declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.sobolevEmbedConst`, `LocalFieldAnalysis.sobolevEmbedConst_def`,
  `LocalFieldAnalysis.sobolevEmbedConst_sq`, `LocalFieldAnalysis.sobolevEmbedConst_pos`:
  Sobolev embedding constant $C_{n, s}$ for $s > n$.
* `LocalFieldAnalysis.integrable_localVecBracket_rpow_of_lt`,
  `LocalFieldAnalysis.integral_localVecBracket_rpow`,
  `LocalFieldAnalysis.integrable_localVecBracket_rpow_iff`: sharp integrability criterion $s > n$
  and closed-form integral of $\langle \xi \rangle_K^{-s}$ over $K^n$.
* `LocalFieldAnalysis.LocalVecSobolevSpace.sobolev_fourier_weighted_L1`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.integrable_fourierLp`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.integral_norm_fourierLp_le`: weighted and unweighted
  Fourier $L^1$ bounds via Cauchy--Schwarz.
* `LocalFieldAnalysis.LocalVecSobolevSpace.toC0`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toC0_def`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toC0_apply`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.norm_toC0_le`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.toC0_ae_eq_toL2`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.eq_toC0_of_continuous_of_ae_eq`,
  `LocalFieldAnalysis.LocalVecSobolevSpace.norm_toC0_sub_apply_le`: continuous $C_0$-embedding
  and global $\beta$-Hölder estimate on $\mathcal{H}_\ell(K^n)$.
* `LocalFieldAnalysis.LocalVecSmoothSobolev.toC0`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toC0_def`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toC0_eq_toSobolev_toC0`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toC0_apply`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.norm_toC0_le`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.toC0_ae_eq_toL2`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.eq_toC0_of_continuous_of_ae_eq`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.norm_toC0_sub_apply_le`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.integrable_fourierLp`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.integrable_bracket_rpow_mul_fourierLp`:
  $C_0$-embedding, arbitrary-order global Hölder continuity, and weighted Fourier $L^1$
  integrability on $\mathcal{H}_\infty(K^n)$.
* `LocalFieldAnalysis.LocalVecSmoothSobolev.localVecSmoothSobolevReal`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.localVecSmoothSobolevReal_def`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.mem_localVecSmoothSobolevReal_iff`,
  `LocalFieldAnalysis.LocalVecSmoothSobolev.mem_localVecSmoothSobolevReal_iff_ae`: real-valued
  Fréchet subspace $\mathcal{H}_\infty^{\mathbb{R}}(K^n)$.
* `LocalFieldAnalysis.localVecSobolev_padic_two_witness`: concrete non-vacuity witness on
  $\mathbb{Q}_2^2$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace NNRat NNReal Pointwise
  ZeroAtInfty

/-! ### Bracket Integrability and Sobolev Embedding Constants -/

section BracketIntegrability

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- Sobolev embedding constant
$C_{n, s} = \sqrt{1 + \frac{1 - q^{-n}}{q^{s - n} - 1}}$ for $s > n$. -/
noncomputable def sobolevEmbedConst (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt
    (1 + (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1))

/-- Defining formula for `sobolevEmbedConst`. -/
theorem sobolevEmbedConst_def (n : ℕ) (s : ℝ) :
    sobolevEmbedConst K n s = Real.sqrt
      (1 + (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1)) := by
  rfl

private lemma residueCard_gt_one_real : (1 : ℝ) < Nat.card 𝓀[K] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

/-- Square of the Sobolev embedding constant `sobolevEmbedConst K n s` for $s > n$. -/
theorem sobolevEmbedConst_sq {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    sobolevEmbedConst K n s ^ 2 =
      1 + (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  have hnum : 0 ≤ 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hden : 0 < (Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1 := by
    rw [sub_pos]
    exact Real.one_lt_rpow hq1 (sub_pos.mpr hs)
  exact Real.sq_sqrt (by positivity)

/-- Positivity of `sobolevEmbedConst K n s` for $s > n$. -/
theorem sobolevEmbedConst_pos {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    0 < sobolevEmbedConst K n s := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  have hnum : 0 ≤ 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hden : 0 < (Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1 := by
    rw [sub_pos]
    exact Real.one_lt_rpow hq1 (sub_pos.mpr hs)
  exact Real.sqrt_pos.mpr (by positivity)

private lemma localVecBracket_eq_of_mem_sphere {n k : ℕ} {ξ : Fin n → K}
    (hξ : ξ ∈ localVecSphere K n (-(k + 1 : ℤ))) :
    localVecBracket K ξ = (Nat.card 𝓀[K] : ℝ) ^ (k + 1) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  have hnorm : (localVecNorm K ξ : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (k + 1) := by
    have hq := mem_localVecSphere_iff.mp hξ
    rw [neg_neg, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at hq
    exact_mod_cast hq
  rw [localVecBracket_def, hnorm, max_eq_right]
  exact one_le_pow₀ hq1.le

private lemma lintegral_localVecBracket_rpow_eq {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (s : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) =
      1 + (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
        ∑' k : ℕ, (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1) := by
  let S : ℕ → Set (Fin n → K) := fun
    | 0 => integerBox K (Fin n)
    | k + 1 => localVecSphere K n (-(k + 1 : ℤ))
  have hS_meas (m : ℕ) : MeasurableSet (S m) := by
    cases m with
    | zero => exact isOpen_integerBox.measurableSet
    | succ k => exact measurableSet_localVecSphere n _
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · exact (hab rfl).elim
    · refine disjoint_left.mpr fun ξ hξa hξb ↦ ?_
      have hle : localVecNorm K ξ ≤ 1 := mem_integerBox_iff_localVecNorm_le_one.mp hξa
      have h := mem_localVecSphere_iff.mp hξb
      rw [neg_neg, show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at h
      have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
      have h1 : (Nat.card 𝓀[K] : ℝ) ^ (b + 1) ≤ 1 := by
        exact_mod_cast h.symm.trans_le hle
      exact not_lt_of_ge h1 (one_lt_pow₀ hq1 (Nat.succ_ne_zero b))
    · refine disjoint_right.mpr fun ξ hξb hξa ↦ ?_
      have hle : localVecNorm K ξ ≤ 1 := mem_integerBox_iff_localVecNorm_le_one.mp hξb
      have h := mem_localVecSphere_iff.mp hξa
      rw [neg_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at h
      have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
      have h1 : (Nat.card 𝓀[K] : ℝ) ^ (a + 1) ≤ 1 := by
        exact_mod_cast h.symm.trans_le hle
      exact not_lt_of_ge h1 (one_lt_pow₀ hq1 (Nat.succ_ne_zero a))
    · exact pairwiseDisjoint_localVecSphere n (by omega)
  have hS_univ : (⋃ m : ℕ, S m) = Set.univ := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hξ : ξ ∈ integerBox K (Fin n)
    · exact ⟨0, hξ⟩
    · have hne0 : ξ ≠ 0 := fun h0 ↦ hξ (h0 ▸ mem_integerBox.mpr fun _ ↦ zero_mem _)
      have hx_compl : ξ ∈ ({0} : Set (Fin n → K))ᶜ := hne0
      rw [compl_singleton_zero_eq_iUnion_localVecSphere, mem_iUnion] at hx_compl
      obtain ⟨r, hr⟩ := hx_compl
      have hr_neg : r < 0 := by
        by_contra hge
        push Not at hge
        have hle1 : localVecNorm K ξ ≤ 1 := by
          rw [mem_localVecSphere_iff.mp hr]
          exact zpow_le_one_of_nonpos₀
            (by exact_mod_cast Nat.one_le_cast.mpr Nat.card_pos) (by omega)
        exact hξ (mem_integerBox_iff_localVecNorm_le_one.mpr hle1)
      refine ⟨(-r).toNat, ?_⟩
      have hk : (-r).toNat = ((-r - 1).toNat) + 1 := by omega
      rw [hk]
      change ξ ∈ localVecSphere K n (-(((-r - 1).toNat + 1 : ℕ) : ℤ))
      rwa [show -((((-r - 1).toNat + 1 : ℕ) : ℤ)) = r by omega]
  have h0 :
      ∫⁻ ξ in S 0, ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) = 1 := by
    have hconst :
        Set.EqOn (fun ξ ↦ ENNReal.ofReal (localVecBracket K ξ ^ (-s))) (fun _ ↦ 1) (S 0) :=
      fun ξ hξ ↦ by
        dsimp only
        rw [localVecBracket_eq_one_iff_mem_integerBox.mpr hξ, Real.one_rpow, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun (hS_meas 0) hconst, setLIntegral_one, localVecHaar_integerBox]
  have hsucc (k : ℕ) :
      ∫⁻ ξ in S (k + 1), ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) =
        (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
          (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1) := by
    have hconst : Set.EqOn (fun ξ ↦ ENNReal.ofReal (localVecBracket K ξ ^ (-s)))
        (fun _ ↦ ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (k + 1)) ^ (-s))) (S (k + 1)) :=
      fun ξ hξ ↦ by
        dsimp only
        rw [localVecBracket_eq_of_mem_sphere hξ]
    rw [setLIntegral_congr_fun (hS_meas (k + 1)) hconst, setLIntegral_const]
    change ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (k + 1)) ^ (-s)) *
        localVecHaar K n (localVecSphere K n (-(k + 1 : ℤ))) = _
    rw [localVecHaar_localVecSphere, mul_neg, neg_neg]
    have hpow : (Nat.card 𝓀[K] : ℝ≥0∞) ^ ((n : ℤ) * ((k : ℤ) + 1)) =
        ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n * (k + 1))) := by
      rw [show (n : ℤ) * ((k : ℤ) + 1) = ((n * (k + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    rw [hpow, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2
    have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos
    rw [← Real.rpow_natCast (Nat.card 𝓀[K] : ℝ) (k + 1),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (Nat.card 𝓀[K] : ℝ) (n * (k + 1)),
      ← Real.rpow_add hq_pos,
      ← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ (n - s)) (k + 1),
      ← Real.rpow_mul hq_pos.le]
    congr 1
    push_cast
    ring
  calc
    ∫⁻ ξ, ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n)
      = ∫⁻ ξ in ⋃ m : ℕ, S m,
          ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) := by
          rw [hS_univ, setLIntegral_univ]
    _ = ∑' m : ℕ,
          ∫⁻ ξ in S m, ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) :=
          lintegral_iUnion hS_meas hS_disj _
    _ = (∫⁻ ξ in S 0, ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n)) +
          ∑' k : ℕ, ∫⁻ ξ in S (k + 1),
            ENNReal.ofReal (localVecBracket K ξ ^ (-s)) ∂(localVecHaar K n) :=
          tsum_eq_zero_add' CompleteLattice.summable
    _ = 1 + (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))) *
          ∑' k : ℕ, (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1) := by
          rw [h0]
          simp_rw [hsucc]
          rw [ENNReal.tsum_mul_left]

/-- Exact integrability of negative bracket powers: $\xi \mapsto \langle \xi \rangle_{K^n}^{-s}$
is integrable when $s > n$. -/
theorem integrable_localVecBracket_rpow_of_lt {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {s : ℝ} (hs : (n : ℝ) < s) :
    Integrable (fun ξ ↦ localVecBracket K ξ ^ (-s)) (localVecHaar K n) := by
  have hcont : Continuous (fun ξ : Fin n → K ↦ localVecBracket K ξ ^ (-s)) :=
    (continuous_localVecBracket K n).rpow_const fun ξ ↦ Or.inl (localVecBracket_pos ξ).ne'
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have heq : (fun ξ : Fin n → K ↦ ENNReal.ofReal ‖localVecBracket K ξ ^ (-s)‖) =
      fun ξ ↦ ENNReal.ofReal (localVecBracket K ξ ^ (-s)) := by
    ext ξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (localVecBracket_pos ξ).le _)]
  rw [heq, lintegral_localVecBracket_rpow_eq]
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  let r : ℝ≥0∞ := ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))
  have hr1 : r < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (sub_neg.mpr hs)
  have hsum_lt : ∑' k : ℕ, r ^ (k + 1) < ∞ := by
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (hr1.trans ENNReal.one_lt_top)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr1))
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top) hsum_lt⟩

/-- Closed-form evaluation of $\int_{K^n} \langle \xi \rangle_{K^n}^{-s}\,d\mu_{K^n}(\xi)$ for
$s > n$. -/
theorem integral_localVecBracket_rpow {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {s : ℝ} (hs : (n : ℝ) < s) :
    ∫ ξ, localVecBracket K ξ ^ (-s) ∂(localVecHaar K n) =
      1 + (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  have hpos : ∀ ξ : Fin n → K, 0 ≤ localVecBracket K ξ ^ (-s) := fun ξ ↦
    Real.rpow_nonneg (localVecBracket_pos ξ).le _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
    ((integrable_localVecBracket_rpow_of_lt hs).1), lintegral_localVecBracket_rpow_eq]
  let r : ℝ≥0∞ := ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))
  have hsum : ∑' k : ℕ, r ^ (k + 1) = r * (1 - r)⁻¹ := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show (∑' k : ℕ, (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1)) =
      r * (1 - r)⁻¹ from hsum]
  have hr_lt1 : (Nat.card 𝓀[K] : ℝ) ^ (n - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (sub_neg.mpr hs)
  have hr_pos : 0 < (Nat.card 𝓀[K] : ℝ) ^ (n - s) := Real.rpow_pos_of_pos (by positivity) _
  have hsub_inv : (1 - r)⁻¹ = ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ) ^ (n - s))⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt1)]
  have hnum : 0 ≤ 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hpre : 1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) =
      ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) := by
    have hz : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) =
        ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) := by
      rw [ENNReal.zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_inv_of_pos (pow_pos (by positivity) _)]
    rw [hz, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  have hden_inv : 0 ≤ (1 - (Nat.card 𝓀[K] : ℝ) ^ (n - s))⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hr_lt1).le
  rw [hsub_inv, hpre, ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul hnum,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.toReal_ofReal
      (add_nonneg zero_le_one (mul_nonneg hnum (mul_nonneg hr_pos.le hden_inv)))]
  have hinv_alg : (Nat.card 𝓀[K] : ℝ) ^ (n - s) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (n - s))⁻¹ =
      ((Nat.card 𝓀[K] : ℝ) ^ (s - n) - 1)⁻¹ := by
    have hneg : (Nat.card 𝓀[K] : ℝ) ^ (n - s) = ((Nat.card 𝓀[K] : ℝ) ^ (s - n))⁻¹ := by
      rw [← Real.rpow_neg (by positivity), neg_sub]
    have hgt1 : 1 < (Nat.card 𝓀[K] : ℝ) ^ (s - n) := Real.one_lt_rpow hq1 (sub_pos.mpr hs)
    rw [hneg]
    field_simp [(by linarith : (Nat.card 𝓀[K] : ℝ) ^ (s - n) ≠ 0)]
  rw [hinv_alg, div_eq_mul_inv]

/-- Sharp integrability equivalence for $n \ge 1$:
$\xi \mapsto \langle \xi \rangle_{K^n}^{-s}$ belongs to $L^1(K^n)$ iff $s > n$. -/
theorem integrable_localVecBracket_rpow_iff {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (s : ℝ) :
    Integrable (fun ξ ↦ localVecBracket K ξ ^ (-s)) (localVecHaar K n) ↔ (n : ℝ) < s := by
  refine ⟨fun hint ↦ ?_, integrable_localVecBracket_rpow_of_lt⟩
  by_contra hle
  push Not at hle
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfin
  have heq : (fun ξ : Fin n → K ↦ ENNReal.ofReal ‖localVecBracket K ξ ^ (-s)‖) =
      fun ξ ↦ ENNReal.ofReal (localVecBracket K ξ ^ (-s)) := by
    ext ξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (localVecBracket_pos ξ).le _)]
  rw [heq, lintegral_localVecBracket_rpow_eq] at hfin
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := residueCard_gt_one_real
  have hge1 : 1 ≤ (Nat.card 𝓀[K] : ℝ) ^ (n - s) :=
    Real.one_le_rpow hq1.le (sub_nonneg.mpr hle)
  have hsum_top :
      ∑' k : ℕ, (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1) = ∞ := by
    have hge_one (k : ℕ) : (1 : ℝ≥0∞) ≤
        (ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ (n - s))) ^ (k + 1) :=
      one_le_pow₀ (ENNReal.one_le_ofReal.mpr hge1)
    exact eq_top_iff.mpr ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
      (tsum_le_tsum hge_one))
  have hpref0 : 1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ)) ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le, not_le, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_lt_one]
    exact_mod_cast one_lt_pow₀ hq1 (by omega)
  rw [hsum_top, ENNReal.mul_top hpref0, _root_.add_top] at hfin
  exact hfin.ne rfl

end BracketIntegrability

/-! ### Continuous $C_0$ and Global Hölder Embeddings on $\mathcal{H}_\ell(K^n)$ -/

namespace LocalVecSobolevSpace

section EmbeddingAndHolder

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n ℓ : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
  {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}

/-- Weighted Fourier $L^1$ control on $\mathcal{H}_\ell(K^n)$: if $\ell - 2t > n$, then
$\xi \mapsto \langle \xi \rangle_K^t \|\widehat{u}(\xi)\|$ is integrable with
$\int_{K^n} \langle \xi \rangle_K^t \|\widehat{u}(\xi)\|\,d\xi \le C_{n, \ell - 2t} \|u\|_\ell$.
-/
theorem sobolev_fourier_weighted_L1 (u : LocalVecSobolevSpace K n χ hχ ℓ) {t : ℝ}
    (ht : (n : ℝ) < (ℓ : ℝ) - 2 * t) :
    Integrable (fun ξ ↦ (localVecBracket K ξ ^ t) *
      ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖) (localVecHaar K n) ∧
    ∫ ξ, (localVecBracket K ξ ^ t) *
      ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ∂(localVecHaar K n) ≤
        sobolevEmbedConst K n ((ℓ : ℝ) - 2 * t) * ‖u‖ := by
  let μ := localVecHaar K n
  let g : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
  let f₁ : (Fin n → K) → ℝ := fun ξ ↦ (localVecBracket K ξ ^ ((ℓ : ℝ) / 2)) * ‖g ξ‖
  let f₂ : (Fin n → K) → ℝ := fun ξ ↦ localVecBracket K ξ ^ (t - (ℓ : ℝ) / 2)
  have hf₁_mem : MemLp f₁ 2 μ := by
    have hsm : AEStronglyMeasurable f₁ μ :=
      ((continuous_localVecBracket K n).rpow_const
        fun ξ ↦ Or.inl (localVecBracket_pos ξ).ne').aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _).norm
    rw [memLp_two_iff_integrable_sq_norm hsm]
    have heq : (fun ξ ↦ ‖f₁ ξ‖ ^ 2) = fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 := by
      ext ξ
      dsimp only [f₁]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (localVecBracket_pos ξ).le _)
        (norm_nonneg _)), mul_pow,
        ← Real.rpow_natCast (localVecBracket K ξ ^ ((ℓ : ℝ) / 2)),
        ← Real.rpow_mul (localVecBracket_pos ξ).le]
      simp [Real.rpow_natCast]
    rw [heq]
    exact (mem_localVecSobolevSubmodule_iff_integrable hχ).mp
      ((mem_localVecSobolevSubmodule_iff hχ).mpr u.mem_sobolev)
  have hf₂_mem : MemLp f₂ 2 μ := by
    have hsm : AEStronglyMeasurable f₂ μ :=
      ((continuous_localVecBracket K n).rpow_const
        fun ξ ↦ Or.inl (localVecBracket_pos ξ).ne').aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    have heq :
        (fun ξ ↦ ‖f₂ ξ‖ ^ 2) = fun ξ ↦ localVecBracket K ξ ^ (-((ℓ : ℝ) - 2 * t)) := by
      ext ξ
      dsimp only [f₂]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (localVecBracket_pos ξ).le _),
        ← Real.rpow_natCast (localVecBracket K ξ ^ (t - (ℓ : ℝ) / 2)),
        ← Real.rpow_mul (localVecBracket_pos ξ).le]
      congr 1
      push_cast
      ring
    rw [heq]
    exact integrable_localVecBracket_rpow_of_lt ht
  have hprod : (fun ξ ↦ (localVecBracket K ξ ^ t) * ‖g ξ‖) = fun ξ ↦ f₁ ξ * f₂ ξ := by
    ext ξ
    dsimp only [f₁, f₂]
    rw [mul_assoc, mul_comm ‖g ξ‖ _, ← mul_assoc, ← Real.rpow_add (localVecBracket_pos ξ)]
    congr 2
    ring
  have hf₁_norm : ‖hf₁_mem.toLp f₁‖ = ‖u‖ := by
    have hsq : ‖hf₁_mem.toLp f₁‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (hf₁_mem.toLp f₁), L2.inner_def,
        localVecSobolevSpace_norm_sq_eq_integral]
      have hae : (fun ξ ↦ inner ℝ ((hf₁_mem.toLp f₁) ξ) ((hf₁_mem.toLp f₁) ξ)) =ᵐ[μ]
          fun ξ ↦ (localVecBracket K ξ ^ ℓ) * ‖g ξ‖ ^ 2 :=
        hf₁_mem.coeFn_toLp.mono fun ξ hξ ↦ by
          dsimp only [f₁] at hξ ⊢
          rw [hξ, RCLike.inner_apply', conj_trivial, ← sq, mul_pow,
            ← Real.rpow_natCast (localVecBracket K ξ ^ ((ℓ : ℝ) / 2)),
            ← Real.rpow_mul (localVecBracket_pos ξ).le]
          simp [Real.rpow_natCast]
      rw [integral_congr_ae hae]
      rfl
    nlinarith [norm_nonneg (hf₁_mem.toLp f₁), norm_nonneg u]
  have hf₂_norm : ‖hf₂_mem.toLp f₂‖ = sobolevEmbedConst K n ((ℓ : ℝ) - 2 * t) := by
    have hsq : ‖hf₂_mem.toLp f₂‖ ^ 2 = sobolevEmbedConst K n ((ℓ : ℝ) - 2 * t) ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (hf₂_mem.toLp f₂), L2.inner_def,
        sobolevEmbedConst_sq ht, ← integral_localVecBracket_rpow (K := K) ht]
      have hae : (fun ξ ↦ inner ℝ ((hf₂_mem.toLp f₂) ξ) ((hf₂_mem.toLp f₂) ξ)) =ᵐ[μ]
          fun ξ ↦ localVecBracket K ξ ^ (-((ℓ : ℝ) - 2 * t)) :=
        hf₂_mem.coeFn_toLp.mono fun ξ hξ ↦ by
          dsimp only [f₂] at hξ ⊢
          rw [hξ, RCLike.inner_apply', conj_trivial, ← sq,
            ← Real.rpow_natCast (localVecBracket K ξ ^ (t - (ℓ : ℝ) / 2)),
            ← Real.rpow_mul (localVecBracket_pos ξ).le]
          congr 1
          push_cast
          ring
      rw [integral_congr_ae hae]
      rfl
    nlinarith [norm_nonneg (hf₂_mem.toLp f₂), (sobolevEmbedConst_pos (K := K) ht).le]
  have hint : Integrable (fun ξ ↦ f₁ ξ * f₂ ξ) μ := hf₁_mem.integrable_mul hf₂_mem
  have hle : ∫ ξ, f₁ ξ * f₂ ξ ∂μ ≤ ‖hf₂_mem.toLp f₂‖ * ‖hf₁_mem.toLp f₁‖ := by
    have hae : (fun ξ ↦ f₁ ξ * f₂ ξ) =ᵐ[μ]
        fun ξ ↦ inner ℝ ((hf₁_mem.toLp f₁) ξ) ((hf₂_mem.toLp f₂) ξ) :=
      (hf₁_mem.coeFn_toLp.and hf₂_mem.coeFn_toLp).mono fun ξ ⟨h1, h2⟩ ↦ by
        dsimp only
        rw [h1, h2, RCLike.inner_apply', conj_trivial, mul_comm]
    rw [integral_congr_ae hae, ← L2.inner_def, real_inner_comm]
    exact real_inner_le_norm (hf₂_mem.toLp f₂) (hf₁_mem.toLp f₁)
  rw [← hprod] at hint hle
  rw [hf₁_norm, hf₂_norm] at hle
  exact ⟨hint, hle⟩

/-- Supercritical Fourier $L^1$-control: if $\ell \ge n + 1$, then $\widehat{u} \in L^1(K^n)$.
-/
theorem integrable_fourierLp (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    Integrable (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) (localVecHaar K n) := by
  have hlt : (n : ℝ) < (ℓ : ℝ) - 2 * 0 := by
    have : (n : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  obtain ⟨hint, _⟩ := u.sobolev_fourier_weighted_L1 hlt
  have heq : (fun ξ ↦ ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖) =
      fun ξ ↦ (localVecBracket K ξ ^ (0 : ℝ)) *
        ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ := by
    ext ξ
    simp
  exact (integrable_norm_iff (Lp.aestronglyMeasurable _)).mp (heq ▸ hint)

/-- Explicit Fourier $L^1$ norm bound for $\ell \ge n + 1$:
$\|\widehat{u}\|_{L^1} \le C_{n, \ell} \|u\|_\ell$. -/
theorem integral_norm_fourierLp_le (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    ∫ ξ, ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖ ∂(localVecHaar K n) ≤
      sobolevEmbedConst K n ℓ * ‖u‖ := by
  have hlt : (n : ℝ) < (ℓ : ℝ) - 2 * 0 := by
    have : (n : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  obtain ⟨_, hle⟩ := u.sobolev_fourier_weighted_L1 hlt
  simpa using hle

/-- Continuous linear embedding $\mathcal{H}_\ell(K^n) \to C_0(K^n, \mathbb{C})$ for
$\ell \ge n + 1$, given by $\widetilde{u} = \mathcal{F}_\chi^{-1}\widehat{u}$. -/
noncomputable def toC0 (hℓ : n + 1 ≤ ℓ) :
    LocalVecSobolevSpace K n χ hχ ℓ →L[ℂ] C₀(Fin n → K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ localVecFourierInvZeroAtInfty K n χ hχ (u.integrable_fourierLp hℓ)
      map_add' := fun u v ↦ by
        ext x
        simp only [FunLike.coe_add, Pi.add_apply, localVecFourierInvZeroAtInfty_apply,
          localVecFourierInv_apply]
        have hae : (fun ξ ↦ (localVecFourierLp K n χ hχ (u + v).toL2 : (Fin n → K) → ℂ) ξ *
            χ (-(dotBilin K n ξ x))) =ᵐ[localVecHaar K n]
            fun ξ ↦ (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ *
              χ (-(dotBilin K n ξ x)) +
            (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) ξ *
              χ (-(dotBilin K n ξ x)) := by
          have hadd := Lp.coeFn_add (localVecFourierLp K n χ hχ u.toL2)
            (localVecFourierLp K n χ hχ v.toL2)
          rw [toL2_add, map_add]
          filter_upwards [hadd] with ξ hξ
          rw [hξ, Pi.add_apply, add_mul]
        have hi (w : LocalVecSobolevSpace K n χ hχ ℓ) :
            Integrable (fun ξ ↦ (localVecFourierLp K n χ hχ w.toL2 : (Fin n → K) → ℂ) ξ *
              χ (-(dotBilin K n ξ x))) (localVecHaar K n) := by
          have hcont : Continuous (fun ξ : Fin n → K ↦ χ (-(dotBilin K n ξ x))) := by
            refine hχ.continuous.comp ?_
            simp_rw [dotBilin_apply]
            fun_prop
          exact (w.integrable_fourierLp hℓ).norm.mono
            ((Lp.aestronglyMeasurable _).mul hcont.aestronglyMeasurable)
            (Eventually.of_forall fun ξ ↦ by
              rw [norm_mul, hχ.norm_apply_eq_one, mul_one, norm_norm])
        rw [integral_congr_ae hae, integral_add (hi u) (hi v)]
      map_smul' := fun c u ↦ by
        ext x
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          localVecFourierInvZeroAtInfty_apply, localVecFourierInv_apply]
        have hae : (fun ξ ↦ (localVecFourierLp K n χ hχ (c • u).toL2 : (Fin n → K) → ℂ) ξ *
            χ (-(dotBilin K n ξ x))) =ᵐ[localVecHaar K n]
            fun ξ ↦ c * ((localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ *
              χ (-(dotBilin K n ξ x))) := by
          have hsm := Lp.coeFn_smul c (localVecFourierLp K n χ hχ u.toL2)
          rw [toL2_smul, map_smul]
          filter_upwards [hsm] with ξ hξ
          rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul] }
    (sobolevEmbedConst K n ℓ)
    fun u ↦ (norm_localVecFourierInvZeroAtInfty_le hχ (u.integrable_fourierLp hℓ)).trans
      (u.integral_norm_fourierLp_le hℓ)

/-- Defining formula for `LocalVecSobolevSpace.toC0`. -/
theorem toC0_def (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    u.toC0 hℓ = localVecFourierInvZeroAtInfty K n χ hχ (u.integrable_fourierLp hℓ) := by
  rfl

/-- Pointwise evaluation formula for `toC0`:
$\widetilde{u}(x) = \mathcal{F}_\chi^{-1}\widehat{u}(x)$. -/
@[simp, grind =]
theorem toC0_apply (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) (x : Fin n → K) :
    u.toC0 hℓ x = localVecFourierInv K n χ (localVecFourierLp K n χ hχ u.toL2) x := by
  rw [toC0_def, localVecFourierInvZeroAtInfty_apply]

/-- Supremum bound `‖u.toC0 hℓ‖ ≤ C_{n, ℓ} * ‖u‖`. -/
theorem norm_toC0_le (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    ‖u.toC0 hℓ‖ ≤ sobolevEmbedConst K n ℓ * ‖u‖ := by
  rw [toC0_def]
  exact (norm_localVecFourierInvZeroAtInfty_le hχ (u.integrable_fourierLp hℓ)).trans
    (u.integral_norm_fourierLp_le hℓ)

/-- Almost-everywhere agreement of the continuous representative `u.toC0 hℓ` with `u.toL2`. -/
theorem toC0_ae_eq_toL2 (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ) :
    (u.toC0 hℓ : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] u.toL2 := by
  have hcoe : (u.toC0 hℓ : (Fin n → K) → ℂ) =
      localVecFourierInv K n χ (localVecFourierLp K n χ hχ u.toL2) := by
    ext x
    exact u.toC0_apply hℓ x
  rw [hcoe]
  exact (localVecFourierInv_localVecFourierLp_ae hχ (u.integrable_fourierLp hℓ)).symm

/-- Uniqueness of continuous representatives agreeing almost everywhere with `u.toL2` under
`localVecHaar K n`. -/
theorem eq_toC0_of_continuous_of_ae_eq (hℓ : n + 1 ≤ ℓ) (u : LocalVecSobolevSpace K n χ hχ ℓ)
    {v : (Fin n → K) → ℂ} (hv : Continuous v) (hae : v =ᵐ[localVecHaar K n] u.toL2) :
    v = (u.toC0 hℓ : (Fin n → K) → ℂ) := by
  have hae' : v =ᵐ[localVecHaar K n] (u.toC0 hℓ : (Fin n → K) → ℂ) :=
    hae.trans (u.toC0_ae_eq_toL2 hℓ).symm
  exact Measure.eq_of_ae_eq hae' hv (u.toC0 hℓ).continuous

/-- Arbitrary-order global Hölder continuity on $\mathcal{H}_\ell(K^n)$: if $\beta > 0$ and
$\ell > n + 2\beta$, then
$\|\widetilde{u}(x) - \widetilde{u}(y)\| \le 2 C_{n, \ell - 2\beta} \|u\|_\ell \|x - y\|^\beta$.
-/
theorem norm_toC0_sub_apply_le {β : ℝ} (hβ : 0 < β) (hℓ : (n : ℝ) + 2 * β < ℓ)
    (u : LocalVecSobolevSpace K n χ hχ ℓ) (x y : Fin n → K) :
    let hℓ' : n + 1 ≤ ℓ := by
      have : (n : ℝ) < (ℓ : ℝ) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    ‖u.toC0 hℓ' x - u.toC0 hℓ' y‖ ≤
      2 * sobolevEmbedConst K n ((ℓ : ℝ) - 2 * β) * ‖u‖ * (localVecNorm K (x - y) : ℝ) ^ β := by
  intro hℓ'
  let g : (Fin n → K) → ℂ := localVecFourierLp K n χ hχ u.toL2
  have hg_int : Integrable g (localVecHaar K n) := u.integrable_fourierLp hℓ'
  have hi (z : Fin n → K) :
      Integrable (fun ξ ↦ g ξ * χ (-(dotBilin K n ξ z))) (localVecHaar K n) := by
    have hcont : Continuous (fun ξ : Fin n → K ↦ χ (-(dotBilin K n ξ z))) := by
      refine hχ.continuous.comp ?_
      simp_rw [dotBilin_apply]
      fun_prop
    exact hg_int.norm.mono ((Lp.aestronglyMeasurable _).mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by rw [norm_mul, hχ.norm_apply_eq_one, mul_one, norm_norm])
  have hdiff : u.toC0 hℓ' x - u.toC0 hℓ' y =
      ∫ ξ, χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y))) * g ξ
        ∂(localVecHaar K n) := by
    rw [toC0_apply, toC0_apply, localVecFourierInv_apply, localVecFourierInv_apply,
      ← integral_sub (hi x) (hi y)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hfac :
        χ (-(dotBilin K n ξ y)) = χ (-(dotBilin K n ξ x)) * χ (dotBilin K n ξ (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [map_sub]
      ring
    rw [hfac]
    ring
  have hlt : (n : ℝ) < (ℓ : ℝ) - 2 * β := lt_sub_iff_add_lt.mpr hℓ
  obtain ⟨hwt_int, hwt_bd⟩ := u.sobolev_fourier_weighted_L1 hlt
  have hpt (ξ : Fin n → K) :
      ‖χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y))) * g ξ‖ ≤
        (2 * (localVecNorm K (x - y) : ℝ) ^ β) * (localVecBracket K ξ ^ β * ‖g ξ‖) := by
    rw [norm_mul, norm_mul, hχ.norm_apply_eq_one, one_mul]
    by_cases hprod : (localVecNorm K (x - y) : ℝ) * (localVecNorm K ξ : ℝ) ≤ 1
    · have hdot1 : normalizedAbsoluteValue K (dotBilin K n ξ (x - y)) ≤ 1 := by
        have h1 := normalizedAbsoluteValue_dotBilin_le ξ (x - y)
        rw [mul_comm] at h1
        exact h1.trans (by exact_mod_cast hprod)
      have hmem : dotBilin K n ξ (x - y) ∈ 𝒪[K] :=
        (mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr hdot1
      rw [hχ.apply_of_mem_integer hmem, sub_self, norm_zero, zero_mul]
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg (localVecBracket_pos ξ).le _) (norm_nonneg _))
    · push Not at hprod
      have h12 : ‖1 - χ (dotBilin K n ξ (x - y))‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one, hχ.norm_apply_eq_one]; norm_num)
      have hxy_pos : 0 < (localVecNorm K (x - y) : ℝ) := by
        by_contra h0
        push Not at h0
        have h0' : (localVecNorm K (x - y) : ℝ) = 0 := le_antisymm h0 (NNRat.cast_nonneg _)
        rw [h0', zero_mul] at hprod
        linarith
      have hξ_pos : 0 < (localVecNorm K ξ : ℝ) := by
        by_contra h0
        push Not at h0
        have h0' : (localVecNorm K ξ : ℝ) = 0 := le_antisymm h0 (NNRat.cast_nonneg _)
        rw [h0', mul_zero] at hprod
        linarith
      have h1pow : 1 ≤ ((localVecNorm K (x - y) : ℝ) * (localVecNorm K ξ : ℝ)) ^ β :=
        Real.one_le_rpow hprod.le hβ.le
      rw [Real.mul_rpow hxy_pos.le hξ_pos.le] at h1pow
      have hbr_pow : (localVecNorm K ξ : ℝ) ^ β ≤ localVecBracket K ξ ^ β :=
        Real.rpow_le_rpow (NNRat.cast_nonneg _) (localVecNorm_le_localVecBracket ξ) hβ.le
      have hfin_pow : 1 ≤ (localVecNorm K (x - y) : ℝ) ^ β * localVecBracket K ξ ^ β :=
        h1pow.trans (mul_le_mul_of_nonneg_left hbr_pow (by positivity))
      calc
        ‖1 - χ (dotBilin K n ξ (x - y))‖ * ‖g ξ‖
          ≤ 2 * ‖g ξ‖ := mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
        _ ≤ 2 * (((localVecNorm K (x - y) : ℝ) ^ β * localVecBracket K ξ ^ β) * ‖g ξ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            exact le_mul_of_one_le_left (norm_nonneg _) hfin_pow
        _ = (2 * (localVecNorm K (x - y) : ℝ) ^ β) * (localVecBracket K ξ ^ β * ‖g ξ‖) := by
            ring
  have hint_const : Integrable (fun ξ ↦
      (2 * (localVecNorm K (x - y) : ℝ) ^ β) * (localVecBracket K ξ ^ β * ‖g ξ‖))
      (localVecHaar K n) :=
    hwt_int.const_mul _
  have hint_lhs : Integrable (fun ξ ↦
      χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y))) * g ξ) (localVecHaar K n) := by
    have hcont1 : Continuous (fun ξ : Fin n → K ↦
        χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y)))) := by
      refine (hχ.continuous.comp ?_).mul (continuous_const.sub (hχ.continuous.comp ?_))
      · simp_rw [dotBilin_apply]; fun_prop
      · simp_rw [dotBilin_apply]; fun_prop
    exact hint_const.mono' (hcont1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall hpt)
  rw [hdiff]
  calc
    ‖∫ ξ, χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y))) * g ξ ∂(localVecHaar K n)‖
      ≤ ∫ ξ, ‖χ (-(dotBilin K n ξ x)) * (1 - χ (dotBilin K n ξ (x - y))) * g ξ‖
          ∂(localVecHaar K n) :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (2 * (localVecNorm K (x - y) : ℝ) ^ β) * (localVecBracket K ξ ^ β * ‖g ξ‖)
          ∂(localVecHaar K n) :=
          integral_mono hint_lhs.norm hint_const hpt
    _ = (2 * (localVecNorm K (x - y) : ℝ) ^ β) *
          ∫ ξ, (localVecBracket K ξ ^ β * ‖g ξ‖) ∂(localVecHaar K n) :=
          integral_const_mul _ _
    _ ≤ (2 * (localVecNorm K (x - y) : ℝ) ^ β) *
          (sobolevEmbedConst K n ((ℓ : ℝ) - 2 * β) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hwt_bd (by positivity)
    _ = 2 * sobolevEmbedConst K n ((ℓ : ℝ) - 2 * β) * ‖u‖ *
          (localVecNorm K (x - y) : ℝ) ^ β := by
          ring

end EmbeddingAndHolder

end LocalVecSobolevSpace

/-! ### Continuous Embeddings and Real Subspace of $\mathcal{H}_\infty(K^n)$ -/

namespace LocalVecSmoothSobolev

section SmoothEmbeddingAndReal

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
  {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}

/-- Continuous linear embedding $\mathcal{H}_\infty(K^n) \hookrightarrow C_0(K^n, \mathbb{C})$.
-/
noncomputable def toC0 :
    LocalVecSmoothSobolev K n χ hχ →L[ℂ] C₀(Fin n → K, ℂ) :=
  (LocalVecSobolevSpace.toC0 le_rfl).comp (toSobolevCLM (n + 1))

/-- Defining formula for `LocalVecSmoothSobolev.toC0`. -/
theorem toC0_def :
    (toC0 (K := K) (n := n) (χ := χ) (hχ := hχ)) =
      (LocalVecSobolevSpace.toC0 le_rfl).comp (toSobolevCLM (n + 1)) := by
  rfl

/-- Compatibility of `LocalVecSmoothSobolev.toC0` with `LocalVecSobolevSpace.toC0` at order
`n + 1`. -/
theorem toC0_eq_toSobolev_toC0 (u : LocalVecSmoothSobolev K n χ hχ) :
    u.toC0 = (u.toSobolev (n + 1)).toC0 le_rfl := by
  rw [toC0_def, ContinuousLinearMap.comp_apply, toSobolevCLM_apply]

/-- Pointwise evaluation formula for `LocalVecSmoothSobolev.toC0`:
$\widetilde{u}(x) = \mathcal{F}_\chi^{-1}\widehat{u}(x)$. -/
@[simp, grind =]
theorem toC0_apply (u : LocalVecSmoothSobolev K n χ hχ) (x : Fin n → K) :
    u.toC0 x = localVecFourierInv K n χ (localVecFourierLp K n χ hχ u.toL2) x := by
  rw [toC0_eq_toSobolev_toC0, LocalVecSobolevSpace.toC0_apply, toL2_toSobolev]

/-- Supremum bound `‖u.toC0‖ ≤ C_{n, n + 1} * ‖u.toSobolev (n + 1)‖`. -/
theorem norm_toC0_le (u : LocalVecSmoothSobolev K n χ hχ) :
    ‖u.toC0‖ ≤ sobolevEmbedConst K n (n + 1) * ‖u.toSobolev (n + 1)‖ := by
  rw [toC0_eq_toSobolev_toC0]
  simpa only [Nat.cast_add, Nat.cast_one] using
    LocalVecSobolevSpace.norm_toC0_le le_rfl (u.toSobolev (n + 1))

/-- Almost-everywhere agreement of the continuous representative `u.toC0` with `u.toL2`. -/
theorem toC0_ae_eq_toL2 (u : LocalVecSmoothSobolev K n χ hχ) :
    (u.toC0 : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] u.toL2 := by
  rw [toC0_eq_toSobolev_toC0]
  simpa only [toL2_toSobolev] using
    LocalVecSobolevSpace.toC0_ae_eq_toL2 le_rfl (u.toSobolev (n + 1))

/-- Uniqueness of continuous representatives agreeing almost everywhere with `u.toL2` under
`localVecHaar K n`. -/
theorem eq_toC0_of_continuous_of_ae_eq (u : LocalVecSmoothSobolev K n χ hχ)
    {v : (Fin n → K) → ℂ} (hv : Continuous v) (hae : v =ᵐ[localVecHaar K n] u.toL2) :
    v = (u.toC0 : (Fin n → K) → ℂ) := by
  rw [toC0_eq_toSobolev_toC0]
  exact LocalVecSobolevSpace.eq_toC0_of_continuous_of_ae_eq le_rfl (u.toSobolev (n + 1)) hv
    (by simpa only [toL2_toSobolev] using hae)

/-- Fourier $L^1$ integrability for every smooth Sobolev element $u \in \mathcal{H}_\infty(K^n)$.
-/
theorem integrable_fourierLp (u : LocalVecSmoothSobolev K n χ hχ) :
    Integrable (localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) (localVecHaar K n) := by
  simpa only [toL2_toSobolev] using (u.toSobolev (n + 1)).integrable_fourierLp le_rfl

/-- Weighted Fourier $L^1$ integrability on $\mathcal{H}_\infty(K^n)$ for any real bracket power
$t \in \mathbb{R}$. -/
theorem integrable_bracket_rpow_mul_fourierLp (u : LocalVecSmoothSobolev K n χ hχ) (t : ℝ) :
    Integrable (fun ξ ↦ localVecBracket K ξ ^ t *
      ‖(localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ‖) (localVecHaar K n) := by
  let ℓ : ℕ := n + 1 + Nat.ceil (2 * t)
  have hlt : (n : ℝ) < (ℓ : ℝ) - 2 * t := by
    have hc : 2 * t ≤ Nat.ceil (2 * t) := Nat.le_ceil _
    have hnat : (ℓ : ℝ) = (n : ℝ) + 1 + (Nat.ceil (2 * t) : ℝ) := by
      dsimp only [ℓ]
      push_cast
      ring
    linarith
  simpa only [toL2_toSobolev] using ((u.toSobolev ℓ).sobolev_fourier_weighted_L1 hlt).1

/-- Every element of $\mathcal{H}_\infty(K^n)$ is globally $\beta$-Hölder continuous for every
$\beta > 0$. -/
theorem norm_toC0_sub_apply_le {β : ℝ} (hβ : 0 < β) (u : LocalVecSmoothSobolev K n χ hχ)
    (x y : Fin n → K) :
    let ℓ := n + 1 + Nat.ceil (2 * β)
    ‖u.toC0 x - u.toC0 y‖ ≤
      2 * sobolevEmbedConst K n ((ℓ : ℝ) - 2 * β) * ‖u.toSobolev ℓ‖ *
        (localVecNorm K (x - y) : ℝ) ^ β := by
  intro ℓ
  have hℓ : (n : ℝ) + 2 * β < ℓ := by
    have hc : 2 * β ≤ Nat.ceil (2 * β) := Nat.le_ceil _
    have hnat : ((n + 1 + Nat.ceil (2 * β) : ℕ) : ℝ) = (n : ℝ) + 1 + (Nat.ceil (2 * β) : ℝ) := by
      push_cast
      ring
    dsimp only [ℓ]
    linarith
  have hℓ' : n + 1 ≤ ℓ := by
    dsimp only [ℓ]
    omega
  have heq : (u.toSobolev ℓ).toC0 hℓ' = u.toC0 := by
    apply DFunLike.coe_injective
    symm
    refine u.eq_toC0_of_continuous_of_ae_eq (v := ((u.toSobolev ℓ).toC0 hℓ' : (Fin n → K) → ℂ))
      ((u.toSobolev ℓ).toC0 hℓ').continuous ?_ |>.symm
    simpa only [toL2_toSobolev] using (u.toSobolev ℓ).toC0_ae_eq_toL2 hℓ'
  simpa only [heq] using LocalVecSobolevSpace.norm_toC0_sub_apply_le hβ hℓ (u.toSobolev ℓ) x y

variable (K n χ hχ) in
/-- The real Fréchet subspace $\mathcal{H}_\infty^{\mathbb{R}}(K^n) =
\{u \in \mathcal{H}_\infty(K^n) \mid u(x) \in \mathbb{R}\ \forall x \in K^n\}$. -/
noncomputable def localVecSmoothSobolevReal : Submodule ℝ (LocalVecSmoothSobolev K n χ hχ) where
  carrier := {u | ∀ x : Fin n → K, (u.toC0 x).im = 0}
  zero_mem' := fun x ↦ by simp
  add_mem' := fun {u v} hu hv x ↦ by
    simp only [map_add, FunLike.coe_add, Pi.add_apply, Complex.add_im, hu x, hv x, add_zero]
  smul_mem' := fun c {u} hu x ↦ by
    rw [toC0.map_smul_of_tower c u]
    simp only [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hu x, mul_zero]

/-- Defining formula for `localVecSmoothSobolevReal`. -/
theorem localVecSmoothSobolevReal_def :
    (localVecSmoothSobolevReal K n χ hχ : Set (LocalVecSmoothSobolev K n χ hχ)) =
      {u | ∀ x : Fin n → K, (u.toC0 x).im = 0} := by
  rfl

/-- Membership characterization for `localVecSmoothSobolevReal`. -/
@[simp, grind =]
theorem mem_localVecSmoothSobolevReal_iff {u : LocalVecSmoothSobolev K n χ hχ} :
    u ∈ localVecSmoothSobolevReal K n χ hχ ↔ ∀ x : Fin n → K, (u.toC0 x).im = 0 := by
  rfl

/-- Equivalent almost-everywhere characterization of `localVecSmoothSobolevReal`. -/
theorem mem_localVecSmoothSobolevReal_iff_ae {u : LocalVecSmoothSobolev K n χ hχ} :
    u ∈ localVecSmoothSobolevReal K n χ hχ ↔
      ∀ᵐ x ∂(localVecHaar K n), (u.toL2 x).im = 0 := by
  constructor
  · intro hu
    filter_upwards [u.toC0_ae_eq_toL2] with x hx
    rw [← hx]
    exact hu x
  · intro hae
    have him : (fun x ↦ (u.toC0 x).im) =ᵐ[localVecHaar K n] 0 := by
      filter_upwards [u.toC0_ae_eq_toL2, hae] with x h1 h2
      dsimp only [Pi.zero_apply]
      rw [h1, h2]
    have hcont : Continuous (fun x : Fin n → K ↦ (u.toC0 x).im) :=
      Complex.continuous_im.comp u.toC0.continuous
    exact fun x ↦ congrFun (Measure.eq_of_ae_eq him hcont continuous_zero) x

end SmoothEmbeddingAndReal

end LocalVecSmoothSobolev

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2^2$ -/

section ConcreteWitnesses

/-- Concrete non-vacuity and embedding witness on $\mathbb{Q}_2^2$ with `padicStdAddChar 2`:
verifies $\int_{\mathbb{Q}_2^2} \langle \xi \rangle^{-4}\,d\xi = 5/4$, sharpness of the $s > 2$
threshold, $\mathcal{H}_\ell$-norms of $\mathbf{1}_{\mathbb{Z}_2^2}$, continuous $C_0$ evaluation,
real-valued membership, and global Hölder continuity. -/
theorem localVecSobolev_padic_two_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
    let u : LocalVecSmoothSobolev ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
    Integrable (fun ξ : Fin 2 → ℚ_[2] ↦ localVecBracket ℚ_[2] ξ ^ (-4 : ℝ))
        (localVecHaar ℚ_[2] 2) ∧
      ∫ ξ : Fin 2 → ℚ_[2], localVecBracket ℚ_[2] ξ ^ (-4 : ℝ) ∂(localVecHaar ℚ_[2] 2) = 5 / 4 ∧
      ¬ Integrable (fun ξ : Fin 2 → ℚ_[2] ↦ localVecBracket ℚ_[2] ξ ^ (-2 : ℝ))
        (localVecHaar ℚ_[2] 2) ∧
      ‖u.toSobolev 0‖ = 1 ∧
      ‖u.toSobolev 3‖ = 1 ∧
      u ∈ LocalVecSmoothSobolev.localVecSmoothSobolevReal ℚ_[2] 2 χ hχ ∧
      u.toC0 0 = 1 ∧
      ‖u.toC0 ![(2 : ℚ_[2])⁻¹, 0] - u.toC0 0‖ ≤
        2 * sobolevEmbedConst ℚ_[2] 2 3 * ‖u.toSobolev 5‖ *
          (localVecNorm ℚ_[2] (![(2 : ℚ_[2])⁻¹, 0] - 0) : ℝ) ^ (1 : ℝ) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  let u : LocalVecSmoothSobolev ℚ_[2] 2 χ hχ :=
    LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
  have hint4 : Integrable (fun ξ : Fin 2 → ℚ_[2] ↦ localVecBracket ℚ_[2] ξ ^ (-4 : ℝ))
      (localVecHaar ℚ_[2] 2) :=
    integrable_localVecBracket_rpow_of_lt (by norm_num)
  have hval4 :
      ∫ ξ : Fin 2 → ℚ_[2], localVecBracket ℚ_[2] ξ ^ (-4 : ℝ) ∂(localVecHaar ℚ_[2] 2) = 5 / 4 := by
    rw [integral_localVecBracket_rpow (s := 4) (by norm_num), Padic.natCard_residueField 2]
    norm_num
  have hnot2 : ¬ Integrable (fun ξ : Fin 2 → ℚ_[2] ↦ localVecBracket ℚ_[2] ξ ^ (-2 : ℝ))
      (localVecHaar ℚ_[2] 2) := by
    rw [integrable_localVecBracket_rpow_iff (by norm_num)]
    norm_num
  have hfour_u : (localVecFourierLp ℚ_[2] 2 χ hχ u.toL2 : (Fin 2 → ℚ_[2]) → ℂ) =ᵐ[
      localVecHaar ℚ_[2] 2] f₀ := by
    rw [LocalVecSmoothSobolev.toL2_ofLocalSchwartz, localSchwartzToLp_apply,
      localVecFourierLp_of_mem_localSchwartz hχ hf₀]
    exact (localSchwartz_memLp _ (localVecFourier_mem_localSchwartz hχ hf₀)).coeFn_toLp.trans
      (Eventually.of_forall (congrFun (localVecFourier_indicator_integerBox hχ)))
  have hnorm_eq (ℓ : ℕ) : ‖u.toSobolev ℓ‖ = 1 := by
    have hsq : ‖u.toSobolev ℓ‖ ^ 2 = 1 := by
      rw [localVecSobolevSpace_norm_sq_eq_integral]
      have hae : (fun ξ ↦ (localVecBracket ℚ_[2] ξ ^ ℓ) *
          ‖(localVecFourierLp ℚ_[2] 2 χ hχ (u.toSobolev ℓ).toL2 :
            (Fin 2 → ℚ_[2]) → ℂ) ξ‖ ^ 2) =ᵐ[localVecHaar ℚ_[2] 2]
          (integerBox ℚ_[2] (Fin 2)).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hfour_u] with ξ hξ
        rw [LocalVecSmoothSobolev.toL2_toSobolev, hξ]
        dsimp only [f₀]
        by_cases hmem : ξ ∈ integerBox ℚ_[2] (Fin 2)
        · rw [Set.indicator_of_mem hmem, localVecBracket_eq_one_iff_mem_integerBox.mpr hmem,
            one_pow, one_mul, Set.indicator_of_mem hmem, Pi.one_apply, norm_one, one_pow]
        · simp [hmem]
      rw [integral_congr_ae hae, integral_indicator_const _ isOpen_integerBox.measurableSet,
        smul_eq_mul, mul_one, Measure.real, localVecHaar_integerBox, ENNReal.toReal_one]
    nlinarith [norm_nonneg (u.toSobolev ℓ)]
  have hc0_eq : (u.toC0 : (Fin 2 → ℚ_[2]) → ℂ) = f₀ := by
    symm
    refine u.eq_toC0_of_continuous_of_ae_eq hf₀.1.continuous ?_
    rw [LocalVecSmoothSobolev.toL2_ofLocalSchwartz, localSchwartzToLp_apply]
    exact (localSchwartz_memLp _ hf₀).coeFn_toLp.symm
  have hreal : u ∈ LocalVecSmoothSobolev.localVecSmoothSobolevReal ℚ_[2] 2 χ hχ := by
    intro x
    change (u.toC0 x).im = 0
    rw [hc0_eq]
    by_cases hx : x ∈ integerBox ℚ_[2] (Fin 2) <;> simp [f₀, hx]
  have hc0_zero : u.toC0 0 = 1 := by
    rw [hc0_eq]
    exact Set.indicator_of_mem (mem_integerBox.mpr fun _ ↦ zero_mem _) _
  have hhold : ‖u.toC0 ![(2 : ℚ_[2])⁻¹, 0] - u.toC0 0‖ ≤
      2 * sobolevEmbedConst ℚ_[2] 2 3 * ‖u.toSobolev 5‖ *
        (localVecNorm ℚ_[2] (![(2 : ℚ_[2])⁻¹, 0] - 0) : ℝ) ^ (1 : ℝ) := by
    have hh := LocalVecSmoothSobolev.norm_toC0_sub_apply_le (β := 1) one_pos u
      ![(2 : ℚ_[2])⁻¹, 0] 0
    dsimp only at hh
    have h5 : 2 + 1 + Nat.ceil (2 * (1 : ℝ)) = 5 := by norm_num
    have h3 : ((5 : ℕ) : ℝ) - 2 * (1 : ℝ) = 3 := by norm_num
    rwa [h5, h3] at hh
  exact ⟨hint4, hval4, hnot2, hnorm_eq 0, hnorm_eq 3, hreal, hc0_zero, hhold⟩

end ConcreteWitnesses

end LocalFieldAnalysis
