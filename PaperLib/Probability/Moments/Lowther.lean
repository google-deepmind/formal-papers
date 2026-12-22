module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib

import PaperLib.Analysis.BanachLocalTheory.Kahane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistribIndep

/-!
# Lowther's Concave-Moment Inequality for Symmetric Independent Sums

This module establishes George Lowther's dimension-free inequality comparing expectations of
monotone concave functions of the Euclidean square root `√(∑ i, X_i ^ 2)` and the signed sum
`|∑ i, X_i|` for finite families of mutually independent symmetric real random variables:
for any nondecreasing concave `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`𝔼[f √(∑ i, X_i ^ 2)] ≤ C * 𝔼[f |∑ i, X_i|]` with universal constant
`lowtherConst = (1 / √2 - 1 / 4)⁻¹ ≈ 2.1877`.

The proof proceeds in two stages:
1. **Deterministic Rademacher Lowther inequality**: combining the sharp Latała--Oleszkiewicz
   `L^1`--`L^2` Khintchine bound `(1 / √2) ‖a‖_2 ≤ 𝔼_ε |∑ i, ε_i a_i|` from
   `PaperLib.Analysis.BanachLocalTheory.Kahane` with the quadratic bound
   `y - y^2 / 4 ≤ min y 1` yields the unit-ball cap estimate, which scales to
   `min ‖a‖_2 u ≤ lowtherConst * 𝔼_ε min |∑ i, ε_i a_i| u` for all `u ≥ 0` via
   `min 1 s * min t 1 ≤ min t s`; a finite sorted-node hinge decomposition of monotone concave
   functions on `[0, ∞)` with `f 0 = 0` then yields `rademacher_concave_sqrt_sum_sq_le`.
2. **Unconditional probabilistic Lowther theorem**: introducing independent uniform signs
   `ε : ι → ℤˣ` under `Measure.uniformOfFinset Finset.univ`, Tonelli's theorem and joint
   sign-invariance (`IdentDistrib.pi` + `iIndepFun.comp₀`) lift the deterministic bound to
   `lintegral_ofReal_concave_sqrt_sum_sq_le` without any integrability or extra measurability
   assumptions; a reverse Cauchy--Schwarz concavity bound equates integrability of both sides
   (`integrable_concave_sqrt_sum_sq_iff`) and produces the unconditional Bochner inequality
   `integral_concave_sqrt_sum_sq_le`, supplemented by boundedness and `L¹` integrability criteria
   and counterexamples showing the necessity of independence, symmetry, and concavity.

## Main declarations

- `ProbabilityTheory.lowtherConst`, `ProbabilityTheory.lowtherConst_def`,
  `ProbabilityTheory.lowtherConst_pos`, `ProbabilityTheory.lowtherConst_lt`,
  `ProbabilityTheory.lowtherConst_gt`, `ProbabilityTheory.inv_lowtherConst_gt`:
  Lowther's universal constant `(1 / √2 - 1 / 4)⁻¹` and tight rational enclosures.
- `ProbabilityTheory.inv_lowtherConst_le_expect_min_one`,
  `ProbabilityTheory.rademacher_min_le`, `ProbabilityTheory.rademacher_concave_sqrt_sum_sq_le`:
  deterministic Rademacher cap and monotone-concave inequalities on `ι → ℤˣ`.
- `ProbabilityTheory.lintegral_ofReal_concave_sqrt_sum_sq_le`,
  `ProbabilityTheory.integrable_concave_sqrt_sum_sq_iff`,
  `ProbabilityTheory.integral_concave_sqrt_sum_sq_le`: unconditional `ENNReal` and Bochner forms
  of Lowther's inequality for mutually independent symmetric random variables.
- `ConcaveOn.le_mul_one_add_of_zero_eq`,
  `ProbabilityTheory.integrable_concave_abs_sum_of_bddAbove`,
  `ProbabilityTheory.integrable_concave_abs_sum_of_integrable`: linear growth and sufficient
  integrability criteria.
- `ProbabilityTheory.lowther_not_indep_counterexample`,
  `ProbabilityTheory.lowther_not_symm_counterexample`,
  `ProbabilityTheory.lowther_not_concave_counterexample`: counterexamples showing necessity of
  independence, symmetry, and concavity.

## References

* Aryeh Kontorovich, *On the tensorization of the variational distance*, arXiv:2409.10368 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Lowther's universal constant -/

section Constants

/-- Lowther's universal constant `(1 / √2 - 1 / 4)⁻¹ ≈ 2.18767`. -/
def lowtherConst : ℝ :=
  (1 / √2 - 1 / 4)⁻¹

/-- Definitional formula for `ProbabilityTheory.lowtherConst`. -/
theorem lowtherConst_def : lowtherConst = (1 / √2 - 1 / 4)⁻¹ := by
  rfl

private lemma one_div_sqrt_two_gt : (7071 / 10000 : ℝ) < 1 / √2 := by
  have hsqrt : √2 < 10000 / 7071 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [lt_div_iff₀ hpos]
  nlinarith

private lemma one_div_sqrt_two_lt : (1 / √2 : ℝ) < 7072 / 10000 := by
  have hsqrt : (10000 / 7072 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Strict lower bound `4571 / 10000 < lowtherConst⁻¹`. -/
theorem inv_lowtherConst_gt : (4571 / 10000 : ℝ) < lowtherConst⁻¹ := by
  rw [lowtherConst_def, inv_inv]
  linarith [one_div_sqrt_two_gt]

/-- `ProbabilityTheory.lowtherConst` is strictly positive. -/
theorem lowtherConst_pos : 0 < lowtherConst := by
  have hinv : 0 < lowtherConst⁻¹ := lt_trans (by norm_num) inv_lowtherConst_gt
  exact inv_pos.mp hinv

/-- Strict upper bound `lowtherConst < 2188 / 1000`. -/
theorem lowtherConst_lt : lowtherConst < 2188 / 1000 := by
  have hinv_pos : 0 < lowtherConst⁻¹ := inv_pos.mpr lowtherConst_pos
  have hmul : lowtherConst⁻¹ * (2188 / 1000 : ℝ) > 1 := by
    have := inv_lowtherConst_gt
    nlinarith
  rw [← inv_inv lowtherConst, inv_lt_iff_one_lt_mul₀ hinv_pos]
  linarith

/-- Strict lower bound `2187 / 1000 < lowtherConst`. -/
theorem lowtherConst_gt : (2187 / 1000 : ℝ) < lowtherConst := by
  have hinv_lt : lowtherConst⁻¹ < 4572 / 10000 := by
    rw [lowtherConst_def, inv_inv]
    linarith [one_div_sqrt_two_lt]
  have hinv_pos : 0 < lowtherConst⁻¹ := inv_pos.mpr lowtherConst_pos
  rw [← inv_inv lowtherConst, ← one_div, lt_div_iff₀ hinv_pos]
  nlinarith

end Constants

/-! ### Deterministic Rademacher Lowther inequality -/

section DeterministicRademacher

private lemma sub_sq_div_four_le_min_one (y : ℝ) : y - y ^ 2 / 4 ≤ min y 1 := by
  refine le_min ?_ ?_
  · linarith [sq_nonneg y]
  · nlinarith [sq_nonneg (y - 2)]

private lemma min_one_mul_min_one_le_min {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    min 1 s * min t 1 ≤ min t s := by
  by_cases hs1 : 1 ≤ s
  · rw [min_eq_left hs1, one_mul]
    exact min_le_min le_rfl hs1
  · have hs_lt : s < 1 := lt_of_not_ge hs1
    rw [min_eq_right hs_lt.le]
    refine le_min ?_ ?_
    · calc s * min t 1 ≤ 1 * min t 1 :=
            mul_le_mul_of_nonneg_right hs_lt.le (le_min ht zero_le_one)
        _ = min t 1 := one_mul _
        _ ≤ t := min_le_left _ _
    · calc s * min t 1 ≤ s * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hs
        _ = s := mul_one _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unit-norm cap estimate for Rademacher sums: if `‖WithLp.toLp 2 a‖ = 1`, then
`lowtherConst⁻¹ ≤ 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| 1`. -/
theorem inv_lowtherConst_le_expect_min_one {a : ι → ℝ} (ha : ‖WithLp.toLp 2 a‖ = 1) :
    lowtherConst⁻¹ ≤ 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| 1 := by
  have hsum_eq (ε : ι → ℤˣ) :
      |∑ i, (ε i : ℝ) * a i| = ‖∑ i, ε i • a i‖ := by
    rw [Real.norm_eq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have h1 : (1 / √2 : ℝ) ≤ 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| := by
    have hkah :=
      PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one a
    rw [ha, mul_one, TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one] at hkah
    simp_rw [Real.rpow_one, ← hsum_eq] at hkah
    exact hkah
  have h2 : (𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| ^ 2) = 1 := by
    have hsq := TauCeti.rademacherSecondMoment_sq a
    rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℝ a, ha, one_pow] at hsq
    simpa only [hsum_eq] using hsq.symm
  have hexp_le :
      (𝔼 ε : ι → ℤˣ, (|∑ i, (ε i : ℝ) * a i| - |∑ i, (ε i : ℝ) * a i| ^ 2 / 4)) ≤
        𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| 1 :=
    Finset.expect_le_expect fun ε _ ↦ sub_sq_div_four_le_min_one _
  have hlin :
      (𝔼 ε : ι → ℤˣ, (|∑ i, (ε i : ℝ) * a i| - |∑ i, (ε i : ℝ) * a i| ^ 2 / 4)) =
        (𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i|) -
          (𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| ^ 2) / 4 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card]
    congr 1
    rw [← Finset.sum_div, div_right_comm, ← Fintype.expect_eq_sum_div_card]
  rw [hlin, h2] at hexp_le
  rw [lowtherConst_def, inv_inv]
  linarith

/-- **Rademacher Lowther cap inequality.** For any finite real family `a : ι → ℝ` and `u ≥ 0`,
`min ‖WithLp.toLp 2 a‖ u ≤ lowtherConst * 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| u`. -/
theorem rademacher_min_le (a : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    min ‖WithLp.toLp 2 a‖ u ≤
      lowtherConst * 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| u := by
  set r : ℝ := ‖WithLp.toLp 2 a‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  by_cases hr0 : r = 0
  · rw [hr0, min_eq_left hu]
    refine mul_nonneg lowtherConst_pos.le (Finset.expect_nonneg fun ε _ ↦ ?_)
    exact le_min (abs_nonneg _) hu
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
  by_cases hu0 : u = 0
  · rw [hu0, min_eq_right hr_nn]
    refine mul_nonneg lowtherConst_pos.le (Finset.expect_nonneg fun ε _ ↦ ?_)
    exact le_min (abs_nonneg _) le_rfl
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  let b : ι → ℝ := fun i ↦ r⁻¹ * a i
  have hb_norm : ‖WithLp.toLp 2 b‖ = 1 := by
    have hsm : WithLp.toLp 2 b = r⁻¹ • WithLp.toLp 2 a := rfl
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_nn),
      inv_mul_cancel₀ hr_pos.ne']
  have hunit := inv_lowtherConst_le_expect_min_one hb_norm
  have hscale_min (ε : ι → ℤˣ) :
      r * min 1 (u / r) * min |∑ i, (ε i : ℝ) * b i| 1 ≤
        min |∑ i, (ε i : ℝ) * a i| u := by
    have h1 : min 1 (u / r) * min |∑ i, (ε i : ℝ) * b i| 1 ≤
        min |∑ i, (ε i : ℝ) * b i| (u / r) :=
      min_one_mul_min_one_le_min (abs_nonneg _) (div_nonneg hu hr_nn)
    have h2 : r * min |∑ i, (ε i : ℝ) * b i| (u / r) =
        min |∑ i, (ε i : ℝ) * a i| u := by
      rw [mul_min_of_nonneg _ _ hr_nn, mul_div_cancel₀ _ hr_pos.ne']
      congr 1
      have hsum : ∑ i, (ε i : ℝ) * b i = r⁻¹ * ∑ i, (ε i : ℝ) * a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [b]; ring
      rw [hsum, abs_mul, abs_of_nonneg (inv_nonneg.2 hr_nn), ← mul_assoc,
        mul_inv_cancel₀ hr_pos.ne', one_mul]
    calc r * min 1 (u / r) * min |∑ i, (ε i : ℝ) * b i| 1
        = r * (min 1 (u / r) * min |∑ i, (ε i : ℝ) * b i| 1) := mul_assoc _ _ _
      _ ≤ r * min |∑ i, (ε i : ℝ) * b i| (u / r) := mul_le_mul_of_nonneg_left h1 hr_nn
      _ = min |∑ i, (ε i : ℝ) * a i| u := h2
  have hmin_eq : r * min 1 (u / r) = min r u := by
    rw [mul_min_of_nonneg _ _ hr_nn, mul_one, mul_div_cancel₀ _ hr_pos.ne']
  have hcomb : lowtherConst⁻¹ * min r u ≤
      𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| u := by
    calc lowtherConst⁻¹ * min r u
        ≤ (𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * b i| 1) * min r u :=
          mul_le_mul_of_nonneg_right hunit (le_min hr_nn hu)
      _ = 𝔼 ε : ι → ℤˣ, min r u * min |∑ i, (ε i : ℝ) * b i| 1 := by
          rw [mul_comm, Finset.mul_expect]
      _ ≤ 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| u :=
          Finset.expect_le_expect fun ε _ ↦ hmin_eq ▸ hscale_min ε
  calc min r u = lowtherConst * (lowtherConst⁻¹ * min r u) := by
        rw [← mul_assoc, mul_inv_cancel₀ lowtherConst_pos.ne', one_mul]
    _ ≤ lowtherConst * 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| u :=
        mul_le_mul_of_nonneg_left hcomb lowtherConst_pos.le

private lemma sum_parts_fin {m : ℕ} (s : Fin (m + 1) → ℝ) (hs_last : s (Fin.last m) = 0)
    (h : Fin (m + 1) → ℝ) (h0 : h 0 = 0) :
    ∑ j : Fin m, (s j.castSucc - s j.succ) * h j.succ =
      ∑ j : Fin m, s j.castSucc * (h j.succ - h j.castSucc) := by
  have heq : ∑ j : Fin m, s j.succ * h j.succ = ∑ j : Fin m, s j.castSucc * h j.castSucc := by
    have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) ↦ s k * h k)
    have h2 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ s k * h k)
    rw [h0, mul_zero, zero_add] at h1
    rw [hs_last, zero_mul, add_zero] at h2
    rw [← h1, h2]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, heq]

private lemma exists_fin_hinge_sum_eq_of_concaveOn {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ (m : ℕ) (c u : Fin m → ℝ), (∀ k, 0 ≤ c k) ∧ (∀ k, 0 ≤ u k) ∧
      ∀ x ∈ S, f x = ∑ k : Fin m, c k * min x (u k) := by
  let T : Finset ℝ := insert 0 S
  have hT_nonneg : ∀ x ∈ T, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact le_rfl
    · exact hS x hxS
  have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 S⟩
  set m : ℕ := T.card - 1
  have hcard : T.card = m + 1 := (Nat.sub_add_cancel hT_pos).symm
  let nodes : Fin (m + 1) ↪o ℝ := T.orderEmbOfFin hcard
  have hnodes0 : nodes 0 = 0 := by
    change T.orderEmbOfFin hcard ⟨0, Nat.succ_pos m⟩ = 0
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le T 0 (Finset.mem_insert_self 0 S))
      (hT_nonneg _ (Finset.min'_mem T _))
  have hnodes_nonneg (k : Fin (m + 1)) : 0 ≤ nodes k :=
    hT_nonneg (nodes k) (Finset.orderEmbOfFin_mem T hcard k)
  let slope : Fin m → ℝ := fun j ↦
    (f (nodes j.succ) - f (nodes j.castSucc)) / (nodes j.succ - nodes j.castSucc)
  have hslope_nonneg (j : Fin m) : 0 ≤ slope j := by
    have hlt : nodes j.castSucc < nodes j.succ := nodes.strictMono Fin.castSucc_lt_succ
    refine div_nonneg ?_ (sub_pos.mpr hlt).le
    exact sub_nonneg.mpr (hf_mono (hnodes_nonneg _) (hnodes_nonneg _) hlt.le)
  let tailSlope : Fin (m + 1) → ℝ := fun k ↦
    if hk : k.val < m then slope ⟨k.val, hk⟩ else 0
  have htailSlope_last : tailSlope (Fin.last m) = 0 := by
    simp [tailSlope]
  have htailSlope_castSucc (j : Fin m) : tailSlope j.castSucc = slope j := by
    simp [tailSlope, j.isLt]
  let c : Fin m → ℝ := fun j ↦ tailSlope j.castSucc - tailSlope j.succ
  let u : Fin m → ℝ := fun j ↦ nodes j.succ
  refine ⟨m, c, u, ?_, fun j ↦ hnodes_nonneg j.succ, ?_⟩
  · intro j
    dsimp [c]
    rw [htailSlope_castSucc]
    by_cases hj : j.val + 1 < m
    · let j1 : Fin m := ⟨j.val + 1, hj⟩
      have hsucc_eq : tailSlope j.succ = slope j1 := by
        simp only [tailSlope, Fin.val_succ, hj, ↓reduceDIte]
        rfl
      have hcast_eq : j1.castSucc = j.succ := by ext; simp [j1]
      have hsl : slope j1 =
          (f (nodes j1.succ) - f (nodes j.succ)) / (nodes j1.succ - nodes j.succ) := by
        simp only [slope, hcast_eq]
      rw [hsucc_eq, hsl, sub_nonneg]
      have h1 : nodes j.castSucc < nodes j.succ := nodes.strictMono Fin.castSucc_lt_succ
      have h2 : nodes j.succ < nodes j1.succ :=
        nodes.strictMono (Fin.mk_lt_mk.2 (by simp))
      dsimp only [slope]
      exact hf_conc.slope_anti_adjacent (hnodes_nonneg _) (hnodes_nonneg _) h1 h2
    · have hj_eq : j.succ = Fin.last m := by
        ext; change j.val + 1 = m; have := j.isLt; omega
      rw [hj_eq, htailSlope_last, sub_zero]
      exact hslope_nonneg j
  · intro x hxS
    have hx_range : x ∈ Set.range nodes := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem hxS
    obtain ⟨r, rfl⟩ := hx_range
    let h : Fin (m + 1) → ℝ := fun k ↦ min (nodes r) (nodes k)
    have hh0 : h 0 = 0 := by
      dsimp [h]
      rw [hnodes0, min_eq_right (hnodes_nonneg r)]
    have hparts := sum_parts_fin tailSlope htailSlope_last h hh0
    have hstep (j : Fin m) :
        tailSlope j.castSucc * (h j.succ - h j.castSucc) =
          if j.val < r.val then f (nodes j.succ) - f (nodes j.castSucc) else 0 := by
      rw [htailSlope_castSucc]
      by_cases hjr : j.val < r.val
      · simp only [hjr, ↓reduceIte]
        have hle1 : nodes j.castSucc ≤ nodes r :=
          nodes.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
        have hle2 : nodes j.succ ≤ nodes r :=
          nodes.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
        have hlt : nodes j.castSucc < nodes j.succ := nodes.strictMono Fin.castSucc_lt_succ
        dsimp [h, slope]
        rw [min_eq_right hle2, min_eq_right hle1,
          div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      · simp only [hjr, ↓reduceIte]
        have hle1 : nodes r ≤ nodes j.castSucc :=
          nodes.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
        have hle2 : nodes r ≤ nodes j.succ :=
          nodes.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
        dsimp [h]
        rw [min_eq_left hle2, min_eq_left hle1, sub_self, mul_zero]
    have htele :
        ∀ (r' : Fin (m + 1)),
          (∑ j : Fin m, if j.val < r'.val then f (nodes j.succ) - f (nodes j.castSucc) else 0) =
            f (nodes r') := by
      intro r'
      induction r' using Fin.induction with
      | zero =>
        simp [hnodes0, hf0]
      | succ i ih =>
        have hsplit (j : Fin m) :
            (if j.val < i.succ.val then f (nodes j.succ) - f (nodes j.castSucc) else 0) =
              (if j.val < i.val then f (nodes j.succ) - f (nodes j.castSucc) else 0) +
                (if j = i then f (nodes j.succ) - f (nodes j.castSucc) else 0) := by
          by_cases hjeq : j = i
          · subst hjeq; simp [Fin.val_succ]
          · have hne : j.val ≠ i.val := fun hv ↦ hjeq (Fin.ext hv)
            have hiff : j.val < i.succ.val ↔ j.val < i.val := by simp only [Fin.val_succ]; omega
            simp only [hjeq, ↓reduceIte, add_zero, hiff]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        simp only [Fin.val_castSucc] at ih
        rw [ih]
        change f (nodes i.castSucc) + (f (nodes i.succ) - f (nodes i.castSucc)) = f (nodes i.succ)
        ring
    calc f (nodes r)
        = ∑ j : Fin m, tailSlope j.castSucc * (h j.succ - h j.castSucc) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hstep j, htele r]
      _ = ∑ j : Fin m, c j * min (nodes r) (u j) := hparts.symm

/-- **Deterministic Rademacher Lowther inequality.** For any nondecreasing concave function
`f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0` and any finite real family `a : ι → ℝ`,
`f √(∑ i, a i ^ 2) ≤ lowtherConst * 𝔼 ε : ι → ℤˣ, f |∑ i, (ε i : ℝ) * a i|`. -/
theorem rademacher_concave_sqrt_sum_sq_le {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (a : ι → ℝ) :
    f √(∑ i, a i ^ 2) ≤ lowtherConst * 𝔼 ε : ι → ℤˣ, f |∑ i, (ε i : ℝ) * a i| := by
  let S : Finset ℝ :=
    insert √(∑ i, a i ^ 2) (Finset.univ.image fun ε : ι → ℤˣ ↦ |∑ i, (ε i : ℝ) * a i|)
  have hS : ∀ x ∈ S, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact Real.sqrt_nonneg _
    · rcases Finset.mem_image.mp hx_img with ⟨ε, _, rfl⟩
      exact abs_nonneg _
  obtain ⟨m, c, u, hc, hu, hf_eq⟩ :=
    exists_fin_hinge_sum_eq_of_concaveOn hf_mono hf_conc hf0 S hS
  have hnorm_eq : ‖WithLp.toLp 2 a‖ = √(∑ i, a i ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hsqrt_mem : √(∑ i, a i ^ 2) ∈ S := Finset.mem_insert_self _ _
  have habs_mem (ε : ι → ℤˣ) : |∑ i, (ε i : ℝ) * a i| ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ ε))
  calc f √(∑ i, a i ^ 2)
      = ∑ k : Fin m, c k * min ‖WithLp.toLp 2 a‖ (u k) := by
        rw [hf_eq _ hsqrt_mem, hnorm_eq]
    _ ≤ ∑ k : Fin m, c k * (lowtherConst * 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| (u k)) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (rademacher_min_le a (hu k)) (hc k)
    _ = lowtherConst * 𝔼 ε : ι → ℤˣ, ∑ k : Fin m, c k * min |∑ i, (ε i : ℝ) * a i| (u k) := by
        have hpull :
            (∑ k : Fin m,
                c k * (lowtherConst * 𝔼 ε : ι → ℤˣ, min |∑ i, (ε i : ℝ) * a i| (u k))) =
              lowtherConst *
                ∑ k : Fin m, 𝔼 ε : ι → ℤˣ, c k * min |∑ i, (ε i : ℝ) * a i| (u k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
          refine Finset.expect_congr rfl fun ε _ ↦ by ring
        rw [hpull, Finset.expect_sum_comm]
    _ = lowtherConst * 𝔼 ε : ι → ℤˣ, f |∑ i, (ε i : ℝ) * a i| := by
        congr 1
        exact Finset.expect_congr rfl fun ε _ ↦ (hf_eq _ (habs_mem ε)).symm

end DeterministicRademacher

/-! ### Unconditional probabilistic Lowther theorem and integrability API -/

section ProbabilisticLowther

private lemma measurableSet_unitsInt (s : Set ℤˣ) : MeasurableSet s := by
  have hs : s = Units.val ⁻¹' (Units.val '' s) := by
    ext x; simp [Units.val_inj]
  rw [hs]
  exact ⟨Units.val '' s, trivial, rfl⟩

private lemma measurable_from_unitsInt {β : Type*} [MeasurableSpace β] (φ : ℤˣ → β) :
    Measurable φ :=
  fun _ _ ↦ measurableSet_unitsInt _

private lemma measurableSet_fun_unitsInt {ι : Type*} [Finite ι] (A : Set (ι → ℤˣ)) :
    MeasurableSet A := by
  classical
  have hA : A = ⋃ ε ∈ A, Set.univ.pi fun i ↦ ({ε i} : Set ℤˣ) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies]
    exact ⟨fun hω ↦ ⟨ω, hω, fun _ ↦ rfl⟩, fun ⟨ε, hε, h⟩ ↦ (funext h) ▸ hε⟩
  rw [hA]
  refine MeasurableSet.biUnion (Set.to_countable A) fun ε _ ↦ ?_
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_unitsInt _

private lemma measurable_from_fun_unitsInt {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (φ : (ι → ℤˣ) → β) : Measurable φ :=
  fun _ _ ↦ measurableSet_fun_unitsInt _

private lemma isProbabilityMeasure_uniformOfFinset_univ (α : Type*) [MeasurableSpace α]
    [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  have hsum :
      (∑ a : α, ((#(Finset.univ : Finset α) : ℝ≥0∞)⁻¹) • Measure.dirac a) =
        Measure.sum (fun a : α ↦ ((#(Finset.univ : Finset α) : ℝ≥0∞)⁻¹) • Measure.dirac a) :=
    (Measure.sum_fintype _).symm
  rw [Measure.uniformOfFinset, hsum, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma lintegral_uniformOfFinset_univ {α : Type*} [MeasurableSpace α] [Fintype α]
    (φ : α → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ a, φ a ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, φ a := by
  rw [Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac' _ hφ, smul_eq_mul, Finset.card_univ]
  rw [Finset.mul_sum]

private lemma monotone_zeroExtend {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) : Monotone (fun t : ℝ ↦ if 0 ≤ t then f t else 0) := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    simp only [hx, hy, ↓reduceIte]
    exact hf_mono hx hy hxy
  · by_cases hy : 0 ≤ y
    · simp only [hx, hy, ↓reduceIte]
      rw [← hf0]
      exact hf_mono le_rfl hy hy
    · simp only [hx, hy, ↓reduceIte, le_rfl]

private lemma aestronglyMeasurable_comp_abs_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {f : ℝ → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) :
    AEStronglyMeasurable (fun ω ↦ f |∑ i, X i ω|) μ := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else 0
  have hg_meas : Measurable g := (monotone_zeroExtend hf_mono hf0).measurable
  have hsum_meas : AEMeasurable (fun ω ↦ |∑ i, X i ω|) μ :=
    continuous_abs.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i)
  have heq : (fun ω ↦ f |∑ i, X i ω|) = fun ω ↦ g |∑ i, X i ω| := by
    ext ω
    dsimp [g]
    simp only [abs_nonneg, ↓reduceIte]
  rw [heq]
  exact (hg_meas.comp_aemeasurable hsum_meas).aestronglyMeasurable

private lemma aestronglyMeasurable_comp_sqrt_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {f : ℝ → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) :
    AEStronglyMeasurable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else 0
  have hg_meas : Measurable g := (monotone_zeroExtend hf_mono hf0).measurable
  have hsqrt_meas : AEMeasurable (fun ω ↦ √(∑ i, X i ω ^ 2)) μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).pow_const 2).sqrt
  have heq : (fun ω ↦ f √(∑ i, X i ω ^ 2)) = fun ω ↦ g √(∑ i, X i ω ^ 2) := by
    ext ω
    dsimp [g]
    simp only [Real.sqrt_nonneg, ↓reduceIte]
  rw [heq]
  exact (hg_meas.comp_aemeasurable hsqrt_meas).aestronglyMeasurable

end ProbabilisticLowther

end ProbabilityTheory

namespace ConcaveOn

/-- Linear upper bound on `[0, ∞)` for a monotone concave function vanishing at `0`:
`0 ≤ f t` and `f t ≤ f 1 * (1 + t)` for all `t ≥ 0`. -/
theorem le_mul_one_add_of_zero_eq {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t ∧ f t ≤ f 1 * (1 + t) := by
  have h0 : 0 ≤ f t := by
    rw [← hf0]
    exact hf_mono le_rfl ht ht
  refine ⟨h0, ?_⟩
  have hf1_nn : 0 ≤ f 1 := by
    rw [← hf0]
    exact hf_mono le_rfl zero_le_one zero_le_one
  by_cases ht1 : t ≤ 1
  · calc f t ≤ f 1 := hf_mono ht zero_le_one ht1
      _ ≤ f 1 * (1 + t) := le_mul_of_one_le_right hf1_nn (by linarith)
  · have ht_gt : 1 < t := lt_of_not_ge ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt
    have ha : 0 ≤ 1 / t := by positivity
    have hb : 0 ≤ 1 - 1 / t := sub_nonneg.2 (div_le_one_of_le₀ ht_gt.le ht_pos.le)
    have hab : 1 / t + (1 - 1 / t) = 1 := by ring
    have hconc := hf_conc.2 ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ha hb hab
    simp only [smul_eq_mul, mul_zero, add_zero, hf0] at hconc
    rw [one_div_mul_cancel ht_pos.ne'] at hconc
    have hmul : f t ≤ f 1 * t := by
      calc f t = t * (1 / t * f t) := by field_simp [ht_pos.ne']
        _ ≤ t * f 1 := mul_le_mul_of_nonneg_left hconc ht_pos.le
        _ = f 1 * t := mul_comm _ _
    calc f t ≤ f 1 * t := hmul
      _ ≤ f 1 * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) hf1_nn

end ConcaveOn

namespace ProbabilityTheory

section ProbabilisticLowther

private lemma concave_mul_le_mul {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) :
    f (K * t) ≤ K * f t := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have ha : 0 ≤ 1 / K := by positivity
  have hb : 0 ≤ 1 - 1 / K := sub_nonneg.2 (div_le_one_of_le₀ hK hK_pos.le)
  have hab : 1 / K + (1 - 1 / K) = 1 := by ring
  have hconc := hf_conc.2 (mul_nonneg hK_pos.le ht) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ha hb hab
  simp only [smul_eq_mul, mul_zero, add_zero, hf0] at hconc
  rw [← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul] at hconc
  calc f (K * t) = K * (1 / K * f (K * t)) := by field_simp [hK_pos.ne']
    _ ≤ K * f t := mul_le_mul_of_nonneg_left hconc hK_pos.le

private lemma abs_sum_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    |∑ i, x i| ≤ √(Fintype.card ι) * √(∑ i, x i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : |∑ i, x i| ^ 2 ≤ (√(Fintype.card ι) * √(∑ i, x i ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hcs
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hsq

/-- **Unconditional `ENNReal` Lowther inequality.** For any finite family of mutually independent
symmetric real random variables `X` on a probability space and any nondecreasing concave
`f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`∫⁻ ω, ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) ∂μ ≤
  ENNReal.ofReal lowtherConst * ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ`. -/
theorem lintegral_ofReal_concave_sqrt_sum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {f : ℝ → ℝ}
    (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) :
    ∫⁻ ω, ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) ∂μ ≤
      ENNReal.ofReal lowtherConst * ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ := by
  classical
  let X' : ι → Ω → ℝ := fun i ↦ (hsym i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hsym i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i ↦ (hsym i).aemeasurable_fst.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂μ, ∀ i, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else 0
  have hg_meas : Measurable g := (monotone_zeroExtend hf_mono hf0).measurable
  let ν : Measure (ι → ℤˣ) := Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOfFinset_univ (ι → ℤˣ)
  have hlhs_ae : (fun ω ↦ ENNReal.ofReal (f √(∑ i, X i ω ^ 2))) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (f √(∑ i, X' i ω ^ 2)) := by
    filter_upwards [hae_all] with ω hω
    congr 2; exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  have hrhs_ae : (fun ω ↦ ENNReal.ofReal (f |∑ i, X i ω|)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (f |∑ i, X' i ω|) := by
    filter_upwards [hae_all] with ω hω
    congr 2; exact congrArg abs (Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  have hf_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ f t := fun {t} ht ↦ by
    rw [← hf0]; exact hf_mono le_rfl ht ht
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have hpt (ω : Ω) :
      ENNReal.ofReal (f √(∑ i, X' i ω ^ 2)) ≤
        ENNReal.ofReal lowtherConst *
          ∫⁻ ε, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂ν := by
    have hdet := rademacher_concave_sqrt_sum_sq_le hf_mono hf_conc hf0 (fun i ↦ X' i ω)
    have hdet_ofReal := ENNReal.ofReal_le_ofReal hdet
    have hexp_nonneg : 0 ≤ 𝔼 ε : ι → ℤˣ, f |∑ i, (ε i : ℝ) * X' i ω| :=
      Finset.expect_nonneg fun ε _ ↦ hf_nn (abs_nonneg _)
    rw [ENNReal.ofReal_mul lowtherConst_pos.le] at hdet_ofReal
    have hexp_ofReal :
        ENNReal.ofReal (𝔼 ε : ι → ℤˣ, f |∑ i, (ε i : ℝ) * X' i ω|) =
          ∫⁻ ε, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂ν := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.2 hcard_pos.le), ENNReal.ofReal_inv_of_pos hcard_pos,
        ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun ε _ ↦ hf_nn (abs_nonneg _)),
        lintegral_uniformOfFinset_univ _ (measurable_from_fun_unitsInt _)]
    rwa [hexp_ofReal] at hdet_ofReal
  have hprod_meas : Measurable (Function.uncurry fun ω (ε : ι → ℤˣ) ↦
      ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|)) := by
    have heq : (Function.uncurry fun ω (ε : ι → ℤˣ) ↦
        ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|)) =
        fun p : Ω × (ι → ℤˣ) ↦ ENNReal.ofReal (g |∑ i, (p.2 i : ℝ) * X' i p.1|) := by
      ext ⟨ω, ε⟩
      dsimp [g]
      simp only [abs_nonneg, ↓reduceIte]
    rw [heq]
    refine ENNReal.measurable_ofReal.comp
      (hg_meas.comp (continuous_abs.measurable.comp ?_))
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hε_meas : Measurable (fun p : Ω × (ι → ℤˣ) ↦ ((p.2 i : ℤ) : ℝ)) :=
      (measurable_from_unitsInt (fun u : ℤˣ ↦ ((u : ℤ) : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact hε_meas.mul ((hX'_meas i).comp measurable_fst)
  have h_eps_eq (ε : ι → ℤˣ) :
      ∫⁻ ω, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂μ =
        ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ := by
    have hae_eps : (fun ω ↦ ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|)) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X i ω|) := by
      filter_upwards [hae_all] with ω hω
      congr 2; exact congrArg abs (Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
    rw [lintegral_congr_ae hae_eps]
    have hind_eps : iIndepFun (fun i ω ↦ (ε i : ℝ) * X i ω) μ :=
      hind.comp₀ (fun i x ↦ (ε i : ℝ) * x) (fun i ↦ (hsym i).aemeasurable_fst)
        (fun i ↦ (measurable_const_mul _).aemeasurable)
    have hident_eps : ∀ i, IdentDistrib (fun ω ↦ (ε i : ℝ) * X i ω) (X i) μ μ := fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with h1 | hneg
      · have heq1 : (fun ω ↦ ((ε i : ℤ) : ℝ) * X i ω) = X i := by
          ext ω; simp [h1]
        rw [heq1]
        exact IdentDistrib.refl (hsym i).aemeasurable_fst
      · have heq_neg : (fun ω ↦ ((ε i : ℤ) : ℝ) * X i ω) = fun ω ↦ -X i ω := by
          ext ω; simp [hneg]
        rw [heq_neg]
        exact (hsym i).symm
    have hpi : IdentDistrib (fun ω i ↦ (ε i : ℝ) * X i ω) (fun ω i ↦ X i ω) μ μ :=
      IdentDistrib.pi hident_eps hind_eps hind
    let Φ : (ι → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g |∑ i, y i|)
    have hΦ_meas : Measurable Φ :=
      ENNReal.measurable_ofReal.comp
        (hg_meas.comp (continuous_abs.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)))
    have hcomp := (hpi.comp hΦ_meas).lintegral_eq
    simpa [Φ, g, abs_nonneg] using hcomp
  calc ∫⁻ ω, ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (f √(∑ i, X' i ω ^ 2)) ∂μ := lintegral_congr_ae hlhs_ae
    _ ≤ ∫⁻ ω, ENNReal.ofReal lowtherConst *
          ∫⁻ ε, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂ν ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal lowtherConst *
          ∫⁻ ω, ∫⁻ ε, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂ν ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal lowtherConst *
          ∫⁻ ε, ∫⁻ ω, ENNReal.ofReal (f |∑ i, (ε i : ℝ) * X' i ω|) ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    _ = ENNReal.ofReal lowtherConst *
          ∫⁻ _ : ι → ℤˣ, ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ ∂ν := by
        congr 1; exact lintegral_congr h_eps_eq
    _ = ENNReal.ofReal lowtherConst * ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **Integrability equivalence for Lowther's inequality.** Under independence and symmetry of `X`,
`f √(∑ i, X_i^2)` is `μ`-integrable if and only if `f |∑ i, X_i|` is `μ`-integrable. -/
theorem integrable_concave_sqrt_sum_sq_iff
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {f : ℝ → ℝ}
    (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) :
    Integrable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ ↔
      Integrable (fun ω ↦ f |∑ i, X i ω|) μ := by
  have hX_ae : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hsym i).aemeasurable_fst
  have hf_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ f t := fun {t} ht ↦ by
    rw [← hf0]; exact hf_mono le_rfl ht ht
  have hl_norm (ω : Ω) : ‖f √(∑ i, X i ω ^ 2)‖ₑ = ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (Real.sqrt_nonneg _))]
  have hr_norm (ω : Ω) : ‖f |∑ i, X i ω|‖ₑ = ENNReal.ofReal (f |∑ i, X i ω|) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (abs_nonneg _))]
  constructor
  · intro h_int
    refine ⟨aestronglyMeasurable_comp_abs_sum hX_ae hf_mono hf0, ?_⟩
    set K : ℝ := max 1 √(Fintype.card ι)
    have hK : 1 ≤ K := le_max_left 1 _
    have hpt (ω : Ω) : f |∑ i, X i ω| ≤ K * f √(∑ i, X i ω ^ 2) := by
      have hcs := abs_sum_le_sqrt_card_mul_sqrt_sum_sq (fun i ↦ X i ω)
      have hle : |∑ i, X i ω| ≤ K * √(∑ i, X i ω ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.sqrt_nonneg _))
      calc f |∑ i, X i ω|
          ≤ f (K * √(∑ i, X i ω ^ 2)) :=
            hf_mono (abs_nonneg _) (mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)) hle
        _ ≤ K * f √(∑ i, X i ω ^ 2) :=
            concave_mul_le_mul hf_conc hf0 hK (Real.sqrt_nonneg _)
    rw [HasFiniteIntegral]
    simp_rw [hr_norm]
    calc ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal K * ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (zero_le_one.trans hK)]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal K * ∫⁻ ω, ‖f √(∑ i, X i ω ^ 2)‖ₑ ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [hl_norm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_int.2
  · intro h_int
    refine ⟨aestronglyMeasurable_comp_sqrt_sum_sq hX_ae hf_mono hf0, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [hl_norm]
    have hlin := lintegral_ofReal_concave_sqrt_sum_sq_le hind hsym hf_mono hf_conc hf0
    have hfin : ENNReal.ofReal lowtherConst * ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h_fin_raw : ∫⁻ ω, ‖f |∑ i, X i ω|‖ₑ ∂μ < ⊤ := h_int.2
      simpa only [hr_norm] using h_fin_raw
    exact lt_of_le_of_lt hlin hfin

/-- **Unconditional Lowther concave-moment inequality.** For any finite family of mutually
independent symmetric real random variables `X` on a probability space and any nondecreasing concave
`f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`∫ ω, f √(∑ i, X i ω ^ 2) ∂μ ≤ lowtherConst * ∫ ω, f |∑ i, X i ω| ∂μ`. -/
theorem integral_concave_sqrt_sum_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {f : ℝ → ℝ}
    (hind : iIndepFun X μ)
    (hsym : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) :
    ∫ ω, f √(∑ i, X i ω ^ 2) ∂μ ≤ lowtherConst * ∫ ω, f |∑ i, X i ω| ∂μ := by
  have hf_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ f t := fun {t} ht ↦ by
    rw [← hf0]; exact hf_mono le_rfl ht ht
  by_cases hint : Integrable (fun ω ↦ f |∑ i, X i ω|) μ
  · have hint_lhs : Integrable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ :=
      (integrable_concave_sqrt_sum_sq_iff hind hsym hf_mono hf_conc hf0).mpr hint
    have hlhs_eq :
        ∫ ω, f √(∑ i, X i ω ^ 2) ∂μ =
          (∫⁻ ω, ENNReal.ofReal (f √(∑ i, X i ω ^ 2)) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hf_nn (Real.sqrt_nonneg _))
        hint_lhs.1
    have hrhs_eq :
        ∫ ω, f |∑ i, X i ω| ∂μ =
          (∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hf_nn (abs_nonneg _)) hint.1
    have hrhs_ne_top : ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ ≠ ⊤ := by
      have hnorm : ∀ ω, ‖f |∑ i, X i ω|‖ₑ = ENNReal.ofReal (f |∑ i, X i ω|) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (abs_nonneg _))]
      simpa only [← hnorm] using hint.2.ne
    have hmul_ne_top :
        ENNReal.ofReal lowtherConst * ∫⁻ ω, ENNReal.ofReal (f |∑ i, X i ω|) ∂μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrhs_ne_top
    have hlin := lintegral_ofReal_concave_sqrt_sum_sq_le hind hsym hf_mono hf_conc hf0
    have htoReal := ENNReal.toReal_mono hmul_ne_top hlin
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal lowtherConst_pos.le] at htoReal
    rwa [hlhs_eq, hrhs_eq]
  · have hnot_lhs : ¬ Integrable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ := by
      rwa [integrable_concave_sqrt_sum_sq_iff hind hsym hf_mono hf_conc hf0]
    rw [integral_undef hnot_lhs, integral_undef hint, mul_zero]

/-- Boundedness of a nondecreasing function `f` on `[0, ∞)` with `f 0 = 0` guarantees
integrability of both `f |∑ i, X i|` and `f √(∑ i, X i ^ 2)` on any finite measure space. -/
theorem integrable_concave_abs_sum_of_bddAbove
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0)
    (hbdd : ∀ t ∈ Set.Ici 0, f t ≤ B) :
    Integrable (fun ω ↦ f |∑ i, X i ω|) μ ∧ Integrable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ := by
  have hf_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ f t := fun {t} ht ↦ by
    rw [← hf0]; exact hf_mono le_rfl ht ht
  refine ⟨Integrable.of_bound (aestronglyMeasurable_comp_abs_sum hX hf_mono hf0) B
      (ae_of_all _ fun ω ↦ ?_),
    Integrable.of_bound (aestronglyMeasurable_comp_sqrt_sum_sq hX hf_mono hf0) B
      (ae_of_all _ fun ω ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn (abs_nonneg _))]
    exact hbdd _ (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn (Real.sqrt_nonneg _))]
    exact hbdd _ (Real.sqrt_nonneg _)

private lemma sqrt_sum_sq_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    √(∑ i, x i ^ 2) ≤ ∑ i, |x i| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  classical
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, |x i|) ^ 2 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hcross : 0 ≤ 2 * |x a| * ∑ i ∈ s, |x i| :=
        mul_nonneg (mul_nonneg two_pos.le (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [sq_abs]
      linarith
  exact hsq Finset.univ

/-- Coordinatewise `L¹` integrability of `X` guarantees integrability of both `f |∑ i, X i|` and
`f √(∑ i, X i ^ 2)` for any nondecreasing concave `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`. -/
theorem integrable_concave_abs_sum_of_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ} {f : ℝ → ℝ}
    (hX : ∀ i, Integrable (X i) μ)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) :
    Integrable (fun ω ↦ f |∑ i, X i ω|) μ ∧ Integrable (fun ω ↦ f √(∑ i, X i ω ^ 2)) μ := by
  have hX_ae : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  let dom : Ω → ℝ := fun ω ↦ f 1 * (1 + ∑ i, |X i ω|)
  have hdom : Integrable dom μ :=
    ((integrable_const 1).add (integrable_finsetSum Finset.univ fun i _ ↦ (hX i).abs)).const_mul
      (f 1)
  have hf1_nn : 0 ≤ f 1 := by
    rw [← hf0]; exact hf_mono le_rfl zero_le_one zero_le_one
  refine ⟨hdom.mono' (aestronglyMeasurable_comp_abs_sum hX_ae hf_mono hf0)
      (ae_of_all _ fun ω ↦ ?_),
    hdom.mono' (aestronglyMeasurable_comp_sqrt_sum_sq hX_ae hf_mono hf0)
      (ae_of_all _ fun ω ↦ ?_)⟩
  · obtain ⟨h0, hle⟩ := hf_conc.le_mul_one_add_of_zero_eq hf_mono hf0 (abs_nonneg (∑ i, X i ω))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) 1) hf1_nn)
  · obtain ⟨h0, hle⟩ := hf_conc.le_mul_one_add_of_zero_eq hf_mono hf0 (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (sqrt_sum_sq_le_sum_abs _) 1) hf1_nn)

end ProbabilisticLowther

/-! ### Sharpness counterexamples -/

section Witnesses

private lemma uniformOfFinset_units_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ)) =
      Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) := by
  have hunit_prob : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) :=
    isProbabilityMeasure_uniformOfFinset_univ ℤˣ
  have hpi_singleton (ε : ι → ℤˣ) :
      Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) {ε} =
        (Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ := by
    have hpi :
        Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) {ε} =
          ∏ i : ι, Measure.uniformOfFinset (Finset.univ : Finset ℤˣ) {ε i} := by
      rw [← Set.univ_pi_singleton, Measure.pi_pi]
    have hsingle (u : ℤˣ) :
        Measure.uniformOfFinset (Finset.univ : Finset ℤˣ) {u} = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.uniformOfFinset, ← Measure.sum_fintype,
        Measure.sum_apply _ (measurableSet_unitsInt {u}), tsum_fintype,
        Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
      · have hc : Fintype.card ℤˣ = 2 := by
          rw [← Finset.card_univ, UnitsInt.univ, Finset.card_pair (by decide)]
        simp
      · intro v _ hvu
        simp [Measure.dirac_apply' _ (measurableSet_unitsInt {u}), hvu.symm]
    rw [hpi]
    simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
    have hc : Fintype.card ℤˣ = 2 := by
      rw [← Finset.card_univ, UnitsInt.univ, Finset.card_pair (by decide)]
    rw [hc, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  ext s _
  classical
  let sf : Finset (ι → ℤˣ) := Finset.univ.filter (fun ε ↦ ε ∈ s)
  have hs_fin : s = ⋃ ε ∈ sf, ({ε} : Set (ι → ℤˣ)) := by
    ext ε; simp [sf]
  have hdisj : (↑sf : Set (ι → ℤˣ)).PairwiseDisjoint (fun ε ↦ ({ε} : Set (ι → ℤˣ))) :=
    fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy
  rw [hs_fin, measure_biUnion_finset hdisj (fun ε _ ↦ measurableSet_fun_unitsInt {ε}),
    measure_biUnion_finset hdisj (fun ε _ ↦ measurableSet_fun_unitsInt {ε})]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [hpi_singleton ε, Measure.uniformOfFinset, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_fun_unitsInt {ε}), tsum_fintype,
    Finset.sum_eq_single_of_mem ε (Finset.mem_univ ε)]
  · simp
  · intro η _ hηε
    simp [Measure.dirac_apply' _ (measurableSet_fun_unitsInt {ε}), hηε.symm]

private lemma iIndepFun_rademacherCube {ι : Type*} [Fintype ι] [DecidableEq ι] :
    iIndepFun (fun (i : ι) (ε : ι → ℤˣ) ↦ ((ε i : ℤ) : ℝ))
      (Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))) := by
  have hunit_prob : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) :=
    isProbabilityMeasure_uniformOfFinset_univ ℤˣ
  rw [uniformOfFinset_units_eq_pi]
  exact (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ (u : ℤˣ) ↦ ((u : ℤ) : ℝ))
    (fun _ ↦ measurable_from_unitsInt _)

private lemma identDistrib_neg_rademacherCube {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IdentDistrib (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℝ)) (fun ε : ι → ℤˣ ↦ -((ε i : ℤ) : ℝ))
      (Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ)))
      (Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))) := by
  let μ : Measure (ι → ℤˣ) := Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))
  let σ : (ι → ℤˣ) → (ι → ℤˣ) := fun ε ↦ -ε
  have hσ_meas : Measurable σ := measurable_from_fun_unitsInt σ
  have hmp : MeasurePreserving σ μ μ := by
    refine ⟨hσ_meas, ?_⟩
    dsimp [μ]
    rw [Measure.uniformOfFinset, Measure.map_finset_sum' hσ_meas.aemeasurable]
    simp_rw [Measure.map_smul _ hσ_meas.aemeasurable, Measure.map_dirac' hσ_meas]
    exact Fintype.sum_equiv (Equiv.neg (ι → ℤˣ)) _ _ fun _ ↦ rfl
  have hcomp : IdentDistrib (fun ε ↦ ((ε i : ℤ) : ℝ))
      ((fun ε ↦ ((ε i : ℤ) : ℝ)) ∘ σ) μ μ :=
    ⟨(measurable_from_fun_unitsInt _).aemeasurable,
      ((measurable_from_fun_unitsInt _).comp hσ_meas).aemeasurable,
      by rw [← Measure.map_map (measurable_from_fun_unitsInt _) hσ_meas, hmp.map_eq]⟩
  simpa [Function.comp_def, σ] using hcomp

private lemma integral_uniformOfFinset_units_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → ℤˣ) → ℝ) :
    ∫ ε : ι → ℤˣ, φ ε ∂(Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))) =
      𝔼 ε : ι → ℤˣ, φ ε := by
  have hsm : StronglyMeasurable φ := (measurable_from_fun_unitsInt φ).stronglyMeasurable
  rw [Measure.uniformOfFinset, integral_finsetSum_measure (fun ε _ ↦ ?_)]
  · simp only [integral_smul_measure, integral_dirac' _ _ hsm, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, Finset.card_univ, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul, Finset.mul_sum]
  · refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac' hsm eNorm_lt_top

/-- **Sharpness counterexample 1 (dropping independence).** On `ℤˣ` with uniform probability
measure, the bounded symmetric pair `X₀ ε = ε`, `X₁ ε = -ε` satisfies all hypotheses of
`integral_concave_sqrt_sum_sq_le` except independence (`¬ iIndepFun X μ`), and strictly violates
Lowther's inequality for `f = id`: `0 = lowtherConst * ∫ f(Y) < ∫ f(Z) = √2`. -/
theorem lowther_not_indep_counterexample :
    let μ : Measure ℤˣ := Measure.uniformOfFinset Finset.univ
    let X : Fin 2 → ℤˣ → ℝ := ![fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ), fun ε : ℤˣ ↦ -((ε : ℤ) : ℝ)]
    let f : ℝ → ℝ := id
    Nontrivial ℤˣ ∧ IsProbabilityMeasure μ ∧ (¬ iIndepFun X μ) ∧
      (∀ i, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ) ∧
      (∀ i ε, |X i ε| ≤ 1) ∧
      MonotoneOn f (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ f 0 = 0 ∧
      lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
  let μ : Measure ℤˣ := Measure.uniformOfFinset Finset.univ
  let X : Fin 2 → ℤˣ → ℝ := ![fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ), fun ε : ℤˣ ↦ -((ε : ℤ) : ℝ)]
  let f : ℝ → ℝ := id
  have hnt : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ ℤˣ
  have hsym_id : IdentDistrib (fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ)) (fun ε : ℤˣ ↦ -((ε : ℤ) : ℝ)) μ μ := by
    have hneg : Measure.map Neg.neg μ = μ := by
      dsimp [μ]
      rw [Measure.uniformOfFinset,
        Measure.map_finset_sum (measurable_from_unitsInt _).aemeasurable]
      simp_rw [Measure.map_smul _ (measurable_from_unitsInt _).aemeasurable,
        Measure.map_dirac' (measurable_from_unitsInt _)]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [add_comm]
    have hcomp : IdentDistrib (fun u : ℤˣ ↦ ((u : ℤ) : ℝ))
        ((fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) ∘ Neg.neg) μ μ :=
      ⟨(measurable_from_unitsInt _).aemeasurable,
        ((measurable_from_unitsInt _).comp (measurable_from_unitsInt _)).aemeasurable,
        by rw [← Measure.map_map (measurable_from_unitsInt _) (measurable_from_unitsInt _), hneg]⟩
    simpa [Function.comp_def] using hcomp
  have hsym : ∀ i : Fin 2, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ := fun i ↦ by
    fin_cases i
    · exact hsym_id
    · dsimp [X]
      have heq : (fun ε : ℤˣ ↦ -(-((ε : ℤ) : ℝ))) = fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ) := by
        ext ε; ring
      rw [heq]
      exact hsym_id.symm
  have hbdd (i : Fin 2) (ε : ℤˣ) : |X i ε| ≤ 1 := by
    have hunit : |((ε : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    fin_cases i <;> simp [X, hunit]
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun _ _ _ _ h ↦ h
  have hf_conc : ConcaveOn ℝ (Set.Ici 0) f := concaveOn_id (convex_Ici 0)
  have hf0 : f 0 = 0 := rfl
  have hlhs_val : ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ = √2 := by
    have hconst (ε : ℤˣ) : f √(∑ i : Fin 2, X i ε ^ 2) = √2 := by
      have hsq : ((ε : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
      simp [f, X, Fin.sum_univ_two, hsq]
      norm_num
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hrhs_val : ∫ ε, f |∑ i, X i ε| ∂μ = 0 := by
    have hzero (ε : ℤˣ) : f |∑ i : Fin 2, X i ε| = 0 := by
      simp [f, X, Fin.sum_univ_two]
    simp_rw [hzero, integral_zero]
  have hstrict : lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
    rw [hlhs_val, hrhs_val, mul_zero]
    exact Real.sqrt_pos.2 two_pos
  have hnot_ind : ¬ iIndepFun X μ := fun hind ↦
    not_lt_of_ge (integral_concave_sqrt_sum_sq_le hind hsym hf_mono hf_conc hf0) hstrict
  exact ⟨hnt, hprob, hnot_ind, hsym, hbdd, hf_mono, hf_conc, hf0, hstrict⟩

/-- **Sharpness counterexample 2 (dropping symmetry).** On `ℤˣ` with uniform probability measure,
the independent deterministic constants `X₀ = 1`, `X₁ = -1` satisfy all hypotheses of
`integral_concave_sqrt_sum_sq_le` except symmetry, and strictly violate Lowther's inequality for
`f = id`: `0 = lowtherConst * ∫ f(Y) < ∫ f(Z) = √2`. -/
theorem lowther_not_symm_counterexample :
    let μ : Measure ℤˣ := Measure.uniformOfFinset Finset.univ
    let X : Fin 2 → ℤˣ → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
    let f : ℝ → ℝ := id
    Nontrivial ℤˣ ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (¬ ∀ i, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ) ∧
      MonotoneOn f (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ f 0 = 0 ∧
      lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
  let μ : Measure ℤˣ := Measure.uniformOfFinset Finset.univ
  let X : Fin 2 → ℤˣ → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
  let f : ℝ → ℝ := id
  have hnt : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ ℤˣ
  have hind : iIndepFun X μ := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_
    have hconst (i : Fin 2) : ∃ c : ℝ, X i = fun _ ↦ c := by
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨-1, rfl⟩
    by_cases hall : ∀ i ∈ S, ∀ ε : ℤˣ, X i ε ∈ sets i
    · have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ε; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact fun i hi ↦ hall i hi ε
      have hR : ∀ i ∈ S, μ (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
        rw [show X i ⁻¹' sets i = Set.univ from Set.eq_univ_iff_forall.2 (hall i hi), measure_univ]
      rw [hL, measure_univ, Finset.prod_eq_one hR]
    · push Not at hall
      obtain ⟨i₀, hi₀S, ε₀, hε₀⟩ := hall
      obtain ⟨c₀, hc₀⟩ := hconst i₀
      have hmem : ∀ ε, X i₀ ε ∉ sets i₀ := fun ε ↦ by
        rw [hc₀] at hε₀ ⊢; exact hε₀
      have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ε
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀S, hmem ε⟩
      have hzero : μ (X i₀ ⁻¹' sets i₀) = 0 := by
        rw [show X i₀ ⁻¹' sets i₀ = ∅ from Set.eq_empty_iff_forall_notMem.2 hmem, measure_empty]
      rw [hL, measure_empty, Finset.prod_eq_zero hi₀S hzero]
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun _ _ _ _ h ↦ h
  have hf_conc : ConcaveOn ℝ (Set.Ici 0) f := concaveOn_id (convex_Ici 0)
  have hf0 : f 0 = 0 := rfl
  have hlhs_val : ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ = √2 := by
    have hconst (ε : ℤˣ) : f √(∑ i : Fin 2, X i ε ^ 2) = √2 := by
      simp [f, X, Fin.sum_univ_two]; norm_num
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hrhs_val : ∫ ε, f |∑ i, X i ε| ∂μ = 0 := by
    have hzero (ε : ℤˣ) : f |∑ i : Fin 2, X i ε| = 0 := by
      simp [f, X, Fin.sum_univ_two]
    simp_rw [hzero, integral_zero]
  have hstrict : lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
    rw [hlhs_val, hrhs_val, mul_zero]
    exact Real.sqrt_pos.2 two_pos
  have hnot_sym : ¬ ∀ i, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ := fun hsym ↦
    not_lt_of_ge (integral_concave_sqrt_sum_sq_le hind hsym hf_mono hf_conc hf0) hstrict
  exact ⟨hnt, hprob, hind, hnot_sym, hf_mono, hf_conc, hf0, hstrict⟩

/-- **Sharpness counterexample 3 (dropping concavity).** On the uniform probability space
`Fin 3 → ℤˣ` with i.i.d. symmetric Rademacher coordinates `X i ε = (ε i : ℝ)` and the monotone
step function `f t = if t ≤ 1 then 0 else 1` (`f 0 = 0`, non-concave),
`∫ f(Z) = 1 > lowtherConst * (1 / 4) = lowtherConst * ∫ f(Y)`. -/
theorem lowther_not_concave_counterexample :
    let μ : Measure (Fin 3 → ℤˣ) := Measure.uniformOfFinset Finset.univ
    let X : Fin 3 → (Fin 3 → ℤˣ) → ℝ := fun i ε ↦ ((ε i : ℤ) : ℝ)
    let f : ℝ → ℝ := fun t ↦ if t ≤ 1 then 0 else 1
    Nontrivial (Fin 3 → ℤˣ) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ) ∧
      MonotoneOn f (Set.Ici 0) ∧ (¬ ConcaveOn ℝ (Set.Ici 0) f) ∧ f 0 = 0 ∧
      ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ = 1 ∧
      ∫ ε, f |∑ i, X i ε| ∂μ = 1 / 4 ∧
      lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
  let μ : Measure (Fin 3 → ℤˣ) := Measure.uniformOfFinset Finset.univ
  let X : Fin 3 → (Fin 3 → ℤˣ) → ℝ := fun i ε ↦ ((ε i : ℤ) : ℝ)
  let f : ℝ → ℝ := fun t ↦ if t ≤ 1 then 0 else 1
  have hnt : Nontrivial (Fin 3 → ℤˣ) :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ -1, fun h ↦ by have h0 := congrFun h 0; revert h0; decide⟩⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ (Fin 3 → ℤˣ)
  have hind : iIndepFun X μ := iIndepFun_rademacherCube
  have hsym : ∀ i, IdentDistrib (X i) (fun ε ↦ -X i ε) μ μ := identDistrib_neg_rademacherCube
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    intro a _ b _ hab
    dsimp [f]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact zero_le_one
    · exfalso; exact ha (hab.trans hb)
    · exact le_rfl
  have hf_not_conc : ¬ ConcaveOn ℝ (Set.Ici 0) f := by
    intro hconc
    have h := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have h0 : f 0 = 0 := by simp [f]
    have h2 : f 2 = 1 := by simp [f]
    have h1 : f ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2) = 0 := by
      have : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [this]; simp [f]
    rw [h0, h2, h1] at h
    norm_num at h
  have hf0 : f 0 = 0 := by simp [f]
  have hlhs_val : ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ = 1 := by
    have hconst (ε : Fin 3 → ℤˣ) : f √(∑ i : Fin 3, X i ε ^ 2) = 1 := by
      have hsq (u : ℤˣ) : (((u : ℤ) : ℝ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
      have hsum3 : (∑ i : Fin 3, X i ε ^ 2) = 3 := by
        simp only [X, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_ofNat]
      rw [hsum3]
      have hlt : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      simp [f, not_le.2 hlt]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hrhs_val : ∫ ε, f |∑ i, X i ε| ∂μ = 1 / 4 := by
    rw [integral_uniformOfFinset_units_eq_expect, Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 3 → ℤˣ) : ℝ) = 8 := by
      have hc : Fintype.card ℤˣ = 2 := by
        rw [← Finset.card_univ, UnitsInt.univ, Finset.card_pair (by decide)]
      rw [Fintype.card_fun, hc, Fintype.card_fin]
      norm_num
    have hsum : (∑ ε : Fin 3 → ℤˣ, f |∑ i, X i ε|) = 2 := by
      let e : (Fin 3 → ℤˣ) ≃ ℤˣ × ℤˣ × ℤˣ :=
        { toFun := fun ε ↦ (ε 0, ε 1, ε 2)
          invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
          left_inv := fun ε ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨a, b, c⟩ ↦ rfl }
      have hsum_units (g : ℤˣ → ℝ) : (∑ u : ℤˣ, g u) = g 1 + g (-1) := by
        rw [UnitsInt.univ, Finset.sum_pair (by decide)]
      rw [Fintype.sum_equiv e (fun ε ↦ f |∑ i, X i ε|)
        (fun p ↦ f |((p.1 : ℤ) : ℝ) + ((p.2.1 : ℤ) : ℝ) + ((p.2.2 : ℤ) : ℝ)|) ?_]
      · simp_rw [Fintype.sum_prod_type, hsum_units]
        norm_num [f]
      · intro ε
        simp only [e, X, Equiv.coe_fn_mk, Fin.sum_univ_three]
    rw [hsum, hcard]
    norm_num
  have hstrict : lowtherConst * ∫ ε, f |∑ i, X i ε| ∂μ < ∫ ε, f √(∑ i, X i ε ^ 2) ∂μ := by
    rw [hlhs_val, hrhs_val]
    linarith [lowtherConst_lt]
  exact ⟨hnt, hprob, hind, hsym, hf_mono, hf_not_conc, hf0, hlhs_val, hrhs_val, hstrict⟩

end Witnesses

end ProbabilityTheory

end
