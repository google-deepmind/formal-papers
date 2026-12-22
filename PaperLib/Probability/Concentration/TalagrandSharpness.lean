module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sharpness Counterexamples for Talagrand's Convex-Distance Inequality

This module provides sharpness counterexamples on the Boolean hypercube showing that neither
Talagrand's convex distance (compared to Hamming distance or its square root) nor the convexity
hypothesis (for Euclidean `1`-Lipschitz functions on `[0, 1]^n`) can be dropped in Talagrand's
concentration inequality for every `t ≥ 3`.

## Main declarations

* `ProbabilityTheory.boolHalfCube`, `ProbabilityTheory.uniformBoolProdMeasure`,
  `ProbabilityTheory.realHalfCubeDist`: Boolean half-cube, uniform product Bernoulli measure,
  and Euclidean distance to the embedded half-cube.
* `ProbabilityTheory.hammingDist_violates_talagrand_of_le`,
  `ProbabilityTheory.exists_hammingDist_violates_talagrand`: quantitative and existential
  Hamming-distance sharpness counterexamples for every `t ≥ 3`.
* `ProbabilityTheory.nonconvex_lipschitz_properties_realHalfCubeDist`,
  `ProbabilityTheory.nonconvex_lipschitz_violates_talagrand_of_le`,
  `ProbabilityTheory.exists_nonconvex_lipschitz_violates_talagrand`: quantitative and existential
  non-convex `1`-Lipschitz sharpness counterexamples for every `t ≥ 3`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Sharpness Counterexamples -/

/-- The Boolean half-cube `{x ∈ Bool^{2m} | #{i | x i = true} ≤ m}` of dimension `2m`. -/
def boolHalfCube (m : ℕ) : Set (Fin (2 * m) → Bool) := {x | #{i | x i = true} ≤ m}

/-- Definitional unfolding of `boolHalfCube`. -/
theorem boolHalfCube_def (m : ℕ) : boolHalfCube m = {x | #{i | x i = true} ≤ m} := by rfl

/-- Membership characterization for `boolHalfCube`. -/
@[simp, grind =] theorem mem_boolHalfCube_iff {m : ℕ} {x : Fin (2 * m) → Bool} :
    x ∈ boolHalfCube m ↔ #{i | x i = true} ≤ m := by rfl

/-- The uniform product probability measure `Ber(1 / 2)^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def uniformBoolProdMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `uniformBoolProdMeasure`. -/
theorem uniformBoolProdMeasure_def (n : ℕ) :
    uniformBoolProdMeasure n =
      Measure.pi fun _ : Fin n ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- Euclidean distance from `x : Fin (2 * m) → ℝ` to the embedded Boolean half-cube
`{y ∈ {0, 1}^{2m} | ∑ y_i ≤ m}`. -/
noncomputable def realHalfCubeDist (m : ℕ) (x : Fin (2 * m) → ℝ) : ℝ :=
  (Finset.univ.filter fun y : Fin (2 * m) → Bool ↦ #{i | y i = true} ≤ m).inf'
    ⟨fun _ ↦ false, by simp⟩
    fun y ↦ Real.sqrt (∑ i, (x i - if y i then (1 : ℝ) else 0) ^ 2)

/-- Definitional unfolding of `realHalfCubeDist`. -/
theorem realHalfCubeDist_def (m : ℕ) (x : Fin (2 * m) → ℝ) :
    realHalfCubeDist m x =
      (Finset.univ.filter fun y : Fin (2 * m) → Bool ↦ #{i | y i = true} ≤ m).inf'
        ⟨fun _ ↦ false, by simp⟩
        fun y ↦ Real.sqrt (∑ i, (x i - if y i then (1 : ℝ) else 0) ^ 2) := by rfl

private lemma centralBinom_div_two_pow_sq_le (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec_nat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
        (Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = m + (m + 1))).symm
      have h1 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        rw [Nat.choose_succ_succ, hsym]; ring
      have h2 := Nat.add_one_mul_choose_eq (2 * m) m
      rw [hsym] at h2; rw [show 2 * (m + 1) = 2 * m + 2 by omega, h1]; linarith
    have hrec : ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1))) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      have hcast : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrec_nat
      rw [show (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring]
      field_simp [show (2 : ℝ) ^ (2 * m) ≠ 0 by positivity,
        show 2 * (m : ℝ) + 2 ≠ 0 by positivity]
      linarith
    rw [hrec, mul_pow]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith

private lemma exp_neg_sq_div_four_lt_eighth {t : ℝ} (ht : 3 ≤ t) :
    Real.exp (-(t ^ 2) / 4) < 1 / 8 := by
  have h1 : (2 : ℝ) < Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have h2 : (8 : ℝ) < Real.exp (9 / 4) := by
    rw [← show (Real.exp (3 / 4)) ^ 3 = Real.exp (9 / 4) by rw [← Real.exp_natCast_mul]; norm_num]
    nlinarith [sq_nonneg (Real.exp (3 / 4) - 2), Real.exp_pos (3 / 4)]
  rw [show Real.exp (-(t ^ 2) / 4) = (Real.exp (t ^ 2 / 4))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring, one_div]
  exact inv_strictAnti₀ (by norm_num) (h2.trans_le (Real.exp_le_exp.mpr (by nlinarith)))

private noncomputable def realBitMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_boolBit :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_realBit : IsProbabilityMeasure realBitMeasure :=
  ⟨by simp [realBitMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_uniformBoolProd (n : ℕ) :
    IsProbabilityMeasure (uniformBoolProdMeasure n) := by
  have := isProbabilityMeasure_boolBit; exact Measure.pi.instIsProbabilityMeasure _

private lemma uniformBoolProdMeasure_real_finset (n : ℕ) (S : Finset (Fin n → Bool)) :
    (uniformBoolProdMeasure n).real (S : Set (Fin n → Bool)) = (S.card : ℝ) / (2 : ℝ) ^ n := by
  have := isProbabilityMeasure_boolBit
  have hsing : ∀ x : Fin n → Bool, uniformBoolProdMeasure n {x} = ((1 / 2 : ℝ≥0∞)) ^ n := fun x ↦ by
    rw [uniformBoolProdMeasure, show ({x} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {x i}) by
      ext y; simp [funext_iff], Measure.pi_pi]
    have hterm : ∀ i : Fin n,
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) {x i} =
          1 / 2 := fun i ↦ by
      cases x i <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmeas : (uniformBoolProdMeasure n) (S : Set (Fin n → Bool)) =
      (S.card : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞)) ^ n := by
    rw [show (S : Set (Fin n → Bool)) = ⋃ x ∈ S, {x} by ext y; simp,
      measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by simp, one_div, inv_pow, div_eq_mul_inv]

private lemma card_weight_eq_choose (n r : ℕ) :
    #{x : Fin n → Bool | #{i | x i = true} = r} = Nat.choose n r := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun x ↦ by ext i; cases hx : x i <;> simp [hx]
      right_inv := fun s ↦ by ext i; simp }
  rw [show #{x : Fin n → Bool | #{i | x i = true} = r} =
      #(Finset.powersetCard r (Finset.univ : Finset (Fin n))) from
    Finset.card_bij (fun x _ ↦ e x)
      (fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                     simp [e, Finset.mem_powersetCard, hx])
      (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, by
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show Finset.univ.filter (fun i ↦ e.symm s i = true) = s from e.apply_symm_apply s, hs],
        e.apply_symm_apply s⟩),
    Finset.card_powersetCard, Finset.card_fin]

private lemma card_true_le_add_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    #{i | x i = true} ≤ #{i | y i = true} + hammingDist x y := by
  rw [hammingDist]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  exact if hxy : x i = y i then Or.inl (hxy ▸ hi) else Or.inr hxy

private lemma bool_halfCube_symm_counts (m : ℕ) :
    2 * #{x : Fin (2 * m) → Bool | m < #{i | x i = true}} + Nat.choose (2 * m) m = 2 ^ (2 * m) ∧
    #{x : Fin (2 * m) → Bool | #{i | x i = true} ≤ m} =
      #{x : Fin (2 * m) → Bool | m < #{i | x i = true}} + Nat.choose (2 * m) m := by
  let w : (Fin (2 * m) → Bool) → ℕ := fun x ↦ #{i | x i = true}
  let flip : (Fin (2 * m) → Bool) ≃ (Fin (2 * m) → Bool) :=
    { toFun := fun x i ↦ !(x i), invFun := fun x i ↦ !(x i)
      left_inv := fun x ↦ by ext i; simp, right_inv := fun x ↦ by ext i; simp }
  have hflip_w : ∀ x, w (flip x) + w x = 2 * m := fun x ↦ by
    have hd : Disjoint (Finset.univ.filter fun i ↦ flip x i = true)
        (Finset.univ.filter fun i ↦ x i = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [flip, h2] at h1
    have hu : (Finset.univ.filter fun i ↦ flip x i = true) ∪
        (Finset.univ.filter fun i ↦ x i = true) = Finset.univ := by
      ext i; cases hx : x i <;> simp [flip, hx]
    dsimp only [w]; rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hlt_eq_gt : #{x : Fin (2 * m) → Bool | w x < m} = #{x : Fin (2 * m) → Bool | m < w x} :=
    Finset.card_bij (fun x _ ↦ flip x)
      (fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                     have := hflip_w x; omega)
      (fun _ _ _ _ h ↦ flip.injective h)
      (fun y hy ↦ ⟨flip y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                              have := hflip_w y; omega, flip.apply_symm_apply y⟩)
  have hle_split : #{x : Fin (2 * m) → Bool | w x ≤ m} =
      #{x : Fin (2 * m) → Bool | w x < m} + #{x : Fin (2 * m) → Bool | w x = m} := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext x; simp; omega
  have htot : #{x : Fin (2 * m) → Bool | w x ≤ m} +
      #{x : Fin (2 * m) → Bool | m < w x} = 2 ^ (2 * m) := by
    have hu : (Finset.univ.filter fun x : Fin (2 * m) → Bool ↦ w x ≤ m) ∪
        (Finset.univ.filter fun x : Fin (2 * m) → Bool ↦ m < w x) = Finset.univ := by
      ext x; simp; omega
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      hu, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hSeq : #{x : Fin (2 * m) → Bool | w x = m} = Nat.choose (2 * m) m :=
    card_weight_eq_choose (2 * m) m
  dsimp only [w] at hlt_eq_gt hle_split htot hSeq
  exact ⟨by omega, by omega⟩

private lemma bool_halfCube_ge_half (m : ℕ) :
    1 / 2 ≤ (uniformBoolProdMeasure (2 * m)).real (boolHalfCube m) := by
  obtain ⟨htot, hle⟩ := bool_halfCube_symm_counts m
  rw [show boolHalfCube m =
      ((Finset.univ.filter fun x : Fin (2 * m) → Bool ↦ #{i | x i = true} ≤ m) : Set _) by
    ext x; simp, uniformBoolProdMeasure_real_finset, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hreal : (2 : ℝ) ^ (2 * m) ≤
      2 * (#{x : Fin (2 * m) → Bool | #{i | x i = true} ≤ m} : ℝ) := by
    exact_mod_cast (by omega : 2 ^ (2 * m) ≤ 2 * #{x : Fin (2 * m) → Bool | #{i | x i = true} ≤ m})
  linarith

private lemma bool_halfCube_tail_ge_quarter (m k : ℕ) (hm : 16 * (k + 1) ^ 2 ≤ 2 * m + 1) :
    1 / 4 ≤ (uniformBoolProdMeasure (2 * m)).real {x | m + k < #{i | x i = true}} := by
  obtain ⟨htot, _⟩ := bool_halfCube_symm_counts m
  let S_hi := Finset.univ.filter fun x : Fin (2 * m) → Bool ↦ m + k < #{i | x i = true}
  let S_band := Finset.univ.filter fun x : Fin (2 * m) → Bool ↦
    m < #{i | x i = true} ∧ #{i | x i = true} ≤ m + k
  have hgt_split : #{x : Fin (2 * m) → Bool | m < #{i | x i = true}} = S_band.card + S_hi.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext x; simp; omega
  have hband_le : S_band.card ≤ k * Nat.choose (2 * m) m := by
    have hsub : S_band ⊆ (Finset.Icc (m + 1) (m + k)).biUnion
        (fun r ↦ Finset.univ.filter fun x : Fin (2 * m) → Bool ↦ #{i | x i = true} = r) :=
      fun x hx ↦ by
        simp only [S_band, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_biUnion.mpr ⟨#{i | x i = true}, Finset.mem_Icc.mpr ⟨by omega, hx.2⟩,
          by simp⟩
    calc S_band.card
        ≤ ∑ r ∈ Finset.Icc (m + 1) (m + k), #{x : Fin (2 * m) → Bool | #{i | x i = true} = r} :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.Icc (m + 1) (m + k), Nat.choose (2 * m) r :=
          Finset.sum_congr rfl fun r _ ↦ card_weight_eq_choose (2 * m) r
      _ ≤ ∑ _r ∈ Finset.Icc (m + 1) (m + k), Nat.choose (2 * m) m :=
          Finset.sum_le_sum fun r _ ↦ by
            simpa [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] using
              Nat.choose_le_middle r (2 * m)
      _ = k * Nat.choose (2 * m) m := by
          simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  set c : ℝ := (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)
  have hc_lt : c ≤ 1 / (4 * ((k : ℝ) + 1)) := by
    have hm_real : (16 : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    have hc_sq : c ^ 2 ≤ (1 / (4 * ((k : ℝ) + 1))) ^ 2 :=
      (centralBinom_div_two_pow_sq_le m).trans <| by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 0 ≤ c := by positivity
    have : (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) + 1)) := by positivity
    nlinarith [sq_nonneg (c - 1 / (4 * ((k : ℝ) + 1)))]
  rw [show ({x : Fin (2 * m) → Bool | m + k < #{i | x i = true}} : Set _) = (S_hi : Set _) by
    ext x; simp [S_hi], uniformBoolProdMeasure_real_finset]
  have hnat : (2 : ℝ) * ((S_band.card : ℝ) + (S_hi.card : ℝ)) + (Nat.choose (2 * m) m : ℝ) =
      (2 : ℝ) ^ (2 * m) := by exact_mod_cast (by omega :
    2 * (S_band.card + S_hi.card) + Nat.choose (2 * m) m = 2 ^ (2 * m))
  have hband_real : (S_band.card : ℝ) ≤ (k : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast hband_le
  have hhi_lb : (S_hi.card : ℝ) / (2 : ℝ) ^ (2 * m) ≥ 1 / 2 - ((k : ℝ) + 1 / 2) * c := by
    simp only [c]; field_simp [hpow_pos.ne']; linarith
  have hkc : ((k : ℝ) + 1 / 2) * c ≤ 1 / 4 :=
    ((by nlinarith [show (0 : ℝ) ≤ c by positivity] :
        ((k : ℝ) + 1 / 2) * c ≤ ((k : ℝ) + 1) * c).trans
      (mul_le_mul_of_nonneg_left hc_lt (by positivity))).trans_eq
      (by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity])
  linarith

/-- **Sharpness Counterexample 1 (quantitative, universal in `m`)**: for every `t ≥ 3` and every
`m ≥ 50 * (⌊t^2⌋ + 1)^2`, both the Hamming distance and its square root violate Talagrand's
dimension-free exponential concentration inequality on the half-cube `boolHalfCube m` under
`uniformBoolProdMeasure (2 * m)`. -/
theorem hammingDist_violates_talagrand_of_le {t : ℝ} (ht : 3 ≤ t) {m : ℕ}
    (hm : 50 * (Nat.floor (t ^ 2) + 1) ^ 2 ≤ m) :
    Real.exp (-(t ^ 2) / 4) <
      (uniformBoolProdMeasure (2 * m)).real (boolHalfCube m) *
        (uniformBoolProdMeasure (2 * m)).real
          {x | ∀ y ∈ boolHalfCube m, t < Real.sqrt (hammingDist x y : ℝ)} ∧
    (uniformBoolProdMeasure (2 * m)).real (boolHalfCube m) *
        (uniformBoolProdMeasure (2 * m)).real
          {x | ∀ y ∈ boolHalfCube m, t < Real.sqrt (hammingDist x y : ℝ)} ≤
      (uniformBoolProdMeasure (2 * m)).real (boolHalfCube m) *
        (uniformBoolProdMeasure (2 * m)).real
          {x | ∀ y ∈ boolHalfCube m, t < (hammingDist x y : ℝ)} := by
  have := isProbabilityMeasure_uniformBoolProd (2 * m)
  set k : ℕ := Nat.floor (t ^ 2)
  have hsub_sqrt : {x : Fin (2 * m) → Bool | m + k < #{i | x i = true}} ⊆
      {x | ∀ y ∈ boolHalfCube m, t < Real.sqrt (hammingDist x y : ℝ)} := by
    intro x hx y hy
    have hcard := card_true_le_add_hammingDist x y
    have hy' : #{i | y i = true} ≤ m := hy
    have hx' : m + k < #{i | x i = true} := hx
    have hlt : t ^ 2 < (hammingDist x y : ℝ) := (Nat.lt_floor_add_one (t ^ 2)).trans_le
      (by exact_mod_cast (by omega : k + 1 ≤ hammingDist x y))
    exact (Real.lt_sqrt (by linarith)).mpr hlt
  have hsub_lin :
      {x : Fin (2 * m) → Bool | ∀ y ∈ boolHalfCube m, t < Real.sqrt (hammingDist x y : ℝ)} ⊆
      {x | ∀ y ∈ boolHalfCube m, t < (hammingDist x y : ℝ)} := fun x hx y hy ↦ by
    have hsq : t ^ 2 < (hammingDist x y : ℝ) := (Real.lt_sqrt (by linarith)).mp (hx y hy)
    nlinarith
  have hhalf := bool_halfCube_ge_half m
  have htail := (bool_halfCube_tail_ge_quarter m k (by omega)).trans (measureReal_mono hsub_sqrt)
  have h1 : (1 / 8 : ℝ) ≤ (uniformBoolProdMeasure (2 * m)).real (boolHalfCube m) *
      (uniformBoolProdMeasure (2 * m)).real
        {x | ∀ y ∈ boolHalfCube m, t < Real.sqrt (hammingDist x y : ℝ)} := by nlinarith
  exact ⟨(exp_neg_sq_div_four_lt_eighth ht).trans_le h1,
    mul_le_mul_of_nonneg_left (measureReal_mono hsub_lin) measureReal_nonneg⟩

/-- **Sharpness Counterexample 1**: replacing Talagrand's convex distance by the Hamming distance
(or even the square root of the Hamming distance) violates Talagrand's exponential concentration
inequality on the Boolean hypercube for every `t ≥ 3`. -/
theorem exists_hammingDist_violates_talagrand {t : ℝ} (ht : 3 ≤ t) :
    ∃ n > 0, ∃ A : Set (Fin n → Bool), MeasurableSet A ∧
      Real.exp (-(t ^ 2) / 4) <
        (Measure.pi (fun _ : Fin n ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)).real A *
        (Measure.pi (fun _ : Fin n ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)).real
          {x | ∀ y ∈ A, t < (hammingDist x y : ℝ)} ∧
      Real.exp (-(t ^ 2) / 4) <
        (Measure.pi (fun _ : Fin n ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)).real A *
        (Measure.pi (fun _ : Fin n ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)).real
          {x | ∀ y ∈ A, t < Real.sqrt (hammingDist x y : ℝ)} := by
  let m : ℕ := 50 * (Nat.floor (t ^ 2) + 1) ^ 2
  have ⟨h1, h2⟩ := hammingDist_violates_talagrand_of_le ht (m := m) le_rfl
  exact ⟨2 * m, by positivity, boolHalfCube m, (Set.toFinite _).measurableSet, h1.trans_le h2, h1⟩

private lemma euclid_dist_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    Real.sqrt (∑ i, (x i - z i) ^ 2) ≤
      Real.sqrt (∑ i, (x i - y i) ^ 2) + Real.sqrt (∑ i, (y i - z i) ^ 2) := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hsum : ∑ i, (x i - z i) ^ 2 =
      (∑ i, (x i - y i) ^ 2) + 2 * (∑ i, (x i - y i) * (y i - z i)) + (∑ i, (y i - z i) ^ 2) := by
    have hterm : ∀ i, (x i - z i) ^ 2 =
        (x i - y i) ^ 2 + (2 * ((x i - y i) * (y i - z i)) + (y i - z i) ^ 2) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i - y i) (fun i ↦ y i - z i)
  have hsq1 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x i - y i))
  have hsq2 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (y i - z i))
  nlinarith

private lemma realBitMeasure_pi_real_eq (n : ℕ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ realBitMeasure).real S =
      (uniformBoolProdMeasure n).real
        ((fun (x : Fin n → Bool) (i : Fin n) ↦ if x i then (1 : ℝ) else 0) ⁻¹' S) := by
  have := isProbabilityMeasure_boolBit
  have := isProbabilityMeasure_realBit
  have hcoord : MeasurePreserving (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      realBitMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs]
    simp only [realBitMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (Measurable.of_discrete hs), Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> simp [h0, h1, add_comm]
  have hmp := MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin n ↦ hcoord)
  rw [Measure.real, Measure.real, uniformBoolProdMeasure, hmp.measure_preimage hS.nullMeasurableSet]

private lemma continuous_realHalfCubeDist (m : ℕ) : Continuous (realHalfCubeDist m) := by
  have hgen : ∀ (s : Finset (Fin (2 * m) → Bool)) (hs : s.Nonempty),
      Continuous (fun x : Fin (2 * m) → ℝ ↦
        s.inf' hs fun y ↦ Real.sqrt (∑ i, (x i - if y i then (1 : ℝ) else 0) ^ 2)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton y => simp only [Finset.inf'_singleton]; fun_prop
    | cons y s hys hs ih => simp only [Finset.inf'_cons hs]; exact Continuous.min (by fun_prop) ih
  exact hgen _ _

/-- **Sharpness Counterexample 2 (properties for every `m ≥ 1`)**: for every `m ≥ 1`,
`realHalfCubeDist m` is measurable, globally Euclidean `1`-Lipschitz, **non-convex on
`[0, 1]^{2m}`**, and has median `0` under the uniform product Bernoulli measure on `{0, 1}^{2m}`. -/
theorem nonconvex_lipschitz_properties_realHalfCubeDist {m : ℕ} (hm : 1 ≤ m) :
    Measurable (realHalfCubeDist m) ∧
    (∀ x y : Fin (2 * m) → ℝ,
      |realHalfCubeDist m x - realHalfCubeDist m y| ≤ Real.sqrt (∑ i, (x i - y i) ^ 2)) ∧
    ¬ ConvexOn ℝ (Set.univ.pi fun _ : Fin (2 * m) ↦ Set.Icc (0 : ℝ) 1)
      (realHalfCubeDist m) ∧
    1 / 2 ≤ (Measure.pi (fun _ : Fin (2 * m) ↦
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
        {x | realHalfCubeDist m x ≤ 0} ∧
    1 / 2 ≤ (Measure.pi (fun _ : Fin (2 * m) ↦
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
        {x | 0 ≤ realHalfCubeDist m x} := by
  have := isProbabilityMeasure_realBit
  have := isProbabilityMeasure_uniformBoolProd (2 * m)
  let embVec : (Fin (2 * m) → Bool) → (Fin (2 * m) → ℝ) := fun x i ↦ if x i then 1 else 0
  let A_bool : Finset (Fin (2 * m) → Bool) := Finset.univ.filter fun x ↦ #{i | x i = true} ≤ m
  have hA_ne : A_bool.Nonempty := ⟨fun _ ↦ false, by simp [A_bool]⟩
  have hf_meas : Measurable (realHalfCubeDist m) := (continuous_realHalfCubeDist m).measurable
  refine ⟨hf_meas, ?_, ?_, ?_, ?_⟩
  · have hlip_one : ∀ x x' : Fin (2 * m) → ℝ,
        realHalfCubeDist m x - realHalfCubeDist m x' ≤ Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
      fun x x' ↦ by
        obtain ⟨y, hy, hy_eq⟩ := Finset.exists_mem_eq_inf' hA_ne
          (fun y ↦ Real.sqrt (∑ i, (x' i - embVec y i) ^ 2))
        have hle : realHalfCubeDist m x ≤ Real.sqrt (∑ i, (x i - embVec y i) ^ 2) :=
          Finset.inf'_le _ hy
        have htri := euclid_dist_triangle x x' (embVec y)
        change realHalfCubeDist m x -
          A_bool.inf' hA_ne (fun y ↦ Real.sqrt (∑ i, (x' i - embVec y i) ^ 2)) ≤ _
        linarith
    intro x x'
    have hsymm : Real.sqrt (∑ i, (x' i - x i) ^ 2) = Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact abs_le.mpr ⟨by linarith [hlip_one x' x], hlip_one x x'⟩
  · intro hconv
    let e : Fin (2 * m) → (Fin (2 * m) → ℝ) := fun j ↦ embVec (fun i ↦ decide (i = j))
    have he_prop : ∀ j : Fin (2 * m),
        e j ∈ Set.univ.pi (fun _ : Fin (2 * m) ↦ Set.Icc (0 : ℝ) 1) ∧
        realHalfCubeDist m (e j) ≤ 0 := fun j ↦ by
      have hbj : (fun i : Fin (2 * m) ↦ decide (i = j)) ∈ A_bool := by
        simp [A_bool, Finset.filter_eq', hm]
      refine ⟨fun i _ ↦ by by_cases h : i = j <;> simp [e, embVec, h],
        (Finset.inf'_le (f := fun y ↦ Real.sqrt (∑ i, (e j i - embVec y i) ^ 2))
          hbj).trans_eq (by simp [e])⟩
    let i0 : Fin (2 * m) := ⟨0, by omega⟩
    let i1 : Fin (2 * m) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    let z : Fin (2 * m) → ℝ := (1 / 2 : ℝ) • e i0 + (1 / 2 : ℝ) • e i1
    have hz_le : realHalfCubeDist m z ≤ 0 := by
      have hc := hconv.2 (he_prop i0).1 (he_prop i1).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hc; linarith [(he_prop i0).2, (he_prop i1).2]
    have hz_ge : Real.sqrt (1 / 2 : ℝ) ≤ realHalfCubeDist m z := by
      refine Finset.le_inf' hA_ne _ fun y _ ↦ Real.sqrt_le_sqrt ?_
      calc (1 / 2 : ℝ) = (z i0 - embVec y i0) ^ 2 + (z i1 - embVec y i1) ^ 2 := by
            cases hy0 : y i0 <;> cases hy1 : y i1 <;>
              simp [z, e, embVec, hi01, hi01.symm, hy0, hy1] <;> norm_num
        _ = ∑ i ∈ ({i0, i1} : Finset (Fin (2 * m))), (z i - embVec y i) ^ 2 := by
            rw [Finset.sum_pair hi01]
        _ ≤ ∑ i, (z i - embVec y i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
  · have hpre_le : boolHalfCube m ⊆ embVec ⁻¹' {x | realHalfCubeDist m x ≤ 0} := fun x hx ↦ by
      change realHalfCubeDist m (embVec x) ≤ 0
      exact (Finset.inf'_le (f := fun y ↦ Real.sqrt (∑ i, (embVec x i - embVec y i) ^ 2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show #{i | x i = true} ≤ m from hx⟩)).trans_eq
        (by simp)
    change 1 / 2 ≤ (Measure.pi fun _ : Fin (2 * m) ↦ realBitMeasure).real
      {x | realHalfCubeDist m x ≤ 0}
    rw [realBitMeasure_pi_real_eq (2 * m) (measurableSet_le hf_meas measurable_const)]
    exact (bool_halfCube_ge_half m).trans (measureReal_mono hpre_le)
  · have huniv : {x | (0 : ℝ) ≤ realHalfCubeDist m x} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Finset.le_inf' hA_ne _ fun _ _ ↦ Real.sqrt_nonneg _
    change 1 / 2 ≤ (Measure.pi fun _ : Fin (2 * m) ↦ realBitMeasure).real
      {x | 0 ≤ realHalfCubeDist m x}
    rw [huniv, probReal_univ]; norm_num

/-- **Sharpness Counterexample 2 (quantitative, universal in `m`)**: for every `t ≥ 3` and every
`m ≥ 50 * (⌊t^2⌋ + 1)^2`, the non-convex `1`-Lipschitz distance `realHalfCubeDist m` violates
Talagrand's median tail bound `P(t ≤ f) ≤ 2 * exp (-(t ^ 2) / 4)`. -/
theorem nonconvex_lipschitz_violates_talagrand_of_le {t : ℝ} (ht : 3 ≤ t) {m : ℕ}
    (hm : 50 * (Nat.floor (t ^ 2) + 1) ^ 2 ≤ m) :
    2 * Real.exp (-(t ^ 2) / 4) <
      (Measure.pi (fun _ : Fin (2 * m) ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
          {x | t ≤ realHalfCubeDist m x} := by
  have := isProbabilityMeasure_realBit
  have := isProbabilityMeasure_uniformBoolProd (2 * m)
  let embVec : (Fin (2 * m) → Bool) → (Fin (2 * m) → ℝ) := fun x i ↦ if x i then 1 else 0
  set k : ℕ := Nat.floor (t ^ 2)
  change 2 * Real.exp (-(t ^ 2) / 4) <
    (Measure.pi fun _ : Fin (2 * m) ↦ realBitMeasure).real {x | t ≤ realHalfCubeDist m x}
  rw [realBitMeasure_pi_real_eq (2 * m)
    (measurableSet_le measurable_const (continuous_realHalfCubeDist m).measurable)]
  have hpre_hi : {x : Fin (2 * m) → Bool | m + k < #{i | x i = true}} ⊆
      embVec ⁻¹' {x | t ≤ realHalfCubeDist m x} := fun x hx ↦ by
    change t ≤ realHalfCubeDist m (embVec x)
    refine Finset.le_inf' _ _ fun y hy ↦ ?_
    have hsq_eq : ∑ i, (embVec x i - embVec y i) ^ 2 = (hammingDist x y : ℝ) := by
      rw [hammingDist, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        cases hx_i : x i <;> cases hy_i : y i <;> simp [embVec, hx_i, hy_i]
    rw [hsq_eq]
    have hcard := card_true_le_add_hammingDist x y
    have hy' : #{i | y i = true} ≤ m := (Finset.mem_filter.mp hy).2
    have hx' : m + k < #{i | x i = true} := hx
    have hdist_ge : t ^ 2 ≤ (hammingDist x y : ℝ) := (Nat.lt_floor_add_one (t ^ 2)).le.trans
      (by exact_mod_cast (by omega : k + 1 ≤ hammingDist x y))
    exact (Real.le_sqrt (by linarith) (Nat.cast_nonneg _)).mpr hdist_ge
  have htail := (bool_halfCube_tail_ge_quarter m k (by omega)).trans (measureReal_mono hpre_hi)
  linarith [exp_neg_sq_div_four_lt_eighth ht]

/-- **Sharpness Counterexample 2**: dropping convexity breaks Talagrand's convex Lipschitz
concentration inequality. For every `t ≥ 3`, there exist `n > 0`, a product of symmetric
Bernoulli probability measures supported on `[0, 1]`, and a measurable globally Euclidean
`1`-Lipschitz non-convex function `f : (Fin n → ℝ) → ℝ` with median `0` such that
`2 * exp (-(t ^ 2) / 4) < P(t ≤ f)`. -/
theorem exists_nonconvex_lipschitz_violates_talagrand {t : ℝ} (ht : 3 ≤ t) :
    ∃ n > 0, ∃ f : (Fin n → ℝ) → ℝ,
      Measurable f ∧
      (∀ x y : Fin n → ℝ, |f x - f y| ≤ Real.sqrt (∑ i, (x i - y i) ^ 2)) ∧
      ¬ ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) f ∧
      1 / 2 ≤ (Measure.pi (fun _ : Fin n ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
          {x | f x ≤ 0} ∧
      1 / 2 ≤ (Measure.pi (fun _ : Fin n ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
          {x | 0 ≤ f x} ∧
      2 * Real.exp (-(t ^ 2) / 4) < (Measure.pi (fun _ : Fin n ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))).real
          {x | t ≤ f x} := by
  let m : ℕ := 50 * (Nat.floor (t ^ 2) + 1) ^ 2
  have ⟨hmeas, hlip, hnc, hle, hge⟩ :=
    nonconvex_lipschitz_properties_realHalfCubeDist (m := m) (Nat.succ_le_of_lt (by positivity))
  exact ⟨2 * m, by positivity, realHalfCubeDist m, hmeas, hlip, hnc, hle, hge,
    nonconvex_lipschitz_violates_talagrand_of_le ht le_rfl⟩

end ProbabilityTheory
