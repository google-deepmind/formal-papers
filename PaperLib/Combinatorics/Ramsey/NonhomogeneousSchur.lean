module

public import PaperLib.Combinatorics.Ramsey.RadoNumber
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical and Zero-Sum Rado Numbers for Nonhomogeneous Schur Equations and Strict 3-APs

This module establishes exact `2`-color Rado numbers and `3`-color zero-sum Rado properties for the
family of nonhomogeneous Schur equations `x + y - z = d` (`d ∈ ℤ`) over `ℕ+`, together with the
exact `2`-color Rado number, `(ℤ/3ℤ)`-zero-sum Rado number, and Erdős–Ginzburg–Ziv property for
strict `3`-term arithmetic progressions `x + y = 2z` (`x < y`).

## Main declarations

- `Combinatorics.radoNumber_nonhomogSchur_of_nonpos`,
  `Combinatorics.exists_radoNumber_nonhomogSchur_of_nonpos`,
  `Combinatorics.radoNumber_schur_two`: exact `2`-color Rado number `5 - 4d` for `x + y - z = d`
  when `d ≤ 0`, and classical Schur evaluation `R(x + y - z = 0, 2) = 5` (Landman and Robertson,
  *Ramsey Theory on the Integers*, AMS, 2015).
- `Combinatorics.radoNumber_nonhomogSchur_of_pos`,
  `Combinatorics.exists_radoNumber_nonhomogSchur_of_pos`: exact `2`-color Rado number
  `d - ⌈d / 5⌉ + 1` for `x + y - z = d` when `d > 0` (Landman and Robertson, *Ramsey Theory on the
  Integers*, AMS, 2015).
- `Combinatorics.zeroSumRadoNumber_schur_three`, `Combinatorics.not_admitsEGZ_schur`,
  `Combinatorics.zeroSumRadoNumber_nonhomogSchur_ne_top`: exact evaluation
  `R(x + y - z = 0, ℤ/3ℤ) = 10`, failure of the Erdős–Ginzburg–Ziv property for the homogeneous
  Schur equation, and finiteness `R(x + y - z = d, ℤ/3ℤ) < ∞` for all `d ∈ ℤ` (Robertson, *J.
  Comb. Number Theory* 10, 2018, 51–62; Robertson, *J. Comb.* 11, 2020, 231–248).
- `Combinatorics.strictArithProgThreeSolSet`,
  `Combinatorics.radoNumber_strictArithProgThreeSolSet_two`,
  `Combinatorics.zeroSumRadoNumber_strictArithProgThreeSolSet_three`,
  `Combinatorics.admitsEGZ_strictArithProgThreeSolSet`: solution set of strict `3`-term arithmetic
  progressions `x + y = 2z` (`x < y`), exact evaluations `R(AP(3), 2) = R(AP(3), ℤ/3ℤ) = 9`, and
  its Erdős–Ginzburg–Ziv property.

## References

* Mario Huicochea, Amanda Montejano, *Erd\H{o}s-Ginzburg-Ziv type generalizations for linear
  equations and linear inequalities in three variables*, arXiv:2109.07539 (2021) (source
  licensed under CC0 1.0).
-/

public section

namespace Combinatorics

/-! ### 1. Five-Point Forcing and `2`-Color Nonhomogeneous Schur Numbers for `d ≤ 0` -/

section NonposSchur

private lemma mem_nonhomogSchur_iff {n : ℕ} {d : ℤ}
    {x : Fin 3 → {k : ℕ // 1 ≤ k ∧ k ≤ n}} :
    toPNatVec x ∈ linearEqSolSet ![1, 1, -1] d ↔
      ((x 0).val : ℤ) + ((x 1).val : ℤ) - ((x 2).val : ℤ) = d := by
  rw [mem_linearEqSolSet_iff, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, coe_toPNatVec_apply]
  omega

private lemma isMonoTuple_vec3 {α κ : Type*} {χ : α → κ} {a b c : α}
    (hab : χ a = χ b) (hac : χ a = χ c) : IsMonoTuple χ ![a, b, c] := by
  refine isMonoTuple_iff.mpr ⟨χ a, fun i ↦ ?_⟩
  fin_cases i
  · rfl
  · exact hab.symm
  · exact hac.symm

private lemma isMonoTuple_fin_two_iff_pred {α : Type*} {P : α → Prop} [DecidablePred P]
    {x : Fin 3 → α}
    (h : IsMonoTuple (fun a ↦ if P a then (1 : Fin 2) else 0) x) :
    (¬ P (x 0) ∧ ¬ P (x 1) ∧ ¬ P (x 2)) ∨ (P (x 0) ∧ P (x 1) ∧ P (x 2)) := by
  obtain ⟨c, hc⟩ := isMonoTuple_iff.mp h
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  fin_cases c
  · left
    simp only [Fin.zero_eta, ite_eq_right_iff, one_ne_zero, imp_false] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · right
    simp only [Fin.mk_one, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at h0 h1 h2
    exact ⟨h0, h1, h2⟩

private lemma eq_of_ne_fin_two {a b c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) : c = a := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hab' : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hcb' : c.val ≠ b.val := fun h ↦ hcb (Fin.ext h)
  omega

private lemma five_point_forcing_fin_two {α : Type*} (χ : α → Fin 2) (u₁ u₂ u₃ u₄ u₅ : α) :
    IsMonoTuple χ ![u₁, u₁, u₂] ∨ IsMonoTuple χ ![u₂, u₂, u₄] ∨
      IsMonoTuple χ ![u₁, u₄, u₅] ∨ IsMonoTuple χ ![u₂, u₃, u₅] ∨
      IsMonoTuple χ ![u₁, u₃, u₄] := by
  by_cases h12 : χ u₁ = χ u₂
  · exact Or.inl (isMonoTuple_vec3 rfl h12)
  · by_cases h24 : χ u₂ = χ u₄
    · exact Or.inr (Or.inl (isMonoTuple_vec3 rfl h24))
    · have h41 : χ u₄ = χ u₁ := eq_of_ne_fin_two h12 (fun e ↦ h24 e.symm)
      by_cases h15 : χ u₁ = χ u₅
      · exact Or.inr (Or.inr (Or.inl (isMonoTuple_vec3 h41.symm h15)))
      · have h52 : χ u₅ = χ u₂ := eq_of_ne_fin_two (fun e ↦ h12 e.symm) (fun e ↦ h15 e.symm)
        by_cases h13 : χ u₁ = χ u₃
        · exact Or.inr (Or.inr (Or.inr (Or.inr (isMonoTuple_vec3 h13 h41.symm))))
        · have h32 : χ u₃ = χ u₂ := eq_of_ne_fin_two (fun e ↦ h12 e.symm) (fun e ↦ h13 e.symm)
          exact Or.inr (Or.inr (Or.inr (Or.inl (isMonoTuple_vec3 h32.symm h52.symm))))

private lemma hasMonoSolAt_nonhomogSchur_nonpos (m : ℕ) :
    HasMonoSolAt (linearEqSolSet ![1, 1, -1] (-(m : ℤ))) 2 (4 * m + 5) := by
  rw [hasMonoSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  let u₁ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * m + 5} := ⟨1, by omega, by omega⟩
  let u₂ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * m + 5} := ⟨m + 2, by omega, by omega⟩
  let u₃ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * m + 5} := ⟨2 * m + 3, by omega, by omega⟩
  let u₄ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * m + 5} := ⟨3 * m + 4, by omega, by omega⟩
  let u₅ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * m + 5} := ⟨4 * m + 5, by omega, by omega⟩
  rcases five_point_forcing_fin_two χ u₁ u₂ u₃ u₄ u₅ with h | h | h | h | h
  · exact ⟨![u₁, u₁, u₂], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₂]; omega), h⟩
  · exact ⟨![u₂, u₂, u₄], mem_nonhomogSchur_iff.mpr (by dsimp [u₂, u₄]; omega), h⟩
  · exact ⟨![u₁, u₄, u₅], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₄, u₅]; omega), h⟩
  · exact ⟨![u₂, u₃, u₅], mem_nonhomogSchur_iff.mpr (by dsimp [u₂, u₃, u₅]; omega), h⟩
  · exact ⟨![u₁, u₃, u₄], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₃, u₄]; omega), h⟩

private lemma not_hasMonoSolAt_nonhomogSchur_nonpos (m : ℕ) :
    ¬ HasMonoSolAt (linearEqSolSet ![1, 1, -1] (-(m : ℤ))) 2 (4 * m + 4) := by
  rw [hasMonoSolAt_iff]
  rintro ⟨_, hsol⟩
  obtain ⟨x, hxS, hxM⟩ :=
    hsol (fun k ↦ if m + 2 ≤ k.val ∧ k.val ≤ 3 * m + 3 then (1 : Fin 2) else 0)
  rw [mem_nonhomogSchur_iff] at hxS
  have h0b := (x 0).property; have h1b := (x 1).property; have h2b := (x 2).property
  rcases isMonoTuple_fin_two_iff_pred hxM with ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ <;> omega

/-- Exact `2`-color Rado number for the nonhomogeneous Schur equation `x + y - z = d` when `d ≤ 0`:
`R(x + y - z = d, 2) = 5 - 4d`. -/
theorem radoNumber_nonhomogSchur_of_nonpos {d : ℤ} (hd : d ≤ 0) :
    radoNumber (linearEqSolSet ![1, 1, -1] d) 2 = ((5 - 4 * d).toNat : ℕ∞) := by
  let m : ℕ := (-d).toNat
  have hd_eq : d = -(m : ℤ) := by omega
  have hN_eq : (5 - 4 * d).toNat = 4 * m + 5 := by omega
  rw [hN_eq, hd_eq, radoNumber_eq_coe_iff_of_two_le (by omega)]
  exact ⟨hasMonoSolAt_nonhomogSchur_nonpos m, not_hasMonoSolAt_nonhomogSchur_nonpos m⟩

/-- Positive-integer witness formulation of the `2`-color Rado number for `x + y - z = d` when
`d ≤ 0`. -/
theorem exists_radoNumber_nonhomogSchur_of_nonpos {d : ℤ} (hd : d ≤ 0) :
    ∃ R : ℕ, 1 ≤ R ∧ (R : ℤ) = 5 - 4 * d ∧
      radoNumber (linearEqSolSet ![1, 1, -1] d) 2 = (R : ℕ∞) :=
  ⟨(5 - 4 * d).toNat, by omega, by omega, radoNumber_nonhomogSchur_of_nonpos hd⟩

/-- Classical `2`-color Schur theorem in Rado-number form: `R(x + y - z = 0, 2) = 5`. -/
theorem radoNumber_schur_two :
    radoNumber (linearEqSolSet ![1, 1, -1] 0) 2 = 5 := by
  simpa using radoNumber_nonhomogSchur_of_nonpos (le_refl (0 : ℤ))

end NonposSchur

/-! ### 2. Exact `2`-Color Nonhomogeneous Schur Numbers for `0 < d` -/

section PosSchur

private lemma ceil_div_five (d : ℤ) :
    ⌈(d : ℚ) / 5⌉ = (d - 1) / 5 + 1 := by
  set q : ℤ := (d - 1) / 5
  set r : ℤ := (d - 1) % 5 + 1
  have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr5 : (r : ℚ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
  have hd_rat : (d : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast (show d = 5 * q + r by omega)
  rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

private lemma hasMonoSolAt_nonhomogSchur_pos (q r : ℕ) (hr1 : 1 ≤ r) :
    HasMonoSolAt (linearEqSolSet ![1, 1, -1] (5 * (q : ℤ) + (r : ℤ))) 2 (4 * q + r) := by
  rw [hasMonoSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  let u₁ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * q + r} := ⟨4 * q + r, by omega, by omega⟩
  let u₂ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * q + r} := ⟨3 * q + r, by omega, by omega⟩
  let u₃ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * q + r} := ⟨2 * q + r, by omega, by omega⟩
  let u₄ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * q + r} := ⟨q + r, by omega, by omega⟩
  let u₅ : {k : ℕ // 1 ≤ k ∧ k ≤ 4 * q + r} := ⟨r, by omega, by omega⟩
  rcases five_point_forcing_fin_two χ u₁ u₂ u₃ u₄ u₅ with h | h | h | h | h
  · exact ⟨![u₁, u₁, u₂], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₂]; omega), h⟩
  · exact ⟨![u₂, u₂, u₄], mem_nonhomogSchur_iff.mpr (by dsimp [u₂, u₄]; omega), h⟩
  · exact ⟨![u₁, u₄, u₅], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₄, u₅]; omega), h⟩
  · exact ⟨![u₂, u₃, u₅], mem_nonhomogSchur_iff.mpr (by dsimp [u₂, u₃, u₅]; omega), h⟩
  · exact ⟨![u₁, u₃, u₄], mem_nonhomogSchur_iff.mpr (by dsimp [u₁, u₃, u₄]; omega), h⟩

private lemma not_hasMonoSolAt_nonhomogSchur_pos (q r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hN2 : 2 ≤ 4 * q + r) :
    ¬ HasMonoSolAt (linearEqSolSet ![1, 1, -1] (5 * (q : ℤ) + (r : ℤ))) 2 (4 * q + r - 1) := by
  rw [hasMonoSolAt_iff]
  rintro ⟨_, hsol⟩
  let A : ℕ := (5 * q + r + 2) / 5 + 1
  let B : ℕ := (3 * (5 * q + r) + 1) / 5
  obtain ⟨x, hxS, hxM⟩ := hsol (fun k ↦ if A ≤ k.val ∧ k.val ≤ B then (1 : Fin 2) else 0)
  rw [mem_nonhomogSchur_iff] at hxS
  have h0b := (x 0).property; have h1b := (x 1).property; have h2b := (x 2).property
  have hAB : (r = 1 ∧ A = q + 1 ∧ B = 3 * q) ∨ (r = 2 ∧ A = q + 1 ∧ B = 3 * q + 1) ∨
      ((r = 3 ∨ r = 4) ∧ A = q + 2 ∧ B = 3 * q + 2) ∨ (r = 5 ∧ A = q + 2 ∧ B = 3 * q + 3) := by
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5)
      with rfl | rfl | rfl | rfl | rfl <;> (dsimp [A, B]; omega)
  rcases isMonoTuple_fin_two_iff_pred hxM with ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ <;> omega

/-- Exact `2`-color Rado number for the nonhomogeneous Schur equation `x + y - z = d` when `0 < d`:
`R(x + y - z = d, 2) = d - ⌈d / 5⌉ + 1`. -/
theorem radoNumber_nonhomogSchur_of_pos {d : ℤ} (hd : 0 < d) :
    radoNumber (linearEqSolSet ![1, 1, -1] d) 2 = ((d - ⌈(d : ℚ) / 5⌉ + 1).toNat : ℕ∞) := by
  let q : ℕ := ((d - 1) / 5).toNat
  let r : ℕ := ((d - 1) % 5 + 1).toNat
  have hr1 : 1 ≤ r := by omega
  have hr5 : r ≤ 5 := by omega
  have hd_eq : d = 5 * (q : ℤ) + (r : ℤ) := by omega
  have hceil : ⌈(d : ℚ) / 5⌉ = (q : ℤ) + 1 := by rw [ceil_div_five d]; omega
  have hN : (d - ⌈(d : ℚ) / 5⌉ + 1).toNat = 4 * q + r := by omega
  rw [hN, hd_eq]
  by_cases hN2 : 2 ≤ 4 * q + r
  · rw [radoNumber_eq_coe_iff_of_two_le hN2]
    exact ⟨hasMonoSolAt_nonhomogSchur_pos q r hr1,
      not_hasMonoSolAt_nonhomogSchur_pos q r hr1 hr5 hN2⟩
  · have hN1 : 4 * q + r = 1 := by omega
    have hsol := hasMonoSolAt_nonhomogSchur_pos q r hr1
    rw [hN1] at hsol ⊢
    exact (radoNumber_eq_one_iff.mpr hsol).trans (by norm_num)

/-- Positive-integer witness formulation of the `2`-color Rado number for `x + y - z = d` when
`0 < d`. -/
theorem exists_radoNumber_nonhomogSchur_of_pos {d : ℤ} (hd : 0 < d) :
    ∃ R : ℕ, 1 ≤ R ∧ (R : ℤ) = d - ⌈(d : ℚ) / 5⌉ + 1 ∧
      radoNumber (linearEqSolSet ![1, 1, -1] d) 2 = (R : ℕ∞) := by
  have hceil := ceil_div_five d
  exact ⟨(d - ⌈(d : ℚ) / 5⌉ + 1).toNat, by omega, by omega, radoNumber_nonhomogSchur_of_pos hd⟩

end PosSchur

/-! ### 3. Zero-Sum Schur Number `R(x + y - z = 0, ℤ/3ℤ) = 10` and Finiteness for All `d : ℤ` -/

section ZeroSumSchur

private def schurNineColor (k : ℕ) : Fin 3 :=
  if k % 2 = 1 then 2 else if k = 2 ∨ k = 8 then 0 else 1

private lemma schurNineColor_val_of_odd {k : ℕ} (hk : k % 2 = 1) :
    (schurNineColor k).val = 2 := by simp [schurNineColor, hk]

private lemma schurNineColor_val_le_one_of_even {k : ℕ} (hk : k % 2 = 0) :
    (schurNineColor k).val ≤ 1 := by
  have hne : ¬ k % 2 = 1 := by omega
  simp only [schurNineColor, hne, ↓reduceIte]; split_ifs <;> decide

private lemma schurNineColor_eq_zero_of_le_nine {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (h0 : (schurNineColor k).val = 0) : k = 2 ∨ k = 8 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [schurNineColor] at h0 ⊢

private lemma schurNineColor_eq_one_of_le_nine {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (h1 : (schurNineColor k).val = 1) : k = 4 ∨ k = 6 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [schurNineColor] at h1 ⊢

private lemma not_hasZeroSumSolAt_schur_nine :
    ¬ HasZeroSumSolAt (linearEqSolSet ![1, 1, -1] 0) 3 9 := by
  rw [hasZeroSumSolAt_iff]
  rintro ⟨_, hsol⟩
  obtain ⟨x, hxS, hxZ⟩ := hsol (fun k ↦ schurNineColor k.val)
  rw [mem_nonhomogSchur_iff] at hxS
  rw [isZeroSumTuple_iff, Fin.sum_univ_three] at hxZ
  set a := (x 0).val; set b := (x 1).val; set z := (x 2).val
  have ha := (x 0).property; have hb := (x 1).property; have hz := (x 2).property
  have habz : a + b = z := by omega
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha_par | ha_par <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb_par | hb_par
  · have hca := schurNineColor_val_le_one_of_even ha_par
    have hcb := schurNineColor_val_le_one_of_even hb_par
    have hcz := schurNineColor_val_le_one_of_even (show z % 2 = 0 by omega)
    rcases (by omega : ((schurNineColor a).val = 0 ∧ (schurNineColor b).val = 0 ∧
        (schurNineColor z).val = 0) ∨ ((schurNineColor a).val = 1 ∧ (schurNineColor b).val = 1 ∧
        (schurNineColor z).val = 1)) with ⟨h0a, h0b, h0z⟩ | ⟨h1a, h1b, h1z⟩
    · have := schurNineColor_eq_zero_of_le_nine ha.1 ha.2 h0a
      have := schurNineColor_eq_zero_of_le_nine hb.1 hb.2 h0b
      have := schurNineColor_eq_zero_of_le_nine hz.1 hz.2 h0z; omega
    · have := schurNineColor_eq_one_of_le_nine ha.1 ha.2 h1a
      have := schurNineColor_eq_one_of_le_nine hb.1 hb.2 h1b
      have := schurNineColor_eq_one_of_le_nine hz.1 hz.2 h1z; omega
  · have := schurNineColor_val_le_one_of_even ha_par; have := schurNineColor_val_of_odd hb_par
    have := schurNineColor_val_of_odd (show z % 2 = 1 by omega); omega
  · have := schurNineColor_val_of_odd ha_par; have := schurNineColor_val_le_one_of_even hb_par
    have := schurNineColor_val_of_odd (show z % 2 = 1 by omega); omega
  · have := schurNineColor_val_of_odd ha_par; have := schurNineColor_val_of_odd hb_par
    have := schurNineColor_val_le_one_of_even (show z % 2 = 0 by omega); omega

private lemma no_normalized_zeroSum_avoiding_ten (c : ℕ → ℕ)
    (hb : ∀ k, 1 ≤ k ∧ k ≤ 10 → c k < 3) (hc1 : c 1 = 0) (hc2 : c 2 = 1)
    (hf : ∀ a b z, 1 ≤ a ∧ 1 ≤ b ∧ z ≤ 10 ∧ a + b = z → (c a + c b + c z) % 3 ≠ 0) :
    False := by
  have hc3_or : c 3 = 0 ∨ c 3 = 1 := by have := hb 3 (by omega); have := hf 1 2 3 (by omega); omega
  have hc4_or : c 4 = 0 ∨ c 4 = 2 := by have := hb 4 (by omega); have := hf 2 2 4 (by omega); omega
  rcases hc3_or with hc3 | hc3
  · have hc4 : c 4 = 2 := by have := hf 1 3 4 (by omega); omega
    have hc5 : c 5 = 0 := by
      have := hb 5 (by omega); have := hf 1 4 5 (by omega); have := hf 2 3 5 (by omega); omega
    have hc6_or : c 6 = 1 ∨ c 6 = 2 := by
      have := hb 6 (by omega); have := hf 1 5 6 (by omega); omega
    rcases hc6_or with hc6 | hc6
    · have hc7 : c 7 = 0 := by
        have := hb 7 (by omega); have := hf 1 6 7 (by omega); have := hf 3 4 7 (by omega); omega
      have := hb 8 (by omega); have := hf 1 7 8 (by omega)
      have := hf 2 6 8 (by omega); have := hf 4 4 8 (by omega); omega
    · have hc7 : c 7 = 0 := by
        have := hb 7 (by omega); have := hf 1 6 7 (by omega); have := hf 2 5 7 (by omega); omega
      have hc8 : c 8 = 1 := by
        have := hb 8 (by omega); have := hf 1 7 8 (by omega); have := hf 4 4 8 (by omega); omega
      have hc9 : c 9 = 0 := by
        have := hb 9 (by omega); have := hf 1 8 9 (by omega); have := hf 3 6 9 (by omega); omega
      have := hb 10 (by omega); have := hf 1 9 10 (by omega)
      have := hf 2 8 10 (by omega); have := hf 4 6 10 (by omega); omega
  · rcases hc4_or with hc4 | hc4
    · have hc5 : c 5 = 2 := by
        have := hb 5 (by omega); have := hf 1 4 5 (by omega); have := hf 2 3 5 (by omega); omega
      have hc6 : c 6 = 0 := by
        have := hb 6 (by omega); have := hf 1 5 6 (by omega); have := hf 2 4 6 (by omega); omega
      have hc7 : c 7 = 1 := by
        have := hb 7 (by omega); have := hf 1 6 7 (by omega); have := hf 3 4 7 (by omega); omega
      have hc8 : c 8 = 1 := by
        have := hb 8 (by omega); have := hf 1 7 8 (by omega); have := hf 4 4 8 (by omega); omega
      have hc9 : c 9 = 0 := by
        have := hb 9 (by omega); have := hf 1 8 9 (by omega); have := hf 2 7 9 (by omega); omega
      have := hb 10 (by omega); have := hf 1 9 10 (by omega)
      have := hf 2 8 10 (by omega); have := hf 5 5 10 (by omega); omega
    · have hc5_or : c 5 = 0 ∨ c 5 = 2 := by
        have := hb 5 (by omega); have := hf 2 3 5 (by omega); omega
      rcases hc5_or with hc5 | hc5
      · have hc6 : c 6 = 2 := by
          have := hb 6 (by omega); have := hf 1 5 6 (by omega); have := hf 3 3 6 (by omega); omega
        have := hb 7 (by omega); have := hf 1 6 7 (by omega)
        have := hf 2 5 7 (by omega); have := hf 3 4 7 (by omega); omega
      · have hc6 : c 6 = 2 := by
          have := hb 6 (by omega); have := hf 2 4 6 (by omega); have := hf 3 3 6 (by omega); omega
        have hc7 : c 7 = 2 := by
          have := hb 7 (by omega); have := hf 1 6 7 (by omega); have := hf 2 5 7 (by omega); omega
        have := hb 8 (by omega); have := hf 1 7 8 (by omega)
        have := hf 2 6 8 (by omega); have := hf 4 4 8 (by omega); omega

private lemma hasZeroSumSolAt_schur_ten :
    HasZeroSumSolAt (linearEqSolSet ![1, 1, -1] 0) 3 10 := by
  rw [hasZeroSumSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  by_contra hno
  push Not at hno
  let p1 : {m : ℕ // 1 ≤ m ∧ m ≤ 10} := ⟨1, by omega, by omega⟩
  let p2 : {m : ℕ // 1 ≤ m ∧ m ≤ 10} := ⟨2, by omega, by omega⟩
  have h12 : χ p1 ≠ χ p2 := by
    intro heq
    exact hno ![p1, p1, p2] (mem_nonhomogSchur_iff.mpr rfl)
      (IsZeroSumTuple.of_isMonoTuple (by simp) (isMonoTuple_vec3 rfl heq))
  obtain ⟨σ, hσ1, hσ2, hσ_iff⟩ := exists_equiv_fin_three_preserving_isZeroSumTuple χ h12
  let ψ : {m : ℕ // 1 ≤ m ∧ m ≤ 10} → Fin 3 := σ ∘ χ
  let c : ℕ → ℕ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ 10 then (ψ ⟨k, hk⟩).val else 0
  apply no_normalized_zeroSum_avoiding_ten c
  · rintro k ⟨hk1, hk10⟩; simp only [c, hk1, hk10, and_self, ↓reduceDIte]
    exact (ψ ⟨k, hk1, hk10⟩).isLt
  · simpa [c, ψ, p1] using congrArg Fin.val hσ1
  · simpa [c, ψ, p2] using congrArg Fin.val hσ2
  · rintro a b z ⟨ha1, hb1, hz10, habz⟩ hmod
    have ha : 1 ≤ a ∧ a ≤ 10 := ⟨ha1, by omega⟩
    have hb : 1 ≤ b ∧ b ≤ 10 := ⟨hb1, by omega⟩
    have hz : 1 ≤ z ∧ z ≤ 10 := ⟨by omega, hz10⟩
    let x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 10} := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨z, hz⟩]
    have hxS : toPNatVec x ∈ linearEqSolSet ![1, 1, -1] 0 :=
      mem_nonhomogSchur_iff.mpr (by dsimp [x]; omega)
    have hxZ : IsZeroSumTuple 3 ψ x := by
      rw [isZeroSumTuple_iff, Fin.sum_univ_three]
      simpa [c, x, ha.1, ha.2, hb.1, hb.2, hz.1, hz.2] using hmod
    exact hno x hxS ((hσ_iff x).mp hxZ)

/-- Exact `(ℤ/3ℤ)`-zero-sum Rado number for the homogeneous Schur equation `x + y - z = 0`:
`R(x + y - z = 0, ℤ/3ℤ) = 10`. -/
theorem zeroSumRadoNumber_schur_three :
    zeroSumRadoNumber (linearEqSolSet ![1, 1, -1] 0) 3 = 10 := by
  rw [show (10 : ℕ∞) = ((10 : ℕ) : ℕ∞) from rfl,
    zeroSumRadoNumber_eq_coe_iff_of_two_le (by omega)]
  exact ⟨hasZeroSumSolAt_schur_ten, not_hasZeroSumSolAt_schur_nine⟩

/-- The homogeneous Schur equation `x + y - z = 0` fails the Erdős–Ginzburg–Ziv property since
`R(x + y - z = 0, 2) = 5 < 10 = R(x + y - z = 0, ℤ/3ℤ)`. -/
theorem not_admitsEGZ_schur : ¬ AdmitsEGZ (linearEqSolSet ![1, 1, -1] 0) := by
  apply not_admitsEGZ_of_lt
  rw [Fintype.card_fin, radoNumber_schur_two, zeroSumRadoNumber_schur_three]
  exact Nat.cast_lt.mpr (by omega : 5 < 10)

/-- Finiteness of the `(ℤ/3ℤ)`-zero-sum Rado number `R(x + y - z = d, ℤ/3ℤ) < ∞` for every
`d ∈ ℤ`. -/
theorem zeroSumRadoNumber_nonhomogSchur_ne_top (d : ℤ) :
    zeroSumRadoNumber (linearEqSolSet ![1, 1, -1] d) 3 ≠ ⊤ := by
  rw [zeroSumRadoNumber_ne_top_iff]
  by_cases hd : 0 < d
  · refine ⟨d.toNat, hasZeroSumSolAt_iff.mpr ⟨by omega, fun χ ↦ ?_⟩⟩
    let pt : {m : ℕ // 1 ≤ m ∧ m ≤ d.toNat} := ⟨d.toNat, by omega, le_rfl⟩
    refine ⟨fun _ ↦ pt, mem_nonhomogSchur_iff.mpr (by dsimp [pt]; omega),
      IsZeroSumTuple.of_isMonoTuple (by simp) (IsMonoTuple.const χ pt)⟩
  · let k : ℕ := (-d).toNat
    have hd_eq : d = -(k : ℤ) := by omega
    refine ⟨10 + 9 * k, hasZeroSumSolAt_iff.mpr ⟨by omega, fun χ ↦ ?_⟩⟩
    let g : {u : ℕ // 1 ≤ u ∧ u ≤ 10} → {m : ℕ // 1 ≤ m ∧ m ≤ 10 + 9 * k} :=
      fun u ↦ ⟨k * (u.val - 1) + u.val, by have := u.property.1; omega, by
        have := u.property.2; have := Nat.mul_le_mul_left k (show u.val - 1 ≤ 9 by omega); omega⟩
    obtain ⟨u, huS, huZ⟩ := (hasZeroSumSolAt_iff.mp hasZeroSumSolAt_schur_ten).2 (χ ∘ g)
    rw [mem_nonhomogSchur_iff] at huS
    refine ⟨g ∘ u, mem_nonhomogSchur_iff.mpr ?_, ?_⟩
    · have hcast : ∀ v : {w : ℕ // 1 ≤ w ∧ w ≤ 10},
          (((g v).val : ℕ) : ℤ) = (k : ℤ) * ((v.val : ℤ) - 1) + (v.val : ℤ) := fun v ↦ by
        dsimp [g]; rw [Nat.cast_sub v.property.1, Nat.cast_one]
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
        hcast (u 0), hcast (u 1), hcast (u 2), hd_eq]
      calc
        (k : ℤ) * (((u 0).val : ℤ) - 1) + ((u 0).val : ℤ) +
            ((k : ℤ) * (((u 1).val : ℤ) - 1) + ((u 1).val : ℤ)) -
            ((k : ℤ) * (((u 2).val : ℤ) - 1) + ((u 2).val : ℤ))
          = ((k : ℤ) + 1) * (((u 0).val : ℤ) + ((u 1).val : ℤ) - ((u 2).val : ℤ)) - (k : ℤ) := by
              ring
        _ = -(k : ℤ) := by rw [huS]; ring
    · simpa [isZeroSumTuple_iff, Function.comp_def] using huZ

end ZeroSumSchur

/-! ### 4. Strict `3`-Term Arithmetic Progressions `AP(3)` and Their EGZ Property -/

section StrictArithProgThree

/-- Positive-integer solution set of strict `3`-term arithmetic progressions `x₀ + x₁ = 2 x₂` with
`x₀ < x₁`, where `x₀` is the initial term, `x₁` is the terminal term, and `x₂` is the midpoint. -/
def strictArithProgThreeSolSet : Set (Fin 3 → ℕ+) :=
  {x | ((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) = 2 * ((x 2 : ℕ) : ℤ) ∧ x 0 < x 1}

/-- Definitional equality for `Combinatorics.strictArithProgThreeSolSet`. -/
lemma strictArithProgThreeSolSet_def :
    strictArithProgThreeSolSet =
      {x : Fin 3 → ℕ+ | ((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) = 2 * ((x 2 : ℕ) : ℤ) ∧ x 0 < x 1} := by
  rfl

@[simp, grind =]
lemma mem_strictArithProgThreeSolSet_iff {x : Fin 3 → ℕ+} :
    x ∈ strictArithProgThreeSolSet ↔
      ((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) = 2 * ((x 2 : ℕ) : ℤ) ∧ x 0 < x 1 := by
  rfl

private lemma mem_strictArithProgThree_toPNatVec_iff {n : ℕ}
    {x : Fin 3 → {k : ℕ // 1 ≤ k ∧ k ≤ n}} :
    toPNatVec x ∈ strictArithProgThreeSolSet ↔
      (x 0).val + (x 1).val = 2 * (x 2).val ∧ (x 0).val < (x 1).val := by
  rw [mem_strictArithProgThreeSolSet_iff, ← PNat.coe_lt_coe]
  simp only [coe_toPNatVec_apply]; omega

private lemma blockColor_eq_iff {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (⟨((k - 1) / 2) % 2, by omega⟩ : Fin 2) =
      if (3 ≤ k ∧ k ≤ 4) ∨ 7 ≤ k then 1 else 0 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma not_hasMonoSolAt_strictArithProgThree_eight :
    ¬ HasMonoSolAt strictArithProgThreeSolSet 2 8 := by
  rw [hasMonoSolAt_iff]
  rintro ⟨_, hsol⟩
  let χ : {k : ℕ // 1 ≤ k ∧ k ≤ 8} → Fin 2 := fun k ↦ ⟨((k.val - 1) / 2) % 2, by omega⟩
  obtain ⟨x, hxS, hxM⟩ := hsol χ
  rw [mem_strictArithProgThree_toPNatVec_iff] at hxS
  have hχ : χ = fun k ↦ if (3 ≤ k.val ∧ k.val ≤ 4) ∨ 7 ≤ k.val then (1 : Fin 2) else 0 := by
    ext k; exact congrArg Fin.val (blockColor_eq_iff k.property.1 k.property.2)
  rw [hχ] at hxM
  have h0b := (x 0).property; have h1b := (x 1).property; have h2b := (x 2).property
  rcases isMonoTuple_fin_two_iff_pred hxM with ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ <;> omega

private lemma no_normalized_zeroSum_ap3_nine (c : ℕ → ℕ)
    (hb : ∀ k, 1 ≤ k ∧ k ≤ 9 → c k < 3) (hc4 : c 4 = 1) (hc5 : c 5 = 0)
    (hf : ∀ a m b, 1 ≤ a ∧ b ≤ 9 ∧ a < b ∧ a + b = 2 * m → (c a + c b + c m) % 3 ≠ 0) :
    False := by
  have hc6_or : c 6 = 0 ∨ c 6 = 1 := by have := hb 6 (by omega); have := hf 4 5 6 (by omega); omega
  have hc3_or : c 3 = 0 ∨ c 3 = 1 := by have := hb 3 (by omega); have := hf 3 4 5 (by omega); omega
  rcases hc6_or with hc6 | hc6 <;> rcases hc3_or with hc3 | hc3
  · have hc7_or : c 7 = 1 ∨ c 7 = 2 := by
      have := hb 7 (by omega); have := hf 5 6 7 (by omega); omega
    rcases hc7_or with hc7 | hc7
    · have hc1 : c 1 = 2 := by
        have := hb 1 (by omega); have := hf 1 3 5 (by omega); have := hf 1 4 7 (by omega); omega
      have hc9 : c 9 = 2 := by
        have := hb 9 (by omega); have := hf 1 5 9 (by omega); have := hf 3 6 9 (by omega); omega
      have := hf 5 7 9 (by omega); omega
    · have hc9 : c 9 = 2 := by
        have := hb 9 (by omega); have := hf 5 7 9 (by omega); have := hf 3 6 9 (by omega); omega
      have hc1 : c 1 = 2 := by
        have := hb 1 (by omega); have := hf 1 5 9 (by omega); have := hf 1 3 5 (by omega); omega
      have hc8 : c 8 = 0 := by
        have := hb 8 (by omega); have := hf 4 6 8 (by omega); have := hf 6 7 8 (by omega); omega
      have := hb 2 (by omega); have := hf 1 2 3 (by omega)
      have := hf 2 4 6 (by omega); have := hf 2 5 8 (by omega); omega
  · have hc2 : c 2 = 0 := by
      have := hb 2 (by omega); have := hf 2 3 4 (by omega); have := hf 2 4 6 (by omega); omega
    have hc7 : c 7 = 1 := by
      have := hb 7 (by omega); have := hf 5 6 7 (by omega); have := hf 3 5 7 (by omega); omega
    have hc8 : c 8 = 1 := by
      have := hb 8 (by omega); have := hf 2 5 8 (by omega); have := hf 4 6 8 (by omega); omega
    have hc9 : c 9 = 0 := by
      have := hb 9 (by omega); have := hf 7 8 9 (by omega); have := hf 5 7 9 (by omega); omega
    have := hb 1 (by omega); have := hf 1 2 3 (by omega)
    have := hf 1 4 7 (by omega); have := hf 1 5 9 (by omega); omega
  · have hc2 : c 2 = 0 := by
      have := hb 2 (by omega); have := hf 2 3 4 (by omega); have := hf 2 4 6 (by omega); omega
    have hc8 : c 8 = 2 := by
      have := hb 8 (by omega); have := hf 2 5 8 (by omega); have := hf 4 6 8 (by omega); omega
    have hc7 : c 7 = 1 := by
      have := hb 7 (by omega); have := hf 3 5 7 (by omega); have := hf 5 6 7 (by omega); omega
    have hc1 : c 1 = 2 := by
      have := hb 1 (by omega); have := hf 1 2 3 (by omega); have := hf 1 4 7 (by omega); omega
    have := hb 9 (by omega); have := hf 1 5 9 (by omega)
    have := hf 3 6 9 (by omega); have := hf 7 8 9 (by omega); omega
  · have hc7_or : c 7 = 0 ∨ c 7 = 1 := by
      have := hb 7 (by omega); have := hf 3 5 7 (by omega); omega
    rcases hc7_or with hc7 | hc7
    · have hc9 : c 9 = 2 := by
        have := hb 9 (by omega); have := hf 3 6 9 (by omega); have := hf 5 7 9 (by omega); omega
      have hc1 : c 1 = 0 := by
        have := hb 1 (by omega); have := hf 1 5 9 (by omega); have := hf 1 3 5 (by omega); omega
      have hc2 : c 2 = 0 := by
        have := hb 2 (by omega); have := hf 2 3 4 (by omega); have := hf 1 2 3 (by omega); omega
      have := hb 8 (by omega); have := hf 4 6 8 (by omega)
      have := hf 2 5 8 (by omega); have := hf 6 7 8 (by omega); omega
    · have hc1 : c 1 = 0 := by
        have := hb 1 (by omega); have := hf 1 4 7 (by omega); have := hf 1 3 5 (by omega); omega
      have := hb 9 (by omega); have := hf 3 6 9 (by omega)
      have := hf 1 5 9 (by omega); have := hf 5 7 9 (by omega); omega

private lemma exists_zeroSum_ap3_of_ne_four_five
    (χ : {m : ℕ // 1 ≤ m ∧ m ≤ 9} → Fin 3)
    (hne : χ ⟨5, by omega, by omega⟩ ≠ χ ⟨4, by omega, by omega⟩) :
    ∃ x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 9},
      toPNatVec x ∈ strictArithProgThreeSolSet ∧ IsZeroSumTuple 3 χ x := by
  by_contra hno
  push Not at hno
  obtain ⟨σ, hσ5, hσ4, hσ_iff⟩ := exists_equiv_fin_three_preserving_isZeroSumTuple χ hne
  let ψ : {m : ℕ // 1 ≤ m ∧ m ≤ 9} → Fin 3 := σ ∘ χ
  let c : ℕ → ℕ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ 9 then (ψ ⟨k, hk⟩).val else 0
  apply no_normalized_zeroSum_ap3_nine c
  · rintro k ⟨hk1, hk9⟩; simp only [c, hk1, hk9, and_self, ↓reduceDIte]; exact
      (ψ ⟨k, hk1, hk9⟩).isLt
  · simpa [c, ψ] using congrArg Fin.val hσ4
  · simpa [c, ψ] using congrArg Fin.val hσ5
  · rintro a m b ⟨ha1, hb9, hab, hm⟩ hmod
    have ha : 1 ≤ a ∧ a ≤ 9 := ⟨ha1, by omega⟩
    have hb : 1 ≤ b ∧ b ≤ 9 := ⟨by omega, hb9⟩
    have hmb : 1 ≤ m ∧ m ≤ 9 := ⟨by omega, by omega⟩
    let x : Fin 3 → {k : ℕ // 1 ≤ k ∧ k ≤ 9} := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨m, hmb⟩]
    have hxS : toPNatVec x ∈ strictArithProgThreeSolSet :=
      mem_strictArithProgThree_toPNatVec_iff.mpr ⟨hm, hab⟩
    have hxZ : IsZeroSumTuple 3 ψ x := by
      rw [isZeroSumTuple_iff, Fin.sum_univ_three]
      simpa [c, x, ha.1, ha.2, hb.1, hb.2, hmb.1, hmb.2] using hmod
    exact hno x hxS ((hσ_iff x).mp hxZ)

private lemma hasZeroSumSolAt_strictArithProgThree_nine :
    HasZeroSumSolAt strictArithProgThreeSolSet 3 9 := by
  rw [hasZeroSumSolAt_iff]
  refine ⟨by omega, fun χ ↦ ?_⟩
  let p4 : {m : ℕ // 1 ≤ m ∧ m ≤ 9} := ⟨4, by omega, by omega⟩
  let p5 : {m : ℕ // 1 ≤ m ∧ m ≤ 9} := ⟨5, by omega, by omega⟩
  let p6 : {m : ℕ // 1 ≤ m ∧ m ≤ 9} := ⟨6, by omega, by omega⟩
  by_cases h54 : χ p5 = χ p4
  · by_cases h56 : χ p5 = χ p6
    · refine ⟨![p4, p6, p5],
        mem_strictArithProgThree_toPNatVec_iff.mpr (by dsimp [p4, p5, p6]; omega),
        IsZeroSumTuple.of_isMonoTuple (by simp) (isMonoTuple_vec3 (h54.symm.trans h56) h54.symm)⟩
    · let rev : {m : ℕ // 1 ≤ m ∧ m ≤ 9} → {m : ℕ // 1 ≤ m ∧ m ≤ 9} :=
        fun m ↦ ⟨10 - m.val, by omega, by omega⟩
      have hrev : (χ ∘ rev) p5 ≠ (χ ∘ rev) p4 := by
        have hr5 : rev p5 = p5 := Subtype.ext (by dsimp [rev, p5])
        have hr4 : rev p4 = p6 := Subtype.ext (by dsimp [rev, p4, p6])
        simpa [Function.comp_apply, hr5, hr4] using h56
      obtain ⟨y, hyS, hyZ⟩ := exists_zeroSum_ap3_of_ne_four_five (χ ∘ rev) hrev
      rw [mem_strictArithProgThree_toPNatVec_iff] at hyS
      let x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ 9} := ![rev (y 1), rev (y 0), rev (y 2)]
      refine ⟨x, mem_strictArithProgThree_toPNatVec_iff.mpr ?_, ?_⟩
      · have hy0 := (y 0).property; have hy1 := (y 1).property; have hy2 := (y 2).property
        dsimp [x, rev]; omega
      · rw [isZeroSumTuple_iff, Fin.sum_univ_three] at hyZ ⊢
        dsimp [x, Function.comp_apply] at hyZ ⊢
        have hcomm : (χ (rev (y 1))).val + (χ (rev (y 0))).val + (χ (rev (y 2))).val =
            (χ (rev (y 0))).val + (χ (rev (y 1))).val + (χ (rev (y 2))).val := by omega
        rwa [hcomm]
  · exact exists_zeroSum_ap3_of_ne_four_five χ h54

/-- Exact `2`-color Rado number for strict `3`-term arithmetic progressions:
`R(AP(3), 2) = 9`. -/
theorem radoNumber_strictArithProgThreeSolSet_two :
    radoNumber strictArithProgThreeSolSet 2 = 9 := by
  have hle : radoNumber strictArithProgThreeSolSet 2 ≤ ((9 : ℕ) : ℕ∞) := by
    calc
      radoNumber strictArithProgThreeSolSet 2
          ≤ zeroSumRadoNumber strictArithProgThreeSolSet (Fintype.card (Fin 3)) :=
        radoNumber_two_le_zeroSumRadoNumber strictArithProgThreeSolSet
      _ = zeroSumRadoNumber strictArithProgThreeSolSet 3 := by rw [Fintype.card_fin]
      _ ≤ ((9 : ℕ) : ℕ∞) :=
        zeroSumRadoNumber_le_iff.mpr hasZeroSumSolAt_strictArithProgThree_nine
  rw [show (9 : ℕ∞) = ((9 : ℕ) : ℕ∞) from rfl, radoNumber_eq_coe_iff_of_two_le (by omega)]
  exact ⟨radoNumber_le_iff.mp hle, not_hasMonoSolAt_strictArithProgThree_eight⟩

/-- Exact `(ℤ/3ℤ)`-zero-sum Rado number for strict `3`-term arithmetic progressions:
`R(AP(3), ℤ/3ℤ) = 9`. -/
theorem zeroSumRadoNumber_strictArithProgThreeSolSet_three :
    zeroSumRadoNumber strictArithProgThreeSolSet 3 = 9 := by
  have hle : zeroSumRadoNumber strictArithProgThreeSolSet 3 ≤ (9 : ℕ∞) :=
    zeroSumRadoNumber_le_iff.mpr hasZeroSumSolAt_strictArithProgThree_nine
  have hge : (9 : ℕ∞) ≤ zeroSumRadoNumber strictArithProgThreeSolSet 3 := by
    calc
      (9 : ℕ∞) = radoNumber strictArithProgThreeSolSet 2 :=
        radoNumber_strictArithProgThreeSolSet_two.symm
      _ ≤ zeroSumRadoNumber strictArithProgThreeSolSet (Fintype.card (Fin 3)) :=
        radoNumber_two_le_zeroSumRadoNumber strictArithProgThreeSolSet
      _ = zeroSumRadoNumber strictArithProgThreeSolSet 3 := by rw [Fintype.card_fin]
  exact le_antisymm hle hge

/-- Strict `3`-term arithmetic progressions satisfy the Erdős–Ginzburg–Ziv property
`R(AP(3), 2) = R(AP(3), ℤ/3ℤ) = 9`. -/
theorem admitsEGZ_strictArithProgThreeSolSet : AdmitsEGZ strictArithProgThreeSolSet := by
  apply admitsEGZ_of_eq_coe radoNumber_strictArithProgThreeSolSet_two
  simpa using zeroSumRadoNumber_strictArithProgThreeSolSet_three

end StrictArithProgThree

end Combinatorics
