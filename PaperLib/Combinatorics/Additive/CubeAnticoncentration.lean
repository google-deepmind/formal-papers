module

public import PaperLib.Combinatorics.Additive.SumsetThreshold
public import Mathlib.Algebra.Order.Floor.Div

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-Concentration of Modular Linear Forms on Combinatorial Cubes

This module establishes the Gowers–Karam anti-concentration dichotomy and strict-subset density
upper bounds for linear forms over finite prime fields `ZMod p` restricted to combinatorial cubes
`S ^ n ⊆ (Fin n → ZMod p)` (W. T. Gowers and T. Karam, *Electron. J. Combin.* 30 (2023), no. 3,
Paper No. 3.41):

1. **Minimum nonzero fiber probability (`Finset.minNonzeroCubeProb`)**: For `p : ℕ` and
   `S : Finset (ZMod p)`, `Finset.minNonzeroCubeProb p S` equals
   `(S.card : ℝ) ^ (-(((p - 1) ⌈/⌉ (S.card - 1) : ℕ) : ℤ))` when `2 ≤ S.card` (and `0` otherwise),
   equipped with positivity, unit-interval bounds, and the Boolean-cube evaluation
   `(2 : ℝ)⁻¹ ^ (p - 1)` on `{0, 1} ⊆ ZMod p`.
2. **Fiber probability dichotomy (`LinearMap.cubeDensity_eq_zero_or_ge`,
   `LinearMap.cubeDensity_eq_zero_or_one_of_card_eq_one`)**: On `S ^ n` with `2 ≤ S.card` (`p`
   prime), every fiber `φ x = y` either is empty (cube density `0`) or occurs with cube density at
   least `Finset.minNonzeroCubeProb p S`; on singleton alphabets (`S.card = 1`), every fiber has
   cube density `0` or `1`.
3. **Strict-subset density bounds (`LinearMap.cubeDensity_mem_le_one_sub_of_lt_one`,
   `LinearMap.cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le`)**: Whenever `2 ≤ S.card` and
   `φ x ∈ E` has cube density `< 1` (in particular whenever `E ≠ Finset.univ` and
   `Finset.transSumsetThreshold S E ≤ φ.zmodSupport.card`, for any translate `E.image (· - y)`),
   its cube density is at most `1 - Finset.minNonzeroCubeProb p S`, with sharpness witnesses on
   `ZMod 3` and `ZMod 5`.

## Main declarations

* `Finset.minNonzeroCubeProb`, `Finset.minNonzeroCubeProb_def`, `Finset.minNonzeroCubeProb_empty`,
  `Finset.minNonzeroCubeProb_pos`, `Finset.minNonzeroCubeProb_nonneg`,
  `Finset.minNonzeroCubeProb_le_one`, `Finset.one_sub_minNonzeroCubeProb_lt_one`,
  `Finset.minNonzeroCubeProb_bool`: minimum nonzero fiber probability on `S ^ n` and basic bounds.
* `LinearMap.cubeDensity_eq_zero_or_ge`, `LinearMap.cubeDensity_eq_zero_or_one_of_card_eq_one`:
  fiber probability dichotomy for modular linear forms on combinatorial cubes.
* `LinearMap.cubeDensity_mem_le_one_sub_of_lt_one`,
  `LinearMap.cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le`: strict-subset density upper
  bounds via anti-concentration and sumset escape thresholds.
* `LinearMap.cubeDensity_witness_zmod_three`, `LinearMap.cubeDensity_mem_witness_zmod_five`,
  `LinearMap.not_cubeDensity_mem_le_one_sub_witness_zmod_five`: concrete sharpness witnesses on
  `ZMod 3` and `ZMod 5`.

## References

* Thomas Karam, *On small densities defined without pseudorandomness*, arXiv:2405.04391 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### Minimum Nonzero Fiber Probability -/

namespace Finset

section MinNonzeroProb

/-- The minimum nonzero fiber probability `|S| ^ (-⌈(p - 1) / (|S| - 1)⌉)` for a `ZMod p`-linear
form on the combinatorial cube `S ^ n` (when `2 ≤ S.card`, and totalized to `0` otherwise). -/
noncomputable def minNonzeroCubeProb (p : ℕ) (S : Finset (ZMod p)) : ℝ :=
  if 2 ≤ S.card then (S.card : ℝ) ^ (-(((p - 1) ⌈/⌉ (S.card - 1) : ℕ) : ℤ)) else 0

/-- Definitional unfolding of `Finset.minNonzeroCubeProb`. -/
theorem minNonzeroCubeProb_def (p : ℕ) (S : Finset (ZMod p)) :
    minNonzeroCubeProb p S =
      if 2 ≤ S.card then (S.card : ℝ) ^ (-(((p - 1) ⌈/⌉ (S.card - 1) : ℕ) : ℤ)) else 0 := by
  rfl

/-- The minimum nonzero fiber probability vanishes on the empty set. -/
@[simp]
theorem minNonzeroCubeProb_empty (p : ℕ) :
    minNonzeroCubeProb p (∅ : Finset (ZMod p)) = 0 := by
  simp [minNonzeroCubeProb_def]

/-- `Finset.minNonzeroCubeProb p S` is strictly positive whenever `2 ≤ S.card`. -/
theorem minNonzeroCubeProb_pos {p : ℕ} {S : Finset (ZMod p)} (hS : 2 ≤ S.card) :
    0 < minNonzeroCubeProb p S := by
  rw [minNonzeroCubeProb_def]
  simp only [hS, ↓reduceIte]
  exact zpow_pos (by exact_mod_cast (by omega : 0 < S.card)) _

/-- `Finset.minNonzeroCubeProb p S` is always nonnegative. -/
theorem minNonzeroCubeProb_nonneg (p : ℕ) (S : Finset (ZMod p)) :
    0 ≤ minNonzeroCubeProb p S := by
  by_cases hS : 2 ≤ S.card <;>
    [exact (minNonzeroCubeProb_pos hS).le; simp [minNonzeroCubeProb_def, hS]]

/-- `Finset.minNonzeroCubeProb p S` is always at most `1`. -/
theorem minNonzeroCubeProb_le_one (p : ℕ) (S : Finset (ZMod p)) :
    minNonzeroCubeProb p S ≤ 1 := by
  rw [minNonzeroCubeProb_def]
  split_ifs with hS
  · exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (by omega : 1 ≤ S.card))
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
  · exact zero_le_one

/-- When `2 ≤ S.card`, `1 - Finset.minNonzeroCubeProb p S` is strictly less than `1`. -/
theorem one_sub_minNonzeroCubeProb_lt_one {p : ℕ} {S : Finset (ZMod p)} (hS : 2 ≤ S.card) :
    1 - minNonzeroCubeProb p S < 1 :=
  sub_lt_self 1 (minNonzeroCubeProb_pos hS)

/-- Specialization of `Finset.minNonzeroCubeProb` to the Boolean alphabet `{0, 1} ⊆ ZMod p`. -/
theorem minNonzeroCubeProb_bool (p : ℕ) [Fact p.Prime] :
    minNonzeroCubeProb p ({0, 1} : Finset (ZMod p)) = (2 : ℝ)⁻¹ ^ (p - 1) := by
  rw [minNonzeroCubeProb_def, Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]
  simp [zpow_neg, inv_pow]

end MinNonzeroProb

end Finset

/-! ### Fiber Probability Dichotomy and Strict-Subset Bounds -/

namespace LinearMap

section FiberDichotomy

private lemma cubeDensity_ge_zpow_of_exists_ext {p n : ℕ} {S : Finset (ZMod p)}
    (hS : 1 ≤ S.card) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p)
    (A : Finset (Fin n))
    (hext : ∀ f ∈ Fintype.piFinset (fun _ : {i : Fin n // i ∉ A} ↦ S),
      ∃ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), φ x = y ∧ ∀ i (hi : i ∉ A), x i = f ⟨i, hi⟩) :
    (S.card : ℝ) ^ (-(A.card : ℤ)) ≤ Finset.cubeDensity S (fun x ↦ φ x = y) := by
  classical
  let res : (Fin n → ZMod p) → ({i : Fin n // i ∉ A} → ZMod p) := fun x i ↦ x i.val
  have hsurj : Fintype.piFinset (fun _ : {i : Fin n // i ∉ A} ↦ S) ⊆
      ((Fintype.piFinset fun _ : Fin n ↦ S).filter fun x ↦ φ x = y).image res := by
    intro f hf
    obtain ⟨x, hxC, hxy, hxf⟩ := hext f hf
    exact Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxC, hxy⟩, funext fun ⟨i, hi⟩ ↦ hxf i hi⟩
  have hcard : S.card ^ (n - A.card) ≤
      ((Fintype.piFinset fun _ : Fin n ↦ S).filter fun x ↦ φ x = y).card :=
    (by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] :
      S.card ^ (n - A.card) = (Fintype.piFinset fun _ : {i : Fin n // i ∉ A} ↦ S).card).trans_le
      ((Finset.card_le_card hsurj).trans Finset.card_image_le)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hAn : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hpow : (S.card : ℝ) ^ (-(A.card : ℤ)) =
      (S.card : ℝ) ^ (n - A.card) / (S.card : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, eq_div_iff (pow_ne_zero n hS_pos.ne'),
      show ((S.card : ℝ) ^ A.card)⁻¹ * (S.card : ℝ) ^ n =
          ((S.card : ℝ) ^ A.card)⁻¹ * ((S.card : ℝ) ^ A.card * (S.card : ℝ) ^ (n - A.card)) by
        rw [← pow_add, Nat.add_sub_of_le hAn],
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero A.card hS_pos.ne'), one_mul]
  rw [Finset.cubeDensity_def, hpow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private lemma cubeDensity_ge_of_le_support {p n m : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hm : m = (p - 1) ⌈/⌉ (S.card - 1))
    {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} (hm_le : m ≤ φ.zmodSupport.card) (y : ZMod p) :
    (S.card : ℝ) ^ (-(m : ℤ)) ≤ Finset.cubeDensity S (fun x ↦ φ x = y) := by
  classical
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hm_le
  let e : A ≃ Fin m := A.equivFin.trans (finCongr hA_card)
  let E₀ : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hE₀ : E₀ ≠ Finset.univ := fun heq ↦
    (Finset.mem_erase.mp (heq ▸ Finset.mem_univ (0 : ZMod p))).1 rfl
  have hE₀_card : E₀.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hE₀_ne : E₀.Nonempty := by
    rw [← Finset.card_pos, hE₀_card]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hL_le : Finset.transSumsetThreshold S E₀ ≤ m := by
    refine (Finset.transSumsetThreshold_le S E₀).trans ?_
    simp only [hE₀_ne, ↓reduceIte]
    rw [hE₀_card, hm, Nat.ceilDiv_eq_add_pred_div]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hSm1 : 0 < S.card - 1 := by omega
    rw [show p - 1 - 1 = p - 2 by omega,
      show p - 1 + (S.card - 1) - 1 = p - 2 + (S.card - 1) by omega,
      Nat.add_div_right _ hSm1]
  let ψ : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
    ∑ j : Fin m, φ (Pi.single (e.symm j).val 1) •
      LinearMap.proj (R := ZMod p) (φ := fun _ : Fin m ↦ ZMod p) j
  have hψ_supp : ψ.zmodSupport = Finset.univ := by
    ext j
    simp only [mem_zmodSupport_iff, Finset.mem_univ, iff_true]
    rw [show ψ (Pi.single j 1) = φ (Pi.single (e.symm j).val 1) by
      simp [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Pi.single_apply]]
    exact (mem_zmodSupport_iff φ (e.symm j).val).mp (hA_sub (e.symm j).property)
  have hψ_le : Finset.transSumsetThreshold S E₀ ≤ ψ.zmodSupport.card := by
    simpa [hψ_supp] using hL_le
  rw [← hA_card]
  refine cubeDensity_ge_zpow_of_exists_ext (by omega) φ y A fun f hf ↦ ?_
  rw [Fintype.mem_piFinset] at hf
  let base : Fin n → ZMod p := fun i ↦ if hi : i ∈ A then 0 else f ⟨i, hi⟩
  obtain ⟨s, hs_mem, hs_not⟩ :=
    Finset.linearForm_not_mapsTo_of_transSumsetThreshold_le hS hE₀ hψ_le (-(y - φ base))
  have hψs : ψ s = y - φ base := by
    by_contra hne
    refine hs_not (Finset.mem_image.mpr ?_)
    exact ⟨ψ s - (y - φ base),
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, Finset.mem_univ _⟩, by ring⟩
  let x : Fin n → ZMod p := fun i ↦ if hi : i ∈ A then s (e ⟨i, hi⟩) else f ⟨i, hi⟩
  refine ⟨x, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, fun i hi ↦ by
    dsimp [x]; simp only [hi, ↓reduceDIte]⟩
  · dsimp [x]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp hs_mem (e ⟨i, hi⟩)
    · exact hf ⟨i, hi⟩
  · let head : Fin n → ZMod p := fun i ↦ if hi : i ∈ A then s (e ⟨i, hi⟩) else 0
    have hx_split : x = head + base := by ext i; dsimp [x, head, base]; split_ifs <;> simp
    have hhead_eq : φ head = ψ s := by
      rw [linearForm_apply_eq_sum,
        ← Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [head, hi]]
      have hsub : ∑ i ∈ A, head i * φ (Pi.single i 1) =
          ∑ i : A, s (e i) * φ (Pi.single i.val 1) := by
        rw [← Finset.sum_attach A fun i ↦ head i * φ (Pi.single i 1)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [head, i.property]
      rw [hsub, Fintype.sum_equiv e _
        (fun j ↦ s j * φ (Pi.single (e.symm j).val 1)) fun _ ↦ by simp]
      simp [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [hx_split, map_add, hhead_eq, hψs, sub_add_cancel]

/-- Fiber probability dichotomy on combinatorial cubes `S ^ n` with `2 ≤ S.card`: for every
`ZMod p`-linear form `φ` and target value `y : ZMod p`, either `φ x = y` never occurs on `S ^ n`
(density `0`) or it occurs with density at least `Finset.minNonzeroCubeProb p S`. -/
theorem cubeDensity_eq_zero_or_ge {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x = y) = 0 ∨
      Finset.minNonzeroCubeProb p S ≤ Finset.cubeDensity S (fun x ↦ φ x = y) := by
  classical
  let m : ℕ := (p - 1) ⌈/⌉ (S.card - 1)
  by_cases hm : m ≤ φ.zmodSupport.card
  · right
    rw [Finset.minNonzeroCubeProb_def]
    simp only [hS, ↓reduceIte]
    exact cubeDensity_ge_of_le_support hS rfl hm y
  · have hlt : φ.zmodSupport.card < m := Nat.lt_of_not_le hm
    by_cases hex : ∃ x₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ S), φ x₀ = y
    · right
      obtain ⟨x₀, hx₀C, hx₀y⟩ := hex
      rw [Finset.minNonzeroCubeProb_def]
      simp only [hS, ↓reduceIte]
      have hzpow : (S.card : ℝ) ^ (-(m : ℤ)) ≤ (S.card : ℝ) ^ (-(φ.zmodSupport.card : ℤ)) :=
        zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ S.card)) (by omega)
      refine hzpow.trans
        (cubeDensity_ge_zpow_of_exists_ext (by omega) φ y φ.zmodSupport fun f hf ↦ ?_)
      rw [Fintype.mem_piFinset] at hf hx₀C
      let x : Fin n → ZMod p := fun i ↦ if hi : i ∈ φ.zmodSupport then x₀ i else f ⟨i, hi⟩
      refine ⟨x, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_, fun i hi ↦ by
        dsimp [x]; simp only [hi, ↓reduceDIte]⟩
      · dsimp [x]
        split_ifs with hi <;> [exact hx₀C i; exact hf _]
      · have heq : Set.EqOn x x₀ φ.zmodSupport := fun i hi ↦ by
          have hi' : i ∈ φ.zmodSupport := Finset.mem_coe.mp hi
          simp only [x, hi', ↓reduceDIte]
        rw [eq_of_eqOn_zmodSupport φ heq, hx₀y]
    · left
      rw [Finset.cubeDensity_eq_zero_iff]
      exact fun x hx hxy ↦ hex ⟨x, hx, hxy⟩

/-- On a singleton alphabet `S` (`S.card = 1`), the fiber density of `φ x = y` is either `0` or
`1`. -/
theorem cubeDensity_eq_zero_or_one_of_card_eq_one {p n : ℕ} {S : Finset (ZMod p)}
    (hS : S.card = 1) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x = y) = 0 ∨
      Finset.cubeDensity S (fun x ↦ φ x = y) = 1 := by
  obtain ⟨s₀, rfl⟩ := Finset.card_eq_one.mp hS
  have hpi : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ ({s₀} : Finset (ZMod p))),
      x = fun _ ↦ s₀ := fun x hx ↦ funext fun i ↦
    Finset.mem_singleton.mp (Fintype.mem_piFinset.mp hx i)
  by_cases hval : φ (fun _ ↦ s₀) = y
  · right
    rw [Finset.cubeDensity_eq_one_iff (Finset.singleton_nonempty s₀)]
    exact fun x hx ↦ by rw [hpi x hx, hval]
  · left
    rw [Finset.cubeDensity_eq_zero_iff]
    exact fun x hx ↦ by rw [hpi x hx]; exact hval

/-- If `2 ≤ S.card` and a linear condition `φ x ∈ E` holds with cube density strictly less than
`1`, then its cube density is at most `1 - Finset.minNonzeroCubeProb p S`. -/
theorem cubeDensity_mem_le_one_sub_of_lt_one {p n : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (hlt : Finset.cubeDensity S (fun x ↦ φ x ∈ E) < 1) :
    Finset.cubeDensity S (fun x ↦ φ x ∈ E) ≤ 1 - Finset.minNonzeroCubeProb p S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne : Finset.cubeDensity S (fun x ↦ φ x ∈ E) ≠ 1 := hlt.ne
  rw [ne_eq, Finset.cubeDensity_eq_one_iff hSne] at hne
  push Not at hne
  obtain ⟨x₀, hx₀C, hx₀E⟩ := hne
  let y₀ : ZMod p := φ x₀
  have hfib_nz : Finset.cubeDensity S (fun x ↦ φ x = y₀) ≠ 0 := by
    rw [ne_eq, Finset.cubeDensity_eq_zero_iff]
    push Not
    exact ⟨x₀, hx₀C, rfl⟩
  have hfib_ge : Finset.minNonzeroCubeProb p S ≤ Finset.cubeDensity S (fun x ↦ φ x = y₀) :=
    (cubeDensity_eq_zero_or_ge hS φ y₀).resolve_left hfib_nz
  have hmono : Finset.cubeDensity S (fun x ↦ φ x ∈ E) ≤
      Finset.cubeDensity S (fun x ↦ ¬ (φ x = y₀)) :=
    Finset.cubeDensity_mono fun x _ hxE hxy ↦ by
      have hEq : φ x = φ x₀ := hxy
      rw [← hEq] at hx₀E
      exact hx₀E hxE
  exact hmono.trans
    ((Finset.cubeDensity_complement hSne _).le.trans (sub_le_sub_left hfib_ge 1))

/-- If `2 ≤ S.card`, `E ≠ Finset.univ`, and `Finset.transSumsetThreshold S E ≤ φ.zmodSupport.card`,
then for every shift `y : ZMod p` the condition `φ x ∈ E.image (· - y)` has cube density at most
`1 - Finset.minNonzeroCubeProb p S`. -/
theorem cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le {p n : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ)
    {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hle : Finset.transSumsetThreshold S E ≤ φ.zmodSupport.card) (y : ZMod p) :
    Finset.cubeDensity S (fun x ↦ φ x ∈ E.image (· - y)) ≤
      1 - Finset.minNonzeroCubeProb p S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀C, hx₀E⟩ := Finset.linearForm_not_mapsTo_of_transSumsetThreshold_le hS hE hle y
  refine cubeDensity_mem_le_one_sub_of_lt_one hS φ
    (lt_of_le_of_ne (Finset.cubeDensity_le_one S _) ?_)
  rw [ne_eq, Finset.cubeDensity_eq_one_iff hSne]
  push Not
  exact ⟨x₀, hx₀C, hx₀E⟩

end FiberDichotomy

end LinearMap

/-! ### Concrete Witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

local instance instFactPrimeThreeAnticonc : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveAnticonc : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace LinearMap

/-- Sharpness witness on `ZMod 3`: for `φ x = x 0 + x 1` on `{0, 1} ^ 2`, the fiber at `2`
attains the exact minimum nonzero probability `Finset.minNonzeroCubeProb 3 {0, 1} = 1 / 4`. -/
theorem cubeDensity_witness_zmod_three :
    Finset.cubeDensity ({0, 1} : Finset (ZMod 3))
        (fun x : Fin 2 → ZMod 3 ↦
          (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 0 +
            LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 1) x = 2) =
      Finset.minNonzeroCubeProb 3 {0, 1} := by
  classical
  have hset : ((Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset (ZMod 3))).filter fun x ↦
      (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 0 +
        LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 1) x = 2) = {fun _ ↦ 1} := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hsum⟩ ↦ funext fun i ↦ ?_,
      fun h ↦ by subst h; exact ⟨fun _ ↦ by simp, by decide⟩⟩
    have hx0 := hx 0
    have hx1 := hx 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
    simp only [LinearMap.add_apply, LinearMap.proj_apply] at hsum
    fin_cases i <;> rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
      first
      | exact h0
      | exact h1
      | exact absurd (by rw [h0, h1] at hsum; exact hsum) (by decide)
  rw [Finset.cubeDensity_def, hset, Finset.card_singleton,
    show ({0, 1} : Finset (ZMod 3)).card = 2 by decide, Finset.minNonzeroCubeProb_bool 3]
  norm_num

/-- Positive witness on `ZMod 5`: with `S = {0, 1}`, `E = {1, 2}`, and `φ x = x 0 + x 1`,
`φ.zmodSupport.card = 2 ≥ transSumsetThreshold S E` and the shifted target `E.image (· - 1)` has
density at most `1 - Finset.minNonzeroCubeProb 5 {0, 1}`. -/
theorem cubeDensity_mem_witness_zmod_five :
    Finset.cubeDensity ({0, 1} : Finset (ZMod 5))
        (fun x : Fin 2 → ZMod 5 ↦
          (LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 0 +
            LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 1) x ∈
              ({1, 2} : Finset (ZMod 5)).image (· - 1)) ≤
      1 - Finset.minNonzeroCubeProb 5 {0, 1} := by
  let φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
    LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 0 +
      LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 1
  have hsupp : φ.zmodSupport = Finset.univ := by ext j; fin_cases j <;> simp [φ]
  exact cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le (by decide) (by decide)
    (by rw [Finset.transSumsetThreshold_witness_zmod_five, hsupp, Finset.card_univ,
      Fintype.card_fin]) 1

/-- Negative sharpness witness on `ZMod 5`: for `S = {0, 1}`, `E = {1, 2}`, and the
`1`-coordinate projection `x ↦ x 0` (`zmodSupport.card = 1 < transSumsetThreshold S E = 2`),
the bound `≤ 1 - Finset.minNonzeroCubeProb 5 {0, 1}` fails at shift `y = 1`. -/
theorem not_cubeDensity_mem_le_one_sub_witness_zmod_five :
    ¬ (Finset.cubeDensity ({0, 1} : Finset (ZMod 5))
          (fun x : Fin 1 → ZMod 5 ↦
            LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 1 ↦ ZMod 5) 0 x ∈
              ({1, 2} : Finset (ZMod 5)).image (· - 1)) ≤
        1 - Finset.minNonzeroCubeProb 5 {0, 1}) := by
  classical
  suffices hdens : Finset.cubeDensity ({0, 1} : Finset (ZMod 5))
      (fun x : Fin 1 → ZMod 5 ↦
        LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 1 ↦ ZMod 5) 0 x ∈
          ({1, 2} : Finset (ZMod 5)).image (· - 1)) = 1 by
    rw [hdens, Finset.minNonzeroCubeProb_bool 5]
    norm_num
  rw [Finset.cubeDensity_eq_one_iff (by decide)]
  intro x hx
  have hx0 : x 0 ∈ ({0, 1} : Finset (ZMod 5)) := Fintype.mem_piFinset.mp hx 0
  have himg : ({1, 2} : Finset (ZMod 5)).image (· - 1) = {0, 1} := by decide
  simpa [himg] using hx0

end LinearMap

end Witnesses
