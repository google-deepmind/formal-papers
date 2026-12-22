module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.LinearAlgebra.Matrix.ButsonHadamard
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Butson Codes, Self-Complementary Strength-2 Codes, and Covering Radius Bounds

This module develops covering radius bounds for Butson Hadamard codes and self-complementary
strength-2 codes:
1. **Self-complementary and strength-2 codes**: `Set.IsSelfComplementaryCode`,
   `Set.IsStrengthTwoCode`, uniform marginals, and
   `Set.coveringRadius_le_of_isSelfComplementary_of_isStrengthTwo`.
2. **Butson Hadamard codes**: `Matrix.butsonRowCode`, `Matrix.butsonCode`,
   `Matrix.ncard_butsonCode_eq`, `Matrix.isStrengthTwoCode_butsonCode_of_prime`, and
   `Matrix.coveringRadius_butsonCode_le`.
3. **Generalized Sylvester codes**: `Matrix.butsonCode_sylvesterGenMatrix_eq_reedMullerCode`
   and `Matrix.coveringRadius_butsonCode_sylvesterGenMatrix`.
4. **Ternary phase distance and bent bounds**: `Complex.hammingDist_vecRootLog_three`,
   `Complex.hammingDist_vecRootLog_three_star_left`, and
   `Matrix.coveringRadius_butsonCode_three_bounds`.
5. **Concrete witnesses**: `Matrix.ncard_butsonCode_sylvesterGenMatrix_three_two`,
   `Matrix.coveringRadius_butsonCode_sylvesterGenMatrix_three_two`, and
   `Matrix.coveringRadius_butsonCode_sylvesterGenMatrix_two_two`.

## References

* José Andrés Armario, Ronan Egan, Hadi Kharaghani, Padraig Ó Catháin, *A generalisation of bent
  vectors for Butson Hadamard matrices*, arXiv:2412.16579 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset

/-! ### 1. Self-Complementary and Strength-2 Codes -/

namespace Set

section Definitions

/-- A code `C ⊆ ι → R` is *self-complementary* if it is closed under adding any constant
word `Function.const ι α`. -/
def IsSelfComplementaryCode {ι R : Type*} [Add R] (C : Set (ι → R)) : Prop :=
  ∀ c ∈ C, ∀ α : R, c + Function.const ι α ∈ C

/-- Definitional unfolding of `Set.IsSelfComplementaryCode`. -/
theorem isSelfComplementaryCode_def {ι R : Type*} [Add R] (C : Set (ι → R)) :
    IsSelfComplementaryCode C = (∀ c ∈ C, ∀ α : R, c + Function.const ι α ∈ C) := by rfl

/-- Equivalence characterization of `Set.IsSelfComplementaryCode`. -/
@[simp, grind =]
theorem isSelfComplementaryCode_iff {ι R : Type*} [Add R] {C : Set (ι → R)} :
    IsSelfComplementaryCode C ↔ ∀ c ∈ C, ∀ α : R, c + Function.const ι α ∈ C := by rfl

/-- A code `C ⊆ ι → R` has *strength 2* if for every pair of distinct coordinates `i ≠ j` and all
values `a, b : R`, `{c ∈ C | c i = a ∧ c j = b}.ncard * |R| ^ 2 = |C|`. -/
def IsStrengthTwoCode {ι R : Type*} [Fintype R] (C : Set (ι → R)) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ a b : R, {c ∈ C | c i = a ∧ c j = b}.ncard * Fintype.card R ^ 2 = C.ncard

/-- Definitional unfolding of `Set.IsStrengthTwoCode`. -/
theorem isStrengthTwoCode_def {ι R : Type*} [Fintype R] (C : Set (ι → R)) :
    IsStrengthTwoCode C =
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ a b : R,
        {c ∈ C | c i = a ∧ c j = b}.ncard * Fintype.card R ^ 2 = C.ncard) := by rfl

/-- Equivalence characterization of `Set.IsStrengthTwoCode`. -/
@[simp, grind =]
theorem isStrengthTwoCode_iff {ι R : Type*} [Fintype R] {C : Set (ι → R)} :
    IsStrengthTwoCode C ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ a b : R,
        {c ∈ C | c i = a ∧ c j = b}.ncard * Fintype.card R ^ 2 = C.ncard := by rfl

end Definitions

private lemma ncard_filter_coord_sum {ι R : Type*} [Finite ι] [Fintype R] (C : Set (ι → R))
    (i : ι) : ∑ a : R, {c ∈ C | c i = a}.ncard = C.ncard := by
  classical
  have hfin := Set.toFinite C
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : ι → R ↦ c i)
    (s := hfin.toFinset) (t := (Finset.univ : Finset R)) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset, hfib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show {c ∈ (hfin.toFinset : Set (ι → R)) | c i = a} =
      ((hfin.toFinset.filter fun c ↦ c i = a) : Set (ι → R)) by ext c; simp, Set.ncard_coe_finset]

private lemma ncard_filter_pair_sum {ι R : Type*} [Finite ι] [Fintype R] (C : Set (ι → R))
    (i j : ι) : ∑ p : R × R, {c ∈ C | c i = p.1 ∧ c j = p.2}.ncard = C.ncard := by
  classical
  have hfin := Set.toFinite C
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : ι → R ↦ (c i, c j))
    (s := hfin.toFinset) (t := (Finset.univ : Finset (R × R))) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset, hfib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show {c ∈ (hfin.toFinset : Set (ι → R)) | c i = p.1 ∧ c j = p.2} =
      ((hfin.toFinset.filter fun c ↦ (c i, c j) = p) : Set (ι → R)) by ext c; simp [Prod.ext_iff],
    Set.ncard_coe_finset]

/-- A finite code `C ⊆ ι → R` has strength 2 if and only if all 2-coordinate marginals
`{c ∈ C | c i = a ∧ c j = b}.ncard` for `i ≠ j` are independent of `(a, b) : R × R`. -/
theorem isStrengthTwoCode_iff_forall_eq {ι R : Type*} [Finite ι] [Fintype R]
    {C : Set (ι → R)} :
    IsStrengthTwoCode C ↔
      ∀ i j : ι, i ≠ j → ∀ a₁ b₁ a₂ b₂ : R,
        {c ∈ C | c i = a₁ ∧ c j = b₁}.ncard = {c ∈ C | c i = a₂ ∧ c j = b₂}.ncard := by
  rw [isStrengthTwoCode_iff]; constructor
  · intro h i j hij a₁ b₁ a₂ b₂
    exact Nat.mul_right_cancel (pow_pos (Fintype.card_pos_iff.mpr ⟨a₁⟩) 2)
      ((h hij a₁ b₁).trans (h hij a₂ b₂).symm)
  · intro h i j hij a b
    have hsum := ncard_filter_pair_sum C i j
    simp_rw [fun p : R × R ↦ h i j hij p.1 p.2 a b, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul, ← sq] at hsum
    linarith

/-- For any self-complementary code `C` over a finite additive group `R`, every single-coordinate
marginal `{c ∈ C | c i = a}` has size `|C| / |R|`. -/
theorem ncard_filter_coord_eq_of_isSelfComplementary {ι R : Type*} [AddCommGroup R]
    [Fintype R] [Finite ι] {C : Set (ι → R)} (hSC : IsSelfComplementaryCode C)
    (i : ι) (a : R) :
    {c ∈ C | c i = a}.ncard * Fintype.card R = C.ncard := by
  have heq : ∀ b : R, {c ∈ C | c i = b}.ncard = {c ∈ C | c i = a}.ncard := fun b ↦
    Set.ncard_congr (fun c _ ↦ c + Function.const ι (a - b))
      (fun c hc ↦ ⟨hSC c hc.1 (a - b), by simp [hc.2]⟩)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun d hd ↦ ⟨d + Function.const ι (b - a), ⟨hSC d hd.1 (b - a), by simp [hd.2]⟩,
        by ext k; simp [add_assoc]⟩)
  have hsum := ncard_filter_coord_sum C i
  simp_rw [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; linarith

private lemma sum_sq_lt_sq_sum_of_pos {R : Type*} [Fintype R] (hq : 2 ≤ Fintype.card R)
    {a : R → ℝ} (ha : ∀ α, 0 < a α) : ∑ α : R, a α ^ 2 < (∑ α : R, a α) ^ 2 := by
  classical
  obtain ⟨α₁, α₂, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide) hq)
  have hsplit (α : R) : ∑ β : R, a α * a β = a α ^ 2 + ∑ β ∈ Finset.univ.erase α, a α * a β := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), sq]
  have hsq : (∑ α : R, a α) ^ 2 =
      (∑ α : R, a α ^ 2) + ∑ α : R, ∑ β ∈ Finset.univ.erase α, a α * a β := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, hsplit, Finset.sum_add_distrib]
  have hpos : 0 < ∑ α : R, ∑ β ∈ Finset.univ.erase α, a α * a β :=
    Finset.sum_pos' (fun α _ ↦ Finset.sum_nonneg fun β _ ↦ mul_nonneg (ha α).le (ha β).le)
      ⟨α₁, Finset.mem_univ α₁, Finset.sum_pos' (fun β _ ↦ mul_nonneg (ha α₁).le (ha β).le)
        ⟨α₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ α₂⟩, mul_pos (ha α₁) (ha α₂)⟩⟩
  linarith

/-- **Leducq's covering radius upper bound**: any nonempty self-complementary strength-2 code `C`
of length `n = |ι|` over an alphabet `R` of size `q = |R| ≥ 2` satisfies
`ρ(C) ≤ ((q - 1) / q) * n - (1 / q) * √n`. -/
theorem coveringRadius_le_of_isSelfComplementary_of_isStrengthTwo {ι R : Type*}
    [Fintype ι] [AddCommGroup R] [Fintype R] [DecidableEq R]
    (hq : 2 ≤ Fintype.card R) {C : Set (ι → R)} (hC : C.Nonempty)
    (hSC : IsSelfComplementaryCode C) (hS2 : IsStrengthTwoCode C) :
    (TauCeti.coveringRadius C : ℝ) ≤
      ((Fintype.card R - 1 : ℝ) / Fintype.card R) * Fintype.card ι -
        (1 / (Fintype.card R : ℝ)) * Real.sqrt (Fintype.card ι) := by
  classical
  set n : ℕ := Fintype.card ι; set q : ℕ := Fintype.card R
  let B : ℝ := ((q - 1 : ℝ) / q) * n - (1 / (q : ℝ)) * Real.sqrt n
  change (TauCeti.coveringRadius C : ℝ) ≤ B
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [B, Nat.eq_zero_of_le_zero ((TauCeti.coveringRadius_le_card C).trans_eq hn0), hn0]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hB_nonneg : 0 ≤ B := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have hsqrt : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    calc 0 ≤ (((q : ℝ) - 1) * n - Real.sqrt n) / q := div_nonneg (by nlinarith) hq_pos.le
      _ = B := by dsimp [B]; ring
  suffices hfloor : TauCeti.coveringRadius C ≤ Nat.floor B from
    (Nat.cast_le.mpr hfloor).trans (Nat.floor_le hB_nonneg)
  rw [TauCeti.coveringRadius_le_iff hC]; intro x
  let agree : (ι → R) → ℕ := fun c ↦ (Finset.univ.filter fun i : ι ↦ x i = c i).card
  have hagree_dist : ∀ c : ι → R, agree c + hammingDist c x = n := fun c ↦ by
    rw [hammingDist, show (Finset.univ.filter fun i : ι ↦ c i ≠ x i) =
      Finset.univ.filter fun i : ι ↦ ¬ x i = c i by ext i; simp [ne_comm]]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ x i = c i
  let M : ℝ := ((n : ℝ) + Real.sqrt n) / q
  suffices hex : ∃ c ∈ C, M ≤ (agree c : ℝ) by
    obtain ⟨c, hc, hMc⟩ := hex
    refine ⟨c, hc, TauCeti.mem_hammingBall.mpr (Nat.le_floor ?_)⟩
    have := congrArg (Nat.cast (R := ℝ)) (hagree_dist c); push_cast at this
    have hMB : (n : ℝ) - M = B := by dsimp [M, B]; field_simp; ring
    linarith [hMB]
  by_contra hnot; push Not at hnot
  have hfin := Set.toFinite C; let Cf : Finset (ι → R) := hfin.toFinset
  have hCf_card : (Cf.card : ℝ) = (C.ncard : ℝ) := by rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hCf_ne : Cf.Nonempty := by obtain ⟨c₀, hc₀⟩ := hC; exact ⟨c₀, hfin.mem_toFinset.mpr hc₀⟩
  have hsum_alpha_agree : ∀ c₀ : ι → R, ∑ α : R, agree (c₀ + Function.const ι α) = n := fun c₀ ↦ by
    simp only [agree, Finset.card_filter]; rw [Finset.sum_comm]
    have hinner (i : ι) :
        (∑ α : R, if x i = (c₀ + Function.const ι α) i then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (x i - c₀ i)]
      · simp
      · exact fun α _ hne ↦ ite_eq_right fun h ↦ hne (eq_sub_of_add_eq' (by simpa using h.symm))
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; rfl
  have hrow_lt : ∀ c₀ ∈ Cf,
      ∑ α : R, (M - (agree (c₀ + Function.const ι α) : ℝ)) ^ 2 < (n : ℝ) := fun c₀ hc₀ ↦ by
    have ha_sum : ∑ α : R, (M - (agree (c₀ + Function.const ι α) : ℝ)) = Real.sqrt n := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsn := congrArg (Nat.cast (R := ℝ)) (hsum_alpha_agree c₀)
      push_cast at hsn; rw [hsn]; dsimp [M, q]; field_simp; ring
    have hlt := sum_sq_lt_sq_sum_of_pos hq
      (fun α ↦ sub_pos.mpr (hnot _ (hSC c₀ (hfin.mem_toFinset.mp hc₀) α)))
    rwa [ha_sum, Real.sq_sqrt (Nat.cast_nonneg n)] at hlt
  have htotal_lt :
      ∑ c₀ ∈ Cf, ∑ α : R, (M - (agree (c₀ + Function.const ι α) : ℝ)) ^ 2 < (C.ncard : ℝ) * n := by
    simpa [Finset.sum_const, nsmul_eq_mul, hCf_card] using
      Finset.sum_lt_sum_of_nonempty hCf_ne hrow_lt
  have hswap_eq :
      ∑ c₀ ∈ Cf, ∑ α : R, (M - (agree (c₀ + Function.const ι α) : ℝ)) ^ 2 =
        (q : ℝ) * ∑ c ∈ Cf, (M - (agree c : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ α : R, ∑ c₀ ∈ Cf, (M - (agree (c₀ + Function.const ι α) : ℝ)) ^ 2 =
        ∑ c ∈ Cf, (M - (agree c : ℝ)) ^ 2 := fun α ↦
      Finset.sum_bij (fun c₀ _ ↦ c₀ + Function.const ι α)
        (fun c₀ hc₀ ↦ hfin.mem_toFinset.mpr (hSC c₀ (hfin.mem_toFinset.mp hc₀) α))
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun c hc ↦ ⟨c + Function.const ι (-α),
          hfin.mem_toFinset.mpr (hSC c (hfin.mem_toFinset.mp hc) (-α)), by ext i; simp⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hagree_sum : ∑ c ∈ Cf, (agree c : ℝ) = (C.ncard : ℝ) * n / q := by
    have h1 : ∑ c ∈ Cf, (agree c : ℝ) = ∑ i : ι, ({c ∈ C | c i = x i}.ncard : ℝ) := by
      simp only [agree, Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show {c ∈ C | c i = x i} = ((Cf.filter fun c ↦ x i = c i) : Set (ι → R)) by
        ext c; simp [Cf, eq_comm], Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
    have h2 (i : ι) : ({c ∈ C | c i = x i}.ncard : ℝ) = (C.ncard : ℝ) / q := by
      have hm := congrArg (Nat.cast (R := ℝ))
        (ncard_filter_coord_eq_of_isSelfComplementary hSC i (x i))
      push_cast at hm; exact eq_div_of_mul_eq hq_pos.ne' hm
    rw [h1]; simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * ((C.ncard : ℝ) / q) = (C.ncard : ℝ) * n / q; ring
  have hagree_sq_sum : ∑ c ∈ Cf, (agree c : ℝ) ^ 2 =
      (C.ncard : ℝ) * ((n : ℝ) ^ 2 + n * ((q : ℝ) - 1)) / (q : ℝ) ^ 2 := by
    have h1 : ∑ c ∈ Cf, (agree c : ℝ) ^ 2 =
        ∑ i : ι, ∑ j : ι, ({c ∈ C | c i = x i ∧ c j = x j}.ncard : ℝ) := by
      have hsq (c : ι → R) : (agree c : ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, (if c i = x i ∧ c j = x j then (1 : ℝ) else 0) := by
        simp only [agree, Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : x i = c i <;> by_cases hj : x j = c j <;> simp [hi, hj, eq_comm]
      simp_rw [hsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show {c ∈ C | c i = x i ∧ c j = x j} =
        ((Cf.filter fun c ↦ c i = x i ∧ c j = x j) : Set (ι → R)) by ext c; simp [Cf],
        Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl
    have h2 (i j : ι) : ({c ∈ C | c i = x i ∧ c j = x j}.ncard : ℝ) =
        if i = j then (C.ncard : ℝ) / q else (C.ncard : ℝ) / (q : ℝ) ^ 2 := by
      split_ifs with hij
      · subst hij
        rw [show {c ∈ C | c i = x i ∧ c i = x i} = {c ∈ C | c i = x i} by ext c; simp]
        have hm := congrArg (Nat.cast (R := ℝ))
          (ncard_filter_coord_eq_of_isSelfComplementary hSC i (x i))
        push_cast at hm; exact eq_div_of_mul_eq hq_pos.ne' hm
      · have hm := congrArg (Nat.cast (R := ℝ)) (hS2 hij (x i) (x j))
        push_cast at hm; exact eq_div_of_mul_eq (pow_ne_zero 2 hq_pos.ne') hm
    have hinner (i : ι) :
        (∑ j : ι, if i = j then (C.ncard : ℝ) / q else (C.ncard : ℝ) / (q : ℝ) ^ 2) =
          (C.ncard : ℝ) / q + ((n : ℝ) - 1) * ((C.ncard : ℝ) / (q : ℝ) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, ← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]]
    rw [h1]; simp_rw [h2, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * ((C.ncard : ℝ) / q + ((n : ℝ) - 1) * ((C.ncard : ℝ) / (q : ℝ) ^ 2)) =
      (C.ncard : ℝ) * ((n : ℝ) ^ 2 + n * ((q : ℝ) - 1)) / (q : ℝ) ^ 2
    field_simp; ring
  have hexact : (q : ℝ) * ∑ c ∈ Cf, (M - (agree c : ℝ)) ^ 2 = (C.ncard : ℝ) * n := by
    have hterm (c : ι → R) : (M - (agree c : ℝ)) ^ 2 =
        M ^ 2 - 2 * M * (agree c : ℝ) + (agree c : ℝ) ^ 2 := by ring
    have hexp : ∑ c ∈ Cf, (M - (agree c : ℝ)) ^ 2 = (Cf.card : ℝ) * M ^ 2 -
        2 * M * ∑ c ∈ Cf, (agree c : ℝ) + ∑ c ∈ Cf, (agree c : ℝ) ^ 2 := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexp, hCf_card, hagree_sum, hagree_sq_sum]
    have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [M]; field_simp; nlinarith [hsqrt_sq]
  rw [hswap_eq, hexact] at htotal_lt
  exact lt_irrefl _ htotal_lt

end Set

/-! ### 2. Butson Hadamard Codes -/

namespace Matrix

/-- The row code of a matrix `H : Matrix m n ℂ` at phase order `k`, consisting of the rows of
`butsonLog k H`. -/
noncomputable def butsonRowCode {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) : Set (n → ZMod k) :=
  Set.range (butsonLog k H)

/-- Definitional unfolding of `Matrix.butsonRowCode`. -/
theorem butsonRowCode_def {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) :
    butsonRowCode k H = Set.range (butsonLog k H) := by rfl

/-- Membership characterization of `Matrix.butsonRowCode`. -/
@[simp, grind =]
theorem mem_butsonRowCode {m n : Type*} {k : ℕ} {H : Matrix m n ℂ} {v : n → ZMod k} :
    v ∈ butsonRowCode k H ↔ ∃ i : m, butsonLog k H i = v := by rfl

/-- The Butson code of a matrix `H : Matrix m n ℂ` at phase order `k`, obtained from the rows of
`butsonLog k H` by adding all constant shifts over `ZMod k`. -/
noncomputable def butsonCode {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) : Set (n → ZMod k) :=
  {v | ∃ r ∈ butsonRowCode k H, ∃ α : ZMod k, v = r + Function.const n α}

/-- Definitional unfolding of `Matrix.butsonCode`. -/
theorem butsonCode_def {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) :
    butsonCode k H = {v | ∃ r ∈ butsonRowCode k H, ∃ α : ZMod k, v = r + Function.const n α} := by
  rfl

/-- Membership characterization of `Matrix.butsonCode` in terms of rows of `butsonLog k H`. -/
@[simp, grind =]
theorem mem_butsonCode {m n : Type*} {k : ℕ} {H : Matrix m n ℂ} {v : n → ZMod k} :
    v ∈ butsonCode k H ↔ ∃ i : m, ∃ α : ZMod k, butsonLog k H i + Function.const n α = v := by
  constructor
  · rintro ⟨r, hr, α, rfl⟩; obtain ⟨i, rfl⟩ := mem_butsonRowCode.mp hr; exact ⟨i, α, rfl⟩
  · rintro ⟨i, α, rfl⟩; exact ⟨butsonLog k H i, mem_butsonRowCode.mpr ⟨i, rfl⟩, α, rfl⟩

/-- When the row index type `m` is nonempty, `butsonCode k H` is nonempty. -/
theorem butsonCode_nonempty {m n : Type*} [Nonempty m] (k : ℕ) (H : Matrix m n ℂ) :
    (butsonCode k H).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty m›
  exact ⟨butsonLog k H i + Function.const n 0, mem_butsonCode.mpr ⟨i, 0, rfl⟩⟩

/-- Every Butson code `butsonCode k H` is self-complementary. -/
theorem isSelfComplementaryCode_butsonCode {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) :
    Set.IsSelfComplementaryCode (butsonCode k H) := by
  rw [Set.isSelfComplementaryCode_iff]; intro v hv β
  obtain ⟨i, α, rfl⟩ := mem_butsonCode.mp hv
  exact mem_butsonCode.mpr ⟨i, α + β, by ext j; simp [add_assoc]⟩

private lemma butsonLog_row_shift_inj {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℕ} {H : Matrix n n ℂ} (hH : H.IsButsonHadamard k) {i₁ i₂ : n} {α₁ α₂ : ZMod k}
    (heq : butsonLog k H i₁ + Function.const n α₁ = butsonLog k H i₂ + Function.const n α₂) :
    i₁ = i₂ ∧ α₁ = α₂ := by
  have : NeZero k := hH.neZero_phase
  have hi : i₁ = i₂ := by
    by_contra hne
    have hmul : ∀ j : n, H i₁ j * ZMod.stdAddChar α₁ = H i₂ j * ZMod.stdAddChar α₂ := fun j ↦ by
      have hj := congrArg (ZMod.stdAddChar (N := k)) (congrFun heq j)
      simpa [butsonLog_apply, AddChar.map_add_eq_mul,
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₁ j),
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₂ j)] using hj
    have hsum : (∑ j : n, H i₁ j * star (H i₂ j)) * ZMod.stdAddChar α₁ =
        (∑ j : n, H i₂ j * star (H i₂ j)) * ZMod.stdAddChar α₂ := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc H i₁ j * star (H i₂ j) * ZMod.stdAddChar α₁
          = (H i₁ j * ZMod.stdAddChar α₁) * star (H i₂ j) := by ring
        _ = H i₂ j * star (H i₂ j) * ZMod.stdAddChar α₂ := by rw [hmul j]; ring
    have hLHS : ∑ j : n, H i₁ j * star (H i₂ j) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hne] using
        congrFun (congrFun hH.isHadamard.mul_conjTranspose i₁) i₂
    have hRHS : ∑ j : n, H i₂ j * star (H i₂ j) = (Fintype.card n : ℂ) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hH.isHadamard.mul_conjTranspose i₂) i₂
    rw [hLHS, zero_mul, hRHS] at hsum
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ZMod.stdAddChar.val_isUnit α₂).ne_zero hsum.symm
  refine ⟨hi, ?_⟩
  subst hi; obtain ⟨j₀⟩ := ‹Nonempty n›
  have hj₀ := congrFun heq j₀; simp only [Pi.add_apply, Function.const_apply] at hj₀
  exact add_left_cancel hj₀

/-- Any `BH(n, k)` matrix over a nonempty index type `n` generates a Butson code of exact
cardinality `k * |n|`. -/
theorem ncard_butsonCode_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {k : ℕ} {H : Matrix n n ℂ} (hH : H.IsButsonHadamard k) :
    (butsonCode k H).ncard = k * Fintype.card n := by
  have : NeZero k := hH.neZero_phase
  let f : n × ZMod k → n → ZMod k := fun p ↦ butsonLog k H p.1 + Function.const n p.2
  have hrange : Set.range f = butsonCode k H := by ext v; simp [f]
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (butsonLog_row_shift_inj hH h).1 (butsonLog_row_shift_inj hH h).2
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card, mul_comm]

private lemma stdAddChar_sub_eq_star_mul {k : ℕ} [NeZero k] {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ k = 1) (hz₂ : z₂ ^ k = 1) :
    ZMod.stdAddChar (Complex.rootLog k z₂ - Complex.rootLog k z₁) = star z₁ * z₂ := by
  rw [sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    Complex.stdAddChar_rootLog hz₁, Complex.stdAddChar_rootLog hz₂,
    Complex.star_eq_inv_of_pow_eq_one (NeZero.ne k) hz₁]

/-- At prime phase order `q`, the Butson code `butsonCode q H` of any `BH(n, q)` matrix over a
nonempty index type `n` has strength 2. -/
theorem isStrengthTwoCode_butsonCode_of_prime {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {q : ℕ} [NeZero q] (hq : q.Prime) {H : Matrix n n ℂ} (hH : H.IsButsonHadamard q) :
    Set.IsStrengthTwoCode (butsonCode q H) := by
  rw [Set.isStrengthTwoCode_iff_forall_eq]
  intro i j hij a₁ b₁ a₂ b₂
  let N : ZMod q → ℕ := fun d ↦
    (Finset.univ.filter fun r : n ↦ butsonLog q H r j - butsonLog q H r i = d).card
  have hcard_eq : ∀ a b : ZMod q,
      {c ∈ butsonCode q H | c i = a ∧ c j = b}.ncard = N (b - a) := fun a b ↦ by
    refine (Set.ncard_congr
      (fun r _ ↦ butsonLog q H r + Function.const n (a - butsonLog q H r i))
      (fun r hr ↦ by
        have hr' : butsonLog q H r j - butsonLog q H r i = b - a := by simpa using hr
        exact ⟨mem_butsonCode.mpr ⟨r, a - butsonLog q H r i, rfl⟩, by simp,
          by change butsonLog q H r j + (a - butsonLog q H r i) = b; linear_combination hr'⟩)
      (fun _ _ _ _ h ↦ (butsonLog_row_shift_inj hH h).1)
      (fun c hc ↦ by
        obtain ⟨r, α, rfl⟩ := mem_butsonCode.mp hc.1
        have hα : α = a - butsonLog q H r i := eq_sub_of_add_eq' hc.2.1
        subst hα; refine ⟨r, ?_, rfl⟩
        simpa [Finset.mem_coe, Finset.mem_filter] using
          show butsonLog q H r j - butsonLog q H r i = b - a by
            have hcj : butsonLog q H r j + (a - butsonLog q H r i) = b := hc.2.2
            linear_combination hcj)).symm.trans (Set.ncard_coe_finset _)
  have horth : ∑ r : n, star (H r i) * H r j = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hij] using
      congrFun (congrFun hH.isHadamard.conjTranspose_mul i) j
  have hsum_zmod : ∑ d : ZMod q, (N d : ℂ) * ZMod.stdAddChar d = 0 := by
    have hchar : ∀ r : n,
        star (H r i) * H r j = ZMod.stdAddChar (butsonLog q H r j - butsonLog q H r i) :=
      fun r ↦ by
        rw [butsonLog_apply, butsonLog_apply]
        exact (stdAddChar_sub_eq_star_mul (hH.pow_eq_one r i) (hH.pow_eq_one r j)).symm
    simp_rw [hchar] at horth
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod q)))
      (g := fun r : n ↦ butsonLog q H r j - butsonLog q H r i)
      (fun _ _ ↦ Finset.mem_univ _)] at horth
    rw [← horth]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
      Finset.sum_const, nsmul_eq_mul]
  have hsum_fin :
      ∑ k : Fin q, ((N (k : ZMod q) : ℚ) : ℂ) * Complex.zetaRoot q ^ k.val = 0 := by
    have heq : ∑ k : Fin q, ((N (k : ZMod q) : ℚ) : ℂ) * Complex.zetaRoot q ^ k.val =
        ∑ d : ZMod q, (N d : ℂ) * ZMod.stdAddChar d :=
      Finset.sum_bij (fun k _ ↦ (k : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ hk ↦ Fin.ext (by
          have h1 := congrArg ZMod.val hk
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
            Nat.mod_eq_of_lt k₂.isLt] at h1))
        (fun d _ ↦ ⟨⟨d.val, ZMod.val_lt d⟩, Finset.mem_univ _, ZMod.natCast_zmod_val d⟩)
        (fun k _ ↦ by rw [Complex.zetaRoot_pow_nat_eq_stdAddChar]; simp)
    rw [heq, hsum_zmod]
  have hconst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq hq
    (Complex.isPrimitiveRoot_zetaRoot hq.ne_zero) (fun k : Fin q ↦ (N (k : ZMod q) : ℚ))).mp
    hsum_fin
  have hN_eq : ∀ d₁ d₂ : ZMod q, N d₁ = N d₂ := fun d₁ d₂ ↦ by
    have hnat : N ((d₁.val : ℕ) : ZMod q) = N ((d₂.val : ℕ) : ZMod q) :=
      Nat.cast_injective (hconst ⟨d₁.val, ZMod.val_lt d₁⟩ ⟨d₂.val, ZMod.val_lt d₂⟩)
    simpa [ZMod.natCast_zmod_val] using hnat
  rw [hcard_eq, hcard_eq]; exact hN_eq (b₁ - a₁) (b₂ - a₂)

/-- **Covering radius upper bound for prime Butson codes**: for a prime `q` and a `BH(n, q)`
matrix `H` over a nonempty finite index type `n`,
`ρ(butsonCode q H) ≤ ((q - 1) / q) * |n| - (1 / q) * √|n|`. -/
theorem coveringRadius_butsonCode_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {q : ℕ} [NeZero q] (hq : q.Prime) {H : Matrix n n ℂ} (hH : H.IsButsonHadamard q) :
    (TauCeti.coveringRadius (butsonCode q H) : ℝ) ≤
      ((q - 1 : ℝ) / q) * Fintype.card n - (1 / (q : ℝ)) * Real.sqrt (Fintype.card n) := by
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  simpa [hcard] using Set.coveringRadius_le_of_isSelfComplementary_of_isStrengthTwo
    (hq := by rw [hcard]; exact hq.two_le) (butsonCode_nonempty q H)
    (isSelfComplementaryCode_butsonCode q H) (isStrengthTwoCode_butsonCode_of_prime hq hH)

end Matrix

/-! ### 3. Generalized Sylvester Matrices and Reed–Muller Covering Bounds -/

namespace Matrix

/-- For any prime `q`, the Butson code `butsonCode q (sylvesterGenMatrix q m)` coincides with
the first-order generalized Reed–Muller code `TauCeti.reedMullerCode (ZMod q) 1 m`. -/
theorem butsonCode_sylvesterGenMatrix_eq_reedMullerCode (q m : ℕ) [Fact q.Prime] :
    butsonCode q (sylvesterGenMatrix q m) =
      (TauCeti.reedMullerCode (ZMod q) 1 m : Set ((Fin m → ZMod q) → ZMod q)) := by
  have hq : q.Prime := Fact.out
  have hmem_aff : ∀ v : (Fin m → ZMod q) → ZMod q,
      v ∈ butsonCode q (sylvesterGenMatrix q m) ↔
        ∃ (u : Fin m → ZMod q) (α : ZMod q), v = fun y ↦ (∑ i : Fin m, u i * y i) + α := by
    intro v; rw [mem_butsonCode]; refine exists_congr fun u ↦ exists_congr fun α ↦ ?_
    rw [show butsonLog q (sylvesterGenMatrix q m) u = fun y ↦ ∑ i : Fin m, u i * y i by
      ext y; rw [butsonLog_apply, sylvesterGenMatrix_apply, Complex.rootLog_stdAddChar]]
    exact eq_comm
  ext v; constructor
  · intro hv; obtain ⟨u, α, rfl⟩ := (hmem_aff v).mp hv
    have hconst_mem : Function.const (Fin m → ZMod q) (1 : ZMod q) ∈
        TauCeti.reedMullerCode (ZMod q) 1 m := by
      simpa [TauCeti.monomialFun_zero] using TauCeti.monomialFun_mem_reedMullerCode (ZMod q)
        (r := 1) (n := m) (i := 0)
        (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ by rw [ZMod.card]; exact hq.pos) (by simp)
    have hcoord_mem : ∀ i : Fin m, (fun y : Fin m → ZMod q ↦ y i) ∈
        TauCeti.reedMullerCode (ZMod q) 1 m := fun i ↦ by
      have he := TauCeti.monomialFun_mem_reedMullerCode (ZMod q) (r := 1) (n := m)
        (i := Pi.single i 1)
        (TauCeti.mem_reducedExponents_iff.mpr fun j ↦ by
          rw [ZMod.card]; by_cases hij : j = i <;> simp [hij, hq.one_lt, hq.pos])
        (by simp [Pi.single_apply])
      rwa [show TauCeti.monomialFun (ZMod q) (Pi.single i 1) = fun y : Fin m → ZMod q ↦ y i by
        ext y; rw [TauCeti.monomialFun_apply, Fintype.prod_eq_single i] <;>
          [simp; exact fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]] at he
    rw [SetLike.mem_coe, show (fun y : Fin m → ZMod q ↦ (∑ i : Fin m, u i * y i) + α) =
        (∑ i : Fin m, u i • (fun y : Fin m → ZMod q ↦ y i)) +
          α • Function.const (Fin m → ZMod q) (1 : ZMod q) by ext y; simp [smul_eq_mul]]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (hcoord_mem i)) (Submodule.smul_mem _ _ hconst_mem)
  · intro hv
    let affSub : Submodule (ZMod q) ((Fin m → ZMod q) → ZMod q) :=
      { carrier := {w | ∃ (u : Fin m → ZMod q) (α : ZMod q),
          w = fun y ↦ (∑ i : Fin m, u i * y i) + α}
        zero_mem' := ⟨0, 0, by ext y; simp⟩
        add_mem' := fun ⟨u₁, α₁, h₁⟩ ⟨u₂, α₂, h₂⟩ ↦ ⟨u₁ + u₂, α₁ + α₂, by
          subst h₁ h₂; ext y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring⟩
        smul_mem' := fun c _ ⟨u, α, h⟩ ↦ ⟨c • u, c * α, by
          subst h; ext y; simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
            mul_assoc]⟩ }
    have hspan : TauCeti.reedMullerCode (ZMod q) 1 m ≤ affSub := by
      rw [TauCeti.reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ZMod.card] at he
      have hsum : ∑ j : Fin m, e j ≤ 1 := by exact_mod_cast he.2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum with h0 | h1
      · have he0 : e = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
          (h0 ▸ Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        subst he0; exact ⟨0, 1, by ext y; simp⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin m, e i ≠ 0 := by
          by_contra hall; push Not at hall
          have hs0 : ∑ j : Fin m, e j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
        have hei : e i = 1 := by
          have := Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
        have he_other : ∀ j : Fin m, j ≠ i → e j = 0 := fun j hji ↦ by
          have := Finset.add_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            (Finset.mem_univ j) hji.symm; omega
        refine ⟨Pi.single i 1, 0, ?_⟩
        ext y; rw [TauCeti.monomialFun_apply, Fintype.prod_eq_single i (fun j hj ↦ by
            rw [he_other j hj, pow_zero]), hei, pow_one,
          Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp
    exact (hmem_aff v).mpr (hspan hv)

private def solCount {D F : Type*} [Fintype D] [DecidableEq F] (g : D → F) (γ : F) : ℕ :=
  (Finset.univ.filter fun w : D ↦ g w = γ).card

private lemma sum_solCount {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F] (g : D → F) :
    ∑ γ : F, solCount g γ = Fintype.card D := by
  simp only [solCount]
  exact (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
    (t := (Finset.univ : Finset F)) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma card_mul_eq_zmod {q : ℕ} [Fact q.Prime] (δ : ZMod q) :
    (Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 * p.2 = δ).card =
      (if δ = 0 then q else 0) + (q - 1) := by
  by_cases hδ : δ = 0
  · subst hδ; rw [ite_eq_left rfl]
    let A := Finset.image (fun v : ZMod q ↦ ((0 : ZMod q), v)) Finset.univ
    let B := Finset.image (fun u : ZMod q ↦ (u, (0 : ZMod q))) (Finset.univ.erase 0)
    have hsplit : (Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 * p.2 = 0) = A ∪ B := by
      ext ⟨u, v⟩; simp [A, B, mul_eq_zero, eq_comm]; tauto
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h₁; obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp h₂
      exact (Finset.mem_erase.mp hu).1 (Prod.ext_iff.mp (hv.trans hu'.symm)).1.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  · rw [ite_eq_right hδ, zero_add]
    have heq : (Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 * p.2 = δ) =
        Finset.image (fun u : ZMod q ↦ (u, δ / u)) (Finset.univ.erase 0) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, ne_eq, and_true, Prod.ext_iff]
      exact ⟨fun huv ↦ by
          have hu : u ≠ 0 := fun h ↦ hδ (by simpa [h] using huv.symm)
          exact ⟨u, hu, rfl, (div_eq_iff hu).mpr (by rw [mul_comm, huv])⟩,
        fun ⟨w, hw, hw1, hv1⟩ ↦ by rw [← hv1, ← hw1, mul_div_cancel₀ δ hw]⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

private lemma solCount_add_mul {D : Type*} [Fintype D] {q : ℕ} [Fact q.Prime]
    (g : D → ZMod q) (γ : ZMod q) :
    solCount (fun p : (ZMod q × ZMod q) × D ↦ p.1.1 * p.1.2 + g p.2) γ =
      q * solCount g γ + (q - 1) * Fintype.card D := by
  have h1 : solCount (fun p : (ZMod q × ZMod q) × D ↦ p.1.1 * p.1.2 + g p.2) γ =
      ∑ ab : ZMod q × ZMod q, solCount g (γ - ab.1 * ab.2) := by
    simp only [solCount, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ ?_
    simp [show u * v + g w = γ ↔ g w = γ - u * v from
      ⟨eq_sub_of_add_eq', fun h ↦ by rw [h, add_sub_cancel]⟩]
  have h2 : ∑ ab : ZMod q × ZMod q, solCount g (γ - ab.1 * ab.2) =
      ∑ δ : ZMod q, (Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 * p.2 = δ).card *
        solCount g (γ - δ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod q)))
      (g := fun ab : ZMod q × ZMod q ↦ ab.1 * ab.2) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun δ _ ↦ by
      rw [Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2],
        Finset.sum_const, smul_eq_mul]
  have hsum_d : ∑ δ : ZMod q, solCount g (γ - δ) = Fintype.card D := by
    rw [Finset.sum_bij (fun δ _ ↦ γ - δ) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_right_injective h)
      (fun y _ ↦ ⟨γ - y, Finset.mem_univ _, sub_sub_cancel γ y⟩) (fun _ _ ↦ rfl), sum_solCount]
  rw [h1, h2]; simp_rw [card_mul_eq_zmod, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [← Finset.mul_sum, hsum_d, Finset.sum_ite_eq' Finset.univ (0 : ZMod q)]; simp

private lemma solCount_hyperbolic_add_le {q : ℕ} [Fact q.Prime] {D : Type*} [Fintype D]
    {n r : ℕ} (hn : 1 ≤ n) (hD : Fintype.card D = q ^ n) {g : D → ZMod q}
    (hg : ∀ γ : ZMod q, solCount g γ ≤ q ^ (n - 1) + q ^ r) (t : ℕ) (γ : ZMod q) :
    solCount (fun p : (Fin t → ZMod q × ZMod q) × D ↦
        (∑ i : Fin t, (p.1 i).1 * (p.1 i).2) + g p.2) γ ≤
      q ^ (2 * t + n - 1) + q ^ (t + r) := by
  have hq_pos : 1 ≤ q := (Fact.out : q.Prime).one_le
  induction t generalizing γ with
  | zero =>
    have hsc : solCount (fun p : (Fin 0 → ZMod q × ZMod q) × D ↦
        (∑ i : Fin 0, (p.1 i).1 * (p.1 i).2) + g p.2) γ = solCount g γ :=
      Finset.card_bij (fun p _ ↦ p.2) (fun _ hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ Prod.ext (funext fun i ↦ i.elim0) h)
        (fun d hd ↦ ⟨(Fin.elim0, d), by simpa using hd, rfl⟩)
    rw [hsc]; simpa using hg γ
  | succ t ih =>
    let g_tail : (Fin t → ZMod q × ZMod q) × D → ZMod q :=
      fun w ↦ (∑ i : Fin t, (w.1 i).1 * (w.1 i).2) + g w.2
    have heq : solCount (fun p : (Fin (t + 1) → ZMod q × ZMod q) × D ↦
        (∑ i : Fin (t + 1), (p.1 i).1 * (p.1 i).2) + g p.2) γ =
        solCount (fun w : (ZMod q × ZMod q) × ((Fin t → ZMod q × ZMod q) × D) ↦
          w.1.1 * w.1.2 + g_tail w.2) γ :=
      Finset.card_bij (fun p _ ↦ (p.1 0, (Fin.tail p.1, p.2)))
        (fun ⟨_, _⟩ hp ↦ by simpa [g_tail, Fin.sum_univ_succ, Fin.tail, add_assoc] using hp)
        (fun ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ h ↦ by
          have hp0 : p₁ 0 = p₂ 0 := congrArg Prod.fst h
          have hpt : Fin.tail p₁ = Fin.tail p₂ := congrArg (fun x ↦ x.2.1) h
          exact Prod.ext (by rw [← Fin.cons_self_tail p₁, ← Fin.cons_self_tail p₂, hp0, hpt])
            (congrArg (fun x ↦ x.2.2) h))
        (fun ⟨ab, ⟨p, d⟩⟩ hw ↦ ⟨(Fin.cons ab p, d),
          by simpa [g_tail, Fin.sum_univ_succ, Fin.tail, add_assoc] using hw, by simp⟩)
    have hcard : Fintype.card ((Fin t → ZMod q × ZMod q) × D) = q ^ (2 * t + n) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hD]
      rw [← sq, ← pow_mul, ← pow_add]
    have hexp1 : q * q ^ (2 * t + n - 1) = q ^ (2 * t + n) := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * t + n by omega), pow_succ']
    have hexp2 : q * q ^ (t + r) = q ^ (t + 1 + r) := by rw [← pow_succ']; congr 1; omega
    have hexp3 : q ^ (2 * t + n) + (q - 1) * q ^ (2 * t + n) = q ^ (2 * (t + 1) + n - 1) := by
      rw [show q ^ (2 * t + n) + (q - 1) * q ^ (2 * t + n) = (1 + (q - 1)) * q ^ (2 * t + n) by
        ring, Nat.add_sub_cancel' hq_pos, ← pow_succ']; congr 1; omega
    rw [heq, solCount_add_mul (D := (Fin t → ZMod q × ZMod q) × D) (g := g_tail), hcard]
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left q (ih γ)) _).trans_eq ?_
    calc q * (q ^ (2 * t + n - 1) + q ^ (t + r)) + (q - 1) * q ^ (2 * t + n)
        = q * q ^ (2 * t + n - 1) + (q - 1) * q ^ (2 * t + n) + q * q ^ (t + r) := by ring
      _ = q ^ (2 * (t + 1) + n - 1) + q ^ (t + 1 + r) := by rw [hexp1, hexp3, hexp2]

private lemma exists_nonSquare_zmod {q : ℕ} [Fact q.Prime] (hq2 : 2 < q) :
    ∃ ε : ZMod q, ∀ x : ZMod q, x ^ 2 ≠ ε := by
  have hnot_inj : ¬ Function.Injective (fun x : ZMod q ↦ x ^ 2) := fun hinj ↦ by
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast; linear_combination hinj (by ring : (1 : ZMod q) ^ 2 = (-1) ^ 2)
    rw [ZMod.natCast_eq_zero_iff] at h2; have hd := Nat.le_of_dvd (by decide) h2; omega
  simpa [Function.Surjective] using fun hs ↦ hnot_inj ((Finite.injective_iff_surjective).mpr hs)

private lemma card_filter_equiv_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x ↔ Q (e x)) : (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by simpa using (hPQ x).mp (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y,
      by simpa using (hPQ (e.symm y)).mpr (by simpa using (Finset.mem_filter.mp hy).2),
      e.apply_symm_apply y⟩)

private lemma solCount_norm_form {q : ℕ} [Fact q.Prime] (hq2 : 2 < q)
    {ε : ZMod q} (hε : ∀ x : ZMod q, x ^ 2 ≠ ε) (γ : ZMod q) :
    solCount (fun p : ZMod q × ZMod q ↦ p.1 ^ 2 - ε * p.2 ^ 2) γ =
      if γ = 0 then 1 else q + 1 := by
  have hε0 : ε ≠ 0 := fun h ↦ hε 0 (by simp [h])
  have h2 : (2 : ZMod q) ≠ 0 := fun h ↦ by
    have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'; have hd := Nat.le_of_dvd (by decide) h'; omega
  have hsub_ne : ∀ t : ZMod q, t ^ 2 - ε ≠ 0 := fun t h ↦ hε t (sub_eq_zero.mp h)
  by_cases hγ : γ = 0
  · subst hγ; rw [ite_eq_left rfl]
    have h0 : (Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 ^ 2 - ε * p.2 ^ 2 = 0) =
        {(0, 0)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.ext_iff]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ring⟩
      have hv : v = 0 := by_contra fun hv0 ↦ hε (u / v) <| by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hv0)]; linear_combination h
      subst hv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    simp [solCount, h0]
  · rw [ite_eq_right hγ]
    have h1_count : solCount (fun p : ZMod q × ZMod q ↦ p.1 ^ 2 - ε * p.2 ^ 2) 1 = q + 1 := by
      let S := Finset.univ.filter fun p : ZMod q × ZMod q ↦ p.1 ^ 2 - ε * p.2 ^ 2 = 1
      let g : ZMod q → ZMod q × ZMod q :=
        fun t ↦ ((t ^ 2 + ε) / (t ^ 2 - ε), 2 * t / (t ^ 2 - ε))
      have hg_param (t : ZMod q) : (g t).1 ≠ 1 ∧ ε * (g t).2 / ((g t).1 - 1) = t := by
        have ht := hsub_ne t; have h2ε : 2 * ε ≠ 0 := mul_ne_zero h2 hε0
        exact ⟨fun h ↦ h2ε (by linear_combination (div_eq_one_iff_eq ht).mp h), by
          dsimp [g]; rw [show (t ^ 2 + ε) / (t ^ 2 - ε) - 1 = (2 * ε) / (t ^ 2 - ε) by
            field_simp; ring]; field_simp⟩
      have hS_eq : S = insert (1, 0) (Finset.univ.image g) := by
        ext ⟨u, v⟩; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun huv ↦ ?_, ?_⟩
        · have huv' : u ^ 2 - ε * v ^ 2 = 1 := (Finset.mem_filter.mp huv).2
          by_cases hu1 : u = 1
          · subst hu1; have hv0 : v = 0 := sq_eq_zero_iff.mp
              ((mul_eq_zero.mp (by linear_combination -huv' : ε * v ^ 2 = 0)).resolve_left hε0)
            subst hv0; exact Or.inl rfl
          · refine Or.inr ⟨ε * v / (u - 1), ?_⟩
            have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
            have hden : (ε * v / (u - 1)) ^ 2 - ε = (2 * ε) / (u - 1) := by
              field_simp; linear_combination -huv'
            ext <;> dsimp [g] <;> rw [hden] <;> field_simp; linear_combination -huv'
        · rintro (h | ⟨t, ht⟩)
          · rw [h]; simp [S]
          · rw [← ht]; simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and]
            have ht' := hsub_ne t; field_simp; ring
      have hnot_mem : (1, (0 : ZMod q)) ∉ Finset.univ.image g := fun h ↦ by
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact (hg_param t).1 (congrArg Prod.fst ht)
      have hinj : Function.Injective g :=
        fun t₁ t₂ h ↦ by rw [← (hg_param t₁).2, ← (hg_param t₂).2, h]
      change S.card = q + 1
      rw [hS_eq, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, ZMod.card]
    let S₁ : Finset (ZMod q) := Finset.univ.image fun x : ZMod q ↦ x ^ 2
    let S₂ : Finset (ZMod q) := Finset.univ.image fun y : ZMod q ↦ γ + ε * y ^ 2
    have hS_lt : q < 2 * S₁.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod q ↦ x ^ 2)
        (s := Finset.univ) (t := S₁) fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
      have h0_mem : (0 : ZMod q) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by norm_num⟩
      have h0_card : (Finset.univ.filter fun x : ZMod q ↦ x ^ 2 = 0).card = 1 := by
        rw [show (Finset.univ.filter fun x : ZMod q ↦ x ^ 2 = 0) = {0} by ext x; simp,
          Finset.card_singleton]
      rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase S₁ _ h0_mem, h0_card] at hfib
      have hsum_le : ∑ s ∈ S₁.erase 0, (Finset.univ.filter fun x : ZMod q ↦ x ^ 2 = s).card ≤
          2 * (S₁.card - 1) := (Finset.sum_le_sum (g := fun _ ↦ 2) fun s hs ↦ by
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
        have hsub : (Finset.univ.filter fun x : ZMod q ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} :=
          fun x hx ↦ by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2 with h | h <;> simp [h]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem, smul_eq_mul, mul_comm])
      omega
    have hS₂_card : S₂.card = S₁.card := by
      rw [show S₂ = S₁.image fun s ↦ γ + ε * s by ext z; simp [S₁, S₂]]
      exact Finset.card_image_of_injective S₁ (fun _ _ h ↦ mul_left_cancel₀ hε0 (add_left_cancel h))
    have hinter : (S₁ ∩ S₂).Nonempty := by
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
      have hle := Finset.card_le_univ (S₁ ∪ S₂)
      rw [Finset.card_union_of_disjoint hdisj, hS₂_card, ZMod.card] at hle; omega
    obtain ⟨z, hz⟩ := hinter
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
    obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
    have hpt : x₀ ^ 2 - ε * y₀ ^ 2 = γ := by linear_combination hx₀ - hy₀
    let M : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
      ⟨fun p ↦ (p.1 * x₀ + ε * p.2 * y₀, p.1 * y₀ + p.2 * x₀),
       fun p ↦ ((p.1 * x₀ - ε * p.2 * y₀) / γ, (p.2 * x₀ - p.1 * y₀) / γ),
       fun ⟨u, v⟩ ↦ by
         ext <;> dsimp <;> field_simp <;> [linear_combination u * hpt; linear_combination v * hpt],
       fun ⟨x, y⟩ ↦ by
         ext <;> dsimp <;> field_simp <;> [linear_combination x * hpt; linear_combination y * hpt]⟩
    exact (card_filter_equiv_eq M _ _ fun p ↦ by
      dsimp only
      rw [show (M p).1 ^ 2 - ε * (M p).2 ^ 2 = (p.1 ^ 2 - ε * p.2 ^ 2) * γ by
        dsimp [M]; rw [← hpt]; ring]
      exact ⟨fun h ↦ by rw [h, one_mul],
        fun h ↦ mul_right_cancel₀ hγ (by simpa using h)⟩).symm.trans h1_count

private def finConsLinearEquiv (F α : Type*) [Semiring F] [AddCommMonoid α] [Module F α]
    (n : ℕ) : (Fin (n + 1) → α) ≃ₗ[F] α × (Fin n → α) where
  toFun x := (x 0, Fin.tail x); invFun p := Fin.cons p.1 p.2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := Fin.cons_self_tail x; right_inv p := by simp

private def finTwoMulEquiv (F : Type*) [Semiring F] (t : ℕ) :
    (Fin (2 * t) → F) ≃ₗ[F] (Fin t → F × F) where
  toFun x i := (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩)
  invFun p j := if j.val % 2 = 0 then (p ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩).1
    else (p ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩).2
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv x := by
    ext j; by_cases h : j.val % 2 = 0 <;>
      [simp only [h, ↓reduceIte]; simp only [h, ↓reduceIte]] <;>
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i <;> simp [show (2 * i.val) % 2 = 0 by omega,
      show (2 * i.val) / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega]

private lemma linearMap_fin_pairs_eq {F : Type*} [CommRing F] {t : ℕ}
    (φ : (Fin t → F × F) →ₗ[F] F) :
    ∃ a b : Fin t → F, ∀ p : Fin t → F × F,
      φ p = ∑ i : Fin t, (a i * (p i).1 + b i * (p i).2) := by
  refine ⟨fun i ↦ φ (Pi.single i ((1 : F), 0)), fun i ↦ φ (Pi.single i (0, (1 : F))), fun p ↦ ?_⟩
  have hp : p = ∑ i : Fin t, ((p i).1 • (Pi.single i ((1 : F), (0 : F)) : Fin t → F × F) +
      (p i).2 • (Pi.single i ((0 : F), (1 : F)) : Fin t → F × F)) := by
    ext j <;> simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum] <;>
    · rw [Finset.sum_eq_single j]
      · simp
      · exact fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj.symm]
      · simp
  conv_lhs => rw [hp]; simp only [map_sum, map_add, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma linearMap_prod_pair_eq {F D : Type*} [CommRing F] [AddCommMonoid D] [Module F D]
    {m t : ℕ} (e : (Fin m → F) ≃ₗ[F] (Fin t → F × F) × D) (L : (Fin m → F) →ₗ[F] F) :
    ∃ (a b : Fin t → F) (φD : D →ₗ[F] F), ∀ x : Fin m → F,
      L x = (∑ i : Fin t, (a i * ((e x).1 i).1 + b i * ((e x).1 i).2)) + φD (e x).2 := by
  let φ := L.comp e.symm.toLinearMap
  let φ₁ : (Fin t → F × F) →ₗ[F] F :=
    { toFun := fun p ↦ φ (p, 0), map_add' := fun p₁ p₂ ↦ by simpa using φ.map_add (p₁, 0) (p₂, 0)
      map_smul' := fun r p ↦ by simpa using φ.map_smul r (p, 0) }
  let φD : D →ₗ[F] F :=
    { toFun := fun d ↦ φ (0, d), map_add' := fun d₁ d₂ ↦ by simpa using φ.map_add (0, d₁) (0, d₂)
      map_smul' := fun r d ↦ by simpa using φ.map_smul r (0, d) }
  obtain ⟨a, b, hab⟩ := linearMap_fin_pairs_eq φ₁
  refine ⟨a, b, φD, fun x ↦ ?_⟩
  have hφ := congrArg φ (show e x = ((e x).1, 0) + (0, (e x).2) by ext <;> simp)
  rw [map_add] at hφ
  rw [← show φ (e x) = L x by simp [φ], hφ]; exact congrArg (· + φD (e x).2) (hab (e x).1)

private lemma sum_mul_sub_linear {F : Type*} [CommRing F] {t : ℕ} (a b : Fin t → F)
    (p : Fin t → F × F) :
    (∑ i : Fin t, ((p i).1 - b i) * ((p i).2 - a i)) =
      (∑ i : Fin t, (p i).1 * (p i).2) -
        (∑ i : Fin t, (a i * (p i).1 + b i * (p i).2)) + ∑ i : Fin t, a i * b i := by
  have hterm (i : Fin t) : ((p i).1 - b i) * ((p i).2 - a i) =
      (p i).1 * (p i).2 - (a i * (p i).1 + b i * (p i).2) + a i * b i := by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma card_affine_eq_shift_pair {F D : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [Fintype D] [AddCommMonoid D] [Module F D] {m t : ℕ}
    (e : (Fin m → F) ≃ₗ[F] (Fin t → F × F) × D) (hD : D → F)
    (L : (Fin m → F) →ₗ[F] F) (α : F) :
    ∃ (a b : Fin t → F) (φD : D →ₗ[F] F),
      (Finset.univ.filter fun x : Fin m → F ↦
        (∑ i : Fin t, ((e x).1 i).1 * ((e x).1 i).2) + hD (e x).2 = L x + α).card =
      (Finset.univ.filter fun w : (Fin t → F × F) × D ↦
        (∑ i : Fin t, (w.1 i).1 * (w.1 i).2) + (hD w.2 - φD w.2) =
          α + ∑ i : Fin t, a i * b i).card := by
  obtain ⟨a, b, φD, hL⟩ := linearMap_prod_pair_eq e L
  let shift : (Fin t → F × F) × D ≃ (Fin t → F × F) × D :=
    ⟨fun w ↦ (fun i ↦ ((w.1 i).1 - b i, (w.1 i).2 - a i), w.2),
     fun w ↦ (fun i ↦ ((w.1 i).1 + b i, (w.1 i).2 + a i), w.2),
     fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) rfl,
     fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) rfl⟩
  refine ⟨a, b, φD, (card_filter_equiv_eq e.toEquiv _
      (fun w : (Fin t → F × F) × D ↦
        (∑ i : Fin t, (w.1 i).1 * (w.1 i).2) + hD w.2 =
          (∑ i : Fin t, (a i * (w.1 i).1 + b i * (w.1 i).2)) + φD w.2 + α)
      fun x ↦ by simp [hL x]).trans
    (card_filter_equiv_eq shift _ _ fun ⟨p, d⟩ ↦ by
      dsimp [shift]; rw [sum_mul_sub_linear]; constructor <;> intro h <;> linear_combination h)⟩

private lemma card_pairSum_only_sub_linear {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {t : ℕ} (a b : Fin t → F) (α : F) :
    (Finset.univ.filter fun p : Fin t → F × F ↦ (∑ i : Fin t, (p i).1 * (p i).2) =
        (∑ i : Fin t, (a i * (p i).1 + b i * (p i).2)) + α).card =
      (Finset.univ.filter fun p : Fin t → F × F ↦
        (∑ i : Fin t, (p i).1 * (p i).2) = α + ∑ i : Fin t, a i * b i).card :=
  card_filter_equiv_eq ⟨fun p i ↦ ((p i).1 - b i, (p i).2 - a i),
    fun p i ↦ ((p i).1 + b i, (p i).2 + a i),
    fun p ↦ by ext i <;> simp, fun p ↦ by ext i <;> simp⟩ _ _ fun p ↦ by
      dsimp; rw [sum_mul_sub_linear]; constructor <;> intro h <;> linear_combination h

private lemma solCount_hyperbolic_even_le {s : ℕ} (γ : ZMod 2) :
    solCount (fun p : Fin (s + 1) → ZMod 2 × ZMod 2 ↦ ∑ i, (p i).1 * (p i).2) γ ≤
      2 ^ (2 * s + 1) + 2 ^ s := by
  let e : (Fin (s + 1) → ZMod 2 × ZMod 2) ≃ (Fin s → ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    ⟨fun p ↦ (Fin.tail p, p 0), fun x ↦ Fin.cons x.2 x.1, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ by simp⟩
  have hsc := card_filter_equiv_eq e
    (fun p : Fin (s + 1) → ZMod 2 × ZMod 2 ↦ ∑ i, (p i).1 * (p i).2 = γ)
    (fun w : (Fin s → ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ↦
      (∑ i : Fin s, (w.1 i).1 * (w.1 i).2) + w.2.1 * w.2.2 = γ)
    (fun p ↦ by simp [e, Fin.sum_univ_succ, Fin.tail, add_comm])
  change solCount _ γ ≤ _; rw [solCount, hsc]
  have hg : ∀ δ : ZMod 2, solCount (fun w : ZMod 2 × ZMod 2 ↦ w.1 * w.2) δ ≤ 2 ^ (2 - 1) + 2 ^ 0 :=
    fun δ ↦ by fin_cases δ <;> decide
  simpa [solCount] using solCount_hyperbolic_add_le (q := 2) (n := 2) (r := 0) (by decide)
    (by simp [ZMod.card]) hg s γ

private lemma exists_func_sylvester_lower {q m : ℕ} [Fact q.Prime] (hm : 0 < m) :
    ∃ f : (Fin m → ZMod q) → ZMod q, ∀ c ∈ butsonCode q (sylvesterGenMatrix q m),
      (Finset.univ.filter fun x : Fin m → ZMod q ↦ f x = c x).card ≤
        q ^ (m - 1) + q ^ ((m + 1) / 2 - 1) := by
  have hq : q.Prime := Fact.out
  have hc_aff : ∀ c ∈ butsonCode q (sylvesterGenMatrix q m),
      ∃ (L : (Fin m → ZMod q) →ₗ[ZMod q] ZMod q) (α : ZMod q), c = fun x ↦ L x + α := by
    intro c hc; obtain ⟨u, α, rfl⟩ := mem_butsonCode.mp hc
    refine ⟨{ toFun := fun x ↦ ∑ j : Fin m, u j * x j
              map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun r x ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
                exact Finset.sum_congr rfl fun j _ ↦ by ring }, α, ?_⟩
    ext x; simp [butsonLog_apply, sylvesterGenMatrix_apply, Complex.rootLog_stdAddChar]
  rcases eq_or_lt_of_le hq.two_le with rfl | hq2
  · rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      let e := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (finCongr (by omega : s.succ + s.succ = 2 * (s + 1)))).symm.trans
        (finTwoMulEquiv (ZMod 2) (s + 1))
      let f : (Fin (s.succ + s.succ) → ZMod 2) → ZMod 2 :=
        fun x ↦ ∑ i : Fin (s + 1), (e x i).1 * (e x i).2
      refine ⟨f, fun c hc ↦ ?_⟩
      obtain ⟨L, α, rfl⟩ := hc_aff c hc
      obtain ⟨a, b, hab⟩ := linearMap_fin_pairs_eq (L.comp e.symm.toLinearMap)
      have hL (x) : L x = ∑ i : Fin (s + 1), (a i * (e x i).1 + b i * (e x i).2) := by
        simpa [LinearMap.comp_apply] using hab (e x)
      rw [card_filter_equiv_eq e.toEquiv (fun x ↦ f x = L x + α)
          (fun p : Fin (s + 1) → ZMod 2 × ZMod 2 ↦
            ∑ i, (p i).1 * (p i).2 = (∑ i, (a i * (p i).1 + b i * (p i).2)) + α)
          (fun x ↦ by simp [f, hL x]), card_pairSum_only_sub_linear a b α,
        show s.succ + s.succ - 1 = 2 * s + 1 by omega,
        show (s.succ + s.succ + 1) / 2 - 1 = s by omega]
      exact solCount_hyperbolic_even_le _
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ⟨fun _ ↦ 0, fun c _ ↦ (Finset.card_le_univ _).trans (by simp [ZMod.card])⟩
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
        let e : (Fin (2 * (s + 1) + 1) → ZMod 2) ≃ₗ[ZMod 2]
            (Fin (s + 1) → ZMod 2 × ZMod 2) × ZMod 2 :=
          ((finConsLinearEquiv (ZMod 2) (ZMod 2) (2 * (s + 1))).trans
            (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
              (finTwoMulEquiv (ZMod 2) (s + 1)))).trans (LinearEquiv.prodComm _ _ _)
        let f : (Fin (2 * (s + 1) + 1) → ZMod 2) → ZMod 2 :=
          fun x ↦ (∑ i : Fin (s + 1), ((e x).1 i).1 * ((e x).1 i).2) + (0 : ZMod 2)
        refine ⟨f, fun c hc ↦ ?_⟩
        obtain ⟨L, α, rfl⟩ := hc_aff c hc
        obtain ⟨a, b, φD, hcard⟩ := card_affine_eq_shift_pair e (fun _ : ZMod 2 ↦ (0 : ZMod 2)) L α
        let c₀ : ZMod 2 := φD 1
        have hφD (z : ZMod 2) : φD z = c₀ * z := by
          simpa [c₀, smul_eq_mul, mul_comm] using φD.map_smul z 1
        let γ : ZMod 2 := α + ∑ i : Fin (s + 1), a i * b i
        rw [hcard]
        rcases show c₀ = 0 ∨ c₀ = 1 by
            generalize c₀ = y; fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl] with hα0 | hα1
        · rw [show (Finset.univ.filter fun w : (Fin (s + 1) → ZMod 2 × ZMod 2) × ZMod 2 ↦
              (∑ i, (w.1 i).1 * (w.1 i).2) + (0 - φD w.2) = γ) =
              (Finset.univ.filter fun p : Fin (s + 1) → ZMod 2 × ZMod 2 ↦
                ∑ i, (p i).1 * (p i).2 = γ) ×ˢ (Finset.univ : Finset (ZMod 2)) by
              ext ⟨p, z⟩; simp [hφD, hα0],
            Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
          exact (Nat.mul_le_mul_left 2 (solCount_hyperbolic_even_le (s := s) γ)).trans_eq (by
            rw [show 2 * (s + 1) + 1 - 1 = 2 * s + 2 by omega,
              show (2 * (s + 1) + 1 + 1) / 2 - 1 = s + 1 by omega, pow_succ', pow_succ']; ring)
        · have himg : (Finset.univ.filter fun w : (Fin (s + 1) → ZMod 2 × ZMod 2) × ZMod 2 ↦
              (∑ i, (w.1 i).1 * (w.1 i).2) + (0 - φD w.2) = γ) =
              Finset.image (fun p : Fin (s + 1) → ZMod 2 × ZMod 2 ↦
                (p, (∑ i, (p i).1 * (p i).2) - γ)) Finset.univ := by
            ext ⟨p, z⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.ext_iff, hφD, hα1, one_mul, zero_sub]
            exact ⟨fun h ↦ ⟨p, rfl, by linear_combination h⟩,
              fun ⟨q, hq, hz⟩ ↦ by subst hq; rw [← hz]; ring⟩
          rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
            Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
            show 2 * (s + 1) + 1 - 1 = 2 * (s + 1) by omega,
            show (2 * 2) ^ (s + 1) = 2 ^ (2 * (s + 1)) by rw [← sq, ← pow_mul, mul_comm]]
          exact Nat.le_add_right _ _
  · have h2ne : (2 : ZMod q) ≠ 0 := fun h ↦ by
      have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff] at h'; have hd := Nat.le_of_dvd (by decide) h'; omega
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      obtain ⟨ε, hε⟩ := exists_nonSquare_zmod hq2
      have hε0 : ε ≠ 0 := fun h ↦ hε 0 (by simp [h])
      have h2ε : 2 * ε ≠ 0 := mul_ne_zero h2ne hε0
      let e : (Fin (s.succ + s.succ) → ZMod q) ≃ₗ[ZMod q]
          (Fin s → ZMod q × ZMod q) × (ZMod q × ZMod q) :=
        (((LinearEquiv.funCongrLeft (ZMod q) (ZMod q)
          (finCongr (by omega : s.succ + s.succ = 2 * (s + 1)))).symm.trans
          (finTwoMulEquiv (ZMod q) (s + 1))).trans (finConsLinearEquiv _ _ s)).trans
          (LinearEquiv.prodComm _ _ _)
      let f : (Fin (s.succ + s.succ) → ZMod q) → ZMod q := fun x ↦
        (∑ i : Fin s, ((e x).1 i).1 * ((e x).1 i).2) + ((e x).2.1 ^ 2 - ε * (e x).2.2 ^ 2)
      refine ⟨f, fun c hc ↦ ?_⟩
      obtain ⟨L, α, rfl⟩ := hc_aff c hc
      obtain ⟨a, b, φD, hcard⟩ :=
        card_affine_eq_shift_pair e (fun w : ZMod q × ZMod q ↦ w.1 ^ 2 - ε * w.2 ^ 2) L α
      let c₀ : ZMod q := φD (1, 0); let c₁ : ZMod q := φD (0, 1)
      have hφD : ∀ w : ZMod q × ZMod q, φD w = c₀ * w.1 + c₁ * w.2 := fun ⟨w₀, w₁⟩ ↦ by
        have hdec := congrArg φD (show (w₀, w₁) = w₀ • ((1 : ZMod q), 0) + w₁ • (0, (1 : ZMod q)) by
          ext <;> simp)
        rw [map_add, map_smul, map_smul] at hdec; simpa [c₀, c₁, smul_eq_mul, mul_comm] using hdec
      let γ : ZMod q := α + (c₀ / 2) ^ 2 - ε * (c₁ / (2 * ε)) ^ 2 + ∑ i : Fin s, a i * b i
      let shiftD : (Fin s → ZMod q × ZMod q) × (ZMod q × ZMod q) ≃
          (Fin s → ZMod q × ZMod q) × (ZMod q × ZMod q) :=
        ⟨fun ⟨p, w⟩ ↦ (p, (w.1 - c₀ / 2, w.2 + c₁ / (2 * ε))),
         fun ⟨p, w⟩ ↦ (p, (w.1 + c₀ / 2, w.2 - c₁ / (2 * ε))),
         fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
      rw [hcard, card_filter_equiv_eq shiftD _
          (fun w ↦ (∑ i, (w.1 i).1 * (w.1 i).2) + (w.2.1 ^ 2 - ε * w.2.2 ^ 2) = γ)
          fun ⟨p, ⟨w₀, w₁⟩⟩ ↦ by
            dsimp [shiftD, γ]; rw [hφD]
            rw [show (w₀ - c₀ / 2) ^ 2 = w₀ ^ 2 - c₀ * w₀ + (c₀ / 2) ^ 2 by field_simp; ring,
              show ε * (w₁ + c₁ / (2 * ε)) ^ 2 = ε * w₁ ^ 2 + c₁ * w₁ + ε * (c₁ / (2 * ε)) ^ 2 by
                field_simp; ring]
            constructor <;> intro h <;> linear_combination h]
      have hg0 : ∀ δ : ZMod q,
          solCount (fun w : ZMod q × ZMod q ↦ w.1 ^ 2 - ε * w.2 ^ 2) δ ≤ q ^ (2 - 1) + q ^ 0 :=
        fun δ ↦ by rw [solCount_norm_form hq2 hε δ]; split_ifs <;> [exact Nat.le_add_left 1 _; simp]
      have hsol := solCount_hyperbolic_add_le (q := q) (n := 2) (r := 0) (by decide)
        (by simp [ZMod.card, ← sq]) hg0 s γ
      rwa [show 2 * s + 2 - 1 = s.succ + s.succ - 1 by omega,
        show s + 0 = (s.succ + s.succ + 1) / 2 - 1 by omega] at hsol
    · let e : (Fin (2 * t + 1) → ZMod q) ≃ₗ[ZMod q] (Fin t → ZMod q × ZMod q) × ZMod q :=
        ((finConsLinearEquiv (ZMod q) (ZMod q) (2 * t)).trans
          (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (finTwoMulEquiv (ZMod q) t))).trans
          (LinearEquiv.prodComm _ _ _)
      let f : (Fin (2 * t + 1) → ZMod q) → ZMod q :=
        fun x ↦ (∑ i : Fin t, ((e x).1 i).1 * ((e x).1 i).2) + (e x).2 ^ 2
      refine ⟨f, fun c hc ↦ ?_⟩
      obtain ⟨L, α, rfl⟩ := hc_aff c hc
      obtain ⟨a, b, φD, hcard⟩ := card_affine_eq_shift_pair e (fun w : ZMod q ↦ w ^ 2) L α
      let c₀ : ZMod q := φD 1
      have hφD (w : ZMod q) : φD w = c₀ * w := by
        simpa [c₀, smul_eq_mul, mul_comm] using φD.map_smul w 1
      let γ : ZMod q := α + (c₀ / 2) ^ 2 + ∑ i : Fin t, a i * b i
      let shiftD : (Fin t → ZMod q × ZMod q) × ZMod q ≃
          (Fin t → ZMod q × ZMod q) × ZMod q :=
        ⟨fun ⟨p, w⟩ ↦ (p, w - c₀ / 2), fun ⟨p, w⟩ ↦ (p, w + c₀ / 2),
         fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
      rw [hcard, card_filter_equiv_eq shiftD _
          (fun w ↦ (∑ i, (w.1 i).1 * (w.1 i).2) + w.2 ^ 2 = γ) fun ⟨p, w⟩ ↦ by
            dsimp [shiftD, γ]; rw [hφD]
            rw [show (w - c₀ / 2) ^ 2 = w ^ 2 - c₀ * w + (c₀ / 2) ^ 2 by field_simp; ring]
            constructor <;> intro h <;> linear_combination h]
      have hg0 : ∀ δ : ZMod q, solCount (fun w : ZMod q ↦ w ^ 2) δ ≤ q ^ (1 - 1) + q ^ 0 :=
        fun δ ↦ by
          by_cases hex : ∃ w₀ : ZMod q, w₀ ^ 2 = δ
          · obtain ⟨w₀, rfl⟩ := hex
            have hsub : (Finset.univ.filter fun w : ZMod q ↦ w ^ 2 = w₀ ^ 2) ⊆ {w₀, -w₀} :=
              fun w hw ↦ by
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hw).2 with h | h <;>
                  simp [h]
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · push Not at hex
            simp [solCount, show (Finset.univ.filter fun w : ZMod q ↦ w ^ 2 = δ) = ∅ by
              ext w; simp [hex w]]
      have hsol := solCount_hyperbolic_add_le (q := q) (n := 1) (r := 0) le_rfl
        (by simp [ZMod.card]) hg0 t γ
      rw [show 2 * t + 1 - 1 = 2 * t by omega, show (2 * t + 1 + 1) / 2 - 1 = t by omega]
      simpa [solCount] using hsol

/-- **Leducq's covering radius bounds for generalized Sylvester codes**: for any prime `q` and
`m > 0`, the covering radius of `butsonCode q (sylvesterGenMatrix q m)` satisfies
`((q - 1) / q) * q^m - (1 / q) * q^⌈m/2⌉ ≤ ρ(C) ≤ ((q - 1) / q) * q^m - (1 / q) * √(q^m)`. -/
theorem coveringRadius_butsonCode_sylvesterGenMatrix {q m : ℕ} [NeZero q] (hq : q.Prime)
    (hm : 0 < m) :
    ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ (((m + 1) / 2 : ℕ)) ≤
        (TauCeti.coveringRadius (butsonCode q (sylvesterGenMatrix q m)) : ℝ) ∧
      (TauCeti.coveringRadius (butsonCode q (sylvesterGenMatrix q m)) : ℝ) ≤
        ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * Real.sqrt (q ^ m : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_func_sylvester_lower (q := q) (m := m) hm
    have hC := butsonCode_nonempty q (sylvesterGenMatrix q m)
    obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf f hC
    have hcov := TauCeti.hammingDistInf_le_coveringRadius hC f
    have hfc := hf c hc
    have hsum : (Finset.univ.filter fun x : Fin m → ZMod q ↦ f x = c x).card +
        hammingDist f c = q ^ m := by
      simpa [hammingDist, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x ↦ f x = c x)
    have hB_le : q ^ (m - 1) + q ^ ((m + 1) / 2 - 1) ≤ q ^ m := by
      have hpow1 := Nat.pow_le_pow_right hq.one_le (show (m + 1) / 2 - 1 ≤ m - 1 by omega)
      have h2q := Nat.mul_le_mul_right (q ^ (m - 1)) hq.two_le
      have hqm : q * q ^ (m - 1) = q ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      omega
    have hle_real : ((q ^ m - (q ^ (m - 1) + q ^ ((m + 1) / 2 - 1)) : ℕ) : ℝ) ≤
        TauCeti.coveringRadius (butsonCode q (sylvesterGenMatrix q m)) :=
      Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub hB_le, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at hle_real
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hp1 : (q : ℝ) ^ (m - 1) = (q : ℝ) ^ m / q := by
      rw [show (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * q by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]]; field_simp
    have hp2 : (q : ℝ) ^ ((m + 1) / 2 - 1) = (q : ℝ) ^ ((m + 1) / 2) / q := by
      rw [show (q : ℝ) ^ ((m + 1) / 2) = (q : ℝ) ^ ((m + 1) / 2 - 1) * q by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ (m + 1) / 2 by omega), pow_succ]]; field_simp
    rw [hp1, hp2] at hle_real
    calc ((q - 1 : ℝ) / q) * (q ^ m : ℝ) - (1 / (q : ℝ)) * (q : ℝ) ^ (((m + 1) / 2 : ℕ))
        = (q : ℝ) ^ m - ((q : ℝ) ^ m / q + (q : ℝ) ^ ((m + 1) / 2) / q) := by field_simp; ring
      _ ≤ (TauCeti.coveringRadius (butsonCode q (sylvesterGenMatrix q m)) : ℝ) := hle_real
  · simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      coveringRadius_butsonCode_le hq (isButsonHadamard_sylvesterGenMatrix q m)

end Matrix

/-! ### 4. Phase-3 Hamming Distance Formula and Bent Covering Radius Bounds -/

namespace Complex

private lemma two_thirds_one_sub_re_of_cube {z : ℂ} (hz : z ^ 3 = 1) :
    (2 / 3 : ℝ) * (1 - z.re) = if z = 1 then 0 else 1 := by
  by_cases h1 : z = 1
  · subst h1; simp
  · rw [ite_eq_right h1]
    have hcyc : z ^ 2 + z + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hz : (z - 1) * (z ^ 2 + z + 1) = 0)).resolve_left
        (sub_ne_zero.mpr h1)
    have hz_ne : z ≠ 0 := by rintro rfl; simp at hz
    have hstar : z * star z = 1 := by
      rw [Complex.star_eq_inv_of_pow_eq_one (by decide) hz, mul_inv_cancel₀ hz_ne]
    rw [show z ^ 2 = star z from mul_left_cancel₀ hz_ne
      (by calc z * z ^ 2 = z ^ 3 := by ring
            _ = 1 := hz
            _ = z * star z := hstar.symm)] at hcyc
    have hre := congrArg Complex.re hcyc
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith

/-- **Ternary phase Hamming distance formula**: for vectors `v, w : n → ℂ` of cube roots of unity,
`hammingDist (vecRootLog 3 v) (vecRootLog 3 w) = (2 / 3) * (|n| - Re(v ⬝ᵥ star w))`. -/
theorem hammingDist_vecRootLog_three {n : Type*} [Fintype n]
    {v w : n → ℂ} (hv : ∀ i, v i ^ 3 = 1) (hw : ∀ i, w i ^ 3 = 1) :
    (hammingDist (vecRootLog 3 v) (vecRootLog 3 w) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card n - (v ⬝ᵥ star w).re) := by
  have hterm (i : n) : (if vecRootLog 3 v i ≠ vecRootLog 3 w i then (1 : ℝ) else 0) =
      (2 / 3 : ℝ) * (1 - (v i * star (w i)).re) := by
    have hcube : (v i * star (w i)) ^ 3 = 1 := by
      rw [mul_pow, ← star_pow, hv i, hw i, star_one, mul_one]
    have hw_ne : w i ≠ 0 := by rintro h; have hwi := hw i; rw [h] at hwi; simp at hwi
    have hwstar : star (w i) * w i = 1 := by
      rw [Complex.star_eq_inv_of_pow_eq_one (by decide) (hw i), inv_mul_cancel₀ hw_ne]
    have heq_iff : vecRootLog 3 v i = vecRootLog 3 w i ↔ v i * star (w i) = 1 := by
      rw [vecRootLog_apply, vecRootLog_apply, rootLog_eq_iff (hv i) (hw i)]
      exact ⟨fun h ↦ by rw [h, mul_comm, hwstar],
        fun h ↦ by rw [← one_mul (w i), ← h, mul_assoc, hwstar, mul_one]⟩
    rw [two_thirds_one_sub_re_of_cube hcube]
    by_cases h1 : v i * star (w i) = 1
    · rw [ite_eq_right (not_not.mpr (heq_iff.mpr h1)), ite_eq_left h1]
    · rw [ite_eq_left (not_iff_not.mpr heq_iff |>.mpr h1), ite_eq_right h1]
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]; push_cast
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  congr 2; rw [dotProduct, Complex.re_sum]; rfl

/-- Conjugate-left variant of `Complex.hammingDist_vecRootLog_three`:
`hammingDist (vecRootLog 3 v) (vecRootLog 3 w) = (2 / 3) * (|n| - Re(star v ⬝ᵥ w))`. -/
theorem hammingDist_vecRootLog_three_star_left {n : Type*} [Fintype n]
    {v w : n → ℂ} (hv : ∀ i, v i ^ 3 = 1) (hw : ∀ i, w i ^ 3 = 1) :
    (hammingDist (vecRootLog 3 v) (vecRootLog 3 w) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card n - (star v ⬝ᵥ w).re) := by
  rw [hammingDist_vecRootLog_three hv hw,
    show (star v ⬝ᵥ w).re = (v ⬝ᵥ star w).re by
      rw [← show star (v ⬝ᵥ star w) = star v ⬝ᵥ w by simp [dotProduct, star_sum, mul_comm],
        Complex.star_def, Complex.conj_re]]

end Complex

namespace Matrix

/-- **Covering radius bounds for phase-3 Butson codes admitting a bent vector**: if `x` is a
phase-3 `H`-bent vector for `H : Matrix n n ℂ`, then
`(2/3)|n| - (2/3)√|n| ≤ ρ(butsonCode 3 H) ≤ (2/3)|n| - (1/3)√|n|`. -/
theorem coveringRadius_butsonCode_three_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} {x : n → ℂ} (hx : IsBentVector 3 H x) :
    (2 / 3 : ℝ) * Fintype.card n - (2 / 3 : ℝ) * Real.sqrt (Fintype.card n) ≤
        (TauCeti.coveringRadius (butsonCode 3 H) : ℝ) ∧
      (TauCeti.coveringRadius (butsonCode 3 H) : ℝ) ≤
        (2 / 3 : ℝ) * Fintype.card n - (1 / 3 : ℝ) * Real.sqrt (Fintype.card n) := by
  refine ⟨?_, ?_⟩
  · let y : n → ZMod 3 := Complex.vecRootLog 3 (star x)
    have hy_pow (j : n) : (star x j) ^ 3 = 1 := by
      rw [Pi.star_apply, ← star_pow, hx.pow_eq_one j, star_one]
    have hC := butsonCode_nonempty 3 H
    obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hC
    have hcov := TauCeti.hammingDistInf_le_coveringRadius hC y
    obtain ⟨i, α, rfl⟩ := mem_butsonCode.mp hc
    let w : n → ℂ := fun j ↦ H i j * ZMod.stdAddChar α
    have hw_pow (j : n) : w j ^ 3 = 1 := by
      rw [mul_pow, hx.isButson.pow_eq_one i j, one_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        show ((3 : ℕ) : ZMod 3) * α = 0 by rw [ZMod.natCast_self, zero_mul],
        AddChar.map_zero_eq_one]
    have hw_log : Complex.vecRootLog 3 w = butsonLog 3 H i + Function.const n α := by
      ext j; simp only [Complex.vecRootLog_apply, w, Pi.add_apply, butsonLog_apply,
        Function.const_apply]
      rw [Complex.rootLog_mul (hx.isButson.pow_eq_one i j)
        ((Complex.pow_eq_one_iff_exists_zmod 3).mpr ⟨α, rfl⟩), Complex.rootLog_stdAddChar]
    have hdist_eq := Complex.hammingDist_vecRootLog_three_star_left hy_pow hw_pow
    rw [hw_log] at hdist_eq
    have hdot : star (star x) ⬝ᵥ w = ZMod.stdAddChar α * ((H *ᵥ x) i) := by
      rw [star_star]; simp only [dotProduct, w, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hre_le : (star (star x) ⬝ᵥ w).re ≤ Real.sqrt (Fintype.card n) := calc
      (star (star x) ⬝ᵥ w).re ≤ ‖star (star x) ⬝ᵥ w‖ := Complex.re_le_norm _
      _ = ‖ZMod.stdAddChar α‖ * ‖(H *ᵥ x) i‖ := by rw [hdot, norm_mul]
      _ = Real.sqrt (Fintype.card n) := by rw [AddChar.norm_apply, one_mul, hx.norm_mulVec i]
    have hdist_real : (2 / 3 : ℝ) * Fintype.card n - (2 / 3 : ℝ) * Real.sqrt (Fintype.card n) ≤
        (hammingDist y (butsonLog 3 H i + Function.const n α) : ℝ) := by rw [hdist_eq]; linarith
    exact hdist_real.trans (Nat.cast_le.mpr (hdist.symm ▸ hcov))
  · have h := coveringRadius_butsonCode_le (by decide : Nat.Prime 3) hx.isButson
    norm_num at h ⊢; exact h

end Matrix

/-! ### 5. Concrete Non-Vacuous Witnesses -/

namespace Matrix

/-- Concrete witness: the ternary Sylvester Butson code `butsonCode 3 (sylvesterGenMatrix 3 2)`
has exact cardinality `27`. -/
theorem ncard_butsonCode_sylvesterGenMatrix_three_two :
    (butsonCode 3 (sylvesterGenMatrix 3 2)).ncard = 27 := by
  rw [ncard_butsonCode_eq (isButsonHadamard_sylvesterGenMatrix 3 2), Fintype.card_fun,
    Fintype.card_fin, ZMod.card]; norm_num

/-- Concrete witness: `butsonCode 3 (sylvesterGenMatrix 3 2)` has exact covering radius `5`,
where both Leducq bounds coincide. -/
theorem coveringRadius_butsonCode_sylvesterGenMatrix_three_two :
    TauCeti.coveringRadius (butsonCode 3 (sylvesterGenMatrix 3 2)) = 5 := by
  obtain ⟨hl, hu⟩ :=
    coveringRadius_butsonCode_sylvesterGenMatrix (q := 3) (m := 2) (by decide) (by decide)
  norm_num at hl hu
  rw [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hu; norm_num at hu; exact le_antisymm hu hl

/-- Concrete witness: `butsonCode 2 (sylvesterGenMatrix 2 2)` has exact covering radius `1`,
where both Leducq bounds coincide. -/
theorem coveringRadius_butsonCode_sylvesterGenMatrix_two_two :
    TauCeti.coveringRadius (butsonCode 2 (sylvesterGenMatrix 2 2)) = 1 := by
  obtain ⟨hl, hu⟩ :=
    coveringRadius_butsonCode_sylvesterGenMatrix (q := 2) (m := 2) (by decide) (by decide)
  norm_num at hl hu
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hu; norm_num at hu; exact le_antisymm hu hl

end Matrix
