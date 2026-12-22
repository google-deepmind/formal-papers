module

public import PaperLib.Algebra.EvolutionAlgebra.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# General Non-Associative Series, Sums of Nilpotent Ideals, and Associative Radicals

Submodule-relative series (`leftPower`, `subDerivedSeries`, `subRightPower`, `subLeftPower`,
`subLowerPower`), subalgebra and surjective-homomorphism transport, ideal-sum nilpotency, and the
associative series collapse and nilpotent radical:

1. **Left powers and submodule-relative series** (`NonAssocAlgebra`):
   - `leftPower R A` (`A_R^k`), `IsLeftNilpotent R A`, and inclusions among `leftPower`,
     `rightPower`, `lowerPower`, and `derivedSeries`.
   - Submodule-relative `subDerivedSeries`, `subRightPower`, `subLeftPower`, and `subLowerPower`
     with monotonicity, antitonicity, and inclusion chains.
   - `NonUnitalSubalgebra` subtype bridges and surjective `NonUnitalAlgHom` transport.
2. **Sums of nilpotent two-sided ideals**:
   - Lattice interpolation showing `I ⊔ J` is nilpotent whenever `I, J` are nilpotent two-sided
     ideals whose lower powers remain two-sided ideals of `A`.
3. **Associative series and nilpotent radical**:
   - Coincidence `subLowerPower R S k = subRightPower R S k` and
     `subDerivedSeries R S m = subLowerPower R S (2 ^ m)`, giving
     `isSolvable_iff_isNilpotent_of_assoc`, `isRightNilpotent_iff_isNilpotent_of_assoc`, and
     the greatest nilpotent two-sided ideal `assocNilpotentRadical K A` in finite dimension.

## Main declarations

- `NonAssocAlgebra.leftPower`, `NonAssocAlgebra.IsLeftNilpotent`,
  `NonAssocAlgebra.IsNilpotent.isLeftNilpotent`, `NonAssocAlgebra.IsLeftNilpotent.isSolvable`
- `NonAssocAlgebra.subDerivedSeries`, `NonAssocAlgebra.subRightPower`,
  `NonAssocAlgebra.subLeftPower`, `NonAssocAlgebra.subLowerPower`
- `NonAssocAlgebra.isNilpotent_subalgebra_iff`, `NonAssocAlgebra.isRightNilpotent_subalgebra_iff`,
  `NonAssocAlgebra.isSolvable_subalgebra_iff`
- `NonAssocAlgebra.IsNilpotent.map_surjective`, `NonAssocAlgebra.IsRightNilpotent.map_surjective`,
  `NonAssocAlgebra.IsLeftNilpotent.map_surjective`, `NonAssocAlgebra.IsSolvable.map_surjective`
- `NonAssocAlgebra.IsTwoSidedIdealSubmodule.iSup`, `NonAssocAlgebra.IsTwoSidedIdealSubmodule.biSup`,
  `NonAssocAlgebra.isNilpotent_sup_of_subLowerPower_ideal`
- `NonAssocAlgebra.subLowerPower_eq_subRightPower_of_assoc`,
  `NonAssocAlgebra.subDerivedSeries_eq_subLowerPower_two_pow_of_assoc`,
  `NonAssocAlgebra.isRightNilpotent_iff_isNilpotent_of_assoc`,
  `NonAssocAlgebra.isSolvable_iff_isNilpotent_of_assoc`, `NonAssocAlgebra.assocNilpotentRadical`

## References

* Jiarou Jin, Yanyong Hong, *Solvability and nilpotency of transposed Novikov-Poisson algebras*,
  arXiv:2607.00323 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace NonAssocAlgebra

/-! ### 1. Left powers and submodule-relative series -/

section LeftPower
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Left powers: `A_R^1 = A` and `A_R^{k+1} = A * A_R^k` (with `leftPower R A 0 = ⊤`). -/
def leftPower : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => mulSubmodule R ⊤ (leftPower (k + 1))

@[simp, grind =] theorem leftPower_one : leftPower R A 1 = ⊤ := rfl

@[simp, grind =] theorem leftPower_succ {k : ℕ} (hk : 1 ≤ k) :
    leftPower R A (k + 1) = mulSubmodule R ⊤ (leftPower R A k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Left powers are contained in the corresponding lower powers for all `k ≥ 1`. -/
theorem leftPower_le_lowerPower {k : ℕ} (hk : 1 ≤ k) :
    leftPower R A k ≤ lowerPower R A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [leftPower_succ R A (by omega), mulSubmodule_le_iff]
    intro _ _ y hy; rw [Nat.add_comm]
    exact mul_mem_lowerPower (i := 1) (j := m + 1) (by omega) (by omega)
      (by simp : _ ∈ lowerPower R A 1) (ih hy)

/-- A non-associative `R`-algebra `A` is left-nilpotent if `leftPower R A k = ⊥` for some
`k ≥ 1`. -/
def IsLeftNilpotent : Prop := ∃ k ≥ 1, leftPower R A k = ⊥

theorem isLeftNilpotent_def : IsLeftNilpotent R A = (∃ k ≥ 1, leftPower R A k = ⊥) := rfl

@[simp, grind =] theorem isLeftNilpotent_iff :
    IsLeftNilpotent R A ↔ ∃ k ≥ 1, leftPower R A k = ⊥ := Iff.rfl

variable {R A} in
/-- Every nilpotent non-associative algebra is left-nilpotent. -/
theorem IsNilpotent.isLeftNilpotent (h : IsNilpotent R A) : IsLeftNilpotent R A := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, le_bot_iff.mp (hbot ▸ leftPower_le_lowerPower R A hk)⟩

/-- Derived series terms are contained in left powers: `A^{(m)} ≤ A_R^{m+1}`. -/
theorem derivedSeries_le_leftPower (m : ℕ) :
    derivedSeries R A m ≤ leftPower R A (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [derivedSeries_succ, leftPower_succ R A (by omega)]
    exact mulSubmodule_mono le_top ih

variable {R A} in
/-- Every left-nilpotent algebra is solvable. -/
theorem IsLeftNilpotent.isSolvable (h : IsLeftNilpotent R A) : IsSolvable R A := by
  rcases h with ⟨k, hk, hbot⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨m, le_bot_iff.mp (hbot ▸ derivedSeries_le_leftPower R A m)⟩

end LeftPower

section SubmoduleSeries
variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Submodule-relative derived series: `S^{(0)} = S`, `S^{(m+1)} = S^{(m)} * S^{(m)}`. -/
def subDerivedSeries (S : Submodule R A) : ℕ → Submodule R A
  | 0 => S
  | m + 1 => mulSubmodule R (subDerivedSeries S m) (subDerivedSeries S m)

@[simp, grind =] theorem subDerivedSeries_zero (S : Submodule R A) :
    subDerivedSeries R S 0 = S := rfl

@[simp, grind =] theorem subDerivedSeries_succ (S : Submodule R A) (m : ℕ) :
    subDerivedSeries R S (m + 1) =
      mulSubmodule R (subDerivedSeries R S m) (subDerivedSeries R S m) := rfl

@[simp, grind =] theorem subDerivedSeries_top (m : ℕ) :
    subDerivedSeries R (⊤ : Submodule R A) m = derivedSeries R A m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [subDerivedSeries_succ, derivedSeries_succ, ih]

@[gcongr, mono] theorem subDerivedSeries_mono {S T : Submodule R A} (hST : S ≤ T) (m : ℕ) :
    subDerivedSeries R S m ≤ subDerivedSeries R T m := by
  induction m with
  | zero => exact hST
  | succ m ih => exact mulSubmodule_mono ih ih

theorem subDerivedSeries_antitone {S : Submodule R A} (hmul : mulSubmodule R S S ≤ S)
    {m n : ℕ} (hmn : m ≤ n) : subDerivedSeries R S n ≤ subDerivedSeries R S m := by
  have hstep : ∀ k : ℕ, subDerivedSeries R S (k + 1) ≤ subDerivedSeries R S k := fun k ↦ by
    induction k with
    | zero => exact hmul
    | succ k ih => exact mulSubmodule_mono ih ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d)) ih

/-- Submodule-relative right powers: `S_L^1 = S`, `S_L^{k+1} = S_L^k * S`. -/
def subRightPower (S : Submodule R A) : ℕ → Submodule R A
  | 0 => S
  | 1 => S
  | k + 2 => mulSubmodule R (subRightPower S (k + 1)) S

@[simp, grind =] theorem subRightPower_zero (S : Submodule R A) :
    subRightPower R S 0 = S := rfl

@[simp, grind =] theorem subRightPower_one (S : Submodule R A) :
    subRightPower R S 1 = S := rfl

@[simp, grind =] theorem subRightPower_succ (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subRightPower R S (k + 1) = mulSubmodule R (subRightPower R S k) S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

@[simp, grind =] theorem subRightPower_top (k : ℕ) :
    subRightPower R (⊤ : Submodule R A) k = rightPower R A k := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [subRightPower_succ R ⊤ (by omega), rightPower_succ R A (by omega), ih]

@[gcongr, mono] theorem subRightPower_mono {S T : Submodule R A} (hST : S ≤ T) (k : ℕ) :
    subRightPower R S k ≤ subRightPower R T k := by
  rcases k with _ | _ | k
  · exact hST
  · exact hST
  · induction k with
    | zero => exact mulSubmodule_mono hST hST
    | succ k ih =>
      rw [subRightPower_succ R S (by omega), subRightPower_succ R T (by omega)]
      exact mulSubmodule_mono ih hST

theorem subRightPower_antitone {S : Submodule R A} (hmul : mulSubmodule R S S ≤ S)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : subRightPower R S n ≤ subRightPower R S m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → subRightPower R S (k + 1) ≤ subRightPower R S k := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction d with
    | zero => exact hmul
    | succ d ih =>
      rw [subRightPower_succ R S (by omega), subRightPower_succ R S (by omega)]
      exact mulSubmodule_mono ih le_rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

/-- Submodule-relative left powers: `S_R^1 = S`, `S_R^{k+1} = S * S_R^k`. -/
def subLeftPower (S : Submodule R A) : ℕ → Submodule R A
  | 0 => S
  | 1 => S
  | k + 2 => mulSubmodule R S (subLeftPower S (k + 1))

@[simp, grind =] theorem subLeftPower_zero (S : Submodule R A) :
    subLeftPower R S 0 = S := rfl

@[simp, grind =] theorem subLeftPower_one (S : Submodule R A) :
    subLeftPower R S 1 = S := rfl

@[simp, grind =] theorem subLeftPower_succ (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subLeftPower R S (k + 1) = mulSubmodule R S (subLeftPower R S k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

@[simp, grind =] theorem subLeftPower_top (k : ℕ) :
    subLeftPower R (⊤ : Submodule R A) k = leftPower R A k := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [subLeftPower_succ R ⊤ (by omega), leftPower_succ R A (by omega), ih]

@[gcongr, mono] theorem subLeftPower_mono {S T : Submodule R A} (hST : S ≤ T) (k : ℕ) :
    subLeftPower R S k ≤ subLeftPower R T k := by
  rcases k with _ | _ | k
  · exact hST
  · exact hST
  · induction k with
    | zero => exact mulSubmodule_mono hST hST
    | succ k ih =>
      rw [subLeftPower_succ R S (by omega), subLeftPower_succ R T (by omega)]
      exact mulSubmodule_mono hST ih

theorem subLeftPower_antitone {S : Submodule R A} (hmul : mulSubmodule R S S ≤ S)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : subLeftPower R S n ≤ subLeftPower R S m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → subLeftPower R S (k + 1) ≤ subLeftPower R S k := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction d with
    | zero => exact hmul
    | succ d ih =>
      rw [subLeftPower_succ R S (by omega), subLeftPower_succ R S (by omega)]
      exact mulSubmodule_mono le_rfl ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

/-- Submodule-relative lower powers: `S^1 = S` and
`S^k = ∑_{1 ≤ i < k} S^i * S^{k - i}` for `k ≥ 2` (with `subLowerPower R S 0 = S`). -/
def subLowerPower (S : Submodule R A) : ℕ → Submodule R A
  | 0 => S
  | 1 => S
  | k + 2 =>
      ⨆ (i : Fin (k + 1)), mulSubmodule R (subLowerPower S (i.val + 1))
        (subLowerPower S (k + 1 - i.val))
termination_by n => n
decreasing_by all_goals omega

@[simp, grind =] theorem subLowerPower_zero (S : Submodule R A) :
    subLowerPower R S 0 = S := by rw [subLowerPower]

@[simp, grind =] theorem subLowerPower_one (S : Submodule R A) :
    subLowerPower R S 1 = S := by rw [subLowerPower]

@[simp, grind =] theorem subLowerPower_two (S : Submodule R A) :
    subLowerPower R S 2 = mulSubmodule R S S := by
  rw [subLowerPower]
  simp only [Nat.reduceAdd, iSup_unique, Fin.val_eq_zero, zero_add, Nat.sub_zero,
    subLowerPower_one]

/-- For `k ≥ 2`, `subLowerPower R S k = ⨆ i ∈ Finset.Ico 1 k, S^i * S^{k - i}`. -/
theorem subLowerPower_eq_iSup (S : Submodule R A) {k : ℕ} (hk : 2 ≤ k) :
    subLowerPower R S k =
      ⨆ i ∈ Finset.Ico 1 k, mulSubmodule R (subLowerPower R S i) (subLowerPower R S (k - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [subLowerPower]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · have hi : i.val + 1 ∈ Finset.Ico 1 (m + 2) := by simp only [Finset.mem_Ico]; omega
    rw [show m + 1 - i.val = m + 2 - (i.val + 1) by omega]
    exact le_iSup₂ (f := fun j _ ↦
      mulSubmodule R (subLowerPower R S j) (subLowerPower R S (m + 2 - j))) (i.val + 1) hi
  · simp only [Finset.mem_Ico] at hj
    let idx : Fin (m + 1) := ⟨j - 1, by omega⟩
    rw [show m + 2 - j = m + 1 - idx.val by simp [idx]; omega,
      show j = idx.val + 1 by simp [idx]; omega]
    exact le_iSup (fun i : Fin (m + 1) ↦
      mulSubmodule R (subLowerPower R S (i.val + 1)) (subLowerPower R S (m + 1 - i.val))) idx

variable {R} in
theorem mul_mem_subLowerPower {S : Submodule R A} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ subLowerPower R S i) (hy : y ∈ subLowerPower R S j) :
    x * y ∈ subLowerPower R S (i + j) := by
  rw [subLowerPower_eq_iSup R S (by omega)]
  have hiMem : i ∈ Finset.Ico 1 (i + j) := by simp only [Finset.mem_Ico]; omega
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiMem ?_)
  rw [Nat.add_sub_cancel_left]; exact mul_mem_mulSubmodule hx hy

variable {R} in
theorem mulSubmodule_subLowerPower_le {S : Submodule R A} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mulSubmodule R (subLowerPower R S i) (subLowerPower R S j) ≤ subLowerPower R S (i + j) :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ mul_mem_subLowerPower hi hj hx hy

@[simp, grind =] theorem subLowerPower_top {k : ℕ} (hk : 1 ≤ k) :
    subLowerPower R (⊤ : Submodule R A) k = lowerPower R A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp
    · rw [subLowerPower_eq_iSup R ⊤ (by omega), lowerPower_eq_iSup R A (by omega)]
      refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [ih i (by omega) (by omega), ih (k + 2 - i) (by omega) (by omega)]

@[gcongr, mono] theorem subLowerPower_mono {S T : Submodule R A} (hST : S ≤ T) (k : ℕ) :
    subLowerPower R S k ≤ subLowerPower R T k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using hST
    · simpa using hST
    · rw [subLowerPower_eq_iSup R S (by omega), subLowerPower_eq_iSup R T (by omega)]
      refine iSup₂_le fun i hi ↦ ?_
      have hi' := Finset.mem_Ico.mp hi
      refine le_trans (mulSubmodule_mono (ih i hi'.2) (ih (k + 2 - i) (by omega))) ?_
      exact le_iSup₂ (f := fun j _ ↦
        mulSubmodule R (subLowerPower R T j) (subLowerPower R T (k + 2 - j))) i hi

theorem subLowerPower_antitone {S : Submodule R A} (hmul : mulSubmodule R S S ≤ S)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : subLowerPower R S n ≤ subLowerPower R S m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → subLowerPower R S (k + 1) ≤ subLowerPower R S k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · omega
      · simpa using hmul
      · rw [subLowerPower_eq_iSup R S (by omega), subLowerPower_eq_iSup R S (by omega)]
        refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
        by_cases hi1 : i = 1
        · subst hi1; rw [show k + 2 + 1 - 1 = k + 2 by omega]
          have hmem : 1 ∈ Finset.Ico 1 (k + 2) := by simp only [Finset.mem_Ico]; omega
          refine le_trans (mulSubmodule_mono le_rfl (ih (k + 1) (by omega) (by omega))) ?_
          rw [show k + 1 = k + 2 - 1 by omega]
          exact le_iSup_of_le 1 (le_iSup_of_le hmem le_rfl)
        · have hpre : subLowerPower R S i ≤ subLowerPower R S (i - 1) := by
            have := ih (i - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
          have hmem : i - 1 ∈ Finset.Ico 1 (k + 2) := by simp only [Finset.mem_Ico]; omega
          refine le_trans (mulSubmodule_mono hpre le_rfl) ?_
          rw [show k + 2 + 1 - i = k + 2 - (i - 1) by omega]
          exact le_iSup_of_le (i - 1) (le_iSup_of_le hmem le_rfl)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

theorem subRightPower_le_subLowerPower (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subRightPower R S k ≤ subLowerPower R S k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subRightPower_succ R S (by omega)]
    exact mulSubmodule_le_iff.mpr fun _ hx _ hy ↦
      mul_mem_subLowerPower (i := m + 1) (j := 1) (by omega) (by omega) (ih hx) (by simpa using hy)

theorem subLeftPower_le_subLowerPower (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subLeftPower R S k ≤ subLowerPower R S k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subLeftPower_succ R S (by omega), mulSubmodule_le_iff]
    intro _ hx _ hy; rw [Nat.add_comm]
    exact mul_mem_subLowerPower (i := 1) (j := m + 1) (by omega) (by omega)
      (by simpa using hx) (ih hy)

theorem subDerivedSeries_le_subLowerPower (S : Submodule R A) (m : ℕ) :
    subDerivedSeries R S m ≤ subLowerPower R S (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subDerivedSeries_succ, Nat.pow_succ, Nat.mul_two]
    exact mulSubmodule_le_iff.mpr fun _ hx _ hy ↦
      mul_mem_subLowerPower (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
        (ih hx) (ih hy)

theorem subDerivedSeries_le_subLeftPower (S : Submodule R A) {m : ℕ}
    (hmul : mulSubmodule R S S ≤ S) :
    subDerivedSeries R S m ≤ subLeftPower R S (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subDerivedSeries_succ, subLeftPower_succ R S (by omega)]
    exact mulSubmodule_mono (subDerivedSeries_antitone R hmul (Nat.zero_le m)) ih

end SubmoduleSeries

section SubalgebraAndHomBridge
variable (R : Type*) {A B : Type*} [CommRing R] [NonUnitalNonAssocRing A]
  [NonUnitalNonAssocRing B] [Module R A] [Module R B]

private theorem mulSubmodule_map_subalgebra (S : NonUnitalSubalgebra R A) (I J : Submodule R S) :
    (mulSubmodule R I J).map S.toSubmodule.subtype =
      mulSubmodule R (I.map S.toSubmodule.subtype) (J.map S.toSubmodule.subtype) := by
  rw [mulSubmodule_def, mulSubmodule_def, Submodule.map_span]; congr 1; ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, Submodule.subtype_apply]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, h ▸ rfl⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨(⟨x.val, x.property⟩ : S) * ⟨y.val, y.property⟩, ⟨⟨x.val, x.property⟩, hx, ⟨y.val,
          y.property⟩, hy, rfl⟩, h ▸ rfl⟩⟩

private theorem top_map_subalgebra (S : NonUnitalSubalgebra R A) :
    (⊤ : Submodule R S).map S.toSubmodule.subtype = S.toSubmodule := by ext a; simp

theorem lowerPower_map_subtype (S : NonUnitalSubalgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    (lowerPower R S k).map S.toSubmodule.subtype = subLowerPower R S.toSubmodule k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [lowerPower_one, subLowerPower_one, top_map_subalgebra]
    · rw [lowerPower_eq_iSup R S (by omega), subLowerPower_eq_iSup R S.toSubmodule (by omega),
        Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map_subalgebra, ih i (by omega) (by omega),
        ih (k + 2 - i) (by omega) (by omega)]

theorem rightPower_map_subtype (S : NonUnitalSubalgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    (rightPower R S k).map S.toSubmodule.subtype = subRightPower R S.toSubmodule k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => rw [rightPower_one, subRightPower_one, top_map_subalgebra]
  | succ m ih =>
    rw [rightPower_succ R S (by omega), subRightPower_succ R S.toSubmodule (by omega),
      mulSubmodule_map_subalgebra, ih, top_map_subalgebra]

theorem derivedSeries_map_subtype (S : NonUnitalSubalgebra R A) (m : ℕ) :
    (derivedSeries R S m).map S.toSubmodule.subtype = subDerivedSeries R S.toSubmodule m := by
  induction m with
  | zero => rw [derivedSeries_zero, subDerivedSeries_zero, top_map_subalgebra]
  | succ m ih => rw [derivedSeries_succ, subDerivedSeries_succ, mulSubmodule_map_subalgebra, ih]

private theorem map_subtype_eq_bot_iff (S : NonUnitalSubalgebra R A) (I : Submodule R S) :
    I.map S.toSubmodule.subtype = ⊥ ↔ I = ⊥ := by
  simp only [Submodule.eq_bot_iff, Submodule.mem_map, Submodule.subtype_apply,
    forall_exists_index, and_imp]
  exact ⟨fun h x hx ↦ Subtype.ext (h x x hx rfl),
    fun h _ x hx heq ↦ heq ▸ congrArg Subtype.val (h x hx)⟩

theorem isNilpotent_subalgebra_iff (S : NonUnitalSubalgebra R A) :
    IsNilpotent R S ↔ ∃ k ≥ 1, subLowerPower R S.toSubmodule k = ⊥ := by
  simp only [isNilpotent_iff]
  refine ⟨fun ⟨k, hk, hbot⟩ ↦
      ⟨k, hk, by rw [← lowerPower_map_subtype R S hk, hbot, Submodule.map_bot]⟩,
    fun ⟨k, hk, hbot⟩ ↦ ⟨k, hk, (map_subtype_eq_bot_iff R S _).mp <| by
      rw [lowerPower_map_subtype R S hk, hbot]⟩⟩

theorem isRightNilpotent_subalgebra_iff (S : NonUnitalSubalgebra R A) :
    IsRightNilpotent R S ↔ ∃ k ≥ 1, subRightPower R S.toSubmodule k = ⊥ := by
  simp only [isRightNilpotent_iff]
  refine ⟨fun ⟨k, hk, hbot⟩ ↦
      ⟨k, hk, by rw [← rightPower_map_subtype R S hk, hbot, Submodule.map_bot]⟩,
    fun ⟨k, hk, hbot⟩ ↦ ⟨k, hk, (map_subtype_eq_bot_iff R S _).mp <| by
      rw [rightPower_map_subtype R S hk, hbot]⟩⟩

theorem isSolvable_subalgebra_iff (S : NonUnitalSubalgebra R A) :
    IsSolvable R S ↔ ∃ m : ℕ, subDerivedSeries R S.toSubmodule m = ⊥ := by
  simp only [isSolvable_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← derivedSeries_map_subtype R S m, hm, Submodule.map_bot]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, (map_subtype_eq_bot_iff R S _).mp <| by
      rw [derivedSeries_map_subtype R S m, hm]⟩⟩

variable {R} in
theorem IsNilpotent.nonUnitalSubalgebra (h : IsNilpotent R A) (S : NonUnitalSubalgebra R A) :
    IsNilpotent R S := by
  rcases h with ⟨k, hk, hbot⟩
  refine (isNilpotent_subalgebra_iff R S).mpr ⟨k, hk, le_bot_iff.mp ?_⟩
  rw [← hbot, ← subLowerPower_top R hk]; exact subLowerPower_mono R le_top k

variable {R} in
theorem IsRightNilpotent.nonUnitalSubalgebra (h : IsRightNilpotent R A)
    (S : NonUnitalSubalgebra R A) : IsRightNilpotent R S := by
  rcases h with ⟨k, hk, hbot⟩
  refine (isRightNilpotent_subalgebra_iff R S).mpr ⟨k, hk, le_bot_iff.mp ?_⟩
  rw [← hbot, ← subRightPower_top R k]; exact subRightPower_mono R le_top k

variable {R} in
theorem IsSolvable.nonUnitalSubalgebra (h : IsSolvable R A) (S : NonUnitalSubalgebra R A) :
    IsSolvable R S := by
  rcases h with ⟨m, hm⟩
  refine (isSolvable_subalgebra_iff R S).mpr ⟨m, le_bot_iff.mp ?_⟩
  rw [← hm, ← subDerivedSeries_top R m]; exact subDerivedSeries_mono R le_top m

/-- Forget the multiplication on a non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B`,
yielding an `R`-linear map `A →ₗ[R] B`. -/
def NonUnitalAlgHom.toLinearMap' (f : A →ₙₐ[R] B) : A →ₗ[R] B where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f

@[simp, grind =] theorem NonUnitalAlgHom.toLinearMap'_apply (f : A →ₙₐ[R] B) (x : A) :
    NonUnitalAlgHom.toLinearMap' R f x = f x := rfl

private theorem mulSubmodule_map_hom (f : A →ₙₐ[R] B) (I J : Submodule R A) :
    (mulSubmodule R I J).map (NonUnitalAlgHom.toLinearMap' R f) =
      mulSubmodule R (I.map (NonUnitalAlgHom.toLinearMap' R f))
        (J.map (NonUnitalAlgHom.toLinearMap' R f)) := by
  rw [mulSubmodule_def, mulSubmodule_def, Submodule.map_span]; congr 1; ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨NonUnitalAlgHom.toLinearMap' R f x, ⟨x, hx, rfl⟩,
        NonUnitalAlgHom.toLinearMap' R f y, ⟨y, hy, rfl⟩, h ▸ map_mul f x y⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x * y, ⟨x, hx, y, hy, rfl⟩, h ▸ map_mul f x y⟩⟩

theorem lowerPower_map_of_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) {k : ℕ}
    (hk : 1 ≤ k) :
    (lowerPower R A k).map (NonUnitalAlgHom.toLinearMap' R f) = lowerPower R B k := by
  have htop : (⊤ : Submodule R A).map (NonUnitalAlgHom.toLinearMap' R f) = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simpa [lowerPower_one] using htop
    · rw [lowerPower_eq_iSup R A (by omega), lowerPower_eq_iSup R B (by omega), Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map_hom, ih i (by omega) hi.1, ih (k + 2 - i) (by omega) (by omega)]

theorem rightPower_map_of_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) {k : ℕ}
    (hk : 1 ≤ k) :
    (rightPower R A k).map (NonUnitalAlgHom.toLinearMap' R f) = rightPower R B k := by
  have htop : (⊤ : Submodule R A).map (NonUnitalAlgHom.toLinearMap' R f) = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => exact htop
  | succ m ih =>
    rw [rightPower_succ R A (by omega), rightPower_succ R B (by omega), mulSubmodule_map_hom,
      ih, htop]

theorem leftPower_map_of_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) {k : ℕ}
    (hk : 1 ≤ k) :
    (leftPower R A k).map (NonUnitalAlgHom.toLinearMap' R f) = leftPower R B k := by
  have htop : (⊤ : Submodule R A).map (NonUnitalAlgHom.toLinearMap' R f) = ⊤ := by
    rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => exact htop
  | succ m ih =>
    rw [leftPower_succ R A (by omega), leftPower_succ R B (by omega), mulSubmodule_map_hom,
      htop, ih]

theorem derivedSeries_map_of_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) (m : ℕ) :
    (derivedSeries R A m).map (NonUnitalAlgHom.toLinearMap' R f) = derivedSeries R B m := by
  induction m with
  | zero => rw [derivedSeries_zero, derivedSeries_zero, Submodule.map_top]
            exact LinearMap.range_eq_top.mpr hf
  | succ m ih => rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom, ih]

variable {R} in
theorem IsNilpotent.map_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    (h : IsNilpotent R A) : IsNilpotent R B := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, by rw [← lowerPower_map_of_surjective R hf hk, hbot, Submodule.map_bot]⟩

variable {R} in
theorem IsRightNilpotent.map_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    (h : IsRightNilpotent R A) : IsRightNilpotent R B := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, by rw [← rightPower_map_of_surjective R hf hk, hbot, Submodule.map_bot]⟩

variable {R} in
theorem IsLeftNilpotent.map_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    (h : IsLeftNilpotent R A) : IsLeftNilpotent R B := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, by rw [← leftPower_map_of_surjective R hf hk, hbot, Submodule.map_bot]⟩

variable {R} in
theorem IsSolvable.map_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    (h : IsSolvable R A) : IsSolvable R B := by
  rcases h with ⟨m, hm⟩
  exact ⟨m, by rw [← derivedSeries_map_of_surjective R hf m, hm, Submodule.map_bot]⟩

end SubalgebraAndHomBridge

/-! ### 2. Sum of nilpotent two-sided ideals -/

section IdealSum
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

theorem IsTwoSidedIdealSubmodule.mulSubmodule_le_inf {I J : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (hJ : IsTwoSidedIdealSubmodule R J) :
    mulSubmodule R I J ≤ I ⊓ J :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦ ⟨hI.2 _ hx _, hJ.1 _ _ hy⟩

theorem IsTwoSidedIdealSubmodule.sup {I J : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (hJ : IsTwoSidedIdealSubmodule R J) :
    IsTwoSidedIdealSubmodule R (I ⊔ J) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [mul_add]; exact Submodule.add_mem_sup (hI.1 a u hu) (hJ.1 a v hv)
  · rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [add_mul]; exact Submodule.add_mem_sup (hI.2 u hu a) (hJ.2 v hv a)

/-- Any supremum of two-sided ideal submodules is a two-sided ideal submodule. -/
theorem IsTwoSidedIdealSubmodule.iSup [IsScalarTower R A A] [SMulCommClass R A A]
    {ι : Type*} (f : ι → Submodule R A) (hf : ∀ i : ι, IsTwoSidedIdealSubmodule R (f i)) :
    IsTwoSidedIdealSubmodule R (⨆ i : ι, f i) := by
  refine ⟨fun a _ hx ↦ ?_, fun _ hx a ↦ ?_⟩
  · exact (iSup_le fun i y hy ↦ Submodule.mem_iSup_of_mem i ((hf i).1 a y hy) :
      ⨆ i : ι, f i ≤ (⨆ i : ι, f i).comap (LinearMap.mulLeft R a)) hx
  · exact (iSup_le fun i y hy ↦ Submodule.mem_iSup_of_mem i ((hf i).2 y hy a) :
      ⨆ i : ι, f i ≤ (⨆ i : ι, f i).comap (LinearMap.mulRight R a)) hx

/-- Any bounded supremum `⨆ i, ⨆ (_ : p i), f i` of two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdealSubmodule.biSup [IsScalarTower R A A] [SMulCommClass R A A]
    {ι : Type*} (p : ι → Prop) (f : ι → Submodule R A)
    (hf : ∀ i : ι, p i → IsTwoSidedIdealSubmodule R (f i)) :
    IsTwoSidedIdealSubmodule R (⨆ (i : ι) (_ : p i), f i) := by
  refine ⟨fun a _ hx ↦ ?_, fun _ hx a ↦ ?_⟩
  · exact (iSup₂_le fun i hi y hy ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi ((hf i hi).1 a y hy) :
      ⨆ (i : ι) (_ : p i), f i ≤ (⨆ (i : ι) (_ : p i), f i).comap (LinearMap.mulLeft R a)) hx
  · exact (iSup₂_le fun i hi y hy ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi ((hf i hi).2 y hy a) :
      ⨆ (i : ι) (_ : p i), f i ≤ (⨆ (i : ι) (_ : p i), f i).comap (LinearMap.mulRight R a)) hx

theorem mulSubmodule_sup_left_le {I₁ I₂ J K : Submodule R A}
    (h₁ : mulSubmodule R I₁ J ≤ K) (h₂ : mulSubmodule R I₂ J ≤ K) :
    mulSubmodule R (I₁ ⊔ I₂) J ≤ K := by
  rw [mulSubmodule_le_iff]; intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [add_mul]
  exact K.add_mem (mulSubmodule_le_iff.mp h₁ u hu y hy) (mulSubmodule_le_iff.mp h₂ v hv y hy)

private theorem mulSubmodule_sup_right_le {I J₁ J₂ K : Submodule R A}
    (h₁ : mulSubmodule R I J₁ ≤ K) (h₂ : mulSubmodule R I J₂ ≤ K) :
    mulSubmodule R I (J₁ ⊔ J₂) ≤ K := by
  rw [mulSubmodule_le_iff]; intro x hx y hy
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [mul_add]
  exact K.add_mem (mulSubmodule_le_iff.mp h₁ x hx u hu) (mulSubmodule_le_iff.mp h₂ x hx v hv)

private theorem mulSubmodule_finset_biSup_left {ι : Type*} (s : Finset ι)
    (f : ι → Submodule R A) (J K : Submodule R A) :
    (∀ i ∈ s, mulSubmodule R (f i) J ≤ K) →
      mulSubmodule R (⨆ i ∈ s, f i) J ≤ K := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro _; simp only [Finset.notMem_empty, iSup_false, iSup_bot, mulSubmodule_le_iff]
    intro x hx y _; simp only [Submodule.mem_bot] at hx; subst hx; simp
  | insert a s' _ ih =>
    intro hJ; rw [Finset.iSup_insert]
    exact mulSubmodule_sup_left_le (hJ a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi))

private theorem mulSubmodule_finset_biSup_right {κ : Type*} (t : Finset κ)
    (I : Submodule R A) (g : κ → Submodule R A) (K : Submodule R A) :
    (∀ j ∈ t, mulSubmodule R I (g j) ≤ K) →
      mulSubmodule R I (⨆ j ∈ t, g j) ≤ K := by
  classical
  induction t using Finset.induction with
  | empty =>
    intro _; simp only [Finset.notMem_empty, iSup_false, iSup_bot, mulSubmodule_le_iff]
    intro x _ y hy; simp only [Submodule.mem_bot] at hy; subst hy; simp
  | insert b t' _ ih =>
    intro hJ; rw [Finset.iSup_insert]
    exact mulSubmodule_sup_right_le (hJ b (Finset.mem_insert_self b t'))
      (ih fun j hj ↦ hJ j (Finset.mem_insert_of_mem hj))

private theorem mulSubmodule_finset_biSup_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → Submodule R A) (g : κ → Submodule R A) (K : Submodule R A)
    (h : ∀ i ∈ s, ∀ j ∈ t, mulSubmodule R (f i) (g j) ≤ K) :
    mulSubmodule R (⨆ i ∈ s, f i) (⨆ j ∈ t, g j) ≤ K :=
  mulSubmodule_finset_biSup_left s f _ K fun i hi ↦
    mulSubmodule_finset_biSup_right t (f i) g K (h i hi)

variable (R) in
private def idealPowGuard (I : Submodule R A) : ℕ → Submodule R A
  | 0 => ⊤
  | n + 1 => subLowerPower R I (n + 1)

private theorem mul_mem_idealPowGuard {I : Submodule R A}
    (hpow : ∀ k ≥ 1, IsTwoSidedIdealSubmodule R (subLowerPower R I k))
    (p₁ p₂ : ℕ) {x y : A} (hx : x ∈ idealPowGuard R I p₁) (hy : y ∈ idealPowGuard R I p₂) :
    x * y ∈ idealPowGuard R I (p₁ + p₂) := by
  rcases p₁ with _ | p₁ <;> rcases p₂ with _ | p₂
  · simp [idealPowGuard]
  · rw [Nat.zero_add]; exact (hpow (p₂ + 1) (by omega)).1 x y hy
  · simp only [idealPowGuard] at hx ⊢; exact (hpow (p₁ + 1) (by omega)).2 x hx y
  · exact mul_mem_subLowerPower (i := p₁ + 1) (j := p₂ + 1) (by omega) (by omega) hx hy

/-- If `I` and `J` are two-sided ideals whose lower powers are all two-sided ideals of `A`, and
`I^a = ⊥`, `J^b = ⊥` (`1 ≤ a`, `1 ≤ b`), then `(I ⊔ J)^(a + b - 1) = ⊥`. -/
theorem isNilpotent_sup_of_subLowerPower_ideal {I J : Submodule R A}
    (hIpow : ∀ k ≥ 1, IsTwoSidedIdealSubmodule R (subLowerPower R I k))
    (hJpow : ∀ k ≥ 1, IsTwoSidedIdealSubmodule R (subLowerPower R J k))
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hIa : subLowerPower R I a = ⊥) (hJb : subLowerPower R J b = ⊥) :
    subLowerPower R (I ⊔ J) (a + b - 1) = ⊥ := by
  have hle : ∀ n ≥ 1, subLowerPower R (I ⊔ J) n ≤
      ⨆ p ∈ Finset.range (n + 1), idealPowGuard R I p ⊓ idealPowGuard R J (n - p) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · omega
      · rw [subLowerPower_one]
        refine sup_le ?_ ?_
        · refine le_trans ?_ (le_iSup₂ (f := fun p _ ↦
            idealPowGuard R I p ⊓ idealPowGuard R J (1 - p)) 1 (Finset.mem_range.mpr (by omega)))
          simp [idealPowGuard]
        · refine le_trans ?_ (le_iSup₂ (f := fun p _ ↦
            idealPowGuard R I p ⊓ idealPowGuard R J (1 - p)) 0 (Finset.mem_range.mpr (by omega)))
          simp [idealPowGuard]
      · rw [subLowerPower_eq_iSup R (I ⊔ J) (by omega)]
        refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
        refine le_trans (mulSubmodule_mono (ih i (by omega) (by omega))
          (ih (n + 2 - i) (by omega) (by omega))) ?_
        refine mulSubmodule_finset_biSup_le _ _ _ _ _ fun p₁ hp₁ p₂ hp₂ ↦ ?_
        simp only [Finset.mem_range] at hp₁ hp₂
        have hmem : p₁ + p₂ ∈ Finset.range (n + 2 + 1) := Finset.mem_range.mpr (by omega)
        refine le_trans ?_ (le_iSup₂ (f := fun r _ ↦
          idealPowGuard R I r ⊓ idealPowGuard R J (n + 2 - r)) (p₁ + p₂) hmem)
        rw [mulSubmodule_le_iff]; intro x hx y hy
        rw [show n + 2 - (p₁ + p₂) = (i - p₁) + (n + 2 - i - p₂) by omega]
        exact ⟨mul_mem_idealPowGuard hIpow p₁ p₂ hx.1 hy.1,
          mul_mem_idealPowGuard hJpow (i - p₁) (n + 2 - i - p₂) hx.2 hy.2⟩
  refine le_bot_iff.mp (le_trans (hle (a + b - 1) (by omega)) (iSup₂_le fun p hp ↦ ?_))
  simp only [Finset.mem_range] at hp
  have hantiI : ∀ m ≥ a, subLowerPower R I m = ⊥ := fun m hm ↦ by
    have hmulI : mulSubmodule R I I ≤ I := mulSubmodule_le_iff.mpr fun _ hx _ _ ↦ by
      rw [← subLowerPower_one R I]; exact (hIpow 1 le_rfl).2 _ (by simpa using hx) _
    exact le_bot_iff.mp (hIa ▸ subLowerPower_antitone R hmulI ha hm)
  have hantiJ : ∀ m ≥ b, subLowerPower R J m = ⊥ := fun m hm ↦ by
    have hmulJ : mulSubmodule R J J ≤ J := mulSubmodule_le_iff.mpr fun _ hx _ _ ↦ by
      rw [← subLowerPower_one R J]; exact (hJpow 1 le_rfl).2 _ (by simpa using hx) _
    exact le_bot_iff.mp (hJb ▸ subLowerPower_antitone R hmulJ hb hm)
  by_cases hpa : a ≤ p
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hpa
    have hzero : idealPowGuard R I (d + a) = ⊥ := by
      have ⟨m, hm⟩ : ∃ m, d + a = m + 1 := ⟨d + a - 1, by omega⟩
      rw [hm, idealPowGuard, ← hm]; exact hantiI (d + a) (by omega)
    rw [hzero]; exact inf_le_left
  · have hqb : b ≤ a + b - 1 - p := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hqb
    have hzero : idealPowGuard R J (a + b - 1 - p) = ⊥ := by
      rw [hd]; have ⟨m, hm⟩ : ∃ m, d + b = m + 1 := ⟨d + b - 1, by omega⟩
      rw [hm, idealPowGuard, ← hm]; exact hantiJ (d + b) (by omega)
    rw [hzero]; exact inf_le_right

end IdealSum

/-! ### 3. Associative algebra series and nilpotent radical -/

section Associative
variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- In an associative algebra, the product of two two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdealSubmodule.mulSubmodule_of_assoc {I J : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (hJ : IsTwoSidedIdealSubmodule R J) :
    IsTwoSidedIdealSubmodule R (mulSubmodule R I J) := by
  refine ⟨fun a z hz ↦ ?_, fun z hz a ↦ ?_⟩
  · induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨x, hx, y, hy, rfl⟩; rw [← mul_assoc]
                 exact mul_mem_mulSubmodule (hI.1 a x hx) hy
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨x, hx, y, hy, rfl⟩; rw [mul_assoc]
                 exact mul_mem_mulSubmodule hx (hJ.2 y hy a)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- In an associative algebra, every lower power of a two-sided ideal is a two-sided ideal. -/
theorem IsTwoSidedIdealSubmodule.subLowerPower_of_assoc {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (k : ℕ) :
    IsTwoSidedIdealSubmodule R (subLowerPower R I k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using hI
    · simpa using hI
    · rw [subLowerPower_eq_iSup R I (by omega)]
      refine IsTwoSidedIdealSubmodule.biSup (fun i ↦ i ∈ Finset.Ico 1 (k + 2)) _ fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      exact IsTwoSidedIdealSubmodule.mulSubmodule_of_assoc R (ih i (by omega))
        (ih (k + 2 - i) (by omega))

/-- In an associative algebra, the sum of two nilpotent two-sided ideals is nilpotent. -/
theorem isNilpotent_sup_of_assoc {I J : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (hJ : IsTwoSidedIdealSubmodule R J)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hIa : subLowerPower R I a = ⊥) (hJb : subLowerPower R J b = ⊥) :
    subLowerPower R (I ⊔ J) (a + b - 1) = ⊥ :=
  isNilpotent_sup_of_subLowerPower_ideal
    (fun k _ ↦ hI.subLowerPower_of_assoc R k)
    (fun k _ ↦ hJ.subLowerPower_of_assoc R k) ha hb hIa hJb

omit [IsScalarTower R A A] in
theorem subRightPower_mul_le_subRightPower_of_assoc (S : Submodule R A) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mulSubmodule R (subRightPower R S i) (subRightPower R S j) ≤ subRightPower R S (i + j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m with
  | zero => rw [subRightPower_one, ← subRightPower_succ R S hi]
  | succ m ih =>
    rw [subRightPower_succ R S (k := m + 1) (by omega),
      show i + (m + 1 + 1) = i + (m + 1) + 1 by omega,
      subRightPower_succ R S (k := i + (m + 1)) (by omega), mulSubmodule_le_iff]
    intro x hx z hz
    induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨y, hy, s, hs, rfl⟩; rw [← mul_assoc]
                 exact mul_mem_mulSubmodule (mulSubmodule_le_iff.mp ih x hx y hy) hs
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

omit [SMulCommClass R A A] in
theorem subRightPower_le_mulSubmodule_of_assoc (S : Submodule R A) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    subRightPower R S (i + j) ≤ mulSubmodule R (subRightPower R S i) (subRightPower R S j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m with
  | zero => rw [subRightPower_one, subRightPower_succ R S hi]
  | succ m ih =>
    rw [show i + (m + 1 + 1) = i + (m + 1) + 1 by omega,
      subRightPower_succ R S (k := i + (m + 1)) (by omega),
      subRightPower_succ R S (k := m + 1) (by omega)]
    refine le_trans (mulSubmodule_mono ih le_rfl) ?_
    rw [mulSubmodule_le_iff]; intro z hz s hs
    induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨x, hx, y, hy, rfl⟩; rw [mul_assoc]
                 exact mul_mem_mulSubmodule hx (mul_mem_mulSubmodule hy hs)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

omit [IsScalarTower R A A] in
/-- In an associative algebra, `subLowerPower R S k = subRightPower R S k` for all `k ≥ 1`. -/
theorem subLowerPower_eq_subRightPower_of_assoc (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subLowerPower R S k = subRightPower R S k := by
  refine le_antisymm ?_ (subRightPower_le_subLowerPower R S hk)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp
    · rw [subLowerPower_eq_iSup R S (by omega)]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      refine le_trans (mulSubmodule_mono (ih i (by omega) (by omega))
        (ih (k + 2 - i) (by omega) (by omega))) ?_
      refine le_of_le_of_eq (subRightPower_mul_le_subRightPower_of_assoc R S (by omega) (by omega))
        ?_
      congr 1; omega

/-- In an associative algebra, `subDerivedSeries R S m = subLowerPower R S (2 ^ m)`. -/
theorem subDerivedSeries_eq_subLowerPower_two_pow_of_assoc (S : Submodule R A) (m : ℕ) :
    subDerivedSeries R S m = subLowerPower R S (2 ^ m) := by
  refine le_antisymm (subDerivedSeries_le_subLowerPower R S m) ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subDerivedSeries_succ,
      subLowerPower_eq_subRightPower_of_assoc R S (Nat.one_le_pow _ _ (by omega)),
      Nat.pow_succ, Nat.mul_two]
    refine le_trans (subRightPower_le_mulSubmodule_of_assoc R S
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) ?_
    rw [← subLowerPower_eq_subRightPower_of_assoc R S (Nat.one_le_pow _ _ (by omega))]
    exact mulSubmodule_mono ih ih

omit [IsScalarTower R A A] in
theorem lowerPower_eq_rightPower_of_assoc {k : ℕ} (hk : 1 ≤ k) :
    lowerPower R A k = rightPower R A k := by
  rw [← subLowerPower_top R hk, ← subRightPower_top R k]
  exact subLowerPower_eq_subRightPower_of_assoc R ⊤ hk

theorem derivedSeries_eq_lowerPower_two_pow_of_assoc (m : ℕ) :
    derivedSeries R A m = lowerPower R A (2 ^ m) := by
  rw [← subDerivedSeries_top R m, ← subLowerPower_top R (Nat.one_le_pow _ _ (by omega))]
  exact subDerivedSeries_eq_subLowerPower_two_pow_of_assoc R ⊤ m

omit [IsScalarTower R A A] in
theorem isRightNilpotent_iff_isNilpotent_of_assoc : IsRightNilpotent R A ↔ IsNilpotent R A := by
  simp only [isRightNilpotent_iff, isNilpotent_iff]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [lowerPower_eq_rightPower_of_assoc R hk]

theorem isSolvable_iff_isNilpotent_of_assoc : IsSolvable R A ↔ IsNilpotent R A := by
  simp only [isSolvable_iff, isNilpotent_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨2 ^ m, Nat.one_le_pow _ _ (by omega), ?_⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rwa [← derivedSeries_eq_lowerPower_two_pow_of_assoc R m]
  · rw [derivedSeries_eq_lowerPower_two_pow_of_assoc R k]
    exact le_bot_iff.mp (hk ▸ lowerPower_antitone R A (by omega) (Nat.le_of_lt Nat.lt_two_pow_self))

end Associative

section AssocRadical
variable (K A : Type*) [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

/-- In a finite-dimensional associative algebra over a field, there exists a greatest nilpotent
two-sided ideal. -/
theorem exists_greatest_nilpotent_ideal_of_assoc :
    ∃ M : Submodule K A, IsTwoSidedIdealSubmodule K M ∧ (∃ k ≥ 1, subLowerPower K M k = ⊥) ∧
      ∀ I : Submodule K A, IsTwoSidedIdealSubmodule K I →
        (∃ k ≥ 1, subLowerPower K I k = ⊥) → I ≤ M := by
  let S : Set (Submodule K A) :=
    {I | IsTwoSidedIdealSubmodule K I ∧ ∃ k ≥ 1, subLowerPower K I k = ⊥}
  let F : Set ℕ := (fun I : Submodule K A ↦ Module.finrank K I) '' S
  have hbot : (⊥ : Submodule K A) ∈ S :=
    ⟨isTwoSidedIdealSubmodule_bot K, 1, le_rfl, subLowerPower_one K ⊥⟩
  have hFne : F.Nonempty := ⟨_, ⊥, hbot, rfl⟩
  have hFbd : BddAbove F := ⟨Module.finrank K A, fun _ ⟨I, _, hEq⟩ ↦ hEq ▸ Submodule.finrank_le I⟩
  rcases Nat.sSup_mem hFne hFbd with ⟨M, ⟨hMideal, a, ha, hMa⟩, hMrank⟩
  refine ⟨M, hMideal, ⟨a, ha, hMa⟩, fun I hIideal ⟨b, hb, hIb⟩ ↦ ?_⟩
  have hsup : M ⊔ I ∈ S :=
    ⟨hMideal.sup hIideal, a + b - 1, by omega,
      isNilpotent_sup_of_assoc K hMideal hIideal ha hb hMa hIb⟩
  have hle : Module.finrank K ↥(M ⊔ I) ≤ Module.finrank K ↥M := by
    have hMrank' : Module.finrank K ↥M = sSup F := hMrank
    rw [hMrank']; exact le_csSup hFbd ⟨M ⊔ I, hsup, rfl⟩
  have heq : Module.finrank K ↥M = Module.finrank K ↥(M ⊔ I) :=
    le_antisymm (Submodule.finrank_mono (le_sup_left : M ≤ M ⊔ I)) hle
  exact (le_sup_right : I ≤ M ⊔ I).trans (Submodule.eq_of_le_of_finrank_eq le_sup_left heq).ge

/-- The nilpotent radical (greatest nilpotent two-sided ideal) of a finite-dimensional
associative algebra. -/
noncomputable def assocNilpotentRadical : Submodule K A :=
  Classical.choose (exists_greatest_nilpotent_ideal_of_assoc K A)

theorem assocNilpotentRadical_isTwoSidedIdeal :
    IsTwoSidedIdealSubmodule K (assocNilpotentRadical K A) :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal_of_assoc K A)).1

theorem assocNilpotentRadical_isNilpotent :
    ∃ k ≥ 1, subLowerPower K (assocNilpotentRadical K A) k = ⊥ :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal_of_assoc K A)).2.1

theorem le_assocNilpotentRadical {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I)
    (hnil : ∃ k ≥ 1, subLowerPower K I k = ⊥) : I ≤ assocNilpotentRadical K A :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal_of_assoc K A)).2.2 I hI hnil

end AssocRadical

end NonAssocAlgebra
