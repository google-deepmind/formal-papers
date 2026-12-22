module

public import PaperLib.Algebra.LieSuperalgebra.ConformalDerivation

/-!
# Algebraic Structure of the General Linear Conformal Bracket

This module establishes the defining unfolding lemma and the Lie conformal superalgebra axioms
for the general linear `λ`-bracket `[f_λ g]_μ = ∑_{m ≥ 0} (λ^m / m!) [f_{(m)} g]_μ` on the
conformal endomorphism algebra `Cend(R) = Chom(R, R)` over a field `K` of characteristic zero:
`K`-bilinearity, compatibility with the `ZMod 2`-grading `chomGrading`, left conformal
sesquilinearity `(C1)`, skew-supersymmetry `(C2)`, and the conformal Jacobi identity `(C3)`.

## Main declarations

- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_def`: defining formula for
  `ConformalLinearMap.gcBracketMode`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_add_left`,
  `ConformalLinearMap.gcBracketMode_add_right`, `ConformalLinearMap.gcBracketMode_smul_left`,
  `ConformalLinearMap.gcBracketMode_smul_right`: `K`-bilinearity of `gcBracketMode`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_mem_chomGrading`: `ZMod 2`-grading
  compatibility of `gcBracketMode`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_partial_left`: left conformal
  sesquilinearity `[(∂f)_{(m)} g] = -m [f_{(m-1)} g]`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_skew`: skew-supersymmetry `(C2)`
  for `gcBracketMode`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode_jacobi`: conformal Jacobi identity
  `(C3)` for `gcBracketMode`.

## References

* Tianqi Feng, Jun Zhao, Liangyun Chen, *Conformal $(\sigma,\tau)$-Derivations on Lie conformal
  superalgebras*, arXiv:2105.09292 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LieConformalSuperalgebra

open Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra
open scoped Polynomial

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ]

private lemma units_neg_one_smul {M : Type*} [AddCommGroup M] (x : M) : (-1 : ℤˣ) • x = -x := by
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma sum_nMap {ι : Type*} (s : Finset ι) (f : ι → ConformalLinearMap K ℛ ℛ)
    (n : ℕ) (a : R) : (∑ i ∈ s, f i).nMap n a = ∑ i ∈ s, (f i).nMap n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma choose_succ_cast (n k : ℕ) :
    ((n + 1).choose (k + 1) : K) = (n.choose (k + 1) : K) + (n.choose k : K) := by
  have h : (n + 1).choose (k + 1) = n.choose (k + 1) + n.choose k := by
    rw [Nat.choose_succ_succ n k, add_comm]
  rw [h, Nat.cast_add]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma succ_mul_choose_cast (n k : ℕ) :
    ((n + 1 : ℕ) : K) * (n.choose k : K) =
      ((n + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) := by
  have h1 := Nat.choose_mul (n := n + 1) (k := k + 1) (s := 1) (Nat.le_add_left 1 k)
  simp only [Nat.add_sub_cancel, Nat.choose_one_right] at h1
  have h : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
    linarith [mul_comm ((n + 1).choose (k + 1)) (k + 1)]
  rw [← Nat.cast_mul, ← Nat.cast_mul, h]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma sum_choose_succ (A : ℕ) (F : ℕ → R) :
    ∑ r ∈ Finset.range (A + 2), ((A + 1).choose r : K) • F r =
      (∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F r) +
        ∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F (r + 1) := by
  rw [Finset.sum_range_succ' _ (A + 1), Nat.choose_zero_right, Nat.cast_one, one_smul]
  have hshift : (∑ r ∈ Finset.range (A + 1), (A.choose (r + 1) : K) • F (r + 1)) + F 0 =
      ∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F r := by
    rw [Finset.sum_range_succ' (fun r ↦ (A.choose r : K) • F r) A, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self A), Nat.cast_zero, zero_smul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_smul]
  rw [← hshift, add_right_comm _ (F 0), ← Finset.sum_add_distrib]
  refine congrArg (· + F 0) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [choose_succ_cast (K := K) A r, add_smul, add_comm]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma sum_alt_choose_succ (A : ℕ) (F : ℕ → R) :
    ∑ r ∈ Finset.range (A + 2),
        ((-1 : K) ^ (A + 1 - r) * ((A + 1).choose r : K)) • F r =
      -(∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) +
        ∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F (r + 1) := by
  rw [Finset.sum_range_succ' _ (A + 1), Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hshift :
      (∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose (r + 1) : K)) • F (r + 1)) +
        (-1 : K) ^ (A + 1) • F 0 =
      -(∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) := by
    rw [Finset.sum_range_succ
        (fun r ↦ ((-1 : K) ^ (A - r) * (A.choose (r + 1) : K)) • F (r + 1)) A,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self A), Nat.cast_zero, mul_zero, zero_smul, add_zero,
      Finset.sum_range_succ' (fun r ↦ ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) A,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, neg_add, ← Finset.sum_neg_distrib]
    refine congrArg₂ ((· + ·) : R → R → R) (Finset.sum_congr rfl fun r hr ↦ ?_) ?_
    · have := Finset.mem_range.mp hr
      have hpow : (-1 : K) ^ (A - r) = -((-1 : K) ^ (A - (r + 1))) := by
        rw [show A - r = (A - (r + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow, neg_mul, neg_smul]
    · rw [pow_succ, mul_neg, mul_one, neg_smul]
  rw [← hshift, add_right_comm _ ((-1 : K) ^ (A + 1) • F 0), ← Finset.sum_add_distrib]
  refine congrArg (· + (-1 : K) ^ (A + 1) • F 0) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Nat.add_sub_add_right, choose_succ_cast (K := K) A r, mul_add, add_smul, add_comm]

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma compMode_add_smul :
    (∀ f₁ f₂ g : ConformalLinearMap K ℛ ℛ, ∀ m, ConformalLinearMap.leftCompMode ℛ (f₁ + f₂) g m =
      ConformalLinearMap.leftCompMode ℛ f₁ g m + ConformalLinearMap.leftCompMode ℛ f₂ g m) ∧
    (∀ f g₁ g₂ : ConformalLinearMap K ℛ ℛ, ∀ m, ConformalLinearMap.leftCompMode ℛ f (g₁ + g₂) m =
      ConformalLinearMap.leftCompMode ℛ f g₁ m + ConformalLinearMap.leftCompMode ℛ f g₂ m) ∧
    (∀ f₁ f₂ g : ConformalLinearMap K ℛ ℛ, ∀ m, ConformalLinearMap.rightCompMode ℛ (f₁ + f₂) g m =
      ConformalLinearMap.rightCompMode ℛ f₁ g m + ConformalLinearMap.rightCompMode ℛ f₂ g m) ∧
    (∀ f g₁ g₂ : ConformalLinearMap K ℛ ℛ, ∀ m, ConformalLinearMap.rightCompMode ℛ f (g₁ + g₂) m =
      ConformalLinearMap.rightCompMode ℛ f g₁ m + ConformalLinearMap.rightCompMode ℛ f g₂ m) ∧
    (∀ (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ),
      ConformalLinearMap.leftCompMode ℛ (c • f) g m = c • ConformalLinearMap.leftCompMode ℛ f g m) ∧
    (∀ (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ),
      ConformalLinearMap.leftCompMode ℛ f (c • g) m = c • ConformalLinearMap.leftCompMode ℛ f g m) ∧
    (∀ (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ),
      ConformalLinearMap.rightCompMode ℛ (c • f) g m =
        c • ConformalLinearMap.rightCompMode ℛ f g m) ∧
    (∀ (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ),
      ConformalLinearMap.rightCompMode ℛ f (c • g) m =
        c • ConformalLinearMap.rightCompMode ℛ f g m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _; ext n a; simp only [ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.add_nMap, smul_add, ← Finset.sum_add_distrib]
  · intro _ _ _ _; ext n a; simp only [ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.add_nMap, map_add, smul_add, ← Finset.sum_add_distrib]
  · intro _ _ _ _; ext n a; simp only [ConformalLinearMap.rightCompMode_nMap,
      ConformalLinearMap.add_nMap, map_add, smul_add, ← Finset.sum_add_distrib]
  · intro _ _ _ _; ext n a; simp only [ConformalLinearMap.rightCompMode_nMap,
      ConformalLinearMap.add_nMap, smul_add, ← Finset.sum_add_distrib]
  · intro c _ _ _; ext n a; simp only [ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.smul_nMap, smul_comm _ c, Finset.smul_sum]
  · intro c _ _ _; ext n a; simp only [ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.smul_nMap, map_smul, smul_comm _ c, Finset.smul_sum]
  · intro c _ _ _; ext n a; simp only [ConformalLinearMap.rightCompMode_nMap,
      ConformalLinearMap.smul_nMap, map_smul, smul_comm _ c, Finset.smul_sum]
  · intro c _ _ _; ext n a; simp only [ConformalLinearMap.rightCompMode_nMap,
      ConformalLinearMap.smul_nMap, smul_comm _ c, Finset.smul_sum]

/-- Defining formula for `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_def
    (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m =
      ∑ i : ZMod 2, ∑ j : ZMod 2,
        (ConformalLinearMap.leftCompMode ℛ
            (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
            (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
          Superalgebra.koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ
              (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
              (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m) :=
  rfl

/-- Left additivity of `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_add_left
    (f₁ f₂ g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ (f₁ + f₂) g m =
      ConformalLinearMap.gcBracketMode ℛ f₁ g m + ConformalLinearMap.gcBracketMode ℛ f₂ g m := by
  have ⟨hLa, _, hRa, _⟩ := compMode_add_smul ℛ
  ext n a
  simp only [ConformalLinearMap.gcBracketMode_def, map_add, hLa, hRa, sum_nMap,
    ConformalLinearMap.sub_nMap, ConformalLinearMap.add_nMap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h] <;> abel

/-- Right additivity of `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_add_right
    (f g₁ g₂ : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f (g₁ + g₂) m =
      ConformalLinearMap.gcBracketMode ℛ f g₁ m + ConformalLinearMap.gcBracketMode ℛ f g₂ m := by
  have ⟨_, hLb, _, hRb, _⟩ := compMode_add_smul ℛ
  ext n a
  simp only [ConformalLinearMap.gcBracketMode_def, map_add, hLb, hRb, sum_nMap,
    ConformalLinearMap.sub_nMap, ConformalLinearMap.add_nMap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h] <;> abel

/-- Left `K`-scalar homogeneity of `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_smul_left
    (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ (c • f) g m =
      c • ConformalLinearMap.gcBracketMode ℛ f g m := by
  have ⟨_, _, _, _, hLs, _, hRs, _⟩ := compMode_add_smul ℛ
  ext n a
  simp only [ConformalLinearMap.gcBracketMode_def, map_smul, hLs, hRs, sum_nMap,
    ConformalLinearMap.sub_nMap, ConformalLinearMap.smul_nMap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h, smul_sub]

/-- Right `K`-scalar homogeneity of `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_smul_right
    (c : K) (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f (c • g) m =
      c • ConformalLinearMap.gcBracketMode ℛ f g m := by
  have ⟨_, _, _, _, _, hLs, _, hRs⟩ := compMode_add_smul ℛ
  ext n a
  simp only [ConformalLinearMap.gcBracketMode_def, map_smul, hLs, hRs, sum_nMap,
    ConformalLinearMap.sub_nMap, ConformalLinearMap.smul_nMap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h, smul_sub]

/-- `ZMod 2`-grading compatibility of `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_mem_chomGrading
    {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ ConformalLinearMap.chomGrading ℛ ℛ (i + j) := by
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf hg m, ConformalLinearMap.mem_chomGrading_iff]
  intro q k a ha
  simp only [ConformalLinearMap.sub_nMap, ConformalLinearMap.leftCompMode_nMap]
  refine (ℛ (k + (i + j))).sub_mem ((ℛ _).sum_mem fun r _ ↦ (ℛ _).smul_mem _ ?_) ?_
  · simpa only [add_assoc, add_comm j i] using hf r (hg (m - r + q) ha)
  · rw [show (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m).nMap q a =
        ((Superalgebra.koszulSign i j : ℤ) : K) •
          (ConformalLinearMap.rightCompMode ℛ f g m).nMap q a by
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h],
      ConformalLinearMap.rightCompMode_nMap]
    refine (ℛ _).smul_mem _ ((ℛ _).sum_mem fun r _ ↦ (ℛ _).smul_mem _ ?_)
    simpa only [add_assoc] using hg (m - r + q) (hf r ha)

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma leftCompMode_partial_left (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.leftCompMode ℛ ((Polynomial.X : K[X]) • f) g m =
      if m = 0 then 0 else -((m : K) • ConformalLinearMap.leftCompMode ℛ f g (m - 1)) := by
  ext n a
  cases m with
  | zero => simp [ConformalLinearMap.leftCompMode_nMap]
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConformalLinearMap.neg_nMap, ConformalLinearMap.smul_nMap,
      ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.partial_nMap,
      Finset.sum_range_succ' _ (m' + 1), smul_zero, add_zero, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.add_sub_add_right, smul_neg, smul_smul, neg_inj]
    congr 1; rw [mul_assoc, ← succ_mul_choose_cast (K := K) m' r]; ring

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma rightCompMode_partial_left (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.rightCompMode ℛ ((Polynomial.X : K[X]) • f) g m =
      if m = 0 then 0 else -((m : K) • ConformalLinearMap.rightCompMode ℛ f g (m - 1)) := by
  ext n a
  cases m with
  | zero => simp [ConformalLinearMap.rightCompMode_nMap]
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConformalLinearMap.neg_nMap, ConformalLinearMap.smul_nMap,
      ConformalLinearMap.rightCompMode_nMap, ConformalLinearMap.partial_nMap,
      Finset.sum_range_succ' _ (m' + 1), map_zero, smul_zero, add_zero, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.add_sub_add_right, map_neg, map_smul, smul_neg, smul_smul, neg_inj]
    congr 1; rw [mul_assoc, ← succ_mul_choose_cast (K := K) m' r]; ring

/-- Left conformal sesquilinearity `(C1)` for `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_partial_left
    (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ ((Polynomial.X : K[X]) • f) g m =
      if m = 0 then 0 else -((m : K) • ConformalLinearMap.gcBracketMode ℛ f g (m - 1)) := by
  ext n a
  simp only [ConformalLinearMap.gcBracketMode_def, proj_partial_eq,
    leftCompMode_partial_left, rightCompMode_partial_left]
  split_ifs
  · simp
  · simp only [ConformalLinearMap.neg_nMap, ConformalLinearMap.smul_nMap, sum_nMap,
      ConformalLinearMap.sub_nMap, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;>
      simp only [h, one_smul, units_neg_one_smul, ConformalLinearMap.neg_nMap,
        ConformalLinearMap.smul_nMap, smul_neg, smul_comm _ (m : K)]
    · rw [smul_sub]; abel
    · rw [smul_sub, smul_neg]; abel

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma partial_pow_nMap (k : ℕ) (h : ConformalLinearMap K ℛ ℛ) (n : ℕ) (a : R) :
    ((Polynomial.X ^ k : K[X]) • h).nMap n a =
      if k ≤ n then ((-1 : K) ^ k * (n.choose k : K) * (k.factorial : K)) • h.nMap (n - k) a
      else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ', mul_smul, ConformalLinearMap.partial_nMap]
    cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_le_add_iff_right, ihk n']
      split_ifs with hk
      · rw [smul_smul, ← neg_smul, Nat.add_sub_add_right]
        refine congrArg (· • h.nMap (n' - k) a) ?_
        have hch := succ_mul_choose_cast (K := K) n' k
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        calc -(((n' + 1 : ℕ) : K) * ((-1 : K) ^ k * (n'.choose k : K) * (k.factorial : K)))
            = -(((-1 : K) ^ k * (k.factorial : K)) * (((n' + 1 : ℕ) : K) * (n'.choose k : K))) :=
              by ring
          _ = -(((-1 : K) ^ k * (k.factorial : K)) *
                (((n' + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K))) := by rw [hch]
          _ = ((-1 : K) ^ k * -1) * ((n' + 1).choose (k + 1) : K) *
                (((k + 1 : ℕ) : K) * (k.factorial : K)) := by ring
      · simp

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma skew_bin_sum (G : ℕ → ℕ → R) (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
        ∑ s ∈ Finset.range (m + k + 1),
          ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G s (m + n - s) =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) • G (m - r + n) r := by
  induction n generalizing G with
  | zero =>
    simp only [zero_add, add_zero, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Finset.smul_sum]
    rw [← Finset.sum_range_reflect (fun r ↦ ((-1 : K) ^ (m - r) * (m.choose r : K)) • G (m - r) r)]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.sub_sub_self hrm, Nat.choose_symm hrm, smul_smul, ← mul_assoc]; congr 2
    rw [← pow_add, show m + (m - r) = 2 * (m - r) + r by omega, pow_add, pow_mul]; norm_num
  | succ n ihn =>
    trans (-1 : K) ^ m • ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : K) •
        ∑ s ∈ Finset.range (m + k + 1),
          ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G s (m + n + 1 - s)
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_smul, add_assoc m n 1]
    · rw [sum_choose_succ (K := K) n (fun k ↦ ∑ s ∈ Finset.range (m + k + 1),
        ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G s (m + n + 1 - s)), smul_add]
      trans (∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
          ∑ s ∈ Finset.range (m + k + 1),
            ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G s (m + n + 1 - s)) +
        (-(∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
            ∑ s ∈ Finset.range (m + k + 1),
              ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G s (m + n + 1 - s)) +
          ∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
            ∑ s ∈ Finset.range (m + k + 1),
              ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • G (s + 1) (m + n - s))
      · refine congrArg₂ (· + ·)
          (by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_smul]) ?_
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_smul, ← smul_neg, ← smul_add]; congr 1
        simp only [show m + (k + 1) = m + k + 1 by omega]
        rw [sum_alt_choose_succ (K := K) (m + k) (fun s ↦ G s (m + n + 1 - s))]; congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_; have := Finset.mem_range.mp hs
        rw [show m + n + 1 - (s + 1) = m + n - s by omega]
      · rw [← add_assoc, add_neg_cancel, zero_add]
        simpa only [show ∀ r, m - r + n + 1 = m - r + (n + 1) by intro r; omega] using
          ihn (fun s u ↦ G (s + 1) u)

/-- Skew-supersymmetry `(C2)` for `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_skew
    {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j) (m N : ℕ)
    (hN : ∀ k : ℕ, N ≤ k → ConformalLinearMap.gcBracketMode ℛ g f (m + k) = 0) :
    ConformalLinearMap.gcBracketMode ℛ f g m =
      -(Superalgebra.koszulSign i j •
        ∑ k ∈ Finset.range N, ((-1 : K) ^ (k + m) * (k.factorial : K)⁻¹) •
          ((Polynomial.X ^ k : K[X]) • ConformalLinearMap.gcBracketMode ℛ g f (m + k))) := by
  ext n a
  have hsmul : ∀ (u : ℤˣ) (h : ConformalLinearMap K ℛ ℛ) (r : ℕ) (x : R),
      (u • h).nMap r x = u • h.nMap r x := fun u h r x ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hrange : (∑ k ∈ Finset.range N, (((-1 : K) ^ (k + m) * (k.factorial : K)⁻¹) •
      ((Polynomial.X ^ k : K[X]) • ConformalLinearMap.gcBracketMode ℛ g f (m + k)))).nMap n a =
      ∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
        (ConformalLinearMap.gcBracketMode ℛ g f (m + k)).nMap (n - k) a := by
    rw [sum_nMap]; let M := max N (n + 1)
    trans ∑ k ∈ Finset.range M, (((-1 : K) ^ (k + m) * (k.factorial : K)⁻¹) •
        ((Polynomial.X ^ k : K[X]) • ConformalLinearMap.gcBracketMode ℛ g f (m + k))).nMap n a
    · refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk ↦ ?_
      simp [hN k (by simp only [Finset.mem_range] at hk; omega)]
    · rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun k _ hk ↦ by
        simp [partial_pow_nMap, show ¬ k ≤ n by simp only [Finset.mem_range] at hk; omega])]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [ConformalLinearMap.smul_nMap, partial_pow_nMap, hkn, ↓reduceIte, smul_smul]
      congr 1
      calc (-1 : K) ^ (k + m) * (k.factorial : K)⁻¹ *
            ((-1 : K) ^ k * (n.choose k : K) * (k.factorial : K))
          = ((-1 : K) ^ k * (-1 : K) ^ k) * (-1 : K) ^ m * (n.choose k : K) *
              ((k.factorial : K)⁻¹ * (k.factorial : K)) := by rw [pow_add]; ring
        _ = (-1 : K) ^ m * (n.choose k : K) := by
            rw [← pow_add, ← two_mul, pow_mul, inv_mul_cancel₀ hfac]; norm_num
  have hLpart : (∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
      (ConformalLinearMap.leftCompMode ℛ g f (m + k)).nMap (n - k) a) =
      (ConformalLinearMap.rightCompMode ℛ f g m).nMap n a := by
    trans ∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
        ∑ s ∈ Finset.range (m + k + 1),
          ((-1 : K) ^ (m + k - s) * ((m + k).choose s : K)) • g.nMap s (f.nMap (m + n - s) a)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_range.mp hk
      simp only [ConformalLinearMap.leftCompMode_nMap]; congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_; have := Finset.mem_range.mp hs
      rw [show m + k - s + (n - k) = m + n - s by omega]
    · rw [skew_bin_sum (K := K) (fun s u ↦ g.nMap s (f.nMap u a)) m n]
      simp [ConformalLinearMap.rightCompMode_nMap]
  have hRpart : (∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
      (ConformalLinearMap.rightCompMode ℛ g f (m + k)).nMap (n - k) a) =
      (ConformalLinearMap.leftCompMode ℛ f g m).nMap n a := by
    trans ∑ k ∈ Finset.range (n + 1), ((-1 : K) ^ m * (n.choose k : K)) •
        ∑ r ∈ Finset.range (m + k + 1),
          ((-1 : K) ^ (m + k - r) * ((m + k).choose r : K)) • f.nMap (m + n - r) (g.nMap r a)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_range.mp hk
      simp only [ConformalLinearMap.rightCompMode_nMap]; congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_; have := Finset.mem_range.mp hr
      rw [show m + k - r + (n - k) = m + n - r by omega]
    · rw [skew_bin_sum (K := K) (fun r u ↦ f.nMap u (g.nMap r a)) m n,
        ConformalLinearMap.leftCompMode_nMap]
  rw [ConformalLinearMap.neg_nMap, hsmul, hrange]
  simp only [ConformalLinearMap.gcBracketMode_of_mem ℛ hg hf, ConformalLinearMap.sub_nMap,
    hsmul, smul_sub, smul_comm _ (Superalgebra.koszulSign j i), Finset.sum_sub_distrib,
    ← Finset.smul_sum, hLpart, hRpart]
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf hg m, ConformalLinearMap.sub_nMap, hsmul,
    Superalgebra.koszulSign_comm j i, ← mul_smul, Superalgebra.koszulSign_mul_self, one_smul]
  abel

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R] in
private lemma assoc_triple_sum (T : ℕ → ℕ → ℕ → R) (m n q : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + n - k + 1),
      ∑ r ∈ Finset.range (k + 1),
        ((m.choose k : K) * (-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
          (-1 : K) ^ (k - r) * (k.choose r : K)) •
          T r (k - r + t) (m + n + q - r - (k - r + t)) =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (n + 1),
        ((-1 : K) ^ (m + n - s - r) * (m.choose r : K) * (n.choose s : K)) •
          T r s (m + n + q - r - s) := by
  induction m generalizing T with
  | zero => simp
  | succ m ihm =>
    trans ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : K) •
        ∑ t ∈ Finset.range (m + 1 + n - k + 1), ∑ r ∈ Finset.range (k + 1),
          ((-1 : K) ^ (m + 1 + n - k - t) * ((m + 1 + n - k).choose t : K) *
            (-1 : K) ^ (k - r) * (k.choose r : K)) •
            T r (k - r + t) (m + 1 + n + q - r - (k - r + t))
    · exact Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.smul_sum, smul_smul, mul_assoc]
    · rw [sum_choose_succ (K := K) m]
      let T' : ℕ → ℕ → R := fun r s ↦ T r s (m + 1 + n + q - r - s)
      have hpart1 : (∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
          ∑ t ∈ Finset.range (m + 1 + n - k + 1), ∑ r ∈ Finset.range (k + 1),
            ((-1 : K) ^ (m + 1 + n - k - t) * ((m + 1 + n - k).choose t : K) *
              (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t)) =
          -(∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + n - k + 1),
            ∑ r ∈ Finset.range (k + 1),
              ((m.choose k : K) * (-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t)) +
          ∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + n - k + 1),
            ∑ r ∈ Finset.range (k + 1),
              ((m.choose k : K) * (-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t + 1) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        trans (m.choose k : K) •
            (-(∑ t ∈ Finset.range (m + n - k + 1), ∑ r ∈ Finset.range (k + 1),
                ((-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                  (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t)) +
              ∑ t ∈ Finset.range (m + n - k + 1), ∑ r ∈ Finset.range (k + 1),
                ((-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                  (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t + 1))
        · congr 1
          trans ∑ t ∈ Finset.range (m + n - k + 2),
              ((-1 : K) ^ (m + n - k + 1 - t) * ((m + n - k + 1).choose t : K)) •
                ∑ r ∈ Finset.range (k + 1), ((-1 : K) ^ (k - r) * (k.choose r : K)) •
                  T' r (k - r + t)
          · rw [show m + 1 + n - k = m + n - k + 1 by omega]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [Finset.smul_sum, smul_smul, mul_assoc]
          · rw [sum_alt_choose_succ (K := K) (m + n - k)]
            simp only [Finset.smul_sum, smul_smul, mul_assoc]
            refine congrArg₂ ((· + ·) : R → R → R) rfl
              (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
            rw [show k - r + (t + 1) = k - r + t + 1 by omega]
        · rw [smul_add, smul_neg]; simp only [Finset.smul_sum, smul_smul, mul_assoc]
      have hpart2 : (∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
          ∑ t ∈ Finset.range (m + 1 + n - (k + 1) + 1), ∑ r ∈ Finset.range (k + 2),
            ((-1 : K) ^ (m + 1 + n - (k + 1) - t) * ((m + 1 + n - (k + 1)).choose t : K) *
              (-1 : K) ^ (k + 1 - r) * ((k + 1).choose r : K)) • T' r (k + 1 - r + t)) =
          -(∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + n - k + 1),
            ∑ r ∈ Finset.range (k + 1),
              ((m.choose k : K) * (-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t + 1)) +
          ∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + n - k + 1),
            ∑ r ∈ Finset.range (k + 1),
              ((m.choose k : K) * (-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K) *
                (-1 : K) ^ (k - r) * (k.choose r : K)) • T' (r + 1) (k - r + t) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        simp only [show m + 1 + n - (k + 1) = m + n - k by omega]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        trans (m.choose k : K) • (((-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K)) •
            ∑ r ∈ Finset.range (k + 2), ((-1 : K) ^ (k + 1 - r) * ((k + 1).choose r : K)) •
              T' r (k + 1 - r + t))
        · congr 1; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_smul, mul_assoc]
        · rw [sum_alt_choose_succ (K := K) k, smul_add, smul_add, smul_neg, smul_neg]
          simp only [Finset.smul_sum, smul_smul, mul_assoc]; congr 1
          · congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [show k + 1 - r + t = k - r + t + 1 by omega]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [Nat.add_sub_add_right]
      change (∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
          ∑ t ∈ Finset.range (m + 1 + n - k + 1), ∑ r ∈ Finset.range (k + 1),
            ((-1 : K) ^ (m + 1 + n - k - t) * ((m + 1 + n - k).choose t : K) *
              (-1 : K) ^ (k - r) * (k.choose r : K)) • T' r (k - r + t)) +
        (∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
          ∑ t ∈ Finset.range (m + 1 + n - (k + 1) + 1), ∑ r ∈ Finset.range (k + 2),
            ((-1 : K) ^ (m + 1 + n - (k + 1) - t) * ((m + 1 + n - (k + 1)).choose t : K) *
              (-1 : K) ^ (k + 1 - r) * ((k + 1).choose r : K)) • T' r (k + 1 - r + t)) =
        ∑ r ∈ Finset.range (m + 2), ∑ s ∈ Finset.range (n + 1),
          ((-1 : K) ^ (m + 1 + n - s - r) * ((m + 1).choose r : K) * (n.choose s : K)) • T' r s
      rw [hpart1, hpart2, ← add_assoc, add_assoc (-(_)), add_neg_cancel, add_zero,
        ihm (fun r s _ ↦ T' r s), ihm (fun r s _ ↦ T' (r + 1) s)]
      have hmerge : ∀ (A : ℕ) (U : ℕ → ℕ → R),
          (∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) •
            ∑ s ∈ Finset.range (n + 1), ((-1 : K) ^ (n - s) * (n.choose s : K)) • U r s) =
          ∑ r ∈ Finset.range (A + 1), ∑ s ∈ Finset.range (n + 1),
            ((-1 : K) ^ (A + n - s - r) * (A.choose r : K) * (n.choose s : K)) • U r s := by
        intro A U
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); rw [smul_smul]; congr 1
        calc ((-1 : K) ^ (A - r) * (A.choose r : K)) * ((-1 : K) ^ (n - s) * (n.choose s : K))
            = ((-1 : K) ^ (A - r) * (-1 : K) ^ (n - s)) * (A.choose r : K) * (n.choose s : K) :=
              by ring
          _ = (-1 : K) ^ (A + n - s - r) * (A.choose r : K) * (n.choose s : K) := by
              rw [← pow_add, show A - r + (n - s) = A + n - s - r by omega]
      rw [← hmerge (m + 1), sum_alt_choose_succ (K := K) m, hmerge m, hmerge m]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma assoc_comp_sum (F : ℕ → ℕ → ℕ → R → R) (m n q : ℕ) (a : R) :
    (∑ r ∈ Finset.range (m + 1), ((-1 : K) ^ (m - r) * (m.choose r : K)) •
      ∑ s ∈ Finset.range (n + 1), ((-1 : K) ^ (n - s) * (n.choose s : K)) •
        F r s (n - s + (m - r + q)) a) =
    ∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
      ∑ t ∈ Finset.range (m + n - k + 1),
        ((-1 : K) ^ (m + n - k - t) * ((m + n - k).choose t : K)) •
          ∑ r ∈ Finset.range (k + 1), ((-1 : K) ^ (k - r) * (k.choose r : K)) •
            F r (k - r + t) (m + n + q - r - (k - r + t)) a := by
  have hass := assoc_triple_sum (K := K) (fun r s u ↦ F r s u a) m n q
  calc _ = ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (n + 1),
        ((-1 : K) ^ (m + n - s - r) * (m.choose r : K) * (n.choose s : K)) •
          F r s (m + n + q - r - s) a := by
        simp only [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
        have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [show n - s + (m - r + q) = m + n + q - r - s by omega]
        congr 1
        calc ((-1 : K) ^ (m - r) * (m.choose r : K)) * ((-1 : K) ^ (n - s) * (n.choose s : K))
            = ((-1 : K) ^ (m - r) * (-1 : K) ^ (n - s)) * (m.choose r : K) * (n.choose s : K) :=
              by ring
          _ = (-1 : K) ^ (m + n - s - r) * (m.choose r : K) * (n.choose s : K) := by
              rw [← pow_add, show m - r + (n - s) = m + n - s - r by omega]
    _ = _ := by
        rw [← hass]
        simp only [Finset.smul_sum, smul_smul, mul_assoc]

omit [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] in
private lemma left_right_comp_comm (f g h : ConformalLinearMap K ℛ ℛ) (m n q : ℕ) (a : R) :
    (ConformalLinearMap.leftCompMode ℛ f (ConformalLinearMap.rightCompMode ℛ g h n) m).nMap q a =
      (ConformalLinearMap.rightCompMode ℛ g
        (ConformalLinearMap.leftCompMode ℛ f h m) n).nMap q a := by
  simp only [ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap,
    map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show n - s + (m - r + q) = m - r + (n - s + q) by omega, smul_smul, smul_smul]; congr 1; ring

/-- Conformal Jacobi identity `(C3)` for `ConformalLinearMap.gcBracketMode`. -/
theorem ConformalLinearMap.gcBracketMode_jacobi
    {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j)
    (h : ConformalLinearMap K ℛ ℛ) (m n : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f (ConformalLinearMap.gcBracketMode ℛ g h n) m =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.gcBracketMode ℛ
        (ConformalLinearMap.gcBracketMode ℛ f g k) h (m + n - k)) +
      Superalgebra.koszulSign i j •
        ConformalLinearMap.gcBracketMode ℛ g (ConformalLinearMap.gcBracketMode ℛ f h m) n := by
  suffices hhom : ∀ {l : ZMod 2} {h' : ConformalLinearMap K ℛ ℛ},
      h' ∈ ConformalLinearMap.chomGrading ℛ ℛ l →
        ConformalLinearMap.gcBracketMode ℛ f (ConformalLinearMap.gcBracketMode ℛ g h' n) m =
          (∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.gcBracketMode ℛ
            (ConformalLinearMap.gcBracketMode ℛ f g k) h' (m + n - k)) +
          Superalgebra.koszulSign i j • ConformalLinearMap.gcBracketMode ℛ g
            (ConformalLinearMap.gcBracketMode ℛ f h' m) n by
    rw [← Superalgebra.proj_zero_add_proj_one (ConformalLinearMap.chomGrading ℛ ℛ) h,
      ConformalLinearMap.gcBracketMode_add_right, ConformalLinearMap.gcBracketMode_add_right,
      hhom (Superalgebra.proj_mem (ConformalLinearMap.chomGrading ℛ ℛ) 0 h),
      hhom (Superalgebra.proj_mem (ConformalLinearMap.chomGrading ℛ ℛ) 1 h)]
    simp only [ConformalLinearMap.gcBracketMode_add_right, smul_add, Finset.sum_add_distrib]; abel
  intro l h' hh'
  have ⟨hLa1, hLa2, hRa1, hRa2, hLs1, hLs2, hRs1, hRs2⟩ := compMode_add_smul ℛ
  have hLn1 : ∀ x y r, ConformalLinearMap.leftCompMode ℛ (-x) y r =
      -ConformalLinearMap.leftCompMode ℛ x y r := fun x y r ↦ by
    rw [← neg_one_smul K x, hLs1, neg_one_smul]
  have hLn2 : ∀ x y r, ConformalLinearMap.leftCompMode ℛ x (-y) r =
      -ConformalLinearMap.leftCompMode ℛ x y r := fun x y r ↦ by
    rw [← neg_one_smul K y, hLs2, neg_one_smul]
  have hRn1 : ∀ x y r, ConformalLinearMap.rightCompMode ℛ (-x) y r =
      -ConformalLinearMap.rightCompMode ℛ x y r := fun x y r ↦ by
    rw [← neg_one_smul K x, hRs1, neg_one_smul]
  have hRn2 : ∀ x y r, ConformalLinearMap.rightCompMode ℛ x (-y) r =
      -ConformalLinearMap.rightCompMode ℛ x y r := fun x y r ↦ by
    rw [← neg_one_smul K y, hRs2, neg_one_smul]
  have hgh'_gr := ConformalLinearMap.gcBracketMode_mem_chomGrading ℛ hg hh' n
  have hfg_gr := ConformalLinearMap.gcBracketMode_mem_chomGrading ℛ hf hg
  have hfh'_gr := ConformalLinearMap.gcBracketMode_mem_chomGrading ℛ hf hh' m
  have hLL : ConformalLinearMap.leftCompMode ℛ f (ConformalLinearMap.leftCompMode ℛ g h' n) m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.leftCompMode ℛ
        (ConformalLinearMap.leftCompMode ℛ f g k) h' (m + n - k) := by
    ext q a
    simp only [sum_nMap, ConformalLinearMap.smul_nMap, ConformalLinearMap.leftCompMode_nMap,
      map_sum, map_smul]
    have hidx : ∀ k ∈ Finset.range (m + 1), ∀ t ∈ Finset.range (m + n - k + 1),
        ∀ r ∈ Finset.range (k + 1), m + n - k - t + q = m + n + q - r - (k - r + t) := by
      intro k hk t ht r hr
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ht' : t ≤ m + n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    have hrewrite :
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                f.nMap x_2 (g.nMap (x - x_2 + x_1) (h'.nMap (m + n - x - x_1 + q) a)) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                f.nMap x_2 (g.nMap (x - x_2 + x_1)
                  (h'.nMap (m + n + q - x_2 - (x - x_2 + x_1)) a)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hidx k hk t ht r hr]
    rw [hrewrite]
    exact assoc_comp_sum (K := K) (fun r s u x ↦ f.nMap r (g.nMap s (h'.nMap u x))) m n q a
  have hRR : ConformalLinearMap.rightCompMode ℛ f (ConformalLinearMap.rightCompMode ℛ g h' n) m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.rightCompMode ℛ
        (ConformalLinearMap.rightCompMode ℛ f g k) h' (m + n - k) := by
    ext q a
    simp only [sum_nMap, ConformalLinearMap.smul_nMap, ConformalLinearMap.rightCompMode_nMap,
      map_sum, map_smul]
    have hidx : ∀ k ∈ Finset.range (m + 1), ∀ t ∈ Finset.range (m + n - k + 1),
        ∀ r ∈ Finset.range (k + 1), m + n - k - t + q = m + n + q - r - (k - r + t) := by
      intro k hk t ht r hr
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ht' : t ≤ m + n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    have hrewrite :
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                h'.nMap (m + n - x - x_1 + q) (g.nMap (x - x_2 + x_1) (f.nMap x_2 a)) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                h'.nMap (m + n + q - x_2 - (x - x_2 + x_1))
                  (g.nMap (x - x_2 + x_1) (f.nMap x_2 a)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hidx k hk t ht r hr]
    rw [hrewrite]
    exact assoc_comp_sum (K := K) (fun r s u x ↦ h'.nMap u (g.nMap s (f.nMap r x))) m n q a
  have hLR_sum : ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.leftCompMode ℛ
        (ConformalLinearMap.rightCompMode ℛ f g k) h' (m + n - k) =
      ConformalLinearMap.leftCompMode ℛ g (ConformalLinearMap.leftCompMode ℛ f h' m) n := by
    ext q a; simp only [sum_nMap, ConformalLinearMap.smul_nMap,
      ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap, map_sum,
      map_smul]
    have hidx : ∀ k ∈ Finset.range (m + 1), ∀ t ∈ Finset.range (m + n - k + 1),
        ∀ r ∈ Finset.range (k + 1), m + n - k - t + q = m + n + q - r - (k - r + t) := by
      intro k hk t ht r hr
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ht' : t ≤ m + n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    have hrewrite :
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                g.nMap (x - x_2 + x_1) (f.nMap x_2 (h'.nMap (m + n - x - x_1 + q) a)) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                g.nMap (x - x_2 + x_1)
                  (f.nMap x_2 (h'.nMap (m + n + q - x_2 - (x - x_2 + x_1)) a)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hidx k hk t ht r hr]
    rw [hrewrite,
      ← assoc_comp_sum (K := K) (fun r s u x ↦ g.nMap s (f.nMap r (h'.nMap u x))) m n q a]
    simp only [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show n - s + (m - r + q) = m - r + (n - s + q) by omega, smul_comm]
  have hRL_sum : ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • ConformalLinearMap.rightCompMode ℛ
        (ConformalLinearMap.leftCompMode ℛ f g k) h' (m + n - k) =
      ConformalLinearMap.rightCompMode ℛ g (ConformalLinearMap.rightCompMode ℛ f h' m) n := by
    ext q a; simp only [sum_nMap, ConformalLinearMap.smul_nMap,
      ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap, map_sum,
      map_smul]
    have hidx : ∀ k ∈ Finset.range (m + 1), ∀ t ∈ Finset.range (m + n - k + 1),
        ∀ r ∈ Finset.range (k + 1), m + n - k - t + q = m + n + q - r - (k - r + t) := by
      intro k hk t ht r hr
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ht' : t ≤ m + n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    have hrewrite :
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                h'.nMap (m + n - x - x_1 + q) (f.nMap x_2 (g.nMap (x - x_2 + x_1) a)) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : K) •
          ∑ x_1 ∈ Finset.range (m + n - x + 1),
            ((-1 : K) ^ (m + n - x - x_1) * ((m + n - x).choose x_1 : K)) •
              ∑ x_2 ∈ Finset.range (x + 1), ((-1 : K) ^ (x - x_2) * (x.choose x_2 : K)) •
                h'.nMap (m + n + q - x_2 - (x - x_2 + x_1))
                  (f.nMap x_2 (g.nMap (x - x_2 + x_1) a)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hidx k hk t ht r hr]
    rw [hrewrite,
      ← assoc_comp_sum (K := K) (fun r s u x ↦ h'.nMap u (f.nMap r (g.nMap s x))) m n q a]
    simp only [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show n - s + (m - r + q) = m - r + (n - s + q) by omega, smul_comm]
  have hLR : ConformalLinearMap.leftCompMode ℛ f (ConformalLinearMap.rightCompMode ℛ g h' n) m =
      ConformalLinearMap.rightCompMode ℛ g (ConformalLinearMap.leftCompMode ℛ f h' m) n :=
    ConformalLinearMap.ext fun q a ↦ left_right_comp_comm ℛ f g h' m n q a
  have hRL : ConformalLinearMap.rightCompMode ℛ f (ConformalLinearMap.leftCompMode ℛ g h' n) m =
      ConformalLinearMap.leftCompMode ℛ g (ConformalLinearMap.rightCompMode ℛ f h' m) n :=
    ConformalLinearMap.ext fun q a ↦ (left_right_comp_comm ℛ g f h' n m q a).symm
  have hsum_br : ∀ k : ℕ, ConformalLinearMap.gcBracketMode ℛ
      (ConformalLinearMap.gcBracketMode ℛ f g k) h' (m + n - k) =
      ConformalLinearMap.leftCompMode ℛ (ConformalLinearMap.leftCompMode ℛ f g k) h' (m + n - k) +
      -(Superalgebra.koszulSign i j • ConformalLinearMap.leftCompMode ℛ
        (ConformalLinearMap.rightCompMode ℛ f g k) h' (m + n - k)) +
      -(Superalgebra.koszulSign (i + j) l • (ConformalLinearMap.rightCompMode ℛ
        (ConformalLinearMap.leftCompMode ℛ f g k) h' (m + n - k) +
        -(Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ
          (ConformalLinearMap.rightCompMode ℛ f g k) h' (m + n - k)))) := fun k ↦ by
    rw [ConformalLinearMap.gcBracketMode_of_mem ℛ (hfg_gr k) hh',
      ConformalLinearMap.gcBracketMode_of_mem ℛ hf hg, sub_eq_add_neg, sub_eq_add_neg]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h1 | h1 <;>
      simp [h1, hLa1, hRa1, hLn1, hRn1]
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf hgh'_gr m,
    ConformalLinearMap.gcBracketMode_of_mem ℛ hg hh' n,
    ConformalLinearMap.gcBracketMode_of_mem ℛ hg hfh'_gr n,
    ConformalLinearMap.gcBracketMode_of_mem ℛ hf hh' m]
  simp only [sub_eq_add_neg, hsum_br]
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one l with rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
      Superalgebra.koszulSign_zero_left, Superalgebra.koszulSign_zero_right,
      Superalgebra.koszulSign_one_one, neg_neg, one_smul, units_neg_one_smul,
      hLa2, hRa2, hLn2, hRn2, smul_add, smul_neg, neg_add, Finset.smul_sum,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_comm _ (m.choose _ : K),
      hLL, hRR, hLR_sum, hRL_sum, hLR, hRL] <;> abel

end LieConformalSuperalgebra
