/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.OperatorNormSchur

/-!
# Mixed `ℓ∞ → ℓ¹` Matrix Operator Norm

For finite real matrices `A : Matrix ι κ ℝ`, this module defines the mixed `ℓ∞ → ℓ¹` operator norm
`Matrix.inftyToOneNorm`, establishes its basic seminorm and symmetry properties (including empty
index types), proves its discrete hypercube-vertex (`{±1}`) and continuous `ℓ∞`-unit-ball
characterizations via `sSup`, and derives upper bounds in terms of row/column `ℓ¹` sums and the
Euclidean spectral operator norm (`Matrix.Norms.L2Operator`), all unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.inftyToOneNorm`: the mixed `ℓ∞ → ℓ¹` operator norm on `Matrix ι κ ℝ`, defined as the
  supremum of `|∑ i, ∑ j, (±1) * A i j * (±1)|` over sign vectors `u : ι → Bool` and
  `v : κ → Bool`.

## Main results

- **Basic properties and vertex characterization**: `Matrix.inftyToOneNorm_def`,
  `Matrix.abs_bool_sum_mul_le_inftyToOneNorm`, `Matrix.inftyToOneNorm_le_iff`,
  `Matrix.exists_bool_eq_inftyToOneNorm`, `Matrix.inftyToOneNorm_of_isEmpty_left`,
  `Matrix.inftyToOneNorm_of_isEmpty_right`, `Matrix.inftyToOneNorm_nonneg`,
  `Matrix.inftyToOneNorm_zero`, `Matrix.inftyToOneNorm_neg`,
  `Matrix.inftyToOneNorm_transpose`, `Matrix.inftyToOneNorm_add_le`, `Matrix.inftyToOneNorm_smul`,
  `Matrix.inftyToOneNorm_sum_le`.
- **Extreme-point and continuous characterizations**: `Matrix.abs_sum_mul_le_inftyToOneNorm`,
  `Matrix.abs_dotProduct_mulVec_le_inftyToOneNorm`, `Matrix.inftyToOneNorm_eq_sSup`,
  `Matrix.sum_abs_mulVec_le_inftyToOneNorm`, `Matrix.inftyToOneNorm_eq_sSup_l1_mulVec`.
- **Row-sum and spectral-norm upper bounds**: `Matrix.inftyToOneNorm_le_sum_rowL1Norm`,
  `Matrix.inftyToOneNorm_le_sum_colL1Norm`, `Matrix.inftyToOneNorm_le_sqrt_card_mul_l2OpNorm`,
  `Matrix.inftyToOneNorm_le_card_mul_l2OpNorm`.
- **Nontrivial `Fin 2` witnesses**: `Matrix.exists_inftyToOneNorm_fin_two_witness`,
  `Matrix.exists_inftyToOneNorm_strict_fin_two_witness`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Ch. 5, doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, §8.1, doi:10.1007/978-3-319-31557-7, ISBN 3-319-31557-9.
* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).

## Tags

matrix norm, mixed operator norm, infinity-to-one norm, spectral norm, extreme point
-/

public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Matrix

/-! ### Definition and basic properties -/

section Definition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mixed `ℓ∞ → ℓ¹` operator norm of a finite real matrix `A : Matrix ι κ ℝ`, defined as the
maximum of `|∑ i, ∑ j, (±1) * A i j * (±1)|` over sign vectors `u : ι → Bool` and `v : κ → Bool`.
When `ι` or `κ` is empty, the empty sum vanishes and the value is `0`. -/
@[expose]
noncomputable def inftyToOneNorm (A : Matrix ι κ ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
    r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)|}

/-- Definitional expansion of `Matrix.inftyToOneNorm`. -/
theorem inftyToOneNorm_def (A : Matrix ι κ ℝ) :
    inftyToOneNorm A = sSup {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
      r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)|} :=
  rfl

private lemma inftyToOneSet_eq_range (A : Matrix ι κ ℝ) :
    {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
      r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)|} =
      Set.range (fun p : (ι → Bool) × (κ → Bool) ↦
        |∑ i, ∑ j, (if p.1 i then (1 : ℝ) else -1) * A i j * (if p.2 j then (1 : ℝ) else -1)|) := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  constructor <;> rintro ⟨u, v, h⟩ <;> exact ⟨u, v, h.symm⟩

private lemma inftyToOneSet_nonempty (A : Matrix ι κ ℝ) :
    {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
      r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
        (if v j then (1 : ℝ) else -1)|}.Nonempty :=
  ⟨_, fun _ ↦ true, fun _ ↦ true, rfl⟩

private lemma inftyToOneSet_finite (A : Matrix ι κ ℝ) :
    {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
      r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
        (if v j then (1 : ℝ) else -1)|}.Finite := by
  rw [inftyToOneSet_eq_range]
  exact Set.finite_range _

private lemma inftyToOneSet_bddAbove (A : Matrix ι κ ℝ) :
    BddAbove {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
      r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)|} :=
  (inftyToOneSet_finite A).bddAbove

/-- Every sign-vector bilinear form is bounded above by `Matrix.inftyToOneNorm`. -/
theorem abs_bool_sum_mul_le_inftyToOneNorm (A : Matrix ι κ ℝ) (u : ι → Bool) (v : κ → Bool) :
    |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)| ≤
      inftyToOneNorm A := by
  rw [inftyToOneNorm_def]
  exact le_csSup (inftyToOneSet_bddAbove A) ⟨u, v, rfl⟩

/-- Upper-bound characterization of `Matrix.inftyToOneNorm` over `{±1}` sign vectors. -/
theorem inftyToOneNorm_le_iff (A : Matrix ι κ ℝ) {c : ℝ} :
    inftyToOneNorm A ≤ c ↔ ∀ (u : ι → Bool) (v : κ → Bool),
      |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)| ≤ c := by
  refine ⟨fun h u v ↦ (abs_bool_sum_mul_le_inftyToOneNorm A u v).trans h, fun h ↦ ?_⟩
  rw [inftyToOneNorm_def]
  refine csSup_le (inftyToOneSet_nonempty A) ?_
  rintro r ⟨u, v, rfl⟩
  exact h u v

/-- Existence of `{±1}` sign vectors attaining `Matrix.inftyToOneNorm`. -/
theorem exists_bool_eq_inftyToOneNorm (A : Matrix ι κ ℝ) :
    ∃ (u : ι → Bool) (v : κ → Bool),
      |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)| =
        inftyToOneNorm A := by
  rw [inftyToOneNorm_def]
  have hmem :
      sSup {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
        r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
          (if v j then (1 : ℝ) else -1)|} ∈
      {r : ℝ | ∃ (u : ι → Bool) (v : κ → Bool),
        r = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
          (if v j then (1 : ℝ) else -1)|} :=
    (inftyToOneSet_nonempty A).csSup_mem (inftyToOneSet_finite A)
  rcases hmem with ⟨u, v, huv⟩
  exact ⟨u, v, huv.symm⟩

/-- `Matrix.inftyToOneNorm` is nonnegative. -/
theorem inftyToOneNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ inftyToOneNorm A :=
  (abs_nonneg _).trans (abs_bool_sum_mul_le_inftyToOneNorm A (fun _ ↦ true) (fun _ ↦ true))

/-- `Matrix.inftyToOneNorm` vanishes when the row index type `ι` is empty. -/
@[simp] theorem inftyToOneNorm_of_isEmpty_left [IsEmpty ι] (A : Matrix ι κ ℝ) :
    inftyToOneNorm A = 0 :=
  le_antisymm ((inftyToOneNorm_le_iff A).mpr fun _ _ ↦ by simp) (inftyToOneNorm_nonneg A)

/-- `Matrix.inftyToOneNorm` vanishes when the column index type `κ` is empty. -/
@[simp] theorem inftyToOneNorm_of_isEmpty_right [IsEmpty κ] (A : Matrix ι κ ℝ) :
    inftyToOneNorm A = 0 :=
  le_antisymm ((inftyToOneNorm_le_iff A).mpr fun _ _ ↦ by simp) (inftyToOneNorm_nonneg A)

/-- `Matrix.inftyToOneNorm` of the zero matrix is `0`. -/
@[simp, grind =] theorem inftyToOneNorm_zero :
    inftyToOneNorm (0 : Matrix ι κ ℝ) = 0 :=
  le_antisymm ((inftyToOneNorm_le_iff _).mpr fun _ _ ↦ by simp) (inftyToOneNorm_nonneg _)

/-- Negation invariance of `Matrix.inftyToOneNorm`. -/
@[simp, grind =] theorem inftyToOneNorm_neg (A : Matrix ι κ ℝ) :
    inftyToOneNorm (-A) = inftyToOneNorm A := by
  have hterm : ∀ (u : ι → Bool) (v : κ → Bool),
      |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (-A) i j * (if v j then (1 : ℝ) else -1)| =
        |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)| := by
    intro u v
    have hsum : (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (-A) i j *
        (if v j then (1 : ℝ) else -1)) =
        -(∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
          (if v j then (1 : ℝ) else -1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.neg_apply]
      ring
    rw [hsum, abs_neg]
  simp only [inftyToOneNorm_def, hterm]

private lemma inftyToOneNorm_transpose_le (A : Matrix ι κ ℝ) :
    inftyToOneNorm Aᵀ ≤ inftyToOneNorm A := by
  rw [inftyToOneNorm_le_iff]
  intro v u
  have hcomm : (∑ j, ∑ i, (if v j then (1 : ℝ) else -1) * Aᵀ j i *
      (if u i then (1 : ℝ) else -1)) =
      ∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transpose_apply]
    ring
  rw [hcomm]
  exact abs_bool_sum_mul_le_inftyToOneNorm A u v

/-- Transposition invariance of `Matrix.inftyToOneNorm`. -/
@[simp, grind =] theorem inftyToOneNorm_transpose (A : Matrix ι κ ℝ) :
    inftyToOneNorm Aᵀ = inftyToOneNorm A :=
  le_antisymm (inftyToOneNorm_transpose_le A) (inftyToOneNorm_transpose_le Aᵀ)

/-- Triangle inequality for `Matrix.inftyToOneNorm`. -/
theorem inftyToOneNorm_add_le (A B : Matrix ι κ ℝ) :
    inftyToOneNorm (A + B) ≤ inftyToOneNorm A + inftyToOneNorm B := by
  rw [inftyToOneNorm_le_iff]
  intro u v
  have hsplit : (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (A + B) i j *
      (if v j then (1 : ℝ) else -1)) =
      (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)) +
      (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * B i j * (if v j then (1 : ℝ) else -1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.add_apply]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_bool_sum_mul_le_inftyToOneNorm A u v)
      (abs_bool_sum_mul_le_inftyToOneNorm B u v))

/-- Absolute homogeneity of `Matrix.inftyToOneNorm`. -/
@[simp, grind =] theorem inftyToOneNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    inftyToOneNorm (c • A) = |c| * inftyToOneNorm A := by
  have hterm : ∀ (u : ι → Bool) (v : κ → Bool),
      |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (c • A) i j *
        (if v j then (1 : ℝ) else -1)| =
        |c| * |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
          (if v j then (1 : ℝ) else -1)| := by
    intro u v
    have hpull : (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (c • A) i j *
        (if v j then (1 : ℝ) else -1)) =
        c * ∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
          (if v j then (1 : ℝ) else -1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hpull, abs_mul]
  refine le_antisymm ?_ ?_
  · rw [inftyToOneNorm_le_iff]
    intro u v
    rw [hterm u v]
    exact mul_le_mul_of_nonneg_left (abs_bool_sum_mul_le_inftyToOneNorm A u v) (abs_nonneg c)
  · obtain ⟨u, v, huv⟩ := exists_bool_eq_inftyToOneNorm A
    calc |c| * inftyToOneNorm A
        = |c| * |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j *
            (if v j then (1 : ℝ) else -1)| := by rw [huv]
      _ = |∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * (c • A) i j *
            (if v j then (1 : ℝ) else -1)| := (hterm u v).symm
      _ ≤ inftyToOneNorm (c • A) := abs_bool_sum_mul_le_inftyToOneNorm (c • A) u v

/-- Subadditivity of `Matrix.inftyToOneNorm` over finite sums. -/
theorem inftyToOneNorm_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι κ ℝ) :
    inftyToOneNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, inftyToOneNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (inftyToOneNorm_add_le _ _).trans (add_le_add le_rfl ih)

end Definition

/-! ### Extreme-point and continuous characterizations -/

section ContinuousCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma sign_mul_self_abs (x : ℝ) :
    (if decide (0 ≤ x) then (1 : ℝ) else -1) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_neg (not_le.mp hx)]

private lemma abs_sign_bool (b : Bool) : |if b then (1 : ℝ) else -1| = 1 := by
  cases b <;> simp

private lemma dotProduct_mulVec_eq_sum (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * A i j * v j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Extreme-point bound for `Matrix.inftyToOneNorm`: the bilinear form `∑ i, ∑ j, u i * A i j * v j`
over all vectors `u : ι → ℝ` and `v : κ → ℝ` with `|u i| ≤ 1` and `|v j| ≤ 1` is bounded in
absolute value by `inftyToOneNorm A`. -/
theorem abs_sum_mul_le_inftyToOneNorm (A : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    |∑ i, ∑ j, u i * A i j * v j| ≤ inftyToOneNorm A := by
  let u₀ : ι → Bool := fun i ↦ decide (0 ≤ ∑ j, A i j * v j)
  let s₀ : ι → ℝ := fun i ↦ if u₀ i then 1 else -1
  let z : κ → ℝ := fun j ↦ ∑ i, s₀ i * A i j
  let v₀ : κ → Bool := fun j ↦ decide (0 ≤ z j)
  let t₀ : κ → ℝ := fun j ↦ if v₀ j then 1 else -1
  -- Step 1: Bound the outer `u` coordinates by `|u i| ≤ 1`.
  have h_row_abs : |∑ i, ∑ j, u i * A i j * v j| ≤ ∑ i, |∑ j, A i j * v j| := by
    have hfactor : (∑ i, ∑ j, u i * A i j * v j) = ∑ i, u i * ∑ j, A i j * v j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu i)
  -- Step 2: Replace `|∑ j, A i j * v j|` with `s₀ i * ∑ j, A i j * v j` and swap sums.
  have h_swap_col : ∑ i, |∑ j, A i j * v j| = ∑ j, z j * v j := by
    have hsign : ∑ i, |∑ j, A i j * v j| = ∑ i, s₀ i * ∑ j, A i j * v j :=
      Finset.sum_congr rfl fun i _ ↦ (sign_mul_self_abs (∑ j, A i j * v j)).symm
    rw [hsign]
    calc ∑ i, s₀ i * ∑ j, A i j * v j
        = ∑ i, ∑ j, s₀ i * A i j * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ j, ∑ i, s₀ i * A i j * v j := Finset.sum_comm
      _ = ∑ j, z j * v j := Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  -- Step 3: Maximize over the remaining `v` coordinates via signs `t₀`.
  have h_col_abs : ∑ j, z j * v j ≤ ∑ j, z j * t₀ j := by
    calc ∑ j, z j * v j
        ≤ ∑ j, |z j * v j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ j, |z j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, |z j| := Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (abs_nonneg _) (hv j)
      _ = ∑ j, z j * t₀ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm (z j) (t₀ j)]
            exact (sign_mul_self_abs (z j)).symm
  -- Step 4: Swap sums back to match the `inftyToOneNorm` bilinear pairing.
  have h_rearrange : ∑ j, z j * t₀ j = ∑ i, ∑ j, s₀ i * A i j * t₀ j := by
    calc ∑ j, z j * t₀ j
        = ∑ j, ∑ i, s₀ i * A i j * t₀ j :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i, ∑ j, s₀ i * A i j * t₀ j := Finset.sum_comm
  calc |∑ i, ∑ j, u i * A i j * v j|
      ≤ ∑ i, |∑ j, A i j * v j| := h_row_abs
    _ = ∑ j, z j * v j := h_swap_col
    _ ≤ ∑ j, z j * t₀ j := h_col_abs
    _ = ∑ i, ∑ j, s₀ i * A i j * t₀ j := h_rearrange
    _ ≤ |∑ i, ∑ j, s₀ i * A i j * t₀ j| := le_abs_self _
    _ ≤ inftyToOneNorm A := abs_bool_sum_mul_le_inftyToOneNorm A u₀ v₀

/-- Bilinear form bound in terms of `Matrix.inftyToOneNorm` for vectors in the `ℓ∞` unit ball. -/
theorem abs_dotProduct_mulVec_le_inftyToOneNorm (A : Matrix ι κ ℝ) {u : ι → ℝ} {v : κ → ℝ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |u ⬝ᵥ (A *ᵥ v)| ≤ inftyToOneNorm A := by
  have hu' : ∀ i, |u i| ≤ 1 := fun i ↦ by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)).mp hu i
  have hv' : ∀ j, |v j| ≤ 1 := fun j ↦ by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)).mp hv j
  rw [dotProduct_mulVec_eq_sum]
  exact abs_sum_mul_le_inftyToOneNorm A hu' hv'

/-- Continuous `ℓ∞` unit-ball supremum characterization of `Matrix.inftyToOneNorm`. -/
theorem inftyToOneNorm_eq_sSup (A : Matrix ι κ ℝ) :
    inftyToOneNorm A = sSup {r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, |u i| ≤ 1) ∧ (∀ j, |v j| ≤ 1) ∧ r = |u ⬝ᵥ (A *ᵥ v)|} := by
  let S : Set ℝ := {r : ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
    (∀ i, |u i| ≤ 1) ∧ (∀ j, |v j| ≤ 1) ∧ r = |u ⬝ᵥ (A *ᵥ v)|}
  have hS_ne : S.Nonempty := ⟨0, 0, 0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩
  have hbound : ∀ r ∈ S, r ≤ inftyToOneNorm A := by
    rintro r ⟨u, v, hu, hv, rfl⟩
    rw [dotProduct_mulVec_eq_sum]
    exact abs_sum_mul_le_inftyToOneNorm A hu hv
  have hS_bdd : BddAbove S := ⟨inftyToOneNorm A, hbound⟩
  refine le_antisymm ?_ (csSup_le hS_ne hbound)
  obtain ⟨u₀, v₀, huv⟩ := exists_bool_eq_inftyToOneNorm A
  let u : ι → ℝ := fun i ↦ if u₀ i then 1 else -1
  let v : κ → ℝ := fun j ↦ if v₀ j then 1 else -1
  have hu : ∀ i, |u i| ≤ 1 := fun i ↦ (abs_sign_bool (u₀ i)).le
  have hv : ∀ j, |v j| ≤ 1 := fun j ↦ (abs_sign_bool (v₀ j)).le
  have hmem : inftyToOneNorm A ∈ S := by
    refine ⟨u, v, hu, hv, ?_⟩
    rw [dotProduct_mulVec_eq_sum, ← huv]
  exact le_csSup hS_bdd hmem

/-- Mixed `ℓ∞ → ℓ¹` vector bound: `∑ i, |(A *ᵥ v) i| ≤ inftyToOneNorm A` whenever
`∀ j, |v j| ≤ 1`. -/
theorem sum_abs_mulVec_le_inftyToOneNorm (A : Matrix ι κ ℝ) {v : κ → ℝ} (hv : ∀ j, |v j| ≤ 1) :
    ∑ i, |(A *ᵥ v) i| ≤ inftyToOneNorm A := by
  let u : ι → ℝ := fun i ↦ if decide (0 ≤ (A *ᵥ v) i) then 1 else -1
  have hu : ∀ i, |u i| ≤ 1 := fun i ↦ (abs_sign_bool (decide (0 ≤ (A *ᵥ v) i))).le
  have hsum : ∑ i, |(A *ᵥ v) i| = u ⬝ᵥ (A *ᵥ v) :=
    Finset.sum_congr rfl fun i _ ↦ (sign_mul_self_abs ((A *ᵥ v) i)).symm
  calc ∑ i, |(A *ᵥ v) i|
      = u ⬝ᵥ (A *ᵥ v) := hsum
    _ ≤ |u ⬝ᵥ (A *ᵥ v)| := le_abs_self _
    _ = |∑ i, ∑ j, u i * A i j * v j| := by rw [dotProduct_mulVec_eq_sum]
    _ ≤ inftyToOneNorm A := abs_sum_mul_le_inftyToOneNorm A hu hv

/-- Operator-norm supremum characterization: `inftyToOneNorm A` equals the supremum of
`‖A *ᵥ v‖₁` over all vectors `v` in the `ℓ∞` unit ball. -/
theorem inftyToOneNorm_eq_sSup_l1_mulVec (A : Matrix ι κ ℝ) :
    inftyToOneNorm A =
      sSup {r : ℝ | ∃ v : κ → ℝ, (∀ j, |v j| ≤ 1) ∧ r = ∑ i, |(A *ᵥ v) i|} := by
  let S : Set ℝ := {r : ℝ | ∃ v : κ → ℝ, (∀ j, |v j| ≤ 1) ∧ r = ∑ i, |(A *ᵥ v) i|}
  have hS_ne : S.Nonempty := ⟨0, 0, fun _ ↦ by simp, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨inftyToOneNorm A, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact sum_abs_mulVec_le_inftyToOneNorm A hv
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨v, hv, hr⟩ ↦
    hr ▸ sum_abs_mulVec_le_inftyToOneNorm A hv)
  obtain ⟨u₀, v₀, huv⟩ := exists_bool_eq_inftyToOneNorm A
  let u : ι → ℝ := fun i ↦ if u₀ i then 1 else -1
  let v : κ → ℝ := fun j ↦ if v₀ j then 1 else -1
  have hv : ∀ j, |v j| ≤ 1 := fun j ↦ (abs_sign_bool (v₀ j)).le
  have hle : inftyToOneNorm A ≤ ∑ i, |(A *ᵥ v) i| := by
    calc inftyToOneNorm A
        = |∑ i, ∑ j, u i * A i j * v j| := huv.symm
      _ = |u ⬝ᵥ (A *ᵥ v)| := by rw [dotProduct_mulVec_eq_sum]
      _ ≤ ∑ i, |u i * (A *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |(A *ᵥ v) i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_sign_bool (u₀ i), one_mul]
  exact hle.trans (le_csSup hS_bdd ⟨v, hv, rfl⟩)

end ContinuousCharacterization

/-! ### Row-sum and Euclidean spectral-norm upper bounds -/

section Bounds

private lemma norm_toLp_signVec {α : Type*} [Fintype α] (w : α → Bool) :
    ‖(WithLp.toLp 2 (fun i ↦ if w i then (1 : ℝ) else -1) : EuclideanSpace ℝ α)‖ =
      Real.sqrt (Fintype.card α) := by
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ if w i then (1 : ℝ) else -1)
  have hsq : ‖x‖ ^ 2 = (Fintype.card α : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hconst : ∀ i : α, x.ofLp i ^ 2 = (1 : ℝ) := fun i ↦ by
      by_cases h : w i <;> simp [x, h]
    simp [hconst]
  rw [← hsq, Real.sqrt_sq (norm_nonneg x)]

/-- Row `ℓ¹`-sum upper bound: `inftyToOneNorm A ≤ ∑ i, rowL1Norm A i`. -/
theorem inftyToOneNorm_le_sum_rowL1Norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : inftyToOneNorm A ≤ ∑ i, rowL1Norm A i := by
  rw [inftyToOneNorm_le_iff]
  intro u v
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [rowL1Norm_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul, abs_sign_bool (u i), abs_sign_bool (v j), one_mul, mul_one,
    Real.norm_eq_abs]

/-- Column `ℓ¹`-sum upper bound: `inftyToOneNorm A ≤ ∑ j, colL1Norm A j`. -/
theorem inftyToOneNorm_le_sum_colL1Norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : inftyToOneNorm A ≤ ∑ j, colL1Norm A j := by
  simpa only [inftyToOneNorm_transpose, rowL1Norm_transpose] using
    inftyToOneNorm_le_sum_rowL1Norm Aᵀ

/-- Rectangular spectral-norm upper bound:
`inftyToOneNorm A ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card κ) * ‖A‖`. -/
theorem inftyToOneNorm_le_sqrt_card_mul_l2OpNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) :
    inftyToOneNorm A ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card κ) * ‖A‖ := by
  rw [inftyToOneNorm_le_iff]
  intro u v
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if u i then (1 : ℝ) else -1)
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j ↦ if v j then (1 : ℝ) else -1)
  have hx : ‖x‖ = Real.sqrt (Fintype.card ι) := norm_toLp_signVec u
  have hy : ‖y‖ = Real.sqrt (Fintype.card κ) := norm_toLp_signVec v
  have hinner :
      (∑ i, ∑ j, (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1)) =
        ⟪x, (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ y.ofLp)⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ y.ofLp)).ofLp i = (A *ᵥ y.ofLp) i := rfl
    rw [RCLike.inner_apply, conj_trivial, hcoord, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if u i then (1 : ℝ) else -1) * A i j * (if v j then (1 : ℝ) else -1) =
      A i j * (if v j then (1 : ℝ) else -1) * (if u i then (1 : ℝ) else -1)
    ring
  rw [hinner]
  calc |⟪x, (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ y.ofLp)⟫|
      ≤ ‖x‖ * ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ y.ofLp)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec y) (norm_nonneg x)
    _ = Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card κ) * ‖A‖ := by
          rw [hx, hy]
          ring

/-- Square spectral-norm upper bound: `inftyToOneNorm A ≤ (Fintype.card d : ℝ) * ‖A‖` for any
square real matrix `A : Matrix d d ℝ`. -/
theorem inftyToOneNorm_le_card_mul_l2OpNorm {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) : inftyToOneNorm A ≤ (Fintype.card d : ℝ) * ‖A‖ := by
  refine (inftyToOneNorm_le_sqrt_card_mul_l2OpNorm A).trans_eq ?_
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

end Bounds

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Nontrivial sharpness witness on `Fin 2`: the all-ones `2 × 2` matrix attains exact equality in
both `inftyToOneNorm_le_card_mul_l2OpNorm` and `inftyToOneNorm_le_sum_rowL1Norm`, with strictly
positive mixed norm. -/
theorem exists_inftyToOneNorm_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ 0 < inftyToOneNorm A ∧
      inftyToOneNorm A = (Fintype.card (Fin 2) : ℝ) * ‖A‖ ∧
      inftyToOneNorm A = ∑ i, rowL1Norm A i := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hA_ne : A ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [A] at h0
  have hrow_sum : ∑ i, rowL1Norm A i = 4 := by
    simp [A, rowL1Norm_def]
    norm_num
  have hge4 : 4 ≤ inftyToOneNorm A := by
    have h4 := abs_bool_sum_mul_le_inftyToOneNorm A (fun _ ↦ true) (fun _ ↦ true)
    have heval : |∑ i : Fin 2, ∑ j : Fin 2,
        (if (true : Bool) then (1 : ℝ) else -1) * A i j *
          (if (true : Bool) then (1 : ℝ) else -1)| = 4 := by
      simp [A]
      norm_num
    exact heval ▸ h4
  have hnorm_eq : inftyToOneNorm A = 4 :=
    le_antisymm ((inftyToOneNorm_le_sum_rowL1Norm A).trans_eq hrow_sum) hge4
  have hsymm : A.IsSymm := by
    ext _ _
    simp [A]
  have hmaxRow : maxRowL1Norm A = 2 := by
    refine le_antisymm ((maxRowL1Norm_le_iff A).mpr ⟨by norm_num, fun i ↦ ?_⟩) ?_
    · simp [A, rowL1Norm_def]
    · have h0 := rowL1Norm_le_maxRowL1Norm A 0
      have hr0 : rowL1Norm A 0 = 2 := by simp [A, rowL1Norm_def]
      exact hr0 ▸ h0
  have hop_le : ‖A‖ ≤ 2 := (l2_opNorm_le_maxRowL1_of_isSymm hsymm).trans_eq hmaxRow
  have hop_ge : 2 ≤ ‖A‖ := by
    have hcard : 4 ≤ (Fintype.card (Fin 2) : ℝ) * ‖A‖ :=
      hnorm_eq ▸ inftyToOneNorm_le_card_mul_l2OpNorm A
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hcard
    linarith
  have hop_eq : ‖A‖ = 2 := le_antisymm hop_le hop_ge
  refine ⟨A, hA_ne, by linarith, ?_, by rw [hnorm_eq, hrow_sum]⟩
  rw [hnorm_eq, hop_eq]
  norm_num

/-- Strict-inequality witness on `Fin 2`: the `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]` has
positive mixed norm `2`, strictly below both `2 * ‖A‖ = 2 √2` and `∑ i, rowL1Norm A i = 4`. -/
theorem exists_inftyToOneNorm_strict_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < inftyToOneNorm A ∧
      inftyToOneNorm A < (Fintype.card (Fin 2) : ℝ) * ‖A‖ ∧
      inftyToOneNorm A < ∑ i, rowL1Norm A i := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hnorm_le : inftyToOneNorm A ≤ 2 := by
    rw [inftyToOneNorm_le_iff]
    intro u v
    simp only [Fin.sum_univ_two]
    rcases Bool.dichotomy (u 0) with hu0 | hu0 <;> rcases Bool.dichotomy (u 1) with hu1 | hu1 <;>
      rcases Bool.dichotomy (v 0) with hv0 | hv0 <;> rcases Bool.dichotomy (v 1) with hv1 | hv1 <;>
      simp [A, hu0, hu1, hv0, hv1] <;> norm_num
  have hnorm_ge : 2 ≤ inftyToOneNorm A := by
    have h2 := abs_bool_sum_mul_le_inftyToOneNorm A (fun _ ↦ true) (fun _ ↦ true)
    have heval : |∑ i : Fin 2, ∑ j : Fin 2,
        (if (true : Bool) then (1 : ℝ) else -1) * A i j *
          (if (true : Bool) then (1 : ℝ) else -1)| = 2 := by
      simp [A, Fin.sum_univ_two]
      norm_num
    exact heval ▸ h2
  have hnorm_eq : inftyToOneNorm A = 2 := le_antisymm hnorm_le hnorm_ge
  have hGram : Aᴴ * A = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsq : ‖A‖ * ‖A‖ = 2 := by
    calc ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ := (l2_opNorm_conjTranspose_mul_self A).symm
      _ = ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [hGram]
      _ = ‖(2 : ℝ)‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_smul _ _
      _ = 2 * 1 := by
            have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun _ ↦ (1 : ℝ)) := by
              ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
            rw [h1, l2_opNorm_diagonal]
            have hpi : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by simp
            rw [hpi]
            norm_num
      _ = 2 := mul_one 2
  have hop_eq : ‖A‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg A), sq, hsq]
  have hrow_sum : ∑ i, rowL1Norm A i = 4 := by
    simp [A, rowL1Norm_def, Fin.sum_univ_two]
    norm_num
  refine ⟨A, by linarith, ?_, ?_⟩
  · rw [hnorm_eq, hop_eq]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  · rw [hnorm_eq, hrow_sum]
    norm_num

end Witnesses

end Matrix
