module

public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StandardForm

/-!
# Gomory Mixed-Integer Inequalities, Slack Reformulation, and Weak-GMI Dominance

This module develops the algebraic and polyhedral foundations of Gomory mixed-integer (GMI)
cutting planes for standard-form mixed-integer linear programs in finite-dimensional coordinate
spaces `n → ℝ`:

1. **Standard-form MILPs and slack-variable equivalence**: `milpStdFeasibleSet A b J`, antitonicity
   in `J`, and the slack-variable reformulation (`slackStdMatrix A`, `slackStdFeasibleEquiv`)
   identifying `{x | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J` with equality-form MILPs on
   `n ⊕ m` while preserving linear objectives, LP optimality, and `milpOptValue`.
2. **GMI and weak-GMI inequalities**: coordinatewise formulas `gmiCoeff` and `weakGmiCoeff`, cut
   normal vectors `gmiCutVec` and `weakGmiCutVec`, cut functionals `gmiCutLhs` and `weakGmiCutLhs`,
   specialization at `J = ∅`, and four-sum and two-sum `Finset` decompositions.
3. **Step-by-step derivation and validity of the GMI inequality**: ceiling-fractional identity
   `ceil_add_fract_sub_one_eq`, strengthening inequality `gmi_strengthening_lt`, modular remainder
   coefficients `gmiRemainderCoeff` and integer-shift identity `exists_int_gmi_fract_sum_eq`,
   disjunctive branch bounds, maximum aggregation `one_le_dotProduct_max_of_or`, and global
   validity `one_le_gmiCutLhs_of_dotProduct_eq` and `one_le_gmiCutLhs_of_mem_milpStdFeasibleSet`.
4. **Orthant dominance, set antitonicity, nonvanishing, and strict witnesses**: nonnegativity
   `gmiCoeff_nonneg`, antitonicity `gmiCoeff_antitone`, dominance over `weakGmiCoeff`
   (`gmiCoeff_le_weakGmiCoeff`), strict strengthening outside `[Int.fract b - 1, Int.fract b]`
   (`gmiCoeff_lt_iff_notMem_Icc_of_mem_diff`, `gmiCoeff_lt_of_mem_diff`,
   `gmiCoeff_lt_of_mem_diff_of_gt`), cut-level orthant dominance, nonvanishing
   `gmiCutVec_ne_zero_of_exists_feasible`, and `Fin 2 → ℝ` strict-dominance witnesses.

## Main declarations

- `Optimization.milpStdFeasibleSet`, `Optimization.slackStdMatrix`,
  `Optimization.slackStdFeasibleEquiv`, `Optimization.milpOptValue_slackStdMatrix_sumElim`,
  `Optimization.sumElim_sub_mulVec_mem_milpStdFeasibleSet_iff`,
  `Optimization.proj_inl_mem_of_mem_milpStdFeasibleSet`, `Optimization.sumElim_zero_dotProduct`.
- `Optimization.fract_pos_iff_notMem_range_intCast`, `Optimization.gmiCoeff`,
  `Optimization.gmiCutVec`, `Optimization.gmiCutLhs`, `Optimization.weakGmiCoeff`,
  `Optimization.weakGmiCutVec`, `Optimization.weakGmiCutLhs`,
  `Optimization.sum_gmi_four_parts_eq_gmiCutLhs`.
- `Optimization.ceil_add_fract_sub_one_eq`, `Optimization.gmi_strengthening_lt`,
  `Optimization.gmiRemainderCoeff`, `Optimization.exists_int_gmi_fract_sum_eq`,
  `Optimization.one_le_dotProduct_max_of_or`, `Optimization.one_le_gmiCutLhs_of_dotProduct_eq`,
  `Optimization.one_le_gmiCutLhs_of_mem_milpStdFeasibleSet`.
- `Optimization.gmiCoeff_nonneg`, `Optimization.gmiCoeff_antitone`,
  `Optimization.gmiCoeff_le_weakGmiCoeff`, `Optimization.gmiCoeff_lt_of_mem_diff`,
  `Optimization.gmiCutLhs_le_of_subset`, `Optimization.one_le_gmiCutLhs_of_subset`,
  `Optimization.gmiCutLhs_le_weakGmiCutLhs`,
  `Optimization.one_le_weakGmiCutLhs_of_one_le_gmiCutLhs`,
  `Optimization.gmiCutVec_ne_zero_of_exists_feasible`,
  `Optimization.exists_strict_dominance_gmiCutLhs_fin_two`.

## References

* Mark Turner, Timo Berthold, Mathieu Besançon, Thorsten Koch, *Branching via Cutting Plane
  Selection: Improving Hybrid Branching*, arXiv:2306.06050 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Standard-form MILPs and slack-variable equivalence -/

section StandardFormMILP
variable {m n : Type*}

section FeasibleSet
variable [Fintype n]

/-- The feasible set $\{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0,\; x_i \in \mathbb{Z}\;
(\forall i \in J)\}$ of a standard-form mixed-integer linear program. -/
@[expose] def milpStdFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n) : Set (n → ℝ) :=
  {x | LinearProgramming.IsPrimalFeasible A b x} ∩ mixedIntPoints J

lemma milpStdFeasibleSet_def (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n) :
    milpStdFeasibleSet A b J =
      {x | LinearProgramming.IsPrimalFeasible A b x} ∩ mixedIntPoints J := rfl

@[simp, grind =]
lemma mem_milpStdFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {x : n → ℝ} :
    x ∈ milpStdFeasibleSet A b J ↔
      LinearProgramming.IsPrimalFeasible A b x ∧ x ∈ mixedIntPoints J := .rfl

/-- Enlarging the set `J` of integer-constrained coordinates shrinks `milpStdFeasibleSet A b J`. -/
theorem milpStdFeasibleSet_anti (A : Matrix m n ℝ) (b : m → ℝ) {J₁ J₂ : Set n} (hJ : J₁ ⊆ J₂) :
    milpStdFeasibleSet A b J₂ ⊆ milpStdFeasibleSet A b J₁ :=
  Set.inter_subset_inter_right _ (mixedIntPoints_anti hJ)

@[simp] lemma milpStdFeasibleSet_empty (A : Matrix m n ℝ) (b : m → ℝ) :
    milpStdFeasibleSet A b ∅ = {x | LinearProgramming.IsPrimalFeasible A b x} := by
  simp [milpStdFeasibleSet_def]

@[simp] lemma milpStdFeasibleSet_univ (A : Matrix m n ℝ) (b : m → ℝ) :
    milpStdFeasibleSet A b Set.univ =
      {x | LinearProgramming.IsPrimalFeasible A b x} ∩ intPoints n := by
  simp [milpStdFeasibleSet_def]

end FeasibleSet

/-- Augmented constraint matrix `[A | I]` on `n ⊕ m` introducing one nonnegative slack variable per
row of `A : Matrix m n ℝ`. -/
@[expose] noncomputable def slackStdMatrix (A : Matrix m n ℝ) : Matrix m (n ⊕ m) ℝ := by
  classical exact fun r ↦ Sum.elim (A r) (Pi.single r 1)

lemma slackStdMatrix_def [DecidableEq m] (A : Matrix m n ℝ) :
    slackStdMatrix A = fun r ↦ Sum.elim (A r) (Pi.single r 1) := by
  ext r (i | s)
  · rfl
  · dsimp [slackStdMatrix]; by_cases h : s = r <;> simp [h]

@[simp, grind =] lemma slackStdMatrix_apply_inl (A : Matrix m n ℝ) (r : m) (i : n) :
    slackStdMatrix A r (Sum.inl i) = A r i := rfl

@[simp] lemma slackStdMatrix_apply_inr_self (A : Matrix m n ℝ) (r : m) :
    slackStdMatrix A r (Sum.inr r) = 1 := by
  classical rw [slackStdMatrix_def]; simp

/-- Off-diagonal slack-block entries of `slackStdMatrix A` vanish. -/
theorem slackStdMatrix_apply_inr_of_ne (A : Matrix m n ℝ) {r s : m} (h : s ≠ r) :
    slackStdMatrix A r (Sum.inr s) = 0 := by
  classical rw [slackStdMatrix_def]; simp [Pi.single_eq_of_ne h]

section SlackEquiv
variable [Fintype m] [Fintype n]

/-- Multiplying `slackStdMatrix A` by `z : n ⊕ m → ℝ` adds `A *ᵥ (z ∘ Sum.inl)` to `z ∘ Sum.inr`. -/
@[simp, grind =] lemma slackStdMatrix_mulVec (A : Matrix m n ℝ) (z : n ⊕ m → ℝ) :
    slackStdMatrix A *ᵥ z = A *ᵥ (fun i ↦ z (Sum.inl i)) + fun r ↦ z (Sum.inr r) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, slackStdMatrix_apply_inl,
    Pi.add_apply]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; rw [slackStdMatrix_apply_inr_of_ne A hsr, zero_mul]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Every standard-form feasible vector `z` for `(slackStdMatrix A, b)` is uniquely determined by
its original coordinates `x i = z (Sum.inl i)` via `z = Sum.elim x (b - A *ᵥ x)`. -/
theorem eq_sumElim_sub_mulVec_of_isPrimalFeasible_slackStdMatrix
    {A : Matrix m n ℝ} {b : m → ℝ} {z : n ⊕ m → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (slackStdMatrix A) b z) :
    z = Sum.elim (fun i ↦ z (Sum.inl i)) (b - A *ᵥ fun i ↦ z (Sum.inl i)) := by
  have heq := hz.mulVec_eq
  rw [slackStdMatrix_mulVec] at heq
  ext (i | r)
  · rfl
  · have hr := congrFun heq r
    simp only [Pi.add_apply, Sum.elim_inr, Pi.sub_apply] at hr ⊢
    linarith

/-- Lifting `x : n → ℝ` by slack variables `b - A *ᵥ x` yields a feasible point of
`milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)` if and only if `A *ᵥ x ≤ b`, `0 ≤ x`, and
`x ∈ mixedIntPoints J`. -/
theorem sumElim_sub_mulVec_mem_milpStdFeasibleSet_iff
    {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {x : n → ℝ} :
    Sum.elim x (b - A *ᵥ x) ∈ milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J) ↔
      x ∈ {x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J := by
  have hsum : (A *ᵥ fun i ↦ x i) + (fun r ↦ b r - (A *ᵥ x) r) = b := add_sub_cancel (A *ᵥ x) b
  simp only [mem_milpStdFeasibleSet_iff, LinearProgramming.isPrimalFeasible_iff,
    slackStdMatrix_mulVec, Sum.elim_inl, Sum.elim_inr, hsum, true_and, Sum.forall,
    Pi.sub_apply, sub_nonneg, mem_mixedIntPoints_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.le_def]
  exact and_congr_left' and_comm

/-- Forward slack lift preserving MILP feasibility from nonnegative inequality form to standard
equality form. -/
theorem sumElim_sub_mulVec_mem_milpStdFeasibleSet
    {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {x : n → ℝ}
    (hx : x ∈ {x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J) :
    Sum.elim x (b - A *ᵥ x) ∈ milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J) :=
  sumElim_sub_mulVec_mem_milpStdFeasibleSet_iff.mpr hx

/-- Coordinate projection `z ↦ (fun i ↦ z (Sum.inl i))` maps any standard-form feasible solution of
`milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)` into `{x | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩
mixedIntPoints J`. -/
theorem proj_inl_mem_of_mem_milpStdFeasibleSet
    {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {z : n ⊕ m → ℝ}
    (hz : z ∈ milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)) :
    (fun i ↦ z (Sum.inl i)) ∈ {x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J := by
  rw [← sumElim_sub_mulVec_mem_milpStdFeasibleSet_iff]
  rwa [← eq_sumElim_sub_mulVec_of_isPrimalFeasible_slackStdMatrix
    (mem_milpStdFeasibleSet_iff.mp hz).1]

/-- Bundled slack-variable bijection between `{x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩
mixedIntPoints J` and `milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)`. -/
@[expose] def slackStdFeasibleEquiv (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n) :
    ↥({x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J) ≃
      ↥(milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)) where
  toFun x := ⟨Sum.elim x.val (b - A *ᵥ x.val), sumElim_sub_mulVec_mem_milpStdFeasibleSet x.property⟩
  invFun z := ⟨fun i ↦ z.val (Sum.inl i), proj_inl_mem_of_mem_milpStdFeasibleSet z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Subtype.ext (eq_sumElim_sub_mulVec_of_isPrimalFeasible_slackStdMatrix
    (mem_milpStdFeasibleSet_iff.mp z.property).1).symm

@[simp, grind =] lemma coe_slackStdFeasibleEquiv_apply (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (x : ↥({x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J)) :
    (slackStdFeasibleEquiv A b J x : n ⊕ m → ℝ) = Sum.elim x.val (b - A *ᵥ x.val) := rfl

@[simp, grind =] lemma coe_slackStdFeasibleEquiv_symm_apply (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (z : ↥(milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J))) :
    ((slackStdFeasibleEquiv A b J).symm z : n → ℝ) = fun i ↦ z.val (Sum.inl i) := rfl

/-- Extending an objective vector `c : n → ℝ` by zero on slack coordinates preserves the linear
objective on every vector `z : n ⊕ m → ℝ`. -/
@[simp, grind =] lemma sumElim_zero_dotProduct (c : n → ℝ) (z : n ⊕ m → ℝ) :
    Sum.elim c 0 ⬝ᵥ z = c ⬝ᵥ fun i ↦ z (Sum.inl i) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Evaluating the slack-extended objective `Sum.elim c 0` on `Sum.elim x s` recovers `c ⬝ᵥ x`. -/
theorem sumElim_zero_dotProduct_sumElim (c x : n → ℝ) (s : m → ℝ) :
    Sum.elim c 0 ⬝ᵥ Sum.elim x s = c ⬝ᵥ x := by simp

/-- Slack-variable reformulation preserves the extended-real MILP optimal objective value. -/
theorem milpOptValue_slackStdMatrix_sumElim (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (J : Set n) :
    milpOptValue (Sum.elim c 0) (milpStdFeasibleSet (slackStdMatrix A) b (Sum.inl '' J)) =
      milpOptValue c ({x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J) := by
  rw [milpOptValue_def, milpOptValue_def]; congr 1; ext v; simp only [Set.mem_image]
  exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨fun i ↦ z (Sum.inl i), proj_inl_mem_of_mem_milpStdFeasibleSet hz,
    by simpa using hv⟩, fun ⟨x, hx, hv⟩ ↦ ⟨Sum.elim x (b - A *ᵥ x),
    sumElim_sub_mulVec_mem_milpStdFeasibleSet hx, by simpa using hv⟩⟩

/-- LP relaxation optimality of `Sum.elim x (b - A *ᵥ x)` is equivalent to minimizing `c ⬝ᵥ x`
over `{x | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i}`. -/
theorem isPrimalOptimal_slackStdMatrix_sumElim_iff {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} :
    LinearProgramming.IsPrimalOptimal (slackStdMatrix A) b (Sum.elim c 0)
        (Sum.elim x (b - A *ᵥ x)) ↔
      (A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i) ∧
        ∀ x' : n → ℝ, A *ᵥ x' ≤ b → (∀ i, 0 ≤ x' i) → c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
  have hfeas_iff (y : n → ℝ) :
      LinearProgramming.IsPrimalFeasible (slackStdMatrix A) b (Sum.elim y (b - A *ᵥ y)) ↔
        A *ᵥ y ≤ b ∧ ∀ i, 0 ≤ y i := by
    simpa [mem_milpStdFeasibleSet_iff] using
      (sumElim_sub_mulVec_mem_milpStdFeasibleSet_iff (A := A) (b := b) (J := ∅) (x := y))
  rw [LinearProgramming.isPrimalOptimal_iff, hfeas_iff]
  refine and_congr_right fun _ ↦ ⟨fun hopt x' hx'b hx'0 ↦ ?_, fun hopt z hz ↦ ?_⟩
  · simpa using hopt (Sum.elim x' (b - A *ᵥ x')) ((hfeas_iff x').mpr ⟨hx'b, hx'0⟩)
  · have hz_proj := proj_inl_mem_of_mem_milpStdFeasibleSet (J := ∅)
      (mem_milpStdFeasibleSet_iff.mpr ⟨hz, by simp⟩)
    simpa using hopt (fun i ↦ z (Sum.inl i)) hz_proj.1.1 hz_proj.1.2

end SlackEquiv
end StandardFormMILP

/-! ### 2. GMI inequality and weak-GMI inequality definitions -/

section GMIDefs

/-- A real number `r` has strictly positive fractional part if and only if it is not an integer. -/
theorem fract_pos_iff_notMem_range_intCast {r : ℝ} :
    0 < Int.fract r ↔ r ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rw [← Int.fract_eq_zero_iff, lt_iff_le_and_ne]
  exact ⟨fun h h0 ↦ h.2 h0.symm, fun h ↦ ⟨Int.fract_nonneg r, Ne.symm h⟩⟩

private lemma one_sub_fract_pos (r : ℝ) : 0 < 1 - Int.fract r :=
  sub_pos.mpr (Int.fract_lt_one r)

section CoeffDefs
variable {n : Type*}

/-- Coordinate `i` of the Gomory mixed-integer (GMI) inequality derived from a valid equality row
`a ⬝ᵥ x = b` with integer-constrained coordinate set `J : Set n`. -/
@[expose] noncomputable def gmiCoeff (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) : ℝ := by
  classical
  exact if i ∈ J then
    if Int.fract (a i) ≤ Int.fract b then Int.fract (a i) / Int.fract b
    else (1 - Int.fract (a i)) / (1 - Int.fract b)
  else
    if 0 ≤ a i then a i / Int.fract b else -a i / (1 - Int.fract b)

lemma gmiCoeff_def (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) [Decidable (i ∈ J)] :
    gmiCoeff J a b i =
      if i ∈ J then
        if Int.fract (a i) ≤ Int.fract b then Int.fract (a i) / Int.fract b
        else (1 - Int.fract (a i)) / (1 - Int.fract b)
      else
        if 0 ≤ a i then a i / Int.fract b else -a i / (1 - Int.fract b) := by
  unfold gmiCoeff; split_ifs <;> rfl

@[simp, grind =] lemma gmiCoeff_of_mem_of_le {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∈ J) (hle : Int.fract (a i) ≤ Int.fract b) :
    gmiCoeff J a b i = Int.fract (a i) / Int.fract b := by
  classical rw [gmiCoeff_def]; simp [hi, hle]

@[simp, grind =] lemma gmiCoeff_of_mem_of_gt {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∈ J) (hgt : Int.fract b < Int.fract (a i)) :
    gmiCoeff J a b i = (1 - Int.fract (a i)) / (1 - Int.fract b) := by
  classical rw [gmiCoeff_def]; simp [hi, not_le.mpr hgt]

@[simp, grind =] lemma gmiCoeff_of_notMem_of_nonneg {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∉ J) (ha : 0 ≤ a i) :
    gmiCoeff J a b i = a i / Int.fract b := by
  classical rw [gmiCoeff_def]; simp [hi, ha]

@[simp, grind =] lemma gmiCoeff_of_notMem_of_neg {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∉ J) (ha : a i < 0) :
    gmiCoeff J a b i = -a i / (1 - Int.fract b) := by
  classical rw [gmiCoeff_def]; simp [hi, not_le.mpr ha]

/-- On any integer-constrained coordinate `i ∈ J` whose row coefficient `a i` is an integer, the
GMI coefficient vanishes. -/
theorem gmiCoeff_eq_zero_of_mem_of_intCast {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∈ J) {z : ℤ} (ha : a i = (z : ℝ)) :
    gmiCoeff J a b i = 0 := by
  have hfract : Int.fract (a i) = 0 := by rw [ha, Int.fract_intCast]
  rw [gmiCoeff_of_mem_of_le hi (by rw [hfract]; exact Int.fract_nonneg b), hfract, zero_div]

@[simp] lemma gmiCoeff_eq_zero_of_eq_zero {J : Set n} {a : n → ℝ} {b : ℝ} {i : n} (ha : a i = 0) :
    gmiCoeff J a b i = 0 := by
  by_cases hi : i ∈ J
  · exact gmiCoeff_eq_zero_of_mem_of_intCast hi (z := 0) (by simpa using ha)
  · rw [gmiCoeff_of_notMem_of_nonneg hi (by linarith), ha, zero_div]

/-- Normal vector `i ↦ gmiCoeff J a b i` of the GMI inequality `gmiCutLhs J a b x ≥ 1`. -/
@[expose] noncomputable def gmiCutVec (J : Set n) (a : n → ℝ) (b : ℝ) : n → ℝ := gmiCoeff J a b

lemma gmiCutVec_def (J : Set n) (a : n → ℝ) (b : ℝ) : gmiCutVec J a b = gmiCoeff J a b := rfl

@[simp, grind =] lemma gmiCutVec_apply (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) :
    gmiCutVec J a b i = gmiCoeff J a b i := rfl

/-- Coordinate `i` of the unstrengthened (weak-GMI) intersection cut derived from the elementary
split on `a ⬝ᵥ x = b`, treating every variable as continuous. -/
@[expose] noncomputable def weakGmiCoeff (a : n → ℝ) (b : ℝ) (i : n) : ℝ :=
  if 0 ≤ a i then a i / Int.fract b else -a i / (1 - Int.fract b)

lemma weakGmiCoeff_def (a : n → ℝ) (b : ℝ) (i : n) :
    weakGmiCoeff a b i = if 0 ≤ a i then a i / Int.fract b else -a i / (1 - Int.fract b) := rfl

@[simp, grind =] lemma weakGmiCoeff_of_nonneg {a : n → ℝ} {b : ℝ} {i : n} (ha : 0 ≤ a i) :
    weakGmiCoeff a b i = a i / Int.fract b := by rw [weakGmiCoeff_def]; simp [ha]

@[simp, grind =] lemma weakGmiCoeff_of_neg {a : n → ℝ} {b : ℝ} {i : n} (ha : a i < 0) :
    weakGmiCoeff a b i = -a i / (1 - Int.fract b) := by
  rw [weakGmiCoeff_def]; simp [not_le.mpr ha]

/-- When `a i = 0`, the weak-GMI coefficient at coordinate `i` vanishes. -/
theorem weakGmiCoeff_eq_zero_of_eq_zero {a : n → ℝ} {b : ℝ} {i : n} (ha : a i = 0) :
    weakGmiCoeff a b i = 0 := by simp [ha]

private lemma gmiCoeff_eq_weakGmiCoeff_of_notMem {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∉ J) : gmiCoeff J a b i = weakGmiCoeff a b i := by
  by_cases ha : 0 ≤ a i
  · rw [gmiCoeff_of_notMem_of_nonneg hi ha, weakGmiCoeff_of_nonneg ha]
  · have ha' : a i < 0 := lt_of_not_ge ha
    rw [gmiCoeff_of_notMem_of_neg hi ha', weakGmiCoeff_of_neg ha']

/-- With empty integer index set `J = ∅`, `gmiCoeff` coincides with `weakGmiCoeff`. -/
@[simp, grind =] lemma gmiCoeff_empty_eq (a : n → ℝ) (b : ℝ) :
    gmiCoeff (∅ : Set n) a b = weakGmiCoeff a b :=
  funext fun _ ↦ gmiCoeff_eq_weakGmiCoeff_of_notMem (Set.notMem_empty _)

/-- Normal vector `i ↦ weakGmiCoeff a b i` of the weak-GMI inequality. -/
@[expose] noncomputable def weakGmiCutVec (a : n → ℝ) (b : ℝ) : n → ℝ := weakGmiCoeff a b

lemma weakGmiCutVec_def (a : n → ℝ) (b : ℝ) : weakGmiCutVec a b = weakGmiCoeff a b := rfl

@[simp, grind =] lemma weakGmiCutVec_apply (a : n → ℝ) (b : ℝ) (i : n) :
    weakGmiCutVec a b i = weakGmiCoeff a b i := rfl

@[simp, grind =] lemma gmiCutVec_empty_eq (a : n → ℝ) (b : ℝ) :
    gmiCutVec (∅ : Set n) a b = weakGmiCutVec a b := by simp [gmiCutVec_def, weakGmiCutVec_def]

end CoeffDefs

section CutLhs
variable {n : Type*} [Fintype n]

/-- Left-hand side `gmiCutVec J a b ⬝ᵥ x` of the GMI inequality `1 ≤ gmiCutLhs J a b x`. -/
@[expose] noncomputable def gmiCutLhs (J : Set n) (a : n → ℝ) (b : ℝ) (x : n → ℝ) : ℝ :=
  gmiCutVec J a b ⬝ᵥ x

lemma gmiCutLhs_def (J : Set n) (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    gmiCutLhs J a b x = gmiCutVec J a b ⬝ᵥ x := rfl

/-- Coordinatewise `Finset` sum expansion of `gmiCutLhs J a b x`. -/
theorem gmiCutLhs_eq_sum (J : Set n) (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    gmiCutLhs J a b x = ∑ i, gmiCoeff J a b i * x i := rfl

@[simp, grind =] lemma gmiCutLhs_zero (J : Set n) (a : n → ℝ) (b : ℝ) :
    gmiCutLhs J a b 0 = 0 := dotProduct_zero _

@[simp, grind =] lemma gmiCutLhs_add (J : Set n) (a : n → ℝ) (b : ℝ) (x y : n → ℝ) :
    gmiCutLhs J a b (x + y) = gmiCutLhs J a b x + gmiCutLhs J a b y := dotProduct_add _ x y

@[simp, grind =] lemma gmiCutLhs_smul (J : Set n) (a : n → ℝ) (b : ℝ) (c : ℝ) (x : n → ℝ) :
    gmiCutLhs J a b (c • x) = c * gmiCutLhs J a b x := by simp [gmiCutLhs_def]

@[simp, grind =] lemma gmiCutLhs_single [DecidableEq n] (J : Set n) (a : n → ℝ) (b : ℝ)
    (i : n) (r : ℝ) :
    gmiCutLhs J a b (Pi.single i r) = gmiCoeff J a b i * r := by simp [gmiCutLhs_def]

/-- Left-hand side `weakGmiCutVec a b ⬝ᵥ x` of the weak-GMI inequality `1 ≤ weakGmiCutLhs a b x`. -/
@[expose] noncomputable def weakGmiCutLhs (a : n → ℝ) (b : ℝ) (x : n → ℝ) : ℝ :=
  weakGmiCutVec a b ⬝ᵥ x

lemma weakGmiCutLhs_def (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    weakGmiCutLhs a b x = weakGmiCutVec a b ⬝ᵥ x := rfl

/-- Coordinatewise `Finset` sum expansion of `weakGmiCutLhs a b x`. -/
theorem weakGmiCutLhs_eq_sum (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    weakGmiCutLhs a b x = ∑ i, weakGmiCoeff a b i * x i := rfl

@[simp, grind =] lemma gmiCutLhs_empty_eq (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    gmiCutLhs (∅ : Set n) a b x = weakGmiCutLhs a b x := by
  simp [gmiCutLhs_def, weakGmiCutLhs_def]

@[simp, grind =] lemma weakGmiCutLhs_zero (a : n → ℝ) (b : ℝ) :
    weakGmiCutLhs a b 0 = 0 := dotProduct_zero _

@[simp, grind =] lemma weakGmiCutLhs_add (a : n → ℝ) (b : ℝ) (x y : n → ℝ) :
    weakGmiCutLhs a b (x + y) = weakGmiCutLhs a b x + weakGmiCutLhs a b y := dotProduct_add _ x y

@[simp, grind =] lemma weakGmiCutLhs_smul (a : n → ℝ) (b : ℝ) (c : ℝ) (x : n → ℝ) :
    weakGmiCutLhs a b (c • x) = c * weakGmiCutLhs a b x := by simp [weakGmiCutLhs_def]

@[simp, grind =] lemma weakGmiCutLhs_single [DecidableEq n] (a : n → ℝ) (b : ℝ) (i : n) (r : ℝ) :
    weakGmiCutLhs a b (Pi.single i r) = weakGmiCoeff a b i * r := by simp [weakGmiCutLhs_def]

/-- Four-part `Finset` decomposition of `gmiCutLhs J a b x` partitioning integer-constrained
indices around `Int.fract b` and continuous indices by sign. -/
theorem sum_gmi_four_parts_eq_gmiCutLhs (J : Set n) [DecidablePred (· ∈ J)] (a : n → ℝ) (b : ℝ)
    (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ J ∧ Int.fract (a i) ≤ Int.fract b),
        (Int.fract (a i) / Int.fract b) * x i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ J ∧ Int.fract b < Int.fract (a i)),
        ((1 - Int.fract (a i)) / (1 - Int.fract b)) * x i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ J ∧ 0 ≤ a i),
        (a i / Int.fract b) * x i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ J ∧ a i < 0),
        (a i / (1 - Int.fract b)) * x i) =
      gmiCutLhs J a b x := by
  rw [gmiCutLhs_eq_sum]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ J
  · by_cases hle : Int.fract (a i) ≤ Int.fract b
    · have hng : ¬ Int.fract b < Int.fract (a i) := not_lt.mpr hle
      simp [hi, hle, hng]
    · have hgt : Int.fract b < Int.fract (a i) := not_le.mp hle
      simp [hi, hle, hgt]
  · by_cases ha : 0 ≤ a i
    · have hnn : ¬ a i < 0 := not_lt.mpr ha
      simp [hi, ha, hnn]
    · have ha' : a i < 0 := lt_of_not_ge ha
      simp only [hi, false_and, ↓reduceIte, not_false_eq_true, ha, and_false, ha', and_self,
        zero_add, gmiCoeff_of_notMem_of_neg hi ha']
      ring

/-- Two-part `Finset` decomposition of `weakGmiCutLhs a b x` splitting variables by the sign of
`a i`. -/
theorem sum_weakGmi_two_parts_eq_weakGmiCutLhs (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ a i), (a i / Int.fract b) * x i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ a i < 0), (a i / (1 - Int.fract b)) * x i) =
      weakGmiCutLhs a b x := by
  simpa using sum_gmi_four_parts_eq_gmiCutLhs (∅ : Set n) a b x

end CutLhs
end GMIDefs

/-! ### 3. Step-by-step derivation and validity of the GMI inequality -/

section GMIDerivation

/-- For any real number `r` with strictly positive fractional part, `⌈r⌉ = ⌊r⌋ + 1`. -/
theorem ceil_eq_floor_add_one_of_fract_pos {r : ℝ} (hr : 0 < Int.fract r) :
    ⌈r⌉ = ⌊r⌋ + 1 := by
  refine Int.ceil_eq_iff.mpr ⟨?_, by push_cast; exact (Int.lt_floor_add_one r).le⟩
  have hsub : 0 < r - ⌊r⌋ := hr
  push_cast; linarith

/-- Any non-integral real number `r` (`0 < Int.fract r`) decomposes around its ceiling as
`⌈r⌉ + (Int.fract r - 1) = r`. -/
theorem ceil_add_fract_sub_one_eq {r : ℝ} (hr : 0 < Int.fract r) :
    (⌈r⌉ : ℝ) + (Int.fract r - 1) = r := by
  rw [ceil_eq_floor_add_one_of_fract_pos hr, Int.cast_add, Int.cast_one]
  linarith [Int.floor_add_fract r]

/-- Strengthening inequality in the GMI derivation: when `0 < f₀`, `f₀ < fᵢ`, and `fᵢ < 1`,
replacing the floor remainder `fᵢ` by the ceiling remainder `fᵢ - 1` strictly reduces the resulting
cut coefficient: `(1 - fᵢ) / (1 - f₀) < fᵢ / f₀`. -/
theorem gmi_strengthening_lt {f₀ fᵢ : ℝ} (hf₀ : 0 < f₀) (hlt : f₀ < fᵢ) (hfᵢ : fᵢ < 1) :
    (1 - fᵢ) / (1 - f₀) < fᵢ / f₀ := by
  rw [div_lt_div_iff₀ (by linarith) hf₀]; linarith

section RemainderDefs
variable {n : Type*}

/-- Fractional remainder coefficient in the modular GMI derivation: `Int.fract (a i)` when `i ∈ J`
and `Int.fract (a i) ≤ Int.fract b`, `Int.fract (a i) - 1` when `i ∈ J` and
`Int.fract b < Int.fract (a i)`, and `a i` when `i ∉ J`. -/
@[expose] noncomputable def gmiRemainderCoeff (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) : ℝ := by
  classical
  exact if i ∈ J then
    if Int.fract (a i) ≤ Int.fract b then Int.fract (a i) else Int.fract (a i) - 1
  else a i

lemma gmiRemainderCoeff_def (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) [Decidable (i ∈ J)] :
    gmiRemainderCoeff J a b i =
      if i ∈ J then
        if Int.fract (a i) ≤ Int.fract b then Int.fract (a i) else Int.fract (a i) - 1
      else a i := by
  unfold gmiRemainderCoeff; split_ifs <;> rfl

@[simp, grind =] lemma gmiRemainderCoeff_of_mem_of_le {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∈ J) (hle : Int.fract (a i) ≤ Int.fract b) :
    gmiRemainderCoeff J a b i = Int.fract (a i) := by
  classical rw [gmiRemainderCoeff_def]; simp [hi, hle]

@[simp, grind =] lemma gmiRemainderCoeff_of_mem_of_gt {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∈ J) (hgt : Int.fract b < Int.fract (a i)) :
    gmiRemainderCoeff J a b i = Int.fract (a i) - 1 := by
  classical rw [gmiRemainderCoeff_def]; simp [hi, not_le.mpr hgt]

@[simp, grind =] lemma gmiRemainderCoeff_of_notMem {J : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hi : i ∉ J) :
    gmiRemainderCoeff J a b i = a i := by
  classical rw [gmiRemainderCoeff_def]; simp [hi]

/-- When `0 < Int.fract b`, the coordinatewise maximum of the lower (`k ≤ -1`) and upper (`0 ≤ k`)
disjunctive branch coefficients equals `gmiCoeff J a b i`. -/
theorem max_gmiBranchCoeff_eq_gmiCoeff {J : Set n} {a : n → ℝ} {b : ℝ}
    (hb : 0 < Int.fract b) (i : n) :
    max (-gmiRemainderCoeff J a b i / (1 - Int.fract b))
      (gmiRemainderCoeff J a b i / Int.fract b) = gmiCoeff J a b i := by
  have hb1 : 0 < 1 - Int.fract b := one_sub_fract_pos b
  by_cases hi : i ∈ J
  · by_cases hle : Int.fract (a i) ≤ Int.fract b
    · rw [gmiRemainderCoeff_of_mem_of_le hi hle, gmiCoeff_of_mem_of_le hi hle]
      exact max_eq_right ((div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Int.fract_nonneg (a i))) hb1.le).trans
        (div_nonneg (Int.fract_nonneg (a i)) hb.le))
    · have hgt : Int.fract b < Int.fract (a i) := not_le.mp hle
      rw [gmiRemainderCoeff_of_mem_of_gt hi hgt, gmiCoeff_of_mem_of_gt hi hgt,
        show -(Int.fract (a i) - 1) = 1 - Int.fract (a i) by ring]
      exact max_eq_left ((div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Int.fract_lt_one (a i)).le) hb.le).trans
        (div_nonneg (sub_nonneg.mpr (Int.fract_lt_one (a i)).le) hb1.le))
  · by_cases ha : 0 ≤ a i
    · rw [gmiRemainderCoeff_of_notMem hi, gmiCoeff_of_notMem_of_nonneg hi ha]
      exact max_eq_right ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb1.le).trans
        (div_nonneg ha hb.le))
    · have ha' : a i < 0 := lt_of_not_ge ha
      rw [gmiRemainderCoeff_of_notMem hi, gmiCoeff_of_notMem_of_neg hi ha']
      exact max_eq_left ((div_nonpos_of_nonpos_of_nonneg ha'.le hb.le).trans
        (div_nonneg (neg_nonneg.mpr ha'.le) hb1.le))

end RemainderDefs

section ValidityProofs
variable {n : Type*} [Fintype n]

/-- Modular remainder decomposition in the GMI derivation: for any `x ∈ mixedIntPoints J`
satisfying `a ⬝ᵥ x = b`, the weighted remainder sum `∑ i, gmiRemainderCoeff J a b i * x i` differs
from `Int.fract b` by an integer `k : ℤ`. -/
theorem exists_int_gmi_fract_sum_eq {J : Set n} {a x : n → ℝ} {b : ℝ}
    (hxJ : x ∈ mixedIntPoints J) (heq : a ⬝ᵥ x = b) :
    ∃ k : ℤ, ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b := by
  have hterm (i : n) : ∃ m : ℤ, a i * x i - gmiRemainderCoeff J a b i * x i = (m : ℝ) := by
    by_cases hi : i ∈ J
    · obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hxJ i hi
      by_cases hle : Int.fract (a i) ≤ Int.fract b
      · have hfl : a i - Int.fract (a i) = (⌊a i⌋ : ℝ) := by linarith [Int.floor_add_fract (a i)]
        refine ⟨⌊a i⌋ * z, ?_⟩
        rw [gmiRemainderCoeff_of_mem_of_le hi hle, ← hz, Int.cast_mul, ← sub_mul, hfl]
      · have hgt : Int.fract b < Int.fract (a i) := not_le.mp hle
        have hpos : 0 < Int.fract (a i) := lt_of_le_of_lt (Int.fract_nonneg b) hgt
        have hcl : a i - (Int.fract (a i) - 1) = (⌈a i⌉ : ℝ) := by
          linarith [ceil_add_fract_sub_one_eq hpos]
        refine ⟨⌈a i⌉ * z, ?_⟩
        rw [gmiRemainderCoeff_of_mem_of_gt hi hgt, ← hz, Int.cast_mul, ← sub_mul, hcl]
    · exact ⟨0, by rw [gmiRemainderCoeff_of_notMem hi, sub_self, Int.cast_zero]⟩
  choose m hm using hterm
  refine ⟨⌊b⌋ - ∑ i, m i, ?_⟩
  have hsum : (∑ i, a i * x i) - ∑ i, gmiRemainderCoeff J a b i * x i = ((∑ i, m i : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hm i
  have hdot : ∑ i, a i * x i = (⌊b⌋ : ℝ) + Int.fract b :=
    heq.trans (Int.floor_add_fract b).symm
  rw [Int.cast_sub]; linarith

/-- First disjunctive branch (`k ≤ -1`): dividing `∑ i, gmiRemainderCoeff J a b i * x i ≤
-(1 - Int.fract b)` by `-(1 - Int.fract b)` yields
`1 ≤ (fun i ↦ -gmiRemainderCoeff J a b i / (1 - Int.fract b)) ⬝ᵥ x`. -/
theorem one_le_gmiLowerBranch_of_le_neg_one {J : Set n} {a x : n → ℝ} {b : ℝ} {k : ℤ}
    (hsum : ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b) (hk : k ≤ -1) :
    1 ≤ (fun i ↦ -gmiRemainderCoeff J a b i / (1 - Int.fract b)) ⬝ᵥ x := by
  have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  have hrew : (fun i ↦ -gmiRemainderCoeff J a b i / (1 - Int.fract b)) ⬝ᵥ x =
      (-∑ i, gmiRemainderCoeff J a b i * x i) / (1 - Int.fract b) := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, one_le_div (one_sub_fract_pos b)]; linarith

/-- Second disjunctive branch (`0 ≤ k`): when `0 < Int.fract b`, dividing
`Int.fract b ≤ ∑ i, gmiRemainderCoeff J a b i * x i` by `Int.fract b` yields
`1 ≤ (fun i ↦ gmiRemainderCoeff J a b i / Int.fract b) ⬝ᵥ x`. -/
theorem one_le_gmiUpperBranch_of_nonneg {J : Set n} {a x : n → ℝ} {b : ℝ} {k : ℤ}
    (hb : 0 < Int.fract b) (hsum : ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b)
    (hk : 0 ≤ k) :
    1 ≤ (fun i ↦ gmiRemainderCoeff J a b i / Int.fract b) ⬝ᵥ x := by
  have hk_real : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hrew : (fun i ↦ gmiRemainderCoeff J a b i / Int.fract b) ⬝ᵥ x =
      (∑ i, gmiRemainderCoeff J a b i * x i) / Int.fract b := by
    rw [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _
  rw [hrew, one_le_div hb]; linarith

/-- Nonnegative disjunctive aggregation: if `x ≥ 0` satisfies `1 ≤ u ⬝ᵥ x ∨ 1 ≤ v ⬝ᵥ x`, then `x`
satisfies `1 ≤ (fun i ↦ max (u i) (v i)) ⬝ᵥ x`. -/
theorem one_le_dotProduct_max_of_or {u v x : n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hor : 1 ≤ u ⬝ᵥ x ∨ 1 ≤ v ⬝ᵥ x) :
    1 ≤ (fun i ↦ max (u i) (v i)) ⬝ᵥ x := by
  rcases hor with hu | hv
  · exact hu.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hx i))
  · exact hv.trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_max_right _ _) (hx i))

/-- **Validity of the Gomory Mixed-Integer (GMI) inequality.** For any equality `a ⬝ᵥ x = b` with
fractional right-hand side (`0 < Int.fract b`), every nonnegative mixed-integer point `x ≥ 0` with
`x ∈ mixedIntPoints J` satisfies `1 ≤ gmiCutLhs J a b x`. -/
theorem one_le_gmiCutLhs_of_dotProduct_eq {J : Set n} {a x : n → ℝ} {b : ℝ}
    (hb : 0 < Int.fract b) (hx0 : ∀ i, 0 ≤ x i) (hxJ : x ∈ mixedIntPoints J)
    (hab : a ⬝ᵥ x = b) :
    1 ≤ gmiCutLhs J a b x := by
  obtain ⟨k, hk⟩ := exists_int_gmi_fract_sum_eq hxJ hab
  have hdisj :
      1 ≤ (fun i ↦ -gmiRemainderCoeff J a b i / (1 - Int.fract b)) ⬝ᵥ x ∨
        1 ≤ (fun i ↦ gmiRemainderCoeff J a b i / Int.fract b) ⬝ᵥ x := by
    rcases le_or_gt k (-1) with hle | hgt
    · exact Or.inl (one_le_gmiLowerBranch_of_le_neg_one hk hle)
    · exact Or.inr (one_le_gmiUpperBranch_of_nonneg hb hk (by omega))
  have hmax := one_le_dotProduct_max_of_or hx0 hdisj
  rwa [funext (max_gmiBranchCoeff_eq_gmiCoeff hb), ← gmiCutVec_def, ← gmiCutLhs_def] at hmax

/-- Any equality `a ⬝ᵥ x = rhs` valid across `{x | LinearProgramming.IsPrimalFeasible A b x}` with
`0 < Int.fract rhs` yields a valid GMI inequality `1 ≤ gmiCutLhs J a rhs x` on
`milpStdFeasibleSet A b J`. -/
theorem one_le_gmiCutLhs_of_mem_milpStdFeasibleSet {m : Type*}
    {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} {a : n → ℝ} {rhs : ℝ}
    (hvalid : ∀ x, LinearProgramming.IsPrimalFeasible A b x → a ⬝ᵥ x = rhs)
    (hrhs : 0 < Int.fract rhs) {x : n → ℝ} (hx : x ∈ milpStdFeasibleSet A b J) :
    1 ≤ gmiCutLhs J a rhs x := by
  rcases mem_milpStdFeasibleSet_iff.mp hx with ⟨hfeas, hxJ⟩
  exact one_le_gmiCutLhs_of_dotProduct_eq hrhs hfeas.nonneg hxJ (hvalid x hfeas)

end ValidityProofs
end GMIDerivation

/-! ### 4. Orthant dominance, set antitonicity, nonvanishing, and strict witnesses -/

section GMIDominance

section CoeffDominance
variable {n : Type*}

/-- Every coordinate of `gmiCoeff J a b` is nonnegative when `0 < Int.fract b`. -/
theorem gmiCoeff_nonneg {J : Set n} {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b) (i : n) :
    0 ≤ gmiCoeff J a b i := by
  have hb1 : 0 < 1 - Int.fract b := one_sub_fract_pos b
  by_cases hi : i ∈ J
  · by_cases hle : Int.fract (a i) ≤ Int.fract b
    · rw [gmiCoeff_of_mem_of_le hi hle]; exact div_nonneg (Int.fract_nonneg (a i)) hb.le
    · rw [gmiCoeff_of_mem_of_gt hi (not_le.mp hle)]
      exact div_nonneg (sub_nonneg.mpr (Int.fract_lt_one (a i)).le) hb1.le
  · by_cases ha : 0 ≤ a i
    · rw [gmiCoeff_of_notMem_of_nonneg hi ha]; exact div_nonneg ha hb.le
    · have ha' : a i < 0 := lt_of_not_ge ha
      rw [gmiCoeff_of_notMem_of_neg hi ha']; exact div_nonneg (neg_nonneg.mpr ha'.le) hb1.le

/-- Every coordinate of `weakGmiCoeff a b` is nonnegative when `0 < Int.fract b`. -/
theorem weakGmiCoeff_nonneg {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b) (i : n) :
    0 ≤ weakGmiCoeff a b i := by
  rw [← gmiCoeff_empty_eq]; exact gmiCoeff_nonneg hb i

/-- On any integer-constrained coordinate `i ∈ J`, `gmiCoeff J a b i ≤ 1` when `0 < Int.fract b`. -/
theorem gmiCoeff_le_one_of_mem {J : Set n} {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b)
    {i : n} (hi : i ∈ J) :
    gmiCoeff J a b i ≤ 1 := by
  by_cases hle : Int.fract (a i) ≤ Int.fract b
  · rw [gmiCoeff_of_mem_of_le hi hle]; exact (div_le_one hb).mpr hle
  · rw [gmiCoeff_of_mem_of_gt hi (not_le.mp hle)]
    exact (div_le_one (one_sub_fract_pos b)).mpr (by linarith)

/-- When `0 < Int.fract b`, `1 < weakGmiCoeff a b i` holds if and only if
`a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)`. -/
theorem one_lt_weakGmiCoeff_iff {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b) (i : n) :
    1 < weakGmiCoeff a b i ↔ a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b) := by
  have hb1 : 0 < 1 - Int.fract b := one_sub_fract_pos b
  by_cases ha : 0 ≤ a i
  · rw [weakGmiCoeff_of_nonneg ha, one_lt_div hb, Set.mem_Icc]
    exact ⟨fun hlt hmem ↦ not_le_of_gt hlt hmem.2,
      fun hnot ↦ lt_of_not_ge fun hle ↦ hnot ⟨by linarith, hle⟩⟩
  · have ha' : a i < 0 := lt_of_not_ge ha
    rw [weakGmiCoeff_of_neg ha', one_lt_div hb1, Set.mem_Icc]
    exact ⟨fun hlt hmem ↦ by linarith [hmem.1],
      fun hnot ↦ by by_contra hge; exact hnot ⟨by linarith, by linarith⟩⟩

/-- Strengthening dominance at a single coordinate: when `0 < Int.fract b`, `gmiCoeff J a b i` is
bounded above by `weakGmiCoeff a b i`. -/
theorem gmiCoeff_le_weakGmiCoeff {J : Set n} {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b) (i : n) :
    gmiCoeff J a b i ≤ weakGmiCoeff a b i := by
  have hb1 : 0 < 1 - Int.fract b := one_sub_fract_pos b
  by_cases hi : i ∈ J
  · by_cases ha : 0 ≤ a i
    · rw [weakGmiCoeff_of_nonneg ha]
      have hfloor_nn : (0 : ℝ) ≤ ⌊a i⌋ := by exact_mod_cast Int.floor_nonneg.mpr ha
      have hfract_le : Int.fract (a i) ≤ a i := by linarith [Int.floor_add_fract (a i)]
      by_cases hle : Int.fract (a i) ≤ Int.fract b
      · rw [gmiCoeff_of_mem_of_le hi hle]; exact div_le_div_of_nonneg_right hfract_le hb.le
      · have hgt : Int.fract b < Int.fract (a i) := not_le.mp hle
        rw [gmiCoeff_of_mem_of_gt hi hgt]
        exact (gmi_strengthening_lt hb hgt (Int.fract_lt_one (a i))).le.trans
          (div_le_div_of_nonneg_right hfract_le hb.le)
    · have ha' : a i < 0 := lt_of_not_ge ha
      rw [weakGmiCoeff_of_neg ha']
      have hfloor_neg : ⌊a i⌋ ≤ -1 := by
        by_contra hge
        have hnn : (0 : ℝ) ≤ ⌊a i⌋ := by exact_mod_cast (by omega : 0 ≤ ⌊a i⌋)
        linarith [Int.floor_le (a i)]
      have hfloor_cast : (⌊a i⌋ : ℝ) ≤ -1 := by exact_mod_cast hfloor_neg
      have hone_sub_le : 1 - Int.fract (a i) ≤ -a i := by linarith [Int.floor_add_fract (a i)]
      by_cases hle : Int.fract (a i) ≤ Int.fract b
      · exact (gmiCoeff_le_one_of_mem hb hi).trans ((one_le_div hb1).mpr (by linarith))
      · rw [gmiCoeff_of_mem_of_gt hi (not_le.mp hle)]
        exact div_le_div_of_nonneg_right hone_sub_le hb1.le
  · exact (gmiCoeff_eq_weakGmiCoeff_of_notMem hi).le

/-- Enlarging the integer-constrained set `J` decreases `gmiCoeff` coordinatewise when
`0 < Int.fract b`. -/
theorem gmiCoeff_antitone {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b)
    (hJ : J₁ ⊆ J₂) (i : n) :
    gmiCoeff J₂ a b i ≤ gmiCoeff J₁ a b i := by
  by_cases hi1 : i ∈ J₁
  · have hi2 : i ∈ J₂ := hJ hi1
    by_cases hle : Int.fract (a i) ≤ Int.fract b
    · rw [gmiCoeff_of_mem_of_le hi2 hle, gmiCoeff_of_mem_of_le hi1 hle]
    · have hgt : Int.fract b < Int.fract (a i) := not_le.mp hle
      rw [gmiCoeff_of_mem_of_gt hi2 hgt, gmiCoeff_of_mem_of_gt hi1 hgt]
  · rw [gmiCoeff_eq_weakGmiCoeff_of_notMem hi1]
    exact gmiCoeff_le_weakGmiCoeff hb i

/-- Exact characterization of strict coordinatewise strengthening on `i ∈ J₂ \ J₁`: when
`0 < Int.fract b`, `gmiCoeff J₂ a b i < gmiCoeff J₁ a b i` holds if and only if
`a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)`. -/
theorem gmiCoeff_lt_iff_notMem_Icc_of_mem_diff {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hb : 0 < Int.fract b) (hi2 : i ∈ J₂) (hi1 : i ∉ J₁) :
    gmiCoeff J₂ a b i < gmiCoeff J₁ a b i ↔
      a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b) := by
  rw [gmiCoeff_eq_weakGmiCoeff_of_notMem hi1]
  refine ⟨fun hlt hmem ↦ ?_, fun hnot ↦
    (gmiCoeff_le_one_of_mem hb hi2).trans_lt ((one_lt_weakGmiCoeff_iff hb i).mpr hnot)⟩
  rcases hmem with ⟨hlo, hhi⟩
  by_cases ha0 : 0 ≤ a i
  · have hfract : Int.fract (a i) = a i :=
      Int.fract_eq_self.mpr ⟨ha0, lt_of_le_of_lt hhi (Int.fract_lt_one b)⟩
    have hle : Int.fract (a i) ≤ Int.fract b := by rw [hfract]; exact hhi
    rw [gmiCoeff_of_mem_of_le hi2 hle, weakGmiCoeff_of_nonneg ha0, hfract] at hlt
    exact lt_irrefl _ hlt
  · have ha_neg : a i < 0 := lt_of_not_ge ha0
    have hfract : Int.fract (a i) = a i + 1 := by
      conv_lhs => rw [show a i = (a i + 1) - (1 : ℤ) by push_cast; ring]
      rw [Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rcases eq_or_lt_of_le (show Int.fract b ≤ Int.fract (a i) by linarith) with heq_f | hgt_f
    · rw [gmiCoeff_of_mem_of_le hi2 heq_f.symm.le, weakGmiCoeff_of_neg ha_neg, ← heq_f,
        div_self hb.ne'] at hlt
      have hw : -a i / (1 - Int.fract b) = 1 := by
        rw [show -a i = 1 - Int.fract b by linarith, div_self (one_sub_fract_pos b).ne']
      linarith
    · rw [gmiCoeff_of_mem_of_gt hi2 hgt_f, weakGmiCoeff_of_neg ha_neg,
        show 1 - Int.fract (a i) = -a i by linarith] at hlt
      exact lt_irrefl _ hlt

/-- Strict coordinatewise strengthening on `i ∈ J₂ \ J₁` whenever
`a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)`. -/
theorem gmiCoeff_lt_of_mem_diff {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hb : 0 < Int.fract b) (hi2 : i ∈ J₂) (hi1 : i ∉ J₁)
    (ha : a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)) :
    gmiCoeff J₂ a b i < gmiCoeff J₁ a b i :=
  (gmiCoeff_lt_iff_notMem_Icc_of_mem_diff hb hi2 hi1).mpr ha

/-- Strict coordinatewise strengthening on `i ∈ J₂ \ J₁` whenever `Int.fract b < a i` (equivalent
for `0 ≤ a i` to `a i ∉ Set.Icc 0 (Int.fract b)`). -/
theorem gmiCoeff_lt_of_mem_diff_of_gt {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {i : n}
    (hb : 0 < Int.fract b) (hi2 : i ∈ J₂) (hi1 : i ∉ J₁) (ha : Int.fract b < a i) :
    gmiCoeff J₂ a b i < gmiCoeff J₁ a b i :=
  gmiCoeff_lt_of_mem_diff hb hi2 hi1 fun hmem ↦ not_le_of_gt ha hmem.2

end CoeffDominance

section CutDominance
variable {n : Type*} [Fintype n]

/-- On the nonnegative orthant `x ≥ 0`, enlarging `J₁ ⊆ J₂` decreases `gmiCutLhs`. -/
theorem gmiCutLhs_le_of_subset {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {x : n → ℝ}
    (hb : 0 < Int.fract b) (hJ : J₁ ⊆ J₂) (hx : ∀ i, 0 ≤ x i) :
    gmiCutLhs J₂ a b x ≤ gmiCutLhs J₁ a b x :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (gmiCoeff_antitone hb hJ i) (hx i)

/-- **Orthant dominance under integer-set inclusion.** On `x ≥ 0`, if `J₁ ⊆ J₂`, every vector
satisfying `1 ≤ gmiCutLhs J₂ a b x` also satisfies `1 ≤ gmiCutLhs J₁ a b x`. -/
theorem one_le_gmiCutLhs_of_subset {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {x : n → ℝ}
    (hb : 0 < Int.fract b) (hJ : J₁ ⊆ J₂) (hx : ∀ i, 0 ≤ x i) (hcut : 1 ≤ gmiCutLhs J₂ a b x) :
    1 ≤ gmiCutLhs J₁ a b x :=
  hcut.trans (gmiCutLhs_le_of_subset hb hJ hx)

/-- On `x ≥ 0`, `gmiCutLhs J a b x ≤ weakGmiCutLhs a b x` whenever `0 < Int.fract b`. -/
theorem gmiCutLhs_le_weakGmiCutLhs {J : Set n} {a : n → ℝ} {b : ℝ} {x : n → ℝ}
    (hb : 0 < Int.fract b) (hx : ∀ i, 0 ≤ x i) :
    gmiCutLhs J a b x ≤ weakGmiCutLhs a b x := by
  rw [← gmiCutLhs_empty_eq]; exact gmiCutLhs_le_of_subset hb (Set.empty_subset J) hx

/-- **GMI dominates weak-GMI on the nonnegative orthant.** Whenever `0 < Int.fract b` and `x ≥ 0`,
`1 ≤ gmiCutLhs J a b x` implies `1 ≤ weakGmiCutLhs a b x`. -/
theorem one_le_weakGmiCutLhs_of_one_le_gmiCutLhs {J : Set n} {a : n → ℝ} {b : ℝ} {x : n → ℝ}
    (hb : 0 < Int.fract b) (hx : ∀ i, 0 ≤ x i) (hcut : 1 ≤ gmiCutLhs J a b x) :
    1 ≤ weakGmiCutLhs a b x :=
  hcut.trans (gmiCutLhs_le_weakGmiCutLhs hb hx)

/-- Strict cut-LHS inequality on `x ≥ 0` whenever `x i > 0` at `i ∈ J₂ \ J₁` with
`a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)`. -/
theorem gmiCutLhs_lt_of_subset_of_pos {J₁ J₂ : Set n} {a : n → ℝ} {b : ℝ} {x : n → ℝ} {i : n}
    (hb : 0 < Int.fract b) (hJ : J₁ ⊆ J₂) (hx : ∀ j, 0 ≤ x j) (hi2 : i ∈ J₂) (hi1 : i ∉ J₁)
    (ha : a i ∉ Set.Icc (Int.fract b - 1) (Int.fract b)) (hxi : 0 < x i) :
    gmiCutLhs J₂ a b x < gmiCutLhs J₁ a b x := by
  rw [gmiCutLhs_eq_sum, gmiCutLhs_eq_sum]
  exact Finset.sum_lt_sum
    (fun j _ ↦ mul_le_mul_of_nonneg_right (gmiCoeff_antitone hb hJ j) (hx j))
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right (gmiCoeff_lt_of_mem_diff hb hi2 hi1 ha) hxi⟩

/-- Whenever `0 < Int.fract b` and `a ⬝ᵥ x = b` admits a nonnegative mixed-integer solution
`x ∈ mixedIntPoints J`, the GMI cut normal vector `gmiCutVec J a b` is nonzero. -/
theorem gmiCutVec_ne_zero_of_exists_feasible {J : Set n} {a : n → ℝ} {b : ℝ}
    (hb : 0 < Int.fract b)
    (hfeas : ∃ x : n → ℝ, (∀ i, 0 ≤ x i) ∧ x ∈ mixedIntPoints J ∧ a ⬝ᵥ x = b) :
    gmiCutVec J a b ≠ 0 := by
  intro hzero
  obtain ⟨x, hx0, hxJ, hab⟩ := hfeas
  have h1 : 1 ≤ gmiCutLhs J a b x := one_le_gmiCutLhs_of_dotProduct_eq hb hx0 hxJ hab
  rw [gmiCutLhs_def, hzero, zero_dotProduct] at h1
  linarith

/-- Whenever `0 < Int.fract b` and `a ⬝ᵥ x = b` admits a nonnegative solution `x ≥ 0`, the
weak-GMI cut normal vector `weakGmiCutVec a b` is nonzero. -/
theorem weakGmiCutVec_ne_zero_of_exists_feasible {a : n → ℝ} {b : ℝ} (hb : 0 < Int.fract b)
    (hfeas : ∃ x : n → ℝ, (∀ i, 0 ≤ x i) ∧ a ⬝ᵥ x = b) :
    weakGmiCutVec a b ≠ 0 := by
  obtain ⟨x, hx0, hab⟩ := hfeas
  rw [← gmiCutVec_empty_eq]
  exact gmiCutVec_ne_zero_of_exists_feasible hb ⟨x, hx0, by simp, hab⟩

end CutDominance

/-! ### 5. Concrete `Fin 2 → ℝ` strict-dominance and separation witnesses -/

private lemma fract_half_eq : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
  Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

private lemma fract_three_halves_eq : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
    fract_half_eq]

private lemma fract_three_quarters_eq : Int.fract (3 / 4 : ℝ) = 3 / 4 :=
  Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

/-- **Strict dominance of GMI over weak-GMI on a feasible mixed-integer equation in `Fin 2 → ℝ`.**
For `a = ![3 / 4, 1 / 4]`, `b = 1 / 2`, and `J = {0}`, the mixed-integer feasible point
`xStar = ![0, 2] ≥ 0` satisfies `xStar ∈ mixedIntPoints {0}` and `a ⬝ᵥ xStar = 1 / 2`, the cut
normal vectors equal `gmiCutVec {0} a (1 / 2) = ![1 / 2, 1 / 2]` and
`weakGmiCutVec a (1 / 2) = ![3 / 2, 1 / 2]`, and the nonnegative point `y = ![4 / 5, 0] ≥ 0`
satisfies `1 ≤ weakGmiCutLhs a (1 / 2) y` (`= 6 / 5`) while violating
`gmiCutLhs {0} a (1 / 2) y < 1` (`= 2 / 5`). -/
theorem exists_strict_dominance_gmiCutLhs_fin_two :
    ∃ xStar y : Fin 2 → ℝ,
      (∀ i, 0 ≤ xStar i) ∧
        xStar ∈ mixedIntPoints ({0} : Set (Fin 2)) ∧
        (![(3 / 4 : ℝ), 1 / 4] ⬝ᵥ xStar = 1 / 2) ∧
        gmiCutVec ({0} : Set (Fin 2)) ![(3 / 4 : ℝ), 1 / 4] (1 / 2) = ![(1 / 2 : ℝ), 1 / 2] ∧
        weakGmiCutVec ![(3 / 4 : ℝ), 1 / 4] (1 / 2) = ![(3 / 2 : ℝ), 1 / 2] ∧
        (∀ i, 0 ≤ y i) ∧
        1 ≤ weakGmiCutLhs ![(3 / 4 : ℝ), 1 / 4] (1 / 2) y ∧
        gmiCutLhs ({0} : Set (Fin 2)) ![(3 / 4 : ℝ), 1 / 4] (1 / 2) y < 1 := by
  have hgmi :
      gmiCutVec ({0} : Set (Fin 2)) ![(3 / 4 : ℝ), 1 / 4] (1 / 2) = ![(1 / 2 : ℝ), 1 / 2] := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, gmiCutVec_apply, gmiCoeff_of_mem_of_gt (Set.mem_singleton 0)
        (by rw [Matrix.cons_val_zero, fract_three_quarters_eq, fract_half_eq]; norm_num),
        Matrix.cons_val_zero, fract_three_quarters_eq, fract_half_eq, Matrix.cons_val_zero]
      norm_num
    · rw [Fin.mk_one, gmiCutVec_apply, gmiCoeff_of_notMem_of_nonneg (by decide) (by norm_num),
        Matrix.cons_val_one, Matrix.cons_val_zero, fract_half_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      norm_num
  have hweak :
      weakGmiCutVec ![(3 / 4 : ℝ), 1 / 4] (1 / 2) = ![(3 / 2 : ℝ), 1 / 2] := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, weakGmiCutVec_apply, weakGmiCoeff_of_nonneg (by norm_num),
        Matrix.cons_val_zero, fract_half_eq, Matrix.cons_val_zero]
      norm_num
    · rw [Fin.mk_one, weakGmiCutVec_apply, weakGmiCoeff_of_nonneg (by norm_num),
        Matrix.cons_val_one, Matrix.cons_val_zero, fract_half_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      norm_num
  refine ⟨![0, 2], ![4 / 5, 0], fun i ↦ by fin_cases i <;> norm_num, ?_,
    by norm_num [dotProduct, Fin.sum_univ_two], hgmi, hweak,
    fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [mem_mixedIntPoints_iff]
    intro i hi; rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by norm_num⟩
  · rw [weakGmiCutLhs_def, hweak]; norm_num [dotProduct, Fin.sum_univ_two]
  · rw [gmiCutLhs_def, hgmi]; norm_num [dotProduct, Fin.sum_univ_two]

/-- Non-vacuous feasible separation witness on `Fin 2 → ℝ`: for `a = ![-1, 3 / 2]` and `b = 1 / 2`,
the pure-integer feasible vector `y = ![1, 1] ≥ 0` satisfies `a ⬝ᵥ y = 1 / 2` and
`1 ≤ gmiCutLhs Set.univ a b y`, while the LP-feasible fractional vector `x = ![0, 1 / 3] ≥ 0`
satisfies `a ⬝ᵥ x = 1 / 2` and is cut off by `gmiCutLhs Set.univ a b x < 1`. -/
theorem exists_feasible_gmiCut_separation_fin_two :
    ∃ y x : Fin 2 → ℝ,
      (∀ i, 0 ≤ y i) ∧ y ∈ mixedIntPoints (Set.univ : Set (Fin 2)) ∧
        (![(-1 : ℝ), 3 / 2] ⬝ᵥ y = 1 / 2) ∧
        1 ≤ gmiCutLhs (Set.univ : Set (Fin 2)) ![(-1 : ℝ), 3 / 2] (1 / 2) y ∧
        gmiCutVec (Set.univ : Set (Fin 2)) ![(-1 : ℝ), 3 / 2] (1 / 2) ≠ 0 ∧
        (∀ i, 0 ≤ x i) ∧ (![(-1 : ℝ), 3 / 2] ⬝ᵥ x = 1 / 2) ∧
        gmiCutLhs (Set.univ : Set (Fin 2)) ![(-1 : ℝ), 3 / 2] (1 / 2) x < 1 := by
  have hb_pos : 0 < Int.fract (1 / 2 : ℝ) := by rw [fract_half_eq]; norm_num
  have hy0 : ∀ i : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hyJ : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈ mixedIntPoints (Set.univ : Set (Fin 2)) := by
    rw [mem_mixedIntPoints_iff]; intro i _; fin_cases i <;> exact ⟨1, by norm_num⟩
  have hy_eq : ![(-1 : ℝ), 3 / 2] ⬝ᵥ ![(1 : ℝ), 1] = 1 / 2 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨![1, 1], ![0, 1 / 3], hy0, hyJ, hy_eq,
    one_le_gmiCutLhs_of_dotProduct_eq hb_pos hy0 hyJ hy_eq,
    gmiCutVec_ne_zero_of_exists_feasible hb_pos ⟨![1, 1], hy0, hyJ, hy_eq⟩,
    fun i ↦ by fin_cases i <;> norm_num, by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
  have h0 : gmiCoeff (Set.univ : Set (Fin 2)) ![(-1 : ℝ), 3 / 2] (1 / 2) 0 = 0 :=
    gmiCoeff_eq_zero_of_mem_of_intCast (Set.mem_univ 0) (z := -1) (by norm_num)
  have h1 : gmiCoeff (Set.univ : Set (Fin 2)) ![(-1 : ℝ), 3 / 2] (1 / 2) 1 = 1 := by
    rw [gmiCoeff_of_mem_of_le (Set.mem_univ 1)
        (by rw [Matrix.cons_val_one, Matrix.cons_val_zero, fract_three_halves_eq, fract_half_eq]),
      Matrix.cons_val_one, Matrix.cons_val_zero, fract_three_halves_eq, fract_half_eq]; norm_num
  rw [gmiCutLhs_eq_sum, Fin.sum_univ_two, h0, h1]; norm_num

end GMIDominance

end Optimization
