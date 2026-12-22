module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Line-Free Matrix Polyhedra and Extreme-Point LP Attainment

Reusable finite-dimensional theory over `ℝ` for line-free matrix half-space polyhedra and
extreme-point linear programming attainment:

1. **Line-free matrix polyhedra (`namespace LinearProgramming`)**:
   - `LinearProgramming.IsLineFreeMatrix`: kernel-triviality condition `∀ w, A *ᵥ w = 0 → w = 0`,
     recession-cone lineality characterization (`isLineFreeMatrix_iff_recession`), and sufficient
     conditions via `-1` identity rows (`isLineFreeMatrix_of_nonneg_rows`,
     `isLineFreeMatrix_fromRows_neg_one`, `isLineFreeMatrix_neg_one`,
     `isLineFreeMatrix_fromRows_left`, `isLineFreeMatrix_fromRows_right`).
2. **LP extreme-point attainment (`namespace LinearProgramming`)**:
   - Existence of global maximizers and minimizers of linear objectives over bounded-objective
     nonempty half-space polyhedra (`exists_isMaxOn_halfspacePolyhedron`,
     `exists_isMinOn_halfspacePolyhedron`) via sign-unrestricted inequality LP strong duality.
   - Extreme-point attainment for bounded linear programs on nonempty line-free half-space
     polyhedra (`exists_extremePoint_isMaxOn_halfspacePolyhedron`,
     `exists_extremePoint_isMinOn_halfspacePolyhedron`,
     `nonempty_extremePoints_of_isLineFreeMatrix`),
     extreme-point `sSup`/`sInf` identities (`sSup_halfspacePolyhedron_eq_extremePoints`,
     `sInf_halfspacePolyhedron_eq_extremePoints`), and specializations to nonnegative
     inequality-form primal and dual LPs (`setOf_isIneqPrimalFeasible_eq_halfspacePolyhedron`,
     `setOf_isIneqDualFeasible_eq_halfspacePolyhedron`, `exists_extremePoint_isIneqPrimalOptimal`,
     `exists_extremePoint_isIneqDualOptimal`).
3. **Non-vacuity and sharpness witnesses**:
   - Coupled `Fin 2 → ℝ` LP extreme-point attainment witness together with a strictly suboptimal
     non-extreme interior point (`exists_coupled_lp_extremePoint_and_interior_witness_fin2`).
   - Sharpness counterexamples on `Fin 2 → ℝ` when line-freeness is dropped
     (`exists_not_isLineFreeMatrix_empty_extremePoints_fin2`) and when upper boundedness is
     dropped (`exists_not_bddAbove_no_max_fin2`).

## Main declarations

- `LinearProgramming.IsLineFreeMatrix`, `LinearProgramming.isLineFreeMatrix_def`,
  `LinearProgramming.isLineFreeMatrix_iff`, `LinearProgramming.isLineFreeMatrix_iff_recession`,
  `LinearProgramming.isLineFreeMatrix_of_nonneg_rows`,
  `LinearProgramming.isLineFreeMatrix_fromRows_neg_one`,
  `LinearProgramming.isLineFreeMatrix_neg_one`,
  `LinearProgramming.isLineFreeMatrix_fromRows_left`,
  `LinearProgramming.isLineFreeMatrix_fromRows_right`.
- `LinearProgramming.exists_isMaxOn_halfspacePolyhedron`,
  `LinearProgramming.exists_isMinOn_halfspacePolyhedron`,
  `LinearProgramming.exists_extremePoint_isMaxOn_halfspacePolyhedron`,
  `LinearProgramming.exists_extremePoint_isMinOn_halfspacePolyhedron`,
  `LinearProgramming.nonempty_extremePoints_of_isLineFreeMatrix`,
  `LinearProgramming.sSup_halfspacePolyhedron_eq_extremePoints`,
  `LinearProgramming.sInf_halfspacePolyhedron_eq_extremePoints`,
  `LinearProgramming.setOf_isIneqPrimalFeasible_eq_halfspacePolyhedron`,
  `LinearProgramming.setOf_isIneqDualFeasible_eq_halfspacePolyhedron`,
  `LinearProgramming.exists_extremePoint_isIneqPrimalOptimal`,
  `LinearProgramming.exists_extremePoint_isIneqDualOptimal`.
- `LinearProgramming.exists_coupled_lp_extremePoint_and_interior_witness_fin2`,
  `LinearProgramming.exists_not_isLineFreeMatrix_empty_extremePoints_fin2`,
  `LinearProgramming.exists_not_bddAbove_no_max_fin2`.

## References

* Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Tobias Seidel, Karl-Heinz Küfer,
  *Multicriteria Adjustable Regret Robust Optimization for Building Energy Supply Design*,
  arXiv:2407.17833 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### 1. Line-free matrix polyhedra and extreme-point LP attainment -/

section LineFreeMatrices

/-- A real matrix `A : Matrix m n ℝ` is *line-free* (or *pointed*) if its right kernel is trivial:
`A *ᵥ w = 0 → w = 0`. Equivalently, when `A.halfspacePolyhedron b` is nonempty, its lineality
space `recessionCone ∩ (-recessionCone)` is `{0}`. -/
def IsLineFreeMatrix {m n : Type*} [Fintype n] (A : Matrix m n ℝ) : Prop :=
  ∀ w : n → ℝ, A *ᵥ w = 0 → w = 0

/-- Definitional equality for `LinearProgramming.IsLineFreeMatrix`. -/
lemma isLineFreeMatrix_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    IsLineFreeMatrix A = (∀ w : n → ℝ, A *ᵥ w = 0 → w = 0) :=
  rfl

/-- Unfolding characterization for `LinearProgramming.IsLineFreeMatrix`. -/
@[simp, grind =]
lemma isLineFreeMatrix_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} :
    IsLineFreeMatrix A ↔ ∀ w : n → ℝ, A *ᵥ w = 0 → w = 0 :=
  .rfl

/-- For a nonempty half-space polyhedron `P = A.halfspacePolyhedron b`, `A` is line-free if and
only if the lineality space `Set.recessionCone ℝ P ∩ (-Set.recessionCone ℝ P)` is `{0}`. -/
theorem isLineFreeMatrix_iff_recession {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (A.halfspacePolyhedron b).Nonempty) :
    IsLineFreeMatrix A ↔
      ∀ w : n → ℝ, w ∈ Set.recessionCone ℝ (A.halfspacePolyhedron b) →
        -w ∈ Set.recessionCone ℝ (A.halfspacePolyhedron b) → w = 0 := by
  have hrec : ∀ v : n → ℝ,
      v ∈ Set.recessionCone ℝ (A.halfspacePolyhedron b) ↔ A *ᵥ v ≤ 0 := fun v ↦ by
    rw [← SetLike.mem_coe, Matrix.recessionCone_halfspacePolyhedron hne,
      Matrix.mem_halfspacePolyhedron_iff]
  simp only [isLineFreeMatrix_iff, hrec, Matrix.mulVec_neg, neg_nonpos]
  exact ⟨fun h w hw1 hw2 ↦ h w (le_antisymm hw1 hw2), fun h w hw ↦ h w hw.le hw.ge⟩

/-- Any matrix containing `-1` identity rows (one row equal to `(-1 : Matrix n n ℝ) j` for each
column `j : n`) is line-free. -/
theorem isLineFreeMatrix_of_nonneg_rows {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hrows : ∀ j : n, ∃ i : m, A i = (-1 : Matrix n n ℝ) j) :
    IsLineFreeMatrix A := by
  intro w hw
  ext j
  obtain ⟨i, hi⟩ := hrows j
  have h0 : (A *ᵥ w) i = 0 := congrFun hw i
  have h1 : (A *ᵥ w) i = -w j := by
    change A i ⬝ᵥ w = -w j
    rw [hi]
    change ((-1 : Matrix n n ℝ) *ᵥ w) j = -w j
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  rw [Pi.zero_apply]
  linarith

/-- The negated identity matrix `-1 : Matrix n n ℝ` is line-free. -/
theorem isLineFreeMatrix_neg_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsLineFreeMatrix (-1 : Matrix n n ℝ) :=
  isLineFreeMatrix_of_nonneg_rows fun j ↦ ⟨j, rfl⟩

/-- Stacking a negated identity block `Matrix.fromRows B (-1)` yields a line-free matrix. -/
theorem isLineFreeMatrix_fromRows_neg_one {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    IsLineFreeMatrix (Matrix.fromRows B (-1 : Matrix n n ℝ)) :=
  isLineFreeMatrix_of_nonneg_rows fun j ↦ ⟨Sum.inr j, rfl⟩

/-- Row-stacking preserves line-freeness when the top block is line-free. -/
theorem isLineFreeMatrix_fromRows_left {m₁ m₂ n : Type*} [Fintype n]
    {A₁ : Matrix m₁ n ℝ} (A₂ : Matrix m₂ n ℝ) (h₁ : IsLineFreeMatrix A₁) :
    IsLineFreeMatrix (Matrix.fromRows A₁ A₂) := by
  intro w hw
  rw [Matrix.fromRows_mulVec] at hw
  exact h₁ w (funext fun i ↦ congrFun hw (Sum.inl i))

/-- Row-stacking preserves line-freeness when the bottom block is line-free. -/
theorem isLineFreeMatrix_fromRows_right {m₁ m₂ n : Type*} [Fintype n]
    (A₁ : Matrix m₁ n ℝ) {A₂ : Matrix m₂ n ℝ} (h₂ : IsLineFreeMatrix A₂) :
    IsLineFreeMatrix (Matrix.fromRows A₁ A₂) := by
  intro w hw
  rw [Matrix.fromRows_mulVec] at hw
  exact h₂ w (funext fun i ↦ congrFun hw (Sum.inr i))

end LineFreeMatrices

section HalfspaceLPAttainment

private lemma isUnrestrictedIneqPrimalFeasible_neg_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsUnrestrictedIneqPrimalFeasible (-A) (-b) x ↔ x ∈ A.halfspacePolyhedron b := by
  simp [isUnrestrictedIneqPrimalFeasible_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
    Matrix.neg_mulVec]

/-- Every nonempty real half-space polyhedron `A.halfspacePolyhedron b` on which `c ⬝ᵥ ·` is
bounded above attains its global maximum at some point `xStar ∈ A.halfspacePolyhedron b`. -/
theorem exists_isMaxOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ xStar ∈ A.halfspacePolyhedron b,
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hfeas : ∃ x, IsUnrestrictedIneqPrimalFeasible (-A) (-b) x :=
    ⟨x₀, isUnrestrictedIneqPrimalFeasible_neg_iff.mpr hx₀⟩
  have hbddBelow :
      BddBelow (((-c) ⬝ᵥ ·) '' {x | IsUnrestrictedIneqPrimalFeasible (-A) (-b) x}) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxMem : x ∈ A.halfspacePolyhedron b := isUnrestrictedIneqPrimalFeasible_neg_iff.mp hx
    have hle : c ⬝ᵥ x ≤ M := hM ⟨x, hxMem, rfl⟩
    dsimp only
    rw [neg_dotProduct]
    linarith
  obtain ⟨xStar, _, hxOpt, _, _⟩ :=
    exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hfeas hbddBelow
  refine ⟨xStar, isUnrestrictedIneqPrimalFeasible_neg_iff.mp hxOpt.1, fun x hx ↦ ?_⟩
  have hle : (-c) ⬝ᵥ xStar ≤ (-c) ⬝ᵥ x :=
    hxOpt.2 x (isUnrestrictedIneqPrimalFeasible_neg_iff.mpr hx)
  rw [neg_dotProduct, neg_dotProduct] at hle
  exact neg_le_neg_iff.mp hle

/-- Every nonempty real half-space polyhedron `A.halfspacePolyhedron b` on which `c ⬝ᵥ ·` is
bounded below attains its global minimum at some point `xStar ∈ A.halfspacePolyhedron b`. -/
theorem exists_isMinOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ xStar ∈ A.halfspacePolyhedron b,
      IsMinOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  obtain ⟨M, hM⟩ := hbdd
  have hbddAbove : BddAbove (((-c) ⬝ᵥ ·) '' A.halfspacePolyhedron b) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle : M ≤ c ⬝ᵥ x := hM ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_dotProduct]
    linarith
  obtain ⟨xStar, hxMem, hxMax⟩ := exists_isMaxOn_halfspacePolyhedron hne hbddAbove
  refine ⟨xStar, hxMem, fun x hx ↦ ?_⟩
  have hle : (-c) ⬝ᵥ x ≤ (-c) ⬝ᵥ xStar := hxMax hx
  rw [neg_dotProduct, neg_dotProduct] at hle
  exact neg_le_neg_iff.mp hle

/-- **Extreme-point LP attainment (maximization)**: over a nonempty line-free half-space
polyhedron `P = A.halfspacePolyhedron b` with `[Finite m] [Fintype n]`, any linear objective
`c ⬝ᵥ ·` bounded above on `P` attains its global maximum at an extreme point of `P`. -/
theorem exists_extremePoint_isMaxOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hline : IsLineFreeMatrix A)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  classical
  let _ := Fintype.ofFinite m
  let P : Set (n → ℝ) := A.halfspacePolyhedron b
  let M : Set (n → ℝ) := {x ∈ P | IsMaxOn (c ⬝ᵥ ·) P x}
  obtain ⟨x₀, hx₀P, hx₀Max⟩ := exists_isMaxOn_halfspacePolyhedron hne hbdd
  have hMNe : M.Nonempty := ⟨x₀, hx₀P, hx₀Max⟩
  let act : (n → ℝ) → Finset m := fun x ↦ Finset.univ.filter fun i : m ↦ (A *ᵥ x) i = b i
  let cardSet : Set ℕ := (fun x ↦ (act x).card) '' M
  have hCardFin : cardSet.Finite := by
    refine (Finset.range (Fintype.card m + 1)).finite_toSet.subset ?_
    rintro _ ⟨x, _, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_filter_le _ _
  have hCardNe : hCardFin.toFinset.Nonempty :=
    ⟨(act x₀).card, hCardFin.mem_toFinset.mpr ⟨x₀, ⟨hx₀P, hx₀Max⟩, rfl⟩⟩
  obtain ⟨_, hMemFin, hMaxCard⟩ := Finset.exists_max_image hCardFin.toFinset id hCardNe
  rw [Set.Finite.mem_toFinset] at hMemFin
  obtain ⟨xStar, ⟨hxStarP, hxStarMax⟩, rfl⟩ := hMemFin
  refine ⟨xStar, Matrix.mem_extremePoints_halfspacePolyhedron_iff.mpr ⟨hxStarP, fun w hwAct ↦ ?_⟩,
    hxStarMax⟩
  by_contra hwNe
  have hMulNe : A *ᵥ w ≠ 0 := fun hZero ↦ hwNe (hline w hZero)
  have hEx : ∃ i₀ : m, (A *ᵥ w) i₀ ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hMulNe (funext hAll)
  obtain ⟨i₀, hi₀⟩ := hEx
  have hDir : ∃ u : n → ℝ,
      (∀ i : m, (A *ᵥ xStar) i = b i → (A *ᵥ u) i = 0) ∧ ∃ i₁ : m, 0 < (A *ᵥ u) i₁ := by
    rcases lt_or_gt_of_ne hi₀ with hNeg | hPos
    · refine ⟨-w, fun i hi ↦ ?_, i₀, ?_⟩
      · rw [Matrix.mulVec_neg, Pi.neg_apply, hwAct i hi, neg_zero]
      · rw [Matrix.mulVec_neg, Pi.neg_apply]
        exact neg_pos.mpr hNeg
    · exact ⟨w, hwAct, i₀, hPos⟩
  obtain ⟨u, huAct, i₁, hi₁⟩ := hDir
  have hcu : c ⬝ᵥ u = 0 := by
    let R : ℝ := ∑ i : m, |(A *ᵥ u) i| / (b i - (A *ᵥ xStar) i)
    have hTermNonneg (i : m) : 0 ≤ |(A *ᵥ u) i| / (b i - (A *ᵥ xStar) i) :=
      div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hxStarP i))
    have hRNonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hTermNonneg i
    let δ : ℝ := (1 + R)⁻¹
    have hδPos : 0 < δ := inv_pos.mpr (by linarith)
    have hStepMem (s : ℝ) (hs : |s| ≤ δ) : xStar + s • u ∈ P := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne ((A *ᵥ xStar) i) (b i) with hEq | hNe
      · rw [hEq, huAct i hEq, mul_zero, add_zero]
      · have hGap : 0 < b i - (A *ᵥ xStar) i := sub_pos.mpr (lt_of_le_of_ne (hxStarP i) hNe)
        have hSingle : |(A *ᵥ u) i| / (b i - (A *ᵥ xStar) i) ≤ R :=
          Finset.single_le_sum (fun j _ ↦ hTermNonneg j) (Finset.mem_univ i)
        have hAbsLe : |(A *ᵥ u) i| ≤ R * (b i - (A *ᵥ xStar) i) :=
          (div_le_iff₀ hGap).mp hSingle
        have hMulLe : δ * |(A *ᵥ u) i| ≤ b i - (A *ᵥ xStar) i := by
          rw [inv_mul_le_iff₀ (by linarith)]
          nlinarith
        have hProdLe : s * (A *ᵥ u) i ≤ b i - (A *ᵥ xStar) i := by
          calc
            s * (A *ᵥ u) i ≤ |s * (A *ᵥ u) i| := le_abs_self _
            _ = |s| * |(A *ᵥ u) i| := abs_mul _ _
            _ ≤ δ * |(A *ᵥ u) i| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
            _ ≤ b i - (A *ᵥ xStar) i := hMulLe
        linarith
    have hPlus : c ⬝ᵥ (xStar + δ • u) ≤ c ⬝ᵥ xStar :=
      hxStarMax (hStepMem δ (abs_of_pos hδPos).le)
    have hMinus : c ⬝ᵥ (xStar + (-δ) • u) ≤ c ⬝ᵥ xStar :=
      hxStarMax (hStepMem (-δ) (by simp [abs_of_pos hδPos]))
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hPlus hMinus
    nlinarith
  let posSet : Finset m := Finset.univ.filter fun i : m ↦ 0 < (A *ᵥ u) i
  have hPosNe : posSet.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  let ratio : m → ℝ := fun i ↦ (b i - (A *ᵥ xStar) i) / (A *ᵥ u) i
  obtain ⟨iStar, hiStarMem, hiStarMin⟩ := Finset.exists_min_image posSet ratio hPosNe
  have hiStarPos : 0 < (A *ᵥ u) iStar := (Finset.mem_filter.mp hiStarMem).2
  have hiStarNe : (A *ᵥ xStar) iStar ≠ b iStar := fun hEq ↦
    hiStarPos.ne' (huAct iStar hEq)
  have hiStarGap : 0 < b iStar - (A *ᵥ xStar) iStar :=
    sub_pos.mpr (lt_of_le_of_ne (hxStarP iStar) hiStarNe)
  let tStar : ℝ := ratio iStar
  have htStarPos : 0 < tStar := div_pos hiStarGap hiStarPos
  let xNew : n → ℝ := xStar + tStar • u
  have hxNewP : xNew ∈ P := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiPos : 0 < (A *ᵥ u) i
    · have hiMem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiPos⟩
      have htLe : tStar ≤ (b i - (A *ᵥ xStar) i) / (A *ᵥ u) i := hiStarMin i hiMem
      have hProd : tStar * (A *ᵥ u) i ≤ b i - (A *ᵥ xStar) i := (le_div_iff₀ hiPos).mp htLe
      linarith
    · have hiLe : (A *ᵥ u) i ≤ 0 := not_lt.mp hiPos
      have hProd : tStar * (A *ᵥ u) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htStarPos.le hiLe
      linarith [hxStarP i]
  have hxNewMax : IsMaxOn (c ⬝ᵥ ·) P xNew := by
    intro y hy
    change c ⬝ᵥ y ≤ c ⬝ᵥ xNew
    have hVal : c ⬝ᵥ xNew = c ⬝ᵥ xStar := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcu, mul_zero, add_zero]
    rw [hVal]
    exact hxStarMax hy
  have hSub : act xStar ⊆ act xNew := by
    intro i hi
    have hiEq : (A *ᵥ xStar) i = b i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hiEq, huAct i hiEq, mul_zero, add_zero]
  have hiStarNotMem : iStar ∉ act xStar := fun hi ↦
    hiStarNe (Finset.mem_filter.mp hi).2
  have hiStarMemNew : iStar ∈ act xNew := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [tStar, ratio]
    rw [div_mul_cancel₀ _ hiStarPos.ne']
    ring
  have hCardLt : (act xStar).card < (act xNew).card :=
    Finset.card_lt_card ⟨hSub, fun hSup ↦ hiStarNotMem (hSup hiStarMemNew)⟩
  have hCardLe : (act xNew).card ≤ (act xStar).card :=
    hMaxCard _ (hCardFin.mem_toFinset.mpr ⟨xNew, ⟨hxNewP, hxNewMax⟩, rfl⟩)
  omega

/-- Every nonempty line-free half-space polyhedron in `n → ℝ` (`[Finite m] [Fintype n]`) has at
least one extreme point. -/
theorem nonempty_extremePoints_of_isLineFreeMatrix {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hline : IsLineFreeMatrix A) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Nonempty := by
  have hbdd : BddAbove (((0 : n → ℝ) ⬝ᵥ ·) '' A.halfspacePolyhedron b) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; simp⟩
  obtain ⟨xStar, hxStar, _⟩ := exists_extremePoint_isMaxOn_halfspacePolyhedron hne hline hbdd
  exact ⟨xStar, hxStar⟩

/-- **Extreme-point LP attainment (minimization)**: over a nonempty line-free half-space
polyhedron `P = A.halfspacePolyhedron b` with `[Finite m] [Fintype n]`, any linear objective
`c ⬝ᵥ ·` bounded below on `P` attains its global minimum at an extreme point of `P`. -/
theorem exists_extremePoint_isMinOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hline : IsLineFreeMatrix A)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      IsMinOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  obtain ⟨M, hM⟩ := hbdd
  have hbddAbove : BddAbove (((-c) ⬝ᵥ ·) '' A.halfspacePolyhedron b) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_dotProduct]
    linarith [hM ⟨x, hx, rfl⟩]
  obtain ⟨xStar, hxExt, hxMax⟩ :=
    exists_extremePoint_isMaxOn_halfspacePolyhedron hne hline hbddAbove
  refine ⟨xStar, hxExt, fun x hx ↦ ?_⟩
  have hle : (-c) ⬝ᵥ x ≤ (-c) ⬝ᵥ xStar := hxMax hx
  rw [neg_dotProduct, neg_dotProduct] at hle
  exact neg_le_neg_iff.mp hle

/-- For a nonempty line-free half-space polyhedron `P = A.halfspacePolyhedron b` with bounded-above
linear objective `c ⬝ᵥ ·`, the supremum of `c ⬝ᵥ ·` over `P` equals its supremum over
`Set.extremePoints ℝ P`. -/
theorem sSup_halfspacePolyhedron_eq_extremePoints {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hline : IsLineFreeMatrix A)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    sSup ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) =
      sSup ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) := by
  obtain ⟨xStar, hxExt, hxMax⟩ := exists_extremePoint_isMaxOn_halfspacePolyhedron hne hline hbdd
  have hGreatP : IsGreatest ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, extremePoints_subset hxExt, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hxMax hx⟩
  have hGreatExt :
      IsGreatest ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, hxExt, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hxMax (extremePoints_subset hx)⟩
  rw [hGreatP.csSup_eq, hGreatExt.csSup_eq]

/-- For a nonempty line-free half-space polyhedron `P = A.halfspacePolyhedron b` with bounded-below
linear objective `c ⬝ᵥ ·`, the infimum of `c ⬝ᵥ ·` over `P` equals its infimum over
`Set.extremePoints ℝ P`. -/
theorem sInf_halfspacePolyhedron_eq_extremePoints {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hline : IsLineFreeMatrix A)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    sInf ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) =
      sInf ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) := by
  obtain ⟨xStar, hxExt, hxMin⟩ := exists_extremePoint_isMinOn_halfspacePolyhedron hne hline hbdd
  have hLeastP : IsLeast ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, extremePoints_subset hxExt, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hxMin hx⟩
  have hLeastExt :
      IsLeast ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) (c ⬝ᵥ xStar) :=
    ⟨⟨xStar, hxExt, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact hxMin (extremePoints_subset hx)⟩
  rw [hLeastP.csInf_eq, hLeastExt.csInf_eq]

/-- Identification of the inequality-form primal feasible set `{x ≥ 0 | B *ᵥ x ≥ d}` with the
half-space polyhedron of `Matrix.fromRows (-B) (-1)` and `Sum.elim (-d) 0`. -/
theorem setOf_isIneqPrimalFeasible_eq_halfspacePolyhedron {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (d : m → ℝ) :
    {x : n → ℝ | IsIneqPrimalFeasible B d x} =
      (Matrix.fromRows (-B) (-1 : Matrix n n ℝ)).halfspacePolyhedron (Sum.elim (-d) 0) := by
  ext x
  rw [Set.mem_ofPred_eq, isIneqPrimalFeasible_iff, Matrix.mem_halfspacePolyhedron_iff,
    Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  refine ⟨fun ⟨h1, h2⟩ r ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rcases r with i | j
    · simpa using neg_le_neg (h1 i)
    · simpa using neg_le_neg (h2 j)
  · have hi := h (Sum.inl i)
    simpa using hi
  · have hj := h (Sum.inr j)
    simpa using hj

/-- Identification of the inequality-form dual feasible set `{y ≥ 0 | Cᵀ *ᵥ y ≤ a}` with the
half-space polyhedron of `Matrix.fromRows Cᵀ (-1)` and `Sum.elim a 0`. -/
theorem setOf_isIneqDualFeasible_eq_halfspacePolyhedron {m n : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m n ℝ) (a : n → ℝ) :
    {y : m → ℝ | IsIneqDualFeasible C a y} =
      (Matrix.fromRows Cᵀ (-1 : Matrix m m ℝ)).halfspacePolyhedron (Sum.elim a 0) := by
  ext y
  rw [Set.mem_ofPred_eq, isIneqDualFeasible_iff, Matrix.mem_halfspacePolyhedron_iff,
    Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  refine ⟨fun ⟨h1, h2⟩ r ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases r with j | i
    · simpa using h1 j
    · simpa using neg_le_neg (h2 i)
  · exact h (Sum.inl j)
  · have hi := h (Sum.inr i)
    simpa using hi

/-- **Inequality-form primal extreme-point LP attainment**: if `{x ≥ 0 | B *ᵥ x ≥ d}` is nonempty
and `c ⬝ᵥ ·` is bounded below on it, then some extreme point of `{x ≥ 0 | B *ᵥ x ≥ d}` is
inequality-form primal optimal (`IsIneqPrimalOptimal B d c xStar`). -/
theorem exists_extremePoint_isIneqPrimalOptimal {m n : Type*} [Finite m] [Fintype n]
    {B : Matrix m n ℝ} {d : m → ℝ} {c : n → ℝ}
    (hfeas : ∃ x, IsIneqPrimalFeasible B d x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsIneqPrimalFeasible B d x})) :
    ∃ xStar ∈ Set.extremePoints ℝ {x : n → ℝ | IsIneqPrimalFeasible B d x},
      IsIneqPrimalOptimal B d c xStar := by
  classical
  have hSet := setOf_isIneqPrimalFeasible_eq_halfspacePolyhedron B d
  have hne : ((Matrix.fromRows (-B) (-1 : Matrix n n ℝ)).halfspacePolyhedron
      (Sum.elim (-d) 0)).Nonempty := by
    rw [← hSet]
    exact hfeas
  have hbdd' : BddBelow ((c ⬝ᵥ ·) ''
      (Matrix.fromRows (-B) (-1 : Matrix n n ℝ)).halfspacePolyhedron (Sum.elim (-d) 0)) := by
    rw [← hSet]
    exact hbdd
  obtain ⟨xStar, hxExt, hxMin⟩ := exists_extremePoint_isMinOn_halfspacePolyhedron
    hne (isLineFreeMatrix_fromRows_neg_one (-B)) hbdd'
  have hxExt' : xStar ∈ Set.extremePoints ℝ {x : n → ℝ | IsIneqPrimalFeasible B d x} := by
    rw [hSet]
    exact hxExt
  refine ⟨xStar, hxExt', ?_, fun x' hx' ↦ ?_⟩
  · have hxMem := extremePoints_subset hxExt
    rw [← hSet] at hxMem
    exact hxMem
  · have hx'Mem : x' ∈
        (Matrix.fromRows (-B) (-1 : Matrix n n ℝ)).halfspacePolyhedron (Sum.elim (-d) 0) := by
      rw [← hSet]
      exact hx'
    exact hxMin hx'Mem

/-- **Inequality-form dual extreme-point LP attainment**: if `{y ≥ 0 | Cᵀ *ᵥ y ≤ a}` is nonempty
and `b ⬝ᵥ ·` is bounded above on it, then some extreme point of `{y ≥ 0 | Cᵀ *ᵥ y ≤ a}` is
inequality-form dual optimal (`IsIneqDualOptimal C b a yStar`). -/
theorem exists_extremePoint_isIneqDualOptimal {m n : Type*} [Fintype m] [Finite n]
    {C : Matrix m n ℝ} {b : m → ℝ} {a : n → ℝ}
    (hfeas : ∃ y, IsIneqDualFeasible C a y)
    (hbdd : BddAbove ((b ⬝ᵥ ·) '' {y : m → ℝ | IsIneqDualFeasible C a y})) :
    ∃ yStar ∈ Set.extremePoints ℝ {y : m → ℝ | IsIneqDualFeasible C a y},
      IsIneqDualOptimal C b a yStar := by
  classical
  have hSet := setOf_isIneqDualFeasible_eq_halfspacePolyhedron C a
  have hne : ((Matrix.fromRows Cᵀ (-1 : Matrix m m ℝ)).halfspacePolyhedron
      (Sum.elim a 0)).Nonempty := by
    rw [← hSet]
    exact hfeas
  have hbdd' : BddAbove ((b ⬝ᵥ ·) ''
      (Matrix.fromRows Cᵀ (-1 : Matrix m m ℝ)).halfspacePolyhedron (Sum.elim a 0)) := by
    rw [← hSet]
    exact hbdd
  obtain ⟨yStar, hyExt, hyMax⟩ := exists_extremePoint_isMaxOn_halfspacePolyhedron
    hne (isLineFreeMatrix_fromRows_neg_one Cᵀ) hbdd'
  have hyExt' : yStar ∈ Set.extremePoints ℝ {y : m → ℝ | IsIneqDualFeasible C a y} := by
    rw [hSet]
    exact hyExt
  refine ⟨yStar, hyExt', ?_, fun y' hy' ↦ ?_⟩
  · have hyMem := extremePoints_subset hyExt
    rw [← hSet] at hyMem
    exact hyMem
  · have hy'Mem : y' ∈
        (Matrix.fromRows Cᵀ (-1 : Matrix m m ℝ)).halfspacePolyhedron (Sum.elim a 0) := by
      rw [← hSet]
      exact hy'
    exact hyMax hy'Mem

end HalfspaceLPAttainment

/-! ### 2. Non-vacuity and sharpness witnesses for LP vertex attainment -/

section Witnesses

private lemma fin2_ext_eq_zero {w : Fin 2 → ℝ} (h0 : w 0 = 0) (h1 : w 1 = 0) : w = 0 := by
  ext j; fin_cases j <;> simp [h0, h1]

/-- Coupled `Fin 2 → ℝ` LP extreme-point attainment witness together with a strictly suboptimal
non-extreme interior point on the coupled triangle
`{x : Fin 2 → ℝ | x 0 + x 1 ≤ 3 ∧ -x 0 + x 1 ≤ 1 ∧ -x 1 ≤ 0}`. -/
theorem exists_coupled_lp_extremePoint_and_interior_witness_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (c xStar xInt : Fin 2 → ℝ),
      IsLineFreeMatrix A ∧
      xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b) ∧
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar ∧
      xInt ∈ A.halfspacePolyhedron b ∧
      xInt ∉ Set.extremePoints ℝ (A.halfspacePolyhedron b) ∧
      c ⬝ᵥ xInt < c ⬝ᵥ xStar := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1], ![0, -1]]
  let b : Fin 3 → ℝ := ![3, 1, 0]
  let c : Fin 2 → ℝ := ![2, 3]
  let xStar : Fin 2 → ℝ := ![1, 2]
  let xInt : Fin 2 → ℝ := ![1, 1]
  have hMul (z : Fin 2 → ℝ) : A *ᵥ z = ![z 0 + z 1, -z 0 + z 1, -z 1] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hline : IsLineFreeMatrix A := fun w hw ↦ by
    rw [hMul w] at hw
    have h1 : -w 0 + w 1 = 0 := congrFun hw 1
    have h2 : -w 1 = 0 := congrFun hw 2
    exact fin2_ext_eq_zero (by linarith) (by linarith)
  have hxStarMem : xStar ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul xStar]
    intro i; fin_cases i <;> norm_num [xStar, b]
  have hxStarExt : xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b) := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨hxStarMem, fun w hw ↦ ?_⟩
    have h0 : (A *ᵥ w) 0 = 0 := hw 0 (by rw [hMul xStar]; norm_num [xStar, b])
    have h1 : (A *ᵥ w) 1 = 0 := hw 1 (by rw [hMul xStar]; norm_num [xStar, b])
    rw [hMul w] at h0 h1; simp at h0 h1
    exact fin2_ext_eq_zero (by linarith) (by linarith)
  have hxStarMax : IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
    intro x hx; rw [Matrix.mem_halfspacePolyhedron_iff, hMul x] at hx
    have h0 : x 0 + x 1 ≤ 3 := by simpa [b] using hx 0
    have h1 : -x 0 + x 1 ≤ 1 := by simpa [b] using hx 1
    change c ⬝ᵥ x ≤ c ⬝ᵥ xStar; simp [c, xStar, dotProduct, Fin.sum_univ_two]; linarith
  have hxIntMem : xInt ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul xInt]
    intro i; fin_cases i <;> norm_num [xInt, b]
  have hxIntNotExt : xInt ∉ Set.extremePoints ℝ (A.halfspacePolyhedron b) := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]; rintro ⟨_, hw⟩
    have h0 := congrFun (hw ![1, 0] fun i hi ↦ by
      rw [hMul xInt] at hi; fin_cases i <;> norm_num [xInt, b] at hi) 0
    norm_num at h0
  exact ⟨A, b, c, xStar, xInt, hline, hxStarExt, hxStarMax, hxIntMem, hxIntNotExt,
    by simp [c, xInt, xStar, dotProduct, Fin.sum_univ_two]⟩

/-- Sharpness counterexample on `Fin 2 → ℝ` when `IsLineFreeMatrix A` is dropped: for the
half-plane `{x : Fin 2 → ℝ | x 0 ≤ 1}` with `c = ![1, 0]`, the polyhedron is nonempty and `c ⬝ᵥ ·`
is bounded above, yet `Set.extremePoints ℝ P = ∅` and no extreme point attains the maximum. -/
theorem exists_not_isLineFreeMatrix_empty_extremePoints_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ),
      (A.halfspacePolyhedron b).Nonempty ∧
      ¬ IsLineFreeMatrix A ∧
      BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) ∧
      Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ ∧
      ¬ ∃ xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
        IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let b : Fin 1 → ℝ := ![1]
  let c : Fin 2 → ℝ := ![1, 0]
  have hMul (z : Fin 2 → ℝ) : A *ᵥ z = ![z 0] := by
    ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (A.halfspacePolyhedron b).Nonempty := ⟨![0, 0], by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul]; intro i; fin_cases i; norm_num [b]⟩
  have hNotLine : ¬ IsLineFreeMatrix A := fun hLine ↦ by
    have h1 := congrFun (hLine ![0, 1] (by rw [hMul ![0, 1]]; ext i; fin_cases i; rfl)) 1
    norm_num at h1
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) := ⟨1, by
    rintro _ ⟨x, hx, rfl⟩; rw [Matrix.mem_halfspacePolyhedron_iff, hMul x] at hx
    have h0 : x 0 ≤ 1 := by simpa [b] using hx 0
    change c ⬝ᵥ x ≤ 1; simp [c, dotProduct, Fin.sum_univ_two]; linarith⟩
  have hEmpty : Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hx
    have h1 := congrFun (hx.2 ![0, 1] fun i _ ↦ by fin_cases i; rw [hMul ![0, 1]]; rfl) 1
    norm_num at h1
  refine ⟨A, b, c, hne, hNotLine, hbdd, hEmpty, ?_⟩
  rw [hEmpty]; rintro ⟨x, hx, _⟩; exact Set.notMem_empty x hx

/-- Sharpness counterexample on `Fin 2 → ℝ` when `BddAbove` is dropped: on the nonnegative orthant
`{x : Fin 2 → ℝ | ∀ j, 0 ≤ x j}` with `c = ![1, 1]`, the polyhedron is nonempty and line-free, yet
`c ⬝ᵥ ·` is unbounded above and attains no maximum. -/
theorem exists_not_bddAbove_no_max_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : Fin 2 → ℝ),
      A.halfspacePolyhedron b = {x : Fin 2 → ℝ | ∀ j, 0 ≤ x j} ∧
      (A.halfspacePolyhedron b).Nonempty ∧
      IsLineFreeMatrix A ∧
      ¬ BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) ∧
      ¬ ∃ xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
        IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let b : Fin 2 → ℝ := 0
  let c : Fin 2 → ℝ := ![1, 1]
  have hSet : A.halfspacePolyhedron b = {x : Fin 2 → ℝ | ∀ j, 0 ≤ x j} := by
    ext x; simp [A, b, Matrix.mem_halfspacePolyhedron_iff, Matrix.neg_mulVec, Pi.le_def]
  have hne : (A.halfspacePolyhedron b).Nonempty := hSet ▸ ⟨0, fun _ ↦ le_rfl⟩
  have hLine : IsLineFreeMatrix A := isLineFreeMatrix_neg_one
  have hNotBdd : ¬ BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) := by
    rintro ⟨M, hM⟩
    let x : Fin 2 → ℝ := ![max M 0 + 1, 0]
    have hxMem : x ∈ A.halfspacePolyhedron b := hSet ▸ fun j ↦ by
      fin_cases j
      · exact le_trans (le_max_right M 0) (by simp [x])
      · simp [x]
    have hLe : c ⬝ᵥ x ≤ M := hM ⟨x, hxMem, rfl⟩
    have hVal : c ⬝ᵥ x = max M 0 + 1 := by simp [c, x, dotProduct, Fin.sum_univ_two]
    linarith [le_max_left M 0]
  have hNoMax : ¬ ∃ xStar ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) xStar := by
    rintro ⟨xStar, hxExt, hxMax⟩
    have hxMem : xStar ∈ A.halfspacePolyhedron b := extremePoints_subset hxExt
    rw [hSet] at hxMem
    let xNext : Fin 2 → ℝ := ![xStar 0 + 1, xStar 1]
    have hxNextMem : xNext ∈ A.halfspacePolyhedron b := hSet ▸ fun j ↦ by
      fin_cases j
      · simp [xNext]; linarith [hxMem 0]
      · simpa [xNext] using hxMem 1
    have hLe : c ⬝ᵥ xNext ≤ c ⬝ᵥ xStar := hxMax hxNextMem
    simp [c, xNext, dotProduct, Fin.sum_univ_two] at hLe
    linarith
  exact ⟨A, b, c, hSet, hne, hLine, hNotBdd, hNoMax⟩

end Witnesses

end LinearProgramming
