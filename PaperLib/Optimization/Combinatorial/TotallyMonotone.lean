module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.WithBot

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Quadrangle Inequality, Monge Matrices, and Total Monotonicity

This module develops the general order-theoretic and algebraic infrastructure for quadrangle
inequalities (Yao, 1980), Monge matrices, and totally monotone matrices for row minimization over
an arbitrary ordered commutative additive monoid `α`:

1. **Quadrangle inequality and Monge property**: `IsQuadrangle` (`w a c + w b d ≤ w a d + w b c`
   for `a ≤ b ≤ c ≤ d`), `IsMonge` (`M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁` for `r₁ ≤ r₂`,
   `c₁ ≤ c₂`), row/column potential shift invariance (`IsQuadrangle.add_potential`,
   `IsMonge.add_row_col`), and monotone pullback preservation.
2. **Total monotonicity and DP matrix padding**: `IsTotallyMonotoneMin`
   (`r₁ < r₂ → c₁ < c₂ → M r₂ c₁ ≤ M r₂ c₂ → M r₁ c₁ ≤ M r₁ c₂`), the bridge
   `IsMonge.isTotallyMonotoneMin`, and the `WithTop α` dynamic programming matrix
   `dpMatrix dp w kMin` (lower-triangular in `(j, k)` coordinates via `k ≤ j`, indexing
   upper-triangular entries `w k j`) proving `IsQuadrangle.isTotallyMonotoneMin_dpMatrix`.
3. **Leftmost row minima**: `IsLeftmostRowMin`, uniqueness (`IsLeftmostRowMin.eq`), existence on
   nonempty column lists (`exists_isLeftmostRowMin`), sublist restriction
   (`IsLeftmostRowMin.of_sublist`), and row-index monotonicity for totally monotone matrices
   (`IsTotallyMonotoneMin.leftmost_rowMin_mono`).
4. **Non-vacuity and separation witnesses**: explicit finite witnesses exhibiting a `Fin 3 × Fin 3`
   Monge/quadrangle cost matrix (`exists_isQuadrangle_matrix`) and a `Fin 2 × Fin 2` matrix
   whose leftmost row minima decrease and which therefore fails total monotonicity
   (`exists_not_isTotallyMonotoneMin`).

## Main declarations

* `Optimization.IsQuadrangle`, `Optimization.isQuadrangle_def`, `Optimization.isQuadrangle_iff`
* `Optimization.IsMonge`, `Optimization.isMonge_def`, `Optimization.isMonge_iff`,
  `Optimization.IsMonge.toIsQuadrangle`, `Optimization.IsMonge.add_row_col`
* `Optimization.IsTotallyMonotoneMin`, `Optimization.isTotallyMonotoneMin_def`,
  `Optimization.isTotallyMonotoneMin_iff`, `Optimization.IsTotallyMonotoneMin.lt_of_lt`,
  `Optimization.IsMonge.isTotallyMonotoneMin`
* `Optimization.dpMatrix`, `Optimization.dpMatrix_def`, `Optimization.dpMatrix_apply`,
  `Optimization.IsQuadrangle.isTotallyMonotoneMin_dpMatrix`
* `Optimization.IsLeftmostRowMin`, `Optimization.isLeftmostRowMin_def`,
  `Optimization.isLeftmostRowMin_iff`, `Optimization.IsLeftmostRowMin.eq`,
  `Optimization.IsLeftmostRowMin.of_sublist`,
  `Optimization.IsTotallyMonotoneMin.leftmost_rowMin_mono`, `Optimization.exists_isLeftmostRowMin`
* `Optimization.exists_isQuadrangle_matrix`, `Optimization.exists_not_isTotallyMonotoneMin`

## References

* Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, Shay Vargaftik, *Optimal and
  Near-Optimal Adaptive Vector Quantization*, arXiv:2402.03158 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Optimization

section QuadrangleAndMonge

variable {ι κ α : Type*}

/-- A bivariate cost `w : ι → ι → α` satisfies the **quadrangle inequality** (Yao, 1980) if
`w a c + w b d ≤ w a d + w b c` for all ordered quadruples `a ≤ b ≤ c ≤ d`. -/
def IsQuadrangle [LE ι] [Add α] [LE α] (w : ι → ι → α) : Prop :=
  ∀ ⦃a b c d : ι⦄, a ≤ b → b ≤ c → c ≤ d → w a c + w b d ≤ w a d + w b c

theorem isQuadrangle_def [LE ι] [Add α] [LE α] (w : ι → ι → α) :
    IsQuadrangle w = ∀ ⦃a b c d : ι⦄, a ≤ b → b ≤ c → c ≤ d → w a c + w b d ≤ w a d + w b c :=
  rfl

@[grind =]
theorem isQuadrangle_iff [LE ι] [Add α] [LE α] {w : ι → ι → α} :
    IsQuadrangle w ↔ ∀ ⦃a b c d : ι⦄, a ≤ b → b ≤ c → c ≤ d → w a c + w b d ≤ w a d + w b c :=
  Iff.rfl

/-- An `(m × n)`-matrix `M : Matrix ι κ α` is a **Monge matrix** when it satisfies
`M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁` for all `r₁ ≤ r₂` and `c₁ ≤ c₂`. -/
def IsMonge [LE ι] [LE κ] [Add α] [LE α] (M : Matrix ι κ α) : Prop :=
  ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ ≤ r₂ → c₁ ≤ c₂ → M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁

theorem isMonge_def [LE ι] [LE κ] [Add α] [LE α] (M : Matrix ι κ α) :
    IsMonge M =
      ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ ≤ r₂ → c₁ ≤ c₂ → M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁ :=
  rfl

@[grind =]
theorem isMonge_iff [LE ι] [LE κ] [Add α] [LE α] {M : Matrix ι κ α} :
    IsMonge M ↔
      ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ ≤ r₂ → c₁ ≤ c₂ → M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁ :=
  Iff.rfl

/-- Any square Monge matrix satisfies the quadrangle inequality. -/
theorem IsMonge.toIsQuadrangle [LE ι] [Add α] [LE α] {w : ι → ι → α} (hw : IsMonge w) :
    IsQuadrangle w :=
  fun _ _ _ _ hab _ hcd ↦ hw hab hcd

/-- Adding row and column potential functions preserves the quadrangle inequality. -/
theorem IsQuadrangle.add_potential [LE ι] [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {w : ι → ι → α} (hw : IsQuadrangle w) (p : ι → α) (q : ι → α) :
    IsQuadrangle (fun i j ↦ p i + w i j + q j) := by
  intro a b c d hab hbc hcd
  have h0 := hw hab hbc hcd
  have h1 := add_le_add (add_le_add (le_refl (p a + p b)) h0) (le_refl (q c + q d))
  simpa [add_assoc, add_left_comm, add_comm] using h1

/-- Shifting a Monge matrix by row potentials `r` and column potentials `col` yields a Monge
matrix. -/
theorem IsMonge.add_row_col [LE ι] [LE κ] [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {M : Matrix ι κ α} (hM : IsMonge M) (r : ι → α) (col : κ → α) :
    IsMonge (Matrix.of fun i j ↦ r i + M i j + col j) := by
  intro r₁ r₂ c₁ c₂ hr hc
  have h0 := hM hr hc
  have h1 := add_le_add (add_le_add (le_refl (r r₁ + r r₂)) h0) (le_refl (col c₁ + col c₂))
  simpa [Matrix.of_apply, add_assoc, add_left_comm, add_comm] using h1

/-- Restricting a quadrangle cost along a monotone map preserves the quadrangle inequality. -/
theorem IsQuadrangle.comp_monotone {ι' : Type*} [Preorder ι] [Preorder ι'] [Add α] [LE α]
    {w : ι → ι → α} (hw : IsQuadrangle w) {f : ι' → ι} (hf : Monotone f) :
    IsQuadrangle (fun i j ↦ w (f i) (f j)) :=
  fun _ _ _ _ hab hbc hcd ↦ hw (hf hab) (hf hbc) (hf hcd)

/-- A matrix `M : Matrix ι κ α` is **totally monotone (for leftmost row minima)** when for all
`r₁ < r₂` and `c₁ < c₂`, `M r₂ c₁ ≤ M r₂ c₂ → M r₁ c₁ ≤ M r₁ c₂` (equivalently, in a linear order,
`M r₁ c₂ < M r₁ c₁ → M r₂ c₂ < M r₂ c₁`, so leftmost row minima never move leftward as the row
index increases). -/
def IsTotallyMonotoneMin [LT ι] [LT κ] [LE α] (M : Matrix ι κ α) : Prop :=
  ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ < r₂ → c₁ < c₂ → M r₂ c₁ ≤ M r₂ c₂ → M r₁ c₁ ≤ M r₁ c₂

theorem isTotallyMonotoneMin_def [LT ι] [LT κ] [LE α] (M : Matrix ι κ α) :
    IsTotallyMonotoneMin M =
      ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ < r₂ → c₁ < c₂ → M r₂ c₁ ≤ M r₂ c₂ → M r₁ c₁ ≤ M r₁ c₂ :=
  rfl

@[grind =]
theorem isTotallyMonotoneMin_iff [LT ι] [LT κ] [LE α] {M : Matrix ι κ α} :
    IsTotallyMonotoneMin M ↔
      ∀ ⦃r₁ r₂ : ι⦄ ⦃c₁ c₂ : κ⦄, r₁ < r₂ → c₁ < c₂ → M r₂ c₁ ≤ M r₂ c₂ → M r₁ c₁ ≤ M r₁ c₂ :=
  Iff.rfl

/-- Strict contrapositive form of total monotonicity: if `r₁ < r₂`, `c₁ < c₂`, and
`M r₁ c₂ < M r₁ c₁`, then `M r₂ c₂ < M r₂ c₁`. -/
theorem IsTotallyMonotoneMin.lt_of_lt [LT ι] [LT κ] [LinearOrder α] {M : Matrix ι κ α}
    (hM : IsTotallyMonotoneMin M) {r₁ r₂ : ι} {c₁ c₂ : κ} (hr : r₁ < r₂) (hc : c₁ < c₂)
    (h1 : M r₁ c₂ < M r₁ c₁) : M r₂ c₂ < M r₂ c₁ :=
  lt_of_not_ge fun h2 ↦ (hM hr hc h2).not_gt h1

/-- Every Monge matrix over an ordered cancellative commutative additive monoid is totally
monotone for leftmost row minima. -/
theorem IsMonge.isTotallyMonotoneMin [Preorder ι] [Preorder κ] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedCancelAddMonoid α]
    {M : Matrix ι κ α} (hM : IsMonge M) : IsTotallyMonotoneMin M := by
  intro r₁ r₂ c₁ c₂ hr hc h2
  have hq : M r₁ c₁ + M r₂ c₂ ≤ M r₁ c₂ + M r₂ c₁ := hM hr.le hc.le
  have hadd : M r₁ c₁ + M r₂ c₁ ≤ M r₁ c₂ + M r₂ c₁ :=
    (add_le_add (le_refl (M r₁ c₁)) h2).trans hq
  exact le_of_add_le_add_right hadd

/-- Diagonal-shifted Monge matrices `fun i j ↦ dp i + w i j` are totally monotone. -/
theorem IsMonge.isTotallyMonotoneMin_add [Preorder ι] [Preorder κ] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedCancelAddMonoid α]
    {w : ι → κ → α} (hw : IsMonge w) (dp : ι → α) :
    IsTotallyMonotoneMin (Matrix.of fun i j ↦ dp i + w i j) := by
  have hM : IsMonge (Matrix.of fun i j ↦ dp i + w i j) := by
    simpa using IsMonge.add_row_col (M := Matrix.of w) hw dp (fun _ ↦ 0)
  exact hM.isTotallyMonotoneMin

/-- Dynamic programming transition matrix `dpMatrix dp w kMin j k` over `WithTop α`, equal to
`WithTop.some (dp k + w k j)` when `kMin ≤ k ∧ k ≤ j` (lower-triangular in `(j, k)` coordinates,
indexing upper-triangular entries `w k j`), and `⊤` otherwise. -/
def dpMatrix [LE ι] [DecidableLE ι] [Add α] (dp : ι → α) (w : ι → ι → α) (kMin : ι) :
    Matrix ι ι (WithTop α) :=
  Matrix.of fun j k ↦ if kMin ≤ k ∧ k ≤ j then WithTop.some (dp k + w k j) else ⊤

theorem dpMatrix_def [LE ι] [DecidableLE ι] [Add α]
    (dp : ι → α) (w : ι → ι → α) (kMin : ι) :
    dpMatrix dp w kMin =
      Matrix.of fun j k ↦ if kMin ≤ k ∧ k ≤ j then WithTop.some (dp k + w k j) else ⊤ :=
  rfl

@[simp]
theorem dpMatrix_apply [LE ι] [DecidableLE ι] [Add α]
    (dp : ι → α) (w : ι → ι → α) (kMin j k : ι) :
    dpMatrix dp w kMin j k =
      if kMin ≤ k ∧ k ≤ j then WithTop.some (dp k + w k j) else ⊤ :=
  rfl

theorem dpMatrix_apply_of_le [LE ι] [DecidableLE ι] [Add α]
    (dp : ι → α) (w : ι → ι → α) {kMin j k : ι} (hk : kMin ≤ k) (hkj : k ≤ j) :
    dpMatrix dp w kMin j k = WithTop.some (dp k + w k j) := by
  simp [dpMatrix_apply, hk, hkj]

theorem dpMatrix_apply_of_not [LE ι] [DecidableLE ι] [Add α]
    (dp : ι → α) (w : ι → ι → α) {kMin j k : ι} (h : ¬ (kMin ≤ k ∧ k ≤ j)) :
    dpMatrix dp w kMin j k = ⊤ := by
  simp [dpMatrix_apply, h]

/-- Whenever `w` satisfies the quadrangle inequality, the DP transition matrix
`dpMatrix dp w kMin` is totally monotone on all rows and columns. -/
theorem IsQuadrangle.isTotallyMonotoneMin_dpMatrix [LinearOrder ι] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedCancelAddMonoid α] {w : ι → ι → α} (hw : IsQuadrangle w)
    (dp : ι → α) (kMin : ι) :
    IsTotallyMonotoneMin (dpMatrix dp w kMin) := by
  intro r₁ r₂ c₁ c₂ hr hc h2
  by_cases hc₂ : kMin ≤ c₂ ∧ c₂ ≤ r₁
  · have hc₁_le_r₂ : c₁ ≤ r₂ := hc.le.trans (hc₂.2.trans hr.le)
    by_cases hk₁ : kMin ≤ c₁
    · have hc₁_le_r₁ : c₁ ≤ r₁ := hc.le.trans hc₂.2
      have hc₂_le_r₂ : c₂ ≤ r₂ := hc₂.2.trans hr.le
      rw [dpMatrix_apply_of_le dp w hk₁ hc₁_le_r₂,
        dpMatrix_apply_of_le dp w hc₂.1 hc₂_le_r₂] at h2
      rw [dpMatrix_apply_of_le dp w hk₁ hc₁_le_r₁,
        dpMatrix_apply_of_le dp w hc₂.1 hc₂.2]
      have h2' : dp c₁ + w c₁ r₂ ≤ dp c₂ + w c₂ r₂ := WithTop.coe_le_coe.mp h2
      have hq : w c₁ r₁ + w c₂ r₂ ≤ w c₁ r₂ + w c₂ r₁ := hw hc.le hc₂.2 hr.le
      have hadd : (dp c₁ + w c₁ r₁) + (dp c₂ + w c₂ r₂) ≤
          (dp c₂ + w c₂ r₁) + (dp c₂ + w c₂ r₂) := by
        calc
          (dp c₁ + w c₁ r₁) + (dp c₂ + w c₂ r₂)
              = (dp c₁ + dp c₂) + (w c₁ r₁ + w c₂ r₂) := by
                simp only [add_left_comm, add_comm]
          _ ≤ (dp c₁ + dp c₂) + (w c₁ r₂ + w c₂ r₁) := add_le_add (le_refl _) hq
          _ = (dp c₁ + w c₁ r₂) + (dp c₂ + w c₂ r₁) := by
                simp only [add_left_comm, add_comm]
          _ ≤ (dp c₂ + w c₂ r₂) + (dp c₂ + w c₂ r₁) := add_le_add h2' (le_refl _)
          _ = (dp c₂ + w c₂ r₁) + (dp c₂ + w c₂ r₂) := add_comm _ _
      exact WithTop.coe_le_coe.mpr (le_of_add_le_add_right hadd)
    · have hc₂_le_r₂ : c₂ ≤ r₂ := hc₂.2.trans hr.le
      rw [dpMatrix_apply_of_not dp w (fun h ↦ hk₁ h.1),
        dpMatrix_apply_of_le dp w hc₂.1 hc₂_le_r₂] at h2
      simp at h2
  · rw [dpMatrix_apply_of_not dp w hc₂]
    exact le_top

/-- Restricting a totally monotone matrix along strictly monotone maps preserves total
monotonicity. -/
theorem IsTotallyMonotoneMin.comp_strictMono {ι' κ' : Type*} [Preorder ι] [Preorder κ]
    [Preorder ι'] [Preorder κ'] [LE α] {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    IsTotallyMonotoneMin (Matrix.of fun i j ↦ M (f i) (g j)) :=
  fun _ _ _ _ hr hc h2 ↦ hM (hf hr) (hg hc) h2

/-- `c` is the **leftmost row minimum** of matrix `M` in row `r` over a candidate column list
`cols` if `c ∈ cols`, `M r c ≤ M r c'` for all `c' ∈ cols`, and for any `c' ∈ cols` with
`c' < c` we have `M r c < M r c'`. -/
def IsLeftmostRowMin [LT κ] [LT α] [LE α] (M : Matrix ι κ α) (r : ι) (cols : List κ) (c : κ) :
    Prop :=
  c ∈ cols ∧ (∀ c' ∈ cols, M r c ≤ M r c') ∧ (∀ c' ∈ cols, c' < c → M r c < M r c')

theorem isLeftmostRowMin_def [LT κ] [LT α] [LE α] (M : Matrix ι κ α) (r : ι) (cols : List κ)
    (c : κ) :
    IsLeftmostRowMin M r cols c =
      (c ∈ cols ∧ (∀ c' ∈ cols, M r c ≤ M r c') ∧ (∀ c' ∈ cols, c' < c → M r c < M r c')) :=
  rfl

@[grind =]
theorem isLeftmostRowMin_iff [LT κ] [LT α] [LE α] {M : Matrix ι κ α} {r : ι} {cols : List κ}
    {c : κ} :
    IsLeftmostRowMin M r cols c ↔
      c ∈ cols ∧ (∀ c' ∈ cols, M r c ≤ M r c') ∧ (∀ c' ∈ cols, c' < c → M r c < M r c') :=
  Iff.rfl

/-- Uniqueness of the leftmost row minimum on a linearly ordered column index type. -/
theorem IsLeftmostRowMin.eq [LinearOrder κ] [Preorder α] {M : Matrix ι κ α} {r : ι}
    {cols : List κ} {c₁ c₂ : κ} (h1 : IsLeftmostRowMin M r cols c₁)
    (h2 : IsLeftmostRowMin M r cols c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exact False.elim ((h2.2.2 c₁ h1.1 hlt).not_ge (h1.2.1 c₂ h2.1))
  · exact heq
  · exact False.elim ((h1.2.2 c₂ h2.1 hgt).not_ge (h2.2.1 c₁ h1.1))

/-- Leftmost row minima of a totally monotone matrix are monotone in the row index. -/
theorem IsTotallyMonotoneMin.leftmost_rowMin_mono [LT ι] [LinearOrder κ] [LinearOrder α]
    {M : Matrix ι κ α} (hM : IsTotallyMonotoneMin M) {r₁ r₂ : ι} {cols : List κ} {c₁ c₂ : κ}
    (hr : r₁ < r₂) (h1 : IsLeftmostRowMin M r₁ cols c₁) (h2 : IsLeftmostRowMin M r₂ cols c₂) :
    c₁ ≤ c₂ := by
  by_contra hnot
  have hlt : c₂ < c₁ := lt_of_not_ge hnot
  have hc₁_lt : M r₁ c₁ < M r₁ c₂ := h1.2.2 c₂ h2.1 hlt
  have h2_le : M r₂ c₂ ≤ M r₂ c₁ := h2.2.1 c₁ h1.1
  exact (hM hr hlt h2_le).not_gt hc₁_lt

/-- Leftmost row minimum on a sublist when the optimum lies in the sublist. -/
theorem IsLeftmostRowMin.of_sublist [LT κ] [LT α] [LE α] {M : Matrix ι κ α} {r : ι}
    {cols₁ cols₂ : List κ} {c : κ} (h : IsLeftmostRowMin M r cols₂ c)
    (hsub : cols₁ ⊆ cols₂) (hc : c ∈ cols₁) : IsLeftmostRowMin M r cols₁ c :=
  ⟨hc, fun c' hc' ↦ h.2.1 c' (hsub hc'), fun c' hc' hlt ↦ h.2.2 c' (hsub hc') hlt⟩

/-- Any nonempty column list admits a unique leftmost row minimum. -/
theorem exists_isLeftmostRowMin [LinearOrder κ] [LinearOrder α] (M : Matrix ι κ α) (r : ι) :
    ∀ {cols : List κ}, cols ≠ [] → ∃ c, IsLeftmostRowMin M r cols c
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, by simp [isLeftmostRowMin_iff]⟩
  | x :: y :: xs, _ => by
    obtain ⟨c, hc_mem, hc_le, hc_lt⟩ :=
      exists_isLeftmostRowMin M r (cols := y :: xs) (List.cons_ne_nil y xs)
    by_cases hxy : M r x ≤ M r c
    · by_cases hx_lt_c : x ≤ c
      · refine ⟨x, List.mem_cons_self, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact le_rfl
          · exact hxy.trans (hc_le c' hc')
        · intro c' hc' hc'_lt
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact False.elim (hc'_lt.ne rfl)
          · exact hxy.trans_lt (hc_lt c' hc' (hc'_lt.trans_le hx_lt_c))
      · have hcx : c < x := lt_of_not_ge hx_lt_c
        by_cases heq : M r x < M r c
        · refine ⟨x, List.mem_cons_self, ?_, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact le_rfl
            · exact heq.le.trans (hc_le c' hc')
          · intro c' hc' hc'_lt
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact False.elim (hc'_lt.ne rfl)
            · exact heq.trans_le (hc_le c' hc')
        · have heq' : M r c = M r x := le_antisymm (not_lt.mp heq) hxy
          refine ⟨c, List.mem_cons_of_mem x hc_mem, ?_, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact heq'.le
            · exact hc_le c' hc'
          · intro c' hc' hc'_lt
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact False.elim (hcx.not_gt hc'_lt)
            · exact hc_lt c' hc' hc'_lt
    · have hcx : M r c < M r x := lt_of_not_ge hxy
      refine ⟨c, List.mem_cons_of_mem x hc_mem, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hcx.le
        · exact hc_le c' hc'
      · intro c' hc' hc'_lt
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hcx
        · exact hc_lt c' hc' hc'_lt

end QuadrangleAndMonge

section Witnesses

/-- Concrete `3 × 3` Monge (and hence quadrangle and totally monotone) matrix witnessing
non-vacuity of `IsMonge`, `IsQuadrangle`, and `IsTotallyMonotoneMin`. -/
theorem exists_isQuadrangle_matrix :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ,
      IsMonge M ∧ IsQuadrangle M ∧ IsTotallyMonotoneMin M := by
  refine ⟨Matrix.of (fun i j : Fin 3 ↦ ((i : ℤ) - (j : ℤ)) ^ 2), ?_, ?_, ?_⟩
  · intro r₁ r₂ c₁ c₂ hr hc
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      simp_all [Matrix.of_apply]
  · intro a b c d hab hbc hcd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [Matrix.of_apply]
  · intro r₁ r₂ c₁ c₂ hr hc h2
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      simp_all [Matrix.of_apply]

/-- Sharpness witness: the `2 × 2` matrix `fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0` has
leftmost row minima moving strictly backward (`1` in row `0`, `0` in row `1`) and therefore is
not totally monotone. -/
theorem exists_not_isTotallyMonotoneMin :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      ¬ IsTotallyMonotoneMin M ∧
      IsLeftmostRowMin M 0 [0, 1] 1 ∧
      IsLeftmostRowMin M 1 [0, 1] 0 := by
  refine ⟨Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0), ?_, ?_, ?_⟩
  · intro h
    have h0 := h (r₁ := (0 : Fin 2)) (r₂ := 1) (c₁ := 0) (c₂ := 1) (by decide) (by decide)
      (by simp)
    simp at h0
  · simp [isLeftmostRowMin_iff]
  · simp [isLeftmostRowMin_iff]

end Witnesses

end Optimization
