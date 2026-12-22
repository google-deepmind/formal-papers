module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix
public import TauCeti.Combinatorics.Network.AugmentingPath

import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Bipartite Flow Network for `{0, 1}`-Matrices with Prescribed Line Sums

Canonical four-layer bipartite capacity network for `{0, 1}`-matrices with prescribed row sums
`r : Fin m → ℕ` and column sums `c : Fin n → ℕ`, built directly on `TauCeti.Flow` over `ℤ`. We
establish the bijection between realizing `{0, 1}`-matrices and integral flows of value `∑ i, r i`,
the maximum-flow characterization via `TauCeti.Flow.exists_isMaximum`, and the Gale–Ryser min-cut
realizability criteria via `TauCeti.Flow.exists_val_eq_arrowSum`.

## Main declarations

* Carriers & excess: `Matrix.BipartiteFlowVertex`, `Matrix.bipartiteFlowVertexEquiv`,
  `Matrix.card_bipartiteFlowVertex`, `Matrix.sum_bipartiteFlowVertex`, `Matrix.BipartiteFlowArrow`,
  `Matrix.excessAt_bipartiteFlow_source`, `Matrix.excessAt_bipartiteFlow_row`,
  `Matrix.excessAt_bipartiteFlow_col`, `Matrix.excessAt_bipartiteFlow_sink`.
* Capacities & cuts: `Matrix.bipartiteFlowCap`, `Matrix.bipartiteFlowCap_nonneg`,
  `Matrix.bipartiteFlowCut`, `Matrix.arrowSum_bipartiteFlowCap_cut`,
  `Matrix.bipartiteFlow_val_le_sum_rows`, `Matrix.bipartiteFlow_val_le_sum_cols`.
* Correspondence & characterizations: `Matrix.matrixToBipartiteFlow`,
  `Matrix.val_matrixToBipartiteFlow`, `Matrix.isMaximum_matrixToBipartiteFlow`,
  `Matrix.bipartiteFlowToMatrix`, `Matrix.isZeroOneValued_bipartiteFlowToMatrix`,
  `Matrix.bipartiteFlowEquivZeroOneMatrix`, `Matrix.exists_isMaximum_bipartiteFlow`,
  `Matrix.exists_isZeroOneValued_iff_exists_bipartiteFlow`,
  `Matrix.exists_isZeroOneValued_iff_forall_isMaximum_val_eq`,
  `Matrix.exists_isZeroOneValued_iff_forall_cut`,
  `Matrix.exists_isZeroOneValued_iff_forall_sum_le_sum_min`.
* Witnesses: `Matrix.exists_nontrivial_bipartiteFlow_and_matrix`,
  `Matrix.not_exists_isZeroOneValued_fin_two_obstruction`.
-/

@[expose] public section

namespace Matrix

open Finset

/-! ### 1. Vertices and arrows of the bipartite flow network -/

/-- The vertex type of the canonical four-layer bipartite capacity network for `m × n`
`{0, 1}`-matrices: a source, `m` row vertices, `n` column vertices, and a sink. -/
inductive BipartiteFlowVertex (m n : ℕ) : Type
  /-- The source vertex supplying each row's prescribed sum. -/
  | source
  /-- The vertex corresponding to row `i : Fin m`. -/
  | row (i : Fin m)
  /-- The vertex corresponding to column `j : Fin n`. -/
  | col (j : Fin n)
  /-- The sink vertex collecting each column's prescribed sum. -/
  | sink
  deriving DecidableEq

/-- Canonical equivalence `BipartiteFlowVertex m n ≃ Unit ⊕ Fin m ⊕ Fin n ⊕ Unit`. -/
def bipartiteFlowVertexEquiv (m n : ℕ) :
    BipartiteFlowVertex m n ≃ Unit ⊕ Fin m ⊕ Fin n ⊕ Unit where
  toFun
    | .source => .inl () | .row i => .inr (.inl i)
    | .col j => .inr (.inr (.inl j)) | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source | .inr (.inl i) => .row i
    | .inr (.inr (.inl j)) => .col j | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | j | ⟨⟩ <;> rfl

@[simp, grind =] lemma bipartiteFlowVertexEquiv_source (m n : ℕ) :
    bipartiteFlowVertexEquiv m n .source = .inl () := rfl

@[simp, grind =] lemma bipartiteFlowVertexEquiv_row {m n : ℕ} (i : Fin m) :
    bipartiteFlowVertexEquiv m n (.row i) = .inr (.inl i) := rfl

@[simp, grind =] lemma bipartiteFlowVertexEquiv_col {m n : ℕ} (j : Fin n) :
    bipartiteFlowVertexEquiv m n (.col j) = .inr (.inr (.inl j)) := rfl

@[simp, grind =] lemma bipartiteFlowVertexEquiv_sink (m n : ℕ) :
    bipartiteFlowVertexEquiv m n .sink = .inr (.inr (.inr ())) := rfl

/-- `BipartiteFlowVertex m n` is finite via `Matrix.bipartiteFlowVertexEquiv`. -/
instance instFintypeBipartiteFlowVertex (m n : ℕ) : Fintype (BipartiteFlowVertex m n) :=
  Fintype.ofEquiv _ (bipartiteFlowVertexEquiv m n).symm

/-- The bipartite flow network has `m + n + 2` vertices. -/
theorem card_bipartiteFlowVertex (m n : ℕ) :
    Fintype.card (BipartiteFlowVertex m n) = m + n + 2 := by
  rw [Fintype.card_congr (bipartiteFlowVertexEquiv m n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- A sum over `BipartiteFlowVertex m n` splits into source, row, column, and sink terms. -/
theorem sum_bipartiteFlowVertex {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BipartiteFlowVertex m n → M) : ∑ v : BipartiteFlowVertex m n, f v =
      f .source + (∑ i : Fin m, f (.row i)) + (∑ j : Fin n, f (.col j)) + f .sink := by
  rw [← (bipartiteFlowVertexEquiv m n).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]; rfl

/-- Directed arrow family of the bipartite flow network: a single arrow `source → row i`,
`row i → col j`, and `col j → sink`, and no other arrows. -/
def BipartiteFlowArrow (m n : ℕ) : BipartiteFlowVertex m n → BipartiteFlowVertex m n → Type
  | .source, .row _ | .row _, .col _ | .col _, .sink => PUnit
  | _, _ => PEmpty

/-- Every arrow type of `Matrix.BipartiteFlowArrow` is finite. -/
instance instFintypeBipartiteFlowArrow (m n : ℕ) :
    ∀ u v : BipartiteFlowVertex m n, Fintype (BipartiteFlowArrow m n u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (Fintype PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (Fintype PEmpty)

/-- Every arrow type of `Matrix.BipartiteFlowArrow` has decidable equality. -/
instance instDecidableEqBipartiteFlowArrow (m n : ℕ) :
    ∀ u v : BipartiteFlowVertex m n, DecidableEq (BipartiteFlowArrow m n u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (DecidableEq PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (DecidableEq PEmpty)

section ArrowSums
variable {m n : ℕ} {M : Type*} [AddCommMonoid M]
local notation "Arr" => BipartiteFlowArrow m n
@[simp] private lemma sum_arrow_src_row (i : Fin m) (g : Arr .source (.row i) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp] private lemma sum_arrow_row_col (i : Fin m) (j : Fin n) (g : Arr (.row i) (.col j) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp] private lemma sum_arrow_col_sink (j : Fin n) (g : Arr (.col j) .sink → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

@[simp] private lemma sum_arrow_to_src (u : BipartiteFlowVertex m n) (g : Arr u .source → M) :
    ∑ e, g e = 0 := by cases u <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_from_sink (v : BipartiteFlowVertex m n) (g : Arr .sink v → M) :
    ∑ e, g e = 0 := by cases v <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_src_col (j : Fin n) (g : Arr .source (.col j) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_src_sink (g : Arr .source .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_row_row (i i' : Fin m) (g : Arr (.row i) (.row i') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_row_sink (i : Fin m) (g : Arr (.row i) .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_col_row (j : Fin n) (i : Fin m) (g : Arr (.col j) (.row i) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

@[simp] private lemma sum_arrow_col_col (j j' : Fin n) (g : Arr (.col j) (.col j') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
end ArrowSums

/-! ### 2. Excess calculus on the bipartite arrow family -/

section Excess
variable {m n : ℕ} {K : Type*} [AddCommGroup K]
/-- The excess of an assignment at `source` is minus the total value leaving `source`. -/
theorem excessAt_bipartiteFlow_source (f : TauCeti.Assignment (BipartiteFlowArrow m n) K) :
    TauCeti.excessAt f .source = -∑ i : Fin m, f (x := .source) (y := .row i) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteFlowVertex]

/-- The excess of an assignment at `row i` is incoming value from `source` minus row outflow. -/
theorem excessAt_bipartiteFlow_row (f : TauCeti.Assignment (BipartiteFlowArrow m n) K)
    (i : Fin m) : TauCeti.excessAt f (.row i) = f (x := .source) (y := .row i) PUnit.unit -
      ∑ j : Fin n, f (x := .row i) (y := .col j) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteFlowVertex]

/-- The excess of an assignment at `col j` is column inflow minus outgoing value to `sink`. -/
theorem excessAt_bipartiteFlow_col (f : TauCeti.Assignment (BipartiteFlowArrow m n) K)
    (j : Fin n) : TauCeti.excessAt f (.col j) =
      (∑ i : Fin m, f (x := .row i) (y := .col j) PUnit.unit) -
        f (x := .col j) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteFlowVertex]

/-- The excess of an assignment at `sink` is the total value entering `sink`. -/
theorem excessAt_bipartiteFlow_sink (f : TauCeti.Assignment (BipartiteFlowArrow m n) K) :
    TauCeti.excessAt f .sink = ∑ j : Fin n, f (x := .col j) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_bipartiteFlowVertex]
end Excess

/-! ### 3. Capacities and cut bounds -/

section CapacitiesAndCuts
variable {m n : ℕ}
/-- The integral capacity assignment for row sums `r : Fin m → ℕ` and column sums `c : Fin n → ℕ`:
capacity `r i` on `source → row i`, `1` on `row i → col j`, and `c j` on `col j → sink`. -/
def bipartiteFlowCap (r : Fin m → ℕ) (c : Fin n → ℕ) :
    TauCeti.Assignment (BipartiteFlowArrow m n) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .source, .row i, _ => (r i : ℤ) | .row _, .col _, _ => 1 | .col j, .sink, _ => (c j : ℤ)

@[simp, grind =] lemma bipartiteFlowCap_source_row (r : Fin m → ℕ) (c : Fin n → ℕ) (i : Fin m) :
    bipartiteFlowCap r c (x := .source) (y := .row i) PUnit.unit = (r i : ℤ) := rfl

@[simp, grind =] lemma bipartiteFlowCap_row_col (r : Fin m → ℕ) (c : Fin n → ℕ)
    (i : Fin m) (j : Fin n) :
    bipartiteFlowCap r c (x := .row i) (y := .col j) PUnit.unit = 1 := rfl

@[simp, grind =] lemma bipartiteFlowCap_col_sink (r : Fin m → ℕ) (c : Fin n → ℕ) (j : Fin n) :
    bipartiteFlowCap r c (x := .col j) (y := .sink) PUnit.unit = (c j : ℤ) := rfl

/-- The bipartite capacity assignment is pointwise nonnegative. -/
theorem bipartiteFlowCap_nonneg (r : Fin m → ℕ) (c : Fin n → ℕ) : 0 ≤ bipartiteFlowCap r c := by
  intro u v e; change 0 ≤ bipartiteFlowCap r c e; cases u <;> cases v <;> cases e <;> simp

/-- The `source`–`sink` cut containing `source`, the rows in `I`, and the columns outside `J`. -/
def bipartiteFlowCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Finset (BipartiteFlowVertex m n) :=
  insert .source ((I.image BipartiteFlowVertex.row) ∪ (Jᶜ.image BipartiteFlowVertex.col))

lemma bipartiteFlowCut_def (I : Finset (Fin m)) (J : Finset (Fin n)) : bipartiteFlowCut I J =
    insert .source ((I.image BipartiteFlowVertex.row) ∪ (Jᶜ.image BipartiteFlowVertex.col)) := rfl

@[simp] lemma source_mem_bipartiteFlowCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    BipartiteFlowVertex.source ∈ bipartiteFlowCut I J := by simp [bipartiteFlowCut]

@[simp] lemma sink_notMem_bipartiteFlowCut (I : Finset (Fin m)) (J : Finset (Fin n)) :
    BipartiteFlowVertex.sink ∉ bipartiteFlowCut I J := by simp [bipartiteFlowCut]

@[simp, grind =] lemma row_mem_bipartiteFlowCut (I : Finset (Fin m)) (J : Finset (Fin n))
    (i : Fin m) : BipartiteFlowVertex.row i ∈ bipartiteFlowCut I J ↔ i ∈ I := by
  simp [bipartiteFlowCut]

@[simp, grind =] lemma col_mem_bipartiteFlowCut (I : Finset (Fin m)) (J : Finset (Fin n))
    (j : Fin n) : BipartiteFlowVertex.col j ∈ bipartiteFlowCut I J ↔ j ∉ J := by
  simp [bipartiteFlowCut]

/-- Every vertex set containing `source` and excluding `sink` is `bipartiteFlowCut I J` for the
included rows `I` and excluded columns `J`. -/
theorem eq_bipartiteFlowCut {S : Finset (BipartiteFlowVertex m n)}
    (hs : BipartiteFlowVertex.source ∈ S) (ht : BipartiteFlowVertex.sink ∉ S) :
    S = bipartiteFlowCut (univ.filter fun i : Fin m ↦ BipartiteFlowVertex.row i ∈ S)
      (univ.filter fun j : Fin n ↦ BipartiteFlowVertex.col j ∉ S) := by
  ext v; cases v <;> simp [hs, ht]

private lemma sum_ite_notMem_eq_sum_compl {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (w : α → ℤ) : (∑ a : α, if a ∈ s then 0 else w a) = ∑ a ∈ sᶜ, w a := by
  have hite (a : α) : (if a ∈ s then 0 else w a) = if a ∈ sᶜ then w a else 0 := by
    by_cases ha : a ∈ s <;> simp [ha]
  simp_rw [hite, sum_ite_mem, univ_inter]

/-- The capacity leaving `bipartiteFlowCut I J` equals
`(∑ i ∈ Iᶜ, r i) + |I| * |J| + (∑ j ∈ Jᶜ, c j)`. -/
theorem arrowSum_bipartiteFlowCap_cut (r : Fin m → ℕ) (c : Fin n → ℕ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    TauCeti.arrowSum (bipartiteFlowCap r c) (bipartiteFlowCut I J) (bipartiteFlowCut I J)ᶜ =
      (∑ i ∈ Iᶜ, (r i : ℤ)) + (I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (c j : ℤ) := by
  have hmid : (∑ i : Fin m, (#{j : Fin n | i ∈ I ∧ j ∈ J} : ℤ)) = (I.card * J.card : ℤ) := by
    have hinner (i : Fin m) : (#{j : Fin n | i ∈ I ∧ j ∈ J} : ℤ) =
        if i ∈ I then (J.card : ℤ) else 0 := by by_cases hi : i ∈ I <;> simp [hi]
    simp_rw [hinner, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp [sum_bipartiteFlowVertex, sum_ite_notMem_eq_sum_compl, hmid]

/-- Weak duality across the source cut `{source}`: every flow has value at most `∑ i, r i`. -/
theorem bipartiteFlow_val_le_sum_rows {r : Fin m → ℕ} {c : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) : f.val ≤ ∑ i : Fin m, (r i : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteFlowCut (∅ : Finset (Fin m)) univ)
    (source_mem_bipartiteFlowCut _ _) (sink_notMem_bipartiteFlowCut _ _)
  rw [arrowSum_bipartiteFlowCap_cut] at hcut; simpa using hcut

/-- Weak duality across the sink cut `{sink}ᶜ`: every flow has value at most `∑ j, c j`. -/
theorem bipartiteFlow_val_le_sum_cols {r : Fin m → ℕ} {c : Fin n → ℕ}
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) : f.val ≤ ∑ j : Fin n, (c j : ℤ) := by
  have hcut := f.val_le_arrowSum (S := bipartiteFlowCut univ (∅ : Finset (Fin n)))
    (source_mem_bipartiteFlowCut _ _) (sink_notMem_bipartiteFlowCut _ _)
  rw [arrowSum_bipartiteFlowCap_cut] at hcut; simpa using hcut
end CapacitiesAndCuts

/-! ### 4. Correspondence between `{0, 1}`-matrices and saturating flows -/

section Correspondence
variable {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
/-- Construct the canonical saturating `TauCeti.Flow` from a `{0, 1}`-valued matrix `A` with row
sums `r` and column sums `c`. -/
def matrixToBipartiteFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : A.IsZeroOneValued)
    (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) :
    TauCeti.Flow (bipartiteFlowCap r c) .source .sink where
  toFun := fun ⦃u v⦄ e ↦ match u, v, e with
    | .source, .row i, _ => (r i : ℤ) | .row i, .col j, _ => (A i j : ℤ)
    | .col j, .sink, _ => (c j : ℤ)
  mem_Icc := ⟨fun u v e ↦ by cases u <;> cases v <;> cases e <;> exact Int.natCast_nonneg _,
    fun u v e ↦ by
      cases u <;> cases v <;> cases e
      · exact le_rfl
      · rename_i i j; dsimp only; rcases hA i j with h0 | h1 <;> [simp [h0]; simp [h1]]
      · exact le_rfl⟩
  conserve v hvs hvt := by
    cases v with
    | source => exact (hvs rfl).elim | sink => exact (hvt rfl).elim
    | row i =>
      rw [excessAt_bipartiteFlow_row]; dsimp only
      exact sub_eq_zero.mpr (by exact_mod_cast (hr i).symm)
    | col j =>
      rw [excessAt_bipartiteFlow_col]; dsimp only
      exact sub_eq_zero.mpr (by exact_mod_cast hc j)
  excessAt_sink_nonneg := by
    rw [excessAt_bipartiteFlow_sink]; exact sum_nonneg fun j _ ↦ Int.natCast_nonneg (c j)

@[simp, grind =] lemma matrixToBipartiteFlow_toFun_source_row (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : A.IsZeroOneValued) (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) (i : Fin m) :
    (matrixToBipartiteFlow A hA hr hc).toFun (x := .source) (y := .row i) .unit = (r i : ℤ) := rfl

@[simp, grind =] lemma matrixToBipartiteFlow_toFun_row_col (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : A.IsZeroOneValued) (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j)
    (i : Fin m) (j : Fin n) :
    (matrixToBipartiteFlow A hA hr hc).toFun (x := .row i) (y := .col j) .unit = (A i j : ℤ) := rfl

@[simp, grind =] lemma matrixToBipartiteFlow_toFun_col_sink (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : A.IsZeroOneValued) (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) (j : Fin n) :
    (matrixToBipartiteFlow A hA hr hc).toFun (x := .col j) (y := .sink) .unit = (c j : ℤ) := rfl

/-- The flow induced by a realizing `{0, 1}`-matrix saturates the total row sum `∑ i, r i`. -/
@[simp] theorem val_matrixToBipartiteFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : A.IsZeroOneValued)
    (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) :
    (matrixToBipartiteFlow A hA hr hc).val = ∑ i : Fin m, (r i : ℤ) := by
  have hsrc := (matrixToBipartiteFlow A hA hr hc).excessAt_source
  rw [excessAt_bipartiteFlow_source] at hsrc; simpa using neg_inj.mp hsrc.symm

/-- The flow induced by a realizing `{0, 1}`-matrix is a maximum flow. -/
theorem isMaximum_matrixToBipartiteFlow (A : Matrix (Fin m) (Fin n) ℕ) (hA : A.IsZeroOneValued)
    (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) :
    (matrixToBipartiteFlow A hA hr hc).IsMaximum :=
  TauCeti.Flow.isMaximum_iff.mpr fun g ↦
    (bipartiteFlow_val_le_sum_rows g).trans_eq (val_matrixToBipartiteFlow A hA hr hc).symm

/-- Extract the `m × n` natural-number matrix from an integral flow via `row i → col j` values. -/
def bipartiteFlowToMatrix (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) :
    Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat

lemma bipartiteFlowToMatrix_def (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) :
    bipartiteFlowToMatrix f =
      Matrix.of fun i j ↦ (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

@[simp, grind =] lemma bipartiteFlowToMatrix_apply
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) (i : Fin m) (j : Fin n) :
    bipartiteFlowToMatrix f i j = (f.toFun (x := .row i) (y := .col j) PUnit.unit).toNat := rfl

/-- Casting `bipartiteFlowToMatrix f i j` to `ℤ` recovers `f.toFun (.row i → .col j)`. -/
theorem intCast_bipartiteFlowToMatrix
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) (i : Fin m) (j : Fin n) :
    (bipartiteFlowToMatrix f i j : ℤ) = f.toFun (x := .row i) (y := .col j) PUnit.unit :=
  Int.toNat_of_nonneg (f.nonneg (x := .row i) (y := .col j) PUnit.unit)

/-- Every integral flow in the bipartite capacity network induces a `{0, 1}`-valued matrix. -/
theorem isZeroOneValued_bipartiteFlowToMatrix
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) :
    (bipartiteFlowToMatrix f).IsZeroOneValued := fun i j ↦ by
  have hlo := f.nonneg (x := .row i) (y := .col j) PUnit.unit
  have hhi : f.toFun (x := .row i) (y := .col j) PUnit.unit ≤ 1 :=
    f.le_upper (x := .row i) (y := .col j) PUnit.unit
  have hcast := intCast_bipartiteFlowToMatrix f i j; omega

/-- The value of a bipartite flow equals the total flow leaving `source`. -/
theorem bipartiteFlow_val_eq_sum_source_row
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) :
    f.val = ∑ i : Fin m, f.toFun (x := .source) (y := .row i) PUnit.unit := by
  have hsrc := f.excessAt_source; rw [excessAt_bipartiteFlow_source] at hsrc
  exact neg_inj.mp hsrc.symm

/-- The value of a bipartite flow equals the total flow entering `sink`. -/
theorem bipartiteFlow_val_eq_sum_col_sink
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) :
    f.val = ∑ j : Fin n, f.toFun (x := .col j) (y := .sink) PUnit.unit := by
  rw [TauCeti.BoundedFlow.val_def, excessAt_bipartiteFlow_sink]

/-- Flow conservation at `row i`: flow from `source` equals the row sum of bipartite edge flows. -/
theorem bipartiteFlow_toFun_source_row_eq_sum
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit =
      ∑ j : Fin n, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.row i) (by simp) (by simp)
  rw [excessAt_bipartiteFlow_row] at h; exact sub_eq_zero.mp h

/-- Flow conservation at `col j`: flow to `sink` equals the column sum of bipartite edge flows. -/
theorem bipartiteFlow_toFun_col_sink_eq_sum
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit =
      ∑ i : Fin m, f.toFun (x := .row i) (y := .col j) PUnit.unit := by
  have h := f.conserve (.col j) (by simp) (by simp)
  rw [excessAt_bipartiteFlow_col] at h; exact (sub_eq_zero.mp h).symm

/-- A flow of value `∑ i, r i` saturates every `source → row i` edge. -/
theorem bipartiteFlow_toFun_source_row_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink)
    (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (i : Fin m) :
    f.toFun (x := .source) (y := .row i) PUnit.unit = (r i : ℤ) :=
  (sum_eq_sum_iff_of_le (s := univ) fun i' _ ↦
    f.le_upper (x := .source) (y := .row i') PUnit.unit).mp
    ((bipartiteFlow_val_eq_sum_source_row f).symm.trans hval) i (mem_univ i)

/-- When `∑ i, r i = ∑ j, c j`, a flow of value `∑ i, r i` saturates every `col j → sink` edge. -/
theorem bipartiteFlow_toFun_col_sink_eq_of_val_eq
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (j : Fin n) :
    f.toFun (x := .col j) (y := .sink) PUnit.unit = (c j : ℤ) := by
  have hrc : (∑ i : Fin m, (r i : ℤ)) = ∑ j' : Fin n, (c j' : ℤ) := by exact_mod_cast hsum
  exact (sum_eq_sum_iff_of_le (s := univ) fun j' _ ↦
    f.le_upper (x := .col j') (y := .sink) PUnit.unit).mp
    ((bipartiteFlow_val_eq_sum_col_sink f).symm.trans (hval.trans hrc)) j (mem_univ j)

/-- A flow of value `∑ i, r i` induces a matrix whose `i`-th row sum equals `r i`. -/
theorem sum_bipartiteFlowToMatrix_row_of_val_eq
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink)
    (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (i : Fin m) :
    ∑ j : Fin n, bipartiteFlowToMatrix f i j = r i := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun j _ ↦ intCast_bipartiteFlowToMatrix f i j,
    ← bipartiteFlow_toFun_source_row_eq_sum, bipartiteFlow_toFun_source_row_eq_of_val_eq f hval]

/-- When `∑ i, r i = ∑ j, c j`, a flow of value `∑ i, r i` induces a matrix whose `j`-th column
sum equals `c j`. -/
theorem sum_bipartiteFlowToMatrix_col_of_val_eq
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) (j : Fin n) :
    ∑ i : Fin m, bipartiteFlowToMatrix f i j = c j := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, sum_congr rfl fun i _ ↦ intCast_bipartiteFlowToMatrix f i j,
    ← bipartiteFlow_toFun_col_sink_eq_sum, bipartiteFlow_toFun_col_sink_eq_of_val_eq f hsum hval]

/-- Round-trip identity: extracting a matrix from `matrixToBipartiteFlow` recovers the matrix. -/
@[simp] theorem bipartiteFlowToMatrix_matrixToBipartiteFlow (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : A.IsZeroOneValued) (hr : ∀ i, ∑ j, A i j = r i) (hc : ∀ j, ∑ i, A i j = c j) :
    bipartiteFlowToMatrix (matrixToBipartiteFlow A hA hr hc) = A := by ext i j; simp

/-- Round-trip identity: reconstructing a flow from `bipartiteFlowToMatrix` recovers any
saturating flow when `∑ i, r i = ∑ j, c j`. -/
theorem matrixToBipartiteFlow_bipartiteFlowToMatrix
    (f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink)
    (hsum : ∑ i, r i = ∑ j, c j) (hval : f.val = ∑ i : Fin m, (r i : ℤ)) :
    matrixToBipartiteFlow (bipartiteFlowToMatrix f) (isZeroOneValued_bipartiteFlowToMatrix f)
      (sum_bipartiteFlowToMatrix_row_of_val_eq f hval)
      (sum_bipartiteFlowToMatrix_col_of_val_eq f hsum hval) = f := by
  ext u v e; cases u <;> cases v <;> cases e
  · exact (bipartiteFlow_toFun_source_row_eq_of_val_eq f hval _).symm
  · exact intCast_bipartiteFlowToMatrix f _ _
  · exact (bipartiteFlow_toFun_col_sink_eq_of_val_eq f hsum hval _).symm

/-- Canonical bijection between saturating integral flows in the bipartite capacity network and
`{0, 1}`-valued matrices with prescribed row sums `r` and column sums `c`, assuming
`∑ i, r i = ∑ j, c j`. -/
def bipartiteFlowEquivZeroOneMatrix (hsum : ∑ i, r i = ∑ j, c j) :
    {f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink // f.val = ∑ i, (r i : ℤ)} ≃
      {A : Matrix (Fin m) (Fin n) ℕ //
        A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)} where
  toFun f := ⟨bipartiteFlowToMatrix f.val, isZeroOneValued_bipartiteFlowToMatrix f.val,
    sum_bipartiteFlowToMatrix_row_of_val_eq f.val f.property,
    sum_bipartiteFlowToMatrix_col_of_val_eq f.val hsum f.property⟩
  invFun A := ⟨matrixToBipartiteFlow A.val A.property.1 A.property.2.1 A.property.2.2,
    val_matrixToBipartiteFlow A.val A.property.1 A.property.2.1 A.property.2.2⟩
  left_inv f := Subtype.ext (matrixToBipartiteFlow_bipartiteFlowToMatrix f.val hsum f.property)
  right_inv A := Subtype.ext
      (bipartiteFlowToMatrix_matrixToBipartiteFlow A.val A.property.1 A.property.2.1 A.property.2.2)

@[simp, grind =] lemma bipartiteFlowEquivZeroOneMatrix_apply_coe (hsum : ∑ i, r i = ∑ j, c j)
    (f : {f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink // f.val = ∑ i, (r i : ℤ)}) :
    (bipartiteFlowEquivZeroOneMatrix hsum f).val = bipartiteFlowToMatrix f.val := rfl

@[simp, grind =] lemma bipartiteFlowEquivZeroOneMatrix_symm_apply_coe (hsum : ∑ i, r i = ∑ j, c j)
    (A : {A : Matrix (Fin m) (Fin n) ℕ //
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)}) :
    ((bipartiteFlowEquivZeroOneMatrix hsum).symm A).val =
      matrixToBipartiteFlow A.val A.property.1 A.property.2.1 A.property.2.2 := rfl
end Correspondence

/-! ### 5. Maximum-flow, integrality, and Gale–Ryser cut characterizations -/

section Characterizations
variable {m n : ℕ}
/-- An integral maximum flow always exists in the bipartite capacity network. -/
theorem exists_isMaximum_bipartiteFlow (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ∃ f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink, f.IsMaximum :=
  TauCeti.Flow.exists_isMaximum (bipartiteFlowCap_nonneg r c)

variable {r : Fin m → ℕ} {c : Fin n → ℕ}
/-- When `∑ i, r i = ∑ j, c j`, a `{0, 1}`-matrix with row sums `r` and column sums `c` exists
iff an integral flow of value `∑ i, r i` exists in the bipartite capacity network. -/
theorem exists_isZeroOneValued_iff_exists_bipartiteFlow (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)) ↔
    (∃ f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink, f.val = ∑ i : Fin m, (r i : ℤ)) :=
  ⟨fun ⟨A, hA, hr, hc⟩ ↦
      ⟨matrixToBipartiteFlow A hA hr hc, val_matrixToBipartiteFlow A hA hr hc⟩,
    fun ⟨f, hval⟩ ↦
      ⟨bipartiteFlowToMatrix f, isZeroOneValued_bipartiteFlowToMatrix f,
        sum_bipartiteFlowToMatrix_row_of_val_eq f hval,
        sum_bipartiteFlowToMatrix_col_of_val_eq f hsum hval⟩⟩

/-- When `∑ i, r i = ∑ j, c j`, a `{0, 1}`-matrix with row sums `r` and column sums `c` exists
iff every maximum integral flow in the bipartite capacity network has value `∑ i, r i`. -/
theorem exists_isZeroOneValued_iff_forall_isMaximum_val_eq (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)) ↔
    (∀ f : TauCeti.Flow (bipartiteFlowCap r c) .source .sink,
      f.IsMaximum → f.val = ∑ i : Fin m, (r i : ℤ)) := by
  rw [exists_isZeroOneValued_iff_exists_bipartiteFlow hsum]
  refine ⟨fun ⟨g, hg⟩ f hf ↦ le_antisymm (bipartiteFlow_val_le_sum_rows f)
    (hg ▸ TauCeti.Flow.isMaximum_iff.mp hf g), fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isMaximum_bipartiteFlow r c; exact ⟨f, h f hf⟩

/-- **Max-flow / min-cut Gale–Ryser cut characterization.** When `∑ i, r i = ∑ j, c j`, a
`{0, 1}`-matrix with row sums `r` and column sums `c` exists iff for every row subset `I` and
column subset `J`, `∑ i ∈ I, r i ≤ |I| * |J| + ∑ j ∈ Jᶜ, c j`. -/
theorem exists_isZeroOneValued_iff_forall_cut (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)) ↔
    (∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      ∑ i ∈ I, r i ≤ I.card * J.card + ∑ j ∈ Jᶜ, c j) := by
  rw [exists_isZeroOneValued_iff_exists_bipartiteFlow hsum]
  refine ⟨fun ⟨f, hval⟩ I J ↦ ?_, fun hcut ↦ ?_⟩
  · have hle := f.val_le_arrowSum (S := bipartiteFlowCut I J)
      (source_mem_bipartiteFlowCut I J) (sink_notMem_bipartiteFlowCut I J)
    rw [hval, arrowSum_bipartiteFlowCap_cut, ← sum_add_sum_compl I (fun i ↦ (r i : ℤ))] at hle
    have hZ : (∑ i ∈ I, (r i : ℤ)) ≤ (I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (c j : ℤ) := by omega
    exact_mod_cast hZ
  · obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
      (show (BipartiteFlowVertex.source : BipartiteFlowVertex m n) ≠ .sink by simp)
      (bipartiteFlowCap_nonneg r c)
    refine ⟨f, le_antisymm (bipartiteFlow_val_le_sum_rows f) ?_⟩
    set I : Finset (Fin m) := univ.filter fun i ↦ BipartiteFlowVertex.row i ∈ S
    set J : Finset (Fin n) := univ.filter fun j ↦ BipartiteFlowVertex.col j ∉ S
    have hS : S = bipartiteFlowCut I J := eq_bipartiteFlowCut hs ht
    rw [hfS, hS, arrowSum_bipartiteFlowCap_cut, ← sum_add_sum_compl I (fun i ↦ (r i : ℤ))]
    have hIJ : (∑ i ∈ I, (r i : ℤ)) ≤ (I.card * J.card : ℤ) + ∑ j ∈ Jᶜ, (c j : ℤ) := by
      exact_mod_cast hcut I J
    omega

/-- **Gale–Ryser conjugate-sum cut characterization.** When `∑ i, r i = ∑ j, c j`, a
`{0, 1}`-matrix with row sums `r` and column sums `c` exists iff for every row subset `I`,
`∑ i ∈ I, r i ≤ ∑ j, min |I| (c j)`. -/
theorem exists_isZeroOneValued_iff_forall_sum_le_sum_min (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)) ↔
    (∀ I : Finset (Fin m), ∑ i ∈ I, r i ≤ ∑ j : Fin n, min I.card (c j)) := by
  rw [exists_isZeroOneValued_iff_forall_cut hsum]
  refine ⟨fun h I ↦ ?_, fun h I J ↦ (h I).trans ?_⟩
  · set J : Finset (Fin n) := univ.filter fun j ↦ I.card ≤ c j
    have hmin : ∑ j : Fin n, min I.card (c j) = I.card * J.card + ∑ j ∈ Jᶜ, c j := by
      rw [← sum_add_sum_compl J (fun j ↦ min I.card (c j))]
      congr 1
      · calc ∑ j ∈ J, min I.card (c j) = ∑ _j ∈ J, I.card :=
              sum_congr rfl fun j hj ↦ min_eq_left (mem_filter.mp hj).2
          _ = I.card * J.card := by simp [mul_comm]
      · refine sum_congr rfl fun j hj ↦ min_eq_right ?_
        have hnot : ¬ I.card ≤ c j := by simpa [J] using hj
        omega
    exact hmin ▸ h I J
  · rw [← sum_add_sum_compl J (fun j ↦ min I.card (c j))]
    exact add_le_add ((sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by simp [mul_comm]))
      (sum_le_sum fun _ _ ↦ min_le_right _ _)
end Characterizations

/-! ### 6. Nontrivial positive and negative witnesses -/

/-- Nontrivial positive witness on `Fin 2 × Fin 2` with `r = ![1, 1]` and `c = ![1, 1]`:
the `2 × 2` identity matrix induces a saturating maximum integral flow of value `2`. -/
theorem exists_nontrivial_bipartiteFlow_and_matrix :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ)
      (f : TauCeti.Flow (bipartiteFlowCap ![1, 1] ![1, 1]) .source .sink),
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = (![1, 1] : Fin 2 → ℕ) i) ∧
        (∀ j, ∑ i, A i j = (![1, 1] : Fin 2 → ℕ) j) ∧
        f.val = 2 ∧ f.IsMaximum ∧ bipartiteFlowToMatrix f = A := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 1 else 0
  have hA : A.IsZeroOneValued := fun i j ↦ by dsimp [A]; split_ifs <;> simp
  have hr (i : Fin 2) : ∑ j : Fin 2, A i j = (![1, 1] : Fin 2 → ℕ) i := by fin_cases i <;> simp [A]
  have hc (j : Fin 2) : ∑ i : Fin 2, A i j = (![1, 1] : Fin 2 → ℕ) j := by fin_cases j <;> simp [A]
  refine ⟨A, matrixToBipartiteFlow A hA hr hc, hA, hr, hc, ?_,
    isMaximum_matrixToBipartiteFlow A hA hr hc,
    bipartiteFlowToMatrix_matrixToBipartiteFlow A hA hr hc⟩
  rw [val_matrixToBipartiteFlow]; simp [Fin.sum_univ_two]

/-- Nontrivial negative witness on `Fin 2 × Fin 2` with `r = ![2, 0]` and `c = ![2, 0]`:
total sums agree (`∑ i, r i = 2 = ∑ j, c j`), yet no `{0, 1}`-matrix realizes `(r, c)` and no
bipartite flow achieves value `2`. -/
theorem not_exists_isZeroOneValued_fin_two_obstruction :
    (∑ i : Fin 2, (![2, 0] : Fin 2 → ℕ) i) = (∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j) ∧
      (¬∃ A : Matrix (Fin 2) (Fin 2) ℕ,
        A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = (![2, 0] : Fin 2 → ℕ) i) ∧
          (∀ j, ∑ i, A i j = (![2, 0] : Fin 2 → ℕ) j)) ∧
      (¬∃ f : TauCeti.Flow (bipartiteFlowCap ![2, 0] ![2, 0]) .source .sink,
        f.val = ∑ i : Fin 2, ((![2, 0] : Fin 2 → ℕ) i : ℤ)) := by
  have hsum : (∑ i : Fin 2, (![2, 0] : Fin 2 → ℕ) i) = ∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j := rfl
  have hno : ¬∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = (![2, 0] : Fin 2 → ℕ) i) ∧
        (∀ j, ∑ i, A i j = (![2, 0] : Fin 2 → ℕ) j) := by
    rw [exists_isZeroOneValued_iff_forall_cut hsum]; push Not; refine ⟨{0}, {0}, ?_⟩
    rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide]; simp
  exact ⟨hsum, hno, fun hf ↦ hno ((exists_isZeroOneValued_iff_exists_bipartiteFlow hsum).mpr hf)⟩

end Matrix
