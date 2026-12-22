module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Subconstituent Projections, Raising and Lowering Matrices, and Terwilliger Modules

For a finite simple graph `G : SimpleGraph V` and base vertex `α : V`, this module develops the
basic operators and module theory of the subconstituent (Terwilliger) algebra $T(G, \alpha)$ under
standard Lean axioms:

1. **Dual idempotents and ladder matrices**:
   `SimpleGraph.subconstituentProj` ($E_i^*$), `SimpleGraph.raisingMatrix` ($R$), and
   `SimpleGraph.loweringMatrix` ($L$), along with their entrywise and `mulVec` formulas,
   conjugate transposes, orthogonal idempotence, partition of unity, bipartite adjacency
   decomposition, and layer-shift identities.
2. **Subconstituent algebra and thin modules**:
   `SimpleGraph.subconstituentAlgebra` ($T(G, \alpha)$), conjugate-transpose closure,
   `SimpleGraph.IsSubconstituentModule`, `SimpleGraph.IsIrreducibleSubconstituentModule`,
   `SimpleGraph.IsThinSubconstituentModule`, and `SimpleGraph.IsThinAt`.

## Main declarations

- `SimpleGraph.subconstituentProj`, `SimpleGraph.raisingMatrix`, `SimpleGraph.loweringMatrix`,
  `SimpleGraph.conjTranspose_raisingMatrix`, `SimpleGraph.conjTranspose_loweringMatrix`,
  `SimpleGraph.conjTranspose_subconstituentProj`,
  `SimpleGraph.subconstituentProj_mul_subconstituentProj`,
  `SimpleGraph.sum_subconstituentProj_eq_one`, `SimpleGraph.adjMatrix_eq_raising_add_lowering`,
  `SimpleGraph.raisingMatrix_mul_subconstituentProj`,
  `SimpleGraph.loweringMatrix_mul_subconstituentProj`.
- `SimpleGraph.subconstituentAlgebra`, `SimpleGraph.adjMatrix_mem_subconstituentAlgebra`,
  `SimpleGraph.raisingMatrix_mem_subconstituentAlgebra`,
  `SimpleGraph.loweringMatrix_mem_subconstituentAlgebra`,
  `SimpleGraph.subconstituentAlgebra_eq_adjoin_raising_lowering`,
  `SimpleGraph.conjTranspose_mem_subconstituentAlgebra`,
  `SimpleGraph.IsSubconstituentModule`, `SimpleGraph.IsIrreducibleSubconstituentModule`,
  `SimpleGraph.IsThinSubconstituentModule`, `SimpleGraph.IsThinAt`.

## References

* Erika Pirnes, *Minimal relations for the balanced algebra*, arXiv:2305.00102 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Subconstituent Projections, Raising, Lowering, and Adjacency Matrices -/

section BasicMatrices

variable {V : Type*}

/-- The `i`-th dual idempotent (subconstituent projection) $E_i^*(\alpha)$ of a finite simple
graph `G` with respect to base vertex `α`, projecting onto vertices at graph distance `i` from
`α`. -/
noncomputable def subconstituentProj [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    Matrix V V ℂ :=
  Matrix.diagonal fun v ↦ @ite ℂ (G.dist α v = i) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `SimpleGraph.subconstituentProj`. -/
theorem subconstituentProj_def [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    subconstituentProj G α i =
      Matrix.diagonal fun v ↦ @ite ℂ (G.dist α v = i) (Classical.propDecidable _) 1 0 := by rfl

/-- The raising matrix $R(\alpha)$ of a finite simple graph `G` with respect to base vertex `α`,
with `(w, v)`-entry `1` when `v` and `w` are adjacent and `G.dist α w = G.dist α v + 1`, and `0`
otherwise. -/
noncomputable def raisingMatrix (G : SimpleGraph V) (α : V) : Matrix V V ℂ :=
  Matrix.of fun w v ↦
    @ite ℂ (G.Adj v w ∧ G.dist α w = G.dist α v + 1) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `SimpleGraph.raisingMatrix`. -/
theorem raisingMatrix_def (G : SimpleGraph V) (α : V) :
    raisingMatrix G α =
      Matrix.of fun w v ↦
        @ite ℂ (G.Adj v w ∧ G.dist α w = G.dist α v + 1) (Classical.propDecidable _) 1 0 := by rfl

/-- The lowering matrix $L(\alpha)$ of a finite simple graph `G` with respect to base vertex `α`,
with `(w, v)`-entry `1` when `v` and `w` are adjacent and `G.dist α w + 1 = G.dist α v`, and `0`
otherwise. -/
noncomputable def loweringMatrix (G : SimpleGraph V) (α : V) : Matrix V V ℂ :=
  Matrix.of fun w v ↦
    @ite ℂ (G.Adj v w ∧ G.dist α w + 1 = G.dist α v) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `SimpleGraph.loweringMatrix`. -/
theorem loweringMatrix_def (G : SimpleGraph V) (α : V) :
    loweringMatrix G α =
      Matrix.of fun w v ↦
        @ite ℂ (G.Adj v w ∧ G.dist α w + 1 = G.dist α v) (Classical.propDecidable _) 1 0 := by rfl

/-- Entry formula for `SimpleGraph.subconstituentProj`. -/
@[simp]
theorem subconstituentProj_apply [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) (w v : V)
    [Decidable (G.dist α v = i)] :
    subconstituentProj G α i w v = if w = v then (if G.dist α v = i then 1 else 0) else 0 := by
  classical
  by_cases hwv : w = v
  · subst hwv; simp only [subconstituentProj_def, Matrix.diagonal_apply, ↓reduceIte]; congr 1
  · simp [subconstituentProj_def, hwv]

/-- Off-diagonal entries of `SimpleGraph.subconstituentProj` vanish. -/
theorem subconstituentProj_apply_of_ne [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ)
    {w v : V} (h : w ≠ v) : subconstituentProj G α i w v = 0 := by classical simp [h]

/-- Diagonal entry of `SimpleGraph.subconstituentProj` at a vertex at distance `i` from `α`. -/
theorem subconstituentProj_apply_self_of_eq [DecidableEq V] (G : SimpleGraph V) (α : V) {i : ℕ}
    {v : V} (h : G.dist α v = i) : subconstituentProj G α i v v = 1 := by classical simp [h]

/-- Diagonal entry of `SimpleGraph.subconstituentProj` at a vertex not at distance `i` from `α`. -/
theorem subconstituentProj_apply_self_of_ne [DecidableEq V] (G : SimpleGraph V) (α : V) {i : ℕ}
    {v : V} (h : G.dist α v ≠ i) : subconstituentProj G α i v v = 0 := by classical simp [h]

/-- Entry formula for `SimpleGraph.raisingMatrix`. -/
@[simp]
theorem raisingMatrix_apply (G : SimpleGraph V) (α w v : V)
    [Decidable (G.Adj v w ∧ G.dist α w = G.dist α v + 1)] :
    raisingMatrix G α w v = if G.Adj v w ∧ G.dist α w = G.dist α v + 1 then 1 else 0 := by
  classical simp only [raisingMatrix_def, Matrix.of_apply]; congr 1

/-- Entry formula for `SimpleGraph.loweringMatrix`. -/
@[simp]
theorem loweringMatrix_apply (G : SimpleGraph V) (α w v : V)
    [Decidable (G.Adj v w ∧ G.dist α w + 1 = G.dist α v)] :
    loweringMatrix G α w v = if G.Adj v w ∧ G.dist α w + 1 = G.dist α v then 1 else 0 := by
  classical simp only [loweringMatrix_def, Matrix.of_apply]; congr 1

/-- Action of `SimpleGraph.subconstituentProj` on a vector `x : V → ℂ`. -/
@[simp]
theorem mulVec_subconstituentProj [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ)
    (x : V → ℂ) (v : V) [Decidable (G.dist α v = i)] :
    (subconstituentProj G α i *ᵥ x) v = if G.dist α v = i then x v else 0 := by
  classical rw [subconstituentProj_def, Matrix.mulVec_diagonal]
  by_cases h : G.dist α v = i <;> simp [h]

/-- Action of `SimpleGraph.raisingMatrix` on a vector `x : V → ℂ`. -/
@[simp]
theorem mulVec_raisingMatrix [Fintype V] (G : SimpleGraph V) (α : V) (x : V → ℂ) (w : V)
    [∀ v, Decidable (G.Adj v w ∧ G.dist α w = G.dist α v + 1)] :
    (raisingMatrix G α *ᵥ x) w =
      ∑ v : V, if G.Adj v w ∧ G.dist α w = G.dist α v + 1 then x v else 0 := by
  classical simp [Matrix.mulVec, dotProduct]

/-- Action of `SimpleGraph.loweringMatrix` on a vector `x : V → ℂ`. -/
@[simp]
theorem mulVec_loweringMatrix [Fintype V] (G : SimpleGraph V) (α : V) (x : V → ℂ) (w : V)
    [∀ v, Decidable (G.Adj v w ∧ G.dist α w + 1 = G.dist α v)] :
    (loweringMatrix G α *ᵥ x) w =
      ∑ v : V, if G.Adj v w ∧ G.dist α w + 1 = G.dist α v then x v else 0 := by
  classical simp [Matrix.mulVec, dotProduct]

/-- The conjugate transpose of `SimpleGraph.raisingMatrix` equals `SimpleGraph.loweringMatrix`. -/
@[simp]
theorem conjTranspose_raisingMatrix (G : SimpleGraph V) (α : V) :
    (raisingMatrix G α)ᴴ = loweringMatrix G α := by
  classical ext w v; rw [Matrix.conjTranspose_apply, raisingMatrix_apply, loweringMatrix_apply]
  by_cases h : G.Adj v w ∧ G.dist α w + 1 = G.dist α v
  · have h' : G.Adj w v ∧ G.dist α v = G.dist α w + 1 := ⟨h.1.symm, h.2.symm⟩
    split_ifs; simp_all
  · have h' : ¬ (G.Adj w v ∧ G.dist α v = G.dist α w + 1) := fun ⟨a, b⟩ ↦ h ⟨a.symm, b.symm⟩
    split_ifs; simp_all

/-- The conjugate transpose of `SimpleGraph.loweringMatrix` equals `SimpleGraph.raisingMatrix`. -/
@[simp]
theorem conjTranspose_loweringMatrix (G : SimpleGraph V) (α : V) :
    (loweringMatrix G α)ᴴ = raisingMatrix G α := by
  rw [← conjTranspose_raisingMatrix, Matrix.conjTranspose_conjTranspose]

/-- Every subconstituent projection `SimpleGraph.subconstituentProj` is self-adjoint under
conjugate transpose. -/
@[simp]
theorem conjTranspose_subconstituentProj [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    (subconstituentProj G α i)ᴴ = subconstituentProj G α i := by
  classical ext w v
  rw [Matrix.conjTranspose_apply, subconstituentProj_apply, subconstituentProj_apply]
  by_cases hwv : w = v
  · subst hwv; by_cases h : G.dist α w = i <;> simp [h]
  · simp [hwv, Ne.symm hwv]

/-- Every subconstituent projection `SimpleGraph.subconstituentProj` is Hermitian. -/
theorem isHermitian_subconstituentProj [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    Matrix.IsHermitian (subconstituentProj G α i) := conjTranspose_subconstituentProj G α i

/-- For a connected finite graph `G`, all subconstituent projections beyond `G.diam` vanish. -/
theorem subconstituentProj_eq_zero_of_diam_lt [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) {i : ℕ} (hi : G.diam < i) :
    subconstituentProj G α i = 0 := by
  classical have hne : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  ext w v; simp only [subconstituentProj_apply, Matrix.zero_apply]
  split_ifs with hwv hdist
  · exact absurd (hdist ▸ G.dist_le_diam hed) (not_le_of_gt hi)
  · rfl
  · rfl

/-- For a connected finite graph `G`, the subconstituent projections `0, …, G.diam` sum to the
identity matrix. -/
theorem sum_subconstituentProj_eq_one [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) :
    ∑ i ∈ Finset.range (G.diam + 1), subconstituentProj G α i = 1 := by
  classical have hne : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  ext w v; simp only [Matrix.sum_apply, subconstituentProj_apply, Matrix.one_apply]
  by_cases hwv : w = v
  · subst hwv; simp only [↓reduceIte]
    rw [Finset.sum_eq_single (G.dist α w) (fun i _ hi ↦ by simp [hi.symm])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (G.dist_le_diam hed)))).elim)]
    simp
  · simp [hwv]

private lemma walk_parity_coloring {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (Even p.length → c u = c v) ∧ (Odd p.length → c u ≠ c v)
  | u, _, .nil => ⟨fun _ ↦ rfl, fun hodd ↦ by simp at hodd⟩
  | u, v, .cons hadj q => by
    obtain ⟨ihe, iho⟩ := walk_parity_coloring c q
    have hc : c u ≠ c _ := c.valid hadj
    have h01 : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a = d := by decide
    exact ⟨fun hev ↦ h01 _ _ _ hc (iho (Nat.not_even_iff_odd.mp
      (Nat.even_add_one.mp (Walk.length_cons hadj q ▸ hev)))),
      fun hodd ↦ (ihe (Nat.not_odd_iff_even.mp
        (Nat.odd_add_one.mp (Walk.length_cons hadj q ▸ hodd)))).symm ▸ hc⟩

private lemma dist_ne_of_adj_of_isBipartite {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) (α : V) {v w : V} (hadj : G.Adj v w) : G.dist α w ≠ G.dist α v := by
  obtain ⟨c⟩ := hbip; obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist α v
  obtain ⟨pw, hpw⟩ := hconn.exists_walk_length_eq_dist α w; intro hdist
  have hlen : pw.length = pv.length := hpw.trans (hdist.trans hpv.symm)
  rcases Nat.even_or_odd pv.length with hev | hodd
  · exact c.valid hadj (((walk_parity_coloring c pv).1 hev).symm.trans
      ((walk_parity_coloring c pw).1 (hlen ▸ hev)))
  · have h01 : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b = d := by decide
    exact c.valid hadj (h01 _ _ _ ((walk_parity_coloring c pv).2 hodd)
      ((walk_parity_coloring c pw).2 (hlen ▸ hodd)))

/-- For a connected bipartite finite simple graph `G`, the complex adjacency matrix decomposes as
`G.adjMatrix ℂ = raisingMatrix G α + loweringMatrix G α`. -/
theorem adjMatrix_eq_raising_add_lowering {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (α : V) :
    G.adjMatrix ℂ = raisingMatrix G α + loweringMatrix G α := by
  classical ext w v
  rw [Matrix.add_apply, adjMatrix_apply, raisingMatrix_apply, loweringMatrix_apply]
  by_cases hadj : G.Adj v w
  · have hadj' : G.Adj w v := hadj.symm
    have hne : G.dist α w ≠ G.dist α v := dist_ne_of_adj_of_isBipartite hconn hbip α hadj
    rcases hadj.diff_dist_adj (u := α) with h | h | h
    · exact (hne h).elim
    · simp only [hadj, hadj', true_and, ↓reduceIte]; split_ifs <;> simp; omega
    · have h1 : G.dist α v ≥ 1 := by omega
      simp only [hadj, hadj', true_and, ↓reduceIte]; split_ifs <;> simp <;> omega
  · have hadj' : ¬ G.Adj w v := fun h ↦ hadj h.symm; simp [hadj, hadj']

/-- Integer-indexed subconstituent projection $E_k^*(\alpha)$ (`k : ℤ`), vanishing for `k < 0` and
agreeing with `subconstituentProj G α i` for `k = i`. -/
protected noncomputable def projZ [DecidableEq V] (G : SimpleGraph V) (α : V) (k : ℤ) :
    Matrix V V ℂ :=
  Matrix.diagonal fun v ↦ @ite ℂ ((G.dist α v : ℤ) = k) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `SimpleGraph.projZ`. -/
protected theorem projZ_def [DecidableEq V] (G : SimpleGraph V) (α : V) (k : ℤ) :
    SimpleGraph.projZ G α k =
      Matrix.diagonal fun v ↦ @ite ℂ ((G.dist α v : ℤ) = k) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Entry formula for `SimpleGraph.projZ`. -/
@[simp]
protected theorem projZ_apply [DecidableEq V] (G : SimpleGraph V) (α : V) (k : ℤ) (w v : V)
    [Decidable ((G.dist α v : ℤ) = k)] :
    SimpleGraph.projZ G α k w v =
      if w = v then (if (G.dist α v : ℤ) = k then 1 else 0) else 0 := by
  classical by_cases hwv : w = v
  · subst hwv; simp only [SimpleGraph.projZ_def, Matrix.diagonal_apply, ↓reduceIte]; congr 1
  · simp [SimpleGraph.projZ_def, hwv]

/-- On nonnegative integers `i : ℕ`, `SimpleGraph.projZ` agrees with
`SimpleGraph.subconstituentProj`. -/
@[simp]
protected theorem projZ_natCast [DecidableEq V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    SimpleGraph.projZ G α (i : ℤ) = subconstituentProj G α i := by
  classical ext w v; simp only [SimpleGraph.projZ_apply, subconstituentProj_apply, Int.natCast_inj]

/-- On negative integers `k < 0`, `SimpleGraph.projZ` vanishes. -/
protected theorem projZ_of_neg [DecidableEq V] (G : SimpleGraph V) (α : V) {k : ℤ} (hk : k < 0) :
    SimpleGraph.projZ G α k = 0 := by
  classical ext w v; simp only [SimpleGraph.projZ_apply, Matrix.zero_apply]
  split_ifs with hwv hdist <;> first | omega | rfl

section FiniteMatrices

variable [Fintype V] [DecidableEq V]

private lemma diag_one_zero_mul {α : Type*} [DecidableEq α] (p : V → α) (a b : α) :
    (Matrix.diagonal fun v ↦ @ite ℂ (p v = a) (Classical.propDecidable _) 1 0) *
      (Matrix.diagonal fun v ↦ @ite ℂ (p v = b) (Classical.propDecidable _) 1 0) =
      if a = b then Matrix.diagonal fun v ↦ @ite ℂ (p v = a) (Classical.propDecidable _) 1 0
      else 0 := by
  classical by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim]
    ext w v; simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single w (fun k _ hkw ↦ by simp [hkw.symm]) (by simp)]
    rcases eq_or_ne w v with rfl | hwv
    · by_cases h : p w = a <;> simp [h]
    · simp [hwv]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (hab hp).elim]
    ext w v; simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne w k with rfl | hwk
    · rcases eq_or_ne w v with rfl | hwv
      · by_cases h : p w = a
        · simp only [h, ↓reduceIte, one_mul]; exact ite_eq_right_iff.mpr fun hp ↦ (hab hp).elim
        · simp [h]
      · simp [hwv]
    · simp [hwk]

/-- Subconstituent projections form a family of pairwise orthogonal idempotents. -/
@[simp]
theorem subconstituentProj_mul_subconstituentProj (G : SimpleGraph V) (α : V) (i j : ℕ) :
    subconstituentProj G α i * subconstituentProj G α j =
      if i = j then subconstituentProj G α i else 0 := by
  classical exact diag_one_zero_mul (G.dist α) i j

/-- Each subconstituent projection `SimpleGraph.subconstituentProj` is idempotent. -/
theorem subconstituentProj_mul_self (G : SimpleGraph V) (α : V) (i : ℕ) :
    subconstituentProj G α i * subconstituentProj G α i = subconstituentProj G α i := by simp

/-- Distinct subconstituent projections have zero product. -/
theorem subconstituentProj_mul_of_ne (G : SimpleGraph V) (α : V) {i j : ℕ} (hij : i ≠ j) :
    subconstituentProj G α i * subconstituentProj G α j = 0 := by simp [hij]

/-- Integer-indexed subconstituent projections form a family of pairwise orthogonal idempotents. -/
@[simp]
protected theorem projZ_mul_projZ (G : SimpleGraph V) (α : V) (j k : ℤ) :
    SimpleGraph.projZ G α j * SimpleGraph.projZ G α k =
      if j = k then SimpleGraph.projZ G α j else 0 := by
  classical exact diag_one_zero_mul (fun v ↦ (G.dist α v : ℤ)) j k

private lemma projZ_mul_of_dist_eq (G : SimpleGraph V) (α : V) (k d : ℤ)
    (P : V → V → Prop) (hP : ∀ v w, P v w → (G.dist α w : ℤ) = (G.dist α v : ℤ) + d) :
    SimpleGraph.projZ G α k *
        (Matrix.of fun w v ↦ @ite ℂ (P v w) (Classical.propDecidable _) 1 0) =
      (Matrix.of fun w v ↦ @ite ℂ (P v w) (Classical.propDecidable _) 1 0) *
        SimpleGraph.projZ G α (k - d) := by
  classical ext w v; simp only [Matrix.mul_apply, SimpleGraph.projZ_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single w (fun u _ huw ↦ by simp [huw.symm]) (by simp),
    Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv]) (by simp)]
  by_cases hp : P v w
  · have hdist := hP v w hp
    by_cases hw : (G.dist α w : ℤ) = k
    · have hv : (G.dist α v : ℤ) = k - d := by omega
      simp [hp, hw, hv]
    · have hv : (G.dist α v : ℤ) ≠ k - d := by omega
      simp [hp, hw, hv]
  · simp [hp]

/-- Shift identity for `SimpleGraph.projZ` and `SimpleGraph.raisingMatrix`. -/
protected theorem projZ_mul_raisingMatrix (G : SimpleGraph V) (α : V) (k : ℤ) :
    SimpleGraph.projZ G α k * raisingMatrix G α =
      raisingMatrix G α * SimpleGraph.projZ G α (k - 1) :=
  projZ_mul_of_dist_eq G α k 1 (fun v w ↦ G.Adj v w ∧ G.dist α w = G.dist α v + 1)
    fun _ _ ⟨_, h⟩ ↦ by omega

/-- Shift identity for `SimpleGraph.projZ` and `SimpleGraph.loweringMatrix`. -/
protected theorem projZ_mul_loweringMatrix (G : SimpleGraph V) (α : V) (k : ℤ) :
    SimpleGraph.projZ G α k * loweringMatrix G α =
      loweringMatrix G α * SimpleGraph.projZ G α (k + 1) := by
  have h := projZ_mul_of_dist_eq G α k (-1)
    (fun v w ↦ G.Adj v w ∧ G.dist α w + 1 = G.dist α v) fun _ _ ⟨_, h⟩ ↦ by omega
  rwa [sub_neg_eq_add] at h

/-- Multiplying `SimpleGraph.raisingMatrix` on the right by `subconstituentProj G α i` shifts the
projection index up by `1` on the left. -/
theorem raisingMatrix_mul_subconstituentProj (G : SimpleGraph V) (α : V) (i : ℕ) :
    raisingMatrix G α * subconstituentProj G α i =
      subconstituentProj G α (i + 1) * raisingMatrix G α := by
  have h := SimpleGraph.projZ_mul_raisingMatrix G α ((i + 1 : ℕ) : ℤ)
  have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
  rw [hsub, SimpleGraph.projZ_natCast, SimpleGraph.projZ_natCast] at h; exact h.symm

/-- For a connected finite graph `G`, `raisingMatrix G α * subconstituentProj G α G.diam = 0`. -/
theorem raisingMatrix_mul_subconstituentProj_diam {G : SimpleGraph V} (hconn : G.Connected)
    (α : V) : raisingMatrix G α * subconstituentProj G α G.diam = 0 := by
  rw [raisingMatrix_mul_subconstituentProj,
    subconstituentProj_eq_zero_of_diam_lt hconn α (Nat.lt_succ_self G.diam), Matrix.zero_mul]

/-- Multiplying `SimpleGraph.loweringMatrix` on the right by `subconstituentProj G α 0`
vanishes. -/
theorem loweringMatrix_mul_subconstituentProj_zero (G : SimpleGraph V) (α : V) :
    loweringMatrix G α * subconstituentProj G α 0 = 0 := by
  have h := SimpleGraph.projZ_mul_loweringMatrix G α (-1 : ℤ)
  have hadd : (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) := by omega
  rw [hadd, SimpleGraph.projZ_of_neg G α (by omega), Matrix.zero_mul,
    SimpleGraph.projZ_natCast] at h
  exact h.symm

/-- Multiplying `SimpleGraph.loweringMatrix` on the right by `subconstituentProj G α (i + 1)`
shifts the projection index down to `i` on the left. -/
theorem loweringMatrix_mul_subconstituentProj_succ (G : SimpleGraph V) (α : V) (i : ℕ) :
    loweringMatrix G α * subconstituentProj G α (i + 1) =
      subconstituentProj G α i * loweringMatrix G α := by
  have h := SimpleGraph.projZ_mul_loweringMatrix G α (i : ℤ)
  have hadd : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by omega
  rw [hadd, SimpleGraph.projZ_natCast, SimpleGraph.projZ_natCast] at h; exact h.symm

/-- General shift identity for `loweringMatrix G α * subconstituentProj G α i`. -/
theorem loweringMatrix_mul_subconstituentProj (G : SimpleGraph V) (α : V) (i : ℕ) :
    loweringMatrix G α * subconstituentProj G α i =
      if i = 0 then 0 else subconstituentProj G α (i - 1) * loweringMatrix G α := by
  cases i with
  | zero => simp [loweringMatrix_mul_subconstituentProj_zero]
  | succ k => simp [loweringMatrix_mul_subconstituentProj_succ]

/-- Multiplying `subconstituentProj G α 0` on the right by `SimpleGraph.raisingMatrix` vanishes. -/
theorem subconstituentProj_zero_mul_raisingMatrix (G : SimpleGraph V) (α : V) :
    subconstituentProj G α 0 * raisingMatrix G α = 0 := by
  have h := SimpleGraph.projZ_mul_raisingMatrix G α ((0 : ℕ) : ℤ)
  rwa [SimpleGraph.projZ_natCast, SimpleGraph.projZ_of_neg G α (by omega), Matrix.mul_zero] at h

/-- For a connected finite graph `G`, `subconstituentProj G α G.diam * loweringMatrix G α = 0`. -/
theorem subconstituentProj_diam_mul_loweringMatrix {G : SimpleGraph V} (hconn : G.Connected)
    (α : V) : subconstituentProj G α G.diam * loweringMatrix G α = 0 := by
  have h := SimpleGraph.projZ_mul_loweringMatrix G α (G.diam : ℤ)
  have hadd : (G.diam : ℤ) + 1 = ((G.diam + 1 : ℕ) : ℤ) := by omega
  rwa [hadd, SimpleGraph.projZ_natCast, SimpleGraph.projZ_natCast,
    subconstituentProj_eq_zero_of_diam_lt hconn α (Nat.lt_succ_self G.diam),
    Matrix.mul_zero] at h

end FiniteMatrices

end BasicMatrices

/-! ### 2. The Subconstituent (Terwilliger) Algebra and Thin Modules -/

section SubconstituentAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subconstituent (Terwilliger) algebra $T(G, \alpha)$ of a finite simple graph `G` with
respect to base vertex `α`, defined as the $\mathbb{C}$-subalgebra of `Matrix V V ℂ` generated by
the adjacency matrix of `G` and `subconstituentProj G α i` for `0 ≤ i ≤ G.diam`. -/
noncomputable def subconstituentAlgebra (G : SimpleGraph V) (α : V) :
    Subalgebra ℂ (Matrix V V ℂ) :=
  Algebra.adjoin ℂ
    ({Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0} ∪
      ((Finset.range (G.diam + 1)).image (subconstituentProj G α) : Set (Matrix V V ℂ)))

/-- Definitional expansion of `SimpleGraph.subconstituentAlgebra`. -/
theorem subconstituentAlgebra_def (G : SimpleGraph V) (α : V) :
    subconstituentAlgebra G α =
      Algebra.adjoin ℂ
        ({Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0} ∪
          ((Finset.range (G.diam + 1)).image (subconstituentProj G α) : Set (Matrix V V ℂ))) := by
  rfl

/-- The adjacency matrix `G.adjMatrix ℂ` belongs to `SimpleGraph.subconstituentAlgebra`. -/
theorem adjMatrix_mem_subconstituentAlgebra (G : SimpleGraph V) [DecidableRel G.Adj] (α : V) :
    G.adjMatrix ℂ ∈ subconstituentAlgebra G α := by
  have heq : G.adjMatrix ℂ =
      Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0 := by
    ext w v
    simp only [adjMatrix_apply, Matrix.of_apply]
    congr 1
  rw [heq, subconstituentAlgebra_def]
  exact Algebra.subset_adjoin (Or.inl (Set.mem_singleton _))

/-- For `i ≤ G.diam`, `subconstituentProj G α i` belongs to `SimpleGraph.subconstituentAlgebra`. -/
theorem subconstituentProj_mem_subconstituentAlgebra (G : SimpleGraph V) (α : V)
    {i : ℕ} (hi : i ≤ G.diam) : subconstituentProj G α i ∈ subconstituentAlgebra G α := by
  rw [subconstituentAlgebra_def]
  exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))))

/-- For a connected finite graph `G`, `subconstituentProj G α i` belongs to
`SimpleGraph.subconstituentAlgebra` for every `i : ℕ`. -/
theorem subconstituentProj_mem_subconstituentAlgebra_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (α : V) (i : ℕ) :
    subconstituentProj G α i ∈ subconstituentAlgebra G α := by
  by_cases hi : i ≤ G.diam
  · exact subconstituentProj_mem_subconstituentAlgebra G α hi
  · rw [subconstituentProj_eq_zero_of_diam_lt hconn α (lt_of_not_ge hi)]
    exact Subalgebra.zero_mem _

/-- `SimpleGraph.subconstituentAlgebra` is closed under conjugate transpose. -/
theorem conjTranspose_mem_subconstituentAlgebra {G : SimpleGraph V} {α : V}
    {t : Matrix V V ℂ} (ht : t ∈ subconstituentAlgebra G α) :
    tᴴ ∈ subconstituentAlgebra G α := by
  rw [subconstituentAlgebra_def] at ht ⊢
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have hxH :
          (Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0)ᴴ =
            Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0 := by
        ext w v
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases h : G.Adj v w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w v := fun hwv ↦ h hwv.symm
          simp [h, h']
      rw [hxH]
      exact Algebra.subset_adjoin (Or.inl (Set.mem_singleton _))
    · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
      rw [conjTranspose_subconstituentProj]
      exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [Matrix.conjTranspose_mul]; exact Subalgebra.mul_mem _ hy hx

private lemma subconstituentProj_succ_mul_adjMatrix_mul_subconstituentProj (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : V) (i : ℕ) :
    subconstituentProj G α (i + 1) * G.adjMatrix ℂ * subconstituentProj G α i =
      raisingMatrix G α * subconstituentProj G α i := by
  classical
  ext w v
  rw [Matrix.mul_assoc, Matrix.mul_apply,
    Finset.sum_eq_single w (fun u _ huw ↦ by simp [huw.symm]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single v (fun u _ huv ↦ by simp [huv]) (by simp)]
  simp only [subconstituentProj_apply, ↓reduceIte, adjMatrix_apply, raisingMatrix_apply]
  by_cases hv : G.dist α v = i
  · by_cases hadj : G.Adj v w
    · simp only [hv, hadj, hadj.symm, true_and, ↓reduceIte, mul_one]
    · have hadj' : ¬ G.Adj w v := fun h ↦ hadj h.symm
      simp [hv, hadj, hadj']
  · simp [hv]

/-- For a connected finite graph `G`, `SimpleGraph.raisingMatrix` belongs to
`SimpleGraph.subconstituentAlgebra`. -/
theorem raisingMatrix_mem_subconstituentAlgebra {G : SimpleGraph V} (hconn : G.Connected)
    (α : V) : raisingMatrix G α ∈ subconstituentAlgebra G α := by
  classical
  have hsum : raisingMatrix G α =
      ∑ i ∈ Finset.range (G.diam + 1),
        subconstituentProj G α (i + 1) * G.adjMatrix ℂ * subconstituentProj G α i := by
    calc raisingMatrix G α
        = raisingMatrix G α * 1 := (Matrix.mul_one _).symm
      _ = raisingMatrix G α *
            ∑ i ∈ Finset.range (G.diam + 1), subconstituentProj G α i := by
          rw [sum_subconstituentProj_eq_one hconn]
      _ = ∑ i ∈ Finset.range (G.diam + 1),
            raisingMatrix G α * subconstituentProj G α i := Matrix.mul_sum _ _ _
      _ = ∑ i ∈ Finset.range (G.diam + 1),
            subconstituentProj G α (i + 1) * G.adjMatrix ℂ * subconstituentProj G α i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (subconstituentProj_succ_mul_adjMatrix_mul_subconstituentProj G α i).symm
  rw [hsum]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
  · exact subconstituentProj_mem_subconstituentAlgebra_of_connected hconn α (i + 1)
  · exact adjMatrix_mem_subconstituentAlgebra G α
  · exact subconstituentProj_mem_subconstituentAlgebra_of_connected hconn α i

/-- For a connected finite graph `G`, `SimpleGraph.loweringMatrix` belongs to
`SimpleGraph.subconstituentAlgebra`. -/
theorem loweringMatrix_mem_subconstituentAlgebra {G : SimpleGraph V} (hconn : G.Connected)
    (α : V) : loweringMatrix G α ∈ subconstituentAlgebra G α := by
  rw [← conjTranspose_raisingMatrix]
  exact conjTranspose_mem_subconstituentAlgebra (raisingMatrix_mem_subconstituentAlgebra hconn α)

/-- For a connected bipartite finite graph `G`, `SimpleGraph.subconstituentAlgebra` coincides with
the $\mathbb{C}$-subalgebra generated by `raisingMatrix G α`, `loweringMatrix G α`, and
`subconstituentProj G α i` for `0 ≤ i ≤ G.diam`. -/
theorem subconstituentAlgebra_eq_adjoin_raising_lowering {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (α : V) :
    subconstituentAlgebra G α =
      Algebra.adjoin ℂ
        ({raisingMatrix G α, loweringMatrix G α} ∪
          ((Finset.range (G.diam + 1)).image (subconstituentProj G α) : Set (Matrix V V ℂ))) := by
  classical
  apply le_antisymm
  · rw [subconstituentAlgebra_def, Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · have heq : (Matrix.of fun w v ↦ @ite ℂ (G.Adj w v) (Classical.propDecidable _) 1 0) =
          G.adjMatrix ℂ := by
        ext w v; simp only [Matrix.of_apply, adjMatrix_apply]
      rw [heq, adjMatrix_eq_raising_add_lowering hconn hbip α]
      exact Subalgebra.add_mem _
        (Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _)))
        (Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_singleton _))))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · rw [Algebra.adjoin_le_iff]
    rintro x ((rfl | rfl) | hx)
    · exact raisingMatrix_mem_subconstituentAlgebra hconn α
    · exact loweringMatrix_mem_subconstituentAlgebra hconn α
    · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
      exact subconstituentProj_mem_subconstituentAlgebra G α
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- A $\mathbb{C}$-subspace `W` of `V → ℂ` is a *subconstituent module* ($T(G, \alpha)$-module)
if it is invariant under left multiplication by every matrix in `subconstituentAlgebra G α`. -/
@[expose] def IsSubconstituentModule (G : SimpleGraph V) (α : V)
    (W : Submodule ℂ (V → ℂ)) : Prop :=
  ∀ t ∈ subconstituentAlgebra G α, ∀ v ∈ W, t *ᵥ v ∈ W

/-- Definitional expansion of `SimpleGraph.IsSubconstituentModule`. -/
theorem isSubconstituentModule_def (G : SimpleGraph V) (α : V) (W : Submodule ℂ (V → ℂ)) :
    IsSubconstituentModule G α W ↔
      ∀ t ∈ subconstituentAlgebra G α, ∀ v ∈ W, t *ᵥ v ∈ W := Iff.rfl

/-- A subconstituent module `W` is *irreducible* if it is nonzero and contains no proper nonzero
subconstituent submodule. -/
@[expose] def IsIrreducibleSubconstituentModule (G : SimpleGraph V) (α : V)
    (W : Submodule ℂ (V → ℂ)) : Prop :=
  IsSubconstituentModule G α W ∧ W ≠ ⊥ ∧
    ∀ W' : Submodule ℂ (V → ℂ), IsSubconstituentModule G α W' → W' ≤ W → W' = ⊥ ∨ W' = W

/-- Definitional expansion of `SimpleGraph.IsIrreducibleSubconstituentModule`. -/
theorem isIrreducibleSubconstituentModule_def (G : SimpleGraph V) (α : V)
    (W : Submodule ℂ (V → ℂ)) :
    IsIrreducibleSubconstituentModule G α W ↔
      IsSubconstituentModule G α W ∧ W ≠ ⊥ ∧
        ∀ W' : Submodule ℂ (V → ℂ), IsSubconstituentModule G α W' → W' ≤ W → W' = ⊥ ∨ W' = W :=
  Iff.rfl

/-- A subconstituent module `W` is *thin* if each subconstituent intersection
$E_i^*(\alpha) W = W \cap \mathrm{range}(E_i^*(\alpha))$ has complex dimension at most `1`. -/
@[expose] def IsThinSubconstituentModule (G : SimpleGraph V) (α : V)
    (W : Submodule ℂ (V → ℂ)) : Prop :=
  ∀ i ≤ G.diam,
    Module.finrank ℂ ↥(W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin) ≤ 1

/-- Definitional expansion of `SimpleGraph.IsThinSubconstituentModule`. -/
theorem isThinSubconstituentModule_def (G : SimpleGraph V) (α : V)
    (W : Submodule ℂ (V → ℂ)) :
    IsThinSubconstituentModule G α W ↔
      ∀ i ≤ G.diam,
        Module.finrank ℂ ↥(W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin) ≤ 1 :=
  Iff.rfl

/-- A finite simple graph `G` is *thin at `α`* if every irreducible subconstituent module with
respect to `α` is thin. -/
@[expose] def IsThinAt (G : SimpleGraph V) (α : V) : Prop :=
  ∀ W : Submodule ℂ (V → ℂ),
    IsIrreducibleSubconstituentModule G α W → IsThinSubconstituentModule G α W

/-- Definitional expansion of `SimpleGraph.IsThinAt`. -/
theorem isThinAt_def (G : SimpleGraph V) (α : V) :
    IsThinAt G α ↔
      ∀ W : Submodule ℂ (V → ℂ),
        IsIrreducibleSubconstituentModule G α W → IsThinSubconstituentModule G α W :=
  Iff.rfl

end SubconstituentAlgebra

end SimpleGraph
