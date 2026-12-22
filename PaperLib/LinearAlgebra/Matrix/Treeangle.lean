module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Treediagonal Matrices, the Treeangle Property, and Klein's Inversion Formulas

This module develops the general theory of $\Gamma$-treediagonal matrices, the $\Gamma$-treeangle
property on a finite tree $\Gamma$, the path-specialized triangle property and pentadiagonal
matrices, Barrett's singularity criterion, Klein's direct and converse inversion theorems for
treeangle and treediagonal matrices, and block-diagonal and permutation equivariance for the
Moore–Penrose pseudoinverse `Matrix.pinv`.

## Main declarations

* `Matrix.IsWeaklyTreediagonal`, `Matrix.IsTreediagonal`,
  `Matrix.IsWeaklyTreediagonal.diagonal_mul_mul_diagonal`,
  `Matrix.IsTreediagonal.diagonal_mul_mul_diagonal`: off-edge sparsity and edge nonvanishing
  relative to a simple graph `Γ`, invariance under transposition, and diagonal scaling.
* `Matrix.HasTreeangle`, `Matrix.hasTreeangle_iff_uniquePath`, `Matrix.hasTreeangle_iff_dist`,
  `Matrix.hasTreeangle_transpose_iff`, `Matrix.HasTreeangle.induce`: the `Γ`-treeangle property
  `A i j * A k k = A i k * A k j` along simple paths.
* `Matrix.HasTriangleProperty`, `Matrix.HasTriangleProperty.hasTreeangle_pathGraph`,
  `Matrix.HasTreeangle.hasTriangleProperty_of_pathGraph`,
  `Matrix.HasTriangleProperty.submatrix_strictMono`,
  `Matrix.HasTriangleProperty.det_eq_zero_of_minor_eq_zero`,
  `Matrix.HasTriangleProperty.not_isUnit_of_minor_eq_zero`: the triangle property on `Fin n`,
  principal-submatrix inheritance, and Barrett's singularity criterion.
* `Matrix.IsPentadiagonal`, `Matrix.IsTridiagonal.isPentadiagonal`,
  `Matrix.isPentadiagonal_transpose_iff`: pentadiagonal matrices on `Fin n`.
* `Matrix.HasTreeangle.pairMinor_ne_zero_of_adj_of_isUnit`,
  `Matrix.HasTreeangle.inv_apply_of_not_adj`, `Matrix.HasTreeangle.inv_apply_of_adj`,
  `Matrix.HasTreeangle.inv_apply_self_of_degree_eq_one`,
  `Matrix.HasTreeangle.inv_apply_self_of_two_le_degree`,
  `Matrix.HasTreeangle.isWeaklyTreediagonal_inv`, `Matrix.HasTreeangle.isTreediagonal_inv`:
  Klein's direct inversion theorem for nonsingular treeangle matrices.
* `Matrix.IsWeaklyTreediagonal.hasTreeangle_inv`, `Matrix.IsTreediagonal.hasTreeangle_inv`:
  Klein's converse theorem for nonsingular treediagonal matrices.
* `Matrix.pinv_fromBlocks_diag`, `Matrix.pinv_submatrix_bijective`: block-diagonal and
  permutation equivariance of `Matrix.pinv`.

## References

* A. M. Encinas, K. Kranthi Priya, K. C. Sivakumar, *Graphs of Moore-Penrose inverse of matrices
  possessing the treeangle property*, arXiv:2609.25983 (2026) (source licensed under CC0 1.0).
-/

public section

open SimpleGraph

namespace Matrix

/-! ### 1. Weakly treediagonal and treediagonal matrices -/

section Treediagonal

variable {V R : Type*}

/-- A square matrix `A : Matrix V V R` is *weakly `Γ`-treediagonal* when every off-diagonal
entry `(i, j)` with `i ≠ j` and `¬ Γ.Adj i j` vanishes. -/
def IsWeaklyTreediagonal [Zero R] (Γ : SimpleGraph V) (A : Matrix V V R) : Prop :=
  ∀ i j : V, i ≠ j → ¬ Γ.Adj i j → A i j = 0

/-- Definitional expansion of `Matrix.IsWeaklyTreediagonal`. -/
theorem isWeaklyTreediagonal_def [Zero R] (Γ : SimpleGraph V) (A : Matrix V V R) :
    A.IsWeaklyTreediagonal Γ ↔ ∀ i j : V, i ≠ j → ¬ Γ.Adj i j → A i j = 0 :=
  Iff.rfl

/-- Characterization of `Matrix.IsWeaklyTreediagonal`. -/
@[grind =]
theorem isWeaklyTreediagonal_iff [Zero R] {Γ : SimpleGraph V} {A : Matrix V V R} :
    A.IsWeaklyTreediagonal Γ ↔ ∀ i j : V, i ≠ j → ¬ Γ.Adj i j → A i j = 0 :=
  Iff.rfl

/-- Transposition preserves weak `Γ`-treediagonality. -/
@[simp, grind =]
theorem isWeaklyTreediagonal_transpose_iff [Zero R] {Γ : SimpleGraph V} {A : Matrix V V R} :
    Aᵀ.IsWeaklyTreediagonal Γ ↔ A.IsWeaklyTreediagonal Γ := by
  refine ⟨fun h i j hij hnot ↦ ?_, fun h i j hij hnot ↦ ?_⟩
  · exact h j i hij.symm (fun hadj ↦ hnot hadj.symm)
  · exact h j i hij.symm (fun hadj ↦ hnot hadj.symm)

/-- A square matrix `A : Matrix V V R` is *`Γ`-treediagonal* when it is weakly `Γ`-treediagonal
and every edge `{i, j}` of `Γ` has at least one nonzero entry `A i j ≠ 0` or `A j i ≠ 0`. -/
def IsTreediagonal [Zero R] (Γ : SimpleGraph V) (A : Matrix V V R) : Prop :=
  A.IsWeaklyTreediagonal Γ ∧ ∀ i j : V, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0

/-- Definitional expansion of `Matrix.IsTreediagonal`. -/
theorem isTreediagonal_def [Zero R] (Γ : SimpleGraph V) (A : Matrix V V R) :
    A.IsTreediagonal Γ ↔
      A.IsWeaklyTreediagonal Γ ∧ ∀ i j : V, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0 :=
  Iff.rfl

/-- Characterization of `Matrix.IsTreediagonal`. -/
@[grind =]
theorem isTreediagonal_iff [Zero R] {Γ : SimpleGraph V} {A : Matrix V V R} :
    A.IsTreediagonal Γ ↔
      A.IsWeaklyTreediagonal Γ ∧ ∀ i j : V, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0 :=
  Iff.rfl

/-- Every `Γ`-treediagonal matrix is weakly `Γ`-treediagonal. -/
theorem IsTreediagonal.isWeaklyTreediagonal [Zero R] {Γ : SimpleGraph V} {A : Matrix V V R}
    (hA : A.IsTreediagonal Γ) : A.IsWeaklyTreediagonal Γ :=
  hA.1

/-- Transposition preserves `Γ`-treediagonality. -/
@[simp, grind =]
theorem isTreediagonal_transpose_iff [Zero R] {Γ : SimpleGraph V} {A : Matrix V V R} :
    Aᵀ.IsTreediagonal Γ ↔ A.IsTreediagonal Γ := by
  simp only [isTreediagonal_iff, isWeaklyTreediagonal_transpose_iff, transpose_apply]
  refine and_congr_right fun _ ↦
    ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩

/-- Diagonal scaling preserves weak `Γ`-treediagonality over any semiring. -/
theorem IsWeaklyTreediagonal.diagonal_mul_mul_diagonal [Fintype V] [DecidableEq V] [Semiring R]
    {Γ : SimpleGraph V} {A : Matrix V V R} (hA : A.IsWeaklyTreediagonal Γ) (d₁ d₂ : V → R) :
    (diagonal d₁ * A * diagonal d₂).IsWeaklyTreediagonal Γ := by
  intro i j hij hnot
  simp [hA i j hij hnot]

/-- Two-sided scaling by invertible diagonal matrices preserves `Γ`-treediagonality over any
semiring. -/
theorem IsTreediagonal.diagonal_mul_mul_diagonal [Fintype V] [DecidableEq V] [Semiring R]
    {Γ : SimpleGraph V} {A : Matrix V V R} (hA : A.IsTreediagonal Γ) {d₁ d₂ : V → R}
    (hd₁ : ∀ i, IsUnit (d₁ i)) (hd₂ : ∀ i, IsUnit (d₂ i)) :
    (diagonal d₁ * A * diagonal d₂).IsTreediagonal Γ := by
  refine ⟨hA.isWeaklyTreediagonal.diagonal_mul_mul_diagonal d₁ d₂, fun i j hij ↦ ?_⟩
  rcases hA.2 i j hij with hne | hne
  · left
    simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    intro hzero
    exact hne ((hd₁ i).mul_right_eq_zero.mp ((hd₂ j).mul_left_eq_zero.mp hzero))
  · right
    simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    intro hzero
    exact hne ((hd₁ j).mul_right_eq_zero.mp ((hd₂ i).mul_left_eq_zero.mp hzero))

end Treediagonal

/-! ### 2. The treeangle property -/

section Treeangle

variable {V R : Type*}

/-- A square matrix `A : Matrix V V R` satisfies the *`Γ`-treeangle property* when
`A i j * A k k = A i k * A k j` for every simple path `p` from `i` to `j` in `Γ` and every
vertex `k` lying on `p`. -/
def HasTreeangle [Mul R] (Γ : SimpleGraph V) (A : Matrix V V R) : Prop :=
  ∀ ⦃i j k : V⦄ (p : Γ.Walk i j), p.IsPath → k ∈ p.support → A i j * A k k = A i k * A k j

/-- Definitional expansion of `Matrix.HasTreeangle`. -/
theorem hasTreeangle_def [Mul R] (Γ : SimpleGraph V) (A : Matrix V V R) :
    A.HasTreeangle Γ ↔
      ∀ ⦃i j k : V⦄ (p : Γ.Walk i j), p.IsPath → k ∈ p.support → A i j * A k k = A i k * A k j :=
  Iff.rfl

/-- In a tree `Γ`, `A.HasTreeangle Γ` holds iff `A i j * A k k = A i k * A k j` for every
vertex `k` on the unique geodesic path `hΓ.uniquePath i j`. -/
theorem hasTreeangle_iff_uniquePath [Mul R] {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    {A : Matrix V V R} :
    A.HasTreeangle Γ ↔
      ∀ i j k : V, k ∈ (hΓ.uniquePath i j).support → A i j * A k k = A i k * A k j := by
  refine ⟨fun h i j k hk ↦ h (hΓ.uniquePath i j) (hΓ.uniquePath_isPath i j) hk, ?_⟩
  intro h i j k p hp hk
  rw [hΓ.uniquePath_eq_of_isPath hp] at hk
  exact h i j k hk

/-- In a tree `Γ`, `A.HasTreeangle Γ` holds iff `A i j * A k k = A i k * A k j` whenever
`Γ.dist i k + Γ.dist k j = Γ.dist i j`. -/
@[simp, grind =]
theorem hasTreeangle_iff_dist [Mul R] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {A : Matrix V V R} :
    A.HasTreeangle Γ ↔
      ∀ i j k : V, Γ.dist i k + Γ.dist k j = Γ.dist i j → A i j * A k k = A i k * A k j := by
  rw [hasTreeangle_iff_uniquePath hΓ]
  refine ⟨fun h i j k hk ↦ h i j k (hΓ.isAncestor_iff_dist_add_dist_eq.mpr hk),
    fun h i j k hk ↦ h i j k (hΓ.isAncestor_iff_dist_add_dist_eq.mp hk)⟩

/-- Over a commutative monoid, transposition preserves the `Γ`-treeangle property. -/
@[simp, grind =]
theorem hasTreeangle_transpose_iff [CommMonoid R] {Γ : SimpleGraph V} {A : Matrix V V R} :
    Aᵀ.HasTreeangle Γ ↔ A.HasTreeangle Γ := by
  refine ⟨fun h i j k p hp hk ↦ ?_, fun h i j k p hp hk ↦ ?_⟩
  · have hrev := h p.reverse hp.reverse (by simpa using hk)
    simpa [mul_comm] using hrev
  · have hrev := h p.reverse hp.reverse (by simpa using hk)
    simpa [mul_comm] using hrev

/-- Principal submatrices inherit the treeangle property with respect to induced subgraphs. -/
theorem HasTreeangle.induce [Mul R] {Γ : SimpleGraph V} {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (S : Set V) :
    (A.submatrix Subtype.val Subtype.val).HasTreeangle (Γ.induce S) := by
  intro i j k p hp hk
  let f : Γ.induce S →g Γ := (Embedding.induce (G := Γ) S).toHom
  let p' : Γ.Walk (f i) (f j) := p.map f
  have hp' : p'.IsPath := hp.map (Embedding.induce (G := Γ) S).injective
  have hk' : f k ∈ p'.support := by
    rw [show p'.support = p.support.map f from Walk.support_map f p]
    exact List.mem_map_of_mem hk
  exact hA p' hp' hk'

end Treeangle

/-! ### 3. The triangle property, pentadiagonal matrices, and Barrett's criterion -/

section TriangleAndPentadiagonal

variable {R : Type*}

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` over a division ring `R` has the *triangle
property* if `n > 2`, every interior diagonal entry `A k k` (`0 < k < n - 1`) is nonzero, and
`A i j = A i k * A k j / A k k` whenever `i < k < j` or `j < k < i`. -/
def HasTriangleProperty [DivisionRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  2 < n ∧
    (∀ k : Fin n, 0 < (k : ℕ) → (k : ℕ) + 1 < n → A k k ≠ 0) ∧
    (∀ i k j : Fin n, ((i < k ∧ k < j) ∨ (j < k ∧ k < i)) → A i j = A i k * A k j / A k k)

/-- Definitional expansion of `Matrix.HasTriangleProperty`. -/
theorem hasTriangleProperty_def [DivisionRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.HasTriangleProperty ↔
      2 < n ∧
        (∀ k : Fin n, 0 < (k : ℕ) → (k : ℕ) + 1 < n → A k k ≠ 0) ∧
        (∀ i k j : Fin n, ((i < k ∧ k < j) ∨ (j < k ∧ k < i)) → A i j = A i k * A k j / A k k) :=
  Iff.rfl

/-- Characterization of `Matrix.HasTriangleProperty`. -/
@[grind =]
theorem hasTriangleProperty_iff [DivisionRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.HasTriangleProperty ↔
      2 < n ∧
        (∀ k : Fin n, 0 < (k : ℕ) → (k : ℕ) + 1 < n → A k k ≠ 0) ∧
        (∀ i k j : Fin n, ((i < k ∧ k < j) ∨ (j < k ∧ k < i)) → A i j = A i k * A k j / A k k) :=
  Iff.rfl

private lemma lt_of_walk_pathGraph_notMem {n : ℕ} {i : Fin n} :
    ∀ {u v : Fin n} (q : (pathGraph n).Walk u v), i ∉ q.support → u < i →
      ∀ w ∈ q.support, w < i
  | u, _, .nil, _, hu, w, hw => by
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | u, _, .cons (v := b) hub q, hnot, hu, w, hw => by
    have hnot_q : i ∉ q.support := fun h ↦ hnot (List.mem_cons_of_mem u h)
    have hbi : b ≠ i := fun h ↦ hnot_q (h ▸ q.start_mem_support)
    have hub_ord : (u : ℕ) + 1 = b ∨ (b : ℕ) + 1 = u := pathGraph_adj.mp hub
    have hbu_lt : b < i := Fin.lt_def.mpr (by
      have := Fin.lt_def.mp hu
      have := Fin.val_ne_of_ne hbi
      omega)
    rcases List.mem_cons.mp hw with rfl | hwq
    · exact hu
    · exact lt_of_walk_pathGraph_notMem q hnot_q hbu_lt w hwq

private lemma gt_of_walk_pathGraph_notMem {n : ℕ} {i : Fin n} :
    ∀ {u v : Fin n} (q : (pathGraph n).Walk u v), i ∉ q.support → i < u →
      ∀ w ∈ q.support, i < w
  | u, _, .nil, _, hu, w, hw => by
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | u, _, .cons (v := b) hub q, hnot, hu, w, hw => by
    have hnot_q : i ∉ q.support := fun h ↦ hnot (List.mem_cons_of_mem u h)
    have hbi : b ≠ i := fun h ↦ hnot_q (h ▸ q.start_mem_support)
    have hub_ord : (u : ℕ) + 1 = b ∨ (b : ℕ) + 1 = u := pathGraph_adj.mp hub
    have hbu_gt : i < b := Fin.lt_def.mpr (by
      have := Fin.lt_def.mp hu
      have := Fin.val_ne_of_ne hbi
      omega)
    rcases List.mem_cons.mp hw with rfl | hwq
    · exact hu
    · exact gt_of_walk_pathGraph_notMem q hnot_q hbu_gt w hwq

private lemma mem_support_pathGraph_between {n : ℕ} :
    ∀ {i j k : Fin n} {p : (pathGraph n).Walk i j}, p.IsPath → k ∈ p.support →
      (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i)
  | i, _, k, .nil, _, hk => by
    rw [Walk.support_nil, List.mem_singleton] at hk
    subst hk
    exact Or.inl ⟨le_rfl, le_rfl⟩
  | i, j, k, .cons (v := b) hab q, hp, hk => by
    rcases List.mem_cons.mp hk with hki | hmem
    · subst hki
      rcases le_total k j with hkj | hjk
      · exact Or.inl ⟨le_rfl, hkj⟩
      · exact Or.inr ⟨hjk, le_rfl⟩
    · have hnot : i ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hq : q.IsPath := hp.of_cons
      have hab_ord : (i : ℕ) + 1 = b ∨ (b : ℕ) + 1 = i := pathGraph_adj.mp hab
      have hne : b ≠ i := hab.ne'
      rcases mem_support_pathGraph_between hq hmem with ⟨hbk, hkj⟩ | ⟨hjk, hkb⟩
      · rcases lt_or_gt_of_ne hne with hbi | hib
        · have hj_lt : j < i := lt_of_walk_pathGraph_notMem q hnot hbi j q.end_mem_support
          have hk_lt : k < i := lt_of_walk_pathGraph_notMem q hnot hbi k hmem
          have h1 := Fin.le_def.mp hbk; have h2 := Fin.le_def.mp hkj
          have h3 := Fin.lt_def.mp hj_lt; have h4 := Fin.lt_def.mp hk_lt
          exact Or.inr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
        · exact Or.inl ⟨le_trans hib.le hbk, hkj⟩
      · rcases lt_or_gt_of_ne hne with hbi | hib
        · exact Or.inr ⟨hjk, le_trans hkb hbi.le⟩
        · have hj_gt : i < j := gt_of_walk_pathGraph_notMem q hnot hib j q.end_mem_support
          have hk_gt : i < k := gt_of_walk_pathGraph_notMem q hnot hib k hmem
          have h1 := Fin.le_def.mp hjk; have h2 := Fin.le_def.mp hkb
          have h3 := Fin.lt_def.mp hj_gt; have h4 := Fin.lt_def.mp hk_gt
          exact Or.inl ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩

/-- Every matrix over a field satisfying the triangle property satisfies the `pathGraph n`-treeangle
property. -/
theorem HasTriangleProperty.hasTreeangle_pathGraph [Field R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) :
    A.HasTreeangle (pathGraph n) := by
  intro i j k p hp hk
  rcases mem_support_pathGraph_between hp hk with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
  · rcases eq_or_lt_of_le hik with rfl | hik_lt
    · exact mul_comm _ _
    · rcases eq_or_lt_of_le hkj with rfl | hkj_lt
      · rfl
      · have hne : A k k ≠ 0 := hA.2.1 k (by omega) (by omega)
        rw [hA.2.2 i k j (Or.inl ⟨hik_lt, hkj_lt⟩), div_mul_cancel₀ _ hne]
  · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
    · rfl
    · rcases eq_or_lt_of_le hki with rfl | hki_lt
      · exact mul_comm _ _
      · have hne : A k k ≠ 0 := hA.2.1 k (by omega) (by omega)
        rw [hA.2.2 i k j (Or.inr ⟨hjk_lt, hki_lt⟩), div_mul_cancel₀ _ hne]

private lemma mem_walk_pathGraph_of_le {n : ℕ} {i k : Fin n} (hik : i ≤ k) :
    ∃ p : (pathGraph n).Walk i k, p.IsPath ∧ ∀ v ∈ p.support, i ≤ v ∧ v ≤ k := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (i : ℕ) + d = k := ⟨(k : ℕ) - i, by omega⟩
  induction d generalizing i with
  | zero =>
    have : i = k := Fin.ext (by omega)
    subst this
    exact ⟨Walk.nil, Walk.IsPath.nil, fun v hv ↦ by simp_all⟩
  | succ d ih =>
    have hi_lt : (i : ℕ) + 1 < n := by omega
    let i' : Fin n := ⟨(i : ℕ) + 1, hi_lt⟩
    have hii' : (pathGraph n).Adj i i' := pathGraph_adj.mpr (Or.inl rfl)
    have hi'_val : (i' : ℕ) = (i : ℕ) + 1 := rfl
    obtain ⟨q, hq_path, hq_bnd⟩ := ih (Fin.le_def.mpr (by rw [hi'_val]; omega))
      (by rw [hi'_val]; omega)
    have hi_not : i ∉ q.support := fun hmem ↦ by
      have := Fin.le_def.mp (hq_bnd i hmem).1
      rw [hi'_val] at this
      omega
    refine ⟨Walk.cons hii' q, hq_path.cons hi_not, fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hvq
    · exact ⟨le_rfl, hik⟩
    · have := hq_bnd v hvq
      exact ⟨le_trans (Fin.le_def.mpr (by rw [hi'_val]; omega)) this.1, this.2⟩

private lemma append_isPath_of_inter_eq {V : Type*} {G : SimpleGraph V} {u k v : V}
    {p₁ : G.Walk u k} {p₂ : G.Walk k v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ w ∈ p₁.support, w ∈ p₂.support → w = k) :
    (p₁.append p₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine hp₁.support_nodup.append hp₂.support_nodup.tail (fun w hw₁ hw₂ ↦ ?_)
  have heq := hdisj w hw₁ (List.mem_of_mem_tail hw₂)
  subst heq
  have hhead : p₂.support = w :: p₂.support.tail := by
    cases p₂ with
    | nil => simp at hw₂
    | cons _ _ => rfl
  have hnodup := hp₂.support_nodup
  rw [hhead] at hnodup
  exact (List.nodup_cons.mp hnodup).1 hw₂

/-- Conversely, a matrix of order `n > 2` over a division ring with the `pathGraph n`-treeangle
property and nonzero interior diagonal entries satisfies the triangle property. -/
theorem HasTreeangle.hasTriangleProperty_of_pathGraph [DivisionRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hn : 2 < n) (hA : A.HasTreeangle (pathGraph n))
    (hdiag : ∀ k : Fin n, 0 < (k : ℕ) → (k : ℕ) + 1 < n → A k k ≠ 0) :
    A.HasTriangleProperty := by
  refine ⟨hn, hdiag, fun i k j hord ↦ ?_⟩
  rcases hord with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
  · have hne : A k k ≠ 0 := hdiag k (by omega) (by omega)
    obtain ⟨p₁, hp₁, hp₁_bnd⟩ := mem_walk_pathGraph_of_le hik.le
    obtain ⟨p₂, hp₂, hp₂_bnd⟩ := mem_walk_pathGraph_of_le hkj.le
    have hpath := append_isPath_of_inter_eq hp₁ hp₂ fun v hv₁ hv₂ ↦
      le_antisymm (hp₁_bnd v hv₁).2 (hp₂_bnd v hv₂).1
    have hk_mem : k ∈ (p₁.append p₂).support :=
      (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
    exact eq_div_of_mul_eq hne (hA (p₁.append p₂) hpath hk_mem)
  · have hne : A k k ≠ 0 := hdiag k (by omega) (by omega)
    obtain ⟨p₁, hp₁, hp₁_bnd⟩ := mem_walk_pathGraph_of_le hjk.le
    obtain ⟨p₂, hp₂, hp₂_bnd⟩ := mem_walk_pathGraph_of_le hki.le
    have hpath := append_isPath_of_inter_eq hp₁ hp₂ fun v hv₁ hv₂ ↦
      le_antisymm (hp₁_bnd v hv₁).2 (hp₂_bnd v hv₂).1
    have hk_mem : k ∈ (p₁.append p₂).reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff]
      exact Or.inl p₁.end_mem_support
    exact eq_div_of_mul_eq hne (hA (p₁.append p₂).reverse hpath.reverse hk_mem)

/-- Every principal submatrix of order `m > 2` of a matrix with the triangle property also has the
triangle property. -/
theorem HasTriangleProperty.submatrix_strictMono [DivisionRing R] {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) (hm : 2 < m)
    {f : Fin m → Fin n} (hf : StrictMono f) :
    (A.submatrix f f).HasTriangleProperty := by
  refine ⟨hm, fun k hk0 hkm ↦ ?_, fun i k j hord ↦ ?_⟩
  · have hk_gt0 : (⟨0, by omega⟩ : Fin m) < k := Fin.lt_def.mpr hk0
    have hfk0 : 0 < (f k : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp (hf hk_gt0))
    have hk_lt_last : k < ⟨m - 1, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
    have hflt := Fin.lt_def.mp (hf hk_lt_last)
    have hflast : (f ⟨m - 1, by omega⟩ : ℕ) < n := Fin.isLt _
    exact hA.2.1 (f k) hfk0 (by omega)
  · rcases hord with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
    · exact hA.2.2 (f i) (f k) (f j) (Or.inl ⟨hf hik, hf hkj⟩)
    · exact hA.2.2 (f i) (f k) (f j) (Or.inr ⟨hf hjk, hf hki⟩)

/-- **Barrett's singularity criterion**: if `A : Matrix (Fin n) (Fin n) R` over a field `R` has the
triangle property and `A i₀ i₀ * A i₁ i₁ - A i₀ i₁ * A i₁ i₀ = 0` for adjacent indices
`i₁ = i₀ + 1`, then `A.det = 0`. -/
theorem HasTriangleProperty.det_eq_zero_of_minor_eq_zero [Field R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) {i₀ i₁ : Fin n}
    (hsucc : (i₁ : ℕ) = (i₀ : ℕ) + 1)
    (hmin : A i₀ i₀ * A i₁ i₁ - A i₀ i₁ * A i₁ i₀ = 0) :
    A.det = 0 := by
  have hn : 2 < n := hA.1
  have hne : i₀ ≠ i₁ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  have hlt : i₀ < i₁ := Fin.lt_def.mpr (by omega)
  have hmul_eq : A i₀ i₀ * A i₁ i₁ = A i₀ i₁ * A i₁ i₀ := sub_eq_zero.mp hmin
  have hnot_unit : ¬ IsUnit A := by
    intro hunit
    have hinj := (Matrix.vecMul_injective_iff_isUnit (A := A)).mpr hunit
    by_cases hi₁ : (i₁ : ℕ) + 1 < n
    · have hdiag : A i₁ i₁ ≠ 0 := hA.2.1 i₁ (by omega) hi₁
      let v : Fin n → R := fun r ↦ if r = i₀ then A i₁ i₁ else if r = i₁ then -A i₀ i₁ else 0
      have hv0 : v ᵥ* A = 0 := by
        ext j
        simp only [vecMul, dotProduct, v, Pi.zero_apply]
        have hsum : ∑ x : Fin n, (if x = i₀ then A i₁ i₁ else
            if x = i₁ then -A i₀ i₁ else 0) * A x j =
            A i₁ i₁ * A i₀ j - A i₀ i₁ * A i₁ j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
          have htail : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
              (if x = i₀ then A i₁ i₁ else if x = i₁ then -A i₀ i₁ else 0) * A x j = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
              have hx0' := (Finset.mem_erase.mp hx0).1
              simp [hx0', hx1]
          rw [htail, add_zero]
          simp [hne.symm, sub_eq_add_neg]
        rw [hsum]
        rcases lt_trichotomy j i₀ with hj_lt | rfl | hj_gt
        · have hi₀_pos : 0 < (i₀ : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hj_lt
          have hi₀_diag : A i₀ i₀ ≠ 0 := hA.2.1 i₀ hi₀_pos (by omega)
          have htri := (eq_div_iff hi₀_diag).mp (hA.2.2 i₁ i₀ j (Or.inr ⟨hj_lt, hlt⟩))
          apply mul_left_cancel₀ hi₀_diag
          calc A i₀ i₀ * (A i₁ i₁ * A i₀ j - A i₀ i₁ * A i₁ j)
              = (A i₀ i₀ * A i₁ i₁) * A i₀ j - A i₀ i₁ * (A i₁ j * A i₀ i₀) := by ring
            _ = (A i₀ i₁ * A i₁ i₀) * A i₀ j - A i₀ i₁ * (A i₁ i₀ * A i₀ j) := by rw [hmul_eq, htri]
            _ = 0 := by ring
            _ = A i₀ i₀ * 0 := by ring
        · rw [sub_eq_zero, mul_comm (A i₁ i₁)]; exact hmul_eq
        · rcases lt_trichotomy j i₁ with hj_lt' | rfl | hj_gt'
          · exfalso; have : (j : ℕ) < i₁ := hj_lt'; have : (i₀ : ℕ) < j := hj_gt; omega
          · ring
          · have htri := (eq_div_iff hdiag).mp (hA.2.2 i₀ i₁ j (Or.inl ⟨hlt, hj_gt'⟩))
            rw [sub_eq_zero, mul_comm (A i₁ i₁), htri]
      have hv_ne : v ≠ 0 := fun h ↦ hdiag (by simpa [v] using congrFun h i₀)
      have hv_zero : v = 0 := hinj (by simpa using hv0)
      exact hv_ne hv_zero
    · have hi₀_pos : 0 < (i₀ : ℕ) := by omega
      have hdiag : A i₀ i₀ ≠ 0 := hA.2.1 i₀ hi₀_pos (by omega)
      let v : Fin n → R := fun r ↦ if r = i₀ then -A i₁ i₀ else if r = i₁ then A i₀ i₀ else 0
      have hv0 : v ᵥ* A = 0 := by
        ext j
        simp only [vecMul, dotProduct, v, Pi.zero_apply]
        have hsum : ∑ x : Fin n, (if x = i₀ then -A i₁ i₀ else
            if x = i₁ then A i₀ i₀ else 0) * A x j =
            A i₀ i₀ * A i₁ j - A i₁ i₀ * A i₀ j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
          have htail : ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
              (if x = i₀ then -A i₁ i₀ else if x = i₁ then A i₀ i₀ else 0) * A x j = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
              have hx0' := (Finset.mem_erase.mp hx0).1
              simp [hx0', hx1]
          rw [htail, add_zero]
          simp [hne.symm, sub_eq_add_neg, add_comm]
        rw [hsum]
        rcases lt_trichotomy j i₀ with hj_lt | rfl | hj_gt
        · have htri := (eq_div_iff hdiag).mp (hA.2.2 i₁ i₀ j (Or.inr ⟨hj_lt, hlt⟩))
          rw [sub_eq_zero, mul_comm (A i₀ i₀), htri]
        · ring
        · rcases lt_trichotomy j i₁ with hj_lt' | rfl | hj_gt'
          · exfalso; have : (j : ℕ) < i₁ := hj_lt'; have : (i₀ : ℕ) < j := hj_gt; omega
          · rw [sub_eq_zero, mul_comm (A j i₀)]; exact hmul_eq
          · exfalso; have : (j : ℕ) < n := j.isLt; omega
      have hv_ne : v ≠ 0 := fun h ↦ hdiag (by simpa [v, hne.symm] using congrFun h i₁)
      have hv_zero : v = 0 := hinj (by simpa using hv0)
      exact hv_ne hv_zero
  by_contra hdet
  exact hnot_unit ((isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))

/-- Over a field, a matrix with the triangle property and a vanishing adjacent `2 × 2` principal
minor is not a unit. -/
theorem HasTriangleProperty.not_isUnit_of_minor_eq_zero [Field R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.HasTriangleProperty) {i₀ i₁ : Fin n}
    (hsucc : (i₁ : ℕ) = (i₀ : ℕ) + 1)
    (hmin : A i₀ i₀ * A i₁ i₁ - A i₀ i₁ * A i₁ i₀ = 0) :
    ¬ IsUnit A := by
  intro hunit
  exact ((isUnit_iff_isUnit_det A).mp hunit).ne_zero
    (hA.det_eq_zero_of_minor_eq_zero hsucc hmin)

/-- A square `n × n` matrix `A : Matrix (Fin n) (Fin n) R` is *pentadiagonal* when every entry
more than two steps away from the main diagonal vanishes (`(i : ℕ) + 2 < j` or `(j : ℕ) + 2 < i`
implies `A i j = 0`). -/
def IsPentadiagonal [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0

/-- Definitional expansion of `Matrix.IsPentadiagonal`. -/
theorem isPentadiagonal_def [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsPentadiagonal ↔ ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0 :=
  Iff.rfl

/-- Pointwise characterization of `Matrix.IsPentadiagonal`. -/
@[grind =]
theorem isPentadiagonal_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsPentadiagonal ↔ ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0 :=
  Iff.rfl

/-- Every tridiagonal matrix is pentadiagonal. -/
theorem IsTridiagonal.isPentadiagonal [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) : A.IsPentadiagonal := by
  intro i j hij
  exact hA i j (by omega)

/-- Transposition preserves pentadiagonality. -/
@[simp, grind =]
theorem isPentadiagonal_transpose_iff [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    Aᵀ.IsPentadiagonal ↔ A.IsPentadiagonal :=
  ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩

end TriangleAndPentadiagonal

/-! ### 4. Klein's direct and converse inversion theorems -/

section KleinDirect

variable {V R : Type*}

private lemma hasTreeangle_of_mem_bridgeReachSet {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    [Mul R] {A : Matrix V V R} (hA : A.HasTreeangle Γ) {i j u : V}
    (hij : Γ.Adj i j) (hu : u ∈ Γ.bridgeReachSet j i) :
    A i u * A j j = A i j * A j u := by
  rw [hΓ.bridgeReachSet_eq_sector hij, IsTree.mem_sector_iff] at hu
  exact hA (hΓ.uniquePath i u) (hΓ.uniquePath_isPath i u) hu

private lemma snd_mem_support_tail_of_not_nil {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {p : G.Walk u v}, ¬ p.Nil → p.snd ∈ p.support.tail
  | .nil, hp => (hp Walk.Nil.nil).elim
  | .cons _ _, _ => by simp [Walk.snd, Walk.support_cons]

private lemma one_lt_degree_of_mem_bridgeReachSet_ne {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
    [Fintype V] [DecidableRel Γ.Adj] {i j u : V} (hij : Γ.Adj i j)
    (hu : u ∈ Γ.bridgeReachSet j i) (hne : u ≠ j) :
    1 < Γ.degree j := by
  classical
  by_contra hle
  have hdeg_pos : 0 < Γ.degree j := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨i, (mem_neighborFinset Γ j i).mpr hij.symm⟩
  have hdeg1 : Γ.degree j = 1 := by omega
  have hnbr : Γ.neighborFinset j = {i} := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨w, hw⟩ := hdeg1
    have hiw : i ∈ ({w} : Finset V) := hw ▸ (mem_neighborFinset Γ j i).mpr hij.symm
    rw [Finset.mem_singleton] at hiw
    subst hiw
    exact hw
  let q := hΓ.uniquePath j u
  have hq_len : 0 < q.length := by
    have hpos := hΓ.connected.pos_dist_of_ne hne.symm
    rwa [← hΓ.uniquePath_length_eq_dist j u] at hpos
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr hq_len
  have hjsnd : q.snd ∈ Γ.neighborFinset j :=
    (mem_neighborFinset Γ j q.snd).mpr (q.adj_snd hq_not_nil)
  rw [hnbr, Finset.mem_singleton] at hjsnd
  have hi_mem_q : i ∈ q.support.tail := hjsnd ▸ snd_mem_support_tail_of_not_nil hq_not_nil
  have hj_mem : j ∈ (hΓ.uniquePath i u).support := by
    rw [hΓ.bridgeReachSet_eq_sector hij, IsTree.mem_sector_iff] at hu
    exact hu
  have happ := hΓ.uniquePath_append_of_mem_support hj_mem
  have hij_path : hΓ.uniquePath i j = Walk.cons hij Walk.nil :=
    (hΓ.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hij)).symm
  have hnodup := (hΓ.uniquePath_isPath i u).support_nodup
  simp only [← happ, hij_path, Walk.support_append, Walk.support_cons, Walk.support_nil,
    List.cons_append, List.nil_append] at hnodup
  exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem j hi_mem_q)

/-- **Klein's nonvanishing edge-minor lemma**: if `A` is invertible over a field `R`, satisfies the
`Γ`-treeangle property on a finite tree `Γ`, and has nonzero diagonal entries at all interior
vertices (`1 < Γ.degree v`), then `A i i * A j j - A i j * A j i ≠ 0` for every edge `Γ.Adj i j`. -/
theorem HasTreeangle.pairMinor_ne_zero_of_adj_of_isUnit [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) {i j : V} (hadj : Γ.Adj i j) :
    A i i * A j j - A i j * A j i ≠ 0 := by
  intro hzero
  have hmul : A i i * A j j = A i j * A j i := sub_eq_zero.mp hzero
  have hinj := (Matrix.vecMul_injective_iff_isUnit (A := A)).mpr hUnit
  have hne : i ≠ j := hadj.ne
  have hbr : Γ.IsBridge s(i, j) := hΓ.isBridge_of_adj hadj
  have hbr' : Γ.IsBridge s(j, i) := by rwa [Sym2.eq_swap]
  by_cases hjj : A j j ≠ 0
  · let v : V → R := fun w ↦ if w = i then A j j else if w = j then -A i j else 0
    have hv0 : v ᵥ* A = 0 := by
      ext u
      simp only [vecMul, dotProduct, v, Pi.zero_apply]
      have hsum : ∑ x : V, (if x = i then A j j else if x = j then -A i j else 0) * A x u =
          A j j * A i u - A i j * A j u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
        have htail : ∑ x ∈ (Finset.univ.erase i).erase j,
            (if x = i then A j j else if x = j then -A i j else 0) * A x u = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rcases Finset.mem_erase.mp hx with ⟨hxj, hxi⟩
            have hxi' := (Finset.mem_erase.mp hxi).1
            simp [hxi', hxj]
        rw [htail, add_zero]
        simp [hne.symm, sub_eq_add_neg]
      rw [hsum]
      by_cases hu_j : u = j
      · subst hu_j; ring
      · by_cases hu_i : u = i
        · subst hu_i; rw [mul_comm (A j j), hmul, sub_self]
        · by_cases hub : u ∈ Γ.bridgeReachSet j i
          · rw [sub_eq_zero, mul_comm (A j j)]
            exact hasTreeangle_of_mem_bridgeReachSet hΓ hA hadj hub
          · have hub' : u ∈ Γ.bridgeReachSet i j :=
              (hΓ.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' u).mpr hub
            have hii : A i i ≠ 0 :=
              hInt i (one_lt_degree_of_mem_bridgeReachSet_ne hΓ hadj.symm hub' hu_i)
            have htri := hasTreeangle_of_mem_bridgeReachSet hΓ hA hadj.symm hub'
            apply mul_left_cancel₀ hii
            calc A i i * (A j j * A i u - A i j * A j u)
                = (A i i * A j j) * A i u - A i j * (A j u * A i i) := by ring
              _ = (A i j * A j i) * A i u - A i j * (A j i * A i u) := by rw [hmul, htri]
              _ = A i i * 0 := by ring
    have hv_zero : v = 0 := hinj (by simpa using hv0)
    exact hjj (by simpa [v] using congrFun hv_zero i)
  · have hjj0 : A j j = 0 := not_not.mp hjj
    by_cases hii : A i i ≠ 0
    · let v : V → R := fun w ↦ if w = i then -A j i else if w = j then A i i else 0
      have hv0 : v ᵥ* A = 0 := by
        ext u
        simp only [vecMul, dotProduct, v, Pi.zero_apply]
        have hsum : ∑ x : V, (if x = i then -A j i else if x = j then A i i else 0) * A x u =
            A i i * A j u - A j i * A i u := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
          have htail : ∑ x ∈ (Finset.univ.erase i).erase j,
              (if x = i then -A j i else if x = j then A i i else 0) * A x u = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rcases Finset.mem_erase.mp hx with ⟨hxj, hxi⟩
              have hxi' := (Finset.mem_erase.mp hxi).1
              simp [hxi', hxj]
          rw [htail, add_zero]
          simp [hne.symm, sub_eq_add_neg, add_comm]
        rw [hsum]
        by_cases hu_i : u = i
        · subst hu_i; ring
        · by_cases hu_j : u = j
          · subst hu_j; rw [hmul, mul_comm (A i u), sub_self]
          · by_cases hub : u ∈ Γ.bridgeReachSet i j
            · rw [sub_eq_zero, mul_comm (A i i)]
              exact hasTreeangle_of_mem_bridgeReachSet hΓ hA hadj.symm hub
            · have hub' : u ∈ Γ.bridgeReachSet j i :=
                (hΓ.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr u).mpr hub
              have hjj' : A j j ≠ 0 :=
                hInt j (one_lt_degree_of_mem_bridgeReachSet_ne hΓ hadj hub' hu_j)
              exact (hjj' hjj0).elim
      have hv_zero : v = 0 := hinj (by simpa using hv0)
      exact hii (by simpa [v, hne.symm] using congrFun hv_zero j)
    · have hii0 : A i i = 0 := not_not.mp hii
      have hpair : ∀ u : V, u = i ∨ u = j := fun u ↦ by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hui, huj⟩
        by_cases hub : u ∈ Γ.bridgeReachSet j i
        · exact hjj (hInt j (one_lt_degree_of_mem_bridgeReachSet_ne hΓ hadj hub huj))
        · have hub' : u ∈ Γ.bridgeReachSet i j :=
            (hΓ.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' u).mpr hub
          exact hii (hInt i (one_lt_degree_of_mem_bridgeReachSet_ne hΓ hadj.symm hub' hui))
      have hprod0 : A i j * A j i = 0 := by rw [← hmul, hii0, zero_mul]
      rcases mul_eq_zero.mp hprod0 with hij0 | hji0
      · let v : V → R := fun w ↦ if w = i then 1 else 0
        have hv0 : v ᵥ* A = 0 := by
          ext u
          simp only [vecMul, dotProduct, v, Pi.zero_apply]
          have hsum : (∑ x : V, (if x = i then 1 else 0) * A x u) = A i u := by simp
          rw [hsum]
          rcases hpair u with rfl | rfl
          · exact hii0
          · exact hij0
        have hv_zero : v = 0 := hinj (by simpa using hv0)
        have hvi := congrFun hv_zero i
        simp [v] at hvi
      · let v : V → R := fun w ↦ if w = j then 1 else 0
        have hv0 : v ᵥ* A = 0 := by
          ext u
          simp only [vecMul, dotProduct, v, Pi.zero_apply]
          have hsum : (∑ x : V, (if x = j then 1 else 0) * A x u) = A j u := by simp
          rw [hsum]
          rcases hpair u with rfl | rfl
          · exact hji0
          · exact hjj0
        have hv_zero : v = 0 := hinj (by simpa using hv0)
        have hvj := congrFun hv_zero j
        simp [v] at hvj

private lemma exists_adj_of_degree_eq_one {Γ : SimpleGraph V} [Fintype V] [DecidableRel Γ.Adj]
    {i : V} (hdeg : Γ.degree i = 1) : ∃ k : V, Γ.Adj i k := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨k, hk⟩ := hdeg
  exact ⟨k, (mem_neighborFinset Γ i k).mp (hk ▸ Finset.mem_singleton_self k)⟩

private lemma neighborFinset_eq_singleton_of_adj_of_degree_eq_one {Γ : SimpleGraph V}
    [Fintype V] [DecidableRel Γ.Adj] {i k : V} (hdeg : Γ.degree i = 1) (hik : Γ.Adj i k) :
    Γ.neighborFinset i = {k} := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hmem : k ∈ ({w} : Finset V) := hw ▸ (mem_neighborFinset Γ i k).mpr hik
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact hw

private noncomputable def kleinInv [Field R] [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (A : Matrix V V R) : Matrix V V R :=
  fun i j ↦
    if i = j then
      if Γ.degree i = 0 then (A i i)⁻¹
      else if hdeg : Γ.degree i = 1 then
        let k := Classical.choose (exists_adj_of_degree_eq_one hdeg)
        A k k / (A i i * A k k - A i k * A k i)
      else (1 + ∑ k ∈ Γ.neighborFinset i,
        A i k * A k i / (A i i * A k k - A i k * A k i)) / A i i
    else if Γ.Adj i j then -A i j / (A i i * A j j - A i j * A j i)
    else 0

private lemma kleinInv_diag_of_degree_eq_one [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {A : Matrix V V R} {i k : V}
    (hdeg : Γ.degree i = 1) (hik : Γ.Adj i k) :
    kleinInv Γ A i i = A k k / (A i i * A k k - A i k * A k i) := by
  have hdeg0 : Γ.degree i ≠ 0 := by omega
  have hnbr := neighborFinset_eq_singleton_of_adj_of_degree_eq_one hdeg hik
  let k₀ := Classical.choose (exists_adj_of_degree_eq_one hdeg)
  have hik₀ : Γ.Adj i k₀ := Classical.choose_spec (exists_adj_of_degree_eq_one hdeg)
  have hk₀_eq : k₀ = k := by
    have hmem : k₀ ∈ Γ.neighborFinset i := (mem_neighborFinset Γ i k₀).mpr hik₀
    rwa [hnbr, Finset.mem_singleton] at hmem
  dsimp only [kleinInv]
  simp only [↓reduceIte, hdeg0]
  split_ifs
  change A k₀ k₀ / (A i i * A k₀ k₀ - A i k₀ * A k₀ i) = _
  rw [hk₀_eq]

private lemma kleinInv_mul_eq_one [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) :
    kleinInv Γ A * A = 1 := by
  ext i u
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsplit : ∑ m : V, kleinInv Γ A i m * A m u =
      kleinInv Γ A i i * A i u +
        ∑ k ∈ Γ.neighborFinset i, (-A i k / (A i i * A k k - A i k * A k i)) * A k u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_subset (s₁ := Γ.neighborFinset i) (s₂ := Finset.univ.erase i)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : Γ.Adj i k := (mem_neighborFinset Γ i k).mp hk
      have hki : i ≠ k := hik.ne
      simp [kleinInv, hki, hik]
    · intro k hk
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset Γ i k).mp hk).ne', Finset.mem_univ k⟩
    · intro k hk hknot
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hnot : ¬ Γ.Adj i k := fun hadj ↦ hknot ((mem_neighborFinset Γ i k).mpr hadj)
      simp [kleinInv, hki, hnot]
  rw [hsplit]
  by_cases hdeg0 : Γ.degree i = 0
  · have hnbr0 : Γ.neighborFinset i = ∅ := by
      rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree, hdeg0]
    have hui : u = i := by
      by_contra hne
      obtain ⟨p⟩ := hΓ.connected i u
      cases p with
      | nil => exact hne rfl
      | @cons _ b _ hab _ =>
        have : 0 < Γ.degree i := by
          rw [← card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨b, (mem_neighborFinset Γ i b).mpr hab⟩
        omega
    subst hui
    have huu : A u u ≠ 0 := by
      intro h0
      have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A)).mpr hUnit
      let v : V → R := fun w ↦ if w = u then 1 else 0
      have hv0 : A *ᵥ v = 0 := by
        ext r
        have hru : r = u := by
          by_contra hne
          obtain ⟨p⟩ := hΓ.connected u r
          cases p with
          | nil => exact hne rfl
          | @cons _ b _ hab _ =>
            have : 0 < Γ.degree u := by
              rw [← card_neighborFinset_eq_degree, Finset.card_pos]
              exact ⟨b, (mem_neighborFinset Γ u b).mpr hab⟩
            omega
        subst hru
        simp [mulVec, dotProduct, v, h0]
      have hv_zero : v = 0 := hinj (by simpa using hv0)
      have hvu := congrFun hv_zero u
      simp [v] at hvu
    simp [kleinInv, hdeg0, hnbr0, inv_mul_cancel₀ huu]
  · by_cases hdeg1 : Γ.degree i = 1
    · obtain ⟨k, hik⟩ := exists_adj_of_degree_eq_one hdeg1
      have hnbr : Γ.neighborFinset i = {k} :=
        neighborFinset_eq_singleton_of_adj_of_degree_eq_one hdeg1 hik
      have hmin : A i i * A k k - A i k * A k i ≠ 0 :=
        HasTreeangle.pairMinor_ne_zero_of_adj_of_isUnit hΓ hA hInt hUnit hik
      have hk_diag : kleinInv Γ A i i = A k k / (A i i * A k k - A i k * A k i) :=
        kleinInv_diag_of_degree_eq_one hdeg1 hik
      rw [hk_diag, hnbr, Finset.sum_singleton]
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte]
        have hcalc : A k k / (A u u * A k k - A u k * A k u) * A u u +
            (-A u k / (A u u * A k k - A u k * A k u)) * A k u =
            (A u u * A k k - A u k * A k u) / (A u u * A k k - A u k * A k u) := by ring
        rw [hcalc, div_self hmin]
      · have hne_iu : i ≠ u := fun h ↦ hui h.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hne_iu h).elim]
        by_cases huk : u = k
        · subst huk
          ring
        · have hu_compl : u ∈ ({i}ᶜ : Set V) := hui
          rw [← hΓ.biUnion_bridgeReachSet_neighborSet i] at hu_compl
          simp only [Set.mem_iUnion, mem_neighborSet] at hu_compl
          obtain ⟨y, hiy, huy⟩ := hu_compl
          have hyk : y = k := by
            have := (mem_neighborFinset Γ i y).mpr hiy
            rwa [hnbr, Finset.mem_singleton] at this
          subst hyk
          have htri := hasTreeangle_of_mem_bridgeReachSet hΓ hA hik huy
          have hcalc : A y y / (A i i * A y y - A i y * A y i) * A i u +
              (-A i y / (A i i * A y y - A i y * A y i)) * A y u =
              (A i u * A y y - A i y * A y u) / (A i i * A y y - A i y * A y i) := by ring
          rw [hcalc, htri, sub_self, zero_div]
    · have hi_int : 1 < Γ.degree i := by omega
      have hii : A i i ≠ 0 := hInt i hi_int
      have hdiag : kleinInv Γ A i i =
          (1 + ∑ k ∈ Γ.neighborFinset i, A i k * A k i / (A i i * A k k - A i k * A k i)) /
            A i i := by
        simp [kleinInv, hdeg0, hdeg1]
      rw [hdiag]
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte]
        have hsum_eq : (∑ k ∈ Γ.neighborFinset u,
            (-A u k / (A u u * A k k - A u k * A k u)) * A k u) =
            - ∑ k ∈ Γ.neighborFinset u, A u k * A k u / (A u u * A k k - A u k * A k u) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq, div_mul_cancel₀ _ hii]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hui h.symm).elim]
        have hu_compl : u ∈ ({i}ᶜ : Set V) := hui
        rw [← hΓ.biUnion_bridgeReachSet_neighborSet i] at hu_compl
        simp only [Set.mem_iUnion, mem_neighborSet] at hu_compl
        obtain ⟨k₀, hik₀, huk₀⟩ := hu_compl
        have hk₀_mem : k₀ ∈ Γ.neighborFinset i := (mem_neighborFinset Γ i k₀).mpr hik₀
        have hmin₀ : A i i * A k₀ k₀ - A i k₀ * A k₀ i ≠ 0 :=
          HasTreeangle.pairMinor_ne_zero_of_adj_of_isUnit hΓ hA hInt hUnit hik₀
        let S_rest := ∑ k ∈ (Γ.neighborFinset i).erase k₀,
          A i k * A k i / (A i i * A k k - A i k * A k i)
        have hsplit₁ : ∑ k ∈ Γ.neighborFinset i, A i k * A k i / (A i i * A k k - A i k * A k i) =
            A i k₀ * A k₀ i / (A i i * A k₀ k₀ - A i k₀ * A k₀ i) + S_rest :=
          (Finset.add_sum_erase (Γ.neighborFinset i) _ hk₀_mem).symm
        have hsplit₂ : ∑ k ∈ Γ.neighborFinset i,
            (-A i k / (A i i * A k k - A i k * A k i)) * A k u =
            (-A i k₀ / (A i i * A k₀ k₀ - A i k₀ * A k₀ i)) * A k₀ u +
              ∑ k ∈ (Γ.neighborFinset i).erase k₀,
                (-A i k / (A i i * A k k - A i k * A k i)) * A k u :=
          (Finset.add_sum_erase (Γ.neighborFinset i) _ hk₀_mem).symm
        have hcancel : ∑ k ∈ (Γ.neighborFinset i).erase k₀,
            (-A i k / (A i i * A k k - A i k * A k i)) * A k u = -(S_rest / A i i * A i u) := by
          simp only [S_rest, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkk₀ : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          have hik : Γ.Adj i k := (mem_neighborFinset Γ i k).mp (Finset.mem_erase.mp hk).2
          have hdist_ku : Γ.dist k u = Γ.dist k k₀ + Γ.dist k₀ u := by
            have h1 := hΓ.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hik hik₀ hkk₀
              (Γ.self_mem_bridgeReachSet k i) huk₀
            have h2 := (hΓ.dist_eq_two_of_mem_bridgeReachSet_neighbor hik hik₀ hkk₀).1
            rw [dist_self, zero_add] at h1
            omega
          have hdist_iu : Γ.dist i u = 1 + Γ.dist k₀ u := by
            have hk₀_mem_iu : k₀ ∈ (hΓ.uniquePath i u).support := by
              rw [hΓ.bridgeReachSet_eq_sector hik₀, IsTree.mem_sector_iff] at huk₀
              exact huk₀
            have hadd := hΓ.dist_add_dist_eq_of_mem_uniquePath_support hk₀_mem_iu
            rw [dist_eq_one_iff_adj.mpr hik₀] at hadd
            exact hadd.symm
          have hdist_ki : Γ.dist k i = 1 := dist_eq_one_iff_adj.mpr hik.symm
          have hdist_kk₀ : Γ.dist k k₀ = 2 :=
            (hΓ.dist_eq_two_of_mem_bridgeReachSet_neighbor hik hik₀ hkk₀).1
          have hdist_kiu : Γ.dist k i + Γ.dist i u = Γ.dist k u := by omega
          have htri := (hasTreeangle_iff_dist hΓ).mp hA k u i hdist_kiu
          have hku : A k u = A k i * A i u / A i i := eq_div_of_mul_eq hii htri
          rw [hku]
          ring
        rw [hsplit₁, hsplit₂, hcancel]
        have hred : ((1 + (A i k₀ * A k₀ i / (A i i * A k₀ k₀ - A i k₀ * A k₀ i) + S_rest)) /
            A i i) * A i u + ((-A i k₀ / (A i i * A k₀ k₀ - A i k₀ * A k₀ i)) * A k₀ u +
            -(S_rest / A i i * A i u)) =
            (A k₀ k₀ * A i u - A i k₀ * A k₀ u) / (A i i * A k₀ k₀ - A i k₀ * A k₀ i) := by
          field_simp [hii, hmin₀]
          ring
        rw [hred]
        by_cases huk₀_eq : u = k₀
        · subst huk₀_eq; simp [mul_comm]
        · have htri := hasTreeangle_of_mem_bridgeReachSet hΓ hA hik₀ huk₀
          rw [sub_eq_zero.mpr (by rw [mul_comm (A k₀ k₀)]; exact htri), zero_div]

private lemma inv_eq_kleinInv [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) :
    A⁻¹ = kleinInv Γ A := by
  have hmul : kleinInv Γ A * A = 1 := kleinInv_mul_eq_one hΓ hA hInt hUnit
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hUnit
  calc A⁻¹ = 1 * A⁻¹ := (Matrix.one_mul A⁻¹).symm
    _ = (kleinInv Γ A * A) * A⁻¹ := by rw [hmul]
    _ = kleinInv Γ A * (A * A⁻¹) := Matrix.mul_assoc _ _ _
    _ = kleinInv Γ A * 1 := by rw [A.mul_nonsing_inv hdet]
    _ = kleinInv Γ A := Matrix.mul_one _

/-- **Klein's direct theorem (off-diagonal zero entries)**: if `A` is invertible, satisfies the
`Γ`-treeangle property on a finite tree `Γ`, and has nonzero diagonal entries at interior vertices,
then `(A⁻¹) i j = 0` whenever `i ≠ j` and `¬ Γ.Adj i j`. -/
theorem HasTreeangle.inv_apply_of_not_adj [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) {i j : V} (hij : i ≠ j) (hnot : ¬ Γ.Adj i j) :
    A⁻¹ i j = 0 := by
  rw [inv_eq_kleinInv hΓ hA hInt hUnit]
  simp [kleinInv, hij, hnot]

/-- **Klein's direct theorem (edge entries)**: under the hypotheses of Klein's theorem,
`(A⁻¹) i j = -A i j / (A i i * A j j - A i j * A j i)` whenever `Γ.Adj i j`. -/
theorem HasTreeangle.inv_apply_of_adj [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) {i j : V} (hadj : Γ.Adj i j) :
    A⁻¹ i j = -A i j / (A i i * A j j - A i j * A j i) := by
  rw [inv_eq_kleinInv hΓ hA hInt hUnit]
  simp [kleinInv, hadj.ne, hadj]

/-- **Klein's direct theorem (pendant diagonal entries)**: under the hypotheses of Klein's theorem,
if `Γ.degree i = 1` and `Γ.Adj i k`, then `(A⁻¹) i i = A k k / (A i i * A k k - A i k * A k i)`. -/
theorem HasTreeangle.inv_apply_self_of_degree_eq_one [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) {i k : V} (hdeg : Γ.degree i = 1) (hik : Γ.Adj i k) :
    A⁻¹ i i = A k k / (A i i * A k k - A i k * A k i) := by
  rw [inv_eq_kleinInv hΓ hA hInt hUnit, kleinInv_diag_of_degree_eq_one hdeg hik]

/-- **Klein's direct theorem (interior diagonal entries)**: under the hypotheses of Klein's theorem,
if `2 ≤ Γ.degree i`, then
`(A⁻¹) i i = (1 + ∑ k ∈ Γ.neighborFinset i, A i k * A k i / (A i i * A k k - A i k * A k i)) /`
`A i i`. -/
theorem HasTreeangle.inv_apply_self_of_two_le_degree [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) {i : V} (hdeg : 2 ≤ Γ.degree i) :
    A⁻¹ i i = (1 + ∑ k ∈ Γ.neighborFinset i,
      A i k * A k i / (A i i * A k k - A i k * A k i)) / A i i := by
  rw [inv_eq_kleinInv hΓ hA hInt hUnit]
  have h0 : Γ.degree i ≠ 0 := by omega
  have h1 : Γ.degree i ≠ 1 := by omega
  simp [kleinInv, h0, h1]

/-- **Klein's direct theorem (weak treediagonality)**: the inverse of an invertible `Γ`-treeangle
matrix with nonzero interior diagonal entries is always weakly `Γ`-treediagonal. -/
theorem HasTreeangle.isWeaklyTreediagonal_inv [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) :
    A⁻¹.IsWeaklyTreediagonal Γ :=
  fun _ _ hij hnot ↦ hA.inv_apply_of_not_adj hΓ hInt hUnit hij hnot

/-- **Klein's direct theorem (strict treediagonality)**: if additionally every edge `{i, j}` of `Γ`
has `A i j ≠ 0 ∨ A j i ≠ 0`, then `A⁻¹` is strictly `Γ`-treediagonal. -/
theorem HasTreeangle.isTreediagonal_inv [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : V, 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit A) (hEdge : ∀ i j : V, Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    A⁻¹.IsTreediagonal Γ := by
  refine ⟨hA.isWeaklyTreediagonal_inv hΓ hInt hUnit, fun i j hadj ↦ ?_⟩
  rw [hA.inv_apply_of_adj hΓ hInt hUnit hadj, hA.inv_apply_of_adj hΓ hInt hUnit hadj.symm]
  have hmin : A i i * A j j - A i j * A j i ≠ 0 :=
    hA.pairMinor_ne_zero_of_adj_of_isUnit hΓ hInt hUnit hadj
  have hmin' : A j j * A i i - A j i * A i j ≠ 0 := by
    intro h; apply hmin; rw [mul_comm (A i i), mul_comm (A i j)]; exact h
  rcases hEdge i j hadj with hij | hji
  · left; exact div_ne_zero (neg_ne_zero.mpr hij) hmin
  · right; exact div_ne_zero (neg_ne_zero.mpr hji) hmin'

end KleinDirect

section KleinConverse

variable {V R : Type*}

/-- **Klein's converse theorem**: if `A` is invertible over a field `R` and weakly
`Γ`-treediagonal for a finite tree `Γ`, then `A⁻¹` satisfies the `Γ`-treeangle property. -/
theorem IsWeaklyTreediagonal.hasTreeangle_inv [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.IsWeaklyTreediagonal Γ) (hUnit : IsUnit A) :
    A⁻¹.HasTreeangle Γ := by
  classical
  intro i j k p hp hk
  by_cases hki : k = i
  · subst hki; exact mul_comm _ _
  by_cases hkj : k = j
  · subst hkj; rfl
  let H := Γ.induce ({k}ᶜ : Set V)
  let i' : ({k}ᶜ : Set V) := ⟨i, hki ∘ Eq.symm⟩
  let j' : ({k}ᶜ : Set V) := ⟨j, hkj ∘ Eq.symm⟩
  let S : Finset V :=
    Finset.univ.filter (fun w ↦ ∃ hwk : w ∈ ({k}ᶜ : Set V), H.Reachable i' ⟨w, hwk⟩)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki ∘ Eq.symm, Reachable.refl _⟩
  have hk_not_S : k ∉ S := by
    intro hkS
    obtain ⟨-, hkk, -⟩ := Finset.mem_filter.mp hkS
    exact hkk rfl
  have hj_not_S : j ∉ S := by
    intro hjS
    obtain ⟨-, hwk, hw⟩ := Finset.mem_filter.mp hjS
    obtain ⟨q⟩ := hw
    let f : H →g Γ := (Embedding.induce (G := Γ) ({k}ᶜ : Set V)).toHom
    let qPath := q.toPath
    let r : Γ.Walk (f i') (f ⟨j, hwk⟩) := qPath.val.map f
    have hr : r.IsPath := qPath.property.map (Embedding.induce (G := Γ) ({k}ᶜ : Set V)).injective
    have hr_eq : r = p := (hΓ.uniquePath_eq_of_isPath hr).trans (hΓ.uniquePath_eq_of_isPath hp).symm
    have hk_r : k ∈ r.support := hr_eq ▸ hk
    rw [show r.support = qPath.val.support.map f from Walk.support_map f qPath.val, List.mem_map]
      at hk_r
    obtain ⟨z, -, hzk⟩ := hk_r
    exact z.property hzk
  have hcut : ∀ u ∈ S, ∀ v : V, v ∉ insert k S → A u v = 0 := by
    intro u hu v hv
    have hvk : v ≠ k := fun h ↦ hv (h ▸ Finset.mem_insert_self k S)
    have hvS : v ∉ S := fun h ↦ hv (Finset.mem_insert_of_mem h)
    have huv : u ≠ v := fun h ↦ hvS (h ▸ hu)
    refine hA u v huv fun hadj ↦ hvS ?_
    obtain ⟨-, hu₀k, hu₀_mem⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hvk,
        hu₀_mem.trans (Adj.reachable (show H.Adj ⟨u, hu₀k⟩ ⟨v, hvk⟩ from hadj))⟩
  let M : (↥(insert k S) → R) →ₗ[R] (↥S → R) :=
    (A.submatrix (Subtype.val : ↥S → V) (Subtype.val : ↥(insert k S) → V)).mulVecLin
  have hM_surj : Function.Surjective M := by
    intro b
    let b' : V → R := fun w ↦ if hw : w ∈ S then b ⟨w, hw⟩ else 0
    let z : V → R := A⁻¹ *ᵥ b'
    refine ⟨fun v ↦ z v.val, funext fun ⟨u, hu⟩ ↦ ?_⟩
    have hAz : (A *ᵥ z) u = b' u := by
      rw [mulVec_mulVec, A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hUnit), one_mulVec]
    have hsum : ∑ v : ↥(insert k S), A u v.val * z v.val = ∑ v : V, A u v * z v := by
      rw [Finset.sum_coe_sort (insert k S) (fun v ↦ A u v * z v)]
      exact Finset.sum_subset (Finset.subset_univ _)
        (f := fun v ↦ A u v * z v) fun v _ hv ↦ by rw [hcut u hu v hv, zero_mul]
    calc M (fun v ↦ z v.val) ⟨u, hu⟩
        = ∑ v : ↥(insert k S), A u v.val * z v.val := rfl
      _ = ∑ v : V, A u v * z v := hsum
      _ = (A *ᵥ z) u := rfl
      _ = b' u := hAz
      _ = b ⟨u, hu⟩ := by simp [b', hu]
  have hker_dim : Module.finrank R (LinearMap.ker M) ≤ 1 := by
    have hrange : Module.finrank R (LinearMap.range M) = S.card := by
      rw [LinearMap.range_eq_top.mpr hM_surj, finrank_top, Module.finrank_pi, Fintype.card_coe]
    have hdom : Module.finrank R (↥(insert k S) → R) = S.card + 1 := by
      rw [Module.finrank_pi, Fintype.card_coe, Finset.card_insert_of_notMem hk_not_S]
    have hrank := M.finrank_range_add_finrank_ker
    omega
  let x : ↥(insert k S) → R := fun v ↦ A⁻¹ v.val j
  let y : ↥(insert k S) → R := fun v ↦ A⁻¹ v.val k
  have hx : x ∈ LinearMap.ker M := by
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    simp only [M, mulVecLin_apply, mulVec, dotProduct, submatrix_apply, Pi.zero_apply, x]
    have hsum : ∑ v : ↥(insert k S), A u v.val * A⁻¹ v.val j = ∑ v : V, A u v * A⁻¹ v j := by
      rw [Finset.sum_coe_sort (insert k S) (fun v ↦ A u v * A⁻¹ v j)]
      exact Finset.sum_subset (Finset.subset_univ _)
        (f := fun v ↦ A u v * A⁻¹ v j) fun v _ hv ↦ by rw [hcut u hu v hv, zero_mul]
    rw [hsum, ← Matrix.mul_apply, A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hUnit),
      Matrix.one_apply_ne (show u ≠ j from fun h ↦ hj_not_S (h ▸ hu))]
  have hy : y ∈ LinearMap.ker M := by
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    simp only [M, mulVecLin_apply, mulVec, dotProduct, submatrix_apply, Pi.zero_apply, y]
    have hsum : ∑ v : ↥(insert k S), A u v.val * A⁻¹ v.val k = ∑ v : V, A u v * A⁻¹ v k := by
      rw [Finset.sum_coe_sort (insert k S) (fun v ↦ A u v * A⁻¹ v k)]
      exact Finset.sum_subset (Finset.subset_univ _)
        (f := fun v ↦ A u v * A⁻¹ v k) fun v _ hv ↦ by rw [hcut u hu v hv, zero_mul]
    rw [hsum, ← Matrix.mul_apply, A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hUnit),
      Matrix.one_apply_ne (show u ≠ k from fun h ↦ hk_not_S (h ▸ hu))]
  obtain ⟨⟨w, _⟩, hw⟩ := finrank_le_one_iff.mp hker_dim
  obtain ⟨c₁, hc₁⟩ := hw ⟨x, hx⟩
  obtain ⟨c₂, hc₂⟩ := hw ⟨y, hy⟩
  have hc₁_eq : ∀ v, c₁ * w v = x v := fun v ↦ congrFun (congrArg Subtype.val hc₁) v
  have hc₂_eq : ∀ v, c₂ * w v = y v := fun v ↦ congrFun (congrArg Subtype.val hc₂) v
  let vi : ↥(insert k S) := ⟨i, Finset.mem_insert_of_mem hiS⟩
  let vk : ↥(insert k S) := ⟨k, Finset.mem_insert_self k S⟩
  calc A⁻¹ i j * A⁻¹ k k
      = x vi * y vk := rfl
    _ = (c₁ * w vi) * (c₂ * w vk) := by rw [hc₁_eq vi, hc₂_eq vk]
    _ = (c₁ * w vk) * (c₂ * w vi) := by ring
    _ = x vk * y vi := by rw [← hc₁_eq vk, ← hc₂_eq vi]
    _ = A⁻¹ i k * A⁻¹ k j := by simp only [x, y, vi, vk]; ring

/-- If `A` is invertible over a field `R` and `Γ`-treediagonal for a finite tree `Γ`, then `A⁻¹`
satisfies the `Γ`-treeangle property. -/
theorem IsTreediagonal.hasTreeangle_inv [Field R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {A : Matrix V V R}
    (hA : A.IsTreediagonal Γ) (hUnit : IsUnit A) :
    A⁻¹.HasTreeangle Γ :=
  hA.isWeaklyTreediagonal.hasTreeangle_inv hΓ hUnit

end KleinConverse

/-! ### 5. Block-diagonal and permutation equivariance of `Matrix.pinv` -/

section PinvBlockAndEquiv

variable {m₁ m₂ n₁ n₂ m n m' n' o R : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- The Moore–Penrose pseudoinverse of a block-diagonal `2 × 2` partitioned matrix
`fromBlocks A₁ 0 0 A₂` is `fromBlocks A₁.pinv 0 0 A₂.pinv`. -/
@[simp, grind =]
theorem pinv_fromBlocks_diag [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ R) (A₂ : Matrix m₂ n₂ R) :
    (fromBlocks A₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) A₂).pinv =
      fromBlocks A₁.pinv (0 : Matrix n₁ m₂ R) (0 : Matrix n₂ m₁ R) A₂.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      mul_pinv_mul_self]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      pinv_mul_self_mul_pinv]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      (isHermitian_mul_pinv A₁).eq, (isHermitian_mul_pinv A₂).eq]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      (isHermitian_pinv_mul A₁).eq, (isHermitian_pinv_mul A₂).eq]

/-- Simultaneous bijective row and column reindexing commutes with `Matrix.pinv`. -/
theorem pinv_submatrix_bijective [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n R) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv A A.pinv e₁ e₂ e₁, submatrix_mul_equiv (A * A.pinv) A e₁ e₁ e₂,
      mul_pinv_mul_self]
  · rw [submatrix_mul_equiv A.pinv A e₂ e₁ e₂, submatrix_mul_equiv (A.pinv * A) A.pinv e₂ e₂ e₁,
      pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv A A.pinv e₁ e₂ e₁]
    exact (isHermitian_mul_pinv A).submatrix e₁
  · rw [submatrix_mul_equiv A.pinv A e₂ e₁ e₂]
    exact (isHermitian_pinv_mul A).submatrix e₂

end PinvBlockAndEquiv

end Matrix
