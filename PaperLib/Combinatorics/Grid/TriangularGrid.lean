module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card

/-!
# Finite Triangular Grid Graphs, Symmetries, Sub-Triangles, and Canonical Packings

This module develops the finite triangular grid graph $T_n$ of side parameter $n \in \mathbb{N}$ on
the vertex set $\{(a, b) \in \mathbb{N}^2 \mid a + b \le n\}$ with horizontal, vertical, and
constant-sum diagonal edges. We construct the simplicial ranking bijection onto
$\mathrm{Fin}\,((n + 1)(n + 2) / 2)$, deduce finiteness and the triangular cardinality formula
$|V(T_n)| = (n + 1)(n + 2) / 2$, prove connectedness, establish the three generating involutive
automorphisms of the $S_3$ symmetry group of $T_n$, construct induced sub-triangle embeddings for
upper row-sections and right column-sections, and develop the simplicial initial and final
segments alongside row packings and ice cream cone packings together with their exact
complement and reflection dualities.

## Main declarations

- `Combinatorics.Grid.TriangularVertex`, `Combinatorics.Grid.TriangularVertex.coordSum`,
  `Combinatorics.Grid.TriangularVertex.fst_le`, `Combinatorics.Grid.TriangularVertex.snd_le`,
  `Combinatorics.Grid.instNonemptyTriangularVertex`: vertices $(a, b) \in \mathbb{N}^2$ with
  $a + b \le n$, coordinate sum $|v| = a + b$, coordinate bounds, and nonemptiness.
- `Combinatorics.Grid.TriangularVertex.simplicialRank`, `Combinatorics.Grid.simplicialEquiv`,
  `Combinatorics.Grid.instFintypeTriangularVertex`, `Combinatorics.Grid.card_triangularVertex`,
  `Combinatorics.Grid.two_mul_card_triangularVertex`: simplicial ordering rank
  $|v|(|v| + 1) / 2 + v_2$, explicit bijection with $\mathrm{Fin}\,((n + 1)(n + 2) / 2)$,
  finiteness, and cardinality formulas.
- `Combinatorics.Grid.triangularGridGraph`, `Combinatorics.Grid.triangularGridGraph_adj`,
  `Combinatorics.Grid.instDecidableRelTriangularGridGraphAdj`,
  `Combinatorics.Grid.preconnected_triangularGridGraph`,
  `Combinatorics.Grid.connected_triangularGridGraph`: the triangular grid graph $T_n$, decidable
  adjacency, and connectedness.
- `Combinatorics.Grid.triangularGridSwapIso`, `Combinatorics.Grid.triangularGridFlipFstIso`,
  `Combinatorics.Grid.triangularGridFlipSndIso`: the three generating involutive automorphisms
  $(a, b) \mapsto (b, a)$, $(a, b) \mapsto (n - a - b, b)$, and $(a, b) \mapsto (a, n - a - b)$ of
  $T_n$.
- `Combinatorics.Grid.subTriangleRowGeEmbedding`,
  `Combinatorics.Grid.subTriangleColGeEmbedding`,
  `Combinatorics.Grid.mem_range_subTriangleRowGeEmbedding_iff`,
  `Combinatorics.Grid.mem_range_subTriangleColGeEmbedding_iff`,
  `Combinatorics.Grid.mem_range_subTriangleRowGeEmbedding_and_colGeEmbedding_iff`: induced
  sub-triangle embeddings onto $\{v \mid y_2 \le v_2\}$ and $\{v \mid y_1 \le v_1\}$, boundary
  diagonal correspondences, and single-vertex intersection along $y_1 + y_2 = n$.
- `Combinatorics.Grid.simplicialInit`, `Combinatorics.Grid.simplicialFinal`,
  `Combinatorics.Grid.TriangularVertex.rowPackingRank`, `Combinatorics.Grid.rowPacking`,
  `Combinatorics.Grid.iceCreamConePacking`, `Combinatorics.Grid.image_flipSndIso_simplicialFinal`,
  `Combinatorics.Grid.image_flipSndIso_simplicialInit`, `Combinatorics.Grid.card_simplicialInit`,
  `Combinatorics.Grid.card_simplicialFinal`, `Combinatorics.Grid.card_rowPacking`,
  `Combinatorics.Grid.card_iceCreamConePacking`: simplicial initial/final segments, row packings,
  ice cream cone packings, vertical-reflection duality, complement duality, and exact
  cardinalities.

## References

* Athipatana Iamphongsai, Teeradej Kittipassorn, *An Isoperimetric Inequality and
  Pursuit-Evasion Games on Triangular Grid Graphs*, arXiv:2312.12110 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

private lemma two_mul_tri_div_two (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [h]
    omega

private lemma tri_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have h1 := two_mul_tri_div_two m
  have h2 := two_mul_tri_div_two (m + 1)
  have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
    simp [Nat.add_mul, Nat.mul_add]
    omega
  omega

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

/-- Auxiliary recursive unranking function producing the diagonal index and second coordinate
$(|v|, v_2)$ for a $0$-indexed simplicial rank $k \in \mathbb{N}$. -/
def simplicialUnrankPair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := simplicialUnrankPair k
    if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

/-- Base value of `Combinatorics.Grid.simplicialUnrankPair`. -/
@[simp, grind =]
lemma simplicialUnrankPair_zero : simplicialUnrankPair 0 = (0, 0) := rfl

/-- Recursive step of `Combinatorics.Grid.simplicialUnrankPair`. -/
lemma simplicialUnrankPair_succ (k : ℕ) :
    simplicialUnrankPair (k + 1) =
      let p := simplicialUnrankPair k
      if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0) := rfl

private lemma simplicialUnrankPair_spec (k : ℕ) :
    (simplicialUnrankPair k).2 ≤ (simplicialUnrankPair k).1 ∧
      (simplicialUnrankPair k).1 * ((simplicialUnrankPair k).1 + 1) / 2 +
        (simplicialUnrankPair k).2 = k := by
  induction k with
  | zero =>
    simp [simplicialUnrankPair]
  | succ k ih =>
    rcases ih with ⟨hle, heq⟩
    simp only [simplicialUnrankPair]
    split_ifs with hlt
    · dsimp only
      exact ⟨by omega, by omega⟩
    · dsimp only
      refine ⟨Nat.zero_le _, ?_⟩
      have htri := tri_succ (simplicialUnrankPair k).1
      rw [show (simplicialUnrankPair k).1 + 1 + 1 = (simplicialUnrankPair k).1 + 2 by omega]
      omega

section TriangularVertexBasic

/-- A vertex $(a, b)$ of the finite triangular grid graph $T_n$, satisfying $a + b \le n$. -/
@[ext]
structure TriangularVertex (n : ℕ) where
  /-- First (column) coordinate $a \in \{0, \dots, n\}$. -/
  fst : ℕ
  /-- Second (row) coordinate $b \in \{0, \dots, n\}$. -/
  snd : ℕ
  /-- Triangular simplex constraint $a + b \le n$. -/
  sum_le : fst + snd ≤ n
deriving DecidableEq, Repr

/-- Every triangular grid $T_n$ is nonempty, witnessed by the origin $(0, 0)$. -/
instance instNonemptyTriangularVertex (n : ℕ) : Nonempty (TriangularVertex n) :=
  ⟨⟨0, 0, Nat.zero_le n⟩⟩

/-- The coordinate sum $|v| = v_1 + v_2$ (diagonal index) of a vertex of $T_n$. -/
def TriangularVertex.coordSum {n : ℕ} (v : TriangularVertex n) : ℕ :=
  v.fst + v.snd

/-- Definitional unfolding of `Combinatorics.Grid.TriangularVertex.coordSum`. -/
lemma TriangularVertex.coordSum_def {n : ℕ} (v : TriangularVertex n) :
    v.coordSum = v.fst + v.snd := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.TriangularVertex.coordSum`. -/
@[simp, grind =]
lemma TriangularVertex.coordSum_mk {n : ℕ} (a b : ℕ) (h : a + b ≤ n) :
    (⟨a, b, h⟩ : TriangularVertex n).coordSum = a + b := rfl

/-- The coordinate sum of a vertex of $T_n$ is at most $n$. -/
lemma TriangularVertex.coordSum_le {n : ℕ} (v : TriangularVertex n) : v.coordSum ≤ n :=
  v.sum_le

/-- The first coordinate of a vertex of $T_n$ is at most $n$. -/
lemma TriangularVertex.fst_le {n : ℕ} (v : TriangularVertex n) : v.fst ≤ n := by
  have := v.sum_le
  omega

/-- The second coordinate of a vertex of $T_n$ is at most $n$. -/
lemma TriangularVertex.snd_le {n : ℕ} (v : TriangularVertex n) : v.snd ≤ n := by
  have := v.sum_le
  omega

end TriangularVertexBasic

section SimplicialRanking

/-- The $0$-indexed position of a vertex $v$ of $T_n$ in the simplicial ordering: vertices are
ordered first by increasing coordinate sum $|v| = v_1 + v_2$, and along each diagonal $|v| = s$ by
decreasing first coordinate (equivalently, increasing second coordinate $v_2$). -/
def TriangularVertex.simplicialRank {n : ℕ} (v : TriangularVertex n) : ℕ :=
  v.coordSum * (v.coordSum + 1) / 2 + v.snd

/-- Definitional unfolding of `Combinatorics.Grid.TriangularVertex.simplicialRank`. -/
lemma TriangularVertex.simplicialRank_def {n : ℕ} (v : TriangularVertex n) :
    v.simplicialRank = v.coordSum * (v.coordSum + 1) / 2 + v.snd := rfl

/-- The simplicial rank of every vertex of $T_n$ is strictly less than $(n + 1)(n + 2) / 2$. -/
theorem TriangularVertex.simplicialRank_lt {n : ℕ} (v : TriangularVertex n) :
    v.simplicialRank < (n + 1) * (n + 2) / 2 := by
  rw [simplicialRank_def]
  have hle : v.coordSum ≤ n := v.coordSum_le
  have htri : (v.coordSum + 1) * (v.coordSum + 2) / 2 ≤ (n + 1) * (n + 2) / 2 :=
    tri_mono (Nat.add_le_add_right hle 1)
  have hsucc := tri_succ v.coordSum
  have hsnd : v.snd ≤ v.coordSum := by
    rw [coordSum_def]
    omega
  omega

/-- Order characterization of `Combinatorics.Grid.TriangularVertex.simplicialRank`: $u$ precedes
$v$ in the simplicial ordering if and only if $|u| < |v|$, or $|u| = |v|$ and $u_1 > v_1$. -/
theorem TriangularVertex.simplicialRank_lt_iff {n : ℕ} {u v : TriangularVertex n} :
    u.simplicialRank < v.simplicialRank ↔
      u.coordSum < v.coordSum ∨ (u.coordSum = v.coordSum ∧ v.fst < u.fst) := by
  have fwd : ∀ {x y : TriangularVertex n},
      x.coordSum < y.coordSum ∨ (x.coordSum = y.coordSum ∧ y.fst < x.fst) →
        x.simplicialRank < y.simplicialRank := by
    intro x y h
    rw [simplicialRank_def, simplicialRank_def]
    rcases h with hlt | ⟨heq, hfst⟩
    · have htri : (x.coordSum + 1) * (x.coordSum + 2) / 2 ≤ y.coordSum * (y.coordSum + 1) / 2 :=
        tri_mono hlt
      have hsucc := tri_succ x.coordSum
      have hsnd : x.snd ≤ x.coordSum := by
        rw [coordSum_def]
        omega
      omega
    · have hsnd : x.snd < y.snd := by
        rw [coordSum_def, coordSum_def] at heq
        omega
      rw [heq]
      omega
  refine ⟨fun hlt ↦ ?_, fwd⟩
  rcases lt_trichotomy u.coordSum v.coordSum with h1 | h1 | h1
  · exact Or.inl h1
  · right
    refine ⟨h1, ?_⟩
    rw [simplicialRank_def, simplicialRank_def, h1] at hlt
    rw [coordSum_def, coordSum_def] at h1
    omega
  · exact absurd (fwd (Or.inl h1)) (not_lt_of_gt hlt)

/-- `Combinatorics.Grid.TriangularVertex.simplicialRank` is strictly less than the $m$-th
triangular number $m(m + 1) / 2$ if and only if $|v| < m$. -/
theorem TriangularVertex.simplicialRank_lt_tri_iff {n : ℕ} (v : TriangularVertex n) (m : ℕ) :
    v.simplicialRank < m * (m + 1) / 2 ↔ v.coordSum < m := by
  rw [simplicialRank_def]
  constructor
  · intro hlt
    by_contra hge
    have hle : m ≤ v.coordSum := Nat.le_of_not_lt hge
    have htri := tri_mono hle
    omega
  · intro hlt
    have htri : (v.coordSum + 1) * (v.coordSum + 2) / 2 ≤ m * (m + 1) / 2 := tri_mono hlt
    have hsucc := tri_succ v.coordSum
    have hsnd : v.snd ≤ v.coordSum := by
      rw [coordSum_def]
      omega
    omega

/-- `Combinatorics.Grid.TriangularVertex.simplicialRank` is at least $m(m + 1) / 2$ if and only if
$m \le |v|$. -/
theorem TriangularVertex.tri_le_simplicialRank_iff {n : ℕ} (v : TriangularVertex n) (m : ℕ) :
    m * (m + 1) / 2 ≤ v.simplicialRank ↔ m ≤ v.coordSum := by
  rw [← not_lt, ← not_lt, v.simplicialRank_lt_tri_iff]

/-- `Combinatorics.Grid.TriangularVertex.simplicialRank` is injective on `TriangularVertex n`. -/
theorem TriangularVertex.simplicialRank_injective {n : ℕ} :
    Function.Injective (@TriangularVertex.simplicialRank n) := by
  intro u v h
  have h1 : ¬ u.simplicialRank < v.simplicialRank := by omega
  have h2 : ¬ v.simplicialRank < u.simplicialRank := by omega
  rw [TriangularVertex.simplicialRank_lt_iff] at h1 h2
  have hsum : u.coordSum = v.coordSum := by omega
  have hfst : u.fst = v.fst := by
    have : ¬ v.fst < u.fst := fun hlt ↦ h1 (Or.inr ⟨hsum, hlt⟩)
    have : ¬ u.fst < v.fst := fun hlt ↦ h2 (Or.inr ⟨hsum.symm, hlt⟩)
    omega
  ext
  · exact hfst
  · rw [TriangularVertex.coordSum_def, TriangularVertex.coordSum_def] at hsum
    omega

/-- The simplicial ranking equivalence between `Combinatorics.Grid.TriangularVertex n` and
$\mathrm{Fin}\,((n + 1)(n + 2) / 2)$. -/
def simplicialEquiv (n : ℕ) : TriangularVertex n ≃ Fin ((n + 1) * (n + 2) / 2) where
  toFun v := ⟨v.simplicialRank, v.simplicialRank_lt⟩
  invFun i :=
    ⟨(simplicialUnrankPair i.val).1 - (simplicialUnrankPair i.val).2,
      (simplicialUnrankPair i.val).2, by
      have hp := simplicialUnrankPair_spec i.val
      have hle : (simplicialUnrankPair i.val).1 ≤ n := by
        by_contra hgt
        have htri : (n + 1) * (n + 2) / 2 ≤
            (simplicialUnrankPair i.val).1 * ((simplicialUnrankPair i.val).1 + 1) / 2 :=
          tri_mono (by omega)
        have hi := i.isLt
        omega
      omega⟩
  left_inv v := by
    apply TriangularVertex.simplicialRank_injective
    have hp := simplicialUnrankPair_spec v.simplicialRank
    dsimp only
    rw [TriangularVertex.simplicialRank_def, TriangularVertex.coordSum_mk]
    have hsub : (simplicialUnrankPair v.simplicialRank).1 -
        (simplicialUnrankPair v.simplicialRank).2 +
        (simplicialUnrankPair v.simplicialRank).2 =
        (simplicialUnrankPair v.simplicialRank).1 := Nat.sub_add_cancel hp.1
    rw [hsub]
    exact hp.2
  right_inv i := by
    apply Fin.ext
    have hp := simplicialUnrankPair_spec i.val
    dsimp only
    rw [TriangularVertex.simplicialRank_def, TriangularVertex.coordSum_mk]
    have hsub : (simplicialUnrankPair i.val).1 - (simplicialUnrankPair i.val).2 +
        (simplicialUnrankPair i.val).2 = (simplicialUnrankPair i.val).1 := Nat.sub_add_cancel hp.1
    rw [hsub]
    exact hp.2

/-- Forward evaluation of `Combinatorics.Grid.simplicialEquiv` in $\mathbb{N}$ is
`Combinatorics.Grid.TriangularVertex.simplicialRank`. -/
@[simp, grind =]
lemma simplicialEquiv_apply (n : ℕ) (v : TriangularVertex n) :
    (simplicialEquiv n v).val = v.simplicialRank := rfl

/-- The simplicial rank of `(simplicialEquiv n).symm i` is `i.val`. -/
@[simp, grind =]
lemma simplicialRank_simplicialEquiv_symm (n : ℕ) (i : Fin ((n + 1) * (n + 2) / 2)) :
    ((simplicialEquiv n).symm i).simplicialRank = i.val := by
  simpa only [simplicialEquiv_apply] using congrArg Fin.val ((simplicialEquiv n).apply_symm_apply i)

/-- Every triangular vertex type `Combinatorics.Grid.TriangularVertex n` is finite, via
`Combinatorics.Grid.simplicialEquiv`. -/
instance instFintypeTriangularVertex (n : ℕ) : Fintype (TriangularVertex n) :=
  Fintype.ofEquiv (Fin ((n + 1) * (n + 2) / 2)) (simplicialEquiv n).symm

/-- The number of vertices in the triangular grid graph $T_n$ is $(n + 1)(n + 2) / 2$. -/
theorem card_triangularVertex (n : ℕ) :
    Fintype.card (TriangularVertex n) = (n + 1) * (n + 2) / 2 :=
  (Fintype.card_congr (simplicialEquiv n)).trans (Fintype.card_fin _)

/-- Twice the number of vertices in $T_n$ equals $(n + 1)(n + 2)$. -/
theorem two_mul_card_triangularVertex (n : ℕ) :
    2 * Fintype.card (TriangularVertex n) = (n + 1) * (n + 2) := by
  rw [card_triangularVertex]
  exact two_mul_tri_div_two (n + 1)

/-- The simplicial rank of a vertex of $T_n$ is strictly less than $|V(T_n)|$. -/
lemma TriangularVertex.simplicialRank_lt_card {n : ℕ} (v : TriangularVertex n) :
    v.simplicialRank < Fintype.card (TriangularVertex n) := by
  rw [card_triangularVertex]
  exact v.simplicialRank_lt

end SimplicialRanking

section TriangularGridGraphDef

/-- The finite triangular grid graph $T_n$ on `Combinatorics.Grid.TriangularVertex n`, where two
vertices are adjacent if and only if they differ by a horizontal step $(\pm 1, 0)$, a vertical step
$(0, \pm 1)$, or a constant-sum diagonal step $(\pm 1, \mp 1)$. -/
def triangularGridGraph (n : ℕ) : SimpleGraph (TriangularVertex n) where
  Adj u v :=
    (u.snd = v.snd ∧ (u.fst + 1 = v.fst ∨ v.fst + 1 = u.fst)) ∨
    (u.fst = v.fst ∧ (u.snd + 1 = v.snd ∨ v.snd + 1 = u.snd)) ∨
    ((u.fst + 1 = v.fst ∧ v.snd + 1 = u.snd) ∨ (v.fst + 1 = u.fst ∧ u.snd + 1 = v.snd))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.triangularGridGraph`. -/
lemma triangularGridGraph_def (n : ℕ) :
    triangularGridGraph n =
      { Adj := fun u v ↦
          (u.snd = v.snd ∧ (u.fst + 1 = v.fst ∨ v.fst + 1 = u.fst)) ∨
          (u.fst = v.fst ∧ (u.snd + 1 = v.snd ∨ v.snd + 1 = u.snd)) ∨
          ((u.fst + 1 = v.fst ∧ v.snd + 1 = u.snd) ∨ (v.fst + 1 = u.fst ∧ u.snd + 1 = v.snd))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := rfl

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.triangularGridGraph`. -/
@[simp, grind =]
lemma triangularGridGraph_adj {n : ℕ} {u v : TriangularVertex n} :
    (triangularGridGraph n).Adj u v ↔
      (u.snd = v.snd ∧ (u.fst + 1 = v.fst ∨ v.fst + 1 = u.fst)) ∨
      (u.fst = v.fst ∧ (u.snd + 1 = v.snd ∨ v.snd + 1 = u.snd)) ∨
      ((u.fst + 1 = v.fst ∧ v.snd + 1 = u.snd) ∨ (v.fst + 1 = u.fst ∧ u.snd + 1 = v.snd)) :=
  Iff.rfl

/- Global `DecidableRel` instance on `(triangularGridGraph n).Adj` is safe because it is keyed
on the project constant `triangularGridGraph` and cannot create diamonds. -/
/-- Adjacency in `Combinatorics.Grid.triangularGridGraph` is decidable. -/
instance instDecidableRelTriangularGridGraphAdj (n : ℕ) :
    DecidableRel (triangularGridGraph n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      ((u.snd = v.snd ∧ (u.fst + 1 = v.fst ∨ v.fst + 1 = u.fst)) ∨
       (u.fst = v.fst ∧ (u.snd + 1 = v.snd ∨ v.snd + 1 = u.snd)) ∨
       ((u.fst + 1 = v.fst ∧ v.snd + 1 = u.snd) ∨ (v.fst + 1 = u.fst ∧ u.snd + 1 = v.snd))))

private lemma reachable_origin_zero_snd (n a : ℕ) (ha : a ≤ n) :
    (triangularGridGraph n).Reachable ⟨0, 0, Nat.zero_le n⟩ ⟨a, 0, by omega⟩ := by
  induction a with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ a ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    simp

private lemma reachable_origin (n : ℕ) (v : TriangularVertex n) :
    (triangularGridGraph n).Reachable ⟨0, 0, Nat.zero_le n⟩ v := by
  rcases v with ⟨a, b, hab⟩
  induction b with
  | zero => exact reachable_origin_zero_snd n a (by omega)
  | succ b ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    simp

/-- The finite triangular grid graph `Combinatorics.Grid.triangularGridGraph` $n$ is preconnected
for every $n \in \mathbb{N}$. -/
theorem preconnected_triangularGridGraph (n : ℕ) :
    (triangularGridGraph n).Preconnected :=
  fun u v ↦ (reachable_origin n u).symm.trans (reachable_origin n v)

/-- The finite triangular grid graph `Combinatorics.Grid.triangularGridGraph` $n$ is connected
for every $n \in \mathbb{N}$. -/
theorem connected_triangularGridGraph (n : ℕ) :
    (triangularGridGraph n).Connected :=
  ⟨preconnected_triangularGridGraph n⟩

end TriangularGridGraphDef

section Symmetries

/-- The coordinate-swap automorphism $(a, b) \mapsto (b, a)$ of
`Combinatorics.Grid.triangularGridGraph` $n$, reflecting $T_n$ across the line $a = b$. -/
def triangularGridSwapIso (n : ℕ) : triangularGridGraph n ≃g triangularGridGraph n where
  toFun v := ⟨v.snd, v.fst, by have := v.sum_le; omega⟩
  invFun v := ⟨v.snd, v.fst, by have := v.sum_le; omega⟩
  left_inv v := by ext <;> rfl
  right_inv v := by ext <;> rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, triangularGridGraph_adj]
    omega

/-- Coordinate formula for `Combinatorics.Grid.triangularGridSwapIso`. -/
@[simp, grind =]
lemma triangularGridSwapIso_apply (n : ℕ) (v : TriangularVertex n) :
    triangularGridSwapIso n v = ⟨v.snd, v.fst, by have := v.sum_le; omega⟩ := rfl

/-- Inverse coordinate formula for `Combinatorics.Grid.triangularGridSwapIso`. -/
lemma triangularGridSwapIso_symm_apply (n : ℕ) (v : TriangularVertex n) :
    (triangularGridSwapIso n).symm v = ⟨v.snd, v.fst, by have := v.sum_le; omega⟩ := rfl

/-- `Combinatorics.Grid.triangularGridSwapIso` is self-inverse. -/
@[simp, grind =]
lemma triangularGridSwapIso_symm (n : ℕ) :
    (triangularGridSwapIso n).symm = triangularGridSwapIso n := rfl

/-- First coordinate under `Combinatorics.Grid.triangularGridSwapIso`. -/
lemma triangularGridSwapIso_fst (n : ℕ) (v : TriangularVertex n) :
    (triangularGridSwapIso n v).fst = v.snd := rfl

/-- Second coordinate under `Combinatorics.Grid.triangularGridSwapIso`. -/
lemma triangularGridSwapIso_snd (n : ℕ) (v : TriangularVertex n) :
    (triangularGridSwapIso n v).snd = v.fst := rfl

/-- Coordinate sum is preserved by `Combinatorics.Grid.triangularGridSwapIso`. -/
lemma triangularGridSwapIso_coordSum (n : ℕ) (v : TriangularVertex n) :
    (triangularGridSwapIso n v).coordSum = v.coordSum := by
  rw [TriangularVertex.coordSum_def, TriangularVertex.coordSum_def]
  simp [Nat.add_comm]

/-- Applying `Combinatorics.Grid.triangularGridSwapIso` twice is the identity. -/
lemma triangularGridSwapIso_involutive (n : ℕ) (v : TriangularVertex n) :
    triangularGridSwapIso n (triangularGridSwapIso n v) = v := by
  ext <;> simp

/-- The horizontal row-reflection automorphism $(a, b) \mapsto (n - a - b, b)$ of
`Combinatorics.Grid.triangularGridGraph` $n$, fixing each row $b$ and interchanging the vertical
axis $a = 0$ with the diagonal $a + b = n$. -/
def triangularGridFlipFstIso (n : ℕ) : triangularGridGraph n ≃g triangularGridGraph n where
  toFun v := ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩
  invFun v := ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩
  left_inv v := by
    ext
    · have := v.sum_le
      dsimp only
      omega
    · rfl
  right_inv v := by
    ext
    · have := v.sum_le
      dsimp only
      omega
    · rfl
  map_rel_iff' {u v} := by
    have hu := u.sum_le
    have hv := v.sum_le
    simp only [Equiv.coe_fn_mk, triangularGridGraph_adj]
    omega

/-- Coordinate formula for `Combinatorics.Grid.triangularGridFlipFstIso`. -/
@[simp, grind =]
lemma triangularGridFlipFstIso_apply (n : ℕ) (v : TriangularVertex n) :
    triangularGridFlipFstIso n v = ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩ := rfl

/-- Inverse coordinate formula for `Combinatorics.Grid.triangularGridFlipFstIso`. -/
lemma triangularGridFlipFstIso_symm_apply (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipFstIso n).symm v =
      ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩ := rfl

/-- `Combinatorics.Grid.triangularGridFlipFstIso` is self-inverse. -/
@[simp, grind =]
lemma triangularGridFlipFstIso_symm (n : ℕ) :
    (triangularGridFlipFstIso n).symm = triangularGridFlipFstIso n := rfl

/-- First coordinate under `Combinatorics.Grid.triangularGridFlipFstIso`. -/
lemma triangularGridFlipFstIso_fst (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipFstIso n v).fst = n - v.fst - v.snd := rfl

/-- Second coordinate under `Combinatorics.Grid.triangularGridFlipFstIso`. -/
lemma triangularGridFlipFstIso_snd (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipFstIso n v).snd = v.snd := rfl

/-- Coordinate sum under `Combinatorics.Grid.triangularGridFlipFstIso` is $n - v_1$. -/
lemma triangularGridFlipFstIso_coordSum (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipFstIso n v).coordSum = n - v.fst := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, triangularGridFlipFstIso_fst, triangularGridFlipFstIso_snd]
  omega

/-- Applying `Combinatorics.Grid.triangularGridFlipFstIso` twice is the identity. -/
lemma triangularGridFlipFstIso_involutive (n : ℕ) (v : TriangularVertex n) :
    triangularGridFlipFstIso n (triangularGridFlipFstIso n v) = v := by
  have hv := v.sum_le
  ext <;> simp; omega

/-- The vertical column-reflection automorphism $(a, b) \mapsto (a, n - a - b)$ of
`Combinatorics.Grid.triangularGridGraph` $n$, fixing each column $a$ and interchanging the
horizontal axis $b = 0$ with the diagonal $a + b = n$. -/
def triangularGridFlipSndIso (n : ℕ) : triangularGridGraph n ≃g triangularGridGraph n where
  toFun v := ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩
  invFun v := ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩
  left_inv v := by
    ext
    · rfl
    · have := v.sum_le
      dsimp only
      omega
  right_inv v := by
    ext
    · rfl
    · have := v.sum_le
      dsimp only
      omega
  map_rel_iff' {u v} := by
    have hu := u.sum_le
    have hv := v.sum_le
    simp only [Equiv.coe_fn_mk, triangularGridGraph_adj]
    omega

/-- Coordinate formula for `Combinatorics.Grid.triangularGridFlipSndIso`. -/
@[simp, grind =]
lemma triangularGridFlipSndIso_apply (n : ℕ) (v : TriangularVertex n) :
    triangularGridFlipSndIso n v = ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩ := rfl

/-- Inverse coordinate formula for `Combinatorics.Grid.triangularGridFlipSndIso`. -/
lemma triangularGridFlipSndIso_symm_apply (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipSndIso n).symm v =
      ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩ := rfl

/-- `Combinatorics.Grid.triangularGridFlipSndIso` is self-inverse. -/
@[simp, grind =]
lemma triangularGridFlipSndIso_symm (n : ℕ) :
    (triangularGridFlipSndIso n).symm = triangularGridFlipSndIso n := rfl

/-- First coordinate under `Combinatorics.Grid.triangularGridFlipSndIso`. -/
lemma triangularGridFlipSndIso_fst (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipSndIso n v).fst = v.fst := rfl

/-- Second coordinate under `Combinatorics.Grid.triangularGridFlipSndIso`. -/
lemma triangularGridFlipSndIso_snd (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipSndIso n v).snd = n - v.fst - v.snd := rfl

/-- Coordinate sum under `Combinatorics.Grid.triangularGridFlipSndIso` is $n - v_2$. -/
lemma triangularGridFlipSndIso_coordSum (n : ℕ) (v : TriangularVertex n) :
    (triangularGridFlipSndIso n v).coordSum = n - v.snd := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, triangularGridFlipSndIso_fst, triangularGridFlipSndIso_snd]
  omega

/-- Applying `Combinatorics.Grid.triangularGridFlipSndIso` twice is the identity. -/
lemma triangularGridFlipSndIso_involutive (n : ℕ) (v : TriangularVertex n) :
    triangularGridFlipSndIso n (triangularGridFlipSndIso n v) = v := by
  have hv := v.sum_le
  ext <;> simp; omega

/-- Vertical reflection `Combinatorics.Grid.triangularGridFlipSndIso` is the conjugate of
horizontal reflection `Combinatorics.Grid.triangularGridFlipFstIso` by
`Combinatorics.Grid.triangularGridSwapIso`. -/
theorem triangularGridFlipSndIso_eq_swap_trans_flipFst_trans_swap (n : ℕ) :
    triangularGridFlipSndIso n =
      (triangularGridSwapIso n).trans
        ((triangularGridFlipFstIso n).trans (triangularGridSwapIso n)) := by
  ext v : 1
  have hv := v.sum_le
  ext <;> simp; omega

end Symmetries

section SubTriangleEmbeddings

/-- Induced subgraph embedding of $T_{n - y_2}$ into $T_n$ onto the upper sub-triangle
$\{v \in V(T_n) \mid y_2 \le v_2\}$, mapping $(a, b) \mapsto (a, n - a - b)$ so that the origin
$(0, 0)$ lands at the top apex $(0, n)$ and the diagonal $a + b = n - y_2$ lands on row $y_2$. -/
def subTriangleRowGeEmbedding (n y₂ : ℕ) (hy₂ : y₂ ≤ n) :
    triangularGridGraph (n - y₂) ↪g triangularGridGraph n where
  toEmbedding :=
    ⟨fun v ↦ ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩, fun u v h ↦ by
      have hu := u.sum_le
      have hv := v.sum_le
      have hfst : u.fst = v.fst := congrArg (@TriangularVertex.fst n) h
      have hsnd : n - u.fst - u.snd = n - v.fst - v.snd := congrArg (@TriangularVertex.snd n) h
      ext <;> omega⟩
  map_rel_iff' {u v} := by
    have hu := u.sum_le
    have hv := v.sum_le
    change (triangularGridGraph n).Adj ⟨u.fst, n - u.fst - u.snd, _⟩
      ⟨v.fst, n - v.fst - v.snd, _⟩ ↔ (triangularGridGraph (n - y₂)).Adj u v
    simp only [triangularGridGraph_adj]
    omega

/-- Coordinate formula for `Combinatorics.Grid.subTriangleRowGeEmbedding`. -/
@[simp, grind =]
lemma subTriangleRowGeEmbedding_apply (n y₂ : ℕ) (hy₂ : y₂ ≤ n)
    (v : TriangularVertex (n - y₂)) :
    subTriangleRowGeEmbedding n y₂ hy₂ v =
      ⟨v.fst, n - v.fst - v.snd, by have := v.sum_le; omega⟩ := rfl

/-- First coordinate under `Combinatorics.Grid.subTriangleRowGeEmbedding`. -/
lemma subTriangleRowGeEmbedding_fst (n y₂ : ℕ) (hy₂ : y₂ ≤ n)
    (v : TriangularVertex (n - y₂)) :
    (subTriangleRowGeEmbedding n y₂ hy₂ v).fst = v.fst := rfl

/-- Second coordinate under `Combinatorics.Grid.subTriangleRowGeEmbedding`. -/
lemma subTriangleRowGeEmbedding_snd (n y₂ : ℕ) (hy₂ : y₂ ≤ n)
    (v : TriangularVertex (n - y₂)) :
    (subTriangleRowGeEmbedding n y₂ hy₂ v).snd = n - v.fst - v.snd := rfl

/-- Coordinate sum under `Combinatorics.Grid.subTriangleRowGeEmbedding` is $n - v_2$. -/
lemma subTriangleRowGeEmbedding_coordSum (n y₂ : ℕ) (hy₂ : y₂ ≤ n)
    (v : TriangularVertex (n - y₂)) :
    (subTriangleRowGeEmbedding n y₂ hy₂ v).coordSum = n - v.snd := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, subTriangleRowGeEmbedding_fst, subTriangleRowGeEmbedding_snd]
  omega

/-- The range of `Combinatorics.Grid.subTriangleRowGeEmbedding` consists precisely of the vertices
of $T_n$ in rows $y_2, \dots, n$. -/
theorem mem_range_subTriangleRowGeEmbedding_iff {n y₂ : ℕ} (hy₂ : y₂ ≤ n)
    {v : TriangularVertex n} :
    v ∈ Set.range (subTriangleRowGeEmbedding n y₂ hy₂) ↔ y₂ ≤ v.snd := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu := u.sum_le
    simp only [subTriangleRowGeEmbedding_snd]
    omega
  · intro hv
    have hsum := v.sum_le
    refine ⟨⟨v.fst, n - v.fst - v.snd, by omega⟩, ?_⟩
    ext <;> simp; omega

/-- A vertex of $T_{n - y_2}$ lies on the outer diagonal $|v| = n - y_2$ if and only if its image
under `Combinatorics.Grid.subTriangleRowGeEmbedding` lies on row $y_2$. -/
theorem subTriangleRowGeEmbedding_coordSum_eq_iff {n y₂ : ℕ} (hy₂ : y₂ ≤ n)
    {v : TriangularVertex (n - y₂)} :
    v.coordSum = n - y₂ ↔ (subTriangleRowGeEmbedding n y₂ hy₂ v).snd = y₂ := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, subTriangleRowGeEmbedding_snd]
  omega

/-- Induced subgraph embedding of $T_{n - y_1}$ into $T_n$ onto the right sub-triangle
$\{v \in V(T_n) \mid y_1 \le v_1\}$, mapping $(a, b) \mapsto (n - a - b, b)$ so that the origin
$(0, 0)$ lands at the right corner $(n, 0)$ and the diagonal $a + b = n - y_1$ lands on column
$y_1$. -/
def subTriangleColGeEmbedding (n y₁ : ℕ) (hy₁ : y₁ ≤ n) :
    triangularGridGraph (n - y₁) ↪g triangularGridGraph n where
  toEmbedding :=
    ⟨fun v ↦ ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩, fun u v h ↦ by
      have hu := u.sum_le
      have hv := v.sum_le
      have hfst : n - u.fst - u.snd = n - v.fst - v.snd := congrArg (@TriangularVertex.fst n) h
      have hsnd : u.snd = v.snd := congrArg (@TriangularVertex.snd n) h
      ext <;> omega⟩
  map_rel_iff' {u v} := by
    have hu := u.sum_le
    have hv := v.sum_le
    change (triangularGridGraph n).Adj ⟨n - u.fst - u.snd, u.snd, _⟩
      ⟨n - v.fst - v.snd, v.snd, _⟩ ↔ (triangularGridGraph (n - y₁)).Adj u v
    simp only [triangularGridGraph_adj]
    omega

/-- Coordinate formula for `Combinatorics.Grid.subTriangleColGeEmbedding`. -/
@[simp, grind =]
lemma subTriangleColGeEmbedding_apply (n y₁ : ℕ) (hy₁ : y₁ ≤ n)
    (v : TriangularVertex (n - y₁)) :
    subTriangleColGeEmbedding n y₁ hy₁ v =
      ⟨n - v.fst - v.snd, v.snd, by have := v.sum_le; omega⟩ := rfl

/-- First coordinate under `Combinatorics.Grid.subTriangleColGeEmbedding`. -/
lemma subTriangleColGeEmbedding_fst (n y₁ : ℕ) (hy₁ : y₁ ≤ n)
    (v : TriangularVertex (n - y₁)) :
    (subTriangleColGeEmbedding n y₁ hy₁ v).fst = n - v.fst - v.snd := rfl

/-- Second coordinate under `Combinatorics.Grid.subTriangleColGeEmbedding`. -/
lemma subTriangleColGeEmbedding_snd (n y₁ : ℕ) (hy₁ : y₁ ≤ n)
    (v : TriangularVertex (n - y₁)) :
    (subTriangleColGeEmbedding n y₁ hy₁ v).snd = v.snd := rfl

/-- Coordinate sum under `Combinatorics.Grid.subTriangleColGeEmbedding` is $n - v_1$. -/
lemma subTriangleColGeEmbedding_coordSum (n y₁ : ℕ) (hy₁ : y₁ ≤ n)
    (v : TriangularVertex (n - y₁)) :
    (subTriangleColGeEmbedding n y₁ hy₁ v).coordSum = n - v.fst := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, subTriangleColGeEmbedding_fst, subTriangleColGeEmbedding_snd]
  omega

/-- The range of `Combinatorics.Grid.subTriangleColGeEmbedding` consists precisely of the vertices
of $T_n$ in columns $y_1, \dots, n$. -/
theorem mem_range_subTriangleColGeEmbedding_iff {n y₁ : ℕ} (hy₁ : y₁ ≤ n)
    {v : TriangularVertex n} :
    v ∈ Set.range (subTriangleColGeEmbedding n y₁ hy₁) ↔ y₁ ≤ v.fst := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu := u.sum_le
    simp only [subTriangleColGeEmbedding_fst]
    omega
  · intro hv
    have hsum := v.sum_le
    refine ⟨⟨n - v.fst - v.snd, v.snd, by omega⟩, ?_⟩
    ext <;> simp; omega

/-- A vertex of $T_{n - y_1}$ lies on the outer diagonal $|v| = n - y_1$ if and only if its image
under `Combinatorics.Grid.subTriangleColGeEmbedding` lies on column $y_1$. -/
theorem subTriangleColGeEmbedding_coordSum_eq_iff {n y₁ : ℕ} (hy₁ : y₁ ≤ n)
    {v : TriangularVertex (n - y₁)} :
    v.coordSum = n - y₁ ↔ (subTriangleColGeEmbedding n y₁ hy₁ v).fst = y₁ := by
  have hv := v.sum_le
  rw [TriangularVertex.coordSum_def, subTriangleColGeEmbedding_fst]
  omega

/-- When $y_1 + y_2 = n$, the upper sub-triangle $\{v \mid y_2 \le v_2\}$ and the right
sub-triangle $\{v \mid y_1 \le v_1\}$ intersect in the single diagonal vertex $(y_1, y_2)$. -/
theorem mem_range_subTriangleRowGeEmbedding_and_colGeEmbedding_iff
    {n y₁ y₂ : ℕ} (hy : y₁ + y₂ = n) {v : TriangularVertex n} :
    (v ∈ Set.range (subTriangleRowGeEmbedding n y₂ (by omega)) ∧
      v ∈ Set.range (subTriangleColGeEmbedding n y₁ (by omega))) ↔
      v = ⟨y₁, y₂, by omega⟩ := by
  rw [mem_range_subTriangleRowGeEmbedding_iff, mem_range_subTriangleColGeEmbedding_iff]
  constructor
  · rintro ⟨h2, h1⟩
    have hsum := v.sum_le
    ext <;> dsimp only <;> omega
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

end SubTriangleEmbeddings

section SimplicialSegmentsAndPackings

/-- The initial segment of size $\min(k, |V(T_n)|)$ in the simplicial ordering of $T_n$,
consisting of all vertices with `simplicialRank < k`. -/
def simplicialInit (n k : ℕ) : Finset (TriangularVertex n) :=
  Finset.univ.filter fun v ↦ v.simplicialRank < k

/-- Definitional unfolding of `Combinatorics.Grid.simplicialInit`. -/
lemma simplicialInit_def (n k : ℕ) :
    simplicialInit n k = Finset.univ.filter fun v ↦ v.simplicialRank < k := rfl

/-- Membership characterization for `Combinatorics.Grid.simplicialInit`. -/
@[simp, grind =]
lemma mem_simplicialInit {n k : ℕ} {v : TriangularVertex n} :
    v ∈ simplicialInit n k ↔ v.simplicialRank < k := by
  simp [simplicialInit_def]

/-- The initial simplicial segment of size $0$ is empty. -/
@[simp, grind =]
lemma simplicialInit_zero (n : ℕ) : simplicialInit n 0 = ∅ := by
  ext v
  simp

/-- For $k \ge |V(T_n)|$, `Combinatorics.Grid.simplicialInit` $n$ $k$ is all of $V(T_n)$. -/
lemma simplicialInit_eq_univ {n k : ℕ} (hk : Fintype.card (TriangularVertex n) ≤ k) :
    simplicialInit n k = Finset.univ := by
  ext v
  simp only [mem_simplicialInit, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le v.simplicialRank_lt_card hk

/-- `Combinatorics.Grid.simplicialInit` is monotone in its size parameter $k$. -/
lemma simplicialInit_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    simplicialInit n k₁ ⊆ simplicialInit n k₂ := by
  intro v hv
  rw [mem_simplicialInit] at hv ⊢
  omega

/-- The final segment of size $\min(k, |V(T_n)|)$ in the simplicial ordering of $T_n$, defined
without truncated subtraction as $\{v \mid |V(T_n)| \le \mathrm{simplicialRank}(v) + k\}$. -/
def simplicialFinal (n k : ℕ) : Finset (TriangularVertex n) :=
  Finset.univ.filter fun v ↦ Fintype.card (TriangularVertex n) ≤ v.simplicialRank + k

/-- Definitional unfolding of `Combinatorics.Grid.simplicialFinal`. -/
lemma simplicialFinal_def (n k : ℕ) :
    simplicialFinal n k =
      Finset.univ.filter fun v ↦ Fintype.card (TriangularVertex n) ≤ v.simplicialRank + k := rfl

/-- Membership characterization for `Combinatorics.Grid.simplicialFinal`. -/
@[simp, grind =]
lemma mem_simplicialFinal {n k : ℕ} {v : TriangularVertex n} :
    v ∈ simplicialFinal n k ↔ Fintype.card (TriangularVertex n) ≤ v.simplicialRank + k := by
  simp [simplicialFinal_def]

/-- The final simplicial segment of size $0$ is empty. -/
@[simp, grind =]
lemma simplicialFinal_zero (n : ℕ) : simplicialFinal n 0 = ∅ := by
  ext v
  have hlt := v.simplicialRank_lt_card
  simp only [mem_simplicialFinal, Nat.add_zero, Finset.notMem_empty, iff_false]
  omega

/-- For $k \ge |V(T_n)|$, `Combinatorics.Grid.simplicialFinal` $n$ $k$ is all of $V(T_n)$. -/
lemma simplicialFinal_eq_univ {n k : ℕ} (hk : Fintype.card (TriangularVertex n) ≤ k) :
    simplicialFinal n k = Finset.univ := by
  ext v
  simp only [mem_simplicialFinal, Finset.mem_univ, iff_true]
  omega

/-- `Combinatorics.Grid.simplicialFinal` is monotone in its size parameter $k$. -/
lemma simplicialFinal_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    simplicialFinal n k₁ ⊆ simplicialFinal n k₂ := by
  intro v hv
  rw [mem_simplicialFinal] at hv ⊢
  omega

/-- The complement of `Combinatorics.Grid.simplicialInit` $n$ $k$ is the final simplicial segment
of size $|V(T_n)| - k$. -/
theorem compl_simplicialInit (n k : ℕ) :
    (simplicialInit n k)ᶜ = simplicialFinal n (Fintype.card (TriangularVertex n) - k) := by
  ext v
  have hlt := v.simplicialRank_lt_card
  simp only [Finset.mem_compl, mem_simplicialInit, mem_simplicialFinal]
  omega

/-- The complement of `Combinatorics.Grid.simplicialFinal` $n$ $k$ is the initial simplicial
segment of size $|V(T_n)| - k$. -/
theorem compl_simplicialFinal (n k : ℕ) :
    (simplicialFinal n k)ᶜ = simplicialInit n (Fintype.card (TriangularVertex n) - k) := by
  ext v
  have hlt := v.simplicialRank_lt_card
  simp only [Finset.mem_compl, mem_simplicialFinal, mem_simplicialInit]
  omega

/-- For $k \le |V(T_n)|$, the initial simplicial segment has cardinality $k$. -/
theorem card_simplicialInit {n k : ℕ} (hk : k ≤ Fintype.card (TriangularVertex n)) :
    (simplicialInit n k).card = k := by
  have hcard : (simplicialInit n k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun v _ ↦ v.simplicialRank) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_range.mpr (mem_simplicialInit.mp hv)
    · intro u _ v _ h
      exact TriangularVertex.simplicialRank_injective h
    · intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjlt : j < (n + 1) * (n + 2) / 2 := by
        rw [← card_triangularVertex]
        exact lt_of_lt_of_le hjk hk
      refine ⟨(simplicialEquiv n).symm ⟨j, hjlt⟩, ?_, ?_⟩
      · rw [mem_simplicialInit, simplicialRank_simplicialEquiv_symm]
        exact hjk
      · exact simplicialRank_simplicialEquiv_symm n ⟨j, hjlt⟩
  simpa only [Finset.card_range] using hcard

/-- For $k \le |V(T_n)|$, the final simplicial segment has cardinality $k$. -/
theorem card_simplicialFinal {n k : ℕ} (hk : k ≤ Fintype.card (TriangularVertex n)) :
    (simplicialFinal n k).card = k := by
  have hcompl := congrArg Finset.card (compl_simplicialFinal n k)
  rw [Finset.card_compl, card_simplicialInit (Nat.sub_le _ _)] at hcompl
  have hle : (simplicialFinal n k).card ≤ Fintype.card (TriangularVertex n) := Finset.card_le_univ _
  omega

/-- The $0$-indexed position of a vertex $v$ of $T_n$ in the row-packing ordering, which fills
rows from bottom ($b = 0$) to top ($b = n$) and left to right ($a = 0, \dots, n - b$) within each
row. -/
def TriangularVertex.rowPackingRank {n : ℕ} (v : TriangularVertex n) : ℕ :=
  ((n + 1) * (n + 2) / 2 - (n + 1 - v.snd) * (n + 2 - v.snd) / 2) + v.fst

/-- Definitional unfolding of `Combinatorics.Grid.TriangularVertex.rowPackingRank`. -/
lemma TriangularVertex.rowPackingRank_def {n : ℕ} (v : TriangularVertex n) :
    v.rowPackingRank =
      ((n + 1) * (n + 2) / 2 - (n + 1 - v.snd) * (n + 2 - v.snd) / 2) + v.fst := rfl

/-- Exact duality relating `Combinatorics.Grid.TriangularVertex.rowPackingRank` and
`Combinatorics.Grid.TriangularVertex.simplicialRank` via the vertical reflection
`Combinatorics.Grid.triangularGridFlipSndIso`. -/
theorem TriangularVertex.rowPackingRank_add_flipSndIso_simplicialRank {n : ℕ}
    (v : TriangularVertex n) :
    v.rowPackingRank + (triangularGridFlipSndIso n v).simplicialRank + 1 =
      Fintype.card (TriangularVertex n) := by
  rw [rowPackingRank_def, simplicialRank_def, triangularGridFlipSndIso_coordSum,
    triangularGridFlipSndIso_snd, card_triangularVertex]
  have hsum := v.sum_le
  have h1 : n + 1 - v.snd = n - v.snd + 1 := by omega
  have h2 : n + 2 - v.snd = n - v.snd + 2 := by omega
  rw [h1, h2]
  have hle : (n - v.snd + 1) * (n - v.snd + 2) / 2 ≤ (n + 1) * (n + 2) / 2 :=
    tri_mono (by omega)
  have hsucc := tri_succ (n - v.snd)
  omega

/-- The row-packing rank of every vertex of $T_n$ is strictly less than $|V(T_n)|$. -/
lemma TriangularVertex.rowPackingRank_lt_card {n : ℕ} (v : TriangularVertex n) :
    v.rowPackingRank < Fintype.card (TriangularVertex n) := by
  have h := v.rowPackingRank_add_flipSndIso_simplicialRank
  omega

/-- The row-packing rank of every vertex of $T_n$ is strictly less than $(n + 1)(n + 2) / 2$. -/
lemma TriangularVertex.rowPackingRank_lt {n : ℕ} (v : TriangularVertex n) :
    v.rowPackingRank < (n + 1) * (n + 2) / 2 := by
  rw [← card_triangularVertex]
  exact v.rowPackingRank_lt_card

/-- Order characterization of `Combinatorics.Grid.TriangularVertex.rowPackingRank`: $u$ precedes
$v$ in the row-packing ordering if and only if $u$ lies in a lower row ($u_2 < v_2$), or in the
same row to the left of $v$ ($u_2 = v_2$ and $u_1 < v_1$). -/
theorem TriangularVertex.rowPackingRank_lt_iff {n : ℕ} {u v : TriangularVertex n} :
    u.rowPackingRank < v.rowPackingRank ↔ u.snd < v.snd ∨ (u.snd = v.snd ∧ u.fst < v.fst) := by
  have hu := u.rowPackingRank_add_flipSndIso_simplicialRank
  have hv := v.rowPackingRank_add_flipSndIso_simplicialRank
  have hiff :
      u.rowPackingRank < v.rowPackingRank ↔
        (triangularGridFlipSndIso n v).simplicialRank <
          (triangularGridFlipSndIso n u).simplicialRank := by
    omega
  rw [hiff, TriangularVertex.simplicialRank_lt_iff]
  simp only [triangularGridFlipSndIso_coordSum, triangularGridFlipSndIso_fst]
  have hu2 := u.snd_le
  have hv2 := v.snd_le
  omega

/-- `Combinatorics.Grid.TriangularVertex.rowPackingRank` is injective on `TriangularVertex n`. -/
theorem TriangularVertex.rowPackingRank_injective {n : ℕ} :
    Function.Injective (@TriangularVertex.rowPackingRank n) := by
  intro u v h
  have hu := u.rowPackingRank_add_flipSndIso_simplicialRank
  have hv := v.rowPackingRank_add_flipSndIso_simplicialRank
  have hflip : triangularGridFlipSndIso n u = triangularGridFlipSndIso n v :=
    TriangularVertex.simplicialRank_injective (by omega)
  exact (triangularGridFlipSndIso n).injective hflip

/-- The row packing of size $\min(k, |V(T_n)|)$ in $T_n$, consisting of the first $k$ vertices in
row-by-row bottom-to-top, left-to-right order. -/
def rowPacking (n k : ℕ) : Finset (TriangularVertex n) :=
  Finset.univ.filter fun v ↦ v.rowPackingRank < k

/-- Definitional unfolding of `Combinatorics.Grid.rowPacking`. -/
lemma rowPacking_def (n k : ℕ) :
    rowPacking n k = Finset.univ.filter fun v ↦ v.rowPackingRank < k := rfl

/-- Membership characterization for `Combinatorics.Grid.rowPacking`. -/
@[simp, grind =]
lemma mem_rowPacking {n k : ℕ} {v : TriangularVertex n} :
    v ∈ rowPacking n k ↔ v.rowPackingRank < k := by
  simp [rowPacking_def]

/-- The row packing of size $0$ is empty. -/
@[simp, grind =]
lemma rowPacking_zero (n : ℕ) : rowPacking n 0 = ∅ := by
  ext v
  simp

/-- For $k \ge |V(T_n)|$, `Combinatorics.Grid.rowPacking` $n$ $k$ is all of $V(T_n)$. -/
lemma rowPacking_eq_univ {n k : ℕ} (hk : Fintype.card (TriangularVertex n) ≤ k) :
    rowPacking n k = Finset.univ := by
  ext v
  simp only [mem_rowPacking, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le v.rowPackingRank_lt_card hk

/-- `Combinatorics.Grid.rowPacking` is monotone in its size parameter $k$. -/
lemma rowPacking_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rowPacking n k₁ ⊆ rowPacking n k₂ := by
  intro v hv
  rw [mem_rowPacking] at hv ⊢
  omega

/-- The ice cream cone packing of size $\min(k, |V(T_n)|)$ in $T_n$, defined as the complement of
the row packing of size $|V(T_n)| - k$. -/
def iceCreamConePacking (n k : ℕ) : Finset (TriangularVertex n) :=
  (rowPacking n (Fintype.card (TriangularVertex n) - k))ᶜ

/-- Definitional unfolding of `Combinatorics.Grid.iceCreamConePacking`. -/
lemma iceCreamConePacking_def (n k : ℕ) :
    iceCreamConePacking n k = (rowPacking n (Fintype.card (TriangularVertex n) - k))ᶜ := rfl

/-- Membership characterization for `Combinatorics.Grid.iceCreamConePacking`. -/
@[simp, grind =]
lemma mem_iceCreamConePacking {n k : ℕ} {v : TriangularVertex n} :
    v ∈ iceCreamConePacking n k ↔ Fintype.card (TriangularVertex n) ≤ v.rowPackingRank + k := by
  have hlt := v.rowPackingRank_lt_card
  simp only [iceCreamConePacking_def, Finset.mem_compl, mem_rowPacking]
  omega

/-- The ice cream cone packing of size $0$ is empty. -/
@[simp, grind =]
lemma iceCreamConePacking_zero (n : ℕ) : iceCreamConePacking n 0 = ∅ := by
  ext v
  have hlt := v.rowPackingRank_lt_card
  simp only [mem_iceCreamConePacking, Nat.add_zero, Finset.notMem_empty, iff_false]
  omega

/-- For $k \ge |V(T_n)|$, `Combinatorics.Grid.iceCreamConePacking` $n$ $k$ is all of $V(T_n)$. -/
lemma iceCreamConePacking_eq_univ {n k : ℕ} (hk : Fintype.card (TriangularVertex n) ≤ k) :
    iceCreamConePacking n k = Finset.univ := by
  ext v
  simp only [mem_iceCreamConePacking, Finset.mem_univ, iff_true]
  omega

/-- `Combinatorics.Grid.iceCreamConePacking` is monotone in its size parameter $k$. -/
lemma iceCreamConePacking_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    iceCreamConePacking n k₁ ⊆ iceCreamConePacking n k₂ := by
  intro v hv
  rw [mem_iceCreamConePacking] at hv ⊢
  omega

/-- The complement of `Combinatorics.Grid.rowPacking` $n$ $k$ is the ice cream cone packing of
size $|V(T_n)| - k$. -/
theorem compl_rowPacking (n k : ℕ) :
    (rowPacking n k)ᶜ = iceCreamConePacking n (Fintype.card (TriangularVertex n) - k) := by
  ext v
  have hlt := v.rowPackingRank_lt_card
  simp only [Finset.mem_compl, mem_rowPacking, mem_iceCreamConePacking]
  omega

/-- The complement of `Combinatorics.Grid.iceCreamConePacking` $n$ $k$ is the row packing of size
$|V(T_n)| - k$. -/
theorem compl_iceCreamConePacking (n k : ℕ) :
    (iceCreamConePacking n k)ᶜ = rowPacking n (Fintype.card (TriangularVertex n) - k) := by
  rw [iceCreamConePacking_def, compl_compl]

/-- The vertical reflection `Combinatorics.Grid.triangularGridFlipSndIso` maps the final
simplicial segment of size $k$ onto the row packing of size $k$. -/
theorem image_flipSndIso_simplicialFinal (n k : ℕ) :
    (simplicialFinal n k).image (triangularGridFlipSndIso n) = rowPacking n k := by
  ext v
  simp only [Finset.mem_image, mem_simplicialFinal, mem_rowPacking]
  have hdual := v.rowPackingRank_add_flipSndIso_simplicialRank
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hdu := (triangularGridFlipSndIso n u).rowPackingRank_add_flipSndIso_simplicialRank
    simp only [triangularGridFlipSndIso_involutive] at hdu
    omega
  · intro hv
    refine ⟨triangularGridFlipSndIso n v, ?_, triangularGridFlipSndIso_involutive n v⟩
    omega

/-- The vertical reflection `Combinatorics.Grid.triangularGridFlipSndIso` maps the initial
simplicial segment of size $k$ onto the ice cream cone packing of size $k$. -/
theorem image_flipSndIso_simplicialInit (n k : ℕ) :
    (simplicialInit n k).image (triangularGridFlipSndIso n) = iceCreamConePacking n k := by
  ext v
  simp only [Finset.mem_image, mem_simplicialInit, mem_iceCreamConePacking]
  have hdual := v.rowPackingRank_add_flipSndIso_simplicialRank
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hdu := (triangularGridFlipSndIso n u).rowPackingRank_add_flipSndIso_simplicialRank
    simp only [triangularGridFlipSndIso_involutive] at hdu
    omega
  · intro hv
    refine ⟨triangularGridFlipSndIso n v, ?_, triangularGridFlipSndIso_involutive n v⟩
    omega

/-- The vertical reflection `Combinatorics.Grid.triangularGridFlipSndIso` maps the row packing of
size $k$ onto the final simplicial segment of size $k$. -/
theorem image_flipSndIso_rowPacking (n k : ℕ) :
    (rowPacking n k).image (triangularGridFlipSndIso n) = simplicialFinal n k := by
  rw [← image_flipSndIso_simplicialFinal, Finset.image_image]
  have hid : (triangularGridFlipSndIso n ∘ triangularGridFlipSndIso n) = id := by
    funext v
    exact triangularGridFlipSndIso_involutive n v
  simp [hid]

/-- The vertical reflection `Combinatorics.Grid.triangularGridFlipSndIso` maps the ice cream cone
packing of size $k$ onto the initial simplicial segment of size $k$. -/
theorem image_flipSndIso_iceCreamConePacking (n k : ℕ) :
    (iceCreamConePacking n k).image (triangularGridFlipSndIso n) = simplicialInit n k := by
  rw [← image_flipSndIso_simplicialInit, Finset.image_image]
  have hid : (triangularGridFlipSndIso n ∘ triangularGridFlipSndIso n) = id := by
    funext v
    exact triangularGridFlipSndIso_involutive n v
  simp [hid]

/-- For $k \le |V(T_n)|$, the row packing of size $k$ has cardinality $k$. -/
theorem card_rowPacking {n k : ℕ} (hk : k ≤ Fintype.card (TriangularVertex n)) :
    (rowPacking n k).card = k := by
  rw [← image_flipSndIso_simplicialFinal,
    Finset.card_image_of_injective _ (triangularGridFlipSndIso n).injective,
    card_simplicialFinal hk]

/-- For $k \le |V(T_n)|$, the ice cream cone packing of size $k$ has cardinality $k$. -/
theorem card_iceCreamConePacking {n k : ℕ} (hk : k ≤ Fintype.card (TriangularVertex n)) :
    (iceCreamConePacking n k).card = k := by
  rw [← image_flipSndIso_simplicialInit,
    Finset.card_image_of_injective _ (triangularGridFlipSndIso n).injective,
    card_simplicialInit hk]

end SimplicialSegmentsAndPackings

end Combinatorics.Grid
