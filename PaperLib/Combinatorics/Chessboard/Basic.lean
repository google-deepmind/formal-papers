module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Group.Abs

/-!
# Chessboard Regions and Classical Chessboard Graphs

This module develops rectangular chessboard regions on $\mathbb{Z} \times \mathbb{Z}$, standard
chessboard domains (square boards, rectangular boards, the quarter plane, and the whole plane),
classical chessboard adjacency relations and simple graphs (Rook, Bishop, Queen, $r$-King, and
King graphs), type-level Queen graphs on `Fin n × Fin n`, `Fin p × Fin q`, `ℕ × ℕ`, and `ℤ × ℤ`,
and canonical bundled graph isomorphisms (`≃g`) realizing symmetries and domain identifications.

## Main declarations

- **Rectangular boards and standard chessboards**:
  `Combinatorics.Chessboard.IsRectangularBoard`, `Combinatorics.Chessboard.isRectangularBoard_def`,
  `Combinatorics.Chessboard.isRectangularBoard_iff`, `Combinatorics.Chessboard.rectBoard`,
  `Combinatorics.Chessboard.squareBoard`, `Combinatorics.Chessboard.quarterPlaneBoard`,
  `Combinatorics.Chessboard.wholePlaneBoard`, closure under translation/transposition/negation
  (`IsRectangularBoard.vadd`, `IsRectangularBoard.image_swap`, `IsRectangularBoard.neg`),
  finiteness and cardinalities (`card_rectBoard`, `card_squareBoard`, `ncard_rectBoard`,
  `ncard_squareBoard`), and exhaustion (`iUnion_squareBoard`).
- **Chessboard adjacencies and graphs**:
  `Combinatorics.Chessboard.rookAdj`, `Combinatorics.Chessboard.bishopAdj`,
  `Combinatorics.Chessboard.queenAdj`, `Combinatorics.Chessboard.rKingAdj`,
  `Combinatorics.Chessboard.kingAdj`, their simple graphs `rookGraph`, `bishopGraph`, `queenGraph`,
  `rKingGraph`, `kingGraph`, type-level Queen graphs `queenGraphFin`, `queenGraphRectFin`,
  `queenGraphNat`, `queenGraphInt`, and structural comparisons
  `queenGraph_eq_rookGraph_sup_bishopGraph` and `kingGraph_le_queenGraph`.
- **Canonical bundled graph isomorphisms (`≃g`)**:
  `Combinatorics.Chessboard.rookGraphRectIso`, `Combinatorics.Chessboard.rookGraphSquareIso`,
  `Combinatorics.Chessboard.queenGraphFinIso`, `Combinatorics.Chessboard.queenGraphRectFinIso`,
  `Combinatorics.Chessboard.queenGraphNatIso`, `Combinatorics.Chessboard.queenGraphIntIso`,
  `Combinatorics.Chessboard.queenGraphTranslateIso`, `Combinatorics.Chessboard.queenGraphSwapIso`,
  `Combinatorics.Chessboard.queenGraphNegIso`, and
  `Combinatorics.Chessboard.queenGraphWholePlaneNegIso`.
- **Non-vacuity and separation witnesses**:
  `Combinatorics.Chessboard.isRectangularBoard_squareBoard_two`,
  `Combinatorics.Chessboard.not_isRectangularBoard_diagPair`, and concrete adjacency/non-adjacency
  witnesses on `squareBoard 3` for `queenGraph`, `rookGraph`, `bishopGraph`, and `kingGraph`.

## References

* Fernando Martin-Maroto, Gonzalo G. de Polavieja, *Algebraic Machine Learning*,
  arXiv:1803.05252 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Chessboard

open scoped Pointwise

/-! ### Rectangular boards and standard chessboards -/

section RectangularBoards

/-- A board $B \subseteq \mathbb{Z} \times \mathbb{Z}$ is rectangular if it is a Cartesian
product $I \times J$ of two order-connected subsets $I, J \subseteq \mathbb{Z}$. -/
def IsRectangularBoard (B : Set (ℤ × ℤ)) : Prop :=
  ∃ I J : Set ℤ, I.OrdConnected ∧ J.OrdConnected ∧ B = I ×ˢ J

/-- Definitional unfolding of `Combinatorics.Chessboard.IsRectangularBoard`. -/
lemma isRectangularBoard_def (B : Set (ℤ × ℤ)) :
    IsRectangularBoard B ↔ ∃ I J : Set ℤ, I.OrdConnected ∧ J.OrdConnected ∧ B = I ×ˢ J := Iff.rfl

/-- Product of two order-connected subsets of $\mathbb{Z}$ is a rectangular board. -/
theorem IsRectangularBoard.prod {I J : Set ℤ} (hI : I.OrdConnected) (hJ : J.OrdConnected) :
    IsRectangularBoard (I ×ˢ J) := ⟨I, J, hI, hJ, rfl⟩

/-- Any rectangular board is closed under combining the first coordinate of one cell with the
second coordinate of another cell. -/
theorem IsRectangularBoard.fst_snd_mem {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B)
    {u v : ℤ × ℤ} (hu : u ∈ B) (hv : v ∈ B) : (u.1, v.2) ∈ B := by
  obtain ⟨I, J, _, _, rfl⟩ := hB; exact ⟨hu.1, hv.2⟩

/-- Coordinatewise interval closure of a rectangular board: if $u, v \in B$ and
$u_1 \le w_1 \le v_1$ and $u_2 \le w_2 \le v_2$, then $w \in B$. -/
theorem IsRectangularBoard.mem_of_mem_of_le {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B)
    {u v w : ℤ × ℤ} (hu : u ∈ B) (hv : v ∈ B)
    (h1l : u.1 ≤ w.1) (h1r : w.1 ≤ v.1) (h2l : u.2 ≤ w.2) (h2r : w.2 ≤ v.2) : w ∈ B := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := hB
  exact ⟨hI.out hu.1 hv.1 ⟨h1l, h1r⟩, hJ.out hu.2 hv.2 ⟨h2l, h2r⟩⟩

/-- Intrinsic characterization of `Combinatorics.Chessboard.IsRectangularBoard`: a board $B$ is
rectangular iff it is closed under forming axis-aligned rectangles and coordinate intervals. -/
lemma isRectangularBoard_iff (B : Set (ℤ × ℤ)) :
    IsRectangularBoard B ↔
      (∀ ⦃u v : ℤ × ℤ⦄, u ∈ B → v ∈ B → (u.1, v.2) ∈ B) ∧
        (∀ ⦃u v w : ℤ × ℤ⦄, u ∈ B → v ∈ B → u.1 ≤ w.1 → w.1 ≤ v.1 →
          u.2 ≤ w.2 → w.2 ≤ v.2 → w ∈ B) := by
  refine ⟨fun hB ↦ ⟨fun _ _ hu hv ↦ hB.fst_snd_mem hu hv,
      fun _ _ _ hu hv h1l h1r h2l h2r ↦ hB.mem_of_mem_of_le hu hv h1l h1r h2l h2r⟩, ?_⟩
  rintro ⟨hprod, hinter⟩
  refine ⟨Prod.fst '' B, Prod.snd '' B, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
    exact ⟨(z, u.2), hinter hu (hprod hv hu) hz.1 hz.2 le_rfl le_rfl, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
    exact ⟨(u.1, z), hinter hu (hprod hu hv) le_rfl le_rfl hz.1 hz.2, rfl⟩
  · ext ⟨x, y⟩
    refine ⟨fun hw ↦ ⟨⟨_, hw, rfl⟩, ⟨_, hw, rfl⟩⟩, ?_⟩
    rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact hprod hu hv

/-- Any closed coordinate box `[a₁, b₁] ×ˢ [a₂, b₂]` spanned by corners of a rectangular board
lies inside the board. -/
theorem IsRectangularBoard.prod_Icc_subset {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁₁ : (a₁, a₂) ∈ B) (h₂₂ : (b₁, b₂) ∈ B) :
    Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ⊆ B :=
  fun _ ⟨hx, hy⟩ ↦ hB.mem_of_mem_of_le h₁₁ h₂₂ hx.1 hx.2 hy.1 hy.2

private lemma ordConnected_vadd_int (u : ℤ) {I : Set ℤ} (hI : I.OrdConnected) :
    ((u +ᵥ I) : Set ℤ).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rw [Set.mem_vadd_set] at hx hy ⊢
  obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨z - u, hI.out hx' hy' ⟨le_sub_iff_add_le'.mpr hz.1, sub_le_iff_le_add'.mpr hz.2⟩, ?_⟩
  dsimp [vadd_eq_add]; omega

/-- Translation preserves `Combinatorics.Chessboard.IsRectangularBoard`. -/
theorem IsRectangularBoard.vadd {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B) (u v : ℤ) :
    IsRectangularBoard ((u, v) +ᵥ B) := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := hB
  refine ⟨u +ᵥ I, v +ᵥ J, ordConnected_vadd_int u hI, ordConnected_vadd_int v hJ, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_vadd_set, Set.mem_prod, vadd_eq_add]
  exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩,
    fun ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, Prod.ext h1 h2⟩⟩

/-- Coordinate transposition (`Prod.swap`) preserves
`Combinatorics.Chessboard.IsRectangularBoard`. -/
theorem IsRectangularBoard.image_swap {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B) :
    IsRectangularBoard (Prod.swap '' B) := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := hB; rw [Set.image_swap_prod]; exact IsRectangularBoard.prod hJ hI

/-- Central inversion (`-B`) preserves `Combinatorics.Chessboard.IsRectangularBoard`. -/
theorem IsRectangularBoard.neg {B : Set (ℤ × ℤ)} (hB : IsRectangularBoard B) :
    IsRectangularBoard (-B) := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := hB; rw [Set.neg_prod]
  exact IsRectangularBoard.prod
    ⟨fun _ hx _ hy _ hz ↦ hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
    ⟨fun _ hx _ hy _ hz ↦ hJ.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩

/-- The $p \times q$ rectangular chessboard $\{1, \ldots, p\} \times \{1, \ldots, q\}$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def rectBoard (p q : ℕ) : Set (ℤ × ℤ) := Set.Icc (1 : ℤ) p ×ˢ Set.Icc (1 : ℤ) q

/-- The $n \times n$ square chessboard $\{1, \ldots, n\} \times \{1, \ldots, n\}$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def squareBoard (n : ℕ) : Set (ℤ × ℤ) := Set.Icc (1 : ℤ) n ×ˢ Set.Icc (1 : ℤ) n

/-- The infinite quarter-plane chessboard $\{1, 2, \ldots\} \times \{1, 2, \ldots\}$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def quarterPlaneBoard : Set (ℤ × ℤ) := Set.Ici (1 : ℤ) ×ˢ Set.Ici (1 : ℤ)

/-- The infinite whole-plane chessboard $\mathbb{Z} \times \mathbb{Z}$. -/
def wholePlaneBoard : Set (ℤ × ℤ) := Set.univ

lemma rectBoard_def (p q : ℕ) : rectBoard p q = Set.Icc (1 : ℤ) p ×ˢ Set.Icc (1 : ℤ) q := rfl

lemma squareBoard_def (n : ℕ) : squareBoard n = Set.Icc (1 : ℤ) n ×ˢ Set.Icc (1 : ℤ) n := rfl

lemma quarterPlaneBoard_def : quarterPlaneBoard = Set.Ici (1 : ℤ) ×ˢ Set.Ici (1 : ℤ) := rfl

lemma wholePlaneBoard_def : wholePlaneBoard = (Set.univ : Set (ℤ × ℤ)) := rfl

/-- An $n \times n$ square board equals the $n \times n$ rectangular board. -/
lemma squareBoard_eq_rectBoard (n : ℕ) : squareBoard n = rectBoard n n := rfl

@[simp, grind =] lemma mem_rectBoard_iff {p q : ℕ} {z : ℤ × ℤ} :
    z ∈ rectBoard p q ↔ 1 ≤ z.1 ∧ z.1 ≤ p ∧ 1 ≤ z.2 ∧ z.2 ≤ q := by
  simp only [rectBoard_def, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] lemma mem_squareBoard_iff {n : ℕ} {z : ℤ × ℤ} :
    z ∈ squareBoard n ↔ 1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n := by
  simp only [squareBoard_def, Set.mem_prod, Set.mem_Icc, and_assoc]

@[simp, grind =] lemma mem_quarterPlaneBoard_iff {z : ℤ × ℤ} :
    z ∈ quarterPlaneBoard ↔ 1 ≤ z.1 ∧ 1 ≤ z.2 := Iff.rfl

@[simp, grind =] lemma mem_wholePlaneBoard_iff {z : ℤ × ℤ} :
    z ∈ wholePlaneBoard ↔ True := iff_true_intro trivial

/-- Every rectangular board `Combinatorics.Chessboard.rectBoard` $p$ $q$ is rectangular. -/
theorem isRectangularBoard_rectBoard (p q : ℕ) : IsRectangularBoard (rectBoard p q) :=
  IsRectangularBoard.prod Set.ordConnected_Icc Set.ordConnected_Icc

/-- Every square board `Combinatorics.Chessboard.squareBoard` $n$ is rectangular. -/
theorem isRectangularBoard_squareBoard (n : ℕ) : IsRectangularBoard (squareBoard n) :=
  isRectangularBoard_rectBoard n n

/-- The quarter-plane board `Combinatorics.Chessboard.quarterPlaneBoard` is rectangular. -/
theorem isRectangularBoard_quarterPlaneBoard : IsRectangularBoard quarterPlaneBoard :=
  IsRectangularBoard.prod Set.ordConnected_Ici Set.ordConnected_Ici

/-- The whole-plane board `Combinatorics.Chessboard.wholePlaneBoard` is rectangular. -/
theorem isRectangularBoard_wholePlaneBoard : IsRectangularBoard wholePlaneBoard :=
  ⟨Set.univ, Set.univ, Set.ordConnected_univ, Set.ordConnected_univ, by simp [wholePlaneBoard_def]⟩

/-- Finiteness of `Combinatorics.Chessboard.rectBoard` $p$ $q$. -/
theorem finite_rectBoard (p q : ℕ) : (rectBoard p q).Finite :=
  (Set.finite_Icc (1 : ℤ) p).prod (Set.finite_Icc (1 : ℤ) q)

/-- Finiteness of `Combinatorics.Chessboard.squareBoard` $n$. -/
theorem finite_squareBoard (n : ℕ) : (squareBoard n).Finite := finite_rectBoard n n

/-- Canonical `Fintype` instance on `Combinatorics.Chessboard.rectBoard` $p$ $q$. -/
instance instFintypeRectBoard (p q : ℕ) : Fintype (rectBoard p q) :=
  inferInstanceAs (Fintype ↑(Set.Icc (1 : ℤ) p ×ˢ Set.Icc (1 : ℤ) q))

/-- Canonical `Fintype` instance on `Combinatorics.Chessboard.squareBoard` $n$. -/
instance instFintypeSquareBoard (n : ℕ) : Fintype (squareBoard n) :=
  inferInstanceAs (Fintype (rectBoard n n))

/-- The cardinality of `Combinatorics.Chessboard.rectBoard` $p$ $q$ as a `Fintype` is $p q$. -/
theorem card_rectBoard (p q : ℕ) : Fintype.card (rectBoard p q) = p * q := by
  have h1 : Fintype.card (Set.Icc (1 : ℤ) p) = p := Int.ofNat.inj (by simp)
  have h2 : Fintype.card (Set.Icc (1 : ℤ) q) = q := Int.ofNat.inj (by simp)
  change Fintype.card ↑(Set.Icc (1 : ℤ) p ×ˢ Set.Icc (1 : ℤ) q) = p * q
  rw [Fintype.card_congr (Equiv.Set.prod (Set.Icc (1 : ℤ) p) (Set.Icc (1 : ℤ) q)),
    Fintype.card_prod, h1, h2]

/-- The cardinality of `Combinatorics.Chessboard.squareBoard` $n$ as a `Fintype` is $n^2$. -/
theorem card_squareBoard (n : ℕ) : Fintype.card (squareBoard n) = n ^ 2 := by
  rw [show Fintype.card (squareBoard n) = Fintype.card (rectBoard n n) from rfl,
    card_rectBoard, sq]

/-- The set cardinality `Set.ncard` of `Combinatorics.Chessboard.rectBoard` $p$ $q$ is $p q$. -/
@[simp, grind =] theorem ncard_rectBoard (p q : ℕ) : (rectBoard p q).ncard = p * q := by
  rw [← Set.fintypeCard_eq_ncard, card_rectBoard]

/-- The set cardinality `Set.ncard` of `Combinatorics.Chessboard.squareBoard` $n$ is $n^2$. -/
@[simp, grind =] theorem ncard_squareBoard (n : ℕ) : (squareBoard n).ncard = n ^ 2 := by
  rw [← Set.fintypeCard_eq_ncard, card_squareBoard]

/-- The quarter-plane board is the union of all finite square boards $n \times n$. -/
theorem iUnion_squareBoard : (⋃ n : ℕ, squareBoard n) = quarterPlaneBoard := by
  ext ⟨a, b⟩
  simp only [Set.mem_iUnion, mem_squareBoard_iff, mem_quarterPlaneBoard_iff]
  refine ⟨fun ⟨_, h1, _, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(max a b).toNat, h1, ?_, h2, ?_⟩⟩ <;>
    omega

end RectangularBoards

/-! ### Chessboard adjacencies and graphs -/

section AdjacenciesAndGraphs

/-- Rook adjacency on $\mathbb{Z} \times \mathbb{Z}$: two distinct cells sharing a column
($u_1 = v_1$) or row ($u_2 = v_2$). -/
def rookAdj (u v : ℤ × ℤ) : Prop := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)

/-- Bishop adjacency on $\mathbb{Z} \times \mathbb{Z}$: two distinct cells sharing a diagonal
($u_1 - v_1 = u_2 - v_2$) or antidiagonal ($u_1 - v_1 = v_2 - u_2$). -/
def bishopAdj (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ (u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2)

/-- Queen adjacency on $\mathbb{Z} \times \mathbb{Z}$: two distinct cells sharing a column, row,
diagonal, or antidiagonal. -/
def queenAdj (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2)

/-- $r$-King adjacency on $\mathbb{Z} \times \mathbb{Z}$: two distinct cells at $\ell_\infty$
distance at most $r$. -/
def rKingAdj (r : ℕ) (u v : ℤ × ℤ) : Prop := u ≠ v ∧ |u.1 - v.1| ≤ r ∧ |u.2 - v.2| ≤ r

/-- Standard King adjacency ($1$-King adjacency) on $\mathbb{Z} \times \mathbb{Z}$. -/
def kingAdj (u v : ℤ × ℤ) : Prop := rKingAdj 1 u v

lemma rookAdj_def (u v : ℤ × ℤ) : rookAdj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := Iff.rfl

lemma bishopAdj_def (u v : ℤ × ℤ) :
    bishopAdj u v ↔ u ≠ v ∧ (u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2) := Iff.rfl

lemma queenAdj_def (u v : ℤ × ℤ) :
    queenAdj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2) := Iff.rfl

lemma rKingAdj_def (r : ℕ) (u v : ℤ × ℤ) :
    rKingAdj r u v ↔ u ≠ v ∧ |u.1 - v.1| ≤ r ∧ |u.2 - v.2| ≤ r := Iff.rfl

lemma kingAdj_def (u v : ℤ × ℤ) :
    kingAdj u v ↔ u ≠ v ∧ |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1 := Iff.rfl

/-- Decidability of `Combinatorics.Chessboard.rookAdj`. -/
instance instDecidableRelRookAdj : DecidableRel rookAdj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)))

/-- Decidability of `Combinatorics.Chessboard.bishopAdj`. -/
instance instDecidableRelBishopAdj : DecidableRel bishopAdj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2)))

/-- Decidability of `Combinatorics.Chessboard.queenAdj`. -/
instance instDecidableRelQueenAdj : DecidableRel queenAdj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ u.1 - v.1 = u.2 - v.2 ∨ u.1 - v.1 = v.2 - u.2)))

/-- Decidability of `Combinatorics.Chessboard.rKingAdj`. -/
instance instDecidableRelRKingAdj (r : ℕ) : DecidableRel (rKingAdj r) :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ |u.1 - v.1| ≤ r ∧ |u.2 - v.2| ≤ r))

/-- Decidability of `Combinatorics.Chessboard.kingAdj`. -/
instance instDecidableRelKingAdj : DecidableRel kingAdj := instDecidableRelRKingAdj 1

/-- Diagonal-difference and antidiagonal-sum characterization of
`Combinatorics.Chessboard.bishopAdj`. -/
lemma bishopAdj_iff_sub_or_add {u v : ℤ × ℤ} :
    bishopAdj u v ↔ u ≠ v ∧ (u.1 - u.2 = v.1 - v.2 ∨ u.1 + u.2 = v.1 + v.2) := by
  rw [bishopAdj_def]; constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by omega⟩

/-- Line characterization of `Combinatorics.Chessboard.queenAdj` via $x$, $y$, $x - y$, and
$x + y$. -/
lemma queenAdj_iff_sub_or_add {u v : ℤ × ℤ} :
    queenAdj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ u.1 - u.2 = v.1 - v.2 ∨ u.1 + u.2 = v.1 + v.2) := by
  rw [queenAdj_def]; constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by omega⟩

/-- Absolute-value characterization of `Combinatorics.Chessboard.queenAdj`: two distinct cells are
queen-adjacent iff $u_1 = v_1$, $u_2 = v_2$, or $|u_1 - v_1| = |u_2 - v_2|$. -/
lemma queenAdj_iff_abs {u v : ℤ × ℤ} :
    queenAdj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ |u.1 - v.1| = |u.2 - v.2|) := by
  rw [queenAdj_def]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
  · rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h, abs_sub_comm]))
  · rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases abs_eq_abs.mp h with h' | h' <;>
        [exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inr (Or.inr (by omega)))]

/-- Decomposition of `Combinatorics.Chessboard.queenAdj` as the disjunction of rook and bishop
adjacencies. -/
lemma queenAdj_iff_rookAdj_or_bishopAdj {u v : ℤ × ℤ} :
    queenAdj u v ↔ rookAdj u v ∨ bishopAdj u v := by
  rw [queenAdj_def, rookAdj_def, bishopAdj_def]; tauto

@[simp] lemma rookAdj_irrefl (u : ℤ × ℤ) : ¬ rookAdj u u := fun h ↦ h.1 rfl

@[simp] lemma bishopAdj_irrefl (u : ℤ × ℤ) : ¬ bishopAdj u u := fun h ↦ h.1 rfl

@[simp] lemma queenAdj_irrefl (u : ℤ × ℤ) : ¬ queenAdj u u := fun h ↦ h.1 rfl

@[simp] lemma rKingAdj_irrefl (r : ℕ) (u : ℤ × ℤ) : ¬ rKingAdj r u u := fun h ↦ h.1 rfl

@[simp] lemma kingAdj_irrefl (u : ℤ × ℤ) : ¬ kingAdj u u := rKingAdj_irrefl 1 u

lemma rookAdj_symm {u v : ℤ × ℤ} : rookAdj u v → rookAdj v u := by
  rw [rookAdj_def, rookAdj_def]
  rintro ⟨hne, h | h⟩ <;> [exact ⟨hne.symm, Or.inl h.symm⟩; exact ⟨hne.symm, Or.inr h.symm⟩]

lemma bishopAdj_symm {u v : ℤ × ℤ} : bishopAdj u v → bishopAdj v u := by
  rw [bishopAdj_def, bishopAdj_def]
  rintro ⟨hne, h | h⟩ <;> [exact ⟨hne.symm, Or.inl (by omega)⟩; exact ⟨hne.symm, Or.inr (by omega)⟩]

lemma queenAdj_symm {u v : ℤ × ℤ} : queenAdj u v → queenAdj v u := by
  rw [queenAdj_iff_rookAdj_or_bishopAdj, queenAdj_iff_rookAdj_or_bishopAdj]
  exact Or.imp rookAdj_symm bishopAdj_symm

lemma rKingAdj_symm {r : ℕ} {u v : ℤ × ℤ} : rKingAdj r u v → rKingAdj r v u := by
  rw [rKingAdj_def, rKingAdj_def]
  rintro ⟨hne, h1, h2⟩; exact ⟨hne.symm, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

lemma kingAdj_symm {u v : ℤ × ℤ} : kingAdj u v → kingAdj v u := rKingAdj_symm

lemma rookAdj_comm {u v : ℤ × ℤ} : rookAdj u v ↔ rookAdj v u := ⟨rookAdj_symm, rookAdj_symm⟩

lemma bishopAdj_comm {u v : ℤ × ℤ} : bishopAdj u v ↔ bishopAdj v u :=
  ⟨bishopAdj_symm, bishopAdj_symm⟩

lemma queenAdj_comm {u v : ℤ × ℤ} : queenAdj u v ↔ queenAdj v u := ⟨queenAdj_symm, queenAdj_symm⟩

lemma rKingAdj_comm {r : ℕ} {u v : ℤ × ℤ} : rKingAdj r u v ↔ rKingAdj r v u :=
  ⟨rKingAdj_symm, rKingAdj_symm⟩

lemma kingAdj_comm {u v : ℤ × ℤ} : kingAdj u v ↔ kingAdj v u := rKingAdj_comm

/-- The Rook simple graph on a subset $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def rookGraph (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := rookAdj u.val v.val
  symm := ⟨fun _ _ h ↦ rookAdj_symm h⟩
  loopless := ⟨fun _ h ↦ rookAdj_irrefl _ h⟩

/-- The Bishop simple graph on a subset $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def bishopGraph (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := bishopAdj u.val v.val
  symm := ⟨fun _ _ h ↦ bishopAdj_symm h⟩
  loopless := ⟨fun _ h ↦ bishopAdj_irrefl _ h⟩

/-- The Queen simple graph on a subset $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def queenGraph (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := queenAdj u.val v.val
  symm := ⟨fun _ _ h ↦ queenAdj_symm h⟩
  loopless := ⟨fun _ h ↦ queenAdj_irrefl _ h⟩

/-- The $r$-King simple graph on a subset $B \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def rKingGraph (r : ℕ) (B : Set (ℤ × ℤ)) : SimpleGraph B where
  Adj u v := rKingAdj r u.val v.val
  symm := ⟨fun _ _ h ↦ rKingAdj_symm h⟩
  loopless := ⟨fun _ h ↦ rKingAdj_irrefl r _ h⟩

/-- The standard King simple graph (`r = 1`) on a subset $B \subseteq \mathbb{Z} \times \mathbb{Z}$.
-/
def kingGraph (B : Set (ℤ × ℤ)) : SimpleGraph B := rKingGraph 1 B

@[simp, grind =] lemma rookGraph_adj {B : Set (ℤ × ℤ)} {u v : B} :
    (rookGraph B).Adj u v ↔ rookAdj u.val v.val := Iff.rfl

@[simp, grind =] lemma bishopGraph_adj {B : Set (ℤ × ℤ)} {u v : B} :
    (bishopGraph B).Adj u v ↔ bishopAdj u.val v.val := Iff.rfl

@[simp, grind =] lemma queenGraph_adj {B : Set (ℤ × ℤ)} {u v : B} :
    (queenGraph B).Adj u v ↔ queenAdj u.val v.val := Iff.rfl

@[simp, grind =] lemma rKingGraph_adj {r : ℕ} {B : Set (ℤ × ℤ)} {u v : B} :
    (rKingGraph r B).Adj u v ↔ rKingAdj r u.val v.val := Iff.rfl

@[simp, grind =] lemma kingGraph_adj {B : Set (ℤ × ℤ)} {u v : B} :
    (kingGraph B).Adj u v ↔ kingAdj u.val v.val := Iff.rfl

/-- Decidability of adjacency in `Combinatorics.Chessboard.rookGraph`. -/
instance instDecidableRelRookGraphAdj (B : Set (ℤ × ℤ)) : DecidableRel (rookGraph B).Adj :=
  fun u v ↦ instDecidableRelRookAdj u.val v.val

/-- Decidability of adjacency in `Combinatorics.Chessboard.bishopGraph`. -/
instance instDecidableRelBishopGraphAdj (B : Set (ℤ × ℤ)) : DecidableRel (bishopGraph B).Adj :=
  fun u v ↦ instDecidableRelBishopAdj u.val v.val

/-- Decidability of adjacency in `Combinatorics.Chessboard.queenGraph`. -/
instance instDecidableRelQueenGraphAdj (B : Set (ℤ × ℤ)) : DecidableRel (queenGraph B).Adj :=
  fun u v ↦ instDecidableRelQueenAdj u.val v.val

/-- Decidability of adjacency in `Combinatorics.Chessboard.rKingGraph`. -/
instance instDecidableRelRKingGraphAdj (r : ℕ) (B : Set (ℤ × ℤ)) :
    DecidableRel (rKingGraph r B).Adj :=
  fun u v ↦ instDecidableRelRKingAdj r u.val v.val

/-- Decidability of adjacency in `Combinatorics.Chessboard.kingGraph`. -/
instance instDecidableRelKingGraphAdj (B : Set (ℤ × ℤ)) : DecidableRel (kingGraph B).Adj :=
  instDecidableRelRKingGraphAdj 1 B

/-- The Queen graph on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$. -/
def queenGraphRectFin (p q : ℕ) : SimpleGraph (Fin p × Fin q) where
  Adj u v := queenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ))
  symm := ⟨fun _ _ h ↦ queenAdj_symm h⟩
  loopless := ⟨fun _ h ↦ queenAdj_irrefl _ h⟩

/-- The Queen graph on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
def queenGraphFin (n : ℕ) : SimpleGraph (Fin n × Fin n) := queenGraphRectFin n n

/-- The Queen graph on $\mathbb{N} \times \mathbb{N}$. -/
def queenGraphNat : SimpleGraph (ℕ × ℕ) where
  Adj u v := queenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ))
  symm := ⟨fun _ _ h ↦ queenAdj_symm h⟩
  loopless := ⟨fun _ h ↦ queenAdj_irrefl _ h⟩

/-- The Queen graph on $\mathbb{Z} \times \mathbb{Z}$. -/
def queenGraphInt : SimpleGraph (ℤ × ℤ) where
  Adj u v := queenAdj u v
  symm := ⟨fun _ _ h ↦ queenAdj_symm h⟩
  loopless := ⟨fun _ h ↦ queenAdj_irrefl _ h⟩

@[simp, grind =] lemma queenGraphRectFin_adj {p q : ℕ} {u v : Fin p × Fin q} :
    (queenGraphRectFin p q).Adj u v ↔
      queenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) := Iff.rfl

@[simp, grind =] lemma queenGraphFin_adj {n : ℕ} {u v : Fin n × Fin n} :
    (queenGraphFin n).Adj u v ↔
      queenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) := Iff.rfl

@[simp, grind =] lemma queenGraphNat_adj {u v : ℕ × ℕ} :
    queenGraphNat.Adj u v ↔ queenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) := Iff.rfl

@[simp, grind =] lemma queenGraphInt_adj {u v : ℤ × ℤ} :
    queenGraphInt.Adj u v ↔ queenAdj u v := Iff.rfl

/-- Decidability of adjacency in `Combinatorics.Chessboard.queenGraphRectFin`. -/
instance instDecidableRelQueenGraphRectFinAdj (p q : ℕ) :
    DecidableRel (queenGraphRectFin p q).Adj :=
  fun u v ↦ instDecidableRelQueenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ))

/-- Decidability of adjacency in `Combinatorics.Chessboard.queenGraphFin`. -/
instance instDecidableRelQueenGraphFinAdj (n : ℕ) : DecidableRel (queenGraphFin n).Adj :=
  instDecidableRelQueenGraphRectFinAdj n n

/-- Decidability of adjacency in `Combinatorics.Chessboard.queenGraphNat`. -/
instance instDecidableRelQueenGraphNatAdj : DecidableRel queenGraphNat.Adj :=
  fun u v ↦ instDecidableRelQueenAdj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ))

/-- Decidability of adjacency in `Combinatorics.Chessboard.queenGraphInt`. -/
instance instDecidableRelQueenGraphIntAdj : DecidableRel queenGraphInt.Adj :=
  instDecidableRelQueenAdj

/-- The Queen graph is the supremum (edge union) of the Rook graph and the Bishop graph. -/
theorem queenGraph_eq_rookGraph_sup_bishopGraph (B : Set (ℤ × ℤ)) :
    queenGraph B = rookGraph B ⊔ bishopGraph B := by
  ext u v
  simp only [queenGraph_adj, SimpleGraph.sup_adj, rookGraph_adj, bishopGraph_adj,
    queenAdj_iff_rookAdj_or_bishopAdj]

private lemma eq_or_abs_sub_eq_one_of_abs_sub_le_one {a b : ℤ} (h : |a - b| ≤ 1) :
    a = b ∨ |a - b| = 1 := by
  rw [abs_le] at h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · right; rw [abs_of_neg (sub_neg.mpr hlt)]; omega
  · left; exact heq
  · right; rw [abs_of_pos (sub_pos.mpr hgt)]; omega

/-- Every King edge is a Queen edge: `kingGraph B ≤ queenGraph B`. -/
theorem kingGraph_le_queenGraph (B : Set (ℤ × ℤ)) : kingGraph B ≤ queenGraph B := by
  intro u v huv
  rw [kingGraph_adj, kingAdj_def] at huv; rw [queenGraph_adj, queenAdj_iff_abs]
  refine ⟨huv.1, ?_⟩
  rcases eq_or_abs_sub_eq_one_of_abs_sub_le_one huv.2.1 with ha | ha <;>
    rcases eq_or_abs_sub_eq_one_of_abs_sub_le_one huv.2.2 with hb | hb
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (ha.trans hb.symm))

end AdjacenciesAndGraphs

/-! ### Canonical bundled graph isomorphisms -/

section GraphIsomorphisms

open SimpleGraph

/-- Canonical equivalence between `rectBoard p q` and `Fin p × Fin q` sending `(a, b)` to
`((a - 1).toNat, (b - 1).toNat)`. -/
def rectBoardEquivFin (p q : ℕ) : rectBoard p q ≃ Fin p × Fin q where
  toFun u :=
    ( ⟨(u.val.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩,
      ⟨(u.val.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩ )
  invFun w := ⟨((w.1 : ℤ) + 1, (w.2 : ℤ) + 1), by rw [mem_rectBoard_iff]; omega⟩
  left_inv u := by have := mem_rectBoard_iff.mp u.property; ext <;> dsimp <;> omega
  right_inv w := by ext <;> dsimp <;> omega

@[simp] lemma rectBoardEquivFin_apply {p q : ℕ} (u : rectBoard p q) :
    rectBoardEquivFin p q u =
      ( ⟨(u.val.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩,
        ⟨(u.val.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩ ) := rfl

@[simp] lemma rectBoardEquivFin_symm_apply {p q : ℕ} (w : Fin p × Fin q) :
    ((rectBoardEquivFin p q).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- The Rook graph on the $p \times q$ rectangular board is canonically isomorphic to the Cartesian
box product $K_p \mathbin{\square} K_q$
(`(⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))`). -/
def rookGraphRectIso (p q : ℕ) :
    rookGraph (rectBoard p q) ≃g (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q)) where
  toEquiv := rectBoardEquivFin p q
  map_rel_iff' {u v} := by
    rw [boxProd_adj, top_adj, top_adj, rookGraph_adj, rookAdj_def]
    have hu := mem_rectBoard_iff.mp u.property; have hv := mem_rectBoard_iff.mp v.property
    have h1 : (rectBoardEquivFin p q u).1 = (rectBoardEquivFin p q v).1 ↔ u.val.1 = v.val.1 := by
      simp only [rectBoardEquivFin, Equiv.coe_fn_mk, Fin.ext_iff]; omega
    have h2 : (rectBoardEquivFin p q u).2 = (rectBoardEquivFin p q v).2 ↔ u.val.2 = v.val.2 := by
      simp only [rectBoardEquivFin, Equiv.coe_fn_mk, Fin.ext_iff]; omega
    change ((rectBoardEquivFin p q u).1 ≠ (rectBoardEquivFin p q v).1 ∧
          (rectBoardEquivFin p q u).2 = (rectBoardEquivFin p q v).2 ∨
        (rectBoardEquivFin p q u).2 ≠ (rectBoardEquivFin p q v).2 ∧
          (rectBoardEquivFin p q u).1 = (rectBoardEquivFin p q v).1) ↔
      u.val ≠ v.val ∧ (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2)
    simp only [ne_eq, h1, h2, Prod.ext_iff]; tauto

@[simp, grind =] lemma rookGraphRectIso_apply {p q : ℕ} (u : rectBoard p q) :
    rookGraphRectIso p q u =
      ( ⟨(u.val.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩,
        ⟨(u.val.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩ ) := rfl

@[simp, grind =] lemma rookGraphRectIso_symm_apply {p q : ℕ} (w : Fin p × Fin q) :
    ((rookGraphRectIso p q).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- The Rook graph on the $n \times n$ square board is canonically isomorphic to the Cartesian box
product $K_n \mathbin{\square} K_n$ (`(⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n))`). -/
def rookGraphSquareIso (n : ℕ) :
    rookGraph (squareBoard n) ≃g (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n)) :=
  rookGraphRectIso n n

@[simp, grind =] lemma rookGraphSquareIso_apply {n : ℕ} (u : squareBoard n) :
    rookGraphSquareIso n u =
      ( ⟨(u.val.1 - 1).toNat, by have := mem_squareBoard_iff.mp u.property; omega⟩,
        ⟨(u.val.2 - 1).toNat, by have := mem_squareBoard_iff.mp u.property; omega⟩ ) := rfl

@[simp, grind =] lemma rookGraphSquareIso_symm_apply {n : ℕ} (w : Fin n × Fin n) :
    ((rookGraphSquareIso n).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- Canonical graph isomorphism `queenGraph (rectBoard p q) ≃g queenGraphRectFin p q`. -/
def queenGraphRectFinIso (p q : ℕ) :
    queenGraph (rectBoard p q) ≃g queenGraphRectFin p q where
  toEquiv := rectBoardEquivFin p q
  map_rel_iff' {u v} := by
    rw [queenGraphRectFin_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    have hu := mem_rectBoard_iff.mp u.property; have hv := mem_rectBoard_iff.mp v.property
    simp only [rectBoardEquivFin_apply, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphRectFinIso_apply {p q : ℕ} (u : rectBoard p q) :
    queenGraphRectFinIso p q u =
      ( ⟨(u.val.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩,
        ⟨(u.val.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.property; omega⟩ ) := rfl

@[simp, grind =] lemma queenGraphRectFinIso_symm_apply {p q : ℕ} (w : Fin p × Fin q) :
    ((queenGraphRectFinIso p q).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- Canonical graph isomorphism `queenGraph (squareBoard n) ≃g queenGraphFin n`. -/
def queenGraphFinIso (n : ℕ) : queenGraph (squareBoard n) ≃g queenGraphFin n :=
  queenGraphRectFinIso n n

@[simp, grind =] lemma queenGraphFinIso_apply {n : ℕ} (u : squareBoard n) :
    queenGraphFinIso n u =
      ( ⟨(u.val.1 - 1).toNat, by have := mem_squareBoard_iff.mp u.property; omega⟩,
        ⟨(u.val.2 - 1).toNat, by have := mem_squareBoard_iff.mp u.property; omega⟩ ) := rfl

@[simp, grind =] lemma queenGraphFinIso_symm_apply {n : ℕ} (w : Fin n × Fin n) :
    ((queenGraphFinIso n).symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- Canonical graph isomorphism `queenGraph quarterPlaneBoard ≃g queenGraphNat`. -/
def queenGraphNatIso : queenGraph quarterPlaneBoard ≃g queenGraphNat where
  toEquiv :=
    { toFun := fun u ↦ ((u.val.1 - 1).toNat, (u.val.2 - 1).toNat)
      invFun := fun w ↦ ⟨((w.1 : ℤ) + 1, (w.2 : ℤ) + 1), by rw [mem_quarterPlaneBoard_iff]; omega⟩
      left_inv := fun u ↦ by have :=
        mem_quarterPlaneBoard_iff.mp u.property; ext <;> dsimp <;> omega
      right_inv := fun w ↦ by ext <;> dsimp <;> omega }
  map_rel_iff' {u v} := by
    rw [queenGraphNat_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    have hu := mem_quarterPlaneBoard_iff.mp u.property; have hv :=
      mem_quarterPlaneBoard_iff.mp v.property
    simp only [Equiv.coe_fn_mk, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphNatIso_apply (u : quarterPlaneBoard) :
    queenGraphNatIso u = ((u.val.1 - 1).toNat, (u.val.2 - 1).toNat) := rfl

@[simp, grind =] lemma queenGraphNatIso_symm_apply (w : ℕ × ℕ) :
    (queenGraphNatIso.symm w : ℤ × ℤ) = ((w.1 : ℤ) + 1, (w.2 : ℤ) + 1) := rfl

/-- Canonical graph isomorphism `queenGraph wholePlaneBoard ≃g queenGraphInt`. -/
def queenGraphIntIso : queenGraph wholePlaneBoard ≃g queenGraphInt where
  toEquiv := Equiv.Set.univ (ℤ × ℤ)
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma queenGraphIntIso_apply (u : wholePlaneBoard) :
    queenGraphIntIso u = (u : ℤ × ℤ) := rfl

@[simp, grind =] lemma queenGraphIntIso_symm_apply (w : ℤ × ℤ) :
    (queenGraphIntIso.symm w : ℤ × ℤ) = w := rfl

/-- Translation by $(u, v) \in \mathbb{Z} \times \mathbb{Z}$ induces a canonical graph isomorphism
`queenGraph B ≃g queenGraph ((u, v) +ᵥ B)`. -/
def queenGraphTranslateIso (B : Set (ℤ × ℤ)) (u v : ℤ) :
    queenGraph B ≃g queenGraph ((u, v) +ᵥ B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨(u, v) +ᵥ w.val, Set.vadd_mem_vadd_set w.property⟩
      invFun := fun z ↦
        ⟨(z.val.1 - u, z.val.2 - v), by
          obtain ⟨w, hw, hzw⟩ := Set.mem_vadd_set.mp z.property
          have h1 := congr_arg Prod.fst hzw; have h2 := congr_arg Prod.snd hzw
          dsimp [vadd_eq_add] at h1 h2
          convert hw using 1; ext <;> omega⟩
      left_inv := fun w ↦ by ext <;> dsimp [vadd_eq_add] <;> omega
      right_inv := fun z ↦ by ext <;> dsimp [vadd_eq_add] <;> omega }
  map_rel_iff' {w₁ w₂} := by
    rw [queenGraph_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    simp only [Equiv.coe_fn_mk, vadd_eq_add, Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphTranslateIso_apply (B : Set (ℤ × ℤ)) (u v : ℤ) (w : B) :
    (queenGraphTranslateIso B u v w : ℤ × ℤ) = (u + w.val.1, v + w.val.2) := rfl

@[simp, grind =] lemma queenGraphTranslateIso_symm_apply (B : Set (ℤ × ℤ)) (u v : ℤ)
    (z : ↑((u, v) +ᵥ B)) :
    ((queenGraphTranslateIso B u v).symm z : ℤ × ℤ) = (z.val.1 - u, z.val.2 - v) := rfl

/-- Coordinate transposition `Prod.swap` induces a canonical graph isomorphism
`queenGraph B ≃g queenGraph (Prod.swap '' B)`. -/
def queenGraphSwapIso (B : Set (ℤ × ℤ)) :
    queenGraph B ≃g queenGraph (Prod.swap '' B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨Prod.swap w.val, Set.mem_image_of_mem Prod.swap w.property⟩
      invFun := fun z ↦ ⟨Prod.swap z.val, by
        obtain ⟨w, hw, hzw⟩ := z.property
        rwa [← hzw, Prod.swap_swap]⟩
      left_inv := fun w ↦ Subtype.ext (Prod.swap_swap w.val)
      right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.val) }
  map_rel_iff' {w₁ w₂} := by
    rw [queenGraph_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    simp only [Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphSwapIso_apply (B : Set (ℤ × ℤ)) (w : B) :
    (queenGraphSwapIso B w : ℤ × ℤ) = Prod.swap w.val := rfl

@[simp, grind =] lemma queenGraphSwapIso_symm_apply (B : Set (ℤ × ℤ)) (z : ↑(Prod.swap '' B)) :
    ((queenGraphSwapIso B).symm z : ℤ × ℤ) = Prod.swap z.val := rfl

/-- Central inversion `-` induces a canonical graph isomorphism
`queenGraph B ≃g queenGraph (-B)`. -/
def queenGraphNegIso (B : Set (ℤ × ℤ)) : queenGraph B ≃g queenGraph (-B) where
  toEquiv :=
    { toFun := fun w ↦ ⟨-w.val, Set.neg_mem_neg.mpr w.property⟩
      invFun := fun z ↦ ⟨-z.val, Set.mem_neg.mp z.property⟩
      left_inv := fun w ↦ Subtype.ext (neg_neg w.val)
      right_inv := fun z ↦ Subtype.ext (neg_neg z.val) }
  map_rel_iff' {w₁ w₂} := by
    rw [queenGraph_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    simp only [Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphNegIso_apply (B : Set (ℤ × ℤ)) (w : B) :
    (queenGraphNegIso B w : ℤ × ℤ) = -w.val := rfl

@[simp, grind =] lemma queenGraphNegIso_symm_apply (B : Set (ℤ × ℤ)) (z : ↑(-B)) :
    ((queenGraphNegIso B).symm z : ℤ × ℤ) = -z.val := rfl

/-- Central inversion is a canonical automorphism of `queenGraph wholePlaneBoard`. -/
def queenGraphWholePlaneNegIso : queenGraph wholePlaneBoard ≃g queenGraph wholePlaneBoard where
  toEquiv :=
    { toFun := fun w ↦ ⟨-w.val, Set.mem_univ _⟩
      invFun := fun z ↦ ⟨-z.val, Set.mem_univ _⟩
      left_inv := fun w ↦ Subtype.ext (neg_neg w.val)
      right_inv := fun z ↦ Subtype.ext (neg_neg z.val) }
  map_rel_iff' {w₁ w₂} := by
    rw [queenGraph_adj, queenGraph_adj, queenAdj_def, queenAdj_def]
    simp only [Equiv.coe_fn_mk, Prod.fst_neg, Prod.snd_neg, ne_eq, Prod.ext_iff]; omega

@[simp, grind =] lemma queenGraphWholePlaneNegIso_apply (w : wholePlaneBoard) :
    (queenGraphWholePlaneNegIso w : ℤ × ℤ) = -w.val := rfl

@[simp, grind =] lemma queenGraphWholePlaneNegIso_symm_apply (z : wholePlaneBoard) :
    (queenGraphWholePlaneNegIso.symm z : ℤ × ℤ) = -z.val := rfl

end GraphIsomorphisms

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- A non-trivial positive rectangular-board witness: `squareBoard 2` is rectangular. -/
theorem isRectangularBoard_squareBoard_two : IsRectangularBoard (squareBoard 2) :=
  isRectangularBoard_squareBoard 2

/-- Non-tautology witness: the two-element diagonal set `{(1, 1), (2, 2)}` is not a rectangular
board. -/
theorem not_isRectangularBoard_diagPair :
    ¬ IsRectangularBoard ({(1, 1), (2, 2)} : Set (ℤ × ℤ)) := by
  intro h
  have h12 : ((1 : ℤ), (2 : ℤ)) ∈ ({(1, 1), (2, 2)} : Set (ℤ × ℤ)) :=
    h.fst_snd_mem (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  simp at h12

/-- Concrete adjacency and non-adjacency witness on `queenGraph (squareBoard 3)`. -/
theorem queenGraph_squareBoard_three_adj_witness :
    (queenGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩ ∧
      ¬ (queenGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(2, 3), by rw [mem_squareBoard_iff]; omega⟩ := by decide

/-- Concrete adjacency and non-adjacency witness on `rookGraph (squareBoard 3)`. -/
theorem rookGraph_squareBoard_three_adj_witness :
    (rookGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ ⟨(1, 3), by rw [mem_squareBoard_iff]; omega⟩ ∧
      ¬ (rookGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩ := by decide

/-- Concrete adjacency and non-adjacency witness on `bishopGraph (squareBoard 3)`. -/
theorem bishopGraph_squareBoard_three_adj_witness :
    (bishopGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩ ∧
      ¬ (bishopGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(1, 3), by rw [mem_squareBoard_iff]; omega⟩ := by decide

/-- Concrete adjacency and non-adjacency witness on `kingGraph (squareBoard 3)`. -/
theorem kingGraph_squareBoard_three_adj_witness :
    (kingGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ ⟨(2, 2), by rw [mem_squareBoard_iff]; omega⟩ ∧
      ¬ (kingGraph (squareBoard 3)).Adj
        ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩
        ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩ := by decide

end Witnesses

end Combinatorics.Chessboard
