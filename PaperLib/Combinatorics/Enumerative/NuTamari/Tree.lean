module

public import PaperLib.Combinatorics.Enumerative.NuTamari.Path

/-!
# $\nu$-Trees and the $\nu$-Tamari Rotation Poset

Given a lattice path $\nu = (\nu_0, \dots, \nu_n)$ from $(0,0)$ to $(m,n)$ with
$m = \sum_{i=0}^n \nu_i$, the Ferrers diagram $F_\nu$ consists of all lattice points $(x, y)$
lying weakly above/left of $\nu$ inside the $[0, m] \times [0, n]$ bounding rectangle.
This module formalizes the Ceballos--Padrol--Sarmiento $\nu$-tree model and its rotation poset:

- **Ferrers diagrams & rectangles (`PaperLib.Combinatorics.IsFerrersPoint`,
  `PaperLib.Combinatorics.ferrersFinset`, `PaperLib.Combinatorics.rectFinset`)**: characterizes
  lattice points inside $F_\nu$, establishes row/column monotonicity and equivalence with lying
  weakly left of `(NuPath.bottom ν).toLatticePath`, and provides the bounding rectangle
  `rectFinset p q`.
- **$\nu$-compatibility & pigeonhole bounds (`PaperLib.Combinatorics.NuIncompatible`,
  `PaperLib.Combinatorics.NuCompatible`, `PaperLib.Combinatorics.IsPairwiseNuCompatible`,
  `PaperLib.Combinatorics.IsMaximalCompatible`)**: defines $\nu$-compatibility on $\mathbb{N} \times
  \mathbb{N}$, proves the corner criterion `nuIncompatible_iff_corners`, and establishes the
  pigeonhole bounds `card_le_of_pairwise_nuCompatible` and
  `card_filter_height_le_of_pairwise_nuCompatible`.
- **Left-bounded shape maximality (`PaperLib.Combinatorics.IsLeftBoundedShape`)**: proves that any
  maximal pairwise $\nu$-compatible subset `T` in a left-bounded subshape `D ⊆ ferrersFinset ν`
  contains `(0, n)`, hits every row `y ≤ n`, places a unique non-leftmost node in each column
  `1 ≤ x ≤ m`, has size `m + n + 1`, and is maximal in `ferrersFinset ν`.
- **$\nu$-trees & rotation poset (`PaperLib.Combinatorics.NuTree`,
  `PaperLib.Combinatorics.NuTree.topTree`, `PaperLib.Combinatorics.NuTree.RotationStep`,
  `PaperLib.Combinatorics.NuTree.rotate`, `PaperLib.Combinatorics.NuTreeTamari`)**: proves closure
  of $\nu$-trees under rotation (`isMaximalCompatible_rotate`), constructs `NuTree.topTree`,
  establishes row and column counts (`NuTree.rowCount`, `NuTree.colCount`), and proves antisymmetry
  via strict coordinate-sum monotonicity `NuTree.RotationStep.sum_coords_lt` to obtain
  `PartialOrder (NuTreeTamari ν)`.

## Main declarations

- `PaperLib.Combinatorics.IsFerrersPoint`, `PaperLib.Combinatorics.ferrersFinset`,
  `PaperLib.Combinatorics.rectFinset`: Ferrers lattice points and smallest containing grid
  rectangles.
- `PaperLib.Combinatorics.NuIncompatible`, `PaperLib.Combinatorics.NuCompatible`,
  `PaperLib.Combinatorics.IsPairwiseNuCompatible`, `PaperLib.Combinatorics.IsMaximalCompatible`:
  $\nu$-compatibility predicates and maximal compatible collections.
- `PaperLib.Combinatorics.card_le_of_pairwise_nuCompatible`,
  `PaperLib.Combinatorics.card_filter_height_le_of_pairwise_nuCompatible`,
  `PaperLib.Combinatorics.IsLeftBoundedShape`: pigeonhole cardinality bounds and general shape
  maximality.
- `PaperLib.Combinatorics.NuTree`, `PaperLib.Combinatorics.NuTree.topTree`,
  `PaperLib.Combinatorics.NuTree.rowCount`, `PaperLib.Combinatorics.NuTree.colCount`: $\nu$-trees,
  maximal tree, and reduced row/column vectors.
- `PaperLib.Combinatorics.NuTree.RotationStep`, `PaperLib.Combinatorics.isMaximalCompatible_rotate`,
  `PaperLib.Combinatorics.NuTree.rotate`, `PaperLib.Combinatorics.NuTree.TamariLE`,
  `PaperLib.Combinatorics.NuTreeTamari`: tree rotations and the partial order `NuTreeTamari ν`.

## References

- C. Ceballos, A. Padrol, and C. Sarmiento, *Geometry of $\nu$-Tamari lattices in types $A$ and
  $B$*, Trans. Amer. Math. Soc. **371** (2019), no. 4, 2575–2622, doi:10.1090/tran/7405.
- L.-F. Préville-Ratelle and X. Viennot, *The enumeration of generalized Tamari intervals*,
  Trans. Amer. Math. Soc. **369** (2017), no. 7, 5219–5239, doi:10.1090/tran/7004.
- M. Bousquet-Mélou, É. Fusy, and L.-F. Préville-Ratelle, *The number of intervals in the
  $m$-Tamari lattices*, Electron. J. Combin. **18** (2011), no. 2, Paper 31,
  doi:10.37236/2027.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open Finset

/-! ### Private Helpers -/

section Helpers

private lemma prefixSum_last_eq_eastCount {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    TauCeti.prefixSum (n + 1) ν = NuPath.eastCount ν := by
  rw [TauCeti.prefixSum_of_le le_rfl ν, NuPath.eastCount_def]

private lemma prefixSum_le_eastCount_nat {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : ℕ) :
    TauCeti.prefixSum k ν ≤ NuPath.eastCount ν := by
  rw [← prefixSum_last_eq_eastCount ν]
  rcases le_total k (n + 1) with hk | hk
  · exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hk
  · rw [TauCeti.prefixSum_of_le hk ν, TauCeti.prefixSum_of_le le_rfl ν]

private lemma prefixSum_mono_nat {n : ℕ} (ν : Fin (n + 1) → ℕ) {a b : ℕ} (hab : a ≤ b) :
    TauCeti.prefixSum a ν ≤ TauCeti.prefixSum b ν :=
  TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hab

private lemma card_split_leftmost_nonLeftmost (S SP : Finset (ℕ × ℕ)) :
    SP.card = (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1).card +
        (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1).card := by
  have hunion : SP = (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1) ∪
      (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1) := by
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · intro hp
      by_cases hl : ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1
      · exact Or.inl ⟨hp, hl⟩
      · push Not at hl; exact Or.inr ⟨hp, hl⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1)
      (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1) :=
    Finset.disjoint_left.mpr fun p hL hR ↦ by
      simp only [mem_filter] at hL hR
      rcases hR.2 with ⟨q, hqS, hqy, hqx⟩
      have := hL.2 q hqS hqy
      omega
  rw [← card_union_of_disjoint hdisj, ← hunion]

private lemma sum_sub_one_of_partition {k total : ℕ} (T : Finset (ℕ × ℕ))
    (part : Fin (k + 1) → Finset (ℕ × ℕ))
    (hpart : T = Finset.univ.biUnion part)
    (hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint part)
    (hcard : T.card = total + k + 1)
    (hstep : ∀ i : Fin (k + 1), (part i).card = ((part i).card - 1) + 1) :
    ∑ i : Fin (k + 1), ((part i).card - 1) = total := by
  have hsum_part : ∑ i : Fin (k + 1), (part i).card = total + k + 1 := by
    rw [← card_biUnion hdisj, ← hpart, hcard]
  have hsum_add : ∑ i : Fin (k + 1), (((part i).card - 1) + 1) =
      (∑ i : Fin (k + 1), ((part i).card - 1)) + (k + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have heq : ∑ i : Fin (k + 1), (part i).card =
      ∑ i : Fin (k + 1), (((part i).card - 1) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ hstep i
  omega

end Helpers

/-! ### Ferrers Diagrams and Bounding Rectangles -/

section Ferrers

/-- A lattice point `(x, y) : ℕ × ℕ` lies inside the Ferrers diagram $F_\nu$ if `y ≤ n` and
`x ≤ ∑_{i ≤ y} ν i`. -/
@[expose] def IsFerrersPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 ≤ n ∧ p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν

instance instDecidableIsFerrersPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    Decidable (IsFerrersPoint ν p) :=
  inferInstanceAs (Decidable (p.2 ≤ n ∧ p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν))

/-- Definitional expansion of `IsFerrersPoint`. -/
theorem isFerrersPoint_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsFerrersPoint ν = fun p ↦ p.2 ≤ n ∧ p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν := rfl

/-- Characterization of `IsFerrersPoint ν p`. -/
@[grind =] theorem isFerrersPoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    IsFerrersPoint ν p ↔ p.2 ≤ n ∧ p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν := Iff.rfl

/-- Moving left preserves membership in the Ferrers diagram `F_ν`. -/
theorem IsFerrersPoint.mono_left {n : ℕ} {ν : Fin (n + 1) → ℕ} {p : ℕ × ℕ}
    (hp : IsFerrersPoint ν p) {x : ℕ} (hx : x ≤ p.1) : IsFerrersPoint ν (x, p.2) :=
  ⟨hp.1, hx.trans hp.2⟩

/-- Moving up within `[0, n]` preserves membership in the Ferrers diagram `F_ν`. -/
theorem IsFerrersPoint.mono_up {n : ℕ} {ν : Fin (n + 1) → ℕ} {p : ℕ × ℕ}
    (hp : IsFerrersPoint ν p) {y : ℕ} (hy1 : p.2 ≤ y) (hy2 : y ≤ n) :
    IsFerrersPoint ν (p.1, y) :=
  ⟨hy2, hp.2.trans (prefixSum_mono_nat ν (Nat.add_le_add_right hy1 1))⟩

/-- Moving left and up within `[0, n]` preserves membership in the Ferrers diagram `F_ν`. -/
theorem IsFerrersPoint.mono {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (hp : IsFerrersPoint ν p) (hx : q.1 ≤ p.1) (hy1 : p.2 ≤ q.2) (hy2 : q.2 ≤ n) :
    IsFerrersPoint ν q :=
  (hp.mono_left hx).mono_up hy1 hy2

/-- Any Ferrers point has first coordinate at most `NuPath.eastCount ν`. -/
theorem isFerrersPoint_fst_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {p : ℕ × ℕ}
    (hp : IsFerrersPoint ν p) : p.1 ≤ NuPath.eastCount ν :=
  hp.2.trans (prefixSum_le_eastCount_nat ν (p.2 + 1))

/-- A lattice point `(x, y)` lies in the Ferrers diagram `F_ν` if and only if it lies weakly
left of some vertex of `(NuPath.bottom ν).toLatticePath` at height `y`. -/
theorem isFerrersPoint_iff_exists_vertex_ge {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    IsFerrersPoint ν p ↔
      ∃ x : ℤ, (x, (p.2 : ℤ)) ∈ (NuPath.bottom ν).toLatticePath.vertices ∧ (p.1 : ℤ) ≤ x := by
  set P := (NuPath.bottom ν).toLatticePath
  have hcard_eq : ∀ j : Fin (n + 1),
      (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦ P.eastHeight t ≤ (j.val : ℤ)).card =
        TauCeti.prefixSum (j.val + 1) ν := by
    intro j
    rw [← card_filter_eastHeight_le P j]
    refine TauCeti.prefixSum_congr fun i _ ↦ ?_
    rw [card_filter_eastHeight_eq P i, (NuPath.bottom ν).count_eastHeights_toLatticePath i,
      NuPath.rowSteps_bottom]
  constructor
  · rintro ⟨hy, hx⟩
    let j : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le hy⟩
    refine ⟨((TauCeti.prefixSum (j.val + 1) ν : ℕ) : ℤ), ?_, Int.ofNat_le.mpr hx⟩
    simpa [hcard_eq j] using rightmost_vertex_in_row P j
  · rintro ⟨x, hmem, hle⟩
    have hbd := P.mem_vertices_bounds hmem
    have hymax := P.yMax_mono hbd.1 hbd.2.1 le_rfl
    rw [P.yMax_end] at hymax
    dsimp only at hbd hymax
    have hy : p.2 ≤ n := by omega
    let j : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le hy⟩
    have hle_sum : x ≤ ((TauCeti.prefixSum (j.val + 1) ν : ℕ) : ℤ) := by
      simpa [hcard_eq j] using vertex_fst_le_card_filter P (j := j) hmem
    exact ⟨hy, Int.ofNat_le.mp (hle.trans hle_sum)⟩

/-- Finite set $L_\nu$ of all lattice points in the Ferrers diagram $F_\nu$. -/
@[expose] def ferrersFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 (NuPath.eastCount ν) ×ˢ Finset.Icc 0 n).filter (IsFerrersPoint ν)

/-- Definitional expansion of `ferrersFinset`. -/
theorem ferrersFinset_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    ferrersFinset ν =
      (Finset.Icc 0 (NuPath.eastCount ν) ×ˢ Finset.Icc 0 n).filter (IsFerrersPoint ν) := rfl

/-- Membership in `ferrersFinset ν` is equivalent to `IsFerrersPoint ν`. -/
@[simp, grind =] theorem mem_ferrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {p : ℕ × ℕ} :
    p ∈ ferrersFinset ν ↔ IsFerrersPoint ν p := by
  rw [ferrersFinset_def, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨⟨Nat.zero_le _, isFerrersPoint_fst_le_eastCount hp⟩,
    ⟨Nat.zero_le _, hp.1⟩⟩, hp⟩⟩

/-- The top-left corner `(0, n)` always lies in `ferrersFinset ν`. -/
theorem topLeft_mem_ferrersFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (0, n) ∈ ferrersFinset ν :=
  mem_ferrersFinset.mpr ⟨le_rfl, Nat.zero_le _⟩

/-- Smallest grid rectangle `p □ q` containing `p` and `q`. -/
@[expose] def rectFinset (p q : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (min p.1 q.1) (max p.1 q.1) ×ˢ Finset.Icc (min p.2 q.2) (max p.2 q.2)

/-- Definitional expansion of `rectFinset`. -/
theorem rectFinset_def (p q : ℕ × ℕ) :
    rectFinset p q =
      Finset.Icc (min p.1 q.1) (max p.1 q.1) ×ˢ Finset.Icc (min p.2 q.2) (max p.2 q.2) := rfl

/-- Membership characterization for `rectFinset p q`. -/
@[simp, grind =] theorem mem_rectFinset {p q u : ℕ × ℕ} :
    u ∈ rectFinset p q ↔
      min p.1 q.1 ≤ u.1 ∧ u.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ u.2 ∧ u.2 ≤ max p.2 q.2 := by
  simp only [rectFinset_def, mem_product, mem_Icc, and_assoc]

/-- Symmetry of `rectFinset p q`. -/
theorem rectFinset_symm (p q : ℕ × ℕ) : rectFinset p q = rectFinset q p := by
  simp only [rectFinset_def, min_comm, max_comm]

/-- `p` lies in `rectFinset p q`. -/
theorem left_mem_rectFinset (p q : ℕ × ℕ) : p ∈ rectFinset p q :=
  mem_rectFinset.mpr ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

/-- `q` lies in `rectFinset p q`. -/
theorem right_mem_rectFinset (p q : ℕ × ℕ) : q ∈ rectFinset p q :=
  mem_rectFinset.mpr ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩

/-- Every point of `rectFinset p q` lies in `F_ν` if and only if its bottom-right corner
`(max p.1 q.1, min p.2 q.2)` is a Ferrers point and `max p.2 q.2 ≤ n`. -/
theorem isFerrersPoint_rect_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ} :
    (∀ u ∈ rectFinset p q, IsFerrersPoint ν u) ↔
      IsFerrersPoint ν (max p.1 q.1, min p.2 q.2) ∧ max p.2 q.2 ≤ n := by
  constructor
  · intro h
    have hbr := h (max p.1 q.1, min p.2 q.2) (mem_rectFinset.mpr
      ⟨min_le_max, le_rfl, le_rfl, min_le_max⟩)
    have htl := h (min p.1 q.1, max p.2 q.2) (mem_rectFinset.mpr
      ⟨le_rfl, min_le_max, min_le_max, le_rfl⟩)
    exact ⟨hbr, htl.1⟩
  · rintro ⟨hbr, hmax⟩ u hu
    rw [mem_rectFinset] at hu
    exact hbr.mono hu.2.1 hu.2.2.1 (hu.2.2.2.trans hmax)

/-- For `p, q ∈ ferrersFinset ν`, the rectangle `rectFinset p q` lies in `F_ν` if and only if
its bottom-right corner `(max p.1 q.1, min p.2 q.2)` is a Ferrers point. -/
theorem isFerrersPoint_rect_iff_corner {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ ferrersFinset ν) (hq : q ∈ ferrersFinset ν) :
    (∀ u ∈ rectFinset p q, IsFerrersPoint ν u) ↔
      IsFerrersPoint ν (max p.1 q.1, min p.2 q.2) := by
  have hp2 : p.2 ≤ n := (mem_ferrersFinset.mp hp).1
  have hq2 : q.2 ≤ n := (mem_ferrersFinset.mp hq).1
  rw [isFerrersPoint_rect_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, max_le hp2 hq2⟩⟩

end Ferrers

/-! ### $\nu$-Compatibility and Maximal Collections -/

section Compatibility

/-- Two lattice points `p` and `q` are $\nu$-incompatible if one lies strictly southwest of the
other and their bounding rectangle `rectFinset p q` lies entirely inside the Ferrers diagram
`F_ν`. -/
@[expose] def NuIncompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) : Prop :=
  ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
    ∀ u ∈ rectFinset p q, IsFerrersPoint ν u

/-- Two lattice points `p` and `q` are $\nu$-compatible if they are not $\nu$-incompatible. -/
@[expose] def NuCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) : Prop :=
  ¬ NuIncompatible ν p q

instance instDecidableNuIncompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    Decidable (NuIncompatible ν p q) :=
  inferInstanceAs (Decidable (((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
    ∀ u ∈ rectFinset p q, IsFerrersPoint ν u))

instance instDecidableNuCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    Decidable (NuCompatible ν p q) :=
  inferInstanceAs (Decidable (¬ NuIncompatible ν p q))

/-- Definitional expansion of `NuIncompatible`. -/
theorem nuIncompatible_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuIncompatible ν = fun p q ↦
      ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
        ∀ u ∈ rectFinset p q, IsFerrersPoint ν u := rfl

/-- Characterization of `NuIncompatible ν p q`. -/
theorem nuIncompatible_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    NuIncompatible ν p q ↔
      ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
        ∀ u ∈ rectFinset p q, IsFerrersPoint ν u := Iff.rfl

/-- Definitional expansion of `NuCompatible`. -/
theorem nuCompatible_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuCompatible ν = fun p q ↦ ¬ NuIncompatible ν p q := rfl

/-- Characterization of `NuCompatible ν p q`. -/
theorem nuCompatible_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    NuCompatible ν p q ↔ ¬ NuIncompatible ν p q := Iff.rfl

/-- `NuIncompatible ν` is symmetric. -/
theorem NuIncompatible.symm {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (h : NuIncompatible ν p q) : NuIncompatible ν q p :=
  ⟨h.1.symm, fun u hu ↦ h.2 u (rectFinset_symm p q ▸ hu)⟩

/-- Symmetry equivalence for `NuIncompatible ν`. -/
theorem nuIncompatible_comm {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    NuIncompatible ν p q ↔ NuIncompatible ν q p :=
  ⟨NuIncompatible.symm, NuIncompatible.symm⟩

/-- `NuCompatible ν` is symmetric. -/
theorem NuCompatible.symm {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (h : NuCompatible ν p q) : NuCompatible ν q p :=
  fun hq ↦ h hq.symm

/-- Symmetry equivalence for `NuCompatible ν`. -/
theorem nuCompatible_comm {n : ℕ} (ν : Fin (n + 1) → ℕ) (p q : ℕ × ℕ) :
    NuCompatible ν p q ↔ NuCompatible ν q p :=
  ⟨NuCompatible.symm, NuCompatible.symm⟩

/-- Every lattice point is $\nu$-compatible with itself. -/
@[simp] theorem nuCompatible_self {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    NuCompatible ν p p := by
  intro ⟨h, _⟩
  omega

/-- Corner characterization of $\nu$-incompatibility for points in `ferrersFinset ν`. -/
theorem nuIncompatible_iff_corners {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ ferrersFinset ν) (hq : q ∈ ferrersFinset ν) :
    NuIncompatible ν p q ↔
      ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
        IsFerrersPoint ν (max p.1 q.1, min p.2 q.2) := by
  rw [nuIncompatible_iff, isFerrersPoint_rect_iff_corner hp hq]

/-- Corner characterization of $\nu$-compatibility for points in `ferrersFinset ν`. -/
theorem nuCompatible_iff_corners {n : ℕ} {ν : Fin (n + 1) → ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ ferrersFinset ν) (hq : q ∈ ferrersFinset ν) :
    NuCompatible ν p q ↔
      ¬ (((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
        IsFerrersPoint ν (max p.1 q.1, min p.2 q.2)) := by
  rw [nuCompatible_iff, nuIncompatible_iff_corners hp hq]

/-- The top-left corner `(0, n)` is $\nu$-compatible with every lattice point. -/
@[simp] theorem nuCompatible_topLeft {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    NuCompatible ν (0, n) p := by
  rintro ⟨hord, hrect⟩
  have hp : IsFerrersPoint ν p := hrect p (right_mem_rectFinset (0, n) p)
  rcases hord with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd hp.1 (not_le_of_gt h2)
  · exact Nat.not_lt_zero _ h1

/-- Every lattice point is $\nu$-compatible with the top-left corner `(0, n)`. -/
@[simp] theorem nuCompatible_topLeft_right {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    NuCompatible ν p (0, n) :=
  (nuCompatible_topLeft ν p).symm

/-- Predicate stating that every pair of points in `S` is $\nu$-compatible. -/
@[expose] def IsPairwiseNuCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, NuCompatible ν p q

instance instDecidableIsPairwiseNuCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (S : Finset (ℕ × ℕ)) : Decidable (IsPairwiseNuCompatible ν S) :=
  inferInstanceAs (Decidable (∀ p ∈ S, ∀ q ∈ S, NuCompatible ν p q))

/-- Definitional expansion of `IsPairwiseNuCompatible`. -/
theorem isPairwiseNuCompatible_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsPairwiseNuCompatible ν = fun S ↦ ∀ p ∈ S, ∀ q ∈ S, NuCompatible ν p q := rfl

/-- Characterization of `IsPairwiseNuCompatible ν S`. -/
theorem isPairwiseNuCompatible_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (S : Finset (ℕ × ℕ)) :
    IsPairwiseNuCompatible ν S ↔ ∀ p ∈ S, ∀ q ∈ S, NuCompatible ν p q := Iff.rfl

/-- The empty finset is pairwise $\nu$-compatible. -/
@[simp] theorem isPairwiseNuCompatible_empty {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsPairwiseNuCompatible ν ∅ := fun _ hp ↦ (Finset.notMem_empty _ hp).elim

/-- Any singleton finset is pairwise $\nu$-compatible. -/
@[simp] theorem isPairwiseNuCompatible_singleton {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (p : ℕ × ℕ) : IsPairwiseNuCompatible ν {p} := by
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact nuCompatible_self ν p

/-- Insertion characterization for `IsPairwiseNuCompatible`. -/
@[grind =] theorem isPairwiseNuCompatible_insert {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (q : ℕ × ℕ) (S : Finset (ℕ × ℕ)) :
    IsPairwiseNuCompatible ν (insert q S) ↔
      (∀ p ∈ S, NuCompatible ν q p) ∧ IsPairwiseNuCompatible ν S := by
  constructor
  · intro h
    exact ⟨fun p hp ↦ h q (mem_insert_self _ _) p (mem_insert_of_mem hp),
      fun a ha b hb ↦ h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)⟩
  · rintro ⟨hq, hS⟩ a ha b hb
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
    · exact nuCompatible_self ν _
    · exact hq b hbS
    · exact (hq a haS).symm
    · exact hS a haS b hbS

/-- Pairwise $\nu$-compatibility is hereditary under taking subsets. -/
theorem IsPairwiseNuCompatible.mono {n : ℕ} {ν : Fin (n + 1) → ℕ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (hsub : S₁ ⊆ S₂) (hcomp : IsPairwiseNuCompatible ν S₂) : IsPairwiseNuCompatible ν S₁ :=
  fun p hp q hq ↦ hcomp p (hsub hp) q (hsub hq)

/-- Erasing an element preserves pairwise $\nu$-compatibility. -/
theorem IsPairwiseNuCompatible.erase {n : ℕ} {ν : Fin (n + 1) → ℕ} {S : Finset (ℕ × ℕ)}
    (hcomp : IsPairwiseNuCompatible ν S) (q : ℕ × ℕ) :
    IsPairwiseNuCompatible ν (S.erase q) :=
  hcomp.mono (erase_subset _ _)

/-- `T` is a maximal pairwise $\nu$-compatible subset of `D` if `T ⊆ D`, `T` is pairwise
$\nu$-compatible, and no element of `D \ T` can be added while preserving compatibility. -/
@[expose] def IsMaximalCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ) (D T : Finset (ℕ × ℕ)) : Prop :=
  T ⊆ D ∧ IsPairwiseNuCompatible ν T ∧
    ∀ q ∈ D, IsPairwiseNuCompatible ν (insert q T) → q ∈ T

instance instDecidableIsMaximalCompatible {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (D T : Finset (ℕ × ℕ)) : Decidable (IsMaximalCompatible ν D T) :=
  inferInstanceAs (Decidable (T ⊆ D ∧ IsPairwiseNuCompatible ν T ∧
    ∀ q ∈ D, IsPairwiseNuCompatible ν (insert q T) → q ∈ T))

/-- Definitional expansion of `IsMaximalCompatible`. -/
theorem isMaximalCompatible_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (D T : Finset (ℕ × ℕ)) :
    IsMaximalCompatible ν D T ↔
      T ⊆ D ∧ IsPairwiseNuCompatible ν T ∧
        ∀ q ∈ D, IsPairwiseNuCompatible ν (insert q T) → q ∈ T := Iff.rfl

/-- Elementwise compatibility characterization of `IsMaximalCompatible`. -/
theorem isMaximalCompatible_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (D T : Finset (ℕ × ℕ)) :
    IsMaximalCompatible ν D T ↔
      T ⊆ D ∧ IsPairwiseNuCompatible ν T ∧
        ∀ q ∈ D, (∀ p ∈ T, NuCompatible ν q p) → q ∈ T := by
  refine and_congr_right fun _ ↦ and_congr_right fun hpair ↦ ?_
  constructor
  · intro h q hqD hqT
    exact h q hqD ((isPairwiseNuCompatible_insert ν q T).mpr ⟨hqT, hpair⟩)
  · intro h q hqD hins
    exact h q hqD ((isPairwiseNuCompatible_insert ν q T).mp hins).1

/-- A maximal compatible collection in `D` is a subset of `D`. -/
theorem IsMaximalCompatible.subset {n : ℕ} {ν : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)}
    (h : IsMaximalCompatible ν D T) : T ⊆ D := h.1

/-- A maximal compatible collection in `D` is pairwise $\nu$-compatible. -/
theorem IsMaximalCompatible.pairwise {n : ℕ} {ν : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)}
    (h : IsMaximalCompatible ν D T) : IsPairwiseNuCompatible ν T := h.2.1

/-- An element of `D` compatible with every element of a maximal compatible `T` lies in `T`. -/
theorem IsMaximalCompatible.mem_of_compatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {D T : Finset (ℕ × ℕ)} (h : IsMaximalCompatible ν D T) {q : ℕ × ℕ} (hq : q ∈ D)
    (hcomp : ∀ p ∈ T, NuCompatible ν q p) : q ∈ T :=
  ((isMaximalCompatible_iff ν D T).mp h).2.2 q hq hcomp

/-- Any element of `D \ T` is $\nu$-incompatible with at least one element of `T`. -/
theorem IsMaximalCompatible.exists_incompatible_of_notMem {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {D T : Finset (ℕ × ℕ)} (h : IsMaximalCompatible ν D T) {q : ℕ × ℕ} (hq : q ∈ D)
    (hnot : q ∉ T) : ∃ p ∈ T, NuIncompatible ν q p := by
  by_contra hnone
  push Not at hnone
  exact hnot (h.mem_of_compatible hq hnone)

end Compatibility

/-! ### Pigeonhole Cardinality Bounds and Left-Bounded Shapes -/

section CardinalityAndShapes

/-- On any pairwise $\nu$-compatible subset `S ⊆ ferrersFinset ν`, the first coordinate map
`Prod.fst` is injective on the non-leftmost nodes of `S`, and every non-leftmost node `p` has
`1 ≤ p.1 ≤ NuPath.eastCount ν`. -/
theorem fst_injOn_nonLeftmost_of_pairwise_nuCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ ferrersFinset ν) (hcomp : IsPairwiseNuCompatible ν S) :
    Set.InjOn Prod.fst {p : ℕ × ℕ | p ∈ S ∧ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1} ∧
      ∀ p ∈ S, (∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1) → 1 ≤ p.1 ∧ p.1 ≤ NuPath.eastCount ν := by
  refine ⟨?_, ?_⟩
  · rintro p₁ ⟨hp₁S, q₁, hq₁S, hq₁y, hq₁x⟩ p₂ ⟨hp₂S, q₂, hq₂S, hq₂y, hq₂x⟩ hfst
    have hcontra : ∀ a₁ b₁ a₂ : ℕ × ℕ, a₁ ∈ S → b₁ ∈ S → a₂ ∈ S →
        b₁.2 = a₁.2 → b₁.1 < a₁.1 → a₁.1 = a₂.1 → a₁.2 < a₂.2 → False := by
      intro a₁ b₁ a₂ ha₁ hb₁ ha₂ hby hbx hx hy
      have hincomp : NuIncompatible ν b₁ a₂ := by
        rw [nuIncompatible_iff_corners (hsub hb₁) (hsub ha₂)]
        refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
        rw [max_eq_right (by omega), min_eq_left (by omega)]
        have ha₁f := mem_ferrersFinset.mp (hsub ha₁)
        rw [← hx, hby]; exact ha₁f
      exact hcomp b₁ hb₁ a₂ ha₂ hincomp
    rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
    · exact (hcontra p₁ q₁ p₂ hp₁S hq₁S hp₂S hq₁y hq₁x hfst hlt).elim
    · exact Prod.ext hfst heq
    · exact (hcontra p₂ q₂ p₁ hp₂S hq₂S hp₁S hq₂y hq₂x hfst.symm hgt).elim
  · rintro p hp ⟨q, _, _, hqx⟩
    exact ⟨by omega, isFerrersPoint_fst_le_eastCount (mem_ferrersFinset.mp (hsub hp))⟩

private lemma card_split_left_nonLeftmost {n k xMax : ℕ} {ν : Fin (n + 1) → ℕ}
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ ferrersFinset ν) (hcomp : IsPairwiseNuCompatible ν S)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (hy_bound : ∀ p ∈ S, P p → p.2 ≤ k)
    (hx_bound : ∀ p ∈ S, P p → p.1 ≤ xMax) :
    (S.filter P).card ≤ xMax + k + 1 := by
  let SP := S.filter P
  let L := SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1
  let R := SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1
  have hL_card : L.card ≤ k + 1 := by
    have hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)) := by
      rintro p₁ hp₁ p₂ hp₂ h2
      simp only [L, SP, mem_coe, mem_filter] at hp₁ hp₂
      exact Prod.ext (le_antisymm (hp₁.2 p₂ hp₂.1.1 h2.symm) (hp₂.2 p₁ hp₁.1.1 h2)) h2
    have himg : L.image Prod.snd ⊆ Finset.Icc 0 k := by
      intro y hy
      rcases mem_image.mp hy with ⟨p, hpL, rfl⟩
      simp only [L, SP, mem_filter] at hpL
      exact mem_Icc.mpr ⟨Nat.zero_le _, hy_bound p hpL.1.1 hpL.1.2⟩
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans_eq (by simp)
  have hR_card : R.card ≤ xMax := by
    obtain ⟨hinj_all, hpos_all⟩ := fst_injOn_nonLeftmost_of_pairwise_nuCompatible hsub hcomp
    have hinj : Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) := by
      refine hinj_all.mono fun p hp ↦ ?_
      simp only [R, SP, mem_coe, mem_filter] at hp
      exact ⟨hp.1.1, hp.2⟩
    have himg : R.image Prod.fst ⊆ Finset.Icc 1 xMax := by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hpR, rfl⟩
      simp only [R, SP, mem_filter] at hpR
      exact mem_Icc.mpr ⟨(hpos_all p hpR.1.1 hpR.2).1, hx_bound p hpR.1.1 hpR.1.2⟩
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans_eq (by simp)
  have hcard : SP.card = L.card + R.card := card_split_leftmost_nonLeftmost S SP
  change SP.card ≤ xMax + k + 1
  omega

/-- Any pairwise $\nu$-compatible subset of `ferrersFinset ν` has cardinality at most
`NuPath.eastCount ν + n + 1`. -/
theorem card_le_of_pairwise_nuCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ} {S : Finset (ℕ × ℕ)}
    (hsub : S ⊆ ferrersFinset ν) (hcomp : IsPairwiseNuCompatible ν S) :
    S.card ≤ NuPath.eastCount ν + n + 1 := by
  have h := card_split_left_nonLeftmost hsub hcomp (fun _ ↦ True)
    (fun p hp _ ↦ (mem_ferrersFinset.mp (hsub hp)).1)
    (fun p hp _ ↦ isFerrersPoint_fst_le_eastCount (mem_ferrersFinset.mp (hsub hp)))
  simpa using h

/-- In any pairwise $\nu$-compatible subset `S ⊆ ferrersFinset ν`, the number of nodes at height
at most `k` is bounded by `TauCeti.prefixSum (k + 1) ν + k + 1`. -/
theorem card_filter_height_le_of_pairwise_nuCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ ferrersFinset ν) (hcomp : IsPairwiseNuCompatible ν S)
    (k : ℕ) :
    (S.filter fun p ↦ p.2 ≤ k).card ≤ TauCeti.prefixSum (k + 1) ν + k + 1 :=
  card_split_left_nonLeftmost hsub hcomp (fun p ↦ p.2 ≤ k) (fun _ _ hk ↦ hk)
    (fun _ hp hk ↦ (mem_ferrersFinset.mp (hsub hp)).2.trans
      (prefixSum_mono_nat ν (Nat.add_le_add_right hk 1)))

/-- Any pairwise $\nu$-compatible subset of `ferrersFinset ν` of cardinality
`NuPath.eastCount ν + n + 1` is maximal in `ferrersFinset ν`. -/
theorem isMaximalCompatible_of_card_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : Finset (ℕ × ℕ)}
    (hsub : T ⊆ ferrersFinset ν) (hcomp : IsPairwiseNuCompatible ν T)
    (hcard : T.card = NuPath.eastCount ν + n + 1) :
    IsMaximalCompatible ν (ferrersFinset ν) T := by
  refine ⟨hsub, hcomp, fun q hq hins ↦ ?_⟩
  by_contra hnot
  have hle := card_le_of_pairwise_nuCompatible (insert_subset_iff.mpr ⟨hq, hsub⟩) hins
  rw [card_insert_of_notMem hnot, hcard] at hle
  omega

/-- A finite lattice set `D` is a left-bounded subshape of `F_ν` determined by `a` if `a` is
antitone with `a (Fin.last n) = 0` and `a y ≤ prefixSum (y + 1) ν`, and `D` consists of all
points `(x, y)` with `y ≤ n` and `a y ≤ x ≤ prefixSum (y + 1) ν`. -/
@[expose] def IsLeftBoundedShape {n : ℕ} (ν : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℕ)
    (D : Finset (ℕ × ℕ)) : Prop :=
  Antitone a ∧ a (Fin.last n) = 0 ∧
    (∀ y : Fin (n + 1), a y ≤ TauCeti.prefixSum (y.val + 1) ν) ∧
    ∀ p : ℕ × ℕ, p ∈ D ↔
      ∃ h : p.2 ≤ n, a ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧ p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν

/-- Definitional expansion of `IsLeftBoundedShape`. -/
theorem isLeftBoundedShape_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℕ)
    (D : Finset (ℕ × ℕ)) :
    IsLeftBoundedShape ν a D ↔
      Antitone a ∧ a (Fin.last n) = 0 ∧
        (∀ y : Fin (n + 1), a y ≤ TauCeti.prefixSum (y.val + 1) ν) ∧
        ∀ p : ℕ × ℕ, p ∈ D ↔
          ∃ h : p.2 ≤ n, a ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧
            p.1 ≤ TauCeti.prefixSum (p.2 + 1) ν := Iff.rfl

/-- The full Ferrers diagram `ferrersFinset ν` is a left-bounded shape with lower profile `0`. -/
theorem ferrersFinset_isLeftBoundedShape {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsLeftBoundedShape ν (fun _ ↦ 0) (ferrersFinset ν) := by
  refine ⟨antitone_const, rfl, fun _ ↦ Nat.zero_le _, fun p ↦ ?_⟩
  rw [mem_ferrersFinset, isFerrersPoint_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.zero_le _, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Any left-bounded shape `D` is contained in `ferrersFinset ν`. -/
theorem IsLeftBoundedShape.subset_ferrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D) :
    D ⊆ ferrersFinset ν := fun p hp ↦ by
  rcases (hD.2.2.2 p).mp hp with ⟨hy, _, hx⟩
  exact mem_ferrersFinset.mpr ⟨hy, hx⟩

/-- The top-left corner `(0, n)` belongs to any left-bounded shape `D`. -/
theorem IsLeftBoundedShape.topLeft_mem {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D) :
    (0, n) ∈ D := by
  refine (hD.2.2.2 (0, n)).mpr ⟨le_rfl, ?_, Nat.zero_le _⟩
  simpa [Fin.last] using hD.2.1.le

/-- Any maximal compatible subset `T` of a left-bounded shape `D` contains `(0, n)`. -/
theorem IsLeftBoundedShape.topLeft_mem_of_isMaximalCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (hT : IsMaximalCompatible ν D T) : (0, n) ∈ T :=
  hT.mem_of_compatible hD.topLeft_mem fun p _ ↦ nuCompatible_topLeft ν p

/-- Every row `y ≤ n` is nonempty in any maximal compatible subset `T` of a left-bounded shape
`D`. -/
theorem IsLeftBoundedShape.row_nonempty_of_isMaximalCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (hT : IsMaximalCompatible ν D T) {y : ℕ} (hy : y ≤ n) : ∃ p ∈ T, p.2 = y := by
  by_contra hnone
  push Not at hnone
  let yi : Fin (n + 1) := ⟨y, Nat.lt_succ_of_le hy⟩
  let avail := (Finset.Icc (a yi) (TauCeti.prefixSum (y + 1) ν)).filter fun x ↦
    ∀ q ∈ T, q.2 < y → NuCompatible ν (x, y) q
  have ha_mem : a yi ∈ avail := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hD.2.2.1 yi⟩, fun q hqT hqy ↦ ?_⟩
    rcases (hD.2.2.2 q).mp (hT.subset hqT) with ⟨hqn, hqa, _⟩
    have ha_le : a yi ≤ a ⟨q.2, Nat.lt_succ_of_le hqn⟩ :=
      hD.1 (Fin.le_def.mpr hqy.le)
    intro ⟨hord, _⟩
    rcases hord with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> omega
  let x := avail.max' ⟨a yi, ha_mem⟩
  have hx_mem : x ∈ avail := avail.max'_mem ⟨a yi, ha_mem⟩
  rw [mem_filter, mem_Icc] at hx_mem
  have hxD : (x, y) ∈ D := (hD.2.2.2 (x, y)).mpr ⟨hy, hx_mem.1.1, hx_mem.1.2⟩
  have hx_comp : ∀ p ∈ T, NuCompatible ν (x, y) p := by
    intro p hpT
    rcases lt_trichotomy p.2 y with hlt | heq | hgt
    · exact hx_mem.2 p hpT hlt
    · exact (hnone p hpT heq).elim
    · intro hincomp
      have hsub := hD.subset_ferrersFinset
      rw [nuIncompatible_iff_corners (hsub hxD) (hsub (hT.subset hpT))] at hincomp
      rcases hincomp with ⟨hord, hbr⟩
      have hxp : x < p.1 := by rcases hord with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      rw [max_eq_right hxp.le, min_eq_left hgt.le, isFerrersPoint_iff] at hbr
      have hp_not : p.1 ∉ avail := fun hmem ↦
        not_le_of_gt hxp (avail.le_max' p.1 hmem)
      rw [mem_filter, mem_Icc] at hp_not
      push Not at hp_not
      obtain ⟨q, hqT, hqy, hnq⟩ := hp_not ⟨hx_mem.1.1.trans hxp.le, hbr.2⟩
      rw [nuCompatible_iff, not_not, nuIncompatible_iff_corners (hsub ((hD.2.2.2 (p.1, y)).mpr
        ⟨hy, hx_mem.1.1.trans hxp.le, hbr.2⟩)) (hsub (hT.subset hqT))] at hnq
      rcases hnq with ⟨hq_ord, hq_br⟩
      have hqp1 : q.1 < p.1 := by rcases hq_ord with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      have hqp_incomp : NuIncompatible ν q p := by
        rw [nuIncompatible_iff_corners (hsub (hT.subset hqT)) (hsub (hT.subset hpT))]
        refine ⟨Or.inl ⟨hqp1, hqy.trans hgt⟩, ?_⟩
        rw [max_eq_right hqp1.le, min_eq_left (hqy.trans hgt).le]
        simpa [max_eq_left hqp1.le, min_eq_right hqy.le] using hq_br
      exact hT.pairwise q hqT p hpT hqp_incomp
  exact hnone (x, y) (hT.mem_of_compatible hxD hx_comp) rfl

/-- Every column `1 ≤ x ≤ NuPath.eastCount ν` contains a unique non-leftmost node of any
maximal compatible subset `T` of a left-bounded shape `D`. -/
theorem IsLeftBoundedShape.existsUnique_nonLeftmost_col_of_isMaximalCompatible {n : ℕ}
    {ν : Fin (n + 1) → ℕ} {a : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)}
    (hD : IsLeftBoundedShape ν a D) (hT : IsMaximalCompatible ν D T) {x : ℕ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ NuPath.eastCount ν) :
    ∃! p, p ∈ T ∧ p.1 = x ∧ ∃ q ∈ T, q.2 = p.2 ∧ q.1 < p.1 := by
  have hsubF : T ⊆ ferrersFinset ν := hT.subset.trans hD.subset_ferrersFinset
  have htop : (0, n) ∈ T := hD.topLeft_mem_of_isMaximalCompatible hT
  let good := (Finset.Icc 0 n).filter fun y ↦
    (x, y) ∈ D ∧ (∃ q ∈ T, q.2 = y ∧ q.1 < x) ∧ ∀ q ∈ T, y < q.2 → NuCompatible ν (x, y) q
  have hn_mem : n ∈ good := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, ?_, ?_, ?_⟩
    · refine (hD.2.2.2 (x, n)).mpr ⟨le_rfl, ?_, ?_⟩
      · rw [show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl, hD.2.1]
        exact Nat.zero_le _
      · rwa [prefixSum_last_eq_eastCount ν]
    · exact ⟨(0, n), htop, rfl, hx1⟩
    · intro q hq hnq
      have hqn := (mem_ferrersFinset.mp (hsubF hq)).1
      omega
  let y := good.min' ⟨n, hn_mem⟩
  have hy_mem : y ∈ good := good.min'_mem ⟨n, hn_mem⟩
  rw [mem_filter, mem_Icc] at hy_mem
  obtain ⟨⟨_, hyn⟩, hxyD, hq_ex, hy_above⟩ := hy_mem
  have hxyT : (x, y) ∈ T := by
    refine hT.mem_of_compatible hxyD fun p hpT ↦ ?_
    rcases lt_trichotomy p.2 y with hpy | hpy | hpy
    · intro hincomp
      rw [nuIncompatible_iff_corners (hD.subset_ferrersFinset hxyD) (hsubF hpT)] at hincomp
      rcases hincomp with ⟨hord, hbr⟩
      have hpx : p.1 < x := by rcases hord with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      rw [max_eq_left hpx.le, min_eq_right hpy.le] at hbr
      have hp2D : (x, p.2) ∈ D := by
        rcases (hD.2.2.2 p).mp (hT.subset hpT) with ⟨hpn, hpa, _⟩
        exact (hD.2.2.2 (x, p.2)).mpr ⟨hpn, hpa.trans hpx.le, (isFerrersPoint_iff _ _).mp hbr |>.2⟩
      have hp2_above : ∀ q ∈ T, p.2 < q.2 → NuCompatible ν (x, p.2) q := by
        intro q hqT hqp hinq
        rw [nuIncompatible_iff_corners (hD.subset_ferrersFinset hp2D) (hsubF hqT)] at hinq
        rcases hinq with ⟨hqord, hqbr⟩
        have hxq : x < q.1 := by rcases hqord with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        have hpq_incomp : NuIncompatible ν p q := by
          rw [nuIncompatible_iff_corners (hsubF hpT) (hsubF hqT)]
          refine ⟨Or.inl ⟨hpx.trans hxq, hqp⟩, ?_⟩
          rw [max_eq_right (hpx.trans hxq).le, min_eq_left hqp.le]
          simpa [max_eq_right hxq.le, min_eq_left hqp.le] using hqbr
        exact hT.pairwise p hpT q hqT hpq_incomp
      have hp2_mem : p.2 ∈ good :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hpy.le.trans hyn⟩, hp2D,
          ⟨p, hpT, rfl, hpx⟩, hp2_above⟩
      exact absurd (good.min'_le p.2 hp2_mem) (not_le_of_gt hpy)
    · intro hincomp
      rw [nuIncompatible_iff_corners (hD.subset_ferrersFinset hxyD) (hsubF hpT)] at hincomp
      rcases hincomp.1 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    · exact hy_above p hpT hpy
  refine ⟨(x, y), ⟨hxyT, rfl, hq_ex⟩, fun p ⟨hpT, hpx, hpq⟩ ↦ ?_⟩
  have hinj := (fst_injOn_nonLeftmost_of_pairwise_nuCompatible hsubF hT.pairwise).1
  exact hinj ⟨hpT, hpq⟩ ⟨hxyT, hq_ex⟩ hpx

/-- Any maximal compatible subset `T` of a left-bounded shape `D` has cardinality
`NuPath.eastCount ν + n + 1`. -/
theorem IsLeftBoundedShape.card_eq_of_isMaximalCompatible {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (hT : IsMaximalCompatible ν D T) :
    T.card = NuPath.eastCount ν + n + 1 := by
  have hsubF : T ⊆ ferrersFinset ν := hT.subset.trans hD.subset_ferrersFinset
  have hle := card_le_of_pairwise_nuCompatible hsubF hT.pairwise
  let L := T.filter fun p ↦ ∀ q ∈ T, q.2 = p.2 → p.1 ≤ q.1
  let R := T.filter fun p ↦ ∃ q ∈ T, q.2 = p.2 ∧ q.1 < p.1
  have hL_ge : n + 1 ≤ L.card := by
    have himg : Finset.Icc 0 n ⊆ L.image Prod.snd := by
      intro y hy
      rw [mem_Icc] at hy
      obtain ⟨p₀, hp₀T, hp₀y⟩ := hD.row_nonempty_of_isMaximalCompatible hT hy.2
      let row := (T.filter fun p ↦ p.2 = y).image Prod.fst
      have hrow_ne : row.Nonempty := ⟨p₀.1, mem_image.mpr ⟨p₀, mem_filter.mpr ⟨hp₀T, hp₀y⟩, rfl⟩⟩
      have hx₀ := row.min'_mem hrow_ne
      rcases mem_image.mp hx₀ with ⟨p, hp, hpx⟩
      rw [mem_filter] at hp
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp.1, fun q hqT hqy ↦ ?_⟩, hp.2⟩
      rw [hpx]
      exact row.min'_le q.1 (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqT, hqy.trans hp.2⟩, rfl⟩)
    calc n + 1 = (Finset.Icc 0 n).card := by simp
      _ ≤ (L.image Prod.snd).card := card_le_card himg
      _ ≤ L.card := card_image_le
  have hR_ge : NuPath.eastCount ν ≤ R.card := by
    have himg : Finset.Icc 1 (NuPath.eastCount ν) ⊆ R.image Prod.fst := by
      intro x hx
      rw [mem_Icc] at hx
      obtain ⟨p, hp, -⟩ :=
        hD.existsUnique_nonLeftmost_col_of_isMaximalCompatible hT hx.1 hx.2
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp.1, hp.2.2⟩, hp.2.1⟩
    calc NuPath.eastCount ν = (Finset.Icc 1 (NuPath.eastCount ν)).card := by simp
      _ ≤ (R.image Prod.fst).card := card_le_card himg
      _ ≤ R.card := card_image_le
  have hcard : T.card = L.card + R.card := card_split_leftmost_nonLeftmost T T
  omega

/-- Any maximal pairwise $\nu$-compatible subset `T` of a left-bounded shape `D` is also
maximal in the full Ferrers diagram `ferrersFinset ν`. -/
theorem IsLeftBoundedShape.isMaximalCompatible_ferrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D T : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (hT : IsMaximalCompatible ν D T) :
    IsMaximalCompatible ν (ferrersFinset ν) T :=
  isMaximalCompatible_of_card_eq (hT.subset.trans hD.subset_ferrersFinset) hT.pairwise
    (hD.card_eq_of_isMaximalCompatible hT)

end CardinalityAndShapes

/-! ### $\nu$-Trees, Rotations, and the Rotation Poset -/

section NuTreeSec

/-- A $\nu$-tree for `ν : Fin (n + 1) → ℕ`, modeled as a maximal pairwise $\nu$-compatible
subset of `ferrersFinset ν`. -/
@[ext]
structure NuTree {n : ℕ} (ν : Fin (n + 1) → ℕ) where
  /-- Lattice points belonging to the $\nu$-tree. -/
  nodes : Finset (ℕ × ℕ)
  /-- Maximality and pairwise $\nu$-compatibility inside `ferrersFinset ν`. -/
  isMaximal : IsMaximalCompatible ν (ferrersFinset ν) nodes
  deriving DecidableEq

namespace NuTree

/-- Computable `Fintype` instance on `NuTree ν` via subsets of `ferrersFinset ν`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) : Fintype (NuTree ν) :=
  Fintype.ofEquiv
    { S : (ferrersFinset ν).powerset // IsMaximalCompatible ν (ferrersFinset ν) S.val }
    { toFun S := ⟨S.val.val, S.property⟩
      invFun T := ⟨⟨T.nodes, mem_powerset.mpr T.isMaximal.subset⟩, T.isMaximal⟩
      left_inv _ := Subtype.ext (Subtype.ext rfl)
      right_inv _ := NuTree.ext rfl }

/-- Every node of a `NuTree ν` lies in `ferrersFinset ν`. -/
theorem mem_ferrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {p : ℕ × ℕ}
    (hp : p ∈ T.nodes) : p ∈ ferrersFinset ν :=
  T.isMaximal.subset hp

/-- Every node of a `NuTree ν` satisfies `p.1 ≤ NuPath.eastCount ν`. -/
theorem fst_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {p : ℕ × ℕ}
    (hp : p ∈ T.nodes) : p.1 ≤ NuPath.eastCount ν :=
  isFerrersPoint_fst_le_eastCount
    (PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hp))

/-- Every node of a `NuTree ν` satisfies `p.2 ≤ n`. -/
theorem snd_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {p : ℕ × ℕ}
    (hp : p ∈ T.nodes) : p.2 ≤ n :=
  (PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hp)).1

/-- Any two nodes of a `NuTree ν` are $\nu$-compatible. -/
theorem compatible {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {p q : ℕ × ℕ}
    (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) : NuCompatible ν p q :=
  T.isMaximal.pairwise p hp q hq

/-- Every `NuTree ν` has exactly `NuPath.eastCount ν + n + 1` nodes. -/
theorem card_nodes {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.nodes.card = NuPath.eastCount ν + n + 1 :=
  (ferrersFinset_isLeftBoundedShape ν).card_eq_of_isMaximalCompatible T.isMaximal

/-- The top-left corner `(0, n)` belongs to every `NuTree ν`. -/
@[simp] theorem topLeft_mem {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    (0, n) ∈ T.nodes :=
  (ferrersFinset_isLeftBoundedShape ν).topLeft_mem_of_isMaximalCompatible T.isMaximal

/-- Nodes of the maximal $\nu$-tree `topTree ν`, placing one boundary node at each height `y < n`
and all `eastCount ν + 1` nodes along the top row `y = n`. -/
@[expose] def topTreeNodes {n : ℕ} (ν : Fin (n + 1) → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).image (fun y ↦ (TauCeti.prefixSum (y + 1) ν, y)) ∪
    (Finset.Icc 0 (NuPath.eastCount ν)).image (fun x ↦ (x, n))

/-- The maximal $\nu$-tree `topTree ν` corresponding to the top path `NuPath.top ν`. -/
@[expose] def topTree {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuTree ν where
  nodes := topTreeNodes ν
  isMaximal := by
    have hsub : topTreeNodes ν ⊆ ferrersFinset ν := by
      intro p hp
      rw [topTreeNodes, mem_union, mem_image, mem_image] at hp
      rcases hp with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
      · exact PaperLib.Combinatorics.mem_ferrersFinset.mpr ⟨(mem_range.mp hy).le, le_rfl⟩
      · rw [mem_Icc] at hx
        refine PaperLib.Combinatorics.mem_ferrersFinset.mpr ⟨le_rfl, ?_⟩
        dsimp only
        rw [prefixSum_last_eq_eastCount ν]
        exact hx.2
    have hcomp : IsPairwiseNuCompatible ν (topTreeNodes ν) := by
      intro p hp q hq
      rw [nuCompatible_iff_corners (hsub hp) (hsub hq)]
      rintro ⟨hord, hbr⟩
      have hcontra : ∀ a b : ℕ × ℕ, a ∈ topTreeNodes ν → b ∈ topTreeNodes ν →
          a.1 < b.1 → a.2 < b.2 → IsFerrersPoint ν (b.1, a.2) → False := by
        intro a b ha hb _ h2 hfer
        rw [topTreeNodes, mem_union, mem_image, mem_image] at ha
        rcases ha with ⟨y, _, rfl⟩ | ⟨x, _, rfl⟩
        · exact absurd hfer.2 (not_le_of_gt ‹_›)
        · have hb2 := (PaperLib.Combinatorics.mem_ferrersFinset.mp (hsub hb)).1
          dsimp only at h2
          omega
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr
        exact hcontra p q hp hq h1 h2 hbr
      · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr
        exact hcontra q p hq hp h1 h2 hbr
    have hdisj : Disjoint ((Finset.range n).image fun y ↦ (TauCeti.prefixSum (y + 1) ν, y))
        ((Finset.Icc 0 (NuPath.eastCount ν)).image fun x ↦ (x, n)) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases mem_image.mp h1 with ⟨y, hy, rfl⟩
        rcases mem_image.mp h2 with ⟨x, _, hx⟩
        have hy_lt := mem_range.mp hy
        have := congrArg Prod.snd hx
        omega
    have hinj1 : Set.InjOn (fun y ↦ (TauCeti.prefixSum (y + 1) ν, y)) (Finset.range n : Set ℕ) :=
      fun _ _ _ _ h ↦ congrArg Prod.snd h
    have hinj2 : Set.InjOn (fun x ↦ (x, n)) (Finset.Icc 0 (NuPath.eastCount ν) : Set ℕ) :=
      fun _ _ _ _ h ↦ congrArg Prod.fst h
    have hcard : (topTreeNodes ν).card = NuPath.eastCount ν + n + 1 := by
      rw [topTreeNodes, card_union_of_disjoint hdisj, card_image_of_injOn hinj1,
        card_image_of_injOn hinj2, card_range, Nat.card_Icc]
      omega
    exact isMaximalCompatible_of_card_eq hsub hcomp hcard

/-- Node set of `topTree ν`. -/
theorem nodes_topTree {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (topTree ν).nodes = topTreeNodes ν := rfl

/-- Membership characterization for `topTree ν`. -/
theorem mem_topTree_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    p ∈ (topTree ν).nodes ↔
      (p.2 < n ∧ p.1 = TauCeti.prefixSum (p.2 + 1) ν) ∨
        (p.2 = n ∧ p.1 ≤ NuPath.eastCount ν) := by
  rw [nodes_topTree, topTreeNodes, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨mem_range.mp hy, rfl⟩
    · exact Or.inr ⟨rfl, (mem_Icc.mp hx).2⟩
  · rintro (⟨hy, hx⟩ | ⟨hy, hx⟩)
    · exact Or.inl ⟨p.2, mem_range.mpr hy, Prod.ext hx.symm rfl⟩
    · exact Or.inr ⟨p.1, mem_Icc.mpr ⟨Nat.zero_le _, hx⟩, Prod.ext rfl hy.symm⟩

/-- `NuTree ν` is canonically inhabited by `topTree ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) : Inhabited (NuTree ν) := ⟨topTree ν⟩

/-- Set of nodes of `T` in horizontal row `i : Fin (n + 1)`. -/
@[expose] def rowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) :
    Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.2 = i.val

/-- Definitional expansion of `NuTree.rowFinset`. -/
theorem rowFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) :
    T.rowFinset i = T.nodes.filter fun p ↦ p.2 = i.val := rfl

/-- Every row of a `NuTree ν` is nonempty. -/
theorem rowFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) :
    (T.rowFinset i).Nonempty := by
  obtain ⟨p, hpT, hpy⟩ :=
    (ferrersFinset_isLeftBoundedShape ν).row_nonempty_of_isMaximalCompatible T.isMaximal
      (Nat.lt_succ_iff.mp i.isLt)
  exact ⟨p, mem_filter.mpr ⟨hpT, hpy⟩⟩

/-- Reduced row count `r_i = |rowFinset i| - 1` of a $\nu$-tree `T`. -/
@[expose] def rowCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) : ℕ :=
  (T.rowFinset i).card - 1

/-- Definitional expansion of `NuTree.rowCount`. -/
theorem rowCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) :
    T.rowCount i = (T.rowFinset i).card - 1 := rfl

/-- Number of nodes of `T` in row `i` equals `T.rowCount i + 1`. -/
theorem card_rowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (i : Fin (n + 1)) :
    (T.rowFinset i).card = T.rowCount i + 1 := by
  have hpos : 0 < (T.rowFinset i).card := (T.rowFinset_nonempty i).card_pos
  rw [rowCount_def]
  omega

/-- The reduced row counts of any `NuTree ν` sum to `NuPath.eastCount ν`. -/
theorem sum_rowCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    ∑ i : Fin (n + 1), T.rowCount i = NuPath.eastCount ν := by
  refine sum_sub_one_of_partition T.nodes T.rowFinset ?_ ?_ T.card_nodes T.card_rowFinset
  · ext p
    simp only [mem_biUnion, mem_univ, true_and, rowFinset_def, mem_filter]
    exact ⟨fun hp ↦ ⟨⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩, hp, rfl⟩,
      fun ⟨_, hp, _⟩ ↦ hp⟩
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun p ha hb ↦ by
      simp only [rowFinset_def, mem_filter] at ha hb
      exact hab (Fin.ext (ha.2.symm.trans hb.2))

/-- Set of nodes of `T` in column `NuPath.eastCount ν - i.1` (ordered from right to left). -/
@[expose] def colFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.1 = NuPath.eastCount ν - i.val

/-- Definitional expansion of `NuTree.colFinset`. -/
theorem colFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) :
    T.colFinset i = T.nodes.filter fun p ↦ p.1 = NuPath.eastCount ν - i.val := rfl

/-- Every column of a `NuTree ν` is nonempty. -/
theorem colFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) : (T.colFinset i).Nonempty := by
  by_cases hx0 : NuPath.eastCount ν - i.val = 0
  · exact ⟨(0, n), mem_filter.mpr ⟨T.topLeft_mem, hx0.symm⟩⟩
  · have hx1 : 1 ≤ NuPath.eastCount ν - i.val := Nat.pos_of_ne_zero hx0
    have hx2 : NuPath.eastCount ν - i.val ≤ NuPath.eastCount ν := Nat.sub_le _ _
    obtain ⟨p, hp, -⟩ :=
      (ferrersFinset_isLeftBoundedShape ν).existsUnique_nonLeftmost_col_of_isMaximalCompatible
        T.isMaximal hx1 hx2
    exact ⟨p, mem_filter.mpr ⟨hp.1, hp.2.1⟩⟩

/-- Reduced column count `c_i = |colFinset i| - 1` of a $\nu$-tree `T`. -/
@[expose] def colCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) : ℕ :=
  (T.colFinset i).card - 1

/-- Definitional expansion of `NuTree.colCount`. -/
theorem colCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) : T.colCount i = (T.colFinset i).card - 1 := rfl

/-- Number of nodes of `T` in column `NuPath.eastCount ν - i.1` equals `T.colCount i + 1`. -/
theorem card_colFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) : (T.colFinset i).card = T.colCount i + 1 := by
  have hpos : 0 < (T.colFinset i).card := (T.colFinset_nonempty i).card_pos
  rw [colCount_def]
  omega

/-- The reduced column counts of any `NuTree ν` sum to `n`. -/
theorem sum_colCount {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    ∑ i : Fin (NuPath.eastCount ν + 1), T.colCount i = n := by
  refine sum_sub_one_of_partition T.nodes T.colFinset ?_ ?_ (by rw [T.card_nodes]; ring)
    T.card_colFinset
  · ext p
    simp only [mem_biUnion, mem_univ, true_and, colFinset_def, mem_filter]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    have hp1 := T.fst_le hp
    exact ⟨⟨NuPath.eastCount ν - p.1, by omega⟩, hp, by dsimp only; omega⟩
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun p ha hb ↦ by
      simp only [colFinset_def, mem_filter] at ha hb
      have ha_le : a.val ≤ NuPath.eastCount ν := Nat.lt_succ_iff.mp a.isLt
      have hb_le : b.val ≤ NuPath.eastCount ν := Nat.lt_succ_iff.mp b.isLt
      exact hab (Fin.ext (by omega))

/-- Single $\nu$-rotation `T ⋖ T'` replacing the lower-left corner `q = p ⌞ r` of an otherwise
empty rectangle `p □ r` by the upper-right corner `q' = p ⌝ r`. -/
@[expose] def RotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) : Prop :=
  ∃ p q r q' : ℕ × ℕ,
    p ∈ T.nodes ∧ r ∈ T.nodes ∧ p.1 ≠ r.1 ∧ p.2 ≠ r.2 ∧
      q = (min p.1 r.1, min p.2 r.2) ∧ q ∈ T.nodes ∧ q ≠ p ∧ q ≠ r ∧
      T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧
      q' = (max p.1 r.1, max p.2 r.2) ∧
      T'.nodes = insert q' (T.nodes.erase q)

/-- Definitional expansion of `NuTree.RotationStep`. -/
theorem rotationStep_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) :
    RotationStep T T' ↔
      ∃ p q r q' : ℕ × ℕ,
        p ∈ T.nodes ∧ r ∈ T.nodes ∧ p.1 ≠ r.1 ∧ p.2 ≠ r.2 ∧
          q = (min p.1 r.1, min p.2 r.2) ∧ q ∈ T.nodes ∧ q ≠ p ∧ q ≠ r ∧
          T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧
          q' = (max p.1 r.1, max p.2 r.2) ∧
          T'.nodes = insert q' (T.nodes.erase q) := Iff.rfl

/-- Oriented NW/SE characterization of `NuTree.RotationStep`: `p` is the top-left corner, `q` is
the bottom-left corner, `r` is the bottom-right corner, and `q' = (r.1, p.2)` is the top-right
corner. -/
theorem rotationStep_iff_nw {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) :
    RotationStep T T' ↔
      ∃ p q r : ℕ × ℕ,
        p ∈ T.nodes ∧ q ∈ T.nodes ∧ r ∈ T.nodes ∧
          p.1 = q.1 ∧ q.2 < p.2 ∧ r.2 = q.2 ∧ q.1 < r.1 ∧
          T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧
          T'.nodes = insert (r.1, p.2) (T.nodes.erase q) := by
  constructor
  · rintro ⟨p, q, r, q', hp, hr, hpx, hpy, rfl, hq, hqp, hqr, hrect, rfl, hT'⟩
    rcases lt_or_gt_of_ne hpx with hlt_x | hgt_x <;>
      rcases lt_or_gt_of_ne hpy with hlt_y | hgt_y
    · exact absurd (Prod.ext (min_eq_left hlt_x.le) (min_eq_left hlt_y.le)) hqp
    · refine ⟨p, (min p.1 r.1, min p.2 r.2), r, hp, hq, hr,
        (min_eq_left hlt_x.le).symm, ?_, (min_eq_right hgt_y.le).symm, ?_, hrect, ?_⟩
      · rw [min_eq_right hgt_y.le]; exact hgt_y
      · rw [min_eq_left hlt_x.le]; exact hlt_x
      · rw [max_eq_right hlt_x.le, max_eq_left hgt_y.le] at hT'; exact hT'
    · refine ⟨r, (min p.1 r.1, min p.2 r.2), p, hr, hq, hp,
        (min_eq_right hgt_x.le).symm, ?_, (min_eq_left hlt_y.le).symm, ?_, ?_, ?_⟩
      · rw [min_eq_left hlt_y.le]; exact hlt_y
      · rw [min_eq_right hgt_x.le]; exact hgt_x
      · rw [rectFinset_symm]
        intro u hu
        have := hrect hu
        simp only [mem_insert, mem_singleton] at this ⊢
        tauto
      · rw [max_eq_left hgt_x.le, max_eq_right hlt_y.le] at hT'; exact hT'
    · exact absurd (Prod.ext (min_eq_right hgt_x.le) (min_eq_right hgt_y.le)) hqr
  · rintro ⟨p, q, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, hT'⟩
    refine ⟨p, q, r, (r.1, p.2), hp, hr, by omega, by omega, ?_, hq, ?_, ?_, hrect, ?_, hT'⟩
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [min_eq_left (by omega : p.1 ≤ r.1), hpx]
      · rw [min_eq_right (by omega : r.2 ≤ p.2), hry]
    · intro h; rw [h] at hpy; exact lt_irrefl _ hpy
    · intro h; rw [h] at hrx; exact lt_irrefl _ hrx
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [max_eq_right (by omega : p.1 ≤ r.1)]
      · rw [max_eq_left (by omega : r.2 ≤ p.2)]

/-- In an oriented NW/SE rotation configuration `p □ r` in `T`, the upper-right corner
`(r.1, p.2)` does not already belong to `T.nodes`. -/
theorem notMem_ne_of_rotation_nw {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    (r.1, p.2) ∉ T.nodes := by
  intro hq'T
  have hq'_rect : (r.1, p.2) ∈ rectFinset p r := mem_rectFinset.mpr
    ⟨min_le_right _ _, le_max_right _ _, min_le_left _ _, le_max_left _ _⟩
  have hmem := hrect (mem_inter.mpr ⟨hq'T, hq'_rect⟩)
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · have := congrArg Prod.fst h1; omega
  · have := congrArg Prod.fst h2; omega
  · have := congrArg Prod.snd h3; omega

end NuTree

/-- Oriented NW/SE version of `isMaximalCompatible_rotate`. -/
theorem isMaximalCompatible_rotate_nw {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    IsMaximalCompatible ν (ferrersFinset ν) (insert (r.1, p.2) (T.nodes.erase q)) := by
  let q' : ℕ × ℕ := (r.1, p.2)
  have hq'_fer : q' ∈ ferrersFinset ν := by
    have hpf := mem_ferrersFinset.mp (T.mem_ferrersFinset hp)
    have hrf := mem_ferrersFinset.mp (T.mem_ferrersFinset hr)
    exact mem_ferrersFinset.mpr (hrf.mono_up (hry.trans_le hpy.le) hpf.1)
  have hsub : insert q' (T.nodes.erase q) ⊆ ferrersFinset ν :=
    insert_subset_iff.mpr ⟨hq'_fer, (erase_subset _ _).trans T.isMaximal.subset⟩
  have hq'_comp : ∀ s ∈ T.nodes, s ≠ q → NuCompatible ν q' s := by
    intro s hs hsq hincomp
    rw [nuIncompatible_iff_corners hq'_fer (T.mem_ferrersFinset hs)] at hincomp
    rcases hincomp with ⟨hord, hbr⟩
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [q'] at h1 h2
      have hincomp_ps : NuIncompatible ν p s := by
        rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hp) (T.mem_ferrersFinset hs)]
        refine ⟨Or.inl ⟨by omega, h2⟩, ?_⟩
        rw [max_eq_right (by omega), min_eq_left h2.le]
        simpa [q', max_eq_right h1.le, min_eq_left h2.le] using hbr
      exact T.compatible hp hs hincomp_ps
    · dsimp only [q'] at h1 h2 hbr
      rw [max_eq_left h1.le, min_eq_right h2.le] at hbr
      have hs_not_rect : s ∉ rectFinset p r := by
        intro hs_rect
        have hmem := hrect (mem_inter.mpr ⟨hs, hs_rect⟩)
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact lt_irrefl _ h2
        · exact hsq rfl
        · exact lt_irrefl _ h1
      rw [mem_rectFinset, min_eq_left (by omega), max_eq_right (by omega),
        min_eq_right (by omega), max_eq_left (by omega)] at hs_not_rect
      have hs_out : s.2 < q.2 ∨ s.1 < q.1 := by omega
      rcases hs_out with hsy | hsx
      · have hincomp_sr : NuIncompatible ν s r := by
          rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hs) (T.mem_ferrersFinset hr)]
          refine ⟨Or.inl ⟨h1, by omega⟩, ?_⟩
          rw [max_eq_right h1.le, min_eq_left (by omega)]
          exact hbr
        exact T.compatible hs hr hincomp_sr
      · have hincomp_sp : NuIncompatible ν s p := by
          rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hs) (T.mem_ferrersFinset hp)]
          refine ⟨Or.inl ⟨by omega, h2⟩, ?_⟩
          rw [max_eq_right (by omega : s.1 ≤ p.1), min_eq_left h2.le]
          exact hbr.mono_left (by omega)
        exact T.compatible hs hp hincomp_sp
  have hpair : IsPairwiseNuCompatible ν (insert q' (T.nodes.erase q)) := by
    rw [isPairwiseNuCompatible_insert]
    refine ⟨fun s hs ↦ ?_, T.isMaximal.pairwise.erase q⟩
    rw [mem_erase] at hs
    exact hq'_comp s hs.2 hs.1
  have hq'_notMem : q' ∉ T.nodes := NuTree.notMem_ne_of_rotation_nw T hpx hpy hry hrx hrect
  have hcard : (insert q' (T.nodes.erase q)).card = NuPath.eastCount ν + n + 1 := by
    have hnot : q' ∉ T.nodes.erase q := fun h ↦ hq'_notMem (erase_subset _ _ h)
    rw [card_insert_of_notMem hnot, card_erase_of_mem hq, T.card_nodes]
    omega
  exact isMaximalCompatible_of_card_eq hsub hpair hcard

/-- Stability of $\nu$-trees under rotation: replacing the lower-left corner `q = p ⌞ r` of
an otherwise empty rectangle `p □ r` in `T` with the upper-right corner `q' = p ⌝ r` yields a
maximal pairwise $\nu$-compatible subset of `ferrersFinset ν`. -/
theorem isMaximalCompatible_rotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hr : r ∈ T.nodes) (hpx : p.1 ≠ r.1)
    (hpy : p.2 ≠ r.2) (hq_eq : q = (min p.1 r.1, min p.2 r.2)) (hq : q ∈ T.nodes)
    (hqp : q ≠ p) (hqr : q ≠ r) (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    IsMaximalCompatible ν (ferrersFinset ν)
      (insert (max p.1 r.1, max p.2 r.2) (T.nodes.erase q)) := by
  rcases lt_or_gt_of_ne hpx with hlt_x | hgt_x <;>
    rcases lt_or_gt_of_ne hpy with hlt_y | hgt_y
  · exact absurd (hq_eq.trans (Prod.ext (min_eq_left hlt_x.le) (min_eq_left hlt_y.le))) hqp
  · have hq1 : p.1 = q.1 := by rw [hq_eq]; exact (min_eq_left hlt_x.le).symm
    have hq2 : q.2 < p.2 := by rw [hq_eq, min_eq_right hgt_y.le]; exact hgt_y
    have hr2 : r.2 = q.2 := by rw [hq_eq]; exact (min_eq_right hgt_y.le).symm
    have hr1 : q.1 < r.1 := by rw [hq_eq, min_eq_left hlt_x.le]; exact hlt_x
    rw [max_eq_right hlt_x.le, max_eq_left hgt_y.le]
    exact isMaximalCompatible_rotate_nw T hp hq hr hq1 hq2 hr2 hr1 hrect
  · have hq1 : r.1 = q.1 := by rw [hq_eq]; exact (min_eq_right hgt_x.le).symm
    have hq2 : q.2 < r.2 := by rw [hq_eq, min_eq_left hlt_y.le]; exact hlt_y
    have hp2 : p.2 = q.2 := by rw [hq_eq]; exact (min_eq_left hlt_y.le).symm
    have hp1 : q.1 < p.1 := by rw [hq_eq, min_eq_right hgt_x.le]; exact hgt_x
    have hrect' : T.nodes ∩ rectFinset r p ⊆ {r, q, p} := by
      rw [rectFinset_symm]
      intro u hu
      have := hrect hu
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto
    rw [max_eq_left hgt_x.le, max_eq_right hlt_y.le]
    exact isMaximalCompatible_rotate_nw T hr hq hp hq1 hq2 hp2 hp1 hrect'
  · exact absurd (hq_eq.trans (Prod.ext (min_eq_right hgt_x.le) (min_eq_right hgt_y.le))) hqr

namespace NuTree

/-- Rotate `T` at the lower-left corner `q = p ⌞ r` of an otherwise empty rectangle `p □ r`,
replacing `q` by `q' = p ⌝ r`. -/
@[expose] def rotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {p q r : ℕ × ℕ}
    (hp : p ∈ T.nodes) (hr : r ∈ T.nodes) (hpx : p.1 ≠ r.1) (hpy : p.2 ≠ r.2)
    (hq_eq : q = (min p.1 r.1, min p.2 r.2)) (hq : q ∈ T.nodes) (hqp : q ≠ p) (hqr : q ≠ r)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) : NuTree ν :=
  ⟨insert (max p.1 r.1, max p.2 r.2) (T.nodes.erase q),
    isMaximalCompatible_rotate T hp hr hpx hpy hq_eq hq hqp hqr hrect⟩

/-- Node set of `NuTree.rotate`. -/
@[simp, grind =] theorem nodes_rotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hr : r ∈ T.nodes) (hpx : p.1 ≠ r.1) (hpy : p.2 ≠ r.2)
    (hq_eq : q = (min p.1 r.1, min p.2 r.2)) (hq : q ∈ T.nodes) (hqp : q ≠ p) (hqr : q ≠ r)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    (T.rotate hp hr hpx hpy hq_eq hq hqp hqr hrect).nodes =
      insert (max p.1 r.1, max p.2 r.2) (T.nodes.erase q) := rfl

/-- `NuTree.rotate` produces a valid `RotationStep` from `T`. -/
theorem rotationStep_rotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {p q r : ℕ × ℕ}
    (hp : p ∈ T.nodes) (hr : r ∈ T.nodes) (hpx : p.1 ≠ r.1) (hpy : p.2 ≠ r.2)
    (hq_eq : q = (min p.1 r.1, min p.2 r.2)) (hq : q ∈ T.nodes) (hqp : q ≠ p) (hqr : q ≠ r)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    RotationStep T (T.rotate hp hr hpx hpy hq_eq hq hqp hqr hrect) :=
  ⟨p, q, r, (max p.1 r.1, max p.2 r.2), hp, hr, hpx, hpy, hq_eq, hq, hqp, hqr, hrect, rfl, rfl⟩

/-- Oriented NW/SE constructor for `NuTree.rotate`. -/
@[expose] def rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {p q r : ℕ × ℕ}
    (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) : NuTree ν :=
  ⟨insert (r.1, p.2) (T.nodes.erase q),
    isMaximalCompatible_rotate_nw T hp hq hr hpx hpy hry hrx hrect⟩

/-- Node set of `NuTree.rotateNW`. -/
@[simp, grind =] theorem nodes_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    (T.rotateNW hp hq hr hpx hpy hry hrx hrect).nodes = insert (r.1, p.2) (T.nodes.erase q) := rfl

/-- `NuTree.rotateNW` produces a valid `RotationStep` from `T`. -/
theorem rotationStep_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {p q r : ℕ × ℕ}
    (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    RotationStep T (T.rotateNW hp hq hr hpx hpy hry hrx hrect) :=
  (rotationStep_iff_nw T _).mpr ⟨p, q, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, rfl⟩

/-- Every rotation step strictly increases the sum of node coordinates
`∑ u ∈ T.nodes, (u.1 + u.2)`. -/
theorem RotationStep.sum_coords_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {T T' : NuTree ν}
    (h : RotationStep T T') :
    ∑ u ∈ T.nodes, (u.1 + u.2) < ∑ u ∈ T'.nodes, (u.1 + u.2) := by
  rcases (rotationStep_iff_nw T T').mp h with
    ⟨p, q, r, _, hq, _, hpx, hpy, hry, hrx, hrect, hT'⟩
  have hq'_notMem : (r.1, p.2) ∉ T.nodes := notMem_ne_of_rotation_nw T hpx hpy hry hrx hrect
  have hq'_notErase : (r.1, p.2) ∉ T.nodes.erase q := fun hmem ↦ hq'_notMem (erase_subset _ _ hmem)
  have hsum_T : ∑ u ∈ T.nodes, (u.1 + u.2) =
      (q.1 + q.2) + ∑ u ∈ T.nodes.erase q, (u.1 + u.2) :=
    (Finset.add_sum_erase T.nodes (fun u ↦ u.1 + u.2) hq).symm
  have hsum_T' : ∑ u ∈ T'.nodes, (u.1 + u.2) =
      (r.1 + p.2) + ∑ u ∈ T.nodes.erase q, (u.1 + u.2) := by
    rw [hT', Finset.sum_insert hq'_notErase]
  rw [hsum_T, hsum_T']
  omega

/-- Reflexive transitive closure of $\nu$-tree rotations. -/
@[expose] def TamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ} : NuTree ν → NuTree ν → Prop :=
  Relation.ReflTransGen RotationStep

/-- Definitional expansion of `NuTree.TamariLE`. -/
theorem tamariLE_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T₁ T₂ : NuTree ν) :
    TamariLE T₁ T₂ ↔ Relation.ReflTransGen RotationStep T₁ T₂ := Iff.rfl

/-- Reflexivity of `NuTree.TamariLE`. -/
theorem tamariLE_refl {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) : TamariLE T T :=
  Relation.ReflTransGen.refl

/-- Transitivity of `NuTree.TamariLE`. -/
theorem tamariLE_trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {T₁ T₂ T₃ : NuTree ν}
    (h₁₂ : TamariLE T₁ T₂) (h₂₃ : TamariLE T₂ T₃) : TamariLE T₁ T₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Monotonicity of coordinate sums along `NuTree.TamariLE`. -/
theorem sum_coords_le_of_tamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ} {T₁ T₂ : NuTree ν}
    (h : TamariLE T₁ T₂) :
    ∑ u ∈ T₁.nodes, (u.1 + u.2) ≤ ∑ u ∈ T₂.nodes, (u.1 + u.2) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.sum_coords_lt.le

/-- Antisymmetry of `NuTree.TamariLE`. -/
theorem tamariLE_antisymm {n : ℕ} {ν : Fin (n + 1) → ℕ} {T₁ T₂ : NuTree ν}
    (h₁₂ : TamariLE T₁ T₂) (h₂₁ : TamariLE T₂ T₁) : T₁ = T₂ := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head h₁₂ with rfl | ⟨_, hstep, hrest⟩
  · exact hne rfl
  · have hlt : ∑ u ∈ T₁.nodes, (u.1 + u.2) < ∑ u ∈ T₂.nodes, (u.1 + u.2) :=
      lt_of_lt_of_le hstep.sum_coords_lt (sum_coords_le_of_tamariLE hrest)
    have hle : ∑ u ∈ T₂.nodes, (u.1 + u.2) ≤ ∑ u ∈ T₁.nodes, (u.1 + u.2) :=
      sum_coords_le_of_tamariLE h₂₁
    omega

end NuTree

/-- Order wrapper equipping `NuTree ν` with the $\nu$-Tamari rotation poset structure. -/
@[ext]
structure NuTreeTamari {n : ℕ} (ν : Fin (n + 1) → ℕ) where
  /-- Underlying $\nu$-tree. -/
  tree : NuTree ν
  deriving DecidableEq

namespace NuTreeTamari

/-- Computable `Fintype` instance on `NuTreeTamari ν`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) : Fintype (NuTreeTamari ν) :=
  Fintype.ofEquiv (NuTree ν) ⟨NuTreeTamari.mk, NuTreeTamari.tree, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `NuTreeTamari ν` is inhabited by `NuTree.topTree ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) : Inhabited (NuTreeTamari ν) :=
  ⟨⟨NuTree.topTree ν⟩⟩

/-- Order relation on `NuTreeTamari ν`: reflexive transitive closure of rotations. -/
instance instLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : LE (NuTreeTamari ν) where
  le x y := NuTree.TamariLE x.tree y.tree

/-- Characterization of the order relation on `NuTreeTamari ν`. -/
theorem le_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTreeTamari ν} :
    x ≤ y ↔ NuTree.TamariLE x.tree y.tree := Iff.rfl

/-- Partial order structure on `NuTreeTamari ν`. -/
instance instPartialOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : PartialOrder (NuTreeTamari ν) where
  le := (· ≤ ·)
  le_refl x := NuTree.tamariLE_refl x.tree
  le_trans _ _ _ h₁₂ h₂₃ := NuTree.tamariLE_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := NuTreeTamari.ext (NuTree.tamariLE_antisymm h₁₂ h₂₁)

/-- A single rotation step yields `x ≤ y` in `NuTreeTamari ν`. -/
theorem le_of_rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTreeTamari ν}
    (h : NuTree.RotationStep x.tree y.tree) : x ≤ y :=
  Relation.ReflTransGen.single h

/-- A single rotation step yields `x < y` in `NuTreeTamari ν`. -/
theorem lt_of_rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTreeTamari ν}
    (h : NuTree.RotationStep x.tree y.tree) : x < y := by
  refine lt_of_le_of_ne (le_of_rotationStep h) fun heq ↦ ?_
  have hlt := h.sum_coords_lt
  rw [congrArg NuTreeTamari.tree heq] at hlt
  exact lt_irrefl _ hlt

end NuTreeTamari

end NuTreeSec

end PaperLib.Combinatorics
