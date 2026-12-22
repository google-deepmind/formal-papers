module

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangleParameters

/-!
# Bose's Partial Geometries and Strongly Regular Collinearity Graphs

Finite partial geometries $\mathrm{pg}(s, t, \alpha)$ in the sense of R. C. Bose (1963), modeled
directly on indexed block families `blocks : L → Finset P`. This module establishes the exact
characterization of generalized quadrangles $\mathrm{GQ}(s, t)$ as $\alpha = 1$ partial geometries,
incidence uniqueness, degree regularity, exact point and line counting and divisibility relations,
pairwise-linear $(s + 1)$-clique and complement $(s + 1)$-coclique families, point–line duality via
`BlockIncidence.pointPencil`, Bose's theorem that the collinearity graph of
$\mathrm{pg}(s, t, \alpha)$ is strongly regular (`SimpleGraph.IsSRGWith`), and the classical
$\mathrm{pg}(4, 1, 2)$ triangular geometry on the $15$ $2$-subsets of `Fin 6` realizing
$\mathrm{SRG}(15, 8, 4, 4)$.

## Main declarations

- `BlockIncidence.collinearOnLine`, `BlockIncidence.collinearOnLine_def`,
  `BlockIncidence.mem_collinearOnLine`, `BlockIncidence.collinearOnLine_subset`,
  `BlockIncidence.card_collinearOnLine_eq_card_filter`,
  `BlockIncidence.instDecidableRelCollinearityGraph`: collinear projection finset on a line and
  canonical decidable adjacency for `BlockIncidence.collinearityGraph`.
- `BlockIncidence.IsPartialGeometry`, `BlockIncidence.isPartialGeometry_iff`,
  `IsGeneralizedQuadrangle.isPartialGeometry`,
  `BlockIncidence.isPartialGeometry_one_iff_isGeneralizedQuadrangle`: `Prop`-valued mixin class for
  Bose's partial geometries $\mathrm{pg}(s, t, \alpha)$ and equivalence with
  `IsGeneralizedQuadrangle` at $\alpha = 1$.
- `BlockIncidence.IsPartialGeometry.nonempty_points`,
  `BlockIncidence.IsPartialGeometry.finite_points`,
  `BlockIncidence.IsPartialGeometry.card_inter_lines_le_one`,
  `BlockIncidence.IsPartialGeometry.line_eq_of_mem`,
  `BlockIncidence.IsPartialGeometry.existsUnique_line_of_adj`,
  `BlockIncidence.IsPartialGeometry.lines_injective_of_pos`,
  `BlockIncidence.IsPartialGeometry.isRegularOfDegree_collinearityGraph`: nonemptiness, finiteness,
  line uniqueness, and collinearity-graph valency $s(t + 1)$.
- `BlockIncidence.IsPartialGeometry.mul_card_points_sub_eq`,
  `BlockIncidence.IsPartialGeometry.mul_card_points_eq`,
  `BlockIncidence.IsPartialGeometry.dvd_mul_point_count`,
  `BlockIncidence.IsPartialGeometry.card_points_eq`,
  `BlockIncidence.IsPartialGeometry.mul_card_lines_eq_mul_card_points`,
  `BlockIncidence.IsPartialGeometry.mul_card_lines_eq`,
  `BlockIncidence.IsPartialGeometry.dvd_mul_line_count`,
  `BlockIncidence.IsPartialGeometry.card_lines_eq`: double-counting identities, divisibility
  conditions, and exact point and line cardinalities.
- `BlockIncidence.IsPartialGeometry.isNClique_lines`,
  `BlockIncidence.IsPartialGeometry.isNIndepSet_compl_lines`,
  `BlockIncidence.IsPartialGeometry.exists_cliques_pairwise_inter_le_one`,
  `BlockIncidence.IsPartialGeometry.exists_indepSets_compl_pairwise_inter_le_one`,
  `BlockIncidence.IsPartialGeometry.dual`: $(s + 1)$-clique and complement $(s + 1)$-coclique
  families with pairwise intersection at most $1$, and point–line duality swapping $s$ and $t$.
- `BlockIncidence.IsPartialGeometry.isSRGWith_collinearityGraph`,
  `IsGeneralizedQuadrangle.isSRGWith_collinearityGraph`: Bose's strongly regular collinearity graph
  theorem for $\mathrm{pg}(s, t, \alpha)$ and its $\alpha = 1$ specialization to
  $\mathrm{GQ}(s, t)$.
- `BlockIncidence.triangularSixPGLines`, `BlockIncidence.instIsPartialGeometryTriangularSix`,
  `BlockIncidence.isSRGWith_collinearityGraph_triangularSixPGLines`,
  `BlockIncidence.not_isPartialGeometry_triangularSixPGLines_one`,
  `BlockIncidence.not_isGeneralizedQuadrangle_triangularSixPGLines`,
  `BlockIncidence.not_exists_isPartialGeometry_one_one_three`: concrete $\alpha = 2$ partial
  geometry $\mathrm{pg}(4, 1, 2)$ realizing $\mathrm{SRG}(15, 8, 4, 4)$, separation from
  generalized quadrangles, and parameter-divisibility nonexistence witness.

## References

* Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs*, arXiv:2012.08390 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Part 1: Collinear Projection on a Line and Partial Geometry Mixin Class -/

namespace BlockIncidence

section CollinearOnLine

variable {P L : Type*}

/-- Subset of `blocks l` consisting of all points on line `l` collinear with `x`. -/
noncomputable def collinearOnLine (blocks : L → Finset P) (x : P) (l : L) : Finset P :=
  @Finset.filter P (fun y ↦ Collinear blocks x y) (Classical.decPred _) (blocks l)

/-- Definitional unfolding of `BlockIncidence.collinearOnLine`. -/
lemma collinearOnLine_def (blocks : L → Finset P) (x : P) (l : L) :
    collinearOnLine blocks x l =
      @Finset.filter P (fun y ↦ Collinear blocks x y) (Classical.decPred _) (blocks l) := rfl

/-- A point `y` lies in `BlockIncidence.collinearOnLine blocks x l` iff `y ∈ blocks l` and `x` is
collinear with `y`. -/
@[simp, grind =]
lemma mem_collinearOnLine {blocks : L → Finset P} {x : P} {l : L} {y : P} :
    y ∈ collinearOnLine blocks x l ↔ y ∈ blocks l ∧ Collinear blocks x y :=
  @Finset.mem_filter P (fun y ↦ Collinear blocks x y) (Classical.decPred _) (blocks l) y

/-- `BlockIncidence.collinearOnLine blocks x l` is a subset of `blocks l`. -/
lemma collinearOnLine_subset (blocks : L → Finset P) (x : P) (l : L) :
    collinearOnLine blocks x l ⊆ blocks l :=
  fun _ hy ↦ (mem_collinearOnLine.mp hy).1

/-- Under `[DecidablePred (Collinear blocks x)]`, `(collinearOnLine blocks x l).card` equals
`((blocks l).filter (Collinear blocks x)).card`. -/
lemma card_collinearOnLine_eq_card_filter (blocks : L → Finset P) (x : P) (l : L)
    [DecidablePred (Collinear blocks x)] :
    (collinearOnLine blocks x l).card = ((blocks l).filter (Collinear blocks x)).card := by
  congr 1
  ext y
  rw [mem_collinearOnLine, Finset.mem_filter]

/-- Canonical decidable adjacency for `BlockIncidence.collinearityGraph blocks` under `[Fintype L]`
and `[DecidableEq P]`. -/
instance instDecidableRelCollinearityGraph [Fintype L] [DecidableEq P]
    (blocks : L → Finset P) : DecidableRel (collinearityGraph blocks).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ ∃ l : L, x ∈ blocks l ∧ y ∈ blocks l)
    (by rw [collinearityGraph_adj, collinear_iff])

end CollinearOnLine

/-- Mixin class asserting that `blocks : L → Finset P` is a Bose partial geometry
$\mathrm{pg}(s, t, \alpha)$. -/
class IsPartialGeometry {P L : Type*} [Fintype L]
    (blocks : L → Finset P) (s t α : ℕ) : Prop where
  /-- The finite index set of lines is nonempty. -/
  lines_nonempty : (Finset.univ : Finset L).Nonempty
  /-- The incidence parameter `α` is strictly positive. -/
  α_pos : 0 < α
  /-- Every line contains `s + 1` points. -/
  card_lines : ∀ l : L, (blocks l).card = s + 1
  /-- Every point lies on `t + 1` lines. -/
  card_pointPencil : ∀ x : P, (pointPencil blocks x).card = t + 1
  /-- Any two distinct lines intersect in at most one point. -/
  inter_lines_subsingleton : ∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ →
    ((blocks l₁ : Set P) ∩ (blocks l₂ : Set P)).Subsingleton
  /-- Given `x ∉ blocks l`, exactly `α` points on `blocks l` are collinear with `x`. -/
  card_collinearOnLine :
    ∀ (x : P) (l : L), x ∉ blocks l → (collinearOnLine blocks x l).card = α

/-- Characterization of `BlockIncidence.IsPartialGeometry blocks s t α` by its six defining
axioms. -/
@[simp, grind =]
lemma isPartialGeometry_iff {P L : Type*} [Fintype L]
    (blocks : L → Finset P) (s t α : ℕ) :
    IsPartialGeometry blocks s t α ↔
      (Finset.univ : Finset L).Nonempty ∧ 0 < α ∧
      (∀ l : L, (blocks l).card = s + 1) ∧
      (∀ x : P, (pointPencil blocks x).card = t + 1) ∧
      (∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ → ((blocks l₁ : Set P) ∩ (blocks l₂ : Set P)).Subsingleton) ∧
      ∀ (x : P) (l : L), x ∉ blocks l →
        (collinearOnLine blocks x l).card = α :=
  ⟨fun h ↦ ⟨h.lines_nonempty, h.α_pos, h.card_lines, h.card_pointPencil,
      h.inter_lines_subsingleton, h.card_collinearOnLine⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

end BlockIncidence

/-! ### Part 2: Generalized Quadrangles as `α = 1` Partial Geometries -/

namespace IsGeneralizedQuadrangle

/-- Every generalized quadrangle `GQ(s, t)` is a partial geometry `pg(s, t, 1)`. Kept as a
`theorem` rather than a global `instance` to avoid typeclass synthesis loops when `α` is
unconstrained. -/
theorem isPartialGeometry {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}
    [hQ : IsGeneralizedQuadrangle blocks s t] : BlockIncidence.IsPartialGeometry blocks s t 1 where
  lines_nonempty := hQ.lines_nonempty
  α_pos := Nat.zero_lt_one
  card_lines := hQ.card_lines
  card_pointPencil := hQ.card_pointPencil
  inter_lines_subsingleton := hQ.inter_lines_subsingleton
  card_collinearOnLine x l hx := by
    obtain ⟨y, hy, huniq⟩ := hQ.existsUnique_collinear_on_line x l hx
    rw [Finset.card_eq_one]
    refine ⟨y, Finset.ext fun z ↦ ?_⟩
    rw [BlockIncidence.mem_collinearOnLine, Finset.mem_singleton]
    exact ⟨fun hz ↦ huniq z hz, fun hzy ↦ hzy ▸ hy⟩

end IsGeneralizedQuadrangle

namespace BlockIncidence

/-- An indexed block family `blocks : L → Finset P` is a partial geometry `pg(s, t, 1)` if and only
if it is a generalized quadrangle `GQ(s, t)`. -/
theorem isPartialGeometry_one_iff_isGeneralizedQuadrangle {P L : Type*} [Fintype L]
    (blocks : L → Finset P) (s t : ℕ) :
    IsPartialGeometry blocks s t 1 ↔ IsGeneralizedQuadrangle blocks s t := by
  refine ⟨fun hP ↦ ?_, fun hQ ↦ @IsGeneralizedQuadrangle.isPartialGeometry P L _ blocks s t hQ⟩
  refine
    { lines_nonempty := hP.lines_nonempty
      card_lines := hP.card_lines
      card_pointPencil := hP.card_pointPencil
      inter_lines_subsingleton := hP.inter_lines_subsingleton
      existsUnique_collinear_on_line := fun x l hx ↦ ?_ }
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hP.card_collinearOnLine x l hx)
  have hy_mem : y ∈ collinearOnLine blocks x l :=
    hy_eq ▸ Finset.mem_singleton_self y
  refine ⟨y, mem_collinearOnLine.mp hy_mem, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ collinearOnLine blocks x l :=
    mem_collinearOnLine.mpr hz
  exact Finset.mem_singleton.mp (hy_eq ▸ hz_mem)

/-! ### Part 3: Incidence Uniqueness, Degree Regularity, Counting, Cliques & Duality -/

namespace IsPartialGeometry

section BasicProperties

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t α : ℕ}

/-- The point carrier `P` of any partial geometry is nonempty. -/
theorem nonempty_points [hP : IsPartialGeometry blocks s t α] : Nonempty P := by
  obtain ⟨l₀, _⟩ := hP.lines_nonempty
  obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by rw [hP.card_lines l₀]; omega)
  exact ⟨x₀⟩

/-- Automatic finiteness: `P` is finite whenever `IsPartialGeometry blocks s t α` holds. -/
theorem finite_points [hP : IsPartialGeometry blocks s t α] : Finite P := by
  classical
  have hmem : ∀ x : P, x ∈ Finset.univ.biUnion blocks := fun x ↦ by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hP.card_pointPencil x]; omega)
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, (mem_pointPencil blocks).mp hl⟩
  exact Finite.of_injective (fun x : P ↦ (⟨x, hmem x⟩ : Finset.univ.biUnion blocks))
    fun _ _ h ↦ congrArg Subtype.val h

/-- Distinct lines in a partial geometry intersect in at most one point (`Finset.card`). -/
lemma card_inter_lines_le_one [DecidableEq P] [hP : IsPartialGeometry blocks s t α]
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) : (blocks l₁ ∩ blocks l₂).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy ↦
    hP.inter_lines_subsingleton hne (Finset.mem_inter.mp hx) (Finset.mem_inter.mp hy)

/-- Distinct points in a partial geometry lie on at most one common line. -/
theorem line_eq_of_mem [hP : IsPartialGeometry blocks s t α] {x y : P} (hxy : x ≠ y)
    {l₁ l₂ : L} (hx₁ : x ∈ blocks l₁) (hy₁ : y ∈ blocks l₁)
    (hx₂ : x ∈ blocks l₂) (hy₂ : y ∈ blocks l₂) : l₁ = l₂ := by
  by_contra hne
  exact hxy (hP.inter_lines_subsingleton hne ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩)

/-- Every edge of `BlockIncidence.collinearityGraph blocks` lies on a unique line. -/
theorem existsUnique_line_of_adj [IsPartialGeometry blocks s t α] {x y : P}
    (hadj : (collinearityGraph blocks).Adj x y) : ∃! l : L, x ∈ blocks l ∧ y ∈ blocks l :=
  let ⟨hxy, l, hx, hy⟩ := (collinearityGraph_adj blocks _ _).mp hadj
  ⟨l, ⟨hx, hy⟩, fun _ ⟨hx', hy'⟩ ↦
    line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α) hxy hx' hy' hx hy⟩

/-- When `0 < s`, the line-indexing map `blocks : L → Finset P` is injective. -/
lemma lines_injective_of_pos [hP : IsPartialGeometry blocks s t α] (hs : 0 < s) :
    Function.Injective blocks := fun l₁ l₂ heq ↦ by
  classical
  by_contra hne
  have hle := card_inter_lines_le_one (blocks := blocks) (s := s) (t := t) (α := α) hne
  rw [← heq, Finset.inter_self, hP.card_lines l₁] at hle
  omega

/-- Degree regularity: `collinearityGraph blocks` is regular of degree `s * (t + 1)`. -/
theorem isRegularOfDegree_collinearityGraph [(collinearityGraph blocks).LocallyFinite]
    [hP : IsPartialGeometry blocks s t α] :
    (collinearityGraph blocks).IsRegularOfDegree (s * (t + 1)) := fun y ↦ by
  classical
  have hbi : (pointPencil blocks y).biUnion (fun l ↦ (blocks l).erase y) =
      (collinearityGraph blocks).neighborFinset y := by
    ext x
    simp only [Finset.mem_biUnion, mem_pointPencil, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset, collinearityGraph_adj, collinear_iff]
    exact ⟨fun ⟨l, hyl, hx_ne, hxl⟩ ↦ ⟨hx_ne.symm, l, hyl, hxl⟩,
      fun ⟨hyx, l, hyl, hxl⟩ ↦ ⟨l, hyl, hyx.symm, hxl⟩⟩
  have hdisj : Set.PairwiseDisjoint (pointPencil blocks y : Set L)
      (fun l ↦ (blocks l).erase y) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_coe, mem_pointPencil] at hl₁ hl₂
      rw [Finset.mem_erase] at hx₁ hx₂
      exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α)
        hx₁.1 hx₁.2 hl₁ hx₂.2 hl₂)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbi, Finset.card_biUnion hdisj,
    Finset.sum_const_nat (m := s) fun l hl ↦ by
      rw [mem_pointPencil] at hl
      rw [Finset.card_erase_of_mem hl, hP.card_lines l, Nat.add_sub_cancel],
    hP.card_pointPencil y, mul_comm]

end BasicProperties

section PointAndLineCounts

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t α : ℕ}

/-- Off-line incidence double-counting identity:
`α * (Fintype.card P - (s + 1)) = (s + 1) * s * t`. -/
theorem mul_card_points_sub_eq [Fintype P] [hP : IsPartialGeometry blocks s t α] :
    α * (Fintype.card P - (s + 1)) = (s + 1) * s * t := by
  classical
  obtain ⟨l₀, _⟩ := hP.lines_nonempty
  let U : Finset P := Finset.univ \ blocks l₀
  have hU_card : U.card = Fintype.card P - (s + 1) := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (blocks l₀))
    rw [Finset.card_univ, hP.card_lines l₀] at hadd
    dsimp only [U]
    omega
  have hlhs : ∑ x ∈ U, ((blocks l₀).filter (Collinear blocks x)).card =
      α * (Fintype.card P - (s + 1)) := by
    have hper_x : ∀ x ∈ U, ((blocks l₀).filter (Collinear blocks x)).card = α := fun x hx ↦ by
      have hx_not : x ∉ blocks l₀ := (Finset.mem_sdiff.mp hx).2
      rw [← card_collinearOnLine_eq_card_filter, hP.card_collinearOnLine x l₀ hx_not]
    rw [Finset.sum_congr rfl hper_x, Finset.sum_const, smul_eq_mul, hU_card, mul_comm]
  have hrhs : ∑ y ∈ blocks l₀, (U.filter (fun x ↦ Collinear blocks x y)).card =
      (s + 1) * s * t := by
    have hper_y : ∀ y ∈ blocks l₀, (U.filter (fun x ↦ Collinear blocks x y)).card = s * t := by
      intro y hy
      have hbi : U.filter (fun x ↦ Collinear blocks x y) =
          ((pointPencil blocks y).erase l₀).biUnion (fun m ↦ (blocks m).erase y) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_erase, mem_pointPencil, U]
        constructor
        · rintro ⟨hx_not, m, hxm, hym⟩
          exact ⟨m, ⟨fun h ↦ hx_not (h ▸ hxm), hym⟩, fun h ↦ hx_not (h ▸ hy), hxm⟩
        · rintro ⟨m, ⟨hm_ne, hym⟩, hx_ne, hxm⟩
          refine ⟨fun hxl₀ ↦ hm_ne ?_, m, hxm, hym⟩
          exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α) hx_ne hxm hym hxl₀ hy
      have hdisj : Set.PairwiseDisjoint (((pointPencil blocks y).erase l₀ : Finset L) : Set L)
          (fun m ↦ (blocks m).erase y) := fun m₁ hm₁ m₂ hm₂ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_coe, Finset.mem_erase, mem_pointPencil] at hm₁ hm₂
        rw [Finset.mem_erase] at hx₁ hx₂
        exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α)
          hx₁.1 hx₁.2 hm₁.2 hx₂.2 hm₂.2)
      rw [hbi, Finset.card_biUnion hdisj,
        Finset.sum_const_nat (m := s) fun m hm ↦ by
          rw [Finset.mem_erase, mem_pointPencil] at hm
          rw [Finset.card_erase_of_mem hm.2, hP.card_lines m, Nat.add_sub_cancel],
        Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hy), hP.card_pointPencil y,
        Nat.add_sub_cancel, mul_comm]
    rw [Finset.sum_congr rfl hper_y, Finset.sum_const, smul_eq_mul, hP.card_lines l₀, mul_assoc]
  have hswap : ∑ x ∈ U, ((blocks l₀).filter (Collinear blocks x)).card =
      ∑ y ∈ blocks l₀, (U.filter (fun x ↦ Collinear blocks x y)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Multiplicative point-count identity: `α * Fintype.card P = (s + 1) * (s * t + α)`. -/
theorem mul_card_points_eq [Fintype P] [hP : IsPartialGeometry blocks s t α] :
    α * Fintype.card P = (s + 1) * (s * t + α) := by
  obtain ⟨l₀, _⟩ := hP.lines_nonempty
  have hle : s + 1 ≤ Fintype.card P := by
    rw [← hP.card_lines l₀, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hsub := mul_card_points_sub_eq (blocks := blocks) (s := s) (t := t) (α := α)
  calc α * Fintype.card P
      = α * (Fintype.card P - (s + 1) + (s + 1)) := by rw [Nat.sub_add_cancel hle]
    _ = α * (Fintype.card P - (s + 1)) + α * (s + 1) := Nat.mul_add _ _ _
    _ = (s + 1) * s * t + α * (s + 1) := by rw [hsub]
    _ = (s + 1) * (s * t + α) := by ring

/-- Parameter divisibility for points: `α ∣ (s + 1) * (s * t + α)`. -/
theorem dvd_mul_point_count [IsPartialGeometry blocks s t α] :
    α ∣ (s + 1) * (s * t + α) := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t) (α := α)
  cases nonempty_fintype P
  exact ⟨Fintype.card P, (mul_card_points_eq (blocks := blocks) (s := s) (t := t) (α := α)).symm⟩

/-- Point cardinality (`Fintype.card`): `Fintype.card P = (s + 1) * (s * t + α) / α`. -/
theorem card_points_eq [Fintype P] [hP : IsPartialGeometry blocks s t α] :
    Fintype.card P = (s + 1) * (s * t + α) / α := by
  rw [← mul_card_points_eq (blocks := blocks) (s := s) (t := t) (α := α),
    Nat.mul_div_right _ hP.α_pos]

/-- Flag double-counting identity: `(s + 1) * Fintype.card L = (t + 1) * Fintype.card P`. -/
theorem mul_card_lines_eq_mul_card_points [Fintype P] [hP : IsPartialGeometry blocks s t α] :
    (s + 1) * Fintype.card L = (t + 1) * Fintype.card P := by
  classical
  have hlhs : ∑ l : L, (blocks l).card = (s + 1) * Fintype.card L := by
    rw [Finset.sum_congr rfl (fun l _ ↦ hP.card_lines l), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hrhs : ∑ x : P, (pointPencil blocks x).card = (t + 1) * Fintype.card P := by
    rw [Finset.sum_congr rfl (fun x _ ↦ hP.card_pointPencil x), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hswap : ∑ l : L, (blocks l).card = ∑ x : P, (pointPencil blocks x).card := by
    have hl : ∀ l : L, (blocks l).card = ∑ x : P, if x ∈ blocks l then 1 else 0 := fun l ↦ by
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    simp_rw [hl, card_pointPencil_eq_sum_ite]
    exact Finset.sum_comm
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Multiplicative line-count identity: `α * Fintype.card L = (t + 1) * (s * t + α)`. -/
theorem mul_card_lines_eq [IsPartialGeometry blocks s t α] :
    α * Fintype.card L = (t + 1) * (s * t + α) := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t) (α := α)
  cases nonempty_fintype P
  have hflag := mul_card_lines_eq_mul_card_points (blocks := blocks) (s := s) (t := t) (α := α)
  have hpts := mul_card_points_eq (blocks := blocks) (s := s) (t := t) (α := α)
  have hmul : (s + 1) * (α * Fintype.card L) = (s + 1) * ((t + 1) * (s * t + α)) :=
    calc (s + 1) * (α * Fintype.card L)
        = α * ((s + 1) * Fintype.card L) := by ring
      _ = α * ((t + 1) * Fintype.card P) := by rw [hflag]
      _ = (t + 1) * (α * Fintype.card P) := by ring
      _ = (t + 1) * ((s + 1) * (s * t + α)) := by rw [hpts]
      _ = (s + 1) * ((t + 1) * (s * t + α)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) hmul

/-- Parameter divisibility for lines: `α ∣ (t + 1) * (s * t + α)`. -/
theorem dvd_mul_line_count [IsPartialGeometry blocks s t α] :
    α ∣ (t + 1) * (s * t + α) :=
  ⟨Fintype.card L, (mul_card_lines_eq (blocks := blocks) (s := s) (t := t) (α := α)).symm⟩

/-- Line cardinality (`Fintype.card`): `Fintype.card L = (t + 1) * (s * t + α) / α`. -/
theorem card_lines_eq [hP : IsPartialGeometry blocks s t α] :
    Fintype.card L = (t + 1) * (s * t + α) / α := by
  rw [← mul_card_lines_eq (blocks := blocks) (s := s) (t := t) (α := α),
    Nat.mul_div_right _ hP.α_pos]

end PointAndLineCounts

section CliquesAndDuality

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t α : ℕ}

/-- Every line of `pg(s, t, α)` is an `(s + 1)`-clique in `collinearityGraph blocks`. -/
theorem isNClique_lines [hP : IsPartialGeometry blocks s t α] (l : L) :
    (collinearityGraph blocks).IsNClique (s + 1) (blocks l) :=
  ⟨isClique_blocks blocks l, hP.card_lines l⟩

/-- Every line of `pg(s, t, α)` is an `(s + 1)`-coclique (`IsNIndepSet (s + 1)`) in the complement
`(collinearityGraph blocks)ᶜ`. -/
theorem isNIndepSet_compl_lines [IsPartialGeometry blocks s t α] (l : L) :
    (collinearityGraph blocks)ᶜ.IsNIndepSet (s + 1) (blocks l) := by
  rw [SimpleGraph.isNIndepSet_compl]
  exact isNClique_lines (blocks := blocks) (s := s) (t := t) (α := α) l

/-- When `1 ≤ s`, the line family `Finset.univ.image blocks` yields `(t + 1) * (s * t + α) / α`
cliques of size `s + 1` in `collinearityGraph blocks` that pairwise intersect in at most one
vertex. -/
theorem exists_cliques_pairwise_inter_le_one [DecidableEq P]
    [IsPartialGeometry blocks s t α] (hs : 1 ≤ s) :
    ∃ 𝒞 : Finset (Finset P),
      𝒞.card = (t + 1) * (s * t + α) / α ∧
      (∀ C ∈ 𝒞, (collinearityGraph blocks).IsNClique (s + 1) C) ∧
      ∀ ⦃C₁ : Finset P⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset P⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1 := by
  classical
  refine ⟨Finset.univ.image blocks, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _
        (lines_injective_of_pos (blocks := blocks) (s := s) (t := t) (α := α) (by omega)),
      Finset.card_univ, card_lines_eq (blocks := blocks) (s := s) (t := t) (α := α)]
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨l, _, rfl⟩
    exact isNClique_lines (blocks := blocks) (s := s) (t := t) (α := α) l
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨l₂, _, rfl⟩
    exact card_inter_lines_le_one (blocks := blocks) (s := s) (t := t) (α := α)
      (fun h ↦ hne (congrArg blocks h))

/-- When `1 ≤ s`, there exists a family of `(t + 1) * (s * t + α) / α` independent sets of size
`s + 1` in `(collinearityGraph blocks)ᶜ` that pairwise intersect in at most one vertex. -/
theorem exists_indepSets_compl_pairwise_inter_le_one [DecidableEq P]
    [IsPartialGeometry blocks s t α] (hs : 1 ≤ s) :
    ∃ 𝒞 : Finset (Finset P),
      𝒞.card = (t + 1) * (s * t + α) / α ∧
      (∀ C ∈ 𝒞, (collinearityGraph blocks)ᶜ.IsNIndepSet (s + 1) C) ∧
      ∀ ⦃C₁ : Finset P⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset P⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1 := by
  obtain ⟨𝒞, hcard, hclq, hinter⟩ :=
    exists_cliques_pairwise_inter_le_one (blocks := blocks) (s := s) (t := t) (α := α) hs
  exact ⟨𝒞, hcard, fun C hC ↦ ((collinearityGraph blocks).isNIndepSet_compl).mpr (hclq C hC),
    hinter⟩

/-- Point–line duality: if `blocks : L → Finset P` is a `pg(s, t, α)` on finite `P`, then
`BlockIncidence.pointPencil blocks : P → Finset L` is a `pg(t, s, α)`. -/
theorem dual [Fintype P] [hP : IsPartialGeometry blocks s t α] :
    IsPartialGeometry (pointPencil blocks) t s α where
  lines_nonempty := by
    obtain ⟨x₀⟩ := nonempty_points (blocks := blocks) (s := s) (t := t) (α := α)
    exact ⟨x₀, Finset.mem_univ x₀⟩
  α_pos := hP.α_pos
  card_lines x := hP.card_pointPencil x
  card_pointPencil l := by
    rw [PaperLib.BlockIncidence.pointPencil_pointPencil]
    exact hP.card_lines l
  inter_lines_subsingleton x y hxy l₁ hl₁ l₂ hl₂ := by
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_pointPencil] at hl₁ hl₂
    exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α)
      hxy hl₁.1 hl₁.2 hl₂.1 hl₂.2
  card_collinearOnLine l x hlx := by
    have hx_not : x ∉ blocks l := by simpa [mem_pointPencil] using hlx
    rw [← hP.card_collinearOnLine x l hx_not]
    symm
    refine Finset.card_bij
      (fun y hy ↦ (mem_collinearOnLine.mp hy).2.choose)
      (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
      (fun m hm ↦ ?_)
    · obtain ⟨hyl, hcol⟩ := mem_collinearOnLine.mp hy
      obtain ⟨hxm, hym⟩ := hcol.choose_spec
      exact mem_collinearOnLine.mpr ⟨(mem_pointPencil blocks).mpr hxm,
        ⟨y, (mem_pointPencil blocks).mpr hyl, (mem_pointPencil blocks).mpr hym⟩⟩
    · obtain ⟨hy₁l, hcol₁⟩ := mem_collinearOnLine.mp hy₁
      obtain ⟨hy₂l, hcol₂⟩ := mem_collinearOnLine.mp hy₂
      set m := hcol₁.choose
      have hm₁ : x ∈ blocks m ∧ y₁ ∈ blocks m := hcol₁.choose_spec
      have hm₂ : x ∈ blocks m ∧ y₂ ∈ blocks m := heq ▸ hcol₂.choose_spec
      have hlm : l ≠ m := fun h ↦ hx_not (h ▸ hm₁.1)
      exact hP.inter_lines_subsingleton hlm ⟨hy₁l, hm₁.2⟩ ⟨hy₂l, hm₂.2⟩
    · obtain ⟨hmx, y, hyl, hym⟩ := mem_collinearOnLine.mp hm
      rw [mem_pointPencil] at hmx hyl hym
      have hy_mem : y ∈ collinearOnLine blocks x l :=
        mem_collinearOnLine.mpr ⟨hyl, m, hmx, hym⟩
      refine ⟨y, hy_mem, ?_⟩
      obtain ⟨hxm', hym'⟩ := (mem_collinearOnLine.mp hy_mem).2.choose_spec
      have hxy : x ≠ y := fun h ↦ hx_not (h ▸ hyl)
      exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α) hxy hxm' hym' hmx hym

end CliquesAndDuality

/-! ### Part 4: Bose's Strongly Regular Collinearity Graph Theorem (1963) -/

section BoseStronglyRegular

variable {P L : Type*} [Fintype P] [Fintype L] {blocks : L → Finset P}
  [DecidableRel (collinearityGraph blocks).Adj] {s t α : ℕ}

private lemma card_commonNeighbors_of_adj [hP : IsPartialGeometry blocks s t α] (hs : 1 ≤ s)
    {x y : P} (hadj : (collinearityGraph blocks).Adj x y) :
    Fintype.card ((collinearityGraph blocks).commonNeighbors x y) = s - 1 + t * (α - 1) := by
  classical
  obtain ⟨hxy, l₀, hx₀, hy₀⟩ := (collinearityGraph_adj blocks x y).mp hadj
  let CN : Finset P :=
    (collinearityGraph blocks).neighborFinset x ∩ (collinearityGraph blocks).neighborFinset y
  have hcard_eq : Fintype.card ((collinearityGraph blocks).commonNeighbors x y) = CN.card := by
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [CN, SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
  rw [hcard_eq]
  have hpart : CN.card = (CN ∩ blocks l₀).card + (CN \ blocks l₀).card :=
    (Finset.card_inter_add_card_sdiff CN (blocks l₀)).symm
  have hon_line : CN ∩ blocks l₀ = ((blocks l₀).erase x).erase y := by
    ext z
    simp only [CN, Finset.mem_inter, SimpleGraph.mem_neighborFinset, collinearityGraph_adj,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨hxz, _⟩, ⟨hyz, _⟩⟩, hz₀⟩
      exact ⟨hyz.symm, hxz.symm, hz₀⟩
    · rintro ⟨hzy, hzx, hz₀⟩
      exact ⟨⟨⟨hzx.symm, l₀, hx₀, hz₀⟩, ⟨hzy.symm, l₀, hy₀, hz₀⟩⟩, hz₀⟩
  have hon_card : (CN ∩ blocks l₀).card = s - 1 := by
    rw [hon_line, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy₀⟩),
      Finset.card_erase_of_mem hx₀, hP.card_lines l₀]
    omega
  let M : Finset L := (pointPencil blocks x).erase l₀
  let F : L → Finset P := fun m ↦ (collinearOnLine blocks y m).erase x
  have hoff_line : CN \ blocks l₀ = M.biUnion F := by
    ext z
    simp only [CN, M, F, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      collinearityGraph_adj, Finset.mem_biUnion, Finset.mem_erase, mem_pointPencil,
      mem_collinearOnLine]
    constructor
    · rintro ⟨⟨⟨hxz, m, hxm, hzm⟩, ⟨_, hcol_yz⟩⟩, hzl₀⟩
      exact ⟨m, ⟨fun h ↦ hzl₀ (h ▸ hzm), hxm⟩, hxz.symm, hzm, hcol_yz⟩
    · rintro ⟨m, ⟨hm_ne, hxm⟩, hzx, hzm, hcol_yz⟩
      have hzl₀ : z ∉ blocks l₀ := fun hzl₀ ↦ hm_ne
        (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α) hzx hzm hxm hzl₀ hx₀)
      have hyz : y ≠ z := fun h ↦ hzl₀ (h ▸ hy₀)
      exact ⟨⟨⟨hzx.symm, m, hxm, hzm⟩, ⟨hyz, hcol_yz⟩⟩, hzl₀⟩
  have hdisj : Set.PairwiseDisjoint (M : Set L) F := fun m₁ hm₁ m₂ hm₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_coe, Finset.mem_erase, mem_pointPencil] at hm₁ hm₂
    simp only [F, Finset.mem_erase, mem_collinearOnLine] at hz₁ hz₂
    exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α)
      hz₁.1 hz₁.2.1 hm₁.2 hz₂.2.1 hm₂.2)
  have hF_card : ∀ m ∈ M, (F m).card = α - 1 := by
    intro m hm
    rw [Finset.mem_erase, mem_pointPencil] at hm
    have hym_not : y ∉ blocks m := fun hym ↦ hm.1
      (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α) hxy hm.2 hym hx₀ hy₀)
    have hx_mem : x ∈ collinearOnLine blocks y m :=
      mem_collinearOnLine.mpr ⟨hm.2, l₀, hy₀, hx₀⟩
    rw [Finset.card_erase_of_mem hx_mem, hP.card_collinearOnLine y m hym_not]
  have hoff_card : (CN \ blocks l₀).card = t * (α - 1) := by
    rw [hoff_line, Finset.card_biUnion hdisj, Finset.sum_congr rfl hF_card, Finset.sum_const,
      smul_eq_mul, Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hx₀),
      hP.card_pointPencil x, Nat.add_sub_cancel]
  rw [hpart, hon_card, hoff_card]

private lemma card_commonNeighbors_of_not_adj [hP : IsPartialGeometry blocks s t α]
    {x y : P} (hxy : x ≠ y) (hnadj : ¬ (collinearityGraph blocks).Adj x y) :
    Fintype.card ((collinearityGraph blocks).commonNeighbors x y) = (t + 1) * α := by
  classical
  have hncol : ¬ Collinear blocks x y := fun hcol ↦
    hnadj ((collinearityGraph_adj blocks x y).mpr ⟨hxy, hcol⟩)
  let CN : Finset P :=
    (collinearityGraph blocks).neighborFinset x ∩ (collinearityGraph blocks).neighborFinset y
  have hcard_eq : Fintype.card ((collinearityGraph blocks).commonNeighbors x y) = CN.card := by
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [CN, SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]
  rw [hcard_eq]
  have hbi : CN = (pointPencil blocks x).biUnion (collinearOnLine blocks y) := by
    ext z
    simp only [CN, Finset.mem_inter, SimpleGraph.mem_neighborFinset, collinearityGraph_adj,
      Finset.mem_biUnion, mem_pointPencil, mem_collinearOnLine]
    constructor
    · rintro ⟨⟨_, m, hxm, hzm⟩, ⟨_, hcol_yz⟩⟩
      exact ⟨m, hxm, hzm, hcol_yz⟩
    · rintro ⟨m, hxm, hzm, hcol_yz⟩
      have hxz : x ≠ z := fun h ↦ hncol (h ▸ hcol_yz).symm
      have hyz : y ≠ z := fun h ↦ hncol ⟨m, hxm, h ▸ hzm⟩
      exact ⟨⟨hxz, m, hxm, hzm⟩, ⟨hyz, hcol_yz⟩⟩
  have hdisj : Set.PairwiseDisjoint (pointPencil blocks x : Set L)
      (collinearOnLine blocks y) := fun m₁ hm₁ m₂ hm₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_coe, mem_pointPencil] at hm₁ hm₂
    rw [mem_collinearOnLine] at hz₁ hz₂
    have hzx : z ≠ x := fun h ↦ hncol (h ▸ hz₁.2).symm
    exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t) (α := α)
      hzx hz₁.1 hm₁ hz₂.1 hm₂)
  have hF_card : ∀ m ∈ pointPencil blocks x, (collinearOnLine blocks y m).card = α := by
    intro m hm
    rw [mem_pointPencil] at hm
    exact hP.card_collinearOnLine y m (fun hym ↦ hncol ⟨m, hm, hym⟩)
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hF_card, Finset.sum_const, smul_eq_mul,
    hP.card_pointPencil x]

/-- **Bose's Strongly Regular Collinearity Graph Theorem (1963)**: for any finite partial geometry
`pg(s, t, α)` with `1 ≤ s`, `BlockIncidence.collinearityGraph blocks` is strongly regular with
parameters `((s + 1) * (s * t + α) / α, s * (t + 1), s - 1 + t * (α - 1), (t + 1) * α)`. -/
theorem isSRGWith_collinearityGraph [IsPartialGeometry blocks s t α] (hs : 1 ≤ s) :
    (collinearityGraph blocks).IsSRGWith
      ((s + 1) * (s * t + α) / α) (s * (t + 1)) (s - 1 + t * (α - 1)) ((t + 1) * α) where
  card := card_points_eq (blocks := blocks) (s := s) (t := t) (α := α)
  regular := isRegularOfDegree_collinearityGraph (blocks := blocks) (s := s) (t := t) (α := α)
  of_adj _ _ hadj := card_commonNeighbors_of_adj (blocks := blocks) (s := s) (t := t) (α := α)
    hs hadj
  of_not_adj _ _ hne hnadj := card_commonNeighbors_of_not_adj (blocks := blocks) (s := s) (t := t)
    (α := α) hne hnadj

end BoseStronglyRegular

end IsPartialGeometry

end BlockIncidence

namespace IsGeneralizedQuadrangle

/-- Strongly regular collinearity graph of a finite generalized quadrangle `GQ(s, t)` with
`1 ≤ s`, obtained as the `α = 1` specialization of
`BlockIncidence.IsPartialGeometry.isSRGWith_collinearityGraph`. -/
theorem isSRGWith_collinearityGraph {P L : Type*} [Fintype P] [Fintype L]
    {blocks : L → Finset P} [DecidableRel (BlockIncidence.collinearityGraph blocks).Adj]
    {s t : ℕ} [IsGeneralizedQuadrangle blocks s t] (hs : 1 ≤ s) :
    (BlockIncidence.collinearityGraph blocks).IsSRGWith
      ((s + 1) * (s * t + 1)) (s * (t + 1)) (s - 1) (t + 1) := by
  have : BlockIncidence.IsPartialGeometry blocks s t 1 := IsGeneralizedQuadrangle.isPartialGeometry
  simpa using BlockIncidence.IsPartialGeometry.isSRGWith_collinearityGraph
    (blocks := blocks) (s := s) (t := t) (α := 1) hs

end IsGeneralizedQuadrangle

/-! ### Part 5: Concrete `α = 2` Witness (`pg(4, 1, 2)` / `T(6)`) and Sharpness Benchmarks -/

namespace BlockIncidence

/-- Line family of the classical partial geometry `pg(4, 1, 2)` on the `15` `2`-element subsets of
`Fin 6`, indexed by `Fin 6`: line `i` consists of all `2`-subsets containing `i`. -/
def triangularSixPGLines (i : Fin 6) : Finset {e : Finset (Fin 6) // e.card = 2} :=
  Finset.univ.filter (fun e ↦ i ∈ e.val)

/-- Definitional unfolding of `BlockIncidence.triangularSixPGLines`. -/
lemma triangularSixPGLines_def (i : Fin 6) :
    triangularSixPGLines i = Finset.univ.filter (fun e ↦ i ∈ e.val) := rfl

/-- Membership characterization for `BlockIncidence.triangularSixPGLines`. -/
@[simp, grind =]
lemma mem_triangularSixPGLines {i : Fin 6} {e : {e : Finset (Fin 6) // e.card = 2}} :
    e ∈ triangularSixPGLines i ↔ i ∈ e.val := by
  simp [triangularSixPGLines_def]

/-- The `2`-subset incidence structure on `Fin 6` realizes Bose's partial geometry `pg(4, 1, 2)`
with `α = 2 > 1`. -/
instance instIsPartialGeometryTriangularSix :
    IsPartialGeometry triangularSixPGLines 4 1 2 where
  lines_nonempty := ⟨0, Finset.mem_univ 0⟩
  α_pos := by decide
  card_lines i := by
    have hcard_er : ((Finset.univ : Finset (Fin 6)).erase i).card = 4 + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [← hcard_er]
    symm
    refine Finset.card_bij
      (fun j hj ↦ ⟨{i, j}, Finset.card_pair (Finset.mem_erase.mp hj).1.symm⟩)
      (fun j _ ↦ mem_triangularSixPGLines.mpr (Finset.mem_insert_self i {j}))
      (fun j₁ hj₁ j₂ _ heq ↦ ?_)
      (fun e he ↦ ?_)
    · have hmem : j₁ ∈ ({i, j₂} : Finset (Fin 6)) := by
        rw [← Subtype.mk.inj heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      rcases Finset.mem_insert.mp hmem with rfl | hj₁₂
      · exact False.elim ((Finset.mem_erase.mp hj₁).1 rfl)
      · exact Finset.mem_singleton.mp hj₁₂
    · have hi : i ∈ e.val := mem_triangularSixPGLines.mp he
      have hcard1 : (e.val.erase i).card = 1 := by
        rw [Finset.card_erase_of_mem hi, e.property]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ e.val.erase i := hj ▸ Finset.mem_singleton_self j
      refine ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj_mem).1, Finset.mem_univ j⟩, ?_⟩
      ext k
      change k ∈ ({i, j} : Finset (Fin 6)) ↔ k ∈ e.val
      rw [← hj, Finset.insert_erase hi]
  card_pointPencil e := by
    have hp : pointPencil triangularSixPGLines e = e.val := by
      ext i
      simp
    rw [hp, e.property]
  inter_lines_subsingleton i₁ i₂ hne e₁ he₁ e₂ he₂ := by
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_triangularSixPGLines] at he₁ he₂
    have hsub₁ : ({i₁, i₂} : Finset (Fin 6)) ⊆ e₁.val := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact he₁.1
      · exact (Finset.mem_singleton.mp hk') ▸ he₁.2
    have hsub₂ : ({i₁, i₂} : Finset (Fin 6)) ⊆ e₂.val := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact he₂.1
      · exact (Finset.mem_singleton.mp hk') ▸ he₂.2
    have hpair : ({i₁, i₂} : Finset (Fin 6)).card = 2 := Finset.card_pair hne
    have heq₁ := Finset.eq_of_subset_of_card_le hsub₁ (by rw [e₁.property, hpair])
    have heq₂ := Finset.eq_of_subset_of_card_le hsub₂ (by rw [e₂.property, hpair])
    exact Subtype.ext (heq₁.symm.trans heq₂)
  card_collinearOnLine e i hei := by
    have hi_not : i ∉ e.val := by simpa [mem_triangularSixPGLines] using hei
    refine Eq.trans ?_ e.property
    symm
    refine Finset.card_bij
      (fun j hj ↦ ⟨{i, j}, Finset.card_pair (fun h ↦ hi_not (h ▸ hj))⟩)
      (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ _ heq ↦ ?_)
      (fun f hf ↦ ?_)
    · refine mem_collinearOnLine.mpr ⟨mem_triangularSixPGLines.mpr (Finset.mem_insert_self i {j}),
        ⟨j, mem_triangularSixPGLines.mpr hj, mem_triangularSixPGLines.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩⟩
    · have hmem : j₁ ∈ ({i, j₂} : Finset (Fin 6)) := by
        rw [← Subtype.mk.inj heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      rcases Finset.mem_insert.mp hmem with rfl | hj₁₂
      · exact False.elim (hi_not hj₁)
      · exact Finset.mem_singleton.mp hj₁₂
    · obtain ⟨hfi, j, hje, hjf⟩ := mem_collinearOnLine.mp hf
      rw [mem_triangularSixPGLines] at hfi hje hjf
      have hij : i ≠ j := fun h ↦ hi_not (h ▸ hje)
      have hsub : ({i, j} : Finset (Fin 6)) ⊆ f.val := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hfi
        · exact (Finset.mem_singleton.mp hk') ▸ hjf
      refine ⟨j, hje, Subtype.ext ?_⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [f.property, Finset.card_pair hij])

/-- Two `2`-subsets of `Fin 6` are adjacent in `collinearityGraph triangularSixPGLines` (the
triangular graph `T(6)`) iff they are distinct and share an element. -/
@[grind =]
theorem collinearityGraph_triangularSixPGLines_adj
    (e₁ e₂ : {e : Finset (Fin 6) // e.card = 2}) :
    (collinearityGraph triangularSixPGLines).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (e₁.val ∩ e₂.val).Nonempty := by
  simp [collinearityGraph_adj, collinear_iff, Finset.Nonempty]

/-- The collinearity graph of `BlockIncidence.triangularSixPGLines` (the triangular graph `T(6)`)
is a strongly regular graph `SRG(15, 8, 4, 4)`. -/
theorem isSRGWith_collinearityGraph_triangularSixPGLines :
    (collinearityGraph triangularSixPGLines).IsSRGWith 15 8 4 4 := by
  simpa using IsPartialGeometry.isSRGWith_collinearityGraph
    (blocks := triangularSixPGLines) (s := 4) (t := 1) (α := 2) (by decide)

/-- Negative benchmark: `BlockIncidence.triangularSixPGLines` is not a `pg(4, 1, 1)` partial
geometry. -/
theorem not_isPartialGeometry_triangularSixPGLines_one :
    ¬ IsPartialGeometry triangularSixPGLines 4 1 1 := by
  intro h1
  let e₀ : {e : Finset (Fin 6) // e.card = 2} := ⟨{1, 2}, by decide⟩
  have hnot : e₀ ∉ triangularSixPGLines 0 := by
    rw [mem_triangularSixPGLines]
    decide
  have hc2 := instIsPartialGeometryTriangularSix.card_collinearOnLine e₀ 0 hnot
  have hc1 := h1.card_collinearOnLine e₀ 0 hnot
  omega

/-- Negative benchmark: `BlockIncidence.triangularSixPGLines` is not a generalized quadrangle
`GQ(4, 1)`. -/
theorem not_isGeneralizedQuadrangle_triangularSixPGLines :
    ¬ IsGeneralizedQuadrangle triangularSixPGLines 4 1 := by
  rw [← isPartialGeometry_one_iff_isGeneralizedQuadrangle]
  exact not_isPartialGeometry_triangularSixPGLines_one

/-- Parameter-divisibility nonexistence witness: no partial geometry `pg(1, 1, 3)` exists on any
point carrier and finite line carrier because `3 ∤ (1 + 1) * (1 * 1 + 3) = 8`. -/
theorem not_exists_isPartialGeometry_one_one_three.{u, v} :
    ¬ ∃ (P : Type u) (L : Type v) (_ : Fintype L) (blocks : L → Finset P),
      IsPartialGeometry blocks 1 1 3 := by
  rintro ⟨P, L, _, blocks, hP⟩
  have hdvd : 3 ∣ (1 + 1) * (1 * 1 + 3) :=
    IsPartialGeometry.dvd_mul_point_count (blocks := blocks) (s := 1) (t := 1) (α := 3)
  norm_num at hdvd

end BlockIncidence
