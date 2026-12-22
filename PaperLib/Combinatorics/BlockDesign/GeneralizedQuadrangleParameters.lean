module

public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Trace

/-!
# Generalized Quadrangle Duality, Higman's Conditions, Parameter Bounds, and Fixed Subquadrangles

Duality via `BlockIncidence.pointPencil`, collinear and non-collinear point counts, Higman's
divisibility condition and Higman's inequality for finite generalized quadrangles
$\mathrm{GQ}(s, t)$ (together with the concrete $(1, 2)$ complete-bipartite witness showing
sharpness of `1 < s` in `t ≤ s ^ 2`), point–line cardinality exponent inequalities, modified
divisibility conditions, non-$2$-transitivity of automorphism actions, and fixed-point
subquadrangles under point- and line-transitive automorphism groups. All results are proved under
standard Lean axioms.

## Main declarations

- `PaperLib.BlockIncidence.Aut.dualMulEquiv`, `PaperLib.IsGeneralizedQuadrangle.dual`,
  `PaperLib.IsGeneralizedQuadrangle.natCard_lines_eq`,
  `PaperLib.BlockIncidence.instDecidableRelCollinear`: point–line duality of $\mathrm{GQ}(s, t)$
  via `BlockIncidence.pointPencil`, bundled automorphism group isomorphism, `Nat.card` line count,
  and decidable collinearity.
- `PaperLib.IsGeneralizedQuadrangle.card_collinear_ne_eq`,
  `PaperLib.IsGeneralizedQuadrangle.card_not_collinear_eq`: exact counts `s * (t + 1)` and
  `s ^ 2 * t` of points collinear (distinct from `α`) and non-collinear with a point `α`.
- `PaperLib.IsGeneralizedQuadrangle.add_dvd_mul_succ`,
  `PaperLib.IsGeneralizedQuadrangle.le_sq_of_one_lt_left`,
  `PaperLib.IsGeneralizedQuadrangle.le_sq_of_one_lt_right`,
  `PaperLib.BlockIncidence.completeBipartiteThreeGQLines`: Higman's divisibility condition
  `s + t ∣ s * t * (s + 1) * (t + 1)` (via an idempotent spectral projector in `Matrix P P ℚ`),
  Higman's inequalities `t ≤ s ^ 2` (`1 < s`) and `s ≤ t ^ 2` (`1 < t`) via double counting and
  Cauchy–Schwarz, and the sharp `GQ(1, 2)` witness on `Bool × Fin 3`.
- `PaperLib.IsGeneralizedQuadrangle.card_points_pow_four_lt_card_lines_pow_five`,
  `PaperLib.IsGeneralizedQuadrangle.card_lines_pow_four_lt_card_points_pow_five`,
  `PaperLib.Int.add_dvd_mul_gcd_sq_and_sub_sq`, `PaperLib.Int.add_dvd_mul_sub_sq_of_four_mul`,
  `PaperLib.Nat.add_dvd_mul_gcd_sq`,
  `PaperLib.IsGeneralizedQuadrangle.add_dvd_four_mul_gcd_sq`: point–line exponent inequalities
  and modified divisibility conditions.
- `PaperLib.IsGeneralizedQuadrangle.not_isTwoTransitive`, `PaperLib.BlockIncidence.fixedBlocks`,
  `PaperLib.BlockIncidence.Aut.centralizerToFixedAut`,
  `PaperLib.IsGeneralizedQuadrangle.exists_fixedSubquadrangle`: non-$2$-transitivity of
  automorphism actions, induced fixed-point/fixed-line incidence structure, centralizer restriction
  homomorphism, and fixed subquadrangle theorem.

## References

- S. E. Payne and J. A. Thas, *Finite Generalized Quadrangles*, 2nd ed., EMS Series of Lectures
  in Mathematics, European Mathematical Society, Zürich, 2009, DOI: `10.4171/066`.
- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete (3), Vol. 18, Springer, Berlin, 1989,
  DOI: `10.1007/978-3-642-74341-2`.
- D. G. Higman, "Invariant relations, coherent configurations and generalized polygons," in
  *Combinatorics*, NATO Adv. Study Inst. Ser., Ser. C, Math. Phys. Sci., Vol. 16, Springer,
  Dordrecht, 1975, pp. 347–363, DOI: `10.1007/978-94-010-1826-5_18`.
- R. C. Bose, "Strongly regular graphs, partial geometries and partially balanced designs,"
  *Pacific Journal of Mathematics* **13** (1963), no. 2, 389–419,
  DOI: `10.2140/pjm.1963.13.389`.
* Vishnuram Arumugam, *Large Ree groups acting point and line-primitively on finite generalised
  quadrangles*, arXiv:2610.39690 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib

open _root_.BlockIncidence
open _root_.IsGeneralizedQuadrangle

/-! ### Part 1: Dual Generalized Quadrangle & Automorphism Group Duality -/

namespace BlockIncidence

section DualAut

variable {P L : Type*}

/-- Canonical group isomorphism `Aut blocks ≃* Aut (pointPencil blocks)` swapping point and block
permutations. -/
@[expose]
noncomputable def Aut.dualMulEquiv [Fintype L] (blocks : L → Finset P) :
    Aut blocks ≃* Aut (pointPencil blocks) where
  toFun g := Aut.mkOfEquivs (Aut.blockEquiv g) g.pointEquiv fun l x ↦ by
    simp only [mem_pointPencil, Aut.mem_blocks_iff]
  invFun h := Aut.mkOfEquivs (Aut.blockEquiv h) h.pointEquiv fun x l ↦ by
    simpa only [mem_pointPencil] using (Aut.mem_blocks_iff h l x)
  left_inv g := by
    apply Configuration.Collineation.ext
    · ext x; rfl
    · ext ⟨l⟩
      simp only [Aut.mkOfEquivs_def, Iso.mkOfEquivs_def, Equiv.trans_apply,
        Line.equiv_apply, Line.equiv_symm_apply]
      rw [Aut.blockEquiv_def, Iso.blockEquiv_def]
      simp
  right_inv h := by
    apply Configuration.Collineation.ext
    · ext l; rfl
    · ext ⟨x⟩
      simp only [Aut.mkOfEquivs_def, Iso.mkOfEquivs_def, Equiv.trans_apply,
        Line.equiv_apply, Line.equiv_symm_apply]
      rw [Aut.blockEquiv_def, Iso.blockEquiv_def]
      simp
  map_mul' g₁ g₂ := by
    apply Configuration.Collineation.ext
    · ext l; simp [Aut.mkOfEquivs_def]
    · ext ⟨x⟩; simp [Aut.mkOfEquivs_def, Iso.mkOfEquivs_def]

/-- Definitional characterization of `BlockIncidence.Aut.dualMulEquiv` on an automorphism `g`. -/
lemma Aut.dualMulEquiv_def [Fintype L] (blocks : L → Finset P) (g : Aut blocks) :
    Aut.dualMulEquiv blocks g =
      Aut.mkOfEquivs (Aut.blockEquiv g) g.pointEquiv
        (fun _ _ ↦ by simp only [mem_pointPencil, Aut.mem_blocks_iff]) := rfl

/-- The point permutation of `Aut.dualMulEquiv blocks g` is `Aut.blockEquiv g`. -/
@[simp, grind =]
lemma Aut.dualMulEquiv_pointEquiv [Fintype L] (blocks : L → Finset P)
    (g : Aut blocks) : (Aut.dualMulEquiv blocks g).pointEquiv = Aut.blockEquiv g := rfl

/-- The block permutation of `Aut.dualMulEquiv blocks g` is `g.pointEquiv`. -/
@[simp, grind =]
lemma Aut.dualMulEquiv_blockEquiv [Fintype L] (blocks : L → Finset P)
    (g : Aut blocks) : Aut.blockEquiv (Aut.dualMulEquiv blocks g) = g.pointEquiv :=
  Aut.blockEquiv_mkOfEquivs _ _ _

/-- The point permutation of `(Aut.dualMulEquiv blocks).symm h` is `Aut.blockEquiv h`. -/
@[simp, grind =]
lemma Aut.dualMulEquiv_symm_pointEquiv [Fintype L] (blocks : L → Finset P)
    (h : Aut (pointPencil blocks)) :
    ((Aut.dualMulEquiv blocks).symm h).pointEquiv = Aut.blockEquiv h := rfl

/-- The block permutation of `(Aut.dualMulEquiv blocks).symm h` is `h.pointEquiv`. -/
@[simp, grind =]
lemma Aut.dualMulEquiv_symm_blockEquiv [Fintype L] (blocks : L → Finset P)
    (h : Aut (pointPencil blocks)) :
    Aut.blockEquiv ((Aut.dualMulEquiv blocks).symm h) = h.pointEquiv :=
  Aut.blockEquiv_mkOfEquivs _ _ _

/-- The double point-pencil of `blocks : L → Finset P` recovers `blocks`. -/
@[simp, grind =]
lemma pointPencil_pointPencil [Fintype P] [Fintype L] (blocks : L → Finset P) (l : L) :
    pointPencil (pointPencil blocks) l = blocks l := by ext x; simp

/-- Decidability of `BlockIncidence.Collinear blocks` on `[DecidableEq P]`. -/
instance instDecidableRelCollinear [Fintype L] {blocks : L → Finset P} [DecidableEq P] :
    DecidableRel (Collinear blocks) := fun x y ↦
  decidable_of_iff (∃ l : L, x ∈ blocks l ∧ y ∈ blocks l) (collinear_iff blocks x y).symm

end DualAut

end BlockIncidence

namespace IsGeneralizedQuadrangle
open BlockIncidence

section DualityAndCounts
variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

/-- Point–line duality: if `blocks : L → Finset P` is a `GQ(s, t)` on finite `P`, then
`BlockIncidence.pointPencil blocks : P → Finset L` is a `GQ(t, s)`. -/
theorem dual [Fintype P] [hQ : IsGeneralizedQuadrangle blocks s t] :
    IsGeneralizedQuadrangle (pointPencil blocks) t s where
  lines_nonempty := by
    obtain ⟨l₀, _⟩ := hQ.lines_nonempty
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₀]; omega)
    exact ⟨x₀, Finset.mem_univ x₀⟩
  card_lines x := hQ.card_pointPencil x
  card_pointPencil l := by rw [pointPencil_pointPencil]; exact hQ.card_lines l
  inter_lines_subsingleton x y hxy l₁ hl₁ l₂ hl₂ := by
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_pointPencil] at hl₁ hl₂
    exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) hxy hl₁.1 hl₁.2 hl₂.1 hl₂.2
  existsUnique_collinear_on_line l x hlx := by
    have hx_not : x ∉ blocks l := by simpa [mem_pointPencil] using hlx
    obtain ⟨y, ⟨hyl, m, hxm, hym⟩, huniq⟩ := hQ.existsUnique_collinear_on_line x l hx_not
    refine ⟨m, ⟨(mem_pointPencil blocks).mpr hxm, ⟨y, (mem_pointPencil blocks).mpr hyl,
      (mem_pointPencil blocks).mpr hym⟩⟩, ?_⟩
    rintro m' ⟨hm'x, z, hzl, hzm'⟩
    rw [mem_pointPencil] at hm'x hzl hzm'
    have hzy : z = y := huniq z ⟨hzl, m', hm'x, hzm'⟩
    have hzx : z ≠ x := fun h ↦ hx_not (h ▸ hzl)
    exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) hzx hzm' hm'x (hzy ▸ hym) hxm

/-- Line cardinality (`Nat.card`): `Nat.card L = (t + 1) * (s * t + 1)`. -/
theorem natCard_lines_eq [IsGeneralizedQuadrangle blocks s t] :
    Nat.card L = (t + 1) * (s * t + 1) := by
  simpa [Nat.card_eq_fintype_card] using card_lines_eq (blocks := blocks) (s := s) (t := t)

/-- Every point `α` of `GQ(s, t)` is collinear with `s * (t + 1)` other points. -/
theorem card_collinear_ne_eq [Fintype P] [DecidableEq P]
    [IsGeneralizedQuadrangle blocks s t] (α : P) :
    (Finset.univ.filter (fun β ↦ β ≠ α ∧ Collinear blocks α β)).card = s * (t + 1) := by
  classical
  have hdeg := isRegularOfDegree_collinearityGraph (blocks := blocks) (s := s) (t := t) α
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  refine Eq.trans (congrArg Finset.card ?_) hdeg
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
    collinearityGraph_adj]
  exact ⟨fun ⟨hne, hcol⟩ ↦ ⟨hne.symm, hcol⟩, fun ⟨hne, hcol⟩ ↦ ⟨hne.symm, hcol⟩⟩

/-- Every point `α` of `GQ(s, t)` is non-collinear with `s ^ 2 * t` points. -/
theorem card_not_collinear_eq [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] (α : P) :
    (Finset.univ.filter (fun β ↦ ¬ Collinear blocks α β)).card = s ^ 2 * t := by
  have hα_col : Collinear blocks α α := by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil α]; omega)
    exact ⟨l, (mem_pointPencil blocks).mp hl, (mem_pointPencil blocks).mp hl⟩
  have hpart : (Finset.univ.filter (fun β ↦ ¬ Collinear blocks α β)).card +
      (Finset.univ.filter (fun β ↦ β ≠ α ∧ Collinear blocks α β)).card + 1 = Fintype.card P := by
    have hsplit : Finset.univ.filter (fun β ↦ Collinear blocks α β) =
        insert α (Finset.univ.filter (fun β ↦ β ≠ α ∧ Collinear blocks α β)) := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ by by_cases hβα : β = α <;> [exact Or.inl hβα; exact Or.inr ⟨hβα, h⟩],
        fun h ↦ h.elim (fun h ↦ h ▸ hα_col) And.right⟩
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (p := fun β ↦ Collinear blocks α β)
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_univ] at hadd
    omega
  rw [card_collinear_ne_eq (blocks := blocks) (s := s) (t := t) α,
    card_points_eq (blocks := blocks) (s := s) (t := t)] at hpart
  have hident : s ^ 2 * t + s * (t + 1) + 1 = (s + 1) * (s * t + 1) := by ring
  omega

end DualityAndCounts

/-! ### Part 2: Higman's Divisibility Condition & Higman's Inequality -/

section HigmanDivisibility

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

private lemma card_common_collinear_of_not_collinear [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] {x y : P} (hxy : ¬ Collinear blocks x y) :
    (Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y)).card = t + 1 := by
  rw [← hQ.card_pointPencil x]
  refine Finset.card_bij
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1.choose)
    (fun z hz ↦ (mem_pointPencil blocks).mpr (Finset.mem_filter.mp hz).2.1.choose_spec.1)
    (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_)
    (fun l hl ↦ ?_)
  · obtain ⟨_, hxz₁, hz₁y⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨_, hxz₂, hz₂y⟩ := Finset.mem_filter.mp hz₂
    set l := hxz₁.choose
    have hl₁ : x ∈ blocks l ∧ z₁ ∈ blocks l := hxz₁.choose_spec
    have hl₂ : x ∈ blocks l ∧ z₂ ∈ blocks l := heq ▸ hxz₂.choose_spec
    have hyl : y ∉ blocks l := fun hy ↦ hxy ⟨l, hl₁.1, hy⟩
    have hu := (hQ.existsUnique_collinear_on_line y l hyl).choose_spec.2
    exact (hu z₁ ⟨hl₁.2, hz₁y.symm⟩).trans (hu z₂ ⟨hl₂.2, hz₂y.symm⟩).symm
  · have hxl : x ∈ blocks l := (mem_pointPencil blocks).mp hl
    have hyl : y ∉ blocks l := fun hy ↦ hxy ⟨l, hxl, hy⟩
    obtain ⟨z, ⟨hzl, hzy⟩, _⟩ := hQ.existsUnique_collinear_on_line y l hyl
    have hz_mem : z ∈ Finset.univ.filter (fun w ↦ Collinear blocks x w ∧ Collinear blocks w y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨l, hxl, hzl⟩, hzy.symm⟩
    refine ⟨z, hz_mem, ?_⟩
    have hspec := (Finset.mem_filter.mp hz_mem).2.1.choose_spec
    have hzx : z ≠ x := fun h ↦ hxy (h ▸ hzy).symm
    exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) hzx hspec.2 hspec.1 hzl hxl

private lemma trace_eq_finrank_range_of_mul_self [Fintype P]
    {M : Matrix P P ℚ} (hM : M * M = M) :
    M.trace = (Module.finrank ℚ (LinearMap.range M.mulVecLin) : ℚ) := by
  have hidem : IsIdempotentElem M.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hM]
  have htr := (LinearMap.isProj_range_iff_isIdempotentElem M.mulVecLin).mpr hidem |>.trace
  simpa only [Matrix.trace_mulVecLin_eq] using htr

private lemma collinearityAdjMatrix_mul_self [Fintype P] [DecidableEq P]
    [DecidableRel (collinearityGraph blocks).Adj]
    [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 0 < s) :
    let A : Matrix P P ℚ :=
      Matrix.of fun x y ↦ if (collinearityGraph blocks).Adj x y then 1 else 0
    let J : Matrix P P ℚ := Matrix.of fun _ _ ↦ 1
    A * A = ((s : ℚ) - (t : ℚ) - 2) • A + (((s - 1) * (t + 1) : ℕ) : ℚ) •
      (1 : Matrix P P ℚ) + ((t + 1 : ℕ) : ℚ) • J := by
  intro A J
  ext x y
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, A, J, mul_ite, mul_one, mul_zero]
  have hsum_ite : (∑ z : P, if (collinearityGraph blocks).Adj z y then
      if (collinearityGraph blocks).Adj x z then (1 : ℚ) else 0 else 0) =
      ((Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
        (collinearityGraph blocks).Adj z y)).card : ℚ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h1 : (collinearityGraph blocks).Adj x z <;>
      by_cases h2 : (collinearityGraph blocks).Adj z y <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
  rw [hsum_ite]
  by_cases hxy : x = y
  · subst hxy
    have hcard : (Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
        (collinearityGraph blocks).Adj z x)).card = s * (t + 1) := by
      have heq : Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
          (collinearityGraph blocks).Adj z x) =
          Finset.univ.filter (fun z ↦ z ≠ x ∧ Collinear blocks x z) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, collinearityGraph_adj]
        exact ⟨fun ⟨⟨hxz, hcol⟩, _⟩ ↦ ⟨hxz.symm, hcol⟩,
          fun ⟨hzx, hcol⟩ ↦ ⟨⟨hzx.symm, hcol⟩, ⟨hzx, hcol.symm⟩⟩⟩
      rw [heq, card_collinear_ne_eq (blocks := blocks) (s := s) (t := t) x]
    have hnirr : ¬ (collinearityGraph blocks).Adj x x :=
      (collinearityGraph blocks).loopless.irrefl x
    rw [hcard]; simp only [hnirr, ↓reduceIte, zero_add]
    push_cast [Nat.cast_sub hs]; ring
  · by_cases hadj : (collinearityGraph blocks).Adj x y
    · have hcard : (Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
          (collinearityGraph blocks).Adj z y)).card = s - 1 := by
        have hnc :=
          ncard_commonNeighbors_collinearityGraph_eq (blocks := blocks) (s := s) (t := t) hadj
        have hcoe : (collinearityGraph blocks).commonNeighbors x y =
            (Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
              (collinearityGraph blocks).Adj z y) : Set P) := by
          ext z; simp only [SimpleGraph.mem_commonNeighbors, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
        rw [hcoe, Set.ncard_coe_finset] at hnc
        exact hnc
      rw [hcard]; simp only [hadj, hxy, ↓reduceIte, add_zero]
      rw [Nat.cast_sub hs]; push_cast; ring
    · have hncol : ¬ Collinear blocks x y := fun hcol ↦
        hadj ((collinearityGraph_adj blocks x y).mpr ⟨hxy, hcol⟩)
      have hcard : (Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
          (collinearityGraph blocks).Adj z y)).card = t + 1 := by
        have heq : Finset.univ.filter (fun z ↦ (collinearityGraph blocks).Adj x z ∧
            (collinearityGraph blocks).Adj z y) =
            Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, collinearityGraph_adj]
          exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
            ⟨⟨fun h ↦ hncol (h ▸ h2), h1⟩, ⟨fun h ↦ hncol (h ▸ h1), h2⟩⟩⟩
        rw [heq]
        exact card_common_collinear_of_not_collinear (blocks := blocks) (s := s) (t := t) hncol
      rw [hcard]; simp only [hadj, hxy, ↓reduceIte, zero_add]

/-- **Higman's Divisibility Condition**: for any finite generalized quadrangle `GQ(s, t)`,
`s + t` divides `s * t * (s + 1) * (t + 1)`. -/
theorem add_dvd_mul_succ [hQ : IsGeneralizedQuadrangle blocks s t] :
    s + t ∣ s * t * (s + 1) * (t + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  let A : Matrix P P ℚ := Matrix.of fun x y ↦ if (collinearityGraph blocks).Adj x y then 1 else 0
  let J : Matrix P P ℚ := Matrix.of fun _ _ ↦ 1
  have hN : Fintype.card P = (s + 1) * (s * t + 1) :=
    card_points_eq (blocks := blocks) (s := s) (t := t)
  have hA2 : A * A = ((s : ℚ) - (t : ℚ) - 2) • A + (((s - 1) * (t + 1) : ℕ) : ℚ) •
      (1 : Matrix P P ℚ) + ((t + 1 : ℕ) : ℚ) • J :=
    collinearityAdjMatrix_mul_self (blocks := blocks) (s := s) (t := t) hs
  have hAJ : A * J = ((s * (t + 1) : ℕ) : ℚ) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, A, J, mul_one]
    rw [Finset.sum_boole, ← card_collinear_ne_eq (blocks := blocks) (s := s) (t := t) x]
    congr 2; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, collinearityGraph_adj, ne_comm]
  have hJA : J * A = ((s * (t + 1) : ℕ) : ℚ) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, A, J, one_mul,
      mul_one]
    rw [Finset.sum_boole, ← card_collinear_ne_eq (blocks := blocks) (s := s) (t := t) y]
    congr 2; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, collinearityGraph_adj, collinear_comm]
  have hJJ : J * J = (((s + 1) * (s * t + 1) : ℕ) : ℚ) • J := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, J, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hst_ne : ((s + t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hst1_ne : ((s * t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℚ := ((t + 1 : ℕ) : ℚ) / ((s * t + 1 : ℕ) : ℚ)
  let B : Matrix P P ℚ := A + ((t + 1 : ℕ) : ℚ) • (1 : Matrix P P ℚ) - c • J
  let M : Matrix P P ℚ := ((s + t : ℕ) : ℚ)⁻¹ • B
  have hBB : B * B = ((s + t : ℕ) : ℚ) • B := by
    have h1 : B * B = A * A + ((t + 1 : ℕ) : ℚ) • A - c • (J * A) +
        ((t + 1 : ℕ) : ℚ) • (A + ((t + 1 : ℕ) : ℚ) • (1 : Matrix P P ℚ) - c • J) -
        c • (A * J + ((t + 1 : ℕ) : ℚ) • J - c • (J * J)) := by
      simp only [B, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        one_mul]
    rw [h1, hA2, hAJ, hJA, hJJ]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, B, c]
    field_simp [hst1_ne]
    push_cast [Nat.cast_sub hs]
    ring
  have hMM : M * M = M := by
    simp only [M, smul_mul_assoc, mul_smul_comm, hBB, smul_smul]
    congr 1
    field_simp [hst_ne]
  have htr_id : M.trace = (Module.finrank ℚ (LinearMap.range M.mulVecLin) : ℚ) :=
    trace_eq_finrank_range_of_mul_self hMM
  have htrA : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, A]
    exact Finset.sum_eq_zero fun x _ ↦ by simp
  have htr1 : (1 : Matrix P P ℚ).trace = (((s + 1) * (s * t + 1) : ℕ) : ℚ) := by
    simp [Matrix.trace_one, hN]
  have htrJ : J.trace = (((s + 1) * (s * t + 1) : ℕ) : ℚ) := by
    simp [Matrix.trace, Matrix.diag, J, hN]
  have htrM : M.trace = ((s * t * (s + 1) * (t + 1) : ℕ) : ℚ) / ((s + t : ℕ) : ℚ) := by
    simp only [M, B, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, htrA, htr1, htrJ,
      smul_eq_mul, c]
    field_simp [hst_ne, hst1_ne]
    push_cast
    ring
  set k : ℕ := Module.finrank ℚ (LinearMap.range M.mulVecLin)
  have hq : ((s * t * (s + 1) * (t + 1) : ℕ) : ℚ) = ((s + t : ℕ) : ℚ) * (k : ℚ) := by
    have hEq := htrM.symm.trans htr_id
    field_simp [hst_ne] at hEq
    linarith
  exact ⟨k, by exact_mod_cast hq⟩

end HigmanDivisibility

section HigmanInequality

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

private lemma card_not_collinear_both_eq [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] {x y : P} (hxy : ¬ Collinear blocks x y) :
    (Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ ¬ Collinear blocks y z)).card +
      s * t + s = s ^ 2 * t + t := by
  let V : Finset P := Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ ¬ Collinear blocks y z)
  have hdisj : Disjoint V
      (Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ Collinear blocks y z)) := by
    rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h1.2 h2.2
  have hunion : V ∪ Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ Collinear blocks y z) =
      Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z) := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V]; tauto
  have hsplit : V.card +
      (Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ Collinear blocks y z)).card =
      s ^ 2 * t := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      card_not_collinear_eq (blocks := blocks) (s := s) (t := t) x]
  have hcol_y : (Finset.univ.filter (fun z ↦ Collinear blocks y z)).card = s * t + s + 1 := by
    have hy_self : Collinear blocks y y := by
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil y]; omega)
      exact ⟨l, (mem_pointPencil blocks).mp hl, (mem_pointPencil blocks).mp hl⟩
    have heq : Finset.univ.filter (fun z ↦ Collinear blocks y z) =
        insert y (Finset.univ.filter (fun z ↦ z ≠ y ∧ Collinear blocks y z)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ by by_cases hzy : z = y <;> [exact Or.inl hzy; exact Or.inr ⟨hzy, h⟩],
        fun h ↦ h.elim (fun h ↦ h ▸ hy_self) And.right⟩
    rw [heq, Finset.card_insert_of_notMem (by simp),
      card_collinear_ne_eq (blocks := blocks) (s := s) (t := t) y]
    ring
  have hsplit_y :
      (Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks y z)).card +
      (Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ Collinear blocks y z)).card =
      (Finset.univ.filter (fun z ↦ Collinear blocks y z)).card := by
    have hd : Disjoint
        (Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks y z))
        (Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ Collinear blocks y z)) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h2.1 h1.1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hC_eq : Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks y z) =
      Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, collinear_comm]
  rw [hC_eq, card_common_collinear_of_not_collinear (blocks := blocks) (s := s) (t := t) hxy,
    hcol_y] at hsplit_y
  dsimp only [V] at hsplit
  omega

private lemma sum_common_collinear_deg_eq [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] {x y : P} (hxy : ¬ Collinear blocks x y) :
    let C : Finset P := Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y)
    let V : Finset P :=
      Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ ¬ Collinear blocks y z)
    ∑ z ∈ V, (C.filter (fun c ↦ Collinear blocks c z)).card = (t + 1) * s * (t - 1) := by
  classical
  intro C V
  have hC_card : C.card = t + 1 :=
    card_common_collinear_of_not_collinear (blocks := blocks) (s := s) (t := t) hxy
  have hswap : ∑ z ∈ V, (C.filter (fun c ↦ Collinear blocks c z)).card =
      ∑ c ∈ C, (V.filter (fun z ↦ Collinear blocks c z)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper_c : ∀ c ∈ C, (V.filter (fun z ↦ Collinear blocks c z)).card = s * (t - 1) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨lx, hxlx, hclx⟩ := hc.2.1
    obtain ⟨ly, hcly, hyly⟩ := hc.2.2
    have hne_l : lx ≠ ly := fun h ↦ hxy ⟨lx, hxlx, h ▸ hyly⟩
    have hsub_eq : V.filter (fun z ↦ Collinear blocks c z) =
        (((pointPencil blocks c).erase lx).erase ly).biUnion (fun l ↦ (blocks l).erase c) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, mem_pointPencil, V]
      constructor
      · rintro ⟨⟨hnxz, hnyz⟩, l, hcl, hzl⟩
        exact ⟨l, ⟨fun h ↦ hnyz ⟨ly, hyly, h ▸ hzl⟩, fun h ↦ hnxz ⟨lx, hxlx, h ▸ hzl⟩, hcl⟩,
          fun h ↦ hnxz (h ▸ hc.2.1), hzl⟩
      · rintro ⟨l, ⟨hne_ly, hne_lx, hcl⟩, hzc, hzl⟩
        refine ⟨⟨fun hcol_xz ↦ ?_, fun hcol_yz ↦ ?_⟩, l, hcl, hzl⟩
        · have hxl := mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
            hzc hzl hcl hcol_xz hc.2.1
          have hcx : c ≠ x := fun h ↦ hxy (h ▸ hc.2.2)
          exact hne_lx (line_eq_of_mem (blocks := blocks) (s := s) (t := t)
            hcx hcl hxl hclx hxlx)
        · have hyl := mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
            hzc hzl hcl hcol_yz hc.2.2.symm
          have hcy : c ≠ y := fun h ↦ hxy (h ▸ hc.2.1)
          exact hne_ly (line_eq_of_mem (blocks := blocks) (s := s) (t := t)
            hcy hcl hyl hcly hyly)
    have hdisj : Set.PairwiseDisjoint
        ((((pointPencil blocks c).erase lx).erase ly : Finset L) : Set L)
        (fun l ↦ (blocks l).erase c) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, mem_pointPencil] at hl₁ hl₂
      rw [Finset.mem_erase] at hz₁ hz₂
      exact hne (line_eq_of_mem (blocks := blocks) (s := s) (t := t)
        hz₁.1 hz₁.2 hl₁.2.2 hz₂.2 hl₂.2.2)
    rw [hsub_eq, Finset.card_biUnion hdisj,
      Finset.sum_const_nat (m := s) fun l hl ↦ by
        rw [Finset.mem_erase, Finset.mem_erase, mem_pointPencil] at hl
        rw [Finset.card_erase_of_mem hl.2.2, hQ.card_lines l, Nat.add_sub_cancel],
      Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hne_l.symm, (mem_pointPencil blocks).mpr hcly⟩),
      Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hclx),
      hQ.card_pointPencil c]
    have : t + 1 - 1 - 1 = t - 1 := by omega
    rw [this, mul_comm]
  rw [Finset.sum_congr rfl hper_c, Finset.sum_const, smul_eq_mul, hC_card]
  ring

private lemma sum_common_collinear_deg_mul_pred_eq [Fintype P] [DecidableEq P]
    [hQ : IsGeneralizedQuadrangle blocks s t] {x y : P} (hxy : ¬ Collinear blocks x y) :
    let C : Finset P := Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y)
    let V : Finset P :=
      Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ ¬ Collinear blocks y z)
    let d : P → ℕ := fun z ↦ (C.filter (fun c ↦ Collinear blocks c z)).card
    ∑ z ∈ V, d z * (d z - 1) = (t + 1) * t * (t - 1) := by
  intro C V d
  have hC_card : C.card = t + 1 :=
    card_common_collinear_of_not_collinear (blocks := blocks) (s := s) (t := t) hxy
  have hC_indep : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ¬ Collinear blocks c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne hcol
    rw [Finset.mem_filter] at hc₁ hc₂
    obtain ⟨l, hl₁, hl₂⟩ := hcol
    exact hxy ⟨l,
      mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
        hne hl₁ hl₂ hc₁.2.1 hc₂.2.1,
      mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
        hne hl₁ hl₂ hc₁.2.2.symm hc₂.2.2.symm⟩
  have hpair_lhs : ∑ z ∈ V, d z * (d z - 1) =
      ∑ z ∈ V, ∑ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁,
        if Collinear blocks c₁ z ∧ Collinear blocks c₂ z then 1 else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    let S : Finset P := C.filter (fun c ↦ Collinear blocks c z)
    have hcard_S : d z * (d z - 1) = ∑ c₁ ∈ S, (S.erase c₁).card := by
      have hsum_er : ∑ c₁ ∈ S, (S.erase c₁).card = S.card * (S.card - 1) := by
        rw [Finset.sum_congr rfl (fun c₁ hc₁ ↦ Finset.card_erase_of_mem hc₁),
          Finset.sum_const, smul_eq_mul]
      exact hsum_er.symm
    rw [hcard_S, show S = C.filter (fun c ↦ Collinear blocks c z) from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    split_ifs with h1
    · simp only [h1, true_and]
      rw [← Finset.card_filter]
      congr 1; ext c₂; simp [Finset.mem_erase, Finset.mem_filter, and_assoc, and_comm]
    · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hpair_lhs]
  have hswap1 : ∑ z ∈ V, ∑ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁,
        (if Collinear blocks c₁ z ∧ Collinear blocks c₂ z then 1 else 0) =
      ∑ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁,
        (V.filter (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks c₂ z)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c₂ _ ↦ (Finset.card_filter _ _).symm
  rw [hswap1]
  have hper_pair : ∀ c₁ ∈ C, ∀ c₂ ∈ C.erase c₁,
      (V.filter (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks c₂ z)).card = t - 1 := by
    intro c₁ hc₁ c₂ hc₂
    have hne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
    have hc₂' : c₂ ∈ C := (Finset.mem_erase.mp hc₂).2
    have hnc : ¬ Collinear blocks c₁ c₂ := hC_indep c₁ hc₁ c₂ hc₂' hne.symm
    have htotal := card_common_collinear_of_not_collinear (blocks := blocks) (s := s) (t := t) hnc
    have hself : ∀ w : P, Collinear blocks w w := fun w ↦ by
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [hQ.card_pointPencil w]; omega)
      exact ⟨l, (mem_pointPencil blocks).mp hl, (mem_pointPencil blocks).mp hl⟩
    have hxy_ne : x ≠ y := fun h ↦ hxy (h ▸ hself x)
    have hmem_x : x ∈ Finset.univ.filter
        (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks z c₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hc₁).2.1.symm,
        (Finset.mem_filter.mp hc₂').2.1⟩
    have hmem_y : y ∈ Finset.univ.filter
        (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks z c₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hc₁).2.2,
        (Finset.mem_filter.mp hc₂').2.2.symm⟩
    have hsub : V.filter (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks c₂ z) =
        ((Finset.univ.filter
          (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks z c₂)).erase x).erase y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, V]
      constructor
      · rintro ⟨⟨hnxz, hnyz⟩, h1, h2⟩
        exact ⟨fun h ↦ hnyz (h ▸ hself y), fun h ↦ hnxz (h ▸ hself x), h1, h2.symm⟩
      · rintro ⟨hzy, hzx, h1, h2⟩
        refine ⟨⟨?_, ?_⟩, h1, h2.symm⟩
        · rintro ⟨lx, hxlx, hzlx⟩
          exact hnc ⟨lx,
            mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
              hzx.symm hxlx hzlx (Finset.mem_filter.mp hc₁).2.1.symm h1,
            mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
              hzx.symm hxlx hzlx (Finset.mem_filter.mp hc₂').2.1.symm h2.symm⟩
        · rintro ⟨ly, hyly, hzly⟩
          exact hnc ⟨ly,
            mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
              hzy.symm hyly hzly (Finset.mem_filter.mp hc₁).2.2 h1,
            mem_line_of_collinear_of_collinear (blocks := blocks) (s := s) (t := t)
              hzy.symm hyly hzly (Finset.mem_filter.mp hc₂').2.2 h2.symm⟩
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy_ne.symm, hmem_y⟩),
      Finset.card_erase_of_mem hmem_x, htotal]
    omega
  have hsum_inner : ∀ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁,
      (V.filter (fun z ↦ Collinear blocks c₁ z ∧ Collinear blocks c₂ z)).card = t * (t - 1) := by
    intro c₁ hc₁
    rw [Finset.sum_congr rfl (hper_pair c₁ hc₁), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hc₁, hC_card, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hsum_inner, Finset.sum_const, smul_eq_mul, hC_card]
  ring

/-- **Higman's Inequality (left)**: in a generalized quadrangle `GQ(s, t)` with `1 < s`,
`t ≤ s ^ 2`. -/
theorem le_sq_of_one_lt_left [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 1 < s) :
    t ≤ s ^ 2 := by
  by_cases ht : t ≤ 1
  · nlinarith
  push Not at ht
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₀]; omega)
  have hncol_pos : 0 < (Finset.univ.filter (fun β ↦ ¬ Collinear blocks x β)).card := by
    rw [card_not_collinear_eq (blocks := blocks) (s := s) (t := t) x]
    exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hncol_pos
  have hxy : ¬ Collinear blocks x y := (Finset.mem_filter.mp hy_mem).2
  let C : Finset P := Finset.univ.filter (fun z ↦ Collinear blocks x z ∧ Collinear blocks z y)
  let V : Finset P := Finset.univ.filter (fun z ↦ ¬ Collinear blocks x z ∧ ¬ Collinear blocks y z)
  let d : P → ℕ := fun z ↦ (C.filter (fun c ↦ Collinear blocks c z)).card
  have hV_card : V.card + s * t + s = s ^ 2 * t + t :=
    card_not_collinear_both_eq (blocks := blocks) (s := s) (t := t) hxy
  have hsum1 : ∑ z ∈ V, d z = (t + 1) * s * (t - 1) :=
    sum_common_collinear_deg_eq (blocks := blocks) (s := s) (t := t) hxy
  have hsum2 : ∑ z ∈ V, d z * (d z - 1) = (t + 1) * t * (t - 1) :=
    sum_common_collinear_deg_mul_pred_eq (blocks := blocks) (s := s) (t := t) hxy
  have hsum_sq : ∑ z ∈ V, d z ^ 2 = (t + 1) * (t - 1) * (s + t) := by
    have hsq_decomp : ∀ z ∈ V, d z ^ 2 = d z * (d z - 1) + d z := fun z _ ↦ by
      rcases Nat.eq_zero_or_pos (d z) with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    rw [Finset.sum_congr rfl hsq_decomp, Finset.sum_add_distrib, hsum2, hsum1]
    ring
  have hcs : (∑ z ∈ V, d z) ^ 2 ≤ V.card * ∑ z ∈ V, d z ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsum1, hsum_sq] at hcs
  have hV_int : (V.card : ℤ) = (s : ℤ) ^ 2 * t - s * t - s + t := by
    have hVc := congrArg (Nat.cast : ℕ → ℤ) hV_card
    push_cast at hVc; linarith
  have hcs_int : (((t + 1) * s * (t - 1) : ℕ) : ℤ) ^ 2 ≤
      (V.card : ℤ) * (((t + 1) * (t - 1) * (s + t) : ℕ) : ℤ) := by exact_mod_cast hcs
  have ht1 : 1 ≤ t := by omega
  have hfact : 0 ≤ ((s : ℤ) - 1) * t * (t + 1) * (t - 1) * ((s : ℤ) ^ 2 - t) := by
    rw [hV_int] at hcs_int
    push_cast [Nat.cast_sub ht1] at hcs_int
    linarith
  have hs_pos : (0 : ℤ) < (s : ℤ) - 1 := by omega
  have ht_pos : (0 : ℤ) < (t : ℤ) - 1 := by omega
  have hpos_pref : 0 < ((s : ℤ) - 1) * t * (t + 1) * (t - 1) := by positivity
  have hnonneg : (0 : ℤ) ≤ (s : ℤ) ^ 2 - t := nonneg_of_mul_nonneg_right hfact hpos_pref
  exact_mod_cast (by linarith : (t : ℤ) ≤ (s : ℤ) ^ 2)

/-- **Higman's Inequality (right)**: in a generalized quadrangle `GQ(s, t)` with `1 < t`,
`s ≤ t ^ 2`. -/
theorem le_sq_of_one_lt_right [IsGeneralizedQuadrangle blocks s t] (ht : 1 < t) :
    s ≤ t ^ 2 := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  have := dual (blocks := blocks) (s := s) (t := t)
  exact le_sq_of_one_lt_left (blocks := pointPencil blocks) (s := t) (t := s) ht

end HigmanInequality

end IsGeneralizedQuadrangle

/-! ### Sharpness Witness: Complete Bipartite `GQ(1, 2)` (`K_{3, 3}`) -/

namespace BlockIncidence

/-- Complete bipartite line family `K_{3, 3}` on `Bool × Fin 3`, indexed by `Fin 3 × Fin 3`:
each line `(i, j)` joins `(false, i)` and `(true, j)`, realizing `GQ(1, 2)`. -/
@[expose]
def completeBipartiteThreeGQLines (l : Fin 3 × Fin 3) : Finset (Bool × Fin 3) :=
  {(false, l.1), (true, l.2)}

/-- Definitional unfolding of `BlockIncidence.completeBipartiteThreeGQLines`. -/
lemma completeBipartiteThreeGQLines_def :
    completeBipartiteThreeGQLines = fun l : Fin 3 × Fin 3 ↦ {(false, l.1), (true, l.2)} := rfl

/-- Membership characterization for `BlockIncidence.completeBipartiteThreeGQLines`. -/
@[simp, grind =]
lemma mem_completeBipartiteThreeGQLines (l : Fin 3 × Fin 3) (x : Bool × Fin 3) :
    x ∈ completeBipartiteThreeGQLines l ↔ x = (false, l.1) ∨ x = (true, l.2) := by
  simp [completeBipartiteThreeGQLines_def]

/-- `BlockIncidence.completeBipartiteThreeGQLines` realizes a generalized quadrangle `GQ(1, 2)`. -/
instance instIsGeneralizedQuadrangleCompleteBipartiteThree :
    IsGeneralizedQuadrangle completeBipartiteThreeGQLines 1 2 where
  lines_nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  card_lines l := by rw [completeBipartiteThreeGQLines_def, Finset.card_pair (by simp)]
  card_pointPencil x := by rw [card_pointPencil_eq_sum_ite]; revert x; decide
  inter_lines_subsingleton := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne x hx y hy
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_completeBipartiteThreeGQLines] at hx hy
    rcases hx with ⟨rfl | rfl, h1 | h1⟩ <;> rcases hy with ⟨h2 | h2, h3 | h3⟩ <;> simp_all
  existsUnique_collinear_on_line := by
    rintro ⟨b, k⟩ ⟨i, j⟩ hnot
    cases b
    · refine ⟨(true, j), ⟨by simp, ⟨(k, j), by simp, by simp⟩⟩, ?_⟩
      rintro y ⟨hyl, ⟨i', j'⟩, h1, h2⟩
      simp only [mem_completeBipartiteThreeGQLines] at hnot hyl h1 h2
      rcases h1 with h1 | h1
      · cases Prod.mk.inj h1
        rcases hyl with rfl | rfl
        · exfalso; exact hnot (Or.inl (by simp_all))
        · rfl
      · cases h1
    · refine ⟨(false, i), ⟨by simp, ⟨(i, k), by simp, by simp⟩⟩, ?_⟩
      rintro y ⟨hyl, ⟨i', j'⟩, h1, h2⟩
      simp only [mem_completeBipartiteThreeGQLines] at hnot hyl h1 h2
      rcases h1 with h1 | h1
      · cases h1
      · cases Prod.mk.inj h1
        rcases hyl with rfl | rfl
        · rfl
        · exfalso; exact hnot (Or.inr (by simp_all))

/-- Sharpness witness for Higman's inequality `IsGeneralizedQuadrangle.le_sq_of_one_lt_left`:
`completeBipartiteThreeGQLines` is a `GQ(1, 2)` on the nontrivial carrier `Bool × Fin 3` with
`¬ (2 ≤ 1 ^ 2)`. -/
theorem not_le_sq_completeBipartiteThree :
    IsGeneralizedQuadrangle completeBipartiteThreeGQLines 1 2 ∧ ¬ (2 ≤ 1 ^ 2) :=
  ⟨inferInstance, by decide⟩

end BlockIncidence

/-! ### Part 3: Point–Line Cardinality Exponent Inequalities -/

namespace IsGeneralizedQuadrangle

section ParameterInequalities

private lemma mul_succ_pow_four_lt_pow_five {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ t ^ 2) :
    ((s + 1) * (s * t + 1)) ^ 4 < ((t + 1) * (s * t + 1)) ^ 5 := by
  suffices h : (s + 1) ^ 4 < (s * t + 1) * (t + 1) ^ 5 by
    have hpos : 0 < (s * t + 1) ^ 4 := pow_pos (by omega) 4
    calc ((s + 1) * (s * t + 1)) ^ 4
        = (s + 1) ^ 4 * (s * t + 1) ^ 4 := by ring
      _ < ((s * t + 1) * (t + 1) ^ 5) * (s * t + 1) ^ 4 := Nat.mul_lt_mul_of_pos_right h hpos
      _ = ((t + 1) * (s * t + 1)) ^ 5 := by ring
  have hreal : ((s + 1 : ℕ) : ℝ) ^ 4 < ((s * t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ 5 := by
    set u : ℝ := Real.sqrt (s : ℝ)
    have hu_sq : u ^ 2 = (s : ℝ) := Real.sq_sqrt (by positivity)
    have hu_ge : 1 ≤ u := by
      simpa [u] using Real.sqrt_le_sqrt (by exact_mod_cast hs : (1 : ℝ) ≤ s)
    have hu_le_t : u ≤ (t : ℝ) :=
      le_of_sq_le_sq (by rw [hu_sq]; exact_mod_cast hst) (by positivity)
    have hpoly : (u ^ 2 + 1) ^ 4 < (u ^ 3 + 1) * (u + 1) ^ 5 := by
      have hdiff : (u ^ 3 + 1) * (u + 1) ^ 5 - (u ^ 2 + 1) ^ 4 =
          5 * u ^ 7 + 6 * u ^ 6 + 11 * u ^ 5 + 4 * u ^ 4 + 11 * u ^ 3 + 6 * u ^ 2 + 5 * u := by
        ring
      have hpos : 0 < 5 * u ^ 7 + 6 * u ^ 6 + 11 * u ^ 5 + 4 * u ^ 4 + 11 * u ^ 3 + 6 * u ^ 2 +
          5 * u := by positivity
      linarith
    have h1 : u ^ 3 + 1 ≤ (s : ℝ) * (t : ℝ) + 1 := by
      have : u ^ 3 = (s : ℝ) * u := by rw [← hu_sq]; ring
      nlinarith
    have h2 : (u + 1) ^ 5 ≤ ((t : ℝ) + 1) ^ 5 := by gcongr
    have hlt := lt_of_lt_of_le hpoly (mul_le_mul h1 h2 (by positivity) (by positivity))
    rw [hu_sq] at hlt
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hlt
  exact_mod_cast hreal

/-- Point–line exponent inequality on `GQ(s, t)` with `1 < t`:
`(Nat.card P) ^ 4 < (Nat.card L) ^ 5`. -/
theorem card_points_pow_four_lt_card_lines_pow_five {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 < t) :
    (Nat.card P) ^ 4 < (Nat.card L) ^ 5 := by
  rw [natCard_points_eq (blocks := blocks) (s := s) (t := t),
    natCard_lines_eq (blocks := blocks) (s := s) (t := t)]
  exact mul_succ_pow_four_lt_pow_five hs (by omega)
    (le_sq_of_one_lt_right (blocks := blocks) (s := s) (t := t) ht)

/-- Dual line–point exponent inequality on `GQ(s, t)` with `1 < s`:
`(Nat.card L) ^ 4 < (Nat.card P) ^ 5`. -/
theorem card_lines_pow_four_lt_card_points_pow_five {P L : Type*} [Fintype L]
    {blocks : L → Finset P} {s t : ℕ} [IsGeneralizedQuadrangle blocks s t]
    (hs : 1 < s) (ht : 1 ≤ t) :
    (Nat.card L) ^ 4 < (Nat.card P) ^ 5 := by
  rw [natCard_points_eq (blocks := blocks) (s := s) (t := t),
    natCard_lines_eq (blocks := blocks) (s := s) (t := t), mul_comm s t]
  exact mul_succ_pow_four_lt_pow_five ht (by omega)
    (le_sq_of_one_lt_left (blocks := blocks) (s := s) (t := t) hs)

end ParameterInequalities

end IsGeneralizedQuadrangle

/-! ### Part 4: Modified Divisibility Conditions -/

namespace Int

/-- **Modified Divisibility Condition I (integer form)**: if `s + t ∣ A * s * t`, then
`s + t ∣ A * (Int.gcd s t : ℤ) ^ 2` and `s + t ∣ A * (s - t) ^ 2`. -/
theorem add_dvd_mul_gcd_sq_and_sub_sq {A s t : ℤ} (h : s + t ∣ A * s * t) :
    (s + t ∣ A * (Int.gcd s t : ℤ) ^ 2) ∧ (s + t ∣ A * (s - t) ^ 2) := by
  have hAs2 : s + t ∣ A * s ^ 2 := by
    have h1 : s + t ∣ A * s * (s + t) - A * s * t := dvd_sub ⟨A * s, by ring⟩ h
    rwa [show A * s * (s + t) - A * s * t = A * s ^ 2 by ring] at h1
  have hAt2 : s + t ∣ A * t ^ 2 := by
    have h1 : s + t ∣ A * t * (s + t) - A * s * t := dvd_sub ⟨A * t, by ring⟩ h
    rwa [show A * t * (s + t) - A * s * t = A * t ^ 2 by ring] at h1
  refine ⟨?_, ?_⟩
  · have hbez : (Int.gcd s t : ℤ) = s * Int.gcdA s t + t * Int.gcdB s t :=
      Int.gcd_eq_gcd_ab s t
    have hsq : A * (Int.gcd s t : ℤ) ^ 2 =
        (A * s ^ 2) * (Int.gcdA s t) ^ 2 + 2 * (A * s * t) * (Int.gcdA s t * Int.gcdB s t) +
          (A * t ^ 2) * (Int.gcdB s t) ^ 2 := by rw [hbez]; ring
    rw [hsq]
    exact dvd_add (dvd_add (hAs2.mul_right _) ((h.mul_left 2).mul_right _)) (hAt2.mul_right _)
  · rw [show A * (s - t) ^ 2 = A * s ^ 2 - 2 * (A * s * t) + A * t ^ 2 by ring]
    exact dvd_add (dvd_sub hAs2 (h.mul_left 2)) hAt2

/-- **Modified Divisibility Condition I (factor-of-4 sharpening)**: if `s + t ∣ (4 * a) * s * t`,
then `s + t ∣ a * (s - t) ^ 2`. -/
theorem add_dvd_mul_sub_sq_of_four_mul {a s t : ℤ} (h : s + t ∣ (4 * a) * s * t) :
    s + t ∣ a * (s - t) ^ 2 := by
  have h1 : s + t ∣ a * (s + t) ^ 2 - (4 * a) * s * t := dvd_sub ⟨a * (s + t), by ring⟩ h
  rwa [show a * (s + t) ^ 2 - (4 * a) * s * t = a * (s - t) ^ 2 by ring] at h1

end Int

namespace Nat

/-- **Modified Divisibility Condition I (`ℕ` form)**: if `s + t ∣ A * s * t`, then
`s + t ∣ A * (Nat.gcd s t) ^ 2`. -/
theorem add_dvd_mul_gcd_sq {A s t : ℕ} (h : s + t ∣ A * s * t) :
    s + t ∣ A * (Nat.gcd s t) ^ 2 := by
  have hint : (s : ℤ) + t ∣ (A : ℤ) * s * t := by exact_mod_cast h
  have hres := (Int.add_dvd_mul_gcd_sq_and_sub_sq hint).1
  rw [Int.gcd_natCast_natCast] at hres
  exact_mod_cast hres

end Nat

namespace IsGeneralizedQuadrangle

/-- **Modified Divisibility Condition II**: if `s + t ∣ s * t * (s + 1) * (t + 1)`,
`k = Nat.gcd (s + 1) (t + 1)` satisfies `k % 4 = 2`, and `s + 1 = k * x`, `t + 1 = k * y`, then
`s + t ∣ 4 * x * y * (Nat.gcd s t) ^ 2`. -/
theorem add_dvd_four_mul_gcd_sq {s t k x y : ℕ}
    (hdvd : s + t ∣ s * t * (s + 1) * (t + 1))
    (hk : k = Nat.gcd (s + 1) (t + 1)) (hkmod : k % 4 = 2)
    (hx : s + 1 = k * x) (hy : t + 1 = k * y) :
    s + t ∣ 4 * x * y * (Nat.gcd s t) ^ 2 := by
  have hk_eq : k = 2 * (k / 2) := by omega
  set l : ℕ := k / 2
  have hl_odd : Odd l := ⟨k / 4, by omega⟩
  have hcop : Nat.Coprime (s + t) l := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hp_st : p ∣ s + t := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp_l : p ∣ l := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_k : p ∣ k := hp_l.trans ⟨2, by omega⟩
    have hp_2 : p ∣ 2 := by
      have hsum : p ∣ (s + 1) + (t + 1) :=
        dvd_add (hp_k.trans (hk ▸ Nat.gcd_dvd_left _ _)) (hp_k.trans (hk ▸ Nat.gcd_dvd_right _ _))
      rw [show (s + 1) + (t + 1) = (s + t) + 2 by omega] at hsum
      exact (Nat.dvd_add_right hp_st).mp hsum
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_2
    exact Nat.not_even_iff_odd.mpr hl_odd (even_iff_two_dvd.mpr (hp2 ▸ hp_l))
  have hdvd_4 : s + t ∣ (4 * x * y) * s * t := by
    refine (hcop.pow_right 2).dvd_of_dvd_mul_right ?_
    rwa [← show s * t * (s + 1) * (t + 1) = ((4 * x * y) * s * t) * l ^ 2 by
      rw [hx, hy, hk_eq]; ring]
  exact Nat.add_dvd_mul_gcd_sq hdvd_4

end IsGeneralizedQuadrangle

/-! ### Part 5: Non-2-Transitivity & Fixed Subquadrangles -/

namespace BlockIncidence

section FixedBlocks

variable {P L : Type*}

/-- Fixed incidence structure induced by `g : Aut blocks`: each fixed line restricts to its
fixed points. -/
@[expose]
noncomputable def fixedBlocks (blocks : L → Finset P) (g : Aut blocks)
    (l : {l : L // Aut.blockEquiv g l = l}) : Finset {x : P // g.pointEquiv x = x} :=
  by classical exact (blocks l.val).subtype (fun x ↦ g.pointEquiv x = x)

/-- Definitional unfolding of `BlockIncidence.fixedBlocks`. -/
lemma fixedBlocks_def (blocks : L → Finset P) (g : Aut blocks)
    (l : {l : L // Aut.blockEquiv g l = l}) :
    fixedBlocks blocks g l =
      @Finset.subtype P (fun x ↦ g.pointEquiv x = x) (fun _ ↦ Classical.propDecidable _)
        (blocks l.val) := rfl

/-- Membership characterization for `BlockIncidence.fixedBlocks`. -/
@[simp, grind =]
lemma mem_fixedBlocks (blocks : L → Finset P) (g : Aut blocks)
    (l : {l : L // Aut.blockEquiv g l = l}) (x : {x : P // g.pointEquiv x = x}) :
    x ∈ fixedBlocks blocks g l ↔ x.val ∈ blocks l.val := by
  classical simp [fixedBlocks_def]

/-- Restriction of any automorphism `h : Aut blocks` commuting with `g` to an automorphism of
`BlockIncidence.fixedBlocks blocks g`. -/
@[expose]
noncomputable def Aut.centralizerToFixedAut (blocks : L → Finset P) (g : Aut blocks) :
    Subgroup.centralizer ({g} : Set (Aut blocks)) →* Aut (fixedBlocks blocks g) where
  toFun h :=
    have hcomm : g * h.val = h.val * g := h.property g rfl
    have hcomm_inv : g * h.val⁻¹ = h.val⁻¹ * g := by
      calc g * h.val⁻¹ = h.val⁻¹ * (h.val * g) * h.val⁻¹ := by group
        _ = h.val⁻¹ * (g * h.val) * h.val⁻¹ := by rw [← hcomm]
        _ = h.val⁻¹ * g := by group
    have hpt : ∀ x : P, g.pointEquiv x = x →
        g.pointEquiv (h.val.pointEquiv x) = h.val.pointEquiv x := fun x hx ↦ by
      have heq := Equiv.congr_fun (congrArg (autToPointPerm blocks) hcomm) x
      simpa [Equiv.Perm.mul_apply, hx] using heq
    have hpt_inv : ∀ x : P, g.pointEquiv x = x →
        g.pointEquiv (h.val.pointEquiv.symm x) = h.val.pointEquiv.symm x := fun x hx ↦ by
      have heq := Equiv.congr_fun (congrArg (autToPointPerm blocks) hcomm_inv) x
      simpa [Configuration.Collineation.inv_pointEquiv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        hx] using heq
    have hblk : ∀ l : L, Aut.blockEquiv g l = l →
        Aut.blockEquiv g (Aut.blockEquiv h.val l) = Aut.blockEquiv h.val l := fun l hl ↦ by
      have heq := Equiv.congr_fun (congrArg Aut.blockEquiv hcomm) l
      simpa [Aut.mul_blockEquiv, Equiv.Perm.mul_apply, hl] using heq
    have hblk_inv : ∀ l : L, Aut.blockEquiv g l = l →
        Aut.blockEquiv g ((Aut.blockEquiv h.val).symm l) = (Aut.blockEquiv h.val).symm l :=
      fun l hl ↦ by
        have heq := Equiv.congr_fun (congrArg Aut.blockEquiv hcomm_inv) l
        simpa [Aut.mul_blockEquiv, Aut.inv_blockEquiv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          hl] using heq
    Aut.mkOfEquivs
      ⟨fun x ↦ ⟨h.val.pointEquiv x.val, hpt x.val x.property⟩,
       fun x ↦ ⟨h.val.pointEquiv.symm x.val, hpt_inv x.val x.property⟩,
       fun x ↦ Subtype.ext (h.val.pointEquiv.symm_apply_apply x.val),
       fun x ↦ Subtype.ext (h.val.pointEquiv.apply_symm_apply x.val)⟩
      ⟨fun l ↦ ⟨Aut.blockEquiv h.val l.val, hblk l.val l.property⟩,
       fun l ↦ ⟨(Aut.blockEquiv h.val).symm l.val, hblk_inv l.val l.property⟩,
       fun l ↦ Subtype.ext ((Aut.blockEquiv h.val).symm_apply_apply l.val),
       fun l ↦ Subtype.ext ((Aut.blockEquiv h.val).apply_symm_apply l.val)⟩
      fun x l ↦ by
        simp only [mem_fixedBlocks, Equiv.coe_fn_mk]
        exact Aut.mem_blocks_iff h.val x.val l.val
  map_one' := by
    apply Configuration.Collineation.ext
    · ext x; rfl
    · ext ⟨l⟩; simp [Aut.mkOfEquivs_def, Iso.mkOfEquivs_def]
  map_mul' h₁ h₂ := by
    apply Configuration.Collineation.ext
    · ext x; rfl
    · ext ⟨l⟩; simp [Aut.mkOfEquivs_def, Iso.mkOfEquivs_def]

/-- Characterization of `BlockIncidence.Aut.centralizerToFixedAut` via its point and block
permutations on fixed elements. -/
lemma Aut.centralizerToFixedAut_def (blocks : L → Finset P) (g : Aut blocks)
    (h : Subgroup.centralizer ({g} : Set (Aut blocks))) :
    (∀ x, ((Aut.centralizerToFixedAut blocks g h).pointEquiv x : P) = h.val.pointEquiv x.val) ∧
      ∀ l, (Aut.blockEquiv (Aut.centralizerToFixedAut blocks g h) l : L) =
        Aut.blockEquiv h.val l.val :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Point permutation evaluation of `BlockIncidence.Aut.centralizerToFixedAut`. -/
@[simp, grind =]
lemma Aut.centralizerToFixedAut_pointEquiv (blocks : L → Finset P) (g : Aut blocks)
    (h : Subgroup.centralizer ({g} : Set (Aut blocks))) (x : {x : P // g.pointEquiv x = x}) :
    ((Aut.centralizerToFixedAut blocks g h).pointEquiv x : P) = h.val.pointEquiv x.val := rfl

/-- Block permutation evaluation of `BlockIncidence.Aut.centralizerToFixedAut`. -/
@[simp, grind =]
lemma Aut.centralizerToFixedAut_blockEquiv (blocks : L → Finset P) (g : Aut blocks)
    (h : Subgroup.centralizer ({g} : Set (Aut blocks)))
    (l : {l : L // Aut.blockEquiv g l = l}) :
    ((Aut.blockEquiv (Aut.centralizerToFixedAut blocks g h) l) : L) =
        Aut.blockEquiv h.val l.val := rfl

/-- Every automorphism of `blocks` preserves and reflects `BlockIncidence.Collinear`. -/
lemma Aut.collinear_pointEquiv_iff {blocks : L → Finset P} (g : Aut blocks) (x y : P) :
    Collinear blocks (g.pointEquiv x) (g.pointEquiv y) ↔ Collinear blocks x y := by
  constructor
  · rintro ⟨l, hx, hy⟩
    refine ⟨(Aut.blockEquiv g).symm l, ?_, ?_⟩
    · have h1 := (Aut.mem_blocks_iff g x ((Aut.blockEquiv g).symm l)).mp
      rw [Equiv.apply_symm_apply] at h1; exact h1 hx
    · have h2 := (Aut.mem_blocks_iff g y ((Aut.blockEquiv g).symm l)).mp
      rw [Equiv.apply_symm_apply] at h2; exact h2 hy
  · rintro ⟨l, hx, hy⟩
    exact ⟨Aut.blockEquiv g l, (Aut.mem_blocks_iff g x l).mpr hx,
      (Aut.mem_blocks_iff g y l).mpr hy⟩

end FixedBlocks

end BlockIncidence

namespace IsGeneralizedQuadrangle
open BlockIncidence

section AutomorphismsAndFixedSubquadrangle

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

/-- In a `GQ(s, t)` with `1 ≤ s` and `1 ≤ t`, there exist distinct collinear points and distinct
non-collinear points, so no automorphism in `Aut blocks` can map all ordered pairs of distinct
points transitively. -/
theorem not_exists_map_collinear_to_not [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (a b c d : P), a ≠ b ∧ c ≠ d ∧
      ∀ g : Aut blocks, ¬ (g.pointEquiv a = c ∧ g.pointEquiv b = d) := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hQ.card_lines l₀]; omega)
  have hcol_ab : Collinear blocks a b := ⟨l₀, ha, hb⟩
  have hnc_pos : 0 < (Finset.univ.filter (fun β ↦ ¬ Collinear blocks a β)).card := by
    rw [card_not_collinear_eq (blocks := blocks) (s := s) (t := t) a]
    exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hnc_pos
  have hncol_ad : ¬ Collinear blocks a d := (Finset.mem_filter.mp hd).2
  refine ⟨a, b, a, d, hab, fun h ↦ hncol_ad ⟨l₀, ha, h ▸ ha⟩, fun g ⟨hga, hgb⟩ ↦ ?_⟩
  rw [← hga, ← hgb, Aut.collinear_pointEquiv_iff] at hncol_ad
  exact hncol_ad hcol_ab

/-- **Non-2-Transitivity**: no group acting on a generalized quadrangle `GQ(s, t)` (`1 ≤ s`,
`1 ≤ t`) via `φ : G →* Aut blocks` can act $2$-transitively on `P`. -/
theorem not_isTwoTransitive {G : Type*} [Group G] [MulAction G P]
    [IsGeneralizedQuadrangle blocks s t] (hs : 1 ≤ s) (ht : 1 ≤ t)
    (φ : G →* Aut blocks) (hact : ∀ (g : G) (x : P), g • x = (φ g).pointEquiv x) :
    ¬ MulAction.IsMultiplyPretransitive G P 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro h2
  obtain ⟨a, b, c, d, hab, hcd, hno⟩ :=
    not_exists_map_collinear_to_not (blocks := blocks) (s := s) (t := t) hs ht
  obtain ⟨g, hga, hgb⟩ := h2 hab hcd
  rw [hact] at hga hgb
  exact hno (φ g) ⟨hga, hgb⟩

private lemma existsUnique_collinear_on_fixedBlocks [hQ : IsGeneralizedQuadrangle blocks s t]
    (g : Aut blocks) (x : {x : P // g.pointEquiv x = x}) (l : {l : L // Aut.blockEquiv g l = l})
    (hxl : x ∉ fixedBlocks blocks g l) :
    ∃! y : {x : P // g.pointEquiv x = x},
      y ∈ fixedBlocks blocks g l ∧ Collinear (fixedBlocks blocks g) x y := by
  have hx_not : x.val ∉ blocks l.val := by simpa [mem_fixedBlocks] using hxl
  obtain ⟨y, ⟨hyl, m, hxm, hym⟩, huniq⟩ := hQ.existsUnique_collinear_on_line x.val l.val hx_not
  have hgy_l : g.pointEquiv y ∈ blocks l.val := by
    have := (Aut.mem_blocks_iff g y l.val).mpr hyl
    rwa [l.property] at this
  have hgy_col : Collinear blocks x.val (g.pointEquiv y) := by
    rw [← x.property, Aut.collinear_pointEquiv_iff]; exact ⟨m, hxm, hym⟩
  have hgy : g.pointEquiv y = y := huniq (g.pointEquiv y) ⟨hgy_l, hgy_col⟩
  have hyx : y ≠ x.val := fun h ↦ hx_not (h ▸ hyl)
  have hgm : Aut.blockEquiv g m = m := by
    have hx_gm : x.val ∈ blocks (Aut.blockEquiv g m) := by
      rw [← x.property]; exact (Aut.mem_blocks_iff g x.val m).mpr hxm
    have hy_gm : y ∈ blocks (Aut.blockEquiv g m) := by
      rw [← hgy]; exact (Aut.mem_blocks_iff g y m).mpr hym
    exact line_eq_of_mem (blocks := blocks) (s := s) (t := t) hyx hy_gm hx_gm hym hxm
  refine ⟨⟨y, hgy⟩, ⟨(mem_fixedBlocks blocks g l ⟨y, hgy⟩).mpr hyl,
    ⟨⟨m, hgm⟩, (mem_fixedBlocks blocks g ⟨m, hgm⟩ x).mpr hxm,
      (mem_fixedBlocks blocks g ⟨m, hgm⟩ ⟨y, hgy⟩).mpr hym⟩⟩, ?_⟩
  rintro ⟨z, hgz⟩ ⟨hzl, ⟨m', hgm'⟩, hxm', hzm'⟩
  rw [mem_fixedBlocks] at hzl hxm' hzm'
  exact Subtype.ext (huniq z ⟨hzl, m', hxm', hzm'⟩)

/-- **Fixed Subquadrangle Theorem**: let `g : Aut blocks` be an automorphism of a `GQ(s, t)` with
at least two fixed points and at least two fixed lines. If the fixed substructure
`fixedBlocks blocks g` admits a group `H` of automorphisms acting transitively on both fixed points
and fixed lines, then `fixedBlocks blocks g` is a generalized quadrangle `GQ(s', t')` for some
positive integers `s'` and `t'`. -/
theorem exists_fixedSubquadrangle [hQ : IsGeneralizedQuadrangle blocks s t] (g : Aut blocks)
    [Fintype {x : P // g.pointEquiv x = x}] [Fintype {l : L // Aut.blockEquiv g l = l}]
    (hP_card : 2 ≤ Fintype.card {x : P // g.pointEquiv x = x})
    (hL_card : 2 ≤ Fintype.card {l : L // Aut.blockEquiv g l = l})
    {H : Type*} [Group H] (ψ : H →* Aut (fixedBlocks blocks g))
    (hP_trans : ∀ x y : {x : P // g.pointEquiv x = x}, ∃ h : H, (ψ h).pointEquiv x = y)
    (hL_trans : ∀ l₁ l₂ : {l : L // Aut.blockEquiv g l = l},
      ∃ h : H, Aut.blockEquiv (ψ h) l₁ = l₂) :
    ∃ s' t' : ℕ, 1 ≤ s' ∧ 1 ≤ t' ∧ IsGeneralizedQuadrangle (fixedBlocks blocks g) s' t' := by
  classical
  have ⟨x₀⟩ : Nonempty {x : P // g.pointEquiv x = x} := Fintype.card_pos_iff.mp (by omega)
  have ⟨l₀⟩ : Nonempty {l : L // Aut.blockEquiv g l = l} := Fintype.card_pos_iff.mp (by omega)
  set k : ℕ := (fixedBlocks blocks g l₀).card
  set r : ℕ := (pointPencil (fixedBlocks blocks g) x₀).card
  have hcard_line : ∀ l : {l : L // Aut.blockEquiv g l = l}, (fixedBlocks blocks g l).card = k := by
    intro l
    obtain ⟨h, rfl⟩ := hL_trans l₀ l
    refine Finset.card_bij (fun x _ ↦ (ψ h).pointEquiv.symm x)
      (fun x hx ↦ (Aut.mem_blocks_symm_iff (ψ h) x l₀).mpr hx)
      (fun _ _ _ _ heq ↦ (ψ h).pointEquiv.symm.injective heq)
      (fun y hy ↦ ⟨(ψ h).pointEquiv y, (Aut.mem_blocks_iff (ψ h) y l₀).mpr hy,
        (ψ h).pointEquiv.symm_apply_apply y⟩)
  have hcard_pencil : ∀ x : {x : P // g.pointEquiv x = x},
      (pointPencil (fixedBlocks blocks g) x).card = r := by
    intro x
    obtain ⟨h, rfl⟩ := hP_trans x₀ x
    refine Finset.card_bij (fun l _ ↦ (Aut.blockEquiv (ψ h)).symm l) ?_
      (fun _ _ _ _ heq ↦ (Aut.blockEquiv (ψ h)).symm.injective heq) ?_
    · intro l hl
      rw [mem_pointPencil] at hl ⊢
      have hmem := (Aut.mem_blocks_iff (ψ h) x₀ ((Aut.blockEquiv (ψ h)).symm l)).mp
      rw [Equiv.apply_symm_apply] at hmem; exact hmem hl
    · intro l hl
      rw [mem_pointPencil] at hl
      exact ⟨Aut.blockEquiv (ψ h) l,
        (mem_pointPencil _).mpr ((Aut.mem_blocks_iff (ψ h) x₀ l).mpr hl),
        (Aut.blockEquiv (ψ h)).symm_apply_apply l⟩
  have hproj := existsUnique_collinear_on_fixedBlocks (blocks := blocks) (s := s) (t := t) g
  have hinter_sub : ∀ ⦃l₁ l₂ : {l : L // Aut.blockEquiv g l = l}⦄, l₁ ≠ l₂ →
      ((fixedBlocks blocks g l₁ : Set {x : P // g.pointEquiv x = x}) ∩
        (fixedBlocks blocks g l₂ : Set {x : P // g.pointEquiv x = x})).Subsingleton := by
    intro l₁ l₂ hne x hx y hy
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_fixedBlocks] at hx hy
    exact Subtype.ext (hQ.inter_lines_subsingleton (fun h ↦ hne (Subtype.ext h)) hx hy)
  have h2_le_k : 2 ≤ k := by
    by_contra hk2; push Not at hk2
    obtain ⟨x₁, x₂, hxne⟩ := Fintype.exists_pair_of_one_lt_card (α := {x : P // g.pointEquiv x = x})
      (by omega)
    have hx_not : ∃ x : {x : P // g.pointEquiv x = x}, x ∉ fixedBlocks blocks g l₀ := by
      by_contra hboth; push Not at hboth
      have hcard_le : ({x₁, x₂} : Finset {x : P // g.pointEquiv x = x}).card ≤
          (fixedBlocks blocks g l₀).card :=
        Finset.card_le_card fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with hz' | hz'
          · exact hz' ▸ hboth x₁
          · exact (Finset.mem_singleton.mp hz') ▸ hboth x₂
      rw [Finset.card_pair hxne] at hcard_le; omega
    obtain ⟨x, hx_not⟩ := hx_not
    obtain ⟨y, ⟨hyl, m, hxm, hym⟩, _⟩ := hproj x l₀ hx_not
    have hxy : x ≠ y := fun h ↦ hx_not (h ▸ hyl)
    have hle : ({x, y} : Finset {x : P // g.pointEquiv x = x}).card ≤
        (fixedBlocks blocks g m).card :=
      Finset.card_le_card fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with hz' | hz'
        · exact hz' ▸ hxm
        · exact (Finset.mem_singleton.mp hz') ▸ hym
    rw [Finset.card_pair hxy, hcard_line m] at hle; omega
  have h2_le_r : 2 ≤ r := by
    by_contra hr2; push Not at hr2
    obtain ⟨l₁, l₂, hlne⟩ :=
      Fintype.exists_pair_of_one_lt_card (α := {l : L // Aut.blockEquiv g l = l}) (by omega)
    have hex_x : ∃ x : {x : P // g.pointEquiv x = x},
        x ∈ fixedBlocks blocks g l₁ ∧ x ∉ fixedBlocks blocks g l₂ := by
      by_contra hall; push Not at hall
      have hinter : (fixedBlocks blocks g l₁ : Set {x : P // g.pointEquiv x = x}) ∩
          (fixedBlocks blocks g l₂ : Set {x : P // g.pointEquiv x = x}) =
          (fixedBlocks blocks g l₁ : Set {x : P // g.pointEquiv x = x}) :=
        Set.inter_eq_left.mpr (Finset.coe_subset.mpr hall)
      have hss := hinter_sub hlne
      rw [hinter] at hss
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hcard_line l₁]; omega)
      exact hab (hss ha hb)
    obtain ⟨x, _, hxl₂⟩ := hex_x
    obtain ⟨y, ⟨hyl₂, m, hxm, hym⟩, _⟩ := hproj x l₂ hxl₂
    have hm_ne_l₂ : m ≠ l₂ := by rintro rfl; exact hxl₂ hxm
    have hcard_y : ({m, l₂} : Finset _).card ≤ (pointPencil (fixedBlocks blocks g) y).card :=
      Finset.card_le_card fun l hl ↦ by
        rw [mem_pointPencil]
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact hym
        · rw [Finset.mem_singleton.mp hl']; exact hyl₂
    rw [Finset.card_pair hm_ne_l₂, hcard_pencil y] at hcard_y; omega
  refine ⟨k - 1, r - 1, by omega, by omega, ?_⟩
  exact
    { lines_nonempty := ⟨l₀, Finset.mem_univ l₀⟩
      card_lines := fun l ↦ by rw [hcard_line l]; omega
      card_pointPencil := fun x ↦ by rw [hcard_pencil x]; omega
      inter_lines_subsingleton := hinter_sub
      existsUnique_collinear_on_line := hproj }

end AutomorphismsAndFixedSubquadrangle

end IsGeneralizedQuadrangle

end PaperLib
