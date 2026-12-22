module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Standard Quadratic Optimization, Homogenization, Concave Closed Form, and Copositivity

Foundational theory for the Standard Quadratic Optimization Problem ($\mathrm{StQP}$):
minimizing a real quadratic form `x ⬝ᵥ (Q *ᵥ x)` over the standard probability simplex
`PaperLib.Optimization.piStdSimplex ι = {x : ι → ℝ | ProbabilityTheory.IsProbDist x}`:

1. **Standard simplex and optimal value**: `PaperLib.Optimization.piStdSimplex` bridged directly to
   `PaperLib.Optimization.SimplexMixture`'s convexity, compactness, and closedness lemmas, together
   with the Cauchy–Schwarz norm lower bound `(Fintype.card ι : ℝ)⁻¹ ≤ x ⬝ᵥ x`, positivity
   `0 < x ⬝ᵥ x`, boundedness, attainment (`exists_isMinOn_quadForm_piStdSimplex`), and extremal
   characterizations of `PaperLib.Optimization.stqpVal Q`.
2. **Epigraphic equivalence**: general epigraphic infimum equivalence
   `PaperLib.Optimization.sInf_epigraph_eq` and its specialization
   `PaperLib.Optimization.stqpVal_eq_epigraphic`.
3. **Quadratic homogenization**:
   `PaperLib.Matrix.homogenizeQuad A c = A + vecMulVec c 1 + vecMulVec 1 c`,
   symmetry preservation (`PaperLib.Matrix.isHermitian_homogenizeQuad`), and affine-hyperplane
   reduction identities (`PaperLib.Matrix.dotProduct_homogenizeQuad_mulVec`,
   `PaperLib.Matrix.dotProduct_sub_half_homogenizeQuad_mulVec`).
4. **Concave closed form**: whenever `(-Q).PosSemidef` on a nonempty finite index type,
   `PaperLib.Optimization.stqpVal_eq_inf'_diag_of_neg_posSemidef` reduces `stqpVal Q` to the
   minimum diagonal entry `Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i)`.
5. **Copositivity**: equivalence `PaperLib.Matrix.isCopositive_iff_nonneg_stqpVal` of
   `Matrix.IsCopositive` with `0 ≤ stqpVal Q`, entrywise nonnegativity criterion
   `PaperLib.Matrix.isCopositive_of_nonneg_entries`, and private `Fin 2` non-PSD copositive and
   non-copositive witnesses.

## Main definitions

- `PaperLib.Optimization.piStdSimplex`: standard probability simplex on a finite index type `ι`.
- `PaperLib.Optimization.stqpVal`: standard quadratic optimization infimum over `piStdSimplex ι`.
- `PaperLib.Matrix.homogenizeQuad`: quadratic-plus-linear homogenization
  `A + vecMulVec c 1 + vecMulVec 1 c`.
- `Matrix.IsCopositive`: copositivity predicate on square matrices over an ordered commutative
  semiring.

## Main results

- `PaperLib.Optimization.piStdSimplex_def`, `PaperLib.Optimization.mem_piStdSimplex_iff`,
  `PaperLib.Optimization.nonempty_piStdSimplex`, `PaperLib.Optimization.convex_piStdSimplex`,
  `PaperLib.Optimization.isCompact_piStdSimplex`, `PaperLib.Optimization.isClosed_piStdSimplex`,
  `PaperLib.Optimization.single_mem_piStdSimplex`,
  `PaperLib.Optimization.inv_card_le_dotProduct_self_of_mem_piStdSimplex`,
  `PaperLib.Optimization.dotProduct_self_pos_of_mem_piStdSimplex`,
  `PaperLib.Optimization.ne_zero_of_mem_piStdSimplex`.
- `PaperLib.Optimization.stqpVal_def`,
  `PaperLib.Optimization.bddBelow_quadForm_image_piStdSimplex`,
  `PaperLib.Optimization.exists_isMinOn_quadForm_piStdSimplex`, `PaperLib.Optimization.stqpVal_le`,
  `PaperLib.Optimization.le_stqpVal_iff`, `PaperLib.Optimization.stqpVal_eq_of_isMinOn`,
  `PaperLib.Optimization.stqpVal_le_diag`.
- `PaperLib.Optimization.sInf_epigraph_eq`, `PaperLib.Optimization.stqpVal_eq_epigraphic`.
- `PaperLib.Matrix.homogenizeQuad_def`, `PaperLib.Matrix.homogenizeQuad_apply`,
  `PaperLib.Matrix.isHermitian_homogenizeQuad`, `PaperLib.Matrix.dotProduct_homogenizeQuad_mulVec`,
  `PaperLib.Matrix.dotProduct_sub_half_homogenizeQuad_mulVec`.
- `PaperLib.Optimization.stqpVal_eq_inf'_diag_of_neg_posSemidef`.
- `PaperLib.Matrix.isCopositive_iff`, `PaperLib.Matrix.isCopositive_iff_nonneg_stqpVal`,
  `PaperLib.Matrix.isCopositive_of_nonneg_entries`.

## References

- I. M. Bomze, *On Standard Quadratic Optimization Problems*, J. Global Optim. 13 (1998), 369–387,
  `doi:10.1023/a:1008369322970`.
- I. M. Bomze, M. Dür, E. de Klerk, C. Roos, A. J. Quist, and T. Terlaky, *On Copositive
  Programming and Standard Quadratic Optimization Problems*, J. Global Optim. 18 (2000), 301–320,
  `doi:10.1023/a:1026583532263`.
- I. M. Bomze and E. de Klerk, *Solving Standard Quadratic Optimization Problems via Linear,
  Semidefinite and Copositive Programming*, J. Global Optim. 24 (2002), 163–185,
  `doi:10.1023/a:1020209017701`.
- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  `doi:10.1142/9789812795212`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* Immanuel M. Bomze, Daniel de Vicente, *Uncertain standard quadratic optimization under
  distributional assumptions: a chance-constrained epigraphic approach*, arXiv:2411.14884 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open ProbabilityTheory
open scoped Matrix

namespace PaperLib.Optimization

/-! ### Standard simplex and quadratic optimal value -/

section SimplexAndValue

/-- The standard probability simplex `{x : ι → ℝ | IsProbDist x}` on a finite index type `ι`. -/
@[expose] def piStdSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | ProbabilityTheory.IsProbDist x}

/-- Definitional unfolding of `PaperLib.Optimization.piStdSimplex`. -/
theorem piStdSimplex_def (ι : Type*) [Fintype ι] :
    piStdSimplex ι = {x | ProbabilityTheory.IsProbDist x} :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.Optimization.piStdSimplex`. -/
@[simp, grind =]
theorem mem_piStdSimplex_iff {x : ι → ℝ} :
    x ∈ piStdSimplex ι ↔ ProbabilityTheory.IsProbDist x :=
  Iff.rfl

/-- Whenever `ι` is nonempty, the standard simplex `PaperLib.Optimization.piStdSimplex ι` is
nonempty. -/
theorem nonempty_piStdSimplex [Nonempty ι] : (piStdSimplex ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, ProbabilityTheory.isProbDist_pi_single i⟩

/-- The standard simplex `PaperLib.Optimization.piStdSimplex ι` is convex over `ℝ`. -/
theorem convex_piStdSimplex : Convex ℝ (piStdSimplex ι) :=
  PaperLib.Optimization.SimplexMixture.convex_isProbDist

/-- The standard simplex `PaperLib.Optimization.piStdSimplex ι` is compact. -/
theorem isCompact_piStdSimplex : IsCompact (piStdSimplex ι) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist

/-- The standard simplex `PaperLib.Optimization.piStdSimplex ι` is closed. -/
theorem isClosed_piStdSimplex : IsClosed (piStdSimplex ι) :=
  PaperLib.Optimization.SimplexMixture.isClosed_isProbDist

/-- Every canonical basis vector `Pi.single i 1` belongs to
`PaperLib.Optimization.piStdSimplex ι`. -/
theorem single_mem_piStdSimplex [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ piStdSimplex ι :=
  ProbabilityTheory.isProbDist_pi_single i

/-- Cauchy–Schwarz Euclidean norm lower bound on the standard simplex:
`(Fintype.card ι : ℝ)⁻¹ ≤ x ⬝ᵥ x` for every `x ∈ piStdSimplex ι`. -/
theorem inv_card_le_dotProduct_self_of_mem_piStdSimplex {x : ι → ℝ} (hx : x ∈ piStdSimplex ι) :
    (Fintype.card ι : ℝ)⁻¹ ≤ x ⬝ᵥ x := by
  have hx' : ProbabilityTheory.IsProbDist x := mem_piStdSimplex_iff.mp hx
  have hne : Nonempty ι := hx'.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simp only [hx'.sum_eq_one, one_pow, Finset.card_univ] at hcs
  have hdot : x ⬝ᵥ x = ∑ i : ι, x i ^ 2 := by
    simp only [dotProduct, sq]
  rw [hdot]
  exact (inv_le_iff_one_le_mul₀' hcard).mpr hcs

/-- Every point `x ∈ piStdSimplex ι` has strictly positive squared Euclidean norm `0 < x ⬝ᵥ x`. -/
theorem dotProduct_self_pos_of_mem_piStdSimplex {x : ι → ℝ} (hx : x ∈ piStdSimplex ι) :
    0 < x ⬝ᵥ x := by
  have hne : Nonempty ι := (mem_piStdSimplex_iff.mp hx).nonempty
  have hinv : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact hinv.trans_le (inv_card_le_dotProduct_self_of_mem_piStdSimplex hx)

/-- Every point `x ∈ piStdSimplex ι` is nonzero. -/
theorem ne_zero_of_mem_piStdSimplex {x : ι → ℝ} (hx : x ∈ piStdSimplex ι) : x ≠ 0 := by
  intro h0
  have hpos := dotProduct_self_pos_of_mem_piStdSimplex hx
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The standard quadratic optimization value `inf {x ⬝ᵥ (Q *ᵥ x) | x ∈ piStdSimplex ι}`. -/
@[expose] noncomputable def stqpVal (Q : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) '' piStdSimplex ι)

/-- Definitional unfolding of `PaperLib.Optimization.stqpVal`. -/
theorem stqpVal_def (Q : Matrix ι ι ℝ) :
    stqpVal Q = sInf ((fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) '' piStdSimplex ι) :=
  rfl

private lemma continuous_quadForm (Q : Matrix ι ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) := by
  have hfun : (fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) =
      fun x ↦ ∑ i : ι, x i * ∑ j : ι, Q i j * x j := by
    ext x
    simp [dotProduct, Matrix.mulVec]
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))

/-- The image of `piStdSimplex ι` under `x ↦ x ⬝ᵥ (Q *ᵥ x)` is bounded below. -/
theorem bddBelow_quadForm_image_piStdSimplex (Q : Matrix ι ι ℝ) :
    BddBelow ((fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) '' piStdSimplex ι) :=
  (isCompact_piStdSimplex.image (continuous_quadForm Q)).bddBelow

/-- When `ι` is nonempty, `x ↦ x ⬝ᵥ (Q *ᵥ x)` attains its global minimum on `piStdSimplex ι`. -/
theorem exists_isMinOn_quadForm_piStdSimplex [Nonempty ι] (Q : Matrix ι ι ℝ) :
    ∃ x ∈ piStdSimplex ι, IsMinOn (fun y : ι → ℝ ↦ y ⬝ᵥ (Q *ᵥ y)) (piStdSimplex ι) x :=
  isCompact_piStdSimplex.exists_isMinOn nonempty_piStdSimplex (continuous_quadForm Q).continuousOn

/-- Every simplex vector `x ∈ piStdSimplex ι` gives an upper bound `stqpVal Q ≤ x ⬝ᵥ (Q *ᵥ x)`. -/
theorem stqpVal_le (Q : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ piStdSimplex ι) :
    stqpVal Q ≤ x ⬝ᵥ (Q *ᵥ x) :=
  csInf_le (bddBelow_quadForm_image_piStdSimplex Q) ⟨x, hx, rfl⟩

/-- Lower-bound characterization on a nonempty finite index type:
`r ≤ stqpVal Q ↔ ∀ x ∈ piStdSimplex ι, r ≤ x ⬝ᵥ (Q *ᵥ x)`. -/
theorem le_stqpVal_iff [Nonempty ι] (Q : Matrix ι ι ℝ) {r : ℝ} :
    r ≤ stqpVal Q ↔ ∀ x ∈ piStdSimplex ι, r ≤ x ⬝ᵥ (Q *ᵥ x) := by
  refine ⟨fun h x hx ↦ h.trans (stqpVal_le Q hx), fun h ↦ ?_⟩
  rw [stqpVal_def]
  refine le_csInf (nonempty_piStdSimplex.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Any minimizer `x ∈ piStdSimplex ι` of `y ↦ y ⬝ᵥ (Q *ᵥ y)` attains `stqpVal Q`. -/
theorem stqpVal_eq_of_isMinOn {Q : Matrix ι ι ℝ} {x : ι → ℝ} (hx : x ∈ piStdSimplex ι)
    (hmin : IsMinOn (fun y : ι → ℝ ↦ y ⬝ᵥ (Q *ᵥ y)) (piStdSimplex ι) x) :
    stqpVal Q = x ⬝ᵥ (Q *ᵥ x) := by
  refine le_antisymm (stqpVal_le Q hx) ?_
  rw [stqpVal_def]
  refine le_csInf ⟨x ⬝ᵥ (Q *ᵥ x), x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- Every diagonal entry `Q i i` upper-bounds `stqpVal Q`. -/
theorem stqpVal_le_diag (Q : Matrix ι ι ℝ) (i : ι) : stqpVal Q ≤ Q i i := by
  classical
  have hle := stqpVal_le Q (single_mem_piStdSimplex i)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hle

end SimplexAndValue

/-! ### Epigraphic equivalence -/

section Epigraph

/-- **General epigraphic equivalence**: for a nonempty set `S` and a function `f` whose image
`f '' S` is bounded below, `sInf {t : ℝ | ∃ x ∈ S, f x ≤ t} = sInf (f '' S)`. -/
theorem sInf_epigraph_eq {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hbdd : BddBelow (f '' S)) :
    sInf {t : ℝ | ∃ x ∈ S, f x ≤ t} = sInf (f '' S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨m, hm⟩ := hbdd
  have hne_epi : {t : ℝ | ∃ x ∈ S, f x ≤ t}.Nonempty := ⟨f x₀, x₀, hx₀, le_rfl⟩
  have hbdd_epi : BddBelow {t : ℝ | ∃ x ∈ S, f x ≤ t} := by
    refine ⟨m, fun t ht ↦ ?_⟩
    obtain ⟨x, hx, hfx⟩ := ht
    exact (hm ⟨x, hx, rfl⟩).trans hfx
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hbdd_epi ⟨x, hx, le_rfl⟩
  · refine le_csInf hne_epi ?_
    rintro t ⟨x, hx, hfx⟩
    exact (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩).trans hfx

/-- **Epigraphic equivalence for standard quadratic optimization**: on a nonempty finite index
type `ι`, `stqpVal Q = sInf {t : ℝ | ∃ x ∈ piStdSimplex ι, x ⬝ᵥ (Q *ᵥ x) ≤ t}`. -/
theorem stqpVal_eq_epigraphic {ι : Type*} [Fintype ι] [Nonempty ι] (Q : Matrix ι ι ℝ) :
    stqpVal Q = sInf {t : ℝ | ∃ x ∈ piStdSimplex ι, x ⬝ᵥ (Q *ᵥ x) ≤ t} :=
  (sInf_epigraph_eq nonempty_piStdSimplex (fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x))
    (bddBelow_quadForm_image_piStdSimplex Q)).symm

end Epigraph

end PaperLib.Optimization

/-! ### Quadratic homogenization and affine-hyperplane reduction -/

namespace PaperLib.Matrix

open _root_.Matrix

section Homogenize

variable {ι : Type*}

/-- Homogenization of a quadratic-plus-linear form `(A, c)` on the unit-sum hyperplane:
`A + vecMulVec c 1 + vecMulVec 1 c`. -/
@[expose] def homogenizeQuad (A : Matrix ι ι ℝ) (c : ι → ℝ) : Matrix ι ι ℝ :=
  A + Matrix.vecMulVec c 1 + Matrix.vecMulVec 1 c

/-- Definitional unfolding of `PaperLib.Matrix.homogenizeQuad`. -/
theorem homogenizeQuad_def (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    homogenizeQuad A c = A + Matrix.vecMulVec c 1 + Matrix.vecMulVec 1 c :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.homogenizeQuad`. -/
@[simp, grind =]
theorem homogenizeQuad_apply (A : Matrix ι ι ℝ) (c : ι → ℝ) (i j : ι) :
    homogenizeQuad A c i j = A i j + c i + c j := by
  simp [homogenizeQuad_def]

/-- Homogenization preserves symmetry (`IsHermitian`) over `ℝ`. -/
theorem isHermitian_homogenizeQuad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ι → ℝ) :
    (homogenizeQuad A c).IsHermitian := by
  rw [homogenizeQuad_def, add_assoc]
  refine hA.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    Matrix.conjTranspose_vecMulVec, star_trivial, star_trivial, add_comm]

/-- On the affine hyperplane `∑ i, x i = 1`, the quadratic form of `homogenizeQuad A c` equals
`x ⬝ᵥ (A *ᵥ x) + 2 * (c ⬝ᵥ x)`. -/
theorem dotProduct_homogenizeQuad_mulVec [Fintype ι] (A : Matrix ι ι ℝ) (c : ι → ℝ)
    {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    x ⬝ᵥ (homogenizeQuad A c *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + 2 * (c ⬝ᵥ x) := by
  have hx1 : (1 : ι → ℝ) ⬝ᵥ x = 1 := by simpa [dotProduct] using hx
  have hx1' : x ⬝ᵥ (1 : ι → ℝ) = 1 := by simpa [dotProduct] using hx
  rw [homogenizeQuad_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hx1]
  simp only [MulOpposite.op_one, one_smul, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  rw [hx1', one_mul, dotProduct_comm x c]
  ring

/-- Mean-variance / linear-subtraction homogenization identity: on `∑ i, x i = 1`,
`x ⬝ᵥ (A *ᵥ x) - r ⬝ᵥ x = x ⬝ᵥ ((A - (1 / 2 : ℝ) • (vecMulVec r 1 + vecMulVec 1 r)) *ᵥ x)`. -/
theorem dotProduct_sub_half_homogenizeQuad_mulVec [Fintype ι] (A : Matrix ι ι ℝ) (r : ι → ℝ)
    {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    x ⬝ᵥ (A *ᵥ x) - r ⬝ᵥ x =
      x ⬝ᵥ ((A - (1 / 2 : ℝ) • (Matrix.vecMulVec r 1 + Matrix.vecMulVec 1 r)) *ᵥ x) := by
  have hmat : A - (1 / 2 : ℝ) • (Matrix.vecMulVec r 1 + Matrix.vecMulVec 1 r) =
      homogenizeQuad A (-(1 / 2 : ℝ) • r) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, mul_one, one_mul, smul_eq_mul, homogenizeQuad_apply, Pi.smul_apply]
    ring
  rw [hmat, dotProduct_homogenizeQuad_mulVec A (-(1 / 2 : ℝ) • r) hx, smul_dotProduct,
    smul_eq_mul]
  ring

end Homogenize

end PaperLib.Matrix

/-! ### Concave standard quadratic closed form -/

namespace PaperLib.Optimization

/-- **Concave StQP closed form**: if `ι` is nonempty and `(-Q).PosSemidef`, then `stqpVal Q`
equals the minimum diagonal entry `Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i)`. -/
theorem stqpVal_eq_inf'_diag_of_neg_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : (-Q).PosSemidef) :
    stqpVal Q = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i) := by
  classical
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ stqpVal_le_diag Q i) ?_
  rw [le_stqpVal_iff]
  intro x hx
  have hx' : ProbabilityTheory.IsProbDist x := mem_piStdSimplex_iff.mp hx
  have hsymm : ∀ a b : ι, Q b a = Q a b := fun a b ↦ by
    have hHerm : (-Q)ᴴ = -Q := hQ.isHermitian
    have hij := congrFun (congrFun hHerm a) b
    simpa [Matrix.conjTranspose_apply] using hij
  have hnonneg : 0 ≤ ∑ i : ι, x i *
      ((x - Pi.single i (1 : ℝ)) ⬝ᵥ ((-Q) *ᵥ (x - Pi.single i (1 : ℝ)))) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx'.nonneg i) ?_
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x - Pi.single i 1)
  have hterm : ∀ i : ι,
      (x - Pi.single i (1 : ℝ)) ⬝ᵥ ((-Q) *ᵥ (x - Pi.single i (1 : ℝ))) =
        -(x ⬝ᵥ (Q *ᵥ x)) + 2 * (Q *ᵥ x) i - Q i i := fun i ↦ by
    have hQe : Q *ᵥ Pi.single i (1 : ℝ) = fun j ↦ Q j i := by
      ext j
      simp
    have hxQe : x ⬝ᵥ (Q *ᵥ Pi.single i (1 : ℝ)) = (Q *ᵥ x) i := by
      rw [hQe]
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j, mul_comm]
    have heQx : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ (Q *ᵥ x) = (Q *ᵥ x) i := by
      simp [single_dotProduct]
    have heQe : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ (Q *ᵥ Pi.single i (1 : ℝ)) = Q i i := by
      simp [single_dotProduct]
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hxQe, heQx, heQe]
    ring
  have hid : ∑ i : ι, x i *
      ((x - Pi.single i (1 : ℝ)) ⬝ᵥ ((-Q) *ᵥ (x - Pi.single i (1 : ℝ)))) =
      x ⬝ᵥ (Q *ᵥ x) - ∑ i : ι, x i * Q i i := by
    simp only [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hx'.sum_eq_one, one_mul]
    have hmul2 : (∑ i : ι, x i * (2 * (Q *ᵥ x) i)) = 2 * (x ⬝ᵥ (Q *ᵥ x)) := by
      simp_rw [← mul_assoc, mul_comm (x _) 2, mul_assoc, ← Finset.mul_sum]
      rfl
    rw [hmul2]
    ring
  have hdiag_le : ∑ i : ι, x i * Q i i ≤ x ⬝ᵥ (Q *ᵥ x) := by
    linarith [hnonneg, hid]
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i)
        = (∑ i : ι, x i) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i) := by
          rw [hx'.sum_eq_one, one_mul]
    _ = ∑ i : ι, x i * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Q i i) :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ i : ι, x i * Q i i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hx'.nonneg i)
    _ ≤ x ⬝ᵥ (Q *ᵥ x) := hdiag_le

end PaperLib.Optimization

/-! ### Copositivity and `Fin 2` witnesses -/

namespace Matrix

/-- A square matrix `M` over an ordered commutative semiring is *copositive* if
`0 ≤ x ⬝ᵥ (M *ᵥ x)` for every entrywise nonnegative vector `x`. -/
@[expose] def IsCopositive {V K : Type*} [Fintype V] [CommSemiring K] [PartialOrder K]
    (M : Matrix V V K) : Prop :=
  ∀ x : V → K, (∀ v, 0 ≤ x v) → 0 ≤ x ⬝ᵥ (M *ᵥ x)

end Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section Copositive

variable {ι : Type*} [Fintype ι]

/-- Characterization of `Matrix.IsCopositive` on `Matrix ι ι ℝ`. -/
@[grind =]
theorem isCopositive_iff {Q : Matrix ι ι ℝ} :
    Q.IsCopositive ↔ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ (Q *ᵥ x) :=
  Iff.rfl

/-- **Copositivity characterization via `PaperLib.Optimization.stqpVal`**: a matrix `Q` is
copositive if and only if `0 ≤ PaperLib.Optimization.stqpVal Q`. -/
theorem isCopositive_iff_nonneg_stqpVal (Q : Matrix ι ι ℝ) :
    Q.IsCopositive ↔ 0 ≤ PaperLib.Optimization.stqpVal Q := by
  constructor
  · intro hQ
    by_cases hne : Nonempty ι
    · exact (PaperLib.Optimization.le_stqpVal_iff Q).mpr fun x hx ↦
        hQ x (PaperLib.Optimization.mem_piStdSimplex_iff.mp hx).nonneg
    · have hempty : PaperLib.Optimization.piStdSimplex ι = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦
          hne (PaperLib.Optimization.mem_piStdSimplex_iff.mp hx).nonempty
      rw [PaperLib.Optimization.stqpVal_def, hempty, Set.image_empty, Real.sInf_empty]
  · intro hval x hx
    set s : ℝ := ∑ i : ι, x i
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hx i
    rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
    · have hx0 : x = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hs0.symm i (Finset.mem_univ i)
      simp [hx0]
    · set y : ι → ℝ := s⁻¹ • x
      have hy_mem : y ∈ PaperLib.Optimization.piStdSimplex ι := by
        rw [PaperLib.Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
        refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx i), ?_⟩
        simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs_pos.ne'
      have hy_quad : 0 ≤ y ⬝ᵥ (Q *ᵥ y) := hval.trans (PaperLib.Optimization.stqpVal_le Q hy_mem)
      have hscale : y ⬝ᵥ (Q *ᵥ y) = (s⁻¹) ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) := by
        simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hscale] at hy_quad
      exact nonneg_of_mul_nonneg_right hy_quad (sq_pos_of_pos (inv_pos.mpr hs_pos))

/-- Any matrix with all entries nonnegative is copositive. -/
theorem isCopositive_of_nonneg_entries {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) :
    Q.IsCopositive := fun x hx ↦ by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQ i j) (hx j))

end Copositive

section CopositiveWitnesses

/-- Positive non-PSD copositive witness on `Fin 2`: `![![0, 1], ![1, 0]]` is symmetric and
copositive, yet not positive semidefinite. -/
private theorem isCopositive_not_posSemidef_fin_two_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    Q.IsHermitian ∧ Q.IsCopositive ∧ ¬ Q.PosSemidef := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [Q]
  · refine isCopositive_of_nonneg_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [Q]
  · intro hpsd
    have h0 := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0

/-- Negative copositivity witness on `Fin 2`: `![![1, -2], ![-2, 1]]` is symmetric yet not
copositive. -/
private theorem not_isCopositive_fin_two_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -2], ![-2, 1]]
    Q.IsHermitian ∧ ¬ Q.IsCopositive := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -2], ![-2, 1]]
  refine ⟨?_, fun hcop ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [Q]
  · have h0 := hcop ![1 / 2, 1 / 2] fun i ↦ by fin_cases i <;> norm_num
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0

end CopositiveWitnesses

end PaperLib.Matrix
