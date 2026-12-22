module

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Polyhedral Conical Projection and Finite-Penalty Linear Programming Equivalence

This module develops the homogenized conical projection reformulation for polyhedral least-norm
problems and linear programs in finite-dimensional real inner product spaces:

1. **Inner-product polyhedra and polytope representation**: `PaperLib.Optimization.innerPolyhedron`,
   convexity, topological closedness, `TauCeti.IsConvexPolyhedron` and `TauCeti.polyhedron`
   equivalence, Euclidean matrix half-space bridge via `WithLp.equiv 2 (n → ℝ)`, finiteness of
   extreme points, and the Krein–Milman polytope hull identity for bounded polyhedra.
2. **Homogenized cone and least-norm projection**: `PaperLib.Optimization.homogenizedGen`,
   `PaperLib.Optimization.homogenizedCone`, `PaperLib.Optimization.homogenizedTarget`,
   `PaperLib.Optimization.conicalLeastNormPoint`, Moreau complementarity and norm identities for
   `(homogenizedCone a b).proj (homogenizedTarget E)`, feasibility equivalences, Hilbert
   least-norm projection recovery, `PaperLib.Optimization.homogenizedLagrangian`, and unconditional
   saddle-point strong duality.
3. **Exact finite-threshold projection equivalence and conical LP recovery**: existence of a finite
   penalty threshold `θc > 0` for unique linear minimizers on polyhedra, shifted right-hand sides
   `PaperLib.Optimization.shiftedRhs`, and exact recovery of unique LP solutions via conical
   projection.
4. **Non-polyhedral sharpness counterexample**:
   `PaperLib.Optimization.exists_parabola_unique_min_not_finite_penalty`, showing on the
   parabolic epigraph `{x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1}` that finite-threshold
   projection equivalence fails without polyhedrality.

## Main definitions

- `PaperLib.Optimization.innerPolyhedron`: inner-product half-space polyhedron
  `{x : E | ∀ i, inner ℝ (a i) x ≤ b i}`.
- `PaperLib.Optimization.homogenizedGen`, `PaperLib.Optimization.homogenizedCone`:
  homogenized cone generators `(a i, -b i)` and their finitely generated proper cone.
- `PaperLib.Optimization.homogenizedTarget`: canonical vertical target `(0, 1)`.
- `PaperLib.Optimization.conicalLeastNormPoint`: perspective recovery map
  `z ↦ (1 / (z.snd - 1)) • z.fst`.
- `PaperLib.Optimization.homogenizedLagrangian`: homogenized least-norm Lagrangian functional.
- `PaperLib.Optimization.shiftedRhs`: origin-shifted polyhedral right-hand side.

## Main results

- `PaperLib.Optimization.innerPolyhedron_eq_tauCeti_polyhedron`,
  `PaperLib.Optimization.convex_innerPolyhedron`,
  `PaperLib.Optimization.isClosed_innerPolyhedron`,
  `PaperLib.Optimization.isConvexPolyhedron_innerPolyhedron`,
  `PaperLib.Optimization.innerPolyhedron_euclidean_eq_halfspacePolyhedron`,
  `PaperLib.Optimization.innerPolyhedron_eq_preimage_halfspacePolyhedron`,
  `PaperLib.Optimization.finite_extremePoints_innerPolyhedron`,
  `PaperLib.Optimization.convexHull_extremePoints_innerPolyhedron`.
- `PaperLib.Optimization.norm_sq_homogenizedTarget_sub_proj`,
  `PaperLib.Optimization.norm_sq_proj_fst`,
  `PaperLib.Optimization.proj_snd_nonneg`,
  `PaperLib.Optimization.proj_snd_le_one`,
  `PaperLib.Optimization.nonempty_innerPolyhedron_iff_proj_snd_lt_one`,
  `PaperLib.Optimization.nonempty_innerPolyhedron_iff_dist_sq_pos`,
  `PaperLib.Optimization.nonempty_innerPolyhedron_iff_target_notMem`,
  `PaperLib.Optimization.conicalLeastNormPoint_mem_innerPolyhedron`,
  `PaperLib.Optimization.conicalLeastNormPoint_eq_hilbertProjection_zero`,
  `PaperLib.Optimization.norm_sq_conicalLeastNormPoint`,
  `PaperLib.Optimization.half_norm_sq_add_one_conicalLeastNormPoint`.
- `PaperLib.Optimization.isMinOn_homogenizedLagrangian_univ`,
  `PaperLib.Optimization.sInf_homogenizedLagrangian_eq`,
  `PaperLib.Optimization.sInf_innerPolyhedron_eq_inv_dist_sq`,
  `PaperLib.Optimization.sSup_homogenizedLagrangian_eq_inv_dist_sq`,
  `PaperLib.Optimization.saddlePoint_duality_homogenized`,
  `PaperLib.Optimization.primalHomogenized_eq_thetaStar_smul_target_sub_proj`.
- `PaperLib.Optimization.exists_pos_forall_ge_hilbertProjection_eq_of_unique_min`,
  `PaperLib.Optimization.mem_shiftedPolyhedron_iff`,
  `PaperLib.Optimization.nonempty_shiftedPolyhedron_iff`,
  `PaperLib.Optimization.hilbertProjection_sub_smul_eq_add`,
  `PaperLib.Optimization.conicalLP_exact_recovery`.
- `PaperLib.Optimization.exists_parabola_unique_min_not_finite_penalty`.

## References

- Clovis C. Gonzaga, *Conical projection algorithms for linear programming*, Mathematical
  Programming **43** (1989), no. 1–3, 151–173, doi:10.1007/bf01582287.
- Jean-Jacques Moreau, *Décomposition orthogonale d'un espace hilbertien selon deux cônes
  mutuellement polaires*, C. R. Acad. Sci. Paris **255** (1962), 238–240.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  doi:10.1007/978-3-319-48311-5, ISBN 978-3-319-48310-8.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton
  University Press, Princeton, NJ, 1970, doi:10.1515/9781400873173, ISBN 0-691-08069-0.
- Günter M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics **152**, Springer,
  New York, 1995, doi:10.1007/978-1-4613-8431-1, ISBN 9780387943657.
* Evgeni Nurminski, Roman Tarasov, *Linear Optimization by Conical Projection*, arXiv:2309.03361
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Optimization

private lemma prodLp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : WithLp 2 (E × ℝ)) :
    inner ℝ z w = inner ℝ z.fst w.fst + z.snd * w.snd := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

/-! ### 1. Inner-product polyhedra and polytope representation -/

section InnerPolyhedron

/-- The closed half-space polyhedron `{x : E | ∀ i, inner ℝ (a i) x ≤ b i}` cut out by a
family of normal vectors `a : ι → E` and upper bounds `b : ι → ℝ` in a real inner product
space `E`. -/
@[expose]
def innerPolyhedron {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) : Set E :=
  {x | ∀ i, inner ℝ (a i) x ≤ b i}

/-- Definitional equality for `PaperLib.Optimization.innerPolyhedron`. -/
lemma innerPolyhedron_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) :
    innerPolyhedron a b = {x | ∀ i, inner ℝ (a i) x ≤ b i} :=
  rfl

/-- Membership in `PaperLib.Optimization.innerPolyhedron a b` holds if and only if
`inner ℝ (a i) x ≤ b i` for every `i`. -/
lemma mem_innerPolyhedron_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ι → E} {b : ι → ℝ} {x : E} :
    x ∈ innerPolyhedron a b ↔ ∀ i, inner ℝ (a i) x ≤ b i :=
  Iff.rfl

/-- `PaperLib.Optimization.innerPolyhedron a b` expressed as `TauCeti.polyhedron` for the negated
inner product functionals and negated right-hand side. -/
theorem innerPolyhedron_eq_tauCeti_polyhedron {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ι → E) (b : ι → ℝ) :
    innerPolyhedron a b =
      TauCeti.polyhedron (fun i ↦ -(innerSL ℝ (a i)).toLinearMap) (-b) := by
  ext x
  simp [mem_innerPolyhedron_iff, TauCeti.mem_polyhedron]

/-- Every `PaperLib.Optimization.innerPolyhedron a b` is a convex subset of `E`. -/
theorem convex_innerPolyhedron {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) :
    Convex ℝ (innerPolyhedron a b) := by
  rw [innerPolyhedron_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Every `PaperLib.Optimization.innerPolyhedron a b` is topologically closed in `E`. -/
theorem isClosed_innerPolyhedron {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) :
    IsClosed (innerPolyhedron a b) := by
  have heq : innerPolyhedron a b = ⋂ i : ι, {x : E | inner ℝ (a i) x ≤ b i} := by
    ext x
    simp [mem_innerPolyhedron_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (innerSL ℝ (a i)).continuous continuous_const

/-- Any finite intersection of inner-product half-spaces `PaperLib.Optimization.innerPolyhedron a b`
is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_innerPolyhedron {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι] (a : ι → E) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (innerPolyhedron a b) := by
  have heq : innerPolyhedron a b =
      {x : E | ∀ i,
        ((innerSL ℝ (a i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i)) x ≤ 0} := by
    ext x
    simp [mem_innerPolyhedron_iff]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- Bridges `PaperLib.Optimization.innerPolyhedron` on `EuclideanSpace ℝ n` to
`Matrix.halfspacePolyhedron` via `WithLp.equiv 2 (n → ℝ)`. -/
theorem innerPolyhedron_euclidean_eq_halfspacePolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (WithLp.equiv 2 (n → ℝ)) ''
        innerPolyhedron (fun i ↦ (WithLp.equiv 2 (n → ℝ)).symm (A i)) b =
      A.halfspacePolyhedron b := by
  ext x
  rw [(WithLp.equiv 2 (n → ℝ)).image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_innerPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff,
    Pi.le_def, Matrix.mulVec, dotProduct]
  refine forall_congr' fun i ↦ ?_
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Preimage characterization bridging `PaperLib.Optimization.innerPolyhedron` on
`EuclideanSpace ℝ n` to `Matrix.halfspacePolyhedron` via `WithLp.equiv 2 (n → ℝ)`. -/
theorem innerPolyhedron_eq_preimage_halfspacePolyhedron {m n : Type*} [Fintype n]
    (a : m → EuclideanSpace ℝ n) (b : m → ℝ) :
    innerPolyhedron a b =
      (WithLp.equiv 2 (n → ℝ)) ⁻¹' (Matrix.of fun i j ↦ a i j).halfspacePolyhedron b := by
  ext x
  simp only [mem_innerPolyhedron_iff, Set.mem_preimage, Matrix.mem_halfspacePolyhedron_iff,
    Pi.le_def, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.equiv_apply]
  refine forall_congr' fun i ↦ ?_
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- Every finite-constraint `PaperLib.Optimization.innerPolyhedron a b` in a real inner product
space has finitely many extreme points. -/
theorem finite_extremePoints_innerPolyhedron {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι] (a : ι → E) (b : ι → ℝ) :
    (Set.extremePoints ℝ (innerPolyhedron a b)).Finite := by
  classical
  rw [innerPolyhedron_eq_tauCeti_polyhedron]
  refine (Set.toFinite (Set.univ : Set (Set ι))).of_injOn
    (f := fun x ↦ TauCeti.activeSet (fun i ↦ -(innerSL ℝ (a i)).toLinearMap) (-b) x)
    (fun _ _ ↦ Set.mem_univ _) ?_
  intro x hx y hy hact
  change TauCeti.activeSet _ _ x = TauCeti.activeSet _ _ y at hact
  rw [TauCeti.mem_extremePoints_polyhedron_iff] at hx hy
  refine sub_eq_zero.mp (hx.2 (x - y) fun j hj ↦ ?_)
  have hjy : j ∈ TauCeti.activeSet (fun i ↦ -(innerSL ℝ (a i)).toLinearMap) (-b) y := hact ▸ hj
  rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hjy, sub_self]

/-- Every bounded finite-constraint `PaperLib.Optimization.innerPolyhedron a b` in a
finite-dimensional real inner product space equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_innerPolyhedron {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {a : ι → E} {b : ι → ℝ} (hbdd : Bornology.IsBounded (innerPolyhedron a b)) :
    convexHull ℝ (Set.extremePoints ℝ (innerPolyhedron a b)) = innerPolyhedron a b := by
  have hcpt : IsCompact (innerPolyhedron a b) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_innerPolyhedron a b) hbdd
  have hkm := closure_convexHull_extremePoints hcpt (convex_innerPolyhedron a b)
  rwa [((finite_extremePoints_innerPolyhedron a b).isClosed_convexHull ℝ).closure_eq] at hkm

end InnerPolyhedron

/-! ### 2. Homogenized cone and least-norm conical projection -/

section HomogenizedCone

/-- Homogenized cone generator `(a i, -b i)` in `WithLp 2 (E × ℝ)` associated with the
half-space inequality `inner ℝ (a i) x ≤ b i`. -/
@[expose]
def homogenizedGen {E ι : Type*} (a : ι → E) (b : ι → ℝ) (i : ι) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (a i, -b i)

/-- Definitional equality for `PaperLib.Optimization.homogenizedGen`. -/
lemma homogenizedGen_def {E ι : Type*} (a : ι → E) (b : ι → ℝ) (i : ι) :
    homogenizedGen a b i = WithLp.toLp 2 (a i, -b i) :=
  rfl

/-- First coordinate of `PaperLib.Optimization.homogenizedGen a b i`. -/
@[simp]
lemma homogenizedGen_fst {E ι : Type*} (a : ι → E) (b : ι → ℝ) (i : ι) :
    (homogenizedGen a b i).fst = a i :=
  rfl

/-- Second coordinate of `PaperLib.Optimization.homogenizedGen a b i`. -/
@[simp]
lemma homogenizedGen_snd {E ι : Type*} (a : ι → E) (b : ι → ℝ) (i : ι) :
    (homogenizedGen a b i).snd = -b i :=
  rfl

/-- Homogenized finitely generated proper cone in `WithLp 2 (E × ℝ)` spanned by
`{(a i, -b i) | i : ι}`. -/
@[expose]
noncomputable def homogenizedCone {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (a : ι → E) (b : ι → ℝ) : ProperCone ℝ (WithLp 2 (E × ℝ)) :=
  ProperCone.fgSpan (homogenizedGen a b)

/-- Definitional equality for `PaperLib.Optimization.homogenizedCone`. -/
lemma homogenizedCone_def {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (a : ι → E) (b : ι → ℝ) :
    homogenizedCone a b = ProperCone.fgSpan (homogenizedGen a b) :=
  rfl

/-- Membership in `PaperLib.Optimization.homogenizedCone a b` holds if and only if `z` is a
nonnegative linear combination of `homogenizedGen a b`. -/
lemma mem_homogenizedCone_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {a : ι → E} {b : ι → ℝ} {z : WithLp 2 (E × ℝ)} :
    z ∈ homogenizedCone a b ↔
      ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i • homogenizedGen a b i = z :=
  ProperCone.mem_fgSpan_iff

/-- Every generator `homogenizedGen a b i` belongs to
`PaperLib.Optimization.homogenizedCone a b`. -/
theorem homogenizedGen_mem_homogenizedCone {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (a : ι → E) (b : ι → ℝ) (i : ι) :
    homogenizedGen a b i ∈ homogenizedCone a b :=
  ProperCone.gen_mem_fgSpan (homogenizedGen a b) i

/-- Canonical target vector `(0, 1)` in `WithLp 2 (E × ℝ)` for homogenized conical
projection. -/
@[expose]
def homogenizedTarget (E : Type*) [Zero E] : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((0 : E), (1 : ℝ))

/-- Definitional equality for `PaperLib.Optimization.homogenizedTarget`. -/
lemma homogenizedTarget_def (E : Type*) [Zero E] :
    homogenizedTarget E = WithLp.toLp 2 ((0 : E), (1 : ℝ)) :=
  rfl

/-- First coordinate of `PaperLib.Optimization.homogenizedTarget E`. -/
@[simp]
lemma homogenizedTarget_fst (E : Type*) [Zero E] :
    (homogenizedTarget E).fst = 0 :=
  rfl

/-- Second coordinate of `PaperLib.Optimization.homogenizedTarget E`. -/
@[simp]
lemma homogenizedTarget_snd (E : Type*) [Zero E] :
    (homogenizedTarget E).snd = 1 :=
  rfl

/-- Inner product on the left with `PaperLib.Optimization.homogenizedTarget E` extracts the second
coordinate. -/
lemma inner_homogenizedTarget_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : WithLp 2 (E × ℝ)) :
    inner ℝ (homogenizedTarget E) z = z.snd := by
  rw [prodLp_inner]
  simp

/-- Inner product on the right with `PaperLib.Optimization.homogenizedTarget E` extracts the second
coordinate. -/
lemma inner_homogenizedTarget_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : WithLp 2 (E × ℝ)) :
    inner ℝ z (homogenizedTarget E) = z.snd := by
  rw [real_inner_comm, inner_homogenizedTarget_left]

/-- Perspective recovery map `z ↦ (1 / (z.snd - 1)) • z.fst` recovering the least-norm point in
`innerPolyhedron a b` from the conical projection `zStar` whenever `zStar.snd < 1`. -/
@[expose]
noncomputable def conicalLeastNormPoint {E : Type*} [SMul ℝ E] (z : WithLp 2 (E × ℝ)) : E :=
  (1 / (z.snd - 1)) • z.fst

/-- Definitional equality for `PaperLib.Optimization.conicalLeastNormPoint`. -/
lemma conicalLeastNormPoint_def {E : Type*} [SMul ℝ E] (z : WithLp 2 (E × ℝ)) :
    conicalLeastNormPoint z = (1 / (z.snd - 1)) • z.fst :=
  rfl

section ProjectionIdentities

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Squared distance from `homogenizedTarget E` to its projection `zStar` onto
`homogenizedCone a b` equals `1 - zStar.snd`. -/
theorem norm_sq_homogenizedTarget_sub_proj (a : ι → E) (b : ι → ℝ) :
    ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2 =
      1 - ((homogenizedCone a b).proj (homogenizedTarget E)).snd := by
  set zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have horth : inner ℝ (homogenizedTarget E - zStar) zStar = 0 :=
    (homogenizedCone a b).inner_sub_proj_self (homogenizedTarget E)
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, horth, sub_zero,
    inner_homogenizedTarget_right, WithLp.sub_snd, homogenizedTarget_snd]

/-- Squared norm of the first component of `zStar := (homogenizedCone a b).proj
(homogenizedTarget E)` equals `zStar.snd * (1 - zStar.snd)`. -/
theorem norm_sq_proj_fst (a : ι → E) (b : ι → ℝ) :
    ‖((homogenizedCone a b).proj (homogenizedTarget E)).fst‖ ^ 2 =
      ((homogenizedCone a b).proj (homogenizedTarget E)).snd *
        (1 - ((homogenizedCone a b).proj (homogenizedTarget E)).snd) := by
  set zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have horth : inner ℝ (homogenizedTarget E - zStar) zStar = 0 :=
    (homogenizedCone a b).inner_sub_proj_self (homogenizedTarget E)
  rw [prodLp_inner, WithLp.sub_fst, homogenizedTarget_fst, zero_sub, inner_neg_left,
    real_inner_self_eq_norm_sq, WithLp.sub_snd, homogenizedTarget_snd] at horth
  linarith

/-- The second coordinate of `(homogenizedCone a b).proj (homogenizedTarget E)` is nonnegative. -/
theorem proj_snd_nonneg (a : ι → E) (b : ι → ℝ) :
    0 ≤ ((homogenizedCone a b).proj (homogenizedTarget E)).snd := by
  have h := norm_sq_proj_fst a b
  set z2 := ((homogenizedCone a b).proj (homogenizedTarget E)).snd
  nlinarith [sq_nonneg ‖((homogenizedCone a b).proj (homogenizedTarget E)).fst‖, sq_nonneg z2]

/-- The second coordinate of `(homogenizedCone a b).proj (homogenizedTarget E)` is at most `1`. -/
theorem proj_snd_le_one (a : ι → E) (b : ι → ℝ) :
    ((homogenizedCone a b).proj (homogenizedTarget E)).snd ≤ 1 := by
  have h := norm_sq_homogenizedTarget_sub_proj a b
  linarith [sq_nonneg ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖]

private lemma conicalLeastNormPoint_mem_of_proj_snd_lt_one (a : ι → E) (b : ι → ℝ)
    (hz2 : ((homogenizedCone a b).proj (homogenizedTarget E)).snd < 1) :
    conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E)) ∈
      innerPolyhedron a b := by
  let zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have hpos : 0 < 1 - zStar.snd := sub_pos.mpr hz2
  have hne1 : 1 - zStar.snd ≠ 0 := hpos.ne'
  have hne2 : zStar.snd - 1 ≠ 0 := sub_ne_zero.mpr hz2.ne
  intro i
  have hpol : homogenizedTarget E - zStar ∈ (homogenizedCone a b).polar :=
    (homogenizedCone a b).sub_proj_mem_polar (homogenizedTarget E)
  have hle : inner ℝ (homogenizedGen a b i) (homogenizedTarget E - zStar) ≤ 0 :=
    (ProperCone.mem_polar_iff.mp hpol) (homogenizedGen a b i)
      (homogenizedGen_mem_homogenizedCone a b i)
  rw [prodLp_inner, homogenizedGen_fst, homogenizedGen_snd, WithLp.sub_fst,
    homogenizedTarget_fst, zero_sub, inner_neg_right, WithLp.sub_snd,
    homogenizedTarget_snd] at hle
  rw [conicalLeastNormPoint_def, inner_smul_right,
    show (1 / (zStar.snd - 1)) * inner ℝ (a i) zStar.fst =
      (-inner ℝ (a i) zStar.fst) / (1 - zStar.snd) by field_simp; ring, div_le_iff₀ hpos]
  linarith

/-- `innerPolyhedron a b` is nonempty if and only if the second coordinate of
`(homogenizedCone a b).proj (homogenizedTarget E)` is strictly less than `1`. -/
theorem nonempty_innerPolyhedron_iff_proj_snd_lt_one (a : ι → E) (b : ι → ℝ) :
    (innerPolyhedron a b).Nonempty ↔
      ((homogenizedCone a b).proj (homogenizedTarget E)).snd < 1 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hz2 ↦ ⟨_, conicalLeastNormPoint_mem_of_proj_snd_lt_one a b hz2⟩⟩
  by_contra hnot
  have hz2_eq : ((homogenizedCone a b).proj (homogenizedTarget E)).snd = 1 :=
    le_antisymm (proj_snd_le_one a b) (le_of_not_gt hnot)
  have hdist0 :
      ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2 = 0 := by
    rw [norm_sq_homogenizedTarget_sub_proj, hz2_eq, sub_self]
  have hproj_eq :
      (homogenizedCone a b).proj (homogenizedTarget E) = homogenizedTarget E :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist0))).symm
  have hmem : homogenizedTarget E ∈ homogenizedCone a b :=
    ProperCone.proj_eq_self_iff.mp hproj_eq
  obtain ⟨u, hu, hsum⟩ := mem_homogenizedCone_iff.mp hmem
  let xHat : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, (1 : ℝ))
  have h1 : inner ℝ (homogenizedTarget E) xHat = 1 := by
    simp [xHat]
  have h2 : inner ℝ (∑ i, u i • homogenizedGen a b i) xHat ≤ 0 := by
    rw [sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left, prodLp_inner]
    have hxi : inner ℝ (a i) x + -b i ≤ 0 := by linarith [hx i]
    have hmul : u i * (inner ℝ (a i) x + -b i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hu i) hxi
    simpa [xHat] using hmul
  rw [hsum, h1] at h2
  linarith

/-- `innerPolyhedron a b` is nonempty if and only if `homogenizedTarget E` has strictly positive
squared distance to `homogenizedCone a b`. -/
theorem nonempty_innerPolyhedron_iff_dist_sq_pos (a : ι → E) (b : ι → ℝ) :
    (innerPolyhedron a b).Nonempty ↔
      0 < ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2 := by
  rw [nonempty_innerPolyhedron_iff_proj_snd_lt_one, norm_sq_homogenizedTarget_sub_proj, sub_pos]

/-- `innerPolyhedron a b` is nonempty if and only if `homogenizedTarget E` does not belong to
`homogenizedCone a b`. -/
theorem nonempty_innerPolyhedron_iff_target_notMem (a : ι → E) (b : ι → ℝ) :
    (innerPolyhedron a b).Nonempty ↔ homogenizedTarget E ∉ homogenizedCone a b := by
  rw [nonempty_innerPolyhedron_iff_dist_sq_pos, ← ProperCone.proj_eq_self_iff]
  constructor
  · intro hpos heq
    rw [heq, sub_self, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))

/-- When `innerPolyhedron a b` is nonempty, `conicalLeastNormPoint zStar` belongs to
`innerPolyhedron a b`. -/
theorem conicalLeastNormPoint_mem_innerPolyhedron {a : ι → E} {b : ι → ℝ}
    (hne : (innerPolyhedron a b).Nonempty) :
    conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E)) ∈
      innerPolyhedron a b :=
  conicalLeastNormPoint_mem_of_proj_snd_lt_one a b
    ((nonempty_innerPolyhedron_iff_proj_snd_lt_one a b).mp hne)

/-- Squared norm of `conicalLeastNormPoint zStar` when `innerPolyhedron a b` is nonempty. -/
theorem norm_sq_conicalLeastNormPoint {a : ι → E} {b : ι → ℝ}
    (hne : (innerPolyhedron a b).Nonempty) :
    ‖conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E))‖ ^ 2 =
      ((homogenizedCone a b).proj (homogenizedTarget E)).snd /
        (1 - ((homogenizedCone a b).proj (homogenizedTarget E)).snd) := by
  let zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have hz2 : zStar.snd < 1 := (nonempty_innerPolyhedron_iff_proj_snd_lt_one a b).mp hne
  have hne1 : zStar.snd - 1 ≠ 0 := sub_ne_zero.mpr hz2.ne
  have hne2 : 1 - zStar.snd ≠ 0 := sub_ne_zero.mpr hz2.ne'
  dsimp only [zStar] at hne1 hne2
  rw [conicalLeastNormPoint_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_proj_fst]
  field_simp
  ring

/-- When `innerPolyhedron a b` is nonempty, `conicalLeastNormPoint zStar` coincides with the
Hilbert projection of the origin `0` onto `innerPolyhedron a b`. -/
theorem conicalLeastNormPoint_eq_hilbertProjection_zero {a : ι → E} {b : ι → ℝ}
    (hne : (innerPolyhedron a b).Nonempty) :
    conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E)) =
      GameTheory.hilbertProjection (innerPolyhedron a b) hne
        (isClosed_innerPolyhedron a b).isComplete (convex_innerPolyhedron a b) 0 := by
  let zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have hz2 : zStar.snd < 1 := (nonempty_innerPolyhedron_iff_proj_snd_lt_one a b).mp hne
  have hpos : 0 < 1 - zStar.snd := sub_pos.mpr hz2
  refine (GameTheory.eq_hilbertProjection_iff hne (isClosed_innerPolyhedron a b).isComplete
    (convex_innerPolyhedron a b)).mpr ⟨conicalLeastNormPoint_mem_innerPolyhedron hne, fun y hy ↦ ?_⟩
  obtain ⟨u, hu, hsum⟩ :=
    mem_homogenizedCone_iff.mp ((homogenizedCone a b).proj_mem (homogenizedTarget E))
  let yHat : WithLp 2 (E × ℝ) := WithLp.toLp 2 (y, (1 : ℝ))
  have hyHat_le : inner ℝ zStar yHat ≤ 0 := by
    change inner ℝ ((homogenizedCone a b).proj (homogenizedTarget E)) yHat ≤ 0
    rw [← hsum, sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left, prodLp_inner]
    have hmul : u i * (inner ℝ (a i) y + -b i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hu i) (by linarith [hy i])
    simpa [yHat] using hmul
  have hyHat_eq : inner ℝ zStar yHat = inner ℝ zStar.fst y + zStar.snd := by
    rw [prodLp_inner]
    simp [yHat]
  have hnumer : inner ℝ zStar.fst y + zStar.snd ≤ 0 := hyHat_eq ▸ hyHat_le
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sq_conicalLeastNormPoint hne, conicalLeastNormPoint_def, inner_smul_left,
    RCLike.conj_to_real]
  have hne1 : 1 - zStar.snd ≠ 0 := hpos.ne'
  have hne2 : zStar.snd - 1 ≠ 0 := sub_ne_zero.mpr hz2.ne
  have hrew :
      -(1 / (((homogenizedCone a b).proj (homogenizedTarget E)).snd - 1) *
          inner ℝ ((homogenizedCone a b).proj (homogenizedTarget E)).fst y -
        ((homogenizedCone a b).proj (homogenizedTarget E)).snd /
          (1 - ((homogenizedCone a b).proj (homogenizedTarget E)).snd)) =
        (inner ℝ zStar.fst y + zStar.snd) / (1 - zStar.snd) := by
    dsimp only [zStar] at hne1 hne2 ⊢
    field_simp
    ring
  rw [hrew]
  exact div_nonpos_of_nonpos_of_nonneg hnumer hpos.le

/-- Objective identity `(1 / 2) * (‖conicalLeastNormPoint zStar‖ ^ 2 + 1) =
1 / (2 * ‖homogenizedTarget E - zStar‖ ^ 2)` when `innerPolyhedron a b` is nonempty. -/
theorem half_norm_sq_add_one_conicalLeastNormPoint {a : ι → E} {b : ι → ℝ}
    (hne : (innerPolyhedron a b).Nonempty) :
    (1 / 2 : ℝ) *
        (‖conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E))‖ ^ 2 + 1) =
      1 / (2 * ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2) := by
  let zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have hz2 : zStar.snd < 1 := (nonempty_innerPolyhedron_iff_proj_snd_lt_one a b).mp hne
  have hne1 : 1 - zStar.snd ≠ 0 := sub_ne_zero.mpr hz2.ne'
  have hne2 : zStar.snd - 1 ≠ 0 := sub_ne_zero.mpr hz2.ne
  dsimp only [zStar] at hne1 hne2
  rw [norm_sq_conicalLeastNormPoint hne, norm_sq_homogenizedTarget_sub_proj]
  field_simp
  ring

end ProjectionIdentities

section LagrangianDuality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Homogenized Lagrangian functional
`L(xBar, u, θ) = (1/2) ‖xBar‖^2 + θ (1 - ⟪(0, 1), xBar⟫) + ∑ i, u i * ⟪(a i, -b i), xBar⟫`
for the homogenized least-norm problem. -/
@[expose]
noncomputable def homogenizedLagrangian (a : ι → E) (b : ι → ℝ) (xBar : WithLp 2 (E × ℝ))
    (u : ι → ℝ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖xBar‖ ^ 2 + θ * (1 - inner ℝ (homogenizedTarget E) xBar) +
    ∑ i, u i * inner ℝ (homogenizedGen a b i) xBar

/-- Definitional equality for `PaperLib.Optimization.homogenizedLagrangian`. -/
lemma homogenizedLagrangian_def (a : ι → E) (b : ι → ℝ) (xBar : WithLp 2 (E × ℝ))
    (u : ι → ℝ) (θ : ℝ) :
    homogenizedLagrangian a b xBar u θ =
      (1 / 2 : ℝ) * ‖xBar‖ ^ 2 + θ * (1 - inner ℝ (homogenizedTarget E) xBar) +
        ∑ i, u i * inner ℝ (homogenizedGen a b i) xBar :=
  rfl

private lemma homogenizedLagrangian_eq_add_norm_sq (a : ι → E) (b : ι → ℝ)
    (xBar : WithLp 2 (E × ℝ)) (u : ι → ℝ) (θ : ℝ) :
    homogenizedLagrangian a b xBar u θ =
      (θ - (1 / 2 : ℝ) * ‖θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i‖ ^ 2) +
        (1 / 2 : ℝ) *
          ‖xBar - (θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i)‖ ^ 2 := by
  set w : WithLp 2 (E × ℝ) := θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i
  have hsq : ‖xBar - w‖ ^ 2 = ‖xBar‖ ^ 2 - 2 * inner ℝ xBar w + ‖w‖ ^ 2 :=
    norm_sub_sq_real xBar w
  have hw : inner ℝ xBar w =
      θ * inner ℝ (homogenizedTarget E) xBar -
        ∑ i, u i * inner ℝ (homogenizedGen a b i) xBar := by
    rw [real_inner_comm, inner_sub_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  rw [homogenizedLagrangian_def, hsq, hw]
  ring

/-- For any multipliers `(u, θ)`, the homogenized Lagrangian `homogenizedLagrangian a b · u θ`
attains its global minimum over `Set.univ` at
`θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i`. -/
theorem isMinOn_homogenizedLagrangian_univ (a : ι → E) (b : ι → ℝ) (u : ι → ℝ) (θ : ℝ) :
    IsMinOn (fun xBar ↦ homogenizedLagrangian a b xBar u θ) Set.univ
      (θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i) := by
  intro y _
  change homogenizedLagrangian a b
      (θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i) u θ ≤
    homogenizedLagrangian a b y u θ
  rw [homogenizedLagrangian_eq_add_norm_sq, homogenizedLagrangian_eq_add_norm_sq, sub_self,
    norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

/-- Closed-form unconstrained infimum of the homogenized Lagrangian over `Set.univ`. -/
theorem sInf_homogenizedLagrangian_eq (a : ι → E) (b : ι → ℝ) (u : ι → ℝ) (θ : ℝ) :
    sInf ((fun xBar ↦ homogenizedLagrangian a b xBar u θ) '' Set.univ) =
      θ - (1 / 2 : ℝ) * ‖θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i‖ ^ 2 := by
  let w : WithLp 2 (E × ℝ) := θ • homogenizedTarget E - ∑ i, u i • homogenizedGen a b i
  have hleast :
      IsLeast ((fun xBar ↦ homogenizedLagrangian a b xBar u θ) '' Set.univ)
        (homogenizedLagrangian a b w u θ) :=
    ⟨⟨w, Set.mem_univ w, rfl⟩,
      fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ isMinOn_homogenizedLagrangian_univ a b u θ hy⟩
  rw [hleast.csInf_eq, homogenizedLagrangian_eq_add_norm_sq, sub_self, norm_zero]
  simp

variable [FiniteDimensional ℝ E]

/-- Value equality between the primal homogenized least-norm infimum over a nonempty
`innerPolyhedron a b` and `1 / (2 * ‖homogenizedTarget E - zStar‖ ^ 2)`. -/
theorem sInf_innerPolyhedron_eq_inv_dist_sq (a : ι → E) (b : ι → ℝ)
    (hne : (innerPolyhedron a b).Nonempty) :
    sInf ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) '' innerPolyhedron a b) =
      1 / (2 * ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2) := by
  set xStar := conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E))
  have hleast :
      IsLeast ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) '' innerPolyhedron a b)
        ((1 / 2 : ℝ) * (‖xStar‖ ^ 2 + 1)) := by
    refine ⟨⟨xStar, conicalLeastNormPoint_mem_innerPolyhedron hne, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hproj : xStar =
        GameTheory.hilbertProjection (innerPolyhedron a b) hne
          (isClosed_innerPolyhedron a b).isComplete (convex_innerPolyhedron a b) 0 :=
      conicalLeastNormPoint_eq_hilbertProjection_zero hne
    have hdist : ‖0 - xStar‖ ≤ ‖0 - x‖ := by
      rw [hproj, GameTheory.norm_sub_hilbertProjection_eq_iInf]
      have hbdd : BddBelow (Set.range fun w : ↥(innerPolyhedron a b) ↦ ‖0 - w.val‖) :=
        ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
      exact ciInf_le hbdd ⟨x, hx⟩
    rw [zero_sub, zero_sub, norm_neg, norm_neg] at hdist
    have hsq : ‖xStar‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg xStar, norm_nonneg x]) hdist
    linarith
  rw [hleast.csInf_eq, half_norm_sq_add_one_conicalLeastNormPoint hne]

/-- Value equality between the homogenized Lagrangian dual supremum and
`1 / (2 * ‖homogenizedTarget E - zStar‖ ^ 2)` when `innerPolyhedron a b` is nonempty. -/
theorem sSup_homogenizedLagrangian_eq_inv_dist_sq (a : ι → E) (b : ι → ℝ)
    (hne : (innerPolyhedron a b).Nonempty) :
    sSup {v | ∃ (u : ι → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
        v = sInf ((fun xBar ↦ homogenizedLagrangian a b xBar u θ) '' Set.univ)} =
      1 / (2 * ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2) := by
  let dualSet : Set ℝ :=
    {v | ∃ (u : ι → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
      v = sInf ((fun xBar ↦ homogenizedLagrangian a b xBar u θ) '' Set.univ)}
  have hdual_iff : ∀ v : ℝ, v ∈ dualSet ↔
      ∃ z ∈ homogenizedCone a b, ∃ θ : ℝ,
        v = θ - (1 / 2 : ℝ) * ‖θ • homogenizedTarget E - z‖ ^ 2 := by
    intro v
    simp only [dualSet, Set.mem_ofPred_eq, sInf_homogenizedLagrangian_eq]
    constructor
    · rintro ⟨u, hu, θ, rfl⟩
      exact ⟨∑ i, u i • homogenizedGen a b i,
        mem_homogenizedCone_iff.mpr ⟨u, hu, rfl⟩, θ, rfl⟩
    · rintro ⟨z, hz, θ, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_homogenizedCone_iff.mp hz
      exact ⟨u, hu, θ, rfl⟩
  set zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  set d2 := ‖homogenizedTarget E - zStar‖ ^ 2
  have hd2 : 0 < d2 := (nonempty_innerPolyhedron_iff_dist_sq_pos a b).mp hne
  have hgreat : IsGreatest dualSet (1 / (2 * d2)) := by
    refine ⟨(hdual_iff _).mpr ?_, fun v hv ↦ ?_⟩
    · refine ⟨(1 / d2) • zStar,
        (homogenizedCone a b).smul_mem ((homogenizedCone a b).proj_mem _) (by positivity),
        1 / d2, ?_⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      change 1 / (2 * d2) = 1 / d2 - (1 / 2 : ℝ) * ((1 / d2) ^ 2 * d2)
      have hd2_ne : d2 ≠ 0 := hd2.ne'
      field_simp
      ring
    · obtain ⟨z, hz, θ, rfl⟩ := (hdual_iff v).mp hv
      rcases le_or_gt θ 0 with hθ | hθ
      · have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖θ • homogenizedTarget E - z‖ ^ 2 := by positivity
        have hopt : 0 ≤ 1 / (2 * d2) := by positivity
        linarith
      · have hy_mem : θ⁻¹ • z ∈ homogenizedCone a b :=
          (homogenizedCone a b).smul_mem hz (inv_nonneg.mpr hθ.le)
        have hproj_le : d2 ≤ ‖homogenizedTarget E - θ⁻¹ • z‖ ^ 2 := by
          have horth :
              inner ℝ (homogenizedTarget E - zStar) (θ⁻¹ • z - zStar) ≤ 0 :=
            (homogenizedCone a b).inner_sub_proj_le_zero hy_mem
          have hsplit : homogenizedTarget E - θ⁻¹ • z =
              (homogenizedTarget E - zStar) - (θ⁻¹ • z - zStar) := by
            abel
          rw [hsplit, norm_sub_sq_real]
          nlinarith [sq_nonneg ‖θ⁻¹ • z - zStar‖]
        have hscale :
            θ • homogenizedTarget E - z = θ • (homogenizedTarget E - θ⁻¹ • z) := by
          rw [smul_sub, smul_inv_smul₀ hθ.ne']
        rw [hscale, norm_smul, Real.norm_of_nonneg hθ.le, mul_pow]
        have hquad :
            θ - (1 / 2 : ℝ) * (θ ^ 2 * ‖homogenizedTarget E - θ⁻¹ • z‖ ^ 2) ≤
              θ - (1 / 2 : ℝ) * (θ ^ 2 * d2) := by
          nlinarith [sq_nonneg θ]
        have hdiff : 0 ≤ 1 / (2 * d2) - (θ - (1 / 2 : ℝ) * (θ ^ 2 * d2)) := by
          have hd2_ne : d2 ≠ 0 := hd2.ne'
          have hrew : 1 / (2 * d2) - (θ - (1 / 2 : ℝ) * (θ ^ 2 * d2)) =
              (1 - θ * d2) ^ 2 / (2 * d2) := by
            field_simp
            ring
          rw [hrew]
          positivity
        linarith
  exact hgreat.csSup_eq

/-- **Homogenized saddle-point strong duality**: when `innerPolyhedron a b` is nonempty, the primal
least-norm infimum `sInf ((fun x ↦ (1 / 2) * (‖x‖ ^ 2 + 1)) '' innerPolyhedron a b)` equals the
Lagrangian dual supremum over `u ≥ 0` and `θ : ℝ` (and both equal
`1 / (2 * ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2)`). -/
theorem saddlePoint_duality_homogenized (a : ι → E) (b : ι → ℝ)
    (hne : (innerPolyhedron a b).Nonempty) :
    sInf ((fun x : E ↦ (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1)) '' innerPolyhedron a b) =
      sSup {v | ∃ (u : ι → ℝ) (_ : ∀ i, 0 ≤ u i) (θ : ℝ),
        v = sInf ((fun xBar ↦ homogenizedLagrangian a b xBar u θ) '' Set.univ)} :=
  (sInf_innerPolyhedron_eq_inv_dist_sq a b hne).trans
    (sSup_homogenizedLagrangian_eq_inv_dist_sq a b hne).symm

/-- Primal-dual homogenized KKT recovery identity: when `innerPolyhedron a b` is nonempty,
`(conicalLeastNormPoint zStar, 1)` equals
`(1 / ‖homogenizedTarget E - zStar‖ ^ 2) • (homogenizedTarget E - zStar)`. -/
theorem primalHomogenized_eq_thetaStar_smul_target_sub_proj {a : ι → E} {b : ι → ℝ}
    (hne : (innerPolyhedron a b).Nonempty) :
    WithLp.toLp 2
        (conicalLeastNormPoint ((homogenizedCone a b).proj (homogenizedTarget E)), (1 : ℝ)) =
      (1 / ‖homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)‖ ^ 2) •
        (homogenizedTarget E - (homogenizedCone a b).proj (homogenizedTarget E)) := by
  let zStar := (homogenizedCone a b).proj (homogenizedTarget E)
  have hz2 : zStar.snd < 1 := (nonempty_innerPolyhedron_iff_proj_snd_lt_one a b).mp hne
  have hne1 : 1 - zStar.snd ≠ 0 := sub_ne_zero.mpr hz2.ne'
  have hne2 : zStar.snd - 1 ≠ 0 := sub_ne_zero.mpr hz2.ne
  rw [norm_sq_homogenizedTarget_sub_proj]
  apply (WithLp.equiv 2 (E × ℝ)).injective
  ext
  · change (1 / (zStar.snd - 1)) • zStar.fst = (1 / (1 - zStar.snd)) • (0 - zStar.fst)
    rw [zero_sub, smul_neg, ← neg_smul]
    congr 1
    field_simp
    ring
  · change (1 : ℝ) = (1 / (1 - zStar.snd)) * (1 - zStar.snd)
    exact (one_div_mul_cancel hne1).symm

end LagrangianDuality

end HomogenizedCone

/-! ### 3. Exact finite-threshold projection equivalence and conical LP recovery -/

section FiniteThresholdConicalLP

/-- **Exact finite-threshold projection theorem**: if `xStar` is the unique minimizer of
`inner ℝ c ·` over a finite-constraint polyhedron `innerPolyhedron a b` in a finite-dimensional
real inner product space `E`, then for any `x0 : E` there exists `θc > 0` such that the Hilbert
projection of `x0 - θ • c` onto `innerPolyhedron a b` equals `xStar` for all `θ ≥ θc`. -/
theorem exists_pos_forall_ge_hilbertProjection_eq_of_unique_min {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (a : ι → E) (b : ι → ℝ) {c xStar : E} (hxStar : xStar ∈ innerPolyhedron a b)
    (huniq : ∀ x ∈ innerPolyhedron a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x)
    (x0 : E) :
    ∃ θc > (0 : ℝ), ∀ θ ≥ θc,
      GameTheory.hilbertProjection (innerPolyhedron a b) ⟨xStar, hxStar⟩
        (isClosed_innerPolyhedron a b).isComplete (convex_innerPolyhedron a b)
        (x0 - θ • c) = xStar := by
  classical
  let _ := Fintype.ofFinite ι
  let I : Type _ := {i : ι // inner ℝ (a i) xStar = b i}
  let Kact : ProperCone ℝ E := ProperCone.fgSpan (fun i : I ↦ a i.val)
  have hdual_pos : ∀ d ∈ ProperCone.innerDual (Kact : Set E), d ≠ 0 → 0 < inner ℝ (-c) d := by
    intro d hd hd0
    rw [ProperCone.mem_innerDual_fgSpan_iff] at hd
    have hmem_ev : ∀ i : ι, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        inner ℝ (a i) (xStar - t • d) ≤ b i := by
      intro i
      by_cases hi : inner ℝ (a i) xStar = b i
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        have hdi : 0 ≤ inner ℝ (a i) d := hd ⟨i, hi⟩
        rw [inner_sub_right, inner_smul_right, hi]
        nlinarith
      · have hlt : inner ℝ (a i) xStar < b i := lt_of_le_of_ne (hxStar i) hi
        have hcont : Continuous (fun t : ℝ ↦ inner ℝ (a i) (xStar - t • d)) := by fun_prop
        have hev : ∀ᶠ t in nhds (0 : ℝ), inner ℝ (a i) (xStar - t • d) < b i :=
          hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
        exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
    have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < t ∧ ∀ i : ι, inner ℝ (a i) (xStar - t • d) ≤ b i :=
      Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.mpr hmem_ev)
    obtain ⟨t, ht_pos, ht_mem⟩ := hall.exists
    have hne : xStar - t • d ≠ xStar := by
      intro heq
      have htd : t • d = 0 := sub_eq_zero.mp (by simpa using heq)
      rcases smul_eq_zero.mp htd with h0 | h0
      · exact ht_pos.ne' h0
      · exact hd0 h0
    have hlt := huniq (xStar - t • d) ht_mem hne
    rw [inner_sub_right, inner_smul_right] at hlt
    have hprod : 0 < t * (-inner ℝ c d) := by linarith
    rw [inner_neg_left]
    exact pos_of_mul_pos_right hprod ht_pos.le
  have hint : -c ∈ interior (Kact : Set E) :=
    ProperCone.mem_interior_iff_forall_innerDual_pos.mpr hdual_pos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let eps : ℝ := r / (‖x0 - xStar‖ + 1)
  have heps : 0 < eps := div_pos hr (by positivity)
  have hpert : -c + eps • (x0 - xStar) ∈ Kact := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg heps.le]
    have hlt : eps * ‖x0 - xStar‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hlt
  refine ⟨1 / eps, one_div_pos.mpr heps, fun θ hθ ↦ ?_⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le (one_div_pos.mpr heps) hθ
  let s : ℝ := (θ * eps)⁻¹
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact (div_le_iff₀ heps).mp hθ
  have hconv_mem : -c + θ⁻¹ • (x0 - xStar) ∈ Kact := by
    have hcomb : -c + θ⁻¹ • (x0 - xStar) =
        (1 - s) • (-c) + s • (-c + eps • (x0 - xStar)) := by
      rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      congr 1
      dsimp only [s]
      field_simp [heps.ne']
    rw [hcomb]
    exact Kact.convex (interior_subset hint) hpert (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have hv_mem : (x0 - θ • c) - xStar ∈ Kact := by
    have hv_eq : (x0 - θ • c) - xStar = θ • (-c + θ⁻¹ • (x0 - xStar)) := by
      rw [smul_add, smul_neg, smul_inv_smul₀ hθ_pos.ne']
      abel
    rw [hv_eq]
    exact Kact.smul_mem hconv_mem hθ_pos.le
  obtain ⟨lam, hlam, hsum⟩ := ProperCone.mem_fgSpan_iff.mp hv_mem
  symm
  refine (GameTheory.eq_hilbertProjection_iff ⟨xStar, hxStar⟩
    (isClosed_innerPolyhedron a b).isComplete (convex_innerPolyhedron a b)).mpr
    ⟨hxStar, fun y hy ↦ ?_⟩
  rw [← hsum, sum_inner]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_right, i.property]
  exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hy i.val))

/-- Shifted right-hand side `b i - inner ℝ (a i) (x0 - θ • c)` translating the origin to
`x0 - θ • c`. -/
@[expose]
def shiftedRhs {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) (x0 c : E) (θ : ℝ) (i : ι) : ℝ :=
  b i - inner ℝ (a i) (x0 - θ • c)

/-- Definitional equality for `PaperLib.Optimization.shiftedRhs`. -/
lemma shiftedRhs_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (b : ι → ℝ) (x0 c : E) (θ : ℝ) (i : ι) :
    shiftedRhs a b x0 c θ i = b i - inner ℝ (a i) (x0 - θ • c) :=
  rfl

/-- Membership in the shifted polyhedron `innerPolyhedron a (shiftedRhs a b x0 c θ)` holds if
and only if `w + (x0 - θ • c) ∈ innerPolyhedron a b`. -/
lemma mem_shiftedPolyhedron_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ι → E} {b : ι → ℝ} {x0 c : E} {θ : ℝ} {w : E} :
    w ∈ innerPolyhedron a (shiftedRhs a b x0 c θ) ↔
      w + (x0 - θ • c) ∈ innerPolyhedron a b := by
  simp only [mem_innerPolyhedron_iff, shiftedRhs_def, inner_add_right]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nonemptiness of `innerPolyhedron a (shiftedRhs a b x0 c θ)` is equivalent to nonemptiness of
`innerPolyhedron a b`. -/
lemma nonempty_shiftedPolyhedron_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ι → E) (b : ι → ℝ) (x0 c : E) (θ : ℝ) :
    (innerPolyhedron a (shiftedRhs a b x0 c θ)).Nonempty ↔ (innerPolyhedron a b).Nonempty :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w + (x0 - θ • c), mem_shiftedPolyhedron_iff.mp hw⟩,
    fun ⟨x, hx⟩ ↦ ⟨x - (x0 - θ • c), mem_shiftedPolyhedron_iff.mpr (by simpa using hx)⟩⟩

/-- Translates the Hilbert projection of `x0 - θ • c` onto `innerPolyhedron a b` to the Hilbert
projection of `0` onto `innerPolyhedron a (shiftedRhs a b x0 c θ)` plus `x0 - θ • c`. -/
theorem hilbertProjection_sub_smul_eq_add {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : ι → E) (b : ι → ℝ)
    (hne : (innerPolyhedron a b).Nonempty) (x0 c : E) (θ : ℝ) :
    GameTheory.hilbertProjection (innerPolyhedron a b) hne
        (isClosed_innerPolyhedron a b).isComplete (convex_innerPolyhedron a b)
        (x0 - θ • c) =
      GameTheory.hilbertProjection (innerPolyhedron a (shiftedRhs a b x0 c θ))
        ((nonempty_shiftedPolyhedron_iff a b x0 c θ).mpr hne)
        (isClosed_innerPolyhedron a (shiftedRhs a b x0 c θ)).isComplete
        (convex_innerPolyhedron a (shiftedRhs a b x0 c θ)) 0 + (x0 - θ • c) := by
  set hneShift := (nonempty_shiftedPolyhedron_iff a b x0 c θ).mpr hne
  set wStar := GameTheory.hilbertProjection (innerPolyhedron a (shiftedRhs a b x0 c θ))
    hneShift (isClosed_innerPolyhedron a (shiftedRhs a b x0 c θ)).isComplete
    (convex_innerPolyhedron a (shiftedRhs a b x0 c θ)) 0
  symm
  refine (GameTheory.eq_hilbertProjection_iff hne (isClosed_innerPolyhedron a b).isComplete
    (convex_innerPolyhedron a b)).mpr ?_
  refine ⟨mem_shiftedPolyhedron_iff.mp (GameTheory.hilbertProjection_mem _ hneShift _ _ 0),
    fun y hy ↦ ?_⟩
  have hyShift : y - (x0 - θ • c) ∈ innerPolyhedron a (shiftedRhs a b x0 c θ) :=
    mem_shiftedPolyhedron_iff.mpr (by simpa using hy)
  have hvi := GameTheory.inner_hilbertProjection_le_zero hneShift
    (isClosed_innerPolyhedron a (shiftedRhs a b x0 c θ)).isComplete
    (convex_innerPolyhedron a (shiftedRhs a b x0 c θ)) 0 hyShift
  have h1 : (x0 - θ • c) - (wStar + (x0 - θ • c)) = 0 - wStar := by abel
  have h2 : y - (wStar + (x0 - θ • c)) = (y - (x0 - θ • c)) - wStar := by abel
  rw [h1, h2]
  exact hvi

/-- **Exact conical LP recovery**: if `xStar` is the unique minimizer of `inner ℝ c ·` on
`innerPolyhedron a b` and `x0 : E`, then there exists `θc > 0` such that for all `θ ≥ θc`,
the conical projection `zStar := (homogenizedCone a (shiftedRhs a b x0 c θ)).proj
(homogenizedTarget E)` satisfies `zStar.snd < 1` and
`conicalLeastNormPoint zStar + (x0 - θ • c) = xStar`. -/
theorem conicalLP_exact_recovery {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (a : ι → E) (b : ι → ℝ) {c xStar : E} (hxStar : xStar ∈ innerPolyhedron a b)
    (huniq : ∀ x ∈ innerPolyhedron a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x)
    (x0 : E) :
    ∃ θc > (0 : ℝ), ∀ θ ≥ θc,
      let zStar := (homogenizedCone a (shiftedRhs a b x0 c θ)).proj (homogenizedTarget E)
      zStar.snd < 1 ∧ conicalLeastNormPoint zStar + (x0 - θ • c) = xStar := by
  obtain ⟨θc, hθc, hproj⟩ :=
    exists_pos_forall_ge_hilbertProjection_eq_of_unique_min a b hxStar huniq x0
  refine ⟨θc, hθc, fun θ hθ ↦ ?_⟩
  have hne : (innerPolyhedron a b).Nonempty := ⟨xStar, hxStar⟩
  have hneShift : (innerPolyhedron a (shiftedRhs a b x0 c θ)).Nonempty :=
    (nonempty_shiftedPolyhedron_iff a b x0 c θ).mpr hne
  refine ⟨(nonempty_innerPolyhedron_iff_proj_snd_lt_one a _).mp hneShift, ?_⟩
  rw [conicalLeastNormPoint_eq_hilbertProjection_zero hneShift,
    ← hilbertProjection_sub_smul_eq_add a b hne x0 c θ, hproj θ hθ]

end FiniteThresholdConicalLP

/-! ### 4. Non-polyhedral counterexample -/

section ConcreteWitnesses

/-- Non-polyhedral counterexample on `C = {(x₀, x₁) | x₀ ^ 2 ≤ x₁} ⊆ EuclideanSpace ℝ (Fin 2)`:
`xStar = 0` is the unique minimizer of `inner ℝ c ·` on `C`, yet for every `θ : ℝ` the Hilbert
projection of `x0 - θ • c` onto `C` differs from `xStar`. -/
theorem exists_parabola_unique_min_not_finite_penalty :
    ∃ (hne : ({x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1}).Nonempty)
      (hcomp : IsComplete {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1})
      (hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1})
      (c xStar x0 : EuclideanSpace ℝ (Fin 2)),
      xStar ∈ ({x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1}) ∧
      (∀ x ∈ ({x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1}),
        x ≠ xStar → inner ℝ c xStar < inner ℝ c x) ∧
      ∀ θ : ℝ, GameTheory.hilbertProjection
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 ≤ x 1} hne hcomp hconv
        (x0 - θ • c) ≠ xStar := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ^ 2 ≤ x 1}
  have hne : C.Nonempty := ⟨0, by simp [C]⟩
  have hclosed : IsClosed C := by
    have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 _ 0
    have hcont1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 _ 1
    exact isClosed_le (hcont0.pow 2) hcont1
  have hconv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    simp only [C, Set.mem_ofPred_eq] at hx hy ⊢
    have h0 : (u • x + v • y) 0 = u * x 0 + v * y 0 := by simp
    have h1 : (u • x + v • y) 1 = u * x 1 + v * y 1 := by simp
    rw [h0, h1]
    have hsq : (u * x 0 + v * y 0) ^ 2 ≤ u * x 0 ^ 2 + v * y 0 ^ 2 := by
      have hdiff : u * x 0 ^ 2 + v * y 0 ^ 2 - (u * x 0 + v * y 0) ^ 2 =
          u * v * (x 0 - y 0) ^ 2 := by
        calc u * x 0 ^ 2 + v * y 0 ^ 2 - (u * x 0 + v * y 0) ^ 2
            = u * (1 - u) * x 0 ^ 2 + v * (1 - v) * y 0 ^ 2 - 2 * u * v * x 0 * y 0 := by ring
          _ = u * v * x 0 ^ 2 + v * u * y 0 ^ 2 - 2 * u * v * x 0 * y 0 := by
              rw [show 1 - u = v by linarith, show 1 - v = u by linarith]
          _ = u * v * (x 0 - y 0) ^ 2 := by ring
      nlinarith [mul_nonneg hu hv, sq_nonneg (x 0 - y 0)]
    nlinarith
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxStar : xStar ∈ C := by simp [C, xStar]
  have huniq : ∀ x ∈ C, x ≠ xStar → inner ℝ c xStar < inner ℝ c x := by
    intro x hx hne0
    simp only [C, Set.mem_ofPred_eq] at hx
    have hcx : inner ℝ c x = x 1 := by
      simp [c, PiLp.inner_apply, Fin.sum_univ_two]
    have hc0 : inner ℝ c xStar = 0 := by simp [xStar]
    rw [hc0, hcx]
    by_contra hle
    have hx1 : x 1 = 0 := le_antisymm (le_of_not_gt hle) (le_trans (sq_nonneg (x 0)) hx)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (hx1 ▸ hx) (sq_nonneg (x 0)))
    apply hne0
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext k
    fin_cases k <;> simp [xStar, hx0, hx1]
  refine ⟨hne, hclosed.isComplete, hconv, c, xStar, x0, hxStar, huniq, fun θ hproj ↦ ?_⟩
  let eps : ℝ := 1 / (2 * max θ 1)
  have hmax : 1 ≤ max θ 1 := le_max_right θ 1
  have heps : 0 < eps := by positivity
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eps, eps ^ 2]
  have hyC : y ∈ C := by simp [C, y]
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv
    (x0 - θ • c) hyC
  rw [hproj] at hvi
  have hinner : inner ℝ ((x0 - θ • c) - xStar) (y - xStar) = eps * (1 - θ * eps) := by
    simp [x0, c, xStar, y, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hθeps : θ * eps ≤ 1 / 2 := by
    have hθle : θ ≤ max θ 1 := le_max_left θ 1
    calc θ * eps = θ / (2 * max θ 1) := by simp [eps, div_eq_mul_inv]
      _ ≤ (max θ 1) / (2 * max θ 1) := by gcongr
      _ = 1 / 2 := by
        have hm : max θ 1 ≠ 0 := by linarith
        field_simp
  have hpos : 0 < eps * (1 - θ * eps) := by nlinarith
  linarith

end ConcreteWitnesses

end PaperLib.Optimization
