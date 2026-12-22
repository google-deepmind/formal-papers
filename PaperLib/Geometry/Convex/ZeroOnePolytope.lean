module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Zero-One Polytopes and Linear Inequality Systems

A compact convex polytope $P \subseteq \mathbb{R}^\iota$ is a **0/1 polytope** if every extreme
point of $P$ has all coordinates in $\{0, 1\}$. Every 0/1 polytope is contained in the unit
hypercube $[0, 1]^\iota$, and conversely every binary vector lying in a subset of $[0, 1]^\iota$
is an extreme point of that subset. Consequently, the extreme points of a 0/1 polytope $P$ are
precisely its binary points $P \cap \{0, 1\}^\iota$, in bijection with Boolean vectors
$b : \iota \to \mathrm{Bool}$ whose 0/1 embedding belongs to $P$.

We also link bounded rational linear inequality systems $\{x \in \mathbb{R}^n \mid A x \le b\}$
to `TauCeti.IsConvexPolyhedron` and finite convex hulls via the Minkowski–Weyl theorem.

## Main definitions

* `PaperLib.IsZeroOneVec`: vectors in $\mathbb{R}^\iota$ with every coordinate equal to $0$ or $1$.
* `PaperLib.zeroOnePoint`: embedding $(\iota \to \mathrm{Bool}) \to (\iota \to \mathbb{R})$ mapping
  `false` to $0$ and `true` to $1$.
* `PaperLib.unitCube`: the unit hypercube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$.
* `PaperLib.IsZeroOnePolytope`: a compact convex polytope (convex hull of a finite set) all of
  whose extreme points satisfy `IsZeroOneVec`.
* `PaperLib.linearPolyhedron`: the solution set $\{x \in \mathbb{R}^n \mid A x \le b\}$ of a
  rational linear inequality system.

## Main results

* `PaperLib.mem_extremePoints_of_subset_unitCube`: every 0/1 point in a subset of $[0, 1]^\iota$
  is an extreme point of that subset.
* `PaperLib.IsZeroOnePolytope.subset_unitCube`: every 0/1 polytope is contained in $[0, 1]^\iota$.
* `PaperLib.IsZeroOnePolytope.extremePoints_eq`: for a 0/1 polytope $P$,
  `P.extremePoints ℝ = {x ∈ P | IsZeroOneVec x}`.
* `PaperLib.IsZeroOnePolytope.ncard_extremePoints_eq_card_filter`: the number of vertices
  `Nat.card (P.extremePoints ℝ)` of a 0/1 polytope equals the number of Boolean vectors whose
  `zeroOnePoint` lies in $P$.
* `PaperLib.isPolytope_linearPolyhedron_of_isBounded`: every bounded rational linear polyhedron
  in $\mathbb{R}^n$ is a compact convex polytope (convex hull of a finite set).

## References

* Günter M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics, Vol. 152,
  Springer, 1995, ISBN 978-0-387-94365-7, Chapter 0 & Chapter 2.
-/

public section

namespace PaperLib

open Set Finset
open scoped BigOperators

section UnitCube

variable {ι : Type*}

/-- A vector `x : ι → ℝ` is a **0/1 vector** if every coordinate is `0` or `1`. -/
@[expose] def IsZeroOneVec (x : ι → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Embed a Boolean vector `b : ι → Bool` into `ι → ℝ` by sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] def zeroOnePoint (b : ι → Bool) : ι → ℝ :=
  fun i => if b i then 1 else 0

@[simp]
theorem zeroOnePoint_apply (b : ι → Bool) (i : ι) :
    zeroOnePoint b i = if b i then 1 else 0 := rfl

theorem isZeroOneVec_zeroOnePoint (b : ι → Bool) : IsZeroOneVec (zeroOnePoint b) := by
  intro i
  cases b i <;> simp [zeroOnePoint]

theorem zeroOnePoint_injective : Function.Injective (zeroOnePoint (ι := ι)) := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp [zeroOnePoint, h₁, h₂] at hi ⊢

theorem exists_eq_zeroOnePoint {x : ι → ℝ} (hx : IsZeroOneVec x) :
    ∃ b : ι → Bool, zeroOnePoint b = x := by
  classical
  refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
  rcases hx i with h0 | h1
  · simp [zeroOnePoint, h0]
  · simp [zeroOnePoint, h1]

/-- The **unit hypercube** `[0, 1]^ι` in `ι → ℝ`. -/
@[expose] def unitCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

theorem mem_unitCube_iff {x : ι → ℝ} :
    x ∈ unitCube ι ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

theorem isZeroOneVec_mem_unitCube {x : ι → ℝ} (hx : IsZeroOneVec x) :
    x ∈ unitCube ι := by
  intro i
  rcases hx i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem zeroOnePoint_mem_unitCube (b : ι → Bool) : zeroOnePoint b ∈ unitCube ι :=
  isZeroOneVec_mem_unitCube (isZeroOneVec_zeroOnePoint b)

theorem convex_unitCube (ι : Type*) : Convex ℝ (unitCube ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxi := hx i
  have hyi := hy i
  exact ⟨by nlinarith, by nlinarith⟩

theorem isBounded_unitCube [Finite ι] : Bornology.IsBounded (unitCube ι) := by
  cases nonempty_fintype ι
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hx i).1], (hx i).2⟩

/-- Every 0/1 vector belonging to a subset `P ⊆ [0, 1]^ι` is an extreme point of `P`. -/
theorem mem_extremePoints_of_subset_unitCube {P : Set (ι → ℝ)} (hsub : P ⊆ unitCube ι)
    {x : ι → ℝ} (hxP : x ∈ P) (hx01 : IsZeroOneVec x) :
    x ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hxP, fun y hy z hz hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  funext i
  have hyi := hsub hy i
  have hzi := hsub hz i
  have hci : a * y i + b * z i = x i := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb i
  rcases hx01 i with h0 | h1
  · nlinarith
  · nlinarith

end UnitCube

section ZeroOnePolytope

variable {ι : Type*}

/-- A set `P ⊆ (ι → ℝ)` is a **0/1 polytope** if it is a compact convex polytope
(convex hull of a finite set) and every extreme point of `P` is a 0/1 vector. -/
@[expose] def IsZeroOnePolytope (P : Set (ι → ℝ)) : Prop :=
  (∃ S : Finset (ι → ℝ), P = convexHull ℝ (S : Set (ι → ℝ))) ∧
    ∀ x ∈ P.extremePoints ℝ, IsZeroOneVec x

theorem isZeroOnePolytope_empty : IsZeroOnePolytope (∅ : Set (ι → ℝ)) :=
  ⟨⟨∅, by simp⟩, by simp⟩

/-- Every 0/1 polytope is contained in the unit hypercube `[0, 1]^ι`. -/
theorem IsZeroOnePolytope.subset_unitCube [Finite ι] {P : Set (ι → ℝ)} (hP : IsZeroOnePolytope P) :
    P ⊆ unitCube ι := by
  obtain ⟨S, rfl⟩ := hP.1
  have hK : IsCompact (convexHull ℝ (S : Set (ι → ℝ))) :=
    S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcl : IsClosed (unitCube ι) := by
    have hEq : unitCube ι = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} ∩ {x : ι → ℝ | x i ≤ 1} := by
      ext x; simp [unitCube]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  rw [← closure_convexHull_extremePoints hK (convex_convexHull ℝ _)]
  exact closure_minimal
    (convexHull_min (fun x hx => isZeroOneVec_mem_unitCube (hP.2 x hx)) (convex_unitCube ι)) hcl

/-- The extreme points of a 0/1 polytope `P` are precisely the 0/1 vectors lying in `P`. -/
theorem IsZeroOnePolytope.extremePoints_eq [Finite ι] {P : Set (ι → ℝ)} (hP : IsZeroOnePolytope P) :
    P.extremePoints ℝ = {x ∈ P | IsZeroOneVec x} := by
  ext x
  refine ⟨fun hx => ⟨mem_extremePoints.1 hx |>.1, hP.2 x hx⟩, fun ⟨hxP, hx01⟩ => ?_⟩
  exact mem_extremePoints_of_subset_unitCube hP.subset_unitCube hxP hx01

/-- The extreme points of a 0/1 polytope `P` are the images under `zeroOnePoint` of Boolean
assignments whose `zeroOnePoint` lies in `P`. -/
theorem IsZeroOnePolytope.extremePoints_eq_image_zeroOnePoint [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsZeroOnePolytope P) :
    P.extremePoints ℝ = zeroOnePoint '' {b : ι → Bool | zeroOnePoint b ∈ P} := by
  rw [hP.extremePoints_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hxP, hx01⟩ => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := exists_eq_zeroOnePoint hx01
    exact ⟨b, hxP, rfl⟩
  · rintro ⟨b, hbP, rfl⟩
    exact ⟨hbP, isZeroOneVec_zeroOnePoint b⟩

/-- The vertex count `Nat.card (P.extremePoints ℝ)` of a 0/1 polytope `P` equals the number of
Boolean vectors `b : ι → Bool` with `zeroOnePoint b ∈ P`. -/
theorem IsZeroOnePolytope.ncard_extremePoints_eq_card_filter [Fintype ι] [DecidableEq ι]
    {P : Set (ι → ℝ)}
    (hP : IsZeroOnePolytope P) [DecidablePred fun b : ι → Bool => zeroOnePoint b ∈ P] :
    Nat.card (P.extremePoints ℝ) =
      (Finset.univ.filter fun b : ι → Bool => zeroOnePoint b ∈ P).card := by
  rw [hP.extremePoints_eq_image_zeroOnePoint]
  have hcoe : ({b : ι → Bool | zeroOnePoint b ∈ P} : Set (ι → Bool)) =
      ↑(Finset.univ.filter fun b : ι → Bool => zeroOnePoint b ∈ P) := by
    ext b
    simp
  rw [hcoe, ← Finset.coe_image, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ zeroOnePoint_injective]

end ZeroOnePolytope

section LinearPolyhedron

/-- The polyhedron $\{x \in \mathbb{R}^n \mid A x \le b\}$ defined by an $m \times n$ rational
matrix $A$ and rational right-hand side vector $b$. -/
@[expose] def linearPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, ∑ j : Fin n, (A i j : ℝ) * x j ≤ (b i : ℝ)}

/-- Membership in `linearPolyhedron A b` holds iff every row inequality is satisfied. -/
theorem mem_linearPolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {x : Fin n → ℝ} :
    x ∈ linearPolyhedron A b ↔ ∀ i : Fin m, ∑ j : Fin n, (A i j : ℝ) * x j ≤ (b i : ℝ) :=
  Iff.rfl

theorem convex_linearPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Convex ℝ (linearPolyhedron A b) := by
  intro x hx y hy u v hu hv huv i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ j : Fin n, (A i j : ℝ) * (u * x j + v * y j)) =
        u * (∑ j : Fin n, (A i j : ℝ) * x j) + v * (∑ j : Fin n, (A i j : ℝ) * y j) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  have hxi := mul_le_mul_of_nonneg_left (hx i) hu
  have hyi := mul_le_mul_of_nonneg_left (hy i) hv
  calc u * (∑ j : Fin n, (A i j : ℝ) * x j) + v * (∑ j : Fin n, (A i j : ℝ) * y j)
      ≤ u * (b i : ℝ) + v * (b i : ℝ) := add_le_add hxi hyi
    _ = (u + v) * (b i : ℝ) := by ring
    _ = (b i : ℝ) := by rw [huv, one_mul]

/-- Every bounded rational linear polyhedron $\{x \in \mathbb{R}^n \mid A x \le b\}$ is a bounded
convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isHPolytope_linearPolyhedron_of_isBounded {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hbdd : Bornology.IsBounded (linearPolyhedron A b)) :
    TauCeti.IsConvexPolyhedron (linearPolyhedron A b) ∧
      Bornology.IsBounded (linearPolyhedron A b) := by
  let rowLin (i : Fin m) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j : Fin n, (A i j : ℝ) • LinearMap.proj j
  let rowAff (i : Fin m) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun x => (∑ j : Fin n, (A i j : ℝ) * x j) - (b i : ℝ)
      linear := rowLin i
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, Pi.add_apply, rowLin, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        ring
      cont := by fun_prop }
  refine ⟨?_, hbdd⟩
  have heq : linearPolyhedron A b = {x | ∀ i : Fin m, rowAff i x ≤ 0} := by
    ext x
    simp only [linearPolyhedron, Set.mem_ofPred_eq, rowAff, ContinuousAffineMap.coe_mk,
      AffineMap.coe_mk, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall rowAff

/-- By the Minkowski–Weyl theorem, every bounded rational linear polyhedron in $\mathbb{R}^n$ is a
compact convex polytope (the convex hull of a finite set). -/
theorem isPolytope_linearPolyhedron_of_isBounded {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hbdd : Bornology.IsBounded (linearPolyhedron A b)) :
    ∃ S : Finset (Fin n → ℝ), linearPolyhedron A b = convexHull ℝ (S : Set (Fin n → ℝ)) :=
  TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.mp
    (isHPolytope_linearPolyhedron_of_isBounded A b hbdd)

/-- A rational linear polyhedron $\{x \in \mathbb{R}^n \mid A x \le b\}$ is a 0/1 polytope if and
only if it is bounded and all of its extreme points are 0/1 vectors. -/
theorem isZeroOnePolytope_linearPolyhedron_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsZeroOnePolytope (linearPolyhedron A b) ↔
      Bornology.IsBounded (linearPolyhedron A b) ∧
        ∀ x ∈ (linearPolyhedron A b).extremePoints ℝ, IsZeroOneVec x :=
  ⟨fun ⟨⟨S, hS⟩, h01⟩ => ⟨hS ▸ (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded, h01⟩,
    fun ⟨hbdd, h01⟩ => ⟨isPolytope_linearPolyhedron_of_isBounded A b hbdd, h01⟩⟩

-- Non-vacuity check: the 1-dimensional unit interval `[0, 1]` cut out by `-x₀ ≤ 0` and `x₀ ≤ 1`
-- is a non-empty 0/1 polytope with 2 extreme points.
example : IsZeroOnePolytope
    (linearPolyhedron (Matrix.of ![![(-1 : ℚ)], ![(1 : ℚ)]]) ![0, 1]) := by
  have heq : linearPolyhedron (Matrix.of ![![(-1 : ℚ)], ![(1 : ℚ)]]) ![0, 1] =
      unitCube (Fin 1) := by
    ext x
    simp only [linearPolyhedron, Fin.forall_fin_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Rat.cast_neg,
      Rat.cast_one, Rat.cast_zero, unitCube, Fin.forall_fin_one, Set.mem_ofPred_eq]
    constructor <;> intro h <;> constructor <;> linarith
  rw [isZeroOnePolytope_linearPolyhedron_iff, heq]
  refine ⟨isBounded_unitCube, fun x hx i => ?_⟩
  fin_cases i
  have hx01 := mem_extremePoints.1 hx |>.1 0
  by_contra hne
  push Not at hne
  have hlt0 : 0 < x 0 := lt_of_le_of_ne hx01.1 hne.1.symm
  have hlt1 : x 0 < 1 := lt_of_le_of_ne hx01.2 hne.2
  let δ : ℝ := min (x 0) (1 - x 0) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : δ ≤ x 0 / 2 := by dsimp [δ]; linarith [min_le_left (x 0) (1 - x 0)]
  have hδ_le2 : δ ≤ (1 - x 0) / 2 := by dsimp [δ]; linarith [min_le_right (x 0) (1 - x 0)]
  let y : Fin 1 → ℝ := fun _ => x 0 - δ
  let z : Fin 1 → ℝ := fun _ => x 0 + δ
  have hy : y ∈ unitCube (Fin 1) := by
    intro j; fin_cases j; dsimp [y]; exact ⟨by linarith, by linarith⟩
  have hz : z ∈ unitCube (Fin 1) := by
    intro j; fin_cases j; dsimp [z]; exact ⟨by linarith, by linarith⟩
  have hmid : x ∈ openSegment ℝ y z :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; fin_cases j; dsimp [y, z]; ring⟩
  have hyx := (mem_extremePoints_iff_left.1 hx).2 y hy z hz hmid
  have := congrFun hyx 0
  dsimp [y] at this
  linarith

end LinearPolyhedron

end PaperLib
