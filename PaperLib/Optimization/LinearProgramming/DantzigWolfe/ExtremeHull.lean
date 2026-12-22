module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Exposed

import PaperLib.Optimization.Benders.IntegerLShaped
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Extreme-Point Convex Hulls of Polyhedra and Mixed-Binary Sets

This module develops the real polyhedral and mixed-binary convexification foundations for
Dantzig–Wolfe master reformulations and column generation:

1. **Finite-support convex-combination representations**: exact barycentric coordinate
   characterizations `mem_convexHull_finset_iff`, `mem_convexHull_of_finite_iff`, and
   `mem_convexHull_toFinset_iff` over `S : Finset E` and finite sets `T : Set E` in any real
   vector space `E`.
2. **Bounded real half-space polyhedra (`Matrix.halfspacePolyhedron`)**: closedness, compactness
   under boundedness, nonemptiness and `2 ^ Fintype.card m` cardinality bound for extreme points,
   the Minkowski–Carathéodory identity
   `convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) = A.halfspacePolyhedron b`, and
   linear objective attainment at an extreme point.
3. **Mixed-binary polyhedral sets (`mixedBinaryPolyhedron`, `mixedBinarySlice`)**: slice
   identification with `Matrix.halfspacePolyhedron`, closedness and compactness of
   `mixedBinaryPolyhedron D d` and `convexHull ℝ (mixedBinaryPolyhedron D d)` under boundedness,
   the exposed-face binary slice theorem showing every binary-coordinate fiber of
   `convexHull ℝ (mixedBinaryPolyhedron D d)` coincides with `mixedBinarySlice D d z ×ˢ {z}` and is
   an exposed (hence extreme) face, exact slice-wise decomposition and finiteness of extreme points,
   coincidence `Set.extremePoints ℝ (convexHull ℝ X) = Set.extremePoints ℝ X`, the convex-hull
   identity `convexHull ℝ (Set.extremePoints ℝ X) = convexHull ℝ X`, and simultaneous linear
   objective attainment on `X` and `convexHull ℝ X` at an extreme point of `X`.
4. **Concrete benchmarks and hypothesis-sharpness witnesses**: a nontrivial two-dimensional
   `mixedBinaryPolyhedron` exhibiting a strict convexification gap `X ⊂ convexHull ℝ X` and a
   non-extreme slice point, a ternary-integer counterexample `{0, 1, 2}` showing binarity
   `{0, 1}^m` is essential for slice-point extremality and exposed fibers, and an unbounded
   half-line counterexample showing boundedness is essential for `convexHull` recovery from extreme
   points.

## Main declarations

- **Finite-support convex combinations**:
  `PaperLib.LinearProgramming.mem_convexHull_finset_iff`,
  `PaperLib.LinearProgramming.mem_convexHull_of_finite_iff`,
  `PaperLib.LinearProgramming.mem_convexHull_toFinset_iff`.
- **Bounded real half-space polyhedra**:
  `PaperLib.LinearProgramming.isClosed_halfspacePolyhedron`,
  `PaperLib.LinearProgramming.isCompact_halfspacePolyhedron_of_isBounded`,
  `PaperLib.LinearProgramming.extremePoints_halfspacePolyhedron_nonempty`,
  `PaperLib.LinearProgramming.ncard_extremePoints_halfspacePolyhedron_le`,
  `PaperLib.LinearProgramming.convexHull_extremePoints_halfspacePolyhedron`,
  `PaperLib.LinearProgramming.exists_mem_extremePoints_isMinOn_halfspacePolyhedron`.
- **Mixed-binary polyhedral sets & exposed slices**:
  `PaperLib.LinearProgramming.mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.mixedBinaryPolyhedron_def`,
  `PaperLib.LinearProgramming.mem_mixedBinaryPolyhedron_iff`,
  `PaperLib.LinearProgramming.mixedBinarySlice`,
  `PaperLib.LinearProgramming.mixedBinarySlice_def`,
  `PaperLib.LinearProgramming.mem_mixedBinarySlice_iff`,
  `PaperLib.LinearProgramming.mulVec_sumElim_eq`,
  `PaperLib.LinearProgramming.mixedBinarySlice_eq_halfspacePolyhedron`,
  `PaperLib.LinearProgramming.convex_mixedBinarySlice`,
  `PaperLib.LinearProgramming.isClosed_mixedBinarySlice`,
  `PaperLib.LinearProgramming.mixedBinaryPolyhedron_eq_biUnion`,
  `PaperLib.LinearProgramming.isBounded_mixedBinarySlice_of_isBounded`,
  `PaperLib.LinearProgramming.isCompact_mixedBinarySlice_of_isBounded`,
  `PaperLib.LinearProgramming.isClosed_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.isCompact_mixedBinaryPolyhedron_of_isBounded`,
  `PaperLib.LinearProgramming.isCompact_convexHull_mixedBinaryPolyhedron_of_isBounded`,
  `PaperLib.LinearProgramming.isUnitIntervalVec_snd_of_mem_convexHull_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.mem_mixedBinaryPolyhedron_of_mem_convexHull_of_isBinaryVec`,
  `PaperLib.LinearProgramming.convexHull_mixedBinaryPolyhedron_inter_snd_eq`,
  `PaperLib.LinearProgramming.isExposed_convexHull_mixedBinaryPolyhedron_slice`,
  `PaperLib.LinearProgramming.isExtreme_convexHull_mixedBinaryPolyhedron_slice`.
- **Mixed-binary extreme-hull theorem & LP attainment**:
  `PaperLib.LinearProgramming.extremePoints_mixedBinaryPolyhedron_eq_biUnion`,
  `PaperLib.LinearProgramming.extremePoints_convexHull_mixedBinaryPolyhedron_eq`,
  `PaperLib.LinearProgramming.finite_extremePoints_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.finite_extremePoints_convexHull_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.convexHull_extremePoints_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.convexHull_extremePoints_convexHull_mixedBinaryPolyhedron`,
  `PaperLib.LinearProgramming.exists_mem_extremePoints_isMinOn_mixedBinaryPolyhedron`.
- **Concrete benchmarks & sharpness witnesses**:
  `PaperLib.LinearProgramming.exists_nontrivial_mixedBinaryPolyhedron_gap`,
  `PaperLib.LinearProgramming.exists_ternary_int_slice_not_extreme`,
  `PaperLib.LinearProgramming.exists_unbounded_halfspacePolyhedron_convexHull_ne`.

## References

* Nagisa Sugishita, Andreas Grothey, Ken McKinnon, *Primal heuristics for Dantzig-Wolfe
  decomposition for unit commitment*, arXiv:2110.12531 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.LinearProgramming

/-! ### 1. Finite-support convex-combination representations -/

section FiniteConvexComb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vector `x` lies in `convexHull ℝ (S : Set E)` for `S : Finset E` if and only if `x` is a
convex combination `∑ i : S, p i • (i : E)` with nonnegative weights `p : S → ℝ` summing to `1`. -/
theorem mem_convexHull_finset_iff (S : Finset E) (x : E) :
    x ∈ convexHull ℝ (S : Set E) ↔
      ∃ p : S → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • (i : E) = x := by
  constructor
  · intro hx
    rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨w, hw₀, hw₁, rfl⟩
    refine ⟨fun i ↦ w i.val, fun i ↦ hw₀ i.val i.property, ?_, ?_⟩
    · rw [Finset.sum_coe_sort S w, hw₁]
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁]
      simpa only [id_eq] using Finset.sum_coe_sort S (fun y ↦ w y • y)
  · rintro ⟨p, hp₀, hp₁, hpx⟩
    exact mem_convexHull_of_exists_fintype p Subtype.val hp₀ hp₁ (fun i ↦ i.property) hpx

/-- For any finite subset `T : Set E` equipped with `[Fintype T]`, membership `x ∈ convexHull ℝ T`
holds if and only if `x = ∑ i : T, p i • (i : E)` for nonnegative weights `p : T → ℝ` summing to
`1`. -/
theorem mem_convexHull_of_finite_iff (T : Set E) [Fintype T] (x : E) :
    x ∈ convexHull ℝ T ↔
      ∃ p : T → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • (i : E) = x := by
  classical
  have hHull : x ∈ convexHull ℝ T ↔ x ∈ convexHull ℝ (T.toFinset : Set E) := by
    rw [Set.coe_toFinset]
  rw [hHull, mem_convexHull_finset_iff]
  let e : T.toFinset ≃ T := Equiv.subtypeEquivRight fun y ↦ Set.mem_toFinset
  refine ⟨fun ⟨p, hp₀, hp₁, hpx⟩ ↦ ⟨p ∘ e.symm, fun i ↦ hp₀ (e.symm i), ?_, ?_⟩,
    fun ⟨p, hp₀, hp₁, hpx⟩ ↦ ⟨p ∘ e, fun i ↦ hp₀ (e i), ?_, ?_⟩⟩
  · simpa only [Function.comp_apply] using (e.symm.sum_comp p).trans hp₁
  · rw [← hpx]
    exact e.symm.sum_comp (fun i : T.toFinset ↦ p i • (i : E))
  · simpa only [Function.comp_apply] using (e.sum_comp p).trans hp₁
  · rw [← hpx]
    exact e.sum_comp (fun i : T ↦ p i • (i : E))

/-- Version of `mem_convexHull_of_finite_iff` indexed directly by `hT.toFinset` for `hT : T.Finite`
without a pre-installed `Fintype T` instance. -/
theorem mem_convexHull_toFinset_iff {T : Set E} (hT : T.Finite) (x : E) :
    x ∈ convexHull ℝ T ↔
      ∃ p : hT.toFinset → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • (i : E) = x := by
  have hHull : x ∈ convexHull ℝ T ↔ x ∈ convexHull ℝ (hT.toFinset : Set E) := by
    rw [hT.coe_toFinset]
  rw [hHull, mem_convexHull_finset_iff]

/-- Every affine-combo-preserving functional `f : E → ℝ` attains its minimum over `convexHull ℝ S`
at an element of `S` whenever `S` is finite and nonempty. -/
private lemma exists_mem_isMinOn_convexHull_of_finite {S : Set E} (hSfin : S.Finite)
    (hSne : S.Nonempty) (f : E → ℝ)
    (hf : ∀ (x y : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) :
    ∃ v ∈ S, IsMinOn f (convexHull ℝ S) v := by
  obtain ⟨v, hvFin, hvMin⟩ := hSfin.toFinset.exists_min_image f (hSfin.toFinset_nonempty.mpr hSne)
  have hvS : v ∈ S := hSfin.mem_toFinset.mp hvFin
  refine ⟨v, hvS, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  have hConv : Convex ℝ {y : E | f v ≤ f y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rw [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [hf y₁ y₂ a b ha hb hab]
    calc
      f v = (a + b) * f v := by rw [hab, one_mul]
      _ = a * f v + b * f v := add_mul a b (f v)
      _ ≤ a * f y₁ + b * f y₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  exact convexHull_min (fun y hy ↦ hvMin y (hSfin.mem_toFinset.mpr hy)) hConv hx

end FiniteConvexComb

/-! ### 2. Bounded real half-space polyhedra (`Matrix.halfspacePolyhedron`) -/

section BoundedHalfspacePolyhedron

/-- Every real half-space polyhedron `A.halfspacePolyhedron b` is closed in `n → ℝ`. -/
theorem isClosed_halfspacePolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (A.halfspacePolyhedron b) :=
  A.isClosed_halfspacePolyhedron b

/-- Every bounded real half-space polyhedron `A.halfspacePolyhedron b` in `n → ℝ` is compact. -/
theorem isCompact_halfspacePolyhedron_of_isBounded {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsCompact (A.halfspacePolyhedron b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_halfspacePolyhedron A b) hbdd

/-- Every nonempty bounded real half-space polyhedron `A.halfspacePolyhedron b` in `n → ℝ` admits
at least one extreme point. -/
theorem extremePoints_halfspacePolyhedron_nonempty {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Nonempty :=
  (isCompact_halfspacePolyhedron_of_isBounded hbdd).extremePoints_nonempty hne

/-- A half-space polyhedron `A.halfspacePolyhedron b` with `[Fintype m]` constraint rows has at
most `2 ^ Fintype.card m` extreme points. -/
theorem ncard_extremePoints_halfspacePolyhedron_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).ncard ≤ 2 ^ Fintype.card m := by
  classical
  let φ : (n → ℝ) → (m → Bool) := fun x i ↦ decide ((A *ᵥ x) i = b i)
  have hInj : Set.InjOn φ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) := by
    intro x hx y _ hEq
    have hxKer := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx).2
    refine sub_eq_zero.mp (hxKer (x - y) fun i hi ↦ ?_)
    have hDec : decide ((A *ᵥ x) i = b i) = decide ((A *ᵥ y) i = b i) := congrFun hEq i
    have hyi : (A *ᵥ y) i = b i := by simpa [hi] using hDec.symm
    rw [Matrix.mulVec_sub, Pi.sub_apply, hi, hyi, sub_self]
  have hCard : (Set.univ : Set (m → Bool)).ncard = 2 ^ Fintype.card m := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  rw [← hCard]
  exact Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hInj (Set.toFinite _)

/-- Every bounded finite-row real half-space polyhedron `A.halfspacePolyhedron b` equals the
convex hull of its extreme points. -/
theorem convexHull_extremePoints_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) = A.halfspacePolyhedron b := by
  have hcomp : IsCompact (A.halfspacePolyhedron b) :=
    isCompact_halfspacePolyhedron_of_isBounded hbdd
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b))) :=
    (Optimization.finite_extremePoints_halfspacePolyhedron A b).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp (A.convex_halfspacePolyhedron b)

/-- Every linear objective `x ↦ c ⬝ᵥ x` on a nonempty bounded finite-row half-space polyhedron
`A.halfspacePolyhedron b` attains its minimum at an extreme point of `A.halfspacePolyhedron b`. -/
theorem exists_mem_extremePoints_isMinOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (c : n → ℝ) :
    ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      IsMinOn (fun x ↦ c ⬝ᵥ x) (A.halfspacePolyhedron b) v := by
  obtain ⟨v, hvExt, hvMin⟩ := exists_mem_isMinOn_convexHull_of_finite
    (Optimization.finite_extremePoints_halfspacePolyhedron A b)
    (extremePoints_halfspacePolyhedron_nonempty hne hbdd)
    (fun x ↦ c ⬝ᵥ x)
    (fun x y a b _ _ _ ↦ by simp [dotProduct_add, dotProduct_smul, smul_eq_mul])
  rw [convexHull_extremePoints_halfspacePolyhedron hbdd] at hvMin
  exact ⟨v, hvExt, hvMin⟩

end BoundedHalfspacePolyhedron

/-! ### 3. Mixed-binary polyhedral sets and exposed binary slices -/

section MixedBinaryPolyhedron

variable {r n m : Type*} [Fintype n] [Fintype m]

/-- The mixed-binary polyhedral set
`{(u, z) ∈ (n → ℝ) × {0, 1}^m | D *ᵥ Sum.elim u z ≤ d}` cut out by a constraint matrix
`D : Matrix r (n ⊕ m) ℝ` and right-hand side `d : r → ℝ`. -/
@[expose]
def mixedBinaryPolyhedron (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    Set ((n → ℝ) × (m → ℝ)) :=
  {x | Optimization.IsBinaryVec x.2 ∧ D *ᵥ Sum.elim x.1 x.2 ≤ d}

lemma mixedBinaryPolyhedron_def (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    mixedBinaryPolyhedron D d =
      {x | Optimization.IsBinaryVec x.2 ∧ D *ᵥ Sum.elim x.1 x.2 ≤ d} :=
  rfl

@[simp, grind =]
lemma mem_mixedBinaryPolyhedron_iff {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    {x : (n → ℝ) × (m → ℝ)} :
    x ∈ mixedBinaryPolyhedron D d ↔
      Optimization.IsBinaryVec x.2 ∧ D *ᵥ Sum.elim x.1 x.2 ≤ d :=
  Iff.rfl

/-- The continuous fiber `{u : n → ℝ | D *ᵥ Sum.elim u z ≤ d}` of a mixed-binary linear system at
a fixed second-block vector `z : m → ℝ`. -/
@[expose]
def mixedBinarySlice (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) (z : m → ℝ) : Set (n → ℝ) :=
  {u | D *ᵥ Sum.elim u z ≤ d}

lemma mixedBinarySlice_def (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) (z : m → ℝ) :
    mixedBinarySlice D d z = {u | D *ᵥ Sum.elim u z ≤ d} :=
  rfl

@[simp, grind =]
lemma mem_mixedBinarySlice_iff {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ} {z : m → ℝ} {u : n → ℝ} :
    u ∈ mixedBinarySlice D d z ↔ D *ᵥ Sum.elim u z ≤ d :=
  Iff.rfl

/-- Block decomposition of `D *ᵥ Sum.elim u z` into its continuous and binary submatrix products. -/
theorem mulVec_sumElim_eq (D : Matrix r (n ⊕ m) ℝ) (u : n → ℝ) (z : m → ℝ) :
    D *ᵥ Sum.elim u z = (D.submatrix id Sum.inl) *ᵥ u + (D.submatrix id Sum.inr) *ᵥ z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.submatrix_apply, id_eq, Pi.add_apply]

/-- For every `z : m → ℝ`, `mixedBinarySlice D d z` coincides with the half-space polyhedron
`(D.submatrix id Sum.inl).halfspacePolyhedron (d - (D.submatrix id Sum.inr) *ᵥ z)`. -/
theorem mixedBinarySlice_eq_halfspacePolyhedron (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ)
    (z : m → ℝ) :
    mixedBinarySlice D d z =
      (D.submatrix id Sum.inl).halfspacePolyhedron (d - (D.submatrix id Sum.inr) *ᵥ z) := by
  ext u
  rw [mem_mixedBinarySlice_iff, Matrix.mem_halfspacePolyhedron_iff, mulVec_sumElim_eq,
    Pi.le_def, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  constructor <;> intro h <;> linarith

/-- Every continuous fiber `mixedBinarySlice D d z` is convex. -/
theorem convex_mixedBinarySlice (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) (z : m → ℝ) :
    Convex ℝ (mixedBinarySlice D d z) := by
  rw [mixedBinarySlice_eq_halfspacePolyhedron]
  exact Matrix.convex_halfspacePolyhedron _ _

/-- Every continuous fiber `mixedBinarySlice D d z` is closed in `n → ℝ`. -/
theorem isClosed_mixedBinarySlice (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) (z : m → ℝ) :
    IsClosed (mixedBinarySlice D d z) := by
  rw [mixedBinarySlice_eq_halfspacePolyhedron]
  exact isClosed_halfspacePolyhedron _ _

/-- Decomposition of `mixedBinaryPolyhedron D d` into its binary fibers
`mixedBinarySlice D d z ×ˢ {z}`. -/
theorem mixedBinaryPolyhedron_eq_biUnion (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    mixedBinaryPolyhedron D d =
      ⋃ (z : m → ℝ) (_ : Optimization.IsBinaryVec z),
        mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ)) := by
  ext ⟨u, w⟩
  simp only [mem_mixedBinaryPolyhedron_iff, Set.mem_iUnion, Set.mem_prod,
    mem_mixedBinarySlice_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw, hu⟩ ↦ ⟨w, hw, hu, rfl⟩, fun ⟨z, hz, hu, hzw⟩ ↦ hzw ▸ ⟨hz, hu⟩⟩

private lemma mixedBinarySlice_prod_singleton_subset (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ)
    {z : m → ℝ} (hz : Optimization.IsBinaryVec z) :
    mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ)) ⊆ mixedBinaryPolyhedron D d := by
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨hz, mem_mixedBinarySlice_iff.mp hu⟩

/-- If `mixedBinaryPolyhedron D d` is bounded, then every binary fiber `mixedBinarySlice D d z`
(`Optimization.IsBinaryVec z`) is bounded in `n → ℝ`. -/
theorem isBounded_mixedBinarySlice_of_isBounded {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) {z : m → ℝ}
    (hz : Optimization.IsBinaryVec z) :
    Bornology.IsBounded (mixedBinarySlice D d z) := by
  refine (LipschitzWith.prod_fst.isBounded_image hbdd).subset ?_
  intro u hu
  exact ⟨(u, z), mixedBinarySlice_prod_singleton_subset D d hz ⟨hu, rfl⟩, rfl⟩

/-- If `mixedBinaryPolyhedron D d` is bounded, then every binary fiber `mixedBinarySlice D d z`
(`Optimization.IsBinaryVec z`) is compact in `n → ℝ`. -/
theorem isCompact_mixedBinarySlice_of_isBounded {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) {z : m → ℝ}
    (hz : Optimization.IsBinaryVec z) :
    IsCompact (mixedBinarySlice D d z) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_mixedBinarySlice D d z)
    (isBounded_mixedBinarySlice_of_isBounded hbdd hz)

/-- Every mixed-binary polyhedral set `mixedBinaryPolyhedron D d` is closed in
`(n → ℝ) × (m → ℝ)`. -/
theorem isClosed_mixedBinaryPolyhedron (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    IsClosed (mixedBinaryPolyhedron D d) := by
  rw [mixedBinaryPolyhedron_eq_biUnion]
  exact (Optimization.finite_isBinaryVec m).isClosed_biUnion fun z _ ↦
    (isClosed_mixedBinarySlice D d z).prod isClosed_singleton

/-- Every bounded mixed-binary polyhedral set `mixedBinaryPolyhedron D d` is compact. -/
theorem isCompact_mixedBinaryPolyhedron_of_isBounded {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) :
    IsCompact (mixedBinaryPolyhedron D d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_mixedBinaryPolyhedron D d) hbdd

/-- The convex hull of any bounded mixed-binary polyhedral set `mixedBinaryPolyhedron D d` is
compact in `(n → ℝ) × (m → ℝ)`. -/
theorem isCompact_convexHull_mixedBinaryPolyhedron_of_isBounded {D : Matrix r (n ⊕ m) ℝ}
    {d : r → ℝ} (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) :
    IsCompact (convexHull ℝ (mixedBinaryPolyhedron D d)) :=
  (isCompact_mixedBinaryPolyhedron_of_isBounded hbdd).convexHull

/-- Every point `x ∈ convexHull ℝ (mixedBinaryPolyhedron D d)` has second-block coordinates in the
unit hypercube `[0, 1]^m`. -/
theorem isUnitIntervalVec_snd_of_mem_convexHull_mixedBinaryPolyhedron {D : Matrix r (n ⊕ m) ℝ}
    {d : r → ℝ} {x : (n → ℝ) × (m → ℝ)}
    (hx : x ∈ convexHull ℝ (mixedBinaryPolyhedron D d)) :
    Optimization.IsUnitIntervalVec x.2 := by
  have hSub : convexHull ℝ (mixedBinaryPolyhedron D d) ⊆
      {y : (n → ℝ) × (m → ℝ) | Optimization.IsUnitIntervalVec y.2} := by
    refine convexHull_min (fun y hy ↦ (mem_mixedBinaryPolyhedron_iff.mp hy).1.isUnitIntervalVec) ?_
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, Optimization.isUnitIntervalVec_iff] at hy₁ hy₂ ⊢
    intro j
    have h₁ := hy₁ j
    have h₂ := hy₂ j
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hb h₂.1),
      by nlinarith⟩
  exact hSub hx

/-- **Exposed-face binary slice membership**: any point
`x ∈ convexHull ℝ (mixedBinaryPolyhedron D d)` whose second-block coordinate `x.2` is binary
already belongs to `mixedBinaryPolyhedron D d`. -/
theorem mem_mixedBinaryPolyhedron_of_mem_convexHull_of_isBinaryVec {D : Matrix r (n ⊕ m) ℝ}
    {d : r → ℝ} {x : (n → ℝ) × (m → ℝ)}
    (hx : x ∈ convexHull ℝ (mixedBinaryPolyhedron D d))
    (hz : Optimization.IsBinaryVec x.2) :
    x ∈ mixedBinaryPolyhedron D d := by
  classical
  obtain ⟨κ, _, w, pts, hw₀, hw₁, hpts, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hSndEq : ∀ k : κ, w k ≠ 0 → (pts k).2 = x.2 := by
    intro k hwk
    ext j
    have hCoord : ∑ i : κ, w i * (pts i).2 j = x.2 j := by
      have h2 := congrArg (fun p : (n → ℝ) × (m → ℝ) ↦ p.2 j) hsum
      simpa only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        using h2
    rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hz j) with h0 | h1
    · rw [h0] at hCoord ⊢
      have hZero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw₀ i)
        (Optimization.isBinaryVec_iff.mp (mem_mixedBinaryPolyhedron_iff.mp (hpts i)).1 j).nonneg).mp
        hCoord k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hZero).resolve_left hwk
    · rw [h1] at hCoord ⊢
      have hOneSub : ∑ i : κ, w i * (1 - (pts i).2 j) = 0 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw₁, hCoord, sub_self]
      have hLeOne (i : κ) : (pts i).2 j ≤ 1 :=
        (Optimization.isBinaryVec_iff.mp (mem_mixedBinaryPolyhedron_iff.mp (hpts i)).1 j).le_one
      have hZero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hw₀ i) (sub_nonneg.mpr (hLeOne i))).mp hOneSub k (Finset.mem_univ k)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hwk)).symm
  have hExPos : ∃ k₀ : κ, w k₀ ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    have hSumZero : ∑ k : κ, w k = 0 := Finset.sum_eq_zero fun k _ ↦ hAllZero k
    linarith
  obtain ⟨k₀, hwk₀⟩ := hExPos
  let u' : κ → (n → ℝ) := fun k ↦ if w k = 0 then (pts k₀).1 else (pts k).1
  have hu'Mem : ∀ k : κ, u' k ∈ mixedBinarySlice D d x.2 := by
    intro k
    by_cases hwk : w k = 0
    · simp only [u', hwk, ↓reduceIte, mem_mixedBinarySlice_iff, ← hSndEq k₀ hwk₀]
      exact (mem_mixedBinaryPolyhedron_iff.mp (hpts k₀)).2
    · simp only [u', hwk, ↓reduceIte, mem_mixedBinarySlice_iff, ← hSndEq k hwk]
      exact (mem_mixedBinaryPolyhedron_iff.mp (hpts k)).2
  have hu'Sum : ∑ k : κ, w k • u' k = x.1 := by
    have h1 := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hwk : w k = 0 <;> simp [u', hwk]
  have hxSlice : x.1 ∈ mixedBinarySlice D d x.2 := by
    rw [← hu'Sum]
    exact (convex_mixedBinarySlice D d x.2).sum_mem (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ hu'Mem k
  exact ⟨hz, mem_mixedBinarySlice_iff.mp hxSlice⟩

/-- Intersecting `convexHull ℝ (mixedBinaryPolyhedron D d)` with the affine fiber `{x | x.2 = z}`
at any binary vector `z` recovers `mixedBinarySlice D d z ×ˢ {z}` with zero convexification
leakage across distinct binary assignments. -/
theorem convexHull_mixedBinaryPolyhedron_inter_snd_eq (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ)
    {z : m → ℝ} (hz : Optimization.IsBinaryVec z) :
    convexHull ℝ (mixedBinaryPolyhedron D d) ∩ {x | x.2 = z} =
      mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ)) := by
  ext ⟨u, w⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, mem_mixedBinarySlice_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hwz⟩ ↦ ?_, fun ⟨hu, hwz⟩ ↦ ?_⟩
  · subst hwz
    exact ⟨(mem_mixedBinaryPolyhedron_of_mem_convexHull_of_isBinaryVec hx hz).2, rfl⟩
  · subst hwz
    exact ⟨subset_convexHull ℝ _ ⟨hz, hu⟩, rfl⟩

/-- **Exposed-face binary slice theorem**: for every binary vector `z : m → ℝ`,
`mixedBinarySlice D d z ×ˢ {z}` is an exposed face of `convexHull ℝ (mixedBinaryPolyhedron D d)`,
exposed by the continuous linear functional `(u, w) ↦ ∑ k, (2 * z k - 1) * w k`. -/
theorem isExposed_convexHull_mixedBinaryPolyhedron_slice (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ)
    {z : m → ℝ} (hz : Optimization.IsBinaryVec z) :
    IsExposed ℝ (convexHull ℝ (mixedBinaryPolyhedron D d))
      (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) := by
  rintro ⟨x₀, hx₀Slice, hx₀Eq⟩
  rw [Set.mem_singleton_iff] at hx₀Eq
  let l : ((n → ℝ) × (m → ℝ)) →L[ℝ] ℝ :=
    ∑ k : m, (2 * z k - 1) •
      (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ (n → ℝ) (m → ℝ))
  have hlApply (y : (n → ℝ) × (m → ℝ)) : l y = ∑ k : m, (2 * z k - 1) * y.2 k := by
    simp [l]
  have hTermNonneg {w : m → ℝ} (hw : Optimization.IsUnitIntervalVec w) (k : m) :
      0 ≤ (2 * z k - 1) * (z k - w k) := by
    have hwk := Optimization.isUnitIntervalVec_iff.mp hw k
    rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hz k) with h0 | h1
    · rw [h0]; linarith [hwk.1]
    · rw [h1]; linarith [hwk.2]
  have hlBound {y : (n → ℝ) × (m → ℝ)}
      (hy : y ∈ convexHull ℝ (mixedBinaryPolyhedron D d)) :
      l y ≤ ∑ k : m, (2 * z k - 1) * z k := by
    rw [hlApply]
    have hDiff : 0 ≤ ∑ k : m, (2 * z k - 1) * (z k - y.2 k) :=
      Finset.sum_nonneg fun k _ ↦
        hTermNonneg (isUnitIntervalVec_snd_of_mem_convexHull_mixedBinaryPolyhedron hy) k
    have hEq : ∑ k : m, (2 * z k - 1) * (z k - y.2 k) =
        (∑ k : m, (2 * z k - 1) * z k) - ∑ k : m, (2 * z k - 1) * y.2 k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hlEqIff {y : (n → ℝ) × (m → ℝ)}
      (hy : y ∈ convexHull ℝ (mixedBinaryPolyhedron D d)) :
      (∑ k : m, (2 * z k - 1) * z k) ≤ l y ↔ y.2 = z := by
    refine ⟨fun hGe ↦ ?_, fun hEq ↦ by rw [hlApply, hEq]⟩
    have hwy := isUnitIntervalVec_snd_of_mem_convexHull_mixedBinaryPolyhedron hy
    have hSumZero : ∑ k : m, (2 * z k - 1) * (z k - y.2 k) = 0 := by
      rw [hlApply] at hGe
      have hDiff : 0 ≤ ∑ k : m, (2 * z k - 1) * (z k - y.2 k) :=
        Finset.sum_nonneg fun k _ ↦ hTermNonneg hwy k
      have hEq : ∑ k : m, (2 * z k - 1) * (z k - y.2 k) =
          (∑ k : m, (2 * z k - 1) * z k) - ∑ k : m, (2 * z k - 1) * y.2 k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    ext k
    have hkZero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hTermNonneg hwy j).mp
      hSumZero k (Finset.mem_univ k)
    rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hz k) with h0 | h1
    · rw [h0] at hkZero ⊢; linarith
    · rw [h1] at hkZero ⊢; linarith
  have hx₀Mem : x₀ ∈ convexHull ℝ (mixedBinaryPolyhedron D d) :=
    subset_convexHull ℝ _ (mixedBinarySlice_prod_singleton_subset D d hz ⟨hx₀Slice, hx₀Eq⟩)
  refine ⟨l, ?_⟩
  rw [← convexHull_mixedBinaryPolyhedron_inter_snd_eq D d hz]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxA, hxz⟩ ↦ ⟨hxA, fun y hyA ↦ ?_⟩, fun ⟨hxA, hMax⟩ ↦ ⟨hxA, ?_⟩⟩
  · rw [hlApply x, hxz]
    exact hlBound hyA
  · refine (hlEqIff hxA).mp ?_
    have h0 := hMax x₀ hx₀Mem
    rwa [hlApply x₀, hx₀Eq] at h0

/-- Every binary slice `mixedBinarySlice D d z ×ˢ {z}` (`Optimization.IsBinaryVec z`) is an
extreme subset of `convexHull ℝ (mixedBinaryPolyhedron D d)`. -/
theorem isExtreme_convexHull_mixedBinaryPolyhedron_slice (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ)
    {z : m → ℝ} (hz : Optimization.IsBinaryVec z) :
    IsExtreme ℝ (convexHull ℝ (mixedBinaryPolyhedron D d))
      (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) :=
  (isExposed_convexHull_mixedBinaryPolyhedron_slice D d hz).isExtreme

/-! ### 4. Extreme-point decomposition, finiteness, and convex-hull theorems -/

/-- Exact slice-wise extreme-point decomposition: the extreme points of
`mixedBinaryPolyhedron D d` are precisely the union over binary `z : m → ℝ` of
`Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ {z}`. -/
theorem extremePoints_mixedBinaryPolyhedron_eq_biUnion (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    Set.extremePoints ℝ (mixedBinaryPolyhedron D d) =
      ⋃ (z : m → ℝ) (_ : Optimization.IsBinaryVec z),
        Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ ({z} : Set (m → ℝ)) := by
  have hSlice (z : m → ℝ) (hz : Optimization.IsBinaryVec z) :
      Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ ({z} : Set (m → ℝ)) =
        (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) ∩
          Set.extremePoints ℝ (mixedBinaryPolyhedron D d) := by
    have hExtX : IsExtreme ℝ (mixedBinaryPolyhedron D d)
        (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) :=
      (isExtreme_convexHull_mixedBinaryPolyhedron_slice D d hz).mono
        (subset_convexHull ℝ _) (mixedBinarySlice_prod_singleton_subset D d hz)
    calc
      Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ ({z} : Set (m → ℝ))
        = Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ
            Set.extremePoints ℝ ({z} : Set (m → ℝ)) := by
          rw [extremePoints_singleton]
      _ = Set.extremePoints ℝ (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) :=
          (extremePoints_prod _ _).symm
      _ = (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) ∩
            Set.extremePoints ℝ (mixedBinaryPolyhedron D d) :=
          hExtX.extremePoints_eq
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    have hxMem : x ∈ mixedBinaryPolyhedron D d := extremePoints_subset hx
    rw [mixedBinaryPolyhedron_eq_biUnion] at hxMem
    simp only [Set.mem_iUnion] at hxMem
    obtain ⟨z, hz, hxSlice⟩ := hxMem
    refine ⟨z, hz, ?_⟩
    rw [hSlice z hz]
    exact ⟨hxSlice, hx⟩
  · rintro ⟨z, hz, hx⟩
    rw [hSlice z hz] at hx
    exact hx.2

/-- Exact coincidence of extreme points before and after convexification:
`Set.extremePoints ℝ (convexHull ℝ (mixedBinaryPolyhedron D d))` equals
`Set.extremePoints ℝ (mixedBinaryPolyhedron D d)`. -/
theorem extremePoints_convexHull_mixedBinaryPolyhedron_eq (D : Matrix r (n ⊕ m) ℝ) (d : r → ℝ) :
    Set.extremePoints ℝ (convexHull ℝ (mixedBinaryPolyhedron D d)) =
      Set.extremePoints ℝ (mixedBinaryPolyhedron D d) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact inter_extremePoints_subset_extremePoints_of_subset (subset_convexHull ℝ _)
      ⟨extremePoints_convexHull_subset hx, hx⟩
  · rw [extremePoints_mixedBinaryPolyhedron_eq_biUnion]
    refine Set.iUnion₂_subset fun z hz ↦ ?_
    have hProdEq : Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ ({z} : Set (m → ℝ)) =
        Set.extremePoints ℝ (mixedBinarySlice D d z ×ˢ ({z} : Set (m → ℝ))) := by
      rw [extremePoints_prod, extremePoints_singleton]
    rw [hProdEq]
    exact
      (isExtreme_convexHull_mixedBinaryPolyhedron_slice D d hz).extremePoints_subset_extremePoints

/-- For a finite constraint index type `[Finite r]`, `mixedBinaryPolyhedron D d` has finitely many
extreme points. -/
theorem finite_extremePoints_mixedBinaryPolyhedron [Finite r] (D : Matrix r (n ⊕ m) ℝ)
    (d : r → ℝ) :
    (Set.extremePoints ℝ (mixedBinaryPolyhedron D d)).Finite := by
  rw [extremePoints_mixedBinaryPolyhedron_eq_biUnion]
  refine (Optimization.finite_isBinaryVec m).biUnion fun z _ ↦ ?_
  rw [mixedBinarySlice_eq_halfspacePolyhedron]
  exact (Optimization.finite_extremePoints_halfspacePolyhedron _ _).prod (Set.finite_singleton z)

/-- For a finite constraint index type `[Finite r]`, `convexHull ℝ (mixedBinaryPolyhedron D d)`
has finitely many extreme points. -/
theorem finite_extremePoints_convexHull_mixedBinaryPolyhedron [Finite r] (D : Matrix r (n ⊕ m) ℝ)
    (d : r → ℝ) :
    (Set.extremePoints ℝ (convexHull ℝ (mixedBinaryPolyhedron D d))).Finite := by
  rw [extremePoints_convexHull_mixedBinaryPolyhedron_eq]
  exact finite_extremePoints_mixedBinaryPolyhedron D d

/-- **Mixed-binary extreme-point convex-hull theorem**: for any bounded finite-row mixed-binary
polyhedral set `mixedBinaryPolyhedron D d`, its convex hull equals the convex hull of its extreme
points. -/
theorem convexHull_extremePoints_mixedBinaryPolyhedron [Finite r] {D : Matrix r (n ⊕ m) ℝ}
    {d : r → ℝ} (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) :
    convexHull ℝ (Set.extremePoints ℝ (mixedBinaryPolyhedron D d)) =
      convexHull ℝ (mixedBinaryPolyhedron D d) := by
  refine Set.Subset.antisymm (convexHull_mono extremePoints_subset)
    (convexHull_min ?_ (convex_convexHull ℝ _))
  rintro ⟨u, z⟩ ⟨hz, hu⟩
  have hSliceBdd : Bornology.IsBounded
      ((D.submatrix id Sum.inl).halfspacePolyhedron (d - (D.submatrix id Sum.inr) *ᵥ z)) := by
    rw [← mixedBinarySlice_eq_halfspacePolyhedron]
    exact isBounded_mixedBinarySlice_of_isBounded hbdd hz
  have huHull : u ∈ convexHull ℝ (Set.extremePoints ℝ (mixedBinarySlice D d z)) := by
    rw [mixedBinarySlice_eq_halfspacePolyhedron,
      convexHull_extremePoints_halfspacePolyhedron hSliceBdd,
      ← mixedBinarySlice_eq_halfspacePolyhedron]
    exact hu
  have huzHull : (u, z) ∈ convexHull ℝ
      (Set.extremePoints ℝ (mixedBinarySlice D d z) ×ˢ ({z} : Set (m → ℝ))) :=
    mk_mem_convexHull_prod huHull (subset_convexHull ℝ ({z} : Set (m → ℝ)) rfl)
  refine convexHull_mono ?_ huzHull
  intro p hp
  rw [extremePoints_mixedBinaryPolyhedron_eq_biUnion]
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hp⟩

/-- Corollary of `convexHull_extremePoints_mixedBinaryPolyhedron` and
`extremePoints_convexHull_mixedBinaryPolyhedron_eq`: when `mixedBinaryPolyhedron D d` is bounded
with `[Finite r]`, `convexHull ℝ (mixedBinaryPolyhedron D d)` equals the convex hull of its own
extreme points. -/
theorem convexHull_extremePoints_convexHull_mixedBinaryPolyhedron [Finite r]
    {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d)) :
    convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (mixedBinaryPolyhedron D d))) =
      convexHull ℝ (mixedBinaryPolyhedron D d) := by
  rw [extremePoints_convexHull_mixedBinaryPolyhedron_eq]
  exact convexHull_extremePoints_mixedBinaryPolyhedron hbdd

/-- Simultaneous linear objective attainment on `mixedBinaryPolyhedron D d` and its convex hull:
when `mixedBinaryPolyhedron D d` is nonempty and bounded with `[Finite r]`, any linear objective
`x ↦ cu ⬝ᵥ x.1 + cz ⬝ᵥ x.2` attains its minimum over both `mixedBinaryPolyhedron D d` and
`convexHull ℝ (mixedBinaryPolyhedron D d)` at an extreme point of `mixedBinaryPolyhedron D d`. -/
theorem exists_mem_extremePoints_isMinOn_mixedBinaryPolyhedron [Finite r]
    {D : Matrix r (n ⊕ m) ℝ} {d : r → ℝ}
    (hne : (mixedBinaryPolyhedron D d).Nonempty)
    (hbdd : Bornology.IsBounded (mixedBinaryPolyhedron D d))
    (cu : n → ℝ) (cz : m → ℝ) :
    ∃ v ∈ Set.extremePoints ℝ (mixedBinaryPolyhedron D d),
      IsMinOn (fun x ↦ cu ⬝ᵥ x.1 + cz ⬝ᵥ x.2) (mixedBinaryPolyhedron D d) v ∧
      IsMinOn (fun x ↦ cu ⬝ᵥ x.1 + cz ⬝ᵥ x.2) (convexHull ℝ (mixedBinaryPolyhedron D d)) v := by
  have hExtNe : (Set.extremePoints ℝ (mixedBinaryPolyhedron D d)).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_mixedBinaryPolyhedron hbdd,
      convexHull_nonempty_iff]
    exact hne
  obtain ⟨v, hvExt, hvMinHull⟩ := exists_mem_isMinOn_convexHull_of_finite
    (finite_extremePoints_mixedBinaryPolyhedron D d) hExtNe
    (fun x ↦ cu ⬝ᵥ x.1 + cz ⬝ᵥ x.2)
    (fun x y a b _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring)
  rw [convexHull_extremePoints_mixedBinaryPolyhedron hbdd] at hvMinHull
  exact ⟨v, hvExt, hvMinHull.of_subset (subset_convexHull ℝ _), hvMinHull⟩

end MixedBinaryPolyhedron

/-! ### 5. Concrete benchmarks and hypothesis-sharpness witnesses -/

section BenchmarksAndSharpness

/-- Concrete two-dimensional mixed-binary benchmark
`X = {(u, z) ∈ ℝ¹ × {0, 1}¹ | -u ≤ 0 ∧ u - z ≤ 0}`: `X` is bounded, `(0, 0)` and `(1, 1)` are
extreme points of both `X` and `convexHull ℝ X`, `(1/2, 1)` lies in `X` but is not an extreme
point of `X`, `(1/2, 1/2)` lies in `convexHull ℝ X \ X` witnessing a strict convexification gap,
and `convexHull ℝ (Set.extremePoints ℝ X) = convexHull ℝ X`. -/
theorem exists_nontrivial_mixedBinaryPolyhedron_gap :
    ∃ (D : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ) (d : Fin 2 → ℝ)
      (v₀ v₁ pInt pGap : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      Bornology.IsBounded (mixedBinaryPolyhedron D d) ∧
      v₀ ∈ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) ∧
      v₁ ∈ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) ∧
      pInt ∈ mixedBinaryPolyhedron D d ∧
      pInt ∉ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) ∧
      pGap ∈ convexHull ℝ (mixedBinaryPolyhedron D d) ∧
      pGap ∉ mixedBinaryPolyhedron D d ∧
      convexHull ℝ (Set.extremePoints ℝ (mixedBinaryPolyhedron D d)) =
        convexHull ℝ (mixedBinaryPolyhedron D d) := by
  let D : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun i k ↦
      match i, k with
      | 0, Sum.inl _ => -1
      | 0, Sum.inr _ => 0
      | 1, Sum.inl _ => 1
      | 1, Sum.inr _ => -1
  let d : Fin 2 → ℝ := 0
  let v₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0)
  let v₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (1, 1)
  let pInt : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 2, 1)
  let pGap : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)
  have hMul (u z : Fin 1 → ℝ) :
      D *ᵥ Sum.elim u z = ![-u 0, u 0 - z 0] := by
    ext i
    fin_cases i
    · simp [D, Matrix.mulVec, dotProduct]
    · simp [D, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have hMemIff (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
      x ∈ mixedBinaryPolyhedron D d ↔
        Optimization.IsBinary (x.2 0) ∧ 0 ≤ x.1 0 ∧ x.1 0 ≤ x.2 0 := by
    rw [mem_mixedBinaryPolyhedron_iff, Optimization.isBinaryVec_iff, hMul, Pi.le_def]
    simp only [Fin.forall_fin_one, Fin.forall_fin_two, d, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨hb, h0, h1⟩
      exact ⟨hb, by linarith, by linarith⟩
    · rintro ⟨hb, h0, h1⟩
      exact ⟨hb, by linarith, by linarith⟩
  have hBdd : Bornology.IsBounded (mixedBinaryPolyhedron D d) := by
    have hSub : mixedBinaryPolyhedron D d ⊆
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) ×ˢ
          (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
      intro x hx
      obtain ⟨hb, h0, h1⟩ := (hMemIff x).mp hx
      exact ⟨fun i _ ↦ by fin_cases i; exact ⟨h0, h1.trans hb.le_one⟩,
        fun i _ ↦ by fin_cases i; exact hb.mem_Icc⟩
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isBounded.subset hSub
  have hv₀Mem : v₀ ∈ mixedBinaryPolyhedron D d := by
    rw [hMemIff]
    simp [v₀, Optimization.isBinary_iff]
  have hv₁Mem : v₁ ∈ mixedBinaryPolyhedron D d := by
    rw [hMemIff]
    simp [v₁, Optimization.isBinary_iff]
  have hv₀Ext : v₀ ∈ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hv₀Mem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hseg⟩ ↦ ?_⟩
    obtain ⟨hb₁, hu₁0, hu₁z⟩ := (hMemIff x₁).mp hx₁
    obtain ⟨hb₂, hu₂0, _⟩ := (hMemIff x₂).mp hx₂
    have hz0 : a * x₁.2 0 + b * x₂.2 0 = 0 := by
      simpa [v₀] using congrArg (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) hseg
    have hx₁z : x₁.2 0 = 0 := by nlinarith [hb₁.nonneg, hb₂.nonneg]
    have hx₁u : x₁.1 0 = 0 := by linarith
    ext i <;> fin_cases i
    · exact hx₁u
    · exact hx₁z
  have hv₁Ext : v₁ ∈ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hv₁Mem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩
    obtain ⟨hb₁, _, hu₁z⟩ := (hMemIff x₁).mp hx₁
    obtain ⟨hb₂, _, hu₂z⟩ := (hMemIff x₂).mp hx₂
    have hu1 : a * x₁.1 0 + b * x₂.1 0 = 1 := by
      simpa [v₁] using congrArg (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) hseg
    have hx₁u : x₁.1 0 = 1 := by nlinarith [hb₁.le_one, hb₂.le_one]
    have hx₁z : x₁.2 0 = 1 := by linarith [hb₁.le_one]
    ext i <;> fin_cases i
    · exact hx₁u
    · exact hx₁z
  have hpIntMem : pInt ∈ mixedBinaryPolyhedron D d := by
    rw [hMemIff, Optimization.isBinary_iff]
    exact ⟨Or.inr rfl, by norm_num [pInt], by norm_num [pInt]⟩
  have hpIntNotExt : pInt ∉ Set.extremePoints ℝ (mixedBinaryPolyhedron D d) := by
    rw [mem_extremePoints_iff_left]
    rintro ⟨_, hExt⟩
    let q₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 1)
    have hq₀Mem : q₀ ∈ mixedBinaryPolyhedron D d := by
      rw [hMemIff]
      simp [q₀, Optimization.isBinary_iff]
    have hSeg : pInt ∈ openSegment ℝ q₀ v₁ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i <;> fin_cases i
      · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          q₀, v₁, pInt, Pi.zero_apply, Pi.one_apply]
        norm_num
      · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          q₀, v₁, pInt, Pi.one_apply]
        norm_num
    have hEq := congrArg (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0)
      (hExt q₀ hq₀Mem v₁ hv₁Mem hSeg)
    norm_num [q₀, pInt] at hEq
  have hpGapHull : pGap ∈ convexHull ℝ (mixedBinaryPolyhedron D d) := by
    have hEq : (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁ = pGap := by
      ext i <;> fin_cases i <;> simp [v₀, v₁, pGap]
    rw [← hEq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv₀Mem)
      (subset_convexHull ℝ _ hv₁Mem) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpGapNotMem : pGap ∉ mixedBinaryPolyhedron D d := by
    rw [hMemIff]
    rintro ⟨hb, _, _⟩
    rcases (Optimization.isBinary_iff _).mp hb with h0 | h1
    · norm_num [pGap] at h0
    · norm_num [pGap] at h1
  exact ⟨D, d, v₀, v₁, pInt, pGap, hBdd, hv₀Ext, hv₁Ext, hpIntMem, hpIntNotExt, hpGapHull,
    hpGapNotMem, convexHull_extremePoints_mixedBinaryPolyhedron hBdd⟩

/-- Sharpness of the binary `{0, 1}^m` hypothesis: for the ternary integer set
`S = {(u, z) ∈ ℝ × {0, 1, 2} | 0 ≤ u ∧ u ≤ 1}`, at the interior integer level `z = 1`, `0` is an
extreme point of the continuous slice `[0, 1]`, yet `(0, 1) = (1/2) • (0, 0) + (1/2) • (0, 2)` is
neither an extreme point of `S` nor an extreme point of `convexHull ℝ S`. -/
theorem exists_ternary_int_slice_not_extreme :
    let S : Set (ℝ × ℝ) := {p | (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1}
    (0 : ℝ) ∈ Set.extremePoints ℝ {u : ℝ | 0 ≤ u ∧ u ≤ 1} ∧
      ((0 : ℝ), (1 : ℝ)) ∈ S ∧
      ((1 : ℝ) ∈ convexHull ℝ ({0, 2} : Set ℝ)) ∧
      ((0 : ℝ), (1 : ℝ)) ∉ Set.extremePoints ℝ S ∧
      ((0 : ℝ), (1 : ℝ)) ∉ Set.extremePoints ℝ (convexHull ℝ S) := by
  intro S
  have h0SliceExt : (0 : ℝ) ∈ Set.extremePoints ℝ {u : ℝ | 0 ≤ u ∧ u ≤ 1} := by
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun u₁ hu₁ u₂ hu₂ ⟨a, b, ha, hb, _, hseg⟩ ↦ ?_⟩
    simp only [smul_eq_mul] at hseg
    nlinarith [hu₁.1, hu₂.1]
  have hMemS : ((0 : ℝ), (1 : ℝ)) ∈ S := ⟨Or.inr (Or.inl rfl), le_rfl, zero_le_one⟩
  have h1Hull : (1 : ℝ) ∈ convexHull ℝ ({0, 2} : Set ℝ) := by
    have h0Mem : (0 : ℝ) ∈ convexHull ℝ ({0, 2} : Set ℝ) := subset_convexHull ℝ _ (Or.inl rfl)
    have h2Mem : (2 : ℝ) ∈ convexHull ℝ ({0, 2} : Set ℝ) := subset_convexHull ℝ _ (Or.inr rfl)
    have hConv := (convex_convexHull ℝ ({0, 2} : Set ℝ)) h0Mem h2Mem
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hEq1 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
    rwa [hEq1] at hConv
  have hSeg : ((0 : ℝ), (1 : ℝ)) ∈ openSegment ℝ (0, 0) (0, 2) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have h00S : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨Or.inl rfl, le_rfl, zero_le_one⟩
  have h02S : ((0 : ℝ), (2 : ℝ)) ∈ S := ⟨Or.inr (Or.inr rfl), le_rfl, zero_le_one⟩
  have hNotExtS : ((0 : ℝ), (1 : ℝ)) ∉ Set.extremePoints ℝ S := by
    rw [mem_extremePoints_iff_left]
    rintro ⟨_, hExt⟩
    have hEq := congrArg Prod.snd (hExt (0, 0) h00S (0, 2) h02S hSeg)
    norm_num at hEq
  have hNotExtHull : ((0 : ℝ), (1 : ℝ)) ∉ Set.extremePoints ℝ (convexHull ℝ S) := by
    rw [mem_extremePoints_iff_left]
    rintro ⟨_, hExt⟩
    have hEq := congrArg Prod.snd
      (hExt (0, 0) (subset_convexHull ℝ S h00S) (0, 2) (subset_convexHull ℝ S h02S) hSeg)
    norm_num at hEq
  exact ⟨h0SliceExt, hMemS, h1Hull, hNotExtS, hNotExtHull⟩

/-- Sharpness of the boundedness hypothesis in `convexHull_extremePoints_halfspacePolyhedron`:
for the unbounded half-line `P = {x : Fin 1 → ℝ | -x 0 ≤ 0}`, `P` is nonempty and closed with a
unique extreme point `0`, so `convexHull ℝ (Set.extremePoints ℝ P) = {0} ≠ P`. -/
theorem exists_unbounded_halfspacePolyhedron_convexHull_ne :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      (A.halfspacePolyhedron b).Nonempty ∧
      ¬ Bornology.IsBounded (A.halfspacePolyhedron b) ∧
      Set.extremePoints ℝ (A.halfspacePolyhedron b) = {0} ∧
      convexHull ℝ (Set.extremePoints ℝ (A.halfspacePolyhedron b)) ≠ A.halfspacePolyhedron b := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let b : Fin 1 → ℝ := 0
  have hMemIff (x : Fin 1 → ℝ) : x ∈ A.halfspacePolyhedron b ↔ 0 ≤ x 0 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    simp [A, b, Matrix.mulVec, dotProduct]
  have hZeroMem : (0 : Fin 1 → ℝ) ∈ A.halfspacePolyhedron b := (hMemIff 0).mpr le_rfl
  have hOneMem : (1 : Fin 1 → ℝ) ∈ A.halfspacePolyhedron b := (hMemIff 1).mpr zero_le_one
  have hNotBdd : ¬ Bornology.IsBounded (A.halfspacePolyhedron b) := by
    intro hBdd
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ) |>.mp hBdd
    let xR : Fin 1 → ℝ := fun _ ↦ max R 0 + 1
    have hxRMem : xR ∈ A.halfspacePolyhedron b := (hMemIff xR).mpr (by positivity)
    have hDist := Metric.mem_closedBall.mp (hR hxRMem)
    have hNorm : ‖xR 0‖ ≤ R :=
      (norm_le_pi_norm xR 0).trans (by simpa [dist_zero_right] using hDist)
    rw [Real.norm_of_nonneg (by positivity)] at hNorm
    linarith [le_max_left R 0]
  have hExtEq : Set.extremePoints ℝ (A.halfspacePolyhedron b) = {0} := by
    ext x
    rw [Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨hxP, hxKer⟩ := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx
      by_contra hxNe
      have hxPos : 0 < x 0 := lt_of_le_of_ne ((hMemIff x).mp hxP) fun h0 ↦
        hxNe (funext fun i ↦ by fin_cases i; exact h0.symm)
      have hOneZero : (1 : Fin 1 → ℝ) = 0 := hxKer 1 fun i hi ↦ by
        fin_cases i
        simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Pi.zero_apply, neg_one_mul, neg_eq_zero] at hi
        linarith
      have h10 := congrFun hOneZero 0
      norm_num at h10
    · rintro rfl
      rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
      refine ⟨hZeroMem, fun w hw ↦ ?_⟩
      ext i
      fin_cases i
      have hw0 := hw 0 (by simp [A, b, Matrix.mulVec, dotProduct])
      simpa [A, Matrix.mulVec, dotProduct] using hw0
  refine ⟨A, b, ⟨0, hZeroMem⟩, hNotBdd, hExtEq, ?_⟩
  rw [hExtEq, convexHull_singleton]
  intro hEq
  have h1Singleton : (1 : Fin 1 → ℝ) ∈ ({0} : Set (Fin 1 → ℝ)) := hEq ▸ hOneMem
  have h10 := congrFun (Set.mem_singleton_iff.mp h1Singleton) 0
  norm_num at h10

end BenchmarksAndSharpness

end PaperLib.LinearProgramming
