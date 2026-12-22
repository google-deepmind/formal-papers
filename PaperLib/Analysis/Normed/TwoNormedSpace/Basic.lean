module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear 2-Normed Spaces, Generating Seminorm Topologies, 2-Banach Spaces, and Strict Convexity

This module develops the foundational theory of linear `2`-normed spaces introduced by Gähler
(1964) and extended to `2`-Banach spaces by White (1969) and strictly convex `2`-normed spaces by
Diminnie, Gähler, and White (1974). Given a vector space `E` of dimension at least `2` over a
normed field `𝕜`, a linear `2`-norm `twoNorm 𝕜 : E → E → ℝ` abstracts the two-dimensional area of
the parallelogram spanned by a pair of vectors: it vanishes precisely on `𝕜`-linearly dependent
pairs, is symmetric, scales homogeneously by `‖c‖`, and obeys the triangle inequality in each
argument.

## Main definitions

* `PaperLib.NormedSpace.TwoNormedSpace`, `PaperLib.NormedSpace.twoNorm`: typeclass and
  explicit-scalar binary `2`-norm on a `𝕜`-module `E` of rank greater than `1`.
* `PaperLib.NormedSpace.twoNormSeminorm`, `PaperLib.NormedSpace.twoNormSeminormFamily`,
  `PaperLib.NormedSpace.twoNormTopology`: generating directional seminorm family and canonical
  vector topology.
* `PaperLib.NormedSpace.IsTwoCauchySeq`, `PaperLib.NormedSpace.TwoTendsto`,
  `PaperLib.NormedSpace.IsTwoBanachSpace`: White's `2`-Cauchy sequences, `2`-convergence, and
  `2`-Banach spaces.
* `PaperLib.NormedSpace.IsStrictlyConvexTwoNorm`: Diminnie--Gähler--White strict convexity.

## Main results

* `PaperLib.NormedSpace.twoNorm_add_smul_right`, `PaperLib.NormedSpace.twoNorm_add_smul_left`,
  `PaperLib.NormedSpace.abs_twoNorm_sub_twoNorm_le`,
  `PaperLib.NormedSpace.TwoNormedSpace.one_lt_rank`,
  `PaperLib.NormedSpace.exists_twoNorm_pos_of_ne_zero`: parallelogram shear invariance, reverse
  triangle inequality, rank lower bound, and point separation.
* `PaperLib.NormedSpace.twoNorm_add_or_sub_eq_of_not_linearIndependent`,
  `PaperLib.NormedSpace.twoNorm_add_or_sub_eq_of_finrank_eq_two`: Gähler's real collinearity
  identity on linearly dependent triples and on two-dimensional real `2`-normed spaces.
* `PaperLib.NormedSpace.withSeminorms_twoNormTopology`,
  `PaperLib.NormedSpace.t2Space_of_withSeminorms_twoNorm`,
  `PaperLib.NormedSpace.locallyConvexSpace_of_withSeminorms_twoNorm`,
  `PaperLib.NormedSpace.withSeminorms_twoNormSeminormFamily_of_finiteDimensional`: Hausdorff
  locally convex vector topology, directional continuity, and automatic compatibility on
  finite-dimensional Hausdorff topological vector spaces over `RCLike` scalars.
* `PaperLib.NormedSpace.isTwoBanachSpace_of_finrank_eq_two`: `2`-Banach completeness of every
  two-dimensional `2`-normed space over a complete normed field.
* `PaperLib.NormedSpace.isStrictlyConvexTwoNorm_of_finrank_eq_two`: automatic strict convexity in
  dimension `2` over `RCLike` scalars.

## References

* S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
* A. G. White, Jr., *2-Banach spaces*, Math. Nachr. **42** (1969), 43–60.
* C. Diminnie, S. Gähler, and A. White, *Strictly convex linear 2-normed spaces*,
  Math. Nachr. **59** (1974), 319–324.
* Mehmet Acikgoz, *The best simultaneous approximation in linear 2-normed spaces*,
  arXiv:1205.3369 (2012) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace PaperLib.NormedSpace

/-! ### Section 1: Gähler's linear 2-normed space axioms -/

/-- A **linear `2`-normed space** over a normed field `𝕜` (Gähler, 1964) is a `𝕜`-module `E`
admitting a `𝕜`-linearly independent pair together with a binary real-valued `2`-norm that
vanishes precisely on `𝕜`-linearly dependent pairs, is symmetric, scales homogeneously by `‖c‖` in
its first argument, and satisfies the triangle inequality in its first argument. -/
class TwoNormedSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] where
  /-- Underlying binary `2`-norm map `E → E → ℝ`. Prefer `PaperLib.NormedSpace.twoNorm 𝕜`. -/
  twoNorm' : E → E → ℝ
  /-- Existence of at least one `𝕜`-linearly independent pair in `E`. -/
  exists_linearIndependent_pair : ∃ u v : E, LinearIndependent 𝕜 ![u, v]
  /-- The `2`-norm vanishes if and only if the pair is `𝕜`-linearly dependent. -/
  twoNorm_eq_zero_iff' : ∀ x y : E, twoNorm' x y = 0 ↔ ¬ LinearIndependent 𝕜 ![x, y]
  /-- Symmetry of the `2`-norm. -/
  twoNorm_comm' : ∀ x y : E, twoNorm' x y = twoNorm' y x
  /-- Scalar homogeneity of the `2`-norm in the first argument. -/
  twoNorm_smul_left' : ∀ (c : 𝕜) (x y : E), twoNorm' (c • x) y = ‖c‖ * twoNorm' x y
  /-- Triangle inequality (subadditivity) of the `2`-norm in the first argument. -/
  twoNorm_add_le' : ∀ x y z : E, twoNorm' (x + y) z ≤ twoNorm' x z + twoNorm' y z

/-- The explicit-scalar binary `2`-norm `‖x, y‖` on a `TwoNormedSpace 𝕜 E`. -/
@[expose]
def twoNorm (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (x y : E) : ℝ :=
  TwoNormedSpace.twoNorm' (𝕜 := 𝕜) x y

/-- Definitional unfolding of `twoNorm`. -/
theorem twoNorm_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (x y : E) :
    twoNorm 𝕜 x y = TwoNormedSpace.twoNorm' (𝕜 := 𝕜) x y := rfl

/-! ### Section 2: Algebraic calculus, shear invariance, and Gähler's collinearity law -/

section BasicAlgebra

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

/-- `twoNorm 𝕜 x y = 0` if and only if `![x, y]` is not `𝕜`-linearly independent. -/
theorem twoNorm_eq_zero_iff {x y : E} :
    twoNorm 𝕜 x y = 0 ↔ ¬ LinearIndependent 𝕜 ![x, y] :=
  TwoNormedSpace.twoNorm_eq_zero_iff' x y

/-- `twoNorm 𝕜 x y ≠ 0` if and only if `![x, y]` is `𝕜`-linearly independent. -/
theorem twoNorm_ne_zero_iff {x y : E} :
    twoNorm 𝕜 x y ≠ 0 ↔ LinearIndependent 𝕜 ![x, y] := by
  classical
  simpa using twoNorm_eq_zero_iff (𝕜 := 𝕜) (x := x) (y := y) |>.not

/-- Symmetry of `twoNorm 𝕜`. -/
theorem twoNorm_comm (x y : E) : twoNorm 𝕜 x y = twoNorm 𝕜 y x :=
  TwoNormedSpace.twoNorm_comm' x y

/-- Scalar homogeneity of `twoNorm 𝕜` in its first argument. -/
theorem twoNorm_smul_left (c : 𝕜) (x y : E) :
    twoNorm 𝕜 (c • x) y = ‖c‖ * twoNorm 𝕜 x y :=
  TwoNormedSpace.twoNorm_smul_left' c x y

/-- Scalar homogeneity of `twoNorm 𝕜` in its second argument. -/
theorem twoNorm_smul_right (c : 𝕜) (x y : E) :
    twoNorm 𝕜 x (c • y) = ‖c‖ * twoNorm 𝕜 x y := by
  rw [twoNorm_comm, twoNorm_smul_left, twoNorm_comm]

/-- Subadditivity of `twoNorm 𝕜` in its first argument. -/
theorem twoNorm_add_le (x y z : E) :
    twoNorm 𝕜 (x + y) z ≤ twoNorm 𝕜 x z + twoNorm 𝕜 y z :=
  TwoNormedSpace.twoNorm_add_le' x y z

/-- Subadditivity of `twoNorm 𝕜` in its second argument. -/
theorem twoNorm_add_right_le (x y z : E) :
    twoNorm 𝕜 x (y + z) ≤ twoNorm 𝕜 x y + twoNorm 𝕜 x z := by
  rw [twoNorm_comm x (y + z), twoNorm_comm x y, twoNorm_comm x z]
  exact twoNorm_add_le y z x

@[simp, grind =]
theorem twoNorm_zero_left (y : E) : twoNorm 𝕜 0 y = 0 := by
  simpa using twoNorm_smul_left (0 : 𝕜) 0 y

@[simp, grind =]
theorem twoNorm_zero_right (x : E) : twoNorm 𝕜 x 0 = 0 := by
  rw [twoNorm_comm, twoNorm_zero_left]

@[simp, grind =]
theorem twoNorm_self (x : E) : twoNorm 𝕜 x x = 0 := by
  rw [twoNorm_eq_zero_iff]
  intro hli
  have hinj := hli.injective
  have h01 : (0 : Fin 2) = 1 := hinj (by simp)
  exact Fin.zero_ne_one h01

@[simp, grind =]
theorem twoNorm_neg_left (x y : E) : twoNorm 𝕜 (-x) y = twoNorm 𝕜 x y := by
  rw [← neg_one_smul 𝕜 x, twoNorm_smul_left, norm_neg, norm_one, one_mul]

@[simp, grind =]
theorem twoNorm_neg_right (x y : E) : twoNorm 𝕜 x (-y) = twoNorm 𝕜 x y := by
  rw [twoNorm_comm, twoNorm_neg_left, twoNorm_comm]

/-- Reversal of subtraction in the first slot of `twoNorm 𝕜`. -/
theorem twoNorm_sub_rev (x y z : E) : twoNorm 𝕜 (x - y) z = twoNorm 𝕜 (y - x) z := by
  rw [← neg_sub y x, twoNorm_neg_left]

/-- Nonnegativity of `twoNorm 𝕜`. -/
theorem twoNorm_nonneg (x y : E) : 0 ≤ twoNorm 𝕜 x y := by
  have h : (0 : ℝ) ≤ twoNorm 𝕜 x y + twoNorm 𝕜 (-x) y := by
    simpa [add_neg_cancel] using twoNorm_add_le x (-x) y
  rw [twoNorm_neg_left] at h
  linarith

/-- Strict positivity `0 < twoNorm 𝕜 x y` characterizes `𝕜`-linear independence of `![x, y]`. -/
theorem twoNorm_pos_iff {x y : E} :
    0 < twoNorm 𝕜 x y ↔ LinearIndependent 𝕜 ![x, y] := by
  rw [lt_iff_le_and_ne, ne_comm, twoNorm_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨twoNorm_nonneg x y, h⟩⟩

@[simp, grind =]
theorem twoNorm_add_smul_right (c : 𝕜) (x y : E) :
    twoNorm 𝕜 x (y + c • x) = twoNorm 𝕜 x y := by
  apply le_antisymm
  · calc
      twoNorm 𝕜 x (y + c • x) ≤ twoNorm 𝕜 x y + twoNorm 𝕜 x (c • x) :=
        twoNorm_add_right_le x y (c • x)
      _ = twoNorm 𝕜 x y := by simp [twoNorm_smul_right]
  · calc
      twoNorm 𝕜 x y = twoNorm 𝕜 x ((y + c • x) + (-c) • x) := by simp
      _ ≤ twoNorm 𝕜 x (y + c • x) + twoNorm 𝕜 x ((-c) • x) :=
        twoNorm_add_right_le x (y + c • x) ((-c) • x)
      _ = twoNorm 𝕜 x (y + c • x) := by simp [twoNorm_smul_right]

@[simp, grind =]
theorem twoNorm_add_smul_left (c : 𝕜) (x y : E) :
    twoNorm 𝕜 (x + c • y) y = twoNorm 𝕜 x y := by
  rw [twoNorm_comm, twoNorm_add_smul_right, twoNorm_comm]

@[simp, grind =]
theorem twoNorm_sub_smul_right (c : 𝕜) (x y : E) :
    twoNorm 𝕜 x (y - c • x) = twoNorm 𝕜 x y := by
  simpa [sub_eq_add_neg, neg_smul] using twoNorm_add_smul_right (-c) x y

@[simp, grind =]
theorem twoNorm_sub_smul_left (c : 𝕜) (x y : E) :
    twoNorm 𝕜 (x - c • y) y = twoNorm 𝕜 x y := by
  simpa [sub_eq_add_neg, neg_smul] using twoNorm_add_smul_left (-c) x y

/-- Three-point triangle inequality in the first argument of `twoNorm 𝕜`. -/
theorem twoNorm_sub_le (x y z w : E) :
    twoNorm 𝕜 (x - z) w ≤ twoNorm 𝕜 (x - y) w + twoNorm 𝕜 (y - z) w := by
  simpa [sub_add_sub_cancel] using twoNorm_add_le (x - y) (y - z) w

/-- Reverse triangle inequality for `twoNorm 𝕜`. -/
theorem abs_twoNorm_sub_twoNorm_le (x y z : E) :
    |twoNorm 𝕜 x z - twoNorm 𝕜 y z| ≤ twoNorm 𝕜 (x - y) z := by
  rw [abs_sub_le_iff]
  constructor
  · have h := twoNorm_add_le (𝕜 := 𝕜) (x - y) y z
    rw [sub_add_cancel] at h
    linarith
  · have h := twoNorm_add_le (𝕜 := 𝕜) (y - x) x z
    rw [sub_add_cancel, twoNorm_sub_rev (𝕜 := 𝕜) y x z] at h
    linarith

/-- Every linear `2`-normed space has `𝕜`-rank strictly greater than `1`. -/
theorem TwoNormedSpace.one_lt_rank : (1 : Cardinal) < Module.rank 𝕜 E := by
  obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 E := by
    simpa using huv.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

/-- Point separation by `twoNorm 𝕜`: for every nonzero vector `x ≠ 0`, there exists `b : E` with
`0 < twoNorm 𝕜 x b`. -/
theorem exists_twoNorm_pos_of_ne_zero {x : E} (hx : x ≠ 0) :
    ∃ b : E, 0 < twoNorm 𝕜 x b := by
  classical
  obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  by_contra! h
  have hxu : ¬ LinearIndependent 𝕜 ![x, u] := by
    rw [← twoNorm_eq_zero_iff]
    exact le_antisymm (h u) (twoNorm_nonneg x u)
  have hxv : ¬ LinearIndependent 𝕜 ![x, v] := by
    rw [← twoNorm_eq_zero_iff]
    exact le_antisymm (h v) (twoNorm_nonneg x v)
  rw [LinearIndependent.pair_iff' hx, not_forall] at hxu hxv
  obtain ⟨a, ha⟩ := hxu
  obtain ⟨b, hb⟩ := hxv
  rw [not_not] at ha hb
  have hu0 : u ≠ 0 := by simpa using huv.ne_zero (0 : Fin 2)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hu0 (by simpa using ha.symm)
  have hdep : (b * a⁻¹) • u = v := by
    rw [← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hb]
  exact (LinearIndependent.pair_iff' hu0).mp huv (b * a⁻¹) hdep

end BasicAlgebra

/-- Every linear `2`-normed space is nontrivial. -/
theorem TwoNormedSpace.nontrivial (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] : Nontrivial E := by
  obtain ⟨u, v, huv⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  refine ⟨⟨u, 0, ?_⟩⟩
  simpa using huv.ne_zero (0 : Fin 2)

section Collinearity

/-- **Gähler's real collinearity identity**: if `x, y, z` are `ℝ`-linearly dependent in a real
linear `2`-normed space, then either `‖x, y + z‖ = ‖x, y‖ + ‖x, z‖` or
`‖x, y - z‖ = ‖x, y‖ + ‖x, z‖`. -/
theorem twoNorm_add_or_sub_eq_of_not_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TwoNormedSpace ℝ E] {x y z : E} (hdep : ¬ LinearIndependent ℝ ![x, y, z]) :
    twoNorm ℝ x (y + z) = twoNorm ℝ x y + twoNorm ℝ x z ∨
      twoNorm ℝ x (y - z) = twoNorm ℝ x y + twoNorm ℝ x z := by
  classical
  by_cases hx : x = 0
  · subst hx
    left
    simp
  by_cases hxz : LinearIndependent ℝ ![x, z]
  · have hy_mem : y ∈ Submodule.span ℝ ({x, z} : Set E) := by
      by_contra hy_nmem
      have hyxz : LinearIndependent ℝ (Fin.cons y ![x, z]) :=
        linearIndependent_finCons.mpr ⟨hxz, by
          simpa [Matrix.range_cons, Matrix.range_empty, Set.pair_comm] using hy_nmem⟩
      let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
      have hxyz : LinearIndependent ℝ ![x, y, z] := by
        convert hyxz.comp σ σ.injective using 1
        ext i
        fin_cases i <;> rfl
      exact hdep hxyz
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hy_mem
    have hy_eq : twoNorm ℝ x y = |b| * twoNorm ℝ x z := by
      rw [← hab, add_comm, twoNorm_add_smul_right, twoNorm_smul_right, Real.norm_eq_abs]
    have hy_add : twoNorm ℝ x (y + z) = |b + 1| * twoNorm ℝ x z := by
      have h1 : y + z = (b + 1) • z + a • x := by
        rw [← hab, add_smul, one_smul]
        abel
      rw [h1, twoNorm_add_smul_right, twoNorm_smul_right, Real.norm_eq_abs]
    have hy_sub : twoNorm ℝ x (y - z) = |b - 1| * twoNorm ℝ x z := by
      have h2 : y - z = (b - 1) • z + a • x := by
        rw [← hab, sub_smul, one_smul]
        abel
      rw [h2, twoNorm_add_smul_right, twoNorm_smul_right, Real.norm_eq_abs]
    by_cases hb : 0 ≤ b
    · left
      rw [hy_add, hy_eq, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
      ring
    · right
      push Not at hb
      rw [hy_sub, hy_eq, abs_of_neg hb, abs_of_neg (by linarith)]
      ring
  · left
    have hxz0 : twoNorm ℝ x z = 0 := twoNorm_eq_zero_iff.mpr hxz
    rw [LinearIndependent.pair_iff' hx, not_forall] at hxz
    obtain ⟨c, hc⟩ := hxz
    rw [not_not] at hc
    rw [hxz0, add_zero, ← hc, twoNorm_add_smul_right]

/-- **Gähler's real collinearity identity in dimension two**: on any real linear `2`-normed space
with `Module.finrank ℝ E = 2`, every triple `x, y, z` satisfies either
`‖x, y + z‖ = ‖x, y‖ + ‖x, z‖` or `‖x, y - z‖ = ‖x, y‖ + ‖x, z‖`. -/
theorem twoNorm_add_or_sub_eq_of_finrank_eq_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TwoNormedSpace ℝ E] (hdim : Module.finrank ℝ E = 2) (x y z : E) :
    twoNorm ℝ x (y + z) = twoNorm ℝ x y + twoNorm ℝ x z ∨
      twoNorm ℝ x (y - z) = twoNorm ℝ x y + twoNorm ℝ x z := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  refine twoNorm_add_or_sub_eq_of_not_linearIndependent fun hli ↦ ?_
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, hdim] at hle
  omega

end Collinearity

/-! ### Section 3: Directional seminorm family and locally convex Hausdorff topology -/

section SeminormTopology

/-- The directional `𝕜`-seminorm `x ↦ twoNorm 𝕜 x b` induced by fixing the second argument `b`. -/
@[expose]
def twoNormSeminorm (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (b : E) : Seminorm 𝕜 E where
  toFun x := twoNorm 𝕜 x b
  map_zero' := twoNorm_zero_left b
  add_le' x y := twoNorm_add_le x y b
  neg' x := twoNorm_neg_left x b
  smul' c x := twoNorm_smul_left c x b

/-- Definitional characterization of `twoNormSeminorm`. -/
theorem twoNormSeminorm_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (b : E) :
    (twoNormSeminorm 𝕜 b : E → ℝ) = fun x ↦ twoNorm 𝕜 x b := rfl

@[simp, grind =]
theorem twoNormSeminorm_apply {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (b x : E) :
    twoNormSeminorm 𝕜 b x = twoNorm 𝕜 x b := rfl

/-- The canonical `E`-indexed family of directional seminorms `b ↦ twoNormSeminorm 𝕜 b` on `E`. -/
@[expose]
def twoNormSeminormFamily (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] : SeminormFamily 𝕜 E E :=
  fun b ↦ twoNormSeminorm 𝕜 b

/-- Definitional unfolding of `twoNormSeminormFamily`. -/
theorem twoNormSeminormFamily_def (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] :
    twoNormSeminormFamily 𝕜 E = fun b ↦ twoNormSeminorm 𝕜 b := rfl

@[simp, grind =]
theorem twoNormSeminormFamily_apply {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (b : E) :
    twoNormSeminormFamily 𝕜 E b = twoNormSeminorm 𝕜 b := rfl

/-- Gähler's canonical vector topology on a linear `2`-normed space `E`, induced by the family of
directional seminorms `twoNormSeminormFamily 𝕜 E`. -/
@[expose, instance_reducible]
def twoNormTopology (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] : TopologicalSpace E :=
  (twoNormSeminormFamily 𝕜 E).moduleFilterBasis.topology

/-- Definitional unfolding of `twoNormTopology`. -/
theorem twoNormTopology_def (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] :
    twoNormTopology 𝕜 E = (twoNormSeminormFamily 𝕜 E).moduleFilterBasis.topology := rfl

/-- `twoNormTopology 𝕜 E` is induced by `twoNormSeminormFamily 𝕜 E`. -/
theorem withSeminorms_twoNormTopology (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] :
    @WithSeminorms 𝕜 E E _ _ _ (twoNormSeminormFamily 𝕜 E) (twoNormTopology 𝕜 E) :=
  @WithSeminorms.mk 𝕜 E E _ _ _ (twoNormSeminormFamily 𝕜 E) (twoNormTopology 𝕜 E) rfl

/-- Any topology on `E` induced by `twoNormSeminormFamily 𝕜 E` is Hausdorff (`T2Space`). -/
theorem t2Space_of_withSeminorms_twoNorm {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) : T2Space E := by
  have : IsTopologicalAddGroup E := hws.isTopologicalAddGroup
  have : T1Space E := hws.T1_of_separating fun x hx ↦ by
    obtain ⟨b, hb⟩ := exists_twoNorm_pos_of_ne_zero (𝕜 := 𝕜) hx
    exact ⟨b, hb.ne'⟩
  infer_instance

/-- Over `RCLike` scalars, any topology on `E` induced by `twoNormSeminormFamily 𝕜 E` makes `E` a
locally convex topological vector space over `ℝ`. -/
theorem locallyConvexSpace_of_withSeminorms_twoNorm {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) : LocallyConvexSpace ℝ E :=
  hws.toLocallyConvexSpace

/-- Continuity of `x ↦ twoNorm 𝕜 x b` under `WithSeminorms (twoNormSeminormFamily 𝕜 E)`. -/
theorem continuous_twoNorm_left {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) (b : E) :
    Continuous fun x ↦ twoNorm 𝕜 x b :=
  hws.continuous_seminorm b

/-- Continuity of `x ↦ twoNorm 𝕜 b x` under `WithSeminorms (twoNormSeminormFamily 𝕜 E)`. -/
theorem continuous_twoNorm_right {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) (b : E) :
    Continuous fun x ↦ twoNorm 𝕜 b x := by
  simpa only [twoNorm_comm b] using continuous_twoNorm_left hws b

/-- Continuity of `x ↦ twoNorm 𝕜 (f - x) b` under `WithSeminorms (twoNormSeminormFamily 𝕜 E)`. -/
theorem continuous_twoNorm_sub_left {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) (f b : E) :
    Continuous fun x ↦ twoNorm 𝕜 (f - x) b := by
  have : IsTopologicalAddGroup E := hws.isTopologicalAddGroup
  exact (continuous_twoNorm_left hws b).comp (continuous_const.sub continuous_id)

private lemma topology_eq_moduleTopology_of_withSeminorms {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [τ : TopologicalSpace E] (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) :
    τ = moduleTopology 𝕜 E := by
  have : IsTopologicalAddGroup E := hws.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 E := hws.continuousSMul
  have : T2Space E := t2Space_of_withSeminorms_twoNorm hws
  have : IsModuleTopology 𝕜 E := isModuleTopologyOfFiniteDimensional
  exact eq_moduleTopology 𝕜 E

/-- On any finite-dimensional Hausdorff topological vector space `E` over `𝕜` (`[RCLike 𝕜]`), the
ambient topology automatically coincides with `twoNormTopology 𝕜 E` and is therefore generated by
`twoNormSeminormFamily 𝕜 E`. -/
theorem withSeminorms_twoNormSeminormFamily_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] [t : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] :
    WithSeminorms (twoNormSeminormFamily 𝕜 E) := by
  have : IsModuleTopology 𝕜 E := isModuleTopologyOfFiniteDimensional
  have ht₁ : t = moduleTopology 𝕜 E := eq_moduleTopology 𝕜 E
  have ht₂ : twoNormTopology 𝕜 E = moduleTopology 𝕜 E :=
    topology_eq_moduleTopology_of_withSeminorms (τ := twoNormTopology 𝕜 E)
      (withSeminorms_twoNormTopology 𝕜 E)
  exact ⟨ht₁.trans ht₂.symm⟩

end SeminormTopology

/-! ### Section 4: White's 2-Cauchy sequences, 2-convergence, and 2-Banach spaces -/

section TwoBanach

/-- A sequence `u : ℕ → E` in a linear `2`-normed space over `𝕜` is **`2`-Cauchy** (White, 1969) if
there exist `𝕜`-linearly independent elements `y, z : E` along both of which
`twoNorm 𝕜 (u m - u n) ·` tends to `0` as `(m, n) → ∞`. -/
@[expose]
def IsTwoCauchySeq (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (u : ℕ → E) : Prop :=
  ∃ y z : E, LinearIndependent 𝕜 ![y, z] ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) y) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) z) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsTwoCauchySeq`. -/
theorem isTwoCauchySeq_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (u : ℕ → E) :
    IsTwoCauchySeq 𝕜 u =
      (∃ y z : E, LinearIndependent 𝕜 ![y, z] ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) y) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) z) Filter.atTop (𝓝 0)) := rfl

@[grind =]
theorem isTwoCauchySeq_iff {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} :
    IsTwoCauchySeq 𝕜 u ↔
      ∃ y z : E, LinearIndependent 𝕜 ![y, z] ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) y) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) z) Filter.atTop (𝓝 0) := Iff.rfl

/-- `ε`--`N` characterization of `IsTwoCauchySeq`. -/
theorem isTwoCauchySeq_iff_forall_pos {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} :
    IsTwoCauchySeq 𝕜 u ↔
      ∃ y z : E, LinearIndependent 𝕜 ![y, z] ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          twoNorm 𝕜 (u m - u n) y < ε ∧ twoNorm 𝕜 (u m - u n) z < ε := by
  rw [isTwoCauchySeq_iff]
  refine exists_congr fun y ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
    sub_zero]
  constructor
  · rintro ⟨hy, hz⟩ ε hε
    obtain ⟨a₁, b₁, h₁⟩ := hy ε hε
    obtain ⟨a₂, b₂, h₂⟩ := hz ε hε
    refine ⟨max (max a₁ b₁) (max a₂ b₂), fun m hm n hn ↦ ⟨?_, ?_⟩⟩
    · have := h₁ m n ⟨by omega, by omega⟩
      rwa [abs_of_nonneg (twoNorm_nonneg _ _)] at this
    · have := h₂ m n ⟨by omega, by omega⟩
      rwa [abs_of_nonneg (twoNorm_nonneg _ _)] at this
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, N, fun m n hmn ↦ by
        rw [abs_of_nonneg (twoNorm_nonneg _ _)]
        exact (hN m hmn.1 n hmn.2).1⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, N, fun m n hmn ↦ by
        rw [abs_of_nonneg (twoNorm_nonneg _ _)]
        exact (hN m hmn.1 n hmn.2).2⟩

/-- A sequence `u : ℕ → E` **`2`-converges** to `x : E` over `𝕜` (White, 1969) if
`twoNorm 𝕜 (u n - x) z → 0` as `n → ∞` for every direction `z : E`. -/
@[expose]
def TwoTendsto (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (u : ℕ → E) (x : E) : Prop :=
  ∀ z : E, Filter.Tendsto (fun n ↦ twoNorm 𝕜 (u n - x) z) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `TwoTendsto`. -/
theorem twoTendsto_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (u : ℕ → E) (x : E) :
    TwoTendsto 𝕜 u x =
      (∀ z : E, Filter.Tendsto (fun n ↦ twoNorm 𝕜 (u n - x) z) Filter.atTop (𝓝 0)) := rfl

@[grind =]
theorem twoTendsto_iff {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} {x : E} :
    TwoTendsto 𝕜 u x ↔
      ∀ z : E, Filter.Tendsto (fun n ↦ twoNorm 𝕜 (u n - x) z) Filter.atTop (𝓝 0) := Iff.rfl

/-- Every constant sequence `2`-converges to its constant value. -/
theorem TwoTendsto.const {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (x : E) : TwoTendsto 𝕜 (fun _ : ℕ ↦ x) x := by
  intro z
  simp

/-- Uniqueness of `2`-limits in a linear `2`-normed space. -/
theorem TwoTendsto.unique {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} {x y : E} (hx : TwoTendsto 𝕜 u x) (hy : TwoTendsto 𝕜 u y) :
    x = y := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_twoNorm_pos_of_ne_zero (𝕜 := 𝕜) (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun _ : ℕ ↦ twoNorm 𝕜 (x - y) b) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hx b).add (hy b))
      (fun _ ↦ twoNorm_nonneg _ _) (fun n ↦ ?_)
    calc
      twoNorm 𝕜 (x - y) b ≤ twoNorm 𝕜 (x - u n) b + twoNorm 𝕜 (u n - y) b :=
        twoNorm_sub_le x (u n) y b
      _ = twoNorm 𝕜 (u n - x) b + twoNorm 𝕜 (u n - y) b := by rw [twoNorm_sub_rev x (u n) b]
  have hzero : twoNorm 𝕜 (x - y) b = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact hb.ne' hzero

/-- Every `2`-convergent sequence in a linear `2`-normed space is `2`-Cauchy. -/
theorem TwoTendsto.isTwoCauchySeq {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} {x : E} (hu : TwoTendsto 𝕜 u x) :
    IsTwoCauchySeq 𝕜 u := by
  obtain ⟨y, z, hyz⟩ := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  have hlim : ∀ w : E,
      Filter.Tendsto (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - u p.2) w) Filter.atTop (𝓝 0) := by
    intro w
    have hsum : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ twoNorm 𝕜 (u p.1 - x) w + twoNorm 𝕜 (u p.2 - x) w)
        Filter.atTop (𝓝 0) := by
      rw [← Filter.prod_atTop_atTop_eq]
      simpa using ((hu w).comp tendsto_fst).add ((hu w).comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ twoNorm_nonneg _ _) (fun p ↦ ?_)
    calc
      twoNorm 𝕜 (u p.1 - u p.2) w
        ≤ twoNorm 𝕜 (u p.1 - x) w + twoNorm 𝕜 (x - u p.2) w := twoNorm_sub_le (u p.1) x (u p.2) w
      _ = twoNorm 𝕜 (u p.1 - x) w + twoNorm 𝕜 (u p.2 - x) w := by rw [twoNorm_sub_rev x (u p.2) w]
  exact ⟨y, z, hyz, hlim y, hlim z⟩

/-- Under `WithSeminorms (twoNormSeminormFamily 𝕜 E)`, `TwoTendsto 𝕜 u x` is equivalent to
topological convergence `Tendsto u atTop (𝓝 x)`. -/
theorem twoTendsto_iff_tendsto {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) {u : ℕ → E} {x : E} :
    TwoTendsto 𝕜 u x ↔ Filter.Tendsto u Filter.atTop (𝓝 x) := by
  rw [hws.tendsto_nhds u x, twoTendsto_iff]
  refine forall_congr' fun b ↦ ?_
  simp only [twoNormSeminormFamily_apply, twoNormSeminorm_apply, Metric.tendsto_nhds, Real.dist_eq,
    sub_zero]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ Filter.eventually_congr <|
    Filter.Eventually.of_forall fun n ↦ ?_
  rw [abs_of_nonneg (twoNorm_nonneg _ _)]

/-- Sequential continuity of `twoNorm 𝕜` in its first slot: if `twoNorm 𝕜 (u n - x) y → 0`, then
`twoNorm 𝕜 (u n) y → twoNorm 𝕜 x y`. -/
theorem tendsto_twoNorm_of_tendsto_sub {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {u : ℕ → E} {x y : E}
    (h : Filter.Tendsto (fun n ↦ twoNorm 𝕜 (u n - x) y) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ twoNorm 𝕜 (u n) y) Filter.atTop (𝓝 (twoNorm 𝕜 x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_twoNorm_sub_twoNorm_le (u n) x y

/-- A **`2`-Banach space** over `𝕜` (White, 1969) is a linear `2`-normed space in which every
`2`-Cauchy sequence `2`-converges to some element of `E`. -/
class IsTwoBanachSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] : Prop where
  /-- Every `2`-Cauchy sequence in `E` admits a `2`-limit in `E`. -/
  exists_twoTendsto_of_isTwoCauchySeq :
    ∀ ⦃u : ℕ → E⦄, IsTwoCauchySeq 𝕜 u → ∃ x : E, TwoTendsto 𝕜 u x

/-- Every two-dimensional linear `2`-normed space over a complete normed field `𝕜` is a `2`-Banach
space. -/
theorem isTwoBanachSpace_of_finrank_eq_two {𝕜 E : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] (hdim : Module.finrank 𝕜 E = 2) :
    IsTwoBanachSpace 𝕜 E := by
  have : Module.Finite 𝕜 E := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun u hu ↦ ?_⟩
  obtain ⟨y, z, hyz, hy_lim, hz_lim⟩ := hu
  let B : Module.Basis (Fin 2) 𝕜 E :=
    basisOfLinearIndependentOfCardEqFinrank hyz (by simp [hdim])
  have hB0 : B 0 = y := by simp [B]
  have hB1 : B 1 = z := by simp [B]
  have hdecomp : ∀ v : E, v = (B.repr v 0) • y + (B.repr v 1) • z := by
    intro v
    conv_lhs => rw [← B.sum_repr v]
    rw [Fin.sum_univ_two, hB0, hB1]
  have hc_pos : 0 < twoNorm 𝕜 y z := twoNorm_pos_iff.mpr hyz
  have hc_ne : twoNorm 𝕜 y z ≠ 0 := hc_pos.ne'
  have hcauchy0 : CauchySeq (fun n ↦ B.repr (u n) 0) := by
    rw [Metric.cauchySeq_iff]
    have hnorm0 : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ ‖B.repr (u p.1) 0 - B.repr (u p.2) 0‖) Filter.atTop (𝓝 0) := by
      have hdiv := hz_lim.mul_const (twoNorm 𝕜 y z)⁻¹
      rw [zero_mul] at hdiv
      refine hdiv.congr fun p ↦ ?_
      have hsub : u p.1 - u p.2 =
          (B.repr (u p.1) 0 - B.repr (u p.2) 0) • y +
            (B.repr (u p.1) 1 - B.repr (u p.2) 1) • z := by
        conv_lhs => rw [hdecomp (u p.1), hdecomp (u p.2)]
        rw [sub_smul, sub_smul]
        abel
      rw [hsub, twoNorm_add_smul_left, twoNorm_smul_left, mul_inv_cancel_right₀ hc_ne]
    simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
      sub_zero, abs_norm] at hnorm0
    intro ε hε
    obtain ⟨a, b, hab⟩ := hnorm0 ε hε
    exact ⟨max a b, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact hab m n ⟨by omega, by omega⟩⟩
  have hcauchy1 : CauchySeq (fun n ↦ B.repr (u n) 1) := by
    rw [Metric.cauchySeq_iff]
    have hnorm1 : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ ‖B.repr (u p.1) 1 - B.repr (u p.2) 1‖) Filter.atTop (𝓝 0) := by
      have hdiv := hy_lim.mul_const (twoNorm 𝕜 y z)⁻¹
      rw [zero_mul] at hdiv
      refine hdiv.congr fun p ↦ ?_
      have hsub : u p.1 - u p.2 =
          (B.repr (u p.1) 1 - B.repr (u p.2) 1) • z +
            (B.repr (u p.1) 0 - B.repr (u p.2) 0) • y := by
        conv_lhs => rw [hdecomp (u p.1), hdecomp (u p.2)]
        rw [sub_smul, sub_smul]
        abel
      rw [hsub, twoNorm_add_smul_left, twoNorm_smul_left, twoNorm_comm z y,
        mul_inv_cancel_right₀ hc_ne]
    simp only [Metric.tendsto_atTop, Prod.exists, Prod.forall, Prod.mk_le_mk, Real.dist_eq,
      sub_zero, abs_norm] at hnorm1
    intro ε hε
    obtain ⟨a, b, hab⟩ := hnorm1 ε hε
    exact ⟨max a b, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact hab m n ⟨by omega, by omega⟩⟩
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hcauchy0
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hcauchy1
  refine ⟨α • y + β • z, fun w ↦ ?_⟩
  have hα0 : Filter.Tendsto (fun n ↦ ‖B.repr (u n) 0 - α‖) Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hα
  have hβ0 : Filter.Tendsto (fun n ↦ ‖B.repr (u n) 1 - β‖) Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hβ
  have hrhs : Filter.Tendsto
      (fun n ↦ ‖B.repr (u n) 0 - α‖ * twoNorm 𝕜 y w + ‖B.repr (u n) 1 - β‖ * twoNorm 𝕜 z w)
      Filter.atTop (𝓝 0) := by
    simpa using (hα0.mul_const (twoNorm 𝕜 y w)).add (hβ0.mul_const (twoNorm 𝕜 z w))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ twoNorm_nonneg _ _) (fun n ↦ ?_)
  have hdiff : u n - (α • y + β • z) =
      (B.repr (u n) 0 - α) • y + (B.repr (u n) 1 - β) • z := by
    conv_lhs => rw [hdecomp (u n)]
    rw [sub_smul, sub_smul]
    abel
  calc
    twoNorm 𝕜 (u n - (α • y + β • z)) w
      = twoNorm 𝕜 ((B.repr (u n) 0 - α) • y + (B.repr (u n) 1 - β) • z) w := by rw [hdiff]
    _ ≤ twoNorm 𝕜 ((B.repr (u n) 0 - α) • y) w + twoNorm 𝕜 ((B.repr (u n) 1 - β) • z) w :=
        twoNorm_add_le _ _ w
    _ = ‖B.repr (u n) 0 - α‖ * twoNorm 𝕜 y w + ‖B.repr (u n) 1 - β‖ * twoNorm 𝕜 z w := by
        rw [twoNorm_smul_left, twoNorm_smul_left]

end TwoBanach

/-! ### Section 5: Diminnie--Gähler--White strict convexity -/

section StrictConvexity

/-- A linear `2`-normed space over `𝕜` is **strictly convex** (Diminnie, Gähler, and White, 1974)
if `twoNorm 𝕜 x z = 1`, `twoNorm 𝕜 y z = 1`, `twoNorm 𝕜 (x + y) z = 2`, and
`z ∉ Submodule.span 𝕜 {x, y}` imply `x = y`. -/
class IsStrictlyConvexTwoNorm (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] : Prop where
  /-- Unit-area boundary segment rigidity off the shear plane `span 𝕜 {x, y}`. -/
  eq_of_twoNorm_add_eq : ∀ ⦃x y z : E⦄, twoNorm 𝕜 x z = 1 → twoNorm 𝕜 y z = 1 →
    twoNorm 𝕜 (x + y) z = 2 → z ∉ Submodule.span 𝕜 ({x, y} : Set E) → x = y

/-- Every two-dimensional linear `2`-normed space over `𝕜` (`[RCLike 𝕜]`) is strictly convex. -/
theorem isStrictlyConvexTwoNorm_of_finrank_eq_two {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] (hdim : Module.finrank 𝕜 E = 2) :
    IsStrictlyConvexTwoNorm 𝕜 E := by
  classical
  have : Module.Finite 𝕜 E := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun {x y z} hxz hyz hxyz hz ↦ ?_⟩
  have hdep : ¬ LinearIndependent 𝕜 ![x, y] := by
    intro hxy
    let B : Module.Basis (Fin 2) 𝕜 E :=
      basisOfLinearIndependentOfCardEqFinrank hxy (by simp [hdim])
    have hz_mem : z ∈ Submodule.span 𝕜 ({x, y} : Set E) := by
      have htop : Submodule.span 𝕜 (Set.range B) = ⊤ := B.span_eq
      have hrange : Set.range B = ({x, y} : Set E) := by
        ext w
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, B,
          coe_basisOfLinearIndependentOfCardEqFinrank]
        tauto
      rw [← hrange, htop]
      trivial
    exact hz hz_mem
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hxz
  rw [LinearIndependent.pair_iff' hx0, not_forall] at hdep
  obtain ⟨c, hc⟩ := hdep
  rw [not_not] at hc
  have hc_norm : ‖c‖ = 1 := by
    have h1 := hyz
    rw [← hc, twoNorm_smul_left, hxz, mul_one] at h1
    exact h1
  have h1c_norm : ‖(1 : 𝕜) + c‖ = 2 := by
    have h2 := hxyz
    have hsum : x + y = ((1 : 𝕜) + c) • x := by rw [← hc, add_smul, one_smul]
    rw [hsum, twoNorm_smul_left, hxz, mul_one] at h2
    exact h2
  have hc_sq : RCLike.re c * RCLike.re c + RCLike.im c * RCLike.im c = 1 := by
    rw [← RCLike.norm_sq_eq_def, hc_norm, one_pow]
  have h1c_sq : (1 + RCLike.re c) * (1 + RCLike.re c) + RCLike.im c * RCLike.im c = 4 := by
    have h := RCLike.norm_sq_eq_def (z := (1 : 𝕜) + c)
    simp only [map_add, RCLike.one_re, RCLike.one_im, zero_add] at h
    rw [← h, h1c_norm]
    norm_num
  have hre : RCLike.re c = 1 := by nlinarith
  have him : RCLike.im c = 0 := by nlinarith
  have hc1 : c = 1 := RCLike.ext (by simp [hre]) (by simp [him])
  rw [← hc, hc1, one_smul]

end StrictConvexity

end PaperLib.NormedSpace
