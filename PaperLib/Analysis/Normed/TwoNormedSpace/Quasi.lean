module

public import PaperLib.Analysis.Normed.TwoNormedSpace.Basic
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Pseudo Quasi 2-Normed Spaces, Quasi 2-Normed Spaces, and Directional Topologies

This module develops the foundational theory of pseudo quasi `2`-normed spaces and quasi
`2`-normed spaces over a normed field `𝕜`. Replacing the standard triangle inequality `(2N4)` of a
linear `2`-normed space by the `K`-quasi-triangle inequality
`quasiTwoNorm 𝕜 (x + y) z ≤ K * (quasiTwoNorm 𝕜 x z + quasiTwoNorm 𝕜 y z)` for a constant
`K ≥ 1` yields a `ModuleFilterBasis 𝕜 E` of directional balls and hence a canonical translation-
invariant Hausdorff vector topology (`quasiTwoNormTopology`) and additive uniformity
(`quasiTwoNormUniformSpace`).

## Main definitions

* `PaperLib.NormedSpace.PseudoQuasiTwoNormedSpace`, `PaperLib.NormedSpace.quasiTwoNorm`,
  `PaperLib.NormedSpace.quasiConst`: typeclass, explicit-scalar binary functional, and
  quasi-triangle constant `K ≥ 1`.
* `PaperLib.NormedSpace.QuasiTwoNormedSpace`,
  `PaperLib.NormedSpace.TwoNormedSpace.toQuasiTwoNormedSpace`: non-degenerate quasi `2`-normed
  spaces and canonical embedding of linear `2`-normed spaces.
* `PaperLib.NormedSpace.quasiTwoNormBall`, `PaperLib.NormedSpace.quasiTwoNormFilterBasis`,
  `PaperLib.NormedSpace.quasiTwoNormTopology`, `PaperLib.NormedSpace.quasiTwoNormUniformSpace`:
  directional balls, `ModuleFilterBasis`, induced vector topology, and right uniform structure.

## Main results

* `PaperLib.NormedSpace.quasiTwoNorm_nonneg`, `PaperLib.NormedSpace.quasiTwoNorm_sub_le`,
  `PaperLib.NormedSpace.QuasiTwoNormedSpace.one_lt_rank`,
  `PaperLib.NormedSpace.exists_quasiTwoNorm_pos_of_ne_zero`: elementary algebraic calculus,
  nonnegativity, three-point quasi-triangle inequality, rank lower bound, and point separation.
* `PaperLib.NormedSpace.t2Space_quasiTwoNormTopology`,
  `PaperLib.NormedSpace.tendsto_quasiTwoNormTopology_iff`,
  `PaperLib.NormedSpace.cauchySeq_quasiTwoNormTopology_iff`,
  `PaperLib.NormedSpace.bddAbove_quasiTwoNorm_of_cauchySeq`,
  `PaperLib.NormedSpace.quasiTwoNormTopology_toQuasiTwoNormedSpace_eq`: Hausdorff separation,
  filter/sequence convergence, Cauchy characterization, directional boundedness of Cauchy
  sequences, and agreement with the canonical seminorm topology on linear `2`-normed spaces.

## References

* S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
* A. G. White, Jr., *2-Banach spaces*, Math. Nachr. **42** (1969), 43–60.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, London Math. Soc. Lecture
  Note Ser., vol. 89, Cambridge University Press, 1984.
* Mehmet Kir, Mehmet Acikgoz, *A study involving the completion of quasi 2-normed space*,
  arXiv:1201.1319 (2012) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace PaperLib.NormedSpace

/-! ### Section 1: Pseudo quasi 2-normed and quasi 2-normed spaces -/

/-- A **pseudo quasi `2`-normed space** over a normed field `𝕜` is a `𝕜`-module `E` equipped with
a binary map `quasiTwoNorm' : E → E → ℝ` and a constant `quasiConst' ≥ 1` that vanishes on
`𝕜`-linearly dependent pairs, is symmetric, scales homogeneously by `‖c‖`, and satisfies the
`quasiConst'`-quasi-triangle inequality in its first argument. -/
class PseudoQuasiTwoNormedSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] where
  /-- Underlying binary pseudo quasi `2`-norm map `E → E → ℝ`. Prefer `quasiTwoNorm 𝕜`. -/
  quasiTwoNorm' : E → E → ℝ
  /-- Quasi-triangle constant `K ≥ 1`. Prefer `quasiConst 𝕜 E`. -/
  quasiConst' : ℝ
  /-- Lower bound `1 ≤ K` on the quasi-triangle constant. -/
  one_le_quasiConst' : 1 ≤ quasiConst'
  /-- Vanishing on `𝕜`-linearly dependent pairs. -/
  quasiTwoNorm_eq_zero_of_not_linearIndependent' :
    ∀ {x y : E}, ¬ LinearIndependent 𝕜 ![x, y] → quasiTwoNorm' x y = 0
  /-- Symmetry of the pseudo quasi `2`-norm. -/
  quasiTwoNorm_comm' : ∀ x y : E, quasiTwoNorm' x y = quasiTwoNorm' y x
  /-- Scalar homogeneity in the first argument. -/
  quasiTwoNorm_smul_left' : ∀ (c : 𝕜) (x y : E), quasiTwoNorm' (c • x) y = ‖c‖ * quasiTwoNorm' x y
  /-- Quasi-triangle inequality in the first argument. -/
  quasiTwoNorm_add_le' :
    ∀ x y z : E, quasiTwoNorm' (x + y) z ≤ quasiConst' * (quasiTwoNorm' x z + quasiTwoNorm' y z)

/-- The explicit-scalar binary (pseudo) quasi `2`-norm `quasiTwoNorm 𝕜 x y` on `E`. -/
@[expose]
def quasiTwoNorm (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] (x y : E) : ℝ :=
  PseudoQuasiTwoNormedSpace.quasiTwoNorm' (𝕜 := 𝕜) x y

/-- Definitional unfolding of `quasiTwoNorm`. -/
theorem quasiTwoNorm_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] :
    quasiTwoNorm 𝕜 (E := E) = PseudoQuasiTwoNormedSpace.quasiTwoNorm' (𝕜 := 𝕜) := rfl

/-- The quasi-triangle constant `K ≥ 1` of a `PseudoQuasiTwoNormedSpace 𝕜 E`. -/
@[expose]
def quasiConst (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] : ℝ :=
  PseudoQuasiTwoNormedSpace.quasiConst' (𝕜 := 𝕜) (E := E)

/-- Definitional unfolding of `quasiConst`. -/
theorem quasiConst_def (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] :
    quasiConst 𝕜 E = PseudoQuasiTwoNormedSpace.quasiConst' (𝕜 := 𝕜) (E := E) := rfl

section PseudoQuasiAlgebra

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [PseudoQuasiTwoNormedSpace 𝕜 E]

/-- The quasi-triangle constant satisfies `1 ≤ quasiConst 𝕜 E`. -/
theorem one_le_quasiConst : 1 ≤ quasiConst 𝕜 E :=
  PseudoQuasiTwoNormedSpace.one_le_quasiConst' (𝕜 := 𝕜) (E := E)

/-- The quasi-triangle constant is strictly positive. -/
theorem quasiConst_pos : 0 < quasiConst 𝕜 E :=
  lt_of_lt_of_le one_pos one_le_quasiConst

/-- Every `𝕜`-linearly dependent pair has `quasiTwoNorm 𝕜 x y = 0`. -/
theorem quasiTwoNorm_eq_zero_of_not_linearIndependent {x y : E}
    (h : ¬ LinearIndependent 𝕜 ![x, y]) : quasiTwoNorm 𝕜 x y = 0 :=
  PseudoQuasiTwoNormedSpace.quasiTwoNorm_eq_zero_of_not_linearIndependent' h

/-- Symmetry of `quasiTwoNorm 𝕜`. -/
theorem quasiTwoNorm_comm (x y : E) : quasiTwoNorm 𝕜 x y = quasiTwoNorm 𝕜 y x :=
  PseudoQuasiTwoNormedSpace.quasiTwoNorm_comm' x y

/-- Scalar homogeneity of `quasiTwoNorm 𝕜` in its first argument. -/
theorem quasiTwoNorm_smul_left (c : 𝕜) (x y : E) :
    quasiTwoNorm 𝕜 (c • x) y = ‖c‖ * quasiTwoNorm 𝕜 x y :=
  PseudoQuasiTwoNormedSpace.quasiTwoNorm_smul_left' c x y

/-- Scalar homogeneity of `quasiTwoNorm 𝕜` in its second argument. -/
theorem quasiTwoNorm_smul_right (c : 𝕜) (x y : E) :
    quasiTwoNorm 𝕜 x (c • y) = ‖c‖ * quasiTwoNorm 𝕜 x y := by
  rw [quasiTwoNorm_comm, quasiTwoNorm_smul_left, quasiTwoNorm_comm]

/-- Quasi-triangle inequality of `quasiTwoNorm 𝕜` in its first argument. -/
theorem quasiTwoNorm_add_le (x y z : E) :
    quasiTwoNorm 𝕜 (x + y) z ≤ quasiConst 𝕜 E * (quasiTwoNorm 𝕜 x z + quasiTwoNorm 𝕜 y z) :=
  PseudoQuasiTwoNormedSpace.quasiTwoNorm_add_le' x y z

/-- Quasi-triangle inequality of `quasiTwoNorm 𝕜` in its second argument. -/
theorem quasiTwoNorm_add_right_le (x y z : E) :
    quasiTwoNorm 𝕜 x (y + z) ≤ quasiConst 𝕜 E * (quasiTwoNorm 𝕜 x y + quasiTwoNorm 𝕜 x z) := by
  rw [quasiTwoNorm_comm x (y + z), quasiTwoNorm_comm x y, quasiTwoNorm_comm x z]
  exact quasiTwoNorm_add_le y z x

@[simp, grind =]
theorem quasiTwoNorm_zero_left (y : E) : quasiTwoNorm 𝕜 0 y = 0 := by
  simpa using quasiTwoNorm_smul_left (0 : 𝕜) 0 y

@[simp, grind =]
theorem quasiTwoNorm_zero_right (x : E) : quasiTwoNorm 𝕜 x 0 = 0 := by
  rw [quasiTwoNorm_comm, quasiTwoNorm_zero_left]

@[simp, grind =]
theorem quasiTwoNorm_self (x : E) : quasiTwoNorm 𝕜 x x = 0 := by
  apply quasiTwoNorm_eq_zero_of_not_linearIndependent
  intro hli
  have h01 : (0 : Fin 2) = 1 := hli.injective (by simp)
  exact Fin.zero_ne_one h01

@[simp, grind =]
theorem quasiTwoNorm_neg_left (x y : E) : quasiTwoNorm 𝕜 (-x) y = quasiTwoNorm 𝕜 x y := by
  rw [← neg_one_smul 𝕜 x, quasiTwoNorm_smul_left, norm_neg, norm_one, one_mul]

@[simp, grind =]
theorem quasiTwoNorm_neg_right (x y : E) : quasiTwoNorm 𝕜 x (-y) = quasiTwoNorm 𝕜 x y := by
  rw [quasiTwoNorm_comm, quasiTwoNorm_neg_left, quasiTwoNorm_comm]

/-- Reversal of subtraction in the first slot of `quasiTwoNorm 𝕜`. -/
theorem quasiTwoNorm_sub_rev (x y z : E) :
    quasiTwoNorm 𝕜 (x - y) z = quasiTwoNorm 𝕜 (y - x) z := by
  rw [← neg_sub y x, quasiTwoNorm_neg_left]

/-- Nonnegativity of `quasiTwoNorm 𝕜`. -/
theorem quasiTwoNorm_nonneg (x y : E) : 0 ≤ quasiTwoNorm 𝕜 x y := by
  have h : (0 : ℝ) ≤ quasiConst 𝕜 E * (quasiTwoNorm 𝕜 x y + quasiTwoNorm 𝕜 (-x) y) := by
    simpa [add_neg_cancel] using quasiTwoNorm_add_le x (-x) y
  rw [quasiTwoNorm_neg_left] at h
  have hpos : 0 < quasiConst 𝕜 E := quasiConst_pos (𝕜 := 𝕜) (E := E)
  nlinarith

/-- Three-point quasi-triangle inequality in the first argument of `quasiTwoNorm 𝕜`. -/
theorem quasiTwoNorm_sub_le (x y z w : E) :
    quasiTwoNorm 𝕜 (x - z) w ≤
      quasiConst 𝕜 E * (quasiTwoNorm 𝕜 (x - y) w + quasiTwoNorm 𝕜 (y - z) w) := by
  simpa [sub_add_sub_cancel] using quasiTwoNorm_add_le (x - y) (y - z) w

end PseudoQuasiAlgebra

/-- A **quasi `2`-normed space** over a normed field `𝕜` is a pseudo quasi `2`-normed space
admitting a `𝕜`-linearly independent pair whose binary map vanishes precisely on `𝕜`-linearly
dependent pairs. -/
class QuasiTwoNormedSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    extends PseudoQuasiTwoNormedSpace 𝕜 E where
  /-- Existence of at least one `𝕜`-linearly independent pair in `E`. -/
  exists_linearIndependent_pair : ∃ u v : E, LinearIndependent 𝕜 ![u, v]
  /-- Non-degeneracy: vanishing characterizes `𝕜`-linear dependence. -/
  quasiTwoNorm_eq_zero_iff' : ∀ x y : E, quasiTwoNorm' x y = 0 ↔ ¬ LinearIndependent 𝕜 ![x, y]

section QuasiAlgebra

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [QuasiTwoNormedSpace 𝕜 E]

/-- `quasiTwoNorm 𝕜 x y = 0` if and only if `![x, y]` is not `𝕜`-linearly independent. -/
theorem quasiTwoNorm_eq_zero_iff {x y : E} :
    quasiTwoNorm 𝕜 x y = 0 ↔ ¬ LinearIndependent 𝕜 ![x, y] :=
  QuasiTwoNormedSpace.quasiTwoNorm_eq_zero_iff' x y

/-- `quasiTwoNorm 𝕜 x y ≠ 0` if and only if `![x, y]` is `𝕜`-linearly independent. -/
theorem quasiTwoNorm_ne_zero_iff {x y : E} :
    quasiTwoNorm 𝕜 x y ≠ 0 ↔ LinearIndependent 𝕜 ![x, y] := by
  classical
  simpa using (quasiTwoNorm_eq_zero_iff (𝕜 := 𝕜) (x := x) (y := y)).not

/-- Strict positivity `0 < quasiTwoNorm 𝕜 x y` characterizes `𝕜`-linear independence of
`![x, y]`. -/
theorem quasiTwoNorm_pos_iff {x y : E} :
    0 < quasiTwoNorm 𝕜 x y ↔ LinearIndependent 𝕜 ![x, y] := by
  rw [lt_iff_le_and_ne, ne_comm, quasiTwoNorm_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨quasiTwoNorm_nonneg x y, h⟩⟩

/-- Every quasi `2`-normed space has `𝕜`-rank strictly greater than `1`. -/
theorem QuasiTwoNormedSpace.one_lt_rank : (1 : Cardinal) < Module.rank 𝕜 E := by
  obtain ⟨u, v, huv⟩ := QuasiTwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 E := by
    simpa using huv.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

/-- Point separation by `quasiTwoNorm 𝕜`: for every nonzero `x ≠ 0`, there exists `b : E` with
`0 < quasiTwoNorm 𝕜 x b`. -/
theorem exists_quasiTwoNorm_pos_of_ne_zero {x : E} (hx : x ≠ 0) :
    ∃ b : E, 0 < quasiTwoNorm 𝕜 x b := by
  classical
  obtain ⟨u, v, huv⟩ := QuasiTwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  by_contra! h
  have hxu : ¬ LinearIndependent 𝕜 ![x, u] := by
    rw [← quasiTwoNorm_eq_zero_iff]
    exact le_antisymm (h u) (quasiTwoNorm_nonneg x u)
  have hxv : ¬ LinearIndependent 𝕜 ![x, v] := by
    rw [← quasiTwoNorm_eq_zero_iff]
    exact le_antisymm (h v) (quasiTwoNorm_nonneg x v)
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

end QuasiAlgebra

/-- Every quasi `2`-normed space is nontrivial. -/
theorem QuasiTwoNormedSpace.nontrivial (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [QuasiTwoNormedSpace 𝕜 E] : Nontrivial E := by
  obtain ⟨u, v, huv⟩ := QuasiTwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜) (E := E)
  refine ⟨⟨u, 0, ?_⟩⟩
  simpa using huv.ne_zero (0 : Fin 2)

/-- Every linear `2`-normed space is canonically a quasi `2`-normed space with constant `1`. -/
@[expose, instance_reducible]
def TwoNormedSpace.toQuasiTwoNormedSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] : QuasiTwoNormedSpace 𝕜 E where
  quasiTwoNorm' := twoNorm 𝕜
  quasiConst' := 1
  one_le_quasiConst' := le_rfl
  quasiTwoNorm_eq_zero_of_not_linearIndependent' h := twoNorm_eq_zero_iff.mpr h
  quasiTwoNorm_comm' := twoNorm_comm
  quasiTwoNorm_smul_left' := twoNorm_smul_left
  quasiTwoNorm_add_le' x y z := by
    rw [one_mul]
    exact twoNorm_add_le x y z
  exists_linearIndependent_pair := TwoNormedSpace.exists_linearIndependent_pair (𝕜 := 𝕜)
  quasiTwoNorm_eq_zero_iff' _ _ := twoNorm_eq_zero_iff

@[simp, grind =]
theorem toQuasiTwoNormedSpace_quasiTwoNorm (𝕜 : Type*) {E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] (x y : E) :
    @quasiTwoNorm 𝕜 E _ _ _ (TwoNormedSpace.toQuasiTwoNormedSpace 𝕜 E).toPseudoQuasiTwoNormedSpace
      x y = twoNorm 𝕜 x y := rfl

@[simp, grind =]
theorem toQuasiTwoNormedSpace_quasiConst (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] :
    @quasiConst 𝕜 E _ _ _ (TwoNormedSpace.toQuasiTwoNormedSpace 𝕜 E).toPseudoQuasiTwoNormedSpace =
      1 := rfl

/-! ### Section 2: Directional topology, uniformity, convergence, and boundedness -/

section DirectionalTopology

/-- The directional ball around `0` indexed by a finite set of directions `F : Finset E` and
radius `r : ℝ`: `{x : E | ∀ z ∈ F, quasiTwoNorm 𝕜 x z < r}`. -/
@[expose]
def quasiTwoNormBall (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] (F : Finset E) (r : ℝ) : Set E :=
  {x : E | ∀ z ∈ F, quasiTwoNorm 𝕜 x z < r}

/-- Definitional unfolding of `quasiTwoNormBall`. -/
theorem quasiTwoNormBall_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] (F : Finset E) (r : ℝ) :
    quasiTwoNormBall 𝕜 F r = {x : E | ∀ z ∈ F, quasiTwoNorm 𝕜 x z < r} := rfl

@[grind =]
theorem mem_quasiTwoNormBall_iff {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] {F : Finset E} {r : ℝ} {x : E} :
    x ∈ quasiTwoNormBall 𝕜 F r ↔ ∀ z ∈ F, quasiTwoNorm 𝕜 x z < r := Iff.rfl

/-- `0` lies in every `quasiTwoNormBall 𝕜 F r` of positive radius `0 < r`. -/
theorem zero_mem_quasiTwoNormBall {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoQuasiTwoNormedSpace 𝕜 E] (F : Finset E) {r : ℝ} (hr : 0 < r) :
    (0 : E) ∈ quasiTwoNormBall 𝕜 F r := fun z _ ↦ by
  simpa using hr

/-- The canonical `ModuleFilterBasis 𝕜 E` generated by finite directional balls
`quasiTwoNormBall 𝕜 F r` (`r > 0`) on a `PseudoQuasiTwoNormedSpace 𝕜 E`. -/
noncomputable def quasiTwoNormFilterBasis (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [PseudoQuasiTwoNormedSpace 𝕜 E] : ModuleFilterBasis 𝕜 E where
  sets := {U : Set E | ∃ (F : Finset E) (r : ℝ), 0 < r ∧ U = quasiTwoNormBall 𝕜 F r}
  nonempty := ⟨Set.univ, ∅, 1, one_pos, by ext; simp [mem_quasiTwoNormBall_iff]⟩
  inter_sets := by
    classical
    rintro U₁ U₂ ⟨F₁, r₁, hr₁, rfl⟩ ⟨F₂, r₂, hr₂, rfl⟩
    refine ⟨quasiTwoNormBall 𝕜 (F₁ ∪ F₂) (min r₁ r₂),
      ⟨F₁ ∪ F₂, min r₁ r₂, lt_min hr₁ hr₂, rfl⟩, fun x hx ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
    · exact lt_of_lt_of_le (hx z (Finset.mem_union_left F₂ hz)) (min_le_left _ _)
    · exact lt_of_lt_of_le (hx z (Finset.mem_union_right F₁ hz)) (min_le_right _ _)
  zero' := by
    rintro U ⟨F, r, hr, rfl⟩
    exact zero_mem_quasiTwoNormBall F hr
  add' := by
    rintro U ⟨F, r, hr, rfl⟩
    have hK : 0 < quasiConst 𝕜 E := quasiConst_pos (𝕜 := 𝕜) (E := E)
    refine ⟨quasiTwoNormBall 𝕜 F (r / (2 * quasiConst 𝕜 E)),
      ⟨F, r / (2 * quasiConst 𝕜 E), div_pos hr (by positivity), rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩ z hz
    have hx' : quasiTwoNorm 𝕜 x z < r / (2 * quasiConst 𝕜 E) := hx z hz
    have hy' : quasiTwoNorm 𝕜 y z < r / (2 * quasiConst 𝕜 E) := hy z hz
    calc
      quasiTwoNorm 𝕜 (x + y) z
        ≤ quasiConst 𝕜 E * (quasiTwoNorm 𝕜 x z + quasiTwoNorm 𝕜 y z) := quasiTwoNorm_add_le x y z
      _ < quasiConst 𝕜 E * (r / (2 * quasiConst 𝕜 E) + r / (2 * quasiConst 𝕜 E)) := by
          gcongr
      _ = r := by
          rw [← two_mul]
          field_simp [hK.ne']
  neg' := by
    rintro U ⟨F, r, hr, rfl⟩
    refine ⟨quasiTwoNormBall 𝕜 F r, ⟨F, r, hr, rfl⟩, fun x hx z hz ↦ ?_⟩
    simpa [quasiTwoNorm_neg_left] using hx z hz
  conj' := by
    rintro x₀ U ⟨F, r, hr, rfl⟩
    refine ⟨quasiTwoNormBall 𝕜 F r, ⟨F, r, hr, rfl⟩, fun y hy z hz ↦ ?_⟩
    simpa [add_sub_cancel_right] using hy z hz
  smul' := by
    rintro U ⟨F, r, hr, rfl⟩
    refine ⟨Metric.ball (0 : 𝕜) 1, Metric.ball_mem_nhds 0 one_pos,
      quasiTwoNormBall 𝕜 F r, ⟨F, r, hr, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, x, hx, rfl⟩ z hz
    rw [Metric.mem_ball, dist_zero_right] at hc
    rw [quasiTwoNorm_smul_left]
    have hxz : 0 ≤ quasiTwoNorm 𝕜 x z := quasiTwoNorm_nonneg x z
    have hx' : quasiTwoNorm 𝕜 x z < r := hx z hz
    nlinarith
  smul_left' := by
    rintro c₀ U ⟨F, r, hr, rfl⟩
    refine ⟨quasiTwoNormBall 𝕜 F (r / (‖c₀‖ + 1)),
      ⟨F, r / (‖c₀‖ + 1), div_pos hr (by positivity), rfl⟩, fun x hx z hz ↦ ?_⟩
    change quasiTwoNorm 𝕜 (c₀ • x) z < r
    rw [quasiTwoNorm_smul_left]
    have hx' : quasiTwoNorm 𝕜 x z < r / (‖c₀‖ + 1) := hx z hz
    have hc1 : ‖c₀‖ < ‖c₀‖ + 1 := lt_add_one ‖c₀‖
    have hmul : ‖c₀‖ * quasiTwoNorm 𝕜 x z < (‖c₀‖ + 1) * (r / (‖c₀‖ + 1)) := by
      rcases eq_or_lt_of_le (norm_nonneg c₀) with hc0 | hc0
      · rw [← hc0, zero_mul]
        positivity
      · exact mul_lt_mul' hc1.le hx' (quasiTwoNorm_nonneg x z) (by positivity)
    simpa [mul_div_cancel₀ _ (show (‖c₀‖ + 1 : ℝ) ≠ 0 by positivity)] using hmul
  smul_right' := by
    rintro m₀ U ⟨F, r, hr, rfl⟩
    let M : ℝ := ∑ z ∈ F, quasiTwoNorm 𝕜 m₀ z + 1
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ z ∈ F, quasiTwoNorm 𝕜 m₀ z :=
        Finset.sum_nonneg fun z _ ↦ quasiTwoNorm_nonneg m₀ z
      linarith
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : 𝕜) (div_pos hr hM_pos)) ?_
    intro c hc z hz
    rw [Metric.mem_ball, dist_zero_right] at hc
    rw [quasiTwoNorm_smul_left]
    have hm_le : quasiTwoNorm 𝕜 m₀ z < M := by
      have hsingle : quasiTwoNorm 𝕜 m₀ z ≤ ∑ w ∈ F, quasiTwoNorm 𝕜 m₀ w :=
        Finset.single_le_sum (fun w _ ↦ quasiTwoNorm_nonneg m₀ w) hz
      dsimp [M]
      linarith
    have h1 : ‖c‖ * quasiTwoNorm 𝕜 m₀ z ≤ ‖c‖ * M :=
      mul_le_mul_of_nonneg_left hm_le.le (norm_nonneg c)
    have h2 : ‖c‖ * M < (r / M) * M := mul_lt_mul_of_pos_right hc hM_pos
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h2
    exact h1.trans_lt h2

/-- The canonical vector topology on a `PseudoQuasiTwoNormedSpace 𝕜 E`, generated by finite
intersections of directional balls `quasiTwoNormBall 𝕜 F r`. -/
@[expose, instance_reducible]
noncomputable def quasiTwoNormTopology (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [PseudoQuasiTwoNormedSpace 𝕜 E] : TopologicalSpace E :=
  (quasiTwoNormFilterBasis 𝕜 E).topology

/-- Definitional unfolding of `quasiTwoNormTopology`. -/
theorem quasiTwoNormTopology_def (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [PseudoQuasiTwoNormedSpace 𝕜 E] :
    quasiTwoNormTopology 𝕜 E = (quasiTwoNormFilterBasis 𝕜 E).topology := rfl

/-- The canonical translation-invariant additive uniformity on a `PseudoQuasiTwoNormedSpace 𝕜 E`
associated to `quasiTwoNormTopology 𝕜 E`. -/
@[expose, instance_reducible]
noncomputable def quasiTwoNormUniformSpace (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [PseudoQuasiTwoNormedSpace 𝕜 E] : UniformSpace E :=
  (quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.uniformSpace

/-- Definitional unfolding of `quasiTwoNormUniformSpace`. -/
theorem quasiTwoNormUniformSpace_def (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [PseudoQuasiTwoNormedSpace 𝕜 E] :
    quasiTwoNormUniformSpace 𝕜 E =
      (quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.uniformSpace := rfl

section TopologyProperties

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [PseudoQuasiTwoNormedSpace 𝕜 E]

/-- `quasiTwoNormTopology 𝕜 E` makes `E` a topological additive group. -/
theorem isTopologicalAddGroup_quasiTwoNormTopology :
    @IsTopologicalAddGroup E (quasiTwoNormTopology 𝕜 E) _ :=
  (quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.isTopologicalAddGroup

/-- `quasiTwoNormTopology 𝕜 E` makes `E` a topological vector space over `𝕜`. -/
theorem continuousSMul_quasiTwoNormTopology :
    @ContinuousSMul 𝕜 E _ _ (quasiTwoNormTopology 𝕜 E) :=
  (quasiTwoNormFilterBasis 𝕜 E).continuousSMul

/-- `quasiTwoNormUniformSpace 𝕜 E` makes `E` a uniform additive group. -/
theorem isUniformAddGroup_quasiTwoNormUniformSpace :
    @IsUniformAddGroup E (quasiTwoNormUniformSpace 𝕜 E) _ :=
  (quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.isUniformAddGroup

/-- The topology of `quasiTwoNormUniformSpace 𝕜 E` is `quasiTwoNormTopology 𝕜 E`. -/
theorem toTopologicalSpace_quasiTwoNormUniformSpace :
    (quasiTwoNormUniformSpace 𝕜 E).toTopologicalSpace = quasiTwoNormTopology 𝕜 E := rfl

/-- Neighborhood characterization at `0` in `quasiTwoNormTopology 𝕜 E`. -/
theorem mem_nhds_zero_quasiTwoNormTopology_iff {U : Set E} :
    U ∈ @nhds E (quasiTwoNormTopology 𝕜 E) 0 ↔
      ∃ (F : Finset E) (r : ℝ), 0 < r ∧ quasiTwoNormBall 𝕜 F r ⊆ U := by
  let _ := quasiTwoNormTopology 𝕜 E
  have hbasis := (quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.nhds_zero_hasBasis
  rw [hbasis.mem_iff]
  constructor
  · rintro ⟨V, ⟨F, r, hr, rfl⟩, hVU⟩
    exact ⟨F, r, hr, hVU⟩
  · rintro ⟨F, r, hr, hFU⟩
    exact ⟨quasiTwoNormBall 𝕜 F r, ⟨F, r, hr, rfl⟩, hFU⟩

/-- Characterization of filter convergence in `quasiTwoNormTopology 𝕜 E`: `u` tends to `x` if and
only if `quasiTwoNorm 𝕜 (u n - x) z → 0` for every direction `z : E`. -/
theorem tendsto_quasiTwoNormTopology_iff {ι : Type*} {l : Filter ι} {u : ι → E} {x : E} :
    Filter.Tendsto u l (@nhds E (quasiTwoNormTopology 𝕜 E) x) ↔
      ∀ z : E, Filter.Tendsto (fun n ↦ quasiTwoNorm 𝕜 (u n - x) z) l (𝓝 0) := by
  let _ : TopologicalSpace E := quasiTwoNormTopology 𝕜 E
  have _ : IsTopologicalAddGroup E := isTopologicalAddGroup_quasiTwoNormTopology
  rw [← tendsto_sub_nhds_zero_iff]
  constructor
  · intro h z
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball : quasiTwoNormBall 𝕜 {z} ε ∈ 𝓝 (0 : E) :=
      mem_nhds_zero_quasiTwoNormTopology_iff.mpr ⟨{z}, ε, hε, Set.Subset.rfl⟩
    filter_upwards [h hball] with n hn
    have hnz : quasiTwoNorm 𝕜 (u n - x) z < ε :=
      (mem_quasiTwoNormBall_iff.mp hn) z (Finset.mem_singleton_self z)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _)]
    exact hnz
  · intro h U hU
    obtain ⟨F, r, hr, hFU⟩ := mem_nhds_zero_quasiTwoNormTopology_iff.mp hU
    have hF : ∀ z ∈ F, ∀ᶠ n in l, quasiTwoNorm 𝕜 (u n - x) z < r := by
      intro z _
      have hz := Metric.tendsto_nhds.mp (h z) r hr
      filter_upwards [hz] with n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _)] at hn
    have hall : ∀ᶠ n in l, ∀ z ∈ F, quasiTwoNorm 𝕜 (u n - x) z < r :=
      (Filter.eventually_all_finset F).mpr hF
    exact Filter.mem_of_superset hall hFU

/-- Sequential convergence in `quasiTwoNormTopology 𝕜 E`. -/
theorem tendsto_atTop_quasiTwoNormTopology_iff {u : ℕ → E} {x : E} :
    Filter.Tendsto u Filter.atTop (@nhds E (quasiTwoNormTopology 𝕜 E) x) ↔
      ∀ z : E, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, quasiTwoNorm 𝕜 (u n - x) z < ε := by
  rw [tendsto_quasiTwoNormTopology_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ exists_congr fun N ↦
    forall₂_congr fun n _ ↦ ?_
  rw [abs_of_nonneg (quasiTwoNorm_nonneg _ _)]

/-- Cauchy sequence characterization in `quasiTwoNormUniformSpace 𝕜 E`: `u : ℕ → E` is Cauchy if
and only if `quasiTwoNorm 𝕜 (u m - u n) z → 0` for every direction `z : E`. -/
theorem cauchySeq_quasiTwoNormTopology_iff {u : ℕ → E} :
    @CauchySeq E ℕ (quasiTwoNormUniformSpace 𝕜 E) _ u ↔
      ∀ z : E, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, quasiTwoNorm 𝕜 (u m - u n) z < ε := by
  let _ : UniformSpace E := quasiTwoNormUniformSpace 𝕜 E
  have _ : IsUniformAddGroup E := isUniformAddGroup_quasiTwoNormUniformSpace
  change Cauchy (Filter.map u Filter.atTop) ↔ _
  rw [(quasiTwoNormFilterBasis 𝕜 E).toAddGroupFilterBasis.cauchy_iff]
  constructor
  · rintro ⟨_, h⟩ z ε hε
    obtain ⟨M, hM, hball⟩ := h (quasiTwoNormBall 𝕜 {z} ε) ⟨{z}, ε, hε, rfl⟩
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hM
    obtain ⟨N, hN⟩ := hM
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_mem : u m ∈ M := hN m hm
    have hn_mem : u n ∈ M := hN n hn
    have hdiff := hball (u n) hn_mem (u m) hm_mem
    exact (mem_quasiTwoNormBall_iff.mp hdiff) z (Finset.mem_singleton_self z)
  · intro h
    refine ⟨Filter.map_neBot, ?_⟩
    rintro U ⟨F, r, hr, rfl⟩
    choose N hN using fun z ↦ h z r hr
    let N₀ : ℕ := F.sup N
    refine ⟨u '' Set.Ici N₀, Filter.image_mem_map (Filter.Ici_mem_atTop N₀), ?_⟩
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ z hz
    have hNz : N z ≤ N₀ := Finset.le_sup hz
    exact hN z m (le_trans hNz hm) n (le_trans hNz hn)

/-- Every Cauchy sequence in `quasiTwoNormUniformSpace 𝕜 E` is bounded in each directional
quasi-seminorm `n ↦ quasiTwoNorm 𝕜 (u n) z`. -/
theorem bddAbove_quasiTwoNorm_of_cauchySeq {u : ℕ → E}
    (hu : @CauchySeq E ℕ (quasiTwoNormUniformSpace 𝕜 E) _ u) (z : E) :
    BddAbove (Set.range fun n ↦ quasiTwoNorm 𝕜 (u n) z) := by
  obtain ⟨N, hN⟩ := cauchySeq_quasiTwoNormTopology_iff.mp hu z 1 one_pos
  let K : ℝ := quasiConst 𝕜 E
  let M_tail : ℝ := K * (1 + quasiTwoNorm 𝕜 (u N) z)
  let M_init : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ quasiTwoNorm 𝕜 (u n) z
  refine ⟨max M_tail M_init, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (fun k ↦ quasiTwoNorm 𝕜 (u k) z) (Finset.mem_range.mpr (by omega))
  · refine le_trans ?_ (le_max_left _ _)
    have hge : N ≤ n := by omega
    have h1 : quasiTwoNorm 𝕜 (u n - u N) z < 1 := hN n hge N le_rfl
    have hsplit : u n = (u n - u N) + u N := by abel
    have hle := quasiTwoNorm_add_le (𝕜 := 𝕜) (u n - u N) (u N) z
    rw [← hsplit] at hle
    have hK : 0 < quasiConst 𝕜 E := quasiConst_pos (𝕜 := 𝕜) (E := E)
    dsimp [M_tail, K]
    nlinarith

end TopologyProperties

/-- In a non-degenerate `QuasiTwoNormedSpace 𝕜 E`, `quasiTwoNormTopology 𝕜 E` is Hausdorff
(`T2Space`). -/
theorem t2Space_quasiTwoNormTopology {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [QuasiTwoNormedSpace 𝕜 E] : @T2Space E (quasiTwoNormTopology 𝕜 E) := by
  let _ : TopologicalSpace E := quasiTwoNormTopology 𝕜 E
  have _ : IsTopologicalAddGroup E := isTopologicalAddGroup_quasiTwoNormTopology
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  obtain ⟨b, hb⟩ := exists_quasiTwoNorm_pos_of_ne_zero (𝕜 := 𝕜) hx
  refine ⟨quasiTwoNormBall 𝕜 {b} (quasiTwoNorm 𝕜 x b),
    mem_nhds_zero_quasiTwoNormTopology_iff.mpr ⟨{b}, quasiTwoNorm 𝕜 x b, hb, Set.Subset.rfl⟩, ?_⟩
  intro hx_mem
  have hx_lt := (mem_quasiTwoNormBall_iff.mp hx_mem) b (Finset.mem_singleton_self b)
  exact lt_irrefl _ hx_lt

/-- On any `TwoNormedSpace 𝕜 E`, `quasiTwoNormTopology 𝕜 E` induced via
`TwoNormedSpace.toQuasiTwoNormedSpace` coincides with `twoNormTopology 𝕜 E`. -/
theorem quasiTwoNormTopology_toQuasiTwoNormedSpace_eq (𝕜 E : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] :
    @quasiTwoNormTopology 𝕜 E _ _ _
        (TwoNormedSpace.toQuasiTwoNormedSpace 𝕜 E).toPseudoQuasiTwoNormedSpace =
      twoNormTopology 𝕜 E := by
  let instQ : PseudoQuasiTwoNormedSpace 𝕜 E :=
    (TwoNormedSpace.toQuasiTwoNormedSpace 𝕜 E).toPseudoQuasiTwoNormedSpace
  let _ : TopologicalSpace E := twoNormTopology 𝕜 E
  have h₁ : @IsTopologicalAddGroup E (@quasiTwoNormTopology 𝕜 E _ _ _ instQ) _ :=
    @isTopologicalAddGroup_quasiTwoNormTopology 𝕜 E _ _ _ instQ
  have h₂ : @IsTopologicalAddGroup E (twoNormTopology 𝕜 E) _ :=
    @WithSeminorms.isTopologicalAddGroup _ _ _ _ _ _ _ _ (withSeminorms_twoNormTopology 𝕜 E)
  refine @IsTopologicalAddGroup.ext _ _ (@quasiTwoNormTopology 𝕜 E _ _ _ instQ)
    (twoNormTopology 𝕜 E) h₁ h₂ ?_
  refine Filter.ext fun U ↦ ?_
  have hmem1 := @mem_nhds_zero_quasiTwoNormTopology_iff 𝕜 E _ _ _ instQ U
  rw [hmem1, (withSeminorms_twoNormTopology 𝕜 E).hasBasis_zero_ball.mem_iff]
  constructor
  · rintro ⟨F, r, hr, hFU⟩
    refine ⟨(F, r), hr, fun x hx ↦ hFU (fun z hz ↦ ?_)⟩
    rw [Seminorm.mem_ball_zero] at hx
    have hle : twoNormSeminorm 𝕜 z x ≤ (F.sup (twoNormSeminormFamily 𝕜 E)) x := by
      simpa only [twoNormSeminormFamily_apply] using
        (Finset.le_sup (f := twoNormSeminormFamily 𝕜 E) hz) x
    simpa only [instQ, toQuasiTwoNormedSpace_quasiTwoNorm, twoNormSeminorm_apply] using
      lt_of_le_of_lt hle hx
  · rintro ⟨⟨F, r⟩, hr, hFU⟩
    refine ⟨F, r, hr, fun x hx ↦ hFU ?_⟩
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun z hz ↦ ?_
    simpa only [twoNormSeminormFamily_apply, twoNormSeminorm_apply,
      instQ, toQuasiTwoNormedSpace_quasiTwoNorm] using hx z hz

end DirectionalTopology

end PaperLib.NormedSpace
