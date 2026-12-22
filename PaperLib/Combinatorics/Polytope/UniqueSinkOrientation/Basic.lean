module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Combinatorics.Polytope.CubeCover.Basic
public import Mathlib.Basic.SetLike.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Sink Orientations of the Boolean Hypercube: Foundations

This module develops the foundational definitions and structural API for orientations, subcubes,
unique sink orientations (USOs), and decomposable (combed) orientations of the $n$-dimensional
Boolean hypercube $\{0, 1\}^n$:

1. **Bit-flipping (`PaperLib.BooleanCube.flipBit`)**: flipping coordinate `i : Fin n` of a Boolean
   configuration `v : Fin n → Bool`, involution and injectivity lemmas, and compatibility
   `PaperLib.BooleanCube.euclidVertex_flipBit` with `PaperLib.BooleanCube.flipCoord`.
2. **Cube orientations (`PaperLib.BooleanCube.CubeOrientation`)**: edge-consistent orientations of
   the $n$-cube represented by `pointsUp : (Fin n → Bool) → Fin n → Bool` invariant under flipping
   coordinate `i`, together with the directed adjacency relation
   `PaperLib.BooleanCube.CubeOrientation.Adj`, asymmetry, edge totality, irreflexivity, and
   computable decidability.
3. **Orientations from injective vertex functions
   (`PaperLib.BooleanCube.CubeOrientation.ofInjOn`)**: orientations induced by functions `f`
   injective on `PaperLib.BooleanCube.hypercubeVertices (Fin n)` directing each edge
   `{v, flipBit v i}` toward the strictly larger endpoint value.
4. **Subcubes (`PaperLib.BooleanCube.Subcube`)**: nonempty faces of $\{0, 1\}^n$ parameterized by a
   free coordinate finset `free : Finset (Fin n)` and normalized fixed coordinates `fixedVal`,
   equipped with `SetLike`, `PaperLib.BooleanCube.Subcube.ext_carrier`,
   `PaperLib.BooleanCube.Subcube.univ`, coordinate restriction
   `PaperLib.BooleanCube.Subcube.restrict`, nonemptiness, and free-dimension drop
   `PaperLib.BooleanCube.Subcube.card_free_restrict`.
5. **Sinks, USOs, and decomposability**: `PaperLib.BooleanCube.CubeOrientation.IsSinkIn`,
   `PaperLib.BooleanCube.CubeOrientation.IsUniqueSinkOrientation`,
   `PaperLib.BooleanCube.CubeOrientation.IsCombedOn`, and
   `PaperLib.BooleanCube.CubeOrientation.IsDecomposable`, together with `_def` and `_iff` APIs.

## Main declarations

- `PaperLib.BooleanCube.flipBit`, `PaperLib.BooleanCube.flipBit_def`,
  `PaperLib.BooleanCube.flipBit_apply_self`, `PaperLib.BooleanCube.flipBit_apply_of_ne`,
  `PaperLib.BooleanCube.flipBit_flipBit`, `PaperLib.BooleanCube.flipBit_ne_self`,
  `PaperLib.BooleanCube.euclidVertex_flipBit`: bit-flip operation on `Fin n → Bool`.
- `PaperLib.BooleanCube.CubeOrientation`, `PaperLib.BooleanCube.CubeOrientation.Adj`,
  `PaperLib.BooleanCube.CubeOrientation.adj_flipBit_iff`,
  `PaperLib.BooleanCube.CubeOrientation.adj_asymm`,
  `PaperLib.BooleanCube.CubeOrientation.adj_total_on_edge`,
  `PaperLib.BooleanCube.CubeOrientation.adj_irrefl`: orientations of the $n$-cube and directed
  adjacency.
- `PaperLib.BooleanCube.CubeOrientation.ofInjOn`,
  `PaperLib.BooleanCube.CubeOrientation.ofInjOn_adj_flipBit_iff`,
  `PaperLib.BooleanCube.CubeOrientation.ofInjOn_adj_iff`: orientations induced by injective vertex
  maps.
- `PaperLib.BooleanCube.Subcube`, `PaperLib.BooleanCube.Subcube.ext_carrier`,
  `PaperLib.BooleanCube.Subcube.univ`, `PaperLib.BooleanCube.Subcube.restrict`,
  `PaperLib.BooleanCube.Subcube.nonempty`, `PaperLib.BooleanCube.Subcube.mem_restrict_iff`,
  `PaperLib.BooleanCube.Subcube.card_free_restrict`: nonempty subcubes of $\{0, 1\}^n$.
- `PaperLib.BooleanCube.CubeOrientation.IsSinkIn`,
  `PaperLib.BooleanCube.CubeOrientation.isSinkIn_iff_forall_adj`,
  `PaperLib.BooleanCube.CubeOrientation.IsUniqueSinkOrientation`,
  `PaperLib.BooleanCube.CubeOrientation.IsCombedOn`,
  `PaperLib.BooleanCube.CubeOrientation.IsDecomposable`: subcube sinks, unique sink orientations,
  and combed/decomposable orientations.

## References

* Yann Disser, Nils Mosis, *An unconditional lower bound for the active-set method on the
  hypercube*, arXiv:2502.18019 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BooleanCube

/-! ### 1. Bit-Flipping on Boolean Configurations -/

section FlipBit

/-- Flip coordinate `i : Fin n` of a Boolean configuration `v : Fin n → Bool`. -/
@[expose]
def flipBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i !(v i)

/-- Definitional unfolding of `PaperLib.BooleanCube.flipBit`. -/
lemma flipBit_def {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit v i = Function.update v i !(v i) := rfl

/-- Evaluating `flipBit v i` at the flipped coordinate `i` negates `v i`. -/
@[simp]
lemma flipBit_apply_self {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit v i i = !(v i) := by
  simp [flipBit_def]

/-- Evaluating `flipBit v i` at any coordinate `j ≠ i` leaves `v j` unchanged. -/
@[simp]
lemma flipBit_apply_of_ne {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit v i j = v j := by
  simp [flipBit_def, h]

/-- Flipping the same coordinate `i` twice recovers the original configuration `v`. -/
@[simp]
lemma flipBit_flipBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit v i) i = v := by
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- Flipping coordinate `i` always produces a configuration distinct from `v`. -/
@[simp]
lemma flipBit_ne_self {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit v i ≠ v := by
  intro h
  have hi : flipBit v i i = v i := congr_fun h i
  cases hv : v i <;> simp_all

/-- Two single-bit flips of `v` coincide if and only if they flip the same coordinate. -/
@[simp]
lemma flipBit_eq_flipBit_iff {n : ℕ} (v : Fin n → Bool) (i j : Fin n) :
    flipBit v i = flipBit v j ↔ i = j := by
  refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi : flipBit v i i = flipBit v j i := congr_fun h i
  rw [flipBit_apply_self, flipBit_apply_of_ne v hij] at hi
  cases hv : v i <;> simp_all

/-- Flipping coordinate `i` is an injective map on `Fin n → Bool`. -/
lemma flipBit_injective {n : ℕ} (i : Fin n) :
    Function.Injective (fun v : Fin n → Bool ↦ flipBit v i) :=
  fun _ _ h ↦ by simpa using congr_arg (fun u ↦ flipBit u i) h

/-- Two configurations have equal `i`-flips if and only if they are equal. -/
@[simp]
lemma flipBit_inj {n : ℕ} {v w : Fin n → Bool} {i : Fin n} :
    flipBit v i = flipBit w i ↔ v = w :=
  (flipBit_injective i).eq_iff

/-- Bit-flips at distinct coordinates commute. -/
lemma flipBit_comm {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    flipBit (flipBit v i) j = flipBit (flipBit v j) i := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all

/-- At coordinate `i`, `vertex (flipBit v i)` equals `1 - vertex v i`. -/
lemma vertex_flipBit_self {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    vertex (flipBit v i) i = 1 - vertex v i := by
  cases hv : v i <;> simp [hv]

/-- Away from `i`, `vertex (flipBit v i)` agrees with `vertex v`. -/
lemma vertex_flipBit_of_ne {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    vertex (flipBit v i) j = vertex v j := by
  simp [h]

/-- Embedding `flipBit v i` into Euclidean space agrees with `PaperLib.BooleanCube.flipCoord`. -/
lemma euclidVertex_flipBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    euclidVertex (flipBit v i) = flipCoord (euclidVertex v) i := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [euclidVertex_apply, flipBit_apply_self, flipCoord_apply_self, euclidVertex_apply]
    cases v j <;> simp
  · rw [euclidVertex_apply, flipBit_apply_of_ne v hj, flipCoord_apply_of_ne _ hj,
      euclidVertex_apply]

end FlipBit

/-! ### 2. Cube Orientations and Directed Adjacency -/

section CubeOrientation

/-- An orientation of the $n$-dimensional Boolean hypercube $\{0, 1\}^n$. For each vertex `v` and
coordinate `i`, `pointsUp v i = true` means the `i`-edge `{v, flipBit v i}` is directed from its
`false` endpoint to its `true` endpoint, and `pointsUp v i = false` means `true → false`. -/
@[ext]
structure CubeOrientation (n : ℕ) where
  /-- Edge orientation indicator: `true` if the `i`-edge at `v` points from `0` to `1`. -/
  pointsUp : (Fin n → Bool) → Fin n → Bool
  /-- Edge-consistency condition: flipping coordinate `i` preserves the orientation of edge `i`. -/
  pointsUp_flip : ∀ v i, pointsUp (flipBit v i) i = pointsUp v i

namespace CubeOrientation

/-- Equality of `CubeOrientation n` is decidable. -/
instance instDecidableEq (n : ℕ) : DecidableEq (CubeOrientation n) :=
  fun σ τ ↦ decidable_of_iff (σ.pointsUp = τ.pointsUp) CubeOrientation.ext_iff.symm

/-- Reversal of all edge directions of a `CubeOrientation n`. -/
@[expose]
def reverse {n : ℕ} (σ : CubeOrientation n) : CubeOrientation n where
  pointsUp v i := !(σ.pointsUp v i)
  pointsUp_flip v i := by rw [σ.pointsUp_flip]

/-- Reversing an orientation negates `pointsUp`. -/
@[simp]
lemma reverse_pointsUp {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) (i : Fin n) :
    σ.reverse.pointsUp v i = !(σ.pointsUp v i) := rfl

/-- Reversing an orientation twice recovers the original orientation. -/
@[simp]
lemma reverse_reverse {n : ℕ} (σ : CubeOrientation n) :
    σ.reverse.reverse = σ := by
  ext v i
  simp

/-- Directed adjacency in `σ : CubeOrientation n`: there is a directed arc `v → w` if `w` is
obtained from `v` by flipping some coordinate `i` and the edge orientation agrees with `v i`. -/
@[expose]
def Adj {n : ℕ} (σ : CubeOrientation n) (v w : Fin n → Bool) : Prop :=
  ∃ i : Fin n, w = flipBit v i ∧ (v i = false ↔ σ.pointsUp v i = true)

/-- Definitional unfolding of `CubeOrientation.Adj`. -/
lemma adj_def {n : ℕ} (σ : CubeOrientation n) (v w : Fin n → Bool) :
    σ.Adj v w = ∃ i : Fin n, w = flipBit v i ∧ (v i = false ↔ σ.pointsUp v i = true) := rfl

/-- Characterization of directed adjacency along the `i`-edge incident to `v`. -/
@[simp, grind =]
lemma adj_flipBit_iff {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) (i : Fin n) :
    σ.Adj v (flipBit v i) ↔ (v i = false ↔ σ.pointsUp v i = true) := by
  refine ⟨fun ⟨j, hj, hdir⟩ ↦ ?_, fun hdir ↦ ⟨i, rfl, hdir⟩⟩
  obtain rfl : i = j := (flipBit_eq_flipBit_iff v i j).mp hj
  exact hdir

/-- Alternative characterization of `σ.Adj v (flipBit v i)` as `v i ≠ σ.pointsUp v i`. -/
lemma adj_flipBit_iff_ne {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) (i : Fin n) :
    σ.Adj v (flipBit v i) ↔ v i ≠ σ.pointsUp v i := by
  rw [adj_flipBit_iff]
  cases v i <;> cases σ.pointsUp v i <;> simp

/-- Directed adjacency in a cube orientation is asymmetric. -/
lemma adj_asymm {n : ℕ} (σ : CubeOrientation n) {v w : Fin n → Bool} (h : σ.Adj v w) :
    ¬ σ.Adj w v := by
  rcases h with ⟨i, rfl, hdir⟩
  have hrev := σ.adj_flipBit_iff (flipBit v i) i
  rw [flipBit_flipBit, flipBit_apply_self, σ.pointsUp_flip] at hrev
  rw [hrev]
  cases hv : v i <;> cases hp : σ.pointsUp v i <;> simp_all

/-- Every hypercube edge `{v, flipBit v i}` is oriented in at least one direction. -/
lemma adj_total_on_edge {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) (i : Fin n) :
    σ.Adj v (flipBit v i) ∨ σ.Adj (flipBit v i) v := by
  have hrev := σ.adj_flipBit_iff (flipBit v i) i
  rw [flipBit_flipBit, flipBit_apply_self, σ.pointsUp_flip] at hrev
  rw [adj_flipBit_iff, hrev]
  cases v i <;> cases σ.pointsUp v i <;> simp

/-- Directed adjacency in a cube orientation is irreflexive. -/
lemma adj_irrefl {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) :
    ¬ σ.Adj v v :=
  fun h ↦ σ.adj_asymm h h

/-- Adjacent vertices in a cube orientation are distinct. -/
lemma ne_of_adj {n : ℕ} (σ : CubeOrientation n) {v w : Fin n → Bool} (h : σ.Adj v w) :
    v ≠ w := by
  rintro rfl
  exact σ.adj_irrefl v h

/-- Directed adjacency in `CubeOrientation n` is decidable. -/
instance instDecidableRelAdj {n : ℕ} (σ : CubeOrientation n) : DecidableRel σ.Adj :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Reversing `σ` reverses every directed arc. -/
@[simp]
lemma reverse_adj_iff {n : ℕ} (σ : CubeOrientation n) (v w : Fin n → Bool) :
    σ.reverse.Adj v w ↔ σ.Adj w v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨i, rfl, hdir⟩
    have hrev := σ.adj_flipBit_iff (flipBit v i) i
    rw [flipBit_flipBit, flipBit_apply_self, σ.pointsUp_flip] at hrev
    rw [hrev]
    rw [reverse_pointsUp] at hdir
    cases hv : v i <;> cases hp : σ.pointsUp v i <;> simp_all
  · rcases h with ⟨i, rfl, hdir⟩
    have hrev := σ.reverse.adj_flipBit_iff (flipBit w i) i
    rw [flipBit_flipBit, flipBit_apply_self, reverse_pointsUp, σ.pointsUp_flip] at hrev
    rw [hrev]
    cases hw : w i <;> cases hp : σ.pointsUp w i <;> simp_all

end CubeOrientation

end CubeOrientation

/-! ### 3. Orientations Induced by Injective Vertex Functions -/

section OfInjOn

/-- Canonical equivalence between Boolean configurations `Fin n → Bool` and the Euclidean
hypercube vertex set `hypercubeVertices (Fin n)`. -/
@[expose]
noncomputable def euclidVertexEquiv (n : ℕ) : (Fin n → Bool) ≃ hypercubeVertices (Fin n) where
  toFun v := ⟨euclidVertex v, euclidVertex_mem_hypercubeVertices v⟩
  invFun x := Classical.choose (mem_hypercubeVertices_iff_exists_euclidVertex.mp x.property)
  left_inv v := euclidVertex_injective
    (Classical.choose_spec (mem_hypercubeVertices_iff_exists_euclidVertex.mp
      (euclidVertex_mem_hypercubeVertices v)))
  right_inv x := Subtype.ext
    (Classical.choose_spec (mem_hypercubeVertices_iff_exists_euclidVertex.mp x.property))

private lemma update_false_flipBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    Function.update (flipBit v i) i false = Function.update v i false := by
  ext j
  by_cases hj : j = i <;> simp [hj]

private lemma update_false_eq_of_false {n : ℕ} {v : Fin n → Bool} {i : Fin n}
    (hv : v i = false) : Function.update v i false = v := by
  ext j
  by_cases hj : j = i <;> simp [hj, hv]

private lemma update_false_eq_flipBit_of_true {n : ℕ} {v : Fin n → Bool} {i : Fin n}
    (hv : v i = true) : Function.update v i false = flipBit v i := by
  ext j
  by_cases hj : j = i <;> simp [hj, hv]

namespace CubeOrientation

/-- The cube orientation induced by a real-valued function `f` that is injective on
`hypercubeVertices (Fin n)`, directing each edge `{v, flipBit v i}` from `v` to `flipBit v i`
if and only if `f (euclidVertex v) < f (euclidVertex (flipBit v i))`. -/
@[expose]
noncomputable def ofInjOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (_hf : Set.InjOn f (hypercubeVertices (Fin n))) : CubeOrientation n where
  pointsUp v i := by
    classical
    exact decide (f (euclidVertex (Function.update v i false)) <
      f (euclidVertex (flipBit (Function.update v i false) i)))
  pointsUp_flip v i := by
    classical
    rw [update_false_flipBit]

private lemma ofInjOn_pointsUp_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Set.InjOn f (hypercubeVertices (Fin n))) (v : Fin n → Bool) (i : Fin n) :
    (ofInjOn f hf).pointsUp v i =
      by classical exact decide (f (euclidVertex (Function.update v i false)) <
        f (euclidVertex (flipBit (Function.update v i false) i))) := rfl

/-- Edge-orientation characterization for `CubeOrientation.ofInjOn`: the `i`-edge at `v` is
oriented toward `flipBit v i` if and only if `f (euclidVertex v) < f (euclidVertex (flipBit v i))`.
-/
lemma ofInjOn_adj_flipBit_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Set.InjOn f (hypercubeVertices (Fin n))) (v : Fin n → Bool) (i : Fin n) :
    (ofInjOn f hf).Adj v (flipBit v i) ↔
      f (euclidVertex v) < f (euclidVertex (flipBit v i)) := by
  classical
  rw [adj_flipBit_iff, ofInjOn_pointsUp_eq, decide_eq_true_eq]
  cases hv : v i
  · rw [update_false_eq_of_false hv]
    simp
  · rw [update_false_eq_flipBit_of_true hv, flipBit_flipBit]
    have hne_euclid : euclidVertex v ≠ euclidVertex (flipBit v i) := by
      rw [euclidVertex_flipBit]
      exact (flipCoord_ne_self (euclidVertex_mem_hypercubeVertices v) i).symm
    have hne_val : f (euclidVertex v) ≠ f (euclidVertex (flipBit v i)) :=
      hf.ne (euclidVertex_mem_hypercubeVertices v)
        (euclidVertex_mem_hypercubeVertices (flipBit v i)) hne_euclid
    simp only [Bool.true_eq_false, false_iff, not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left hne_val)

/-- Full adjacency characterization for `CubeOrientation.ofInjOn`. -/
lemma ofInjOn_adj_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Set.InjOn f (hypercubeVertices (Fin n))) (v w : Fin n → Bool) :
    (ofInjOn f hf).Adj v w ↔
      ∃ i : Fin n, w = flipBit v i ∧ f (euclidVertex v) < f (euclidVertex w) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hw, hlt⟩ ↦ ?_⟩
  · rcases (adj_def (ofInjOn f hf) v w).mp h with ⟨i, rfl, _⟩
    exact ⟨i, rfl, (ofInjOn_adj_flipBit_iff f hf v i).mp h⟩
  · subst hw
    exact (ofInjOn_adj_flipBit_iff f hf v i).mpr hlt

/-- Convenience constructor for `CubeOrientation` from a function `f : (Fin n → ℝ) → ℝ`
injective on `{x : Fin n → ℝ | IsBoolVec x}`. -/
@[expose]
noncomputable def ofPiInjOn {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Set.InjOn f {x : Fin n → ℝ | IsBoolVec x}) : CubeOrientation n :=
  ofInjOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) fun x hx y hy hxy ↦ by
    obtain ⟨u, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hx
    obtain ⟨v, rfl⟩ := mem_hypercubeVertices_iff_exists_euclidVertex.mp hy
    have huv : u = v := vertex_injective (hf (isBoolVec_vertex u) (isBoolVec_vertex v) hxy)
    rw [huv]

/-- Edge-orientation characterization for `CubeOrientation.ofPiInjOn`. -/
lemma ofPiInjOn_adj_flipBit_iff {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Set.InjOn f {x : Fin n → ℝ | IsBoolVec x}) (v : Fin n → Bool) (i : Fin n) :
    (ofPiInjOn f hf).Adj v (flipBit v i) ↔
      f (vertex v) < f (vertex (flipBit v i)) :=
  ofInjOn_adj_flipBit_iff (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) _ v i

/-- Full adjacency characterization for `CubeOrientation.ofPiInjOn`. -/
lemma ofPiInjOn_adj_iff {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Set.InjOn f {x : Fin n → ℝ | IsBoolVec x}) (v w : Fin n → Bool) :
    (ofPiInjOn f hf).Adj v w ↔
      ∃ i : Fin n, w = flipBit v i ∧ f (vertex v) < f (vertex w) :=
  ofInjOn_adj_iff (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) _ v w

end CubeOrientation

end OfInjOn

/-! ### 4. Subcubes of the Boolean Hypercube -/

section Subcube

/-- A nonempty subcube (face) of $\{0, 1\}^n$, represented by its set of free coordinates
`free : Finset (Fin n)` and fixed coordinate assignment `fixedVal : Fin n → Bool` (normalized so
that `fixedVal i = false` for all `i ∈ free`). -/
@[ext]
structure Subcube (n : ℕ) where
  /-- Coordinates allowed to vary freely in $\{0, 1\}$. -/
  free : Finset (Fin n)
  /-- Fixed Boolean values on coordinates outside `free` (normalized to `false` on `free`). -/
  fixedVal : Fin n → Bool
  /-- Normalization condition ensuring canonical representation of the underlying vertex set. -/
  fixedVal_of_mem : ∀ i ∈ free, fixedVal i = false

namespace Subcube

private lemma free_subset_of_subset {n : ℕ} {S T : Subcube n}
    (h : ∀ v : Fin n → Bool,
      (∀ i ∉ S.free, v i = S.fixedVal i) → (∀ i ∉ T.free, v i = T.fixedVal i)) :
    S.free ⊆ T.free := by
  intro i hiS
  by_contra hiT
  have h1 : S.fixedVal i = T.fixedVal i := h S.fixedVal (fun _ _ ↦ rfl) i hiT
  have h2 : flipBit S.fixedVal i i = T.fixedVal i :=
    h (flipBit S.fixedVal i) (fun j hjS ↦ flipBit_apply_of_ne _ fun hji ↦ hjS (hji ▸ hiS)) i hiT
  rw [flipBit_apply_self, h1] at h2
  cases hTi : T.fixedVal i <;> simp_all

instance instSetLike (n : ℕ) : SetLike (Subcube n) (Fin n → Bool) where
  coe S := Set.ofPred fun v : Fin n → Bool ↦ ∀ i ∉ S.free, v i = S.fixedVal i
  coe_injective S T h := by
    have hmem : ∀ v : Fin n → Bool, (∀ i ∉ S.free, v i = S.fixedVal i) ↔
        (∀ i ∉ T.free, v i = T.fixedVal i) :=
      fun v ↦ iff_of_eq (congr_arg (fun s : Set (Fin n → Bool) ↦ v ∈ s) h)
    have hfree : S.free = T.free :=
      Finset.Subset.antisymm (free_subset_of_subset fun v ↦ (hmem v).mp)
        (free_subset_of_subset fun v ↦ (hmem v).mpr)
    refine Subcube.ext hfree (funext fun i ↦ ?_)
    by_cases hi : i ∈ S.free
    · rw [S.fixedVal_of_mem i hi, T.fixedVal_of_mem i (hfree ▸ hi)]
    · exact (hmem S.fixedVal).mp (fun _ _ ↦ rfl) i (hfree ▸ hi)

/-- Membership characterization for `PaperLib.BooleanCube.Subcube`. -/
@[grind =]
lemma mem_iff {n : ℕ} {S : Subcube n} {v : Fin n → Bool} :
    v ∈ S ↔ ∀ i ∉ S.free, v i = S.fixedVal i := Iff.rfl

/-- Extensionality of subcubes by membership in their vertex sets. -/
theorem ext_carrier {n : ℕ} {S T : Subcube n} (h : ∀ v, v ∈ S ↔ v ∈ T) : S = T :=
  SetLike.ext h

/-- Equality of `Subcube n` is decidable. -/
instance instDecidableEq (n : ℕ) : DecidableEq (Subcube n) :=
  fun S T ↦ decidable_of_iff (S.free = T.free ∧ S.fixedVal = T.fixedVal) Subcube.ext_iff.symm

/-- Membership in a `Subcube n` is decidable. -/
instance instDecidablePredMem {n : ℕ} (S : Subcube n) : DecidablePred (· ∈ S) :=
  fun v ↦ decidable_of_iff (∀ i ∉ S.free, v i = S.fixedVal i) mem_iff.symm

/-- The type of subcubes `Subcube n` is finite. -/
instance instFintype (n : ℕ) : Fintype (Subcube n) :=
  Fintype.ofEquiv {p : Finset (Fin n) × (Fin n → Bool) // ∀ i ∈ p.1, p.2 i = false}
    ⟨fun p ↦ ⟨p.val.1, p.val.2, p.property⟩, fun S ↦ ⟨(S.free, S.fixedVal), S.fixedVal_of_mem⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The canonical base vertex `S.fixedVal` belongs to `S`. -/
lemma fixedVal_mem {n : ℕ} (S : Subcube n) : S.fixedVal ∈ S :=
  fun _ _ ↦ rfl

/-- Every `Subcube n` is nonempty. -/
lemma nonempty {n : ℕ} (S : Subcube n) : (S : Set (Fin n → Bool)).Nonempty :=
  ⟨S.fixedVal, S.fixedVal_mem⟩

/-- Flipping a free coordinate `i ∈ S.free` preserves membership in `S`. -/
lemma flipBit_mem {n : ℕ} {S : Subcube n} {v : Fin n → Bool} (hv : v ∈ S) {i : Fin n}
    (hi : i ∈ S.free) : flipBit v i ∈ S := by
  intro j hj
  have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
  rw [flipBit_apply_of_ne v hji]
  exact hv j hj

/-- If both `v` and `flipBit v i` belong to `S`, then `i` must be a free coordinate of `S`. -/
lemma mem_free_of_flipBit_mem {n : ℕ} {S : Subcube n} {v : Fin n → Bool} (hv : v ∈ S)
    {i : Fin n} (hflip : flipBit v i ∈ S) : i ∈ S.free := by
  by_contra hi
  have h1 : v i = S.fixedVal i := hv i hi
  have h2 : flipBit v i i = S.fixedVal i := hflip i hi
  rw [flipBit_apply_self, h1] at h2
  cases hs : S.fixedVal i <;> simp_all

/-- The full $n$-dimensional Boolean cube as a `Subcube n`. -/
@[expose]
def univ (n : ℕ) : Subcube n where
  free := Finset.univ
  fixedVal := fun _ ↦ false
  fixedVal_of_mem _ _ := rfl

/-- Definitional unfolding of `Subcube.univ`. -/
lemma univ_def (n : ℕ) :
    univ n = ⟨Finset.univ, fun _ ↦ false, fun _ _ ↦ rfl⟩ := rfl

/-- All coordinates are free in `Subcube.univ n`. -/
@[simp]
lemma free_univ (n : ℕ) : (univ n).free = Finset.univ := rfl

/-- Every vertex `v : Fin n → Bool` belongs to `Subcube.univ n`. -/
@[simp]
lemma mem_univ {n : ℕ} (v : Fin n → Bool) : v ∈ univ n := by
  simp [mem_iff]

/-- The carrier of `Subcube.univ n` is `Set.univ`. -/
@[simp]
lemma coe_univ (n : ℕ) : (univ n : Set (Fin n → Bool)) = Set.univ := by
  ext v
  simp

/-- Restricting a subcube `S` by fixing coordinate `i` to Boolean value `δ`. -/
@[expose]
def restrict {n : ℕ} (S : Subcube n) (i : Fin n) (δ : Bool) : Subcube n where
  free := S.free.erase i
  fixedVal := fun j ↦ if j ∈ S.free.erase i then false else if j = i then δ else S.fixedVal j
  fixedVal_of_mem j hj := by simp [hj]

/-- Definitional unfolding of `Subcube.restrict`. -/
lemma restrict_def {n : ℕ} (S : Subcube n) (i : Fin n) (δ : Bool) :
    S.restrict i δ =
      ⟨S.free.erase i,
        fun j ↦ if j ∈ S.free.erase i then false else if j = i then δ else S.fixedVal j,
        fun j hj ↦ by simp [hj]⟩ := rfl

/-- The free coordinates of `S.restrict i δ` are `S.free.erase i`. -/
@[simp]
lemma free_restrict {n : ℕ} (S : Subcube n) (i : Fin n) (δ : Bool) :
    (S.restrict i δ).free = S.free.erase i := rfl

private lemma restrict_fixedVal_self {n : ℕ} (S : Subcube n) (i : Fin n) (δ : Bool) :
    (S.restrict i δ).fixedVal i = δ := by
  simp [restrict_def]

private lemma restrict_fixedVal_of_ne {n : ℕ} (S : Subcube n) {i j : Fin n} (hji : j ≠ i)
    (hj : j ∉ S.free) (δ : Bool) :
    (S.restrict i δ).fixedVal j = S.fixedVal j := by
  have hj_erase : j ∉ S.free.erase i := fun h ↦ hj (Finset.erase_subset i S.free h)
  simp only [restrict_def, hj_erase, ↓reduceIte, hji]

/-- Any vertex in `S.restrict i δ` has `i`-th coordinate equal to `δ`. -/
lemma restrict_apply_self {n : ℕ} (S : Subcube n) (i : Fin n) (δ : Bool)
    {v : Fin n → Bool} (hv : v ∈ S.restrict i δ) : v i = δ := by
  have hi : i ∉ (S.restrict i δ).free := Finset.notMem_erase i S.free
  rw [hv i hi, restrict_fixedVal_self]

/-- Membership characterization for `S.restrict i δ` when `i ∈ S.free`. -/
lemma mem_restrict_iff {n : ℕ} {S : Subcube n} {i : Fin n} (hi : i ∈ S.free) (δ : Bool)
    (v : Fin n → Bool) :
    v ∈ S.restrict i δ ↔ v ∈ S ∧ v i = δ := by
  refine ⟨fun hv ↦ ⟨fun j hj ↦ ?_, S.restrict_apply_self i δ hv⟩, fun ⟨hv, hvi⟩ j hj ↦ ?_⟩
  · have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    have hj' : j ∉ (S.restrict i δ).free := fun h ↦ hj (Finset.erase_subset i S.free h)
    rw [hv j hj', S.restrict_fixedVal_of_ne hji hj δ]
  · rw [free_restrict, Finset.mem_erase, not_and_or] at hj
    rcases hj with hji | hjS
    · obtain rfl : j = i := not_not.mp hji
      rw [hvi, S.restrict_fixedVal_self]
    · have hji : j ≠ i := fun h ↦ hjS (h ▸ hi)
      rw [hv j hjS, S.restrict_fixedVal_of_ne hji hjS δ]

/-- Restricting a free coordinate `i ∈ S.free` drops the free-coordinate count by `1`. -/
lemma card_free_restrict {n : ℕ} {S : Subcube n} {i : Fin n} (hi : i ∈ S.free) (δ : Bool) :
    (S.restrict i δ).free.card = S.free.card - 1 := by
  rw [free_restrict, Finset.card_erase_of_mem hi]

/-- Restricting a free coordinate `i ∈ S.free` strictly decreases `free.card`. -/
lemma card_free_restrict_lt {n : ℕ} {S : Subcube n} {i : Fin n} (hi : i ∈ S.free) (δ : Bool) :
    (S.restrict i δ).free.card < S.free.card := by
  rw [free_restrict]
  exact Finset.card_erase_lt_of_mem hi

end Subcube

end Subcube

/-! ### 5. Sinks, Unique Sink Orientations, and Decomposability -/

section Predicates

namespace CubeOrientation

/-- A vertex `v : Fin n → Bool` is a **sink** of `σ` in a subcube `S` if `v ∈ S` and no free
edge of `S` leaves `v`. -/
@[expose]
def IsSinkIn {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) (v : Fin n → Bool) : Prop :=
  v ∈ S ∧ ∀ i ∈ S.free, ¬ σ.Adj v (flipBit v i)

/-- Definitional unfolding of `CubeOrientation.IsSinkIn`. -/
lemma isSinkIn_def {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) (v : Fin n → Bool) :
    σ.IsSinkIn S v = (v ∈ S ∧ ∀ i ∈ S.free, ¬ σ.Adj v (flipBit v i)) := rfl

/-- Characterization of `CubeOrientation.IsSinkIn`. -/
@[grind =]
lemma isSinkIn_iff {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) (v : Fin n → Bool) :
    σ.IsSinkIn S v ↔ v ∈ S ∧ ∀ i ∈ S.free, ¬ σ.Adj v (flipBit v i) := Iff.rfl

/-- `CubeOrientation.IsSinkIn` is decidable. -/
instance instDecidableIsSinkIn {n : ℕ} (σ : CubeOrientation n) (S : Subcube n)
    (v : Fin n → Bool) : Decidable (σ.IsSinkIn S v) :=
  decidable_of_iff (v ∈ S ∧ ∀ i ∈ S.free, ¬ σ.Adj v (flipBit v i)) (σ.isSinkIn_iff S v).symm

/-- Vertex-quantified characterization of `CubeOrientation.IsSinkIn`: `v` is a sink of `σ` in `S`
if and only if `v ∈ S` and no vertex `w ∈ S` is an out-neighbor of `v`. -/
lemma isSinkIn_iff_forall_adj {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) (v : Fin n → Bool) :
    σ.IsSinkIn S v ↔ v ∈ S ∧ ∀ w ∈ S, ¬ σ.Adj v w := by
  refine ⟨fun ⟨hv, hfree⟩ ↦ ⟨hv, fun w hw hadj ↦ ?_⟩, fun ⟨hv, hall⟩ ↦ ⟨hv, fun i hi ↦ ?_⟩⟩
  · obtain ⟨i, rfl, _⟩ := (adj_def σ v w).mp hadj
    exact hfree i (Subcube.mem_free_of_flipBit_mem hv hw) hadj
  · exact hall (flipBit v i) (Subcube.flipBit_mem hv hi)

/-- A vertex is a sink in `Subcube.univ n` if and only if it has out-degree zero in the whole
cube. -/
lemma isSinkIn_univ_iff {n : ℕ} (σ : CubeOrientation n) (v : Fin n → Bool) :
    σ.IsSinkIn (Subcube.univ n) v ↔ ∀ w, ¬ σ.Adj v w := by
  rw [isSinkIn_iff_forall_adj]
  simp

/-- Every orientation induced by an injective vertex potential `f` admits at least one sink in
every subcube `S` (attained at a maximizer of `f` on `S`). -/
theorem exists_sinkIn_ofInjOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Set.InjOn f (hypercubeVertices (Fin n))) (S : Subcube n) :
    ∃ v : Fin n → Bool, (ofInjOn f hf).IsSinkIn S v := by
  classical
  let T : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ S)
  obtain ⟨v₀, hv₀S⟩ := S.nonempty
  have hT : T.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀S⟩⟩
  obtain ⟨v, hvT, hvmax⟩ := Finset.exists_max_image T (fun u ↦ f (euclidVertex u)) hT
  have hvS : v ∈ S := (Finset.mem_filter.mp hvT).2
  refine ⟨v, hvS, fun i hi hadj ↦ ?_⟩
  rw [ofInjOn_adj_flipBit_iff] at hadj
  have hflipT : flipBit v i ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subcube.flipBit_mem hvS hi⟩
  exact not_le_of_gt hadj (hvmax (flipBit v i) hflipT)

/-- A cube orientation `σ` is a **unique sink orientation (USO)** if every nonempty subcube `S`
contains a unique sink of `σ`. -/
@[expose]
def IsUniqueSinkOrientation {n : ℕ} (σ : CubeOrientation n) : Prop :=
  ∀ S : Subcube n, ∃! v, σ.IsSinkIn S v

/-- Definitional unfolding of `CubeOrientation.IsUniqueSinkOrientation`. -/
lemma isUniqueSinkOrientation_def {n : ℕ} (σ : CubeOrientation n) :
    σ.IsUniqueSinkOrientation = (∀ S : Subcube n, ∃! v, σ.IsSinkIn S v) := rfl

/-- Characterization of `CubeOrientation.IsUniqueSinkOrientation`. -/
@[grind =]
lemma isUniqueSinkOrientation_iff {n : ℕ} (σ : CubeOrientation n) :
    σ.IsUniqueSinkOrientation ↔ ∀ S : Subcube n, ∃! v, σ.IsSinkIn S v := Iff.rfl

/-- `CubeOrientation.IsUniqueSinkOrientation` is decidable. -/
instance instDecidableIsUniqueSinkOrientation {n : ℕ} (σ : CubeOrientation n) :
    Decidable σ.IsUniqueSinkOrientation :=
  decidable_of_iff
    (∀ S : Subcube n, ∃ v : Fin n → Bool, σ.IsSinkIn S v ∧ ∀ y, σ.IsSinkIn S y → y = v)
    σ.isUniqueSinkOrientation_iff.symm

/-- A cube orientation `σ` is **combed** on a subcube `S` if there exist a free coordinate
`i ∈ S.free` and a Boolean value `δ` such that all edges of `S` in direction `i` are oriented
from `v i = δ` to `v i = !δ`. -/
@[expose]
def IsCombedOn {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) : Prop :=
  ∃ i ∈ S.free, ∃ δ : Bool, ∀ v ∈ S, v i = δ → σ.Adj v (flipBit v i)

/-- Definitional unfolding of `CubeOrientation.IsCombedOn`. -/
lemma isCombedOn_def {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) :
    σ.IsCombedOn S =
      (∃ i ∈ S.free, ∃ δ : Bool, ∀ v ∈ S, v i = δ → σ.Adj v (flipBit v i)) := rfl

/-- Characterization of `CubeOrientation.IsCombedOn`. -/
@[grind =]
lemma isCombedOn_iff {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) :
    σ.IsCombedOn S ↔
      ∃ i ∈ S.free, ∃ δ : Bool, ∀ v ∈ S, v i = δ → σ.Adj v (flipBit v i) := Iff.rfl

/-- `CubeOrientation.IsCombedOn` is decidable. -/
instance instDecidableIsCombedOn {n : ℕ} (σ : CubeOrientation n) (S : Subcube n) :
    Decidable (σ.IsCombedOn S) :=
  decidable_of_iff
    (∃ i ∈ S.free, ∃ δ : Bool, ∀ v ∈ S, v i = δ → σ.Adj v (flipBit v i))
    (σ.isCombedOn_iff S).symm

/-- A cube orientation `σ` is **decomposable** if every subcube `S` of positive dimension
(`S.free.Nonempty`) is combed. -/
@[expose]
def IsDecomposable {n : ℕ} (σ : CubeOrientation n) : Prop :=
  ∀ S : Subcube n, S.free.Nonempty → σ.IsCombedOn S

/-- Definitional unfolding of `CubeOrientation.IsDecomposable`. -/
lemma isDecomposable_def {n : ℕ} (σ : CubeOrientation n) :
    σ.IsDecomposable = (∀ S : Subcube n, S.free.Nonempty → σ.IsCombedOn S) := rfl

/-- Characterization of `CubeOrientation.IsDecomposable`. -/
@[grind =]
lemma isDecomposable_iff {n : ℕ} (σ : CubeOrientation n) :
    σ.IsDecomposable ↔ ∀ S : Subcube n, S.free.Nonempty → σ.IsCombedOn S := Iff.rfl

/-- `CubeOrientation.IsDecomposable` is decidable. -/
instance instDecidableIsDecomposable {n : ℕ} (σ : CubeOrientation n) :
    Decidable σ.IsDecomposable :=
  decidable_of_iff (∀ S : Subcube n, S.free.Nonempty → σ.IsCombedOn S)
    σ.isDecomposable_iff.symm

end CubeOrientation

end Predicates

end PaperLib.BooleanCube
