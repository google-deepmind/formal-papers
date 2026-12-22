module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topological Markov Shifts and Higher-Block Presentations

This module develops `{0, 1}`-valued matrices, one-sided and two-sided topological Markov shifts,
directed-multigraph edge shifts, higher-block presentations on `ℕ` and `ℤ`, and the topological
conjugacy reduction of bounded-window and arbitrary subshifts of finite type to `1`-step
topological Markov shifts.

## Main declarations

* `Matrix.IsZeroOne`: `{0, 1}`-valued matrices over a type equipped with `0` and `1`.
* `SymbolicDynamics.FullShift.oneSidedMarkovShift`,
  `SymbolicDynamics.FullShift.twoSidedMarkovShift`,
  `SymbolicDynamics.FullShift.edgeTransitionMatrix`,
  `SymbolicDynamics.FullShift.oneSidedEdgeShift`,
  `SymbolicDynamics.FullShift.twoSidedEdgeShift`: one-sided and two-sided topological Markov shifts
  and edge shifts, with `{0, 1}` window presentations and finite-type properties.
* `SymbolicDynamics.FullShift.higherBlockMap`, `SymbolicDynamics.FullShift.twoSidedHigherBlockMap`,
  `SymbolicDynamics.FullShift.higherBlockProj`,
  `SymbolicDynamics.FullShift.twoSidedHigherBlockProj`,
  `SymbolicDynamics.FullShift.higherBlockOverlapSet`,
  `SymbolicDynamics.FullShift.twoSidedHigherBlockOverlapSet`,
  `SymbolicDynamics.FullShift.Subshift.higherBlock`,
  `SymbolicDynamics.FullShift.Subshift.twoSidedHigherBlock`,
  `SymbolicDynamics.FullShift.Subshift.higherBlockHomeomorph`,
  `SymbolicDynamics.FullShift.Subshift.twoSidedHigherBlockHomeomorph`: higher-block recodings,
  overlap consistency loci, and shift-equivariant homeomorphisms onto higher-block subshifts.
* `SymbolicDynamics.FullShift.combineHigherBlocks`,
  `SymbolicDynamics.FullShift.twoSidedCombineHigherBlocks`,
  `SymbolicDynamics.FullShift.sftMarkovMatrix`,
  `SymbolicDynamics.FullShift.twoSidedSftMarkovMatrix`,
  `SymbolicDynamics.FullShift.higherBlock_ofForbidden_eq_oneSidedMarkovShift`,
  `SymbolicDynamics.FullShift.twoSidedHigherBlock_ofForbidden_eq_twoSidedMarkovShift`,
  `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType.exists_oneSidedMarkovShift_conjugacy`,
  `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType.exists_twoSidedMarkovShift_conjugacy`:
  reduction of bounded-window and arbitrary SFTs on `ℕ` and `ℤ` to topological Markov shifts.

## References

* Yingzhe Jia, Daizhan Cheng, Jun-e Feng, *State Feedback Stabilization of Generic Logic Systems
  via Ledley Antecedence Solution*, arXiv:2011.13103 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

/-! ### Zero-one matrices -/

namespace Matrix

section ZeroOne

variable {m n R : Type*} [Zero R] [One R]

/-- A matrix `M : Matrix m n R` is a `{0, 1}`-matrix if every entry is `0` or `1`. -/
def IsZeroOne (M : Matrix m n R) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

/-- Definitional expansion of `Matrix.IsZeroOne`. -/
theorem isZeroOne_def (M : Matrix m n R) : M.IsZeroOne = ∀ i j, M i j = 0 ∨ M i j = 1 := rfl

/-- Characterization of `Matrix.IsZeroOne` by entrywise membership in `{0, 1}`. -/
@[simp, grind =]
theorem isZeroOne_iff {M : Matrix m n R} :
    M.IsZeroOne ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := Iff.rfl

/-- The zero matrix is a `{0, 1}`-matrix. -/
theorem IsZeroOne.zero : (0 : Matrix m n R).IsZeroOne := fun _ _ ↦ Or.inl rfl

/-- The identity matrix is a `{0, 1}`-matrix. -/
theorem IsZeroOne.one [DecidableEq n] : (1 : Matrix n n R).IsZeroOne := fun i j ↦
  if h : i = j then h ▸ Or.inr (Matrix.one_apply_eq i) else Or.inl (Matrix.one_apply_ne h)

/-- The transpose of a `{0, 1}`-matrix is a `{0, 1}`-matrix. -/
theorem IsZeroOne.transpose {M : Matrix m n R} (hM : M.IsZeroOne) : Mᵀ.IsZeroOne :=
  fun i j ↦ hM j i

/-- Transposition preserves `Matrix.IsZeroOne` in both directions. -/
theorem isZeroOne_transpose_iff {M : Matrix m n R} : Mᵀ.IsZeroOne ↔ M.IsZeroOne :=
  ⟨fun h i j ↦ h j i, IsZeroOne.transpose⟩

/-- Reindexing a `{0, 1}`-matrix via `Matrix.submatrix` preserves `Matrix.IsZeroOne`. -/
theorem IsZeroOne.submatrix {m' n' : Type*} {M : Matrix m n R} (hM : M.IsZeroOne)
    (r : m' → m) (c : n' → n) : (M.submatrix r c).IsZeroOne := fun i j ↦ hM (r i) (c j)

end ZeroOne

section ZeroOneWitnesses

/-- Positive `[Nontrivial]` witness on `Bool`: a `{0, 1}`-matrix distinct from `0` and `1`. -/
theorem exists_isZeroOne : ∃ M : Matrix Bool Bool ℕ, M ≠ 0 ∧ M ≠ 1 ∧ M.IsZeroOne := by
  refine ⟨Matrix.of fun a b ↦ if a && b then 0 else 1, ?_, ?_, fun a b ↦ ?_⟩
  · intro h; have h0 := congrFun (congrFun h false) false; simp at h0
  · intro h; have h0 := congrFun (congrFun h false) true; simp at h0
  · cases a <;> cases b <;> simp

/-- Negative `[Nontrivial]` witness on `Bool`: the constant-`2` matrix is not `{0, 1}`. -/
theorem exists_not_isZeroOne : ∃ M : Matrix Bool Bool ℕ, ¬ M.IsZeroOne :=
  ⟨Matrix.of fun _ _ ↦ 2, fun h ↦ (h false false).elim (by simp) (by simp)⟩

end ZeroOneWitnesses

end Matrix

namespace SymbolicDynamics.FullShift

/-! ### Part 1: Topological Markov shifts and edge shifts -/

section MarkovShifts

variable {A : Type*} [TopologicalSpace A]

/-- Closedness of the transition carrier `{x : G → A | ∀ n : G, M (x n) (x (n + 1)) = 1}`
when `A` has the discrete topology. -/
theorem isClosed_markovCarrier [DiscreteTopology A] {G : Type*} [AddMonoid G] [One G]
    (M : Matrix A A ℕ) : IsClosed {x : G → A | ∀ n : G, M (x n) (x (n + 1)) = 1} := by
  have heq : {x : G → A | ∀ n : G, M (x n) (x (n + 1)) = 1} =
      ⋂ n : G, (fun x : G → A ↦ (x n, x (n + 1))) ⁻¹' {p : A × A | M p.1 p.2 = 1} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [heq]
  exact isClosed_iInter fun n ↦ (isClosed_discrete {p : A × A | M p.1 p.2 = 1}).preimage
    ((continuous_apply n).prodMk (continuous_apply (n + 1)))

/-- The **one-sided topological Markov shift** `Σ_M⁺` on `ℕ → A` associated to `M`. -/
def oneSidedMarkovShift [DiscreteTopology A] (M : Matrix A A ℕ) : Subshift A ℕ where
  carrier := {x : ℕ → A | ∀ n : ℕ, M (x n) (x (n + 1)) = 1}
  isClosed := isClosed_markovCarrier M
  mapsTo k x hx n := by simpa only [shift_apply, add_assoc] using hx (k + n)

/-- Definitional expansion of `oneSidedMarkovShift`. -/
theorem oneSidedMarkovShift_def [DiscreteTopology A] (M : Matrix A A ℕ) :
    (oneSidedMarkovShift M : Set (ℕ → A)) =
      {x : ℕ → A | ∀ n : ℕ, M (x n) (x (n + 1)) = 1} := rfl

/-- Membership characterization for `oneSidedMarkovShift M`. -/
@[simp, grind =]
theorem mem_oneSidedMarkovShift_iff [DiscreteTopology A] {M : Matrix A A ℕ} {x : ℕ → A} :
    x ∈ oneSidedMarkovShift M ↔ ∀ n : ℕ, M (x n) (x (n + 1)) = 1 := Iff.rfl

/-- The **two-sided topological Markov shift** `Σ_M` on `ℤ → A` associated to `M`. -/
def twoSidedMarkovShift [DiscreteTopology A] (M : Matrix A A ℕ) : Subshift A ℤ where
  carrier := {x : ℤ → A | ∀ n : ℤ, M (x n) (x (n + 1)) = 1}
  isClosed := isClosed_markovCarrier M
  mapsTo k x hx n := by simpa only [shift_apply, add_assoc] using hx (k + n)

/-- Definitional expansion of `twoSidedMarkovShift`. -/
theorem twoSidedMarkovShift_def [DiscreteTopology A] (M : Matrix A A ℕ) :
    (twoSidedMarkovShift M : Set (ℤ → A)) =
      {x : ℤ → A | ∀ n : ℤ, M (x n) (x (n + 1)) = 1} := rfl

/-- Membership characterization for `twoSidedMarkovShift M`. -/
@[simp, grind =]
theorem mem_twoSidedMarkovShift_iff [DiscreteTopology A] {M : Matrix A A ℕ} {x : ℤ → A} :
    x ∈ twoSidedMarkovShift M ↔ ∀ n : ℤ, M (x n) (x (n + 1)) = 1 := Iff.rfl

end MarkovShifts

section MarkovForbiddenCarrier

variable {A : Type*} [Inhabited A]

private theorem markovCarrier_eq_forbidden {G : Type*} [AddMonoid G] [One G] [DecidableEq G]
    (M : Matrix A A ℕ) :
    {x : G → A | ∀ n : G, M (x n) (x (n + 1)) = 1} =
      forbidden {p : Pattern A G | p.support = ({0, 1} : Finset G) ∧
        M (p.config 0) (p.config 1) ≠ 1} := by
  let W : Finset G := {0, 1}
  ext x
  rw [Set.mem_ofPred_eq, mem_forbidden_iff]
  refine ⟨fun hx p hp n hoc ↦ ?_, fun hx n ↦ by_contra fun hne ↦ ?_⟩
  · have h0 : x n = p.config 0 := by
      simpa using Pattern.occursInAt_iff.mp hoc 0 (hp.1 ▸ Finset.mem_insert_self 0 {1})
    have h1 : x (n + 1) = p.config 1 := Pattern.occursInAt_iff.mp hoc 1
      (hp.1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    exact hp.2 (h0 ▸ h1 ▸ hx n)
  · let p : Pattern A G := Pattern.fromConfig (shift n x) W
    have hp0 : p.config 0 = x n := by
      simpa [p] using Pattern.fromConfig_config_of_mem (shift n x) W (Finset.mem_insert_self 0 {1})
    have hp1 : p.config 1 = x (n + 1) := by
      simpa [p] using Pattern.fromConfig_config_of_mem (shift n x) W
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    exact hx p ⟨Pattern.fromConfig_support _ _, hp0.symm ▸ hp1.symm ▸ hne⟩ n
      ((Pattern.fromConfig_shift_eq_iff_occursInAt (p := p)).mp (by simp [p]))

end MarkovForbiddenCarrier

section MarkovWindowAndSFT

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]

/-- Every one-sided Markov shift over an inhabited discrete alphabet has window `{0, 1}`. -/
theorem oneSidedMarkovShift_hasWindow (M : Matrix A A ℕ) :
    (oneSidedMarkovShift M).HasWindow ({0, 1} : Finset ℕ) :=
  ⟨{p : Pattern A ℕ | p.support = {0, 1} ∧ M (p.config 0) (p.config 1) ≠ 1},
    fun _ hp ↦ hp.1.le, SetLike.coe_injective (markovCarrier_eq_forbidden M)⟩

/-- Every two-sided Markov shift over an inhabited discrete alphabet has window `{0, 1}`. -/
theorem twoSidedMarkovShift_hasWindow (M : Matrix A A ℕ) :
    (twoSidedMarkovShift M).HasWindow ({0, 1} : Finset ℤ) :=
  ⟨{p : Pattern A ℤ | p.support = {0, 1} ∧ M (p.config 0) (p.config 1) ≠ 1},
    fun _ hp ↦ hp.1.le, SetLike.coe_injective (markovCarrier_eq_forbidden M)⟩

/-- Over a finite inhabited discrete alphabet, every one-sided Markov shift is an SFT. -/
theorem oneSidedMarkovShift_isOfFiniteType [Finite A] (M : Matrix A A ℕ) :
    (oneSidedMarkovShift M).IsOfFiniteType := (oneSidedMarkovShift_hasWindow M).isOfFiniteType

/-- Over a finite inhabited discrete alphabet, every two-sided Markov shift is an SFT. -/
theorem twoSidedMarkovShift_isOfFiniteType [Finite A] (M : Matrix A A ℕ) :
    (twoSidedMarkovShift M).IsOfFiniteType := (twoSidedMarkovShift_hasWindow M).isOfFiniteType

end MarkovWindowAndSFT

section MarkovShiftWitnesses

private def witnessBoolMatrix : Matrix Bool Bool ℕ :=
  Matrix.of fun a b ↦ if a && b then 0 else 1

private theorem isZeroOne_witnessBoolMatrix : witnessBoolMatrix.IsZeroOne :=
  fun a b ↦ by cases a <;> cases b <;> simp [witnessBoolMatrix]

/-- `[Nontrivial]` witness on `Bool`: a nonempty proper `oneSidedMarkovShift`. -/
theorem exists_proper_oneSidedMarkovShift :
    ∃ M : Matrix Bool Bool ℕ, M.IsZeroOne ∧
      ⊥ < oneSidedMarkovShift M ∧ oneSidedMarkovShift M < ⊤ := by
  refine ⟨witnessBoolMatrix, isZeroOne_witnessBoolMatrix,
    bot_lt_iff_ne_bot.mpr
      (Subshift.coe_nonempty.mp ⟨fun _ ↦ false, by simp [witnessBoolMatrix]⟩),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have h0 := mem_oneSidedMarkovShift_iff.mp (htop ▸ Subshift.mem_top (fun _ : ℕ ↦ true)) 0
  simp [witnessBoolMatrix] at h0

/-- `[Nontrivial]` witness on `Bool`: a nonempty proper `twoSidedMarkovShift`. -/
theorem exists_proper_twoSidedMarkovShift :
    ∃ M : Matrix Bool Bool ℕ, M.IsZeroOne ∧
      ⊥ < twoSidedMarkovShift M ∧ twoSidedMarkovShift M < ⊤ := by
  refine ⟨witnessBoolMatrix, isZeroOne_witnessBoolMatrix,
    bot_lt_iff_ne_bot.mpr
      (Subshift.coe_nonempty.mp ⟨fun _ ↦ false, by simp [witnessBoolMatrix]⟩),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have h0 := mem_twoSidedMarkovShift_iff.mp (htop ▸ Subshift.mem_top (fun _ : ℤ ↦ true)) 0
  simp [witnessBoolMatrix] at h0

end MarkovShiftWitnesses

section EdgeShifts

/-- The `{0, 1}` **edge adjacency matrix** for source and target maps `src tgt : E → V`, taking
value `1` when `tgt e₁ = src e₂` and `0` otherwise. -/
noncomputable def edgeTransitionMatrix {E V : Type*} (src tgt : E → V) : Matrix E E ℕ := by
  classical exact Matrix.of fun e₁ e₂ ↦ if tgt e₁ = src e₂ then 1 else 0

/-- Definitional expansion of `edgeTransitionMatrix`. -/
theorem edgeTransitionMatrix_def {E V : Type*} (src tgt : E → V) :
    edgeTransitionMatrix src tgt =
      Matrix.of fun e₁ e₂ ↦ by classical exact if tgt e₁ = src e₂ then 1 else 0 := rfl

/-- Entry `(e₁, e₂)` of `edgeTransitionMatrix src tgt` equals `1` iff `tgt e₁ = src e₂`. -/
@[simp, grind =]
theorem edgeTransitionMatrix_apply_eq_one_iff {E V : Type*} {src tgt : E → V} {e₁ e₂ : E} :
    edgeTransitionMatrix src tgt e₁ e₂ = 1 ↔ tgt e₁ = src e₂ := by
  classical
  change (if tgt e₁ = src e₂ then (1 : ℕ) else 0) = 1 ↔ tgt e₁ = src e₂
  split_ifs with h <;> simp [h]

/-- Entry `(e₁, e₂)` of `edgeTransitionMatrix src tgt` equals `0` iff `tgt e₁ ≠ src e₂`. -/
@[simp, grind =]
theorem edgeTransitionMatrix_apply_eq_zero_iff {E V : Type*} {src tgt : E → V} {e₁ e₂ : E} :
    edgeTransitionMatrix src tgt e₁ e₂ = 0 ↔ tgt e₁ ≠ src e₂ := by
  classical
  change (if tgt e₁ = src e₂ then (1 : ℕ) else 0) = 0 ↔ tgt e₁ ≠ src e₂
  split_ifs with h <;> simp [h]

/-- Every edge adjacency matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_edgeTransitionMatrix {E V : Type*} (src tgt : E → V) :
    (edgeTransitionMatrix src tgt).IsZeroOne := fun e₁ e₂ ↦ by
  classical
  by_cases h : tgt e₁ = src e₂
  · exact Or.inr (edgeTransitionMatrix_apply_eq_one_iff.mpr h)
  · exact Or.inl (edgeTransitionMatrix_apply_eq_zero_iff.mpr h)

/-- The **one-sided edge shift** associated to `src tgt : E → V` on a discrete edge set `E`. -/
noncomputable def oneSidedEdgeShift {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (src tgt : E → V) : Subshift E ℕ := oneSidedMarkovShift (edgeTransitionMatrix src tgt)

/-- Definitional expansion of `oneSidedEdgeShift`. -/
theorem oneSidedEdgeShift_def {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (src tgt : E → V) :
    oneSidedEdgeShift src tgt = oneSidedMarkovShift (edgeTransitionMatrix src tgt) := rfl

/-- Membership characterization for `oneSidedEdgeShift src tgt`. -/
@[simp, grind =]
theorem mem_oneSidedEdgeShift_iff {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {src tgt : E → V} {x : ℕ → E} :
    x ∈ oneSidedEdgeShift src tgt ↔ ∀ n : ℕ, tgt (x n) = src (x (n + 1)) := by
  simp [oneSidedEdgeShift]

/-- The **two-sided edge shift** associated to `src tgt : E → V` on a discrete edge set `E`. -/
noncomputable def twoSidedEdgeShift {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (src tgt : E → V) : Subshift E ℤ := twoSidedMarkovShift (edgeTransitionMatrix src tgt)

/-- Definitional expansion of `twoSidedEdgeShift`. -/
theorem twoSidedEdgeShift_def {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (src tgt : E → V) :
    twoSidedEdgeShift src tgt = twoSidedMarkovShift (edgeTransitionMatrix src tgt) := rfl

/-- Membership characterization for `twoSidedEdgeShift src tgt`. -/
@[simp, grind =]
theorem mem_twoSidedEdgeShift_iff {E V : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {src tgt : E → V} {x : ℤ → E} :
    x ∈ twoSidedEdgeShift src tgt ↔ ∀ n : ℤ, tgt (x n) = src (x (n + 1)) := by
  simp [twoSidedEdgeShift]

end EdgeShifts

/-! ### Part 2: Higher-block presentations and reduction of SFTs to Markov shifts -/

section HigherBlockMaps

variable {A : Type*}

/-- The **`N`-th higher-block map** on `ℕ → A`, sending `x` to overlapping `N`-blocks
`(x n, x (n + 1), …, x (n + N - 1))`. -/
def higherBlockMap (N : ℕ) (x : ℕ → A) : ℕ → (Fin N → A) := fun n i ↦ x (n + i.val)

/-- Definitional expansion of `higherBlockMap`. -/
theorem higherBlockMap_def (N : ℕ) (x : ℕ → A) :
    higherBlockMap N x = fun n i ↦ x (n + i.val) := rfl

/-- Pointwise evaluation of `higherBlockMap N x` at position `n` and block index `i`. -/
@[simp, grind =]
theorem higherBlockMap_apply (N : ℕ) (x : ℕ → A) (n : ℕ) (i : Fin N) :
    higherBlockMap N x n i = x (n + i.val) := rfl

/-- `higherBlockMap N` commutes with the additive shift on `ℕ`. -/
theorem higherBlockMap_shift (N : ℕ) (k : ℕ) (x : ℕ → A) :
    higherBlockMap N (shift k x) = shift k (higherBlockMap N x) := by
  ext n i; simp [higherBlockMap, add_assoc]

/-- The **two-sided `N`-th higher-block map** on `ℤ → A`, sending `x` to overlapping `N`-blocks
`(x n, x (n + 1), …, x (n + N - 1))`. -/
def twoSidedHigherBlockMap (N : ℕ) (x : ℤ → A) : ℤ → (Fin N → A) :=
  fun n i ↦ x (n + (i.val : ℤ))

/-- Definitional expansion of `twoSidedHigherBlockMap`. -/
theorem twoSidedHigherBlockMap_def (N : ℕ) (x : ℤ → A) :
    twoSidedHigherBlockMap N x = fun n i ↦ x (n + (i.val : ℤ)) := rfl

/-- Pointwise evaluation of `twoSidedHigherBlockMap N x` at position `n` and block index `i`. -/
@[simp, grind =]
theorem twoSidedHigherBlockMap_apply (N : ℕ) (x : ℤ → A) (n : ℤ) (i : Fin N) :
    twoSidedHigherBlockMap N x n i = x (n + (i.val : ℤ)) := rfl

/-- `twoSidedHigherBlockMap N` commutes with the additive shift on `ℤ`. -/
theorem twoSidedHigherBlockMap_shift (N : ℕ) (k : ℤ) (x : ℤ → A) :
    twoSidedHigherBlockMap N (shift k x) = shift k (twoSidedHigherBlockMap N x) := by
  ext n i; simp [twoSidedHigherBlockMap, add_assoc]

/-- The **`1`-block initial-coordinate projection** `π^(N)` on `ℕ` for `0 < N`. -/
def higherBlockProj {N : ℕ} (hN : 0 < N) (w : ℕ → (Fin N → A)) : ℕ → A :=
  fun n ↦ w n ⟨0, hN⟩

/-- Definitional expansion of `higherBlockProj`. -/
theorem higherBlockProj_def {N : ℕ} (hN : 0 < N) (w : ℕ → (Fin N → A)) :
    higherBlockProj hN w = fun n ↦ w n ⟨0, hN⟩ := rfl

/-- Pointwise evaluation of `higherBlockProj hN w` at coordinate `n`. -/
@[simp, grind =]
theorem higherBlockProj_apply {N : ℕ} (hN : 0 < N) (w : ℕ → (Fin N → A)) (n : ℕ) :
    higherBlockProj hN w n = w n ⟨0, hN⟩ := rfl

/-- `higherBlockProj hN` commutes with the additive shift on `ℕ`. -/
theorem higherBlockProj_shift {N : ℕ} (hN : 0 < N) (k : ℕ) (w : ℕ → (Fin N → A)) :
    higherBlockProj hN (shift k w) = shift k (higherBlockProj hN w) := rfl

/-- `higherBlockProj hN` is a left inverse to `higherBlockMap N`. -/
@[simp]
theorem higherBlockProj_higherBlockMap {N : ℕ} (hN : 0 < N) (x : ℕ → A) :
    higherBlockProj hN (higherBlockMap N x) = x := by ext n; simp

/-- The **two-sided `1`-block initial-coordinate projection** `π^(N)` on `ℤ` for `0 < N`. -/
def twoSidedHigherBlockProj {N : ℕ} (hN : 0 < N) (w : ℤ → (Fin N → A)) : ℤ → A :=
  fun n ↦ w n ⟨0, hN⟩

/-- Definitional expansion of `twoSidedHigherBlockProj`. -/
theorem twoSidedHigherBlockProj_def {N : ℕ} (hN : 0 < N) (w : ℤ → (Fin N → A)) :
    twoSidedHigherBlockProj hN w = fun n ↦ w n ⟨0, hN⟩ := rfl

/-- Pointwise evaluation of `twoSidedHigherBlockProj hN w` at coordinate `n`. -/
@[simp, grind =]
theorem twoSidedHigherBlockProj_apply {N : ℕ} (hN : 0 < N) (w : ℤ → (Fin N → A)) (n : ℤ) :
    twoSidedHigherBlockProj hN w n = w n ⟨0, hN⟩ := rfl

/-- `twoSidedHigherBlockProj hN` commutes with the additive shift on `ℤ`. -/
theorem twoSidedHigherBlockProj_shift {N : ℕ} (hN : 0 < N) (k : ℤ) (w : ℤ → (Fin N → A)) :
    twoSidedHigherBlockProj hN (shift k w) = shift k (twoSidedHigherBlockProj hN w) := rfl

/-- `twoSidedHigherBlockProj hN` is a left inverse to `twoSidedHigherBlockMap N`. -/
@[simp]
theorem twoSidedHigherBlockProj_twoSidedHigherBlockMap {N : ℕ} (hN : 0 < N) (x : ℤ → A) :
    twoSidedHigherBlockProj hN (twoSidedHigherBlockMap N x) = x := by ext n; simp

/-- The **one-sided overlap consistency locus** of block sequences `w : ℕ → (Fin N → A)`
satisfying `(w n)_{j+1} = (w (n + 1))_j` for all `n : ℕ` and `j + 1 < N`. -/
def higherBlockOverlapSet (N : ℕ) : Set (ℕ → (Fin N → A)) :=
  {w | ∀ (n : ℕ) (j : ℕ) (hj : j + 1 < N),
    w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩}

/-- Definitional expansion of `higherBlockOverlapSet`. -/
theorem higherBlockOverlapSet_def (N : ℕ) :
    (higherBlockOverlapSet N : Set (ℕ → (Fin N → A))) =
      {w | ∀ (n : ℕ) (j : ℕ) (hj : j + 1 < N),
        w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩} := rfl

/-- Membership characterization for `higherBlockOverlapSet N`. -/
@[simp, grind =]
theorem mem_higherBlockOverlapSet_iff {N : ℕ} {w : ℕ → (Fin N → A)} :
    w ∈ higherBlockOverlapSet N ↔
      ∀ (n : ℕ) (j : ℕ) (hj : j + 1 < N),
        w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩ := Iff.rfl

/-- Every `higherBlockMap N x` lies in `higherBlockOverlapSet N`. -/
theorem higherBlockMap_mem_higherBlockOverlapSet (N : ℕ) (x : ℕ → A) :
    higherBlockMap N x ∈ higherBlockOverlapSet N := fun n j _ ↦ by
  simp only [higherBlockMap_apply]; congr 1; omega

/-- On `higherBlockOverlapSet N` (`0 < N`), `higherBlockMap N ∘ higherBlockProj hN = id`. -/
theorem higherBlockMap_higherBlockProj_of_mem {N : ℕ} (hN : 0 < N) {w : ℕ → (Fin N → A)}
    (hw : w ∈ higherBlockOverlapSet N) :
    higherBlockMap N (higherBlockProj hN w) = w := by
  have hrec : ∀ (k : ℕ) (hk : k < N) (n : ℕ), w n ⟨k, hk⟩ = w (n + k) ⟨0, hN⟩ := by
    intro k; induction k with
    | zero => intro hk n; simp
    | succ k ih => intro hk n; rw [hw n k hk, ih (Nat.lt_of_succ_lt hk) (n + 1)]; congr 1; omega
  ext n ⟨k, hk⟩; simpa using (hrec k hk n).symm

/-- For `0 < N`, the image of `S` under `higherBlockMap N` is `Ω_N ∩ (π^(N))⁻¹' S`. -/
theorem image_higherBlockMap_eq {N : ℕ} (hN : 0 < N) (S : Set (ℕ → A)) :
    higherBlockMap N '' S = higherBlockOverlapSet N ∩ higherBlockProj hN ⁻¹' S := by
  ext w
  refine ⟨?_, fun ⟨hw, hproj⟩ ↦
    ⟨higherBlockProj hN w, hproj, higherBlockMap_higherBlockProj_of_mem hN hw⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨higherBlockMap_mem_higherBlockOverlapSet N x, by simpa using hx⟩

/-- For `0 < N`, the range of `higherBlockMap N` equals `higherBlockOverlapSet N`. -/
theorem range_higherBlockMap_eq {N : ℕ} (hN : 0 < N) :
    range (higherBlockMap (A := A) N) = higherBlockOverlapSet N := by
  simpa using image_higherBlockMap_eq hN (univ : Set (ℕ → A))

/-- The **two-sided overlap consistency locus** `Ω_N ⊆ ℤ → (Fin N → A)`. -/
def twoSidedHigherBlockOverlapSet (N : ℕ) : Set (ℤ → (Fin N → A)) :=
  {w | ∀ (n : ℤ) (j : ℕ) (hj : j + 1 < N),
    w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩}

/-- Definitional expansion of `twoSidedHigherBlockOverlapSet`. -/
theorem twoSidedHigherBlockOverlapSet_def (N : ℕ) :
    (twoSidedHigherBlockOverlapSet N : Set (ℤ → (Fin N → A))) =
      {w | ∀ (n : ℤ) (j : ℕ) (hj : j + 1 < N),
        w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩} := rfl

/-- Membership characterization for `twoSidedHigherBlockOverlapSet N`. -/
@[simp, grind =]
theorem mem_twoSidedHigherBlockOverlapSet_iff {N : ℕ} {w : ℤ → (Fin N → A)} :
    w ∈ twoSidedHigherBlockOverlapSet N ↔
      ∀ (n : ℤ) (j : ℕ) (hj : j + 1 < N),
        w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩ := Iff.rfl

/-- Every `twoSidedHigherBlockMap N x` lies in `twoSidedHigherBlockOverlapSet N`. -/
theorem twoSidedHigherBlockMap_mem_twoSidedHigherBlockOverlapSet (N : ℕ) (x : ℤ → A) :
    twoSidedHigherBlockMap N x ∈ twoSidedHigherBlockOverlapSet N := fun n j _ ↦ by
  simp only [twoSidedHigherBlockMap_apply]; congr 1; omega

/-- On `twoSidedHigherBlockOverlapSet N` (`0 < N`),
`twoSidedHigherBlockMap N ∘ twoSidedHigherBlockProj hN = id`. -/
theorem twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem {N : ℕ} (hN : 0 < N)
    {w : ℤ → (Fin N → A)} (hw : w ∈ twoSidedHigherBlockOverlapSet N) :
    twoSidedHigherBlockMap N (twoSidedHigherBlockProj hN w) = w := by
  have hrec : ∀ (k : ℕ) (hk : k < N) (n : ℤ),
      w n ⟨k, hk⟩ = w (n + (k : ℤ)) ⟨0, hN⟩ := by
    intro k; induction k with
    | zero => intro hk n; simp
    | succ k ih => intro hk n; rw [hw n k hk, ih (Nat.lt_of_succ_lt hk) (n + 1)]; congr 1; omega
  ext n ⟨k, hk⟩; simpa using (hrec k hk n).symm

/-- For `0 < N`, `twoSidedHigherBlockMap N '' S` equals `Ω_N ∩ (π^(N))⁻¹' S`. -/
theorem image_twoSidedHigherBlockMap_eq {N : ℕ} (hN : 0 < N) (S : Set (ℤ → A)) :
    twoSidedHigherBlockMap N '' S =
      twoSidedHigherBlockOverlapSet N ∩ twoSidedHigherBlockProj hN ⁻¹' S := by
  ext w
  refine ⟨?_, fun ⟨hw, hproj⟩ ↦
    ⟨twoSidedHigherBlockProj hN w, hproj,
      twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hN hw⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨twoSidedHigherBlockMap_mem_twoSidedHigherBlockOverlapSet N x, by simpa using hx⟩

/-- For `0 < N`, the range of `twoSidedHigherBlockMap N` equals
`twoSidedHigherBlockOverlapSet N`. -/
theorem range_twoSidedHigherBlockMap_eq {N : ℕ} (hN : 0 < N) :
    range (twoSidedHigherBlockMap (A := A) N) = twoSidedHigherBlockOverlapSet N := by
  simpa using image_twoSidedHigherBlockMap_eq hN (univ : Set (ℤ → A))

end HigherBlockMaps

section HigherBlockTopology

variable {A : Type*} [TopologicalSpace A]

/-- `higherBlockMap N` is continuous with respect to the product topologies. -/
@[fun_prop]
theorem continuous_higherBlockMap (N : ℕ) : Continuous (higherBlockMap (A := A) N) :=
  continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_apply (n + i.val)

/-- `twoSidedHigherBlockMap N` is continuous with respect to the product topologies. -/
@[fun_prop]
theorem continuous_twoSidedHigherBlockMap (N : ℕ) :
    Continuous (twoSidedHigherBlockMap (A := A) N) :=
  continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_apply (n + (i.val : ℤ))

/-- `higherBlockProj hN` is continuous with respect to the product topologies. -/
@[fun_prop]
theorem continuous_higherBlockProj {N : ℕ} (hN : 0 < N) :
    Continuous (higherBlockProj (A := A) hN) :=
  continuous_pi fun n ↦ (continuous_apply (⟨0, hN⟩ : Fin N)).comp (continuous_apply n)

/-- `twoSidedHigherBlockProj hN` is continuous with respect to the product topologies. -/
@[fun_prop]
theorem continuous_twoSidedHigherBlockProj {N : ℕ} (hN : 0 < N) :
    Continuous (twoSidedHigherBlockProj (A := A) hN) :=
  continuous_pi fun n ↦ (continuous_apply (⟨0, hN⟩ : Fin N)).comp (continuous_apply n)

/-- When `A` is discrete (or more generally `T₂`), `higherBlockOverlapSet N` is closed. -/
theorem isClosed_higherBlockOverlapSet [T2Space A] (N : ℕ) :
    IsClosed (higherBlockOverlapSet (A := A) N) := by
  have heq : higherBlockOverlapSet (A := A) N =
      ⋂ (n : ℕ) (j : ℕ) (hj : j + 1 < N),
        {w : ℕ → (Fin N → A) |
          w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩} := by
    ext w; simp [higherBlockOverlapSet]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦ isClosed_eq
    ((continuous_apply (⟨j + 1, hj⟩ : Fin N)).comp (continuous_apply n))
    ((continuous_apply (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin N)).comp (continuous_apply (n + 1)))

/-- When `A` is `T₂`, `twoSidedHigherBlockOverlapSet N` is closed. -/
theorem isClosed_twoSidedHigherBlockOverlapSet [T2Space A] (N : ℕ) :
    IsClosed (twoSidedHigherBlockOverlapSet (A := A) N) := by
  have heq : twoSidedHigherBlockOverlapSet (A := A) N =
      ⋂ (n : ℤ) (j : ℕ) (hj : j + 1 < N),
        {w : ℤ → (Fin N → A) |
          w n ⟨j + 1, hj⟩ = w (n + 1) ⟨j, Nat.lt_of_succ_lt hj⟩} := by
    ext w; simp [twoSidedHigherBlockOverlapSet]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ isClosed_iInter fun hj ↦ isClosed_eq
    ((continuous_apply (⟨j + 1, hj⟩ : Fin N)).comp (continuous_apply n))
    ((continuous_apply (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin N)).comp (continuous_apply (n + 1)))

/-- For any `X : Subshift A ℕ` over a `T₂` alphabet and `0 < N`, its **`N`-th higher-block
presentation** `X^[N] = β_N '' X` is a subshift of `ℕ → (Fin N → A)`. -/
def Subshift.higherBlock [T2Space A] (X : Subshift A ℕ) {N : ℕ} (hN : 0 < N) :
    Subshift (Fin N → A) ℕ where
  carrier := higherBlockMap N '' (X : Set (ℕ → A))
  isClosed := image_higherBlockMap_eq hN _ ▸ (isClosed_higherBlockOverlapSet N).inter
    (X.isClosed.preimage (continuous_higherBlockProj hN))
  mapsTo k := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨shift k x, X.mapsTo k hx, higherBlockMap_shift N k x⟩

/-- Definitional expansion of `Subshift.higherBlock`. -/
theorem Subshift.higherBlock_def [T2Space A] (X : Subshift A ℕ) {N : ℕ} (hN : 0 < N) :
    ((X.higherBlock hN : Subshift (Fin N → A) ℕ) : Set (ℕ → (Fin N → A))) =
      higherBlockMap N '' (X : Set (ℕ → A)) := rfl

/-- Membership characterization for `Subshift.higherBlock`. -/
@[simp, grind =]
theorem Subshift.mem_higherBlock_iff [T2Space A] {X : Subshift A ℕ} {N : ℕ} {hN : 0 < N}
    {w : ℕ → (Fin N → A)} :
    w ∈ X.higherBlock hN ↔ ∃ x ∈ X, higherBlockMap N x = w := Iff.rfl

/-- Characterization of `Subshift.higherBlock` via overlap consistency and initial projection. -/
theorem Subshift.mem_higherBlock_iff_overlap_and_proj [T2Space A] {X : Subshift A ℕ} {N : ℕ}
    {hN : 0 < N} {w : ℕ → (Fin N → A)} :
    w ∈ X.higherBlock hN ↔ w ∈ higherBlockOverlapSet N ∧ higherBlockProj hN w ∈ X :=
  Set.ext_iff.mp (image_higherBlockMap_eq hN (X : Set (ℕ → A))) w

/-- The **higher-block topological conjugacy** `X ≃ₜ X.higherBlock hN` induced by
`higherBlockMap N` with explicit inverse `higherBlockProj hN`. -/
def Subshift.higherBlockHomeomorph [T2Space A] (X : Subshift A ℕ) {N : ℕ} (hN : 0 < N) :
    X ≃ₜ X.higherBlock hN where
  toFun x := ⟨higherBlockMap N x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun w := ⟨higherBlockProj hN w.val,
    (Subshift.mem_higherBlock_iff_overlap_and_proj.mp w.property).2⟩
  left_inv x := Subtype.ext (higherBlockProj_higherBlockMap hN x.val)
  right_inv w := Subtype.ext (higherBlockMap_higherBlockProj_of_mem hN
    (Subshift.mem_higherBlock_iff_overlap_and_proj.mp w.property).1)
  continuous_toFun := ((continuous_higherBlockMap N).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_higherBlockProj hN).comp continuous_subtypeVal).subtype_mk _

/-- Explicit forward evaluation of `Subshift.higherBlockHomeomorph`. -/
theorem Subshift.higherBlockHomeomorph_def [T2Space A] (X : Subshift A ℕ) {N : ℕ} (hN : 0 < N)
    (x : X) : X.higherBlockHomeomorph hN x =
        ⟨higherBlockMap N x.val, ⟨x.val, x.property, rfl⟩⟩ := rfl

/-- Coercion of `X.higherBlockHomeomorph hN x` equals `higherBlockMap N x`. -/
@[simp, grind =]
theorem Subshift.coe_higherBlockHomeomorph_apply [T2Space A] (X : Subshift A ℕ) {N : ℕ}
    (hN : 0 < N) (x : X) :
    ((X.higherBlockHomeomorph hN x : X.higherBlock hN) : ℕ → (Fin N → A)) =
      higherBlockMap N x.val := rfl

/-- Coercion of `(X.higherBlockHomeomorph hN).symm w` equals `higherBlockProj hN w`. -/
@[simp, grind =]
theorem Subshift.coe_higherBlockHomeomorph_symm_apply [T2Space A] (X : Subshift A ℕ) {N : ℕ}
    (hN : 0 < N) (w : X.higherBlock hN) :
    (((X.higherBlockHomeomorph hN).symm w : X) : ℕ → A) = higherBlockProj hN w.val := rfl

/-- `Subshift.higherBlockHomeomorph` intertwines the restricted shifts on `X` and
`X.higherBlock hN`. -/
theorem Subshift.higherBlockHomeomorph_restrictShift [T2Space A] (X : Subshift A ℕ) {N : ℕ}
    (hN : 0 < N) (k : ℕ) (x : X) :
    X.higherBlockHomeomorph hN (X.restrictShift k x) =
      (X.higherBlock hN).restrictShift k (X.higherBlockHomeomorph hN x) :=
  Subtype.ext (higherBlockMap_shift N k x.val)

/-- For any two-sided subshift `X : Subshift A ℤ` over a `T₂` alphabet and `0 < N`, its **`N`-th
higher-block presentation** `X^[N] = β_N '' X` is a subshift of `ℤ → (Fin N → A)`. -/
def Subshift.twoSidedHigherBlock [T2Space A] (X : Subshift A ℤ) {N : ℕ} (hN : 0 < N) :
    Subshift (Fin N → A) ℤ where
  carrier := twoSidedHigherBlockMap N '' (X : Set (ℤ → A))
  isClosed := image_twoSidedHigherBlockMap_eq hN _ ▸
    (isClosed_twoSidedHigherBlockOverlapSet N).inter
      (X.isClosed.preimage (continuous_twoSidedHigherBlockProj hN))
  mapsTo k := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨shift k x, X.mapsTo k hx, twoSidedHigherBlockMap_shift N k x⟩

/-- Definitional expansion of `Subshift.twoSidedHigherBlock`. -/
theorem Subshift.twoSidedHigherBlock_def [T2Space A] (X : Subshift A ℤ) {N : ℕ} (hN : 0 < N) :
    ((X.twoSidedHigherBlock hN : Subshift (Fin N → A) ℤ) : Set (ℤ → (Fin N → A))) =
      twoSidedHigherBlockMap N '' (X : Set (ℤ → A)) := rfl

/-- Membership characterization for `Subshift.twoSidedHigherBlock`. -/
@[simp, grind =]
theorem Subshift.mem_twoSidedHigherBlock_iff [T2Space A] {X : Subshift A ℤ} {N : ℕ} {hN : 0 < N}
    {w : ℤ → (Fin N → A)} :
    w ∈ X.twoSidedHigherBlock hN ↔ ∃ x ∈ X, twoSidedHigherBlockMap N x = w := Iff.rfl

/-- Characterization of `Subshift.twoSidedHigherBlock` via overlap consistency and projection. -/
theorem Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj [T2Space A] {X : Subshift A ℤ}
    {N : ℕ} {hN : 0 < N} {w : ℤ → (Fin N → A)} :
    w ∈ X.twoSidedHigherBlock hN ↔
      w ∈ twoSidedHigherBlockOverlapSet N ∧ twoSidedHigherBlockProj hN w ∈ X :=
  Set.ext_iff.mp (image_twoSidedHigherBlockMap_eq hN (X : Set (ℤ → A))) w

/-- The **two-sided higher-block topological conjugacy** `X ≃ₜ X.twoSidedHigherBlock hN`. -/
def Subshift.twoSidedHigherBlockHomeomorph [T2Space A] (X : Subshift A ℤ) {N : ℕ} (hN : 0 < N) :
    X ≃ₜ X.twoSidedHigherBlock hN where
  toFun x := ⟨twoSidedHigherBlockMap N x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun w := ⟨twoSidedHigherBlockProj hN w.val,
    (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mp w.property).2⟩
  left_inv x := Subtype.ext (twoSidedHigherBlockProj_twoSidedHigherBlockMap hN x.val)
  right_inv w := Subtype.ext (twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hN
    (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mp w.property).1)
  continuous_toFun :=
    ((continuous_twoSidedHigherBlockMap N).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_twoSidedHigherBlockProj hN).comp continuous_subtypeVal).subtype_mk _

/-- Explicit forward evaluation of `Subshift.twoSidedHigherBlockHomeomorph`. -/
theorem Subshift.twoSidedHigherBlockHomeomorph_def [T2Space A] (X : Subshift A ℤ) {N : ℕ}
    (hN : 0 < N) (x : X) :
    X.twoSidedHigherBlockHomeomorph hN x =
      ⟨twoSidedHigherBlockMap N x.val, ⟨x.val, x.property, rfl⟩⟩ := rfl

/-- Coercion of `X.twoSidedHigherBlockHomeomorph hN x` equals `twoSidedHigherBlockMap N x`. -/
@[simp, grind =]
theorem Subshift.coe_twoSidedHigherBlockHomeomorph_apply [T2Space A] (X : Subshift A ℤ) {N : ℕ}
    (hN : 0 < N) (x : X) :
    ((X.twoSidedHigherBlockHomeomorph hN x : X.twoSidedHigherBlock hN) : ℤ → (Fin N → A)) =
      twoSidedHigherBlockMap N x.val := rfl

/-- Coercion of `(X.twoSidedHigherBlockHomeomorph hN).symm w` equals
`twoSidedHigherBlockProj hN w`. -/
@[simp, grind =]
theorem Subshift.coe_twoSidedHigherBlockHomeomorph_symm_apply [T2Space A] (X : Subshift A ℤ)
    {N : ℕ} (hN : 0 < N) (w : X.twoSidedHigherBlock hN) :
    (((X.twoSidedHigherBlockHomeomorph hN).symm w : X) : ℤ → A) =
      twoSidedHigherBlockProj hN w.val := rfl

/-- `Subshift.twoSidedHigherBlockHomeomorph` intertwines the restricted shifts on `X` and
`X.twoSidedHigherBlock hN`. -/
theorem Subshift.twoSidedHigherBlockHomeomorph_restrictShift [T2Space A] (X : Subshift A ℤ)
    {N : ℕ} (hN : 0 < N) (k : ℤ) (x : X) :
    X.twoSidedHigherBlockHomeomorph hN (X.restrictShift k x) =
      (X.twoSidedHigherBlock hN).restrictShift k (X.twoSidedHigherBlockHomeomorph hN x) :=
  Subtype.ext (twoSidedHigherBlockMap_shift N k x.val)

end HigherBlockTopology

section SFTReduction

variable {A : Type*} [Inhabited A]

/-- The combined `(N + 1)`-tuple `(u_0, …, u_{N-1}, v_{N-1})` extended by `default` to `ℕ → A`
for testing forbidden patterns supported in `{0, …, N}`. -/
def combineHigherBlocks {N : ℕ} (hN : 0 < N) (u v : Fin N → A) (k : ℕ) : A :=
  if hk : k < N then u ⟨k, hk⟩
  else if k = N then v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  else default

/-- Definitional expansion of `combineHigherBlocks`. -/
theorem combineHigherBlocks_def {N : ℕ} (hN : 0 < N) (u v : Fin N → A) (k : ℕ) :
    combineHigherBlocks hN u v k =
      if hk : k < N then u ⟨k, hk⟩
      else if k = N then v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      else default := rfl

/-- Evaluation of `combineHigherBlocks hN u v k` for `k < N`. -/
@[simp, grind =]
theorem combineHigherBlocks_apply_of_lt {N : ℕ} (hN : 0 < N) (u v : Fin N → A) {k : ℕ}
    (hk : k < N) : combineHigherBlocks hN u v k = u ⟨k, hk⟩ := dite_eq_left hk

/-- Evaluation of `combineHigherBlocks hN u v` at index `N`. -/
@[simp, grind =]
theorem combineHigherBlocks_apply_self {N : ℕ} (hN : 0 < N) (u v : Fin N → A) :
    combineHigherBlocks hN u v N = v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  simp [combineHigherBlocks]

/-- Evaluation of `combineHigherBlocks hN u v k` for `N < k` yields `default`. -/
@[simp, grind =]
theorem combineHigherBlocks_apply_of_gt {N : ℕ} (hN : 0 < N) (u v : Fin N → A) {k : ℕ}
    (hk : N < k) : combineHigherBlocks hN u v k = default := by
  simp [combineHigherBlocks, Nat.not_lt.mpr hk.le, hk.ne']

/-- The `{0, 1}`-transition matrix on `Fin N → A` encoding `N`-block overlap consistency and
avoidance of all patterns `p ∈ F` at position `0`. -/
noncomputable def sftMarkovMatrix {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℕ)) :
    Matrix (Fin N → A) (Fin N → A) ℕ := by
  classical exact Matrix.of fun u v ↦
    if (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        ∀ p ∈ F, ¬ p.occursInAt (combineHigherBlocks hN u v) 0
    then 1 else 0

/-- Definitional expansion of `sftMarkovMatrix`. -/
theorem sftMarkovMatrix_def {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℕ)) :
    sftMarkovMatrix hN F = Matrix.of fun u v ↦ by
      classical
      exact
        if (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
          ∀ p ∈ F, ¬ p.occursInAt (combineHigherBlocks hN u v) 0
        then 1 else 0 := rfl

/-- Entry `(u, v)` of `sftMarkovMatrix hN F` equals `1` iff `u, v` overlap and avoid `F` at `0`. -/
@[simp, grind =]
theorem sftMarkovMatrix_apply_eq_one_iff {N : ℕ} {hN : 0 < N} {F : Set (Pattern A ℕ)}
    {u v : Fin N → A} :
    sftMarkovMatrix hN F u v = 1 ↔
      (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        ∀ p ∈ F, ¬ p.occursInAt (combineHigherBlocks hN u v) 0 := by
  classical
  change (if _ then (1 : ℕ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Entry `(u, v)` of `sftMarkovMatrix hN F` equals `0` iff the transition condition fails. -/
@[simp, grind =]
theorem sftMarkovMatrix_apply_eq_zero_iff {N : ℕ} {hN : 0 < N} {F : Set (Pattern A ℕ)}
    {u v : Fin N → A} :
    sftMarkovMatrix hN F u v = 0 ↔
      ¬ ((∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
          ∀ p ∈ F, ¬ p.occursInAt (combineHigherBlocks hN u v) 0) := by
  classical
  change (if _ then (1 : ℕ) else 0) = 0 ↔ _
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- `sftMarkovMatrix hN F` is a `{0, 1}`-matrix. -/
theorem isZeroOne_sftMarkovMatrix {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℕ)) :
    (sftMarkovMatrix hN F).IsZeroOne := fun u v ↦ by
  classical
  change (if _ then (1 : ℕ) else 0) = 0 ∨ (if _ then (1 : ℕ) else 0) = 1
  split_ifs <;> simp

private theorem combineHigherBlocks_higherBlockMap {N : ℕ} (hN : 0 < N) (x : ℕ → A) (n : ℕ)
    {k : ℕ} (hk : k < N + 1) :
    combineHigherBlocks hN (higherBlockMap N x n) (higherBlockMap N x (n + 1)) k = x (n + k) := by
  by_cases hlt : k < N
  · simp [hlt]
  · obtain rfl : k = N := by omega
    simp only [combineHigherBlocks_apply_self, higherBlockMap_apply]; congr 1; omega

/-- **Reduction of bounded-window one-sided SFTs to topological Markov shifts**: if every pattern
in `F : Set (Pattern A ℕ)` has support contained in `Finset.range (N + 1)` (`0 < N`), then
`(Subshift.ofForbidden F).higherBlock hN = oneSidedMarkovShift (sftMarkovMatrix hN F)`. -/
theorem higherBlock_ofForbidden_eq_oneSidedMarkovShift
    [TopologicalSpace A] [DiscreteTopology A] {N : ℕ} (hN : 0 < N)
    {F : Set (Pattern A ℕ)} (hF : ∀ p ∈ F, p.support ⊆ Finset.range (N + 1)) :
    (Subshift.ofForbidden F).higherBlock hN = oneSidedMarkovShift (sftMarkovMatrix hN F) := by
  ext w
  rw [Subshift.mem_higherBlock_iff_overlap_and_proj, mem_oneSidedMarkovShift_iff]
  refine ⟨fun ⟨hw, hx⟩ n ↦ sftMarkovMatrix_apply_eq_one_iff.mpr
      ⟨fun j hj ↦ hw n j hj, fun p hp hoc ↦ ?_⟩, fun hm ↦ ?_⟩
  · have hw_eq := higherBlockMap_higherBlockProj_of_mem hN hw
    refine Subshift.mem_ofForbidden_iff.mp hx p hp n (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
    have hcomb := combineHigherBlocks_higherBlockMap hN (higherBlockProj hN w) n
      (Finset.mem_range.mp (hF p hp hh))
    rw [hw_eq] at hcomb; simpa [hcomb] using Pattern.occursInAt_iff.mp hoc h hh
  · have hw : w ∈ higherBlockOverlapSet N := fun n j hj ↦
      (sftMarkovMatrix_apply_eq_one_iff.mp (hm n)).1 j hj
    refine ⟨hw, Subshift.mem_ofForbidden_iff.mpr fun p hp n hoc ↦ ?_⟩
    have hw_eq := higherBlockMap_higherBlockProj_of_mem hN hw
    refine (sftMarkovMatrix_apply_eq_one_iff.mp (hm n)).2 p hp
      (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
    have hcomb := combineHigherBlocks_higherBlockMap hN (higherBlockProj hN w) n
      (Finset.mem_range.mp (hF p hp hh))
    rw [hw_eq] at hcomb; simpa [hcomb] using Pattern.occursInAt_iff.mp hoc h hh

/-- Every one-sided SFT `X : Subshift A ℕ` is topologically conjugate via a shift-equivariant
homeomorphism to `oneSidedMarkovShift M` for some `N > 0` and `{0, 1}`-matrix `M`. -/
theorem Subshift.IsOfFiniteType.exists_oneSidedMarkovShift_conjugacy
    [TopologicalSpace A] [DiscreteTopology A] {X : Subshift A ℕ} (hX : X.IsOfFiniteType) :
    ∃ N > 0, ∃ M : Matrix (Fin N → A) (Fin N → A) ℕ,
      M.IsZeroOne ∧ ∃ e : X ≃ₜ oneSidedMarkovShift M,
        ∀ (k : ℕ) (x : X),
          e (X.restrictShift k x) = (oneSidedMarkovShift M).restrictShift k (e x) := by
  obtain ⟨W, F, hFW, rfl⟩ := hX.exists_hasWindow
  let N : ℕ := W.sup id + 1
  have hN : 0 < N := Nat.succ_pos _
  have hF_range : ∀ p ∈ F, p.support ⊆ Finset.range (N + 1) := fun p hp h hh ↦ by
    have hle : h ≤ W.sup id := Finset.le_sup (f := id) (hFW p hp hh)
    exact Finset.mem_range.mpr (by omega)
  have heq := higherBlock_ofForbidden_eq_oneSidedMarkovShift hN hF_range
  refine ⟨N, hN, sftMarkovMatrix hN F, isZeroOne_sftMarkovMatrix hN F,
    ((Subshift.ofForbidden F).higherBlockHomeomorph hN).trans
      (Homeomorph.setCongr (congrArg SetLike.coe heq)), fun k x ↦ ?_⟩
  ext n i
  exact congrArg (fun z : (Subshift.ofForbidden F).higherBlock hN ↦ z.val n i)
    ((Subshift.ofForbidden F).higherBlockHomeomorph_restrictShift hN k x)

/-- Extension of `combineHigherBlocks hN u v` to `ℤ → A` (`default` on negative integers). -/
def twoSidedCombineHigherBlocks {N : ℕ} (hN : 0 < N) (u v : Fin N → A) (z : ℤ) : A :=
  if 0 ≤ z then combineHigherBlocks hN u v z.natAbs else default

/-- Definitional expansion of `twoSidedCombineHigherBlocks`. -/
theorem twoSidedCombineHigherBlocks_def {N : ℕ} (hN : 0 < N) (u v : Fin N → A) (z : ℤ) :
    twoSidedCombineHigherBlocks hN u v z =
      if 0 ≤ z then combineHigherBlocks hN u v z.natAbs else default := rfl

/-- Evaluation of `twoSidedCombineHigherBlocks hN u v z` for nonnegative `z : ℤ`. -/
@[simp, grind =]
theorem twoSidedCombineHigherBlocks_apply_of_nonneg {N : ℕ} (hN : 0 < N) (u v : Fin N → A)
    {z : ℤ} (hz : 0 ≤ z) :
    twoSidedCombineHigherBlocks hN u v z = combineHigherBlocks hN u v z.natAbs := ite_eq_left hz

/-- Evaluation of `twoSidedCombineHigherBlocks hN u v z` for negative `z : ℤ` yields `default`. -/
@[simp, grind =]
theorem twoSidedCombineHigherBlocks_apply_of_neg {N : ℕ} (hN : 0 < N) (u v : Fin N → A)
    {z : ℤ} (hz : z < 0) :
    twoSidedCombineHigherBlocks hN u v z = default := ite_eq_right (not_le.mpr hz)

/-- The `{0, 1}`-transition matrix on `Fin N → A` encoding two-sided SFT patterns supported in
`{0, …, N} ⊆ ℤ`. -/
noncomputable def twoSidedSftMarkovMatrix {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℤ)) :
    Matrix (Fin N → A) (Fin N → A) ℕ := by
  classical exact Matrix.of fun u v ↦
    if (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        ∀ p ∈ F, ¬ p.occursInAt (twoSidedCombineHigherBlocks hN u v) 0
    then 1 else 0

/-- Definitional expansion of `twoSidedSftMarkovMatrix`. -/
theorem twoSidedSftMarkovMatrix_def {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℤ)) :
    twoSidedSftMarkovMatrix hN F = Matrix.of fun u v ↦ by
      classical
      exact
        if (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
          ∀ p ∈ F, ¬ p.occursInAt (twoSidedCombineHigherBlocks hN u v) 0
        then 1 else 0 := rfl

/-- Entry `(u, v)` of `twoSidedSftMarkovMatrix hN F` is `1` iff `u, v` overlap and avoid `F`. -/
@[simp, grind =]
theorem twoSidedSftMarkovMatrix_apply_eq_one_iff {N : ℕ} {hN : 0 < N} {F : Set (Pattern A ℤ)}
    {u v : Fin N → A} :
    twoSidedSftMarkovMatrix hN F u v = 1 ↔
      (∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        ∀ p ∈ F, ¬ p.occursInAt (twoSidedCombineHigherBlocks hN u v) 0 := by
  classical
  change (if _ then (1 : ℕ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Entry `(u, v)` of `twoSidedSftMarkovMatrix hN F` is `0` iff the transition condition fails. -/
@[simp, grind =]
theorem twoSidedSftMarkovMatrix_apply_eq_zero_iff {N : ℕ} {hN : 0 < N} {F : Set (Pattern A ℤ)}
    {u v : Fin N → A} :
    twoSidedSftMarkovMatrix hN F u v = 0 ↔
      ¬ ((∀ (j : ℕ) (hj : j + 1 < N), u ⟨j + 1, hj⟩ = v ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
          ∀ p ∈ F, ¬ p.occursInAt (twoSidedCombineHigherBlocks hN u v) 0) := by
  classical
  change (if _ then (1 : ℕ) else 0) = 0 ↔ _
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- `twoSidedSftMarkovMatrix hN F` is a `{0, 1}`-matrix. -/
theorem isZeroOne_twoSidedSftMarkovMatrix {N : ℕ} (hN : 0 < N) (F : Set (Pattern A ℤ)) :
    (twoSidedSftMarkovMatrix hN F).IsZeroOne := fun u v ↦ by
  classical
  change (if _ then (1 : ℕ) else 0) = 0 ∨ (if _ then (1 : ℕ) else 0) = 1
  split_ifs <;> simp

private theorem twoSidedCombineHigherBlocks_twoSidedHigherBlockMap {N : ℕ} (hN : 0 < N)
    (x : ℤ → A) (n : ℤ) {h : ℤ} (hh0 : 0 ≤ h) (hhN : h ≤ (N : ℤ)) :
    twoSidedCombineHigherBlocks hN (twoSidedHigherBlockMap N x n)
      (twoSidedHigherBlockMap N x (n + 1)) h = x (n + h) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hh0
  rw [twoSidedCombineHigherBlocks_apply_of_nonneg hN _ _ (Int.natCast_nonneg k), Int.natAbs_natCast]
  by_cases hlt : k < N
  · simp [hlt]
  · obtain rfl : k = N := by omega
    simp only [combineHigherBlocks_apply_self, twoSidedHigherBlockMap_apply]; congr 1; omega

/-- **Reduction of `[0, N]`-supported two-sided SFTs to Markov shifts**: if supports in `F` lie
in `Finset.Icc 0 (N : ℤ)` (`0 < N`), `(Subshift.ofForbidden F).twoSidedHigherBlock hN` equals
`twoSidedMarkovShift (twoSidedSftMarkovMatrix hN F)`. -/
theorem twoSidedHigherBlock_ofForbidden_eq_twoSidedMarkovShift
    [TopologicalSpace A] [DiscreteTopology A] {N : ℕ} (hN : 0 < N)
    {F : Set (Pattern A ℤ)} (hF : ∀ p ∈ F, p.support ⊆ Finset.Icc 0 (N : ℤ)) :
    (Subshift.ofForbidden F).twoSidedHigherBlock hN =
      twoSidedMarkovShift (twoSidedSftMarkovMatrix hN F) := by
  ext w
  rw [Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj, mem_twoSidedMarkovShift_iff]
  refine ⟨fun ⟨hw, hx⟩ n ↦ twoSidedSftMarkovMatrix_apply_eq_one_iff.mpr
      ⟨fun j hj ↦ hw n j hj, fun p hp hoc ↦ ?_⟩, fun hm ↦ ?_⟩
  · have hw_eq := twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hN hw
    refine Subshift.mem_ofForbidden_iff.mp hx p hp n (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
    obtain ⟨hh0, hhN⟩ := Finset.mem_Icc.mp (hF p hp hh)
    have hval := twoSidedCombineHigherBlocks_twoSidedHigherBlockMap hN
      (twoSidedHigherBlockProj hN w) n hh0 hhN
    rw [hw_eq] at hval
    have hoc_h := Pattern.occursInAt_iff.mp hoc h hh
    rw [zero_add] at hoc_h; exact hval.symm.trans hoc_h
  · have hw : w ∈ twoSidedHigherBlockOverlapSet N := fun n j hj ↦
      (twoSidedSftMarkovMatrix_apply_eq_one_iff.mp (hm n)).1 j hj
    refine ⟨hw, Subshift.mem_ofForbidden_iff.mpr fun p hp n hoc ↦ ?_⟩
    have hw_eq := twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hN hw
    refine (twoSidedSftMarkovMatrix_apply_eq_one_iff.mp (hm n)).2 p hp
      (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
    obtain ⟨hh0, hhN⟩ := Finset.mem_Icc.mp (hF p hp hh)
    have hval := twoSidedCombineHigherBlocks_twoSidedHigherBlockMap hN
      (twoSidedHigherBlockProj hN w) n hh0 hhN
    rw [hw_eq] at hval; rw [zero_add, hval]; exact Pattern.occursInAt_iff.mp hoc h hh

/-- Every two-sided SFT `X : Subshift A ℤ` is topologically conjugate via a shift-equivariant
homeomorphism to `twoSidedMarkovShift M` for some `N > 0` and `{0, 1}`-matrix `M`. -/
theorem Subshift.IsOfFiniteType.exists_twoSidedMarkovShift_conjugacy
    [TopologicalSpace A] [DiscreteTopology A] {X : Subshift A ℤ} (hX : X.IsOfFiniteType) :
    ∃ N > 0, ∃ M : Matrix (Fin N → A) (Fin N → A) ℕ,
      M.IsZeroOne ∧ ∃ e : X ≃ₜ twoSidedMarkovShift M,
        ∀ (k : ℤ) (x : X),
          e (X.restrictShift k x) = (twoSidedMarkovShift M).restrictShift k (e x) := by
  obtain ⟨W, F, hFW, hXF⟩ := hX.exists_hasWindow
  let K : ℕ := W.sup Int.natAbs + 1
  have hW_sub : ∀ p ∈ F, ∀ h ∈ p.support, -(K : ℤ) ≤ h ∧ h ≤ (K : ℤ) :=
    fun p hp h hh ↦ by
      have habs : h.natAbs ≤ W.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) (hFW p hp hh)
      omega
  let shiftPat : Pattern A ℤ → Pattern A ℤ := fun p ↦
    { config := fun z ↦ p.config (z - (K : ℤ))
      support := p.support.map ⟨fun z ↦ z + (K : ℤ), add_left_injective (K : ℤ)⟩
      condition := fun z hz ↦ p.condition (z - (K : ℤ)) fun hmem ↦ hz <|
        Finset.mem_map.mpr ⟨z - (K : ℤ), hmem, by dsimp; omega⟩ }
  let F' : Set (Pattern A ℤ) := shiftPat '' F
  have hF'_supp : ∀ q ∈ F', q.support ⊆ Finset.Icc 0 ((2 * K : ℕ) : ℤ) := by
    rintro _ ⟨p, hp, rfl⟩ z hz
    rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
    obtain ⟨hlo, hhi⟩ := hW_sub p hp h hh
    refine Finset.mem_Icc.mpr ?_
    dsimp only [Function.Embedding.coeFn_mk]; exact ⟨by omega, by omega⟩
  have hforb_eq : Subshift.ofForbidden F = Subshift.ofForbidden F' := by
    ext x
    simp only [Subshift.mem_ofForbidden_iff, F', mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun hx p hp n hoc ↦ hx p hp (n + (K : ℤ)) ?_,
      fun hx p hp n hoc ↦ hx p hp (n - (K : ℤ)) ?_⟩
    · rw [Pattern.occursInAt_iff] at hoc ⊢; intro h hh
      have := hoc (h + (K : ℤ)) (Finset.mem_map.mpr ⟨h, hh, rfl⟩)
      simpa [shiftPat, show n + (h + (K : ℤ)) = n + (K : ℤ) + h by omega] using this
    · rw [Pattern.occursInAt_iff] at hoc ⊢; intro z hz
      rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
      simpa [shiftPat, show n - (K : ℤ) + (h + (K : ℤ)) = n + h by omega] using hoc h hh
  let N : ℕ := 2 * K
  have hN : 0 < N := by omega
  rw [hXF, hforb_eq]
  have heq := twoSidedHigherBlock_ofForbidden_eq_twoSidedMarkovShift hN hF'_supp
  refine ⟨N, hN, twoSidedSftMarkovMatrix hN F', isZeroOne_twoSidedSftMarkovMatrix hN F',
    ((Subshift.ofForbidden F').twoSidedHigherBlockHomeomorph hN).trans
      (Homeomorph.setCongr (congrArg SetLike.coe heq)), fun k x ↦ ?_⟩
  ext n i
  exact congrArg (fun z : (Subshift.ofForbidden F').twoSidedHigherBlock hN ↦ z.val n i)
    ((Subshift.ofForbidden F').twoSidedHigherBlockHomeomorph_restrictShift hN k x)

end SFTReduction

end SymbolicDynamics.FullShift
