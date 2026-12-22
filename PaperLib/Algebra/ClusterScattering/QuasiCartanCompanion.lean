module

public import PaperLib.Algebra.ClusterScattering.CartanWeyl
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class

/-!
# Directed Exchange Diagrams, Quasi-Cartan Companions, and Seven's Obstruction

This module develops the diagrammatic and cycle-parity theory of Barot–Geiss–Zelevinsky and Seven
for skew-symmetrizable cluster exchange matrices, building on `cartanCounterpart` from
`PaperLib.Algebra.ClusterScattering.CartanWeyl`:

1. **Directed exchange diagrams, acyclicity, sources, and sinks**: defines directed arrows
   (`HasDiagramArrow`), diagram acyclicity (`IsAcyclicDiagram`), diagram sources (`IsDiagramSource`)
   and sinks (`IsDiagramSink`), explicit formulas for source and sink matrix mutations
   (`matrixMutation_of_isDiagramSource`, `matrixMutation_of_isDiagramSink`), invariance of the
   Cartan counterpart under source and sink mutations
   (`cartanCounterpart_matrixMutation_of_isDiagramSource`,
   `cartanCounterpart_matrixMutation_of_isDiagramSink`), and preservation of diagram acyclicity
   (`isAcyclicDiagram_matrixMutation_of_isDiagramSource`,
   `isAcyclicDiagram_matrixMutation_of_isDiagramSink`).
2. **Quasi-Cartan companions and Seven's chordless-cycle parity admissibility**: formalizes
   quasi-Cartan companions (`IsQuasiCartanCompanion`), vertex and sign-tuple flips
   (`companionSignFlip`, `companionSignFlipSeq`, `companionTupleSignFlip`), chordless cycles
   (`IsChordlessCycle`, `IsOrientedChordlessCycle`, `IsNonOrientedChordlessCycle`), positive edge
   counts (`companionCyclePosCount`), Seven's admissibility (`IsAdmissibleQuasiCartanCompanion`),
   sign-flip invariance, sharp Cartan-counterpart admissibility
   (`isAdmissibleQuasiCartanCompanion_cartanCounterpart_iff`), acyclicity and rank-$\le 2$
   sufficiency (`isAdmissibleQuasiCartanCompanion_cartanCounterpart`,
   `isAdmissibleQuasiCartanCompanion_of_card_le_two`), cyclic $A_3$ companions
   (`cyclicA3ExchangeMatrix`, `cyclicA3Companion`), and Seven's rank-$4$ tournament obstruction
   (`sevenTournamentMatrix`, `not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix`).

## Main declarations

- `TauCeti.HasDiagramArrow`, `TauCeti.IsAcyclicDiagram`, `TauCeti.IsDiagramSource`,
  `TauCeti.IsDiagramSink`, `TauCeti.matrixMutation_of_isDiagramSource`,
  `TauCeti.matrixMutation_of_isDiagramSink`,
  `TauCeti.isAcyclicDiagram_matrixMutation_of_isDiagramSource`,
  `TauCeti.isAcyclicDiagram_matrixMutation_of_isDiagramSink`,
  `TauCeti.cartanCounterpart_matrixMutation_of_isDiagramSource`,
  `TauCeti.cartanCounterpart_matrixMutation_of_isDiagramSink`: directed exchange diagrams and
  source/sink mutations.
- `TauCeti.IsQuasiCartanCompanion`, `TauCeti.companionSignFlip`, `TauCeti.companionSignFlipSeq`,
  `TauCeti.companionTupleSignFlip`, `TauCeti.companionTupleSignFlip_companionTupleSignFlip`,
  `TauCeti.IsQuasiCartanCompanion.companionTupleSignFlip`, `TauCeti.IsChordlessCycle`,
  `TauCeti.IsOrientedChordlessCycle`, `TauCeti.IsNonOrientedChordlessCycle`,
  `TauCeti.companionCyclePosCount`, `TauCeti.IsAdmissibleQuasiCartanCompanion`,
  `TauCeti.even_companionCyclePosCount_companionTupleSignFlip_iff`,
  `TauCeti.IsAdmissibleQuasiCartanCompanion.companionTupleSignFlip`: quasi-Cartan companions,
  vertex and sign-tuple flips, and Seven's chordless-cycle parity admissibility.
- `TauCeti.isAdmissibleQuasiCartanCompanion_cartanCounterpart_iff`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_cartanCounterpart`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_of_card_le_two`: Cartan-counterpart, acyclic, and
  rank-$\le 2$ admissibility.
- `TauCeti.cyclicA3ExchangeMatrix`, `TauCeti.cyclicA3Companion`,
  `TauCeti.isSkewSymmetrizer_cyclicA3ExchangeMatrix`,
  `TauCeti.not_isAcyclicDiagram_cyclicA3ExchangeMatrix`,
  `TauCeti.not_isAdmissibleQuasiCartanCompanion_cartanCounterpart_cyclicA3`,
  `TauCeti.isSymm_cyclicA3Companion`, `TauCeti.isAdmissibleQuasiCartanCompanion_cyclicA3Companion`,
  `TauCeti.exists_nontrivial_nonAcyclic_admissible_and_inadmissible_companion`,
  `TauCeti.sevenTournamentMatrix`, `TauCeti.isSkewSymmetrizer_sevenTournamentMatrix`,
  `TauCeti.not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix`: cyclic $A_3$ admissible
  companion and Seven's rank-$4$ tournament obstruction.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Directed Diagrams, Acyclicity, Sources, Sinks, and Source/Sink Mutations -/

section Diagrams

/-- The directed diagram $\Gamma(B)$ of a square integer matrix $B$ has a **directed arrow**
$i \to j$ when $0 < B_{i,j}$. -/
def HasDiagramArrow {I : Type*} (B : Matrix I I ℤ) (i j : I) : Prop :=
  0 < B i j

theorem hasDiagramArrow_def {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    HasDiagramArrow B i j = (0 < B i j) := rfl

@[simp, grind =]
theorem hasDiagramArrow_iff {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    HasDiagramArrow B i j ↔ 0 < B i j := Iff.rfl

/-- Transposing $B$ reverses directed arrows in $\Gamma(B)$. -/
theorem hasDiagramArrow_transpose_iff {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    HasDiagramArrow Bᵀ i j ↔ HasDiagramArrow B j i := Iff.rfl

/-- Decidability of `HasDiagramArrow` on integer matrices. -/
instance instDecidableHasDiagramArrow {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    Decidable (HasDiagramArrow B i j) :=
  inferInstanceAs (Decidable (0 < B i j))

/-- A square integer matrix $B$ has an **acyclic diagram** if $\Gamma(B)$ admits no nonempty
directed cycle from any vertex to itself. -/
def IsAcyclicDiagram {I : Type*} (B : Matrix I I ℤ) : Prop :=
  ∀ i : I, ¬ Relation.TransGen (HasDiagramArrow B) i i

theorem isAcyclicDiagram_def {I : Type*} (B : Matrix I I ℤ) :
    IsAcyclicDiagram B = ∀ i : I, ¬ Relation.TransGen (HasDiagramArrow B) i i := rfl

/-- Equivalence unfolding `IsAcyclicDiagram B` into the absence of nonempty directed cycles in
$\Gamma(B)$. -/
@[grind =]
theorem isAcyclicDiagram_iff {I : Type*} (B : Matrix I I ℤ) :
    IsAcyclicDiagram B ↔ ∀ i : I, ¬ Relation.TransGen (HasDiagramArrow B) i i := Iff.rfl

private theorem transGen_transpose_iff {I : Type*} (B : Matrix I I ℤ) (i j : I) :
    Relation.TransGen (HasDiagramArrow Bᵀ) i j ↔ Relation.TransGen (HasDiagramArrow B) j i := by
  constructor <;> intro h
  · induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.head (r := HasDiagramArrow B) hbc ih
  · induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.head (r := HasDiagramArrow Bᵀ) hbc ih

/-- Transposing $B$ reverses all directed arrows and therefore preserves diagram acyclicity. -/
@[simp]
theorem isAcyclicDiagram_transpose {I : Type*} (B : Matrix I I ℤ) :
    IsAcyclicDiagram Bᵀ ↔ IsAcyclicDiagram B :=
  forall_congr' fun i ↦ not_congr (transGen_transpose_iff B i i)

/-- A vertex $k \in I$ is a **source** of $\Gamma(B)$ if column $k$ is nonpositive and row $k$ is
nonnegative (so all incident arrows at $k$ are outgoing and $B_{k,k} = 0$). -/
def IsDiagramSource {I : Type*} (B : Matrix I I ℤ) (k : I) : Prop :=
  (∀ i : I, B i k ≤ 0) ∧ (∀ j : I, 0 ≤ B k j)

theorem isDiagramSource_def {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSource B k = ((∀ i : I, B i k ≤ 0) ∧ (∀ j : I, 0 ≤ B k j)) := rfl

/-- Equivalence unfolding `IsDiagramSource B k` into nonpositive column $k$ and nonnegative
row $k$. -/
@[grind =]
theorem isDiagramSource_iff {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSource B k ↔ (∀ i : I, B i k ≤ 0) ∧ (∀ j : I, 0 ≤ B k j) := Iff.rfl

/-- A vertex $k \in I$ is a **sink** of $\Gamma(B)$ if column $k$ is nonnegative and row $k$ is
nonpositive (so all incident arrows at $k$ are incoming and $B_{k,k} = 0$). -/
def IsDiagramSink {I : Type*} (B : Matrix I I ℤ) (k : I) : Prop :=
  (∀ i : I, 0 ≤ B i k) ∧ (∀ j : I, B k j ≤ 0)

theorem isDiagramSink_def {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSink B k = ((∀ i : I, 0 ≤ B i k) ∧ (∀ j : I, B k j ≤ 0)) := rfl

/-- Equivalence unfolding `IsDiagramSink B k` into nonnegative column $k$ and nonpositive
row $k$. -/
@[grind =]
theorem isDiagramSink_iff {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSink B k ↔ (∀ i : I, 0 ≤ B i k) ∧ (∀ j : I, B k j ≤ 0) := Iff.rfl

@[simp]
theorem isDiagramSource_transpose_iff {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSource Bᵀ k ↔ IsDiagramSink B k := and_comm

@[simp]
theorem isDiagramSink_transpose_iff {I : Type*} (B : Matrix I I ℤ) (k : I) :
    IsDiagramSink Bᵀ k ↔ IsDiagramSource B k := and_comm

/-- For a skew-symmetrizable matrix $B$, $k$ is a diagram source if and only if it has no incoming
arrows $i \to k$. -/
theorem _root_.Matrix.IsSkewSymmetrizer.isDiagramSource_iff {I : Type*} {B : Matrix I I ℤ}
    {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (k : I) :
    IsDiagramSource B k ↔ ∀ i : I, ¬ HasDiagramArrow B i k := by
  simp only [IsDiagramSource, hasDiagramArrow_iff, not_lt]
  refine ⟨fun h i ↦ h.1 i, fun h ↦ ⟨h, fun j ↦ ?_⟩⟩
  by_contra hneg
  push Not at hneg
  exact (h j).not_gt (hB.apply_pos_iff.mpr hneg)

/-- For a skew-symmetrizable matrix $B$, $k$ is a diagram sink if and only if it has no outgoing
arrows $k \to j$. -/
theorem _root_.Matrix.IsSkewSymmetrizer.isDiagramSink_iff {I : Type*} {B : Matrix I I ℤ}
    {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (k : I) :
    IsDiagramSink B k ↔ ∀ j : I, ¬ HasDiagramArrow B k j := by
  simp only [IsDiagramSink, hasDiagramArrow_iff, not_lt]
  refine ⟨fun h j ↦ h.2 j, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  by_contra hneg
  push Not at hneg
  exact (h i).not_gt (hB.apply_pos_iff.mpr hneg)

/-- Mutating a square integer matrix in direction $k$ commutes with matrix transposition. -/
theorem matrixMutation_refl_transpose {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    matrixMutation (Function.Embedding.refl I) Bᵀ k =
      (matrixMutation (Function.Embedding.refl I) B k)ᵀ := by
  ext i j
  simp only [matrixMutation_apply, Function.Embedding.refl_apply, transpose_apply]
  have hcond : (i = k ∨ j = k) ↔ (j = k ∨ i = k) := or_comm
  by_cases h : i = k ∨ j = k
  · simp only [h, hcond.mp h, ite_true]
  · simp only [h, mt hcond.mpr h, ite_false]; ring

/-- Mutating a square matrix $B$ at a source $k$ negates row $k$ and column $k$ and fixes all other
entries. -/
theorem matrixMutation_of_isDiagramSource {I : Type*} [DecidableEq I] {B : Matrix I I ℤ} {k : I}
    (hk : IsDiagramSource B k) (i j : I) :
    matrixMutation (Function.Embedding.refl I) B k i j =
      if i = k ∨ j = k then -B i j else B i j := by
  simp only [matrixMutation_apply, Function.Embedding.refl_apply]
  split_ifs with h
  · rfl
  · rw [posPart_eq_zero.mpr (hk.1 i), negPart_eq_zero.mpr (hk.2 j)]; ring

/-- Mutating a square matrix $B$ at a sink $k$ negates row $k$ and column $k$ and fixes all other
entries. -/
theorem matrixMutation_of_isDiagramSink {I : Type*} [DecidableEq I] {B : Matrix I I ℤ} {k : I}
    (hk : IsDiagramSink B k) (i j : I) :
    matrixMutation (Function.Embedding.refl I) B k i j =
      if i = k ∨ j = k then -B i j else B i j := by
  have hsrc : IsDiagramSource Bᵀ k := (isDiagramSource_transpose_iff B k).mpr hk
  have h := matrixMutation_of_isDiagramSource hsrc j i
  rw [matrixMutation_refl_transpose, transpose_apply] at h
  simpa only [transpose_apply, or_comm] using h

/-- Mutating at a diagram source turns that vertex into a diagram sink. -/
theorem isDiagramSink_matrixMutation_of_isDiagramSource {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSource B k) :
    IsDiagramSink (matrixMutation (Function.Embedding.refl I) B k) k := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [matrixMutation_apply_col]; exact neg_nonneg.mpr (hk.1 i)
  · rw [matrixMutation_refl_apply_row]; exact neg_nonpos.mpr (hk.2 j)

/-- Mutating at a diagram sink turns that vertex into a diagram source. -/
theorem isDiagramSource_matrixMutation_of_isDiagramSink {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSink B k) :
    IsDiagramSource (matrixMutation (Function.Embedding.refl I) B k) k := by
  rw [← isDiagramSink_transpose_iff, ← matrixMutation_refl_transpose]
  exact isDiagramSink_matrixMutation_of_isDiagramSource
    ((isDiagramSource_transpose_iff B k).mpr hk)

/-- Mutating $B$ at a diagram source preserves its Cartan counterpart $A(B)$. -/
theorem cartanCounterpart_matrixMutation_of_isDiagramSource {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSource B k) :
    cartanCounterpart (matrixMutation (Function.Embedding.refl I) B k) = cartanCounterpart B := by
  ext i j
  simp only [cartanCounterpart_apply, matrixMutation_of_isDiagramSource hk]
  split_ifs <;> simp

/-- Mutating $B$ at a diagram sink preserves its Cartan counterpart $A(B)$. -/
theorem cartanCounterpart_matrixMutation_of_isDiagramSink {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSink B k) :
    cartanCounterpart (matrixMutation (Function.Embedding.refl I) B k) = cartanCounterpart B := by
  ext i j
  simp only [cartanCounterpart_apply, matrixMutation_of_isDiagramSink hk]
  split_ifs <;> simp

private theorem transGen_of_source_mutation {I : Type*} [DecidableEq I] {B : Matrix I I ℤ} {k : I}
    (hk : IsDiagramSource B k) {u v : I}
    (hp : Relation.TransGen (HasDiagramArrow (matrixMutation (Function.Embedding.refl I) B k))
      u v) : u ≠ k ∧ (v ≠ k → Relation.TransGen (HasDiagramArrow B) u v) := by
  have hstep {x y : I}
      (hxy : HasDiagramArrow (matrixMutation (Function.Embedding.refl I) B k) x y) :
      x ≠ k ∧ (y ≠ k → HasDiagramArrow B x y) := by
    have hxk : x ≠ k := fun h ↦ by
      subst h; have : 0 < -B x y := by simpa [HasDiagramArrow] using hxy
      have := hk.2 y; omega
    refine ⟨hxk, fun hyk ↦ ?_⟩
    have heq := matrixMutation_of_isDiagramSource hk x y
    simp only [hxk, hyk, or_self, ite_false] at heq; rwa [HasDiagramArrow, ← heq]
  induction hp with
  | single h_uw => exact ⟨(hstep h_uw).1, fun hwk ↦ .single ((hstep h_uw).2 hwk)⟩
  | tail _ h_xy ih => exact ⟨ih.1, fun hyk ↦ (ih.2 (hstep h_xy).1).tail ((hstep h_xy).2 hyk)⟩

/-- Mutating an acyclic matrix at a diagram source preserves diagram acyclicity. -/
theorem isAcyclicDiagram_matrixMutation_of_isDiagramSource {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSource B k) (hacyc : IsAcyclicDiagram B) :
    IsAcyclicDiagram (matrixMutation (Function.Embedding.refl I) B k) := by
  intro i hp
  obtain ⟨hik, hpath⟩ := transGen_of_source_mutation hk hp
  exact hacyc i (hpath hik)

/-- Mutating an acyclic matrix at a diagram sink preserves diagram acyclicity. -/
theorem isAcyclicDiagram_matrixMutation_of_isDiagramSink {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {k : I} (hk : IsDiagramSink B k) (hacyc : IsAcyclicDiagram B) :
    IsAcyclicDiagram (matrixMutation (Function.Embedding.refl I) B k) := by
  rw [← isAcyclicDiagram_transpose, ← matrixMutation_refl_transpose]
  exact isAcyclicDiagram_matrixMutation_of_isDiagramSource
    ((isDiagramSource_transpose_iff B k).mpr hk) ((isAcyclicDiagram_transpose B).mpr hacyc)

end Diagrams

/-! ### 2. Quasi-Cartan Companions, Chordless Cycles, and Seven's Counterexample -/

section QuasiCartanCompanions

/-- A matrix $A$ is a **quasi-Cartan companion** of a skew-symmetrizable matrix $B$ (with respect
to skew-symmetrizer $d$) if $d$ skew-symmetrizes $B$ and symmetrizes $A$, $A$ has diagonal $2$, and
$|A_{i,j}| = |B_{i,j}|$ for all $i \ne j$. -/
@[mk_iff]
structure IsQuasiCartanCompanion {I : Type*} (B A : Matrix I I ℤ) (d : I → ℤ) : Prop where
  /-- The weight family $d$ skew-symmetrizes $B$. -/
  isSkewSymmetrizer : B.IsSkewSymmetrizer d
  /-- The weight family $d$ symmetrizes $A$. -/
  symmetrizes : ∀ i j, d i * A i j = d j * A j i
  /-- Diagonal entries of $A$ equal $2$. -/
  diag : ∀ i, A i i = 2
  /-- Off-diagonal entries of $A$ have the same absolute values as those of $B$. -/
  abs_offDiag : ∀ i j, i ≠ j → |A i j| = |B i j|

/-- In a quasi-Cartan companion $A$, transposed entries always have the same strict positivity. -/
theorem IsQuasiCartanCompanion.apply_pos_iff {I : Type*} {B A : Matrix I I ℤ} {d : I → ℤ}
    (h : IsQuasiCartanCompanion B A d) {i j : I} :
    0 < A i j ↔ 0 < A j i := by
  rw [← mul_pos_iff_of_pos_left (h.isSkewSymmetrizer.pos i), h.symmetrizes i j,
    mul_pos_iff_of_pos_left (h.isSkewSymmetrizer.pos j)]

/-- For any skew-symmetrizable matrix $(B, d)$, the Cartan counterpart `cartanCounterpart B` is a
quasi-Cartan companion of $B$. -/
theorem isQuasiCartanCompanion_cartanCounterpart {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) :
    IsQuasiCartanCompanion B (cartanCounterpart B) d where
  isSkewSymmetrizer := hB
  symmetrizes := hB.symmetrizes_cartanCounterpart
  diag := cartanCounterpart_apply_self B
  abs_offDiag i j hij := by rw [cartanCounterpart_apply_of_ne B hij, abs_neg, abs_abs]

/-- **Sign flip** of a quasi-Cartan matrix $A$ at vertex $k$: negates off-diagonal entries in row
$k$ and column $k$ while keeping the diagonal entry $A_{k,k}$ unchanged. -/
def companionSignFlip {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (k : I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = j then A i j else if i = k ∨ j = k then -A i j else A i j

theorem companionSignFlip_def {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (k : I) :
    companionSignFlip A k =
      Matrix.of fun i j ↦ if i = j then A i j else if i = k ∨ j = k then -A i j else A i j := rfl

@[simp, grind =]
theorem companionSignFlip_apply {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (k i j : I) :
    companionSignFlip A k i j =
      if i = j then A i j else if i = k ∨ j = k then -A i j else A i j := rfl

@[simp]
theorem companionSignFlip_companionSignFlip {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)
    (k : I) : companionSignFlip (companionSignFlip A k) k = A := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp
  simp only [companionSignFlip_apply, hij, ite_false]
  split_ifs <;> simp

/-- Iterated sequence of companion sign flips along a list of vertices `ks`. -/
def companionSignFlipSeq {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (ks : List I) :
    Matrix I I ℤ :=
  ks.foldl companionSignFlip A

theorem companionSignFlipSeq_def {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (ks : List I) :
    companionSignFlipSeq A ks = ks.foldl companionSignFlip A := rfl

@[simp]
theorem companionSignFlipSeq_nil {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) :
    companionSignFlipSeq A [] = A := rfl

@[simp]
theorem companionSignFlipSeq_cons {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (k : I)
    (ks : List I) :
    companionSignFlipSeq A (k :: ks) = companionSignFlipSeq (companionSignFlip A k) ks := rfl

/-- Quasi-Cartan companionship is preserved by sign flip at any vertex $k$. -/
theorem IsQuasiCartanCompanion.companionSignFlip {I : Type*} [DecidableEq I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsQuasiCartanCompanion B A d) (k : I) :
    IsQuasiCartanCompanion B (TauCeti.companionSignFlip A k) d where
  isSkewSymmetrizer := h.isSkewSymmetrizer
  symmetrizes i j := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    simp only [companionSignFlip_apply, hij, hij.symm, ite_false]
    have hcond : (i = k ∨ j = k) ↔ (j = k ∨ i = k) := or_comm
    by_cases hc : i = k ∨ j = k
    · simp only [hc, hcond.mp hc, ite_true]
      linear_combination -h.symmetrizes i j
    · simp only [hc, mt hcond.mpr hc, ite_false]
      exact h.symmetrizes i j
  diag i := by simp [h.diag i]
  abs_offDiag i j hij := by
    simp only [companionSignFlip_apply, hij, ite_false]
    split_ifs <;> simp [h.abs_offDiag i j hij]

/-- Quasi-Cartan companionship is preserved by any sequence of vertex sign flips. -/
theorem IsQuasiCartanCompanion.companionSignFlipSeq {I : Type*} [DecidableEq I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsQuasiCartanCompanion B A d) (ks : List I) :
    IsQuasiCartanCompanion B (TauCeti.companionSignFlipSeq A ks) d := by
  induction ks generalizing A with
  | nil => exact h
  | cons k ks ih => exact ih (h.companionSignFlip k)

/-- **Simultaneous row-and-column tuple sign flip** $D_\sigma A D_\sigma$ of a square integer matrix
$A$ by $\sigma : I \to \mathbb{Z}$, with entries $\sigma_i \sigma_j A_{i,j}$. -/
def companionTupleSignFlip {I : Type*} (σ : I → ℤ) (A : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ σ i * σ j * A i j

theorem companionTupleSignFlip_def {I : Type*} (σ : I → ℤ) (A : Matrix I I ℤ) :
    companionTupleSignFlip σ A = Matrix.of fun i j ↦ σ i * σ j * A i j := rfl

@[simp, grind =]
theorem companionTupleSignFlip_apply {I : Type*} (σ : I → ℤ) (A : Matrix I I ℤ) (i j : I) :
    companionTupleSignFlip σ A i j = σ i * σ j * A i j := rfl

/-- Simultaneous row-and-column sign flip by $\sigma \in \{+1, -1\}^I$ is an involution on
$M_I(\mathbb{Z})$. -/
theorem companionTupleSignFlip_companionTupleSignFlip {I : Type*} {σ : I → ℤ}
    (hσ : ∀ i : I, σ i = 1 ∨ σ i = -1) (A : Matrix I I ℤ) :
    companionTupleSignFlip σ (companionTupleSignFlip σ A) = A := by
  ext i j; simp only [companionTupleSignFlip_apply]
  rcases hσ i with hi | hi <;> rcases hσ j with hj | hj <;> simp [hi, hj]

/-- Quasi-Cartan companionship is preserved by simultaneous row-and-column sign flip
$D_\sigma A D_\sigma$ for any sign tuple $\sigma \in \{+1, -1\}^I$. -/
theorem IsQuasiCartanCompanion.companionTupleSignFlip {I : Type*} {B A : Matrix I I ℤ}
    {d σ : I → ℤ} (h : IsQuasiCartanCompanion B A d) (hσ : ∀ i : I, σ i = 1 ∨ σ i = -1) :
    IsQuasiCartanCompanion B (TauCeti.companionTupleSignFlip σ A) d where
  isSkewSymmetrizer := h.isSkewSymmetrizer
  symmetrizes i j := by
    simp only [companionTupleSignFlip_apply]; linear_combination σ i * σ j * h.symmetrizes i j
  diag i := by rcases hσ i with hi | hi <;> simp [hi, h.diag i]
  abs_offDiag i j hij := by
    rcases hσ i with hi | hi <;> rcases hσ j with hj | hj <;> simp [hi, hj, h.abs_offDiag i j hij]

/-- A vertex list $c$ of length at least $3$ with no repeated vertices is a **chordless cycle** in
the diagram of $B$ if two distinct vertices of $c$ are joined by a nonzero entry of $B$ exactly
when they appear consecutively around $c$. -/
def IsChordlessCycle {I : Type*} (B : Matrix I I ℤ) (c : List I) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧
    ∀ u ∈ c, ∀ v ∈ c, u ≠ v →
      (B u v ≠ 0 ↔ (u, v) ∈ c.zip (c.rotate 1) ∨ (v, u) ∈ c.zip (c.rotate 1))

theorem isChordlessCycle_def {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsChordlessCycle B c = (3 ≤ c.length ∧ c.Nodup ∧
      ∀ u ∈ c, ∀ v ∈ c, u ≠ v →
        (B u v ≠ 0 ↔ (u, v) ∈ c.zip (c.rotate 1) ∨ (v, u) ∈ c.zip (c.rotate 1))) := rfl

/-- Equivalence unfolding `IsChordlessCycle B c`. -/
@[grind =]
theorem isChordlessCycle_iff {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsChordlessCycle B c ↔ 3 ≤ c.length ∧ c.Nodup ∧
      ∀ u ∈ c, ∀ v ∈ c, u ≠ v →
        (B u v ≠ 0 ↔ (u, v) ∈ c.zip (c.rotate 1) ∨ (v, u) ∈ c.zip (c.rotate 1)) := Iff.rfl

/-- A chordless cycle $c$ of $B$ is **oriented** if either all consecutive cyclic steps are forward
arrows in $\Gamma(B)$ or all consecutive cyclic steps are backward arrows in $\Gamma(B)$. -/
def IsOrientedChordlessCycle {I : Type*} (B : Matrix I I ℤ) (c : List I) : Prop :=
  IsChordlessCycle B c ∧
    ((∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.1 p.2) ∨
      (∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.2 p.1))

theorem isOrientedChordlessCycle_def {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsOrientedChordlessCycle B c = (IsChordlessCycle B c ∧
      ((∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.1 p.2) ∨
        (∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.2 p.1))) := rfl

/-- Equivalence unfolding `IsOrientedChordlessCycle B c`. -/
@[grind =]
theorem isOrientedChordlessCycle_iff {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsOrientedChordlessCycle B c ↔ IsChordlessCycle B c ∧
      ((∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.1 p.2) ∨
        (∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.2 p.1)) := Iff.rfl

/-- A chordless cycle $c$ of $B$ is **non-oriented** if it is a chordless cycle that is not
cyclically oriented in either direction. -/
def IsNonOrientedChordlessCycle {I : Type*} (B : Matrix I I ℤ) (c : List I) : Prop :=
  IsChordlessCycle B c ∧ ¬ IsOrientedChordlessCycle B c

theorem isNonOrientedChordlessCycle_def {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsNonOrientedChordlessCycle B c = (IsChordlessCycle B c ∧ ¬ IsOrientedChordlessCycle B c) := rfl

/-- Equivalence unfolding `IsNonOrientedChordlessCycle B c`. -/
@[grind =]
theorem isNonOrientedChordlessCycle_iff {I : Type*} (B : Matrix I I ℤ) (c : List I) :
    IsNonOrientedChordlessCycle B c ↔ IsChordlessCycle B c ∧ ¬ IsOrientedChordlessCycle B c :=
  Iff.rfl

/-- Decidability of `IsChordlessCycle` when the index type has decidable equality. -/
instance instDecidableIsChordlessCycle {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (c : List I) : Decidable (IsChordlessCycle B c) :=
  let l := c.zip (c.rotate 1)
  let _ : DecidablePred (fun u : I ↦ ∀ v ∈ c, u ≠ v → (B u v ≠ 0 ↔ (u, v) ∈ l ∨ (v, u) ∈ l)) :=
    fun u ↦
      let _ : DecidablePred (fun v : I ↦ u ≠ v → (B u v ≠ 0 ↔ (u, v) ∈ l ∨ (v, u) ∈ l)) :=
        fun _ ↦ inferInstance
      inferInstance
  inferInstanceAs (Decidable (3 ≤ c.length ∧ c.Nodup ∧
    ∀ u ∈ c, ∀ v ∈ c, u ≠ v → (B u v ≠ 0 ↔ (u, v) ∈ l ∨ (v, u) ∈ l)))

/-- Decidability of `IsOrientedChordlessCycle` when the index type has decidable equality. -/
instance instDecidableIsOrientedChordlessCycle {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (c : List I) : Decidable (IsOrientedChordlessCycle B c) :=
  inferInstanceAs (Decidable (IsChordlessCycle B c ∧
    ((∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.1 p.2) ∨
      (∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow B p.2 p.1))))

/-- Decidability of `IsNonOrientedChordlessCycle` when the index type has decidable equality. -/
instance instDecidableIsNonOrientedChordlessCycle {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    (c : List I) : Decidable (IsNonOrientedChordlessCycle B c) :=
  inferInstanceAs (Decidable (IsChordlessCycle B c ∧ ¬ IsOrientedChordlessCycle B c))

/-- The number of consecutive cyclic edges along $c$ on which $A$ has a strictly positive entry. -/
def companionCyclePosCount {I : Type*} (A : Matrix I I ℤ) (c : List I) : ℕ :=
  (c.zip (c.rotate 1)).countP fun p ↦ decide (0 < A p.1 p.2)

theorem companionCyclePosCount_def {I : Type*} (A : Matrix I I ℤ) (c : List I) :
    companionCyclePosCount A c = (c.zip (c.rotate 1)).countP fun p ↦ decide (0 < A p.1 p.2) := rfl

/-- Seven's **admissibility** predicate on a quasi-Cartan companion $A$ of $(B, d)$: the number of
positive entries of $A$ along every oriented chordless cycle of $B$ is odd, and along every
non-oriented chordless cycle of $B$ is even. -/
@[mk_iff]
structure IsAdmissibleQuasiCartanCompanion {I : Type*} (B A : Matrix I I ℤ) (d : I → ℤ) : Prop where
  /-- $A$ is a quasi-Cartan companion of $(B, d)$. -/
  isQuasiCartanCompanion : IsQuasiCartanCompanion B A d
  /-- Every oriented chordless cycle has an odd number of positive companion entries. -/
  odd_of_isOrientedChordlessCycle :
    ∀ {c : List I}, IsOrientedChordlessCycle B c → Odd (companionCyclePosCount A c)
  /-- Every non-oriented chordless cycle has an even number of positive companion entries. -/
  even_of_isNonOrientedChordlessCycle :
    ∀ {c : List I}, IsNonOrientedChordlessCycle B c → Even (companionCyclePosCount A c)

private theorem mem_zip_rotate_one_ne {I : Type*} {c : List I} (hlen : 2 ≤ c.length)
    (hnodup : c.Nodup) {u v : I} (hp : (u, v) ∈ c.zip (c.rotate 1)) : u ≠ v := by
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hp
  have hidx1 : idx < c.length := by
    simpa only [List.length_zip, List.length_rotate, min_self] using hidx
  rw [List.getElem_zip] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [List.getElem_rotate]
  intro hsame
  have hmod : idx = (idx + 1) % c.length :=
    (hnodup.getElem_inj_iff (hi := hidx1) (hj := Nat.mod_lt _ (by omega))).mp hsame
  rcases Nat.lt_or_ge (idx + 1) c.length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hwrap : idx + 1 = c.length := by omega
    rw [hwrap, Nat.mod_self] at hmod; omega

private theorem countP_xor_mod_two {α : Type*} (l : List α) (p q r₁ r₂ : α → Bool)
    (h : ∀ x ∈ l, q x = (p x != (r₁ x != r₂ x))) :
    (l.countP q + l.countP r₁ + l.countP r₂) % 2 = l.countP p % 2 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.countP_cons, ha]
    cases p a <;> cases r₁ a <;> cases r₂ a <;> simp <;> omega

private theorem apply_ne_zero_of_mem_zip_rotate {I : Type*} {B A : Matrix I I ℤ} {d : I → ℤ}
    (h : IsQuasiCartanCompanion B A d) {c : List I} (hc : IsChordlessCycle B c)
    {u v : I} (he : (u, v) ∈ c.zip (c.rotate 1)) : u ≠ v ∧ A u v ≠ 0 := by
  have hfst : (c.zip (c.rotate 1)).map Prod.fst = c := List.map_fst_zip (by simp)
  have hsnd : (c.zip (c.rotate 1)).map Prod.snd = c.rotate 1 := List.map_snd_zip (by simp)
  have huv : u ≠ v := mem_zip_rotate_one_ne (by have := hc.1; omega) hc.2.1 he
  have hu_mem : u ∈ c := hfst ▸ List.mem_map_of_mem (f := Prod.fst) he
  have hv_mem : v ∈ c := List.mem_rotate.mp (hsnd ▸ List.mem_map_of_mem (f := Prod.snd) he)
  have hBne : B u v ≠ 0 := (hc.2.2 u hu_mem v hv_mem huv).mpr (Or.inl he)
  refine ⟨huv, fun h0 ↦ hBne (abs_eq_zero.mp ?_)⟩
  have habs := h.abs_offDiag u v huv; rw [h0, abs_zero] at habs; exact habs.symm

private theorem decide_lt_zero_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    decide (x < 0) = !decide (0 < x) := by
  rcases lt_trichotomy x 0 with hlt | h0 | hgt <;> simp_all [le_of_lt]

private theorem even_companionCyclePosCount_of_edge_xor {I : Type*} {A A' : Matrix I I ℤ}
    {c : List I} (r : I → Bool)
    (hxor : ∀ e ∈ c.zip (c.rotate 1),
      decide (0 < A' e.1 e.2) = (decide (0 < A e.1 e.2) != (r e.1 != r e.2))) :
    Even (companionCyclePosCount A' c) ↔ Even (companionCyclePosCount A c) := by
  rw [companionCyclePosCount_def, companionCyclePosCount_def, Nat.even_iff, Nat.even_iff]
  set l := c.zip (c.rotate 1)
  have hmod := countP_xor_mod_two l (fun e ↦ decide (0 < A e.1 e.2))
    (fun e ↦ decide (0 < A' e.1 e.2)) (fun e ↦ r e.1) (fun e ↦ r e.2) hxor
  have heq_cnt : l.countP (fun e ↦ r e.1) = l.countP (fun e ↦ r e.2) := by
    change l.countP (r ∘ Prod.fst) = l.countP (r ∘ Prod.snd)
    rw [← List.countP_map, ← List.countP_map, List.map_fst_zip (by simp),
      List.map_snd_zip (by simp)]
    exact ((List.rotate_perm c 1).countP_eq r).symm
  rw [heq_cnt] at hmod; omega

/-- Vertex sign flips preserve the parity of `companionCyclePosCount` along every chordless
cycle. -/
theorem even_companionCyclePosCount_companionSignFlip_iff {I : Type*} [DecidableEq I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsQuasiCartanCompanion B A d)
    {c : List I} (hc : IsChordlessCycle B c) (k : I) :
    Even (companionCyclePosCount (companionSignFlip A k) c) ↔
      Even (companionCyclePosCount A c) := by
  refine even_companionCyclePosCount_of_edge_xor (fun x ↦ decide (x = k)) fun ⟨u, v⟩ he ↦ ?_
  obtain ⟨huv, hAne⟩ := apply_ne_zero_of_mem_zip_rotate h hc he
  simp only [companionSignFlip_apply, huv, ite_false]
  by_cases huk : u = k <;> by_cases hvk : v = k
  · exact absurd (huk.trans hvk.symm) huv
  · simp only [huk, hvk, true_or, ite_true, neg_pos, decide_true, decide_false, Bool.bne_false]
    exact decide_lt_zero_of_ne_zero (huk ▸ hAne)
  · simp only [huk, hvk, or_true, ite_true, neg_pos, decide_false, decide_true, Bool.false_bne]
    exact decide_lt_zero_of_ne_zero (hvk ▸ hAne)
  · simp [huk, hvk]

/-- Admissibility of a quasi-Cartan companion is preserved by sign flip at any vertex $k$. -/
theorem IsAdmissibleQuasiCartanCompanion.companionSignFlip {I : Type*} [DecidableEq I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsAdmissibleQuasiCartanCompanion B A d) (k : I) :
    IsAdmissibleQuasiCartanCompanion B (TauCeti.companionSignFlip A k) d where
  isQuasiCartanCompanion := h.isQuasiCartanCompanion.companionSignFlip k
  odd_of_isOrientedChordlessCycle hc := Nat.not_even_iff_odd.mp <|
    (even_companionCyclePosCount_companionSignFlip_iff h.isQuasiCartanCompanion hc.1 k).not.mpr <|
      Nat.not_even_iff_odd.mpr (h.odd_of_isOrientedChordlessCycle hc)
  even_of_isNonOrientedChordlessCycle hc :=
    (even_companionCyclePosCount_companionSignFlip_iff h.isQuasiCartanCompanion hc.1 k).mpr
      (h.even_of_isNonOrientedChordlessCycle hc)

/-- Admissibility of a quasi-Cartan companion is preserved by any sequence of sign flips. -/
theorem IsAdmissibleQuasiCartanCompanion.companionSignFlipSeq {I : Type*} [DecidableEq I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (h : IsAdmissibleQuasiCartanCompanion B A d) (ks : List I) :
    IsAdmissibleQuasiCartanCompanion B (TauCeti.companionSignFlipSeq A ks) d := by
  induction ks generalizing A with
  | nil => exact h
  | cons k ks ih => exact ih (h.companionSignFlip k)

/-- Simultaneous row-and-column sign flip $D_\sigma A D_\sigma$ by any sign tuple
$\sigma \in \{+1, -1\}^I$ preserves the parity of `companionCyclePosCount` along every chordless
cycle. -/
theorem even_companionCyclePosCount_companionTupleSignFlip_iff {I : Type*}
    {B A : Matrix I I ℤ} {d σ : I → ℤ} (h : IsQuasiCartanCompanion B A d)
    {c : List I} (hc : IsChordlessCycle B c) (hσ : ∀ i : I, σ i = 1 ∨ σ i = -1) :
    Even (companionCyclePosCount (companionTupleSignFlip σ A) c) ↔
      Even (companionCyclePosCount A c) := by
  refine even_companionCyclePosCount_of_edge_xor (fun x ↦ decide (σ x = -1)) fun ⟨u, v⟩ he ↦ ?_
  obtain ⟨-, hAne⟩ := apply_ne_zero_of_mem_zip_rotate h hc he
  simp only [companionTupleSignFlip_apply]
  rcases hσ u with hu | hu <;> rcases hσ v with hv | hv
  · simp [hu, hv]
  · simpa [hu, hv] using decide_lt_zero_of_ne_zero hAne
  · simpa [hu, hv] using decide_lt_zero_of_ne_zero hAne
  · simp [hu, hv]

/-- Admissibility of a quasi-Cartan companion is preserved by simultaneous row-and-column sign flip
$D_\sigma A D_\sigma$ for any sign tuple $\sigma \in \{+1, -1\}^I$. -/
theorem IsAdmissibleQuasiCartanCompanion.companionTupleSignFlip {I : Type*}
    {B A : Matrix I I ℤ} {d σ : I → ℤ} (h : IsAdmissibleQuasiCartanCompanion B A d)
    (hσ : ∀ i : I, σ i = 1 ∨ σ i = -1) :
    IsAdmissibleQuasiCartanCompanion B (TauCeti.companionTupleSignFlip σ A) d where
  isQuasiCartanCompanion := h.isQuasiCartanCompanion.companionTupleSignFlip hσ
  odd_of_isOrientedChordlessCycle hc := Nat.not_even_iff_odd.mp <|
    (even_companionCyclePosCount_companionTupleSignFlip_iff
      h.isQuasiCartanCompanion hc.1 hσ).not.mpr <|
        Nat.not_even_iff_odd.mpr (h.odd_of_isOrientedChordlessCycle hc)
  even_of_isNonOrientedChordlessCycle hc :=
    (even_companionCyclePosCount_companionTupleSignFlip_iff h.isQuasiCartanCompanion hc.1 hσ).mpr
      (h.even_of_isNonOrientedChordlessCycle hc)

private theorem transGen_self_of_forall_zip_rotate {I : Type*} {R : I → I → Prop} {c : List I}
    (hlen : 1 ≤ c.length) (hstep : ∀ p ∈ c.zip (c.rotate 1), R p.1 p.2) :
    ∃ v ∈ c, Relation.TransGen R v v := by
  have hget : ∀ idx (hidx : idx < c.length),
      R (c.get ⟨idx, hidx⟩) (c.get ⟨(idx + 1) % c.length, Nat.mod_lt _ hlen⟩) := by
    intro idx hidx
    have hlen_zip : idx < (c.zip (c.rotate 1)).length := by simp [hidx]
    have hmem : (c.zip (c.rotate 1)).get ⟨idx, hlen_zip⟩ ∈ c.zip (c.rotate 1) :=
      List.get_mem _ _
    have hr := hstep _ hmem
    simpa [List.getElem_rotate] using hr
  have hwalk : ∀ k (hk : k < c.length),
      Relation.TransGen R (c.get ⟨0, hlen⟩) (c.get ⟨(k + 1) % c.length, Nat.mod_lt _ hlen⟩) := by
    intro k hk
    induction k with
    | zero => exact Relation.TransGen.single (hget 0 hlen)
    | succ m ih =>
      have hm : m < c.length := by omega
      have hprev := ih hm
      have hmod : (m + 1) % c.length = m + 1 := Nat.mod_eq_of_lt hk
      have heq_elem : c.get ⟨(m + 1) % c.length, Nat.mod_lt _ hlen⟩ = c.get ⟨m + 1, hk⟩ := by
        congr 1; ext; exact hmod
      rw [heq_elem] at hprev
      exact hprev.tail (hget (m + 1) hk)
  have hlast := hwalk (c.length - 1) (by omega)
  have heq_last : c.get ⟨(c.length - 1 + 1) % c.length, Nat.mod_lt _ hlen⟩ = c.get ⟨0, hlen⟩ := by
    congr 1; ext; dsimp only
    rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
  rw [heq_last] at hlast
  exact ⟨c.get ⟨0, hlen⟩, List.get_mem _ _, hlast⟩

/-- Along any chordless cycle $c$, the Cartan counterpart `cartanCounterpart B` has zero positive
entries. -/
theorem companionCyclePosCount_cartanCounterpart {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    {c : List I} (hc : IsChordlessCycle B c) :
    companionCyclePosCount (cartanCounterpart B) c = 0 := by
  rw [companionCyclePosCount, List.countP_eq_zero]
  intro ⟨u, v⟩ hp
  have hlen2 : 2 ≤ c.length := by have := hc.1; omega
  have huv : u ≠ v := mem_zip_rotate_one_ne hlen2 hc.2.1 hp
  simp only [decide_eq_true_eq, not_lt]
  exact cartanCounterpart_nonpos_of_ne B huv

/-- **Sharp Cartan-counterpart admissibility criterion**: for any skew-symmetrizable pair $(B, d)$,
its Cartan counterpart `cartanCounterpart B` is an admissible quasi-Cartan companion of $(B, d)$ if
and only if $\Gamma(B)$ contains no oriented chordless cycle. -/
theorem isAdmissibleQuasiCartanCompanion_cartanCounterpart_iff {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) :
    IsAdmissibleQuasiCartanCompanion B (cartanCounterpart B) d ↔
      ∀ c : List I, ¬ IsOrientedChordlessCycle B c := by
  refine ⟨fun hadm c hor ↦ ?_, fun hno ↦ ⟨isQuasiCartanCompanion_cartanCounterpart hB,
    fun {c} hor ↦ absurd hor (hno c), fun {c} hnor ↦ ?_⟩⟩
  · have hodd := hadm.odd_of_isOrientedChordlessCycle hor
    rw [companionCyclePosCount_cartanCounterpart B hor.1] at hodd
    exact Nat.not_odd_zero hodd
  · rw [companionCyclePosCount_cartanCounterpart B hnor.1]
    exact Even.zero

/-- **Acyclic admissibility theorem**: for any skew-symmetrizable matrix $(B, d)$ whose directed
diagram is acyclic, the Barot–Geiss–Zelevinsky Cartan counterpart `cartanCounterpart B` is an
admissible quasi-Cartan companion of $B$. -/
theorem isAdmissibleQuasiCartanCompanion_cartanCounterpart {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B) :
    IsAdmissibleQuasiCartanCompanion B (cartanCounterpart B) d := by
  rw [isAdmissibleQuasiCartanCompanion_cartanCounterpart_iff hB]
  intro c hor
  have hlen : 1 ≤ c.length := by have := hor.1.1; omega
  rcases hor.2 with hfwd | hbwd
  · obtain ⟨v, -, hv⟩ := transGen_self_of_forall_zip_rotate hlen hfwd
    exact hacyc v hv
  · have hbwd' : ∀ p ∈ c.zip (c.rotate 1), HasDiagramArrow Bᵀ p.1 p.2 := hbwd
    obtain ⟨v, -, hv⟩ := transGen_self_of_forall_zip_rotate hlen hbwd'
    exact (isAcyclicDiagram_transpose B).mpr hacyc v hv

/-- When $|I| \le 2$, no chordless cycle of length $\ge 3$ can exist in $I$, so every quasi-Cartan
companion of $(B, d)$ is automatically admissible. -/
theorem isAdmissibleQuasiCartanCompanion_of_card_le_two {I : Type*} [Fintype I]
    {B A : Matrix I I ℤ} {d : I → ℤ} (hcard : Fintype.card I ≤ 2)
    (hq : IsQuasiCartanCompanion B A d) :
    IsAdmissibleQuasiCartanCompanion B A d := by
  have hnocyc : ∀ c : List I, ¬ IsChordlessCycle B c := fun c hc ↦ by
    have hlen : c.length ≤ Fintype.card I := hc.2.1.length_le_card
    have h3 : 3 ≤ c.length := hc.1
    omega
  exact ⟨hq, fun hc ↦ absurd hc.1 (hnocyc _), fun hc ↦ absurd hc.1 (hnocyc _)⟩

/-- **Seven's rank-$4$ tournament exchange matrix** on `Fin 4`, with oriented $3$-cycle
$0 \to 1 \to 2 \to 0$ and arrows $0 \to 3$, $1 \to 3$, $2 \to 3$. -/
def sevenTournamentMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ j = 3 then 1
    else -1

theorem sevenTournamentMatrix_def :
    sevenTournamentMatrix = Matrix.of fun i j : Fin 4 ↦
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ j = 3 then 1
      else -1 := rfl

@[simp, grind =]
theorem sevenTournamentMatrix_apply (i j : Fin 4) :
    sevenTournamentMatrix i j =
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ j = 3 then 1
      else -1 := rfl

/-- Seven's rank-$4$ tournament matrix is skew-symmetric, hence skew-symmetrized by the constant
weight $d = (1, 1, 1, 1)$. -/
theorem isSkewSymmetrizer_sevenTournamentMatrix :
    sevenTournamentMatrix.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_lt_one, by decide⟩

/-- Seven's rank-$4$ tournament matrix is not acyclic, since $0 \to 1 \to 2 \to 0$ is a directed
cycle. -/
theorem not_isAcyclicDiagram_sevenTournamentMatrix :
    ¬ IsAcyclicDiagram sevenTournamentMatrix := fun h ↦ by
  have h1 : HasDiagramArrow sevenTournamentMatrix 0 1 := by decide
  have h2 : HasDiagramArrow sevenTournamentMatrix 1 2 := by decide
  exact h 0 (((Relation.TransGen.single h1).tail h2).tail (by decide))

/-- **Seven's obstruction theorem**: Seven's rank-$4$ skew-symmetric tournament exchange matrix
admits no admissible quasi-Cartan companion for any weight family $d$ and integer matrix $A$. -/
theorem not_isAdmissibleQuasiCartanCompanion_sevenTournamentMatrix
    (A : Matrix (Fin 4) (Fin 4) ℤ) (d : Fin 4 → ℤ) :
    ¬ IsAdmissibleQuasiCartanCompanion sevenTournamentMatrix A d := by
  intro hadm
  have hodd3 := hadm.odd_of_isOrientedChordlessCycle (c := [0, 1, 2]) (by decide)
  have hev2 := hadm.even_of_isNonOrientedChordlessCycle (c := [0, 1, 3]) (by decide)
  have hev0 := hadm.even_of_isNonOrientedChordlessCycle (c := [1, 2, 3]) (by decide)
  have hev1 := hadm.even_of_isNonOrientedChordlessCycle (c := [2, 0, 3]) (by decide)
  have hsym (i j : Fin 4) :
      (if decide (0 < A i j) = true then 1 else 0) =
        (if decide (0 < A j i) = true then 1 else 0) := by
    simp only [decide_eq_true_eq, hadm.isQuasiCartanCompanion.apply_pos_iff (i := i) (j := j)]
  simp only [companionCyclePosCount, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    Nat.odd_iff, Nat.even_iff] at hodd3 hev2 hev0 hev1
  rw [hsym 3 0] at hev2; rw [hsym 3 1] at hev0; rw [hsym 3 2] at hev1; omega

/-- **Cyclic $A_3$ skew-symmetric exchange matrix** $B_{\mathrm{cyc}}$ on `Fin 3`, whose directed
diagram is the oriented $3$-cycle $0 \to 1 \to 2 \to 0$. -/
def cyclicA3ExchangeMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else -1

theorem cyclicA3ExchangeMatrix_def :
    cyclicA3ExchangeMatrix = Matrix.of fun i j : Fin 3 ↦
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else -1 := rfl

@[simp, grind =]
theorem cyclicA3ExchangeMatrix_apply (i j : Fin 3) :
    cyclicA3ExchangeMatrix i j =
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else -1 := rfl

/-- **Cyclic $A_3$ symmetric quasi-Cartan companion** $A_{\mathrm{cyc}}$ on `Fin 3`, with diagonal
$2$, positive off-diagonal entries at $(1, 2)$ and $(2, 1)$, and $-1$ elsewhere. -/
def cyclicA3Companion : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else -1

theorem cyclicA3Companion_def :
    cyclicA3Companion = Matrix.of fun i j : Fin 3 ↦
      if i = j then 2 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else -1 := rfl

@[simp, grind =]
theorem cyclicA3Companion_apply (i j : Fin 3) :
    cyclicA3Companion i j =
      if i = j then 2 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else -1 := rfl

/-- The cyclic $A_3$ exchange matrix $B_{\mathrm{cyc}}$ is skew-symmetric, i.e., skew-symmetrized
by the constant weight $d = (1, 1, 1)$. -/
theorem isSkewSymmetrizer_cyclicA3ExchangeMatrix :
    cyclicA3ExchangeMatrix.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_lt_one, by decide⟩

/-- The cyclic $A_3$ exchange matrix $B_{\mathrm{cyc}}$ is not acyclic, since $0 \to 1 \to 2 \to 0$
is a directed cycle. -/
theorem not_isAcyclicDiagram_cyclicA3ExchangeMatrix :
    ¬ IsAcyclicDiagram cyclicA3ExchangeMatrix := fun h ↦ by
  have h1 : HasDiagramArrow cyclicA3ExchangeMatrix 0 1 := by decide
  have h2 : HasDiagramArrow cyclicA3ExchangeMatrix 1 2 := by decide
  exact h 0 (((Relation.TransGen.single h1).tail h2).tail (by decide))

/-- The naive Cartan counterpart $A(B_{\mathrm{cyc}})$ fails Seven's admissibility condition for
$(B_{\mathrm{cyc}}, (1, 1, 1))$ because $[0, 1, 2]$ is an oriented chordless cycle. -/
theorem not_isAdmissibleQuasiCartanCompanion_cartanCounterpart_cyclicA3 :
    ¬ IsAdmissibleQuasiCartanCompanion cyclicA3ExchangeMatrix
      (cartanCounterpart cyclicA3ExchangeMatrix) (fun _ ↦ 1) := by
  rw [isAdmissibleQuasiCartanCompanion_cartanCounterpart_iff
    isSkewSymmetrizer_cyclicA3ExchangeMatrix]
  exact fun hno ↦ hno [0, 1, 2] (by decide)

/-- The cyclic $A_3$ companion matrix $A_{\mathrm{cyc}}$ is symmetric. -/
theorem isSymm_cyclicA3Companion : cyclicA3Companion.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [cyclicA3Companion_apply, eq_comm (a := j) (b := i), or_comm, and_comm]

/-- The symmetric matrix $A_{\mathrm{cyc}}$ is an admissible quasi-Cartan companion of
$(B_{\mathrm{cyc}}, (1, 1, 1))$. -/
theorem isAdmissibleQuasiCartanCompanion_cyclicA3Companion :
    IsAdmissibleQuasiCartanCompanion cyclicA3ExchangeMatrix cyclicA3Companion (fun _ ↦ 1) := by
  have hcyc {c : List (Fin 3)} (hc : IsChordlessCycle cyclicA3ExchangeMatrix c) :
      IsOrientedChordlessCycle cyclicA3ExchangeMatrix c ∧
        Odd (companionCyclePosCount cyclicA3Companion c) := by
    have hlen : c.length = 3 := le_antisymm (by simpa using hc.2.1.length_le_card) hc.1
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    have hnd : ([x, y, z] : List (Fin 3)).Nodup := hc.2.1
    revert x y z hnd; decide
  exact ⟨⟨isSkewSymmetrizer_cyclicA3ExchangeMatrix, by decide, by decide, by decide⟩,
    fun hor ↦ (hcyc hor.1).2, fun hnor ↦ absurd (hcyc hnor.1).1 hnor.2⟩

end QuasiCartanCompanions

/-! ### 3. Non-Vacuity and Separation Witnesses on Nontrivial Carriers -/

section NonVacuityWitnesses

private def b2ExchangeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0

/-- Nontrivial positive witness on `Fin 2` (type $B_2$): an acyclic skew-symmetrizable exchange
matrix with directed arrow $0 \to 1$, source $0$, sink $1$, and admissible Cartan counterpart. -/
theorem exists_nontrivial_acyclic_admissible_companion :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B.IsSkewSymmetrizer d ∧ HasDiagramArrow B 0 1 ∧ IsDiagramSource B 0 ∧ IsDiagramSink B 1 ∧
        IsAcyclicDiagram B ∧ IsAdmissibleQuasiCartanCompanion B (cartanCounterpart B) d := by
  have hB : b2ExchangeMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  have hacyc : IsAcyclicDiagram b2ExchangeMatrix := fun i hp ↦ by
    have hstep : ∀ x y : Fin 2, HasDiagramArrow b2ExchangeMatrix x y → x < y := by decide
    have hlt : ∀ u v : Fin 2, Relation.TransGen (HasDiagramArrow b2ExchangeMatrix) u v → u < v := by
      intro u v hpath; induction hpath with
      | single h_uw => exact hstep _ _ h_uw
      | tail _ h_xy ih => exact ih.trans (hstep _ _ h_xy)
    exact (hlt i i hp).false
  exact ⟨b2ExchangeMatrix, ![2, 1], hB, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    hacyc, isAdmissibleQuasiCartanCompanion_cartanCounterpart hB hacyc⟩

/-- Nontrivial separation witness on `Fin 3` (cyclic $A_3$): a skew-symmetric non-acyclic exchange
matrix whose Cartan counterpart is a quasi-Cartan companion that fails Seven's admissibility
condition, yet which admits a symmetric admissible quasi-Cartan companion. -/
theorem exists_nontrivial_nonAcyclic_admissible_and_inadmissible_companion :
    ∃ B A : Matrix (Fin 3) (Fin 3) ℤ,
      B.IsSkewSymmetrizer (fun _ ↦ 1) ∧ ¬ IsAcyclicDiagram B ∧ A.IsSymm ∧
        IsQuasiCartanCompanion B (cartanCounterpart B) (fun _ ↦ 1) ∧
        ¬ IsAdmissibleQuasiCartanCompanion B (cartanCounterpart B) (fun _ ↦ 1) ∧
        IsAdmissibleQuasiCartanCompanion B A (fun _ ↦ 1) :=
  ⟨cyclicA3ExchangeMatrix, cyclicA3Companion, isSkewSymmetrizer_cyclicA3ExchangeMatrix,
    not_isAcyclicDiagram_cyclicA3ExchangeMatrix, isSymm_cyclicA3Companion,
    isQuasiCartanCompanion_cartanCounterpart isSkewSymmetrizer_cyclicA3ExchangeMatrix,
    not_isAdmissibleQuasiCartanCompanion_cartanCounterpart_cyclicA3,
    isAdmissibleQuasiCartanCompanion_cyclicA3Companion⟩

end NonVacuityWitnesses

end TauCeti
