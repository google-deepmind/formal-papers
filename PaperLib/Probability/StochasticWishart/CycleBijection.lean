module

public import PaperLib.Probability.StochasticWishart.CycleForest

/-!
# Anchored Cycle-Forest Assembly and Cycle-Visit Indices

Explicit assembly of anchored leading cycle walks from a base `2 * r`-cycle and a
`CycleTreeForest`, together with vertex-support, block-slice round-trip, and unique
cycle-visit-index extraction:

1. `buildAnchoredCycleWalk`, `rowFinset_buildAnchoredCycleWalk`,
   `colFinset_buildAnchoredCycleWalk`, and `isAnchoredLeadingCycleWalk_build`.
2. Block-boundary index and slice identities (`buildAnchoredCycleWalk_block_indices`,
   `buildAnchoredCycleWalk_eq_of_slices`).
3. Tree-cut visit-index extraction `cycleVisitIndices_of_isAnchored` locating the unique
   monotone visit indices `0 = t₀ ≤ u₀ < t₁ ≤ u₁ < ⋯ ≤ u_{r-1} < p` along `c`.

## Main declarations

* `ProbabilityTheory.buildAnchoredCycleWalk`, `ProbabilityTheory.buildAnchoredCycleWalk_col_zero`,
  `ProbabilityTheory.buildAnchoredCycleWalk_evenEdge_zero`.
* `ProbabilityTheory.rowFinset_buildAnchoredCycleWalk`,
  `ProbabilityTheory.colFinset_buildAnchoredCycleWalk`.
* `ProbabilityTheory.isAnchoredLeadingCycleWalk_build`.
* `ProbabilityTheory.buildAnchoredCycleWalk_block_indices`,
  `ProbabilityTheory.buildAnchoredCycleWalk_eq_of_slices`.
* `ProbabilityTheory.cycleVisitIndices_of_isAnchored`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset SimpleGraph
open scoped BigOperators

section AnchoredCycleAssembly

variable {R C : Type*}

private def colMid {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) : List C :=
  PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
    (c.col (nextIdx i) ::
      PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).dropLast

/-- Row-vertex traversal block attached to cycle step `i`. -/
def rowBlock {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) : List R :=
  c.row i :: (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
    PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))

lemma rowBlock_def {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) :
    rowBlock c f i =
      c.row i :: (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
        PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := rfl

/-- Column-vertex traversal block attached to cycle step `i`. -/
def colBlock {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) : List C :=
  PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
    c.col (nextIdx i) :: PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))

lemma colBlock_def {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) :
    colBlock c f i =
      PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) := rfl

private def colPredBlock {r m : ℕ} (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r m)
    (i : Fin r) : List C :=
  c.col i :: colMid c f i

private lemma colBlock_eq_colMid_append {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    colBlock c f i = colMid c f i ++ [c.col (nextIdx i)] := by
  have hne : c.col (nextIdx i) ::
      PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) ≠ [] :=
    List.cons_ne_nil _ _
  have hlast := List.dropLast_append_getLast hne
  rw [PlanarTree.getLast_cons_colsFromCol] at hlast
  simp only [colBlock, colMid, List.append_assoc, hlast]

private lemma length_rowBlock {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (rowBlock c f i).length = 1 + (f.rowSize i).val + (f.colSize (nextIdx i)).val := by
  simp [rowBlock]; omega

private lemma length_colBlock {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (colBlock c f i).length = 1 + (f.rowSize i).val + (f.colSize (nextIdx i)).val := by
  simp [colBlock]; omega

private lemma length_colPredBlock {r m : ℕ} (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) (i : Fin r) :
    (colPredBlock c f i).length = 1 + (f.rowSize i).val + (f.colSize (nextIdx i)).val := by
  have h := congrArg List.length (colBlock_eq_colMid_append c f i)
  rw [length_colBlock, List.length_append, List.length_singleton] at h
  simp only [colPredBlock, List.length_cons]; omega

private lemma length_flatten_blocks {α : Type*} {p r : ℕ} (hrp : r ≤ p)
    (f : CycleTreeForest R C r (p - r)) (b : Fin r → List α)
    (hb : ∀ i, (b i).length = 1 + (f.rowSize i).val + (f.colSize (nextIdx i)).val) :
    (List.ofFn b).flatten.length = p := by
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, hb,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hshift := Equiv.sum_comp (nextIdxEquiv r) (fun i ↦ (f.colSize i).val)
  simp only [nextIdxEquiv_apply] at hshift
  rw [hshift, add_assoc, f.sum_eq]; omega

/-- Reconstruct an anchored leading cycle walk of length `2 * p` from an anchored `2 * r`-cycle `c`
and a `CycleTreeForest` `f` of `p - r` tree edges. -/
def buildAnchoredCycleWalk {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    BipartiteClosedWalk R C p where
  row t := (List.ofFn (rowBlock c f)).flatten[t.val]'
    (by rw [length_flatten_blocks hrp f _ (length_rowBlock c f)]; exact t.isLt)
  col t := (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[t.val]'
    (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]; omega)

lemma buildAnchoredCycleWalk_row {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) (t : Fin p) :
    (buildAnchoredCycleWalk hr hrp c f).row t =
      (List.ofFn (rowBlock c f)).flatten[t.val]'
        (by rw [length_flatten_blocks hrp f _ (length_rowBlock c f)]; exact t.isLt) := rfl

lemma buildAnchoredCycleWalk_col {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) (t : Fin p) :
    (buildAnchoredCycleWalk hr hrp c f).col t =
      (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[t.val]'
        (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]; omega) :=
  rfl

@[simp]
lemma buildAnchoredCycleWalk_col_zero {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (buildAnchoredCycleWalk hr hrp c f).col ⟨0, Nat.lt_of_lt_of_le hr hrp⟩ = c.col ⟨0, hr⟩ := rfl

private lemma cons_colBlock_eq {r m : ℕ} (hr : 1 ≤ r) (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r m) :
    c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten =
      (List.ofFn (colPredBlock c f)).flatten ++ [c.col ⟨0, hr⟩] := by
  rw [show colBlock c f = fun i ↦ colMid c f i ++ [c.col (nextIdx i)] from
      funext (colBlock_eq_colMid_append c f),
    show colPredBlock c f = fun i ↦ c.col i :: colMid c f i from rfl]
  exact cons_flatten_cycle hr c.col (colMid c f)

lemma buildAnchoredCycleWalk_evenEdge_zero {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (buildAnchoredCycleWalk hr hrp c f).evenEdge ⟨0, Nat.lt_of_lt_of_le hr hrp⟩ =
      c.evenEdge ⟨0, hr⟩ := by
  simp only [BipartiteClosedWalk.evenEdge_apply, buildAnchoredCycleWalk]
  congr 1; have h0 : (0 : ℕ) < (rowBlock c f ⟨0, hr⟩).length := by simp [length_rowBlock]
  have h1 : (List.ofFn (rowBlock c f)).flatten[0]'
      (by rw [length_flatten_blocks hrp f _ (length_rowBlock c f)]
          exact Nat.lt_of_lt_of_le hr hrp) = (rowBlock c f ⟨0, hr⟩)[0]'h0 := by
    cases r with
    | zero => omega
    | succ k =>
      have hfl : (List.ofFn (rowBlock c f)).flatten =
          rowBlock c f ⟨0, hr⟩ ++ (List.ofFn fun i : Fin k ↦ rowBlock c f i.succ).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]; rfl
      simp_rw [hfl]
      exact List.getElem_append_left h0
  rw [h1]; simp [rowBlock]

lemma nextIdx_eq_add_one {p : ℕ} (t : Fin p) (ht : t.val + 1 < p) :
    nextIdx t = ⟨t.val + 1, ht⟩ := by
  ext; simp [val_nextIdx, Nat.mod_eq_of_lt ht]

lemma nextIdx_eq_zero {p : ℕ} (t : Fin p) (ht : t.val + 1 = p) :
    nextIdx t = ⟨0, Nat.zero_lt_of_ne_zero (by omega)⟩ := by
  ext; simp [val_nextIdx, ht]

private lemma build_col_nextIdx_eq {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) (t : Fin p) :
    (buildAnchoredCycleWalk hr hrp c f).col (nextIdx t) =
      (List.ofFn (colBlock c f)).flatten[t.val]'
        (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.isLt) := by
  dsimp only [buildAnchoredCycleWalk]
  by_cases htm : t.val + 1 < p
  · rw [nextIdx_eq_add_one t htm]; simp
  · have htop : t.val + 1 = p := by have := t.isLt; omega
    rw [nextIdx_eq_zero t htop]
    have hpred : (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[p]'
        (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]
            exact Nat.lt_succ_self p) = c.col ⟨0, hr⟩ := by
      simp_rw [cons_colBlock_eq hr c f]
      rw [List.getElem_append_right
        (by rw [length_flatten_blocks hrp f _ (length_colPredBlock c f)])]
      simp [length_flatten_blocks hrp f _ (length_colPredBlock c f)]
    have hcons : (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[p]'
        (by rw [List.length_cons, length_flatten_blocks hrp f _ (length_colBlock c f)]
            exact Nat.lt_succ_self p) =
        (List.ofFn (colBlock c f)).flatten[t.val]'
        (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.isLt) := by
      have hg : ∀ (k : ℕ)
          (hk1 : k < (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten).length)
          (_ : k = t.val + 1),
          (c.col ⟨0, hr⟩ :: (List.ofFn (colBlock c f)).flatten)[k]'hk1 =
            (List.ofFn (colBlock c f)).flatten[t.val]'
              (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact t.isLt) := by
        rintro k hk1 rfl; exact List.getElem_cons_succ _ _ _ _
      exact hg p _ htop.symm
    exact hpred.symm.trans hcons

private lemma perm_flatten_of_forall₂ {α : Type*} {L₁ L₂ : List (List α)}
    (h : List.Forall₂ List.Perm L₁ L₂) : L₁.flatten.Perm L₂.flatten := by
  induction h with
  | nil => simp
  | cons ha _ ih => exact ha.append ih

private lemma perm_flatten_ofFn {α : Type*} {r : ℕ} (f g : Fin r → List α)
    (h : ∀ i : Fin r, (f i).Perm (g i)) :
    (List.ofFn f).flatten.Perm (List.ofFn g).flatten := by
  refine perm_flatten_of_forall₂ (List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩)
  rw [List.length_ofFn] at hi₁; simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact h ⟨i, hi₁⟩

private lemma perm_evenEdge_build {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (List.ofFn (buildAnchoredCycleWalk hr hrp c f).evenEdge).Perm
      (List.ofFn c.evenEdge ++ CycleTreeForest.forestEdges c f) := by
  have heq : List.ofFn (buildAnchoredCycleWalk hr hrp c f).evenEdge =
      (List.ofFn (rowBlock c f)).flatten.zip (List.ofFn (colPredBlock c f)).flatten := by
    refine List.ext_getElem (by
      simp [length_flatten_blocks hrp f _ (length_rowBlock c f),
        length_flatten_blocks hrp f _ (length_colPredBlock c f)]) fun i hi _ ↦ ?_
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_zip, BipartiteClosedWalk.evenEdge_apply]
    congr 1; dsimp only [buildAnchoredCycleWalk]
    simp_rw [cons_colBlock_eq hr c f]
    rw [List.getElem_append_left
      (by rw [length_flatten_blocks hrp f _ (length_colPredBlock c f)]; exact hi)]
  rw [heq, zip_flatten_ofFn (rowBlock c f) (colPredBlock c f)
    (fun i ↦ by rw [length_rowBlock, length_colPredBlock])]
  have hblk : ∀ i : Fin r,
      ((rowBlock c f i).zip (colPredBlock c f i)).Perm
        (c.evenEdge i :: (PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
          PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))) := fun i ↦ by
    simp only [rowBlock, colPredBlock, List.zip_cons_cons]
    refine List.Perm.cons _ ?_
    rw [colMid, List.zip_append (by simp)]
    have hne : c.col (nextIdx i) ::
        PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) ≠ [] :=
      List.cons_ne_nil _ _
    have hzip2 : (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).zip
        (c.col (nextIdx i) :: PlanarTree.colsFromCol (c.col (nextIdx i))
          (f.colTrees (nextIdx i))).dropLast =
        (PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))).zip
          (c.col (nextIdx i) :: PlanarTree.colsFromCol (c.col (nextIdx i))
            (f.colTrees (nextIdx i))) := by
      have hlast := List.dropLast_append_getLast hne
      conv_rhs => rw [← hlast, ← List.append_nil (PlanarTree.rowsFromCol _ _)]
      rw [List.zip_append (by simp [List.length_dropLast])]
      simp
    rw [hzip2]
    exact (PlanarTree.perm_zip_rowsFromRow_colsFromRow _ _).1.append
      (PlanarTree.perm_zip_rowsFromCol_colsFromCol _ _).1
  exact (perm_flatten_ofFn _ _ hblk).trans (flatten_cons_perm c.evenEdge _)

private lemma perm_oddEdge_build {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (List.ofFn (buildAnchoredCycleWalk hr hrp c f).oddEdge).Perm
      (List.ofFn c.oddEdge ++ CycleTreeForest.forestEdges c f) := by
  have heq : List.ofFn (buildAnchoredCycleWalk hr hrp c f).oddEdge =
      (List.ofFn (rowBlock c f)).flatten.zip (List.ofFn (colBlock c f)).flatten := by
    refine List.ext_getElem (by
      simp [length_flatten_blocks hrp f _ (length_rowBlock c f),
        length_flatten_blocks hrp f _ (length_colBlock c f)]) fun i hi _ ↦ ?_
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_zip, BipartiteClosedWalk.oddEdge_apply,
      build_col_nextIdx_eq hr hrp c f ⟨i, hi⟩]; rfl
  rw [heq, zip_flatten_ofFn (rowBlock c f) (colBlock c f)
    (fun i ↦ by rw [length_rowBlock, length_colBlock])]
  have hblk : ∀ i : Fin r,
      ((rowBlock c f i).zip (colBlock c f i)).Perm
        (c.oddEdge i :: (PlanarTree.treeEdgesRow (c.row i) (f.rowTrees i) ++
          PlanarTree.treeEdgesCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))) := fun i ↦ by
    let r₀ := c.row i
    let a := PlanarTree.rowsFromRow r₀ (f.rowTrees i)
    let b := PlanarTree.colsFromRow r₀ (f.rowTrees i)
    let u := PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))
    let v := PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))
    have hlast := List.dropLast_append_getLast (List.cons_ne_nil r₀ a)
    rw [PlanarTree.getLast_cons_rowsFromRow] at hlast
    have hzip_l : r₀ :: (a ++ u) = (r₀ :: a).dropLast ++ r₀ :: u := by
      conv_lhs => rw [← List.cons_append, ← hlast, List.append_assoc]
      simp only [List.singleton_append]
    have hzip1 : (r₀ :: a).dropLast.zip b = (r₀ :: a).zip b := by
      conv_rhs => rw [← hlast, ← List.append_nil b]
      rw [List.zip_append (by simp [a, b])]
      simp
    change ((r₀ :: (a ++ u)).zip (b ++ c.col (nextIdx i) :: v)).Perm _
    rw [hzip_l, List.zip_append (by simp [a, b]), hzip1, List.zip_cons_cons]
    have hperm := ((PlanarTree.perm_zip_rowsFromRow_colsFromRow r₀ (f.rowTrees i)).2.append
      (List.Perm.cons (c.oddEdge i)
        (PlanarTree.perm_zip_rowsFromCol_colsFromCol (c.col (nextIdx i))
          (f.colTrees (nextIdx i))).2))
    exact hperm.trans (List.Perm.trans List.perm_append_comm (by
      rw [List.cons_append]; exact List.Perm.cons _ List.perm_append_comm))
  exact (perm_flatten_ofFn _ _ hblk).trans (flatten_cons_perm c.oddEdge _)

lemma rowFinset_buildAnchoredCycleWalk [DecidableEq R] {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (buildAnchoredCycleWalk hr hrp c f).rowFinset = c.rowFinset ∪ f.newRows.toFinset := by
  ext x; simp only [BipartiteClosedWalk.mem_rowFinset, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨t, rfl⟩
    have hm : (buildAnchoredCycleWalk hr hrp c f).row t ∈
        (List.ofFn (rowBlock c f)).flatten := List.getElem_mem _
    rw [List.mem_flatten] at hm; rcases hm with ⟨l, hl, hxl⟩
    rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩
    simp only [rowBlock, List.mem_cons, List.mem_append, PlanarTree.mem_rowsFromRow_iff,
      PlanarTree.mem_rowsFromCol_iff] at hxl
    rcases hxl with heq | (hxR | ⟨_, heq⟩) | hxC
    · exact Or.inl ⟨i, heq.symm⟩
    · exact Or.inr (CycleTreeForest.mem_newRows_of_rowTree hxR)
    · exact Or.inl ⟨i, heq.symm⟩
    · exact Or.inr (CycleTreeForest.mem_newRows_of_colTree hxC)
  · rintro (⟨i, rfl⟩ | hx)
    · have hm : c.row i ∈ (List.ofFn (rowBlock c f)).flatten :=
        List.mem_flatten.mpr ⟨rowBlock c f i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [rowBlock]⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
      rw [length_flatten_blocks hrp f _ (length_rowBlock c f)] at hk
      exact ⟨⟨k, hk⟩, hkeq⟩
    · rw [CycleTreeForest.newRows_def, List.mem_append, List.mem_flatten, List.mem_flatten] at hx
      have hm : x ∈ (List.ofFn (rowBlock c f)).flatten := by
        rcases hx with ⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩ <;> rw [List.mem_ofFn] at hl <;>
          rcases hl with ⟨i, rfl⟩
        · exact List.mem_flatten.mpr ⟨rowBlock c f i, List.mem_ofFn.mpr ⟨i, rfl⟩, by
            simp only [rowBlock, List.mem_cons, List.mem_append, PlanarTree.mem_rowsFromRow_iff]
            exact Or.inr (Or.inl (Or.inl hxl))⟩
        · let j := (nextIdxEquiv r).symm i
          have hj : nextIdx j = i := (nextIdxEquiv r).apply_symm_apply i
          exact List.mem_flatten.mpr ⟨rowBlock c f j, List.mem_ofFn.mpr ⟨j, rfl⟩, by
            simp only [rowBlock, List.mem_cons, List.mem_append, PlanarTree.mem_rowsFromCol_iff]
            rw [hj]; exact Or.inr (Or.inr hxl)⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
      rw [length_flatten_blocks hrp f _ (length_rowBlock c f)] at hk
      exact ⟨⟨k, hk⟩, hkeq⟩

lemma colFinset_buildAnchoredCycleWalk [DecidableEq C] {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    (buildAnchoredCycleWalk hr hrp c f).colFinset = c.colFinset ∪ f.newCols.toFinset := by
  ext y; simp only [BipartiteClosedWalk.mem_colFinset, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := (nextIdxEquiv p).surjective t
    have hm : (buildAnchoredCycleWalk hr hrp c f).col (nextIdx s) ∈
        (List.ofFn (colBlock c f)).flatten := by
      rw [build_col_nextIdx_eq hr hrp c f s]; exact List.getElem_mem _
    rw [List.mem_flatten] at hm; rcases hm with ⟨l, hl, hyl⟩
    rw [List.mem_ofFn] at hl; rcases hl with ⟨i, rfl⟩
    simp only [colBlock, List.mem_append, List.mem_cons, PlanarTree.mem_colsFromRow_iff,
      PlanarTree.mem_colsFromCol_iff] at hyl
    rcases hyl with hyR | heq | hyC | ⟨_, heq⟩
    · exact Or.inr (CycleTreeForest.mem_newCols_of_rowTree hyR)
    · exact Or.inl ⟨nextIdx i, heq.symm⟩
    · exact Or.inr (CycleTreeForest.mem_newCols_of_colTree hyC)
    · exact Or.inl ⟨nextIdx i, heq.symm⟩
  · rintro (⟨i, rfl⟩ | hy)
    · let j := (nextIdxEquiv r).symm i
      have hj : nextIdx j = i := (nextIdxEquiv r).apply_symm_apply i
      have hm : c.col i ∈ (List.ofFn (colBlock c f)).flatten :=
        List.mem_flatten.mpr ⟨colBlock c f j, List.mem_ofFn.mpr ⟨j, rfl⟩, by simp [colBlock, hj]⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
      rw [length_flatten_blocks hrp f _ (length_colBlock c f)] at hk
      exact ⟨nextIdx ⟨k, hk⟩, (build_col_nextIdx_eq hr hrp c f ⟨k, hk⟩).trans hkeq⟩
    · rw [CycleTreeForest.newCols_def, List.mem_append, List.mem_flatten, List.mem_flatten] at hy
      have hm : y ∈ (List.ofFn (colBlock c f)).flatten := by
        rcases hy with ⟨l, hl, hyl⟩ | ⟨l, hl, hyl⟩ <;> rw [List.mem_ofFn] at hl <;>
          rcases hl with ⟨i, rfl⟩
        · exact List.mem_flatten.mpr ⟨colBlock c f i, List.mem_ofFn.mpr ⟨i, rfl⟩, by
            simp only [colBlock, List.mem_append, List.mem_cons, PlanarTree.mem_colsFromRow_iff]
            exact Or.inl hyl⟩
        · let j := (nextIdxEquiv r).symm i
          have hj : nextIdx j = i := (nextIdxEquiv r).apply_symm_apply i
          exact List.mem_flatten.mpr ⟨colBlock c f j, List.mem_ofFn.mpr ⟨j, rfl⟩, by
            simp only [colBlock, List.mem_append, List.mem_cons, PlanarTree.mem_colsFromCol_iff]
            rw [hj]; exact Or.inr (Or.inr (Or.inl hyl))⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
      rw [length_flatten_blocks hrp f _ (length_colBlock c f)] at hk
      exact ⟨nextIdx ⟨k, hk⟩, (build_col_nextIdx_eq hr hrp c f ⟨k, hk⟩).trans hkeq⟩

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] :
    ∀ {p : ℕ} (f : Fin p → α) (a : α),
      (List.ofFn f).count a = (Finset.univ.filter fun t : Fin p ↦ f t = a).card
  | 0, f, a => by simp
  | p + 1, f, a => by
    rw [List.ofFn_succ, List.count_cons,
      count_ofFn_eq_card_filter (fun i : Fin p ↦ f i.succ) a,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : f 0 = a <;> simp [h, beq_iff_eq, add_comm]

private lemma edgeMult_buildAnchoredCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (f : CycleTreeForest R C r (p - r)) (e : R × C) :
    (buildAnchoredCycleWalk hr hrp c f).edgeMult e =
      c.edgeMult e + 2 * (CycleTreeForest.forestEdges c f).count e := by
  rw [BipartiteClosedWalk.edgeMult_def, BipartiteClosedWalk.edgeMult_def,
    ← count_ofFn_eq_card_filter, ← count_ofFn_eq_card_filter,
    ← count_ofFn_eq_card_filter, ← count_ofFn_eq_card_filter,
    (perm_evenEdge_build hr hrp c f).count_eq, (perm_oddEdge_build hr hrp c f).count_eq,
    List.count_append, List.count_append]
  omega

/-- Every `CycleTreeForest` with distinct new labels disjoint from `c` constructs an anchored
leading cycle walk via `buildAnchoredCycleWalk`. -/
lemma isAnchoredLeadingCycleWalk_build [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    (f : CycleTreeForest R C r (p - r)) (hR : f.newRows.Nodup) (hC : f.newCols.Nodup)
    (hRc : ∀ x ∈ f.newRows, x ∉ c.rowFinset) (hCc : ∀ y ∈ f.newCols, y ∉ c.colFinset) :
    IsAnchoredLeadingCycleWalk c (buildAnchoredCycleWalk hr hrp c f) := by
  set w := buildAnchoredCycleWalk hr hrp c f
  have hmult_eq := edgeMult_buildAnchoredCycleWalk hr hrp c f
  have hcE : c.edgeFinset ⊆ w.edgeFinset := fun e he ↦ by
    rw [BipartiteClosedWalk.mem_edgeFinset] at he ⊢; rw [hmult_eq e]; omega
  have hmult_c : ∀ e ∈ c.edgeFinset, w.edgeMult e = if r = 1 then 2 else 1 := fun e he ↦ by
    have h0 : (CycleTreeForest.forestEdges c f).count e = 0 :=
      List.count_eq_zero.mpr (fun hmem ↦
        CycleTreeForest.mem_forestEdges_not_mem_cycle hRc hCc hmem he)
    rw [hmult_eq e, h0, mul_zero, add_zero]
    by_cases hr1 : r = 1
    · subst hr1; simp only [↓reduceIte]
      rw [BipartiteClosedWalk.edgeFinset_def, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at he
      have heq : e = c.evenEdge ⟨0, Nat.one_pos⟩ := by
        rcases he with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
        · congr 1; exact Subsingleton.elim _ _
        · have h0' : t = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
          subst h0'
          rw [BipartiteClosedWalk.oddEdge_apply, BipartiteClosedWalk.evenEdge_apply,
            Subsingleton.elim (nextIdx ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩]
      have h1 : (Finset.univ.filter fun t : Fin 1 ↦
          c.evenEdge t = c.evenEdge ⟨0, Nat.one_pos⟩) = Finset.univ :=
        Finset.filter_true_of_mem fun t _ ↦ congrArg c.evenEdge (Subsingleton.elim t _)
      have h2 : (Finset.univ.filter fun t : Fin 1 ↦
          c.oddEdge t = c.evenEdge ⟨0, Nat.one_pos⟩) = Finset.univ :=
        Finset.filter_true_of_mem fun t _ ↦ by
          simp only [BipartiteClosedWalk.oddEdge_apply, BipartiteClosedWalk.evenEdge_apply]
          exact Prod.ext (congrArg c.row (Subsingleton.elim _ _))
            (congrArg c.col (Subsingleton.elim _ _))
      rw [heq, BipartiteClosedWalk.edgeMult_def, h1, h2, Finset.card_fin]
    · simp only [hr1, ↓reduceIte]
      have hcard1 := c.card_edgeFinset_of_injective (by omega) hrow hcol
      have hsum : ∑ e' ∈ c.edgeFinset, c.edgeMult e' = 2 * r := c.sum_edgeMult_eq
      have hpos : ∀ e' ∈ c.edgeFinset, 1 ≤ c.edgeMult e' := fun e' he' ↦
        Nat.succ_le_of_lt ((BipartiteClosedWalk.mem_edgeFinset c e').mp he')
      have h1 : ∑ e' ∈ c.edgeFinset, 1 = ∑ e' ∈ c.edgeFinset, c.edgeMult e' := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, hcard1, hsum]
      exact ((Finset.sum_eq_sum_iff_of_le hpos).mp h1 e he).symm
  have hmult_out : ∀ e ∈ w.edgeFinset, e ∉ c.edgeFinset → 2 ≤ w.edgeMult e := fun e he hec ↦ by
    have hc0 : c.edgeMult e = 0 := (c.edgeMult_eq_zero_iff_notMem e).mpr hec
    have hpos := (BipartiteClosedWalk.mem_edgeFinset w e).mp he
    rw [hmult_eq e, hc0, zero_add] at hpos ⊢; omega
  have hcardV : w.vertexFinset.card = p + r := by
    rw [w.card_vertexFinset_eq_rowFinset_add_colFinset, rowFinset_buildAnchoredCycleWalk,
      colFinset_buildAnchoredCycleWalk, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · have hRc_card : c.rowFinset.card = r := card_rowFinset_of_injective c hrow
      have hCc_card : c.colFinset.card = r := card_colFinset_of_injective c hcol
      rw [hRc_card, hCc_card, List.toFinset_card_of_nodup hR, List.toFinset_card_of_nodup hC]
      have hsum := f.length_newRows_add_length_newCols; omega
    · exact Finset.disjoint_left.mpr fun y hyc hyf ↦ hCc y (List.mem_toFinset.mp hyf) hyc
    · exact Finset.disjoint_left.mpr fun x hxc hxf ↦ hRc x (List.mem_toFinset.mp hxf) hxc
  refine (isAnchoredLeadingCycleWalk_def c w).mpr ⟨(isLeadingCycleWalk_def c w).mpr
    ⟨hr, hrp, hcE, hmult_c, hmult_out, hcardV, fun _ ↦
      ⟨⟨0, Nat.lt_of_lt_of_le hr hrp⟩, buildAnchoredCycleWalk_evenEdge_zero hr hrp c f⟩⟩,
    fun _ _ ↦ buildAnchoredCycleWalk_evenEdge_zero hr hrp c f⟩

private def cumBlock {r m : ℕ} (f : CycleTreeForest R C r m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumBlock f k +
      if hk : k < r then 1 + (f.rowSize ⟨k, hk⟩).val + (f.colSize (nextIdx ⟨k, hk⟩)).val else 0

private lemma cumBlock_le_of_le {r m : ℕ} (f : CycleTreeForest R C r m) {a b : ℕ} (h : a ≤ b) :
    cumBlock f a ≤ cumBlock f b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp [cumBlock])

private lemma cumBlock_r {p r : ℕ} (f : CycleTreeForest R C r (p - r)) (hrp : r ≤ p) :
    cumBlock f r = p := by
  have hsum : ∀ n ≤ r, cumBlock f n =
      ∑ i ∈ Finset.range n, if hi : i < r then
        1 + (f.rowSize ⟨i, hi⟩).val + (f.colSize (nextIdx ⟨i, hi⟩)).val else 0 := fun n hn ↦ by
    induction n with
    | zero => simp [cumBlock]
    | succ k ih => rw [cumBlock, Finset.sum_range_succ, ih (by omega)]
  rw [hsum r le_rfl, Finset.sum_range]
  simp only [Fin.isLt, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_one]
  have hshift := Equiv.sum_comp (nextIdxEquiv r) (fun i ↦ (f.colSize i).val)
  simp only [nextIdxEquiv_apply] at hshift
  rw [hshift, add_assoc, f.sum_eq]; omega

/-- Block-boundary visit indices and excursion slice equations for `buildAnchoredCycleWalk`. -/
lemma buildAnchoredCycleWalk_block_indices {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r)) :
    let w := buildAnchoredCycleWalk hr hrp c f
    ∃ t u : Fin r → Fin p,
      (t ⟨0, hr⟩).val = 0 ∧ (∀ i, (t i).val ≤ (u i).val) ∧
      (∀ i (hi : i.val + 1 < r), (u i).val < (t ⟨i.val + 1, hi⟩).val) ∧
      (∀ i, w.evenEdge (t i) = c.evenEdge i) ∧ (∀ i, w.oddEdge (u i) = c.oddEdge i) ∧
      (∀ i, List.ofFn (fun j : Fin ((u i).val - (t i).val) ↦
        w.row ⟨(t i).val + 1 + j.val, by have := (u i).isLt; omega⟩) =
          PlanarTree.rowsFromRow (c.row i) (f.rowTrees i)) ∧
      (∀ i, List.ofFn (fun j : Fin ((u i).val - (t i).val) ↦
        w.col (nextIdx ⟨(t i).val + j.val, by have := (u i).isLt; omega⟩)) =
          PlanarTree.colsFromRow (c.row i) (f.rowTrees i)) ∧
      (∀ i, List.ofFn (fun j : Fin ((if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val
        else p) - ((u i).val + 1)) ↦
          w.row ⟨(u i).val + 1 + j.val, by
            have hj := j.isLt; by_cases h' : i.val + 1 < r
            · have := (t ⟨i.val + 1, h'⟩).isLt; simp only [h', ↓reduceDIte] at hj; omega
            · simp only [h', ↓reduceDIte] at hj; omega⟩) =
          PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) ∧
      (∀ i, List.ofFn (fun j : Fin ((if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val
        else p) - ((u i).val + 1)) ↦
          w.col (nextIdx ⟨(u i).val + 1 + j.val, by
            have hj := j.isLt; by_cases h' : i.val + 1 < r
            · have := (t ⟨i.val + 1, h'⟩).isLt; simp only [h', ↓reduceDIte] at hj; omega
            · simp only [h', ↓reduceDIte] at hj; omega⟩)) =
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := by
  intro w
  have hlt_p : ∀ i : Fin r,
      cumBlock f i.val + (f.rowSize i).val < cumBlock f (i.val + 1) ∧
        cumBlock f (i.val + 1) ≤ p := by
    intro i; refine ⟨?_, ?_⟩
    · simp only [cumBlock, dite_eq_left_of_eq_true (eq_true i.isLt), Fin.eta]; omega
    · exact (cumBlock_le_of_le f i.isLt).trans_eq (cumBlock_r f hrp)
  let t : Fin r → Fin p := fun i ↦
    ⟨cumBlock f i.val, by have := (hlt_p i).1; have := (hlt_p i).2; omega⟩
  let u : Fin r → Fin p := fun i ↦
    ⟨cumBlock f i.val + (f.rowSize i).val, lt_of_lt_of_le (hlt_p i).1 (hlt_p i).2⟩
  have hstepR : ∀ k (hk : k < r),
      cumBlock f (k + 1) = cumBlock f k + (rowBlock c f ⟨k, hk⟩).length := fun k hk ↦ by
    simp [cumBlock, hk, length_rowBlock]
  have hstepC : ∀ k (hk : k < r),
      cumBlock f (k + 1) = cumBlock f k + (colBlock c f ⟨k, hk⟩).length := fun k hk ↦ by
    simp [cumBlock, hk, length_colBlock]
  have hcol_sz : ∀ i : Fin r,
      (if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val else p) - ((u i).val + 1) =
        (f.colSize (nextIdx i)).val := fun i ↦ by
    split_ifs with hi
    · have hc := hstepC i.val i.isLt
      simp only [cumBlock, dite_eq_left_of_eq_true (eq_true i.isLt)] at hc
      simp [t, u, cumBlock, i.isLt]; omega
    · have hir : i.val + 1 = r := by have := i.isLt; omega
      have hcr : cumBlock f (i.val + 1) = p := (congrArg (cumBlock f) hir).trans (cumBlock_r f hrp)
      simp only [cumBlock, dite_eq_left_of_eq_true (eq_true i.isLt), Fin.eta] at hcr
      simp [u]; omega
  have hrow_blk : ∀ (i : Fin r) (s : ℕ) (hs : s < (rowBlock c f i).length)
      (hp' : cumBlock f i.val + s < p),
      w.row ⟨cumBlock f i.val + s, hp'⟩ = (rowBlock c f i)[s]'hs := fun i s hs hp' ↦ by
    dsimp only [w, buildAnchoredCycleWalk]
    exact getElem_flatten_ofFn_cum (rowBlock c f) (cumBlock f) rfl hstepR i s hs _
  have hcol_blk : ∀ (i : Fin r) (s : ℕ) (hs : s < (colBlock c f i).length)
      (hp' : cumBlock f i.val + s < p),
      w.col (nextIdx ⟨cumBlock f i.val + s, hp'⟩) = (colBlock c f i)[s]'hs := fun i s hs hp' ↦ by
    rw [build_col_nextIdx_eq]
    exact getElem_flatten_ofFn_cum (colBlock c f) (cumBlock f) rfl hstepC i s hs _
  refine ⟨t, u, by simp [t, cumBlock], fun i ↦ by simp [t, u],
    fun i hi ↦ by have := (hlt_p i).1; simp [t, u]; omega, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [BipartiteClosedWalk.evenEdge_apply]
    have hrt : w.row (t i) = c.row i := by
      simpa [t, rowBlock] using hrow_blk i 0 (by simp [length_rowBlock]) (t i).isLt
    have hct : w.col (t i) = c.col i := by
      by_cases hi0 : i.val = 0
      · have hti0 : t i = ⟨0, Nat.lt_of_lt_of_le hr hrp⟩ := by ext; simp [t, hi0, cumBlock]
        rw [hti0, buildAnchoredCycleWalk_col_zero]; congr 1; exact Fin.ext hi0.symm
      · let j : Fin r := ⟨i.val - 1, by omega⟩
        have hj1 : j.val + 1 = i.val := by dsimp only [j]; omega
        have hj_next : nextIdx j = i := by
          ext; simp only [val_nextIdx, j, Nat.mod_eq_of_lt (by omega : i.val - 1 + 1 < r)]; omega
        have hlen := length_colBlock c f j
        have hstep := hstepC j.val j.isLt
        simp only [Fin.eta] at hstep
        have hidx : cumBlock f j.val + ((colBlock c f j).length - 1) < p := by
          rw [hj1] at hstep; have hti := (t i).isLt; dsimp only [t] at hti; omega
        have heq_t : nextIdx ⟨cumBlock f j.val + ((colBlock c f j).length - 1), hidx⟩ = t i := by
          have hadd : cumBlock f j.val + ((colBlock c f j).length - 1) + 1 = (t i).val := by
            dsimp only [t]; rw [← hj1, hstep]; omega
          exact (nextIdx_eq_add_one _ (by dsimp; rw [hadd]; exact (t i).isLt)).trans (Fin.ext hadd)
        rw [← heq_t, hcol_blk j ((colBlock c f j).length - 1) (by omega) hidx]
        have hlast := List.getLast_eq_getElem (l := colBlock c f j)
          (List.ne_nil_of_length_pos (by rw [hlen]; omega))
        rw [← hlast]; simp_rw [colBlock_eq_colMid_append]
        rw [List.getLast_append_singleton, hj_next]
    rw [hrt, hct]; rfl
  · rw [BipartiteClosedWalk.oddEdge_apply]
    have hru : w.row (u i) = c.row i := by
      have hs : (f.rowSize i).val < (rowBlock c f i).length := by rw [length_rowBlock]; omega
      rw [show u i = ⟨cumBlock f i.val + (f.rowSize i).val, (u i).isLt⟩ from rfl, hrow_blk i _ hs]
      have hrow_def : rowBlock c f i = c.row i ::
          (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
            PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := rfl
      simp_rw [hrow_def, ← List.cons_append]
      rw [List.getElem_append_left (by simp)]
      have hlast := PlanarTree.getLast_cons_rowsFromRow (c.row i) (f.rowTrees i)
      rw [List.getLast_eq_getElem] at hlast
      simpa using hlast
    have hcu : w.col (nextIdx (u i)) = c.col (nextIdx i) := by
      have hs : (f.rowSize i).val < (colBlock c f i).length := by rw [length_colBlock]; omega
      rw [show u i = ⟨cumBlock f i.val + (f.rowSize i).val, (u i).isLt⟩ from rfl, hcol_blk i _ hs]
      simp [colBlock]
    rw [hru, hcu]; rfl
  · refine List.ext_getElem (by simp [t, u]) fun j hj _ ↦ ?_
    rw [List.length_ofFn] at hj; have hj' : j < (f.rowSize i).val := by simpa [t, u] using hj
    have hcum_u : cumBlock f i.val + (f.rowSize i).val < p := (u i).isLt
    rw [List.getElem_ofFn]
    have hrb := hrow_blk i (j + 1) (by rw [length_rowBlock]; omega) (by omega)
    rw [show (⟨(t i).val + 1 + j, by have := (u i).isLt; omega⟩ : Fin p) =
      ⟨cumBlock f i.val + (j + 1), by omega⟩ from by ext; dsimp only [t]; omega, hrb]
    have hrow_def : rowBlock c f i = c.row i ::
        (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
          PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := rfl
    simp_rw [hrow_def]
    rw [List.getElem_cons_succ,
      List.getElem_append_left (by rw [PlanarTree.length_rowsFromRow]; exact hj')]
  · refine List.ext_getElem (by simp [t, u]) fun j hj _ ↦ ?_
    rw [List.length_ofFn] at hj; have hj' : j < (f.rowSize i).val := by simpa [t, u] using hj
    have hcum_u : cumBlock f i.val + (f.rowSize i).val < p := (u i).isLt
    rw [List.getElem_ofFn]
    have hcb := hcol_blk i j (by rw [length_colBlock]; omega) (by omega)
    rw [show (⟨(t i).val + j, by have := (u i).isLt; omega⟩ : Fin p) =
      ⟨cumBlock f i.val + j, by omega⟩ from by ext; dsimp only [t], hcb]
    have hcol_def : colBlock c f i = PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) := rfl
    simp_rw [hcol_def]
    rw [List.getElem_append_left (by rw [PlanarTree.length_colsFromRow]; exact hj')]
  · refine List.ext_getElem (by rw [List.length_ofFn, hcol_sz, PlanarTree.length_rowsFromCol])
      fun j hj _ ↦ ?_
    rw [List.length_ofFn, hcol_sz] at hj; rw [List.getElem_ofFn]
    have hlt_u : (u i).val + 1 + j < p := by
      have hsz := hcol_sz i; split_ifs at hsz with hi
      · have := (t ⟨i.val + 1, hi⟩).isLt; omega
      · omega
    have hlt_c : cumBlock f i.val + ((f.rowSize i).val + j + 1) < p := by
      dsimp only [u] at hlt_u; omega
    have hrb := hrow_blk i ((f.rowSize i).val + j + 1) (by rw [length_rowBlock]; omega) hlt_c
    rw [show (⟨(u i).val + 1 + j, hlt_u⟩ : Fin p) =
      ⟨cumBlock f i.val + ((f.rowSize i).val + j + 1), hlt_c⟩ from by
        ext; dsimp only [u]; omega, hrb]
    have hrow_def : rowBlock c f i = c.row i ::
        (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
          PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := rfl
    simp_rw [hrow_def]
    rw [List.getElem_cons_succ,
      List.getElem_append_right (by rw [PlanarTree.length_rowsFromRow]; omega)]
    simp_rw [PlanarTree.length_rowsFromRow, Nat.add_sub_cancel_left]
  · refine List.ext_getElem (by rw [List.length_ofFn, hcol_sz, PlanarTree.length_colsFromCol])
      fun j hj _ ↦ ?_
    rw [List.length_ofFn, hcol_sz] at hj; rw [List.getElem_ofFn]
    have hlt_u : (u i).val + 1 + j < p := by
      have hsz := hcol_sz i; split_ifs at hsz with hi
      · have := (t ⟨i.val + 1, hi⟩).isLt; omega
      · omega
    have hlt_c : cumBlock f i.val + ((f.rowSize i).val + 1 + j) < p := by
      dsimp only [u] at hlt_u; omega
    have hcb := hcol_blk i ((f.rowSize i).val + 1 + j) (by rw [length_colBlock]; omega) hlt_c
    rw [show (⟨(u i).val + 1 + j, hlt_u⟩ : Fin p) =
      ⟨cumBlock f i.val + ((f.rowSize i).val + 1 + j), hlt_c⟩ from by
        ext; dsimp only [u]; omega, hcb]
    have hcol_def : colBlock c f i = PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) := rfl
    simp_rw [hcol_def]
    rw [List.getElem_append_right (by rw [PlanarTree.length_colsFromRow]; omega)]
    simp_rw [PlanarTree.length_colsFromRow,
      show (f.rowSize i).val + 1 + j - (f.rowSize i).val = j + 1 by omega]
    rw [List.getElem_cons_succ]

/-- Reconstruction criterion: `buildAnchoredCycleWalk hr hrp c f = w` whenever `w` matches the
visit-block slices of `f`. -/
lemma buildAnchoredCycleWalk_eq_of_slices {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (c : BipartiteClosedWalk R C r) (f : CycleTreeForest R C r (p - r))
    (w : BipartiteClosedWalk R C p) (t u : Fin r → Fin p)
    (ht0 : (t ⟨0, hr⟩).val = 0) (htu : ∀ i, (t i).val ≤ (u i).val)
    (hut : ∀ i (hi : i.val + 1 < r), (u i).val < (t ⟨i.val + 1, hi⟩).val)
    (hrow_t : ∀ i, w.row (t i) = c.row i) (hcol_u : ∀ i, w.col (nextIdx (u i)) = c.col (nextIdx i))
    (hrowR : ∀ i, List.ofFn (fun j : Fin ((u i).val - (t i).val) ↦
      w.row ⟨(t i).val + 1 + j.val, by have := (u i).isLt; omega⟩) =
        PlanarTree.rowsFromRow (c.row i) (f.rowTrees i))
    (hcolR : ∀ i, List.ofFn (fun j : Fin ((u i).val - (t i).val) ↦
      w.col (nextIdx ⟨(t i).val + j.val, by have := (u i).isLt; omega⟩)) =
        PlanarTree.colsFromRow (c.row i) (f.rowTrees i))
    (hrowC : ∀ i, List.ofFn (fun j : Fin ((if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val
      else p) - ((u i).val + 1)) ↦
        w.row ⟨(u i).val + 1 + j.val, by
          have hj := j.isLt; by_cases h' : i.val + 1 < r
          · have := (t ⟨i.val + 1, h'⟩).isLt; simp only [h', ↓reduceDIte] at hj; omega
          · simp only [h', ↓reduceDIte] at hj; omega⟩) =
        PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)))
    (hcolC : ∀ i, List.ofFn (fun j : Fin ((if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val
      else p) - ((u i).val + 1)) ↦
        w.col (nextIdx ⟨(u i).val + 1 + j.val, by
          have hj := j.isLt; by_cases h' : i.val + 1 < r
          · have := (t ⟨i.val + 1, h'⟩).isLt; simp only [h', ↓reduceDIte] at hj; omega
          · simp only [h', ↓reduceDIte] at hj; omega⟩)) =
        PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) :
    buildAnchoredCycleWalk hr hrp c f = w := by
  let cut : ℕ → ℕ := fun k ↦ if hk : k < r then (t ⟨k, hk⟩).val else p
  have hcut0 : cut 0 = 0 := by
    have h0 : 0 < r := hr
    simp only [cut, dite_eq_left_of_eq_true (eq_true h0)]; exact ht0
  have hcutr : cut r = p := by simp [cut]
  have hcutm : ∀ i < r, cut i ≤ cut (i + 1) := fun i hi ↦ by
    simp only [cut, dite_eq_left_of_eq_true (eq_true hi)]
    split_ifs with hi1
    · exact le_of_lt (lt_of_le_of_lt (htu ⟨i, hi⟩) (hut ⟨i, hi⟩ hi1))
    · exact le_of_lt (t ⟨i, hi⟩).isLt
  have hlenR : ∀ i : Fin r, (u i).val - (t i).val = (f.rowSize i).val := fun i ↦ by
    simpa using congrArg List.length (hrowR i)
  have hlenC : ∀ i : Fin r,
      (if hi : i.val + 1 < r then (t ⟨i.val + 1, hi⟩).val else p) - ((u i).val + 1) =
        (f.colSize (nextIdx i)).val := fun i ↦ by
    simpa using congrArg List.length (hrowC i)
  have hrow_blocks : List.ofFn w.row = (List.ofFn (rowBlock c f)).flatten := by
    rw [ofFn_eq_flatten_cut w.row r cut hcut0 hcutr hcutm]; congr 1
    refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
    rw [List.length_ofFn] at hidx; let i : Fin r := ⟨idx, hidx⟩
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hi_le : cut i.val ≤ (u i).val := by simp [cut, i.isLt, htu i]
    have hu_lt : (u i).val + 1 ≤ cut (i.val + 1) := by
      simp only [cut]; split_ifs with hi1 <;> [exact hut i hi1; exact (u i).isLt]
    have hlen_i : (List.ofFn fun j : Fin (cut (i.val + 1) - cut i.val) ↦
        w.row ⟨cut i.val + j.val, by
          have := j.isLt
          have hcb : cut (i.val + 1) ≤ p := by
            dsimp only [cut]; split_ifs with hi1
            · exact (t ⟨i.val + 1, hi1⟩).isLt.le
            · exact le_rfl
          omega⟩).length =
        (rowBlock c f i).length := by
      rw [List.length_ofFn, length_rowBlock, ← hlenR i, ← hlenC i]
      dsimp only [cut]
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
      by_cases hi1 : i.val + 1 < r
      · have h1 := htu i; have h2 := hut i hi1; simp only [hi1, ↓reduceDIte]; omega
      · have h1 := htu i; have h2 := (u i).isLt; simp only [hi1, ↓reduceDIte]; omega
    refine List.ext_getElem hlen_i fun s hs _ ↦ ?_
    rw [List.length_ofFn] at hs; rw [List.getElem_ofFn]
    change w.row ⟨cut i.val + s, _⟩ = (rowBlock c f i)[s]
    have hrow_def : rowBlock c f i = c.row i ::
        (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i) ++
          PlanarTree.rowsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i))) := rfl
    by_cases hs0 : s = 0
    · subst hs0; simp only [add_zero, rowBlock, List.getElem_cons_zero]
      have hidx_t :
          (⟨cut i.val, by have := (t i).isLt; simp [cut, i.isLt, this]⟩ : Fin p) = t i := by
        ext; simp [cut, i.isLt]
      rw [hidx_t, hrow_t i]
    · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      by_cases hs1 : s' + 1 ≤ (u i).val - (t i).val
      · have hs' : s' < (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i)).length := by
          rw [PlanarTree.length_rowsFromRow, ← hlenR i]; omega
        simp_rw [hrow_def]
        rw [List.getElem_cons_succ, List.getElem_append_left hs']
        simp_rw [← hrowR i]
        rw [List.getElem_ofFn]
        exact congrArg w.row (Fin.ext (by simp [cut, i.isLt]; omega))
      · have hs' : (PlanarTree.rowsFromRow (c.row i) (f.rowTrees i)).length ≤ s' := by
          rw [PlanarTree.length_rowsFromRow, ← hlenR i]; omega
        simp_rw [hrow_def]
        rw [List.getElem_cons_succ, List.getElem_append_right hs']
        simp_rw [← hrowC i]
        rw [List.getElem_ofFn]
        exact congrArg w.row (Fin.ext (by
          simp only [PlanarTree.length_rowsFromRow, ← hlenR i, cut, i.isLt, ↓reduceDIte, Fin.eta]
          have := htu i; omega))
  have hcol_blocks : List.ofFn (fun s : Fin p ↦ w.col (nextIdx s)) =
      (List.ofFn (colBlock c f)).flatten := by
    rw [ofFn_eq_flatten_cut (fun s : Fin p ↦ w.col (nextIdx s)) r cut hcut0 hcutr hcutm]; congr 1
    refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
    rw [List.length_ofFn] at hidx; let i : Fin r := ⟨idx, hidx⟩
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hi_le : cut i.val ≤ (u i).val := by simp [cut, i.isLt, htu i]
    have hu_lt : (u i).val + 1 ≤ cut (i.val + 1) := by
      simp only [cut]; split_ifs with hi1 <;> [exact hut i hi1; exact (u i).isLt]
    have hlen_i : (List.ofFn fun j : Fin (cut (i.val + 1) - cut i.val) ↦
        w.col (nextIdx ⟨cut i.val + j.val, by
          have := j.isLt
          have hcb : cut (i.val + 1) ≤ p := by
            dsimp only [cut]; split_ifs with hi1
            · exact (t ⟨i.val + 1, hi1⟩).isLt.le
            · exact le_rfl
          omega⟩)).length =
        (colBlock c f i).length := by
      rw [List.length_ofFn, length_colBlock, ← hlenR i, ← hlenC i]
      dsimp only [cut]
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
      by_cases hi1 : i.val + 1 < r
      · have h1 := htu i; have h2 := hut i hi1; simp only [hi1, ↓reduceDIte]; omega
      · have h1 := htu i; have h2 := (u i).isLt; simp only [hi1, ↓reduceDIte]; omega
    refine List.ext_getElem hlen_i fun s hs _ ↦ ?_
    rw [List.length_ofFn] at hs; rw [List.getElem_ofFn]
    change w.col (nextIdx ⟨cut i.val + s, _⟩) = (colBlock c f i)[s]
    have hcol_def : colBlock c f i = PlanarTree.colsFromRow (c.row i) (f.rowTrees i) ++
        c.col (nextIdx i) ::
          PlanarTree.colsFromCol (c.col (nextIdx i)) (f.colTrees (nextIdx i)) := rfl
    by_cases hs1 : s < (u i).val - (t i).val
    · have hs' : s < (PlanarTree.colsFromRow (c.row i) (f.rowTrees i)).length := by
        rw [PlanarTree.length_colsFromRow, ← hlenR i]; omega
      simp_rw [hcol_def]
      rw [List.getElem_append_left hs']
      simp_rw [← hcolR i]
      rw [List.getElem_ofFn]
      exact congrArg (fun k ↦ w.col (nextIdx k)) (Fin.ext (by simp [cut, i.isLt]))
    · by_cases hs_eq : s = (u i).val - (t i).val
      · subst hs_eq
        have hs' : (PlanarTree.colsFromRow (c.row i) (f.rowTrees i)).length ≤
            (u i).val - (t i).val := by
          rw [PlanarTree.length_colsFromRow, ← hlenR i]
        simp_rw [hcol_def]
        rw [List.getElem_append_right hs']
        simp_rw [PlanarTree.length_colsFromRow, ← hlenR i, Nat.sub_self]
        rw [List.getElem_cons_zero]
        have hidx_u : (⟨cut i.val + ((u i).val - (t i).val), by
            have := (u i).isLt; simp [cut, i.isLt, htu i]⟩ : Fin p) = u i := by
          ext; dsimp only [cut]
          simp only [i.isLt, ↓reduceDIte, Fin.eta]; have := htu i; omega
        rw [hidx_u, hcol_u i]
      · have hs' : (PlanarTree.colsFromRow (c.row i) (f.rowTrees i)).length ≤ s := by
          rw [PlanarTree.length_colsFromRow, ← hlenR i]; omega
        simp_rw [hcol_def]
        rw [List.getElem_append_right hs']
        simp_rw [PlanarTree.length_colsFromRow, ← hlenR i]
        let k := s - ((u i).val - (t i).val) - 1
        have hsub : s - ((u i).val - (t i).val) = k + 1 := by dsimp only [k]; omega
        simp_rw [hsub]
        rw [List.getElem_cons_succ]
        simp_rw [← hcolC i]
        rw [List.getElem_ofFn]
        exact congrArg (fun m ↦ w.col (nextIdx m)) (Fin.ext (by
          dsimp only [k, cut]; simp only [i.isLt, ↓reduceDIte, Fin.eta]; have := htu i; omega))
  ext s
  · have hget := congrArg (fun l : List R ↦ l[s.val]?) hrow_blocks
    simp only [List.getElem?_ofFn, s.isLt, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem
      (by rw [length_flatten_blocks hrp f _ (length_rowBlock c f)]; exact s.isLt)] at hget
    exact Option.some.inj hget.symm
  · obtain ⟨s', rfl⟩ := (nextIdxEquiv p).surjective s
    have hget := congrArg (fun l : List C ↦ l[s'.val]?) hcol_blocks
    simp only [List.getElem?_ofFn, s'.isLt, ↓reduceDIte] at hget
    rw [List.getElem?_eq_getElem
      (by rw [length_flatten_blocks hrp f _ (length_colBlock c f)]; exact s'.isLt)] at hget
    exact (build_col_nextIdx_eq hr hrp c f s').trans (Option.some.inj hget.symm)

end AnchoredCycleAssembly

section CycleVisitIndices

variable {R C : Type*}

private lemma c_forward_walk {r : ℕ} (hr : 1 ≤ r)
    (c : BipartiteClosedWalk R C r) (E : Finset (R × C)) :
    ∀ m : ℕ, (hm : m < r) →
      (∀ j (hj : j < m), c.oddEdge ⟨j, lt_trans hj hm⟩ ∈ E) →
      (∀ j (_ : 0 < j) (hjm : j ≤ m), c.evenEdge ⟨j, lt_of_le_of_lt hjm hm⟩ ∈ E) →
      (bipartiteEdgeGraph E).Reachable (Sum.inl (c.row ⟨0, hr⟩)) (Sum.inl (c.row ⟨m, hm⟩))
  | 0, _, _, _ => Reachable.rfl
  | k + 1, hk, hodd, heven => by
    have ih := c_forward_walk hr c E k (by omega) (fun j hj ↦ hodd j (by omega))
      (fun j hj1 hj2 ↦ heven j hj1 (by omega))
    have h1 : (bipartiteEdgeGraph E).Adj (Sum.inl (c.row ⟨k, by omega⟩))
        (Sum.inr (c.col ⟨k + 1, hk⟩)) := by
      have hn : nextIdx (⟨k, by omega⟩ : Fin r) = ⟨k + 1, hk⟩ := nextIdx_eq_add_one _ hk
      rw [← hn, bipartiteEdgeGraph_adj_inl_inr]; exact hodd k (Nat.lt_succ_self k)
    have h2 : (bipartiteEdgeGraph E).Adj (Sum.inr (c.col ⟨k + 1, hk⟩))
        (Sum.inl (c.row ⟨k + 1, hk⟩)) := by
      rw [bipartiteEdgeGraph_adj_inr_inl]; exact heven (k + 1) (Nat.succ_pos k) le_rfl
    exact ih.trans (h1.reachable.trans h2.reachable)

private lemma c_backward_walk {r : ℕ} (hr : 1 ≤ r)
    (c : BipartiteClosedWalk R C r) (E : Finset (R × C)) :
    ∀ d k : ℕ, (hk : k < r) → k + d = r - 1 →
      (∀ j (_ : k < j) (hjr : j < r), c.oddEdge ⟨j, hjr⟩ ∈ E) →
      (∀ j (_ : k < j) (hjr : j < r), c.evenEdge ⟨j, hjr⟩ ∈ E) →
      (bipartiteEdgeGraph E).Reachable (Sum.inr (c.col ⟨0, hr⟩))
        (Sum.inr (c.col (nextIdx ⟨k, hk⟩)))
  | 0, k, hk, hd, _, _ => by
    have htop : k + 1 = r := by omega
    rw [nextIdx_eq_zero ⟨k, hk⟩ htop]
  | d + 1, k, hk, hd, hodd, heven => by
    have hk1 : k + 1 < r := by omega
    have ih := c_backward_walk hr c E d (k + 1) hk1 (by omega)
      (fun j hj1 hj2 ↦ hodd j (by omega) hj2) (fun j hj1 hj2 ↦ heven j (by omega) hj2)
    have h1 : (bipartiteEdgeGraph E).Adj (Sum.inr (c.col (nextIdx ⟨k + 1, hk1⟩)))
        (Sum.inl (c.row ⟨k + 1, hk1⟩)) := by
      rw [bipartiteEdgeGraph_adj_inr_inl]; exact hodd (k + 1) (Nat.lt_succ_self k) hk1
    have h2 : (bipartiteEdgeGraph E).Adj (Sum.inl (c.row ⟨k + 1, hk1⟩))
        (Sum.inr (c.col ⟨k + 1, hk1⟩)) := by
      rw [bipartiteEdgeGraph_adj_inl_inr]; exact heven (k + 1) (Nat.lt_succ_self k) hk1
    rw [nextIdx_eq_add_one ⟨k, hk⟩ hk1]
    exact ih.trans (h1.reachable.trans h2.reachable)

/-- For an anchored leading cycle walk on `r ≥ 2`, erasing `c.evenEdge 0` leaves a spanning tree
on `w.vertexFinset`. -/
lemma tree_of_isAnchoredLeadingCycleWalk [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr2 : 2 ≤ r) (c : BipartiteClosedWalk R C r) (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) {w : BipartiteClosedWalk R C p}
    (hw : IsAnchoredLeadingCycleWalk c w) :
    ((bipartiteEdgeGraph (w.edgeFinset.erase (c.evenEdge ⟨0, by omega⟩))).induce
      (w.vertexFinset : Set (R ⊕ C))).IsTree := by
  rcases (isLeadingCycleWalk_def c w).mp hw.1 with
    ⟨hr, hrp, hcE, hmult_c, hmult_out, hcardV, _⟩
  have hp : 0 < p := by omega
  let e₀ := c.evenEdge ⟨0, hr⟩
  have he₀_w : e₀ ∈ w.edgeFinset := hcE (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)
  have hsum : 2 * r + 2 * (w.edgeFinset.card - 2 * r) ≤ 2 * p := by
    have hc_card : c.edgeFinset.card = 2 * r := c.card_edgeFinset_of_injective hr2 hrow hcol
    rw [← w.sum_edgeMult_eq, ← Finset.sum_sdiff hcE]
    have h1 : ∑ e ∈ c.edgeFinset, w.edgeMult e = 2 * r := by
      rw [Finset.sum_congr rfl fun e he ↦ by rw [hmult_c e he, ite_eq_right (by omega : r ≠ 1)],
        Finset.sum_const, smul_eq_mul, mul_one, hc_card]
    have h2 : 2 * (w.edgeFinset.card - 2 * r) ≤
        ∑ e ∈ w.edgeFinset \ c.edgeFinset, w.edgeMult e := by
      have hs := Finset.card_sdiff_of_subset hcE; rw [hc_card] at hs
      calc 2 * (w.edgeFinset.card - 2 * r) = ∑ _e ∈ w.edgeFinset \ c.edgeFinset, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, hs]
        _ ≤ ∑ e ∈ w.edgeFinset \ c.edgeFinset, w.edgeMult e :=
            Finset.sum_le_sum fun e he ↦ hmult_out e (Finset.mem_sdiff.mp he).1
              (Finset.mem_sdiff.mp he).2
    omega
  have hEV : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hconnW := w.connected_induce_vertexFinset hp
  have hreach_e₀ : (bipartiteEdgeGraph (w.edgeFinset.erase e₀)).Reachable
      (Sum.inl e₀.1) (Sum.inr e₀.2) :=
    (BipartiteClosedWalk.reachable_erase_evenEdge_zero_of_injective hr2 hrow hcol).mono
      (bipartiteEdgeGraph_mono (Finset.erase_subset_erase e₀ hcE))
  have hnot_b : ¬ ((bipartiteEdgeGraph w.edgeFinset).induce
      (w.vertexFinset : Set (R ⊕ C))).IsBridge
      s(⟨Sum.inl e₀.1, hEV (inl_mem_edgeEndpoints he₀_w)⟩,
        ⟨Sum.inr e₀.2, hEV (inr_mem_edgeEndpoints he₀_w)⟩) := by
    rw [isBridge_induce_bipartiteEdgeGraph_iff hEV he₀_w]; push Not; exact hreach_e₀
  have hne : Nonempty ↥(w.vertexFinset : Set (R ⊕ C)) := hconnW.nonempty
  have hconnT := hconnW.preconnected.connected_deleteEdges_of_not_isBridge hnot_b
  rw [induce_deleteEdges_bipartiteEdgeGraph hEV he₀_w] at hconnT
  have hEVT : edgeEndpoints (w.edgeFinset.erase e₀) ⊆ w.vertexFinset :=
    (edgeEndpoints_mono (Finset.erase_subset e₀ _)).trans hEV
  have hleV := card_le_card_edgeFinset_add_one_of_connected hEVT hconnT
  rw [Finset.card_erase_of_mem he₀_w] at hleV
  exact isTree_induce_bipartiteEdgeGraph_of_card_eq hEVT hconnT
    (by rw [Finset.card_erase_of_mem he₀_w]; omega)

private lemma walk_unique_cut [DecidableEq R] [DecidableEq C] {p : ℕ} (hp : 0 < p)
    (w : BipartiteClosedWalk R C p) {T : Finset (R × C)} (hT : T ⊆ w.edgeFinset)
    (e₀ e : R × C) (hTe₀ : T = w.edgeFinset.erase e₀)
    (htree : ((bipartiteEdgeGraph T).induce (w.vertexFinset : Set (R ⊕ C))).IsTree)
    (heT : e ∈ T) (he_mult : w.edgeMult e = 1) (he₀_mult : w.edgeMult e₀ = 1)
    (hw0 : w.evenEdge ⟨0, hp⟩ = e₀) :
    let A : R ⊕ C → Prop := fun v ↦ (bipartiteEdgeGraph (T.erase e)).Reachable (Sum.inl e.1) v
    (¬ A (Sum.inl (w.row ⟨0, hp⟩)) → A (Sum.inr (w.col ⟨0, hp⟩)) →
      ∃ t : Fin p, 0 < t.val ∧ w.evenEdge t = e ∧
        (∀ s : Fin p, A (Sum.inl (w.row s)) ↔ t.val ≤ s.val) ∧
        (∀ s : Fin p, 0 < s.val → (A (Sum.inr (w.col s)) ↔ t.val < s.val))) ∧
    (A (Sum.inl (w.row ⟨0, hp⟩)) → ¬ A (Sum.inr (w.col ⟨0, hp⟩)) →
      ∃ u : Fin p, w.oddEdge u = e ∧
        (∀ s : Fin p, A (Sum.inl (w.row s)) ↔ s.val ≤ u.val) ∧
        (∀ s : Fin p, A (Sum.inr (w.col (nextIdx s))) ↔ s.val < u.val)) := by
  intro A
  have hEV : edgeEndpoints T ⊆ w.vertexFinset := by
    rw [← edgeEndpoints_edgeFinset w]; exact edgeEndpoints_mono hT
  have hAin : A (Sum.inl e.1) := Reachable.rfl
  have hne0 : e ≠ e₀ := by subst hTe₀; exact (Finset.mem_erase.mp heT).1
  have he_sum : (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e).card +
      (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e).card = 1 := by
    rw [← w.edgeMult_def, he_mult]
  have he₀_odd_none : ∀ s : Fin p, w.oddEdge s ≠ e₀ := fun s hs ↦ by
    have h1 : 1 ≤ (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card :=
      Finset.card_pos.mpr ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
    have h2 : 1 ≤ (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e₀).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    have hm := w.edgeMult_def e₀; omega
  have he₀_even_none : ∀ s : Fin p, 0 < s.val → w.evenEdge s ≠ e₀ := fun s hs0 hs ↦ by
    have hne : s ≠ ⟨0, hp⟩ := fun h ↦ by simp [h] at hs0
    have h2 : 2 ≤ (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e₀).card :=
      Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
        ⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩, hne⟩)
    have hm := w.edgeMult_def e₀; omega
  have hstep_compat : ∀ {u v : R ⊕ C} {e' : R × C}, e' ∈ T → e' ≠ e →
      ((u = Sum.inl e'.1 ∧ v = Sum.inr e'.2) ∨ (u = Sum.inr e'.2 ∧ v = Sum.inl e'.1)) →
      (A u ↔ A v) := fun {u v e'} he' hne' huv ↦ by
    have hadj : (bipartiteEdgeGraph (T.erase e)).Adj u v :=
      ⟨e'.1, e'.2, Finset.mem_erase.mpr ⟨hne', he'⟩, huv⟩
    exact ⟨fun hu ↦ hu.trans hadj.reachable, fun hv ↦ hv.trans hadj.symm.reachable⟩
  let seq : ℕ → R ⊕ C := fun k ↦
    if hk : k < 2 * p then
      if hpar : k % 2 = 0 then Sum.inl (w.row ⟨k / 2, by omega⟩)
      else if h1 : k + 1 < 2 * p then Sum.inr (w.col ⟨k / 2 + 1, by omega⟩)
      else Sum.inr (w.col ⟨0, hp⟩)
    else Sum.inr (w.col ⟨0, hp⟩)
  let stepE : ℕ → R × C := fun k ↦
    if hk : k + 1 < 2 * p then
      if hpar : k % 2 = 0 then w.oddEdge ⟨k / 2, by omega⟩
      else w.evenEdge ⟨k / 2 + 1, by omega⟩
    else e₀
  have hseq_compat : ∀ k, k + 1 < 2 * p → stepE k ≠ e → (A (seq k) ↔ A (seq (k + 1))) := by
    intro k hk hne
    have hmemT : stepE k ∈ T := by
      rw [hTe₀, Finset.mem_erase]
      dsimp only [stepE]; rw [dite_eq_left_of_eq_true (eq_true hk)]
      split_ifs with hpar
      · exact ⟨he₀_odd_none _, w.oddEdge_mem_edgeFinset _⟩
      · exact ⟨he₀_even_none _ (Nat.succ_pos _), w.evenEdge_mem_edgeFinset _⟩
    by_cases hpar : k % 2 = 0
    · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
      have hstep_eq : stepE k = w.oddEdge ⟨k / 2, by omega⟩ := by
        simp only [stepE, dite_eq_left_of_eq_true (eq_true hk),
          dite_eq_left_of_eq_true (eq_true hpar)]
      by_cases hk2 : k + 2 < 2 * p
      · have hn : nextIdx (⟨k / 2, by omega⟩ : Fin p) = ⟨(k + 1) / 2 + 1, by omega⟩ :=
          (nextIdx_eq_add_one _ (by dsimp; omega)).trans (Fin.ext (by dsimp; omega))
        refine hstep_compat hmemT hne (Or.inl ⟨?_, ?_⟩)
        · dsimp only [seq]
          rw [dite_eq_left_of_eq_true (eq_true (by omega : k < 2 * p)),
            dite_eq_left_of_eq_true (eq_true hpar), hstep_eq]
          rfl
        · dsimp only [seq]
          rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hpar1),
            dite_eq_left_of_eq_true (eq_true hk2), hstep_eq, BipartiteClosedWalk.oddEdge_apply, hn]
      · have hn : nextIdx (⟨k / 2, by omega⟩ : Fin p) = ⟨0, hp⟩ :=
          nextIdx_eq_zero _ (by dsimp; omega)
        refine hstep_compat hmemT hne (Or.inl ⟨?_, ?_⟩)
        · dsimp only [seq]
          rw [dite_eq_left_of_eq_true (eq_true (by omega : k < 2 * p)),
            dite_eq_left_of_eq_true (eq_true hpar), hstep_eq]
          rfl
        · dsimp only [seq]
          rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hpar1),
            dite_eq_right_of_eq_false (eq_false hk2), hstep_eq,
            BipartiteClosedWalk.oddEdge_apply, hn]
    · have hpar1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      have hstep_eq : stepE k = w.evenEdge ⟨k / 2 + 1, by omega⟩ := by
        simp only [stepE, dite_eq_left_of_eq_true (eq_true hk),
          dite_eq_right_of_eq_false (eq_false hpar)]
      refine hstep_compat hmemT hne (Or.inr ⟨?_, ?_⟩)
      · dsimp only [seq]
        rw [dite_eq_left_of_eq_true (eq_true (by omega : k < 2 * p)),
          dite_eq_right_of_eq_false (eq_false hpar), dite_eq_left_of_eq_true (eq_true hk),
          hstep_eq]
        rfl
      · dsimp only [seq]
        rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hpar1),
          hstep_eq, BipartiteClosedWalk.evenEdge_apply]
        congr 2; exact Fin.ext hdiv
  have hex_uniq : ∃! k : ℕ, k + 1 < 2 * p ∧ stepE k = e := by
    rcases Nat.eq_zero_or_pos (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e).card
      with h0 | hpos
    · have h1 : (Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
      have hue_mem : u ∈ Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e := by
        rw [hu]; exact Finset.mem_singleton_self u
      have hue : w.oddEdge u = e := (Finset.mem_filter.mp hue_mem).2
      refine ⟨2 * u.val, ⟨by have := u.isLt; omega, ?_⟩, fun k ⟨hk, hke⟩ ↦ ?_⟩
      · have hk_u : 2 * u.val + 1 < 2 * p := by have := u.isLt; omega
        have hpar_u : (2 * u.val) % 2 = 0 := by omega
        dsimp only [stepE]
        rw [dite_eq_left_of_eq_true (eq_true hk_u), dite_eq_left_of_eq_true (eq_true hpar_u)]
        rw [show (⟨(2 * u.val) / 2, by omega⟩ : Fin p) = u from Fin.ext (by dsimp; omega)]
        exact hue
      · dsimp only [stepE] at hke; rw [dite_eq_left_of_eq_true (eq_true hk)] at hke
        split_ifs at hke with hpar
        · have hmem : (⟨k / 2, by omega⟩ : Fin p) ∈ ({u} : Finset (Fin p)) :=
            hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩
          have hku : k / 2 = u.val := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          omega
        · have hm : (⟨k / 2 + 1, by omega⟩ : Fin p) ∈
              Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩
          have hpc := Finset.card_pos.mpr ⟨_, hm⟩; omega
    · have h1 : (Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨t, ht⟩
      have hte_mem : t ∈ Finset.univ.filter fun t : Fin p ↦ w.evenEdge t = e := by
        rw [ht]; exact Finset.mem_singleton_self t
      have hte : w.evenEdge t = e := (Finset.mem_filter.mp hte_mem).2
      have ht0 : 0 < t.val := by
        by_contra h0; have htz : t = ⟨0, hp⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        rw [htz, hw0] at hte; exact hne0 hte.symm
      refine ⟨2 * t.val - 1, ⟨by have := t.isLt; omega, ?_⟩, fun k ⟨hk, hke⟩ ↦ ?_⟩
      · have hk1 : 2 * t.val - 1 + 1 < 2 * p := by have := t.isLt; omega
        have hmod : (2 * t.val - 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * t.val - 1) / 2 + 1 = t.val := by omega
        dsimp only [stepE]
        rw [dite_eq_left_of_eq_true (eq_true hk1), dite_eq_right_of_eq_false (eq_false hmod)]
        simpa [show (⟨(2 * t.val - 1) / 2 + 1, by omega⟩ : Fin p) = t from Fin.ext hdiv] using hte
      · dsimp only [stepE] at hke; rw [dite_eq_left_of_eq_true (eq_true hk)] at hke
        split_ifs at hke with hpar
        · have hm : (⟨k / 2, by omega⟩ : Fin p) ∈
              Finset.univ.filter fun t : Fin p ↦ w.oddEdge t = e :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩
          have hpc := Finset.card_pos.mpr ⟨_, hm⟩; omega
        · have hmem : (⟨k / 2 + 1, by omega⟩ : Fin p) ∈ ({t} : Finset (Fin p)) :=
            ht ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩
          have hkt : k / 2 + 1 = t.val := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          omega
  obtain ⟨k₀, ⟨hk₀, hk₀e⟩, hk₀u⟩ := hex_uniq
  have hconst_lo : ∀ k ≤ k₀, (A (seq k) ↔ A (seq 0)) := fun k hk ↦ by
    induction k with
    | zero => exact Iff.rfl
    | succ m ih =>
      have hne : stepE m ≠ e := fun h ↦ by have := hk₀u m ⟨by omega, h⟩; omega
      exact (hseq_compat m (by omega) hne).symm.trans (ih (by omega))
  have hconst_hi : ∀ k, k₀ < k → k < 2 * p → (A (seq k) ↔ A (seq (2 * p - 1))) := fun k hk1 hk2 ↦ by
    have hdiff : ∀ d k, k₀ < k → k < 2 * p → k + d = 2 * p - 1 →
        (A (seq k) ↔ A (seq (2 * p - 1))) := by
      intro d; induction d with
      | zero => intro k _ _ hd; rw [Nat.add_zero] at hd; rw [hd]
      | succ d ih =>
        intro k hk1' hk2' hd
        have hne : stepE k ≠ e := fun h ↦ by have := hk₀u k ⟨by omega, h⟩; omega
        exact (hseq_compat k (by omega) hne).trans (ih (k + 1) (by omega) (by omega) (by omega))
    exact hdiff (2 * p - 1 - k) k hk1 hk2 (by omega)
  have hseq0 : seq 0 = Sum.inl (w.row ⟨0, hp⟩) := by simp [seq, hp]
  have hseq_end : seq (2 * p - 1) = Sum.inr (w.col ⟨0, hp⟩) := by
    have hmod : (2 * p - 1) % 2 ≠ 0 := by omega
    have hnot : ¬ (2 * p - 1 + 1 < 2 * p) := by omega
    simp [seq, hmod, hnot]
  have hseq_row : ∀ s : Fin p, seq (2 * s.val) = Sum.inl (w.row s) := fun s ↦ by
    have hs := s.isLt; simp [seq, show 2 * s.val < 2 * p by omega]
  have hseq_col : ∀ s : Fin p, 0 < s.val → seq (2 * s.val - 1) = Sum.inr (w.col s) := fun s hs ↦ by
    have hs2 := s.isLt
    have h1 : 2 * s.val - 1 < 2 * p := by omega
    have h2 : (2 * s.val - 1) % 2 ≠ 0 := by omega
    have h3 : 2 * s.val - 1 + 1 < 2 * p := by omega
    have h4 : (2 * s.val - 1) / 2 + 1 = s.val := by omega
    simp [seq, h1, h2, h3, h4]
  constructor
  · intro hnA0 hAend
    have hk₀_odd : k₀ % 2 ≠ 0 := by
      intro hev
      have h1 : A (seq k₀) := by
        dsimp only [seq]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        simp only [hev, ↓reduceDIte]
        dsimp only [stepE] at hk₀e
        rw [dite_eq_left_of_eq_true (eq_true hk₀)] at hk₀e; simp only [hev, ↓reduceDIte] at hk₀e
        have hrw : w.row ⟨k₀ / 2, by omega⟩ = e.1 := congrArg Prod.fst hk₀e
        rw [hrw]
      rw [← hseq0] at hnA0
      exact hnA0 ((hconst_lo k₀ le_rfl).mp h1)
    let t : Fin p := ⟨k₀ / 2 + 1, by omega⟩
    have hte : w.evenEdge t = e := by
      dsimp only [stepE] at hk₀e
      rw [dite_eq_left_of_eq_true (eq_true hk₀)] at hk₀e
      simp only [hk₀_odd, ↓reduceDIte] at hk₀e; exact hk₀e
    refine ⟨t, Nat.succ_pos _, hte, fun s ↦ ?_, fun s hs0 ↦ ?_⟩
    · rw [← hseq_row s]
      by_cases hts : t.val ≤ s.val
      · exact (hconst_hi (2 * s.val) (by simp [t] at hts; omega) (by have := s.isLt; omega)).trans
          (by rw [hseq_end]; exact iff_of_true hAend hts)
      · exact (hconst_lo (2 * s.val) (by simp [t] at hts; omega)).trans
          (by rw [hseq0]; exact iff_of_false hnA0 hts)
    · rw [← hseq_col s hs0]
      by_cases hts : t.val < s.val
      · exact (hconst_hi (2 * s.val - 1) (by simp [t] at hts; omega)
            (by have := s.isLt; omega)).trans
          (by rw [hseq_end]; exact iff_of_true hAend hts)
      · exact (hconst_lo (2 * s.val - 1) (by simp [t] at hts; omega)).trans
          (by rw [hseq0]; exact iff_of_false hnA0 hts)
  · intro hA0 hnAend
    have hk₀_even : k₀ % 2 = 0 := by
      by_contra hodd
      have h1 : A (seq (k₀ + 1)) := by
        dsimp only [seq]; rw [dite_eq_left_of_eq_true (eq_true hk₀)]
        have hpar1 : (k₀ + 1) % 2 = 0 := by omega
        simp only [hpar1, ↓reduceDIte]
        dsimp only [stepE] at hk₀e
        rw [dite_eq_left_of_eq_true (eq_true hk₀)] at hk₀e
        simp only [hodd, ↓reduceDIte] at hk₀e
        have hrw : w.row ⟨k₀ / 2 + 1, by omega⟩ = e.1 := congrArg Prod.fst hk₀e
        have hdiv : (k₀ + 1) / 2 = k₀ / 2 + 1 := by omega
        have hrw' : w.row ⟨(k₀ + 1) / 2, by omega⟩ = e.1 :=
          (congrArg w.row (Fin.ext hdiv)).trans hrw
        rw [hrw']
      rw [← hseq_end] at hnAend
      exact hnAend ((hconst_hi (k₀ + 1) (Nat.lt_succ_self k₀) hk₀).mp h1)
    let u : Fin p := ⟨k₀ / 2, by omega⟩
    have hue : w.oddEdge u = e := by
      dsimp only [stepE] at hk₀e
      rw [dite_eq_left_of_eq_true (eq_true hk₀)] at hk₀e
      simp only [hk₀_even, ↓reduceDIte] at hk₀e; exact hk₀e
    refine ⟨u, hue, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [← hseq_row s]
      by_cases hsu : s.val ≤ u.val
      · exact (hconst_lo (2 * s.val) (by simp [u] at hsu; omega)).trans
          (by rw [hseq0]; exact iff_of_true hA0 hsu)
      · exact (hconst_hi (2 * s.val) (by simp [u] at hsu; omega) (by have := s.isLt; omega)).trans
          (by rw [hseq_end]; exact iff_of_false hnAend hsu)
    · by_cases hs_top : s.val + 1 < p
      · rw [nextIdx_eq_add_one s hs_top, ← hseq_col ⟨s.val + 1, hs_top⟩ (Nat.succ_pos _)]
        by_cases hsu : s.val < u.val
        · exact (hconst_lo _ (by dsimp only; simp only [u] at hsu; omega)).trans
            (by rw [hseq0]; exact iff_of_true hA0 hsu)
        · exact (hconst_hi _ (by dsimp only; simp only [u] at hsu; omega)
              (by dsimp only; omega)).trans
            (by rw [hseq_end]; exact iff_of_false hnAend hsu)
      · have htop : s.val + 1 = p := by have := s.isLt; omega
        rw [nextIdx_eq_zero s htop]
        have hnot : ¬ s.val < u.val := by have := u.isLt; omega
        exact iff_of_false hnAend hnot

/-- Unique monotone visit indices `0 = t₀ ≤ u₀ < t₁ ≤ u₁ < ⋯ ≤ u_{r-1} < p` where an anchored
leading cycle walk traverses the `2 * r` directed steps of `c`. -/
lemma cycleVisitIndices_of_isAnchored [DecidableEq R] [DecidableEq C] {p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (c : BipartiteClosedWalk R C r)
    (hrow : Function.Injective c.row) (hcol : Function.Injective c.col)
    {w : BipartiteClosedWalk R C p} (hw : IsAnchoredLeadingCycleWalk c w) :
    ∃ t u : Fin r → Fin p,
      (t ⟨0, hr⟩).val = 0 ∧ (∀ i, (t i).val ≤ (u i).val) ∧
      (∀ i (hi : i.val + 1 < r), (u i).val < (t ⟨i.val + 1, hi⟩).val) ∧
      (∀ i, w.evenEdge (t i) = c.evenEdge i) ∧
      (∀ i, w.oddEdge (u i) = c.oddEdge i) := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  rcases (isLeadingCycleWalk_def c w).mp hw.1 with ⟨_, _, hcE, hmult_c, _, _, _⟩
  by_cases hr1 : r = 1
  · subst hr1
    have hm2 := hmult_c (c.evenEdge ⟨0, hr⟩) (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)
    simp only [↓reduceIte, w.edgeMult_def] at hm2
    have hev1 :
        (Finset.univ.filter fun s : Fin p ↦ w.evenEdge s = c.evenEdge ⟨0, hr⟩).card = 1 := by
      have hsub : Finset.univ.filter (fun s : Fin p ↦ w.evenEdge s = c.evenEdge ⟨0, hr⟩) ⊆
          {⟨0, hp⟩} := fun s hs ↦ by
        have huniq := (Classical.choose_spec
          (existsUnique_evenEdge_eq_of_isLeadingCycleWalk c hrow hcol hw.1)).2
        exact Finset.mem_singleton.mpr
          ((huniq s (Finset.mem_filter.mp hs).2).trans (huniq ⟨0, hp⟩ (hw.2 hp hr)).symm)
      have hpos : 1 ≤ (Finset.univ.filter fun s : Fin p ↦
          w.evenEdge s = c.evenEdge ⟨0, hr⟩).card :=
        Finset.card_pos.mpr ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2 hp hr⟩⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; omega
    have hc_eq : c.oddEdge ⟨0, hr⟩ = c.evenEdge ⟨0, hr⟩ := by
      simp only [BipartiteClosedWalk.oddEdge_apply, BipartiteClosedWalk.evenEdge_apply]
      rw [Subsingleton.elim (nextIdx (⟨0, hr⟩ : Fin 1)) ⟨0, hr⟩]
    have hod1 : (Finset.univ.filter fun s : Fin p ↦ w.oddEdge s = c.oddEdge ⟨0, hr⟩).card = 1 := by
      rw [hc_eq]; omega
    rcases Finset.card_eq_one.mp hod1 with ⟨u₀, hu₀⟩
    have hu₀_mem : u₀ ∈ Finset.univ.filter (fun s : Fin p ↦ w.oddEdge s = c.oddEdge ⟨0, hr⟩) := by
      rw [hu₀]; exact Finset.mem_singleton_self u₀
    have hu₀_eq : w.oddEdge u₀ = c.oddEdge ⟨0, hr⟩ := (Finset.mem_filter.mp hu₀_mem).2
    refine ⟨fun _ ↦ ⟨0, hp⟩, fun _ ↦ u₀, rfl, fun i ↦ Nat.zero_le _, fun i hi ↦ by omega,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [show i = ⟨0, hr⟩ from Fin.ext (by omega)]; exact hw.2 hp hr
    · rw [show i = ⟨0, hr⟩ from Fin.ext (by omega)]; exact hu₀_eq
  · have hr2 : 2 ≤ r := by omega
    have htree := tree_of_isAnchoredLeadingCycleWalk hr2 c hrow hcol hw
    let e₀ := c.evenEdge ⟨0, hr⟩
    let T := w.edgeFinset.erase e₀
    have he₀_m : w.edgeMult e₀ = 1 := by
      have hm := hmult_c e₀ (c.evenEdge_mem_edgeFinset ⟨0, hr⟩)
      simp only [hr1, ↓reduceIte] at hm; exact hm
    have hc_odd_ne_even : ∀ i j : Fin r, c.oddEdge i ≠ c.evenEdge j := fun i j h ↦ by
      have hi1 := hrow (congrArg Prod.fst h)
      have hj1 := hcol (congrArg Prod.snd h)
      exact nextIdx_ne_self hr2 i (hj1.trans hi1.symm)
    have hcut_even : ∀ i : Fin r, 0 < i.val →
        ∃ t : Fin p, 0 < t.val ∧ w.evenEdge t = c.evenEdge i ∧
          (∀ s : Fin p, (bipartiteEdgeGraph (T.erase (c.evenEdge i))).Reachable
            (Sum.inl (c.row i)) (Sum.inl (w.row s)) ↔ t.val ≤ s.val) ∧
          (∀ s : Fin p, 0 < s.val →
            ((bipartiteEdgeGraph (T.erase (c.evenEdge i))).Reachable
              (Sum.inl (c.row i)) (Sum.inr (w.col s)) ↔ t.val < s.val)) := by
      intro i hi0
      let ei := c.evenEdge i
      have hei_c : ei ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset i
      have hei_T : ei ∈ T := Finset.mem_erase.mpr ⟨fun h ↦ by
        have h' := congrArg Fin.val (hrow (congrArg Prod.fst h))
        dsimp only at h'; omega, hcE hei_c⟩
      have hei_m : w.edgeMult ei = 1 := by
        have hm := hmult_c ei hei_c; simp only [hr1, ↓reduceIte] at hm; exact hm
      have hsubE : c.edgeFinset \ {e₀, ei} ⊆ T.erase ei := fun e he ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        exact Finset.mem_erase.mpr ⟨he.2.2, Finset.mem_erase.mpr ⟨he.2.1, hcE he.1⟩⟩
      have hodd_in : ∀ j, c.oddEdge j ∈ T.erase ei := fun j ↦
        hsubE (Finset.mem_sdiff.mpr ⟨c.oddEdge_mem_edgeFinset j, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hc_odd_ne_even j ⟨0, hr⟩, hc_odd_ne_even j i⟩⟩)
      have heven_lo : ∀ (j : ℕ) (_ : 0 < j) (hji : j ≤ i.val - 1),
          c.evenEdge ⟨j, lt_of_le_of_lt hji (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)⟩ ∈
            T.erase ei :=
        fun j hj0 hji ↦ hsubE (Finset.mem_sdiff.mpr ⟨c.evenEdge_mem_edgeFinset _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by
              have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega,
            fun h ↦ by
              have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega⟩⟩)
      have heven_hi : ∀ (j : ℕ) (_ : i.val < j) (hjr : j < r),
          c.evenEdge ⟨j, hjr⟩ ∈ T.erase ei :=
        fun j hji hjr ↦ hsubE (Finset.mem_sdiff.mpr ⟨c.evenEdge_mem_edgeFinset _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by
              have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega,
            fun h ↦ by
              have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega⟩⟩)
      have hEV_T : edgeEndpoints T ⊆ w.vertexFinset := by
        rw [← edgeEndpoints_edgeFinset w]; exact edgeEndpoints_mono (Finset.erase_subset _ _)
      have hnot_br : ¬ (bipartiteEdgeGraph (T.erase ei)).Reachable
          (Sum.inl (c.row i)) (Sum.inr (c.col i)) :=
        not_reachable_erase_of_isTree hEV_T htree hei_T
      have hreach_row0 : (bipartiteEdgeGraph (T.erase ei)).Reachable
          (Sum.inl (c.row ⟨0, hr⟩)) (Sum.inr (c.col i)) := by
        have hfw := c_forward_walk hr c (T.erase ei) (i.val - 1) (by omega)
          (fun j _ ↦ hodd_in ⟨j, by omega⟩) heven_lo
        have hadj : (bipartiteEdgeGraph (T.erase ei)).Adj
            (Sum.inl (c.row ⟨i.val - 1, by omega⟩)) (Sum.inr (c.col i)) := by
          have hn : nextIdx (⟨i.val - 1, by omega⟩ : Fin r) = i := by
            ext; simp [val_nextIdx, Nat.mod_eq_of_lt (by omega : i.val - 1 + 1 < r)]; omega
          rw [← congrArg c.col hn, bipartiteEdgeGraph_adj_inl_inr]
          exact hodd_in ⟨i.val - 1, by omega⟩
        exact hfw.trans hadj.reachable
      have hreach_col0 : (bipartiteEdgeGraph (T.erase ei)).Reachable
          (Sum.inr (c.col ⟨0, hr⟩)) (Sum.inl (c.row i)) := by
        have hbw := c_backward_walk hr c (T.erase ei) (r - 1 - i.val) i.val i.isLt (by omega)
          (fun j _ _ ↦ hodd_in _) heven_hi
        have hadj : (bipartiteEdgeGraph (T.erase ei)).Adj
            (Sum.inr (c.col (nextIdx i))) (Sum.inl (c.row i)) := by
          rw [bipartiteEdgeGraph_adj_inr_inl]; exact hodd_in i
        exact hbw.trans hadj.reachable
      have hw0_e : w.evenEdge ⟨0, hp⟩ = e₀ := hw.2 hp hr
      have hcut := (walk_unique_cut hp w (Finset.erase_subset _ _) e₀ ei rfl htree
        hei_T hei_m he₀_m hw0_e).1
      have hw_r0 : w.row ⟨0, hp⟩ = c.row ⟨0, hr⟩ := congrArg Prod.fst hw0_e
      have hw_c0 : w.col ⟨0, hp⟩ = c.col ⟨0, hr⟩ := congrArg Prod.snd hw0_e
      exact hcut (fun h ↦ by rw [hw_r0] at h; exact hnot_br (h.trans hreach_row0))
        (by rw [hw_c0]; exact hreach_col0.symm)
    have hcut_odd : ∀ i : Fin r,
        ∃ u : Fin p, w.oddEdge u = c.oddEdge i ∧
          (∀ s : Fin p, (bipartiteEdgeGraph (T.erase (c.oddEdge i))).Reachable
            (Sum.inl (c.row i)) (Sum.inl (w.row s)) ↔ s.val ≤ u.val) ∧
          (∀ s : Fin p, (bipartiteEdgeGraph (T.erase (c.oddEdge i))).Reachable
            (Sum.inl (c.row i)) (Sum.inr (w.col (nextIdx s))) ↔ s.val < u.val) := by
      intro i
      let oi := c.oddEdge i
      have hoi_c : oi ∈ c.edgeFinset := c.oddEdge_mem_edgeFinset i
      have hoi_T : oi ∈ T := Finset.mem_erase.mpr ⟨hc_odd_ne_even i ⟨0, hr⟩, hcE hoi_c⟩
      have hoi_m : w.edgeMult oi = 1 := by
        have hm := hmult_c oi hoi_c; simp only [hr1, ↓reduceIte] at hm; exact hm
      have hsubE : c.edgeFinset \ {e₀, oi} ⊆ T.erase oi := fun e he ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        exact Finset.mem_erase.mpr ⟨he.2.2, Finset.mem_erase.mpr ⟨he.2.1, hcE he.1⟩⟩
      have heven_in : ∀ j : Fin r, 0 < j.val → c.evenEdge j ∈ T.erase oi := fun j hj0 ↦
        hsubE (Finset.mem_sdiff.mpr ⟨c.evenEdge_mem_edgeFinset j, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by
              have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega,
            (hc_odd_ne_even i j).symm⟩⟩)
      have hodd_lo : ∀ (j : ℕ) (hj : j < i.val), c.oddEdge ⟨j, lt_trans hj i.isLt⟩ ∈ T.erase oi :=
        fun j hj ↦ hsubE (Finset.mem_sdiff.mpr ⟨c.oddEdge_mem_edgeFinset _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hc_odd_ne_even _ _, fun h ↦ by
            have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega⟩⟩)
      have hodd_hi : ∀ (j : ℕ) (_ : i.val < j) (hj2 : j < r),
          c.oddEdge ⟨j, hj2⟩ ∈ T.erase oi :=
        fun j hj1 hj2 ↦ hsubE (Finset.mem_sdiff.mpr ⟨c.oddEdge_mem_edgeFinset _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hc_odd_ne_even _ _, fun h ↦ by
            have h' := congrArg Fin.val (hrow (congrArg Prod.fst h)); dsimp only at h'; omega⟩⟩)
      have hEV_T : edgeEndpoints T ⊆ w.vertexFinset := by
        rw [← edgeEndpoints_edgeFinset w]; exact edgeEndpoints_mono (Finset.erase_subset _ _)
      have hnot_br : ¬ (bipartiteEdgeGraph (T.erase oi)).Reachable
          (Sum.inl (c.row i)) (Sum.inr (c.col (nextIdx i))) :=
        not_reachable_erase_of_isTree hEV_T htree hoi_T
      have hreach_row0 : (bipartiteEdgeGraph (T.erase oi)).Reachable
          (Sum.inl (c.row ⟨0, hr⟩)) (Sum.inl (c.row i)) :=
        c_forward_walk hr c (T.erase oi) i.val i.isLt (fun j hj ↦ hodd_lo j hj)
          (fun j hj1 _ ↦ heven_in ⟨j, by omega⟩ hj1)
      have hreach_col0 : (bipartiteEdgeGraph (T.erase oi)).Reachable
          (Sum.inr (c.col ⟨0, hr⟩)) (Sum.inr (c.col (nextIdx i))) :=
        c_backward_walk hr c (T.erase oi) (r - 1 - i.val) i.val i.isLt (by omega)
          (fun j hj1 hj2 ↦ hodd_hi j hj1 hj2)
          (fun j hj1 hj2 ↦ heven_in ⟨j, hj2⟩ (lt_of_le_of_lt (Nat.zero_le i.val) hj1))
      have hw0_e : w.evenEdge ⟨0, hp⟩ = e₀ := hw.2 hp hr
      have hcut := (walk_unique_cut hp w (Finset.erase_subset _ _) e₀ oi rfl htree
        hoi_T hoi_m he₀_m hw0_e).2
      have hw_r0 : w.row ⟨0, hp⟩ = c.row ⟨0, hr⟩ := congrArg Prod.fst hw0_e
      have hw_c0 : w.col ⟨0, hp⟩ = c.col ⟨0, hr⟩ := congrArg Prod.snd hw0_e
      exact hcut (by rw [hw_r0]; exact hreach_row0.symm)
        (fun h ↦ by rw [hw_c0] at h; exact hnot_br (h.trans hreach_col0))
    let t : Fin r → Fin p := fun i ↦
      if hi : 0 < i.val then Classical.choose (hcut_even i hi) else ⟨0, hp⟩
    let u : Fin r → Fin p := fun i ↦ Classical.choose (hcut_odd i)
    have ht_eq : ∀ i : Fin r, w.evenEdge (t i) = c.evenEdge i := fun i ↦ by
      dsimp only [t]; split_ifs with hi
      · exact (Classical.choose_spec (hcut_even i hi)).2.1
      · have hi0 : i = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
        rw [hi0]; exact hw.2 hp hr
    have hu_eq : ∀ i : Fin r, w.oddEdge (u i) = c.oddEdge i := fun i ↦
      (Classical.choose_spec (hcut_odd i)).1
    have htu : ∀ i : Fin r, (t i).val ≤ (u i).val := fun i ↦ by
      by_cases hi : 0 < i.val
      · have hspec := (Classical.choose_spec (hcut_even i hi)).2.2.1 (u i)
        have hrow_u : w.row (u i) = c.row i := congrArg Prod.fst (hu_eq i)
        have hteq : t i = Classical.choose (hcut_even i hi) := by simp [t, hi]
        rw [hteq]; exact hspec.mp (by rw [← hrow_u])
      · simp [t, hi]
    have hut : ∀ i : Fin r, (hi : i.val + 1 < r) →
        (u i).val < (t ⟨i.val + 1, hi⟩).val := fun i hi ↦ by
      let i1 : Fin r := ⟨i.val + 1, hi⟩
      have hi1_pos : 0 < i1.val := Nat.succ_pos _
      have ht1_pos : 0 < (t i1).val := by
        have hspec := (Classical.choose_spec (hcut_even i1 hi1_pos)).1
        have hteq : t i1 = Classical.choose (hcut_even i1 hi1_pos) := by simp [t, hi1_pos]
        rwa [hteq]
      let s : Fin p := ⟨(t i1).val - 1, by have := (t i1).isLt; omega⟩
      have hs_next : nextIdx s = t i1 :=
        (nextIdx_eq_add_one s (by have := (t i1).isLt; simp [s]; omega)).trans
          (Fin.ext (by simp [s]; omega))
      have hcol_t1 : w.col (nextIdx s) = c.col (nextIdx i) := by
        rw [hs_next]
        have h1 : c.col i1 = c.col (nextIdx i) := by congr 1; exact (nextIdx_eq_add_one i hi).symm
        rw [← h1]; exact congrArg Prod.snd (ht_eq i1)
      have hnot : ¬ (bipartiteEdgeGraph (T.erase (c.oddEdge i))).Reachable
          (Sum.inl (c.row i)) (Sum.inr (w.col (nextIdx s))) := by
        rw [hcol_t1]
        have hEV_T : edgeEndpoints T ⊆ w.vertexFinset := by
          rw [← edgeEndpoints_edgeFinset w]; exact edgeEndpoints_mono (Finset.erase_subset _ _)
        exact not_reachable_erase_of_isTree hEV_T htree (Finset.mem_erase.mpr
          ⟨hc_odd_ne_even i ⟨0, hr⟩, hcE (c.oddEdge_mem_edgeFinset i)⟩)
      have hiff := (Classical.choose_spec (hcut_odd i)).2.2 s
      have hns : ¬ s.val < (u i).val := fun h ↦ hnot (hiff.mpr h)
      have hns' : ¬ (t ⟨i.val + 1, hi⟩).val - 1 < (u i).val := hns
      have ht1' : 0 < (t ⟨i.val + 1, hi⟩).val := ht1_pos
      omega
    exact ⟨t, u, by simp [t], htu, hut, ht_eq, hu_eq⟩

end CycleVisitIndices

end ProbabilityTheory
