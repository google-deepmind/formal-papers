/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.BoundedWordRAM
public import PaperLib.Combinatorics.Digraph.RootedEdgeConnectivity

import Mathlib.Tactic.FinCases

/-!
# Certified Arborescence-Packing Encodings, Base Cases, and Cell-Probe Lower Bounds

This module develops flat word-list digraph problem encodings, primal--dual output certificate
decoders, certificate soundness and dichotomy theorems, an unconditional constant-step `k = 0`
Word-RAM solver, concrete finite boundary witnesses, and unconditional cell-probe `Ω(m)` and
threshold sharpness lower bounds for rooted arborescence packing and minimum cut certification.
All declarations are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.Network.gabowWordBound`: polynomial word-size bound `(n + m + k + 8) ^ 4`.
* `PaperLib.Combinatorics.Network.encodeDigraphProblem`,
  `PaperLib.Combinatorics.Network.digraphOutBase`: flat word-list encoding `[n, m, r, k, ...]` and
  output base address `4 + 2 * m`.
* `PaperLib.Combinatorics.Network.decodedCutSet`,
  `PaperLib.Combinatorics.Network.decodedArborescence`: decoded vertex cut and color-class
  subgraphs from an output memory function `outMem : ℕ → ℕ`.
* `PaperLib.Combinatorics.Network.DecodesCertifiedArborescenceOrCut`: primal--dual certificate
  predicate for certified arborescence packing or cut obstacle output.
* `PaperLib.Combinatorics.Network.zeroPackingProgram`: explicit 3-register, 7-instruction Word-RAM
  program solving the `k = 0` base case in constant steps.

## Main results

* `PaperLib.Combinatorics.Network.gabowWordBound_mono`,
  `PaperLib.Combinatorics.Network.length_encodeDigraphProblem`,
  `PaperLib.Combinatorics.Network.encodeDigraphProblem_lt_gabowWordBound`,
  `PaperLib.Combinatorics.Network.digraphOutBase_lt_gabowWordBound`,
  `PaperLib.Combinatorics.Network.digraphOutBase_le_gabowWordBound`: encoding length and
  word-bound bounds.
* `PaperLib.Combinatorics.Network.mem_decodedCutSet_iff`,
  `PaperLib.Combinatorics.Network.mem_decodedArborescence_iff`,
  `PaperLib.Combinatorics.Network.decodedArborescence_subset`,
  `PaperLib.Combinatorics.Network.pairwise_disjoint_decodedArborescence`: membership, containment,
  and color-disjointness of decoded subgraphs.
* `DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one`,
  `DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero`,
  `DecodesCertifiedArborescenceOrCut.eq_one_iff_le_rootedEdgeConnectivity`,
  `DecodesCertifiedArborescenceOrCut.eq_zero_iff_rootedEdgeConnectivity_lt`:
  primal--dual soundness and status-flag characterizations against `rootedEdgeConnectivity`.
* `PaperLib.Combinatorics.Network.zeroPackingProgram_outputsWithin`: constructive constant-time
  `k = 0` Word-RAM certification.
* `PaperLib.Combinatorics.Network.not_exists_sublinear_arc_wordRAM`,
  `PaperLib.Combinatorics.Network.not_outputsWithin_zero_empty_arcs`,
  `PaperLib.Combinatorics.Network.one_le_steps_of_decodes_empty_arcs`,
  `PaperLib.Combinatorics.Network.not_exists_isGlobalCut_fin_one`: `Ω(m)` cell-probe, positive
  step-floor (`m = 0`), and `n ≥ 2` vertex-count sharpness lower bounds.

## References

* H. N. Gabow, "A matroid approach to finding edge connectivity and packing arborescences",
  *Proc. 23rd ACM STOC*, pp. 112–122, 1991; *J. Comput. System Sci.* **50** (1995), no. 2,
  259–273.
* H. N. Gabow and H. H. Westermann, "Forests, frames, and games: Algorithms for matroid sums and
  applications", *Algorithmica* **7** (1992), no. 1–6, 465–497.
  DOI: `10.1007/bf01758774`.
* L. Lovász, "On two minimax theorems in graph", *J. Combin. Theory Ser. B* **21** (1976), no. 2,
  96–103. DOI: `10.1016/0095-8956(76)90049-6`.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics, Vol. 21, Springer, Berlin, 2012.
  DOI: `10.1007/978-3-642-24488-9`.
-/

public section

namespace PaperLib.Combinatorics.Network

open Finset Function TauCeti TauCeti.ArrowSubgraph PaperLib.Computability

/-! ### 1. Flat Digraph Problem Encoding and Certified Primal--Dual Output Decoding -/

section ListEncodingAndCertificates

/-- Polynomial word-size bound `(n + m + k + 8) ^ 4` for Word-RAM arborescence packing. -/
@[expose] def gabowWordBound (n m k : ℕ) : ℕ := (n + m + k + 8) ^ 4

/-- Monotonicity of `gabowWordBound` in all three arguments. -/
theorem gabowWordBound_mono {n₁ n₂ m₁ m₂ k₁ k₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hk : k₁ ≤ k₂) :
    gabowWordBound n₁ m₁ k₁ ≤ gabowWordBound n₂ m₂ k₂ :=
  Nat.pow_le_pow_left (by omega) 4

/-- Flat word-list encoding `[n, m, r, k, u₀, v₀, ..., u_{m-1}, v_{m-1}]` of a digraph problem. -/
@[expose] def encodeDigraphProblem (n : ℕ) (arcs : List (Fin n × Fin n)) (r : Fin n) (k : ℕ) :
    List ℕ :=
  [n, arcs.length, r.val, k] ++ arcs.flatMap fun e ↦ [e.1.val, e.2.val]

/-- Base memory address `4 + 2 * m` following the encoded input of an `m`-arc digraph. -/
@[expose] def digraphOutBase (m : ℕ) : ℕ := 4 + 2 * m

private theorem length_flatMap_pair_vals (n : ℕ) (arcs : List (Fin n × Fin n)) :
    (arcs.flatMap fun e ↦ [e.1.val, e.2.val]).length = 2 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons _ es ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

/-- `encodeDigraphProblem` has length `digraphOutBase arcs.length = 4 + 2 * arcs.length`. -/
@[simp, grind =] theorem length_encodeDigraphProblem (n : ℕ) (arcs : List (Fin n × Fin n))
    (r : Fin n) (k : ℕ) :
    (encodeDigraphProblem n arcs r k).length = digraphOutBase arcs.length := by
  simp [encodeDigraphProblem, digraphOutBase]
  omega

private theorem self_lt_gabowWordBound {x n m k : ℕ} (hx : x ≤ n + m + k + 7) :
    x < gabowWordBound n m k := by
  rw [gabowWordBound]
  have := Nat.le_self_pow (by decide : 4 ≠ 0) (n + m + k + 8)
  omega

/-- Every word in `encodeDigraphProblem n arcs r k` is `< gabowWordBound n arcs.length k`. -/
theorem encodeDigraphProblem_lt_gabowWordBound (n : ℕ) (arcs : List (Fin n × Fin n)) (r : Fin n)
    (k : ℕ) : ∀ x ∈ encodeDigraphProblem n arcs r k, x < gabowWordBound n arcs.length k := by
  intro x hx
  simp only [encodeDigraphProblem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | ⟨e, _, rfl | rfl⟩
  · exact self_lt_gabowWordBound (by omega)
  · exact self_lt_gabowWordBound (by omega)
  · exact self_lt_gabowWordBound (by have := r.isLt; omega)
  · exact self_lt_gabowWordBound (by omega)
  · exact self_lt_gabowWordBound (by have := e.1.isLt; omega)
  · exact self_lt_gabowWordBound (by have := e.2.isLt; omega)

/-- Strict upper bound `digraphOutBase m < gabowWordBound n m k`. -/
theorem digraphOutBase_lt_gabowWordBound (n m k : ℕ) :
    digraphOutBase m < gabowWordBound n m k := by
  rw [digraphOutBase, gabowWordBound]
  have h2 : 2 * (n + m + k + 8) ≤ (n + m + k + 8) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : (n + m + k + 8) ^ 2 ≤ (n + m + k + 8) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  omega

/-- `digraphOutBase m ≤ gabowWordBound n m k`. -/
theorem digraphOutBase_le_gabowWordBound (n m k : ℕ) :
    digraphOutBase m ≤ gabowWordBound n m k :=
  (digraphOutBase_lt_gabowWordBound n m k).le

/-- Vertex subset decoded from `outMem` via indicator words at `digraphOutBase m + 2 + v.val`. -/
@[expose] def decodedCutSet (n m : ℕ) (outMem : ℕ → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ outMem (digraphOutBase m + 2 + v.val) = 1

/-- Membership characterization for `decodedCutSet`. -/
@[simp, grind =] theorem mem_decodedCutSet_iff {n m : ℕ} {outMem : ℕ → ℕ} {v : Fin n} :
    v ∈ decodedCutSet n m outMem ↔ outMem (digraphOutBase m + 2 + v.val) = 1 := by
  simp [decodedCutSet]

/-- Arrow subset of `listArcFinset n arcs` decoded for color `color` at `base + 2 + n + j`. -/
@[expose] def decodedArborescence (n : ℕ) (arcs : List (Fin n × Fin n)) (outMem : ℕ → ℕ)
    (color : ℕ) : Finset (Σ u v, ListArcIdx n arcs u v) :=
  (listArcFinset n arcs).filter fun a ↦
    outMem (digraphOutBase arcs.length + 2 + n + a.2.2.val.val) = color

/-- Membership characterization for `decodedArborescence`. -/
@[simp, grind =] theorem mem_decodedArborescence_iff {n : ℕ} {arcs : List (Fin n × Fin n)}
    {outMem : ℕ → ℕ} {color : ℕ} {a : Σ u v, ListArcIdx n arcs u v} :
    a ∈ decodedArborescence n arcs outMem color ↔
      outMem (digraphOutBase arcs.length + 2 + n + a.2.2.val.val) = color := by
  simp [decodedArborescence]

/-- Every decoded color-class subgraph is a subset of `listArcFinset n arcs`. -/
theorem decodedArborescence_subset (n : ℕ) (arcs : List (Fin n × Fin n)) (outMem : ℕ → ℕ)
    (color : ℕ) : decodedArborescence n arcs outMem color ⊆ listArcFinset n arcs :=
  filter_subset _ _

/-- Distinct color indices decode pairwise arrow-disjoint subsets of `listArcFinset n arcs`. -/
theorem pairwise_disjoint_decodedArborescence (n : ℕ) (arcs : List (Fin n × Fin n))
    (outMem : ℕ → ℕ) {color₁ color₂ : ℕ} (hne : color₁ ≠ color₂) :
    Disjoint (decodedArborescence n arcs outMem color₁)
      (decodedArborescence n arcs outMem color₂) :=
  disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Certified primal--dual output predicate for `(n, arcs, r, k)` at `base = 4 + 2 * arcs.length`.
-/
@[expose] def DecodesCertifiedArborescenceOrCut (n : ℕ) (arcs : List (Fin n × Fin n)) (r : Fin n)
    (k : ℕ) (outMem : ℕ → ℕ) : Prop :=
  let base := digraphOutBase arcs.length
  (outMem base = 1 ∧ outMem (base + 1) = k ∧
    ∀ i : Fin k, IsRootedArborescence r (decodedArborescence n arcs outMem (i.val + 1))) ∨
  (outMem base = 0 ∧ outMem (base + 1) < k ∧
    (decodedCutSet n arcs.length outMem).Nonempty ∧ r ∉ decodedCutSet n arcs.length outMem ∧
    cutInDegree (listArcFinset n arcs) (decodedCutSet n arcs.length outMem) = outMem (base + 1) ∧
    ∀ i : Fin (outMem (base + 1)),
      IsRootedArborescence r (decodedArborescence n arcs outMem (i.val + 1)))

private theorem le_rootedEdgeConnectivity_of_decoded_family {n : ℕ} [Nontrivial (Fin n)]
    {arcs : List (Fin n × Fin n)} {r : Fin n} {outMem : ℕ → ℕ} {t : ℕ}
    (harb : ∀ i : Fin t, IsRootedArborescence r (decodedArborescence n arcs outMem (i.val + 1))) :
    t ≤ rootedEdgeConnectivity (listArcFinset n arcs) r := by
  rw [le_rootedEdgeConnectivity_iff_exists_disjoint_isRootedArborescence]
  exact ⟨fun i ↦ decodedArborescence n arcs outMem (i.val + 1),
    fun i ↦ decodedArborescence_subset n arcs outMem (i.val + 1), harb, fun _ _ hij ↦
      pairwise_disjoint_decodedArborescence n arcs outMem fun hEq ↦ hij (Fin.ext (by omega))⟩

/-- **Primal certificate soundness.** When `2 ≤ n` and `outMem (digraphOutBase arcs.length) = 1`,
any certified output implies `k ≤ rootedEdgeConnectivity (listArcFinset n arcs) r`. -/
theorem DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one {n : ℕ} (hn : 2 ≤ n)
    {arcs : List (Fin n × Fin n)} {r : Fin n} {k : ℕ} {outMem : ℕ → ℕ}
    (hdec : DecodesCertifiedArborescenceOrCut n arcs r k outMem)
    (hflag : outMem (digraphOutBase arcs.length) = 1) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      k ≤ rootedEdgeConnectivity (listArcFinset n arcs) r) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rcases hdec with ⟨_, _, harb⟩ | ⟨h0, _⟩
  · exact le_rootedEdgeConnectivity_of_decoded_family harb
  · omega

/-- **Dual certificate soundness.** When `2 ≤ n` and `outMem (digraphOutBase arcs.length) = 0`,
any certified output yields `outMem (base + 1) = rootedEdgeConnectivity (listArcFinset n arcs) r`,
`rootedEdgeConnectivity < k`, and exact cut attainment on `decodedCutSet`. -/
theorem DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {arcs : List (Fin n × Fin n)} {r : Fin n} {k : ℕ} {outMem : ℕ → ℕ}
    (hdec : DecodesCertifiedArborescenceOrCut n arcs r k outMem)
    (hflag : outMem (digraphOutBase arcs.length) = 0) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      outMem (digraphOutBase arcs.length + 1) =
          rootedEdgeConnectivity (listArcFinset n arcs) r ∧
        rootedEdgeConnectivity (listArcFinset n arcs) r < k ∧
        cutInDegree (listArcFinset n arcs) (decodedCutSet n arcs.length outMem) =
          rootedEdgeConnectivity (listArcFinset n arcs) r) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rcases hdec with ⟨h1, _⟩ | ⟨_, hlt, hne, hr, hcut, harb⟩
  · omega
  · have hEq := le_antisymm (le_rootedEdgeConnectivity_of_decoded_family harb)
      ((rootedEdgeConnectivity_le_cutInDegree _ hne hr).trans_eq hcut)
    exact ⟨hEq, hEq ▸ hlt, hcut.trans hEq⟩

/-- Under `2 ≤ n` and `DecodesCertifiedArborescenceOrCut`, status flag `1` characterizes
`k ≤ rootedEdgeConnectivity (listArcFinset n arcs) r`. -/
theorem DecodesCertifiedArborescenceOrCut.eq_one_iff_le_rootedEdgeConnectivity {n : ℕ}
    (hn : 2 ≤ n) {arcs : List (Fin n × Fin n)} {r : Fin n} {k : ℕ} {outMem : ℕ → ℕ}
    (hdec : DecodesCertifiedArborescenceOrCut n arcs r k outMem) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      outMem (digraphOutBase arcs.length) = 1 ↔
        k ≤ rootedEdgeConnectivity (listArcFinset n arcs) r) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one hn hdec,
    fun hle ↦ ?_⟩
  rcases id hdec with ⟨h1, _⟩ | ⟨h0, _⟩
  · exact h1
  · have hlt := (DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero hn hdec h0).2.1
    omega

/-- Under `2 ≤ n` and `DecodesCertifiedArborescenceOrCut`, status flag `0` characterizes
`rootedEdgeConnectivity (listArcFinset n arcs) r < k`. -/
theorem DecodesCertifiedArborescenceOrCut.eq_zero_iff_rootedEdgeConnectivity_lt {n : ℕ}
    (hn : 2 ≤ n) {arcs : List (Fin n × Fin n)} {r : Fin n} {k : ℕ} {outMem : ℕ → ℕ}
    (hdec : DecodesCertifiedArborescenceOrCut n arcs r k outMem) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      outMem (digraphOutBase arcs.length) = 0 ↔
        rootedEdgeConnectivity (listArcFinset n arcs) r < k) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨fun h0 ↦ (DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero hn hdec h0).2.1,
    fun hlt ↦ ?_⟩
  rcases id hdec with ⟨h1, _⟩ | ⟨h0, _⟩
  · have hle := DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one hn hdec h1
    omega
  · exact h0

end ListEncodingAndCertificates

/-! ### 2. Constructive Base Cases and Cell-Probe Sharpness Lower Bounds (under standard Lean
  axioms) -/

section BaseCasesAndLowerBounds

/-- Explicit 3-register, 7-instruction Word-RAM program solving `(n, arcs, r, 0)` in `6` steps. -/
@[expose] def zeroPackingProgram : WordRAM.Program where
  numRegs := 3
  code := [.loadConst 0 1, .loadInd 1 0, .add 1 1 1, .loadConst 2 4, .add 2 2 1, .storeInd 2 0,
    .halt]

/-- **Constructive base case (`k = 0`).** For every `n`, arc list `arcs` on `Fin n`, and root `r`,
`zeroPackingProgram` halts within `10` steps under `gabowWordBound n arcs.length 0` with an output
memory satisfying `DecodesCertifiedArborescenceOrCut n arcs r 0`. -/
theorem zeroPackingProgram_outputsWithin (n : ℕ) (arcs : List (Fin n × Fin n)) (r : Fin n) :
    ∃ outMem : ℕ → ℕ,
      zeroPackingProgram.OutputsWithin (gabowWordBound n arcs.length 0)
        (encodeDigraphProblem n arcs r 0) 10 outMem ∧
      DecodesCertifiedArborescenceOrCut n arcs r 0 outMem := by
  have h1W : 1 < gabowWordBound n arcs.length 0 := self_lt_gabowWordBound (by omega)
  have h4W : 4 < gabowWordBound n arcs.length 0 := self_lt_gabowWordBound (by omega)
  have hmW : arcs.length < gabowWordBound n arcs.length 0 := self_lt_gabowWordBound (by omega)
  have hbaseW : 4 + (arcs.length + arcs.length) < gabowWordBound n arcs.length 0 := by
    have hb := digraphOutBase_lt_gabowWordBound n arcs.length 0
    rw [digraphOutBase] at hb
    omega
  have h2mW : arcs.length + arcs.length < gabowWordBound n arcs.length 0 := by omega
  let st₀ := WordRAM.initState (encodeDigraphProblem n arcs r 0)
  have hmem1 : st₀.mem 1 = arcs.length := by
    change (WordRAM.initState (encodeDigraphProblem n arcs r 0)).mem 1 = arcs.length
    rw [WordRAM.initState_mem_of_lt (by simp [digraphOutBase]; omega)]
    simp [encodeDigraphProblem]
  let st₁ : WordRAM.State := ⟨1, Function.update st₀.regs 0 1, st₀.mem⟩
  let st₂ : WordRAM.State := ⟨2, Function.update st₁.regs 1 arcs.length, st₀.mem⟩
  let st₃ : WordRAM.State := ⟨3, Function.update st₂.regs 1 (arcs.length + arcs.length), st₀.mem⟩
  let st₄ : WordRAM.State := ⟨4, Function.update st₃.regs 2 4, st₀.mem⟩
  let st₅ : WordRAM.State :=
    ⟨5, Function.update st₄.regs 2 (4 + (arcs.length + arcs.length)), st₀.mem⟩
  let outMem := Function.update st₀.mem (4 + (arcs.length + arcs.length)) 1
  let st₆ : WordRAM.State := ⟨6, st₅.regs, outMem⟩
  have hs0 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₀ = some st₁ := by
    change (if 0 < zeroPackingProgram.numRegs ∧ 1 < gabowWordBound n arcs.length 0 then
      some st₁ else none) = some st₁
    split_ifs with h
    · rfl
    · exact absurd ⟨by decide, h1W⟩ h
  have hs1 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₁ = some st₂ := by
    have hr0 : st₁.regs 0 = 1 := Function.update_self 0 1 st₀.regs
    change (if 0 < zeroPackingProgram.numRegs ∧ st₁.regs 0 < gabowWordBound n arcs.length 0 then
      (if 1 < zeroPackingProgram.numRegs ∧
          st₁.mem (st₁.regs 0) < gabowWordBound n arcs.length 0 then
        some ⟨2, Function.update st₁.regs 1 (st₁.mem (st₁.regs 0)), st₁.mem⟩ else none)
      else none) = some st₂
    split_ifs with h1 h2
    · exact congrArg some (by ext <;> simp [st₁, st₂, hmem1])
    · exact absurd ⟨by decide, by simpa [st₁, hr0, hmem1] using hmW⟩ h2
    · exact absurd ⟨by decide, hr0 ▸ h1W⟩ h1
  have hs2 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₂ = some st₃ := by
    have hr1 : st₂.regs 1 = arcs.length := Function.update_self 1 arcs.length st₁.regs
    change (if 1 < zeroPackingProgram.numRegs ∧ 1 < zeroPackingProgram.numRegs then
      (if 1 < zeroPackingProgram.numRegs ∧
          st₂.regs 1 + st₂.regs 1 < gabowWordBound n arcs.length 0 then
        some ⟨3, Function.update st₂.regs 1 (st₂.regs 1 + st₂.regs 1), st₂.mem⟩ else none)
      else none) = some st₃
    split_ifs with h1 h2
    · exact congrArg some (by ext <;> simp [st₂, st₃])
    · exact absurd ⟨by decide, by simpa [hr1] using h2mW⟩ h2
    · exact absurd ⟨by decide, by decide⟩ h1
  have hs3 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₃ = some st₄ := by
    change (if 2 < zeroPackingProgram.numRegs ∧ 4 < gabowWordBound n arcs.length 0 then
      some st₄ else none) = some st₄
    split_ifs with h
    · rfl
    · exact absurd ⟨by decide, h4W⟩ h
  have hs4 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₄ = some st₅ := by
    have hr2 : st₄.regs 2 = 4 := Function.update_self 2 4 st₃.regs
    have hr1 : st₄.regs 1 = arcs.length + arcs.length := by
      simp only [st₄, st₃, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Function.update_self]
    change (if 2 < zeroPackingProgram.numRegs ∧ 1 < zeroPackingProgram.numRegs then
      (if 2 < zeroPackingProgram.numRegs ∧
          st₄.regs 2 + st₄.regs 1 < gabowWordBound n arcs.length 0 then
        some ⟨5, Function.update st₄.regs 2 (st₄.regs 2 + st₄.regs 1), st₄.mem⟩ else none)
      else none) = some st₅
    split_ifs with h1 h2
    · exact congrArg some (by ext <;> simp [st₄, st₃, st₅])
    · exact absurd ⟨by decide, by simpa [hr1, hr2] using hbaseW⟩ h2
    · exact absurd ⟨by decide, by decide⟩ h1
  have hs5 : WordRAM.step? (gabowWordBound n arcs.length 0) zeroPackingProgram st₅ = some st₆ := by
    have hr2 : st₅.regs 2 = 4 + (arcs.length + arcs.length) :=
      Function.update_self 2 (4 + (arcs.length + arcs.length)) st₄.regs
    have hr0 : st₅.regs 0 = 1 := by
      simp only [st₅, st₄, st₃, st₂, st₁,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    change (if 2 < zeroPackingProgram.numRegs ∧ 0 < zeroPackingProgram.numRegs ∧
        st₅.regs 2 < gabowWordBound n arcs.length 0 ∧
        st₅.regs 0 < gabowWordBound n arcs.length 0 then
      some ⟨6, st₅.regs, Function.update st₅.mem (st₅.regs 2) (st₅.regs 0)⟩ else none) = some st₆
    split_ifs with h
    · exact congrArg some (by ext <;> simp [st₅, st₄, st₃, st₂, st₁, st₆, outMem])
    · exact absurd ⟨by decide, by decide, hr2 ▸ hbaseW, hr0 ▸ h1W⟩ h
  have hrun6 : WordRAM.runSteps (gabowWordBound n arcs.length 0) zeroPackingProgram 6 st₀ =
      some st₆ := by
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₀]), hs0]; dsimp
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₁]), hs1]; dsimp
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₂]), hs2]; dsimp
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₃]), hs3]; dsimp
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₄]), hs4]; dsimp
    rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [zeroPackingProgram, st₅]), hs5]; rfl
  have hout6 : zeroPackingProgram.OutputsWithin (gabowWordBound n arcs.length 0)
      (encodeDigraphProblem n arcs r 0) 6 outMem :=
    ⟨encodeDigraphProblem_lt_gabowWordBound n arcs r 0,
      (length_encodeDigraphProblem n arcs r 0).trans_le
        (digraphOutBase_le_gabowWordBound n arcs.length 0), st₆, hrun6,
      by simp [WordRAM.Program.isHalted_iff, zeroPackingProgram, st₆], rfl⟩
  have hbase_eq : digraphOutBase arcs.length = 4 + (arcs.length + arcs.length) := by
    rw [digraphOutBase]
    omega
  refine ⟨outMem, hout6.mono_steps (by decide), Or.inl ⟨by dsimp [outMem]; rw [hbase_eq]; simp,
    ?_, fun i ↦ i.elim0⟩⟩
  dsimp [outMem]
  rw [hbase_eq, Function.update_of_ne (by omega)]
  exact WordRAM.initState_mem_of_le (by simp [digraphOutBase]; omega)

/- Witness: bidirected triangle `K_3` on `Fin 3` has rooted connectivity `2` and global minimum
cut value `2`. -/
example (r : Fin 3) :
    rootedEdgeConnectivity (listArcFinset 3 (bidirectEdges 3 [(0, 1), (1, 2), (2, 0)])) r = 2 ∧
      globalMinimumValue (undirectedListCutSize 3 [(0, 1), (1, 2), (2, 0)]) = 2 := by
  have hconn :
      rootedEdgeConnectivity
        (listArcFinset 3 (bidirectEdges 3 [(0, 1), (1, 2), (2, 0)])) r = 2 := by
    fin_cases r <;> decide
  exact ⟨hconn,
    (rootedEdgeConnectivity_bidirectEdges_eq_globalMinimumValue (by decide : 2 ≤ 3)
      [(0, 1), (1, 2), (2, 0)] r).symm.trans hconn⟩

/- Witness: on `Fin 4`, a 3-cycle on `{0, 1, 2}` with isolated vertex `3` has `λ(0) = 0`. -/
example :
    rootedEdgeConnectivity (listArcFinset 4 [(0, 1), (1, 2), (2, 0)]) (0 : Fin 4) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (rootedEdgeConnectivity_le_cutInDegree _
    (X := ({3} : Finset (Fin 4))) (singleton_nonempty 3) (by decide)).trans_eq ?_
  rw [cutInDegree_listArcFinset]
  decide

/- Witness: primal (`Or.inl`) and dual (`Or.inr`) certificates for
`DecodesCertifiedArborescenceOrCut` on `Fin 2` with `k = 1`. -/
example :
    (let mem₁ : ℕ → ℕ := fun a ↦ if a = 6 ∨ a = 7 ∨ a = 10 then 1 else 0
    DecodesCertifiedArborescenceOrCut 2 [(0, 1)] 0 1 mem₁) ∧
    (let mem₀ : ℕ → ℕ := fun a ↦ if a = 9 then 1 else 0
    DecodesCertifiedArborescenceOrCut 2 [(0, 0)] 0 1 mem₀) := by
  constructor
  · refine Or.inl ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i
    rw [isRootedArborescence_iff_inDegree_and_cut]
    have hB : decodedArborescence 2 [(0, 1)]
        (fun a ↦ if a = 6 ∨ a = 7 ∨ a = 10 then 1 else 0) 1 = listArcFinset 2 [(0, 1)] := by
      ext a
      simp [mem_decodedArborescence_iff, digraphOutBase]
    rw [hB]
    refine ⟨?_, ?_, ?_⟩
    · have hdeg : ArrowSubgraph.inDegree (listArcFinset 2 [(0, 1)]) (0 : Fin 2) =
          cutInDegree (listArcFinset 2 [(0, 1)]) {0} := rfl
      rw [hdeg, cutInDegree_listArcFinset]
      decide
    · intro v hv
      fin_cases v
      · exact absurd rfl hv
      · have hdeg : ArrowSubgraph.inDegree (listArcFinset 2 [(0, 1)]) (1 : Fin 2) =
            cutInDegree (listArcFinset 2 [(0, 1)]) {1} := rfl
        change ArrowSubgraph.inDegree (listArcFinset 2 [(0, 1)]) (1 : Fin 2) = 1
        rw [hdeg, cutInDegree_listArcFinset]
        decide
    · intro X hXne hrX
      obtain ⟨v, hvX⟩ := hXne
      fin_cases v
      · exact (hrX hvX).elim
      · rw [cutInDegree_listArcFinset]
        have hv1 : (1 : Fin 2) ∈ X := hvX
        have hf : ([(0, 1)] : List (Fin 2 × Fin 2)).filter
            (fun e ↦ decide (e.1 ∉ X ∧ e.2 ∈ X)) = [(0, 1)] := by
          simp [hrX, hv1]
        rw [hf]
        decide
  · refine Or.inr ⟨by decide, by decide, ⟨1, by simp [digraphOutBase]⟩,
      by simp [digraphOutBase], ?_, fun i ↦ ?_⟩
    · rw [cutInDegree_listArcFinset]
      simp [decodedCutSet, digraphOutBase]
    · exfalso
      have hi := i.isLt
      simp [digraphOutBase] at hi

private theorem getElem_flatMap_pair_vals {n : ℕ} :
    ∀ (arcs : List (Fin n × Fin n)) (d : ℕ) (hd : d < 2 * arcs.length),
      (arcs.flatMap fun e ↦ [e.1.val, e.2.val])[d]'(by rwa [length_flatMap_pair_vals]) =
        if d % 2 = 0 then (arcs[d / 2]'(by omega)).1.val else (arcs[d / 2]'(by omega)).2.val
  | [], d, hd => by simp at hd
  | _ :: _, 0, _ => rfl
  | _ :: _, 1, _ => rfl
  | _ :: es, d + 2, hd => by
    have hstep := getElem_flatMap_pair_vals es d (by simp at hd; omega)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
      Nat.add_mod_right]
    simpa [Nat.add_div_right d (by decide : 0 < 2)] using hstep

private theorem initState_encodeDigraphProblem_eq_of_ne_arcPair {n m : ℕ}
    {arcs₁ arcs₂ : List (Fin n × Fin n)} (hlen₁ : arcs₁.length = m) (hlen₂ : arcs₂.length = m)
    {j₀ : Fin m}
    (hagree : ∀ i : Fin m, i ≠ j₀ → arcs₁[i.val]'(by omega) = arcs₂[i.val]'(by omega))
    (r : Fin n) (k : ℕ) {a : ℕ} (ha₁ : a ≠ 4 + 2 * j₀.val) (ha₂ : a ≠ 5 + 2 * j₀.val) :
    (WordRAM.initState (encodeDigraphProblem n arcs₁ r k)).mem a =
      (WordRAM.initState (encodeDigraphProblem n arcs₂ r k)).mem a := by
  by_cases hge : 4 + 2 * m ≤ a
  · rw [WordRAM.initState_mem_of_le (by simp [digraphOutBase, hlen₁]; omega),
      WordRAM.initState_mem_of_le (by simp [digraphOutBase, hlen₂]; omega)]
  · rw [WordRAM.initState_mem_of_lt (by simp [digraphOutBase, hlen₁]; omega),
      WordRAM.initState_mem_of_lt (by simp [digraphOutBase, hlen₂]; omega)]
    by_cases hlt4 : a < 4
    · match a, hlt4 with | 0, _ | 1, _ | 2, _ | 3, _ => simp [encodeDigraphProblem, hlen₁, hlen₂]
    · let d := a - 4
      have hne_idx : (⟨d / 2, by omega⟩ : Fin m) ≠ j₀ := fun hEq ↦ by
        have hv : d / 2 = j₀.val := congrArg Fin.val hEq
        omega
      simp only [encodeDigraphProblem, show a = 4 + d by omega]
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
      rw [getElem_flatMap_pair_vals arcs₁ d (by omega),
        getElem_flatMap_pair_vals arcs₂ d (by omega), hagree ⟨d / 2, by omega⟩ hne_idx]

private theorem exists_fin_disjoint_arcPair {m : ℕ} (R : Finset ℕ) (hcard : R.card < m) :
    ∃ j₀ : Fin m, 4 + 2 * j₀.val ∉ R ∧ 5 + 2 * j₀.val ∉ R := by
  let pairSet (j : Fin m) : Finset ℕ := {4 + 2 * j.val, 5 + 2 * j.val}
  by_contra! hall
  have hne : ∀ j : Fin m, 1 ≤ (R ∩ pairSet j).card := fun j ↦ by
    by_cases h4 : 4 + 2 * j.val ∈ R
    · exact card_pos.mpr ⟨4 + 2 * j.val, mem_inter.mpr ⟨h4, by simp [pairSet]⟩⟩
    · exact card_pos.mpr ⟨5 + 2 * j.val, mem_inter.mpr ⟨hall j h4, by simp [pairSet]⟩⟩
  have hdisj : Pairwise fun i j : Fin m ↦ Disjoint (R ∩ pairSet i) (R ∩ pairSet j) :=
    fun i j hij ↦ disjoint_left.mpr fun x hxi hxj ↦ hij (Fin.ext (by
      have hi := (mem_inter.mp hxi).2
      have hj := (mem_inter.mp hxj).2
      simp only [pairSet, mem_insert, mem_singleton] at hi hj
      omega))
  have hle : m ≤ R.card := by
    calc m = ∑ _j : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, (R ∩ pairSet j).card := sum_le_sum fun j _ ↦ hne j
      _ = (Finset.univ.biUnion fun j : Fin m ↦ R ∩ pairSet j).card :=
          (card_biUnion fun _ _ _ _ hij ↦ hdisj hij).symm
      _ ≤ R.card := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_left)
  omega

/-- **`Ω(m)` cell-probe lower bound (even when `λ ∈ {0, 1}`).** For every Word-RAM program `P` and
`m ≥ 1`, there exists an `m`-arc list `arcs` on `Fin 2` (`r = 0`, `k = 1`) on which `P` cannot halt
within `m - 1` steps under `gabowWordBound 2 m 1` with a valid certificate. -/
theorem not_exists_sublinear_arc_wordRAM (P : WordRAM.Program) {m : ℕ} (hm : 1 ≤ m) :
    ∃ arcs : List (Fin 2 × Fin 2), arcs.length = m ∧
      ¬ ∃ outMem : ℕ → ℕ,
        P.OutputsWithin (gabowWordBound 2 m 1) (encodeDigraphProblem 2 arcs 0 1) (m - 1) outMem ∧
        DecodesCertifiedArborescenceOrCut 2 arcs 0 1 outMem := by
  let W := gabowWordBound 2 m 1
  let arcs₀ : List (Fin 2 × Fin 2) := List.replicate m (0, 0)
  have hlen₀ : arcs₀.length = m := List.length_replicate
  by_cases h₀ : ∃ outMem : ℕ → ℕ,
      P.OutputsWithin W (encodeDigraphProblem 2 arcs₀ 0 1) (m - 1) outMem ∧
      DecodesCertifiedArborescenceOrCut 2 arcs₀ 0 1 outMem
  · obtain ⟨outMem₀, ⟨_, _, st₀, hrun₀, _, rfl⟩, hdec₀⟩ := h₀
    have hconn₀ : rootedEdgeConnectivity (listArcFinset 2 arcs₀) (0 : Fin 2) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (rootedEdgeConnectivity_le_cutInDegree _ (X := ({1} : Finset (Fin 2)))
        (singleton_nonempty 1) (by decide)).trans_eq ?_
      rw [cutInDegree_listArcFinset, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp he
      decide
    have hflag₀ : st₀.mem (digraphOutBase m) = 0 := by
      have hiff := DecodesCertifiedArborescenceOrCut.eq_zero_iff_rootedEdgeConnectivity_lt
        (by decide : 2 ≤ 2) hdec₀
      rw [hlen₀] at hiff
      exact hiff.mpr (by omega)
    let R := WordRAM.readAddresses W P (m - 1)
      (WordRAM.initState (encodeDigraphProblem 2 arcs₀ 0 1))
    obtain ⟨j₀, hj₀4, hj₀5⟩ := exists_fin_disjoint_arcPair (m := m) R
      (Nat.lt_of_le_of_lt (WordRAM.card_readAddresses_le W P (m - 1) _) (by omega))
    let arcs₁ : List (Fin 2 × Fin 2) := arcs₀.set j₀.val (0, 1)
    have hlen₁ : arcs₁.length = m := by simp [arcs₁, hlen₀]
    refine ⟨arcs₁, hlen₁, ?_⟩
    rintro ⟨outMem₁, ⟨_, _, st₁, hrun₁, _, rfl⟩, hdec₁⟩
    have hagree : ∀ i : Fin m, i ≠ j₀ →
        arcs₀[i.val]'(by omega) = arcs₁[i.val]'(by omega) := fun i hij ↦ by
      simp only [arcs₁, List.getElem_set]
      split_ifs with h
      · exact (hij (Fin.ext h.symm)).elim
      · rfl
    have hread_eq : ∀ a ∈ R,
        (WordRAM.initState (encodeDigraphProblem 2 arcs₀ 0 1)).mem a =
          (WordRAM.initState (encodeDigraphProblem 2 arcs₁ 0 1)).mem a := fun a ha ↦
      initState_encodeDigraphProblem_eq_of_ne_arcPair hlen₀ hlen₁ hagree 0 1
        (fun h ↦ hj₀4 (h ▸ ha)) (fun h ↦ hj₀5 (h ▸ ha))
    obtain ⟨st₁', hrun₁', _, _, hmem_eq⟩ :=
      WordRAM.runSteps_congr_of_eq_on_readAddresses
        (st₁ := WordRAM.initState (encodeDigraphProblem 2 arcs₀ 0 1))
        (st₂ := WordRAM.initState (encodeDigraphProblem 2 arcs₁ 0 1)) rfl rfl hread_eq hrun₀
    rw [hrun₁] at hrun₁'
    injection hrun₁' with hEqSt
    subst hEqSt
    have hbase_init :
        (WordRAM.initState (encodeDigraphProblem 2 arcs₀ 0 1)).mem (digraphOutBase m) =
          (WordRAM.initState (encodeDigraphProblem 2 arcs₁ 0 1)).mem (digraphOutBase m) :=
      initState_encodeDigraphProblem_eq_of_ne_arcPair hlen₀ hlen₁ hagree 0 1
        (by rw [digraphOutBase]; omega) (by rw [digraphOutBase]; omega)
    have hflag₁_zero : st₁.mem (digraphOutBase m) = 0 :=
      (hmem_eq (digraphOutBase m) hbase_init).symm.trans hflag₀
    have hconn₁ : 1 ≤ rootedEdgeConnectivity (listArcFinset 2 arcs₁) (0 : Fin 2) := by
      obtain ⟨X, ⟨v, hvX⟩, hrX, hXeq⟩ :=
        exists_cutInDegree_eq_rootedEdgeConnectivity (listArcFinset 2 arcs₁) (0 : Fin 2)
      rw [← hXeq]
      have hv1 : v = 1 := by
        fin_cases v
        · exact (hrX hvX).elim
        · rfl
      subst hv1
      let a₀ : Σ u w, ListArcIdx 2 arcs₁ u w :=
        ⟨0, 1, ⟨⟨j₀.val, by omega⟩, by simp [arcs₁]⟩⟩
      exact card_pos.mpr ⟨a₀, mem_cutInArcs.mpr ⟨mem_listArcFinset 2 arcs₁ a₀, hrX, hvX⟩⟩
    have hiff₁ := DecodesCertifiedArborescenceOrCut.eq_one_iff_le_rootedEdgeConnectivity
      (by decide : 2 ≤ 2) hdec₁
    rw [hlen₁] at hiff₁
    have hflag₁_one : st₁.mem (digraphOutBase m) = 1 := hiff₁.mpr hconn₁
    omega
  · exact ⟨arcs₀, hlen₀, h₀⟩

/-- Zero execution steps never suffice to output a valid certificate for `arcs = []` and `k = 1`.
-/
theorem not_outputsWithin_zero_empty_arcs (P : WordRAM.Program) (W n : ℕ) (r : Fin n) :
    ¬ ∃ outMem : ℕ → ℕ,
      P.OutputsWithin W (encodeDigraphProblem n [] r 1) 0 outMem ∧
      DecodesCertifiedArborescenceOrCut n [] r 1 outMem := by
  rintro ⟨outMem, ⟨_, _, st, hrun, _, rfl⟩, hdec⟩
  rw [WordRAM.runSteps_zero] at hrun
  injection hrun with hEq
  subst hEq
  have hmem_ge : ∀ a : ℕ, 4 ≤ a →
      (WordRAM.initState (encodeDigraphProblem n [] r 1)).mem a = 0 := fun a ha ↦
    WordRAM.initState_mem_of_le (by simp [digraphOutBase]; omega)
  rcases hdec with ⟨h1, _⟩ | ⟨_, _, ⟨v, hv⟩, _⟩
  · have h4 := hmem_ge 4 (by omega)
    simp only [List.length_nil, digraphOutBase, Nat.mul_zero, Nat.add_zero] at h1
    omega
  · rw [mem_decodedCutSet_iff] at hv
    have hv0 := hmem_ge (digraphOutBase ([] : List (Fin n × Fin n)).length + 2 + v.val)
      (by simp [digraphOutBase]; omega)
    omega

/-- **Positive step-floor sharpness.** Any certified Word-RAM run on `arcs = []` with `k = 1`
executes at least `1` step, showing the positive floor is sharp when `m = 0` and `λ = 0`. -/
theorem one_le_steps_of_decodes_empty_arcs {P : WordRAM.Program} {W n steps : ℕ} {r : Fin n}
    {outMem : ℕ → ℕ} (hout : P.OutputsWithin W (encodeDigraphProblem n [] r 1) steps outMem)
    (hdec : DecodesCertifiedArborescenceOrCut n [] r 1 outMem) : 1 ≤ steps := by
  by_contra hlt
  obtain rfl : steps = 0 := by omega
  exact not_outputsWithin_zero_empty_arcs P W n r ⟨outMem, hout, hdec⟩

/-- **Vertex-count sharpness (`n ≥ 2`).** On `Fin 1`, no global cut exists. -/
theorem not_exists_isGlobalCut_fin_one : ¬ ∃ S : Finset (Fin 1), TauCeti.IsGlobalCut S := by
  rw [TauCeti.exists_isGlobalCut_iff_nontrivial]
  exact not_nontrivial (Fin 1)

end BaseCasesAndLowerBounds

end PaperLib.Combinatorics.Network
