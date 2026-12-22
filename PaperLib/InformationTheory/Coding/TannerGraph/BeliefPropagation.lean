module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Tanner Graphs and Iterative Belief Propagation for Linear Codes

This module formalizes bipartite Tanner graphs of parity-check matrices and iterative
message-passing belief propagation (sum-product and min-sum) on canonical `TauCeti` and `Mathlib`
carriers:

1. **Tanner graph of a parity-check matrix**: `PaperLib.InformationTheory.tannerGraph` associates to
   any matrix $H \in F^{\rho \times \iota}$ the simple bipartite graph on $\iota \oplus \rho$
   joining variable node `Sum.inl v` to check node `Sum.inr c` iff $H_{c,v} \neq 0$, together
   with `PaperLib.InformationTheory.tannerGraph_isBipartiteWith`,
   `PaperLib.InformationTheory.TannerEdge`, and incident edge finsets
   `PaperLib.InformationTheory.varTannerEdges` and `PaperLib.InformationTheory.chkTannerEdges`.
2. **Sum-product and min-sum belief propagation**: extrinsic variable-to-check updates
   `PaperLib.InformationTheory.bpVarToCheck`, hyperbolic sum-product check-to-variable updates
   `PaperLib.InformationTheory.bpCheckToVar`, guarded min-sum check-to-variable updates
   `PaperLib.InformationTheory.bpMinSumCheckToVar`, marginal log-likelihood readouts
   `PaperLib.InformationTheory.bpOutput`, iterative trajectories
   `PaperLib.InformationTheory.bpIterate` / `PaperLib.InformationTheory.bpDecode`, and fixed points
   `PaperLib.InformationTheory.IsBPFixedPoint`.
3. **Well-posedness and fixed-point invariance**: $\tanh$-product contraction into $(-1, 1)$,
   fixed-point characterization `PaperLib.InformationTheory.isBPFixedPoint_iff_bpStep_eq`, and
   trajectory stationarity `PaperLib.InformationTheory.bpIterate_eq_of_isBPFixedPoint`, accompanied
   by private $[3, 1, 3]$ and $[7, 4, 3]$ binary Hamming sanity checks.

## Main definitions

* `PaperLib.InformationTheory.tannerGraph`, `PaperLib.InformationTheory.TannerEdge`,
  `PaperLib.InformationTheory.tannerEdgeEquivSubtype`,
  `PaperLib.InformationTheory.varTannerEdges`, `PaperLib.InformationTheory.chkTannerEdges`,
  `PaperLib.InformationTheory.tannerGraphNeighborSetInlEquiv`,
  `PaperLib.InformationTheory.tannerGraphNeighborSetInrEquiv`.
* `PaperLib.InformationTheory.bpVarToCheck`, `PaperLib.InformationTheory.bpCheckToVar`,
  `PaperLib.InformationTheory.bpMinSumCheckToVar`, `PaperLib.InformationTheory.bpOutput`,
  `PaperLib.InformationTheory.bpStep`, `PaperLib.InformationTheory.bpIterate`,
  `PaperLib.InformationTheory.bpDecode`, `PaperLib.InformationTheory.IsBPFixedPoint`.

## Main results

* `PaperLib.InformationTheory.tannerGraph_def`,
  `PaperLib.InformationTheory.tannerGraph_adj_inl_inr`,
  `PaperLib.InformationTheory.tannerGraph_adj_inr_inl`,
  `PaperLib.InformationTheory.tannerGraph_adj_inl_inl`,
  `PaperLib.InformationTheory.tannerGraph_adj_inr_inr`,
  `PaperLib.InformationTheory.tannerGraph_isBipartiteWith`,
  `PaperLib.InformationTheory.tannerGraph_isBipartite`, `PaperLib.InformationTheory.TannerEdge.ext`,
  `PaperLib.InformationTheory.tannerGraph_adj_inl_inr_iff_exists_tannerEdge`,
  `PaperLib.InformationTheory.mem_varTannerEdges_iff`,
  `PaperLib.InformationTheory.mem_chkTannerEdges_iff`.
* `PaperLib.InformationTheory.abs_prod_tanh_le_one`,
  `PaperLib.InformationTheory.abs_prod_tanh_lt_one`,
  `PaperLib.InformationTheory.isBPFixedPoint_iff`,
  `PaperLib.InformationTheory.isBPFixedPoint_iff_bpStep_eq`,
  `PaperLib.InformationTheory.bpIterate_eq_of_isBPFixedPoint`,
  `PaperLib.InformationTheory.bpDecode_zero_eq`.

* module scope and overview.
* `PaperLib.InformationTheory.tannerGraph`,
  `PaperLib.InformationTheory.TannerEdge`, `PaperLib.InformationTheory.varTannerEdges`,
  `PaperLib.InformationTheory.chkTannerEdges`.
* `PaperLib.InformationTheory.tannerGraph_isBipartiteWith`,
  `PaperLib.InformationTheory.tannerGraph_isBipartite`,
  `PaperLib.InformationTheory.tannerGraph_adj_inl_inr_iff_exists_tannerEdge`,
  `PaperLib.InformationTheory.tannerGraphNeighborSetInlEquiv`,
  `PaperLib.InformationTheory.tannerGraphNeighborSetInrEquiv`.
* `PaperLib.InformationTheory.bpVarToCheck`,
  `PaperLib.InformationTheory.bpCheckToVar`, `PaperLib.InformationTheory.bpMinSumCheckToVar`,
  `PaperLib.InformationTheory.bpOutput`, `PaperLib.InformationTheory.bpStep`,
  `PaperLib.InformationTheory.bpIterate`, `PaperLib.InformationTheory.bpDecode`,
  `PaperLib.InformationTheory.IsBPFixedPoint`.
* `PaperLib.InformationTheory.abs_prod_tanh_le_one`,
  `PaperLib.InformationTheory.abs_prod_tanh_lt_one`,
  `PaperLib.InformationTheory.isBPFixedPoint_iff_bpStep_eq`,
  `PaperLib.InformationTheory.bpIterate_eq_of_isBPFixedPoint`,
  `PaperLib.InformationTheory.bpDecode_zero_eq`.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library 16, North-Holland, Amsterdam, 1977,
  DOI `10.1016/s0924-6509(08)x7030-8`.
* S. K. Chilappagari, M. Chertkov, M. G. Stepanov, and B. Vasić,
  *Instanton-based techniques for analysis and reduction of error floors of LDPC codes*,
  IEEE Journal on Selected Areas in Communications 27 (2009), 855–865,
  DOI `10.1109/jsac.2009.090804`.
* Hung T. Nguyen, Steven Bottone, Kwang Taik Kim, Mung Chiang, H. Vincent Poor, *Adversarial
  Neural Networks for Error Correcting Codes*, arXiv:2112.11491 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Tanner graph of a parity-check matrix -/

section TannerGraphDefs

variable {F ι ρ : Type*} [Zero F]

/-- The bipartite **Tanner graph** of a parity-check matrix `H : Matrix ρ ι F`, with variable
vertices `Sum.inl v` and check vertices `Sum.inr c` adjacent iff `H c v ≠ 0`. -/
@[expose]
def tannerGraph (H : Matrix ρ ι F) : SimpleGraph (ι ⊕ ρ) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr c => H c v ≠ 0
    | Sum.inr c, Sum.inl v => H c v ≠ 0
    | _, _ => False
  symm := { symm := by intro x y h; cases x <;> cases y <;> exact h }
  loopless := { irrefl := by intro x h; cases x <;> exact h }

/-- Definitional unfolding of `tannerGraph`. -/
theorem tannerGraph_def (H : Matrix ρ ι F) :
    tannerGraph H =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl v, Sum.inr c => H c v ≠ 0
          | Sum.inr c, Sum.inl v => H c v ≠ 0
          | _, _ => False
        symm := { symm := by intro x y h; cases x <;> cases y <;> exact h }
        loopless := { irrefl := by intro x h; cases x <;> exact h } } :=
  rfl

/-- Variable node `Sum.inl v` and check node `Sum.inr c` are adjacent in `tannerGraph H` iff
`H c v ≠ 0`. -/
@[simp, grind =]
theorem tannerGraph_adj_inl_inr (H : Matrix ρ ι F) (v : ι) (c : ρ) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v ≠ 0 :=
  Iff.rfl

/-- Check node `Sum.inr c` and variable node `Sum.inl v` are adjacent in `tannerGraph H` iff
`H c v ≠ 0`. -/
@[simp, grind =]
theorem tannerGraph_adj_inr_inl (H : Matrix ρ ι F) (c : ρ) (v : ι) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v ≠ 0 :=
  Iff.rfl

/-- No two variable nodes are adjacent in `tannerGraph H`. -/
@[simp]
theorem tannerGraph_adj_inl_inl (H : Matrix ρ ι F) (v₁ v₂ : ι) :
    ¬ (tannerGraph H).Adj (Sum.inl v₁) (Sum.inl v₂) :=
  fun h ↦ h

/-- No two check nodes are adjacent in `tannerGraph H`. -/
@[simp]
theorem tannerGraph_adj_inr_inr (H : Matrix ρ ι F) (c₁ c₂ : ρ) :
    ¬ (tannerGraph H).Adj (Sum.inr c₁) (Sum.inr c₂) :=
  fun h ↦ h

/-- The Tanner graph `tannerGraph H` is bipartite with vertex parts `Set.range Sum.inl`
(variable nodes) and `Set.range Sum.inr` (check nodes). -/
theorem tannerGraph_isBipartiteWith (H : Matrix ρ ι F) :
    SimpleGraph.IsBipartiteWith (tannerGraph H) (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hv⟩ ⟨_, hc⟩ ↦ Sum.inl_ne_inr (hv.trans hc.symm)
  mem_of_adj x y h := by
    cases x with
    | inl v =>
      cases y with
      | inl v' => exact False.elim h
      | inr c => exact Or.inl ⟨⟨v, rfl⟩, ⟨c, rfl⟩⟩
    | inr c =>
      cases y with
      | inl v => exact Or.inr ⟨⟨c, rfl⟩, ⟨v, rfl⟩⟩
      | inr c' => exact False.elim h

/-- Every Tanner graph `tannerGraph H` is 2-colorable (`SimpleGraph.IsBipartite`). -/
theorem tannerGraph_isBipartite (H : Matrix ρ ι F) :
    (tannerGraph H).IsBipartite :=
  (tannerGraph_isBipartiteWith H).isBipartite

/-- An undirected edge of `tannerGraph H` represented as an incident variable-check pair
`(var, chk)` with `H chk var ≠ 0`. -/
@[ext]
structure TannerEdge (H : Matrix ρ ι F) where
  /-- Variable-node endpoint of the Tanner edge. -/
  var : ι
  /-- Check-node endpoint of the Tanner edge. -/
  chk : ρ
  /-- Parity-check incidence condition `H chk var ≠ 0`. -/
  ne_zero : H chk var ≠ 0

/-- Equivalence between `TannerEdge H` and the subtype `{ p : ι × ρ // H p.2 p.1 ≠ 0 }`. -/
@[expose]
def tannerEdgeEquivSubtype (H : Matrix ρ ι F) :
    TannerEdge H ≃ { p : ι × ρ // H p.2 p.1 ≠ 0 } where
  toFun e := ⟨(e.var, e.chk), e.ne_zero⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨⟨v, c⟩, h⟩; rfl

@[simp]
theorem tannerEdgeEquivSubtype_apply (H : Matrix ρ ι F) (e : TannerEdge H) :
    (tannerEdgeEquivSubtype H e).val = (e.var, e.chk) :=
  rfl

@[simp]
theorem tannerEdgeEquivSubtype_symm_var (H : Matrix ρ ι F)
    (p : { p : ι × ρ // H p.2 p.1 ≠ 0 }) :
    ((tannerEdgeEquivSubtype H).symm p).var = p.val.1 :=
  rfl

@[simp]
theorem tannerEdgeEquivSubtype_symm_chk (H : Matrix ρ ι F)
    (p : { p : ι × ρ // H p.2 p.1 ≠ 0 }) :
    ((tannerEdgeEquivSubtype H).symm p).chk = p.val.2 :=
  rfl

/-- Decidable equality on `TannerEdge H`. -/
instance instDecidableEqTannerEdge [DecidableEq ι] [DecidableEq ρ] (H : Matrix ρ ι F) :
    DecidableEq (TannerEdge H) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.var = e₂.var ∧ e₁.chk = e₂.chk)
    ⟨fun h ↦ TannerEdge.ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite enumeration of `TannerEdge H`. -/
instance instFintypeTannerEdge [Fintype ι] [Fintype ρ] [DecidableEq F] (H : Matrix ρ ι F) :
    Fintype (TannerEdge H) :=
  Fintype.ofEquiv { p : ι × ρ // H p.2 p.1 ≠ 0 } (tannerEdgeEquivSubtype H).symm

/-- Adjacency in `tannerGraph H` between `Sum.inl v` and `Sum.inr c` is equivalent to the
existence of a `TannerEdge H` with endpoints `v` and `c`. -/
theorem tannerGraph_adj_inl_inr_iff_exists_tannerEdge (H : Matrix ρ ι F) (v : ι) (c : ρ) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔
      ∃ e : TannerEdge H, e.var = v ∧ e.chk = c := by
  rw [tannerGraph_adj_inl_inr]
  exact ⟨fun h ↦ ⟨⟨v, c, h⟩, rfl, rfl⟩, fun ⟨e, hv, hc⟩ ↦ hv ▸ hc ▸ e.ne_zero⟩

end TannerGraphDefs

/-! ### Incident edge finsets and belief propagation operators -/

section BeliefPropagation

variable {F ι ρ : Type*} [Zero F] [Fintype ι] [Fintype ρ] [DecidableEq F]

/-- Finset of all Tanner edges incident to variable node `v : ι`. -/
@[expose]
def varTannerEdges [DecidableEq ι] (H : Matrix ρ ι F) (v : ι) : Finset (TannerEdge H) :=
  Finset.univ.filter fun e ↦ e.var = v

/-- Definitional unfolding of `varTannerEdges`. -/
theorem varTannerEdges_def [DecidableEq ι] (H : Matrix ρ ι F) (v : ι) :
    varTannerEdges H v = Finset.univ.filter fun e ↦ e.var = v :=
  rfl

/-- Membership characterization for `varTannerEdges`. -/
@[simp, grind =]
theorem mem_varTannerEdges_iff [DecidableEq ι] (H : Matrix ρ ι F) (v : ι) (e : TannerEdge H) :
    e ∈ varTannerEdges H v ↔ e.var = v := by
  simp [varTannerEdges_def]

/-- Finset of all Tanner edges incident to check node `c : ρ`. -/
@[expose]
def chkTannerEdges [DecidableEq ρ] (H : Matrix ρ ι F) (c : ρ) : Finset (TannerEdge H) :=
  Finset.univ.filter fun e ↦ e.chk = c

/-- Definitional unfolding of `chkTannerEdges`. -/
theorem chkTannerEdges_def [DecidableEq ρ] (H : Matrix ρ ι F) (c : ρ) :
    chkTannerEdges H c = Finset.univ.filter fun e ↦ e.chk = c :=
  rfl

/-- Membership characterization for `chkTannerEdges`. -/
@[simp, grind =]
theorem mem_chkTannerEdges_iff [DecidableEq ρ] (H : Matrix ρ ι F) (c : ρ) (e : TannerEdge H) :
    e ∈ chkTannerEdges H c ↔ e.chk = c := by
  simp [chkTannerEdges_def]

/-- Bijection between the neighbor set of variable node `Sum.inl v` in `tannerGraph H` and the
incident edge finset `varTannerEdges H v`. -/
@[expose]
def tannerGraphNeighborSetInlEquiv [DecidableEq ι] (H : Matrix ρ ι F) (v : ι) :
    (tannerGraph H).neighborSet (Sum.inl v) ≃ varTannerEdges H v where
  toFun u := match u with
    | ⟨Sum.inl _, hu⟩ => False.elim ((SimpleGraph.mem_neighborSet _ _ _).mp hu)
    | ⟨Sum.inr c, hu⟩ =>
      ⟨⟨v, c, (SimpleGraph.mem_neighborSet _ _ _).mp hu⟩, (mem_varTannerEdges_iff H v _).mpr rfl⟩
  invFun e := ⟨Sum.inr e.val.chk, by
    rw [SimpleGraph.mem_neighborSet, tannerGraph_adj_inl_inr]
    have hne := e.val.ne_zero
    rw [(mem_varTannerEdges_iff H v e.val).mp e.property] at hne
    exact hne⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    cases u with
    | inl v' => exact False.elim ((SimpleGraph.mem_neighborSet _ _ _).mp hu)
    | inr c => rfl
  right_inv e := by
    ext
    · exact ((mem_varTannerEdges_iff H v e.val).mp e.property).symm
    · rfl

/-- Bijection between the neighbor set of check node `Sum.inr c` in `tannerGraph H` and the
incident edge finset `chkTannerEdges H c`. -/
@[expose]
def tannerGraphNeighborSetInrEquiv [DecidableEq ρ] (H : Matrix ρ ι F) (c : ρ) :
    (tannerGraph H).neighborSet (Sum.inr c) ≃ chkTannerEdges H c where
  toFun u := match u with
    | ⟨Sum.inl v, hu⟩ =>
      ⟨⟨v, c, (SimpleGraph.mem_neighborSet _ _ _).mp hu⟩, (mem_chkTannerEdges_iff H c _).mpr rfl⟩
    | ⟨Sum.inr _, hu⟩ => False.elim ((SimpleGraph.mem_neighborSet _ _ _).mp hu)
  invFun e := ⟨Sum.inl e.val.var, by
    rw [SimpleGraph.mem_neighborSet, tannerGraph_adj_inr_inl]
    have hne := e.val.ne_zero
    rw [(mem_chkTannerEdges_iff H c e.val).mp e.property] at hne
    exact hne⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    cases u with
    | inl v => rfl
    | inr c' => exact False.elim ((SimpleGraph.mem_neighborSet _ _ _).mp hu)
  right_inv e := by
    ext
    · rfl
    · exact ((mem_chkTannerEdges_iff H c e.val).mp e.property).symm

/-- Marginal log-likelihood readout at variable node `v` from channel LLR `l` and incoming
check-to-variable messages `mCV`. -/
@[expose]
def bpOutput [DecidableEq ι] (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ)
    (v : ι) : ℝ :=
  l v + ∑ e ∈ varTannerEdges H v, mCV e

/-- Definitional unfolding of `bpOutput`. -/
theorem bpOutput_def [DecidableEq ι] (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ)
    (v : ι) :
    bpOutput H l mCV v = l v + ∑ e ∈ varTannerEdges H v, mCV e :=
  rfl

section Operators

variable [DecidableEq ι] [DecidableEq ρ]

/-- Extrinsic variable-to-check belief propagation message along `e = (v, c)`:
`l v + ∑ e' ∈ (varTannerEdges H v).erase e, mCV e'`. -/
@[expose]
def bpVarToCheck (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ)
    (e : TannerEdge H) : ℝ :=
  l e.var + ∑ e' ∈ (varTannerEdges H e.var).erase e, mCV e'

/-- Definitional unfolding of `bpVarToCheck`. -/
theorem bpVarToCheck_def (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ)
    (e : TannerEdge H) :
    bpVarToCheck H l mCV e =
      l e.var + ∑ e' ∈ (varTannerEdges H e.var).erase e, mCV e' :=
  rfl

/-- Extrinsic sum-product check-to-variable belief propagation message along `e = (v, c)`:
`2 * Real.artanh (∏ e' ∈ (chkTannerEdges H c).erase e, Real.tanh (mVC e' / 2))`. -/
@[expose]
noncomputable def bpCheckToVar (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) : ℝ :=
  2 * Real.artanh (∏ e' ∈ (chkTannerEdges H e.chk).erase e, Real.tanh (mVC e' / 2))

/-- Definitional unfolding of `bpCheckToVar`. -/
theorem bpCheckToVar_def (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) :
    bpCheckToVar H mVC e =
      2 * Real.artanh (∏ e' ∈ (chkTannerEdges H e.chk).erase e, Real.tanh (mVC e' / 2)) :=
  rfl

/-- Extrinsic min-sum check-to-variable message along `e = (v, c)`, returning `0` when check
node `e.chk` has no other incident edges. -/
@[expose]
noncomputable def bpMinSumCheckToVar (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) : ℝ :=
  let nbrs := (chkTannerEdges H e.chk).erase e
  if h : nbrs.Nonempty then
    (nbrs.inf' h fun e' ↦ |mVC e'|) * ∏ e' ∈ nbrs, Real.sign (mVC e')
  else 0

/-- Definitional unfolding of `bpMinSumCheckToVar`. -/
theorem bpMinSumCheckToVar_def (H : Matrix ρ ι F) (mVC : TannerEdge H → ℝ)
    (e : TannerEdge H) :
    bpMinSumCheckToVar H mVC e =
      let nbrs := (chkTannerEdges H e.chk).erase e
      if h : nbrs.Nonempty then
        (nbrs.inf' h fun e' ↦ |mVC e'|) * ∏ e' ∈ nbrs, Real.sign (mVC e')
      else 0 :=
  rfl

/-- One full synchronous sum-product belief propagation iteration on check-to-variable messages. -/
@[expose]
noncomputable def bpStep (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ) :
    TannerEdge H → ℝ :=
  bpCheckToVar H (bpVarToCheck H l mCV)

/-- Definitional unfolding of `bpStep`. -/
theorem bpStep_def (H : Matrix ρ ι F) (l : ι → ℝ) (mCV : TannerEdge H → ℝ) :
    bpStep H l mCV = bpCheckToVar H (bpVarToCheck H l mCV) :=
  rfl

/-- `L`-iteration synchronous sum-product check-to-variable message trajectory initialized at
`0`. -/
@[expose]
noncomputable def bpIterate (H : Matrix ρ ι F) (l : ι → ℝ) : ℕ → (TannerEdge H → ℝ)
  | 0 => fun _ ↦ 0
  | L + 1 => bpStep H l (bpIterate H l L)

/-- Zero-iteration base equation for `bpIterate`. -/
@[simp]
theorem bpIterate_zero (H : Matrix ρ ι F) (l : ι → ℝ) :
    bpIterate H l 0 = fun _ ↦ 0 :=
  rfl

/-- Successor recurrence equation for `bpIterate`. -/
@[simp]
theorem bpIterate_succ (H : Matrix ρ ι F) (l : ι → ℝ) (L : ℕ) :
    bpIterate H l (L + 1) = bpStep H l (bpIterate H l L) :=
  rfl

/-- Marginal log-likelihood output after `L` iterations of sum-product belief propagation. -/
@[expose]
noncomputable def bpDecode (H : Matrix ρ ι F) (l : ι → ℝ) (L : ℕ) (v : ι) : ℝ :=
  bpOutput H l (bpIterate H l L) v

/-- Definitional unfolding of `bpDecode`. -/
theorem bpDecode_def (H : Matrix ρ ι F) (l : ι → ℝ) (L : ℕ) (v : ι) :
    bpDecode H l L v = bpOutput H l (bpIterate H l L) v :=
  rfl

/-- At `L = 0` iterations, `bpDecode H l 0` returns the channel log-likelihood ratios `l`. -/
@[simp]
theorem bpDecode_zero_eq (H : Matrix ρ ι F) (l : ι → ℝ) :
    bpDecode H l 0 = l := by
  ext v
  simp [bpDecode_def, bpOutput_def]

/-- Predicate asserting that `(mVC, mCV)` is a fixed point of sum-product belief propagation for
parity-check matrix `H` and channel log-likelihood ratios `l`. -/
@[expose]
def IsBPFixedPoint (H : Matrix ρ ι F) (l : ι → ℝ)
    (mVC mCV : TannerEdge H → ℝ) : Prop :=
  (∀ e, mVC e = bpVarToCheck H l mCV e) ∧ (∀ e, mCV e = bpCheckToVar H mVC e)

/-- Definitional unfolding of `IsBPFixedPoint`. -/
theorem isBPFixedPoint_def (H : Matrix ρ ι F) (l : ι → ℝ)
    (mVC mCV : TannerEdge H → ℝ) :
    IsBPFixedPoint H l mVC mCV =
      ((∀ e, mVC e = bpVarToCheck H l mCV e) ∧ (∀ e, mCV e = bpCheckToVar H mVC e)) :=
  rfl

/-- Component characterization of `IsBPFixedPoint`. -/
@[grind =]
theorem isBPFixedPoint_iff (H : Matrix ρ ι F) (l : ι → ℝ)
    (mVC mCV : TannerEdge H → ℝ) :
    IsBPFixedPoint H l mVC mCV ↔
      (∀ e, mVC e = bpVarToCheck H l mCV e) ∧ (∀ e, mCV e = bpCheckToVar H mVC e) :=
  Iff.rfl

/-- A check-to-variable message vector `mCV` is fixed by `bpStep H l` iff `(bpVarToCheck H l mCV,
mCV)` is a belief propagation fixed point. -/
theorem isBPFixedPoint_iff_bpStep_eq (H : Matrix ρ ι F) (l : ι → ℝ)
    (mCV : TannerEdge H → ℝ) :
    (∃ mVC, IsBPFixedPoint H l mVC mCV) ↔ bpStep H l mCV = mCV := by
  constructor
  · rintro ⟨mVC, hvc, hcv⟩
    ext e
    have hm : mVC = bpVarToCheck H l mCV := funext hvc
    rw [bpStep_def, ← hm, ← hcv e]
  · intro hstep
    refine ⟨bpVarToCheck H l mCV, fun _ ↦ rfl, fun e ↦ ?_⟩
    exact (congrFun hstep e).symm

/-- Iterating `bpStep H l` from a fixed point `mCV` leaves `mCV` invariant at every iteration. -/
theorem bpIterate_eq_of_isBPFixedPoint (H : Matrix ρ ι F) (l : ι → ℝ)
    {mVC mCV : TannerEdge H → ℝ} (hfp : IsBPFixedPoint H l mVC mCV) (t : ℕ) :
    Nat.iterate (bpStep H l) t mCV = mCV := by
  have hstep : bpStep H l mCV = mCV :=
    (isBPFixedPoint_iff_bpStep_eq H l mCV).mp ⟨mVC, hfp⟩
  exact Function.iterate_fixed hstep t

end Operators

/-- Every finite product of `Real.tanh` values has absolute value at most `1`. -/
theorem abs_prod_tanh_le_one {α : Type*} (s : Finset α) (f : α → ℝ) :
    |∏ x ∈ s, Real.tanh (f x)| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha_le : |Real.tanh (f a)| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh (f a), Real.tanh_lt_one (f a)⟩).le
    calc
      |Real.tanh (f a)| * |∏ x ∈ t, Real.tanh (f x)|
        ≤ 1 * 1 := mul_le_mul ha_le ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Every nonempty finite product of `Real.tanh` values has absolute value strictly less than
`1`, so it lies in `Set.Ioo (-1) 1`. -/
theorem abs_prod_tanh_lt_one {α : Type*} {s : Finset α}
    (hs : s.Nonempty) (f : α → ℝ) :
    |∏ x ∈ s, Real.tanh (f x)| < 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a t ha _ =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha_lt : |Real.tanh (f a)| < 1 := abs_lt.mpr
      ⟨Real.neg_one_lt_tanh (f a), Real.tanh_lt_one (f a)⟩
    calc
      |Real.tanh (f a)| * |∏ x ∈ t, Real.tanh (f x)|
        ≤ |Real.tanh (f a)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_prod_tanh_le_one t f) (abs_nonneg _)
      _ < 1 := by simpa using ha_lt

end BeliefPropagation

/-! ### Binary Hamming Tanner graphs and fixed-point witnesses -/

section Witnesses

private def hammingTwoParityCheck : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 1

private def hammingThreeParityCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 0 | 0, 6 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1

private lemma hammingTwoParityCheck_card_edges :
    Fintype.card (TannerEdge hammingTwoParityCheck) = 4 := by
  decide

private lemma hammingThreeParityCheck_card_edges :
    Fintype.card (TannerEdge hammingThreeParityCheck) = 12 := by
  decide

/-- Concrete $[3, 1, 3]$ and $[7, 4, 3]$ binary Hamming parity-check Tanner graph witness:
`tannerGraph hammingTwoParityCheck` is bipartite with `4` Tanner edges, non-adjacent variable
nodes, and `tannerGraph hammingThreeParityCheck` has `12` Tanner edges. -/
private theorem exists_hammingTwo_tannerGraph_witness :
    ∃ (H₂ : Matrix (Fin 2) (Fin 3) (ZMod 2)) (H₃ : Matrix (Fin 3) (Fin 7) (ZMod 2)),
      SimpleGraph.IsBipartiteWith (tannerGraph H₂) (Set.range Sum.inl) (Set.range Sum.inr) ∧
      Fintype.card (TannerEdge H₂) = 4 ∧
      ¬ (tannerGraph H₂).Adj (Sum.inl 0) (Sum.inl 1) ∧
      Fintype.card (TannerEdge H₃) = 12 :=
  ⟨hammingTwoParityCheck, hammingThreeParityCheck,
    tannerGraph_isBipartiteWith hammingTwoParityCheck,
    hammingTwoParityCheck_card_edges,
    tannerGraph_adj_inl_inl hammingTwoParityCheck 0 1,
    hammingThreeParityCheck_card_edges⟩

private def hammingTwoFixedVC (e : TannerEdge hammingTwoParityCheck) : ℝ :=
  if e.var = 2 then 2 else 1

private def hammingTwoFixedCV (e : TannerEdge hammingTwoParityCheck) : ℝ :=
  if e.var = 2 then 1 else 2

private def hammingTwoVarErase (e : TannerEdge hammingTwoParityCheck) :
    Finset (TannerEdge hammingTwoParityCheck) :=
  match e.var, e.chk with
  | 2, 0 => {⟨2, 1, by decide⟩}
  | 2, 1 => {⟨2, 0, by decide⟩}
  | _, _ => ∅

private def hammingTwoChkErase (e : TannerEdge hammingTwoParityCheck) :
    Finset (TannerEdge hammingTwoParityCheck) :=
  match e.var, e.chk with
  | 2, 0 => {⟨0, 0, by decide⟩}
  | 2, 1 => {⟨1, 1, by decide⟩}
  | 0, 0 => {⟨2, 0, by decide⟩}
  | 1, 1 => {⟨2, 1, by decide⟩}
  | _, _ => ∅

private lemma erase_varTannerEdges_hammingTwo :
    ∀ e : TannerEdge hammingTwoParityCheck,
      (varTannerEdges hammingTwoParityCheck e.var).erase e = hammingTwoVarErase e := by
  decide

private lemma erase_chkTannerEdges_hammingTwo :
    ∀ e : TannerEdge hammingTwoParityCheck,
      (chkTannerEdges hammingTwoParityCheck e.chk).erase e = hammingTwoChkErase e := by
  decide

/-- Non-trivial belief propagation fixed-point witness on the $[3, 1, 3]$ Tanner graph with
unit channel log-likelihood ratios: exhibits an explicit nonzero fixed point `(mVC, mCV)` while
verifying that `(0, 0)` is not a fixed point. -/
private theorem exists_hammingTwo_bpFixedPoint_witness :
    ∃ (H : Matrix (Fin 2) (Fin 3) (ZMod 2)) (l : Fin 3 → ℝ)
      (mVC mCV : TannerEdge H → ℝ),
      IsBPFixedPoint H l mVC mCV ∧ mCV ≠ 0 ∧ ¬ IsBPFixedPoint H l 0 0 := by
  refine ⟨hammingTwoParityCheck, fun _ ↦ 1, hammingTwoFixedVC, hammingTwoFixedCV,
    ⟨fun e ↦ ?_, fun e ↦ ?_⟩, ?_, ?_⟩
  · rw [bpVarToCheck_def, erase_varTannerEdges_hammingTwo]
    rcases e with ⟨v, c, h⟩
    fin_cases v <;> fin_cases c
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoVarErase]
    · exact absurd (by decide : hammingTwoParityCheck 1 0 = 0) h
    · exact absurd (by decide : hammingTwoParityCheck 0 1 = 0) h
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoVarErase]
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoVarErase]; norm_num
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoVarErase]; norm_num
  · rw [bpCheckToVar_def, erase_chkTannerEdges_hammingTwo]
    rcases e with ⟨v, c, h⟩
    fin_cases v <;> fin_cases c
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoChkErase, Real.artanh_tanh]
    · exact absurd (by decide : hammingTwoParityCheck 1 0 = 0) h
    · exact absurd (by decide : hammingTwoParityCheck 0 1 = 0) h
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoChkErase, Real.artanh_tanh]
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoChkErase, Real.artanh_tanh]
    · simp [hammingTwoFixedVC, hammingTwoFixedCV, hammingTwoChkErase, Real.artanh_tanh]
  · intro hzero
    have he : hammingTwoFixedCV ⟨0, 0, by decide⟩ = 0 := congrFun hzero ⟨0, 0, by decide⟩
    norm_num [hammingTwoFixedCV] at he
  · rintro ⟨hvc, _⟩
    have he := hvc ⟨0, 0, by decide⟩
    rw [bpVarToCheck_def, erase_varTannerEdges_hammingTwo] at he
    norm_num [hammingTwoVarErase] at he

end Witnesses

end PaperLib.InformationTheory
