module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.SimpleGraph.Contractibility
public import PaperLib.Computability.Complexity.KColoring
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Fixed-Pattern Graph Contractibility in NP and Restricted Graph Classes

This module formulates the fixed-pattern `H`-contractibility decision problem
(`graphContractibility H`) and its restrictions to bipartite graphs and to `K_r`-free graphs of
diameter `d` on `SimpleGraph.FinGraph` under the canonical row-major adjacency-matrix encoding
`SimpleGraph.encodeFinGraph`, proving polynomial-time verification (`InNP`), polynomial-time
recognition (`InP`) of `K_4`-free graphs and diameter-`2` graphs, and simultaneous decision-language
and promise-problem `NP`-completeness transfer under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.graphContractibility`: encoded finite simple graphs contractible to a
  fixed pattern graph `H`.
* `PaperLib.Computability.bipartiteGraphContractibility`: restriction of `graphContractibility H`
  to bipartite graphs.
* `PaperLib.Computability.cliqueFreeDiamGraphContractibility`: restriction of
  `graphContractibility H` to `K_r`-free graphs of extended diameter `d`.
* `PaperLib.Computability.cliqueFreeFourBool`, `PaperLib.Computability.diamTwoBool`:
  polynomial-time decision procedures for `CliqueFree 4` and diameter `2` on `SimpleGraph.FinGraph`.
* `PaperLib.Computability.ContractPromiseProblem`: promise problems and `PromiseNP` / promise
  `NP`-hardness transfer.

## Main results

* `PaperLib.Computability.graphContractibility_mem_NP`: for every finite simple graph `H`,
  `InNP SimpleGraph.encodeFinGraph (graphContractibility H)`, verified via fiber labels and
  spanning-tree depths.
* `PaperLib.Computability.bipartiteGraphContractibility_mem_NP`: for every finite simple graph `H`,
  `InNP SimpleGraph.encodeFinGraph (bipartiteGraphContractibility H)`.
* `PaperLib.Computability.cliqueFreeFour_mem_P`, `PaperLib.Computability.diamTwo_mem_P`,
  `PaperLib.Computability.cliqueFreeFourDiamTwoContractibility_mem_NP`: `CliqueFree 4` and diameter
  `2` lie in `InP SimpleGraph.encodeFinGraph`, and
  `InNP SimpleGraph.encodeFinGraph (cliqueFreeDiamGraphContractibility 4 2 H)`.
* `PaperLib.Computability.npComplete_restricted_graphContractibility`,
  `PaperLib.Computability.promiseNPHard_restricted_graphContractibility`: a class-preserving
  polynomial-time reduction proves `NP`-completeness of both the restricted and unrestricted
  `H`-contractibility languages, as well as promise `NP` membership and promise `NP`-hardness of
  the restricted promise problem.

## References

* A. E. Brouwer and H. J. Veldman, *Contractibility and NP-completeness*, J. Graph Theory **11**
  (1987), no. 1, 71–79, doi:10.1002/jgt.3190110111.
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, ISBN 0-7167-1045-5 (problem GT51).
-/

public section

namespace PaperLib.Computability

open PaperLib.SimpleGraph _root_.SimpleGraph _root_.Computability

/-! ### 1. Fixed-Pattern Graph Contractibility Languages -/

/-- The fixed-pattern `H`-contractibility problem on encoded finite simple graphs: `G` belongs to
`graphContractibility H` when `G.2` is contractible to `H`. -/
@[expose] def graphContractibility {W : Type*} (H : _root_.SimpleGraph W) :
    Set _root_.SimpleGraph.FinGraph :=
  {G | IsContractibleTo G.2 H}

/-- The `H`-contractibility problem restricted to bipartite graphs. -/
@[expose] def bipartiteGraphContractibility {W : Type*} (H : _root_.SimpleGraph W) :
    Set _root_.SimpleGraph.FinGraph :=
  {G | G.2.IsBipartite ∧ IsContractibleTo G.2 H}

/-- The `H`-contractibility problem restricted to `K_r`-free graphs of extended diameter `d`
(`ediam = d`, avoiding totalized disconnected defaults). -/
@[expose] def cliqueFreeDiamGraphContractibility {W : Type*} (r d : ℕ) (H : _root_.SimpleGraph W) :
    Set _root_.SimpleGraph.FinGraph :=
  {G | G.2.CliqueFree r ∧ G.2.ediam = d ∧ IsContractibleTo G.2 H}

/-- For `d ≠ 0`, `cliqueFreeDiamGraphContractibility r d H` agrees with the `SimpleGraph.diam = d`
formulation (`G.2.diam = d ↔ G.2.ediam = d`, avoiding totalized disconnected defaults). -/
theorem mem_cliqueFreeDiamGraphContractibility_iff_diam {W : Type*} {r d : ℕ} (hd : d ≠ 0)
    {H : _root_.SimpleGraph W} {G : _root_.SimpleGraph.FinGraph} :
    G ∈ cliqueFreeDiamGraphContractibility r d H ↔
      G.2.CliqueFree r ∧ G.2.diam = d ∧ IsContractibleTo G.2 H := by
  rw [show G.2.diam = d ↔ G.2.ediam = d from ENat.toNat_eq_iff hd]
  rfl

/-- Isomorphic pattern graphs define the exact same `H`-contractibility language. -/
theorem graphContractibility_congr {W₁ W₂ : Type*} {H₁ : _root_.SimpleGraph W₁}
    {H₂ : _root_.SimpleGraph W₂} (e : H₁ ≃g H₂) :
    graphContractibility H₁ = graphContractibility H₂ :=
  Set.ext fun _ ↦ isContractibleTo_congr_right e

private lemma finGraph_getD_adj (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def,
    PaperLib.Computability.getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma finGraph_getD_adj_eq_true (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false = true ↔
      G.2.Adj i j := by
  rw [finGraph_getD_adj]; simp

private lemma finGraph_getD_adj_eq_false (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false = false ↔
      ¬ G.2.Adj i j := by
  rw [finGraph_getD_adj]; simp

private lemma poly_finGraph_bits :
    ComputableInPolyTime _root_.SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      _root_.SimpleGraph.encodeFinGraph :=
  computableInPolyTime_encode_raw _root_.SimpleGraph.encodeFinGraph

private lemma poly_finGraph_n :
    ComputableInPolyTime _root_.SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((poly_finGraph_bits.comp (computableInPolyTime_length _)).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [_root_.SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-! ### 2. Polynomial-Time Certificate Verification for `H`-Contractibility -/

private def unaryBlockCount (B : ℕ) (w : List Bool) (off : ℕ) : ℕ :=
  ((List.range B).filter fun c ↦ w.getD (off + c) false).length

private def fiberLabel (k : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
  unaryBlockCount k w (k * u)

private def fiberDepth (k n : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
  unaryBlockCount n w (k * n + n * u)

private noncomputable def contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    [DecidableRel H.Adj] (x : _root_.SimpleGraph.FinGraph × List Bool) : Bool :=
  let G := x.1
  let n := G.1
  let bits := _root_.SimpleGraph.encodeFinGraph G
  let w := x.2
  ((List.range n).all fun u ↦ decide (fiberLabel k w u < k)) &&
  ((List.finRange k).all fun h ↦
    (List.range n).any fun r ↦
      decide (fiberLabel k w r = h.val) && decide (fiberDepth k n w r = 0) &&
      (List.range n).all fun r' ↦
        !(decide (fiberLabel k w r' = h.val) && decide (fiberDepth k n w r' = 0)) ||
          decide (r' = r)) &&
  ((List.range n).all fun u ↦
    decide (fiberDepth k n w u = 0) ||
      (List.range n).any fun v ↦
        decide (fiberLabel k w v = fiberLabel k w u) &&
          bits.getD (u * n + v) false && decide (fiberDepth k n w v < fiberDepth k n w u)) &&
  ((List.finRange k).all fun h₁ ↦
    (List.finRange k).all fun h₂ ↦
      decide (h₁ = h₂) ||
        (decide (H.Adj h₁ h₂) ==
          (List.range n).any fun u ↦ decide (fiberLabel k w u = h₁.val) &&
            (List.range n).any fun v ↦
              decide (fiberLabel k w v = h₂.val) && bits.getD (u * n + v) false))

private lemma poly_unaryBlockCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fB foff : α → ℕ} {fw : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) fw)
    (hoff : ComputableInPolyTime ea unaryUnit foff) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ unaryBlockCount (fB x) (fw x) (foff x)) :=
  hB.count_lt (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hw)
    (polyTime_add ((computableInPolyTime_fst ea unaryUnit).comp hoff)
      (computableInPolyTime_snd ea unaryUnit)))

private lemma poly_all_finRange {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {k : ℕ}
    {f : Fin k → α → Bool} (hf : ∀ h : Fin k, ComputableInPolyTime ea encodeBool (f h)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.finRange k).all fun h ↦ f h x) := by
  have haux : ∀ L : List (Fin k),
      ComputableInPolyTime ea encodeBool (fun x ↦ L.all fun h ↦ f h x) := by
    intro L; induction L with
    | nil => exact computableInPolyTime_const ea encodeBool true
    | cons h t ih => exact ((hf h).and ih).of_eq fun _ ↦ rfl
  exact haux (List.finRange k)

private lemma computableInPolyTime_contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (encodeProdList _root_.SimpleGraph.encodeFinGraph id) encodeBool
      (contractVerifier H) := by
  let E0 := encodeProdList _root_.SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let E1 := encodeProdList E0 unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hG0 : ComputableInPolyTime E0 _root_.SimpleGraph.encodeFinGraph Prod.fst :=
    computableInPolyTime_fst _ _
  have hw0 : ComputableInPolyTime E0 id Prod.snd := computableInPolyTime_snd _ _
  have hn0 := hG0.comp poly_finGraph_n
  have hb0 := hG0.comp poly_finGraph_bits
  have pf1 := computableInPolyTime_fst E0 unaryUnit
  have hn1 := pf1.comp hn0; have hb1 := pf1.comp hb0; have hw1 := pf1.comp hw0
  have hu1 : ComputableInPolyTime E1 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf2 := computableInPolyTime_fst E1 unaryUnit
  have hn2 := pf2.comp hn1; have hb2 := pf2.comp hb1; have hw2 := pf2.comp hw1
  have hu2 := pf2.comp hu1
  have hv2 : ComputableInPolyTime E2 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hlbl1 := poly_unaryBlockCount (computableInPolyTime_const E1 unaryUnit k) hw1
    (polyTime_mul (computableInPolyTime_const E1 unaryUnit k) hu1)
  have hdep1 := poly_unaryBlockCount hn1 hw1
    (polyTime_add (polyTime_mul (computableInPolyTime_const E1 unaryUnit k) hn1)
      (polyTime_mul hn1 hu1))
  have hlbl2u := pf2.comp hlbl1; have hdep2u := pf2.comp hdep1
  have hlbl2v := poly_unaryBlockCount (computableInPolyTime_const E2 unaryUnit k) hw2
    (polyTime_mul (computableInPolyTime_const E2 unaryUnit k) hv2)
  have hdep2v := poly_unaryBlockCount hn2 hw2
    (polyTime_add (polyTime_mul (computableInPolyTime_const E2 unaryUnit k) hn2)
      (polyTime_mul hn2 hv2))
  have hadj2 := polyTime_list_getD hb2 (polyTime_add (polyTime_mul hu2 hn2) hv2)
  have hc1 := hn0.forall_lt (polyTime_lt hlbl1 (computableInPolyTime_const E1 unaryUnit k))
  have hc2 := poly_all_finRange fun h : Fin k ↦
    hn0.exists_lt (((polyTime_eq hlbl1 (computableInPolyTime_const E1 unaryUnit h.val)).and
      (polyTime_eq hdep1 (computableInPolyTime_const E1 unaryUnit 0))).and
      (hn1.forall_lt (((polyTime_eq hlbl2v (computableInPolyTime_const E2 unaryUnit h.val)).and
        (polyTime_eq hdep2v (computableInPolyTime_const E2 unaryUnit 0))).not.or
        (polyTime_eq hv2 hu2))))
  have hc3 := hn0.forall_lt ((polyTime_eq hdep1 (computableInPolyTime_const E1 unaryUnit 0)).or
    (hn1.exists_lt (((polyTime_eq hlbl2v hlbl2u).and hadj2).and (polyTime_lt hdep2v hdep2u))))
  have hc4 := poly_all_finRange fun h₁ : Fin k ↦ poly_all_finRange fun h₂ : Fin k ↦
    (computableInPolyTime_const E0 encodeBool (decide (h₁ = h₂))).or
      ((computableInPolyTime_const E0 encodeBool (decide (H.Adj h₁ h₂))).beq_bool
        (hn0.exists_lt ((polyTime_eq hlbl1 (computableInPolyTime_const E1 unaryUnit h₁.val)).and
          (hn1.exists_lt ((polyTime_eq hlbl2v (computableInPolyTime_const E2 unaryUnit h₂.val)).and
            hadj2)))))
  exact (((hc1.and hc2).and hc3).and hc4).of_eq fun _ ↦ rfl

private lemma contractVerifier_sound {k : ℕ} {H : _root_.SimpleGraph (Fin k)}
    [DecidableRel H.Adj] {G : _root_.SimpleGraph.FinGraph} {w : List Bool}
    (hacc : contractVerifier H (G, w) = true) : G ∈ graphContractibility H := by
  simp only [contractVerifier, Bool.and_eq_true] at hacc
  rcases hacc with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
  have hlt : ∀ u : Fin G.1, fiberLabel k w u.val < k := fun u ↦ by
    have := (List.all_eq_true.mp hc1) u.val (List.mem_range.mpr u.isLt)
    exact decide_eq_true_eq.mp this
  let ψ : Fin G.1 → Fin k := fun u ↦ ⟨fiberLabel k w u.val, hlt u⟩
  have hroot : ∀ h : Fin k, ∃ r : Fin G.1, ψ r = h ∧ fiberDepth k G.1 w r.val = 0 ∧
      ∀ r' : Fin G.1, ψ r' = h → fiberDepth k G.1 w r'.val = 0 → r' = r := by
    intro h
    have hh := (List.all_eq_true.mp hc2) h (List.mem_finRange h)
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hh
    obtain ⟨r, hr, ⟨hrl, hrd⟩, huniq⟩ := hh
    refine ⟨⟨r, hr⟩, Fin.ext hrl, hrd, fun r' hr'l hr'd ↦ Fin.ext ?_⟩
    rcases huniq r'.val r'.isLt with h1 | h2
    · exact (h1.elim (fun f ↦ f (congrArg Fin.val hr'l)) (fun f ↦ f hr'd)).elim
    · exact h2
  have hstep : ∀ u : Fin G.1, fiberDepth k G.1 w u.val = 0 ∨
      ∃ v : Fin G.1, ψ v = ψ u ∧ G.2.Adj u v ∧
        fiberDepth k G.1 w v.val < fiberDepth k G.1 w u.val := by
    intro u
    have hu := (List.all_eq_true.mp hc3) u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at hu
    refine hu.imp_right fun ⟨v, hv, ⟨hvl, hadj⟩, hvd⟩ ↦
      ⟨⟨v, hv⟩, Fin.ext hvl, (finGraph_getD_adj_eq_true G u ⟨v, hv⟩).mp hadj, hvd⟩
  refine (isContractibleTo_iff G.2 H).mpr
    ⟨ψ, (isContractionMap_iff_forall_ne G.2 H ψ).mpr ⟨?_, ?_, ?_⟩⟩
  · intro h; obtain ⟨r, hr, _, _⟩ := hroot h; exact ⟨r, hr⟩
  · intro h
    obtain ⟨r, hrh, _, huniq⟩ := hroot h
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨r, hrh⟩⟩⟩
    have hto_r : ∀ (m : ℕ) (u : ↥(ψ ⁻¹' {h})), fiberDepth k G.1 w u.val.val ≤ m →
        (G.2.induce (ψ ⁻¹' {h})).Reachable u ⟨r, hrh⟩ := by
      intro m; induction m with
      | zero =>
        intro u hle
        exact (Subtype.ext (huniq u.val u.property (Nat.eq_zero_of_le_zero hle)) :
          u = ⟨r, hrh⟩) ▸ .refl _
      | succ m ih =>
        intro u hle
        rcases hstep u.val with hu0 | ⟨v, hvu, hadj, hvlt⟩
        · exact (Subtype.ext (huniq u.val u.property hu0) : u = ⟨r, hrh⟩) ▸ .refl _
        · have hvh : ψ v = h := hvu.trans u.property
          have hadj' : (G.2.induce (ψ ⁻¹' {h})).Adj u ⟨v, hvh⟩ := hadj
          exact hadj'.reachable.trans (ih ⟨v, hvh⟩ (Nat.le_of_lt_succ (lt_of_lt_of_le hvlt hle)))
    exact (hto_r _ a le_rfl).trans (hto_r _ b le_rfl).symm
  · intro h₁ h₂ hne
    have hh := (List.all_eq_true.mp ((List.all_eq_true.mp hc4) h₁ (List.mem_finRange h₁)))
      h₂ (List.mem_finRange h₂)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, beq_iff_eq] at hh
    have hiff : H.Adj h₁ h₂ ↔
        ((List.range G.1).any fun u ↦ decide (fiberLabel k w u = h₁.val) &&
          (List.range G.1).any fun v ↦
            decide (fiberLabel k w v = h₂.val) &&
              (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) = true := by
      rw [← hh, decide_eq_true_eq]
    rw [hiff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, hul, v, hv, hvl, hadj⟩
      exact ⟨⟨u, hu⟩, Fin.ext hul, ⟨v, hv⟩, Fin.ext hvl,
        (finGraph_getD_adj_eq_true G ⟨u, hu⟩ ⟨v, hv⟩).mp hadj⟩
    · rintro ⟨u, hul, v, hvl, hadj⟩
      exact ⟨u.val, u.isLt, congrArg Fin.val hul, v.val, v.isLt, congrArg Fin.val hvl,
        (finGraph_getD_adj_eq_true G u v).mpr hadj⟩

private def mkUnaryBlocks (n B : ℕ) (f : Fin n → ℕ) : List Bool :=
  (List.finRange n).flatMap fun i ↦ (List.range B).map fun c ↦ decide (c < f i)

private lemma mkUnaryBlocks_length (n B : ℕ) (f : Fin n → ℕ) :
    (mkUnaryBlocks n B f).length = n * B := by
  dsimp only [mkUnaryBlocks]
  rw [PaperLib.Computability.length_flatMap_const (m := B) (fun _ ↦ by simp), List.length_finRange]

private lemma mkUnaryBlocks_count (n B : ℕ) (f : Fin n → ℕ) (i : Fin n) (hle : f i ≤ B) :
    unaryBlockCount B (mkUnaryBlocks n B f) (B * i.val) = f i := by
  unfold unaryBlockCount mkUnaryBlocks
  have hcongr : ((List.range B).filter fun c ↦
      ((List.finRange n).flatMap fun j ↦ (List.range B).map fun c ↦ decide (c < f j)).getD
        (B * i.val + c) false) = (List.range B).filter fun c ↦ decide (c < f i) := by
    refine List.filter_congr fun c hc ↦ ?_
    have hcB := List.mem_range.mp hc
    rw [Nat.mul_comm B i.val,
      PaperLib.Computability.getD_flatMap_const
        (f := fun j : Fin n ↦ (List.range B).map fun c ↦ decide (c < f j)) (m := B)
        (fun _ ↦ by simp) (List.finRange n) false (by simp) hcB]
    simp only [List.getElem_finRange]
    exact PaperLib.Computability.getD_map_range_lt _ false hcB
  rw [hcongr]
  exact PaperLib.Computability.length_filter_range_lt B (f i) hle

private lemma isVerifier_contractVerifier {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    [DecidableRel H.Adj] (G : _root_.SimpleGraph.FinGraph) :
    G ∈ graphContractibility H ↔
      ∃ w : List Bool,
        w.length ≤ (Polynomial.C (k + 1) * Polynomial.X).eval
            (_root_.SimpleGraph.encodeFinGraph G).length ∧
          contractVerifier H (G, w) = true := by
  classical
  refine ⟨fun hG ↦ ?_, fun ⟨w, _, hw⟩ ↦ contractVerifier_sound hw⟩
  obtain ⟨ψ, hψ⟩ := (isContractibleTo_iff G.2 H).mp hG
  let root : ∀ h : Fin k, ↥(ψ ⁻¹' {h}) :=
    fun h ↦ Classical.choice (hψ.connected_preimage h).nonempty
  let dep : Fin G.1 → ℕ := fun u ↦ (G.2.induce (ψ ⁻¹' {ψ u})).dist ⟨u, rfl⟩ (root (ψ u))
  have hdep_lt : ∀ u : Fin G.1, dep u < G.1 := fun u ↦ by
    obtain ⟨p, hp_path, hp_len⟩ := (hψ.connected_preimage (ψ u)).exists_path_of_dist ⟨u, rfl⟩
      (root (ψ u))
    have hlt := hp_path.length_lt
    have hle : Fintype.card ↥(ψ ⁻¹' {ψ u}) ≤ G.1 :=
      (Fintype.card_le_of_injective (Subtype.val : ↥(ψ ⁻¹' {ψ u}) → Fin G.1)
        Subtype.val_injective).trans_eq (Fintype.card_fin G.1)
    dsimp only [dep]; omega
  let w₁ := mkUnaryBlocks G.1 k (fun u ↦ (ψ u).val)
  let w₂ := mkUnaryBlocks G.1 G.1 dep
  let w := w₁ ++ w₂
  have hwlen : w.length ≤ (Polynomial.C (k + 1) * Polynomial.X).eval
      (_root_.SimpleGraph.encodeFinGraph G).length := by
    simp only [w, w₁, w₂, List.length_append, mkUnaryBlocks_length, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, _root_.SimpleGraph.length_encodeFinGraph]
    have hle : G.1 ≤ G.1 * G.1 := Nat.le_mul_self G.1
    nlinarith
  have hread_lbl : ∀ u : Fin G.1, fiberLabel k w u.val = (ψ u).val := fun u ↦ by
    have heq : fiberLabel k w u.val = unaryBlockCount k w₁ (k * u.val) := by
      unfold fiberLabel unaryBlockCount
      congr 1; refine List.filter_congr fun c hc ↦ ?_
      have hc' := List.mem_range.mp hc
      have hpos : k * u.val + c < w₁.length := by
        rw [mkUnaryBlocks_length]; nlinarith [u.isLt]
      simp [w, List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
    rw [heq]; exact mkUnaryBlocks_count G.1 k (fun u ↦ (ψ u).val) u (ψ u).isLt.le
  have hread_dep : ∀ u : Fin G.1, fiberDepth k G.1 w u.val = dep u := fun u ↦ by
    have heq : fiberDepth k G.1 w u.val = unaryBlockCount G.1 w₂ (G.1 * u.val) := by
      unfold fiberDepth unaryBlockCount
      congr 1; refine List.filter_congr fun c hc ↦ ?_
      have hw₁len : w₁.length = k * G.1 := by rw [mkUnaryBlocks_length, Nat.mul_comm]
      simp only [w, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show w₁.length ≤ k * G.1 + G.1 * u.val + c by omega)]
      simp [hw₁len, show k * G.1 + G.1 * u.val + c - k * G.1 = G.1 * u.val + c by omega]
    rw [heq]; exact mkUnaryBlocks_count G.1 G.1 dep u (hdep_lt u).le
  refine ⟨w, hwlen, ?_⟩
  simp only [contractVerifier, Bool.and_eq_true]
  have hdep_fiber : ∀ {h : Fin k} (u : Fin G.1) (hu : ψ u = h),
      dep u = (G.2.induce (ψ ⁻¹' {h})).dist ⟨u, hu⟩ (root h) := by
    rintro h u rfl; rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]; intro u hu
    rw [decide_eq_true_eq, hread_lbl ⟨u, List.mem_range.mp hu⟩]
    exact (ψ ⟨u, List.mem_range.mp hu⟩).isLt
  · rw [List.all_eq_true]; intro h _
    rw [List.any_eq_true]
    refine ⟨(root h).val.val, List.mem_range.mpr (root h).val.isLt, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have hrd : dep (root h).val = 0 := by
      rw [hdep_fiber (root h).val (root h).property]; exact dist_self
    refine ⟨⟨by rw [hread_lbl (root h).val, (root h).property],
      by rw [hread_dep (root h).val, hrd]⟩, fun r' hr' ↦ ?_⟩
    by_cases hcond : ψ ⟨r', hr'⟩ = h ∧ dep ⟨r', hr'⟩ = 0
    · right
      rw [hdep_fiber ⟨r', hr'⟩ hcond.1] at hcond
      exact congrArg (fun z : ↥(ψ ⁻¹' {h}) ↦ z.val.val)
        ((hψ.connected_preimage h).dist_eq_zero_iff.mp hcond.2)
    · left
      rw [hread_lbl ⟨r', hr'⟩, hread_dep ⟨r', hr'⟩]
      by_cases hl' : (ψ ⟨r', hr'⟩).val = h.val
      · exact Or.inr fun hd' ↦ hcond ⟨Fin.ext hl', hd'⟩
      · exact Or.inl hl'
  · rw [List.all_eq_true]; intro u hu
    let u' : Fin G.1 := ⟨u, List.mem_range.mp hu⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    rw [hread_dep u']
    by_cases hd0 : dep u' = 0
    · exact Or.inl hd0
    · right
      obtain ⟨p, hp_len⟩ := (hψ.connected_preimage (ψ u')).exists_walk_length_eq_dist ⟨u', rfl⟩
        (root (ψ u'))
      have hstep_walk : ∀ {a b : ↥(ψ ⁻¹' {ψ u'})} (q : (G.2.induce (ψ ⁻¹' {ψ u'})).Walk a b),
          q.length ≠ 0 → ∃ z, (G.2.induce (ψ ⁻¹' {ψ u'})).Adj a z ∧
            (G.2.induce (ψ ⁻¹' {ψ u'})).dist z b < q.length := by
        intro a b q hq; cases q with
        | nil => exact (hq rfl).elim
        | @cons _ z _ haz q' => exact ⟨z, haz, Nat.lt_succ_of_le (dist_le q')⟩
      have hdu : dep u' = p.length := hp_len.symm
      obtain ⟨z, huz, hzlt⟩ := hstep_walk p (hdu ▸ hd0)
      refine ⟨z.val.val, z.val.isLt, ⟨?_, (finGraph_getD_adj_eq_true G u' z.val).mpr huz⟩, ?_⟩
      · rw [hread_lbl z.val, hread_lbl u', (z.property : ψ z.val = ψ u')]
      · rw [hread_dep z.val, hdep_fiber z.val z.property, hdu]; exact hzlt
  · rw [List.all_eq_true]; intro h₁ _
    rw [List.all_eq_true]; intro h₂ _
    by_cases hne : h₁ = h₂
    · simp [hne]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, beq_iff_eq]
      have hiff := hψ.adj_iff_of_ne hne
      have hany : ((List.range G.1).any fun u ↦ decide (fiberLabel k w u = h₁.val) &&
          (List.range G.1).any fun v ↦
            decide (fiberLabel k w v = h₂.val) &&
              (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) = true ↔
          ∃ x ∈ ψ ⁻¹' {h₁}, ∃ y ∈ ψ ⁻¹' {h₂}, G.2.Adj x y := by
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨u, hu, hul, v, hv, hvl, hadj⟩
          rw [hread_lbl ⟨u, hu⟩] at hul; rw [hread_lbl ⟨v, hv⟩] at hvl
          exact ⟨⟨u, hu⟩, Fin.ext hul, ⟨v, hv⟩, Fin.ext hvl,
            (finGraph_getD_adj_eq_true G ⟨u, hu⟩ ⟨v, hv⟩).mp hadj⟩
        · rintro ⟨u, hul, v, hvl, hadj⟩
          exact ⟨u.val, u.isLt, by rw [hread_lbl u, hul], v.val, v.isLt, by rw [hread_lbl v, hvl],
            (finGraph_getD_adj_eq_true G u v).mpr hadj⟩
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hiff.trans hany.symm))

/-- For every finite simple graph `H`, the fixed-pattern contractibility problem
`graphContractibility H` belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem graphContractibility_mem_NP {W : Type*} [Finite W] (H : _root_.SimpleGraph W) :
    InNP _root_.SimpleGraph.encodeFinGraph (graphContractibility H) := by
  classical
  cases nonempty_fintype W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : _root_.SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have hiso : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change (H.map e.toEmbedding).Adj (e a) (e b) ↔ H.Adj a b
        rw [map_adj]
        exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ e.injective ha ▸ e.injective hb ▸ hab,
          fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩ }
  rw [graphContractibility_congr hiso]
  exact inNP_iff.mpr ⟨Polynomial.C (Fintype.card W + 1) * Polynomial.X, contractVerifier H',
    computableInPolyTime_contractVerifier H', isVerifier_contractVerifier H'⟩

private lemma inNP_inter {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InNP ea L₁) (h₂ : InNP ea L₂) : InNP ea (L₁ ∩ L₂) := by
  obtain ⟨q₁, V₁, hV₁, hspec₁⟩ := inNP_iff.mp h₁
  obtain ⟨q₂, V₂, hV₂, hspec₂⟩ := inNP_iff.mp h₂
  let q : Polynomial ℕ := q₁ + q₂ + Polynomial.C 1
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  have hx : ComputableInPolyTime enc ea Prod.fst := computableInPolyTime_fst _ _
  have hw : ComputableInPolyTime enc id Prod.snd := computableInPolyTime_snd _ _
  have hlenX := hx.comp (computableInPolyTime_length ea)
  have hlenW := hw.comp (computableInPolyTime_length id)
  have hq1 : ComputableInPolyTime enc unaryUnit (fun p ↦ q₁.eval (ea p.1).length) :=
    hx.comp (computableInPolyTime_evalPoly_unary ea q₁)
  have hq2 : ComputableInPolyTime enc unaryUnit (fun p ↦ q₂.eval (ea p.1).length) :=
    hx.comp (computableInPolyTime_evalPoly_unary ea q₂)
  have hsplit : ComputableInPolyTime enc unaryUnit (fun p ↦
      ((List.range (q₁.eval (ea p.1).length + 1)).filter fun k ↦
        decide (k ≤ p.2.length) &&
        (List.range k).all fun j ↦ p.2.getD j false).length) := by
    let enc1 := encodeProdList enc unaryUnit
    have hhw1 := (computableInPolyTime_fst enc unaryUnit).comp hw
    have hlenW1 := (computableInPolyTime_fst enc unaryUnit).comp hlenW
    have hk1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := computableInPolyTime_snd _ _
    have hhw2 := (computableInPolyTime_fst enc1 unaryUnit).comp hhw1
    have hj2 : ComputableInPolyTime (encodeProdList enc1 unaryUnit) unaryUnit Prod.snd :=
      computableInPolyTime_snd _ _
    exact (polyTime_add hq1 (computableInPolyTime_const enc unaryUnit 1)).count_lt
      ((polyTime_le hk1 hlenW1).and (hk1.forall_lt (polyTime_list_getD hhw2 hj2)))
  have htake : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (List.range (q₁.eval (ea p.1).length)).map fun j ↦ p.2.getD j false) :=
    hq1.build_bool_list (polyTime_list_getD ((computableInPolyTime_fst enc unaryUnit).comp hw)
      (computableInPolyTime_snd enc unaryUnit))
  have hdrop : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (List.range (p.2.length - q₁.eval (ea p.1).length)).map fun j ↦
        p.2.getD (q₁.eval (ea p.1).length + j) false) :=
    (polyTime_sub hlenW hq1).build_bool_list (polyTime_list_getD
      ((computableInPolyTime_fst enc unaryUnit).comp hw)
      (polyTime_add ((computableInPolyTime_fst enc unaryUnit).comp hq1)
        (computableInPolyTime_snd enc unaryUnit)))
  let W₁ : α × List Bool → List Bool := fun p ↦
    (List.range (q₁.eval (ea p.1).length)).map fun j ↦
      p.2.getD j false
  -- Even simpler: store length of w₁ in unary: `1^{|w₁|} 0 w₁ w₂`! Wait: fixed-split with
  -- explicit length prefix via `false` delimiter is trivial using `falseBefore`!
  -- Actually, pad `w₁`? No, `V₁` might depend on `w₁.length`!
  -- Wait: use `w = List.replicate |w₁| true ++ [false] ++ w₁ ++ w₂`!
  -- Then `k = firstFalse w` (bounded by `w.length`) gives `|w₁|`, `w₁` is slice `[k+1 .. 2k]`,
  -- `w₂` is slice `[2k+1 .. |w|-1]`!
  clear hsplit htake hdrop
  have hfirst : ComputableInPolyTime enc unaryUnit (fun p ↦
      ((List.range p.2.length).filter fun j ↦
        (List.range (j + 1)).all fun r ↦ p.2.getD r false).length) := by
    have hhw1 := (computableInPolyTime_fst enc unaryUnit).comp hw
    have hj1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
    have hhw2 := (computableInPolyTime_fst encI unaryUnit).comp hhw1
    have hr2 : ComputableInPolyTime (encodeProdList encI unaryUnit) unaryUnit Prod.snd :=
      computableInPolyTime_snd _ _
    exact hlenW.count_lt ((polyTime_add hj1 (computableInPolyTime_const encI unaryUnit 1)).forall_lt
      (polyTime_list_getD hhw2 hr2))
  have hw1 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ let k := ((List.range p.2.length).filter fun j ↦
          (List.range (j + 1)).all fun r ↦ p.2.getD r false).length
        (List.range k).map fun j ↦ p.2.getD (k + 1 + j) false) :=
    hfirst.build_bool_list (polyTime_list_getD ((computableInPolyTime_fst enc unaryUnit).comp hw)
      (polyTime_add (polyTime_add ((computableInPolyTime_fst enc unaryUnit).comp hfirst)
        (computableInPolyTime_const encI unaryUnit 1)) (computableInPolyTime_snd enc unaryUnit)))
  have hw2 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ let k := ((List.range p.2.length).filter fun j ↦
          (List.range (j + 1)).all fun r ↦ p.2.getD r false).length
        (List.range (p.2.length - (2 * k + 1))).map fun j ↦ p.2.getD (2 * k + 1 + j) false) :=
    (polyTime_sub hlenW (polyTime_add (polyTime_mul (computableInPolyTime_const enc unaryUnit 2)
      hfirst) (computableInPolyTime_const enc unaryUnit 1))).build_bool_list
      (polyTime_list_getD ((computableInPolyTime_fst enc unaryUnit).comp hw)
        (polyTime_add (polyTime_add (polyTime_mul (computableInPolyTime_const encI unaryUnit 2)
          ((computableInPolyTime_fst enc unaryUnit).comp hfirst))
          (computableInPolyTime_const encI unaryUnit 1)) (computableInPolyTime_snd enc unaryUnit)))
  have hok := (polyTime_le hfirst hq1).and
    (polyTime_le (polyTime_sub hlenW (polyTime_add
      (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) hfirst)
      (computableInPolyTime_const enc unaryUnit 1))) hq2)
  have hV := hok.and (((hx.prodMk hw1).comp hV₁).and ((hx.prodMk hw2).comp hV₂))
  refine inNP_iff.mpr ⟨Polynomial.C 2 * q₁ + q₂ + Polynomial.C 1, _, hV, fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hspec₁ x, hspec₂ x, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
    let w := List.replicate w₁.length true ++ [false] ++ w₁ ++ w₂
    have hwlen : w.length = 2 * w₁.length + 1 + w₂.length := by simp [w]; omega
    have hget_lt : ∀ r < w₁.length, w.getD r false = true := fun r hr ↦ by
      dsimp only [w]
      rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hr])]
      simp [hr]
    have hget_eq : w.getD w₁.length false = false := by
      dsimp only [w]
      rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    have hk_eq : ((List.range w.length).filter fun j ↦
        (List.range (j + 1)).all fun r ↦ w.getD r false).length = w₁.length := by
      have hf : (List.range w.length).filter (fun j ↦
          (List.range (j + 1)).all fun r ↦ w.getD r false) =
          (List.range w.length).filter fun j ↦ decide (j < w₁.length) := by
        refine List.filter_congr fun j hj ↦ ?_
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        exact ⟨fun h ↦ by
          by_contra hge
          have hw' := h w₁.length (by omega)
          rw [hget_eq] at hw'; exact Bool.false_ne_true hw',
          fun hlt r hr ↦ hget_lt r (by omega)⟩
      rw [hf]
      exact PaperLib.Computability.length_filter_range_lt w.length w₁.length (by omega)
    have hslice1 : (List.range w₁.length).map (fun j ↦ w.getD (w₁.length + 1 + j) false) = w₁ :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp only [List.getElem_map, List.getElem_range]
        simp only [w, List.append_assoc, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate, show w₁.length + 1 + j - w₁.length = j + 1 by omega,
          List.singleton_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simpa using hj),
          List.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
    have hslice2 : (List.range w₂.length).map (fun j ↦ w.getD (2 * w₁.length + 1 + j) false) =
        w₂ :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp only [List.getElem_map, List.getElem_range]
        simp only [w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          show 2 * w₁.length + 1 + j - (w₁.length + 1 + w₁.length) = j by omega,
          List.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
    refine ⟨w, by omega, ?_⟩
    dsimp only [Function.comp_apply, id_eq]
    rw [hk_eq, show w.length - (2 * w₁.length + 1) = w₂.length by omega, hslice1, hslice2]
    exact ⟨⟨hw₁, hw₂⟩, h1, h2⟩
  · rintro ⟨w, _, ⟨⟨hk1, hk2⟩, h1, h2⟩⟩
    exact ⟨⟨_, by simpa using hk1, h1⟩, ⟨_, by simpa using hk2, h2⟩⟩

/-- For every finite simple graph `H`, bipartite `H`-contractibility belongs to
`InNP SimpleGraph.encodeFinGraph`. -/
theorem bipartiteGraphContractibility_mem_NP {W : Type*} [Finite W] (H : _root_.SimpleGraph W) :
    InNP _root_.SimpleGraph.encodeFinGraph (bipartiteGraphContractibility H) := by
  have heq : bipartiteGraphContractibility H = kColorableLanguage 2 ∩ graphContractibility H := by
    ext G
    change (G.2.IsBipartite ∧ IsContractibleTo G.2 H) ↔
      (G.2.Colorable 2 ∧ IsContractibleTo G.2 H)
    rfl
  rw [heq]
  exact inNP_inter (kColorableLanguage_inNP 2) (graphContractibility_mem_NP H)

/-! ### 3. Polynomial-Time Recognition of `CliqueFree 4` and Diameter `2` -/

/-- Executable polynomial-time test for `G.2.CliqueFree 4`. -/
@[expose] noncomputable def cliqueFreeFourBool (G : _root_.SimpleGraph.FinGraph) : Bool :=
  let n := G.1
  let bits := _root_.SimpleGraph.encodeFinGraph G
  (List.range n).all fun a ↦ (List.range n).all fun b ↦
    (List.range n).all fun c ↦ (List.range n).all fun d ↦
      !(bits.getD (a * n + b) false && bits.getD (a * n + c) false &&
        bits.getD (a * n + d) false && bits.getD (b * n + c) false &&
        bits.getD (b * n + d) false && bits.getD (c * n + d) false)

/-- `cliqueFreeFourBool` decides `G.2.CliqueFree 4`. -/
theorem cliqueFreeFourBool_eq_true_iff (G : _root_.SimpleGraph.FinGraph) :
    cliqueFreeFourBool G = true ↔ G.2.CliqueFree 4 := by
  simp only [cliqueFreeFourBool, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  rw [cliqueFree_iff_isEmpty_copy_top_fin, isEmpty_iff]
  constructor
  · intro h f
    have h4 := h (f 0).val (f 0).isLt (f 1).val (f 1).isLt (f 2).val (f 2).isLt (f 3).val (f 3).isLt
    have hadj : ∀ i j : Fin 4, i ≠ j →
        (_root_.SimpleGraph.encodeFinGraph G).getD ((f i).val * G.1 + (f j).val) false = true :=
      fun i j hij ↦ (finGraph_getD_adj_eq_true G (f i) (f j)).mpr (f.toHom.map_adj hij)
    rcases h4 with ((((h01 | h02) | h03) | h12) | h13) | h23
    · exact Bool.false_ne_true (h01.symm.trans (hadj 0 1 (by decide)))
    · exact Bool.false_ne_true (h02.symm.trans (hadj 0 2 (by decide)))
    · exact Bool.false_ne_true (h03.symm.trans (hadj 0 3 (by decide)))
    · exact Bool.false_ne_true (h12.symm.trans (hadj 1 2 (by decide)))
    · exact Bool.false_ne_true (h13.symm.trans (hadj 1 3 (by decide)))
    · exact Bool.false_ne_true (h23.symm.trans (hadj 2 3 (by decide)))
  · intro hfree a ha b hb c hc d hd
    by_contra! hall
    rcases hall with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
    have eab := (finGraph_getD_adj_eq_true G ⟨a, ha⟩ ⟨b, hb⟩).mp (Bool.eq_true_of_not_eq_false hab)
    have eac := (finGraph_getD_adj_eq_true G ⟨a, ha⟩ ⟨c, hc⟩).mp (Bool.eq_true_of_not_eq_false hac)
    have ead := (finGraph_getD_adj_eq_true G ⟨a, ha⟩ ⟨d, hd⟩).mp (Bool.eq_true_of_not_eq_false had)
    have ebc := (finGraph_getD_adj_eq_true G ⟨b, hb⟩ ⟨c, hc⟩).mp (Bool.eq_true_of_not_eq_false hbc)
    have ebd := (finGraph_getD_adj_eq_true G ⟨b, hb⟩ ⟨d, hd⟩).mp (Bool.eq_true_of_not_eq_false hbd)
    have ecd := (finGraph_getD_adj_eq_true G ⟨c, hc⟩ ⟨d, hd⟩).mp (Bool.eq_true_of_not_eq_false hcd)
    let f : Fin 4 → Fin G.1
      | 0 => ⟨a, ha⟩ | 1 => ⟨b, hb⟩ | 2 => ⟨c, hc⟩ | 3 => ⟨d, hd⟩
    have hrel : ∀ i j : Fin 4, (⊤ : _root_.SimpleGraph (Fin 4)).Adj i j → G.2.Adj (f i) (f j) := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact eab | exact eab.symm | exact eac | exact eac.symm |
          exact ead | exact ead.symm | exact ebc | exact ebc.symm | exact ebd | exact ebd.symm |
          exact ecd | exact ecd.symm
    exact hfree ⟨⟨f, fun hxy ↦ hrel _ _ hxy⟩, fun i j hij ↦ by
      by_contra hne
      have h := hrel i j hne
      have hij' : f i = f j := hij
      rw [hij'] at h
      exact G.2.irrefl h⟩

/-- `cliqueFreeFourBool` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueFreeFourBool :
    ComputableInPolyTime _root_.SimpleGraph.encodeFinGraph encodeBool cliqueFreeFourBool := by
  let E0 := _root_.SimpleGraph.encodeFinGraph
  let E1 := encodeProdList E0 unaryUnit; let E2 := encodeProdList E1 unaryUnit
  let E3 := encodeProdList E2 unaryUnit; let E4 := encodeProdList E3 unaryUnit
  have hn0 := poly_finGraph_n; have hb0 := poly_finGraph_bits
  have pf1 := computableInPolyTime_fst E0 unaryUnit
  have hn1 := pf1.comp hn0; have hb1 := pf1.comp hb0
  have ha1 : ComputableInPolyTime E1 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf2 := computableInPolyTime_fst E1 unaryUnit
  have hn2 := pf2.comp hn1; have hb2 := pf2.comp hb1; have ha2 := pf2.comp ha1
  have hb2v : ComputableInPolyTime E2 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf3 := computableInPolyTime_fst E2 unaryUnit
  have hn3 := pf3.comp hn2; have hb3 := pf3.comp hb2; have ha3 := pf3.comp ha2
  have hbv3 := pf3.comp hb2v
  have hc3 : ComputableInPolyTime E3 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf4 := computableInPolyTime_fst E3 unaryUnit
  have hn4 := pf4.comp hn3; have hb4 := pf4.comp hb3; have ha4 := pf4.comp ha3
  have hbv4 := pf4.comp hbv3; have hc4 := pf4.comp hc3
  have hd4 : ComputableInPolyTime E4 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have adj := fun {fx fy : (((_root_.SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ → ℕ}
      (hx : ComputableInPolyTime E4 unaryUnit fx) (hy : ComputableInPolyTime E4 unaryUnit fy) ↦
    polyTime_list_getD hb4 (polyTime_add (polyTime_mul hx hn4) hy)
  exact (hn0.forall_lt (hn1.forall_lt (hn2.forall_lt (hn3.forall_lt
    ((((((adj ha4 hbv4).and (adj ha4 hc4)).and (adj ha4 hd4)).and (adj hbv4 hc4)).and
      (adj hbv4 hd4)).and (adj hc4 hd4)).not)))).of_eq fun _ ↦ rfl

/-- Recognizing `K_4`-free graphs lies in `InP SimpleGraph.encodeFinGraph`. -/
theorem cliqueFreeFour_mem_P :
    InP _root_.SimpleGraph.encodeFinGraph {G : _root_.SimpleGraph.FinGraph | G.2.CliqueFree 4} :=
  inP_iff.mpr ⟨cliqueFreeFourBool, fun G ↦ (cliqueFreeFourBool_eq_true_iff G).symm,
    computableInPolyTime_cliqueFreeFourBool⟩

/-- Executable polynomial-time test for `G.2.ediam = 2` (equivalently `G.2.diam = 2`):
some two distinct vertices are non-adjacent, and every two distinct non-adjacent vertices share a
common neighbor. -/
@[expose] noncomputable def diamTwoBool (G : _root_.SimpleGraph.FinGraph) : Bool :=
  let n := G.1
  let bits := _root_.SimpleGraph.encodeFinGraph G
  ((List.range n).any fun u ↦ (List.range n).any fun v ↦
    !decide (u = v) && !bits.getD (u * n + v) false) &&
  ((List.range n).all fun u ↦ (List.range n).all fun v ↦
    decide (u = v) || bits.getD (u * n + v) false ||
      (List.range n).any fun w ↦ bits.getD (u * n + w) false && bits.getD (w * n + v) false)

/-- `diamTwoBool` decides `G.2.ediam = 2`. -/
theorem diamTwoBool_eq_true_iff (G : _root_.SimpleGraph.FinGraph) :
    diamTwoBool G = true ↔ G.2.ediam = 2 := by
  simp only [diamTwoBool, Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have hle2 : ∀ u v : Fin G.1,
      G.2.edist u v ≤ 2 ↔ u.val = v.val ∨ G.2.Adj u v ∨ ∃ w : Fin G.1, G.2.Adj u w ∧ G.2.Adj w v :=
    fun u v ↦ by
      constructor
      · intro hle
        by_cases heq : u = v
        · exact Or.inl (congrArg Fin.val heq)
        · by_cases hadj : G.2.Adj u v
          · exact Or.inr (Or.inl hadj)
          · right; right
            have hne0 : G.2.edist u v ≠ 0 := G.2.edist_eq_zero_iff.not.mpr heq
            have hne1 : G.2.edist u v ≠ 1 := G.2.edist_eq_one_iff_adj.not.mpr hadj
            have heq2 : G.2.edist u v = 2 := by
              cases hed : G.2.edist u v with
              | top => rw [hed] at hle; exact absurd hle (by decide)
              | coe n =>
                rw [hed] at hle hne0 hne1
                have hn2 : n ≤ 2 := Nat.cast_le.mp hle
                have hn0 : n ≠ 0 := fun hn ↦ hne0 (by subst hn; rfl)
                have hn1 : n ≠ 1 := fun hn ↦ hne1 (by subst hn; rfl)
                have : n = 2 := by omega
                subst this; rfl
            obtain ⟨_, _, ⟨w, hwu, hvw⟩⟩ := G.2.edist_eq_two_iff.mp heq2
            exact ⟨w, hwu, hvw.symm⟩
      · rintro (heq | hadj | ⟨w, huw, hwv⟩)
        · rw [Fin.ext heq, _root_.SimpleGraph.edist_self]; exact zero_le
        · rw [G.2.edist_eq_one_iff_adj.mpr hadj]; decide
        · exact G.2.edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))
  constructor
  · rintro ⟨⟨u, hu, v, hv, hne, hnadj⟩, hall⟩
    have hnadj' : ¬ G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      (finGraph_getD_adj_eq_false G ⟨u, hu⟩ ⟨v, hv⟩).mp hnadj
    refine le_antisymm (ediam_le_iff.mpr fun a b ↦ (hle2 a b).mpr ?_) ?_
    · rcases hall a.val a.isLt b.val b.isLt with (h1 | h2) | ⟨w, hw, huw, hwv⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ((finGraph_getD_adj_eq_true G a b).mp h2))
      · exact Or.inr (Or.inr ⟨⟨w, hw⟩, (finGraph_getD_adj_eq_true G a ⟨w, hw⟩).mp huw,
          (finGraph_getD_adj_eq_true G ⟨w, hw⟩ b).mp hwv⟩)
    · rcases hall u hu v hv with (h1 | h2) | ⟨w, hw, huw, hwv⟩
      · exact (hne h1).elim
      · exact (hnadj' ((finGraph_getD_adj_eq_true G ⟨u, hu⟩ ⟨v, hv⟩).mp h2)).elim
      · have hed2 : G.2.edist ⟨u, hu⟩ ⟨v, hv⟩ = 2 :=
          G.2.edist_eq_two_iff.mpr ⟨fun h ↦ hne (congrArg Fin.val h), hnadj',
            ⟨⟨w, hw⟩, (finGraph_getD_adj_eq_true G ⟨u, hu⟩ ⟨w, hw⟩).mp huw,
              ((finGraph_getD_adj_eq_true G ⟨w, hw⟩ ⟨v, hv⟩).mp hwv).symm⟩⟩
        rw [← hed2]; exact edist_le_ediam
  · intro hed
    have hall : ∀ u < G.1, ∀ v < G.1,
        (u = v ∨ (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true) ∨
          ∃ w < G.1, (_root_.SimpleGraph.encodeFinGraph G).getD (u * G.1 + w) false = true ∧
            (_root_.SimpleGraph.encodeFinGraph G).getD (w * G.1 + v) false = true := by
      intro u hu v hv
      rcases (hle2 ⟨u, hu⟩ ⟨v, hv⟩).mp (hed ▸ edist_le_ediam) with h1 | h2 | ⟨w, huw, hwv⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ((finGraph_getD_adj_eq_true G ⟨u, hu⟩ ⟨v, hv⟩).mpr h2))
      · exact Or.inr ⟨w.val, w.isLt, (finGraph_getD_adj_eq_true G ⟨u, hu⟩ w).mpr huw,
          (finGraph_getD_adj_eq_true G w ⟨v, hv⟩).mpr hwv⟩
    have hne0 : G.2.ediam ≠ 0 := by rw [hed]; decide
    have hnetop : G.2.ediam ≠ ⊤ := by rw [hed]; decide
    have : Nonempty (Fin G.1) := (nontrivial_of_ediam_ne_zero hne0).to_nonempty
    obtain ⟨u, v, huv⟩ := G.2.exists_edist_eq_ediam_of_ne_top hnetop
    rw [hed] at huv
    obtain ⟨hne, hnadj, _⟩ := G.2.edist_eq_two_iff.mp huv
    exact ⟨⟨u.val, u.isLt, v.val, v.isLt, fun h ↦ hne (Fin.ext h),
      (finGraph_getD_adj_eq_false G u v).mpr hnadj⟩, hall⟩

/-- `diamTwoBool` is computable in polynomial time. -/
theorem computableInPolyTime_diamTwoBool :
    ComputableInPolyTime _root_.SimpleGraph.encodeFinGraph encodeBool diamTwoBool := by
  let E0 := _root_.SimpleGraph.encodeFinGraph
  let E1 := encodeProdList E0 unaryUnit; let E2 := encodeProdList E1 unaryUnit
  let E3 := encodeProdList E2 unaryUnit
  have hn0 := poly_finGraph_n; have hb0 := poly_finGraph_bits
  have pf1 := computableInPolyTime_fst E0 unaryUnit
  have hn1 := pf1.comp hn0; have hb1 := pf1.comp hb0
  have hu1 : ComputableInPolyTime E1 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf2 := computableInPolyTime_fst E1 unaryUnit
  have hn2 := pf2.comp hn1; have hb2 := pf2.comp hb1; have hu2 := pf2.comp hu1
  have hv2 : ComputableInPolyTime E2 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf3 := computableInPolyTime_fst E2 unaryUnit
  have hn3 := pf3.comp hn2; have hb3 := pf3.comp hb2; have hu3 := pf3.comp hu2
  have hv3 := pf3.comp hv2
  have hw3 : ComputableInPolyTime E3 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hadj2 := polyTime_list_getD hb2 (polyTime_add (polyTime_mul hu2 hn2) hv2)
  have hpart1 := hn0.exists_lt (hn1.exists_lt ((polyTime_eq hu2 hv2).not.and hadj2.not))
  have hadjUW := polyTime_list_getD hb3 (polyTime_add (polyTime_mul hu3 hn3) hw3)
  have hadjWV := polyTime_list_getD hb3 (polyTime_add (polyTime_mul hw3 hn3) hv3)
  have hpart2 := hn0.forall_lt (hn1.forall_lt
    (((polyTime_eq hu2 hv2).or hadj2).or (hn2.exists_lt (hadjUW.and hadjWV))))
  exact (hpart1.and hpart2).of_eq fun _ ↦ rfl

/-- Recognizing graphs of diameter `2` lies in `InP SimpleGraph.encodeFinGraph`. -/
theorem diamTwo_mem_P :
    InP _root_.SimpleGraph.encodeFinGraph {G : _root_.SimpleGraph.FinGraph | G.2.ediam = 2} :=
  inP_iff.mpr ⟨diamTwoBool, fun G ↦ (diamTwoBool_eq_true_iff G).symm,
    computableInPolyTime_diamTwoBool⟩

/-- For every finite simple graph `H`, `H`-contractibility restricted to `K_4`-free graphs of
diameter `2` belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem cliqueFreeFourDiamTwoContractibility_mem_NP {W : Type*} [Finite W]
    (H : _root_.SimpleGraph W) :
    InNP _root_.SimpleGraph.encodeFinGraph (cliqueFreeDiamGraphContractibility 4 2 H) := by
  have heq : cliqueFreeDiamGraphContractibility 4 2 H =
      ({G : _root_.SimpleGraph.FinGraph | G.2.CliqueFree 4} ∩
        {G : _root_.SimpleGraph.FinGraph | G.2.ediam = 2}) ∩ graphContractibility H := by
    ext G; simp [cliqueFreeDiamGraphContractibility, graphContractibility, and_assoc]
  rw [heq]
  exact inNP_inter (inNP_inter cliqueFreeFour_mem_P.inNP diamTwo_mem_P.inNP)
    (graphContractibility_mem_NP H)

/-! ### 4. Restricted-Class and Promise-Problem NP-Completeness Transfer -/

/-- A promise problem `(yes, no)` over carrier `α` with disjoint `yes` and `no` instance sets. -/
structure ContractPromiseProblem (α : Type*) where
  /-- Yes-instances of the promise problem. -/
  yes : Set α
  /-- No-instances of the promise problem. -/
  no : Set α
  /-- Disjointness of yes- and no-instances. -/
  disjoint : Disjoint yes no

/-- Lift a decision language `L : Set α` to a total promise problem `(L, Lᶜ)`. -/
@[expose] def ContractPromiseProblem.ofSet {α : Type*} (L : Set α) : ContractPromiseProblem α :=
  ⟨L, Lᶜ, disjoint_compl_right⟩

/-- Restrict a promise problem `P` to a promise domain `S : Set α`. -/
@[expose] def ContractPromiseProblem.restrict {α : Type*} (P : ContractPromiseProblem α)
    (S : Set α) : ContractPromiseProblem α :=
  ⟨P.yes ∩ S, P.no ∩ S, P.disjoint.mono Set.inter_subset_left Set.inter_subset_left⟩

/-- A promise problem `P` belongs to `PromiseNP` under `ea` if some `L ∈ InNP ea` separates
`P.yes` from `P.no`. -/
@[expose] def ContractPromiseProblem.InPromiseNP {α αΓ : Type} (ea : α → List αΓ)
    (P : ContractPromiseProblem α) : Prop :=
  ∃ L : Set α, InNP ea L ∧ P.yes ⊆ L ∧ Disjoint L P.no

/-- Polynomial-time promise reduction from `P₁` to `P₂`. -/
@[expose] def ContractPromiseProblem.PolyTimeReducible {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ)
    (P₁ : ContractPromiseProblem α) (P₂ : ContractPromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧
    (∀ a ∈ P₁.yes, f a ∈ P₂.yes) ∧ (∀ a ∈ P₁.no, f a ∈ P₂.no)

/-- Promise-problem `NP`-hardness under encoding `eb`: every language in `InNP eb` promise-reduces
to `P`. -/
@[expose] def ContractPromiseProblem.IsNPHard {β βΓ : Type} (eb : β → List βΓ)
    (P : ContractPromiseProblem β) : Prop :=
  ∀ L : Set β, InNP eb L → ContractPromiseProblem.PolyTimeReducible eb eb (.ofSet L) P

/-- A polynomial-time reduction `f : α → FinGraph` from an `NP`-hard problem `A` that always lands
in a graph class `S ∈ InNP encodeFinGraph` and preserves contractibility to a finite pattern graph
`H` proves `NP`-completeness of `{G ∈ S | IsContractibleTo G.2 H}`. -/
theorem npComplete_restricted_graphContractibility {α αΓ W : Type} [Finite αΓ] [Finite W]
    {ea : α → List αΓ} {A : Set α} {S : Set _root_.SimpleGraph.FinGraph} {H : _root_.SimpleGraph W}
    (hSN : InNP _root_.SimpleGraph.encodeFinGraph S)
    (hA : ∀ L : Set _root_.SimpleGraph.FinGraph, InNP _root_.SimpleGraph.encodeFinGraph L →
      PolyTimeManyOneReducible _root_.SimpleGraph.encodeFinGraph ea L A)
    {f : α → _root_.SimpleGraph.FinGraph}
    (hf : ComputableInPolyTime ea _root_.SimpleGraph.encodeFinGraph f)
    (hS : ∀ a, f a ∈ S) (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).2 H) :
    IsNPComplete _root_.SimpleGraph.encodeFinGraph {G | G ∈ S ∧ IsContractibleTo G.2 H} :=
  isNPComplete_iff.mpr
    ⟨inNP_inter hSN (graphContractibility_mem_NP H),
     isNPHard_iff.mpr fun L hL ↦ (hA L hL).trans (polyTimeManyOneReducible_iff.mpr
       ⟨f, hf, fun a ↦ ⟨fun ha ↦ ⟨hS a, (hiff a).mp ha⟩, fun h ↦ (hiff a).mpr h.2⟩⟩)⟩

/-- Under the same hypotheses, unrestricted `graphContractibility H` is also `NP`-complete. -/
theorem npComplete_graphContractibility_of_restricted {α αΓ W : Type} [Finite αΓ] [Finite W]
    {ea : α → List αΓ} {A : Set α} {H : _root_.SimpleGraph W}
    (hA : ∀ L : Set _root_.SimpleGraph.FinGraph, InNP _root_.SimpleGraph.encodeFinGraph L →
      PolyTimeManyOneReducible _root_.SimpleGraph.encodeFinGraph ea L A)
    {f : α → _root_.SimpleGraph.FinGraph}
    (hf : ComputableInPolyTime ea _root_.SimpleGraph.encodeFinGraph f)
    (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).2 H) :
    IsNPComplete _root_.SimpleGraph.encodeFinGraph (graphContractibility H) :=
  isNPComplete_iff.mpr
    ⟨graphContractibility_mem_NP H,
     isNPHard_iff.mpr fun L hL ↦ (hA L hL).trans (polyTimeManyOneReducible_iff.mpr ⟨f, hf, hiff⟩)⟩

/-- For every finite simple graph `H` and any graph class `S`, the promise problem deciding
`H`-contractibility under the promise `G ∈ S` belongs to `ContractPromiseProblem.InPromiseNP`. -/
theorem restricted_graphContractibility_mem_PromiseNP {W : Type*} [Finite W]
    (S : Set _root_.SimpleGraph.FinGraph) (H : _root_.SimpleGraph W) :
    (ContractPromiseProblem.ofSet (graphContractibility H)).restrict S |>.InPromiseNP
      _root_.SimpleGraph.encodeFinGraph :=
  ⟨graphContractibility H, graphContractibility_mem_NP H,
    Set.inter_subset_left, Set.disjoint_left.mpr fun _ hyes hno ↦ hno.1 hyes⟩

/-- A class-preserving polynomial-time reduction `f : α → FinGraph` from an `NP`-hard problem `A`
proves promise-problem `NP`-hardness of `H`-contractibility under the promise `G ∈ S`. -/
theorem promiseNPHard_restricted_graphContractibility {α αΓ W : Type} [Finite αΓ]
    {ea : α → List αΓ} {A : Set α} {S : Set _root_.SimpleGraph.FinGraph} {H : _root_.SimpleGraph W}
    (hA : ∀ L : Set _root_.SimpleGraph.FinGraph, InNP _root_.SimpleGraph.encodeFinGraph L →
      PolyTimeManyOneReducible _root_.SimpleGraph.encodeFinGraph ea L A)
    {f : α → _root_.SimpleGraph.FinGraph}
    (hf : ComputableInPolyTime ea _root_.SimpleGraph.encodeFinGraph f)
    (hS : ∀ a, f a ∈ S) (hiff : ∀ a, a ∈ A ↔ IsContractibleTo (f a).2 H) :
    ((ContractPromiseProblem.ofSet (graphContractibility H)).restrict S).IsNPHard
      _root_.SimpleGraph.encodeFinGraph := by
  intro L hL
  obtain ⟨g, hg, hred⟩ := polyTimeManyOneReducible_iff.mp (hA L hL)
  exact ⟨f ∘ g, hg.comp hf,
    fun x hx ↦ ⟨(hiff (g x)).mp ((hred x).mp hx), hS (g x)⟩,
    fun x hx ↦ ⟨fun hc ↦ hx ((hred x).mpr ((hiff (g x)).mpr hc)), hS (g x)⟩⟩

private theorem diamTwoBool_cycle4_and_not_cycle3 :
    let c4 : _root_.SimpleGraph.FinGraph :=
      ⟨4, _root_.SimpleGraph.fromRel fun i j : Fin 4 ↦ (i.val + 1) % 4 = j.val⟩
    let c3 : _root_.SimpleGraph.FinGraph := ⟨3, ⊤⟩
    c4.2.CliqueFree 4 ∧ c4.2.ediam = 2 ∧ ¬ (c3.2.ediam = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have h4 := hs.card_eq
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h4)
    have h02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have hadj := hs.isClique (by simp [huniv]) (by simp [huniv]) h02
    simp [_root_.SimpleGraph.fromRel] at hadj
  · let G4 : _root_.SimpleGraph (Fin 4) :=
      _root_.SimpleGraph.fromRel fun i j : Fin 4 ↦ (i.val + 1) % 4 = j.val
    refine le_antisymm (ediam_le_iff.mpr fun a b ↦ ?_) ?_
    · have hadj_le : ∀ x y : Fin 4, G4.Adj x y → G4.edist x y ≤ 2 := fun x y h ↦ by
        rw [G4.edist_eq_one_iff_adj.mpr h]; decide
      have h2_le : ∀ x y z : Fin 4, G4.Adj x z → G4.Adj z y → G4.edist x y ≤ 2 := fun x y z h1 h2 ↦
        G4.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
      fin_cases a <;> fin_cases b
      · rw [G4.edist_self]; exact zero_le
      · exact hadj_le _ _ (by decide)
      · exact h2_le _ _ ⟨1, by decide⟩ (by decide) (by decide)
      · exact hadj_le _ _ (by decide)
      · exact hadj_le _ _ (by decide)
      · rw [G4.edist_self]; exact zero_le
      · exact hadj_le _ _ (by decide)
      · exact h2_le _ _ ⟨0, by decide⟩ (by decide) (by decide)
      · exact h2_le _ _ ⟨1, by decide⟩ (by decide) (by decide)
      · exact hadj_le _ _ (by decide)
      · rw [G4.edist_self]; exact zero_le
      · exact hadj_le _ _ (by decide)
      · exact hadj_le _ _ (by decide)
      · exact h2_le _ _ ⟨0, by decide⟩ (by decide) (by decide)
      · exact hadj_le _ _ (by decide)
      · rw [G4.edist_self]; exact zero_le
    · have hed : G4.edist ⟨0, by decide⟩ ⟨2, by decide⟩ = 2 := by
        rw [G4.edist_eq_two_iff]
        exact ⟨by decide, by decide, ⟨⟨1, by decide⟩, by decide, by decide⟩⟩
      rw [← hed]; exact edist_le_ediam
  · intro hed
    have hle : (⊤ : _root_.SimpleGraph (Fin 3)).ediam ≤ 1 := ediam_le_iff.mpr fun a b ↦ by
      by_cases h : a = b
      · rw [h, _root_.SimpleGraph.edist_self]; exact zero_le
      · rw [_root_.SimpleGraph.edist_eq_one_iff_adj.mpr h]
    rw [hed] at hle; exact absurd hle (by decide)

end PaperLib.Computability
