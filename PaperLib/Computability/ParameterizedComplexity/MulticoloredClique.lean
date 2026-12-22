module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy

import Mathlib.Data.Fintype.Pigeonhole
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# The Multicolored Clique Problem and Its `W[1]`-Hardness

In parameterized complexity theory, an instance of the *Multicolored Clique* problem consists of a
finite simple graph `G` together with a partition of its vertex set into `κ` pairwise disjoint
independent color classes `V₀, …, V_{κ - 1}`, asking whether `G` contains a clique of size `κ`
(equivalently, a clique selecting exactly one vertex from each color class). We formalize
`MulticoloredClique` over `SimpleGraph.FinGraph` under standard Lean axioms, prove the exact
transversal characterization of multicolored cliques, establish `NP`-membership and
`NP`-completeness, and prove `W[1]`-hardness with respect to the number of color classes `κ` via a
polynomial-time parameterized reduction from `Computability.cliqueLanguage`.

## Main definitions

* `PaperLib.Complexity.MulticoloredCliqueInstance`: a finite simple graph paired with a list of
  vertex color classes.
* `PaperLib.Complexity.encMulticoloredCliqueInstance`: canonical binary encoding of multicolored
  clique instances.
* `PaperLib.Complexity.MulticoloredCliqueInstance.IsKPartite`: predicate stating that the color
  classes partition the vertex set into pairwise disjoint independent sets.
* `PaperLib.Complexity.MulticoloredClique`: the set of satisfiable `k`-partite multicolored clique
  instances.
* `PaperLib.Complexity.cliqueToMulticoloredClique`: polynomial-time parameterized reduction from
  `cliqueLanguage` to `MulticoloredClique`.

## Main results

* `PaperLib.Complexity.mem_MulticoloredClique_iff_exists_choice`: a `k`-partite instance belongs to
  `MulticoloredClique` if and only if there exists a transversal selecting one vertex from each
  color class whose vertices are pairwise adjacent.
* `PaperLib.Complexity.MulticoloredClique_mem_NP`: `MulticoloredClique` belongs to `InNP`.
* `PaperLib.Complexity.fptReducible_Clique_MulticoloredClique`: `cliqueLanguage` is FPT-reducible
  to `MulticoloredClique` with parameter equal to the number of color classes.
* `PaperLib.Complexity.MulticoloredClique_wHard`: `MulticoloredClique` is `W[1]`-hard for the
  number of color classes (assuming `W[1]`-hardness of `cliqueLanguage`).
* `PaperLib.Complexity.MulticoloredClique_npComplete`: `MulticoloredClique` is `NP`-complete.

## References

* M. R. Fellows, D. Hermelin, F. A. Rosamond, and S. Vialette, *On the parameterized complexity of
  multiple-interval graph problems*, Theoretical Computer Science 410(1):53–61, 2009,
  `doi:10.1016/j.tcs.2008.09.065`.
* K. Pietrzak, *On the parameterized complexity of the fixed alphabet shortest common supersequence
  and longest common subsequence problems*, Journal of Computer and System Sciences 67(4):757–771,
  2003, `doi:10.1016/S0022-0000(03)00078-3`.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Section 13.2,
  `doi:10.1007/978-3-319-21275-3`.
-/

public section

namespace PaperLib

namespace Complexity

open _root_.Computability PaperLib.Computability

/-! ### Problem carrier and canonical binary encoding -/

/-- An instance of *Multicolored Clique*: a finite simple graph `graph : SimpleGraph.FinGraph`
together with a list `parts` of vertex color classes over `{0, …, graph.1 - 1}`. The parameter is
the number of color classes `parts.length`. -/
@[ext]
structure MulticoloredCliqueInstance where
  /-- The underlying finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- The vertex color classes `V₀, …, V_{κ - 1}`. -/
  parts : List (List ℕ)

instance instInhabitedMulticoloredCliqueInstance : Inhabited MulticoloredCliqueInstance :=
  ⟨⟨⟨0, ⊥⟩, []⟩⟩

/-- Binary embedding of finite simple graphs via `SimpleGraph.encodeFinGraph`. -/
@[expose] noncomputable def encFinGraph : SimpleGraph.FinGraph ↪ List Bool :=
  ⟨SimpleGraph.encodeFinGraph, SimpleGraph.encodeFinGraph_injective⟩

/-- Binary embedding of lists of natural numbers via `encodeBinaryNatList`. -/
@[expose] def encNatListMC : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩

/-- Binary encoding of lists of vertex color classes, with vertex identifiers in binary. -/
abbrev encColorParts : List (List ℕ) ↪ List Bool :=
  encList encNatListMC

/-- Binary encoding of `MulticoloredCliqueInstance` as the pair `(graph, parts)`. -/
noncomputable def encMulticoloredCliqueInstance : MulticoloredCliqueInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encFinGraph encColorParts (x.graph, x.parts), fun x y h ↦ by
    have h' := (encPair encFinGraph encColorParts).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encMulticoloredCliqueInstance_apply (x : MulticoloredCliqueInstance) :
    encMulticoloredCliqueInstance x = encPair encFinGraph encColorParts (x.graph, x.parts) := by
  rfl

/-! ### Internal framed-list combinators for `encColorParts` -/

private def frameDoubleMC (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]

private def encodeFramedParts (ss : List (List ℕ)) : List Bool :=
  ss.flatMap fun s ↦ frameDoubleMC (encodeBinaryNatList s)

private theorem hasCslibEncoding_framedParts :
    HasCslibEncoding encodeFramedParts encColorParts :=
  HasCslibEncoding.of_framedList fun _ ↦ rfl

private theorem length_frameDoubleMC (w : List Bool) :
    (frameDoubleMC w).length = 2 * w.length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  simp [frameDoubleMC, hfm]

private theorem frameDoubleMC_props (w rest : List Bool) :
    let m := w.length
    let L := frameDoubleMC w ++ rest
    L.length / 2 = m + 1 + rest.length / 2 ∧
      (∀ q < m, L.getD (2 * q) false = true ∧ L.getD (2 * q + 1) false = w.getD q false) ∧
      L.getD (2 * m) false = false ∧
      (∀ q, L.getD (2 * (m + 1 + q)) false = rest.getD (2 * q) false ∧
        L.getD (2 * (m + 1 + q) + 1) false = rest.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  have hfd : (frameDoubleMC w).length = 2 * w.length + 2 := length_frameDoubleMC w
  refine ⟨by rw [List.length_append, hfd]; omega, ?_, ?_, ?_⟩
  · intro q hq
    have hlt0 : 2 * q < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hlt1 : 2 * q + 1 < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hget : ∀ (bs : List Bool) (j : ℕ), j < bs.length →
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j) false = true ∧
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j + 1) false = bs.getD j false := by
      intro bs
      induction bs with
      | nil => intro _ hj; simp at hj
      | cons b bs ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega,
            show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using ih j hj'
    simp only [frameDoubleMC, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt0, List.getElem?_append_left hlt1]
    simpa [List.getD_eq_getElem?_getD] using hget w q hq
  · rw [frameDoubleMC, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hfm]), hfm, Nat.sub_self]
    simp
  · intro q
    have h0 : (frameDoubleMC w).length ≤ 2 * (w.length + 1 + q) := by rw [hfd]; omega
    have h1 : (frameDoubleMC w).length ≤ 2 * (w.length + 1 + q) + 1 := by rw [hfd]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h0,
      List.getElem?_append_right h1, hfd]
    rw [show 2 * (w.length + 1 + q) - (2 * w.length + 2) = 2 * q by omega,
      show 2 * (w.length + 1 + q) + 1 - (2 * w.length + 2) = 2 * q + 1 by omega]
    exact ⟨rfl, rfl⟩

private theorem list_range_add_eq_mc (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem rawDelimCount_framedParts (ss : List (List ℕ)) :
    rawDelimCount (encodeFramedParts ss) ((encodeFramedParts ss).length / 2) = ss.length := by
  induction ss with
  | nil => simp [encodeFramedParts, rawDelimCount]
  | cons s ss ih =>
    have hcons : encodeFramedParts (s :: ss) =
        frameDoubleMC (encodeBinaryNatList s) ++ encodeFramedParts ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDoubleMC_props (encodeBinaryNatList s) (encodeFramedParts ss)
    set m := (encodeBinaryNatList s).length
    set L := encodeFramedParts (s :: ss)
    have hpre : ((List.range m).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [hcons, (hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q ↦ !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl
    have hpost : (((List.range ((encodeFramedParts ss).length / 2)).map (m + 1 + ·)).filter
        fun q ↦ !(L.getD (2 * q) false)).length = ss.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by rw [Function.comp_apply, hcons, (hrest q).1]
    simp only [rawDelimCount]
    rw [show L.length / 2 = m + 1 + (encodeFramedParts ss).length / 2 from hcons ▸ hdiv,
      list_range_add_eq_mc (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]
    omega

private theorem rawExtractBits_framedParts (ss : List (List ℕ)) (k : ℕ) :
    rawExtractBits (encodeFramedParts ss) k = encodeBinaryNatList (ss.getD k []) := by
  induction ss generalizing k with
  | nil => simp [encodeFramedParts, rawExtractBits, encodeBinaryNatList_def]
  | cons s ss ih =>
    have hcons : encodeFramedParts (s :: ss) =
        frameDoubleMC (encodeBinaryNatList s) ++ encodeFramedParts ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDoubleMC_props (encodeBinaryNatList s) (encodeFramedParts ss)
    set m := (encodeBinaryNatList s).length
    set L := encodeFramedParts (s :: ss)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp ↦ by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      rw [hcons, (hbit q (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeFramedParts ss) q := fun q ↦ by
      simp only [rawDelimCount]
      rw [list_range_add_eq_mc (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h1 : ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 :=
        hdc_pre m le_rfl
      have h2 : ([m].filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl
      have h3 : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
          ((List.range q).filter
            fun r ↦ !((encodeFramedParts ss).getD (2 * r) false)).length := by
        rw [List.filter_map, List.length_map]
        exact congrArg List.length
          (List.filter_congr fun r _ ↦ by rw [Function.comp_apply, hcons, (hrest r).1])
      rw [h1, h2, h3]
    simp only [rawExtractBits]
    rw [show L.length / 2 = m + 1 + (encodeFramedParts ss).length / 2 from hcons ▸ hdiv,
      list_range_add_eq_mc (m + 1), List.range_succ, List.flatMap_append, List.flatMap_append]
    have hmid : ([m].flatMap fun p ↦
        if L.getD (2 * p) false && decide (rawDelimCount L p = k) then [L.getD (2 * p + 1) false]
        else []) = [] := by
      rw [List.flatMap_cons, List.flatMap_nil, hcons, hdel]; rfl
    rw [hmid, List.append_nil]
    cases k with
    | zero =>
      have hpost_nil :
          ((List.range ((encodeFramedParts ss).length / 2)).map (m + 1 + ·)).flatMap
            (fun p ↦ if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
              [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        rw [hdc_post q]; simp
      rw [hpost_nil, List.append_nil]
      have hpre_eq : (List.range m).flatMap (fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNatList s := by
        have hfm : (List.range m).flatMap (fun p ↦ [(encodeBinaryNatList s).getD p false]) =
            encodeBinaryNatList s := by
          refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
          · simp [List.length_flatMap, List.map_const', m]
          · have him : i < m := by simpa [List.length_flatMap, List.map_const'] using hi₁
            have hget := getD_flatMap_const (f := fun p ↦ [(encodeBinaryNatList s).getD p false])
              (m := 1) (fun _ ↦ rfl) (List.range m) false (k := i) (j := 0) (by simpa using him)
              (by decide)
            rw [Nat.mul_one, Nat.add_zero, List.getElem_range, List.getD_cons_zero,
              List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hget
            exact hget
        rw [← hfm]
        refine List.flatMap_congr fun p hp ↦ ?_
        have hpm : p < m := List.mem_range.mp hp
        rw [hdc_pre p hpm.le, hcons, (hbit p hpm).1, (hbit p hpm).2]; simp
      simpa using hpre_eq
    | succ k =>
      have hpre_nil : (List.range m).flatMap (fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = k + 1) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [hdc_pre p (List.mem_range.mp hp).le]; simp
      rw [hpre_nil, List.nil_append, List.flatMap_map]
      have hpost_eq : (List.range ((encodeFramedParts ss).length / 2)).flatMap
          (fun q ↦ if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k + 1)
            then [L.getD (2 * (m + 1 + q) + 1) false] else []) =
          rawExtractBits (encodeFramedParts ss) k := by
        rw [rawExtractBits_def]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdc_post q, hcons, (hrest q).1, (hrest q).2]
        have heq : decide (1 + rawDelimCount (encodeFramedParts ss) q = k + 1) =
            decide (rawDelimCount (encodeFramedParts ss) q = k) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        rw [heq]
      simpa only [Function.comp_apply, List.getD_cons_succ] using hpost_eq.trans (ih k)

private theorem computableInPolyTime_frameDoubleMC :
    ComputableInPolyTime (id : List Bool → List Bool) id frameDoubleMC := by
  let hbody : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  have hbuild := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hbody
  refine (polyTime_list_append hbuild (computableInPolyTime_const _ id [false, false])).of_eq
    fun w ↦ ?_
  have hflat : (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := by
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg ([true, b] ++ ·) ih
  simp only [frameDoubleMC, id_eq, hflat]

private theorem computableInPolyTime_length_colorParts :
    ComputableInPolyTime encColorParts unaryUnit (fun ss : List (List ℕ) ↦ ss.length) := by
  have hhalf : ComputableInPolyTime encodeFramedParts unaryUnit
      (fun ss : List (List ℕ) ↦ (encodeFramedParts ss).length / 2) :=
    polyTime_div (computableInPolyTime_length encodeFramedParts)
      (computableInPolyTime_const _ unaryUnit 2)
  have hraw := ((computableInPolyTime_encode_raw encodeFramedParts).prodMk hhalf).comp
    computableInPolyTime_rawDelimCount
  exact hasCslibEncoding_framedParts.of_cslib.comp
    (hraw.of_eq fun ss ↦ rawDelimCount_framedParts ss)

private theorem computableInPolyTime_getD_colorParts :
    ComputableInPolyTime (encodeProdList encColorParts unaryUnit) encodeBinaryNatList
      (fun p : List (List ℕ) × ℕ ↦ p.1.getD p.2 []) := by
  have hto : ComputableInPolyTime (encodeProdList encColorParts unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List (List ℕ) × ℕ ↦ (encodeFramedParts p.1, p.2)) :=
    ((computableInPolyTime_fst encColorParts unaryUnit).comp
      (hasCslibEncoding_framedParts.of_cslib.comp
        (computableInPolyTime_encode_raw encodeFramedParts))).prodMk
      (computableInPolyTime_snd encColorParts unaryUnit)
  exact computableInPolyTime_of_raw (hto.comp computableInPolyTime_rawExtractBits)
    fun p ↦ rawExtractBits_framedParts p.1 p.2

private theorem computableInPolyTime_build_colorParts {γ αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} {bound : γ → ℕ} {item : γ × ℕ → List ℕ}
    (hb : ComputableInPolyTime ea unaryUnit bound)
    (hi : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNatList item) :
    ComputableInPolyTime ea encColorParts
      (fun x ↦ (List.range (bound x)).map fun i ↦ item (x, i)) := by
  have hchunk : ComputableInPolyTime (encodeProdList ea unaryUnit) id
      (fun p : γ × ℕ ↦ frameDoubleMC (encodeBinaryNatList (item p))) :=
    (hi.comp computableInPolyTime_encodeBinaryNatList_raw).comp computableInPolyTime_frameDoubleMC
  have hframed : ComputableInPolyTime ea encodeFramedParts
      (fun x ↦ (List.range (bound x)).map fun i ↦ item (x, i)) :=
    computableInPolyTime_of_raw (hb.build_flatMap_bool hchunk) fun x ↦ by
      simp [encodeFramedParts, List.flatMap_map]
  exact hframed.comp hasCslibEncoding_framedParts.to_cslib

private theorem computableInPolyTime_unary_to_binNat_mc :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.2 + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n

/-- Projecting `MulticoloredCliqueInstance.graph` is computable in polynomial time. -/
theorem computableInPolyTime_multicolored_graph {γ αΓ : Type} {encIn : γ → List αΓ}
    {f : γ → MulticoloredCliqueInstance}
    (hf : ComputableInPolyTime encIn encMulticoloredCliqueInstance f) :
    ComputableInPolyTime encIn encFinGraph (fun a ↦ (f a).graph) := by
  have hpair : ComputableInPolyTime encMulticoloredCliqueInstance
      (encPair encFinGraph encColorParts)
      (fun x : MulticoloredCliqueInstance ↦ (x.graph, x.parts)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encMulticoloredCliqueInstance)
      fun _ ↦ rfl
  have hbridge : HasCslibEncoding (encodeProdList encFinGraph encColorParts)
      (encPair encFinGraph encColorParts) := inferInstance
  exact ((hf.comp hpair).comp hbridge.of_cslib).comp
    (computableInPolyTime_fst encFinGraph encColorParts)

/-- Projecting `MulticoloredCliqueInstance.parts` is computable in polynomial time. -/
theorem computableInPolyTime_multicolored_parts {γ αΓ : Type} {encIn : γ → List αΓ}
    {f : γ → MulticoloredCliqueInstance}
    (hf : ComputableInPolyTime encIn encMulticoloredCliqueInstance f) :
    ComputableInPolyTime encIn encColorParts (fun a ↦ (f a).parts) := by
  have hpair : ComputableInPolyTime encMulticoloredCliqueInstance
      (encPair encFinGraph encColorParts)
      (fun x : MulticoloredCliqueInstance ↦ (x.graph, x.parts)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encMulticoloredCliqueInstance)
      fun _ ↦ rfl
  have hbridge : HasCslibEncoding (encodeProdList encFinGraph encColorParts)
      (encPair encFinGraph encColorParts) := inferInstance
  exact ((hf.comp hpair).comp hbridge.of_cslib).comp
    (computableInPolyTime_snd encFinGraph encColorParts)

/-- Constructing a `MulticoloredCliqueInstance` is computable in polynomial time. -/
theorem computableInPolyTime_multicolored_mk {γ αΓ : Type} {encIn : γ → List αΓ}
    {g : γ → SimpleGraph.FinGraph} {p : γ → List (List ℕ)}
    (hg : ComputableInPolyTime encIn encFinGraph g)
    (hp : ComputableInPolyTime encIn encColorParts p) :
    ComputableInPolyTime encIn encMulticoloredCliqueInstance
      (fun a ↦ (⟨g a, p a⟩ : MulticoloredCliqueInstance)) := by
  have hbridge : HasCslibEncoding (encodeProdList encFinGraph encColorParts)
      (encPair encFinGraph encColorParts) := inferInstance
  exact computableInPolyTime_of_encode_eq ((hg.prodMk hp).comp hbridge.to_cslib) fun _ ↦ rfl

/-! ### `k`-partite predicate and polynomial-time decision test -/

private theorem encodeFinGraph_getD_entry_mc (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

/-- Semantic predicate stating that `x.parts` partitions `{0, …, x.graph.1 - 1}` into pairwise
disjoint independent color classes of `x.graph`. -/
def MulticoloredCliqueInstance.IsKPartite (x : MulticoloredCliqueInstance) : Prop :=
  (∀ p ∈ x.parts, ∀ v ∈ p, v < x.graph.1) ∧
  (∀ v : Fin x.graph.1, ∃ p ∈ x.parts, v.val ∈ p) ∧
  (∀ i j (hi : i < x.parts.length) (hj : j < x.parts.length),
    i < j → ∀ v, v ∈ x.parts[i] → v ∉ x.parts[j]) ∧
  (∀ p ∈ x.parts, ∀ u : Fin x.graph.1, u.val ∈ p → ∀ v : Fin x.graph.1, v.val ∈ p →
    ¬x.graph.2.Adj u v)

/-- Boolean test for `MulticoloredCliqueInstance.IsKPartite`. -/
noncomputable def MulticoloredCliqueInstance.isKPartiteBool (x : MulticoloredCliqueInstance) :
    Bool :=
  let n := x.graph.1
  let k := x.parts.length
  ((List.range k).all fun i ↦
    (List.range (x.parts.getD i []).length).all fun a ↦
      decide ((x.parts.getD i []).getD a 0 < n)) &&
  ((List.range n).all fun v ↦
    (List.range k).any fun i ↦
      (List.range (x.parts.getD i []).length).any fun a ↦
        decide ((x.parts.getD i []).getD a 0 = v)) &&
  ((List.range k).all fun i ↦
    (List.range k).all fun j ↦
      decide (j ≤ i) ||
      (List.range (x.parts.getD i []).length).all fun a ↦
        (List.range (x.parts.getD j []).length).all fun b ↦
          !decide ((x.parts.getD i []).getD a 0 = (x.parts.getD j []).getD b 0)) &&
  ((List.range k).all fun i ↦
    (List.range (x.parts.getD i []).length).all fun a ↦
      (List.range (x.parts.getD i []).length).all fun b ↦
        let u := clampBinToUnary n ((x.parts.getD i []).getD a 0)
        let v := clampBinToUnary n ((x.parts.getD i []).getD b 0)
        !((SimpleGraph.encodeFinGraph x.graph).getD (u * n + v) false))

/-- `isKPartiteBool` decides `IsKPartite`. -/
theorem MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff (x : MulticoloredCliqueInstance) :
    x.isKPartiteBool = true ↔ x.IsKPartite := by
  classical
  simp only [isKPartiteBool, IsKPartite, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not,
    and_assoc]
  constructor
  · rintro ⟨hc1, hc2, hc3, hc4⟩
    have h1 : ∀ p ∈ x.parts, ∀ v ∈ p, v < x.graph.1 := by
      intro p hp v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
      have h := hc1 i hi a (by rwa [List.getD_eq_getElem _ _ hi])
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ha] at h
    refine ⟨h1, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨i, hi, a, ha, heq⟩ := hc2 v.val v.isLt
      rw [List.getD_eq_getElem _ _ hi] at ha heq
      rw [List.getD_eq_getElem _ _ ha] at heq
      exact ⟨x.parts[i], List.getElem_mem hi, heq ▸ List.getElem_mem ha⟩
    · intro i j hi hj hij v hvi hvj
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hvi
      obtain ⟨b, hb, hvb⟩ := List.getElem_of_mem hvj
      rcases hc3 i hi j hj with hle | hne
      · omega
      · have h := hne a (by rwa [List.getD_eq_getElem _ _ hi]) b
          (by rwa [List.getD_eq_getElem _ _ hj])
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
          List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
        exact h hvb.symm
    · intro p hp u hu v hv hadj
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨a, ha, hua⟩ := List.getElem_of_mem hu
      obtain ⟨b, hb, hvb⟩ := List.getElem_of_mem hv
      have h := hc4 i hi a (by rwa [List.getD_eq_getElem _ _ hi]) b
        (by rwa [List.getD_eq_getElem _ _ hi])
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ha,
        List.getD_eq_getElem _ _ hb, hua, hvb, clampBinToUnary_eq_min, clampBinToUnary_eq_min,
        Nat.min_eq_left u.isLt.le, Nat.min_eq_left v.isLt.le,
        encodeFinGraph_getD_entry_mc x.graph u v] at h
      simp [hadj] at h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi a ha
      rw [List.getD_eq_getElem _ _ hi] at ha ⊢
      rw [List.getD_eq_getElem _ _ ha]
      exact h1 _ (List.getElem_mem hi) _ (List.getElem_mem ha)
    · intro v hv
      obtain ⟨p, hp, hvp⟩ := h2 ⟨v, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨a, ha, hva⟩ := List.getElem_of_mem hvp
      refine ⟨i, hi, a, by rwa [List.getD_eq_getElem _ _ hi], ?_⟩
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ha, hva]
    · intro i hi j hj
      by_cases hle : j ≤ i
      · exact Or.inl hle
      · refine Or.inr fun a ha b hb heq ↦ ?_
        rw [List.getD_eq_getElem _ _ hi] at ha heq
        rw [List.getD_eq_getElem _ _ hj] at hb heq
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
        exact h3 i j hi hj (by omega) _ (List.getElem_mem ha) (heq ▸ List.getElem_mem hb)
    · intro i hi a ha b hb
      rw [List.getD_eq_getElem _ _ hi] at ha hb ⊢
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
      have hu_lt : x.parts[i][a] < x.graph.1 := h1 _ (List.getElem_mem hi) _ (List.getElem_mem ha)
      have hv_lt : x.parts[i][b] < x.graph.1 := h1 _ (List.getElem_mem hi) _ (List.getElem_mem hb)
      rw [clampBinToUnary_eq_min, clampBinToUnary_eq_min, Nat.min_eq_left hu_lt.le,
        Nat.min_eq_left hv_lt.le]
      have hbit :=
        encodeFinGraph_getD_entry_mc x.graph ⟨x.parts[i][a], hu_lt⟩ ⟨x.parts[i][b], hv_lt⟩
      change (SimpleGraph.encodeFinGraph x.graph).getD
        (x.parts[i][a] * x.graph.1 + x.parts[i][b]) false = _ at hbit
      rw [hbit]
      simp [h4 _ (List.getElem_mem hi) ⟨x.parts[i][a], hu_lt⟩ (List.getElem_mem ha)
        ⟨x.parts[i][b], hv_lt⟩ (List.getElem_mem hb)]

/-- `isKPartiteBool` is computable in polynomial time. -/
theorem computableInPolyTime_isKPartiteBool :
    ComputableInPolyTime encMulticoloredCliqueInstance encodeBool
      MulticoloredCliqueInstance.isKPartiteBool := by
  let eX := encMulticoloredCliqueInstance
  have hG : ComputableInPolyTime eX encFinGraph (fun x : MulticoloredCliqueInstance ↦ x.graph) :=
    computableInPolyTime_multicolored_graph (computableInPolyTime_id eX)
  have hP : ComputableInPolyTime eX encColorParts (fun x : MulticoloredCliqueInstance ↦ x.parts) :=
    computableInPolyTime_multicolored_parts (computableInPolyTime_id eX)
  have hn : ComputableInPolyTime eX unaryUnit (fun x : MulticoloredCliqueInstance ↦ x.graph.1) :=
    ((hG.comp (computableInPolyTime_length encFinGraph)).comp
      computableInPolyTime_isqrt_unary).of_eq fun x ↦ by
      simp [encFinGraph, SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hnBin : ComputableInPolyTime eX encodeBinaryNat
      (fun x : MulticoloredCliqueInstance ↦ x.graph.1) :=
    hn.comp computableInPolyTime_unary_to_binNat_mc
  have hk : ComputableInPolyTime eX unaryUnit
      (fun x : MulticoloredCliqueInstance ↦ x.parts.length) :=
    hP.comp computableInPolyTime_length_colorParts
  have hbits : ComputableInPolyTime eX (id : List Bool → List Bool)
      (fun x : MulticoloredCliqueInstance ↦ SimpleGraph.encodeFinGraph x.graph) :=
    hG.comp (computableInPolyTime_encode_raw encFinGraph)
  have hc1 : ComputableInPolyTime eX encodeBool
      (fun x : MulticoloredCliqueInstance ↦
        (List.range x.parts.length).all fun i ↦
          (List.range (x.parts.getD i []).length).all fun a ↦
            decide ((x.parts.getD i []).getD a 0 < x.graph.1)) := by
    let e1 := encodeProdList eX unaryUnit
    have hx1 := computableInPolyTime_fst eX unaryUnit
    have hi1 := computableInPolyTime_snd eX unaryUnit
    have hpi : ComputableInPolyTime e1 encodeBinaryNatList
        (fun p : MulticoloredCliqueInstance × ℕ ↦ p.1.parts.getD p.2 []) :=
      ((hx1.comp hP).prodMk hi1).comp computableInPolyTime_getD_colorParts
    have hinner2 : ComputableInPolyTime (encodeProdList e1 unaryUnit) encodeBool
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦
          decide ((q.1.1.parts.getD q.1.2 []).getD q.2 0 < q.1.1.graph.1)) := by
      have hp2 := computableInPolyTime_fst e1 unaryUnit
      have ha2 := computableInPolyTime_snd e1 unaryUnit
      have hva := ((hp2.comp hpi).prodMk ha2).comp computableInPolyTime_getD_binNatList
      exact (hva.prodMk ((hp2.comp hx1).comp hnBin)).comp computableInPolyTime_lt_binNat
    exact hk.forall_lt ((hpi.comp computableInPolyTime_length_binNatList).forall_lt hinner2)
  have hc2 : ComputableInPolyTime eX encodeBool
      (fun x : MulticoloredCliqueInstance ↦
        (List.range x.graph.1).all fun v ↦
          (List.range x.parts.length).any fun i ↦
            (List.range (x.parts.getD i []).length).any fun a ↦
              decide ((x.parts.getD i []).getD a 0 = v)) := by
    let e1 := encodeProdList eX unaryUnit
    let e2 := encodeProdList e1 unaryUnit
    have hx1 := computableInPolyTime_fst eX unaryUnit
    have hv1 := computableInPolyTime_snd eX unaryUnit
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have hi2 := computableInPolyTime_snd e1 unaryUnit
    have hpi : ComputableInPolyTime e2 encodeBinaryNatList
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.1.1.parts.getD q.2 []) :=
      (((hp2.comp hx1).comp hP).prodMk hi2).comp computableInPolyTime_getD_colorParts
    have hinner3 : ComputableInPolyTime (encodeProdList e2 unaryUnit) encodeBool
        (fun r : ((MulticoloredCliqueInstance × ℕ) × ℕ) × ℕ ↦
          decide ((r.1.1.1.parts.getD r.1.2 []).getD r.2 0 = r.1.1.2)) := by
      have hq3 := computableInPolyTime_fst e2 unaryUnit
      have ha3 := computableInPolyTime_snd e2 unaryUnit
      have hva := ((hq3.comp hpi).prodMk ha3).comp computableInPolyTime_getD_binNatList
      have hv3 := ((hq3.comp hp2).comp hv1).comp computableInPolyTime_unary_to_binNat_mc
      exact (hva.prodMk hv3).comp computableInPolyTime_eq_binNat
    exact hn.forall_lt ((hx1.comp hk).exists_lt
      ((hpi.comp computableInPolyTime_length_binNatList).exists_lt hinner3))
  have hc3 : ComputableInPolyTime eX encodeBool
      (fun x : MulticoloredCliqueInstance ↦
        (List.range x.parts.length).all fun i ↦
          (List.range x.parts.length).all fun j ↦
            decide (j ≤ i) ||
            (List.range (x.parts.getD i []).length).all fun a ↦
              (List.range (x.parts.getD j []).length).all fun b ↦
                !decide ((x.parts.getD i []).getD a 0 = (x.parts.getD j []).getD b 0)) := by
    let e1 := encodeProdList eX unaryUnit
    let e2 := encodeProdList e1 unaryUnit
    let e3 := encodeProdList e2 unaryUnit
    have hx1 := computableInPolyTime_fst eX unaryUnit
    have hi1 := computableInPolyTime_snd eX unaryUnit
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have hj2 := computableInPolyTime_snd e1 unaryUnit
    have hle := polyTime_le hj2 (hp2.comp hi1)
    have hpi : ComputableInPolyTime e2 encodeBinaryNatList
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.1.1.parts.getD q.1.2 []) :=
      (((hp2.comp hx1).comp hP).prodMk (hp2.comp hi1)).comp computableInPolyTime_getD_colorParts
    have hpj : ComputableInPolyTime e2 encodeBinaryNatList
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.1.1.parts.getD q.2 []) :=
      (((hp2.comp hx1).comp hP).prodMk hj2).comp computableInPolyTime_getD_colorParts
    have hq3 := computableInPolyTime_fst e2 unaryUnit
    have ha3 := computableInPolyTime_snd e2 unaryUnit
    have hinner4 : ComputableInPolyTime (encodeProdList e3 unaryUnit) encodeBool
        (fun s : (((MulticoloredCliqueInstance × ℕ) × ℕ) × ℕ) × ℕ ↦
          !decide ((s.1.1.1.1.parts.getD s.1.1.1.2 []).getD s.1.2 0 =
            (s.1.1.1.1.parts.getD s.1.1.2 []).getD s.2 0)) := by
      have hr4 := computableInPolyTime_fst e3 unaryUnit
      have hb4 := computableInPolyTime_snd e3 unaryUnit
      have hva := (((hr4.comp hq3).comp hpi).prodMk (hr4.comp ha3)).comp
        computableInPolyTime_getD_binNatList
      have hvb := (((hr4.comp hq3).comp hpj).prodMk hb4).comp computableInPolyTime_getD_binNatList
      exact ((hva.prodMk hvb).comp computableInPolyTime_eq_binNat).not
    exact hk.forall_lt ((hx1.comp hk).forall_lt (hle.or
      ((hpi.comp computableInPolyTime_length_binNatList).forall_lt
        (((hq3.comp hpj).comp computableInPolyTime_length_binNatList).forall_lt hinner4))))
  have hc4 : ComputableInPolyTime eX encodeBool
      (fun x : MulticoloredCliqueInstance ↦
        (List.range x.parts.length).all fun i ↦
          (List.range (x.parts.getD i []).length).all fun a ↦
            (List.range (x.parts.getD i []).length).all fun b ↦
              let u := clampBinToUnary x.graph.1 ((x.parts.getD i []).getD a 0)
              let v := clampBinToUnary x.graph.1 ((x.parts.getD i []).getD b 0)
              !((SimpleGraph.encodeFinGraph x.graph).getD (u * x.graph.1 + v) false)) := by
    let e1 := encodeProdList eX unaryUnit
    let e2 := encodeProdList e1 unaryUnit
    have hx1 := computableInPolyTime_fst eX unaryUnit
    have hi1 := computableInPolyTime_snd eX unaryUnit
    have hpi : ComputableInPolyTime e1 encodeBinaryNatList
        (fun p : MulticoloredCliqueInstance × ℕ ↦ p.1.parts.getD p.2 []) :=
      ((hx1.comp hP).prodMk hi1).comp computableInPolyTime_getD_colorParts
    have hlen_i := hpi.comp computableInPolyTime_length_binNatList
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have ha2 := computableInPolyTime_snd e1 unaryUnit
    have hinner3 : ComputableInPolyTime (encodeProdList e2 unaryUnit) encodeBool
        (fun r : ((MulticoloredCliqueInstance × ℕ) × ℕ) × ℕ ↦
          let u := clampBinToUnary r.1.1.1.graph.1 ((r.1.1.1.parts.getD r.1.1.2 []).getD r.1.2 0)
          let v := clampBinToUnary r.1.1.1.graph.1 ((r.1.1.1.parts.getD r.1.1.2 []).getD r.2 0)
          !((SimpleGraph.encodeFinGraph r.1.1.1.graph).getD (u * r.1.1.1.graph.1 + v) false)) := by
      have hq3 := computableInPolyTime_fst e2 unaryUnit
      have hb3 := computableInPolyTime_snd e2 unaryUnit
      have hn3 := ((hq3.comp hp2).comp hx1).comp hn
      have hbits3 := ((hq3.comp hp2).comp hx1).comp hbits
      have hva := (((hq3.comp hp2).comp hpi).prodMk (hq3.comp ha2)).comp
        computableInPolyTime_getD_binNatList
      have hvb := (((hq3.comp hp2).comp hpi).prodMk hb3).comp computableInPolyTime_getD_binNatList
      have hu := computableInPolyTime_clampBinToUnary hn3 hva
      have hv := computableInPolyTime_clampBinToUnary hn3 hvb
      exact (polyTime_list_getD hbits3 (polyTime_add (polyTime_mul hu hn3) hv)).not
    exact hk.forall_lt (hlen_i.forall_lt ((hp2.comp hlen_i).forall_lt hinner3))
  exact ((hc1.and hc2).and hc3).and hc4

/-! ### `MulticoloredClique` language and transversal characterization -/

/-- **The Multicolored Clique problem**: `k`-partite graph instances `(G, (V₀, …, V_{k - 1}))` such
that `G` contains a clique of size `k`. -/
def MulticoloredClique : Set MulticoloredCliqueInstance :=
  {x | x.IsKPartite ∧ (x.graph, x.parts.length) ∈ cliqueLanguage}

/-- In a `k`-partite instance, every vertex in any color class is `< x.graph.1`. -/
theorem MulticoloredCliqueInstance.IsKPartite.lt_numVertices_of_mem_parts
    {x : MulticoloredCliqueInstance} (hx : x.IsKPartite) {p : List ℕ} (hp : p ∈ x.parts)
    {v : ℕ} (hv : v ∈ p) : v < x.graph.1 :=
  hx.1 p hp v hv

/-- In a `k`-partite instance, two vertices in color classes at distinct indices are unequal. -/
theorem MulticoloredCliqueInstance.IsKPartite.ne_of_mem_parts {x : MulticoloredCliqueInstance}
    (hx : x.IsKPartite) {i j : ℕ} (hi : i < x.parts.length) (hj : j < x.parts.length)
    (hne : i ≠ j) {u v : ℕ} (hu : u ∈ x.parts[i]) (hv : v ∈ x.parts[j]) : u ≠ v := by
  intro huv
  subst huv
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hx.2.2.1 i j hi hj hij u hu hv
  · exact hx.2.2.1 j i hj hi hji u hv hu

/-- **Transversal characterization of `MulticoloredClique`**: a `k`-partite instance belongs to
`MulticoloredClique` if and only if there is a list `S` of length `k` choosing one vertex from each
color class `x.parts[i]` whose chosen vertices are pairwise adjacent in `x.graph`. -/
theorem mem_MulticoloredClique_iff_exists_choice {x : MulticoloredCliqueInstance} :
    x ∈ MulticoloredClique ↔
      x.IsKPartite ∧ ∃ S : List (Fin x.graph.1), ∃ hlen : S.length = x.parts.length,
        (∀ i (hi : i < x.parts.length), (S[i]'(hlen.symm ▸ hi)).val ∈ x.parts[i]) ∧
        ∀ i j (hi : i < S.length) (hj : j < S.length), i < j →
          x.graph.2.Adj S[i] S[j] := by
  classical
  simp only [MulticoloredClique, Set.mem_ofPred_eq, mem_cliqueLanguage_iff]
  refine and_congr_right fun hx ↦ ?_
  set k := x.parts.length
  constructor
  · rintro ⟨T, hclique⟩
    have hpair := hclique.isClique
    have hcard := hclique.card_eq
    have hcolor : ∀ v : T, ∃ i : Fin k, v.val.val ∈ x.parts[i.val] := by
      intro ⟨v, _⟩
      obtain ⟨p, hp, hvp⟩ := hx.2.1 v
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨i, hi⟩, hvp⟩
    choose color hcolor_mem using hcolor
    have hinj : Function.Injective color := by
      intro u v huv
      by_contra hne
      have hadj : x.graph.2.Adj u.val v.val :=
        hpair u.property v.property (Subtype.coe_ne_coe.mpr hne)
      exact hx.2.2.2 (x.parts[(color u).val]) (List.getElem_mem _) u.val (hcolor_mem u)
        v.val (huv ▸ hcolor_mem v) hadj
    have hcardT : Fintype.card T = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, hcard, Fintype.card_fin]
    let e : T ≃ Fin k := Equiv.ofBijective color
      ((Fintype.bijective_iff_injective_and_card color).2 ⟨hinj, hcardT⟩)
    refine ⟨List.ofFn (fun i : Fin k ↦ (e.symm i).val), List.length_ofFn, ?_, ?_⟩
    · intro i hi
      simp only [List.getElem_ofFn]
      have heq : color (e.symm ⟨i, hi⟩) = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
      simpa [heq] using hcolor_mem (e.symm ⟨i, hi⟩)
    · intro i j hi hj hij
      rw [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      have hne_fin : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      have hne_sub : e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := e.symm.injective.ne hne_fin
      exact hpair (e.symm ⟨i, hi⟩).property (e.symm ⟨j, hj⟩).property
        (Subtype.coe_ne_coe.mpr hne_sub)
  · rintro ⟨S, hlen, hmem, hadj⟩
    have hnodup : S.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      dsimp only at hij
      by_contra hne
      have hne_idx : i ≠ j := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact (hadj i j hi hj hlt).ne hij
      · exact (hadj j i hj hi hgt).ne hij.symm
    refine ⟨S.toFinset, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hu)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
      have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hadj i j hi hj hlt
      · exact (hadj j i hj hi hgt).symm
    · rw [List.toFinset_card_of_nodup hnodup, hlen]

/-- Reduction from `MulticoloredClique` to `cliqueLanguage` checking `isKPartiteBool` first. -/
noncomputable def multicoloredToClique (x : MulticoloredCliqueInstance) : CliqueInstance :=
  if x.isKPartiteBool then (x.graph, x.parts.length) else (⟨0, ⊥⟩, 1)

/-- `multicoloredToClique` is computable in polynomial time. -/
theorem computableInPolyTime_multicoloredToClique :
    ComputableInPolyTime encMulticoloredCliqueInstance encodeClique multicoloredToClique := by
  have hg := computableInPolyTime_multicolored_graph
    (computableInPolyTime_id encMulticoloredCliqueInstance)
  have hp := computableInPolyTime_multicolored_parts
    (computableInPolyTime_id encMulticoloredCliqueInstance)
  have hlen := hp.comp computableInPolyTime_length_colorParts
  have hyes : ComputableInPolyTime encMulticoloredCliqueInstance encodeClique
      (fun x : MulticoloredCliqueInstance ↦ (x.graph, x.parts.length)) :=
    hg.prodMk hlen
  exact ComputableInPolyTime.ite computableInPolyTime_isKPartiteBool hyes
    (computableInPolyTime_const encMulticoloredCliqueInstance encodeClique (⟨0, ⊥⟩, 1))

/-- `multicoloredToClique x` belongs to `cliqueLanguage` if and only if `x` belongs to
`MulticoloredClique`. -/
theorem multicoloredToClique_mem_iff (x : MulticoloredCliqueInstance) :
    multicoloredToClique x ∈ cliqueLanguage ↔ x ∈ MulticoloredClique := by
  unfold multicoloredToClique
  by_cases hk : x.isKPartiteBool = true
  · simp only [hk, ↓reduceIte, MulticoloredClique, Set.mem_ofPred_eq,
      (MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff x).1 hk, true_and]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, MulticoloredClique, Set.mem_ofPred_eq]
    have hnot : ¬x.IsKPartite := fun h ↦
      hk ((MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff x).2 h)
    refine iff_of_false ?_ fun h ↦ hnot h.1
    rintro ⟨S, hcl⟩
    have hcard := hcl.card_eq
    have hempty : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hempty] at hcard

/-- `multicoloredToClique` is a polynomial-time many-one reduction from `MulticoloredClique` to
`cliqueLanguage`. -/
theorem polyTimeReducible_MulticoloredClique_Clique :
    PolyTimeManyOneReducible encMulticoloredCliqueInstance encodeClique
      MulticoloredClique cliqueLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨multicoloredToClique, computableInPolyTime_multicoloredToClique, fun x ↦
      (multicoloredToClique_mem_iff x).symm⟩

/-- **`MulticoloredClique ∈ InNP`**. -/
theorem MulticoloredClique_mem_NP : InNP encMulticoloredCliqueInstance MulticoloredClique :=
  cliqueLanguage_inNP.of_manyOneReducible polyTimeReducible_MulticoloredClique_Clique

/-! ### Parameterized reduction from `cliqueLanguage` to `MulticoloredClique` -/

private def noMulticoloredInstance : MulticoloredCliqueInstance :=
  ⟨⟨1, ⊥⟩, [[0], []]⟩

private theorem noMulticoloredInstance_isKPartite : noMulticoloredInstance.IsKPartite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    simp only [noMulticoloredInstance, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [List.mem_singleton] at hv; subst hv; decide
    · simp at hv
  · intro v
    have hv0 : v.val = 0 := Nat.lt_one_iff.mp v.isLt
    exact ⟨[0], by simp [noMulticoloredInstance], by simp [hv0]⟩
  · intro i j hi hj hij v _ hvj
    simp only [noMulticoloredInstance, List.length_cons, List.length_nil] at hi hj
    have h0 : i = 0 ∧ j = 1 := by omega
    rcases h0 with ⟨rfl, rfl⟩
    simp [noMulticoloredInstance] at hvj
  · intro _ _ _ _ _ _ hadj
    exact hadj

private theorem noMulticoloredInstance_notMem : noMulticoloredInstance ∉ MulticoloredClique := by
  rw [mem_MulticoloredClique_iff_exists_choice]
  rintro ⟨-, S, hlen, hmem, -⟩
  have h1 : 1 < noMulticoloredInstance.parts.length := by decide
  have hm := hmem 1 h1
  simp [noMulticoloredInstance] at hm

private def colorVertex (n i idx : ℕ) : ℕ :=
  i * n + idx

private theorem colorVertex_inj {n i₁ idx₁ i₂ idx₂ : ℕ} (h₁ : idx₁ < n) (h₂ : idx₂ < n)
    (heq : colorVertex n i₁ idx₁ = colorVertex n i₂ idx₂) : i₁ = i₂ ∧ idx₁ = idx₂ := by
  unfold colorVertex at heq
  have hdiv₁ : (i₁ * n + idx₁) / n = i₁ := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h₁,
      Nat.zero_add]
  have hdiv₂ : (i₂ * n + idx₂) / n = i₂ := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h₂,
      Nat.zero_add]
  have hi : i₁ = i₂ := by rw [← hdiv₁, ← hdiv₂, heq]
  subst hi
  exact ⟨rfl, by omega⟩

private def buildColorParts (n k : ℕ) : List (List ℕ) :=
  (List.range k).map fun i ↦ (List.range n).map (colorVertex n i)

private def buildColorGraph (G : SimpleGraph.FinGraph) (k : ℕ) : SimpleGraph.FinGraph :=
  ⟨k * G.1,
    { Adj := fun u v ↦
        u.val / G.1 ≠ v.val / G.1 ∧
          ∃ (hu : u.val % G.1 < G.1) (hv : v.val % G.1 < G.1),
            G.2.Adj ⟨u.val % G.1, hu⟩ ⟨v.val % G.1, hv⟩
      symm := ⟨fun _ _ ⟨hne, hu, hv, hadj⟩ ↦ ⟨hne.symm, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }⟩

/-- **Reduction from `cliqueLanguage` to `MulticoloredClique`**: given `(⟨n, G⟩, k)`, if `k ≤ n`,
create `k` copies `V₀, …, V_{k - 1}` of `Fin n` on vertex set `Fin (k * n)` with edges
`(i, a) -- (j, b)` whenever `i ≠ j` and `G.Adj a b`; if `k > n`, return the fixed `k`-partite
no-instance `noMulticoloredInstance`. -/
def cliqueToMulticoloredClique (x : CliqueInstance) : MulticoloredCliqueInstance :=
  if decide (x.2 ≤ x.1.1) then
    ⟨buildColorGraph x.1 x.2, buildColorParts x.1.1 x.2⟩
  else
    noMulticoloredInstance

/-- Every output of `cliqueToMulticoloredClique` is `k`-partite. -/
theorem cliqueToMulticoloredClique_isKPartite (x : CliqueInstance) :
    (cliqueToMulticoloredClique x).IsKPartite := by
  rcases x with ⟨⟨n, G⟩, k⟩
  unfold cliqueToMulticoloredClique
  by_cases hkn : k ≤ n
  · simp only [decide_eq_true hkn, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp v hv
      simp only [buildColorParts, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      change i * n + a < k * n
      nlinarith
    · intro v
      have hv_lt : v.val < k * n := v.isLt
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp at hv_lt
        · exact hp
      have hi : v.val / n < k := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hv_lt)
      refine ⟨(List.range n).map (colorVertex n (v.val / n)),
        List.mem_map.mpr ⟨v.val / n, List.mem_range.mpr hi, rfl⟩,
        List.mem_map.mpr ⟨v.val % n, List.mem_range.mpr (Nat.mod_lt _ hn_pos), ?_⟩⟩
      simp only [colorVertex]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod v.val n
    · intro i j hi hj hij v hvi hvj
      simp only [buildColorParts, List.length_map, List.length_range] at hi hj
      simp only [buildColorParts, List.getElem_map, List.getElem_range, List.mem_map,
        List.mem_range] at hvi hvj
      obtain ⟨a, ha, rfl⟩ := hvi
      obtain ⟨b, hb, heq⟩ := hvj
      obtain ⟨rfl, -⟩ := colorVertex_inj hb ha heq
      omega
    · intro p hp u hu v hv hadj
      simp only [buildColorParts, List.mem_map, List.mem_range] at hp
      obtain ⟨c, -, rfl⟩ := hp
      simp only [List.mem_map, List.mem_range] at hu hv
      obtain ⟨a, ha, hua⟩ := hu
      obtain ⟨b, hb, hvb⟩ := hv
      have hdu : u.val / n = c := by
        rw [← hua, colorVertex, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt ha, Nat.zero_add]
      have hdv : v.val / n = c := by
        rw [← hvb, colorVertex, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hb, Nat.zero_add]
      exact hadj.1 (hdu.trans hdv.symm)
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
    exact noMulticoloredInstance_isKPartite

/-- Correctness of `cliqueToMulticoloredClique`:
`cliqueToMulticoloredClique x ∈ MulticoloredClique ↔ x ∈ cliqueLanguage`. -/
theorem cliqueToMulticoloredClique_mem_iff (x : CliqueInstance) :
    cliqueToMulticoloredClique x ∈ MulticoloredClique ↔ x ∈ cliqueLanguage := by
  have hkpart := cliqueToMulticoloredClique_isKPartite x
  rcases x with ⟨⟨n, G⟩, k⟩
  unfold cliqueToMulticoloredClique
  by_cases hkn : k ≤ n
  · have hkpart' : (⟨buildColorGraph ⟨n, G⟩ k, buildColorParts n k⟩ :
        MulticoloredCliqueInstance).IsKPartite := by
      simpa [cliqueToMulticoloredClique, hkn] using hkpart
    simp only [decide_eq_true hkn, ↓reduceIte]
    rw [mem_MulticoloredClique_iff_exists_choice, mem_cliqueLanguage_iff]
    refine ⟨fun ⟨_, S, hlen, hmem, hadj⟩ ↦ ?_, fun hcl ↦ ⟨hkpart', ?_⟩⟩
    · simp only [buildColorParts, List.length_map, List.length_range] at hlen hmem
      have hS_info : ∀ i : Fin k,
          (S[i.val]'(hlen.symm ▸ i.isLt)).val % n < n ∧
          (S[i.val]'(hlen.symm ▸ i.isLt)).val / n = i.val := by
        intro i
        have hm := hmem i.val i.isLt
        simp only [List.getElem_map, List.getElem_range, List.mem_map, List.mem_range] at hm
        obtain ⟨a, ha, heq⟩ := hm
        have hmod : colorVertex n i.val a % n = a := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hdiv : colorVertex n i.val a / n = i.val := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt ha, Nat.zero_add]
        exact ⟨by rw [← heq, hmod]; exact ha, by rw [← heq, hdiv]⟩
      let f : Fin k → Fin n :=
        fun i ↦ ⟨(S[i.val]'(hlen.symm ▸ i.isLt)).val % n, (hS_info i).1⟩
      have hadj_f : ∀ i j : Fin k, i < j → G.Adj (f i) (f j) := by
        intro i j hij
        obtain ⟨-, _, _, hGadj⟩ :=
          hadj i.val j.val (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hij
        exact hGadj
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hadj_f i j hlt).ne hij
        · exact (hadj_f j i hgt).ne hij.symm
      refine ⟨Finset.univ.image f, ?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h ↦ huv (congrArg f h)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hadj_f i j hlt
        · exact (hadj_f j i hgt).symm
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · obtain ⟨T, hclique⟩ := hcl
      let Tlist := T.toList
      have hTlen : Tlist.length = k := by rw [Finset.length_toList, hclique.card_eq]
      have hTnodup : Tlist.Nodup := Finset.nodup_toList T
      have hlen_parts : (buildColorParts n k).length = k := by simp [buildColorParts]
      refine ⟨List.ofFn (fun i : Fin k ↦
        ⟨colorVertex n i.val (Tlist[i.val]'(hTlen.symm ▸ i.isLt)).val, by
          change i.val * n + (Tlist[i.val]'(hTlen.symm ▸ i.isLt)).val < k * n
          nlinarith [i.isLt, (Tlist[i.val]'(hTlen.symm ▸ i.isLt)).isLt]⟩),
        List.length_ofFn.trans hlen_parts.symm, ?_, ?_⟩
      · intro i hi
        have hi' : i < k := hlen_parts ▸ hi
        simp only [List.getElem_ofFn, buildColorParts, List.getElem_map, List.getElem_range,
          List.mem_map, List.mem_range]
        exact ⟨(Tlist[i]'(hTlen.symm ▸ hi')).val, (Tlist[i]'(hTlen.symm ▸ hi')).isLt, rfl⟩
      · intro i j hi hj hij
        rw [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        set vi := Tlist[i]'(hTlen.symm ▸ hi)
        set vj := Tlist[j]'(hTlen.symm ▸ hj)
        have hdiv_i : colorVertex n i vi.val / n = i := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt vi.isLt, Nat.zero_add]
        have hdiv_j : colorVertex n j vj.val / n = j := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt vj.isLt, Nat.zero_add]
        have hmod_i : colorVertex n i vi.val % n = vi.val := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt vi.isLt]
        have hmod_j : colorVertex n j vj.val % n = vj.val := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt vj.isLt]
        have hne_v : vi ≠ vj := fun heq ↦ by
          have := (List.nodup_iff_injective_getElem.1 hTnodup) (a₁ := ⟨i, hTlen.symm ▸ hi⟩)
            (a₂ := ⟨j, hTlen.symm ▸ hj⟩) heq
          have hval := congrArg Fin.val this; dsimp only at hval; omega
        have hadj_ij : G.Adj vi vj :=
          hclique.isClique (Finset.mem_toList.1 (List.getElem_mem _))
            (Finset.mem_toList.1 (List.getElem_mem _)) hne_v
        refine ⟨by change colorVertex n i vi.val / n ≠ colorVertex n j vj.val / n
                   rw [hdiv_i, hdiv_j]; omega,
          by change colorVertex n i vi.val % n < n; rw [hmod_i]; exact vi.isLt,
          by change colorVertex n j vj.val % n < n; rw [hmod_j]; exact vj.isLt, ?_⟩
        convert hadj_ij using 1 <;> [exact Fin.ext hmod_i; exact Fin.ext hmod_j]
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false noMulticoloredInstance_notMem fun hcl ↦ ?_
    obtain ⟨T, hclique⟩ := mem_cliqueLanguage_iff.mp hcl
    have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
    rw [hclique.card_eq] at hcard
    omega

/-- `cliqueToMulticoloredClique` bounds the parameter `parts.length` by `x.2 + 2`. -/
theorem cliqueToMulticoloredClique_parts_length_le (x : CliqueInstance) :
    (cliqueToMulticoloredClique x).parts.length ≤ x.2 + 2 := by
  unfold cliqueToMulticoloredClique
  by_cases hkn : x.2 ≤ x.1.1
  · simp only [decide_eq_true hkn, ↓reduceIte, buildColorParts, List.length_map, List.length_range]
    omega
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte, noMulticoloredInstance,
      List.length_cons, List.length_nil]
    omega

private theorem flatMap_finRange_eq_range_mc {α : Type*} (n : ℕ) (f : Fin n → List α)
    (g : ℕ → List α) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private theorem map_finRange_eq_range_mc {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-- `cliqueToMulticoloredClique` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToMulticoloredClique :
    ComputableInPolyTime encodeClique encMulticoloredCliqueInstance cliqueToMulticoloredClique := by
  have hG := computableInPolyTime_graph_clique
  have hk := computableInPolyTime_target_clique
  have hn := computableInPolyTime_numVertices_clique
  have hbits : ComputableInPolyTime encodeClique (id : List Bool → List Bool)
      (fun x : CliqueInstance ↦ SimpleGraph.encodeFinGraph x.1) :=
    hG.comp (computableInPolyTime_encode_raw SimpleGraph.encodeFinGraph)
  have hcond := polyTime_le hk hn
  have hkn := polyTime_mul hk hn
  have hgraph : ComputableInPolyTime encodeClique encFinGraph
      (fun x : CliqueInstance ↦ buildColorGraph x.1 x.2) := by
    let e1 := encodeProdList encodeClique unaryUnit
    let e2 := encodeProdList e1 unaryUnit
    have hx1 := computableInPolyTime_fst encodeClique unaryUnit
    have hu1 := computableInPolyTime_snd encodeClique unaryUnit
    have hp2 := computableInPolyTime_fst e1 unaryUnit
    have hv2 := computableInPolyTime_snd e1 unaryUnit
    have hx2 := hp2.comp hx1
    have hu2 := hp2.comp hu1
    have hn2 := hx2.comp hn
    have hbits2 := hx2.comp hbits
    have hdu := polyTime_div hu2 hn2
    have hdv := polyTime_div hv2 hn2
    have hmu := (hu2.prodMk hn2).comp computableInPolyTime_mod_unary
    have hmv := (hv2.prodMk hn2).comp computableInPolyTime_mod_unary
    have hedge : ComputableInPolyTime e2 encodeBool
        (fun q : (CliqueInstance × ℕ) × ℕ ↦
          !decide (q.1.2 / q.1.1.1.1 = q.2 / q.1.1.1.1) &&
            (SimpleGraph.encodeFinGraph q.1.1.1).getD
              ((q.1.2 % q.1.1.1.1) * q.1.1.1.1 + q.2 % q.1.1.1.1) false) :=
      (polyTime_eq hdu hdv).not.and
        (polyTime_list_getD hbits2 (polyTime_add (polyTime_mul hmu hn2) hmv))
    have hrow := (hx1.comp hkn).build_bool_list hedge
    refine computableInPolyTime_of_raw (hkn.build_flatMap_bool hrow) fun x ↦ ?_
    rcases x with ⟨⟨n, G⟩, k⟩
    simp only [encFinGraph, Function.Embedding.coeFn_mk]
    conv_lhs => rw [SimpleGraph.encodeFinGraph_def]
    dsimp only [buildColorGraph]
    refine (flatMap_finRange_eq_range_mc (k * n) _ _ fun u ↦ ?_).symm
    refine map_finRange_eq_range_mc (k * n) _ _ fun v ↦ ?_
    classical
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact absurd u.isLt (by simp)
      · exact hp
    have hu_mod : u.val % n < n := Nat.mod_lt u.val hn_pos
    have hv_mod : v.val % n < n := Nat.mod_lt v.val hn_pos
    have hbit := encodeFinGraph_getD_entry_mc ⟨n, G⟩ ⟨u.val % n, hu_mod⟩ ⟨v.val % n, hv_mod⟩
    rw [SimpleGraph.encodeFinGraph_def] at hbit
    dsimp only at hbit
    rw [hbit]
    apply Bool.eq_iff_iff.mpr
    simp [hu_mod, hv_mod]
  have hparts : ComputableInPolyTime encodeClique encColorParts
      (fun x : CliqueInstance ↦ buildColorParts x.1.1 x.2) := by
    let e1 := encodeProdList encodeClique unaryUnit
    have hx1 := computableInPolyTime_fst encodeClique unaryUnit
    have hi1 := computableInPolyTime_snd encodeClique unaryUnit
    have hrow : ComputableInPolyTime e1 encodeBinaryNatList
        (fun p : CliqueInstance × ℕ ↦ (List.range p.1.1.1).map (colorVertex p.1.1.1 p.2)) := by
      let e2 := encodeProdList e1 unaryUnit
      have hp2 := computableInPolyTime_fst e1 unaryUnit
      have ha2 := computableInPolyTime_snd e1 unaryUnit
      have hval := polyTime_add (polyTime_mul (hp2.comp hi1) ((hp2.comp hx1).comp hn)) ha2
      exact (computableInPolyTime_build_binNatList (hx1.comp hn)
        (hval.comp computableInPolyTime_unary_to_binNat_mc)).of_eq fun p ↦ by
        simp [colorVertex]
    exact (computableInPolyTime_build_colorParts hk hrow).of_eq fun _ ↦ rfl
  exact ComputableInPolyTime.ite hcond (computableInPolyTime_multicolored_mk hgraph hparts)
    (computableInPolyTime_const encodeClique encMulticoloredCliqueInstance noMulticoloredInstance)

/-- **`cliqueLanguage` is FPT-reducible to `MulticoloredClique`**, parameterized by the number of
color classes. -/
theorem fptReducible_Clique_MulticoloredClique :
    FPTReducible encodeClique encMulticoloredCliqueInstance Prod.snd (fun x ↦ x.parts.length)
      cliqueLanguage MulticoloredClique :=
  FPTReducible.of_polyTime computableInPolyTime_cliqueToMulticoloredClique
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
    cliqueToMulticoloredClique_parts_length_le
    fun x ↦ (cliqueToMulticoloredClique_mem_iff x).symm

/-- **`cliqueLanguage` is polynomial-time many-one reducible to `MulticoloredClique`**. -/
theorem polyTimeReducible_Clique_MulticoloredClique :
    PolyTimeManyOneReducible encodeClique encMulticoloredCliqueInstance
      cliqueLanguage MulticoloredClique :=
  polyTimeManyOneReducible_iff.mpr
    ⟨cliqueToMulticoloredClique, computableInPolyTime_cliqueToMulticoloredClique,
      fun x ↦ (cliqueToMulticoloredClique_mem_iff x).symm⟩

/-- **`MulticoloredClique` is `W[1]`-hard** for the parameter equal to the number of color classes
whenever `cliqueLanguage` is `W[1]`-hard (Fellows et al. 2009; Pietrzak 2003). -/
theorem MulticoloredClique_wHard
    (hclique : IsWHard 1 encodeClique Prod.snd cliqueLanguage) :
    IsWHard 1 encMulticoloredCliqueInstance (fun x ↦ x.parts.length) MulticoloredClique :=
  hclique.of_fptReducible fptReducible_Clique_MulticoloredClique

/-- **`MulticoloredClique` is `NP`-hard**. -/
theorem MulticoloredClique_npHard :
    IsNPHard encMulticoloredCliqueInstance MulticoloredClique :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_clique).trans
      polyTimeReducible_Clique_MulticoloredClique)

/-- **`MulticoloredClique` is `NP`-complete**. -/
theorem MulticoloredClique_npComplete :
    IsNPComplete encMulticoloredCliqueInstance MulticoloredClique :=
  isNPComplete_iff.mpr ⟨MulticoloredClique_mem_NP, MulticoloredClique_npHard⟩

-- Non-vacuity benchmark: a 3-partite graph on 4 vertices containing a multicolored triangle.
example :
    (⟨⟨4,
      { Adj := fun u v ↦ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
          (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)
        symm := ⟨fun _ _ h ↦ by omega⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }⟩,
      [[0, 1], [2], [3]]⟩ : MulticoloredCliqueInstance) ∈ MulticoloredClique := by
  rw [mem_MulticoloredClique_iff_exists_choice]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], rfl, ?_, ?_⟩
  · intro p hp v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hv;
       rcases hv with rfl | rfl <;> decide)
  · intro v
    have hv := v.isLt
    interval_cases h : v.val
    · exact ⟨[0, 1], by simp, by simp⟩
    · exact ⟨[0, 1], by simp, by simp⟩
    · exact ⟨[2], by simp, by simp⟩
    · exact ⟨[3], by simp, by simp⟩
  · intro i j hi hj hij v hvi hvj
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hvi hvj <;> omega
  · intro p hp u hu v hv hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp at hu hv <;> omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end Complexity

end PaperLib
