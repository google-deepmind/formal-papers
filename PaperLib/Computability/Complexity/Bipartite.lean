module

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Bipartite Graph Recognition and Deterministic Polynomial-Time Membership

Formalizes the canonical Bipartite Graph decision language
(`Computability.bipartiteFinGraphLanguage`) over `SimpleGraph.FinGraph` and
`SimpleGraph.encodeFinGraph`, constructs a total deterministic iterative 2-coloring algorithm
(`Computability.isBipartiteFinGraphDecider`) purely via finite-alphabet `ArrayMachine` combinators
(`iterate_unary`, `build_bool_list`, `exists_lt`, `forall_lt`), proves exact soundness and
completeness (`isBipartiteFinGraphDecider_eq_true_iff`) against `SimpleGraph.IsBipartite`, and
establishes deterministic and nondeterministic polynomial-time membership
(`Computability.bipartiteFinGraphLanguage_inP`, `Computability.bipartiteFinGraphLanguage_inNP`,
`Computability.isBipartite_independentSet_inP`) strictly under standard Lean axioms.

## Main declarations

- **Language & non-vacuity witnesses**: `Computability.bipartiteFinGraphLanguage`,
  `Computability.bipartiteFinGraphLanguage_def`,
  `Computability.mem_bipartiteFinGraphLanguage_iff`,
  `Computability.edgeWitnessFinGraph`, `Computability.oddCycleWitnessFinGraph`,
  `Computability.edgeWitnessFinGraph_mem_bipartiteFinGraphLanguage`,
  `Computability.oddCycleWitnessFinGraph_not_mem_bipartiteFinGraphLanguage`,
  `Computability.exists_mem_and_not_mem_bipartiteFinGraphLanguage`.
- **Deterministic 2-coloring decider & correctness**:
  `Computability.bipartiteColorStep`,
  `Computability.bipartiteColorStep_def`,
  `Computability.isBipartiteFinGraphDecider`,
  `Computability.isBipartiteFinGraphDecider_def`,
  `Computability.isBipartiteFinGraphDecider_eq_true_iff`.
- **Polynomial-time computability & $\mathrm{P}$ / $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_isBipartiteFinGraph`,
  `Computability.bipartiteFinGraphLanguage_inP`,
  `Computability.bipartiteFinGraphLanguage_inNP`,
  `Computability.computableInPolyTime_isBipartite_independentSet`,
  `Computability.isBipartite_independentSet_inP`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Bipartite Graph Decision Language and Non-Vacuity Witnesses -/

/-- The canonical Bipartite Graph decision language over `SimpleGraph.FinGraph`: finite simple
graphs `I = ⟨n, G⟩` admitting a proper 2-coloring (`G.IsBipartite`, i.e. `G.Colorable 2`). -/
def bipartiteFinGraphLanguage : Set SimpleGraph.FinGraph := {I | I.2.IsBipartite}

lemma bipartiteFinGraphLanguage_def :
    bipartiteFinGraphLanguage = {I : SimpleGraph.FinGraph | I.2.IsBipartite} := rfl

@[simp, grind =]
lemma mem_bipartiteFinGraphLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ bipartiteFinGraphLanguage ↔ I.2.IsBipartite := Iff.rfl

/-- Concrete positive bipartite graph witness with an edge: $K_2 = \langle 2, \top \rangle$. -/
def edgeWitnessFinGraph : SimpleGraph.FinGraph := ⟨2, ⊤⟩

/-- Concrete negative non-bipartite graph witness: the triangle $K_3 = \langle 3, \top \rangle$. -/
def oddCycleWitnessFinGraph : SimpleGraph.FinGraph := ⟨3, ⊤⟩

/-- `edgeWitnessFinGraph` belongs to `bipartiteFinGraphLanguage`. -/
theorem edgeWitnessFinGraph_mem_bipartiteFinGraphLanguage :
    edgeWitnessFinGraph ∈ bipartiteFinGraphLanguage :=
  ⟨SimpleGraph.selfColoring ⊤⟩

/-- `oddCycleWitnessFinGraph` does not belong to `bipartiteFinGraphLanguage`. -/
theorem oddCycleWitnessFinGraph_not_mem_bipartiteFinGraphLanguage :
    oddCycleWitnessFinGraph ∉ bipartiteFinGraphLanguage := by
  intro hc
  have h3 := hc.card_le_of_pairwise_adj (id : Fin 3 → Fin 3) fun _ _ hij ↦ hij
  simp at h3

/-- Non-vacuity: `bipartiteFinGraphLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_bipartiteFinGraphLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ bipartiteFinGraphLanguage ∧ I₂ ∉ bipartiteFinGraphLanguage :=
  ⟨edgeWitnessFinGraph, oddCycleWitnessFinGraph,
    edgeWitnessFinGraph_mem_bipartiteFinGraphLanguage,
    oddCycleWitnessFinGraph_not_mem_bipartiteFinGraphLanguage⟩

/-! ### Section 2: Local `ArrayMachine` Combinators and Encoding Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-! ### Section 3: Deterministic Iterative 2-Coloring Algorithm -/

private noncomputable def adjBit (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false

private lemma adjBit_eq_decide (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) :
    adjBit I u v = (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩)) :=
  encodeFinGraph_getD_entry I ⟨u, hu⟩ ⟨v, hv⟩

private lemma adjBit_eq_true_iff (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) : adjBit I u v = true ↔ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [adjBit_eq_decide I hu hv, decide_eq_true_eq]

private noncomputable def hasVisitedNbr (I : SimpleGraph.FinGraph) (st : List Bool) (v : ℕ) :
    Bool :=
  (List.range I.1).any fun u ↦ st.getD u false && adjBit I u v

private noncomputable def hasFrontier (I : SimpleGraph.FinGraph) (st : List Bool) : Bool :=
  (List.range I.1).any fun v ↦ !(st.getD v false) && hasVisitedNbr I st v

private def isMinUnvisited (n : ℕ) (st : List Bool) (v : ℕ) : Bool :=
  !(st.getD v false) && (List.range n).all fun w ↦ !(decide (w < v) && !(st.getD w false))

private noncomputable def minVisitedNbrNegColor (I : SimpleGraph.FinGraph) (st : List Bool)
    (v : ℕ) : Bool :=
  (List.range I.1).any fun u ↦
    st.getD u false && adjBit I u v &&
      (List.range I.1).all (fun w ↦ !(decide (w < u) && st.getD w false && adjBit I w v)) &&
      !(st.getD (I.1 + u) false)

private noncomputable def bipartiteColorStepBit (I : SimpleGraph.FinGraph) (st : List Bool)
    (idx : ℕ) : Bool :=
  if decide (idx < I.1) then
    st.getD idx false || hasVisitedNbr I st idx ||
      (!(hasFrontier I st) && isMinUnvisited I.1 st idx)
  else
    let v := idx - I.1
    if st.getD v false then st.getD (I.1 + v) false
    else if hasVisitedNbr I st v then minVisitedNbrNegColor I st v
    else false

/-- Single deterministic 2-coloring propagation step on `(I, k) × st`: updates the `2 * I.1`-bit
state array `st` (visited flags in `0 ..< I.1` and vertex colors in `I.1 ..< 2 * I.1`) by either
advancing the visited frontier with negated least-neighbor colors or promoting the least unvisited
component root when the frontier is empty. -/
noncomputable def bipartiteColorStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : List Bool :=
  let I := p.1.1
  let n := I.1
  let st := p.2
  (List.range (2 * n)).map fun idx ↦
    if decide (idx < n) then
      st.getD idx false ||
        ((List.range n).any fun u ↦
          st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + idx) false) ||
        (!((List.range n).any fun v ↦
            !(st.getD v false) &&
              (List.range n).any fun u ↦
                st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false) &&
          (!(st.getD idx false) &&
            (List.range n).all fun w ↦ !(decide (w < idx) && !(st.getD w false))))
    else
      let v := idx - n
      if st.getD v false then st.getD (n + v) false
      else if (List.range n).any fun u ↦
          st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false then
        (List.range n).any fun u ↦
          st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false &&
            (List.range n).all (fun w ↦
              !(decide (w < u) && st.getD w false &&
                (SimpleGraph.encodeFinGraph I).getD (w * n + v) false)) &&
            !(st.getD (n + u) false)
      else false

lemma bipartiteColorStep_def (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    bipartiteColorStep p =
      (let I := p.1.1
       let n := I.1
       let st := p.2
       (List.range (2 * n)).map fun idx ↦
         if decide (idx < n) then
           st.getD idx false ||
             ((List.range n).any fun u ↦
               st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + idx) false) ||
             (!((List.range n).any fun v ↦
                 !(st.getD v false) &&
                   (List.range n).any fun u ↦
                     st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false) &&
               (!(st.getD idx false) &&
                 (List.range n).all fun w ↦ !(decide (w < idx) && !(st.getD w false))))
         else
           let v := idx - n
           if st.getD v false then st.getD (n + v) false
           else if (List.range n).any fun u ↦
               st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false then
             (List.range n).any fun u ↦
               st.getD u false && (SimpleGraph.encodeFinGraph I).getD (u * n + v) false &&
                 (List.range n).all (fun w ↦
                   !(decide (w < u) && st.getD w false &&
                     (SimpleGraph.encodeFinGraph I).getD (w * n + v) false)) &&
                 !(st.getD (n + u) false)
           else false) := rfl

private lemma bipartiteColorStep_eq_map (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    bipartiteColorStep p =
      (List.range (2 * p.1.1.1)).map fun idx ↦ bipartiteColorStepBit p.1.1 p.2 idx := rfl

private noncomputable def bipartiteColorRun (I : SimpleGraph.FinGraph) (k : ℕ) : List Bool :=
  iterUnary bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) I k

/-- Total deterministic 2-coloring decision procedure for `SimpleGraph.FinGraph`: runs `I.1`
rounds of `bipartiteColorStep` from `List.replicate (2 * I.1) false` and verifies that no edge is
monochromatic. -/
noncomputable def isBipartiteFinGraphDecider (I : SimpleGraph.FinGraph) : Bool :=
  let stFinal := iterUnary bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) I I.1
  (List.range I.1).all fun u ↦
    (List.range I.1).all fun v ↦
      !((SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false &&
        (stFinal.getD (I.1 + u) false == stFinal.getD (I.1 + v) false))

lemma isBipartiteFinGraphDecider_def (I : SimpleGraph.FinGraph) :
    isBipartiteFinGraphDecider I =
      (let stFinal := iterUnary bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) I I.1
       (List.range I.1).all fun u ↦
         (List.range I.1).all fun v ↦
           !((SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false &&
             (stFinal.getD (I.1 + u) false == stFinal.getD (I.1 + v) false))) := rfl

/-! ### Section 4: Correctness of `isBipartiteFinGraphDecider` -/

private lemma length_bipartiteColorRun (I : SimpleGraph.FinGraph) (k : ℕ) :
    (bipartiteColorRun I k).length = 2 * I.1 := by
  cases k with
  | zero => simp [bipartiteColorRun]
  | succ k => simp [bipartiteColorRun, bipartiteColorStep_eq_map]

private lemma getD_bipartiteColorStep_vis (I : SimpleGraph.FinGraph) (r : ℕ) (st : List Bool)
    {v : ℕ} (hv : v < I.1) :
    (bipartiteColorStep ((I, r), st)).getD v false =
      (st.getD v false || hasVisitedNbr I st v ||
        (!(hasFrontier I st) && isMinUnvisited I.1 st v)) := by
  have hv2 : v < (bipartiteColorStep ((I, r), st)).length := by
    rw [bipartiteColorStep_eq_map, List.length_map, List.length_range]
    dsimp only; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv2, Option.getD_some]
  simp only [bipartiteColorStep_eq_map, List.getElem_map, List.getElem_range]
  simp [bipartiteColorStepBit, hv]

private lemma getD_bipartiteColorStep_col (I : SimpleGraph.FinGraph) (r : ℕ) (st : List Bool)
    {v : ℕ} (hv : v < I.1) :
    (bipartiteColorStep ((I, r), st)).getD (I.1 + v) false =
      (if st.getD v false then st.getD (I.1 + v) false
       else if hasVisitedNbr I st v then minVisitedNbrNegColor I st v
       else false) := by
  have hv2 : I.1 + v < (bipartiteColorStep ((I, r), st)).length := by
    rw [bipartiteColorStep_eq_map, List.length_map, List.length_range]
    dsimp only; omega
  have hnot : ¬ (I.1 + v < I.1) := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv2, Option.getD_some]
  simp only [bipartiteColorStep_eq_map, List.getElem_map, List.getElem_range]
  simp [bipartiteColorStepBit, hnot]

private lemma hasVisitedNbr_eq_true_iff (I : SimpleGraph.FinGraph) (st : List Bool) {v : ℕ}
    (hv : v < I.1) :
    hasVisitedNbr I st v = true ↔
      ∃ u : Fin I.1, st.getD u.val false = true ∧ I.2.Adj u ⟨v, hv⟩ := by
  simp only [hasVisitedNbr, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨fun ⟨u, hu, hst, hadj⟩ ↦ ⟨⟨u, hu⟩, hst, (adjBit_eq_true_iff I hu hv).mp hadj⟩,
    fun ⟨u, hst, hadj⟩ ↦ ⟨u.val, u.isLt, hst, (adjBit_eq_true_iff I u.isLt hv).mpr hadj⟩⟩

private lemma exists_min_pred {n : ℕ} {P : Fin n → Prop} (h : ∃ u : Fin n, P u) :
    ∃ u : Fin n, P u ∧ ∀ w : Fin n, w.val < u.val → ¬ P w := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  have hne : S.Nonempty := by
    rcases h with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  refine ⟨S.min' hne, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun w hw hPw ↦ ?_⟩
  have hle : S.min' hne ≤ w := Finset.min'_le S w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hPw⟩)
  exact Nat.not_lt.mpr hle hw

private lemma exists_new_visited_of_unvisited (I : SimpleGraph.FinGraph) (r : ℕ) (st : List Bool)
    (hunv : ∃ x : Fin I.1, st.getD x.val false = false) :
    ∃ v : Fin I.1, st.getD v.val false = false ∧
      (bipartiteColorStep ((I, r), st)).getD v.val false = true := by
  by_cases hfr : hasFrontier I st = true
  · simp only [hasFrontier, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true'] at hfr
    rcases hfr with ⟨v, hv, hst, hnbr⟩
    refine ⟨⟨v, hv⟩, hst, ?_⟩
    rw [getD_bipartiteColorStep_vis I r st hv, hnbr]
    simp
  · have hfrF : hasFrontier I st = false := Bool.eq_false_iff.mpr hfr
    obtain ⟨v, hvF, hvMin⟩ := exists_min_pred hunv
    refine ⟨v, hvF, ?_⟩
    rw [getD_bipartiteColorStep_vis I r st v.isLt, hfrF]
    have hminB : isMinUnvisited I.1 st v.val = true := by
      simp only [isMinUnvisited, hvF, Bool.not_false, Bool.true_and, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      intro w hw
      by_cases hlt : w < v.val
      · right
        have hnotF := hvMin ⟨w, hw⟩ hlt
        cases hgw : st.getD w false
        · exact (hnotF hgw).elim
        · simp
      · left; exact hlt
    simp [hminB]

private lemma card_visited_ge_min (I : SimpleGraph.FinGraph) :
    ∀ k : ℕ, min k I.1 ≤
      ((Finset.univ : Finset (Fin I.1)).filter
        (fun u ↦ (bipartiteColorRun I k).getD u.val false = true)).card
  | 0 => by simp
  | k + 1 => by
    let st := bipartiteColorRun I k
    let st' := bipartiteColorRun I (k + 1)
    have hstep : st' = bipartiteColorStep ((I, k), st) :=
      iterUnary_succ bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) I k
    let S : Finset (Fin I.1) :=
      (Finset.univ : Finset (Fin I.1)).filter (fun u ↦ st.getD u.val false = true)
    let S' : Finset (Fin I.1) :=
      (Finset.univ : Finset (Fin I.1)).filter (fun u ↦ st'.getD u.val false = true)
    change min (k + 1) I.1 ≤ S'.card
    have hsub : S ⊆ S' := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ u, ?_⟩
      rw [hstep, getD_bipartiteColorStep_vis I k st u.isLt, hu.2]
      simp
    by_cases hall : ∀ u : Fin I.1, st.getD u.val false = true
    · have hS_univ : S = Finset.univ := by
        ext u
        exact ⟨fun _ ↦ Finset.mem_univ u,
          fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall u⟩⟩
      have hcardS : S.card = I.1 := by rw [hS_univ, Finset.card_univ, Fintype.card_fin]
      have hleS' : I.1 ≤ S'.card := by
        have hle := Finset.card_le_card hsub
        omega
      exact (Nat.min_le_right (k + 1) I.1).trans hleS'
    · push Not at hall
      rcases hall with ⟨x, hx⟩
      have hxF : st.getD x.val false = false := Bool.eq_false_iff.mpr hx
      obtain ⟨v, hvF, hvT⟩ := exists_new_visited_of_unvisited I k st ⟨x, hxF⟩
      have hv_not_S : v ∉ S := fun hm ↦
        Bool.noConfusion (hvF.symm.trans (Finset.mem_filter.mp hm).2)
      have hv_in_S' : v ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hstep.symm ▸ hvT⟩
      have hssub : S ⊂ S' := (Finset.ssubset_iff_of_subset hsub).mpr ⟨v, hv_in_S', hv_not_S⟩
      have hlt_card : S.card < S'.card := Finset.card_lt_card hssub
      have ih : min k I.1 ≤ S.card := card_visited_ge_min I k
      have hS'_le : S'.card ≤ I.1 :=
        (Finset.card_le_univ S').trans_eq (Fintype.card_fin I.1)
      omega

private lemma all_visited_at_end (I : SimpleGraph.FinGraph) (u : Fin I.1) :
    (bipartiteColorRun I I.1).getD u.val false = true := by
  have hge := card_visited_ge_min I I.1
  rw [Nat.min_self] at hge
  let S : Finset (Fin I.1) := (Finset.univ : Finset (Fin I.1)).filter
    (fun x : Fin I.1 ↦ (bipartiteColorRun I I.1).getD x.val false = true)
  change I.1 ≤ S.card at hge
  have hle : S.card ≤ Fintype.card (Fin I.1) := Finset.card_le_univ S
  have hcard : S.card = Fintype.card (Fin I.1) := by
    rw [Fintype.card_fin] at hle ⊢; omega
  have heq : S = Finset.univ := Finset.eq_univ_of_card S hcard
  have hmem : u ∈ S := heq ▸ Finset.mem_univ u
  exact (Finset.mem_filter.mp hmem).2

private lemma minVisitedNbrNegColor_spec (I : SimpleGraph.FinGraph) (st : List Bool)
    {v : ℕ} (hv : v < I.1) (hnbr : hasVisitedNbr I st v = true) :
    ∃ u : Fin I.1, st.getD u.val false = true ∧ I.2.Adj u ⟨v, hv⟩ ∧
      minVisitedNbrNegColor I st v = !(st.getD (I.1 + u.val) false) := by
  have hex := (hasVisitedNbr_eq_true_iff I st hv).mp hnbr
  obtain ⟨u₀, ⟨hu₀_vis, hu₀_adj⟩, hu₀_min⟩ := exists_min_pred hex
  refine ⟨u₀, hu₀_vis, hu₀_adj, ?_⟩
  have hadj_bit : adjBit I u₀.val v = true := (adjBit_eq_true_iff I u₀.isLt hv).mpr hu₀_adj
  have hall_min :
      (List.range I.1).all (fun w ↦ !(decide (w < u₀.val) && st.getD w false && adjBit I w v)) =
        true := by
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    intro w hw
    by_cases hlt : w < u₀.val
    · by_cases hvisw : st.getD w false = true
      · right
        exact Bool.eq_false_iff.mpr fun hadjw ↦
          hu₀_min ⟨w, hw⟩ hlt ⟨hvisw, (adjBit_eq_true_iff I hw hv).mp hadjw⟩
      · left; right; exact Bool.eq_false_iff.mpr hvisw
    · left; left; exact hlt
  apply Bool.eq_iff_iff.mpr
  simp only [minVisitedNbrNegColor, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, ⟨⟨hu_vis, hu_adj⟩, hu_all⟩, hu_col⟩
    have hnot_lt1 : ¬ (u < u₀.val) :=
      fun hlt ↦ hu₀_min ⟨u, hu⟩ hlt ⟨hu_vis, (adjBit_eq_true_iff I hu hv).mp hu_adj⟩
    have hnot_lt2 : ¬ (u₀.val < u) := by
      intro hlt
      simp only [List.all_eq_true, List.mem_range] at hu_all
      have hspec := hu_all u₀.val u₀.isLt
      rw [decide_eq_true hlt, hu₀_vis, hadj_bit] at hspec
      exact Bool.noConfusion hspec
    have heq : u = u₀.val := by omega
    rwa [← heq]
  · intro hcol
    exact ⟨u₀.val, u₀.isLt, ⟨⟨hu₀_vis, hadj_bit⟩, hall_min⟩, hcol⟩

private lemma not_reachable_visited_of_no_frontier (I : SimpleGraph.FinGraph) (st : List Bool)
    (hno : hasFrontier I st = false) {a b : Fin I.1}
    (ha : st.getD a.val false = false) (hb : st.getD b.val false = true) :
    ¬ I.2.Reachable a b := by
  rintro ⟨p⟩
  induction p with
  | nil => exact Bool.noConfusion (ha.symm.trans hb)
  | @cons x y z hxy pyz ih =>
    by_cases hy : st.getD y.val false = true
    · have hnbr : hasVisitedNbr I st x.val = true :=
        (hasVisitedNbr_eq_true_iff I st x.isLt).mpr ⟨y, hy, hxy.symm⟩
      have hfr : hasFrontier I st = true := by
        simp only [hasFrontier, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true']
        exact ⟨x.val, x.isLt, ha, hnbr⟩
      exact Bool.noConfusion (hno.symm.trans hfr)
    · exact ih (Bool.eq_false_iff.mpr hy) hb

private lemma bool_coloring_of_colorable_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsBipartite) :
    ∃ bc : Fin n → Bool, ∀ {u v : Fin n}, G.Adj u v → bc u = !(bc v) := by
  obtain ⟨c⟩ := hG
  refine ⟨fun u ↦ decide ((c u).val = 1), fun {u v} hadj ↦ ?_⟩
  have hne : (c u).val ≠ (c v).val := fun heq ↦ c.valid hadj (Fin.ext heq)
  have hu2 : (c u).val < 2 := (c u).isLt
  have hv2 : (c v).val < 2 := (c v).isLt
  rcases hcu : (c u).val with _ | _ | m
  · rcases hcv : (c v).val with _ | _ | m'
    · exact (hne (by omega)).elim
    · simp [hcu, hcv]
    · omega
  · rcases hcv : (c v).val with _ | _ | m'
    · simp [hcu, hcv]
    · exact (hne (by omega)).elim
    · omega
  · omega

private lemma parity_trans_bool {cu cv cpu cpv bcu bcv bcpu bcpv : Bool}
    (hu : cu = cpu ↔ bcu = bcpu)
    (hv : cv = cpv ↔ bcv = bcpv)
    (hp : cpu = cpv ↔ bcpu = bcpv) :
    cu = cv ↔ bcu = bcv := by
  cases cu <;> cases cv <;> cases cpu <;> cases cpv <;>
    cases bcu <;> cases bcv <;> cases bcpu <;> cases bcpv <;> simp_all

private lemma reachable_parity_invariant (I : SimpleGraph.FinGraph)
    {bc : Fin I.1 → Bool} (hbc : ∀ {u v : Fin I.1}, I.2.Adj u v → bc u = !(bc v)) :
    ∀ (k : ℕ) (u v : Fin I.1),
      (bipartiteColorRun I k).getD u.val false = true →
      (bipartiteColorRun I k).getD v.val false = true →
      I.2.Reachable u v →
      ((bipartiteColorRun I k).getD (I.1 + u.val) false =
        (bipartiteColorRun I k).getD (I.1 + v.val) false ↔ bc u = bc v) := by
  intro k
  induction k with
  | zero =>
    intro u v hu _ _
    have hu2 : u.val < 2 * I.1 := by omega
    have hf : (bipartiteColorRun I 0).getD u.val false = false := by
      rw [bipartiteColorRun, iterUnary_zero, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ (h hu2).elim]; rfl
    exact False.elim (Bool.noConfusion (hf.symm.trans hu))
  | succ k ih =>
    intro u v hu' hv' hreach
    let st := bipartiteColorRun I k
    let st' := bipartiteColorRun I (k + 1)
    have hstep : st' = bipartiteColorStep ((I, k), st) :=
      iterUnary_succ bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) I k
    change st'.getD u.val false = true at hu'
    change st'.getD v.val false = true at hv'
    change st'.getD (I.1 + u.val) false = st'.getD (I.1 + v.val) false ↔ bc u = bc v
    by_cases hfr : hasFrontier I st = true
    · have hex_parent : ∀ x : Fin I.1, st'.getD x.val false = true →
          ∃ px : Fin I.1, st.getD px.val false = true ∧ I.2.Reachable px x ∧
            (st'.getD (I.1 + x.val) false = st.getD (I.1 + px.val) false ↔ bc x = bc px) := by
        intro x hx'
        by_cases hx : st.getD x.val false = true
        · refine ⟨x, hx, SimpleGraph.Reachable.refl x, ?_⟩
          rw [hstep, getD_bipartiteColorStep_col I k st x.isLt, hx]
          simp
        · have hxF : st.getD x.val false = false := Bool.eq_false_iff.mpr hx
          have hnbr : hasVisitedNbr I st x.val = true := by
            rw [hstep, getD_bipartiteColorStep_vis I k st x.isLt, hxF, hfr] at hx'
            simpa using hx'
          obtain ⟨px, hpx_vis, hpx_adj, hpx_col⟩ := minVisitedNbrNegColor_spec I st x.isLt hnbr
          refine ⟨px, hpx_vis, hpx_adj.reachable, ?_⟩
          rw [hstep, getD_bipartiteColorStep_col I k st x.isLt, hxF, hnbr]
          simp only [Bool.false_eq_true, ↓reduceIte, hpx_col, hbc hpx_adj.symm]
          cases st.getD (I.1 + px.val) false <;> cases bc px <;> simp
      obtain ⟨pu, hpu_vis, hpu_r, hpu_eq⟩ := hex_parent u hu'
      obtain ⟨pv, hpv_vis, hpv_r, hpv_eq⟩ := hex_parent v hv'
      have hp_reach : I.2.Reachable pu pv := hpu_r.trans (hreach.trans hpv_r.symm)
      have hpar := ih pu pv hpu_vis hpv_vis hp_reach
      exact parity_trans_bool hpu_eq hpv_eq hpar
    · have hfrF : hasFrontier I st = false := Bool.eq_false_iff.mpr hfr
      by_cases hu : st.getD u.val false = true
      · by_cases hv : st.getD v.val false = true
        · have hpar := ih u v hu hv hreach
          rw [hstep, getD_bipartiteColorStep_col I k st u.isLt,
            getD_bipartiteColorStep_col I k st v.isLt, hu, hv]
          simpa using hpar
        · have hvF : st.getD v.val false = false := Bool.eq_false_iff.mpr hv
          exact (not_reachable_visited_of_no_frontier I st hfrF hvF hu hreach.symm).elim
      · have huF : st.getD u.val false = false := Bool.eq_false_iff.mpr hu
        by_cases hv : st.getD v.val false = true
        · exact (not_reachable_visited_of_no_frontier I st hfrF huF hv hreach).elim
        · have hvF : st.getD v.val false = false := Bool.eq_false_iff.mpr hv
          have hmin_of_new : ∀ x : Fin I.1, st.getD x.val false = false →
              st'.getD x.val false = true → isMinUnvisited I.1 st x.val = true := by
            intro x hxF hx'
            have hno_nbr : hasVisitedNbr I st x.val = false := by
              cases hnb : hasVisitedNbr I st x.val
              · rfl
              · have hfr_true : hasFrontier I st = true := by
                  simp only [hasFrontier, List.any_eq_true, List.mem_range, Bool.and_eq_true,
                    Bool.not_eq_true']
                  exact ⟨x.val, x.isLt, hxF, hnb⟩
                exact False.elim (Bool.noConfusion (hfrF.symm.trans hfr_true))
            rw [hstep, getD_bipartiteColorStep_vis I k st x.isLt, hxF, hno_nbr, hfrF] at hx'
            simpa using hx'
          have hmu := hmin_of_new u huF hu'
          have hmv := hmin_of_new v hvF hv'
          simp only [isMinUnvisited, Bool.and_eq_true, List.all_eq_true, List.mem_range,
            Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hmu hmv
          have hnot_uv : ¬ (u.val < v.val) := by
            intro hlt
            rcases hmv.2 u.val u.isLt with h1 | h2
            · exact h1 hlt
            · rw [huF] at h2; exact Bool.noConfusion h2
          have hnot_vu : ¬ (v.val < u.val) := by
            intro hlt
            rcases hmu.2 v.val v.isLt with h1 | h2
            · exact h1 hlt
            · rw [hvF] at h2; exact Bool.noConfusion h2
          have huv : u = v := Fin.ext (by omega)
          subst huv
          simp

/-- Exact correctness of `isBipartiteFinGraphDecider`: it returns `true` on `I` if and only if
`I.2` is bipartite (`I.2.Colorable 2`). -/
theorem isBipartiteFinGraphDecider_eq_true_iff (I : SimpleGraph.FinGraph) :
    isBipartiteFinGraphDecider I = true ↔ I.2.IsBipartite := by
  let stFinal := bipartiteColorRun I I.1
  have hdec : isBipartiteFinGraphDecider I =
      ((List.range I.1).all fun u ↦
        (List.range I.1).all fun v ↦
          !(adjBit I u v && (stFinal.getD (I.1 + u) false == stFinal.getD (I.1 + v) false))) := by
    rfl
  rw [hdec]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  constructor
  · intro hvalid
    refine ⟨SimpleGraph.Coloring.mk
      (fun u : Fin I.1 ↦ if stFinal.getD (I.1 + u.val) false then (1 : Fin 2) else 0) ?_⟩
    intro u v hadj heq
    have hadj_bit : adjBit I u.val v.val = true := (adjBit_eq_true_iff I u.isLt v.isLt).mpr hadj
    rcases hvalid u.val u.isLt v.val v.isLt with hno | hdiff
    · exact Bool.noConfusion (hno.symm.trans hadj_bit)
    · apply hdiff
      cases hcu : stFinal.getD (I.1 + u.val) false <;>
        cases hcv : stFinal.getD (I.1 + v.val) false
      · rfl
      · rw [hcu, hcv] at heq; exact absurd (congrArg Fin.val heq) (by decide)
      · rw [hcu, hcv] at heq; exact absurd (congrArg Fin.val heq) (by decide)
      · rfl
  · intro hbip u hu v hv
    by_cases hadj_bit : adjBit I u v = true
    · right
      have hadj : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := (adjBit_eq_true_iff I hu hv).mp hadj_bit
      obtain ⟨bc, hbc⟩ := bool_coloring_of_colorable_two hbip
      have hvis_u := all_visited_at_end I ⟨u, hu⟩
      have hvis_v := all_visited_at_end I ⟨v, hv⟩
      have hinv := reachable_parity_invariant I hbc I.1 ⟨u, hu⟩ ⟨v, hv⟩ hvis_u hvis_v
        hadj.reachable
      intro hcol_eq
      have hbc_eq : bc ⟨u, hu⟩ = bc ⟨v, hv⟩ := hinv.mp hcol_eq
      have hbc_neg : bc ⟨u, hu⟩ = !(bc ⟨v, hv⟩) := hbc hadj
      rw [hbc_neg] at hbc_eq
      cases bc ⟨v, hv⟩ <;> simp at hbc_eq
    · left; exact Bool.eq_false_iff.mpr hadj_bit

/-! ### Section 5: Polynomial-Time Computability and $\mathrm{P}$ / $\mathrm{NP}$ Membership -/

private lemma computableInPolyTime_hasVisitedNbr {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fst : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hasVisitedNbr (fI x) (fst x) (fv x)) := by
  let enc := encodeProdList ea unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := hI.comp computableInPolyTime_numVertices_finGraph
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : α × ℕ ↦ SimpleGraph.encodeFinGraph (fI q.1)) := (pfst.comp hI).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ (fI q.1).1) := pfst.comp hn0
  have hst' : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : α × ℕ ↦ fst q.1) := pfst.comp hst
  have hv' : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ fv q.1) := pfst.comp hv
  have hu : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ q.2) := psnd
  have hadj := pgetD hbits (padd (pmul hu hn) hv')
  exact hn0.exists_lt ((pgetD hst' hu).and hadj)

private lemma computableInPolyTime_hasFrontier {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fst : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hasFrontier (fI x) (fst x)) := by
  let enc := encodeProdList ea unaryUnit
  have hn0 := hI.comp computableInPolyTime_numVertices_finGraph
  have hI' : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q : α × ℕ ↦ fI q.1) :=
    pfst.comp hI
  have hst' : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q : α × ℕ ↦ fst q.1) :=
    pfst.comp hst
  have hv : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ q.2) := psnd
  have hnbr := computableInPolyTime_hasVisitedNbr hI' hst' hv
  exact hn0.exists_lt ((pgetD hst' hv).not.and hnbr)

private lemma computableInPolyTime_isMinUnvisited {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} {fst : α → List Bool} {fv : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isMinUnvisited (fn x) (fst x) (fv x)) := by
  let enc := encodeProdList ea unaryUnit
  have hst' : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q : α × ℕ ↦ fst q.1) :=
    pfst.comp hst
  have hv' : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ fv q.1) := pfst.comp hv
  have hw : ComputableInPolyTime enc unaryUnit (fun q : α × ℕ ↦ q.2) := psnd
  have hall := hn.forall_lt ((plt hw hv').and (pgetD hst' hw).not).not
  exact (pgetD hst hv).not.and hall

private lemma computableInPolyTime_minVisitedNbrNegColor {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fI : α → SimpleGraph.FinGraph} {fst : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ minVisitedNbrNegColor (fI x) (fst x) (fv x)) := by
  let encU := encodeProdList ea unaryUnit
  let encUW := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := hI.comp computableInPolyTime_numVertices_finGraph
  have hbitsU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun q : α × ℕ ↦ SimpleGraph.encodeFinGraph (fI q.1)) := (pfst.comp hI).comp hbits0
  have hnU : ComputableInPolyTime encU unaryUnit (fun q : α × ℕ ↦ (fI q.1).1) := pfst.comp hn0
  have hstU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun q : α × ℕ ↦ fst q.1) := pfst.comp hst
  have hvU : ComputableInPolyTime encU unaryUnit (fun q : α × ℕ ↦ fv q.1) := pfst.comp hv
  have huU : ComputableInPolyTime encU unaryUnit (fun q : α × ℕ ↦ q.2) := psnd
  have hbitsW : ComputableInPolyTime encUW (id : List Bool → List Bool)
      (fun r : (α × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph (fI r.1.1)) := pfst.comp hbitsU
  have hnW : ComputableInPolyTime encUW unaryUnit (fun r : (α × ℕ) × ℕ ↦ (fI r.1.1).1) :=
    pfst.comp hnU
  have hstW : ComputableInPolyTime encUW (id : List Bool → List Bool)
      (fun r : (α × ℕ) × ℕ ↦ fst r.1.1) := pfst.comp hstU
  have hvW : ComputableInPolyTime encUW unaryUnit (fun r : (α × ℕ) × ℕ ↦ fv r.1.1) :=
    pfst.comp hvU
  have huW : ComputableInPolyTime encUW unaryUnit (fun r : (α × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp huU
  have hwW : ComputableInPolyTime encUW unaryUnit (fun r : (α × ℕ) × ℕ ↦ r.2) := psnd
  have hadjUV := pgetD hbitsU (padd (pmul huU hnU) hvU)
  have hadjWV := pgetD hbitsW (padd (pmul hwW hnW) hvW)
  have hminW := hnU.forall_lt (((plt hwW huW).and (pgetD hstW hwW)).and hadjWV).not
  have hnegColU := (pgetD hstU (padd hnU huU)).not
  exact hn0.exists_lt ((((pgetD hstU huU).and hadjUV).and hminW).and hnegColU)

private lemma computableInPolyTime_bipartiteColorStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bipartiteColorStep := by
  let enc0 := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (id : List Bool → List Bool)
  let enc := encodeProdList enc0 unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : (SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.1.1) := pfst.comp pfst
  have hn0 := hI0.comp computableInPolyTime_numVertices_finGraph
  have hbound := pmul (pconst (ea := enc0) 2) hn0
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hI0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1) := pfst.comp hn0
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hidx : ComputableInPolyTime enc unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × List Bool) × ℕ ↦ q.2) := psnd
  have hbranchVis := ((pgetD hst hidx).or (computableInPolyTime_hasVisitedNbr hI hst hidx)).or
    ((computableInPolyTime_hasFrontier hI hst).not.and
      (computableInPolyTime_isMinUnvisited hn hst hidx))
  have hv := psub hidx hn
  have hbranchCol := ComputableInPolyTime.ite (pgetD hst hv)
    (pgetD hst (padd hn hv))
    (ComputableInPolyTime.ite (computableInPolyTime_hasVisitedNbr hI hst hv)
      (computableInPolyTime_minVisitedNbrNegColor hI hst hv)
      (pconst (ea := enc) false))
  have hbit := ComputableInPolyTime.ite (plt hidx hn) hbranchVis hbranchCol
  exact (hbound.build_bool_list hbit).of_eq fun p ↦ (bipartiteColorStep_eq_map p).symm

/-- The deterministic 2-coloring decider `isBipartiteFinGraphDecider` is computable in polynomial
time from `SimpleGraph.encodeFinGraph` to `encodeBool`. -/
theorem computableInPolyTime_isBipartiteFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool isBipartiteFinGraphDecider := by
  have hn0 := computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun G : SimpleGraph.FinGraph ↦ List.replicate (2 * G.1) false) :=
    ((pmul (pconst (ea := SimpleGraph.encodeFinGraph) 2) hn0).prodMk
      (pconst (ea := SimpleGraph.encodeFinGraph) false)).comp computableInPolyTime_list_replicate
  have hstFinal := hn0.iterate_unary hinit computableInPolyTime_bipartiteColorStep
    (Polynomial.C 2 * Polynomial.X) fun I j _ ↦ by
      change (bipartiteColorRun I j).length ≤ _
      rw [length_bipartiteColorRun, SimpleGraph.length_encodeFinGraph]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hsq : I.1 ≤ I.1 * I.1 := Nat.le_mul_self I.1
      omega
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbitsV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    (pfst.comp pfst).comp hbits0
  have hnV : ComputableInPolyTime encUV unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) := (pfst.comp pfst).comp hn0
  have hstV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        iterUnary bipartiteColorStep (fun G ↦ List.replicate (2 * G.1) false) q.1.1 q.1.1.1) :=
    (pfst.comp pfst).comp hstFinal
  have huV : ComputableInPolyTime encUV unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encUV unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := psnd
  have hadjUV := pgetD hbitsV (padd (pmul huV hnV) hvV)
  have hcolEq := (pgetD hstV (padd hnV huV)).beq_bool (pgetD hstV (padd hnV hvV))
  have hinner := (pfst.comp hn0).forall_lt (hadjUV.and hcolEq).not
  exact hn0.forall_lt hinner

/-- Bipartite graph recognition (`bipartiteFinGraphLanguage`) belongs to deterministic polynomial
time `InP SimpleGraph.encodeFinGraph`. -/
theorem bipartiteFinGraphLanguage_inP :
    InP SimpleGraph.encodeFinGraph bipartiteFinGraphLanguage :=
  inP_iff.mpr ⟨isBipartiteFinGraphDecider, fun I ↦ (isBipartiteFinGraphDecider_eq_true_iff I).symm,
    computableInPolyTime_isBipartiteFinGraph⟩

/-- Bipartite graph recognition (`bipartiteFinGraphLanguage`) belongs to `InNP` under
`SimpleGraph.encodeFinGraph`. -/
theorem bipartiteFinGraphLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph bipartiteFinGraphLanguage :=
  bipartiteFinGraphLanguage_inP.inNP

/-- Deciding whether the underlying graph `I.1` of `I : IndependentSetInstance` is bipartite is
computable in deterministic polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_isBipartite_independentSet :
    ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : IndependentSetInstance ↦ isBipartiteFinGraphDecider I.1) :=
  computableInPolyTime_graph_independentSet.comp computableInPolyTime_isBipartiteFinGraph

/-- The set of `IndependentSetInstance`s whose underlying graph is bipartite belongs to
`InP encodeIndependentSet`. -/
theorem isBipartite_independentSet_inP :
    InP encodeIndependentSet {I : IndependentSetInstance | I.1.2.IsBipartite} :=
  inP_iff.mpr ⟨fun I ↦ isBipartiteFinGraphDecider I.1,
    fun I ↦ (isBipartiteFinGraphDecider_eq_true_iff I.1).symm,
    computableInPolyTime_isBipartite_independentSet⟩

end Computability
