module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Maximum Cut, Three-Edge-Path Gadgets, and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical Maximum Cut decision problem (`Computability.MaxCutInstance`,
`Computability.maxCutLanguage`) over `SimpleGraph.FinGraph` with row-major graph-plus-unary
threshold encoding (`Computability.encodeMaxCut`), relates membership to
`SimpleGraph.maxCutSize` and `SimpleGraph.cutEdgeCount`, proves $\mathrm{NP}$-membership
(`Computability.maxCutLanguage_inNP`) via bounded `ArrayMachine` combinators, constructs the
loopless, simple-graph Garey–Johnson–Stockmeyer reduction (`Computability.threeSATToMaxCut`) from
`Computability.threeSATLanguage` using five-vertex clique clause gadgets and three-edge-path
replacements, and establishes unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and
the $\mathrm{P} = \mathrm{NP}$ collapse criterion under standard Lean axioms.

## Main declarations

- **Carrier, encoding, & witnesses**: `Computability.MaxCutInstance`,
  `Computability.encodeMaxCut`, `Computability.encodeMaxCut_def`,
  `Computability.encodeMaxCut_apply`, `Computability.length_encodeMaxCut`,
  `Computability.encodeMaxCut_injective`, `Computability.maxCutLanguage`,
  `Computability.maxCutLanguage_def`, `Computability.mem_maxCutLanguage_iff`,
  `Computability.mem_maxCutLanguage_iff_exists_cutEdgeCount_ge`,
  `Computability.zero_mem_maxCutLanguage`, `Computability.yesWitnessMaxCut`,
  `Computability.noWitnessMaxCut`, `Computability.yesWitnessMaxCut_mem`,
  `Computability.noWitnessMaxCut_not_mem`,
  `Computability.exists_mem_and_not_mem_maxCutLanguage`.
- **Token extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_graph_maxCut`,
  `Computability.computableInPolyTime_target_maxCut`,
  `Computability.computableInPolyTime_numVertices_maxCut`,
  `Computability.maxCutLanguage_inNP`.
- **Garey–Johnson–Stockmeyer reduction & $\mathrm{NP}$-completeness**:
  `Computability.threeSATToMaxCut`, `Computability.threeSATToMaxCut_def`,
  `Computability.threeSATToMaxCut_numVertices`, `Computability.threeSATToMaxCut_target`,
  `Computability.threeSATToMaxCut_mem_iff`,
  `Computability.computableInPolyTime_threeSATToMaxCut`,
  `Computability.polyTimeManyOneReducible_threeSAT_maxCut`,
  `Computability.maxCutLanguage_isNPHard`, `Computability.maxCutLanguage_isNPComplete`,
  `Computability.inP_maxCutLanguage_iff_eq`,
  `Computability.threeSATToMaxCut_satWitness_mem`,
  `Computability.threeSATToMaxCut_unsatWitness_not_mem`.

## References

* Dustin G. Mixon, Tom Needham, Nathan Willey, *Certifiably Correct Fréchet Means in Orbit
  Spaces*, arXiv:2610.24191 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Pure Boolean Gadget Identities (`P_3` and `K_5`) -/

private def bNeCount (a b : Bool) : ℕ := if a != b then 1 else 0

private lemma bNeCount_comm (a b : Bool) : bNeCount a b = bNeCount b a := by
  cases a <;> cases b <;> rfl

private def pathCutBool (sa su sv sb : Bool) : ℕ :=
  bNeCount sa su + bNeCount su sv + bNeCount sv sb

private lemma pathCutBool_le (sa su sv sb : Bool) :
    pathCutBool sa su sv sb ≤ 2 + bNeCount sa sb := by
  cases sa <;> cases su <;> cases sv <;> cases sb <;> decide

private lemma pathCutBool_opt (sa sb : Bool) :
    pathCutBool sa (!sa) (if sa != sb then sa else !sa) sb = 2 + bNeCount sa sb := by
  cases sa <;> cases sb <;> decide

private def k5Fst (e : ℕ) : ℕ :=
  if e < 4 then 0 else if e < 7 then 1 else if e < 9 then 2 else 3

private def k5Snd (e : ℕ) : ℕ :=
  if e < 4 then e + 1 else if e < 7 then e - 2 else if e < 9 then e - 4 else 4

private def k5Cut (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  let f (s : ℕ) : Bool :=
    if s = 0 then b0 else if s = 1 then b1 else if s = 2 then b2 else if s = 3 then b3 else b4
  ((List.range 10).map fun e ↦ bNeCount (f (k5Fst e)) (f (k5Snd e))).sum

private lemma k5Cut_le_six (b0 b1 b2 b3 b4 : Bool) : k5Cut b0 b1 b2 b3 b4 ≤ 6 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma k5Cut_le_four_of_all_eq (b0 b1 : Bool) : k5Cut b0 b1 b0 b0 b0 ≤ 4 := by
  cases b0 <;> cases b1 <;> decide

private def optClauseAux (b0 b2 b3 b4 : Bool) : Bool :=
  if bNeCount b0 b2 + bNeCount b0 b3 + bNeCount b0 b4 = 1 then !b0 else b0

private lemma k5Cut_optClauseAux : ∀ (b0 b2 b3 b4 : Bool),
    (b2 ≠ b0 ∨ b3 ≠ b0 ∨ b4 ≠ b0) → k5Cut b0 (optClauseAux b0 b2 b3 b4) b2 b3 b4 = 6 := by
  decide

/-! ### Section 2: Carrier, Encoding, Language, and Non-Vacuity Witnesses -/

/-- Classical decidability fallback for `G.Adj` on finite simple graphs `SimpleGraph (Fin n)`. -/
@[expose, instance_reducible] noncomputable def instMaxCutDecidableAdj {n : ℕ}
    (G : SimpleGraph (Fin n)) : DecidableRel G.Adj :=
  Classical.decRel G.Adj

attribute [local instance 10] instMaxCutDecidableAdj

/-- Canonical carrier for the Maximum Cut decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target cut-edge threshold `k : ℕ`. -/
abbrev MaxCutInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : MaxCutInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
@[expose] noncomputable def encodeMaxCut : MaxCutInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

/-- Definitional unfolding of `Computability.encodeMaxCut`. -/
lemma encodeMaxCut_def (I : MaxCutInstance) :
    encodeMaxCut I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := rfl

@[simp, grind =]
lemma encodeMaxCut_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeMaxCut (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =]
lemma length_encodeMaxCut (I : MaxCutInstance) :
    (encodeMaxCut I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeMaxCut_def]

/-- `encodeMaxCut` is injective on `MaxCutInstance`. -/
theorem encodeMaxCut_injective : Function.Injective encodeMaxCut := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeMaxCut_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : k₁ = k₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeMaxCut_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical Maximum Cut decision language: pairs `(⟨n, G⟩, k)` whose maximum cut size
`G.maxCutSize` is at least `k`. -/
@[expose] def maxCutLanguage : Set MaxCutInstance :=
  {I | I.2 ≤ I.1.2.maxCutSize}

/-- Definitional unfolding of `Computability.maxCutLanguage`. -/
lemma maxCutLanguage_def :
    maxCutLanguage = {I : MaxCutInstance | I.2 ≤ I.1.2.maxCutSize} := rfl

@[simp, grind =]
lemma mem_maxCutLanguage_iff {I : MaxCutInstance} :
    I ∈ maxCutLanguage ↔ I.2 ≤ I.1.2.maxCutSize := Iff.rfl

/-- Explicit vertex-subset characterization of `maxCutLanguage`: `I ∈ maxCutLanguage` if and only
if `I.1.2` admits a vertex subset `S : Finset (Fin I.1.1)` with at least `I.2` crossing edges. -/
theorem mem_maxCutLanguage_iff_exists_cutEdgeCount_ge (I : MaxCutInstance) :
    I ∈ maxCutLanguage ↔ ∃ S : Finset (Fin I.1.1), I.2 ≤ I.1.2.cutEdgeCount S Sᶜ := by
  rw [mem_maxCutLanguage_iff]
  constructor
  · intro hle
    obtain ⟨X, Y, hmax⟩ := I.1.2.exists_isMaxCut
    rw [SimpleGraph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize] at hmax
    exact ⟨X, hle.trans_eq (by rw [← hmax.2, hmax.1.compl_eq])⟩
  · rintro ⟨S, hS⟩
    exact hS.trans (I.1.2.cutEdgeCount_compl_le_maxCutSize S)

/-- Every finite simple graph has maximum cut size at least `0`. -/
theorem zero_mem_maxCutLanguage (G : SimpleGraph.FinGraph) : (G, 0) ∈ maxCutLanguage := by
  simp

/-- Concrete positive Maximum Cut witness: the complete graph $K_2$ with threshold `k = 1`. -/
@[expose] def yesWitnessMaxCut : MaxCutInstance := (⟨2, ⊤⟩, 1)

/-- Concrete negative Maximum Cut witness: the complete graph $K_2$ with threshold `k = 2`. -/
@[expose] def noWitnessMaxCut : MaxCutInstance := (⟨2, ⊤⟩, 2)

private lemma cutEdgeCount_congr_dec {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) (X Y : Finset V) :
    @SimpleGraph.cutEdgeCount V G d₁ X Y = @SimpleGraph.cutEdgeCount V G d₂ X Y := by
  rw [Subsingleton.elim d₁ d₂]

/-- `yesWitnessMaxCut` belongs to `maxCutLanguage`. -/
theorem yesWitnessMaxCut_mem : yesWitnessMaxCut ∈ maxCutLanguage := by
  change (⟨2, (⊤ : SimpleGraph (Fin 2))⟩, 1) ∈ maxCutLanguage
  rw [mem_maxCutLanguage_iff_exists_cutEdgeCount_ge]
  refine ⟨{(0 : Fin 2)}, ?_⟩
  dsimp only
  rw [cutEdgeCount_congr_dec (⊤ : SimpleGraph (Fin 2)) _
    (inferInstance : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj),
    SimpleGraph.cutEdgeCount_def]
  exact Finset.card_pos.mpr ⟨((0 : Fin 2), (1 : Fin 2)),
    Rel.mem_interedges_iff.mpr ⟨by simp, by decide, by decide⟩⟩

/-- `noWitnessMaxCut` does not belong to `maxCutLanguage`. -/
theorem noWitnessMaxCut_not_mem : noWitnessMaxCut ∉ maxCutLanguage := by
  change (⟨2, (⊤ : SimpleGraph (Fin 2))⟩, 2) ∉ maxCutLanguage
  rw [mem_maxCutLanguage_iff_exists_cutEdgeCount_ge]
  rintro ⟨S, hS⟩
  dsimp only at hS
  rw [cutEdgeCount_congr_dec (⊤ : SimpleGraph (Fin 2)) _
    (inferInstance : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)] at hS
  have hcard : S.card + Sᶜ.card = 2 := by
    have h := Finset.card_add_card_compl S
    rwa [Fintype.card_fin] at h
  have hle : (⊤ : SimpleGraph (Fin 2)).cutEdgeCount S Sᶜ ≤ S.card * Sᶜ.card := by
    rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
    exact (Finset.sum_le_sum fun v _ ↦ (⊤ : SimpleGraph (Fin 2)).degreeIn_le_card Sᶜ v).trans_eq
      (by simp)
  rcases hsc : S.card with _ | _ | n
  · rw [hsc, zero_mul] at hle; omega
  · have hc : Sᶜ.card = 1 := by omega
    rw [hsc, hc] at hle; omega
  · have hc : Sᶜ.card = 0 := by omega
    rw [hc, mul_zero] at hle; omega

/-- Non-vacuity: `maxCutLanguage` contains both yes-instances and no-instances. -/
theorem exists_mem_and_not_mem_maxCutLanguage :
    ∃ I₁ I₂ : MaxCutInstance, I₁ ∈ maxCutLanguage ∧ I₂ ∉ maxCutLanguage :=
  ⟨yesWitnessMaxCut, noWitnessMaxCut, yesWitnessMaxCut_mem, noWitnessMaxCut_not_mem⟩

/-! ### Section 3: Polynomial-Time Token Extractors and $\mathrm{NP}$ Membership -/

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

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting the underlying graph `I.1 : SimpleGraph.FinGraph` from `I : MaxCutInstance` is
computable in polynomial time. -/
theorem computableInPolyTime_graph_maxCut :
    ComputableInPolyTime encodeMaxCut SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target cut threshold `I.2 : ℕ` (in unary) from `I : MaxCutInstance` is
computable in polynomial time. -/
theorem computableInPolyTime_target_maxCut :
    ComputableInPolyTime encodeMaxCut unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : MaxCutInstance` via `Nat.sqrt`
on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_maxCut :
    ComputableInPolyTime encodeMaxCut unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_maxCut.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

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

private lemma encodeFinGraph_getD_eq_true_iff (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false = true ↔ G.2.Adj i j := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.isLt]

private lemma filter_cut_length_eq_cutEdgeCount (G : SimpleGraph.FinGraph) (w : List Bool) :
    ((List.range (G.1 * G.1)).filter (fun q ↦
      (SimpleGraph.encodeFinGraph G).getD q false &&
        w.getD (q / G.1) false && !(w.getD (q % G.1) false))).length =
      G.2.cutEdgeCount
        ((Finset.univ : Finset (Fin G.1)).filter fun u ↦ w.getD u.val false = true)
        ((Finset.univ : Finset (Fin G.1)).filter fun u ↦ w.getD u.val false = true)ᶜ := by
  rcases G with ⟨_ | n, G⟩
  · simp [SimpleGraph.cutEdgeCount_def]
  · have hn : 0 < n + 1 := Nat.succ_pos n
    let m := (n + 1) * (n + 1)
    let pred : Fin m → Bool := fun q ↦
      (SimpleGraph.encodeFinGraph ⟨n + 1, G⟩).getD q.val false &&
        w.getD (q.val / (n + 1)) false && !(w.getD (q.val % (n + 1)) false)
    set S : Finset (Fin (n + 1)) :=
      (Finset.univ : Finset (Fin (n + 1))).filter fun u ↦ w.getD u.val false = true
    have hflt : (List.range m).filter (fun q ↦
        (SimpleGraph.encodeFinGraph ⟨n + 1, G⟩).getD q false &&
          w.getD (q / (n + 1)) false && !(w.getD (q % (n + 1)) false)) =
        (List.range m).filter (fun q ↦ if h : q < m then pred ⟨q, h⟩ else false) :=
      List.filter_congr fun q hq ↦ by simp [pred, List.mem_range.mp hq]
    change ((List.range m).filter _).length = G.cutEdgeCount S Sᶜ
    rw [hflt, count_range_finset_filter m pred, SimpleGraph.cutEdgeCount_def]
    refine Finset.card_bij
      (fun q _ ↦ (⟨q.val / (n + 1), (Nat.div_lt_iff_lt_mul hn).mpr q.isLt⟩,
        ⟨q.val % (n + 1), Nat.mod_lt q.val hn⟩)) ?_ ?_ ?_
    · intro q hq
      simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true'] at hq
      have hdivmod : (q.val / (n + 1)) * (n + 1) + q.val % (n + 1) = q.val := by
        have := Nat.div_add_mod q.val (n + 1); nlinarith
      have hadj : G.Adj ⟨q.val / (n + 1), (Nat.div_lt_iff_lt_mul hn).mpr q.isLt⟩
          ⟨q.val % (n + 1), Nat.mod_lt q.val hn⟩ := by
        rw [← encodeFinGraph_getD_eq_true_iff ⟨n + 1, G⟩]
        simpa [hdivmod] using hq.1.1
      refine Rel.mem_interedges_iff.mpr ⟨?_, ?_, hadj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.2⟩
      · rw [Finset.mem_compl, Finset.mem_filter]
        rintro ⟨_, ht⟩
        exact Bool.noConfusion (hq.2.symm.trans ht)
    · intro q₁ _ q₂ _ heq
      have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.val) heq
      have h2 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.val) heq
      dsimp only at h1 h2
      have hd1 := Nat.div_add_mod q₁.val (n + 1)
      have hd2 := Nat.div_add_mod q₂.val (n + 1)
      exact Fin.ext (by nlinarith)
    · rintro ⟨u, v⟩ huv
      obtain ⟨huS, hvS, hadj⟩ := Rel.mem_interedges_iff.mp huv
      have hlt : u.val * (n + 1) + v.val < m :=
        calc u.val * (n + 1) + v.val < u.val * (n + 1) + (n + 1) := Nat.add_lt_add_left v.isLt _
          _ = (u.val + 1) * (n + 1) := by rw [Nat.add_one_mul]
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) u.isLt
      have hdiv : (u.val * (n + 1) + v.val) / (n + 1) = u.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, zero_add]
      have hmod : (u.val * (n + 1) + v.val) % (n + 1) = v.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      refine ⟨⟨u.val * (n + 1) + v.val, hlt⟩, ?_, ?_⟩
      · simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true', hdiv, hmod]
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
        exact ⟨⟨(encodeFinGraph_getD_eq_true_iff ⟨n + 1, G⟩ u v).mpr hadj, huS⟩,
          Bool.eq_false_iff.mpr hvS⟩
      · exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

/-- `maxCutLanguage` belongs to `InNP encodeMaxCut`. -/
theorem maxCutLanguage_inNP : InNP encodeMaxCut maxCutLanguage := by
  let enc := encodeProdList encodeMaxCut (id : List Bool → List Bool)
  let encQ := encodeProdList enc unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : MaxCutInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_maxCut).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : MaxCutInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_maxCut
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : MaxCutInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_maxCut
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : MaxCutInstance × List Bool ↦ p.2) := psnd
  have hbitsQ : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (MaxCutInstance × List Bool) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    pfst.comp hbits
  have hnQ : ComputableInPolyTime encQ unaryUnit
      (fun q : (MaxCutInstance × List Bool) × ℕ ↦ q.1.1.1.1) := pfst.comp hn
  have hwQ : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (MaxCutInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp hw
  have hq : ComputableInPolyTime encQ unaryUnit
      (fun q : (MaxCutInstance × List Bool) × ℕ ↦ q.2) := psnd
  have hadjQ := pgetD hbitsQ hq
  have hwuQ := pgetD hwQ (pdiv hq hnQ)
  have hwvQ := (pgetD hwQ (pmod hq hnQ)).not
  have hcutCnt := (pmul hn hn).count_lt ((hadjQ.and hwuQ).and hwvQ)
  have hver := ple hk hcutCnt
  refine inNP_iff.mpr ⟨Polynomial.X, _, hver, fun I ↦ ?_⟩
  rw [mem_maxCutLanguage_iff_exists_cutEdgeCount_ge]
  simp only [Polynomial.eval_X, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hS⟩
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ S)
    have hle_enc : w.length ≤ (encodeMaxCut I).length := by
      simp only [w, List.length_map, List.length_finRange, length_encodeMaxCut]
      have := Nat.le_mul_self I.1.1
      omega
    refine ⟨w, hle_enc, ?_⟩
    rw [filter_cut_length_eq_cutEdgeCount]
    have hset :
        ((Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.val false = true) = S := by
      ext u; simp [w, List.getD_eq_getElem?_getD]
    rw [hset]
    exact hS
  · rintro ⟨w, _, hw_cut⟩
    rw [filter_cut_length_eq_cutEdgeCount] at hw_cut
    exact ⟨_, hw_cut⟩

/-! ### Section 4: Garey–Johnson–Stockmeyer Reduction from 3-SAT to Maximum Cut -/

private def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

private def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private lemma clauseSlotVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) : clauseSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0
  · simp [clauseSlotVar, hr0, hj]
  · by_cases hr1 : r = 1
    · simp [clauseSlotVar, hr1, hj]
    · simp [clauseSlotVar, hr0, hr1, hj]

private lemma clause_satisfies_of_slot {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]
  by_cases hr0 : r = 0
  · left; simpa [clauseSlotVar, clauseSlotPol, hr0, hj] using h
  · by_cases hr1 : r = 1
    · right; left; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h
    · right; right; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h

private lemma exists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨clauseSlotVar Φ j r.val, clauseSlotVar_lt hj r.val⟩ =
        clauseSlotPol Φ j r.val := by
  rw [ThreeSATClause.satisfies_iff] at hsat
  rcases hsat with h | h | h
  · exact ⟨0, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨1, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨2, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩

private def litBaseVertex (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  1 + 2 * clauseSlotVar Φ j r + (if clauseSlotPol Φ j r then 0 else 1)

private def clauseK5Vert (Φ : ThreeSATInstance) (j s : ℕ) : ℕ :=
  if s = 0 then 0
  else if s = 1 then 1 + 2 * Φ.numVars + j
  else if s = 2 then litBaseVertex Φ j 0
  else if s = 3 then litBaseVertex Φ j 1
  else litBaseVertex Φ j 2

private def maxCutBaseVerts (Φ : ThreeSATInstance) : ℕ :=
  1 + 2 * Φ.numVars + Φ.clauses.length

private def maxCutNumPairs (Φ : ThreeSATInstance) : ℕ :=
  Φ.numVars * (2 * Φ.clauses.length + 1) + 10 * Φ.clauses.length

private def maxCutTotalVerts (Φ : ThreeSATInstance) : ℕ :=
  maxCutBaseVerts Φ + 2 * maxCutNumPairs Φ

private def pairFst (Φ : ThreeSATInstance) (p : ℕ) : ℕ :=
  let B := 2 * Φ.clauses.length + 1
  if p < Φ.numVars * B then 1 + 2 * (p / B)
  else clauseK5Vert Φ ((p - Φ.numVars * B) / 10) (k5Fst ((p - Φ.numVars * B) % 10))

private def pairSnd (Φ : ThreeSATInstance) (p : ℕ) : ℕ :=
  let B := 2 * Φ.clauses.length + 1
  if p < Φ.numVars * B then 1 + 2 * (p / B) + 1
  else clauseK5Vert Φ ((p - Φ.numVars * B) / 10) (k5Snd ((p - Φ.numVars * B) % 10))

private def halfAdj (Φ : ThreeSATInstance) (x y : ℕ) : Prop :=
  maxCutBaseVerts Φ ≤ x ∧
  (x - maxCutBaseVerts Φ) / 2 < maxCutNumPairs Φ ∧
  if (x - maxCutBaseVerts Φ) % 2 = 0 then
    y = pairFst Φ ((x - maxCutBaseVerts Φ) / 2) ∨
      y = maxCutBaseVerts Φ + 2 * ((x - maxCutBaseVerts Φ) / 2) + 1
  else
    y = pairSnd Φ ((x - maxCutBaseVerts Φ) / 2)

private instance instDecidableHalfAdj (Φ : ThreeSATInstance) (x y : ℕ) :
    Decidable (halfAdj Φ x y) := by
  unfold halfAdj; infer_instance

private lemma clauseK5Vert_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (s : ℕ) : clauseK5Vert Φ j s < maxCutBaseVerts Φ := by
  unfold clauseK5Vert litBaseVertex maxCutBaseVerts
  have h0 := clauseSlotVar_lt hj 0
  have h1 := clauseSlotVar_lt hj 1
  have h2 := clauseSlotVar_lt hj 2
  split_ifs <;> omega

private lemma pairFst_lt {Φ : ThreeSATInstance} {p : ℕ} (hp : p < maxCutNumPairs Φ) :
    pairFst Φ p < maxCutBaseVerts Φ := by
  unfold pairFst maxCutNumPairs at *
  dsimp only
  split_ifs with hlt
  · have hdiv : p / (2 * Φ.clauses.length + 1) < Φ.numVars :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    unfold maxCutBaseVerts; omega
  · have hj : (p - Φ.numVars * (2 * Φ.clauses.length + 1)) / 10 < Φ.clauses.length := by omega
    exact clauseK5Vert_lt hj _

private lemma pairSnd_lt {Φ : ThreeSATInstance} {p : ℕ} (hp : p < maxCutNumPairs Φ) :
    pairSnd Φ p < maxCutBaseVerts Φ := by
  unfold pairSnd maxCutNumPairs at *
  dsimp only
  split_ifs with hlt
  · have hdiv : p / (2 * Φ.clauses.length + 1) < Φ.numVars :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    unfold maxCutBaseVerts; omega
  · have hj : (p - Φ.numVars * (2 * Φ.clauses.length + 1)) / 10 < Φ.clauses.length := by omega
    exact clauseK5Vert_lt hj _

private lemma halfAdj_irrefl (Φ : ThreeSATInstance) (x : ℕ) : ¬halfAdj Φ x x := by
  rintro ⟨hbase, hp, hcase⟩
  split_ifs at hcase with hmod
  · rcases hcase with heq | heq
    · have := pairFst_lt hp; omega
    · omega
  · have := pairSnd_lt hp; omega

private lemma not_halfAdj_symm {Φ : ThreeSATInstance} {x y : ℕ} (hxy : halfAdj Φ x y) :
    ¬halfAdj Φ y x := by
  rcases hxy with ⟨hx_base, hxp, hx_case⟩
  rintro ⟨hy_base, hyp, hy_case⟩
  split_ifs at hx_case with hx_mod
  · rcases hx_case with rfl | rfl
    · have := pairFst_lt hxp; omega
    · split_ifs at hy_case with hy_mod
      · omega
      · have := pairSnd_lt hyp; omega
  · subst hx_case
    have := pairSnd_lt hxp; omega

/-- Garey–Johnson–Stockmeyer polynomial-time reduction mapping a 3-SAT instance `Φ` with
`N = Φ.numVars` variables and `M = Φ.clauses.length` clauses to a simple, loopless `MaxCutInstance`
on `1 + 2 * N + M + 2 * (N * (2 * M + 1) + 10 * M)` vertices with target threshold
`3 * N * (2 * M + 1) + 26 * M`, replacing each consistency and $K_5$-clause pair by a dedicated
three-edge path. -/
@[expose] def threeSATToMaxCut (Φ : ThreeSATInstance) : MaxCutInstance :=
  let N := Φ.numVars
  let M := Φ.clauses.length
  let B := 2 * M + 1
  let baseV := 1 + 2 * N + M
  let P := N * B + 10 * M
  let litV (j r : ℕ) : ℕ :=
    let v := if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j
      else clauseLit3Var Φ j
    let pol := if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j
      else clauseLit3Pol Φ j
    1 + 2 * v + (if pol then 0 else 1)
  let cV (j s : ℕ) : ℕ :=
    if s = 0 then 0 else if s = 1 then 1 + 2 * N + j else if s = 2 then litV j 0
    else if s = 3 then litV j 1 else litV j 2
  let pFst (p : ℕ) : ℕ :=
    if p < N * B then 1 + 2 * (p / B) else
      let e := (p - N * B) % 10
      cV ((p - N * B) / 10) (if e < 4 then 0 else if e < 7 then 1 else if e < 9 then 2 else 3)
  let pSnd (p : ℕ) : ℕ :=
    if p < N * B then 1 + 2 * (p / B) + 1 else
      let e := (p - N * B) % 10
      cV ((p - N * B) / 10)
        (if e < 4 then e + 1 else if e < 7 then e - 2 else if e < 9 then e - 4 else 4)
  let hAdj (x y : ℕ) : Prop :=
    baseV ≤ x ∧ (x - baseV) / 2 < P ∧
      if (x - baseV) % 2 = 0 then
        y = pFst ((x - baseV) / 2) ∨ y = baseV + 2 * ((x - baseV) / 2) + 1
      else y = pSnd ((x - baseV) / 2)
  (⟨baseV + 2 * P,
    { Adj := fun x y ↦ x ≠ y ∧ (hAdj x.val y.val ∨ hAdj y.val x.val)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩,
   3 * N * B + 26 * M)

/-- Definitional unfolding of `Computability.threeSATToMaxCut`. -/
lemma threeSATToMaxCut_def (Φ : ThreeSATInstance) :
    threeSATToMaxCut Φ =
      (let N := Φ.numVars
       let M := Φ.clauses.length
       let B := 2 * M + 1
       let baseV := 1 + 2 * N + M
       let P := N * B + 10 * M
       let litV (j r : ℕ) : ℕ :=
         let v := if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j
           else clauseLit3Var Φ j
         let pol := if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j
           else clauseLit3Pol Φ j
         1 + 2 * v + (if pol then 0 else 1)
       let cV (j s : ℕ) : ℕ :=
         if s = 0 then 0 else if s = 1 then 1 + 2 * N + j else if s = 2 then litV j 0
         else if s = 3 then litV j 1 else litV j 2
       let pFst (p : ℕ) : ℕ :=
         if p < N * B then 1 + 2 * (p / B) else
           let e := (p - N * B) % 10
           cV ((p - N * B) / 10) (if e < 4 then 0 else if e < 7 then 1 else if e < 9 then 2 else 3)
       let pSnd (p : ℕ) : ℕ :=
         if p < N * B then 1 + 2 * (p / B) + 1 else
           let e := (p - N * B) % 10
           cV ((p - N * B) / 10)
             (if e < 4 then e + 1 else if e < 7 then e - 2 else if e < 9 then e - 4 else 4)
       let hAdj (x y : ℕ) : Prop :=
         baseV ≤ x ∧ (x - baseV) / 2 < P ∧
           if (x - baseV) % 2 = 0 then
             y = pFst ((x - baseV) / 2) ∨ y = baseV + 2 * ((x - baseV) / 2) + 1
           else y = pSnd ((x - baseV) / 2)
       (⟨baseV + 2 * P,
         { Adj := fun x y ↦ x ≠ y ∧ (hAdj x.val y.val ∨ hAdj y.val x.val)
           symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩,
        3 * N * B + 26 * M)) := rfl

@[simp, grind =]
lemma threeSATToMaxCut_numVertices (Φ : ThreeSATInstance) :
    (threeSATToMaxCut Φ).1.1 =
      1 + 2 * Φ.numVars + Φ.clauses.length +
        2 * (Φ.numVars * (2 * Φ.clauses.length + 1) + 10 * Φ.clauses.length) := rfl

@[simp, grind =]
lemma threeSATToMaxCut_target (Φ : ThreeSATInstance) :
    (threeSATToMaxCut Φ).2 =
      3 * Φ.numVars * (2 * Φ.clauses.length + 1) + 26 * Φ.clauses.length := rfl

private lemma threeSATToMaxCut_adj_iff (Φ : ThreeSATInstance)
    (x y : Fin (threeSATToMaxCut Φ).1.1) :
    (threeSATToMaxCut Φ).1.2.Adj x y ↔ halfAdj Φ x.val y.val ∨ halfAdj Φ y.val x.val := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (halfAdj_irrefl Φ x.val) (halfAdj_irrefl Φ x.val)

private def aVert (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    Fin (threeSATToMaxCut Φ).1.1 :=
  ⟨pairFst Φ p.val, (pairFst_lt p.isLt).trans_le (Nat.le_add_right _ _)⟩

private def bVert (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    Fin (threeSATToMaxCut Φ).1.1 :=
  ⟨pairSnd Φ p.val, (pairSnd_lt p.isLt).trans_le (Nat.le_add_right _ _)⟩

private def uVert (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    Fin (threeSATToMaxCut Φ).1.1 :=
  ⟨maxCutBaseVerts Φ + 2 * p.val, by change _ < maxCutBaseVerts Φ + 2 * maxCutNumPairs Φ; omega⟩

private def vVert (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    Fin (threeSATToMaxCut Φ).1.1 :=
  ⟨maxCutBaseVerts Φ + 2 * p.val + 1, by change _ < maxCutBaseVerts Φ + 2 * maxCutNumPairs Φ; omega⟩

private def edgeOf (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) (t : Fin 3) :
    Fin (threeSATToMaxCut Φ).1.1 × Fin (threeSATToMaxCut Φ).1.1 :=
  match t.val with
  | 0 => (uVert Φ p, aVert Φ p)
  | 1 => (uVert Φ p, vVert Φ p)
  | _ => (vVert Φ p, bVert Φ p)

private lemma edgeOf_zero (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    edgeOf Φ p 0 = (uVert Φ p, aVert Φ p) := rfl

private lemma edgeOf_one (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    edgeOf Φ p 1 = (uVert Φ p, vVert Φ p) := rfl

private lemma edgeOf_two (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) :
    edgeOf Φ p 2 = (vVert Φ p, bVert Φ p) := rfl

private lemma fin3_eq_or (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega

private lemma halfAdj_edgeOf (Φ : ThreeSATInstance) (p : Fin (maxCutNumPairs Φ)) (t : Fin 3) :
    halfAdj Φ (edgeOf Φ p t).1.val (edgeOf Φ p t).2.val := by
  have hp := p.isLt
  rcases fin3_eq_or t with rfl | rfl | rfl
  · rw [edgeOf_zero]
    dsimp only [uVert, aVert]
    refine ⟨by omega, by omega, ?_⟩
    split_ifs with hm
    · left; congr 1; omega
    · omega
  · rw [edgeOf_one]
    dsimp only [uVert, vVert]
    refine ⟨by omega, by omega, ?_⟩
    split_ifs with hm <;> omega
  · rw [edgeOf_two]
    dsimp only [vVert, bVert]
    refine ⟨by omega, by omega, ?_⟩
    split_ifs with hm
    · omega
    · congr 1; omega

private lemma edgeOf_injective (Φ : ThreeSATInstance)
    {p₁ p₂ : Fin (maxCutNumPairs Φ)} {t₁ t₂ : Fin 3}
    (heq : edgeOf Φ p₁ t₁ = edgeOf Φ p₂ t₂) : p₁ = p₂ ∧ t₁ = t₂ := by
  have h1 := congrArg (fun q ↦ q.1.val) heq
  have h2 := congrArg (fun q ↦ q.2.val) heq
  have ha1 := pairFst_lt p₁.isLt
  have ha2 := pairFst_lt p₂.isLt
  have hp : p₁ = p₂ := Fin.ext (by
    rcases fin3_eq_or t₁ with rfl | rfl | rfl <;>
      rcases fin3_eq_or t₂ with rfl | rfl | rfl <;>
      simp only [edgeOf_zero, edgeOf_one, edgeOf_two, uVert, vVert] at h1 <;> omega)
  subst hp
  refine ⟨rfl, ?_⟩
  rcases fin3_eq_or t₁ with rfl | rfl | rfl <;>
    rcases fin3_eq_or t₂ with rfl | rfl | rfl <;>
    simp only [edgeOf_zero, edgeOf_one, edgeOf_two, uVert, vVert, aVert, bVert] at h1 h2
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · rfl

private lemma exists_edgeOf_of_halfAdj {Φ : ThreeSATInstance}
    {x y : Fin (threeSATToMaxCut Φ).1.1} (h : halfAdj Φ x.val y.val) :
    ∃ (p : Fin (maxCutNumPairs Φ)) (t : Fin 3), edgeOf Φ p t = (x, y) := by
  rcases h with ⟨hbase, hp, hcase⟩
  let p : Fin (maxCutNumPairs Φ) := ⟨(x.val - maxCutBaseVerts Φ) / 2, hp⟩
  split_ifs at hcase with hmod
  · have hx : x = uVert Φ p := Fin.ext (by dsimp only [uVert, p]; omega)
    rcases hcase with hy | hy
    · exact ⟨p, 0, Prod.ext hx.symm (Fin.ext (by dsimp only [edgeOf, aVert, p]; exact hy.symm))⟩
    · exact ⟨p, 1, Prod.ext hx.symm (Fin.ext (by dsimp only [edgeOf, vVert, p]; exact hy.symm))⟩
  · have hx : x = vVert Φ p := Fin.ext (by dsimp only [vVert, p]; omega)
    exact ⟨p, 2, Prod.ext hx.symm (Fin.ext (by dsimp only [edgeOf, bVert, p]; exact hcase.symm))⟩

private lemma cutEdgeCount_threeSATToMaxCut (Φ : ThreeSATInstance)
    (S : Finset (Fin (threeSATToMaxCut Φ).1.1)) :
    (threeSATToMaxCut Φ).1.2.cutEdgeCount S Sᶜ =
      ∑ p : Fin (maxCutNumPairs Φ),
        pathCutBool (decide (aVert Φ p ∈ S)) (decide (uVert Φ p ∈ S))
          (decide (vVert Φ p ∈ S)) (decide (bVert Φ p ∈ S)) := by
  rw [SimpleGraph.cutEdgeCount_def]
  let F : Finset (Fin (maxCutNumPairs Φ) × Fin 3) :=
    Finset.univ.filter fun q ↦
      (decide ((edgeOf Φ q.1 q.2).1 ∈ S) != decide ((edgeOf Φ q.1 q.2).2 ∈ S)) = true
  have hbij : ((threeSATToMaxCut Φ).1.2.interedges S Sᶜ).card = F.card := by
    symm
    refine Finset.card_bij
      (fun q _ ↦ if (edgeOf Φ q.1 q.2).1 ∈ S then edgeOf Φ q.1 q.2
        else ((edgeOf Φ q.1 q.2).2, (edgeOf Φ q.1 q.2).1)) ?_ ?_ ?_
    · intro q hq
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne, ne_eq] at hq
      have hhalf := halfAdj_edgeOf Φ q.1 q.2
      by_cases hx : (edgeOf Φ q.1 q.2).1 ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
        have hy : (edgeOf Φ q.1 q.2).2 ∉ S :=
          fun hy ↦ hq (by rw [decide_eq_true hx, decide_eq_true hy])
        exact Rel.mem_interedges_iff.mpr ⟨hx, Finset.mem_compl.mpr hy,
          (threeSATToMaxCut_adj_iff Φ _ _).mpr (Or.inl hhalf)⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
        have hy : (edgeOf Φ q.1 q.2).2 ∈ S := by
          by_contra hy
          exact hq (by rw [decide_eq_false hx, decide_eq_false hy])
        exact Rel.mem_interedges_iff.mpr ⟨hy, Finset.mem_compl.mpr hx,
          (threeSATToMaxCut_adj_iff Φ _ _).mpr (Or.inr hhalf)⟩
    · intro q₁ _ q₂ _ heq
      have hhalf₁ := halfAdj_edgeOf Φ q₁.1 q₁.2
      have hhalf₂ := halfAdj_edgeOf Φ q₂.1 q₂.2
      by_cases hx₁ : (edgeOf Φ q₁.1 q₁.2).1 ∈ S <;> by_cases hx₂ : (edgeOf Φ q₂.1 q₂.2).1 ∈ S
      · simp only [hx₁, hx₂, ↓reduceIte] at heq
        obtain ⟨hp, ht⟩ := edgeOf_injective Φ heq
        exact Prod.ext hp ht
      · simp only [hx₁, hx₂, ↓reduceIte] at heq
        have h1 : (edgeOf Φ q₁.1 q₁.2).1 = (edgeOf Φ q₂.1 q₂.2).2 := congrArg Prod.fst heq
        have h2 : (edgeOf Φ q₁.1 q₁.2).2 = (edgeOf Φ q₂.1 q₂.2).1 := congrArg Prod.snd heq
        rw [h1, h2] at hhalf₁
        exact (not_halfAdj_symm hhalf₂ hhalf₁).elim
      · simp only [hx₁, hx₂, ↓reduceIte] at heq
        have h1 : (edgeOf Φ q₁.1 q₁.2).2 = (edgeOf Φ q₂.1 q₂.2).1 := congrArg Prod.fst heq
        have h2 : (edgeOf Φ q₁.1 q₁.2).1 = (edgeOf Φ q₂.1 q₂.2).2 := congrArg Prod.snd heq
        rw [← h1, ← h2] at hhalf₂
        exact (not_halfAdj_symm hhalf₁ hhalf₂).elim
      · simp only [hx₁, hx₂, ↓reduceIte] at heq
        have hpair : edgeOf Φ q₁.1 q₁.2 = edgeOf Φ q₂.1 q₂.2 :=
          Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        obtain ⟨hp, ht⟩ := edgeOf_injective Φ hpair
        exact Prod.ext hp ht
    · rintro ⟨w₁, w₂⟩ hw
      obtain ⟨hw₁, hw₂, hadj⟩ := Rel.mem_interedges_iff.mp hw
      dsimp only at hw₁ hw₂ hadj
      rw [Finset.mem_compl] at hw₂
      rw [threeSATToMaxCut_adj_iff] at hadj
      rcases hadj with h12 | h21
      · obtain ⟨p, t, hpt⟩ := exists_edgeOf_of_halfAdj h12
        refine ⟨(p, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          rw [hpt, decide_eq_true hw₁, decide_eq_false hw₂]; rfl
        · dsimp only
          rw [hpt, ite_eq_left_iff.mpr fun h ↦ (h hw₁).elim]
      · obtain ⟨p, t, hpt⟩ := exists_edgeOf_of_halfAdj h21
        refine ⟨(p, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          rw [hpt, decide_eq_false hw₂, decide_eq_true hw₁]; rfl
        · dsimp only
          rw [hpt, ite_eq_right_iff.mpr fun h ↦ (hw₂ h).elim]
  rw [hbij]
  have hsum : F.card = ∑ p : Fin (maxCutNumPairs Φ), ∑ t : Fin 3,
      bNeCount (decide ((edgeOf Φ p t).1 ∈ S)) (decide ((edgeOf Φ p t).2 ∈ S)) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_three, edgeOf_zero, edgeOf_one, edgeOf_two, pathCutBool,
    bNeCount_comm (decide (uVert Φ p ∈ S)) (decide (aVert Φ p ∈ S))]

private lemma sum_fin_mul (m k : ℕ) (g : ℕ → ℕ) :
    (∑ p : Fin (m * k), g p.val) = ∑ i : Fin m, ∑ r : Fin k, g (i.val * k + r.val) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcast : (∑ p : Fin ((m + 1) * k), g p.val) = ∑ p : Fin (m * k + k), g p.val :=
      Finset.sum_equiv (Fin.castOrderIso (Nat.add_one_mul m k)).toEquiv (by simp) (by simp)
    rw [hcast, Fin.sum_univ_add, Fin.sum_univ_castSucc]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last]
    rw [ih]

private lemma sum_fin10_eq_list_range (f : ℕ → ℕ) :
    (∑ e : Fin 10, f e.val) = ((List.range 10).map f).sum := by
  rw [Fin.sum_univ_def]
  have hr : List.range 10 = (List.finRange 10).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr, List.map_map]
  rfl

private def optLitSide (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j r : ℕ) : Bool :=
  if hj : j < Φ.clauses.length then
    if clauseSlotPol Φ j r then τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩
    else !(τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩)
  else false

private def optBaseSide (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (x : ℕ) : Bool :=
  if hx0 : x = 0 then false
  else if hx : x < 1 + 2 * Φ.numVars then
    let i : Fin Φ.numVars := ⟨(x - 1) / 2, by omega⟩
    if (x - 1) % 2 = 0 then τ i else !(τ i)
  else
    let j := x - (1 + 2 * Φ.numVars)
    optClauseAux false (optLitSide Φ τ j 0) (optLitSide Φ τ j 1) (optLitSide Φ τ j 2)

private def optFullSide (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (x : ℕ) : Bool :=
  if x < maxCutBaseVerts Φ then optBaseSide Φ τ x
  else
    let d := x - maxCutBaseVerts Φ
    let p := d / 2
    let sa := optBaseSide Φ τ (pairFst Φ p)
    let sb := optBaseSide Φ τ (pairSnd Φ p)
    if d % 2 = 0 then !sa else if sa != sb then sa else !sa

private lemma optBaseSide_zero (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    optBaseSide Φ τ 0 = false := rfl

private lemma optBaseSide_pos (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : optBaseSide Φ τ (1 + 2 * i.val) = τ i := by
  have hne : 1 + 2 * i.val ≠ 0 := by omega
  have hlt : 1 + 2 * i.val < 1 + 2 * Φ.numVars := by omega
  have hmod : (1 + 2 * i.val - 1) % 2 = 0 := by omega
  simp only [optBaseSide, hne, ↓reduceDIte, hlt, hmod, ↓reduceIte]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma optBaseSide_neg (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : optBaseSide Φ τ (1 + 2 * i.val + 1) = !(τ i) := by
  have hne : 1 + 2 * i.val + 1 ≠ 0 := by omega
  have hlt : 1 + 2 * i.val + 1 < 1 + 2 * Φ.numVars := by omega
  have hmod : (1 + 2 * i.val + 1 - 1) % 2 ≠ 0 := by omega
  simp only [optBaseSide, hne, ↓reduceDIte, hlt, hmod, ↓reduceIte]
  congr 2; exact Fin.ext (by dsimp; omega)

private lemma optBaseSide_aux (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) :
    optBaseSide Φ τ (1 + 2 * Φ.numVars + j.val) =
      optClauseAux false (optLitSide Φ τ j.val 0) (optLitSide Φ τ j.val 1)
        (optLitSide Φ τ j.val 2) := by
  have hne : 1 + 2 * Φ.numVars + j.val ≠ 0 := by omega
  have hlt : ¬(1 + 2 * Φ.numVars + j.val < 1 + 2 * Φ.numVars) := by omega
  have hsub : 1 + 2 * Φ.numVars + j.val - (1 + 2 * Φ.numVars) = j.val := by omega
  simp only [optBaseSide, hne, ↓reduceDIte, hlt, hsub]

private lemma optBaseSide_lit (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) (r : ℕ) :
    optBaseSide Φ τ (litBaseVertex Φ j.val r) = optLitSide Φ τ j.val r := by
  let v : Fin Φ.numVars := ⟨clauseSlotVar Φ j.val r, clauseSlotVar_lt j.isLt r⟩
  unfold litBaseVertex
  cases hpol : clauseSlotPol Φ j.val r
  · simp [optBaseSide_neg Φ τ v, v, optLitSide, j.isLt, hpol]
  · simp [optBaseSide_pos Φ τ v, v, optLitSide, j.isLt, hpol]

private lemma sum_pairCost_eq (Φ : ThreeSATInstance) (side : ℕ → Bool) :
    (∑ p : Fin (maxCutNumPairs Φ),
        (2 + bNeCount (side (pairFst Φ p.val)) (side (pairSnd Φ p.val)))) =
      (∑ i : Fin Φ.numVars,
        (2 * Φ.clauses.length + 1) *
          (2 + bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1)))) +
      (∑ j : Fin Φ.clauses.length,
        (20 + k5Cut (side 0) (side (1 + 2 * Φ.numVars + j.val))
          (side (litBaseVertex Φ j.val 0)) (side (litBaseVertex Φ j.val 1))
          (side (litBaseVertex Φ j.val 2)))) := by
  let N := Φ.numVars
  let M := Φ.clauses.length
  let B := 2 * M + 1
  have hBpos : 0 < B := by omega
  let g (p : ℕ) : ℕ := 2 + bNeCount (side (pairFst Φ p)) (side (pairSnd Φ p))
  have hpair_eq : maxCutNumPairs Φ = N * B + M * 10 := by
    unfold maxCutNumPairs; dsimp only [N, M, B]; omega
  have hsplit : (∑ p : Fin (maxCutNumPairs Φ), g p.val) =
      (∑ i : Fin N, ∑ r : Fin B, g (i.val * B + r.val)) +
        (∑ j : Fin M, ∑ e : Fin 10, g (N * B + (j.val * 10 + e.val))) := by
    have hcast : (∑ p : Fin (maxCutNumPairs Φ), g p.val) = ∑ p : Fin (N * B + M * 10), g p.val :=
      Finset.sum_equiv (Fin.castOrderIso hpair_eq).toEquiv (by simp) (by simp)
    rw [hcast, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [sum_fin_mul N B g, sum_fin_mul M 10 (fun q ↦ g (N * B + q))]
  have hvar_eq : ∀ i : Fin N,
      (∑ r : Fin B, g (i.val * B + r.val)) =
        B * (2 + bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1))) := fun i ↦ by
    have hr_eq : ∀ r : Fin B, g (i.val * B + r.val) =
        2 + bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1)) := fun r ↦ by
      have hlt : i.val * B + r.val < N * B :=
        calc i.val * B + r.val < i.val * B + B := Nat.add_lt_add_left r.isLt _
          _ = (i.val + 1) * B := by rw [Nat.add_one_mul]
          _ ≤ N * B := Nat.mul_le_mul_right B i.isLt
      have hdiv : (i.val * B + r.val) / B = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt r.isLt, zero_add]
      simp [g, pairFst, pairSnd, B, N, M, hlt, hdiv]
    simp [hr_eq]
  have hcl_eq : ∀ j : Fin M,
      (∑ e : Fin 10, g (N * B + (j.val * 10 + e.val))) =
        20 + k5Cut (side 0) (side (1 + 2 * N + j.val))
          (side (litBaseVertex Φ j.val 0)) (side (litBaseVertex Φ j.val 1))
          (side (litBaseVertex Φ j.val 2)) := fun j ↦ by
    have he_eq : ∀ e : Fin 10, g (N * B + (j.val * 10 + e.val)) =
        2 + bNeCount (side (clauseK5Vert Φ j.val (k5Fst e.val)))
          (side (clauseK5Vert Φ j.val (k5Snd e.val))) := fun e ↦ by
      have hge : ¬(N * B + (j.val * 10 + e.val) < N * B) := by omega
      have hsub : N * B + (j.val * 10 + e.val) - N * B = j.val * 10 + e.val := by omega
      have hdiv : (j.val * 10 + e.val) / 10 = j.val := by have := e.isLt; omega
      have hmod : (j.val * 10 + e.val) % 10 = e.val := by have := e.isLt; omega
      simp [g, pairFst, pairSnd, B, N, M, hge, hsub, hdiv, hmod]
    simp only [he_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [sum_fin10_eq_list_range
      (fun e ↦ bNeCount (side (clauseK5Vert Φ j.val (k5Fst e)))
        (side (clauseK5Vert Φ j.val (k5Snd e))))]
    have hcv : ∀ s, side (clauseK5Vert Φ j.val s) =
        (if s = 0 then side 0 else if s = 1 then side (1 + 2 * N + j.val)
         else if s = 2 then side (litBaseVertex Φ j.val 0)
         else if s = 3 then side (litBaseVertex Φ j.val 1)
         else side (litBaseVertex Φ j.val 2)) := fun s ↦ by
      unfold clauseK5Vert; split_ifs <;> rfl
    simp only [hcv]
    rfl
  change (∑ p : Fin (maxCutNumPairs Φ), g p.val) = _
  rw [hsplit]
  simp only [hvar_eq, hcl_eq]
  rfl

private lemma threeSATToMaxCut_mem_only_if (Φ : ThreeSATInstance)
    (hmem : threeSATToMaxCut Φ ∈ maxCutLanguage) : Φ ∈ threeSATLanguage := by
  rw [mem_maxCutLanguage_iff_exists_cutEdgeCount_ge, threeSATToMaxCut_target] at hmem
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  obtain ⟨S, hS⟩ := hmem
  rw [cutEdgeCount_threeSATToMaxCut] at hS
  let N := Φ.numVars
  let M := Φ.clauses.length
  let B := 2 * M + 1
  let side (v : ℕ) : Bool :=
    if hv : v < (threeSATToMaxCut Φ).1.1 then decide (⟨v, hv⟩ ∈ S) else false
  have hside_lt : ∀ x : Fin (threeSATToMaxCut Φ).1.1, decide (x ∈ S) = side x.val := fun x ↦ by
    simp only [side, x.isLt, ↓reduceDIte]
  have hsum_le : (∑ p : Fin (maxCutNumPairs Φ),
      pathCutBool (decide (aVert Φ p ∈ S)) (decide (uVert Φ p ∈ S))
        (decide (vVert Φ p ∈ S)) (decide (bVert Φ p ∈ S))) ≤
      ∑ p : Fin (maxCutNumPairs Φ),
        (2 + bNeCount (side (pairFst Φ p.val)) (side (pairSnd Φ p.val))) :=
    Finset.sum_le_sum fun p _ ↦
      (pathCutBool_le _ _ _ _).trans_eq (by rw [hside_lt (aVert Φ p), hside_lt (bVert Φ p)]; rfl)
  let vf (i : Fin N) : ℕ := B * (2 + bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1)))
  let cf (j : Fin M) : ℕ :=
    20 + k5Cut (side 0) (side (1 + 2 * N + j.val))
      (side (litBaseVertex Φ j.val 0)) (side (litBaseVertex Φ j.val 1))
      (side (litBaseVertex Φ j.val 2))
  have hvar_le : ∀ i : Fin N, vf i ≤ 3 * B := fun i ↦ by
    have : bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1)) ≤ 1 := by
      unfold bNeCount; split_ifs <;> omega
    dsimp only [vf]; nlinarith
  have hcl_le : ∀ j : Fin M, cf j ≤ 26 := fun j ↦ by
    have := k5Cut_le_six (side 0) (side (1 + 2 * N + j.val))
      (side (litBaseVertex Φ j.val 0)) (side (litBaseVertex Φ j.val 1))
      (side (litBaseVertex Φ j.val 2))
    dsimp only [cf]; omega
  have h3NB : (∑ _ : Fin N, 3 * B) = 3 * N * B := by simp [N, Nat.mul_comm, Nat.mul_left_comm]
  have h26M : (∑ _ : Fin M, 26) = 26 * M := by simp [M, Nat.mul_comm]
  have hvar_tot_le : (∑ i : Fin N, vf i) ≤ 3 * N * B :=
    (Finset.sum_le_sum fun i _ ↦ hvar_le i).trans_eq h3NB
  have hcl_tot_le : (∑ j : Fin M, cf j) ≤ 26 * M :=
    (Finset.sum_le_sum fun j _ ↦ hcl_le j).trans_eq h26M
  have htot_ge : 3 * N * B + 26 * M ≤ (∑ i : Fin N, vf i) + (∑ j : Fin M, cf j) := by
    have hsplit : (∑ p : Fin (maxCutNumPairs Φ),
        (2 + bNeCount (side (pairFst Φ p.val)) (side (pairSnd Φ p.val)))) =
        (∑ i : Fin N, vf i) + (∑ j : Fin M, cf j) := sum_pairCost_eq Φ side
    rw [← hsplit]; exact hS.trans hsum_le
  have hvar_all :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hvar_le i)).mp (by omega : (∑ i, vf i) = ∑ _, 3 * B)
  have hcl_all :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hcl_le j)).mp (by omega : (∑ j, cf j) = ∑ _, 26)
  have hcons : ∀ i : Fin N, side (1 + 2 * i.val) ≠ side (1 + 2 * i.val + 1) := fun i heq ↦ by
    have hi := hvar_all i (Finset.mem_univ i)
    dsimp only [vf, B] at hi
    have hb0 : bNeCount (side (1 + 2 * i.val)) (side (1 + 2 * i.val + 1)) = 0 := by
        simp [bNeCount, heq]
    rw [hb0] at hi; omega
  let τ : Fin N → Bool := fun i ↦ side (1 + 2 * i.val) != side 0
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hcj := hcl_all ⟨j, hj⟩ (Finset.mem_univ _)
  dsimp only [cf] at hcj
  have hk5_eq : k5Cut (side 0) (side (1 + 2 * N + j))
      (side (litBaseVertex Φ j 0)) (side (litBaseVertex Φ j 1))
      (side (litBaseVertex Φ j 2)) = 6 := Nat.add_left_cancel (hcj.trans (by rfl))
  have hnot_all_eq :
      side (litBaseVertex Φ j 0) ≠ side 0 ∨
      side (litBaseVertex Φ j 1) ≠ side 0 ∨
      side (litBaseVertex Φ j 2) ≠ side 0 := by
    by_contra hall
    push Not at hall
    rw [hall.1, hall.2.1, hall.2.2] at hk5_eq
    have := k5Cut_le_four_of_all_eq (side 0) (side (1 + 2 * N + j))
    omega
  have hbne_false : ∀ (a b c : Bool), a ≠ b → b ≠ c → (a != c) = false := by decide
  have hslot_sat : ∀ r : ℕ, side (litBaseVertex Φ j r) ≠ side 0 →
      τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r := fun r hne ↦ by
    unfold litBaseVertex at hne
    cases hpol : clauseSlotPol Φ j r
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hne
      exact hbne_false _ _ _ (hcons ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩) hne
    · simp only [hpol, ↓reduceIte, add_zero] at hne
      exact bne_iff_ne.mpr hne
  rcases hnot_all_eq with h0 | h1 | h2
  · exact clause_satisfies_of_slot hj 0 τ (hslot_sat 0 h0)
  · exact clause_satisfies_of_slot hj 1 τ (hslot_sat 1 h1)
  · exact clause_satisfies_of_slot hj 2 τ (hslot_sat 2 h2)

private lemma threeSATToMaxCut_mem_if (Φ : ThreeSATInstance)
    (hsat : Φ ∈ threeSATLanguage) : threeSATToMaxCut Φ ∈ maxCutLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at hsat
  rw [mem_maxCutLanguage_iff_exists_cutEdgeCount_ge, threeSATToMaxCut_target]
  obtain ⟨τ, hτ⟩ := hsat
  let S : Finset (Fin (threeSATToMaxCut Φ).1.1) :=
    Finset.univ.filter fun x ↦ optFullSide Φ τ x.val = true
  have hmemS : ∀ x : Fin (threeSATToMaxCut Φ).1.1,
      decide (x ∈ S) = optFullSide Φ τ x.val := fun x ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    cases optFullSide Φ τ x.val <;> rfl
  refine ⟨S, ?_⟩
  rw [cutEdgeCount_threeSATToMaxCut]
  have hpath_eq : ∀ p : Fin (maxCutNumPairs Φ),
      pathCutBool (decide (aVert Φ p ∈ S)) (decide (uVert Φ p ∈ S))
        (decide (vVert Φ p ∈ S)) (decide (bVert Φ p ∈ S)) =
        2 + bNeCount (optBaseSide Φ τ (pairFst Φ p.val))
          (optBaseSide Φ τ (pairSnd Φ p.val)) := fun p ↦ by
    rw [hmemS, hmemS, hmemS, hmemS]
    have ha : optFullSide Φ τ (aVert Φ p).val = optBaseSide Φ τ (pairFst Φ p.val) := by
      simp only [optFullSide, aVert, pairFst_lt p.isLt, ↓reduceIte]
    have hb : optFullSide Φ τ (bVert Φ p).val = optBaseSide Φ τ (pairSnd Φ p.val) := by
      simp only [optFullSide, bVert, pairSnd_lt p.isLt, ↓reduceIte]
    have hu : optFullSide Φ τ (uVert Φ p).val = !(optBaseSide Φ τ (pairFst Φ p.val)) := by
      have hlt : ¬(maxCutBaseVerts Φ + 2 * p.val < maxCutBaseVerts Φ) := by omega
      have hm : (maxCutBaseVerts Φ + 2 * p.val - maxCutBaseVerts Φ) % 2 = 0 := by omega
      have hd : (maxCutBaseVerts Φ + 2 * p.val - maxCutBaseVerts Φ) / 2 = p.val := by omega
      simp only [optFullSide, uVert, hlt, hm, hd, ↓reduceIte]
    have hv : optFullSide Φ τ (vVert Φ p).val =
        (if optBaseSide Φ τ (pairFst Φ p.val) != optBaseSide Φ τ (pairSnd Φ p.val) then
           optBaseSide Φ τ (pairFst Φ p.val)
         else !(optBaseSide Φ τ (pairFst Φ p.val))) := by
      have hlt : ¬(maxCutBaseVerts Φ + 2 * p.val + 1 < maxCutBaseVerts Φ) := by omega
      have hm : (maxCutBaseVerts Φ + 2 * p.val + 1 - maxCutBaseVerts Φ) % 2 ≠ 0 := by omega
      have hd : (maxCutBaseVerts Φ + 2 * p.val + 1 - maxCutBaseVerts Φ) / 2 = p.val := by omega
      simp only [optFullSide, vVert, hlt, hm, hd, ↓reduceIte]
    rw [ha, hb, hu, hv, pathCutBool_opt]
  simp only [hpath_eq, sum_pairCost_eq Φ (optBaseSide Φ τ)]
  have hvar_sum :
      (∑ i : Fin Φ.numVars,
        (2 * Φ.clauses.length + 1) *
          (2 + bNeCount (optBaseSide Φ τ (1 + 2 * i.val))
            (optBaseSide Φ τ (1 + 2 * i.val + 1)))) =
        3 * Φ.numVars * (2 * Φ.clauses.length + 1) := by
    have hb : ∀ i : Fin Φ.numVars,
        2 + bNeCount (optBaseSide Φ τ (1 + 2 * i.val)) (optBaseSide Φ τ (1 + 2 * i.val + 1)) = 3 :=
      fun i ↦ by rw [optBaseSide_pos Φ τ i, optBaseSide_neg Φ τ i]; cases τ i <;> rfl
    simp only [hb]; simp [Nat.mul_comm, Nat.mul_left_comm]
  have hcl_sum :
      (∑ j : Fin Φ.clauses.length,
        (20 + k5Cut (optBaseSide Φ τ 0) (optBaseSide Φ τ (1 + 2 * Φ.numVars + j.val))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 0))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 1))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 2)))) = 26 * Φ.clauses.length := by
    have hj_eq : ∀ j : Fin Φ.clauses.length,
        20 + k5Cut (optBaseSide Φ τ 0) (optBaseSide Φ τ (1 + 2 * Φ.numVars + j.val))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 0))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 1))
          (optBaseSide Φ τ (litBaseVertex Φ j.val 2)) = 26 := fun j ↦ by
      rw [optBaseSide_zero Φ τ, optBaseSide_aux Φ τ j, optBaseSide_lit Φ τ j 0,
        optBaseSide_lit Φ τ j 1, optBaseSide_lit Φ τ j 2]
      obtain ⟨r, hr⟩ := exists_slot_of_clause_satisfies j.isLt
        (hτ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt))
      have hr_true : optLitSide Φ τ j.val r.val = true := by
        simp only [optLitSide, j.isLt, ↓reduceDIte]
        cases hpol : clauseSlotPol Φ j.val r.val <;> (rw [hpol] at hr; simp [hr])
      have hsat_or :
          optLitSide Φ τ j.val 0 ≠ false ∨
          optLitSide Φ τ j.val 1 ≠ false ∨
          optLitSide Φ τ j.val 2 ≠ false := by
        rcases r with ⟨_ | _ | _ | _, _⟩
        · left; simp [hr_true]
        · right; left; simp [hr_true]
        · right; right; simp [hr_true]
        · omega
      exact congrArg (20 + ·) (k5Cut_optClauseAux false (optLitSide Φ τ j.val 0)
        (optLitSide Φ τ j.val 1) (optLitSide Φ τ j.val 2) hsat_or)
    simp only [hj_eq]; simp [Nat.mul_comm]
  rw [hvar_sum, hcl_sum]

/-- Exact soundness and completeness of the Garey–Johnson–Stockmeyer reduction:
`threeSATToMaxCut Φ ∈ maxCutLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToMaxCut_mem_iff (Φ : ThreeSATInstance) :
    threeSATToMaxCut Φ ∈ maxCutLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToMaxCut_mem_only_if Φ, threeSATToMaxCut_mem_if Φ⟩

/-! ### Section 5: Polynomial-Time Computability and $\mathrm{NP}$-Completeness -/

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma poly_clauseSlotVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clauseSlotVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun x ↦ by
    simp [clauseSlotVar]

private lemma poly_clauseSlotPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ clauseSlotPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ by
    simp [clauseSlotPol]

private lemma poly_litBaseVertex {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ litBaseVertex (fΦ x) (fj x) (fr x)) :=
  (padd (padd (pconst 1) (pmul (pconst 2) (poly_clauseSlotVar hΦ hj hr)))
    (ComputableInPolyTime.ite (poly_clauseSlotPol hΦ hj hr) (pconst 0) (pconst 1))).of_eq
    fun x ↦ by simp [litBaseVertex]

private lemma poly_clauseK5Vert {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fs : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hs : ComputableInPolyTime ea unaryUnit fs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clauseK5Vert (fΦ x) (fj x) (fs x)) :=
  (ComputableInPolyTime.ite (peq hs (pconst 0)) (pconst 0)
    (ComputableInPolyTime.ite (peq hs (pconst 1))
      (padd (padd (pconst 1) (pmul (pconst 2) (hΦ.comp computableInPolyTime_numVars_threeSAT))) hj)
      (ComputableInPolyTime.ite (peq hs (pconst 2)) (poly_litBaseVertex hΦ hj (pconst 0))
        (ComputableInPolyTime.ite (peq hs (pconst 3)) (poly_litBaseVertex hΦ hj (pconst 1))
          (poly_litBaseVertex hΦ hj (pconst 2)))))).of_eq fun x ↦ by
    simp [clauseK5Vert]

private lemma poly_k5Fst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fe : α → ℕ}
    (he : ComputableInPolyTime ea unaryUnit fe) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ k5Fst (fe x)) :=
  (ComputableInPolyTime.ite (plt he (pconst 4)) (pconst 0)
    (ComputableInPolyTime.ite (plt he (pconst 7)) (pconst 1)
      (ComputableInPolyTime.ite (plt he (pconst 9)) (pconst 2) (pconst 3)))).of_eq fun x ↦ by
    simp [k5Fst]

private lemma poly_k5Snd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fe : α → ℕ}
    (he : ComputableInPolyTime ea unaryUnit fe) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ k5Snd (fe x)) :=
  (ComputableInPolyTime.ite (plt he (pconst 4)) (padd he (pconst 1))
    (ComputableInPolyTime.ite (plt he (pconst 7)) (psub he (pconst 2))
      (ComputableInPolyTime.ite (plt he (pconst 9)) (psub he (pconst 4)) (pconst 4)))).of_eq
    fun x ↦ by simp [k5Snd]

private lemma poly_pairFst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pairFst (fΦ x) (fp x)) := by
  have hN := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hM := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hB := padd (pmul (pconst 2) hM) (pconst 1)
  have hNB := pmul hN hB
  have hq := psub hp hNB
  exact (ComputableInPolyTime.ite (plt hp hNB)
    (padd (pconst 1) (pmul (pconst 2) (pdiv hp hB)))
    (poly_clauseK5Vert hΦ (pdiv hq (pconst 10)) (poly_k5Fst (pmod hq (pconst 10))))).of_eq
    fun x ↦ by simp [pairFst]

private lemma poly_pairSnd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ pairSnd (fΦ x) (fp x)) := by
  have hN := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hM := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hB := padd (pmul (pconst 2) hM) (pconst 1)
  have hNB := pmul hN hB
  have hq := psub hp hNB
  exact (ComputableInPolyTime.ite (plt hp hNB)
    (padd (padd (pconst 1) (pmul (pconst 2) (pdiv hp hB))) (pconst 1))
    (poly_clauseK5Vert hΦ (pdiv hq (pconst 10)) (poly_k5Snd (pmod hq (pconst 10))))).of_eq
    fun x ↦ by simp [pairSnd]

private lemma poly_halfAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fx fy : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hx : ComputableInPolyTime ea unaryUnit fx)
    (hy : ComputableInPolyTime ea unaryUnit fy) :
    ComputableInPolyTime ea encodeBool (fun z ↦ decide (halfAdj (fΦ z) (fx z) (fy z))) := by
  have hN := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hM := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hB := padd (pmul (pconst 2) hM) (pconst 1)
  have hbase := padd (padd (pconst 1) (pmul (pconst 2) hN)) hM
  have hP := padd (pmul hN hB) (pmul (pconst 10) hM)
  have hd := psub hx hbase
  have hp := pdiv hd (pconst 2)
  have heven := (peq hy (poly_pairFst hΦ hp)).or
    (peq hy (padd (padd hbase (pmul (pconst 2) hp)) (pconst 1)))
  have hodd := peq hy (poly_pairSnd hΦ hp)
  refine ((ple hbase hx).and ((plt hp hP).and
    (ComputableInPolyTime.ite (peq (pmod hd (pconst 2)) (pconst 0)) heven hodd))).of_eq fun z ↦ ?_
  apply Bool.eq_iff_iff.mpr
  dsimp only [Function.comp_apply, halfAdj, maxCutBaseVerts, maxCutNumPairs]
  by_cases hm : (fx z - (1 + 2 * (fΦ z).numVars + (fΦ z).clauses.length)) % 2 = 0 <;> simp [hm]

/-- `threeSATToMaxCut` is computable in polynomial time from `encodeThreeSAT` to `encodeMaxCut`. -/
theorem computableInPolyTime_threeSATToMaxCut :
    ComputableInPolyTime encodeThreeSAT encodeMaxCut threeSATToMaxCut := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hΦ2 : ComputableInPolyTime enc2 encodeThreeSAT
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hy2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
        decide (halfAdj q.1.1 q.1.2 q.2) || decide (halfAdj q.1.1 q.2 q.1.2)) :=
    (poly_halfAdj hΦ2 hx2 hy2).or (poly_halfAdj hΦ2 hy2 hx2)
  have hN0 := computableInPolyTime_numVars_threeSAT
  have hM0 := computableInPolyTime_numClauses_threeSAT
  have hB0 := padd (pmul (pconst 2) hM0) (pconst 1)
  have hV0 : ComputableInPolyTime encodeThreeSAT unaryUnit maxCutTotalVerts :=
    padd (padd (padd (pconst 1) (pmul (pconst 2) hN0)) hM0)
      (pmul (pconst 2) (padd (pmul hN0 hB0) (pmul (pconst 10) hM0)))
  have hV1 : ComputableInPolyTime enc1 unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      maxCutTotalVerts p.1) := pfst.comp hV0
  have hrow := hV1.build_bool_list hedge
  have hbits := hV0.build_flatMap_bool hrow
  have hK0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ : ThreeSATInstance ↦
        3 * Φ.numVars * (2 * Φ.clauses.length + 1) + 26 * Φ.clauses.length) :=
    padd (pmul (pmul (pconst 3) hN0) hB0) (pmul (pconst 26) hM0)
  have hg : ComputableInPolyTime encodeThreeSAT (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun Φ ↦
        ((List.range (maxCutTotalVerts Φ)).flatMap fun x ↦
          (List.range (maxCutTotalVerts Φ)).map fun y ↦
            decide (halfAdj Φ x y) || decide (halfAdj Φ y x)).map Sum.inl ++
          (unaryUnit (3 * Φ.numVars * (2 * Φ.clauses.length + 1) +
            26 * Φ.clauses.length)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk hK0) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun Φ ↦ by
           simpa [encodeProdList_apply] using M.outputsFun Φ }⟩
  refine hg.of_encode_eq fun Φ ↦ ?_
  rw [encodeMaxCut_apply, threeSATToMaxCut_target]
  congr 2
  rw [SimpleGraph.encodeFinGraph_def]
  change (List.finRange (maxCutTotalVerts Φ)).flatMap _ = _
  refine flatMap_finRange_eq_range (maxCutTotalVerts Φ) _ _ fun x ↦ ?_
  refine map_finRange_eq_range (maxCutTotalVerts Φ) _ _ fun y ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  exact threeSATToMaxCut_adj_iff Φ x y

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `maxCutLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_maxCut :
    PolyTimeManyOneReducible encodeThreeSAT encodeMaxCut threeSATLanguage maxCutLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToMaxCut, computableInPolyTime_threeSATToMaxCut,
      fun Φ ↦ (threeSATToMaxCut_mem_iff Φ).symm⟩

/-- **Garey–Johnson–Stockmeyer Theorem**: `maxCutLanguage` is unconditionally $\mathrm{NP}$-hard
under `encodeMaxCut`. -/
theorem maxCutLanguage_isNPHard : IsNPHard encodeMaxCut maxCutLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_maxCut

/-- **Garey–Johnson–Stockmeyer Theorem**: `maxCutLanguage` is unconditionally $\mathrm{NP}$-complete
under `encodeMaxCut`. -/
theorem maxCutLanguage_isNPComplete : IsNPComplete encodeMaxCut maxCutLanguage :=
  IsNPComplete.of_threeSAT_reducible maxCutLanguage_inNP polyTimeManyOneReducible_threeSAT_maxCut

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Maximum Cut**: `maxCutLanguage` belongs to
`InP encodeMaxCut` if and only if `InP encodeMaxCut` and `InNP encodeMaxCut` coincide on all
decision languages over `MaxCutInstance`. -/
theorem inP_maxCutLanguage_iff_eq :
    InP encodeMaxCut maxCutLanguage ↔
      {S : Set MaxCutInstance | InP encodeMaxCut S} =
        {S : Set MaxCutInstance | InNP encodeMaxCut S} :=
  maxCutLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under the Garey–Johnson–Stockmeyer reduction:
`threeSATToMaxCut satWitnessThreeSAT ∈ maxCutLanguage`. -/
theorem threeSATToMaxCut_satWitness_mem :
    threeSATToMaxCut satWitnessThreeSAT ∈ maxCutLanguage :=
  (threeSATToMaxCut_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness under the Garey–Johnson–Stockmeyer reduction:
`threeSATToMaxCut unsatWitnessThreeSAT ∉ maxCutLanguage`. -/
theorem threeSATToMaxCut_unsatWitness_not_mem :
    threeSATToMaxCut unsatWitnessThreeSAT ∉ maxCutLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToMaxCut_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
