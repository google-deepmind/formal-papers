module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Bounded-Degree Graph Recognition, `InNP` Intersection Closure, and Planarity in $\mathrm{NP}$

Develops reusable complexity infrastructure over finite-alphabet encodings and the canonical
row-major adjacency-matrix encoding `SimpleGraph.encodeFinGraph` of `SimpleGraph.FinGraph`:
binary intersection closure `Computability.InNP.inter`, deterministic polynomial-time bounded-degree
recognition `Computability.inP_maxDegLeFinGraphLanguage`, and unconditional standard Lean axioms
$\mathrm{NP}$
membership `Computability.planarFinGraphLanguage_inNP` of topological planarity recognition via
unary-encoded genus-zero rotation certificates (`SimpleGraph.PlanarRotation`).

## Main declarations

- `Computability.InNP.inter`: closure of `InNP` under binary intersection.
- `Computability.maxDegLeFinGraphLanguage`, `Computability.maxDegLeFinGraphLanguage_def`,
  `Computability.mem_maxDegLeFinGraphLanguage_iff`,
  `Computability.top_mem_maxDegLeFinGraphLanguage`,
  `Computability.top_succ_not_mem_maxDegLeFinGraphLanguage`,
  `Computability.exists_mem_and_not_mem_maxDegLeFinGraphLanguage`,
  `Computability.inP_maxDegLeFinGraphLanguage`.
- `Computability.planarFinGraphLanguage`, `Computability.planarFinGraphLanguage_def`,
  `Computability.mem_planarFinGraphLanguage_iff`, `Computability.k5FinGraph`,
  `Computability.k5FinGraph_def`, `Computability.k4_mem_planarFinGraphLanguage`,
  `Computability.k5FinGraph_not_mem_planarFinGraphLanguage`,
  `Computability.exists_mem_and_not_mem_planarFinGraphLanguage`,
  `Computability.planarFinGraphLanguage_inNP`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Local `ArrayMachine` Combinators -/

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-! ### Section 2: Binary Intersection Closure of `InNP` -/

private lemma length_flatMap_encodeUnaryNat_le (ts : List ℕ) (B : ℕ) (hB : ∀ x ∈ ts, x ≤ B) :
    (ts.flatMap encodeUnaryNat).length ≤ ts.length * (B + 1) := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons,
      Nat.add_one_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    omega

private def pairWitness (w₁ w₂ : List Bool) : List Bool :=
  (w₁.length :: w₂.length :: (w₁.map Bool.toNat ++ w₂.map Bool.toNat)).flatMap encodeUnaryNat

private def unpairSlice (w : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ decide (nthUnaryToken w (off + i) = 1)

private def unpairFst (w : List Bool) : List Bool := unpairSlice w 2 (nthUnaryToken w 0)

private def unpairSnd (w : List Bool) : List Bool :=
  unpairSlice w (2 + nthUnaryToken w 0) (nthUnaryToken w 1)

private lemma length_pairWitness_le (w₁ w₂ : List Bool) :
    (pairWitness w₁ w₂).length ≤ 3 * w₁.length + 3 * w₂.length + 2 := by
  dsimp only [pairWitness]
  rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
    length_encodeUnaryNat, length_encodeUnaryNat]
  have htail := length_flatMap_encodeUnaryNat_le (w₁.map Bool.toNat ++ w₂.map Bool.toNat) 1
    fun x hx ↦ by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ <;> cases b <;> simp
  simp only [List.length_append, List.length_map] at htail; omega

private lemma unpairSlice_flatMap_bool (pre : List ℕ) (xs : List Bool) (post : List ℕ) :
    unpairSlice ((pre ++ xs.map Bool.toNat ++ post).flatMap encodeUnaryNat)
      pre.length xs.length = xs := by
  refine List.ext_getElem (by simp [unpairSlice]) fun i hi _ ↦ ?_
  simp only [unpairSlice, List.length_map, List.length_range] at hi
  simp only [unpairSlice, List.getElem_map, List.getElem_range,
    nthUnaryToken_flatMap_encodeUnaryNat]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hi]),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem_map]; cases xs[i] <;> rfl

private lemma unpairFst_pairWitness (w₁ w₂ : List Bool) : unpairFst (pairWitness w₁ w₂) = w₁ := by
  have h0 : nthUnaryToken (pairWitness w₁ w₂) 0 = w₁.length := by
    rw [pairWitness, nthUnaryToken_flatMap_encodeUnaryNat]; rfl
  dsimp only [unpairFst]; rw [h0]
  simpa [pairWitness] using unpairSlice_flatMap_bool [w₁.length, w₂.length] w₁ (w₂.map Bool.toNat)

private lemma unpairSnd_pairWitness (w₁ w₂ : List Bool) : unpairSnd (pairWitness w₁ w₂) = w₂ := by
  have h0 : nthUnaryToken (pairWitness w₁ w₂) 0 = w₁.length := by
    rw [pairWitness, nthUnaryToken_flatMap_encodeUnaryNat]; rfl
  have h1 : nthUnaryToken (pairWitness w₁ w₂) 1 = w₂.length := by
    rw [pairWitness, nthUnaryToken_flatMap_encodeUnaryNat]; rfl
  dsimp only [unpairSnd]; rw [h0, h1, Nat.add_comm 2 w₁.length]
  simpa [pairWitness, List.append_assoc] using
    unpairSlice_flatMap_bool ([w₁.length, w₂.length] ++ w₁.map Bool.toNat) w₂ []

private lemma computableInPolyTime_unpairSlice {off len : List Bool → ℕ}
    (hoff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit off)
    (hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit len) :
    ComputableInPolyTime (id : List Bool → List Bool) id (fun w ↦ unpairSlice w (off w) (len w)) :=
  let hw1 := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  let hi1 := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  hlen.build_bool_list
    (peq ((hw1.prodMk (padd (hw1.comp hoff) hi1)).comp computableInPolyTime_nthUnaryToken)
      (pconst 1))

/-- Closure of `Computability.InNP` under binary intersection over any finite-alphabet encoding. -/
theorem InNP.inter {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InNP ea L₁) (h₂ : InNP ea L₂) : InNP ea (L₁ ∩ L₂) := by
  rcases inNP_iff.mp h₁ with ⟨q₁, V₁, hV₁, hL₁⟩; rcases inNP_iff.mp h₂ with ⟨q₂, V₂, hV₂, hL₂⟩
  rw [inNP_iff]
  have hw0 := computableInPolyTime_id (id : List Bool → List Bool)
  have htok0 := (hw0.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken
  have htok1 := (hw0.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken
  have hfst := computableInPolyTime_fst ea (id : List Bool → List Bool)
  have hsnd := computableInPolyTime_snd ea (id : List Bool → List Bool)
  have hw₁ := hsnd.comp (computableInPolyTime_unpairSlice (pconst 2) htok0)
  have hw₂ := hsnd.comp (computableInPolyTime_unpairSlice (padd (pconst 2) htok0) htok1)
  have hb₁ := ple (hw₁.comp (computableInPolyTime_length id))
    (hfst.comp (computableInPolyTime_evalPoly_unary ea q₁))
  have hb₂ := ple (hw₂.comp (computableInPolyTime_length id))
    (hfst.comp (computableInPolyTime_evalPoly_unary ea q₂))
  refine ⟨Polynomial.C 3 * q₁ + Polynomial.C 3 * q₂ + Polynomial.C 2,
    fun p ↦
      (decide ((unpairFst p.2).length ≤ q₁.eval (ea p.1).length) && V₁ (p.1, unpairFst p.2)) &&
      (decide ((unpairSnd p.2).length ≤ q₂.eval (ea p.1).length) && V₂ (p.1, unpairSnd p.2)),
    (hb₁.and ((hfst.prodMk hw₁).comp hV₁)).and (hb₂.and ((hfst.prodMk hw₂).comp hV₂)), fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hL₁ x, hL₂ x, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨w₁, hlen₁, hok₁⟩, ⟨w₂, hlen₂, hok₂⟩⟩ ↦
      ⟨pairWitness w₁ w₂, (length_pairWitness_le w₁ w₂).trans
        (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega),
        by rw [unpairFst_pairWitness, unpairSnd_pairWitness]; exact ⟨⟨hlen₁, hok₁⟩, ⟨hlen₂, hok₂⟩⟩⟩,
    fun ⟨w, _, ⟨hlen₁, hok₁⟩, ⟨hlen₂, hok₂⟩⟩ ↦
      ⟨⟨unpairFst w, hlen₁, hok₁⟩, ⟨unpairSnd w, hlen₂, hok₂⟩⟩⟩

/-! ### Section 3: Adjacency-Matrix Lookup and Maximum-Degree Recognition in $\mathrm{P}$ -/

/-- Decision language of finite simple graphs `I = ⟨n, G⟩` in which every vertex has degree at
most `d`. -/
def maxDegLeFinGraphLanguage (d : ℕ) : Set SimpleGraph.FinGraph :=
  {I | ∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ d)}

/-- Definitional unfolding of `Computability.maxDegLeFinGraphLanguage`. -/
lemma maxDegLeFinGraphLanguage_def (d : ℕ) :
    maxDegLeFinGraphLanguage d =
      {I : SimpleGraph.FinGraph |
        ∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ d)} := rfl

/-- Membership characterization for `Computability.maxDegLeFinGraphLanguage`. -/
@[simp, grind =]
lemma mem_maxDegLeFinGraphLanguage_iff {d : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ maxDegLeFinGraphLanguage d ↔
      ∀ v : Fin I.1, (let _ := Classical.decRel I.2.Adj; I.2.degree v ≤ d) := Iff.rfl

private lemma degree_top_fin {m : ℕ} (v : Fin (m + 1))
    (inst : Fintype ((⊤ : SimpleGraph (Fin (m + 1))).neighborSet v)) :
    @SimpleGraph.degree (Fin (m + 1)) ⊤ v inst = m := by
  rw [← @SimpleGraph.card_neighborSet_eq_degree _ _ _ inst,
    @Fintype.card_congr _ _ inst (Finset.univ.erase v).fintypeCoeSort
      { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr
          ⟨((SimpleGraph.mem_neighborSet _ _ _).mp x.property).ne', Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.val, (SimpleGraph.mem_neighborSet _ _ _).mpr
          ((SimpleGraph.top_adj _ _).mpr (Finset.mem_erase.mp x.property).1.symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }]
  simp

/-- The complete graph $K_{d + 1} = \langle d + 1, \top \rangle$ belongs to
`maxDegLeFinGraphLanguage d`. -/
theorem top_mem_maxDegLeFinGraphLanguage (d : ℕ) :
    (⟨d + 1, ⊤⟩ : SimpleGraph.FinGraph) ∈ maxDegLeFinGraphLanguage d := by
  rw [mem_maxDegLeFinGraphLanguage_iff]
  dsimp only
  intro v
  rw [degree_top_fin v]

/-- The complete graph $K_{d + 2} = \langle d + 2, \top \rangle$ does not belong to
`maxDegLeFinGraphLanguage d`. -/
theorem top_succ_not_mem_maxDegLeFinGraphLanguage (d : ℕ) :
    (⟨d + 2, ⊤⟩ : SimpleGraph.FinGraph) ∉ maxDegLeFinGraphLanguage d := by
  rw [mem_maxDegLeFinGraphLanguage_iff]
  dsimp only
  intro h
  have h0 := h 0
  rw [degree_top_fin 0] at h0
  omega

/-- Non-vacuity: for every `d : ℕ`, `maxDegLeFinGraphLanguage d` contains both yes- and
no-instances. -/
theorem exists_mem_and_not_mem_maxDegLeFinGraphLanguage (d : ℕ) :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ maxDegLeFinGraphLanguage d ∧ I₂ ∉ maxDegLeFinGraphLanguage d :=
  ⟨⟨d + 1, ⊤⟩, ⟨d + 2, ⊤⟩,
    top_mem_maxDegLeFinGraphLanguage d, top_succ_not_mem_maxDegLeFinGraphLanguage d⟩

private lemma count_range_eq_card_filter (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.val = true).card := by
  classical
  have hfr : ((List.finRange m).filter fun i ↦ P i.val).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.val = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]; congr 1; ext i; simp
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

private lemma encodeFinGraph_getD_eq (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.val * I.1 + v.val) false =
      (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v)) := by
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj a b))
  have hrow : ∀ (xs : List (Fin I.1)) (idx : ℕ) (hidx : idx < xs.length),
      (xs.flatMap f).getD (idx * I.1 + v.val) false =
        (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj (xs[idx]'hidx) v)) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro idx hidx
      have hlenf : (f a).length = I.1 := by simp [f]
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenf]; exact v.isLt),
          ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by rw [hlenf]; exact v.isLt)]
        simp [f]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlenf, Nat.succ_mul]; omega)]
        simp only [hlenf, show (k + 1) * I.1 + v.val - I.1 = k * I.1 + v.val by
          rw [Nat.succ_mul]; omega, ← List.getD_eq_getElem?_getD]
        exact ih k (by simpa using hidx)
  simpa [f] using hrow (List.finRange I.1) u.val (by simp)

private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  (((computableInPolyTime_length SimpleGraph.encodeFinGraph).of_eq fun I ↦
    SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; exact Nat.sqrt_eq I.1

private noncomputable def hasMaxDegBool (d : ℕ) (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).all fun v ↦
    decide (((List.range I.1).filter fun u ↦
      (SimpleGraph.encodeFinGraph I).getD (v * I.1 + u) false).length ≤ d)

private lemma degree_eq_count_range (I : SimpleGraph.FinGraph) [DecidableRel I.2.Adj]
    (v : Fin I.1) :
    I.2.degree v =
      ((List.range I.1).filter fun u ↦
        (SimpleGraph.encodeFinGraph I).getD (v.val * I.1 + u) false).length := by
  classical
  rw [count_range_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, encodeFinGraph_getD_eq I v u]
  simp

private lemma computableInPolyTime_hasMaxDegBool (d : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool (hasMaxDegBool d) := by
  let enc1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hp12 := computableInPolyTime_fst enc1 unaryUnit
  have hI2 := hp12.comp (computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit)
  have hv2 := hp12.comp (computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit)
  have hadj := ((hI2.comp computableInPolyTime_finGraph_bits).prodMk
    (padd (pmul hv2 (hI2.comp computableInPolyTime_finGraph_n))
      (computableInPolyTime_snd enc1 unaryUnit))).comp computableInPolyTime_list_getD
  have hdeg := ((computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit).comp
    computableInPolyTime_finGraph_n).count_lt hadj
  exact (computableInPolyTime_finGraph_n.forall_lt (ple hdeg (pconst d))).of_eq fun _ ↦ rfl

/-- Deciding whether every vertex of a finite simple graph has degree at most `d` belongs to
`Computability.InP` under `SimpleGraph.encodeFinGraph`. -/
theorem inP_maxDegLeFinGraphLanguage (d : ℕ) :
    InP SimpleGraph.encodeFinGraph (maxDegLeFinGraphLanguage d) := by
  refine inP_iff.mpr ⟨hasMaxDegBool d, fun I ↦ ?_, computableInPolyTime_hasMaxDegBool d⟩
  classical
  simp only [hasMaxDegBool, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    mem_maxDegLeFinGraphLanguage_iff]
  exact ⟨fun h v hv ↦ by rw [← degree_eq_count_range I ⟨v, hv⟩]; exact h ⟨v, hv⟩,
    fun h v ↦ by rw [degree_eq_count_range I v]; exact h v.val v.isLt⟩

/-! ### Section 4: Planar Graph Decision Language and Non-Vacuity Witnesses -/

/-- The canonical planarity decision language over `SimpleGraph.FinGraph`: finite simple graphs
`I = ⟨n, G⟩` that are topologically planar (`G.IsTopologicallyPlanar`). -/
def planarFinGraphLanguage : Set SimpleGraph.FinGraph := {I | I.2.IsTopologicallyPlanar}

/-- Definitional unfolding of `Computability.planarFinGraphLanguage`. -/
lemma planarFinGraphLanguage_def :
    planarFinGraphLanguage = {I : SimpleGraph.FinGraph | I.2.IsTopologicallyPlanar} := rfl

/-- Membership characterization for `Computability.planarFinGraphLanguage`. -/
@[simp, grind =]
lemma mem_planarFinGraphLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ planarFinGraphLanguage ↔ I.2.IsTopologicallyPlanar := Iff.rfl

/-- Concrete non-planar finite graph witness: the complete graph $K_5 = \langle 5, \top \rangle$. -/
def k5FinGraph : SimpleGraph.FinGraph := ⟨5, ⊤⟩

/-- Definitional unfolding of `Computability.k5FinGraph`. -/
lemma k5FinGraph_def : k5FinGraph = ⟨5, ⊤⟩ := rfl

/-- The complete graph $K_4 = \langle 4, \top \rangle$ belongs to `planarFinGraphLanguage`. -/
theorem k4_mem_planarFinGraphLanguage :
    (⟨4, ⊤⟩ : SimpleGraph.FinGraph) ∈ planarFinGraphLanguage :=
  (SimpleGraph.isStraightLinePlanar_of_card_le_four ⊤ (by simp)).isTopologicallyPlanar

/-- The complete graph $K_5$ (`k5FinGraph`) does not belong to `planarFinGraphLanguage`. -/
theorem k5FinGraph_not_mem_planarFinGraphLanguage :
    k5FinGraph ∉ planarFinGraphLanguage := by
  rw [mem_planarFinGraphLanguage_iff, k5FinGraph_def, ← SimpleGraph.completeGraph_eq_top]
  exact SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5

/-- Non-vacuity: `planarFinGraphLanguage` contains both planar and non-planar finite graphs. -/
theorem exists_mem_and_not_mem_planarFinGraphLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ planarFinGraphLanguage ∧ I₂ ∉ planarFinGraphLanguage :=
  ⟨⟨4, ⊤⟩, k5FinGraph, k4_mem_planarFinGraphLanguage, k5FinGraph_not_mem_planarFinGraphLanguage⟩

/-! ### Section 5: Combinatorial Rotation Characterization and Cycle-Rank Helpers -/

private lemma isTopologicallyPlanar_fin_iff_exists_planarRotation {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) :
    G.IsTopologicallyPlanar ↔
      ∃ M : SimpleGraph (Fin n),
        G ≤ M ∧ M.Connected ∧ (∀ u : Fin n, ∃ v : Fin n, M.Adj u v) ∧
          Nonempty (SimpleGraph.PlanarRotation M) := by
  constructor
  · intro hG
    have hGK := (SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hG
    obtain ⟨M, hGM, hMK, hmax⟩ := SimpleGraph.exists_maximal_isKuratowskiPlanar hGK
    have h2 := SimpleGraph.isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK
      (by rw [Nat.card_fin]; omega) hmax
    have hconn : M.Connected := (SimpleGraph.isVertexConnected_two_iff.mp h2).2.1
    have hnoiso : ∀ u : Fin n, ∃ v : Fin n, M.Adj u v := fun u ↦ by
      obtain ⟨w, huw⟩ : ∃ w : Fin n, u ≠ w :=
        if hu0 : u.val = 0 then
          ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        else ⟨⟨0, by omega⟩, fun h ↦ hu0 (congrArg Fin.val h)⟩
      obtain ⟨p⟩ := hconn u w
      cases p with
      | nil => exact (huw rfl).elim
      | cons hab _ => exact ⟨_, hab⟩
    exact ⟨M, hGM, hconn, hnoiso,
      SimpleGraph.IsWagnerPlanar.hasPlanarRotation_of_isVertexConnected_two hMK.isWagnerPlanar h2⟩
  · rintro ⟨M, hGM, hconn, hnoiso, ⟨P⟩⟩
    obtain ⟨v₀, huv₀⟩ := hnoiso ⟨0, by omega⟩
    have hMW : M.IsWagnerPlanar := P.isWagnerPlanar hconn ⟨⟨(⟨0, by omega⟩, v₀), huv₀⟩⟩
    exact (SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar G).mpr
      (hMW.of_isMinor (SimpleGraph.Copy.ofLE G M hGM).isMinor)

private lemma orbitCount_eq_of_section {α : Type*} (σ : Equiv.Perm α) {m : ℕ}
    (idMap : α → Fin m) (rootMap : Fin m → α) (hid : ∀ x, idMap (σ x) = idMap x)
    (hsc : ∀ (i : Fin m) (x : α), idMap x = i → σ.SameCycle x (rootMap i))
    (hret : ∀ i : Fin m, idMap (rootMap i) = i) : TauCeti.orbitCount σ = m := by
  have hzpow : ∀ (z : ℤ) (x : α), idMap ((σ ^ z) x) = idMap x := fun z ↦
    Int.induction_on (motive := fun z ↦ ∀ x, idMap ((σ ^ z) x) = idMap x) z
      (fun x ↦ by simp)
      (fun k ih x ↦ by rw [zpow_add_one, Equiv.Perm.mul_apply]; exact (ih (σ x)).trans (hid x))
      (fun k ih x ↦ by
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        exact (ih (σ⁻¹ x)).trans
          (by rw [← hid (σ⁻¹ x), Equiv.Perm.inv_def, σ.apply_symm_apply]))
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin m :=
    { toFun := Quotient.lift idMap fun x _ ⟨z, hz⟩ ↦ by rw [← hz, hzpow]
      invFun := fun i ↦ ⟦rootMap i⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound (hsc (idMap x) x rfl).symm
      right_inv := hret }
  rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_fin]

private lemma sameCycle_of_rank_step {α : Type*} [Finite α] (σ : Equiv.Perm α) (target : α)
    (rk : α → ℕ) {S : Set α} (hinv : ∀ x ∈ S, σ x ∈ S)
    (hstep : ∀ x ∈ S, σ x = target ∨ rk x < rk (σ x)) {x : α} (hx : x ∈ S) :
    σ.SameCycle x target := by
  cases nonempty_fintype α; classical
  let O : Finset α := Finset.univ.filter fun y ↦ y ∈ S ∧ σ.SameCycle x y
  have hxO : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, Equiv.Perm.SameCycle.refl _ _⟩
  obtain ⟨y, hyO, hymax⟩ := O.exists_max_image rk ⟨x, hxO⟩
  obtain ⟨hyS, hxy⟩ := (Finset.mem_filter.mp hyO).2
  have hσy_sc : σ.SameCycle x (σ y) := hxy.trans ⟨1, by simp⟩
  have hrk_le := hymax (σ y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv y hyS, hσy_sc⟩)
  exact (hstep y hyS).elim (fun hEq ↦ hEq ▸ hσy_sc) fun hlt ↦ absurd hlt (by omega)

private lemma pow_mul_apply_of_pow_eq {α : Type*} (σ : Equiv.Perm α) {x : α} {m : ℕ}
    (hm : (σ ^ m) x = x) (t : ℕ) : (σ ^ (m * t)) x = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm, ih]

private lemma exists_nat_pow_of_sameCycle {α : Type*} [Finite α] (σ : Equiv.Perm α)
    {target x : α} (h : σ.SameCycle target x) : ∃ k : ℕ, (σ ^ k) target = x := by
  obtain ⟨k | k, hi⟩ := h
  · exact ⟨k, by simpa using hi⟩
  · rw [zpow_negSucc, Equiv.Perm.inv_def] at hi
    have hx : (σ ^ (k + 1)) x = target := by simpa using (congrArg (σ ^ (k + 1)) hi).symm
    let m := Function.minimalPeriod σ x
    have hm_pos := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
    have hm_eq : (σ ^ m) x = x := by
      simpa only [Equiv.Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    refine ⟨m * (k + 1) - (k + 1), ?_⟩
    have h2 := congrArg (σ ^ (m * (k + 1) - (k + 1))) hx.symm
    rwa [← Equiv.Perm.mul_apply, ← pow_add,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left (k + 1) hm_pos),
      pow_mul_apply_of_pow_eq σ hm_eq (k + 1)] at h2

private noncomputable def cycleIdx {α : Type*} (σ : Equiv.Perm α) (target x : α) : ℕ :=
  sInf {k : ℕ | (σ ^ k) target = x}

private lemma cycleIdx_step_and_lt {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (target : α) {x : α} (hsc : σ.SameCycle target x) :
    (σ x = target ∨ cycleIdx σ target x < cycleIdx σ target (σ x)) ∧
      cycleIdx σ target x < Nat.card α := by
  cases nonempty_fintype α; set k := cycleIdx σ target x
  have hk_eq : (σ ^ k) target = x :=
    Nat.sInf_mem (s := {k : ℕ | (σ ^ k) target = x}) (exists_nat_pow_of_sameCycle σ hsc)
  have hstep_mem : k + 1 ∈ {m : ℕ | (σ ^ m) target = σ x} := by
    change (σ ^ (k + 1)) target = σ x; rw [pow_succ', Equiv.Perm.mul_apply, hk_eq]
  set j := cycleIdx σ target (σ x)
  have hj_eq : (σ ^ j) target = σ x := Nat.sInf_mem ⟨k + 1, hstep_mem⟩
  have hj_le : j ≤ k + 1 := Nat.sInf_le hstep_mem
  refine ⟨?_, ?_⟩
  · rcases j with _ | j'
    · exact Or.inl (by simpa using hj_eq.symm)
    · by_cases hjk : j' < k
      · rw [pow_succ', Equiv.Perm.mul_apply] at hj_eq
        have hk_le : k ≤ j' := Nat.sInf_le (s := {k : ℕ | (σ ^ k) target = x}) (σ.injective hj_eq)
        omega
      · exact Or.inr (by omega)
  · have hlt_ne : ∀ {a b : ℕ}, a < b → b ≤ k → (σ ^ a) target = (σ ^ b) target → False :=
      fun {a b} hab hbk heq ↦ by
        have h1 := congrArg (σ ^ (k - b)) heq
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add,
          Nat.sub_add_cancel hbk, hk_eq] at h1
        have hk_le : k ≤ k - b + a := Nat.sInf_le (s := {k : ℕ | (σ ^ k) target = x}) h1; omega
    let f : Fin (k + 1) → α := fun i ↦ (σ ^ i.val) target
    have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_ne hlt (by omega) heq
      · exact hlt_ne hgt (by omega) heq.symm
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard; omega

/-! ### Section 6: Uniform `11 * n^2` Token Grid and Polynomial-Time Planarity Verifier -/

private lemma div_mod_stride {B N b i : ℕ} (hb : b < B) (hi : i < N) :
    b * N + i < B * N ∧ (b * N + i) / N = b ∧ (b * N + i) % N = i := by
  have hN : 0 < N := by omega
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right i b hN, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

private def tokField (w : List Bool) (N b idx : ℕ) : ℕ := nthUnaryToken w (b * N + idx)

private noncomputable def verifyPlanarLarge (I : SimpleGraph.FinGraph) (w : List Bool) : Bool :=
  let n := I.1; let N := n * n; let adj := SimpleGraph.encodeFinGraph I; let F := tokField w N 0 0
  let cNoLoop := (List.range n).all fun u ↦ decide (tokField w N 6 (u * n + u) = 0)
  let cGraph := (List.range N).all fun k ↦ let u := k / n; let v := k % n
    decide (tokField w N 6 (u * n + v) ≤ 1) &&
      decide (tokField w N 6 (u * n + v) = tokField w N 6 (v * n + u)) &&
      (!(adj.getD (u * n + v) false) || decide (tokField w N 6 (u * n + v) = 1))
  let cTree := (List.range n).all fun u ↦ let p := tokField w N 1 u
    decide (u = 0) || (decide (p < n) && decide (tokField w N 6 (u * n + p) = 1) &&
      decide (tokField w N 2 p < tokField w N 2 u))
  let cBase := (List.range n).all fun u ↦
    let b := tokField w N 3 u; decide (b < n) && decide (tokField w N 6 (u * n + b) = 1)
  let cRotClosed := (List.range N).all fun k ↦
    let u := k / n; let v := k % n; let nx := tokField w N 7 (u * n + v)
    !(decide (tokField w N 6 (u * n + v) = 1)) ||
      (decide (nx < n) && decide (tokField w N 6 (u * n + nx) = 1))
  let cRotInj := (List.range (N * n)).all fun q ↦
    let u := (q / n) / n; let v₁ := (q / n) % n; let v₂ := q % n
    !(decide (tokField w N 6 (u * n + v₁) = 1) && decide (tokField w N 6 (u * n + v₂) = 1) &&
      decide (tokField w N 7 (u * n + v₁) = tokField w N 7 (u * n + v₂))) || decide (v₁ = v₂)
  let cRotCyc := (List.range N).all fun k ↦
    let u := k / n; let v := k % n; let nx := tokField w N 7 (u * n + v)
    !(decide (tokField w N 6 (u * n + v) = 1)) || (decide (nx = tokField w N 3 u) ||
      decide (tokField w N 8 (u * n + v) < tokField w N 8 (u * n + nx)))
  let cFaceRoot := (List.range F).all fun f ↦ let ru := tokField w N 4 f; let rv := tokField w N 5 f
    decide (ru < n) && decide (rv < n) && decide (tokField w N 6 (ru * n + rv) = 1) &&
      decide (tokField w N 9 (ru * n + rv) = f)
  let cFaceInv := (List.range N).all fun k ↦
    let u := k / n; let v := k % n; let nx := tokField w N 7 (u * n + v)
    !(decide (tokField w N 6 (u * n + v) = 1)) || (decide (tokField w N 9 (u * n + v) < F) &&
      decide (tokField w N 9 (nx * n + u) = tokField w N 9 (u * n + v)))
  let cFaceCyc := (List.range N).all fun k ↦
    let u := k / n; let v := k % n; let nx := tokField w N 7 (u * n + v)
    let f := tokField w N 9 (u * n + v)
    !(decide (tokField w N 6 (u * n + v) = 1)) ||
      ((decide (nx = tokField w N 4 f) && decide (u = tokField w N 5 f)) ||
        decide (tokField w N 10 (u * n + v) < tokField w N 10 (nx * n + u)))
  let numDarts := ((List.range N).filter fun k ↦
    decide (tokField w N 6 ((k / n) * n + k % n) = 1)).length
  cNoLoop && cGraph && cTree && cBase && cRotClosed && cRotInj && cRotCyc &&
    decide (F ≤ N) && cFaceRoot && cFaceInv && cFaceCyc && decide (2 * n + 2 * F = numDarts + 4)

private noncomputable def verifyPlanarGraph (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  decide (p.1.1 ≤ 4) || verifyPlanarLarge p.1 p.2

private lemma computableInPolyTime_verifyPlanarGraph :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph id) encodeBool
      verifyPlanarGraph := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  have hI0 := computableInPolyTime_fst SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hw0 := computableInPolyTime_snd SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hn0 := hI0.comp computableInPolyTime_finGraph_n
  have hN0 := pmul hn0 hn0; have hn3_0 := pmul hN0 hn0
  have hF0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ tokField p.2 (p.1.1 * p.1.1) 0 0) :=
    ((hw0.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun _ ↦ by
      simp [tokField]
  have hp01 := computableInPolyTime_fst enc0 unaryUnit
  have hk1 := computableInPolyTime_snd enc0 unaryUnit
  have hI1 := hp01.comp hI0; have hw1 := hp01.comp hw0
  have hn1 := hp01.comp hn0; have hN1 := hp01.comp hN0; have hF1 := hp01.comp hF0
  have pfield (b : ℕ) {idx : (SimpleGraph.FinGraph × List Bool) × ℕ → ℕ}
      (hidx : ComputableInPolyTime enc1 unaryUnit idx) :
      ComputableInPolyTime enc1 unaryUnit (fun q ↦ tokField q.1.2 (q.1.1.1 * q.1.1.1) b (idx q)) :=
    (hw1.prodMk (padd (pmul (pconst b) hN1) hidx)).comp computableInPolyTime_nthUnaryToken
  have ppair {u v : (SimpleGraph.FinGraph × List Bool) × ℕ → ℕ}
      (hu : ComputableInPolyTime enc1 unaryUnit u) (hv : ComputableInPolyTime enc1 unaryUnit v) :
      ComputableInPolyTime enc1 unaryUnit (fun q ↦ u q * q.1.1.1 + v q) := padd (pmul hu hn1) hv
  have hu2 := (hk1.prodMk hn1).comp computableInPolyTime_div_unary
  have hv2 := (hk1.prodMk hn1).comp computableInPolyTime_mod_unary
  have huv := ppair hu2 hv2; have hvu := ppair hv2 hu2
  have hnx := pfield 7 huv; have hunx := ppair hu2 hnx; have hnxu := ppair hnx hu2
  have hfid := pfield 9 huv
  have hu3 := (hu2.prodMk hn1).comp computableInPolyTime_div_unary
  have hv3_1 := (hu2.prodMk hn1).comp computableInPolyTime_mod_unary
  have hcGraph := hN0.forall_lt
    (((ple (pfield 6 huv) (pconst 1)).and (peq (pfield 6 huv) (pfield 6 hvu))).and
      ((((hI1.comp computableInPolyTime_finGraph_bits).prodMk huv).comp
        computableInPolyTime_list_getD).not.or (peq (pfield 6 huv) (pconst 1))))
  have hcTree := hn0.forall_lt ((peq hk1 (pconst 0)).or
    (((plt (pfield 1 hk1) hn1).and (peq (pfield 6 (ppair hk1 (pfield 1 hk1))) (pconst 1))).and
      (plt (pfield 2 (pfield 1 hk1)) (pfield 2 hk1))))
  have hcRotInj := hn3_0.forall_lt
    ((((peq (pfield 6 (ppair hu3 hv3_1)) (pconst 1)).and
        (peq (pfield 6 (ppair hu3 hv2)) (pconst 1))).and
      (peq (pfield 7 (ppair hu3 hv3_1)) (pfield 7 (ppair hu3 hv2)))).not.or (peq hv3_1 hv2))
  have hcFaceRoot := hF0.forall_lt
    ((((plt (pfield 4 hk1) hn1).and (plt (pfield 5 hk1) hn1)).and
      (peq (pfield 6 (ppair (pfield 4 hk1) (pfield 5 hk1))) (pconst 1))).and
        (peq (pfield 9 (ppair (pfield 4 hk1) (pfield 5 hk1))) hk1))
  have hcFaceCyc := hN0.forall_lt ((peq (pfield 6 huv) (pconst 1)).not.or
    (((peq hnx (pfield 4 hfid)).and (peq hu2 (pfield 5 hfid))).or
      (plt (pfield 10 huv) (pfield 10 hnxu))))
  have hcEuler := peq (padd (pmul (pconst 2) hn0) (pmul (pconst 2) hF0))
    (padd (hN0.count_lt (peq (pfield 6 huv) (pconst 1))) (pconst 4))
  exact ((ple hn0 (pconst 4)).or
    ((((((((((((hn0.forall_lt (peq (pfield 6 (ppair hk1 hk1)) (pconst 0))).and hcGraph).and
      hcTree).and (hn0.forall_lt ((plt (pfield 3 hk1) hn1).and
        (peq (pfield 6 (ppair hk1 (pfield 3 hk1))) (pconst 1))))).and
      (hN0.forall_lt ((peq (pfield 6 huv) (pconst 1)).not.or
        ((plt hnx hn1).and (peq (pfield 6 hunx) (pconst 1)))))).and hcRotInj).and
      (hN0.forall_lt ((peq (pfield 6 huv) (pconst 1)).not.or
        ((peq hnx (pfield 3 hu2)).or (plt (pfield 8 huv) (pfield 8 hunx)))))).and
      (ple hF0 hN0)).and hcFaceRoot).and
      (hN0.forall_lt ((peq (pfield 6 huv) (pconst 1)).not.or
        ((plt hfid hF1).and (peq (pfield 9 hnxu) hfid))))).and hcFaceCyc).and hcEuler)).of_eq
    fun _ ↦ rfl

/-! ### Section 7: Soundness of `verifyPlanarLarge` -/

private lemma numDarts_eq_natCard_dart {n : ℕ} (hn : 0 < n) (M : SimpleGraph (Fin n))
    {madj : ℕ → ℕ} (hmadj : ∀ x y : Fin n, M.Adj x y ↔ madj (x.val * n + y.val) = 1) :
    ((List.range (n * n)).filter fun k ↦ decide (madj ((k / n) * n + k % n) = 1)).length =
      Nat.card M.Dart := by
  classical
  have hk_id : ∀ k : ℕ, (k / n) * n + k % n = k := fun k ↦ by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k n
  let e : M.Dart ≃ {k : Fin (n * n) // madj k.val = 1} :=
    { toFun := fun d ↦ ⟨⟨d.fst.val * n + d.snd.val, (div_mod_stride d.fst.isLt d.snd.isLt).1⟩,
        (hmadj d.fst d.snd).mp d.adj⟩
      invFun := fun k ↦
        ⟨(⟨k.val.val / n, Nat.div_lt_of_lt_mul k.val.isLt⟩, ⟨k.val.val % n, Nat.mod_lt _ hn⟩),
          (hmadj _ _).mpr (by dsimp only; rw [hk_id]; exact k.property)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        have hp := div_mod_stride x.isLt y.isLt; ext <;> [exact hp.2.1; exact hp.2.2]
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (Fin.ext (hk_id k.val)) }
  rw [count_range_eq_card_filter, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext k; simp [hk_id k.val]

private lemma verifyPlanarLarge_sound {I : SimpleGraph.FinGraph} {w : List Bool}
    (hn : 5 ≤ I.1) (hV : verifyPlanarLarge I w = true) : I.2.IsTopologicallyPlanar := by
  classical
  rcases I with ⟨n, G⟩; dsimp only at hn ⊢
  have hn_pos : 0 < n := by omega
  set N := n * n
  simp only [verifyPlanarLarge, show n * n = N from rfl, Bool.and_eq_true] at hV
  rcases hV with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcNoLoop, hcGraph⟩, hcTree⟩, hcBase⟩, hcRotClosed⟩,
    hcRotInj⟩, hcRotCyc⟩, hcFaceBound⟩, hcFaceRoot⟩, hcFaceInv⟩, hcFaceCyc⟩, hcEuler⟩
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    at hcNoLoop hcGraph hcTree hcBase hcRotClosed hcRotInj hcRotCyc hcFaceBound hcFaceRoot
      hcFaceInv hcFaceCyc hcEuler
  have hpair_graph : ∀ {u v : ℕ}, u < n → v < n →
      tokField w N 6 (u * n + v) ≤ 1 ∧
        tokField w N 6 (u * n + v) = tokField w N 6 (v * n + u) ∧
        ((SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u * n + v) false = true →
          tokField w N 6 (u * n + v) = 1) := fun {u v} hu hv ↦ by
    have hp := div_mod_stride hu hv; have h := hcGraph (u * n + v) hp.1
    rw [hp.2.1, hp.2.2] at h
    exact ⟨h.1.1, h.1.2, fun hbit ↦ h.2.resolve_left (by rw [hbit]; decide)⟩
  let M : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ tokField w N 6 (x.val * n + y.val) = 1
      symm := ⟨fun x y hxy ↦ (hpair_graph x.isLt y.isLt).2.1.symm.trans hxy⟩
      loopless := ⟨fun x hx ↦ by rw [hcNoLoop x.val x.isLt] at hx; cases hx⟩ }
  have hGM : G ≤ M := fun x y hxy ↦ (hpair_graph x.isLt y.isLt).2.2
    (by rw [encodeFinGraph_getD_eq ⟨n, G⟩ x y, decide_eq_true_eq]; exact hxy)
  let z₀ : Fin n := ⟨0, hn_pos⟩
  have hreach0 : ∀ (m : ℕ) (u : Fin n), tokField w N 2 u.val = m → M.Reachable z₀ u := fun m ↦
    Nat.strongRecOn m fun m ih u hdep ↦
      (hcTree u.val u.isLt).elim (fun hu0 ↦ by rw [show u = z₀ from Fin.ext hu0])
        fun ⟨⟨hpar_lt, hpar_adj⟩, hpar_dep⟩ ↦
          (ih _ (hdep ▸ hpar_dep) ⟨tokField w N 1 u.val, hpar_lt⟩ rfl).trans
            (show M.Adj u ⟨_, hpar_lt⟩ from hpar_adj).symm.reachable
  have hconn : M.Connected :=
    { preconnected := fun x y ↦ (hreach0 _ x rfl).symm.trans (hreach0 _ y rfl), nonempty := ⟨z₀⟩ }
  let baseDart : Fin n → M.Dart := fun u ↦
    ⟨(u, ⟨tokField w N 3 u.val, (hcBase u.val u.isLt).1⟩), (hcBase u.val u.isLt).2⟩
  have hnoiso : ∀ u : Fin n, ∃ v : Fin n, M.Adj u v := fun u ↦ ⟨(baseDart u).snd, (baseDart u).adj⟩
  have of_dart_all (Q : ℕ → ℕ → Prop)
      (h : ∀ k < N, ¬tokField w N 6 ((k / n) * n + k % n) = 1 ∨ Q (k / n) (k % n))
      (d : M.Dart) : Q d.fst.val d.snd.val := by
    have hp := div_mod_stride d.fst.isLt d.snd.isLt; have hk := h (d.fst.val * n + d.snd.val) hp.1
    rw [hp.2.1, hp.2.2] at hk; exact hk.resolve_left (not_not.mpr d.adj)
  have hd_rot := of_dart_all (fun u v ↦ tokField w N 7 (u * n + v) < n ∧
    tokField w N 6 (u * n + tokField w N 7 (u * n + v)) = 1) hcRotClosed
  let rotFun : M.Dart → M.Dart := fun d ↦
    ⟨(d.fst, ⟨tokField w N 7 (d.fst.val * n + d.snd.val), (hd_rot d).1⟩), (hd_rot d).2⟩
  have hrot_inj : Function.Injective rotFun := fun d₁ d₂ heq ↦ by
    have hfst : (rotFun d₁).fst = (rotFun d₂).fst := congrArg (fun d : M.Dart ↦ d.fst) heq
    have hsnd : (rotFun d₁).snd.val = (rotFun d₂).snd.val :=
        congrArg (fun d : M.Dart ↦ d.snd.val) heq
    dsimp only [rotFun] at hfst hsnd; rw [hfst] at hsnd
    have hp1 := div_mod_stride d₂.fst.isLt d₁.snd.isLt; have hp2 := div_mod_stride hp1.1 d₂.snd.isLt
    have hq := hcRotInj ((d₂.fst.val * n + d₁.snd.val) * n + d₂.snd.val) hp2.1
    rw [hp2.2.1, hp2.2.2, hp1.2.1, hp1.2.2] at hq
    have ha1 : tokField w N 6 (d₂.fst.val * n + d₁.snd.val) = 1 := hfst ▸ d₁.adj
    have ha2 : tokField w N 6 (d₂.fst.val * n + d₂.snd.val) = 1 := d₂.adj
    ext <;> [exact congrArg Fin.val hfst; exact hq.resolve_left (by simp [ha1, ha2, hsnd])]
  let rot : Equiv.Perm M.Dart :=
    Equiv.ofBijective rotFun (Finite.injective_iff_bijective.mp hrot_inj)
  have hrot_apply : ∀ d : M.Dart, rot d = rotFun d := Equiv.ofBijective_apply _ _
  have hrot_fst : ∀ d : M.Dart, (rot d).fst = d.fst := fun d ↦ by rw [hrot_apply]
  have hrot_sc_base : ∀ (u : Fin n) (d : M.Dart), d.fst = u → rot.SameCycle d (baseDart u) := by
    intro u d hdu
    refine sameCycle_of_rank_step rot (baseDart u)
      (fun x ↦ tokField w N 8 (x.fst.val * n + x.snd.val))
      (S := {x : M.Dart | x.fst = u}) (fun x hx ↦ (hrot_fst x).trans hx) (fun x hx ↦ ?_) hdu
    rcases of_dart_all (fun u v ↦ tokField w N 7 (u * n + v) = tokField w N 3 u ∨
      tokField w N 8 (u * n + v) < tokField w N 8 (u * n + tokField w N 7 (u * n + v)))
      hcRotCyc x with hEq | hlt
    · left; ext
      · rw [hrot_fst]; exact congrArg Fin.val hx
      · change (rotFun x).snd.val = tokField w N 3 u.val
        dsimp only [rotFun]; rw [hEq, congrArg Fin.val hx]
    · right; rw [hrot_apply]; exact hlt
  have hrot_sameCycle : ∀ d₁ d₂ : M.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ :=
    fun d₁ d₂ hfst ↦ (hrot_sc_base d₁.fst d₁ rfl).trans (hrot_sc_base d₁.fst d₂ hfst.symm).symm
  set F := tokField w N 0 0
  set φ : Equiv.Perm M.Dart := SimpleGraph.dartRev M * rot
  have hφ_fst : ∀ d : M.Dart, (φ d).fst.val = tokField w N 7 (d.fst.val * n + d.snd.val) :=
      fun d ↦ by
    change (rot d).snd.val = _; rw [hrot_apply]
  have hφ_snd : ∀ d : M.Dart, (φ d).snd = d.fst := fun d ↦ hrot_fst d
  have hd_fid := of_dart_all (fun u v ↦ tokField w N 9 (u * n + v) < F ∧
    tokField w N 9 (tokField w N 7 (u * n + v) * n + u) = tokField w N 9 (u * n + v)) hcFaceInv
  let faceId : M.Dart → Fin F := fun d ↦ ⟨tokField w N 9 (d.fst.val * n + d.snd.val), (hd_fid d).1⟩
  have hfaceId_φ : ∀ d : M.Dart, faceId (φ d) = faceId d := fun d ↦ Fin.ext (by
    change tokField w N 9 ((φ d).fst.val * n + (φ d).snd.val) =
        _; rw [hφ_fst, hφ_snd, (hd_fid d).2])
  let rootDart : Fin F → M.Dart := fun f ↦
    have hr := hcFaceRoot f.val f.isLt
    ⟨(⟨tokField w N 4 f.val, hr.1.1.1⟩, ⟨tokField w N 5 f.val, hr.1.1.2⟩), hr.1.2⟩
  have hφ_sc_root : ∀ (f : Fin F) (d : M.Dart), faceId d = f → φ.SameCycle d (rootDart f) := by
    intro f d hdf
    refine sameCycle_of_rank_step φ (rootDart f)
      (fun x ↦ tokField w N 10 (x.fst.val * n + x.snd.val))
      (S := {x : M.Dart | faceId x = f}) (fun x hx ↦ (hfaceId_φ x).trans hx) (fun x hx ↦ ?_) hdf
    have hc := of_dart_all (fun u v ↦
      (tokField w N 7 (u * n + v) = tokField w N 4 (tokField w N 9 (u * n + v)) ∧
        u = tokField w N 5 (tokField w N 9 (u * n + v))) ∨
      tokField w N 10 (u * n + v) < tokField w N 10 (tokField w N 7 (u * n + v) * n + u))
      hcFaceCyc x
    rw [show tokField w N 9 (x.fst.val * n + x.snd.val) = f.val from congrArg Fin.val hx] at hc
    rcases hc with ⟨hru, hrv⟩ | hlt
    · left; ext <;> [rw [hφ_fst]; rw [hφ_snd]] <;> assumption
    · right; rw [hφ_fst, hφ_snd]; exact hlt
  have horb_φ := orbitCount_eq_of_section φ faceId rootDart hfaceId_φ hφ_sc_root
    fun f ↦ Fin.ext (hcFaceRoot f.val f.isLt).2
  have horb_rot := orbitCount_eq_of_section rot (fun d ↦ d.fst) baseDart hrot_fst hrot_sc_base
    fun _ ↦ rfl
  have horb_rev := (SimpleGraph.dartRev_isPerfectMatching M).two_mul_orbitCount
  rw [numDarts_eq_natCard_dart hn_pos M fun _ _ ↦ Iff.rfl] at hcEuler
  let P : SimpleGraph.PlanarRotation M :=
    { rot := rot, fst_rot := hrot_fst, sameCycle_of_fst_eq := hrot_sameCycle
      euler_eq_two := by
        change (TauCeti.orbitCount rot : ℤ) + TauCeti.orbitCount (SimpleGraph.dartRev M) +
          TauCeti.orbitCount φ = (Nat.card M.Dart : ℤ) + 2
        rw [horb_rot, horb_φ]; omega }
  exact (isTopologicallyPlanar_fin_iff_exists_planarRotation hn G).mpr
    ⟨M, hGM, hconn, hnoiso, ⟨P⟩⟩

/-! ### Section 8: Certificate Construction and `planarFinGraphLanguage_inNP` -/

private lemma exists_encoded_grid (N : ℕ) (slot : ℕ → ℕ → ℕ) :
    ∃ w : List Bool, w.length ≤ 11 * N * (N + 1) ∧
      ∀ {b idx}, b < 11 → idx < N → slot b idx ≤ N → tokField w N b idx = slot b idx := by
  let ts : List ℕ := (List.range (11 * N)).map fun r ↦ min (slot (r / N) (r % N)) N
  refine ⟨ts.flatMap encodeUnaryNat, ?_, fun {b idx} hb hidx hle ↦ ?_⟩
  · rw [show 11 * N = ts.length by simp [ts]]
    refine length_flatMap_encodeUnaryNat_le ts N fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.min_le_right _ _
  · have hp := div_mod_stride hb hidx
    rw [tokField, nthUnaryToken_flatMap_encodeUnaryNat,
      List.getD_eq_getElem _ _ (by simp [ts, hp.1])]
    simp [ts, hp.2.1, hp.2.2, Nat.min_eq_left hle]

private lemma exists_planarCert_of_isTopologicallyPlanar (n : ℕ) (G : SimpleGraph (Fin n))
    (hn : 5 ≤ n) (hG : G.IsTopologicallyPlanar) :
    ∃ w : List Bool,
      w.length ≤ 11 * (n * n) * (n * n + 1) ∧ verifyPlanarLarge ⟨n, G⟩ w = true := by
  classical
  have hn_pos : 0 < n := by omega
  set N := n * n; have hN_pos : 0 < N := Nat.mul_pos hn_pos hn_pos
  have hn_le_N : n ≤ N := Nat.le_mul_self n
  obtain ⟨M, hGM, hconn, hnoiso, ⟨P⟩⟩ :=
    (isTopologicallyPlanar_fin_iff_exists_planarRotation hn G).mp hG
  let z₀ : Fin n := ⟨0, hn_pos⟩
  let depFin : Fin n → ℕ := fun x ↦ sInf {d : ℕ | ∃ p : M.Walk z₀ x, p.length = d}
  have hex_walk (x : Fin n) : ({d : ℕ | ∃ p : M.Walk z₀ x, p.length = d}).Nonempty :=
    ⟨(hconn z₀ x).some.length, (hconn z₀ x).some, rfl⟩
  have hdep_lt (x : Fin n) : depFin x < n := by
    let q := (hconn z₀ x).some.toPath; have hle : depFin x ≤ q.val.length :=
        Nat.sInf_le ⟨q.val, rfl⟩
    have hsup := q.property.support_nodup.length_le_card
    rw [q.val.length_support, Fintype.card_fin] at hsup; omega
  have hpar_step (x : Fin n) (hx0 : x ≠ z₀) : ∃ y : Fin n, M.Adj x y ∧ depFin y < depFin x := by
    obtain ⟨p, hp_len⟩ := Nat.sInf_mem (hex_walk x)
    have hrev_len : p.reverse.length = depFin x := by rw [SimpleGraph.Walk.length_reverse, hp_len]
    revert hrev_len; cases p.reverse with
    | nil => exact fun _ ↦ (hx0 rfl).elim
    | @cons _ y _ hxy r =>
      intro hl; rw [SimpleGraph.Walk.length_cons, ← SimpleGraph.Walk.length_reverse] at hl
      have hy_le : depFin y ≤ r.reverse.length := Nat.sInf_le ⟨r.reverse, rfl⟩
      exact ⟨y, hxy, by omega⟩
  let parFin : Fin n → Fin n := fun x ↦ if hx : x = z₀ then z₀ else (hpar_step x hx).choose
  let baseDart : Fin n → M.Dart := fun u ↦ ⟨(u, (hnoiso u).choose), (hnoiso u).choose_spec⟩
  have hcard_dart : Nat.card M.Dart ≤ N := by
    rw [Nat.card_eq_fintype_card]; let f : M.Dart → Fin n × Fin n := fun d ↦ (d.fst, d.snd)
    have hinj : Function.Injective f := fun d₁ d₂ h ↦ by
      ext <;> [exact congrArg (fun p : Fin n × Fin n ↦ p.1.val) h;
        exact congrArg (fun p : Fin n × Fin n ↦ p.2.val) h]
    simpa [N, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  let vrkDart : M.Dart → ℕ := fun d ↦ cycleIdx P.rot (baseDart d.fst) d
  have hvrk_prop (d : M.Dart) :
      (P.rot d = baseDart d.fst ∨ vrkDart d < vrkDart (P.rot d)) ∧ vrkDart d < N := by
    have h := cycleIdx_step_and_lt P.rot (baseDart d.fst)
      (P.sameCycle_of_fst_eq (baseDart d.fst) d rfl)
    have heq_vrk : vrkDart (P.rot d) = cycleIdx P.rot (baseDart d.fst) (P.rot d) := by
      dsimp only [vrkDart]; rw [P.fst_rot]
    rw [← heq_vrk] at h; exact ⟨h.1, h.2.trans_le hcard_dart⟩
  let φ := P.facePerm; let Q := Quotient (Equiv.Perm.SameCycle.setoid φ)
  let F := TauCeti.orbitCount φ; have hφ_fst (d : M.Dart) : (φ d).fst = (P.rot d).snd := rfl
  have hφ_snd (d : M.Dart) : (φ d).snd = d.fst := P.fst_rot d
  have hQ_card : Fintype.card Q = F :=
    (TauCeti.orbitCount_def φ).trans Nat.card_eq_fintype_card |>.symm
  have hF_le : F ≤ N := by
    rw [← hQ_card]; refine (Fintype.card_le_of_injective Quotient.out Quotient.out_injective).trans
      (by rwa [← Nat.card_eq_fintype_card])
  let eQ : Q ≃ Fin F := (Fintype.equivFin Q).trans (finCongr hQ_card)
  let rootDart (f : Fin F) : M.Dart := Quotient.out (eQ.symm f); let fidDart (d : M.Dart) := eQ ⟦d⟧
  have hfid_root (f : Fin F) : fidDart (rootDart f) = f := by
    dsimp only [fidDart, rootDart]; rw [Quotient.out_eq, eQ.apply_symm_apply]
  have hfid_φ (d : M.Dart) : fidDart (φ d) = fidDart d := by
    dsimp only [fidDart]; congr 1; exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
  let frkDart : M.Dart → ℕ := fun d ↦ cycleIdx φ (rootDart (fidDart d)) d
  have hfrk_prop (d : M.Dart) :
      (φ d = rootDart (fidDart d) ∨ frkDart d < frkDart (φ d)) ∧ frkDart d < N := by
    have hq_eq : (⟦rootDart (fidDart d)⟧ : Q) = ⟦d⟧ := by
      dsimp only [rootDart, fidDart]; rw [Quotient.out_eq, eQ.symm_apply_apply]
    have h := cycleIdx_step_and_lt φ (rootDart (fidDart d)) (Quotient.exact hq_eq)
    have heq_frk : frkDart (φ d) = cycleIdx φ (rootDart (fidDart d)) (φ d) := by
      dsimp only [frkDart]; rw [hfid_φ]
    rw [← heq_frk] at h; exact ⟨h.1, h.2.trans_le hcard_dart⟩
  let withDart : (M.Dart → ℕ) → ℕ → ℕ := fun fn idx ↦
    if h : idx / n < n ∧ idx % n < n then
      if ha : M.Adj ⟨idx / n, h.1⟩ ⟨idx % n, h.2⟩ then fn ⟨(⟨idx / n, h.1⟩, ⟨idx % n, h.2⟩), ha⟩
      else 0 else 0
  have hwd (fn : M.Dart → ℕ) (d : M.Dart) : withDart fn (d.fst.val * n + d.snd.val) = fn d := by
    rcases d with ⟨⟨x, y⟩, hadj⟩; have hp := div_mod_stride x.isLt y.isLt
    dsimp only [withDart]; simp [hp.2.1, hp.2.2, x.isLt, y.isLt, hadj]
  let slot : ℕ → ℕ → ℕ := fun b idx ↦ match b with
    | 0 => F | 1 => if h : idx < n then (parFin ⟨idx, h⟩).val else 0
    | 2 => if h : idx < n then depFin ⟨idx, h⟩ else 0
    | 3 => if h : idx < n then (baseDart ⟨idx, h⟩).snd.val else 0
    | 4 => if h : idx < F then (rootDart ⟨idx, h⟩).fst.val else 0
    | 5 => if h : idx < F then (rootDart ⟨idx, h⟩).snd.val else 0
    | 6 => withDart (fun _ ↦ 1) idx | 7 => withDart (fun d ↦ (P.rot d).snd.val) idx
    | 8 => withDart vrkDart idx | 9 => withDart (fun d ↦ (fidDart d).val) idx
    | 10 => withDart frkDart idx | _ => 0
  obtain ⟨w, hw_len, hw_tok⟩ := exists_encoded_grid N slot
  have hF_tok : tokField w N 0 0 = F := hw_tok (by omega) hN_pos hF_le
  have htok_eq {b idx val : ℕ} (hb : b < 11) (hi : idx < N) (hs : slot b idx = val)
      (hv : val ≤ N) : tokField w N b idx = val := (hw_tok hb hi (hs ▸ hv)).trans hs
  have hpar_tok (x : Fin n) : tokField w N 1 x.val = (parFin x).val :=
    htok_eq (by omega) (x.isLt.trans_le hn_le_N) (by simp [slot, x.isLt])
        ((parFin x).isLt.le.trans hn_le_N)
  have hdep_tok (x : Fin n) : tokField w N 2 x.val = depFin x :=
    htok_eq (by omega) (x.isLt.trans_le hn_le_N) (by simp [slot, x.isLt])
        ((hdep_lt x).le.trans hn_le_N)
  have hbase_tok (x : Fin n) : tokField w N 3 x.val = (baseDart x).snd.val :=
    htok_eq (by omega) (x.isLt.trans_le hn_le_N) (by simp [slot, x.isLt])
      ((baseDart x).snd.isLt.le.trans hn_le_N)
  have hru_tok (f : Fin F) : tokField w N 4 f.val = (rootDart f).fst.val :=
    htok_eq (by omega) (f.isLt.trans_le hF_le) (by simp [slot, f.isLt])
      ((rootDart f).fst.isLt.le.trans hn_le_N)
  have hrv_tok (f : Fin F) : tokField w N 5 f.val = (rootDart f).snd.val :=
    htok_eq (by omega) (f.isLt.trans_le hF_le) (by simp [slot, f.isLt])
      ((rootDart f).snd.isLt.le.trans hn_le_N)
  have hmadj_eq (x y : Fin n) : tokField w N 6 (x.val * n + y.val) =
      if M.Adj x y then 1 else 0 := by
    have hp := div_mod_stride x.isLt y.isLt
    refine htok_eq (by omega) hp.1 ?_ (by split_ifs <;> omega)
    dsimp only [slot, withDart]; rw [hp.2.1, hp.2.2]
    by_cases ha : M.Adj x y <;> simp [x.isLt, y.isLt, ha]
  have hmadj_iff (x y : Fin n) : M.Adj x y ↔ tokField w N 6 (x.val * n + y.val) = 1 := by
    rw [hmadj_eq]; by_cases ha : M.Adj x y <;> simp [ha]
  have hmadj_le {u v : ℕ} (hu : u < n) (hv : v < n) : tokField w N 6 (u * n + v) ≤ 1 := by
    rw [hmadj_eq ⟨u, hu⟩ ⟨v, hv⟩]; split_ifs <;> omega
  have hd_toks (d : M.Dart) :
      tokField w N 7 (d.fst.val * n + d.snd.val) = (P.rot d).snd.val ∧
      tokField w N 8 (d.fst.val * n + d.snd.val) = vrkDart d ∧
      tokField w N 9 (d.fst.val * n + d.snd.val) = (fidDart d).val ∧
      tokField w N 10 (d.fst.val * n + d.snd.val) = frkDart d := by
    have hi := (div_mod_stride d.fst.isLt d.snd.isLt).1
    exact ⟨htok_eq (by omega) hi (hwd (fun d ↦ (P.rot d).snd.val) d)
        ((P.rot d).snd.isLt.le.trans hn_le_N),
      htok_eq (by omega) hi (hwd vrkDart d) (hvrk_prop d).2.le,
      htok_eq (by omega) hi (hwd (fun d ↦ (fidDart d).val) d) ((fidDart d).isLt.le.trans hF_le),
      htok_eq (by omega) hi (hwd frkDart d) (hfrk_prop d).2.le⟩
  have dart_all (R : ℕ → ℕ → Prop) (hR : ∀ d : M.Dart, R d.fst.val d.snd.val) :
      ∀ k < N, ¬tokField w N 6 ((k / n) * n + k % n) = 1 ∨ R (k / n) (k % n) := fun k hk ↦
    if ha : tokField w N 6 ((k / n) * n + k % n) = 1 then
      Or.inr (hR ⟨(⟨k / n, Nat.div_lt_of_lt_mul hk⟩, ⟨k % n, Nat.mod_lt k hn_pos⟩),
        (hmadj_iff _ _).mpr ha⟩)
    else Or.inl ha
  refine ⟨w, hw_len, ?_⟩
  simp only [verifyPlanarLarge, show n * n = N from rfl, hF_tok, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hF_le⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro u hu; rw [hmadj_eq ⟨u, hu⟩ ⟨u, hu⟩]; simp
  · intro k hk
    let x : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩; let y : Fin n := ⟨k % n, Nat.mod_lt k hn_pos⟩
    refine ⟨⟨hmadj_le x.isLt y.isLt, ?_⟩, ?_⟩
    · rw [hmadj_eq x y, hmadj_eq y x]; by_cases hxy : M.Adj x y
      · simp [hxy, hxy.symm]
      · have hyx : ¬M.Adj y x := fun h ↦ hxy h.symm; simp [hxy, hyx]
    · by_cases hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (x.val * n + y.val) false = true
      · rw [encodeFinGraph_getD_eq ⟨n, G⟩ x y, decide_eq_true_eq] at hbit
        exact Or.inr ((hmadj_iff x y).mp (hGM hbit))
      · exact Or.inl (Bool.eq_false_iff.mpr hbit)
  · intro u hu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right; let x : Fin n := ⟨u, hu⟩
      have hx0 : x ≠ z₀ := fun heq ↦ hu0 (congrArg Fin.val heq)
      have hspec : M.Adj x (parFin x) ∧ depFin (parFin x) < depFin x := by
        dsimp only [parFin]; simp only [hx0, ↓reduceDIte]; exact (hpar_step x hx0).choose_spec
      rw [hpar_tok x, hdep_tok x, hdep_tok (parFin x)]
      exact ⟨⟨(parFin x).isLt, (hmadj_iff x (parFin x)).mp hspec.1⟩, hspec.2⟩
  · intro u hu; rw [hbase_tok ⟨u, hu⟩]
    exact ⟨(baseDart ⟨u, hu⟩).snd.isLt, (hmadj_iff ⟨u, hu⟩ _).mp (baseDart ⟨u, hu⟩).adj⟩
  · refine dart_all (fun u v ↦ tokField w N 7 (u * n + v) < n ∧
      tokField w N 6 (u * n + tokField w N 7 (u * n + v)) = 1) fun d ↦ ?_
    rw [(hd_toks d).1]
    have hrot_adj : M.Adj d.fst (P.rot d).snd := by have h := (P.rot d).adj; rwa [P.fst_rot d] at h
    exact ⟨(P.rot d).snd.isLt, (hmadj_iff _ _).mp hrot_adj⟩
  · intro q hq
    have hqn : q / n < N := (Nat.div_lt_iff_lt_mul hn_pos).mpr hq
    have hu := Nat.div_lt_of_lt_mul hqn; have hv₁ := Nat.mod_lt (q / n) hn_pos
    have hv₂ := Nat.mod_lt q hn_pos
    by_cases hcond : tokField w N 6 (((q / n) / n) * n + (q / n) % n) = 1 ∧
        tokField w N 6 (((q / n) / n) * n + q % n) = 1 ∧
        tokField w N 7 (((q / n) / n) * n + (q / n) % n) =
          tokField w N 7 (((q / n) / n) * n + q % n)
    · right; rcases hcond with ⟨ha1, ha2, hnx⟩
      let d₁ : M.Dart := ⟨(⟨(q / n) / n, hu⟩, ⟨(q / n) % n, hv₁⟩), (hmadj_iff _ _).mpr ha1⟩
      let d₂ : M.Dart := ⟨(⟨(q / n) / n, hu⟩, ⟨q % n, hv₂⟩), (hmadj_iff _ _).mpr ha2⟩
      rw [(hd_toks d₁).1, (hd_toks d₂).1] at hnx
      have hrot_eq : P.rot d₁ = P.rot d₂ := by ext <;> [rw [P.fst_rot, P.fst_rot]; exact hnx]
      exact congrArg (fun d : M.Dart ↦ d.snd.val) (P.rot.injective hrot_eq)
    · exact Or.inl (by simpa [Bool.and_eq_true] using hcond)
  · refine dart_all (fun u v ↦ tokField w N 7 (u * n + v) = tokField w N 3 u ∨
      tokField w N 8 (u * n + v) < tokField w N 8 (u * n + tokField w N 7 (u * n + v))) fun d ↦ ?_
    have hvrk_nxt : tokField w N 8 (d.fst.val * n + (P.rot d).snd.val) = vrkDart (P.rot d) := by
      have h := (hd_toks (P.rot d)).2.1; rwa [P.fst_rot] at h
    rw [(hd_toks d).1, (hd_toks d).2.1, hbase_tok d.fst, hvrk_nxt]
    exact (hvrk_prop d).1.imp (congrArg fun x : M.Dart ↦ x.snd.val) id
  · intro f hf; rw [hru_tok ⟨f, hf⟩, hrv_tok ⟨f, hf⟩]
    refine ⟨⟨⟨(rootDart ⟨f, hf⟩).fst.isLt, (rootDart ⟨f, hf⟩).snd.isLt⟩,
      (hmadj_iff _ _).mp (rootDart ⟨f, hf⟩).adj⟩, ?_⟩
    rw [(hd_toks (rootDart ⟨f, hf⟩)).2.2.1, hfid_root]
  · refine dart_all (fun u v ↦ tokField w N 9 (u * n + v) < F ∧
      tokField w N 9 (tokField w N 7 (u * n + v) * n + u) = tokField w N 9 (u * n + v)) fun d ↦ ?_
    have hfid_next : tokField w N 9 ((P.rot d).snd.val * n + d.fst.val) = (fidDart (φ d)).val := by
      have h := (hd_toks (φ d)).2.2.1; rw [hφ_fst, hφ_snd] at h; exact h
    rw [(hd_toks d).1, (hd_toks d).2.2.1, hfid_next, hfid_φ]; exact ⟨(fidDart d).isLt, rfl⟩
  · refine dart_all (fun u v ↦
      (tokField w N 7 (u * n + v) = tokField w N 4 (tokField w N 9 (u * n + v)) ∧
        u = tokField w N 5 (tokField w N 9 (u * n + v))) ∨
      tokField w N 10 (u * n + v) < tokField w N 10 (tokField w N 7 (u * n + v) * n + u))
      fun d ↦ ?_
    have hfrk_next : tokField w N 10 ((P.rot d).snd.val * n + d.fst.val) = frkDart (φ d) := by
      have h := (hd_toks (φ d)).2.2.2; rw [hφ_fst, hφ_snd] at h; exact h
    rw [(hd_toks d).1, (hd_toks d).2.2.1, (hd_toks d).2.2.2, hru_tok (fidDart d),
      hrv_tok (fidDart d), hfrk_next]
    rcases (hfrk_prop d).1 with hEq | hlt
    · left; have h1 := congrArg (fun x : M.Dart ↦ x.fst.val) hEq
      have h2 := congrArg (fun x : M.Dart ↦ x.snd.val) hEq
      rw [hφ_fst] at h1; rw [hφ_snd] at h2; exact ⟨h1, h2⟩
    · exact Or.inr hlt
  · rw [numDarts_eq_natCard_dart hn_pos M hmadj_iff]
    have horb_rot : TauCeti.orbitCount P.rot = n := by
      simpa [Fintype.card_fin] using P.orbitCount_rot_eq_card hnoiso
    have horb_rev := (SimpleGraph.dartRev_isPerfectMatching M).two_mul_orbitCount
    have heu := P.euler_eq_two
    change (TauCeti.orbitCount P.rot : ℤ) + TauCeti.orbitCount (SimpleGraph.dartRev M) +
      (F : ℤ) = (Nat.card M.Dart : ℤ) + 2 at heu
    rw [horb_rot] at heu; omega

/-- Unconditional standard Lean axioms $\mathrm{NP}$ membership of topological planarity recognition
  on finite
simple graphs under `SimpleGraph.encodeFinGraph`. -/
theorem planarFinGraphLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph planarFinGraphLanguage := by
  rw [inNP_iff]; refine ⟨Polynomial.C 11 * Polynomial.X * (Polynomial.X + Polynomial.C 1),
    verifyPlanarGraph, computableInPolyTime_verifyPlanarGraph, fun I ↦ ?_⟩
  rw [mem_planarFinGraphLanguage_iff, SimpleGraph.length_encodeFinGraph]; constructor
  · intro hG; by_cases hn4 : I.1 ≤ 4
    · exact ⟨[], by simp, by simp [verifyPlanarGraph, hn4]⟩
    · obtain ⟨w, hw_len, hw_ok⟩ := exists_planarCert_of_isTopologicallyPlanar I.1 I.2 (by omega) hG
      refine ⟨w, ?_, by simp [verifyPlanarGraph, hw_ok]⟩
      simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        using hw_len
  · rintro ⟨w, _, hV⟩; simp only [verifyPlanarGraph, Bool.or_eq_true, decide_eq_true_eq] at hV
    rcases hV with hn4 | hLarge
    · exact SimpleGraph.isTopologicallyPlanar_of_card_le_four I.2 (by rw [Nat.card_fin]; exact hn4)
    · exact if hn4 : I.1 ≤ 4 then
        SimpleGraph.isTopologicallyPlanar_of_card_le_four I.2 (by rw [Nat.card_fin]; exact hn4)
      else verifyPlanarLarge_sound (by omega) hLarge

end Computability
