module

public import PaperLib.Computability.Complexity.ThreeSAT
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Graph 3-Colorability: $\mathrm{NP}$-Membership and Unconditional $\mathrm{NP}$-Completeness

Formalizes canonical Graph 3-Colorability (`Computability.threeColorableLanguage`) over
`SimpleGraph.FinGraph` and `SimpleGraph.encodeFinGraph`, proves its membership in
`Computability.InNP`, constructs the classical polynomial-time Karp reduction
`Computability.threeSATToThreeColorable` from canonical 3-SAT (`Computability.threeSATLanguage`),
and deduces unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the
$\mathrm{P} = \mathrm{NP}$ collapse criterion under standard Lean axioms.

## Main declarations

- **Language & non-vacuity witnesses**: `Computability.threeColorableLanguage`,
  `Computability.threeColorableLanguage_def`, `Computability.mem_threeColorableLanguage_iff`,
  `Computability.triangleFinGraph`, `Computability.k4FinGraph`,
  `Computability.triangleFinGraph_mem_threeColorableLanguage`,
  `Computability.k4FinGraph_not_mem_threeColorableLanguage`,
  `Computability.exists_mem_and_not_mem_threeColorableLanguage`.
- **$\mathrm{NP}$ membership**: `Computability.threeColorableLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `Computability.threeSATToThreeColorable`,
  `Computability.threeSATToThreeColorable_def`, `Computability.threeSATToThreeColorable_mem_iff`,
  `Computability.computableInPolyTime_threeSATToThreeColorable`,
  `Computability.polyTimeManyOneReducible_threeSAT_threeColorable`,
  `Computability.threeColorableLanguage_isNPHard`,
  `Computability.threeColorableLanguage_isNPComplete`,
  `Computability.inP_threeColorableLanguage_iff_eq`,
  `Computability.threeSATToThreeColorable_satWitness_mem`,
  `Computability.threeSATToThreeColorable_unsatWitness_not_mem`.

## References

* Divya Padmanabhan, Selin Damla Ahipasaoglu, Arjun Ramachandra, Karthik Natarajan, *Extremal
  Probability Bounds in Combinatorial Optimization*, arXiv:2109.01591 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Graph 3-Colorability Language and Non-Vacuity Witnesses -/

/-- The canonical Graph 3-Colorability decision language over `SimpleGraph.FinGraph`: finite
simple graphs `I = ⟨n, G⟩` admitting a proper `Fin 3`-coloring (`G.Colorable 3`). -/
def threeColorableLanguage : Set SimpleGraph.FinGraph := {I | I.2.Colorable 3}

/-- Definitional unfolding of `Computability.threeColorableLanguage`. -/
lemma threeColorableLanguage_def :
    threeColorableLanguage = {I : SimpleGraph.FinGraph | I.2.Colorable 3} := rfl

/-- Membership characterization for `Computability.threeColorableLanguage`. -/
@[simp, grind =]
lemma mem_threeColorableLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ threeColorableLanguage ↔ I.2.Colorable 3 := Iff.rfl

/-- Concrete 3-colorable graph witness: the triangle $K_3 = \langle 3, \top \rangle$. -/
def triangleFinGraph : SimpleGraph.FinGraph := ⟨3, ⊤⟩

/-- Concrete non-3-colorable graph witness: the complete graph $K_4 = \langle 4, \top \rangle$. -/
def k4FinGraph : SimpleGraph.FinGraph := ⟨4, ⊤⟩

/-- `triangleFinGraph` belongs to `threeColorableLanguage`. -/
theorem triangleFinGraph_mem_threeColorableLanguage :
    triangleFinGraph ∈ threeColorableLanguage :=
  ⟨SimpleGraph.selfColoring ⊤⟩

/-- `k4FinGraph` does not belong to `threeColorableLanguage`. -/
theorem k4FinGraph_not_mem_threeColorableLanguage :
    k4FinGraph ∉ threeColorableLanguage := by
  intro hc
  have h4 := hc.card_le_of_pairwise_adj (id : Fin 4 → Fin 4) fun _ _ hij ↦ hij
  simp at h4

/-- Non-vacuity: `threeColorableLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_threeColorableLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ threeColorableLanguage ∧ I₂ ∉ threeColorableLanguage :=
  ⟨triangleFinGraph, k4FinGraph,
    triangleFinGraph_mem_threeColorableLanguage, k4FinGraph_not_mem_threeColorableLanguage⟩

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

private lemma encodeFinGraph_getElem (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I)[i.val * I.1 + j.val]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.val - (f a).length = k * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) i.val (by simp)
  have hdef := SimpleGraph.encodeFinGraph_def I
  simp only [hdef]
  rw [hres]
  simp [f]

private lemma getD_encodeFinGraph_eq (I : SimpleGraph.FinGraph) {k : ℕ}
    (hk : k < I.1 * I.1) :
    (SimpleGraph.encodeFinGraph I).getD k false = true ↔
      I.2.Adj ⟨k / I.1, Nat.div_lt_of_lt_mul hk⟩
        ⟨k % I.1, Nat.mod_lt k (Nat.pos_of_ne_zero (by rintro h; simp [h] at hk))⟩ := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk
  let i : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk⟩
  let j : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : i.val * I.1 + j.val = k := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hklen : k < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  have hg := encodeFinGraph_getElem I i j
  simp only [hmul] at hg
  dsimp only [i, j] at hg
  rw [hg]
  simp

private lemma getD_flatMap_two (n : ℕ) (g : ℕ → List Bool) (hg : ∀ u, (g u).length = 2)
    {u r : ℕ} (hu : u < n) (hr : r < 2) :
    ((List.range n).flatMap g).getD (2 * u + r) false = (g u).getD r false := by
  induction n with
  | zero => exact (Nat.not_lt_zero u hu).elim
  | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = 2 * n := by
      rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg a), List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hun : u < n
    · have hidx : 2 * u + r < ((List.range n).flatMap g).length := by rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
        ← List.getD_eq_getElem?_getD]
      exact ih hun
    · obtain rfl : u = n := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show 2 * u + r - 2 * u = r by omega, ← List.getD_eq_getElem?_getD]

/-! ### Section 3: $\mathrm{NP}$ Membership of Graph 3-Colorability -/

/-- Graph 3-colorability belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem threeColorableLanguage_inNP : InNP SimpleGraph.encodeFinGraph threeColorableLanguage := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    ((pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).comp
      computableInPolyTime_isqrt_unary).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hlenCheck := ple (pmul (pconst 2) hN)
    (hw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  have hcolCheck := hN.forall_lt
    ((pgetD (pfst.comp hw) (pmul (pconst 2) psnd)).and
      (pgetD (pfst.comp hw) (padd (pmul (pconst 2) psnd) (pconst 1)))).not
  have hnK : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hN
  have huK : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.2 / q.1.1.1) := pdiv psnd hnK
  have hvK : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.2 % q.1.1.1) := pmod psnd hnK
  have hwK : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp hw
  have hadjBit := pgetD (pfst.comp hG) psnd
  have b0u := pgetD hwK (pmul (pconst 2) huK)
  have b1u := pgetD hwK (padd (pmul (pconst 2) huK) (pconst 1))
  have b0v := pgetD hwK (pmul (pconst 2) hvK)
  have b1v := pgetD hwK (padd (pmul (pconst 2) hvK) (pconst 1))
  have hadjCheck := (pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).forall_lt
    (hadjBit.not.or ((b0u.beq_bool b0v).and (b1u.beq_bool b1v)).not)
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2, _,
    (hlenCheck.and hcolCheck).and hadjCheck, fun I ↦ ?_⟩
  simp only [mem_threeColorableLanguage_iff, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.or_eq_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨C⟩
    let g : ℕ → List Bool := fun u ↦
      if h : u < I.1 then [decide ((C ⟨u, h⟩).val = 2), decide ((C ⟨u, h⟩).val = 1)]
      else [false, false]
    have hg : ∀ u, (g u).length = 2 := fun u ↦ by by_cases h : u < I.1 <;> simp [g, h]
    let w := (List.range I.1).flatMap g
    have hwlen : w.length = 2 * I.1 := by
      simp only [w, List.length_flatMap, List.map_congr_left (fun u _ ↦ hg u),
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    have hwget : ∀ {u : ℕ} (hu : u < I.1),
        w.getD (2 * u) false = decide ((C ⟨u, hu⟩).val = 2) ∧
        w.getD (2 * u + 1) false = decide ((C ⟨u, hu⟩).val = 1) := fun {u} hu ↦ by
      have h0 := getD_flatMap_two I.1 g hg (r := 0) hu (by omega)
      have h1 := getD_flatMap_two I.1 g hg (r := 1) hu (by omega)
      simp only [add_zero] at h0
      rw [h0, h1]
      simp [g, hu]
    refine ⟨w, ?_, ⟨⟨by dsimp; omega, fun u hu ↦ ?_⟩, fun k hk ↦ ?_⟩⟩
    · rw [hwlen]
      rcases I.1 with _ | _ | m <;> nlinarith
    · dsimp only [Function.comp_apply]
      rw [(hwget hu).1, (hwget hu).2]
      by_cases h2 : (C ⟨u, hu⟩).val = 2 <;> simp [h2]
    · by_cases hbit : (SimpleGraph.encodeFinGraph I).getD k false = true
      · right
        have hadj := (getD_encodeFinGraph_eq I hk).mp hbit
        have hne : C ⟨k / I.1, Nat.div_lt_of_lt_mul hk⟩ ≠
            C ⟨k % I.1, Nat.mod_lt k (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk)⟩ :=
          C.valid hadj
        have hu_lt : k / I.1 < I.1 := Nat.div_lt_of_lt_mul hk
        have hv_lt : k % I.1 < I.1 :=
          Nat.mod_lt k (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk)
        rw [(hwget hu_lt).1, (hwget hu_lt).2, (hwget hv_lt).1, (hwget hv_lt).2]
        by_contra hpair
        push Not at hpair
        apply hne
        ext
        rcases hpair with ⟨h2, h1⟩
        have hc1 := (C ⟨k / I.1, hu_lt⟩).isLt
        have hc2 := (C ⟨k % I.1, hv_lt⟩).isLt
        have hd2 : ((C ⟨k / I.1, hu_lt⟩).val = 2) ↔ ((C ⟨k % I.1, hv_lt⟩).val = 2) := by
          simpa using congrArg (· = true) h2
        have hd1 : ((C ⟨k / I.1, hu_lt⟩).val = 1) ↔ ((C ⟨k % I.1, hv_lt⟩).val = 1) := by
          simpa using congrArg (· = true) h1
        omega
      · left; exact Bool.eq_false_iff.mpr hbit
  · rintro ⟨w, _, ⟨_, hcol⟩, hadj⟩
    let colVal (u : Fin I.1) : ℕ :=
      (if w.getD (2 * u.val) false then 2 else 0) + (if w.getD (2 * u.val + 1) false then 1 else 0)
    have hcolLt : ∀ u : Fin I.1, colVal u < 3 := fun u ↦ by
      have hcu : w[2 * u.val]?.getD false = false ∨ w[2 * u.val + 1]?.getD false = false := by
        simpa only [Function.comp_apply, List.getD_eq_getElem?_getD] using hcol u.val u.isLt
      dsimp only [colVal]
      simp only [List.getD_eq_getElem?_getD]
      rcases hcu with h0 | h1
      · rw [h0]; cases w[2 * u.val + 1]?.getD false <;> decide
      · rw [h1]; cases w[2 * u.val]?.getD false <;> decide
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ ⟨colVal u, hcolLt u⟩) ?_⟩
    intro u v huv heq
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    let k := u.val * I.1 + v.val
    have hk : k < I.1 * I.1 := by dsimp only [k]; nlinarith [u.isLt, v.isLt]
    have hdiv : k / I.1 = u.val := by
      dsimp only [k]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmod : k % I.1 = v.val := by
      dsimp only [k]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hbit : (SimpleGraph.encodeFinGraph I).getD k false = true :=
      (getD_encodeFinGraph_eq I hk).mpr (by convert huv)
    rcases hadj k hk with hno | hdiff
    · dsimp only [Function.comp_apply] at hno
      rw [hno] at hbit
      exact Bool.noConfusion hbit
    · rw [hdiv, hmod] at hdiff
      have hv_eq := Fin.mk.inj heq
      simp only [colVal, List.getD_eq_getElem?_getD] at hv_eq
      simp only [List.getD_eq_getElem?_getD] at hdiff
      rcases hdiff with hdiff | hdiff <;>
        cases h0u : w[2 * u.val]?.getD false <;> cases h1u : w[2 * u.val + 1]?.getD false <;>
        cases h0v : w[2 * v.val]?.getD false <;> cases h1v : w[2 * v.val + 1]?.getD false <;>
        simp [h0u, h1u, h0v, h1v] at hdiff hv_eq

/-! ### Section 4: Karp Reduction `threeSATToThreeColorable` -/

private def threeColorDirEdge (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let off := 3 + 2 * n
  let pal := decide (u < 3) && decide (v < 3) && !decide (u = v)
  let var := (decide (3 ≤ u) && decide (u < off)) &&
    (decide (v = 2) || (decide ((u - 3) % 2 = 0) && decide (v = u + 1)))
  let j := (u - off) / 6
  let r := (u - off) % 6
  let l1 := 3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
  let l2 := 3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
  let l3 := 3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
  let cl := (decide (off ≤ u) && decide (u < off + 6 * m)) &&
    ((decide (r = 0) && (decide (v = u + 1) || decide (v = u + 2) || decide (v = l1))) ||
     (decide (r = 1) && (decide (v = u + 1) || decide (v = l2))) ||
     (decide (r = 2) && decide (v = 2)) ||
     (decide (r = 3) && (decide (v = u - 1) || decide (v = u + 1) || decide (v = u + 2))) ||
     (decide (r = 4) && (decide (v = u + 1) || decide (v = l3))) ||
     (decide (r = 5) && (decide (v = 1) || decide (v = 2))))
  pal || var || cl

/-- Karp's polynomial-time reduction from canonical 3-SAT (`ThreeSATInstance`) to Graph
3-Colorability (`SimpleGraph.FinGraph`) on `N = 3 + 2 * Φ.numVars + 6 * Φ.clauses.length`
vertices: palette triangle `{0=T, 1=F, 2=B}`, literal pairs `3 + 2*i` / `3 + 2*i + 1` adjacent to
each other and to `2`, and 6-vertex clause OR-gadgets `(p₁, p₂, p₃, q₁, q₂, q₃)`. -/
def threeSATToThreeColorable (Φ : ThreeSATInstance) : SimpleGraph.FinGraph :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let off := 3 + 2 * n
  let dir (u v : ℕ) : Bool :=
    let pal := decide (u < 3) && decide (v < 3) && !decide (u = v)
    let var := (decide (3 ≤ u) && decide (u < off)) &&
      (decide (v = 2) || (decide ((u - 3) % 2 = 0) && decide (v = u + 1)))
    let j := (u - off) / 6
    let r := (u - off) % 6
    let l1 := 3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
    let l2 := 3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
    let l3 := 3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
    let cl := (decide (off ≤ u) && decide (u < off + 6 * m)) &&
      ((decide (r = 0) && (decide (v = u + 1) || decide (v = u + 2) || decide (v = l1))) ||
       (decide (r = 1) && (decide (v = u + 1) || decide (v = l2))) ||
       (decide (r = 2) && decide (v = 2)) ||
       (decide (r = 3) && (decide (v = u - 1) || decide (v = u + 1) || decide (v = u + 2))) ||
       (decide (r = 4) && (decide (v = u + 1) || decide (v = l3))) ||
       (decide (r = 5) && (decide (v = 1) || decide (v = 2))))
    pal || var || cl
  ⟨off + 6 * m,
    { Adj := fun u v ↦ u ≠ v ∧ (dir u.val v.val || dir v.val u.val) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩

/-- Definitional unfolding of `Computability.threeSATToThreeColorable`. -/
lemma threeSATToThreeColorable_def (Φ : ThreeSATInstance) :
    threeSATToThreeColorable Φ =
      (let n := Φ.numVars
       let m := Φ.clauses.length
       let off := 3 + 2 * n
       let dir (u v : ℕ) : Bool :=
         let pal := decide (u < 3) && decide (v < 3) && !decide (u = v)
         let var := (decide (3 ≤ u) && decide (u < off)) &&
           (decide (v = 2) || (decide ((u - 3) % 2 = 0) && decide (v = u + 1)))
         let j := (u - off) / 6
         let r := (u - off) % 6
         let l1 := 3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
         let l2 := 3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
         let l3 := 3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
         let cl := (decide (off ≤ u) && decide (u < off + 6 * m)) &&
           ((decide (r = 0) && (decide (v = u + 1) || decide (v = u + 2) || decide (v = l1))) ||
            (decide (r = 1) && (decide (v = u + 1) || decide (v = l2))) ||
            (decide (r = 2) && decide (v = 2)) ||
            (decide (r = 3) && (decide (v = u - 1) || decide (v = u + 1) || decide (v = u + 2))) ||
            (decide (r = 4) && (decide (v = u + 1) || decide (v = l3))) ||
            (decide (r = 5) && (decide (v = 1) || decide (v = 2))))
         pal || var || cl
       ⟨off + 6 * m,
         { Adj := fun u v ↦ u ≠ v ∧ (dir u.val v.val || dir v.val u.val) = true
           symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
           loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩) := rfl

private lemma threeColor_adj_iff (Φ : ThreeSATInstance)
    (u v : Fin (threeSATToThreeColorable Φ).1) :
    (threeSATToThreeColorable Φ).2.Adj u v ↔
      u ≠ v ∧ (threeColorDirEdge Φ u.val v.val = true ∨
          threeColorDirEdge Φ v.val u.val = true) := by
  change (u ≠ v ∧ (threeColorDirEdge Φ u.val v.val || threeColorDirEdge Φ v.val u.val) = true) ↔ _
  simp [Bool.or_eq_true]

private lemma threeColor_adj_of_dir {Φ : ThreeSATInstance}
    {u v : Fin (threeSATToThreeColorable Φ).1} (hne : u.val ≠ v.val)
    (h : threeColorDirEdge Φ u.val v.val = true) :
    (threeSATToThreeColorable Φ).2.Adj u v :=
  (threeColor_adj_iff Φ u v).mpr ⟨fun heq ↦ hne (congrArg Fin.val heq), Or.inl h⟩

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma fin3_perm_of_ne {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ σ : Fin 3 ≃ Fin 3, σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by
  let f : Fin 3 → Fin 3 := fun x ↦ if x = a then 0 else if x = b then 1 else 2
  let g : Fin 3 → Fin 3 := fun | 0 => a | 1 => b | 2 => c
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f, hab.symm]
  have hfc : f c = 2 := by simp [f, hac.symm, hbc.symm]
  have h3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x ↦ by
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases x with rfl | rfl | rfl <;> simp_all
  have hleft : Function.LeftInverse g f := fun x ↦ by
    rcases h3 x with rfl | rfl | rfl <;> simp [hfa, hfb, hfc, g]
  have hright : Function.RightInverse g f := fun y ↦ by
    fin_cases y <;> simp [g, hfa, hfb, hfc]
  exact ⟨⟨f, g, hleft, hright⟩, hfa, hfb, hfc⟩

private lemma clauseLit_lt_off (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 < 3 + 2 * Φ.numVars ∧
    3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 < 3 + 2 * Φ.numVars ∧
    3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1 < 3 + 2 * Φ.numVars := by
  simp only [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
    clauseLit1Pol_of_lt hj, clauseLit2Pol_of_lt hj, clauseLit3Pol_of_lt hj]
  have h1 := (Φ.clauses[j]'hj).1.1.isLt
  have h2 := (Φ.clauses[j]'hj).2.1.1.isLt
  have h3 := (Φ.clauses[j]'hj).2.2.1.isLt
  refine ⟨?_, ?_, ?_⟩
  · cases (Φ.clauses[j]'hj).1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · cases (Φ.clauses[j]'hj).2.1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  · cases (Φ.clauses[j]'hj).2.2.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

private lemma threeColorDirEdge_true_of_clause_edges (Φ : ThreeSATInstance)
    {j : ℕ} (hj : j < Φ.clauses.length) :
    let off := 3 + 2 * Φ.numVars
    let base := off + 6 * j
    let l1 := 3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
    let l2 := 3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
    let l3 := 3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
    threeColorDirEdge Φ (base + 0) (base + 1) = true ∧
    threeColorDirEdge Φ (base + 0) (base + 2) = true ∧
    threeColorDirEdge Φ (base + 1) (base + 2) = true ∧
    threeColorDirEdge Φ (base + 3) (base + 4) = true ∧
    threeColorDirEdge Φ (base + 3) (base + 5) = true ∧
    threeColorDirEdge Φ (base + 4) (base + 5) = true ∧
    threeColorDirEdge Φ (base + 0) l1 = true ∧
    threeColorDirEdge Φ (base + 1) l2 = true ∧
    threeColorDirEdge Φ (base + 2) 2 = true ∧
    threeColorDirEdge Φ (base + 3) (base + 2) = true ∧
    threeColorDirEdge Φ (base + 4) l3 = true ∧
    threeColorDirEdge Φ (base + 5) 1 = true ∧
    threeColorDirEdge Φ (base + 5) 2 = true := by
  intro off base l1 l2 l3
  have hd (r : ℕ) (hr : r < 6) :
      (base + r - off) / 6 = j ∧ (base + r - off) % 6 = r := by
    dsimp only [base, off]
    rw [show 3 + 2 * Φ.numVars + 6 * j + r - (3 + 2 * Φ.numVars) = 6 * j + r by omega,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [threeColorDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
  · rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 3 (by omega)).1, (hd 3 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 3 (by omega)).1, (hd 3 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 4 (by omega)).1, (hd 4 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp [l1]⟩
  · rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp [l2]⟩
  · rw [(hd 2 (by omega)).1, (hd 2 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 3 (by omega)).1, (hd 3 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 4 (by omega)).1, (hd 4 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp [l3]⟩
  · rw [(hd 5 (by omega)).1, (hd 5 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
  · rw [(hd 5 (by omega)).1, (hd 5 (by omega)).2]; exact ⟨⟨by omega, by omega⟩, by simp⟩

private lemma threeSATToThreeColorable_sound (Φ : ThreeSATInstance)
    (h : threeSATToThreeColorable Φ ∈ threeColorableLanguage) : Φ ∈ threeSATLanguage := by
  rw [mem_threeColorableLanguage_iff] at h
  obtain ⟨C₀⟩ := h
  let N := (threeSATToThreeColorable Φ).1
  have hN : N = 3 + 2 * Φ.numVars + 6 * Φ.clauses.length := rfl
  let v0 : Fin N := ⟨0, by omega⟩
  let v1 : Fin N := ⟨1, by omega⟩
  let v2 : Fin N := ⟨2, by omega⟩
  have h01 : (threeSATToThreeColorable Φ).2.Adj v0 v1 :=
    threeColor_adj_of_dir (by dsimp [v0, v1]; omega) (by simp [threeColorDirEdge, v0, v1])
  have h12 : (threeSATToThreeColorable Φ).2.Adj v1 v2 :=
    threeColor_adj_of_dir (by dsimp [v1, v2]; omega) (by simp [threeColorDirEdge, v1, v2])
  have h02 : (threeSATToThreeColorable Φ).2.Adj v0 v2 :=
    threeColor_adj_of_dir (by dsimp [v0, v2]; omega) (by simp [threeColorDirEdge, v0, v2])
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := fin3_perm_of_ne (C₀.valid h01) (C₀.valid h12) (C₀.valid h02)
  let C : (threeSATToThreeColorable Φ).2.Coloring (Fin 3) :=
    (SimpleGraph.recolorOfEquiv (threeSATToThreeColorable Φ).2 σ) C₀
  have hC0 : C v0 = 0 := hσ0
  have hC1 : C v1 = 1 := hσ1
  have hC2 : C v2 = 2 := hσ2
  have hpos_bool : ∀ i : Fin Φ.numVars,
      C ⟨3 + 2 * i.val, by omega⟩ ≠ 2 ∧ C ⟨3 + 2 * i.val + 1, by omega⟩ ≠ 2 := by
    intro i
    have hp2 : (threeSATToThreeColorable Φ).2.Adj ⟨3 + 2 * i.val, by omega⟩ v2 :=
      threeColor_adj_of_dir (by dsimp [v2]; omega) (by
        simp only [threeColorDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        left; right; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩)
    have hn2 : (threeSATToThreeColorable Φ).2.Adj ⟨3 + 2 * i.val + 1, by omega⟩ v2 :=
      threeColor_adj_of_dir (by dsimp [v2]; omega) (by
        simp only [threeColorDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        left; right; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩)
    exact ⟨fun he ↦ C.valid hp2 (he.trans hC2.symm), fun he ↦ C.valid hn2 (he.trans hC2.symm)⟩
  have hvar_diff : ∀ i : Fin Φ.numVars,
      C ⟨3 + 2 * i.val, by omega⟩ ≠ C ⟨3 + 2 * i.val + 1, by omega⟩ := by
    intro i
    let uPos : Fin N := ⟨3 + 2 * i.val, by omega⟩
    let uNeg : Fin N := ⟨3 + 2 * i.val + 1, by omega⟩
    have hpn : (threeSATToThreeColorable Φ).2.Adj uPos uNeg :=
      threeColor_adj_of_dir (by dsimp [uPos, uNeg]; omega) (by
        simp only [threeColorDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          uPos, uNeg]
        left; right; exact ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, trivial⟩⟩)
    exact C.valid hpn
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (C ⟨3 + 2 * i.val, by omega⟩ = 0)
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  let base := 3 + 2 * Φ.numVars + 6 * j
  have hed := threeColorDirEdge_true_of_clause_edges Φ hj
  have hlt := clauseLit_lt_off Φ hj
  let p1 : Fin N := ⟨base + 0, by omega⟩
  let p2 : Fin N := ⟨base + 1, by omega⟩
  let p3 : Fin N := ⟨base + 2, by omega⟩
  let q1 : Fin N := ⟨base + 3, by omega⟩
  let q2 : Fin N := ⟨base + 4, by omega⟩
  let q3 : Fin N := ⟨base + 5, by omega⟩
  let u1 : Fin N := ⟨3 + 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1, by omega⟩
  let u2 : Fin N := ⟨3 + 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1, by omega⟩
  let u3 : Fin N := ⟨3 + 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1, by omega⟩
  have hp12 : C p1 ≠ C p2 := C.valid (threeColor_adj_of_dir (by dsimp [p1, p2]; omega) hed.1)
  have hp13 : C p1 ≠ C p3 := C.valid (threeColor_adj_of_dir (by dsimp [p1, p3]; omega) hed.2.1)
  have hp23 : C p2 ≠ C p3 := C.valid (threeColor_adj_of_dir (by dsimp [p2, p3]; omega) hed.2.2.1)
  have hq12 : C q1 ≠ C q2 := C.valid (threeColor_adj_of_dir (by dsimp [q1, q2]; omega) hed.2.2.2.1)
  have hq13 : C q1 ≠ C q3 :=
    C.valid (threeColor_adj_of_dir (by dsimp [q1, q3]; omega) hed.2.2.2.2.1)
  have hq23 : C q2 ≠ C q3 :=
    C.valid (threeColor_adj_of_dir (by dsimp [q2, q3]; omega) hed.2.2.2.2.2.1)
  have hp1l : C p1 ≠ C u1 :=
    C.valid (threeColor_adj_of_dir (by dsimp [p1, u1]; omega) hed.2.2.2.2.2.2.1)
  have hp2l : C p2 ≠ C u2 :=
    C.valid (threeColor_adj_of_dir (by dsimp [p2, u2]; omega) hed.2.2.2.2.2.2.2.1)
  have hqp : C q1 ≠ C p3 :=
    C.valid (threeColor_adj_of_dir (by dsimp [q1, p3]; omega) hed.2.2.2.2.2.2.2.2.2.1)
  have hq2l : C q2 ≠ C u3 :=
    C.valid (threeColor_adj_of_dir (by dsimp [q2, u3]; omega) hed.2.2.2.2.2.2.2.2.2.2.1)
  have hq31 : C q3 ≠ 1 :=
    hC1 ▸ C.valid (threeColor_adj_of_dir (by dsimp [q3, v1]; omega) hed.2.2.2.2.2.2.2.2.2.2.2.1)
  have hq32 : C q3 ≠ 2 :=
    hC2 ▸ C.valid (threeColor_adj_of_dir (by dsimp [q3, v2]; omega) hed.2.2.2.2.2.2.2.2.2.2.2.2)
  have hlit_sat : ∀ (v : Fin Φ.numVars) (pol : Bool) (hvu : 3 + 2 * v.val + cond pol 0 1 < N),
      C ⟨3 + 2 * v.val + cond pol 0 1, hvu⟩ = 0 → τ v = pol := by
    intro v pol hvu hcol0
    have hdiff := hvar_diff v
    cases pol
    · simp only [Bool.cond_false] at hcol0
      have hp0 : C ⟨3 + 2 * v.val, by omega⟩ ≠ 0 := fun h ↦ hdiff (h.trans hcol0.symm)
      simp [τ, hp0]
    · simp only [Bool.cond_true, add_zero] at hcol0
      simp [τ, hcol0]
  have hlit_ne2 : ∀ (v : Fin Φ.numVars) (pol : Bool) (hvu : 3 + 2 * v.val + cond pol 0 1 < N),
      C ⟨3 + 2 * v.val + cond pol 0 1, hvu⟩ ≠ 2 := fun v pol _ ↦ by
    cases pol
    · exact (hpos_bool v).2
    · exact (hpos_bool v).1
  have hu1_lt : 3 + 2 * (Φ.clauses[j]'hj).1.1.val + cond (Φ.clauses[j]'hj).1.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).1.1.isLt
    have hle : cond (Φ.clauses[j]'hj).1.2 0 1 ≤ 1 := by cases (Φ.clauses[j]'hj).1.2 <;> decide
    dsimp only [N]; omega
  have hu2_lt : 3 + 2 * (Φ.clauses[j]'hj).2.1.1.val + cond (Φ.clauses[j]'hj).2.1.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).2.1.1.isLt
    have hle : cond (Φ.clauses[j]'hj).2.1.2 0 1 ≤ 1 := by
      cases (Φ.clauses[j]'hj).2.1.2 <;> decide
    dsimp only [N]; omega
  have hu3_lt : 3 + 2 * (Φ.clauses[j]'hj).2.2.1.val + cond (Φ.clauses[j]'hj).2.2.2 0 1 < N := by
    have := (Φ.clauses[j]'hj).2.2.1.isLt
    have hle : cond (Φ.clauses[j]'hj).2.2.2 0 1 ≤ 1 := by
      cases (Φ.clauses[j]'hj).2.2.2 <;> decide
    dsimp only [N]; omega
  have hu1_eq : u1 = ⟨3 + 2 * (Φ.clauses[j]'hj).1.1.val + cond (Φ.clauses[j]'hj).1.2 0 1,
      hu1_lt⟩ := Fin.ext (by simp [u1, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj])
  have hu2_eq : u2 = ⟨3 + 2 * (Φ.clauses[j]'hj).2.1.1.val + cond (Φ.clauses[j]'hj).2.1.2 0 1,
      hu2_lt⟩ := Fin.ext (by simp [u2, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj])
  have hu3_eq : u3 = ⟨3 + 2 * (Φ.clauses[j]'hj).2.2.1.val + cond (Φ.clauses[j]'hj).2.2.2 0 1,
      hu3_lt⟩ := Fin.ext (by simp [u3, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj])
  have hu1_ne2 : C u1 ≠ 2 := hu1_eq ▸ hlit_ne2 _ _ hu1_lt
  have hu2_ne2 : C u2 ≠ 2 := hu2_eq ▸ hlit_ne2 _ _ hu2_lt
  have hu3_ne2 : C u3 ≠ 2 := hu3_eq ▸ hlit_ne2 _ _ hu3_lt
  have hor0 : C u1 = 0 ∨ C u2 = 0 ∨ C u3 = 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hu1_ne0, hu2_ne0, hu3_ne0⟩
    have hval : ∀ {x y : Fin 3}, x ≠ y → x.val ≠ y.val := fun h he ↦ h (Fin.ext he)
    have hp12' := hval hp12; have hp13' := hval hp13; have hp23' := hval hp23
    have hq12' := hval hq12; have hq13' := hval hq13; have hq23' := hval hq23
    have hp1l' := hval hp1l; have hp2l' := hval hp2l; have hqp' := hval hqp
    have hq2l' := hval hq2l; have hq31' := hval hq31; have hq32' := hval hq32
    have hu1_0 := hval hu1_ne0; have hu2_0 := hval hu2_ne0; have hu3_0 := hval hu3_ne0
    have hu1_2 := hval hu1_ne2; have hu2_2 := hval hu2_ne2; have hu3_2 := hval hu3_ne2
    have := (C p1).isLt; have := (C p2).isLt; have := (C p3).isLt
    have := (C q1).isLt; have := (C q2).isLt; have := (C q3).isLt
    have := (C u1).isLt; have := (C u2).isLt; have := (C u3).isLt
    change (C q3).val ≠ 1 at hq31'; change (C q3).val ≠ 2 at hq32'
    change (C u1).val ≠ 0 at hu1_0; change (C u2).val ≠ 0 at hu2_0; change (C u3).val ≠ 0 at hu3_0
    change (C u1).val ≠ 2 at hu1_2; change (C u2).val ≠ 2 at hu2_2; change (C u3).val ≠ 2 at hu3_2
    omega
  rw [ThreeSATClause.satisfies_iff]
  rcases hor0 with h1 | h2 | h3
  · exact Or.inl (hlit_sat _ _ hu1_lt (hu1_eq ▸ h1))
  · exact Or.inr (Or.inl (hlit_sat _ _ hu2_lt (hu2_eq ▸ h2)))
  · exact Or.inr (Or.inr (hlit_sat _ _ hu3_lt (hu3_eq ▸ h3)))

private def clauseColor (b1 b2 : Bool) (r : ℕ) : Fin 3 :=
  if b1 then
    match r with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 0
  else if b2 then
    match r with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 0
  else
    match r with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 0

private lemma threeSATToThreeColorable_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) : threeSATToThreeColorable Φ ∈ threeColorableLanguage := by
  rw [mem_threeSATLanguage_iff] at h
  obtain ⟨τ, hτ⟩ := h
  rw [mem_threeColorableLanguage_iff]
  let n := Φ.numVars
  let m := Φ.clauses.length
  let off := 3 + 2 * n
  let N := (threeSATToThreeColorable Φ).1
  have hN : N = off + 6 * m := rfl
  let col (u : Fin N) : Fin 3 :=
    if hu3 : u.val < 3 then ⟨u.val, hu3⟩
    else if huoff : u.val < off then
      let i : Fin n := ⟨(u.val - 3) / 2, by omega⟩
      let bit := if (u.val - 3) % 2 = 0 then τ i else !τ i
      if bit then 0 else 1
    else
      let j := (u.val - off) / 6
      let r := (u.val - off) % 6
      have hj : j < m := by dsimp [j]; omega
      let c := Φ.clauses[j]'hj
      clauseColor (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2) r
  have hcol_lit : ∀ (v : Fin n) (pol : Bool) (hv : 3 + 2 * v.val + cond pol 0 1 < N),
      col ⟨3 + 2 * v.val + cond pol 0 1, hv⟩ = if τ v == pol then 0 else 1 := by
    intro v pol hv
    have hlt_off : 3 + 2 * v.val + cond pol 0 1 < off := by cases pol <;> simp [off]; omega
    have hge3 : ¬ (3 + 2 * v.val + cond pol 0 1 < 3) := by omega
    dsimp only [col]
    simp only [hge3, hlt_off, ↓reduceDIte]
    cases pol
    · have hdiv : (3 + 2 * v.val + cond false 0 1 - 3) / 2 = v.val := by
        change (3 + 2 * v.val + 1 - 3) / 2 = v.val; omega
      have hmod : (3 + 2 * v.val + cond false 0 1 - 3) % 2 = 1 := by
        change (3 + 2 * v.val + 1 - 3) % 2 = 1; omega
      have hfin : (⟨(3 + 2 * v.val + cond false 0 1 - 3) / 2, by omega⟩ : Fin n) = v :=
        Fin.ext hdiv
      simp only [hmod, one_ne_zero, ↓reduceIte, hfin]
      cases τ v <;> rfl
    · have hdiv : (3 + 2 * v.val + cond true 0 1 - 3) / 2 = v.val := by
        change (3 + 2 * v.val + 0 - 3) / 2 = v.val; omega
      have hmod : (3 + 2 * v.val + cond true 0 1 - 3) % 2 = 0 := by
        change (3 + 2 * v.val + 0 - 3) % 2 = 0; omega
      have hfin : (⟨(3 + 2 * v.val + cond true 0 1 - 3) / 2, by omega⟩ : Fin n) = v :=
        Fin.ext hdiv
      simp only [hmod, ↓reduceIte, hfin]
      cases τ v <;> rfl
  have hdir_ne : ∀ u v : Fin N, threeColorDirEdge Φ u.val v.val = true → col u ≠ col v := by
    intro u v hdir
    simp only [threeColorDirEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hdir
    rcases hdir with (⟨⟨hu3, hv3⟩, huv⟩ | ⟨⟨hu3, huoff⟩, hvar⟩) | ⟨⟨huoff, huN⟩, hcl⟩
    · dsimp only [col]
      simp only [hu3, hv3, ↓reduceDIte]
      exact fun he ↦ huv (Fin.mk.inj he)
    · have hcol_u_ne2 : col u ≠ 2 := by
        have hu3' : ¬ u.val < 3 := by omega
        dsimp only [col, off, n]; simp only [hu3', huoff, ↓reduceDIte]
        split_ifs <;> decide
      rcases hvar with hv2 | ⟨hmod, hv_eq⟩
      · have hcol_v : col v = 2 := by
          have hv3 : v.val < 3 := by omega
          dsimp only [col]; simp only [hv3, ↓reduceDIte]
          exact Fin.ext (by simp [hv2])
        exact hcol_v ▸ hcol_u_ne2
      · have hv3 : ¬ (v.val < 3) := by omega
        have hvoff : v.val < 3 + 2 * Φ.numVars := by omega
        have hu3' : ¬ u.val < 3 := by omega
        dsimp only [col, off, n]
        simp only [hu3', huoff, hv3, hvoff, ↓reduceDIte]
        have hdiv : (v.val - 3) / 2 = (u.val - 3) / 2 := by omega
        have hmodv : (v.val - 3) % 2 = 1 := by omega
        have hfin : (⟨(v.val - 3) / 2, by omega⟩ : Fin Φ.numVars) =
            ⟨(u.val - 3) / 2, by omega⟩ := Fin.ext hdiv
        simp only [hmod, ↓reduceIte, hfin, hmodv, one_ne_zero]
        cases τ ⟨(u.val - 3) / 2, by omega⟩ <;> decide
    · have hj : (u.val - off) / 6 < m := by omega
      have hj' : (u.val - (3 + 2 * Φ.numVars)) / 6 < Φ.clauses.length := hj
      have hr : (u.val - off) % 6 < 6 := Nat.mod_lt _ (by omega)
      have hcol_u : col u = clauseColor
          (τ (Φ.clauses[(u.val - off) / 6]'hj).1.1 == (Φ.clauses[(u.val - off) / 6]'hj).1.2)
          (τ (Φ.clauses[(u.val - off) / 6]'hj).2.1.1 == (Φ.clauses[(u.val - off) / 6]'hj).2.1.2)
          ((u.val - off) % 6) := by
        have hu3' : ¬ u.val < 3 := by omega
        have huoff' : ¬ u.val < off := by omega
        dsimp only [col]; simp only [hu3', huoff', ↓reduceDIte]
      have hsame : ∀ k : ℕ, (u.val - off) % 6 + k < 6 → v.val = u.val + k →
          col v = clauseColor
            (τ (Φ.clauses[(u.val - off) / 6]'hj).1.1 == (Φ.clauses[(u.val - off) / 6]'hj).1.2)
            (τ (Φ.clauses[(u.val - off) / 6]'hj).2.1.1 == (Φ.clauses[(u.val - off) / 6]'hj).2.1.2)
            ((u.val - off) % 6 + k) := fun k hk hv_eq ↦ by
        have hdiv : (v.val - off) / 6 = (u.val - off) / 6 := by omega
        have hmod : (v.val - off) % 6 = (u.val - off) % 6 + k := by omega
        have hv3 : ¬ v.val < 3 := by omega
        have hvoff : ¬ v.val < off := by omega
        dsimp only [col]; simp only [hv3, hvoff, hdiv, hmod, ↓reduceDIte]
      have hsub1 : (u.val - off) % 6 = 3 → v.val = u.val - 1 →
          col v = clauseColor
            (τ (Φ.clauses[(u.val - off) / 6]'hj).1.1 == (Φ.clauses[(u.val - off) / 6]'hj).1.2)
            (τ (Φ.clauses[(u.val - off) / 6]'hj).2.1.1 == (Φ.clauses[(u.val - off) / 6]'hj).2.1.2)
            2 := fun hr3 hv_eq ↦ by
        have hdiv : (v.val - off) / 6 = (u.val - off) / 6 := by omega
        have hmod : (v.val - off) % 6 = 2 := by omega
        have hv3 : ¬ v.val < 3 := by omega
        have hvoff : ¬ v.val < off := by omega
        dsimp only [col]; simp only [hv3, hvoff, hdiv, hmod, ↓reduceDIte]
      have hsat := ThreeSATClause.satisfies_iff.mp
        (hτ (Φ.clauses[(u.val - off) / 6]'hj) (List.getElem_mem hj))
      set b1 := τ (Φ.clauses[(u.val - off) / 6]'hj).1.1 == (Φ.clauses[(u.val - off) / 6]'hj).1.2
      set b2 := τ (Φ.clauses[(u.val - off) / 6]'hj).2.1.1 == (Φ.clauses[(u.val - off) / 6]'hj).2.1.2
      set b3 := τ (Φ.clauses[(u.val - off) / 6]'hj).2.2.1 == (Φ.clauses[(u.val - off) / 6]'hj).2.2.2
      rcases hcl with ((((⟨hr0, hv⟩ | ⟨hr1, hv⟩) | ⟨hr2, hv⟩) | ⟨hr3, hv⟩) | ⟨hr4, hv⟩) | ⟨hr5, hv⟩
      · rw [hcol_u, hr0]
        rcases hv with (hv | hv) | hv
        · rw [hsame 1 (by omega) hv, hr0]; cases b1 <;> cases b2 <;> decide
        · rw [hsame 2 (by omega) hv, hr0]; cases b1 <;> cases b2 <;> decide
        · have hv_lt : 3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).1.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).1.2 0 1 < N := by
            have h1 := (Φ.clauses[(u.val - off) / 6]'hj).1.1.isLt
            have hle : cond (Φ.clauses[(u.val - off) / 6]'hj).1.2 0 1 ≤ 1 := by
              cases (Φ.clauses[(u.val - off) / 6]'hj).1.2 <;> decide
            dsimp only [N, n]; omega
          have hv_eq : v = ⟨3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).1.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).1.2 0 1, hv_lt⟩ := by
            ext; dsimp only [off, n]
            simpa [clauseLit1Var_of_lt hj', clauseLit1Pol_of_lt hj'] using hv
          rw [hv_eq, hcol_lit]
          change clauseColor b1 b2 0 ≠ if b1 then 0 else 1
          cases b1 <;> cases b2 <;> decide
      · rw [hcol_u, hr1]
        rcases hv with hv | hv
        · rw [hsame 1 (by omega) hv, hr1]; cases b1 <;> cases b2 <;> decide
        · have hv_lt : 3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).2.1.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).2.1.2 0 1 < N := by
            have h2 := (Φ.clauses[(u.val - off) / 6]'hj).2.1.1.isLt
            have hle : cond (Φ.clauses[(u.val - off) / 6]'hj).2.1.2 0 1 ≤ 1 := by
              cases (Φ.clauses[(u.val - off) / 6]'hj).2.1.2 <;> decide
            dsimp only [N, n]; omega
          have hv_eq : v = ⟨3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).2.1.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).2.1.2 0 1, hv_lt⟩ := by
            ext; dsimp only [off, n]
            simpa [clauseLit2Var_of_lt hj', clauseLit2Pol_of_lt hj'] using hv
          rw [hv_eq, hcol_lit]
          change clauseColor b1 b2 1 ≠ if b2 then 0 else 1
          cases b1 <;> cases b2 <;> decide
      · rw [hcol_u, hr2]
        have hcol_v : col v = 2 := by
          have hv3 : v.val < 3 := by omega
          dsimp only [col]; simp only [hv3, ↓reduceDIte]; exact Fin.ext (by simp [hv])
        rw [hcol_v]; cases b1 <;> cases b2 <;> decide
      · rw [hcol_u, hr3]
        rcases hv with (hv | hv) | hv
        · rw [hsub1 hr3 hv]; cases b1 <;> cases b2 <;> decide
        · rw [hsame 1 (by omega) hv, hr3]; cases b1 <;> cases b2 <;> decide
        · rw [hsame 2 (by omega) hv, hr3]; cases b1 <;> cases b2 <;> decide
      · rw [hcol_u, hr4]
        rcases hv with hv | hv
        · rw [hsame 1 (by omega) hv, hr4]; cases b1 <;> cases b2 <;> decide
        · have hv_lt : 3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).2.2.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).2.2.2 0 1 < N := by
            have h3 := (Φ.clauses[(u.val - off) / 6]'hj).2.2.1.isLt
            have hle : cond (Φ.clauses[(u.val - off) / 6]'hj).2.2.2 0 1 ≤ 1 := by
              cases (Φ.clauses[(u.val - off) / 6]'hj).2.2.2 <;> decide
            dsimp only [N, n]; omega
          have hv_eq : v = ⟨3 + 2 * (Φ.clauses[(u.val - off) / 6]'hj).2.2.1.val +
              cond (Φ.clauses[(u.val - off) / 6]'hj).2.2.2 0 1, hv_lt⟩ := by
            ext; dsimp only [off, n]
            simpa [clauseLit3Var_of_lt hj', clauseLit3Pol_of_lt hj'] using hv
          rw [hv_eq, hcol_lit]
          change clauseColor b1 b2 4 ≠ if b3 then 0 else 1
          have hsat' : b1 = true ∨ b2 = true ∨ b3 = true := by
            simpa [b1, b2, b3, beq_iff_eq] using hsat
          revert hsat'
          cases b1 <;> cases b2 <;> cases b3 <;> decide
      · rw [hcol_u, hr5]
        rcases hv with hv | hv
        · have hcv : col v = 1 := by
            have hv3 : v.val < 3 := by omega
            dsimp only [col]; simp only [hv3, ↓reduceDIte]; exact Fin.ext (by simp [hv])
          rw [hcv]; cases b1 <;> cases b2 <;> decide
        · have hcv : col v = 2 := by
            have hv3 : v.val < 3 := by omega
            dsimp only [col]; simp only [hv3, ↓reduceDIte]; exact Fin.ext (by simp [hv])
          rw [hcv]; cases b1 <;> cases b2 <;> decide
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj ↦ ?_⟩
  rcases (threeColor_adj_iff Φ u v).mp hadj with ⟨_, huv | hvu⟩
  · exact hdir_ne u v huv
  · exact (hdir_ne v u hvu).symm

/-- Exact Karp soundness and completeness: `threeSATToThreeColorable Φ` is 3-colorable if and
only if `Φ` is satisfiable. -/
theorem threeSATToThreeColorable_mem_iff (Φ : ThreeSATInstance) :
    threeSATToThreeColorable Φ ∈ threeColorableLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToThreeColorable_sound Φ, threeSATToThreeColorable_complete Φ⟩

/-! ### Section 5: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

private lemma computableInPolyTime_threeColorDirEdge :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ threeColorDirEdge q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) :=
    pfst
  have hu : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hoff := padd (pconst 3) (pmul (pconst 2) hn)
  have hN := padd hoff (pmul (pconst 6) hm)
  have hpal := ((plt hu (pconst 3)).and (plt hv (pconst 3))).and (peq hu hv).not
  have hvar := ((ple (pconst 3) hu).and (plt hu hoff)).and
    ((peq hv (pconst 2)).or
      ((peq (pmod (psub hu (pconst 3)) (pconst 2)) (pconst 0)).and
        (peq hv (padd hu (pconst 1)))))
  have hj := pdiv (psub hu hoff) (pconst 6)
  have hr := pmod (psub hu hoff) (pconst 6)
  have hl1 := padd (padd (pconst 3)
      (pmul (pconst 2) ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)))
    (ComputableInPolyTime.ite ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
      (pconst 0) (pconst 1))
  have hl2 := padd (padd (pconst 3)
      (pmul (pconst 2) ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)))
    (ComputableInPolyTime.ite ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      (pconst 0) (pconst 1))
  have hl3 := padd (padd (pconst 3)
      (pmul (pconst 2) ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var)))
    (ComputableInPolyTime.ite ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol)
      (pconst 0) (pconst 1))
  have hr0 := (peq hr (pconst 0)).and
    (((peq hv (padd hu (pconst 1))).or (peq hv (padd hu (pconst 2)))).or (peq hv hl1))
  have hr1 := (peq hr (pconst 1)).and ((peq hv (padd hu (pconst 1))).or (peq hv hl2))
  have hr2 := (peq hr (pconst 2)).and (peq hv (pconst 2))
  have hr3 := (peq hr (pconst 3)).and
    (((peq hv (psub hu (pconst 1))).or (peq hv (padd hu (pconst 1)))).or
      (peq hv (padd hu (pconst 2))))
  have hr4 := (peq hr (pconst 4)).and ((peq hv (padd hu (pconst 1))).or (peq hv hl3))
  have hr5 := (peq hr (pconst 5)).and ((peq hv (pconst 1)).or (peq hv (pconst 2)))
  have hcl := ((ple hoff hu).and (plt hu hN)).and
    ((((((hr0.or hr1).or hr2).or hr3).or hr4).or hr5))
  refine ((hpal.or hvar).or hcl).of_eq fun ⟨Φ, u, v⟩ ↦ ?_
  simp only [threeColorDirEdge, Function.comp_apply, Bool.cond_eq_ite]

/-- The Karp reduction `threeSATToThreeColorable` is computable in polynomial time from
`encodeThreeSAT` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_threeSATToThreeColorable :
    ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph threeSATToThreeColorable := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hN0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ 3 + 2 * Φ.numVars + 6 * Φ.clauses.length) :=
    padd (padd (pconst 3) (pmul (pconst 2) computableInPolyTime_numVars_threeSAT))
      (pmul (pconst 6) computableInPolyTime_numClauses_threeSAT)
  have hN := hΦ.comp hN0
  have hu := pdiv hk hN
  have hv := pmod hk hN
  have hdirUV := (hΦ.prodMk (hu.prodMk hv)).comp computableInPolyTime_threeColorDirEdge
  have hdirVU := (hΦ.prodMk (hv.prodMk hu)).comp computableInPolyTime_threeColorDirEdge
  have hentry := (peq hu hv).not.and (hdirUV.or hdirVU)
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
  let I := threeSATToThreeColorable Φ
  have hI1 : I.1 = 3 + 2 * Φ.numVars + 6 * Φ.clauses.length := rfl
  have hpos : 0 < I.1 := by rw [hI1]; omega
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun k hk1 hk2 ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  have hu_lt : k / I.1 < I.1 := Nat.div_lt_of_lt_mul hk1
  have hv_lt : k % I.1 < I.1 := Nat.mod_lt k hpos
  let u : Fin I.1 := ⟨k / I.1, hu_lt⟩
  let v : Fin I.1 := ⟨k % I.1, hv_lt⟩
  have hmul : u.val * I.1 + v.val = k := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget := encodeFinGraph_getElem I u v
  simp only [hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, Function.comp_apply]
  rw [threeColor_adj_iff Φ u v]
  simp only [ne_eq, Fin.ext_iff, u, v, ← hI1]

/-- Polynomial-time many-one reduction from canonical 3-SAT to Graph 3-Colorability. -/
theorem polyTimeManyOneReducible_threeSAT_threeColorable :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage threeColorableLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToThreeColorable, computableInPolyTime_threeSATToThreeColorable,
      fun Φ ↦ (threeSATToThreeColorable_mem_iff Φ).symm⟩

/-- Graph 3-colorability (`threeColorableLanguage`) is unconditionally $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem threeColorableLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph threeColorableLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_threeColorable

/-- Graph 3-colorability (`threeColorableLanguage`) is unconditionally $\mathrm{NP}$-complete under
`SimpleGraph.encodeFinGraph`. -/
theorem threeColorableLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph threeColorableLanguage :=
  IsNPComplete.of_threeSAT_reducible threeColorableLanguage_inNP
    polyTimeManyOneReducible_threeSAT_threeColorable

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Graph 3-Colorability:
`threeColorableLanguage` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph` coincide. -/
theorem inP_threeColorableLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph threeColorableLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  threeColorableLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `threeSATToThreeColorable satWitnessThreeSAT` is
3-colorable. -/
theorem threeSATToThreeColorable_satWitness_mem :
    threeSATToThreeColorable satWitnessThreeSAT ∈ threeColorableLanguage :=
  (threeSATToThreeColorable_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness: `threeSATToThreeColorable unsatWitnessThreeSAT` is not
3-colorable. -/
theorem threeSATToThreeColorable_unsatWitness_not_mem :
    threeSATToThreeColorable unsatWitnessThreeSAT ∉ threeColorableLanguage :=
  fun h ↦
    unsatWitnessThreeSAT_not_mem ((threeSATToThreeColorable_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
