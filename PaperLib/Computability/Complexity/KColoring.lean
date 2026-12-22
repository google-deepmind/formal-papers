module

public import PaperLib.Computability.Complexity.ThreeColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Graph $k$-Colorability: $\mathrm{NP}$-Membership and Unconditional $\mathrm{NP}$-Completeness

Formalizes canonical Graph $k$-Colorability (`Computability.kColorableLanguage`) for every
palette size $k \in \mathbb{N}$ over `SimpleGraph.FinGraph` and `SimpleGraph.encodeFinGraph`
under standard Lean axioms:

1. **Language, monotonicity, complete-graph witnesses, and tractable small palettes**:
   defines `Computability.kColorableLanguage`, identifies $k = 3$ definitionally with
   `Computability.threeColorableLanguage`, constructs complete-graph non-vacuity witnesses
   `Computability.completeFinGraph`, and establishes polynomial-time tractability (`InP`) at
   $k = 0$ and $k = 1$.
2. **Uniform $\mathrm{NP}$-membership for all $k \in \mathbb{N}$**:
   proves `Computability.kColorableLanguage_inNP` via a polynomial-time one-hot vertex-palette
   verifier over `List Bool` witnesses of length $k \cdot |V|$.
3. **Complete-graph join reduction and unconditional $\mathrm{NP}$-completeness for $3 \le k$**:
   constructs the graph join $G \vee K_m$ (`Computability.joinCompleteFinGraph`), proves exact
   colorability preservation $(G \vee K_m)\text{-Colorable}(c + m) \leftrightarrow
   G\text{-Colorable}(c)$ and polynomial-time computability under `SimpleGraph.encodeFinGraph`,
   and deduces unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the
   $\mathrm{P} = \mathrm{NP}$ collapse criterion for every $k \ge 3$.

## Main declarations

- **Language & witnesses**: `Computability.kColorableLanguage`,
  `Computability.kColorableLanguage_def`, `Computability.mem_kColorableLanguage_iff`,
  `Computability.kColorableLanguage_three_eq`, `Computability.kColorableLanguage_mono`,
  `Computability.completeFinGraph`, `Computability.completeFinGraph_def`,
  `Computability.completeFinGraph_fst`, `Computability.completeFinGraph_snd`,
  `Computability.completeFinGraph_mem_kColorableLanguage`,
  `Computability.completeFinGraph_succ_not_mem_kColorableLanguage`,
  `Computability.exists_mem_and_not_mem_kColorableLanguage`.
- **Small-palette $\mathrm{P}$ base cases & general $\mathrm{NP}$-membership**:
  `Computability.mem_kColorableLanguage_zero_iff`, `Computability.kColorableLanguage_zero_inP`,
  `Computability.mem_kColorableLanguage_one_iff`, `Computability.kColorableLanguage_one_inP`,
  `Computability.kColorableLanguage_inNP`.
- **Join Karp reduction & $\mathrm{NP}$-completeness ($3 \le k$)**:
  `Computability.joinCompleteFinGraph`, `Computability.joinCompleteFinGraph_def`,
  `Computability.joinCompleteFinGraph_fst`, `Computability.joinCompleteFinGraph_adj_iff`,
  `Computability.joinCompleteFinGraph_adj_castAdd`,
  `Computability.joinCompleteFinGraph_adj_castAdd_natAdd`,
  `Computability.joinCompleteFinGraph_adj_natAdd_castAdd`,
  `Computability.joinCompleteFinGraph_adj_natAdd`,
  `Computability.colorable_joinCompleteFinGraph_iff`,
  `Computability.joinCompleteFinGraph_mem_kColorableLanguage_iff`,
  `Computability.computableInPolyTime_joinCompleteFinGraph`,
  `Computability.polyTimeManyOneReducible_kColorable_add`,
  `Computability.polyTimeManyOneReducible_kColorable_of_le`,
  `Computability.polyTimeManyOneReducible_threeColorable_kColorable`,
  `Computability.kColorableLanguage_isNPHard`,
  `Computability.kColorableLanguage_isNPComplete`,
  `Computability.inP_kColorableLanguage_iff_eq`.

## References

* Bijo S. Anand, Manoj Changat, Mitre C. Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla,
  *Partitions and covers in $Δ$ convexity*, arXiv:2501.16960 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Computability

/-! ### Section 1: Graph $k$-Colorability Language and Complete-Graph Witnesses -/

/-- The canonical Graph $k$-Colorability decision language over `SimpleGraph.FinGraph`: finite
simple graphs `I = ⟨n, G⟩` admitting a proper `Fin k`-coloring (`G.Colorable k`). -/
@[expose]
def kColorableLanguage (k : ℕ) : Set SimpleGraph.FinGraph := {I | I.2.Colorable k}

lemma kColorableLanguage_def (k : ℕ) :
    kColorableLanguage k = {I : SimpleGraph.FinGraph | I.2.Colorable k} := rfl

@[simp, grind =]
lemma mem_kColorableLanguage_iff {k : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ kColorableLanguage k ↔ I.2.Colorable k := Iff.rfl

/-- At palette size $k = 3$, `kColorableLanguage 3` coincides definitionally with
`threeColorableLanguage`. -/
theorem kColorableLanguage_three_eq : kColorableLanguage 3 = threeColorableLanguage := rfl

/-- Monotonicity of Graph $k$-Colorability in the palette size: if $k \le l$, every
$k$-colorable finite graph is $l$-colorable. -/
theorem kColorableLanguage_mono {k l : ℕ} (hkl : k ≤ l) :
    kColorableLanguage k ⊆ kColorableLanguage l :=
  fun _ hI ↦ hI.mono hkl

/-- The complete finite graph $K_k = \langle k, \top \rangle$ on $k$ vertices. -/
@[expose]
def completeFinGraph (k : ℕ) : SimpleGraph.FinGraph := ⟨k, ⊤⟩

lemma completeFinGraph_def (k : ℕ) : completeFinGraph k = ⟨k, ⊤⟩ := rfl

@[simp, grind =]
lemma completeFinGraph_fst (k : ℕ) : (completeFinGraph k).1 = k := rfl

@[simp, grind =]
lemma completeFinGraph_snd (k : ℕ) : (completeFinGraph k).2 = ⊤ := rfl

/-- For every $k \in \mathbb{N}$, the complete graph $K_k$ belongs to `kColorableLanguage k`. -/
theorem completeFinGraph_mem_kColorableLanguage (k : ℕ) :
    completeFinGraph k ∈ kColorableLanguage k :=
  ⟨SimpleGraph.selfColoring ⊤⟩

/-- For every $k \in \mathbb{N}$, the complete graph $K_{k + 1}$ does not belong to
`kColorableLanguage k`. -/
theorem completeFinGraph_succ_not_mem_kColorableLanguage (k : ℕ) :
    completeFinGraph (k + 1) ∉ kColorableLanguage k := by
  intro hc
  have hk := hc.card_le_of_pairwise_adj (id : Fin (k + 1) → Fin (k + 1)) fun _ _ hij ↦ hij
  simp at hk

/-- Non-vacuity for every $k \in \mathbb{N}$: `kColorableLanguage k` contains both yes- and
no-instances ($K_k$ and $K_{k + 1}$). -/
theorem exists_mem_and_not_mem_kColorableLanguage (k : ℕ) :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ kColorableLanguage k ∧ I₂ ∉ kColorableLanguage k :=
  ⟨completeFinGraph k, completeFinGraph (k + 1),
    completeFinGraph_mem_kColorableLanguage k,
    completeFinGraph_succ_not_mem_kColorableLanguage k⟩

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

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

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
  have haux : ∀ (L : List (Fin I.1)) (idx : ℕ) (hidx : idx < L.length),
      (L.flatMap f)[idx * I.1 + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[idx]'hidx))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hidx; cases hidx
    | cons a as ih =>
      intro idx hidx; cases idx with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (idx + 1) * I.1 + j.val - (f a).length = idx * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih idx (Nat.lt_of_succ_lt_succ hidx)
  have hres := haux (List.finRange I.1) i.val (by simp)
  have hdef := SimpleGraph.encodeFinGraph_def I
  simp only [hdef]
  rw [hres]
  simp [f]

private lemma getD_encodeFinGraph_eq (I : SimpleGraph.FinGraph) {idx : ℕ}
    (hidx : idx < I.1 * I.1) :
    (SimpleGraph.encodeFinGraph I).getD idx false = true ↔
      I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
        ⟨idx % I.1, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)⟩ := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
  let i : Fin I.1 := ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
  let j : Fin I.1 := ⟨idx % I.1, Nat.mod_lt idx hpos⟩
  have hmul : i.val * I.1 + j.val = idx := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1
  have hklen : idx < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; exact hidx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  have hg := encodeFinGraph_getElem I i j
  simp only [hmul] at hg
  dsimp only [i, j] at hg
  rw [hg]
  simp

private lemma getD_flatMap_const (n k : ℕ) (g : ℕ → List Bool) (hg : ∀ u, (g u).length = k)
    {u r : ℕ} (hu : u < n) (hr : r < k) :
    ((List.range n).flatMap g).getD (k * u + r) false = (g u).getD r false := by
  induction n with
  | zero => exact (Nat.not_lt_zero u hu).elim
  | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = k * n := by
      rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg a), List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hun : u < n
    · have hlt : k * u + r < ((List.range n).flatMap g).length := by
        rw [hlen]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      exact ih hun
    · obtain rfl : u = n := by omega
      have hge : ((List.range u).flatMap g).length ≤ k * u + r := by
        rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen,
        show k * u + r - k * u = r by omega, ← List.getD_eq_getElem?_getD]

/-! ### Section 3: Tractable Small Palettes ($k = 0, 1$) and General $\mathrm{NP}$-Membership -/

/-- A finite simple graph is $0$-colorable if and only if its vertex set is empty (`I.1 = 0`). -/
theorem mem_kColorableLanguage_zero_iff {I : SimpleGraph.FinGraph} :
    I ∈ kColorableLanguage 0 ↔ I.1 = 0 := by
  rw [mem_kColorableLanguage_iff]
  constructor
  · rintro ⟨C⟩
    by_contra hne
    exact (C ⟨0, Nat.pos_of_ne_zero hne⟩).elim0
  · intro h0
    exact ⟨SimpleGraph.Coloring.mk (fun u ↦ (h0 ▸ u).elim0) fun {u _} _ ↦ (h0 ▸ u).elim0⟩

/-- Graph $0$-Colorability belongs unconditionally to `InP SimpleGraph.encodeFinGraph`. -/
theorem kColorableLanguage_zero_inP : InP SimpleGraph.encodeFinGraph (kColorableLanguage 0) := by
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool
      (fun I ↦ decide ((SimpleGraph.encodeFinGraph I).length = 0)) :=
    peq (computableInPolyTime_length SimpleGraph.encodeFinGraph) (pconst 0)
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hd⟩
  rw [mem_kColorableLanguage_zero_iff, SimpleGraph.length_encodeFinGraph, decide_eq_true_eq,
    Nat.mul_eq_zero, or_self]

/-- A finite simple graph is $1$-colorable if and only if it is edgeless (`I.2 = ⊥`). -/
theorem mem_kColorableLanguage_one_iff {I : SimpleGraph.FinGraph} :
    I ∈ kColorableLanguage 1 ↔ I.2 = ⊥ := by
  rw [mem_kColorableLanguage_iff]
  constructor
  · rintro ⟨C⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact C.valid hadj (Subsingleton.elim _ _)
  · intro hbot
    refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {_ _} hadj ↦ ?_⟩
    rw [hbot] at hadj
    exact False.elim hadj

/-- Graph $1$-Colorability belongs unconditionally to `InP SimpleGraph.encodeFinGraph`. -/
theorem kColorableLanguage_one_inP : InP SimpleGraph.encodeFinGraph (kColorableLanguage 1) := by
  have hG0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hd := (computableInPolyTime_length SimpleGraph.encodeFinGraph).forall_lt
    (pgetD (pfst.comp hG0) psnd).not
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hd⟩
  rw [mem_kColorableLanguage_one_iff]
  simp only [List.all_eq_true, List.mem_range, SimpleGraph.length_encodeFinGraph,
    Bool.not_eq_true', Function.comp_apply]
  constructor
  · intro hbot idx hidx
    by_contra hne
    have htrue : (SimpleGraph.encodeFinGraph I).getD idx false = true :=
      Bool.eq_true_of_ne_false hne
    have hadj := (getD_encodeFinGraph_eq I hidx).mp htrue
    rw [hbot] at hadj
    exact hadj
  · intro hall
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    let idx := u.val * I.1 + v.val
    have hidx : idx < I.1 * I.1 := by dsimp only [idx]; nlinarith [u.isLt, v.isLt]
    have hdiv : idx / I.1 = u.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmod : idx % I.1 = v.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hu_eq : (⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩ : Fin I.1) = u := Fin.ext hdiv
    have hv_eq : (⟨idx % I.1, Nat.mod_lt idx hpos⟩ : Fin I.1) = v := Fin.ext hmod
    have htrue : (SimpleGraph.encodeFinGraph I).getD idx false = true := by
      rw [getD_encodeFinGraph_eq I hidx, hu_eq, hv_eq]
      exact hadj
    rw [hall idx hidx] at htrue
    exact Bool.noConfusion htrue

/-- For every palette size $k \in \mathbb{N}$, Graph $k$-Colorability (`kColorableLanguage k`)
belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem kColorableLanguage_inNP (k : ℕ) :
    InNP SimpleGraph.encodeFinGraph (kColorableLanguage k) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUU := encodeProdList encU unaryUnit
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    ((pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).comp
      computableInPolyTime_isqrt_unary).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hwUU : ComputableInPolyTime encUU (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp hw)
  have huUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hrUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hnUU : ComputableInPolyTime encUU unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    pfst.comp (pfst.comp hN)
  have hhasColor := hN.forall_lt
    ((pconst k).exists_lt (pgetD hwUU (padd (pmul (pconst k) huUU) hrUU)))
  have hadjBit := pgetD (pfst.comp hG) psnd
  have huIdx := pdiv huUU hnUU
  have hvIdx := pmod huUU hnUU
  have hbitU := pgetD hwUU (padd (pmul (pconst k) huIdx) hrUU)
  have hbitV := pgetD hwUU (padd (pmul (pconst k) hvIdx) hrUU)
  have hnoConflict := (pconst k).forall_lt (hbitU.and hbitV).not
  have hadjCheck := (pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).forall_lt
    (hadjBit.not.or hnoConflict)
  refine inNP_iff.mpr ⟨Polynomial.C k * Polynomial.X, _, hhasColor.and hadjCheck, fun I ↦ ?_⟩
  simp only [mem_kColorableLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_false_iff,
    Function.comp_apply]
  constructor
  · rintro ⟨C⟩
    let g : ℕ → List Bool := fun u ↦
      (List.range k).map fun r ↦ if h : u < I.1 then decide ((C ⟨u, h⟩).val = r) else false
    have hg : ∀ u, (g u).length = k := fun u ↦ by simp [g]
    let w := (List.range I.1).flatMap g
    have hwlen : w.length = k * I.1 := by
      simp only [w, List.length_flatMap, List.map_congr_left (fun u _ ↦ hg u),
        List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    have hwget : ∀ {u r : ℕ} (hu : u < I.1) (hr : r < k),
        w.getD (k * u + r) false = decide ((C ⟨u, hu⟩).val = r) := fun {u r} hu hr ↦ by
      rw [getD_flatMap_const I.1 k g hg hu hr]
      have hrg : r < (g u).length := by rw [hg]; exact hr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrg, Option.getD_some]
      simp [g, hu]
    refine ⟨w, ?_, ⟨fun u hu ↦ ?_, fun idx hidx ↦ ?_⟩⟩
    · rw [hwlen]
      exact Nat.mul_le_mul_left k (Nat.le_mul_self I.1)
    · refine ⟨(C ⟨u, hu⟩).val, (C ⟨u, hu⟩).isLt, ?_⟩
      rw [hwget hu (C ⟨u, hu⟩).isLt, decide_eq_true_eq]
    · by_cases hbit : (SimpleGraph.encodeFinGraph I).getD idx false = true
      · right
        intro r hr
        have hadj := (getD_encodeFinGraph_eq I hidx).mp hbit
        have hu_lt : idx / I.1 < I.1 := Nat.div_lt_of_lt_mul hidx
        have hv_lt : idx % I.1 < I.1 :=
          Nat.mod_lt idx (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)
        rw [hwget hu_lt hr, hwget hv_lt hr]
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨hru, hrv⟩
        have hcu : (C ⟨idx / I.1, hu_lt⟩).val = r :=
          of_decide_eq_true (Bool.eq_true_of_ne_false hru)
        have hcv : (C ⟨idx % I.1, hv_lt⟩).val = r :=
          of_decide_eq_true (Bool.eq_true_of_ne_false hrv)
        exact C.valid hadj (Fin.ext (hcu.trans hcv.symm))
      · left; exact Bool.eq_false_iff.mpr hbit
  · rintro ⟨w, _, ⟨hhas, hadj⟩⟩
    let col (u : Fin I.1) : Fin k :=
      ⟨Classical.choose (hhas u.val u.isLt), (Classical.choose_spec (hhas u.val u.isLt)).1⟩
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv heq ↦ ?_⟩
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    let idx := u.val * I.1 + v.val
    have hidx : idx < I.1 * I.1 := by dsimp only [idx]; nlinarith [u.isLt, v.isLt]
    have hdiv : idx / I.1 = u.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmod : idx % I.1 = v.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hu_eq : (⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩ : Fin I.1) = u := Fin.ext hdiv
    have hv_eq : (⟨idx % I.1, Nat.mod_lt idx hpos⟩ : Fin I.1) = v := Fin.ext hmod
    have htrue : (SimpleGraph.encodeFinGraph I).getD idx false = true := by
      rw [getD_encodeFinGraph_eq I hidx, hu_eq, hv_eq]
      exact huv
    rcases hadj idx hidx with hno | hdiff
    · rw [hno] at htrue
      exact Bool.noConfusion htrue
    · let r := (col u).val
      have hr_lt : r < k := (col u).isLt
      have hru : w.getD (k * u.val + r) false = true :=
          (Classical.choose_spec (hhas u.val u.isLt)).2
      have hrv : w.getD (k * v.val + r) false = true := by
        have hr_eq : r = (col v).val := congrArg Fin.val heq
        rw [hr_eq]
        exact (Classical.choose_spec (hhas v.val v.isLt)).2
      have hconf := hdiff r hr_lt
      rw [hdiv, hmod, hru, hrv] at hconf
      rcases hconf with h | h <;> exact Bool.noConfusion h

/-! ### Section 4: Complete-Graph Join Reduction and $\mathrm{NP}$-Completeness ($3 \le k$) -/

/-- Graph join $G \vee K_m$ of a finite simple graph $I = \langle n, G \rangle$ with a complete
graph $K_m$ on $m$ fresh vertices $\{n, \dots, n + m - 1\}$: vertices below $n$ inherit adjacency
from $G$, vertices in $\{n, \dots, n + m - 1\}$ form an $m$-clique, and every vertex below $n$ is
adjacent to every vertex in $\{n, \dots, n + m - 1\}$. -/
@[expose]
def joinCompleteFinGraph (m : ℕ) (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨I.1 + m,
    { Adj := fun u v ↦
        if h : u.val < I.1 ∧ v.val < I.1 then I.2.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else u ≠ v
      symm := ⟨fun u v huv ↦ by
        split_ifs at huv ⊢ with h1 h2 h3
        · exact I.2.symm.symm _ _ huv
        · exact False.elim (h2 ⟨h1.2, h1.1⟩)
        · exact False.elim (h1 ⟨h3.2, h3.1⟩)
        · exact huv.symm⟩
      loopless := ⟨fun u hu ↦ by
        split_ifs at hu with h
        · exact I.2.loopless.irrefl _ hu
        · exact hu rfl⟩ }⟩

lemma joinCompleteFinGraph_def (m : ℕ) (I : SimpleGraph.FinGraph) :
    (joinCompleteFinGraph m I).1 = I.1 + m ∧
      ∀ u v : Fin (I.1 + m), (joinCompleteFinGraph m I).2.Adj u v ↔
        if h : u.val < I.1 ∧ v.val < I.1 then I.2.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else u ≠ v :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =]
lemma joinCompleteFinGraph_fst (m : ℕ) (I : SimpleGraph.FinGraph) :
    (joinCompleteFinGraph m I).1 = I.1 + m := rfl

/-- Explicit adjacency characterization for `joinCompleteFinGraph m I`. -/
theorem joinCompleteFinGraph_adj_iff (m : ℕ) (I : SimpleGraph.FinGraph)
    (u v : Fin (I.1 + m)) :
    (joinCompleteFinGraph m I).2.Adj u v ↔
      if h : u.val < I.1 ∧ v.val < I.1 then I.2.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else u ≠ v := Iff.rfl

@[simp]
lemma joinCompleteFinGraph_adj_castAdd (m : ℕ) (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (joinCompleteFinGraph m I).2.Adj (Fin.castAdd m u) (Fin.castAdd m v) ↔ I.2.Adj u v := by
  rw [joinCompleteFinGraph_adj_iff]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨u.isLt, v.isLt⟩)

@[simp]
lemma joinCompleteFinGraph_adj_castAdd_natAdd (m : ℕ) (I : SimpleGraph.FinGraph)
    (u : Fin I.1) (j : Fin m) :
    (joinCompleteFinGraph m I).2.Adj (Fin.castAdd m u) (Fin.natAdd I.1 j) := by
  rw [joinCompleteFinGraph_adj_iff]
  split_ifs with h
  · have hlt := h.2
    simp only [Fin.val_natAdd] at hlt
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hu := u.isLt
    omega

@[simp]
lemma joinCompleteFinGraph_adj_natAdd_castAdd (m : ℕ) (I : SimpleGraph.FinGraph)
    (j : Fin m) (u : Fin I.1) :
    (joinCompleteFinGraph m I).2.Adj (Fin.natAdd I.1 j) (Fin.castAdd m u) :=
  (joinCompleteFinGraph m I).2.symm.symm _ _ (joinCompleteFinGraph_adj_castAdd_natAdd m I u j)

@[simp]
lemma joinCompleteFinGraph_adj_natAdd (m : ℕ) (I : SimpleGraph.FinGraph) (i j : Fin m) :
    (joinCompleteFinGraph m I).2.Adj (Fin.natAdd I.1 i) (Fin.natAdd I.1 j) ↔ i ≠ j := by
  rw [joinCompleteFinGraph_adj_iff]
  split_ifs with h
  · have hlt := h.1
    simp only [Fin.val_natAdd] at hlt
    omega
  · simp [Fin.ext_iff]

/-- Exact colorability preservation under joining with $K_m$: for all $c, m \in \mathbb{N}$, the
join $G \vee K_m$ is $(c + m)$-colorable if and only if $G$ is $c$-colorable. -/
theorem colorable_joinCompleteFinGraph_iff (c m : ℕ) (I : SimpleGraph.FinGraph) :
    (joinCompleteFinGraph m I).2.Colorable (c + m) ↔ I.2.Colorable c := by
  classical
  constructor
  · rintro ⟨C⟩
    let f : Fin m → Fin (c + m) := fun j ↦ C (Fin.natAdd I.1 j)
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact C.valid ((joinCompleteFinGraph_adj_natAdd m I i j).mpr hne) hij
    let S : Finset (Fin (c + m)) := Finset.univ.image f
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let T : Finset (Fin (c + m)) := Finset.univ \ S
    have hTcard : Fintype.card T = c := by
      rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hScard]
      omega
    let e : T ≃ Fin c := Fintype.equivFinOfCardEq hTcard
    have hu_mem : ∀ u : Fin I.1, C (Fin.castAdd m u) ∈ T := by
      intro u
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      exact C.valid (joinCompleteFinGraph_adj_castAdd_natAdd m I u j) hj.symm
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ e ⟨C (Fin.castAdd m u), hu_mem u⟩)
      fun {u v} huv heq ↦ ?_⟩
    have hsub := e.injective heq
    have hcol := congrArg Subtype.val hsub
    exact C.valid ((joinCompleteFinGraph_adj_castAdd m I u v).mpr huv) hcol
  · rintro ⟨C⟩
    let col : Fin (I.1 + m) → Fin (c + m) := fun u ↦
      if hu : u.val < I.1 then Fin.castAdd m (C ⟨u.val, hu⟩)
      else Fin.natAdd c ⟨u.val - I.1, by omega⟩
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
    change (if h : u.val < I.1 ∧
        v.val < I.1 then I.2.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else u ≠ v) at hadj
    by_cases hu : u.val < I.1 <;> by_cases hv : v.val < I.1
    · split_ifs at hadj with h
      · dsimp only [col] at heq
        simp only [hu, hv, ↓reduceDIte] at heq
        have hval : (C ⟨u.val, hu⟩).val = (C ⟨v.val, hv⟩).val := by
          simpa [Fin.ext_iff] using heq
        exact C.valid hadj (Fin.ext hval)
      · exact False.elim (h ⟨hu, hv⟩)
    · dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := (C ⟨u.val, hu⟩).isLt
      omega
    · dsimp only [col] at heq
      simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := (C ⟨v.val, hv⟩).isLt
      omega
    · split_ifs at hadj with h
      · exact False.elim (hu h.1)
      · dsimp only [col] at heq
        simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Fin.val_natAdd] at heq
        exact hadj (Fin.ext (by omega))

/-- For $3 \le k$, joining $K_{k - 3}$ reduces `threeColorableLanguage` to
`kColorableLanguage k`. -/
theorem joinCompleteFinGraph_mem_kColorableLanguage_iff {k : ℕ} (hk : 3 ≤ k)
    (I : SimpleGraph.FinGraph) :
    joinCompleteFinGraph (k - 3) I ∈ kColorableLanguage k ↔ I ∈ threeColorableLanguage := by
  rw [mem_kColorableLanguage_iff, mem_threeColorableLanguage_iff]
  have hiff := colorable_joinCompleteFinGraph_iff 3 (k - 3) I
  rwa [show 3 + (k - 3) = k by omega] at hiff

/-- For every $m \in \mathbb{N}$, the complete-graph join `joinCompleteFinGraph m` is computable
in deterministic polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_joinCompleteFinGraph (m : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (joinCompleteFinGraph m) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hG0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
        dsimp only [Function.comp_apply]
        rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hM0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1 + m) := padd hn0 (pconst m)
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph q.1) := pfst.comp hG0
  have hn : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1) :=
    pfst.comp hn0
  have hM : ComputableInPolyTime enc unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1 + m) := pfst.comp hM0
  have hk : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.2) := psnd
  have hu := pdiv hk hM
  have hv := pmod hk hM
  have hentry := ComputableInPolyTime.ite ((plt hu hn).and (plt hv hn))
    (pgetD hG (padd (pmul hu hn) hv)) (peq hu hv).not
  refine ((pmul hM0 hM0).build_bool_list hentry).of_encode_eq fun I ↦ ?_
  let J := joinCompleteFinGraph m I
  have hJ1 : J.1 = I.1 + m := rfl
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun idx hidx1 hidx2 ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hidx1
  change idx < J.1 * J.1 at hidx1
  have hpos : 0 < J.1 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hidx1
    exact Nat.not_lt_zero _ hidx1
  have hu_lt : idx / J.1 < J.1 := Nat.div_lt_of_lt_mul hidx1
  have hv_lt : idx % J.1 < J.1 := Nat.mod_lt idx hpos
  let u : Fin J.1 := ⟨idx / J.1, hu_lt⟩
  let v : Fin J.1 := ⟨idx % J.1, hv_lt⟩
  have hmul : u.val * J.1 + v.val = idx := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx J.1
  have hget := encodeFinGraph_getElem J u v
  simp only [hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  have hdec : (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) = true ↔ J.2.Adj u v := by
    simp
  rw [hdec]
  change (if h : u.val < I.1 ∧ v.val < I.1 then I.2.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else u ≠ v) ↔
    (if (decide (u.val < I.1) && decide (v.val < I.1)) = true then
      (SimpleGraph.encodeFinGraph I).getD (u.val * I.1 + v.val) false
     else !decide (u.val = v.val)) = true
  by_cases hboth : u.val < I.1 ∧ v.val < I.1
  · have hcond : (decide (u.val < I.1) && decide (v.val < I.1)) = true := by simp [hboth]
    simp only [hcond, ↓reduceIte]
    split_ifs
    have hposI : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hboth.1
    have hidxI : u.val * I.1 + v.val < I.1 * I.1 := by nlinarith [hboth.1, hboth.2]
    have hdivI : (u.val * I.1 + v.val) / I.1 = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hposI, Nat.div_eq_of_lt hboth.2, add_zero]
    have hmodI : (u.val * I.1 + v.val) % I.1 = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hboth.2]
    have huI :
        (⟨(u.val * I.1 + v.val) / I.1, Nat.div_lt_of_lt_mul hidxI⟩ : Fin I.1) = ⟨u.val, hboth.1⟩ :=
      Fin.ext hdivI
    have hvI :
        (⟨(u.val * I.1 + v.val) % I.1, Nat.mod_lt _ hposI⟩ : Fin I.1) = ⟨v.val, hboth.2⟩ :=
      Fin.ext hmodI
    rw [getD_encodeFinGraph_eq I hidxI, huI, hvI]
  · have hcond : (decide (u.val < I.1) && decide (v.val < I.1)) = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hboth
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    simp [Fin.ext_iff]

/-- Polynomial-time many-one reduction from Graph $c$-Colorability to Graph $(c + m)$-Colorability
for all $c, m \in \mathbb{N}$. -/
theorem polyTimeManyOneReducible_kColorable_add (c m : ℕ) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableLanguage c) (kColorableLanguage (c + m)) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨joinCompleteFinGraph m, computableInPolyTime_joinCompleteFinGraph m,
      fun I ↦ (colorable_joinCompleteFinGraph_iff c m I).symm⟩

/-- Polynomial-time many-one reduction from Graph $c$-Colorability to Graph $k$-Colorability
whenever $c \le k$. -/
theorem polyTimeManyOneReducible_kColorable_of_le {c k : ℕ} (hck : c ≤ k) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableLanguage c) (kColorableLanguage k) := by
  rw [show k = c + (k - c) by omega]
  exact polyTimeManyOneReducible_kColorable_add c (k - c)

/-- Polynomial-time many-one reduction from Graph 3-Colorability to Graph $k$-Colorability for
every $k \ge 3$. -/
theorem polyTimeManyOneReducible_threeColorable_kColorable {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      threeColorableLanguage (kColorableLanguage k) := by
  rw [← kColorableLanguage_three_eq]
  exact polyTimeManyOneReducible_kColorable_of_le hk

/-- For every palette size $k \ge 3$, Graph $k$-Colorability (`kColorableLanguage k`) is
unconditionally $\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`. -/
theorem kColorableLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard SimpleGraph.encodeFinGraph (kColorableLanguage k) :=
  threeColorableLanguage_isNPHard.of_manyOneReducible
    (polyTimeManyOneReducible_threeColorable_kColorable hk)

/-- For every palette size $k \ge 3$, Graph $k$-Colorability (`kColorableLanguage k`) is
unconditionally $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem kColorableLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete SimpleGraph.encodeFinGraph (kColorableLanguage k) :=
  isNPComplete_iff.mpr ⟨kColorableLanguage_inNP k, kColorableLanguage_isNPHard hk⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Graph $k$-Colorability ($k \ge 3$):
`kColorableLanguage k` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph` coincide. -/
theorem inP_kColorableLanguage_iff_eq {k : ℕ} (hk : 3 ≤ k) :
    InP SimpleGraph.encodeFinGraph (kColorableLanguage k) ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  (kColorableLanguage_isNPComplete hk).inP_iff_eq

end Computability
