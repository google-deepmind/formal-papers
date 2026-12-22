module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Finite List-Colorable Graphs and Polynomial-Time $\le 2$-List-Colorability

This module formalizes finite list-coloring instances (`SimpleGraph.FinListGraph`), their canonical
disjoint-sum bit encodings (`SimpleGraph.encodeFinListBits`, `SimpleGraph.encodeFinListGraph`), and
the Kratochvíl--Tuza theorem that $\le 2$-list-colorability with fixed palette size `k : ℕ` lies in
`Computability.InP` (`SimpleGraph.inP_twoListColorableLanguage`).

Internally, the reduction maps each `1 ≤ |L(v)| ≤ 2` instance to a skew-symmetric implication
relation on `Fin n × Bool` whose transitive closure is computed in polynomial time on a multi-stack
Turing machine via bounded unary iteration (`Computability.iterUnary`) over Floyd--Warshall matrix
squaring steps.

## Main declarations

- **Carriers, encodings, and languages**: `SimpleGraph.FinListGraph`,
  `SimpleGraph.encodeFinListBits`, `SimpleGraph.encodeFinListBits_def`,
  `SimpleGraph.length_encodeFinListBits`, `SimpleGraph.getD_encodeFinGraph`,
  `SimpleGraph.getD_encodeFinListBits`, `SimpleGraph.encodeFinListGraph`,
  `SimpleGraph.encodeFinListGraph_def`, `SimpleGraph.length_encodeFinListGraph`,
  `SimpleGraph.encodeFinListGraph_injective`, `SimpleGraph.finListColorableLanguage`,
  `SimpleGraph.finListColorableLanguage_def`, `SimpleGraph.mem_finListColorableLanguage_iff`,
  `SimpleGraph.twoListColorableLanguage`, `SimpleGraph.twoListColorableLanguage_def`,
  `SimpleGraph.mem_twoListColorableLanguage_iff`.
- **Decision algorithm and $\mathrm{P}$ membership**: `SimpleGraph.decideAtMostTwoListBits`,
  `SimpleGraph.decideAtMostTwoListBits_def`, `SimpleGraph.decideFinListGraphTwo`,
  `SimpleGraph.decideFinListGraphTwo_def`, `SimpleGraph.decideAtMostTwoListBits_encode_eq_true_iff`,
  `SimpleGraph.decideAtMostTwoListBits_encode_iff_hasListColoring_of_card_le_two`,
  `SimpleGraph.computableInPolyTime_decideAtMostTwoListBits`,
  `SimpleGraph.computableInPolyTime_decideFinListGraphTwo`,
  `SimpleGraph.inP_twoListColorableLanguage`.
- **Witnesses**: `SimpleGraph.c4TwoListWitness`, `SimpleGraph.c4TwoListWitness_def`,
  `SimpleGraph.k3TwoListWitness`, `SimpleGraph.k3TwoListWitness_def`,
  `SimpleGraph.c4TwoListWitness_mem_twoListColorableLanguage`,
  `SimpleGraph.k3TwoListWitness_not_mem_twoListColorableLanguage`,
  `SimpleGraph.exists_mem_and_not_mem_twoListColorableLanguage`.

## References

* Nicholas Crawford, Sogol Jahanbekam, *3-colorability of graphs with minimum degree at least
  6*, arXiv:2104.06547 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Part 1: Private Skew-Symmetric Implication Consistency Helper -/

private abbrev TwoSATLit (n : ℕ) : Type := Fin n × Bool

private def twoSATLitNeg {n : ℕ} (l : TwoSATLit n) : TwoSATLit n := (l.1, !l.2)

private lemma twoSATLitNeg_mk {n : ℕ} (v : Fin n) (b : Bool) :
    twoSATLitNeg (v, b) = (v, !b) := rfl

private lemma reflTransGen_skew {n : ℕ} {Imp : TwoSATLit n → TwoSATLit n → Prop}
    (hskew : ∀ l₁ l₂, Imp l₁ l₂ ↔ Imp (twoSATLitNeg l₂) (twoSATLitNeg l₁))
    {l₁ l₂ : TwoSATLit n} (h : Relation.ReflTransGen Imp l₁ l₂) :
    Relation.ReflTransGen Imp (twoSATLitNeg l₂) (twoSATLitNeg l₁) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head ((hskew b c).mp hbc) ih

private lemma skew_extend_one {n : ℕ} {Imp : TwoSATLit n → TwoSATLit n → Prop}
    (hskew : ∀ l₁ l₂, Imp l₁ l₂ ↔ Imp (twoSATLitNeg l₂) (twoSATLitNeg l₁))
    (hno : ∀ v : Fin n, ¬ (Relation.ReflTransGen Imp (v, false) (v, true) ∧
      Relation.ReflTransGen Imp (v, true) (v, false)))
    (S : Set (TwoSATLit n))
    (hclosed : ∀ a b, a ∈ S → Relation.ReflTransGen Imp a b → b ∈ S)
    (hcons : ∀ v : Fin n, ¬ ((v, false) ∈ S ∧ (v, true) ∈ S))
    (v : Fin n) :
    ∃ S' : Set (TwoSATLit n),
      S ⊆ S' ∧
      (∀ a b, a ∈ S' → Relation.ReflTransGen Imp a b → b ∈ S') ∧
      (∀ w : Fin n, ¬ ((w, false) ∈ S' ∧ (w, true) ∈ S')) ∧
      ((v, false) ∈ S' ∨ (v, true) ∈ S') := by
  let R := Relation.ReflTransGen Imp
  by_cases hv : (v, false) ∈ S ∨ (v, true) ∈ S
  · exact ⟨S, Set.Subset.rfl, hclosed, hcons, hv⟩
  push Not at hv
  rcases hv with ⟨hvf, hvt⟩
  have htry : ∀ b : Bool,
      (∃ w : Fin n, (w, false) ∈ (S ∪ {l | R (v, b) l}) ∧
        (w, true) ∈ (S ∪ {l | R (v, b) l})) →
      R (v, b) (v, !b) := by
    rintro b ⟨w, hw0, hw1⟩
    rcases hw0 with hw0S | hw0R <;> rcases hw1 with hw1S | hw1R
    · exact (hcons w ⟨hw0S, hw1S⟩).elim
    · have hcontra : R (twoSATLitNeg (w, true)) (twoSATLitNeg (v, b)) :=
        reflTransGen_skew hskew hw1R
      simp only [twoSATLitNeg_mk, Bool.not_true] at hcontra
      have hin := hclosed (w, false) (v, !b) hw0S hcontra
      cases b <;> [exact (hvt hin).elim; exact (hvf hin).elim]
    · have hcontra : R (twoSATLitNeg (w, false)) (twoSATLitNeg (v, b)) :=
        reflTransGen_skew hskew hw0R
      simp only [twoSATLitNeg_mk, Bool.not_false] at hcontra
      have hin := hclosed (w, true) (v, !b) hw1S hcontra
      cases b <;> [exact (hvt hin).elim; exact (hvf hin).elim]
    · have hcontra : R (twoSATLitNeg (w, true)) (twoSATLitNeg (v, b)) :=
        reflTransGen_skew hskew hw1R
      simp only [twoSATLitNeg_mk, Bool.not_true] at hcontra
      exact Relation.ReflTransGen.trans hw0R hcontra
  have hcl : ∀ b : Bool, ∀ a c, a ∈ (S ∪ {l | R (v, b) l}) → R a c →
      c ∈ (S ∪ {l | R (v, b) l}) := fun b a c ha hac ↦
    ha.elim (fun hS ↦ Or.inl (hclosed a c hS hac))
      (fun hR ↦ Or.inr (Relation.ReflTransGen.trans hR hac))
  by_cases hcf : ∃ w : Fin n,
      (w, false) ∈ (S ∪ {l | R (v, false) l}) ∧ (w, true) ∈ (S ∪ {l | R (v, false) l})
  · have hft : R (v, false) (v, true) := htry false hcf
    refine ⟨S ∪ {l | R (v, true) l}, Set.subset_union_left, hcl true, fun w hw ↦ ?_,
      Or.inr (Or.inr Relation.ReflTransGen.refl)⟩
    exact hno v ⟨hft, htry true ⟨w, hw⟩⟩
  · push Not at hcf
    exact ⟨S ∪ {l | R (v, false) l}, Set.subset_union_left, hcl false,
      fun w ⟨hf, ht⟩ ↦ hcf w hf ht, Or.inl (Or.inr Relation.ReflTransGen.refl)⟩

private lemma exists_assignment_of_skewSymmetric_imp_iff {n : ℕ}
    (Imp : TwoSATLit n → TwoSATLit n → Prop)
    (hskew : ∀ l₁ l₂, Imp l₁ l₂ ↔ Imp (twoSATLitNeg l₂) (twoSATLitNeg l₁)) :
    (∃ τ : Fin n → Bool, ∀ l₁ l₂, Imp l₁ l₂ → τ l₁.1 = l₁.2 → τ l₂.1 = l₂.2) ↔
      ∀ v : Fin n, ¬ (Relation.ReflTransGen Imp (v, false) (v, true) ∧
        Relation.ReflTransGen Imp (v, true) (v, false)) := by
  constructor
  · rintro ⟨τ, hτ⟩ v ⟨hft, htf⟩
    have hreach : ∀ {a b : TwoSATLit n}, Relation.ReflTransGen Imp a b →
        τ a.1 = a.2 → τ b.1 = b.2 := fun h ha ↦ by
      induction h with
      | refl => exact ha
      | tail _ hbc ih => exact hτ _ _ hbc ih
    cases hv : τ v
    · have h1 := hreach hft hv; rw [hv] at h1; exact Bool.noConfusion h1
    · have h1 := hreach htf hv; rw [hv] at h1; exact Bool.noConfusion h1
  · intro hno
    have hex : ∀ m : ℕ, m ≤ n →
        ∃ S : Set (TwoSATLit n),
          (∀ a b, a ∈ S → Relation.ReflTransGen Imp a b → b ∈ S) ∧
          (∀ w : Fin n, ¬ ((w, false) ∈ S ∧ (w, true) ∈ S)) ∧
          (∀ v : Fin n, v.val < m → (v, false) ∈ S ∨ (v, true) ∈ S) := by
      intro m hm
      induction m with
      | zero => exact ⟨∅, fun _ _ h ↦ h.elim, fun _ h ↦ h.1, fun _ hv ↦ (Nat.not_lt_zero _ hv).elim⟩
      | succ m ih =>
        obtain ⟨S₁, hcl₁, hcons₁, hcov₁⟩ := ih (Nat.le_of_succ_le hm)
        let vm : Fin n := ⟨m, hm⟩
        obtain ⟨S₂, hsub, hcl₂, hcons₂, hvm⟩ :=
          skew_extend_one hskew hno S₁ hcl₁ hcons₁ vm
        refine ⟨S₂, hcl₂, hcons₂, fun v hv ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
        · exact (hcov₁ v hlt).imp (fun h ↦ hsub h) (fun h ↦ hsub h)
        · have hveq : v = vm := Fin.ext heq
          simpa [hveq] using hvm
    obtain ⟨S, hcl, hcons, hcov⟩ := hex n le_rfl
    classical
    let τ : Fin n → Bool := fun v ↦ decide ((v, true) ∈ S)
    have hτ_iff : ∀ l : TwoSATLit n, τ l.1 = l.2 ↔ l ∈ S := by
      rintro ⟨v, b⟩
      cases b
      · simp only [τ, decide_eq_false_iff_not]
        exact ⟨fun hnt ↦ (hcov v v.isLt).resolve_right hnt, fun hf ht ↦ hcons v ⟨hf, ht⟩⟩
      · simp [τ]
    exact ⟨τ, fun l₁ l₂ himp hl₁ ↦
      (hτ_iff l₂).mpr (hcl l₁ l₂ ((hτ_iff l₁).mp hl₁) (Relation.ReflTransGen.single himp))⟩

/-! ### Part 2: `FinListGraph`, Encodings, and Languages -/

/-- Canonical carrier for finite list-coloring instances with color palette `Fin k`: a vertex
count `n : ℕ`, a simple graph on `Fin n`, and a list assignment `Fin n → Finset (Fin k)`. -/
abbrev FinListGraph (k : ℕ) : Type :=
  Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Finset (Fin k))

/-- Row-major `n * k` Boolean encoding of a finite list assignment `L : Fin n → Finset (Fin k)`. -/
noncomputable def encodeFinListBits {k n : ℕ} (L : Fin n → Finset (Fin k)) : List Bool :=
  (List.finRange n).flatMap fun v ↦ (List.finRange k).map fun c ↦ decide (c ∈ L v)

/-- Definitional unfolding of `SimpleGraph.encodeFinListBits`. -/
lemma encodeFinListBits_def {k n : ℕ} (L : Fin n → Finset (Fin k)) :
    encodeFinListBits L =
      (List.finRange n).flatMap fun v ↦ (List.finRange k).map fun c ↦ decide (c ∈ L v) := by
  rfl

@[simp, grind =]
lemma length_encodeFinListBits {k n : ℕ} (L : Fin n → Finset (Fin k)) :
    (encodeFinListBits (k := k) (n := n) L).length = n * k := by
  simp [encodeFinListBits, List.length_flatMap, List.sum_replicate]

private lemma getElem_flatMap_finRange {n m : ℕ} (f : Fin n → List Bool)
    (hf : ∀ i, (f i).length = m) (i : Fin n) (j : Fin m) :
    ((List.finRange n).flatMap f)[i.val * m + j.val]'(by
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hf a), List.map_const',
          List.length_finRange, List.sum_replicate, smul_eq_mul]
        nlinarith [i.isLt, j.isLt]) =
      (f i)[j.val]'(by rw [hf]; exact j.isLt) := by
  have haux : ∀ (L : List (Fin n)) (r : ℕ) (hr : r < L.length),
      (L.flatMap f)[r * m + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hf a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          nlinarith [j.isLt]) =
        (f (L[r]'hr))[j.val]'(by rw [hf]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hr; cases hr
    | cons a as ih =>
      intro r hr; cases r with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hf]; exact j.isLt)]
      | succ r =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf]; nlinarith)]
        have hsub : (r + 1) * m + j.val - (f a).length = r * m + j.val := by
          rw [hf, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih r (Nat.lt_of_succ_lt_succ hr)
  simpa using haux (List.finRange n) i.val (by simp)

/-- Bit-lookup formula for `SimpleGraph.encodeFinGraph`. -/
@[grind =]
lemma getD_encodeFinGraph (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have hlt : i.val * I.1 + j.val < (encodeFinGraph I).length := by
    rw [length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [encodeFinGraph_def]
  rw [getElem_flatMap_finRange f hlen i j]
  simp [f]

/-- Bit-lookup formula for `SimpleGraph.encodeFinListBits`. -/
@[grind =]
lemma getD_encodeFinListBits {k n : ℕ} (L : Fin n → Finset (Fin k)) (v : Fin n) (c : Fin k) :
    (encodeFinListBits L).getD (v.val * k + c.val) false = decide (c ∈ L v) := by
  let f : Fin n → List Bool := fun a ↦ (List.finRange k).map fun d ↦ decide (d ∈ L a)
  have hlen : ∀ a, (f a).length = k := fun _ ↦ by simp [f]
  have hlt : v.val * k + c.val < (encodeFinListBits L).length := by
    rw [length_encodeFinListBits]; nlinarith [v.isLt, c.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [encodeFinListBits_def]
  rw [getElem_flatMap_finRange f hlen v c]
  simp [f]

/-- Canonical disjoint-sum bit-string encoding of a finite list-coloring instance
`FinListGraph k`. -/
noncomputable def encodeFinListGraph {k : ℕ} (I : FinListGraph k) : List (Bool ⊕ Bool) :=
  Computability.encodeProdList encodeFinGraph encodeFinListBits (⟨I.1, I.2.1⟩, I.2.2)

/-- Definitional unfolding of `SimpleGraph.encodeFinListGraph`. -/
lemma encodeFinListGraph_def {k : ℕ} (I : FinListGraph k) :
    encodeFinListGraph I =
      Computability.encodeProdList encodeFinGraph encodeFinListBits (⟨I.1, I.2.1⟩, I.2.2) := by
  rfl

@[simp, grind =]
lemma length_encodeFinListGraph {k : ℕ} (I : FinListGraph k) :
    (encodeFinListGraph (k := k) I).length = I.1 * I.1 + I.1 * k := by
  simp [encodeFinListGraph_def, length_encodeFinGraph, length_encodeFinListBits]

/-- `SimpleGraph.encodeFinListGraph` is injective for every `k : ℕ` (including `k = 0`). -/
theorem encodeFinListGraph_injective (k : ℕ) :
    Function.Injective (encodeFinListGraph (k := k)) := by
  rintro ⟨n₁, G₁, L₁⟩ ⟨n₂, G₂, L₂⟩ heq
  have hg : encodeFinGraph ⟨n₁, G₁⟩ = encodeFinGraph ⟨n₂, G₂⟩ := by
    have h := congrArg (List.filterMap Sum.getLeft?) heq
    simpa [encodeFinListGraph_def, Computability.encodeProdList_apply,
      Function.comp_def] using h
  have hl : encodeFinListBits L₁ = encodeFinListBits L₂ := by
    have h := congrArg (List.filterMap Sum.getRight?) heq
    simpa [encodeFinListGraph_def, Computability.encodeProdList_apply,
      Function.comp_def] using h
  have hfg := encodeFinGraph_injective hg
  cases hfg
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun v ↦ Finset.ext fun c ↦ ?_)))
  have hbit := congrArg (fun bs ↦ bs.getD (v.val * k + c.val) false) hl
  rw [getD_encodeFinListBits, getD_encodeFinListBits] at hbit
  exact decide_eq_decide.mp hbit

/-- Decision language of finite `L`-list-colorable graphs with color palette `Fin k`. -/
def finListColorableLanguage (k : ℕ) : Set (FinListGraph k) :=
  {I | I.2.1.HasListColoring I.2.2}

/-- Definitional unfolding of `SimpleGraph.finListColorableLanguage`. -/
lemma finListColorableLanguage_def (k : ℕ) :
    finListColorableLanguage k = {I : FinListGraph k | I.2.1.HasListColoring I.2.2} := by
  rfl

@[simp, grind =]
lemma mem_finListColorableLanguage_iff {k : ℕ} {I : FinListGraph k} :
    I ∈ finListColorableLanguage k ↔ I.2.1.HasListColoring I.2.2 := by rfl

/-- Decision language of finite $\le 2$-list-colorable graphs with color palette `Fin k`. -/
def twoListColorableLanguage (k : ℕ) : Set (FinListGraph k) :=
  {I | (∀ v, (I.2.2 v).card ≤ 2) ∧ I.2.1.HasListColoring I.2.2}

/-- Definitional unfolding of `SimpleGraph.twoListColorableLanguage`. -/
lemma twoListColorableLanguage_def (k : ℕ) :
    twoListColorableLanguage k =
      {I : FinListGraph k | (∀ v, (I.2.2 v).card ≤ 2) ∧ I.2.1.HasListColoring I.2.2} := by
  rfl

@[simp, grind =]
lemma mem_twoListColorableLanguage_iff {k : ℕ} {I : FinListGraph k} :
    I ∈ twoListColorableLanguage k ↔
      (∀ v, (I.2.2 v).card ≤ 2) ∧ I.2.1.HasListColoring I.2.2 := by rfl

/-! ### Part 3: Bit-Level Decision Procedure and Floyd--Warshall Transitive Closure -/

private def firstColorFrom (k : ℕ) (listBits : List Bool) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let idx := k - (m + 1)
    if listBits.getD (v * k + idx) false then idx else firstColorFrom k listBits v m

private def lastColorUpTo (k : ℕ) (listBits : List Bool) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if listBits.getD (v * k + m) false then m else lastColorUpTo k listBits v m

private def optListColor (k : ℕ) (listBits : List Bool) (v : ℕ) (b : Bool) : ℕ :=
  if b then lastColorUpTo k listBits v k else firstColorFrom k listBits v k

private def twoSATInitEntry (k : ℕ) (adjBits listBits : List Bool) (n twoN idx : ℕ) : Bool :=
  let x := idx / twoN
  let y := idx % twoN
  let u := x / 2
  let b1 := decide (x % 2 = 1)
  let v := y / 2
  let b2 := decide (y % 2 = 0)
  decide (x = y) ||
    (!decide (u = v) &&
      (adjBits.getD (u * n + v) false || adjBits.getD (v * n + u) false) &&
      decide (optListColor k listBits u b1 = optListColor k listBits v b2))

private def twoSATInitMat (k : ℕ) (p : List Bool × List Bool) : List Bool :=
  let n := Nat.sqrt p.1.length
  let twoN := 2 * n
  (List.range (twoN * twoN)).map (twoSATInitEntry k p.1 p.2 n twoN)

private def floydStepMat (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let n := Nat.sqrt q.1.1.1.length
  let twoN := 2 * n
  let t := q.1.2
  let mat := q.2
  (List.range (twoN * twoN)).map fun idx ↦
    let x := idx / twoN
    let y := idx % twoN
    mat.getD (x * twoN + y) false ||
      (mat.getD (x * twoN + t) false && mat.getD (t * twoN + y) false)

/-- Polynomial-time bit-level decision procedure for $\le 2$-list-colorability: checks dimension
and list-size bounds (`1 ≤ |L(v)| ≤ 2`), constructs the `(2 * n) × (2 * n)` 2-SAT implication
matrix, computes its transitive closure via `2 * n` Floyd--Warshall steps of
`Computability.iterUnary`, and checks absence of contradictory cycles. -/
def decideAtMostTwoListBits (k : ℕ) (p : List Bool × List Bool) : Bool :=
  let n := Nat.sqrt p.1.length; let twoN := 2 * n
  let sizeOk := decide (p.1.length = n * n) && decide (p.2.length = n * k)
  let listSizeOk := (List.range n).all fun v ↦
    let cnt := ((List.range k).filter fun c ↦ p.2.getD (v * k + c) false).length
    decide (1 ≤ cnt) && decide (cnt ≤ 2)
  let optCol (v : ℕ) (b : Bool) : ℕ :=
    let cols := (List.range k).filter fun c ↦ p.2.getD (v * k + c) false
    if b then cols.getLastD 0 else cols.headD 0
  let initMat : List Bool := (List.range (twoN * twoN)).map fun idx ↦
    let x := idx / twoN; let y := idx % twoN; let u := x / 2; let v := y / 2
    decide (x = y) || (!decide (u = v) &&
      (p.1.getD (u * n + v) false || p.1.getD (v * n + u) false) &&
      decide (optCol u (decide (x % 2 = 1)) = optCol v (decide (y % 2 = 0))))
  let stepMat (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
    (List.range (twoN * twoN)).map fun idx ↦
      let x := idx / twoN; let y := idx % twoN
      q.2.getD (x * twoN + y) false ||
        (q.2.getD (x * twoN + q.1.2) false && q.2.getD (q.1.2 * twoN + y) false)
  let mat := Computability.iterUnary stepMat (fun _ ↦ initMat) p twoN
  let satOk := (List.range n).all fun v ↦
    !(mat.getD (2 * v * twoN + (2 * v + 1)) false &&
      mat.getD ((2 * v + 1) * twoN + 2 * v) false)
  sizeOk && listSizeOk && satOk

/-- Definitional unfolding of `SimpleGraph.decideAtMostTwoListBits`. -/
lemma decideAtMostTwoListBits_def (k : ℕ) (p : List Bool × List Bool) :
    decideAtMostTwoListBits k p =
      (let n := Nat.sqrt p.1.length; let twoN := 2 * n
       let sizeOk := decide (p.1.length = n * n) && decide (p.2.length = n * k)
       let listSizeOk := (List.range n).all fun v ↦
         let cnt := ((List.range k).filter fun c ↦ p.2.getD (v * k + c) false).length
         decide (1 ≤ cnt) && decide (cnt ≤ 2)
       let optCol (v : ℕ) (b : Bool) : ℕ :=
         let cols := (List.range k).filter fun c ↦ p.2.getD (v * k + c) false
         if b then cols.getLastD 0 else cols.headD 0
       let initMat : List Bool := (List.range (twoN * twoN)).map fun idx ↦
         let x := idx / twoN; let y := idx % twoN; let u := x / 2; let v := y / 2
         decide (x = y) || (!decide (u = v) &&
           (p.1.getD (u * n + v) false || p.1.getD (v * n + u) false) &&
           decide (optCol u (decide (x % 2 = 1)) = optCol v (decide (y % 2 = 0))))
       let stepMat (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
         (List.range (twoN * twoN)).map fun idx ↦
           let x := idx / twoN; let y := idx % twoN
           q.2.getD (x * twoN + y) false ||
             (q.2.getD (x * twoN + q.1.2) false && q.2.getD (q.1.2 * twoN + y) false)
       let mat := Computability.iterUnary stepMat (fun _ ↦ initMat) p twoN
       let satOk := (List.range n).all fun v ↦
         !(mat.getD (2 * v * twoN + (2 * v + 1)) false &&
           mat.getD ((2 * v + 1) * twoN + 2 * v) false)
       sizeOk && listSizeOk && satOk) := by rfl

private lemma optListColor_eq_listEnds (k : ℕ) (listBits : List Bool) (v : ℕ) (b : Bool) :
    (let cols := (List.range k).filter fun c ↦ listBits.getD (v * k + c) false
     if b then cols.getLastD 0 else cols.headD 0) = optListColor k listBits v b := by
  let P : ℕ → Bool := fun c ↦ listBits.getD (v * k + c) false
  have hfirst : ∀ m ≤ k,
      (((List.range k).drop (k - m)).filter P).headD 0 = firstColorFrom k listBits v m := by
    intro m hm; induction m with
    | zero => rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp), List.filter_nil]; rfl
    | succ m ih =>
      have hlt : k - (m + 1) < (List.range k).length := by simp; omega
      rw [List.drop_eq_getElem_cons hlt, List.getElem_range]
      dsimp only [firstColorFrom]; rw [show k - (m + 1) + 1 = k - m by omega]
      have hp : listBits.getD (v * k + (k - (m + 1))) false = P (k - (m + 1)) := rfl
      cases hhit : P (k - (m + 1))
      · rw [List.filter_cons_of_neg (by simp [hhit])]
        change (((List.range k).drop (k - m)).filter P).headD 0 =
          if listBits.getD (v * k + (k - (m + 1))) false = true then k - (m + 1)
          else firstColorFrom k listBits v m
        rw [hp, hhit]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (by omega)
      · rw [List.filter_cons_of_pos (by simp [hhit]), List.headD_cons]
        change k - (m + 1) = if listBits.getD (v * k + (k - (m + 1))) false = true then
          k - (m + 1) else firstColorFrom k listBits v m
        rw [hp, hhit]; simp
  have hlast : ∀ m : ℕ, ((List.range m).filter P).getLastD 0 = lastColorUpTo k listBits v m := by
    intro m; induction m with
    | zero => simp [lastColorUpTo]
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      dsimp only [lastColorUpTo]; have hp : listBits.getD (v * k + m) false = P m := rfl
      cases hhit : P m
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        change ((List.range m).filter P).getLastD 0 =
          if listBits.getD (v * k + m) false = true then m else lastColorUpTo k listBits v m
        rw [hp, hhit]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte]; rw [List.getLastD_concat]
        change m =
          if listBits.getD (v * k + m) false = true then m else lastColorUpTo k listBits v m
        rw [hp, hhit]; simp
  cases b
  · have hf := hfirst k le_rfl; simp only [Nat.sub_self, List.drop_zero] at hf; exact hf
  · exact hlast k

private lemma decideAtMostTwoListBits_eq_aux (k : ℕ) (p : List Bool × List Bool) :
    decideAtMostTwoListBits k p =
      (let n := Nat.sqrt p.1.length; let twoN := 2 * n
       let sizeOk := decide (p.1.length = n * n) && decide (p.2.length = n * k)
       let listSizeOk := (List.range n).all fun v ↦
         let cnt := ((List.range k).filter fun c ↦ p.2.getD (v * k + c) false).length
         decide (1 ≤ cnt) && decide (cnt ≤ 2)
       let mat := Computability.iterUnary floydStepMat (twoSATInitMat k) p twoN
       let satOk := (List.range n).all fun v ↦
         !(mat.getD (2 * v * twoN + (2 * v + 1)) false &&
           mat.getD ((2 * v + 1) * twoN + 2 * v) false)
       sizeOk && listSizeOk && satOk) := by
  let step1 : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let twoN := 2 * Nat.sqrt p.1.length
    (List.range (twoN * twoN)).map fun idx ↦
      let x := idx / twoN; let y := idx % twoN
      q.2.getD (x * twoN + y) false ||
        (q.2.getD (x * twoN + q.1.2) false && q.2.getD (q.1.2 * twoN + y) false)
  let init1 : List Bool × List Bool → List Bool := fun _ ↦
    let n := Nat.sqrt p.1.length; let twoN := 2 * n
    (List.range (twoN * twoN)).map fun idx ↦
      let x := idx / twoN; let y := idx % twoN; let u := x / 2; let v := y / 2
      decide (x = y) || (!decide (u = v) &&
        (p.1.getD (u * n + v) false || p.1.getD (v * n + u) false) &&
        decide ((let cols := (List.range k).filter fun c ↦ p.2.getD (u * k + c) false
          if decide (x % 2 = 1) then cols.getLastD 0 else cols.headD 0) =
          (let cols := (List.range k).filter fun c ↦ p.2.getD (v * k + c) false
          if decide (y % 2 = 0) then cols.getLastD 0 else cols.headD 0)))
  have hinit : init1 p = twoSATInitMat k p := by
    refine List.map_congr_left fun idx _ ↦ ?_
    dsimp only [twoSATInitEntry]; rw [optListColor_eq_listEnds, optListColor_eq_listEnds]
  have hiter : ∀ t : ℕ, Computability.iterUnary step1 init1 p t =
      Computability.iterUnary floydStepMat (twoSATInitMat k) p t := fun t ↦ by
    induction t with
    | zero => rw [Computability.iterUnary_zero, Computability.iterUnary_zero]; exact hinit
    | succ t ih => simp only [Computability.iterUnary_succ, ih]; rfl
  rw [decideAtMostTwoListBits_def]; dsimp only
  change ((decide (p.1.length = p.1.length.sqrt * p.1.length.sqrt) &&
      decide (p.2.length = p.1.length.sqrt * k)) &&
    ((List.range p.1.length.sqrt).all fun v ↦
      decide (1 ≤ (List.filter (fun c ↦ p.2.getD (v * k + c) false) (List.range k)).length) &&
      decide ((List.filter (fun c ↦ p.2.getD (v * k + c) false) (List.range k)).length ≤ 2)) &&
    ((List.range p.1.length.sqrt).all fun v ↦
      !((Computability.iterUnary step1 init1 p (2 * p.1.length.sqrt)).getD
          (2 * v * (2 * p.1.length.sqrt) + (2 * v + 1)) false &&
        (Computability.iterUnary step1 init1 p (2 * p.1.length.sqrt)).getD
          ((2 * v + 1) * (2 * p.1.length.sqrt) + 2 * v) false))) = _
  rw [hiter (2 * Nat.sqrt p.1.length)]

/-- Graph-level decision function evaluating `decideAtMostTwoListBits k` on the canonical
bit-level encoding of `I : FinListGraph k`. -/
noncomputable def decideFinListGraphTwo (k : ℕ) (I : FinListGraph k) : Bool :=
  decideAtMostTwoListBits k (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2)

/-- Definitional unfolding of `SimpleGraph.decideFinListGraphTwo`. -/
lemma decideFinListGraphTwo_def (k : ℕ) (I : FinListGraph k) :
    decideFinListGraphTwo k I =
      decideAtMostTwoListBits k (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2) := by rfl

private lemma list_finRange_map_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma filter_range_encodeFinListBits_length {k n : ℕ} (L : Fin n → Finset (Fin k))
    (v : Fin n) :
    ((List.range k).filter fun c ↦ (encodeFinListBits L).getD (v.val * k + c) false).length =
      (L v).card := by
  have h1 : (List.range k).filter (fun c ↦ (encodeFinListBits L).getD (v.val * k + c) false) =
      ((List.finRange k).filter fun c : Fin k ↦ decide (c ∈ L v)).map Fin.val := by
    rw [← list_finRange_map_val k, List.filter_map]
    congr 1
    refine List.filter_congr fun c _ ↦ ?_
    change decide ((encodeFinListBits L).getD (v.val * k + c.val) false = true) = decide (c ∈ L v)
    rw [getD_encodeFinListBits L v c]
    cases decide (c ∈ L v) <;> rfl
  rw [h1, List.length_map]
  have hnodup : ((List.finRange k).filter fun c : Fin k ↦ decide (c ∈ L v)).Nodup :=
    (List.nodup_finRange k).filter _
  have hset : ((List.finRange k).filter fun c : Fin k ↦ decide (c ∈ L v)).toFinset = L v := by
    ext c; simp
  rw [← List.toFinset_card_of_nodup hnodup, hset]

private lemma firstColorFrom_spec (k : ℕ) (listBits : List Bool) (v : ℕ)
    (hex : ∃ c < k, listBits.getD (v * k + c) false = true) :
    ∀ m : ℕ, m ≤ k → (∀ j < k - m, listBits.getD (v * k + j) false = false) →
      let r := firstColorFrom k listBits v m
      r < k ∧ listBits.getD (v * k + r) false = true ∧
        ∀ j < r, listBits.getD (v * k + j) false = false := by
  intro m; induction m with
  | zero =>
    intro _ hnone
    rcases hex with ⟨c, hck, hc⟩
    have h0 := hnone c (by omega)
    rw [h0] at hc; exact Bool.noConfusion hc
  | succ m ih =>
    intro hm hnone
    dsimp only [firstColorFrom]
    by_cases hhit : listBits.getD (v * k + (k - (m + 1))) false = true
    · simp only [hhit, ↓reduceIte]
      exact ⟨by omega, by simp, fun j hj ↦ hnone j hj⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      have hf : listBits.getD (v * k + (k - (m + 1))) false = false :=
        Bool.eq_false_iff.mpr hhit
      refine ih (by omega) fun j hj ↦ ?_
      rcases Nat.lt_or_eq_of_le (show j ≤ k - (m + 1) by omega) with hlt | heq
      · exact hnone j hlt
      · simpa [heq] using hf

private lemma lastColorUpTo_spec (k : ℕ) (listBits : List Bool) (v : ℕ) :
    ∀ m : ℕ, (∃ c < m, listBits.getD (v * k + c) false = true) →
      let r := lastColorUpTo k listBits v m
      r < m ∧ listBits.getD (v * k + r) false = true ∧
        ∀ j, r < j → j < m → listBits.getD (v * k + j) false = false := by
  intro m; induction m with
  | zero => rintro ⟨c, hc, _⟩; cases hc
  | succ m ih =>
    rintro ⟨c, hc, hct⟩
    dsimp only [lastColorUpTo]
    by_cases hhit : listBits.getD (v * k + m) false = true
    · simp only [hhit, ↓reduceIte]
      exact ⟨Nat.lt_succ_self m, by simp, fun j h1 h2 ↦ by omega⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      have hf : listBits.getD (v * k + m) false = false := Bool.eq_false_iff.mpr hhit
      have hcm : c < m := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
        · exact h
        · rw [hf] at hct; exact absurd hct (by decide)
      have ih' := ih ⟨c, hcm, hct⟩
      dsimp only at ih'
      rcases ih' with ⟨hr1, hr2, hr3⟩
      refine ⟨by omega, hr2, fun j h1 h2 ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hj | rfl
      · exact hr3 j h1 hj
      · exact hf

private lemma optListColor_spec {k n : ℕ} (L : Fin n → Finset (Fin k))
    (hcard : ∀ v : Fin n, 1 ≤ (L v).card ∧ (L v).card ≤ 2) (v : Fin n) :
    ∃ (c₀ c₁ : Fin k),
      c₀.val = optListColor k (encodeFinListBits L) v.val false ∧
      c₁.val = optListColor k (encodeFinListBits L) v.val true ∧
      c₀ ∈ L v ∧ c₁ ∈ L v ∧ ∀ c ∈ L v, c = c₀ ∨ c = c₁ := by
  obtain ⟨cm, hcm⟩ := Finset.card_pos.mp (hcard v).1
  have hex : ∃ c < k, (encodeFinListBits L).getD (v.val * k + c) false = true :=
    ⟨cm.val, cm.isLt, by rw [getD_encodeFinListBits L v cm, decide_eq_true hcm]⟩
  have hr0 := firstColorFrom_spec k (encodeFinListBits L) v.val hex k le_rfl (fun _ hj ↦ by omega)
  dsimp only at hr0
  rcases hr0 with ⟨hr0_lt, hr0_t, hr0_min⟩
  have hr1 := lastColorUpTo_spec k (encodeFinListBits L) v.val k hex
  dsimp only at hr1
  rcases hr1 with ⟨hr1_lt, hr1_t, hr1_max⟩
  let c0 : Fin k := ⟨firstColorFrom k (encodeFinListBits L) v.val k, hr0_lt⟩
  let c1 : Fin k := ⟨lastColorUpTo k (encodeFinListBits L) v.val k, hr1_lt⟩
  have hc0 : c0 ∈ L v := by
    have := hr0_t; rw [getD_encodeFinListBits L v c0] at this; exact of_decide_eq_true this
  have hc1 : c1 ∈ L v := by
    have := hr1_t; rw [getD_encodeFinListBits L v c1] at this; exact of_decide_eq_true this
  refine ⟨c0, c1, rfl, rfl, hc0, hc1, fun c hc ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne0, hne1⟩
  have hc0_lt : c0.val < c.val := by
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) (Fin.val_ne_of_ne hne0).symm
    have hf := hr0_min c.val hlt
    rw [getD_encodeFinListBits L v c] at hf
    exact Bool.noConfusion ((decide_eq_true hc).symm.trans hf)
  have hc1_gt : c.val < c1.val := by
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) (Fin.val_ne_of_ne hne1)
    have hf := hr1_max c.val hlt c.isLt
    rw [getD_encodeFinListBits L v c] at hf
    exact Bool.noConfusion ((decide_eq_true hc).symm.trans hf)
  have hsub : ({c0, c, c1} : Finset (Fin k)) ⊆ L v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hc0
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exact hc
      · rw [Finset.mem_singleton.mp hz'']; exact hc1
  have h3 : ({c0, c, c1} : Finset (Fin k)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne1
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
      · exact hne0 h.symm
      · have := congrArg Fin.val h; omega
  have hle := Finset.card_le_card hsub
  have hcard2 := (hcard v).2
  omega

private inductive PathBelow (E : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | base {t x y : ℕ} : E x y → PathBelow E t x y
  | step {t x y : ℕ} (k : ℕ) : k < t → PathBelow E t x k → PathBelow E t k y →
      PathBelow E t x y

private lemma pathBelow_mono {E : ℕ → ℕ → Prop} {t t' x y : ℕ} (ht : t ≤ t')
    (h : PathBelow E t x y) : PathBelow E t' x y := by
  induction h with
  | base he => exact PathBelow.base he
  | step k hk _ _ ih1 ih2 => exact PathBelow.step k (lt_of_lt_of_le hk ht) ih1 ih2

private lemma pathBelow_succ_iff {E : ℕ → ℕ → Prop} {t x y : ℕ} :
    PathBelow E (t + 1) x y ↔ PathBelow E t x y ∨ (PathBelow E t x t ∧ PathBelow E t t y) := by
  constructor
  · intro h
    induction h with
    | base he => exact Or.inl (PathBelow.base he)
    | step k hk _ _ ih1 ih2 =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkt | rfl
      · rcases ih1 with h1 | ⟨h1a, h1b⟩ <;> rcases ih2 with h2 | ⟨h2a, h2b⟩
        · exact Or.inl (PathBelow.step k hkt h1 h2)
        · exact Or.inr ⟨PathBelow.step k hkt h1 h2a, h2b⟩
        · exact Or.inr ⟨h1a, PathBelow.step k hkt h1b h2⟩
        · exact Or.inr ⟨h1a, h2b⟩
      · exact Or.inr ⟨ih1.elim id And.left, ih2.elim id And.right⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact pathBelow_mono (Nat.le_succ t) h
    · exact PathBelow.step t (Nat.lt_succ_self t) (pathBelow_mono (Nat.le_succ t) h1)
        (pathBelow_mono (Nat.le_succ t) h2)

private lemma pathBelow_to_reflTransGen {E : ℕ → ℕ → Prop} {N x y : ℕ}
    (h : PathBelow E N x y) : Relation.ReflTransGen E x y := by
  induction h with
  | base he => exact Relation.ReflTransGen.single he
  | step _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma pathBelow_iff_reflTransGen {E : ℕ → ℕ → Prop} {N x y : ℕ}
    (hbnd : ∀ a b, E a b → a < N ∧ b < N) (hrefl : ∀ a < N, E a a)
    (hy : y < N) :
    PathBelow E N x y ↔ Relation.ReflTransGen E x y := by
  refine ⟨pathBelow_to_reflTransGen, fun h ↦ ?_⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact PathBelow.base (hrefl y hy)
  | @head a c hac _ ih =>
    have hcN := (hbnd a c hac).2
    exact PathBelow.step c hcN (PathBelow.base hac) ih

private lemma length_twoSATInitMat (k : ℕ) (p : List Bool × List Bool) :
    (twoSATInitMat k p).length = (2 * Nat.sqrt p.1.length) * (2 * Nat.sqrt p.1.length) := by
  simp [twoSATInitMat]

private lemma length_floydStepMat (q : ((List Bool × List Bool) × ℕ) × List Bool) :
    (floydStepMat q).length = (2 * Nat.sqrt q.1.1.1.length) * (2 * Nat.sqrt q.1.1.1.length) := by
  simp [floydStepMat]

private lemma length_iterUnary_floydStepMat (k : ℕ) (p : List Bool × List Bool) (t : ℕ) :
    (Computability.iterUnary floydStepMat (twoSATInitMat k) p t).length =
      (2 * Nat.sqrt p.1.length) * (2 * Nat.sqrt p.1.length) := by
  cases t with
  | zero => rw [Computability.iterUnary_zero, length_twoSATInitMat]
  | succ t => rw [Computability.iterUnary_succ, length_floydStepMat]

private lemma getD_iterUnary_floydStepMat_iff (k : ℕ) (p : List Bool × List Bool) :
    let twoN := 2 * Nat.sqrt p.1.length
    let E : ℕ → ℕ → Prop := fun a b ↦
      a < twoN ∧ b < twoN ∧
        twoSATInitEntry k p.1 p.2 (Nat.sqrt p.1.length) twoN (a * twoN + b) = true
    ∀ (t : ℕ), t ≤ twoN → ∀ (x y : ℕ), x < twoN → y < twoN →
      ((Computability.iterUnary floydStepMat (twoSATInitMat k) p t).getD (x * twoN + y) false =
          true ↔ PathBelow E t x y) := by
  intro twoN E t
  induction t with
  | zero =>
    intro _ x y hx hy
    have hidx : x * twoN + y < twoN * twoN := by nlinarith
    have hdiv : (x * twoN + y) / twoN = x := by
      have hpos : 0 < twoN := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hy, add_zero]
    have hmod : (x * twoN + y) % twoN = y := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    rw [Computability.iterUnary_zero, twoSATInitMat, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
    constructor
    · intro h
      refine PathBelow.base ⟨hx, hy, ?_⟩
      simpa [hdiv, hmod] using h
    · intro h
      cases h with
      | base he => simpa [E, hdiv, hmod] using he.2.2
      | step k hk => exact (Nat.not_lt_zero k hk).elim
  | succ t ih =>
    intro ht x y hx hy
    have hidx : x * twoN + y < twoN * twoN := by nlinarith
    have htN : t < twoN := Nat.lt_of_succ_le ht
    rw [Computability.iterUnary_succ, floydStepMat, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
    have hdiv : (x * twoN + y) / twoN = x := by
      have hpos : 0 < twoN := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hy, add_zero]
    have hmod : (x * twoN + y) % twoN = y := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    dsimp only
    rw [hdiv, hmod, Bool.or_eq_true, Bool.and_eq_true]
    rw [ih (Nat.le_of_succ_le ht) x y hx hy, ih (Nat.le_of_succ_le ht) x t hx htN,
      ih (Nat.le_of_succ_le ht) t y htN hy, pathBelow_succ_iff]

private def decLit {n : ℕ} (x : ℕ) (hx : x < 2 * n) : TwoSATLit n :=
  ⟨⟨x / 2, by omega⟩, decide (x % 2 = 1)⟩

private def encLit {n : ℕ} (l : TwoSATLit n) : ℕ :=
  2 * l.1.val + cond l.2 1 0

private lemma encLit_lt {n : ℕ} (l : TwoSATLit n) : encLit l < 2 * n := by
  rcases l with ⟨v, b⟩
  cases b <;> simp only [encLit, Bool.cond_false, Bool.cond_true] <;> omega

private lemma encLit_decLit {n : ℕ} (x : ℕ) (hx : x < 2 * n) : encLit (decLit x hx) = x := by
  dsimp only [encLit, decLit]
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

private lemma decLit_encLit {n : ℕ} (l : TwoSATLit n) :
    decLit (encLit l) (encLit_lt l) = l := by
  rcases l with ⟨u, b⟩
  cases b
  · ext
    · simp [decLit, encLit]
    · simp [decLit, encLit]
  · ext
    · simp [decLit, encLit]; omega
    · simp [decLit, encLit]

private lemma twoSATInitEntry_eq_true_iff {k n : ℕ} (G : SimpleGraph (Fin n))
    (L : Fin n → Finset (Fin k)) (optColor : Fin n → Bool → Fin k)
    (hopt_val : ∀ v b, (optColor v b).val = optListColor k (encodeFinListBits L) v.val b)
    {a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    twoSATInitEntry k (encodeFinGraph ⟨n, G⟩) (encodeFinListBits L) n (2 * n)
        (a * (2 * n) + b) = true ↔
      decLit a ha = decLit b hb ∨
        ((decLit a ha).1 ≠ (decLit b hb).1 ∧ G.Adj (decLit a ha).1 (decLit b hb).1 ∧
          optColor (decLit a ha).1 (decLit a ha).2 =
            optColor (decLit b hb).1 !(decLit b hb).2) := by
  classical
  have hpos : 0 < 2 * n := lt_of_le_of_lt (Nat.zero_le a) ha
  have hdiv : (a * (2 * n) + b) / (2 * n) = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, add_zero]
  have hmod : (a * (2 * n) + b) % (2 * n) = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [twoSATInitEntry, hdiv, hmod, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  have hdeq : (a = b) ↔ (decLit a ha = decLit b hb) :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ by
      have := congrArg encLit h; rwa [encLit_decLit, encLit_decLit] at this⟩
  have hne_iff : (¬ (a / 2 = b / 2)) ↔ ((decLit a ha).1 ≠ (decLit b hb).1) :=
    ⟨fun h heq ↦ h (congrArg Fin.val heq), fun h heq ↦ h (Fin.ext heq)⟩
  have hadj_iff : ((encodeFinGraph ⟨n, G⟩).getD ((a / 2) * n + (b / 2)) false = true ∨
        (encodeFinGraph ⟨n, G⟩).getD ((b / 2) * n + (a / 2)) false = true) ↔
      G.Adj (decLit a ha).1 (decLit b hb).1 := by
    change ((encodeFinGraph ⟨n, G⟩).getD ((decLit a ha).1.val * n + (decLit b hb).1.val) false =
        true ∨
      (encodeFinGraph ⟨n, G⟩).getD ((decLit b hb).1.val * n + (decLit a ha).1.val) false = true) ↔ _
    rw [getD_encodeFinGraph ⟨n, G⟩, getD_encodeFinGraph ⟨n, G⟩]
    simp only [decide_eq_true_eq]
    exact ⟨fun h ↦ h.elim id SimpleGraph.Adj.symm, fun h ↦ Or.inl h⟩
  have hb2 : decide (b % 2 = 0) = !(decLit b hb).2 := by
    dsimp only [decLit]
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcol_iff : (optListColor k (encodeFinListBits L) (a / 2) (decide (a % 2 = 1)) =
        optListColor k (encodeFinListBits L) (b / 2) (decide (b % 2 = 0))) ↔
      optColor (decLit a ha).1 (decLit a ha).2 = optColor (decLit b hb).1 !(decLit b hb).2 := by
    change optListColor k (encodeFinListBits L) (decLit a ha).1.val (decLit a ha).2 =
      optListColor k (encodeFinListBits L) (decLit b hb).1.val (decide (b % 2 = 0)) ↔ _
    rw [hb2, ← hopt_val, ← hopt_val]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  rw [hdeq, hne_iff, hadj_iff, hcol_iff, and_assoc]

/-- Exact soundness and completeness of `decideAtMostTwoListBits` on encoded `FinListGraph k`
instances: `decideAtMostTwoListBits k (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2) = true`
if and only if every vertex list has cardinality at most `2` and `I.2.1` admits an `I.2.2`-list
coloring. -/
theorem decideAtMostTwoListBits_encode_eq_true_iff (k : ℕ) (I : FinListGraph k) :
    decideAtMostTwoListBits k (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2) = true ↔
      (∀ v, (I.2.2 v).card ≤ 2) ∧ I.2.1.HasListColoring I.2.2 := by
  classical
  rcases I with ⟨n, G, L⟩
  dsimp only
  let adjBits := encodeFinGraph ⟨n, G⟩
  let listBits := encodeFinListBits L
  have hsqrt : Nat.sqrt adjBits.length = n := by
    simp [adjBits, length_encodeFinGraph, Nat.sqrt_eq]
  have hsz : (decide (adjBits.length = n * n) && decide (listBits.length = n * k)) = true := by
    simp [adjBits, listBits, length_encodeFinGraph, length_encodeFinListBits]
  rw [decideAtMostTwoListBits_eq_aux]
  dsimp only
  rw [hsqrt, hsz, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  have hcard_iff : (∀ v < n,
        1 ≤ ((List.range k).filter fun c ↦ listBits.getD (v * k + c) false).length ∧
        ((List.range k).filter fun c ↦ listBits.getD (v * k + c) false).length ≤ 2) ↔
      ∀ v : Fin n, 1 ≤ (L v).card ∧ (L v).card ≤ 2 := by
    refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
    · have hv' := h v.val v.isLt; rwa [filter_range_encodeFinListBits_length L v] at hv'
    · have hL := h ⟨v, hv⟩; rwa [← filter_range_encodeFinListBits_length L ⟨v, hv⟩] at hL
  rw [hcard_iff]
  have hcore : ∀ (hcards : ∀ v : Fin n, 1 ≤ (L v).card ∧ (L v).card ≤ 2),
      ((List.range n).all fun v ↦
        !((Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            (2 * n)).getD (2 * v * (2 * n) + (2 * v + 1)) false &&
          (Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            (2 * n)).getD ((2 * v + 1) * (2 * n) + 2 * v) false)) = true ↔
      G.HasListColoring L := by
    intro hcards
    have hopt := fun v : Fin n ↦ optListColor_spec L hcards v
    let optColor : Fin n → Bool → Fin k := fun v b ↦
      if b then (hopt v).choose_spec.choose else (hopt v).choose
    have hopt_val : ∀ v b, (optColor v b).val = optListColor k listBits v.val b := fun v b ↦ by
      cases b <;> [exact (hopt v).choose_spec.choose_spec.1;
        exact (hopt v).choose_spec.choose_spec.2.1]
    have hopt_mem : ∀ v b, optColor v b ∈ L v := fun v b ↦ by
      cases b <;> [exact (hopt v).choose_spec.choose_spec.2.2.1;
        exact (hopt v).choose_spec.choose_spec.2.2.2.1]
    have hopt_cov : ∀ v c, c ∈ L v → c = optColor v false ∨ c = optColor v true :=
      fun v c hc ↦ (hopt v).choose_spec.choose_spec.2.2.2.2 c hc
    let twoN := 2 * n
    let E : ℕ → ℕ → Prop := fun a b ↦
      a < twoN ∧ b < twoN ∧ twoSATInitEntry k adjBits listBits n twoN (a * twoN + b) = true
    have hbnd : ∀ a b, E a b → a < twoN ∧ b < twoN := fun _ _ h ↦ ⟨h.1, h.2.1⟩
    have hrefl : ∀ a < twoN, E a a := fun a ha ↦ ⟨ha, ha,
      (twoSATInitEntry_eq_true_iff G L optColor hopt_val ha ha).mpr (Or.inl rfl)⟩
    let Imp : TwoSATLit n → TwoSATLit n → Prop :=
      fun l₁ l₂ ↦ l₁ = l₂ ∨
        (l₁.1 ≠ l₂.1 ∧ G.Adj l₁.1 l₂.1 ∧ optColor l₁.1 l₁.2 = optColor l₂.1 !l₂.2)
    have hskew : ∀ l₁ l₂, Imp l₁ l₂ ↔ Imp (twoSATLitNeg l₂) (twoSATLitNeg l₁) :=
      fun ⟨u, b1⟩ ⟨v, b2⟩ ↦ by
        simp only [Imp, twoSATLitNeg_mk, Bool.not_not]
        constructor <;> rintro (h | ⟨hne, hadj, heqc⟩)
        · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hb⟩
          exact Or.inl (by cases b1 <;> cases b2 <;> simp at hb ⊢)
        · exact Or.inr ⟨hne.symm, hadj.symm, heqc.symm⟩
        · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hb⟩
          exact Or.inl (by cases b1 <;> cases b2 <;> simp at hb ⊢)
        · exact Or.inr ⟨hne.symm, hadj.symm, heqc.symm⟩
    have hE_iff : ∀ a b, E a b ↔
        ∃ l₁ l₂, a = encLit l₁ ∧ b = encLit l₂ ∧ Imp l₁ l₂ := fun a b ↦ ⟨
      fun ⟨ha, hb, hent⟩ ↦ ⟨decLit a ha, decLit b hb, (encLit_decLit a ha).symm,
        (encLit_decLit b hb).symm,
        (twoSATInitEntry_eq_true_iff G L optColor hopt_val ha hb).mp hent⟩,
      fun ⟨l₁, l₂, ha, hb, himp⟩ ↦ by
        subst ha hb
        refine ⟨encLit_lt l₁, encLit_lt l₂,
          (twoSATInitEntry_eq_true_iff G L optColor hopt_val (encLit_lt l₁)
            (encLit_lt l₂)).mpr ?_⟩
        simpa only [decLit_encLit] using himp⟩
    have hreach_iff : ∀ l₁ l₂, Relation.ReflTransGen Imp l₁ l₂ ↔
        Relation.ReflTransGen E (encLit l₁) (encLit l₂) := fun l₁ l₂ ↦ by
      have henc_inj : Function.Injective (encLit (n := n)) := fun l₁ l₂ h ↦ by
        rcases l₁ with ⟨u, b1⟩; rcases l₂ with ⟨v, b2⟩
        cases b1 <;> cases b2 <;> simp only [encLit, Bool.cond_false, Bool.cond_true] at h
        · congr 1; exact Fin.ext (by omega)
        · omega
        · omega
        · congr 1; exact Fin.ext (by omega)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          exact ih.tail ((hE_iff (encLit b) (encLit c)).mpr ⟨b, c, rfl, rfl, hbc⟩)
      · have hgen : ∀ a b, Relation.ReflTransGen E a b →
            ∀ x, a = encLit x → ∃ y, b = encLit y ∧ Relation.ReflTransGen Imp x y := by
          intro a b hab
          induction hab with
          | refl => exact fun x hx ↦ ⟨x, hx, Relation.ReflTransGen.refl⟩
          | @tail c d _ hcd ih =>
            intro x hx; obtain ⟨lc, hlc, hr⟩ := ih x hx
            obtain ⟨lc', ld, hlc', hld, himp⟩ := (hE_iff c d).mp hcd
            cases henc_inj (hlc.symm.trans hlc'); exact ⟨ld, hld, hr.tail himp⟩
        obtain ⟨y, hy, hres⟩ := hgen (encLit l₁) (encLit l₂) h l₁ rfl
        cases henc_inj hy; exact hres
    have hmat_iff : ∀ v : Fin n,
        ((Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            twoN).getD (2 * v.val * twoN + (2 * v.val + 1)) false = true ∧
          (Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            twoN).getD ((2 * v.val + 1) * twoN + 2 * v.val) false = true) ↔
        (Relation.ReflTransGen Imp (v, false) (v, true) ∧
          Relation.ReflTransGen Imp (v, true) (v, false)) := fun v ↦ by
      have h0 : encLit (v, false) = 2 * v.val := by simp [encLit]
      have h1 : encLit (v, true) = 2 * v.val + 1 := by simp [encLit]
      have hft_p : ((Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            twoN).getD (2 * v.val * twoN + (2 * v.val + 1)) false = true) ↔
          PathBelow E twoN (encLit (v, false)) (encLit (v, true)) := by
        have hg := getD_iterUnary_floydStepMat_iff k (adjBits, listBits)
          (2 * adjBits.length.sqrt) le_rfl (encLit (v, false)) (encLit (v, true))
          (by simpa [hsqrt] using encLit_lt (v, false))
          (by simpa [hsqrt] using encLit_lt (v, true))
        simpa [hsqrt, twoN, h0, h1] using hg
      have htf_p : ((Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            twoN).getD ((2 * v.val + 1) * twoN + 2 * v.val) false = true) ↔
          PathBelow E twoN (encLit (v, true)) (encLit (v, false)) := by
        have hg := getD_iterUnary_floydStepMat_iff k (adjBits, listBits)
          (2 * adjBits.length.sqrt) le_rfl (encLit (v, true)) (encLit (v, false))
          (by simpa [hsqrt] using encLit_lt (v, true))
          (by simpa [hsqrt] using encLit_lt (v, false))
        simpa [hsqrt, twoN, h0, h1] using hg
      rw [hft_p, htf_p, pathBelow_iff_reflTransGen hbnd hrefl (encLit_lt (v, true)),
        pathBelow_iff_reflTransGen hbnd hrefl (encLit_lt (v, false)), hreach_iff, hreach_iff]
    have hsat_iff : ((List.range n).all fun v ↦
        !((Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            (2 * n)).getD (2 * v * (2 * n) + (2 * v + 1)) false &&
          (Computability.iterUnary floydStepMat (twoSATInitMat k) (adjBits, listBits)
            (2 * n)).getD ((2 * v + 1) * (2 * n) + 2 * v) false)) = true ↔
        ∀ v : Fin n, ¬ (Relation.ReflTransGen Imp (v, false) (v, true) ∧
          Relation.ReflTransGen Imp (v, true) (v, false)) := by
      rw [List.all_eq_true]
      simp only [List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
      refine ⟨fun h v ⟨hft, htf⟩ ↦
          h v.val v.isLt (Bool.and_eq_true _ _ |>.mpr ((hmat_iff v).mpr ⟨hft, htf⟩)),
        fun h v hv hboth ↦ h ⟨v, hv⟩ ((hmat_iff ⟨v, hv⟩).mp (Bool.and_eq_true _ _ |>.mp hboth))⟩
    rw [hsat_iff, ← exists_assignment_of_skewSymmetric_imp_iff Imp hskew]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨Coloring.mk (fun v ↦ optColor v (τ v)) ?_, fun v ↦ hopt_mem v (τ v)⟩
      intro u v huv heq
      have heq' : optColor u (τ u) = optColor v !!(τ v) := by rw [Bool.not_not]; exact heq
      have hcontra := hτ (u, τ u) (v, !(τ v)) (Or.inr ⟨G.ne_of_adj huv, huv, heq'⟩) rfl
      cases hv : τ v <;> rw [hv] at hcontra <;> simp at hcontra
    · rintro ⟨C, hC⟩
      let τ : Fin n → Bool := fun v ↦ decide (C v ≠ optColor v false)
      have hτ_col : ∀ v, optColor v (τ v) = C v := fun v ↦ by
        rcases hopt_cov v (C v) (hC v) with h0 | h1
        · simp [τ, h0]
        · by_cases h0' : C v = optColor v false
          · simp [τ, h0']
          · have htf : τ v = true := by simp [τ, h0']
            rw [htf]; exact h1.symm
      refine ⟨τ, fun l₁ l₂ himp hl₁ ↦ ?_⟩
      rcases himp with rfl | ⟨_, hadj, hcol⟩
      · exact hl₁
      · by_contra hnb
        have hnot : τ l₂.1 = !l₂.2 := by
          cases hl2 : l₂.2 <;> cases ht2 : τ l₂.1 <;>
            first | rfl | exact absurd ht2 (by rw [hl2] at hnb; exact hnb)
        have hne := C.valid hadj
        rw [← hτ_col l₁.1, ← hτ_col l₂.1, hl₁, hnot] at hne; exact hne hcol
  constructor
  · rintro ⟨hcards, hsat⟩; exact ⟨fun v ↦ (hcards v).2, (hcore hcards).mp hsat⟩
  · rintro ⟨hcle, C, hC⟩
    have hcards : ∀ v : Fin n, 1 ≤ (L v).card ∧ (L v).card ≤ 2 := fun v ↦
      ⟨Finset.card_pos.mpr ⟨C v, hC v⟩, hcle v⟩
    exact ⟨hcards, (hcore hcards).mpr ⟨C, hC⟩⟩

/-- Corollary of `decideAtMostTwoListBits_encode_eq_true_iff` when the list-size bound
`∀ v, (L v).card ≤ 2` is already known: `decideAtMostTwoListBits k` decides
`G.HasListColoring L`. -/
theorem decideAtMostTwoListBits_encode_iff_hasListColoring_of_card_le_two {k n : ℕ}
    {G : SimpleGraph (Fin n)} {L : Fin n → Finset (Fin k)} (hle : ∀ v, (L v).card ≤ 2) :
    decideAtMostTwoListBits k (encodeFinGraph ⟨n, G⟩, encodeFinListBits L) = true ↔
      G.HasListColoring L := by
  rw [decideAtMostTwoListBits_encode_eq_true_iff k ⟨n, G, L⟩]
  exact and_iff_right hle

/-! ### Part 4: Polynomial-Time Complexity and Non-Vacuity Witnesses -/

section PolyTimeSolver

open Computability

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

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma computableInPolyTime_firstColorFrom {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k : ℕ) {fl : α → List Bool} {fv : α → ℕ} (hfl : ComputableInPolyTime ea id fl)
    (hfv : ComputableInPolyTime ea unaryUnit fv) (m : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstColorFrom k (fl x) (fv x) m) := by
  induction m with
  | zero => exact pconst 0
  | succ m ih =>
    exact ComputableInPolyTime.ite
      (pgetD hfl (padd (pmul hfv (pconst k)) (pconst (k - (m + 1)))))
      (pconst (k - (m + 1))) ih

private lemma computableInPolyTime_lastColorUpTo {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k : ℕ) {fl : α → List Bool} {fv : α → ℕ} (hfl : ComputableInPolyTime ea id fl)
    (hfv : ComputableInPolyTime ea unaryUnit fv) (m : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ lastColorUpTo k (fl x) (fv x) m) := by
  induction m with
  | zero => exact pconst 0
  | succ m ih =>
    exact ComputableInPolyTime.ite
      (pgetD hfl (padd (pmul hfv (pconst k)) (pconst m))) (pconst m) ih

private lemma computableInPolyTime_optListColor {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k : ℕ) {fl : α → List Bool} {fv : α → ℕ} {fb : α → Bool}
    (hfl : ComputableInPolyTime ea id fl) (hfv : ComputableInPolyTime ea unaryUnit fv)
    (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ optListColor k (fl x) (fv x) (fb x)) :=
  ComputableInPolyTime.ite hfb (computableInPolyTime_lastColorUpTo k hfl hfv k)
    (computableInPolyTime_firstColorFrom k hfl hfv k)

/-- For every fixed color palette size `k : ℕ`, the bit-level $\le 2$-list-colorability
decision procedure `decideAtMostTwoListBits k` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decideAtMostTwoListBits (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (decideAtMostTwoListBits k) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encIdx := encodeProdList enc unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encStepIdx := encodeProdList encStep unaryUnit
  have hAdj : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.1) := pfst
  have hList : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ Nat.sqrt p.1.length) :=
    (hAdj.comp (computableInPolyTime_length id)).comp computableInPolyTime_isqrt_unary
  have hTwoN : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ 2 * Nat.sqrt p.1.length) := pmul (pconst 2) hN
  have hTwoN_sq := pmul hTwoN hTwoN
  have hSizeOk :=
    (peq (hAdj.comp (computableInPolyTime_length id)) (pmul hN hN)).and
      (peq (hList.comp (computableInPolyTime_length id)) (pmul hN (pconst k)))
  have hAdj_idx : ComputableInPolyTime encIdx id (fun q : (List Bool × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp hAdj
  have hList_idx : ComputableInPolyTime encIdx id
      (fun q : (List Bool × List Bool) × ℕ ↦ q.1.2) := pfst.comp hList
  have hList_s : ComputableInPolyTime (encodeProdList encIdx unaryUnit) id
      (fun r : ((List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst (ea := encIdx) (eb := unaryUnit)).comp hList_idx
  have hV_s : ComputableInPolyTime (encodeProdList encIdx unaryUnit) unaryUnit
      (fun r : ((List Bool × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    (pfst (ea := encIdx) (eb := unaryUnit)).comp psnd
  have hCnt : ComputableInPolyTime encIdx unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦
        ((List.range k).filter fun c ↦ q.1.2.getD (q.2 * k + c) false).length) :=
    (pconst (ea := encIdx) k).count_lt
      (pgetD hList_s (padd (pmul hV_s (pconst k)) psnd))
  have hListSizeOk := hN.forall_lt ((ple (pconst 1) hCnt).and (ple hCnt (pconst 2)))
  have hN_idx : ComputableInPolyTime encIdx unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦ Nat.sqrt q.1.1.length) := pfst.comp hN
  have hTwoN_idx : ComputableInPolyTime encIdx unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦ 2 * Nat.sqrt q.1.1.length) := pfst.comp hTwoN
  have hx := pdiv psnd hTwoN_idx
  have hy := pmod psnd hTwoN_idx
  have hu := pdiv hx (pconst 2)
  have hb1 := peq (pmod hx (pconst 2)) (pconst 1)
  have hv := pdiv hy (pconst 2)
  have hb2 := peq (pmod hy (pconst 2)) (pconst 0)
  have hInitEntry : ComputableInPolyTime encIdx encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        twoSATInitEntry k q.1.1 q.1.2 (Nat.sqrt q.1.1.length) (2 * Nat.sqrt q.1.1.length) q.2) :=
    (peq hx hy).or
      (((peq hu hv).not.and
        ((pgetD hAdj_idx (padd (pmul hu hN_idx) hv)).or
          (pgetD hAdj_idx (padd (pmul hv hN_idx) hu)))).and
        (peq (computableInPolyTime_optListColor k hList_idx hu hb1)
          (computableInPolyTime_optListColor k hList_idx hv hb2)))
  have hInit : ComputableInPolyTime enc id (twoSATInitMat k) :=
    hTwoN_sq.build_bool_list hInitEntry
  have hTwoN_step : ComputableInPolyTime encStep unaryUnit
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ 2 * Nat.sqrt q.1.1.1.length) :=
    (pfst (ea := encIdx) (eb := id)).comp hTwoN_idx
  have hTwoN_sidx : ComputableInPolyTime encStepIdx unaryUnit
      (fun r : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ ↦ 2 * Nat.sqrt r.1.1.1.1.length) :=
    pfst.comp hTwoN_step
  have ht_sidx : ComputableInPolyTime encStepIdx unaryUnit
      (fun r : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ ↦ r.1.1.2) :=
    (pfst (ea := encStep) (eb := unaryUnit)).comp
      ((pfst (ea := encIdx) (eb := id)).comp psnd)
  have hMat_sidx : ComputableInPolyTime encStepIdx id
      (fun r : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hxs := pdiv psnd hTwoN_sidx
  have hys := pmod psnd hTwoN_sidx
  have hStepEntry :=
    (pgetD hMat_sidx (padd (pmul hxs hTwoN_sidx) hys)).or
      ((pgetD hMat_sidx (padd (pmul hxs hTwoN_sidx) ht_sidx)).and
        (pgetD hMat_sidx (padd (pmul ht_sidx hTwoN_sidx) hys)))
  have hStep : ComputableInPolyTime encStep id floydStepMat :=
    (pmul hTwoN_step hTwoN_step).build_bool_list hStepEntry
  have hMat : ComputableInPolyTime enc id
      (fun p ↦ iterUnary floydStepMat (twoSATInitMat k) p (2 * Nat.sqrt p.1.length)) :=
    hTwoN.iterate_unary hInit hStep (Polynomial.C 4 * Polynomial.X ^ 2) fun ⟨a, b⟩ j _ ↦ by
      rw [length_iterUnary_floydStepMat]
      have hle : Nat.sqrt a.length ≤ a.length + b.length :=
        (Nat.sqrt_le_self a.length).trans (Nat.le_add_right _ _)
      dsimp only [enc]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        length_encodeProdList, id_eq]
      have hmul : Nat.sqrt a.length * Nat.sqrt a.length ≤ (a.length + b.length) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hle hle
      rw [show (2 * Nat.sqrt a.length) * (2 * Nat.sqrt a.length) =
        4 * (Nat.sqrt a.length * Nat.sqrt a.length) by ring]
      omega
  have hMat_idx : ComputableInPolyTime encIdx id
      (fun q : (List Bool × List Bool) × ℕ ↦
        iterUnary floydStepMat (twoSATInitMat k) q.1 (2 * Nat.sqrt q.1.1.length)) :=
    pfst.comp hMat
  have hSatOk := hN.forall_lt
    (((pgetD hMat_idx
        (padd (pmul (pmul (pconst 2) psnd) hTwoN_idx)
          (padd (pmul (pconst 2) psnd) (pconst 1)))).and
      (pgetD hMat_idx
        (padd (pmul (padd (pmul (pconst 2) psnd) (pconst 1)) hTwoN_idx)
          (pmul (pconst 2) psnd)))).not)
  exact ((hSizeOk.and hListSizeOk).and hSatOk).of_eq fun p ↦
    (decideAtMostTwoListBits_eq_aux k p).symm

/-- For every fixed `k : ℕ`, `decideFinListGraphTwo k` is computable in deterministic polynomial
time relative to `encodeFinListGraph`. -/
theorem computableInPolyTime_decideFinListGraphTwo (k : ℕ) :
    ComputableInPolyTime (encodeFinListGraph (k := k)) encodeBool (decideFinListGraphTwo k) := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_decideAtMostTwoListBits k) with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have henc : encodeFinListGraph I =
      encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
        (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2) := by
    rw [encodeFinListGraph_def, encodeProdList_apply, encodeProdList_apply]; rfl
  have hout := M.outputsFun (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2)
  rw [← henc] at hout
  simpa only [decideFinListGraphTwo_def] using hout

/-- **Kratochvíl--Tuza Polynomial-Time $\le 2$-List-Colorability Theorem**: for every fixed color
palette bound `k : ℕ`, recognizing $\le 2$-list-colorable finite graphs
(`twoListColorableLanguage k`) belongs to `Computability.InP encodeFinListGraph`. -/
theorem inP_twoListColorableLanguage (k : ℕ) :
    InP (encodeFinListGraph (k := k)) (twoListColorableLanguage k) :=
  inP_iff.mpr ⟨decideFinListGraphTwo k, fun I ↦ by
    rw [mem_twoListColorableLanguage_iff, decideFinListGraphTwo_def]
    exact (decideAtMostTwoListBits_encode_eq_true_iff k I).symm,
    computableInPolyTime_decideFinListGraphTwo k⟩

end PolyTimeSolver

section Witnesses

/-- Positive witness for `twoListColorableLanguage 3`: the 4-cycle $C_4$ with alternating
size-2 color lists `{0, 1}` and `{1, 2}`. -/
def c4TwoListWitness : FinListGraph 3 :=
  ⟨4, cycleGraph 4, fun i ↦ if i.val % 2 = 0 then {0, 1} else {1, 2}⟩

/-- Definitional unfolding of `SimpleGraph.c4TwoListWitness`. -/
lemma c4TwoListWitness_def :
    c4TwoListWitness = ⟨4, cycleGraph 4, fun i ↦ if i.val % 2 = 0 then {0, 1} else {1, 2}⟩ := by
  rfl

/-- Negative witness for `twoListColorableLanguage 3`: the triangle $K_3$ with constant size-2
color lists `{0, 1}`. -/
def k3TwoListWitness : FinListGraph 3 :=
  ⟨3, ⊤, fun _ ↦ {0, 1}⟩

/-- Definitional unfolding of `SimpleGraph.k3TwoListWitness`. -/
lemma k3TwoListWitness_def : k3TwoListWitness = ⟨3, ⊤, fun _ ↦ {0, 1}⟩ := by rfl

/-- `c4TwoListWitness` belongs to `twoListColorableLanguage 3`. -/
theorem c4TwoListWitness_mem_twoListColorableLanguage :
    c4TwoListWitness ∈ twoListColorableLanguage 3 := by
  refine ⟨fun v ↦ by fin_cases v <;> decide,
    ⟨Coloring.mk (fun i ↦ if i.val % 2 = 0 then 0 else 2) ?_, fun v ↦ ?_⟩⟩
  · intro (u : Fin 4) (v : Fin 4) huv
    change (cycleGraph 4).Adj u v at huv; rw [cycleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · fin_cases v <;> decide

/-- `k3TwoListWitness` does not belong to `twoListColorableLanguage 3`. -/
theorem k3TwoListWitness_not_mem_twoListColorableLanguage :
    k3TwoListWitness ∉ twoListColorableLanguage 3 := by
  rintro ⟨_, C, hC⟩
  have h0 := hC (0 : Fin 3)
  have h1 := hC (1 : Fin 3)
  have h2 := hC (2 : Fin 3)
  have h01 : C (0 : Fin 3) ≠ C (1 : Fin 3) := C.valid (by simp [k3TwoListWitness])
  have h02 : C (0 : Fin 3) ≠ C (2 : Fin 3) := C.valid (by simp [k3TwoListWitness])
  have h12 : C (1 : Fin 3) ≠ C (2 : Fin 3) := C.valid (by simp [k3TwoListWitness])
  simp only [k3TwoListWitness, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  have hv0 : (C (0 : Fin 3)).val = 0 ∨ (C (0 : Fin 3)).val = 1 :=
    h0.imp (congrArg Fin.val) (congrArg Fin.val)
  have hv1 : (C (1 : Fin 3)).val = 0 ∨ (C (1 : Fin 3)).val = 1 :=
    h1.imp (congrArg Fin.val) (congrArg Fin.val)
  have hv2 : (C (2 : Fin 3)).val = 0 ∨ (C (2 : Fin 3)).val = 1 :=
    h2.imp (congrArg Fin.val) (congrArg Fin.val)
  have hn01 : (C (0 : Fin 3)).val ≠ (C (1 : Fin 3)).val := Fin.val_ne_of_ne h01
  have hn02 : (C (0 : Fin 3)).val ≠ (C (2 : Fin 3)).val := Fin.val_ne_of_ne h02
  have hn12 : (C (1 : Fin 3)).val ≠ (C (2 : Fin 3)).val := Fin.val_ne_of_ne h12
  omega

/-- Non-vacuity: `twoListColorableLanguage 3` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_twoListColorableLanguage :
    ∃ I₁ I₂ : FinListGraph 3,
      I₁ ∈ twoListColorableLanguage 3 ∧ I₂ ∉ twoListColorableLanguage 3 :=
  ⟨c4TwoListWitness, k3TwoListWitness,
    c4TwoListWitness_mem_twoListColorableLanguage,
    k3TwoListWitness_not_mem_twoListColorableLanguage⟩

end Witnesses

end SimpleGraph
