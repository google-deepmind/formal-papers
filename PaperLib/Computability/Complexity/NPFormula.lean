module

public import PaperLib.Computability.Circuit.Tseitin
public import PaperLib.Computability.Complexity.CircuitCompilation
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Self-Delimiting Pair Codecs, Advice Simulation, and Uniform $\Pi_1$ $\mathrm{NP}$ Formulas

This module establishes the Karp--Lipton simulation of polynomial-time algorithms with
polynomial-length advice by polynomial-size De Morgan Boolean circuits and constructs uniform
$\Pi$-depth-$1$ ($3$-$\mathrm{CNF}$) Tseitin propositional formulas representing arbitrary
$\mathrm{NP}$ languages:

- **Self-delimiting binary pair codec & advice simulation**: `Computability.encodeBoolPairPadded`,
  `Computability.decodePairFst`, `Computability.decodePairSnd`, and
  `Computability.ComputableInPolyTime.exists_circuit_of_advice`.
- **Uniform $\Pi_1$ Tseitin formulas for $\mathrm{NP}$**: `Computability.NPWitness`,
  `Computability.nonempty_npWitness_iff_inNP`, `Computability.NPWitness.formula`,
  `Computability.NPWitness.auxCount`, `Computability.NPWitness.auxPoly`, and
  `Computability.NPWitness.sizePoly`, proving exact witness equisatisfiability and polynomial
  bounds.

## Main declarations

- `Computability.encodeBoolPairPadded`, `Computability.decodePairFst`,
  `Computability.decodePairSnd`, `Computability.ComputableInPolyTime.exists_circuit_of_advice`:
  two-bit pair padding/decoding and polynomial-advice circuit synthesis.
- `Computability.NPWitness`, `Computability.nonempty_npWitness_iff_inNP`,
  `Computability.NPWitness.formula`, `Computability.NPWitness.isPiDepthOne_formula`,
  `Computability.NPWitness.vars_formula_lt`, `Computability.NPWitness.auxCount_le`,
  `Computability.NPWitness.gateSize_formula_le`, `Computability.NPWitness.exists_eval_formula_iff`,
  `Computability.exists_npWitness_formula_sat_and_unsat`: uniform $\Pi$-depth-$1$ Tseitin
  translation of $\mathrm{NP}$ languages.

## References

* Jan Krajíček, *A limitation on the KPT interpolation*, arXiv:2004.02448 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace Computability

open BooleanCircuit Turing

/-! ### Self-Delimiting Binary Pair Codec and Advice-to-Circuit Synthesis -/

section PairCodecAndAdvice

/-- Encodes `(x, w)` into `2 * x.length + 2 + 2 * Q` bits (when `w.length ≤ Q`) using `0`-tagged
pairs `[false, b]` for `x`, delimiter `[true, true]`, `1`-tagged pairs `[true, b]` for `w`, and
trailing `false` padding. -/
@[expose] def encodeBoolPairPadded (x w : List Bool) (Q : ℕ) : List Bool :=
  (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++
    (w.flatMap fun b ↦ [true, b]) ++ List.replicate (2 * (Q - w.length)) false

/-- Definitional unfolding of `Computability.encodeBoolPairPadded`. -/
lemma encodeBoolPairPadded_def (x w : List Bool) (Q : ℕ) :
    encodeBoolPairPadded x w Q =
      (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++
        (w.flatMap fun b ↦ [true, b]) ++ List.replicate (2 * (Q - w.length)) false := rfl

private lemma length_flatMap_pair (tag : Bool) (u : List Bool) :
    (u.flatMap fun b ↦ [tag, b]).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons _ u ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private lemma getD_flatMap_pair_append (tag : Bool) (u rest : List Bool) (k : ℕ) :
    ((u.flatMap fun b ↦ [tag, b]) ++ rest).getD (2 * k) false =
      (if k < u.length then tag else rest.getD (2 * (k - u.length)) false) ∧
    ((u.flatMap fun b ↦ [tag, b]) ++ rest).getD (2 * k + 1) false =
      (if h : k < u.length then u[k] else rest.getD (2 * (k - u.length) + 1) false) := by
  induction u generalizing k with
  | nil => simp
  | cons b u ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    cases k with
    | zero => simp [List.getD_eq_getElem?_getD]
    | succ k' =>
      have h0 : 2 * (k' + 1) = (2 * k') + 2 := by omega
      have h1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      have hsub : k' + 1 - (u.length + 1) = k' - u.length := by omega
      have hlt : (k' + 1 < u.length + 1) ↔ (k' < u.length) := by omega
      rcases ih k' with ⟨ih0, ih1⟩
      constructor
      · rw [h0]
        change ((u.flatMap fun c ↦ [tag, c]) ++ rest).getD (2 * k') false = _
        rw [ih0, hsub]; simp [hlt]
      · rw [h1]
        change ((u.flatMap fun c ↦ [tag, c]) ++ rest).getD (2 * k' + 1) false = _
        rw [ih1, hsub]
        by_cases hk' : k' < u.length
        · have hk1 : k' + 1 < u.length + 1 := by omega
          simp [hk', hk1]
        · have hk1 : ¬ (k' + 1 < u.length + 1) := by omega
          simp [hk', hk1]

/-- Exact length `(encodeBoolPairPadded x w Q).length = 2 * x.length + 2 + 2 * Q` whenever
`w.length ≤ Q`. -/
theorem length_encodeBoolPairPadded {x w : List Bool} {Q : ℕ} (hw : w.length ≤ Q) :
    (encodeBoolPairPadded x w Q).length = 2 * x.length + 2 + 2 * Q := by
  simp only [encodeBoolPairPadded, List.length_append, length_flatMap_pair, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

/-- Number of leading `0`-tagged two-bit blocks in `L : List Bool`. -/
@[expose] def decodePairFstLen (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun k ↦
    (List.range (k + 1)).all fun j ↦ !(L.getD (2 * j) false)).length

/-- Decoded first binary component `π₁(L)` of a two-bit pair-encoded word `L`. -/
@[expose] def decodePairFst (L : List Bool) : List Bool :=
  (List.range (decodePairFstLen L)).map fun k ↦ L.getD (2 * k + 1) false

/-- Number of `1`-tagged two-bit blocks immediately following the delimiter at
`decodePairFstLen L`. -/
@[expose] def decodePairSndLen (L : List Bool) : ℕ :=
  let n := decodePairFstLen L
  ((List.range (L.length / 2 - (n + 1))).filter fun r ↦
    (List.range (r + 1)).all fun s ↦ L.getD (2 * (n + 1 + s)) false).length

/-- Decoded second binary component `π₂(L)` of a two-bit pair-encoded word `L`. -/
@[expose] def decodePairSnd (L : List Bool) : List Bool :=
  let n := decodePairFstLen L
  (List.range (decodePairSndLen L)).map fun r ↦ L.getD (2 * (n + 1 + r) + 1) false

private lemma filter_range_lt_length (N M : ℕ) (hMN : M ≤ N) :
    ((List.range N).filter (fun k ↦ decide (k < M))).length = M := by
  induction N with
  | zero => simp [show M = 0 by omega]
  | succ N ih =>
    by_cases h : M ≤ N
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (N < M) = false by simp; omega]
      simpa using ih h
    · obtain rfl : M = N + 1 := by omega
      rw [List.filter_eq_self.mpr fun k hk ↦ by simp [List.mem_range.mp hk], List.length_range]

private lemma filter_range_eq_lt (N M : ℕ) (hMN : M ≤ N) (P : ℕ → Bool)
    (hTrue : ∀ k < M, P k = true) (hFalse : ∀ k, M ≤ k → k < N → P k = false) :
    ((List.range N).filter P).length = M := by
  have hpred : ((List.range N).filter P) = (List.range N).filter (fun k ↦ decide (k < M)) := by
    refine List.filter_congr fun k hk ↦ ?_
    have hkN : k < N := List.mem_range.mp hk
    by_cases h : k < M
    · simp [h, hTrue k h]
    · simp [h, hFalse k (Nat.not_lt.mp h) hkN]
  rw [hpred]
  exact filter_range_lt_length N M hMN

private lemma decodePairFst_prefix (x suffix : List Bool) :
    let L := (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix
    decodePairFstLen L = x.length ∧ decodePairFst L = x := by
  intro L
  have hlen_ge : x.length + 1 ≤ L.length / 2 := by
    have hL : L.length = 2 * x.length + 2 + suffix.length := by
      simp only [L, List.length_append, length_flatMap_pair, List.length_cons, List.length_nil]
    omega
  have htag : ∀ j, L.getD (2 * j) false =
      if j < x.length then false
      else if j = x.length then true
      else suffix.getD (2 * (j - x.length - 1)) false := fun j ↦ by
    have h := (getD_flatMap_pair_append false x ([true, true] ++ suffix) j).1
    rw [show L = (x.flatMap fun b ↦ [false, b]) ++ ([true, true] ++ suffix) from
      List.append_assoc _ _ _, h]
    split_ifs with hj1 hj2
    · rfl
    · subst hj2; simp [List.getD_eq_getElem?_getD]
    · have hgt : 0 < j - x.length := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt)
      rw [show j - x.length - 1 = d by omega, hd, Nat.succ_eq_add_one,
        show 2 * (d + 1) = 2 * d + 2 by omega]
      rfl
  have hfLen : decodePairFstLen L = x.length := by
    refine filter_range_eq_lt (L.length / 2) x.length (by omega) _ (fun k hk ↦ ?_)
      (fun k hkx _ ↦ ?_)
    · rw [List.all_eq_true]
      intro j hj
      have hjx : j < x.length := Nat.lt_of_lt_of_le (List.mem_range.mp hj) hk
      rw [htag j]; simp [hjx]
    · rw [Bool.eq_false_iff]
      intro hall
      have hx := List.all_eq_true.mp hall x.length (List.mem_range.mpr (by omega))
      rw [htag x.length] at hx; simp at hx
  refine ⟨hfLen, ?_⟩
  rw [decodePairFst, hfLen]
  refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range]
  have h := (getD_flatMap_pair_append false x ([true, true] ++ suffix) k).2
  rw [show L = (x.flatMap fun b ↦ [false, b]) ++ ([true, true] ++ suffix) from
    List.append_assoc _ _ _, h]
  simp [hk1]

/-- Any `L` starting with `(x.flatMap fun b ↦ [false, b]) ++ [true, true]` followed by `2 * Q`
suffix bits decodes `decodePairFst L = x` and `(decodePairSnd L).length ≤ Q`. -/
theorem decodePair_prefix_bound (x suffix : List Bool) {Q : ℕ} (hsuf : suffix.length = 2 * Q) :
    let L := (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix
    decodePairFst L = x ∧ (decodePairSnd L).length ≤ Q := by
  intro L
  obtain ⟨hfLen, hf⟩ := decodePairFst_prefix x suffix
  refine ⟨hf, ?_⟩
  rw [decodePairSnd, List.length_map, List.length_range]
  dsimp only [decodePairSndLen]
  rw [hfLen]
  have hL : L.length / 2 = x.length + 1 + Q := by
    have : L.length = 2 * (x.length + 1 + Q) := by
      simp only [L, List.length_append, length_flatMap_pair, List.length_cons, List.length_nil,
        hsuf]; omega
    omega
  exact (List.length_filter_le _ _).trans (by simp [hL])

/-- Exact round-trip recovery for `encodeBoolPairPadded x w Q` when `w.length ≤ Q`. -/
theorem decodePair_encodeBoolPairPadded (x w : List Bool) {Q : ℕ}
    (hw : w.length ≤ Q) :
    decodePairFst (encodeBoolPairPadded x w Q) = x ∧
      decodePairSnd (encodeBoolPairPadded x w Q) = w := by
  let pad := List.replicate (2 * (Q - w.length)) false
  let suffix := (w.flatMap fun b ↦ [true, b]) ++ pad
  have hL_eq : encodeBoolPairPadded x w Q =
      (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix := by
    simp only [encodeBoolPairPadded, suffix, pad, List.append_assoc]
  rw [hL_eq]
  obtain ⟨hfLen, hf⟩ := decodePairFst_prefix x suffix
  refine ⟨hf, ?_⟩
  have hsuf_len : suffix.length = 2 * Q := by
    simp only [suffix, pad, List.length_append, length_flatMap_pair, List.length_replicate]; omega
  have hdiv : ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix).length / 2 -
      (x.length + 1) = Q := by
    have htot : ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix).length =
        2 * (x.length + 1 + Q) := by
      simp only [List.length_append, length_flatMap_pair, List.length_cons, List.length_nil,
        hsuf_len]; omega
    omega
  have hshift : ∀ r,
      ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix).getD
        (2 * (x.length + 1 + r)) false = suffix.getD (2 * r) false ∧
      ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix).getD
        (2 * (x.length + 1 + r) + 1) false = suffix.getD (2 * r + 1) false := fun r ↦ by
    let pre := (x.flatMap fun b ↦ [false, b]) ++ [true, true]
    have hpre : pre.length = 2 * x.length + 2 := by
      simp only [pre, List.length_append, length_flatMap_pair, List.length_cons, List.length_nil]
    constructor
    · change (pre ++ suffix).getD (2 * (x.length + 1 + r)) false = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpre]; omega), hpre,
        show 2 * (x.length + 1 + r) - (2 * x.length + 2) = 2 * r by omega]
    · change (pre ++ suffix).getD (2 * (x.length + 1 + r) + 1) false = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpre]; omega), hpre,
        show 2 * (x.length + 1 + r) + 1 - (2 * x.length + 2) = 2 * r + 1 by omega]
  have hsLen : decodePairSndLen ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suffix) =
      w.length := by
    dsimp only [decodePairSndLen]
    rw [hfLen, hdiv]
    refine filter_range_eq_lt Q w.length hw _ (fun r hr ↦ ?_) (fun r _ _ ↦ ?_)
    · rw [List.all_eq_true]
      intro s hs
      have hsw : s < w.length := Nat.lt_of_lt_of_le (List.mem_range.mp hs) hr
      rw [(hshift s).1, (getD_flatMap_pair_append true w pad s).1]
      simp [hsw]
    · rw [Bool.eq_false_iff]
      intro hall
      have hw0 := List.all_eq_true.mp hall w.length (List.mem_range.mpr (by omega))
      rw [(hshift w.length).1, (getD_flatMap_pair_append true w pad w.length).1] at hw0
      have hpad0 : pad.getD 0 false = false := by
        dsimp only [pad]
        cases 2 * (Q - w.length) <;> simp [List.getD_eq_getElem?_getD]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, mul_zero, hpad0] at hw0
      cases hw0
  rw [decodePairSnd, hsLen, hfLen]
  refine List.ext_getElem (by simp) fun r hr1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hr1
  simp only [List.getElem_map, List.getElem_range]
  rw [(hshift r).2, (getD_flatMap_pair_append true w pad r).2]
  simp [hr1]

@[simp, grind =] lemma decodePairFst_encodeBoolPairPadded (x w : List Bool) (Q : ℕ) :
    decodePairFst (encodeBoolPairPadded x w Q) = x := by
  have h : encodeBoolPairPadded x w Q = (x.flatMap fun b ↦ [false, b]) ++ [true, true] ++
      ((w.flatMap fun b ↦ [true, b]) ++ List.replicate (2 * (Q - w.length)) false) := by
    simp only [encodeBoolPairPadded, List.append_assoc]
  rw [h]
  exact (decodePairFst_prefix x _).2

@[simp, grind =] lemma decodePairSnd_encodeBoolPairPadded_self (x w : List Bool) :
    decodePairSnd (encodeBoolPairPadded x w w.length) = w :=
  (decodePair_encodeBoolPairPadded x w le_rfl).2

/-- `decodePairFst` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decodePairFst :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      decodePairFst := by
  let idB := (id : List Bool → List Bool)
  have hlen2 : ComputableInPolyTime idB unaryUnit (fun L ↦ L.length / 2) :=
    ((computableInPolyTime_length idB).prodMk
      (computableInPolyTime_const idB unaryUnit 2)).comp computableInPolyTime_div_unary
  let enc1 := encodeProdList idB unaryUnit
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun p : List Bool × ℕ ↦ p.2 + 1) :=
    (computableInPolyTime_snd idB unaryUnit).comp computableInPolyTime_succ_unary
  let enc2 := encodeProdList enc1 unaryUnit
  have h2j : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ 2 * q.2) :=
    ((computableInPolyTime_const enc2 unaryUnit 2).prodMk
      (computableInPolyTime_snd enc1 unaryUnit)).comp computableInPolyTime_mul_unary
  have htagNeg : ComputableInPolyTime enc2 encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ !(q.1.1.getD (2 * q.2) false)) :=
    ((((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst idB unaryUnit)).prodMk h2j).comp
      computableInPolyTime_list_getD).not
  have hfLen : ComputableInPolyTime idB unaryUnit decodePairFstLen :=
    hlen2.count_lt (hk1.forall_lt htagNeg)
  have h2k1 : ComputableInPolyTime enc1 unaryUnit (fun p : List Bool × ℕ ↦ 2 * p.2 + 1) :=
    ((((computableInPolyTime_const enc1 unaryUnit 2).prodMk
      (computableInPolyTime_snd idB unaryUnit)).comp computableInPolyTime_mul_unary).comp
      computableInPolyTime_succ_unary)
  exact hfLen.build_bool_list
    (((computableInPolyTime_fst idB unaryUnit).prodMk h2k1).comp computableInPolyTime_list_getD)

/-- `decodePairSnd` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decodePairSnd :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      decodePairSnd := by
  let idB := (id : List Bool → List Bool)
  have hfLen : ComputableInPolyTime idB unaryUnit decodePairFstLen := by
    have hlen2 : ComputableInPolyTime idB unaryUnit (fun L ↦ L.length / 2) :=
      ((computableInPolyTime_length idB).prodMk
        (computableInPolyTime_const idB unaryUnit 2)).comp computableInPolyTime_div_unary
    let enc1 := encodeProdList idB unaryUnit
    have hk1 : ComputableInPolyTime enc1 unaryUnit (fun p : List Bool × ℕ ↦ p.2 + 1) :=
      (computableInPolyTime_snd idB unaryUnit).comp computableInPolyTime_succ_unary
    let enc2 := encodeProdList enc1 unaryUnit
    have h2j : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ 2 * q.2) :=
      ((computableInPolyTime_const enc2 unaryUnit 2).prodMk
        (computableInPolyTime_snd enc1 unaryUnit)).comp computableInPolyTime_mul_unary
    exact hlen2.count_lt (hk1.forall_lt
      ((((computableInPolyTime_fst enc1 unaryUnit).comp
        (computableInPolyTime_fst idB unaryUnit)).prodMk h2j).comp
        computableInPolyTime_list_getD).not)
  have hrem : ComputableInPolyTime idB unaryUnit
      (fun L ↦ L.length / 2 - (decodePairFstLen L + 1)) :=
    ((((computableInPolyTime_length idB).prodMk
      (computableInPolyTime_const idB unaryUnit 2)).comp computableInPolyTime_div_unary).prodMk
      (hfLen.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_sub_unary
  let enc1 := encodeProdList idB unaryUnit
  have hr1 : ComputableInPolyTime enc1 unaryUnit (fun p : List Bool × ℕ ↦ p.2 + 1) :=
    (computableInPolyTime_snd idB unaryUnit).comp computableInPolyTime_succ_unary
  let enc2 := encodeProdList enc1 unaryUnit
  have hL2 : ComputableInPolyTime enc2 idB (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_fst idB unaryUnit)
  have hIdx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ 2 * (decodePairFstLen q.1.1 + 1 + q.2)) :=
    ((computableInPolyTime_const enc2 unaryUnit 2).prodMk
      ((((hL2.comp hfLen).comp computableInPolyTime_succ_unary).prodMk
        (computableInPolyTime_snd enc1 unaryUnit)).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_mul_unary
  have hsLen : ComputableInPolyTime idB unaryUnit decodePairSndLen :=
    hrem.count_lt (hr1.forall_lt ((hL2.prodMk hIdx2).comp computableInPolyTime_list_getD))
  have hIdxBit : ComputableInPolyTime enc1 unaryUnit
      (fun p : List Bool × ℕ ↦ 2 * (decodePairFstLen p.1 + 1 + p.2) + 1) :=
    (((computableInPolyTime_const enc1 unaryUnit 2).prodMk
      (((((computableInPolyTime_fst idB unaryUnit).comp hfLen).comp
        computableInPolyTime_succ_unary).prodMk
        (computableInPolyTime_snd idB unaryUnit)).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_mul_unary).comp computableInPolyTime_succ_unary
  exact hsLen.build_bool_list
    (((computableInPolyTime_fst idB unaryUnit).prodMk hIdxBit).comp computableInPolyTime_list_getD)

private def adviceWireMap (n : ℕ) (adv : List Bool)
    (i : Fin (2 * n + 2 + 2 * adv.length)) : Bool ⊕ Fin n :=
  if hi : i.val < 2 * n then
    if i.val % 2 = 0 then .inl false else .inr ⟨i.val / 2, by omega⟩
  else if i.val < 2 * n + 2 then
    .inl true
  else
    let r := i.val - (2 * n + 2)
    if r % 2 = 0 then .inl true else .inl (adv.getD (r / 2) false)

private lemma ofFn_adviceWireMap (n : ℕ) (adv : List Bool) (x : Fin n → Bool)
    {f : Fin (2 * n + 2 + 2 * adv.length) → Bool}
    (hf : ∀ i, f i = Sum.elim id x (adviceWireMap n adv i)) :
    List.ofFn f = encodeBoolPairPadded (List.ofFn x) adv adv.length := by
  have hlen : (encodeBoolPairPadded (List.ofFn x) adv adv.length).length =
      2 * n + 2 + 2 * adv.length := by
    simpa using length_encodeBoolPairPadded (x := List.ofFn x) le_rfl
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 ↦ ?_
  have hi : i < 2 * n + 2 + 2 * adv.length := by simpa using hi1
  rw [List.getElem_ofFn, hf, show (⟨i, _⟩ : Fin (2 * n + 2 + 2 * adv.length)) = ⟨i, hi⟩ from rfl,
    ← List.getD_eq_getElem _ false hi2]
  clear hi1 hi2
  simp only [adviceWireMap]
  have hEq : encodeBoolPairPadded (List.ofFn x) adv adv.length =
      ((List.ofFn x).flatMap fun b ↦ [false, b]) ++
        ([true, true] ++ (adv.flatMap fun b ↦ [true, b])) := by
    simp only [encodeBoolPairPadded, Nat.sub_self, mul_zero, List.replicate_zero, List.append_nil,
      List.append_assoc]
  rw [hEq]
  by_cases h1 : i < 2 * n
  · simp only [h1, ↓reduceDIte]
    have hdiv : i / 2 < n := by omega
    rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
    · have hk : i = 2 * (i / 2) := by omega
      simp only [hm0, ↓reduceIte, Sum.elim_inl, id_eq]
      rw [hk, (getD_flatMap_pair_append false (List.ofFn x) _ (i / 2)).1]
      simp [hdiv]
    · have hk : i = 2 * (i / 2) + 1 := by omega
      simp only [hm1, one_ne_zero, ↓reduceIte, Sum.elim_inr]
      conv_rhs => rw [hk]
      rw [(getD_flatMap_pair_append false (List.ofFn x) _ (i / 2)).2]
      simp [hdiv]
  · simp only [h1, ↓reduceDIte]
    have hpre : ((List.ofFn x).flatMap fun b ↦ [false, b]).length = 2 * n := by
      rw [length_flatMap_pair, List.length_ofFn]
    have hrhs : (((List.ofFn x).flatMap fun b ↦ [false, b]) ++
        ([true, true] ++ (adv.flatMap fun b ↦ [true, b]))).getD i false =
        ([true, true] ++ (adv.flatMap fun b ↦ [true, b])).getD (i - 2 * n) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpre]; omega), hpre]
    rw [hrhs]
    by_cases h2 : i < 2 * n + 2
    · simp only [h2, ↓reduceIte]
      have : i - 2 * n = 0 ∨ i - 2 * n = 1 := by omega
      rcases this with h0 | h0 <;> simp [h0, List.getD_eq_getElem?_getD]
    · simp only [h2, ↓reduceIte]
      have hsub : i - 2 * n = (i - (2 * n + 2)) + 2 := by omega
      rw [hsub]
      change _ = (adv.flatMap fun b ↦ [true, b]).getD (i - (2 * n + 2)) false
      rw [← List.append_nil (adv.flatMap fun b ↦ [true, b])]
      set r := i - (2 * n + 2)
      have hr : r / 2 < adv.length := by omega
      rcases Nat.mod_two_eq_zero_or_one r with hm0 | hm1
      · have hk : r = 2 * (r / 2) := by omega
        simp only [hm0, ↓reduceIte, Sum.elim_inl, id_eq]
        conv_rhs => rw [hk]
        rw [(getD_flatMap_pair_append true adv [] (r / 2)).1]
        simp [hr]
      · have hk : r = 2 * (r / 2) + 1 := by omega
        simp only [hm1, one_ne_zero, ↓reduceIte, Sum.elim_inl, id_eq]
        conv_rhs => rw [hk]
        rw [(getD_flatMap_pair_append true adv [] (r / 2)).2]
        simp [hr, List.getD_eq_getElem?_getD]

/-- Karp--Lipton advice-to-circuit synthesis: any polynomial-time Boolean decider
`D : List Bool × List Bool → Bool` supplied with binary advice `adv` of length at most
`qAdv.eval n` compiles at each input length `n` into a circuit `C : Circuit (Fin n)` of polynomial
gate size computing `x ↦ D (List.ofFn x, adv)`. -/
theorem ComputableInPolyTime.exists_circuit_of_advice {D : List Bool × List Bool → Bool}
    (hD : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) encodeBool D)
    (qAdv : Polynomial ℕ) :
    ∃ pC : Polynomial ℕ, ∀ (n : ℕ) (adv : List Bool), adv.length ≤ qAdv.eval n →
      ∃ C : Circuit (Fin n), C.size ≤ pC.eval n ∧
        ∀ x : Fin n → Bool, C.eval x = D (List.ofFn x, adv) := by
  have hDec : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ D (decodePairFst L, decodePairSnd L)) :=
    (computableInPolyTime_decodePairFst.prodMk computableInPolyTime_decodePairSnd).comp hD
  rcases computableInPolyTime_iff.mp hDec with ⟨MV⟩
  let mPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.C 2 * qAdv
  refine ⟨MV.circuitPoly.comp mPoly, fun n adv hadv ↦ ?_⟩
  let m := 2 * n + 2 + 2 * adv.length
  let C : Circuit (Fin n) := (MV.circuit m).fixInputs (adviceWireMap n adv)
  refine ⟨C, ?_, fun x ↦ ?_⟩
  · rw [Circuit.size_fixInputs]
    have hm : m ≤ mPoly.eval n := by
      simp only [m, mPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
    exact (MV.size_circuit_le m).trans (by
      rw [Polynomial.eval_comp]; exact MV.circuitPoly.monotone_eval_nat hm)
  · dsimp only [C]
    rw [Circuit.eval_fixInputs, MV.eval_circuit,
      ofFn_adviceWireMap n adv x (fun i ↦ by cases adviceWireMap n adv i <;> rfl)]
    obtain ⟨hf, hs⟩ := decodePair_encodeBoolPairPadded (List.ofFn x) adv le_rfl
    rw [hf, hs]

end PairCodecAndAdvice

/-! ### Uniform $\Pi_1$ ($3$-$\mathrm{CNF}$) Tseitin Formulas for $\mathrm{NP}$ Languages -/

/-- Explicit $\mathrm{NP}$ witness representation of `U : Set (List Bool)`, bundling a certificate
length polynomial `q`, a binary witness verifier `verify`, a polynomial-time `FinTM2` realization
`polyTime`, and the membership equivalence `mem_iff`. -/
structure NPWitness (U : Set (List Bool)) where
  /-- Polynomial upper bound on witness bit-length as a function of input bit-length. -/
  q : Polynomial ℕ
  /-- Binary witness verification predicate `(x, w) ↦ Bool`. -/
  verify : List Bool × List Bool → Bool
  /-- Deterministic polynomial-time `FinTM2` machine computing `verify`. -/
  polyTime : TM2ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) encodeBool verify
  /-- Exact $\mathrm{NP}$ witness characterization of `U`. -/
  mem_iff : ∀ x : List Bool, x ∈ U ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ verify (x, w)

/-- A binary language `U` belongs to `InNP id` if and only if `NPWitness U` is nonempty. -/
theorem nonempty_npWitness_iff_inNP {U : Set (List Bool)} :
    Nonempty (NPWitness U) ↔ InNP (id : List Bool → List Bool) U := by
  constructor
  · rintro ⟨W⟩
    exact inNP_iff.mpr ⟨W.q, W.verify, computableInPolyTime_iff.mpr ⟨W.polyTime⟩, W.mem_iff⟩
  · intro hNP
    rcases inNP_iff.mp hNP with ⟨q, V, hVP, hV⟩
    rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
    exact ⟨⟨q, V, MV, hV⟩⟩

namespace NPWitness

section TseitinTranslation

variable {U : Set (List Bool)}

private noncomputable def pairVerifyMachine (W : NPWitness U) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ W.verify (decodePairFst L, decodePairSnd L)) :=
  let hDec : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ W.verify (decodePairFst L, decodePairSnd L)) :=
    (computableInPolyTime_decodePairFst.prodMk computableInPolyTime_decodePairSnd).comp
      (computableInPolyTime_iff.mpr ⟨W.polyTime⟩)
  Classical.choice (computableInPolyTime_iff.mp hDec)

private def npWireMap (n Q : ℕ) (i : Fin (2 * n + 2 + 2 * Q)) : Bool ⊕ Fin (n + 2 * Q) :=
  if hi : i.val < 2 * n then
    if i.val % 2 = 0 then .inl false else .inr ⟨i.val / 2, by omega⟩
  else if h2 : i.val < 2 * n + 2 then
    .inl true
  else
    .inr ⟨n + (i.val - (2 * n + 2)), by have := i.isLt; omega⟩

private lemma ofFn_npWireMap (n Q : ℕ) (z : Fin (n + 2 * Q) → Bool)
    {f : Fin (2 * n + 2 + 2 * Q) → Bool}
    (hf : ∀ i, f i = Sum.elim id z (npWireMap n Q i)) :
    List.ofFn f =
      ((List.ofFn fun i : Fin n ↦ z ⟨i.val, by omega⟩).flatMap fun b ↦ [false, b]) ++
        [true, true] ++ List.ofFn (fun r : Fin (2 * Q) ↦ z ⟨n + r.val, by omega⟩) := by
  let x := List.ofFn fun i : Fin n ↦ z ⟨i.val, by omega⟩
  let suf := List.ofFn fun r : Fin (2 * Q) ↦ z ⟨n + r.val, by omega⟩
  have hrhs_len : ((x.flatMap fun b ↦ [false, b]) ++ [true, true] ++ suf).length =
      2 * n + 2 + 2 * Q := by
    simp only [x, suf, List.length_append, length_flatMap_pair, List.length_ofFn,
      List.length_cons, List.length_nil]
  refine List.ext_getElem (by rw [List.length_ofFn, hrhs_len]) fun i hi1 hi2 ↦ ?_
  have hi : i < 2 * n + 2 + 2 * Q := by simpa using hi1
  rw [List.getElem_ofFn, hf, show (⟨i, _⟩ : Fin (2 * n + 2 + 2 * Q)) = ⟨i, hi⟩ from rfl,
    ← List.getD_eq_getElem _ false hi2, List.append_assoc]
  clear hi1 hi2
  simp only [npWireMap]
  by_cases h1 : i < 2 * n
  · simp only [h1, ↓reduceDIte]
    have hdiv : i / 2 < n := by omega
    rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
    · have hk : i = 2 * (i / 2) := by omega
      simp only [hm0, ↓reduceIte, Sum.elim_inl, id_eq]
      rw [hk, (getD_flatMap_pair_append false x _ (i / 2)).1]
      simp [x, hdiv]
    · have hk : i = 2 * (i / 2) + 1 := by omega
      simp only [hm1, one_ne_zero, ↓reduceIte, Sum.elim_inr]
      conv_rhs => rw [hk]
      rw [(getD_flatMap_pair_append false x _ (i / 2)).2]
      simp [x, hdiv]
  · simp only [h1, ↓reduceDIte]
    have hpre : (x.flatMap fun b ↦ [false, b]).length = 2 * n := by
      simp only [x, length_flatMap_pair, List.length_ofFn]
    have hrhs : ((x.flatMap fun b ↦ [false, b]) ++ ([true, true] ++ suf)).getD i false =
        ([true, true] ++ suf).getD (i - 2 * n) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpre]; omega), hpre]
    rw [hrhs]
    by_cases h2 : i < 2 * n + 2
    · simp only [h2, ↓reduceDIte]
      have : i - 2 * n = 0 ∨ i - 2 * n = 1 := by omega
      rcases this with h0 | h0 <;> simp [h0, List.getD_eq_getElem?_getD]
    · simp only [h2, ↓reduceDIte]
      have hsub : i - 2 * n = (i - (2 * n + 2)) + 2 := by omega
      rw [hsub]
      change _ = suf.getD (i - (2 * n + 2)) false
      have hr : i - (2 * n + 2) < 2 * Q := by omega
      simp [suf, hr, List.getD_eq_getElem?_getD]

/-- Restricted verification circuit on `n` input wires and `2 * W.q.eval n` witness-pair wires. -/
noncomputable def verifyCircuit (W : NPWitness U) (n : ℕ) : Circuit (Fin (n + 2 * W.q.eval n)) :=
  (W.pairVerifyMachine.circuit (2 * n + 2 + 2 * W.q.eval n)).fixInputs (npWireMap n (W.q.eval n))

/-- Number of auxiliary atoms `y` (witness-pair wires plus Tseitin gate atoms) in `W.formula n`. -/
noncomputable def auxCount (W : NPWitness U) (n : ℕ) : ℕ :=
  2 * W.q.eval n + (W.verifyCircuit n).size

/-- Uniform $\Pi$-depth-$1$ ($3$-$\mathrm{CNF}$) propositional formula $\Phi_W^{(n)}(x, y)$ over
primary atoms `0, ..., n - 1` and auxiliary atoms `n, ..., n + W.auxCount n - 1`. -/
noncomputable def formula (W : NPWitness U) (n : ℕ) : Formula ℕ :=
  (W.verifyCircuit n).tseitinFormula

/-- Polynomial upper bound on `W.auxCount n`. -/
noncomputable def auxPoly (W : NPWitness U) : Polynomial ℕ :=
  let mPoly := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.C 2 * W.q
  Polynomial.C 2 * W.q + W.pairVerifyMachine.circuitPoly.comp mPoly

/-- Polynomial upper bound on `(W.formula n).gateSize`. -/
noncomputable def sizePoly (W : NPWitness U) : Polynomial ℕ :=
  let mPoly := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.C 2 * W.q
  Polynomial.C 14 * (W.pairVerifyMachine.circuitPoly.comp mPoly) + Polynomial.C 2

/-- `W.formula n` belongs to `Formula.IsPiDepthOne` ($3$-$\mathrm{CNF}$). -/
theorem isPiDepthOne_formula (W : NPWitness U) (n : ℕ) : (W.formula n).IsPiDepthOne :=
  (W.verifyCircuit n).isPiDepthOne_tseitinFormula

/-- Every variable occurring in `W.formula n` is strictly less than `n + W.auxCount n`. -/
theorem vars_formula_lt (W : NPWitness U) (n : ℕ) {v : ℕ} (hv : v ∈ (W.formula n).vars) :
    v < n + W.auxCount n := by
  have h := (W.verifyCircuit n).vars_tseitinFormula_lt hv
  dsimp only [auxCount]
  omega

/-- Polynomial bound on the number of auxiliary variables `W.auxCount n ≤ W.auxPoly.eval n`. -/
theorem auxCount_le (W : NPWitness U) (n : ℕ) : W.auxCount n ≤ W.auxPoly.eval n := by
  dsimp only [auxCount, verifyCircuit, auxPoly]
  rw [Circuit.size_fixInputs]
  have hsz := W.pairVerifyMachine.size_circuit_le (2 * n + 2 + 2 * W.q.eval n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

/-- Polynomial bound on internal formula gate count `(W.formula n).gateSize ≤ W.sizePoly.eval n`. -/
theorem gateSize_formula_le (W : NPWitness U) (n : ℕ) :
    (W.formula n).gateSize ≤ W.sizePoly.eval n := by
  dsimp only [formula, verifyCircuit, sizePoly]
  have hts := ((W.pairVerifyMachine.circuit (2 * n + 2 + 2 * W.q.eval n)).fixInputs
    (npWireMap n (W.q.eval n))).gateSize_tseitinFormula_le
  rw [Circuit.size_fixInputs] at hts
  have hsz := W.pairVerifyMachine.size_circuit_le (2 * n + 2 + 2 * W.q.eval n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

/-- Exact propositional $\mathrm{NP}$ translation: for every `x : Fin n → Bool`, `List.ofFn x ∈ U`
if and only if some auxiliary assignment `y : Fin (W.auxCount n) → Bool` satisfies `W.formula n` at
`tseitinEnv x y`. -/
theorem exists_eval_formula_iff (W : NPWitness U) (n : ℕ) (x : Fin n → Bool) :
    (∃ y : Fin (W.auxCount n) → Bool, (W.formula n).eval (tseitinEnv x y) = true) ↔
      List.ofFn x ∈ U := by
  let Q := W.q.eval n
  let C := W.verifyCircuit n
  have haux : W.auxCount n = 2 * Q + C.size := rfl
  constructor
  · rintro ⟨y, hy⟩
    let z : Fin (n + 2 * Q) → Bool := fun j ↦
      if hj : j.val < n then x ⟨j.val, hj⟩
      else y ⟨j.val - n, by have := j.isLt; omega⟩
    let g : Fin C.size → Bool := fun k ↦
      y ⟨2 * Q + k.val, by have := k.isLt; omega⟩
    have henv : tseitinEnv z g = tseitinEnv x y := by
      ext v
      by_cases hv1 : v < n
      · have hL := tseitinEnv_left z g ⟨v, by omega⟩
        have hR := tseitinEnv_left x y ⟨v, hv1⟩
        dsimp only at hL hR
        rw [hL, hR]
        simp [z, hv1]
      · by_cases hv2 : v < n + 2 * Q
        · have hL := tseitinEnv_left z g ⟨v, hv2⟩
          have hR := tseitinEnv_right x y ⟨v - n, by omega⟩
          dsimp only at hL hR
          rw [show n + (v - n) = v by omega] at hR
          rw [hL, hR]
          simp [z, hv1]
        · by_cases hv3 : v - (n + 2 * Q) < C.size
          · have hL := tseitinEnv_right z g ⟨v - (n + 2 * Q), hv3⟩
            have hR := tseitinEnv_right x y ⟨v - n, by omega⟩
            dsimp only at hL hR
            rw [show n + 2 * Q + (v - (n + 2 * Q)) = v by omega] at hL
            rw [show n + (v - n) = v by omega] at hR
            rw [hL, hR]
            dsimp only [g]
            congr 1; ext; dsimp only; omega
          · simp only [tseitinEnv_def, hv1, hv2, hv3, show ¬ (v - n < W.auxCount n) by omega,
              ↓reduceDIte]
    have hsat : C.tseitinFormula.eval (tseitinEnv z g) = true := by
      dsimp only [formula, C] at hy ⊢; rw [henv]; exact hy
    have hev : C.eval z = true := (C.exists_eval_tseitinFormula_iff z).mp ⟨g, hsat⟩
    dsimp only [C, verifyCircuit] at hev
    rw [Circuit.eval_fixInputs, W.pairVerifyMachine.eval_circuit,
      ofFn_npWireMap n (W.q.eval n) z (fun i ↦ by cases npWireMap n (W.q.eval n) i <;> rfl)] at hev
    have hz_x : (List.ofFn fun i : Fin n ↦ z ⟨i.val, by omega⟩) = List.ofFn x := by
      congr 1; ext i; simp [z, i.isLt]
    rw [hz_x] at hev
    let suf := List.ofFn fun r : Fin (2 * Q) ↦ z ⟨n + r.val, by omega⟩
    obtain ⟨hf, hs⟩ := decodePair_prefix_bound (List.ofFn x) suf (Q := Q) (by simp [suf])
    rw [hf] at hev
    rw [W.mem_iff]
    exact ⟨decodePairSnd (((List.ofFn x).flatMap fun b ↦ [false, b]) ++ [true, true] ++ suf),
      by simpa [List.length_ofFn] using hs, hev⟩
  · intro hxU
    obtain ⟨w, hw, hV⟩ := (W.mem_iff (List.ofFn x)).mp hxU
    have hwQ : w.length ≤ Q := by simpa [Q, List.length_ofFn] using hw
    let sufList := (w.flatMap fun b ↦ [true, b]) ++ List.replicate (2 * (Q - w.length)) false
    have hsuf_len : sufList.length = 2 * Q := by
      simp only [sufList, List.length_append, length_flatMap_pair, List.length_replicate]; omega
    let z : Fin (n + 2 * Q) → Bool := fun j ↦
      if hj : j.val < n then x ⟨j.val, hj⟩ else sufList.getD (j.val - n) false
    have hz_eval : C.eval z = true := by
      dsimp only [C, verifyCircuit]
      rw [Circuit.eval_fixInputs, W.pairVerifyMachine.eval_circuit,
        ofFn_npWireMap n (W.q.eval n) z (fun i ↦ by cases npWireMap n (W.q.eval n) i <;> rfl)]
      have hz_x : (List.ofFn fun i : Fin n ↦ z ⟨i.val, by omega⟩) = List.ofFn x := by
        congr 1; ext i; simp [z, i.isLt]
      have hz_suf : (List.ofFn fun r : Fin (2 * Q) ↦ z ⟨n + r.val, by omega⟩) = sufList := by
        refine List.ext_getElem (by simp [hsuf_len]) fun r hr1 hr2 ↦ ?_
        simp only [List.length_ofFn] at hr1
        simp only [List.getElem_ofFn, z, show ¬ (n + r < n) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact List.getD_eq_getElem sufList false hr2
      rw [hz_x, hz_suf]
      have hpad : ((List.ofFn x).flatMap fun b ↦ [false, b]) ++ [true, true] ++ sufList =
          encodeBoolPairPadded (List.ofFn x) w Q := by
        simp only [encodeBoolPairPadded, sufList, List.append_assoc]
      rw [hpad]
      obtain ⟨hf, hs⟩ := decodePair_encodeBoolPairPadded (List.ofFn x) w hwQ
      rw [hf, hs]; exact hV
    obtain ⟨g, hg⟩ := (C.exists_eval_tseitinFormula_iff z).mpr hz_eval
    let y : Fin (W.auxCount n) → Bool := fun k ↦
      if _ : k.val < 2 * Q then sufList.getD k.val false
      else g ⟨k.val - 2 * Q, by have := k.isLt; omega⟩
    refine ⟨y, ?_⟩
    have henv : tseitinEnv x y = tseitinEnv z g := by
      ext v
      by_cases hv1 : v < n
      · have hL := tseitinEnv_left x y ⟨v, hv1⟩
        have hR := tseitinEnv_left z g ⟨v, by omega⟩
        dsimp only at hL hR
        rw [hL, hR]
        simp [z, hv1]
      · by_cases hv2 : v < n + 2 * Q
        · have hL := tseitinEnv_right x y ⟨v - n, by omega⟩
          have hR := tseitinEnv_left z g ⟨v, hv2⟩
          dsimp only at hL hR
          rw [show n + (v - n) = v by omega] at hL
          rw [hL, hR]
          simp [y, z, hv1, show v - n < 2 * Q by omega]
        · by_cases hv3 : v - (n + 2 * Q) < C.size
          · have hL := tseitinEnv_right x y ⟨v - n, by omega⟩
            have hR := tseitinEnv_right z g ⟨v - (n + 2 * Q), hv3⟩
            dsimp only at hL hR
            rw [show n + (v - n) = v by omega] at hL
            rw [show n + 2 * Q + (v - (n + 2 * Q)) = v by omega] at hR
            rw [hL, hR]
            simp only [y, show ¬ (v - n < 2 * Q) by omega, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
          · simp only [tseitinEnv_def, hv1, hv2, hv3, show ¬ (v - n < W.auxCount n) by omega,
              ↓reduceDIte]
    dsimp only [formula, C]; rw [henv]; exact hg

end TseitinTranslation

end NPWitness

/-- Non-vacuity witness for `NPWitness.formula`: the language of binary words starting with `true`
admits an `NPWitness` whose $\Pi$-depth-$1$ formula at $n = 2$ is satisfiable on `(true, false)` and
unsatisfiable on `(false, true)`. -/
theorem exists_npWitness_formula_sat_and_unsat :
    ∃ (U : Set (List Bool)) (W : NPWitness U),
      (W.formula 2).IsPiDepthOne ∧
      (∃ y : Fin (W.auxCount 2) → Bool,
        (W.formula 2).eval (tseitinEnv (fun i : Fin 2 ↦ i.val == 0) y) = true) ∧
      ¬ (∃ y : Fin (W.auxCount 2) → Bool,
        (W.formula 2).eval (tseitinEnv (fun i : Fin 2 ↦ i.val == 1) y) = true) := by
  let U : Set (List Bool) := {x | x.headD false = true}
  have hP : InP (id : List Bool → List Bool) U :=
    InP.of_bool_computableInPolyTime _ computableInPolyTime_list_headD
  obtain ⟨W⟩ := nonempty_npWitness_iff_inNP.mpr hP.inNP
  refine ⟨U, W, W.isPiDepthOne_formula 2, ?_, ?_⟩
  · rw [W.exists_eval_formula_iff]
    decide
  · rw [W.exists_eval_formula_iff]
    decide

end Computability
