module

public import PaperLib.Computability.Complexity.Sigma2QBF.Basic
public import PaperLib.Computability.Complexity.CookLevin.PrefixEquisatisfiability
public import PaperLib.Computability.Complexity.CookLevin.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Cook–Levin Theorem for $\Sigma_2^{\mathrm{P}}$ and Distinct-Variable $\Sigma_2$-3-SAT Completeness

Establishes unconditional $\Sigma_2^{\mathrm{P}}$-completeness of canonical $\Sigma_2$-3-SAT
(`Computability.sigma2ThreeSATLanguage`) via prefix-constrained Cook–Levin spacetime tableaux, and
constructs a deterministic polynomial-time many-one reduction
(`Computability.toSigma2DistinctThreeSAT`) proving unconditional
$\Sigma_2^{\mathrm{P}}$-completeness of distinct-variable $\Sigma_2$-3-SAT with strictly more than
six clauses (`Computability.sigma2DistinctThreeSATLanguage`).

## Main declarations

- **$\Sigma_2^{\mathrm{P}}$ Cook–Levin theorem**:
  `Computability.extractMaskPrefix`, `Computability.encodeMaskPrefix`, `Computability.shiftClause`,
  `Computability.polyTimeManyOneReducible_of_inSigma2P_sigma2ThreeSAT`,
  `Computability.isSigma2PHard_sigma2ThreeSATLanguage`,
  `Computability.isSigma2PComplete_sigma2ThreeSATLanguage`,
  `Computability.IsSigma2PHard.of_sigma2ThreeSAT_reducible`.
- **Distinct-variable $> 6$-clause reduction**:
  `Computability.distinctClauseGadget`, `Computability.distinctPadClauses`,
  `Computability.toSigma2DistinctThreeSAT`, `Computability.toSigma2DistinctThreeSAT_isDistinctVar`,
  `Computability.six_lt_clauses_toSigma2DistinctThreeSAT`,
  `Computability.toSigma2DistinctThreeSAT_mem_iff`,
  `Computability.computableInPolyTime_toSigma2DistinctThreeSAT`,
  `Computability.polyTimeManyOneReducible_sigma2ThreeSAT_distinct`,
  `Computability.isSigma2PHard_sigma2DistinctThreeSATLanguage`,
  `Computability.isSigma2PComplete_sigma2DistinctThreeSATLanguage`,
  `Computability.IsSigma2PHard.of_sigma2DistinctThreeSAT_reducible`.

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing StateTransition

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

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pfinFlatMap [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, ComputableInPolyTime ea (id : List Bool → List Bool) (f k)) →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => pconst []
  | _ + 1, f, hf =>
    (papp (hf 0) (pfinFlatMap (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

private lemma pencClause [Finite αΓ] {v₁ v₂ v₃ : α → ℕ} {b₁ b₂ b₃ : α → Bool}
    (hv₁ : ComputableInPolyTime ea unaryUnit v₁)
    (hb₁ : ComputableInPolyTime ea encodeBool b₁)
    (hv₂ : ComputableInPolyTime ea unaryUnit v₂)
    (hb₂ : ComputableInPolyTime ea encodeBool b₂)
    (hv₃ : ComputableInPolyTime ea unaryUnit v₃)
    (hb₃ : ComputableInPolyTime ea encodeBool b₃) :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      encodeUnaryNat (v₁ x) ++ encodeUnaryNat (cond (b₁ x) 1 0) ++
      encodeUnaryNat (v₂ x) ++ encodeUnaryNat (cond (b₂ x) 1 0) ++
      encodeUnaryNat (v₃ x) ++ encodeUnaryNat (cond (b₃ x) 1 0) := by
  let encBit (b : α → Bool) (hb : ComputableInPolyTime ea encodeBool b) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ encodeUnaryNat (cond (b x) 1 0)) :=
    (ComputableInPolyTime.ite hb (pconst (eb := (id : List Bool → List Bool)) [true, false])
      (pconst (eb := (id : List Bool → List Bool)) [false])).of_eq fun x ↦ by
        cases b x <;> simp [encodeUnaryNat_def]
  exact papp (papp (papp (papp (papp (hv₁.comp computableInPolyTime_encodeUnaryNat)
    (encBit b₁ hb₁)) (hv₂.comp computableInPolyTime_encodeUnaryNat))
    (encBit b₂ hb₂)) (hv₃.comp computableInPolyTime_encodeUnaryNat)) (encBit b₃ hb₃)

end LocalCombinators

private lemma poly_sigma2_clauseVar (g : ThreeSATInstance → ℕ → ℕ)
    (hg : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ g p.1 p.2)) :
    ComputableInPolyTime (encodeProdList encodeSigma2ThreeSAT unaryUnit) unaryUnit
      (fun p ↦ g (sigma2ToThreeSAT p.1) p.2) :=
  ((pfst.comp computableInPolyTime_sigma2ToThreeSAT).prodMk psnd).comp hg

private lemma poly_sigma2_clausePol (g : ThreeSATInstance → ℕ → Bool)
    (hg : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ g p.1 p.2)) :
    ComputableInPolyTime (encodeProdList encodeSigma2ThreeSAT unaryUnit) encodeBool
      (fun p ↦ g (sigma2ToThreeSAT p.1) p.2) :=
  ((pfst.comp computableInPolyTime_sigma2ToThreeSAT).prodMk psnd).comp hg

/-! ### Section 1: Cook–Levin Theorem for $\Sigma_2^{\mathrm{P}}$ -/

/-- Decodes a fixed-length `2 * k` bit-prefix as a variable-length list of length `≤ k` by
keeping each `w[2 * i + 1]` whose flag bit `w[2 * i]` is `true`. -/
def extractMaskPrefix (k : ℕ) (w : List Bool) : List Bool :=
  (List.range k).flatMap fun i ↦
    if w.getD (2 * i) false then [w.getD (2 * i + 1) false] else []

/-- Definitional unfolding of `Computability.extractMaskPrefix`. -/
lemma extractMaskPrefix_def (k : ℕ) (w : List Bool) :
    extractMaskPrefix k w =
      (List.range k).flatMap fun i ↦
        if w.getD (2 * i) false then [w.getD (2 * i + 1) false] else [] := rfl

/-- Encodes a bitstring `u` of length `≤ k` into `2 * k` bits accepted by
`extractMaskPrefix k`. -/
def encodeMaskPrefix (k : ℕ) (u : List Bool) : List Bool :=
  (List.range k).flatMap fun i ↦
    if h : i < u.length then [true, u[i]'h] else [false, false]

/-- Definitional unfolding of `Computability.encodeMaskPrefix`. -/
lemma encodeMaskPrefix_def (k : ℕ) (u : List Bool) :
    encodeMaskPrefix k u =
      (List.range k).flatMap fun i ↦
        if h : i < u.length then [true, u[i]'h] else [false, false] := rfl

@[simp] lemma extractMaskPrefix_zero (w : List Bool) : extractMaskPrefix 0 w = [] := rfl

@[simp] lemma encodeMaskPrefix_zero (u : List Bool) : encodeMaskPrefix 0 u = [] := rfl

private lemma length_extractMaskPrefix_le (k : ℕ) (w : List Bool) :
    (extractMaskPrefix k w).length ≤ k := by
  rw [extractMaskPrefix_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have h1 : (if w.getD (2 * k) false then [w.getD (2 * k + 1) false] else []).length ≤ 1 := by
      cases w.getD (2 * k) false <;> simp
    omega

private lemma extractMaskPrefix_append_left (k : ℕ) (pref suf : List Bool)
    (hp : pref.length = 2 * k) :
    extractMaskPrefix k (pref ++ suf) = extractMaskPrefix k pref := by
  simp only [extractMaskPrefix_def]
  refine List.flatMap_congr fun i hi ↦ ?_
  have hi' : i < k := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : 2 * i < pref.length),
    List.getElem?_append_left (by omega : 2 * i + 1 < pref.length)]

private lemma length_flatMap_two (k : ℕ) (f : ℕ → List Bool) (hf : ∀ i, (f i).length = 2) :
    ((List.range k).flatMap f).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf k]
    omega

private lemma length_encodeMaskPrefix (k : ℕ) (u : List Bool) :
    (encodeMaskPrefix k u).length = 2 * k :=
  length_flatMap_two k _ fun i ↦ by split_ifs <;> rfl

private lemma getD_flatMap_two (n : ℕ) (f : ℕ → List Bool) (hf : ∀ i, (f i).length = 2)
    (j t : ℕ) (hj : j < n) (ht : t < 2) :
    ((List.range n).flatMap f).getD (2 * j + t) false = (f j).getD t false := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD]
    by_cases hjm : j < m
    · have hlt : 2 * j + t < ((List.range m).flatMap f).length := by
        rw [length_flatMap_two m f hf]; omega
      rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih hjm
    · obtain rfl : j = m := by omega
      have hge : ((List.range j).flatMap f).length ≤ 2 * j + t := by
        rw [length_flatMap_two j f hf]; omega
      rw [List.getElem?_append_right hge, length_flatMap_two j f hf,
        show 2 * j + t - 2 * j = t by omega, ← List.getD_eq_getElem?_getD]

private lemma list_range_add_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma flatMap_range_getElem_self (u : List Bool) :
    ((List.range u.length).flatMap fun i ↦
      if h : i < u.length then [u[i]'h] else []) = u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    have hr : List.range (xs ++ [b]).length = List.range xs.length ++ [xs.length] := by
      simp [List.range_succ]
    rw [hr, List.flatMap_append, List.flatMap_singleton, dite_eq_left (by simp)]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
    congr 1
    refine Eq.trans (List.flatMap_congr fun i hi ↦ ?_) ih
    have hi' : i < xs.length := List.mem_range.mp hi
    rw [dite_eq_left (by simp; omega), dite_eq_left hi']
    simp [List.getElem_append_left hi']

private lemma extractMaskPrefix_encodeMaskPrefix (k : ℕ) (u : List Bool) (hu : u.length ≤ k) :
    extractMaskPrefix k (encodeMaskPrefix k u) = u := by
  rw [extractMaskPrefix_def, encodeMaskPrefix_def]
  have hcongr : ((List.range k).flatMap fun i ↦
      if (List.flatMap (fun i ↦ if h : i < u.length then [true, u[i]'h] else [false, false])
          (List.range k)).getD (2 * i) false then
        [(List.flatMap (fun i ↦ if h : i < u.length then [true, u[i]'h] else [false, false])
          (List.range k)).getD (2 * i + 1) false]
      else []) =
      (List.range k).flatMap fun i ↦ if h : i < u.length then [u[i]'h] else [] := by
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < k := List.mem_range.mp hi
    have hf : ∀ m, (if h : m < u.length then [true, u[m]'h] else [false, false]).length = 2 :=
      fun m ↦ by split_ifs <;> rfl
    rw [show 2 * i = 2 * i + 0 from rfl, getD_flatMap_two k _ hf i 0 hi' (by omega),
      getD_flatMap_two k _ hf i 1 hi' (by omega)]
    by_cases hiu : i < u.length
    · rw [dite_eq_left hiu]; simp [hiu]
    · rw [dite_eq_right hiu]; simp [hiu]
  rw [hcongr, show k = u.length + (k - u.length) by omega, list_range_add_split,
    List.flatMap_append, flatMap_range_getElem_self, List.flatMap_eq_nil_iff.mpr (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; rw [dite_eq_right (by omega)]), List.append_nil]

private lemma computableInPolyTime_extractMaskPrefix :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ extractMaskPrefix p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hw : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hi : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (ℕ × List Bool) × ℕ ↦ q.2) := psnd
  have hb0 := pgetD hw (pmul (pconst 2) hi)
  have hb1 := pgetD hw (padd (pmul (pconst 2) hi) (pconst 1))
  exact pfst.build_flatMap_bool
    (ComputableInPolyTime.ite hb0 (hb1.comp computableInPolyTime_list_encodeBool_to_list)
      (pconst []))

/-- Shifts all variable indices of a 3-SAT clause `c` over `Fin n` upward by `m`. -/
def shiftClause (m n : ℕ) (c : ThreeSATClause n) : ThreeSATClause (m + n) :=
  ((⟨m + c.1.1.val, by omega⟩, c.1.2),
   (⟨m + c.2.1.1.val, by omega⟩, c.2.1.2),
   (⟨m + c.2.2.1.val, by omega⟩, c.2.2.2))

/-- Definitional unfolding of `Computability.shiftClause`. -/
lemma shiftClause_def (m n : ℕ) (c : ThreeSATClause n) :
    shiftClause m n c =
      ((⟨m + c.1.1.val, by omega⟩, c.1.2),
       (⟨m + c.2.1.1.val, by omega⟩, c.2.1.2),
       (⟨m + c.2.2.1.val, by omega⟩, c.2.2.2)) := rfl

private lemma shiftClause_satisfies_iff (m n : ℕ) (c : ThreeSATClause n)
    (X : Fin m → Bool) (Y : Fin n → Bool) :
    (shiftClause m n c).Satisfies (fun k ↦ qbfAssign X Y k.val) ↔ c.Satisfies Y := by
  simp only [shiftClause_def, ThreeSATClause.satisfies_iff, qbfAssign_right]

private def prefixWireClauses {tm : FinTM2} (P : TableauParams tm) (m : ℕ) (hm : m ≤ P.Q) :
    List (ThreeSATClause (m + P.tableauInstance.numVars)) :=
  (List.finRange m).flatMap fun r ↦
    (List.finRange (microBSym P.M)).flatMap fun i ↦
      let wIdx := (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
        (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).val
      let hwIdx : m + wIdx < m + P.tableauInstance.numVars := Nat.add_lt_add_left
        (lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).isLt
          (by rw [P.tableauInstance_def]; exact Nat.le_add_right _ _)) m
      let vT := encodeOptFinBits P.M.C (some (P.inR true)) i
      let vF := encodeOptFinBits P.M.C (some (P.inR false)) i
      [((⟨r.val, by omega⟩, false), (⟨m + wIdx, hwIdx⟩, vT), (⟨m + wIdx, hwIdx⟩, vT)),
       ((⟨r.val, by omega⟩, true), (⟨m + wIdx, hwIdx⟩, vF), (⟨m + wIdx, hwIdx⟩, vF))]

private lemma prefixWireClauses_satisfies_iff {tm : FinTM2} (P : TableauParams tm) (m : ℕ)
    (hm : m ≤ P.Q) (X : Fin m → Bool) (Y : Fin P.tableauInstance.numVars → Bool) :
    (∀ c ∈ prefixWireClauses P m hm, c.Satisfies (fun k ↦ qbfAssign X Y k.val)) ↔
      ∀ (r : Fin m) (i : Fin (microBSym P.M)),
        Y ⟨(P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r.val)
              (by have := P.hS; omega) i).val,
            lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
              (P.inSyms.length + r.val) (by have := P.hS; omega) i).isLt
              (by rw [P.tableauInstance_def]; exact Nat.le_add_right _ _)⟩ =
          encodeOptFinBits P.M.C (some (P.inR (X r))) i := by
  simp only [prefixWireClauses, List.mem_flatMap, List.mem_finRange, true_and,
    forall_exists_index, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h r i
    have hw := qbfAssign_right X Y ⟨(P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
      (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).val,
      lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
        (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).isLt
        (by rw [P.tableauInstance_def]; exact Nat.le_add_right _ _)⟩
    cases hX : X r
    · have hcF := h _ r i (Or.inr rfl)
      simp only [ThreeSATClause.satisfies_iff, qbfAssign_left, or_self] at hcF
      rw [hX, hw] at hcF; simp only [Bool.false_eq_true, false_or] at hcF; exact hcF
    · have hcT := h _ r i (Or.inl rfl)
      simp only [ThreeSATClause.satisfies_iff, qbfAssign_left, or_self] at hcT
      rw [hX, hw] at hcT; simp only [Bool.true_eq_false, false_or] at hcT; exact hcT
  · intro h c r i hr
    have hri := h r i
    have hw := qbfAssign_right X Y ⟨(P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
      (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).val,
      lt_of_lt_of_le (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
        (P.inSyms.length + r.val) (by have := P.hS; have := hm; omega) i).isLt
        (by rw [P.tableauInstance_def]; exact Nat.le_add_right _ _)⟩
    rcases hr with rfl | rfl <;>
    · simp only [ThreeSATClause.satisfies_iff, qbfAssign_left]
      cases hX : X r
      · first | exact Or.inl rfl | (rw [hX] at hri; rw [hw]; exact Or.inr (Or.inl hri))
      · first | exact Or.inl rfl | (rw [hX] at hri; rw [hw]; exact Or.inr (Or.inl hri))

/-- **Cook–Levin Theorem for $\Sigma_2^{\mathrm{P}}$**: every language `L ∈ InSigma2P ea` over a
finite alphabet `αΓ` polynomial-time many-one reduces to `sigma2ThreeSATLanguage` under
`(ea, encodeSigma2ThreeSAT)`. -/
theorem polyTimeManyOneReducible_of_inSigma2P_sigma2ThreeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InSigma2P ea L) :
    PolyTimeManyOneReducible ea encodeSigma2ThreeSAT L sigma2ThreeSATLanguage := by
  rcases inSigma2P_iff.mp hL with ⟨q₁, q₂, V, hVP, hVL⟩
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let hkP : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ q₁.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea q₁)
  let hmP : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ 2 * q₁.eval (ea p.1).length) :=
    pmul (pconst 2) hkP
  let hMask : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ extractMaskPrefix (q₁.eval (ea p.1).length) p.2) :=
    (hkP.prodMk psnd).comp computableInPolyTime_extractMaskPrefix
  let hDrop : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.drop (2 * q₁.eval (ea p.1).length)) :=
    (psnd.prodMk hmP).comp computableInPolyTime_list_drop
  let V' : α × List Bool → Bool := fun p ↦
    if p.2.length < 2 * q₁.eval (ea p.1).length then false
    else !(V ((p.1, extractMaskPrefix (q₁.eval (ea p.1).length) p.2),
      p.2.drop (2 * q₁.eval (ea p.1).length)))
  have hVP' : ComputableInPolyTime enc encodeBool V' :=
    (ComputableInPolyTime.ite
      (plt (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))) hmP)
      (pconst false) (((pfst.prodMk hMask).prodMk hDrop).comp hVP).not).of_eq fun ⟨x, w⟩ ↦ by
        dsimp only [V', Function.comp_apply, id_eq]
        by_cases h : w.length < 2 * q₁.eval (ea x).length <;> simp [h]
  rcases computableInPolyTime_iff.mp hVP' with ⟨MV'⟩
  let M : MicroCompiled MV'.tm := compileFinTM2 MV'.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV'.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV'.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV'.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV'.tm.k₁ c with
    | some s => MV'.outputAlphabet s
    | none => false
  let qTot : Polynomial ℕ := Polynomial.C 2 * q₁ + q₂
  let P (x : α) : TableauParams MV'.tm :=
    verifierTableauParams ea M inL inR hinR isAcceptSym qTot MV'.time x
  have hm_le : ∀ x : α, 2 * q₁.eval (ea x).length ≤ (P x).Q := fun x ↦ by
    simp only [P, verifierTableauParams_Q, qTot, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]; omega
  let f : α → Sigma2ThreeSATInstance := fun x ↦
    let m := 2 * q₁.eval (ea x).length
    let Ψ := (P x).tableauInstance
    ⟨m, Ψ.numVars, Ψ.clauses.map (shiftClause m Ψ.numVars) ++ prefixWireClauses (P x) m (hm_le x)⟩
  have hfP : ComputableInPolyTime ea encodeSigma2ThreeSAT f := by
    have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
      computableInPolyTime_length ea
    have hk : ComputableInPolyTime ea unaryUnit (fun x ↦ q₁.eval (ea x).length) :=
      computableInPolyTime_evalPoly_unary ea q₁
    have hm : ComputableInPolyTime ea unaryUnit (fun x ↦ 2 * q₁.eval (ea x).length) :=
      pmul (pconst 2) hk
    have hΨ : ComputableInPolyTime ea encodeThreeSAT (fun x ↦ (P x).tableauInstance) :=
      computableInPolyTime_verifierTableauInstance ea M inL inR hinR isAcceptSym qTot MV'.time
    have hNP : ComputableInPolyTime ea unaryUnit (fun x ↦ (P x).tableauInstance.numVars) :=
      hΨ.comp computableInPolyTime_numVars_threeSAT
    let encXJ := encodeProdList ea unaryUnit
    have hΨJ : ComputableInPolyTime encXJ (encodeProdList encodeThreeSAT unaryUnit)
        (fun p : α × ℕ ↦ ((P p.1).tableauInstance, p.2)) := (pfst.comp hΨ).prodMk psnd
    have hmJ : ComputableInPolyTime encXJ unaryUnit
        (fun p : α × ℕ ↦ 2 * q₁.eval (ea p.1).length) := pfst.comp hm
    have hShift : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
        ((P x).tableauInstance.clauses.map (shiftClause (2 * q₁.eval (ea x).length)
          (P x).tableauInstance.numVars)).flatMap fun c ↦
          encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
          encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
          encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0) := by
      refine ((hΨ.comp computableInPolyTime_numClauses_threeSAT).build_flatMap_bool
        (pencClause (padd hmJ (hΨJ.comp computableInPolyTime_clauseLit1Var))
          (hΨJ.comp computableInPolyTime_clauseLit1Pol)
          (padd hmJ (hΨJ.comp computableInPolyTime_clauseLit2Var))
          (hΨJ.comp computableInPolyTime_clauseLit2Pol)
          (padd hmJ (hΨJ.comp computableInPolyTime_clauseLit3Var))
          (hΨJ.comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ ?_
      dsimp only [Function.comp_apply]
      rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
      have hj' : j < (P x).tableauInstance.clauses.length := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, clauseLit1Var_of_lt hj',
        clauseLit1Pol_of_lt hj', clauseLit2Var_of_lt hj', clauseLit2Pol_of_lt hj',
        clauseLit3Var_of_lt hj', clauseLit3Pol_of_lt hj', shiftClause_def]
    have hS : ComputableInPolyTime ea unaryUnit (fun x ↦ (P x).S) :=
      (padd (padd (padd hn (computableInPolyTime_evalPoly_unary ea qTot))
        (pmul (pconst M.maxDepth)
          (computableInPolyTime_evalPoly_unary ea (MV'.time.comp (Polynomial.X + qTot)))))
        (pconst 1)).of_eq fun x ↦ by simp [P, Polynomial.eval_comp]
    let wWire (i : Fin (microBSym M)) (p : α × ℕ) : ℕ :=
      2 * q₁.eval (ea p.1).length +
        (P p.1).cellVar 0 (M.eK MV'.tm.k₀).val ((ea p.1).length + p.2) i.val
    have hwWire (i : Fin (microBSym M)) : ComputableInPolyTime encXJ unaryUnit (wWire i) :=
      (padd hmJ (padd (padd (padd (pconst (microBCtrl M)) (pconst (microBSym M)))
        (pmul (padd (pmul (pconst (M.eK MV'.tm.k₀).val) (pfst.comp hS)) (padd (pfst.comp hn) psnd))
          (pconst (microBSym M)))) (pconst i.val))).of_eq fun ⟨x, r⟩ ↦ by
        dsimp only [wWire, Function.comp_apply]
        rw [TableauParams.cellVar_def]
        simp only [P, verifierTableauParams_M, Nat.zero_mul, Nat.zero_add, Nat.add_assoc]
    let encWirePair (i : Fin (microBSym M)) (p : α × ℕ) : List Bool :=
      let vT := encodeOptFinBits M.C (some (inR true)) i
      let vF := encodeOptFinBits M.C (some (inR false)) i
      (encodeUnaryNat p.2 ++ encodeUnaryNat (cond false 1 0) ++
        encodeUnaryNat (wWire i p) ++ encodeUnaryNat (cond vT 1 0) ++
        encodeUnaryNat (wWire i p) ++ encodeUnaryNat (cond vT 1 0)) ++
      (encodeUnaryNat p.2 ++ encodeUnaryNat (cond true 1 0) ++
        encodeUnaryNat (wWire i p) ++ encodeUnaryNat (cond vF 1 0) ++
        encodeUnaryNat (wWire i p) ++ encodeUnaryNat (cond vF 1 0))
    have hWirePair (i : Fin (microBSym M)) :
        ComputableInPolyTime encXJ (id : List Bool → List Bool) (encWirePair i) :=
      papp (pencClause psnd (pconst false) (hwWire i) (pconst _) (hwWire i) (pconst _))
        (pencClause psnd (pconst true) (hwWire i) (pconst _) (hwWire i) (pconst _))
    have hWire : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
        (prefixWireClauses (P x) (2 * q₁.eval (ea x).length) (hm_le x)).flatMap fun c ↦
          encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
          encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
          encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0) := by
      refine (hm.build_flatMap_bool (pfinFlatMap encWirePair hWirePair)).of_eq fun x ↦ ?_
      have hfin : (List.finRange (2 * q₁.eval (ea x).length)).map Fin.val =
          List.range (2 * q₁.eval (ea x).length) :=
        List.ext_getElem (by simp) fun j hj _ ↦ by simp
      conv_lhs => rw [← hfin, List.flatMap_map]
      conv_rhs => rw [prefixWireClauses, List.flatMap_assoc]
      refine List.flatMap_congr fun r _ ↦ ?_
      rw [List.flatMap_assoc]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp only [encWirePair, wWire, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        P, verifierTableauParams_M, verifierTableauParams_inSyms,
        List.length_map, verifierTableauParams_inR]
      rfl
    refine (papp (hm.comp computableInPolyTime_encodeUnaryNat)
      (papp ((padd hm hNP).comp computableInPolyTime_encodeUnaryNat)
        (papp hShift hWire))).of_encode_eq fun x ↦ ?_
    rw [encodeSigma2ThreeSAT_def, encodeThreeSAT_def]
    dsimp only [f, Function.comp_apply]
    simp only [List.flatMap_append, List.append_assoc]
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hfP, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ (P x).Q →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV'.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res := (microStep M.prog)^[(P x).T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV'.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V' (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le : (encodeProdList ea id (x, w)).length ≤ (ea x).length + (P x).Q := by
      simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map]; omega
    have hout_t : TM2OutputsInTime MV'.tm
        ((encodeProdList ea id (x, w)).map MV'.inputAlphabet.invFun)
        (some ((encodeBool (V' (x, w))).map MV'.outputAlphabet.invFun))
        (MV'.time.eval ((ea x).length + (P x).Q)) :=
      (MV'.outputsFun (x, w)).mono (MV'.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV'.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    have hsim : res.1 = none ∧ (res.2.2 (M.eK MV'.tm.k₁)).head?.bind (M.ev MV'.tm.k₁) =
        ((encodeBool (V' (x, w))).map MV'.outputAlphabet.invFun).head? := by
      dsimp only [res, initCfg, P, verifierTableauParams_T, verifierTableauParams_Q]
      rw [← hmap]
      exact M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V' (x, w))).map MV'.outputAlphabet.invFun).head? =
        some (MV'.outputAlphabet.invFun (V' (x, w))) := by simp [encodeBool]
    rw [hout_head] at hsim
    rcases hhead : (res.2.2 (M.eK MV'.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV'.tm.k₁ sym = some (MV'.outputAlphabet.invFun (V' (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]; rw [hs]; simp [Equiv.apply_symm_apply]
  have hX_equiv : ∀ (x : α) (X : Fin (2 * q₁.eval (ea x).length) → Bool),
      let pref := (List.finRange (2 * q₁.eval (ea x).length)).map X
      (∃ Y : Fin (P x).tableauInstance.numVars → Bool,
        ∀ c ∈ (f x).clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.val)) ↔
      ∃ suf : List Bool, suf.length ≤ q₂.eval (ea x).length ∧
        V ((x, extractMaskPrefix (q₁.eval (ea x).length) pref), suf) = false := by
    intro x X pref
    have hpref_len : pref.length = 2 * q₁.eval (ea x).length := by simp [pref]
    have hpref_Q : pref.length ≤ (P x).Q := by rw [hpref_len]; exact hm_le x
    have hcl_iff : ∀ Y : Fin (P x).tableauInstance.numVars → Bool,
        (∀ c ∈ (f x).clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.val)) ↔
        (∀ c ∈ (P x).tableauInstance.clauses, c.Satisfies Y) ∧
          ∀ (r : Fin pref.length) (i : Fin (microBSym (P x).M)),
            Y ⟨((P x).wiresCell 0 (Nat.zero_le _) (M.eK MV'.tm.k₀)
                  ((P x).inSyms.length + r.val) (by have := (P x).hS; omega) i).val,
                lt_of_lt_of_le ((P x).wiresCell 0 (Nat.zero_le _) (M.eK MV'.tm.k₀)
                  ((P x).inSyms.length + r.val) (by have := (P x).hS; omega) i).isLt
                  (by rw [(P x).tableauInstance_def]; exact Nat.le_add_right _ _)⟩ =
              encodeOptFinBits (P x).M.C (some ((P x).inR (pref.get r))) i := by
      intro Y
      dsimp only [f]
      simp only [List.mem_append, or_imp, forall_and]
      refine and_congr ?_ ?_
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          shiftClause_satisfies_iff]
      · rw [prefixWireClauses_satisfies_iff]
        constructor
        · intro h r i
          have hr' : r.val < 2 * q₁.eval (ea x).length := by rw [← hpref_len]; exact r.isLt
          rw [show pref.get r = X ⟨r.val, hr'⟩ by simp [pref, List.get_eq_getElem]]
          exact h ⟨r.val, hr'⟩ i
        · intro h r i
          have hr' : r.val < pref.length := by rw [hpref_len]; exact r.isLt
          rw [show X r = pref.get ⟨r.val, hr'⟩ by simp [pref, List.get_eq_getElem]]
          exact h ⟨r.val, hr'⟩ i
    calc (∃ Y, ∀ c ∈ (f x).clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.val))
        ↔ ∃ Y, (∀ c ∈ (P x).tableauInstance.clauses, c.Satisfies Y) ∧ _ :=
          exists_congr hcl_iff
      _ ↔ ∃ suf : List Bool, pref.length + suf.length ≤ (P x).Q ∧ _ :=
          (P x).tableauInstance_satisfies_with_prefix_iff pref hpref_Q
      _ ↔ ∃ suf : List Bool, suf.length ≤ q₂.eval (ea x).length ∧
          V ((x, extractMaskPrefix (q₁.eval (ea x).length) pref), suf) = false := by
        constructor
        · rintro ⟨suf, hsuf, hpc, sym, hhd, hacc⟩
          obtain ⟨_, sym', hhd', hacc'⟩ := hrun x (pref ++ suf) (by simpa using hsuf)
          have hVt := hacc'.mp ((Option.some.inj (hhd.symm.trans hhd')) ▸ hacc)
          have hlen2 : suf.length ≤ q₂.eval (ea x).length := by
            simp only [P, verifierTableauParams_Q, qTot, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, hpref_len] at hsuf; omega
          refine ⟨suf, hlen2, ?_⟩
          dsimp only [V'] at hVt
          rw [ite_eq_right (by simp [hpref_len]), Bool.not_eq_true', List.drop_left' hpref_len,
            extractMaskPrefix_append_left (q₁.eval (ea x).length) pref suf hpref_len] at hVt
          exact hVt
        · rintro ⟨suf, hsuf, hVf⟩
          have hlenQ : pref.length + suf.length ≤ (P x).Q := by
            simp only [P, verifierTableauParams_Q, qTot, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, hpref_len]; omega
          obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x (pref ++ suf) (by simpa using hlenQ)
          refine ⟨suf, hlenQ, hpc, sym, hhd, hacc.mpr ?_⟩
          dsimp only [V']
          rw [ite_eq_right (by simp [hpref_len]), Bool.not_eq_true', List.drop_left' hpref_len,
            extractMaskPrefix_append_left (q₁.eval (ea x).length) pref suf hpref_len]
          exact hVf
  intro x
  rw [hVL x, mem_sigma2ThreeSATLanguage_iff, Sigma2ThreeSATInstance.holds_iff]
  constructor
  · rintro ⟨u, hu, hV⟩
    let pref := encodeMaskPrefix (q₁.eval (ea x).length) u
    have hpref_len : pref.length = 2 * q₁.eval (ea x).length := length_encodeMaskPrefix _ u
    let X : Fin (2 * q₁.eval (ea x).length) → Bool := fun r ↦ pref[r.val]'(by omega)
    have hmapX : (List.finRange (2 * q₁.eval (ea x).length)).map X = pref :=
      List.ext_getElem (by simp [hpref_len]) fun j hj _ ↦ by simp [X]
    refine ⟨X, fun hY ↦ ?_⟩
    obtain ⟨suf, hsuf, hVf⟩ := (hX_equiv x X).mp hY
    change V ((x, extractMaskPrefix (q₁.eval (ea x).length)
      ((List.finRange (2 * q₁.eval (ea x).length)).map X)), suf) = false at hVf
    rw [hmapX, extractMaskPrefix_encodeMaskPrefix _ u hu] at hVf
    exact Bool.noConfusion ((hV suf hsuf).symm.trans hVf)
  · rintro ⟨X, hX⟩
    let pref := (List.finRange (2 * q₁.eval (ea x).length)).map X
    refine ⟨extractMaskPrefix (q₁.eval (ea x).length) pref,
      length_extractMaskPrefix_le _ _, fun v hv ↦ ?_⟩
    by_contra hVf
    exact hX ((hX_equiv x X).mpr ⟨v, hv, Bool.eq_false_iff.mpr hVf⟩)

/-- **Cook–Levin Theorem for $\Sigma_2^{\mathrm{P}}$**: `sigma2ThreeSATLanguage` is unconditionally
$\Sigma_2^{\mathrm{P}}$-hard under `encodeSigma2ThreeSAT`. -/
theorem isSigma2PHard_sigma2ThreeSATLanguage :
    IsSigma2PHard encodeSigma2ThreeSAT sigma2ThreeSATLanguage :=
  isSigma2PHard_iff.mpr fun _ hL' ↦ polyTimeManyOneReducible_of_inSigma2P_sigma2ThreeSAT hL'

/-- **Cook–Levin Theorem for $\Sigma_2^{\mathrm{P}}$**: `sigma2ThreeSATLanguage` is unconditionally
$\Sigma_2^{\mathrm{P}}$-complete under `encodeSigma2ThreeSAT`. -/
theorem isSigma2PComplete_sigma2ThreeSATLanguage :
    IsSigma2PComplete encodeSigma2ThreeSAT sigma2ThreeSATLanguage :=
  isSigma2PComplete_iff.mpr
    ⟨sigma2ThreeSATLanguage_inSigma2P, isSigma2PHard_sigma2ThreeSATLanguage⟩

/-- General $\Sigma_2^{\mathrm{P}}$-hardness transfer from `sigma2ThreeSATLanguage` to any
finite-alphabet encoding `eb : β → List βΓ`. -/
theorem IsSigma2PHard.of_sigma2ThreeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeSigma2ThreeSAT eb sigma2ThreeSATLanguage L) :
    IsSigma2PHard eb L :=
  isSigma2PHard_iff.mpr fun _ hL' ↦
    (polyTimeManyOneReducible_of_inSigma2P_sigma2ThreeSAT hL').trans hred

/-! ### Section 2: Polynomial-Time Reduction to Distinct-Variable $\Sigma_2$-3-SAT -/

/-- Clause-splitting gadget replacing a single clause `c` at index `j < m` by 7 distinct-variable
clauses using 4 fresh `Y`-variables `z₁, z₂, z₃, w` at `nX + nY + 4 * j + {0, 1, 2, 3}`. -/
def distinctClauseGadget (nX nY m : ℕ) (j : Fin m) (c : ThreeSATClause (nX + nY)) :
    List (ThreeSATClause (nX + (nY + 4 * m + 3))) :=
  let lift (l : ThreeSATLiteral (nX + nY)) : ThreeSATLiteral (nX + (nY + 4 * m + 3)) :=
    (⟨l.1.val, by omega⟩, l.2)
  let z₁ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val, by omega⟩
  let z₂ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 1, by omega⟩
  let z₃ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 2, by omega⟩
  let w : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 3, by omega⟩
  [((z₁, true), (z₂, true), (z₃, true)),
   (lift c.1, (z₁, false), (w, true)), (lift c.1, (z₁, false), (w, false)),
   (lift c.2.1, (z₂, false), (w, true)), (lift c.2.1, (z₂, false), (w, false)),
   (lift c.2.2, (z₃, false), (w, true)), (lift c.2.2, (z₃, false), (w, false))]

/-- Definitional unfolding of `Computability.distinctClauseGadget`. -/
lemma distinctClauseGadget_def (nX nY m : ℕ) (j : Fin m) (c : ThreeSATClause (nX + nY)) :
    distinctClauseGadget nX nY m j c =
      let lift (l : ThreeSATLiteral (nX + nY)) : ThreeSATLiteral (nX + (nY + 4 * m + 3)) :=
        (⟨l.1.val, by omega⟩, l.2)
      let z₁ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val, by omega⟩
      let z₂ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 1, by omega⟩
      let z₃ : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 2, by omega⟩
      let w : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * j.val + 3, by omega⟩
      [((z₁, true), (z₂, true), (z₃, true)),
       (lift c.1, (z₁, false), (w, true)), (lift c.1, (z₁, false), (w, false)),
       (lift c.2.1, (z₂, false), (w, true)), (lift c.2.1, (z₂, false), (w, false)),
       (lift c.2.2, (z₃, false), (w, true)), (lift c.2.2, (z₃, false), (w, false))] := rfl

/-- Seven satisfiable distinct-variable padding clauses on 3 fresh `Y`-variables `p, q, r` at
`nX + nY + 4 * m + {0, 1, 2}` (all satisfied by `p = q = r = true`), ensuring `6 < clauses.length`
even when `Φ.clauses = []`. -/
def distinctPadClauses (nX nY m : ℕ) : List (ThreeSATClause (nX + (nY + 4 * m + 3))) :=
  let p : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m, by omega⟩
  let q : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m + 1, by omega⟩
  let r : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m + 2, by omega⟩
  [((p, true), (q, true), (r, true)), ((p, false), (q, true), (r, true)),
   ((p, true), (q, false), (r, true)), ((p, true), (q, true), (r, false)),
   ((p, false), (q, false), (r, true)), ((p, false), (q, true), (r, false)),
   ((p, true), (q, false), (r, false))]

/-- Definitional unfolding of `Computability.distinctPadClauses`. -/
lemma distinctPadClauses_def (nX nY m : ℕ) :
    distinctPadClauses nX nY m =
      let p : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m, by omega⟩
      let q : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m + 1, by omega⟩
      let r : Fin (nX + (nY + 4 * m + 3)) := ⟨nX + nY + 4 * m + 2, by omega⟩
      [((p, true), (q, true), (r, true)), ((p, false), (q, true), (r, true)),
       ((p, true), (q, false), (r, true)), ((p, true), (q, true), (r, false)),
       ((p, false), (q, false), (r, true)), ((p, false), (q, true), (r, false)),
       ((p, true), (q, false), (r, false))] := rfl

/-- Polynomial-time many-one reduction from `sigma2ThreeSATLanguage` to
`sigma2DistinctThreeSATLanguage`. -/
def toSigma2DistinctThreeSAT (Φ : Sigma2ThreeSATInstance) : Sigma2ThreeSATInstance :=
  ⟨Φ.numX, Φ.numY + 4 * Φ.clauses.length + 3,
    ((List.finRange Φ.clauses.length).flatMap fun j ↦
        distinctClauseGadget Φ.numX Φ.numY Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
      distinctPadClauses Φ.numX Φ.numY Φ.clauses.length⟩

/-- Definitional unfolding of `Computability.toSigma2DistinctThreeSAT`. -/
lemma toSigma2DistinctThreeSAT_def (Φ : Sigma2ThreeSATInstance) :
    toSigma2DistinctThreeSAT Φ =
      ⟨Φ.numX, Φ.numY + 4 * Φ.clauses.length + 3,
        ((List.finRange Φ.clauses.length).flatMap fun j ↦
            distinctClauseGadget Φ.numX Φ.numY Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
          distinctPadClauses Φ.numX Φ.numY Φ.clauses.length⟩ := rfl

@[simp] lemma length_distinctPadClauses (nX nY m : ℕ) :
    (distinctPadClauses nX nY m).length = 7 := rfl

@[simp] lemma toSigma2DistinctThreeSAT_numX (Φ : Sigma2ThreeSATInstance) :
    (toSigma2DistinctThreeSAT Φ).numX = Φ.numX := rfl

@[simp] lemma toSigma2DistinctThreeSAT_numY (Φ : Sigma2ThreeSATInstance) :
    (toSigma2DistinctThreeSAT Φ).numY = Φ.numY + 4 * Φ.clauses.length + 3 := rfl

/-- Every clause of `toSigma2DistinctThreeSAT Φ` has three pairwise distinct variable indices. -/
theorem toSigma2DistinctThreeSAT_isDistinctVar (Φ : Sigma2ThreeSATInstance) :
    (toSigma2DistinctThreeSAT Φ).IsDistinctVar := by
  suffices ∀ c ∈ ((List.finRange Φ.clauses.length).flatMap fun j ↦
      distinctClauseGadget Φ.numX Φ.numY Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
      distinctPadClauses Φ.numX Φ.numY Φ.clauses.length, c.IsDistinctVar from
    fun c hc ↦ this c hc
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨j, _, hc'⟩
    rw [distinctClauseGadget_def] at hc'; dsimp only at hc'
    have h1 := (Φ.clauses[j.val]'j.isLt).1.1.isLt
    have h2 := (Φ.clauses[j.val]'j.isLt).2.1.1.isLt
    have h3 := (Φ.clauses[j.val]'j.isLt).2.2.1.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨Fin.ext_iff.not.mpr (by dsimp only; omega),
        Fin.ext_iff.not.mpr (by dsimp only; omega), Fin.ext_iff.not.mpr (by dsimp only; omega)⟩
  · rw [distinctPadClauses_def] at h2; dsimp only at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨Fin.ext_iff.not.mpr (by dsimp only; omega),
        Fin.ext_iff.not.mpr (by dsimp only; omega), Fin.ext_iff.not.mpr (by dsimp only; omega)⟩

/-- `toSigma2DistinctThreeSAT Φ` always contains strictly more than `6` clauses. -/
theorem six_lt_clauses_toSigma2DistinctThreeSAT (Φ : Sigma2ThreeSATInstance) :
    6 < (toSigma2DistinctThreeSAT Φ).clauses.length := by
  rw [toSigma2DistinctThreeSAT_def, List.length_append, distinctPadClauses_def]
  dsimp only; simp only [List.length_cons, List.length_nil]; omega

private lemma distinctClauseGadget_sound {X : ℕ → Bool} {z w : Bool} {l : Literal}
    (h1 : X l.1 = l.2 ∨ z = false ∨ w = true) (h2 : X l.1 = l.2 ∨ z = false ∨ w = false)
    (hz : z = true) : X l.1 = l.2 := by
  rcases h1 with hl | hzf | hwt
  · exact hl
  · exact absurd (hz.symm.trans hzf) Bool.noConfusion
  · rcases h2 with hl | hzf | hwf
    · exact hl
    · exact absurd (hz.symm.trans hzf) Bool.noConfusion
    · exact absurd (hwt.symm.trans hwf) Bool.noConfusion

/-- Semantic equivalence: `toSigma2DistinctThreeSAT Φ ∈ sigma2DistinctThreeSATLanguage` if and
only if `Φ ∈ sigma2ThreeSATLanguage`. -/
theorem toSigma2DistinctThreeSAT_mem_iff (Φ : Sigma2ThreeSATInstance) :
    toSigma2DistinctThreeSAT Φ ∈ sigma2DistinctThreeSATLanguage ↔ Φ ∈ sigma2ThreeSATLanguage := by
  have hY_iff : ∀ X : Fin Φ.numX → Bool,
      (∃ Y : Fin Φ.numY → Bool, ∀ c ∈ Φ.clauses, c.Satisfies (fun k ↦ qbfAssign X Y k.val)) ↔
      (∃ Y' : Fin (Φ.numY + 4 * Φ.clauses.length + 3) → Bool,
        ∀ c ∈ (toSigma2DistinctThreeSAT Φ).clauses, c.Satisfies
            (fun k ↦ qbfAssign X Y' k.val)) := by
    intro X
    constructor
    · rintro ⟨Y, hY⟩
      let Y' : Fin (Φ.numY + 4 * Φ.clauses.length + 3) → Bool := fun k ↦
        if hk : k.val < Φ.numY then Y ⟨k.val, hk⟩
        else if hj : k.val < Φ.numY + 4 * Φ.clauses.length then
          let r := (k.val - Φ.numY) / 4; let t := (k.val - Φ.numY) % 4
          if hr : r < Φ.clauses.length then
            let c := Φ.clauses[r]'hr
            if t = 0 then decide (qbfAssign X Y c.1.1.val = c.1.2)
            else if t = 1 then decide (qbfAssign X Y c.2.1.1.val = c.2.1.2)
            else if t = 2 then decide (qbfAssign X Y c.2.2.1.val = c.2.2.2) else false
          else false
        else true
      have hAgree : ∀ k : Fin (Φ.numX + Φ.numY),
          qbfAssign X Y' k.val = qbfAssign X Y k.val := fun k ↦ by
        by_cases hk : k.val < Φ.numX
        · simp [qbfAssign_def, hk]
        · simp [qbfAssign_def, hk, show k.val - Φ.numX < Φ.numY by omega,
            show k.val - Φ.numX < Φ.numY + 4 * Φ.clauses.length + 3 by omega, Y']
      suffices hAll : ∀ c ∈ ((List.finRange Φ.clauses.length).flatMap fun j ↦
          distinctClauseGadget Φ.numX Φ.numY Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
          distinctPadClauses Φ.numX Φ.numY Φ.clauses.length,
          c.Satisfies (fun k ↦ qbfAssign X Y' k.val) from ⟨Y', fun c hc ↦ hAll c hc⟩
      intro c hc
      rcases List.mem_append.mp hc with h1 | hc'
      · rcases List.mem_flatMap.mp h1 with ⟨j, _, hc'⟩
        have hz (t : ℕ) (ht : t < 3) :
            qbfAssign X Y' (Φ.numX + Φ.numY + 4 * j.val + t) =
              if t = 0 then decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).1.1.val =
                (Φ.clauses[j.val]'j.isLt).1.2)
              else if t = 1 then decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).2.1.1.val =
                (Φ.clauses[j.val]'j.isLt).2.1.2)
              else decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).2.2.1.val =
                (Φ.clauses[j.val]'j.isLt).2.2.2) := by
          rw [show Φ.numX + Φ.numY + 4 * j.val + t = Φ.numX + (Φ.numY + 4 * j.val + t) by omega,
            qbfAssign_right X Y' ⟨Φ.numY + 4 * j.val + t, by omega⟩]
          dsimp only [Y']; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          simp only [show (Φ.numY + 4 * j.val + t - Φ.numY) / 4 = j.val by omega,
            show (Φ.numY + 4 * j.val + t - Φ.numY) % 4 = t by omega, j.isLt, ↓reduceDIte]
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rfl
        have hcj := ThreeSATClause.satisfies_iff.mp (hY _ (List.getElem_mem j.isLt))
        have hz0 : qbfAssign X Y' (Φ.numX + Φ.numY + 4 * j.val) =
            decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).1.1.val =
                (Φ.clauses[j.val]'j.isLt).1.2) := by
          simpa using hz 0 (by omega)
        have hz1 : qbfAssign X Y' (Φ.numX + Φ.numY + 4 * j.val + 1) =
            decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).2.1.1.val =
                (Φ.clauses[j.val]'j.isLt).2.1.2) := by
          simpa using hz 1 (by omega)
        have hz2 : qbfAssign X Y' (Φ.numX + Φ.numY + 4 * j.val + 2) =
            decide (qbfAssign X Y (Φ.clauses[j.val]'j.isLt).2.2.1.val =
                (Φ.clauses[j.val]'j.isLt).2.2.2) := by
          simpa using hz 2 (by omega)
        have hsat_pair : ∀ (lit : ThreeSATLiteral (Φ.numX + Φ.numY)) (z : Bool),
            (qbfAssign X Y lit.1.val = lit.2 ↔ z = true) →
            qbfAssign X Y' lit.1.val = lit.2 ∨ z = false := fun lit z hiff ↦ by
          rw [hAgree lit.1]
          by_cases hl : qbfAssign X Y lit.1.val = lit.2
          · exact Or.inl hl
          · exact Or.inr (Bool.eq_false_iff.mpr fun hzt ↦ hl (hiff.mpr hzt))
        rw [distinctClauseGadget_def] at hc'; dsimp only at hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [ThreeSATClause.satisfies_iff, hz0, hz1, hz2, decide_eq_true_eq]
          exact hcj
        all_goals
          refine ThreeSATClause.satisfies_iff.mpr ((hsat_pair _ _ ?_).imp_right Or.inl)
          first | (rw [hz0]; simp) | (rw [hz1]; simp) | (rw [hz2]; simp)
      · have hpad (t : ℕ) (ht : t < 3) :
            qbfAssign X Y' (Φ.numX + Φ.numY + 4 * Φ.clauses.length + t) = true := by
          rw [show Φ.numX + Φ.numY + 4 * Φ.clauses.length + t =
              Φ.numX + (Φ.numY + 4 * Φ.clauses.length + t) by omega,
            qbfAssign_right X Y' ⟨Φ.numY + 4 * Φ.clauses.length + t, by omega⟩]
          simp [Y', show ¬ (Φ.numY + 4 * Φ.clauses.length + t < Φ.numY) by omega,
            show ¬ (Φ.numY + 4 * Φ.clauses.length + t < Φ.numY + 4 * Φ.clauses.length) by omega]
        have hpad0 : qbfAssign X Y' (Φ.numX + Φ.numY + 4 * Φ.clauses.length) = true := by
          simpa using hpad 0 (by omega)
        rw [distinctPadClauses_def] at hc'; dsimp only at hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ThreeSATClause.satisfies_iff, hpad0, hpad 1 (by omega), hpad 2 (by omega)]
    · rintro ⟨Y', hY'⟩
      let Y : Fin Φ.numY → Bool := fun k ↦ Y' ⟨k.val, by omega⟩
      have hAgree : ∀ k : Fin (Φ.numX + Φ.numY),
          qbfAssign X Y k.val = qbfAssign X Y' k.val := fun k ↦ by
        by_cases hk : k.val < Φ.numX
        · simp [qbfAssign_def, hk]
        · simp [qbfAssign_def, hk, show k.val - Φ.numX < Φ.numY by omega,
            show k.val - Φ.numX < Φ.numY + 4 * Φ.clauses.length + 3 by omega, Y]
      refine ⟨Y, fun c hc ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hg : ∀ d ∈ distinctClauseGadget Φ.numX Φ.numY Φ.clauses.length ⟨j, hj⟩
          (Φ.clauses[j]'hj), d.Satisfies (fun k ↦ qbfAssign X Y' k.val) := fun d hd ↦
        hY' d (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hd⟩))
      rw [distinctClauseGadget_def] at hg; dsimp only at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ThreeSATClause.satisfies_iff] at hg
      rcases hg with ⟨hc0, h1t, h1f, h2t, h2f, h3t, h3f⟩
      rw [ThreeSATClause.satisfies_iff, hAgree (Φ.clauses[j]'hj).1.1,
        hAgree (Φ.clauses[j]'hj).2.1.1, hAgree (Φ.clauses[j]'hj).2.2.1]
      rcases hc0 with hz | hz | hz
      · exact Or.inl (distinctClauseGadget_sound
          (l := ((Φ.clauses[j]'hj).1.1.val, (Φ.clauses[j]'hj).1.2)) h1t h1f hz)
      · exact Or.inr (Or.inl (distinctClauseGadget_sound
          (l := ((Φ.clauses[j]'hj).2.1.1.val, (Φ.clauses[j]'hj).2.1.2)) h2t h2f hz))
      · exact Or.inr (Or.inr (distinctClauseGadget_sound
          (l := ((Φ.clauses[j]'hj).2.2.1.val, (Φ.clauses[j]'hj).2.2.2)) h3t h3f hz))
  rw [mem_sigma2DistinctThreeSATLanguage_iff, mem_sigma2ThreeSATLanguage_iff]
  refine ⟨fun ⟨⟨X, hX⟩, _⟩ ↦ ⟨X, fun hY ↦ hX ((hY_iff X).mp hY)⟩, fun ⟨X, hX⟩ ↦
    ⟨⟨X, fun hY' ↦ hX ((hY_iff X).mpr hY')⟩,
      toSigma2DistinctThreeSAT_isDistinctVar Φ, six_lt_clauses_toSigma2DistinctThreeSAT Φ⟩⟩

/-- `toSigma2DistinctThreeSAT` is computable in polynomial time under `encodeSigma2ThreeSAT`. -/
theorem computableInPolyTime_toSigma2DistinctThreeSAT :
    ComputableInPolyTime encodeSigma2ThreeSAT encodeSigma2ThreeSAT toSigma2DistinctThreeSAT := by
  have hX := computableInPolyTime_numX_sigma2; have hV := computableInPolyTime_numVars_sigma2
  have hM := computableInPolyTime_numClauses_sigma2
  have hV' := padd hV (padd (pmul (pconst 4) hM) (pconst 3))
  let encXJ := encodeProdList encodeSigma2ThreeSAT unaryUnit
  have hz1 : ComputableInPolyTime encXJ unaryUnit
      (fun q : Sigma2ThreeSATInstance × ℕ ↦ q.1.numX + q.1.numY + 4 * q.2) :=
    padd (pfst.comp hV) (pmul (pconst 4) psnd)
  have hz2 := padd hz1 (pconst 1); have hz3 := padd hz1 (pconst 2); have hw := padd hz1 (pconst 3)
  let mkPair {gv : ThreeSATInstance → ℕ → ℕ} {gp : ThreeSATInstance → ℕ → Bool}
      {z : Sigma2ThreeSATInstance × ℕ → ℕ}
      (hgv : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
        (fun p ↦ gv p.1 p.2))
      (hgp : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
        (fun p ↦ gp p.1 p.2))
      (hz : ComputableInPolyTime encXJ unaryUnit z) :=
    papp (pencClause (poly_sigma2_clauseVar gv hgv) (poly_sigma2_clausePol gp hgp)
        hz (pconst false) hw (pconst true))
      (pencClause (poly_sigma2_clauseVar gv hgv) (poly_sigma2_clausePol gp hgp)
        hz (pconst false) hw (pconst false))
  have hc0 := pencClause hz1 (pconst true) hz2 (pconst true) hz3 (pconst true)
  have hGadgets := hM.build_flatMap_bool (papp (papp (papp hc0
    (mkPair computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol hz1))
    (mkPair computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol hz2))
    (mkPair computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol hz3))
  have hp := padd hV (pmul (pconst 4) hM)
  have hq := padd hp (pconst 1); have hr := padd hp (pconst 2)
  let mkP a b c := pencClause hp (pconst a) hq (pconst b) hr (pconst c)
  have hPad := papp (papp (papp (papp (papp (papp (mkP true true true) (mkP false true true))
    (mkP true false true)) (mkP true true false)) (mkP false false true))
    (mkP false true false)) (mkP true false false)
  refine (papp (hX.comp computableInPolyTime_encodeUnaryNat)
    (papp (hV'.comp computableInPolyTime_encodeUnaryNat)
      (papp hGadgets hPad))).of_encode_eq fun Φ ↦ ?_
  rw [encodeSigma2ThreeSAT_def, encodeThreeSAT_def, toSigma2DistinctThreeSAT_def]
  dsimp only [Function.comp_apply]
  rw [List.flatMap_append, List.append_assoc]
  congr 1; congr 1
  · congr 1; omega
  · congr 1
    · have hfin : (List.finRange Φ.clauses.length).map Fin.val = List.range Φ.clauses.length :=
        List.ext_getElem (by simp) fun j hj _ ↦ by simp
      conv_rhs => rw [← hfin, List.flatMap_map]
      conv_lhs => rw [List.flatMap_assoc]
      refine List.flatMap_congr fun j _ ↦ ?_
      have hj' : j.val < (sigma2ToThreeSAT Φ).clauses.length := j.isLt
      rw [distinctClauseGadget_def]
      simp only [clauseLit1Var_of_lt hj', clauseLit1Pol_of_lt hj', clauseLit2Var_of_lt hj',
        clauseLit2Pol_of_lt hj', clauseLit3Var_of_lt hj', clauseLit3Pol_of_lt hj',
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      rfl
    · rw [distinctPadClauses_def]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Polynomial-time many-one reduction from `sigma2ThreeSATLanguage` to
`sigma2DistinctThreeSATLanguage`. -/
theorem polyTimeManyOneReducible_sigma2ThreeSAT_distinct :
    PolyTimeManyOneReducible encodeSigma2ThreeSAT encodeSigma2ThreeSAT
      sigma2ThreeSATLanguage sigma2DistinctThreeSATLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨toSigma2DistinctThreeSAT, computableInPolyTime_toSigma2DistinctThreeSAT,
      fun Φ ↦ (toSigma2DistinctThreeSAT_mem_iff Φ).symm⟩

/-- `sigma2DistinctThreeSATLanguage` is unconditionally $\Sigma_2^{\mathrm{P}}$-hard under
`encodeSigma2ThreeSAT`. -/
theorem isSigma2PHard_sigma2DistinctThreeSATLanguage :
    IsSigma2PHard encodeSigma2ThreeSAT sigma2DistinctThreeSATLanguage :=
  isSigma2PHard_sigma2ThreeSATLanguage.of_manyOneReducible
    polyTimeManyOneReducible_sigma2ThreeSAT_distinct

/-- `sigma2DistinctThreeSATLanguage` is unconditionally $\Sigma_2^{\mathrm{P}}$-complete under
`encodeSigma2ThreeSAT`. -/
theorem isSigma2PComplete_sigma2DistinctThreeSATLanguage :
    IsSigma2PComplete encodeSigma2ThreeSAT sigma2DistinctThreeSATLanguage :=
  isSigma2PComplete_iff.mpr
    ⟨sigma2DistinctThreeSATLanguage_inSigma2P, isSigma2PHard_sigma2DistinctThreeSATLanguage⟩

/-- General $\Sigma_2^{\mathrm{P}}$-hardness transfer from `sigma2DistinctThreeSATLanguage` to any
finite-alphabet encoding `eb : β → List βΓ`. -/
theorem IsSigma2PHard.of_sigma2DistinctThreeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeSigma2ThreeSAT eb
      sigma2DistinctThreeSATLanguage L) :
    IsSigma2PHard eb L :=
  IsSigma2PHard.of_sigma2ThreeSAT_reducible
    (polyTimeManyOneReducible_sigma2ThreeSAT_distinct.trans hred)

end Computability
