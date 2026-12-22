module

public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Universal $\mathrm{P} = \mathrm{NP}$ Collapse and Equivalent Characterizations

Defines the universal complexity-class collapse proposition
`PaperLib.Computability.Complexity.PEqNP` across all carriers, finite alphabets, and encodings,
and establishes its standard equivalent characterizations via canonical 3-SAT, binary-string
languages under `id`, arbitrary `InNP` languages receiving a polynomial-time reduction from 3-SAT,
and arbitrary binary $\mathrm{NP}$-complete languages. All results hold under standard Lean axioms.

## Main declarations

- `PaperLib.Computability.Complexity.PEqNP`,
  `PaperLib.Computability.Complexity.pEqNP_def`,
  `PaperLib.Computability.Complexity.pEqNP_iff`:
  universal $\mathrm{P} = \mathrm{NP}$ collapse predicate and unfolding lemmas.
- `PaperLib.Computability.Complexity.pEqNP_iff_inP_threeSATLanguage`:
  equivalence between `PEqNP` and `InP encodeThreeSAT threeSATLanguage`.
- `PaperLib.Computability.Complexity.pEqNP_iff_setOf_inP_eq_setOf_inNP`:
  equivalence between `PEqNP` and $\mathrm{P}_{\mathrm{id}} = \mathrm{NP}_{\mathrm{id}}$ on
  `List Bool`.
- `PaperLib.Computability.Complexity.pEqNP_iff_inP_of_inNP_of_threeSAT_reducible`,
  `PaperLib.Computability.Complexity.pEqNP_iff_exists_inNP_threeSAT_reducible_inP`,
  `PaperLib.Computability.Complexity.pEqNP_iff_inP_of_isNPComplete_bool`:
  characterizations via 3-SAT reductions and binary $\mathrm{NP}$-complete languages.
- `PaperLib.Computability.Complexity.pEqNP_tfae`:
  four-way `List.TFAE` equivalence combining the characterizations above.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
- R. M. Karp, "Reducibility Among Combinatorial Problems," in *Complexity of Computer Computations*
  (1972); reprinted in *50 Years of Integer Programming 1958–2008*, Springer, 2009,
  DOI `10.1007/978-3-540-68279-0_8`.
-/

public section

namespace PaperLib.Computability.Complexity
open _root_.Computability

/-! ### Local Polynomial-Time Combinator Helpers -/

section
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

end

/-! ### Universal Class Collapse `PEqNP` and Equivalences -/

/-- Universal complexity-class collapse $\mathrm{P} = \mathrm{NP}$: for every carrier `α`, finite
alphabet `αΓ`, encoding `ea : α → List αΓ`, and decision language `L : Set α`, membership
`InNP ea L` implies `InP ea L`. -/
@[expose] def PEqNP : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L

/-- Definitional unfolding of `PaperLib.Computability.Complexity.PEqNP`. -/
lemma pEqNP_def :
    PEqNP = ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L := by
  rfl

/-- Equivalence characterization of `PaperLib.Computability.Complexity.PEqNP`. -/
@[grind =]
lemma pEqNP_iff :
    PEqNP ↔ ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L := by
  rfl

/-- `PEqNP` holds if and only if canonical 3-SAT (`threeSATLanguage`) belongs to
`InP encodeThreeSAT`. -/
theorem pEqNP_iff_inP_threeSATLanguage :
    PEqNP ↔ InP encodeThreeSAT threeSATLanguage := by
  exact ⟨fun h ↦ h encodeThreeSAT threeSATLanguage threeSATLanguage_inNP,
    fun h3sat _ _ _ _ _ hNP ↦
      InP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hNP) h3sat⟩

private lemma falseBefore_length_eq_filterMap (s : List Bool) :
    falseBefore s s.length = (s.filterMap fun b ↦ if b then none else some ()).length := by
  induction s with
  | nil => simp [falseBefore_def]
  | cons b s ih =>
    rw [falseBefore_def, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have hsub :
        (((List.range s.length).map Nat.succ).filter
            fun q ↦ !((b :: s).getD q false)).length =
          falseBefore s s.length := by
      rw [List.filter_map, List.length_map, falseBefore_def]
      congr 1
    rw [List.filterMap_cons]
    cases b
    · simp only [List.getD_cons_zero, Bool.not_false, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) (hsub.trans ih)
    · simp only [List.getD_cons_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hsub.trans ih

private lemma filterMap_false_flatMap_encodeUnaryNat_len (ts : List ℕ) :
    ((ts.flatMap encodeUnaryNat).filterMap fun b ↦ if b then none else some ()).length =
      ts.length := by
  induction ts with
  | nil => simp
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep]
    simp [ih]

private lemma nthUnaryToken_le_length (s : List Bool) (r : ℕ) :
    nthUnaryToken s r ≤ s.length := by
  rw [nthUnaryToken_def]
  exact (List.length_filter_le _ _).trans (by simp)

private def localClauseRow {n : ℕ} (c : ThreeSATClause n) : List ℕ :=
  [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0]

private def localThreeSATTokens (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap localClauseRow

private lemma encodeThreeSAT_eq_flatMap_local (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (localThreeSATTokens Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, localThreeSATTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  exact List.flatMap_congr fun _ _ ↦ by simp [localClauseRow, List.append_assoc]

private lemma flatMap_six_getD_local {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']
      rfl

private lemma nthUnaryToken_encodeThreeSAT_zero (Φ : ThreeSATInstance) :
    nthUnaryToken (encodeThreeSAT Φ) 0 = Φ.numVars := by
  rw [encodeThreeSAT_eq_flatMap_local, nthUnaryToken_flatMap_encodeUnaryNat]
  rfl

private lemma falseBefore_encodeThreeSAT (Φ : ThreeSATInstance) :
    falseBefore (encodeThreeSAT Φ) (encodeThreeSAT Φ).length = 1 + 6 * Φ.clauses.length := by
  rw [falseBefore_length_eq_filterMap, encodeThreeSAT_eq_flatMap_local,
    filterMap_false_flatMap_encodeUnaryNat_len]
  simp [localThreeSATTokens, localClauseRow, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

private lemma nthUnaryToken_encodeThreeSAT_clause (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) (r : ℕ) (hr : r < 6) :
    nthUnaryToken (encodeThreeSAT Φ) (6 * j + (r + 1)) =
      (localClauseRow (Φ.clauses[j]'hj)).getD r 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, encodeThreeSAT_eq_flatMap_local,
    nthUnaryToken_flatMap_encodeUnaryNat, localThreeSATTokens, List.getD_cons_succ,
    flatMap_six_getD_local _ (fun _ ↦ rfl) Φ.clauses j r hr, List.getElem?_eq_getElem hj]
  rfl

private def decodeVar (s : List Bool) (hn : nthUnaryToken s 0 ≠ 0) (k : ℕ) :
    Fin (nthUnaryToken s 0) :=
  if hk : k < nthUnaryToken s 0 then ⟨k, hk⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩

private lemma decodeVar_val (s : List Bool) (hn : nthUnaryToken s 0 ≠ 0) (k : ℕ) :
    (decodeVar s hn k).val =
      if decide (k < nthUnaryToken s 0) then k else 0 := by
  dsimp only [decodeVar]
  split_ifs <;> simp_all
  omega

private def decodeBoolListToThreeSATNonzero (s : List Bool) (hn : nthUnaryToken s 0 ≠ 0) :
    ThreeSATInstance :=
  let m := (falseBefore s s.length - 1) / 6
  let mkLit (off j : ℕ) : ThreeSATLiteral (nthUnaryToken s 0) :=
    (decodeVar s hn (nthUnaryToken s (6 * j + off)),
     decide (nthUnaryToken s (6 * j + off + 1) = 1))
  ⟨nthUnaryToken s 0, (List.range m).map fun j ↦ (mkLit 1 j, mkLit 3 j, mkLit 5 j)⟩

private def decodeBoolListToThreeSAT (s : List Bool) : ThreeSATInstance :=
  if hn : nthUnaryToken s 0 = 0 then ⟨0, []⟩
  else decodeBoolListToThreeSATNonzero s hn

private lemma decide_cond_one_zero_local (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

private lemma decodeBoolListToThreeSAT_of_zero {s : List Bool} (hn : nthUnaryToken s 0 = 0) :
    decodeBoolListToThreeSAT s = ⟨0, []⟩ := by
  simp [decodeBoolListToThreeSAT, hn]

private lemma decodeBoolListToThreeSAT_of_ne_zero {s : List Bool} (hn : nthUnaryToken s 0 ≠ 0) :
    decodeBoolListToThreeSAT s = decodeBoolListToThreeSATNonzero s hn := by
  simp [decodeBoolListToThreeSAT, hn]

private lemma threeSATInstance_ext_of_map {n₁ n₂ : ℕ}
    {cs₁ : List (ThreeSATClause n₁)} {cs₂ : List (ThreeSATClause n₂)}
    (hn : n₁ = n₂)
    (hmap :
      cs₁.map (fun c ↦ ((c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2))) =
      cs₂.map (fun c ↦ ((c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)))) :
    (⟨n₁, cs₁⟩ : ThreeSATInstance) = ⟨n₂, cs₂⟩ := by
  subst hn
  congr 1
  refine List.map_injective_iff.mpr (fun a b h ↦ ?_) hmap
  rcases a with ⟨⟨⟨a1, _⟩, p1⟩, ⟨⟨a2, _⟩, p2⟩, ⟨⟨a3, _⟩, p3⟩⟩
  rcases b with ⟨⟨⟨b1, _⟩, q1⟩, ⟨⟨b2, _⟩, q2⟩, ⟨⟨b3, _⟩, q3⟩⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rfl

private lemma decodeBoolListToThreeSAT_encodeThreeSAT (Φ : ThreeSATInstance) :
    decodeBoolListToThreeSAT (encodeThreeSAT Φ) = Φ := by
  rcases Φ with ⟨n, cs⟩
  by_cases hn : n = 0
  · subst hn
    have hcs : cs = [] := match cs with | [] => rfl | c :: _ => Fin.elim0 c.1.1
    subst hcs
    exact decodeBoolListToThreeSAT_of_zero (nthUnaryToken_encodeThreeSAT_zero ⟨0, []⟩)
  · have htok0 : nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) 0 = n :=
      nthUnaryToken_encodeThreeSAT_zero ⟨n, cs⟩
    have hne : nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) 0 ≠ 0 := by simpa [htok0] using hn
    rw [decodeBoolListToThreeSAT_of_ne_zero hne]
    have hm : (falseBefore (encodeThreeSAT ⟨n, cs⟩) (encodeThreeSAT ⟨n, cs⟩).length - 1) / 6 =
        cs.length := by
      rw [falseBefore_encodeThreeSAT]
      dsimp only
      omega
    refine threeSATInstance_ext_of_map htok0 ?_
    dsimp only [decodeBoolListToThreeSATNonzero]
    rw [hm, List.map_map]
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, Function.comp_def]
    have hc0 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 0 (by omega)
    have hc1 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 1 (by omega)
    have hc2 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 2 (by omega)
    have hc3 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 3 (by omega)
    have hc4 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 4 (by omega)
    have hc5 := nthUnaryToken_encodeThreeSAT_clause ⟨n, cs⟩ hj1 5 (by omega)
    dsimp only [localClauseRow] at hc0 hc1 hc2 hc3 hc4 hc5
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 1) = (cs[j]'hj1).1.1.val at hc0
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 2) = cond (cs[j]'hj1).1.2 1 0 at hc1
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 3) = (cs[j]'hj1).2.1.1.val at hc2
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 4) =
      cond (cs[j]'hj1).2.1.2 1 0 at hc3
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 5) = (cs[j]'hj1).2.2.1.val at hc4
    change nthUnaryToken (encodeThreeSAT ⟨n, cs⟩) (6 * j + 6) =
      cond (cs[j]'hj1).2.2.2 1 0 at hc5
    rw [show 6 * j + 1 + 1 = 6 * j + 2 by omega,
      show 6 * j + 3 + 1 = 6 * j + 4 by omega,
      show 6 * j + 5 + 1 = 6 * j + 6 by omega]
    simp only [decodeVar_val, htok0, hc0, hc1, hc2, hc3, hc4, hc5, Fin.is_lt, decide_true,
      ↓reduceIte, decide_cond_one_zero_local]

private lemma inNP_decodeBoolListToThreeSAT :
    InNP (id : List Bool → List Bool)
      {s : List Bool | (decodeBoolListToThreeSAT s).IsSatisfiable} := by
  let idB := (id : List Bool → List Bool)
  let enc := encodeProdList idB idB
  let encJ := encodeProdList enc unaryUnit
  have hs0 : ComputableInPolyTime enc idB (fun p : List Bool × List Bool ↦ p.1) := pfst
  have hsJ : ComputableInPolyTime encJ idB (fun q : (List Bool × List Bool) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hwJ : ComputableInPolyTime encJ idB (fun q : (List Bool × List Bool) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦
      nthUnaryToken p.1 0) :=
    (hs0.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken
  have hm0 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦
      (falseBefore p.1 p.1.length - 1) / 6) :=
    pdiv (psub ((hs0.prodMk (hs0.comp (computableInPolyTime_length idB))).comp
      computableInPolyTime_falseBefore) (pconst 1)) (pconst 6)
  have hnJ : ComputableInPolyTime encJ unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦ nthUnaryToken q.1.1 0) := pfst.comp hn0
  have htok (off : ℕ) : ComputableInPolyTime encJ unaryUnit
      (fun q : (List Bool × List Bool) × ℕ ↦ nthUnaryToken q.1.1 (6 * q.2 + off)) :=
    (hsJ.prodMk (padd (pmul (pconst 6) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken
  have hlit (off : ℕ) : ComputableInPolyTime encJ encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        q.1.2.getD (if decide (nthUnaryToken q.1.1 (6 * q.2 + off) < nthUnaryToken q.1.1 0)
            then nthUnaryToken q.1.1 (6 * q.2 + off) else 0) false ==
          decide (nthUnaryToken q.1.1 (6 * q.2 + off + 1) = 1)) :=
    (pgetD hwJ (ComputableInPolyTime.ite (plt (htok off) hnJ) (htok off) (pconst 0))).beq_bool
      (peq ((htok (off + 1)).of_eq fun q ↦ by simp only [Nat.add_assoc]) (pconst 1))
  let V : List Bool × List Bool → Bool := fun p ↦
    decide (nthUnaryToken p.1 0 = 0) ||
      (List.range ((falseBefore p.1 p.1.length - 1) / 6)).all fun j ↦
        (p.2.getD (if decide (nthUnaryToken p.1 (6 * j + 1) < nthUnaryToken p.1 0)
            then nthUnaryToken p.1 (6 * j + 1) else 0) false ==
          decide (nthUnaryToken p.1 (6 * j + 1 + 1) = 1)) ||
        (p.2.getD (if decide (nthUnaryToken p.1 (6 * j + 3) < nthUnaryToken p.1 0)
            then nthUnaryToken p.1 (6 * j + 3) else 0) false ==
          decide (nthUnaryToken p.1 (6 * j + 3 + 1) = 1)) ||
        (p.2.getD (if decide (nthUnaryToken p.1 (6 * j + 5) < nthUnaryToken p.1 0)
            then nthUnaryToken p.1 (6 * j + 5) else 0) false ==
          decide (nthUnaryToken p.1 (6 * j + 5 + 1) = 1))
  have hV : ComputableInPolyTime enc encodeBool V :=
    (peq hn0 (pconst 0)).or (hm0.forall_lt (((hlit 1).or (hlit 3)).or (hlit 5)))
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun s ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, ThreeSATInstance.isSatisfiable_iff, Polynomial.eval_X, id_eq]
  by_cases hn : nthUnaryToken s 0 = 0
  · rw [decodeBoolListToThreeSAT_of_zero hn]
    simp only [V, hn, decide_true, Bool.true_or]
    exact ⟨fun _ ↦ ⟨[], Nat.zero_le _, trivial⟩,
      fun _ ↦ ⟨Fin.elim0, fun _ hc ↦ nomatch hc⟩⟩
  · rw [decodeBoolListToThreeSAT_of_ne_zero hn]
    have hV_eq : ∀ w : List Bool,
        V (s, w) = true ↔
          ∀ j < (falseBefore s s.length - 1) / 6,
            (w.getD (if decide (nthUnaryToken s (6 * j + 1) < nthUnaryToken s 0)
                then nthUnaryToken s (6 * j + 1) else 0) false ==
              decide (nthUnaryToken s (6 * j + 1 + 1) = 1)) = true ∨
            (w.getD (if decide (nthUnaryToken s (6 * j + 3) < nthUnaryToken s 0)
                then nthUnaryToken s (6 * j + 3) else 0) false ==
              decide (nthUnaryToken s (6 * j + 3 + 1) = 1)) = true ∨
            (w.getD (if decide (nthUnaryToken s (6 * j + 5) < nthUnaryToken s 0)
                then nthUnaryToken s (6 * j + 5) else 0) false ==
              decide (nthUnaryToken s (6 * j + 5 + 1) = 1)) = true := fun w ↦ by
      simp only [V, hn, decide_false, Bool.false_or, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, or_assoc]
    dsimp only [decodeBoolListToThreeSATNonzero]
    constructor
    · rintro ⟨τ, hτ⟩
      let n := nthUnaryToken s 0
      let w : List Bool := (List.finRange n).map τ
      have hw_len : w.length ≤ s.length := by
        dsimp only [w, n]
        rw [List.length_map, List.length_finRange]
        exact nthUnaryToken_le_length s 0
      refine ⟨w, hw_len, (hV_eq w).mpr fun j hj ↦ ?_⟩
      have hsat :=
        hτ _ (List.mem_map_of_mem (f := fun j ↦
          ((decodeVar s hn (nthUnaryToken s (6 * j + 1)),
            decide (nthUnaryToken s (6 * j + 1 + 1) = 1)),
           (decodeVar s hn (nthUnaryToken s (6 * j + 3)),
            decide (nthUnaryToken s (6 * j + 3 + 1) = 1)),
           (decodeVar s hn (nthUnaryToken s (6 * j + 5)),
            decide (nthUnaryToken s (6 * j + 5 + 1) = 1)))) (List.mem_range.mpr hj))
      rw [ThreeSATClause.satisfies_iff] at hsat
      have hget (v : Fin n) : w.getD v.val false = τ v := by
        dsimp only [w]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp
      have hget_var (k : ℕ) :
          w.getD (if decide (nthUnaryToken s k < n) then nthUnaryToken s k else 0) false =
            τ (decodeVar s hn (nthUnaryToken s k)) := by
        rw [← decodeVar_val s hn (nthUnaryToken s k), hget]
      simp only [beq_iff_eq]
      rw [hget_var, hget_var, hget_var]
      exact hsat
    · rintro ⟨w, _, hw⟩
      have hclauses := (hV_eq w).mp hw
      refine ⟨fun v ↦ w.getD v.val false, fun c hc ↦ ?_⟩
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hcj := hclauses j hj
      rw [ThreeSATClause.satisfies_iff]
      simp only [beq_iff_eq, decodeVar_val] at hcj ⊢
      exact hcj

/-- `PEqNP` holds if and only if $\mathrm{P}_{\mathrm{id}} = \mathrm{NP}_{\mathrm{id}}$ on
binary-string languages (`List Bool`). -/
theorem pEqNP_iff_setOf_inP_eq_setOf_inNP :
    PEqNP ↔
      {L : Set (List Bool) | InP (id : List Bool → List Bool) L} =
        {L : Set (List Bool) | InNP (id : List Bool → List Bool) L} := by
  refine ⟨fun h ↦ Set.ext fun L ↦ ⟨fun hP ↦ hP.inNP, fun hNP ↦ h id L hNP⟩, fun hEq ↦ ?_⟩
  rw [pEqNP_iff_inP_threeSATLanguage]
  let LBool : Set (List Bool) := {s : List Bool | (decodeBoolListToThreeSAT s).IsSatisfiable}
  have hNP : LBool ∈ {L : Set (List Bool) | InNP (id : List Bool → List Bool) L} :=
    inNP_decodeBoolListToThreeSAT
  rw [← hEq] at hNP
  have hRed : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool)
      threeSATLanguage LBool := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨encodeThreeSAT, (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl,
       fun Φ ↦ ?_⟩
    change Φ ∈ threeSATLanguage ↔ (decodeBoolListToThreeSAT (encodeThreeSAT Φ)).IsSatisfiable
    rw [decodeBoolListToThreeSAT_encodeThreeSAT, mem_threeSATLanguage_iff]
  exact InP.of_manyOneReducible hRed hNP

/-- For any language `L : Set X` in `InNP e` over a finite alphabet `Γ` to which 3-SAT reduces in
polynomial time (`PolyTimeManyOneReducible encodeThreeSAT e threeSATLanguage L`), `PEqNP` holds if
and only if `InP e L`. -/
theorem pEqNP_iff_inP_of_inNP_of_threeSAT_reducible {X Γ : Type} [Finite Γ] {e : X → List Γ}
    {L : Set X} (hNP : InNP e L)
    (hRed : PolyTimeManyOneReducible encodeThreeSAT e threeSATLanguage L) :
    PEqNP ↔ InP e L := by
  exact ⟨fun h ↦ h e L hNP,
    fun hP ↦ pEqNP_iff_inP_threeSATLanguage.mpr (InP.of_manyOneReducible hRed hP)⟩

/-- `PEqNP` holds if and only if there exists some finitely encoded language `L` in `InNP e` that
receives a polynomial-time reduction from 3-SAT and lies in `InP e`. -/
theorem pEqNP_iff_exists_inNP_threeSAT_reducible_inP :
    PEqNP ↔
      ∃ (X Γ : Type) (_ : Finite Γ) (e : X → List Γ) (L : Set X),
        InNP e L ∧ PolyTimeManyOneReducible encodeThreeSAT e threeSATLanguage L ∧ InP e L := by
  refine ⟨fun h ↦ ⟨ThreeSATInstance, Bool, inferInstance, encodeThreeSAT, threeSATLanguage,
      threeSATLanguage_inNP, PolyTimeManyOneReducible.refl encodeThreeSAT threeSATLanguage,
      h encodeThreeSAT threeSATLanguage threeSATLanguage_inNP⟩, ?_⟩
  rintro ⟨_, _, _, _, _, hNP, hRed, hP⟩
  exact (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible hNP hRed).mpr hP

/-- For any $\mathrm{NP}$-complete language `L : Set (List Bool)` under `id`, `PEqNP` holds if and
only if `InP id L`. -/
theorem pEqNP_iff_inP_of_isNPComplete_bool {L : Set (List Bool)}
    (hNPC : IsNPComplete (id : List Bool → List Bool) L) :
    PEqNP ↔ InP (id : List Bool → List Bool) L :=
  pEqNP_iff_setOf_inP_eq_setOf_inNP.trans hNPC.inP_iff_eq.symm

/-- Four-way `List.TFAE` equivalence between `PEqNP`, `InP encodeThreeSAT threeSATLanguage`,
$\mathrm{P}_{\mathrm{id}} = \mathrm{NP}_{\mathrm{id}}$ on `List Bool`, and existence of an
$\mathrm{NP}$-language receiving a reduction from 3-SAT that lies in $\mathrm{P}$. -/
theorem pEqNP_tfae :
    List.TFAE
      [PEqNP,
       InP encodeThreeSAT threeSATLanguage,
       {L : Set (List Bool) | InP (id : List Bool → List Bool) L} =
         {L : Set (List Bool) | InNP (id : List Bool → List Bool) L},
       ∃ (X Γ : Type) (_ : Finite Γ) (e : X → List Γ) (L : Set X),
         InNP e L ∧ PolyTimeManyOneReducible encodeThreeSAT e threeSATLanguage L ∧ InP e L] := by
  tfae_have 1 ↔ 2 := pEqNP_iff_inP_threeSATLanguage
  tfae_have 1 ↔ 3 := pEqNP_iff_setOf_inP_eq_setOf_inNP
  tfae_have 1 ↔ 4 := pEqNP_iff_exists_inNP_threeSAT_reducible_inP
  tfae_finish

end PaperLib.Computability.Complexity
