module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\mathrm{NP}$-Completeness of MNAE-3-SAT and 3-Uniform Hypergraph 2-Colorability

Establishes unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of monotone
not-all-equal 3-SAT (`Computability.mnae3SATLanguage` and
`Computability.mnae3SATMinDegTwoLanguage`) via the direct Karp reduction
`Computability.threeSATToMNAE3` from canonical 3-SAT (`Computability.threeSATLanguage`), and
develops the complexity theory of 3-uniform hypergraph 2-colorability
(`Computability.ThreeUniformHypergraph`, `Computability.threeUniformTwoColorableLanguage`):
injective unary-plus-cubic-incidence encoding (`Computability.encodeThreeUniformHypergraph`),
non-trivial independent-set bipartition characterization, concrete positive/negative witnesses
($K_4^{(3)}$ and the Fano plane $\mathrm{PG}(2, 2)$), polynomial-time Karp reduction from simple
minimum-degree-2 `MNAE-3-SAT`, $\mathrm{NP}$-membership, and unconditional
$\mathrm{NP}$-completeness under standard Lean axioms.

## Main declarations

- **3-SAT to `MNAE-3-SAT` reduction & completeness**: `Computability.threeSATToMNAE3`,
  `Computability.threeSATToMNAE3_def`, `Computability.numVars_threeSATToMNAE3`,
  `Computability.clauses_length_threeSATToMNAE3`, `Computability.encodeMNAE3_threeSATToMNAE3`,
  `Computability.threeSATToMNAE3_isFeasible_iff`,
  `Computability.computableInPolyTime_threeSATToMNAE3`,
  `Computability.polyTimeManyOneReducible_threeSAT_mnae3`,
  `Computability.isNPHard_mnae3SATLanguage`, `Computability.isNPComplete_mnae3SATLanguage`,
  `Computability.isNPHard_mnae3SATMinDegTwoLanguage`,
  `Computability.isNPComplete_mnae3SATMinDegTwoLanguage`.
- **3-uniform hypergraph 2-colorability**: `Computability.ThreeUniformHypergraph`,
  `Computability.encodeThreeUniformHypergraph`, `Computability.encodeThreeUniformHypergraph_def`,
  `Computability.length_encodeThreeUniformHypergraph`,
  `Computability.nthUnaryToken_encodeThreeUniformHypergraph_zero`,
  `Computability.encodeThreeUniformHypergraph_injective`,
  `Computability.threeUniformTwoColorableLanguage`,
  `Computability.threeUniformTwoColorableLanguage_def`,
  `Computability.mem_threeUniformTwoColorableLanguage_iff`,
  `Computability.mem_threeUniformTwoColorableLanguage_iff_bipartition`,
  `Computability.k4ThreeUniformHypergraph`,
  `Computability.k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage`,
  `Computability.fanoThreeUniformHypergraph`,
  `Computability.fanoThreeUniformHypergraph_not_mem_threeUniformTwoColorableLanguage`,
  `Computability.exists_mem_and_not_mem_threeUniformTwoColorableLanguage`.
- **Reduction, $\mathrm{NP}$ membership, & $\mathrm{NP}$-completeness**:
  `Computability.mnae3ToThreeUniformHypergraph`, `Computability.mnae3ToThreeUniformHypergraph_def`,
  `Computability.mnae3ToThreeUniformHypergraph_mem_iff`,
  `Computability.computableInPolyTime_mnae3ToThreeUniformHypergraph`,
  `Computability.polyTimeManyOneReducible_minDegTwo_threeUniformTwoColorable`,
  `Computability.threeUniformTwoColorableLanguage_inNP`,
  `Computability.threeUniformTwoColorableLanguage_isNPHard`,
  `Computability.threeUniformTwoColorableLanguage_isNPComplete`.

## References

* Mohammed Elaroussi, Lhouari Nourine, Simon Vilmin, *Half-space separation in monophonic
  convexity*, arXiv:2404.17564 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private def encTriple (a b c : ℕ) : List Bool :=
  encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c

private lemma pencTriple {a b c : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b)
    (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encTriple (a x) (b x) (c x)) :=
  papp (papp (ha.comp computableInPolyTime_encodeUnaryNat)
    (hb.comp computableInPolyTime_encodeUnaryNat))
    (hc.comp computableInPolyTime_encodeUnaryNat)

end LocalCombinators

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-! ### Section 1: 3-SAT to `MNAE-3-SAT` Karp Reduction and $\mathrm{NP}$-Completeness -/

/-- Karp reduction from canonical 3-SAT (`ThreeSATInstance`) to monotone not-all-equal 3-SAT
(`MNAE3SATInstance`). Uses `2 * Φ.numVars + 2 * Φ.clauses.length + 1` variables: literal pairs
`(2*v, 2*v+1)` enforced opposite via `(2*v, 2*v, 2*v+1)`, a false sentinel `z := 2 * Φ.numVars`,
and per-clause auxiliaries `(w_j, w'_j)` with `(lit c.1, lit c.2.1, w_j)`, `(w_j, w_j, w'_j)`, and
`(lit c.2.2, z, w'_j)`. -/
def threeSATToMNAE3 (Φ : ThreeSATInstance) : MNAE3SATInstance :=
  let N := 2 * Φ.numVars + 2 * Φ.clauses.length + 1
  let z : Fin N := ⟨2 * Φ.numVars, by omega⟩
  let lit : ThreeSATLiteral Φ.numVars → Fin N := fun l ↦
    ⟨2 * l.1.val + cond l.2 0 1, by have := l.1.isLt; cases l.2 <;> simp <;> omega⟩
  let varClauses : List (MNAE3Clause N) := (List.finRange Φ.numVars).map fun v ↦
    (⟨2 * v.val, by omega⟩, ⟨2 * v.val, by omega⟩, ⟨2 * v.val + 1, by omega⟩)
  let gadgetClauses : List (MNAE3Clause N) := (List.finRange Φ.clauses.length).flatMap fun j ↦
    let c := Φ.clauses[j.val]'j.isLt
    let w : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val, by omega⟩
    let w' : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val + 1, by omega⟩
    [(lit c.1, lit c.2.1, w), (w, w, w'), (lit c.2.2, z, w')]
  ⟨N, varClauses ++ gadgetClauses⟩

/-- Definitional unfolding of `Computability.threeSATToMNAE3`. -/
lemma threeSATToMNAE3_def (Φ : ThreeSATInstance) :
    threeSATToMNAE3 Φ =
      (let N := 2 * Φ.numVars + 2 * Φ.clauses.length + 1
       let z : Fin N := ⟨2 * Φ.numVars, by omega⟩
       let lit : ThreeSATLiteral Φ.numVars → Fin N := fun l ↦
         ⟨2 * l.1.val + cond l.2 0 1, by have := l.1.isLt; cases l.2 <;> simp <;> omega⟩
       let varClauses : List (MNAE3Clause N) := (List.finRange Φ.numVars).map fun v ↦
         (⟨2 * v.val, by omega⟩, ⟨2 * v.val, by omega⟩, ⟨2 * v.val + 1, by omega⟩)
       let gadgetClauses : List (MNAE3Clause N) :=
         (List.finRange Φ.clauses.length).flatMap fun j ↦
           let c := Φ.clauses[j.val]'j.isLt
           let w : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val, by omega⟩
           let w' : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val + 1, by omega⟩
           [(lit c.1, lit c.2.1, w), (w, w, w'), (lit c.2.2, z, w')]
       ⟨N, varClauses ++ gadgetClauses⟩) := rfl

/-- Exact variable count of `threeSATToMNAE3 Φ`. -/
@[simp, grind =]
lemma numVars_threeSATToMNAE3 (Φ : ThreeSATInstance) :
    (threeSATToMNAE3 Φ).numVars = 2 * Φ.numVars + 2 * Φ.clauses.length + 1 := rfl

/-- Exact clause count of `threeSATToMNAE3 Φ`. -/
@[simp, grind =]
lemma clauses_length_threeSATToMNAE3 (Φ : ThreeSATInstance) :
    (threeSATToMNAE3 Φ).clauses.length = Φ.numVars + 3 * Φ.clauses.length := by
  rw [threeSATToMNAE3_def]
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap,
    List.length_cons, List.length_nil, Nat.zero_add, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_comm]

/-- Exact bit-level formula for `encodeMNAE3 (threeSATToMNAE3 Φ)`. -/
theorem encodeMNAE3_threeSATToMNAE3 (Φ : ThreeSATInstance) :
    encodeMNAE3 (threeSATToMNAE3 Φ) =
      encodeUnaryNat (2 * Φ.numVars + 2 * Φ.clauses.length + 1) ++
        (List.range Φ.numVars).flatMap (fun v ↦
          encodeUnaryNat (2 * v) ++ encodeUnaryNat (2 * v) ++ encodeUnaryNat (2 * v + 1)) ++
        (List.range Φ.clauses.length).flatMap (fun j ↦
          let l1 := 2 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
          let l2 := 2 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
          let l3 := 2 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
          let z := 2 * Φ.numVars
          let w := 2 * Φ.numVars + 1 + 2 * j
          let w' := 2 * Φ.numVars + 1 + 2 * j + 1
          (encodeUnaryNat l1 ++ encodeUnaryNat l2 ++ encodeUnaryNat w) ++
          (encodeUnaryNat w ++ encodeUnaryNat w ++ encodeUnaryNat w') ++
          (encodeUnaryNat l3 ++ encodeUnaryNat z ++ encodeUnaryNat w')) := by
  rw [encodeMNAE3_def, threeSATToMNAE3_def]
  dsimp only
  rw [List.flatMap_append, ← List.append_assoc]
  congr 1
  · congr 1
    rw [List.flatMap_map]
    exact flatMap_finRange_eq_range Φ.numVars _ _ fun _ ↦ rfl
  · rw [List.flatMap_assoc]
    refine flatMap_finRange_eq_range Φ.clauses.length _ _ fun j ↦ ?_
    simp only [clauseLit1Var_of_lt j.isLt, clauseLit1Pol_of_lt j.isLt,
      clauseLit2Var_of_lt j.isLt, clauseLit2Pol_of_lt j.isLt,
      clauseLit3Var_of_lt j.isLt, clauseLit3Pol_of_lt j.isLt,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Exact equisatisfiability of `threeSATToMNAE3`: `(threeSATToMNAE3 Φ).IsFeasible` if and only
if `Φ.IsSatisfiable`. -/
theorem threeSATToMNAE3_isFeasible_iff (Φ : ThreeSATInstance) :
    (threeSATToMNAE3 Φ).IsFeasible ↔ Φ.IsSatisfiable := by
  rw [MNAE3SATInstance.isFeasible_iff, ThreeSATInstance.isSatisfiable_iff]
  set N := 2 * Φ.numVars + 2 * Φ.clauses.length + 1
  let z : Fin N := ⟨2 * Φ.numVars, by omega⟩
  let lit : ThreeSATLiteral Φ.numVars → Fin N := fun l ↦
    ⟨2 * l.1.val + cond l.2 0 1, by have := l.1.isLt; cases l.2 <;> simp <;> omega⟩
  let varClauses : List (MNAE3Clause N) := (List.finRange Φ.numVars).map fun v ↦
    (⟨2 * v.val, by omega⟩, ⟨2 * v.val, by omega⟩, ⟨2 * v.val + 1, by omega⟩)
  let gadgetClauses : List (MNAE3Clause N) := (List.finRange Φ.clauses.length).flatMap fun j ↦
    let c := Φ.clauses[j.val]'j.isLt
    let w : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val, by omega⟩
    let w' : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j.val + 1, by omega⟩
    [(lit c.1, lit c.2.1, w), (w, w, w'), (lit c.2.2, z, w')]
  constructor
  · rintro ⟨τ₀, hτ₀⟩
    have hτ₀' : ∀ d : MNAE3Clause N, d ∈ varClauses ++ gadgetClauses →
        MNAE3Clause.Satisfies d τ₀ := hτ₀
    let τ : Fin N → Bool := if τ₀ z then fun u ↦ !τ₀ u else τ₀
    have hz : τ z = false := by cases h : τ₀ z <;> simp [τ, h]
    have hτ : ∀ d : MNAE3Clause N, d ∈ varClauses ++ gadgetClauses →
        MNAE3Clause.Satisfies d τ := by
      intro d hd
      cases h : τ₀ z
      · simpa [τ, h] using hτ₀' d hd
      · simp only [τ, h, ↓reduceIte]
        exact (MNAE3Clause.satisfies_not_iff d τ₀).mpr (hτ₀' d hd)
    let σ : Fin Φ.numVars → Bool := fun v ↦ τ ⟨2 * v.val, by omega⟩
    have hneg : ∀ v : Fin Φ.numVars, τ ⟨2 * v.val + 1, by omega⟩ = !(σ v) := by
      intro v
      have hvc : (⟨2 * v.val, by omega⟩, ⟨2 * v.val, by omega⟩, ⟨2 * v.val + 1, by omega⟩) ∈
          varClauses := List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      have hsat := MNAE3Clause.satisfies_iff.mp (hτ _ (List.mem_append_left _ hvc))
      dsimp only [σ]
      cases h0 : τ ⟨2 * v.val, by omega⟩ <;> cases h1 : τ ⟨2 * v.val + 1, by omega⟩ <;>
        simp [h0, h1] at hsat ⊢
    have hlit : ∀ l : ThreeSATLiteral Φ.numVars, τ (lit l) = true ↔ σ l.1 = l.2 := by
      rintro ⟨v, pol⟩
      cases pol
      · simp only [lit, Bool.cond_false]
        rw [hneg v]
        cases σ v <;> simp
      · simp only [lit, Bool.cond_true, Nat.add_zero]
        rfl
    refine ⟨σ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    set c := Φ.clauses[j]'hj
    let w : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j, by omega⟩
    let w' : Fin N := ⟨2 * Φ.numVars + 1 + 2 * j + 1, by omega⟩
    have hgad : ∀ d ∈ ([(lit c.1, lit c.2.1, w), (w, w, w'), (lit c.2.2, z, w')] :
        List (MNAE3Clause N)), MNAE3Clause.Satisfies d τ := fun d hd ↦
      hτ d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hd⟩))
    have hc1 := MNAE3Clause.satisfies_iff.mp (hgad (lit c.1, lit c.2.1, w) (by simp))
    have hc2 := MNAE3Clause.satisfies_iff.mp (hgad (w, w, w') (by simp))
    have hc3 := MNAE3Clause.satisfies_iff.mp (hgad (lit c.2.2, z, w') (by simp))
    rw [ThreeSATClause.satisfies_iff, ← hlit c.1, ← hlit c.2.1, ← hlit c.2.2]
    cases h1 : τ (lit c.1) <;> cases h2 : τ (lit c.2.1) <;> cases h3 : τ (lit c.2.2) <;>
      cases hw : τ w <;> cases hw' : τ w' <;> simp [h1, h2, h3, hw, hw', hz] at hc1 hc2 hc3 ⊢
  · rintro ⟨σ, hσ⟩
    let τ : Fin N → Bool := fun k ↦
      if hk1 : k.val < 2 * Φ.numVars then
        if k.val % 2 = 0 then σ ⟨k.val / 2, by omega⟩ else !(σ ⟨k.val / 2, by omega⟩)
      else if hk2 : k.val = 2 * Φ.numVars then
        false
      else
        let j : Fin Φ.clauses.length := ⟨(k.val - (2 * Φ.numVars + 1)) / 2, by omega⟩
        let c := Φ.clauses[j.val]'j.isLt
        let b12 := decide (σ c.1.1 = c.1.2) || decide (σ c.2.1.1 = c.2.1.2)
        if (k.val - (2 * Φ.numVars + 1)) % 2 = 0 then !b12 else b12
    have hpos : ∀ v : Fin Φ.numVars, τ ⟨2 * v.val, by omega⟩ = σ v := by
      intro v
      have h1 : 2 * v.val < 2 * Φ.numVars := by omega
      have hmod : (2 * v.val) % 2 = 0 := by omega
      have hdiv : (2 * v.val) / 2 = v.val := by omega
      simp only [τ, h1, ↓reduceDIte, hmod, ↓reduceIte]
      exact congrArg σ (Fin.ext hdiv)
    have hneg : ∀ v : Fin Φ.numVars, τ ⟨2 * v.val + 1, by omega⟩ = !(σ v) := by
      intro v
      have h1 : 2 * v.val + 1 < 2 * Φ.numVars := by omega
      have hmod : (2 * v.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
      simp only [τ, h1, ↓reduceDIte, hmod, ↓reduceIte]
      exact congrArg Bool.not (congrArg σ (Fin.ext hdiv))
    have hlit : ∀ l : ThreeSATLiteral Φ.numVars, τ (lit l) = decide (σ l.1 = l.2) := by
      rintro ⟨v, pol⟩
      cases pol
      · simp only [lit, Bool.cond_false]
        rw [hneg v]
        cases σ v <;> simp
      · simp only [lit, Bool.cond_true, Nat.add_zero]
        rw [hpos v]
        cases σ v <;> simp
    have hz : τ z = false := by
      have h1 : ¬ (2 * Φ.numVars < 2 * Φ.numVars) := by omega
      simp only [τ, z, h1, ↓reduceDIte]
    have hw_val : ∀ j : Fin Φ.clauses.length,
        let c := Φ.clauses[j.val]'j.isLt
        τ ⟨2 * Φ.numVars + 1 + 2 * j.val, by omega⟩ =
          !(decide (σ c.1.1 = c.1.2) || decide (σ c.2.1.1 = c.2.1.2)) := by
      intro j
      have h1 : ¬ (2 * Φ.numVars + 1 + 2 * j.val < 2 * Φ.numVars) := by omega
      have h2 : ¬ (2 * Φ.numVars + 1 + 2 * j.val = 2 * Φ.numVars) := by omega
      have hdiv : (2 * Φ.numVars + 1 + 2 * j.val - (2 * Φ.numVars + 1)) / 2 = j.val := by omega
      have hmod : (2 * Φ.numVars + 1 + 2 * j.val - (2 * Φ.numVars + 1)) % 2 = 0 := by omega
      simp only [τ, h1, h2, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
    have hw'_val : ∀ j : Fin Φ.clauses.length,
        let c := Φ.clauses[j.val]'j.isLt
        τ ⟨2 * Φ.numVars + 1 + 2 * j.val + 1, by omega⟩ =
          (decide (σ c.1.1 = c.1.2) || decide (σ c.2.1.1 = c.2.1.2)) := by
      intro j
      have h1 : ¬ (2 * Φ.numVars + 1 + 2 * j.val + 1 < 2 * Φ.numVars) := by omega
      have h2 : ¬ (2 * Φ.numVars + 1 + 2 * j.val + 1 = 2 * Φ.numVars) := by omega
      have hdiv : (2 * Φ.numVars + 1 + 2 * j.val + 1 - (2 * Φ.numVars + 1)) / 2 = j.val := by omega
      have hmod : (2 * Φ.numVars + 1 + 2 * j.val + 1 - (2 * Φ.numVars + 1)) % 2 ≠ 0 := by omega
      simp only [τ, h1, h2, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
    have hgoal : ∀ d : MNAE3Clause N, d ∈ varClauses ++ gadgetClauses →
        MNAE3Clause.Satisfies d τ := by
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_map.mp hd with ⟨v, _, rfl⟩
        rw [MNAE3Clause.satisfies_iff, hpos v, hneg v]
        cases σ v <;> decide
      · rcases List.mem_flatMap.mp hd with ⟨j, _, hd⟩
        have hcsat := ThreeSATClause.satisfies_iff.mp
          (hσ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [MNAE3Clause.satisfies_iff, hlit, hlit, hw_val]
          cases decide ((σ (Φ.clauses[j.val]'j.isLt).1.1) = (Φ.clauses[j.val]'j.isLt).1.2) <;>
            cases decide ((σ (Φ.clauses[j.val]'j.isLt).2.1.1) =
                (Φ.clauses[j.val]'j.isLt).2.1.2) <;> decide
        · rw [MNAE3Clause.satisfies_iff, hw_val, hw'_val]
          cases (decide ((σ (Φ.clauses[j.val]'j.isLt).1.1) = (Φ.clauses[j.val]'j.isLt).1.2) ||
              decide ((σ (Φ.clauses[j.val]'j.isLt).2.1.1) =
                  (Φ.clauses[j.val]'j.isLt).2.1.2)) <;> decide
        · rw [MNAE3Clause.satisfies_iff, hlit, hz, hw'_val]
          rcases hcsat with h1 | h2 | h3
          · simp [h1]
          · simp [h2]
          · simp [h3]
    exact ⟨τ, hgoal⟩

/-- The 3-SAT to `MNAE-3-SAT` Karp reduction `threeSATToMNAE3` is computable in polynomial time
under `(encodeThreeSAT, encodeMNAE3)`. -/
theorem computableInPolyTime_threeSATToMNAE3 :
    ComputableInPolyTime encodeThreeSAT encodeMNAE3 threeSATToMNAE3 := by
  let encP := encodeProdList encodeThreeSAT unaryUnit
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hhdr := (padd (padd (pmul (pconst 2) hn) (pmul (pconst 2) hm)) (pconst 1)).comp
    computableInPolyTime_encodeUnaryNat
  have hvar2 := pmul (pconst (ea := encP) 2) psnd
  have hvars := hn.build_flatMap_bool (pencTriple hvar2 hvar2 (padd hvar2 (pconst 1)))
  have hnP : ComputableInPolyTime encP unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.1.numVars) :=
    pfst.comp hn
  have hlit1 := padd (pmul (pconst 2) computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit1Pol (pconst 0) (pconst 1))
  have hlit2 := padd (pmul (pconst 2) computableInPolyTime_clauseLit2Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit2Pol (pconst 0) (pconst 1))
  have hlit3 := padd (pmul (pconst 2) computableInPolyTime_clauseLit3Var)
    (ComputableInPolyTime.ite computableInPolyTime_clauseLit3Pol (pconst 0) (pconst 1))
  have hz := pmul (pconst (ea := encP) 2) hnP
  have hw := padd (padd hz (pconst 1)) (pmul (pconst 2) psnd)
  have hw' := padd hw (pconst 1)
  have hgad := papp (papp (pencTriple hlit1 hlit2 hw) (pencTriple hw hw hw'))
    (pencTriple hlit3 hz hw')
  have hclauses := hm.build_flatMap_bool hgad
  refine (papp (papp hhdr hvars) hclauses).of_encode_eq fun Φ ↦ ?_
  rw [encodeMNAE3_threeSATToMNAE3]
  dsimp only [Function.comp_apply, encTriple]
  congr 1
  congr 1
  funext j
  cases clauseLit1Pol Φ j <;> cases clauseLit2Pol Φ j <;> cases clauseLit3Pol Φ j <;> rfl

/-- `threeSATLanguage` is polynomial-time many-one reducible to `mnae3SATLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_mnae3 :
    PolyTimeManyOneReducible encodeThreeSAT encodeMNAE3 threeSATLanguage mnae3SATLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToMNAE3, computableInPolyTime_threeSATToMNAE3,
      fun Φ ↦ (threeSATToMNAE3_isFeasible_iff Φ).symm⟩

/-- `mnae3SATLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeMNAE3`. -/
theorem isNPHard_mnae3SATLanguage : IsNPHard encodeMNAE3 mnae3SATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_mnae3

/-- `mnae3SATLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeMNAE3`. -/
theorem isNPComplete_mnae3SATLanguage : IsNPComplete encodeMNAE3 mnae3SATLanguage :=
  IsNPComplete.of_threeSAT_reducible mnae3SATLanguage_inNP polyTimeManyOneReducible_threeSAT_mnae3

/-- `mnae3SATMinDegTwoLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeMNAE3`. -/
theorem isNPHard_mnae3SATMinDegTwoLanguage : IsNPHard encodeMNAE3 mnae3SATMinDegTwoLanguage :=
  isNPHard_mnae3SATMinDegTwo_of_isNPHard isNPHard_mnae3SATLanguage

/-- `mnae3SATMinDegTwoLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeMNAE3`. -/
theorem isNPComplete_mnae3SATMinDegTwoLanguage :
    IsNPComplete encodeMNAE3 mnae3SATMinDegTwoLanguage :=
  isNPComplete_iff.mpr ⟨mnae3SATMinDegTwoLanguage_inNP, isNPHard_mnae3SATMinDegTwoLanguage⟩

/-! ### Section 2: 3-Uniform Hypergraph 2-Colorability Carrier, Encoding, and Witnesses -/

/-- Canonical finite 3-uniform hypergraph carrier on `Fin n`. -/
abbrev ThreeUniformHypergraph : Type := Σ n : ℕ, TauCeti.UniformHypergraph 3 (Fin n)

/-- Canonical prefix-free bit-string encoding of `H : ThreeUniformHypergraph`: `H.1` in unary
(`1^n 0`) followed by the `n^3` incidence bits for ordered triples `a < b < c` in `H.2.edges`. -/
def encodeThreeUniformHypergraph (H : ThreeUniformHypergraph) : List Bool :=
  encodeUnaryNat H.1 ++
    (List.finRange H.1).flatMap fun a ↦
      (List.finRange H.1).flatMap fun b ↦
        (List.finRange H.1).map fun c ↦
          decide (a.val < b.val ∧ b.val < c.val ∧ ({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges)

/-- Definitional unfolding of `Computability.encodeThreeUniformHypergraph`. -/
lemma encodeThreeUniformHypergraph_def (H : ThreeUniformHypergraph) :
    encodeThreeUniformHypergraph H =
      encodeUnaryNat H.1 ++
        (List.finRange H.1).flatMap fun a ↦
          (List.finRange H.1).flatMap fun b ↦
            (List.finRange H.1).map fun c ↦
              decide (a.val < b.val ∧ b.val < c.val ∧ ({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges) :=
  rfl

/-- Exact bit-length of `encodeThreeUniformHypergraph H`: `H.1 + 1 + H.1 ^ 3`. -/
@[simp, grind =]
lemma length_encodeThreeUniformHypergraph (H : ThreeUniformHypergraph) :
    (encodeThreeUniformHypergraph H).length = H.1 + 1 + H.1 ^ 3 := by
  simp only [encodeThreeUniformHypergraph, List.length_append, length_encodeUnaryNat,
    List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- The leading unary token of `encodeThreeUniformHypergraph H` recovers `H.1`. -/
@[simp, grind =]
theorem nthUnaryToken_encodeThreeUniformHypergraph_zero (H : ThreeUniformHypergraph) :
    nthUnaryToken (encodeThreeUniformHypergraph H) 0 = H.1 :=
  nthUnaryToken_encodeUnaryNat_append H.1 _ 0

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

private lemma getD_encodeThreeUniformHypergraph (H : ThreeUniformHypergraph)
    (a b c : Fin H.1) :
    (encodeThreeUniformHypergraph H).getD
        (H.1 + 1 + (a.val * (H.1 * H.1) + (b.val * H.1 + c.val))) false =
      decide (a.val < b.val ∧ b.val < c.val ∧ ({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges) := by
  let row : Fin H.1 → Fin H.1 → List Bool := fun a' b' ↦
    (List.finRange H.1).map fun c' ↦
      decide (a'.val < b'.val ∧ b'.val < c'.val ∧ ({a', b', c'} : Finset (Fin H.1)) ∈ H.2.edges)
  have hrow : ∀ a' b', (row a' b').length = H.1 := fun _ _ ↦ by simp [row]
  let mat : Fin H.1 → List Bool := fun a' ↦ (List.finRange H.1).flatMap (row a')
  have hmat : ∀ a', (mat a').length = H.1 * H.1 := fun a' ↦ by
    simp only [mat, List.length_flatMap, List.map_congr_left (fun b' _ ↦ hrow a' b'),
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  rw [encodeThreeUniformHypergraph_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [show H.1 + 1 + (a.val * (H.1 * H.1) + (b.val * H.1 + c.val)) - (encodeUnaryNat H.1).length =
      a.val * (H.1 * H.1) + (b.val * H.1 + c.val) by rw [length_encodeUnaryNat]; omega]
  have hbc : b.val * H.1 + c.val < H.1 * H.1 := by nlinarith [b.isLt, c.isLt]
  change (((List.finRange H.1).flatMap mat)[a.val * (H.1 * H.1) + (b.val * H.1 + c.val)]?).getD
      false = _
  rw [getElem?_flatMap_const hmat _ a.val (b.val * H.1 + c.val) hbc,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange, Option.bind_some]
  rw [show (Fin.cast (by simp) ⟨a.val, (by simp : a.val <
      (List.finRange H.1).length)⟩ : Fin H.1) = a
    from Fin.ext rfl]
  rw [getElem?_flatMap_const (hrow a) _ b.val c.val c.isLt,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange, Option.bind_some]
  rw [show (Fin.cast (by simp) ⟨b.val, (by simp : b.val <
      (List.finRange H.1).length)⟩ : Fin H.1) = b
    from Fin.ext rfl]
  simp [row]

private lemma exists_triple_lt_of_card_three {n : ℕ} {e : Finset (Fin n)} (h : e.card = 3) :
    ∃ a b c : Fin n, a.val < b.val ∧ b.val < c.val ∧ e = {a, b, c} := by
  rcases Finset.card_eq_three.mp h with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hxyn : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  have hxzn : x.val ≠ z.val := Fin.val_ne_of_ne hxz
  have hyzn : y.val ≠ z.val := Fin.val_ne_of_ne hyz
  rcases lt_or_gt_of_ne hxyn with h1 | h1 <;>
    rcases lt_or_gt_of_ne hyzn with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxzn with h3 | h3
  · exact ⟨x, y, z, h1, h2, rfl⟩
  · exact (by omega : False).elim
  · exact ⟨x, z, y, h3, h2, by ext w; simp [or_comm]⟩
  · exact ⟨z, x, y, h3, h1, by ext w; simp [or_left_comm, or_comm]⟩
  · exact ⟨y, x, z, h1, h3, by ext w; simp [or_left_comm]⟩
  · exact ⟨y, z, x, h2, h3, by ext w; simp [or_left_comm, or_comm]⟩
  · exact (by omega : False).elim
  · exact ⟨z, y, x, h2, h1, by ext w; simp [or_left_comm, or_comm]⟩

/-- The canonical encoding `encodeThreeUniformHypergraph` is injective on
`ThreeUniformHypergraph`. -/
theorem encodeThreeUniformHypergraph_injective :
    Function.Injective encodeThreeUniformHypergraph := by
  rintro ⟨n₁, H₁⟩ ⟨n₂, H₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeThreeUniformHypergraph_zero] using
      congrArg (fun L ↦ nthUnaryToken L 0) heq
  subst hn
  refine Sigma.ext rfl (heq_of_eq (TauCeti.UniformHypergraph.ext ?_))
  ext e
  have hmem : ∀ {A B : TauCeti.UniformHypergraph 3 (Fin n₁)},
      encodeThreeUniformHypergraph ⟨n₁, A⟩ = encodeThreeUniformHypergraph ⟨n₁, B⟩ →
      e ∈ A.edges → e ∈ B.edges := by
    intro A B hAB heA
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_triple_lt_of_card_three (A.edge_card e heA)
    have hget := congrArg
      (fun L : List Bool ↦ L.getD (n₁ + 1 + (a.val * (n₁ * n₁) + (b.val * n₁ + c.val))) false) hAB
    rw [getD_encodeThreeUniformHypergraph ⟨n₁, A⟩ a b c,
      getD_encodeThreeUniformHypergraph ⟨n₁, B⟩ a b c] at hget
    have ht : decide (a.val < b.val ∧ b.val < c.val ∧
        ({a, b, c} : Finset (Fin n₁)) ∈ A.edges) = true :=
      decide_eq_true ⟨hab, hbc, heA⟩
    rw [ht] at hget
    exact (decide_eq_true_eq.mp hget.symm).2.2
  exact ⟨hmem heq, hmem heq.symm⟩

/-- The canonical 3-uniform hypergraph 2-colorability decision language: finite 3-uniform
hypergraphs with at least one edge that admit a proper `Bool`-coloring
(`Hypergraph.IsProperColoring`) of their underlying `Hypergraph`. -/
def threeUniformTwoColorableLanguage : Set ThreeUniformHypergraph :=
  {H | H.2.edges.Nonempty ∧ ∃ c : Fin H.1 → Bool, H.2.toHypergraph.IsProperColoring c}

/-- Definitional unfolding of `Computability.threeUniformTwoColorableLanguage`. -/
lemma threeUniformTwoColorableLanguage_def :
    threeUniformTwoColorableLanguage =
      {H : ThreeUniformHypergraph |
        H.2.edges.Nonempty ∧ ∃ c : Fin H.1 → Bool, H.2.toHypergraph.IsProperColoring c} := rfl

/-- Membership characterization for `Computability.threeUniformTwoColorableLanguage`. -/
@[simp, grind =]
lemma mem_threeUniformTwoColorableLanguage_iff {H : ThreeUniformHypergraph} :
    H ∈ threeUniformTwoColorableLanguage ↔
      H.2.edges.Nonempty ∧ ∃ c : Fin H.1 → Bool, H.2.toHypergraph.IsProperColoring c := Iff.rfl

/-- Equivalence between `H ∈ threeUniformTwoColorableLanguage` and existence of a non-trivial
bipartition `(I, J)` of `Fin H.1` into two independent sets containing no hyperedge of `H`. -/
theorem mem_threeUniformTwoColorableLanguage_iff_bipartition (H : ThreeUniformHypergraph) :
    H ∈ threeUniformTwoColorableLanguage ↔
      H.2.edges.Nonempty ∧
        ∃ I J : Set (Fin H.1),
          I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Set.univ ∧
            (∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ I) ∧
            (∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ J) := by
  rw [mem_threeUniformTwoColorableLanguage_iff]
  constructor
  · rintro ⟨⟨e₀, he₀⟩, c, hc⟩
    refine ⟨⟨e₀, he₀⟩, {v | c v = true}, {v | c v = false}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have he₀' : (e₀ : Set (Fin H.1)) ∈ H.2.toHypergraph.edgeSet :=
        H.2.coe_mem_toHypergraph_edgeSet.mpr he₀
      obtain ⟨u, _, v, _, huv⟩ := (Hypergraph.isProperColoring_def _ _).mp hc _ he₀'
      cases hu : c u <;> cases hv : c v
      · exact (huv (hu.trans hv.symm)).elim
      · exact ⟨v, hv⟩
      · exact ⟨u, hu⟩
      · exact (huv (hu.trans hv.symm)).elim
    · have he₀' : (e₀ : Set (Fin H.1)) ∈ H.2.toHypergraph.edgeSet :=
        H.2.coe_mem_toHypergraph_edgeSet.mpr he₀
      obtain ⟨u, _, v, _, huv⟩ := (Hypergraph.isProperColoring_def _ _).mp hc _ he₀'
      cases hu : c u <;> cases hv : c v
      · exact (huv (hu.trans hv.symm)).elim
      · exact ⟨u, hu⟩
      · exact ⟨v, hv⟩
      · exact (huv (hu.trans hv.symm)).elim
    · exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ Bool.noConfusion (hv1.symm.trans hv2)
    · exact Set.eq_univ_iff_forall.mpr fun v ↦ by cases h : c v <;> [exact Or.inr h; exact Or.inl h]
    · intro e he hsub
      obtain ⟨u, hu, v, hv, huv⟩ := (Hypergraph.isProperColoring_def _ _).mp hc _
        (H.2.coe_mem_toHypergraph_edgeSet.mpr he)
      exact huv ((hsub hu).trans (hsub hv).symm)
    · intro e he hsub
      obtain ⟨u, hu, v, hv, huv⟩ := (Hypergraph.isProperColoring_def _ _).mp hc _
        (H.2.coe_mem_toHypergraph_edgeSet.mpr he)
      exact huv ((hsub hu).trans (hsub hv).symm)
  · rintro ⟨hne, I, J, _, _, _, huniv, hnoI, hnoJ⟩
    classical
    refine ⟨hne, fun v ↦ decide (v ∈ I), (Hypergraph.isProperColoring_def _ _).mpr fun e' he' ↦ ?_⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he'
    rcases he' with ⟨e, he, rfl⟩
    have hnotI : ∃ v ∈ (e : Set (Fin H.1)), v ∉ I := by
      by_contra hall
      exact hnoI e he fun x hx ↦ by_contra fun hxI ↦ hall ⟨x, hx, hxI⟩
    have hnotJ : ∃ u ∈ (e : Set (Fin H.1)), u ∉ J := by
      by_contra hall
      exact hnoJ e he fun x hx ↦ by_contra fun hxJ ↦ hall ⟨x, hx, hxJ⟩
    obtain ⟨v, hv, hvI⟩ := hnotI
    obtain ⟨u, hu, huJ⟩ := hnotJ
    have huI : u ∈ I := by
      have huU : u ∈ I ∪ J := huniv ▸ Set.mem_univ u
      exact huU.resolve_right huJ
    exact ⟨u, hu, v, hv, by simp [huI, hvI]⟩

private lemma isProperColoring_of_finset_triples {n : ℕ}
    (H : TauCeti.UniformHypergraph 3 (Fin n)) (cs : List (MNAE3Clause n))
    (hE : ∀ e : Finset (Fin n), e ∈ H.edges ↔ ∃ c ∈ cs, ({c.1, c.2.1, c.2.2} : Finset (Fin n)) = e)
    (τ : Fin n → Bool) :
    H.toHypergraph.IsProperColoring τ ↔ ∀ c ∈ cs, c.Satisfies τ := by
  rw [Hypergraph.isProperColoring_def]
  have htriple : ∀ a b d : Fin n,
      (∃ u ∈ ({a, b, d} : Set (Fin n)), ∃ v ∈ ({a, b, d} : Set (Fin n)), τ u ≠ τ v) ↔
        ¬ (τ a = τ b ∧ τ b = τ d) := by
    intro a b d
    constructor
    · rintro ⟨u, hu, v, hv, hne⟩ ⟨hab, hbd⟩
      have hval : ∀ x ∈ ({a, b, d} : Set (Fin n)), τ x = τ a := by
        rintro x (rfl | rfl | rfl) <;> [rfl; exact hab.symm; exact (hab.trans hbd).symm]
      exact hne ((hval u hu).trans (hval v hv).symm)
    · intro h
      by_cases hab : τ a = τ b
      · exact ⟨b, by simp, d, by simp, fun hbd ↦ h ⟨hab, hbd⟩⟩
      · exact ⟨a, by simp, b, by simp, hab⟩
  constructor
  · intro hc c hc_mem
    rw [MNAE3Clause.satisfies_iff, ← htriple c.1 c.2.1 c.2.2]
    have hemem : (({c.1, c.2.1, c.2.2} : Finset (Fin n)) : Set (Fin n)) ∈
        H.toHypergraph.edgeSet :=
      H.coe_mem_toHypergraph_edgeSet.mpr ((hE _).mpr ⟨c, hc_mem, rfl⟩)
    simpa [Finset.coe_insert, Finset.coe_singleton] using hc _ hemem
  · intro hτ e' he'
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he'
    rcases he' with ⟨e, he, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (hE e).mp he
    have hsat := MNAE3Clause.satisfies_iff.mp (hτ c hc)
    simpa [Finset.coe_insert, Finset.coe_singleton] using (htriple c.1 c.2.1 c.2.2).mpr hsat

/-- Concrete 2-colorable 3-uniform hypergraph witness: $K_4^{(3)}$ on `Fin 4`. -/
def k4ThreeUniformHypergraph : ThreeUniformHypergraph :=
  ⟨4,
    { edges := {({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
      edge_card := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> decide }⟩

/-- `k4ThreeUniformHypergraph` ($K_4^{(3)}$) belongs to `threeUniformTwoColorableLanguage`. -/
theorem k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage :
    k4ThreeUniformHypergraph ∈ threeUniformTwoColorableLanguage := by
  rw [mem_threeUniformTwoColorableLanguage_iff]
  refine ⟨⟨({0, 1, 2} : Finset (Fin 4)), by
    dsimp only [k4ThreeUniformHypergraph]; exact Finset.mem_insert_self _ _⟩, ?_⟩
  let τ : Fin 4 → Bool := fun i ↦ decide (i.val < 2)
  refine ⟨τ, (isProperColoring_of_finset_triples (n := 4) k4ThreeUniformHypergraph.2
    [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] (fun e ↦ ?_) τ).mpr ?_⟩
  · simp only [k4ThreeUniformHypergraph, Finset.mem_insert,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;>
        first | exact ⟨(0, 1, 2), by simp, rfl⟩ | exact ⟨(0, 1, 3), by simp, rfl⟩ |
          exact ⟨(0, 2, 3), by simp, rfl⟩ | exact ⟨(1, 2, 3), by simp, rfl⟩
    · rintro ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Concrete non-2-colorable 3-uniform hypergraph witness: the Fano plane $\mathrm{PG}(2, 2)$ on
`Fin 7`. -/
def fanoThreeUniformHypergraph : ThreeUniformHypergraph :=
  ⟨7,
    { edges := {({0, 1, 3} : Finset (Fin 7)), {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0},
        {5, 6, 1}, {6, 0, 2}}
      edge_card := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide }⟩

/-- `fanoThreeUniformHypergraph` ($\mathrm{PG}(2, 2)$) does not belong to
`threeUniformTwoColorableLanguage`. -/
theorem fanoThreeUniformHypergraph_not_mem_threeUniformTwoColorableLanguage :
    fanoThreeUniformHypergraph ∉ threeUniformTwoColorableLanguage := by
  rw [mem_threeUniformTwoColorableLanguage_iff]
  rintro ⟨_, τ, hτ⟩
  let τ' : Fin 7 → Bool := τ
  have hlines := (isProperColoring_of_finset_triples (n := 7) fanoThreeUniformHypergraph.2
    [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]
    (fun e ↦ by
      simp only [fanoThreeUniformHypergraph, Finset.mem_insert,
        Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          first | exact ⟨(0, 1, 3), by simp, rfl⟩ | exact ⟨(1, 2, 4), by simp, rfl⟩ |
            exact ⟨(2, 3, 5), by simp, rfl⟩ | exact ⟨(3, 4, 6), by simp, rfl⟩ |
            exact ⟨(4, 5, 0), by simp, rfl⟩ | exact ⟨(5, 6, 1), by simp, rfl⟩ |
            exact ⟨(6, 0, 2), by simp, rfl⟩
      · rintro ⟨_, (rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp) τ').mp hτ
  have hno : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool,
      ¬ (¬ (b₀ = b₁ ∧ b₁ = b₃) ∧ ¬ (b₁ = b₂ ∧ b₂ = b₄) ∧ ¬ (b₂ = b₃ ∧ b₃ = b₅) ∧
        ¬ (b₃ = b₄ ∧ b₄ = b₆) ∧ ¬ (b₄ = b₅ ∧ b₅ = b₀) ∧ ¬ (b₅ = b₆ ∧ b₆ = b₁) ∧
        ¬ (b₆ = b₀ ∧ b₀ = b₂)) := by decide
  exact hno (τ' 0) (τ' 1) (τ' 2) (τ' 3) (τ' 4) (τ' 5) (τ' 6)
    ⟨MNAE3Clause.satisfies_iff.mp (hlines (0, 1, 3) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (1, 2, 4) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (2, 3, 5) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (3, 4, 6) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (4, 5, 0) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (5, 6, 1) (by simp)),
      MNAE3Clause.satisfies_iff.mp (hlines (6, 0, 2) (by simp))⟩

/-- Non-vacuity: `threeUniformTwoColorableLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_threeUniformTwoColorableLanguage :
    ∃ H₁ H₂ : ThreeUniformHypergraph,
      H₁ ∈ threeUniformTwoColorableLanguage ∧ H₂ ∉ threeUniformTwoColorableLanguage :=
  ⟨k4ThreeUniformHypergraph, fanoThreeUniformHypergraph,
    k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage,
    fanoThreeUniformHypergraph_not_mem_threeUniformTwoColorableLanguage⟩

/-! ### Section 3: Reduction from `MNAE-3-SAT`, $\mathrm{NP}$ Membership, and Completeness -/

private lemma card_triple_of_isDistinct {n : ℕ} {c : MNAE3Clause n} (hd : c.IsDistinct) :
    ({c.1, c.2.1, c.2.2} : Finset (Fin n)).card = 3 := by
  rw [MNAE3Clause.isDistinct_iff] at hd
  rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.2]),
    Finset.card_pair hd.2.1]

/-- Polynomial-time Karp reduction from `mnae3SATMinDegTwoLanguage` to
`threeUniformTwoColorableLanguage`: maps `Φ` to the 3-uniform hypergraph on `Fin Φ.numVars` with
edges `{ {c.1, c.2.1, c.2.2} | c ∈ Φ.clauses }` when `Φ.IsSimpleMinDegTwo`, and to the
non-2-colorable Fano plane `fanoThreeUniformHypergraph` otherwise. -/
def mnae3ToThreeUniformHypergraph (Φ : MNAE3SATInstance) : ThreeUniformHypergraph :=
  if h : Φ.IsSimpleMinDegTwo then
    ⟨Φ.numVars,
      { edges := (Φ.clauses.map fun c ↦ ({c.1, c.2.1, c.2.2} : Finset (Fin Φ.numVars))).toFinset
        edge_card := fun e he ↦ by
          simp only [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨c, hc, rfl⟩
          exact card_triple_of_isDistinct (h.2.2.1 c hc) }⟩
  else fanoThreeUniformHypergraph

/-- Definitional unfolding of `Computability.mnae3ToThreeUniformHypergraph`. -/
lemma mnae3ToThreeUniformHypergraph_def (Φ : MNAE3SATInstance) :
    mnae3ToThreeUniformHypergraph Φ =
      (if h : Φ.IsSimpleMinDegTwo then
        ⟨Φ.numVars,
          { edges :=
              (Φ.clauses.map fun c ↦ ({c.1, c.2.1, c.2.2} : Finset (Fin Φ.numVars))).toFinset
            edge_card := fun e he ↦ by
              simp only [List.mem_toFinset, List.mem_map] at he
              rcases he with ⟨c, hc, rfl⟩
              exact card_triple_of_isDistinct (h.2.2.1 c hc) }⟩
      else fanoThreeUniformHypergraph) := rfl

/-- Exact many-one correctness of `mnae3ToThreeUniformHypergraph` from `mnae3SATMinDegTwoLanguage`
into `threeUniformTwoColorableLanguage`. -/
theorem mnae3ToThreeUniformHypergraph_mem_iff (Φ : MNAE3SATInstance) :
    mnae3ToThreeUniformHypergraph Φ ∈ threeUniformTwoColorableLanguage ↔
      Φ ∈ mnae3SATMinDegTwoLanguage := by
  rw [mnae3ToThreeUniformHypergraph_def, mem_mnae3SATMinDegTwoLanguage_iff]
  split_ifs with h
  · let H : TauCeti.UniformHypergraph 3 (Fin Φ.numVars) :=
      { edges := (Φ.clauses.map fun c ↦ ({c.1, c.2.1, c.2.2} : Finset (Fin Φ.numVars))).toFinset
        edge_card := fun e he ↦ by
          simp only [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨c, hc, rfl⟩
          exact card_triple_of_isDistinct (h.2.2.1 c hc) }
    change (⟨Φ.numVars, H⟩ : ThreeUniformHypergraph) ∈ threeUniformTwoColorableLanguage ↔
      Φ.IsSimpleMinDegTwo ∧ Φ.IsFeasible
    rw [mem_threeUniformTwoColorableLanguage_iff, MNAE3SATInstance.isFeasible_iff]
    have hE : ∀ e : Finset (Fin Φ.numVars), e ∈ H.edges ↔
        ∃ c ∈ Φ.clauses, ({c.1, c.2.1, c.2.2} : Finset (Fin Φ.numVars)) = e := fun e ↦ by
      simp [H]
    have hne : H.edges.Nonempty := by
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil Φ.clauses h.2.1
      exact ⟨{c.1, c.2.1, c.2.2}, (hE _).mpr ⟨c, hc, rfl⟩⟩
    simp only [hne, h, true_and]
    exact exists_congr fun τ ↦ isProperColoring_of_finset_triples H Φ.clauses hE τ
  · exact ⟨fun hf ↦ (fanoThreeUniformHypergraph_not_mem_threeUniformTwoColorableLanguage hf).elim,
      fun ⟨hsim, _⟩ ↦ (h hsim).elim⟩

private lemma eq_finset_triple_iff_mem {n : ℕ} {a b c x y z : Fin n}
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    (a.val = x.val ∨ a.val = y.val ∨ a.val = z.val) ∧
        (b.val = x.val ∨ b.val = y.val ∨ b.val = z.val) ∧
      (c.val = x.val ∨ c.val = y.val ∨ c.val = z.val) ↔
      ({x, y, z} : Finset (Fin n)) = {a, b, c} := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ {x, y, z} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · rcases ha with h | h | h <;> simp [Fin.ext h]
      · rcases hb with h | h | h <;> simp [Fin.ext h]
      · rcases hc with h | h | h <;> simp [Fin.ext h]
    have hcard_abc : ({a, b, c} : Finset (Fin n)).card = 3 :=
      card_triple_of_isDistinct (c := (a, b, c))
        (MNAE3Clause.isDistinct_iff.mpr ⟨Fin.ne_of_lt hab, Fin.ne_of_lt hbc,
          Fin.ne_of_lt (hab.trans hbc)⟩)
    have hcard_xyz : ({x, y, z} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact (Finset.eq_of_subset_of_card_le hsub (hcard_xyz.trans_eq hcard_abc.symm)).symm
  · intro heq
    have ha : a ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    have hb : b ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    have hc : c ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha hb hc
    exact ⟨ha, hb, hc⟩

/-- The reduction `mnae3ToThreeUniformHypergraph` is computable in polynomial time under
`(encodeMNAE3, encodeThreeUniformHypergraph)`. -/
theorem computableInPolyTime_mnae3ToThreeUniformHypergraph :
    ComputableInPolyTime encodeMNAE3 encodeThreeUniformHypergraph
      mnae3ToThreeUniformHypergraph := by
  let enc0 := encodeMNAE3
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have hn0 := computableInPolyTime_numVars_mnae3
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : MNAE3SATInstance × ℕ ↦ p.1.numVars) :=
    pfst.comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : (MNAE3SATInstance × ℕ) × ℕ ↦ p.1.1.numVars) := pfst.comp hn1
  have hm3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MNAE3SATInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.clauses.length) :=
    (pfst.comp (pfst.comp pfst)).comp computableInPolyTime_numClauses_mnae3
  have hΦj : ComputableInPolyTime enc4 (encodeProdList encodeMNAE3 unaryUnit)
      (fun r : (((MNAE3SATInstance × ℕ) × ℕ) × ℕ) × ℕ ↦ (r.1.1.1.1, r.2)) :=
    (pfst.comp (pfst.comp (pfst.comp pfst))).prodMk psnd
  have ha4 : ComputableInPolyTime enc4 unaryUnit
      (fun r : (((MNAE3SATInstance × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hb4 : ComputableInPolyTime enc4 unaryUnit
      (fun r : (((MNAE3SATInstance × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hc4 : ComputableInPolyTime enc4 unaryUnit
      (fun r : (((MNAE3SATInstance × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hv1 := hΦj.comp computableInPolyTime_clauseVar1_mnae3
  have hv2 := hΦj.comp computableInPolyTime_clauseVar2_mnae3
  have hv3 := hΦj.comp computableInPolyTime_clauseVar3_mnae3
  have inCl := fun {f : (((MNAE3SATInstance × ℕ) × ℕ) × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc4 unaryUnit f) ↦
    (peq hf hv1).or ((peq hf hv2).or (peq hf hv3))
  have hex := hm3.exists_lt ((inCl ha4).and ((inCl hb4).and (inCl hc4)))
  have ha3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MNAE3SATInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hb3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MNAE3SATInstance × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hc3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : ((MNAE3SATInstance × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hEntry := ((plt ha3 hb3).and (plt hb3 hc3)).and hex
  have hMat := hn0.build_flatMap_bool (hn1.build_flatMap_bool (hn2.build_bool_list hEntry))
  have hMain := papp (hn0.comp computableInPolyTime_encodeUnaryNat) hMat
  refine (ComputableInPolyTime.ite computableInPolyTime_isSimpleMinDegTwo hMain
    (pconst (eb := id) (encodeThreeUniformHypergraph fanoThreeUniformHypergraph))).of_encode_eq
    fun Φ ↦ ?_
  rw [mnae3ToThreeUniformHypergraph_def]
  by_cases h : Φ.IsSimpleMinDegTwo
  · simp only [h, ↓reduceDIte, decide_true, ↓reduceIte, encodeThreeUniformHypergraph_def]
    dsimp only [Function.comp_apply]
    congr 1
    refine flatMap_finRange_eq_range Φ.numVars _ _ fun a ↦ ?_
    refine flatMap_finRange_eq_range Φ.numVars _ _ fun b ↦ ?_
    refine map_finRange_eq_range Φ.numVars _ _ fun c ↦ ?_
    by_cases hab : a.val < b.val
    · by_cases hbc : b.val < c.val
      · simp only [hab, hbc, decide_true, Bool.true_and, true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨cl, hcl, heq⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
          have hmem' := (eq_finset_triple_iff_mem hab hbc).mpr heq
          refine ⟨j, hj, ?_⟩
          simpa [List.getElem?_eq_getElem hj] using hmem'
        · rintro ⟨j, hj, hmem⟩
          have hmem' : (a.val = (Φ.clauses[j]'hj).1.val ∨ a.val = (Φ.clauses[j]'hj).2.1.val ∨
              a.val = (Φ.clauses[j]'hj).2.2.val) ∧
              (b.val = (Φ.clauses[j]'hj).1.val ∨ b.val = (Φ.clauses[j]'hj).2.1.val ∨
                b.val = (Φ.clauses[j]'hj).2.2.val) ∧
              (c.val = (Φ.clauses[j]'hj).1.val ∨ c.val = (Φ.clauses[j]'hj).2.1.val ∨
                c.val = (Φ.clauses[j]'hj).2.2.val) := by
            simpa [List.getElem?_eq_getElem hj] using hmem
          exact ⟨Φ.clauses[j]'hj, List.getElem_mem hj,
            (eq_finset_triple_iff_mem hab hbc).mp hmem'⟩
      · simp [hab, hbc]
    · simp [hab]
  · simp only [h, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `mnae3SATMinDegTwoLanguage` is polynomial-time many-one reducible to
`threeUniformTwoColorableLanguage`. -/
theorem polyTimeManyOneReducible_minDegTwo_threeUniformTwoColorable :
    PolyTimeManyOneReducible encodeMNAE3 encodeThreeUniformHypergraph
      mnae3SATMinDegTwoLanguage threeUniformTwoColorableLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨mnae3ToThreeUniformHypergraph, computableInPolyTime_mnae3ToThreeUniformHypergraph,
      fun Φ ↦ (mnae3ToThreeUniformHypergraph_mem_iff Φ).symm⟩

/-- `threeUniformTwoColorableLanguage` belongs to `InNP encodeThreeUniformHypergraph`. -/
theorem threeUniformTwoColorableLanguage_inNP :
    InNP encodeThreeUniformHypergraph threeUniformTwoColorableLanguage := by
  have hEncId : ComputableInPolyTime encodeThreeUniformHypergraph
      (id : List Bool → List Bool) encodeThreeUniformHypergraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hNumVars : ComputableInPolyTime encodeThreeUniformHypergraph unaryUnit (fun H ↦ H.1) :=
    ((hEncId.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun H ↦
      nthUnaryToken_encodeThreeUniformHypergraph_zero H
  let enc := encodeProdList encodeThreeUniformHypergraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hN0 : ComputableInPolyTime enc unaryUnit
      (fun p : ThreeUniformHypergraph × List Bool ↦ p.1.1) := pfst.comp hNumVars
  have hN1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (ThreeUniformHypergraph × List Bool) × ℕ ↦ p.1.1.1) := pfst.comp hN0
  have hN2 : ComputableInPolyTime enc2 unaryUnit
      (fun p : ((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ ↦ p.1.1.1.1) := pfst.comp hN1
  have hN3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1) :=
    pfst.comp hN2
  have hH3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        encodeThreeUniformHypergraph q.1.1.1.1) :=
    (pfst.comp (pfst.comp (pfst.comp pfst))).comp hEncId
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have ha3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hb3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hc3 : ComputableInPolyTime enc3 unaryUnit
      (fun q : (((ThreeUniformHypergraph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hIdx := padd (padd hN3 (pconst 1))
    (padd (pmul ha3 (pmul hN3 hN3)) (padd (pmul hb3 hN3) hc3))
  have hBit := pgetD hH3 hIdx
  have hNonempty := hN0.exists_lt (hN1.exists_lt (hN2.exists_lt hBit))
  have hColA := pgetD hw3 ha3
  have hColB := pgetD hw3 hb3
  have hColC := pgetD hw3 hc3
  have hProper := hN0.forall_lt (hN1.forall_lt (hN2.forall_lt
    (hBit.not.or ((hColA.beq_bool hColB).and (hColB.beq_bool hColC)).not)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hNonempty.and hProper, fun H ↦ ?_⟩
  rw [mem_threeUniformTwoColorableLanguage_iff]
  simp only [Polynomial.eval_X, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨e₀, he₀⟩, c, hc⟩
    refine ⟨(List.finRange H.1).map c, ?_, ?_, ?_⟩
    · simp only [List.length_map, List.length_finRange, length_encodeThreeUniformHypergraph]
      omega
    · obtain ⟨a, b, c', hab, hbc, rfl⟩ := exists_triple_lt_of_card_three (H.2.edge_card e₀ he₀)
      refine ⟨a.val, a.isLt, b.val, b.isLt, c'.val, c'.isLt, ?_⟩
      rw [getD_encodeThreeUniformHypergraph H a b c']
      exact decide_eq_true ⟨hab, hbc, he₀⟩
    · intro a ha b hb c' hc'
      by_cases hbit : (encodeThreeUniformHypergraph H).getD
          (H.1 + 1 + (a * (H.1 * H.1) + (b * H.1 + c'))) false = false
      · exact Or.inl hbit
      · right
        have hbitT := Bool.eq_true_of_not_eq_false hbit
        rw [getD_encodeThreeUniformHypergraph H ⟨a, ha⟩ ⟨b, hb⟩ ⟨c', hc'⟩,
          decide_eq_true_eq] at hbitT
        have hget : ∀ v : Fin H.1, ((List.finRange H.1).map c).getD v.val false = c v := by
          intro v; rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
        rw [hget ⟨a, ha⟩, hget ⟨b, hb⟩, hget ⟨c', hc'⟩]
        obtain ⟨u, hu, v, hv, huv⟩ := (Hypergraph.isProperColoring_def _ _).mp hc _
          (H.2.coe_mem_toHypergraph_edgeSet.mpr hbitT.2.2)
        by_cases h12 : c ⟨a, ha⟩ = c ⟨b, hb⟩
        · refine Or.inr fun h23 ↦ huv ?_
          have hval : ∀ x ∈ (({⟨a, ha⟩, ⟨b, hb⟩, ⟨c', hc'⟩} : Finset (Fin H.1)) :
              Set (Fin H.1)), c x = c ⟨a, ha⟩ := by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> [rfl; exact h12.symm; exact (h12.trans h23).symm]
          exact (hval u hu).trans (hval v hv).symm
        · exact Or.inl h12
  · rintro ⟨w, _, ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, hbit₀⟩, hprop⟩
    rw [getD_encodeThreeUniformHypergraph H ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ ⟨c₀, hc₀⟩,
      decide_eq_true_eq] at hbit₀
    refine ⟨⟨_, hbit₀.2.2⟩, fun v ↦ w.getD v.val false,
      (Hypergraph.isProperColoring_def _ _).mpr fun e' he' ↦ ?_⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he'
    rcases he' with ⟨e, he, rfl⟩
    obtain ⟨a, b, c', hab, hbc, rfl⟩ := exists_triple_lt_of_card_three (H.2.edge_card e he)
    have hne := hprop a.val a.isLt b.val b.isLt c'.val c'.isLt
    rw [getD_encodeThreeUniformHypergraph H a b c'] at hne
    rcases hne with hfalse | h12 | h23
    · rw [decide_eq_true ⟨hab, hbc, he⟩] at hfalse
      cases hfalse
    · exact ⟨a, by simp, b, by simp, h12⟩
    · exact ⟨b, by simp, c', by simp, h23⟩

/-- `threeUniformTwoColorableLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeThreeUniformHypergraph`. -/
theorem threeUniformTwoColorableLanguage_isNPHard :
    IsNPHard encodeThreeUniformHypergraph threeUniformTwoColorableLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_mnae3.trans
      (polyTimeManyOneReducible_mnae3_to_minDegTwo.trans
        polyTimeManyOneReducible_minDegTwo_threeUniformTwoColorable))

/-- `threeUniformTwoColorableLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeThreeUniformHypergraph`. -/
theorem threeUniformTwoColorableLanguage_isNPComplete :
    IsNPComplete encodeThreeUniformHypergraph threeUniformTwoColorableLanguage :=
  isNPComplete_iff.mpr
    ⟨threeUniformTwoColorableLanguage_inNP, threeUniformTwoColorableLanguage_isNPHard⟩

end Computability
