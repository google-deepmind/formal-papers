module

public import PaperLib.Computability.Complexity.DirectedClique.UpperBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Open Complexity and Lower-Bound Conjectures for Tournament and Directed Clique

States canonical open complexity and extremal lower-bound conjectures for tournament and directed
clique problems alongside unconditional polynomial-time retract transfers, hierarchy collapse
criteria, and non-tautology / non-vacuity witnesses, building on
`PaperLib.Computability.Complexity.DirectedClique.UpperBounds`.

## Main declarations

- **Canonical open conjectures**:
  `Computability.TwoTournamentCliqueNPCompleteConjecture`,
  `Computability.TwoDirectedCliqueNPCompleteConjecture`,
  `Computability.TournamentCliqueInPConjecture`,
  `Computability.TournamentCliqueInCoNPConjecture`,
  `Computability.TournamentCliqueSigma2PCompleteConjecture`,
  `Computability.TournamentPolyDirectedCliqueConjecture`,
  `Computability.ExplicitTournamentPolyDirectedCliqueConjecture`.
- **Unconditional retract transfers, collapse criteria, and witnesses**:
  `Computability.twoTournamentCliqueNPCompleteConjecture_imp_twoDirectedClique`,
  `Computability.isSigma2PComplete_directedCliqueLanguage_of_tournamentCliqueSigma2PComplete`,
  `Computability.tournamentCliqueInPConjecture_imp_inCoNP`,
  `Computability.tournamentCliqueSigma2PCompleteConjecture_inP_iff_eq`,
  `Computability.tournamentCliqueSigma2PCompleteConjecture_inNP_iff_eq`,
  `Computability.explicitTournamentPolyDirectedCliqueConjecture_imp`,
  `Computability.computableInPolyTime_linearOrderTournamentFinDigraph`,
  `Computability.linearOrderTournamentFinDigraph_not_poly_lowerBound`,
  `Computability.directedCliqueNum_rpow_witnesses`.

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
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

/-- **Aubian's Conjecture for $2$-TournamentClique**: deciding whether a finite tournament `T`
satisfies `T.1.2.directedCliqueNum ≤ 2` (`fixedTournamentCliqueLanguage 2`) is
$\mathrm{NP}$-complete under `Digraph.encodeTournamentFinDigraph`.

Literature citation: Guillaume Aubian, *"Computing the clique number of tournaments"* (2024),
Conjecture 2 (establishing $\mathrm{NP}$-completeness for all fixed $t \ge 3$ and conjecturing
$\mathrm{NP}$-completeness at $t = 2$). -/
def TwoTournamentCliqueNPCompleteConjecture : Prop :=
  IsNPComplete Digraph.encodeTournamentFinDigraph (fixedTournamentCliqueLanguage 2)

/-- Definitional unfolding of `Computability.TwoTournamentCliqueNPCompleteConjecture`. -/
lemma twoTournamentCliqueNPCompleteConjecture_def :
    TwoTournamentCliqueNPCompleteConjecture =
      IsNPComplete Digraph.encodeTournamentFinDigraph (fixedTournamentCliqueLanguage 2) := rfl

/-- Equivalence characterization of `Computability.TwoTournamentCliqueNPCompleteConjecture`. -/
@[simp, grind =] lemma twoTournamentCliqueNPCompleteConjecture_iff :
    TwoTournamentCliqueNPCompleteConjecture ↔
      IsNPComplete Digraph.encodeTournamentFinDigraph (fixedTournamentCliqueLanguage 2) := Iff.rfl

/-- **Aubian's Conjecture for $2$-DirectedClique**: deciding whether a loopless finite digraph
satisfies `directedCliqueNum ≤ 2` (`fixedDirectedCliqueLanguage 2`) is $\mathrm{NP}$-complete
under `Digraph.encodeFinDigraph`.

Literature citation: Guillaume Aubian, *"Computing the clique number of tournaments"* (2024),
Conjecture 2. -/
def TwoDirectedCliqueNPCompleteConjecture : Prop :=
  IsNPComplete Digraph.encodeFinDigraph (fixedDirectedCliqueLanguage 2)

/-- Definitional unfolding of `Computability.TwoDirectedCliqueNPCompleteConjecture`. -/
lemma twoDirectedCliqueNPCompleteConjecture_def :
    TwoDirectedCliqueNPCompleteConjecture =
      IsNPComplete Digraph.encodeFinDigraph (fixedDirectedCliqueLanguage 2) := rfl

/-- Equivalence characterization of `Computability.TwoDirectedCliqueNPCompleteConjecture`. -/
@[simp, grind =] lemma twoDirectedCliqueNPCompleteConjecture_iff :
    TwoDirectedCliqueNPCompleteConjecture ↔
      IsNPComplete Digraph.encodeFinDigraph (fixedDirectedCliqueLanguage 2) := Iff.rfl

/-- **Nguyen–Scott–Seymour $\mathrm{P}$ Question for Tournament Clique**: `tournamentCliqueLanguage`
belongs to `Computability.InP` under `encodeTournamentClique`.

Literature citation: Tung Nguyen, Alex Scott, and Paul Seymour, *"Some results and problems on
tournament structure"*, Journal of Combinatorial Theory, Series B **173** (2025), 146–183,
Section 6. -/
def TournamentCliqueInPConjecture : Prop :=
  InP encodeTournamentClique tournamentCliqueLanguage

/-- Definitional unfolding of `Computability.TournamentCliqueInPConjecture`. -/
lemma tournamentCliqueInPConjecture_def :
    TournamentCliqueInPConjecture = InP encodeTournamentClique tournamentCliqueLanguage := rfl

/-- Equivalence characterization of `Computability.TournamentCliqueInPConjecture`. -/
@[simp, grind =] lemma tournamentCliqueInPConjecture_iff :
    TournamentCliqueInPConjecture ↔ InP encodeTournamentClique tournamentCliqueLanguage := Iff.rfl

/-- **Nguyen–Scott–Seymour $\mathrm{coNP}$ Question for Tournament Clique**:
`tournamentCliqueLanguage` belongs to `Computability.InCoNP` under `encodeTournamentClique`.

Literature citation: Tung Nguyen, Alex Scott, and Paul Seymour, *"Some results and problems on
tournament structure"*, Journal of Combinatorial Theory, Series B **173** (2025), 146–183,
Section 6. -/
def TournamentCliqueInCoNPConjecture : Prop :=
  InCoNP encodeTournamentClique tournamentCliqueLanguage

/-- Definitional unfolding of `Computability.TournamentCliqueInCoNPConjecture`. -/
lemma tournamentCliqueInCoNPConjecture_def :
    TournamentCliqueInCoNPConjecture = InCoNP encodeTournamentClique tournamentCliqueLanguage := rfl

/-- Equivalence characterization of `Computability.TournamentCliqueInCoNPConjecture`. -/
@[simp, grind =] lemma tournamentCliqueInCoNPConjecture_iff :
    TournamentCliqueInCoNPConjecture ↔
      InCoNP encodeTournamentClique tournamentCliqueLanguage := Iff.rfl

/-- **$\Sigma_2^{\mathrm{P}}$-Completeness Conjecture for Tournament Clique**:
`tournamentCliqueLanguage` is $\Sigma_2^{\mathrm{P}}$-complete under `encodeTournamentClique`.

Literature citation: Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of Directed
Clique"* (2026), Conjecture 1. -/
def TournamentCliqueSigma2PCompleteConjecture : Prop :=
  IsSigma2PComplete encodeTournamentClique tournamentCliqueLanguage

/-- Definitional unfolding of `Computability.TournamentCliqueSigma2PCompleteConjecture`. -/
lemma tournamentCliqueSigma2PCompleteConjecture_def :
    TournamentCliqueSigma2PCompleteConjecture =
      IsSigma2PComplete encodeTournamentClique tournamentCliqueLanguage := rfl

/-- Equivalence characterization of `Computability.TournamentCliqueSigma2PCompleteConjecture`. -/
@[simp, grind =] lemma tournamentCliqueSigma2PCompleteConjecture_iff :
    TournamentCliqueSigma2PCompleteConjecture ↔
      IsSigma2PComplete encodeTournamentClique tournamentCliqueLanguage := Iff.rfl

/-- **Polynomial Directed Clique Number Conjecture for Tournaments**: there exist `α, c > 0` and
arbitrarily large finite tournaments `T` satisfying `c * (T.1.1 : ℝ) ^ α ≤ T.1.2.directedCliqueNum`.

Literature citation: Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of Directed
Clique"* (2026), Section 1 / Conjecture 2 (contrasting with the $\Omega(\log n)$ construction of
Aboulker, Aubian, Charbit, and Lopes 2023 and the $\sqrt{2n}$ upper bound). -/
def TournamentPolyDirectedCliqueConjecture : Prop :=
  ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
    ∀ N : ℕ, ∃ T : Digraph.TournamentFinDigraph,
      N ≤ T.val.1 ∧ c * (T.val.1 : ℝ) ^ α ≤ (T.val.2.directedCliqueNum : ℝ)

/-- Definitional unfolding of `Computability.TournamentPolyDirectedCliqueConjecture`. -/
lemma tournamentPolyDirectedCliqueConjecture_def :
    TournamentPolyDirectedCliqueConjecture =
      (∃ α c : ℝ, 0 < α ∧ 0 < c ∧
        ∀ N : ℕ, ∃ T : Digraph.TournamentFinDigraph,
          N ≤ T.val.1 ∧ c * (T.val.1 : ℝ) ^ α ≤ (T.val.2.directedCliqueNum : ℝ)) := rfl

/-- Equivalence characterization of `Computability.TournamentPolyDirectedCliqueConjecture`. -/
@[simp, grind =] lemma tournamentPolyDirectedCliqueConjecture_iff :
    TournamentPolyDirectedCliqueConjecture ↔
      ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
        ∀ N : ℕ, ∃ T : Digraph.TournamentFinDigraph,
          N ≤ T.val.1 ∧ c * (T.val.1 : ℝ) ^ α ≤ (T.val.2.directedCliqueNum : ℝ) := Iff.rfl

/-- **Explicit Polynomial Directed Clique Lower-Bound Conjecture (Exponent `1 / 100`)**:
there exists a polynomial-time constructible sequence `T : ℕ → Digraph.TournamentFinDigraph` of
linear vertex size `Θ(n)` (`c₁ * n ≤ |V(T_n)| ≤ c₂ * n` for `c₁, c₂ > 0`) whose directed clique
numbers satisfy `c * (n : ℝ) ^ ((1 : ℝ) / 100) ≤ T n |>.1.2.directedCliqueNum` for all
sufficiently large `n`.

Literature citation: Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of Directed
Clique"* (2026), Conjecture 2. -/
def ExplicitTournamentPolyDirectedCliqueConjecture : Prop :=
  ∃ T : ℕ → Digraph.TournamentFinDigraph,
    ComputableInPolyTime unaryUnit Digraph.encodeTournamentFinDigraph T ∧
    ∃ c₁ c₂ c : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c₁ * (n : ℝ) ≤ ((T n).val.1 : ℝ) ∧ ((T n).val.1 : ℝ) ≤ c₂ * (n : ℝ) ∧
          c * (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((T n).val.2.directedCliqueNum : ℝ)

/-- Definitional unfolding of `Computability.ExplicitTournamentPolyDirectedCliqueConjecture`. -/
lemma explicitTournamentPolyDirectedCliqueConjecture_def :
    ExplicitTournamentPolyDirectedCliqueConjecture =
      (∃ T : ℕ → Digraph.TournamentFinDigraph,
        ComputableInPolyTime unaryUnit Digraph.encodeTournamentFinDigraph T ∧
        ∃ c₁ c₂ c : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧
          ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            c₁ * (n : ℝ) ≤ ((T n).val.1 : ℝ) ∧ ((T n).val.1 : ℝ) ≤ c₂ * (n : ℝ) ∧
              c * (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((T n).val.2.directedCliqueNum : ℝ)) :=
  rfl

/-- Equivalence characterization of
`Computability.ExplicitTournamentPolyDirectedCliqueConjecture`. -/
@[simp, grind =] lemma explicitTournamentPolyDirectedCliqueConjecture_iff :
    ExplicitTournamentPolyDirectedCliqueConjecture ↔
      ∃ T : ℕ → Digraph.TournamentFinDigraph,
        ComputableInPolyTime unaryUnit Digraph.encodeTournamentFinDigraph T ∧
        ∃ c₁ c₂ c : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧
          ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            c₁ * (n : ℝ) ≤ ((T n).val.1 : ℝ) ∧ ((T n).val.1 : ℝ) ≤ c₂ * (n : ℝ) ∧
              c * (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((T n).val.2.directedCliqueNum : ℝ) :=
  Iff.rfl

private def embedBit (b : List Bool) (i j : ℕ) : Bool :=
  if i == j then false
  else if i == 0 then
    if j ≤ b.length then !(b.getD (j - 1) false) else true
  else if j == 0 then
    if i ≤ b.length then b.getD (i - 1) false else false
  else decide (i < j)

private def embedBoolListToTournament (b : List Bool) : Digraph.TournamentFinDigraph :=
  let D : Digraph (Fin (b.length + 2)) := ⟨fun i j ↦ embedBit b i.val j.val = true⟩
  have hT : D.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
    refine ⟨fun i h ↦ by simp [D, embedBit] at h, fun i j hne ↦ ?_⟩
    have hij : i.val ≠ j.val := Fin.ext_iff.not.mp hne
    dsimp only [D, embedBit]
    simp only [beq_iff_eq, hij, ↓reduceIte, hij.symm]
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceIte]
      by_cases hjb : j.val ≤ b.length <;> simp [hjb]
    · by_cases hj0 : j.val = 0
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hib : i.val ≤ b.length <;> simp [hib]
      · simp only [hi0, hj0, ↓reduceIte, decide_eq_true_eq]
        omega
  ⟨⟨b.length + 2, D⟩, hT⟩

private noncomputable def retractTournamentToBoolList (T : Digraph.TournamentFinDigraph) :
    List Bool :=
  let n := T.val.1
  (List.range (n - 2)).map fun r ↦ (Digraph.encodeTournamentFinDigraph T).getD ((r + 1) * n) false

private lemma retractTournamentToBoolList_embedBoolListToTournament (b : List Bool) :
    retractTournamentToBoolList (embedBoolListToTournament b) = b := by
  refine List.ext_getElem (by simp [retractTournamentToBoolList, embedBoolListToTournament])
    fun r hr _ ↦ ?_
  simp only [retractTournamentToBoolList, embedBoolListToTournament, List.length_map,
    List.length_range, Nat.add_sub_cancel] at hr
  simp only [retractTournamentToBoolList, embedBoolListToTournament, List.getElem_map,
    List.getElem_range]
  have hr1 : r + 1 < b.length + 2 := by omega
  have h0 : 0 < b.length + 2 := by omega
  have hget := Digraph.encodeFinDigraph_getD (embedBoolListToTournament b).val ⟨r + 1, hr1⟩ ⟨0, h0⟩
  dsimp only [embedBoolListToTournament] at hget
  simp only [Digraph.encodeTournamentFinDigraph_def]
  change (Digraph.encodeFinDigraph ⟨b.length + 2, _⟩).getD
      ((r + 1) * (b.length + 2) + 0) false = b[r]
  rw [hget]
  classical
  simp [embedBit, show r + 1 ≤ b.length by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

private lemma computableInPolyTime_embedBoolListToTournament :
    ComputableInPolyTime (id : List Bool → List Bool) Digraph.encodeTournamentFinDigraph
      embedBoolListToTournament := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hb : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hk : ComputableInPolyTime enc unaryUnit (fun q : List Bool × ℕ ↦ q.1.length) :=
    hb.comp (computableInPolyTime_length id)
  have hn : ComputableInPolyTime enc unaryUnit (fun q : List Bool × ℕ ↦ q.1.length + 2) :=
    padd hk (pconst 2)
  have hi := pdiv hidx hn
  have hj := pmod hidx hn
  have hbody : ComputableInPolyTime enc encodeBool
      fun q : List Bool × ℕ ↦ embedBit q.1 (q.2 / (q.1.length + 2)) (q.2 % (q.1.length + 2)) :=
    (ComputableInPolyTime.ite (peq hi hj) (pconst false)
      (ComputableInPolyTime.ite (peq hi (pconst 0))
        (ComputableInPolyTime.ite (ple hj hk) (pgetD hb (psub hj (pconst 1))).not (pconst true))
        (ComputableInPolyTime.ite (peq hj (pconst 0))
          (ComputableInPolyTime.ite (ple hi hk) (pgetD hb (psub hi (pconst 1))) (pconst false))
          (plt hi hj)))).of_eq fun ⟨b, idx⟩ ↦ by
            simp only [embedBit, beq_iff_eq, decide_eq_true_eq]
  have hn0 : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun b : List Bool ↦ b.length + 2) :=
    padd (computableInPolyTime_length id) (pconst 2)
  refine ((pmul hn0 hn0).build_bool_list hbody).reencode fun b ↦ ?_
  refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
  · rw [Digraph.length_encodeTournamentFinDigraph]
    simp [embedBoolListToTournament]
  · have hidx : idx < (b.length + 2) * (b.length + 2) := by
      simpa [embedBoolListToTournament] using h1
    have hdm : (idx / (b.length + 2)) * (b.length + 2) + idx % (b.length + 2) = idx := by
      rw [mul_comm, Nat.div_add_mod]
    have hi_lt : idx / (b.length + 2) < b.length + 2 := Nat.div_lt_of_lt_mul hidx
    have hj_lt : idx % (b.length + 2) < b.length + 2 := Nat.mod_lt _ (by omega)
    have hget := Digraph.encodeFinDigraph_getElem (embedBoolListToTournament b).val
      ⟨idx / (b.length + 2), hi_lt⟩ ⟨idx % (b.length + 2), hj_lt⟩
    have helem : (Digraph.encodeTournamentFinDigraph (embedBoolListToTournament b))[idx]'h1 =
        (Digraph.encodeFinDigraph (embedBoolListToTournament b).val)[
          (⟨idx / (b.length + 2), hi_lt⟩ : Fin (embedBoolListToTournament b).val.1).val *
            (embedBoolListToTournament b).val.1 +
          (⟨idx % (b.length + 2), hj_lt⟩ : Fin (embedBoolListToTournament b).val.1).val]'(
            Digraph.encodeFinDigraph_index_lt (embedBoolListToTournament b).val
              ⟨idx / (b.length + 2), hi_lt⟩ ⟨idx % (b.length + 2), hj_lt⟩) := by
      simp only [Digraph.encodeTournamentFinDigraph_def]
      congr 1; exact hdm.symm
    rw [helem, hget]
    classical
    simp only [embedBoolListToTournament, List.getElem_map, List.getElem_range, id_eq]
    exact Bool.decide_eq_true

private lemma computableInPolyTime_retractTournamentToBoolList :
    ComputableInPolyTime Digraph.encodeTournamentFinDigraph (id : List Bool → List Bool)
      retractTournamentToBoolList := by
  have hn : ComputableInPolyTime Digraph.encodeTournamentFinDigraph unaryUnit (fun T ↦ T.val.1) :=
    computableInPolyTime_tournamentToFinDigraph.comp computableInPolyTime_numVertices_finDigraph
  have hbits : ComputableInPolyTime Digraph.encodeTournamentFinDigraph (id : List Bool → List Bool)
      Digraph.encodeTournamentFinDigraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let enc := encodeProdList Digraph.encodeTournamentFinDigraph unaryUnit
  have hT : ComputableInPolyTime enc Digraph.encodeTournamentFinDigraph Prod.fst := pfst
  have hr : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  exact ((psub hn (pconst 2)).build_bool_list
    (pgetD (hT.comp hbits) (pmul (padd hr (pconst 1)) (hT.comp hn)))).of_eq fun _ ↦ rfl

private noncomputable def decodeFinDigraph (L : List Bool) : Digraph.FinDigraph :=
  let n := Nat.sqrt L.length
  if n * n = L.length then ⟨n, ⟨fun i j ↦ L.getD (i.val * n + j.val) false = true⟩⟩
  else ⟨0, ⊥⟩

private lemma encodeFinDigraph_decodeFinDigraph (L : List Bool) :
    Digraph.encodeFinDigraph (decodeFinDigraph L) =
      if decide (Nat.sqrt L.length * Nat.sqrt L.length = L.length) then L else [] := by
  by_cases hsq : Nat.sqrt L.length * Nat.sqrt L.length = L.length
  · rw [ite_eq_left (decide_eq_true hsq), decodeFinDigraph]
    rw [ite_eq_left hsq]
    refine List.ext_getElem (by simp [hsq]) fun idx h1 h2 ↦ ?_
    have hidx : idx < Nat.sqrt L.length * Nat.sqrt L.length := by simpa using h1
    have hn : 0 < Nat.sqrt L.length := by
      cases h : Nat.sqrt L.length with
      | zero => rw [h] at hidx; cases hidx
      | succ _ => exact Nat.succ_pos _
    have hi : idx / Nat.sqrt L.length < Nat.sqrt L.length := Nat.div_lt_of_lt_mul hidx
    have hj : idx % Nat.sqrt L.length < Nat.sqrt L.length := Nat.mod_lt _ hn
    have hdm : (idx / Nat.sqrt L.length) * Nat.sqrt L.length + idx % Nat.sqrt L.length = idx := by
      rw [mul_comm, Nat.div_add_mod]
    have hget := Digraph.encodeFinDigraph_getElem
      (⟨Nat.sqrt L.length, ⟨fun i j ↦ L.getD (i.val * Nat.sqrt L.length + j.val) false = true⟩⟩ :
        Digraph.FinDigraph)
      ⟨idx / Nat.sqrt L.length, hi⟩ ⟨idx % Nat.sqrt L.length, hj⟩
    dsimp only at hget
    have helem : (Digraph.encodeFinDigraph
        (⟨Nat.sqrt L.length,
          ⟨fun i j ↦ L.getD (i.val * Nat.sqrt L.length + j.val) false = true⟩⟩ :
          Digraph.FinDigraph))[idx]'h1 =
        (Digraph.encodeFinDigraph
        (⟨Nat.sqrt L.length,
          ⟨fun i j ↦ L.getD (i.val * Nat.sqrt L.length + j.val) false = true⟩⟩ :
          Digraph.FinDigraph))[
          (idx / Nat.sqrt L.length) * Nat.sqrt L.length + idx % Nat.sqrt L.length]'(by
            rw [hdm]; exact h1) := by
      congr 1; exact hdm.symm
    rw [helem, hget]
    classical
    simp [hdm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · rw [ite_eq_right (by simp [hsq]), decodeFinDigraph]
    rw [ite_eq_right hsq]
    rfl

private lemma decodeFinDigraph_encodeFinDigraph (I : Digraph.FinDigraph) :
    decodeFinDigraph (Digraph.encodeFinDigraph I) = I := by
  apply Digraph.encodeFinDigraph_injective
  rw [encodeFinDigraph_decodeFinDigraph, Digraph.length_encodeFinDigraph, Nat.sqrt_eq]
  simp

private lemma computableInPolyTime_decodeFinDigraph :
    ComputableInPolyTime (id : List Bool → List Bool) Digraph.encodeFinDigraph
      decodeFinDigraph := by
  have hid := computableInPolyTime_id (id : List Bool → List Bool)
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  have hsq := hlen.comp computableInPolyTime_isqrt_unary
  have hcond := peq (pmul hsq hsq) hlen
  exact (ComputableInPolyTime.ite hcond hid (pconst ([] : List Bool))).reencode
    encodeFinDigraph_decodeFinDigraph

private noncomputable def embedFinDigraphToTournament (I : Digraph.FinDigraph) :
    Digraph.TournamentFinDigraph :=
  embedBoolListToTournament (Digraph.encodeFinDigraph I)

private noncomputable def retractTournamentToFinDigraph (T : Digraph.TournamentFinDigraph) :
    Digraph.FinDigraph :=
  decodeFinDigraph (retractTournamentToBoolList T)

private lemma retractTournamentToFinDigraph_embed (I : Digraph.FinDigraph) :
    retractTournamentToFinDigraph (embedFinDigraphToTournament I) = I := by
  rw [retractTournamentToFinDigraph, embedFinDigraphToTournament,
    retractTournamentToBoolList_embedBoolListToTournament, decodeFinDigraph_encodeFinDigraph]

/-- **Tournament-to-Digraph Transfer of Aubian's $2$-Clique Conjecture**:
if `fixedTournamentCliqueLanguage 2` is $\mathrm{NP}$-complete, then `fixedDirectedCliqueLanguage 2`
is $\mathrm{NP}$-complete. -/
theorem twoTournamentCliqueNPCompleteConjecture_imp_twoDirectedClique
    (h : TwoTournamentCliqueNPCompleteConjecture) :
    TwoDirectedCliqueNPCompleteConjecture := by
  rcases isNPComplete_iff.mp h with ⟨_, hHard⟩
  refine isNPComplete_iff.mpr ⟨fixedDirectedCliqueLanguage_inNP 2, ?_⟩
  have hred : PolyTimeManyOneReducible Digraph.encodeTournamentFinDigraph Digraph.encodeFinDigraph
      (fixedTournamentCliqueLanguage 2) (fixedDirectedCliqueLanguage 2) := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val, computableInPolyTime_tournamentToFinDigraph, fun T ↦ ?_⟩
    simp [T.property.isLoopless]
  exact hHard.of_retract_manyOneReducible hred embedFinDigraphToTournament
    retractTournamentToFinDigraph
    (computableInPolyTime_finDigraph_bits.comp computableInPolyTime_embedBoolListToTournament)
    (computableInPolyTime_retractTournamentToBoolList.comp computableInPolyTime_decodeFinDigraph)
    retractTournamentToFinDigraph_embed

/-- **Tournament-to-Digraph Transfer of $\Sigma_2^{\mathrm{P}}$-Completeness**:
if `tournamentCliqueLanguage` is $\Sigma_2^{\mathrm{P}}$-complete, then `directedCliqueLanguage` is
$\Sigma_2^{\mathrm{P}}$-complete. -/
theorem isSigma2PComplete_directedCliqueLanguage_of_tournamentCliqueSigma2PComplete
    (h : TournamentCliqueSigma2PCompleteConjecture) :
    IsSigma2PComplete encodeDirectedClique directedCliqueLanguage := by
  rcases isSigma2PComplete_iff.mp h with ⟨_, hHard⟩
  refine isSigma2PComplete_iff.mpr ⟨directedCliqueLanguage_inSigma2P, ?_⟩
  have hred : PolyTimeManyOneReducible encodeTournamentClique encodeDirectedClique
      tournamentCliqueLanguage directedCliqueLanguage := by
    refine polyTimeManyOneReducible_iff.mpr ⟨fun I ↦ (I.1.val, I.2),
      (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
        fun ⟨T, t⟩ ↦ by
          simp [Digraph.encodeTournamentFinDigraph_def],
      fun I ↦ ?_⟩
    simp [I.1.property.isLoopless]
  have hembed : ComputableInPolyTime encodeDirectedClique encodeTournamentClique
      (fun I : DirectedCliqueInstance ↦ (embedFinDigraphToTournament I.1, I.2)) :=
    (computableInPolyTime_digraph_directedClique.comp
      (computableInPolyTime_finDigraph_bits.comp
        computableInPolyTime_embedBoolListToTournament)).prodMk
      computableInPolyTime_target_directedClique
  have hretract : ComputableInPolyTime encodeTournamentClique encodeDirectedClique
      (fun I : TournamentCliqueInstance ↦ (retractTournamentToFinDigraph I.1, I.2)) :=
    (computableInPolyTime_tournament_tournamentClique.comp
      (computableInPolyTime_retractTournamentToBoolList.comp
        computableInPolyTime_decodeFinDigraph)).prodMk
      computableInPolyTime_target_tournamentClique
  exact hHard.of_retract_manyOneReducible hred _ _ hembed hretract
    fun ⟨G, t⟩ ↦ Prod.ext (retractTournamentToFinDigraph_embed G) rfl

/-- If `tournamentCliqueLanguage` belongs to `InP`, then it belongs to `InCoNP`. -/
theorem tournamentCliqueInPConjecture_imp_inCoNP
    (h : TournamentCliqueInPConjecture) : TournamentCliqueInCoNPConjecture :=
  h.inCoNP

/-- Under `TournamentCliqueSigma2PCompleteConjecture`, `TournamentCliqueInPConjecture` is
equivalent to the full collapse
`{S | InSigma2P encodeTournamentClique S} = {S | InP encodeTournamentClique S}`. -/
theorem tournamentCliqueSigma2PCompleteConjecture_inP_iff_eq
    (h : TournamentCliqueSigma2PCompleteConjecture) :
    TournamentCliqueInPConjecture ↔
      {S : Set TournamentCliqueInstance | InSigma2P encodeTournamentClique S} =
        {S : Set TournamentCliqueInstance | InP encodeTournamentClique S} :=
  h.inP_iff_eq

/-- Under `TournamentCliqueSigma2PCompleteConjecture`, `InNP encodeTournamentClique
tournamentCliqueLanguage` is equivalent to the collapse
`{S | InSigma2P encodeTournamentClique S} = {S | InNP encodeTournamentClique S}`. -/
theorem tournamentCliqueSigma2PCompleteConjecture_inNP_iff_eq
    (h : TournamentCliqueSigma2PCompleteConjecture) :
    InNP encodeTournamentClique tournamentCliqueLanguage ↔
      {S : Set TournamentCliqueInstance | InSigma2P encodeTournamentClique S} =
        {S : Set TournamentCliqueInstance | InNP encodeTournamentClique S} :=
  h.inNP_iff_eq

/-- Explicit `n ^ (1 / 100)` tournament lower-bound conjecture implies
`TournamentPolyDirectedCliqueConjecture`. -/
theorem explicitTournamentPolyDirectedCliqueConjecture_imp
    (h : ExplicitTournamentPolyDirectedCliqueConjecture) :
    TournamentPolyDirectedCliqueConjecture := by
  rcases h with ⟨T, _, c₁, c₂, c, hc₁, hc₂, hc, N₀, hN₀⟩
  refine ⟨(1 : ℝ) / 100, c / c₂ ^ ((1 : ℝ) / 100), by norm_num, by positivity, fun N ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) / c₁)
  let n := max N₀ (max 1 k)
  have hN₀n : N₀ ≤ n := le_max_left _ _
  have hkn : k ≤ n := (le_max_right 1 k).trans (le_max_right _ _)
  have hbounds := hN₀ n hN₀n
  have hN_le_R : (N : ℝ) ≤ c₁ * (n : ℝ) := by
    have hNk : (N : ℝ) / c₁ < (k : ℝ) := hk
    have hNn : (N : ℝ) / c₁ ≤ (n : ℝ) := hNk.le.trans (by exact_mod_cast hkn)
    calc
      (N : ℝ) = c₁ * ((N : ℝ) / c₁) := by field_simp [ne_of_gt hc₁]
      _ ≤ c₁ * (n : ℝ) := mul_le_mul_of_nonneg_left hNn hc₁.le
  have hTn_ge : N ≤ (T n).val.1 := by
    exact_mod_cast hN_le_R.trans hbounds.1
  have hTn_le : ((T n).val.1 : ℝ) ≤ c₂ * (n : ℝ) := hbounds.2.1
  have hrpow : ((T n).val.1 : ℝ) ^ ((1 : ℝ) / 100) ≤
      (c₂ ^ ((1 : ℝ) / 100)) * (n : ℝ) ^ ((1 : ℝ) / 100) := by
    have h1 : ((T n).val.1 : ℝ) ^ ((1 : ℝ) / 100) ≤ (c₂ * (n : ℝ)) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow (by positivity) hTn_le (by norm_num)
    rwa [Real.mul_rpow hc₂.le (by positivity)] at h1
  refine ⟨T n, hTn_ge, ?_⟩
  calc
    (c / c₂ ^ ((1 : ℝ) / 100)) * ((T n).val.1 : ℝ) ^ ((1 : ℝ) / 100)
      ≤ (c / c₂ ^ ((1 : ℝ) / 100)) * (c₂ ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = c * (n : ℝ) ^ ((1 : ℝ) / 100) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hc₂ _)]
    _ ≤ ((T n).val.2.directedCliqueNum : ℝ) := hbounds.2.2

/-- The canonical transitive tournament family `Digraph.linearOrderTournamentFinDigraph` is
computable in polynomial time from unary `n`. -/
theorem computableInPolyTime_linearOrderTournamentFinDigraph :
    ComputableInPolyTime unaryUnit Digraph.encodeTournamentFinDigraph
      Digraph.linearOrderTournamentFinDigraph := by
  have hid := computableInPolyTime_id unaryUnit
  let enc := encodeProdList unaryUnit unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hbody := plt (pdiv hidx hn) (pmod hidx hn)
  refine ((pmul hid hid).build_bool_list hbody).of_encode_eq fun n ↦ ?_
  refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
  · rw [Digraph.length_encodeTournamentFinDigraph, Digraph.linearOrderTournamentFinDigraph_def]
    simp
  · have hidx_lt : idx < n * n := by
      rw [Digraph.length_encodeTournamentFinDigraph,
        Digraph.linearOrderTournamentFinDigraph_def] at h1
      exact h1
    have hn_pos : 0 < n := by
      cases n with
      | zero => simp at hidx_lt
      | succ m => exact Nat.succ_pos m
    have hi_lt : idx / n < n := Nat.div_lt_of_lt_mul hidx_lt
    have hj_lt : idx % n < n := Nat.mod_lt _ hn_pos
    have hdm : (idx / n) * n + idx % n = idx := by rw [mul_comm, Nat.div_add_mod]
    have hget := Digraph.encodeFinDigraph_getElem (Digraph.linearOrderTournamentFinDigraph n).val
      ⟨idx / n, hi_lt⟩ ⟨idx % n, hj_lt⟩
    have helem : (Digraph.encodeTournamentFinDigraph
        (Digraph.linearOrderTournamentFinDigraph n))[idx]'h1 =
        (Digraph.encodeFinDigraph (Digraph.linearOrderTournamentFinDigraph n).val)[
          (⟨idx / n, hi_lt⟩ : Fin (Digraph.linearOrderTournamentFinDigraph n).val.1).val *
            (Digraph.linearOrderTournamentFinDigraph n).val.1 +
          (⟨idx % n, hj_lt⟩ : Fin (Digraph.linearOrderTournamentFinDigraph n).val.1).val]'(
            Digraph.encodeFinDigraph_index_lt (Digraph.linearOrderTournamentFinDigraph n).val
              ⟨idx / n, hi_lt⟩ ⟨idx % n, hj_lt⟩) := by
      simp only [Digraph.encodeTournamentFinDigraph_def]
      congr 1; exact hdm.symm
    rw [helem, hget]
    apply Bool.eq_iff_iff.mpr
    let _ := Classical.decRel (Digraph.linearOrderTournamentFinDigraph n).val.2.Adj
    rw [decide_eq_true_iff]
    simp only [Digraph.linearOrderTournamentFinDigraph_def, Digraph.ofLinearOrder_adj,
      Fin.lt_def, List.getElem_map, List.getElem_range, id_eq, decide_eq_true_eq]

/-- Non-tautology witness for `ExplicitTournamentPolyDirectedCliqueConjecture`:
`Digraph.linearOrderTournamentFinDigraph` is polynomial-time constructible of exact vertex count
`n`, yet fails the `Ω(n ^ (1 / 100))` directed-clique lower bound. -/
theorem linearOrderTournamentFinDigraph_not_poly_lowerBound :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      (((Digraph.linearOrderTournamentFinDigraph n).val.2.directedCliqueNum : ℝ) <
        c * (n : ℝ) ^ ((1 : ℝ) / 100)) := by
  intro c hc N₀
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 : ℝ) / c)
  let n := max N₀ (max 1 m) ^ 100
  have hn_pos : 0 < n := by
    dsimp only [n]
    positivity
  have hN₀n : N₀ ≤ n := by
    have h1 : N₀ ≤ max N₀ (max 1 m) := le_max_left _ _
    have h2 : max N₀ (max 1 m) ≤ max N₀ (max 1 m) ^ 100 :=
      Nat.le_self_pow (by decide : 100 ≠ 0) _
    exact h1.trans h2
  refine ⟨n, hN₀n, ?_⟩
  rw [Digraph.directedCliqueNum_linearOrderTournamentFinDigraph_pos hn_pos]
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 100) = (max N₀ (max 1 m) : ℝ) := by
    have hcast : (n : ℝ) = ((max N₀ (max 1 m) : ℝ) ^ (100 : ℕ)) := by
      dsimp only [n]; push_cast; rfl
    rw [hcast, ← Real.rpow_natCast (max N₀ (max 1 m) : ℝ) 100,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have h1c : (1 : ℝ) / c < (max N₀ (max 1 m) : ℝ) :=
    hm.trans_le (by exact_mod_cast (le_max_right 1 m).trans (le_max_right _ _))
  calc
    ((1 : ℕ) : ℝ) = 1 := by norm_num
    _ = c * ((1 : ℝ) / c) := by field_simp [ne_of_gt hc]
    _ < c * (max N₀ (max 1 m) : ℝ) := mul_lt_mul_of_pos_left h1c hc
    _ = c * (n : ℝ) ^ ((1 : ℝ) / 100) := by rw [hrpow]

/-- Non-vacuity and sanity bounds for `TournamentPolyDirectedCliqueConjecture`:
every finite tournament `T` satisfies `(T.1.2.directedCliqueNum : ℝ) ≤ (T.1.1 : ℝ) ^ (1 : ℝ)`,
while `Digraph.cycTournamentFinThreeInst` satisfies
`(3 : ℝ) ^ ((1 : ℝ) / 100) ≤ (Digraph.cycTournamentFinThreeInst.1.2.directedCliqueNum : ℝ)`. -/
theorem directedCliqueNum_rpow_witnesses :
    (∀ T : Digraph.TournamentFinDigraph,
      (T.val.2.directedCliqueNum : ℝ) ≤ (T.val.1 : ℝ) ^ (1 : ℝ)) ∧
    (3 : ℝ) ^ ((1 : ℝ) / 100) ≤
        (Digraph.cycTournamentFinThreeInst.val.2.directedCliqueNum : ℝ) := by
  refine ⟨fun T ↦ ?_, ?_⟩
  · have hle : T.val.2.directedCliqueNum ≤ T.val.1 := by
      simpa [Nat.card_fin] using T.val.2.directedCliqueNum_le_natCard
    rw [Real.rpow_one]
    exact_mod_cast hle
  · rw [Digraph.cycTournamentFinThreeInst_def, Digraph.directedCliqueNum_cycTournamentFinThree]
    have h1 : (3 : ℝ) ^ ((1 : ℝ) / 100) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (3 : ℝ) ^ ((1 : ℝ) / 2) < ((2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact h1.trans h2.le

end Computability
