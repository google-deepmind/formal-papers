module

public import PaperLib.Combinatorics.Digraph.DirectedClique
public import PaperLib.Computability.Complexity.Sigma2QBF.Basic

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Directed Clique Languages, Binary Encodings, and Polynomial-Time Recognition

Develops the foundational complexity-theoretic carriers, encodings, non-vacuity witnesses, and
deterministic polynomial-time recognizers (`InP`) for directed clique decision problems over
multi-stack Turing machines (`Turing.FinTM2`):

1. **Tournament finite-digraph carrier and binary encoding**:
   `Digraph.TournamentFinDigraph`, `Digraph.TournamentFinDigraph.ext`,
   `Digraph.encodeTournamentFinDigraph`, length/injectivity APIs, and canonical boundary
   witnesses (`emptyTournamentFinDigraph`, `linearOrderTournamentFinDigraph`,
   `cycTournamentFinThreeInst`).
2. **Directed clique decision languages and non-vacuity**:
   variable-threshold `Computability.directedCliqueLanguage` (with `IsLoopless` and `0 < t` guards),
   fixed-threshold `Computability.fixedDirectedCliqueLanguage`, tournament variants
   `Computability.tournamentCliqueLanguage`, `Computability.fixedTournamentCliqueLanguage`, and
   `Computability.tournamentFinDigraphCliqueLanguage`, canonical encodings
   (`encodeDirectedClique`, `encodeTournamentClique`) with injectivity, and explicit yes/no
   witnesses.
3. **Deterministic polynomial-time recognizers (`InP`)**:
   polynomial-time extractors, `isLooplessFinDigraphLanguage_inP`,
   `isTournamentFinDigraphLanguage_inP`, and unconditional $\mathrm{P}$-membership of `t = 1`
   directed clique recognition (`fixedDirectedCliqueLanguage_one_inP` and
   `fixedTournamentCliqueLanguage_one_inP`) via bounded unary Boolean matrix squaring of
   Savitch's middle-step reachability predicate (`Digraph.savitchDec`).

## Main declarations

- `Digraph.TournamentFinDigraph`, `Digraph.encodeTournamentFinDigraph`,
  `Digraph.emptyTournamentFinDigraph`, `Digraph.cycTournamentFinThreeInst`,
  `Digraph.linearOrderTournamentFinDigraph`.
- `Computability.DirectedCliqueInstance`, `Computability.encodeDirectedClique`,
  `Computability.directedCliqueLanguage`, `Computability.fixedDirectedCliqueLanguage`,
  `Computability.TournamentCliqueInstance`, `Computability.encodeTournamentClique`,
  `Computability.tournamentCliqueLanguage`, `Computability.fixedTournamentCliqueLanguage`,
  `Computability.tournamentFinDigraphCliqueLanguage`.
- `Computability.isLooplessFinDigraphLanguage`, `Computability.isLooplessFinDigraphLanguage_inP`,
  `Computability.isTournamentFinDigraphLanguage`,
  `Computability.isTournamentFinDigraphLanguage_inP`,
  `Computability.fixedDirectedCliqueLanguage_one_inP`,
  `Computability.fixedTournamentCliqueLanguage_one_inP`.

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Tournament Finite-Digraph Carrier, Encoding, and Witnesses -/

namespace Digraph

/-- Canonical subtype carrier of finite tournaments on `Fin n`, packaged as subtypes of
`Digraph.FinDigraph`. -/
abbrev TournamentFinDigraph : Type := {I : FinDigraph // I.2.IsTournament}

/-- Extensionality for `Digraph.TournamentFinDigraph`. -/
@[ext] theorem TournamentFinDigraph.ext {T₁ T₂ : TournamentFinDigraph} (h : T₁.val = T₂.val) :
    T₁ = T₂ := Subtype.ext h

/-- Canonical row-major $n \times n$ binary adjacency-matrix encoding on
`Digraph.TournamentFinDigraph`, inherited from `Digraph.encodeFinDigraph`. -/
noncomputable def encodeTournamentFinDigraph (T : TournamentFinDigraph) : List Bool :=
  encodeFinDigraph T.val

/-- Definitional unfolding of `Digraph.encodeTournamentFinDigraph`. -/
lemma encodeTournamentFinDigraph_def (T : TournamentFinDigraph) :
    encodeTournamentFinDigraph T = encodeFinDigraph T.val := rfl

/-- Exact length `T.1.1 * T.1.1` of `Digraph.encodeTournamentFinDigraph T`. -/
@[simp, grind =] lemma length_encodeTournamentFinDigraph (T : TournamentFinDigraph) :
    (encodeTournamentFinDigraph T).length = T.val.1 * T.val.1 := length_encodeFinDigraph T.val

/-- `Digraph.encodeTournamentFinDigraph` is injective on `TournamentFinDigraph`. -/
theorem encodeTournamentFinDigraph_injective :
    Function.Injective encodeTournamentFinDigraph :=
  fun _ _ h ↦ Subtype.ext (encodeFinDigraph_injective h)

/-- The empty digraph `(⊥ : Digraph (Fin 0))` on `Fin 0` is a tournament. -/
theorem isTournament_bot_fin_zero : (⊥ : Digraph (Fin 0)).IsTournament :=
  isTournament_iff_isLoopless_and_forall_ne.mpr ⟨isLoopless_bot, fun u _ _ ↦ Fin.elim0 u⟩

/-- The canonical empty tournament on `Fin 0` in `TournamentFinDigraph`. -/
def emptyTournamentFinDigraph : TournamentFinDigraph :=
  ⟨⟨0, ⊥⟩, isTournament_bot_fin_zero⟩

/-- Definitional unfolding of `Digraph.emptyTournamentFinDigraph`. -/
lemma emptyTournamentFinDigraph_def :
    emptyTournamentFinDigraph = ⟨⟨0, ⊥⟩, isTournament_bot_fin_zero⟩ := rfl

/-- The canonical cyclic `3`-tournament `cycTournamentFinThree` packaged in `TournamentFinDigraph`.
-/
def cycTournamentFinThreeInst : TournamentFinDigraph :=
  ⟨⟨3, cycTournamentFinThree⟩, isTournament_cycTournamentFinThree⟩

/-- Definitional unfolding of `Digraph.cycTournamentFinThreeInst`. -/
lemma cycTournamentFinThreeInst_def :
    cycTournamentFinThreeInst =
      ⟨⟨3, cycTournamentFinThree⟩, isTournament_cycTournamentFinThree⟩ := rfl

/-- The canonical transitive tournament on `Fin n` induced by `Fin.instLinearOrder`. -/
def linearOrderTournamentFinDigraph (n : ℕ) : TournamentFinDigraph :=
  ⟨⟨n, ofLinearOrder (inferInstance : LinearOrder (Fin n))⟩, isTournament_ofLinearOrder _⟩

/-- Definitional unfolding of `Digraph.linearOrderTournamentFinDigraph`. -/
lemma linearOrderTournamentFinDigraph_def (n : ℕ) :
    linearOrderTournamentFinDigraph n =
      ⟨⟨n, ofLinearOrder (inferInstance : LinearOrder (Fin n))⟩, isTournament_ofLinearOrder _⟩ :=
  rfl

/-- For every `0 < n`, `linearOrderTournamentFinDigraph n` has directed clique number `1`. -/
theorem directedCliqueNum_linearOrderTournamentFinDigraph_pos {n : ℕ} (hn : 0 < n) :
    (linearOrderTournamentFinDigraph n).val.2.directedCliqueNum = 1 := by
  dsimp only [linearOrderTournamentFinDigraph]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact directedCliqueNum_ofLinearOrder _

end Digraph

/-! ### Section 2: Directed Clique Decision Languages, Encodings, and Non-Vacuity Witnesses -/

namespace Computability

/-- Canonical instance carrier `(I, t)` for variable-threshold directed clique recognition. -/
abbrev DirectedCliqueInstance : Type := Digraph.FinDigraph × ℕ

/-- Canonical finite-alphabet encoding of `DirectedCliqueInstance`, pairing
`Digraph.encodeFinDigraph` with unary `unaryUnit`. -/
noncomputable def encodeDirectedClique : DirectedCliqueInstance → List (Bool ⊕ Unit) :=
  encodeProdList Digraph.encodeFinDigraph unaryUnit

/-- Definitional unfolding of `Computability.encodeDirectedClique`. -/
lemma encodeDirectedClique_def (I : DirectedCliqueInstance) :
    encodeDirectedClique I = encodeProdList Digraph.encodeFinDigraph unaryUnit I := rfl

/-- Evaluation of `Computability.encodeDirectedClique` on a pair `(G, t)`. -/
@[simp, grind =] lemma encodeDirectedClique_apply (G : Digraph.FinDigraph) (t : ℕ) :
    encodeDirectedClique (G, t) =
      (Digraph.encodeFinDigraph G).map Sum.inl ++ (unaryUnit t).map Sum.inr :=
  encodeProdList_apply Digraph.encodeFinDigraph unaryUnit G t

/-- Exact length `I.1.1 * I.1.1 + I.2` of `encodeDirectedClique I`. -/
@[simp, grind =] lemma length_encodeDirectedClique (I : DirectedCliqueInstance) :
    (encodeDirectedClique I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeDirectedClique]

private lemma encodeProdList_left_filterMap {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (a : α) (b : β) :
    (encodeProdList ea eb (a, b)).filterMap (fun | .inl x => some x | .inr _ => none) = ea a := by
  simp [encodeProdList_apply, List.filterMap_append, List.filterMap_map]

private lemma encodeProdList_right_filterMap {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (a : α) (b : β) :
    (encodeProdList ea eb (a, b)).filterMap (fun | .inl _ => none | .inr y => some y) = eb b := by
  simp [encodeProdList_apply, List.filterMap_append, List.filterMap_map]

/-- `Computability.encodeDirectedClique` is injective on `DirectedCliqueInstance`. -/
theorem encodeDirectedClique_injective : Function.Injective encodeDirectedClique := by
  rintro ⟨G₁, t₁⟩ ⟨G₂, t₂⟩ heq
  have hG : Digraph.encodeFinDigraph G₁ = Digraph.encodeFinDigraph G₂ := by
    simpa [encodeProdList_left_filterMap] using
      congrArg (List.filterMap fun | .inl x => some x | .inr _ => none) heq
  have ht : unaryUnit t₁ = unaryUnit t₂ := by
    simpa [encodeProdList_right_filterMap] using
      congrArg (List.filterMap fun | .inl _ => none | .inr y => some y) heq
  have ht_eq : t₁ = t₂ := by
    simpa [length_unaryUnit] using congrArg List.length ht
  exact Prod.ext (Digraph.encodeFinDigraph_injective hG) ht_eq

/-- Canonical variable-threshold directed clique language: pairs `(⟨n, D⟩, t)` with `D`
loopless, `0 < t`, and `D.directedCliqueNum ≤ t`. -/
def directedCliqueLanguage : Set DirectedCliqueInstance :=
  {I | I.1.2.IsLoopless ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2}

/-- Definitional unfolding of `Computability.directedCliqueLanguage`. -/
lemma directedCliqueLanguage_def :
    directedCliqueLanguage =
      {I : DirectedCliqueInstance | I.1.2.IsLoopless ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2} :=
  rfl

/-- Membership characterization for `Computability.directedCliqueLanguage`. -/
@[simp, grind =] lemma mem_directedCliqueLanguage_iff {I : DirectedCliqueInstance} :
    I ∈ directedCliqueLanguage ↔
      I.1.2.IsLoopless ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2 := Iff.rfl

/-- Fixed-threshold directed clique language for `t : ℕ`: loopless finite digraphs `I = ⟨n, D⟩`
satisfying `0 < t` and `D.directedCliqueNum ≤ t`. -/
def fixedDirectedCliqueLanguage (t : ℕ) : Set Digraph.FinDigraph :=
  {I | I.2.IsLoopless ∧ 0 < t ∧ I.2.directedCliqueNum ≤ t}

/-- Definitional unfolding of `Computability.fixedDirectedCliqueLanguage`. -/
lemma fixedDirectedCliqueLanguage_def (t : ℕ) :
    fixedDirectedCliqueLanguage t =
      {I : Digraph.FinDigraph | I.2.IsLoopless ∧ 0 < t ∧ I.2.directedCliqueNum ≤ t} := rfl

/-- Membership characterization for `Computability.fixedDirectedCliqueLanguage`. -/
@[simp, grind =] lemma mem_fixedDirectedCliqueLanguage_iff {t : ℕ} {I : Digraph.FinDigraph} :
    I ∈ fixedDirectedCliqueLanguage t ↔ I.2.IsLoopless ∧ 0 < t ∧ I.2.directedCliqueNum ≤ t :=
  Iff.rfl

/-- At `t = 0`, `fixedDirectedCliqueLanguage 0` is empty. -/
theorem fixedDirectedCliqueLanguage_zero_eq_empty : fixedDirectedCliqueLanguage 0 = ∅ := by
  ext I; simp

/-- Canonical instance carrier `(T, t)` for variable-threshold tournament clique recognition. -/
abbrev TournamentCliqueInstance : Type := Digraph.TournamentFinDigraph × ℕ

/-- Canonical finite-alphabet encoding of `TournamentCliqueInstance`, pairing
`Digraph.encodeTournamentFinDigraph` with unary `unaryUnit`. -/
noncomputable def encodeTournamentClique : TournamentCliqueInstance → List (Bool ⊕ Unit) :=
  encodeProdList Digraph.encodeTournamentFinDigraph unaryUnit

/-- Definitional unfolding of `Computability.encodeTournamentClique`. -/
lemma encodeTournamentClique_def (I : TournamentCliqueInstance) :
    encodeTournamentClique I =
      encodeProdList Digraph.encodeTournamentFinDigraph unaryUnit I := rfl

/-- Evaluation of `Computability.encodeTournamentClique` on a pair `(T, t)`. -/
@[simp, grind =] lemma encodeTournamentClique_apply (T : Digraph.TournamentFinDigraph) (t : ℕ) :
    encodeTournamentClique (T, t) =
      (Digraph.encodeTournamentFinDigraph T).map Sum.inl ++ (unaryUnit t).map Sum.inr :=
  encodeProdList_apply Digraph.encodeTournamentFinDigraph unaryUnit T t

/-- Exact length `T.1.1 * T.1.1 + t` of `encodeTournamentClique (T, t)`. -/
@[simp, grind =] lemma length_encodeTournamentClique (I : TournamentCliqueInstance) :
    (encodeTournamentClique I).length = I.1.val.1 * I.1.val.1 + I.2 := by
  simp [encodeTournamentClique]

/-- `Computability.encodeTournamentClique` is injective on `TournamentCliqueInstance`. -/
theorem encodeTournamentClique_injective : Function.Injective encodeTournamentClique := by
  rintro ⟨T₁, t₁⟩ ⟨T₂, t₂⟩ heq
  have hT : Digraph.encodeTournamentFinDigraph T₁ = Digraph.encodeTournamentFinDigraph T₂ := by
    simpa [encodeProdList_left_filterMap] using
      congrArg (List.filterMap fun | .inl x => some x | .inr _ => none) heq
  have ht : unaryUnit t₁ = unaryUnit t₂ := by
    simpa [encodeProdList_right_filterMap] using
      congrArg (List.filterMap fun | .inl _ => none | .inr y => some y) heq
  have ht_eq : t₁ = t₂ := by
    simpa [length_unaryUnit] using congrArg List.length ht
  exact Prod.ext (Digraph.encodeTournamentFinDigraph_injective hT) ht_eq

/-- Canonical variable-threshold tournament clique language: pairs `(T, t)` with `0 < t` and
`T.1.2.directedCliqueNum ≤ t`. -/
def tournamentCliqueLanguage : Set TournamentCliqueInstance :=
  {I | 0 < I.2 ∧ I.1.val.2.directedCliqueNum ≤ I.2}

/-- Definitional unfolding of `Computability.tournamentCliqueLanguage`. -/
lemma tournamentCliqueLanguage_def :
    tournamentCliqueLanguage =
      {I : TournamentCliqueInstance | 0 < I.2 ∧ I.1.val.2.directedCliqueNum ≤ I.2} := rfl

/-- Membership characterization for `Computability.tournamentCliqueLanguage`. -/
@[simp, grind =] lemma mem_tournamentCliqueLanguage_iff {I : TournamentCliqueInstance} :
    I ∈ tournamentCliqueLanguage ↔ 0 < I.2 ∧ I.1.val.2.directedCliqueNum ≤ I.2 := Iff.rfl

/-- Fixed-threshold tournament clique language for `t : ℕ`: finite tournaments `T` satisfying
`0 < t` and `T.1.2.directedCliqueNum ≤ t`. -/
def fixedTournamentCliqueLanguage (t : ℕ) : Set Digraph.TournamentFinDigraph :=
  {T | 0 < t ∧ T.val.2.directedCliqueNum ≤ t}

/-- Definitional unfolding of `Computability.fixedTournamentCliqueLanguage`. -/
lemma fixedTournamentCliqueLanguage_def (t : ℕ) :
    fixedTournamentCliqueLanguage t =
      {T : Digraph.TournamentFinDigraph | 0 < t ∧ T.val.2.directedCliqueNum ≤ t} := rfl

/-- Membership characterization for `Computability.fixedTournamentCliqueLanguage`. -/
@[simp, grind =] lemma mem_fixedTournamentCliqueLanguage_iff {t : ℕ}
    {T : Digraph.TournamentFinDigraph} :
    T ∈ fixedTournamentCliqueLanguage t ↔ 0 < t ∧ T.val.2.directedCliqueNum ≤ t := Iff.rfl

/-- At `t = 0`, `fixedTournamentCliqueLanguage 0` is empty. -/
theorem fixedTournamentCliqueLanguage_zero_eq_empty : fixedTournamentCliqueLanguage 0 = ∅ := by
  ext T; simp

/-- Variable-threshold tournament clique language embedded in `DirectedCliqueInstance`: pairs
`(⟨n, D⟩, t)` where `D` is a tournament, `0 < t`, and `D.directedCliqueNum ≤ t`. -/
def tournamentFinDigraphCliqueLanguage : Set DirectedCliqueInstance :=
  {I | I.1.2.IsTournament ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2}

/-- Definitional unfolding of `Computability.tournamentFinDigraphCliqueLanguage`. -/
lemma tournamentFinDigraphCliqueLanguage_def :
    tournamentFinDigraphCliqueLanguage =
      {I : DirectedCliqueInstance |
        I.1.2.IsTournament ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2} := rfl

/-- Membership characterization for `Computability.tournamentFinDigraphCliqueLanguage`. -/
@[simp, grind =] lemma mem_tournamentFinDigraphCliqueLanguage_iff {I : DirectedCliqueInstance} :
    I ∈ tournamentFinDigraphCliqueLanguage ↔
      I.1.2.IsTournament ∧ 0 < I.2 ∧ I.1.2.directedCliqueNum ≤ I.2 := Iff.rfl

/-- `tournamentFinDigraphCliqueLanguage` equals `directedCliqueLanguage ∩ {I | I.1.2.IsTournament}`.
-/
theorem tournamentFinDigraphCliqueLanguage_eq_inter :
    tournamentFinDigraphCliqueLanguage =
      directedCliqueLanguage ∩ {I : DirectedCliqueInstance | I.1.2.IsTournament} := by
  ext I
  simp only [mem_tournamentFinDigraphCliqueLanguage_iff, Set.mem_inter_iff,
    mem_directedCliqueLanguage_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hT, hpos, hle⟩ ↦ ⟨⟨hT.isLoopless, hpos, hle⟩, hT⟩,
    fun ⟨⟨_, hpos, hle⟩, hT⟩ ↦ ⟨hT, hpos, hle⟩⟩

/-- Non-vacuity and boundary witnesses for `directedCliqueLanguage`,
`fixedDirectedCliqueLanguage 1`, `tournamentCliqueLanguage`, `fixedTournamentCliqueLanguage 1`,
and `tournamentFinDigraphCliqueLanguage`. -/
theorem exists_directedClique_language_witnesses :
    ((Digraph.linearOrderTournamentFinDigraph 3, 1) ∈ tournamentCliqueLanguage ∧
      (Digraph.cycTournamentFinThreeInst, 1) ∉ tournamentCliqueLanguage ∧
      (Digraph.cycTournamentFinThreeInst, 2) ∈ tournamentCliqueLanguage ∧
      (Digraph.emptyTournamentFinDigraph, 0) ∉ tournamentCliqueLanguage) ∧
    (Digraph.linearOrderTournamentFinDigraph 3 ∈ fixedTournamentCliqueLanguage 1 ∧
      Digraph.cycTournamentFinThreeInst ∉ fixedTournamentCliqueLanguage 1) ∧
    ((Digraph.linearOrderTournamentFinDigraph 3).val ∈ fixedDirectedCliqueLanguage 1 ∧
      Digraph.cycTournamentFinThreeInst.val ∉ fixedDirectedCliqueLanguage 1 ∧
      (⟨1, ⊤⟩ : Digraph.FinDigraph) ∉ fixedDirectedCliqueLanguage 1) ∧
    (((Digraph.linearOrderTournamentFinDigraph 3).val, 1) ∈ directedCliqueLanguage ∧
      (Digraph.cycTournamentFinThreeInst.val, 1) ∉ directedCliqueLanguage ∧
      ((⟨1, ⊤⟩ : Digraph.FinDigraph), 1) ∉ directedCliqueLanguage) := by
  have hlin1 : (Digraph.linearOrderTournamentFinDigraph 3).val.2.directedCliqueNum = 1 :=
    Digraph.directedCliqueNum_linearOrderTournamentFinDigraph_pos (by decide)
  have hcyc2 : Digraph.cycTournamentFinThreeInst.val.2.directedCliqueNum = 2 :=
    Digraph.directedCliqueNum_cycTournamentFinThree
  have hlinLoop : (Digraph.linearOrderTournamentFinDigraph 3).val.2.IsLoopless :=
    (Digraph.linearOrderTournamentFinDigraph 3).property.isLoopless
  have htopNotLoop : ¬ (⊤ : Digraph (Fin 1)).IsLoopless := fun h ↦ h 0 trivial
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [hlin1, hcyc2, hlinLoop, htopNotLoop]

/-- Existential non-vacuity witness for `directedCliqueLanguage`. -/
theorem exists_mem_and_not_mem_directedCliqueLanguage :
    ∃ I₁ I₂ : DirectedCliqueInstance,
      I₁ ∈ directedCliqueLanguage ∧ I₂ ∉ directedCliqueLanguage :=
  ⟨_, _, exists_directedClique_language_witnesses.2.2.2.1,
    exists_directedClique_language_witnesses.2.2.2.2.1⟩

/-- Existential non-vacuity witness for `fixedDirectedCliqueLanguage 1`. -/
theorem exists_mem_and_not_mem_fixedDirectedCliqueLanguage_one :
    ∃ I₁ I₂ : Digraph.FinDigraph,
      I₁ ∈ fixedDirectedCliqueLanguage 1 ∧ I₂ ∉ fixedDirectedCliqueLanguage 1 :=
  ⟨_, _, exists_directedClique_language_witnesses.2.2.1.1,
    exists_directedClique_language_witnesses.2.2.1.2.1⟩

/-- Existential non-vacuity witness for `tournamentCliqueLanguage`. -/
theorem exists_mem_and_not_mem_tournamentCliqueLanguage :
    ∃ I₁ I₂ : TournamentCliqueInstance,
      I₁ ∈ tournamentCliqueLanguage ∧ I₂ ∉ tournamentCliqueLanguage :=
  ⟨_, _, exists_directedClique_language_witnesses.1.1,
    exists_directedClique_language_witnesses.1.2.1⟩

/-- Existential non-vacuity witness for `fixedTournamentCliqueLanguage 1`. -/
theorem exists_mem_and_not_mem_fixedTournamentCliqueLanguage_one :
    ∃ T₁ T₂ : Digraph.TournamentFinDigraph,
      T₁ ∈ fixedTournamentCliqueLanguage 1 ∧ T₂ ∉ fixedTournamentCliqueLanguage 1 :=
  ⟨_, _, exists_directedClique_language_witnesses.2.1.1,
    exists_directedClique_language_witnesses.2.1.2⟩

/-- Existential non-vacuity witness for `tournamentFinDigraphCliqueLanguage`. -/
theorem exists_mem_and_not_mem_tournamentFinDigraphCliqueLanguage :
    ∃ I₁ I₂ : DirectedCliqueInstance,
      I₁ ∈ tournamentFinDigraphCliqueLanguage ∧ I₂ ∉ tournamentFinDigraphCliqueLanguage :=
  ⟨((Digraph.linearOrderTournamentFinDigraph 3).val, 1),
   (Digraph.cycTournamentFinThreeInst.val, 1),
   ⟨(Digraph.linearOrderTournamentFinDigraph 3).property, by decide,
     (Digraph.directedCliqueNum_linearOrderTournamentFinDigraph_pos (by decide)).le⟩,
   fun h ↦ by
     have h2 := h.2.2
     dsimp only [Digraph.cycTournamentFinThreeInst_def] at h2
     rw [Digraph.directedCliqueNum_cycTournamentFinThree] at h2
     omega⟩

/-! ### Section 3: Polynomial-Time Extractors, Recognizers, and `1`-DirectedClique in `P` -/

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

/-- Computing the raw binary encoding `Digraph.encodeFinDigraph` is polynomial-time computable. -/
theorem computableInPolyTime_finDigraph_bits :
    ComputableInPolyTime Digraph.encodeFinDigraph (id : List Bool → List Bool)
      Digraph.encodeFinDigraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting the vertex count `I ↦ I.1` of a `FinDigraph` in unary is polynomial-time computable.
-/
theorem computableInPolyTime_numVertices_finDigraph :
    ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length Digraph.encodeFinDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [Digraph.length_encodeFinDigraph, Nat.sqrt_eq]

/-- Coercion `Subtype.val : TournamentFinDigraph → FinDigraph` is polynomial-time computable. -/
theorem computableInPolyTime_tournamentToFinDigraph :
    ComputableInPolyTime Digraph.encodeTournamentFinDigraph Digraph.encodeFinDigraph
      (Subtype.val : Digraph.TournamentFinDigraph → Digraph.FinDigraph) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting the underlying `FinDigraph` from a `DirectedCliqueInstance` is polynomial-time
computable. -/
theorem computableInPolyTime_digraph_directedClique :
    ComputableInPolyTime encodeDirectedClique Digraph.encodeFinDigraph Prod.fst :=
  computableInPolyTime_fst Digraph.encodeFinDigraph unaryUnit

/-- Extracting the threshold `t : ℕ` from a `DirectedCliqueInstance` in unary is polynomial-time
computable. -/
theorem computableInPolyTime_target_directedClique :
    ComputableInPolyTime encodeDirectedClique unaryUnit Prod.snd :=
  computableInPolyTime_snd Digraph.encodeFinDigraph unaryUnit

/-- Extracting the vertex count `I ↦ I.1.1` from a `DirectedCliqueInstance` in unary is
polynomial-time computable. -/
theorem computableInPolyTime_numVertices_directedClique :
    ComputableInPolyTime encodeDirectedClique unaryUnit (fun I ↦ I.1.1) :=
  computableInPolyTime_digraph_directedClique.comp computableInPolyTime_numVertices_finDigraph

/-- Extracting the underlying `TournamentFinDigraph` from a `TournamentCliqueInstance` is
polynomial-time computable. -/
theorem computableInPolyTime_tournament_tournamentClique :
    ComputableInPolyTime encodeTournamentClique Digraph.encodeTournamentFinDigraph Prod.fst :=
  computableInPolyTime_fst Digraph.encodeTournamentFinDigraph unaryUnit

/-- Extracting the threshold `t : ℕ` from a `TournamentCliqueInstance` in unary is polynomial-time
computable. -/
theorem computableInPolyTime_target_tournamentClique :
    ComputableInPolyTime encodeTournamentClique unaryUnit Prod.snd :=
  computableInPolyTime_snd Digraph.encodeTournamentFinDigraph unaryUnit

/-- Extracting the vertex count `I ↦ I.1.1.1` from a `TournamentCliqueInstance` in unary is
polynomial-time computable. -/
theorem computableInPolyTime_numVertices_tournamentClique :
    ComputableInPolyTime encodeTournamentClique unaryUnit (fun I ↦ I.1.val.1) :=
  (computableInPolyTime_tournament_tournamentClique.comp
    computableInPolyTime_tournamentToFinDigraph).comp computableInPolyTime_numVertices_finDigraph

/-- Decision language of loopless finite digraphs in `Digraph.FinDigraph`. -/
def isLooplessFinDigraphLanguage : Set Digraph.FinDigraph := {I | I.2.IsLoopless}

/-- Definitional unfolding of `Computability.isLooplessFinDigraphLanguage`. -/
lemma isLooplessFinDigraphLanguage_def :
    isLooplessFinDigraphLanguage = {I : Digraph.FinDigraph | I.2.IsLoopless} := rfl

/-- Membership characterization for `Computability.isLooplessFinDigraphLanguage`. -/
@[simp, grind =] lemma mem_isLooplessFinDigraphLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ isLooplessFinDigraphLanguage ↔ I.2.IsLoopless := Iff.rfl

/-- Boolean polynomial-time decider checking looplessness of `digFn x` via diagonal bits of
`Digraph.encodeFinDigraph`. -/
noncomputable def isLooplessBits {α : Type} (digFn : α → Digraph.FinDigraph) (x : α) : Bool :=
  let I := digFn x
  let n := I.1
  let bits := Digraph.encodeFinDigraph I
  (List.range n).all fun i ↦ !(bits.getD (i * n + i) false)

/-- Soundness and completeness of `isLooplessBits`. -/
theorem isLooplessBits_eq_true_iff {α : Type} (digFn : α → Digraph.FinDigraph) (x : α) :
    isLooplessBits digFn x = true ↔ (digFn x).2.IsLoopless := by
  rw [isLooplessBits, Digraph.encodeFinDigraph_isLoopless_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩

/-- Polynomial-time computability of `isLooplessBits digFn` whenever `digFn` is polynomial-time
computable. -/
theorem computableInPolyTime_isLooplessBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {digFn : α → Digraph.FinDigraph}
    (hdig : ComputableInPolyTime ea Digraph.encodeFinDigraph digFn) :
    ComputableInPolyTime ea encodeBool (isLooplessBits digFn) := by
  let hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (digFn x).1) :=
    hdig.comp computableInPolyTime_numVertices_finDigraph
  let hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ Digraph.encodeFinDigraph (digFn x)) :=
    hdig.comp computableInPolyTime_finDigraph_bits
  let enc := encodeProdList ea unaryUnit
  have hx : ComputableInPolyTime enc ea Prod.fst := pfst
  have hi : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hbit := pgetD (hx.comp hbits) (padd (pmul hi (hx.comp hn)) hi)
  exact (hn.forall_lt hbit.not).of_eq fun _ ↦ rfl

/-- Deciding whether a finite digraph is loopless is computable in polynomial time. -/
theorem computableInPolyTime_isLoopless_finDigraph :
    ComputableInPolyTime Digraph.encodeFinDigraph encodeBool
      (fun I ↦ let _ := Classical.propDecidable I.2.IsLoopless; decide I.2.IsLoopless) := by
  refine (computableInPolyTime_isLooplessBits
    (computableInPolyTime_id Digraph.encodeFinDigraph)).of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  rw [isLooplessBits_eq_true_iff]
  dsimp only [id_eq]
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

/-- `isLooplessFinDigraphLanguage` belongs to `Computability.InP` under `Digraph.encodeFinDigraph`.
-/
theorem isLooplessFinDigraphLanguage_inP :
    InP Digraph.encodeFinDigraph isLooplessFinDigraphLanguage := by
  refine inP_iff.mpr ⟨isLooplessBits id, fun I ↦ ?_,
    computableInPolyTime_isLooplessBits (computableInPolyTime_id Digraph.encodeFinDigraph)⟩
  exact (isLooplessBits_eq_true_iff id I).symm

/-- Decision language of finite tournaments inside `Digraph.FinDigraph`. -/
def isTournamentFinDigraphLanguage : Set Digraph.FinDigraph := {I | I.2.IsTournament}

/-- Definitional unfolding of `Computability.isTournamentFinDigraphLanguage`. -/
lemma isTournamentFinDigraphLanguage_def :
    isTournamentFinDigraphLanguage = {I : Digraph.FinDigraph | I.2.IsTournament} := rfl

/-- Membership characterization for `Computability.isTournamentFinDigraphLanguage`. -/
@[simp, grind =] lemma mem_isTournamentFinDigraphLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ isTournamentFinDigraphLanguage ↔ I.2.IsTournament := Iff.rfl

private noncomputable def isTournamentDecider (I : Digraph.FinDigraph) : Bool :=
  let n := I.1
  let bits := Digraph.encodeFinDigraph I
  isLooplessBits id I &&
    (List.range n).all fun i ↦ (List.range n).all fun j ↦
      decide (i = j) || (bits.getD (i * n + j) false == !(bits.getD (j * n + i) false))

private lemma isTournamentDecider_eq_true_iff (I : Digraph.FinDigraph) :
    isTournamentDecider I = true ↔ I.2.IsTournament := by
  rw [isTournamentDecider, Bool.and_eq_true, isLooplessBits_eq_true_iff,
    Digraph.encodeFinDigraph_isTournament_iff, Digraph.encodeFinDigraph_isLoopless_iff]
  simp only [id_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨hloop, hdich⟩
    refine ⟨hloop, fun i j hne ↦ ?_⟩
    rcases hdich i.val i.isLt j.val j.isLt with heq | hbool
    · exact (hne (Fin.ext heq)).elim
    · exact hbool
  · rintro ⟨hloop, hdich⟩
    refine ⟨hloop, fun i hi j hj ↦ ?_⟩
    by_cases hij : i = j
    · exact .inl hij
    · exact .inr (hdich (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.ext_iff.not.mpr hij))

private lemma computableInPolyTime_isTournamentDecider :
    ComputableInPolyTime Digraph.encodeFinDigraph encodeBool isTournamentDecider := by
  have hloop :=
    computableInPolyTime_isLooplessBits (computableInPolyTime_id Digraph.encodeFinDigraph)
  have hn := computableInPolyTime_numVertices_finDigraph
  have hbits := computableInPolyTime_finDigraph_bits
  let enc1 := encodeProdList Digraph.encodeFinDigraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI2 : ComputableInPolyTime enc2 Digraph.encodeFinDigraph
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.2) := psnd
  have hn2 := hI2.comp hn
  have hbits2 := hI2.comp hbits
  have hij := pgetD hbits2 (padd (pmul hi2 hn2) hj2)
  have hji := pgetD hbits2 (padd (pmul hj2 hn2) hi2)
  have hbody := (peq hi2 hj2).or (hij.beq_bool hji.not)
  have hall2 := (pfst.comp hn).forall_lt hbody
  exact (hloop.and (hn.forall_lt hall2)).of_eq fun _ ↦ rfl

/-- Deciding whether a finite digraph is a tournament is computable in polynomial time. -/
theorem computableInPolyTime_isTournament_finDigraph :
    ComputableInPolyTime Digraph.encodeFinDigraph encodeBool
      (fun I ↦ let _ := Classical.propDecidable I.2.IsTournament; decide I.2.IsTournament) := by
  refine computableInPolyTime_isTournamentDecider.of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  rw [isTournamentDecider_eq_true_iff]
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm

/-- `isTournamentFinDigraphLanguage` belongs to `Computability.InP` under
`Digraph.encodeFinDigraph`. -/
theorem isTournamentFinDigraphLanguage_inP :
    InP Digraph.encodeFinDigraph isTournamentFinDigraphLanguage :=
  inP_iff.mpr ⟨isTournamentDecider, fun I ↦ (isTournamentDecider_eq_true_iff I).symm,
    computableInPolyTime_isTournamentDecider⟩

private noncomputable def savitchInit (I : Digraph.FinDigraph) : List Bool :=
  (List.range (I.1 * I.1)).map fun idx ↦
    decide (idx / I.1 = idx % I.1) || (Digraph.encodeFinDigraph I).getD idx false

private noncomputable def savitchSquareStep (p : (Digraph.FinDigraph × ℕ) × List Bool) :
    List Bool :=
  let n := p.1.1.1
  let st := p.2
  (List.range (n * n)).map fun idx ↦
    let u := idx / n
    let v := idx % n
    (List.range n).any fun w ↦ st.getD (u * n + w) false && st.getD (w * n + v) false

private noncomputable def savitchRun (I : Digraph.FinDigraph) (k : ℕ) : List Bool :=
  iterUnary savitchSquareStep savitchInit I k

private lemma length_savitchRun (I : Digraph.FinDigraph) (k : ℕ) :
    (savitchRun I k).length = I.1 * I.1 := by
  cases k <;> simp [savitchRun, savitchInit, savitchSquareStep]

private lemma idx_div_mul_mod {n u v : ℕ} (hv : v < n) :
    (u * n + v) / n = u ∧ (u * n + v) % n = v := by
  have hn : 0 < n := Nat.zero_lt_of_lt hv
  rw [mul_comm u n]
  exact ⟨Nat.mul_add_div hn u v |>.trans (by simp [Nat.div_eq_of_lt hv]),
    Nat.mul_add_mod n u v |>.trans (Nat.mod_eq_of_lt hv)⟩

private lemma getD_savitchRun_eq_savitchDec (I : Digraph.FinDigraph) [DecidableRel I.2.Adj] :
    ∀ (k : ℕ) (u v : Fin I.1),
      (savitchRun I k).getD (u.val * I.1 + v.val) false = I.2.savitchDec k u v
  | 0, u, v => by
    have hlt : u.val * I.1 + v.val < I.1 * I.1 := by
      simpa [Digraph.length_encodeFinDigraph] using Digraph.encodeFinDigraph_index_lt I u v
    have hdm := idx_div_mul_mod v.isLt (u := u.val)
    rw [savitchRun, iterUnary_zero, savitchInit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map,
      List.getElem_range, hdm.1, hdm.2]
    rw [Digraph.savitchDec_def, Relation.savitchDec_zero]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Digraph.encodeFinDigraph_getD_eq_true_iff,
      Fin.ext_iff]
  | k + 1, u, v => by
    have ih := getD_savitchRun_eq_savitchDec I k
    have hlt : u.val * I.1 + v.val < I.1 * I.1 := by
      simpa [Digraph.length_encodeFinDigraph] using Digraph.encodeFinDigraph_index_lt I u v
    have hdm := idx_div_mul_mod v.isLt (u := u.val)
    rw [savitchRun, iterUnary_succ, savitchSquareStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_map,
      List.getElem_range]
    dsimp only
    rw [hdm.1, hdm.2]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, Digraph.savitchDec_eq_true_iff, Digraph.savitchReach_iff,
      Relation.savitchReach_succ]
    constructor
    · rintro ⟨w, hw, hbool⟩
      have hw' : w < I.1 := List.mem_range.mp hw
      rw [Bool.and_eq_true] at hbool
      change (savitchRun I k).getD (u.val * I.1 + w) false = true ∧
        (savitchRun I k).getD (w * I.1 + v.val) false = true at hbool
      rw [ih u ⟨w, hw'⟩, ih ⟨w, hw'⟩ v, Digraph.savitchDec_eq_true_iff,
        Digraph.savitchDec_eq_true_iff] at hbool
      exact ⟨⟨w, hw'⟩, hbool.1, hbool.2⟩
    · rintro ⟨w, huw, hwv⟩
      refine ⟨w.val, List.mem_range.mpr w.isLt, ?_⟩
      rw [Bool.and_eq_true]
      change (savitchRun I k).getD (u.val * I.1 + w.val) false = true ∧
        (savitchRun I k).getD (w.val * I.1 + v.val) false = true
      rw [ih u w, ih w v, Digraph.savitchDec_eq_true_iff, Digraph.savitchDec_eq_true_iff]
      exact ⟨huw, hwv⟩

private noncomputable def isAcyclicDecider (I : Digraph.FinDigraph) : Bool :=
  let n := I.1
  let reach := savitchRun I n
  (List.range n).all fun u ↦ (List.range n).all fun v ↦
    !((Digraph.encodeFinDigraph I).getD (u * n + v) false && reach.getD (v * n + u) false)

private lemma isAcyclicDecider_eq_true_iff (I : Digraph.FinDigraph) :
    isAcyclicDecider I = true ↔ I.2.IsAcyclic := by
  let _ := Classical.decRel I.2.Adj
  simp only [isAcyclicDecider, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · intro h u huu
    obtain ⟨v, huv, hvu⟩ := Relation.TransGen.head'_iff.mp huu
    have hk : Fintype.card (Fin I.1) ≤ 2 ^ I.1 + 1 := by
      rw [Fintype.card_fin]
      exact Nat.lt_two_pow_self.le.trans (Nat.le_succ _)
    have hreach : I.2.SavitchReach I.1 v u :=
      (I.2.savitchReach_iff_reflTransGen_of_card_le hk v u).mpr hvu
    have hbit1 : (Digraph.encodeFinDigraph I).getD (u.val * I.1 + v.val) false = true :=
      (Digraph.encodeFinDigraph_getD_eq_true_iff I u v).mpr huv
    have hbit2 : (savitchRun I I.1).getD (v.val * I.1 + u.val) false = true := by
      rw [getD_savitchRun_eq_savitchDec, Digraph.savitchDec_eq_true_iff]
      exact hreach
    rcases h u.val u.isLt v.val v.isLt with h1 | h2
    · exact Bool.noConfusion (hbit1.symm.trans h1)
    · exact Bool.noConfusion (hbit2.symm.trans h2)
  · intro hacyc u hu v hv
    have hk : Fintype.card (Fin I.1) ≤ 2 ^ I.1 + 1 := by
      rw [Fintype.card_fin]
      exact Nat.lt_two_pow_self.le.trans (Nat.le_succ _)
    by_cases hadj : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · right
      rw [getD_savitchRun_eq_savitchDec I I.1 ⟨v, hv⟩ ⟨u, hu⟩, Bool.eq_false_iff]
      intro hsat
      rw [Digraph.savitchDec_eq_true_iff, I.2.savitchReach_iff_reflTransGen_of_card_le hk] at hsat
      exact hacyc ⟨u, hu⟩ (Relation.TransGen.head'_iff.mpr ⟨⟨v, hv⟩, hadj, hsat⟩)
    · left
      exact Bool.eq_false_iff.mpr
        (mt (Digraph.encodeFinDigraph_getD_eq_true_iff I ⟨u, hu⟩ ⟨v, hv⟩).mp hadj)

private lemma computableInPolyTime_savitchRun :
    ComputableInPolyTime Digraph.encodeFinDigraph (id : List Bool → List Bool)
      (fun I ↦ savitchRun I I.1) := by
  have hn := computableInPolyTime_numVertices_finDigraph
  have hbits := computableInPolyTime_finDigraph_bits
  let encIdx := encodeProdList Digraph.encodeFinDigraph unaryUnit
  have hInitBody : ComputableInPolyTime encIdx encodeBool fun p : Digraph.FinDigraph × ℕ ↦
      decide (p.2 / p.1.1 = p.2 % p.1.1) || (Digraph.encodeFinDigraph p.1).getD p.2 false := by
    have hI : ComputableInPolyTime encIdx Digraph.encodeFinDigraph Prod.fst := pfst
    have hidx : ComputableInPolyTime encIdx unaryUnit Prod.snd := psnd
    have hN := hI.comp hn
    exact (peq (pdiv hidx hN) (pmod hidx hN)).or (pgetD (hI.comp hbits) hidx)
  have hInit : ComputableInPolyTime Digraph.encodeFinDigraph (id : List Bool → List Bool)
      savitchInit :=
    ((pmul hn hn).build_bool_list hInitBody).of_eq fun _ ↦ rfl
  let encSt := encodeProdList (encodeProdList Digraph.encodeFinDigraph unaryUnit)
    (id : List Bool → List Bool)
  let encStep := encodeProdList encSt unaryUnit
  have hStepBody : ComputableInPolyTime encStep encodeBool
      fun q : ((Digraph.FinDigraph × ℕ) × List Bool) × ℕ ↦
        (List.range q.1.1.1.1).any fun w ↦
          q.1.2.getD ((q.2 / q.1.1.1.1) * q.1.1.1.1 + w) false &&
            q.1.2.getD (w * q.1.1.1.1 + (q.2 % q.1.1.1.1)) false := by
    have hp : ComputableInPolyTime encStep encSt Prod.fst := pfst
    have hidx : ComputableInPolyTime encStep unaryUnit Prod.snd := psnd
    have hI : ComputableInPolyTime encStep Digraph.encodeFinDigraph (fun q ↦ q.1.1.1) :=
      (hp.comp pfst).comp pfst
    have hst : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
      hp.comp psnd
    have hN := hI.comp hn
    let encW := encodeProdList encStep unaryUnit
    have hqW : ComputableInPolyTime encW encStep Prod.fst := pfst
    have hwW : ComputableInPolyTime encW unaryUnit Prod.snd := psnd
    have hNW := hqW.comp hN
    have huW := pdiv (hqW.comp hidx) hNW
    have hvW := pmod (hqW.comp hidx) hNW
    have hstW := hqW.comp hst
    exact (hN.exists_lt ((pgetD hstW (padd (pmul huW hNW) hwW)).and
      (pgetD hstW (padd (pmul hwW hNW) hvW)))).of_eq fun _ ↦ rfl
  have hStep : ComputableInPolyTime encSt (id : List Bool → List Bool) savitchSquareStep := by
    have hN : ComputableInPolyTime encSt unaryUnit (fun p ↦ p.1.1.1) :=
      (pfst.comp pfst).comp hn
    exact ((pmul hN hN).build_bool_list hStepBody).of_eq fun _ ↦ rfl
  refine (hn.iterate_unary hInit hStep Polynomial.X fun I j _ ↦ ?_).of_eq fun _ ↦ rfl
  change (savitchRun I j).length ≤ Polynomial.eval (Digraph.encodeFinDigraph I).length Polynomial.X
  rw [length_savitchRun, Polynomial.eval_X, Digraph.length_encodeFinDigraph]

private lemma computableInPolyTime_isAcyclicDecider :
    ComputableInPolyTime Digraph.encodeFinDigraph encodeBool isAcyclicDecider := by
  have hn := computableInPolyTime_numVertices_finDigraph
  have hbits := computableInPolyTime_finDigraph_bits
  have hreach := computableInPolyTime_savitchRun
  let enc1 := encodeProdList Digraph.encodeFinDigraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI2 : ComputableInPolyTime enc2 Digraph.encodeFinDigraph
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (Digraph.FinDigraph × ℕ) × ℕ ↦ q.2) := psnd
  have hn2 := hI2.comp hn
  have hbody := ((pgetD (hI2.comp hbits) (padd (pmul hu2 hn2) hv2)).and
    (pgetD (hI2.comp hreach) (padd (pmul hv2 hn2) hu2))).not
  exact (hn.forall_lt ((pfst.comp hn).forall_lt hbody)).of_eq fun _ ↦ rfl

/-- **Polynomial-Time Recognition of `fixedDirectedCliqueLanguage 1`**:
deciding `directedCliqueNum ≤ 1` on loopless finite digraphs belongs to `Computability.InP` under
`Digraph.encodeFinDigraph`. -/
theorem fixedDirectedCliqueLanguage_one_inP :
    InP Digraph.encodeFinDigraph (fixedDirectedCliqueLanguage 1) := by
  refine inP_iff.mpr ⟨fun I ↦ isLooplessBits id I && isAcyclicDecider I, fun I ↦ ?_,
    (computableInPolyTime_isLooplessBits (computableInPolyTime_id Digraph.encodeFinDigraph)).and
      computableInPolyTime_isAcyclicDecider⟩
  rw [mem_fixedDirectedCliqueLanguage_iff, Bool.and_eq_true, isLooplessBits_eq_true_iff,
    isAcyclicDecider_eq_true_iff]
  dsimp only [id_eq]
  constructor
  · rintro ⟨hloop, -, hle⟩
    exact ⟨hloop, (Digraph.directedCliqueNum_le_one_iff hloop).mp hle⟩
  · rintro ⟨hloop, hacyc⟩
    exact ⟨hloop, Nat.zero_lt_one, (Digraph.directedCliqueNum_le_one_iff hloop).mpr hacyc⟩

/-- **Polynomial-Time Recognition of `fixedTournamentCliqueLanguage 1`**:
deciding `directedCliqueNum ≤ 1` (equivalently transitivity) on finite tournaments belongs to
`Computability.InP` under `Digraph.encodeTournamentFinDigraph`. -/
theorem fixedTournamentCliqueLanguage_one_inP :
    InP Digraph.encodeTournamentFinDigraph (fixedTournamentCliqueLanguage 1) := by
  have hred : PolyTimeManyOneReducible Digraph.encodeTournamentFinDigraph Digraph.encodeFinDigraph
      (fixedTournamentCliqueLanguage 1) (fixedDirectedCliqueLanguage 1) := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val, computableInPolyTime_tournamentToFinDigraph, fun T ↦ ?_⟩
    simp [T.property.isLoopless]
  exact fixedDirectedCliqueLanguage_one_inP.of_manyOneReducible hred

end Computability
