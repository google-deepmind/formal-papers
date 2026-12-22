module

public import PaperLib.Computability.Complexity.ExactThreeCover.Defs

/-!
# Garey–Johnson 3-SAT-to-X3C Gadget Construction and Canonicity

Defines the indexing scheme and polynomial-size gadget triple list emitting a canonical
`ExactThreeCoverInstance` from any `ThreeSATInstance`, and proves
`Computability.threeSATToExactThreeCover_isCanonical` (well-formedness and strict lexicographic
ordering).

## Main declarations

- **Clause slot accessors**: `Computability.clauseSlotVar`, `Computability.clauseSlotPol`,
  `Computability.clauseSlotVar_lt`, `Computability.numVars_pos_of_clauses_pos`,
  `Computability.clause_satisfies_of_slot`, `Computability.exists_slot_of_clause_satisfies`.
- **Universe block indices & bounds**: `Computability.clIdx`, `Computability.hubIdx`,
  `Computability.linkIdx`, `Computability.litIdx`, `Computability.gbIdx`,
  `Computability.two_mul_add_twelve_le`, `Computability.three_n_sub_one_mul_add`,
  `Computability.clIdx_lt`, `Computability.n_mul_add_lt`, `Computability.hubIdx_range`,
  `Computability.linkIdx_range`, `Computability.litIdx_range`, `Computability.gbIdx_range`,
  `Computability.hubIdx_inj`.
- **Gadget construction & canonicity**: `Computability.clauseTriple`, `Computability.varTrueTriple`,
  `Computability.varFalseTriple`, `Computability.varPairTriples`, `Computability.garbageTriple`,
  `Computability.threeSATReductionTriples`, `Computability.threeSATToExactThreeCover`,
  `Computability.threeSATToExactThreeCover_def`,
  `Computability.threeSATToExactThreeCover_of_clauses_eq_zero`,
  `Computability.threeSATToExactThreeCover_numElts_of_clauses_pos`,
  `Computability.mem_threeSATReductionTriples_iff`,
  `Computability.threeSATToExactThreeCover_isCanonical`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: 3-SAT Slot Accessors and Reduction Indexing Scheme -/

/-- Variable index of literal slot `r ∈ {0, 1, 2}` in clause `j` of `Φ`. -/
def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

/-- Definitional unfolding of `Computability.clauseSlotVar`. -/
lemma clauseSlotVar_def (Φ : ThreeSATInstance) (j r : ℕ) :
    clauseSlotVar Φ j r =
      if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j :=
  rfl

/-- Polarity bit of literal slot `r ∈ {0, 1, 2}` in clause `j` of `Φ`. -/
def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

/-- Definitional unfolding of `Computability.clauseSlotPol`. -/
lemma clauseSlotPol_def (Φ : ThreeSATInstance) (j r : ℕ) :
    clauseSlotPol Φ j r =
      if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j :=
  rfl

@[simp, grind =] lemma clauseSlotVar_zero (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotVar Φ j 0 = clauseLit1Var Φ j := rfl

@[simp, grind =] lemma clauseSlotVar_one (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotVar Φ j 1 = clauseLit2Var Φ j := rfl

@[simp, grind =] lemma clauseSlotVar_two (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotVar Φ j 2 = clauseLit3Var Φ j := rfl

@[simp, grind =] lemma clauseSlotPol_zero (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotPol Φ j 0 = clauseLit1Pol Φ j := rfl

@[simp, grind =] lemma clauseSlotPol_one (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotPol Φ j 1 = clauseLit2Pol Φ j := rfl

@[simp, grind =] lemma clauseSlotPol_two (Φ : ThreeSATInstance) (j : ℕ) :
    clauseSlotPol Φ j 2 = clauseLit3Pol Φ j := rfl

/-- Every clause slot variable index in an in-bounds clause is strictly less than `Φ.numVars`. -/
lemma clauseSlotVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) : clauseSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0
  · simp [clauseSlotVar, hr0, hj]
  · by_cases hr1 : r = 1
    · simp [clauseSlotVar, hr1, hj]
    · simp [clauseSlotVar, hr0, hr1, hj]

/-- A non-empty `ThreeSATInstance` has strictly positive variable count `Φ.numVars`. -/
lemma numVars_pos_of_clauses_pos {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    0 < Φ.numVars :=
  Nat.zero_lt_of_lt (clauseSlotVar_lt hm 0)

/-- Agreement of `τ` with literal slot `r` in clause `j` implies clause `j` is satisfied. -/
lemma clause_satisfies_of_slot {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]
  by_cases hr0 : r = 0
  · left; simpa [clauseSlotVar, clauseSlotPol, hr0, hj] using h
  · by_cases hr1 : r = 1
    · right; left; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h
    · right; right; simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h

/-- Satisfaction of clause `j` yields a literal slot `r : Fin 3` evaluating to its polarity. -/
lemma exists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨clauseSlotVar Φ j r.val, clauseSlotVar_lt hj r.val⟩ =
        clauseSlotPol Φ j r.val := by
  rw [ThreeSATClause.satisfies_iff] at hsat
  rcases hsat with h | h | h
  · exact ⟨0, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨1, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨2, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩

/-- Clause element index `p_{j, c}` in `[0, 2m)`. -/
def clIdx (j c : ℕ) : ℕ := 2 * j + c

/-- Definitional unfolding of `Computability.clIdx`. -/
lemma clIdx_def (j c : ℕ) : clIdx j c = 2 * j + c := rfl

/-- Variable-hub element index `h_{i, k}` in `[2m, 2m + 3nm)`. -/
def hubIdx (m i k : ℕ) : ℕ := 2 * m + (3 * m * i + k)

/-- Definitional unfolding of `Computability.hubIdx`. -/
lemma hubIdx_def (m i k : ℕ) : hubIdx m i k = 2 * m + (3 * m * i + k) := rfl

/-- Cycle-link element index `d_{i, k}` in `[2m + 3nm, 2m + 6nm)`. -/
def linkIdx (n m i k : ℕ) : ℕ := 2 * m + 3 * (n * m) + (3 * m * i + k)

/-- Definitional unfolding of `Computability.linkIdx`. -/
lemma linkIdx_def (n m i k : ℕ) : linkIdx n m i k = 2 * m + 3 * (n * m) + (3 * m * i + k) := rfl

/-- Literal-slot element index `x_{i, k, b}` in `[2m + 6nm, 2m + 12nm)`. -/
def litIdx (n m i k b : ℕ) : ℕ := 2 * m + 6 * (n * m) + 2 * (n * k + i) + b

/-- Definitional unfolding of `Computability.litIdx`. -/
lemma litIdx_def (n m i k b : ℕ) :
    litIdx n m i k b = 2 * m + 6 * (n * m) + 2 * (n * k + i) + b := rfl

/-- Garbage-collector element index `g_{s, c}` in `[2m + 12nm, 18nm)`. -/
def gbIdx (n m s c : ℕ) : ℕ := 2 * m + 12 * (n * m) + 2 * s + c

/-- Definitional unfolding of `Computability.gbIdx`. -/
lemma gbIdx_def (n m s c : ℕ) : gbIdx n m s c = 2 * m + 12 * (n * m) + 2 * s + c := rfl

/-- Block-end comparison `2m + 12nm ≤ 18nm` whenever `0 < n`. -/
lemma two_mul_add_twelve_le {n m : ℕ} (hn : 0 < n) :
    2 * m + 12 * (n * m) ≤ 18 * (n * m) := by
  have h1 : 1 * m ≤ n * m := Nat.mul_le_mul_right m hn
  omega

/-- Garbage-block arithmetic `(3n - 1) * m + m = 3 * (n * m)` when `0 < n`. -/
lemma three_n_sub_one_mul_add {n m : ℕ} (hn : 0 < n) :
    (3 * n - 1) * m + m = 3 * (n * m) := by
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.sub_add_cancel]
  have h1 : 1 * m ≤ (3 * n) * m := Nat.mul_le_mul_right m (by omega)
  simpa using h1

/-- Clause element index bound `clIdx j c < 2 * m` for `j < m` and `c < 2`. -/
lemma clIdx_lt {j c m : ℕ} (hj : j < m) (hc : c < 2) : clIdx j c < 2 * m := by
  unfold clIdx; omega

private lemma three_m_mul_add_lt {n m i k : ℕ} (hi : i < n) (hk : k < 3 * m) :
    3 * m * i + k < 3 * (n * m) := by
  have hmul : 3 * m * (i + 1) ≤ 3 * m * n := Nat.mul_le_mul_left (3 * m) hi
  have hexp : 3 * m * (i + 1) = 3 * m * i + 3 * m := by ring
  have hcomm : 3 * m * n = 3 * (n * m) := by ring
  omega

/-- Literal pair index bound `n * k + i < 3 * (n * m)` for `i < n` and `k < 3 * m`. -/
lemma n_mul_add_lt {n m i k : ℕ} (hi : i < n) (hk : k < 3 * m) :
    n * k + i < 3 * (n * m) := by
  have hmul : n * (k + 1) ≤ n * (3 * m) := Nat.mul_le_mul_left n hk
  have hexp : n * (k + 1) = n * k + n := by ring
  have hcomm : n * (3 * m) = 3 * (n * m) := by ring
  omega

/-- Variable-hub element range `hubIdx m i k ∈ [2m, 2m + 3nm)`. -/
lemma hubIdx_range {n m i k : ℕ} (hi : i < n) (hk : k < 3 * m) :
    2 * m ≤ hubIdx m i k ∧ hubIdx m i k < 2 * m + 3 * (n * m) := by
  unfold hubIdx; have := three_m_mul_add_lt hi hk; omega

/-- Cycle-link element range `linkIdx n m i k ∈ [2m + 3nm, 2m + 6nm)`. -/
lemma linkIdx_range {n m i k : ℕ} (hi : i < n) (hk : k < 3 * m) :
    2 * m + 3 * (n * m) ≤ linkIdx n m i k ∧ linkIdx n m i k < 2 * m + 6 * (n * m) := by
  unfold linkIdx; have := three_m_mul_add_lt hi hk; omega

/-- Literal-slot element range `litIdx n m i k b ∈ [2m + 6nm, 2m + 12nm)`. -/
lemma litIdx_range {n m i k b : ℕ} (hi : i < n) (hk : k < 3 * m) (hb : b < 2) :
    2 * m + 6 * (n * m) ≤ litIdx n m i k b ∧ litIdx n m i k b < 2 * m + 12 * (n * m) := by
  unfold litIdx; have := n_mul_add_lt hi hk; omega

/-- Garbage-collector element range `gbIdx n m s c ∈ [2m + 12nm, 18nm)`. -/
lemma gbIdx_range {n m s c : ℕ} (hn : 0 < n) (hs : s < (3 * n - 1) * m) (hc : c < 2) :
    2 * m + 12 * (n * m) ≤ gbIdx n m s c ∧ gbIdx n m s c < 18 * (n * m) := by
  unfold gbIdx; have := three_n_sub_one_mul_add (m := m) hn; omega

/-- Injectivity of `hubIdx m` on pairs `(i, k)` with `k < 3 * m`. -/
lemma hubIdx_inj {m i₁ k₁ i₂ k₂ : ℕ} (hk₁ : k₁ < 3 * m) (hk₂ : k₂ < 3 * m)
    (heq : hubIdx m i₁ k₁ = hubIdx m i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  unfold hubIdx at heq
  have hsum : 3 * m * i₁ + k₁ = 3 * m * i₂ + k₂ := by omega
  have h3m : 0 < 3 * m := by omega
  have hi : i₁ = i₂ := by
    have hd := congrArg (· / (3 * m)) hsum
    rw [Nat.mul_add_div h3m, Nat.div_eq_of_lt hk₁, Nat.mul_add_div h3m, Nat.div_eq_of_lt hk₂,
      Nat.add_zero, Nat.add_zero] at hd
    exact hd
  subst hi
  exact ⟨rfl, by omega⟩

/-! ### Section 2: Reduction Construction and Canonicity -/

/-- Clause triple `(p_{j, 0}, p_{j, 1}, x_{v, 3j + r, pol})` for clause `j` and slot `r`. -/
def clauseTriple (Φ : ThreeSATInstance) (j r : ℕ) : ExactThreeCoverTriple :=
  ⟨clIdx j 0, clIdx j 1,
   litIdx Φ.numVars Φ.clauses.length (clauseSlotVar Φ j r) (3 * j + r)
     (if clauseSlotPol Φ j r then 1 else 0)⟩

/-- Definitional unfolding of `Computability.clauseTriple`. -/
lemma clauseTriple_def (Φ : ThreeSATInstance) (j r : ℕ) :
    clauseTriple Φ j r =
      ⟨clIdx j 0, clIdx j 1,
       litIdx Φ.numVars Φ.clauses.length (clauseSlotVar Φ j r) (3 * j + r)
         (if clauseSlotPol Φ j r then 1 else 0)⟩ := rfl

/-- True-assignment variable triple `(h_{i, k}, d_{i, k}, x_{i, k, 0})`. -/
def varTrueTriple (n m i k : ℕ) : ExactThreeCoverTriple :=
  ⟨hubIdx m i k, linkIdx n m i k, litIdx n m i k 0⟩

/-- Definitional unfolding of `Computability.varTrueTriple`. -/
lemma varTrueTriple_def (n m i k : ℕ) :
    varTrueTriple n m i k = ⟨hubIdx m i k, linkIdx n m i k, litIdx n m i k 0⟩ := rfl

/-- False-assignment variable triple `(h_{i, k}, d_{i, (k + 1) mod 3m}, x_{i, k, 1})`. -/
def varFalseTriple (n m i k : ℕ) : ExactThreeCoverTriple :=
  ⟨hubIdx m i k, linkIdx n m i ((k + 1) % (3 * m)), litIdx n m i k 1⟩

/-- Definitional unfolding of `Computability.varFalseTriple`. -/
lemma varFalseTriple_def (n m i k : ℕ) :
    varFalseTriple n m i k =
      ⟨hubIdx m i k, linkIdx n m i ((k + 1) % (3 * m)), litIdx n m i k 1⟩ := rfl

/-- Lexicographically ordered pair of variable triples at flat index `idx < 3nm`. -/
def varPairTriples (n m idx : ℕ) : List ExactThreeCoverTriple :=
  if idx % (3 * m) + 1 < 3 * m then
    [varTrueTriple n m (idx / (3 * m)) (idx % (3 * m)),
     varFalseTriple n m (idx / (3 * m)) (idx % (3 * m))]
  else
    [varFalseTriple n m (idx / (3 * m)) (idx % (3 * m)),
     varTrueTriple n m (idx / (3 * m)) (idx % (3 * m))]

/-- Definitional unfolding of `Computability.varPairTriples`. -/
lemma varPairTriples_def (n m idx : ℕ) :
    varPairTriples n m idx =
      if idx % (3 * m) + 1 < 3 * m then
        [varTrueTriple n m (idx / (3 * m)) (idx % (3 * m)),
         varFalseTriple n m (idx / (3 * m)) (idx % (3 * m))]
      else
        [varFalseTriple n m (idx / (3 * m)) (idx % (3 * m)),
         varTrueTriple n m (idx / (3 * m)) (idx % (3 * m))] := rfl

/-- Garbage-collection triple `(2m + 6nm + u, g_{s, 0}, g_{s, 1})`. -/
def garbageTriple (n m u s : ℕ) : ExactThreeCoverTriple :=
  ⟨2 * m + 6 * (n * m) + u, gbIdx n m s 0, gbIdx n m s 1⟩

/-- Definitional unfolding of `Computability.garbageTriple`. -/
lemma garbageTriple_def (n m u s : ℕ) :
    garbageTriple n m u s = ⟨2 * m + 6 * (n * m) + u, gbIdx n m s 0, gbIdx n m s 1⟩ := rfl

/-- Full ordered list of triples emitted by the Garey–Johnson reduction on a non-empty formula. -/
def threeSATReductionTriples (Φ : ThreeSATInstance) : List ExactThreeCoverTriple :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  ((List.range m).flatMap fun j ↦
      [clauseTriple Φ j 0, clauseTriple Φ j 1, clauseTriple Φ j 2]) ++
  ((List.range (3 * (n * m))).flatMap (varPairTriples n m)) ++
  ((List.range (6 * (n * m))).flatMap fun u ↦
      (List.range ((3 * n - 1) * m)).map (garbageTriple n m u))

/-- Definitional unfolding of `Computability.threeSATReductionTriples`. -/
lemma threeSATReductionTriples_def (Φ : ThreeSATInstance) :
    threeSATReductionTriples Φ =
      ((List.range Φ.clauses.length).flatMap fun j ↦
          [clauseTriple Φ j 0, clauseTriple Φ j 1, clauseTriple Φ j 2]) ++
      ((List.range (3 * (Φ.numVars * Φ.clauses.length))).flatMap
          (varPairTriples Φ.numVars Φ.clauses.length)) ++
      ((List.range (6 * (Φ.numVars * Φ.clauses.length))).flatMap fun u ↦
          (List.range ((3 * Φ.numVars - 1) * Φ.clauses.length)).map
            (garbageTriple Φ.numVars Φ.clauses.length u)) := rfl

/-- Garey–Johnson polynomial-time Karp reduction from 3-SAT (`ThreeSATInstance`) to canonical
Exact Cover by 3-Sets (`ExactThreeCoverInstance`). Empty formulas map to `⟨0, []⟩`; non-empty
formulas with `n` variables and `m` clauses map to a sorted, well-formed X3C instance over
universe `Fin (18 * (n * m))`. -/
def threeSATToExactThreeCover (Φ : ThreeSATInstance) : ExactThreeCoverInstance :=
  if Φ.clauses.length = 0 then ⟨0, []⟩
  else ⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩

/-- Definitional unfolding of `Computability.threeSATToExactThreeCover`. -/
lemma threeSATToExactThreeCover_def (Φ : ThreeSATInstance) :
    threeSATToExactThreeCover Φ =
      if Φ.clauses.length = 0 then ⟨0, []⟩
      else ⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ := rfl

@[simp, grind =] lemma threeSATToExactThreeCover_of_clauses_eq_zero {Φ : ThreeSATInstance}
    (hm : Φ.clauses.length = 0) : threeSATToExactThreeCover Φ = ⟨0, []⟩ := by
  simp [threeSATToExactThreeCover, hm]

@[simp, grind =] lemma threeSATToExactThreeCover_numElts_of_clauses_pos {Φ : ThreeSATInstance}
    (hm : 0 < Φ.clauses.length) :
    (threeSATToExactThreeCover Φ).numElts = 18 * (Φ.numVars * Φ.clauses.length) := by
  have hne : Φ.clauses.length ≠ 0 := Nat.ne_of_gt hm
  simp [threeSATToExactThreeCover, hne]

/-- Explicit unfolding of `threeSATToExactThreeCover Φ` when `Φ.clauses` is nonempty. -/
lemma threeSATToExactThreeCover_of_clauses_pos {Φ : ThreeSATInstance}
    (hm : Φ.clauses.length ≠ 0) :
    threeSATToExactThreeCover Φ = ⟨18 * (Φ.numVars * Φ.clauses.length),
      threeSATReductionTriples Φ⟩ := by
  simp [threeSATToExactThreeCover, hm]

private lemma mem_varPairTriples_iff {n m idx : ℕ} {t : ExactThreeCoverTriple} :
    t ∈ varPairTriples n m idx ↔
      t = varTrueTriple n m (idx / (3 * m)) (idx % (3 * m)) ∨
      t = varFalseTriple n m (idx / (3 * m)) (idx % (3 * m)) := by
  unfold varPairTriples
  split_ifs <;> simp [or_comm]

/-- Membership characterization of `threeSATReductionTriples Φ` into clause, variable, and
garbage triple families when `0 < Φ.clauses.length`. -/
lemma mem_threeSATReductionTriples_iff (Φ : ThreeSATInstance) (hm : 0 < Φ.clauses.length)
    {t : ExactThreeCoverTriple} :
    t ∈ threeSATReductionTriples Φ ↔
      (∃ j < Φ.clauses.length, ∃ r < 3, t = clauseTriple Φ j r) ∨
      (∃ i < Φ.numVars, ∃ k < 3 * Φ.clauses.length,
        t = varTrueTriple Φ.numVars Φ.clauses.length i k ∨
        t = varFalseTriple Φ.numVars Φ.clauses.length i k) ∨
      (∃ u < 6 * (Φ.numVars * Φ.clauses.length), ∃ s < (3 * Φ.numVars - 1) * Φ.clauses.length,
        t = garbageTriple Φ.numVars Φ.clauses.length u s) := by
  unfold threeSATReductionTriples
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, mem_varPairTriples_iff]
  have h3m : 0 < 3 * Φ.clauses.length := by omega
  constructor
  · rintro ((⟨j, hj, h⟩ | ⟨idx, hidx, h⟩) | ⟨u, hu, s, hs, rfl⟩)
    · left
      rcases h with rfl | rfl | rfl
      · exact ⟨j, hj, 0, by omega, rfl⟩
      · exact ⟨j, hj, 1, by omega, rfl⟩
      · exact ⟨j, hj, 2, by omega, rfl⟩
    · right; left
      refine ⟨idx / (3 * Φ.clauses.length), ?_, idx % (3 * Φ.clauses.length),
        Nat.mod_lt _ h3m, h⟩
      exact Nat.div_lt_of_lt_mul (by
        have hc : (3 * Φ.clauses.length) * Φ.numVars = 3 * (Φ.numVars * Φ.clauses.length) := by
          ring
        omega)
    · right; right; exact ⟨u, hu, s, hs, rfl⟩
  · rintro (⟨j, hj, r, hr, rfl⟩ | ⟨i, hi, k, hk, h⟩ | ⟨u, hu, s, hs, rfl⟩)
    · left; left
      refine ⟨j, hj, ?_⟩
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp
    · left; right
      refine ⟨3 * Φ.clauses.length * i + k, three_m_mul_add_lt hi hk, ?_⟩
      have hcomm : 3 * Φ.clauses.length * i = i * (3 * Φ.clauses.length) := Nat.mul_comm _ _
      have hdiv : (3 * Φ.clauses.length * i + k) / (3 * Φ.clauses.length) = i := by
        rw [hcomm, Nat.add_comm, Nat.add_mul_div_right _ _ h3m, Nat.div_eq_of_lt hk, Nat.zero_add]
      have hmod : (3 * Φ.clauses.length * i + k) % (3 * Φ.clauses.length) = k := by
        rw [hcomm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      simpa [hdiv, hmod] using h
    · right; exact ⟨u, hu, s, hs, rfl⟩

private lemma pairwise_flatMap_range {α : Type*} {R : α → α → Prop} (N : ℕ) (f : ℕ → List α)
    (hinner : ∀ i < N, (f i).Pairwise R)
    (hcross : ∀ i₁ i₂, i₁ < i₂ → i₂ < N → ∀ x ∈ f i₁, ∀ y ∈ f i₂, R x y) :
    ((List.range N).flatMap f).Pairwise R := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih (fun i hi ↦ hinner i (by omega)) (fun i₁ i₂ h₁ h₂ ↦ hcross i₁ i₂ h₁ (by omega)),
      hinner N (Nat.lt_succ_self N), fun x hx y hy ↦ ?_⟩
    rcases List.mem_flatMap.mp hx with ⟨i, hi, hxi⟩
    exact hcross i N (List.mem_range.mp hi) (Nat.lt_succ_self N) x hxi y hy

private lemma pairwise_map_range {α : Type*} {R : α → α → Prop} (N : ℕ) (f : ℕ → α)
    (hf : ∀ i₁ i₂, i₁ < i₂ → i₂ < N → R (f i₁) (f i₂)) :
    ((List.range N).map f).Pairwise R := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨ih (fun i₁ i₂ h₁ h₂ ↦ hf i₁ i₂ h₁ (by omega)), List.pairwise_singleton _ _,
      fun x hx y hy ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    simp only [List.mem_singleton] at hy
    rcases hx with ⟨i, hi, rfl⟩
    subst hy
    exact hf i N hi (Nat.lt_succ_self N)

private lemma ite_one_zero_lt_two (b : Bool) : (if b then 1 else 0) < 2 := by
  cases b <;> decide

/-- Every reduced instance `threeSATToExactThreeCover Φ` is canonical (divisible by `3`, strictly
increasing inside each triple, and strictly lexicographically ordered across triples). -/
theorem threeSATToExactThreeCover_isCanonical (Φ : ThreeSATInstance) :
    (threeSATToExactThreeCover Φ).IsCanonical := by
  by_cases hm0 : Φ.clauses.length = 0
  · rw [threeSATToExactThreeCover_of_clauses_eq_zero hm0]
    exact ⟨⟨⟨0, rfl⟩, fun _ ht ↦ by cases ht⟩, List.Pairwise.nil⟩
  · have hm : 0 < Φ.clauses.length := Nat.pos_of_ne_zero hm0
    have hn : 0 < Φ.numVars := numVars_pos_of_clauses_pos hm
    have hinst : threeSATToExactThreeCover Φ =
        ⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ := by
      simp [threeSATToExactThreeCover, hm0]
    rw [hinst, ExactThreeCoverInstance.isCanonical_iff, ExactThreeCoverInstance.isWellFormed_iff]
    dsimp only
    refine ⟨⟨⟨6 * (Φ.numVars * Φ.clauses.length), by ring⟩, fun t ht ↦ ?_⟩, ?_⟩
    · rcases (mem_threeSATReductionTriples_iff Φ hm).mp ht with
        ⟨j, hj, r, hr, rfl⟩ | ⟨i, hi, k, hk, rfl | rfl⟩ | ⟨u, hu, s, hs, rfl⟩
      · have hc0 := clIdx_lt hj (by omega : 0 < 2)
        have hc1 := clIdx_lt hj (by omega : 1 < 2)
        have hlit := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length)
          (clauseSlotVar_lt hj r) (by omega : 3 * j + r < 3 * Φ.clauses.length)
          (ite_one_zero_lt_two (clauseSlotPol Φ j r))
        have htop := two_mul_add_twelve_le (m := Φ.clauses.length) hn
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [clauseTriple, clIdx] at * <;> omega
      · have hhub := hubIdx_range hi hk
        have hlink := linkIdx_range hi hk
        have hlit := litIdx_range hi hk (by omega : 0 < 2)
        have htop := two_mul_add_twelve_le (m := Φ.clauses.length) hn
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [varTrueTriple] at * <;> omega
      · have hhub := hubIdx_range hi hk
        have hlink := linkIdx_range hi (Nat.mod_lt (k + 1) (by omega : 0 < 3 * Φ.clauses.length))
        have hlit := litIdx_range hi hk (by omega : 1 < 2)
        have htop := two_mul_add_twelve_le (m := Φ.clauses.length) hn
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [varFalseTriple] at * <;> omega
      · have hg0 := gbIdx_range hn hs (by omega : 0 < 2)
        have hg1 := gbIdx_range hn hs (by omega : 1 < 2)
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [garbageTriple, gbIdx] at * <;> omega
    · unfold threeSATReductionTriples
      dsimp only
      have h3m : 0 < 3 * Φ.clauses.length := by omega
      have hcl_lt : ∀ j < Φ.clauses.length, ∀ r₁ r₂, r₁ < r₂ → r₂ < 3 →
          (clauseTriple Φ j r₁).Lt (clauseTriple Φ j r₂) := by
        intro j hj r₁ r₂ hrr _
        rw [ExactThreeCoverTriple.lt_iff]
        right; refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
        dsimp only [clauseTriple, litIdx]
        have hv₁ := clauseSlotVar_lt hj r₁
        have hv₂ := clauseSlotVar_lt hj r₂
        have hb₁ := ite_one_zero_lt_two (clauseSlotPol Φ j r₁)
        have hb₂ := ite_one_zero_lt_two (clauseSlotPol Φ j r₂)
        have hmul : Φ.numVars * (3 * j + r₁ + 1) ≤ Φ.numVars * (3 * j + r₂) :=
          Nat.mul_le_mul_left Φ.numVars (by omega)
        have hexp : Φ.numVars * (3 * j + r₁ + 1) = Φ.numVars * (3 * j + r₁) + Φ.numVars := by
          ring
        omega
      have hcl_pw : ((List.range Φ.clauses.length).flatMap fun j ↦
          [clauseTriple Φ j 0, clauseTriple Φ j 1, clauseTriple Φ j 2]).Pairwise
            ExactThreeCoverTriple.Lt := by
        refine pairwise_flatMap_range _ _ (fun j hj ↦ ?_) (fun j₁ j₂ hj₁₂ _ x hx y hy ↦ ?_)
        · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hcl_lt j hj 0 1 (by omega) (by omega)
            · exact hcl_lt j hj 0 2 (by omega) (by omega)
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact hcl_lt j hj 1 2 (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            exact Or.inl (by dsimp only [clauseTriple, clIdx]; omega)
      have hvar_pw : ((List.range (3 * (Φ.numVars * Φ.clauses.length))).flatMap
          (varPairTriples Φ.numVars Φ.clauses.length)).Pairwise ExactThreeCoverTriple.Lt := by
        refine pairwise_flatMap_range _ _ (fun idx _ ↦ ?_) (fun idx₁ idx₂ hidx₁₂ _ x hx y hy ↦ ?_)
        · unfold varPairTriples
          split_ifs with hwrap
          · refine List.Pairwise.cons (fun y hy ↦ ?_) (List.pairwise_singleton _ _)
            simp only [List.mem_singleton] at hy; subst hy
            rw [ExactThreeCoverTriple.lt_iff]
            right; refine ⟨rfl, Or.inl ?_⟩
            dsimp only [varTrueTriple, varFalseTriple, linkIdx]
            rw [Nat.mod_eq_of_lt hwrap]; omega
          · refine List.Pairwise.cons (fun y hy ↦ ?_) (List.pairwise_singleton _ _)
            simp only [List.mem_singleton] at hy; subst hy
            rw [ExactThreeCoverTriple.lt_iff]
            right; refine ⟨rfl, Or.inl ?_⟩
            dsimp only [varTrueTriple, varFalseTriple, linkIdx]
            have hmod : idx % (3 * Φ.clauses.length) < 3 * Φ.clauses.length := Nat.mod_lt _ h3m
            have hge : idx % (3 * Φ.clauses.length) + 1 = 3 * Φ.clauses.length := by omega
            rw [hge, Nat.mod_self]; omega
        · rw [mem_varPairTriples_iff] at hx hy
          have hidx_eq : ∀ q, 3 * Φ.clauses.length * (q / (3 * Φ.clauses.length)) +
              q % (3 * Φ.clauses.length) = q :=
            fun q ↦ Nat.div_add_mod q (3 * Φ.clauses.length)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            exact Or.inl (by
              dsimp only [varTrueTriple, varFalseTriple, hubIdx]
              rw [hidx_eq idx₁, hidx_eq idx₂]; omega)
      have hgb_pw : ((List.range (6 * (Φ.numVars * Φ.clauses.length))).flatMap fun u ↦
          (List.range ((3 * Φ.numVars - 1) * Φ.clauses.length)).map
            (garbageTriple Φ.numVars Φ.clauses.length u)).Pairwise ExactThreeCoverTriple.Lt := by
        refine pairwise_flatMap_range _ _ (fun u _ ↦ ?_) (fun u₁ u₂ hu₁₂ _ x hx y hy ↦ ?_)
        · refine pairwise_map_range _ _ fun s₁ s₂ hs₁₂ _ ↦ ?_
          rw [ExactThreeCoverTriple.lt_iff]
          right; refine ⟨rfl, Or.inl ?_⟩
          dsimp only [garbageTriple, gbIdx]; omega
        · simp only [List.mem_map, List.mem_range] at hx hy
          rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
          exact Or.inl (by dsimp only [garbageTriple]; omega)
      rw [List.pairwise_append]
      refine ⟨?_, hgb_pw, fun x hx y hy ↦ ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hcl_pw, hvar_pw, fun x hx y hy ↦ ?_⟩
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
          at hx
        rcases hx with ⟨j, hj, rfl | rfl | rfl⟩ <;>
          simp only [List.mem_flatMap, List.mem_range, mem_varPairTriples_iff] at hy <;>
          rcases hy with ⟨idx, _, rfl | rfl⟩ <;>
          exact Or.inl (by
            dsimp only [clauseTriple, varTrueTriple, varFalseTriple, clIdx, hubIdx]
            omega)
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hy
        rcases hy with ⟨u, _, s, _, rfl⟩
        simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, mem_varPairTriples_iff] at hx
        have hidx_eq : ∀ q, 3 * Φ.clauses.length * (q / (3 * Φ.clauses.length)) +
            q % (3 * Φ.clauses.length) = q :=
          fun q ↦ Nat.div_add_mod q (3 * Φ.clauses.length)
        rcases hx with ⟨j, hj, rfl | rfl | rfl⟩ | ⟨idx, hidx, rfl | rfl⟩
        · exact Or.inl (by dsimp only [clauseTriple, garbageTriple, clIdx]; omega)
        · exact Or.inl (by dsimp only [clauseTriple, garbageTriple, clIdx]; omega)
        · exact Or.inl (by dsimp only [clauseTriple, garbageTriple, clIdx]; omega)
        · exact Or.inl (by dsimp only [varTrueTriple, garbageTriple, hubIdx]; rw [hidx_eq]; omega)
        · exact Or.inl (by dsimp only [varFalseTriple, garbageTriple, hubIdx]; rw [hidx_eq]; omega)

end Computability
