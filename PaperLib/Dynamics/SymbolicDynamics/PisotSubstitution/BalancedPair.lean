module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic

/-!
# Balanced Pairs, Canonical Irreducible Decomposition, and Coincidence Termination

Combinatorial theory of balanced pairs for symbolic substitutions `φ : α → List α` under standard
Lean axioms:

1. **Balanced pairs, irreducibility, coincidences, and canonical unique decomposition**:
   `IsBalancedPair` (`IsBalancedPair.length_eq`, `IsBalancedPair.append`,
   `IsBalancedPair.map_applyWord`), `IsIrreducibleBalancedPair`
   (`isIrreducibleBalancedPair_iff_no_proper_prefix`), `IsCoincidence`, `IsMismatch`, and the
   computable canonical unique decomposition `decomposeBalancedPair`
   (`decomposeBalancedPair_spec`, `decomposeBalancedPair_unique`, `decomposeBalancedPair_append`).
2. **Balanced-pair lift, closed sets, coincidence condition, and algorithm termination**:
   `mapPair`, `balancedLift`, `balancedLift_coincidence`,
   `flatMap_fst_applyWord_balancedLift_iterate`, `flatMap_snd_applyWord_balancedLift_iterate`,
   `IsBalancedPairClosed`, `SatisfiesCoincidenceCondition`, `IsNonemptyPrefix`,
   `IsConsecutiveOccurrence`, `returnBalancedPairs`, `isBalancedPair_of_mem_returnBalancedPairs`
   (self-overlap-safe via `w ++ x = x ++ w'`), and `TerminatesWithCoincidence`.
3. **Concrete balanced-pair witnesses**: `terminatesWithCoincidence_of_fin_one`,
   `terminatesWithCoincidence_fibonacciSubstitution` (explicit `4`-element finset), and
   `trivialCoincidenceFinset` (vacuity witness showing return-pair coverage is essential).

## Main declarations

* `SymbolicDynamics.Substitution.IsBalancedPair`,
  `SymbolicDynamics.Substitution.IsBalancedPair.length_eq`,
  `SymbolicDynamics.Substitution.IsBalancedPair.append`,
  `SymbolicDynamics.Substitution.IsBalancedPair.map_applyWord`.
* `SymbolicDynamics.Substitution.IsIrreducibleBalancedPair`,
  `SymbolicDynamics.Substitution.isIrreducibleBalancedPair_iff_no_proper_prefix`,
  `SymbolicDynamics.Substitution.IsCoincidence`, `SymbolicDynamics.Substitution.IsMismatch`.
* `SymbolicDynamics.Substitution.decomposeBalancedPair`,
  `SymbolicDynamics.Substitution.decomposeBalancedPair_spec`,
  `SymbolicDynamics.Substitution.decomposeBalancedPair_unique`,
  `SymbolicDynamics.Substitution.decomposeBalancedPair_append`.
* `SymbolicDynamics.Substitution.mapPair`, `SymbolicDynamics.Substitution.balancedLift`,
  `SymbolicDynamics.Substitution.balancedLift_coincidence`,
  `SymbolicDynamics.Substitution.flatMap_fst_applyWord_balancedLift_iterate`,
  `SymbolicDynamics.Substitution.flatMap_snd_applyWord_balancedLift_iterate`.
* `SymbolicDynamics.Substitution.IsBalancedPairClosed`,
  `SymbolicDynamics.Substitution.SatisfiesCoincidenceCondition`,
  `SymbolicDynamics.Substitution.IsNonemptyPrefix`,
  `SymbolicDynamics.Substitution.IsConsecutiveOccurrence`,
  `SymbolicDynamics.Substitution.returnBalancedPairs`,
  `SymbolicDynamics.Substitution.isBalancedPair_of_mem_returnBalancedPairs`,
  `SymbolicDynamics.Substitution.TerminatesWithCoincidence`.
* `PaperLib.SymbolicDynamics.Substitution.isBalancedPair_mapPair_iterate`,
  `PaperLib.SymbolicDynamics.Substitution.terminatesWithCoincidence_of_subsingleton`,
  `SymbolicDynamics.Substitution.terminatesWithCoincidence_of_fin_one`,
  `SymbolicDynamics.Substitution.terminatesWithCoincidence_fibonacciSubstitution`,
  `SymbolicDynamics.Substitution.trivialCoincidenceFinset`,
  `SymbolicDynamics.Substitution.satisfiesCoincidenceCondition_trivialCoincidenceFinset`,
  `SymbolicDynamics.Substitution.not_covered_trivialCoincidenceFinset_fibonacci`.

## References

* A. N. Livshits, *A sufficient condition for weak mixing of substitutions and stationary
  adic transformations*, Math. Notes **44** (1988), 920–925. DOI 10.1007/BF01158030.
* M. Hollander and B. Solomyak, *Two-symbol Pisot substitutions have pure discrete spectrum*,
  Ergodic Theory Dynam. Systems **23** (2003), no. 2, 533–540. DOI 10.1017/S0143385702001384.
* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot Substitution
  Conjecture*, in *Mathematics of Aperiodic Order*, Progr. Math. **309** (2015), 33–72,
  Theorem 5.3. DOI 10.1007/978-3-0348-0903-0_2.
* Pavol Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, James Worrell, *Transcendence for
  Pisot Morphic Words over an Algebraic Base*, arXiv:2405.05279 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace SymbolicDynamics.Substitution

/-! ### 1. Balanced Pairs, Irreducibility, Coincidences, and Mismatches -/

section BalancedPairs
variable {α : Type*}

/-- A pair of finite words `p = (u, v) : List α × List α` is *balanced* if both words are nonempty
and have the same abelianization (letter-count vector). -/
def IsBalancedPair [DecidableEq α] (p : List α × List α) : Prop :=
  p.1 ≠ [] ∧ p.2 ≠ [] ∧ ∀ a : α, p.1.count a = p.2.count a

theorem isBalancedPair_def [DecidableEq α] (p : List α × List α) :
    IsBalancedPair p = (p.1 ≠ [] ∧ p.2 ≠ [] ∧ ∀ a : α, p.1.count a = p.2.count a) := rfl

@[simp, grind =] theorem isBalancedPair_iff [DecidableEq α] {p : List α × List α} :
    IsBalancedPair p ↔ p.1 ≠ [] ∧ p.2 ≠ [] ∧ ∀ a : α, p.1.count a = p.2.count a := Iff.rfl

/-- Decidability of `IsBalancedPair` over a finite alphabet. -/
instance instDecidableIsBalancedPair [Fintype α] [DecidableEq α] (p : List α × List α) :
    Decidable (IsBalancedPair p) :=
  inferInstanceAs (Decidable (p.1 ≠ [] ∧ p.2 ≠ [] ∧ ∀ a : α, p.1.count a = p.2.count a))

/-- The two components of a balanced pair are permutations of each other. -/
theorem IsBalancedPair.perm [DecidableEq α] {p : List α × List α} (hp : IsBalancedPair p) :
    p.1.Perm p.2 := List.perm_iff_count.mpr hp.2.2

/-- The two components of a balanced pair have equal length. -/
theorem IsBalancedPair.length_eq [DecidableEq α] {p : List α × List α} (hp : IsBalancedPair p) :
    p.1.length = p.2.length := hp.perm.length_eq

/-- Swapping the two components of a balanced pair yields a balanced pair. -/
theorem IsBalancedPair.symm [DecidableEq α] {p : List α × List α} (hp : IsBalancedPair p) :
    IsBalancedPair (p.2, p.1) := ⟨hp.2.1, hp.1, fun a ↦ (hp.2.2 a).symm⟩

/-- Componentwise concatenation of two balanced pairs is a balanced pair. -/
theorem IsBalancedPair.append [DecidableEq α] {p q : List α × List α} (hp : IsBalancedPair p)
    (hq : IsBalancedPair q) : IsBalancedPair (p.1 ++ q.1, p.2 ++ q.2) :=
  ⟨List.append_ne_nil_of_left_ne_nil hp.1 q.1, List.append_ne_nil_of_left_ne_nil hp.2.1 q.2,
    fun a ↦ by simp only [List.count_append, hp.2.2 a, hq.2.2 a]⟩

/-- Applying a non-erasing substitution componentwise to a balanced pair yields a balanced pair. -/
theorem IsBalancedPair.map_applyWord [DecidableEq α] {φ : α → List α} (hφ : IsNonErasing φ)
    {p : List α × List α} (hp : IsBalancedPair p) :
    IsBalancedPair (applyWord φ p.1, applyWord φ p.2) := by
  refine ⟨hφ.applyWord_ne_nil hp.1, hφ.applyWord_ne_nil hp.2.1, List.perm_iff_count.mp ?_⟩
  have hperm : ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (applyWord φ l₁).Perm (applyWord φ l₂) := by
    intro l₁ l₂ h; induction h with
    | nil => exact List.Perm.nil
    | cons x _ ih => simpa only [applyWord_cons] using List.Perm.append_left (φ x) ih
    | swap x y l =>
      simp only [applyWord_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right (applyWord φ l)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hperm hp.perm

/-- If a balanced pair `p` has a balanced proper prefix of length `k`, then the complementary
suffix `(p.1.drop k, p.2.drop k)` is also a balanced pair. -/
theorem IsBalancedPair.drop_of_take [DecidableEq α] {p : List α × List α} (hp : IsBalancedPair p)
    {k : ℕ} (hk : k < p.1.length) (htake : IsBalancedPair (p.1.take k, p.2.take k)) :
    IsBalancedPair (p.1.drop k, p.2.drop k) := by
  have hlen2 : k < p.2.length := hp.length_eq ▸ hk
  refine ⟨List.ne_nil_of_length_pos (by simp; omega),
    List.ne_nil_of_length_pos (by simp; omega), fun a ↦ ?_⟩
  have h1 : (p.1.take k).count a + (p.1.drop k).count a = p.1.count a := by
    rw [← List.count_append, List.take_append_drop]
  have h2 : (p.2.take k).count a + (p.2.drop k).count a = p.2.count a := by
    rw [← List.count_append, List.take_append_drop]
  have hta : (p.1.take k).count a = (p.2.take k).count a := htake.2.2 a
  have hpa : p.1.count a = p.2.count a := hp.2.2 a
  dsimp only; omega

/-- A balanced pair `p` is *irreducible* if it cannot be written as the componentwise concatenation
of two balanced pairs. -/
def IsIrreducibleBalancedPair [DecidableEq α] (p : List α × List α) : Prop :=
  IsBalancedPair p ∧
    ∀ q₁ q₂ : List α × List α, IsBalancedPair q₁ → IsBalancedPair q₂ →
      (q₁.1 ++ q₂.1, q₁.2 ++ q₂.2) ≠ p

theorem isIrreducibleBalancedPair_def [DecidableEq α] (p : List α × List α) :
    IsIrreducibleBalancedPair p =
      (IsBalancedPair p ∧
        ∀ q₁ q₂ : List α × List α, IsBalancedPair q₁ → IsBalancedPair q₂ →
          (q₁.1 ++ q₂.1, q₁.2 ++ q₂.2) ≠ p) := rfl

@[simp, grind =] theorem isIrreducibleBalancedPair_iff [DecidableEq α] {p : List α × List α} :
    IsIrreducibleBalancedPair p ↔
      IsBalancedPair p ∧
        ∀ q₁ q₂ : List α × List α, IsBalancedPair q₁ → IsBalancedPair q₂ →
          (q₁.1 ++ q₂.1, q₁.2 ++ q₂.2) ≠ p := Iff.rfl

/-- Every irreducible balanced pair is a balanced pair. -/
theorem IsIrreducibleBalancedPair.isBalancedPair [DecidableEq α] {p : List α × List α}
    (hp : IsIrreducibleBalancedPair p) : IsBalancedPair p := hp.1

/-- **Proper-prefix characterization of irreducibility**: a balanced pair `p` is irreducible if and
only if no nonempty proper prefix `(p.1.take k, p.2.take k)` (`0 < k < p.1.length`) is balanced. -/
theorem isIrreducibleBalancedPair_iff_no_proper_prefix [DecidableEq α] {p : List α × List α} :
    IsIrreducibleBalancedPair p ↔
      IsBalancedPair p ∧
        ∀ k : ℕ, 0 < k → k < p.1.length → ¬ IsBalancedPair (p.1.take k, p.2.take k) := by
  refine ⟨fun ⟨hp, hirr⟩ ↦ ⟨hp, fun k _ hk htake ↦
      hirr (p.1.take k, p.2.take k) (p.1.drop k, p.2.drop k) htake (hp.drop_of_take hk htake)
        (Prod.ext (List.take_append_drop k p.1) (List.take_append_drop k p.2))⟩,
    fun ⟨hp, hno⟩ ↦ ⟨hp, fun q₁ q₂ hq₁ hq₂ h ↦ ?_⟩⟩
  have h1 : q₁.1 ++ q₂.1 = p.1 := congrArg Prod.fst h
  have h2 : q₁.2 ++ q₂.2 = p.2 := congrArg Prod.snd h
  have hk_pos : 0 < q₁.1.length := List.length_pos_of_ne_nil hq₁.1
  have hq₂_pos : 0 < q₂.1.length := List.length_pos_of_ne_nil hq₂.1
  have hk_lt : q₁.1.length < p.1.length := by
    have := congrArg List.length h1; rw [List.length_append] at this; omega
  have htake1 : p.1.take q₁.1.length = q₁.1 := by
    rw [← h1, List.take_append_of_le_length le_rfl, List.take_length]
  have htake2 : p.2.take q₁.1.length = q₁.2 := by
    rw [← h2, hq₁.length_eq, List.take_append_of_le_length le_rfl, List.take_length]
  exact hno q₁.1.length hk_pos hk_lt (by rwa [htake1, htake2])

/-- A pair `p : List α × List α` is a *coincidence* if `p = ([a], [a])` for some letter `a : α`. -/
def IsCoincidence (p : List α × List α) : Prop := ∃ a : α, p = ([a], [a])

theorem isCoincidence_def (p : List α × List α) :
    IsCoincidence p = ∃ a : α, p = ([a], [a]) := rfl

@[simp, grind =] theorem isCoincidence_iff {p : List α × List α} :
    IsCoincidence p ↔ ∃ a : α, p = ([a], [a]) := Iff.rfl

/-- Every coincidence is a balanced pair. -/
theorem IsCoincidence.isBalancedPair [DecidableEq α] {p : List α × List α}
    (hp : IsCoincidence p) : IsBalancedPair p := by
  rcases hp with ⟨a, rfl⟩; exact ⟨List.cons_ne_nil a [], List.cons_ne_nil a [], fun _ ↦ rfl⟩

/-- Every coincidence is an irreducible balanced pair. -/
theorem IsCoincidence.isIrreducibleBalancedPair [DecidableEq α] {p : List α × List α}
    (hp : IsCoincidence p) : IsIrreducibleBalancedPair p := by
  rw [isIrreducibleBalancedPair_iff_no_proper_prefix]
  refine ⟨hp.isBalancedPair, fun k _ hk1 ↦ ?_⟩
  rcases hp with ⟨a, rfl⟩; simp at hk1; omega

/-- A pair is a coincidence if and only if it is a balanced pair of component length `1`. -/
theorem isCoincidence_iff_isBalancedPair_length_one [DecidableEq α] {p : List α × List α} :
    IsCoincidence p ↔ IsBalancedPair p ∧ p.1.length = 1 := by
  refine ⟨fun hp ↦ ⟨hp.isBalancedPair, by rcases hp with ⟨a, rfl⟩; rfl⟩, fun ⟨hp, hlen⟩ ↦ ?_⟩
  rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
  rcases List.length_eq_one_iff.mp (hp.length_eq.symm.trans hlen) with ⟨b, hb⟩
  have hcnt : ([a] : List α).count a = ([b] : List α).count a := by rw [← ha, ← hb]; exact hp.2.2 a
  have hab : a = b := by
    have hpos : 0 < ([b] : List α).count a := by rw [← hcnt]; simp
    simpa [List.count_pos_iff] using hpos
  exact ⟨a, Prod.ext ha (hb.trans (by rw [hab]))⟩

/-- An irreducible balanced pair that is not a coincidence is a *mismatch*. -/
def IsMismatch [DecidableEq α] (p : List α × List α) : Prop :=
  IsIrreducibleBalancedPair p ∧ ¬ IsCoincidence p

theorem isMismatch_def [DecidableEq α] (p : List α × List α) :
    IsMismatch p = (IsIrreducibleBalancedPair p ∧ ¬ IsCoincidence p) := rfl

@[simp, grind =] theorem isMismatch_iff [DecidableEq α] {p : List α × List α} :
    IsMismatch p ↔ IsIrreducibleBalancedPair p ∧ ¬ IsCoincidence p := Iff.rfl

/-- Every mismatch has component length at least `2`. -/
theorem IsMismatch.two_le_length [DecidableEq α] {p : List α × List α} (hp : IsMismatch p) :
    2 ≤ p.1.length := by
  have hpos : 0 < p.1.length := List.length_pos_of_ne_nil hp.1.1.1
  have hne1 : p.1.length ≠ 1 := fun h1 ↦
    hp.2 (isCoincidence_iff_isBalancedPair_length_one.mpr ⟨hp.1.1, h1⟩)
  omega

end BalancedPairs

/-! ### 2. Canonical Unique Decomposition into Irreducible Balanced Pairs -/

section Decomposition
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Smallest positive prefix cut length `k` making `(p.1.take k, p.2.take k)` balanced, defaulting
to `p.1.length` if none exists. -/
def firstBalancedCut (p : List α × List α) : ℕ :=
  match (List.range' 1 p.1.length).find?
      (fun k ↦ decide (IsBalancedPair (p.1.take k, p.2.take k))) with
  | some k => k
  | none => p.1.length

theorem firstBalancedCut_def (p : List α × List α) :
    firstBalancedCut p =
      match (List.range' 1 p.1.length).find?
          (fun k ↦ decide (IsBalancedPair (p.1.take k, p.2.take k))) with
      | some k => k
      | none => p.1.length := rfl

private lemma firstBalancedCut_spec {p : List α × List α} (hp : IsBalancedPair p) :
    0 < firstBalancedCut p ∧ firstBalancedCut p ≤ p.1.length ∧
      IsIrreducibleBalancedPair (p.1.take (firstBalancedCut p), p.2.take (firstBalancedCut p)) := by
  let pred : ℕ → Bool := fun k ↦ decide (IsBalancedPair (p.1.take k, p.2.take k))
  have hpos_len : 0 < p.1.length := List.length_pos_of_ne_nil hp.1
  have hmem_len : p.1.length ∈ List.range' 1 p.1.length := by rw [List.mem_range'_1]; omega
  have hpred_len : pred p.1.length = true := by
    dsimp only [pred]; rw [List.take_length, hp.length_eq, List.take_length]
    exact decide_eq_true hp
  cases hfind : (List.range' 1 p.1.length).find? pred with
  | none => exact absurd hpred_len (List.find?_eq_none.mp hfind p.1.length hmem_len)
  | some k =>
    have hcut : firstBalancedCut p = k := by
      change (match (List.range' 1 p.1.length).find? pred with
        | some k => k | none => p.1.length) = k
      rw [hfind]
    rw [hcut]
    obtain ⟨hpred_k, l₁, l₂, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
    have hk_mem : k ∈ List.range' 1 p.1.length := by
      rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [List.mem_range'_1] at hk_mem
    refine ⟨by omega, by omega,
      isIrreducibleBalancedPair_iff_no_proper_prefix.mpr ⟨of_decide_eq_true hpred_k, ?_⟩⟩
    intro j hj0 hjk hjbal
    rw [List.length_take_of_le (by omega)] at hjk
    have hj_take : ((p.1.take k).take j, (p.2.take k).take j) = (p.1.take j, p.2.take j) := by
      simp [List.take_take, Nat.min_eq_left hjk.le]
    rw [hj_take] at hjbal
    have hj_in_l1 : j ∈ l₁ := by
      have hj_mem : j ∈ List.range' 1 p.1.length := by rw [List.mem_range'_1]; omega
      rw [hsplit] at hj_mem
      rcases List.mem_append.mp hj_mem with h | h
      · exact h
      · exfalso
        have hsorted : (List.range' 1 p.1.length).Pairwise (· < ·) := by
          simp [List.pairwise_lt_range']
        rw [hsplit, List.pairwise_append] at hsorted
        have hcons := (List.pairwise_cons.mp hsorted.2.1).1
        rcases List.mem_cons.mp h with rfl | hj2
        · omega
        · have := hcons j hj2; omega
    have hnot := hbefore j hj_in_l1
    rw [show pred j = true from decide_eq_true hjbal] at hnot
    exact absurd hnot (by decide)

/-- Fuel-bounded structural helper computing the canonical irreducible balanced-pair decomposition.
-/
def decomposeBalancedPairAux : ℕ → List α × List α → List (List α × List α)
  | 0, _ => []
  | n + 1, p =>
    if IsBalancedPair p then
      let k := firstBalancedCut p
      if k < p.1.length then
        (p.1.take k, p.2.take k) :: decomposeBalancedPairAux n (p.1.drop k, p.2.drop k)
      else [p]
    else []

/-- Computable canonical decomposition of a balanced pair `p : List α × List α` into a list of
irreducible balanced pairs (returning `[]` when `¬ IsBalancedPair p`). -/
def decomposeBalancedPair (p : List α × List α) : List (List α × List α) :=
  decomposeBalancedPairAux p.1.length p

theorem decomposeBalancedPair_def (p : List α × List α) :
    decomposeBalancedPair p = decomposeBalancedPairAux p.1.length p := rfl

/-- Outside balanced pairs, `decomposeBalancedPair` returns `[]`. -/
theorem decomposeBalancedPair_of_not_isBalancedPair {p : List α × List α}
    (hp : ¬ IsBalancedPair p) : decomposeBalancedPair p = [] := by
  rw [decomposeBalancedPair_def]; cases hlen : p.1.length with
  | zero => rfl
  | succ _ => rw [decomposeBalancedPairAux, ite_eq_right hp]

private lemma decomposeBalancedPairAux_spec :
    ∀ (n : ℕ) (p : List α × List α), p.1.length ≤ n → IsBalancedPair p →
      (∀ q ∈ decomposeBalancedPairAux n p, IsIrreducibleBalancedPair q) ∧
        (decomposeBalancedPairAux n p).flatMap Prod.fst = p.1 ∧
        (decomposeBalancedPairAux n p).flatMap Prod.snd = p.2 := by
  intro n; induction n with
  | zero => intro p hlen hp; exact absurd (List.length_pos_of_ne_nil hp.1) (by omega)
  | succ n ih =>
    intro p hlen hp; rw [decomposeBalancedPairAux, ite_eq_left hp]
    set k := firstBalancedCut p; obtain ⟨hk_pos, hk_le, hq_irr⟩ := firstBalancedCut_spec hp
    dsimp only; split_ifs with hlt
    · obtain ⟨hrest_irr, hrest_fst, hrest_snd⟩ := ih (p.1.drop k, p.2.drop k)
        (by rw [List.length_drop]; omega) (hp.drop_of_take hlt hq_irr.isBalancedPair)
      refine ⟨fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hq_irr) (hrest_irr q),
        by simp only [List.flatMap_cons, hrest_fst, List.take_append_drop],
        by simp only [List.flatMap_cons, hrest_snd, List.take_append_drop]⟩
    · have hk_eq : k = p.1.length := by omega
      have hp_eq : (p.1.take k, p.2.take k) = p := by
        rw [hk_eq, List.take_length, hp.length_eq, List.take_length]
      refine ⟨fun q hq ↦ (List.mem_singleton.mp hq) ▸ hp_eq ▸ hq_irr, by simp, by simp⟩

/-- **Decomposition specification**: for every balanced pair `p`, `decomposeBalancedPair p` consists
entirely of irreducible balanced pairs whose componentwise concatenations recover `p.1` and `p.2`.
-/
theorem decomposeBalancedPair_spec {p : List α × List α} (hp : IsBalancedPair p) :
    (∀ q ∈ decomposeBalancedPair p, IsIrreducibleBalancedPair q) ∧
      (decomposeBalancedPair p).flatMap Prod.fst = p.1 ∧
      (decomposeBalancedPair p).flatMap Prod.snd = p.2 :=
  decomposeBalancedPairAux_spec p.1.length p le_rfl hp

omit [Fintype α] in
private lemma eq_of_isIrreducibleBalancedPair_flatMap_eq :
    ∀ (l₁ l₂ : List (List α × List α)),
      (∀ q ∈ l₁, IsIrreducibleBalancedPair q) → (∀ q ∈ l₂, IsIrreducibleBalancedPair q) →
      l₁.flatMap Prod.fst = l₂.flatMap Prod.fst → l₁.flatMap Prod.snd = l₂.flatMap Prod.snd →
      l₁ = l₂ := by
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hfst _; cases l₂ with
    | nil => rfl
    | cons q₂ _ =>
      simp only [List.flatMap_nil, List.flatMap_cons] at hfst
      exact absurd (List.append_eq_nil_iff.mp hfst.symm).1 (hl₂ q₂ (List.mem_cons_self ..)).1.1
  | cons q₁ t₁ ih =>
    intro l₂ hl₁ hl₂ hfst hsnd; cases l₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at hfst
      exact absurd (List.append_eq_nil_iff.mp hfst).1 (hl₁ q₁ (List.mem_cons_self ..)).1.1
    | cons q₂ t₂ =>
      have hq₁ := hl₁ q₁ (List.mem_cons_self ..); have hq₂ := hl₂ q₂ (List.mem_cons_self ..)
      simp only [List.flatMap_cons] at hfst hsnd
      have hlen_eq : q₁.1.length = q₂.1.length := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have htake1 : q₂.1.take q₁.1.length = q₁.1 := by
            have := congrArg (List.take q₁.1.length) hfst
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_append_of_le_length hlt.le] at this
            exact this.symm
          have htake2 : q₂.2.take q₁.1.length = q₁.2 := by
            rw [hq₁.1.length_eq]
            have := congrArg (List.take q₁.2.length) hsnd
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_append_of_le_length
                (by rw [← hq₁.1.length_eq, ← hq₂.1.length_eq]; exact hlt.le)] at this
            exact this.symm
          exact (isIrreducibleBalancedPair_iff_no_proper_prefix.mp hq₂).2 q₁.1.length
            (List.length_pos_of_ne_nil hq₁.1.1) hlt (by rw [htake1, htake2]; exact hq₁.1)
        · have htake1 : q₁.1.take q₂.1.length = q₂.1 := by
            have := congrArg (List.take q₂.1.length) hfst
            rwa [List.take_append_of_le_length hgt.le, List.take_append_of_le_length le_rfl,
              List.take_length] at this
          have htake2 : q₁.2.take q₂.1.length = q₂.2 := by
            rw [hq₂.1.length_eq]
            have := congrArg (List.take q₂.2.length) hsnd
            rwa [List.take_append_of_le_length
                (by rw [← hq₂.1.length_eq, ← hq₁.1.length_eq]; exact hgt.le),
              List.take_append_of_le_length le_rfl, List.take_length] at this
          exact (isIrreducibleBalancedPair_iff_no_proper_prefix.mp hq₁).2 q₂.1.length
            (List.length_pos_of_ne_nil hq₂.1.1) hgt (by rw [htake1, htake2]; exact hq₂.1)
      have hlen2_eq : q₁.2.length = q₂.2.length := by
        rw [← hq₁.1.length_eq, ← hq₂.1.length_eq, hlen_eq]
      obtain ⟨hq_fst, ht_fst⟩ := List.append_inj hfst hlen_eq
      obtain ⟨hq_snd, ht_snd⟩ := List.append_inj hsnd hlen2_eq
      rw [Prod.ext hq_fst hq_snd, ih t₂ (fun q hq ↦ hl₁ q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hl₂ q (List.mem_cons_of_mem _ hq)) ht_fst ht_snd]

omit [Fintype α] in
private lemma isBalancedPair_flatMap_of_ne_nil {l : List (List α × List α)} (hl_ne : l ≠ [])
    (hl : ∀ q ∈ l, IsBalancedPair q) :
    IsBalancedPair (l.flatMap Prod.fst, l.flatMap Prod.snd) := by
  induction l with
  | nil => exact (hl_ne rfl).elim
  | cons q t ih =>
    have hq := hl q (List.mem_cons_self ..)
    cases t with
    | nil => simpa using hq
    | cons q' t' =>
      simpa only [List.flatMap_cons] using hq.append
        (ih (List.cons_ne_nil q' t') fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))

/-- **Uniqueness of irreducible balanced-pair decomposition**: any list `l` of irreducible balanced
pairs whose componentwise concatenations equal `p.1` and `p.2` must equal `decomposeBalancedPair p`.
-/
theorem decomposeBalancedPair_unique {p : List α × List α} {l : List (List α × List α)}
    (hl_irr : ∀ q ∈ l, IsIrreducibleBalancedPair q)
    (hl_fst : l.flatMap Prod.fst = p.1) (hl_snd : l.flatMap Prod.snd = p.2) :
    l = decomposeBalancedPair p := by
  cases l with
  | nil =>
    exact (decomposeBalancedPair_of_not_isBalancedPair fun hp ↦ hp.1 hl_fst.symm).symm
  | cons q t =>
    have hp_bal : IsBalancedPair p := by
      have h := isBalancedPair_flatMap_of_ne_nil (List.cons_ne_nil q t)
        fun r hr ↦ (hl_irr r hr).isBalancedPair
      rwa [hl_fst, hl_snd] at h
    obtain ⟨hdec_irr, hdec_fst, hdec_snd⟩ := decomposeBalancedPair_spec hp_bal
    exact eq_of_isIrreducibleBalancedPair_flatMap_eq (q :: t) (decomposeBalancedPair p)
      hl_irr hdec_irr (hl_fst.trans hdec_fst.symm) (hl_snd.trans hdec_snd.symm)

/-- An irreducible balanced pair decomposes as the singleton list `[p]`. -/
theorem decomposeBalancedPair_of_isIrreducibleBalancedPair {p : List α × List α}
    (hp : IsIrreducibleBalancedPair p) : decomposeBalancedPair p = [p] :=
  (decomposeBalancedPair_unique (l := [p]) (fun _ hq ↦ (List.mem_singleton.mp hq) ▸ hp)
    (by simp) (by simp)).symm

/-- **Multiplicativity of canonical decomposition**: the decomposition of a concatenated balanced
pair is the concatenation of the decompositions. -/
theorem decomposeBalancedPair_append {p q : List α × List α} (hp : IsBalancedPair p)
    (hq : IsBalancedPair q) :
    decomposeBalancedPair (p.1 ++ q.1, p.2 ++ q.2) =
      decomposeBalancedPair p ++ decomposeBalancedPair q := by
  obtain ⟨hp_irr, hp_fst, hp_snd⟩ := decomposeBalancedPair_spec hp
  obtain ⟨hq_irr, hq_fst, hq_snd⟩ := decomposeBalancedPair_spec hq
  exact (decomposeBalancedPair_unique (l := decomposeBalancedPair p ++ decomposeBalancedPair q)
    (fun r hr ↦ (List.mem_append.mp hr).elim (hp_irr r) (hq_irr r))
    (by simp only [List.flatMap_append, hp_fst, hq_fst])
    (by simp only [List.flatMap_append, hp_snd, hq_snd])).symm

end Decomposition

/-! ### 3. Balanced-Pair Lift, Closed Sets, Coincidence Condition, and Algorithm Termination -/

section BalancedLiftAndTermination
variable {α : Type*}

/-- Componentwise action of a substitution `φ : α → List α` on pairs of words. -/
def mapPair (φ : α → List α) (p : List α × List α) : List α × List α :=
  (applyWord φ p.1, applyWord φ p.2)

theorem mapPair_def (φ : α → List α) (p : List α × List α) :
    mapPair φ p = (applyWord φ p.1, applyWord φ p.2) := rfl

@[simp, grind =] theorem mapPair_fst (φ : α → List α) (p : List α × List α) :
    (mapPair φ p).1 = applyWord φ p.1 := rfl

@[simp, grind =] theorem mapPair_snd (φ : α → List α) (p : List α × List α) :
    (mapPair φ p).2 = applyWord φ p.2 := rfl

/-- Iterates of `mapPair φ` act componentwise by `(applyWord φ)^[n]`. -/
theorem mapPair_iterate (φ : α → List α) (n : ℕ) (p : List α × List α) :
    (mapPair φ)^[n] p = ((applyWord φ)^[n] p.1, (applyWord φ)^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      mapPair_def, ih]

/-- Non-erasing substitutions preserve `IsBalancedPair` under `mapPair`. -/
theorem IsBalancedPair.mapPair [DecidableEq α] {φ : α → List α} (hφ : IsNonErasing φ)
    {p : List α × List α} (hp : IsBalancedPair p) : IsBalancedPair (mapPair φ p) :=
  hp.map_applyWord hφ

section Lift
variable [Fintype α] [DecidableEq α]

/-- The *balanced-pair lift* of `φ : α → List α`, mapping `p` to
`decomposeBalancedPair (mapPair φ p)`. -/
def balancedLift (φ : α → List α) (p : List α × List α) : List (List α × List α) :=
  decomposeBalancedPair (mapPair φ p)

theorem balancedLift_def (φ : α → List α) (p : List α × List α) :
    balancedLift φ p = decomposeBalancedPair (mapPair φ p) := rfl

/-- On a coincidence `([a], [a])`, `balancedLift φ` yields the list of letter coincidences along
`φ a`. -/
theorem balancedLift_coincidence (φ : α → List α) (a : α) :
    balancedLift φ ([a], [a]) = (φ a).map fun b ↦ ([b], [b]) := by
  rw [balancedLift_def]
  exact (decomposeBalancedPair_unique (l := (φ a).map fun b ↦ ([b], [b]))
    (fun _ hq ↦ let ⟨b, _, hb⟩ := List.mem_map.mp hq
      hb ▸ IsCoincidence.isIrreducibleBalancedPair ⟨b, rfl⟩)
    (by simp [List.flatMap_map]) (by simp [List.flatMap_map])).symm

private lemma flatMap_applyWord_balancedLift_step {φ : α → List α} (hφ : IsNonErasing φ)
    {l : List (List α × List α)} (hl : ∀ p ∈ l, IsBalancedPair p) :
    (∀ q ∈ applyWord (balancedLift φ) l, IsIrreducibleBalancedPair q) ∧
      (applyWord (balancedLift φ) l).flatMap Prod.fst = applyWord φ (l.flatMap Prod.fst) ∧
      (applyWord (balancedLift φ) l).flatMap Prod.snd = applyWord φ (l.flatMap Prod.snd) := by
  induction l with
  | nil => simp
  | cons p t ih =>
    obtain ⟨hp_irr, hp_fst, hp_snd⟩ :=
      decomposeBalancedPair_spec ((hl p (List.mem_cons_self ..)).mapPair hφ)
    obtain ⟨ht_irr, ht_fst, ht_snd⟩ := ih fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
    refine ⟨fun q hq ↦ (List.mem_append.mp (by rwa [applyWord_cons] at hq)).elim
      (hp_irr q) (ht_irr q), ?_, ?_⟩
    · rw [applyWord_cons, List.flatMap_append, List.flatMap_cons, applyWord_append, ht_fst]
      simpa [balancedLift_def] using congrArg (· ++ applyWord φ (t.flatMap Prod.fst)) hp_fst
    · rw [applyWord_cons, List.flatMap_append, List.flatMap_cons, applyWord_append, ht_snd]
      simpa [balancedLift_def] using congrArg (· ++ applyWord φ (t.flatMap Prod.snd)) hp_snd

private lemma flatMap_applyWord_balancedLift_iterate_aux {φ : α → List α} (hφ : IsNonErasing φ)
    {l : List (List α × List α)} (hl : ∀ p ∈ l, IsBalancedPair p) (n : ℕ) :
    (∀ p ∈ (applyWord (balancedLift φ))^[n] l, IsBalancedPair p) ∧
      ((applyWord (balancedLift φ))^[n] l).flatMap Prod.fst =
        (applyWord φ)^[n] (l.flatMap Prod.fst) ∧
      ((applyWord (balancedLift φ))^[n] l).flatMap Prod.snd =
        (applyWord φ)^[n] (l.flatMap Prod.snd) := by
  induction n with
  | zero => exact ⟨hl, rfl, rfl⟩
  | succ _ ih =>
    obtain ⟨hbal, hfst, hsnd⟩ := ih
    obtain ⟨hirr, hfst', hsnd'⟩ := flatMap_applyWord_balancedLift_step hφ hbal
    exact ⟨fun q hq ↦ (hirr q (by rwa [Function.iterate_succ_apply'] at hq)).isBalancedPair,
      by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfst', hfst],
      by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsnd', hsnd]⟩

/-- First projection commutes with iterating the balanced-pair lift on any list of balanced pairs.
-/
theorem flatMap_fst_applyWord_balancedLift_iterate {φ : α → List α} (hφ : IsNonErasing φ)
    (n : ℕ) {l : List (List α × List α)} (hl : ∀ p ∈ l, IsBalancedPair p) :
    ((applyWord (balancedLift φ))^[n] l).flatMap Prod.fst =
      (applyWord φ)^[n] (l.flatMap Prod.fst) :=
  (flatMap_applyWord_balancedLift_iterate_aux hφ hl n).2.1

/-- Second projection commutes with iterating the balanced-pair lift on any list of balanced pairs.
-/
theorem flatMap_snd_applyWord_balancedLift_iterate {φ : α → List α} (hφ : IsNonErasing φ)
    (n : ℕ) {l : List (List α × List α)} (hl : ∀ p ∈ l, IsBalancedPair p) :
    ((applyWord (balancedLift φ))^[n] l).flatMap Prod.snd =
      (applyWord φ)^[n] (l.flatMap Prod.snd) :=
  (flatMap_applyWord_balancedLift_iterate_aux hφ hl n).2.2

/-- Iterating `applyWord (balancedLift φ)` on `decomposeBalancedPair p` computes the canonical
irreducible decomposition of `(mapPair φ)^[n] p`. -/
theorem applyWord_balancedLift_iterate_decomposeBalancedPair {φ : α → List α}
    (hφ : IsNonErasing φ) (n : ℕ) {p : List α × List α} (hp : IsBalancedPair p) :
    (applyWord (balancedLift φ))^[n] (decomposeBalancedPair p) =
      decomposeBalancedPair ((mapPair φ)^[n] p) := by
  obtain ⟨hdec_irr, hdec_fst, hdec_snd⟩ := decomposeBalancedPair_spec hp
  have hdec_bal : ∀ q ∈ decomposeBalancedPair p, IsBalancedPair q :=
    fun q hq ↦ (hdec_irr q hq).isBalancedPair
  have hirr_n : ∀ q ∈ (applyWord (balancedLift φ))^[n] (decomposeBalancedPair p),
      IsIrreducibleBalancedPair q := by
    induction n with
    | zero => exact hdec_irr
    | succ _ ih =>
      intro q hq; rw [Function.iterate_succ_apply'] at hq
      exact (flatMap_applyWord_balancedLift_step hφ fun r hr ↦ (ih r hr).isBalancedPair).1 q hq
  refine decomposeBalancedPair_unique hirr_n ?_ ?_
  · rw [flatMap_fst_applyWord_balancedLift_iterate hφ n hdec_bal, hdec_fst, mapPair_iterate]
  · rw [flatMap_snd_applyWord_balancedLift_iterate hφ n hdec_bal, hdec_snd, mapPair_iterate]

/-- A finite set `Γ` of pairs is *balanced-pair closed* for `φ` if every `p ∈ Γ` is an irreducible
balanced pair and every factor in `balancedLift φ p` belongs to `Γ`. -/
def IsBalancedPairClosed (φ : α → List α) (Γ : Finset (List α × List α)) : Prop :=
  (∀ p ∈ Γ, IsIrreducibleBalancedPair p) ∧ ∀ p ∈ Γ, ∀ q ∈ balancedLift φ p, q ∈ Γ

theorem isBalancedPairClosed_def (φ : α → List α) (Γ : Finset (List α × List α)) :
    IsBalancedPairClosed φ Γ =
      ((∀ p ∈ Γ, IsIrreducibleBalancedPair p) ∧ ∀ p ∈ Γ, ∀ q ∈ balancedLift φ p, q ∈ Γ) := rfl

@[simp, grind =] theorem isBalancedPairClosed_iff {φ : α → List α}
    {Γ : Finset (List α × List α)} :
    IsBalancedPairClosed φ Γ ↔
      (∀ p ∈ Γ, IsIrreducibleBalancedPair p) ∧ ∀ p ∈ Γ, ∀ q ∈ balancedLift φ p, q ∈ Γ := Iff.rfl

/-- Iterates of `applyWord (balancedLift φ)` preserve membership in a balanced-pair closed set `Γ`.
-/
theorem IsBalancedPairClosed.mem_applyWord_balancedLift_iterate {φ : α → List α}
    {Γ : Finset (List α × List α)} (hΓ : IsBalancedPairClosed φ Γ) (n : ℕ)
    {l : List (List α × List α)} (hl : ∀ p ∈ l, p ∈ Γ) :
    ∀ q ∈ (applyWord (balancedLift φ))^[n] l, q ∈ Γ := by
  induction n with
  | zero => exact hl
  | succ _ ih =>
    intro q hq; rw [Function.iterate_succ_apply', applyWord_def, List.mem_flatMap] at hq
    rcases hq with ⟨r, hr, hqr⟩; exact hΓ.2 r (ih r hr) q hqr

/-- A finite set `Γ` satisfies the *coincidence condition* for `φ` if `Γ` is balanced-pair closed
for `φ` and for every `p ∈ Γ` there exists `k : ℕ` such that `(applyWord (balancedLift φ))^[k] [p]`
contains a coincidence. -/
def SatisfiesCoincidenceCondition (φ : α → List α) (Γ : Finset (List α × List α)) : Prop :=
  IsBalancedPairClosed φ Γ ∧
    ∀ p ∈ Γ, ∃ k : ℕ, ∃ q ∈ (applyWord (balancedLift φ))^[k] [p], IsCoincidence q

theorem satisfiesCoincidenceCondition_def (φ : α → List α) (Γ : Finset (List α × List α)) :
    SatisfiesCoincidenceCondition φ Γ =
      (IsBalancedPairClosed φ Γ ∧
        ∀ p ∈ Γ, ∃ k : ℕ, ∃ q ∈ (applyWord (balancedLift φ))^[k] [p], IsCoincidence q) := rfl

@[simp, grind =] theorem satisfiesCoincidenceCondition_iff {φ : α → List α}
    {Γ : Finset (List α × List α)} :
    SatisfiesCoincidenceCondition φ Γ ↔
      IsBalancedPairClosed φ Γ ∧
        ∀ p ∈ Γ, ∃ k : ℕ, ∃ q ∈ (applyWord (balancedLift φ))^[k] [p], IsCoincidence q := Iff.rfl

end Lift

/-- A word `x : List α` is a *nonempty prefix* of `u : ℕ → α` if `x ≠ []` and
`InfiniteWord.infSlice u 0 x.length = x`. -/
def IsNonemptyPrefix (x : List α) (u : ℕ → α) : Prop :=
  x ≠ [] ∧ InfiniteWord.infSlice u 0 x.length = x

theorem isNonemptyPrefix_def (x : List α) (u : ℕ → α) :
    IsNonemptyPrefix x u = (x ≠ [] ∧ InfiniteWord.infSlice u 0 x.length = x) := rfl

@[simp, grind =] theorem isNonemptyPrefix_iff {x : List α} {u : ℕ → α} :
    IsNonemptyPrefix x u ↔ x ≠ [] ∧ InfiniteWord.infSlice u 0 x.length = x := Iff.rfl

/-- Positions `i < j` form a *consecutive occurrence* of `x` in `u` if `x` occurs at both `i` and
`j` and at no strictly intermediate position `i < k < j`. -/
def IsConsecutiveOccurrence (u : ℕ → α) (x : List α) (i j : ℕ) : Prop :=
  i < j ∧ InfiniteWord.infSlice u i x.length = x ∧ InfiniteWord.infSlice u j x.length = x ∧
    ∀ k : ℕ, i < k → k < j → InfiniteWord.infSlice u k x.length ≠ x

theorem isConsecutiveOccurrence_def (u : ℕ → α) (x : List α) (i j : ℕ) :
    IsConsecutiveOccurrence u x i j =
      (i < j ∧ InfiniteWord.infSlice u i x.length = x ∧ InfiniteWord.infSlice u j x.length = x ∧
        ∀ k : ℕ, i < k → k < j → InfiniteWord.infSlice u k x.length ≠ x) := rfl

@[simp, grind =] theorem isConsecutiveOccurrence_iff {u : ℕ → α} {x : List α} {i j : ℕ} :
    IsConsecutiveOccurrence u x i j ↔
      i < j ∧ InfiniteWord.infSlice u i x.length = x ∧ InfiniteWord.infSlice u j x.length = x ∧
        ∀ k : ℕ, i < k → k < j → InfiniteWord.infSlice u k x.length ≠ x := Iff.rfl

/-- In a uniformly recurrent one-sided word `u`, every occurrence of `x` at `i` is followed by a
consecutive occurrence at some `j > i`. -/
theorem exists_isConsecutiveOccurrence_of_isUniformlyRecurrent {u : ℕ → α}
    (hu : InfiniteWord.IsUniformlyRecurrentOneSided u) {x : List α} {i : ℕ}
    (hi : InfiniteWord.infSlice u i x.length = x) :
    ∃ j : ℕ, IsConsecutiveOccurrence u x i j := by
  classical
  have hex : ∃ j : ℕ, i < j ∧ InfiniteWord.infSlice u j x.length = x :=
    let ⟨j, hjge, hj⟩ := hu.isRecurrentOneSided x ⟨i, hi⟩ (i + 1); ⟨j, by omega, hj⟩
  obtain ⟨hij, hj⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hij, hi, hj, fun k hik hkj hkx ↦ Nat.find_min hex hkj ⟨hik, hkx⟩⟩

/-- The set of *return balanced pairs* of a word `x` in `u`: for each consecutive occurrence
`i < j` of `x` in `u`, the pair `(u[i .. j), u[i + |x| .. j + |x|))` (equivalently `(x y, y x)`
when disjoint, and still balanced via `w ++ x = x ++ w'` when `x` self-overlaps). -/
def returnBalancedPairs (u : ℕ → α) (x : List α) : Set (List α × List α) :=
  {p | ∃ i j : ℕ, IsConsecutiveOccurrence u x i j ∧
    p = (InfiniteWord.infSlice u i (j - i), InfiniteWord.infSlice u (i + x.length) (j - i))}

theorem returnBalancedPairs_def (u : ℕ → α) (x : List α) :
    returnBalancedPairs u x =
      {p | ∃ i j : ℕ, IsConsecutiveOccurrence u x i j ∧
        p = (InfiniteWord.infSlice u i (j - i), InfiniteWord.infSlice u (i + x.length) (j - i))} :=
  rfl

@[simp, grind =] theorem mem_returnBalancedPairs_iff {u : ℕ → α} {x : List α}
    {p : List α × List α} :
    p ∈ returnBalancedPairs u x ↔
      ∃ i j : ℕ, IsConsecutiveOccurrence u x i j ∧
        p = (InfiniteWord.infSlice u i (j - i), InfiniteWord.infSlice u (i + x.length) (j - i)) :=
  Iff.rfl

/-- **Self-overlap-safe balance of return pairs**: every `p ∈ returnBalancedPairs u x` satisfies
`p.1 ++ x = x ++ p.2` and is therefore a balanced pair, even when consecutive occurrences of `x`
overlap (`i < j < i + x.length`). -/
theorem isBalancedPair_of_mem_returnBalancedPairs [DecidableEq α] {u : ℕ → α} {x : List α}
    {p : List α × List α} (hp : p ∈ returnBalancedPairs u x) : IsBalancedPair p := by
  rcases hp with ⟨i, j, ⟨hij, hi, hj, _⟩, rfl⟩
  have hcomm : InfiniteWord.infSlice u i (j - i) ++ x =
      x ++ InfiniteWord.infSlice u (i + x.length) (j - i) := by
    calc InfiniteWord.infSlice u i (j - i) ++ x
        = InfiniteWord.infSlice u i (j - i) ++ InfiniteWord.infSlice u (i + (j - i)) x.length := by
          rw [Nat.add_sub_cancel' hij.le, hj]
      _ = InfiniteWord.infSlice u i ((j - i) + x.length) := (InfiniteWord.infSlice_add u i _ _).symm
      _ = InfiniteWord.infSlice u i (x.length + (j - i)) := by rw [Nat.add_comm]
      _ = InfiniteWord.infSlice u i x.length ++ InfiniteWord.infSlice u (i + x.length) (j - i) :=
          InfiniteWord.infSlice_add u i _ _
      _ = x ++ InfiniteWord.infSlice u (i + x.length) (j - i) := by rw [hi]
  refine ⟨List.ne_nil_of_length_pos (by simp; omega),
    List.ne_nil_of_length_pos (by simp; omega), fun a ↦ ?_⟩
  have hcnt := congrArg (List.count a) hcomm; simp only [List.count_append] at hcnt
  dsimp only; omega

/-- For any uniformly recurrent one-sided word `u` and nonempty prefix `x`,
`returnBalancedPairs u x` is nonempty. -/
theorem returnBalancedPairs_nonempty_of_isUniformlyRecurrent {u : ℕ → α}
    (hu : InfiniteWord.IsUniformlyRecurrentOneSided u) {x : List α} (hx : IsNonemptyPrefix x u) :
    (returnBalancedPairs u x).Nonempty :=
  let ⟨j, hj⟩ := exists_isConsecutiveOccurrence_of_isUniformlyRecurrent hu hx.2; ⟨_, 0, j, hj, rfl⟩

/-- The balanced-pair algorithm for `φ` on fixed point `u` and input prefix `x` *terminates with
coincidence* if `x` is a nonempty prefix of `u` and there exists a finite set `Γ` of irreducible
balanced pairs satisfying the coincidence condition for `φ` and covering the canonical
decompositions of all return balanced pairs in `returnBalancedPairs u x`. -/
def TerminatesWithCoincidence [Fintype α] [DecidableEq α] (φ : α → List α) (u : ℕ → α)
    (x : List α) : Prop :=
  IsNonemptyPrefix x u ∧
    ∃ Γ : Finset (List α × List α),
      SatisfiesCoincidenceCondition φ Γ ∧
        ∀ p ∈ returnBalancedPairs u x, ∀ q ∈ decomposeBalancedPair p, q ∈ Γ

theorem terminatesWithCoincidence_def [Fintype α] [DecidableEq α] (φ : α → List α) (u : ℕ → α)
    (x : List α) :
    TerminatesWithCoincidence φ u x =
      (IsNonemptyPrefix x u ∧
        ∃ Γ : Finset (List α × List α),
          SatisfiesCoincidenceCondition φ Γ ∧
            ∀ p ∈ returnBalancedPairs u x, ∀ q ∈ decomposeBalancedPair p, q ∈ Γ) := rfl

@[simp, grind =] theorem terminatesWithCoincidence_iff [Fintype α] [DecidableEq α] {φ : α → List α}
    {u : ℕ → α} {x : List α} :
    TerminatesWithCoincidence φ u x ↔
      IsNonemptyPrefix x u ∧
        ∃ Γ : Finset (List α × List α),
          SatisfiesCoincidenceCondition φ Γ ∧
            ∀ p ∈ returnBalancedPairs u x, ∀ q ∈ decomposeBalancedPair p, q ∈ Γ := Iff.rfl

/-- If `Γ` is balanced-pair closed and covers `decomposeBalancedPair p` for a balanced pair `p`,
then `Γ` contains every irreducible factor of `(mapPair φ)^[k] p` for every `k : ℕ`. -/
theorem IsBalancedPairClosed.mem_decomposeBalancedPair_mapPair_iterate [Fintype α] [DecidableEq α]
    {φ : α → List α} (hφ : IsNonErasing φ) {Γ : Finset (List α × List α)}
    (hΓ : IsBalancedPairClosed φ Γ) {p : List α × List α} (hp : IsBalancedPair p)
    (hcov : ∀ q ∈ decomposeBalancedPair p, q ∈ Γ) (k : ℕ) :
    ∀ r ∈ decomposeBalancedPair ((mapPair φ)^[k] p), r ∈ Γ := by
  rw [← applyWord_balancedLift_iterate_decomposeBalancedPair hφ k hp]
  exact hΓ.mem_applyWord_balancedLift_iterate k hcov

end BalancedLiftAndTermination

/-! ### 4. Concrete Balanced-Pair Witnesses -/

section Witnesses

/-- The trivial coincidence finset associated with `φ : α → List α`, consisting of all letter
coincidences `([b], [b])` where `b` occurs in some `φ a`. -/
def trivialCoincidenceFinset {α : Type*} [Fintype α] [DecidableEq α] (φ : α → List α) :
    Finset (List α × List α) :=
  Finset.univ.biUnion fun a : α ↦ (φ a).toFinset.image fun b ↦ ([b], [b])

theorem trivialCoincidenceFinset_def {α : Type*} [Fintype α] [DecidableEq α] (φ : α → List α) :
    trivialCoincidenceFinset φ =
      Finset.univ.biUnion fun a : α ↦ (φ a).toFinset.image fun b ↦ ([b], [b]) := rfl

@[simp, grind =] theorem mem_trivialCoincidenceFinset_iff {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → List α} {p : List α × List α} :
    p ∈ trivialCoincidenceFinset φ ↔ ∃ a b : α, b ∈ φ a ∧ p = ([b], [b]) := by
  simp only [trivialCoincidenceFinset_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, List.mem_toFinset]
  exact ⟨fun ⟨a, b, hb, h⟩ ↦ ⟨a, b, hb, h.symm⟩, fun ⟨a, b, hb, h⟩ ↦ ⟨a, b, hb, h.symm⟩⟩

/-- Every substitution `φ` satisfies `SatisfiesCoincidenceCondition φ (trivialCoincidenceFinset φ)`
unconditionally, witnessing why return-pair coverage in `TerminatesWithCoincidence` is essential. -/
theorem satisfiesCoincidenceCondition_trivialCoincidenceFinset {α : Type*} [Fintype α]
    [DecidableEq α] (φ : α → List α) :
    SatisfiesCoincidenceCondition φ (trivialCoincidenceFinset φ) := by
  refine ⟨⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rcases mem_trivialCoincidenceFinset_iff.mp hp with ⟨_, b, _, rfl⟩
    exact IsCoincidence.isIrreducibleBalancedPair ⟨b, rfl⟩
  · rcases mem_trivialCoincidenceFinset_iff.mp hp with ⟨_, b, _, rfl⟩
    rw [balancedLift_coincidence] at hq
    rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
    exact mem_trivialCoincidenceFinset_iff.mpr ⟨b, c, hc, rfl⟩
  · rcases mem_trivialCoincidenceFinset_iff.mp hp with ⟨_, b, _, rfl⟩
    exact ⟨0, ([b], [b]), List.mem_singleton_self _, ⟨b, rfl⟩⟩

end Witnesses
end SymbolicDynamics.Substitution

namespace PaperLib.SymbolicDynamics.Substitution

open _root_.SymbolicDynamics.Substitution InfiniteWord

variable {α : Type*}

/-- Every iterate of a non-erasing substitution sends a balanced pair to a balanced pair. -/
theorem isBalancedPair_mapPair_iterate [DecidableEq α] {φ : α → List α}
    (hne : IsNonErasing φ) {p : List α × List α} (hp : IsBalancedPair p) (k : ℕ) :
    IsBalancedPair ((mapPair φ)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.mapPair hne

/-- On a subsingleton alphabet, every non-erasing substitution satisfies the balanced-pair
termination criterion for every nonempty prefix of any one-sided word. -/
theorem terminatesWithCoincidence_of_subsingleton [Fintype α] [DecidableEq α] [Subsingleton α]
    {φ : α → List α} (hne : IsNonErasing φ) {u : ℕ → α} {x : List α}
    (hx : IsNonemptyPrefix x u) : TerminatesWithCoincidence φ u x := by
  have hconst (i : ℕ) : u i = u 0 := Subsingleton.elim _ _
  refine ⟨hx, trivialCoincidenceFinset φ,
    satisfiesCoincidenceCondition_trivialCoincidenceFinset φ, ?_⟩
  rintro p ⟨i, j, ⟨hij, _, _, hmid⟩, rfl⟩ q hq
  have hj : j = i + 1 := by
    by_contra h
    apply hmid (i + 1) (Nat.lt_succ_self i) (by omega)
    exact List.ext_getElem (by simp) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hc : IsCoincidence ([u 0], [u 0]) := ⟨u 0, rfl⟩
  simp only [hj, Nat.add_sub_cancel_left, infSlice_one,
    hconst i, hconst (i + x.length), decomposeBalancedPair_of_isIrreducibleBalancedPair
      hc.isIrreducibleBalancedPair, List.mem_singleton] at hq
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne (u 0))
  exact mem_trivialCoincidenceFinset_iff.mpr ⟨u 0, u 0, Subsingleton.elim b (u 0) ▸ hb, hq⟩

end PaperLib.SymbolicDynamics.Substitution

namespace SymbolicDynamics.Substitution

section Witnesses

open PaperLib.SymbolicDynamics.Substitution in
/-- On `Fin 1`, the balanced-pair algorithm terminates with coincidence on `[0]` for
every non-erasing substitution `φ` and every one-sided word `u`. -/
theorem terminatesWithCoincidence_of_fin_one {φ : Fin 1 → List (Fin 1)} (hφ : IsNonErasing φ)
    (u : ℕ → Fin 1) : TerminatesWithCoincidence φ u [(0 : Fin 1)] :=
  terminatesWithCoincidence_of_subsingleton hφ ⟨by simp, by simp [Subsingleton.elim (u 0) 0]⟩

private lemma applyWord_fibonacciSubstitution_getElem_zero {w : List (Fin 2)}
    (h : 0 < (applyWord fibonacciSubstitution w).length) :
    (applyWord fibonacciSubstitution w)[0] = 0 := by
  cases w with
  | nil => simp at h
  | cons a _ => match a with | 0 => rfl | 1 => rfl

private lemma applyWord_fibonacciSubstitution_no_adj_one (w : List (Fin 2)) (i : ℕ)
    (h : i + 1 < (applyWord fibonacciSubstitution w).length) :
    ¬ ((applyWord fibonacciSubstitution w)[i] = 1 ∧
        (applyWord fibonacciSubstitution w)[i + 1] = 1) := by
  induction w generalizing i with
  | nil => simp at h
  | cons a ws ih =>
    match a with
    | 0 =>
      cases i with
      | zero => simp
      | succ j =>
        cases j with
        | zero =>
          simp only [applyWord_cons, fibonacciSubstitution_zero, List.cons_append, List.nil_append,
            List.getElem_cons_succ, List.getElem_cons_zero, true_and]
          have hpos : 0 < (applyWord fibonacciSubstitution ws).length := by
            simp only [applyWord_cons, fibonacciSubstitution_zero, List.cons_append,
              List.nil_append, List.length_cons] at h; omega
          rw [applyWord_fibonacciSubstitution_getElem_zero hpos]; decide
        | succ k =>
          simpa only [applyWord_cons, fibonacciSubstitution_zero, List.cons_append,
            List.nil_append, List.getElem_cons_succ] using ih k (by
              simp only [applyWord_cons, fibonacciSubstitution_zero, List.cons_append,
                List.nil_append, List.length_cons] at h; omega)
    | 1 =>
      cases i with
      | zero => simp
      | succ j =>
        simpa only [applyWord_cons, fibonacciSubstitution_one, List.cons_append, List.nil_append,
          List.getElem_cons_succ] using ih j (by
            simp only [applyWord_cons, fibonacciSubstitution_one, List.cons_append,
              List.nil_append, List.length_cons] at h; omega)

private lemma fibonacciFixedPoint_no_adj_one (k : ℕ) :
    ¬ (prolongFixedPoint fibonacciSubstitution 0 k = 1 ∧
        prolongFixedPoint fibonacciSubstitution 0 (k + 1) = 1) := by
  have hprol := isProlongableAt_fibonacciSubstitution
  have hlen1 : k + 1 < ((applyWord fibonacciSubstitution)^[k + 1] [0]).length := by
    have hinc : ∀ n : ℕ, n < ((applyWord fibonacciSubstitution)^[n] [0]).length := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply, applyWord_singleton, fibonacciSubstitution_zero,
          show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, applyWord_iterate_append,
          List.length_append]
        have := List.length_pos_of_ne_nil
          (hprol.1.applyWord_iterate_ne_nil m (List.cons_ne_nil 1 [])); omega
    exact hinc (k + 1)
  rw [prolongFixedPoint_eq_getElem hprol (Nat.lt_of_succ_lt hlen1),
    prolongFixedPoint_eq_getElem hprol hlen1]
  have hno := applyWord_fibonacciSubstitution_no_adj_one ((applyWord fibonacciSubstitution)^[k] [0])
    k (by rwa [← Function.iterate_succ_apply' (applyWord fibonacciSubstitution) k])
  simpa only [← Function.iterate_succ_apply' (applyWord fibonacciSubstitution) k] using hno

/-- Explicit `4`-element balanced-pair finset for `fibonacciSubstitution`:
`{([0], [0]), ([1], [1]), ([0, 1], [1, 0]), ([1, 0], [0, 1])}`. -/
def fibonacciBalancedPairs : Finset (List (Fin 2) × List (Fin 2)) :=
  {([0], [0]), ([1], [1]), ([0, 1], [1, 0]), ([1, 0], [0, 1])}

theorem fibonacciBalancedPairs_def :
    fibonacciBalancedPairs = {([0], [0]), ([1], [1]), ([0, 1], [1, 0]), ([1, 0], [0, 1])} := rfl

/-- `([0, 1], [1, 0])` is a mismatch over `Fin 2`. -/
theorem isMismatch_fin_two_zero_one :
    IsMismatch (([0, 1], [1, 0]) : List (Fin 2) × List (Fin 2)) := by
  refine ⟨isIrreducibleBalancedPair_iff_no_proper_prefix.mpr
    ⟨⟨by decide, by decide, fun a ↦ by fin_cases a <;> decide⟩, fun k hk0 hk2 hbal ↦ ?_⟩,
    fun ⟨_, ha⟩ ↦ by
      have := congrArg (fun p : List (Fin 2) × List (Fin 2) ↦ p.1.length) ha; simp at this⟩
  have hk1 : k = 1 := by simp at hk2; omega
  subst hk1; have h0 := hbal.2.2 0; simp at h0

/-- `([1, 0], [0, 1])` is a mismatch over `Fin 2`. -/
theorem isMismatch_fin_two_one_zero :
    IsMismatch (([1, 0], [0, 1]) : List (Fin 2) × List (Fin 2)) := by
  refine ⟨isIrreducibleBalancedPair_iff_no_proper_prefix.mpr
    ⟨⟨by decide, by decide, fun a ↦ by fin_cases a <;> decide⟩, fun k hk0 hk2 hbal ↦ ?_⟩,
    fun ⟨_, ha⟩ ↦ by
      have := congrArg (fun p : List (Fin 2) × List (Fin 2) ↦ p.1.length) ha; simp at this⟩
  have hk1 : k = 1 := by simp at hk2; omega
  subst hk1; have h0 := hbal.2.2 0; simp at h0

/-- The `4`-element Fibonacci balanced-pair set `fibonacciBalancedPairs` satisfies the coincidence
condition for `fibonacciSubstitution`. -/
theorem satisfiesCoincidenceCondition_fibonacciSubstitution :
    SatisfiesCoincidenceCondition fibonacciSubstitution fibonacciBalancedPairs := by
  have hirr01 := isMismatch_fin_two_zero_one.1
  have hirr10 := isMismatch_fin_two_one_zero.1
  have hlift0 : balancedLift fibonacciSubstitution ([0], [0]) = [([0], [0]), ([1], [1])] := by
    rw [balancedLift_coincidence]; rfl
  have hlift1 : balancedLift fibonacciSubstitution ([1], [1]) = [([0], [0])] := by
    rw [balancedLift_coincidence]; rfl
  have hlift01 : balancedLift fibonacciSubstitution ([0, 1], [1, 0]) =
      [([0], [0]), ([1, 0], [0, 1])] := by
    rw [balancedLift_def]
    refine (decomposeBalancedPair_unique (l := [([0], [0]), ([1, 0], [0, 1])]) ?_
      (by decide) (by decide)).symm
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact IsCoincidence.isIrreducibleBalancedPair ⟨0, rfl⟩
    · exact hirr10
  have hlift10 : balancedLift fibonacciSubstitution ([1, 0], [0, 1]) =
      [([0], [0]), ([0, 1], [1, 0])] := by
    rw [balancedLift_def]
    refine (decomposeBalancedPair_unique (l := [([0], [0]), ([0, 1], [1, 0])]) ?_
      (by decide) (by decide)).symm
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact IsCoincidence.isIrreducibleBalancedPair ⟨0, rfl⟩
    · exact hirr01
  refine ⟨⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · simp only [fibonacciBalancedPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact IsCoincidence.isIrreducibleBalancedPair ⟨0, rfl⟩
    · exact IsCoincidence.isIrreducibleBalancedPair ⟨1, rfl⟩
    · exact hirr01
    · exact hirr10
  · simp only [fibonacciBalancedPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hlift0] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> tauto
    · rw [hlift1] at hq; simp only [List.mem_singleton] at hq; subst hq; tauto
    · rw [hlift01] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> tauto
    · rw [hlift10] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> tauto
  · simp only [fibonacciBalancedPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, ([0], [0]), List.mem_singleton_self _, ⟨0, rfl⟩⟩
    · exact ⟨0, ([1], [1]), List.mem_singleton_self _, ⟨1, rfl⟩⟩
    · exact ⟨1, ([0], [0]), by simp [hlift01], ⟨0, rfl⟩⟩
    · exact ⟨1, ([0], [0]), by simp [hlift10], ⟨0, rfl⟩⟩

/-- **Fibonacci termination theorem**: the balanced-pair algorithm for `fibonacciSubstitution` on
its fixed point `prolongFixedPoint fibonacciSubstitution 0` and prefix `[0]` terminates with
coincidence via the `4`-element finset `fibonacciBalancedPairs`. -/
theorem terminatesWithCoincidence_fibonacciSubstitution :
    TerminatesWithCoincidence fibonacciSubstitution
      (prolongFixedPoint fibonacciSubstitution 0) [(0 : Fin 2)] := by
  set u := prolongFixedPoint fibonacciSubstitution 0
  refine ⟨⟨List.cons_ne_nil 0 [], by simp [u]⟩, fibonacciBalancedPairs,
    satisfiesCoincidenceCondition_fibonacciSubstitution, ?_⟩
  rintro p ⟨i, j, ⟨hij, hi, hj, hmid⟩, rfl⟩ q hq
  have hui : u i = 0 := by simpa [InfiniteWord.infSlice_one] using hi
  have huj : u j = 0 := by simpa [InfiniteWord.infSlice_one] using hj
  match hnext : u (i + 1) with
  | 0 =>
    have hj_eq : j = i + 1 := by
      by_contra hne
      exact hmid (i + 1) (Nat.lt_succ_self i) (by omega)
        (by simp [InfiniteWord.infSlice_one, hnext])
    have hp_eq : (InfiniteWord.infSlice u i (j - i),
        InfiniteWord.infSlice u (i + ([(0 : Fin 2)] : List (Fin 2)).length) (j - i)) =
        ([0], [0]) := by
      rw [hj_eq, Nat.add_sub_cancel_left]; simp [InfiniteWord.infSlice_one, hui, hnext]
    rw [hp_eq, decomposeBalancedPair_of_isIrreducibleBalancedPair
      (IsCoincidence.isIrreducibleBalancedPair ⟨0, rfl⟩)] at hq
    rcases List.mem_singleton.mp hq with rfl; simp [fibonacciBalancedPairs_def]
  | 1 =>
    have hu2 : u (i + 2) = 0 := by
      match h2 : u (i + 2) with
      | 0 => rfl
      | 1 => exact absurd ⟨hnext, h2⟩ (fibonacciFixedPoint_no_adj_one (i + 1))
    have hj_ne1 : j ≠ i + 1 := fun h ↦ by rw [h, hnext] at huj; exact absurd huj (by decide)
    have hj_eq : j = i + 2 := by
      by_contra hne
      exact hmid (i + 2) (by omega) (by omega) (by simp [InfiniteWord.infSlice_one, hu2])
    have hp_eq : (InfiniteWord.infSlice u i (j - i),
        InfiniteWord.infSlice u (i + ([(0 : Fin 2)] : List (Fin 2)).length) (j - i)) =
        ([0, 1], [1, 0]) := by
      rw [hj_eq, show i + 2 - i = 2 by omega,
        show ([(0 : Fin 2)] : List (Fin 2)).length = 1 from rfl]
      have hs1 : InfiniteWord.infSlice u i 2 = [u i, u (i + 1)] := by
        simpa [InfiniteWord.infSlice_one] using InfiniteWord.infSlice_add u i 1 1
      have hs2 : InfiniteWord.infSlice u (i + 1) 2 = [u (i + 1), u (i + 2)] := by
        simpa [InfiniteWord.infSlice_one, Nat.add_assoc] using
          InfiniteWord.infSlice_add u (i + 1) 1 1
      rw [hs1, hs2, hui, hnext, hu2]
    rw [hp_eq,
      decomposeBalancedPair_of_isIrreducibleBalancedPair isMismatch_fin_two_zero_one.1] at hq
    rcases List.mem_singleton.mp hq with rfl; simp [fibonacciBalancedPairs_def]

/-- **Necessity of return-pair coverage**: although `trivialCoincidenceFinset fibonacciSubstitution`
satisfies `SatisfiesCoincidenceCondition`, it fails to cover the return balanced pair
`([0, 1], [1, 0])` of `prolongFixedPoint fibonacciSubstitution 0` for prefix `[0]`. -/
theorem not_covered_trivialCoincidenceFinset_fibonacci :
    ¬ ∀ p ∈ returnBalancedPairs (prolongFixedPoint fibonacciSubstitution 0) [(0 : Fin 2)],
        ∀ q ∈ decomposeBalancedPair p, q ∈ trivialCoincidenceFinset fibonacciSubstitution := by
  intro hcov; let u := prolongFixedPoint fibonacciSubstitution 0
  have hprol := isProlongableAt_fibonacciSubstitution
  have hu0 : u 0 = 0 := prolongFixedPoint_zero _ _
  have hu1 : u 1 = 1 := by
    simpa [u] using prolongFixedPoint_eq_getElem hprol (n := 1) (k := 1) (by decide)
  have hu2 : u 2 = 0 := by
    simpa [u] using prolongFixedPoint_eq_getElem hprol (n := 2) (k := 2) (by decide)
  have hcons : IsConsecutiveOccurrence u [0] 0 2 :=
    ⟨by decide, by simp [InfiniteWord.infSlice_one, hu0], by simp [InfiniteWord.infSlice_one, hu2],
      fun k hk0 hk2 hkx ↦ by
        have hk1 : k = 1 := by omega
        subst hk1; simp [InfiniteWord.infSlice_one, hu1] at hkx⟩
  have hmem : (([0, 1], [1, 0]) : List (Fin 2) × List (Fin 2)) ∈ returnBalancedPairs u [0] := by
    refine ⟨0, 2, hcons, ?_⟩
    have hs1 : InfiniteWord.infSlice u 0 2 = [u 0, u 1] := by
      simpa [InfiniteWord.infSlice_one] using InfiniteWord.infSlice_add u 0 1 1
    have hs2 : InfiniteWord.infSlice u 1 2 = [u 1, u 2] := by
      simpa [InfiniteWord.infSlice_one] using InfiniteWord.infSlice_add u 1 1 1
    simp [hs1, hs2, hu0, hu1, hu2]
  have hq : (([0, 1], [1, 0]) : List (Fin 2) × List (Fin 2)) ∈
      trivialCoincidenceFinset fibonacciSubstitution :=
    hcov ([0, 1], [1, 0]) hmem ([0, 1], [1, 0]) (by
      rw [decomposeBalancedPair_of_isIrreducibleBalancedPair isMismatch_fin_two_zero_one.1]
      exact List.mem_singleton_self _)
  rcases mem_trivialCoincidenceFinset_iff.mp hq with ⟨_, _, _, heq⟩
  have hlen := congrArg (fun p : List (Fin 2) × List (Fin 2) ↦ p.1.length) heq; simp at hlen

/-- Non-balanced negative witness on `Fin 2`: `([0], [1])` is not a balanced pair. -/
theorem not_isBalancedPair_fin_two_zero_one :
    ¬ IsBalancedPair (([0], [1]) : List (Fin 2) × List (Fin 2)) := by
  intro h; have h0 := h.2.2 0; simp at h0

/-- Reducible balanced-pair negative witness on `Fin 2`: `([0, 0], [0, 0])` is balanced but not
irreducible. -/
theorem not_isIrreducibleBalancedPair_fin_two_double :
    ¬ IsIrreducibleBalancedPair (([0, 0], [0, 0]) : List (Fin 2) × List (Fin 2)) :=
  fun h ↦ h.2 ([0], [0]) ([0], [0]) (IsCoincidence.isBalancedPair ⟨0, rfl⟩)
    (IsCoincidence.isBalancedPair ⟨0, rfl⟩) rfl

end Witnesses

end SymbolicDynamics.Substitution
