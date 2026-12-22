module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod

/-!
# Boolean Literals, Conjunctive Terms, and Exact-Width Term Padding

This file develops Boolean literals and conjunctive terms over the $k$-dimensional Boolean
hypercube $\{0, 1\}^k$ (modeled as `Fin k → Bool`), establishing the equivalence between
contradictory literal pairs and variable collisions, constructive single-term uniform-width padding
by iterative splitting on unused variables, and the strictly increasing variable parameterization of
exact-width conjunctive terms.

## Main declarations

* `BooleanFunction.Literal`, `BooleanFunction.Literal.equivProd`, `BooleanFunction.Literal.eval`,
  `BooleanFunction.Literal.negate`: Boolean literals on $k$ variables, canonical equivalence with
  `Fin k × Bool`, Boolean assignment evaluation, and polarity negation.
* `BooleanFunction.Term.eval`, `BooleanFunction.Term.HasContradictoryPair`,
  `BooleanFunction.Term.HasDistinctVars`: conjunctive term evaluation, contradictory literal-pair
  predicate, and distinct-variable predicate on `Finset (Literal k)`.
* `BooleanFunction.Term.unusedVars`, `BooleanFunction.Term.splitOnVar`,
  `BooleanFunction.Term.padStep`, `BooleanFunction.Term.padSteps`,
  `BooleanFunction.Term.padToWidth`, `BooleanFunction.Term.length_flatMap_le_of_forall_le`,
  `BooleanFunction.Term.length_flatMap_ge_of_forall_ge`: explicit padding of a single conjunctive
  term to target width $W$ by repeatedly splitting on least unused variables, together with list
  `flatMap` length bounds reused by DNF normalization.
* `BooleanFunction.Term.orderedVars`, `BooleanFunction.Term.orderedPolarities`: the strictly
  increasing order embedding `Fin W ↪o Fin k` and polarity tuple `Fin W → Bool` of an exact-width
  conjunctive term with distinct variables.

## References

* Fred Tyrrell, *New Lower Bounds for Cap Sets*, arXiv:2209.10045 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

section Literals

/-- A Boolean literal on $k$ variables, consisting of a variable index in `Fin k` and a polarity in
`Bool` (`true` for a positive literal $z_v$, `false` for a negated literal $\neg z_v$). -/
structure Literal (k : ℕ) where
  /-- The index of the variable referenced by the literal. -/
  var : Fin k
  /-- The polarity of the literal (`true` if positive, `false` if negated). -/
  polarity : Bool

/-- Decidable equality on `BooleanFunction.Literal k`. -/
instance instDecidableEqLiteral {k : ℕ} : DecidableEq (Literal k)
  | ⟨v₁, p₁⟩, ⟨v₂, p₂⟩ =>
    if hv : v₁ = v₂ then
      if hp : p₁ = p₂ then isTrue (hv ▸ hp ▸ rfl)
      else isFalse fun h ↦ hp (by cases h; rfl)
    else isFalse fun h ↦ hv (by cases h; rfl)

/-- Pretty-printing `Repr` instance for `BooleanFunction.Literal k`. -/
instance instReprLiteral {k : ℕ} : Repr (Literal k) where
  reprPrec l _ :=
    Std.Format.bracket "{ "
      ("var := " ++ repr l.var ++ "," ++ Std.Format.line ++
        "polarity := " ++ repr l.polarity)
      " }"

namespace Literal

variable {k : ℕ}

/-- Two Boolean literals are equal if they have the same variable index and polarity. -/
@[ext (iff := false)]
theorem ext {x y : Literal k} (hvar : x.var = y.var) (hpol : x.polarity = y.polarity) :
    x = y := by
  cases x; cases y; congr

/-- Two Boolean literals are equal if and only if they have the same variable index and
polarity. -/
theorem ext_iff {x y : Literal k} :
    x = y ↔ x.var = y.var ∧ x.polarity = y.polarity :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ext h₁ h₂⟩

variable (k) in
/-- The canonical bijection between `BooleanFunction.Literal k` and `Fin k × Bool`. -/
def equivProd : Literal k ≃ Fin k × Bool where
  toFun l := (l.var, l.polarity)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

variable (k) in
/-- Definitional unfolding of `BooleanFunction.Literal.equivProd`. -/
lemma equivProd_def :
    equivProd k =
      ⟨fun l ↦ (l.var, l.polarity), fun p ↦ ⟨p.1, p.2⟩,
        fun l ↦ by cases l; rfl, fun p ↦ by cases p; rfl⟩ :=
  rfl

/-- Evaluating `BooleanFunction.Literal.equivProd` sends $l$ to `(l.var, l.polarity)`. -/
@[simp, grind =]
lemma equivProd_apply (l : Literal k) : equivProd k l = (l.var, l.polarity) :=
  rfl

/-- Evaluating the inverse of `BooleanFunction.Literal.equivProd` constructs a literal from
`(p.1, p.2)`. -/
@[simp, grind =]
lemma equivProd_symm_apply (p : Fin k × Bool) : (equivProd k).symm p = ⟨p.1, p.2⟩ :=
  rfl

variable (k) in
/-- The finite type structure on `BooleanFunction.Literal k` induced by
`BooleanFunction.Literal.equivProd`. -/
instance instFintype : Fintype (Literal k) :=
  Fintype.ofEquiv (Fin k × Bool) (equivProd k).symm

variable (k) in
/-- There are $2k$ Boolean literals on $k$ variables. -/
@[simp, grind =]
lemma card : Fintype.card (Literal k) = 2 * k := by
  rw [Fintype.card_congr (equivProd k), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm]

/-- When $k \ne 0$, `BooleanFunction.Literal k` has at least two distinct literals (the positive and
negated literals on variable $0$). -/
instance instNontrivial [NeZero k] : Nontrivial (Literal k) :=
  ⟨⟨⟨0, true⟩, ⟨0, false⟩, by simp⟩⟩

/-- Evaluates a Boolean literal $l$ on an assignment $z : \mathrm{Fin}\,k \to \mathrm{Bool}$,
returning `true` if and only if $z(l.\mathrm{var}) = l.\mathrm{polarity}$. -/
def eval (l : Literal k) (z : Fin k → Bool) : Bool :=
  z l.var == l.polarity

/-- Definitional unfolding of `BooleanFunction.Literal.eval`. -/
lemma eval_def (l : Literal k) (z : Fin k → Bool) :
    l.eval z = (z l.var == l.polarity) :=
  rfl

/-- A literal $l$ evaluates to `true` on $z$ if and only if
$z(l.\mathrm{var}) = l.\mathrm{polarity}$. -/
@[simp, grind =]
lemma eval_eq_true_iff (l : Literal k) (z : Fin k → Bool) :
    l.eval z = true ↔ z l.var = l.polarity := by
  simp [eval]

/-- A literal $l$ evaluates to `false` on $z$ if and only if
$z(l.\mathrm{var}) \ne l.\mathrm{polarity}$. -/
@[simp, grind =]
lemma eval_eq_false_iff (l : Literal k) (z : Fin k → Bool) :
    l.eval z = false ↔ z l.var ≠ l.polarity := by
  simp [eval]

/-- Evaluating the positive literal `(j, true)` on $z$ returns $z_j$. -/
@[simp, grind =]
lemma eval_mk_true (j : Fin k) (z : Fin k → Bool) :
    (Literal.mk j true).eval z = z j := by
  simp [eval]

/-- Evaluating the negated literal `(j, false)` on $z$ returns `!z j`. -/
@[simp, grind =]
lemma eval_mk_false (j : Fin k) (z : Fin k → Bool) :
    (Literal.mk j false).eval z = !z j := by
  simp [eval]

/-- Negates the polarity of a Boolean literal while preserving its variable index. -/
def negate (l : Literal k) : Literal k :=
  ⟨l.var, !l.polarity⟩

/-- Definitional unfolding of `BooleanFunction.Literal.negate`. -/
lemma negate_def (l : Literal k) : l.negate = ⟨l.var, !l.polarity⟩ :=
  rfl

/-- Negating a literal preserves its variable index. -/
@[simp, grind =]
lemma var_negate (l : Literal k) : l.negate.var = l.var :=
  rfl

/-- Negating a literal negates its polarity. -/
@[simp, grind =]
lemma polarity_negate (l : Literal k) : l.negate.polarity = !l.polarity :=
  rfl

/-- Double negation of a literal is the identity. -/
@[simp, grind =]
lemma negate_negate (l : Literal k) : l.negate.negate = l := by
  cases l; simp [negate]

/-- Evaluating a negated literal on $z$ negates the evaluation of the original literal. -/
@[simp, grind =]
lemma eval_negate (l : Literal k) (z : Fin k → Bool) :
    l.negate.eval z = !l.eval z := by
  rcases l with ⟨j, _ | _⟩ <;> simp [eval, negate]

/-- Two literals on the same variable index are either equal or negations of each other. -/
lemma eq_or_eq_negate_of_var_eq {l₁ l₂ : Literal k} (h : l₁.var = l₂.var) :
    l₁ = l₂ ∨ l₁ = l₂.negate := by
  rcases l₁ with ⟨v₁, b₁⟩
  rcases l₂ with ⟨v₂, b₂⟩
  dsimp at h
  subst h
  cases b₁ <;> cases b₂ <;> simp [negate]

end Literal

end Literals

section Terms

namespace Term

variable {k : ℕ}

/-- Evaluates a conjunctive term $T$ on an input $z : \mathrm{Fin}\,k \to \mathrm{Bool}$, returning
`true` if and only if every literal in $T$ evaluates to `true` at $z$. -/
def eval (T : Finset (Literal k)) (z : Fin k → Bool) : Bool :=
  decide (∀ l ∈ T, l.eval z = true)

/-- Definitional unfolding of `BooleanFunction.Term.eval`. -/
lemma eval_def (T : Finset (Literal k)) (z : Fin k → Bool) :
    eval T z = decide (∀ l ∈ T, l.eval z = true) :=
  rfl

/-- A conjunctive term evaluates to `true` on $z$ if and only if every literal in $T$ evaluates to
`true` on $z$. -/
@[simp, grind =]
lemma eval_eq_true_iff (T : Finset (Literal k)) (z : Fin k → Bool) :
    eval T z = true ↔ ∀ l ∈ T, l.eval z = true :=
  decide_eq_true_iff

/-- A conjunctive term evaluates to `false` on $z$ if and only if some literal in $T$ evaluates to
`false` on $z$. -/
@[simp, grind =]
lemma eval_eq_false_iff (T : Finset (Literal k)) (z : Fin k → Bool) :
    eval T z = false ↔ ∃ l ∈ T, l.eval z = false := by
  simp [eval]

/-- The empty conjunctive term evaluates to `true` on every input $z$. -/
@[simp, grind =]
lemma eval_empty (z : Fin k → Bool) : eval (∅ : Finset (Literal k)) z = true := by
  simp [eval]

/-- Evaluating a singleton conjunctive term $\{l\}$ on $z$ returns `l.eval z`. -/
@[simp, grind =]
lemma eval_singleton (l : Literal k) (z : Fin k → Bool) :
    eval ({l} : Finset (Literal k)) z = l.eval z := by
  apply Bool.eq_iff_iff.mpr
  simp [eval]

/-- Inserting a literal $l$ into a conjunctive term $T$ conjoins `l.eval z` with `eval T z`. -/
@[simp, grind =]
lemma eval_insert (l : Literal k) (T : Finset (Literal k)) (z : Fin k → Bool) :
    eval (insert l T) z = (l.eval z && eval T z) := by
  apply Bool.eq_iff_iff.mpr
  simp [eval]

/-- Evaluating the union of two conjunctive terms conjoins their Boolean evaluations. -/
lemma eval_union (T₁ T₂ : Finset (Literal k)) (z : Fin k → Bool) :
    eval (T₁ ∪ T₂) z = (eval T₁ z && eval T₂ z) := by
  apply Bool.eq_iff_iff.mpr
  simp [or_imp, forall_and]

/-- A conjunctive term $T$ contains a contradictory pair if there is a variable index $j$ such that
both the positive literal `(j, true)` and the negated literal `(j, false)` belong to $T$. -/
def HasContradictoryPair (T : Finset (Literal k)) : Prop :=
  ∃ j : Fin k, Literal.mk j true ∈ T ∧ Literal.mk j false ∈ T

/-- Definitional unfolding of `BooleanFunction.Term.HasContradictoryPair`. -/
lemma hasContradictoryPair_def (T : Finset (Literal k)) :
    HasContradictoryPair T = ∃ j : Fin k, Literal.mk j true ∈ T ∧ Literal.mk j false ∈ T :=
  rfl

/-- Definitional characterization of `BooleanFunction.Term.HasContradictoryPair`. -/
@[simp, grind =]
lemma hasContradictoryPair_iff (T : Finset (Literal k)) :
    HasContradictoryPair T ↔ ∃ j : Fin k, Literal.mk j true ∈ T ∧ Literal.mk j false ∈ T :=
  Iff.rfl

/-- Decidability of `BooleanFunction.Term.HasContradictoryPair` on finite literal sets. -/
instance instDecidableHasContradictoryPair (T : Finset (Literal k)) :
    Decidable (HasContradictoryPair T) :=
  inferInstanceAs (Decidable (∃ j : Fin k, Literal.mk j true ∈ T ∧ Literal.mk j false ∈ T))

/-- A conjunctive term $T$ has distinct variables if any two literals in $T$ sharing the same
variable index are equal. -/
def HasDistinctVars (T : Finset (Literal k)) : Prop :=
  ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁ = l₂

/-- Definitional unfolding of `BooleanFunction.Term.HasDistinctVars`. -/
lemma hasDistinctVars_def (T : Finset (Literal k)) :
    HasDistinctVars T = ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁ = l₂ :=
  rfl

/-- Definitional characterization of `BooleanFunction.Term.HasDistinctVars`. -/
@[simp, grind =]
lemma hasDistinctVars_iff (T : Finset (Literal k)) :
    HasDistinctVars T ↔ ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁ = l₂ :=
  Iff.rfl

/-- Decidability of `BooleanFunction.Term.HasDistinctVars` on finite literal sets. -/
instance instDecidableHasDistinctVars (T : Finset (Literal k)) :
    Decidable (HasDistinctVars T) :=
  inferInstanceAs (Decidable (∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.var = l₂.var → l₁ = l₂))

private lemma setInjOn_var_iff_hasDistinctVars (T : Finset (Literal k)) :
    Set.InjOn Literal.var (T : Set (Literal k)) ↔ HasDistinctVars T :=
  Iff.rfl

/-- A term whose literals have distinct variables cannot contain a contradictory pair. -/
lemma not_hasContradictoryPair_of_hasDistinctVars {T : Finset (Literal k)}
    (h : HasDistinctVars T) : ¬ HasContradictoryPair T := by
  rintro ⟨j, htrue, hfalse⟩
  have heq := h ⟨j, true⟩ htrue ⟨j, false⟩ hfalse rfl
  injection heq with _ hpol
  exact Bool.noConfusion hpol

/-- A term without a contradictory pair has distinct variables across its literals. -/
lemma hasDistinctVars_of_not_hasContradictoryPair {T : Finset (Literal k)}
    (h : ¬ HasContradictoryPair T) : HasDistinctVars T := by
  intro l₁ hl₁ l₂ hl₂ hvar
  rcases Literal.eq_or_eq_negate_of_var_eq hvar with rfl | rfl
  · rfl
  · exfalso
    apply h
    refine ⟨l₂.var, ?_⟩
    cases hpol : l₂.polarity
    · have hl₂' : l₂ = ⟨l₂.var, false⟩ := Literal.ext rfl hpol
      rw [hl₂'] at hl₁ hl₂
      exact ⟨hl₁, hl₂⟩
    · have hl₂' : l₂ = ⟨l₂.var, true⟩ := Literal.ext rfl hpol
      rw [hl₂'] at hl₁ hl₂
      exact ⟨hl₂, hl₁⟩

/-- A term $T$ has distinct variables if and only if it does not contain a contradictory pair. -/
lemma hasDistinctVars_iff_not_hasContradictoryPair (T : Finset (Literal k)) :
    HasDistinctVars T ↔ ¬ HasContradictoryPair T :=
  ⟨not_hasContradictoryPair_of_hasDistinctVars, hasDistinctVars_of_not_hasContradictoryPair⟩

/-- A term $T$ contains a contradictory pair if and only if its variables are not all distinct. -/
lemma hasContradictoryPair_iff_not_hasDistinctVars (T : Finset (Literal k)) :
    HasContradictoryPair T ↔ ¬ HasDistinctVars T := by
  rw [hasDistinctVars_iff_not_hasContradictoryPair, Classical.not_not]

/-- A term $T$ has distinct variables if and only if the image of $T$ under
`BooleanFunction.Literal.var` has the same cardinality as $T$. -/
lemma hasDistinctVars_iff_card_image_var (T : Finset (Literal k)) :
    HasDistinctVars T ↔ (T.image Literal.var).card = T.card := by
  rw [← setInjOn_var_iff_hasDistinctVars, ← Finset.card_image_iff]

/-- If $|T| = W$ and $T$ has distinct variables, then its variable image has cardinality $W$. -/
lemma card_image_var_eq_of_hasDistinctVars {T : Finset (Literal k)} {W : ℕ}
    (hW : T.card = W) (hD : HasDistinctVars T) : (T.image Literal.var).card = W := by
  rw [(hasDistinctVars_iff_card_image_var T).mp hD, hW]

/-- Any term on $k$ variables with distinct variables has cardinality at most $k$. -/
lemma card_le_of_hasDistinctVars {T : Finset (Literal k)} (hD : HasDistinctVars T) :
    T.card ≤ k := by
  rw [← (hasDistinctVars_iff_card_image_var T).mp hD]
  exact (T.image Literal.var).card_le_univ.trans_eq (Fintype.card_fin k)

/-- Any subset of a distinct-variable term also has distinct variables. -/
lemma hasDistinctVars_subset {T₁ T₂ : Finset (Literal k)} (hD : HasDistinctVars T₂)
    (hsub : T₁ ⊆ T₂) : HasDistinctVars T₁ :=
  fun l₁ hl₁ l₂ hl₂ hvar ↦ hD l₁ (hsub hl₁) l₂ (hsub hl₂) hvar

/-- The empty conjunctive term vacuously has distinct variables. -/
lemma hasDistinctVars_empty : HasDistinctVars (∅ : Finset (Literal k)) := by
  simp [HasDistinctVars]

/-- Every singleton conjunctive term has distinct variables. -/
lemma hasDistinctVars_singleton (l : Literal k) : HasDistinctVars ({l} : Finset (Literal k)) := by
  simp [HasDistinctVars]

/-- Any term containing a contradictory pair evaluates to `false` on every Boolean input $z$. -/
lemma eval_eq_false_of_hasContradictoryPair {T : Finset (Literal k)}
    (h : HasContradictoryPair T) (z : Fin k → Bool) : eval T z = false := by
  rcases h with ⟨j, htrue, hfalse⟩
  rw [eval_eq_false_iff]
  cases hz : z j
  · exact ⟨⟨j, true⟩, htrue, by simp [hz]⟩
  · exact ⟨⟨j, false⟩, hfalse, by simp [hz]⟩

/-- Non-vacuity witness: there exists a conjunctive term on $2$ variables with a contradictory
pair. -/
lemma exists_hasContradictoryPair : ∃ T : Finset (Literal 2), HasContradictoryPair T :=
  ⟨{⟨0, true⟩, ⟨0, false⟩}, 0, by simp⟩

/-- Non-vacuity witness: there exists a $2$-literal conjunctive term on $2$ variables without a
contradictory pair. -/
lemma exists_not_hasContradictoryPair : ∃ T : Finset (Literal 2), ¬ HasContradictoryPair T :=
  ⟨{⟨0, true⟩, ⟨1, false⟩}, by simp⟩

/-- Non-vacuity witness: there exists a $2$-literal conjunctive term on $2$ variables with distinct
variables. -/
lemma exists_hasDistinctVars : ∃ T : Finset (Literal 2), HasDistinctVars T :=
  ⟨{⟨0, true⟩, ⟨1, false⟩}, hasDistinctVars_of_not_hasContradictoryPair (by simp)⟩

/-- Non-vacuity witness: there exists a conjunctive term on $2$ variables without distinct
variables. -/
lemma exists_not_hasDistinctVars : ∃ T : Finset (Literal 2), ¬ HasDistinctVars T := by
  rcases exists_hasContradictoryPair with ⟨T, hT⟩
  exact ⟨T, (hasContradictoryPair_iff_not_hasDistinctVars T).mp hT⟩

end Term

end Terms

section TermPadding

namespace Term

variable {k : ℕ}

/-- The set of variable indices in `Fin k` that do not appear in any literal of $T$. -/
def unusedVars (T : Finset (Literal k)) : Finset (Fin k) :=
  Finset.univ \ T.image Literal.var

/-- Definitional unfolding of `BooleanFunction.Term.unusedVars`. -/
lemma unusedVars_def (T : Finset (Literal k)) :
    unusedVars T = Finset.univ \ T.image Literal.var :=
  rfl

/-- A variable index belongs to `BooleanFunction.Term.unusedVars` if and only if it does not belong
to the variable image of $T$. -/
@[simp, grind =]
lemma mem_unusedVars {T : Finset (Literal k)} {j : Fin k} :
    j ∈ unusedVars T ↔ j ∉ T.image Literal.var := by
  simp [unusedVars]

/-- If variable $j$ is unused in $T$, neither literal on $j$ belongs to $T$. -/
lemma mk_notMem_of_mem_unusedVars {T : Finset (Literal k)} {j : Fin k}
    (hj : j ∈ unusedVars T) (b : Bool) : Literal.mk j b ∉ T :=
  fun hmem ↦ mem_unusedVars.mp hj (Finset.mem_image.mpr ⟨⟨j, b⟩, hmem, rfl⟩)

/-- Inserting a literal on an unused variable increases the term cardinality by $1$. -/
lemma card_insert_mk_of_mem_unusedVars {T : Finset (Literal k)} {j : Fin k}
    (hj : j ∈ unusedVars T) (b : Bool) :
    (insert (Literal.mk j b) T).card = T.card + 1 :=
  Finset.card_insert_of_notMem (mk_notMem_of_mem_unusedVars hj b)

/-- Inserting a literal on an unused variable preserves `BooleanFunction.Term.HasDistinctVars`. -/
lemma hasDistinctVars_insert_mk_of_mem_unusedVars {T : Finset (Literal k)} {j : Fin k}
    (hD : HasDistinctVars T) (hj : j ∈ unusedVars T) (b : Bool) :
    HasDistinctVars (insert (Literal.mk j b) T) := by
  intro l₁ hl₁ l₂ hl₂ hvar
  have hnot : ∀ l ∈ T, l.var ≠ j :=
    fun l hl hlj ↦ mem_unusedVars.mp hj (Finset.mem_image.mpr ⟨l, hl, hlj⟩)
  rcases Finset.mem_insert.mp hl₁ with rfl | hl₁ <;> rcases Finset.mem_insert.mp hl₂ with rfl | hl₂
  · rfl
  · exact absurd hvar.symm (hnot l₂ hl₂)
  · exact absurd hvar (hnot l₁ hl₁)
  · exact hD l₁ hl₁ l₂ hl₂ hvar

/-- Any term of cardinality strictly less than $k$ has at least one unused variable. -/
lemma unusedVars_nonempty_of_card_lt {T : Finset (Literal k)} (hlt : T.card < k) :
    (unusedVars T).Nonempty := by
  rw [unusedVars, Finset.sdiff_nonempty]
  intro hsub
  have hcard : k ≤ T.card := by
    calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
      _ ≤ (T.image Literal.var).card := Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
  exact Nat.not_lt.mpr hcard hlt

/-- Splits a conjunctive term $T$ on variable $j$ into the two extended terms $T \cup \{(j, 1)\}$
and $T \cup \{(j, 0)\}$. -/
def splitOnVar (T : Finset (Literal k)) (j : Fin k) : List (Finset (Literal k)) :=
  [insert ⟨j, true⟩ T, insert ⟨j, false⟩ T]

/-- Definitional unfolding of `BooleanFunction.Term.splitOnVar`. -/
lemma splitOnVar_def (T : Finset (Literal k)) (j : Fin k) :
    splitOnVar T j = [insert ⟨j, true⟩ T, insert ⟨j, false⟩ T] :=
  rfl

/-- Splitting a term on variable $j$ preserves its Boolean evaluation on every input $z$. -/
@[simp]
lemma any_eval_splitOnVar (T : Finset (Literal k)) (j : Fin k) (z : Fin k → Bool) :
    (splitOnVar T j).any (fun T' ↦ eval T' z) = eval T z := by
  simp only [splitOnVar, List.any_cons, List.any_nil, Bool.or_false, eval_insert,
    Literal.eval_mk_true, Literal.eval_mk_false]
  cases z j <;> cases eval T z <;> rfl

/-- Splitting a term on variable $j$ produces a list of length $2$. -/
@[simp, grind =]
lemma length_splitOnVar (T : Finset (Literal k)) (j : Fin k) :
    (splitOnVar T j).length = 2 :=
  rfl

/-- Splitting a term on an unused variable increases the cardinality of each resulting term by
$1$. -/
lemma card_of_mem_splitOnVar {T T' : Finset (Literal k)} {j : Fin k}
    (hj : j ∈ unusedVars T) (hT' : T' ∈ splitOnVar T j) : T'.card = T.card + 1 := by
  simp only [splitOnVar, List.mem_cons, List.not_mem_nil, or_false] at hT'
  rcases hT' with rfl | rfl <;> exact card_insert_mk_of_mem_unusedVars hj _

/-- Splitting a distinct-variable term on an unused variable preserves
`BooleanFunction.Term.HasDistinctVars` on each resulting term. -/
lemma hasDistinctVars_of_mem_splitOnVar {T T' : Finset (Literal k)} {j : Fin k}
    (hD : HasDistinctVars T) (hj : j ∈ unusedVars T) (hT' : T' ∈ splitOnVar T j) :
    HasDistinctVars T' := by
  simp only [splitOnVar, List.mem_cons, List.not_mem_nil, or_false] at hT'
  rcases hT' with rfl | rfl <;> exact hasDistinctVars_insert_mk_of_mem_unusedVars hD hj _

/-- Performs one step of uniform-width padding on a term $T$: if some variable does not occur in
$T$, splits $T$ on the least unused variable; otherwise returns `[T]`. -/
def padStep (T : Finset (Literal k)) : List (Finset (Literal k)) :=
  if h : (unusedVars T).Nonempty then splitOnVar T ((unusedVars T).min' h) else [T]

/-- Definitional unfolding of `BooleanFunction.Term.padStep`. -/
lemma padStep_def (T : Finset (Literal k)) :
    padStep T =
      if h : (unusedVars T).Nonempty then splitOnVar T ((unusedVars T).min' h) else [T] :=
  rfl

/-- When `BooleanFunction.Term.unusedVars T` is nonempty, `BooleanFunction.Term.padStep` splits $T$
on its minimum unused variable. -/
lemma padStep_eq_splitOnVar {T : Finset (Literal k)} (h : (unusedVars T).Nonempty) :
    padStep T = splitOnVar T ((unusedVars T).min' h) := by
  simp [padStep, h]

/-- One step of `BooleanFunction.Term.padStep` preserves Boolean evaluation on every input $z$. -/
@[simp]
lemma any_eval_padStep (T : Finset (Literal k)) (z : Fin k → Bool) :
    (padStep T).any (fun T' ↦ eval T' z) = eval T z := by
  rw [padStep_def]
  split_ifs with h
  · exact any_eval_splitOnVar T ((unusedVars T).min' h) z
  · simp

/-- One step of `BooleanFunction.Term.padStep` produces at least $1$ term. -/
lemma one_le_length_padStep (T : Finset (Literal k)) : 1 ≤ (padStep T).length := by
  rw [padStep_def]
  split_ifs <;> simp [splitOnVar]

/-- One step of `BooleanFunction.Term.padStep` produces at most $2$ terms. -/
lemma length_padStep_le_two (T : Finset (Literal k)) : (padStep T).length ≤ 2 := by
  rw [padStep_def]
  split_ifs <;> simp [splitOnVar]

/-- When $|T| < k$, `BooleanFunction.Term.padStep` produces exactly $2$ terms. -/
lemma length_padStep_of_card_lt {T : Finset (Literal k)} (hlt : T.card < k) :
    (padStep T).length = 2 := by
  rw [padStep_eq_splitOnVar (unusedVars_nonempty_of_card_lt hlt), length_splitOnVar]

/-- When $|T| < k$, every term in `BooleanFunction.Term.padStep T` has cardinality $|T| + 1$. -/
lemma card_of_mem_padStep {T T' : Finset (Literal k)} (hlt : T.card < k)
    (hT' : T' ∈ padStep T) : T'.card = T.card + 1 := by
  have hne := unusedVars_nonempty_of_card_lt hlt
  rw [padStep_eq_splitOnVar hne] at hT'
  exact card_of_mem_splitOnVar (Finset.min'_mem (unusedVars T) hne) hT'

/-- `BooleanFunction.Term.padStep` preserves `BooleanFunction.Term.HasDistinctVars` on every
resulting term. -/
lemma hasDistinctVars_of_mem_padStep {T T' : Finset (Literal k)}
    (hD : HasDistinctVars T) (hT' : T' ∈ padStep T) : HasDistinctVars T' := by
  rw [padStep_def] at hT'
  split_ifs at hT' with hne
  · exact hasDistinctVars_of_mem_splitOnVar hD (Finset.min'_mem (unusedVars T) hne) hT'
  · simp only [List.mem_singleton] at hT'
    rwa [hT']

/-- Iterates `BooleanFunction.Term.padStep` for $n$ steps on a conjunctive term $T$, producing at
most $2^n$ extended terms. -/
def padSteps : ℕ → Finset (Literal k) → List (Finset (Literal k))
  | 0, T => [T]
  | n + 1, T => (padStep T).flatMap (padSteps n)

/-- Structural recursion characterization of `BooleanFunction.Term.padSteps`. -/
lemma padSteps_def (n : ℕ) (T : Finset (Literal k)) :
    padSteps n T =
      match n with
      | 0 => [T]
      | m + 1 => (padStep T).flatMap (padSteps m) := by
  cases n <;> rfl

/-- Zero-step padding leaves a term wrapped in a singleton list. -/
@[simp, grind =]
lemma padSteps_zero (T : Finset (Literal k)) : padSteps 0 T = [T] :=
  rfl

/-- Successor-step padding applies `BooleanFunction.Term.padStep` followed by $n$-step padding via
`List.flatMap`. -/
@[simp, grind =]
lemma padSteps_succ (n : ℕ) (T : Finset (Literal k)) :
    padSteps (n + 1) T = (padStep T).flatMap (padSteps n) :=
  rfl

/-- Iterating `BooleanFunction.Term.padStep` for $n$ steps preserves Boolean evaluation on every
input $z$. -/
@[simp]
lemma any_eval_padSteps (n : ℕ) (T : Finset (Literal k)) (z : Fin k → Bool) :
    (padSteps n T).any (fun T' ↦ eval T' z) = eval T z := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    simp only [padSteps_succ, List.any_flatMap]
    have hcongr : (fun a ↦ (padSteps n a).any (fun T' ↦ eval T' z)) = (fun a ↦ eval a z) :=
      funext ih
    rw [hcongr, any_eval_padStep]

/-- Upper bound on the length of `List.flatMap` when each fiber has length at most $B$. -/
lemma length_flatMap_le_of_forall_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    have ha := hB a List.mem_cons_self
    have hL := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
    omega

/-- Lower bound on the length of `List.flatMap` when each fiber has length at least $B$. -/
lemma length_flatMap_ge_of_forall_ge {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, B ≤ (f a).length) : L.length * B ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    have ha := hB a List.mem_cons_self
    have hL := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
    omega

private lemma length_flatMap_eq_of_forall_eq {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length = B) : (L.flatMap f).length = L.length * B :=
  le_antisymm (length_flatMap_le_of_forall_le L f B (fun a ha ↦ (hB a ha).le))
    (length_flatMap_ge_of_forall_ge L f B (fun a ha ↦ (hB a ha).ge))

/-- Iterating `BooleanFunction.Term.padStep` for $n$ steps produces at least $1$ term. -/
lemma one_le_length_padSteps (n : ℕ) (T : Finset (Literal k)) :
    1 ≤ (padSteps n T).length := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    simp only [padSteps_succ]
    calc 1 = 1 * 1 := rfl
      _ ≤ (padStep T).length * 1 := Nat.mul_le_mul_right 1 (one_le_length_padStep T)
      _ ≤ ((padStep T).flatMap (padSteps n)).length :=
        length_flatMap_ge_of_forall_ge (padStep T) (padSteps n) 1 (fun a _ ↦ ih a)

/-- Iterating `BooleanFunction.Term.padStep` for $n$ steps produces at most $2^n$ terms. -/
lemma length_padSteps_le (n : ℕ) (T : Finset (Literal k)) :
    (padSteps n T).length ≤ 2 ^ n := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    simp only [padSteps_succ]
    calc ((padStep T).flatMap (padSteps n)).length
        ≤ (padStep T).length * 2 ^ n :=
          length_flatMap_le_of_forall_le (padStep T) (padSteps n) (2 ^ n) (fun a _ ↦ ih a)
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (length_padStep_le_two T)
      _ = 2 ^ (n + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- If $|T| + n \le k$, every term in `BooleanFunction.Term.padSteps n T` has cardinality
$|T| + n$. -/
lemma card_of_mem_padSteps {n : ℕ} {T T' : Finset (Literal k)}
    (hle : T.card + n ≤ k) (hT' : T' ∈ padSteps n T) : T'.card = T.card + n := by
  induction n generalizing T T' with
  | zero =>
    simp only [padSteps_zero, List.mem_singleton, add_zero] at hT' ⊢
    rw [hT']
  | succ n ih =>
    simp only [padSteps_succ, List.mem_flatMap] at hT'
    rcases hT' with ⟨T₁, hT₁, hT'⟩
    have hcard₁ := card_of_mem_padStep (by omega) hT₁
    rw [ih (by omega) hT', hcard₁]
    omega

/-- Iterating `BooleanFunction.Term.padStep` preserves `BooleanFunction.Term.HasDistinctVars` on
every resulting term. -/
lemma hasDistinctVars_of_mem_padSteps {n : ℕ} {T T' : Finset (Literal k)}
    (hD : HasDistinctVars T) (hT' : T' ∈ padSteps n T) : HasDistinctVars T' := by
  induction n generalizing T T' with
  | zero =>
    simp only [padSteps_zero, List.mem_singleton] at hT'
    rwa [hT']
  | succ n ih =>
    simp only [padSteps_succ, List.mem_flatMap] at hT'
    rcases hT' with ⟨T₁, hT₁, hT'⟩
    exact ih (hasDistinctVars_of_mem_padStep hD hT₁) hT'

/-- If $|T| + n \le k$, `BooleanFunction.Term.padSteps n T` produces exactly $2^n$ terms. -/
lemma length_padSteps_eq {n : ℕ} {T : Finset (Literal k)} (hle : T.card + n ≤ k) :
    (padSteps n T).length = 2 ^ n := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    simp only [padSteps_succ]
    have hlt : T.card < k := by omega
    have hlen : ∀ T₁ ∈ padStep T, (padSteps n T₁).length = 2 ^ n := by
      intro T₁ hT₁
      have hcard₁ := card_of_mem_padStep hlt hT₁
      exact ih (by omega)
    rw [length_flatMap_eq_of_forall_eq (padStep T) (padSteps n) (2 ^ n) hlen,
      length_padStep_of_card_lt hlt, Nat.mul_comm, ← Nat.pow_succ]

/-- Pads a single conjunctive term $T$ to target width $W$ by applying $W - |T|$ steps of
`BooleanFunction.Term.padStep`. -/
def padToWidth (W : ℕ) (T : Finset (Literal k)) : List (Finset (Literal k)) :=
  padSteps (W - T.card) T

/-- Definitional unfolding of `BooleanFunction.Term.padToWidth`. -/
lemma padToWidth_def (W : ℕ) (T : Finset (Literal k)) :
    padToWidth W T = padSteps (W - T.card) T :=
  rfl

/-- Padding a term $T$ to width $W$ preserves its Boolean evaluation on every input $z$. -/
@[simp]
lemma any_eval_padToWidth (W : ℕ) (T : Finset (Literal k)) (z : Fin k → Bool) :
    (padToWidth W T).any (fun T' ↦ eval T' z) = eval T z :=
  any_eval_padSteps (W - T.card) T z

/-- Padding a term $T$ to width $W$ produces at least $1$ term. -/
lemma one_le_length_padToWidth (W : ℕ) (T : Finset (Literal k)) :
    1 ≤ (padToWidth W T).length :=
  one_le_length_padSteps (W - T.card) T

/-- Padding a term $T$ to width $W$ produces at most $2^W$ extended terms. -/
lemma length_padToWidth_le (W : ℕ) (T : Finset (Literal k)) :
    (padToWidth W T).length ≤ 2 ^ W :=
  (length_padSteps_le (W - T.card) T).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le W T.card))

/-- If $|T| \le W \le k$, every term in `BooleanFunction.Term.padToWidth W T` has exact cardinality
$W$. -/
lemma card_of_mem_padToWidth {W : ℕ} {T T' : Finset (Literal k)}
    (hTW : T.card ≤ W) (hWk : W ≤ k) (hT' : T' ∈ padToWidth W T) : T'.card = W := by
  have hcard := card_of_mem_padSteps (by omega) hT'
  omega

/-- Padding a term with distinct variables preserves `BooleanFunction.Term.HasDistinctVars` in every
extended term. -/
lemma hasDistinctVars_of_mem_padToWidth {W : ℕ} {T T' : Finset (Literal k)}
    (hD : HasDistinctVars T) (hT' : T' ∈ padToWidth W T) : HasDistinctVars T' :=
  hasDistinctVars_of_mem_padSteps hD hT'

/-- If $|T| \le W \le k$, then `BooleanFunction.Term.padToWidth W T` produces exactly
$2^{W - |T|}$ terms. -/
lemma length_padToWidth_eq {W : ℕ} {T : Finset (Literal k)}
    (hTW : T.card ≤ W) (hWk : W ≤ k) : (padToWidth W T).length = 2 ^ (W - T.card) :=
  length_padSteps_eq (by omega)

end Term

end TermPadding

section OrderedTermVars

namespace Term

variable {k W : ℕ}

/-- Given a term $T$ of exact width $W$ on $W$ distinct variables, the strictly increasing order
embedding `Fin W ↪o Fin k` enumerating the variable indices of $T$ in increasing order. -/
def orderedVars (T : Finset (Literal k)) (hW : T.card = W) (hD : HasDistinctVars T) :
    Fin W ↪o Fin k :=
  (T.image Literal.var).orderEmbOfFin (card_image_var_eq_of_hasDistinctVars hW hD)

/-- Definitional unfolding of `BooleanFunction.Term.orderedVars`. -/
lemma orderedVars_def (T : Finset (Literal k)) (hW : T.card = W) (hD : HasDistinctVars T) :
    orderedVars T hW hD =
      (T.image Literal.var).orderEmbOfFin (card_image_var_eq_of_hasDistinctVars hW hD) :=
  rfl

/-- Every coordinate in `BooleanFunction.Term.orderedVars` belongs to the variable image of $T$. -/
lemma orderedVars_mem_image_var (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (j : Fin W) :
    orderedVars T hW hD j ∈ T.image Literal.var :=
  Finset.orderEmbOfFin_mem (T.image Literal.var) (card_image_var_eq_of_hasDistinctVars hW hD) j

/-- The enumeration `BooleanFunction.Term.orderedVars` of a term's variable indices is strictly
monotone. -/
lemma strictMono_orderedVars (T : Finset (Literal k)) (hW : T.card = W) (hD : HasDistinctVars T) :
    StrictMono (orderedVars T hW hD) :=
  (orderedVars T hW hD).strictMono

/-- Given a term $T$ of exact width $W$ on $W$ distinct variables, the polarity in `Bool` of the
$j$-th ordered variable of $T$, equal to `true` when the positive literal occurs in $T$ and `false`
when the negated literal occurs in $T$. -/
def orderedPolarities (T : Finset (Literal k)) (hW : T.card = W) (hD : HasDistinctVars T)
    (j : Fin W) : Bool :=
  decide (Literal.mk (orderedVars T hW hD j) true ∈ T)

/-- Definitional unfolding of `BooleanFunction.Term.orderedPolarities`. -/
lemma orderedPolarities_def (T : Finset (Literal k)) (hW : T.card = W) (hD : HasDistinctVars T)
    (j : Fin W) :
    orderedPolarities T hW hD j = decide (Literal.mk (orderedVars T hW hD j) true ∈ T) :=
  rfl

/-- Pairing the $j$-th ordered variable of $T$ with its ordered polarity yields a literal in $T$. -/
lemma mk_orderedVars_orderedPolarities_mem (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (j : Fin W) :
    Literal.mk (orderedVars T hW hD j) (orderedPolarities T hW hD j) ∈ T := by
  rcases Finset.mem_image.mp (orderedVars_mem_image_var T hW hD j) with ⟨⟨v, b⟩, hl, hvar⟩
  dsimp at hvar
  rw [hvar] at hl
  rw [orderedPolarities_def]
  by_cases htrue : Literal.mk (orderedVars T hW hD j) true ∈ T
  · rwa [decide_eq_true htrue]
  · rw [decide_eq_false htrue]
    cases b
    · exact hl
    · exact absurd hl htrue

/-- Uniqueness of the polarity of the $j$-th ordered variable in a distinct-variable term $T$. -/
lemma orderedPolarities_eq_of_mk_mem (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (j : Fin W) (b : Bool)
    (hb : Literal.mk (orderedVars T hW hD j) b ∈ T) :
    orderedPolarities T hW hD j = b := by
  have heq := hD _ (mk_orderedVars_orderedPolarities_mem T hW hD j) _ hb rfl
  injection heq

/-- `BooleanFunction.Term.orderedPolarities` equals $b$ at $j$ if and only if the corresponding
literal belongs to $T$. -/
@[simp]
lemma orderedPolarities_eq_iff_mk_mem (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (j : Fin W) (b : Bool) :
    orderedPolarities T hW hD j = b ↔ Literal.mk (orderedVars T hW hD j) b ∈ T :=
  ⟨fun h ↦ h ▸ mk_orderedVars_orderedPolarities_mem T hW hD j,
    orderedPolarities_eq_of_mk_mem T hW hD j b⟩

/-- A literal $l$ belongs to an exact-width term $T$ with distinct variables if and only if it is
indexed by some $j$ via `BooleanFunction.Term.orderedVars` and
`BooleanFunction.Term.orderedPolarities`. -/
lemma mem_iff_exists_orderedVars (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (l : Literal k) :
    l ∈ T ↔ ∃ j : Fin W, l = Literal.mk (orderedVars T hW hD j) (orderedPolarities T hW hD j) := by
  refine ⟨fun hl ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ mk_orderedVars_orderedPolarities_mem T hW hD j⟩
  have hvar : l.var ∈ Set.range (orderedVars T hW hD) := by
    rw [orderedVars, Finset.range_orderEmbOfFin (T.image Literal.var)
      (card_image_var_eq_of_hasDistinctVars hW hD)]
    exact Finset.mem_image_of_mem Literal.var hl
  rcases hvar with ⟨j, hj⟩
  have hl' : Literal.mk (orderedVars T hW hD j) l.polarity ∈ T := hj.symm ▸ hl
  exact ⟨j, Literal.ext hj.symm (orderedPolarities_eq_of_mk_mem T hW hD j l.polarity hl').symm⟩

/-- An exact-width term $T$ with distinct variables evaluates to `true` on $z$ if and only if $z$
matches `BooleanFunction.Term.orderedPolarities` on all coordinates of
`BooleanFunction.Term.orderedVars`. -/
lemma eval_eq_true_iff_orderedVars (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (z : Fin k → Bool) :
    eval T z = true ↔ ∀ j : Fin W, z (orderedVars T hW hD j) = orderedPolarities T hW hD j := by
  rw [eval_eq_true_iff]
  refine ⟨fun h j ↦ ?_, fun h l hl ↦ ?_⟩
  · simpa [Literal.eval] using h _ (mk_orderedVars_orderedPolarities_mem T hW hD j)
  · rcases (mem_iff_exists_orderedVars T hW hD l).mp hl with ⟨j, rfl⟩
    simpa [Literal.eval] using h j

/-- An exact-width term $T$ with distinct variables evaluates to `false` on $z$ if and only if $z$
disagrees with `BooleanFunction.Term.orderedPolarities` on at least one coordinate of
`BooleanFunction.Term.orderedVars`. -/
lemma eval_eq_false_iff_orderedVars (T : Finset (Literal k)) (hW : T.card = W)
    (hD : HasDistinctVars T) (z : Fin k → Bool) :
    eval T z = false ↔ ∃ j : Fin W, z (orderedVars T hW hD j) ≠ orderedPolarities T hW hD j := by
  rw [← Bool.not_eq_true, eval_eq_true_iff_orderedVars, not_forall]

end Term

end OrderedTermVars

end BooleanFunction
