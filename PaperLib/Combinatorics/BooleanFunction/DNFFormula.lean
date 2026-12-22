module

public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree
public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity

/-!
# Disjunctive Normal Form Formulas, Uniform-Width Normalization, and Dictatorships

This module develops disjunctive normal form (DNF) formulas over the $k$-dimensional Boolean
hypercube $\Omega_k = \{0, 1\}^{[k]}$ (`Fin k → Bool`), structural width and distinct-variable
predicates, contradictory-term deletion, iterative uniform-width normalization to exact width $W$,
real-indicator product identities for conjunctive terms, and the dictatorship and $k$-variable
disjunction DNF benchmarks together with their polynomial approximate degrees:

1. **Real-indicator bridge for conjunctive terms**: `BooleanFunction.Term.toReal_eval_eq_prod` and
   `BooleanFunction.Term.toReal_eval_eq_ite` expressing $(T(z)).\mathrm{toReal}$ as the product of
   literal real encodings and as a Kronecker indicator.
2. **DNF formulas and structural predicates**: `BooleanFunction.DNFFormula`, Boolean evaluation
   `BooleanFunction.DNFFormula.eval`, computation predicate `BooleanFunction.DNFFormula.Computes`,
   term count `BooleanFunction.DNFFormula.size`, maximum term cardinality
   `BooleanFunction.DNFFormula.width`, bounded and exact width predicates
   (`BooleanFunction.DNFFormula.HasWidthAtMost`, `BooleanFunction.DNFFormula.HasExactWidth`), and
   the equivalence between `BooleanFunction.DNFFormula.HasDistinctTermVars` and
   `BooleanFunction.DNFFormula.HasNoContradictoryTerm`.
3. **Contradictory-term deletion and uniform-width DNF normalization**:
   `BooleanFunction.DNFFormula.removeContradictoryTerms`,
   `BooleanFunction.DNFFormula.padToExactWidth`, and `BooleanFunction.DNFFormula.cleanAndPad`
   normalizing any DNF of width at most $W_0 \le W \le k$ into an equivalent DNF of exact width $W$
   with distinct term variables and size at most $|D| \cdot 2^W$.
4. **Dictatorship and disjunction DNF benchmarks and approximate degree**:
   `BooleanFunction.DNFFormula.dictatorship`, `BooleanFunction.approxDegree_dictatorship_eq_one`,
   `BooleanFunction.approxDegree_one_third_dictatorship`, and
   `BooleanFunction.DNFFormula.orFormula` computing `BooleanFunction.orBool`, together with
   nontrivial positive and negative witnesses on `DNFFormula 2`.

## Main declarations

- `BooleanFunction.Term.toReal_eval_eq_prod`, `BooleanFunction.Term.toReal_eval_eq_ite`: real
  product and indicator representations of conjunctive term evaluation.
- `BooleanFunction.DNFFormula`, `BooleanFunction.DNFFormula.eval`,
  `BooleanFunction.DNFFormula.Computes`, `BooleanFunction.DNFFormula.size`,
  `BooleanFunction.DNFFormula.width`: disjunctive normal form formulas, evaluation, computation
  predicate, size, and width.
- `BooleanFunction.DNFFormula.HasWidthAtMost`, `BooleanFunction.DNFFormula.HasExactWidth`,
  `BooleanFunction.DNFFormula.width_eq_of_hasExactWidth`,
  `BooleanFunction.DNFFormula.HasDistinctTermVars`,
  `BooleanFunction.DNFFormula.HasNoContradictoryTerm`,
  `BooleanFunction.DNFFormula.hasDistinctTermVars_iff_hasNoContradictoryTerm`: structural width and
  distinct-variable predicates on DNF formulas.
- `BooleanFunction.DNFFormula.removeContradictoryTerms`,
  `BooleanFunction.DNFFormula.padToExactWidth`, `BooleanFunction.DNFFormula.cleanAndPad`:
  contradictory-term deletion and uniform-width padding of DNF formulas to exact width $W$.
- `BooleanFunction.DNFFormula.dictatorship`, `BooleanFunction.approxDegree_dictatorship_eq_one`,
  `BooleanFunction.approxDegree_one_third_dictatorship`, `BooleanFunction.DNFFormula.orFormula`:
  coordinate dictatorship and $k$-variable disjunction DNF formulas and dictatorship approximate
  degree.

## References

* Sergiy Koshkin, *Functional completeness and primitive positive decomposition of relations on
  finite domains*, arXiv:2606.19492 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Real-Indicator Bridge for Conjunctive Terms -/

section TermRealBridge

namespace Term

/-- The real encoding $\rho(T(z))$ of a conjunctive term evaluation equals the product
$\prod_{l \in T} \rho(l(z))$ of the real encodings of its literals. -/
lemma toReal_eval_eq_prod {k : ℕ} (T : Finset (Literal k)) (z : Fin k → Bool) :
    (eval T z).toReal = ∏ l ∈ T, (l.eval z).toReal := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [eval_insert, Finset.prod_insert ha, ← ih]
    cases a.eval z <;> cases eval s z <;> simp

/-- The real encoding $\rho(T(z))$ of a conjunctive term evaluation equals $1$ if every literal
$l \in T$ satisfies $z_{l.\mathrm{var}} = l.\mathrm{polarity}$ and $0$ otherwise. -/
lemma toReal_eval_eq_ite {k : ℕ} (T : Finset (Literal k)) (z : Fin k → Bool) :
    (eval T z).toReal = if ∀ l ∈ T, z l.var = l.polarity then 1 else 0 := by
  split_ifs with hall
  · have htrue : eval T z = true :=
      (eval_eq_true_iff T z).mpr fun l hl ↦ (Literal.eval_eq_true_iff l z).mpr (hall l hl)
    rw [htrue, Bool.toReal_true]
  · have hfalse : eval T z = false := by
      rw [← Bool.not_eq_true, eval_eq_true_iff]
      exact fun h ↦ hall fun l hl ↦ (Literal.eval_eq_true_iff l z).mp (h l hl)
    rw [hfalse, Bool.toReal_false]

end Term

end TermRealBridge

/-! ### Disjunctive Normal Form Formulas and Structural Predicates -/

section DNFFormulas

/-- A disjunctive normal form (DNF) formula over $k$ Boolean variables, represented by a finite
list of conjunctive terms over `BooleanFunction.Literal`. -/
structure DNFFormula (k : ℕ) where
  /-- The list of conjunctive terms forming the disjunction. -/
  terms : List (Finset (Literal k))

/-- Decidable equality on `BooleanFunction.DNFFormula k`. -/
instance instDecidableEqDNFFormula {k : ℕ} : DecidableEq (DNFFormula k)
  | ⟨t₁⟩, ⟨t₂⟩ =>
    if h : t₁ = t₂ then isTrue (h ▸ rfl)
    else isFalse fun heq ↦ h (by cases heq; rfl)

namespace DNFFormula

variable {k : ℕ}

/-- Two DNF formulas are equal if they have the same list of conjunctive terms. -/
@[ext (iff := false)]
theorem ext {x y : DNFFormula k} (h : x.terms = y.terms) : x = y := by
  cases x; cases y; congr

/-- Two DNF formulas are equal if and only if they have the same list of conjunctive terms. -/
theorem ext_iff {x y : DNFFormula k} : x = y ↔ x.terms = y.terms :=
  ⟨fun h ↦ h ▸ rfl, ext⟩

/-- Every `BooleanFunction.DNFFormula` type is nontrivial, witnessed by the empty DNF `⟨[]⟩` and
the single-empty-term DNF `⟨[∅]⟩`. -/
instance instNontrivial : Nontrivial (DNFFormula k) :=
  ⟨⟨⟨[]⟩, ⟨[∅]⟩, by simp⟩⟩

/-- Evaluates a DNF formula $D$ on a Boolean configuration $z : \mathrm{Fin}\,k \to \mathrm{Bool}$,
returning `true` if and only if at least one term in $D$ evaluates to `true` at $z$. -/
def eval (D : DNFFormula k) (z : Fin k → Bool) : Bool :=
  D.terms.any (fun T ↦ Term.eval T z)

/-- Definitional unfolding of `BooleanFunction.DNFFormula.eval`. -/
lemma eval_def (D : DNFFormula k) (z : Fin k → Bool) :
    D.eval z = D.terms.any (fun T ↦ Term.eval T z) :=
  rfl

/-- A DNF formula evaluates to `true` on $z$ if and only if some term in $D$ evaluates to `true`
on $z$. -/
@[simp, grind =]
lemma eval_eq_true_iff (D : DNFFormula k) (z : Fin k → Bool) :
    D.eval z = true ↔ ∃ T ∈ D.terms, Term.eval T z = true := by
  simp [eval_def]

/-- A DNF formula evaluates to `false` on $z$ if and only if every term in $D$ evaluates to `false`
on $z$. -/
@[simp, grind =]
lemma eval_eq_false_iff (D : DNFFormula k) (z : Fin k → Bool) :
    D.eval z = false ↔ ∀ T ∈ D.terms, Term.eval T z = false := by
  simp [eval_def]

/-- The empty DNF formula evaluates to `false` on every input. -/
@[simp, grind =]
lemma eval_nil (z : Fin k → Bool) : (⟨[]⟩ : DNFFormula k).eval z = false :=
  rfl

/-- A DNF formula $D$ computes a Boolean function $f : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to
\mathrm{Bool}$ if $D$ agrees with $f$ at every input $z$. -/
def Computes (D : DNFFormula k) (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ z : Fin k → Bool, D.eval z = f z

/-- Definitional unfolding of `BooleanFunction.DNFFormula.Computes`. -/
lemma computes_def (D : DNFFormula k) (f : (Fin k → Bool) → Bool) :
    D.Computes f = (∀ z : Fin k → Bool, D.eval z = f z) :=
  rfl

/-- Pointwise evaluation characterization of `BooleanFunction.DNFFormula.Computes`. -/
@[simp, grind =]
lemma computes_iff (D : DNFFormula k) (f : (Fin k → Bool) → Bool) :
    D.Computes f ↔ ∀ z : Fin k → Bool, D.eval z = f z :=
  Iff.rfl

/-- Pointwise evaluation equality extracted from `BooleanFunction.DNFFormula.Computes`. -/
lemma eval_eq_of_computes {D : DNFFormula k} {f : (Fin k → Bool) → Bool}
    (h : D.Computes f) (z : Fin k → Bool) : D.eval z = f z :=
  h z

/-- The size of a DNF formula $D$, defined as the number of its conjunctive terms. -/
def size (D : DNFFormula k) : ℕ :=
  D.terms.length

/-- Definitional unfolding of `BooleanFunction.DNFFormula.size`. -/
lemma size_def (D : DNFFormula k) : D.size = D.terms.length :=
  rfl

/-- The size of a DNF formula constructed from a term list equals its `List.length`. -/
@[simp, grind =]
lemma size_mk (terms : List (Finset (Literal k))) :
    (⟨terms⟩ : DNFFormula k).size = terms.length :=
  rfl

/-- The width of a DNF formula $D$, defined as the maximum cardinality of its terms (or $0$ if $D$
has no terms). -/
def width (D : DNFFormula k) : ℕ :=
  (D.terms.map Finset.card).foldr max 0

/-- Definitional unfolding of `BooleanFunction.DNFFormula.width`. -/
lemma width_def (D : DNFFormula k) :
    D.width = (D.terms.map Finset.card).foldr max 0 :=
  rfl

/-- The empty DNF formula has width $0$. -/
@[simp, grind =]
lemma width_nil : (⟨[]⟩ : DNFFormula k).width = 0 :=
  rfl

/-- A DNF formula $D$ has width at most $W_0$ if every term in $D$ contains at most $W_0$
literals. -/
def HasWidthAtMost (D : DNFFormula k) (W₀ : ℕ) : Prop :=
  ∀ T ∈ D.terms, T.card ≤ W₀

/-- Definitional unfolding of `BooleanFunction.DNFFormula.HasWidthAtMost`. -/
lemma hasWidthAtMost_def (D : DNFFormula k) (W₀ : ℕ) :
    D.HasWidthAtMost W₀ = (∀ T ∈ D.terms, T.card ≤ W₀) :=
  rfl

/-- Definitional characterization of `BooleanFunction.DNFFormula.HasWidthAtMost`. -/
@[simp, grind =]
lemma hasWidthAtMost_iff (D : DNFFormula k) (W₀ : ℕ) :
    D.HasWidthAtMost W₀ ↔ ∀ T ∈ D.terms, T.card ≤ W₀ :=
  Iff.rfl

private lemma foldr_max_le_iff (L : List ℕ) (W₀ : ℕ) :
    L.foldr max 0 ≤ W₀ ↔ ∀ x ∈ L, x ≤ W₀ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- If every term of $D$ has cardinality at most $W_0$, then $D.\mathrm{width} \le W_0$. -/
lemma width_le_of_hasWidthAtMost {D : DNFFormula k} {W₀ : ℕ}
    (h : D.HasWidthAtMost W₀) : D.width ≤ W₀ := by
  rw [width_def, foldr_max_le_iff]
  rintro x hx
  rcases List.mem_map.mp hx with ⟨T, hT, rfl⟩
  exact h T hT

/-- If $D.\mathrm{width} \le W_0$, then every term of $D$ has cardinality at most $W_0$. -/
lemma hasWidthAtMost_of_width_le {D : DNFFormula k} {W₀ : ℕ}
    (h : D.width ≤ W₀) : D.HasWidthAtMost W₀ := by
  rw [width_def, foldr_max_le_iff] at h
  exact fun T hT ↦ h T.card (List.mem_map_of_mem hT)

/-- A DNF formula $D$ has width at most $W_0$ if and only if $D.\mathrm{width} \le W_0$. -/
lemma hasWidthAtMost_iff_width_le (D : DNFFormula k) (W₀ : ℕ) :
    D.HasWidthAtMost W₀ ↔ D.width ≤ W₀ :=
  ⟨width_le_of_hasWidthAtMost, hasWidthAtMost_of_width_le⟩

/-- Monotonicity of `BooleanFunction.DNFFormula.HasWidthAtMost` in the width bound. -/
lemma hasWidthAtMost_mono {D : DNFFormula k} {W₀ W₁ : ℕ}
    (h : D.HasWidthAtMost W₀) (hle : W₀ ≤ W₁) : D.HasWidthAtMost W₁ :=
  fun T hT ↦ (h T hT).trans hle

/-- A DNF formula $D$ has exact width $W$ if every term in $D$ contains exactly $W$ literals. -/
def HasExactWidth (D : DNFFormula k) (W : ℕ) : Prop :=
  ∀ T ∈ D.terms, T.card = W

/-- Definitional unfolding of `BooleanFunction.DNFFormula.HasExactWidth`. -/
lemma hasExactWidth_def (D : DNFFormula k) (W : ℕ) :
    D.HasExactWidth W = (∀ T ∈ D.terms, T.card = W) :=
  rfl

/-- Definitional characterization of `BooleanFunction.DNFFormula.HasExactWidth`. -/
@[simp, grind =]
lemma hasExactWidth_iff (D : DNFFormula k) (W : ℕ) :
    D.HasExactWidth W ↔ ∀ T ∈ D.terms, T.card = W :=
  Iff.rfl

/-- Having exact width $W$ implies having width at most $W$. -/
lemma hasWidthAtMost_of_hasExactWidth {D : DNFFormula k} {W : ℕ}
    (h : D.HasExactWidth W) : D.HasWidthAtMost W :=
  fun T hT ↦ (h T hT).le

/-- A nonempty DNF formula ($1 \le D.\mathrm{size}$) of exact width $W$ has width equal to $W$. -/
lemma width_eq_of_hasExactWidth {D : DNFFormula k} {W : ℕ} (h : D.HasExactWidth W)
    (hsize : 1 ≤ D.size) : D.width = W := by
  refine le_antisymm (width_le_of_hasWidthAtMost (hasWidthAtMost_of_hasExactWidth h)) ?_
  rcases List.exists_mem_of_length_pos hsize with ⟨T, hT⟩
  exact h T hT ▸ hasWidthAtMost_of_width_le le_rfl T hT

/-- Every term of the DNF formula $D$ involves distinct variables. -/
def HasDistinctTermVars (D : DNFFormula k) : Prop :=
  ∀ T ∈ D.terms, Term.HasDistinctVars T

/-- Definitional unfolding of `BooleanFunction.DNFFormula.HasDistinctTermVars`. -/
lemma hasDistinctTermVars_def (D : DNFFormula k) :
    D.HasDistinctTermVars = (∀ T ∈ D.terms, Term.HasDistinctVars T) :=
  rfl

/-- Definitional characterization of `BooleanFunction.DNFFormula.HasDistinctTermVars`. -/
@[simp, grind =]
lemma hasDistinctTermVars_iff (D : DNFFormula k) :
    D.HasDistinctTermVars ↔ ∀ T ∈ D.terms, Term.HasDistinctVars T :=
  Iff.rfl

/-- No term of the DNF formula $D$ contains a contradictory pair of literals. -/
def HasNoContradictoryTerm (D : DNFFormula k) : Prop :=
  ∀ T ∈ D.terms, ¬ Term.HasContradictoryPair T

/-- Definitional unfolding of `BooleanFunction.DNFFormula.HasNoContradictoryTerm`. -/
lemma hasNoContradictoryTerm_def (D : DNFFormula k) :
    D.HasNoContradictoryTerm = (∀ T ∈ D.terms, ¬ Term.HasContradictoryPair T) :=
  rfl

/-- Definitional characterization of `BooleanFunction.DNFFormula.HasNoContradictoryTerm`. -/
@[simp, grind =]
lemma hasNoContradictoryTerm_iff (D : DNFFormula k) :
    D.HasNoContradictoryTerm ↔ ∀ T ∈ D.terms, ¬ Term.HasContradictoryPair T :=
  Iff.rfl

/-- Having distinct variables in every term implies having no contradictory term. -/
lemma hasNoContradictoryTerm_of_hasDistinctTermVars {D : DNFFormula k}
    (h : D.HasDistinctTermVars) : D.HasNoContradictoryTerm :=
  fun T hT ↦ Term.not_hasContradictoryPair_of_hasDistinctVars (h T hT)

/-- Having no contradictory term implies having distinct variables in every term. -/
lemma hasDistinctTermVars_of_hasNoContradictoryTerm {D : DNFFormula k}
    (h : D.HasNoContradictoryTerm) : D.HasDistinctTermVars :=
  fun T hT ↦ Term.hasDistinctVars_of_not_hasContradictoryPair (h T hT)

/-- A DNF formula has distinct term variables if and only if it has no contradictory term. -/
lemma hasDistinctTermVars_iff_hasNoContradictoryTerm (D : DNFFormula k) :
    D.HasDistinctTermVars ↔ D.HasNoContradictoryTerm :=
  ⟨hasNoContradictoryTerm_of_hasDistinctTermVars, hasDistinctTermVars_of_hasNoContradictoryTerm⟩

/-- Any DNF formula computing a satisfiable Boolean function has at least $1$ term. -/
lemma one_le_size_of_computes_of_exists_true {D : DNFFormula k} {f : (Fin k → Bool) → Bool}
    (hComp : D.Computes f) (hz : ∃ z : Fin k → Bool, f z = true) : 1 ≤ D.size := by
  rcases hz with ⟨z, hz⟩
  have heval : D.eval z = true := by rw [hComp z, hz]
  rcases (eval_eq_true_iff D z).mp heval with ⟨T, hT, _⟩
  exact List.length_pos_of_mem hT

end DNFFormula

end DNFFormulas

/-! ### Contradictory-Term Deletion and Uniform-Width DNF Normalization -/

section DNFCleaning

namespace DNFFormula

variable {k : ℕ}

/-- Deletes all terms containing a contradictory pair of literals from a DNF formula $D$ by
filtering its terms for `BooleanFunction.Term.HasDistinctVars`. -/
def removeContradictoryTerms (D : DNFFormula k) : DNFFormula k where
  terms := D.terms.filter (fun T ↦ decide (Term.HasDistinctVars T))

/-- Definitional unfolding of `BooleanFunction.DNFFormula.removeContradictoryTerms`. -/
lemma removeContradictoryTerms_def (D : DNFFormula k) :
    D.removeContradictoryTerms = ⟨D.terms.filter (fun T ↦ decide (Term.HasDistinctVars T))⟩ :=
  rfl

/-- The term list of `BooleanFunction.DNFFormula.removeContradictoryTerms` filters the terms of $D$
by `BooleanFunction.Term.HasDistinctVars`. -/
@[simp, grind =]
lemma terms_removeContradictoryTerms (D : DNFFormula k) :
    D.removeContradictoryTerms.terms =
      D.terms.filter (fun T ↦ decide (Term.HasDistinctVars T)) :=
  rfl

/-- Membership in the terms remaining after deleting contradictory terms. -/
lemma mem_terms_removeContradictoryTerms {D : DNFFormula k} {T : Finset (Literal k)} :
    T ∈ D.removeContradictoryTerms.terms ↔ T ∈ D.terms ∧ Term.HasDistinctVars T := by
  simp [terms_removeContradictoryTerms]

/-- Deleting terms with contradictory pairs preserves the evaluation of a DNF formula on every
input $z$. -/
@[simp, grind =]
lemma eval_removeContradictoryTerms (D : DNFFormula k) (z : Fin k → Bool) :
    D.removeContradictoryTerms.eval z = D.eval z := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval_eq_true_iff, mem_terms_removeContradictoryTerms]
  refine ⟨fun ⟨T, ⟨hT, _⟩, heval⟩ ↦ ⟨T, hT, heval⟩, fun ⟨T, hT, heval⟩ ↦ ⟨T, ⟨hT, ?_⟩, heval⟩⟩
  rw [Term.hasDistinctVars_iff_not_hasContradictoryPair]
  intro hcontra
  exact Bool.false_ne_true
    ((Term.eval_eq_false_of_hasContradictoryPair hcontra z).symm.trans heval)

/-- Deleting contradictory terms preserves whether a DNF formula computes $f$. -/
lemma computes_removeContradictoryTerms_iff (D : DNFFormula k) (f : (Fin k → Bool) → Bool) :
    D.removeContradictoryTerms.Computes f ↔ D.Computes f := by
  simp [computes_iff]

/-- Deleting contradictory terms preserves the Boolean function computed by a DNF formula. -/
lemma computes_removeContradictoryTerms {D : DNFFormula k} {f : (Fin k → Bool) → Bool}
    (h : D.Computes f) : D.removeContradictoryTerms.Computes f :=
  (computes_removeContradictoryTerms_iff D f).mpr h

/-- Deleting terms with contradictory pairs does not increase the number of terms of $D$. -/
lemma size_removeContradictoryTerms_le (D : DNFFormula k) :
    D.removeContradictoryTerms.size ≤ D.size :=
  List.length_filter_le _ D.terms

/-- Deleting terms with contradictory pairs preserves any upper bound $W_0$ on term width. -/
lemma hasWidthAtMost_removeContradictoryTerms {D : DNFFormula k} {W₀ : ℕ}
    (h : D.HasWidthAtMost W₀) : D.removeContradictoryTerms.HasWidthAtMost W₀ :=
  fun T hT ↦ h T (mem_terms_removeContradictoryTerms.mp hT).1

/-- Every term remaining after deleting contradictory terms has distinct variables. -/
lemma hasDistinctTermVars_removeContradictoryTerms (D : DNFFormula k) :
    D.removeContradictoryTerms.HasDistinctTermVars :=
  fun _ hT ↦ (mem_terms_removeContradictoryTerms.mp hT).2

/-- No term remaining after deleting contradictory terms contains a contradictory pair. -/
lemma hasNoContradictoryTerm_removeContradictoryTerms (D : DNFFormula k) :
    D.removeContradictoryTerms.HasNoContradictoryTerm :=
  hasNoContradictoryTerm_of_hasDistinctTermVars (hasDistinctTermVars_removeContradictoryTerms D)

end DNFFormula

end DNFCleaning

section DNFPadding

namespace DNFFormula

variable {k : ℕ}

/-- Pads every term of a DNF formula $D$ to target width $W$ by concatenating
`BooleanFunction.Term.padToWidth W` across the terms of $D$. -/
def padToExactWidth (W : ℕ) (D : DNFFormula k) : DNFFormula k where
  terms := D.terms.flatMap (Term.padToWidth W)

/-- Definitional unfolding of `BooleanFunction.DNFFormula.padToExactWidth`. -/
lemma padToExactWidth_def (W : ℕ) (D : DNFFormula k) :
    D.padToExactWidth W = ⟨D.terms.flatMap (Term.padToWidth W)⟩ :=
  rfl

/-- The term list of `BooleanFunction.DNFFormula.padToExactWidth` concatenates
`BooleanFunction.Term.padToWidth W` across the terms of $D$. -/
@[simp, grind =]
lemma terms_padToExactWidth (W : ℕ) (D : DNFFormula k) :
    (D.padToExactWidth W).terms = D.terms.flatMap (Term.padToWidth W) :=
  rfl

/-- Membership in the terms of a uniform-width padded DNF formula. -/
lemma mem_terms_padToExactWidth {W : ℕ} {D : DNFFormula k} {T' : Finset (Literal k)} :
    T' ∈ (D.padToExactWidth W).terms ↔ ∃ T ∈ D.terms, T' ∈ Term.padToWidth W T := by
  simp [terms_padToExactWidth]

/-- Uniform-width padding preserves the evaluation of a DNF formula on every input $z$. -/
@[simp, grind =]
lemma eval_padToExactWidth (W : ℕ) (D : DNFFormula k) (z : Fin k → Bool) :
    (D.padToExactWidth W).eval z = D.eval z := by
  simp only [eval_def, terms_padToExactWidth, List.any_flatMap]
  have hcongr : (fun T ↦ (Term.padToWidth W T).any (fun T' ↦ Term.eval T' z)) =
      (fun T ↦ Term.eval T z) := funext fun T ↦ Term.any_eval_padToWidth W T z
  rw [hcongr]

/-- A uniform-width padded DNF formula computes $f$ if and only if the original formula does. -/
lemma computes_padToExactWidth_iff (W : ℕ) (D : DNFFormula k) (f : (Fin k → Bool) → Bool) :
    (D.padToExactWidth W).Computes f ↔ D.Computes f := by
  simp [computes_iff]

/-- Uniform-width padding preserves the Boolean function computed by a DNF formula. -/
lemma computes_padToExactWidth (W : ℕ) {D : DNFFormula k} {f : (Fin k → Bool) → Bool}
    (h : D.Computes f) : (D.padToExactWidth W).Computes f :=
  (computes_padToExactWidth_iff W D f).mpr h

/-- If $D$ has width at most $W_0$ and $W_0 \le W \le k$, then its padded formula has exact width
$W$. -/
lemma hasExactWidth_padToExactWidth {W₀ W : ℕ} {D : DNFFormula k}
    (hW₀ : D.HasWidthAtMost W₀) (hW₀W : W₀ ≤ W) (hWk : W ≤ k) :
    (D.padToExactWidth W).HasExactWidth W := by
  intro T' hT'
  rcases mem_terms_padToExactWidth.mp hT' with ⟨T, hT, hpad⟩
  exact Term.card_of_mem_padToWidth ((hW₀ T hT).trans hW₀W) hWk hpad

/-- Uniform-width padding preserves the distinct-variables property on every term. -/
lemma hasDistinctTermVars_padToExactWidth (W : ℕ) {D : DNFFormula k}
    (hD : D.HasDistinctTermVars) : (D.padToExactWidth W).HasDistinctTermVars := by
  intro T' hT'
  rcases mem_terms_padToExactWidth.mp hT' with ⟨T, hT, hpad⟩
  exact Term.hasDistinctVars_of_mem_padToWidth (hD T hT) hpad

/-- If every term of $D$ has distinct variables, its uniform-width padded formula has no
contradictory term. -/
lemma hasNoContradictoryTerm_padToExactWidth (W : ℕ) {D : DNFFormula k}
    (hD : D.HasDistinctTermVars) : (D.padToExactWidth W).HasNoContradictoryTerm :=
  hasNoContradictoryTerm_of_hasDistinctTermVars (hasDistinctTermVars_padToExactWidth W hD)

/-- The number of terms in a uniform-width padded DNF formula is at most $D.\mathrm{size} \cdot
2^W$. -/
lemma size_padToExactWidth_le (W : ℕ) (D : DNFFormula k) :
    (D.padToExactWidth W).size ≤ D.size * 2 ^ W :=
  Term.length_flatMap_le_of_forall_le D.terms (Term.padToWidth W) (2 ^ W)
    (fun T _ ↦ Term.length_padToWidth_le W T)

/-- Uniform-width padding does not decrease the number of terms in a DNF formula. -/
lemma size_le_size_padToExactWidth (W : ℕ) (D : DNFFormula k) :
    D.size ≤ (D.padToExactWidth W).size := by
  have h := Term.length_flatMap_ge_of_forall_ge D.terms (Term.padToWidth W) 1
    (fun T _ ↦ Term.one_le_length_padToWidth W T)
  rwa [Nat.mul_one] at h

/-- Uniform-width padding preserves having at least one term. -/
lemma one_le_size_padToExactWidth (W : ℕ) {D : DNFFormula k} (h : 1 ≤ D.size) :
    1 ≤ (D.padToExactWidth W).size :=
  h.trans (size_le_size_padToExactWidth W D)

/-- Explicit DNF normalization deleting all terms with contradictory pairs and padding every
remaining term to exact width $W$. -/
def cleanAndPad (W : ℕ) (D : DNFFormula k) : DNFFormula k :=
  D.removeContradictoryTerms.padToExactWidth W

/-- Definitional unfolding of `BooleanFunction.DNFFormula.cleanAndPad`. -/
lemma cleanAndPad_def (W : ℕ) (D : DNFFormula k) :
    D.cleanAndPad W = D.removeContradictoryTerms.padToExactWidth W :=
  rfl

/-- Cleaning and padding a DNF formula preserves its Boolean evaluation on every input $z$. -/
@[simp, grind =]
lemma eval_cleanAndPad (W : ℕ) (D : DNFFormula k) (z : Fin k → Bool) :
    (D.cleanAndPad W).eval z = D.eval z := by
  simp [cleanAndPad_def]

/-- `BooleanFunction.DNFFormula.cleanAndPad` preserves the Boolean function computed by a DNF
formula. -/
lemma computes_cleanAndPad (W : ℕ) {D : DNFFormula k} {f : (Fin k → Bool) → Bool}
    (h : D.Computes f) : (D.cleanAndPad W).Computes f :=
  computes_padToExactWidth W (computes_removeContradictoryTerms h)

/-- If $D$ has width at most $W_0$ and $W_0 \le W \le k$, then its cleaned and padded formula has
exact width $W$. -/
lemma hasExactWidth_cleanAndPad {W₀ W : ℕ} {D : DNFFormula k}
    (hW₀ : D.HasWidthAtMost W₀) (hW₀W : W₀ ≤ W) (hWk : W ≤ k) :
    (D.cleanAndPad W).HasExactWidth W :=
  hasExactWidth_padToExactWidth (hasWidthAtMost_removeContradictoryTerms hW₀) hW₀W hWk

/-- Every term of `BooleanFunction.DNFFormula.cleanAndPad` involves distinct variables. -/
lemma hasDistinctTermVars_cleanAndPad (W : ℕ) (D : DNFFormula k) :
    (D.cleanAndPad W).HasDistinctTermVars :=
  hasDistinctTermVars_padToExactWidth W (hasDistinctTermVars_removeContradictoryTerms D)

/-- No term of `BooleanFunction.DNFFormula.cleanAndPad` contains a contradictory pair of
literals. -/
lemma hasNoContradictoryTerm_cleanAndPad (W : ℕ) (D : DNFFormula k) :
    (D.cleanAndPad W).HasNoContradictoryTerm :=
  hasNoContradictoryTerm_padToExactWidth W (hasDistinctTermVars_removeContradictoryTerms D)

/-- The number of terms after cleaning and padding to width $W$ is at most
$D.\mathrm{size} \cdot 2^W$. -/
lemma size_cleanAndPad_le (W : ℕ) (D : DNFFormula k) :
    (D.cleanAndPad W).size ≤ D.size * 2 ^ W :=
  (size_padToExactWidth_le W D.removeContradictoryTerms).trans
    (Nat.mul_le_mul_right (2 ^ W) (size_removeContradictoryTerms_le D))

/-- If $D.\mathrm{size} \le k^{C_0}$ and $2 \le k$, then cleaning and padding to width $W$ yields
at most $k^{C_0 + W}$ terms. -/
lemma size_cleanAndPad_le_pow {C₀ W : ℕ} {D : DNFFormula k}
    (hsize : D.size ≤ k ^ C₀) (hk : 2 ≤ k) : (D.cleanAndPad W).size ≤ k ^ (C₀ + W) := by
  calc
    (D.cleanAndPad W).size ≤ D.size * 2 ^ W := size_cleanAndPad_le W D
    _ ≤ k ^ C₀ * k ^ W := Nat.mul_le_mul hsize (Nat.pow_le_pow_left hk W)
    _ = k ^ (C₀ + W) := (Nat.pow_add k C₀ W).symm

end DNFFormula

end DNFPadding

/-! ### Dictatorship and Disjunction DNF Formulas, Approximate Degree, and Witnesses -/

section DictatorshipAndDisjunction

variable {k : ℕ}

namespace DNFFormula

/-- If $D$ computes a Boolean function $f$ with positive $\alpha$-approximate degree
($\alpha \ge 0$), then cleaning and padding to width $W$ yields at least $1$ term. -/
lemma one_le_size_cleanAndPad_of_approxDegree_pos {α : ℝ} (W : ℕ)
    {D : DNFFormula k} {f : (Fin k → Bool) → Bool} (hα : 0 ≤ α) (hComp : D.Computes f)
    (hdeg : 0 < approxDegree α (fun z ↦ (f z).toReal)) :
    1 ≤ (D.cleanAndPad W).size :=
  one_le_size_of_computes_of_exists_true (computes_cleanAndPad W hComp)
    (exists_true_of_approxDegree_pos hα hdeg)

/-- The single-literal DNF formula of size $1$ and width $1$ computing the $i$-th coordinate
dictatorship $z \mapsto z_i$ on $\Omega_k$. -/
def dictatorship (i : Fin k) : DNFFormula k where
  terms := [{⟨i, true⟩}]

/-- Definitional unfolding of `BooleanFunction.DNFFormula.dictatorship`. -/
lemma dictatorship_def (i : Fin k) :
    dictatorship i = ⟨[{⟨i, true⟩}]⟩ :=
  rfl

/-- The term list of `BooleanFunction.DNFFormula.dictatorship` at $i$ is the singleton list
$[\{(i, \mathrm{true})\}]$. -/
@[simp, grind =]
lemma terms_dictatorship (i : Fin k) :
    (dictatorship i).terms = [{⟨i, true⟩}] :=
  rfl

/-- Evaluating `BooleanFunction.DNFFormula.dictatorship` at $i$ on $z$ returns $z_i$. -/
@[simp, grind =]
lemma eval_dictatorship (i : Fin k) (z : Fin k → Bool) :
    (dictatorship i).eval z = z i := by
  simp [dictatorship_def, eval_def]

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ computes the $i$-th coordinate projection
$z \mapsto z_i$. -/
lemma computes_dictatorship (i : Fin k) : (dictatorship i).Computes (fun z ↦ z i) :=
  eval_dictatorship i

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ has size $1$. -/
@[simp, grind =]
lemma size_dictatorship (i : Fin k) : (dictatorship i).size = 1 :=
  rfl

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ has exact width $1$. -/
lemma hasExactWidth_dictatorship (i : Fin k) : (dictatorship i).HasExactWidth 1 := by
  simp [dictatorship_def]

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ has width $1$. -/
@[simp, grind =]
lemma width_dictatorship (i : Fin k) : (dictatorship i).width = 1 :=
  width_eq_of_hasExactWidth (hasExactWidth_dictatorship i) (by simp)

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ has width at most $1$. -/
lemma hasWidthAtMost_dictatorship (i : Fin k) : (dictatorship i).HasWidthAtMost 1 :=
  hasWidthAtMost_of_hasExactWidth (hasExactWidth_dictatorship i)

/-- Every term of `BooleanFunction.DNFFormula.dictatorship` at $i$ has distinct variables. -/
lemma hasDistinctTermVars_dictatorship (i : Fin k) : (dictatorship i).HasDistinctTermVars := by
  simp [dictatorship_def]

/-- `BooleanFunction.DNFFormula.dictatorship` at $i$ contains no contradictory term. -/
lemma hasNoContradictoryTerm_dictatorship (i : Fin k) : (dictatorship i).HasNoContradictoryTerm :=
  hasNoContradictoryTerm_of_hasDistinctTermVars (hasDistinctTermVars_dictatorship i)

end DNFFormula

/-- For $\alpha \ge 0$, the $\alpha$-approximate degree of the $i$-th dictatorship on $\Omega_k$ is
at most $1$. -/
lemma approxDegree_dictatorship_le_one {α : ℝ} (hα : 0 ≤ α) (i : Fin k) :
    approxDegree α (fun z : Fin k → Bool ↦ (z i).toReal) ≤ 1 :=
  (approxDegree_le_of_approx (MvPolynomial.X i) fun z ↦ by simpa using hα).trans (by simp)

/-- Any polynomial $\alpha$-approximating the $i$-th dictatorship on $\Omega_k$ with $\alpha < 1/2$
has total degree at least $1$. -/
lemma one_le_totalDegree_of_approx_dictatorship {α : ℝ} (hα : α < 1 / 2) (i : Fin k)
    (p : MvPolynomial (Fin k) ℝ)
    (hp : ∀ z : Fin k → Bool, |evalBool p z - (z i).toReal| ≤ α) : 1 ≤ p.totalDegree := by
  by_contra! hdeg0
  obtain ⟨c, hpC⟩ : ∃ c : ℝ, p = MvPolynomial.C c :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp hdeg0)⟩
  have h0 : |c - 0| ≤ α := by
    have h := hp (fun _ ↦ false)
    rwa [hpC, evalBool_C, Bool.toReal_false] at h
  have h1 : |c - 1| ≤ α := by
    have h := hp (fun _ ↦ true)
    rwa [hpC, evalBool_C, Bool.toReal_true] at h
  linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]

/-- For $0 \le \alpha < 1/2$, the $\alpha$-approximate degree of the $i$-th dictatorship on
$\Omega_k$ is at least $1$. -/
lemma one_le_approxDegree_dictatorship {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (i : Fin k) :
    1 ≤ approxDegree α (fun z : Fin k → Bool ↦ (z i).toReal) :=
  (le_approxDegree_iff hα0 (fun z : Fin k → Bool ↦ (z i).toReal) 1).mpr
    (one_le_totalDegree_of_approx_dictatorship hα i)

/-- For $0 \le \alpha < 1/2$, the $\alpha$-approximate degree of the $i$-th dictatorship
$z \mapsto \rho(z_i)$ on $\Omega_k$ equals $1$. -/
lemma approxDegree_dictatorship_eq_one {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (i : Fin k) :
    approxDegree α (fun z : Fin k → Bool ↦ (z i).toReal) = 1 :=
  le_antisymm (approxDegree_dictatorship_le_one hα0 i)
    (one_le_approxDegree_dictatorship hα0 hα i)

/-- The $(1/3)$-approximate degree of the $i$-th dictatorship $z \mapsto \rho(z_i)$ on $\Omega_k$
equals $1$. -/
theorem approxDegree_one_third_dictatorship (i : Fin k) :
    approxDegree (1 / 3) (fun z : Fin k → Bool ↦ (z i).toReal) = 1 :=
  approxDegree_dictatorship_eq_one (by norm_num) (by norm_num) i

namespace DNFFormula

variable (k) in
/-- The width-$1$, size-$k$ DNF formula $\bigvee_{i=0}^{k-1} z_i$ computing the $k$-variable
disjunction `BooleanFunction.orBool`. -/
def orFormula : DNFFormula k where
  terms := (List.finRange k).map (fun i ↦ {Literal.mk i true})

variable (k) in
/-- Definitional unfolding of `BooleanFunction.DNFFormula.orFormula`. -/
lemma orFormula_def :
    orFormula k = ⟨(List.finRange k).map (fun i ↦ {Literal.mk i true})⟩ :=
  rfl

variable (k) in
/-- The term list of `BooleanFunction.DNFFormula.orFormula` consists of the singleton positive
literals `{(i, true)}` across `List.finRange k`. -/
@[simp, grind =]
lemma terms_orFormula :
    (orFormula k).terms = (List.finRange k).map (fun i ↦ {Literal.mk i true}) :=
  rfl

/-- Membership in the term list of `BooleanFunction.DNFFormula.orFormula`. -/
lemma mem_terms_orFormula {T : Finset (Literal k)} :
    T ∈ (orFormula k).terms ↔ ∃ i : Fin k, {Literal.mk i true} = T := by
  simp [terms_orFormula]

/-- Evaluating `BooleanFunction.DNFFormula.orFormula` at $z$ computes `BooleanFunction.orBool`. -/
@[simp, grind =]
lemma eval_orFormula (z : Fin k → Bool) : (orFormula k).eval z = orBool z := by
  apply Bool.eq_iff_iff.mpr
  simp [eval_eq_true_iff]

variable (k) in
/-- `BooleanFunction.DNFFormula.orFormula` at $k$ computes `BooleanFunction.orBool`. -/
lemma computes_orFormula : (orFormula k).Computes orBool :=
  eval_orFormula

variable (k) in
/-- `BooleanFunction.DNFFormula.orFormula` at $k$ has size $k$. -/
@[simp, grind =]
lemma size_orFormula : (orFormula k).size = k := by
  simp [orFormula_def]

variable (k) in
/-- `BooleanFunction.DNFFormula.orFormula` at $k$ has exact width $1$. -/
lemma hasExactWidth_orFormula : (orFormula k).HasExactWidth 1 := by
  intro T hT
  rcases mem_terms_orFormula.mp hT with ⟨i, rfl⟩
  simp

/-- For $k \ge 1$, `BooleanFunction.DNFFormula.orFormula` at $k$ has width $1$. -/
lemma width_orFormula (hk : 1 ≤ k) : (orFormula k).width = 1 :=
  width_eq_of_hasExactWidth (hasExactWidth_orFormula k) (by simpa using hk)

variable (k) in
/-- `BooleanFunction.DNFFormula.orFormula` at $k$ has width at most $1$. -/
lemma hasWidthAtMost_orFormula : (orFormula k).HasWidthAtMost 1 :=
  hasWidthAtMost_of_hasExactWidth (hasExactWidth_orFormula k)

variable (k) in
/-- Every term of `BooleanFunction.DNFFormula.orFormula` at $k$ has distinct variables. -/
lemma hasDistinctTermVars_orFormula : (orFormula k).HasDistinctTermVars := by
  intro T hT
  rcases mem_terms_orFormula.mp hT with ⟨i, rfl⟩
  exact Term.hasDistinctVars_singleton _

variable (k) in
/-- `BooleanFunction.DNFFormula.orFormula` at $k$ contains no contradictory term. -/
lemma hasNoContradictoryTerm_orFormula : (orFormula k).HasNoContradictoryTerm :=
  hasNoContradictoryTerm_of_hasDistinctTermVars (hasDistinctTermVars_orFormula k)

/-- Non-vacuity witness on `DNFFormula 2`: there exist a DNF formula and a Boolean function on $2$
variables that it computes. -/
lemma exists_computes : ∃ (D : DNFFormula 2) (f : (Fin 2 → Bool) → Bool), D.Computes f :=
  ⟨orFormula 2, orBool, computes_orFormula 2⟩

/-- Negative witness on `DNFFormula 2`: there exist a DNF formula and a Boolean function on $2$
variables that it does not compute. -/
lemma exists_not_computes : ∃ (D : DNFFormula 2) (f : (Fin 2 → Bool) → Bool), ¬ D.Computes f := by
  refine ⟨orFormula 2, fun _ ↦ true, fun h ↦ ?_⟩
  have h0 := h (fun _ ↦ false)
  rw [eval_orFormula, orBool_false] at h0
  exact Bool.false_ne_true h0

/-- Non-vacuity witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables of width at
most $1$. -/
lemma exists_hasWidthAtMost : ∃ D : DNFFormula 2, D.HasWidthAtMost 1 :=
  ⟨orFormula 2, hasWidthAtMost_orFormula 2⟩

/-- Negative witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables whose width
exceeds $0$. -/
lemma exists_not_hasWidthAtMost : ∃ D : DNFFormula 2, ¬ D.HasWidthAtMost 0 :=
  ⟨dictatorship 0, by simp⟩

/-- Non-vacuity witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables of exact
width $1$. -/
lemma exists_hasExactWidth : ∃ D : DNFFormula 2, D.HasExactWidth 1 :=
  ⟨orFormula 2, hasExactWidth_orFormula 2⟩

/-- Negative witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables that does not
have exact width $2$. -/
lemma exists_not_hasExactWidth : ∃ D : DNFFormula 2, ¬ D.HasExactWidth 2 :=
  ⟨dictatorship 0, by simp⟩

/-- Non-vacuity witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables whose terms
have distinct variables. -/
lemma exists_hasDistinctTermVars : ∃ D : DNFFormula 2, D.HasDistinctTermVars :=
  ⟨orFormula 2, hasDistinctTermVars_orFormula 2⟩

/-- Negative witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables with a term
containing duplicate variables. -/
lemma exists_not_hasDistinctTermVars : ∃ D : DNFFormula 2, ¬ D.HasDistinctTermVars := by
  rcases Term.exists_not_hasDistinctVars with ⟨T, hT⟩
  exact ⟨⟨[T]⟩, by simpa using hT⟩

/-- Non-vacuity witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables with no
contradictory term. -/
lemma exists_hasNoContradictoryTerm : ∃ D : DNFFormula 2, D.HasNoContradictoryTerm :=
  ⟨orFormula 2, hasNoContradictoryTerm_orFormula 2⟩

/-- Negative witness on `DNFFormula 2`: there exists a DNF formula on $2$ variables containing a
contradictory term. -/
lemma exists_not_hasNoContradictoryTerm : ∃ D : DNFFormula 2, ¬ D.HasNoContradictoryTerm := by
  rcases exists_not_hasDistinctTermVars with ⟨D, hD⟩
  exact ⟨D, fun h ↦ hD (hasDistinctTermVars_of_hasNoContradictoryTerm h)⟩

end DNFFormula

end DictatorshipAndDisjunction

end BooleanFunction
