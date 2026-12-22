/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BooleanFunction.SequentialCounter

/-!
# CNF Variable Renaming and Boolean Gadget Clauses

This module develops variable renaming on `BooleanFunction.Literal` and `BooleanFunction.CNF`
formulas together with standard binary and ternary CNF gadget clauses for Boolean equality,
exclusive-or, and flag-guarded conditional equality:

1. **Literal and CNF variable renaming**: `BooleanFunction.Literal.map` and
   `BooleanFunction.CNF.mapVars`, functoriality and list algebraic laws (`var_map`, `polarity_map`,
   `negate_map`, `eval_map`, `map_id`, `map_comp`, `mapVars_def`, `mapVars_nil`, `mapVars_cons`,
   `mapVars_append`, `mapVars_id`, `mapVars_comp`, `length_mapVars`), the pullback evaluation
   identity `BooleanFunction.evalCNF_mapVars`, clause-width preservation
   `BooleanFunction.CNF.card_le_of_mem_mapVars`, and satisfiability transfer
   (`BooleanFunction.CNF.IsSatisfiable.of_mapVars`,
   `BooleanFunction.CNF.IsSatisfiable.mapVars_of_injective`,
   `BooleanFunction.CNF.isSatisfiable_mapVars_iff`,
   `BooleanFunction.CNF.isSatisfiable_mapVars_iff_of_injective`,
   `BooleanFunction.CNF.isSatisfiable_mapVars_iff_of_equiv`).
2. **Boolean equality, XOR, and conditional-equality CNF gadgets**: `BooleanFunction.equalClauses`
   ($x_u = x_v$), `BooleanFunction.xorClauses` ($x_u \ne x_v$), and
   `BooleanFunction.condEqualClauses` ($x_{\mathrm{flag}} = \mathrm{false} \implies x_u = x_v$),
   their semantic characterizations (`BooleanFunction.evalCNF_equalClauses_eq_true_iff`,
   `BooleanFunction.evalCNF_xorClauses_eq_true_iff`,
   `BooleanFunction.evalCNF_condEqualClauses_eq_true_iff`), clause lengths and width bounds,
   variable-renaming naturality, and concrete examples on `Fin 2` and `Fin 3`.

## Main definitions

- `BooleanFunction.Literal.map`, `BooleanFunction.CNF.mapVars`: variable renaming on literals and
  syntactic CNF formulas.
- `BooleanFunction.equalClauses`: binary CNF equality gadget ($x_u = x_v$).
- `BooleanFunction.xorClauses`: binary CNF exclusive-or gadget ($x_u \ne x_v$).
- `BooleanFunction.condEqualClauses`: ternary CNF conditional-equality gadget
  ($x_{\mathrm{flag}} = \mathrm{false} \implies x_u = x_v$).

## Main results

- `BooleanFunction.evalCNF_mapVars`: pullback evaluation law for `BooleanFunction.CNF.mapVars`.
- `BooleanFunction.CNF.IsSatisfiable.of_mapVars`,
  `BooleanFunction.CNF.IsSatisfiable.mapVars_of_eq_on_fibers`,
  `BooleanFunction.CNF.isSatisfiable_mapVars_iff`,
  `BooleanFunction.CNF.IsSatisfiable.mapVars_of_injective`,
  `BooleanFunction.CNF.isSatisfiable_mapVars_iff_of_injective`,
  `BooleanFunction.CNF.isSatisfiable_mapVars_iff_of_equiv`: satisfiability transfer and
  equisatisfiability under variable renaming.
- `BooleanFunction.evalCNF_equalClauses_eq_true_iff`,
  `BooleanFunction.evalCNF_xorClauses_eq_true_iff`,
  `BooleanFunction.evalCNF_condEqualClauses_eq_true_iff`: exact semantic characterizations of the
  equality, exclusive-or, and conditional-equality gadgets.
- `BooleanFunction.exists_evalCNF_equalClauses_fin_two`,
  `BooleanFunction.not_isSatisfiable_equalClauses_and_xorClauses_fin_two`,
  `BooleanFunction.exists_evalCNF_condEqualClauses_fin_three`,
  `BooleanFunction.exists_surjective_isSatisfiable_not_isSatisfiable_mapVars_fin_two`: concrete
  satisfiability, unsatisfiability, and counterexample results on `Fin 2` and `Fin 3`.

## References

- C. A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete Applied Mathematics,
  1984, `doi:10.1016/0166-218x(84)90081-7`.
- M. R. Krom, *The Decision Problem for a Class of First-Order Formulas in Which all Disjunctions
  are Binary*, Mathematical Logic Quarterly, 1967, `doi:10.1002/malq.19670130104`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139814782`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2008,
  `doi:10.1002/9780470277331`.
* Zhenjun Liu, Leroy Chew, Marijn J. H. Heule, *Avoiding Monochromatic Rectangles Using Shift
  Patterns*, arXiv:2012.12582 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### 1. Literal and CNF Variable Renaming -/

section VariableRenaming

namespace Literal

/-- Renames the variable index of a Boolean literal $l : \mathrm{Literal}\,d_1$ along
$g : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$, preserving its polarity. -/
@[expose] def map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) : Literal d₂ :=
  ⟨g l.var, l.polarity⟩

/-- Definitional unfolding of `BooleanFunction.Literal.map`. -/
lemma map_def {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) :
    l.map g = ⟨g l.var, l.polarity⟩ :=
  rfl

/-- Variable index of a mapped Boolean literal `l.map g`. -/
@[simp, grind =]
lemma var_map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) :
    (l.map g).var = g l.var :=
  rfl

/-- Polarity of a mapped Boolean literal `l.map g`. -/
@[simp, grind =]
lemma polarity_map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) :
    (l.map g).polarity = l.polarity :=
  rfl

/-- Polarity negation commutes with variable renaming `BooleanFunction.Literal.map`. -/
@[simp, grind =]
lemma negate_map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) :
    (l.map g).negate = l.negate.map g :=
  rfl

/-- Evaluating a renamed literal `l.map g` at $x$ equals evaluating $l$ at the pulled-back
assignment $x \circ g$. -/
@[simp, grind =]
lemma eval_map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (l : Literal d₁) (x : Fin d₂ → Bool) :
    (l.map g).eval x = l.eval (x ∘ g) :=
  rfl

/-- Renaming a literal along `id` is the identity. -/
@[simp, grind =]
lemma map_id {d : ℕ} (l : Literal d) : l.map id = l :=
  rfl

/-- Sequential variable renaming on `BooleanFunction.Literal` composes via `h ∘ g`. -/
@[simp, grind =]
lemma map_comp {d₁ d₂ d₃ : ℕ} (g : Fin d₁ → Fin d₂) (h : Fin d₂ → Fin d₃)
    (l : Literal d₁) :
    (l.map g).map h = l.map (h ∘ g) :=
  rfl

end Literal

/-- Evaluating a clause image `C.image (Literal.map g)` at $x$ equals evaluating $C$ at
$x \circ g$. -/
@[simp, grind =]
lemma evalClause_image_map {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (C : Finset (Literal d₁))
    (x : Fin d₂ → Bool) :
    evalClause (C.image (Literal.map g)) x = evalClause C (x ∘ g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause_eq_true_iff, Finset.mem_image, exists_exists_and_eq_and, Literal.eval_map]

namespace CNF

/-- Renames all variables in a syntactic CNF formula $F : \mathrm{CNF}\,d_1$ along
$g : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$ by mapping `Finset.image (Literal.map g)` over the
clause list. -/
@[expose] def mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F : CNF d₁) : CNF d₂ :=
  F.map (Finset.image (Literal.map g))

/-- Definitional unfolding of `BooleanFunction.CNF.mapVars`. -/
lemma mapVars_def {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F : CNF d₁) :
    F.mapVars g = F.map (Finset.image (Literal.map g)) :=
  rfl

/-- Renaming variables of the empty CNF formula yields the empty CNF formula. -/
@[simp, grind =]
lemma mapVars_nil {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) :
    CNF.mapVars g ([] : CNF d₁) = [] :=
  rfl

/-- Renaming variables distributes over clause `cons`. -/
@[simp, grind =]
lemma mapVars_cons {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂)
    (C : Finset (Literal d₁)) (F : CNF d₁) :
    CNF.mapVars g (C :: F) = C.image (Literal.map g) :: F.mapVars g :=
  rfl

/-- Renaming variables distributes over CNF list concatenation `++`. -/
@[simp, grind =]
lemma mapVars_append {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F₁ F₂ : CNF d₁) :
    (F₁ ++ F₂).mapVars g = F₁.mapVars g ++ F₂.mapVars g :=
  List.map_append

/-- Renaming variables along `id` leaves a CNF formula unchanged. -/
@[simp, grind =]
lemma mapVars_id {d : ℕ} (F : CNF d) : F.mapVars id = F := by
  have hid : Literal.map (id : Fin d → Fin d) = id := funext Literal.map_id
  have himg : Finset.image (id : Literal d → Literal d) = id :=
    funext fun _ ↦ Finset.image_id
  rw [mapVars_def, hid, himg, List.map_id]

/-- Sequential variable renaming on `BooleanFunction.CNF` composes via `h ∘ g`. -/
@[simp, grind =]
lemma mapVars_comp {d₁ d₂ d₃ : ℕ} (g : Fin d₁ → Fin d₂) (h : Fin d₂ → Fin d₃)
    (F : CNF d₁) :
    (F.mapVars g).mapVars h = F.mapVars (h ∘ g) := by
  rw [mapVars_def, mapVars_def, mapVars_def, List.map_map]
  congr 1
  funext C
  simp only [Function.comp_apply, Finset.image_image]
  rfl

/-- Variable renaming preserves the number of clauses in a CNF formula. -/
@[simp, grind =]
lemma length_mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F : CNF d₁) :
    (F.mapVars g).length = F.length :=
  List.length_map _

/-- Variable renaming does not increase the width of any clause in a CNF formula. -/
lemma card_le_of_mem_mapVars {d₁ d₂ k : ℕ} (g : Fin d₁ → Fin d₂) {F : CNF d₁}
    (hF : ∀ C ∈ F, C.card ≤ k) {C' : Finset (Literal d₂)} (hC' : C' ∈ F.mapVars g) :
    C'.card ≤ k := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
  exact Finset.card_image_le.trans (hF C hC)

end CNF

/-- Pullback evaluation identity: evaluating `F.mapVars g` at $x$ equals evaluating $F$ at
$x \circ g$. -/
@[simp, grind =]
theorem evalCNF_mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F : CNF d₁)
    (x : Fin d₂ → Bool) :
    evalCNF (F.mapVars g) x = evalCNF F (x ∘ g) := by
  rw [CNF.mapVars_def, evalCNF_map, evalCNF_def]
  congr 1
  ext C
  exact evalClause_image_map g C x

namespace CNF

/-- Backward satisfiability transfer: if `F.mapVars g` is satisfiable, then $F$ is satisfiable. -/
theorem IsSatisfiable.of_mapVars {d₁ d₂ : ℕ} {g : Fin d₁ → Fin d₂} {F : CNF d₁}
    (h : (F.mapVars g).IsSatisfiable) : F.IsSatisfiable := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ∘ g, (evalCNF_mapVars g F x).symm.trans hx⟩

/-- Forward satisfiability transfer for assignments constant on the fibers of $g$. -/
theorem IsSatisfiable.mapVars_of_eq_on_fibers {d₁ d₂ : ℕ} {g : Fin d₁ → Fin d₂}
    {F : CNF d₁} {x : Fin d₁ → Bool} (hx : evalCNF F x = true)
    (hfib : ∀ a b : Fin d₁, g a = g b → x a = x b) :
    (F.mapVars g).IsSatisfiable := by
  classical
  refine ⟨fun j ↦ if h : ∃ a : Fin d₁, g a = j then x h.choose else false, ?_⟩
  rw [evalCNF_mapVars]
  have hcomp :
      (fun j ↦ if h : ∃ a : Fin d₁, g a = j then x h.choose else false) ∘ g = x := by
    ext a
    simp only [Function.comp_apply]
    split_ifs with ha
    · exact hfib ha.choose a ha.choose_spec
    · exact False.elim (ha ⟨a, rfl⟩)
  rw [hcomp, hx]

/-- Exact satisfiability characterization of `F.mapVars g` in terms of assignments to $F$
that are constant on the fibers of $g$. -/
theorem isSatisfiable_mapVars_iff {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (F : CNF d₁) :
    (F.mapVars g).IsSatisfiable ↔
      ∃ x : Fin d₁ → Bool, evalCNF F x = true ∧ ∀ a b : Fin d₁, g a = g b → x a = x b := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ g, (evalCNF_mapVars g F y).symm.trans hy, fun a b hab ↦ ?_⟩,
    fun ⟨x, hx, hfib⟩ ↦ IsSatisfiable.mapVars_of_eq_on_fibers hx hfib⟩
  simp only [Function.comp_apply, hab]

/-- Forward satisfiability transfer along an injective variable renaming
$g : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$. -/
theorem IsSatisfiable.mapVars_of_injective {d₁ d₂ : ℕ} {g : Fin d₁ → Fin d₂}
    (hg : Function.Injective g) {F : CNF d₁} (h : F.IsSatisfiable) :
    (F.mapVars g).IsSatisfiable := by
  obtain ⟨x, hx⟩ := h
  exact IsSatisfiable.mapVars_of_eq_on_fibers hx fun a b hab ↦ by rw [hg hab]

/-- Equisatisfiability under an injective variable renaming
$g : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$. -/
theorem isSatisfiable_mapVars_iff_of_injective {d₁ d₂ : ℕ} {g : Fin d₁ → Fin d₂}
    (hg : Function.Injective g) (F : CNF d₁) :
    (F.mapVars g).IsSatisfiable ↔ F.IsSatisfiable :=
  ⟨IsSatisfiable.of_mapVars, IsSatisfiable.mapVars_of_injective hg⟩

/-- Equisatisfiability under a variable bijection $e : \mathrm{Fin}\,d_1 \simeq \mathrm{Fin}\,d_2$.
-/
theorem isSatisfiable_mapVars_iff_of_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (F : CNF d₁) :
    (F.mapVars e).IsSatisfiable ↔ F.IsSatisfiable :=
  isSatisfiable_mapVars_iff_of_injective e.injective F

end CNF

end VariableRenaming

/-! ### 2. Boolean Equality, XOR, and Conditional-Equality CNF Gadgets -/

section GadgetClauses

/-- Binary CNF gadget enforcing $x_u = x_v$, consisting of the two implication clauses
$\{\neg u, v\}$ and $\{\neg v, u\}$. -/
@[expose] def equalClauses {d : ℕ} (u v : Fin d) : CNF d :=
  [{Literal.mk u false, Literal.mk v true}, {Literal.mk v false, Literal.mk u true}]

/-- Definitional unfolding of `BooleanFunction.equalClauses`. -/
lemma equalClauses_def {d : ℕ} (u v : Fin d) :
    equalClauses u v =
      [{Literal.mk u false, Literal.mk v true}, {Literal.mk v false, Literal.mk u true}] :=
  rfl

/-- `BooleanFunction.equalClauses u v` has length $2$. -/
@[simp]
lemma length_equalClauses {d : ℕ} (u v : Fin d) : (equalClauses u v).length = 2 :=
  rfl

/-- Every clause in `BooleanFunction.equalClauses u v` has width at most $2$. -/
lemma card_le_two_of_mem_equalClauses {d : ℕ} {u v : Fin d} {C : Finset (Literal d)}
    (hC : C ∈ equalClauses u v) : C.card ≤ 2 := by
  rcases List.mem_cons.mp hC with rfl | hC
  · exact card_pair_le_two _ _
  · rw [List.mem_singleton.mp hC]
    exact card_pair_le_two _ _

/-- Renaming variables in `BooleanFunction.equalClauses u v` yields
`BooleanFunction.equalClauses (g u) (g v)`. -/
@[simp]
lemma equalClauses_mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (u v : Fin d₁) :
    (equalClauses u v).mapVars g = equalClauses (g u) (g v) := by
  simp [equalClauses_def, CNF.mapVars_def, Literal.map_def]

/-- Semantic characterization of `BooleanFunction.equalClauses`: `equalClauses u v` evaluates to
`true` at $x$ if and only if $x_u = x_v$. -/
@[grind =]
theorem evalCNF_equalClauses_eq_true_iff {d : ℕ} (u v : Fin d) (x : Fin d → Bool) :
    evalCNF (equalClauses u v) x = true ↔ x u = x v := by
  rw [equalClauses_def, evalCNF_cons, evalCNF_singleton, Bool.and_eq_true,
    evalClause_imp, evalClause_imp]
  cases x u <;> cases x v <;> decide

/-- Binary CNF gadget enforcing $x_u \ne x_v$, consisting of the two clauses $\{u, v\}$ and
$\{\neg u, \neg v\}$. -/
@[expose] def xorClauses {d : ℕ} (u v : Fin d) : CNF d :=
  [{Literal.mk u true, Literal.mk v true}, {Literal.mk u false, Literal.mk v false}]

/-- Definitional unfolding of `BooleanFunction.xorClauses`. -/
lemma xorClauses_def {d : ℕ} (u v : Fin d) :
    xorClauses u v =
      [{Literal.mk u true, Literal.mk v true}, {Literal.mk u false, Literal.mk v false}] :=
  rfl

/-- `BooleanFunction.xorClauses u v` has length $2$. -/
@[simp]
lemma length_xorClauses {d : ℕ} (u v : Fin d) : (xorClauses u v).length = 2 :=
  rfl

/-- Every clause in `BooleanFunction.xorClauses u v` has width at most $2$. -/
lemma card_le_two_of_mem_xorClauses {d : ℕ} {u v : Fin d} {C : Finset (Literal d)}
    (hC : C ∈ xorClauses u v) : C.card ≤ 2 := by
  rcases List.mem_cons.mp hC with rfl | hC
  · exact card_pair_le_two _ _
  · rw [List.mem_singleton.mp hC]
    exact card_pair_le_two _ _

/-- Renaming variables in `BooleanFunction.xorClauses u v` yields
`BooleanFunction.xorClauses (g u) (g v)`. -/
@[simp]
lemma xorClauses_mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (u v : Fin d₁) :
    (xorClauses u v).mapVars g = xorClauses (g u) (g v) := by
  simp [xorClauses_def, CNF.mapVars_def, Literal.map_def]

/-- Semantic characterization of `BooleanFunction.xorClauses`: `xorClauses u v` evaluates to `true`
at $x$ if and only if $x_u \ne x_v$. -/
@[grind =]
theorem evalCNF_xorClauses_eq_true_iff {d : ℕ} (u v : Fin d) (x : Fin d → Bool) :
    evalCNF (xorClauses u v) x = true ↔ x u ≠ x v := by
  rw [xorClauses_def, evalCNF_cons, evalCNF_singleton, Bool.and_eq_true,
    evalClause_or, evalClause_nand]
  cases x u <;> cases x v <;> decide

/-- Ternary CNF gadget enforcing $x_{\mathrm{flag}} = \mathrm{false} \implies x_u = x_v$,
consisting of $\{\neg u, v, \mathrm{flag}\}$ and $\{\neg v, u, \mathrm{flag}\}$. -/
@[expose] def condEqualClauses {d : ℕ} (u v flag : Fin d) : CNF d :=
  [{Literal.mk u false, Literal.mk v true, Literal.mk flag true},
   {Literal.mk v false, Literal.mk u true, Literal.mk flag true}]

/-- Definitional unfolding of `BooleanFunction.condEqualClauses`. -/
lemma condEqualClauses_def {d : ℕ} (u v flag : Fin d) :
    condEqualClauses u v flag =
      [{Literal.mk u false, Literal.mk v true, Literal.mk flag true},
       {Literal.mk v false, Literal.mk u true, Literal.mk flag true}] :=
  rfl

/-- `BooleanFunction.condEqualClauses u v flag` has length $2$. -/
@[simp]
lemma length_condEqualClauses {d : ℕ} (u v flag : Fin d) :
    (condEqualClauses u v flag).length = 2 :=
  rfl

/-- Every clause in `BooleanFunction.condEqualClauses u v flag` has width at most $3$. -/
lemma card_le_three_of_mem_condEqualClauses {d : ℕ} {u v flag : Fin d}
    {C : Finset (Literal d)} (hC : C ∈ condEqualClauses u v flag) : C.card ≤ 3 := by
  rcases List.mem_cons.mp hC with rfl | hC
  · exact card_triple_le_three _ _ _
  · rw [List.mem_singleton.mp hC]
    exact card_triple_le_three _ _ _

/-- Renaming variables in `BooleanFunction.condEqualClauses u v flag` yields
`BooleanFunction.condEqualClauses (g u) (g v) (g flag)`. -/
@[simp]
lemma condEqualClauses_mapVars {d₁ d₂ : ℕ} (g : Fin d₁ → Fin d₂) (u v flag : Fin d₁) :
    (condEqualClauses u v flag).mapVars g = condEqualClauses (g u) (g v) (g flag) := by
  simp [condEqualClauses_def, CNF.mapVars_def, Literal.map_def]

/-- Semantic characterization of `BooleanFunction.condEqualClauses`: `condEqualClauses u v flag`
evaluates to `true` at $x$ if and only if
$x_{\mathrm{flag}} = \mathrm{false} \implies x_u = x_v$. -/
@[grind =]
theorem evalCNF_condEqualClauses_eq_true_iff {d : ℕ} (u v flag : Fin d)
    (x : Fin d → Bool) :
    evalCNF (condEqualClauses u v flag) x = true ↔ (x flag = false → x u = x v) := by
  rw [condEqualClauses_def, evalCNF_cons, evalCNF_singleton, Bool.and_eq_true,
    evalClause_imp_or, evalClause_imp_or]
  cases x flag <;> cases x u <;> cases x v <;> decide

end GadgetClauses

/-! ### 3. Concrete Examples and Counterexamples -/

section ConcreteExamples

/-- `equalClauses 0 1` on `Fin 2` is satisfied by the all-`true` assignment. -/
theorem exists_evalCNF_equalClauses_fin_two :
    ∃ x : Fin 2 → Bool, evalCNF (equalClauses (0 : Fin 2) 1) x = true := by
  refine ⟨fun _ ↦ true, ?_⟩
  rw [evalCNF_equalClauses_eq_true_iff]

/-- Conjoining `equalClauses 0 1` and `xorClauses 0 1` on `Fin 2` yields an unsatisfiable
$2$-CNF formula. -/
theorem not_isSatisfiable_equalClauses_and_xorClauses_fin_two :
    ¬ (equalClauses (0 : Fin 2) 1 ++ xorClauses (0 : Fin 2) 1).IsSatisfiable := by
  rintro ⟨x, hx⟩
  rw [evalCNF_append, Bool.and_eq_true, evalCNF_equalClauses_eq_true_iff,
    evalCNF_xorClauses_eq_true_iff] at hx
  exact hx.2 hx.1

/-- When the flag variable $2$ is `true`, `condEqualClauses 0 1 2` on `Fin 3` is satisfied by
`![true, false, true]` even though variables $0$ and $1$ take distinct Boolean values. -/
theorem exists_evalCNF_condEqualClauses_fin_three :
    ∃ x : Fin 3 → Bool,
      x 0 ≠ x 1 ∧ evalCNF (condEqualClauses (0 : Fin 3) 1 2) x = true := by
  refine ⟨![true, false, true], by decide, ?_⟩
  rw [evalCNF_condEqualClauses_eq_true_iff]
  intro h
  exact Bool.noConfusion h

/-- Surjectivity of a variable map $g : \mathrm{Fin}\,2 \to \mathrm{Fin}\,1$ is not sufficient
to preserve CNF satisfiability under `CNF.mapVars`, because $g$ can merge distinct variables of
opposite polarities. -/
theorem exists_surjective_isSatisfiable_not_isSatisfiable_mapVars_fin_two :
    let g : Fin 2 → Fin 1 := fun _ ↦ 0
    let F : CNF 2 := [{Literal.mk 0 true}, {Literal.mk 1 false}]
    Function.Surjective g ∧ F.IsSatisfiable ∧ ¬ (F.mapVars g).IsSatisfiable := by
  refine ⟨fun y ↦ ⟨0, Fin.ext (by omega)⟩,
    ⟨fun i ↦ decide (i = 0), by decide⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [evalCNF_mapVars] at hy
  have h01 : (y ∘ (fun _ : Fin 2 ↦ (0 : Fin 1))) 0 =
      (y ∘ (fun _ : Fin 2 ↦ (0 : Fin 1))) 1 := rfl
  rw [evalCNF_cons, evalCNF_singleton, evalClause_singleton, evalClause_singleton,
    Literal.eval_mk_true, Literal.eval_mk_false, Bool.and_eq_true, Bool.not_eq_true'] at hy
  rw [h01, hy.2] at hy
  exact Bool.noConfusion hy.1

end ConcreteExamples

end BooleanFunction
