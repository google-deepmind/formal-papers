module

public import Mathlib.ModelTheory.Complexity

/-!
# Prenex Hierarchy, Negation Duality, and Semantic Prenex Fragments
This module develops first-order literals and finite list connectives, positive Boolean formula
fragments, the syntactic prenex $\Sigma_n$ and $\Pi_n$ alternation hierarchy with negation pushing,
and the semantic $\Sigma_n$ and $\Pi_n$ fragments relative to an $L$-structure $M$.

## Main declarations
- `FirstOrder.Language.BoundedFormula.IsLiteral`, `FirstOrder.Language.BoundedFormula.listInf`,
  `FirstOrder.Language.BoundedFormula.listSup`: first-order literals and finite list connectives.
- `FirstOrder.Language.BoundedFormula.IsFragment`: positive Boolean fragments of bounded formulas.
- `FirstOrder.Language.BoundedFormula.IsSigma`, `FirstOrder.Language.BoundedFormula.IsPi`,
  `FirstOrder.Language.BoundedFormula.pushNeg`: syntactic $\Sigma_n$ and $\Pi_n$ prenex hierarchy
  and recursive quantifier negation pushing.
- `FirstOrder.Language.BoundedFormula.EquivalentIn`,
  `FirstOrder.Language.BoundedFormula.sigmaFragment`,
  `FirstOrder.Language.BoundedFormula.piFragment`,
  `FirstOrder.Language.BoundedFormula.IsQF.mem_sigmaFragment`,
  `FirstOrder.Language.BoundedFormula.IsQF.mem_piFragment`,
  `FirstOrder.Language.BoundedFormula.sigmaFragment_subset_piFragment_succ`,
  `FirstOrder.Language.BoundedFormula.piFragment_subset_sigmaFragment_succ`,
  `FirstOrder.Language.BoundedFormula.ex_mem_sigmaFragment_succ`,
  `FirstOrder.Language.BoundedFormula.all_mem_piFragment_succ`,
  `FirstOrder.Language.BoundedFormula.isFragment_sigmaFragment`,
  `FirstOrder.Language.BoundedFormula.isFragment_piFragment`,
  `FirstOrder.Language.BoundedFormula.imp_mem_piFragment`,
  `FirstOrder.Language.BoundedFormula.imp_mem_sigmaFragment`: semantic equivalence in $M$ and
  closure of semantic $\Sigma_n$ and $\Pi_n$ fragments under inclusions, quantifiers, positive
  Boolean connectives, and implication.

## References

* Stefan Hetzl, Jannik Vierling, *Induction and Skolemization in saturation theorem proving*,
  arXiv:2105.07734 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w u' v'

namespace FirstOrder.Language.BoundedFormula

section LiteralsAndListConnectives
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u'} {k : ℕ}
/-- A bounded $L$-formula is a *literal* if it is atomic or the negation of an atomic formula. -/
def IsLiteral (φ : L.BoundedFormula α k) : Prop :=
  φ.IsAtomic ∨ ∃ ψ : L.BoundedFormula α k, ψ.IsAtomic ∧ φ = ∼ψ

/-- A bounded formula is a literal iff it is atomic or the negation of an atomic formula. -/
@[simp, grind =] lemma isLiteral_iff (φ : L.BoundedFormula α k) :
    φ.IsLiteral ↔ φ.IsAtomic ∨ ∃ ψ : L.BoundedFormula α k, ψ.IsAtomic ∧ φ = ∼ψ := Iff.rfl

/-- Every atomic bounded formula is a literal. -/
lemma IsAtomic.isLiteral {φ : L.BoundedFormula α k} (h : φ.IsAtomic) : φ.IsLiteral := Or.inl h

/-- The negation of an atomic bounded formula is a literal. -/
lemma IsAtomic.isLiteral_not {φ : L.BoundedFormula α k} (h : φ.IsAtomic) : (∼φ).IsLiteral :=
  Or.inr ⟨φ, h, rfl⟩

/-- Every literal is quantifier-free. -/
lemma IsLiteral.isQF {φ : L.BoundedFormula α k} (h : φ.IsLiteral) : φ.IsQF :=
  h.elim IsAtomic.isQF fun ⟨_, hψ, hEq⟩ ↦ hEq ▸ hψ.isQF.not

/-- The falsum formula `⊥` is not a literal. -/
theorem not_isLiteral_bot : ¬ (⊥ : L.BoundedFormula α k).IsLiteral := by
  rintro (h | ⟨_, _, hEq⟩) <;> cases ‹_›

/-- Finite list conjunction of bounded $L$-formulas (`[] ↦ ⊤`, `φ :: fs ↦ φ ⊓ listInf fs`). -/
def listInf : List (L.BoundedFormula α k) → L.BoundedFormula α k
  | [] => ⊤
  | φ :: fs => φ ⊓ listInf fs

/-- Expresses `listInf fs` as a right fold of `· ⊓ ·` starting at `⊤`. -/
lemma listInf_def (fs : List (L.BoundedFormula α k)) : listInf fs = fs.foldr (· ⊓ ·) ⊤ := by
  induction fs with | nil => rfl | cons φ _ ih => exact congrArg (φ ⊓ ·) ih

/-- The list conjunction of the empty list is `⊤`. -/
@[simp, grind =] lemma listInf_nil : listInf ([] : List (L.BoundedFormula α k)) = ⊤ := rfl

/-- The list conjunction of `φ :: fs` is `φ ⊓ listInf fs`. -/
@[simp, grind =] lemma listInf_cons (φ : L.BoundedFormula α k) (fs : List (L.BoundedFormula α k)) :
    listInf (φ :: fs) = φ ⊓ listInf fs := rfl

/-- Realizing `listInf fs` at `(v, xs)` holds iff every formula in `fs` is realized at `(v, xs)`. -/
@[simp, grind =]
theorem realize_listInf (fs : List (L.BoundedFormula α k)) (v : α → M) (xs : Fin k → M) :
    (listInf fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with | nil => simp | cons _ _ ih => simp [ih]

/-- A finite list conjunction of quantifier-free formulas is quantifier-free. -/
lemma IsQF.listInf {fs : List (L.BoundedFormula α k)} (hfs : ∀ φ ∈ fs, φ.IsQF) :
    (BoundedFormula.listInf fs).IsQF := by
  induction fs with
  | nil => exact IsQF.top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

/-- Finite list disjunction of bounded $L$-formulas (`[] ↦ ⊥`, `φ :: fs ↦ φ ⊔ listSup fs`). -/
def listSup : List (L.BoundedFormula α k) → L.BoundedFormula α k
  | [] => ⊥
  | φ :: fs => φ ⊔ listSup fs

/-- Expresses `listSup fs` as a right fold of `· ⊔ ·` starting at `⊥`. -/
lemma listSup_def (fs : List (L.BoundedFormula α k)) : listSup fs = fs.foldr (· ⊔ ·) ⊥ := by
  induction fs with | nil => rfl | cons φ _ ih => exact congrArg (φ ⊔ ·) ih

/-- The list disjunction of the empty list is `⊥`. -/
@[simp, grind =] lemma listSup_nil : listSup ([] : List (L.BoundedFormula α k)) = ⊥ := rfl

/-- The list disjunction of `φ :: fs` is `φ ⊔ listSup fs`. -/
@[simp, grind =] lemma listSup_cons (φ : L.BoundedFormula α k) (fs : List (L.BoundedFormula α k)) :
    listSup (φ :: fs) = φ ⊔ listSup fs := rfl

/-- Realizing `listSup fs` at `(v, xs)` holds iff some formula in `fs` is realized at `(v, xs)`. -/
@[simp, grind =]
theorem realize_listSup (fs : List (L.BoundedFormula α k)) (v : α → M) (xs : Fin k → M) :
    (listSup fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs := by
  induction fs with | nil => simp | cons _ _ ih => simp [ih]

/-- A finite list disjunction of quantifier-free formulas is quantifier-free. -/
lemma IsQF.listSup {fs : List (L.BoundedFormula α k)} (hfs : ∀ φ ∈ fs, φ.IsQF) :
    (BoundedFormula.listSup fs).IsQF := by
  induction fs with
  | nil => exact isQF_bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem φ hψ))

end LiteralsAndListConnectives
section Fragments
variable {L : Language.{u, v}} {α : Type u'} {k : ℕ}
/-- A set `Δ` of bounded $L$-formulas is a *positive Boolean fragment* if it contains `⊥` and `⊤`
and is closed under `⊓` and `⊔`. -/
def IsFragment (Δ : Set (L.BoundedFormula α k)) : Prop :=
  ⊥ ∈ Δ ∧ ⊤ ∈ Δ ∧ (∀ ⦃φ ψ⦄, φ ∈ Δ → ψ ∈ Δ → φ ⊓ ψ ∈ Δ) ∧
    (∀ ⦃φ ψ⦄, φ ∈ Δ → ψ ∈ Δ → φ ⊔ ψ ∈ Δ)

/-- Unfolds `IsFragment Δ` into closure under `⊥`, `⊤`, `⊓`, and `⊔`. -/
@[simp, grind =] lemma isFragment_iff (Δ : Set (L.BoundedFormula α k)) :
    IsFragment Δ ↔ ⊥ ∈ Δ ∧ ⊤ ∈ Δ ∧ (∀ ⦃φ ψ⦄, φ ∈ Δ → ψ ∈ Δ → φ ⊓ ψ ∈ Δ) ∧
      (∀ ⦃φ ψ⦄, φ ∈ Δ → ψ ∈ Δ → φ ⊔ ψ ∈ Δ) := Iff.rfl

/-- Every positive Boolean fragment contains `⊥`. -/
lemma IsFragment.bot_mem {Δ : Set (L.BoundedFormula α k)} (h : IsFragment Δ) : ⊥ ∈ Δ := h.1

/-- Every positive Boolean fragment contains `⊤`. -/
lemma IsFragment.top_mem {Δ : Set (L.BoundedFormula α k)} (h : IsFragment Δ) : ⊤ ∈ Δ := h.2.1

/-- Every positive Boolean fragment is closed under `⊓`. -/
lemma IsFragment.inf_mem {Δ : Set (L.BoundedFormula α k)} (h : IsFragment Δ)
    {φ ψ : L.BoundedFormula α k} (hφ : φ ∈ Δ) (hψ : ψ ∈ Δ) : φ ⊓ ψ ∈ Δ := h.2.2.1 hφ hψ

/-- Every positive Boolean fragment is closed under `⊔`. -/
lemma IsFragment.sup_mem {Δ : Set (L.BoundedFormula α k)} (h : IsFragment Δ)
    {φ ψ : L.BoundedFormula α k} (hφ : φ ∈ Δ) (hψ : ψ ∈ Δ) : φ ⊔ ψ ∈ Δ := h.2.2.2 hφ hψ

/-- The set `Set.univ` of all bounded formulas is a positive Boolean fragment. -/
theorem isFragment_univ : IsFragment (Set.univ : Set (L.BoundedFormula α k)) :=
  ⟨trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The empty set of bounded formulas is not a positive Boolean fragment. -/
theorem not_isFragment_empty : ¬ IsFragment (∅ : Set (L.BoundedFormula α k)) := fun h ↦ h.bot_mem

/-- The set of quantifier-free bounded formulas is a positive Boolean fragment. -/
theorem isFragment_setOf_isQF : IsFragment {φ : L.BoundedFormula α k | φ.IsQF} :=
  ⟨isQF_bot, IsQF.top, fun _ _ hφ hψ ↦ hφ.inf hψ, fun _ _ hφ hψ ↦ hφ.sup hψ⟩

end Fragments
section SyntacticPrenexHierarchy
variable {L : Language.{u, v}} {α : Type u'} {β : Type v'}
/-- Existential closure step of the syntactic prenex hierarchy over a family `P` of bounded
formulas across all bound arities. -/
inductive IsSigmaSucc (P : ∀ k : ℕ, L.BoundedFormula α k → Prop) :
    ∀ {k : ℕ}, L.BoundedFormula α k → Prop
  /-- Base inclusion from the preceding level `P`. -/
  | base {k : ℕ} {φ : L.BoundedFormula α k} (hφ : P k φ) : IsSigmaSucc P φ
  /-- Closure under outer existential quantification `BoundedFormula.ex`. -/
  | ex {k : ℕ} {θ : L.BoundedFormula α (k + 1)} (hθ : IsSigmaSucc P θ) : IsSigmaSucc P θ.ex

/-- Universal closure step of the syntactic prenex hierarchy over a family `P` of bounded
formulas across all bound arities. -/
inductive IsPiSucc (P : ∀ k : ℕ, L.BoundedFormula α k → Prop) :
    ∀ {k : ℕ}, L.BoundedFormula α k → Prop
  /-- Base inclusion from the preceding level `P`. -/
  | base {k : ℕ} {φ : L.BoundedFormula α k} (hφ : P k φ) : IsPiSucc P φ
  /-- Closure under outer universal quantification `BoundedFormula.all`. -/
  | all {k : ℕ} {θ : L.BoundedFormula α (k + 1)} (hθ : IsPiSucc P θ) : IsPiSucc P θ.all

mutual
  /-- Syntactic $\Sigma_n$ prenex complexity predicate: `IsSigma 0` is `IsQF`, and `IsSigma (n + 1)`
  closes `IsPi n` under existential quantification. -/
  def IsSigma : ℕ → ∀ {k : ℕ}, L.BoundedFormula α k → Prop
    | 0, _, φ => φ.IsQF
    | n + 1, _, φ => IsSigmaSucc (fun _ ψ ↦ IsPi n ψ) φ

  /-- Syntactic $\Pi_n$ prenex complexity predicate: `IsPi 0` is `IsQF`, and `IsPi (n + 1)` closes
  `IsSigma n` under universal quantification. -/
  def IsPi : ℕ → ∀ {k : ℕ}, L.BoundedFormula α k → Prop
    | 0, _, φ => φ.IsQF
    | n + 1, _, φ => IsPiSucc (fun _ ψ ↦ IsSigma n ψ) φ
end
/-- A bounded formula satisfies `IsSigma 0` iff it is quantifier-free. -/
@[simp, grind =] lemma isSigma_zero_iff {k : ℕ} (φ : L.BoundedFormula α k) :
    IsSigma 0 φ ↔ φ.IsQF := Iff.rfl

/-- A bounded formula satisfies `IsPi 0` iff it is quantifier-free. -/
@[simp, grind =] lemma isPi_zero_iff {k : ℕ} (φ : L.BoundedFormula α k) :
    IsPi 0 φ ↔ φ.IsQF := Iff.rfl

/-- Definitional unfolding of `IsSigma (n + 1)`. -/
lemma isSigma_succ_def (n : ℕ) {k : ℕ} (φ : L.BoundedFormula α k) :
    IsSigma (n + 1) φ = IsSigmaSucc (fun _ ψ ↦ IsPi n ψ) φ := rfl

/-- Definitional unfolding of `IsPi (n + 1)`. -/
lemma isPi_succ_def (n : ℕ) {k : ℕ} (φ : L.BoundedFormula α k) :
    IsPi (n + 1) φ = IsPiSucc (fun _ ψ ↦ IsSigma n ψ) φ := rfl

/-- Every syntactic $\Sigma_n$ formula is a syntactic $\Pi_{n + 1}$ formula. -/
theorem IsSigma.isPi_succ {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma n φ) :
    IsPi (n + 1) φ := IsPiSucc.base h

/-- Every syntactic $\Pi_n$ formula is a syntactic $\Sigma_{n + 1}$ formula. -/
theorem IsPi.isSigma_succ {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsPi n φ) :
    IsSigma (n + 1) φ := IsSigmaSucc.base h

/-- Existential quantification preserves syntactic $\Sigma_{n + 1}$ formulas. -/
theorem IsSigma.ex {n k : ℕ} {θ : L.BoundedFormula α (k + 1)} (h : IsSigma (n + 1) θ) :
    IsSigma (n + 1) θ.ex := IsSigmaSucc.ex h

/-- Universal quantification preserves syntactic $\Pi_{n + 1}$ formulas. -/
theorem IsPi.all {n k : ℕ} {θ : L.BoundedFormula α (k + 1)} (h : IsPi (n + 1) θ) :
    IsPi (n + 1) θ.all := IsPiSucc.all h

private lemma isSigma_and_isPi_of_isQF {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsQF) :
    ∀ n : ℕ, IsSigma n φ ∧ IsPi n φ
  | 0 => ⟨h, h⟩
  | n + 1 => let ih := isSigma_and_isPi_of_isQF h n; ⟨ih.2.isSigma_succ, ih.1.isPi_succ⟩

/-- Every quantifier-free formula is syntactic $\Sigma_n$ for every $n \in \mathbb{N}$. -/
theorem IsQF.isSigma {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsQF) (n : ℕ) : IsSigma n φ :=
  (isSigma_and_isPi_of_isQF h n).1

/-- Every quantifier-free formula is syntactic $\Pi_n$ for every $n \in \mathbb{N}$. -/
theorem IsQF.isPi {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsQF) (n : ℕ) : IsPi n φ :=
  (isSigma_and_isPi_of_isQF h n).2

private lemma isSigma_and_isPi_succ : ∀ n : ℕ,
    (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsSigma n φ → IsSigma (n + 1) φ) ∧
      (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsPi n φ → IsPi (n + 1) φ)
  | 0 => ⟨fun hφ ↦ hφ.isSigma 1, fun hφ ↦ hφ.isPi 1⟩
  | n + 1 =>
    let ih := isSigma_and_isPi_succ n
    ⟨fun hφ ↦ IsSigmaSucc.recOn hφ (fun h ↦ (ih.2 h).isSigma_succ) fun _ ihEx ↦ ihEx.ex,
     fun hφ ↦ IsPiSucc.recOn hφ (fun h ↦ (ih.1 h).isPi_succ) fun _ ihAll ↦ ihAll.all⟩

/-- Monotonicity of `IsSigma` in the hierarchy level `m ≤ n`. -/
theorem IsSigma.mono {m n k : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma m φ) (hmn : m ≤ n) :
    IsSigma n φ := by
  induction hmn with | refl => exact h | @step r _ ih => exact (isSigma_and_isPi_succ r).1 ih

/-- Monotonicity of `IsPi` in the hierarchy level `m ≤ n`. -/
theorem IsPi.mono {m n k : ℕ} {φ : L.BoundedFormula α k} (h : IsPi m φ) (hmn : m ≤ n) :
    IsPi n φ := by
  induction hmn with | refl => exact h | @step r _ ih => exact (isSigma_and_isPi_succ r).2 ih

private lemma isPrenex_of_isSigma_and_isPi : ∀ n : ℕ,
    (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsSigma n φ → φ.IsPrenex) ∧
      (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsPi n φ → φ.IsPrenex)
  | 0 => ⟨fun hφ ↦ hφ.isPrenex, fun hφ ↦ hφ.isPrenex⟩
  | n + 1 =>
    let ih := isPrenex_of_isSigma_and_isPi n
    ⟨fun hφ ↦ IsSigmaSucc.recOn hφ (fun h ↦ ih.2 h) fun _ ihEx ↦ ihEx.ex,
     fun hφ ↦ IsPiSucc.recOn hφ (fun h ↦ ih.1 h) fun _ ihAll ↦ ihAll.all⟩

/-- Every syntactic $\Sigma_n$ formula is in prenex normal form. -/
theorem IsSigma.isPrenex {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma n φ) : φ.IsPrenex :=
  (isPrenex_of_isSigma_and_isPi n).1 h

/-- Every syntactic $\Pi_n$ formula is in prenex normal form. -/
theorem IsPi.isPrenex {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsPi n φ) : φ.IsPrenex :=
  (isPrenex_of_isSigma_and_isPi n).2 h

private lemma relabel_isSigma_and_isPi {m : ℕ} (g : α → β ⊕ Fin m) : ∀ n : ℕ,
    (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsSigma n φ → IsSigma n (φ.relabel g)) ∧
      (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsPi n φ → IsPi n (φ.relabel g))
  | 0 => ⟨fun hφ ↦ hφ.relabel g, fun hφ ↦ hφ.relabel g⟩
  | n + 1 =>
    let ih := relabel_isSigma_and_isPi g n
    ⟨fun hφ ↦ IsSigmaSucc.recOn hφ (fun h ↦ (ih.2 h).isSigma_succ)
        fun _ ihEx ↦ by rw [relabel_ex]; exact ihEx.ex,
     fun hφ ↦ IsPiSucc.recOn hφ (fun h ↦ (ih.1 h).isPi_succ)
        fun _ ihAll ↦ by rw [relabel_all]; exact ihAll.all⟩

/-- Relabeling free variables preserves `IsSigma n`. -/
theorem IsSigma.relabel {n k m : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma n φ)
    (g : α → β ⊕ Fin m) : IsSigma n (φ.relabel g) := (relabel_isSigma_and_isPi g n).1 h

/-- Relabeling free variables preserves `IsPi n`. -/
theorem IsPi.relabel {n k m : ℕ} {φ : L.BoundedFormula α k} (h : IsPi n φ)
    (g : α → β ⊕ Fin m) : IsPi n (φ.relabel g) := (relabel_isSigma_and_isPi g n).2 h

private lemma castLE_isSigma_and_isPi : ∀ n : ℕ,
    (∀ {l m : ℕ} {hle : l ≤ m} {φ : L.BoundedFormula α l},
      IsSigma n φ → IsSigma n (φ.castLE hle)) ∧
    (∀ {l m : ℕ} {hle : l ≤ m} {φ : L.BoundedFormula α l},
      IsPi n φ → IsPi n (φ.castLE hle))
  | 0 => ⟨fun hφ ↦ hφ.castLE, fun hφ ↦ hφ.castLE⟩
  | n + 1 =>
    let ih := castLE_isSigma_and_isPi n
    ⟨fun {l m hle φ} hφ ↦ by
        induction hφ generalizing m with
        | @base k φ hφ => exact (ih.2 hφ).isSigma_succ
        | @ex k θ _ ihEx => exact (ihEx (hle := Nat.add_le_add_right hle 1)).ex,
     fun {l m hle φ} hφ ↦ by
        induction hφ generalizing m with
        | @base k φ hφ => exact (ih.1 hφ).isPi_succ
        | @all k θ _ ihAll => exact (ihAll (hle := Nat.add_le_add_right hle 1)).all⟩

/-- Casting bound-variable arity upward preserves `IsSigma n`. -/
theorem IsSigma.castLE {n l m : ℕ} {hle : l ≤ m} {φ : L.BoundedFormula α l} (h : IsSigma n φ) :
    IsSigma n (φ.castLE hle) := (castLE_isSigma_and_isPi n).1 h

/-- Casting bound-variable arity upward preserves `IsPi n`. -/
theorem IsPi.castLE {n l m : ℕ} {hle : l ≤ m} {φ : L.BoundedFormula α l} (h : IsPi n φ) :
    IsPi n (φ.castLE hle) := (castLE_isSigma_and_isPi n).2 h

private lemma liftAt_isSigma_and_isPi : ∀ n : ℕ,
    (∀ {l k' m : ℕ} {φ : L.BoundedFormula α l}, IsSigma n φ → IsSigma n (φ.liftAt k' m)) ∧
      (∀ {l k' m : ℕ} {φ : L.BoundedFormula α l}, IsPi n φ → IsPi n (φ.liftAt k' m))
  | 0 => ⟨fun hφ ↦ hφ.liftAt, fun hφ ↦ hφ.liftAt⟩
  | n + 1 =>
    let ih := liftAt_isSigma_and_isPi n
    ⟨fun hφ ↦ IsSigmaSucc.recOn hφ (fun h ↦ (ih.2 h).isSigma_succ) fun _ ihEx ↦ ihEx.castLE.ex,
     fun hφ ↦ IsPiSucc.recOn hφ (fun h ↦ (ih.1 h).isPi_succ) fun _ ihAll ↦ ihAll.castLE.all⟩

/-- Lifting bound variables via `BoundedFormula.liftAt` preserves `IsSigma n`. -/
theorem IsSigma.liftAt {n l k' m : ℕ} {φ : L.BoundedFormula α l} (h : IsSigma n φ) :
    IsSigma n (φ.liftAt k' m) := (liftAt_isSigma_and_isPi n).1 h

/-- Lifting bound variables via `BoundedFormula.liftAt` preserves `IsPi n`. -/
theorem IsPi.liftAt {n l k' m : ℕ} {φ : L.BoundedFormula α l} (h : IsPi n φ) :
    IsPi n (φ.liftAt k' m) := (liftAt_isSigma_and_isPi n).2 h

/-- No universally quantified formula `φ.all` is `IsSigma 0`. -/
theorem not_isSigma_zero_all {k : ℕ} (φ : L.BoundedFormula α (k + 1)) : ¬ IsSigma 0 φ.all :=
  φ.not_all_isQF

/-- No universally quantified formula `φ.all` is `IsPi 0`. -/
theorem not_isPi_zero_all {k : ℕ} (φ : L.BoundedFormula α (k + 1)) : ¬ IsPi 0 φ.all :=
  φ.not_all_isQF

/-- Recursive prenex negation pushing: swaps outer existential quantifiers to universal quantifiers,
outer universal quantifiers to existential quantifiers, and negates non-quantified matrices. -/
def pushNeg : ∀ {k : ℕ}, L.BoundedFormula α k → L.BoundedFormula α k
  | _, BoundedFormula.ex φ => (pushNeg φ).all
  | _, all φ => (pushNeg φ).ex
  | _, φ => ∼φ

/-- Pushing negation through `φ.ex` produces `(pushNeg φ).all`. -/
@[simp, grind =] lemma pushNeg_ex {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    pushNeg φ.ex = (pushNeg φ).all := rfl

/-- Pushing negation through `φ.all` produces `(pushNeg φ).ex`. -/
@[simp, grind =] lemma pushNeg_all {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    pushNeg φ.all = (pushNeg φ).ex := rfl

/-- On quantifier-free formulas, `pushNeg` reduces to syntactic negation `∼φ`. -/
theorem IsQF.pushNeg {k : ℕ} : ∀ {φ : L.BoundedFormula α k}, φ.IsQF → BoundedFormula.pushNeg φ = ∼φ
  | _, IsQF.falsum | _, IsQF.of_isAtomic (IsAtomic.equal _ _)
  | _, IsQF.of_isAtomic (IsAtomic.rel _ _) | _, IsQF.imp IsQF.falsum _
  | _, IsQF.imp (IsQF.of_isAtomic (IsAtomic.equal _ _)) _
  | _, IsQF.imp (IsQF.of_isAtomic (IsAtomic.rel _ _)) _ | _, IsQF.imp (IsQF.imp _ _) _ => rfl

/-- Realizing `pushNeg φ` in any $L$-structure $M$ is equivalent to realizing `∼φ`. -/
@[simp, grind =]
theorem realize_pushNeg {M : Type w} [L.Structure M] {k : ℕ} (φ : L.BoundedFormula α k)
    (v : α → M) (xs : Fin k → M) : (pushNeg φ).Realize v xs ↔ (∼φ).Realize v xs := by
  fun_induction pushNeg φ with
  | case1 k φ ih =>
    rw [realize_all]; simp only [ih, realize_not, realize_imp, realize_all]
    exact ⟨fun h h' ↦ False.elim (h' h), fun h a ha ↦ h fun hall ↦ hall a ha⟩
  | case2 k φ ih =>
    simp only [realize_ex, realize_not, realize_all, not_forall]
    exact exists_congr fun a ↦ ih (Fin.snoc xs a)
  | case3 => rfl

private lemma isPi_and_isSigma_pushNeg : ∀ n : ℕ,
    (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsSigma n φ → IsPi n (pushNeg φ)) ∧
      (∀ {k : ℕ} {φ : L.BoundedFormula α k}, IsPi n φ → IsSigma n (pushNeg φ))
  | 0 => ⟨fun hφ ↦ hφ.pushNeg ▸ hφ.not, fun hφ ↦ hφ.pushNeg ▸ hφ.not⟩
  | n + 1 =>
    let ih := isPi_and_isSigma_pushNeg n
    ⟨fun hφ ↦ IsSigmaSucc.recOn hφ (fun h ↦ (ih.2 h).isPi_succ)
        fun _ ihEx ↦ by rw [pushNeg_ex]; exact ihEx.all,
     fun hφ ↦ IsPiSucc.recOn hφ (fun h ↦ (ih.1 h).isSigma_succ)
        fun _ ihAll ↦ by rw [pushNeg_all]; exact ihAll.ex⟩

/-- Pushing negation through a syntactic $\Sigma_n$ formula produces a syntactic $\Pi_n$ formula. -/
theorem IsSigma.isPi_pushNeg {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma n φ) :
    IsPi n (pushNeg φ) := (isPi_and_isSigma_pushNeg n).1 h

/-- Pushing negation through a syntactic $\Pi_n$ formula produces a syntactic $\Sigma_n$ formula. -/
theorem IsPi.isSigma_pushNeg {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsPi n φ) :
    IsSigma n (pushNeg φ) := (isPi_and_isSigma_pushNeg n).2 h

/-- Syntactic negation duality for `IsSigma n`: `∼φ` is logically equivalent to an `IsPi n`
formula. -/
theorem IsSigma.exists_isPi_not {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsSigma n φ) :
    ∃ ψ : L.BoundedFormula α k, IsPi n ψ ∧ ∀ {M : Type w} [L.Structure M] (v : α → M)
      (xs : Fin k → M), (∼φ).Realize v xs ↔ ψ.Realize v xs :=
  ⟨pushNeg φ, h.isPi_pushNeg, fun v xs ↦ (realize_pushNeg φ v xs).symm⟩

/-- Syntactic negation duality for `IsPi n`: `∼φ` is logically equivalent to an `IsSigma n`
formula. -/
theorem IsPi.exists_isSigma_not {n k : ℕ} {φ : L.BoundedFormula α k} (h : IsPi n φ) :
    ∃ ψ : L.BoundedFormula α k, IsSigma n ψ ∧ ∀ {M : Type w} [L.Structure M] (v : α → M)
      (xs : Fin k → M), (∼φ).Realize v xs ↔ ψ.Realize v xs :=
  ⟨pushNeg φ, h.isSigma_pushNeg, fun v xs ↦ (realize_pushNeg φ v xs).symm⟩

end SyntacticPrenexHierarchy
section SemanticPrenexFragmentsDefs
variable {L : Language.{u, v}} {α : Type u'} {k : ℕ}
/-- Semantic equivalence of bounded $L$-formulas `φ` and `ψ` across all valuations into $M$. -/
def EquivalentIn (M : Type w) [L.Structure M] (φ ψ : L.BoundedFormula α k) : Prop :=
  ∀ (v : α → M) (xs : Fin k → M), φ.Realize v xs ↔ ψ.Realize v xs

/-- The semantic $\Sigma_n$ fragment of bounded $L$-formulas in $M$: formulas equivalent in $M$ to
some syntactic `IsSigma n` formula. -/
def sigmaFragment (M : Type w) [L.Structure M] (α : Type u') (k n : ℕ) :
    Set (L.BoundedFormula α k) :=
  {θ | ∃ ψ : L.BoundedFormula α k, IsSigma n ψ ∧
    ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs}

/-- The semantic $\Pi_n$ fragment of bounded $L$-formulas in $M$: formulas equivalent in $M$ to
some syntactic `IsPi n` formula. -/
def piFragment (M : Type w) [L.Structure M] (α : Type u') (k n : ℕ) :
    Set (L.BoundedFormula α k) :=
  {θ | ∃ ψ : L.BoundedFormula α k, IsPi n ψ ∧
    ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs}

/-- Definitional unfolding of `sigmaFragment M α k n`. -/
lemma sigmaFragment_def (M : Type w) [L.Structure M] (α : Type u') (k n : ℕ) :
    sigmaFragment (L := L) M α k n = {θ | ∃ ψ : L.BoundedFormula α k, IsSigma n ψ ∧
      ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs} := rfl

/-- Definitional unfolding of `piFragment M α k n`. -/
lemma piFragment_def (M : Type w) [L.Structure M] (α : Type u') (k n : ℕ) :
    piFragment (L := L) M α k n = {θ | ∃ ψ : L.BoundedFormula α k, IsPi n ψ ∧
      ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs} := rfl

/-- Cross-inclusion of `sigmaFragment` into `piFragment` at the next hierarchy level `n + 1`. -/
theorem sigmaFragment_subset_piFragment_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k n : ℕ) :
    sigmaFragment (L := L) M α k n ⊆ piFragment (L := L) M α k (n + 1) :=
  fun _ ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.isPi_succ, heq⟩

/-- Cross-inclusion of `piFragment` into `sigmaFragment` at the next hierarchy level `n + 1`. -/
theorem piFragment_subset_sigmaFragment_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k n : ℕ) :
    piFragment (L := L) M α k n ⊆ sigmaFragment (L := L) M α k (n + 1) :=
  fun _ ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.isSigma_succ, heq⟩

/-- Monotonicity of `sigmaFragment` in the hierarchy level `m ≤ n`. -/
theorem sigmaFragment_mono (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    sigmaFragment (L := L) M α k m ⊆ sigmaFragment (L := L) M α k n :=
  fun _ ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.mono hmn, heq⟩

/-- Monotonicity of `piFragment` in the hierarchy level `m ≤ n`. -/
theorem piFragment_mono (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    piFragment (L := L) M α k m ⊆ piFragment (L := L) M α k n :=
  fun _ ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, hψ.mono hmn, heq⟩
end SemanticPrenexFragmentsDefs
section SemanticPrenexFragments
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u'} {k n : ℕ}
/-- Semantic equivalence `EquivalentIn M φ ψ` holds iff `φ` and `ψ` have identical realizations in
`M`. -/
@[simp, grind =] lemma equivalentIn_iff (φ ψ : L.BoundedFormula α k) :
    EquivalentIn M φ ψ ↔ ∀ (v : α → M) (xs : Fin k → M), φ.Realize v xs ↔ ψ.Realize v xs := Iff.rfl

/-- Semantic equivalence in $M$ is reflexive. -/
lemma EquivalentIn.refl (φ : L.BoundedFormula α k) : EquivalentIn M φ φ := fun _ _ ↦ Iff.rfl

/-- Semantic equivalence in $M$ is symmetric. -/
lemma EquivalentIn.symm {φ ψ : L.BoundedFormula α k} (h : EquivalentIn M φ ψ) :
    EquivalentIn M ψ φ := fun v xs ↦ (h v xs).symm

/-- Semantic equivalence in $M$ is transitive. -/
lemma EquivalentIn.trans {φ ψ χ : L.BoundedFormula α k} (h₁ : EquivalentIn M φ ψ)
    (h₂ : EquivalentIn M ψ χ) : EquivalentIn M φ χ := fun v xs ↦ (h₁ v xs).trans (h₂ v xs)

/-- A formula belongs to `sigmaFragment M α k n` iff it is equivalent in `M` to an `IsSigma n`
formula. -/
@[simp, grind =] theorem mem_sigmaFragment_iff {θ : L.BoundedFormula α k} :
    θ ∈ sigmaFragment M α k n ↔ ∃ ψ : L.BoundedFormula α k, IsSigma n ψ ∧
      ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs := Iff.rfl

/-- A formula belongs to `piFragment M α k n` iff it is equivalent in `M` to an `IsPi n`
formula. -/
@[simp, grind =] theorem mem_piFragment_iff {θ : L.BoundedFormula α k} :
    θ ∈ piFragment M α k n ↔ ∃ ψ : L.BoundedFormula α k, IsPi n ψ ∧
      ∀ (v : α → M) (xs : Fin k → M), θ.Realize v xs ↔ ψ.Realize v xs := Iff.rfl

/-- Every syntactic `IsSigma n` formula belongs to `sigmaFragment M α k n`. -/
lemma IsSigma.mem_sigmaFragment {φ : L.BoundedFormula α k} (h : IsSigma n φ) :
    φ ∈ sigmaFragment M α k n := ⟨φ, h, fun _ _ ↦ Iff.rfl⟩

/-- Every syntactic `IsPi n` formula belongs to `piFragment M α k n`. -/
lemma IsPi.mem_piFragment {φ : L.BoundedFormula α k} (h : IsPi n φ) :
    φ ∈ piFragment M α k n := ⟨φ, h, fun _ _ ↦ Iff.rfl⟩

/-- Every quantifier-free bounded $L$-formula belongs to `sigmaFragment M α k n` for every
$n \in \mathbb{N}$. -/
theorem IsQF.mem_sigmaFragment {φ : L.BoundedFormula α k} (h : φ.IsQF) (n : ℕ) :
    φ ∈ sigmaFragment M α k n := (h.isSigma n).mem_sigmaFragment

/-- Every quantifier-free bounded $L$-formula belongs to `piFragment M α k n` for every
$n \in \mathbb{N}$. -/
theorem IsQF.mem_piFragment {φ : L.BoundedFormula α k} (h : φ.IsQF) (n : ℕ) :
    φ ∈ piFragment M α k n := (h.isPi n).mem_piFragment

/-- Membership in `sigmaFragment M α k n` is closed under semantic equivalence in $M$. -/
lemma mem_sigmaFragment_of_equivalentIn {θ φ : L.BoundedFormula α k}
    (hθ : θ ∈ sigmaFragment M α k n)
    (heq : ∀ (v : α → M) (xs : Fin k → M), φ.Realize v xs ↔ θ.Realize v xs) :
    φ ∈ sigmaFragment M α k n :=
  let ⟨ψ, hψ, hθψ⟩ := hθ; ⟨ψ, hψ, fun v xs ↦ (heq v xs).trans (hθψ v xs)⟩

/-- Membership in `piFragment M α k n` is closed under semantic equivalence in $M$. -/
lemma mem_piFragment_of_equivalentIn {θ φ : L.BoundedFormula α k}
    (hθ : θ ∈ piFragment M α k n)
    (heq : ∀ (v : α → M) (xs : Fin k → M), φ.Realize v xs ↔ θ.Realize v xs) :
    φ ∈ piFragment M α k n :=
  let ⟨ψ, hψ, hθψ⟩ := hθ; ⟨ψ, hψ, fun v xs ↦ (heq v xs).trans (hθψ v xs)⟩

/-- Negation sends `sigmaFragment M α k n` into `piFragment M α k n`. -/
theorem not_mem_piFragment_of_mem_sigmaFragment {φ : L.BoundedFormula α k}
    (h : φ ∈ sigmaFragment M α k n) : ∼φ ∈ piFragment M α k n :=
  let ⟨ψ, hψ, heq⟩ := h
  ⟨pushNeg ψ, hψ.isPi_pushNeg, fun v xs ↦ by rw [realize_pushNeg, realize_not, realize_not, heq]⟩

/-- Negation sends `piFragment M α k n` into `sigmaFragment M α k n`. -/
theorem not_mem_sigmaFragment_of_mem_piFragment {φ : L.BoundedFormula α k}
    (h : φ ∈ piFragment M α k n) : ∼φ ∈ sigmaFragment M α k n :=
  let ⟨ψ, hψ, heq⟩ := h
  ⟨pushNeg ψ, hψ.isSigma_pushNeg, fun v xs ↦ by rw [realize_pushNeg, realize_not, realize_not, heq]⟩

/-- Existential quantification preserves membership in `sigmaFragment M α _ (n + 1)`. -/
theorem ex_mem_sigmaFragment_succ {φ : L.BoundedFormula α (k + 1)}
    (h : φ ∈ sigmaFragment M α (k + 1) (n + 1)) : φ.ex ∈ sigmaFragment M α k (n + 1) := by
  obtain ⟨ψ, hψ, heq⟩ := h; refine ⟨ψ.ex, hψ.ex, fun v xs ↦ ?_⟩
  rw [realize_ex, realize_ex]; exact exists_congr fun a ↦ heq v (Fin.snoc xs a)

/-- Universal quantification preserves membership in `piFragment M α _ (n + 1)`. -/
theorem all_mem_piFragment_succ {φ : L.BoundedFormula α (k + 1)}
    (h : φ ∈ piFragment M α (k + 1) (n + 1)) : φ.all ∈ piFragment M α k (n + 1) := by
  obtain ⟨ψ, hψ, heq⟩ := h; refine ⟨ψ.all, hψ.all, fun v xs ↦ ?_⟩
  rw [realize_all, realize_all]; exact forall_congr' fun a ↦ heq v (Fin.snoc xs a)

private lemma mem_sigmaFragment_of_isEmpty [IsEmpty M] (θ : L.BoundedFormula α k) (n : ℕ) :
    θ ∈ sigmaFragment M α k n := by
  by_cases hu : Nonempty (α ⊕ Fin k)
  · obtain ⟨u⟩ := hu; exact ⟨⊥, isQF_bot.isSigma n, fun v xs ↦ isEmptyElim (Sum.elim v xs u)⟩
  · have hemp : IsEmpty (α ⊕ Fin k) := not_nonempty_iff.mp hu
    let v₀ : α → M := fun a ↦ (hemp.false (Sum.inl a)).elim
    let xs₀ : Fin k → M := fun i ↦ (hemp.false (Sum.inr i)).elim
    have hv (v : α → M) : v = v₀ := funext fun a ↦ (hemp.false (Sum.inl a)).elim
    have hxs (xs : Fin k → M) : xs = xs₀ := funext fun i ↦ (hemp.false (Sum.inr i)).elim
    by_cases h0 : θ.Realize v₀ xs₀
    · exact ⟨⊤, IsQF.top.isSigma n, fun v xs ↦ by rw [hv v, hxs xs]; simp [h0]⟩
    · exact ⟨⊥, isQF_bot.isSigma n, fun v xs ↦ by rw [hv v, hxs xs]; simp [h0]⟩

private lemma ex_inf_sup_mem_sigmaFragment_succ [Nonempty M] {k n : ℕ}
    {θ : L.BoundedFormula α (k + 1)} {χ : L.BoundedFormula α k}
    (hinf : θ ⊓ χ.liftAt 1 k ∈ sigmaFragment M α (k + 1) (n + 1))
    (hsup : θ ⊔ χ.liftAt 1 k ∈ sigmaFragment M α (k + 1) (n + 1)) :
    θ.ex ⊓ χ ∈ sigmaFragment M α k (n + 1) ∧ θ.ex ⊔ χ ∈ sigmaFragment M α k (n + 1) := by
  refine ⟨mem_sigmaFragment_of_equivalentIn (ex_mem_sigmaFragment_succ hinf) fun v xs ↦ ?_,
    mem_sigmaFragment_of_equivalentIn (ex_mem_sigmaFragment_succ hsup) fun v xs ↦ ?_⟩
  · simp only [realize_inf, realize_ex, realize_liftAt_one_self, Fin.snoc_comp_castSucc,
      exists_and_right]
  · obtain ⟨a₀⟩ := ‹Nonempty M›
    simp only [realize_sup, realize_ex, realize_liftAt_one_self, Fin.snoc_comp_castSucc]
    exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨a, Or.inl ha⟩) (fun hχ ↦ ⟨a₀, Or.inr hχ⟩),
      fun ⟨a, h⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨a, ha⟩) Or.inr⟩

private lemma isFragment_piFragment_of_sigmaFragment {k n : ℕ}
    (hSigma : IsFragment (sigmaFragment (L := L) M α k n)) :
    IsFragment (piFragment (L := L) M α k n) := by
  refine ⟨(isQF_bot.isPi n).mem_piFragment, (IsQF.top.isPi n).mem_piFragment,
    fun φ ψ hφ hψ ↦ ?_, fun φ ψ hφ hψ ↦ ?_⟩
  · refine mem_piFragment_of_equivalentIn (not_mem_piFragment_of_mem_sigmaFragment
      (hSigma.sup_mem (not_mem_sigmaFragment_of_mem_piFragment hφ)
        (not_mem_sigmaFragment_of_mem_piFragment hψ))) fun v xs ↦ ?_
    simp only [realize_inf, realize_not, realize_sup]; tauto
  · refine mem_piFragment_of_equivalentIn (not_mem_piFragment_of_mem_sigmaFragment
      (hSigma.inf_mem (not_mem_sigmaFragment_of_mem_piFragment hφ)
        (not_mem_sigmaFragment_of_mem_piFragment hψ))) fun v xs ↦ ?_
    simp only [realize_sup, realize_not, realize_inf]; tauto

private lemma isFragment_sigmaFragment_and_piFragment (n : ℕ) :
    (∀ k : ℕ, IsFragment (sigmaFragment (L := L) M α k n)) ∧
      (∀ k : ℕ, IsFragment (piFragment (L := L) M α k n)) := by
  suffices hSigma : ∀ k : ℕ, IsFragment (sigmaFragment (L := L) M α k n) from
    ⟨hSigma, fun k ↦ isFragment_piFragment_of_sigmaFragment (hSigma k)⟩
  induction n with
  | zero =>
    refine fun k ↦ ⟨(isQF_bot.isSigma 0).mem_sigmaFragment, (IsQF.top.isSigma 0).mem_sigmaFragment,
      fun φ ψ ⟨φ', hφ', heqφ⟩ ⟨ψ', hψ', heqψ⟩ ↦ ⟨φ' ⊓ ψ', hφ'.inf hψ', fun v xs ↦ ?_⟩,
      fun φ ψ ⟨φ', hφ', heqφ⟩ ⟨ψ', hψ', heqψ⟩ ↦ ⟨φ' ⊔ ψ', hφ'.sup hψ', fun v xs ↦ ?_⟩⟩
    · simp only [realize_inf, heqφ v xs, heqψ v xs]
    · simp only [realize_sup, heqφ v xs, heqψ v xs]
  | succ n ih =>
    by_cases hM : Nonempty M
    · have ihPi (k : ℕ) : IsFragment (piFragment (L := L) M α k n) :=
        isFragment_piFragment_of_sigmaFragment (ih k)
      have hBaseRight {k : ℕ} {ψ φ : L.BoundedFormula α k} (hψ : IsSigma (n + 1) ψ) :
          IsPi n φ →
          ψ ⊓ φ ∈ sigmaFragment M α k (n + 1) ∧ ψ ⊔ φ ∈ sigmaFragment M α k (n + 1) := by
        induction hψ with
        | @base k ψ hψ =>
          intro hφ
          obtain ⟨η₁, hη₁, heq₁⟩ := (ihPi k).inf_mem hψ.mem_piFragment hφ.mem_piFragment
          obtain ⟨η₂, hη₂, heq₂⟩ := (ihPi k).sup_mem hψ.mem_piFragment hφ.mem_piFragment
          exact ⟨⟨η₁, hη₁.isSigma_succ, heq₁⟩, ⟨η₂, hη₂.isSigma_succ, heq₂⟩⟩
        | @ex k θ _ ihEx =>
          intro hφ; have hstep := ihEx (φ := φ.liftAt 1 k) (hφ.liftAt (k' := 1) (m := k))
          exact ex_inf_sup_mem_sigmaFragment_succ hstep.1 hstep.2
      have hBoth {k : ℕ} {φ ψ : L.BoundedFormula α k} (hφ : IsSigma (n + 1) φ) :
          IsSigma (n + 1) ψ →
          φ ⊓ ψ ∈ sigmaFragment M α k (n + 1) ∧ φ ⊔ ψ ∈ sigmaFragment M α k (n + 1) := by
        induction hφ with
        | @base k φ hφ =>
          intro hψ; have hcomm := hBaseRight hψ hφ
          exact ⟨mem_sigmaFragment_of_equivalentIn hcomm.1 fun v xs ↦ by
              simp only [realize_inf, and_comm],
            mem_sigmaFragment_of_equivalentIn hcomm.2 fun v xs ↦ by
              simp only [realize_sup, or_comm]⟩
        | @ex k θ _ ihEx =>
          intro hψ; have hstep := ihEx (ψ := ψ.liftAt 1 k) (hψ.liftAt (k' := 1) (m := k))
          exact ex_inf_sup_mem_sigmaFragment_succ hstep.1 hstep.2
      exact fun k ↦ ⟨(isQF_bot.isSigma (n + 1)).mem_sigmaFragment,
        (IsQF.top.isSigma (n + 1)).mem_sigmaFragment,
        fun φ ψ ⟨φ', hφ', heqφ⟩ ⟨ψ', hψ', heqψ⟩ ↦ mem_sigmaFragment_of_equivalentIn
          (hBoth hφ' hψ').1 fun v xs ↦ by simp only [realize_inf, heqφ v xs, heqψ v xs],
        fun φ ψ ⟨φ', hφ', heqφ⟩ ⟨ψ', hψ', heqψ⟩ ↦ mem_sigmaFragment_of_equivalentIn
          (hBoth hφ' hψ').2 fun v xs ↦ by simp only [realize_sup, heqφ v xs, heqψ v xs]⟩
    · have : IsEmpty M := not_nonempty_iff.mp hM
      exact fun k ↦ ⟨mem_sigmaFragment_of_isEmpty ⊥ (n + 1),
        mem_sigmaFragment_of_isEmpty ⊤ (n + 1),
        fun φ ψ _ _ ↦ mem_sigmaFragment_of_isEmpty (φ ⊓ ψ) (n + 1),
        fun φ ψ _ _ ↦ mem_sigmaFragment_of_isEmpty (φ ⊔ ψ) (n + 1)⟩
end SemanticPrenexFragments

/-- For every $L$-structure $M$, `sigmaFragment M α k n` is a positive Boolean fragment. -/
theorem isFragment_sigmaFragment (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k n : ℕ) : IsFragment (sigmaFragment (L := L) M α k n) :=
  (isFragment_sigmaFragment_and_piFragment (L := L) (M := M) (α := α) n).1 k

/-- For every $L$-structure $M$, `piFragment M α k n` is a positive Boolean fragment. -/
theorem isFragment_piFragment (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u') (k n : ℕ) : IsFragment (piFragment (L := L) M α k n) :=
  (isFragment_sigmaFragment_and_piFragment (L := L) (M := M) (α := α) n).2 k

/-- If `φ ∈ sigmaFragment M α k n` and `ψ ∈ piFragment M α k n`, then `φ.imp ψ` belongs to
`piFragment M α k n`. -/
theorem imp_mem_piFragment {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u'}
    {k n : ℕ} {φ ψ : L.BoundedFormula α k}
    (hφ : φ ∈ sigmaFragment M α k n) (hψ : ψ ∈ piFragment M α k n) :
    φ.imp ψ ∈ piFragment M α k n := by
  refine mem_piFragment_of_equivalentIn
    ((isFragment_piFragment L M α k n).sup_mem (not_mem_piFragment_of_mem_sigmaFragment hφ) hψ)
    fun v xs ↦ ?_
  simp only [realize_imp, realize_sup, realize_not, imp_iff_not_or]

/-- If `φ ∈ piFragment M α k n` and `ψ ∈ sigmaFragment M α k n`, then `φ ⟹ ψ` belongs to
`sigmaFragment M α k n`. -/
theorem imp_mem_sigmaFragment {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u'}
    {k n : ℕ} {φ ψ : L.BoundedFormula α k}
    (hφ : φ ∈ piFragment M α k n) (hψ : ψ ∈ sigmaFragment M α k n) :
    (φ ⟹ ψ) ∈ sigmaFragment M α k n := by
  refine mem_sigmaFragment_of_equivalentIn
    ((isFragment_sigmaFragment L M α k n).sup_mem (not_mem_sigmaFragment_of_mem_piFragment hφ) hψ)
    fun v xs ↦ ?_
  simp only [realize_imp, realize_sup, realize_not, imp_iff_not_or]

section NontrivialWitnesses

@[instance_reducible]
private def boolEmptyStructure : Language.empty.Structure Bool := ⟨Empty.elim, Empty.elim⟩

/-- Positive non-vacuity witness for `BoundedFormula.IsLiteral` on a nontrivial carrier. -/
theorem exists_nontrivial_isLiteral :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), φ.IsLiteral :=
  ⟨Bool, inferInstance, (Term.var (Sum.inl true)).bdEqual (Term.var (Sum.inl true)),
    (IsAtomic.equal _ _).isLiteral⟩

/-- Negative non-tautology witness for `BoundedFormula.IsLiteral` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isLiteral :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), ¬ φ.IsLiteral :=
  ⟨Bool, inferInstance, ⊥, not_isLiteral_bot⟩

/-- Positive non-vacuity witness for `BoundedFormula.IsFragment` on a nontrivial carrier. -/
theorem exists_nontrivial_isFragment :
    ∃ (α : Type) (_ : Nontrivial α) (Δ : Set (Language.empty.BoundedFormula α 0)), IsFragment Δ :=
  ⟨Bool, inferInstance, Set.univ, isFragment_univ⟩

/-- Negative non-tautology witness for `BoundedFormula.IsFragment` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isFragment :
    ∃ (α : Type) (_ : Nontrivial α) (Δ : Set (Language.empty.BoundedFormula α 0)), ¬ IsFragment Δ :=
  ⟨Bool, inferInstance, ∅, not_isFragment_empty⟩

/-- Positive non-vacuity witness for `BoundedFormula.IsSigma` on a nontrivial carrier. -/
theorem exists_nontrivial_isSigma :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), IsSigma 0 φ :=
  ⟨Bool, inferInstance, ⊤, IsQF.top⟩

/-- Negative non-tautology witness for `BoundedFormula.IsSigma` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isSigma :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), ¬ IsSigma 0 φ :=
  ⟨Bool, inferInstance, BoundedFormula.all ⊤, not_isSigma_zero_all ⊤⟩

/-- Positive non-vacuity witness for `BoundedFormula.IsPi` on a nontrivial carrier. -/
theorem exists_nontrivial_isPi :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), IsPi 0 φ :=
  ⟨Bool, inferInstance, ⊤, IsQF.top⟩

/-- Negative non-tautology witness for `BoundedFormula.IsPi` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isPi :
    ∃ (α : Type) (_ : Nontrivial α) (φ : Language.empty.BoundedFormula α 0), ¬ IsPi 0 φ :=
  ⟨Bool, inferInstance, BoundedFormula.all ⊤, not_isPi_zero_all ⊤⟩

/-- Positive non-vacuity witness for `BoundedFormula.sigmaFragment` on a nontrivial structure. -/
theorem exists_nontrivial_mem_sigmaFragment :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ : L.BoundedFormula (Fin 1) 0), φ ∈ sigmaFragment M (Fin 1) 0 0 := by
  let _ : Language.empty.Structure Bool := boolEmptyStructure
  exact ⟨Language.empty, Bool, inferInstance, inferInstance, ⊤,
    (IsQF.top.isSigma 0).mem_sigmaFragment⟩

/-- Positive non-vacuity witness for `BoundedFormula.piFragment` on a nontrivial structure. -/
theorem exists_nontrivial_mem_piFragment :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ : L.BoundedFormula (Fin 1) 0), φ ∈ piFragment M (Fin 1) 0 0 := by
  let _ : Language.empty.Structure Bool := boolEmptyStructure
  exact ⟨Language.empty, Bool, inferInstance, inferInstance, ⊤,
    (IsQF.top.isPi 0).mem_piFragment⟩

private def binaryRelLang : Language.{0, 0} := ⟨fun _ ↦ Empty, fun | 2 => Unit | _ => Empty⟩

@[instance_reducible]
private def boolDirectedEdgeStructure : binaryRelLang.Structure Bool where
  funMap := Empty.elim
  RelMap {n} R xs := match n, R with | 2, () => xs 0 = true ∧ xs 1 = false

private def edgeExFormula : binaryRelLang.BoundedFormula (Fin 1) 0 :=
  (BoundedFormula.rel (L := binaryRelLang) (α := Fin 1) (n := 1) (l := 2) ()
    (Fin.cases (Term.var (Sum.inl 0)) (fun _ ↦ Term.var (Sum.inr 0)))).ex

private lemma not_equivalentIn_qf_boolDirectedEdge (ψ : binaryRelLang.BoundedFormula (Fin 1) 0)
    (hψ : ψ.IsQF) :
    ¬ ∀ (v : Fin 1 → Bool) (xs : Fin 0 → Bool),
      @BoundedFormula.Realize binaryRelLang Bool boolDirectedEdgeStructure _ _ edgeExFormula v xs ↔
        @BoundedFormula.Realize binaryRelLang Bool boolDirectedEdgeStructure _ _ ψ v xs := by
  let _ : binaryRelLang.Structure Bool := boolDirectedEdgeStructure
  intro heq
  have hterm (t : binaryRelLang.Term (Fin 1 ⊕ Fin 0)) (b : Bool) (xs : Fin 0 → Bool) :
      t.realize (Sum.elim (fun _ ↦ b) xs) = b := by
    cases t with
    | var u => exact Sum.rec (fun _ ↦ rfl) (fun i ↦ i.elim0) u
    | func f _ => exact f.elim
  have hconst {k : ℕ} {θ : binaryRelLang.BoundedFormula (Fin 1) k} (hθ : θ.IsQF) (hk : k = 0)
      (xs₁ xs₂ : Fin k → Bool) :
      θ.Realize (fun _ ↦ true) xs₁ ↔ θ.Realize (fun _ ↦ false) xs₂ := by
    induction hθ with
    | falsum => rfl
    | of_isAtomic hatom =>
      subst hk; rcases hatom with ⟨_, _⟩ | ⟨R, ts⟩
      · simp [hterm]
      · rename_i l; match l, R with
        | 2, () =>
          exact ⟨fun ⟨_, h1⟩ ↦ Bool.noConfusion ((hterm (ts 1) true xs₁).symm.trans h1),
            fun ⟨h0, _⟩ ↦ Bool.noConfusion ((hterm (ts 0) false xs₂).symm.trans h0)⟩
    | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  have htrue : edgeExFormula.Realize (fun _ ↦ true) default := realize_ex.mpr ⟨false, rfl, rfl⟩
  have hfalse : ¬ edgeExFormula.Realize (fun _ ↦ false) default := by
    rw [edgeExFormula, realize_ex]; rintro ⟨_, h0, _⟩; exact Bool.false_ne_true h0
  exact hfalse ((heq (fun _ ↦ false) default).mpr
    ((hconst hψ rfl default default).mp ((heq (fun _ ↦ true) default).mp htrue)))

/-- Negative non-tautology witness for `BoundedFormula.sigmaFragment` on a nontrivial structure. -/
theorem exists_nontrivial_not_mem_sigmaFragment :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ : L.BoundedFormula (Fin 1) 0), φ ∉ sigmaFragment M (Fin 1) 0 0 := by
  let _ : binaryRelLang.Structure Bool := boolDirectedEdgeStructure
  exact ⟨binaryRelLang, Bool, inferInstance, inferInstance, edgeExFormula,
    fun ⟨ψ, hψ, heq⟩ ↦ not_equivalentIn_qf_boolDirectedEdge ψ hψ heq⟩

/-- Negative non-tautology witness for `BoundedFormula.piFragment` on a nontrivial structure. -/
theorem exists_nontrivial_not_mem_piFragment :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ : L.BoundedFormula (Fin 1) 0), φ ∉ piFragment M (Fin 1) 0 0 := by
  let _ : binaryRelLang.Structure Bool := boolDirectedEdgeStructure
  exact ⟨binaryRelLang, Bool, inferInstance, inferInstance, edgeExFormula,
    fun ⟨ψ, hψ, heq⟩ ↦ not_equivalentIn_qf_boolDirectedEdge ψ hψ heq⟩

end NontrivialWitnesses

end FirstOrder.Language.BoundedFormula
