module

public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality

import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import TauCeti.ModelTheory.Complexity

/-!
# Quantifier Elimination, Quantifier-Free Definability, and Clause Criteria

This module develops general first-order quantifier elimination at both the theory level and the
structure level, universe-polymorphic and finite-variable lifting, quantifier-free parameter
definability, and the primitive existential, literal-clause, and positive atomic-clause criteria
for quantifier elimination.

## Main declarations

- `FirstOrder.Language.Theory.Iff.of_models`,
  `FirstOrder.Language.BoundedFormula.realize_listSup_append`,
  `FirstOrder.Language.BoundedFormula.realize_listInf_append`,
  `FirstOrder.Language.BoundedFormula.realize_listSup_map_listInf`,
  `FirstOrder.Language.BoundedFormula.ex_listSup`,
  `FirstOrder.Language.BoundedFormula.listSup_congr`,
  `FirstOrder.Language.BoundedFormula.listInf_congr`: semantic-equivalence monotonicity over model
  classes together with list-connective realization and congruence laws (complementing
  `FirstOrder.Language.Theory.Iff.mono`, `FirstOrder.Language.Theory.Iff.sup`, and
  `FirstOrder.Language.Theory.Iff.inf` from `TauCeti.ModelTheory.Equivalence`).
- `FirstOrder.Language.Theory.HasQuantifierElimination`,
  `FirstOrder.Language.Theory.hasQuantifierElimination_iff_fin`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.of_models`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.mono`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.exists_isQF`,
  `FirstOrder.Language.Structure.HasQuantifierElimination`,
  `FirstOrder.Language.Structure.hasQuantifierElimination_iff_fin`,
  `FirstOrder.Language.Structure.HasQuantifierElimination.exists_isQF`,
  `FirstOrder.Language.Theory.HasQuantifierElimination.structure_of_model`,
  `FirstOrder.Language.Structure.hasQuantifierElimination_iff_completeTheory`: theory-level and
  structure-level quantifier elimination, finite-variable reductions, universe-polymorphic
  free-variable lifting, and equivalence with quantifier elimination of $\mathrm{Th}(M)$.
- `Set.IsQFDefinable`, `Set.IsQFDefinable.mem_comp_embedding_iff`,
  `Set.empty_definable_iff_isQFDefinable`,
  `FirstOrder.Language.Structure.hasQuantifierElimination_iff_definable_iff_isQFDefinable`:
  quantifier-free definability over parameter subsets, Boolean algebra closure, embedding
  invariance, and the full biconditional characterizing structure-level quantifier elimination via
  coincidence of $\emptyset$-definable and $\emptyset$-quantifier-free definable sets.
- `FirstOrder.Language.Theory.hasQuantifierElimination_iff_ex_isQF`,
  `FirstOrder.Language.BoundedFormula.IsQF.exists_literal_dnf`,
  `FirstOrder.Language.Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral`,
  `FirstOrder.Language.Theory.hasQuantifierElimination_iff_ex_listInf_isAtomic_of_neg_atomic`:
  primitive existential, literal-clause, and positive atomic-clause criteria for quantifier
  elimination.

## References

* Grzegorz Jagiella, *On canonicity of almost linear minimal orders*, arXiv:2609.36313 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w₁ w₂ u₁

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

section TheoryIffAndListConnectives

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {n : ℕ}

/-- Monotonicity of semantic equivalence `φ ⇔[T] ψ` when every nonempty model of `T₂` models `T₁`.
-/
theorem Theory.Iff.of_models {T₁ T₂ : L.Theory} {φ ψ : L.BoundedFormula α n}
    (h : φ ⇔[T₁] ψ) (hmod : ∀ M : T₂.ModelType.{u, v, max u v w}, (M : Type _) ⊨ T₁) :
    φ ⇔[T₂] ψ := fun M v xs ↦ by
  have _ : (M : Type _) ⊨ T₁ := hmod M
  exact Theory.ModelsBoundedFormula.realize_boundedFormula h M (v := v) (xs := xs)

section RealizeListConnectives

variable {M : Type w₁} [L.Structure M]

/-- Realizing `listSup (l₁ ++ l₂)` splits as a disjunction of `listSup l₁` and `listSup l₂`. -/
theorem BoundedFormula.realize_listSup_append (l₁ l₂ : List (L.BoundedFormula α n))
    (v : α → M) (xs : Fin n → M) :
    (listSup (l₁ ++ l₂)).Realize v xs ↔
      (listSup l₁).Realize v xs ∨ (listSup l₂).Realize v xs := by
  simp only [realize_listSup, List.mem_append, or_and_right, exists_or]

/-- Realizing `listInf (l₁ ++ l₂)` splits as a conjunction of `listInf l₁` and `listInf l₂`. -/
theorem BoundedFormula.realize_listInf_append (l₁ l₂ : List (L.BoundedFormula α n))
    (v : α → M) (xs : Fin n → M) :
    (listInf (l₁ ++ l₂)).Realize v xs ↔
      (listInf l₁).Realize v xs ∧ (listInf l₂).Realize v xs := by
  simp only [realize_listInf, List.mem_append, or_imp, forall_and]

/-- Realizing a disjunction of conjunctive clauses `listSup (clauses.map listInf)` holds if and
only if every formula in some clause `c ∈ clauses` is realized. -/
theorem BoundedFormula.realize_listSup_map_listInf
    (clauses : List (List (L.BoundedFormula α n))) (v : α → M) (xs : Fin n → M) :
    (listSup (clauses.map listInf)).Realize v xs ↔
      ∃ c ∈ clauses, ∀ δ ∈ c, δ.Realize v xs := by
  simp only [realize_listSup, List.mem_map, exists_exists_and_eq_and, realize_listInf]

end RealizeListConnectives

/-- Existential quantification distributes over finite list disjunction `listSup` up to semantic
equivalence over any theory `T`. -/
theorem BoundedFormula.ex_listSup (l : List (L.BoundedFormula α (n + 1))) :
    (listSup l).ex ⇔[T] listSup (l.map BoundedFormula.ex) := fun _ v xs ↦ by
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex, realize_listSup]
  simp only [realize_listSup, List.mem_map, exists_exists_and_eq_and, BoundedFormula.realize_ex]
  exact ⟨fun ⟨a, φ, hφ, ha⟩ ↦ ⟨φ, hφ, a, ha⟩, fun ⟨φ, hφ, a, ha⟩ ↦ ⟨a, φ, hφ, ha⟩⟩

/-- Pointwise `⇔[T]`-equivalence along two formula lists implies `⇔[T]`-equivalence of their
disjunctions `listSup`. -/
theorem BoundedFormula.listSup_congr {l₁ l₂ : List (L.BoundedFormula α n)}
    (h : List.Forall₂ (· ⇔[T] ·) l₁ l₂) : listSup l₁ ⇔[T] listSup l₂ := by
  induction h with
  | nil => exact Theory.Iff.refl _
  | cons hhd _ ih => rw [listSup_cons, listSup_cons]; exact hhd.sup ih

/-- Pointwise `⇔[T]`-equivalence along two formula lists implies `⇔[T]`-equivalence of their
conjunctions `listInf`. -/
theorem BoundedFormula.listInf_congr {l₁ l₂ : List (L.BoundedFormula α n)}
    (h : List.Forall₂ (· ⇔[T] ·) l₁ l₂) : listInf l₁ ⇔[T] listInf l₂ := by
  induction h with
  | nil => exact Theory.Iff.refl _
  | cons hhd _ ih => rw [listInf_cons, listInf_cons]; exact hhd.inf ih

end TheoryIffAndListConnectives

section QuantifierElimination

variable {L : Language.{u, v}}

/-- A first-order theory `T : L.Theory` admits *quantifier elimination* if every bounded
$L$-formula over any `Type`-indexed free-variable family is semantically equivalent over `T` to a
quantifier-free bounded formula. -/
def Theory.HasQuantifierElimination (T : L.Theory) : Prop :=
  ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ)

/-- Definitional expansion of `Theory.HasQuantifierElimination`. -/
lemma Theory.hasQuantifierElimination_def (T : L.Theory) :
    T.HasQuantifierElimination =
      ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
        ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) := rfl

/-- Characterization of `Theory.HasQuantifierElimination`: every bounded $L$-formula over any
`Type`-indexed free-variable family is `T`-equivalent to a quantifier-free bounded formula. -/
@[simp, grind =] theorem Theory.hasQuantifierElimination_iff {T : L.Theory} :
    T.HasQuantifierElimination ↔
      ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
        ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) := Iff.rfl

private lemma exists_isQF_of_fin {T : L.Theory}
    (hFin : ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n),
      ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsQF ∧ (φ ⇔[T] ψ))
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) := by
  classical
  let s : Finset α := φ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨ψ₀, hψ₀, hIff⟩ := hFin s.card n (φ.restrictFreeVar e)
  let g : Fin s.card → α := fun k ↦ (e.symm k).val
  refine ⟨ψ₀.mapFreeVar g, hψ₀.mapFreeVar g, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar]
  have hrest : (φ.restrictFreeVar e).Realize (v ∘ g) xs ↔ φ.Realize v xs :=
    BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])
  exact hrest.symm.trans
    (BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hIff M (v := v ∘ g) (xs := xs)))

/-- Finite-variable sufficiency: `T.HasQuantifierElimination` holds if and only if every bounded
formula over finite free-variable index sets `Fin k` is `T`-equivalent to a quantifier-free bounded
formula. -/
theorem Theory.hasQuantifierElimination_iff_fin {T : L.Theory} :
    T.HasQuantifierElimination ↔
      ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n),
        ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  ⟨fun h k n φ ↦ h (Fin k) n φ, fun h α _ φ ↦ exists_isQF_of_fin h (α := α) φ⟩

/-- Universe-polymorphic quantifier elimination: if `T.HasQuantifierElimination`, then every
bounded formula `φ : L.BoundedFormula α n` with `α : Type w` in any universe `w` is `T`-equivalent
to a quantifier-free bounded formula. -/
theorem Theory.HasQuantifierElimination.exists_isQF {T : L.Theory} {α : Type w} {n : ℕ}
    (h : T.HasQuantifierElimination) (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  exists_isQF_of_fin (fun k m θ ↦ h (Fin k) m θ) φ

/-- Semantic monotonicity of quantifier elimination: if every nonempty model of `T₂` models `T₁`
and `T₁` admits quantifier elimination, then `T₂` admits quantifier elimination. -/
theorem Theory.HasQuantifierElimination.of_models {T₁ T₂ : L.Theory}
    (h : T₁.HasQuantifierElimination)
    (hmod : ∀ M : T₂.ModelType.{u, v, max u v}, (M : Type _) ⊨ T₁) :
    T₂.HasQuantifierElimination :=
  Theory.hasQuantifierElimination_iff_fin.mpr fun k n φ ↦ by
    obtain ⟨ψ, hQF, hIff⟩ := h (Fin k) n φ
    exact ⟨ψ, hQF, hIff.of_models hmod⟩

/-- Quantifier elimination is monotone under theory extension `T₁ ⊆ T₂`. -/
theorem Theory.HasQuantifierElimination.mono {T₁ T₂ : L.Theory}
    (h : T₁.HasQuantifierElimination) (hsub : T₁ ⊆ T₂) :
    T₂.HasQuantifierElimination :=
  h.of_models fun M ↦ M.is_model.mono hsub

/-- An $L$-structure `M` admits *structure-level quantifier elimination* if every bounded
$L$-formula over any `Type`-indexed free-variable family agrees on all valuations in `M` with a
quantifier-free bounded formula. -/
def Structure.HasQuantifierElimination (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Prop :=
  ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧
      ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs

/-- Definitional expansion of `Structure.HasQuantifierElimination`. -/
lemma Structure.hasQuantifierElimination_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Structure.HasQuantifierElimination L M =
      ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
        ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧
          ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := rfl

/-- Characterization of `Structure.HasQuantifierElimination`: every bounded $L$-formula over any
`Type`-indexed free-variable family agrees on all valuations in `M` with a quantifier-free
bounded formula. -/
@[simp, grind =] theorem Structure.hasQuantifierElimination_iff {M : Type w} [L.Structure M] :
    Structure.HasQuantifierElimination L M ↔
      ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
        ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧
          ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := Iff.rfl

private lemma structure_exists_isQF_of_fin {M : Type w} [L.Structure M]
    (hFin : ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n),
      ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsQF ∧
        ∀ (v : Fin k → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs)
    {α : Type u₁} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧
      ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := by
  classical
  let s : Finset α := φ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨ψ₀, hψ₀, hIff⟩ := hFin s.card n (φ.restrictFreeVar e)
  let g : Fin s.card → α := fun k ↦ (e.symm k).val
  refine ⟨ψ₀.mapFreeVar g, hψ₀.mapFreeVar g, fun v xs ↦ ?_⟩
  rw [BoundedFormula.realize_mapFreeVar]
  have hrest : (φ.restrictFreeVar e).Realize (v ∘ g) xs ↔ φ.Realize v xs :=
    BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])
  exact hrest.symm.trans (hIff (v ∘ g) xs)

/-- Finite-variable sufficiency for structure-level quantifier elimination over `Fin k`. -/
theorem Structure.hasQuantifierElimination_iff_fin (L : Language.{u, v}) (M : Type w)
    [L.Structure M] :
    Structure.HasQuantifierElimination L M ↔
      ∀ (k n : ℕ) (φ : L.BoundedFormula (Fin k) n),
        ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsQF ∧
          ∀ (v : Fin k → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs :=
  ⟨fun h k n φ ↦ h (Fin k) n φ, fun h α _ φ ↦ structure_exists_isQF_of_fin h (α := α) φ⟩

/-- Universe-polymorphic structure-level quantifier elimination for free-variable types
`α : Type u₁` in any universe. -/
theorem Structure.HasQuantifierElimination.exists_isQF {M : Type w} [L.Structure M]
    {α : Type u₁} {n : ℕ} (h : Structure.HasQuantifierElimination L M)
    (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧
      ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs :=
  structure_exists_isQF_of_fin (fun k m θ ↦ h (Fin k) m θ) φ

/-- Every model `M` (empty or nonempty) of a quantifier-eliminating theory `T` enjoys
structure-level quantifier elimination. -/
theorem Theory.HasQuantifierElimination.structure_of_model {T : L.Theory}
    (h : T.HasQuantifierElimination) (M : Type w) [L.Structure M] [M ⊨ T] :
    Structure.HasQuantifierElimination L M := by
  by_cases hne : Nonempty M
  · intro α n φ
    obtain ⟨ψ, hQF, hIff⟩ := h α n φ
    exact ⟨ψ, hQF, fun v xs ↦
      BoundedFormula.realize_iff.mp
        (@Theory.ModelsBoundedFormula.realize_boundedFormula L T _ _ _ hIff M _ _ hne v xs)⟩
  · have hempty : IsEmpty M := not_nonempty_iff.mp hne
    intro α n φ
    by_cases hα : Nonempty α
    · exact ⟨⊥, isQF_bot, fun v _ ↦ isEmptyElim (v (Classical.choice hα))⟩
    · have hα_empty : IsEmpty α := not_nonempty_iff.mp hα
      cases n with
      | zero =>
        let v₀ : α → M := isEmptyElim
        let xs₀ : Fin 0 → M := Fin.elim0
        by_cases hφ : φ.Realize v₀ xs₀
        · refine ⟨⊤, IsQF.top, fun v xs ↦ ?_⟩
          rw [Subsingleton.elim v v₀, Subsingleton.elim xs xs₀]
          exact iff_of_true hφ False.elim
        · refine ⟨⊥, isQF_bot, fun v xs ↦ ?_⟩
          rw [Subsingleton.elim v v₀, Subsingleton.elim xs xs₀]
          exact iff_of_false hφ False.elim
      | succ _ => exact ⟨⊥, isQF_bot, fun _ xs ↦ isEmptyElim (xs 0)⟩

private lemma realize_alls_relabel_sumInr {P : Type w₁} [L.Structure P]
    {k n : ℕ} (θ₀ : L.BoundedFormula (Fin k) n) :
    P ⊨ (θ₀.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → P) (xs : Fin n → P), θ₀.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  have hl : Fin.append w xs ∘ Fin.castAdd n = w := funext (Fin.append_left w xs)
  have hr : Fin.append w xs ∘ Fin.natAdd k = xs := funext (Fin.append_right w xs)
  rwa [hl, hr] at hwx

private lemma completeTheory_modelsBoundedFormula_iff {M : Type w} [L.Structure M]
    [hne : Nonempty M] {α : Type u₁} {n : ℕ} (θ : L.BoundedFormula α n) :
    L.completeTheory M ⊨ᵇ θ ↔ ∀ (v : α → M) (xs : Fin n → M), θ.Realize v xs := by
  refine ⟨fun h v xs ↦ h.realize_boundedFormula M, fun hM ↦ ?_⟩
  classical
  let s : Finset α := θ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  let θ₀ : L.BoundedFormula (Fin s.card) n := θ.restrictFreeVar e
  let σ : L.Sentence := (θ₀.relabel (Sum.inr : Fin s.card → Empty ⊕ Fin s.card)).alls
  have hσM : M ⊨ σ := by
    rw [realize_alls_relabel_sumInr]
    intro w xs
    obtain ⟨m₀⟩ := hne
    let v : α → M := fun a ↦ if ha : a ∈ s then w (e ⟨a, ha⟩) else m₀
    exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [v])).mpr (hM v xs)
  intro N v xs
  have hσN : (N : Type _) ⊨ σ := Theory.realize_sentence_of_mem (L.completeTheory M) hσM
  let g : Fin s.card → α := fun k ↦ (e.symm k).val
  exact (BoundedFormula.realize_restrictFreeVar v (f := e) (v := v ∘ g)
    (fun a ↦ by simp [g])).mp ((realize_alls_relabel_sumInr θ₀).mp hσN (v ∘ g) xs)

/-- A nonempty $L$-structure `M` admits structure-level quantifier elimination if and only if its
complete theory `L.completeTheory M` admits quantifier elimination. -/
theorem Structure.hasQuantifierElimination_iff_completeTheory (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    Structure.HasQuantifierElimination L M ↔ (L.completeTheory M).HasQuantifierElimination := by
  refine ⟨fun h α n φ ↦ ?_, fun h ↦ h.structure_of_model M⟩
  obtain ⟨ψ, hQF, hM⟩ := h α n φ
  refine ⟨ψ, hQF, ?_⟩
  rw [Theory.Iff, completeTheory_modelsBoundedFormula_iff]
  exact fun v xs ↦ BoundedFormula.realize_iff.mpr (hM v xs)

end QuantifierElimination

end FirstOrder.Language

namespace Set

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section IsQFDefinable

variable {M : Type w} (A : Set M) (L : FirstOrder.Language.{u, v}) [L.Structure M]
variable {α : Type u₁} {β : Type w₁}

/-- A subset `s : Set (α → M)` is *quantifier-free definable* over parameters `A : Set M` in `L`
when membership in `s` is cut out by a quantifier-free $L[[A]]$-formula. -/
def IsQFDefinable (s : Set (α → M)) : Prop :=
  ∃ φ : L[[A]].Formula α, φ.IsQF ∧ s = Set.ofPred φ.Realize

/-- Definitional expansion of `Set.IsQFDefinable`. -/
lemma isQFDefinable_def (s : Set (α → M)) :
    A.IsQFDefinable L s = (∃ φ : L[[A]].Formula α, φ.IsQF ∧ s = Set.ofPred φ.Realize) := rfl

variable {A L}

/-- Characterization of `Set.IsQFDefinable`: `s` is cut out by a quantifier-free
$L[[A]]$-formula. -/
@[simp, grind =] theorem isQFDefinable_iff {s : Set (α → M)} :
    A.IsQFDefinable L s ↔ ∃ φ : L[[A]].Formula α, φ.IsQF ∧ s = Set.ofPred φ.Realize := Iff.rfl

/-- Every quantifier-free definable set is first-order definable (`Set.Definable`). -/
theorem IsQFDefinable.definable {s : Set (α → M)} (hs : A.IsQFDefinable L s) :
    A.Definable L s := by
  obtain ⟨φ, _, rfl⟩ := hs; exact ⟨φ, rfl⟩

/-- Quantifier-free definability over `∅` reduces to quantifier-free formulas of `L` without
extra constant symbols. -/
theorem empty_isQFDefinable_iff {s : Set (α → M)} :
    (∅ : Set M).IsQFDefinable L s ↔ ∃ φ : L.Formula α, φ.IsQF ∧ s = Set.ofPred φ.Realize := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    let g := (LEquiv.addEmptyConstants L (∅ : Set M)).symm.toLHom
    exact ⟨g.onFormula φ, hφ.onBoundedFormula g, (g.setOfPred_realize_onFormula φ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    let g := L.lhomWithConstants (∅ : Set M)
    exact ⟨g.onFormula ψ, hψ.onBoundedFormula g, (g.setOfPred_realize_onFormula ψ).symm⟩

/-- The empty set of tuples is quantifier-free definable over any parameter set `A`. -/
theorem isQFDefinable_empty : A.IsQFDefinable L (∅ : Set (α → M)) :=
  ⟨⊥, BoundedFormula.isQF_bot, by ext; simp⟩

/-- The full set of tuples `Set.univ` is quantifier-free definable over any parameter set `A`. -/
theorem isQFDefinable_univ : A.IsQFDefinable L (Set.univ : Set (α → M)) :=
  ⟨⊤, BoundedFormula.IsQF.top, by ext; simp⟩

/-- Quantifier-free definable sets are closed under binary intersection. -/
theorem IsQFDefinable.inter {s t : Set (α → M)}
    (hs : A.IsQFDefinable L s) (ht : A.IsQFDefinable L t) :
    A.IsQFDefinable L (s ∩ t) := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  obtain ⟨ψ, hψ, rfl⟩ := ht
  exact ⟨φ ⊓ ψ, hφ.inf hψ, by ext; simp⟩

/-- Quantifier-free definable sets are closed under binary union. -/
theorem IsQFDefinable.union {s t : Set (α → M)}
    (hs : A.IsQFDefinable L s) (ht : A.IsQFDefinable L t) :
    A.IsQFDefinable L (s ∪ t) := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  obtain ⟨ψ, hψ, rfl⟩ := ht
  exact ⟨φ ⊔ ψ, hφ.sup hψ, by ext; simp⟩

/-- Quantifier-free definable sets are closed under complementation. -/
theorem IsQFDefinable.compl {s : Set (α → M)} (hs : A.IsQFDefinable L s) :
    A.IsQFDefinable L sᶜ := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  exact ⟨φ.not, hφ.not, by ext; simp⟩

/-- Quantifier-free definable sets are closed under set difference. -/
theorem IsQFDefinable.sdiff {s t : Set (α → M)}
    (hs : A.IsQFDefinable L s) (ht : A.IsQFDefinable L t) :
    A.IsQFDefinable L (s \ t) :=
  hs.inter ht.compl

/-- Monotonicity of quantifier-free definability in the parameter set `A ⊆ B`. -/
theorem IsQFDefinable.mono {B : Set M} {s : Set (α → M)}
    (hs : A.IsQFDefinable L s) (hAB : A ⊆ B) :
    B.IsQFDefinable L s := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  let g := L.lhomWithConstantsMap (Set.inclusion hAB)
  exact ⟨g.onFormula φ, hφ.onBoundedFormula g, (g.setOfPred_realize_onFormula φ).symm⟩

/-- Quantifier-free definable sets are closed under coordinate precomposition. -/
theorem IsQFDefinable.preimage_comp (f : α → β) {s : Set (α → M)}
    (hs : A.IsQFDefinable L s) :
    A.IsQFDefinable L ((fun g : β → M ↦ g ∘ f) ⁻¹' s) := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  refine ⟨φ.relabel f, Formula.mapFreeVar_eq_relabel f φ ▸ hφ.mapFreeVar f, ?_⟩
  ext v
  simp only [Set.preimage_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]

/-- Every quantifier-free definable subset over `A` is invariant under $L[[A]]$-embeddings
`e : M ↪[L[[A]]] M`. -/
theorem IsQFDefinable.mem_comp_embedding_iff {s : Set (α → M)}
    (hs : A.IsQFDefinable L s) (e : M ↪[L[[A]]] M) (x : α → M) :
    e ∘ x ∈ s ↔ x ∈ s := by
  obtain ⟨φ, hφ, rfl⟩ := hs
  simp only [mem_ofPred_eq, Formula.Realize]
  have h := hφ.realize_embedding e (v := x) (xs := default)
  rwa [Subsingleton.elim (e ∘ (default : Fin 0 → M)) default] at h

/-- Under structure-level quantifier elimination on `M`, `∅`-definability coincides with
quantifier-free `∅`-definability. -/
theorem empty_definable_iff_isQFDefinable {s : Set (α → M)}
    (hQE : Structure.HasQuantifierElimination L M) :
    (∅ : Set M).Definable L s ↔ (∅ : Set M).IsQFDefinable L s := by
  refine ⟨fun hs ↦ ?_, IsQFDefinable.definable⟩
  obtain ⟨φ, rfl⟩ := empty_definable_iff.mp hs
  obtain ⟨ψ, hψ, hIff⟩ := hQE.exists_isQF φ
  refine empty_isQFDefinable_iff.mpr ⟨ψ, hψ, ?_⟩
  ext v
  exact hIff v default

end IsQFDefinable

end Set

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

/-- An $L$-structure `M` admits structure-level quantifier elimination if and only if for every
index set `α`, the `∅`-definable subsets of `α → M` coincide with the `∅`-quantifier-free definable
subsets of `α → M`. -/
theorem Structure.hasQuantifierElimination_iff_definable_iff_isQFDefinable
    (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Structure.HasQuantifierElimination L M ↔
      ∀ (α : Type) (s : Set (α → M)),
        (∅ : Set M).Definable L s ↔ (∅ : Set M).IsQFDefinable L s := by
  refine ⟨fun hQE α s ↦ Set.empty_definable_iff_isQFDefinable hQE, fun h α n φ ↦ ?_⟩
  let s : Set (α ⊕ Fin n → M) := Set.ofPred φ.toFormula.Realize
  have hs_def : (∅ : Set M).Definable L s := Set.empty_definable_iff.mpr ⟨φ.toFormula, rfl⟩
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp ((h (α ⊕ Fin n) s).mp hs_def)
  let ψ₁ : L.BoundedFormula α (n + 0) := BoundedFormula.relabel (id : α ⊕ Fin n → α ⊕ Fin n) ψ₀
  let ψ : L.BoundedFormula α n := ψ₁.castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ id).castLE, fun v xs ↦ ?_⟩
  have hmem : Sum.elim v xs ∈ s ↔ Formula.Realize ψ₀ (Sum.elim v xs) := by
    have hext := Set.ext_iff.mp hEq (Sum.elim v xs)
    simpa only [Set.mem_ofPred_eq] using hext
  have hto : Sum.elim v xs ∈ s ↔ φ.Realize v xs := by
    change φ.toFormula.Realize (Sum.elim v xs) ↔ φ.Realize v xs
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ₀ (Sum.elim v xs) := by
    dsimp only [ψ, ψ₁]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize]
    have hv : (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ id) =
        Sum.elim v xs := by
      ext (a | i) <;> simp [Fin.castAdd]
    have hxs : ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) = (default : Fin 0 → M) :=
      Subsingleton.elim _ _
    rw [hv, hxs]
  exact hto.symm.trans (hmem.trans hrel.symm)

section PrimitiveExistentialReductions

variable {L : Language.{u, v}}

/-- Primitive existential criterion: a theory `T` admits quantifier elimination if and only if
every existential quantification `ψ.ex` of a quantifier-free bounded formula `ψ` is `T`-equivalent
to a quantifier-free bounded formula. -/
theorem Theory.hasQuantifierElimination_iff_ex_isQF {T : L.Theory} :
    T.HasQuantifierElimination ↔
      ∀ (α : Type) (n : ℕ) (ψ : L.BoundedFormula α (n + 1)),
        ψ.IsQF → ∃ χ : L.BoundedFormula α n, χ.IsQF ∧ (ψ.ex ⇔[T] χ) := by
  refine ⟨fun hQE α n ψ _ ↦ hQE α n ψ.ex, fun hEx α n φ ↦ ?_⟩
  refine φ.induction_on_exists_not
    (P := fun {m} θ ↦ ∃ ψ : L.BoundedFormula α m, ψ.IsQF ∧ (θ ⇔[T] ψ))
    (fun hψ ↦ ⟨_, hψ, Theory.Iff.refl _⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ⟨ψ.not, hψ.not, hIff.not⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ?_)
    (fun hEmpty ↦ ?_)
  · obtain ⟨χ, hχ, hχIff⟩ := hEx α _ ψ hψ
    exact ⟨χ, hχ, hIff.ex.trans hχIff⟩
  · have hT := hEmpty.mono (Set.empty_subset T)
    exact ⟨fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, hT.symm.trans h⟩,
      fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, hT.trans h⟩⟩

private lemma realize_listSup_flatMap_append {M : Type w₁} [L.Structure M]
    {α : Type w} {n : ℕ}
    (cs₁ cs₂ : List (List (L.BoundedFormula α n))) (v : α → M) (xs : Fin n → M) :
    (listSup ((cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ c₁ ++ c₂).map listInf)).Realize v xs ↔
      (listSup (cs₁.map listInf)).Realize v xs ∧
        (listSup (cs₂.map listInf)).Realize v xs := by
  simp only [realize_listSup_map_listInf, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
    exact ⟨⟨c₁, hc₁, fun δ hδ ↦ hall δ (List.mem_append_left _ hδ)⟩,
      ⟨c₂, hc₂, fun δ hδ ↦ hall δ (List.mem_append_right _ hδ)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun δ hδ ↦ ?_⟩
    rcases List.mem_append.mp hδ with hδ₁ | hδ₂
    · exact h₁ δ hδ₁
    · exact h₂ δ hδ₂

private lemma exists_literal_dnf_and_not {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    ∃ pos neg : List (List (L.BoundedFormula α n)),
      (∀ c ∈ pos, ∀ δ ∈ c, δ.IsLiteral) ∧
      (∀ c ∈ neg, ∀ δ ∈ c, δ.IsLiteral) ∧
      (∀ {M : Type (max u v w)} [L.Structure M] (v : α → M) (xs : Fin n → M),
        (φ.Realize v xs ↔ (listSup (pos.map listInf)).Realize v xs) ∧
        ((∼φ).Realize v xs ↔ (listSup (neg.map listInf)).Realize v xs)) := by
  induction hφ with
  | falsum =>
    refine ⟨[], [ [] ], by simp, by simp, fun _ _ ↦ ⟨⟨False.elim, by simp⟩, ?_⟩⟩
    exact ⟨fun _ ↦ by simp, fun _ h ↦ h⟩
  | @of_isAtomic ψ hA =>
    refine ⟨[ [ψ] ], [ [∼ψ] ], ?_, ?_, fun _ _ ↦ by simp⟩
    · simp only [List.mem_singleton, forall_eq]; exact hA.isLiteral
    · simp only [List.mem_singleton, forall_eq]; exact hA.isLiteral_not
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨pos₁, neg₁, hpos₁, hneg₁, hreal₁⟩
    rcases ih₂ with ⟨pos₂, neg₂, hpos₂, hneg₂, hreal₂⟩
    refine ⟨neg₁ ++ pos₂, pos₁.flatMap fun c₁ ↦ neg₂.map fun c₂ ↦ c₁ ++ c₂, ?_, ?_,
      fun v xs ↦ ?_⟩
    · intro c hc δ hδ
      rcases List.mem_append.mp hc with hc₁ | hc₂
      · exact hneg₁ c hc₁ δ hδ
      · exact hpos₂ c hc₂ δ hδ
    · intro c hc δ hδ
      simp only [List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rcases List.mem_append.mp hδ with hδ₁ | hδ₂
      · exact hpos₁ c₁ hc₁ δ hδ₁
      · exact hneg₂ c₂ hc₂ δ hδ₂
    · have h₁ := hreal₁ v xs
      have h₂ := hreal₂ v xs
      constructor
      · rw [realize_imp, List.map_append, realize_listSup_append, ← h₁.2, ← h₂.1, realize_not,
          imp_iff_not_or]
      · rw [realize_not, realize_imp, not_imp, realize_listSup_flatMap_append, ← h₁.1, ← h₂.2,
          realize_not]

/-- Every quantifier-free bounded formula is semantically equivalent over any theory `T` to a
disjunction of conjunctions of literals (`IsLiteral`). -/
theorem BoundedFormula.IsQF.exists_literal_dnf {T : L.Theory} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    ∃ clauses : List (List (L.BoundedFormula α n)),
      (∀ c ∈ clauses, ∀ δ ∈ c, δ.IsLiteral) ∧
        (φ ⇔[T] BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) := by
  obtain ⟨pos, _, hpos, _, hreal⟩ := exists_literal_dnf_and_not hφ
  exact ⟨pos, hpos, fun _ v xs ↦ BoundedFormula.realize_iff.mpr (hreal v xs).1⟩

private lemma exists_isQF_ex_listSup_map_listInf {T : L.Theory} {α : Type} {n : ℕ}
    {P : L.BoundedFormula α (n + 1) → Prop}
    (hClause : ∀ c : List (L.BoundedFormula α (n + 1)), (∀ δ ∈ c, P δ) →
      ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf c).ex ⇔[T] ψ))
    (clauses : List (List (L.BoundedFormula α (n + 1))))
    (hcl : ∀ c ∈ clauses, ∀ δ ∈ c, P δ) :
    ∃ χ : L.BoundedFormula α n, χ.IsQF ∧ ((listSup (clauses.map listInf)).ex ⇔[T] χ) := by
  induction clauses with
  | nil => exact ⟨⊥, isQF_bot, fun _ _ _ ↦ by simp⟩
  | cons c cs ih =>
    obtain ⟨ψ₁, hψ₁, h₁⟩ := hClause c (fun δ hδ ↦ hcl c List.mem_cons_self δ hδ)
    obtain ⟨ψ₂, hψ₂, h₂⟩ := ih (fun c' hc' δ hδ ↦ hcl c' (List.mem_cons_of_mem c hc') δ hδ)
    refine ⟨ψ₁ ⊔ ψ₂, hψ₁.sup hψ₂, ?_⟩
    have hex_sup : (listSup ((c :: cs).map listInf)).ex ⇔[T]
        (listInf c).ex ⊔ (listSup (cs.map listInf)).ex := fun _ v xs ↦ by
      rw [BoundedFormula.realize_iff, List.map_cons, listSup_cons, BoundedFormula.realize_ex,
        BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_ex]
      simp only [BoundedFormula.realize_sup, exists_or]
    exact hex_sup.trans (h₁.sup h₂)

/-- Literal-clause criterion: a theory `T` admits quantifier elimination if and only if every
existential quantification `(listInf l).ex` of a finite conjunction of literals is `T`-equivalent
to a quantifier-free bounded formula. -/
theorem Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral {T : L.Theory} :
    T.HasQuantifierElimination ↔
      ∀ (α : Type) (n : ℕ) (l : List (L.BoundedFormula α (n + 1))),
        (∀ δ ∈ l, δ.IsLiteral) →
          ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf l).ex ⇔[T] ψ) := by
  refine ⟨fun hQE α n l _ ↦ hQE α n (listInf l).ex, fun hLit ↦ ?_⟩
  rw [hasQuantifierElimination_iff_ex_isQF]
  intro α n ψ hψ
  obtain ⟨clauses, hcl, hDNF⟩ := hψ.exists_literal_dnf (T := T)
  obtain ⟨χ, hχ, hχIff⟩ := exists_isQF_ex_listSup_map_listInf (hLit α n) clauses hcl
  exact ⟨χ, hχ, hDNF.ex.trans hχIff⟩

/-- Positive atomic-clause criterion: if every negated atomic formula is `T`-equivalent to a
disjunction of conjunctions of atomic formulas, then `T` admits quantifier elimination if and only
if every existential quantification `(listInf l).ex` of a finite conjunction of atomic formulas is
`T`-equivalent to a quantifier-free bounded formula. -/
theorem Theory.hasQuantifierElimination_iff_ex_listInf_isAtomic_of_neg_atomic {T : L.Theory}
    (hNeg : ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n), φ.IsAtomic →
      ∃ clauses : List (List (L.BoundedFormula α n)),
        (∀ c ∈ clauses, ∀ δ ∈ c, δ.IsAtomic) ∧ (∼φ ⇔[T] listSup (clauses.map listInf))) :
    T.HasQuantifierElimination ↔
      ∀ (α : Type) (n : ℕ) (l : List (L.BoundedFormula α (n + 1))),
        (∀ δ ∈ l, δ.IsAtomic) →
          ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf l).ex ⇔[T] ψ) := by
  refine ⟨fun hQE α n l _ ↦ hQE α n (listInf l).ex, fun hAtom ↦ ?_⟩
  rw [hasQuantifierElimination_iff_ex_listInf_isLiteral]
  intro α n l hl
  have hLitDNF : ∃ clauses : List (List (L.BoundedFormula α (n + 1))),
      (∀ c ∈ clauses, ∀ δ ∈ c, δ.IsAtomic) ∧
        (listInf l ⇔[T] listSup (clauses.map listInf)) := by
    induction l with
    | nil => exact ⟨[ [] ], by simp, fun _ _ _ ↦ by simp⟩
    | cons δ ls ih =>
      obtain ⟨cs₂, hcs₂, hIff₂⟩ := ih (fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ))
      have hδ_dnf : ∃ cs₁ : List (List (L.BoundedFormula α (n + 1))),
          (∀ c ∈ cs₁, ∀ θ ∈ c, θ.IsAtomic) ∧ (δ ⇔[T] listSup (cs₁.map listInf)) := by
        rcases hl δ List.mem_cons_self with hA | ⟨φ, hφA, rfl⟩
        · exact ⟨[ [δ] ], by simp [hA], fun _ _ _ ↦ by simp⟩
        · exact hNeg α (n + 1) φ hφA
      obtain ⟨cs₁, hcs₁, hIff₁⟩ := hδ_dnf
      refine ⟨cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ c₁ ++ c₂, ?_, ?_⟩
      · intro c hc θ hθ
        simp only [List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
        rcases List.mem_append.mp hθ with hθ₁ | hθ₂
        · exact hcs₁ c₁ hc₁ θ hθ₁
        · exact hcs₂ c₂ hc₂ θ hθ₂
      · rw [listInf_cons]
        exact (hIff₁.inf hIff₂).trans fun _ v xs ↦
          BoundedFormula.realize_iff.mpr
            (BoundedFormula.realize_inf.trans (realize_listSup_flatMap_append cs₁ cs₂ v xs).symm)
  obtain ⟨clauses, hcl, hDNF⟩ := hLitDNF
  obtain ⟨χ, hχ, hχIff⟩ := exists_isQF_ex_listSup_map_listInf (hAtom α n) clauses hcl
  exact ⟨χ, hχ, hDNF.ex.trans hχIff⟩

end PrimitiveExistentialReductions

section IsQFDefinableWitnesses

private abbrev directedEdgeLang : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := fun | 2 => Unit | _ => Empty

@[instance_reducible]
private noncomputable def directedEdgeBoolStruct : directedEdgeLang.Structure Bool where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs := match n, r with | 2, () => xs 0 = false ∧ xs 1 = true

section DirectedEdgeSetWitness

attribute [local instance] directedEdgeBoolStruct

private lemma qf_unit_invariant_on_directedEdgeBool {n : ℕ} (h : Fin n → Empty)
    {ψ : directedEdgeLang.BoundedFormula Unit n} (hψ : ψ.IsQF)
    (xs₁ xs₂ : Fin n → Bool) :
    ψ.Realize (fun _ ↦ false) xs₁ ↔ ψ.Realize (fun _ ↦ true) xs₂ := by
  have hterm : ∀ (b : Bool) (xs : Fin n → Bool) (t : directedEdgeLang.Term (Unit ⊕ Fin n)),
      t.realize (Sum.elim (fun _ ↦ b) xs) = b := by
    intro b _ t
    cases t with
    | var w =>
      rcases w with ⟨⟩ | i
      · rfl
      · exact Empty.elim (h i)
    | func f _ => exact Empty.elim f
  induction hψ with
  | falsum => rfl
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => simp only [realize_bdEqual, hterm]
    | @rel l R _ =>
      match l, R with
      | 2, () =>
        simp only [realize_rel, hterm]
        change (false = false ∧ false = true) ↔ (true = false ∧ true = true)
        decide
  | imp _ _ ih₁ ih₂ => simp only [realize_imp, ih₁, ih₂]

/-- Non-tautology witness for `Set.IsQFDefinable` on `[Nontrivial Bool]`: a first-order definable
subset that is not quantifier-free definable. -/
theorem _root_.Set.exists_nontrivial_not_isQFDefinable :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (_ : Nontrivial M)
      (s : Set (Unit → M)), (∅ : Set M).Definable L s ∧ ¬ (∅ : Set M).IsQFDefinable L s := by
  refine ⟨directedEdgeLang, Bool, directedEdgeBoolStruct, inferInstance,
    {v : Unit → Bool | v () = false}, ?_, ?_⟩
  · refine Set.empty_definable_iff.mpr
      ⟨∃' (Relations.boundedFormula₂ (() : directedEdgeLang.Relations 2)
          (Term.var (Sum.inl ())) (Term.var (Sum.inr 0))), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨fun hv ↦ ⟨true, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  · intro hQFDef
    obtain ⟨ψ, hψ, hEq⟩ := Set.empty_isQFDefinable_iff.mp hQFDef
    have hinv : Formula.Realize ψ (fun _ ↦ false) ↔ Formula.Realize ψ (fun _ ↦ true) := by
      rw [Formula.Realize, Formula.Realize]
      exact qf_unit_invariant_on_directedEdgeBool Fin.elim0 hψ _ _
    have hmem_false : (fun _ : Unit ↦ false) ∈ ({v : Unit → Bool | v () = false} : Set _) := rfl
    have hmem_true : (fun _ : Unit ↦ true) ∈ ({v : Unit → Bool | v () = false} : Set _) := by
      have h1 : ψ.Realize (fun _ ↦ false) := by
        have hm := hmem_false
        rwa [hEq, Set.mem_ofPred_eq] at hm
      rw [hEq, Set.mem_ofPred_eq]
      exact hinv.mp h1
    exact Bool.noConfusion hmem_true

end DirectedEdgeSetWitness

/-- Non-vacuity witness for `Set.IsQFDefinable`: a nontrivial proper subset on `[Nontrivial Bool]`
is quantifier-free definable. -/
theorem _root_.Set.exists_nontrivial_isQFDefinable :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M) (_ : Nontrivial M)
      (s : Set (Unit → M)), s.Nonempty ∧ s ≠ Set.univ ∧ (∅ : Set M).IsQFDefinable L s := by
  refine ⟨Language.constantsOn Bool, Bool, inferInstance, inferInstance,
    {v : Unit → Bool | v () = true}, ⟨fun _ ↦ true, rfl⟩, ?_, ?_⟩
  · intro huniv
    have hfalse :
        (fun _ : Unit ↦ false) ∈ ({v : Unit → Bool | v () = true} : Set (Unit → Bool)) :=
      huniv.symm ▸ Set.mem_univ _
    exact Bool.false_ne_true hfalse
  · refine Set.empty_isQFDefinable_iff.mpr
      ⟨(Term.var ()).equal (Constants.term (L := Language.constantsOn Bool) true),
        (IsAtomic.equal _ _).isQF, ?_⟩
    ext _
    exact Iff.rfl

end IsQFDefinableWitnesses

end FirstOrder.Language
