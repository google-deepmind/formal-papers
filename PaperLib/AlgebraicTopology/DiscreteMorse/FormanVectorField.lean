module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

import Mathlib.Order.Extension.Linear

/-!
# Discrete Vector Fields, Gradient Paths, and Forman Collapse

Foundational Forman discrete Morse theory on `PreAbstractSimplicialComplex`: discrete vector
fields (factored onto `PreAbstractSimplicialComplex.DiscreteVectorField`), the critical /
up-paired / down-paired partition, `V`-trajectories and co-`V`-trajectories, gradient vector
fields, and Forman's equivalence between gradient collapse and finite simplicial collapse.

Reversal bijections, finiteness of trajectory spaces, signed incidences, trajectory weights, and
critical chains are developed in `PaperLib.AlgebraicTopology.DiscreteMorse.Trajectories`.

## Main declarations

- `PreAbstractSimplicialComplex.FormanVectorField`, `FormanVectorField.bot`,
  `FormanVectorField.restrict`, `FormanVectorField.sdiffSingleton`: discrete vector fields on
  simplicial precomplexes (aliased to `DiscreteVectorField`) and basic sub-field operations.
- `FormanVectorField.IsCritical`, `FormanVectorField.IsUpPaired`,
  `FormanVectorField.IsDownPaired`, `FormanVectorField.critSet`,
  `FormanVectorField.upSet`, `FormanVectorField.downSet`, `FormanVectorField.pairUp`,
  `FormanVectorField.pairDown`: the trichotomy partition and pairing uniqueness API.
- `FormanVectorField.VTrajectory`, `FormanVectorField.CoVTrajectory`,
  `FormanVectorField.IsGradient`: alternating gradient paths, dual co-paths, and acyclicity.
- `FormanVectorField.FormanCollapsesTo`,
  `PreAbstractSimplicialComplex.formanCollapsesTo_iff_collapsesTo`,
  `PreAbstractSimplicialComplex.collapsible_iff_exists_formanVectorField`,
  `PreAbstractSimplicialComplex.exists_gradient_formanVectorField_fin_two`: Forman gradient
  collapse characterization of simplicial collapse, collapsibility, and finite witness.

## References

* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Discrete vector fields and the critical/paired partition -/

variable {ι : Type*}

/-- A **discrete vector field** on a simplicial precomplex `K` is a collection of disjoint
codimension-one pairs `(α, β)` with `β ∈ K` and either `α ∈ K` or `α = ∅`, identified with
`PreAbstractSimplicialComplex.DiscreteVectorField K`. -/
abbrev FormanVectorField (K : _root_.PreAbstractSimplicialComplex ι) : Type _ :=
  _root_.PreAbstractSimplicialComplex.DiscreteVectorField K

namespace FormanVectorField

variable {K : _root_.PreAbstractSimplicialComplex ι}

section Basic

/-- Extensionality for discrete vector fields in terms of `pairs`. -/
@[ext]
theorem ext {V W : K.FormanVectorField} (h : V.pairs = W.pairs) : V = W :=
  DiscreteVectorField.ext h

/-- Every upper simplex in a matched pair belongs to `K`. -/
theorem upper_mem (V : K.FormanVectorField) ⦃α β : Finset ι⦄ (h : (α, β) ∈ V.pairs) :
    β ∈ K :=
  DiscreteVectorField.snd_mem h

/-- Every lower simplex in a matched pair is either empty or belongs to `K`. -/
theorem lower_mem_or_empty (V : K.FormanVectorField) ⦃α β : Finset ι⦄
    (h : (α, β) ∈ V.pairs) : α = ∅ ∨ α ∈ K :=
  PreAbstractSimplicialComplex.memAug_iff.mp (V.fst_memAug h)

/-- Each matched pair has codimension one (`α ⋖ β`). -/
theorem covBy (V : K.FormanVectorField) ⦃α β : Finset ι⦄ (h : (α, β) ∈ V.pairs) :
    α ⋖ β :=
  DiscreteVectorField.covBy_of_mem h

/-- Distinct pairs share no simplex in any position. -/
theorem disjoint_pairs (V : K.FormanVectorField) ⦃α₁ β₁ α₂ β₂ : Finset ι⦄
    (h₁ : (α₁, β₁) ∈ V.pairs) (h₂ : (α₂, β₂) ∈ V.pairs) (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    α₁ ≠ α₂ ∧ α₁ ≠ β₂ ∧ β₁ ≠ α₂ ∧ β₁ ≠ β₂ :=
  DiscreteVectorField.disjoint_pairs h₁ h₂ hne

/-- Every pair `(α, β)` in a discrete vector field satisfies `α ⊂ β`. -/
theorem ssubset_of_mem (V : K.FormanVectorField) {α β : Finset ι}
    (h : (α, β) ∈ V.pairs) : α ⊂ β :=
  DiscreteVectorField.ssubset_of_mem V h

/-- Every pair `(α, β)` in a discrete vector field satisfies `α ≠ β`. -/
theorem ne_of_mem (V : K.FormanVectorField) {α β : Finset ι}
    (h : (α, β) ∈ V.pairs) : α ≠ β :=
  DiscreteVectorField.ne_of_mem h

/-- Every pair `(α, β)` in a discrete vector field satisfies `α.card + 1 = β.card`. -/
theorem card_add_one_of_mem (V : K.FormanVectorField) {α β : Finset ι}
    (h : (α, β) ∈ V.pairs) : α.card + 1 = β.card :=
  (V.card_eq_succ h).symm

/-- A nonempty lower simplex of a matched pair belongs to `K`. -/
theorem lower_mem_of_nonempty (V : K.FormanVectorField) {α β : Finset ι}
    (h : (α, β) ∈ V.pairs) (hne : α.Nonempty) : α ∈ K :=
  DiscreteVectorField.fst_mem_of_nonempty h hne

/-- The empty discrete vector field on `K`. -/
@[expose] def bot (K : _root_.PreAbstractSimplicialComplex ι) : K.FormanVectorField :=
  DiscreteVectorField.empty K

@[grind =]
theorem bot_pairs : (⊥ : K.FormanVectorField).pairs = ∅ := rfl

@[grind =]
theorem le_iff {W V : K.FormanVectorField} : W ≤ V ↔ W.pairs ⊆ V.pairs := Iff.rfl

/-- Restrict a discrete vector field on `K` to any precomplex `L` by keeping pairs whose upper
simplex lies in `L`. -/
@[expose] def restrict (V : K.FormanVectorField) (L : _root_.PreAbstractSimplicialComplex ι) :
    L.FormanVectorField :=
  DiscreteVectorField.restrict V L

@[simp, grind =]
theorem mem_restrict_pairs (V : K.FormanVectorField)
    (L : _root_.PreAbstractSimplicialComplex ι) {p : Finset ι × Finset ι} :
    p ∈ (V.restrict L).pairs ↔ p ∈ V.pairs ∧ p.2 ∈ L := Iff.rfl

/-- Remove a single pair `(α, β)` from a discrete vector field. -/
@[expose] def sdiffSingleton (V : K.FormanVectorField) (α β : Finset ι) :
    K.FormanVectorField :=
  DiscreteVectorField.sdiffSingleton V α β

@[simp, grind =]
theorem mem_sdiffSingleton_pairs (V : K.FormanVectorField) (α β : Finset ι)
    {p : Finset ι × Finset ι} :
    p ∈ (V.sdiffSingleton α β).pairs ↔ p ∈ V.pairs ∧ p ≠ (α, β) := Iff.rfl

/-- Removing a pair yields a smaller discrete vector field. -/
theorem sdiffSingleton_le (V : K.FormanVectorField) (α β : Finset ι) :
    V.sdiffSingleton α β ≤ V := Set.sdiff_subset

/-- Two pairs in `V` with the same lower simplex are equal, so the upper partner is unique. -/
theorem pairUp_unique (V : K.FormanVectorField) {σ τ₁ τ₂ : Finset ι}
    (h₁ : (σ, τ₁) ∈ V.pairs) (h₂ : (σ, τ₂) ∈ V.pairs) : τ₁ = τ₂ :=
  DiscreteVectorField.snd_unique h₁ h₂

/-- Two pairs in `V` with the same upper simplex are equal, so the lower partner is unique. -/
theorem pairDown_unique (V : K.FormanVectorField) {α₁ α₂ σ : Finset ι}
    (h₁ : (α₁, σ) ∈ V.pairs) (h₂ : (α₂, σ) ∈ V.pairs) : α₁ = α₂ :=
  DiscreteVectorField.fst_unique h₁ h₂

/-- If two pairs share the same upper simplex, their lower simplices agree. -/
theorem pairUp_inj (V : K.FormanVectorField) {σ₁ σ₂ τ : Finset ι}
    (h₁ : (σ₁, τ) ∈ V.pairs) (h₂ : (σ₂, τ) ∈ V.pairs) : σ₁ = σ₂ :=
  DiscreteVectorField.fst_unique h₁ h₂

/-- A simplex cannot appear as both an upper simplex and a lower simplex in `V`. -/
theorem not_paired_both (V : K.FormanVectorField) {α σ τ : Finset ι}
    (h₁ : (α, σ) ∈ V.pairs) (h₂ : (σ, τ) ∈ V.pairs) : False :=
  DiscreteVectorField.fst_ne_snd_of_mem h₂ h₁ rfl

end Basic

section Partition

variable {K : _root_.PreAbstractSimplicialComplex ι} (V : K.FormanVectorField)

/-- A face `σ ∈ K` is **critical** for `V` if either it appears in no pair of `V` or it is
paired with the empty set via `(∅, σ) ∈ V.pairs`. -/
@[expose] def IsCritical (σ : Finset ι) : Prop :=
  σ ∈ K ∧ ((∀ α β, (α, β) ∈ V.pairs → σ ≠ α ∧ σ ≠ β) ∨ (∅, σ) ∈ V.pairs)

/-- Definitional characterization of `FormanVectorField.IsCritical`. -/
theorem isCritical_def (σ : Finset ι) :
    V.IsCritical σ ↔
      σ ∈ K ∧ ((∀ α β, (α, β) ∈ V.pairs → σ ≠ α ∧ σ ≠ β) ∨ (∅, σ) ∈ V.pairs) := Iff.rfl

/-- Compatibility bridge between `FormanVectorField.IsCritical` and
`PreAbstractSimplicialComplex.DiscreteVectorField.IsCritical`. -/
theorem isCritical_iff_discreteVectorField (σ : Finset ι) :
    V.IsCritical σ ↔ DiscreteVectorField.IsCritical V σ :=
  DiscreteVectorField.isCritical_iff_forall_ne.symm

/-- A face `σ ∈ K` is **up-paired** for `V` if it is the lower face of some pair `(σ, τ) ∈ V`. -/
@[expose] def IsUpPaired (σ : Finset ι) : Prop := σ ∈ K ∧ ∃ τ, (σ, τ) ∈ V.pairs

/-- Definitional characterization of `FormanVectorField.IsUpPaired`. -/
theorem isUpPaired_def (σ : Finset ι) :
    V.IsUpPaired σ ↔ σ ∈ K ∧ ∃ τ, (σ, τ) ∈ V.pairs := Iff.rfl

/-- A face `σ ∈ K` is **down-paired** for `V` if it is the upper face of some pair `(α, σ) ∈ V`
with `α` nonempty. -/
@[expose] def IsDownPaired (σ : Finset ι) : Prop := σ ∈ K ∧ ∃ α, α.Nonempty ∧ (α, σ) ∈ V.pairs

/-- Definitional characterization of `FormanVectorField.IsDownPaired`. -/
theorem isDownPaired_def (σ : Finset ι) :
    V.IsDownPaired σ ↔ σ ∈ K ∧ ∃ α, α.Nonempty ∧ (α, σ) ∈ V.pairs := Iff.rfl

/-- The set of critical faces of `V`. -/
@[expose] def critSet : Set (Finset ι) := {σ | V.IsCritical σ}

/-- The set of up-paired faces of `V`. -/
@[expose] def upSet : Set (Finset ι) := {σ | V.IsUpPaired σ}

/-- The set of down-paired faces of `V`. -/
@[expose] def downSet : Set (Finset ι) := {σ | V.IsDownPaired σ}

@[simp, grind =] theorem mem_critSet {σ : Finset ι} : σ ∈ V.critSet ↔ V.IsCritical σ := Iff.rfl

@[simp, grind =] theorem mem_upSet {σ : Finset ι} : σ ∈ V.upSet ↔ V.IsUpPaired σ := Iff.rfl

@[simp, grind =] theorem mem_downSet {σ : Finset ι} : σ ∈ V.downSet ↔ V.IsDownPaired σ := Iff.rfl

/-- Any face paired with `∅` has cardinality `1` and is critical. -/
theorem isCritical_card_one_of_empty_mem {σ : Finset ι} (h : (∅, σ) ∈ V.pairs) :
    V.IsCritical σ ∧ σ.card = 1 :=
  ⟨⟨V.upper_mem h, Or.inr h⟩, by simpa using (V.card_add_one_of_mem h).symm⟩

/-- Every face of `K` is critical, up-paired, or down-paired. -/
theorem isCritical_or_isUpPaired_or_isDownPaired {σ : Finset ι} (hσ : σ ∈ K) :
    V.IsCritical σ ∨ V.IsUpPaired σ ∨ V.IsDownPaired σ := by
  by_cases hup : ∃ τ, (σ, τ) ∈ V.pairs
  · exact Or.inr (Or.inl ⟨hσ, hup⟩)
  · by_cases hdown : ∃ α, (α, σ) ∈ V.pairs
    · obtain ⟨α, hα⟩ := hdown
      by_cases hne : α.Nonempty
      · exact Or.inr (Or.inr ⟨hσ, α, hne, hα⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact Or.inl ⟨hσ, Or.inr hα⟩
    · refine Or.inl ⟨hσ, Or.inl fun α β hmem => ⟨?_, ?_⟩⟩
      · rintro rfl; exact hup ⟨β, hmem⟩
      · rintro rfl; exact hdown ⟨α, hmem⟩

/-- A critical face is not up-paired. -/
theorem not_isUpPaired_of_isCritical {σ : Finset ι} (hc : V.IsCritical σ) :
    ¬ V.IsUpPaired σ := by
  rintro ⟨_, τ, hστ⟩
  rcases hc.2 with hnone | hempty
  · exact (hnone σ τ hστ).1 rfl
  · exact V.not_paired_both hempty hστ

/-- A critical face is not down-paired. -/
theorem not_isDownPaired_of_isCritical {σ : Finset ι} (hc : V.IsCritical σ) :
    ¬ V.IsDownPaired σ := by
  rintro ⟨_, α, hne, hασ⟩
  rcases hc.2 with hnone | hempty
  · exact (hnone α σ hασ).2 rfl
  · exact hne.ne_empty (V.pairDown_unique hempty hασ).symm

/-- An up-paired face is not down-paired. -/
theorem not_isDownPaired_of_isUpPaired {σ : Finset ι} (hu : V.IsUpPaired σ) :
    ¬ V.IsDownPaired σ := by
  rintro ⟨_, α, _, hασ⟩; obtain ⟨_, τ, hστ⟩ := hu; exact V.not_paired_both hασ hστ

/-- An up-paired face has a unique upper partner in `V`. -/
theorem existsUnique_pairUp {σ : Finset ι} (hu : V.IsUpPaired σ) :
    ∃! τ, (σ, τ) ∈ V.pairs := by
  obtain ⟨_, τ, hστ⟩ := hu; exact ⟨τ, hστ, fun τ' hστ' => V.pairUp_unique hστ' hστ⟩

/-- A down-paired face has a unique nonempty lower partner in `V`. -/
theorem existsUnique_pairDown {σ : Finset ι} (hd : V.IsDownPaired σ) :
    ∃! α, α.Nonempty ∧ (α, σ) ∈ V.pairs := by
  obtain ⟨_, α, hne, hασ⟩ := hd
  exact ⟨α, ⟨hne, hασ⟩, fun α' ⟨_, hα'σ⟩ => V.pairDown_unique hα'σ hασ⟩

/-- Partial lookup returning the unique upper partner of an up-paired face. -/
@[expose] def pairUp (σ : Finset ι) : Option (Finset ι) := by
  classical
  exact if h : ∃ τ, (σ, τ) ∈ V.pairs then some h.choose else none

/-- Partial lookup returning the unique nonempty lower partner of a down-paired face. -/
@[expose] def pairDown (σ : Finset ι) : Option (Finset ι) := by
  classical
  exact if h : ∃ α, α.Nonempty ∧ (α, σ) ∈ V.pairs then some h.choose else none

@[simp]
theorem pairUp_eq_some_iff {σ τ : Finset ι} : V.pairUp σ = some τ ↔ (σ, τ) ∈ V.pairs := by
  classical
  unfold pairUp; split_ifs with h
  · exact ⟨(fun heq => by cases heq; exact h.choose_spec),
      (fun hmem => congrArg some (V.pairUp_unique h.choose_spec hmem))⟩
  · exact ⟨(fun heq => by cases heq), (fun hmem => (h ⟨τ, hmem⟩).elim)⟩

@[simp]
theorem pairDown_eq_some_iff {α σ : Finset ι} :
    V.pairDown σ = some α ↔ α.Nonempty ∧ (α, σ) ∈ V.pairs := by
  classical
  unfold pairDown; split_ifs with h
  · exact ⟨(fun heq => by cases heq; exact h.choose_spec),
      (fun hmem => congrArg some (V.pairDown_unique h.choose_spec.2 hmem.2))⟩
  · exact ⟨(fun heq => by cases heq), (fun hmem => (h ⟨α, hmem⟩).elim)⟩

/-- `V.pairUp` is injective on faces that have an upper partner. -/
theorem pairUp_inj_on : Set.InjOn V.pairUp V.upSet := by
  intro σ₁ h₁ σ₂ h₂ heq
  obtain ⟨_, τ₁, hmem₁⟩ := h₁
  have hsome₂ : V.pairUp σ₂ = some τ₁ := heq.symm.trans ((V.pairUp_eq_some_iff).mpr hmem₁)
  exact V.pairUp_inj hmem₁ ((V.pairUp_eq_some_iff).mp hsome₂)

/-- `V.pairDown` is injective on down-paired faces. -/
theorem pairDown_inj_on : Set.InjOn V.pairDown V.downSet := by
  intro σ₁ h₁ σ₂ h₂ heq
  obtain ⟨_, α₁, hne₁, hmem₁⟩ := h₁
  have hsome₂ : V.pairDown σ₂ = some α₁ :=
    heq.symm.trans ((V.pairDown_eq_some_iff).mpr ⟨hne₁, hmem₁⟩)
  exact V.pairUp_unique hmem₁ ((V.pairDown_eq_some_iff).mp hsome₂).2

/-- All faces of `K` are critical for `⊥`. -/
@[simp]
theorem isCritical_bot_iff {σ : Finset ι} :
    (⊥ : K.FormanVectorField).IsCritical σ ↔ σ ∈ K := by
  simp [isCritical_def]

end Partition

/-! ### 2. `V`-trajectories, co-trajectories, and gradient vector fields -/

section Trajectories

variable {K : _root_.PreAbstractSimplicialComplex ι}

/-- A **V-trajectory** of dimension `q` (on faces of cardinality `q + 1`) for a discrete vector
field `V`: an alternating sequence `β₀ ⊃ α₀ ≺ β₁ ⊃ ... ⊃ α_{r-1} ≺ β_r` where `(α_i, β_{i+1})`
are matched pairs in `V` and consecutive `q`-simplices `β_i, β_{i+1}` are distinct. -/
structure VTrajectory (V : K.FormanVectorField) (q : ℕ) where
  /-- Number of steps `r`. -/
  len : ℕ
  /-- The sequence of `q`-faces (`card = q + 1`). -/
  beta : Fin (len + 1) → Finset ι
  /-- The intermediate `(q - 1)`-faces (`card = q`). -/
  alpha : Fin len → Finset ι
  /-- Each `beta i` is a face of `K` with `q + 1` vertices. -/
  beta_mem : ∀ i : Fin (len + 1), beta i ∈ K ∧ (beta i).card = q + 1
  /-- Each `alpha i` is a face of `K` with `q` vertices. -/
  alpha_mem : ∀ i : Fin len, alpha i ∈ K ∧ (alpha i).card = q
  /-- Each step pairs `alpha i` up to `beta i.succ`. -/
  paired : ∀ i : Fin len, (alpha i, beta (Fin.succ i)) ∈ V.pairs
  /-- Each `alpha i` is a proper face of `beta i.castSucc`. -/
  facet : ∀ i : Fin len, alpha i ⊂ beta (Fin.castSucc i)
  /-- Consecutive `q`-faces along the trajectory are distinct. -/
  ne_step : ∀ i : Fin len, beta (Fin.castSucc i) ≠ beta (Fin.succ i)

namespace VTrajectory

variable {V : K.FormanVectorField} {q : ℕ}

/-- The initial `q`-face of a `V`-trajectory. -/
@[expose] def init (P : V.VTrajectory q) : Finset ι := P.beta 0

/-- The terminal `q`-face of a `V`-trajectory. -/
@[expose] def term (P : V.VTrajectory q) : Finset ι := P.beta (Fin.last P.len)

theorem init_def (P : V.VTrajectory q) : P.init = P.beta 0 := rfl

theorem term_def (P : V.VTrajectory q) : P.term = P.beta (Fin.last P.len) := rfl

/-- Extensionality for `V`-trajectories: equal length and `beta` sequence suffice since `alpha` is
uniquely determined by `paired`. -/
theorem ext {P₁ P₂ : V.VTrajectory q} (hlen : P₁.len = P₂.len)
    (hbeta : ∀ i : Fin (P₁.len + 1), P₁.beta i = P₂.beta (i.cast (by rw [hlen]))) :
    P₁ = P₂ := by
  cases P₁ with | mk l₁ b₁ a₁ _ _ p₁ _ _ =>
  cases P₂ with | mk l₂ b₂ a₂ _ _ p₂ _ _ =>
  dsimp at hlen; subst hlen
  have hb : b₁ = b₂ := funext hbeta; subst hb
  have ha : a₁ = a₂ := funext fun i => V.pairDown_unique (p₁ i) (p₂ i); subst ha; rfl

/-- The trivial `0`-step `V`-trajectory at a face `σ ∈ K` of cardinality `q + 1`. -/
@[expose] def refl (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : V.VTrajectory q where
  len := 0; beta _ := σ; alpha i := Fin.elim0 i
  beta_mem _ := ⟨hσ, hcard⟩; alpha_mem i := Fin.elim0 i
  paired i := Fin.elim0 i; facet i := Fin.elim0 i; ne_step i := Fin.elim0 i

@[simp] theorem refl_len (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).len = 0 := rfl

theorem refl_init (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).init = σ := rfl

theorem refl_term (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).term = σ := rfl

/-- A single-step `V`-trajectory `β₀ ⊃ α ≺ β₁`. -/
@[expose] def single {σ α τ : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 1)
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, τ) ∈ V.pairs)
    (hfac : α ⊂ σ) (hne : σ ≠ τ) : V.VTrajectory q where
  len := 1
  beta i := if i.val = 0 then σ else τ
  alpha _ := α
  beta_mem i := by
    rcases i with ⟨_ | n, hi⟩
    · exact ⟨hσ, hσc⟩
    · have hn : n = 0 := by omega
      subst hn
      exact ⟨V.upper_mem hpair, by simp [← V.card_add_one_of_mem hpair, hαc]⟩
  alpha_mem _ := ⟨hα, hαc⟩
  paired _ := hpair
  facet i := by
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    exact hfac
  ne_step i := by
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    exact hne

@[simp] theorem single_len {σ α τ : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 1)
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, τ) ∈ V.pairs)
    (hfac : α ⊂ σ) (hne : σ ≠ τ) : (single hσ hσc hα hαc hpair hfac hne).len = 1 := rfl

theorem single_init {σ α τ : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 1)
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, τ) ∈ V.pairs)
    (hfac : α ⊂ σ) (hne : σ ≠ τ) : (single hσ hσc hα hαc hpair hfac hne).init = σ := rfl

theorem single_term {σ α τ : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 1)
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, τ) ∈ V.pairs)
    (hfac : α ⊂ σ) (hne : σ ≠ τ) : (single hσ hσc hα hαc hpair hfac hne).term = τ := rfl

/-- For a zero-length trajectory, `init = term`. -/
theorem init_eq_term_of_len_zero {P : V.VTrajectory q} (hlen : P.len = 0) :
    P.init = P.term := by simp only [init, term]; congr 1; ext; simp [hlen]

/-- A positive-length `V`-trajectory terminates in `V.downSet`. -/
theorem term_mem_downSet_of_pos {P : V.VTrajectory q} (hlen : 0 < P.len) :
    P.term ∈ V.downSet := by
  refine ⟨(P.beta_mem _).1, P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩,
    (K.isRelLowerSet_faces (P.alpha_mem _).1).1, ?_⟩
  rw [term, show Fin.last P.len = Fin.succ ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ from
    Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)]
  exact P.paired _

/-- Concatenate two `V`-trajectories whenever `P₁.term = P₂.init`. -/
@[expose] def trans (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init) : V.VTrajectory q where
  len := P₁.len + P₂.len
  beta i := if hi : (i : ℕ) ≤ P₁.len then P₁.beta ⟨i, Nat.lt_succ_of_le hi⟩
    else P₂.beta ⟨i - P₁.len, by have := i.isLt; omega⟩
  alpha := Fin.addCases P₁.alpha P₂.alpha
  beta_mem i := by split_ifs <;> [exact P₁.beta_mem _; exact P₂.beta_mem _]
  alpha_mem i := by
    induction i using Fin.addCases with
    | left j => simp only [Fin.addCases_left]; exact P₁.alpha_mem j
    | right j => simp only [Fin.addCases_right]; exact P₂.alpha_mem j
  paired i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.addCases_left, Fin.val_castAdd, Fin.val_succ]
      split_ifs with hle
      · rw [show (⟨(j : ℕ) + 1, Nat.lt_succ_of_le hle⟩ : Fin (P₁.len + 1)) = j.succ from rfl]
        exact P₁.paired j
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.addCases_right, Fin.val_natAdd, Fin.val_succ]
      split_ifs with hle
      · omega
      · rw [show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
          Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact P₂.paired j
  facet i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.addCases_left, Fin.val_castSucc, Fin.val_castAdd]
      split_ifs with hle
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le hle⟩ : Fin (P₁.len + 1)) = j.castSucc from rfl]
        exact P₁.facet j
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.addCases_right, Fin.val_castSucc, Fin.val_natAdd]
      split_ifs with hle
      · have hj0 : (j : ℕ) = 0 := by omega
        have heq1 : P₁.beta ⟨P₁.len + (j : ℕ), Nat.lt_succ_of_le hle⟩ = P₁.term :=
          congrArg P₁.beta (Fin.ext (by simp [hj0]))
        have heq2 : P₂.init = P₂.beta j.castSucc := congrArg P₂.beta (Fin.ext (by simp [hj0]))
        rw [heq1, h, heq2]; exact P₂.facet j
      · rw [show (⟨P₁.len + (j : ℕ) - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.castSucc from
          Fin.ext (by simp only [Fin.val_castSucc]; omega)]
        exact P₂.facet j
  ne_step i := by
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt; simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_succ]
      split_ifs with h1 h2
      · rw [show (⟨(j : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (P₁.len + 1)) = j.castSucc from rfl,
          show (⟨(j : ℕ) + 1, Nat.lt_succ_of_le h2⟩ : Fin (P₁.len + 1)) = j.succ from rfl]
        exact P₁.ne_step j
      · omega
      · omega
      · omega
    | right j =>
      have := j.isLt; simp only [Fin.val_castSucc, Fin.val_natAdd, Fin.val_succ]
      split_ifs with h1 h2
      · omega
      · have hj0 : (j : ℕ) = 0 := by omega
        have heq1 : P₁.beta ⟨P₁.len + (j : ℕ), Nat.lt_succ_of_le h1⟩ = P₁.term :=
          congrArg P₁.beta (Fin.ext (by simp [hj0]))
        have heq2 : P₂.init = P₂.beta j.castSucc := congrArg P₂.beta (Fin.ext (by simp [hj0]))
        rw [heq1, h, heq2,
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact P₂.ne_step j
      · omega
      · rw [show (⟨P₁.len + (j : ℕ) - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.castSucc from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact P₂.ne_step j

@[simp] theorem trans_len (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init) :
    (P₁.trans P₂ h).len = P₁.len + P₂.len := rfl

theorem trans_init (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init) :
    (P₁.trans P₂ h).init = P₁.init := by simp [init, trans]

theorem trans_term (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init) :
    (P₁.trans P₂ h).term = P₂.term := by
  simp only [term, trans, Fin.val_last]
  split_ifs with hle
  · have h2 : P₂.len = 0 := by omega
    rw [show (⟨P₁.len + P₂.len, Nat.lt_succ_of_le hle⟩ : Fin (P₁.len + 1)) = Fin.last P₁.len from
      Fin.ext (by simp [h2])]
    exact h.trans (init_eq_term_of_len_zero h2)
  · exact congrArg P₂.beta (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Take the prefix of length `k ≤ P.len` of a `V`-trajectory. -/
@[expose] def take (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) : V.VTrajectory q where
  len := k
  beta i := P.beta ⟨i, by have := i.isLt; omega⟩
  alpha i := P.alpha ⟨i, by have := i.isLt; omega⟩
  beta_mem i := P.beta_mem _
  alpha_mem i := P.alpha_mem _
  paired i := P.paired ⟨i, by have := i.isLt; omega⟩
  facet i := P.facet ⟨i, by have := i.isLt; omega⟩
  ne_step i := P.ne_step ⟨i, by have := i.isLt; omega⟩

@[simp] theorem take_len (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.take k hk).len = k := rfl

theorem take_init (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.take k hk).init = P.init := rfl

theorem take_term (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.take k hk).term = P.beta ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

/-- Drop the first `k ≤ P.len` steps of a `V`-trajectory. -/
@[expose] def drop (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) : V.VTrajectory q where
  len := P.len - k
  beta i := P.beta ⟨k + i, by have := i.isLt; omega⟩
  alpha i := P.alpha ⟨k + i, by have := i.isLt; omega⟩
  beta_mem i := P.beta_mem _
  alpha_mem i := P.alpha_mem _
  paired i := by
    have hi := i.isLt
    have hlt : k + (i : ℕ) < P.len := by omega
    rw [show (⟨k + (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin (P.len + 1)) =
        (⟨k + (i : ℕ), hlt⟩ : Fin P.len).succ from
      Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.paired ⟨k + i, hlt⟩
  facet i := P.facet ⟨k + i, by have := i.isLt; omega⟩
  ne_step i := by
    have hi := i.isLt
    have hlt : k + (i : ℕ) < P.len := by omega
    rw [show (⟨k + (i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin (P.len + 1)) =
        (⟨k + (i : ℕ), hlt⟩ : Fin P.len).castSucc from
      Fin.ext (by simp only [Fin.val_castSucc]),
      show (⟨k + (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin (P.len + 1)) =
        (⟨k + (i : ℕ), hlt⟩ : Fin P.len).succ from
      Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.ne_step ⟨k + i, hlt⟩

@[simp] theorem drop_len (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.drop k hk).len = P.len - k := rfl

theorem drop_init (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.drop k hk).init = P.beta ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

theorem drop_term (P : V.VTrajectory q) (k : ℕ) (hk : k ≤ P.len) :
    (P.drop k hk).term = P.term := by
  simp only [term, drop]
  exact congrArg P.beta (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Extract the sub-trajectory between indices `a ≤ b ≤ P.len`. -/
@[expose] def sub (P : V.VTrajectory q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.len) :
    V.VTrajectory q :=
  (P.take b hb).drop a hab

@[simp] theorem sub_len (P : V.VTrajectory q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.len) :
    (P.sub hab hb).len = b - a := rfl

theorem sub_init (P : V.VTrajectory q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.len) :
    (P.sub hab hb).init = P.beta ⟨a, by omega⟩ := rfl

theorem sub_term (P : V.VTrajectory q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.len) :
    (P.sub hab hb).term = P.beta ⟨b, by omega⟩ := by
  unfold sub
  rw [drop_term (P.take b hb) a hab, take_term P b hb]

/-- Append one step `(α, β')` to the end of a `V`-trajectory. -/
@[expose] def snoc (P : V.VTrajectory q) {α β' : Finset ι}
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, β') ∈ V.pairs)
    (hfac : α ⊂ P.term) (hne : P.term ≠ β') : V.VTrajectory q :=
  P.trans (single (P.beta_mem _).1 (P.beta_mem _).2 hα hαc hpair hfac hne) rfl

@[simp] theorem snoc_len (P : V.VTrajectory q) {α β' : Finset ι}
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, β') ∈ V.pairs)
    (hfac : α ⊂ P.term) (hne : P.term ≠ β') :
    (P.snoc hα hαc hpair hfac hne).len = P.len + 1 := rfl

theorem snoc_init (P : V.VTrajectory q) {α β' : Finset ι}
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, β') ∈ V.pairs)
    (hfac : α ⊂ P.term) (hne : P.term ≠ β') :
    (P.snoc hα hαc hpair hfac hne).init = P.init := trans_init _ _ _

theorem snoc_term (P : V.VTrajectory q) {α β' : Finset ι}
    (hα : α ∈ K) (hαc : α.card = q) (hpair : (α, β') ∈ V.pairs)
    (hfac : α ⊂ P.term) (hne : P.term ≠ β') :
    (P.snoc hα hαc hpair hfac hne).term = β' := trans_term _ _ _

/-- Lift a `W`-trajectory along `W ≤ V`. -/
@[expose] def mapOfLe {W V : K.FormanVectorField} (hWV : W ≤ V) (P : W.VTrajectory q) :
    V.VTrajectory q where
  len := P.len; beta := P.beta; alpha := P.alpha
  beta_mem := P.beta_mem; alpha_mem := P.alpha_mem
  paired i := hWV (P.paired i); facet := P.facet; ne_step := P.ne_step

@[simp] theorem mapOfLe_len {W V : K.FormanVectorField} (hWV : W ≤ V) (P : W.VTrajectory q) :
    (P.mapOfLe hWV).len = P.len := rfl

theorem mapOfLe_init {W V : K.FormanVectorField} (hWV : W ≤ V) (P : W.VTrajectory q) :
    (P.mapOfLe hWV).init = P.init := rfl

theorem mapOfLe_term {W V : K.FormanVectorField} (hWV : W ≤ V) (P : W.VTrajectory q) :
    (P.mapOfLe hWV).term = P.term := rfl

end VTrajectory

/-- A **co-V-trajectory** of dimension `q` (on faces of cardinality `q + 1`) for a discrete vector
field `V`: an alternating sequence `β₀ ⊂ τ₀ ≻ β₁ ⊂ ... ≻ β_r` where `(β_{i+1}, τ_i)` are
matched pairs in `V` and consecutive `q`-simplices `β_i, β_{i+1}` are distinct. -/
structure CoVTrajectory (V : K.FormanVectorField) (q : ℕ) where
  /-- Number of steps `r`. -/
  len : ℕ
  /-- The sequence of `q`-faces (`card = q + 1`). -/
  beta : Fin (len + 1) → Finset ι
  /-- The intermediate `(q + 1)`-faces (`card = q + 2`). -/
  tau : Fin len → Finset ι
  /-- Each `beta i` is a face of `K` with `q + 1` vertices. -/
  beta_mem : ∀ i : Fin (len + 1), beta i ∈ K ∧ (beta i).card = q + 1
  /-- Each `tau i` is a face of `K` with `q + 2` vertices. -/
  tau_mem : ∀ i : Fin len, tau i ∈ K ∧ (tau i).card = q + 2
  /-- Each step pairs `beta i.succ` up to `tau i`. -/
  paired : ∀ i : Fin len, (beta (Fin.succ i), tau i) ∈ V.pairs
  /-- Each `beta i.castSucc` is a proper face of `tau i`. -/
  facet : ∀ i : Fin len, beta (Fin.castSucc i) ⊂ tau i
  /-- Consecutive `q`-faces along the co-trajectory are distinct. -/
  ne_step : ∀ i : Fin len, beta (Fin.castSucc i) ≠ beta (Fin.succ i)

namespace CoVTrajectory

variable {V : K.FormanVectorField} {q : ℕ}

/-- The initial `q`-face of a co-`V`-trajectory. -/
@[expose] def init (Q : V.CoVTrajectory q) : Finset ι := Q.beta 0

/-- The terminal `q`-face of a co-`V`-trajectory. -/
@[expose] def term (Q : V.CoVTrajectory q) : Finset ι := Q.beta (Fin.last Q.len)

theorem init_def (Q : V.CoVTrajectory q) : Q.init = Q.beta 0 := rfl

theorem term_def (Q : V.CoVTrajectory q) : Q.term = Q.beta (Fin.last Q.len) := rfl

/-- Extensionality for co-`V`-trajectories: equal length and `beta` sequence suffice since `tau` is
uniquely determined by `paired`. -/
theorem ext {Q₁ Q₂ : V.CoVTrajectory q} (hlen : Q₁.len = Q₂.len)
    (hbeta : ∀ i : Fin (Q₁.len + 1), Q₁.beta i = Q₂.beta (i.cast (by rw [hlen]))) :
    Q₁ = Q₂ := by
  cases Q₁ with | mk l₁ b₁ t₁ _ _ p₁ _ _ =>
  cases Q₂ with | mk l₂ b₂ t₂ _ _ p₂ _ _ =>
  dsimp at hlen; subst hlen
  have hb : b₁ = b₂ := funext hbeta; subst hb
  have ht : t₁ = t₂ := funext fun i => V.pairUp_unique (p₁ i) (p₂ i); subst ht; rfl

/-- The trivial `0`-step co-`V`-trajectory at a face `σ ∈ K` of cardinality `q + 1`. -/
@[expose] def refl (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : V.CoVTrajectory q where
  len := 0; beta _ := σ; tau i := Fin.elim0 i
  beta_mem _ := ⟨hσ, hcard⟩; tau_mem i := Fin.elim0 i
  paired i := Fin.elim0 i; facet i := Fin.elim0 i; ne_step i := Fin.elim0 i

@[simp] theorem refl_len (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).len = 0 := rfl

theorem refl_init (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).init = σ := rfl

theorem refl_term (V : K.FormanVectorField) {q : ℕ} {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = q + 1) : (refl V hσ hcard).term = σ := rfl

/-- A positive-length co-`V`-trajectory terminates in `V.upSet`. -/
theorem term_mem_upSet_of_pos {Q : V.CoVTrajectory q} (hlen : 0 < Q.len) :
    Q.term ∈ V.upSet := by
  refine ⟨(Q.beta_mem _).1, Q.tau ⟨Q.len - 1, Nat.sub_lt hlen zero_lt_one⟩, ?_⟩
  rw [term, show Fin.last Q.len = Fin.succ ⟨Q.len - 1, Nat.sub_lt hlen zero_lt_one⟩ from
    Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)]
  exact Q.paired _

/-- For a zero-length co-trajectory, `init = term`. -/
theorem init_eq_term_of_len_zero {Q : V.CoVTrajectory q} (hlen : Q.len = 0) :
    Q.init = Q.term := by simp only [init, term]; congr 1; ext; simp [hlen]

/-- Lift a co-`W`-trajectory along `W ≤ V`. -/
@[expose] def mapOfLe {W V : K.FormanVectorField} (hWV : W ≤ V) (Q : W.CoVTrajectory q) :
    V.CoVTrajectory q where
  len := Q.len; beta := Q.beta; tau := Q.tau
  beta_mem := Q.beta_mem; tau_mem := Q.tau_mem
  paired i := hWV (Q.paired i); facet := Q.facet; ne_step := Q.ne_step

end CoVTrajectory

/-- A discrete vector field is **gradient** when it admits no nontrivial closed `V`-trajectories. -/
@[expose] def IsGradient (V : K.FormanVectorField) : Prop :=
  ∀ {q : ℕ} (P : V.VTrajectory q), 0 < P.len → P.term ≠ P.init

/-- Compatibility bridge: `FormanVectorField.IsGradient V` coincides with
`PreAbstractSimplicialComplex.DiscreteVectorField.IsGradient V`. -/
theorem isGradient_iff_discreteVectorField (V : K.FormanVectorField) :
    V.IsGradient ↔ DiscreteVectorField.IsGradient V := by
  rw [DiscreteVectorField.isGradient_def]
  constructor
  · intro hgrad k γ hclosed
    rw [DiscreteVectorField.VPath.isClosed_iff] at hclosed
    let P : V.VTrajectory (γ.alpha 0).card :=
      { len := k + 1
        beta := fun i ↦ if hi : (i : ℕ) < k + 1 then γ.beta ⟨i, hi⟩ else γ.beta 0
        alpha := fun i ↦ γ.alpha i.succ
        beta_mem := fun i ↦ by
          split_ifs with hi
          · exact ⟨γ.beta_mem ⟨i, hi⟩, γ.card_beta_eq ⟨i, hi⟩⟩
          · exact ⟨γ.beta_mem 0, γ.card_beta_eq 0⟩
        alpha_mem := fun i ↦ ⟨γ.alpha_mem i.succ, γ.card_alpha_eq i.succ⟩
        paired := fun i ↦ by
          split_ifs with hi
          · have heq : γ.alpha i.succ = γ.alpha (⟨(i : ℕ) + 1, hi⟩ : Fin (k + 1)).castSucc := rfl
            rw [heq]; exact γ.paired ⟨(i : ℕ) + 1, hi⟩
          · have hlast : i.succ = Fin.last (k + 1) := Fin.ext (by
              have := i.isLt; simp only [Fin.val_succ] at hi
              simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hlast, hclosed]; exact γ.paired 0
        facet := fun i ↦ by
          have hi0 : (i.castSucc : ℕ) < k + 1 := i.isLt
          simp only [hi0, ↓reduceDIte]
          exact γ.next_ssubset i
        ne_step := fun i ↦ by
          have hi0 : (i.castSucc : ℕ) < k + 1 := i.isLt
          simp only [hi0, ↓reduceDIte]
          by_cases hi1 : (i.succ : ℕ) < k + 1
          · simp only [hi1, ↓reduceDIte]
            intro heq
            have hfst := DiscreteVectorField.fst_unique (γ.paired i)
              (heq ▸ γ.paired ⟨(i : ℕ) + 1, hi1⟩)
            exact γ.next_ne i hfst.symm
          · simp only [hi1, ↓reduceDIte]
            intro heq
            have hlast : i = Fin.last k := Fin.ext (by
              have := i.isLt; simp only [Fin.val_last, Fin.val_succ] at hi1 ⊢; omega)
            subst hlast
            have hfst := DiscreteVectorField.fst_unique (γ.paired (Fin.last k)) (heq ▸ γ.paired 0)
            have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
            exact γ.next_ne (Fin.last k) (by rw [hsucc, hclosed]; exact hfst.symm) }
    exact hgrad P (Nat.succ_pos k) (by simp [VTrajectory.term_def, VTrajectory.init_def, P])
  · intro hgrad q P hpos hclosed
    rcases P with ⟨len, beta, alpha, beta_mem, alpha_mem, paired, facet, ne_step⟩
    cases len with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ k =>
      have hcl : beta (Fin.last (k + 1)) = beta 0 := hclosed
      let γ : V.VPath k :=
        { alpha := fun i ↦ if hi : (i : ℕ) < k + 1 then alpha ⟨i, hi⟩ else alpha 0
          beta := fun i ↦ beta i.succ
          paired := fun i ↦ by
            have hi0 : (i.castSucc : ℕ) < k + 1 := i.isLt
            simp only [hi0, ↓reduceDIte]; exact paired i
          next_ssubset := fun i ↦ by
            split_ifs with hi
            · exact facet ⟨(i : ℕ) + 1, hi⟩
            · rw [show i.succ = Fin.last (k + 1) from Fin.ext (by
                have := i.isLt; simp only [Fin.val_succ] at hi
                simp only [Fin.val_succ, Fin.val_last]; omega), hcl]
              exact facet 0
          next_card := fun i ↦ by
            have hi0 : (i.castSucc : ℕ) < k + 1 := i.isLt
            simp only [hi0, ↓reduceDIte]
            split_ifs with hi1
            · exact (alpha_mem _).2.trans (alpha_mem _).2.symm
            · exact (alpha_mem _).2.trans (alpha_mem _).2.symm
          next_ne := fun i ↦ by
            have hi0 : (i.castSucc : ℕ) < k + 1 := i.isLt
            simp only [hi0, ↓reduceDIte]
            by_cases hi1 : (i.succ : ℕ) < k + 1
            · simp only [hi1, ↓reduceDIte]
              intro heq
              have hsnd := DiscreteVectorField.snd_unique
                (paired ⟨(i : ℕ) + 1, hi1⟩) (heq ▸ paired i)
              exact ne_step ⟨(i : ℕ) + 1, hi1⟩ hsnd.symm
            · simp only [hi1, ↓reduceDIte]
              intro heq
              have hsnd := DiscreteVectorField.snd_unique (paired 0) (heq ▸ paired i)
              have hlast : i.succ = Fin.last (k + 1) := Fin.ext (by
                have := i.isLt; simp only [Fin.val_succ] at hi1
                simp only [Fin.val_succ, Fin.val_last]; omega)
              rw [hlast, hcl] at hsnd
              exact ne_step 0 hsnd.symm }
      exact hgrad k γ (by simp [DiscreteVectorField.VPath.isClosed_iff, γ])

/-- The empty discrete vector field is gradient. -/
theorem isGradient_bot (K : _root_.PreAbstractSimplicialComplex ι) :
    (⊥ : K.FormanVectorField).IsGradient := fun P hlen _ => (P.paired ⟨0, hlen⟩).elim

namespace IsGradient

variable {W V : K.FormanVectorField}

/-- A sub-field of a gradient discrete vector field is gradient. -/
theorem mono (hWV : W ≤ V) (hV : V.IsGradient) : W.IsGradient :=
  fun P hlen hclosed => hV (P.mapOfLe hWV) hlen hclosed

/-- Removing a pair from a gradient vector field preserves the gradient property. -/
theorem sdiffSingleton (hV : V.IsGradient) (α β : Finset ι) :
    (V.sdiffSingleton α β).IsGradient := hV.mono (V.sdiffSingleton_le α β)

/-- Along any `V`-trajectory of a gradient field, the sequence `P.beta` is injective. -/
theorem beta_injective (hV : V.IsGradient) {q : ℕ} (P : V.VTrajectory q) :
    Function.Injective P.beta := by
  have aux : ∀ i j : Fin (P.len + 1), (i : ℕ) ≤ (j : ℕ) → P.beta i = P.beta j → i = j := by
    intro i j hle hij
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Fin.ext heq
    · exfalso
      let Psub := P.sub hle (Nat.le_of_lt_succ j.isLt)
      have hpos : 0 < Psub.len := Nat.sub_pos_of_lt hlt
      have hterm : Psub.term = P.beta j := by
        simpa only [Psub] using VTrajectory.sub_term P hle (Nat.le_of_lt_succ j.isLt)
      have hinit : Psub.init =
          P.beta ⟨(i : ℕ), Nat.lt_succ_of_le (hle.trans (Nat.le_of_lt_succ j.isLt))⟩ := by
        simpa only [Psub] using VTrajectory.sub_init P hle (Nat.le_of_lt_succ j.isLt)
      have hinit' : Psub.init = P.beta i := hinit.trans (congrArg P.beta (Fin.ext rfl))
      exact hV Psub hpos (hterm.trans (hij.symm.trans hinit'.symm))
  intro i j hij
  rcases Nat.le_total (i : ℕ) (j : ℕ) with hle | hle
  · exact aux i j hle hij
  · exact (aux j i hle hij.symm).symm

/-- In a gradient vector field, if `(α, β) ∈ V.pairs` with `α ∈ K`, then any `V`-trajectory
starting at `β` whose terminal face properly contains `α` must be trivial. -/
theorem len_eq_zero_of_init_eq_of_ssubset_term (hV : V.IsGradient) {q : ℕ}
    {α β : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    {P : V.VTrajectory q} (hinit : P.init = β) (hfac : α ⊂ P.term) : P.len = 0 := by
  by_contra hlen
  have hpos : 0 < P.len := Nat.pos_of_ne_zero hlen
  by_cases hterm : P.term = β
  · exact hV P hpos (hterm.trans hinit.symm)
  · have hαc : α.card = q := by
      have h1 := V.card_add_one_of_mem hpair; have h2 := (P.beta_mem 0).2
      rw [← P.init_def, hinit] at h2; omega
    let P' := P.snoc hα hαc hpair hfac hterm
    exact hV P' (Nat.succ_pos P.len)
      ((VTrajectory.snoc_term P hα hαc hpair hfac hterm).trans
        (hinit.symm.trans (VTrajectory.snoc_init P hα hαc hpair hfac hterm).symm))

/-- In a gradient vector field, a `V`-trajectory starting at `β` never traverses `(α, β)`. -/
theorem not_paired_of_init_eq (hV : V.IsGradient) {q : ℕ} {α β : Finset ι}
    (_hpair : (α, β) ∈ V.pairs) {P : V.VTrajectory q} (hinit : P.init = β) :
    ∀ i : Fin P.len, (P.alpha i, P.beta i.succ) ≠ (α, β) := by
  intro i heq
  exact hV (P.take (i + 1) (Nat.succ_le_of_lt i.isLt)) (Nat.succ_pos i) (by
    rw [VTrajectory.take_term, VTrajectory.take_init, hinit]
    exact congrArg Prod.snd heq)

/-- Lift any `V`-trajectory starting at `β` to a `(V.sdiffSingleton α β)`-trajectory when `V` is
gradient and `(α, β) ∈ V.pairs`. -/
@[expose] def liftSdiffSingletonOfInit (hV : V.IsGradient) {q : ℕ} {α β : Finset ι}
    (hpair : (α, β) ∈ V.pairs) (P : V.VTrajectory q) (hinit : P.init = β) :
    (V.sdiffSingleton α β).VTrajectory q where
  len := P.len; beta := P.beta; alpha := P.alpha
  beta_mem := P.beta_mem; alpha_mem := P.alpha_mem
  paired i := ⟨P.paired i, hV.not_paired_of_init_eq hpair hinit i⟩
  facet := P.facet; ne_step := P.ne_step

end IsGradient

end Trajectories

/-! ### 3. Forman gradient collapse and simplicial collapse equivalence -/

section FormanCollapse

variable {K L : _root_.PreAbstractSimplicialComplex ι}

/-- A discrete vector field `V` on `K` **Forman-collapses** `K` to `L` when `V` is gradient and its
critical simplices are precisely the faces of `L`. -/
@[expose] def FormanCollapsesTo (V : K.FormanVectorField)
    (L : _root_.PreAbstractSimplicialComplex ι) : Prop :=
  V.IsGradient ∧ ∀ σ, V.IsCritical σ ↔ σ ∈ L

/-- Definitional characterization of `FormanVectorField.FormanCollapsesTo`. -/
theorem formanCollapsesTo_iff {V : K.FormanVectorField} :
    V.FormanCollapsesTo L ↔ V.IsGradient ∧ ∀ σ, V.IsCritical σ ↔ σ ∈ L := Iff.rfl

/-- If `V` Forman-collapses `K` to `L`, then `L` is a subcomplex of `K`. -/
theorem FormanCollapsesTo.le {V : K.FormanVectorField} (h : V.FormanCollapsesTo L) : L ≤ K :=
  fun _ hσ => ((h.2 _).mpr hσ).1

/-- For any gradient vector field `V` Forman-collapsing a finite complex `K` to `L`, if `V` has at
least one nonempty pair, then some nonempty pair `(α, β) ∈ V.pairs` is a free pair in `K`. -/
theorem IsGradient.exists_isFreePair {V : K.FormanVectorField} (hK : K.faces.Finite)
    (hform : V.FormanCollapsesTo L) (hne : ∃ p ∈ V.pairs, p.1.Nonempty) :
    ∃ α β, (α, β) ∈ V.pairs ∧ α.Nonempty ∧ IsFreePair K α β := by
  classical
  let Ptype := {p : Finset ι × Finset ι // p ∈ V.pairs ∧ p.1.Nonempty}
  have : Nonempty Ptype := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have : Finite Ptype := by
    refine Finite.of_injective (fun p : Ptype =>
        ((⟨p.val.1, hK.mem_toFinset.mpr (V.lower_mem_of_nonempty p.property.1 p.property.2)⟩
          : hK.toFinset),
         (⟨p.val.2, hK.mem_toFinset.mpr (V.upper_mem p.property.1)⟩ : hK.toFinset))) ?_
    intro p₁ p₂ hp; ext1
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hp))
      (congrArg Subtype.val (congrArg Prod.snd hp))
  have : Fintype Ptype := Fintype.ofFinite Ptype
  let ltRel (p₁ p₂ : Ptype) : Prop :=
    p₂.val.2.card < p₁.val.2.card ∨
      (p₁.val.2.card = p₂.val.2.card ∧
        ∃ P : V.VTrajectory (p₁.val.2.card - 1), 0 < P.len ∧ P.init = p₁.val.2 ∧ P.term = p₂.val.2)
  let leRel (p₁ p₂ : Ptype) : Prop := p₁ = p₂ ∨ ltRel p₁ p₂
  have hlt_trans : ∀ {a b c : Ptype}, ltRel a b → ltRel b c → ltRel a c := by
    rintro a b c (hab | ⟨hcab, P₁, hl₁, hi₁, ht₁⟩) (hbc | ⟨hcbc, P₂, hl₂, hi₂, ht₂⟩)
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (hcbc ▸ hab)
    · exact Or.inl (hcab ▸ hbc)
    · right; refine ⟨hcab.trans hcbc, ?_⟩
      let P₂' : V.VTrajectory (a.val.2.card - 1) :=
        { len := P₂.len, beta := P₂.beta, alpha := P₂.alpha
          beta_mem := fun i => ⟨(P₂.beta_mem i).1, by rw [(P₂.beta_mem i).2, ← hcab]⟩
          alpha_mem := fun i => ⟨(P₂.alpha_mem i).1, by rw [(P₂.alpha_mem i).2, ← hcab]⟩
          paired := P₂.paired, facet := P₂.facet, ne_step := P₂.ne_step }
      exact ⟨P₁.trans P₂' (ht₁.trans hi₂.symm), Nat.add_pos_left hl₁ _,
        (VTrajectory.trans_init _ _ _).trans hi₁, (VTrajectory.trans_term _ _ _).trans ht₂⟩
  have hlt_irrefl : ∀ a : Ptype, ¬ ltRel a a := by
    rintro a (hlt | ⟨_, P, hpos, hinit, hterm⟩)
    · exact lt_irrefl _ hlt
    · exact hform.1 P hpos (hterm.trans hinit.symm)
  have _hpo : IsPartialOrder Ptype leRel :=
    { refl := fun _ => Or.inl rfl
      trans := by
        rintro a b c (rfl | hab) (rfl | hbc)
        · exact Or.inl rfl
        · exact Or.inr hbc
        · exact Or.inr hab
        · exact Or.inr (hlt_trans hab hbc)
      antisymm := by
        rintro a b (rfl | hab) hba
        · rfl
        · rcases hba with hba | hba
          · exact hba.symm
          · exact (hlt_irrefl a (hlt_trans hab hba)).elim }
  obtain ⟨lin, hlin, hle_lin⟩ := extend_partialOrder leRel
  have hlin_min : ∃ pmin : Ptype, ∀ q : Ptype, lin pmin q := by
    have hin : ∀ (s : Finset Ptype), s.Nonempty → ∃ m ∈ s, ∀ q ∈ s, lin m q := by
      intro s
      induction s using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
      | @insert x s hxs ih =>
        intro _
        by_cases hne_s : s.Nonempty
        · obtain ⟨m, hm, hmle⟩ := ih hne_s
          rcases hlin.toTotal.total x m with hxm | hmx
          · refine ⟨x, Finset.mem_insert_self x s, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with hqx | hqs
            · rw [hqx]; exact hlin.toIsPartialOrder.toIsPreorder.toRefl.refl x
            · exact hlin.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _ hxm (hmle q hqs)
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun q hq => ?_⟩
            rcases Finset.mem_insert.mp hq with hqx | hqs
            · rw [hqx]; exact hmx
            · exact hmle q hqs
        · rw [Finset.not_nonempty_iff_eq_empty] at hne_s; subst hne_s
          exact ⟨x, Finset.mem_singleton_self x, fun q hq => by
            rw [Finset.mem_singleton.mp hq]; exact hlin.toIsPartialOrder.toIsPreorder.toRefl.refl x⟩
    obtain ⟨pmin, _, hpmin_le⟩ := hin Finset.univ Finset.univ_nonempty
    exact ⟨pmin, fun q => hpmin_le q (Finset.mem_univ q)⟩
  obtain ⟨pmin, hpmin_le⟩ := hlin_min
  have hpmin : ∀ q : Ptype, ¬ ltRel q pmin := fun q hlt => by
    have heq : q = pmin :=
      hlin.toIsPartialOrder.toAntisymm.antisymm _ _ (hle_lin _ _ (Or.inr hlt)) (hpmin_le q)
    exact hlt_irrefl q (heq ▸ hlt)
  let α := pmin.val.1; let β := pmin.val.2
  have hpair : (α, β) ∈ V.pairs := pmin.property.1
  have hαne : α.Nonempty := pmin.property.2
  have hαK : α ∈ K := V.lower_mem_of_nonempty hpair hαne
  have hβK : β ∈ K := V.upper_mem hpair
  have hβ_max : ∀ ⦃ω : Finset ι⦄, ω ∈ K → β ⊆ ω → ω = β := by
    intro ω hω hβω; by_contra hne_ω
    obtain ⟨y, hyω, hyβ⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hβω (Ne.symm hne_ω))
    let τ := insert y β
    have hτK : τ ∈ K := (K.isRelLowerSet_faces hω).2
      (Finset.insert_subset_iff.mpr ⟨hyω, hβω⟩) (Finset.insert_nonempty y β)
    have hτcard : τ.card = β.card + 1 := Finset.card_insert_of_notMem hyβ
    rcases V.isCritical_or_isUpPaired_or_isDownPaired hτK with
      hc | ⟨_, ρ, hτρ⟩ | ⟨_, β', hβ'ne, hβ'τ⟩
    · have hβL := (L.isRelLowerSet_faces ((hform.2 τ).mp hc)).2 (Finset.subset_insert y β)
        (K.isRelLowerSet_faces hβK).1
      exact V.not_isDownPaired_of_isCritical ((hform.2 β).mpr hβL) ⟨hβK, α, hαne, hpair⟩
    · have := V.card_add_one_of_mem hτρ
      exact hpmin ⟨(τ, ρ), hτρ, Finset.insert_nonempty y β⟩
        (Or.inl (show pmin.val.2.card < ρ.card by dsimp only [β] at hτcard; omega))
    · exact hpmin ⟨(β', τ), hβ'τ, hβ'ne⟩
        (Or.inl (show pmin.val.2.card < τ.card by dsimp only [β] at hτcard; omega))
  refine ⟨α, β, hpair, hαne, hαK, hβK, V.ssubset_of_mem hpair, ?_⟩
  intro ω hω hαω
  by_cases heqα : ω = α
  · exact Or.inl heqα
  by_cases heqβ : ω = β
  · exact Or.inr heqβ
  exfalso
  obtain ⟨x, hxω, hxα⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hαω (Ne.symm heqα))
  let γ := insert x α
  have hγK : γ ∈ K := (K.isRelLowerSet_faces hω).2
    (Finset.insert_subset_iff.mpr ⟨hxω, hαω⟩) (Finset.insert_nonempty x α)
  have hγcard : γ.card = β.card := by
    rw [Finset.card_insert_of_notMem hxα, V.card_add_one_of_mem hpair]
  have hγneβ : γ ≠ β := fun heq =>
    heqβ (hβ_max hω (heq ▸ Finset.insert_subset_iff.mpr ⟨hxω, hαω⟩))
  rcases V.isCritical_or_isUpPaired_or_isDownPaired hγK with
    hc | ⟨_, τ, hγτ⟩ | ⟨_, α', hα'ne, hα'γ⟩
  · have hαL := (L.isRelLowerSet_faces ((hform.2 γ).mp hc)).2 (Finset.subset_insert x α) hαne
    exact V.not_isUpPaired_of_isCritical ((hform.2 α).mpr hαL) ⟨hαK, β, hpair⟩
  · have := V.card_add_one_of_mem hγτ
    exact hpmin ⟨(γ, τ), hγτ, Finset.insert_nonempty x α⟩
      (Or.inl (show pmin.val.2.card < τ.card by dsimp only [β] at hγcard; omega))
  · have hαcard : α.card = β.card - 1 := by
      have := V.card_add_one_of_mem hpair; omega
    have hβpos : 0 < β.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hβK).1
    have hqα : α.card = γ.card - 1 := by rw [hγcard, hαcard]
    have hqγ : γ.card = (γ.card - 1) + 1 := by rw [hγcard]; omega
    let Pstep : V.VTrajectory (γ.card - 1) :=
      VTrajectory.single hγK hqγ hαK hqα hpair (Finset.ssubset_insert hxα) hγneβ
    exact hpmin ⟨(α', γ), hα'γ, hα'ne⟩
      (Or.inr ⟨hγcard, Pstep, Nat.succ_pos _, rfl, rfl⟩)

end FormanCollapse

end FormanVectorField

/-- **Forman's collapse characterization**: for a finite simplicial precomplex `K` and a subcomplex
`L ≤ K`, `K` collapses to `L` if and only if there exists a gradient discrete vector field on `K`
whose critical simplices are precisely the faces of `L`. -/
theorem formanCollapsesTo_iff_collapsesTo {K L : _root_.PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (_hLK : L ≤ K) :
    (∃ V : K.FormanVectorField, V.FormanCollapsesTo L) ↔ K.CollapsesTo L := by
  classical
  constructor
  · rintro ⟨V, hform⟩
    have hmain : ∀ n : ℕ, ∀ (M : _root_.PreAbstractSimplicialComplex ι)
        (hMf : M.faces.Finite) (W : M.FormanVectorField),
        Set.ncard M.faces = n → W.FormanCollapsesTo L → M.CollapsesTo L := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hMf W hncard hWform
        by_cases hne : ∃ p ∈ W.pairs, p.1.Nonempty
        · obtain ⟨α, β, hpair, hαne, hfree⟩ :=
            FormanVectorField.IsGradient.exists_isFreePair hMf hWform hne
          let M' := deletion M α
          have hMM' : ElementaryCollapsesTo M M' := ElementaryCollapsesTo.of_isFreePair hfree rfl
          have hM'f : M'.faces.Finite := hMf.subset hMM'.le
          have hM'lt : Set.ncard M'.faces < Set.ncard M.faces := by
            refine Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hMM'.le, fun heq => ?_⟩) hMf
            have hmem : α ∈ M'.faces := heq ▸ hfree.lower_mem
            exact (mem_deletion.mp hmem).2 Subset.rfl
          let W' : M'.FormanVectorField := (W.sdiffSingleton α β).restrict M'
          have hW'pairs : ∀ {x y}, (x, y) ∈ W'.pairs ↔ (x, y) ∈ W.pairs ∧ (x, y) ≠ (α, β) := by
            intro x y
            simp only [W', FormanVectorField.mem_restrict_pairs,
              FormanVectorField.mem_sdiffSingleton_pairs]
            refine ⟨fun h => h.1, fun ⟨hmem, hne_p⟩ => ⟨⟨hmem, hne_p⟩, ?_⟩⟩
            rw [mem_deletion]
            have hd := W.disjoint_pairs hmem hpair hne_p
            exact (mem_deletion_of_isFreePair M hfree).mpr ⟨W.upper_mem hmem, hd.2.2.1, hd.2.2.2⟩
          have hW'form : W'.FormanCollapsesTo L := by
            refine ⟨fun {q} P hpos hclosed => hWform.1
              { len := P.len, beta := P.beta, alpha := P.alpha
                beta_mem := fun i => ⟨hMM'.le (P.beta_mem i).1, (P.beta_mem i).2⟩
                alpha_mem := fun i => ⟨hMM'.le (P.alpha_mem i).1, (P.alpha_mem i).2⟩
                paired := fun i => (hW'pairs.mp (P.paired i)).1
                facet := P.facet, ne_step := P.ne_step } hpos hclosed,
              fun ω => ⟨fun hc => ?_, fun hL => ?_⟩⟩
            · have hωne : ω ≠ α ∧ ω ≠ β := by
                have := (mem_deletion_of_isFreePair M hfree).mp
                  (by simpa [M', mem_deletion] using hc.1)
                exact ⟨this.2.1, this.2.2⟩
              refine (hWform.2 ω).mp ⟨hMM'.le hc.1, ?_⟩
              rcases hc.2 with hnone | hempty
              · refine Or.inl fun a b hab => ?_
                by_cases heqp : (a, b) = (α, β)
                · cases heqp; exact hωne
                · exact hnone a b (hW'pairs.mpr ⟨hab, heqp⟩)
              · exact Or.inr (hW'pairs.mp hempty).1
            · have hc := (hWform.2 ω).mpr hL
              have hωM' : ω ∈ M' := by
                change ω ∈ deletion M α; rw [mem_deletion]
                exact (mem_deletion_of_isFreePair M hfree).mpr ⟨hc.1,
                  fun h => W.not_isUpPaired_of_isCritical hc ⟨hc.1, β, h ▸ hpair⟩,
                  fun h => W.not_isDownPaired_of_isCritical hc ⟨hc.1, α, hαne, h ▸ hpair⟩⟩
              refine ⟨hωM', ?_⟩
              rcases hc.2 with hnone | hempty
              · exact Or.inl fun a b hab => hnone a b (hW'pairs.mp hab).1
              · exact Or.inr
                  (hW'pairs.mpr ⟨hempty, fun h => hαne.ne_empty (congrArg Prod.fst h).symm⟩)
          exact CollapsesTo.head hMM'
            (ih (Set.ncard M'.faces) (hncard ▸ hM'lt) M' hM'f W' rfl hW'form)
        · push Not at hne
          have heqML : M = L := SetLike.ext fun ω => by
            rw [← hWform.2 ω]
            refine ⟨fun hωM => ⟨hωM, ?_⟩, fun hc => hc.1⟩
            by_cases hdown : ∃ α, (α, ω) ∈ W.pairs
            · obtain ⟨α, hαω⟩ := hdown
              have hαe : α = ∅ := hne (α, ω) hαω
              rw [hαe] at hαω
              exact Or.inr hαω
            · refine Or.inl fun a b hab => ⟨?_, ?_⟩
              · rintro rfl
                exact (M.isRelLowerSet_faces hωM).1.ne_empty (hne (ω, b) hab)
              · rintro rfl; exact hdown ⟨a, hab⟩
          subst heqML; exact CollapsesTo.refl M
    exact hmain (Set.ncard K.faces) K hK V rfl hform
  · intro hcol
    clear hK _hLK
    suffices h : ∃ V : K.FormanVectorField,
        V.FormanCollapsesTo L ∧ ∀ p ∈ V.pairs, p.1.Nonempty from
      ⟨h.choose, h.choose_spec.1⟩
    induction hcol using CollapsesTo.trans_induction_on with
    | refl A =>
      exact ⟨⊥, ⟨FormanVectorField.isGradient_bot A,
        fun _ => FormanVectorField.isCritical_bot_iff⟩, fun _ h => h.elim⟩
    | @single A B hAB =>
      obtain ⟨σ, τ, hfree, _, hmem⟩ := hAB.exists_pair
      have hσne : σ.Nonempty := (A.isRelLowerSet_faces hfree.lower_mem).1
      let V : A.FormanVectorField := DiscreteVectorField.ofCovBy {(σ, τ)}
        (by
          rintro a b hab
          rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
          rw [hab.2]; exact hfree.upper_mem)
        (by
          rintro a b hab
          rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
          rw [hab.1]; exact PreAbstractSimplicialComplex.memAug_of_mem hfree.lower_mem)
        (by
          rintro a b hab
          rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
          rw [hab.1, hab.2]; exact hfree.covBy)
        (by
          rintro a₁ b₁ a₂ b₂ h₁ h₂ hne
          rw [Set.mem_singleton_iff] at h₁ h₂
          exact (hne (h₁.trans h₂.symm)).elim)
      refine ⟨V, ⟨fun {q} P hpos _ => ?_, fun ω => ?_⟩,
        fun p hp => by
          rw [DiscreteVectorField.ofCovBy_pairs, Set.mem_singleton_iff] at hp
          rw [hp]; exact hσne⟩
      · have h0 := P.paired ⟨0, hpos⟩
        simp only [V, DiscreteVectorField.ofCovBy_pairs, Set.mem_singleton_iff, Prod.mk.injEq] at h0
        have hfac := P.facet ⟨0, hpos⟩; rw [h0.1] at hfac
        rcases hfree.eq_lower_or_eq_upper (P.beta_mem _).1 hfac.subset with h1 | h2
        · exact hfac.ne h1.symm
        · exact P.ne_step ⟨0, hpos⟩ (h2.trans h0.2.symm)
      · rw [FormanVectorField.isCritical_def, hmem ω]
        exact ⟨fun ⟨hωA, h⟩ => h.elim (fun hn => ⟨hωA, (hn σ τ rfl).1, (hn σ τ rfl).2⟩)
            (fun he => (hσne.ne_empty (congrArg Prod.fst he).symm).elim),
          fun ⟨hωA, hωσ, hωτ⟩ => ⟨hωA, Or.inl fun a b hab => by
            simp only [V, DiscreteVectorField.ofCovBy_pairs,
              Set.mem_singleton_iff, Prod.mk.injEq] at hab
            rw [hab.1, hab.2]; exact ⟨hωσ, hωτ⟩⟩⟩
    | @trans A M B hAM hMB ihAM ihMB =>
      obtain ⟨V₁, ⟨hV₁g, hV₁c⟩, hV₁ne⟩ := ihAM
      obtain ⟨V₂, ⟨hV₂g, hV₂c⟩, hV₂ne⟩ := ihMB
      have hV₁notM : ∀ {a b}, (a, b) ∈ V₁.pairs → a ∉ M ∧ b ∉ M := fun hab =>
        ⟨fun ha => V₁.not_isUpPaired_of_isCritical ((hV₁c _).mpr ha) ⟨hAM.le ha, _, hab⟩,
         fun hb => V₁.not_isDownPaired_of_isCritical ((hV₁c _).mpr hb)
           ⟨hAM.le hb, _, hV₁ne _ hab, hab⟩⟩
      have hV₂inM : ∀ {a b}, (a, b) ∈ V₂.pairs → a ∈ M ∧ b ∈ M := fun hab =>
        ⟨V₂.lower_mem_of_nonempty hab (hV₂ne _ hab), V₂.upper_mem hab⟩
      let V : A.FormanVectorField := DiscreteVectorField.ofCovBy (V₁.pairs ∪ V₂.pairs)
        (fun _ _ h => h.elim (fun h₁ => V₁.upper_mem h₁) (fun h₂ => hAM.le (V₂.upper_mem h₂)))
        (fun _ _ h => PreAbstractSimplicialComplex.memAug_iff.mpr
          (h.elim (fun h₁ => V₁.lower_mem_or_empty h₁)
            (fun h₂ => (V₂.lower_mem_or_empty h₂).imp id fun hM => hAM.le hM)))
        (fun _ _ h => h.elim (fun h₁ => V₁.covBy h₁) (fun h₂ => V₂.covBy h₂))
        (by
          rintro a₁ b₁ a₂ b₂ (h₁ | h₁) (h₂ | h₂) hne
          · exact V₁.disjoint_pairs h₁ h₂ hne
          · have ha := hV₁notM h₁; have hb := hV₂inM h₂
            exact ⟨fun h => ha.1 (h ▸ hb.1), fun h => ha.1 (h ▸ hb.2),
              fun h => ha.2 (h ▸ hb.1), fun h => ha.2 (h ▸ hb.2)⟩
          · have ha := hV₂inM h₁; have hb := hV₁notM h₂
            exact ⟨fun h => hb.1 (h ▸ ha.1), fun h => hb.2 (h ▸ ha.1),
              fun h => hb.1 (h ▸ ha.2), fun h => hb.2 (h ▸ ha.2)⟩
          · exact V₂.disjoint_pairs h₁ h₂ hne)
      refine ⟨V, ⟨fun {q} P hpos hclosed => ?_, fun ω => ?_⟩,
        fun p hp => hp.elim (hV₁ne p) (hV₂ne p)⟩
      · by_cases hmemM : P.init ∈ M
        · have hstay : ∀ i : Fin P.len,
              (P.alpha i, P.beta i.succ) ∈ V₂.pairs ∧ P.beta i.succ ∈ M := by
            intro i
            have step : ∀ k (hk : k ≤ P.len), P.beta ⟨k, Nat.lt_succ_of_le hk⟩ ∈ M := by
              intro k; induction k with
              | zero => intro _; exact hmemM
              | succ k ihk =>
                intro hk
                have hαM : P.alpha ⟨k, hk⟩ ∈ M := (M.isRelLowerSet_faces (ihk (Nat.le_of_lt hk))).2
                  (P.facet ⟨k, hk⟩).subset (A.isRelLowerSet_faces (P.alpha_mem ⟨k, hk⟩).1).1
                rcases P.paired ⟨k, hk⟩ with h₁ | h₂
                · exact ((hV₁notM h₁).1 hαM).elim
                · exact (hV₂inM h₂).2
            have hαM : P.alpha i ∈ M := (M.isRelLowerSet_faces (step i (Nat.le_of_lt i.isLt))).2
              (P.facet i).subset (A.isRelLowerSet_faces (P.alpha_mem i).1).1
            rcases P.paired i with h₁ | h₂
            · exact ((hV₁notM h₁).1 hαM).elim
            · exact ⟨h₂, (hV₂inM h₂).2⟩
          exact hV₂g
            { len := P.len, beta := P.beta, alpha := P.alpha
              beta_mem := fun i => by
                rcases i with ⟨k, hk⟩; cases k with
                | zero => exact ⟨hmemM, (P.beta_mem 0).2⟩
                | succ k => exact ⟨(hstay ⟨k, by omega⟩).2, (P.beta_mem _).2⟩
              alpha_mem := fun i => ⟨(hV₂inM (hstay i).1).1, (P.alpha_mem i).2⟩
              paired := fun i => (hstay i).1, facet := P.facet, ne_step := P.ne_step } hpos hclosed
        · have hnotV₂ : ∀ i : Fin P.len, (P.alpha i, P.beta i.succ) ∈ V₁.pairs := by
            intro i; by_contra hnot
            have h₂ : (P.alpha i, P.beta i.succ) ∈ V₂.pairs :=
              (P.paired i).elim (fun h₁ => (hnot h₁).elim) id
            have hstay : ∀ k (hk : (i : ℕ) + 1 + k ≤ P.len),
                P.beta ⟨(i : ℕ) + 1 + k, Nat.lt_succ_of_le hk⟩ ∈ M := by
              intro k; induction k with
              | zero => intro _; exact (hV₂inM h₂).2
              | succ k ihk =>
                intro hk
                have hlt : (i : ℕ) + 1 + k < P.len := Nat.lt_of_succ_le hk
                have hαM : P.alpha ⟨(i : ℕ) + 1 + k, hlt⟩ ∈ M :=
                  (M.isRelLowerSet_faces (ihk (Nat.le_of_lt hk))).2 (P.facet _).subset
                    (A.isRelLowerSet_faces (P.alpha_mem _).1).1
                rcases P.paired ⟨(i : ℕ) + 1 + k, hlt⟩ with h₁ | h₂'
                · exact ((hV₁notM h₁).1 hαM).elim
                · exact (hV₂inM h₂').2
            have hle : (i : ℕ) + 1 ≤ P.len := i.isLt
            have heq := hstay (P.len - ((i : ℕ) + 1)) (by omega)
            rw [show (⟨(i : ℕ) + 1 + (P.len - ((i : ℕ) + 1)), by omega⟩ : Fin (P.len + 1)) =
                Fin.last P.len from Fin.ext (by simp only [Fin.val_last]; omega)] at heq
            exact hmemM (hclosed ▸ heq)
          exact hV₁g
            { len := P.len, beta := P.beta, alpha := P.alpha
              beta_mem := P.beta_mem, alpha_mem := P.alpha_mem
              paired := hnotV₂, facet := P.facet, ne_step := P.ne_step } hpos hclosed
      · rw [← hV₂c ω]; constructor
        · intro hc
          have hωM : ω ∈ M := by
            rw [← hV₁c ω]; refine ⟨hc.1, ?_⟩
            rcases hc.2 with hnone | hempty
            · exact Or.inl fun a b hab => hnone a b (Or.inl hab)
            · exact Or.inr (hempty.elim id fun h₂ => (Finset.not_nonempty_empty (hV₂ne _ h₂)).elim)
          refine ⟨hωM, ?_⟩
          rcases hc.2 with hnone | hempty
          · exact Or.inl fun a b hab => hnone a b (Or.inr hab)
          · exact Or.inr (hempty.elim (fun h₁ => (Finset.not_nonempty_empty (hV₁ne _ h₁)).elim) id)
        · intro hc; refine ⟨hAM.le hc.1, ?_⟩
          rcases hc.2 with hnone | hempty
          · refine Or.inl fun a b hab => hab.elim (fun h₁ => ?_) (fun h₂ => hnone a b h₂)
            exact ⟨fun h => (hV₁notM h₁).1 (h ▸ hc.1), fun h => (hV₁notM h₁).2 (h ▸ hc.1)⟩
          · exact (Finset.not_nonempty_empty (hV₂ne _ hempty)).elim

/-- A finite simplicial precomplex is collapsible iff it admits a gradient discrete vector field
whose only critical face is a single vertex `{v}`. -/
theorem collapsible_iff_exists_formanVectorField {K : _root_.PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    K.Collapsible ↔
      ∃ (V : K.FormanVectorField) (v : ι), V.IsGradient ∧ ∀ σ, V.IsCritical σ ↔ σ = {v} := by
  constructor
  · intro h; obtain ⟨v, hv⟩ := collapsible_iff.mp h
    obtain ⟨V, hgrad, hcrit⟩ := (formanCollapsesTo_iff_collapsesTo hK hv.le).mpr hv
    exact ⟨V, v, hgrad, fun σ => by simpa [mem_point] using hcrit σ⟩
  · rintro ⟨V, v, hgrad, hcrit⟩
    have hle : point v ≤ K := point_le_iff.mpr ((hcrit {v}).mpr rfl).1
    rw [collapsible_iff]
    exact ⟨v, (formanCollapsesTo_iff_collapsesTo hK hle).mp
      ⟨V, hgrad, fun σ => by simpa [mem_point] using hcrit σ⟩⟩

/-- Equivalent uniqueness form of the gradient-field characterization of collapsibility: `K` is
collapsible iff it admits a gradient vector field with a unique critical face, and that face is a
`0`-simplex. -/
theorem collapsible_iff_exists_formanVectorField_unique
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.Collapsible ↔
      ∃ V : K.FormanVectorField,
        V.IsGradient ∧ (∃! σ, V.IsCritical σ) ∧ ∀ σ, V.IsCritical σ → σ.card = 1 := by
  rw [collapsible_iff_exists_formanVectorField hK]
  constructor
  · rintro ⟨V, v, hgrad, hcrit⟩
    exact ⟨V, hgrad, ⟨{v}, (hcrit {v}).mpr rfl, fun τ hτ => (hcrit τ).mp hτ⟩,
      fun σ hσ => by rw [(hcrit σ).mp hσ, Finset.card_singleton]⟩
  · rintro ⟨V, hgrad, ⟨σ, hσ, huniq⟩, hcard⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard σ hσ)
    exact ⟨V, v, hgrad, fun τ => ⟨fun hτ => huniq τ hτ, fun h => h ▸ hσ⟩⟩

/-! ### 4. Concrete witness on a finite complex -/

section Examples

/-- Non-vacuity witness: the standard `1`-simplex on `Fin 2` admits a gradient discrete vector
field collapsing it to `{0}`. -/
theorem exists_gradient_formanVectorField_fin_two :
    ∃ V :
        (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex.FormanVectorField,
      V.IsGradient ∧ V.FormanCollapsesTo (PreAbstractSimplicialComplex.point (0 : Fin 2)) := by
  let K := (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
  let V : K.FormanVectorField := DiscreteVectorField.ofCovBy {({1}, {0, 1})}
    (by
      rintro a b hab
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
      rw [hab.2]; exact Finset.insert_nonempty _ _)
    (by
      rintro a b hab
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
      rw [hab.1]; exact PreAbstractSimplicialComplex.memAug_of_mem (Finset.singleton_nonempty _))
    (by
      rintro a b hab
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hab
      rw [hab.1, hab.2]
      refine ⟨by decide, fun c hac hcb => ?_⟩
      have h1 : ({1} : Finset (Fin 2)).card = 1 := by decide
      have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      have hc1 := Finset.card_lt_card hac
      have hc2 := Finset.card_lt_card hcb
      omega)
    (by
      rintro a₁ b₁ a₂ b₂ h₁ h₂ hne
      rw [Set.mem_singleton_iff] at h₁ h₂
      exact (hne (h₁.trans h₂.symm)).elim)
  have hgrad : V.IsGradient := by
    intro q P hpos _
    have h0 := P.paired ⟨0, hpos⟩
    simp only [V, DiscreteVectorField.ofCovBy_pairs, Set.mem_singleton_iff, Prod.mk.injEq] at h0
    have hq : q = 1 := by
      have ha := (P.alpha_mem ⟨0, hpos⟩).2; rw [h0.1] at ha; simpa using ha.symm
    subst hq
    have hb0_eq : P.beta (⟨0, hpos⟩ : Fin P.len).castSucc = ({0, 1} : Finset (Fin 2)) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [(P.beta_mem _).2]; decide)
    exact P.ne_step ⟨0, hpos⟩ (hb0_eq.trans h0.2.symm)
  refine ⟨V, hgrad, hgrad, fun σ => ?_⟩
  simp only [FormanVectorField.isCritical_def, mem_point]
  constructor
  · rintro ⟨hσK, hnone | hempty⟩
    · have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσK).1
      have h01 : σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨k, hk⟩ => by
          by_cases hk0 : k = 0
          · exact Or.inl (Fin.ext hk0)
          · exact Or.inr (Fin.ext (by simp only [Fin.val_one]; omega))
        by_cases h0 : (0 : Fin 2) ∈ σ <;> by_cases h1 : (1 : Fin 2) ∈ σ
        · right; right; ext x; rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
        · left; ext x; rw [Finset.mem_singleton]
          rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
        · right; left; ext x; rw [Finset.mem_singleton]
          rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
        · exfalso; obtain ⟨x, hx⟩ := hσne
          rcases hfin2 x with rfl | rfl <;> contradiction
      rcases h01 with rfl | rfl | rfl
      · rfl
      · exact ((hnone {1} {0, 1} rfl).1 rfl).elim
      · exact ((hnone {1} {0, 1} rfl).2 rfl).elim
    · simp only [V, DiscreteVectorField.ofCovBy_pairs, Set.mem_singleton_iff,
        Prod.mk.injEq] at hempty
      exact absurd hempty.1 (by decide)
  · rintro rfl
    refine ⟨Finset.singleton_nonempty _, Or.inl fun a b hab => ?_⟩
    simp only [V, DiscreteVectorField.ofCovBy_pairs, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]; exact ⟨by decide, by decide⟩

end Examples

end PreAbstractSimplicialComplex
