module

public import TauCeti.Order.Lattice.Submodular
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partial Realizations, Conditional Marginal Utilities, and Adaptive Submodularity

This module develops the foundational framework of adaptive submodular optimization over finite
ground sets with stochastic item outcomes:

* **Partial realizations (`AdaptiveSubmodular.PartialRealization`)**: observed domain-value pairs
  `(dom, val)` with their sigma-type equivalence `PartialRealization.equivSigma`, finite-type
  instance, consistency relation `PartialRealization.ConsistentWith` against full realizations
  `φ : E → O`, sub-realization `PartialOrder` and `OrderBot`, restriction constructor
  `PartialRealization.ofRestrict`, single-item observation extension `PartialRealization.extend`,
  and union join `PartialRealization.joinConsistent` of mutually consistent sub-realizations.
* **Consistency probabilities and conditional expected marginal utilities**: prior consistency mass
  `AdaptiveSubmodular.probConsistent`, total-law identity
  `AdaptiveSubmodular.sum_probConsistent_extend`, prior singleton and empty-set expectations
  `AdaptiveSubmodular.singletonExpected` and `AdaptiveSubmodular.emptyExpected`, conditional
  expected marginal utility `AdaptiveSubmodular.condMarginal`, unconditional division-free identity
  `AdaptiveSubmodular.probConsistent_mul_condMarginal`, and evaluations at observed items, `⊥`, and
  Dirac point-mass priors `PMF.pure`.
* **Adaptive versus pointwise monotonicity and submodularity**:
  `AdaptiveSubmodular.IsAdaptiveSubmodular`, `AdaptiveSubmodular.IsAdaptiveMonotone`,
  `AdaptiveSubmodular.IsPointwiseMonotone`, `AdaptiveSubmodular.IsPointwiseSubmodular`,
  pointwise-to-adaptive monotonicity (`IsPointwiseMonotone.isAdaptiveMonotone`,
  `isAdaptiveMonotone_of_forall_monotone`), deterministic equivalences under `PMF.pure`
  (`isAdaptiveMonotone_pure_iff`, `isAdaptiveSubmodular_pure_iff`), singleton prior upper bounds
  (`IsAdaptiveSubmodular.condMarginal_le_singletonExpected`,
  `IsAdaptiveSubmodular.condMarginal_le_singletonExpected_of_isAdaptiveMonotone`), and explicit
  two-way separation witnesses on `Fin 2` with `Bool` outcomes
  (`exists_monotone_modular_not_isAdaptiveSubmodular`,
  `exists_uniform_monotone_isAdaptiveSubmodular_not_isPointwiseSubmodular`).

All core carrier types, constructors, probability weights, conditional marginals, and structural
predicates omit `[DecidableEq E]` and `[DecidableEq O]` from their signatures so downstream policy
and greedy-approximation modules operate without decidability assumptions on ground elements or
observations.

## Main declarations

* `AdaptiveSubmodular.PartialRealization`, `AdaptiveSubmodular.PartialRealization.equivSigma`,
  `AdaptiveSubmodular.PartialRealization.ConsistentWith`,
  `AdaptiveSubmodular.PartialRealization.ofRestrict`,
  `AdaptiveSubmodular.PartialRealization.extend`,
  `AdaptiveSubmodular.PartialRealization.joinConsistent`: partial realizations, sub-realization
  order, restrictions, single-step extensions, and consistent joins.
* `AdaptiveSubmodular.probConsistent`, `AdaptiveSubmodular.sum_probConsistent_extend`,
  `AdaptiveSubmodular.singletonExpected`, `AdaptiveSubmodular.emptyExpected`,
  `AdaptiveSubmodular.condMarginal`, `AdaptiveSubmodular.probConsistent_mul_condMarginal`:
  consistency probabilities and conditional expected marginal utilities.
* `AdaptiveSubmodular.IsAdaptiveSubmodular`, `AdaptiveSubmodular.IsAdaptiveMonotone`,
  `AdaptiveSubmodular.IsPointwiseMonotone`, `AdaptiveSubmodular.IsPointwiseSubmodular`,
  `AdaptiveSubmodular.IsPointwiseMonotone.isAdaptiveMonotone`,
  `AdaptiveSubmodular.isAdaptiveMonotone_of_forall_monotone`,
  `AdaptiveSubmodular.isAdaptiveMonotone_pure_iff`,
  `AdaptiveSubmodular.isAdaptiveSubmodular_pure_iff`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.condMarginal_le_singletonExpected`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.condMarginal_le_singletonExpected_of_isAdaptiveMonotone`,
  `AdaptiveSubmodular.exists_monotone_modular_not_isAdaptiveSubmodular`,
  `AdaptiveSubmodular.exists_uniform_monotone_isAdaptiveSubmodular_not_isPointwiseSubmodular`,
  `AdaptiveSubmodular.exists_isAdaptiveSubmodular_not_isPointwiseSubmodular`,
  `AdaptiveSubmodular.exists_isPointwiseSubmodular_not_isAdaptiveSubmodular`: adaptive and pointwise
  monotonicity and submodularity, deterministic collapse under `PMF.pure`, singleton upper bounds,
  and two-way separation witnesses.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Partial realizations and the sub-realization order -/

/-- A partial realization over a ground set `E` with observation alphabet `O`, consisting of a
finite subset `dom : Finset E` of observed items and an assignment `val : dom → O` giving the
observed outcome on each element of `dom`. -/
@[ext]
structure PartialRealization (E O : Type*) where
  /-- The finite subset of ground items whose outcomes have been observed. -/
  dom : Finset E
  /-- The observed outcome assigned to each element of `dom`. -/
  val : dom → O

namespace PartialRealization

section Basic
variable {E O : Type*}

/-- Canonical equivalence between `PartialRealization E O` and the sigma type
`Σ S : Finset E, (S → O)`. -/
def equivSigma (E O : Type*) : PartialRealization E O ≃ Σ S : Finset E, (S → O) where
  toFun ψ := ⟨ψ.dom, ψ.val⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `equivSigma` extracts the pair `⟨ψ.dom, ψ.val⟩`. -/
@[simp]
theorem equivSigma_apply (ψ : PartialRealization E O) :
    equivSigma E O ψ = ⟨ψ.dom, ψ.val⟩ := rfl

/-- Evaluating `(equivSigma E O).symm` rebuilds a partial realization from a sigma pair. -/
@[simp]
theorem equivSigma_symm_apply (p : Σ S : Finset E, (S → O)) :
    (equivSigma E O).symm p = ⟨p.1, p.2⟩ := rfl

/-- Over finite ground and observation types, there are finitely many partial realizations. -/
noncomputable instance instFintype [Fintype E] [Fintype O] :
    Fintype (PartialRealization E O) := by
  classical
  exact Fintype.ofEquiv (Σ S : Finset E, (S → O)) (equivSigma E O).symm

/-- Two partial realizations with equal domains and pointwise equal values are equal. -/
theorem eq_of_dom_eq {ψ₁ ψ₂ : PartialRealization E O} (hdom : ψ₁.dom = ψ₂.dom)
    (hval : ∀ x : ψ₁.dom, ψ₁.val x = ψ₂.val ⟨x.val, hdom ▸ x.property⟩) : ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂
  dsimp only at hdom hval
  subst hdom
  congr
  funext x
  exact hval x

/-- A partial realization `ψ` is consistent with a full realization `φ : E → O` (`φ ∼ ψ`) when `φ`
agrees with `ψ.val` on every element of `ψ.dom`. -/
def ConsistentWith (ψ : PartialRealization E O) (φ : E → O) : Prop :=
  ∀ x : ψ.dom, ψ.val x = φ x.val

/-- Classical decidability of `ConsistentWith`, enabling indicator sums without
`[DecidableEq O]`. -/
noncomputable instance instDecidableConsistentWith (ψ : PartialRealization E O) (φ : E → O) :
    Decidable (ψ.ConsistentWith φ) :=
  Classical.propDecidable _

/-- Definitional formula for `ConsistentWith`. -/
theorem consistentWith_def (ψ : PartialRealization E O) (φ : E → O) :
    ψ.ConsistentWith φ = (∀ x : ψ.dom, ψ.val x = φ x.val) := rfl

/-- Subtype quantifier characterization of `ConsistentWith`. -/
@[simp, grind =]
theorem consistentWith_iff {ψ : PartialRealization E O} {φ : E → O} :
    ψ.ConsistentWith φ ↔ ∀ x : ψ.dom, ψ.val x = φ x.val := Iff.rfl

/-- Elementwise membership characterization of `ConsistentWith`. -/
theorem consistentWith_iff_forall_mem {ψ : PartialRealization E O} {φ : E → O} :
    ψ.ConsistentWith φ ↔ ∀ e (he : e ∈ ψ.dom), ψ.val ⟨e, he⟩ = φ e :=
  Subtype.forall

/-- Sub-realization partial order on `PartialRealization E O`: `ψ₁ ≤ ψ₂` when `ψ₁.dom ⊆ ψ₂.dom`
and `ψ₂` agrees with `ψ₁` on `ψ₁.dom`. -/
instance instPartialOrder : PartialOrder (PartialRealization E O) where
  le ψ₁ ψ₂ := ∃ h : ψ₁.dom ⊆ ψ₂.dom, ∀ x : ψ₁.dom, ψ₁.val x = ψ₂.val ⟨x.val, h x.property⟩
  le_refl _ := ⟨Finset.Subset.rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨h₁₂, hv₁₂⟩ ⟨h₂₃, hv₂₃⟩ ↦
    ⟨h₁₂.trans h₂₃, fun x ↦ (hv₁₂ x).trans (hv₂₃ ⟨x.val, h₁₂ x.property⟩)⟩
  le_antisymm _ _ := fun ⟨h₁₂, hv₁₂⟩ ⟨h₂₁, _⟩ ↦
    eq_of_dom_eq (Finset.Subset.antisymm h₁₂ h₂₁) hv₁₂

/-- The empty partial realization `⊥` with empty observed domain `∅`. -/
instance instOrderBot : OrderBot (PartialRealization E O) where
  bot := ⟨∅, fun x ↦ False.elim (Finset.notMem_empty x.val x.property)⟩
  bot_le _ := ⟨Finset.empty_subset _, fun x ↦ False.elim (Finset.notMem_empty x.val x.property)⟩

/-- The bottom partial realization `⊥` has empty domain `∅`. -/
@[simp]
theorem dom_bot : (⊥ : PartialRealization E O).dom = ∅ := rfl

/-- Every full realization `φ : E → O` is consistent with the empty partial realization `⊥`. -/
theorem bot_consistentWith (φ : E → O) : (⊥ : PartialRealization E O).ConsistentWith φ :=
  fun x ↦ False.elim (Finset.notMem_empty x.val x.property)

/-- Characterization of the sub-realization order `ψ₁ ≤ ψ₂`. -/
theorem le_iff {ψ₁ ψ₂ : PartialRealization E O} :
    ψ₁ ≤ ψ₂ ↔ ∃ h : ψ₁.dom ⊆ ψ₂.dom, ∀ x : ψ₁.dom, ψ₁.val x = ψ₂.val ⟨x.val, h x.property⟩ :=
        Iff.rfl

/-- Domain projection `dom` is monotone with respect to the sub-realization order. -/
theorem dom_mono {ψ₁ ψ₂ : PartialRealization E O} (h : ψ₁ ≤ ψ₂) : ψ₁.dom ⊆ ψ₂.dom := h.1

/-- If `ψ₁ ≤ ψ₂` and `ψ₂.dom ⊆ ψ₁.dom`, then `ψ₁ = ψ₂`. -/
theorem eq_of_le_of_dom_subset {ψ₁ ψ₂ : PartialRealization E O} (hle : ψ₁ ≤ ψ₂)
    (hsub : ψ₂.dom ⊆ ψ₁.dom) : ψ₁ = ψ₂ :=
  le_antisymm hle ⟨hsub, fun y ↦ (hle.2 ⟨y.val, hsub y.property⟩).symm⟩

/-- Consistency with `φ` is downward-closed along the sub-realization order. -/
theorem ConsistentWith.of_le {ψ₁ ψ₂ : PartialRealization E O} {φ : E → O} (hle : ψ₁ ≤ ψ₂)
    (hφ : ψ₂.ConsistentWith φ) : ψ₁.ConsistentWith φ :=
  fun x ↦ (hle.2 x).trans (hφ ⟨x.val, hle.1 x.property⟩)

/-- Two partial realizations that are both consistent with a common full realization `φ` are
ordered whenever their domains are nested. -/
theorem le_of_dom_subset_of_consistentWith {ψ₁ ψ₂ : PartialRealization E O} {φ : E → O}
    (hsub : ψ₁.dom ⊆ ψ₂.dom) (h₁ : ψ₁.ConsistentWith φ) (h₂ : ψ₂.ConsistentWith φ) :
    ψ₁ ≤ ψ₂ :=
  ⟨hsub, fun x ↦ (h₁ x).trans (h₂ ⟨x.val, hsub x.property⟩).symm⟩

/-! ### Restriction of a full realization to a finite set -/

/-- The partial realization obtained by restricting a full realization `φ : E → O` to `S`. -/
def ofRestrict (S : Finset E) (φ : E → O) : PartialRealization E O :=
  ⟨S, fun x ↦ φ x.val⟩

/-- Definitional formula for `ofRestrict`. -/
theorem ofRestrict_def (S : Finset E) (φ : E → O) :
    ofRestrict S φ = ⟨S, fun x ↦ φ x.val⟩ := rfl

/-- The domain of `ofRestrict S φ` is `S`. -/
@[simp]
theorem dom_ofRestrict (S : Finset E) (φ : E → O) : (ofRestrict S φ).dom = S := rfl

/-- Evaluating `ofRestrict S φ` on `x : S` returns `φ x.1`. -/
@[simp]
theorem val_ofRestrict (S : Finset E) (φ : E → O) (x : (ofRestrict S φ).dom) :
    (ofRestrict S φ).val x = φ x.val := rfl

/-- Restricting any full realization `φ` to the empty set yields `⊥`. -/
@[simp]
theorem ofRestrict_empty (φ : E → O) : ofRestrict (∅ : Finset E) φ = ⊥ :=
  eq_of_le_of_dom_subset ⟨Finset.Subset.rfl, fun x ↦ False.elim
      (Finset.notMem_empty x.val x.property)⟩
    Finset.Subset.rfl

/-- Every restriction `ofRestrict S φ` is consistent with `φ` itself. -/
theorem ofRestrict_consistentWith_self (S : Finset E) (φ : E → O) :
    (ofRestrict S φ).ConsistentWith φ :=
  fun _ ↦ rfl

/-- `ofRestrict S φ₁` is consistent with `φ₂` if and only if `φ₁` and `φ₂` agree on `S`. -/
theorem ofRestrict_consistentWith_iff {S : Finset E} {φ₁ φ₂ : E → O} :
    (ofRestrict S φ₁).ConsistentWith φ₂ ↔ ∀ e ∈ S, φ₁ e = φ₂ e :=
  consistentWith_iff_forall_mem

/-- A partial realization `ψ` is bounded above by `ofRestrict S φ` if and only if `ψ.dom ⊆ S` and
`ψ` is consistent with `φ`. -/
theorem le_ofRestrict_iff {ψ : PartialRealization E O} {S : Finset E} {φ : E → O} :
    ψ ≤ ofRestrict S φ ↔ ψ.dom ⊆ S ∧ ψ.ConsistentWith φ :=
  ⟨fun ⟨hsub, hv⟩ ↦ ⟨hsub, hv⟩, fun ⟨hsub, hv⟩ ↦ ⟨hsub, hv⟩⟩

/-- Restricting a fixed realization `φ` is monotone in the subset `S`. -/
theorem ofRestrict_mono (φ : E → O) : Monotone fun S : Finset E ↦ ofRestrict S φ :=
  fun _ _ hS ↦ ⟨hS, fun _ ↦ rfl⟩

/-! ### Single-item extension and consistent joins -/

/-- Extend a partial realization `ψ` by recording outcome `o` at item `e` (overwriting at `e` if
`e` was already in `ψ.dom`). -/
noncomputable def extend (ψ : PartialRealization E O) (e : E) (o : O) :
    PartialRealization E O := by
  classical
  exact ⟨insert e ψ.dom, fun x ↦
    if hx : x.val = e then o
    else ψ.val ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩⟩

/-- Membership in `(ψ.extend e o).dom` holds iff `x = e` or `x ∈ ψ.dom`. -/
theorem mem_dom_extend_iff {ψ : PartialRealization E O} {e : E} {o : O} {x : E} :
    x ∈ (ψ.extend e o).dom ↔ x = e ∨ x ∈ ψ.dom := by
  classical
  change x ∈ insert e ψ.dom ↔ x = e ∨ x ∈ ψ.dom
  exact Finset.mem_insert

/-- With `[DecidableEq E]`, the domain of `ψ.extend e o` is `insert e ψ.dom`. -/
@[simp]
theorem dom_extend [DecidableEq E] (ψ : PartialRealization E O) (e : E) (o : O) :
    (ψ.extend e o).dom = insert e ψ.dom := by
  ext x
  rw [mem_dom_extend_iff, Finset.mem_insert]

private lemma val_extend_eq_of_eq (ψ : PartialRealization E O) (e : E) (o : O)
    (x : (ψ.extend e o).dom) (hx : x.val = e) : (ψ.extend e o).val x = o := by
  classical
  change (if h : x.val = e then o else _) = o
  simp only [hx, ↓reduceDIte]

private lemma val_extend_eq_of_ne (ψ : PartialRealization E O) (e : E) (o : O)
    (x : (ψ.extend e o).dom) (hx : x.val ≠ e) :
    (ψ.extend e o).val x = ψ.val ⟨x.val, (mem_dom_extend_iff.mp x.property).resolve_left hx⟩ := by
  classical
  change (if h : x.val = e then o else _) = _
  simp only [hx, ↓reduceDIte]

/-- Extending `ψ` at an unobserved item `e ∉ ψ.dom` yields a partial realization above `ψ`. -/
theorem le_extend_of_notMem {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (o : O) :
    ψ ≤ ψ.extend e o := by
  refine ⟨fun a ha ↦ mem_dom_extend_iff.mpr (Or.inr ha), fun x ↦ ?_⟩
  have hxne : x.val ≠ e := fun h ↦ he (h ▸ x.property)
  exact (val_extend_eq_of_ne ψ e o ⟨x.val, mem_dom_extend_iff.mpr (Or.inr x.property)⟩ hxne).symm

/-- For `e ∉ ψ.dom`, `ψ.extend e o` is consistent with `φ` if and only if `ψ` is consistent with
`φ` and `φ e = o`. -/
theorem extend_consistentWith_iff {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) {o : O}
    {φ : E → O} :
    (ψ.extend e o).ConsistentWith φ ↔ ψ.ConsistentWith φ ∧ φ e = o := by
  constructor
  · intro h
    have hψ : ψ.ConsistentWith φ := h.of_le (le_extend_of_notMem he o)
    let x₀ : (ψ.extend e o).dom := ⟨e, mem_dom_extend_iff.mpr (Or.inl rfl)⟩
    have heval : (ψ.extend e o).val x₀ = φ e := h x₀
    rw [val_extend_eq_of_eq ψ e o x₀ rfl] at heval
    exact ⟨hψ, heval.symm⟩
  · rintro ⟨hψ, hφe⟩ x
    by_cases hx : x.val = e
    · rw [val_extend_eq_of_eq ψ e o x hx, hx, hφe]
    · rw [val_extend_eq_of_ne ψ e o x hx]
      exact hψ ⟨x.val, (mem_dom_extend_iff.mp x.property).resolve_left hx⟩

/-- Extending `ofRestrict S φ` at `(e, φ e)` equals `ofRestrict (insert e S) φ`. -/
theorem extend_eq_ofRestrict [DecidableEq E] (S : Finset E) (φ : E → O) (e : E) :
    (ofRestrict S φ).extend e (φ e) = ofRestrict (insert e S) φ := by
  have hcons : ((ofRestrict S φ).extend e (φ e)).ConsistentWith φ := by
    intro x
    by_cases hx : x.val = e
    · rw [val_extend_eq_of_eq _ e (φ e) x hx, hx]
    · rw [val_extend_eq_of_ne _ e (φ e) x hx, val_ofRestrict]
  have hdom : ((ofRestrict S φ).extend e (φ e)).dom = (ofRestrict (insert e S) φ).dom := by
    rw [dom_extend, dom_ofRestrict, dom_ofRestrict]
  exact eq_of_le_of_dom_subset
    (le_of_dom_subset_of_consistentWith hdom.le hcons (ofRestrict_consistentWith_self _ φ))
    hdom.ge

/-- Join of two partial realizations `ψ₁, ψ₂` along a common witnessing full realization `φ`,
defined by restricting `φ` to `ψ₁.dom ∪ ψ₂.dom`. -/
noncomputable def joinConsistent (ψ₁ ψ₂ : PartialRealization E O) (φ : E → O) :
    PartialRealization E O :=
  ofRestrict (by classical exact ψ₁.dom ∪ ψ₂.dom) φ

/-- Membership in `(joinConsistent ψ₁ ψ₂ φ).dom` holds iff membership holds in `ψ₁.dom` or
`ψ₂.dom`. -/
theorem mem_dom_joinConsistent_iff {ψ₁ ψ₂ : PartialRealization E O} {φ : E → O} {x : E} :
    x ∈ (joinConsistent ψ₁ ψ₂ φ).dom ↔ x ∈ ψ₁.dom ∨ x ∈ ψ₂.dom := by
  classical
  change x ∈ ψ₁.dom ∪ ψ₂.dom ↔ x ∈ ψ₁.dom ∨ x ∈ ψ₂.dom
  exact Finset.mem_union

/-- With `[DecidableEq E]`, the domain of `joinConsistent ψ₁ ψ₂ φ` is `ψ₁.dom ∪ ψ₂.dom`. -/
@[simp]
theorem dom_joinConsistent [DecidableEq E] (ψ₁ ψ₂ : PartialRealization E O) (φ : E → O) :
    (joinConsistent ψ₁ ψ₂ φ).dom = ψ₁.dom ∪ ψ₂.dom := by
  ext x
  rw [mem_dom_joinConsistent_iff, Finset.mem_union]

/-- If `ψ₁` satisfies `ψ₁.ConsistentWith φ`, then `ψ₁ ≤ joinConsistent ψ₁ ψ₂ φ`. -/
theorem le_joinConsistent_left {ψ₁ ψ₂ : PartialRealization E O} {φ : E → O}
    (h₁ : ψ₁.ConsistentWith φ) : ψ₁ ≤ joinConsistent ψ₁ ψ₂ φ :=
  le_ofRestrict_iff.mpr ⟨fun _ hx ↦ (mem_dom_joinConsistent_iff (φ := φ)).mpr (Or.inl hx), h₁⟩

/-- If `ψ₂` satisfies `ψ₂.ConsistentWith φ`, then `ψ₂ ≤ joinConsistent ψ₁ ψ₂ φ`. -/
theorem le_joinConsistent_right {ψ₁ ψ₂ : PartialRealization E O} {φ : E → O}
    (h₂ : ψ₂.ConsistentWith φ) : ψ₂ ≤ joinConsistent ψ₁ ψ₂ φ :=
  le_ofRestrict_iff.mpr ⟨fun _ hx ↦ (mem_dom_joinConsistent_iff (φ := φ)).mpr (Or.inr hx), h₂⟩

/-- When `ψ₁` and `ψ₂` are both consistent with `φ`, their join `joinConsistent ψ₁ ψ₂ φ` is
consistent with `φ'` if and only if both `ψ₁` and `ψ₂` are consistent with `φ'`. -/
theorem joinConsistent_consistentWith_iff {ψ₁ ψ₂ : PartialRealization E O} {φ φ' : E → O}
    (h₁ : ψ₁.ConsistentWith φ) (h₂ : ψ₂.ConsistentWith φ) :
    (joinConsistent ψ₁ ψ₂ φ).ConsistentWith φ' ↔
      ψ₁.ConsistentWith φ' ∧ ψ₂.ConsistentWith φ' := by
  refine ⟨fun h ↦ ⟨h.of_le (le_joinConsistent_left h₁), h.of_le (le_joinConsistent_right h₂)⟩, ?_⟩
  rintro ⟨h₁', h₂'⟩
  rw [consistentWith_iff_forall_mem]
  intro e he
  have hval : (joinConsistent ψ₁ ψ₂ φ).val ⟨e, he⟩ = φ e := rfl
  rw [hval]
  rcases mem_dom_joinConsistent_iff.mp he with he₁ | he₂
  · exact (h₁ ⟨e, he₁⟩).symm.trans (h₁' ⟨e, he₁⟩)
  · exact (h₂ ⟨e, he₂⟩).symm.trans (h₂' ⟨e, he₂⟩)

/-- `joinConsistent ψ₁ ψ₂ φ` is independent of the choice of witnessing realization `φ` whenever
both `ψ₁` and `ψ₂` are consistent with `φ₁` and `φ₂`. -/
theorem joinConsistent_congr {ψ₁ ψ₂ : PartialRealization E O} {φ₁ φ₂ : E → O}
    (h₁₁ : ψ₁.ConsistentWith φ₁) (h₂₁ : ψ₂.ConsistentWith φ₁)
    (h₁₂ : ψ₁.ConsistentWith φ₂) (h₂₂ : ψ₂.ConsistentWith φ₂) :
    joinConsistent ψ₁ ψ₂ φ₁ = joinConsistent ψ₁ ψ₂ φ₂ := by
  have hc₁ : (joinConsistent ψ₁ ψ₂ φ₁).ConsistentWith φ₂ :=
    (joinConsistent_consistentWith_iff h₁₁ h₂₁).mpr ⟨h₁₂, h₂₂⟩
  have hc₂ : (joinConsistent ψ₁ ψ₂ φ₂).ConsistentWith φ₂ :=
    ofRestrict_consistentWith_self _ φ₂
  exact eq_of_le_of_dom_subset (le_of_dom_subset_of_consistentWith Finset.Subset.rfl hc₁ hc₂)
    Finset.Subset.rfl

end Basic

end PartialRealization

/-! ### Consistency probability and conditional expected marginal utility -/

private lemma toReal_apply_eq_zero_iff {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ a ∉ p.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top a), PMF.mem_support_iff, not_not]

section ConditionalMarginal
variable {E O : Type*} [Fintype E] [Fintype O]

/-- The prior probability `ℙ_{Φ ∼ p}[Φ ∼ ψ]` that a random full realization drawn from `p` is
consistent with `ψ`. -/
noncomputable def probConsistent (p : PMF (E → O)) (ψ : PartialRealization E O) : ℝ := by
  classical
  exact ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal else 0

/-- Finite-sum formula for `probConsistent` when `[DecidableEq E]` is available. -/
theorem probConsistent_def [DecidableEq E] (p : PMF (E → O)) (ψ : PartialRealization E O) :
    probConsistent p ψ = ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal else 0 := by
  unfold probConsistent
  convert rfl

/-- The empty partial realization `⊥` has consistency probability `1` under every prior `p`. -/
@[simp]
theorem probConsistent_bot (p : PMF (E → O)) : probConsistent p ⊥ = 1 := by
  classical
  rw [probConsistent_def]
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PMF.sum_toReal_eq_one]

/-- Every consistency probability is nonnegative. -/
theorem probConsistent_nonneg (p : PMF (E → O)) (ψ : PartialRealization E O) :
    0 ≤ probConsistent p ψ := by
  classical
  rw [probConsistent_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Consistency probability is antitone along the sub-realization order. -/
theorem probConsistent_anti (p : PMF (E → O)) : Antitone (probConsistent p) := by
  intro ψ₁ ψ₂ hle
  classical
  rw [probConsistent_def, probConsistent_def]
  refine Finset.sum_le_sum fun φ _ ↦ ?_
  by_cases h₂ : ψ₂.ConsistentWith φ
  · have h₁ : ψ₁.ConsistentWith φ := h₂.of_le hle
    simp only [h₁, h₂, ↓reduceIte, le_rfl]
  · simp only [h₂, ↓reduceIte]
    split_ifs <;> positivity

/-- Every consistency probability is at most `1`. -/
theorem probConsistent_le_one (p : PMF (E → O)) (ψ : PartialRealization E O) :
    probConsistent p ψ ≤ 1 :=
  (probConsistent_anti p bot_le).trans_eq (probConsistent_bot p)

/-- Consistency probability `probConsistent p ψ` vanishes if and only if no realization in
`p.support` is consistent with `ψ`. -/
theorem probConsistent_eq_zero_iff {p : PMF (E → O)} {ψ : PartialRealization E O} :
    probConsistent p ψ = 0 ↔ ∀ φ ∈ p.support, ¬ ψ.ConsistentWith φ := by
  classical
  rw [probConsistent_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  constructor
  · intro h φ hφ hcons
    have hzero := h φ (Finset.mem_univ φ)
    simp only [hcons, ↓reduceIte, toReal_apply_eq_zero_iff] at hzero
    exact hzero hφ
  · intro h φ _
    by_cases hcons : ψ.ConsistentWith φ
    · simp only [hcons, ↓reduceIte, toReal_apply_eq_zero_iff]
      exact fun hφ ↦ h φ hφ hcons
    · simp only [hcons, ↓reduceIte]

/-- Consistency probability `probConsistent p ψ` is strictly positive if and only if `p.support`
contains at least one realization consistent with `ψ`. -/
theorem probConsistent_pos_iff {p : PMF (E → O)} {ψ : PartialRealization E O} :
    0 < probConsistent p ψ ↔ ∃ φ ∈ p.support, ψ.ConsistentWith φ := by
  rw [(probConsistent_nonneg p ψ).lt_iff_ne', ne_eq, probConsistent_eq_zero_iff]
  push Not
  rfl

/-- Law of total probability for single-item observation extensions: for `e ∉ ψ.dom`, summing
`probConsistent p (ψ.extend e o)` over all outcomes `o : O` recovers `probConsistent p ψ`. -/
theorem sum_probConsistent_extend (p : PMF (E → O)) {ψ : PartialRealization E O} {e : E}
    (he : e ∉ ψ.dom) :
    ∑ o : O, probConsistent p (ψ.extend e o) = probConsistent p ψ := by
  classical
  simp only [probConsistent_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [PartialRealization.extend_consistentWith_iff he]
  by_cases hψ : ψ.ConsistentWith φ
  · simp only [hψ, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [hψ, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Under a Dirac point mass `PMF.pure φ₀`, `probConsistent` equals `1` if `ψ.ConsistentWith φ₀`
and `0` otherwise. -/
@[simp]
theorem probConsistent_pure (φ₀ : E → O) (ψ : PartialRealization E O) :
    probConsistent (PMF.pure φ₀) ψ = if ψ.ConsistentWith φ₀ then 1 else 0 := by
  classical
  rw [probConsistent_def]
  have hterm : ∀ φ : E → O,
      (if ψ.ConsistentWith φ then (PMF.pure φ₀ φ).toReal else 0) =
        if φ = φ₀ then (if ψ.ConsistentWith φ₀ then 1 else 0) else 0 := by
    intro φ
    by_cases hφ : φ = φ₀
    · subst hφ; simp
    · simp [PMF.pure_apply, hφ]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Prior expected singleton utility `𝔼_{Φ ∼ p}[f {e} Φ]` of an item `e`. -/
noncomputable def singletonExpected (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E) : ℝ := by
  classical
  exact ∑ φ : E → O, (p φ).toReal * f {e} φ

/-- Finite-sum formula for `singletonExpected` when `[DecidableEq E]` is available. -/
theorem singletonExpected_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (e : E) : singletonExpected f p e = ∑ φ : E → O, (p φ).toReal * f {e} φ := by
  unfold singletonExpected
  convert rfl

/-- If `f {e} φ ≥ 0` for all `φ`, then `singletonExpected f p e ≥ 0`. -/
theorem singletonExpected_nonneg {f : Finset E → (E → O) → ℝ} (p : PMF (E → O)) (e : E)
    (hf : ∀ φ, 0 ≤ f {e} φ) : 0 ≤ singletonExpected f p e := by
  classical
  rw [singletonExpected_def]
  exact Finset.sum_nonneg fun φ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf φ)

/-- Prior expected empty-set utility `𝔼_{Φ ∼ p}[f ∅ Φ]`. -/
noncomputable def emptyExpected (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : ℝ := by
  classical
  exact ∑ φ : E → O, (p φ).toReal * f ∅ φ

/-- Finite-sum formula for `emptyExpected` when `[DecidableEq E]` is available. -/
theorem emptyExpected_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    emptyExpected f p = ∑ φ : E → O, (p φ).toReal * f ∅ φ := by
  unfold emptyExpected
  convert rfl

/-- If `f ∅ φ ≥ 0` for all `φ`, then `emptyExpected f p ≥ 0`. -/
theorem emptyExpected_nonneg {f : Finset E → (E → O) → ℝ} (p : PMF (E → O))
    (hf : ∀ φ, 0 ≤ f ∅ φ) : 0 ≤ emptyExpected f p := by
  classical
  rw [emptyExpected_def]
  exact Finset.sum_nonneg fun φ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf φ)

/-- Conditional expected marginal utility `Δ(e ∣ ψ)` of item `e` given partial realization `ψ`
under prior `p`, defaulting to `0` by real division when `probConsistent p ψ = 0`. -/
noncomputable def condMarginal (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E)
    (ψ : PartialRealization E O) : ℝ := by
  classical
  exact (∑ φ : E → O,
    if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) /
    probConsistent p ψ

/-- Finite-sum formula for `condMarginal` when `[DecidableEq E]` is available. -/
theorem condMarginal_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E)
    (ψ : PartialRealization E O) :
    condMarginal f p e ψ =
      (∑ φ : E → O,
        if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) /
      probConsistent p ψ := by
  unfold condMarginal
  convert rfl

/-- Unconditional division-free identity for `probConsistent p ψ * condMarginal f p e ψ`, holding
for every partial realization `ψ` (including when `probConsistent p ψ = 0`). -/
theorem probConsistent_mul_condMarginal [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) :
    probConsistent p ψ * condMarginal f p e ψ =
      ∑ φ : E → O,
        if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0 := by
  rw [condMarginal_def]
  by_cases h0 : probConsistent p ψ = 0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    by_cases hcons : ψ.ConsistentWith φ
    · have hnsupp : φ ∉ p.support := fun hφ ↦ probConsistent_eq_zero_iff.mp h0 φ hφ hcons
      simp only [hcons, ↓reduceIte, (toReal_apply_eq_zero_iff p φ).mpr hnsupp, zero_mul]
    · simp only [hcons, ↓reduceIte]
  · exact mul_div_cancel₀ _ h0

/-- For any already-observed item `e ∈ ψ.dom`, the conditional expected marginal utility
vanishes. -/
@[simp]
theorem condMarginal_of_mem (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {e : E}
    {ψ : PartialRealization E O} (he : e ∈ ψ.dom) :
    condMarginal f p e ψ = 0 := by
  classical
  rw [condMarginal_def]
  simp only [Finset.insert_eq_of_mem he, sub_self, mul_zero, ite_self, Finset.sum_const_zero,
    zero_div]

/-- At the empty partial realization `⊥`, `condMarginal f p e ⊥` equals
`singletonExpected f p e - emptyExpected f p`. -/
@[simp]
theorem condMarginal_bot (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E) :
    condMarginal f p e ⊥ = singletonExpected f p e - emptyExpected f p := by
  classical
  rw [condMarginal_def, singletonExpected_def, emptyExpected_def, probConsistent_bot, div_one]
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
    Finset.insert_empty, mul_sub, Finset.sum_sub_distrib]

/-- Under a Dirac point mass `PMF.pure φ₀` and a partial realization `ψ` consistent with `φ₀`,
`condMarginal` collapses to the deterministic marginal return
`f (insert e ψ.dom) φ₀ - f ψ.dom φ₀`. -/
theorem condMarginal_pure [DecidableEq E] (f : Finset E → (E → O) → ℝ) (φ₀ : E → O) (e : E)
    {ψ : PartialRealization E O} (hψ : ψ.ConsistentWith φ₀) :
    condMarginal f (PMF.pure φ₀) e ψ = f (insert e ψ.dom) φ₀ - f ψ.dom φ₀ := by
  classical
  rw [condMarginal_def, probConsistent_pure]
  simp only [hψ, ↓reduceIte, div_one]
  have hterm : ∀ φ : E → O,
      (if ψ.ConsistentWith φ then
        (PMF.pure φ₀ φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) =
        if φ = φ₀ then f (insert e ψ.dom) φ₀ - f ψ.dom φ₀ else 0 := by
    intro φ
    by_cases hφ : φ = φ₀
    · subst hφ
      simp only [hψ, ↓reduceIte, PMF.pure_apply, ENNReal.toReal_one, one_mul]
    · simp [PMF.pure_apply, hφ]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end ConditionalMarginal

/-! ### Adaptive submodularity, adaptive monotonicity, and pointwise submodularity -/

section Submodularity
variable {E O : Type*}

/-- Adaptive submodularity of `f` under prior `p`: for every pair of partial realizations `ψ ≤ ψ'`
with `0 < probConsistent p ψ'` and every unobserved item `e ∉ ψ'.dom`, the conditional expected
marginal utility satisfies `condMarginal f p e ψ' ≤ condMarginal f p e ψ`. -/
def IsAdaptiveSubmodular [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : Prop :=
  ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
    ∀ ⦃e : E⦄, e ∉ ψ'.dom → condMarginal f p e ψ' ≤ condMarginal f p e ψ

/-- Definitional formula for `IsAdaptiveSubmodular`. -/
theorem isAdaptiveSubmodular_def [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    IsAdaptiveSubmodular f p =
      (∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
        ∀ ⦃e : E⦄, e ∉ ψ'.dom → condMarginal f p e ψ' ≤ condMarginal f p e ψ) := rfl

/-- Quantifier characterization of `IsAdaptiveSubmodular`. -/
@[simp, grind =]
theorem isAdaptiveSubmodular_iff [Fintype E] [Fintype O] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} :
    IsAdaptiveSubmodular f p ↔
      ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
        ∀ ⦃e : E⦄, e ∉ ψ'.dom → condMarginal f p e ψ' ≤ condMarginal f p e ψ := Iff.rfl

/-- Eliminate `IsAdaptiveSubmodular` to obtain diminishing conditional expected marginal returns. -/
theorem IsAdaptiveSubmodular.condMarginal_le [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ') (hψ' : 0 < probConsistent p ψ')
    {e : E} (he : e ∉ ψ'.dom) :
    condMarginal f p e ψ' ≤ condMarginal f p e ψ :=
  hf hle hψ' he

/-- Adaptive monotonicity of `f` under prior `p`: for every partial realization `ψ` with
`0 < probConsistent p ψ` and every item `e : E`, `0 ≤ condMarginal f p e ψ`. -/
def IsAdaptiveMonotone [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : Prop :=
  ∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
    ∀ (e : E), 0 ≤ condMarginal f p e ψ

/-- Definitional formula for `IsAdaptiveMonotone`. -/
theorem isAdaptiveMonotone_def [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    IsAdaptiveMonotone f p =
      (∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
        ∀ (e : E), 0 ≤ condMarginal f p e ψ) := rfl

/-- Quantifier characterization of `IsAdaptiveMonotone`. -/
@[simp, grind =]
theorem isAdaptiveMonotone_iff [Fintype E] [Fintype O] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} :
    IsAdaptiveMonotone f p ↔
      ∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
        ∀ (e : E), 0 ≤ condMarginal f p e ψ := Iff.rfl

/-- Eliminate `IsAdaptiveMonotone` at a positive-probability partial realization. -/
theorem IsAdaptiveMonotone.condMarginal_nonneg [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveMonotone f p)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) (e : E) :
    0 ≤ condMarginal f p e ψ :=
  hf hψ e

/-- Pointwise monotonicity of `f` on the support of `p`: for every full realization
`φ ∈ p.support`, the deterministic set function `S ↦ f S φ` is monotone. -/
def IsPointwiseMonotone (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : Prop :=
  ∀ φ ∈ p.support, Monotone (fun S ↦ f S φ)

/-- Definitional formula for `IsPointwiseMonotone`. -/
theorem isPointwiseMonotone_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    IsPointwiseMonotone f p = (∀ φ ∈ p.support, Monotone (fun S ↦ f S φ)) := rfl

/-- Quantifier characterization of `IsPointwiseMonotone`. -/
@[simp, grind =]
theorem isPointwiseMonotone_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} :
    IsPointwiseMonotone f p ↔ ∀ φ ∈ p.support, Monotone (fun S ↦ f S φ) := Iff.rfl

/-- Every objective `f` that is pointwise monotone on `p.support` is adaptive monotone under `p`. -/
theorem IsPointwiseMonotone.isAdaptiveMonotone [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsPointwiseMonotone f p) :
    IsAdaptiveMonotone f p := by
  intro ψ hψ e
  classical
  rw [condMarginal_def]
  refine div_nonneg (Finset.sum_nonneg fun φ _ ↦ ?_) hψ.le
  split_ifs with hcons
  · by_cases hsupp : φ ∈ p.support
    · exact mul_nonneg ENNReal.toReal_nonneg
        (sub_nonneg.mpr (hf φ hsupp (Finset.subset_insert e ψ.dom)))
    · rw [(toReal_apply_eq_zero_iff p φ).mpr hsupp, zero_mul]
  · exact le_rfl

/-- If `S ↦ f S φ` is monotone for every full realization `φ : E → O`, then `f` is adaptive
monotone under any prior `p`. -/
theorem isAdaptiveMonotone_of_forall_monotone [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} (p : PMF (E → O)) (hf : ∀ φ, Monotone (fun S ↦ f S φ)) :
    IsAdaptiveMonotone f p :=
  IsPointwiseMonotone.isAdaptiveMonotone (fun φ _ ↦ hf φ)

private lemma monotone_iff_insert_sub_nonneg [DecidableEq E] {g : Finset E → ℝ} :
    Monotone g ↔ ∀ S e, e ∉ S → 0 ≤ g (insert e S) - g S := by
  refine ⟨fun h S e _ ↦ sub_nonneg.mpr (h (Finset.subset_insert e S)), fun h S T hST ↦ ?_⟩
  induction hcard : (T \ S).card generalizing S with
  | zero =>
    have hEq : S = T := Finset.Subset.antisymm hST
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    rw [hEq]
  | succ n ih =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (T \ S).card)
    obtain ⟨heT, heS⟩ := Finset.mem_sdiff.mp he
    have hsub : insert e S ⊆ T := Finset.insert_subset heT hST
    have hdiff : T \ insert e S = (T \ S).erase e := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    have hcard' : (T \ insert e S).card = n := by
      rw [hdiff, Finset.card_erase_of_mem he, hcard]; rfl
    linarith [h S e heS, ih (insert e S) hsub hcard']

private lemma isSubmodular_iff_insert_sub_antitone [DecidableEq E] {g : Finset E → ℝ} :
    TauCeti.IsSubmodular g ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
        g (insert e T) - g T ≤ g (insert e S) - g S := by
  constructor
  · intro hg S T hST e heT
    have hsup : insert e S ⊔ T = insert e T := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim Or.inl (fun hx ↦ Or.inr (hST hx))) Or.inr,
        fun h ↦ h.elim (fun hx ↦ Or.inl (Or.inl hx)) Or.inr⟩
    have hinf : insert e S ⊓ T = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim (fun hxe ↦ False.elim (heT (hxe ▸ hxT))) id,
        fun hx ↦ ⟨Or.inr hx, hST hx⟩⟩
    have hle := hg.apply (insert e S) T
    rw [hsup, hinf] at hle
    linarith
  · intro h
    rw [TauCeti.isSubmodular_def]
    intro A B
    induction hcard : (A \ B).card generalizing A with
    | zero =>
      have hAB : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      rw [sup_eq_right.mpr hAB, inf_eq_left.mpr hAB, add_comm]
    | succ n ih =>
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
      obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp he
      set A' := A.erase e
      have hA : insert e A' = A := Finset.insert_erase heA
      have hdiff : A' \ B = (A \ B).erase e := by
        ext x; simp only [A', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : (A' \ B).card = n := by
        rw [hdiff, Finset.card_erase_of_mem he, hcard]; rfl
      have he_not_sup : e ∉ A' ⊔ B := by
        simp only [Finset.mem_union, A', Finset.mem_erase, not_or]
        exact ⟨fun h' ↦ h'.1 rfl, heB⟩
      have hsup : A ⊔ B = insert e (A' ⊔ B) := by
        rw [← hA]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinf : A ⊓ B = A' ⊓ B := by
        rw [← hA]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨hx.elim (fun hxe ↦ False.elim (heB (hxe ▸ hxB))) id, hxB⟩,
          fun ⟨hx, hxB⟩ ↦ ⟨Or.inr hx, hxB⟩⟩
      have hstep := h (S := A') (T := A' ⊔ B) le_sup_left he_not_sup
      rw [hA, ← hsup] at hstep
      have hih := ih A' hcard'
      rw [← hinf] at hih
      linarith

/-- Under a Dirac point mass `PMF.pure φ₀`, adaptive monotonicity of `f` is equivalent to
deterministic monotonicity of `S ↦ f S φ₀`. -/
theorem isAdaptiveMonotone_pure_iff [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (φ₀ : E → O) :
    IsAdaptiveMonotone f (PMF.pure φ₀) ↔ Monotone (fun S ↦ f S φ₀) := by
  classical
  refine ⟨fun hf ↦ monotone_iff_insert_sub_nonneg.mpr fun S e _ ↦ ?_, fun hmono ↦
    IsPointwiseMonotone.isAdaptiveMonotone fun φ hφ ↦ ?_⟩
  · let ψ := PartialRealization.ofRestrict S φ₀
    have hc : ψ.ConsistentWith φ₀ := PartialRealization.ofRestrict_consistentWith_self S φ₀
    have hpos : 0 < probConsistent (PMF.pure φ₀) ψ := by
      simp only [probConsistent_pure, hc, ↓reduceIte, zero_lt_one]
    have hnn := hf.condMarginal_nonneg hpos e
    rwa [condMarginal_pure f φ₀ e hc] at hnn
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hφ
    exact hφ ▸ hmono

/-- Pointwise submodularity of `f` on the support of `p`: for every full realization
`φ ∈ p.support`, the deterministic set function `S ↦ f S φ` is submodular. -/
def IsPointwiseSubmodular (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : Prop := by
  classical
  exact ∀ φ ∈ p.support, TauCeti.IsSubmodular (fun S ↦ f S φ)

/-- Characterization of `IsPointwiseSubmodular` in terms of `TauCeti.IsSubmodular`. -/
@[simp, grind =]
theorem isPointwiseSubmodular_iff [DecidableEq E] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} :
    IsPointwiseSubmodular f p ↔ ∀ φ ∈ p.support, TauCeti.IsSubmodular (fun S ↦ f S φ) := by
  unfold IsPointwiseSubmodular
  convert Iff.rfl

/-- Propositional equality form of `IsPointwiseSubmodular`. -/
theorem isPointwiseSubmodular_def [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    IsPointwiseSubmodular f p = (∀ φ ∈ p.support, TauCeti.IsSubmodular (fun S ↦ f S φ)) :=
  propext isPointwiseSubmodular_iff

/-- Diminishing-returns characterization of `IsPointwiseSubmodular` across all realizations in
`p.support`. -/
theorem isPointwiseSubmodular_iff_marginal [DecidableEq E] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} :
    IsPointwiseSubmodular f p ↔
      ∀ φ ∈ p.support, ∀ ⦃E₁ E₂ : Finset E⦄, E₁ ⊆ E₂ →
        ∀ ⦃e : E⦄, e ∉ E₂ → f (insert e E₂) φ - f E₂ φ ≤ f (insert e E₁) φ - f E₁ φ := by
  rw [isPointwiseSubmodular_iff]
  refine forall₂_congr fun φ _ ↦ isSubmodular_iff_insert_sub_antitone

/-- Under a Dirac point mass `PMF.pure φ₀`, adaptive submodularity of `f` is equivalent to
deterministic submodularity of `S ↦ f S φ₀`. -/
theorem isAdaptiveSubmodular_pure_iff [DecidableEq E] [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (φ₀ : E → O) :
    IsAdaptiveSubmodular f (PMF.pure φ₀) ↔ TauCeti.IsSubmodular (fun S ↦ f S φ₀) := by
  rw [isSubmodular_iff_insert_sub_antitone]
  constructor
  · intro hf S T hST e he
    let ψ := PartialRealization.ofRestrict S φ₀
    let ψ' := PartialRealization.ofRestrict T φ₀
    have hle : ψ ≤ ψ' := PartialRealization.ofRestrict_mono φ₀ hST
    have hc : ψ.ConsistentWith φ₀ := PartialRealization.ofRestrict_consistentWith_self S φ₀
    have hc' : ψ'.ConsistentWith φ₀ := PartialRealization.ofRestrict_consistentWith_self T φ₀
    have hpos : 0 < probConsistent (PMF.pure φ₀) ψ' := by
      rw [probConsistent_pure]
      simp only [hc', ↓reduceIte, zero_lt_one]
    have hdom' : e ∉ ψ'.dom := he
    have hbound := hf.condMarginal_le hle hpos hdom'
    rwa [condMarginal_pure f φ₀ e hc', condMarginal_pure f φ₀ e hc] at hbound
  · intro hmarg ψ ψ' hle hpos e he
    have hc' : ψ'.ConsistentWith φ₀ := by
      rcases probConsistent_pos_iff.mp hpos with ⟨φ, hφ, hc⟩
      rw [PMF.support_pure, Set.mem_singleton_iff] at hφ
      exact hφ ▸ hc
    have hc : ψ.ConsistentWith φ₀ := hc'.of_le hle
    rw [condMarginal_pure f φ₀ e hc', condMarginal_pure f φ₀ e hc]
    exact hmarg (PartialRealization.dom_mono hle) he

/-- For an adaptive submodular function `f` with `0 ≤ f ∅ φ` everywhere, any unobserved item
`e ∉ ψ.dom` at a positive-probability partial realization `ψ` has conditional expected marginal
utility bounded above by its prior singleton expectation `singletonExpected f p e`. -/
theorem IsAdaptiveSubmodular.condMarginal_le_singletonExpected [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (h0 : ∀ φ, 0 ≤ f ∅ φ) {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ)
    {e : E} (he : e ∉ ψ.dom) :
    condMarginal f p e ψ ≤ singletonExpected f p e := by
  calc
    condMarginal f p e ψ ≤ condMarginal f p e ⊥ := hf.condMarginal_le bot_le hψ he
    _ = singletonExpected f p e - emptyExpected f p := condMarginal_bot f p e
    _ ≤ singletonExpected f p e := sub_le_self _ (emptyExpected_nonneg p h0)

/-- For an adaptive submodular and adaptive monotone function `f` with `0 ≤ f ∅ φ` everywhere,
every unobserved item `e ∉ ψ.dom` at any partial realization `ψ` (regardless of whether
`probConsistent p ψ` is positive or zero) has conditional expected marginal utility bounded above
by `singletonExpected f p e`. -/
theorem IsAdaptiveSubmodular.condMarginal_le_singletonExpected_of_isAdaptiveMonotone
    [Fintype E] [Fintype O] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) (hmono : IsAdaptiveMonotone f p) (h0 : ∀ φ, 0 ≤ f ∅ φ)
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) :
    condMarginal f p e ψ ≤ singletonExpected f p e := by
  by_cases hψ : 0 < probConsistent p ψ
  · exact hf.condMarginal_le_singletonExpected h0 hψ he
  · have hzero : probConsistent p ψ = 0 :=
      le_antisymm (not_lt.mp hψ) (probConsistent_nonneg p ψ)
    have hcm_zero : condMarginal f p e ψ = 0 := by
      classical
      rw [condMarginal_def, hzero, div_zero]
    have hbot_pos : 0 < probConsistent p ⊥ := by
      rw [probConsistent_bot]
      exact zero_lt_one
    rw [hcm_zero]
    exact (hmono.condMarginal_nonneg hbot_pos e).trans
      (hf.condMarginal_le_singletonExpected h0 hbot_pos (Finset.notMem_empty e))

end Submodularity

/-! ### Two-way separation between adaptive and pointwise submodularity on `Fin 2` -/

section Separation

private def boolPairToFinTwo (q : Bool × Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then q.1 else q.2

private def boolPairEquivFinTwo : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := boolPairToFinTwo
  invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv φ := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private lemma sum_finTwo_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ φ : Fin 2 → Bool, g φ =
      g (boolPairToFinTwo (false, false)) +
      g (boolPairToFinTwo (false, true)) +
      g (boolPairToFinTwo (true, false)) +
      g (boolPairToFinTwo (true, true)) := by
  rw [← boolPairEquivFinTwo.sum_comp]
  simp only [boolPairEquivFinTwo, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private lemma finTwo_dom_subset_other {S : Finset (Fin 2)} {e : Fin 2} (he : e ∉ S) :
    S ⊆ {if e = 0 then 1 else 0} := by
  intro x hx
  match x, e with
  | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (he hx)
  | ⟨0, _⟩, ⟨1, _⟩ => exact Finset.mem_singleton.mpr rfl
  | ⟨1, _⟩, ⟨0, _⟩ => exact Finset.mem_singleton.mpr rfl
  | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (he hx)

private lemma eq_bot_or_ofRestrict_of_subset_singleton {α O : Type*}
    {ψ : PartialRealization α O} {a : α} (hsub : ψ.dom ⊆ {a}) :
    ψ = ⊥ ∨ ∃ o : O, ψ = PartialRealization.ofRestrict {a} (fun _ ↦ o) := by
  by_cases ha : a ∈ ψ.dom
  · right
    refine ⟨ψ.val ⟨a, ha⟩, ?_⟩
    have hdom : ψ.dom = (PartialRealization.ofRestrict {a} (fun _ ↦ ψ.val ⟨a, ha⟩)).dom :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ha)
    refine PartialRealization.eq_of_dom_eq hdom fun x ↦ ?_
    have hxa : x.val = a := Finset.mem_singleton.mp (hsub x.property)
    have hxsub : x = ⟨a, ha⟩ := Subtype.ext hxa
    rw [hxsub, PartialRealization.val_ofRestrict]
  · left
    have hempty : ψ.dom ⊆ (⊥ : PartialRealization α O).dom := fun x hx ↦
      False.elim (ha (Finset.mem_singleton.mp (hsub hx) ▸ hx))
    exact (PartialRealization.eq_of_le_of_dom_subset bot_le hempty).symm

private def monotoneAdaptiveNotPointwiseFn (S : Finset (Fin 2)) (φ : Fin 2 → Bool) : ℝ :=
  if S = ∅ then 0
  else if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S ∧ φ 0 = true ∧ φ 1 = true then 3
  else 1

private lemma monotone_monotoneAdaptiveNotPointwiseFn (φ : Fin 2 → Bool) :
    Monotone (fun S ↦ monotoneAdaptiveNotPointwiseFn S φ) := by
  intro A B hAB
  by_cases hA : A = ∅
  · subst hA
    simp only [monotoneAdaptiveNotPointwiseFn, ↓reduceIte]
    split_ifs <;> norm_num
  · have hB : B ≠ ∅ := fun h ↦ hA (Finset.subset_empty.mp (h ▸ hAB))
    simp only [monotoneAdaptiveNotPointwiseFn, hA, hB, ↓reduceIte]
    by_cases htop : (0 : Fin 2) ∈ A ∧ (1 : Fin 2) ∈ A ∧ φ 0 = true ∧ φ 1 = true
    · have htopB : (0 : Fin 2) ∈ B ∧ (1 : Fin 2) ∈ B ∧ φ 0 = true ∧ φ 1 = true :=
        ⟨hAB htop.1, hAB htop.2.1, htop.2.2⟩
      simp only [htop, htopB, le_rfl]
    · simp only [htop, ↓reduceIte]
      split_ifs <;> norm_num

private noncomputable def uniformFinTwoBoolPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun _ ↦ ((4⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [sum_finTwo_bool]
    norm_cast
    norm_num)

private lemma finTwo_eq_zero_or_one (e : Fin 2) : e = 0 ∨ e = 1 := by
  match e with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma condMarginal_monotoneAdaptiveNotPointwise_bot (e : Fin 2) :
    condMarginal monotoneAdaptiveNotPointwiseFn uniformFinTwoBoolPMF e ⊥ = 1 := by
  rcases finTwo_eq_zero_or_one e with rfl | rfl <;> {
    rw [condMarginal_bot, singletonExpected_def, emptyExpected_def, sum_finTwo_bool,
      sum_finTwo_bool]
    simp only [uniformFinTwoBoolPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat, monotoneAdaptiveNotPointwiseFn, boolPairToFinTwo,
      (Finset.singleton_nonempty _).ne_empty, Finset.mem_singleton]
    norm_num }

private lemma condMarginal_monotoneAdaptiveNotPointwise_singleton_le (e : Fin 2) (o : Bool) :
    condMarginal monotoneAdaptiveNotPointwiseFn uniformFinTwoBoolPMF e
        (PartialRealization.ofRestrict {if e = 0 then 1 else 0} (fun _ ↦ o)) ≤
      condMarginal monotoneAdaptiveNotPointwiseFn uniformFinTwoBoolPMF e ⊥ := by
  rw [condMarginal_monotoneAdaptiveNotPointwise_bot e]
  rcases finTwo_eq_zero_or_one e with rfl | rfl <;> cases o <;> {
    rw [condMarginal_def, probConsistent_def, sum_finTwo_bool, sum_finTwo_bool]
    simp only [PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton, forall_eq,
      PartialRealization.dom_ofRestrict, uniformFinTwoBoolPMF, PMF.ofFintype_apply,
      ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, monotoneAdaptiveNotPointwiseFn,
      boolPairToFinTwo, (Finset.insert_nonempty _ _).ne_empty,
      (Finset.singleton_nonempty _).ne_empty, Finset.mem_insert]
    norm_num }

/-- **Uniform Monotone Adaptive Submodular Witness Failing Pointwise Submodularity**: under the
uniform prior `p φ = 1 / 4` on `Fin 2 → Bool`, there exists a nonnegative normalized objective `f`
that is monotone for every realization (hence pointwise monotone and adaptive monotone) and
adaptive submodular under `p`, yet fails pointwise submodularity on `p.support`. -/
theorem exists_uniform_monotone_isAdaptiveSubmodular_not_isPointwiseSubmodular :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ φ, (p φ).toReal = 1 / 4) ∧
      (∀ S φ, 0 ≤ f S φ) ∧ (∀ φ, f ∅ φ = 0) ∧
      (∀ φ, Monotone (fun S ↦ f S φ)) ∧ IsPointwiseMonotone f p ∧
      IsAdaptiveMonotone f p ∧ IsAdaptiveSubmodular f p ∧ ¬ IsPointwiseSubmodular f p := by
  refine ⟨monotoneAdaptiveNotPointwiseFn, uniformFinTwoBoolPMF, ?_, ?_, ?_,
    monotone_monotoneAdaptiveNotPointwiseFn,
    fun φ _ ↦ monotone_monotoneAdaptiveNotPointwiseFn φ,
    isAdaptiveMonotone_of_forall_monotone uniformFinTwoBoolPMF
      monotone_monotoneAdaptiveNotPointwiseFn, ?_, ?_⟩
  · intro φ
    simp only [uniformFinTwoBoolPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat]
    norm_num
  · intro S φ
    dsimp only [monotoneAdaptiveNotPointwiseFn]
    split_ifs <;> norm_num
  · intro φ
    simp [monotoneAdaptiveNotPointwiseFn]
  · intro ψ ψ' hle _ e he
    have hsub' : ψ'.dom ⊆ {if e = 0 then 1 else 0} := finTwo_dom_subset_other he
    have hsub : ψ.dom ⊆ {if e = 0 then 1 else 0} := (PartialRealization.dom_mono hle).trans hsub'
    rcases eq_bot_or_ofRestrict_of_subset_singleton hsub' with rfl | ⟨o', rfl⟩
    · have hψ : ψ = ⊥ := le_bot_iff.mp hle
      subst hψ
      exact le_rfl
    · rcases eq_bot_or_ofRestrict_of_subset_singleton hsub with rfl | ⟨o, rfl⟩
      · exact condMarginal_monotoneAdaptiveNotPointwise_singleton_le e o'
      · have heq : PartialRealization.ofRestrict {if e = 0 then (1 : Fin 2) else 0} (fun _ ↦ o) =
            PartialRealization.ofRestrict {if e = 0 then (1 : Fin 2) else 0} (fun _ ↦ o') :=
          PartialRealization.eq_of_le_of_dom_subset hle Finset.Subset.rfl
        rw [heq]
  · rw [isPointwiseSubmodular_iff]
    intro hpw
    let φ₀ : Fin 2 → Bool := fun _ ↦ true
    have hsupp : φ₀ ∈ uniformFinTwoBoolPMF.support := by
      simp [uniformFinTwoBoolPMF]
    have hsub := (hpw φ₀ hsupp).apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hval :
        monotoneAdaptiveNotPointwiseFn ({0} ⊔ {1}) φ₀ +
          monotoneAdaptiveNotPointwiseFn ({0} ⊓ {1}) φ₀ = 3 ∧
        monotoneAdaptiveNotPointwiseFn {0} φ₀ +
          monotoneAdaptiveNotPointwiseFn {1} φ₀ = 2 := by
      have hunion_ne : ({0} ⊔ {1} : Finset (Fin 2)) ≠ ∅ := by decide
      have hunion : (0 : Fin 2) ∈ ({0} ⊔ {1} : Finset (Fin 2)) ∧
          (1 : Fin 2) ∈ ({0} ⊔ {1} : Finset (Fin 2)) := by decide
      have hinter : ({0} ⊓ {1} : Finset (Fin 2)) = ∅ := by decide
      simp only [monotoneAdaptiveNotPointwiseFn, φ₀, hunion_ne, hunion.1, hunion.2, hinter,
        (Finset.singleton_nonempty _).ne_empty, Finset.mem_singleton]
      norm_num
    linarith

/-- **Adaptive Submodularity Does Not Imply Pointwise Submodularity**: on `Fin 2` with `Bool`
outcomes, there exist a nonnegative normalized objective `f` and a prior `p` such that `(f, p)` is
adaptive submodular while failing pointwise submodularity on `p.support`. -/
theorem exists_isAdaptiveSubmodular_not_isPointwiseSubmodular :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧ (∀ φ, f ∅ φ = 0) ∧
      IsAdaptiveSubmodular f p ∧ ¬ IsPointwiseSubmodular f p := by
  obtain ⟨f, p, _, hnn, h0, _, _, _, hadapt, hnpw⟩ :=
    exists_uniform_monotone_isAdaptiveSubmodular_not_isPointwiseSubmodular
  exact ⟨f, p, hnn, h0, hadapt, hnpw⟩

private def pointwiseNotAdaptiveFn (S : Finset (Fin 2)) (φ : Fin 2 → Bool) : ℝ :=
  if (1 : Fin 2) ∈ S ∧ φ 1 = true then 1 else 0

private lemma monotone_pointwiseNotAdaptiveFn (φ : Fin 2 → Bool) :
    Monotone (fun S ↦ pointwiseNotAdaptiveFn S φ) := by
  intro A B hAB
  dsimp only [pointwiseNotAdaptiveFn]
  by_cases h : (1 : Fin 2) ∈ A ∧ φ 1 = true
  · have hB : (1 : Fin 2) ∈ B ∧ φ 1 = true := ⟨hAB h.1, h.2⟩
    simp only [h, hB, le_rfl]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

private lemma modular_pointwiseNotAdaptiveFn (φ : Fin 2 → Bool) (A B : Finset (Fin 2)) :
    pointwiseNotAdaptiveFn (A ⊔ B) φ + pointwiseNotAdaptiveFn (A ⊓ B) φ =
      pointwiseNotAdaptiveFn A φ + pointwiseNotAdaptiveFn B φ := by
  dsimp only [pointwiseNotAdaptiveFn]
  by_cases hφ : φ 1 = true
  · by_cases hA : (1 : Fin 2) ∈ A <;> by_cases hB : (1 : Fin 2) ∈ B <;>
      simp only [Finset.mem_union, Finset.mem_inter, hφ, hA, hB, and_true, and_false, or_true,
        or_false, ↓reduceIte, add_zero, zero_add]
  · simp only [hφ, reduceCtorEq, and_false, ↓reduceIte]

private noncomputable def correlatedFinTwoBoolPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun φ ↦ (((if φ 0 = φ 1 then (2⁻¹ : ℝ≥0) else 0) : ℝ≥0) : ℝ≥0∞)) (by
    rw [sum_finTwo_bool]
    simp only [boolPairToFinTwo, ↓reduceIte]
    norm_cast
    norm_num)

/-- **Monotone Modular Witness Failing Adaptive Submodularity**: on `Fin 2` with `Bool` outcomes,
there exist a nonnegative normalized objective `f` and a correlated prior `p` such that `f` is
monotone and modular for every realization (hence pointwise monotone, pointwise submodular, and
adaptive monotone under `p`), yet fails adaptive submodularity under `p`. -/
theorem exists_monotone_modular_not_isAdaptiveSubmodular :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧ (∀ φ, f ∅ φ = 0) ∧
      (∀ φ, Monotone (fun S ↦ f S φ)) ∧ IsPointwiseMonotone f p ∧
      (∀ φ (A B : Finset (Fin 2)), f (A ⊔ B) φ + f (A ⊓ B) φ = f A φ + f B φ) ∧
      IsPointwiseSubmodular f p ∧ IsAdaptiveMonotone f p ∧ ¬ IsAdaptiveSubmodular f p := by
  refine ⟨pointwiseNotAdaptiveFn, correlatedFinTwoBoolPMF, ?_, ?_,
    monotone_pointwiseNotAdaptiveFn, fun φ _ ↦ monotone_pointwiseNotAdaptiveFn φ,
    modular_pointwiseNotAdaptiveFn, ?_,
    isAdaptiveMonotone_of_forall_monotone correlatedFinTwoBoolPMF monotone_pointwiseNotAdaptiveFn,
    ?_⟩
  · intro S φ
    dsimp only [pointwiseNotAdaptiveFn]
    split_ifs <;> norm_num
  · intro φ
    simp [pointwiseNotAdaptiveFn]
  · rw [isPointwiseSubmodular_iff]
    intro φ _
    rw [TauCeti.isSubmodular_def]
    intro A B
    exact (modular_pointwiseNotAdaptiveFn φ A B).le
  · intro hadapt
    let ψ' : PartialRealization (Fin 2) Bool :=
      PartialRealization.ofRestrict {0} (fun _ ↦ true)
    have hpos : 0 < probConsistent correlatedFinTwoBoolPMF ψ' := by
      rw [probConsistent_def, sum_finTwo_bool]
      simp only [ψ', PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton,
        forall_eq, correlatedFinTwoBoolPMF, PMF.ofFintype_apply, ENNReal.coe_toReal,
        boolPairToFinTwo, ↓reduceIte]
      norm_num
    have he : (1 : Fin 2) ∉ ψ'.dom := by decide
    have hle := hadapt.condMarginal_le (ψ := ⊥) bot_le hpos he
    have hbot : condMarginal pointwiseNotAdaptiveFn correlatedFinTwoBoolPMF 1 ⊥ = 1 / 2 := by
      rw [condMarginal_bot, singletonExpected_def, emptyExpected_def, sum_finTwo_bool,
        sum_finTwo_bool]
      simp only [correlatedFinTwoBoolPMF, PMF.ofFintype_apply, ENNReal.coe_toReal,
        pointwiseNotAdaptiveFn, boolPairToFinTwo, ↓reduceIte]
      norm_num
    have hψ' : condMarginal pointwiseNotAdaptiveFn correlatedFinTwoBoolPMF 1 ψ' = 1 := by
      rw [condMarginal_def, probConsistent_def, sum_finTwo_bool, sum_finTwo_bool]
      simp only [ψ', PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton,
        forall_eq, PartialRealization.dom_ofRestrict, correlatedFinTwoBoolPMF, PMF.ofFintype_apply,
        ENNReal.coe_toReal, pointwiseNotAdaptiveFn, boolPairToFinTwo, ↓reduceIte]
      norm_num
    linarith

/-- **Pointwise Submodularity Does Not Imply Adaptive Submodularity**: on `Fin 2` with `Bool`
outcomes, there exist a nonnegative normalized objective `f` and a correlated prior `p` such that
`(f, p)` is pointwise submodular while failing adaptive submodularity. -/
theorem exists_isPointwiseSubmodular_not_isAdaptiveSubmodular :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧ (∀ φ, f ∅ φ = 0) ∧
      IsPointwiseSubmodular f p ∧ ¬ IsAdaptiveSubmodular f p := by
  obtain ⟨f, p, hnn, h0, _, _, _, hpw, _, hnadapt⟩ :=
    exists_monotone_modular_not_isAdaptiveSubmodular
  exact ⟨f, p, hnn, h0, hpw, hnadapt⟩

end Separation

end AdaptiveSubmodular
