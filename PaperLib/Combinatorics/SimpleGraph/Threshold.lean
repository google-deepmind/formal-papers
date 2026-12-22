module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Monotone Graph Properties, Asymptotic Domination, and Threshold Functions

Monotone simple-graph properties (`IsUpwardsClosed`, `IsDownwardsClosed`, `IsMonotoneProperty`),
asymptotic domination (`≪`, `≫`), weak/strong thresholds for `P : ℕ → ℝ → ℝ`, random-graph
bridges `SimpleGraph.graphPropertyProb`, and `G(Fin n, ·)` and separation witnesses.

## Main declarations

- `SimpleGraph.le_iff_edgeSet_subset`, `SimpleGraph.edgeSet_subset_iff_adj`,
  `SimpleGraph.IsUpwardsClosed`, `SimpleGraph.IsDownwardsClosed`, `SimpleGraph.IsMonotoneProperty`,
  `SimpleGraph.isUpwardsClosed_connected`, `SimpleGraph.nontrivial_simpleGraph_fin_three`,
  `SimpleGraph.not_isMonotoneProperty_ne_bot_and_ne_top_fin_three`
- `ProbabilityTheory.AsymptoticallyMuchSmaller`, `ProbabilityTheory.AsymptoticallyMuchLarger`,
  `ProbabilityTheory.asymptoticallyMuchSmaller_rpow_neg`, `ProbabilityTheory.IsWeakThreshold`,
  `ProbabilityTheory.IsRisingWeakThreshold`, `ProbabilityTheory.IsStrongThreshold`,
  `ProbabilityTheory.IsMultiplicativeStrongThreshold`, `ProbabilityTheory.IsParamStrongThreshold`,
  `ProbabilityTheory.isWeakThreshold_one_sub_iff_isRisingWeakThreshold`,
  `ProbabilityTheory.not_isWeakThreshold_zero`, `ProbabilityTheory.not_isRisingWeakThreshold_zero`
- `SimpleGraph.graphPropertyProb`, `SimpleGraph.IsGraphPropertyWeakThreshold`,
  `SimpleGraph.IsGraphPropertyRisingWeakThreshold`, `SimpleGraph.IsGraphPropertyStrongThreshold`,
  `SimpleGraph.IsGraphPropertyParamStrongThreshold`, `SimpleGraph.binomialRandom_real_ne_bot`,
  `SimpleGraph.isGraphPropertyRisingWeakThreshold_ne_bot_binomialRandom`,
  `SimpleGraph.isGraphPropertyWeakThreshold_eq_bot_binomialRandom`,
  `SimpleGraph.isGraphPropertyParamStrongThreshold_ne_bot_binomialRandom`,
  `SimpleGraph.not_isGraphPropertyMultiplicativeStrongThreshold_ne_bot_binomialRandom`
-/

@[expose] public section

namespace SimpleGraph
section MonotoneProperties
variable {V : Type*}

/-- One simple graph is at most another iff its edge set is a subset of the other's edge set. -/
theorem le_iff_edgeSet_subset {G₁ G₂ : SimpleGraph V} : G₁ ≤ G₂ ↔ G₁.edgeSet ⊆ G₂.edgeSet :=
  edgeSet_subset_edgeSet.symm

/-- Edge-set inclusion between simple graphs coincides with pointwise adjacency implication. -/
theorem edgeSet_subset_iff_adj {G₁ G₂ : SimpleGraph V} :
    G₁.edgeSet ⊆ G₂.edgeSet ↔ ∀ v w, G₁.Adj v w → G₂.Adj v w :=
  edgeSet_subset_edgeSet.trans le_iff_adj

/-- A graph property `Θ` is *upwards-closed* if `A ≤ B` and `A ∈ Θ` imply `B ∈ Θ`. -/
def IsUpwardsClosed (Θ : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → A ∈ Θ → B ∈ Θ

theorem isUpwardsClosed_def (Θ : Set (SimpleGraph V)) :
    IsUpwardsClosed Θ = ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → A ∈ Θ → B ∈ Θ := rfl

@[simp, grind =] theorem isUpwardsClosed_iff {Θ : Set (SimpleGraph V)} :
    IsUpwardsClosed Θ ↔ ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → A ∈ Θ → B ∈ Θ := Iff.rfl

/-- Upwards-closed graph properties coincide with upper sets in `SimpleGraph V`. -/
theorem isUpwardsClosed_iff_isUpperSet {Θ : Set (SimpleGraph V)} :
    IsUpwardsClosed Θ ↔ IsUpperSet Θ := Iff.rfl

/-- `Θ` is upwards-closed iff it is preserved under edge-set inclusion `A.edgeSet ⊆ B.edgeSet`. -/
theorem isUpwardsClosed_iff_forall_edgeSet_subset {Θ : Set (SimpleGraph V)} :
    IsUpwardsClosed Θ ↔ ∀ ⦃A B : SimpleGraph V⦄, A.edgeSet ⊆ B.edgeSet → A ∈ Θ → B ∈ Θ :=
  ⟨fun h _ _ hAB ↦ h (le_iff_edgeSet_subset.mpr hAB),
    fun h _ _ hAB ↦ h (le_iff_edgeSet_subset.mp hAB)⟩

/-- The empty graph property is upwards-closed. -/
theorem isUpwardsClosed_empty : IsUpwardsClosed (∅ : Set (SimpleGraph V)) := isUpperSet_empty

/-- The universal graph property is upwards-closed. -/
theorem isUpwardsClosed_univ : IsUpwardsClosed (Set.univ : Set (SimpleGraph V)) := isUpperSet_univ

/-- The union of two upwards-closed graph properties is upwards-closed. -/
theorem IsUpwardsClosed.union {Θ₁ Θ₂ : Set (SimpleGraph V)} (h₁ : IsUpwardsClosed Θ₁)
    (h₂ : IsUpwardsClosed Θ₂) : IsUpwardsClosed (Θ₁ ∪ Θ₂) := IsUpperSet.union h₁ h₂

/-- The intersection of two upwards-closed graph properties is upwards-closed. -/
theorem IsUpwardsClosed.inter {Θ₁ Θ₂ : Set (SimpleGraph V)} (h₁ : IsUpwardsClosed Θ₁)
    (h₂ : IsUpwardsClosed Θ₂) : IsUpwardsClosed (Θ₁ ∩ Θ₂) := IsUpperSet.inter h₁ h₂

/-- An arbitrary union of upwards-closed graph properties is upwards-closed. -/
theorem isUpwardsClosed_sUnion {S : Set (Set (SimpleGraph V))} (h : ∀ Θ ∈ S, IsUpwardsClosed Θ) :
    IsUpwardsClosed (⋃₀ S) := isUpperSet_sUnion h

/-- An arbitrary intersection of upwards-closed graph properties is upwards-closed. -/
theorem isUpwardsClosed_sInter {S : Set (Set (SimpleGraph V))} (h : ∀ Θ ∈ S, IsUpwardsClosed Θ) :
    IsUpwardsClosed (⋂₀ S) := isUpperSet_sInter h

/-- A graph property `Θ` is *downwards-closed* if `A ≤ B` and `B ∈ Θ` imply `A ∈ Θ`. -/
def IsDownwardsClosed (Θ : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → B ∈ Θ → A ∈ Θ

theorem isDownwardsClosed_def (Θ : Set (SimpleGraph V)) :
    IsDownwardsClosed Θ = ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → B ∈ Θ → A ∈ Θ := rfl

@[simp, grind =] theorem isDownwardsClosed_iff {Θ : Set (SimpleGraph V)} :
    IsDownwardsClosed Θ ↔ ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → B ∈ Θ → A ∈ Θ := Iff.rfl

/-- Downwards-closed graph properties coincide with lower sets in `SimpleGraph V`. -/
theorem isDownwardsClosed_iff_isLowerSet {Θ : Set (SimpleGraph V)} :
    IsDownwardsClosed Θ ↔ IsLowerSet Θ := ⟨fun h _ _ hba ha ↦ h hba ha, fun h _ _ hab hb ↦ h hab hb⟩

/-- `Θ` is downwards-closed iff it is preserved under taking subgraphs `A.edgeSet ⊆ B.edgeSet`. -/
theorem isDownwardsClosed_iff_forall_edgeSet_subset {Θ : Set (SimpleGraph V)} :
    IsDownwardsClosed Θ ↔ ∀ ⦃A B : SimpleGraph V⦄, A.edgeSet ⊆ B.edgeSet → B ∈ Θ → A ∈ Θ :=
  ⟨fun h _ _ hAB ↦ h (le_iff_edgeSet_subset.mpr hAB),
    fun h _ _ hAB ↦ h (le_iff_edgeSet_subset.mp hAB)⟩

/-- The complement of `Θ` is upwards-closed iff `Θ` is downwards-closed. -/
theorem isUpwardsClosed_compl_iff_isDownwardsClosed {Θ : Set (SimpleGraph V)} :
    IsUpwardsClosed Θᶜ ↔ IsDownwardsClosed Θ :=
  isUpperSet_compl.trans isDownwardsClosed_iff_isLowerSet.symm

/-- The complement of `Θ` is downwards-closed iff `Θ` is upwards-closed. -/
theorem isDownwardsClosed_compl_iff_isUpwardsClosed {Θ : Set (SimpleGraph V)} :
    IsDownwardsClosed Θᶜ ↔ IsUpwardsClosed Θ :=
  isDownwardsClosed_iff_isLowerSet.trans isLowerSet_compl

/-- The empty graph property is downwards-closed. -/
theorem isDownwardsClosed_empty : IsDownwardsClosed (∅ : Set (SimpleGraph V)) := fun _ _ _ ↦ id

/-- The universal graph property is downwards-closed. -/
theorem isDownwardsClosed_univ : IsDownwardsClosed (Set.univ : Set (SimpleGraph V)) :=
  fun _ _ _ ↦ id

/-- The union of two downwards-closed graph properties is downwards-closed. -/
theorem IsDownwardsClosed.union {Θ₁ Θ₂ : Set (SimpleGraph V)} (h₁ : IsDownwardsClosed Θ₁)
    (h₂ : IsDownwardsClosed Θ₂) : IsDownwardsClosed (Θ₁ ∪ Θ₂) := fun _ _ h ↦ Or.imp (h₁ h) (h₂ h)

/-- The intersection of two downwards-closed graph properties is downwards-closed. -/
theorem IsDownwardsClosed.inter {Θ₁ Θ₂ : Set (SimpleGraph V)} (h₁ : IsDownwardsClosed Θ₁)
    (h₂ : IsDownwardsClosed Θ₂) : IsDownwardsClosed (Θ₁ ∩ Θ₂) := fun _ _ h ↦ And.imp (h₁ h) (h₂ h)

/-- An arbitrary union of downwards-closed graph properties is downwards-closed. -/
theorem isDownwardsClosed_sUnion {S : Set (Set (SimpleGraph V))}
    (h : ∀ Θ ∈ S, IsDownwardsClosed Θ) : IsDownwardsClosed (⋃₀ S) :=
  fun _ _ hAB ⟨Θ, hΘ, hB⟩ ↦ ⟨Θ, hΘ, h Θ hΘ hAB hB⟩

/-- An arbitrary intersection of downwards-closed graph properties is downwards-closed. -/
theorem isDownwardsClosed_sInter {S : Set (Set (SimpleGraph V))}
    (h : ∀ Θ ∈ S, IsDownwardsClosed Θ) : IsDownwardsClosed (⋂₀ S) :=
  fun _ _ hAB hB Θ hΘ ↦ h Θ hΘ hAB (hB Θ hΘ)

/-- Graph connectivity is an upwards-closed graph property. -/
theorem isUpwardsClosed_connected : IsUpwardsClosed {G : SimpleGraph V | G.Connected} :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- Having at least one edge (`G ≠ ⊥`) is an upwards-closed graph property. -/
theorem isUpwardsClosed_ne_bot : IsUpwardsClosed {G : SimpleGraph V | G ≠ ⊥} :=
  fun _ _ hAB hA hB ↦ hA (le_bot_iff.mp (hB ▸ hAB))

/-- Being edgeless (`G = ⊥`) is a downwards-closed graph property. -/
theorem isDownwardsClosed_singleton_bot : IsDownwardsClosed {G : SimpleGraph V | G = ⊥} :=
  fun _ _ hAB hB ↦ le_bot_iff.mp (hB ▸ hAB)

/-- Being non-complete (`G ≠ ⊤`) is a downwards-closed graph property. -/
theorem isDownwardsClosed_ne_top : IsDownwardsClosed {G : SimpleGraph V | G ≠ ⊤} :=
  fun _ _ hAB hB hA ↦ hB (top_le_iff.mp (hA ▸ hAB))

/-- A graph property is *monotone* if it is either upwards-closed or downwards-closed. -/
def IsMonotoneProperty (Θ : Set (SimpleGraph V)) : Prop := IsUpwardsClosed Θ ∨ IsDownwardsClosed Θ

theorem isMonotoneProperty_def (Θ : Set (SimpleGraph V)) :
    IsMonotoneProperty Θ = (IsUpwardsClosed Θ ∨ IsDownwardsClosed Θ) := rfl

@[simp, grind =] theorem isMonotoneProperty_iff {Θ : Set (SimpleGraph V)} :
    IsMonotoneProperty Θ ↔ IsUpwardsClosed Θ ∨ IsDownwardsClosed Θ := Iff.rfl

/-- Every upwards-closed graph property is monotone. -/
theorem isMonotoneProperty_of_isUpwardsClosed {Θ : Set (SimpleGraph V)} (h : IsUpwardsClosed Θ) :
    IsMonotoneProperty Θ := Or.inl h

/-- Every downwards-closed graph property is monotone. -/
theorem isMonotoneProperty_of_isDownwardsClosed {Θ : Set (SimpleGraph V)}
    (h : IsDownwardsClosed Θ) : IsMonotoneProperty Θ := Or.inr h

/-- A graph property is monotone iff its complement is monotone. -/
theorem isMonotoneProperty_compl {Θ : Set (SimpleGraph V)} :
    IsMonotoneProperty Θᶜ ↔ IsMonotoneProperty Θ := by
  simp only [isMonotoneProperty_iff, isUpwardsClosed_compl_iff_isDownwardsClosed,
    isDownwardsClosed_compl_iff_isUpwardsClosed, or_comm]

/-- Graph connectivity is a monotone graph property. -/
theorem isMonotoneProperty_connected : IsMonotoneProperty {G : SimpleGraph V | G.Connected} :=
  isMonotoneProperty_of_isUpwardsClosed isUpwardsClosed_connected

/-- `SimpleGraph (Fin 3)` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_simpleGraph_fin_three : Nontrivial (SimpleGraph (Fin 3)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by simpa using congr_fun (congr_fun (congrArg Adj h) 0) 1⟩⟩

private def oneEdgeFinThree : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), 1)}

private lemma oneEdgeFinThree_ne_bot : oneEdgeFinThree ≠ ⊥ := fun h ↦ by
  simpa [oneEdgeFinThree] using congr_fun (congr_fun (congrArg Adj h) 0) 1

private lemma oneEdgeFinThree_ne_top : oneEdgeFinThree ≠ ⊤ := fun h ↦ by
  simpa [oneEdgeFinThree] using congr_fun (congr_fun (congrArg Adj h) 0) 2

/-- `{G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤}` is not upwards-closed. -/
theorem not_isUpwardsClosed_ne_bot_and_ne_top_fin_three :
    ¬ IsUpwardsClosed {G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤} := fun h ↦
  (h (le_top : oneEdgeFinThree ≤ ⊤) ⟨oneEdgeFinThree_ne_bot, oneEdgeFinThree_ne_top⟩).2 rfl

/-- `{G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤}` is not downwards-closed. -/
theorem not_isDownwardsClosed_ne_bot_and_ne_top_fin_three :
    ¬ IsDownwardsClosed {G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤} := fun h ↦
  (h (bot_le : ⊥ ≤ oneEdgeFinThree) ⟨oneEdgeFinThree_ne_bot, oneEdgeFinThree_ne_top⟩).1 rfl

/-- `{G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤}` separates non-monotone from monotone properties. -/
theorem not_isMonotoneProperty_ne_bot_and_ne_top_fin_three :
    ¬ IsMonotoneProperty {G : SimpleGraph (Fin 3) | G ≠ ⊥ ∧ G ≠ ⊤} := fun h ↦
  h.elim not_isUpwardsClosed_ne_bot_and_ne_top_fin_three
    not_isDownwardsClosed_ne_bot_and_ne_top_fin_three
end MonotoneProperties
end SimpleGraph

namespace ProbabilityTheory
open Filter Topology
section Asymptotics

/-- `δ ≪ γ` if `γ n ≠ 0` eventually and `δ n / γ n → 0`, guarding `/ 0 = 0`. -/
def AsymptoticallyMuchSmaller (δ γ : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, γ n ≠ 0) ∧ Tendsto (fun n ↦ δ n / γ n) atTop (𝓝 0)

theorem asymptoticallyMuchSmaller_def (δ γ : ℕ → ℝ) : AsymptoticallyMuchSmaller δ γ =
    ((∀ᶠ n in atTop, γ n ≠ 0) ∧ Tendsto (fun n ↦ δ n / γ n) atTop (𝓝 0)) := rfl

@[simp, grind =] theorem asymptoticallyMuchSmaller_iff {δ γ : ℕ → ℝ} :
    AsymptoticallyMuchSmaller δ γ ↔
      (∀ᶠ n in atTop, γ n ≠ 0) ∧ Tendsto (fun n ↦ δ n / γ n) atTop (𝓝 0) := Iff.rfl

/-- `δ ≫ γ` if `γ ≪ δ`. -/
def AsymptoticallyMuchLarger (δ γ : ℕ → ℝ) : Prop := AsymptoticallyMuchSmaller γ δ

theorem asymptoticallyMuchLarger_def (δ γ : ℕ → ℝ) :
    AsymptoticallyMuchLarger δ γ = AsymptoticallyMuchSmaller γ δ := rfl

theorem asymptoticallyMuchLarger_iff_asymptoticallyMuchSmaller {δ γ : ℕ → ℝ} :
    AsymptoticallyMuchLarger δ γ ↔ AsymptoticallyMuchSmaller γ δ := Iff.rfl

@[simp, grind =] theorem asymptoticallyMuchLarger_iff {δ γ : ℕ → ℝ} :
    AsymptoticallyMuchLarger δ γ ↔
      (∀ᶠ n in atTop, δ n ≠ 0) ∧ Tendsto (fun n ↦ γ n / δ n) atTop (𝓝 0) := Iff.rfl

/-- No sequence satisfies `δ ≪ 0`. -/
theorem not_asymptoticallyMuchSmaller_zero (δ : ℕ → ℝ) :
    ¬ AsymptoticallyMuchSmaller δ (fun _ ↦ 0) := by
  rintro ⟨h0, _⟩; obtain ⟨N, hN⟩ := eventually_atTop.mp h0; exact hN N le_rfl rfl

/-- No sequence satisfies `0 ≫ γ`. -/
theorem not_asymptoticallyMuchLarger_zero (γ : ℕ → ℝ) : ¬ AsymptoticallyMuchLarger (fun _ ↦ 0) γ :=
  not_asymptoticallyMuchSmaller_zero γ

/-- `≪` is irreflexive: no sequence satisfies `δ ≪ δ`. -/
theorem not_asymptoticallyMuchSmaller_self (δ : ℕ → ℝ) : ¬ AsymptoticallyMuchSmaller δ δ := by
  rintro ⟨hne, ht⟩; exact zero_ne_one <| tendsto_nhds_unique ht <|
    tendsto_const_nhds.congr' (hne.mono fun _ hn ↦ (div_self hn).symm)

/-- `AsymptoticallyMuchSmaller` is invariant under eventual equality in both arguments. -/
theorem AsymptoticallyMuchSmaller.congr {δ₁ δ₂ γ₁ γ₂ : ℕ → ℝ} (hδ : δ₁ =ᶠ[atTop] δ₂)
    (hγ : γ₁ =ᶠ[atTop] γ₂) (h : AsymptoticallyMuchSmaller δ₁ γ₁) :
    AsymptoticallyMuchSmaller δ₂ γ₂ :=
  ⟨h.1.congr (hγ.mono fun _ hxy ↦ by simp [hxy]), h.2.congr' (hδ.div hγ)⟩

/-- `AsymptoticallyMuchLarger` is invariant under eventual equality in both arguments. -/
theorem AsymptoticallyMuchLarger.congr {δ₁ δ₂ γ₁ γ₂ : ℕ → ℝ} (hδ : δ₁ =ᶠ[atTop] δ₂)
    (hγ : γ₁ =ᶠ[atTop] γ₂) (h : AsymptoticallyMuchLarger δ₁ γ₁) :
    AsymptoticallyMuchLarger δ₂ γ₂ := AsymptoticallyMuchSmaller.congr hγ hδ h

/-- Left scaling by a constant preserves `AsymptoticallyMuchSmaller`. -/
theorem AsymptoticallyMuchSmaller.const_mul_left {δ γ : ℕ → ℝ} (c : ℝ)
    (h : AsymptoticallyMuchSmaller δ γ) : AsymptoticallyMuchSmaller (fun n ↦ c * δ n) γ :=
  ⟨h.1, by simpa [mul_div_assoc, mul_zero] using tendsto_const_nhds.mul h.2⟩

/-- Right scaling by a nonzero constant preserves `AsymptoticallyMuchSmaller`. -/
theorem AsymptoticallyMuchSmaller.const_mul_right {δ γ : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : AsymptoticallyMuchSmaller δ γ) : AsymptoticallyMuchSmaller δ (fun n ↦ c * γ n) :=
  ⟨h.1.mono fun _ hn ↦ mul_ne_zero hc hn,
    by simpa [mul_comm c, ← div_div, zero_div] using h.2.div_const c⟩

/-- Left scaling by a nonzero constant preserves `AsymptoticallyMuchLarger`. -/
theorem AsymptoticallyMuchLarger.const_mul_left {δ γ : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : AsymptoticallyMuchLarger δ γ) : AsymptoticallyMuchLarger (fun n ↦ c * δ n) γ :=
  AsymptoticallyMuchSmaller.const_mul_right hc h

/-- Right scaling by a constant preserves `AsymptoticallyMuchLarger`. -/
theorem AsymptoticallyMuchLarger.const_mul_right {δ γ : ℕ → ℝ} (c : ℝ)
    (h : AsymptoticallyMuchLarger δ γ) : AsymptoticallyMuchLarger δ (fun n ↦ c * γ n) :=
  AsymptoticallyMuchSmaller.const_mul_left c h

/-- Whenever `β < α`, `n ^ (-α) ≪ n ^ (-β)`. -/
theorem asymptoticallyMuchSmaller_rpow_neg {α β : ℝ} (h : β < α) :
    AsymptoticallyMuchSmaller (fun n : ℕ ↦ (n : ℝ) ^ (-α)) (fun n : ℕ ↦ (n : ℝ) ^ (-β)) := by
  refine ⟨(eventually_ge_atTop 1).mono fun n _ ↦
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) (-β)).ne', ?_⟩
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).congr'
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only
  rw [← Real.rpow_sub (by positivity : (0 : ℝ) < n), show -α - -β = -(α - β) by ring]; rfl

/-- Whenever `α < β`, `n ^ (-α) ≫ n ^ (-β)`. -/
theorem asymptoticallyMuchLarger_rpow_neg {α β : ℝ} (h : α < β) :
    AsymptoticallyMuchLarger (fun n : ℕ ↦ (n : ℝ) ^ (-α)) (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
  asymptoticallyMuchSmaller_rpow_neg h

/-- If `0 < δ ≪ γ` with `0 < γ` eventually, then `γ n / δ n → +∞`. -/
theorem AsymptoticallyMuchSmaller.tendsto_inv_div_atTop {δ γ : ℕ → ℝ}
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hγ : ∀ᶠ n in atTop, 0 < γ n)
    (h : AsymptoticallyMuchSmaller δ γ) : Tendsto (fun n ↦ γ n / δ n) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h.2, hδ.mp (hγ.mono fun _ hnγ hnδ ↦ div_pos hnδ hnγ)⟩)).congr fun n ↦ inv_div (δ n) (γ n)
end Asymptotics

section Thresholds
variable (P : ℕ → ℝ → ℝ) (δΘ : ℕ → ℝ)

/-- Descending weak threshold: `P n (δ n) → 1` if `δ ≪ δΘ` and `0` if `δ ≫ δΘ`. -/
def IsWeakThreshold : Prop := ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
  (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) ∧
  (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0))

theorem isWeakThreshold_def : IsWeakThreshold P δΘ = ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
    (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) ∧
    (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) := rfl

@[simp, grind =] theorem isWeakThreshold_iff : IsWeakThreshold P δΘ ↔
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) := Iff.rfl

/-- Rising weak threshold: `P n (δ n) → 0` if `δ ≪ δΘ` and `1` if `δ ≫ δΘ`. -/
def IsRisingWeakThreshold : Prop := ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
  (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) ∧
  (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1))

theorem isRisingWeakThreshold_def : IsRisingWeakThreshold P δΘ =
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) := rfl

@[simp, grind =] theorem isRisingWeakThreshold_iff : IsRisingWeakThreshold P δΘ ↔
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) := Iff.rfl

private lemma weak_tail_iff (a b : ℝ) :
    (∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 a)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 b))) ↔
    (∀ δ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 a)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 b))) := by
  refine ⟨fun h δ hpos ↦ h δ ((eventually_ge_atTop 1).mono hpos), fun h δ hpos ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos; let δ' : ℕ → ℝ := fun n ↦ if N ≤ n then δ n else 1
  have heq : δ' =ᶠ[atTop] δ := (eventually_ge_atTop N).mono fun n hn ↦ by simp [δ', hn]
  have hs := h δ' fun n _ ↦ by by_cases hn : N ≤ n <;> simp [δ', hn, hN]
  exact ⟨fun s ↦ (hs.1 (s.congr heq.symm .rfl)).congr' (heq.mono fun _ hn ↦ by simp [hn]),
    fun l ↦ (hs.2 (l.congr heq.symm .rfl)).congr' (heq.mono fun _ hn ↦ by simp [hn])⟩

/-- Positive-tail `∀ᶠ n, 0 < δ n` equals `∀ n, 1 ≤ n → 0 < δ n` in `IsWeakThreshold`. -/
theorem isWeakThreshold_iff_forall_pos_of_one_le : IsWeakThreshold P δΘ ↔
    ∀ δ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) :=
  weak_tail_iff P δΘ 1 0

/-- Positive-tail `∀ᶠ n, 0 < δ n` equals `∀ n, 1 ≤ n → 0 < δ n` in `IsRisingWeakThreshold`. -/
theorem isRisingWeakThreshold_iff_forall_pos_of_one_le : IsRisingWeakThreshold P δΘ ↔
    ∀ δ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < δ n) →
      (AsymptoticallyMuchSmaller δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 0)) ∧
      (AsymptoticallyMuchLarger δ δΘ → Tendsto (fun n ↦ P n (δ n)) atTop (𝓝 1)) :=
  weak_tail_iff P δΘ 0 1

private lemma tendsto_one_sub_iff {f : ℕ → ℝ} {a : ℝ} :
    Tendsto (fun n ↦ 1 - f n) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 (1 - a)) :=
  ⟨fun h ↦ by simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h,
    fun h ↦ by simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h⟩

/-- `δΘ` is a descending weak threshold for `1 - P` iff it is a rising weak threshold for `P`. -/
theorem isWeakThreshold_one_sub_iff_isRisingWeakThreshold :
    IsWeakThreshold (fun n x ↦ 1 - P n x) δΘ ↔ IsRisingWeakThreshold P δΘ := by
  simp only [isWeakThreshold_iff, isRisingWeakThreshold_iff, tendsto_one_sub_iff, sub_self,
    sub_zero]

/-- Additive descending strong threshold: `P n (δΘ n - ε) → 1` and `P n (δΘ n + ε) → 0`. -/
def IsStrongThreshold : Prop := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n ↦ P n (δΘ n - ε)) atTop (𝓝 1) ∧ Tendsto (fun n ↦ P n (δΘ n + ε)) atTop (𝓝 0)

theorem isStrongThreshold_def : IsStrongThreshold P δΘ = ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ P n (δΘ n - ε)) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ P n (δΘ n + ε)) atTop (𝓝 0) := rfl

@[simp, grind =] theorem isStrongThreshold_iff : IsStrongThreshold P δΘ ↔ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ P n (δΘ n - ε)) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ P n (δΘ n + ε)) atTop (𝓝 0) := Iff.rfl

/-- Multiplicative rising strong threshold for `ε ∈ (0, 1)`. -/
def IsMultiplicativeStrongThreshold : Prop := ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
  Tendsto (fun n ↦ P n ((1 - ε) * δΘ n)) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ P n ((1 + ε) * δΘ n)) atTop (𝓝 1)

theorem isMultiplicativeStrongThreshold_def : IsMultiplicativeStrongThreshold P δΘ =
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n ↦ P n ((1 - ε) * δΘ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P n ((1 + ε) * δΘ n)) atTop (𝓝 1) := rfl

@[simp, grind =] theorem isMultiplicativeStrongThreshold_iff :
    IsMultiplicativeStrongThreshold P δΘ ↔ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ P n ((1 - ε) * δΘ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P n ((1 + ε) * δΘ n)) atTop (𝓝 1) := Iff.rfl

/-- Parametric strong threshold at `α₀` along `r`. -/
def IsParamStrongThreshold (r : ℕ → ℝ → ℝ) (α₀ : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n ↦ P n (r n (α₀ - ε))) atTop (𝓝 1) ∧
  Tendsto (fun n ↦ P n (r n (α₀ + ε))) atTop (𝓝 0)

theorem isParamStrongThreshold_def (r : ℕ → ℝ → ℝ) (α₀ : ℝ) :
    IsParamStrongThreshold P r α₀ = ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n (r n (α₀ - ε))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n (r n (α₀ + ε))) atTop (𝓝 0) := rfl

@[simp, grind =] theorem isParamStrongThreshold_iff (r : ℕ → ℝ → ℝ) (α₀ : ℝ) :
    IsParamStrongThreshold P r α₀ ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n (r n (α₀ - ε))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n (r n (α₀ + ε))) atTop (𝓝 0) := Iff.rfl

/-- Parametric strong threshold at `α₀` along `r` equals additive strong threshold at `fun _ ↦ α₀`
for `fun n α ↦ P n (r n α)`. -/
theorem isParamStrongThreshold_iff_isStrongThreshold (r : ℕ → ℝ → ℝ) (α₀ : ℝ) :
    IsParamStrongThreshold P r α₀ ↔
      IsStrongThreshold (fun n α ↦ P n (r n α)) (fun _ ↦ α₀) := Iff.rfl

/-- A rising weak threshold `δΘ` induces a parametric strong threshold `α₀` along `r`. -/
theorem IsRisingWeakThreshold.isParamStrongThreshold {P : ℕ → ℝ → ℝ} {δΘ : ℕ → ℝ}
    (hP : IsRisingWeakThreshold P δΘ) {r : ℕ → ℝ → ℝ} {α₀ : ℝ}
    (hlarge : ∀ ε : ℝ, 0 < ε →
      (∀ᶠ n in atTop, 0 < r n (α₀ - ε)) ∧ AsymptoticallyMuchLarger (fun n ↦ r n (α₀ - ε)) δΘ)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      (∀ᶠ n in atTop, 0 < r n (α₀ + ε)) ∧ AsymptoticallyMuchSmaller (fun n ↦ r n (α₀ + ε)) δΘ) :
    IsParamStrongThreshold P r α₀ := fun ε hε ↦
  ⟨(hP _ (hlarge ε hε).1).2 (hlarge ε hε).2, (hP _ (hsmall ε hε).1).1 (hsmall ε hε).2⟩

/-- Positive witness: `fun _ x ↦ if x ≤ 1 then 0 else 1` has multiplicative strong threshold `1`. -/
theorem isMultiplicativeStrongThreshold_indicator_one :
    IsMultiplicativeStrongThreshold (fun _ x ↦ if x ≤ 1 then (0 : ℝ) else 1) (fun _ ↦ 1) := by
  intro ε hε; simp only [mul_one, show 1 - ε ≤ 1 by linarith [hε.1], ↓reduceIte,
    show ¬ (1 + ε ≤ 1) by linarith [hε.1]]; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private lemma tendsto_inv_nat_add_one : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The constant zero function has no eventually nonzero descending weak threshold. -/
theorem not_isWeakThreshold_zero {δΘ : ℕ → ℝ} (hδΘ : ∀ᶠ n in atTop, δΘ n ≠ 0) :
    ¬ IsWeakThreshold (fun _ _ ↦ (0 : ℝ)) δΘ := by
  intro h
  have ht : Tendsto (fun n ↦ (|δΘ n| / (n + 1 : ℝ)) / δΘ n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_inv_nat_add_one
    by_cases hn : δΘ n = 0
    · rw [hn, abs_zero, zero_div, zero_div, norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_div, abs_div, abs_abs,
        abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_div, mul_comm (n + 1 : ℝ),
        ← div_div, div_self (abs_pos.mpr hn).ne', one_div]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds
    ((h _ (hδΘ.mono fun _ hn ↦ div_pos (abs_pos.mpr hn) (by positivity))).1 ⟨hδΘ, ht⟩))

/-- The constant zero function has no rising weak threshold. -/
theorem not_isRisingWeakThreshold_zero (δΘ : ℕ → ℝ) :
    ¬ IsRisingWeakThreshold (fun _ _ ↦ (0 : ℝ)) δΘ := by
  intro h; let δ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (1 + |δΘ n|)
  have ht : Tendsto (fun n ↦ δΘ n / δ n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_inv_nat_add_one
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < δ n),
      div_le_iff₀ (by positivity)]
    calc |δΘ n| ≤ 1 + |δΘ n| := le_add_of_nonneg_left zero_le_one
      _ = (n + 1 : ℝ)⁻¹ * δ n := by simp [δ]; field_simp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds
    ((h δ (Eventually.of_forall fun _ ↦ by positivity)).2
      ⟨Eventually.of_forall fun _ ↦ by positivity, ht⟩))

/-- The constant zero function has no additive descending strong threshold. -/
theorem not_isStrongThreshold_zero (δΘ : ℕ → ℝ) : ¬ IsStrongThreshold (fun _ _ ↦ (0 : ℝ)) δΘ :=
  fun h ↦ zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) (h 1 one_pos).1)

/-- The constant zero function has no multiplicative rising strong threshold. -/
theorem not_isMultiplicativeStrongThreshold_zero (δΘ : ℕ → ℝ) :
    ¬ IsMultiplicativeStrongThreshold (fun _ _ ↦ (0 : ℝ)) δΘ := fun h ↦
  zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ)))
    (h (1 / 2) ⟨by norm_num, by norm_num⟩).2)

end Thresholds

end ProbabilityTheory

namespace SimpleGraph

open Filter MeasureTheory ProbabilityTheory Topology

section GraphPropertyThresholds

variable {V : ℕ → Type*} (μ : (n : ℕ) → ℝ → Measure (SimpleGraph (V n)))
  (Θ : (n : ℕ) → Set (SimpleGraph (V n)))

/-- Real probability `(μ n p).real (Θ n)` that `μ n p` satisfies graph property `Θ n`. -/
noncomputable def graphPropertyProb (n : ℕ) (p : ℝ) : ℝ := (μ n p).real (Θ n)

theorem graphPropertyProb_def : graphPropertyProb μ Θ = fun n p ↦ (μ n p).real (Θ n) := rfl

@[simp, grind =] theorem graphPropertyProb_apply (n : ℕ) (p : ℝ) :
    graphPropertyProb μ Θ n p = (μ n p).real (Θ n) := rfl

/-- Complement probability identity `graphPropertyProb μ Θᶜ n p = 1 - graphPropertyProb μ Θ n p`. -/
theorem graphPropertyProb_compl {n : ℕ} {p : ℝ} [IsProbabilityMeasure (μ n p)]
    (hΘ : MeasurableSet (Θ n)) :
    graphPropertyProb μ (fun k ↦ (Θ k)ᶜ) n p = 1 - graphPropertyProb μ Θ n p := by
  simp only [graphPropertyProb_apply, measureReal_compl hΘ, probReal_univ]

private lemma graphPropertyProb_empty : graphPropertyProb μ (fun _ ↦ ∅) = fun _ _ ↦ 0 := by
  ext; simp

/-- `δΘ` is a descending weak threshold for the graph property `Θ` under the random-graph law
family `μ`. -/
def IsGraphPropertyWeakThreshold (δΘ : ℕ → ℝ) : Prop := IsWeakThreshold (graphPropertyProb μ Θ) δΘ

theorem isGraphPropertyWeakThreshold_def (δΘ : ℕ → ℝ) :
    IsGraphPropertyWeakThreshold μ Θ δΘ = IsWeakThreshold (graphPropertyProb μ Θ) δΘ := rfl

@[simp, grind =] theorem isGraphPropertyWeakThreshold_iff (δΘ : ℕ → ℝ) :
    IsGraphPropertyWeakThreshold μ Θ δΘ ↔ IsWeakThreshold (graphPropertyProb μ Θ) δΘ := Iff.rfl

/-- `δΘ` is a rising weak threshold for the graph property `Θ` under the random-graph law
family `μ`. -/
def IsGraphPropertyRisingWeakThreshold (δΘ : ℕ → ℝ) : Prop :=
  IsRisingWeakThreshold (graphPropertyProb μ Θ) δΘ

theorem isGraphPropertyRisingWeakThreshold_def (δΘ : ℕ → ℝ) :
    IsGraphPropertyRisingWeakThreshold μ Θ δΘ =
      IsRisingWeakThreshold (graphPropertyProb μ Θ) δΘ := rfl

@[simp, grind =] theorem isGraphPropertyRisingWeakThreshold_iff (δΘ : ℕ → ℝ) :
    IsGraphPropertyRisingWeakThreshold μ Θ δΘ ↔
      IsRisingWeakThreshold (graphPropertyProb μ Θ) δΘ := Iff.rfl

/-- `δΘ` is an additive strong threshold for the graph property `Θ` under the random-graph law
family `μ`. -/
def IsGraphPropertyStrongThreshold (δΘ : ℕ → ℝ) : Prop :=
  IsStrongThreshold (graphPropertyProb μ Θ) δΘ

theorem isGraphPropertyStrongThreshold_def (δΘ : ℕ → ℝ) :
    IsGraphPropertyStrongThreshold μ Θ δΘ = IsStrongThreshold (graphPropertyProb μ Θ) δΘ := rfl

@[simp, grind =] theorem isGraphPropertyStrongThreshold_iff (δΘ : ℕ → ℝ) :
    IsGraphPropertyStrongThreshold μ Θ δΘ ↔ IsStrongThreshold (graphPropertyProb μ Θ) δΘ := Iff.rfl

/-- `α₀` is a parametric strong threshold for the graph property `Θ` under the reparameterized
random-graph law family `n ↦ α ↦ μ n (r n α)`. -/
def IsGraphPropertyParamStrongThreshold (r : ℕ → ℝ → ℝ) (α₀ : ℝ) : Prop :=
  IsParamStrongThreshold (graphPropertyProb μ Θ) r α₀

theorem isGraphPropertyParamStrongThreshold_def (r : ℕ → ℝ → ℝ) (α₀ : ℝ) :
    IsGraphPropertyParamStrongThreshold μ Θ r α₀ =
      IsParamStrongThreshold (graphPropertyProb μ Θ) r α₀ := rfl

@[simp, grind =] theorem isGraphPropertyParamStrongThreshold_iff (r : ℕ → ℝ → ℝ) (α₀ : ℝ) :
    IsGraphPropertyParamStrongThreshold μ Θ r α₀ ↔
      IsParamStrongThreshold (graphPropertyProb μ Θ) r α₀ := Iff.rfl

/-- A parametric strong threshold at `α₀` along `r` coincides with an additive strong threshold at
the constant sequence `fun _ ↦ α₀` under the reparameterized law `fun n α ↦ μ n (r n α)`. -/
theorem isGraphPropertyParamStrongThreshold_iff_isGraphPropertyStrongThreshold
    (r : ℕ → ℝ → ℝ) (α₀ : ℝ) : IsGraphPropertyParamStrongThreshold μ Θ r α₀ ↔
      IsGraphPropertyStrongThreshold (fun n α ↦ μ n (r n α)) Θ (fun _ ↦ α₀) := Iff.rfl

/-- Complement duality between descending and rising weak thresholds for graph properties. -/
theorem isGraphPropertyWeakThreshold_compl_iff_isGraphPropertyRisingWeakThreshold
    (hprob : ∀ n p, 0 < p → IsProbabilityMeasure (μ n p))
    (hΘ : ∀ n, MeasurableSet (Θ n)) (δΘ : ℕ → ℝ) : IsGraphPropertyWeakThreshold μ
      (fun n ↦ (Θ n)ᶜ) δΘ ↔ IsGraphPropertyRisingWeakThreshold μ Θ δΘ := by
  simp only [isGraphPropertyWeakThreshold_iff, isGraphPropertyRisingWeakThreshold_iff,
    ← isWeakThreshold_one_sub_iff_isRisingWeakThreshold, isWeakThreshold_iff]
  refine forall₂_congr fun δ hδ ↦ ?_
  have hceq : (fun n ↦ graphPropertyProb μ (fun k ↦ (Θ k)ᶜ) n (δ n)) =ᶠ[atTop]
      fun n ↦ 1 - graphPropertyProb μ Θ n (δ n) := hδ.mono fun n hn ↦ by
    have hinst := hprob n (δ n) hn; exact graphPropertyProb_compl μ Θ (hΘ n)
  rw [tendsto_congr' hceq, tendsto_congr' hceq]
end GraphPropertyThresholds

section BinomialWitnesses
open scoped unitInterval

/-- `G(V, p)` is edgeless with probability `(1 - p) ^ (Nat.card V).choose 2`. -/
theorem binomialRandom_real_eq_bot {V : Type*} [Finite V] (p : unitInterval) :
    G(V, p).real {G : SimpleGraph V | G = ⊥} = (1 - (p : ℝ)) ^ ((Nat.card V).choose 2) := by
  rw [show {G : SimpleGraph V | G = ⊥} = ({⊥} : Set (SimpleGraph V)) by ext G; simp,
    measureReal_def, binomialRandom_singleton, edgeSet_bot, Set.ncard_empty, pow_zero, one_mul,
    Nat.sub_zero, ENNReal.toReal_pow, ENNReal.coe_toReal]; simp [unitInterval.coe_symm_eq]

/-- `G(V, p)` has an edge with probability `1 - (1 - p) ^ (Nat.card V).choose 2`. -/
theorem binomialRandom_real_ne_bot {V : Type*} [Finite V] (p : unitInterval) :
    G(V, p).real {G : SimpleGraph V | G ≠ ⊥} = 1 - (1 - (p : ℝ)) ^ ((Nat.card V).choose 2) := by
  have hbot : G(V, p).real {⊥} = (1 - (p : ℝ)) ^ ((Nat.card V).choose 2) := by
    simpa [Set.ofPred_eq_eq_singleton] using binomialRandom_real_eq_bot (V := V) p
  rw [show {G : SimpleGraph V | G ≠ ⊥} = ({⊥} : Set (SimpleGraph V))ᶜ by ext G; simp,
    measureReal_compl (measurableSet_singleton ⊥), probReal_univ, hbot]

private lemma binomialRandom_ne_bot_eval (n : ℕ) (p : ℝ) :
    graphPropertyProb (fun k q ↦ G(Fin k, Set.projIcc 0 1 zero_le_one q))
      (fun k ↦ {G : SimpleGraph (Fin k) | G ≠ ⊥}) n p =
      1 - (1 - (Set.projIcc 0 1 zero_le_one p : ℝ)) ^ (n.choose 2) := by
  simpa [graphPropertyProb_apply, Nat.card_fin] using
    binomialRandom_real_ne_bot (V := Fin n) (Set.projIcc 0 1 zero_le_one p)

private lemma two_le_choose_two_bound {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
  have hnat : n ^ 2 ≤ 4 * n.choose 2 := by
    rw [Nat.choose_two_right]; have hd := (Nat.even_mul_pred_self n).two_dvd
    nlinarith [Nat.div_mul_cancel hd, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hreal : (n : ℝ) ^ 2 ≤ 4 * ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

private lemma one_sub_pow_choose_two_le_exp {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) :
    (1 - (Set.projIcc 0 1 zero_le_one p : ℝ)) ^ (n.choose 2) ≤
      Real.exp (-((n.choose 2 : ℝ) * p)) := by
  rcases le_total 1 p with hge | hle
  · rw [congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one hge), sub_self,
      zero_pow (Nat.choose_pos hn2).ne']; exact (Real.exp_pos _).le
  · rw [Set.projIcc_of_mem zero_le_one ⟨hp0, hle⟩]; dsimp only
    calc (1 - p) ^ (n.choose 2) ≤ (Real.exp (-p)) ^ (n.choose 2) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-((n.choose 2 : ℝ) * p)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- `{G | G ≠ ⊥}` in `G(Fin n, ·)` (clamped to `[0, 1]`) has rising weak threshold `n⁻²`. -/
theorem isGraphPropertyRisingWeakThreshold_ne_bot_binomialRandom :
    IsGraphPropertyRisingWeakThreshold (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p))
      (fun n ↦ {G : SimpleGraph (Fin n) | G ≠ ⊥}) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) := by
  intro δ hδ; simp_rw [binomialRandom_ne_bot_eval]; refine ⟨fun hsmall ↦ ?_, fun hlarge ↦ ?_⟩
  · have hprod : Tendsto (fun n ↦ δ n * (n : ℝ) ^ 2) atTop (𝓝 0) :=
      hsmall.2.congr fun n ↦ by rw [div_inv_eq_mul]
    have hδlt1 : ∀ᶠ n in atTop, δ n ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hδ,
        hprod.eventually (ge_mem_nhds one_pos)] with n hn1 _ _
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn1
      nlinarith
    refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.mpr <| pow_le_one₀
      (sub_nonneg.mpr (Set.projIcc 0 1 zero_le_one (δ n)).property.2)
      (sub_le_self 1 (Set.projIcc 0 1 zero_le_one (δ n)).property.1)) ?_ hprod
    filter_upwards [hδ, hδlt1] with n hn0 hn1
    rw [Set.projIcc_of_mem zero_le_one ⟨hn0.le, hn1⟩]; dsimp only
    have hbern : 1 - (n.choose 2 : ℝ) * δ n ≤ (1 - δ n) ^ (n.choose 2) := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -δ n) (by linarith) (n.choose 2)
    have hchoose : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by
      rw [Nat.choose_two_right]; exact (Nat.div_le_self _ 2).trans (by nlinarith [Nat.sub_le n 1]) :
      n.choose 2 ≤ n ^ 2)
    nlinarith
  · have hmul : Tendsto (fun n ↦ δ n * (n : ℝ) ^ 2) atTop atTop :=
      (hlarge.tendsto_inv_div_atTop ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by positivity)
        hδ).congr fun n ↦ by rw [div_inv_eq_mul]
    have hexp_arg : Tendsto (fun n ↦ -((n.choose 2 : ℝ) * δ n)) atTop atBot := by
      rw [tendsto_neg_atBot_iff]
      refine tendsto_atTop_mono' atTop ?_ (hmul.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [eventually_ge_atTop 2, hδ] with n hn2 _
      have hb := two_le_choose_two_bound hn2; nlinarith
    simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub (squeeze_zero'
      (Eventually.of_forall fun n ↦ pow_nonneg (by
        linarith [(Set.projIcc 0 1 zero_le_one (δ n)).property.2]) _)
      (by filter_upwards [eventually_ge_atTop 2, hδ] with n hn2 hn0
          exact one_sub_pow_choose_two_le_exp hn2 hn0.le)
      (Real.tendsto_exp_atBot.comp hexp_arg))

/-- Being edgeless (`G = ⊥`) in `G(Fin n, ·)` has descending weak threshold `n⁻²`. -/
theorem isGraphPropertyWeakThreshold_eq_bot_binomialRandom : IsGraphPropertyWeakThreshold
    (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p))
    (fun n ↦ {G : SimpleGraph (Fin n) | G = ⊥}) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) := by
  rw [show (fun n ↦ {G : SimpleGraph (Fin n) | G = ⊥}) =
      fun n ↦ ({G : SimpleGraph (Fin n) | G ≠ ⊥})ᶜ by ext n G; simp]
  exact (isGraphPropertyWeakThreshold_compl_iff_isGraphPropertyRisingWeakThreshold _ _
    (fun _ _ _ ↦ inferInstance) (fun n ↦ (measurableSet_singleton _).compl) _).mpr
    isGraphPropertyRisingWeakThreshold_ne_bot_binomialRandom

/-- Along `r n α = n ^ (-α)`, `{G | G ≠ ⊥}` in `G(Fin n, ·)` has parametric strong threshold `2`. -/
theorem isGraphPropertyParamStrongThreshold_ne_bot_binomialRandom :
    IsGraphPropertyParamStrongThreshold (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p))
      (fun n ↦ {G : SimpleGraph (Fin n) | G ≠ ⊥}) (fun n α ↦ (n : ℝ) ^ (-α)) 2 := by
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) =ᶠ[atTop] fun n ↦ ((n : ℝ) ^ 2)⁻¹ :=
    (eventually_ge_atTop (1 : ℕ)).mono fun n _ ↦ by
      dsimp only; rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
  have hpos : ∀ α : ℝ, ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-α) := fun _ ↦
    (eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _
  exact isGraphPropertyRisingWeakThreshold_ne_bot_binomialRandom.isParamStrongThreshold
    (fun ε hε ↦ ⟨hpos _, (asymptoticallyMuchLarger_rpow_neg (sub_lt_self 2 hε)).congr .rfl heq⟩)
    (fun ε hε ↦ ⟨hpos _,
      (asymptoticallyMuchSmaller_rpow_neg (lt_add_of_pos_right 2 hε)).congr .rfl heq⟩)

/-- `n⁻²` is not a multiplicative strong threshold for `{G | G ≠ ⊥}` in `G(Fin n, ·)`. -/
theorem not_isGraphPropertyMultiplicativeStrongThreshold_ne_bot_binomialRandom :
    ¬ IsMultiplicativeStrongThreshold (graphPropertyProb
        (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p))
        (fun n ↦ {G : SimpleGraph (Fin n) | G ≠ ⊥})) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) := by
  intro h
  have hlb : ∀ᶠ n in atTop, 1 - Real.exp (-1 / 8) ≤ graphPropertyProb
      (fun k q ↦ G(Fin k, Set.projIcc 0 1 zero_le_one q))
      (fun k ↦ {G : SimpleGraph (Fin k) | G ≠ ⊥}) n ((1 - (1 / 2 : ℝ)) * ((n : ℝ) ^ 2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    rw [binomialRandom_ne_bot_eval]
    have hpow : (1 - (Set.projIcc 0 1 zero_le_one
        ((1 - (1 / 2 : ℝ)) * ((n : ℝ) ^ 2)⁻¹) : ℝ)) ^ (n.choose 2) ≤ Real.exp (-1 / 8) := by
      refine (one_sub_pow_choose_two_le_exp hn2 (by positivity)).trans (Real.exp_le_exp.mpr ?_)
      have hb := two_le_choose_two_bound hn2; have hinv : 0 < ((n : ℝ) ^ 2)⁻¹ := by positivity
      nlinarith [mul_inv_cancel₀ (by positivity : (n : ℝ) ^ 2 ≠ 0)]
    linarith
  have hlim : 1 - Real.exp (-1 / 8) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (h (1 / 2) ⟨by norm_num, by norm_num⟩).1 hlb
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 8 : ℝ) < 0)]

/-- The empty graph property has no rising weak threshold in `G(Fin n, ·)`. -/
theorem not_isGraphPropertyRisingWeakThreshold_empty_binomialRandom (δΘ : ℕ → ℝ) :
    ¬ IsGraphPropertyRisingWeakThreshold (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p))
      (fun _ ↦ ∅) δΘ := by
  simpa only [isGraphPropertyRisingWeakThreshold_iff, graphPropertyProb_empty] using
    not_isRisingWeakThreshold_zero δΘ

/-- The empty graph property has no eventually nonzero descending weak threshold in `G(Fin n, ·)`.
-/
theorem not_isGraphPropertyWeakThreshold_empty_binomialRandom {δΘ : ℕ → ℝ}
    (hδΘ : ∀ᶠ n in atTop, δΘ n ≠ 0) : ¬ IsGraphPropertyWeakThreshold
      (fun n p ↦ G(Fin n, Set.projIcc 0 1 zero_le_one p)) (fun _ ↦ ∅) δΘ := by
  simpa only [isGraphPropertyWeakThreshold_iff, graphPropertyProb_empty] using
    not_isWeakThreshold_zero hδΘ
end BinomialWitnesses
end SimpleGraph
