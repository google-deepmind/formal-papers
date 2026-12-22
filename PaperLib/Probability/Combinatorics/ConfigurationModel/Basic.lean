module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.UniformOn

import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Configuration Model: Labelled Half-Edge Pairings and Prescribed-Degree Graphs

This module develops the foundational combinatorial and measure-theoretic API for the Bollobás
configuration model of random graphs with a prescribed degree sequence `d : V → ℕ` on a finite
vertex type `V`:

1. **Half-edges and fixed-point-free involutions (pairings)**: the labelled half-edge type
   `SimpleGraph.HalfEdge d := Σ v : V, Fin (d v)`, fixed-point-free involutions
   `SimpleGraph.IsPairing`, the finite pairing space `SimpleGraph.pairingFinset`, restriction and
   extension across a paired subset (`SimpleGraph.extendPairing`,
   `SimpleGraph.restrictPairingOnCompl`), exact enumeration
   `#(pairingFinset α) = (2k - 1)‼ = ∏ j ∈ Finset.range k, (2 * j + 1)` when
   `Fintype.card α = 2 * k`, and nonemptiness iff `Even (Fintype.card α)`.
2. **Simple pairings, induced simple graphs, and the exact fiber theorem**: loop-free and
   parallel-edge-free pairings `SimpleGraph.IsSimplePairing`, the induced simple graph
   `SimpleGraph.pairingToSimpleGraph`, degree preservation, the prescribed-degree graph class
   `SimpleGraph.prescribedDegreeSet`, and the exact fiber cardinality
   `#(simplePairingFiber d G) = ∏ v, (d v)!` for every simple graph `G` with degree sequence `d`.
3. **Canonical measures and conditioning equivalence**: the uniform pairing measure
   `SimpleGraph.uniformPairingMeasure`, the configuration pairing measure
   `SimpleGraph.configPairingMeasure`, the uniform prescribed-degree graph law
   `SimpleGraph.uniformPrescribedDegreeMeasure`, and the exact conditioning equivalence showing that
   conditioning `configPairingMeasure d` on `IsSimplePairing` and pushing forward along
   `pairingToSimpleGraph` yields `uniformPrescribedDegreeMeasure d`.
4. **Sequential uniform pairing property**: conditioning a uniform pairing on a fixed partial
   pairing (in particular, on `k` revealed disjoint pairs) leaves a uniformly distributed pairing on
   the complementary half-edges, and the exact probability that `k` disjoint pairs appear is
   `1 / ∏ j ∈ Finset.range k, (L - 1 - 2 * j)`.
5. **Residual-edge switching upper bound**: for any degree sequence `r : V → ℕ` with total degree
   `L = ∑ v, r v`, maximum degree `Δ = Finset.univ.sup r`, `8 * Δ ^ 2 < L`, and vertices `u, v`,
   switching double-counting yields
   `(uniformPrescribedDegreeMeasure r).real {G | G.Adj u v} ≤ r u * r v / (L - 8 * Δ ^ 2)`.
6. **Nontrivial witnesses**: explicit positive and negative witnesses on `Fin 4` with
   `d = fun _ ↦ 2` and an active witness on `Fin 10` with `r = fun _ ↦ 1`
   satisfying `8 * Δ ^ 2 < L`.

## Main declarations

- `SimpleGraph.HalfEdge`, `SimpleGraph.card_halfEdge`, `SimpleGraph.IsPairing`,
  `SimpleGraph.isPairing_iff`, `SimpleGraph.pairingFinset`, `SimpleGraph.mem_pairingFinset`,
  `SimpleGraph.extendPairing`, `SimpleGraph.restrictPairingOnCompl`,
  `SimpleGraph.card_pairingFinset_eq_prod`, `SimpleGraph.card_pairingFinset`,
  `SimpleGraph.card_pairingFinset_of_odd`, `SimpleGraph.pairingFinset_nonempty_iff`,
  `SimpleGraph.exists_isPairing_iff`.
- `SimpleGraph.IsSimplePairing`, `SimpleGraph.isSimplePairing_iff`,
  `SimpleGraph.pairingToSimpleGraph`, `SimpleGraph.pairingToSimpleGraph_adj`,
  `SimpleGraph.IsPairing.pairingToSimpleGraph_adj`,
  `SimpleGraph.IsSimplePairing.pairingToSimpleGraph_adj`,
  `SimpleGraph.IsSimplePairing.degree_pairingToSimpleGraph`, `SimpleGraph.prescribedDegreeSet`,
  `SimpleGraph.simplePairingFiber`, `SimpleGraph.card_simplePairingFiber`.
- `SimpleGraph.uniformPairingMeasure`, `SimpleGraph.configPairingMeasure`,
  `SimpleGraph.uniformPrescribedDegreeMeasure`,
  `SimpleGraph.isProbabilityMeasure_uniformPairingMeasure`,
  `SimpleGraph.isProbabilityMeasure_configPairingMeasure`,
  `SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure`,
  `SimpleGraph.map_cond_isSimplePairing_configPairingMeasure`.
- `SimpleGraph.map_restrictPairingOnCompl_cond_uniformPairingMeasure`,
  `SimpleGraph.map_restrictPairingOnCompl_cond_uniformPairingMeasure_pairs`,
  `SimpleGraph.uniformPairingMeasure_pairs`, `SimpleGraph.uniformPairingMeasure_real_pairs`,
  `SimpleGraph.uniformPairingMeasure_real_pair`.
- `SimpleGraph.uniformPrescribedDegreeMeasure_real_adj_le`.
- `SimpleGraph.exists_nontrivial_isPairing_witness`,
  `SimpleGraph.exists_nontrivial_isSimplePairing_witness`,
  `SimpleGraph.exists_nontrivial_switching_bound_witness`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Half-edges and fixed-point-free involutions (pairings) -/

section HalfEdgeAndPairing

/-- The type of labelled half-edges for a degree sequence `d : V → ℕ`: each vertex `v : V` carries
`d v` labelled half-edges `⟨v, i⟩` with `i : Fin (d v)`. -/
abbrev HalfEdge {V : Type*} (d : V → ℕ) : Type _ :=
  Σ v : V, Fin (d v)

/-- The total number of labelled half-edges equals the sum of degrees `∑ v, d v`. -/
theorem card_halfEdge {V : Type*} [Fintype V] (d : V → ℕ) :
    Fintype.card (HalfEdge d) = ∑ v : V, d v := by
  simp [Fintype.card_sigma]

/-- A permutation `σ : Equiv.Perm α` is a *pairing* (perfect matching) if it is a fixed-point-free
involution: `σ (σ x) = x` and `σ x ≠ x` for every `x : α`. -/
def IsPairing {α : Type*} (σ : Equiv.Perm α) : Prop :=
  (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x)

/-- Definitional equality for `SimpleGraph.IsPairing`. -/
theorem isPairing_def {α : Type*} (σ : Equiv.Perm α) :
    IsPairing σ = ((∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x)) := rfl

/-- Characterization of `SimpleGraph.IsPairing`. -/
theorem isPairing_iff {α : Type*} {σ : Equiv.Perm α} :
    IsPairing σ ↔ (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := Iff.rfl

instance instDecidableIsPairing {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Decidable (IsPairing σ) :=
  inferInstanceAs (Decidable ((∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x)))

theorem IsPairing.involutive {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ) :
    Function.Involutive σ := hσ.1

theorem IsPairing.apply_apply {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ) (x : α) :
    σ (σ x) = x := hσ.1 x

theorem IsPairing.apply_ne {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ) (x : α) :
    σ x ≠ x := hσ.2 x

theorem IsPairing.symm_eq {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ) :
    σ.symm = σ := by
  ext x
  exact σ.symm_apply_eq.mpr (hσ.apply_apply x).symm

theorem IsPairing.apply_eq_iff {α : Type*} {σ : Equiv.Perm α} (hσ : IsPairing σ) {x y : α} :
    σ x = y ↔ σ y = x :=
  ⟨fun h ↦ h ▸ hσ.apply_apply x, fun h ↦ h ▸ hσ.apply_apply y⟩

/-- Conjugation by an equivalence `e : α ≃ β` preserves `IsPairing`. -/
@[simp]
theorem isPairing_permCongr_iff {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    IsPairing (e.permCongr σ) ↔ IsPairing σ := by
  simp only [isPairing_iff, Equiv.permCongr_apply]
  constructor
  · rintro ⟨hinv, hne⟩
    refine ⟨fun x ↦ ?_, fun x hx ↦ hne (e x) (by simp [hx])⟩
    simpa using hinv (e x)
  · rintro ⟨hinv, hne⟩
    refine ⟨fun y ↦ by simp [hinv], fun y hy ↦ hne (e.symm y) (e.injective (by simpa using hy))⟩

/-- On an empty type, every permutation is vacuously a pairing. -/
theorem IsPairing.of_isEmpty {α : Type*} [IsEmpty α] (σ : Equiv.Perm α) : IsPairing σ :=
  ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

/-- The finite set of all fixed-point-free involutions (pairings) on a finite type `α`. -/
def pairingFinset (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) :=
  Finset.univ.filter IsPairing

/-- Definitional equality for `SimpleGraph.pairingFinset`. -/
theorem pairingFinset_def (α : Type*) [Fintype α] [DecidableEq α] :
    pairingFinset α = Finset.univ.filter IsPairing := rfl

@[simp, grind =]
theorem mem_pairingFinset {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} :
    σ ∈ pairingFinset α ↔ IsPairing σ := by
  simp [pairingFinset_def]

/-- Equivalent finite types have the same number of pairings. -/
theorem card_pairingFinset_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    #(pairingFinset α) = #(pairingFinset β) := by
  refine Finset.card_bij (fun σ _ ↦ e.permCongr σ) ?_ ?_ ?_
  · intro σ hσ
    exact mem_pairingFinset.mpr ((isPairing_permCongr_iff e σ).mpr (mem_pairingFinset.mp hσ))
  · intro _ _ _ _ h
    exact e.permCongr.injective h
  · intro τ hτ
    refine ⟨e.symm.permCongr τ, ?_, by ext y; simp⟩
    exact mem_pairingFinset.mpr ((isPairing_permCongr_iff e.symm τ).mpr (mem_pairingFinset.mp hτ))

/-- Extending a permutation `ρ` on a finite subset `S ⊆ α` and a permutation `τ` on its complement
`{x // x ∉ S}` to a permutation of `α`. -/
def extendPairing {α : Type*} [DecidableEq α] (S : Finset α)
    (ρ : Equiv.Perm {x : α // x ∈ S}) (τ : Equiv.Perm {x : α // x ∉ S}) : Equiv.Perm α where
  toFun x := if hx : x ∈ S then (ρ ⟨x, hx⟩).val else (τ ⟨x, hx⟩).val
  invFun x := if hx : x ∈ S then (ρ.symm ⟨x, hx⟩).val else (τ.symm ⟨x, hx⟩).val
  left_inv x := by
    by_cases hx : x ∈ S
    · simp [hx, (ρ ⟨x, hx⟩).property]
    · simp [hx, (τ ⟨x, hx⟩).property]
  right_inv x := by
    by_cases hx : x ∈ S
    · simp [hx, (ρ.symm ⟨x, hx⟩).property]
    · simp [hx, (τ.symm ⟨x, hx⟩).property]

@[simp, grind =]
theorem extendPairing_apply_of_mem {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Equiv.Perm {x : α // x ∈ S}) (τ : Equiv.Perm {x : α // x ∉ S}) {x : α} (hx : x ∈ S) :
    extendPairing S ρ τ x = (ρ ⟨x, hx⟩).val := by
  simp [extendPairing, hx]

@[simp, grind =]
theorem extendPairing_apply_of_not_mem {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Equiv.Perm {x : α // x ∈ S}) (τ : Equiv.Perm {x : α // x ∉ S}) {x : α} (hx : x ∉ S) :
    extendPairing S ρ τ x = (τ ⟨x, hx⟩).val := by
  simp [extendPairing, hx]

/-- `extendPairing S ρ τ` is a pairing iff both `ρ` and `τ` are pairings. -/
@[simp]
theorem isPairing_extendPairing_iff {α : Type*} [DecidableEq α] {S : Finset α}
    (ρ : Equiv.Perm {x : α // x ∈ S}) (τ : Equiv.Perm {x : α // x ∉ S}) :
    IsPairing (extendPairing S ρ τ) ↔ IsPairing ρ ∧ IsPairing τ := by
  constructor
  · intro ⟨hinv, hne⟩
    refine ⟨⟨fun x ↦ Subtype.ext (by simpa [x.property, (ρ x).property] using hinv x.val),
        fun x hx ↦ hne x.val (by simpa [x.property] using congrArg Subtype.val hx)⟩,
      ⟨fun x ↦ Subtype.ext (by simpa [x.property, (τ x).property] using hinv x.val),
        fun x hx ↦ hne x.val (by simpa [x.property] using congrArg Subtype.val hx)⟩⟩
  · rintro ⟨hρ, hτ⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ S
      · simp [hx, (ρ ⟨x, hx⟩).property, hρ.apply_apply]
      · simp [hx, (τ ⟨x, hx⟩).property, hτ.apply_apply]
    · by_cases hx : x ∈ S
      · simp only [extendPairing_apply_of_mem _ _ hx]
        exact fun heq ↦ hρ.apply_ne ⟨x, hx⟩ (Subtype.ext heq)
      · simp only [extendPairing_apply_of_not_mem _ _ hx]
        exact fun heq ↦ hτ.apply_ne ⟨x, hx⟩ (Subtype.ext heq)

/-- Restricting a permutation `σ : Equiv.Perm α` to the complement `{x : α // x ∉ S}` whenever `σ`
preserves `S` (and returning `1` otherwise). -/
noncomputable def restrictPairingOnCompl {α : Type*} (S : Finset α)
    (σ : Equiv.Perm α) : Equiv.Perm {x : α // x ∉ S} := by
  classical
  exact if h : ∀ x : α, σ x ∈ S ↔ x ∈ S then
    { toFun := fun x ↦ ⟨σ x.val, fun hx ↦ x.property ((h x.val).mp hx)⟩
      invFun := fun x ↦
        ⟨σ.symm x.val, fun hx ↦ x.property (σ.apply_symm_apply x.val ▸ (h (σ.symm x.val)).mpr hx)⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.val) }
  else 1

/-- Value of `restrictPairingOnCompl S σ` when `σ` preserves membership in `S`. -/
theorem restrictPairingOnCompl_apply {α : Type*} {S : Finset α} {σ : Equiv.Perm α}
    (h : ∀ x : α, σ x ∈ S ↔ x ∈ S) (x : {x : α // x ∉ S}) :
    (restrictPairingOnCompl S σ x).val = σ x.val := by
  classical
  simp [restrictPairingOnCompl, h]

/-- `restrictPairingOnCompl S` is a left inverse to `extendPairing S ρ`. -/
@[simp]
theorem restrictPairingOnCompl_extendPairing {α : Type*} [DecidableEq α] (S : Finset α)
    (ρ : Equiv.Perm {x : α // x ∈ S}) (τ : Equiv.Perm {x : α // x ∉ S}) :
    restrictPairingOnCompl S (extendPairing S ρ τ) = τ := by
  have hpres : ∀ x : α, extendPairing S ρ τ x ∈ S ↔ x ∈ S := fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx, (ρ ⟨x, hx⟩).property]
    · simp [hx, (τ ⟨x, hx⟩).property]
  ext x
  rw [restrictPairingOnCompl_apply hpres, extendPairing_apply_of_not_mem _ _ x.property]

private lemma preserves_of_isPairing_agreesOn {α : Type*} {S : Finset α}
    {ρ : Equiv.Perm {x : α // x ∈ S}} {σ : Equiv.Perm α}
    (hσ : IsPairing σ) (hag : ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val) :
    ∀ x : α, σ x ∈ S ↔ x ∈ S := by
  intro x
  refine ⟨fun hσx ↦ ?_, fun hx ↦ by rw [hag ⟨x, hx⟩]; exact (ρ ⟨x, hx⟩).property⟩
  have h := hag ⟨σ x, hσx⟩
  rw [hσ.apply_apply] at h
  exact h ▸ (ρ ⟨σ x, hσx⟩).property

/-- `restrictPairingOnCompl S` restricts to a bijection from pairings on `α` agreeing with a fixed
pairing `ρ` on `S` onto all pairings on `{x : α // x ∉ S}`. -/
theorem bijOn_restrictPairingOnCompl {α : Type*} {S : Finset α}
    {ρ : Equiv.Perm {x : α // x ∈ S}} (hρ : IsPairing ρ) :
    Set.BijOn (restrictPairingOnCompl S)
      {σ : Equiv.Perm α | IsPairing σ ∧ ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val}
      {τ : Equiv.Perm {x : α // x ∉ S} | IsPairing τ} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro σ ⟨hσ, hag⟩
    have hpres := preserves_of_isPairing_agreesOn hσ hag
    refine ⟨fun x ↦ Subtype.ext ?_, fun x heq ↦ hσ.apply_ne x.val ?_⟩
    · rw [restrictPairingOnCompl_apply hpres, restrictPairingOnCompl_apply hpres, hσ.apply_apply]
    · simpa [restrictPairingOnCompl_apply hpres] using congrArg Subtype.val heq
  · rintro σ₁ ⟨hσ₁, hag₁⟩ σ₂ ⟨hσ₂, hag₂⟩ hEq
    have hpres₁ := preserves_of_isPairing_agreesOn hσ₁ hag₁
    have hpres₂ := preserves_of_isPairing_agreesOn hσ₂ hag₂
    ext x
    by_cases hx : x ∈ S
    · rw [hag₁ ⟨x, hx⟩, hag₂ ⟨x, hx⟩]
    · have h := congrArg (fun τ : Equiv.Perm {y : α // y ∉ S} ↦ (τ ⟨x, hx⟩).val) hEq
      rwa [restrictPairingOnCompl_apply hpres₁, restrictPairingOnCompl_apply hpres₂] at h
  · intro τ hτ
    refine ⟨extendPairing S ρ τ, ⟨(isPairing_extendPairing_iff ρ τ).mpr ⟨hρ, hτ⟩,
      fun x ↦ extendPairing_apply_of_mem ρ τ x.property⟩,
      restrictPairingOnCompl_extendPairing S ρ τ⟩

/-- The number of pairings on `α` agreeing with a fixed pairing `ρ` on `S` equals the number of
pairings on the complement `{x : α // x ∉ S}`. -/
theorem card_pairingFinset_filter_agreesOn {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {ρ : Equiv.Perm {x : α // x ∈ S}} (hρ : IsPairing ρ) :
    #((pairingFinset α).filter (fun σ ↦ ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val)) =
      #(pairingFinset {x : α // x ∉ S}) := by
  have hbij := bijOn_restrictPairingOnCompl hρ
  refine Finset.card_bij (fun σ _ ↦ restrictPairingOnCompl S σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, mem_pairingFinset] at hσ
    exact mem_pairingFinset.mpr (hbij.mapsTo hσ)
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    simp only [Finset.mem_filter, mem_pairingFinset] at hσ₁ hσ₂
    exact hbij.injOn hσ₁ hσ₂ hEq
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn (mem_pairingFinset.mp hτ)
    exact ⟨σ, Finset.mem_filter.mpr ⟨mem_pairingFinset.mpr hσ.1, hσ.2⟩, rfl⟩

/-- Any finite type admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_isPairing {α : Type*} [Fintype α] {σ : Equiv.Perm α} (hσ : IsPairing σ) :
    Even (Fintype.card α) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A : Finset α := Finset.univ.filter (fun x ↦ e x < e (σ x))
  let B : Finset α := Finset.univ.filter (fun x ↦ e (σ x) < e x)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact lt_asymm hxA hxB
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne fun h ↦ hσ.apply_ne x (e.injective h).symm
  have hcardAB : #A = #B := by
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [hσ.apply_apply]
    · intro y hy
      refine ⟨σ y, ?_, hσ.apply_apply y⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rwa [hσ.apply_apply]
  refine ⟨#A, ?_⟩
  have htot : Fintype.card α = #A + #B := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- A finite type of odd cardinality has no pairings. -/
theorem card_pairingFinset_of_odd {α : Type*} [Fintype α] [DecidableEq α]
    (hodd : Odd (Fintype.card α)) : #(pairingFinset α) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  exact (Nat.not_even_iff_odd.mpr hodd) (even_card_of_isPairing (mem_pairingFinset.mp hσ))

private def pairSwapOnTwo {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Equiv.Perm {x : α // x ∈ ({a, b} : Finset α)} where
  toFun x := if x.val = a then ⟨b, by simp⟩ else ⟨a, by simp⟩
  invFun x := if x.val = a then ⟨b, by simp⟩ else ⟨a, by simp⟩
  left_inv x := Subtype.ext <| by
    rcases Finset.mem_insert.mp x.property with h | h
    · simp [h, hab.symm]
    · simp [Finset.mem_singleton.mp h, hab.symm]
  right_inv x := Subtype.ext <| by
    rcases Finset.mem_insert.mp x.property with h | h
    · simp [h, hab.symm]
    · simp [Finset.mem_singleton.mp h, hab.symm]

private lemma isPairing_pairSwapOnTwo {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    IsPairing (pairSwapOnTwo hab) := by
  refine ⟨fun x ↦ (pairSwapOnTwo hab).left_inv x, fun x heq ↦ ?_⟩
  have hval := congrArg Subtype.val heq
  rcases Finset.mem_insert.mp x.property with h | h
  · simp [pairSwapOnTwo, h, hab.symm] at hval
  · simp [pairSwapOnTwo, Finset.mem_singleton.mp h, hab, hab.symm] at hval

/-- Exact pairing count as an odd product: if `Fintype.card α = 2 * k`, then
`#(pairingFinset α) = ∏ j ∈ Finset.range k, (2 * j + 1)`. -/
theorem card_pairingFinset_eq_prod :
    ∀ {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * k →
      #(pairingFinset α) = ∏ j ∈ Finset.range k, (2 * j + 1)
  | 0, α, _, _, hcard => by
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have huniv : pairingFinset α = Finset.univ := by
      ext σ
      exact ⟨fun _ ↦ Finset.mem_univ σ, fun _ ↦ mem_pairingFinset.mpr (IsPairing.of_isEmpty σ)⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, hcard]
    simp
  | k + 1, α, _, _, hcard => by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm α ↦ σ a)
        (pairingFinset α : Set (Equiv.Perm α)) ((Finset.univ.erase a : Finset α) : Set α) :=
      fun σ hσ ↦ Finset.mem_erase.mpr ⟨(mem_pairingFinset.mp hσ).apply_ne a, Finset.mem_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ b ∈ Finset.univ.erase a,
        #((pairingFinset α).filter (fun σ ↦ σ a = b)) = ∏ j ∈ Finset.range k, (2 * j + 1) := by
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hfilt : (pairingFinset α).filter (fun σ ↦ σ a = b) =
          (pairingFinset α).filter
            (fun σ ↦ ∀ x : {x : α // x ∈ ({a, b} : Finset α)},
              σ x.val = (pairSwapOnTwo hab x).val) := by
        ext σ
        simp only [Finset.mem_filter, mem_pairingFinset]
        refine ⟨fun ⟨hσ, hσa⟩ ↦ ⟨hσ, fun x ↦ ?_⟩, fun ⟨hσ, hall⟩ ↦ ⟨hσ, ?_⟩⟩
        · rcases Finset.mem_insert.mp x.property with h | h
          · simp [pairSwapOnTwo, h, hσa]
          · simp [pairSwapOnTwo, Finset.mem_singleton.mp h, hab.symm, hσ.apply_eq_iff.mp hσa]
        · simpa [pairSwapOnTwo] using hall ⟨a, by simp⟩
      rw [hfilt, card_pairingFinset_filter_agreesOn (isPairing_pairSwapOnTwo hab)]
      apply card_pairingFinset_eq_prod
      have hS : #({a, b} : Finset α) = 2 := Finset.card_pair hab
      have hcompl : Fintype.card {x : α // x ∉ ({a, b} : Finset α)} =
          Fintype.card α - #({a, b} : Finset α) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, smul_eq_mul, Finset.prod_range_succ, mul_comm]
    congr 1
    omega

/-- Exact pairing count as a double factorial: if `Fintype.card α = 2 * k`, then
`#(pairingFinset α) = (2 * k - 1)‼`. -/
theorem card_pairingFinset {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) :
    #(pairingFinset α) = (2 * k - 1)‼ := by
  rw [card_pairingFinset_eq_prod hcard]
  cases k with
  | zero => simp
  | succ n =>
    have h : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h, Nat.doubleFactorial_eq_prod_odd, Finset.prod_range_succ']
    simp

/-- `pairingFinset α` is nonempty if and only if `Fintype.card α` is even. -/
theorem pairingFinset_nonempty_iff {α : Type*} [Fintype α] [DecidableEq α] :
    (pairingFinset α).Nonempty ↔ Even (Fintype.card α) := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ even_card_of_isPairing (mem_pairingFinset.mp hσ), fun ⟨k, hk⟩ ↦ ?_⟩
  rw [← Finset.card_pos, card_pairingFinset (by omega : Fintype.card α = 2 * k)]
  exact Nat.doubleFactorial_pos _

/-- A finite type admits a pairing if and only if its cardinality is even. -/
theorem exists_isPairing_iff {α : Type*} [Fintype α] :
    (∃ σ : Equiv.Perm α, IsPairing σ) ↔ Even (Fintype.card α) := by
  classical
  simpa [Finset.Nonempty] using pairingFinset_nonempty_iff (α := α)

end HalfEdgeAndPairing

/-! ### 2. Simple pairings, induced simple graphs, and the exact fiber theorem -/

section SimplePairingAndFiber

/-- A permutation `σ : Equiv.Perm (HalfEdge d)` is a *simple pairing* if it is a pairing with no
self-loops (`(σ x).1 ≠ x.1`) and no parallel edges (`x.1 = y.1 → (σ x).1 = (σ y).1 → x = y`). -/
def IsSimplePairing {V : Type*} {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) : Prop :=
  IsPairing σ ∧ (∀ x, (σ x).1 ≠ x.1) ∧ (∀ x y, x.1 = y.1 → (σ x).1 = (σ y).1 → x = y)

/-- Definitional equality for `SimpleGraph.IsSimplePairing`. -/
theorem isSimplePairing_def {V : Type*} {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) :
    IsSimplePairing σ =
      (IsPairing σ ∧ (∀ x, (σ x).1 ≠ x.1) ∧ (∀ x y, x.1 = y.1 → (σ x).1 = (σ y).1 → x = y)) :=
  rfl

/-- Characterization of `SimpleGraph.IsSimplePairing`. -/
@[simp, grind =]
theorem isSimplePairing_iff {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)} :
    IsSimplePairing σ ↔
      IsPairing σ ∧ (∀ x, (σ x).1 ≠ x.1) ∧ (∀ x y, x.1 = y.1 → (σ x).1 = (σ y).1 → x = y) :=
  Iff.rfl

instance instDecidableIsSimplePairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) : Decidable (IsSimplePairing σ) :=
  inferInstanceAs
    (Decidable
      (IsPairing σ ∧ (∀ x, (σ x).1 ≠ x.1) ∧ (∀ x y, x.1 = y.1 → (σ x).1 = (σ y).1 → x = y)))

theorem IsSimplePairing.isPairing {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) : IsPairing σ := hσ.1

theorem IsSimplePairing.fst_apply_ne {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) (x : HalfEdge d) : (σ x).1 ≠ x.1 := hσ.2.1 x

theorem IsSimplePairing.eq_of_fst_eq {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) {x y : HalfEdge d} (h1 : x.1 = y.1) (h2 : (σ x).1 = (σ y).1) :
    x = y := hσ.2.2 x y h1 h2

/-- In a simple pairing, the partner-vertex map on the half-edges incident to `u` is injective. -/
theorem IsSimplePairing.fst_apply_inj {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) (u : V) :
    Function.Injective (fun h : Fin (d u) ↦ (σ ⟨u, h⟩).1) := by
  intro h₁ h₂ heq
  have h := hσ.eq_of_fst_eq (x := ⟨u, h₁⟩) (y := ⟨u, h₂⟩) rfl heq
  exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- The simple graph induced by a permutation `σ : Equiv.Perm (HalfEdge d)` on `V`: distinct
vertices `u ≠ v` are adjacent iff some half-edge of `u` is sent to `v` or some half-edge of `v` is
sent to `u`. On pairings (`IsPairing σ`), this simplifies to `u ≠ v ∧ ∃ h, (σ ⟨u, h⟩).1 = v`. -/
def pairingToSimpleGraph {V : Type*} {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ((∃ h : Fin (d u), (σ ⟨u, h⟩).1 = v) ∨ (∃ h : Fin (d v), (σ ⟨v, h⟩).1 = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem pairingToSimpleGraph_adj {V : Type*} {d : V → ℕ} (σ : Equiv.Perm (HalfEdge d)) (u v : V) :
    (pairingToSimpleGraph σ).Adj u v ↔
      u ≠ v ∧ ((∃ h : Fin (d u), (σ ⟨u, h⟩).1 = v) ∨ (∃ h : Fin (d v), (σ ⟨v, h⟩).1 = u)) :=
  Iff.rfl

instance instDecidableRelPairingToSimpleGraph {V : Type*} [DecidableEq V] {d : V → ℕ}
    (σ : Equiv.Perm (HalfEdge d)) : DecidableRel (pairingToSimpleGraph σ).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      (u ≠ v ∧ ((∃ h : Fin (d u), (σ ⟨u, h⟩).1 = v) ∨ (∃ h : Fin (d v), (σ ⟨v, h⟩).1 = u))))

/-- For a pairing `σ`, `u` and `v` are adjacent in `pairingToSimpleGraph σ` iff `u ≠ v` and some
half-edge of `u` is paired with a half-edge of `v`. -/
theorem IsPairing.pairingToSimpleGraph_adj {V : Type*} {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) {u v : V} :
    (pairingToSimpleGraph σ).Adj u v ↔ u ≠ v ∧ ∃ h : Fin (d u), (σ ⟨u, h⟩).1 = v := by
  simp only [SimpleGraph.pairingToSimpleGraph_adj, and_congr_right_iff]
  intro _
  refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
  rintro ⟨k, hk⟩
  refine ⟨hk ▸ (σ ⟨v, k⟩).2, ?_⟩
  have hsig : (⟨u, hk ▸ (σ ⟨v, k⟩).2⟩ : HalfEdge d) = σ ⟨v, k⟩ := by
    cases hk; rfl
  rw [hsig, hσ.apply_apply]

/-- For a simple pairing `σ`, `u` and `v` are adjacent in `pairingToSimpleGraph σ` iff some
half-edge of `u` is paired with a half-edge of `v`. -/
theorem IsSimplePairing.pairingToSimpleGraph_adj {V : Type*} {d : V → ℕ}
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ) {u v : V} :
    (pairingToSimpleGraph σ).Adj u v ↔ ∃ h : Fin (d u), (σ ⟨u, h⟩).1 = v := by
  rw [hσ.isPairing.pairingToSimpleGraph_adj]
  exact ⟨fun h ↦ h.2, fun ⟨h, hh⟩ ↦ ⟨fun huv ↦ hσ.fst_apply_ne ⟨u, h⟩ (hh.trans huv.symm), h, hh⟩⟩

/-- Every vertex `v` has degree `d v` in the simple graph induced by a simple pairing `σ`. -/
theorem IsSimplePairing.degree_pairingToSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ) (v : V) :
    (pairingToSimpleGraph σ).degree v = d v := by
  have hnb : (pairingToSimpleGraph σ).neighborFinset v =
      Finset.univ.image (fun h : Fin (d v) ↦ (σ ⟨v, h⟩).1) := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
      hσ.pairingToSimpleGraph_adj]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_image_of_injective _ (hσ.fst_apply_inj v),
    Finset.card_univ, Fintype.card_fin]

/-- The set of simple graphs on `V` whose vertex degrees match `d : V → ℕ`, written via
`Set.ncard` of neighbor sets to avoid unnecessary `DecidableRel` dependencies. -/
def prescribedDegreeSet {V : Type*} (d : V → ℕ) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ∀ v, (G.neighborSet v).ncard = d v}

/-- Definitional equality for `SimpleGraph.prescribedDegreeSet`. -/
theorem prescribedDegreeSet_def {V : Type*} (d : V → ℕ) :
    prescribedDegreeSet d = {G : SimpleGraph V | ∀ v, (G.neighborSet v).ncard = d v} := rfl

@[simp, grind =]
theorem mem_prescribedDegreeSet {V : Type*} {d : V → ℕ} {G : SimpleGraph V} :
    G ∈ prescribedDegreeSet d ↔ ∀ v, (G.neighborSet v).ncard = d v := Iff.rfl

/-- On a finite vertex type with decidable adjacency, membership in `prescribedDegreeSet d`
coincides with `∀ v, G.degree v = d v`. -/
theorem mem_prescribedDegreeSet_iff_degree {V : Type*} [Fintype V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G ∈ prescribedDegreeSet d ↔ ∀ v, G.degree v = d v := by
  simp [mem_prescribedDegreeSet]

/-- The simple graph induced by a simple pairing belongs to `prescribedDegreeSet d`. -/
theorem IsSimplePairing.pairingToSimpleGraph_mem_prescribedDegreeSet {V : Type*} [Finite V]
    {d : V → ℕ} {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ) :
    pairingToSimpleGraph σ ∈ prescribedDegreeSet d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact mem_prescribedDegreeSet_iff_degree.mpr hσ.degree_pairingToSimpleGraph

/-- The finite fiber of simple pairings on `HalfEdge d` whose induced simple graph equals `G`. -/
noncomputable def simplePairingFiber {V : Type*} [Finite V] (d : V → ℕ) (G : SimpleGraph V) :
    Finset (Equiv.Perm (HalfEdge d)) :=
  (Set.toFinite {σ : Equiv.Perm (HalfEdge d) |
    IsSimplePairing σ ∧ pairingToSimpleGraph σ = G}).toFinset

/-- Definitional equality for `SimpleGraph.simplePairingFiber`. -/
theorem simplePairingFiber_def {V : Type*} [Finite V] (d : V → ℕ) (G : SimpleGraph V) :
    simplePairingFiber d G =
      (Set.toFinite {σ : Equiv.Perm (HalfEdge d) |
        IsSimplePairing σ ∧ pairingToSimpleGraph σ = G}).toFinset := rfl

@[simp, grind =]
theorem mem_simplePairingFiber {V : Type*} [Finite V] {d : V → ℕ}
    {G : SimpleGraph V} {σ : Equiv.Perm (HalfEdge d)} :
    σ ∈ simplePairingFiber d G ↔ IsSimplePairing σ ∧ pairingToSimpleGraph σ = G := by
  simp [simplePairingFiber_def]

private def neighborStep {V : Type*} [Fintype V] {d : V → ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : ∀ v : V, Fin (d v) ≃ G.neighborFinset v)
    (x : HalfEdge d) : HalfEdge d :=
  ⟨(f x.1 x.2).val, (f (f x.1 x.2).val).symm
    ⟨x.1, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (f x.1 x.2).property).symm⟩⟩

private lemma neighborStep_apply_eq {V : Type*} [Fintype V] {d : V → ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : ∀ v : V, Fin (d v) ≃ G.neighborFinset v)
    {v u : V} {k : Fin (d v)} {h : Fin (d u)} (h1 : (f v k).val = u) (h2 : (f u h).val = v) :
    neighborStep f ⟨v, k⟩ = ⟨u, h⟩ := by
  refine Sigma.ext h1 ?_
  dsimp only [neighborStep]
  generalize_proofs hp
  revert hp
  rw [h1]
  intro hp
  exact heq_of_eq ((f u).symm_apply_eq.mpr (Subtype.ext h2.symm))

private def pairingOfNeighborEquivs {V : Type*} [Fintype V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : ∀ v : V, Fin (d v) ≃ G.neighborFinset v) : Equiv.Perm (HalfEdge d) where
  toFun := neighborStep f
  invFun := neighborStep f
  left_inv := fun ⟨u, h⟩ ↦ neighborStep_apply_eq f (by simp) rfl
  right_inv := fun ⟨u, h⟩ ↦ neighborStep_apply_eq f (by simp) rfl

private lemma pairingOfNeighborEquivs_mem_fiber {V : Type*} [Fintype V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : ∀ v : V, Fin (d v) ≃ G.neighborFinset v) :
    pairingOfNeighborEquivs f ∈ simplePairingFiber d G := by
  have hloopless : ∀ x : HalfEdge d, (pairingOfNeighborEquivs f x).1 ≠ x.1 := fun x ↦
    ((G.mem_neighborFinset x.1 _).mp (f x.1 x.2).property).ne'
  have hsimple : IsSimplePairing (pairingOfNeighborEquivs f) := by
    refine ⟨⟨fun x ↦ (pairingOfNeighborEquivs f).left_inv x, fun x heq ↦
      hloopless x (congrArg Sigma.fst heq)⟩, hloopless, ?_⟩
    intro ⟨u, h₁⟩ ⟨v, h₂⟩ h1 h2
    dsimp only at h1; subst h1
    exact Sigma.ext rfl (heq_of_eq ((f u).injective (Subtype.ext h2)))
  refine mem_simplePairingFiber.mpr ⟨hsimple, ?_⟩
  ext u v
  rw [hsimple.pairingToSimpleGraph_adj]
  refine ⟨fun ⟨h, hh⟩ ↦ hh ▸ (G.mem_neighborFinset u _).mp (f u h).property, fun huv ↦
    ⟨(f u).symm ⟨v, (G.mem_neighborFinset u v).mpr huv⟩,
      by simp [pairingOfNeighborEquivs, neighborStep]⟩⟩

/-- **Exact fiber theorem**: for every simple graph `G` on `V` whose vertex degrees match `d`, the
fiber of simple pairings inducing `G` has exact cardinality `∏ v : V, (d v)!`. -/
theorem card_simplePairingFiber {V : Type*} [Fintype V]
    {d : V → ℕ} {G : SimpleGraph V} (hG : G ∈ prescribedDegreeSet d) :
    #(simplePairingFiber d G) = ∏ v : V, (d v)! := by
  classical
  have hdeg : ∀ v, G.degree v = d v := mem_prescribedDegreeSet_iff_degree.mp hG
  let toEquiv (σ : {σ // σ ∈ simplePairingFiber d G}) (v : V) :
      Fin (d v) ≃ G.neighborFinset v :=
    Equiv.ofBijective
      (fun h : Fin (d v) ↦
        ⟨(σ.val ⟨v, h⟩).1, (G.mem_neighborFinset v _).mpr (by
          have hmem := mem_simplePairingFiber.mp σ.property
          have hadj : (pairingToSimpleGraph σ.val).Adj v (σ.val ⟨v, h⟩).1 :=
            hmem.1.pairingToSimpleGraph_adj.mpr ⟨h, rfl⟩
          rwa [hmem.2] at hadj)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ heq ↦
          (mem_simplePairingFiber.mp σ.property).1.fst_apply_inj v (congrArg Subtype.val heq),
          by rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree, hdeg v]⟩)
  have hcard_eq : #(simplePairingFiber d G) =
      Fintype.card (∀ v : V, Fin (d v) ≃ G.neighborFinset v) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := toEquiv
        invFun := fun f ↦ ⟨pairingOfNeighborEquivs f, pairingOfNeighborEquivs_mem_fiber f⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| by
          have hmem := mem_simplePairingFiber.mp hσ
          ext ⟨u, h⟩
          · rfl
          · apply heq_of_eq
            set v := (σ ⟨u, h⟩).1
            set k : Fin (d v) := (σ ⟨u, h⟩).2
            change (toEquiv ⟨σ, hσ⟩ v).symm ⟨u, _⟩ = k
            rw [Equiv.symm_apply_eq]
            apply Subtype.ext
            change u = (σ ⟨v, k⟩).1
            have hσ_eq : (⟨v, k⟩ : HalfEdge d) = σ ⟨u, h⟩ := rfl
            rw [hσ_eq, hmem.1.isPairing.apply_apply]
        right_inv := fun f ↦ by funext v; ext h; rfl }
  rw [hcard_eq, Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hnb : Fintype.card (G.neighborFinset v) = Fintype.card (Fin (d v)) := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdeg v, Fintype.card_fin]
  have hcongr : (Fin (d v) ≃ G.neighborFinset v) ≃ Equiv.Perm (Fin (d v)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hnb)
  rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]

/-- A degree sequence `d` admits a simple pairing iff it is realizable by a simple graph on `V`. -/
theorem exists_isSimplePairing_iff {V : Type*} [Finite V] {d : V → ℕ} :
    (∃ σ : Equiv.Perm (HalfEdge d), IsSimplePairing σ) ↔ (prescribedDegreeSet d).Nonempty := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨pairingToSimpleGraph σ, hσ.pairingToSimpleGraph_mem_prescribedDegreeSet⟩,
    fun ⟨G, hG⟩ ↦ ?_⟩
  have hpos : 0 < #(simplePairingFiber d G) := by
    rw [card_simplePairingFiber hG]
    exact Finset.prod_pos fun v _ ↦ Nat.factorial_pos (d v)
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (mem_simplePairingFiber.mp hσ).1⟩

end SimplePairingAndFiber

/-! ### 3. Configuration model measures and conditioning equivalence -/

section CanonicalMeasures

/-- The uniform probability measure on all pairings (fixed-point-free involutions) of a finite type
`α`, defined as `ProbabilityTheory.uniformOn (pairingFinset α : Set (Equiv.Perm α))`. -/
noncomputable def uniformPairingMeasure (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] : Measure (Equiv.Perm α) :=
  ProbabilityTheory.uniformOn (pairingFinset α : Set (Equiv.Perm α))

/-- Definitional equality for `SimpleGraph.uniformPairingMeasure`. -/
theorem uniformPairingMeasure_def (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] :
    uniformPairingMeasure α =
      ProbabilityTheory.uniformOn (pairingFinset α : Set (Equiv.Perm α)) := rfl

/-- When `Fintype.card α` is even, `uniformPairingMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_uniformPairingMeasure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (heven : Even (Fintype.card α)) :
    IsProbabilityMeasure (uniformPairingMeasure α) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (pairingFinset α).finite_toSet
    (Finset.coe_nonempty.mpr (pairingFinset_nonempty_iff.mpr heven))

/-- Singleton `ℝ≥0∞` mass of `uniformPairingMeasure α`. -/
@[simp]
theorem uniformPairingMeasure_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] (σ : Equiv.Perm α) :
    uniformPairingMeasure α {σ} =
      if IsPairing σ then (#(pairingFinset α) : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformPairingMeasure_def]

/-- The Bollobás configuration model pairing measure for degree sequence `d : V → ℕ`: the uniform
measure on all labelled half-edge pairings `pairingFinset (HalfEdge d)`. -/
noncomputable def configPairingMeasure {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))] : Measure (Equiv.Perm (HalfEdge d)) :=
  ProbabilityTheory.uniformOn (pairingFinset (HalfEdge d) : Set (Equiv.Perm (HalfEdge d)))

/-- Definitional equality for `SimpleGraph.configPairingMeasure`. -/
theorem configPairingMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))] :
    configPairingMeasure d =
      ProbabilityTheory.uniformOn (pairingFinset (HalfEdge d) : Set (Equiv.Perm (HalfEdge d))) :=
  rfl

/-- `configPairingMeasure d` coincides with `uniformPairingMeasure (HalfEdge d)`. -/
theorem configPairingMeasure_eq_uniformPairingMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) [MeasurableSpace (Equiv.Perm (HalfEdge d))] :
    configPairingMeasure d = uniformPairingMeasure (HalfEdge d) := rfl

/-- Whenever `∑ v, d v` is even, `configPairingMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_configPairingMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (heven : Even (∑ v : V, d v)) :
    IsProbabilityMeasure (configPairingMeasure d) := by
  rw [configPairingMeasure_eq_uniformPairingMeasure]
  exact isProbabilityMeasure_uniformPairingMeasure (by rwa [card_halfEdge])

/-- The uniform probability measure on simple graphs on `V` with prescribed degree sequence `d`,
defined as `ProbabilityTheory.uniformOn (prescribedDegreeSet d)`. -/
noncomputable def uniformPrescribedDegreeMeasure {V : Type*} (d : V → ℕ) :
    Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn (prescribedDegreeSet d)

/-- Definitional equality for `SimpleGraph.uniformPrescribedDegreeMeasure`. -/
theorem uniformPrescribedDegreeMeasure_def {V : Type*} (d : V → ℕ) :
    uniformPrescribedDegreeMeasure d = ProbabilityTheory.uniformOn (prescribedDegreeSet d) := rfl

/-- On a finite vertex type with decidable adjacency, `uniformPrescribedDegreeMeasure d` equals
`uniformOn {G : SimpleGraph V | ∀ v, G.degree v = d v}`. -/
theorem uniformPrescribedDegreeMeasure_eq_uniformOn_degree {V : Type*} [Fintype V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj] (d : V → ℕ) :
    uniformPrescribedDegreeMeasure d =
      ProbabilityTheory.uniformOn {G : SimpleGraph V | ∀ v, G.degree v = d v} := by
  rw [uniformPrescribedDegreeMeasure_def]
  congr 1; ext G; exact mem_prescribedDegreeSet_iff_degree

/-- Whenever `prescribedDegreeSet d` is nonempty on a finite vertex type `V`,
`uniformPrescribedDegreeMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_uniformPrescribedDegreeMeasure {V : Type*} [Finite V] {d : V → ℕ}
    (hne : (prescribedDegreeSet d).Nonempty) :
    IsProbabilityMeasure (uniformPrescribedDegreeMeasure d) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) hne

private lemma cond_uniformOn_finite {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {s t : Set Ω} (hs : s.Finite) (ht : t.Finite) :
    (ProbabilityTheory.uniformOn s)[|t] = ProbabilityTheory.uniformOn (s ∩ t) := by
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.uniformOn]
  exact ProbabilityTheory.cond_cond_eq_cond_inter' hs.measurableSet ht.measurableSet
    (Measure.count_apply_lt_top.mpr hs).ne

/-- **Conditioning equivalence**: conditioning `configPairingMeasure d` on the event
`{σ | IsSimplePairing σ}` and pushing forward along `pairingToSimpleGraph` equals
`uniformPrescribedDegreeMeasure d`. -/
theorem map_cond_isSimplePairing_configPairingMeasure
    {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))] :
    ((configPairingMeasure d)[|{σ | IsSimplePairing σ}]).map pairingToSimpleGraph =
      uniformPrescribedDegreeMeasure d := by
  classical
  let S : Finset (Equiv.Perm (HalfEdge d)) := (pairingFinset (HalfEdge d)).filter IsSimplePairing
  let D : Finset (SimpleGraph V) := (Set.toFinite (prescribedDegreeSet d)).toFinset
  have hScoe : (S : Set (Equiv.Perm (HalfEdge d))) = {σ | IsSimplePairing σ} := by
    ext σ; simp only [S, Finset.mem_coe, Finset.mem_filter, mem_pairingFinset, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]; exact IsSimplePairing.isPairing
  have hDcoe : (D : Set (SimpleGraph V)) = prescribedDegreeSet d :=
    (Set.toFinite (prescribedDegreeSet d)).coe_toFinset
  have hcond : (configPairingMeasure d)[|{σ | IsSimplePairing σ}] =
      ProbabilityTheory.uniformOn (S : Set (Equiv.Perm (HalfEdge d))) := by
    rw [configPairingMeasure_def, cond_uniformOn_finite (Set.toFinite _) (Set.toFinite _), hScoe]
    congr 1; ext σ; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_pairingFinset,
      Set.mem_ofPred_eq, and_iff_right_iff_imp]; exact IsSimplePairing.isPairing
  have hmaps : Set.MapsTo pairingToSimpleGraph (S : Set (Equiv.Perm (HalfEdge d)))
      (D : Set (SimpleGraph V)) := fun σ hσ ↦ hDcoe ▸
    (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2.pairingToSimpleGraph_mem_prescribedDegreeSet
  have hfilt_eq (G : SimpleGraph V) :
      S.filter (fun σ ↦ pairingToSimpleGraph σ = G) = simplePairingFiber d G := by
    ext σ; simp only [S, Finset.mem_filter, mem_pairingFinset, mem_simplePairingFiber]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.isPairing, h1⟩, h2⟩⟩
  have hScard : #S = #D * ∏ v : V, (d v)! := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun G hG ↦ by
      rw [hfilt_eq G, card_simplePairingFiber (hDcoe ▸ Finset.mem_coe.mpr hG)]
  rw [hcond]
  apply Measure.ext_of_singleton
  intro G
  have hmap_apply := Measure.map_apply_of_aemeasurable
    (Set.aemeasurable_uniformOn (S : Set (Equiv.Perm (HalfEdge d))) pairingToSimpleGraph)
    (measurableSet_singleton G)
  rw [uniformPrescribedDegreeMeasure_def, ← hDcoe, hmap_apply,
    Finset.uniformOn_coe_finset_apply_singleton]
  have hpre : (pairingToSimpleGraph ⁻¹' {G} : Set (Equiv.Perm (HalfEdge d))) =
      ((Finset.univ.filter (fun σ ↦ pairingToSimpleGraph σ = G) :
        Finset (Equiv.Perm (HalfEdge d))) : Set (Equiv.Perm (HalfEdge d))) := by ext σ; simp
  have hinter : S ∩ Finset.univ.filter (fun σ ↦ pairingToSimpleGraph σ = G) =
      simplePairingFiber d G := by
    rw [← hfilt_eq G]; ext σ; simp
  rw [hpre, ProbabilityTheory.uniformOn_apply_finset, hinter]
  by_cases hG : G ∈ D
  · rw [ite_eq_left hG, card_simplePairingFiber (hDcoe ▸ Finset.mem_coe.mpr hG), hScard]
    set C : ℕ := ∏ v : V, (d v)!
    have hCne0 : (C : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun v _ ↦ Nat.factorial_pos (d v)).ne'
    have hCneTop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top C
    rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hCneTop) (Or.inr hCne0),
      mul_assoc, ENNReal.inv_mul_cancel hCne0 hCneTop, mul_one]
  · rw [ite_eq_right hG]
    have hempty : simplePairingFiber d G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
      have hmem := mem_simplePairingFiber.mp hσ
      exact hG (by rw [← Finset.mem_coe, hDcoe, ← hmem.2]
                   exact hmem.1.pairingToSimpleGraph_mem_prescribedDegreeSet)
    simp [hempty]

end CanonicalMeasures

/-! ### 4. Sequential uniform pairing property -/

section SequentialUniformPairing

/-- Conditioning a uniform pairing on agreeing with a fixed pairing `ρ` on a subset `S ⊆ α` and
restricting to `{x : α // x ∉ S}` yields the uniform pairing measure on `{x : α // x ∉ S}`. -/
theorem map_restrictPairingOnCompl_cond_uniformPairingMeasure
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {S : Finset α} {ρ : Equiv.Perm {x : α // x ∈ S}} (hρ : IsPairing ρ)
    [MeasurableSpace (Equiv.Perm {x : α // x ∉ S})]
    [MeasurableSingletonClass (Equiv.Perm {x : α // x ∉ S})] :
    ((uniformPairingMeasure α)[|{σ | ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val}]).map
        (restrictPairingOnCompl S) =
      uniformPairingMeasure {x : α // x ∉ S} := by
  rw [uniformPairingMeasure_def, cond_uniformOn_finite (Set.toFinite _) (Set.toFinite _),
    uniformPairingMeasure_def]
  have hdom : (pairingFinset α : Set (Equiv.Perm α)) ∩
        {σ | ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val} =
      {σ : Equiv.Perm α | IsPairing σ ∧ ∀ x : {x : α // x ∈ S}, σ x.val = (ρ x).val} := by
    ext σ; simp
  have hcod : (pairingFinset {x : α // x ∉ S} : Set (Equiv.Perm {x : α // x ∉ S})) =
      {τ : Equiv.Perm {x : α // x ∉ S} | IsPairing τ} := by
    ext τ; simp
  rw [hdom, hcod]
  exact (bijOn_restrictPairingOnCompl hρ).map_uniformOn

private noncomputable def pairsPartialPairing {α : Type*} [DecidableEq α] {k : ℕ}
    {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b)) :
    Equiv.Perm {x : α // x ∈ Finset.univ.image (Sum.elim a b)} :=
  let e : Fin k ⊕ Fin k ≃ {x : α // x ∈ Finset.univ.image (Sum.elim a b)} :=
    Equiv.ofBijective
      (fun s ↦ ⟨Sum.elim a b s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨s, rfl⟩⟩
  e.permCongr (Equiv.sumComm (Fin k) (Fin k))

private lemma isPairing_pairsPartialPairing {α : Type*} [DecidableEq α] {k : ℕ}
    {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b)) :
    IsPairing (pairsPartialPairing hinj) := by
  rw [pairsPartialPairing, isPairing_permCongr_iff]
  exact ⟨fun s ↦ by cases s <;> rfl, fun s ↦ by cases s <;> simp⟩

private lemma agreesOn_pairsPartialPairing_iff {α : Type*} [DecidableEq α] {k : ℕ}
    {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b)) {σ : Equiv.Perm α}
    (hσ : IsPairing σ) :
    (∀ x : {x : α // x ∈ Finset.univ.image (Sum.elim a b)},
        σ x.val = (pairsPartialPairing hinj x).val) ↔
      ∀ i : Fin k, σ (a i) = b i := by
  let e : Fin k ⊕ Fin k ≃ {x : α // x ∈ Finset.univ.image (Sum.elim a b)} :=
    Equiv.ofBijective
      (fun s ↦ ⟨Sum.elim a b s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨s, rfl⟩⟩
  have heval : ∀ s : Fin k ⊕ Fin k,
      (pairsPartialPairing hinj (e s)).val = Sum.elim a b (Equiv.sumComm (Fin k) (Fin k) s) := by
    intro s
    change (e (Equiv.sumComm (Fin k) (Fin k) (e.symm (e s)))).val = _
    rw [e.symm_apply_apply]; rfl
  constructor
  · intro hall i
    exact (hall (e (Sum.inl i))).trans (heval (Sum.inl i))
  · intro hall ⟨y, hy⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
    change σ (e s).val = (pairsPartialPairing hinj (e s)).val
    rw [heval s]
    cases s with
    | inl i => exact hall i
    | inr i => exact hσ.apply_eq_iff.mp (hall i)

/-- **Sequential uniform pairing property (residual law)**: conditioning `uniformPairingMeasure α`
on `k` revealed disjoint pairs `(a i, b i)` (`Function.Injective (Sum.elim a b)`) and restricting
to the remaining half-edges leaves a uniformly distributed pairing on the complement. -/
theorem map_restrictPairingOnCompl_cond_uniformPairingMeasure_pairs
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {k : ℕ} {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b))
    [MeasurableSpace (Equiv.Perm {x : α // x ∉ Finset.univ.image (Sum.elim a b)})]
    [MeasurableSingletonClass (Equiv.Perm {x : α // x ∉ Finset.univ.image (Sum.elim a b)})] :
    ((uniformPairingMeasure α)[|{σ | ∀ i, σ (a i) = b i}]).map
        (restrictPairingOnCompl (Finset.univ.image (Sum.elim a b))) =
      uniformPairingMeasure {x : α // x ∉ Finset.univ.image (Sum.elim a b)} := by
  have hcond_eq :
      (uniformPairingMeasure α)[|{σ | ∀ i, σ (a i) = b i}] =
        (uniformPairingMeasure α)[|{σ |
          ∀ x : {x : α // x ∈ Finset.univ.image (Sum.elim a b)},
            σ x.val = (pairsPartialPairing hinj x).val}] := by
    rw [uniformPairingMeasure_def, cond_uniformOn_finite (Set.toFinite _) (Set.toFinite _),
      cond_uniformOn_finite (Set.toFinite _) (Set.toFinite _)]
    congr 1; ext σ
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_pairingFinset, Set.mem_ofPred_eq,
      and_congr_right_iff]
    exact fun hσ ↦ (agreesOn_pairsPartialPairing_iff hinj hσ).symm
  rw [hcond_eq]
  exact map_restrictPairingOnCompl_cond_uniformPairingMeasure (isPairing_pairsPartialPairing hinj)

private lemma prod_odd_eq_mul_desc (m k : ℕ) (hkm : k ≤ m) :
    ∏ i ∈ Finset.range m, (2 * i + 1) =
      (∏ i ∈ Finset.range (m - k), (2 * i + 1)) *
        ∏ j ∈ Finset.range k, (2 * m - 1 - 2 * j) := by
  have hsplit : m = (m - k) + k := by omega
  conv_lhs => rw [hsplit, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect (fun j ↦ 2 * (m - k + j) + 1) k]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < k := Finset.mem_range.mp hj
  omega

/-- **Sequential uniform pairing probability (`ℝ≥0∞`)**: on a finite type `α` of even cardinality
`L`, the probability that `k` given disjoint pairs `(a i, b i)` all appear in a uniform pairing is
`(∏ j ∈ Finset.range k, (L - 1 - 2 * j))⁻¹`. -/
theorem uniformPairingMeasure_pairs
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {k : ℕ} {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b))
    (heven : Even (Fintype.card α)) :
    uniformPairingMeasure α {σ | ∀ i, σ (a i) = b i} =
      ((∏ j ∈ Finset.range k, (Fintype.card α - 1 - 2 * j) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hcardα : Fintype.card α = 2 * m := by omega
  let S : Finset α := Finset.univ.image (Sum.elim a b)
  have hScard : #S = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have hle : 2 * k ≤ 2 * m := by
    rw [← hScard, ← hcardα]; exact Finset.card_le_univ S
  have hcompl_card : Fintype.card {x : α // x ∉ S} = 2 * (m - k) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcardα, hScard]; omega
  have hset : ({σ : Equiv.Perm α | ∀ i, σ (a i) = b i} : Set (Equiv.Perm α)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i, σ (a i) = b i) :
        Finset (Equiv.Perm α)) : Set (Equiv.Perm α)) := by ext σ; simp
  rw [uniformPairingMeasure_def, hset, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : pairingFinset α ∩ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i, σ (a i) = b i) =
      (pairingFinset α).filter
        (fun σ ↦ ∀ x : {x : α // x ∈ S}, σ x.val = (pairsPartialPairing hinj x).val) := by
    ext σ
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_pairingFinset,
      and_congr_right_iff]
    exact fun hσ ↦ (agreesOn_pairsPartialPairing_iff hinj hσ).symm
  rw [hinter, card_pairingFinset_filter_agreesOn (isPairing_pairsPartialPairing hinj),
    card_pairingFinset_eq_prod hcompl_card, card_pairingFinset_eq_prod hcardα,
    prod_odd_eq_mul_desc m k (by omega), hcardα]
  set A : ℕ := ∏ i ∈ Finset.range (m - k), (2 * i + 1)
  have hAne0 : (A : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ by omega).ne'
  have hAneTop : (A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top A
  rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hAne0) (Or.inl hAneTop),
    mul_comm (A : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hAne0 hAneTop, mul_one]

/-- **Sequential uniform pairing probability (real-valued)**: on a finite type `α` of even
cardinality `L`, the real probability that `k` given disjoint pairs `(a i, b i)` appear in a
uniform pairing is `1 / ∏ j ∈ Finset.range k, (L - 1 - 2 * j)`. -/
theorem uniformPairingMeasure_real_pairs
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {k : ℕ} {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b))
    (heven : Even (Fintype.card α)) :
    (uniformPairingMeasure α).real {σ | ∀ i, σ (a i) = b i} =
      1 / ∏ j ∈ Finset.range k, ((Fintype.card α : ℝ) - 1 - 2 * (j : ℝ)) := by
  rw [measureReal_def, uniformPairingMeasure_pairs hinj heven, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < k := Finset.mem_range.mp hj
  have hScard : #(Finset.univ.image (Sum.elim a b)) = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have h2k : 2 * k ≤ Fintype.card α := hScard ▸ Finset.card_le_univ _
  have hcast : ((Fintype.card α - 1 - 2 * j : ℕ) : ℝ) =
      (Fintype.card α : ℝ) - (1 : ℕ) - (2 * j : ℕ) := by
    rw [Nat.cast_sub (by omega : 2 * j ≤ Fintype.card α - 1),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]
  push_cast at hcast ⊢
  exact hcast

/-- Single-pair marginal probability: for distinct `x ≠ y` in a finite type `α` of even cardinality,
`(uniformPairingMeasure α).real {σ | σ x = y} = 1 / (Fintype.card α - 1)`. -/
theorem uniformPairingMeasure_real_pair
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {x y : α} (hxy : x ≠ y) (heven : Even (Fintype.card α)) :
    (uniformPairingMeasure α).real {σ | σ x = y} = 1 / ((Fintype.card α : ℝ) - 1) := by
  let a : Fin 1 → α := fun _ ↦ x
  let b : Fin 1 → α := fun _ ↦ y
  have hinj : Function.Injective (Sum.elim a b) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact (hxy h).elim
    · exact (hxy h.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hset : ({σ : Equiv.Perm α | σ x = y} : Set (Equiv.Perm α)) =
      {σ : Equiv.Perm α | ∀ i : Fin 1, σ (a i) = b i} := by ext σ; simp [a, b]
  rw [hset, uniformPairingMeasure_real_pairs hinj heven]
  simp

end SequentialUniformPairing

/-! ### 5. Residual-edge switching upper bound -/

section ResidualEdgeSwitching

private def switchGraph {V : Type*} (G : SimpleGraph V) (u v x y : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      ((G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨
        s(a, b) = s(u, x) ∨ s(a, b) = s(v, y))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap]
    rcases h.2 with ⟨hadj, h1, h2⟩ | h3 | h4
    · exact Or.inl ⟨hadj.symm, h1, h2⟩
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def IsGoodSwitch {V : Type*} (G : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj u v ∧ G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ¬ G.Adj u x ∧ ¬ G.Adj v y

private lemma switchGraph_swap_pair {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    switchGraph G v u y x = switchGraph G u v x y := by
  ext a b
  simp only [switchGraph, Sym2.eq_swap (a := v) (b := u), Sym2.eq_swap (a := y) (b := x)]
  tauto

private lemma switchGraph_swap_edges {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    switchGraph G x y u v = switchGraph G u v x y := by
  ext a b
  simp only [switchGraph, Sym2.eq_swap (a := x) (b := u), Sym2.eq_swap (a := y) (b := v)]
  tauto

private lemma isGoodSwitch_swap_pair {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : IsGoodSwitch G v u y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.2,
    h.2.2.2.2.2.2.1⟩

private lemma isGoodSwitch_swap_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : IsGoodSwitch G x y u v :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    fun h' ↦ h.2.2.2.2.2.2.1 h'.symm, fun h' ↦ h.2.2.2.2.2.2.2 h'.symm⟩

private lemma switchGraph_not_adj_uv {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : ¬ (switchGraph G u v x y).Adj u v := by
  obtain ⟨huv, _, hxu, hxv, hyu, _, _, _⟩ := h
  intro ⟨_, hdisj⟩
  rcases hdisj with ⟨_, hne, _⟩ | hux | hvy
  · exact hne rfl
  · rcases Sym2.eq_iff.mp hux with ⟨_, hvx⟩ | ⟨hux', _⟩
    · exact hxv hvx.symm
    · exact hxu hux'.symm
  · rcases Sym2.eq_iff.mp hvy with ⟨huv', _⟩ | ⟨huy, _⟩
    · exact huv.ne huv'
    · exact hyu huy.symm

private lemma switchGraph_adj_ux {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : (switchGraph G u v x y).Adj u x :=
  ⟨h.2.2.1.symm, Or.inr (Or.inl rfl)⟩

private lemma switchGraph_adj_vy {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) : (switchGraph G u v x y).Adj v y :=
  ⟨h.2.2.2.2.2.1.symm, Or.inr (Or.inr rfl)⟩

private lemma switchGraph_involution {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : IsGoodSwitch G u v x y) :
    switchGraph (switchGraph G u v x y) u x v y = G := by
  obtain ⟨huv, hxy, _, _, _, _, hnux, hnvy⟩ := h
  ext a b
  simp only [switchGraph]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨hG, _, _⟩ | hux' | hvy'⟩, hux, hvy⟩ | huv' | hxy'⟩
    · exact hG
    · exact absurd hux' hux
    · exact absurd hvy' hvy
    · rcases Sym2.eq_iff.mp huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    · rcases Sym2.eq_iff.mp hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro hab
    refine ⟨hab.ne, ?_⟩
    by_cases h1 : s(a, b) = s(u, v)
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : s(a, b) = s(x, y)
      · exact Or.inr (Or.inr h2)
      · have h3 : s(a, b) ≠ s(u, x) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnux hab
          · exact hnux hab.symm
        have h4 : s(a, b) ≠ s(v, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnvy hab
          · exact hnvy hab.symm
        exact Or.inl ⟨⟨hab.ne, Or.inl ⟨hab, h1, h2⟩⟩, h3, h4⟩

private lemma card_insert_erase_eq {V : Type*} [DecidableEq V] {s : Finset V} {a b : V}
    (ha : a ∈ s) (hb : b ∉ s) : #(insert b (s.erase a)) = #s := by
  rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha]
  have hpos : 0 < #s := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma switchGraph_degree_fst {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V} (h : IsGoodSwitch G u v x y) :
    ((switchGraph G u v x y).neighborSet u).ncard = G.degree u := by
  classical
  obtain ⟨huv, _, hxu, _, hyu, _, hnux, _⟩ := h
  rw [SimpleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hnb : (switchGraph G u v x y).neighborFinset u =
      insert x ((G.neighborFinset u).erase v) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    simp only [switchGraph]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hGz, h1, _⟩ | hux | hvy⟩
      · exact Or.inr ⟨fun hzv ↦ h1 (hzv ▸ rfl), hGz⟩
      · rcases Sym2.eq_iff.mp hux with ⟨_, rfl⟩ | ⟨hux', _⟩ <;>
          [exact Or.inl rfl; exact (hxu hux'.symm).elim]
      · rcases Sym2.eq_iff.mp hvy with ⟨huv', _⟩ | ⟨huy, _⟩ <;>
          [exact (huv.ne huv').elim; exact (hyu huy.symm).elim]
    · rintro (rfl | ⟨hzv, hGz⟩)
      · exact ⟨hxu.symm, Or.inr (Or.inl rfl)⟩
      · refine ⟨hGz.ne, Or.inl ⟨hGz, fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
        · rcases Sym2.eq_iff.mp h1 with ⟨_, hzv'⟩ | ⟨huv', _⟩ <;>
            [exact hzv hzv'; exact huv.ne huv']
        · rcases Sym2.eq_iff.mp h2 with ⟨hux', _⟩ | ⟨huy', _⟩ <;>
            [exact hxu hux'.symm; exact hyu huy'.symm]
  rw [hnb]
  exact card_insert_erase_eq ((G.mem_neighborFinset u v).mpr huv) (by simp [hnux])

private lemma switchGraph_preserves_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V} (h : IsGoodSwitch G u v x y) (w : V) :
    ((switchGraph G u v x y).neighborSet w).ncard = G.degree w := by
  classical
  by_cases hwu : w = u
  · subst hwu; exact switchGraph_degree_fst h
  · by_cases hwv : w = v
    · rw [hwv, ← switchGraph_swap_pair]; exact switchGraph_degree_fst (isGoodSwitch_swap_pair h)
    · by_cases hwx : w = x
      · rw [hwx, ← switchGraph_swap_edges]
        exact switchGraph_degree_fst (isGoodSwitch_swap_edges h)
      · by_cases hwy : w = y
        · rw [hwy, ← switchGraph_swap_edges, ← switchGraph_swap_pair]
          exact switchGraph_degree_fst (isGoodSwitch_swap_pair (isGoodSwitch_swap_edges h))
        · rw [SimpleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree,
            ← card_neighborFinset_eq_degree]
          congr 1; ext z
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          simp only [switchGraph]
          refine ⟨?_, fun hGz ↦ ⟨hGz.ne, Or.inl ⟨hGz, fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩⟩
          · rintro ⟨_, ⟨hGz, _, _⟩ | hux | hvy⟩
            · exact hGz
            · rcases Sym2.eq_iff.mp hux with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                [exact (hwu h1).elim; exact (hwx h1).elim]
            · rcases Sym2.eq_iff.mp hvy with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                [exact (hwv h1).elim; exact (hwy h1).elim]
          · rcases Sym2.eq_iff.mp h1 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact hwu he; exact hwv he]
          · rcases Sym2.eq_iff.mp h2 with ⟨he, _⟩ | ⟨he, _⟩ <;> [exact hwx he; exact hwy he]

private lemma card_oriented_swap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P] :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ P p.2)) =
      #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ P p.1)) :=
  Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1.symm, hp.2⟩)
    (fun _ _ _ _ h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.symm, hq.2], rfl⟩)

private lemma card_oriented_fst_eq_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (a : V) :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = a)) ≤ G.degree a :=
  (Finset.card_le_card_of_injOn Prod.snd
    (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (G.mem_neighborFinset a p.2).mpr (hp.2 ▸ hp.1))
    (fun _ hp₁ _ hp₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)).trans (by rw [card_neighborFinset_eq_degree])

private lemma card_oriented_adj_fst_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ w, G.degree w ≤ Δ) (a : V) :
    #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj a p.1)) ≤ Δ ^ 2 := by
  let T : Finset (Σ x : V, V) := (G.neighborFinset a).sigma (fun x ↦ G.neighborFinset x)
  have hle : #((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj a p.1)) ≤ #T :=
    Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_sigma.mpr ⟨(G.mem_neighborFinset a p.1).mpr hp.2,
        (G.mem_neighborFinset p.1 p.2).mpr hp.1⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  calc _ ≤ #T := hle
    _ = ∑ x ∈ G.neighborFinset a, G.degree x := by
      simp [T, Finset.card_sigma, card_neighborFinset_eq_degree]
    _ ≤ ∑ _x ∈ G.neighborFinset a, Δ := Finset.sum_le_sum fun x _ ↦ hΔ x
    _ = G.degree a * Δ := by rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hΔ a)
    _ = Δ ^ 2 := (sq Δ).symm

private instance instDecidableIsGoodSwitch {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v x y : V) :
    Decidable (IsGoodSwitch G u v x y) :=
  inferInstanceAs
    (Decidable
      (G.Adj u v ∧ G.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ¬ G.Adj u x ∧ ¬ G.Adj v y))

private lemma card_goodSwitch_ge {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ w, G.degree w = r w) {u v : V} (huv : G.Adj u v)
    (hL : 8 * (Finset.univ.sup r) ^ 2 < ∑ w : V, r w) :
    (∑ w : V, r w) - 8 * (Finset.univ.sup r) ^ 2 ≤
      #((Finset.univ : Finset (V × V)).filter (fun p ↦ IsGoodSwitch G u v p.1 p.2)) := by
  set Δ : ℕ := Finset.univ.sup r
  have hleΔ : ∀ w : V, G.degree w ≤ Δ := fun w ↦ hG w ▸ Finset.le_sup (Finset.mem_univ w)
  have hΔpos : 1 ≤ Δ := by
    by_contra h0
    have hsum0 : ∑ w : V, r w = 0 := Finset.sum_eq_zero fun w _ ↦
      Nat.eq_zero_of_le_zero ((by omega : Δ = 0) ▸ Finset.le_sup (Finset.mem_univ w))
    omega
  let E : Finset (V × V) := Finset.univ.filter (fun p ↦ G.Adj p.1 p.2)
  let Good : Finset (V × V) := Finset.univ.filter (fun p ↦ IsGoodSwitch G u v p.1 p.2)
  let B₁ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = u)
  let B₂ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 = v)
  let B₃ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 = u)
  let B₄ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 = v)
  let B₅ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj u p.1)
  let B₆ := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ G.Adj v p.2)
  have hEcard : #E = ∑ w : V, r w := by
    have hbij : #E = #(Finset.univ.sigma fun x : V ↦ G.neighborFinset x) :=
      Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset p.1 p.2).mpr hp⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        (fun s hs ↦ ⟨(s.1, s.2), by
          simp [E, (G.mem_neighborFinset s.1 s.2).mp (Finset.mem_sigma.mp hs).2], rfl⟩)
    rw [hbij, Finset.card_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [card_neighborFinset_eq_degree, hG w]
  have hcov : E ⊆ Good ∪ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) := by
    intro ⟨x, y⟩ hxy
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    by_cases hx1 : x = u
    · subst hx1; exact Finset.mem_union_right _ (by simp [B₁, hxy])
    · by_cases hx2 : x = v
      · subst hx2; exact Finset.mem_union_right _ (by simp [B₂, hxy])
      · by_cases hy1 : y = u
        · subst hy1; exact Finset.mem_union_right _ (by simp [B₃, hxy])
        · by_cases hy2 : y = v
          · subst hy2; exact Finset.mem_union_right _ (by simp [B₄, hxy])
          · by_cases hux : G.Adj u x
            · exact Finset.mem_union_right _ (by simp [B₅, hxy, hux])
            · by_cases hvy : G.Adj v y
              · exact Finset.mem_union_right _ (by simp [B₆, hxy, hvy])
              · exact Finset.mem_union_left _
                  (by simp [Good, IsGoodSwitch, huv, hxy, hx1, hx2, hy1, hy2, hux, hvy])
  have hB1 : #B₁ ≤ Δ := (card_oriented_fst_eq_le u).trans (hleΔ u)
  have hB2 : #B₂ ≤ Δ := (card_oriented_fst_eq_le v).trans (hleΔ v)
  have hB3 : #B₃ ≤ Δ := (card_oriented_swap (G := G) (· = u)).le.trans
    ((card_oriented_fst_eq_le u).trans (hleΔ u))
  have hB4 : #B₄ ≤ Δ := (card_oriented_swap (G := G) (· = v)).le.trans
    ((card_oriented_fst_eq_le v).trans (hleΔ v))
  have hB5 : #B₅ ≤ Δ ^ 2 := card_oriented_adj_fst_le hleΔ u
  have hB6 : #B₆ ≤ Δ ^ 2 := (card_oriented_swap (G := G) (G.Adj v ·)).le.trans
    (card_oriented_adj_fst_le hleΔ v)
  have hbad : #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) ≤ 8 * Δ ^ 2 := by
    have h1 : #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) ≤ #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ :=
      calc _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) + #B₆ := Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄) + #B₅ + #B₆ := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂ ∪ B₃) + #B₄ + #B₅ + #B₆ := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #(B₁ ∪ B₂) + #B₃ + #B₄ + #B₅ + #B₆ := by gcongr; exact Finset.card_union_le _ _
        _ ≤ #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ := by gcongr; exact Finset.card_union_le _ _
    have hΔsq : Δ ≤ Δ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right Δ (by omega)
    omega
  have hE_le : #E ≤ #Good + #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [hEcard] at hE_le
  change (∑ w : V, r w) - 8 * Δ ^ 2 ≤ #Good
  omega

/-- **Residual-edge switching upper bound**: for any degree sequence `r : V → ℕ` with total degree
`L = ∑ v, r v`, maximum degree `Δ = Finset.univ.sup r`, `8 * Δ ^ 2 < L`, and vertices `u, v : V`,
the edge-presence probability under `uniformPrescribedDegreeMeasure r` satisfies
`(uniformPrescribedDegreeMeasure r).real {G | G.Adj u v} ≤ r u * r v / (L - 8 * Δ ^ 2)`. -/
theorem uniformPrescribedDegreeMeasure_real_adj_le
    {V : Type*} [Fintype V] {r : V → ℕ}
    (hL : 8 * (Finset.univ.sup r) ^ 2 < ∑ w : V, r w) (u v : V) :
    (uniformPrescribedDegreeMeasure r).real {G : SimpleGraph V | G.Adj u v} ≤
      ((r u * r v : ℕ) : ℝ) /
        (((∑ w : V, r w : ℕ) : ℝ) - 8 * ((Finset.univ.sup r : ℕ) : ℝ) ^ 2) := by
  classical
  set L : ℕ := ∑ w : V, r w
  set Δ : ℕ := Finset.univ.sup r
  have hden_pos : (0 : ℝ) < (L : ℝ) - 8 * (Δ : ℝ) ^ 2 := by
    have hcast : (8 * Δ ^ 2 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    linarith
  let Ω : Finset (SimpleGraph V) := (Set.toFinite (prescribedDegreeSet r)).toFinset
  have hΩcoe : (Ω : Set (SimpleGraph V)) = prescribedDegreeSet r :=
    (Set.toFinite (prescribedDegreeSet r)).coe_toFinset
  by_cases hne : Ω.Nonempty
  · let Ω₁ : Finset (SimpleGraph V) := Ω.filter (fun G ↦ G.Adj u v)
    let Ω₀ : Finset (SimpleGraph V) := Ω.filter (fun G ↦ ¬ G.Adj u v)
    let A : Finset (Σ _ : SimpleGraph V, V × V) :=
      Ω₁.sigma (fun G ↦ Finset.univ.filter fun p : V × V ↦ IsGoodSwitch G u v p.1 p.2)
    let B : Finset (Σ _ : SimpleGraph V, V × V) :=
      Ω₀.sigma (fun G ↦ G.neighborFinset u ×ˢ G.neighborFinset v)
    have hAB : #A ≤ #B := by
      refine Finset.card_le_card_of_injOn (fun q ↦ ⟨switchGraph q.1 u v q.2.1 q.2.2, q.2⟩) ?_ ?_
      · intro ⟨G, x, y⟩ hq
        simp only [A, Ω₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        have hGdeg : ∀ w, G.degree w = r w :=
          mem_prescribedDegreeSet_iff_degree.mp (hΩcoe ▸ Finset.mem_coe.mpr hq.1.1)
        have hG'mem : switchGraph G u v x y ∈ Ω := by
          rw [← Finset.mem_coe, hΩcoe, mem_prescribedDegreeSet]
          exact fun w ↦ by rw [switchGraph_preserves_degree hq.2 w, hGdeg w]
        simp only [B, Ω₀, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          mem_neighborFinset]
        exact ⟨⟨hG'mem, switchGraph_not_adj_uv hq.2⟩,
          switchGraph_adj_ux hq.2, switchGraph_adj_vy hq.2⟩
      · intro ⟨G₁, x₁, y₁⟩ hq₁ ⟨G₂, x₂, y₂⟩ hq₂ hEq
        simp only [A, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq₁ hq₂
        have h1 : switchGraph G₁ u v x₁ y₁ = switchGraph G₂ u v x₂ y₂ :=
          (Sigma.mk.inj_iff.mp hEq).1
        rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2) with ⟨rfl, rfl⟩
        have hG : G₁ = G₂ := by
          rw [← switchGraph_involution hq₁.2, ← switchGraph_involution hq₂.2, h1]
        subst hG; rfl
    have hA_ge : #Ω₁ * (L - 8 * Δ ^ 2) ≤ #A := by
      rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun G hG ↦ card_goodSwitch_ge
        (mem_prescribedDegreeSet_iff_degree.mp
          (hΩcoe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hG).1))
        (Finset.mem_filter.mp hG).2 hL
    have hB_eq : #B = #Ω₀ * (r u * r v) := by
      rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun G hG ↦ ?_
      have hGdeg : ∀ w, G.degree w = r w := mem_prescribedDegreeSet_iff_degree.mp
        (hΩcoe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hG).1)
      rw [Finset.card_product, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        hGdeg u, hGdeg v]
    have hnat : #Ω₁ * (L - 8 * Δ ^ 2) ≤ #Ω * (r u * r v) :=
      hA_ge.trans (hAB.trans (hB_eq ▸ Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)))
    have hmeas : (uniformPrescribedDegreeMeasure r).real {G : SimpleGraph V | G.Adj u v} =
        (#Ω₁ : ℝ) / (#Ω : ℝ) := by
      have hset : ({G : SimpleGraph V | G.Adj u v} : Set (SimpleGraph V)) =
          ((Finset.univ.filter (fun G : SimpleGraph V ↦ G.Adj u v) :
            Finset (SimpleGraph V)) : Set (SimpleGraph V)) := by ext G; simp
      have hinter : Ω ∩ Finset.univ.filter (fun G : SimpleGraph V ↦ G.Adj u v) = Ω₁ := by
        ext G; simp [Ω₁]
      rw [measureReal_def, uniformPrescribedDegreeMeasure_def, ← hΩcoe, hset,
        ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [hmeas, div_le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) hden_pos]
    have hreal : (#Ω₁ : ℝ) * ((L - 8 * Δ ^ 2 : ℕ) : ℝ) ≤ (#Ω : ℝ) * ((r u * r v : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((L - 8 * Δ ^ 2 : ℕ) : ℝ) = (L : ℝ) - 8 * (Δ : ℝ) ^ 2 := by
      rw [Nat.cast_sub hL.le]; push_cast; rfl
    rw [hsub] at hreal; linarith
  · have hempty : prescribedDegreeSet r = ∅ := by
      rw [← hΩcoe, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty]
    rw [uniformPrescribedDegreeMeasure_def, hempty, ProbabilityTheory.uniformOn_empty_meas]
    simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    exact div_nonneg (Nat.cast_nonneg _) hden_pos.le

end ResidualEdgeSwitching

/-! ### 6. Nontrivial positive, negative, and active witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsPairing` on the nontrivial carrier `Fin 4`. -/
theorem exists_nontrivial_isPairing_witness :
    (∃ σ : Equiv.Perm (Fin 4), IsPairing σ) ∧ (∃ τ : Equiv.Perm (Fin 4), ¬ IsPairing τ) :=
  ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩, ⟨1, fun h ↦ h.apply_ne 0 rfl⟩⟩

private def cycleFourPairing : Equiv.Perm (HalfEdge (fun _ : Fin 4 ↦ 2)) where
  toFun x := if x.2 = 0 then ⟨x.1 + 1, 1⟩ else ⟨x.1 - 1, 0⟩
  invFun x := if x.2 = 0 then ⟨x.1 + 1, 1⟩ else ⟨x.1 - 1, 0⟩
  left_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp
  right_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp

private def selfLoopFourPairing : Equiv.Perm (HalfEdge (fun _ : Fin 4 ↦ 2)) where
  toFun x := if x.2 = 0 then ⟨x.1, 1⟩ else ⟨x.1, 0⟩
  invFun x := if x.2 = 0 then ⟨x.1, 1⟩ else ⟨x.1, 0⟩
  left_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp
  right_inv x := by rcases x with ⟨v, i⟩; fin_cases i <;> simp

/-- Positive and negative witnesses for `IsSimplePairing` (and `prescribedDegreeSet`) on the
nontrivial 2-regular degree sequence `d = fun _ : Fin 4 ↦ 2`. -/
theorem exists_nontrivial_isSimplePairing_witness :
    (∃ σ : Equiv.Perm (HalfEdge (fun _ : Fin 4 ↦ 2)), IsSimplePairing σ) ∧
      (∃ τ : Equiv.Perm (HalfEdge (fun _ : Fin 4 ↦ 2)), IsPairing τ ∧ ¬ IsSimplePairing τ) :=
  ⟨⟨cycleFourPairing, by decide⟩, ⟨selfLoopFourPairing, by decide, by decide⟩⟩

/-- Active witness showing that the hypotheses of `uniformPrescribedDegreeMeasure_real_adj_le`
(`8 * Δ ^ 2 < L` and `(prescribedDegreeSet r).Nonempty`) are simultaneously satisfiable on a
nontrivial graph (`Fin 10` with constant degree `1`). -/
theorem exists_nontrivial_switching_bound_witness :
    let r : Fin 10 → ℕ := fun _ ↦ 1
    8 * (Finset.univ.sup r) ^ 2 < ∑ w : Fin 10, r w ∧
      (prescribedDegreeSet r).Nonempty := by
  dsimp only
  refine ⟨by decide, ?_⟩
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j ↦ i ≠ j ∧ i.val / 2 = j.val / 2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, mem_prescribedDegreeSet_iff_degree.mpr fun v ↦ ?_⟩
  fin_cases v <;> decide

end Witnesses

end SimpleGraph
