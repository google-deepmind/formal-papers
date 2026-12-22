module

public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Infinite Cardinal Dichromatic Number and Triangle-Free Colorings

This module extends `PaperLib.Combinatorics.Digraph.TournamentColoring` in two directions on
arbitrary universe-polymorphic vertex types `V`:

1. **Cardinal acyclic colorings and cardinal dichromatic number**:
   `Digraph.CardinalAcyclicColorable D κ` (`∃ α: Type u, ∃ c: V → α, #α ≤ κ ∧...`)
   and `Digraph.cardinalDichromaticNumber D: Cardinal.{u}` (the infimum of all cardinals `κ`
   admitting an acyclic `κ`-coloring). We prove finite-cardinal equivalence with
   `Digraph.AcyclicColorable`, countable-coloring equivalence with
   `∃ c: V → ℕ, D.IsAcyclicColoring c`, threshold characterizations for loopless digraphs,
   uncountability criteria (`ℵ₁ ≤ D.cardinalDichromaticNumber` iff no countable acyclic coloring
   exists), induced-subdigraph monotonicity, isomorphism and converse invariance, and equality with
   `(D.chromaticNumber: Cardinal)` when finitely colorable.
2. **Triangle-free colorings and triangle-free chromatic number**:
   `Digraph.IsTriangleFreeColoring` (every color class induces a subdigraph with no cyclic
   triangle), `Digraph.TriangleFreeColorable`, `Digraph.etriangleFreeChromaticNumber: ℕ∞`, and
   `Digraph.triangleFreeChromaticNumber: ℕ`. We prove equivalence with acyclic colorings for
   tournaments, inequality `etriangleFreeChromaticNumber ≤ echromaticNumber`, finite-type
   colorability without looplessness, and the pigeonhole lower bound
   `(Fintype.card V: ℝ) / B ≤ D.triangleFreeChromaticNumber` whenever every triangle-free induced
   subset has size at most `B > 0`.

### Boundary regimes
For a digraph with a self-loop (`¬ D.IsLoopless`), no coloring can be acyclic, so
`{κ | D.CardinalAcyclicColorable κ}` is empty and `sInf ∅ = 0` in `Cardinal`. Every lower bound
or attainment theorem for `Digraph.cardinalDichromaticNumber` therefore carries an explicit
`D.IsLoopless` guard. In contrast, a cyclic triangle requires three pairwise distinct vertices, so
`Digraph.IsTriangleFreeColoring` ignores self-loops and every finite digraph is
`(Nat.card V)`-triangle-free-colorable.

## Main declarations

- `Digraph.CardinalAcyclicColorable`, `Digraph.cardinalDichromaticNumber`,
  `Digraph.cardinalAcyclicColorable_natCast_iff`, `Digraph.cardinalAcyclicColorable_aleph0_iff`,
  `Digraph.IsLoopless.cardinalDichromaticNumber_le_iff`,
  `Digraph.IsLoopless.aleph_one_le_cardinalDichromaticNumber_iff`,
  `Digraph.cardinalDichromaticNumber_eq_natCast_chromaticNumber`
- `Digraph.IsTriangleFreeColoring`, `Digraph.TriangleFreeColorable`,
  `Digraph.etriangleFreeChromaticNumber`, `Digraph.triangleFreeChromaticNumber`,
  `Digraph.IsAcyclicColoring.isTriangleFreeColoring`,
  `Digraph.IsTournament.isTriangleFreeColoring_iff_isAcyclicColoring`,
  `Digraph.etriangleFreeChromaticNumber_le_echromaticNumber`,
  `Digraph.triangleFreeChromaticNumber_le_chromaticNumber`,
  `Digraph.card_le_mul_of_isTriangleFreeColoring`,
  `Digraph.div_le_triangleFreeChromaticNumber`,
  `Digraph.div_le_chromaticNumber_of_isLoopless`

## References

* Arpan Sadhukhan, *A Simple Construction of Tournaments with Finite and Uncountable Dichromatic
  Number*, arXiv:2401.00829 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Cardinal

namespace Digraph

/-! ### 1. Cardinal Acyclic Colorings and Cardinal Dichromatic Number -/

section CardinalColoring
universe u
variable {V W : Type u}

/-- A digraph `D` on `V : Type u` is `κ`-acyclically colorable (`κ : Cardinal.{u}`) if it admits
an acyclic vertex coloring using a color type `α : Type u` of cardinality at most `κ`. -/
def CardinalAcyclicColorable (D : Digraph V) (κ : Cardinal.{u}) : Prop :=
  ∃ (α : Type u) (c : V → α), #α ≤ κ ∧ D.IsAcyclicColoring c

/-- Definitional unfolding of `Digraph.CardinalAcyclicColorable`. -/
lemma cardinalAcyclicColorable_def (D : Digraph V) (κ : Cardinal.{u}) :
    D.CardinalAcyclicColorable κ =
      ∃ (α : Type u) (c : V → α), #α ≤ κ ∧ D.IsAcyclicColoring c := rfl

@[grind =] theorem cardinalAcyclicColorable_iff {D : Digraph V} {κ : Cardinal.{u}} :
    D.CardinalAcyclicColorable κ ↔
      ∃ (α : Type u) (c : V → α), #α ≤ κ ∧ D.IsAcyclicColoring c := .rfl

/-- `CardinalAcyclicColorable` is monotone in the cardinal bound `κ`. -/
theorem CardinalAcyclicColorable.mono {D : Digraph V} {κ μ : Cardinal.{u}}
    (h : D.CardinalAcyclicColorable κ) (hle : κ ≤ μ) : D.CardinalAcyclicColorable μ :=
  let ⟨α, c, hα, hc⟩ := h; ⟨α, c, hα.trans hle, hc⟩

/-- Every cardinally acyclically colorable digraph is loopless. -/
theorem CardinalAcyclicColorable.isLoopless {D : Digraph V} {κ : Cardinal.{u}}
    (h : D.CardinalAcyclicColorable κ) : D.IsLoopless :=
  let ⟨_, _, _, hc⟩ := h; hc.isLoopless

/-- Every digraph on an empty vertex type is `κ`-acyclically colorable for every `κ`. -/
theorem CardinalAcyclicColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (κ : Cardinal.{u}) :
    D.CardinalAcyclicColorable κ :=
  ⟨PEmpty, isEmptyElim, by simp, fun _ ↦ isAcyclic_of_isEmpty _⟩

/-- Any acyclic coloring `c : V → α` (`α : Type u`) with `#α ≤ κ` witnesses
`D.CardinalAcyclicColorable κ`. -/
theorem IsAcyclicColoring.cardinalAcyclicColorable {D : Digraph V} {α : Type u} {c : V → α}
    (hc : D.IsAcyclicColoring c) {κ : Cardinal.{u}} (hα : #α ≤ κ) :
    D.CardinalAcyclicColorable κ :=
  ⟨α, c, hα, hc⟩

/-- `CardinalAcyclicColorable` is hereditary under taking induced subdigraphs. -/
theorem CardinalAcyclicColorable.induce {D : Digraph V} {κ : Cardinal.{u}}
    (h : D.CardinalAcyclicColorable κ) (S : Set V) : (D.induce S).CardinalAcyclicColorable κ :=
  let ⟨α, c, hα, hc⟩ := h; ⟨α, fun x ↦ c x.val, hα, hc.induce S⟩

/-- Digraph isomorphisms between types in the same universe preserve `CardinalAcyclicColorable`. -/
theorem Iso.cardinalAcyclicColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {κ : Cardinal.{u}} : D.CardinalAcyclicColorable κ ↔ E.CardinalAcyclicColorable κ :=
  ⟨fun ⟨α, c, hα, hc⟩ ↦ ⟨α, c ∘ φ.symm, hα, Iso.isAcyclicColoring_comp φ.symm hc⟩,
    fun ⟨α, c, hα, hc⟩ ↦ ⟨α, c ∘ φ, hα, Iso.isAcyclicColoring_comp φ hc⟩⟩

/-- Arc reversal preserves and reflects `CardinalAcyclicColorable`. -/
@[simp] theorem cardinalAcyclicColorable_reverse_iff {D : Digraph V} {κ : Cardinal.{u}} :
    D.reverse.CardinalAcyclicColorable κ ↔ D.CardinalAcyclicColorable κ := by
  simp only [cardinalAcyclicColorable_iff, isAcyclicColoring_reverse_iff]

/-- Finite `n`-acyclic colorability implies `(n : Cardinal.{u})`-acyclic colorability. -/
theorem AcyclicColorable.cardinalAcyclicColorable {D : Digraph V} {n : ℕ}
    (h : D.AcyclicColorable n) : D.CardinalAcyclicColorable (n : Cardinal.{u}) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨ULift.{u} (Fin n), ULift.up ∘ c, ?_, hc.comp_injective ULift.up_injective⟩
  simp

/-- For a finite cardinal `(n : Cardinal.{u})`, `CardinalAcyclicColorable` coincides with
`AcyclicColorable`. -/
theorem cardinalAcyclicColorable_natCast_iff {D : Digraph V} {n : ℕ} :
    D.CardinalAcyclicColorable (n : Cardinal.{u}) ↔ D.AcyclicColorable n := by
  refine ⟨fun ⟨α, c, hα, hc⟩ ↦ ?_, AcyclicColorable.cardinalAcyclicColorable⟩
  have hfin : Finite α :=
    mk_lt_aleph0_iff.mp (hα.trans_lt Cardinal.natCast_lt_aleph0)
  cases nonempty_fintype α
  have hcard : Fintype.card α ≤ n := by
    rw [← Nat.cast_le (α := Cardinal.{u}), ← Cardinal.mk_fintype]
    exact hα
  exact ⟨Fin.castLE hcard ∘ Fintype.equivFin α ∘ c,
    hc.comp_injective ((Fin.castLE_injective hcard).comp (Fintype.equivFin α).injective)⟩

/-- A digraph on `V : Type u` is `ℵ₀`-acyclically colorable iff it admits an acyclic `ℕ`-coloring.
-/
theorem cardinalAcyclicColorable_aleph0_iff {D : Digraph V} :
    D.CardinalAcyclicColorable (ℵ₀ : Cardinal.{u}) ↔ ∃ c : V → ℕ, D.IsAcyclicColoring c := by
  constructor
  · rintro ⟨α, c, hα, hc⟩
    have hcnt : Countable α := Cardinal.mk_le_aleph0_iff.mp hα
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
    exact ⟨f ∘ c, hc.comp_injective hf⟩
  · rintro ⟨c, hc⟩
    exact ⟨ULift.{u} ℕ, ULift.up ∘ c, by simp, hc.comp_injective ULift.up_injective⟩

/-- Every loopless digraph on `V` is `#V`-acyclically colorable via the identity coloring. -/
theorem IsLoopless.cardinalAcyclicColorable_mk {D : Digraph V} (hD : D.IsLoopless) :
    D.CardinalAcyclicColorable #V := by
  refine ⟨V, id, le_rfl, fun a x hx ↦ ?_⟩
  obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.mp hx
  have hadj : D.Adj x.val y.val := induce_adj.mp hxy
  have heq : x.val = y.val := x.property.trans y.property.symm
  exact hD.not_adj_self x.val (heq ▸ hadj)

/-- The cardinal dichromatic number of a digraph `D` on `V : Type u`, defined as the infimum of all
cardinals `κ : Cardinal.{u}` for which `D` is `κ`-acyclically colorable. -/
noncomputable def cardinalDichromaticNumber (D : Digraph V) : Cardinal.{u} :=
  sInf (Set.ofPred D.CardinalAcyclicColorable)

/-- Definitional unfolding of `Digraph.cardinalDichromaticNumber`. -/
lemma cardinalDichromaticNumber_def (D : Digraph V) :
    D.cardinalDichromaticNumber = sInf (Set.ofPred D.CardinalAcyclicColorable) := rfl

/-- For a loopless digraph `D`, `D` is `D.cardinalDichromaticNumber`-acyclically colorable. -/
theorem IsLoopless.cardinalDichromaticNumber_mem {D : Digraph V} (hD : D.IsLoopless) :
    D.CardinalAcyclicColorable D.cardinalDichromaticNumber := by
  change D.cardinalDichromaticNumber ∈ Set.ofPred D.CardinalAcyclicColorable
  exact csInf_mem ⟨#V, hD.cardinalAcyclicColorable_mk⟩

/-- For a loopless digraph `D` on `V`, `D.cardinalDichromaticNumber ≤ #V`. -/
theorem IsLoopless.cardinalDichromaticNumber_le_mk {D : Digraph V} (hD : D.IsLoopless) :
    D.cardinalDichromaticNumber ≤ #V :=
  csInf_le (OrderBot.bddBelow _) hD.cardinalAcyclicColorable_mk

/-- Upper-bound threshold characterization of `D.cardinalDichromaticNumber` for loopless `D`. -/
theorem IsLoopless.cardinalDichromaticNumber_le_iff {D : Digraph V} (hD : D.IsLoopless)
    {κ : Cardinal.{u}} : D.cardinalDichromaticNumber ≤ κ ↔ D.CardinalAcyclicColorable κ :=
  ⟨fun hle ↦ hD.cardinalDichromaticNumber_mem.mono hle,
    fun hcol ↦ csInf_le (OrderBot.bddBelow _) hcol⟩

/-- Strict lower-bound characterization of `D.cardinalDichromaticNumber` for loopless `D`. -/
theorem IsLoopless.lt_cardinalDichromaticNumber_iff {D : Digraph V} (hD : D.IsLoopless)
    {κ : Cardinal.{u}} : κ < D.cardinalDichromaticNumber ↔ ¬ D.CardinalAcyclicColorable κ := by
  rw [← not_le, hD.cardinalDichromaticNumber_le_iff]

/-- For a loopless digraph `D`, `ℵ₁ ≤ D.cardinalDichromaticNumber` iff `D` admits no
`ℵ₀`-acyclic coloring. -/
theorem IsLoopless.aleph_one_le_cardinalDichromaticNumber_iff {D : Digraph V} (hD : D.IsLoopless) :
    (ℵ₁ : Cardinal.{u}) ≤ D.cardinalDichromaticNumber ↔
      ¬ D.CardinalAcyclicColorable (ℵ₀ : Cardinal.{u}) := by
  rw [Cardinal.aleph_one_le_iff, hD.lt_cardinalDichromaticNumber_iff]

/-- If a loopless digraph `D` admits no acyclic `ℕ`-coloring, then `D` has uncountable cardinal
dichromatic number (`ℵ₁ ≤ D.cardinalDichromaticNumber`). -/
theorem IsLoopless.aleph_one_le_cardinalDichromaticNumber_of_not_exists_nat {D : Digraph V}
    (hD : D.IsLoopless) (h : ¬ ∃ c : V → ℕ, D.IsAcyclicColoring c) :
    (ℵ₁ : Cardinal.{u}) ≤ D.cardinalDichromaticNumber :=
  hD.aleph_one_le_cardinalDichromaticNumber_iff.mpr
    (mt cardinalAcyclicColorable_aleph0_iff.mp h)

/-- Induced-subdigraph monotonicity of `cardinalDichromaticNumber` for loopless digraphs. -/
theorem IsLoopless.cardinalDichromaticNumber_induce_le {D : Digraph V} (hD : D.IsLoopless)
    (S : Set V) : (D.induce S).cardinalDichromaticNumber ≤ D.cardinalDichromaticNumber :=
  (hD.induce S).cardinalDichromaticNumber_le_iff.mpr (hD.cardinalDichromaticNumber_mem.induce S)

/-- Digraph isomorphisms between types in the same universe preserve `cardinalDichromaticNumber`. -/
theorem Iso.cardinalDichromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.cardinalDichromaticNumber = E.cardinalDichromaticNumber := by
  have hset : Set.ofPred D.CardinalAcyclicColorable = Set.ofPred E.CardinalAcyclicColorable := by
    ext κ
    simp only [Set.mem_ofPred_eq, φ.cardinalAcyclicColorable_iff]
  simp only [cardinalDichromaticNumber_def, hset]

/-- Arc reversal preserves `cardinalDichromaticNumber`. -/
@[simp] theorem cardinalDichromaticNumber_reverse (D : Digraph V) :
    D.reverse.cardinalDichromaticNumber = D.cardinalDichromaticNumber := by
  have hset :
      Set.ofPred D.reverse.CardinalAcyclicColorable = Set.ofPred D.CardinalAcyclicColorable := by
    ext κ
    simp only [Set.mem_ofPred_eq, cardinalAcyclicColorable_reverse_iff]
  simp only [cardinalDichromaticNumber_def, hset]

/-- When `D.echromaticNumber ≠ ⊤`, `D.cardinalDichromaticNumber` equals
`(D.chromaticNumber : Cardinal)`. -/
theorem cardinalDichromaticNumber_eq_natCast_chromaticNumber {D : Digraph V}
    (htop : D.echromaticNumber ≠ ⊤) :
    D.cardinalDichromaticNumber = (D.chromaticNumber : Cardinal.{u}) := by
  have hcol : D.AcyclicColorable D.chromaticNumber :=
    acyclicColorable_chromaticNumber_of_ne_top htop
  have hD : D.IsLoopless := hcol.isLoopless
  apply le_antisymm
  · exact hD.cardinalDichromaticNumber_le_iff.mpr hcol.cardinalAcyclicColorable
  · obtain ⟨α, c, hα, hc⟩ := hD.cardinalDichromaticNumber_mem
    by_contra hlt
    have hlt' : D.cardinalDichromaticNumber < (D.chromaticNumber : Cardinal.{u}) :=
      lt_of_not_ge hlt
    have hfin : Finite α :=
      mk_lt_aleph0_iff.mp (hα.trans_lt (hlt'.trans Cardinal.natCast_lt_aleph0))
    cases nonempty_fintype α
    have hcard_lt : Fintype.card α < D.chromaticNumber := by
      rw [← Nat.cast_lt (α := Cardinal.{u}), ← Cardinal.mk_fintype]
      exact hα.trans_lt hlt'
    have hcol' : D.AcyclicColorable (Fintype.card α) :=
      ⟨Fintype.equivFin α ∘ c, hc.comp_injective (Fintype.equivFin α).injective⟩
    have hle : D.echromaticNumber ≤ Fintype.card α := hcol'.echromaticNumber_le
    rw [← ENat.natCast_toNat htop, ← chromaticNumber_def, Nat.cast_le] at hle
    exact (not_lt_of_ge hle) hcard_lt

end CardinalColoring

/-! ### 2. Triangle-Free Colorings and Triangle-Free Chromatic Number -/

section TriangleFreeColoring
variable {V W : Type*}

/-- A vertex coloring `c : V → α` of a digraph `D` is triangle-free if no color class induces a
cyclic triangle in `D`. -/
def IsTriangleFreeColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ a : α, ¬ ∃ C : Set (c ⁻¹' {a}), (D.induce (c ⁻¹' {a})).IsCyclicTriangle C

/-- Definitional unfolding of `Digraph.IsTriangleFreeColoring`. -/
lemma isTriangleFreeColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    D.IsTriangleFreeColoring c =
      ∀ a : α, ¬ ∃ C : Set (c ⁻¹' {a}), (D.induce (c ⁻¹' {a})).IsCyclicTriangle C := rfl

@[grind =] theorem isTriangleFreeColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.IsTriangleFreeColoring c ↔
      ∀ a : α, ¬ ∃ C : Set (c ⁻¹' {a}), (D.induce (c ⁻¹' {a})).IsCyclicTriangle C := .rfl

/-- `D.IsTriangleFreeColoring c` holds iff no color class `c ⁻¹' {a}` contains a cyclic triangle of
`D`. -/
theorem isTriangleFreeColoring_iff_forall_not_isCyclicTriangle {D : Digraph V} {α : Type*}
    {c : V → α} :
    D.IsTriangleFreeColoring c ↔ ∀ a : α, ∀ C ⊆ c ⁻¹' {a}, ¬ D.IsCyclicTriangle C := by
  refine forall_congr' fun a ↦ ⟨fun h C hC htri ↦ ?_, fun h ⟨C', hC'⟩ ↦ ?_⟩
  · exact h ⟨Subtype.val ⁻¹' C, (isCyclicTriangle_iff_induce_preimage hC).mp htri⟩
  · exact h (Subtype.val '' C') (Subtype.coe_image_subset (c ⁻¹' {a}) C')
      (isCyclicTriangle_induce_iff.mp hC')

/-- For an oriented digraph `D`, a coloring `c : V → α` is triangle-free iff no three vertices of
the same color form a directed `3`-cycle `u → v → w → u`. -/
theorem IsOriented.isTriangleFreeColoring_iff_forall_not_adj {D : Digraph V} (hD : D.IsOriented)
    {α : Type*} {c : V → α} :
    D.IsTriangleFreeColoring c ↔
      ∀ a : α, ∀ u v w : V,
        c u = a → c v = a → c w = a → ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u) := by
  rw [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle]
  refine forall_congr' fun a ↦ ⟨fun h u v w hu hv hw ⟨huv, hvw, hwu⟩ ↦ ?_, ?_⟩
  · have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huv
    have hvw_ne : v ≠ w := hD.isLoopless.ne_of_adj hvw
    have huw_ne : u ≠ w := fun heq ↦ hD.not_adj_symm huv (heq ▸ hvw)
    refine h {u, v, w} (fun z hz ↦ ?_) ⟨u, v, w, huv_ne, hvw_ne, huw_ne, rfl, huv, hvw, hwu⟩
    rcases hz with rfl | rfl | rfl <;> simp [hu, hv, hw]
  · rintro h C hC ⟨u, v, w, -, -, -, rfl, huv, hvw, hwu⟩
    exact h u v w (hC (by simp)) (hC (by simp)) (hC (by simp)) ⟨huv, hvw, hwu⟩

/-- Every acyclic coloring is triangle-free. -/
theorem IsAcyclicColoring.isTriangleFreeColoring {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsAcyclicColoring c) : D.IsTriangleFreeColoring c := by
  rintro a ⟨_, u, v, w, -, -, -, -, huv, hvw, hwu⟩
  exact hc a u (((Relation.TransGen.single huv).tail hvw).tail hwu)

/-- For a tournament `D`, a coloring is triangle-free if and only if it is acyclic. -/
theorem IsTournament.isTriangleFreeColoring_iff_isAcyclicColoring {D : Digraph V}
    (hD : D.IsTournament) {α : Type*} {c : V → α} :
    D.IsTriangleFreeColoring c ↔ D.IsAcyclicColoring c :=
  forall_congr' fun a ↦ ((hD.induce (c ⁻¹' {a})).isAcyclic_iff_not_exists_isCyclicTriangle).symm

/-- Post-composing a triangle-free coloring with an injective map preserves triangle-freeness. -/
theorem IsTriangleFreeColoring.comp_injective {D : Digraph V} {α β : Type*} {c : V → α}
    (hc : D.IsTriangleFreeColoring c) {f : α → β} (hf : Injective f) :
    D.IsTriangleFreeColoring (f ∘ c) := by
  rw [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle] at hc ⊢
  intro b C hC htri
  obtain ⟨u, v, w, -, -, -, hEq, -⟩ := isCyclicTriangle_iff.mp htri
  have hfb : f (c u) = b := hC (hEq ▸ Set.mem_insert u _)
  exact hc (c u) C (fun x hx ↦ hf ((hC hx).trans hfb.symm)) htri

/-- Restricting a triangle-free coloring to an induced subdigraph yields a triangle-free coloring.
-/
theorem IsTriangleFreeColoring.induce {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsTriangleFreeColoring c) (S : Set V) :
    (D.induce S).IsTriangleFreeColoring (fun x : S ↦ c x.val) := by
  rw [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle] at hc ⊢
  intro a C' hC' htri
  refine hc a (Subtype.val '' C') ?_ (isCyclicTriangle_induce_iff.mp htri)
  rintro _ ⟨x, hx, rfl⟩
  exact hC' hx

/-- Pulling a triangle-free coloring back along a digraph isomorphism preserves triangle-freeness.
-/
theorem Iso.isTriangleFreeColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} (hc : E.IsTriangleFreeColoring c) : D.IsTriangleFreeColoring (c ∘ φ) := by
  rw [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle] at hc ⊢
  intro a C hC htri
  refine hc a (φ '' C) ?_ (φ.isCyclicTriangle_iff.mpr htri)
  rintro _ ⟨x, hx, rfl⟩
  exact hC hx

/-- Arc reversal preserves and reflects triangle-free colorings. -/
@[simp] theorem isTriangleFreeColoring_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.reverse.IsTriangleFreeColoring c ↔ D.IsTriangleFreeColoring c := by
  simp only [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle, isCyclicTriangle_reverse_iff]

/-- A digraph `D` is `n`-triangle-free-colorable if it admits a triangle-free `Fin n`-coloring. -/
def TriangleFreeColorable (D : Digraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, D.IsTriangleFreeColoring c

/-- Definitional unfolding of `Digraph.TriangleFreeColorable`. -/
lemma triangleFreeColorable_def (D : Digraph V) (n : ℕ) :
    D.TriangleFreeColorable n = ∃ c : V → Fin n, D.IsTriangleFreeColoring c := rfl

@[grind =] theorem triangleFreeColorable_iff {D : Digraph V} {n : ℕ} :
    D.TriangleFreeColorable n ↔ ∃ c : V → Fin n, D.IsTriangleFreeColoring c := .rfl

/-- Every `n`-acyclically colorable digraph is `n`-triangle-free-colorable. -/
theorem AcyclicColorable.triangleFreeColorable {D : Digraph V} {n : ℕ}
    (h : D.AcyclicColorable n) : D.TriangleFreeColorable n :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isTriangleFreeColoring⟩

/-- For a tournament `D`, `n`-triangle-free-colorability coincides with `n`-acyclic colorability.
-/
theorem IsTournament.triangleFreeColorable_iff_acyclicColorable {D : Digraph V}
    (hD : D.IsTournament) {n : ℕ} : D.TriangleFreeColorable n ↔ D.AcyclicColorable n :=
  exists_congr fun _ ↦ hD.isTriangleFreeColoring_iff_isAcyclicColoring

/-- `TriangleFreeColorable` is monotone in the number of colors. -/
theorem TriangleFreeColorable.mono {D : Digraph V} {m n : ℕ} (h : D.TriangleFreeColorable m)
    (hle : m ≤ n) : D.TriangleFreeColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Every digraph on an empty vertex type is `n`-triangle-free-colorable for every `n : ℕ`. -/
theorem TriangleFreeColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.TriangleFreeColorable n :=
  ⟨isEmptyElim, fun _ ⟨_, u, _⟩ ↦ isEmptyElim u.val⟩

@[simp] theorem triangleFreeColorable_zero_iff {D : Digraph V} :
    D.TriangleFreeColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

/-- `TriangleFreeColorable` is hereditary under taking induced subdigraphs. -/
theorem TriangleFreeColorable.induce {D : Digraph V} {n : ℕ} (h : D.TriangleFreeColorable n)
    (S : Set V) : (D.induce S).TriangleFreeColorable n :=
  let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

/-- Digraph isomorphisms preserve and reflect `n`-triangle-free-colorability. -/
theorem Iso.triangleFreeColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.TriangleFreeColorable n ↔ E.TriangleFreeColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, Iso.isTriangleFreeColoring_comp φ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, Iso.isTriangleFreeColoring_comp φ hc⟩⟩

@[simp] theorem triangleFreeColorable_reverse_iff {D : Digraph V} {n : ℕ} :
    D.reverse.TriangleFreeColorable n ↔ D.TriangleFreeColorable n := by
  simp only [triangleFreeColorable_iff, isTriangleFreeColoring_reverse_iff]

/-- Every digraph on a finite vertex type `V` is `(Nat.card V)`-triangle-free-colorable. -/
theorem triangleFreeColorable_of_finite [Finite V] (D : Digraph V) :
    D.TriangleFreeColorable (Nat.card V) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨e, ?_⟩
  rw [isTriangleFreeColoring_iff_forall_not_isCyclicTriangle]
  rintro a C hC ⟨u, v, _, huv, -, -, rfl, -⟩
  have hu : e u = a := hC (by simp)
  have hv : e v = a := hC (by simp)
  exact huv (e.injective (hu.trans hv.symm))

/-- Extended (`ℕ∞`) triangle-free chromatic number of `D`. -/
noncomputable def etriangleFreeChromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.TriangleFreeColorable, (n : ℕ∞)

/-- Definitional unfolding of `Digraph.etriangleFreeChromaticNumber`. -/
lemma etriangleFreeChromaticNumber_def (D : Digraph V) :
    D.etriangleFreeChromaticNumber = ⨅ n ∈ Set.ofPred D.TriangleFreeColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued triangle-free chromatic number of a digraph `D`, defined as
`D.etriangleFreeChromaticNumber.toNat`. -/
noncomputable def triangleFreeChromaticNumber (D : Digraph V) : ℕ :=
  D.etriangleFreeChromaticNumber.toNat

/-- Definitional unfolding of `Digraph.triangleFreeChromaticNumber`. -/
lemma triangleFreeChromaticNumber_def (D : Digraph V) :
    D.triangleFreeChromaticNumber = D.etriangleFreeChromaticNumber.toNat := rfl

/-- Lower-bound threshold characterization of `Digraph.etriangleFreeChromaticNumber`. -/
theorem le_etriangleFreeChromaticNumber_iff {D : Digraph V} {k : ℕ∞} :
    k ≤ D.etriangleFreeChromaticNumber ↔ ∀ n : ℕ, D.TriangleFreeColorable n → k ≤ (n : ℕ∞) := by
  simp [etriangleFreeChromaticNumber]

/-- Every `n`-triangle-free coloring bounds `D.etriangleFreeChromaticNumber` above by `n`. -/
theorem TriangleFreeColorable.etriangleFreeChromaticNumber_le {D : Digraph V} {n : ℕ}
    (h : D.TriangleFreeColorable n) : D.etriangleFreeChromaticNumber ≤ n :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- If `D.TriangleFreeColorable n`, then `D.etriangleFreeChromaticNumber` equals the `sInf` cast. -/
theorem TriangleFreeColorable.etriangleFreeChromaticNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.TriangleFreeColorable n) :
    D.etriangleFreeChromaticNumber = (sInf {m : ℕ | D.TriangleFreeColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, etriangleFreeChromaticNumber]

/-- `D.etriangleFreeChromaticNumber ≠ ⊤` if and only if `D` is `n`-triangle-free-colorable
for some `n : ℕ`. -/
theorem etriangleFreeChromaticNumber_ne_top_iff {D : Digraph V} :
    D.etriangleFreeChromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.TriangleFreeColorable n := by
  simp [etriangleFreeChromaticNumber]

/-- Upper-bound threshold characterization of `Digraph.etriangleFreeChromaticNumber`. -/
theorem etriangleFreeChromaticNumber_le_iff {D : Digraph V} {n : ℕ} :
    D.etriangleFreeChromaticNumber ≤ n ↔ D.TriangleFreeColorable n := by
  refine ⟨fun h ↦ ?_, TriangleFreeColorable.etriangleFreeChromaticNumber_le⟩
  obtain ⟨m, hm⟩ := etriangleFreeChromaticNumber_ne_top_iff.mp
    (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.etriangleFreeChromaticNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.TriangleFreeColorable k}) ⟨m, hm⟩).mono h

/-- When `D.etriangleFreeChromaticNumber ≠ ⊤`, `D` is `D.triangleFreeChromaticNumber`-triangle-free
colorable. -/
theorem triangleFreeColorable_triangleFreeChromaticNumber_of_ne_top {D : Digraph V}
    (h : D.etriangleFreeChromaticNumber ≠ ⊤) :
    D.TriangleFreeColorable D.triangleFreeChromaticNumber := by
  rw [← etriangleFreeChromaticNumber_le_iff, triangleFreeChromaticNumber_def, ENat.natCast_toNat h]

/-- For a finite digraph `D`, `D.etriangleFreeChromaticNumber ≠ ⊤`. -/
theorem etriangleFreeChromaticNumber_ne_top_of_finite [Finite V] (D : Digraph V) :
    D.etriangleFreeChromaticNumber ≠ ⊤ :=
  etriangleFreeChromaticNumber_ne_top_iff.mpr ⟨Nat.card V, triangleFreeColorable_of_finite D⟩

/-- For a finite digraph `D`,
`(D.triangleFreeChromaticNumber : ℕ∞) = D.etriangleFreeChromaticNumber`. -/
theorem natCast_triangleFreeChromaticNumber_eq [Finite V] (D : Digraph V) :
    (D.triangleFreeChromaticNumber : ℕ∞) = D.etriangleFreeChromaticNumber :=
  ENat.natCast_toNat (etriangleFreeChromaticNumber_ne_top_of_finite D)

/-- For a finite digraph `D`, `D.triangleFreeChromaticNumber ≤ n ↔ D.TriangleFreeColorable n`. -/
theorem triangleFreeChromaticNumber_le_iff [Finite V] (D : Digraph V) {n : ℕ} :
    D.triangleFreeChromaticNumber ≤ n ↔ D.TriangleFreeColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_triangleFreeChromaticNumber_eq D,
    etriangleFreeChromaticNumber_le_iff]

/-- For a finite digraph `D`,
`k ≤ D.triangleFreeChromaticNumber ↔ ∀ n, D.TriangleFreeColorable n → k ≤ n`. -/
theorem le_triangleFreeChromaticNumber_iff [Finite V] (D : Digraph V) {k : ℕ} :
    k ≤ D.triangleFreeChromaticNumber ↔ ∀ n : ℕ, D.TriangleFreeColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_triangleFreeChromaticNumber_eq D,
    le_etriangleFreeChromaticNumber_iff]
  simp only [Nat.cast_le]

/-- The extended triangle-free chromatic number is at most the extended dichromatic number. -/
theorem etriangleFreeChromaticNumber_le_echromaticNumber (D : Digraph V) :
    D.etriangleFreeChromaticNumber ≤ D.echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ h ↦
    h.triangleFreeColorable.etriangleFreeChromaticNumber_le

/-- For a finite loopless digraph `D`, `D.triangleFreeChromaticNumber ≤ D.chromaticNumber`. -/
theorem triangleFreeChromaticNumber_le_chromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : D.triangleFreeChromaticNumber ≤ D.chromaticNumber := by
  have hle := etriangleFreeChromaticNumber_le_echromaticNumber D
  rwa [← natCast_triangleFreeChromaticNumber_eq D, ← natCast_chromaticNumber_eq_echromaticNumber hD,
    Nat.cast_le] at hle

/-- For a tournament `D`, the extended triangle-free chromatic number equals `D.echromaticNumber`.
-/
theorem IsTournament.etriangleFreeChromaticNumber_eq_echromaticNumber {D : Digraph V}
    (hD : D.IsTournament) : D.etriangleFreeChromaticNumber = D.echromaticNumber := by
  rw [etriangleFreeChromaticNumber_def, echromaticNumber_def]
  simp only [Set.mem_ofPred_eq, hD.triangleFreeColorable_iff_acyclicColorable]

/-- For any tournament `D`, `D.triangleFreeChromaticNumber = D.chromaticNumber`. -/
theorem IsTournament.triangleFreeChromaticNumber_eq_chromaticNumber {D : Digraph V}
    (hD : D.IsTournament) : D.triangleFreeChromaticNumber = D.chromaticNumber := by
  rw [triangleFreeChromaticNumber_def, chromaticNumber_def,
    hD.etriangleFreeChromaticNumber_eq_echromaticNumber]

/-- **Pigeonhole bound for triangle-free colorings (`ℕ` form)**: if every triangle-free induced
subset of `V` has cardinality at most `B`, then any `n`-triangle-free coloring yields
`Fintype.card V ≤ n * B`. -/
theorem card_le_mul_of_isTriangleFreeColoring [Fintype V] {D : Digraph V} {n B : ℕ}
    {c : V → Fin n} (hc : D.IsTriangleFreeColoring c)
    (hB : ∀ S : Set V, (¬ ∃ C : Set S, (D.induce S).IsCyclicTriangle C) → S.ncard ≤ B) :
    Fintype.card V ≤ n * B := by
  classical
  have hpart :
      Fintype.card V = ∑ a : Fin n, (Finset.univ.filter (fun v : V ↦ c v = a)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
  rw [hpart]
  calc
    ∑ a : Fin n, (Finset.univ.filter (fun v : V ↦ c v = a)).card
      ≤ ∑ _a : Fin n, B := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hnc : (c ⁻¹' {a}).ncard ≤ B := hB (c ⁻¹' {a}) (hc a)
        have hcoe :
            ((Finset.univ.filter (fun v : V ↦ c v = a) : Finset V) : Set V) = c ⁻¹' {a} := by
          ext v; simp
        rwa [← hcoe, Set.ncard_coe_finset] at hnc
    _ = n * B := by simp

/-- **Pigeonhole lower bound for `triangleFreeChromaticNumber` (`ℝ` form)**: if every triangle-free
induced subset of `V` has cardinality at most `B > 0`, then
`(Fintype.card V : ℝ) / B ≤ (D.triangleFreeChromaticNumber : ℝ)`. -/
theorem div_le_triangleFreeChromaticNumber [Fintype V] (D : Digraph V) {B : ℝ} (hBpos : 0 < B)
    (hB : ∀ S : Set V, (¬ ∃ C : Set S, (D.induce S).IsCyclicTriangle C) → (S.ncard : ℝ) ≤ B) :
    (Fintype.card V : ℝ) / B ≤ (D.triangleFreeChromaticNumber : ℝ) := by
  classical
  obtain ⟨c, hc⟩ :=
    triangleFreeColorable_triangleFreeChromaticNumber_of_ne_top
      (etriangleFreeChromaticNumber_ne_top_of_finite D)
  rw [div_le_iff₀ hBpos]
  have hpart :
      (Fintype.card V : ℝ) =
        ∑ a : Fin D.triangleFreeChromaticNumber,
          ((Finset.univ.filter (fun v : V ↦ c v = a)).card : ℝ) := by
    have hnat :
        Fintype.card V =
          ∑ a : Fin D.triangleFreeChromaticNumber,
            (Finset.univ.filter (fun v : V ↦ c v = a)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
    exact_mod_cast hnat
  rw [hpart]
  calc
    ∑ a : Fin D.triangleFreeChromaticNumber,
        ((Finset.univ.filter (fun v : V ↦ c v = a)).card : ℝ)
      ≤ ∑ _a : Fin D.triangleFreeChromaticNumber, B := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hnc : ((c ⁻¹' {a}).ncard : ℝ) ≤ B := hB (c ⁻¹' {a}) (hc a)
        have hcoe :
            ((Finset.univ.filter (fun v : V ↦ c v = a) : Finset V) : Set V) = c ⁻¹' {a} := by
          ext v; simp
        rwa [← hcoe, Set.ncard_coe_finset] at hnc
    _ = (D.triangleFreeChromaticNumber : ℝ) * B := by simp

/-- **Pigeonhole lower bound for `chromaticNumber` (`ℝ` form)**: for a finite loopless digraph `D`,
if every triangle-free induced subset of `V` has cardinality at most `B > 0`, then
`(Fintype.card V : ℝ) / B ≤ (D.chromaticNumber : ℝ)`. -/
theorem div_le_chromaticNumber_of_isLoopless [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {B : ℝ} (hBpos : 0 < B)
    (hB : ∀ S : Set V, (¬ ∃ C : Set S, (D.induce S).IsCyclicTriangle C) → (S.ncard : ℝ) ≤ B) :
    (Fintype.card V : ℝ) / B ≤ (D.chromaticNumber : ℝ) :=
  (D.div_le_triangleFreeChromaticNumber hBpos hB).trans
    (Nat.cast_le.mpr (triangleFreeChromaticNumber_le_chromaticNumber hD))

/-- Positive and negative witnesses on `Fin 3` for `cardinalDichromaticNumber` and
`triangleFreeChromaticNumber`. -/
theorem exists_fin_three_infinite_and_triangleFree_witnesses :
    cycTournamentFinThree.cardinalDichromaticNumber = 2 ∧
      cycTournamentFinThree.triangleFreeChromaticNumber = 2 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).cardinalDichromaticNumber = 1 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).triangleFreeChromaticNumber = 1 := by
  have hT3 : cycTournamentFinThree.IsTournament := isTournament_cycTournamentFinThree
  have hL3 : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsTournament :=
    isTournament_ofLinearOrder _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cardinalDichromaticNumber_eq_natCast_chromaticNumber hT3.echromaticNumber_ne_top,
      chromaticNumber_cycTournamentFinThree]; norm_num
  · rw [hT3.triangleFreeChromaticNumber_eq_chromaticNumber, chromaticNumber_cycTournamentFinThree]
  · rw [cardinalDichromaticNumber_eq_natCast_chromaticNumber hL3.echromaticNumber_ne_top,
      hL3.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]; norm_num
  · rw [hL3.triangleFreeChromaticNumber_eq_chromaticNumber,
      hL3.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]

end TriangleFreeColoring
end Digraph
