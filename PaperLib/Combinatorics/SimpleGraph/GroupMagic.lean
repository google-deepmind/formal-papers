module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Group-Magic and Group Vertex-Magic Graph Labelings

Reusable theory of abelian-group edge-magic labelings (`IsGroupEdgeMagicLabeling`,
`IsGroupEdgeMagic`), abelian-group vertex-magic labelings (`IsVertexMagicLabeling`,
`IsVertexMagic`), and group vertex-magic simple graphs (`IsGroupVertexMagic`), together with weak
and strong support vertices (`IsWeakSupportVertex`, `IsStrongSupportVertex`), subgroup pushforward
and universe invariance, isomorphism invariance, regular-graph sufficiency, neighborhood-inclusion
obstructions, and the degree-parity characterization over `ZMod 2`, proved under standard Lean
axioms.

## Main declarations

- **Edge group-magic labelings**: `SimpleGraph.IsGroupEdgeMagicLabeling`,
  `SimpleGraph.isGroupEdgeMagicLabeling_def`, `SimpleGraph.isGroupEdgeMagicLabeling_iff`,
  `SimpleGraph.IsGroupEdgeMagic`, `SimpleGraph.isGroupEdgeMagic_def`,
  `SimpleGraph.isGroupEdgeMagic_iff`, `SimpleGraph.Iso.isGroupEdgeMagicLabeling_pullback_iff`,
  `SimpleGraph.Iso.isGroupEdgeMagic_iff`.
- **Weak and strong support vertices**: `SimpleGraph.IsWeakSupportVertex`,
  `SimpleGraph.isWeakSupportVertex_def`, `SimpleGraph.isWeakSupportVertex_iff`,
  `SimpleGraph.IsStrongSupportVertex`, `SimpleGraph.isStrongSupportVertex_def`,
  `SimpleGraph.isStrongSupportVertex_iff`,
  `SimpleGraph.IsWeakSupportVertex.not_isStrongSupportVertex`,
  `SimpleGraph.isSupportVertex_iff_weak_or_strong`, `SimpleGraph.Iso.isWeakSupportVertex_iff`,
  `SimpleGraph.Iso.isStrongSupportVertex_iff`.
- **Vertex group-magic labelings & group vertex-magic graphs**:
  `SimpleGraph.IsVertexMagicLabeling`, `SimpleGraph.isVertexMagicLabeling_def`,
  `SimpleGraph.isVertexMagicLabeling_iff`, `SimpleGraph.IsVertexMagic`,
  `SimpleGraph.isVertexMagic_def`, `SimpleGraph.isVertexMagic_iff`,
  `SimpleGraph.IsGroupVertexMagic`, `SimpleGraph.isGroupVertexMagic_def`,
  `SimpleGraph.isGroupVertexMagic_iff`, `SimpleGraph.IsVertexMagic.of_injective_addMonoidHom`,
  `SimpleGraph.IsGroupVertexMagic.isVertexMagic`, `SimpleGraph.isGroupVertexMagic_iff_univ`,
  `SimpleGraph.Iso.isVertexMagicLabeling_iff`, `SimpleGraph.Iso.isVertexMagic_iff`,
  `SimpleGraph.Iso.isGroupVertexMagic_iff`.
- **Structural criteria**:
  `SimpleGraph.IsVertexMagicLabeling.apply_eq_of_isSupportVertex`,
  `SimpleGraph.IsVertexMagicLabeling.magicConstant_ne_zero_of_isSupportVertex`,
  `SimpleGraph.IsRegularOfDegree.isVertexMagic`,
  `SimpleGraph.IsRegularOfDegree.isGroupVertexMagic`,
  `SimpleGraph.not_isVertexMagic_of_card_inter_neighborFinset`,
  `SimpleGraph.isVertexMagic_zmod_two_iff`.

## References

* Qianfen Liao, Weijun Liu, *The group vertex magicness of unicyclic and bicyclic graphs*,
  arXiv:2303.04588 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Edge Group-Magic Labelings -/

section EdgeGroupMagic

variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `f : G.EdgeLabeling A` is an `A`-magic edge labeling with magic constant `μ`
if every edge receives a nonzero label and every vertex has incident edge weight `μ`. -/
def IsGroupEdgeMagicLabeling [AddCommGroup A] (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling A) (μ : A) : Prop :=
  (∀ e : G.edgeSet, f e ≠ 0) ∧ ∀ v : V, G.inducedWeight f v = μ

theorem isGroupEdgeMagicLabeling_def [AddCommGroup A] (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling A) (μ : A) :
    G.IsGroupEdgeMagicLabeling f μ ↔
      (∀ e : G.edgeSet, f e ≠ 0) ∧ ∀ v : V, G.inducedWeight f v = μ := by
  rfl

@[simp, grind =]
theorem isGroupEdgeMagicLabeling_iff [AddCommGroup A] [Finite G.edgeSet]
    {f : G.EdgeLabeling A} {μ : A} :
    G.IsGroupEdgeMagicLabeling f μ ↔
      (∀ e : G.edgeSet, f e ≠ 0) ∧ ∀ v : V, G.inducedWeight f v = μ := by
  rfl

/-- A graph `G` is `A`-magic (in the edge-labeling sense of Lee, Sun, and Wen) if it admits an
`A`-magic edge labeling for some magic constant `μ : A`. -/
def IsGroupEdgeMagic (G : SimpleGraph V) [Finite G.edgeSet] (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (f : G.EdgeLabeling A) (μ : A), G.IsGroupEdgeMagicLabeling f μ

theorem isGroupEdgeMagic_def (G : SimpleGraph V) [Finite G.edgeSet] (A : Type*) [AddCommGroup A] :
    G.IsGroupEdgeMagic A ↔ ∃ (f : G.EdgeLabeling A) (μ : A), G.IsGroupEdgeMagicLabeling f μ := by
  rfl

@[simp, grind =]
theorem isGroupEdgeMagic_iff [Finite G.edgeSet] [AddCommGroup A] :
    G.IsGroupEdgeMagic A ↔ ∃ (f : G.EdgeLabeling A) (μ : A), G.IsGroupEdgeMagicLabeling f μ := by
  rfl

/-- Graph isomorphisms preserve `A`-magic edge labelings under pullback. -/
theorem Iso.isGroupEdgeMagicLabeling_pullback_iff [AddCommGroup A] [Finite G.edgeSet]
    [Finite H.edgeSet] (φ : G ≃g H) (f : H.EdgeLabeling A) (μ : A) :
    G.IsGroupEdgeMagicLabeling (f.pullback φ.toHom) μ ↔ H.IsGroupEdgeMagicLabeling f μ := by
  simp only [isGroupEdgeMagicLabeling_iff, φ.inducedWeight_pullback]
  refine and_congr ?_ ?_
  · refine ⟨fun h e ↦ ?_, fun h e ↦ h _⟩
    obtain ⟨e₀, rfl⟩ := (φ.mapEdgeSet : G.edgeSet ≃ H.edgeSet).surjective e
    exact h e₀
  · exact ⟨fun h w ↦ by simpa using h (φ.symm w), fun h v ↦ h (φ v)⟩

/-- Graph isomorphisms preserve edge `A`-magicness. -/
theorem Iso.isGroupEdgeMagic_iff [AddCommGroup A] [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) : G.IsGroupEdgeMagic A ↔ H.IsGroupEdgeMagic A :=
  ⟨fun ⟨f, μ, hf⟩ ↦ ⟨f.pullback φ.symm.toHom, μ,
      (φ.symm.isGroupEdgeMagicLabeling_pullback_iff f μ).mpr hf⟩,
    fun ⟨f, μ, hf⟩ ↦ ⟨f.pullback φ.toHom, μ,
      (φ.isGroupEdgeMagicLabeling_pullback_iff f μ).mpr hf⟩⟩

end EdgeGroupMagic

/-! ### 2. Weak and Strong Support Vertices -/

section SupportVertices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` is a **weak support vertex** of `G` if it is adjacent to a unique leaf of `G`. -/
def IsWeakSupportVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃! w : V, G.Adj v w ∧ G.IsLeaf w

theorem isWeakSupportVertex_def (G : SimpleGraph V) (v : V) :
    G.IsWeakSupportVertex v ↔ ∃! w : V, G.Adj v w ∧ G.IsLeaf w := by
  rfl

@[simp, grind =]
theorem isWeakSupportVertex_iff {v : V} :
    G.IsWeakSupportVertex v ↔ ∃! w : V, G.Adj v w ∧ G.IsLeaf w := by
  rfl

/-- A vertex `v` is a **strong support vertex** of `G` if it is adjacent to at least two distinct
leaves of `G`. -/
def IsStrongSupportVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.IsLeaf w₁ ∧ G.Adj v w₂ ∧ G.IsLeaf w₂

theorem isStrongSupportVertex_def (G : SimpleGraph V) (v : V) :
    G.IsStrongSupportVertex v ↔
      ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.IsLeaf w₁ ∧ G.Adj v w₂ ∧ G.IsLeaf w₂ := by
  rfl

@[simp, grind =]
theorem isStrongSupportVertex_iff {v : V} :
    G.IsStrongSupportVertex v ↔
      ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.IsLeaf w₁ ∧ G.Adj v w₂ ∧ G.IsLeaf w₂ := by
  rfl

/-- Every weak support vertex is a support vertex. -/
theorem IsWeakSupportVertex.isSupportVertex {v : V} (hv : G.IsWeakSupportVertex v) :
    G.IsSupportVertex v := by
  obtain ⟨w, hw, _⟩ := isWeakSupportVertex_iff.mp hv
  exact isSupportVertex_iff.mpr ⟨w, hw⟩

/-- Every strong support vertex is a support vertex. -/
theorem IsStrongSupportVertex.isSupportVertex {v : V} (hv : G.IsStrongSupportVertex v) :
    G.IsSupportVertex v := by
  obtain ⟨w₁, _, _, hw₁, hl₁, _, _⟩ := isStrongSupportVertex_iff.mp hv
  exact isSupportVertex_iff.mpr ⟨w₁, hw₁, hl₁⟩

/-- Weak and strong support vertices are mutually exclusive. -/
theorem IsWeakSupportVertex.not_isStrongSupportVertex {v : V} (hv : G.IsWeakSupportVertex v) :
    ¬ G.IsStrongSupportVertex v := by
  intro hs
  obtain ⟨w₁, w₂, hne, ha₁, hl₁, ha₂, hl₂⟩ := isStrongSupportVertex_iff.mp hs
  obtain ⟨w, _, huniq⟩ := isWeakSupportVertex_iff.mp hv
  exact hne ((huniq w₁ ⟨ha₁, hl₁⟩).trans (huniq w₂ ⟨ha₂, hl₂⟩).symm)

/-- A vertex is a support vertex if and only if it is either a weak or a strong support vertex. -/
theorem isSupportVertex_iff_weak_or_strong {v : V} :
    G.IsSupportVertex v ↔ G.IsWeakSupportVertex v ∨ G.IsStrongSupportVertex v := by
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hvw, hlw⟩ := isSupportVertex_iff.mp hv
    by_cases hall : ∀ u : V, G.Adj v u ∧ G.IsLeaf u → u = w
    · exact Or.inl (isWeakSupportVertex_iff.mpr ⟨w, ⟨hvw, hlw⟩, hall⟩)
    · push Not at hall
      obtain ⟨u, ⟨hvu, hlu⟩, huw⟩ := hall
      exact Or.inr (isStrongSupportVertex_iff.mpr ⟨w, u, huw.symm, hvw, hlw, hvu, hlu⟩)
  · rcases h with hw | hs
    · exact hw.isSupportVertex
    · obtain ⟨w₁, _, _, hw₁, hl₁, _, _⟩ := isStrongSupportVertex_iff.mp hs
      exact isSupportVertex_iff.mpr ⟨w₁, hw₁, hl₁⟩

/-- Graph isomorphisms preserve weak support vertices. -/
theorem Iso.isWeakSupportVertex_iff (e : G ≃g H) (v : V) :
    G.IsWeakSupportVertex v ↔ H.IsWeakSupportVertex (e v) := by
  simp only [SimpleGraph.isWeakSupportVertex_iff]
  refine ⟨fun ⟨w, ⟨hvw, hlw⟩, huniq⟩ ↦
      ⟨e w, ⟨e.map_adj_iff.mpr hvw, (e.isLeaf_iff w).mp hlw⟩, fun u ⟨hau, hlu⟩ ↦ ?_⟩,
    fun ⟨w, ⟨hvw, hlw⟩, huniq⟩ ↦
      ⟨e.symm w, ⟨e.map_adj_iff.mp (by simpa using hvw), (e.symm.isLeaf_iff w).mp hlw⟩,
        fun u ⟨hau, hlu⟩ ↦ ?_⟩⟩
  · have := huniq (e.symm u) ⟨e.map_adj_iff.mp (by simpa using hau),
      (e.isLeaf_iff (e.symm u)).mpr (by simpa using hlu)⟩
    simp [← this]
  · have := huniq (e u) ⟨e.map_adj_iff.mpr hau, (e.isLeaf_iff u).mp hlu⟩
    simp [← this]

/-- Graph isomorphisms preserve strong support vertices. -/
theorem Iso.isStrongSupportVertex_iff (e : G ≃g H) (v : V) :
    G.IsStrongSupportVertex v ↔ H.IsStrongSupportVertex (e v) := by
  simp only [SimpleGraph.isStrongSupportVertex_iff]
  exact ⟨fun ⟨w₁, w₂, hne, ha₁, hl₁, ha₂, hl₂⟩ ↦
      ⟨e w₁, e w₂, e.injective.ne hne, e.map_adj_iff.mpr ha₁, (e.isLeaf_iff w₁).mp hl₁,
        e.map_adj_iff.mpr ha₂, (e.isLeaf_iff w₂).mp hl₂⟩,
    fun ⟨w₁, w₂, hne, ha₁, hl₁, ha₂, hl₂⟩ ↦
      ⟨e.symm w₁, e.symm w₂, e.symm.injective.ne hne,
        e.map_adj_iff.mp (by simpa using ha₁), (e.symm.isLeaf_iff w₁).mp hl₁,
        e.map_adj_iff.mp (by simpa using ha₂), (e.symm.isLeaf_iff w₂).mp hl₂⟩⟩

end SupportVertices

/-! ### 3. Vertex Group-Magic Labelings and Group Vertex-Magic Graphs -/

section VertexGroupMagic

variable {V W : Type*}

/-- A vertex labeling `ℓ : V → A` is an `A`-vertex magic labeling of `G` with magic constant `μ`
if every vertex receives a nonzero label and every vertex has open-neighborhood sum `μ`. -/
def IsVertexMagicLabeling {A : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [AddCommGroup A] (ℓ : V → A) (μ : A) : Prop :=
  (∀ v : V, ℓ v ≠ 0) ∧ ∀ v : V, G.neighborSum ℓ v = μ

theorem isVertexMagicLabeling_def {A : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [AddCommGroup A] (ℓ : V → A) (μ : A) :
    G.IsVertexMagicLabeling ℓ μ ↔
      (∀ v : V, ℓ v ≠ 0) ∧ ∀ v : V, G.neighborSum ℓ v = μ := by
  rfl

@[simp, grind =]
theorem isVertexMagicLabeling_iff {A : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [AddCommGroup A] {ℓ : V → A} {μ : A} :
    G.IsVertexMagicLabeling ℓ μ ↔
      (∀ v : V, ℓ v ≠ 0) ∧ ∀ v : V, G.neighborSum ℓ v = μ := by
  rfl

/-- `IsVertexMagicLabeling` is independent of the `DecidableRel G.Adj` instance. -/
theorem isVertexMagicLabeling_congr_decidable {A : Type*} (G : SimpleGraph V) [Fintype V]
    [AddCommGroup A] (ℓ : V → A) (μ : A) (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexMagicLabeling V A G _ d₁ _ ℓ μ ↔ @IsVertexMagicLabeling V A G _ d₂ _ ℓ μ := by
  simp only [isVertexMagicLabeling_iff, neighborSum_congr_decidable G ℓ _ d₁ d₂]

/-- A finite simple graph `G` is `A`-vertex magic if it admits an `A`-vertex magic labeling for
some magic constant `μ : A`. -/
def IsVertexMagic (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (ℓ : V → A) (μ : A), G.IsVertexMagicLabeling ℓ μ

theorem isVertexMagic_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (A : Type*) [AddCommGroup A] :
    G.IsVertexMagic A ↔ ∃ (ℓ : V → A) (μ : A), G.IsVertexMagicLabeling ℓ μ := by
  rfl

@[simp, grind =]
theorem isVertexMagic_iff {A : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [AddCommGroup A] :
    G.IsVertexMagic A ↔ ∃ (ℓ : V → A) (μ : A), G.IsVertexMagicLabeling ℓ μ := by
  rfl

/-- `IsVertexMagic` is independent of the `DecidableRel G.Adj` instance. -/
theorem isVertexMagic_congr_decidable {A : Type*} (G : SimpleGraph V) [Fintype V] [AddCommGroup A]
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexMagic V G _ d₁ A _ ↔ @IsVertexMagic V G _ d₂ A _ := by
  simp only [isVertexMagic_iff, isVertexMagicLabeling_congr_decidable G _ _ d₁ d₂]

/-- A finite simple graph `G` is **group vertex magic** if `G` is `A`-vertex magic for every
nontrivial additive abelian group `A` (by `IsGroupVertexMagic.isVertexMagic`, quantifying over
`Type 0` is equivalent to quantifying over any universe `Type w`). -/
def IsGroupVertexMagic (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ (A₀ : Type) [AddCommGroup A₀] [Nontrivial A₀], G.IsVertexMagic A₀

theorem isGroupVertexMagic_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsGroupVertexMagic ↔
      ∀ (A₀ : Type) [AddCommGroup A₀] [Nontrivial A₀], G.IsVertexMagic A₀ := by
  rfl

@[simp, grind =]
theorem isGroupVertexMagic_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsGroupVertexMagic ↔
      ∀ (A₀ : Type) [AddCommGroup A₀] [Nontrivial A₀], G.IsVertexMagic A₀ := by
  rfl

/-- Pushing an `A`-vertex magic labeling forward along an injective `AddMonoidHom` yields a
`B`-vertex magic labeling. -/
theorem IsVertexMagicLabeling.map_injective {A B : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [AddCommGroup A] [AddCommGroup B] {ℓ : V → A} {μ : A}
    (hℓ : G.IsVertexMagicLabeling ℓ μ) {ι : A →+ B} (hι : Function.Injective ι) :
    G.IsVertexMagicLabeling (ι ∘ ℓ) (ι μ) := by
  rw [isVertexMagicLabeling_iff] at hℓ ⊢
  refine ⟨fun v hv ↦ hℓ.1 v (hι (by simpa using hv)), fun v ↦ ?_⟩
  rw [neighborSum_def, Function.comp_def, ← map_sum, ← neighborSum_def, hℓ.2 v]

/-- An injective `AddMonoidHom` transfers `A`-vertex magicness to `B`-vertex magicness. -/
theorem IsVertexMagic.of_injective_addMonoidHom {A B : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [AddCommGroup A] [AddCommGroup B] (hG : G.IsVertexMagic A)
    {ι : A →+ B} (hι : Function.Injective ι) : G.IsVertexMagic B := by
  obtain ⟨ℓ, μ, hℓ⟩ := isVertexMagic_iff.mp hG
  exact isVertexMagic_iff.mpr ⟨ι ∘ ℓ, ι μ, hℓ.map_injective hι⟩

private lemma exists_injective_from_small_addCommGroup (A : Type*) [AddCommGroup A]
    [Nontrivial A] :
    ∃ (A₀ : Type) (_ : AddCommGroup A₀) (_ : Nontrivial A₀) (ι : A₀ →+ A),
      Function.Injective ι := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  by_cases hord : addOrderOf a = 0
  · refine ⟨ℤ, inferInstance, inferInstance, zmultiplesHom A a, fun m n hmn ↦ ?_⟩
    have hmn' : m • a = n • a := hmn
    have hsub : (m - n) • a = 0 := by rw [sub_zsmul, hmn', add_neg_cancel]
    by_cases hz : m - n = 0
    · omega
    · exfalso
      have hdvd : (addOrderOf a : ℤ) ∣ (m - n) := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
      rw [hord, Int.natCast_zero, zero_dvd_iff] at hdvd
      exact hz hdvd
  · have hgt1 : 1 < addOrderOf a := by
      by_contra hle
      have heq1 : addOrderOf a = 1 := by omega
      have h1 : (1 : ℕ) • a = 0 := heq1 ▸ addOrderOf_nsmul_eq_zero a
      exact ha (one_nsmul a ▸ h1)
    have : Fact (1 < addOrderOf a) := ⟨hgt1⟩
    have hkill : (zmultiplesHom A a) (addOrderOf a : ℤ) = 0 := by
      simp [addOrderOf_nsmul_eq_zero]
    let φ : ZMod (addOrderOf a) →+ A := ZMod.lift (addOrderOf a) ⟨zmultiplesHom A a, hkill⟩
    refine ⟨ZMod (addOrderOf a), inferInstance, inferInstance, φ, fun x y hxy ↦ ?_⟩
    have hx : φ x = (x.val : ℤ) • a := by
      have := ZMod.lift_coe (addOrderOf a) ⟨zmultiplesHom A a, hkill⟩ (x.val : ℤ)
      simpa [φ, ZMod.natCast_zmod_val] using this
    have hy : φ y = (y.val : ℤ) • a := by
      have := ZMod.lift_coe (addOrderOf a) ⟨zmultiplesHom A a, hkill⟩ (y.val : ℤ)
      simpa [φ, ZMod.natCast_zmod_val] using this
    have hsub : ((x.val : ℤ) - (y.val : ℤ)) • a = 0 := by
      rw [sub_zsmul, ← hx, ← hy, hxy, add_neg_cancel]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    have hlt1 : (x.val : ℤ) < addOrderOf a := Int.ofNat_lt.mpr x.val_lt
    have hlt2 : (y.val : ℤ) < addOrderOf a := Int.ofNat_lt.mpr y.val_lt
    have hge1 : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
    have hge2 : (0 : ℤ) ≤ y.val := Int.natCast_nonneg _
    have hk0 : k = 0 := by nlinarith
    subst hk0
    have hveq : x.val = y.val := by omega
    exact ZMod.val_injective (addOrderOf a) hveq

/-- Every group vertex-magic graph is `A`-vertex magic for every nontrivial additive abelian group
`A` in **any** universe. -/
theorem IsGroupVertexMagic.isVertexMagic {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsGroupVertexMagic) (A : Type*) [AddCommGroup A] [Nontrivial A] :
    G.IsVertexMagic A := by
  obtain ⟨A₀, _, _, ι, hι⟩ := exists_injective_from_small_addCommGroup A
  exact (isGroupVertexMagic_iff.mp hG A₀).of_injective_addMonoidHom hι

/-- Quantifying over `Type 0` in `IsGroupVertexMagic` is equivalent to quantifying over any
universe `Type w`. -/
theorem isGroupVertexMagic_iff_univ.{w} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsGroupVertexMagic ↔
      ∀ (A : Type w) [AddCommGroup A] [Nontrivial A], G.IsVertexMagic A :=
  ⟨fun hG A _ _ ↦ hG.isVertexMagic A, fun h ↦ isGroupVertexMagic_iff.mpr fun A₀ _ _ ↦ by
    obtain ⟨a, ha⟩ := exists_ne (0 : A₀)
    let _ : AddCommGroup (ULift.{w, 0} A₀) := Equiv.ulift.{w, 0}.addCommGroup
    have _ : Nontrivial (ULift.{w, 0} A₀) :=
      ⟨⟨0⟩, ⟨a⟩, fun h0 ↦ ha (congrArg ULift.down h0).symm⟩
    let downHom : ULift.{w, 0} A₀ →+ A₀ :=
      { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact (h (ULift.{w, 0} A₀)).of_injective_addMonoidHom (ι := downHom) ULift.down_injective⟩

/-- Graph isomorphisms preserve `A`-vertex magic labelings via precomposition. -/
theorem Iso.isVertexMagicLabeling_iff {A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommGroup A]
    (e : G ≃g H) (ℓ : W → A) (μ : A) :
    G.IsVertexMagicLabeling (ℓ ∘ e) μ ↔ H.IsVertexMagicLabeling ℓ μ := by
  rw [SimpleGraph.isVertexMagicLabeling_iff, SimpleGraph.isVertexMagicLabeling_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩
  · refine ⟨fun h w ↦ ?_, fun h v ↦ by rw [e.neighborSum_comp, h (e v)]⟩
    have hv := h (e.symm w)
    rw [e.neighborSum_comp, e.apply_symm_apply] at hv
    exact hv

/-- Graph isomorphisms preserve `A`-vertex magicness. -/
theorem Iso.isVertexMagic_iff {A : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommGroup A] (e : G ≃g H) :
    G.IsVertexMagic A ↔ H.IsVertexMagic A := by
  simp only [SimpleGraph.isVertexMagic_iff]
  exact ⟨fun ⟨ℓ, μ, hℓ⟩ ↦ ⟨ℓ ∘ e.symm, μ, (e.symm.isVertexMagicLabeling_iff ℓ μ).mpr hℓ⟩,
    fun ⟨ℓ, μ, hℓ⟩ ↦ ⟨ℓ ∘ e, μ, (e.isVertexMagicLabeling_iff ℓ μ).mpr hℓ⟩⟩

/-- Graph isomorphisms preserve group vertex magicness. -/
theorem Iso.isGroupVertexMagic_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsGroupVertexMagic ↔ H.IsGroupVertexMagic := by
  simp only [SimpleGraph.isGroupVertexMagic_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ e.isVertexMagic_iff

end VertexGroupMagic

/-! ### 4. Structural Properties, Regularity, Obstructions, and Mod-2 Parity -/

section StructuralProperties

variable {V A : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- At any leaf `w` adjacent to `v`, the neighborhood sum of `ℓ` equals `ℓ v`. -/
theorem neighborSum_eq_of_isLeaf [AddCommMonoid A] (ℓ : V → A) {v w : V}
    (hvw : G.Adj v w) (hw : G.IsLeaf w) : G.neighborSum ℓ w = ℓ v := by
  have hsingleton : G.neighborFinset w = {v} := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hwu ↦ hw.eq_of_adj hwu hvw.symm, fun huv ↦ huv ▸ hvw.symm⟩
  rw [neighborSum_def, hsingleton, Finset.sum_singleton]

/-- Under an `A`-vertex magic labeling with magic constant `μ`, every support vertex receives the
label `μ`. -/
theorem IsVertexMagicLabeling.apply_eq_of_isSupportVertex [AddCommGroup A] {ℓ : V → A} {μ : A}
    (hℓ : G.IsVertexMagicLabeling ℓ μ) {v : V} (hv : G.IsSupportVertex v) : ℓ v = μ := by
  obtain ⟨w, hvw, hlw⟩ := isSupportVertex_iff.mp hv
  exact (G.neighborSum_eq_of_isLeaf ℓ hvw hlw).symm.trans ((isVertexMagicLabeling_iff.mp hℓ).2 w)

/-- If `G` admits an `A`-vertex magic labeling with magic constant `μ` and contains a support
vertex, then `μ ≠ 0`. -/
theorem IsVertexMagicLabeling.magicConstant_ne_zero_of_isSupportVertex [AddCommGroup A]
    {ℓ : V → A} {μ : A} (hℓ : G.IsVertexMagicLabeling ℓ μ) {v : V} (hv : G.IsSupportVertex v) :
    μ ≠ 0 :=
  hℓ.apply_eq_of_isSupportVertex hv ▸ (isVertexMagicLabeling_iff.mp hℓ).1 v

/-- Every `k`-regular graph is `A`-vertex magic for every nontrivial additive abelian group `A`. -/
theorem IsRegularOfDegree.isVertexMagic {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (A : Type*) [AddCommGroup A] [Nontrivial A] : G.IsVertexMagic A := by
  obtain ⟨g, hg⟩ := exists_ne (0 : A)
  refine isVertexMagic_iff.mpr ⟨fun _ ↦ g, k • g, isVertexMagicLabeling_iff.mpr ⟨fun _ ↦ hg, ?_⟩⟩
  intro v
  rw [neighborSum_const, hreg v]

/-- Every regular finite simple graph is group vertex magic. -/
theorem IsRegularOfDegree.isGroupVertexMagic {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.IsGroupVertexMagic :=
  isGroupVertexMagic_iff.mpr fun A _ _ ↦ hreg.isVertexMagic A

/-- Kamatchi's neighborhood-inclusion obstruction: if `|N(u) ∩ N(v)| = deg(v)` and
`deg(u) = deg(v) + 1`, then `G` is not `A`-vertex magic for any additive abelian group `A`. -/
theorem not_isVertexMagic_of_card_inter_neighborFinset [DecidableEq V] [AddCommGroup A]
    {u v : V} (hinter : (G.neighborFinset u ∩ G.neighborFinset v).card = G.degree v)
    (hdeg : G.degree u = G.degree v + 1) : ¬ G.IsVertexMagic A := by
  intro hM
  obtain ⟨ℓ, μ, hℓ⟩ := isVertexMagic_iff.mp hM
  obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
  have hsub : G.neighborFinset v ⊆ G.neighborFinset u := by
    have hle : (G.neighborFinset v).card ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
      rw [hinter, card_neighborFinset_eq_degree]
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := G.neighborFinset v)) hle
    intro x hx
    exact (Finset.mem_inter.mp (heq.symm ▸ hx)).1
  have hcard_sdiff : (G.neighborFinset u \ G.neighborFinset v).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hdeg]
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hunion : G.neighborFinset u = insert z (G.neighborFinset v) := by
    rw [← Finset.singleton_union, ← hz, Finset.sdiff_union_of_subset hsub]
  have hz_notMem : z ∉ G.neighborFinset v := by
    have hmem : z ∈ G.neighborFinset u \ G.neighborFinset v := hz ▸ Finset.mem_singleton_self z
    exact (Finset.mem_sdiff.mp hmem).2
  have hμ : μ = ℓ z + μ := by
    calc
      μ = G.neighborSum ℓ u := (hsum u).symm
      _ = ∑ w ∈ insert z (G.neighborFinset v), ℓ w := by rw [neighborSum_def, hunion]
      _ = ℓ z + G.neighborSum ℓ v := by rw [Finset.sum_insert hz_notMem, neighborSum_def]
      _ = ℓ z + μ := by rw [hsum v]
  exact hne0 z (left_eq_add.mp (add_comm (ℓ z) μ ▸ hμ))

/-- A finite simple graph `G` is `(ZMod 2)`-vertex magic if and only if all vertex degrees of `G`
have the same parity. -/
theorem isVertexMagic_zmod_two_iff :
    G.IsVertexMagic (ZMod 2) ↔ ∀ u v : V, G.degree u % 2 = G.degree v % 2 := by
  have hval : ∀ {f : V → ZMod 2}, (∀ v, f v ≠ 0) → f = fun _ ↦ 1 := by
    intro f hf
    funext v
    have hfv := hf v
    generalize f v = x at hfv ⊢
    fin_cases x
    · exact absurd rfl hfv
    · rfl
  have hcast : ∀ a b : ℕ, ((a : ZMod 2) = (b : ZMod 2)) ↔ a % 2 = b % 2 := by
    intro a b
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  refine ⟨fun hM u v ↦ ?_, fun hpar ↦ ?_⟩
  · obtain ⟨ℓ, μ, hℓ⟩ := isVertexMagic_iff.mp hM
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hℓ1 := hval hne0
    subst hℓ1
    have hu : (G.degree u : ZMod 2) = μ := by simpa [neighborSum_const] using hsum u
    have hv : (G.degree v : ZMod 2) = μ := by simpa [neighborSum_const] using hsum v
    exact (hcast _ _).mp (hu.trans hv.symm)
  · by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      refine isVertexMagic_iff.mpr
        ⟨fun _ ↦ 1, (G.degree v₀ : ZMod 2), isVertexMagicLabeling_iff.mpr ⟨fun _ ↦ by decide, ?_⟩⟩
      intro v
      rw [neighborSum_const, nsmul_one]
      exact (hcast _ _).mpr (hpar v v₀)
    · rw [not_nonempty_iff] at hV
      exact isVertexMagic_iff.mpr
        ⟨fun _ ↦ 1, 0, isVertexMagicLabeling_iff.mpr ⟨fun v ↦ hV.elim v, fun v ↦ hV.elim v⟩⟩

/-- Concrete positive benchmark: every cycle `cycleGraph n` with `3 ≤ n` is group vertex magic. -/
theorem isGroupVertexMagic_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsGroupVertexMagic := by
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := by
    intro v
    rcases n with _ | _ | _ | m
    · omega
    · omega
    · omega
    · exact cycleGraph_degree_three_le
  exact hreg.isGroupVertexMagic

/-- Concrete negative benchmark: `pathGraph 3` is not `(ZMod 2)`-vertex magic and hence not group
vertex magic. -/
theorem not_isGroupVertexMagic_pathGraph_three : ¬ (pathGraph 3).IsGroupVertexMagic := by
  intro hG
  have h2 := isVertexMagic_zmod_two_iff.mp (isGroupVertexMagic_iff.mp hG (ZMod 2)) 0 1
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  omega

end StructuralProperties

end SimpleGraph
