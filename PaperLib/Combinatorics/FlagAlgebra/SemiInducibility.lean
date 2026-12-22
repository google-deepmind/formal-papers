module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Red-Blue Graph Semi-Inducibility and Fixed-Density Profiles

This module develops red-blue graph semi-inducibility and fixed-edge-density asymptotic extremal
profiles for finite simple graphs. A red-blue graph `H : SimpleGraph.RedBlueGraph U` consists of
two edge-disjoint simple graphs `H.red` (required adjacencies) and `H.blue` (forbidden
adjacencies) on `U`. An injective map `φ : U ↪ V` is a semi-induced copy of `H` in
`G : SimpleGraph V` (`SimpleGraph.IsSemiInducedCopy H G φ`) if `φ` maps `H.red`-edges to edges of
`G` and `H.blue`-edges to non-edges of `G`. Normalizing the injective copy count
`SimpleGraph.semiInducedCount H G` by `|V| ^ |U|` gives `SimpleGraph.semiInducedDensity H G`.

For a target edge density `β : ℝ`, `SimpleGraph.upperSemiInducibility H β` (`I(H, β)`) and
`SimpleGraph.lowerSemiInducibility H β` (`i(H, β)`) are the supremum and infimum of limiting
semi-induced densities `L` along sequences of graphs `(G n)_{n ≥ 0}` on `Fin n` whose normalized
edge density `SimpleGraph.edgeDensityNormalized (G n)` converges to `β`. For `β ∈ [0, 1]`, we
prove nonemptiness of the limit set via deterministic clique-prefix constructions, establishing
universal `[0, 1]` bounds and variational characterization lemmas.

Finally, we introduce the red-blue star `SimpleGraph.redBlueStar a b` and specifically
`SimpleGraph.semiInducedStar21 = redBlueStar 2 1` (the `4`-vertex star with one center, two red
leaves, and one blue leaf), and prove the exact vertex-degree formulas
`SimpleGraph.semiInducedCount_star21_eq_sum` and `SimpleGraph.semiInducedCount_star21_eq_sum_int`
along with concrete witnesses on `Fin 4`.

## Main declarations

- `SimpleGraph.RedBlueGraph`, `SimpleGraph.RedBlueGraph.compl`,
  `SimpleGraph.RedBlueGraph.ofSimpleGraph`, `SimpleGraph.RedBlueGraph.Iso`: red-blue pattern
  graphs, complementation, embedding of simple graphs, and isomorphisms.
- `SimpleGraph.IsSemiInducedCopy`, `SimpleGraph.semiInducedCount`,
  `SimpleGraph.semiInducedDensity`: semi-induced copy predicate, injective copy count, and
  normalized semi-induced density with `[0, 1]` bounds, complement invariance, and isomorphism
  invariance.
- `SimpleGraph.edgeDensityNormalized`,
  `SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq`,
  `SimpleGraph.tendsto_edgeDensityNormalized_iff_sum_degree`: normalized edge density and its
  asymptotic equivalences with `2 * |E(G)| / |V|^2` and `(∑ v, deg v) / |V|^2`.
- `SimpleGraph.IsSemiInducedGood`, `SimpleGraph.semiInducedLimit`,
  `SimpleGraph.semiInducedLimitSet`, `SimpleGraph.upperSemiInducibility`,
  `SimpleGraph.lowerSemiInducibility`: convergent graph sequences, fixed-density limit sets,
  nonemptiness on `[0, 1]`, and upper/lower semi-inducibility profiles.
- `SimpleGraph.redBlueStar`, `SimpleGraph.semiInducedStar21`,
  `SimpleGraph.semiInducedCount_star21_eq_sum`, `SimpleGraph.semiInducedCount_star21_eq_sum_int`:
  red-blue stars and exact cubic degree formula for `semiInducedStar21`.
- Concrete witnesses on `Fin 4`: `SimpleGraph.semiInducedCount_star21_top_fin_four`,
  `SimpleGraph.semiInducedCount_star21_bot_fin_four`, and
  `SimpleGraph.semiInducedCount_star21_pathGraph_four`.

## References

* Jinghua Deng, Jianfeng Hou, *Fixed-density profiles for the semi-induced 4-vertex star*,
  arXiv:2606.23351 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Filter
open scoped Topology

/-! ### Red-blue graphs and semi-induced copies -/

/-- A red-blue graph on vertex type `U`, consisting of two edge-disjoint simple graphs `red`
(required adjacencies) and `blue` (forbidden adjacencies). -/
@[ext]
structure RedBlueGraph (U : Type*) where
  /-- Required edges. -/
  red : SimpleGraph U
  /-- Forbidden edges (required non-edges). -/
  blue : SimpleGraph U
  /-- Required and forbidden edges are disjoint. -/
  disjoint : Disjoint red blue

namespace RedBlueGraph

/-- Complement of a red-blue graph, swapping required (`red`) and forbidden (`blue`) edges. -/
def compl {U : Type*} (H : RedBlueGraph U) : RedBlueGraph U where
  red := H.blue
  blue := H.red
  disjoint := H.disjoint.symm

@[simp]
theorem compl_red {U : Type*} (H : RedBlueGraph U) : H.compl.red = H.blue := rfl

@[simp]
theorem compl_blue {U : Type*} (H : RedBlueGraph U) : H.compl.blue = H.red := rfl

@[simp]
theorem compl_compl {U : Type*} (H : RedBlueGraph U) : H.compl.compl = H := by ext <;> rfl

/-- Decidable red adjacency for `H.compl`. -/
instance instDecidableRelComplRedAdj {U : Type*} (H : RedBlueGraph U)
    [DecidableRel H.blue.Adj] : DecidableRel H.compl.red.Adj := ‹DecidableRel H.blue.Adj›

/-- Decidable blue adjacency for `H.compl`. -/
instance instDecidableRelComplBlueAdj {U : Type*} (H : RedBlueGraph U)
    [DecidableRel H.red.Adj] : DecidableRel H.compl.blue.Adj := ‹DecidableRel H.red.Adj›

/-- Canonical red-blue graph associated with a simple graph `H`, with `red = H` and
`blue = Hᶜ`. -/
def ofSimpleGraph {U : Type*} (H : SimpleGraph U) : RedBlueGraph U where
  red := H
  blue := Hᶜ
  disjoint := disjoint_compl_right

@[simp]
theorem ofSimpleGraph_red {U : Type*} (H : SimpleGraph U) : (ofSimpleGraph H).red = H := rfl

@[simp]
theorem ofSimpleGraph_blue {U : Type*} (H : SimpleGraph U) : (ofSimpleGraph H).blue = Hᶜ := rfl

@[simp]
theorem compl_ofSimpleGraph {U : Type*} (H : SimpleGraph U) :
    (ofSimpleGraph H).compl = ofSimpleGraph Hᶜ := by ext <;> simp

/-- Decidable red adjacency for `RedBlueGraph.ofSimpleGraph H`. -/
instance instDecidableRelOfSimpleGraphRedAdj {U : Type*} (H : SimpleGraph U)
    [DecidableRel H.Adj] : DecidableRel (ofSimpleGraph H).red.Adj := ‹DecidableRel H.Adj›

/-- Decidable blue adjacency for `RedBlueGraph.ofSimpleGraph H`. -/
instance instDecidableRelOfSimpleGraphBlueAdj {U : Type*} (H : SimpleGraph U)
    [DecidableEq U] [DecidableRel H.Adj] : DecidableRel (ofSimpleGraph H).blue.Adj :=
  inferInstanceAs (DecidableRel Hᶜ.Adj)

/-- Isomorphism of red-blue graphs: a vertex bijection preserving both `red` and `blue`
adjacencies. -/
structure Iso {U₁ U₂ : Type*} (H₁ : RedBlueGraph U₁) (H₂ : RedBlueGraph U₂) extends
    U₁ ≃ U₂ where
  /-- The bijection preserves red adjacency. -/
  map_red_iff' : ∀ {a b : U₁}, H₂.red.Adj (toEquiv a) (toEquiv b) ↔ H₁.red.Adj a b
  /-- The bijection preserves blue adjacency. -/
  map_blue_iff' : ∀ {a b : U₁}, H₂.blue.Adj (toEquiv a) (toEquiv b) ↔ H₁.blue.Adj a b

namespace Iso

/-- Identity isomorphism of a red-blue graph. -/
def refl {U : Type*} (H : RedBlueGraph U) : H.Iso H where
  toEquiv := Equiv.refl U
  map_red_iff' := Iff.rfl
  map_blue_iff' := Iff.rfl

/-- Inverse of a red-blue graph isomorphism. -/
def symm {U₁ U₂ : Type*} {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂} (e : H₁.Iso H₂) :
    H₂.Iso H₁ where
  toEquiv := e.toEquiv.symm
  map_red_iff' {a b} := by
    simpa only [Equiv.apply_symm_apply] using
      (e.map_red_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)).symm
  map_blue_iff' {a b} := by
    simpa only [Equiv.apply_symm_apply] using
      (e.map_blue_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)).symm

/-- Composition of red-blue graph isomorphisms. -/
def trans {U₁ U₂ U₃ : Type*} {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂}
    {H₃ : RedBlueGraph U₃} (e₁ : H₁.Iso H₂) (e₂ : H₂.Iso H₃) : H₁.Iso H₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_red_iff' {a b} := by simp only [Equiv.trans_apply, e₂.map_red_iff', e₁.map_red_iff']
  map_blue_iff' {a b} := by simp only [Equiv.trans_apply, e₂.map_blue_iff', e₁.map_blue_iff']

theorem map_red_iff {U₁ U₂ : Type*} {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂}
    (e : H₁.Iso H₂) {a b : U₁} :
    H₂.red.Adj (e.toEquiv a) (e.toEquiv b) ↔ H₁.red.Adj a b := e.map_red_iff'

theorem map_blue_iff {U₁ U₂ : Type*} {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂}
    (e : H₁.Iso H₂) {a b : U₁} :
    H₂.blue.Adj (e.toEquiv a) (e.toEquiv b) ↔ H₁.blue.Adj a b := e.map_blue_iff'

end Iso

end RedBlueGraph

/-- An injective map `φ : U ↪ V` is a semi-induced copy of `H : RedBlueGraph U` in
`G : SimpleGraph V` if every `H.red`-edge maps to an edge of `G` and every `H.blue`-edge maps to
a non-edge of `G`. -/
def IsSemiInducedCopy {U V : Type*} (H : RedBlueGraph U) (G : SimpleGraph V) (φ : U ↪ V) :
    Prop :=
  (∀ ⦃x y : U⦄, H.red.Adj x y → G.Adj (φ x) (φ y)) ∧
    (∀ ⦃x y : U⦄, H.blue.Adj x y → ¬ G.Adj (φ x) (φ y))

/-- Defining formula for `SimpleGraph.IsSemiInducedCopy`. -/
theorem isSemiInducedCopy_def {U V : Type*} (H : RedBlueGraph U) (G : SimpleGraph V)
    (φ : U ↪ V) :
    IsSemiInducedCopy H G φ =
      ((∀ ⦃x y : U⦄, H.red.Adj x y → G.Adj (φ x) (φ y)) ∧
        (∀ ⦃x y : U⦄, H.blue.Adj x y → ¬ G.Adj (φ x) (φ y))) := rfl

/-- Characterization of `SimpleGraph.IsSemiInducedCopy`. -/
@[simp]
theorem isSemiInducedCopy_iff {U V : Type*} (H : RedBlueGraph U) (G : SimpleGraph V)
    (φ : U ↪ V) :
    IsSemiInducedCopy H G φ ↔
      (∀ ⦃x y : U⦄, H.red.Adj x y → G.Adj (φ x) (φ y)) ∧
        (∀ ⦃x y : U⦄, H.blue.Adj x y → ¬ G.Adj (φ x) (φ y)) := Iff.rfl

/-- Decidability of `IsSemiInducedCopy` for finite pattern vertex types. -/
instance instDecidableIsSemiInducedCopy {U V : Type*} [Fintype U]
    (H : RedBlueGraph U) (G : SimpleGraph V) [DecidableRel H.red.Adj]
    [DecidableRel H.blue.Adj] [DecidableRel G.Adj] (φ : U ↪ V) :
    Decidable (IsSemiInducedCopy H G φ) :=
  decidable_of_iff
    ((∀ x y : U, H.red.Adj x y → G.Adj (φ x) (φ y)) ∧
      (∀ x y : U, H.blue.Adj x y → ¬ G.Adj (φ x) (φ y))) Iff.rfl

/-- Complementation preserves semi-induced copies: `φ` is a semi-induced copy of `H.compl` in `Gᶜ`
iff `φ` is a semi-induced copy of `H` in `G`. -/
theorem isSemiInducedCopy_compl {U V : Type*} (H : RedBlueGraph U) (G : SimpleGraph V)
    (φ : U ↪ V) :
    IsSemiInducedCopy H.compl Gᶜ φ ↔ IsSemiInducedCopy H G φ := by
  simp only [isSemiInducedCopy_iff, RedBlueGraph.compl_red, RedBlueGraph.compl_blue, compl_adj]
  refine ⟨fun ⟨hred, hblue⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x y hxy hadj ↦ (hred hxy).2 hadj⟩,
    fun ⟨hred, hblue⟩ ↦ ⟨fun x y hxy ↦ ⟨φ.injective.ne (H.blue.ne_of_adj hxy), hblue hxy⟩,
      fun x y hxy h ↦ h.2 (hred hxy)⟩⟩
  by_contra hadj
  exact hblue hxy ⟨φ.injective.ne (H.red.ne_of_adj hxy), hadj⟩

/-- Semi-induced copies of `RedBlueGraph.ofSimpleGraph H` coincide with induced graph
embeddings of `H`. -/
theorem isSemiInducedCopy_ofSimpleGraph {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V)
    (φ : U ↪ V) :
    IsSemiInducedCopy (RedBlueGraph.ofSimpleGraph H) G φ ↔
      ∀ x y : U, G.Adj (φ x) (φ y) ↔ H.Adj x y := by
  simp only [isSemiInducedCopy_iff, RedBlueGraph.ofSimpleGraph_red,
    RedBlueGraph.ofSimpleGraph_blue, compl_adj]
  refine ⟨fun ⟨hred, hblue⟩ x y ↦ ⟨fun hadj ↦ ?_, fun hxy ↦ hred hxy⟩,
    fun hiff ↦ ⟨fun x y hxy ↦ (hiff x y).mpr hxy, fun x y hxy hadj ↦ hxy.2 ((hiff x y).mp hadj)⟩⟩
  by_contra hnot
  exact hblue ⟨fun heq ↦ G.ne_of_adj hadj (congrArg φ heq), hnot⟩ hadj

/-- Number of injective maps `φ : U ↪ V` that form a semi-induced copy of `H` in `G`. -/
noncomputable def semiInducedCount {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (IsSemiInducedCopy H G)).card

/-- Defining cardinality formula for `SimpleGraph.semiInducedCount`. -/
theorem semiInducedCount_def {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedCount H G = (Finset.univ.filter (IsSemiInducedCopy H G)).card := rfl

/-- The injective semi-induced copy count is bounded above by `|V| ^ |U|`. -/
theorem semiInducedCount_le_pow {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedCount H G ≤ (Fintype.card V) ^ (Fintype.card U) := by
  classical
  rw [semiInducedCount_def]
  calc
    (Finset.univ.filter (IsSemiInducedCopy H G)).card
      ≤ (Finset.univ : Finset (U ↪ V)).card := Finset.card_filter_le _ _
    _ = Fintype.card (U ↪ V) := Finset.card_univ
    _ ≤ Fintype.card (U → V) :=
        Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
    _ = (Fintype.card V) ^ (Fintype.card U) := Fintype.card_fun

/-- Complementation preserves `semiInducedCount`. -/
theorem semiInducedCount_compl {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedCount H.compl Gᶜ = semiInducedCount H G := by
  rw [semiInducedCount_def, semiInducedCount_def]
  refine Finset.card_bij (fun φ _ ↦ φ)
    (fun φ hφ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ φ, (isSemiInducedCopy_compl H G φ).mp (Finset.mem_filter.mp hφ).2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun φ hφ ↦ ⟨φ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ φ, (isSemiInducedCopy_compl H G φ).mpr (Finset.mem_filter.mp hφ).2⟩, rfl⟩)

/-- Isomorphisms of red-blue pattern graphs and simple host graphs preserve
`semiInducedCount`. -/
theorem semiInducedCount_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel H₁.red.Adj] [DecidableRel H₁.blue.Adj] [DecidableRel G₁.Adj]
    [DecidableRel H₂.red.Adj] [DecidableRel H₂.blue.Adj] [DecidableRel G₂.Adj]
    (eH : H₁.Iso H₂) (eG : G₁ ≃g G₂) :
    semiInducedCount H₁ G₁ = semiInducedCount H₂ G₂ := by
  rw [semiInducedCount_def, semiInducedCount_def]
  let fwd : (U₁ ↪ V₁) → (U₂ ↪ V₂) := fun φ ↦
    (eH.toEquiv.symm.toEmbedding.trans φ).trans eG.toEquiv.toEmbedding
  have hfwd_inj : Function.Injective fwd := by
    intro φ₁ φ₂ h; ext u
    simpa [fwd] using DFunLike.congr_fun h (eH.toEquiv u)
  refine Finset.card_bij (fun φ _ ↦ fwd φ) ?_ (fun _ _ _ _ h ↦ hfwd_inj h) ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSemiInducedCopy_iff] at hφ ⊢
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [fwd, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, eG.map_adj_iff]
      apply hφ.1; rw [← eH.map_red_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hxy
    · simp only [fwd, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, eG.map_adj_iff]
      apply hφ.2; rw [← eH.map_blue_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hxy
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSemiInducedCopy_iff] at hψ
    let φ : U₁ ↪ V₁ := (eH.toEquiv.toEmbedding.trans ψ).trans eG.symm.toEquiv.toEmbedding
    refine ⟨φ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSemiInducedCopy_iff]
      exact ⟨fun x y hxy ↦ by simpa [φ, eG.symm.map_adj_iff] using hψ.1 (eH.map_red_iff.mpr hxy),
        fun x y hxy ↦ by simpa [φ, eG.symm.map_adj_iff] using hψ.2 (eH.map_blue_iff.mpr hxy)⟩
    · ext x; simp [fwd, φ]

/-- Normalized injective semi-induced copy density of `H` in `G`, defined as
`semiInducedCount H G / |V| ^ |U|` (with Lean's standard `/ 0 = 0` convention when `|V| = 0`
and `|U| > 0`). -/
noncomputable def semiInducedDensity {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] : ℝ :=
  (semiInducedCount H G : ℝ) / ((Fintype.card V : ℝ) ^ (Fintype.card U))

/-- Defining ratio formula for `SimpleGraph.semiInducedDensity`. -/
theorem semiInducedDensity_def {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedDensity H G =
      (semiInducedCount H G : ℝ) / ((Fintype.card V : ℝ) ^ (Fintype.card U)) := rfl

/-- Semi-induced density is always nonnegative. -/
theorem semiInducedDensity_nonneg {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    0 ≤ semiInducedDensity H G := by rw [semiInducedDensity_def]; positivity

/-- Semi-induced density is always at most `1`. -/
theorem semiInducedDensity_le_one {U V : Type*} [Fintype U] [Fintype V]
    (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedDensity H G ≤ 1 := by
  rw [semiInducedDensity_def]
  rcases Nat.eq_zero_or_pos ((Fintype.card V) ^ (Fintype.card U)) with h0 | hpos
  · have h0' : (Fintype.card V : ℝ) ^ (Fintype.card U) = 0 := by exact_mod_cast h0
    rw [h0', div_zero]; exact zero_le_one
  · have hpos' : (0 : ℝ) < (Fintype.card V : ℝ) ^ (Fintype.card U) := by exact_mod_cast hpos
    rw [div_le_one hpos']; exact_mod_cast semiInducedCount_le_pow H G

/-- Complementation preserves `semiInducedDensity`. -/
theorem semiInducedDensity_compl {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : RedBlueGraph U) (G : SimpleGraph V)
    [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] [DecidableRel G.Adj] :
    semiInducedDensity H.compl Gᶜ = semiInducedDensity H G := by
  rw [semiInducedDensity_def, semiInducedDensity_def, semiInducedCount_compl]

/-- Isomorphisms of red-blue pattern graphs and simple host graphs preserve
`semiInducedDensity`. -/
theorem semiInducedDensity_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {H₁ : RedBlueGraph U₁} {H₂ : RedBlueGraph U₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel H₁.red.Adj] [DecidableRel H₁.blue.Adj] [DecidableRel G₁.Adj]
    [DecidableRel H₂.red.Adj] [DecidableRel H₂.blue.Adj] [DecidableRel G₂.Adj]
    (eH : H₁.Iso H₂) (eG : G₁ ≃g G₂) :
    semiInducedDensity H₁ G₁ = semiInducedDensity H₂ G₂ := by
  rw [semiInducedDensity_def, semiInducedDensity_def, semiInducedCount_congr eH eG,
    Fintype.card_congr eH.toEquiv, Fintype.card_congr eG.toEquiv]

/-! ### Normalized edge density and asymptotic equivalences -/

/-- Normalized edge density `2 * |E(G)| / (|V| * (|V| - 1))` of a finite simple graph `G`
(equal to `0` when `|V| ≤ 1`). -/
noncomputable def edgeDensityNormalized {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Defining formula for `SimpleGraph.edgeDensityNormalized`. -/
theorem edgeDensityNormalized_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeDensityNormalized G =
      (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := rfl

private lemma card_mul_card_sub_one_nonneg (n : ℕ) :
    (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m => rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity

/-- Normalized edge density is always nonnegative. -/
theorem edgeDensityNormalized_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 ≤ edgeDensityNormalized G := by
  rw [edgeDensityNormalized_def]
  exact div_nonneg (by positivity) (card_mul_card_sub_one_nonneg (Fintype.card V))

/-- Normalized edge density is always at most `1`. -/
theorem edgeDensityNormalized_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeDensityNormalized G ≤ 1 := by
  rw [edgeDensityNormalized_def]
  have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  rcases le_or_gt (Fintype.card V) 1 with hsmall | hlarge
  · have hch : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have he0 : G.edgeFinset.card = 0 := by omega
    simp [he0]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have h1 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have h2 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
        have hlt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hlarge
        linarith
      exact mul_pos h1 h2
    rw [div_le_one hpos]
    have hnat : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    have hch_eq : 2 * ((Fintype.card V).choose 2 : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hcast : ((2 * (Fintype.card V).choose 2 : ℕ) : ℝ) =
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        at hcast
      exact hcast
    exact (by exact_mod_cast Nat.mul_le_mul_left 2 hle :
      2 * (G.edgeFinset.card : ℝ) ≤ 2 * ((Fintype.card V).choose 2 : ℝ)).trans_eq hch_eq

private lemma degree_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (v : V₁) :
    G₁.degree v = G₂.degree (e v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun w _ ↦ e w)
    (fun w hw ↦ (G₂.mem_neighborFinset (e v) (e w)).mpr
      (e.map_adj_iff.mpr ((G₁.mem_neighborFinset v w).mp hw)))
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, (G₁.mem_neighborFinset v (e.symm w)).mpr (by
      have h := e.symm.map_adj_iff.mpr ((G₂.mem_neighborFinset (e v) w).mp hw)
      simpa only [RelIso.symm_apply_apply] using h), e.apply_symm_apply w⟩)

/-- Graph isomorphisms preserve `edgeDensityNormalized`. -/
theorem edgeDensityNormalized_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    edgeDensityNormalized G₁ = edgeDensityNormalized G₂ := by
  have hsum : ∑ v : V₁, G₁.degree v = ∑ w : V₂, G₂.degree w :=
    (Finset.sum_congr rfl fun v _ ↦ degree_congr_iso e v).trans
      (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl)
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    have h1 := G₁.sum_degrees_eq_twice_card_edges
    have h2 := G₂.sum_degrees_eq_twice_card_edges
    omega
  rw [edgeDensityNormalized_def, edgeDensityNormalized_def, hedge, Fintype.card_congr e.toEquiv]

private lemma tendsto_nat_cast_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.ceil b, fun _ hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩

/-- Along any graph sequence with `|V_k| → ∞`, convergence of `edgeDensityNormalized (G k)` to
`β` is equivalent to convergence of `2 * |E(G_k)| / |V_k|^2` to `β`. -/
theorem tendsto_edgeDensityNormalized_iff_two_mul_div_sq {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] {β : ℝ}
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop) :
    Tendsto (fun k ↦ edgeDensityNormalized (G k)) atTop (𝓝 β) ↔
      Tendsto (fun k ↦ (2 * ((G k).edgeFinset.card : ℝ)) / ((Fintype.card (V k) : ℝ) ^ 2))
        atTop (𝓝 β) := by
  have hinv : Tendsto (fun k ↦ (1 : ℝ) / (Fintype.card (V k) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_nat_cast_atTop.comp hcard)
  have hratio1 :
      Tendsto (fun k ↦ ((Fintype.card (V k) : ℝ) - 1) / (Fintype.card (V k) : ℝ))
        atTop (𝓝 1) := by
    have hsub : Tendsto (fun k ↦ (1 : ℝ) - (1 : ℝ) / (Fintype.card (V k) : ℝ))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hcard.eventually_ge_atTop 1] with k hk
    have hk0 : (Fintype.card (V k) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card (V k) ≠ 0)
    field_simp
  have hratio2 :
      Tendsto (fun k ↦ (Fintype.card (V k) : ℝ) / ((Fintype.card (V k) : ℝ) - 1))
        atTop (𝓝 1) := by
    have hinv1 := hratio1.inv₀ one_ne_zero
    rw [inv_one] at hinv1
    exact hinv1.congr fun k ↦ inv_div _ _
  have hev : ∀ᶠ k in atTop,
      (Fintype.card (V k) : ℝ) ≠ 0 ∧ (Fintype.card (V k) : ℝ) - 1 ≠ 0 := by
    filter_upwards [hcard.eventually_ge_atTop 2] with k hk
    have hk0 : (Fintype.card (V k) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card (V k) ≠ 0)
    have hk1 : (Fintype.card (V k) : ℝ) - 1 ≠ 0 := by
      have h1 : (1 : ℝ) < (Fintype.card (V k) : ℝ) := by
        exact_mod_cast (by omega : 1 < Fintype.card (V k))
      linarith
    exact ⟨hk0, hk1⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := h.mul hratio1; rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hev] with k ⟨hk0, hk1⟩; rw [edgeDensityNormalized_def]; field_simp
  · have hmul := h.mul hratio2; rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hev] with k ⟨hk0, hk1⟩; rw [edgeDensityNormalized_def]; field_simp

/-- Along any graph sequence with `|V_k| → ∞`, convergence of `edgeDensityNormalized (G k)` to
`β` is equivalent to convergence of `(∑ v, deg v) / |V_k|^2` to `β`. -/
theorem tendsto_edgeDensityNormalized_iff_sum_degree {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] {β : ℝ}
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop) :
    Tendsto (fun k ↦ edgeDensityNormalized (G k)) atTop (𝓝 β) ↔
      Tendsto
        (fun k ↦ (∑ v : V k, ((G k).degree v : ℝ)) / ((Fintype.card (V k) : ℝ) ^ 2))
        atTop (𝓝 β) := by
  rw [tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard]
  refine tendsto_congr fun k ↦ ?_
  have hsum : (∑ v : V k, ((G k).degree v : ℝ)) = 2 * ((G k).edgeFinset.card : ℝ) := by
    exact_mod_cast (G k).sum_degrees_eq_twice_card_edges
  rw [hsum]

/-! ### Convergent graph sequences and upper/lower semi-inducibility -/

/-- A graph sequence `(G n)_{n ≥ 0}` on `Fin n` is `H`-good if `semiInducedDensity H (G n)`
converges as `n → ∞`. -/
def IsSemiInducedGood {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj] : Prop :=
  ∃ L : ℝ, Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)

/-- Defining existential characterization for `SimpleGraph.IsSemiInducedGood`. -/
theorem isSemiInducedGood_def {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj] :
    IsSemiInducedGood H G =
      (∃ L : ℝ, Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)) := rfl

/-- Limiting semi-induced density of `H` along a sequence `(G n)_{n ≥ 0}`. -/
noncomputable def semiInducedLimit {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj] : ℝ :=
  limUnder atTop (fun n ↦ semiInducedDensity H (G n))

/-- Defining limit formula for `SimpleGraph.semiInducedLimit`. -/
theorem semiInducedLimit_def {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj] :
    semiInducedLimit H G = limUnder atTop (fun n ↦ semiInducedDensity H (G n)) := rfl

/-- If `(G n)_{n ≥ 0}` is `H`-good, its semi-induced densities converge to
`semiInducedLimit H G`. -/
theorem tendsto_semiInducedLimit {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {G : (n : ℕ) → SimpleGraph (Fin n)} [∀ n, DecidableRel (G n).Adj]
    (hG : IsSemiInducedGood H G) :
    Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 (semiInducedLimit H G)) :=
  tendsto_nhds_limUnder hG

/-- Set of limiting semi-induced densities of `H` achievable along sequences `(G n)_{n ≥ 0}` on
`Fin n` whose normalized edge density converges to `β`. -/
def semiInducedLimitSet {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) : Set ℝ :=
  {L : ℝ | ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
    Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) ∧
      Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)}

/-- Defining set-comprehension formula for `SimpleGraph.semiInducedLimitSet`. -/
theorem semiInducedLimitSet_def {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) :
    semiInducedLimitSet H β =
      {L : ℝ | ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
        Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) ∧
          Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)} := rfl

/-- Characterization of membership in `semiInducedLimitSet H β` in terms of `IsSemiInducedGood`
and `semiInducedLimit`. -/
theorem mem_semiInducedLimitSet_iff {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β L : ℝ) :
    L ∈ semiInducedLimitSet H β ↔
      ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
        Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) ∧
          IsSemiInducedGood H G ∧ semiInducedLimit H G = L := by
  simp only [semiInducedLimitSet_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨G, inst, hβ, hL⟩ ↦ ⟨G, inst, hβ, ⟨L, hL⟩, hL.limUnder_eq⟩,
    fun ⟨G, inst, hβ, hgood, hL⟩ ↦ ⟨G, inst, hβ, hL ▸ tendsto_semiInducedLimit H hgood⟩⟩

/-- Upper semi-inducibility `I(H, β)`: supremum of limiting semi-induced densities of `H` along
sequences of graphs on `Fin n` with normalized edge density converging to `β`. -/
noncomputable def upperSemiInducibility {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) : ℝ :=
  sSup (semiInducedLimitSet H β)

/-- Lower semi-inducibility `i(H, β)`: infimum of limiting semi-induced densities of `H` along
sequences of graphs on `Fin n` with normalized edge density converging to `β`. -/
noncomputable def lowerSemiInducibility {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) : ℝ :=
  sInf (semiInducedLimitSet H β)

/-- Defining supremum formula for `SimpleGraph.upperSemiInducibility`. -/
theorem upperSemiInducibility_def {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) :
    upperSemiInducibility H β =
      sSup {L : ℝ | ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
        Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) ∧
          Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)} := rfl

/-- Defining infimum formula for `SimpleGraph.lowerSemiInducibility`. -/
theorem lowerSemiInducibility_def {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (β : ℝ) :
    lowerSemiInducibility H β =
      sInf {L : ℝ | ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
        Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) ∧
          Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)} := rfl

private lemma mem_semiInducedLimitSet_bounds {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {β L : ℝ} (hL : L ∈ semiInducedLimitSet H β) : 0 ≤ L ∧ L ≤ 1 := by
  obtain ⟨G, _, _, hGL⟩ := hL
  exact ⟨ge_of_tendsto hGL (Eventually.of_forall fun n ↦ semiInducedDensity_nonneg H (G n)),
    le_of_tendsto hGL (Eventually.of_forall fun n ↦ semiInducedDensity_le_one H (G n))⟩

private lemma bddAbove_semiInducedLimitSet {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    BddAbove (semiInducedLimitSet H β) := ⟨1, fun _ hL ↦ (mem_semiInducedLimitSet_bounds H hL).2⟩

private lemma bddBelow_semiInducedLimitSet {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    BddBelow (semiInducedLimitSet H β) := ⟨0, fun _ hL ↦ (mem_semiInducedLimitSet_bounds H hL).1⟩

/-! #### Nonemptiness of fixed-density limit sets on `[0, 1]` -/

private def cliquePrefixGraph (k n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i : ℕ) < k ∧ (j : ℕ) < k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelCliquePrefixGraphAdj (k n : ℕ) :
    DecidableRel (cliquePrefixGraph k n).Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (i : ℕ) < k ∧ (j : ℕ) < k))

private def prefixFinset (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k

private lemma card_prefixFinset {k n : ℕ} (hk : k ≤ n) : (prefixFinset k n).card = k := by
  rw [← Finset.card_range k]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (by simpa [prefixFinset] using hi))
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
  have hm_lt : m < k := Finset.mem_range.mp hm
  exact ⟨⟨m, lt_of_lt_of_le hm_lt hk⟩, by simpa [prefixFinset] using hm_lt, rfl⟩

private lemma cliquePrefixGraph_adj (k n : ℕ) (i j : Fin n) :
    (cliquePrefixGraph k n).Adj i j ↔ i ≠ j ∧ (i : ℕ) < k ∧ (j : ℕ) < k := Iff.rfl

private lemma neighborFinset_cliquePrefixGraph {k n : ℕ} (i : Fin n) :
    (cliquePrefixGraph k n).neighborFinset i =
      if (i : ℕ) < k then (prefixFinset k n).erase i else ∅ := by
  split_ifs with hi
  · ext j
    rw [mem_neighborFinset, cliquePrefixGraph_adj, Finset.mem_erase, prefixFinset,
      Finset.mem_filter]
    exact ⟨fun ⟨hne, _, hj⟩ ↦ ⟨hne.symm, Finset.mem_univ j, hj⟩,
      fun ⟨hne, _, hj⟩ ↦ ⟨hne.symm, hi, hj⟩⟩
  · ext j
    simp [cliquePrefixGraph_adj, hi]

private lemma sum_degree_cliquePrefixGraph {k n : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, ((cliquePrefixGraph k n).degree i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
  have hdeg : ∀ i : Fin n, (cliquePrefixGraph k n).degree i =
      if (i : ℕ) < k then k - 1 else 0 := by
    intro i
    rw [SimpleGraph.degree, neighborFinset_cliquePrefixGraph]
    split_ifs with hi
    · rw [Finset.card_erase_of_mem (by simpa [prefixFinset] using hi), card_prefixFinset hk]
    · simp
  have hsum_nat : ∑ i : Fin n, (cliquePrefixGraph k n).degree i = k * (k - 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hdeg i,
      ← Finset.sum_filter (p := fun i : Fin n ↦ (i : ℕ) < k)]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) = prefixFinset k n := rfl
    rw [hfilt, Finset.sum_const, card_prefixFinset hk, smul_eq_mul]
  rw [← Nat.cast_sum, hsum_nat]
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private def IsPrefixValidPartition {U : Type*} (H : RedBlueGraph U) (S : Finset U) : Prop :=
  (∀ ⦃x y : U⦄, H.red.Adj x y → x ∈ S ∧ y ∈ S) ∧
    (∀ ⦃x y : U⦄, H.blue.Adj x y → ¬ (x ∈ S ∧ y ∈ S))

private instance instDecidableIsPrefixValidPartition {U : Type*} [Fintype U] [DecidableEq U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (S : Finset U) :
    Decidable (IsPrefixValidPartition H S) :=
  decidable_of_iff
    ((∀ x y : U, H.red.Adj x y → x ∈ S ∧ y ∈ S) ∧
      (∀ x y : U, H.blue.Adj x y → ¬ (x ∈ S ∧ y ∈ S))) Iff.rfl

private lemma isSemiInducedCopy_cliquePrefixGraph_iff {U : Type*} [Fintype U]
    (H : RedBlueGraph U) (k n : ℕ) (φ : U ↪ Fin n) :
    IsSemiInducedCopy H (cliquePrefixGraph k n) φ ↔
      IsPrefixValidPartition H (Finset.univ.filter fun u : U ↦ φ u ∈ prefixFinset k n) := by
  simp only [isSemiInducedCopy_iff, IsPrefixValidPartition, Finset.mem_filter, Finset.mem_univ,
    true_and, prefixFinset, cliquePrefixGraph_adj]
  constructor
  · rintro ⟨hred, hblue⟩
    refine ⟨fun x y hxy ↦ ⟨(hred hxy).2.1, (hred hxy).2.2⟩,
      fun x y hxy ⟨hx, hy⟩ ↦ hblue hxy ⟨φ.injective.ne (H.blue.ne_of_adj hxy), hx, hy⟩⟩
  · rintro ⟨hred, hblue⟩
    refine ⟨fun x y hxy ↦ ⟨φ.injective.ne (H.red.ne_of_adj hxy), (hred hxy).1, (hred hxy).2⟩,
      fun x y hxy ⟨_, hx, hy⟩ ↦ hblue hxy ⟨hx, hy⟩⟩

private def embeddingSplitEquiv {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) {n : ℕ} (A : Finset (Fin n)) :
    {φ : U ↪ Fin n // (Finset.univ.filter fun u : U ↦ φ u ∈ A) = S} ≃
      (↥S ↪ ↥A) × (↥Sᶜ ↪ ↥Aᶜ) where
  toFun φ :=
    (⟨fun u ↦ ⟨φ.val u.val, by
        have hu : u.val ∈ Finset.univ.filter (fun x : U ↦ φ.val x ∈ A) := by
          rw [φ.property]; exact u.property
        exact (Finset.mem_filter.mp hu).2⟩,
      fun _ _ h ↦ Subtype.ext (φ.val.injective (Subtype.mk.inj h))⟩,
     ⟨fun u ↦ ⟨φ.val u.val, by
        have hu : u.val ∉ Finset.univ.filter (fun x : U ↦ φ.val x ∈ A) := by
          rw [φ.property]; exact Finset.mem_compl.mp u.property
        rw [Finset.mem_filter, not_and] at hu
        exact Finset.mem_compl.mpr (hu (Finset.mem_univ u.val))⟩,
      fun _ _ h ↦ Subtype.ext (φ.val.injective (Subtype.mk.inj h))⟩)
  invFun fg :=
    ⟨⟨fun u ↦ if hu : u ∈ S then (fg.1 ⟨u, hu⟩).val else (fg.2 ⟨u, Finset.mem_compl.mpr hu⟩).val,
      by
        intro u₁ u₂ h
        dsimp only at h
        split_ifs at h with h₁ h₂ h₂
        · exact Subtype.mk.inj (fg.1.injective (Subtype.ext h))
        · exact False.elim ((Finset.mem_compl.mp (fg.2 ⟨u₂, Finset.mem_compl.mpr h₂⟩).property)
            (h ▸ (fg.1 ⟨u₁, h₁⟩).property))
        · exact False.elim ((Finset.mem_compl.mp (fg.2 ⟨u₁, Finset.mem_compl.mpr h₁⟩).property)
            (h.symm ▸ (fg.1 ⟨u₂, h₂⟩).property))
        · exact Subtype.mk.inj (fg.2.injective (Subtype.ext h))⟩,
      by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (if hu : u ∈ S then (fg.1 ⟨u, hu⟩).val else
          (fg.2 ⟨u, Finset.mem_compl.mpr hu⟩).val) ∈ A ↔ u ∈ S
        split_ifs with hu
        · exact iff_of_true (fg.1 ⟨u, hu⟩).property hu
        · exact iff_of_false
            (Finset.mem_compl.mp (fg.2 ⟨u, Finset.mem_compl.mpr hu⟩).property) hu⟩
  left_inv φ := Subtype.ext (Function.Embedding.ext fun u ↦ by
    change (if hu : u ∈ S then _ else _) = φ.val u; split_ifs <;> rfl)
  right_inv fg := Prod.ext
    (Function.Embedding.ext fun u ↦ Subtype.ext (by
      change (if hu : u.val ∈ S then _ else _) = (fg.1 u).val
      split_ifs with h
      · rfl
      · exact False.elim (h u.property)))
    (Function.Embedding.ext fun u ↦ Subtype.ext (by
      change (if hu : u.val ∈ S then _ else _) = (fg.2 u).val
      split_ifs with h
      · exact False.elim ((Finset.mem_compl.mp u.property) h)
      · rfl))

private lemma card_filter_partition {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun φ : U ↪ Fin n ↦
      (Finset.univ.filter fun u : U ↦ φ u ∈ prefixFinset k n) = S).card =
      k.descFactorial S.card * (n - k).descFactorial (Fintype.card U - S.card) := by
  have hcard1 : Fintype.card
      {φ : U ↪ Fin n // (Finset.univ.filter fun u : U ↦ φ u ∈ prefixFinset k n) = S} =
      (Finset.univ.filter fun φ : U ↪ Fin n ↦
        (Finset.univ.filter fun u : U ↦ φ u ∈ prefixFinset k n) = S).card :=
    Fintype.card_subtype _
  rw [← hcard1, Fintype.card_congr (embeddingSplitEquiv S (prefixFinset k n)),
    Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    card_prefixFinset hk, Finset.card_compl, Fintype.card_fin, card_prefixFinset hk,
    Finset.card_compl]

private lemma semiInducedCount_cliquePrefixGraph {U : Type*} [Fintype U] [DecidableEq U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {k n : ℕ} (hk : k ≤ n) :
    semiInducedCount H (cliquePrefixGraph k n) =
      ∑ S ∈ Finset.univ.filter (IsPrefixValidPartition H),
        k.descFactorial S.card * (n - k).descFactorial (Fintype.card U - S.card) := by
  rw [semiInducedCount_def]
  let f : (U ↪ Fin n) → Finset U := fun φ ↦ Finset.univ.filter fun u : U ↦ φ u ∈ prefixFinset k n
  let s : Finset (U ↪ Fin n) := Finset.univ.filter (IsSemiInducedCopy H (cliquePrefixGraph k n))
  let t : Finset (Finset U) := Finset.univ.filter (IsPrefixValidPartition H)
  have hmap : ∀ φ ∈ s, f φ ∈ t := fun φ hφ ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isSemiInducedCopy_cliquePrefixGraph_iff H k n φ).mp hφ⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) hmap]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS' : IsPrefixValidPartition H S := (Finset.mem_filter.mp hS).2
  have hfilt : s.filter (fun φ ↦ f φ = S) = Finset.univ.filter (fun φ ↦ f φ = S) := by
    ext φ
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨(isSemiInducedCopy_cliquePrefixGraph_iff H k n φ).mpr ?_, h⟩⟩
    change IsPrefixValidPartition H (f φ)
    rw [h]
    exact hS'
  rw [hfilt]
  exact card_filter_partition S hk

private lemma tendsto_descFactorial_div_pow (a : ℕ → ℕ) (q : ℝ)
    (ha : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop (𝓝 q)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((a n).descFactorial m : ℝ) / (n : ℝ) ^ m) atTop (𝓝 (q ^ m)) := by
  induction m with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ m ihm =>
    have hinv : Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_cast_atTop
    have hfactor := ha.sub hinv
    rw [sub_zero] at hfactor
    have hmul := ihm.mul hfactor
    rw [← pow_succ] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hdesc : ((a n).descFactorial (m + 1) : ℝ) =
        ((a n).descFactorial m : ℝ) * ((a n : ℝ) - (m : ℝ)) := by
      rcases lt_or_ge (a n) m with hlt | hge
      · rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hlt)]; simp
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hge, mul_comm]
    rw [hdesc, pow_succ]
    field_simp

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- For every red-blue graph `H` and every target edge density `β ∈ [0, 1]`, the limit set
`semiInducedLimitSet H β` is nonempty. -/
theorem semiInducedLimitSet_nonempty {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (semiInducedLimitSet H β).Nonempty := by
  classical
  set p : ℝ := Real.sqrt β
  have hp0 : 0 ≤ p := Real.sqrt_nonneg β
  have hp1 : p ≤ 1 := Real.sqrt_le_one.mpr hβ.2
  have hpsq : p ^ 2 = β := Real.sq_sqrt hβ.1
  let k : ℕ → ℕ := fun n ↦ Nat.floor (p * (n : ℝ))
  have hk_le : ∀ n : ℕ, k n ≤ n := fun n ↦
    Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg n)).trans_eq (one_mul _))
  have hk_tend : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_cast_atTop
    have hlow : Tendsto (fun n : ℕ ↦ p - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (p - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hfloor := Nat.lt_floor_add_one (p * (n : ℝ))
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hn0]
      exact Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))
  have hnk_tend : Tendsto (fun n : ℕ ↦ ((n - k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hk_tend).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub (hk_le n)]
    field_simp
  let G : (n : ℕ) → SimpleGraph (Fin n) := fun n ↦ cliquePrefixGraph (k n) n
  have hGβ : Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) := by
    have hcard : Tendsto (fun n ↦ Fintype.card (Fin n)) atTop atTop := by
      simp only [Fintype.card_fin]
      exact tendsto_id
    rw [tendsto_edgeDensityNormalized_iff_sum_degree G hcard]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_cast_atTop
    have hprod := hk_tend.mul (hk_tend.sub hinv)
    rw [sub_zero, ← sq, hpsq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Fintype.card_fin, sum_degree_cliquePrefixGraph (hk_le n)]
    field_simp
  let L : ℝ := ∑ S ∈ Finset.univ.filter (IsPrefixValidPartition H),
    p ^ S.card * (1 - p) ^ (Fintype.card U - S.card)
  have hGL : Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L) := by
    have hsum_tend := tendsto_finset_sum_real (Finset.univ.filter (IsPrefixValidPartition H))
      fun S _ ↦ (tendsto_descFactorial_div_pow k p hk_tend S.card).mul
        (tendsto_descFactorial_div_pow (fun n ↦ n - k n) (1 - p) hnk_tend
          (Fintype.card U - S.card))
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [semiInducedDensity_def, Fintype.card_fin, semiInducedCount_cliquePrefixGraph H (hk_le n),
      Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hpow : (n : ℝ) ^ (Fintype.card U) =
        (n : ℝ) ^ S.card * (n : ℝ) ^ (Fintype.card U - S.card) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ S)]
    rw [Nat.cast_mul, hpow, div_mul_div_comm]
  exact ⟨L, G, inferInstance, hGβ, hGL⟩

/-- Any limiting semi-induced density along a graph sequence with edge density tending to `β`
is at most `upperSemiInducibility H β`. -/
theorem le_upperSemiInducibility_of_tendsto {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    {β L : ℝ}
    (hβ : Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hL : Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)) :
    L ≤ upperSemiInducibility H β :=
  le_csSup (bddAbove_semiInducedLimitSet H β) ⟨G, inferInstance, hβ, hL⟩

/-- Variational upper bound on `upperSemiInducibility H β`: for `β ∈ [0, 1]`, if every sequence
with normalized edge density tending to `β` has limiting semi-induced density at most `c`, then
`upperSemiInducibility H β ≤ c`. -/
theorem upperSemiInducibility_le_of_forall {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {β c : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj],
      Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) →
      ∀ L : ℝ, Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L) → L ≤ c) :
    upperSemiInducibility H β ≤ c := by
  rw [upperSemiInducibility]
  refine csSup_le (semiInducedLimitSet_nonempty H hβ) ?_
  rintro L ⟨G, _, hGβ, hGL⟩
  exact hc G hGβ L hGL

/-- Any limiting semi-induced density along a graph sequence with edge density tending to `β`
is at least `lowerSemiInducibility H β`. -/
theorem lowerSemiInducibility_le_of_tendsto {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    {β L : ℝ}
    (hβ : Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hL : Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L)) :
    lowerSemiInducibility H β ≤ L :=
  csInf_le (bddBelow_semiInducedLimitSet H β) ⟨G, inferInstance, hβ, hL⟩

/-- Variational lower bound on `lowerSemiInducibility H β`: for `β ∈ [0, 1]`, if every sequence
with normalized edge density tending to `β` has limiting semi-induced density at least `c`, then
`c ≤ lowerSemiInducibility H β`. -/
theorem le_lowerSemiInducibility_of_forall {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj]
    {β c : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj],
      Tendsto (fun n ↦ edgeDensityNormalized (G n)) atTop (𝓝 β) →
      ∀ L : ℝ, Tendsto (fun n ↦ semiInducedDensity H (G n)) atTop (𝓝 L) → c ≤ L) :
    c ≤ lowerSemiInducibility H β := by
  rw [lowerSemiInducibility]
  refine le_csInf (semiInducedLimitSet_nonempty H hβ) ?_
  rintro L ⟨G, _, hGβ, hGL⟩
  exact hc G hGβ L hGL

/-- Lower semi-inducibility never exceeds upper semi-inducibility. -/
theorem lowerSemiInducibility_le_upperSemiInducibility {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj]
    [DecidableRel H.blue.Adj] (β : ℝ) :
    lowerSemiInducibility H β ≤ upperSemiInducibility H β := by
  rcases Set.eq_empty_or_nonempty (semiInducedLimitSet H β) with hempty | ⟨L, hL⟩
  · simp [lowerSemiInducibility, upperSemiInducibility, hempty]
  · exact (csInf_le (bddBelow_semiInducedLimitSet H β) hL).trans
      (le_csSup (bddAbove_semiInducedLimitSet H β) hL)

/-- Upper semi-inducibility is always nonnegative. -/
theorem upperSemiInducibility_nonneg {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    0 ≤ upperSemiInducibility H β := by
  rcases Set.eq_empty_or_nonempty (semiInducedLimitSet H β) with h | ⟨L, hL⟩
  · simp [upperSemiInducibility, h]
  · exact (mem_semiInducedLimitSet_bounds H hL).1.trans
      (le_csSup (bddAbove_semiInducedLimitSet H β) hL)

/-- Upper semi-inducibility is always at most `1`. -/
theorem upperSemiInducibility_le_one {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    upperSemiInducibility H β ≤ 1 := by
  rcases Set.eq_empty_or_nonempty (semiInducedLimitSet H β) with h | hne
  · simp [upperSemiInducibility, h]
  · exact csSup_le hne fun _ hL ↦ (mem_semiInducedLimitSet_bounds H hL).2

/-- Lower semi-inducibility is always nonnegative. -/
theorem lowerSemiInducibility_nonneg {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    0 ≤ lowerSemiInducibility H β := by
  rcases Set.eq_empty_or_nonempty (semiInducedLimitSet H β) with h | hne
  · simp [lowerSemiInducibility, h]
  · exact le_csInf hne fun _ hL ↦ (mem_semiInducedLimitSet_bounds H hL).1

/-- Lower semi-inducibility is always at most `1`. -/
theorem lowerSemiInducibility_le_one {U : Type*} [Fintype U]
    (H : RedBlueGraph U) [DecidableRel H.red.Adj] [DecidableRel H.blue.Adj] (β : ℝ) :
    lowerSemiInducibility H β ≤ 1 := by
  rcases Set.eq_empty_or_nonempty (semiInducedLimitSet H β) with h | ⟨L, hL⟩
  · simp [lowerSemiInducibility, h]
  · exact (csInf_le (bddBelow_semiInducedLimitSet H β) hL).trans
      (mem_semiInducedLimitSet_bounds H hL).2

/-! ### Red-blue stars and exact degree formula for `semiInducedStar21` -/

/-- Red-blue star `S_{a, b}` on `Unit ⊕ Fin a ⊕ Fin b`, having one center `Sum.inl ()`,
`a` red leaves `Sum.inr (Sum.inl i)`, and `b` blue leaves `Sum.inr (Sum.inr j)`. -/
def redBlueStar (a b : ℕ) : RedBlueGraph (Unit ⊕ Fin a ⊕ Fin b) where
  red :=
    { Adj := fun x y ↦
        (∃ i : Fin a, x = Sum.inl () ∧ y = Sum.inr (Sum.inl i)) ∨
          (∃ i : Fin a, y = Sum.inl () ∧ x = Sum.inr (Sum.inl i))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact absurd (h1.symm.trans h2) (by simp)
        · exact absurd (h1.symm.trans h2) (by simp)⟩ }
  blue :=
    { Adj := fun x y ↦
        (∃ j : Fin b, x = Sum.inl () ∧ y = Sum.inr (Sum.inr j)) ∨
          (∃ j : Fin b, y = Sum.inl () ∧ x = Sum.inr (Sum.inr j))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact absurd (h1.symm.trans h2) (by simp)
        · exact absurd (h1.symm.trans h2) (by simp)⟩ }
  disjoint := by
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h2
    rcases h1 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases h2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> simp_all

/-- Decidable red adjacency for `redBlueStar a b`. -/
instance instDecidableRelRedBlueStarRedAdj (a b : ℕ) :
    DecidableRel (redBlueStar a b).red.Adj := fun x y ↦
  decidable_of_iff
    ((∃ i : Fin a, x = Sum.inl () ∧ y = Sum.inr (Sum.inl i)) ∨
      (∃ i : Fin a, y = Sum.inl () ∧ x = Sum.inr (Sum.inl i))) Iff.rfl

/-- Decidable blue adjacency for `redBlueStar a b`. -/
instance instDecidableRelRedBlueStarBlueAdj (a b : ℕ) :
    DecidableRel (redBlueStar a b).blue.Adj := fun x y ↦
  decidable_of_iff
    ((∃ j : Fin b, x = Sum.inl () ∧ y = Sum.inr (Sum.inr j)) ∨
      (∃ j : Fin b, y = Sum.inl () ∧ x = Sum.inr (Sum.inr j))) Iff.rfl

/-- The `4`-vertex red-blue star `S_{2, 1}` with one center, two red leaves, and one blue leaf. -/
def semiInducedStar21 : RedBlueGraph (Unit ⊕ Fin 2 ⊕ Fin 1) := redBlueStar 2 1

/-- Defining equality `semiInducedStar21 = redBlueStar 2 1`. -/
theorem semiInducedStar21_def : semiInducedStar21 = redBlueStar 2 1 := rfl

/-- Decidable red adjacency for `semiInducedStar21`. -/
instance instDecidableRelSemiInducedStar21RedAdj :
    DecidableRel semiInducedStar21.red.Adj := instDecidableRelRedBlueStarRedAdj 2 1

/-- Decidable blue adjacency for `semiInducedStar21`. -/
instance instDecidableRelSemiInducedStar21BlueAdj :
    DecidableRel semiInducedStar21.blue.Adj := instDecidableRelRedBlueStarBlueAdj 2 1

private lemma star21_isSemiInducedCopy_iff {V : Type*} (G : SimpleGraph V)
    (φ : Unit ⊕ Fin 2 ⊕ Fin 1 ↪ V) :
    IsSemiInducedCopy semiInducedStar21 G φ ↔
      G.Adj (φ (Sum.inl ())) (φ (Sum.inr (Sum.inl 0))) ∧
      G.Adj (φ (Sum.inl ())) (φ (Sum.inr (Sum.inl 1))) ∧
      ¬ G.Adj (φ (Sum.inl ())) (φ (Sum.inr (Sum.inr 0))) := by
  simp only [isSemiInducedCopy_iff, semiInducedStar21_def, redBlueStar]
  refine ⟨fun ⟨hred, hblue⟩ ↦ ⟨hred (Or.inl ⟨0, rfl, rfl⟩), hred (Or.inl ⟨1, rfl, rfl⟩),
    hblue (Or.inl ⟨0, rfl, rfl⟩)⟩, fun ⟨h0, h1, hw⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · fin_cases i
      · exact h0
      · exact h1
    · fin_cases i
      · exact h0.symm
      · exact h1.symm
  · rintro x y (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · fin_cases j; exact hw
    · fin_cases j; exact fun hadj ↦ hw hadj.symm

private def star21TupleToEmb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : (v : V) × (u₀ : G.neighborFinset v) ×
      ↥((G.neighborFinset v).erase u₀.val) × ↥((insert v (G.neighborFinset v))ᶜ : Finset V)) :
    Unit ⊕ Fin 2 ⊕ Fin 1 ↪ V :=
  let ⟨v, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, ⟨w, hw⟩⟩ := t
  have hadj0 : G.Adj v u₀ := (G.mem_neighborFinset v u₀).mp hu₀
  have hne10 : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
  have hadj1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (Finset.mem_erase.mp hu₁).2
  have hw_not : w ≠ v ∧ ¬ G.Adj v w := by
    simpa only [Finset.mem_compl, Finset.mem_insert, not_or, G.mem_neighborFinset] using hw
  have hne_vu0 : v ≠ u₀ := G.ne_of_adj hadj0
  have hne_vu1 : v ≠ u₁ := G.ne_of_adj hadj1
  have hne_wu0 : w ≠ u₀ := fun h ↦ hw_not.2 (h ▸ hadj0)
  have hne_wu1 : w ≠ u₁ := fun h ↦ hw_not.2 (h ▸ hadj1)
  ⟨fun x ↦ match x with
    | Sum.inl () => v
    | Sum.inr (Sum.inl 0) => u₀
    | Sum.inr (Sum.inl 1) => u₁
    | Sum.inr (Sum.inr 0) => w,
   by
    intro x y hxy
    rcases x with ⟨⟩ | x | x <;> rcases y with ⟨⟩ | y | y
    · rfl
    · fin_cases y
      · exact absurd hxy hne_vu0
      · exact absurd hxy hne_vu1
    · fin_cases y; exact absurd hxy.symm hw_not.1
    · fin_cases x
      · exact absurd hxy.symm hne_vu0
      · exact absurd hxy.symm hne_vu1
    · fin_cases x <;> fin_cases y
      · rfl
      · exact absurd hxy hne10.symm
      · exact absurd hxy hne10
      · rfl
    · fin_cases x
      · fin_cases y; exact absurd hxy hne_wu0.symm
      · fin_cases y; exact absurd hxy hne_wu1.symm
    · fin_cases x; exact absurd hxy hw_not.1
    · fin_cases x
      fin_cases y
      · exact absurd hxy hne_wu0
      · exact absurd hxy hne_wu1
    · fin_cases x; fin_cases y; rfl⟩

/-- Exact vertex-degree formula for the injective semi-induced copy count of `semiInducedStar21`
in any finite simple graph `G`:
`semiInducedCount semiInducedStar21 G = ∑ v, deg(v) * (deg(v) - 1) * (|V| - 1 - deg(v))`. -/
theorem semiInducedCount_star21_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    semiInducedCount semiInducedStar21 G =
      ∑ v : V, G.degree v * (G.degree v - 1) * (Fintype.card V - 1 - G.degree v) := by
  classical
  rw [semiInducedCount_def]
  let T := (v : V) × (u₀ : G.neighborFinset v) ×
    ↥((G.neighborFinset v).erase u₀.val) × ↥((insert v (G.neighborFinset v))ᶜ : Finset V)
  have hcardT : Fintype.card T =
      ∑ v : V, G.degree v * (G.degree v - 1) * (Fintype.card V - 1 - G.degree v) := by
    simp only [T, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcompl : ((insert v (G.neighborFinset v))ᶜ).card = Fintype.card V - 1 - G.degree v := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]
      simp only [SimpleGraph.degree]; omega
    have herase : ∑ u₀ : G.neighborFinset v, ((G.neighborFinset v).erase u₀.val).card =
        G.degree v * (G.degree v - 1) := by
      rw [Finset.sum_congr rfl fun u₀ _ ↦ Finset.card_erase_of_mem u₀.property, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, SimpleGraph.degree, smul_eq_mul]
    simp only [hcompl, ← Finset.sum_mul, herase]
  rw [← hcardT, ← Finset.card_univ]
  let fwd : ∀ φ : Unit ⊕ Fin 2 ⊕ Fin 1 ↪ V,
      φ ∈ Finset.univ.filter (IsSemiInducedCopy semiInducedStar21 G) → T :=
    fun φ hφ ↦
      let hcopy := (star21_isSemiInducedCopy_iff G φ).mp (Finset.mem_filter.mp hφ).2
      let v := φ (Sum.inl ())
      let u₀ := φ (Sum.inr (Sum.inl 0))
      let u₁ := φ (Sum.inr (Sum.inl 1))
      let w := φ (Sum.inr (Sum.inr 0))
      ⟨v, ⟨u₀, (G.mem_neighborFinset v u₀).mpr hcopy.1⟩,
        ⟨u₁, Finset.mem_erase.mpr
          ⟨φ.injective.ne (by decide), (G.mem_neighborFinset v u₁).mpr hcopy.2.1⟩⟩,
        ⟨w, by
          rw [Finset.mem_compl, Finset.mem_insert, not_or, G.mem_neighborFinset]
          exact ⟨φ.injective.ne (by decide), hcopy.2.2⟩⟩⟩
  refine Finset.card_bij' fwd (fun t _ ↦ star21TupleToEmb G t) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨v, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, ⟨w, hw⟩⟩ _
    rw [Finset.mem_filter, star21_isSemiInducedCopy_iff]
    have hw_not : w ≠ v ∧ ¬ G.Adj v w := by
      simpa only [Finset.mem_compl, Finset.mem_insert, not_or, G.mem_neighborFinset] using hw
    exact ⟨Finset.mem_univ _, (G.mem_neighborFinset v u₀).mp hu₀,
      (G.mem_neighborFinset v u₁).mp (Finset.mem_erase.mp hu₁).2, hw_not.2⟩
  · intro φ _
    ext x
    rcases x with ⟨⟩ | x | x
    · rfl
    · fin_cases x <;> rfl
    · fin_cases x; rfl

/-- Integer-valued degree formula for `semiInducedCount semiInducedStar21 G`:
`(semiInducedCount semiInducedStar21 G : ℤ) = ∑ v, deg(v) * (deg(v) - 1) * (|V| - 1 - deg(v))`. -/
theorem semiInducedCount_star21_eq_sum_int {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (semiInducedCount semiInducedStar21 G : ℤ) =
      ∑ v : V, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) *
        ((Fintype.card V : ℤ) - 1 - (G.degree v : ℤ)) := by
  rw [semiInducedCount_star21_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  rcases Nat.eq_zero_or_pos (G.degree v) with hd0 | hdpos
  · simp [hd0]
  · have h1 : ((G.degree v - 1 : ℕ) : ℤ) = (G.degree v : ℤ) - 1 := by
      rw [Nat.cast_sub hdpos, Nat.cast_one]
    have h2 : ((Fintype.card V - 1 - G.degree v : ℕ) : ℤ) =
        (Fintype.card V : ℤ) - 1 - (G.degree v : ℤ) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2]

/-! ### Concrete sanity witnesses -/

/-- Every complete graph has `0` semi-induced copies of `semiInducedStar21`. -/
theorem semiInducedCount_star21_top {V : Type*} [Fintype V] [DecidableEq V] :
    semiInducedCount semiInducedStar21 (⊤ : SimpleGraph V) = 0 := by
  rw [semiInducedCount_star21_eq_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    have hnf : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hdeg]; simp

/-- Every empty graph has `0` semi-induced copies of `semiInducedStar21`. -/
theorem semiInducedCount_star21_bot {V : Type*} [Fintype V] :
    semiInducedCount semiInducedStar21 (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [semiInducedCount_star21_eq_sum]
  exact Finset.sum_eq_zero fun v _ ↦ by simp

/-- Witness on `Fin 4`: `⊤` has `0` semi-induced copies of `semiInducedStar21`. -/
theorem semiInducedCount_star21_top_fin_four :
    semiInducedCount semiInducedStar21 (⊤ : SimpleGraph (Fin 4)) = 0 :=
  semiInducedCount_star21_top

/-- Witness on `Fin 4`: the empty graph `⊥` has `0` semi-induced copies of
`semiInducedStar21`. -/
theorem semiInducedCount_star21_bot_fin_four :
    semiInducedCount semiInducedStar21 (⊥ : SimpleGraph (Fin 4)) = 0 :=
  semiInducedCount_star21_bot

/-- Positive witness on `Fin 4`: the `4`-vertex path `pathGraph 4` has `4` injective
semi-induced copies of `semiInducedStar21`. -/
theorem semiInducedCount_star21_pathGraph_four :
    semiInducedCount semiInducedStar21 (pathGraph 4) = 4 := by
  rw [semiInducedCount_star21_eq_sum]; decide

end SimpleGraph

end
