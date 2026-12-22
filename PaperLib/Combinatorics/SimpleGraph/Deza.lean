module

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.Deza
public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Divisible Design Graphs, Neighborhood Designs, and Deza Graphs

This module formalizes divisible and symmetric divisible designs on finite incidence configurations
`(P, B)` with `[Membership P B]`, neighborhood designs and loopless polarities of simple graphs,
configuration/polarity bridges onto `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` and
`PaperLib.SimpleGraph.IsProperDDG`, common-neighbor multiplicity formulas for Deza graphs
(`PaperLib.SimpleGraph.IsDezaGraph` factored onto `PaperLib.SimpleGraph.IsDezaGraphWith`), bridges
from strongly regular and divisible design graphs, and concrete nontrivial separation witnesses.

## Main definitions

- `PaperLib.Configuration.IsDivisibleDesignWith`, `PaperLib.Configuration.IsDivisibleDesign`,
  `PaperLib.Configuration.IsSymmetricDivisibleDesign`: divisible and symmetric divisible designs
  on finite incidence configurations.
- `PaperLib.Configuration.graphOfPolarity`,
  `PaperLib.Configuration.neighborhoodBlockIsoOfPolarity`: the simple graph induced by a loopless
  polarity and the canonical isomorphism from its neighborhood design.
- `PaperLib.SimpleGraph.NeighborhoodBlock`, `PaperLib.SimpleGraph.NeighborhoodBlock.equiv`,
  `PaperLib.SimpleGraph.neighborhoodPolarity`: the neighborhood design `(V, NeighborhoodBlock G)`
  of a simple graph and its canonical loopless polarity.
- `PaperLib.SimpleGraph.IsDDGWith`, `PaperLib.SimpleGraph.IsDDG`,
  `PaperLib.SimpleGraph.IsProperDDGWith`, `PaperLib.SimpleGraph.IsImproperDDGWith`: divisible
  design graph predicates (with `IsProperDDGWith` factored onto
  `PaperLib.SimpleGraph.IsProperDDG`).
- `PaperLib.SimpleGraph.IsDezaGraph`, `PaperLib.SimpleGraph.commonNeighborMultiplicity`:
  classical Deza graphs (factored onto `PaperLib.SimpleGraph.IsDezaGraphWith` with strict
  parameter ordering `a < b ≤ k < v`) and common-neighbor multiplicities.
- `PaperLib.SimpleGraph.cycleFourPart`, `PaperLib.SimpleGraph.hypercubeThreeParity`,
  `PaperLib.SimpleGraph.hypercubeThreeAntipodal`: explicit partitions for concrete witnesses.

## Main results

- **Divisible designs and polarities (`PaperLib.Configuration`)**:
  `IsDivisibleDesignWith.card_points_eq_mul`, `Iso.isDivisibleDesign_iff`,
  `Iso.isSymmetricDivisibleDesign_iff`, `IsDivisibleDesign.isSymmetricDivisibleDesign_of_iso_dual`,
  `IsDivisibleDesignWith.isDivisibleDesignGraphWith_graphOfPolarity`,
  `IsDivisibleDesignWith.isProperDDG_graphOfPolarity`,
  `IsDivisibleDesignWith.isDDGWith_graphOfPolarity`, `IsDivisibleDesign.isDDG_graphOfPolarity`.
- **Neighborhood designs and DDGs (`PaperLib.SimpleGraph`)**:
  `isPolarity_neighborhoodPolarity`, `not_isAbsolutePoint_neighborhoodPolarity`,
  `isDivisibleDesignGraphWith_iff_isDivisibleDesignWith_neighborhoodBlock`,
  `IsDivisibleDesignGraphWith.isDivisibleDesignWith_neighborhoodBlock`,
  `IsDivisibleDesignGraphWith.isSymmetricDivisibleDesign_neighborhoodBlock`,
  `IsProperDDG.isSymmetricDivisibleDesign_neighborhoodBlock`,
  `IsDivisibleDesignGraphWith.isGroupDivisibleDesign_adjMatrix`,
  `isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock`,
  `IsDDGWith.isSymmetricDivisibleDesign_neighborhoodBlock`,
  `IsDDGWith.isGroupDivisibleDesign_adjMatrix`, `IsDDGWith.card_eq_mul`, `IsDDGWith.param_eq`,
  `isDivisibleDesignGraphWith_iff_isDDGWith`, `isProperDDG_iff_isProperDDGWith`.
- **Classical Deza graphs and bridges (`PaperLib.SimpleGraph`)**:
  `isDezaGraph_iff_isDezaGraphWith`, `IsDezaGraph.commonNeighborMultiplicity_hi_eq`,
  `IsDezaGraph.commonNeighborMultiplicity_lo_eq`, `IsDezaGraph.ncard_commonNeighbors_eq_b_of_lt`,
  `IsDezaGraph.ncard_commonNeighbors_eq_b_of_eq`, `IsSRGWith.isDezaGraphWith`,
  `IsSRGWith.isDezaGraph`, `IsSRGWith.isDezaGraph_of_one_le`,
  `IsDivisibleDesignGraphWith.isDezaGraph`, `IsProperDDG.isDezaGraph`,
  `IsDDGWith.isDezaGraph`, `IsProperDDGWith.isDezaGraph`, and concrete witnesses on `cycleGraph 4`,
  `hypercubeGraph 3`, `(hypercubeGraph 3)ᶜ`, `⊤ : SimpleGraph (Fin 3)`, and `pathGraph 3`.

## References

- M. Erickson, S. Fernando, W. H. Haemers, D. Hardy, and J. Hemmeter,
  *Deza graphs: A generalization of strongly regular graphs*,
  J. Combin. Des. 7 (1999), no. 6, 395–405,
  DOI `10.1002/(sici)1520-6610(1999)7:6<395::aid-jcd1>3.0.co;2-u`.
- W. H. Haemers, H. Kharaghani, and M. A. Meulenberg,
  *Divisible design graphs*,
  J. Combin. Theory Ser. A 118 (2011), no. 3, 978–992,
  DOI `10.1016/j.jcta.2010.10.003`.
- A. E. Brouwer and W. H. Haemers,
  *Spectra of Graphs*,
  Universitext, Springer, 2012,
  DOI `10.1007/978-1-4614-1939-6`, ISBN `978-1-4614-1938-9`.
* Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob, *q-Analogs of divisible design
  graphs and Deza graphs*, arXiv:2405.13230 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### Section 1: Divisible Designs and Polarity-Induced Graphs -/

namespace PaperLib.Configuration

open _root_.Configuration

section DivisibleDesignDefs

/-- A finite incidence structure `(P, B, ∈)` is a *divisible design* with parameters
`(v, k, lam₁, lam₂, m, n)` with respect to `g : P → ι` if `|P| = v`, `|ι| = m`, every fiber of `g`
has cardinality `n`, `(P, B)` is `k`-line-regular, distinct points in the same fiber share `lam₁`
common blocks, and points in distinct fibers share `lam₂` common blocks. -/
structure IsDivisibleDesignWith (P B : Type*) [Membership P B] [Fintype P] [Fintype B]
    {ι : Type*} [Fintype ι] (g : P → ι) (v k lam₁ lam₂ m n : ℕ) : Prop where
  /-- The point set has cardinality `v`. -/
  card_points : Fintype.card P = v
  /-- The group index set has cardinality `m`. -/
  card_groups : Fintype.card ι = m
  /-- Every group fiber `g⁻¹(i)` has cardinality `n`. -/
  card_fiber : ∀ i : ι, Nat.card {x : P // g x = i} = n
  /-- Every block contains `k` points. -/
  lineRegular : IsLineRegular P B k
  /-- Distinct points in the same group share `lam₁` common blocks. -/
  same_group : ∀ ⦃x y : P⦄, x ≠ y → g x = g y → pairLineCount B x y = lam₁
  /-- Points in distinct groups share `lam₂` common blocks. -/
  diff_group : ∀ ⦃x y : P⦄, g x ≠ g y → pairLineCount B x y = lam₂

/-- `(P, B, ∈)` is a *divisible design* with parameters `(v, k, lam₁, lam₂, m, n)` if some map
`g : P → Fin m` witnesses `PaperLib.Configuration.IsDivisibleDesignWith`. -/
@[expose] def IsDivisibleDesign (P B : Type*) [Membership P B] [Fintype P] [Fintype B]
    (v k lam₁ lam₂ m n : ℕ) : Prop :=
  ∃ g : P → Fin m, IsDivisibleDesignWith P B g v k lam₁ lam₂ m n

/-- Definitional unfolding of `PaperLib.Configuration.IsDivisibleDesign`. -/
lemma isDivisibleDesign_def (P B : Type*) [Membership P B] [Fintype P] [Fintype B]
    (v k lam₁ lam₂ m n : ℕ) :
    IsDivisibleDesign P B v k lam₁ lam₂ m n =
      ∃ g : P → Fin m, IsDivisibleDesignWith P B g v k lam₁ lam₂ m n := rfl

/-- A divisible design `(P, B, ∈)` is *symmetric* with parameters `(v, k, lam₁, lam₂, m, n)` if
both `(P, B)` and `(Dual B, Dual P)` are divisible designs with those parameters. -/
@[expose] def IsSymmetricDivisibleDesign (P B : Type*) [Membership P B] [Fintype P] [Fintype B]
    (v k lam₁ lam₂ m n : ℕ) : Prop :=
  IsDivisibleDesign P B v k lam₁ lam₂ m n ∧ IsDivisibleDesign (Dual B) (Dual P) v k lam₁ lam₂ m n

/-- Definitional unfolding of `PaperLib.Configuration.IsSymmetricDivisibleDesign`. -/
lemma isSymmetricDivisibleDesign_def (P B : Type*) [Membership P B] [Fintype P] [Fintype B]
    (v k lam₁ lam₂ m n : ℕ) :
    IsSymmetricDivisibleDesign P B v k lam₁ lam₂ m n =
      (IsDivisibleDesign P B v k lam₁ lam₂ m n ∧
        IsDivisibleDesign (Dual B) (Dual P) v k lam₁ lam₂ m n) := rfl

end DivisibleDesignDefs

section DivisibleDesignAPI

variable {P B : Type*} [Membership P B] [Fintype P] [Fintype B]
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {g : P → ι} {v k lam₁ lam₂ m n : ℕ}

@[grind =] lemma isDivisibleDesignWith_iff :
    IsDivisibleDesignWith P B g v k lam₁ lam₂ m n ↔
      Fintype.card P = v ∧ Fintype.card ι = m ∧ (∀ i : ι, Nat.card {x : P // g x = i} = n) ∧
        IsLineRegular P B k ∧
        (∀ ⦃x y : P⦄, x ≠ y → g x = g y → pairLineCount B x y = lam₁) ∧
        (∀ ⦃x y : P⦄, g x ≠ g y → pairLineCount B x y = lam₂) :=
  ⟨fun h ↦ ⟨h.card_points, h.card_groups, h.card_fiber, h.lineRegular, h.same_group, h.diff_group⟩,
    fun ⟨hp, hm, hf, hr, hs, hd⟩ ↦ ⟨hp, hm, hf, hr, hs, hd⟩⟩

@[grind =] lemma isDivisibleDesign_iff :
    IsDivisibleDesign P B v k lam₁ lam₂ m n ↔
      ∃ g : P → Fin m, IsDivisibleDesignWith P B g v k lam₁ lam₂ m n := Iff.rfl
@[simp, grind =] lemma isSymmetricDivisibleDesign_iff :
    IsSymmetricDivisibleDesign P B v k lam₁ lam₂ m n ↔
      IsDivisibleDesign P B v k lam₁ lam₂ m n ∧
        IsDivisibleDesign (Dual B) (Dual P) v k lam₁ lam₂ m n := Iff.rfl
lemma IsDivisibleDesignWith.card_fiber_eq_fintypeCard [DecidableEq ι]
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) (i : ι) :
    Fintype.card {x : P // g x = i} = n := by
  rw [← Nat.card_eq_fintype_card]; exact h.card_fiber i
lemma IsDivisibleDesignWith.card_filter_fiber [DecidableEq ι]
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) (i : ι) :
    (Finset.univ.filter fun x : P ↦ g x = i).card = n := by
  rw [← Fintype.card_subtype]; exact h.card_fiber_eq_fintypeCard i
lemma IsDivisibleDesignWith.pairLineCount_eq_ite [DecidableEq ι]
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) {x y : P} (hne : x ≠ y) :
    pairLineCount B x y = if g x = g y then lam₁ else lam₂ := by
  by_cases hg : g x = g y
  · simp [hg, h.same_group hne hg]
  · simp [hg, h.diff_group hg]
/-- Partitioning `P` into `m` fibers of size `n` yields `v = m * n`. -/
theorem IsDivisibleDesignWith.card_points_eq_mul
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) : v = m * n := by
  classical
  rw [← h.card_points, ← h.card_groups]
  exact Matrix.card_eq_mul_of_card_fiber h.card_filter_fiber
lemma IsDivisibleDesignWith.reindex (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n)
    (e : ι ≃ ι') : IsDivisibleDesignWith P B (e ∘ g) v k lam₁ lam₂ m n where
  card_points := h.card_points
  card_groups := (Fintype.card_congr e.symm).trans h.card_groups
  card_fiber i' :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ e.eq_symm_apply.symm)).trans
      (h.card_fiber (e.symm i'))
  lineRegular := h.lineRegular
  same_group _ _ hne hg := h.same_group hne (e.injective hg)
  diff_group _ _ hg := h.diff_group fun hxy ↦ hg (congrArg e hxy)
lemma IsDivisibleDesignWith.isDivisibleDesign (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) :
    IsDivisibleDesign P B v k lam₁ lam₂ m n :=
  ⟨Fintype.equivFinOfCardEq h.card_groups ∘ g, h.reindex (Fintype.equivFinOfCardEq h.card_groups)⟩
lemma IsSymmetricDivisibleDesign.isDivisibleDesign
    (h : IsSymmetricDivisibleDesign P B v k lam₁ lam₂ m n) :
    IsDivisibleDesign P B v k lam₁ lam₂ m n := h.1
lemma IsSymmetricDivisibleDesign.dual_isDivisibleDesign
    (h : IsSymmetricDivisibleDesign P B v k lam₁ lam₂ m n) :
    IsDivisibleDesign (Dual B) (Dual P) v k lam₁ lam₂ m n := h.2
end DivisibleDesignAPI

section IsoDivisibleDesign

variable {P₁ B₁ P₂ B₂ : Type*} [Membership P₁ B₁] [Membership P₂ B₂]
variable [Fintype P₁] [Fintype B₁] [Fintype P₂] [Fintype B₂]
variable {ι : Type*} [Fintype ι] {v k lam₁ lam₂ m n : ℕ}

lemma Iso.isDivisibleDesignWith_comp (e : Iso P₁ B₁ P₂ B₂) {g : P₂ → ι}
    (h : IsDivisibleDesignWith P₂ B₂ g v k lam₁ lam₂ m n) :
    IsDivisibleDesignWith P₁ B₁ (g ∘ e.pointEquiv) v k lam₁ lam₂ m n where
  card_points := (Fintype.card_congr e.pointEquiv).trans h.card_points
  card_groups := h.card_groups
  card_fiber i := (Nat.card_congr
    ⟨fun x ↦ ⟨e.pointEquiv x.val, x.property⟩, fun y ↦ ⟨e.pointEquiv.symm y.val, by simp
        [y.property]⟩,
      fun x ↦ Subtype.ext (e.pointEquiv.symm_apply_apply x.val),
      fun y ↦ Subtype.ext (e.pointEquiv.apply_symm_apply y.val)⟩).trans (h.card_fiber i)
  lineRegular := e.isLineRegular_iff.mpr h.lineRegular
  same_group _ _ hne hg := by
    rw [← e.pairLineCount_eq]; exact h.same_group (e.pointEquiv.injective.ne hne) hg
  diff_group _ _ hg := by rw [← e.pairLineCount_eq]; exact h.diff_group hg
lemma Iso.isDivisibleDesignWith (e : Iso P₁ B₁ P₂ B₂) {g : P₁ → ι}
    (h : IsDivisibleDesignWith P₁ B₁ g v k lam₁ lam₂ m n) :
    IsDivisibleDesignWith P₂ B₂ (g ∘ e.pointEquiv.symm) v k lam₁ lam₂ m n :=
  Iso.isDivisibleDesignWith_comp e.symm h
lemma Iso.isDivisibleDesignWith_comp_iff (e : Iso P₁ B₁ P₂ B₂) (g : P₂ → ι) :
    IsDivisibleDesignWith P₂ B₂ g v k lam₁ lam₂ m n ↔
      IsDivisibleDesignWith P₁ B₁ (g ∘ e.pointEquiv) v k lam₁ lam₂ m n :=
  ⟨Iso.isDivisibleDesignWith_comp e, fun h ↦ by
    have h' := Iso.isDivisibleDesignWith e h
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h'⟩
lemma Iso.isDivisibleDesign_iff (e : Iso P₁ B₁ P₂ B₂) :
    IsDivisibleDesign P₁ B₁ v k lam₁ lam₂ m n ↔ IsDivisibleDesign P₂ B₂ v k lam₁ lam₂ m n :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g ∘ e.pointEquiv.symm, Iso.isDivisibleDesignWith e hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g ∘ e.pointEquiv, Iso.isDivisibleDesignWith_comp e hg⟩⟩
lemma Iso.isSymmetricDivisibleDesign_iff (e : Iso P₁ B₁ P₂ B₂) :
    IsSymmetricDivisibleDesign P₁ B₁ v k lam₁ lam₂ m n ↔
      IsSymmetricDivisibleDesign P₂ B₂ v k lam₁ lam₂ m n :=
  and_congr (Iso.isDivisibleDesign_iff e) (Iso.isDivisibleDesign_iff e.dual)
/-- A divisible design admitting a correlation onto its dual is a symmetric divisible design. -/
theorem IsDivisibleDesign.isSymmetricDivisibleDesign_of_iso_dual
    (h : IsDivisibleDesign P₁ B₁ v k lam₁ lam₂ m n) (π : Iso P₁ B₁ (Dual B₁) (Dual P₁)) :
    IsSymmetricDivisibleDesign P₁ B₁ v k lam₁ lam₂ m n := ⟨h, (Iso.isDivisibleDesign_iff π).mp h⟩
lemma Dual.isSymmetricDivisibleDesign_iff :
    IsSymmetricDivisibleDesign (Dual B₁) (Dual P₁) v k lam₁ lam₂ m n ↔
      IsSymmetricDivisibleDesign P₁ B₁ v k lam₁ lam₂ m n :=
  let e : Iso P₁ B₁ (Dual (Dual P₁)) (Dual (Dual B₁)) :=
    ⟨Dual.toDual.trans Dual.toDual, Dual.toDual.trans Dual.toDual, by
      intro p b; simp only [Equiv.trans_apply, Dual.mem_toDual]⟩
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(Iso.isDivisibleDesign_iff e).mpr h₂, h₁⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₂, (Iso.isDivisibleDesign_iff e).mp h₁⟩⟩
end IsoDivisibleDesign

section GraphOfPolarity

variable {P B : Type*} [Membership P B]

/-- The simple graph $\Gamma_\pi$ on `P` induced by a polarity `π` with no absolute points, with
`x` adjacent to `y` iff `x ∈ Dual.ofDual (π.pointEquiv y)`. -/
@[expose] def graphOfPolarity (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) : _root_.SimpleGraph P where
  Adj x y := x ∈ Dual.ofDual (π.pointEquiv y)
  symm := ⟨fun _ _ h ↦ hπ.mem_pointEquiv_comm.mp h⟩
  loopless := ⟨fun x h ↦ hno x h⟩

/-- Definitional unfolding of `PaperLib.Configuration.graphOfPolarity`. -/
lemma graphOfPolarity_def (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    graphOfPolarity π hπ hno =
      { Adj := fun x y ↦ x ∈ Dual.ofDual (π.pointEquiv y)
        symm := ⟨fun _ _ h ↦ hπ.mem_pointEquiv_comm.mp h⟩
        loopless := ⟨fun x h ↦ hno x h⟩ } := rfl

@[simp, grind =] lemma graphOfPolarity_adj (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) {x y : P} :
    (graphOfPolarity π hπ hno).Adj x y ↔ x ∈ Dual.ofDual (π.pointEquiv y) := Iff.rfl

end GraphOfPolarity

end PaperLib.Configuration

/-! ### Section 2: Neighborhood Designs and Divisible Design Graphs -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section NeighborhoodDesign

/-- Block carrier $\mathcal{N}(G)$ of the neighborhood design of `G`, with one block
`NeighborhoodBlock.mk y` per vertex `y : V` (preserving repeated blocks). -/
@[ext]
structure NeighborhoodBlock {V : Type*} (G : SimpleGraph V) where
  /-- Vertex whose open neighborhood defines this block. -/
  val : V

namespace NeighborhoodBlock

variable {V : Type*} {G : SimpleGraph V}

/-- Canonical bijection between `NeighborhoodBlock G` and `V`. -/
@[expose] def equiv (G : SimpleGraph V) : NeighborhoodBlock G ≃ V :=
  ⟨NeighborhoodBlock.val, NeighborhoodBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.NeighborhoodBlock.equiv`. -/
lemma equiv_def (G : SimpleGraph V) :
    equiv G = ⟨NeighborhoodBlock.val, NeighborhoodBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma equiv_apply (b : NeighborhoodBlock G) : equiv G b = b.val := rfl
@[simp, grind =] lemma equiv_symm_apply (y : V) : (equiv G).symm y = ⟨y⟩ := rfl

/-- `Fintype` structure on `PaperLib.SimpleGraph.NeighborhoodBlock G`. -/
instance instFintype [Fintype V] : Fintype (NeighborhoodBlock G) :=
  Fintype.ofEquiv V (equiv G).symm
/-- `DecidableEq` structure on `PaperLib.SimpleGraph.NeighborhoodBlock G`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (NeighborhoodBlock G) :=
  (equiv G).decidableEq
/-- Incidence relation of the neighborhood design: `x ∈ b` iff `G.Adj x b.val`. -/
instance instMembership : Membership V (NeighborhoodBlock G) :=
  ⟨fun b x ↦ G.Adj x b.val⟩
@[simp, grind =] lemma mem_iff {x : V} {b : NeighborhoodBlock G} : x ∈ b ↔ G.Adj x b.val := Iff.rfl
lemma mem_mk {x y : V} : x ∈ (mk y : NeighborhoodBlock G) ↔ G.Adj x y := Iff.rfl
/-- Decidable incidence on `PaperLib.SimpleGraph.NeighborhoodBlock G`. -/
instance instDecidableMem [DecidableRel G.Adj] (x : V) (b : NeighborhoodBlock G) :
    Decidable (x ∈ b) := inferInstanceAs (Decidable (G.Adj x b.val))

@[simp, grind =] lemma fintypeCard_eq [Fintype V] :
    Fintype.card (NeighborhoodBlock G) = Fintype.card V := Fintype.card_congr (equiv G)
@[simp, grind =] lemma pointCount_eq (b : NeighborhoodBlock G) :
    _root_.Configuration.pointCount V b = (G.neighborSet b.val).ncard := by
  rw [_root_.Configuration.pointCount, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.val, (G.adj_comm _ _).mp x.property⟩,
    fun x ↦ ⟨x.val, (G.adj_comm _ _).mp x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma lineCount_eq (x : V) :
    _root_.Configuration.lineCount (NeighborhoodBlock G) x = (G.neighborSet x).ncard := by
  rw [_root_.Configuration.lineCount, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun b ↦ ⟨b.val.val, b.property⟩, fun y ↦ ⟨⟨y.val⟩, y.property⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma pairLineCount_eq (x y : V) :
    _root_.Configuration.pairLineCount (NeighborhoodBlock G) x y =
      (G.commonNeighbors x y).ncard := by
  rw [_root_.Configuration.pairLineCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    ⟨fun b ↦ ⟨b.val.val, ⟨b.property.1, b.property.2⟩⟩, fun z ↦ ⟨⟨z.val⟩, ⟨z.property.1,
        z.property.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Reindexing the columns of the incidence matrix of `(V, NeighborhoodBlock G)` by `V` yields
`G.adjMatrix R`. -/
lemma incidenceMatrix_submatrix_eq_adjMatrix (R : Type*) [Zero R] [One R] [DecidableRel G.Adj] :
    (_root_.Configuration.incidenceMatrix R V (NeighborhoodBlock G)).submatrix id (equiv G).symm =
      G.adjMatrix R := by
  ext x y; by_cases h : G.Adj x y <;> simp [adjMatrix_apply, h]

end NeighborhoodBlock

/-- Canonical polarity of `(V, NeighborhoodBlock G)` sending `x` to `NeighborhoodBlock.mk x` and
`b` to `b.val`. -/
@[expose] def neighborhoodPolarity {V : Type*} (G : SimpleGraph V) :
    @_root_.Configuration.Iso V (NeighborhoodBlock G)
      (_root_.Configuration.Dual (NeighborhoodBlock G)) (_root_.Configuration.Dual V)
      NeighborhoodBlock.instMembership
      (_root_.Configuration.instMembershipDual V (NeighborhoodBlock G)) :=
  @_root_.Configuration.Iso.mk V (NeighborhoodBlock G)
    (_root_.Configuration.Dual (NeighborhoodBlock G)) (_root_.Configuration.Dual V)
    NeighborhoodBlock.instMembership
    (_root_.Configuration.instMembershipDual V (NeighborhoodBlock G))
    ((NeighborhoodBlock.equiv G).symm.trans _root_.Configuration.Dual.toDual)
    ((NeighborhoodBlock.equiv G).trans _root_.Configuration.Dual.toDual)
    (fun {x b} ↦ (G.adj_comm x b.val).symm)
/-- Definitional unfolding of `PaperLib.SimpleGraph.neighborhoodPolarity`. -/
lemma neighborhoodPolarity_def {V : Type*} (G : SimpleGraph V) :
    neighborhoodPolarity G =
      @_root_.Configuration.Iso.mk V (NeighborhoodBlock G)
        (_root_.Configuration.Dual (NeighborhoodBlock G)) (_root_.Configuration.Dual V)
        NeighborhoodBlock.instMembership
        (_root_.Configuration.instMembershipDual V (NeighborhoodBlock G))
        ((NeighborhoodBlock.equiv G).symm.trans _root_.Configuration.Dual.toDual)
        ((NeighborhoodBlock.equiv G).trans _root_.Configuration.Dual.toDual)
        (fun {x b} ↦ (G.adj_comm x b.val).symm) := rfl
@[simp, grind =] lemma neighborhoodPolarity_pointEquiv {V : Type*} (G : SimpleGraph V) (x : V) :
    (@_root_.Configuration.Iso.pointEquiv _ _ _ _ NeighborhoodBlock.instMembership
      (_root_.Configuration.instMembershipDual V (NeighborhoodBlock G))
      (neighborhoodPolarity G)) x = _root_.Configuration.Dual.toDual ⟨x⟩ := rfl
@[simp, grind =] lemma neighborhoodPolarity_lineEquiv {V : Type*} (G : SimpleGraph V)
    (b : NeighborhoodBlock G) :
    (@_root_.Configuration.Iso.lineEquiv _ _ _ _ NeighborhoodBlock.instMembership
      (_root_.Configuration.instMembershipDual V (NeighborhoodBlock G))
      (neighborhoodPolarity G)) b = _root_.Configuration.Dual.toDual b.val := rfl
/-- `PaperLib.SimpleGraph.neighborhoodPolarity G` is a polarity of `(V, NeighborhoodBlock G)`. -/
theorem isPolarity_neighborhoodPolarity {V : Type*} (G : SimpleGraph V) :
    _root_.Configuration.IsPolarity (neighborhoodPolarity G) := fun _ ↦ rfl
/-- `PaperLib.SimpleGraph.neighborhoodPolarity G` has no absolute points. -/
theorem not_isAbsolutePoint_neighborhoodPolarity {V : Type*} (G : SimpleGraph V) (x : V) :
    ¬ _root_.Configuration.IsAbsolutePoint (neighborhoodPolarity G) x := G.loopless.irrefl x

end NeighborhoodDesign

end PaperLib.SimpleGraph

namespace PaperLib.Configuration

open _root_.Configuration

section PolarityNeighborhoodIso

variable {P B : Type*} [Membership P B]

/-- Explicit incidence isomorphism `(id_P, π.pointEquiv)` from the neighborhood design of
`PaperLib.Configuration.graphOfPolarity π hπ hno` onto `(P, B)`. -/
@[expose] def neighborhoodBlockIsoOfPolarity (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    Iso P (PaperLib.SimpleGraph.NeighborhoodBlock (graphOfPolarity π hπ hno)) P B where
  pointEquiv := Equiv.refl P
  lineEquiv :=
    (PaperLib.SimpleGraph.NeighborhoodBlock.equiv _).trans (π.pointEquiv.trans Dual.ofDual)
  mem_iff' := Iff.rfl

/-- Definitional unfolding of `PaperLib.Configuration.neighborhoodBlockIsoOfPolarity`. -/
lemma neighborhoodBlockIsoOfPolarity_def (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    neighborhoodBlockIsoOfPolarity π hπ hno =
      ⟨Equiv.refl P,
        (PaperLib.SimpleGraph.NeighborhoodBlock.equiv _).trans (π.pointEquiv.trans Dual.ofDual),
        Iff.rfl⟩ := rfl
@[simp, grind =] lemma neighborhoodBlockIsoOfPolarity_pointEquiv (π : Iso P B (Dual B) (Dual P))
    (hπ : IsPolarity π) (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    (neighborhoodBlockIsoOfPolarity π hπ hno).pointEquiv = Equiv.refl P := rfl
@[simp, grind =] lemma neighborhoodBlockIsoOfPolarity_lineEquiv (π : Iso P B (Dual B) (Dual P))
    (hπ : IsPolarity π) (hno : ∀ p : P, ¬ IsAbsolutePoint π p)
    (b : PaperLib.SimpleGraph.NeighborhoodBlock (graphOfPolarity π hπ hno)) :
    (neighborhoodBlockIsoOfPolarity π hπ hno).lineEquiv b = Dual.ofDual (π.pointEquiv b.val) := rfl

end PolarityNeighborhoodIso

end PaperLib.Configuration

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CommonNeighborDoubleCounting

private lemma ncard_neighborSet_eq_degree {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (x : V) : (G.neighborSet x).ncard = G.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree]
private lemma card_commonNeighbors_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    Fintype.card (G.commonNeighbors x y) = (G.commonNeighbors x y).ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
private lemma ncard_commonNeighbors_self {V : Type*} (G : SimpleGraph V) (u : V) :
    (G.commonNeighbors u u).ncard = (G.neighborSet u).ncard := by simp [commonNeighbors]
private lemma ncard_commonNeighbors_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (x y : V₁) :
    (G₂.commonNeighbors (e x) (e y)).ncard = (G₁.commonNeighbors x y).ncard := by
  have h : G₂.commonNeighbors (e x) (e y) = e '' G₁.commonNeighbors x y := by
    ext z; exact ⟨fun ⟨hx, hy⟩ ↦ ⟨e.symm z, ⟨by simpa using e.symm.map_rel_iff.mpr hx,
      by simpa using e.symm.map_rel_iff.mpr hy⟩, e.apply_symm_apply z⟩,
      fun ⟨w, ⟨hx, hy⟩, hw⟩ ↦ hw ▸ ⟨e.map_rel_iff.mpr hx, e.map_rel_iff.mpr hy⟩⟩
  rw [h, Set.ncard_image_of_injective _ e.injective]
private lemma sum_ncard_commonNeighbors_eq_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hreg : ∀ x : V, (G.neighborSet x).ncard = k) (u : V) :
    ∑ x : V, (G.commonNeighbors u x).ncard = k ^ 2 := by
  classical
  simp_rw [← card_commonNeighbors_eq_ncard]
  exact PaperLib.SimpleGraph.IsRegularOfDegree.sum_card_commonNeighbors
    (fun x ↦ by rw [← ncard_neighborSet_eq_degree, hreg x]) u
private lemma sum_erase_ncard_commonNeighbors_eq_mul_pred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hreg : ∀ x : V, (G.neighborSet x).ncard = k) (u : V) :
    ∑ x ∈ Finset.univ.erase u, (G.commonNeighbors u x).ncard = k * (k - 1) := by
  have htot := sum_ncard_commonNeighbors_eq_sq G hreg u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ncard_commonNeighbors_self, hreg u] at htot
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using htot
  · have : k + k * (k - 1) = k ^ 2 := by zify [hk]; ring
    omega

end CommonNeighborDoubleCounting

section DivisibleDesignGraphDefs

/-- A finite simple graph `G` on `V` is a *divisible design graph* with parameters
`(v, k, lam₁, lam₂, m, n)` with respect to `g : V → ι` if `|V| = v`, `|ι| = m`, every fiber of `g`
has cardinality `n`, `G` is `k`-regular, distinct vertices in the same fiber share `lam₁` common
neighbors, and vertices in distinct fibers share `lam₂` common neighbors. -/
structure IsDDGWith {V : Type*} (G : SimpleGraph V) [Fintype V] {ι : Type*} [Fintype ι]
    (g : V → ι) (v k lam₁ lam₂ m n : ℕ) : Prop where
  /-- The vertex set has cardinality `v`. -/
  card_verts : Fintype.card V = v
  /-- The group index set has cardinality `m`. -/
  card_groups : Fintype.card ι = m
  /-- Every group fiber `g⁻¹(i)` has cardinality `n`. -/
  card_fiber : ∀ i : ι, Nat.card {x : V // g x = i} = n
  /-- Every vertex has `k` neighbors. -/
  regular : ∀ x : V, (G.neighborSet x).ncard = k
  /-- Distinct vertices in the same group have `lam₁` common neighbors. -/
  same_group : ∀ ⦃x y : V⦄, x ≠ y → g x = g y → (G.commonNeighbors x y).ncard = lam₁
  /-- Vertices in distinct groups have `lam₂` common neighbors. -/
  diff_group : ∀ ⦃x y : V⦄, g x ≠ g y → (G.commonNeighbors x y).ncard = lam₂

/-- `G` is a *divisible design graph* with parameters `(v, k, lam₁, lam₂, m, n)` if some partition
map `g : V → Fin m` witnesses `PaperLib.SimpleGraph.IsDDGWith`. -/
@[expose] def IsDDG {V : Type*} (G : SimpleGraph V) [Fintype V] (v k lam₁ lam₂ m n : ℕ) : Prop :=
  ∃ g : V → Fin m, IsDDGWith G g v k lam₁ lam₂ m n
/-- Definitional unfolding of `PaperLib.SimpleGraph.IsDDG`. -/
lemma isDDG_def {V : Type*} (G : SimpleGraph V) [Fintype V] (v k lam₁ lam₂ m n : ℕ) :
    IsDDG G v k lam₁ lam₂ m n = ∃ g : V → Fin m, IsDDGWith G g v k lam₁ lam₂ m n := rfl
/-- A divisible design graph with respect to `g` is *proper* if `2 ≤ m`, `2 ≤ n`, and
`lam₁ ≠ lam₂`; factored onto `PaperLib.SimpleGraph.IsProperDDG`. -/
@[expose] def IsProperDDGWith {V : Type*} (G : SimpleGraph V) [Fintype V] {ι : Type*} [Fintype ι]
    (g : V → ι) (v k lam₁ lam₂ m n : ℕ) : Prop :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  IsProperDDG G g v k lam₁ lam₂ m n
/-- A divisible design graph with respect to `g` is *improper* if `m ≤ 1`, `n ≤ 1`, or
`lam₁ = lam₂`. -/
@[expose] def IsImproperDDGWith {V : Type*} (G : SimpleGraph V) [Fintype V] {ι : Type*} [Fintype ι]
    (g : V → ι) (v k lam₁ lam₂ m n : ℕ) : Prop :=
  IsDDGWith G g v k lam₁ lam₂ m n ∧ (m ≤ 1 ∨ n ≤ 1 ∨ lam₁ = lam₂)
/-- Definitional unfolding of `PaperLib.SimpleGraph.IsImproperDDGWith`. -/
lemma isImproperDDGWith_def {V : Type*} (G : SimpleGraph V) [Fintype V] {ι : Type*} [Fintype ι]
    (g : V → ι) (v k lam₁ lam₂ m n : ℕ) :
    IsImproperDDGWith G g v k lam₁ lam₂ m n =
      (IsDDGWith G g v k lam₁ lam₂ m n ∧ (m ≤ 1 ∨ n ≤ 1 ∨ lam₁ = lam₂)) := rfl

end DivisibleDesignGraphDefs

section DivisibleDesignGraphAPI

variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
variable {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}

@[grind =] lemma isDDGWith_iff :
    IsDDGWith G g v k lam₁ lam₂ m n ↔
      Fintype.card V = v ∧ Fintype.card ι = m ∧ (∀ i : ι, Nat.card {x : V // g x = i} = n) ∧
        (∀ x : V, (G.neighborSet x).ncard = k) ∧
        (∀ ⦃x y : V⦄, x ≠ y → g x = g y → (G.commonNeighbors x y).ncard = lam₁) ∧
        (∀ ⦃x y : V⦄, g x ≠ g y → (G.commonNeighbors x y).ncard = lam₂) :=
  ⟨fun h ↦ ⟨h.card_verts, h.card_groups, h.card_fiber, h.regular, h.same_group, h.diff_group⟩,
    fun ⟨hv, hm, hf, hr, hs, hd⟩ ↦ ⟨hv, hm, hf, hr, hs, hd⟩⟩
@[grind =] lemma isDDG_iff :
    IsDDG G v k lam₁ lam₂ m n ↔ ∃ g : V → Fin m, IsDDGWith G g v k lam₁ lam₂ m n := Iff.rfl
@[simp, grind =] lemma isImproperDDGWith_iff :
    IsImproperDDGWith G g v k lam₁ lam₂ m n ↔
      IsDDGWith G g v k lam₁ lam₂ m n ∧ (m ≤ 1 ∨ n ≤ 1 ∨ lam₁ = lam₂) := Iff.rfl
lemma IsDDGWith.isRegularOfDegree [G.LocallyFinite] (h : IsDDGWith G g v k lam₁ lam₂ m n) :
    G.IsRegularOfDegree k := fun x ↦ by rw [← ncard_neighborSet_eq_degree]; exact h.regular x
lemma isDDGWith_iff_fintype [DecidableRel G.Adj] [DecidableEq ι] :
    IsDDGWith G g v k lam₁ lam₂ m n ↔
      Fintype.card V = v ∧ Fintype.card ι = m ∧
        (∀ i : ι, (Finset.univ.filter fun x : V ↦ g x = i).card = n) ∧
        G.IsRegularOfDegree k ∧
        (∀ ⦃x y : V⦄, x ≠ y → g x = g y → Fintype.card (G.commonNeighbors x y) = lam₁) ∧
        (∀ ⦃x y : V⦄, g x ≠ g y → Fintype.card (G.commonNeighbors x y) = lam₂) := by
  rw [isDDGWith_iff]
  refine ⟨fun ⟨hv, hm, hf, hr, hs, hd⟩ ↦
      ⟨hv, hm, fun i ↦ by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hf i,
        fun x ↦ by rw [← ncard_neighborSet_eq_degree]; exact hr x,
        fun _ _ hne hg ↦ (card_commonNeighbors_eq_ncard G _ _).trans (hs hne hg),
        fun _ _ hg ↦ (card_commonNeighbors_eq_ncard G _ _).trans (hd hg)⟩,
    fun ⟨hv, hm, hf, hr, hs, hd⟩ ↦
      ⟨hv, hm, fun i ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hf i,
        fun x ↦ by rw [ncard_neighborSet_eq_degree]; exact hr x,
        fun _ _ hne hg ↦ (card_commonNeighbors_eq_ncard G _ _).symm.trans (hs hne hg),
        fun _ _ hg ↦ (card_commonNeighbors_eq_ncard G _ _).symm.trans (hd hg)⟩⟩

end DivisibleDesignGraphAPI

/-- View a `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` as a `IsDDGWith`. -/
theorem IsDivisibleDesignGraphWith.isDDGWith {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {v k lam₁ lam₂ m n : ℕ} (h : IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n) :
    IsDDGWith G g v k lam₁ lam₂ m n :=
  (isDDGWith_iff_fintype (G := G) (g := g)).mpr
    ⟨h.card, h.card_groups, h.card_fiber, h.regular,
      fun _ _ hne hg ↦ h.same_group _ _ hne hg, fun _ _ hg ↦ h.diff_group _ _ hg⟩
/-- Promote a `PaperLib.SimpleGraph.IsDDGWith` with `G ≠ ⊤` and `G ≠ ⊥` to
`PaperLib.SimpleGraph.IsDivisibleDesignGraphWith`. -/
theorem IsDDGWith.isDivisibleDesignGraphWith {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {v k lam₁ lam₂ m n : ℕ} (h : IsDDGWith G g v k lam₁ lam₂ m n)
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n := by
  obtain ⟨hv, hm, hf, hr, hs, hd⟩ := (isDDGWith_iff_fintype (G := G) (g := g)).mp h
  exact ⟨hv, htop, hbot, hr, hm, hf, fun _ _ hne hg ↦ hs hne hg, fun _ _ hg ↦ hd hg⟩
/-- Equivalence between `PaperLib.SimpleGraph.IsDivisibleDesignGraphWith` and
`PaperLib.SimpleGraph.IsDDGWith` when `G ≠ ⊤` and `G ≠ ⊥`. -/
theorem isDivisibleDesignGraphWith_iff_isDDGWith {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {v k lam₁ lam₂ m n : ℕ} (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n ↔ IsDDGWith G g v k lam₁ lam₂ m n :=
  ⟨fun h ↦ h.isDDGWith, fun h ↦ h.isDivisibleDesignGraphWith htop hbot⟩
private lemma IsDDGWith.ne_top_and_ne_bot_of_proper {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {g : V → ι} {v k lam₁ lam₂ m n : ℕ}
    (h : IsDDGWith G g v k lam₁ lam₂ m n) (hm : 2 ≤ m) (hn : 2 ≤ n) (hlam : lam₁ ≠ lam₂) :
    G ≠ ⊤ ∧ G ≠ ⊥ := by
  classical
  have hnt_ι : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card_groups]; omega)
  obtain ⟨i₁, i₂, hij⟩ := exists_pair_ne ι
  have hnt_fib : Nontrivial {x : V // g x = i₁} :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [h.card_fiber i₁]; omega)
  obtain ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, hne₁⟩ := exists_pair_ne {x : V // g x = i₁}
  obtain ⟨⟨x₂, hx₂⟩⟩ := Finite.card_pos_iff.mp
    (by rw [h.card_fiber i₂]; omega : 0 < Nat.card {x : V // g x = i₂})
  have h1 := h.same_group (fun heq ↦ hne₁ (Subtype.ext heq)) (hx₁.trans hy₁.symm)
  have h2 := h.diff_group (show g x₁ ≠ g x₂ by rw [hx₁, hx₂]; exact hij)
  refine ⟨fun hG ↦ hlam ?_, fun hG ↦ hlam ?_⟩
  · have htop_cn : ∀ ⦃u w : V⦄, u ≠ w → (G.commonNeighbors u w).ncard = Fintype.card V - 2 :=
      fun u w huw ↦ by
        have hset : (G.commonNeighbors u w).toFinset = Finset.univ \ {u, w} := by
          ext z; simp [mem_commonNeighbors, hG, Finset.mem_sdiff, eq_comm]
        rw [← card_commonNeighbors_eq_ncard, ← Set.toFinset_card, hset,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huw]
    exact h1.symm.trans ((htop_cn (fun heq ↦ hne₁ (Subtype.ext heq))).trans
      ((htop_cn (fun heq ↦ hij (hx₁ ▸ hx₂ ▸ congrArg g heq))).symm.trans h2))
  · have hbot_cn : ∀ u w : V, (G.commonNeighbors u w).ncard = 0 := fun u w ↦ by
      simp [commonNeighbors, hG]
    exact h1.symm.trans ((hbot_cn x₁ y₁).trans ((hbot_cn x₁ x₂).symm.trans h2))
/-- Equivalence between `PaperLib.SimpleGraph.IsProperDDG` and
`PaperLib.SimpleGraph.IsProperDDGWith`. -/
theorem isProperDDG_iff_isProperDDGWith {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {v k lam₁ lam₂ m n : ℕ} :
    IsProperDDG G g v k lam₁ lam₂ m n ↔ IsProperDDGWith G g v k lam₁ lam₂ m n := by
  simp only [IsProperDDGWith]; convert Iff.rfl
@[grind =] lemma isProperDDGWith_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ι : Type*} [Fintype ι] {g : V → ι} {v k lam₁ lam₂ m n : ℕ} :
    IsProperDDGWith G g v k lam₁ lam₂ m n ↔
      IsDDGWith G g v k lam₁ lam₂ m n ∧ 2 ≤ m ∧ 2 ≤ n ∧ lam₁ ≠ lam₂ := by
  classical
  rw [← isProperDDG_iff_isProperDDGWith, isProperDDG_iff]
  refine ⟨fun ⟨h, hm, hn, hlam⟩ ↦ ⟨h.isDDGWith, by omega, by omega, hlam⟩, ?_⟩
  rintro ⟨h, hm, hn, hlam⟩
  obtain ⟨htop, hbot⟩ := h.ne_top_and_ne_bot_of_proper hm hn hlam
  exact ⟨h.isDivisibleDesignGraphWith htop hbot, by omega, by omega, hlam⟩
/-- Characterization equality of `PaperLib.SimpleGraph.IsProperDDGWith`. -/
lemma isProperDDGWith_def {V : Type*} (G : SimpleGraph V) [Fintype V] {ι : Type*} [Fintype ι]
    (g : V → ι) (v k lam₁ lam₂ m n : ℕ) :
    IsProperDDGWith G g v k lam₁ lam₂ m n =
      (IsDDGWith G g v k lam₁ lam₂ m n ∧ 2 ≤ m ∧ 2 ≤ n ∧ lam₁ ≠ lam₂) :=
  propext isProperDDGWith_iff

section DivisibleDesignGraphAPI

variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
variable {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}

/-- `G` is a divisible design graph with respect to `g` iff `(V, NeighborhoodBlock G)` is a
divisible design with respect to `g`. -/
theorem isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock :
    IsDDGWith G g v k lam₁ lam₂ m n ↔
      PaperLib.Configuration.IsDivisibleDesignWith V (NeighborhoodBlock G) g v k lam₁ lam₂ m n := by
  rw [isDDGWith_iff, PaperLib.Configuration.isDivisibleDesignWith_iff,
    _root_.Configuration.isLineRegular_iff]
  refine ⟨fun ⟨hv, hm, hf, hr, hs, hd⟩ ↦
      ⟨hv, hm, hf, ⟨fun _ ↦ inferInstance, fun b ↦ by simp [hr b.val]⟩,
        fun _ _ hne hg ↦ by simpa using hs hne hg, fun _ _ hg ↦ by simpa using hd hg⟩,
    fun ⟨hv, hm, hf, ⟨_, hr⟩, hs, hd⟩ ↦
      ⟨hv, hm, hf, fun x ↦ by simpa using hr ⟨x⟩,
        fun _ _ hne hg ↦ by simpa using hs hne hg, fun _ _ hg ↦ by simpa using hd hg⟩⟩
lemma IsDDGWith.reindex (h : IsDDGWith G g v k lam₁ lam₂ m n) (e : ι ≃ ι') :
    IsDDGWith G (e ∘ g) v k lam₁ lam₂ m n :=
  isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock.mpr
    ((isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock.mp h).reindex e)
lemma IsDDGWith.isDDG (h : IsDDGWith G g v k lam₁ lam₂ m n) : IsDDG G v k lam₁ lam₂ m n :=
  ⟨Fintype.equivFinOfCardEq h.card_groups ∘ g, h.reindex (Fintype.equivFinOfCardEq h.card_groups)⟩
lemma Iso.isDDGWith_comp_iff (e : G₁ ≃g G₂) (g : V₂ → ι) :
    IsDDGWith G₂ g v k lam₁ lam₂ m n ↔ IsDDGWith G₁ (g ∘ e) v k lam₁ lam₂ m n := by
  let ecfg : _root_.Configuration.Iso V₁ (NeighborhoodBlock G₁) V₂ (NeighborhoodBlock G₂) :=
    ⟨e.toEquiv,
      (NeighborhoodBlock.equiv G₁).trans (e.toEquiv.trans (NeighborhoodBlock.equiv G₂).symm),
      by intro x b; simp [e.map_rel_iff]⟩
  rw [isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock,
    isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock]
  exact PaperLib.Configuration.Iso.isDivisibleDesignWith_comp_iff ecfg g
lemma Iso.isDDG_iff (e : G₁ ≃g G₂) : IsDDG G₁ v k lam₁ lam₂ m n ↔ IsDDG G₂ v k lam₁ lam₂ m n :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g ∘ e.symm, (Iso.isDDGWith_comp_iff e.symm g).mp hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g ∘ e, (Iso.isDDGWith_comp_iff e g).mp hg⟩⟩
lemma IsProperDDGWith.isDDGWith (h : IsProperDDGWith G g v k lam₁ lam₂ m n) :
    IsDDGWith G g v k lam₁ lam₂ m n := (isProperDDGWith_iff.mp h).1
lemma IsProperDDGWith.isDDG (h : IsProperDDGWith G g v k lam₁ lam₂ m n) :
    IsDDG G v k lam₁ lam₂ m n := h.isDDGWith.isDDG
lemma IsImproperDDGWith.isDDGWith (h : IsImproperDDGWith G g v k lam₁ lam₂ m n) :
    IsDDGWith G g v k lam₁ lam₂ m n := h.1
lemma IsImproperDDGWith.isDDG (h : IsImproperDDGWith G g v k lam₁ lam₂ m n) :
    IsDDG G v k lam₁ lam₂ m n := h.1.isDDG
lemma IsDDGWith.isProper_or_isImproper (h : IsDDGWith G g v k lam₁ lam₂ m n) :
    IsProperDDGWith G g v k lam₁ lam₂ m n ∨ IsImproperDDGWith G g v k lam₁ lam₂ m n := by
  by_cases hm : 2 ≤ m
  · by_cases hn : 2 ≤ n
    · by_cases hlam : lam₁ = lam₂
      · exact Or.inr ⟨h, Or.inr (Or.inr hlam)⟩
      · exact Or.inl (isProperDDGWith_iff.mpr ⟨h, hm, hn, hlam⟩)
    · exact Or.inr ⟨h, Or.inr (Or.inl (by omega))⟩
  · exact Or.inr ⟨h, Or.inl (by omega)⟩
lemma IsProperDDGWith.not_isImproper (h : IsProperDDGWith G g v k lam₁ lam₂ m n) :
    ¬ IsImproperDDGWith G g v k lam₁ lam₂ m n := by
  rcases isProperDDGWith_iff.mp h with ⟨_, hm2, hn2, hne⟩
  rintro ⟨_, hm | hn | hlam⟩ <;> [omega; omega; exact hne hlam]

/-- Neighborhood design of a divisible design graph with respect to `g` is a divisible design. -/
theorem IsDDGWith.isDivisibleDesignWith_neighborhoodBlock (h : IsDDGWith G g v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsDivisibleDesignWith V (NeighborhoodBlock G) g v k lam₁ lam₂ m n :=
  isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock.mp h

/-- The neighborhood design `(V, NeighborhoodBlock G)` of a divisible design graph is a symmetric
divisible design with the same parameters. -/
theorem IsDDGWith.isSymmetricDivisibleDesign_neighborhoodBlock
    (h : IsDDGWith G g v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsSymmetricDivisibleDesign V (NeighborhoodBlock G)
      v k lam₁ lam₂ m n :=
  h.isDivisibleDesignWith_neighborhoodBlock.isDivisibleDesign.isSymmetricDivisibleDesign_of_iso_dual
    (neighborhoodPolarity G)
/-- Existential form: the neighborhood design of a `PaperLib.SimpleGraph.IsDDG` graph is a
symmetric divisible design with the same parameters. -/
theorem IsDDG.isSymmetricDivisibleDesign_neighborhoodBlock (h : IsDDG G v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsSymmetricDivisibleDesign V (NeighborhoodBlock G)
      v k lam₁ lam₂ m n := by
  obtain ⟨g, hg⟩ := h; exact hg.isSymmetricDivisibleDesign_neighborhoodBlock
/-- Improper reduction: when `m = 1` or `lam₁ = lam₂`, distinct vertices share `lam₁` common
neighbors. -/
theorem IsDDGWith.ncard_commonNeighbors_eq_lam₁_of_eq_one_or_eq
    (h : IsDDGWith G g v k lam₁ lam₂ m n) (hm : m = 1 ∨ lam₁ = lam₂) {x y : V} (hne : x ≠ y) :
    (G.commonNeighbors x y).ncard = lam₁ := by
  rcases hm with rfl | rfl
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h.card_groups)
    exact h.same_group hne (Subsingleton.elim (g x) (g y))
  · rcases eq_or_ne (g x) (g y) with hg | hg
    · exact h.same_group hne hg
    · exact h.diff_group hg
/-- Improper reduction: when `n = 1`, distinct vertices share `lam₂` common neighbors. -/
theorem IsDDGWith.ncard_commonNeighbors_eq_lam₂_of_fiber_eq_one
    (h : IsDDGWith G g v k lam₁ lam₂ m n) (hn : n = 1) {x y : V} (hne : x ≠ y) :
    (G.commonNeighbors x y).ncard = lam₂ := by
  refine h.diff_group fun hg ↦ hne ?_
  have hsub : Subsingleton {z : V // g z = g x} :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [h.card_fiber (g x), hn])
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, rfl⟩ : {z : V // g z = g x}) ⟨y, hg.symm⟩)
/-- Matrix bridge: when `2 ≤ n`, `G.adjMatrix ℝ` gives a `BlockDesign.IsGroupDivisibleDesign`
with parameters `(k, k; lam₁, lam₂; m, n)`. -/
theorem IsDDGWith.isGroupDivisibleDesign_adjMatrix [DecidableRel G.Adj] [DecidableEq ι]
    (h : IsDDGWith G g v k lam₁ lam₂ m n) (hn : 2 ≤ n) :
    BlockDesign.IsGroupDivisibleDesign g (G.adjMatrix ℝ) k k lam₁ lam₂ m n := by
  have hrow : ∀ x : V, ∑ y : V, G.adjMatrix ℝ x y = (k : ℝ) := fun x ↦ by
    have hsum : ∑ y : V, G.adjMatrix ℝ x y = (G.degree x : ℝ) := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      simp [adjMatrix_apply]
    rw [hsum, ← ncard_neighborSet_eq_degree, h.regular x]
  have hmul : ∀ x y : V,
      (G.adjMatrix ℝ * (G.adjMatrix ℝ)ᵀ) x y = ((G.commonNeighbors x y).ncard : ℝ) := fun x y ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ z : V, G.adjMatrix ℝ x z * (G.adjMatrix ℝ)ᵀ z y =
        if G.Adj x z ∧ G.Adj y z then (1 : ℝ) else 0 := fun z ↦ by
      by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z <;> simp [adjMatrix_apply, hxz, hyz]
    simp_rw [hterm, Finset.sum_boole, ← card_commonNeighbors_eq_ncard, ← Set.toFinset_card]
    congr 2; ext z; simp [mem_commonNeighbors]
  exact
    { isZeroOne := AssociationScheme.isZeroOneMatrix_iff.mpr fun x y ↦ by
        by_cases hadj : G.Adj x y <;> simp [adjMatrix_apply, hadj]
      card_groups := h.card_groups, two_le_n := hn
      card_fiber := fun i ↦ by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h.card_fiber]
      row_sum := hrow, col_sum := fun y ↦ by simp_rw [adjMatrix_apply, adj_comm]; exact hrow y
      same_group_pair := fun x y hxy hg ↦ by rw [hmul, h.same_group hxy hg]
      diff_group_pair := fun x y hg ↦ by rw [hmul, h.diff_group hg] }
/-- Vertex-count equation of a divisible design graph: `v = m * n`. -/
theorem IsDDGWith.card_eq_mul (h : IsDDGWith G g v k lam₁ lam₂ m n) : v = m * n :=
  h.isDivisibleDesignWith_neighborhoodBlock.card_points_eq_mul
/-- Parameter equation of a nonempty divisible design graph:
`k ^ 2 = k + lam₁ * (n - 1) + lam₂ * (v - n)`. -/
theorem IsDDGWith.param_eq_sub (h : IsDDGWith G g v k lam₁ lam₂ m n) (hv : 1 ≤ v) :
    k ^ 2 = k + lam₁ * (n - 1) + lam₂ * (v - n) := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card_verts.symm ▸ hv : 0 < Fintype.card V)
  have hfib : (Finset.univ.filter fun x : V ↦ g x = g u).card = n := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h.card_fiber (g u)
  have hsame_c : ((Finset.univ.filter fun x : V ↦ g x = g u).erase u).card = n - 1 := by
    rw [Finset.card_erase_of_mem (by simp), hfib]
  have hdiff_c : (Finset.univ.filter fun x : V ↦ ¬ g x = g u).card = v - n := by
    have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun x : V ↦ g x = g u)
    rw [hfib, Finset.card_univ, h.card_verts] at hsp; omega
  have htot := sum_ncard_commonNeighbors_eq_sq G h.regular u
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun x : V ↦ g x = g u)]
    at htot
  have hsame_s : ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = g u),
      (G.commonNeighbors u x).ncard = k + lam₁ * (n - 1) := by
    rw [← Finset.add_sum_erase _ _ (by simp : u ∈ Finset.univ.filter fun x : V ↦ g x = g u),
      ncard_commonNeighbors_self, h.regular u,
      Finset.sum_congr rfl fun x hx ↦
        let ⟨hxu, hgx⟩ := Finset.mem_erase.mp hx
        h.same_group hxu.symm (Finset.mem_filter.mp hgx).2.symm,
      Finset.sum_const, smul_eq_mul, hsame_c, mul_comm]
  have hdiff_s : ∑ x ∈ Finset.univ.filter (fun x : V ↦ ¬ g x = g u),
      (G.commonNeighbors u x).ncard = lam₂ * (v - n) := by
    rw [Finset.sum_congr rfl fun x hx ↦ h.diff_group (Ne.symm (Finset.mem_filter.mp hx).2),
      Finset.sum_const, smul_eq_mul, hdiff_c, mul_comm]
  rw [hsame_s, hdiff_s] at htot; exact htot.symm
/-- Parameter equation of a nonempty divisible design graph:
`k ^ 2 = k + lam₁ * (n - 1) + lam₂ * n * (m - 1)`. -/
theorem IsDDGWith.param_eq (h : IsDDGWith G g v k lam₁ lam₂ m n) (hv : 1 ≤ v) :
    k ^ 2 = k + lam₁ * (n - 1) + lam₂ * n * (m - 1) := by
  have hvmn := h.card_eq_mul
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hvmn; omega
  have hsub : v - n = n * (m - 1) := by
    rw [hvmn, mul_comm n (m - 1), Nat.sub_mul, one_mul]
  rw [h.param_eq_sub hv, hsub, mul_assoc]
lemma IsDDGWith.degree_lt_card (h : IsDDGWith G g v k lam₁ lam₂ m n) (hv : 1 ≤ v) : k < v := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card_verts.symm ▸ hv : 0 < Fintype.card V)
  have hle := Finset.card_le_card (show G.neighborFinset u ⊆ Finset.univ.erase u from fun x hx ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G u x).mp hx)).symm, Finset.mem_univ x⟩)
  rw [card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree, h.regular u,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h.card_verts] at hle
  omega
lemma IsDDGWith.lam₁_le_degree (h : IsDDGWith G g v k lam₁ lam₂ m n) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    lam₁ ≤ k := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (h.card_groups.symm ▸ hm : 0 < Fintype.card ι)
  have hnt : Nontrivial {x : V // g x = i} :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [h.card_fiber i]; omega)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := exists_pair_ne {x : V // g x = i}
  rw [← h.same_group (fun heq ↦ hne (Subtype.ext heq)) (hx.trans hy.symm), ← h.regular x]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
lemma IsDDGWith.lam₂_le_degree (h : IsDDGWith G g v k lam₁ lam₂ m n) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    lam₂ ≤ k := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card_groups]; omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨⟨x, hx⟩⟩ := Finite.card_pos_iff.mp (by rw [h.card_fiber i]; omega :
    0 < Nat.card {x : V // g x = i})
  obtain ⟨⟨y, hy⟩⟩ := Finite.card_pos_iff.mp (by rw [h.card_fiber j]; omega :
    0 < Nat.card {y : V // g y = j})
  rw [← h.diff_group (by rw [hx, hy]; exact hij : g x ≠ g y), ← h.regular x]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

end DivisibleDesignGraphAPI

section DivisibleDesignGraphBridges

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}

/-- A graph `G` with `G ≠ ⊤` and `G ≠ ⊥` is an `IsDivisibleDesignGraphWith` iff
`(V, NeighborhoodBlock G)` is a divisible design with respect to `g`. -/
theorem isDivisibleDesignGraphWith_iff_isDivisibleDesignWith_neighborhoodBlock
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n ↔
      PaperLib.Configuration.IsDivisibleDesignWith V (NeighborhoodBlock G) g v k lam₁ lam₂ m n :=
  (isDivisibleDesignGraphWith_iff_isDDGWith htop hbot).trans
    isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock
/-- Neighborhood design of `IsDivisibleDesignGraphWith` is a divisible design. -/
theorem IsDivisibleDesignGraphWith.isDivisibleDesignWith_neighborhoodBlock
    (h : IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsDivisibleDesignWith V (NeighborhoodBlock G) g v k lam₁ lam₂ m n :=
  h.isDDGWith.isDivisibleDesignWith_neighborhoodBlock
/-- Neighborhood design of `IsDivisibleDesignGraphWith` is a symmetric divisible design. -/
theorem IsDivisibleDesignGraphWith.isSymmetricDivisibleDesign_neighborhoodBlock
    (h : IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsSymmetricDivisibleDesign V (NeighborhoodBlock G) v k lam₁ lam₂ m n :=
  h.isDDGWith.isSymmetricDivisibleDesign_neighborhoodBlock
/-- Neighborhood design of `IsProperDDG` is a symmetric divisible design. -/
theorem IsProperDDG.isSymmetricDivisibleDesign_neighborhoodBlock
    (h : IsProperDDG G g v k lam₁ lam₂ m n) :
    PaperLib.Configuration.IsSymmetricDivisibleDesign V (NeighborhoodBlock G) v k lam₁ lam₂ m n :=
  h.1.isSymmetricDivisibleDesign_neighborhoodBlock
/-- Matrix bridge on `IsDivisibleDesignGraphWith`: `G.adjMatrix ℝ` gives a
`BlockDesign.IsGroupDivisibleDesign` with parameters `(k, k; lam₁, lam₂; m, n)`. -/
theorem IsDivisibleDesignGraphWith.isGroupDivisibleDesign_adjMatrix
    (h : IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n) (hn : 2 ≤ n) :
    BlockDesign.IsGroupDivisibleDesign g (G.adjMatrix ℝ) k k lam₁ lam₂ m n :=
  h.isDDGWith.isGroupDivisibleDesign_adjMatrix hn

end DivisibleDesignGraphBridges

end PaperLib.SimpleGraph

namespace PaperLib.Configuration

open _root_.Configuration

section PolarityConverse

variable {P B : Type*} [Membership P B] [Fintype P] [Fintype B]
variable {ι : Type*} [Fintype ι] {g : P → ι} {v k lam₁ lam₂ m n : ℕ}

/-- A divisible design `(P, B)` with respect to `g` admitting a loopless polarity `π` induces a
divisible design graph `graphOfPolarity π hπ hno` with the same parameters and partition `g`. -/
theorem IsDivisibleDesignWith.isDDGWith_graphOfPolarity
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n)
    (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    PaperLib.SimpleGraph.IsDDGWith (graphOfPolarity π hπ hno) g v k lam₁ lam₂ m n := by
  rw [PaperLib.SimpleGraph.isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock]
  exact Iso.isDivisibleDesignWith_comp (neighborhoodBlockIsoOfPolarity π hπ hno) h
/-- Existential converse: any divisible design `(P, B)` with a loopless polarity induces a
divisible design graph with the same parameters. -/
theorem IsDivisibleDesign.isDDG_graphOfPolarity (h : IsDivisibleDesign P B v k lam₁ lam₂ m n)
    (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p) :
    PaperLib.SimpleGraph.IsDDG (graphOfPolarity π hπ hno) v k lam₁ lam₂ m n := by
  obtain ⟨g, hg⟩ := h; exact ⟨g, hg.isDDGWith_graphOfPolarity π hπ hno⟩
/-- Canonical polarity converse onto `IsDivisibleDesignGraphWith` when `G ≠ ⊤` and `G ≠ ⊥`. -/
theorem IsDivisibleDesignWith.isDivisibleDesignGraphWith_graphOfPolarity [DecidableEq ι]
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n)
    (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p)
    [DecidableRel (graphOfPolarity π hπ hno).Adj]
    (htop : graphOfPolarity π hπ hno ≠ ⊤) (hbot : graphOfPolarity π hπ hno ≠ ⊥) :
    PaperLib.SimpleGraph.IsDivisibleDesignGraphWith (graphOfPolarity π hπ hno) g
      v k lam₁ lam₂ m n :=
  (h.isDDGWith_graphOfPolarity π hπ hno).isDivisibleDesignGraphWith htop hbot
/-- Proper polarity converse: `1 < m`, `1 < n`, `lam₁ ≠ lam₂` yield `IsProperDDG`. -/
theorem IsDivisibleDesignWith.isProperDDG_graphOfPolarity [DecidableEq ι]
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n)
    (hm : 1 < m) (hn : 1 < n) (hlam : lam₁ ≠ lam₂)
    (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π)
    (hno : ∀ p : P, ¬ IsAbsolutePoint π p)
    [DecidableRel (graphOfPolarity π hπ hno).Adj] :
    PaperLib.SimpleGraph.IsProperDDG (graphOfPolarity π hπ hno) g v k lam₁ lam₂ m n :=
  PaperLib.SimpleGraph.isProperDDG_iff_isProperDDGWith.mpr
    (PaperLib.SimpleGraph.isProperDDGWith_iff.mpr
      ⟨h.isDDGWith_graphOfPolarity π hπ hno, hm, hn, hlam⟩)

end PolarityConverse

end PaperLib.Configuration

/-! ### Section 3: Classical Deza Graphs and Common-Neighbor Multiplicities -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DezaGraphDefs

/-- A finite simple graph `G` on `V` is a *Deza graph* with parameters `(v, k, b, a)` if
`a < b ≤ k < v`, `|V| = v`, `G` is `k`-regular, and every pair of distinct vertices shares either
`a` or `b` common neighbors; factored onto `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
@[expose] def IsDezaGraph {V : Type*} (G : SimpleGraph V) [Fintype V] (v k b a : ℕ) : Prop :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  IsDezaGraphWith G v k b a ∧ a < b ∧ b ≤ k ∧ k < v
/-- Number of vertices `x ≠ u` sharing exactly `c` common neighbors with `u` in `G`. -/
@[expose] noncomputable def commonNeighborMultiplicity {V : Type*} (G : SimpleGraph V) (u : V)
    (c : ℕ) : ℕ :=
  ({x : V | x ≠ u ∧ (G.commonNeighbors u x).ncard = c}).ncard
/-- Definitional unfolding of `PaperLib.SimpleGraph.commonNeighborMultiplicity`. -/
lemma commonNeighborMultiplicity_def {V : Type*} (G : SimpleGraph V) (u : V) (c : ℕ) :
    commonNeighborMultiplicity G u c =
      ({x : V | x ≠ u ∧ (G.commonNeighbors u x).ncard = c}).ncard := rfl

end DezaGraphDefs

section DezaGraphAPI

variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
variable {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {v k b a : ℕ}

@[grind =] lemma isDezaGraph_iff :
    IsDezaGraph G v k b a ↔
      a < b ∧ b ≤ k ∧ k < v ∧ Fintype.card V = v ∧ (∀ x : V, (G.neighborSet x).ncard = k) ∧
        (∀ ⦃x y : V⦄, x ≠ y →
          (G.commonNeighbors x y).ncard = a ∨ (G.commonNeighbors x y).ncard = b) := by
  classical
  change (IsDezaGraphWith G v k b a ∧ a < b ∧ b ≤ k ∧ k < v) ↔ _
  rw [isDezaGraphWith_iff]
  refine ⟨fun ⟨⟨hv, _, hr, hc⟩, hab, hbk, hkv⟩ ↦
      ⟨hab, hbk, hkv, hv, fun x ↦ by rw [ncard_neighborSet_eq_degree]; exact hr x,
        fun _ _ hne ↦ by rw [← card_commonNeighbors_eq_ncard]; exact (hc hne).symm⟩,
    fun ⟨hab, hbk, hkv, hv, hr, hc⟩ ↦
      ⟨⟨hv, hab.le, fun x ↦ by rw [← ncard_neighborSet_eq_degree]; exact hr x,
        fun _ _ hne ↦ by dsimp only; rw [card_commonNeighbors_eq_ncard]; exact (hc hne).symm⟩,
      hab, hbk, hkv⟩⟩
lemma IsDezaGraph.lt_param (h : IsDezaGraph G v k b a) : a < b := h.2.1
lemma IsDezaGraph.le_degree (h : IsDezaGraph G v k b a) : b ≤ k := h.2.2.1
lemma IsDezaGraph.degree_lt_card (h : IsDezaGraph G v k b a) : k < v := h.2.2.2
lemma IsDezaGraph.card_verts (h : IsDezaGraph G v k b a) : Fintype.card V = v :=
  (isDezaGraph_iff.mp h).2.2.2.1
lemma IsDezaGraph.regular (h : IsDezaGraph G v k b a) : ∀ x : V, (G.neighborSet x).ncard = k :=
  (isDezaGraph_iff.mp h).2.2.2.2.1
lemma IsDezaGraph.commonNeighbors_eq (h : IsDezaGraph G v k b a) :
    ∀ ⦃x y : V⦄, x ≠ y → (G.commonNeighbors x y).ncard = a ∨ (G.commonNeighbors x y).ncard = b :=
  (isDezaGraph_iff.mp h).2.2.2.2.2
lemma IsDezaGraph.isRegularOfDegree [G.LocallyFinite] (h : IsDezaGraph G v k b a) :
    G.IsRegularOfDegree k := fun x ↦ by rw [← ncard_neighborSet_eq_degree]; exact h.regular x
lemma isDezaGraph_iff_fintype [DecidableRel G.Adj] :
    IsDezaGraph G v k b a ↔
      a < b ∧ b ≤ k ∧ k < v ∧ Fintype.card V = v ∧ G.IsRegularOfDegree k ∧
        ∀ ⦃x y : V⦄, x ≠ y →
          Fintype.card (G.commonNeighbors x y) = a ∨ Fintype.card (G.commonNeighbors x y) = b := by
  simp only [isDezaGraph_iff, IsRegularOfDegree, ← ncard_neighborSet_eq_degree,
    card_commonNeighbors_eq_ncard]
lemma Iso.isDezaGraph_iff (e : G₁ ≃g G₂) :
    IsDezaGraph G₁ v k b a ↔ IsDezaGraph G₂ v k b a := by
  classical
  simp only [IsDezaGraph]; refine and_congr_left' ?_; convert Iso.isDezaGraphWith_iff e
lemma commonNeighborMultiplicity_eq_card_erase_filter [DecidableEq V]
    (G : SimpleGraph V) (u : V) (c : ℕ) :
    commonNeighborMultiplicity G u c =
      ((Finset.univ.erase u).filter fun x : V ↦ (G.commonNeighbors u x).ncard = c).card := by
  rw [commonNeighborMultiplicity_def, Set.ncard_eq_toFinset_card']
  congr 1; ext x; simp [and_comm]
lemma commonNeighborMultiplicity_eq_card_filter [DecidableEq V] [DecidableRel G.Adj]
    (u : V) (c : ℕ) :
    commonNeighborMultiplicity G u c =
      (Finset.univ.filter fun x : V ↦ x ≠ u ∧ Fintype.card (G.commonNeighbors u x) = c).card := by
  rw [commonNeighborMultiplicity_eq_card_erase_filter]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
    card_commonNeighbors_eq_ncard]
lemma Iso.commonNeighborMultiplicity_eq {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (u : W₁) (c : ℕ) :
    commonNeighborMultiplicity H₂ (e u) c = commonNeighborMultiplicity H₁ u c := by
  have hset : {y : W₂ | y ≠ e u ∧ (H₂.commonNeighbors (e u) y).ncard = c} =
      e '' {x : W₁ | x ≠ u ∧ (H₁.commonNeighbors u x).ncard = c} := by
    ext y; refine ⟨fun ⟨hne, hc⟩ ↦ ⟨e.symm y, ⟨fun h ↦ hne (e.symm_apply_eq.mp h), ?_⟩,
      e.apply_symm_apply y⟩, fun ⟨x, ⟨hne, hc⟩, hy⟩ ↦ hy ▸ ⟨e.injective.ne hne,
      (ncard_commonNeighbors_eq_of_iso e u x).trans hc⟩⟩
    have h := ncard_commonNeighbors_eq_of_iso e u (e.symm y)
    simp only [RelIso.apply_symm_apply] at h; exact h.symm.trans hc
  rw [commonNeighborMultiplicity_def, commonNeighborMultiplicity_def, hset,
    Set.ncard_image_of_injective _ e.injective]
private lemma IsDezaGraph.nonempty (h : IsDezaGraph G v k b a) : Nonempty V :=
  Fintype.card_pos_iff.mp (by
    rw [h.card_verts]; have := h.lt_param; have := h.le_degree; have := h.degree_lt_card; omega)
private lemma IsDezaGraph.erase_partition [DecidableEq V] (h : IsDezaGraph G v k b a) (u : V) :
    Disjoint ((Finset.univ.erase u).filter fun x : V ↦ (G.commonNeighbors u x).ncard = a)
        ((Finset.univ.erase u).filter fun x : V ↦ (G.commonNeighbors u x).ncard = b) ∧
      ((Finset.univ.erase u).filter fun x : V ↦ (G.commonNeighbors u x).ncard = a) ∪
          ((Finset.univ.erase u).filter fun x : V ↦ (G.commonNeighbors u x).ncard = b) =
        Finset.univ.erase u := by
  refine ⟨Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_, ?_⟩
  · have ha := (Finset.mem_filter.mp hxa).2; have hb := (Finset.mem_filter.mp hxb).2
    have := h.lt_param; omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx ↦ hx.elim And.left And.left,
      fun hne ↦ (h.commonNeighbors_eq hne.symm).imp (And.intro hne) (And.intro hne)⟩
/-- In a Deza graph with parameters `(v, k, b, a)`, `α(u) + β(u) = v - 1` at every vertex `u`. -/
theorem IsDezaGraph.commonNeighborMultiplicity_add (h : IsDezaGraph G v k b a) (u : V) :
    commonNeighborMultiplicity G u a + commonNeighborMultiplicity G u b = v - 1 := by
  classical
  obtain ⟨hdisj, hunion⟩ := h.erase_partition u
  rw [commonNeighborMultiplicity_eq_card_erase_filter,
    commonNeighborMultiplicity_eq_card_erase_filter, ← Finset.card_union_of_disjoint hdisj,
    hunion, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h.card_verts]
private lemma IsDezaGraph.two_path_sum_eq (h : IsDezaGraph G v k b a) (u : V) :
    a * commonNeighborMultiplicity G u a + b * commonNeighborMultiplicity G u b = k * (k - 1) := by
  classical
  obtain ⟨hdisj, hunion⟩ := h.erase_partition u
  have hsum : ∀ c : ℕ,
      ∑ x ∈ (Finset.univ.erase u).filter (fun x : V ↦ (G.commonNeighbors u x).ncard = c),
        (G.commonNeighbors u x).ncard = c * commonNeighborMultiplicity G u c := fun c ↦ by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul,
      commonNeighborMultiplicity_eq_card_erase_filter, mul_comm]
  rw [← hsum a, ← hsum b, ← Finset.sum_union hdisj, hunion]
  exact sum_erase_ncard_commonNeighbors_eq_mul_pred G h.regular u
/-- Subtraction-free two-path identity `a * (v - 1) + (b - a) * β(u) = k * (k - 1)`. -/
theorem IsDezaGraph.a_mul_pred_add_sub_mul_hi (h : IsDezaGraph G v k b a) (u : V) :
    a * (v - 1) + (b - a) * commonNeighborMultiplicity G u b = k * (k - 1) := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt h.lt_param)
  rw [← h.commonNeighborMultiplicity_add u, ← h.two_path_sum_eq u]
  calc a * (commonNeighborMultiplicity G u a + commonNeighborMultiplicity G u b) +
        (b - a) * commonNeighborMultiplicity G u b
      = a * commonNeighborMultiplicity G u a +
          (a + (b - a)) * commonNeighborMultiplicity G u b := by ring
    _ = a * commonNeighborMultiplicity G u a + b * commonNeighborMultiplicity G u b := by rw [hba]
/-- Subtraction-free two-path identity `k * (k - 1) + (b - a) * α(u) = b * (v - 1)`. -/
theorem IsDezaGraph.mul_pred_add_sub_mul_lo (h : IsDezaGraph G v k b a) (u : V) :
    k * (k - 1) + (b - a) * commonNeighborMultiplicity G u a = b * (v - 1) := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt h.lt_param)
  rw [← h.two_path_sum_eq u, ← h.commonNeighborMultiplicity_add u]
  calc (a * commonNeighborMultiplicity G u a + b * commonNeighborMultiplicity G u b) +
        (b - a) * commonNeighborMultiplicity G u a
      = (a + (b - a)) * commonNeighborMultiplicity G u a +
          b * commonNeighborMultiplicity G u b := by ring
    _ = b * (commonNeighborMultiplicity G u a + commonNeighborMultiplicity G u b) := by
          rw [hba]; ring
/-- Lower two-path bound `a * (v - 1) ≤ k * (k - 1)`. -/
theorem IsDezaGraph.a_mul_pred_le (h : IsDezaGraph G v k b a) : a * (v - 1) ≤ k * (k - 1) := by
  obtain ⟨u⟩ := h.nonempty; have := h.a_mul_pred_add_sub_mul_hi u; omega
/-- Upper two-path bound `k * (k - 1) ≤ b * (v - 1)`. -/
theorem IsDezaGraph.le_b_mul_pred (h : IsDezaGraph G v k b a) : k * (k - 1) ≤ b * (v - 1) := by
  obtain ⟨u⟩ := h.nonempty; have := h.mul_pred_add_sub_mul_lo u; omega
/-- Product formula `(b - a) * β(u) = k * (k - 1) - a * (v - 1)`. -/
theorem IsDezaGraph.sub_mul_commonNeighborMultiplicity_hi (h : IsDezaGraph G v k b a) (u : V) :
    (b - a) * commonNeighborMultiplicity G u b = k * (k - 1) - a * (v - 1) := by
  have := h.a_mul_pred_add_sub_mul_hi u; omega
/-- Product formula `(b - a) * α(u) = b * (v - 1) - k * (k - 1)`. -/
theorem IsDezaGraph.sub_mul_commonNeighborMultiplicity_lo (h : IsDezaGraph G v k b a) (u : V) :
    (b - a) * commonNeighborMultiplicity G u a = b * (v - 1) - k * (k - 1) := by
  have := h.mul_pred_add_sub_mul_lo u; omega
/-- Integrality condition `(b - a) ∣ (k * (k - 1) - a * (v - 1))`. -/
theorem IsDezaGraph.sub_dvd_sub_a_mul (h : IsDezaGraph G v k b a) :
    (b - a) ∣ (k * (k - 1) - a * (v - 1)) :=
  let ⟨u⟩ := h.nonempty
  ⟨commonNeighborMultiplicity G u b, (h.sub_mul_commonNeighborMultiplicity_hi u).symm⟩
/-- Integrality condition `(b - a) ∣ (b * (v - 1) - k * (k - 1))`. -/
theorem IsDezaGraph.sub_dvd_b_mul_sub (h : IsDezaGraph G v k b a) :
    (b - a) ∣ (b * (v - 1) - k * (k - 1)) :=
  let ⟨u⟩ := h.nonempty
  ⟨commonNeighborMultiplicity G u a, (h.sub_mul_commonNeighborMultiplicity_lo u).symm⟩
/-- Exact division formula `β(u) = (k * (k - 1) - a * (v - 1)) / (b - a)`. -/
theorem IsDezaGraph.commonNeighborMultiplicity_hi_eq (h : IsDezaGraph G v k b a) (u : V) :
    commonNeighborMultiplicity G u b = (k * (k - 1) - a * (v - 1)) / (b - a) := by
  rw [← h.sub_mul_commonNeighborMultiplicity_hi u,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt h.lt_param)]
/-- Exact division formula `α(u) = (b * (v - 1) - k * (k - 1)) / (b - a)`. -/
theorem IsDezaGraph.commonNeighborMultiplicity_lo_eq (h : IsDezaGraph G v k b a) (u : V) :
    commonNeighborMultiplicity G u a = (b * (v - 1) - k * (k - 1)) / (b - a) := by
  rw [← h.sub_mul_commonNeighborMultiplicity_lo u,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt h.lt_param)]
/-- Vertex independence of the `b`-multiplicity in a Deza graph. -/
theorem IsDezaGraph.commonNeighborMultiplicity_hi_eq_of_vert (h : IsDezaGraph G v k b a)
    (u w : V) : commonNeighborMultiplicity G u b = commonNeighborMultiplicity G w b := by
  rw [h.commonNeighborMultiplicity_hi_eq u, h.commonNeighborMultiplicity_hi_eq w]
/-- Vertex independence of the `a`-multiplicity in a Deza graph. -/
theorem IsDezaGraph.commonNeighborMultiplicity_lo_eq_of_vert (h : IsDezaGraph G v k b a)
    (u w : V) : commonNeighborMultiplicity G u a = commonNeighborMultiplicity G w a := by
  rw [h.commonNeighborMultiplicity_lo_eq u, h.commonNeighborMultiplicity_lo_eq w]
lemma IsDezaGraph.ncard_commonNeighbors_eq_of_lt_degree (h : IsDezaGraph G v k b a) (u : V)
    {c : ℕ} (hc : c < k) :
    ({x : V | (G.commonNeighbors u x).ncard = c}).ncard = commonNeighborMultiplicity G u c := by
  rw [commonNeighborMultiplicity_def]; congr 1; ext x
  refine ⟨fun hxc ↦ ⟨fun hxu ↦ ?_, hxc⟩, And.right⟩
  subst hxu; simp only [Set.mem_ofPred_eq, ncard_commonNeighbors_self, h.regular x] at hxc; omega
/-- Excluding `x = u` does not change the `a`-count since `a < b ≤ k`. -/
theorem IsDezaGraph.ncard_commonNeighbors_eq_a (h : IsDezaGraph G v k b a) (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = a}).ncard = commonNeighborMultiplicity G u a :=
  h.ncard_commonNeighbors_eq_of_lt_degree u (lt_of_lt_of_le h.lt_param h.le_degree)
/-- When `b < k`, excluding `x = u` does not change the `b`-count. -/
theorem IsDezaGraph.ncard_commonNeighbors_eq_b_of_lt (h : IsDezaGraph G v k b a) (hbk : b < k)
    (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = b}).ncard = commonNeighborMultiplicity G u b :=
  h.ncard_commonNeighbors_eq_of_lt_degree u hbk
/-- When `b = k`, including `x = u` increases the `b`-count by `1`. -/
theorem IsDezaGraph.ncard_commonNeighbors_eq_b_of_eq (h : IsDezaGraph G v k b a) (hbk : b = k)
    (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = b}).ncard = commonNeighborMultiplicity G u b + 1 := by
  have hins : {x : V | (G.commonNeighbors u x).ncard = b} =
      insert u {x : V | x ≠ u ∧ (G.commonNeighbors u x).ncard = b} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    refine ⟨fun hxb ↦ (eq_or_ne x u).imp id (fun hne ↦ ⟨hne, hxb⟩), ?_⟩
    rintro (rfl | ⟨_, hxb⟩)
    · rw [ncard_commonNeighbors_self, h.regular x, hbk]
    · exact hxb
  have hnot : u ∉ {x : V | x ≠ u ∧ (G.commonNeighbors u x).ncard = b} := fun hu ↦ hu.1 rfl
  rw [commonNeighborMultiplicity_def, hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

end DezaGraphAPI

section Bridges

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- View `PaperLib.SimpleGraph.IsDezaGraph` as `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
theorem IsDezaGraph.isDezaGraphWith [DecidableRel G.Adj] {v k b a : ℕ}
    (h : IsDezaGraph G v k b a) : IsDezaGraphWith G v k b a := by convert h.1
/-- Promote `IsDezaGraphWith` with `a < b`, `b ≤ k`, `k < v` to `IsDezaGraph`. -/
theorem IsDezaGraphWith.isDezaGraph [DecidableRel G.Adj] {v k b a : ℕ}
    (h : IsDezaGraphWith G v k b a) (hab : a < b) (hbk : b ≤ k) (hkv : k < v) :
    IsDezaGraph G v k b a := by refine ⟨?_, hab, hbk, hkv⟩; convert h
/-- Equivalence between `IsDezaGraph` and `IsDezaGraphWith` under `a < b ≤ k < v`. -/
theorem isDezaGraph_iff_isDezaGraphWith [DecidableRel G.Adj] {v k b a : ℕ}
    (hab : a < b) (hbk : b ≤ k) (hkv : k < v) :
    IsDezaGraph G v k b a ↔ IsDezaGraphWith G v k b a :=
  ⟨fun h ↦ h.isDezaGraphWith, fun h ↦ h.isDezaGraph hab hbk hkv⟩
private lemma eq_min_or_max_left (x y : ℕ) : x = min x y ∨ x = max x y :=
  (le_total x y).imp (fun h ↦ (min_eq_left h).symm) (fun h ↦ (max_eq_left h).symm)
private lemma eq_min_or_max_right (x y : ℕ) : y = min x y ∨ y = max x y :=
  (le_total x y).elim (fun h ↦ Or.inr (max_eq_right h).symm) (fun h ↦ Or.inl (min_eq_right h).symm)
lemma IsSRGWith.lam_lt_degree [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) (hk : 1 ≤ k) (hv : 1 ≤ v) : lam < k := by
  have : Nonempty V := Fintype.card_pos_iff.mp (h.card.symm ▸ hv)
  exact PaperLib.SimpleGraph.IsSRGWith.lam_lt_k_of_pos h hk
lemma IsSRGWith.mu_le_degree [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) (hkv : k + 1 < v) : mu ≤ k := by
  classical
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; omega : 0 < Fintype.card V)
  have hcard : (insert x (G.neighborFinset x)).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree, h.regular x, Finset.card_univ, h.card]; exact hkv
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hle := G.card_commonNeighbors_le_degree_left x z
  rwa [h.of_not_adj (fun heq ↦ hz (by simp [heq]))
    (fun hadj ↦ hz (Finset.mem_insert_of_mem ((mem_neighborFinset G x z).mpr hadj))),
    h.regular x] at hle
/-- In a strongly regular graph with `1 ≤ k` and `k + 1 < v`, `max lam mu ≤ k` holds. -/
theorem IsSRGWith.max_le_degree [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) : max lam mu ≤ k :=
  max_le (le_of_lt (IsSRGWith.lam_lt_degree h hk (by omega))) (IsSRGWith.mu_le_degree h hkv)
/-- Unconditional bridge from strongly regular graphs to `PaperLib.SimpleGraph.IsDezaGraphWith`. -/
theorem IsSRGWith.isDezaGraphWith [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) :
    IsDezaGraphWith G v k (max lam mu) (min lam mu) where
  card := h.card
  a_le_b := min_le_max
  regular := h.regular
  commonNeighbors_eq_or x y hxy := by
    dsimp only
    by_cases hadj : G.Adj x y
    · rw [h.of_adj x y hadj]; exact (eq_min_or_max_left lam mu).symm
    · rw [h.of_not_adj hxy hadj]; exact (eq_min_or_max_right lam mu).symm
/-- Bridge from strongly regular graphs to Deza graphs. -/
theorem IsSRGWith.isDezaGraph [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) (hkv : k < v) (hne : lam ≠ mu) (hmax : max lam mu ≤ k) :
    IsDezaGraph G v k (max lam mu) (min lam mu) :=
  (IsSRGWith.isDezaGraphWith h).isDezaGraph (by omega) hmax hkv
/-- Automatic-bound bridge from strongly regular graphs with `1 ≤ k`, `k + 1 < v`, `lam ≠ mu`. -/
theorem IsSRGWith.isDezaGraph_of_one_le [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : G.IsSRGWith v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hne : lam ≠ mu) :
    IsDezaGraph G v k (max lam mu) (min lam mu) :=
  IsSRGWith.isDezaGraph h (by omega) hne (IsSRGWith.max_le_degree h hk hkv)
/-- Bridge from `IsDivisibleDesignGraphWith` to `PaperLib.SimpleGraph.IsDezaGraph`. -/
theorem IsDivisibleDesignGraphWith.isDezaGraph [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}
    (h : IsDivisibleDesignGraphWith G g v k lam₁ lam₂ m n)
    (hne : lam₁ ≠ lam₂) (hmax : max lam₁ lam₂ ≤ k) :
    IsDezaGraph G v k (max lam₁ lam₂) (min lam₁ lam₂) :=
  h.isDezaGraphWith.isDezaGraph (by omega) hmax (lt_trans (Nat.lt_succ_self k) h.K_add_one_lt_card)
/-- Every proper divisible design graph `IsProperDDG` is automatically a Deza graph. -/
theorem IsProperDDG.isDezaGraph [DecidableRel G.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : V → ι} {v k lam₁ lam₂ m n : ℕ} (h : IsProperDDG G g v k lam₁ lam₂ m n) :
    IsDezaGraph G v k (max lam₁ lam₂) (min lam₁ lam₂) := by
  have hddg := h.1.isDDGWith
  have hm := h.2.1; have hn := h.2.2.1
  exact h.1.isDezaGraph h.2.2.2
    (max_le (hddg.lam₁_le_degree (by omega) (by omega)) (hddg.lam₂_le_degree (by omega) (by omega)))
/-- Bridge from divisible design graphs to Deza graphs. -/
theorem IsDDGWith.isDezaGraph {ι : Type*} [Fintype ι] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}
    (h : IsDDGWith G g v k lam₁ lam₂ m n) (hkv : k < v) (hne : lam₁ ≠ lam₂)
    (hmax : max lam₁ lam₂ ≤ k) : IsDezaGraph G v k (max lam₁ lam₂) (min lam₁ lam₂) := by
  classical
  refine IsDezaGraphWith.isDezaGraph ?_ (by omega) hmax hkv
  exact
    { card := h.card_verts, a_le_b := min_le_max, regular := h.isRegularOfDegree
      commonNeighbors_eq_or := fun x y hxy ↦ by
        dsimp only; rw [card_commonNeighbors_eq_ncard]
        by_cases hg : g x = g y
        · rw [h.same_group hxy hg]; exact (eq_min_or_max_left lam₁ lam₂).symm
        · rw [h.diff_group hg]; exact (eq_min_or_max_right lam₁ lam₂).symm }
/-- Existential bridge from `PaperLib.SimpleGraph.IsDDG` to `PaperLib.SimpleGraph.IsDezaGraph`. -/
theorem IsDDG.isDezaGraph {v k lam₁ lam₂ m n : ℕ} (h : IsDDG G v k lam₁ lam₂ m n)
    (hkv : k < v) (hne : lam₁ ≠ lam₂) (hmax : max lam₁ lam₂ ≤ k) :
    IsDezaGraph G v k (max lam₁ lam₂) (min lam₁ lam₂) :=
  let ⟨_, hg⟩ := h; hg.isDezaGraph hkv hne hmax
/-- Every proper divisible design graph is automatically a Deza graph. -/
theorem IsProperDDGWith.isDezaGraph {ι : Type*} [Fintype ι] {g : V → ι} {v k lam₁ lam₂ m n : ℕ}
    (h : IsProperDDGWith G g v k lam₁ lam₂ m n) :
    IsDezaGraph G v k (max lam₁ lam₂) (min lam₁ lam₂) := by
  classical
  exact (isProperDDG_iff_isProperDDGWith.mpr h).isDezaGraph

end Bridges

/-! ### Section 4: Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Parity partition of `Fin 4` into antipodal pairs `{0, 2}` and `{1, 3}` for `cycleGraph 4`. -/
@[expose] def cycleFourPart (x : Fin 4) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.cycleFourPart`. -/
lemma cycleFourPart_def (x : Fin 4) :
    cycleFourPart x = ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl
@[simp, grind =] lemma cycleFourPart_apply (x : Fin 4) : (cycleFourPart x).val = x.val % 2 := rfl
/-- `cycleGraph 4` is a proper `(4, 2, 2, 0, 2, 2)` divisible design graph. -/
theorem isProperDDGWith_cycleGraph_four :
    IsProperDDGWith (cycleGraph 4) cycleFourPart 4 2 2 0 2 2 :=
  isProperDDG_iff_isProperDDGWith.mp
    ⟨isDivisibleDesignGraphWith_cycleGraph_four, by decide, by decide, by decide⟩
/-- `cycleGraph 4` is a `(4, 2, 2, 0, 2, 2)` divisible design graph. -/
theorem isDDG_cycleGraph_four : IsDDG (cycleGraph 4) 4 2 2 0 2 2 :=
  isProperDDGWith_cycleGraph_four.isDDG
/-- `cycleGraph 4` is a `(4, 2, 2, 0)` Deza graph (witnessing the `b = k` boundary). -/
theorem isDezaGraph_cycleGraph_four : IsDezaGraph (cycleGraph 4) 4 2 2 0 :=
  isDezaGraphWith_cycleGraph_four.isDezaGraph (by decide) (by decide) (by decide)
/-- In `cycleGraph 4`, every vertex has `commonNeighborMultiplicity u 2 = 1`. -/
theorem commonNeighborMultiplicity_cycleGraph_four_two (u : Fin 4) :
    commonNeighborMultiplicity (cycleGraph 4) u 2 = 1 := by
  rw [isDezaGraph_cycleGraph_four.commonNeighborMultiplicity_hi_eq u]
/-- In `cycleGraph 4`, including `x = u` increases the `b = 2` common-neighbor count to `2`. -/
theorem ncard_commonNeighbors_cycleGraph_four_two (u : Fin 4) :
    ({x : Fin 4 | ((cycleGraph 4).commonNeighbors u x).ncard = 2}).ncard = 2 := by
  rw [isDezaGraph_cycleGraph_four.ncard_commonNeighbors_eq_b_of_eq rfl u,
    commonNeighborMultiplicity_cycleGraph_four_two u]
/-- The neighborhood design of `cycleGraph 4` is a `(4, 2, 2, 0, 2, 2)` symmetric divisible
design. -/
theorem isSymmetricDivisibleDesign_neighborhoodBlock_cycleGraph_four :
    PaperLib.Configuration.IsSymmetricDivisibleDesign (Fin 4) (NeighborhoodBlock (cycleGraph 4))
      4 2 2 0 2 2 := isDDG_cycleGraph_four.isSymmetricDivisibleDesign_neighborhoodBlock
/-- Parity partition of `Fin 3 → Bool` into its two `4`-element bipartition classes. -/
@[expose] def hypercubeThreeParity (x : Fin 3 → Bool) : Fin 2 :=
  if xor (xor (x 0) (x 1)) (x 2) then 1 else 0
/-- Definitional unfolding of `PaperLib.SimpleGraph.hypercubeThreeParity`. -/
lemma hypercubeThreeParity_def (x : Fin 3 → Bool) :
    hypercubeThreeParity x = if xor (xor (x 0) (x 1)) (x 2) then 1 else 0 := rfl
@[simp, grind =] lemma hypercubeThreeParity_apply (x : Fin 3 → Bool) :
    hypercubeThreeParity x = if xor (xor (x 0) (x 1)) (x 2) then 1 else 0 := rfl
/-- Antipodal-pair partition of `Fin 3 → Bool` into `4` pairs `{x, !x}`. -/
@[expose] def hypercubeThreeAntipodal (x : Fin 3 → Bool) : Fin 4 :=
  ⟨(if x 0 != x 1 then 1 else 0) + (if x 0 != x 2 then 2 else 0), by
    cases x 0 != x 1 <;> cases x 0 != x 2 <;> decide⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.hypercubeThreeAntipodal`. -/
lemma hypercubeThreeAntipodal_def (x : Fin 3 → Bool) :
    hypercubeThreeAntipodal x =
      ⟨(if x 0 != x 1 then 1 else 0) + (if x 0 != x 2 then 2 else 0), by
        cases x 0 != x 1 <;> cases x 0 != x 2 <;> decide⟩ := rfl
@[simp, grind =] lemma hypercubeThreeAntipodal_apply (x : Fin 3 → Bool) :
    (hypercubeThreeAntipodal x).val =
      (if x 0 != x 1 then 1 else 0) + (if x 0 != x 2 then 2 else 0) := rfl

private def cube3Fin8Adj (a b : Fin 8) : Bool :=
  let d := a.val ^^^ b.val; d == 1 || d == 2 || d == 4
private def cube3Fin8 : SimpleGraph (Fin 8) where
  Adj a b := cube3Fin8Adj a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩
private instance : DecidableRel cube3Fin8.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (cube3Fin8Adj a b = true))
private def cube3Fin8Parity (a : Fin 8) : Fin 2 :=
  if xor (xor (a.val % 2 == 1) ((a.val / 2) % 2 == 1)) ((a.val / 4) % 2 == 1) then 1 else 0
private def cube3Fin8Antipodal (a : Fin 8) : Fin 4 :=
  let b0 := a.val % 2 == 1; let b1 := (a.val / 2) % 2 == 1; let b2 := (a.val / 4) % 2 == 1
  ⟨(if b0 != b1 then 1 else 0) + (if b0 != b2 then 2 else 0), by
    cases b0 != b1 <;> cases b0 != b2 <;> decide⟩
private def hypercubeThreeIsoFin8 : hypercubeGraph 3 ≃g cube3Fin8 where
  toFun x := ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩
  invFun n i := match i with
    | ⟨0, _⟩ => n.val % 2 == 1 | ⟨1, _⟩ => (n.val / 2) % 2 == 1 | ⟨2, _⟩ => (n.val / 4) % 2 == 1
  left_inv x := by
    funext i; generalize x 0 = b0; generalize x 1 = b1; generalize x 2 = b2
    fin_cases i <;> decide +revert
  right_inv n := by fin_cases n <;> decide
  map_rel_iff' {x y} := by
    change cube3Fin8Adj
        ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), _⟩
        ⟨(if y 0 then 1 else 0) + (if y 1 then 2 else 0) + (if y 2 then 4 else 0), _⟩ = true ↔
      (hypercubeGraph 3).Adj x y
    rw [hypercubeGraph_adj]
    have h1 : (∃ i : Fin 3, x i ≠ y i ∧ ∀ j : Fin 3, j ≠ i → x j = y j) ↔
        (x 0 ≠ y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) ∨ (x 0 = y 0 ∧ x 1 ≠ y 1 ∧ x 2 = y 2) ∨
          (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 ≠ y 2) :=
      ⟨fun ⟨i, hi, hj⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ by
        rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact ⟨0, h0, fun j hj ↦ by fin_cases j <;> simp_all⟩
        · exact ⟨1, h1, fun j hj ↦ by fin_cases j <;> simp_all⟩
        · exact ⟨2, h2, fun j hj ↦ by fin_cases j <;> simp_all⟩⟩
    rw [h1]
    generalize x 0 = x0; generalize x 1 = x1; generalize x 2 = x2
    generalize y 0 = y0; generalize y 1 = y1; generalize y 2 = y2
    decide +revert
private def complHypercubeThreeIsoFin8 : (hypercubeGraph 3)ᶜ ≃g cube3Fin8ᶜ where
  toEquiv := hypercubeThreeIsoFin8.toEquiv
  map_rel_iff' {x y} := by
    simp only [compl_adj, RelIso.coe_fn_toEquiv, hypercubeThreeIsoFin8.map_rel_iff,
      ne_eq, hypercubeThreeIsoFin8.injective.eq_iff]
private lemma hypercubeThreeParity_eq_comp :
    hypercubeThreeParity = cube3Fin8Parity ∘ hypercubeThreeIsoFin8 := by
  funext x; generalize x 0 = b0; generalize x 1 = b1; generalize x 2 = b2; decide +revert
private lemma hypercubeThreeAntipodal_eq_comp :
    hypercubeThreeAntipodal = cube3Fin8Antipodal ∘ hypercubeThreeIsoFin8 := by
  funext x; generalize x 0 = b0; generalize x 1 = b1; generalize x 2 = b2; decide +revert
private lemma not_isSRGWith_of_cube3_iso {G : SimpleGraph (Fin 3 → Bool)} {H : SimpleGraph (Fin 8)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (h03 : Fintype.card (H.commonNeighbors 0 3) = 2)
    (h07 : Fintype.card (H.commonNeighbors 0 7) = 0)
    (hsame : H.Adj 0 3 ↔ H.Adj 0 7) {v k lam mu : ℕ} :
    ¬ G.IsSRGWith v k lam mu := by
  intro hsrg
  have hcn : ∀ a b : Fin 8,
      (G.commonNeighbors (e.symm a) (e.symm b)).ncard = Fintype.card (H.commonNeighbors a b) :=
    fun a b ↦ by
      rw [← ncard_commonNeighbors_eq_of_iso e, e.apply_symm_apply, e.apply_symm_apply,
        ← card_commonNeighbors_eq_ncard]
  have h1 := (hcn 0 3).trans h03
  have h2 := (hcn 0 7).trans h07
  by_cases ha : H.Adj 0 3
  · have ha' := hsame.mp ha
    have := (card_commonNeighbors_eq_ncard G _ _).symm.trans
      (hsrg.of_adj _ _ (e.symm.map_rel_iff.mpr ha))
    have := (card_commonNeighbors_eq_ncard G _ _).symm.trans
      (hsrg.of_adj _ _ (e.symm.map_rel_iff.mpr ha'))
    omega
  · have ha' := mt hsame.mpr ha
    have := (card_commonNeighbors_eq_ncard G _ _).symm.trans
      (hsrg.of_not_adj (e.symm.injective.ne (by decide)) fun h ↦
        ha (e.symm.map_rel_iff.mp h))
    have := (card_commonNeighbors_eq_ncard G _ _).symm.trans
      (hsrg.of_not_adj (e.symm.injective.ne (by decide)) fun h ↦
        ha' (e.symm.map_rel_iff.mp h))
    omega
/-- The `3`-cube `hypercubeGraph 3` is a proper `(8, 3, 2, 0, 2, 4)` divisible design graph with
respect to `hypercubeThreeParity`. -/
theorem isProperDDGWith_hypercubeGraph_three :
    IsProperDDGWith (hypercubeGraph 3) hypercubeThreeParity 8 3 2 0 2 4 := by
  have h8 : IsDDGWith cube3Fin8 cube3Fin8Parity 8 3 2 0 2 4 :=
    (isDDGWith_iff_fintype (G := cube3Fin8) (g := cube3Fin8Parity)).mpr
      ⟨by decide, by decide, by decide, fun a ↦ by revert a; decide, by decide, by decide⟩
  rw [isProperDDGWith_iff, hypercubeThreeParity_eq_comp]
  exact ⟨(Iso.isDDGWith_comp_iff hypercubeThreeIsoFin8 cube3Fin8Parity).mp h8,
    by decide, by decide, by decide⟩
/-- The `3`-cube `hypercubeGraph 3` is an `(8, 3, 2, 0, 2, 4)` divisible design graph. -/
theorem isDDG_hypercubeGraph_three : IsDDG (hypercubeGraph 3) 8 3 2 0 2 4 :=
  isProperDDGWith_hypercubeGraph_three.isDDG
/-- The `3`-cube `hypercubeGraph 3` is an `(8, 3, 2, 0)` Deza graph. -/
theorem isDezaGraph_hypercubeGraph_three : IsDezaGraph (hypercubeGraph 3) 8 3 2 0 :=
  isProperDDGWith_hypercubeGraph_three.isDezaGraph
/-- The `3`-cube `hypercubeGraph 3` is not strongly regular for any parameters. -/
theorem not_isSRGWith_hypercubeGraph_three (v k lam mu : ℕ) :
    ¬ (hypercubeGraph 3).IsSRGWith v k lam mu :=
  not_isSRGWith_of_cube3_iso hypercubeThreeIsoFin8 (by decide) (by decide) (by decide)
/-- The complement `(hypercubeGraph 3)ᶜ` is a proper `(8, 4, 0, 2, 4, 2)` divisible design graph
with respect to `hypercubeThreeAntipodal`. -/
theorem isProperDDGWith_compl_hypercubeGraph_three :
    IsProperDDGWith (hypercubeGraph 3)ᶜ hypercubeThreeAntipodal 8 4 0 2 4 2 := by
  have h8 : IsDDGWith cube3Fin8ᶜ cube3Fin8Antipodal 8 4 0 2 4 2 :=
    (isDDGWith_iff_fintype (G := cube3Fin8ᶜ) (g := cube3Fin8Antipodal)).mpr
      ⟨by decide, by decide, by decide, fun a ↦ by revert a; decide, by decide, by decide⟩
  rw [isProperDDGWith_iff, hypercubeThreeAntipodal_eq_comp]
  exact ⟨(Iso.isDDGWith_comp_iff complHypercubeThreeIsoFin8 cube3Fin8Antipodal).mp h8,
    by decide, by decide, by decide⟩
/-- The complement `(hypercubeGraph 3)ᶜ` is an `(8, 4, 0, 2, 4, 2)` divisible design graph. -/
theorem isDDG_compl_hypercubeGraph_three : IsDDG (hypercubeGraph 3)ᶜ 8 4 0 2 4 2 :=
  isProperDDGWith_compl_hypercubeGraph_three.isDDG
/-- The complement `(hypercubeGraph 3)ᶜ` is an `(8, 4, 2, 0)` Deza graph. -/
theorem isDezaGraph_compl_hypercubeGraph_three : IsDezaGraph (hypercubeGraph 3)ᶜ 8 4 2 0 :=
  isProperDDGWith_compl_hypercubeGraph_three.isDezaGraph
/-- The complement `(hypercubeGraph 3)ᶜ` of the `3`-cube is connected. -/
theorem connected_compl_hypercubeGraph_three : (hypercubeGraph 3)ᶜ.Connected := by
  have htwo : ∀ a b : Fin 8, a = b ∨ cube3Fin8ᶜ.Adj a b ∨
      ∃ c : Fin 8, cube3Fin8ᶜ.Adj a c ∧ cube3Fin8ᶜ.Adj c b := by decide
  have hconn : cube3Fin8ᶜ.Connected := Connected.mk fun a b ↦ by
    rcases htwo a b with rfl | hab | ⟨c, hac, hcb⟩ <;>
      [exact Reachable.refl _; exact hab.reachable; exact hac.reachable.trans hcb.reachable]
  exact Connected.mk fun x y ↦
    (hconn (complHypercubeThreeIsoFin8 x) (complHypercubeThreeIsoFin8 y)).elim fun w ↦
      ⟨(w.map complHypercubeThreeIsoFin8.symm.toHom).copy
        (complHypercubeThreeIsoFin8.symm_apply_apply x)
        (complHypercubeThreeIsoFin8.symm_apply_apply y)⟩
/-- The complement `(hypercubeGraph 3)ᶜ` is not strongly regular for any parameters. -/
theorem not_isSRGWith_compl_hypercubeGraph_three (v k lam mu : ℕ) :
    ¬ (hypercubeGraph 3)ᶜ.IsSRGWith v k lam mu :=
  not_isSRGWith_of_cube3_iso complHypercubeThreeIsoFin8 (by decide) (by decide) (by decide)
/-- The complete graph `⊤` on `Fin 3` is an improper `(3, 2, 1, 1, 1, 3)` divisible design graph. -/
theorem isImproperDDGWith_top_fin_three :
    IsImproperDDGWith (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 1)) 3 2 1 1 1 3 :=
  ⟨(isDDGWith_iff_fintype (G := (⊤ : SimpleGraph (Fin 3)))
    (g := fun _ : Fin 3 ↦ (0 : Fin 1))).mpr
    ⟨by decide, by decide, by decide, fun x ↦ by revert x; decide, by decide, by decide⟩,
    Or.inl (le_refl 1)⟩
/-- `pathGraph 3` is not a divisible design graph for any parameters. -/
theorem not_isDDG_pathGraph_three (v k lam₁ lam₂ m n : ℕ) :
    ¬ IsDDG (pathGraph 3) v k lam₁ lam₂ m n := by
  rintro ⟨g, hg⟩
  have h0 := hg.isRegularOfDegree 0; have h1 := hg.isRegularOfDegree 1
  have : (pathGraph 3).degree (0 : Fin 3) ≠ (pathGraph 3).degree (1 : Fin 3) := by decide
  omega
/-- `pathGraph 3` is not a Deza graph for any parameters. -/
theorem not_isDezaGraph_pathGraph_three (v k b a : ℕ) : ¬ IsDezaGraph (pathGraph 3) v k b a := by
  intro h
  have h0 := h.isRegularOfDegree 0; have h1 := h.isRegularOfDegree 1
  have : (pathGraph 3).degree (0 : Fin 3) ≠ (pathGraph 3).degree (1 : Fin 3) := by decide
  omega
/-- The neighborhood design of `pathGraph 3` is not a divisible design for any parameters. -/
theorem not_isDivisibleDesign_neighborhoodBlock_pathGraph_three (v k lam₁ lam₂ m n : ℕ) :
    ¬ PaperLib.Configuration.IsDivisibleDesign (Fin 3) (NeighborhoodBlock (pathGraph 3))
        v k lam₁ lam₂ m n := fun ⟨g, hg⟩ ↦
  not_isDDG_pathGraph_three v k lam₁ lam₂ m n
    ⟨g, isDDGWith_iff_isDivisibleDesignWith_neighborhoodBlock.mpr hg⟩
/-- The neighborhood design of `pathGraph 3` is not a symmetric divisible design. -/
theorem not_isSymmetricDivisibleDesign_neighborhoodBlock_pathGraph_three (v k lam₁ lam₂ m n : ℕ) :
    ¬ PaperLib.Configuration.IsSymmetricDivisibleDesign (Fin 3) (NeighborhoodBlock (pathGraph 3))
        v k lam₁ lam₂ m n := fun h ↦
  not_isDivisibleDesign_neighborhoodBlock_pathGraph_three v k lam₁ lam₂ m n h.isDivisibleDesign

end Witnesses
end PaperLib.SimpleGraph
