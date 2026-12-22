module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.DualGraph.Clutching
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.DualGraph.Cutting
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.DualGraph.Forget

/-!
# Virtual Dimension Calculus, Nodal Boundary Defects, and Genus-Zero Descendants

This module formalizes the expected and dual-graph virtual dimension calculus of prestable maps in
Gromov--Witten theory, exact boundary codimension defect identities across clutching, self-gluing,
partial normalization, marked-point forgetting, and map-aware stabilization, Calabi--Yau threefold
rigidity, and Witten's genus-zero string, dilaton, and multinomial theorems for gravitational
$\psi$-class descendant correlators on $\overline{\mathcal{M}}_{0,n}$, following:

1. **Expected and graph virtual dimensions**:
   `PaperLib.AlgebraicGeometry.expectedVirtualDim`,
   `PaperLib.DualGraph.DegreeDecoration.virtualDim`,
   `PaperLib.DualGraph.DegreeDecoration.reindex`, and
   `PaperLib.AlgebraicGeometry.IsCalabiYauThreeIndex`.
2. **Boundary defect laws, stabilization invariance, and Calabi--Yau rigidity
**:
   point target and two-way Calabi--Yau characterizations, external clutching and self-clutching
   diagonal defects, partial normalization Euler-characteristic and cutting identities, forgetful
   shift, map-aware stabilization invariance, and `[Nontrivial]` two-vertex witnesses.
3. **Genus-zero gravitational descendant correlators (
 )**:
   `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator`, selection rule, bijection invariance,
   three-point normalization, Witten's string and dilaton equations, polymorphic and `Fin n`
   uniqueness from the string equation, and concrete evaluations on `Fin 3`, `Fin 4`, `Fin 5`, and
   `Fin 6`.

## Main declarations

* `PaperLib.AlgebraicGeometry.expectedVirtualDim`,
  `PaperLib.AlgebraicGeometry.IsCalabiYauThreeIndex`,
  `PaperLib.AlgebraicGeometry.forall_expectedVirtualDim_eq_zero_iff`
* `PaperLib.DualGraph.DegreeDecoration.virtualDim`,
  `PaperLib.DualGraph.DegreeDecoration.reindex`,
  `PaperLib.DualGraph.DegreeDecoration.forall_virtualDim_eq_card_iff`,
  `PaperLib.DualGraph.DegreeDecoration.virtualDim_clutch_add`,
  `PaperLib.DualGraph.DegreeDecoration.virtualDim_selfClutch_add`
* `PaperLib.DualGraph.sum_one_sub_arithmeticGenus_cutComponent`,
  `PaperLib.DualGraph.DegreeDecoration.sum_virtualDim_cutComponent`,
  `PaperLib.DualGraph.DegreeDecoration.virtualDim_forgetMarking`,
  `PaperLib.DualGraph.DegreeDecoration.StabilizationStep.virtualDim_eq`,
  `PaperLib.DualGraph.DegreeDecoration.virtualDim_eq_of_reflTransGen_stabilizationStep`,
  `PaperLib.DualGraph.singleVertex`, `PaperLib.DualGraph.twoVertexTree`,
  `PaperLib.DualGraph.twoVertexLineDecoration`
* `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator`,
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator_pos_iff`,
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator_comp_equiv`,
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator_of_card_eq_three`,
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator_string`,
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator_dilaton`,
  `PaperLib.AlgebraicGeometry.eq_cast_genusZeroPsiCorrelator_of_string`,
  `PaperLib.AlgebraicGeometry.eq_cast_genusZeroPsiCorrelator_fin_of_string`
-/

public section

open Finset
open scoped Nat

namespace PaperLib.AlgebraicGeometry

/-! ### Expected virtual dimension and Calabi–Yau threefold indices -/

section ExpectedVirtualDim

/-- The expected virtual dimension `(1 - g) * (d - 3) + c + n` of `n`-pointed genus-`g` stable maps
to a smooth projective variety of dimension `d` with anticanonical pairing `c = -K_X · β`. -/
@[expose] def expectedVirtualDim (d g n c : ℤ) : ℤ := (1 - g) * (d - 3) + c + n

/-- Definitional unfolding of `expectedVirtualDim d g n c`. -/
lemma expectedVirtualDim_def (d g n c : ℤ) :
    expectedVirtualDim d g n c = (1 - g) * (d - 3) + c + n := rfl

/-- At target dimension `d = 0` and `c = 0`, the expected virtual dimension is `3g - 3 + n`. -/
@[simp, grind =]
theorem expectedVirtualDim_zero_target (g n : ℤ) :
    expectedVirtualDim 0 g n 0 = 3 * g - 3 + n := by rw [expectedVirtualDim_def]; ring

/-- With zero markings (`n = 0`), `expectedVirtualDim d g 0 c = (1 - g) * (d - 3) + c`. -/
@[grind =]
theorem expectedVirtualDim_zero_markings (d g c : ℤ) :
    expectedVirtualDim d g 0 c = (1 - g) * (d - 3) + c := by rw [expectedVirtualDim_def, add_zero]

/-- With zero anticanonical pairing (`c = 0`),
`expectedVirtualDim d g n 0 = (1 - g) * (d - 3) + n`. -/
@[grind =]
theorem expectedVirtualDim_zero_pairing (d g n : ℤ) :
    expectedVirtualDim d g n 0 = (1 - g) * (d - 3) + n := by rw [expectedVirtualDim_def, add_zero]

/-- In genus zero (`g = 0`), the expected virtual dimension equals `d - 3 + c + n`. -/
@[simp, grind =]
theorem expectedVirtualDim_genus_zero (d n c : ℤ) :
    expectedVirtualDim d 0 n c = d - 3 + c + n := by rw [expectedVirtualDim_def]; ring

/-- In genus one (`g = 1`), the expected virtual dimension equals `c + n`. -/
@[simp, grind =]
theorem expectedVirtualDim_genus_one (d n c : ℤ) :
    expectedVirtualDim d 1 n c = c + n := by rw [expectedVirtualDim_def]; ring

/-- On a target of dimension `d = 3`, the expected virtual dimension equals `c + n`. -/
@[simp, grind =]
theorem expectedVirtualDim_target_three (g n c : ℤ) :
    expectedVirtualDim 3 g n c = c + n := by rw [expectedVirtualDim_def]; ring

/-- On a Calabi--Yau threefold (`d = 3` and `c = 0`), the expected virtual dimension equals `n`. -/
@[grind =]
theorem expectedVirtualDim_three_zero (g n : ℤ) :
    expectedVirtualDim 3 g n 0 = n := by rw [expectedVirtualDim_def]; ring

/-- Adding `n₂` markings shifts the expected virtual dimension by `n₂`. -/
theorem expectedVirtualDim_add_markings (d g n₁ n₂ c : ℤ) :
    expectedVirtualDim d g (n₁ + n₂) c = expectedVirtualDim d g n₁ c + n₂ := by
  rw [expectedVirtualDim_def, expectedVirtualDim_def]; ring

/-- Subtracting `n₂` markings shifts the expected virtual dimension by `-n₂`. -/
theorem expectedVirtualDim_sub_markings (d g n₁ n₂ c : ℤ) :
    expectedVirtualDim d g (n₁ - n₂) c = expectedVirtualDim d g n₁ c - n₂ := by
  rw [expectedVirtualDim_def, expectedVirtualDim_def]; ring

/-- Adding `c₂` to the anticanonical pairing shifts the expected virtual dimension by `c₂`. -/
theorem expectedVirtualDim_add_pairing (d g n c₁ c₂ : ℤ) :
    expectedVirtualDim d g n (c₁ + c₂) = expectedVirtualDim d g n c₁ + c₂ := by
  rw [expectedVirtualDim_def, expectedVirtualDim_def]; ring

/-- External clutching arithmetic identity for expected virtual dimensions. -/
theorem expectedVirtualDim_clutch_identity (d g₁ g₂ n₁ n₂ c₁ c₂ : ℤ) :
    expectedVirtualDim d (g₁ + g₂) (n₁ + n₂) (c₁ + c₂) + (d - 1) =
      expectedVirtualDim d g₁ (n₁ + 1) c₁ + expectedVirtualDim d g₂ (n₂ + 1) c₂ := by
  simp only [expectedVirtualDim_def]; ring

/-- Self-clutching arithmetic identity for expected virtual dimensions. -/
theorem expectedVirtualDim_selfClutch_identity (d g n c : ℤ) :
    expectedVirtualDim d (g + 1) n c + (d - 1) = expectedVirtualDim d g (n + 2) c := by
  simp only [expectedVirtualDim_def]; ring

/-- Numerical Calabi--Yau threefold index condition on `(d, r) ∈ ℤ × ℤ`: `d = 3 ∧ r = 0`. -/
@[expose] def IsCalabiYauThreeIndex (d r : ℤ) : Prop := d = 3 ∧ r = 0

/-- Characterization of `IsCalabiYauThreeIndex d r` as `d = 3 ∧ r = 0`. -/
@[grind =]
theorem isCalabiYauThreeIndex_iff (d r : ℤ) :
    IsCalabiYauThreeIndex d r ↔ d = 3 ∧ r = 0 := Iff.rfl

/-- First projection of `IsCalabiYauThreeIndex`: `d = 3`. -/
theorem IsCalabiYauThreeIndex.dim_eq {d r : ℤ} (h : IsCalabiYauThreeIndex d r) : d = 3 := h.1

/-- Second projection of `IsCalabiYauThreeIndex`: `r = 0`. -/
theorem IsCalabiYauThreeIndex.index_eq {d r : ℤ} (h : IsCalabiYauThreeIndex d r) : r = 0 := h.2

/-- Whenever `(d, r)` is a Calabi--Yau threefold index, `expectedVirtualDim d g n (r * k) = n`. -/
theorem IsCalabiYauThreeIndex.expectedVirtualDim_eq {d r : ℤ} (h : IsCalabiYauThreeIndex d r)
    (g n k : ℤ) : expectedVirtualDim d g n (r * k) = n := by rcases h with ⟨rfl, rfl⟩; simp

/-- Positive witness: `(3, 0)` satisfies `IsCalabiYauThreeIndex`. -/
theorem isCalabiYauThreeIndex_three_zero : IsCalabiYauThreeIndex 3 0 := ⟨rfl, rfl⟩

/-- Negative witness: the `ℙ²` index `(2, 3)` violates `IsCalabiYauThreeIndex`. -/
theorem not_isCalabiYauThreeIndex_two_three : ¬ IsCalabiYauThreeIndex 2 3 := by
  simp [isCalabiYauThreeIndex_iff]

/-- Non-vacuity and non-tautology witness for `IsCalabiYauThreeIndex` on `ℤ × ℤ`. -/
theorem exists_isCalabiYauThreeIndex_and_not :
    (∃ p : ℤ × ℤ, IsCalabiYauThreeIndex p.1 p.2) ∧
      (∃ q : ℤ × ℤ, ¬ IsCalabiYauThreeIndex q.1 q.2) :=
  ⟨⟨(3, 0), isCalabiYauThreeIndex_three_zero⟩, ⟨(2, 3), not_isCalabiYauThreeIndex_two_three⟩⟩

/-- **Sharp Calabi--Yau threefold rigidity for unpointed expected virtual dimension**:
`expectedVirtualDim d g 0 (r * k) = 0` holds for all `g, k : ℤ` iff `(d, r) = (3, 0)`. -/
theorem forall_expectedVirtualDim_eq_zero_iff {d r : ℤ} :
    (∀ g k : ℤ, expectedVirtualDim d g 0 (r * k) = 0) ↔ IsCalabiYauThreeIndex d r := by
  refine ⟨fun h ↦ ?_, fun h g k ↦ h.expectedVirtualDim_eq g 0 k⟩
  have h00 := h 0 0; have h11 := h 1 1
  simp only [expectedVirtualDim_def] at h00 h11
  exact ⟨by omega, by omega⟩

/-- **Sharp Calabi--Yau threefold rigidity for pointed expected virtual dimension**:
`expectedVirtualDim d g n (r * k) = n` holds for all `g, n, k : ℤ` iff `(d, r) = (3, 0)`. -/
theorem forall_expectedVirtualDim_eq_markings_iff {d r : ℤ} :
    (∀ g n k : ℤ, expectedVirtualDim d g n (r * k) = n) ↔ IsCalabiYauThreeIndex d r :=
  ⟨fun h ↦ forall_expectedVirtualDim_eq_zero_iff.mp fun g k ↦ h g 0 k,
    fun h g n k ↦ h.expectedVirtualDim_eq g n k⟩

end ExpectedVirtualDim

end PaperLib.AlgebraicGeometry

namespace PaperLib.DualGraph

open TauCeti (DualGraph)
open TauCeti.DualGraph

/-! ### Graph virtual dimension, nodal boundary defects, and stabilization invariance -/

universe u u₁ u₂ v w

/-- Fiberwise marking count for partial normalization: the markings carried by all connected pieces
`G.cutComponent S x` partition `ι ⊕ (S × Fin 2)`, summing to `Fintype.card ι + 2 * S.card`. -/
theorem sum_card_cutMarking_fiber {ι : Type v} [Fintype ι] (G : DualGraph.{u} ι)
    (S : Finset G.Edge) :
    ∑ x : (G.smoothing Sᶜ).Vertex,
        Fintype.card {i : ι ⊕ (S × Fin 2) // G.smoothingVertex Sᶜ (G.cutMarking S i) = x} =
      Fintype.card ι + 2 * S.card := by
  rw [← Fintype.card_sigma, Fintype.card_congr
    (Equiv.sigmaFiberEquiv fun i ↦ G.smoothingVertex Sᶜ (G.cutMarking S i)),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]; ring

/-- **Holomorphic Euler-characteristic partial normalization identity**: cutting a dual graph `G`
along any subset `S` of edges shifts the sum of `1 - g(G_x)` across the connected pieces
`x : (G.smoothing Sᶜ).Vertex` by `S.card`. -/
theorem sum_one_sub_arithmeticGenus_cutComponent {ι : Type v} [Finite ι] (G : DualGraph.{u} ι)
    (S : Finset G.Edge) :
    ∑ x : (G.smoothing Sᶜ).Vertex, (1 - ((G.cutComponent S x).arithmeticGenus : ℤ)) =
      (1 - (G.arithmeticGenus : ℤ)) + S.card := by
  have := Fintype.ofFinite ι
  open TauCeti.DualGraph.DegreeDecoration in
  have hcut :=
    sum_two_mul_arithmeticGenus_sub_two_add_card_add_three_mul_totalDegree_cutComponent (G := G) S 0
  simp only [TauCeti.DualGraph.DegreeDecoration.cutComponent_zero,
    TauCeti.DualGraph.DegreeDecoration.totalDegree_zero, Nat.cast_zero, mul_zero, add_zero] at hcut
  have hcard :
      ∑ x : (G.smoothing Sᶜ).Vertex,
        (Fintype.card {i : ι ⊕ (S × Fin 2) // G.smoothingVertex Sᶜ (G.cutMarking S i) = x} : ℤ) =
      (Fintype.card ι : ℤ) + 2 * S.card := by exact_mod_cast sum_card_cutMarking_fiber G S
  have htwo :
      ∑ x : (G.smoothing Sᶜ).Vertex, (2 * ((G.cutComponent S x).arithmeticGenus : ℤ) - 2) =
        -2 * ∑ x : (G.smoothing Sᶜ).Vertex, (1 - ((G.cutComponent S x).arithmeticGenus : ℤ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Finset.sum_add_distrib, hcard, htwo] at hcut; omega

/-- Single-vertex dual graph of genus `g` on marking index type `ι`, representing a smooth curve of
genus `g` with all markings lying on its unique irreducible component. -/
@[expose] def singleVertex {ι : Type v} (g : ℕ) : DualGraph.{0} ι where
  Vertex := Fin 1
  Edge := Empty
  endpoint := Empty.elim
  genus _ := g
  marking _ := 0
  connected v w := by
    have hv : v = 0 := Subsingleton.elim v 0
    have hw : w = 0 := Subsingleton.elim w 0
    subst hv hw; exact .refl

/-- `singleVertex g` has a single vertex (`Fintype.card = 1`). -/
theorem card_vertex_singleVertex {ι : Type v} (g : ℕ) :
    Fintype.card (singleVertex (ι := ι) g).Vertex = 1 := Fintype.card_fin 1

/-- `singleVertex g` has no edges, so its first Betti number is `0`. -/
@[simp, grind =]
theorem firstBetti_singleVertex {ι : Type v} (g : ℕ) :
    (singleVertex (ι := ι) g).firstBetti = 0 := by
  have h := (singleVertex (ι := ι) g).firstBetti_add_card_vertex
  have hedge : Fintype.card (singleVertex (ι := ι) g).Edge = 0 := Fintype.card_empty
  rw [card_vertex_singleVertex] at h; omega

/-- The arithmetic genus of `singleVertex g` equals `g`. -/
@[simp, grind =]
theorem arithmeticGenus_singleVertex {ι : Type v} (g : ℕ) :
    (singleVertex (ι := ι) g).arithmeticGenus = g := by
  rw [arithmeticGenus_def, firstBetti_singleVertex, add_zero]
  change ∑ _ : Fin 1, g = g; simp

/-- Every vertex of `singleVertex g` has edge valence `0`. -/
@[simp, grind =]
theorem valence_singleVertex {ι : Type v} (g : ℕ) (v : (singleVertex (ι := ι) g).Vertex) :
    (singleVertex (ι := ι) g).valence v = 0 :=
  (singleVertex (ι := ι) g).valence_eq_zero_iff.mpr fun e ↦ e.elim

/-- The unique vertex of `singleVertex g` carries all `Fintype.card ι` markings. -/
@[simp, grind =]
theorem numMarkings_singleVertex {ι : Type v} [Fintype ι] (g : ℕ)
    (v : (singleVertex (ι := ι) g).Vertex) :
    (singleVertex (ι := ι) g).numMarkings v = Fintype.card ι := by
  rw [numMarkings_def]; cases Fin.eq_zero v
  change (Finset.univ.filter fun _ : ι ↦ (0 : Fin 1) = (0 : Fin 1)).card = Fintype.card ι; simp

/-- The log-canonical degree on `singleVertex g` equals `2 * g - 2 + Fintype.card ι`. -/
@[simp, grind =]
theorem logCanonicalDegree_singleVertex {ι : Type v} [Fintype ι] (g : ℕ)
    (v : (singleVertex (ι := ι) g).Vertex) :
    (singleVertex (ι := ι) g).logCanonicalDegree v = 2 * (g : ℤ) - 2 + Fintype.card ι := by
  rw [logCanonicalDegree_def, valence_singleVertex, numMarkings_singleVertex]
  have hg : (singleVertex (ι := ι) g).genus v = g := rfl
  rw [hg]; simp

namespace DegreeDecoration

open TauCeti.DualGraph.DegreeDecoration

section BasicAPI

variable {ι : Type v} {κ : Type w} {G : DualGraph.{u} ι}

/-- Transport a degree decoration along a marking reindexing map `e : κ → ι`. -/
@[expose] def reindex (e : κ → ι) (D : G.DegreeDecoration) : (G.reindex e).DegreeDecoration :=
  ⟨D.componentDegree⟩

/-- Definitional unfolding of `DegreeDecoration.reindex`. -/
lemma reindex_def (e : κ → ι) (D : G.DegreeDecoration) : reindex e D = ⟨D.componentDegree⟩ := rfl

/-- Reindexing markings preserves the component degree at every vertex. -/
@[simp, grind =]
lemma componentDegree_reindex (e : κ → ι) (D : G.DegreeDecoration) (v : G.Vertex) :
    (reindex e D).componentDegree v = D.componentDegree v := rfl

/-- Reindexing a degree decoration along `id` is the identity. -/
@[simp, grind =]
theorem reindex_id (D : G.DegreeDecoration) : reindex id D = D := rfl

/-- Reindexing the zero degree decoration gives `0`. -/
@[simp, grind =]
theorem reindex_zero (e : κ → ι) : reindex e (0 : G.DegreeDecoration) = 0 :=
  TauCeti.DualGraph.DegreeDecoration.ext rfl

/-- Reindexing a degree decoration distributes over addition. -/
@[simp, grind =]
theorem reindex_add (e : κ → ι) (D D' : G.DegreeDecoration) :
    reindex e (D + D') = reindex e D + reindex e D' := TauCeti.DualGraph.DegreeDecoration.ext rfl

/-- Reindexing a degree decoration commutes with `ℕ`-scalar multiplication. -/
@[simp, grind =]
theorem reindex_smul (e : κ → ι) (m : ℕ) (D : G.DegreeDecoration) :
    reindex e (m • D) = m • reindex e D := TauCeti.DualGraph.DegreeDecoration.ext rfl

/-- Reindexing markings preserves the total degree of a decoration. -/
@[simp, grind =]
theorem totalDegree_reindex (e : κ → ι) (D : G.DegreeDecoration) :
    (reindex e D).totalDegree = D.totalDegree := by simp [totalDegree_def]

/-- Reindexing markings along a bijection `e : κ ≃ ι` preserves map stability. -/
@[simp, grind =]
theorem isStable_reindex_equiv_iff [Fintype ι] [Fintype κ] (e : κ ≃ ι) (D : G.DegreeDecoration) :
    (reindex e D).IsStable ↔ D.IsStable := by
  simp [TauCeti.DualGraph.DegreeDecoration.isStable_iff, logCanonicalDegree_reindex_equiv]

/-- The **graph virtual dimension** `(1 - g(G)) * (d - 3) + r * deg(D) + |ι|` of `(G, D)` at target
dimension `d : ℤ` and anticanonical index `r : ℤ`. -/
@[expose] def virtualDim [Fintype ι] (D : G.DegreeDecoration) (d r : ℤ) : ℤ :=
  PaperLib.AlgebraicGeometry.expectedVirtualDim d G.arithmeticGenus (Fintype.card ι)
    (r * D.totalDegree)

/-- Definitional unfolding of `DegreeDecoration.virtualDim`. -/
lemma virtualDim_def [Fintype ι] (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D d r =
      (1 - (G.arithmeticGenus : ℤ)) * (d - 3) + r * D.totalDegree + Fintype.card ι := rfl

/-- `virtualDim D d r` equals `expectedVirtualDim d G.arithmeticGenus |ι| (r * D.totalDegree)`. -/
theorem virtualDim_eq_expectedVirtualDim [Fintype ι] (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D d r =
      PaperLib.AlgebraicGeometry.expectedVirtualDim d G.arithmeticGenus (Fintype.card ι)
        (r * D.totalDegree) := rfl

/-- For the zero decoration (constant maps), `virtualDim` equals `(1 - g(G)) * (d - 3) + |ι|`. -/
@[grind =]
theorem virtualDim_zero [Fintype ι] (d r : ℤ) :
    virtualDim (0 : G.DegreeDecoration) d r =
      (1 - (G.arithmeticGenus : ℤ)) * (d - 3) + Fintype.card ι := by simp [virtualDim_def]

/-- When `r = 0`, `virtualDim` is independent of `D`. -/
@[grind =]
theorem virtualDim_zero_right [Fintype ι] (D : G.DegreeDecoration) (d : ℤ) :
    virtualDim D d 0 = (1 - (G.arithmeticGenus : ℤ)) * (d - 3) + Fintype.card ι := by
  simp [virtualDim_def]

/-- At target dimension `d = 0` and `r = 0`, `virtualDim` equals `3 * g(G) - 3 + |ι|`. -/
@[simp, grind =]
theorem virtualDim_zero_target [Fintype ι] (D : G.DegreeDecoration) :
    virtualDim D 0 0 = 3 * (G.arithmeticGenus : ℤ) - 3 + Fintype.card ι := by
  rw [virtualDim_eq_expectedVirtualDim, zero_mul,
    PaperLib.AlgebraicGeometry.expectedVirtualDim_zero_target]

/-- On a Calabi--Yau threefold (`d = 3`, `r = 0`), the graph virtual dimension equals `|ι|`. -/
@[grind =]
theorem virtualDim_three_zero [Fintype ι] (D : G.DegreeDecoration) :
    virtualDim D 3 0 = Fintype.card ι := by
  rw [virtualDim_eq_expectedVirtualDim, zero_mul,
    PaperLib.AlgebraicGeometry.expectedVirtualDim_three_zero]

/-- On an unpointed degree-decorated dual graph (`[IsEmpty ι]`), `virtualDim D 3 0 = 0`. -/
theorem virtualDim_three_zero_of_isEmpty [Fintype ι] [IsEmpty ι] (D : G.DegreeDecoration) :
    virtualDim D 3 0 = 0 := by simp [virtualDim_three_zero]

/-- Whenever `IsCalabiYauThreeIndex d r` holds, `virtualDim D d r = Fintype.card ι`. -/
theorem virtualDim_of_isCalabiYauThreeIndex [Fintype ι] (D : G.DegreeDecoration) {d r : ℤ}
    (h : PaperLib.AlgebraicGeometry.IsCalabiYauThreeIndex d r) :
    virtualDim D d r = Fintype.card ι := by rcases h with ⟨rfl, rfl⟩; exact virtualDim_three_zero D

/-- Adding a degree decoration `D'` shifts `virtualDim` by `r * D'.totalDegree`. -/
theorem virtualDim_add [Fintype ι] (D D' : G.DegreeDecoration) (d r : ℤ) :
    virtualDim (D + D') d r = virtualDim D d r + r * D'.totalDegree := by
  simp only [virtualDim_def, totalDegree_add, Nat.cast_add]; ring

/-- Scaling a degree decoration by `m : ℕ` multiplies the anticanonical pairing term by `m`. -/
theorem virtualDim_smul [Fintype ι] (m : ℕ) (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim (m • D) d r =
      (1 - (G.arithmeticGenus : ℤ)) * (d - 3) + m * (r * D.totalDegree) + Fintype.card ι := by
  simp only [virtualDim_def, totalDegree_smul, Nat.cast_mul]; ring

/-- Reindexing the markings along a bijection `e : κ ≃ ι` preserves the graph virtual dimension. -/
@[simp, grind =]
theorem virtualDim_reindex_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι) (D : G.DegreeDecoration)
    (d r : ℤ) : virtualDim (reindex e D) d r = virtualDim D d r := by
  simp [virtualDim_def, Fintype.card_congr e]

/-- An isomorphism of dual graphs preserving component degrees preserves `virtualDim`. -/
theorem virtualDim_eq_of_iso [Fintype ι] {H : DualGraph.{u₁} ι} {D : G.DegreeDecoration}
    {E : H.DegreeDecoration} (f : G.Iso H)
    (hdeg : ∀ v, E.componentDegree (f.vertexEquiv v) = D.componentDegree v) (d r : ℤ) :
    virtualDim E d r = virtualDim D d r := by
  have htot : E.totalDegree = D.totalDegree := by
    rw [totalDegree_def, totalDegree_def, ← f.vertexEquiv.sum_comp E.componentDegree]
    exact Finset.sum_congr rfl fun v _ ↦ hdeg v
  rw [virtualDim_def, virtualDim_def, f.symm.arithmeticGenus_eq, htot]

end BasicAPI

section CalabiYauRigidity

private lemma totalDegree_singleVertex_const {ι : Type v} (g deg : ℕ) :
    (⟨fun _ ↦ deg⟩ : (singleVertex (ι := ι) g).DegreeDecoration).totalDegree = deg := by
  rw [totalDegree_def]; change ∑ _ : Fin 1, deg = deg; simp

/-- **Graph-level Calabi--Yau threefold characterization (unpointed)**: `virtualDim D d r = 0` holds
for every unpointed degree-decorated dual graph `(G, D)` on `Empty` iff `(d, r) = (3, 0)`. -/
theorem forall_virtualDim_isEmpty_eq_zero_iff {d r : ℤ} :
    (∀ (G : DualGraph.{0} Empty) (D : G.DegreeDecoration), virtualDim D d r = 0) ↔
      PaperLib.AlgebraicGeometry.IsCalabiYauThreeIndex d r := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := h (singleVertex 0) 0; have h1 := h (singleVertex 1) ⟨fun _ ↦ 1⟩
    rw [virtualDim_zero, arithmeticGenus_singleVertex, Fintype.card_eq_zero] at h0
    rw [virtualDim_def, arithmeticGenus_singleVertex, totalDegree_singleVertex_const,
      Fintype.card_eq_zero] at h1
    simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩ G D; exact virtualDim_three_zero_of_isEmpty D

/-- **Graph-level Calabi--Yau threefold characterization (pointed)**: `virtualDim D d r` equals
`Fintype.card ι` for every finite marking set `ι` and every degree-decorated dual graph `(G, D)`
if and only if `(d, r) = (3, 0)`. -/
theorem forall_virtualDim_eq_card_iff {d r : ℤ} :
    (∀ {ι : Type} [Fintype ι] (G : DualGraph.{0} ι) (D : G.DegreeDecoration),
        virtualDim D d r = Fintype.card ι) ↔
      PaperLib.AlgebraicGeometry.IsCalabiYauThreeIndex d r :=
  ⟨fun h ↦ forall_virtualDim_isEmpty_eq_zero_iff.mp fun G D ↦ by simpa using h (ι := Empty) G D,
    fun h _ _ _ D ↦ virtualDim_of_isCalabiYauThreeIndex D h⟩

end CalabiYauRigidity

section BoundaryDefects

/-- **External clutching diagonal defect**: gluing `(G₁, D₁)` on `Option ι` and `(G₂, D₂)` on
`Option κ` along their `none` markings satisfies
`virtualDim (D₁.clutch D₂) d r + (d - 1) = virtualDim D₁ d r + virtualDim D₂ d r`. -/
theorem virtualDim_clutch_add {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    {G₁ : DualGraph.{u₁} (Option ι)} {G₂ : DualGraph.{u₂} (Option κ)}
    (D₁ : G₁.DegreeDecoration) (D₂ : G₂.DegreeDecoration) (d r : ℤ) :
    virtualDim (D₁.clutch D₂) d r + (d - 1) = virtualDim D₁ d r + virtualDim D₂ d r := by
  simp only [virtualDim_def, arithmeticGenus_clutch, totalDegree_clutch, Fintype.card_sum,
    Fintype.card_option, Nat.cast_add, Nat.cast_one]; ring

/-- Equivalent codimension decomposition of the external clutching defect: `-1` for the boundary
node parameter and `+d` for the diagonal matching condition in `X × X`. -/
theorem virtualDim_clutch_sub_one_add {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    {G₁ : DualGraph.{u₁} (Option ι)} {G₂ : DualGraph.{u₂} (Option κ)}
    (D₁ : G₁.DegreeDecoration) (D₂ : G₂.DegreeDecoration) (d r : ℤ) :
    (virtualDim (D₁.clutch D₂) d r - 1) + d = virtualDim D₁ d r + virtualDim D₂ d r := by
  have h := virtualDim_clutch_add D₁ D₂ d r; omega

/-- Explicit formula for the graph virtual dimension of an externally clutched decorated graph. -/
@[simp, grind =]
theorem virtualDim_clutch {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    {G₁ : DualGraph.{u₁} (Option ι)} {G₂ : DualGraph.{u₂} (Option κ)}
    (D₁ : G₁.DegreeDecoration) (D₂ : G₂.DegreeDecoration) (d r : ℤ) :
    virtualDim (D₁.clutch D₂) d r = virtualDim D₁ d r + virtualDim D₂ d r - (d - 1) := by
  have h := virtualDim_clutch_add D₁ D₂ d r; omega

/-- **Self-clutching loop defect**: gluing the two markings `Sum.inr 0` and `Sum.inr 1` of `(G, D)`
on `ι ⊕ Fin 2` satisfies `virtualDim D.selfClutch d r + (d - 1) = virtualDim D d r`. -/
theorem virtualDim_selfClutch_add {ι : Type v} [Fintype ι] {G : DualGraph.{u} (ι ⊕ Fin 2)}
    (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D.selfClutch d r + (d - 1) = virtualDim D d r := by
  simp only [virtualDim_def, arithmeticGenus_selfClutch, totalDegree_selfClutch, Fintype.card_sum,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Equivalent codimension decomposition of the self-clutching defect. -/
theorem virtualDim_selfClutch_sub_one_add {ι : Type v} [Fintype ι]
    {G : DualGraph.{u} (ι ⊕ Fin 2)} (D : G.DegreeDecoration) (d r : ℤ) :
    (virtualDim D.selfClutch d r - 1) + d = virtualDim D d r := by
  have h := virtualDim_selfClutch_add D d r; omega

/-- Explicit formula for the graph virtual dimension of a self-clutched decorated graph. -/
@[simp, grind =]
theorem virtualDim_selfClutch {ι : Type v} [Fintype ι] {G : DualGraph.{u} (ι ⊕ Fin 2)}
    (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D.selfClutch d r = virtualDim D d r - (d - 1) := by
  have h := virtualDim_selfClutch_add D d r; omega

/-- **Partial normalization cutting formula**: for any degree-decorated dual graph `(G, D)` on `ι`
and any subset `S : Finset G.Edge` of nodes, summing the graph virtual dimensions across the
connected pieces `x : (G.smoothing Sᶜ).Vertex` yields
`∑ x, virtualDim (D.cutComponent S x) d r = virtualDim D d r + S.card * (d - 1)`. -/
theorem sum_virtualDim_cutComponent {ι : Type v} [Fintype ι] {G : DualGraph.{u} ι}
    (S : Finset G.Edge) (D : G.DegreeDecoration) (d r : ℤ) :
    ∑ x : (G.smoothing Sᶜ).Vertex, virtualDim (D.cutComponent S x) d r =
      virtualDim D d r + S.card * (d - 1) := by
  have hchi := sum_one_sub_arithmeticGenus_cutComponent G S
  have hdeg :
      ∑ x : (G.smoothing Sᶜ).Vertex, ((D.cutComponent S x).totalDegree : ℤ) = D.totalDegree := by
    exact_mod_cast D.sum_totalDegree_cutComponent S
  have hcard :
      ∑ x : (G.smoothing Sᶜ).Vertex,
        (Fintype.card {i : ι ⊕ (S × Fin 2) // G.smoothingVertex Sᶜ (G.cutMarking S i) = x} : ℤ) =
      (Fintype.card ι : ℤ) + 2 * S.card := by exact_mod_cast sum_card_cutMarking_fiber G S
  calc
    ∑ x : (G.smoothing Sᶜ).Vertex, virtualDim (D.cutComponent S x) d r
      = (∑ x : (G.smoothing Sᶜ).Vertex, (1 - ((G.cutComponent S x).arithmeticGenus : ℤ))) *
            (d - 3) +
          r * (∑ x : (G.smoothing Sᶜ).Vertex, ((D.cutComponent S x).totalDegree : ℤ)) +
          ∑ x : (G.smoothing Sᶜ).Vertex,
            (Fintype.card
              {i : ι ⊕ (S × Fin 2) // G.smoothingVertex Sᶜ (G.cutMarking S i) = x} : ℤ) := by
        simp_rw [virtualDim_def]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = virtualDim D d r + S.card * (d - 1) := by
        rw [hchi, hdeg, hcard, virtualDim_def]; ring

/-- **Forgetful virtual-dimension shift**: forgetting `none` on `(G, D)` over `Option ι` decreases
the graph virtual dimension by `1`. -/
@[simp, grind =]
theorem virtualDim_forgetMarking {ι : Type v} [Fintype ι] {G : DualGraph.{u} (Option ι)}
    (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D.forgetMarking d r = virtualDim D d r - 1 := by
  simp only [virtualDim_def, arithmeticGenus_reindex, totalDegree_forgetMarking,
    Fintype.card_option, Nat.cast_add, Nat.cast_one]; ring

/-- Additive form of the forgetful shift:
`virtualDim D d r = virtualDim D.forgetMarking d r + 1`. -/
theorem virtualDim_forgetMarking_add_one {ι : Type v} [Fintype ι] {G : DualGraph.{u} (Option ι)}
    (D : G.DegreeDecoration) (d r : ℤ) :
    virtualDim D d r = virtualDim D.forgetMarking d r + 1 := by rw [virtualDim_forgetMarking]; ring

/-- **One-step map-aware stabilization invariance**: a single `StabilizationStep` preserves the
graph virtual dimension identically. -/
theorem StabilizationStep.virtualDim_eq {ι : Type v} [Fintype ι]
    {x y : Σ G : DualGraph.{u} ι, G.DegreeDecoration}
    (h : TauCeti.DualGraph.DegreeDecoration.StabilizationStep x y) (d r : ℤ) :
    virtualDim y.2 d r = virtualDim x.2 d r := by
  rw [virtualDim_def, virtualDim_def, h.arithmeticGenus_eq, h.totalDegree_eq]

/-- **At-most-one-step stabilization invariance**: `Relation.ReflGen StabilizationStep` preserves
the graph virtual dimension. -/
theorem virtualDim_eq_of_reflGen_stabilizationStep {ι : Type v} [Fintype ι]
    {x y : Σ G : DualGraph.{u} ι, G.DegreeDecoration}
    (h : Relation.ReflGen TauCeti.DualGraph.DegreeDecoration.StabilizationStep x y) (d r : ℤ) :
    virtualDim y.2 d r = virtualDim x.2 d r := by
  cases h with | refl => rfl | single hstep => exact StabilizationStep.virtualDim_eq hstep d r

/-- **Iterated map-aware stabilization invariance**: any reflexive-transitive sequence of map-aware
stabilization steps preserves the graph virtual dimension identically. -/
theorem virtualDim_eq_of_reflTransGen_stabilizationStep {ι : Type v} [Fintype ι]
    {x y : Σ G : DualGraph.{u} ι, G.DegreeDecoration}
    (h : Relation.ReflTransGen TauCeti.DualGraph.DegreeDecoration.StabilizationStep x y)
    (d r : ℤ) :
    virtualDim y.2 d r = virtualDim x.2 d r := by
  rw [virtualDim_def, virtualDim_def, arithmeticGenus_eq_of_reflTransGen h,
    totalDegree_eq_of_reflTransGen h]

end BoundaryDefects

end DegreeDecoration

section GraphWitnesses

/-- Concrete two-vertex nodal rational dual graph on `Fin 1 ⊕ Fin 1`, obtained by externally
clutching two genus-zero `Option (Fin 1)`-pointed components along their `none` markings. -/
abbrev twoVertexTree : DualGraph.{0} (Fin 1 ⊕ Fin 1) :=
  (singleVertex (ι := Option (Fin 1)) 0).clutch (singleVertex (ι := Option (Fin 1)) 0)

/-- `twoVertexTree` has at least two distinct vertices (`.inl 0 ≠ .inr 0`). -/
@[expose] scoped instance instNontrivialTwoVertexTreeVertex : Nontrivial twoVertexTree.Vertex := by
  change Nontrivial (Fin 1 ⊕ Fin 1); exact ⟨.inl 0, .inr 0, by simp⟩

/-- The two-vertex rational tree `twoVertexTree` has arithmetic genus `0`. -/
theorem arithmeticGenus_twoVertexTree : twoVertexTree.arithmeticGenus = 0 := by simp [twoVertexTree]

/-- The underlying two-vertex `2`-pointed rational nodal curve `twoVertexTree` is not stable as an
unmapped pointed curve (`logCanonicalDegree = 0` on both components). -/
theorem not_isStable_twoVertexTree : ¬ twoVertexTree.IsStable := by
  rw [isStable_clutch_iff]; rintro ⟨h₁, -⟩
  have hdeg := (singleVertex (ι := Option (Fin 1)) 0).isStable_iff.mp h₁
    ((singleVertex (ι := Option (Fin 1)) 0).marking none)
  rw [logCanonicalDegree_singleVertex] at hdeg; simp at hdeg

/-- Degree decoration assigning degree `1` (a line) to each component of `twoVertexTree`, giving a
total-degree-`2` nodal conic map. -/
@[expose] def twoVertexLineDecoration : twoVertexTree.DegreeDecoration :=
  TauCeti.DualGraph.DegreeDecoration.clutch ⟨fun _ ↦ 1⟩ ⟨fun _ ↦ 1⟩

/-- The nodal conic decoration `twoVertexLineDecoration` has total degree `2`. -/
@[simp]
theorem totalDegree_twoVertexLineDecoration : twoVertexLineDecoration.totalDegree = 2 := by
  rw [twoVertexLineDecoration, TauCeti.DualGraph.DegreeDecoration.totalDegree_clutch]
  have h := DegreeDecoration.totalDegree_singleVertex_const (ι := Option (Fin 1)) 0 1; rw [h]

/-- `twoVertexLineDecoration` is map-stable even though `twoVertexTree` is not stable. -/
theorem isStable_twoVertexLineDecoration : twoVertexLineDecoration.IsStable := by
  rw [twoVertexLineDecoration, TauCeti.DualGraph.DegreeDecoration.isStable_clutch_iff]
  have hhalf : (⟨fun _ ↦ 1⟩ : (singleVertex (ι := Option (Fin 1)) 0).DegreeDecoration).IsStable :=
    TauCeti.DualGraph.DegreeDecoration.isStable_iff _ |>.mpr fun _ hv ↦ by simp at hv
  exact ⟨hhalf, hhalf⟩

/-- On `(d, r) = (3, 0)`, `twoVertexLineDecoration` has virtual dimension `2`. -/
theorem virtualDim_twoVertexLineDecoration_calabiYau :
    DegreeDecoration.virtualDim twoVertexLineDecoration 3 0 = 2 := by
  simp [DegreeDecoration.virtualDim_three_zero]

/-- On `ℙ²` (`d = 2`, `r = 3`), `twoVertexLineDecoration` has virtual dimension `7`. -/
theorem virtualDim_twoVertexLineDecoration_projPlane :
    DegreeDecoration.virtualDim twoVertexLineDecoration 2 3 = 7 := by
  rw [DegreeDecoration.virtualDim_def]; simp

/-- **Non-vacuity and separation witness for degree-decorated dual graphs**: exhibits `G` with
`Nontrivial G.Vertex` and a map-stable decoration `D` whose underlying pointed graph `G` is
unstable, separating `(d, r) = (3, 0)` (`vdim = 2`) from `(d, r) = (2, 3)` (`vdim = 7`). -/
theorem exists_nontrivial_stable_decorated_graph_separation :
    ∃ (G : DualGraph.{0} (Fin 1 ⊕ Fin 1)) (D : G.DegreeDecoration),
      Nontrivial G.Vertex ∧ D.IsStable ∧ ¬ G.IsStable ∧ D.totalDegree = 2 ∧
        DegreeDecoration.virtualDim D 3 0 = 2 ∧ DegreeDecoration.virtualDim D 2 3 = 7 :=
  ⟨twoVertexTree, twoVertexLineDecoration, inferInstance, isStable_twoVertexLineDecoration,
    not_isStable_twoVertexTree, totalDegree_twoVertexLineDecoration,
    virtualDim_twoVertexLineDecoration_calabiYau, virtualDim_twoVertexLineDecoration_projPlane⟩

end GraphWitnesses

end PaperLib.DualGraph

namespace PaperLib.AlgebraicGeometry

/-! ### Genus-zero gravitational descendant correlators, string equation, and dilaton equation -/

universe u

section PsiCorrelator

/-- The **genus-zero gravitational descendant correlator** `⟨∏_{i ∈ I} τ_{k(i)}⟩_0 ∈ ℕ`, equal to
`Nat.multinomial Finset.univ k` when `3 ≤ |I|` and `∑ i, k i + 3 = |I|`, and `0` otherwise. -/
@[expose] def genusZeroPsiCorrelator {I : Type*} [Fintype I] (k : I → ℕ) : ℕ :=
  if 3 ≤ Fintype.card I ∧ ∑ i, k i + 3 = Fintype.card I then Nat.multinomial Finset.univ k else 0

/-- Definitional unfolding of `genusZeroPsiCorrelator`. -/
lemma genusZeroPsiCorrelator_def {I : Type*} [Fintype I] (k : I → ℕ) :
    genusZeroPsiCorrelator k =
      if 3 ≤ Fintype.card I ∧ ∑ i, k i + 3 = Fintype.card I then Nat.multinomial Finset.univ k
      else 0 := rfl

/-- Below the stable curve threshold (`Fintype.card I < 3`), every correlator vanishes. -/
@[simp, grind =]
theorem genusZeroPsiCorrelator_of_card_lt_three {I : Type*} [Fintype I] (hI : Fintype.card I < 3)
    (k : I → ℕ) : genusZeroPsiCorrelator k = 0 := by
  rw [genusZeroPsiCorrelator_def, ite_eq_right]; intro h; omega

/-- Outside the hyperplane `∑ i, k i + 3 = Fintype.card I`, the correlator vanishes. -/
@[simp, grind =]
theorem genusZeroPsiCorrelator_of_sum_add_three_ne {I : Type*} [Fintype I] {k : I → ℕ}
    (hsum : ∑ i, k i + 3 ≠ Fintype.card I) : genusZeroPsiCorrelator k = 0 := by
  rw [genusZeroPsiCorrelator_def, ite_eq_right]; exact fun h ↦ hsum h.2

/-- On the hyperplane `∑ i, k i + 3 = Fintype.card I`, the correlator equals `Nat.multinomial`. -/
theorem genusZeroPsiCorrelator_of_sum_add_three_eq {I : Type*} [Fintype I] {k : I → ℕ}
    (hsum : ∑ i, k i + 3 = Fintype.card I) :
    genusZeroPsiCorrelator k = Nat.multinomial Finset.univ k := by
  rw [genusZeroPsiCorrelator_def, ite_eq_left ⟨by omega, hsum⟩]

/-- Clearing factorial denominators along the virtual-dimension hyperplane:
`(∏ i, (k i)!) * genusZeroPsiCorrelator k = (∑ i, k i)!`. -/
theorem prod_factorial_mul_genusZeroPsiCorrelator {I : Type*} [Fintype I] {k : I → ℕ}
    (hsum : ∑ i, k i + 3 = Fintype.card I) :
    (∏ i : I, (k i)!) * genusZeroPsiCorrelator k = (∑ i : I, k i)! := by
  rw [genusZeroPsiCorrelator_of_sum_add_three_eq hsum]; exact Nat.multinomial_spec Finset.univ k

/-- **Selection rule and strict positivity**: `0 < genusZeroPsiCorrelator k` holds if and only if
`3 ≤ Fintype.card I` and `∑ i, k i + 3 = Fintype.card I`. -/
@[simp, grind =]
theorem genusZeroPsiCorrelator_pos_iff {I : Type*} [Fintype I] {k : I → ℕ} :
    0 < genusZeroPsiCorrelator k ↔ 3 ≤ Fintype.card I ∧ ∑ i, k i + 3 = Fintype.card I := by
  rw [genusZeroPsiCorrelator_def]; split_ifs with h
  · exact iff_of_true (Nat.multinomial_pos Finset.univ k) h
  · exact iff_of_false (Nat.lt_irrefl 0) h

/-- `genusZeroPsiCorrelator k = 0` iff `Fintype.card I < 3` or `∑ i, k i + 3 ≠ Fintype.card I`. -/
theorem genusZeroPsiCorrelator_eq_zero_iff {I : Type*} [Fintype I] {k : I → ℕ} :
    genusZeroPsiCorrelator k = 0 ↔ Fintype.card I < 3 ∨ ∑ i, k i + 3 ≠ Fintype.card I := by
  rw [← not_iff_not]; push Not; rw [← Nat.pos_iff_ne_zero, genusZeroPsiCorrelator_pos_iff]

private lemma multinomial_univ_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (k : I → ℕ) :
    Nat.multinomial Finset.univ (k ∘ e) = Nat.multinomial Finset.univ k := by
  have hprod : ∏ j : J, ((k ∘ e) j)! = ∏ i : I, (k i)! := e.prod_comp fun i ↦ (k i)!
  have hsum : ∑ j : J, (k ∘ e) j = ∑ i : I, k i := e.sum_comp k
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i))
  rw [← hprod, Nat.multinomial_spec Finset.univ (k ∘ e), hprod,
    Nat.multinomial_spec Finset.univ k, hsum]

/-- **Bijection / permutation invariance**: reindexing the markings along `e : J ≃ I` preserves the
genus-zero descendant correlator. -/
@[simp, grind =]
theorem genusZeroPsiCorrelator_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (k : I → ℕ) :
    genusZeroPsiCorrelator (k ∘ e) = genusZeroPsiCorrelator k := by
  rw [genusZeroPsiCorrelator_def, genusZeroPsiCorrelator_def]
  simp only [Function.comp_apply, Fintype.card_congr e, e.sum_comp k]
  split_ifs
  · exact multinomial_univ_comp_equiv e k
  · rfl

/-- **Fundamental three-point correlator (`|I| = 3`)**: `⟨τ_{k_1} τ_{k_2} τ_{k_3}⟩_0` equals `1` if
all `k i = 0`, and `0` otherwise. -/
theorem genusZeroPsiCorrelator_of_card_eq_three {I : Type*} [Fintype I]
    (hI : Fintype.card I = 3) (k : I → ℕ) :
    genusZeroPsiCorrelator k = if ∀ i, k i = 0 then 1 else 0 := by
  rw [genusZeroPsiCorrelator_def]; by_cases hk : ∀ i, k i = 0
  · rw [ite_eq_left hk, ite_eq_left]
    · apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i))
      rw [Nat.multinomial_spec Finset.univ k, mul_one]; simp [hk]
    · exact ⟨by omega, by simp [hk, hI]⟩
  · rw [ite_eq_right hk, ite_eq_right]; rintro ⟨-, hsum⟩
    have hzero : ∑ i : I, k i = 0 := by omega
    exact hk fun i ↦ Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)

/-- Three-point puncturing normalization `⟨τ_0^3⟩_0 = 1` on `Fin 3`. -/
@[simp, grind =]
theorem genusZeroPsiCorrelator_fin_three_zero :
    genusZeroPsiCorrelator (0 : Fin 3 → ℕ) = 1 := by
  rw [genusZeroPsiCorrelator_of_card_eq_three (Fintype.card_fin 3)]; simp

private lemma sum_update_sub_one {I : Type*} [Fintype I] [DecidableEq I]
    {k : I → ℕ} {j : I} (hj : 1 ≤ k j) :
    ∑ i : I, Function.update k j (k j - 1) i = ∑ i : I, k i - 1 := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update k j (k j - 1)) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j), Function.update_self]
  have herase : ∑ i ∈ Finset.univ.erase j, Function.update k j (k j - 1) i =
      ∑ i ∈ Finset.univ.erase j, k i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [herase]; omega

/-- **Witten's genus-zero string ($L_{-1}$ puncture) equation**: for `3 ≤ Fintype.card I` and
`k : I → ℕ`, inserting a `τ_0` marking (`none ↦ 0`) equals the sum over `j ∈ I` with `1 ≤ k j` of
the correlator with `k j` decremented by `1`. -/
theorem genusZeroPsiCorrelator_string {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 3 ≤ Fintype.card I) (k : I → ℕ) :
    genusZeroPsiCorrelator (fun x : Option I ↦ Option.elim x 0 k) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ 1 ≤ k j),
        genusZeroPsiCorrelator (Function.update k j (k j - 1)) := by
  have hcard_opt : Fintype.card (Option I) = Fintype.card I + 1 := Fintype.card_option
  have hsum_opt : ∑ x : Option I, Option.elim x 0 k = ∑ i : I, k i := by simp [Fintype.sum_option]
  by_cases hsel : ∑ i : I, k i + 3 = Fintype.card I + 1
  · rw [genusZeroPsiCorrelator_def,
      ite_eq_left ⟨by omega, by rw [hcard_opt, hsum_opt]; exact hsel⟩]
    have hprod_opt : ∏ x : Option I, (Option.elim x 0 k)! = ∏ i : I, (k i)! := by
      simp [Fintype.prod_option]
    refine Nat.eq_of_mul_eq_mul_left
      (Finset.prod_pos (s := Finset.univ) fun i _ ↦ Nat.factorial_pos (k i)) ?_
    have hlhs_spec := Nat.multinomial_spec Finset.univ (fun x : Option I ↦ Option.elim x 0 k)
    rw [hprod_opt, hsum_opt] at hlhs_spec; rw [hlhs_spec, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : I ↦ 1 ≤ k j),
        (∏ i : I, (k i)!) * genusZeroPsiCorrelator (Function.update k j (k j - 1)) =
          k j * (∑ i : I, k i - 1)! := by
      intro j hj
      have hj1 : 1 ≤ k j := (Finset.mem_filter.mp hj).2
      have hsum_upd := sum_update_sub_one hj1
      rw [genusZeroPsiCorrelator_def, ite_eq_left ⟨hI, by omega⟩]
      have hprod_upd : ∏ i : I, (k i)! =
          k j * ∏ i : I, (Function.update k j (k j - 1) i)! := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (k i)!) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ (Function.update k j (k j - 1) i)!) (Finset.mem_univ j),
          Function.update_self]
        have hfact : (k j)! = k j * (k j - 1)! := by
          cases hkj : k j with | zero => omega | succ m => simp [Nat.factorial_succ]
        rw [hfact, mul_assoc]; congr 2
        exact Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod_upd, mul_assoc, Nat.multinomial_spec Finset.univ (Function.update k j (k j - 1)),
        hsum_upd]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_flt : ∑ j ∈ Finset.univ.filter (fun j : I ↦ 1 ≤ k j), k j = ∑ j : I, k j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    rw [hsum_flt]
    cases hS : ∑ i : I, k i with | zero => omega | succ m => simp [Nat.factorial_succ]
  · have hnot : ¬ (3 ≤ Fintype.card (Option I) ∧
        ∑ i : Option I, Option.elim i 0 k + 3 = Fintype.card (Option I)) := by
      rw [hcard_opt, hsum_opt]; exact fun h ↦ hsel h.2
    rw [genusZeroPsiCorrelator_def, ite_eq_right hnot]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ k j := (Finset.mem_filter.mp hj).2
    have hsum_upd := sum_update_sub_one hj1
    have hmem : k j ≤ ∑ i : I, k i :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le (k x)) (Finset.mem_univ j)
    rw [genusZeroPsiCorrelator_def, ite_eq_right]; intro h; omega

/-- `Fin (n + 1)` formulation of Witten's genus-zero string equation via `Fin.cons 0 k`. -/
theorem genusZeroPsiCorrelator_fin_cons_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    genusZeroPsiCorrelator (Fin.cons 0 k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ k j),
        genusZeroPsiCorrelator (Function.update k j (k j - 1)) := by
  have hcomp : (Fin.cons 0 k) ∘ (finSuccEquiv n).symm =
      fun x : Option (Fin n) ↦ Option.elim x 0 k := by ext x; cases x <;> simp
  rw [← genusZeroPsiCorrelator_comp_equiv (finSuccEquiv n).symm (Fin.cons 0 k), hcomp,
    genusZeroPsiCorrelator_string (by simp [hn]) k]

/-- **Genus-zero dilaton ($L_0$) equation**: for `3 ≤ Fintype.card I` and `k : I → ℕ`, inserting a
`τ_1` marking (`none ↦ 1`) multiplies the correlator by `Fintype.card I - 2`. -/
theorem genusZeroPsiCorrelator_dilaton {I : Type*} [Fintype I]
    (hI : 3 ≤ Fintype.card I) (k : I → ℕ) :
    genusZeroPsiCorrelator (fun x : Option I ↦ Option.elim x 1 k) =
      (Fintype.card I - 2) * genusZeroPsiCorrelator k := by
  have hcard_opt : Fintype.card (Option I) = Fintype.card I + 1 := Fintype.card_option
  have hsum_opt : ∑ x : Option I, Option.elim x 1 k = ∑ i : I, k i + 1 := by
    simp [Fintype.sum_option, add_comm]
  by_cases hsel : ∑ i : I, k i + 3 = Fintype.card I
  · rw [genusZeroPsiCorrelator_def, ite_eq_left ⟨by omega, by omega⟩,
      genusZeroPsiCorrelator_def, ite_eq_left ⟨hI, hsel⟩]
    have hprod_opt : ∏ x : Option I, (Option.elim x 1 k)! = ∏ i : I, (k i)! := by
      simp [Fintype.prod_option]
    refine Nat.eq_of_mul_eq_mul_left
      (Finset.prod_pos (s := Finset.univ) fun i _ ↦ Nat.factorial_pos (k i)) ?_
    have hlhs_spec := Nat.multinomial_spec Finset.univ (fun x : Option I ↦ Option.elim x 1 k)
    rw [hprod_opt, hsum_opt] at hlhs_spec
    rw [hlhs_spec, mul_left_comm, Nat.multinomial_spec Finset.univ k]
    have hcard_sub : Fintype.card I - 2 = ∑ i : I, k i + 1 := by omega
    rw [hcard_sub, Nat.factorial_succ]
  · rw [genusZeroPsiCorrelator_def, ite_eq_right (fun h ↦ by omega),
      genusZeroPsiCorrelator_def, ite_eq_right (fun h ↦ hsel h.2), mul_zero]

/-- `Fin (n + 1)` formulation of the genus-zero dilaton equation via `Fin.cons 1 k`. -/
theorem genusZeroPsiCorrelator_fin_cons_one {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    genusZeroPsiCorrelator (Fin.cons 1 k) = (n - 2) * genusZeroPsiCorrelator k := by
  have hcomp : (Fin.cons 1 k) ∘ (finSuccEquiv n).symm =
      fun x : Option (Fin n) ↦ Option.elim x 1 k := by ext x; cases x <;> simp
  rw [← genusZeroPsiCorrelator_comp_equiv (finSuccEquiv n).symm (Fin.cons 1 k), hcomp,
    genusZeroPsiCorrelator_dilaton (by simp [hn]) k, Fintype.card_fin]

/-- **Uniqueness of genus-zero descendant correlators from Witten's string equation**: any
polymorphic assignment `F` taking values in a commutative semiring `R` on finite index sets `I`
(`3 ≤ Fintype.card I`) and tuples `k : I → ℕ` that vanishes off `∑ i, k i + 3 = Fintype.card I`,
equals `1` at `k = 0` when `Fintype.card I = 3`, is invariant under bijections `J ≃ I`, and obeys
Witten's string equation agrees identically with `(genusZeroPsiCorrelator k : R)`. -/
theorem eq_cast_genusZeroPsiCorrelator_of_string {R : Type*} [CommSemiring R]
    (F : ∀ {I : Type u} [Fintype I] [DecidableEq I], (I → ℕ) → R)
    (hvanish : ∀ {I : Type u} [Fintype I] [DecidableEq I] (k : I → ℕ),
      3 ≤ Fintype.card I → ∑ i, k i + 3 ≠ Fintype.card I → F k = 0)
    (hbase : ∀ {I : Type u} [Fintype I] [DecidableEq I],
      Fintype.card I = 3 → F (0 : I → ℕ) = 1)
    (hperm : ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : J ≃ I) (k : I → ℕ), 3 ≤ Fintype.card I → F (k ∘ e) = F k)
    (hstring : ∀ {I : Type u} [Fintype I] [DecidableEq I] (k : I → ℕ),
      3 ≤ Fintype.card I →
        F (fun x : Option I ↦ Option.elim x 0 k) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ 1 ≤ k j),
            F (Function.update k j (k j - 1)))
    {I : Type u} [Fintype I] [DecidableEq I] (hI : 3 ≤ Fintype.card I) (k : I → ℕ) :
    F k = (genusZeroPsiCorrelator k : R) := by
  revert I
  suffices ∀ n : ℕ, 3 ≤ n → ∀ {I : Type u} [Fintype I] [DecidableEq I],
      Fintype.card I = n → ∀ k : I → ℕ, F k = (genusZeroPsiCorrelator k : R) by
    intro I _ _ hI k; exact this (Fintype.card I) hI rfl k
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro I _ _ hcard k
    by_cases hk0 : ∀ i, k i = 0
    · have hk_eq : k = 0 := funext hk0
      rw [hk_eq, hbase hcard, genusZeroPsiCorrelator_of_card_eq_three hcard]; simp
    · push Not at hk0; obtain ⟨i₀, hi₀⟩ := hk0
      have hle : k i₀ ≤ ∑ i : I, k i :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le (k x)) (Finset.mem_univ i₀)
      rw [hvanish k (by omega) (by omega), genusZeroPsiCorrelator_of_card_eq_three hcard,
        ite_eq_right (fun h ↦ hi₀ (h i₀)), Nat.cast_zero]
  | succ m hm ih =>
    intro I _ _ hcard k
    by_cases hsel : ∑ i : I, k i + 3 = m + 1
    · have hex0 : ∃ i₀ : I, k i₀ = 0 := by
        by_contra hno; push Not at hno
        have hge : ∑ i : I, 1 ≤ ∑ i : I, k i :=
          Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (hno i)
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hge; omega
      obtain ⟨i₀, hi₀⟩ := hex0
      let J := {i : I // i ≠ i₀}
      let e : Option J ≃ I :=
        { toFun := fun x ↦ Option.elim x i₀ Subtype.val
          invFun := fun i ↦ if h : i = i₀ then none else some ⟨i, h⟩
          left_inv := fun x ↦ by cases x with | none => simp | some j => simp [j.property]
          right_inv := fun i ↦ by by_cases h : i = i₀ <;> simp [h] }
      have hcardJ : Fintype.card J = m := by
        have hce := Fintype.card_congr e; rw [Fintype.card_option, hcard] at hce; omega
      let kJ : J → ℕ := fun j ↦ k j.val
      have hke : k ∘ e = fun x : Option J ↦ Option.elim x 0 kJ := by
        ext x; cases x with | none => simp [e, hi₀] | some j => rfl
      rw [← hperm e k (by omega), ← genusZeroPsiCorrelator_comp_equiv e k, hke,
        hstring kJ (by omega), genusZeroPsiCorrelator_string (by omega) kJ, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ih hcardJ (Function.update kJ j (kJ j - 1))
    · rw [hvanish k (by omega) (by omega), genusZeroPsiCorrelator_def, ite_eq_right, Nat.cast_zero]
      rw [hcard]; exact fun h ↦ hsel h.2

/-- **`Fin n` corollary of uniqueness from Witten's string equation**: any family
`F : ∀ n : ℕ, (Fin n → ℕ) → R` satisfying the dimension selection rule, `F 3 0 = 1`, symmetric
group invariance under `Equiv.Perm (Fin n)`, and the `Fin.cons 0` string equation equals
`(genusZeroPsiCorrelator k : R)` for all `n ≥ 3` and `k : Fin n → ℕ`. -/
theorem eq_cast_genusZeroPsiCorrelator_fin_of_string {R : Type*} [CommSemiring R]
    (F : ∀ n : ℕ, (Fin n → ℕ) → R)
    (hvanish : ∀ (n : ℕ) (k : Fin n → ℕ), 3 ≤ n → ∑ i, k i + 3 ≠ n → F n k = 0)
    (hbase : F 3 0 = 1)
    (hperm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n → ℕ),
      3 ≤ n → F n (k ∘ σ) = F n k)
    (hstring : ∀ (n : ℕ) (k : Fin n → ℕ), 3 ≤ n →
      F (n + 1) (Fin.cons 0 k) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ k j),
          F n (Function.update k j (k j - 1)))
    {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    F n k = (genusZeroPsiCorrelator k : R) := by
  induction n, hn using Nat.le_induction with
  | base =>
    by_cases hk0 : ∀ i, k i = 0
    · rw [funext hk0, show (fun _ : Fin 3 ↦ 0) = 0 from rfl, hbase,
        genusZeroPsiCorrelator_fin_three_zero, Nat.cast_one]
    · push Not at hk0; obtain ⟨i₀, hi₀⟩ := hk0
      have hle : k i₀ ≤ ∑ i : Fin 3, k i :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le (k x)) (Finset.mem_univ i₀)
      rw [hvanish 3 k (by omega) (by omega),
        genusZeroPsiCorrelator_of_card_eq_three (Fintype.card_fin 3),
        ite_eq_right (fun h ↦ hi₀ (h i₀)), Nat.cast_zero]
  | succ m hm ih =>
    by_cases hsel : ∑ i : Fin (m + 1), k i + 3 = m + 1
    · have hex0 : ∃ i₀ : Fin (m + 1), k i₀ = 0 := by
        by_contra hno; push Not at hno
        have hge : ∑ i : Fin (m + 1), 1 ≤ ∑ i : Fin (m + 1), k i :=
          Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (hno i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hge; omega
      obtain ⟨i₀, hi₀⟩ := hex0
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let k_tail : Fin m → ℕ := Fin.tail (k ∘ σ)
      have hk'_cons : k ∘ σ = Fin.cons 0 k_tail := by
        have hk0 : (k ∘ σ) 0 = 0 := by simp [σ, hi₀]
        rw [← hk0]; exact (Fin.cons_self_tail (k ∘ σ)).symm
      rw [← hperm (m + 1) σ k (by omega), ← genusZeroPsiCorrelator_comp_equiv σ k, hk'_cons,
        hstring m k_tail hm, genusZeroPsiCorrelator_fin_cons_zero hm k_tail, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ih (Function.update k_tail j (k_tail j - 1))
    · rw [hvanish (m + 1) k (by omega) hsel, genusZeroPsiCorrelator_def, ite_eq_right,
        Nat.cast_zero]
      rw [Fintype.card_fin]; exact fun h ↦ hsel h.2

/-! #### Concrete descendant correlator evaluations on `\overline{\mathcal{M}}_{0, n}` -/

/-- Four-point descendant correlator `⟨τ_1 τ_0^3⟩_0 = 1`. -/
@[simp]
theorem genusZeroPsiCorrelator_fin4_one_zero :
    genusZeroPsiCorrelator (![1, 0, 0, 0] : Fin 4 → ℕ) = 1 := by decide

/-- Five-point descendant correlator `⟨τ_2 τ_0^4⟩_0 = 1`. -/
@[simp]
theorem genusZeroPsiCorrelator_fin5_two_zero :
    genusZeroPsiCorrelator (![2, 0, 0, 0, 0] : Fin 5 → ℕ) = 1 := by decide

/-- Five-point descendant correlator `⟨τ_1^2 τ_0^3⟩_0 = 2`. -/
@[simp]
theorem genusZeroPsiCorrelator_fin5_one_one :
    genusZeroPsiCorrelator (![1, 1, 0, 0, 0] : Fin 5 → ℕ) = 2 := by decide

/-- Six-point descendant correlator `⟨τ_1^3 τ_0^3⟩_0 = 6`. -/
@[simp]
theorem genusZeroPsiCorrelator_fin6_three_ones :
    genusZeroPsiCorrelator (![1, 1, 1, 0, 0, 0] : Fin 6 → ℕ) = 6 := by decide

/-- Off-hyperplane negative witness on `Fin 4`: `⟨τ_2 τ_0^3⟩_0 = 0` since `2 + 3 ≠ 4`. -/
@[simp]
theorem genusZeroPsiCorrelator_fin4_vanish :
    genusZeroPsiCorrelator (![2, 0, 0, 0] : Fin 4 → ℕ) = 0 := by decide

end PsiCorrelator

end PaperLib.AlgebraicGeometry
