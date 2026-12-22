module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Convex.Cone.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Supermodular Set Functions, Weyl Chambers, and Generalized Permutahedra

Foundational definitions and structural lemmas for supermodular set functions, the lineality line
`ℝ · 1` and braid quotient `EuclideanSpace ℝ V ⧸ ℝ · 1`, Weyl chambers `C_σ` with unimodular ray
generators `u^{(σ,k)}`, the supermodular base polyhedron `G_z`, and the generalized permutahedron
predicate:

- **Supermodular set functions (`PaperLib.GeneralizedPermutahedron.IsSupermodular`)**: lattice
  supermodularity `z a + z b ≤ z (a ⊔ b) + z (a ⊓ b)`, exact equivalence with
  `TauCeti.IsSubmodular (-z)` over ordered abelian groups, increasing marginal returns, and
  finite-sum / indicator constructions.
- **Lineality line and braid quotient**: `allOnes`, `linealitySpan`, `BraidQuotient`, and
  `braidQuotientMk`.
- **Weyl chambers, canonical ray generators, and unimodularity**:
  - `PaperLib.GeneralizedPermutahedron.weylChamber σ`: `{y | Monotone (y ∘ σ)}`.
  - `PaperLib.GeneralizedPermutahedron.braidRayGen σ k` and `braidRayGenInt σ k`: canonical ray
    generators sending `σ i` to `-1` for `i ≤ k` and `0` for `k < i` (`u^{(σ,k)}_{σ(n-1)} = 0`),
    telescoping chamber expansion, `|det| = 1` over `ℝ` and `ℤ`, `ℝ`-basis
    `braidRayGenSnocAllOnesBasis`, and `ℤ`-basis `braidRayGenIntSnocAllOnesBasis`.
- **Base polyhedron and generalized permutahedra**:
  `PaperLib.GeneralizedPermutahedron.basePolyhedron z` (bridged to `_root_.basePolyhedron (-z)`),
  coordinate bounds, compactness, polyhedrality, `IsGeneralizedPermutahedron`, unique constant
  coordinate sum, and orthogonality `linealitySpan V ≤ (vectorSpan ℝ P)ᗮ`.

## Main definitions

- `PaperLib.GeneralizedPermutahedron.IsSupermodular`
- `PaperLib.GeneralizedPermutahedron.allOnes`, `PaperLib.GeneralizedPermutahedron.linealitySpan`,
  `PaperLib.GeneralizedPermutahedron.BraidQuotient`,
  `PaperLib.GeneralizedPermutahedron.braidQuotientMk`
- `PaperLib.GeneralizedPermutahedron.weylChamber`,
  `PaperLib.GeneralizedPermutahedron.weylChamberPointedCone`,
  `PaperLib.GeneralizedPermutahedron.braidRayGen`,
  `PaperLib.GeneralizedPermutahedron.braidRayGenSnocAllOnesBasis`,
  `PaperLib.GeneralizedPermutahedron.allOnesInt`,
  `PaperLib.GeneralizedPermutahedron.braidRayGenInt`,
  `PaperLib.GeneralizedPermutahedron.braidRayGenIntSnocAllOnesBasis`
- `PaperLib.GeneralizedPermutahedron.basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron`

## Main results

- `PaperLib.GeneralizedPermutahedron.isSupermodular_iff_isSubmodular_neg`,
  `PaperLib.GeneralizedPermutahedron.isSupermodular_iff_marginalReturn_monotone`,
  `PaperLib.GeneralizedPermutahedron.isSupermodular_indicator`
- `PaperLib.GeneralizedPermutahedron.eq_sum_braidRayGen_add_smul_allOnes`,
  `PaperLib.GeneralizedPermutahedron.mem_weylChamber_iff_exists_nonneg_braidRayGen`,
  `PaperLib.GeneralizedPermutahedron.weylChamber_inter_last_eq_zero`,
  `PaperLib.GeneralizedPermutahedron.abs_det_braidRayGen_snoc_allOnes`,
  `PaperLib.GeneralizedPermutahedron.abs_det_braidRayGenInt_snoc_allOnes`
- `PaperLib.GeneralizedPermutahedron.le_apply_of_mem_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.apply_le_of_mem_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.isCompact_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.isConvexPolyhedron_basePolyhedron`,
  `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron`
  (`existsUnique_sum_eq`, `linealitySpan_le_orthogonal_vectorSpan`)

## References

- J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*, Combinatorial
  Optimization - Eureka, You Shrink! (2003), DOI: 10.1007/3-540-36478-1_2
- S. Fujishige, *Submodular Functions and Optimization*, Elsevier (2005),
  DOI: 10.1016/s0167-5060(05)x8001-3
- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  DOI: 10.1093/imrn/rnn153
- M. Aguiar and F. Ardila, *Hopf Monoids and Generalized Permutahedra*, Mem. Amer. Math. Soc.
  (2023), DOI: 10.1090/memo/1437
* Michael Borinsky, *Tropical Monte Carlo quadrature for Feynman integrals*, arXiv:2008.12310
  (2020) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped Matrix Pointwise RealInnerProductSpace

namespace PaperLib.GeneralizedPermutahedron

/-! ### 1. Supermodular set functions -/

section Supermodular

variable {K L M : Type*}

/-- A function on a lattice is **supermodular** if `z a + z b ≤ z (a ⊔ b) + z (a ⊓ b)` for all
`a, b : L`. -/
@[expose] def IsSupermodular [Add K] [LE K] [Lattice L] (z : L → K) : Prop :=
  ∀ a b, z a + z b ≤ z (a ⊔ b) + z (a ⊓ b)

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.IsSupermodular`. -/
theorem isSupermodular_def [Add K] [LE K] [Lattice L] (z : L → K) :
    IsSupermodular z = ∀ a b, z a + z b ≤ z (a ⊔ b) + z (a ⊓ b) := rfl

/-- Characterization of `PaperLib.GeneralizedPermutahedron.IsSupermodular`. -/
@[grind =]
theorem isSupermodular_iff [Add K] [LE K] [Lattice L] {z : L → K} :
    IsSupermodular z ↔ ∀ a b, z a + z b ≤ z (a ⊔ b) + z (a ⊓ b) := Iff.rfl

/-- Extract the supermodular inequality at a pair of lattice elements. -/
protected theorem IsSupermodular.apply [Add K] [LE K] [Lattice L] {z : L → K}
    (hz : IsSupermodular z) (a b : L) : z a + z b ≤ z (a ⊔ b) + z (a ⊓ b) :=
  hz a b

/-- Over an ordered abelian group, `z` is supermodular iff `-z` is submodular in the sense of
`TauCeti.IsSubmodular`. -/
theorem isSupermodular_iff_isSubmodular_neg [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    [Lattice L] {z : L → K} :
    IsSupermodular z ↔ TauCeti.IsSubmodular (fun a ↦ -z a) := by
  rw [isSupermodular_iff, TauCeti.isSubmodular_def]
  refine forall₂_congr fun a b ↦ ?_
  rw [← neg_add_rev, add_comm (-z a), ← neg_add_rev, neg_le_neg_iff, add_comm (z (a ⊓ b))]

/-- If `z` is supermodular into an ordered abelian group, then `-z` is submodular. -/
theorem IsSupermodular.neg [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K] [Lattice L]
    {z : L → K} (hz : IsSupermodular z) : TauCeti.IsSubmodular (fun a ↦ -z a) :=
  isSupermodular_iff_isSubmodular_neg.mp hz

/-- If `f` is submodular into an ordered abelian group, then `-f` is supermodular. -/
theorem neg_isSupermodular_of_isSubmodular [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K]
    [Lattice L] {f : L → K} (hf : TauCeti.IsSubmodular f) : IsSupermodular (fun a ↦ -f a) :=
  isSupermodular_iff_isSubmodular_neg.mpr (by simpa using hf)

/-- Every constant function on a lattice is supermodular. -/
theorem isSupermodular_const [Add K] [Preorder K] [Lattice L] (c : K) :
    IsSupermodular (fun _ : L ↦ c) := fun _ _ ↦ le_rfl

/-- Summing fixed element weights over a finite set is supermodular (in fact modular). -/
theorem isSupermodular_finsetSum {V : Type*} [DecidableEq V] [AddCommMonoid K] [Preorder K]
    (w : V → K) : IsSupermodular (fun S : Finset V ↦ ∑ v ∈ S, w v) :=
  fun _ _ ↦ le_of_eq Finset.sum_union_inter.symm

/-- Singleton membership indicator `S ↦ if e ∈ S then c else 0` is supermodular over any ordered
monoid. -/
theorem isSupermodular_indicator {V : Type*} [DecidableEq V] [AddCommMonoid K] [Preorder K]
    (e : V) (c : K) : IsSupermodular (fun S : Finset V ↦ if e ∈ S then c else 0) := by
  intro A B
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB]

/-- Pointwise sums of supermodular functions are supermodular. -/
theorem IsSupermodular.add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] [Lattice L]
    {z₁ z₂ : L → K} (hz₁ : IsSupermodular z₁) (hz₂ : IsSupermodular z₂) :
    IsSupermodular (fun a ↦ z₁ a + z₂ a) := by
  intro a b
  calc
    (z₁ a + z₂ a) + (z₁ b + z₂ b) = (z₁ a + z₁ b) + (z₂ a + z₂ b) := by ac_rfl
    _ ≤ (z₁ (a ⊔ b) + z₁ (a ⊓ b)) + (z₂ (a ⊔ b) + z₂ (a ⊓ b)) := add_le_add (hz₁ a b) (hz₂ a b)
    _ = (z₁ (a ⊔ b) + z₂ (a ⊔ b)) + (z₁ (a ⊓ b) + z₂ (a ⊓ b)) := by ac_rfl

/-- Nonnegative scalar multiplication preserves supermodularity. -/
theorem IsSupermodular.smul {R : Type*} [Lattice L] [Zero R] [Preorder R] [AddCommMonoid K]
    [Preorder K] [DistribSMul R K] [PosSMulMono R K] {z : L → K} (hz : IsSupermodular z)
    {c : R} (hc : 0 ≤ c) : IsSupermodular (fun a ↦ c • z a) := by
  intro a b; rw [← smul_add, ← smul_add]; exact smul_le_smul_of_nonneg_left (hz a b) hc

/-- Precomposition with a lattice homomorphism preserves supermodularity. -/
theorem IsSupermodular.comp_latticeHom [Add K] [LE K] [Lattice L] [Lattice M] {z : L → K}
    (hz : IsSupermodular z) (g : LatticeHom M L) : IsSupermodular (z ∘ g) := by
  intro a b; simpa only [Function.comp_apply, map_sup, map_inf] using hz (g a) (g b)

/-- **Increasing marginal returns**: for a supermodular function `z : Finset E → K`, `S ⊆ T`, and
`e ∉ T`, `marginalReturn z e S ≤ marginalReturn z e T`. -/
theorem IsSupermodular.marginalReturn_le_of_subset {E : Type*} [DecidableEq E] [AddCommGroup K]
    [Preorder K] [IsOrderedAddMonoid K] {z : Finset E → K} (hz : IsSupermodular z)
    {S T : Finset E} (hST : S ⊆ T) {e : E} (he : e ∉ T) :
    marginalReturn z e S ≤ marginalReturn z e T := by
  have h := hz.neg.marginalReturn_le_of_subset hST he
  simpa only [marginalReturn_neg, neg_le_neg_iff] using h

/-- Over a partially ordered abelian group, `z : Finset E → K` is supermodular if and only if its
marginal returns are monotone (`S ⊆ T → e ∉ T → marginalReturn z e S ≤ marginalReturn z e T`). -/
theorem isSupermodular_iff_marginalReturn_monotone {E : Type*} [DecidableEq E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {z : Finset E → K} :
    IsSupermodular z ↔
      ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃e : E⦄, e ∉ T →
        marginalReturn z e S ≤ marginalReturn z e T := by
  rw [isSupermodular_iff_isSubmodular_neg, isSubmodular_iff_marginalReturn_antitone]
  refine forall₅_congr fun S T _ e _ ↦ ?_
  simp only [marginalReturn_neg, neg_le_neg_iff]

/-- Any supermodular set function with `z ∅ = 0` is superadditive across disjoint sets. -/
theorem IsSupermodular.add_le_union_of_disjoint {E : Type*} [DecidableEq E] [AddCommMonoid K]
    [Preorder K] {z : Finset E → K} (h0 : z ∅ = 0) (hz : IsSupermodular z) {S T : Finset E}
    (hST : Disjoint S T) : z S + z T ≤ z (S ∪ T) := by
  have h := hz S T
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hST, h0, add_zero] at h

/-- Any supermodular set function with `z ∅ = 0` bounds the sum of singleton values from above. -/
theorem IsSupermodular.sum_singleton_le {E : Type*} [DecidableEq E] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] {z : Finset E → K} (h0 : z ∅ = 0) (hz : IsSupermodular z)
    (S : Finset E) : ∑ e ∈ S, z {e} ≤ z S := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert e S' he ih =>
    rw [Finset.sum_insert he, ← Finset.singleton_union]
    exact (add_le_add le_rfl ih).trans
      (hz.add_le_union_of_disjoint h0 (Finset.disjoint_singleton_left.mpr he))

end Supermodular

/-! ### 2. All-ones vector, lineality span, and braid quotient -/

section BraidQuotient

/-- The all-ones vector `1 ∈ EuclideanSpace ℝ V`. -/
@[expose] def allOnes (V : Type*) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.allOnes`. -/
theorem allOnes_def (V : Type*) : allOnes V = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.allOnes`. -/
@[simp, grind =]
theorem allOnes_apply (V : Type*) (v : V) : allOnes V v = 1 := rfl

/-- Lineality subspace `ℝ · 1` in `EuclideanSpace ℝ V`. -/
@[expose] def linealitySpan (V : Type*) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Submodule.span ℝ {allOnes V}

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.linealitySpan`. -/
theorem linealitySpan_def (V : Type*) :
    linealitySpan V = Submodule.span ℝ {allOnes V} := rfl

/-- Membership in `linealitySpan V` is equivalent to being a scalar multiple of `allOnes V`. -/
@[grind =]
theorem mem_linealitySpan_iff {V : Type*} {y : EuclideanSpace ℝ V} :
    y ∈ linealitySpan V ↔ ∃ c : ℝ, c • allOnes V = y := by
  rw [linealitySpan_def, Submodule.mem_span_singleton]

/-- Quotient vector space `EuclideanSpace ℝ V ⧸ ℝ · 1` hosting reduced normal fans of generalized
permutahedra. -/
abbrev BraidQuotient (V : Type*) := EuclideanSpace ℝ V ⧸ linealitySpan V

/-- Canonical linear quotient projection `EuclideanSpace ℝ V →ₗ[ℝ] BraidQuotient V`. -/
@[expose] def braidQuotientMk (V : Type*) : EuclideanSpace ℝ V →ₗ[ℝ] BraidQuotient V :=
  (linealitySpan V).mkQ

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.braidQuotientMk`. -/
theorem braidQuotientMk_def (V : Type*) : braidQuotientMk V = (linealitySpan V).mkQ := rfl

/-- Surjectivity of `PaperLib.GeneralizedPermutahedron.braidQuotientMk`. -/
theorem braidQuotientMk_surjective (V : Type*) : Function.Surjective (braidQuotientMk V) :=
  (linealitySpan V).mkQ_surjective

/-- Two vectors have the same image under `braidQuotientMk V` iff they differ by a multiple of
`allOnes V`. -/
@[grind =]
theorem braidQuotientMk_eq_iff {V : Type*} {x y : EuclideanSpace ℝ V} :
    braidQuotientMk V x = braidQuotientMk V y ↔ ∃ c : ℝ, x - y = c • allOnes V := by
  rw [braidQuotientMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_linealitySpan_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Inner product of `allOnes V` on the left with any vector equals the coordinate sum. -/
@[simp]
theorem inner_allOnes_left (V : Type*) [Fintype V] (x : EuclideanSpace ℝ V) :
    ⟪allOnes V, x⟫ = ∑ v : V, x v := by
  simp [PiLp.inner_apply, allOnes_apply]

/-- Inner product of any vector with `allOnes V` on the right equals the coordinate sum. -/
@[simp]
theorem inner_allOnes_right (V : Type*) [Fintype V] (x : EuclideanSpace ℝ V) :
    ⟪x, allOnes V⟫ = ∑ v : V, x v := by
  rw [real_inner_comm, inner_allOnes_left]

end BraidQuotient

/-! ### 3. Weyl chambers, braid ray generators, and unimodularity -/

section WeylChambers

/-- Closed Weyl chamber `C_σ = {y | y_{σ(0)} ≤ ... ≤ y_{σ(n-1)}}` in `EuclideanSpace ℝ V`
for an ordering `σ : Fin n ≃ V`. -/
@[expose] def weylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V) : Set (EuclideanSpace ℝ V) :=
  {y | Monotone (y ∘ σ)}

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.weylChamber`. -/
theorem weylChamber_def {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    weylChamber σ = {y : EuclideanSpace ℝ V | Monotone (y ∘ σ)} := rfl

/-- Membership characterization for `PaperLib.GeneralizedPermutahedron.weylChamber`. -/
@[simp, grind =]
theorem mem_weylChamber_iff {V : Type*} {n : ℕ} {σ : Fin n ≃ V} {y : EuclideanSpace ℝ V} :
    y ∈ weylChamber σ ↔ Monotone (y ∘ σ) := Iff.rfl

/-- Weyl chamber `weylChamber σ` bundled as a `PointedCone ℝ (EuclideanSpace ℝ V)`. -/
@[expose] def weylChamberPointedCone {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    PointedCone ℝ (EuclideanSpace ℝ V) where
  carrier := weylChamber σ
  zero_mem' _ _ _ := le_rfl
  add_mem' hx hy _ _ hij := add_le_add (hx hij) (hy hij)
  smul_mem' c _ hy _ _ hij := mul_le_mul_of_nonneg_left (hy hij) c.val_nonneg

/-- Underlying set of `weylChamberPointedCone σ`. -/
@[simp, norm_cast]
theorem coe_weylChamberPointedCone {V : Type*} {n : ℕ} (σ : Fin n ≃ V) :
    (weylChamberPointedCone σ : Set (EuclideanSpace ℝ V)) = weylChamber σ := rfl

/-- Membership in `weylChamberPointedCone σ`. -/
@[simp, grind =]
theorem mem_weylChamberPointedCone_iff {V : Type*} {n : ℕ} {σ : Fin n ≃ V}
    {y : EuclideanSpace ℝ V} : y ∈ weylChamberPointedCone σ ↔ Monotone (y ∘ σ) := Iff.rfl

/-- `allOnes V` and its scalar multiples lie in every Weyl chamber. -/
theorem smul_allOnes_mem_weylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (c : ℝ) :
    c • allOnes V ∈ weylChamber σ := fun _ _ _ ↦ by simp

/-- Canonical ray generator `u^{(σ,k)} ∈ EuclideanSpace ℝ V` (`k : Fin (n - 1)`), satisfying
`u^{(σ,k)}_{σ(i)} = -1` for `i ≤ k` and `0` for `k < i`. -/
@[expose] def braidRayGen {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v : V ↦ if (σ.symm v).val ≤ k.val then (-1 : ℝ) else 0)

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.braidRayGen`. -/
theorem braidRayGen_def {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) :
    braidRayGen σ k =
      WithLp.toLp 2 (fun v : V ↦ if (σ.symm v).val ≤ k.val then (-1 : ℝ) else 0) := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.braidRayGen`. -/
@[simp, grind =]
theorem braidRayGen_apply {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) (v : V) :
    braidRayGen σ k v = if (σ.symm v).val ≤ k.val then (-1 : ℝ) else 0 := rfl

/-- Evaluation of `braidRayGen σ k` along `σ i`. -/
theorem braidRayGen_sigma {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) (i : Fin n) :
    braidRayGen σ k (σ i) = if i.val ≤ k.val then (-1 : ℝ) else 0 := by
  simp [braidRayGen_apply]

/-- `braidRayGen σ k` vanishes at the final coordinate `σ ⟨n - 1, hn⟩` whenever `0 < n`. -/
theorem braidRayGen_last_eq_zero {V : Type*} {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V)
    (k : Fin (n - 1)) : braidRayGen σ k (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = 0 := by
  simp only [braidRayGen_sigma]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt k.isLt)

/-- Every ray generator `braidRayGen σ k` belongs to the Weyl chamber `weylChamber σ`. -/
theorem braidRayGen_mem_weylChamber {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) :
    braidRayGen σ k ∈ weylChamber σ := by
  intro i j hij
  simp only [Function.comp_apply, braidRayGen_sigma]
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · exact absurd (Fin.le_iff_val_le_val.mp hij |>.trans hj) hi
  · exact le_rfl

/-- Exact telescoping expansion of any vector `y : EuclideanSpace ℝ V` along `braidRayGen σ` and
`allOnes V` when `n = m + 1`. -/
theorem eq_sum_braidRayGen_add_smul_allOnes {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V)
    (y : EuclideanSpace ℝ V) :
    y = (∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) • braidRayGen σ k) +
      y (σ (Fin.last m)) • allOnes V := by
  ext v
  obtain ⟨i, rfl⟩ := σ.surjective v
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
  have hsum_cast : (∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) • braidRayGen σ k) (σ i) =
      ∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) * braidRayGen σ k (σ i) := by
    change (WithLp.equiv 2 (V → ℝ)
      (∑ k : Fin m, (y (σ k.succ) - y (σ k.castSucc)) • braidRayGen σ k)) (σ i) = _
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hsum_cast]
  have hterm (k : Fin m) : (y (σ k.succ) - y (σ k.castSucc)) * braidRayGen σ k (σ i) =
      if i.val ≤ k.val then y (σ k.castSucc) - y (σ k.succ) else 0 := by
    rw [braidRayGen_sigma]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter]
  let emb : ↥(Finset.Ico i.val m) ↪ Fin m :=
    ⟨fun k ↦ ⟨k.val, (Finset.mem_Ico.mp k.property).2⟩, fun _ _ h ↦ Subtype.ext
        (congrArg Fin.val h)⟩
  have hfilter : Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val) =
      (Finset.Ico i.val m).attach.map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨k.val, ⟨h, k.isLt⟩, rfl⟩,
      fun ⟨a, ha, hka⟩ ↦ by rw [← hka]; exact ha.1⟩
  rw [hfilter, Finset.sum_map]
  have hsum_Ico : ∑ k ∈ (Finset.Ico i.val m).attach,
      (y (σ ⟨k.val, Nat.lt_succ_of_lt (Finset.mem_Ico.mp k.property).2⟩) -
        y (σ ⟨k.val + 1, Nat.succ_lt_succ (Finset.mem_Ico.mp k.property).2⟩)) =
      y (σ i) - y (σ (Fin.last m)) := by
    let g : ℕ → ℝ := fun r ↦ if hr : r < m + 1 then y (σ ⟨r, hr⟩) else 0
    have hcongr : ∑ k ∈ (Finset.Ico i.val m).attach,
        (y (σ ⟨k.val, Nat.lt_succ_of_lt (Finset.mem_Ico.mp k.property).2⟩) -
          y (σ ⟨k.val + 1, Nat.succ_lt_succ (Finset.mem_Ico.mp k.property).2⟩)) =
        ∑ r ∈ Finset.Ico i.val m, (g r - g (r + 1)) := by
      rw [← Finset.sum_attach (Finset.Ico i.val m) fun r ↦ g r - g (r + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := (Finset.mem_Ico.mp k.property).2
      have hk1 : (k : ℕ) < m + 1 := Nat.lt_succ_of_lt hk
      have hk2 : (k : ℕ) + 1 < m + 1 := Nat.succ_lt_succ hk
      simp only [g, dite_eq_left hk1, dite_eq_left hk2]
    have hsub : ∑ r ∈ Finset.Ico i.val m, (g r - g (r + 1)) = g i.val - g m := by
      have h := Finset.sum_Ico_sub g (Nat.le_of_lt_succ i.isLt)
      calc
        ∑ r ∈ Finset.Ico i.val m, (g r - g (r + 1))
          = -∑ r ∈ Finset.Ico i.val m, (g (r + 1) - g r) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = -(g m - g i.val) := by rw [h]
        _ = g i.val - g m := by ring
    rw [hcongr, hsub]
    simp only [g, dite_eq_left i.isLt, dite_eq_left (Nat.lt_succ_self m)]
    rfl
  rw [show (∑ k ∈ (Finset.Ico i.val m).attach,
      (y (σ (emb k).castSucc) - y (σ (emb k).succ))) =
      ∑ k ∈ (Finset.Ico i.val m).attach,
        (y (σ ⟨k.val, Nat.lt_succ_of_lt (Finset.mem_Ico.mp k.property).2⟩) -
          y (σ ⟨k.val + 1, Nat.succ_lt_succ (Finset.mem_Ico.mp k.property).2⟩)) from rfl,
    hsum_Ico, sub_add_cancel]

/-- Conic characterization of `weylChamber σ`: `y ∈ weylChamber σ` iff `y` is a nonnegative
combination of `braidRayGen σ k` plus a scalar multiple of `allOnes V`. -/
theorem mem_weylChamber_iff_exists_nonneg_braidRayGen {V : Type*} {m : ℕ}
    (σ : Fin (m + 1) ≃ V) {y : EuclideanSpace ℝ V} :
    y ∈ weylChamber σ ↔
      ∃ (c : Fin m → ℝ) (a : ℝ), (∀ k, 0 ≤ c k) ∧
        y = (∑ k : Fin m, c k • braidRayGen σ k) + a • allOnes V := by
  constructor
  · intro hy
    refine ⟨fun k ↦ y (σ k.succ) - y (σ k.castSucc), y (σ (Fin.last m)),
      fun k ↦ sub_nonneg.mpr (hy (Fin.castSucc_le_succ k)),
      eq_sum_braidRayGen_add_smul_allOnes σ y⟩
  · rintro ⟨c, a, hc, rfl⟩
    change _ ∈ weylChamberPointedCone σ
    refine (weylChamberPointedCone σ).add_mem
      ((weylChamberPointedCone σ).sum_mem fun k _ ↦ ?_) (smul_allOnes_mem_weylChamber σ a)
    exact PointedCone.smul_mem _ (hc k) (braidRayGen_mem_weylChamber σ k)

/-- Conic characterization of the normalized section `{y ∈ weylChamber σ | y (σ (Fin.last m)) = 0}`:
it coincides with `PointedCone.hull ℝ (Set.range (braidRayGen σ))`. -/
theorem weylChamber_inter_last_eq_zero {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    {y ∈ weylChamber σ | y (σ (Fin.last m)) = 0} =
      (PointedCone.hull ℝ (Set.range (braidRayGen σ)) : Set (EuclideanSpace ℝ V)) := by
  ext y
  constructor
  · rintro ⟨hy, hlast⟩
    have hexp := eq_sum_braidRayGen_add_smul_allOnes σ y
    rw [hlast, zero_smul, add_zero] at hexp
    rw [hexp]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact PointedCone.smul_mem _ (sub_nonneg.mpr (hy (Fin.castSucc_le_succ k)))
      (PointedCone.subset_hull ⟨k, rfl⟩)
  · intro hy
    have hle : PointedCone.hull ℝ (Set.range (braidRayGen σ)) ≤
        weylChamberPointedCone σ ⊓ PointedCone.ofSubmodule
          (LinearMap.ker (EuclideanSpace.proj (σ (Fin.last m))).toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨braidRayGen_mem_weylChamber σ k, ?_⟩
      change braidRayGen σ k (σ (Fin.last m)) = 0
      exact braidRayGen_last_eq_zero (Nat.succ_pos m) σ k
    exact hle hy

/-- Linear independence of `Fin.snoc (braidRayGen σ) (allOnes V)` in `EuclideanSpace ℝ V`. -/
theorem linearIndependent_braidRayGen_snoc_allOnes {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    LinearIndependent ℝ (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
      Fin (m + 1) → EuclideanSpace ℝ V) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have ha : c (Fin.last m) = 0 := by
    have hval := congrArg (fun x : EuclideanSpace ℝ V ↦ x (σ (Fin.last m))) hc
    have hsum :
        (∑ i : Fin (m + 1),
            c i • (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
              Fin (m + 1) → EuclideanSpace ℝ V) i) (σ (Fin.last m)) =
          ∑ i : Fin (m + 1),
            c i * (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
              Fin (m + 1) → EuclideanSpace ℝ V) i (σ (Fin.last m)) := by
      change (WithLp.equiv 2 (V → ℝ) _) (σ (Fin.last m)) = _
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum, Fin.sum_univ_castSucc] at hval
    simp only [Fin.snoc_castSucc, Fin.snoc_last, allOnes_apply, mul_one] at hval
    have hzero : ∑ k : Fin m, c k.castSucc * braidRayGen σ k (σ (Fin.last m)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [not_le_of_gt k.isLt]
    rwa [hzero, zero_add] at hval
  have hcast (k : Fin m) : c k.castSucc = 0 := by
    have heq : ∑ j : Fin m, c j.castSucc • braidRayGen σ j = 0 := by
      have h1 := hc
      rw [Fin.sum_univ_castSucc] at h1
      simpa [Fin.snoc_castSucc, Fin.snoc_last, ha] using h1
    have h0 := congrArg (fun x : EuclideanSpace ℝ V ↦ x (σ k.castSucc)) heq
    have h1 := congrArg (fun x : EuclideanSpace ℝ V ↦ x (σ k.succ)) heq
    have hs (v : V) : (∑ j : Fin m, c j.castSucc • braidRayGen σ j) v =
        ∑ j : Fin m, c j.castSucc * braidRayGen σ j v := by
      change (WithLp.equiv 2 (V → ℝ) _) v = _
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hs, PiLp.zero_apply] at h0 h1
    have hdiff := congrArg₂ (· - ·) h1 h0
    rw [sub_zero, ← Finset.sum_sub_distrib] at hdiff
    have hterm (j : Fin m) :
        c j.castSucc * braidRayGen σ j (σ k.succ) -
          c j.castSucc * braidRayGen σ j (σ k.castSucc) =
          if j = k then c k.castSucc else 0 := by
      simp only [braidRayGen_sigma, Fin.val_succ, Fin.val_castSucc]
      by_cases hjk : j = k
      · subst hjk; simp
      · split_ifs with h1 h2 h2
        · ring
        · omega
        · omega
        · ring
    simp_rw [hterm] at hdiff
    simpa using hdiff
  intro i
  induction i using Fin.lastCases with
  | last => exact ha
  | cast k => exact hcast k

/-- Unimodular determinant `|det(u^{(σ,0)}, ..., u^{(σ,m-1)}, 1)| = 1` relative to any
enumeration `τ : Fin (m + 1) ≃ V`. -/
theorem abs_det_braidRayGen_snoc_allOnes {V : Type*} {m : ℕ} (σ τ : Fin (m + 1) ≃ V) :
    |(Matrix.of fun i j : Fin (m + 1) ↦
        (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
          Fin (m + 1) → EuclideanSpace ℝ V) j (τ i)).det| = 1 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦
      (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
        Fin (m + 1) → EuclideanSpace ℝ V) j (τ i)
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    M.submatrix (σ.trans τ.symm) (Equiv.refl (Fin (m + 1)))
  have hupper : N.IsUpperTriangular := by
    intro i j hij
    simp only [N, M, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply, Equiv.trans_apply,
      τ.apply_symm_apply]
    have hjlt : j.val < m := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt)
    let jf : Fin m := ⟨j.val, hjlt⟩
    have hj_eq : j = jf.castSucc := Fin.ext rfl
    rw [hj_eq, Fin.snoc_castSucc, braidRayGen_sigma]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Fin.lt_def.mp hij))
  have hdetN : N.det = ∏ i : Fin (m + 1), N i i := Matrix.det_of_isUpperTriangular hupper
  have hdiag (i : Fin (m + 1)) : |N i i| = 1 := by
    simp only [N, M, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply, Equiv.trans_apply,
      τ.apply_symm_apply]
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp
  calc
    |M.det| = |N.det| := (Matrix.abs_det_submatrix_equiv_equiv (σ.trans τ.symm)
      (Equiv.refl (Fin (m + 1))) M).symm
    _ = |∏ i : Fin (m + 1), N i i| := congrArg abs hdetN
    _ = ∏ i : Fin (m + 1), |N i i| := Finset.abs_prod Finset.univ (fun i ↦ N i i)
    _ = 1 := Finset.prod_eq_one fun i _ ↦ hdiag i

/-- Unimodular determinant `|det(u^{(σ,0)}, ..., u^{(σ,m-1)}, 1)| = 1` on `Fin (m + 1)`. -/
theorem abs_det_braidRayGen_snoc_allOnes_fin {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    |(Matrix.of fun i j : Fin (m + 1) ↦
        (Fin.snoc (fun k : Fin m ↦ braidRayGen (σ : Fin (m + 1) ≃ Fin (m + 1)) k)
          (allOnes (Fin (m + 1))) : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) j i).det| =
      1 :=
  abs_det_braidRayGen_snoc_allOnes (σ : Fin (m + 1) ≃ Fin (m + 1)) (Equiv.refl (Fin (m + 1)))

/-- The vectors `u^{(σ,0)}, ..., u^{(σ,m-1)}, 1` form an `ℝ`-basis of `EuclideanSpace ℝ V`. -/
noncomputable def braidRayGenSnocAllOnesBasis {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ V) :=
  Module.Basis.mk (linearIndependent_braidRayGen_snoc_allOnes σ) (by
    intro y _
    rw [eq_sum_braidRayGen_add_smul_allOnes σ y]
    refine Submodule.add_mem _
      (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.castSucc, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, by simp⟩)))

/-- Evaluation of the basis `braidRayGenSnocAllOnesBasis σ`. -/
@[simp, grind =]
theorem braidRayGenSnocAllOnesBasis_apply {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V)
    (i : Fin (m + 1)) :
    braidRayGenSnocAllOnesBasis σ i =
      (Fin.snoc (fun k : Fin m ↦ braidRayGen σ k) (allOnes V) :
        Fin (m + 1) → EuclideanSpace ℝ V) i := by
  simp [braidRayGenSnocAllOnesBasis]

/-- The integer all-ones vector `1 ∈ V → ℤ`. -/
@[expose] def allOnesInt (V : Type*) : V → ℤ :=
  fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.allOnesInt`. -/
theorem allOnesInt_def (V : Type*) : allOnesInt V = fun _ : V ↦ (1 : ℤ) := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.allOnesInt`. -/
@[simp, grind =]
theorem allOnesInt_apply (V : Type*) (v : V) : allOnesInt V v = 1 := rfl

/-- Integer canonical ray generator `u^{(σ,k)} ∈ V → ℤ` (`k : Fin (n - 1)`), satisfying
`u^{(σ,k)}_{σ(i)} = -1` for `i ≤ k` and `0` for `k < i`. -/
@[expose] def braidRayGenInt {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) : V → ℤ :=
  fun v ↦ if (σ.symm v).val ≤ k.val then (-1 : ℤ) else 0

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.braidRayGenInt`. -/
theorem braidRayGenInt_def {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) :
    braidRayGenInt σ k = fun v ↦ if (σ.symm v).val ≤ k.val then (-1 : ℤ) else 0 := rfl

/-- Coordinatewise evaluation of `PaperLib.GeneralizedPermutahedron.braidRayGenInt`. -/
@[simp, grind =]
theorem braidRayGenInt_apply {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) (v : V) :
    braidRayGenInt σ k v = if (σ.symm v).val ≤ k.val then (-1 : ℤ) else 0 := rfl

/-- Evaluation of `braidRayGenInt σ k` along `σ i`. -/
theorem braidRayGenInt_sigma {V : Type*} {n : ℕ} (σ : Fin n ≃ V) (k : Fin (n - 1)) (i : Fin n) :
    braidRayGenInt σ k (σ i) = if i.val ≤ k.val then (-1 : ℤ) else 0 := by
  simp [braidRayGenInt_apply]

/-- Unimodular integer determinant `|det(u^{(σ,0)}, ..., u^{(σ,m-1)}, 1)| = 1` relative to any
enumeration `τ : Fin (m + 1) ≃ V`. -/
theorem abs_det_braidRayGenInt_snoc_allOnes {V : Type*} {m : ℕ} (σ τ : Fin (m + 1) ≃ V) :
    |(Matrix.of fun i j : Fin (m + 1) ↦
        (Fin.snoc (fun k : Fin m ↦ braidRayGenInt σ k) (allOnesInt V) :
          Fin (m + 1) → V → ℤ) j (τ i)).det| = 1 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j ↦
      (Fin.snoc (fun k : Fin m ↦ braidRayGenInt σ k) (allOnesInt V) :
        Fin (m + 1) → V → ℤ) j (τ i)
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    M.submatrix (σ.trans τ.symm) (Equiv.refl (Fin (m + 1)))
  have hupper : N.IsUpperTriangular := by
    intro i j hij
    simp only [N, M, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply, Equiv.trans_apply,
      τ.apply_symm_apply]
    have hjlt : j.val < m := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt)
    let jf : Fin m := ⟨j.val, hjlt⟩
    have hj_eq : j = jf.castSucc := Fin.ext rfl
    rw [hj_eq, Fin.snoc_castSucc, braidRayGenInt_sigma]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Fin.lt_def.mp hij))
  have hdetN : N.det = ∏ i : Fin (m + 1), N i i := Matrix.det_of_isUpperTriangular hupper
  have hdiag (i : Fin (m + 1)) : |N i i| = 1 := by
    simp only [N, M, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply, Equiv.trans_apply,
      τ.apply_symm_apply]
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp
  calc
    |M.det| = |N.det| := (Matrix.abs_det_submatrix_equiv_equiv (σ.trans τ.symm)
      (Equiv.refl (Fin (m + 1))) M).symm
    _ = |∏ i : Fin (m + 1), N i i| := congrArg abs hdetN
    _ = ∏ i : Fin (m + 1), |N i i| := Finset.abs_prod Finset.univ (fun i ↦ N i i)
    _ = 1 := Finset.prod_eq_one fun i _ ↦ hdiag i

/-- The integer generator matrix `(u^{(σ,0)}, ..., u^{(σ,m-1)}, 1)` has unit determinant in `ℤ`. -/
theorem isUnit_det_braidRayGenInt_snoc_allOnes {V : Type*} {m : ℕ} (σ τ : Fin (m + 1) ≃ V) :
    IsUnit (Matrix.of fun i j : Fin (m + 1) ↦
        (Fin.snoc (fun k : Fin m ↦ braidRayGenInt σ k) (allOnesInt V) :
          Fin (m + 1) → V → ℤ) j (τ i)).det := by
  have habs := abs_det_braidRayGenInt_snoc_allOnes σ τ
  rw [Int.isUnit_iff]
  exact eq_or_eq_neg_of_abs_eq habs

/-- The integer vectors `(u^{(σ,0)}, ..., u^{(σ,m-1)}, 1)` form a `ℤ`-basis of `V → ℤ`. -/
noncomputable def braidRayGenIntSnocAllOnesBasis {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V) :
    Module.Basis (Fin (m + 1)) ℤ (V → ℤ) :=
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j ↦
      (Fin.snoc (fun k : Fin m ↦ braidRayGenInt σ k) (allOnesInt V) :
        Fin (m + 1) → V → ℤ) j (σ i)
  let hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_det_braidRayGenInt_snoc_allOnes σ σ)
  let eM : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin M) (Matrix.mulVecLin ↑hunit.unit⁻¹)
      (by
        rw [← Matrix.mulVecLin_mul, show M * ↑hunit.unit⁻¹ = 1 from by
          simpa [hunit.unit_spec] using hunit.unit.mul_inv, Matrix.mulVecLin_one])
      (by
        rw [← Matrix.mulVecLin_mul, show ↑hunit.unit⁻¹ * M = 1 from by
          simpa [hunit.unit_spec] using hunit.unit.inv_mul, Matrix.mulVecLin_one])
  let eσ : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (V → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ σ.symm
  (Pi.basisFun ℤ (Fin (m + 1))).map (eM.trans eσ)

/-- Evaluation of the `ℤ`-basis `braidRayGenIntSnocAllOnesBasis σ`. -/
@[simp, grind =]
theorem braidRayGenIntSnocAllOnesBasis_apply {V : Type*} {m : ℕ} (σ : Fin (m + 1) ≃ V)
    (j : Fin (m + 1)) :
    braidRayGenIntSnocAllOnesBasis σ j =
      (Fin.snoc (fun k : Fin m ↦ braidRayGenInt σ k) (allOnesInt V) :
        Fin (m + 1) → V → ℤ) j := by
  ext v
  simp [braidRayGenIntSnocAllOnesBasis, Matrix.mulVec_single, Function.swap]

end WeylChambers

/-! ### 4. Base polyhedron `G_z` and generalized permutahedra -/

section BasePolyhedronAndDef

/-- The supermodular base polyhedron
`G_z = {v ∈ EuclideanSpace ℝ V | ∑ e, v e = z univ ∧ ∀ S, z S ≤ ∑ e ∈ S, v e}`
associated with `z : Finset V → ℝ`. -/
@[expose] def basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    Set (EuclideanSpace ℝ V) :=
  {v : EuclideanSpace ℝ V | (∑ e : V, v e = z Finset.univ) ∧ ∀ S : Finset V, z S ≤ ∑ e ∈ S, v e}

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.basePolyhedron`. -/
theorem basePolyhedron_def {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    basePolyhedron z =
      {v : EuclideanSpace ℝ V | (∑ e : V, v e = z Finset.univ) ∧
        ∀ S : Finset V, z S ≤ ∑ e ∈ S, v e} := rfl

/-- Membership characterization for `PaperLib.GeneralizedPermutahedron.basePolyhedron`. -/
@[grind =]
theorem mem_basePolyhedron_iff {V : Type*} [Fintype V] {z : Finset V → ℝ}
    {v : EuclideanSpace ℝ V} :
    v ∈ basePolyhedron z ↔
      (∑ e : V, v e = z Finset.univ) ∧ ∀ S : Finset V, z S ≤ ∑ e ∈ S, v e := Iff.rfl

/-- Exact negation bridge between `PaperLib.GeneralizedPermutahedron.basePolyhedron z` and
the optimization base polyhedron `_root_.basePolyhedron (-z)`. -/
theorem mem_basePolyhedron_iff_neg_mem_submodular_basePolyhedron {V : Type*} [Fintype V]
    {z : Finset V → ℝ} {v : EuclideanSpace ℝ V} :
    v ∈ basePolyhedron z ↔ (-v.ofLp) ∈ _root_.basePolyhedron (fun S ↦ -z S) := by
  rw [mem_basePolyhedron_iff, _root_.mem_basePolyhedron_iff, _root_.mem_extendedPolymatroid_iff]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff, neg_inj]
  exact and_comm

/-- Every point `v ∈ basePolyhedron z` satisfies the singleton lower bound `z {e} ≤ v e`. -/
theorem le_apply_of_mem_basePolyhedron {V : Type*} [Fintype V] {z : Finset V → ℝ}
    {v : EuclideanSpace ℝ V} (hv : v ∈ basePolyhedron z) (e : V) :
    z {e} ≤ v e := by
  simpa using hv.2 {e}

/-- Every point `v ∈ basePolyhedron z` satisfies the complementary upper bound
`v e ≤ z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'}`. -/
theorem apply_le_of_mem_basePolyhedron {V : Type*} [Fintype V] [DecidableEq V] {z : Finset V → ℝ}
    {v : EuclideanSpace ℝ V} (hv : v ∈ basePolyhedron z) (e : V) :
    v e ≤ z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'} := by
  have htot := hv.1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ v i) (Finset.mem_univ e)] at htot
  have hrest : ∑ e' ∈ Finset.univ.erase e, z {e'} ≤ ∑ e' ∈ Finset.univ.erase e, v e' :=
    Finset.sum_le_sum fun e' _ ↦ le_apply_of_mem_basePolyhedron hv e'
  linarith

/-- `basePolyhedron z` is convex over `ℝ`. -/
theorem convex_basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    Convex ℝ (basePolyhedron z) := by
  intro x hx y hy a b ha hb hab
  rw [mem_basePolyhedron_iff] at hx hy ⊢
  refine ⟨?_, fun S ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    calc a * z Finset.univ + b * z Finset.univ = (a + b) * z Finset.univ := (add_mul _ _ _).symm
      _ = z Finset.univ := by rw [hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc z S = (a + b) * z S := by rw [hab, one_mul]
      _ = a * z S + b * z S := add_mul _ _ _
      _ ≤ a * ∑ e ∈ S, x e + b * ∑ e ∈ S, y e :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
          (mul_le_mul_of_nonneg_left (hy.2 S) hb)

/-- `basePolyhedron z` is closed in `EuclideanSpace ℝ V`. -/
theorem isClosed_basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    IsClosed (basePolyhedron z) := by
  have heq : basePolyhedron z =
      {v : EuclideanSpace ℝ V | ∑ e : V, v e = z Finset.univ} ∩
        ⋂ S : Finset V, {v : EuclideanSpace ℝ V | z S ≤ ∑ e ∈ S, v e} := by
    ext v; simp [mem_basePolyhedron_iff]
  rw [heq]
  have hsum_cont (S : Finset V) : Continuous (fun v : EuclideanSpace ℝ V ↦ ∑ e ∈ S, v e) :=
    continuous_finsetSum S fun e _ ↦ (EuclideanSpace.proj e).continuous
  exact (isClosed_eq (hsum_cont Finset.univ) continuous_const).inter
    (isClosed_iInter fun S ↦ isClosed_le continuous_const (hsum_cont S))

/-- `basePolyhedron z` is bounded in `EuclideanSpace ℝ V` for any `z`. -/
theorem isBounded_basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    Bornology.IsBounded (basePolyhedron z) := by
  classical
  let R : ℝ := ∑ e : V, (|z {e}| + |z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'}|)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ V)]
  refine ⟨R, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord (e : V) : ‖v e‖ ≤
      |z {e}| + |z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'}| := by
    have hlo : z {e} ≤ v e := le_apply_of_mem_basePolyhedron hv e
    have hhi : v e ≤ z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'} :=
      apply_le_of_mem_basePolyhedron hv e
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -|z {e}| ≤ z {e} := neg_abs_le (z {e})
      have h2 : 0 ≤ |z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'}| := abs_nonneg _
      linarith
    · have h1 : z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'} ≤
          |z Finset.univ - ∑ e' ∈ Finset.univ.erase e, z {e'}| := le_abs_self _
      have h2 : 0 ≤ |z {e}| := abs_nonneg _
      linarith
  have hnorm_le : ‖v‖ ≤ ∑ e : V, ‖v e‖ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun e ↦ ‖v e‖)
        fun _ _ ↦ norm_nonneg _⟩
  exact hnorm_le.trans (Finset.sum_le_sum fun e _ ↦ hcoord e)

/-- `basePolyhedron z` is compact in `EuclideanSpace ℝ V` for any `z`. -/
theorem isCompact_basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    IsCompact (basePolyhedron z) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_basePolyhedron z) (isBounded_basePolyhedron z)

/-- `basePolyhedron z` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_basePolyhedron {V : Type*} [Fintype V] (z : Finset V → ℝ) :
    TauCeti.IsConvexPolyhedron (basePolyhedron z) := by
  classical
  let gTop : EuclideanSpace ℝ V →ᴬ[ℝ] ℝ :=
    (innerSL ℝ (allOnes V)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (z Finset.univ)
  let gBot : EuclideanSpace ℝ V →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ _ (z Finset.univ) - (innerSL ℝ (allOnes V)).toContinuousAffineMap
  let indVec (S : Finset V) : EuclideanSpace ℝ V :=
    WithLp.toLp 2 (fun e : V ↦ if e ∈ S then (-1 : ℝ) else 0)
  let gSub (S : Finset V) : EuclideanSpace ℝ V →ᴬ[ℝ] ℝ :=
    (innerSL ℝ (indVec S)).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (z S)
  let g : Option (Bool × Finset V) → (EuclideanSpace ℝ V →ᴬ[ℝ] ℝ)
    | none => gTop
    | some (true, _) => gBot
    | some (false, S) => gSub S
  rw [TauCeti.isConvexPolyhedron_iff]
  let idxEquiv := (Fintype.equivFin (Option (Bool × Finset V))).symm
  refine ⟨Fintype.card (Option (Bool × Finset V)), fun j ↦ g (idxEquiv j), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, mem_basePolyhedron_iff]
  have hinner_ind (S : Finset V) : ⟪indVec S, v⟫ = -∑ e ∈ S, v e := by
    simp only [PiLp.inner_apply, indVec, Real.inner_apply, ite_mul, zero_mul, neg_one_mul]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
  constructor
  · intro ⟨htot, hS⟩ j
    cases hj : idxEquiv j with
    | none => simp [g, gTop, htot]
    | some p =>
      rcases p with ⟨b, S⟩
      cases b with
      | true => simp [g, gBot, htot]
      | false =>
        simp only [g, gSub, ContinuousAffineMap.add_apply,
          ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
          ContinuousAffineMap.coe_const, Function.const_apply, hinner_ind]
        linarith [hS S]
  · intro hv
    have h1 : gTop v ≤ 0 := by simpa [g] using hv (idxEquiv.symm none)
    have h2 : gBot v ≤ 0 := by simpa [g] using hv (idxEquiv.symm (some (true, ∅)))
    have htot : ∑ e : V, v e = z Finset.univ := by
      simp only [gTop, gBot, ContinuousAffineMap.sub_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, inner_allOnes_left] at h1 h2
      linarith
    refine ⟨htot, fun S ↦ ?_⟩
    have h3 := hv (idxEquiv.symm (some (false, S)))
    simp only [Equiv.apply_symm_apply, g, gSub, ContinuousAffineMap.add_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, hinner_ind] at h3
    linarith

/-- A nonempty polytope `P ⊂ EuclideanSpace ℝ V` is a **generalized permutahedron** if its normal
fan is coarsened by the braid arrangement: every Weyl chamber `weylChamber σ` is contained in the
normal cone `Convex.normalCone P {w}` of some point `w ∈ P`. -/
@[expose] def IsGeneralizedPermutahedron {V : Type*} [Fintype V]
    (P : Set (EuclideanSpace ℝ V)) : Prop :=
  Convex.IsPolytope P ∧ P.Nonempty ∧
    ∀ σ : Fin (Fintype.card V) ≃ V, ∃ w ∈ P, weylChamber σ ⊆ Convex.normalCone P {w}

/-- Definitional unfolding of `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron`. -/
theorem isGeneralizedPermutahedron_def {V : Type*} [Fintype V] (P : Set (EuclideanSpace ℝ V)) :
    IsGeneralizedPermutahedron P = (Convex.IsPolytope P ∧ P.Nonempty ∧
      ∀ σ : Fin (Fintype.card V) ≃ V, ∃ w ∈ P, weylChamber σ ⊆ Convex.normalCone P {w}) := rfl

/-- Characterization of `PaperLib.GeneralizedPermutahedron.IsGeneralizedPermutahedron`. -/
@[grind =]
theorem isGeneralizedPermutahedron_iff {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} :
    IsGeneralizedPermutahedron P ↔ Convex.IsPolytope P ∧ P.Nonempty ∧
      ∀ σ : Fin (Fintype.card V) ≃ V, ∃ w ∈ P, weylChamber σ ⊆ Convex.normalCone P {w} := Iff.rfl

/-- Every generalized permutahedron is a convex polytope. -/
theorem IsGeneralizedPermutahedron.isPolytope {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) : Convex.IsPolytope P :=
  hP.1

/-- Every generalized permutahedron is nonempty. -/
theorem IsGeneralizedPermutahedron.nonempty {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) : P.Nonempty :=
  hP.2.1

/-- A set `P ⊆ EuclideanSpace ℝ V` has constant coordinate sum if and only if the lineality
subspace `linealitySpan V` is orthogonal to `vectorSpan ℝ P`. -/
theorem exists_sum_eq_iff_linealitySpan_le_orthogonal_vectorSpan {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} :
    (∃ c : ℝ, ∀ x ∈ P, ∑ v : V, x v = c) ↔ linealitySpan V ≤ (vectorSpan ℝ P)ᗮ := by
  constructor
  · rintro ⟨c, hc⟩
    rw [linealitySpan_def, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_orthogonal]
    intro u hu
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, allOnes V⟫ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      dsimp only
      rw [vsub_eq_sub, inner_sub_left, inner_allOnes_right, inner_allOnes_right,
        hc x hx, hc y hy, sub_self]
    · exact inner_zero_left _
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx
      rw [inner_smul_left, hx, mul_zero]
  · intro h
    rcases P.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · refine ⟨∑ v : V, w v, fun x hx ↦ ?_⟩
      have hall : allOnes V ∈ (vectorSpan ℝ P)ᗮ :=
        h (mem_linealitySpan_iff.mpr ⟨1, one_smul _ _⟩)
      have hzero : ⟪x -ᵥ w, allOnes V⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hall (x -ᵥ w) (vsub_mem_vectorSpan ℝ hx hw)
      rw [vsub_eq_sub, inner_sub_left, inner_allOnes_right, inner_allOnes_right] at hzero
      linarith

/-- Every generalized permutahedron has constant coordinate sum `∑ v, x v` across all points
`x ∈ P`. -/
theorem IsGeneralizedPermutahedron.exists_sum_eq {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) :
    ∃ c : ℝ, ∀ x ∈ P, ∑ v : V, x v = c := by
  let σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨w, hwP, hw⟩ := hP.2.2 σ
  refine ⟨∑ v : V, w v, fun x hxP ↦ ?_⟩
  have h1 := (Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hwP)).mp
    (hw (smul_allOnes_mem_weylChamber σ 1)) w rfl x hxP
  have hn1 := (Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hwP)).mp
    (hw (smul_allOnes_mem_weylChamber σ (-1))) w rfl x hxP
  simp only [one_smul, neg_smul, inner_neg_right, inner_allOnes_right, neg_le_neg_iff] at h1 hn1
  exact le_antisymm h1 hn1

/-- Every generalized permutahedron has a unique constant coordinate sum `∑ v, x v` across all
points `x ∈ P`. -/
theorem IsGeneralizedPermutahedron.existsUnique_sum_eq {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) :
    ∃! c : ℝ, ∀ x ∈ P, ∑ v : V, x v = c := by
  obtain ⟨c, hc⟩ := hP.exists_sum_eq
  obtain ⟨w, hw⟩ := hP.nonempty
  exact ⟨c, hc, fun c' hc' ↦ (hc' w hw).symm.trans (hc w hw)⟩

/-- For every generalized permutahedron `P`, the lineality subspace `linealitySpan V` is
orthogonal to `vectorSpan ℝ P`. -/
theorem IsGeneralizedPermutahedron.linealitySpan_le_orthogonal_vectorSpan {V : Type*} [Fintype V]
    {P : Set (EuclideanSpace ℝ V)} (hP : IsGeneralizedPermutahedron P) :
    linealitySpan V ≤ (vectorSpan ℝ P)ᗮ :=
  exists_sum_eq_iff_linealitySpan_le_orthogonal_vectorSpan.mp hP.exists_sum_eq

end BasePolyhedronAndDef

end PaperLib.GeneralizedPermutahedron
