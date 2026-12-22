module

public import PaperLib.AlgebraicTopology.Equivariant.AugComplex.Basic
public import PaperLib.Geometry.Convex.Polytope.SubdivisionParity
public import PaperLib.Geometry.Convex.SphericalPolytope.Refinement
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Two
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Subdivision-Invariant Polyhedral Chain Complexes on Unit Spheres

Subdivision-invariant $\mathbb{F}_2$-polyhedral chain complexes on unit spheres
`Metric.sphere (0 : E) 1` in real inner product spaces, built on
`PaperLib.Geometry.Convex.SphericalPolytope.Refinement`,
`PaperLib.Geometry.Convex.Polytope.SubdivisionParity`, and
`PaperLib.AlgebraicTopology.Equivariant.AugComplex.Basic`:

- **Free chains, subdivision submodule, and quotient (`Convex.FreeSphericalChain`,
  `Convex.subdivisionGen`, `Convex.subdivisionSubmodule`, `Convex.SphericalPolyChain`,
  `Convex.polyQuotMap`, `Convex.polyClass`, `Convex.polyQuotMapLift`)**:
  quotient of the free `ZMod 2`-vector space on spherical `j`-polytopes by face-to-face
  subdivision relations, universal lifting property, and dimension vanishing for
  `Module.finrank ℝ E ≤ j`.
- **Refinement multiplicity and coefficient criterion (`Convex.refinementCoeff`,
  `Convex.topCellsOfComplex`, `Convex.polyQuotMap_eq_sum_topCellsOfComplex`,
  `Convex.polyQuotMap_eq_iff_refinementCoeff_eq`,
  `Convex.polyQuotMap_eq_iff_exists_commonRefinement`,
  `Convex.exists_commonSphericalRefinement_of_chains`, `Convex.polyClass_ne_zero`)**:
  common-refinement expansion, exact criterion for quotient equality via refinement
  multiplicities modulo `2`, and nonvanishing of every spherical polytope class `[P] ≠ 0`.
- **Polyhedral boundary and augmentation (`Convex.polyBoundary`, `Convex.polyAug`,
  `Convex.subdivisionSubmodule_zero_eq_bot`, `Convex.card_facetsFinset_one`)**:
  subdivision invariance via `Convex.isPolyhedralSubdivision_affineModelSubdivision` and
  `Convex.sum_subdivision_facets_of_add_self_eq_zero`, double-boundary vanishing `∂² = 0` via the
  diamond property (`Convex.sum_facet_facets_eq_zero_of_add_self_eq_zero`), `2`-vertex facet count
  for spherical `1`-polytopes via `Convex.ncard_faces_between_eq_two`, and augmentation vanishing
  on `1`-boundaries.
- **Antipodal involution, bundled complex, and norm exactness (`Convex.polyAntipodalMap`,
  `Convex.sphericalPolyComplex`, `Convex.ker_normOp_sphericalPolyComplex`)**:
  realization as an `AlgebraicTopology.ZModTwoAugComplex` and exactness of the antipodal norm
  operator `ν_j = id + (A)_#` via antipodally invariant common refinements.
- **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  nonvanishing of `polyClass orthantSphericalPolytopeFinTwo` and its boundary, augmentation
  vanishing, and vanishing in degrees `2 ≤ j`.

## Main declarations

- `Convex.FreeSphericalChain`, `Convex.subdivisionGen`, `Convex.subdivisionSubmodule`,
  `Convex.subdivisionGen_mem_subdivisionSubmodule`, `Convex.SphericalPolyChain`,
  `Convex.polyQuotMap`, `Convex.polyClass`, `Convex.polyQuotMap_surjective`,
  `Convex.polyQuotMap_single`, `Convex.polyQuotMap_eq_zero_iff`, `Convex.polyClass_subdivision`,
  `Convex.polyQuotMap_lhom_ext`, `Convex.polyQuotMapLift`, `Convex.polyQuotMapLift_polyClass`,
  `Convex.isEmpty_sphericalPolytope_of_finrank_le`,
  `Convex.subsingleton_sphericalPolyChain_of_finrank_le`.
- `Convex.refinementCoeff`, `Convex.topCellsOfComplex`,
  `Convex.polyQuotMap_eq_sum_topCellsOfComplex`, `Convex.polyQuotMap_eq_iff_refinementCoeff_eq`,
  `Convex.polyQuotMap_eq_iff_exists_commonRefinement`,
  `Convex.exists_commonSphericalRefinement_of_chains`, `Convex.polyClass_ne_zero`.
- `Convex.polyBoundary`, `Convex.polyBoundary_polyClass`,
  `Convex.polyBoundary_comp_polyBoundary`, `Convex.polyBoundary_polyBoundary_apply`.
- `Convex.subdivisionSubmodule_zero_eq_bot`, `Convex.polyAug`, `Convex.polyAug_polyClass`,
  `Convex.card_facetsFinset_one`, `Convex.polyAug_comp_polyBoundary`,
  `Convex.polyAug_polyBoundary_apply`.
- `Convex.polyAntipodalMap`, `Convex.polyAntipodalMap_polyClass`,
  `Convex.polyAntipodalMap_comp_polyAntipodalMap`, `Convex.polyAntipodalMap_polyAntipodalMap`,
  `Convex.polyBoundary_comp_polyAntipodalMap`, `Convex.polyAug_comp_polyAntipodalMap`,
  `Convex.sphericalPolyComplex`, `Convex.ker_normOp_sphericalPolyComplex`.
- `Convex.polyClass_orthantSphericalPolytopeFinTwo_ne_zero`,
  `Convex.polyBoundary_polyClass_orthantSphericalPolytopeFinTwo_ne_zero`,
  `Convex.polyAug_polyBoundary_orthantSphericalPolytopeFinTwo`,
  `Convex.subsingleton_sphericalPolyChain_finTwo_of_two_le`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

private lemma zmod2_add_self' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma zmod2_add_eq_zero_iff' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M} :
    x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_add_self' x⟩
  calc x = x + (y + y) := by rw [zmod2_add_self', add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma submodule_fg_span_of_cone_fg' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : PointedCone ℝ E} (hFG : C.FG) : (Submodule.span ℝ (C : Set E)).FG := by
  obtain ⟨s, hs⟩ := hFG
  rw [show Submodule.span ℝ (C : Set E) = Submodule.span ℝ (s : Set E) from by
    rw [← hs]; exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ (s : Set E)]
  exact Submodule.fg_span s.finite_toSet

private lemma isFaceOf_fg' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C D : PointedCone ℝ E} (hD : D.IsFaceOf C) (hC : C.FG) : D.FG := by
  obtain ⟨s, hs⟩ := hC; rw [hD.eq_hull_inter_of_eq_hull hs.symm]
  exact Submodule.fg_span (s.finite_toSet.inter_of_left _)

/-! ### 1. Free spherical chains, subdivision submodule, and quotient -/

section ChainDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The free `ZMod 2`-vector space on spherical `j`-polytopes in `E`. -/
abbrev FreeSphericalChain (j : ℕ) := SphericalPolytope E j →₀ ZMod 2

variable {E}

/-- The subdivision relation generator `⟨P⟩ + ∑ Q ∈ s, ⟨Q⟩` in `FreeSphericalChain E j`. -/
noncomputable def subdivisionGen {j : ℕ} (P : SphericalPolytope E j)
    (s : Finset (SphericalPolytope E j)) : FreeSphericalChain E j :=
  Finsupp.single P 1 + ∑ Q ∈ s, Finsupp.single Q 1

/-- Definitional unfolding of `Convex.subdivisionGen`. -/
theorem subdivisionGen_def {j : ℕ} (P : SphericalPolytope E j)
    (s : Finset (SphericalPolytope E j)) :
    subdivisionGen P s = Finsupp.single P 1 + ∑ Q ∈ s, Finsupp.single Q 1 := rfl

variable (E)

/-- The `ZMod 2`-submodule of `FreeSphericalChain E j` generated by all face-to-face spherical
subdivision relations `subdivisionGen P s`. -/
noncomputable def subdivisionSubmodule (j : ℕ) : Submodule (ZMod 2) (FreeSphericalChain E j) :=
  Submodule.span (ZMod 2)
    {z | ∃ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
      IsSphericalSubdivision P s ∧ z = subdivisionGen P s}

/-- Definitional unfolding of `Convex.subdivisionSubmodule`. -/
theorem subdivisionSubmodule_def (j : ℕ) :
    subdivisionSubmodule E j =
      Submodule.span (ZMod 2)
        {z | ∃ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
          IsSphericalSubdivision P s ∧ z = subdivisionGen P s} := rfl

variable {E} in
/-- Every face-to-face spherical subdivision relation belongs to `subdivisionSubmodule E j`. -/
theorem subdivisionGen_mem_subdivisionSubmodule {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hs : IsSphericalSubdivision P s) :
    subdivisionGen P s ∈ subdivisionSubmodule E j :=
  Submodule.subset_span ⟨P, s, hs, rfl⟩

/-- The subdivision-invariant polyhedral `j`-chain space `C_j^{\mathrm{poly}}(S(E); \mathbb{F}_2)`
obtained by quotienting `FreeSphericalChain E j` by `subdivisionSubmodule E j`. -/
def SphericalPolyChain (j : ℕ) := FreeSphericalChain E j ⧸ subdivisionSubmodule E j

/-- The `AddCommGroup` instance on `SphericalPolyChain E j`. -/
noncomputable instance instAddCommGroupSphericalPolyChain (j : ℕ) :
    AddCommGroup (SphericalPolyChain E j) :=
  inferInstanceAs (AddCommGroup (FreeSphericalChain E j ⧸ subdivisionSubmodule E j))

/-- The `Module (ZMod 2)` instance on `SphericalPolyChain E j`. -/
noncomputable instance instModuleZModTwoSphericalPolyChain (j : ℕ) :
    Module (ZMod 2) (SphericalPolyChain E j) :=
  inferInstanceAs (Module (ZMod 2) (FreeSphericalChain E j ⧸ subdivisionSubmodule E j))

/-- The canonical `ZMod 2`-linear quotient map from free spherical `j`-chains onto
`SphericalPolyChain E j`. -/
noncomputable def polyQuotMap (j : ℕ) : FreeSphericalChain E j →ₗ[ZMod 2] SphericalPolyChain E j :=
  (subdivisionSubmodule E j).mkQ

/-- Definitional unfolding of `Convex.polyQuotMap`. -/
theorem polyQuotMap_def (j : ℕ) : polyQuotMap E j = (subdivisionSubmodule E j).mkQ := rfl

/-- The quotient map `polyQuotMap E j` is surjective. -/
theorem polyQuotMap_surjective (j : ℕ) : Function.Surjective (polyQuotMap E j) :=
  Submodule.mkQ_surjective (subdivisionSubmodule E j)

variable {E}

/-- The quotient class `[P] ∈ SphericalPolyChain E j` of a spherical `j`-polytope `P`. -/
noncomputable def polyClass {j : ℕ} (P : SphericalPolytope E j) : SphericalPolyChain E j :=
  polyQuotMap E j (Finsupp.single P 1)

/-- Definitional unfolding of `Convex.polyClass`. -/
theorem polyClass_def {j : ℕ} (P : SphericalPolytope E j) :
    polyClass P = polyQuotMap E j (Finsupp.single P 1) := rfl

@[simp] theorem polyQuotMap_single {j : ℕ} (P : SphericalPolytope E j) (a : ZMod 2) :
    polyQuotMap E j (Finsupp.single P a) = a • polyClass P := by
  have hsing : Finsupp.single P a = a • Finsupp.single P (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsing, map_smul, polyClass_def]

/-- A free chain vanishes in `SphericalPolyChain E j` iff it lies in `subdivisionSubmodule E j`. -/
theorem polyQuotMap_eq_zero_iff {j : ℕ} {z : FreeSphericalChain E j} :
    polyQuotMap E j z = 0 ↔ z ∈ subdivisionSubmodule E j := by
  change (subdivisionSubmodule E j).mkQ z = 0 ↔ z ∈ subdivisionSubmodule E j
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- In `SphericalPolyChain E j`, the class of `P` equals the sum of the classes of the pieces in
any face-to-face spherical subdivision of `P`. -/
theorem polyClass_subdivision {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hs : IsSphericalSubdivision P s) :
    polyClass P = ∑ Q ∈ s, polyClass Q := by
  have hzero : polyQuotMap E j (subdivisionGen P s) = 0 :=
    polyQuotMap_eq_zero_iff.mpr (subdivisionGen_mem_subdivisionSubmodule hs)
  rw [subdivisionGen_def, map_add, map_sum, ← polyClass_def] at hzero
  have hsum : ∑ Q ∈ s, polyQuotMap E j (Finsupp.single Q 1) = ∑ Q ∈ s, polyClass Q :=
    Finset.sum_congr rfl fun Q _ ↦ (polyClass_def Q).symm
  rw [hsum] at hzero
  exact zmod2_add_eq_zero_iff'.mp hzero

/-- Two `ZMod 2`-linear maps out of `SphericalPolyChain E j` agree iff they agree on every
`polyClass P`. -/
theorem polyQuotMap_lhom_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] {j : ℕ}
    {f g : SphericalPolyChain E j →ₗ[ZMod 2] M}
    (h : ∀ P : SphericalPolytope E j, f (polyClass P) = g (polyClass P)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := polyQuotMap_surjective E j x
  conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
  conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [polyQuotMap_single, map_smul, map_smul, h P]

/-- Any subdivision-invariant function `g : SphericalPolytope E j → M` induces a `ZMod 2`-linear
combination vanishing on `subdivisionSubmodule E j`. -/
theorem subdivisionSubmodule_le_ker_of_invariant {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {j : ℕ} (g : SphericalPolytope E j → M)
    (hg : ∀ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
      IsSphericalSubdivision P s → g P = ∑ Q ∈ s, g Q) :
    subdivisionSubmodule E j ≤ LinearMap.ker (Finsupp.linearCombination (ZMod 2) g) := by
  rw [subdivisionSubmodule_def, Submodule.span_le]
  rintro z ⟨P, s, hs, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, subdivisionGen_def, map_add, map_sum,
    Finsupp.linearCombination_single, one_smul]
  have hsum : ∑ Q ∈ s, (Finsupp.linearCombination (ZMod 2) g) (Finsupp.single Q 1) =
      ∑ Q ∈ s, g Q := Finset.sum_congr rfl fun Q _ ↦ by
    rw [Finsupp.linearCombination_single, one_smul]
  rw [hsum, hg P s hs, zmod2_add_self']

/-- Universal lifting of a subdivision-invariant function `g : SphericalPolytope E j → M` to a
`ZMod 2`-linear map `SphericalPolyChain E j →ₗ[ZMod 2] M`. -/
noncomputable def polyQuotMapLift {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {j : ℕ}
    (g : SphericalPolytope E j → M)
    (hg : ∀ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
      IsSphericalSubdivision P s → g P = ∑ Q ∈ s, g Q) :
    SphericalPolyChain E j →ₗ[ZMod 2] M :=
  (subdivisionSubmodule E j).liftQ (Finsupp.linearCombination (ZMod 2) g)
    (subdivisionSubmodule_le_ker_of_invariant g hg)

/-- Definitional unfolding of `Convex.polyQuotMapLift`. -/
theorem polyQuotMapLift_def {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {j : ℕ}
    (g : SphericalPolytope E j → M)
    (hg : ∀ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
      IsSphericalSubdivision P s → g P = ∑ Q ∈ s, g Q) :
    polyQuotMapLift g hg =
      (subdivisionSubmodule E j).liftQ (Finsupp.linearCombination (ZMod 2) g)
        (subdivisionSubmodule_le_ker_of_invariant g hg) := rfl

@[simp] theorem polyQuotMapLift_polyClass {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {j : ℕ} (g : SphericalPolytope E j → M)
    (hg : ∀ (P : SphericalPolytope E j) (s : Finset (SphericalPolytope E j)),
      IsSphericalSubdivision P s → g P = ∑ Q ∈ s, g Q)
    (P : SphericalPolytope E j) :
    polyQuotMapLift g hg (polyClass P) = g P := by
  rw [polyQuotMapLift_def, polyClass_def, polyQuotMap_def]
  change ((subdivisionSubmodule E j).liftQ (Finsupp.linearCombination (ZMod 2) g)
    (subdivisionSubmodule_le_ker_of_invariant g hg))
      ((subdivisionSubmodule E j).mkQ (Finsupp.single P 1)) = g P
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end ChainDef

section DimVanishing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- There are no spherical `j`-polytopes in `E` whenever `Module.finrank ℝ E ≤ j`. -/
theorem isEmpty_sphericalPolytope_of_finrank_le {j : ℕ} (hj : Module.finrank ℝ E ≤ j) :
    IsEmpty (SphericalPolytope E j) := ⟨fun P ↦ by
  have hdim := P.finrank_span_cone
  have hle : Module.finrank ℝ (Submodule.span ℝ (P.cone : Set E)) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  omega⟩

/-- The polyhedral chain space `SphericalPolyChain E j` is a subsingleton whenever
`Module.finrank ℝ E ≤ j`. -/
theorem subsingleton_sphericalPolyChain_of_finrank_le {j : ℕ} (hj : Module.finrank ℝ E ≤ j) :
    Subsingleton (SphericalPolyChain E j) := ⟨fun x y ↦ by
  have hI : IsEmpty (SphericalPolytope E j) := isEmpty_sphericalPolytope_of_finrank_le hj
  obtain ⟨a, rfl⟩ := polyQuotMap_surjective E j x
  obtain ⟨b, rfl⟩ := polyQuotMap_surjective E j y
  have hab : a = b := Finsupp.ext fun P ↦ False.elim (hI.false P)
  rw [hab]⟩

end DimVanishing

/-! ### 2. Refinement multiplicity and coefficient criterion -/

section RefinementCoeff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The refinement multiplicity `μ_z(Q) ∈ ZMod 2` of a cell `Q` in a free spherical chain `z`,
summing the coefficients `z P` over all `P ∈ z.support` containing `Q`. -/
noncomputable def refinementCoeff {j : ℕ} (z : FreeSphericalChain E j)
    (Q : SphericalPolytope E j) : ZMod 2 :=
  ∑ P ∈ z.support, @ite _ ((Q : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (z P) 0

/-- Definitional unfolding of `Convex.refinementCoeff`. -/
theorem refinementCoeff_def {j : ℕ} (z : FreeSphericalChain E j) (Q : SphericalPolytope E j) :
    refinementCoeff z Q =
      ∑ P ∈ z.support,
        @ite _ ((Q : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (z P) 0 := rfl

private lemma refinementCoeff_eq_linearCombination {j : ℕ} (z : FreeSphericalChain E j)
    (Q : SphericalPolytope E j) :
    refinementCoeff z Q =
      Finsupp.linearCombination (ZMod 2)
        (fun P : SphericalPolytope E j ↦
          @ite _ ((Q : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (1 : ZMod 2) 0)
        z := by
  classical
  rw [refinementCoeff_def, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs <;> simp

@[simp] theorem refinementCoeff_zero {j : ℕ} (Q : SphericalPolytope E j) :
    refinementCoeff (0 : FreeSphericalChain E j) Q = 0 := by
  rw [refinementCoeff_eq_linearCombination, map_zero]

@[simp] theorem refinementCoeff_add {j : ℕ} (z₁ z₂ : FreeSphericalChain E j)
    (Q : SphericalPolytope E j) :
    refinementCoeff (z₁ + z₂) Q = refinementCoeff z₁ Q + refinementCoeff z₂ Q := by
  rw [refinementCoeff_eq_linearCombination, refinementCoeff_eq_linearCombination,
    refinementCoeff_eq_linearCombination, map_add]

@[simp] theorem refinementCoeff_smul {j : ℕ} (c : ZMod 2) (z : FreeSphericalChain E j)
    (Q : SphericalPolytope E j) :
    refinementCoeff (c • z) Q = c * refinementCoeff z Q := by
  rw [refinementCoeff_eq_linearCombination, refinementCoeff_eq_linearCombination, map_smul,
    smul_eq_mul]

@[simp] theorem refinementCoeff_single {j : ℕ} (P Q : SphericalPolytope E j) (a : ZMod 2) :
    refinementCoeff (Finsupp.single P a) Q =
      @ite _ ((Q : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) a 0 := by
  classical
  rw [refinementCoeff_eq_linearCombination, Finsupp.linearCombination_single, smul_eq_mul]
  split_ifs <;> simp

/-- The finite set of `j`-dimensional cells of a spherical complex `K`. -/
noncomputable def topCellsOfComplex (K : Finset (Σ k, SphericalPolytope E k)) (j : ℕ) :
    Finset (SphericalPolytope E j) := by
  classical
  let S : Set (SphericalPolytope E j) := {Q | ⟨j, Q⟩ ∈ K}
  let ι : SphericalPolytope E j → Σ k, SphericalPolytope E k := fun Q ↦ ⟨j, Q⟩
  have hι : Function.Injective ι := fun Q₁ Q₂ h ↦ SetLike.coe_injective
    (by simpa [ι] using congrArg (fun q : Σ k, SphericalPolytope E k ↦ (q.2 : Set E)) h)
  exact (K.finite_toSet.preimage hι.injOn : S.Finite).toFinset

/-- Definitional unfolding of `Convex.topCellsOfComplex`. -/
theorem topCellsOfComplex_def (K : Finset (Σ k, SphericalPolytope E k)) (j : ℕ) :
    topCellsOfComplex K j = by
      classical
      let S : Set (SphericalPolytope E j) := {Q | ⟨j, Q⟩ ∈ K}
      let ι : SphericalPolytope E j → Σ k, SphericalPolytope E k := fun Q ↦ ⟨j, Q⟩
      have hι : Function.Injective ι := fun Q₁ Q₂ h ↦ SetLike.coe_injective
        (by simpa [ι] using congrArg (fun q : Σ k, SphericalPolytope E k ↦ (q.2 : Set E)) h)
      exact (K.finite_toSet.preimage hι.injOn : S.Finite).toFinset := rfl

@[simp, grind =] theorem mem_topCellsOfComplex_iff {K : Finset (Σ k, SphericalPolytope E k)}
    {j : ℕ} {Q : SphericalPolytope E j} :
    Q ∈ topCellsOfComplex K j ↔ ⟨j, Q⟩ ∈ K := by
  classical simp [topCellsOfComplex]

/-- If `K` is a spherical complex subdividing every polytope in `z.support`, then
`polyQuotMap E j z` expands over `topCellsOfComplex K j` with coefficients `refinementCoeff z Q`. -/
theorem polyQuotMap_eq_sum_topCellsOfComplex {K : Finset (Σ k, SphericalPolytope E k)} {j : ℕ}
    {z : FreeSphericalChain E j} (_ : IsSphericalComplex K)
    (hsub : ∀ P ∈ z.support, IsSphericalSubdivision P (subdivisionPieces K P)) :
    polyQuotMap E j z = ∑ Q ∈ topCellsOfComplex K j, refinementCoeff z Q • polyClass Q := by
  classical
  calc
    polyQuotMap E j z
      = polyQuotMap E j (∑ P ∈ z.support, Finsupp.single P (z P)) := by
          conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    _ = ∑ P ∈ z.support, z P • polyClass P := by
          rw [map_sum]; exact Finset.sum_congr rfl fun P _ ↦ polyQuotMap_single P (z P)
    _ = ∑ P ∈ z.support, z P • ∑ Q ∈ subdivisionPieces K P, polyClass Q :=
          Finset.sum_congr rfl fun P hP ↦ by rw [polyClass_subdivision (hsub P hP)]
    _ = ∑ P ∈ z.support, ∑ Q ∈ topCellsOfComplex K j,
          (if (Q : Set E) ⊆ (P : Set E) then z P else 0) • polyClass Q := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.smul_sum]
          have hfilt : subdivisionPieces K P =
              (topCellsOfComplex K j).filter fun Q : SphericalPolytope E j ↦
                (Q : Set E) ⊆ (P : Set E) := by
            ext Q; simp [mem_subdivisionPieces_iff, mem_topCellsOfComplex_iff]
          rw [hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ Q ∈ topCellsOfComplex K j, refinementCoeff z Q • polyClass Q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Q _ ↦ by rw [refinementCoeff_def, Finset.sum_smul]

end RefinementCoeff

section CoefficientCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Construction of an antipodally invariant spherical complex subdividing all polytopes appearing
in two free chains `z` and `z'`. -/
theorem exists_commonSphericalRefinement_of_chains {j : ℕ} (z z' : FreeSphericalChain E j) :
    ∃ K : Finset (Σ k, SphericalPolytope E k),
      IsSphericalComplex K ∧
      (∀ P, P ∈ z.support ∨ P ∈ z'.support →
        IsSphericalSubdivision P (subdivisionPieces K P)) ∧
      (∀ ⦃k : ℕ⦄ ⦃Q : SphericalPolytope E k⦄, ⟨k, Q⟩ ∈ K → ⟨k, Q.neg⟩ ∈ K) := by
  classical
  let F₀ : Finset (Σ k, SphericalPolytope E k) := (z.support ∪ z'.support).image fun P ↦ ⟨j, P⟩
  let F : Finset (Σ k, SphericalPolytope E k) := F₀ ∪ F₀.image fun p ↦ ⟨p.1, p.2.neg⟩
  have hFneg : ∀ ⦃k : ℕ⦄ ⦃P : SphericalPolytope E k⦄, ⟨k, P⟩ ∈ F → ⟨k, P.neg⟩ ∈ F := by
    intro k P hPF
    rcases Finset.mem_union.mp hPF with h0 | h1
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨k, P⟩, h0, rfl⟩))
    · obtain ⟨⟨k₀, P₀⟩, hP₀, hEq⟩ := Finset.mem_image.mp h1
      have hk : k₀ = k := congrArg Sigma.fst hEq; subst hk
      have hP : P₀.neg = P := by simpa using eq_of_heq (Sigma.ext_iff.mp hEq).2
      rw [← hP, SphericalPolytope.neg_neg]
      exact Finset.mem_union.mpr (Or.inl hP₀)
  obtain ⟨K, hKref, hKneg⟩ := exists_commonSphericalRefinement F
  refine ⟨K, hKref.1, fun P hP ↦ ?_, hKneg hFneg⟩
  exact hKref.2 (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨P, Finset.mem_union.mpr hP, rfl⟩)))

private lemma subdivisionGen_subset_of_commonRefinement {j : ℕ} {P H : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} {L : Finset (Σ k, SphericalPolytope E k)}
    (hs : IsSphericalSubdivision P s)
    (hLQ : ∀ Q ∈ s, IsSphericalSubdivision Q (subdivisionPieces L Q))
    (hHL : ⟨j, H⟩ ∈ L) (hHP : (H : Set E) ⊆ (P : Set E)) (hL : IsSphericalComplex L) :
    ∃! Q : SphericalPolytope E j, Q ∈ s ∧ (H : Set E) ⊆ (Q : Set E) := by
  obtain ⟨x, hxH⟩ := sphericalRelint_nonempty H.isSphericalPolytope
  have hxP : x ∈ (P : Set E) := hHP (sphericalRelint_subset H.isSphericalPolytope hxH)
  rw [hs.1] at hxP
  obtain ⟨Q, hQs, hxQ⟩ := mem_iUnion₂.mp hxP
  have hQsub := hLQ Q hQs
  rw [hQsub.1] at hxQ
  obtain ⟨R, hRL, hxR⟩ := mem_iUnion₂.mp hxQ
  obtain ⟨D, ⟨hD, hxintD⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior R.cone_fg (R.mem_cone_of_mem hxR)
  have hDne : D ≠ ⊥ := fun hbot ↦ by
    have hxD : x ∈ D := intrinsicInterior_subset hxintD
    rw [hbot] at hxD
    exact R.ne_zero_of_mem hxR ((Submodule.mem_bot ℝ).mp hxD)
  let F : Set E := Metric.sphere (0 : E) 1 ∩ (D : Set E)
  have hFface : IsSphericalFace (R : Set E) F := ⟨D, R.cone_def ▸ hD, hDne, rfl⟩
  obtain ⟨k, -, Q', hQ'F, _⟩ := SphericalPolytope.exists_mem_facesFinset_of_isSphericalFace hFface
  have hQ'L : ⟨k, Q'⟩ ∈ L := hL.1 (mem_subdivisionPieces_iff.mp hRL).1 (hQ'F.symm ▸ hFface)
  have hxQ' : x ∈ sphericalRelint (Q' : Set E) := by
    rw [hQ'F, mem_sphericalRelint_iff]
    refine ⟨R.subset_sphere hxR, ?_⟩
    rwa [hull_eq_of_eq_sphere_inter_cone (P := F) (C := D) rfl]
  have hHQ' : (H : Set E) = (Q' : Set E) := by
    simpa using congrArg (fun q : Σ m, SphericalPolytope E m ↦ (q.2 : Set E))
      (hL.eq_of_mem_sphericalRelint hHL hQ'L hxH hxQ')
  have hHQ : (H : Set E) ⊆ (Q : Set E) := by
    rw [hHQ', hQ'F]
    exact (hFface.subset R.isSphericalPolytope).trans (hQsub.subset_of_mem hRL)
  refine ⟨Q, ⟨hQs, hHQ⟩, fun Q₂ ⟨hQ₂s, hHQ₂⟩ ↦ by_contra fun hne ↦ ?_⟩
  exact Set.disjoint_left.mp (hs.2.1 Q₂ hQ₂s Q hQs hne)
    (sphericalRelint_mono_of_subset hHQ₂ hxH) (sphericalRelint_mono_of_subset hHQ hxH)

private lemma refinementCoeff_subdivisionGen_eq_zero {j : ℕ} {P H : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} {L : Finset (Σ k, SphericalPolytope E k)}
    (hs : IsSphericalSubdivision P s) (hL : IsSphericalComplex L)
    (hLQ : ∀ Q ∈ s, IsSphericalSubdivision Q (subdivisionPieces L Q)) (hHL : ⟨j, H⟩ ∈ L) :
    refinementCoeff (subdivisionGen P s) H = 0 := by
  classical
  have hsum : ∀ t : Finset (SphericalPolytope E j),
      refinementCoeff (∑ Q ∈ t, Finsupp.single Q (1 : ZMod 2)) H =
        ∑ Q ∈ t, if (H : Set E) ⊆ (Q : Set E) then (1 : ZMod 2) else 0 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert Q t hQ ih =>
      rw [Finset.sum_insert hQ, refinementCoeff_add, refinementCoeff_single, ih,
        Finset.sum_insert hQ]
  rw [subdivisionGen_def, refinementCoeff_add, refinementCoeff_single, hsum s]
  by_cases hHP : (H : Set E) ⊆ (P : Set E)
  · obtain ⟨Q₀, ⟨hQ₀s, hHQ₀⟩, huniq⟩ :=
      subdivisionGen_subset_of_commonRefinement hs hLQ hHL hHP hL
    have hsum_s : (∑ Q ∈ s, if (H : Set E) ⊆ (Q : Set E) then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_eq_single Q₀
        (fun Q hQs hne ↦ by
          have hnot : ¬ (H : Set E) ⊆ (Q : Set E) := fun hHQ ↦ hne (huniq Q ⟨hQs, hHQ⟩)
          simp [hnot])
        (fun hnot ↦ False.elim (hnot hQ₀s))]
      simp [hHQ₀]
    have h1 : (@ite _ ((H : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (1 : ZMod 2) 0) = 1 :=
      by simp [hHP]
    rw [hsum_s, h1, zmod2_add_self']
  · have hsum_s : (∑ Q ∈ s, if (H : Set E) ⊆ (Q : Set E) then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun Q hQs ↦ by
        have hnot : ¬ (H : Set E) ⊆ (Q : Set E) := fun hHQ ↦ hHP (hHQ.trans (hs.subset_of_mem hQs))
        simp [hnot]
    have h0 : (@ite _ ((H : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (1 : ZMod 2) 0) = 0 :=
      by simp [hHP]
    rw [hsum_s, h0, add_zero]

private lemma exists_refinementCoeff_eq_zero_of_mem_subdivisionSubmodule {j : ℕ}
    {w : FreeSphericalChain E j} (hw : w ∈ subdivisionSubmodule E j) :
    ∃ F : Finset (Σ k, SphericalPolytope E k),
      ∀ L : Finset (Σ k, SphericalPolytope E k), IsCommonSphericalRefinement L F →
        ∀ H ∈ topCellsOfComplex L j, refinementCoeff w H = 0 := by
  rw [subdivisionSubmodule_def] at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨P, s, hs, rfl⟩ := hz
    classical
    refine ⟨insert ⟨j, P⟩ (s.image fun Q ↦ ⟨j, Q⟩), fun L hL H hH ↦ ?_⟩
    exact refinementCoeff_subdivisionGen_eq_zero hs hL.1
      (fun Q hQs ↦ hL.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQs)))
      (mem_topCellsOfComplex_iff.mp hH)
  | zero => exact ⟨∅, fun L _ H _ ↦ refinementCoeff_zero H⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Fx, hFx⟩ := ihx; obtain ⟨Fy, hFy⟩ := ihy; classical
    refine ⟨Fx ∪ Fy, fun L hL H hH ↦ ?_⟩
    rw [refinementCoeff_add,
      hFx L ⟨hL.1, fun k P hP ↦ hL.2 (Finset.mem_union_left _ hP)⟩ H hH,
      hFy L ⟨hL.1, fun k P hP ↦ hL.2 (Finset.mem_union_right _ hP)⟩ H hH, add_zero]
  | smul c x _ ihx =>
    obtain ⟨Fx, hFx⟩ := ihx
    exact ⟨Fx, fun L hL H hH ↦ by rw [refinementCoeff_smul, hFx L hL H hH, mul_zero]⟩

/-- **Coefficient criterion for equality in `SphericalPolyChain E j`**: given a spherical complex
`K` subdividing every polytope in the supports of `z` and `z'`,
`polyQuotMap E j z = polyQuotMap E j z'` iff `refinementCoeff z Q = refinementCoeff z' Q` for every
`Q ∈ topCellsOfComplex K j`. -/
theorem polyQuotMap_eq_iff_refinementCoeff_eq {K : Finset (Σ k, SphericalPolytope E k)}
    {j : ℕ} {z z' : FreeSphericalChain E j} (hK : IsSphericalComplex K)
    (hsub : ∀ P, P ∈ z.support ∨ P ∈ z'.support →
      IsSphericalSubdivision P (subdivisionPieces K P)) :
    polyQuotMap E j z = polyQuotMap E j z' ↔
      ∀ Q ∈ topCellsOfComplex K j, refinementCoeff z Q = refinementCoeff z' Q := by
  classical
  constructor
  · intro hquot Q hQK
    have hw : z + z' ∈ subdivisionSubmodule E j := by
      rw [← polyQuotMap_eq_zero_iff, map_add, hquot, zmod2_add_self']
    obtain ⟨Fw, hFw⟩ := exists_refinementCoeff_eq_zero_of_mem_subdivisionSubmodule hw
    obtain ⟨L, hL, -⟩ := exists_commonSphericalRefinement (K ∪ Fw)
    have hLK : IsCommonSphericalRefinement L K :=
      ⟨hL.1, fun k P hP ↦ hL.2 (Finset.mem_union_left _ hP)⟩
    have hLFw : IsCommonSphericalRefinement L Fw :=
      ⟨hL.1, fun k P hP ↦ hL.2 (Finset.mem_union_right _ hP)⟩
    obtain ⟨H, hHL, hHQ, -⟩ :=
      exists_mem_refinement_of_isCommonSphericalRefinement hLK (mem_topCellsOfComplex_iff.mp hQK)
    have hH_eq : refinementCoeff z H = refinementCoeff z' H := by
      have h0 := hFw L hLFw H (mem_topCellsOfComplex_iff.mpr hHL)
      rw [refinementCoeff_add] at h0; exact zmod2_add_eq_zero_iff'.mp h0
    have htransfer : ∀ (w : FreeSphericalChain E j),
        (∀ P ∈ w.support, IsSphericalSubdivision P (subdivisionPieces K P)) →
        refinementCoeff w H = refinementCoeff w Q := fun w hw_sub ↦ by
      rw [refinementCoeff_def, refinementCoeff_def]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hiff := sphericalRefinement_subset_iff_of_refines hK
        (hw_sub P hP) (mem_topCellsOfComplex_iff.mp hQK) hHQ
      split_ifs with h1 h2 h3
      · rfl
      · exact False.elim (h2 (hiff.mp h1))
      · exact False.elim (h1 (hiff.mpr h3))
      · rfl
    exact (htransfer z fun P hP ↦ hsub P (Or.inl hP)).symm.trans
      (hH_eq.trans (htransfer z' fun P hP ↦ hsub P (Or.inr hP)))
  · intro hcoeff
    rw [polyQuotMap_eq_sum_topCellsOfComplex hK (fun P hP ↦ hsub P (Or.inl hP)),
      polyQuotMap_eq_sum_topCellsOfComplex hK (fun P hP ↦ hsub P (Or.inr hP))]
    exact Finset.sum_congr rfl fun Q hQ ↦ by rw [hcoeff Q hQ]

/-- Existential common-refinement criterion for equality in `SphericalPolyChain E j`:
`polyQuotMap E j z = polyQuotMap E j z'` iff there exists a spherical complex `K` subdividing
every polytope in `z.support` and `z'.support` on whose `j`-cells `refinementCoeff z` and
`refinementCoeff z'` agree. -/
theorem polyQuotMap_eq_iff_exists_commonRefinement {j : ℕ} (z z' : FreeSphericalChain E j) :
    polyQuotMap E j z = polyQuotMap E j z' ↔
      ∃ K : Finset (Σ k, SphericalPolytope E k), IsSphericalComplex K ∧
        (∀ P, P ∈ z.support ∨ P ∈ z'.support →
          IsSphericalSubdivision P (subdivisionPieces K P)) ∧
        ∀ Q ∈ topCellsOfComplex K j, refinementCoeff z Q = refinementCoeff z' Q := by
  refine ⟨fun heq ↦ ?_, fun ⟨K, hK, hsub, hcoeff⟩ ↦
    (polyQuotMap_eq_iff_refinementCoeff_eq hK hsub).mpr hcoeff⟩
  obtain ⟨K, hK, hsub, -⟩ := exists_commonSphericalRefinement_of_chains z z'
  exact ⟨K, hK, hsub, (polyQuotMap_eq_iff_refinementCoeff_eq hK hsub).mp heq⟩

/-- Every spherical `j`-polytope `P` represents a nonzero class `polyClass P ≠ 0` in
`SphericalPolyChain E j`. -/
theorem polyClass_ne_zero {j : ℕ} (P : SphericalPolytope E j) : polyClass P ≠ 0 := by
  classical
  obtain ⟨K, hK, hsub, -⟩ := exists_commonSphericalRefinement_of_chains (Finsupp.single P 1) 0
  have hP_mem : P ∈ (Finsupp.single P (1 : ZMod 2)).support :=
    Finsupp.mem_support_iff.mpr (by simp)
  have hP_sub : IsSphericalSubdivision P (subdivisionPieces K P) := hsub P (Or.inl hP_mem)
  obtain ⟨x, hxP⟩ := P.nonempty
  obtain ⟨Q, hQP, -⟩ := mem_iUnion₂.mp (hP_sub.1 ▸ hxP)
  have hQK : Q ∈ topCellsOfComplex K j :=
    mem_topCellsOfComplex_iff.mpr (mem_subdivisionPieces_iff.mp hQP).1
  have hQP_sub : (Q : Set E) ⊆ (P : Set E) := (mem_subdivisionPieces_iff.mp hQP).2
  intro hzero
  rw [polyClass_def, ← map_zero (polyQuotMap E j)] at hzero
  have hcoeff := (polyQuotMap_eq_iff_refinementCoeff_eq hK hsub).mp hzero Q hQK
  rw [refinementCoeff_single, refinementCoeff_zero] at hcoeff
  have h1 : (@ite _ ((Q : Set E) ⊆ (P : Set E)) (Classical.propDecidable _) (1 : ZMod 2) 0) = 1 :=
    by simp [hQP_sub]
  rw [h1] at hcoeff
  exact one_ne_zero hcoeff

end CoefficientCriterion

/-! ### 3. Polyhedral boundary -/

section ConeSectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hull_coneSection_eq {D : PointedCone ℝ E} (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x) : PointedCone.hull ℝ (coneSection D ℓ) = D := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ (mem_coneSection_iff.mp hx).1)
    fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Submodule.zero_mem _
  · have hℓx := hℓ x hx hx0
    have hsec : (ℓ x)⁻¹ • x ∈ coneSection D ℓ :=
      mem_coneSection_iff.mpr ⟨PointedCone.smul_mem D (inv_nonneg.mpr hℓx.le) hx,
        by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
    simpa [smul_inv_smul₀ hℓx.ne'] using
      PointedCone.smul_mem (PointedCone.hull ℝ (coneSection D ℓ)) hℓx.le
        (PointedCone.subset_hull hsec)

private lemma cone_eq_of_isFaceOf_of_span_eq {C D : PointedCone ℝ E} (hD : D.IsFaceOf C)
    (hCFG : C.FG) (hspan : Submodule.span ℝ (D : Set E) = Submodule.span ℝ (C : Set E)) :
    D = C := by
  obtain ⟨f, -, hf_iff⟩ := hD.exists_nonneg_linear_zero_iff hCFG
  refine le_antisymm hD.le fun x hxC ↦ (hf_iff x hxC).mp ?_
  have hle : Submodule.span ℝ (D : Set E) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr fun y hy ↦ (hf_iff y (hD.le hy)).mpr hy
  rw [hspan] at hle
  exact LinearMap.mem_ker.mp (hle (Submodule.subset_span hxC))

private noncomputable def evalSphericalSet {j : ℕ} (A : Set E) : SphericalPolyChain E j := by
  classical
  exact if h : IsSphericalPolytope j (Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ A : Set E))
    then polyClass ⟨Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ A : Set E), h⟩ else 0

private lemma evalSphericalSet_coneSection {j : ℕ} (G : SphericalPolytope E j)
    (ℓ : StrongDual ℝ E) (hℓ : ∀ x ∈ G.cone, x ≠ 0 → 0 < ℓ x) :
    evalSphericalSet (coneSection G.cone ℓ) = polyClass G := by
  classical
  have hhull : PointedCone.hull ℝ (coneSection G.cone ℓ) = G.cone := hull_coneSection_eq ℓ hℓ
  have hset : Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ (coneSection G.cone ℓ) : Set E) =
      (G : Set E) := by
    rw [hhull, ← G.coe_eq_sphere_inter_cone]
  have hpos : IsSphericalPolytope j
      (Metric.sphere (0 : E) 1 ∩ (PointedCone.hull ℝ (coneSection G.cone ℓ) : Set E)) :=
    hset ▸ G.isSphericalPolytope
  rw [evalSphericalSet, dite_eq_left_of_eq_true (eq_true hpos)]
  congr 1; exact SetLike.coe_injective hset

private lemma cone_le_of_subset {j₁ j₂ : ℕ} {P : SphericalPolytope E j₁}
    {Q : SphericalPolytope E j₂} (h : (P : Set E) ⊆ (Q : Set E)) : P.cone ≤ Q.cone := by
  rw [P.cone_def, Q.cone_def]; exact Submodule.span_mono h

end ConeSectionHelpers

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isFacet_coneSection_of_mem_facetsFinset {k : ℕ} {R : SphericalPolytope E (k + 1)}
    {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ R.cone, x ≠ 0 → 0 < ℓ x)
    {F : SphericalPolytope E k} (hF : F ∈ R.facetsFinset) :
    coneSection F.cone ℓ ∈ facetsFinset (coneSection R.cone ℓ) := by
  have hQR : IsPolytope (coneSection R.cone ℓ) := isPolytope_coneSection R.cone_fg ℓ hℓ
  rw [mem_facetsFinset_iff hQR, isFacet_iff]
  have hRF_face : IsSphericalFace (R : Set E) (F : Set E) :=
    (SphericalPolytope.mem_facetsFinset_iff.mp hF).2
  have hFR_cone : F.cone.IsFaceOf R.cone := by
    have h := hRF_face.cone_isFaceOf
    rwa [← R.cone_def, ← F.cone_def] at h
  have hExp := IsExposed.inter_of_subset (hFR_cone.isExposed_of_fg R.cone_fg)
    (fun _ hx ↦ (mem_coneSection_iff.mp hx).1 : coneSection R.cone ℓ ⊆ (R.cone : Set E))
  have hEq : (F.cone : Set E) ∩ coneSection R.cone ℓ = coneSection F.cone ℓ := by
    ext x; simp only [mem_inter_iff, SetLike.mem_coe, mem_coneSection_iff]
    exact ⟨fun ⟨hxF, _, hx1⟩ ↦ ⟨hxF, hx1⟩, fun ⟨hxF, hx1⟩ ↦ ⟨hxF, hFR_cone.le hxF, hx1⟩⟩
  have hℓF : ∀ x ∈ F.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓ x (hFR_cone.le hx) hx0
  have hdimF : affineDim (coneSection F.cone ℓ) + 1 = k + 1 := by
    rw [affineDim_coneSection F.cone_ne_bot F.cone_fg ℓ hℓF, F.finrank_span_cone]
  have hdimR : affineDim (coneSection R.cone ℓ) + 1 = (k + 1) + 1 := by
    rw [affineDim_coneSection R.cone_ne_bot R.cone_fg ℓ hℓ, R.finrank_span_cone]
  refine ⟨isFace_iff.mpr (hEq ▸ hExp), coneSection_nonempty F.cone_ne_bot ℓ hℓF,
    fun heq ↦ by rw [heq] at hdimF; omega, by omega⟩

omit [FiniteDimensional ℝ E] in
private lemma exists_sphericalFacet_coneSection_eq {k : ℕ} {R : SphericalPolytope E (k + 1)}
    {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ R.cone, x ≠ 0 → 0 < ℓ x)
    {A : Set E} (hA : A ∈ facetsFinset (coneSection R.cone ℓ)) :
    ∃ F ∈ R.facetsFinset, coneSection F.cone ℓ = A := by
  have hQR : IsPolytope (coneSection R.cone ℓ) := isPolytope_coneSection R.cone_fg ℓ hℓ
  have hAfac := (mem_facetsFinset_iff hQR).mp hA
  let D : PointedCone ℝ E := PointedCone.hull ℝ A
  have hDR : D.IsFaceOf R.cone := isFaceOf_hull_of_isFace_coneSection ℓ hℓ hAfac.isFace
  have hDne : D ≠ ⊥ := fun hbot ↦ by
    obtain ⟨y, hyA⟩ := hAfac.nonempty
    have hy1 : ℓ y = 1 := (hAfac.isFace.subset hyA).2
    have hy0 : y ∈ (⊥ : PointedCone ℝ E) := hbot ▸ PointedCone.subset_hull hyA
    rw [(Submodule.mem_bot ℝ).mp hy0, map_zero] at hy1; exact zero_ne_one hy1
  have hDFG : D.FG := isFaceOf_fg' hDR R.cone_fg
  have hDsal : (D : ConvexCone ℝ E).Salient := R.cone_salient.anti hDR.le
  have hℓD : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓ x (hDR.le hx) hx0
  have hAeq : coneSection D ℓ = A := by
    have hAℓ : ∀ y ∈ A, ℓ y = 1 := fun y hy ↦ (hAfac.isFace.subset hy).2
    ext x; rw [mem_coneSection_iff]; dsimp only [D]
    rw [mem_hull_coneSection_iff ℓ hAℓ (hAfac.isFace.convex (coneSection_convex R.cone ℓ))]
    refine ⟨?_, fun hxA ↦ ⟨Or.inr ⟨(hAℓ x hxA).symm ▸ zero_lt_one, by
      rw [hAℓ x hxA, inv_one, one_smul]; exact hxA⟩, hAℓ x hxA⟩⟩
    rintro ⟨rfl | ⟨-, hxA⟩, hx1⟩
    · simp at hx1
    · rw [hx1, inv_one, one_smul] at hxA; exact hxA
  have hdimA : affineDim A + 1 = affineDim (coneSection R.cone ℓ) := by
    have h := hAfac.finrank_vectorSpan; rw [← affineDim_def, ← affineDim_def] at h; exact h
  have hdimR : affineDim (coneSection R.cone ℓ) + 1 = (k + 1) + 1 := by
    rw [affineDim_coneSection R.cone_ne_bot R.cone_fg ℓ hℓ, R.finrank_span_cone]
  have hdimD : Module.finrank ℝ (Submodule.span ℝ (D : Set E)) = k + 1 := by
    have h := affineDim_coneSection hDne hDFG ℓ hℓD; rw [hAeq] at h; omega
  let F : SphericalPolytope E k := SphericalPolytope.ofCone D hDsal hDFG hdimD
  refine ⟨F, SphericalPolytope.mem_facetsFinset_iff.mpr ⟨by omega, ⟨D, ?_, hDne, ?_⟩⟩, ?_⟩
  · rwa [← R.cone_def]
  · rw [SphericalPolytope.coe_ofCone]
  · simpa [F] using hAeq

omit [FiniteDimensional ℝ E] in
private lemma sum_facetsFinset_coneSection {M : Type*} [AddCommMonoid M] {k : ℕ}
    (R : SphericalPolytope E (k + 1)) (ℓ : StrongDual ℝ E)
    (hℓ : ∀ x ∈ R.cone, x ≠ 0 → 0 < ℓ x)
    (g : SphericalPolytope E k → M) (f : Set E → M)
    (hfg : ∀ F ∈ R.facetsFinset, f (coneSection F.cone ℓ) = g F) :
    ∑ F ∈ R.facetsFinset, g F = ∑ A ∈ facetsFinset (coneSection R.cone ℓ), f A := by
  refine Finset.sum_bij (fun F _ ↦ coneSection F.cone ℓ)
    (fun F hF ↦ isFacet_coneSection_of_mem_facetsFinset hℓ hF)
    (fun F₁ hF₁ F₂ hF₂ heq ↦ ?_)
    (fun A hA ↦ let ⟨F, hF, hEq⟩ := exists_sphericalFacet_coneSection_eq hℓ hA; ⟨F, hF, hEq⟩)
    (fun F hF ↦ (hfg F hF).symm)
  have hF₁ := (SphericalPolytope.mem_facetsFinset_iff.mp hF₁).2.cone_isFaceOf
  have hF₂ := (SphericalPolytope.mem_facetsFinset_iff.mp hF₂).2.cone_isFaceOf
  rw [← R.cone_def, ← F₁.cone_def] at hF₁; rw [← R.cone_def, ← F₂.cone_def] at hF₂
  have h1 := hull_coneSection_eq ℓ (fun x hx hx0 ↦ hℓ x (hF₁.le hx) hx0)
  have h2 := hull_coneSection_eq ℓ (fun x hx hx0 ↦ hℓ x (hF₂.le hx) hx0)
  have hcone : F₁.cone = F₂.cone := by rw [← h1, ← h2, heq]
  exact SetLike.coe_injective
    (by rw [F₁.coe_eq_sphere_inter_cone, F₂.coe_eq_sphere_inter_cone, hcone])

private lemma minNormDual_pos_of_mem_cone {j : ℕ} (P : SphericalPolytope E j) :
    ∀ x ∈ P.cone, x ≠ 0 → 0 < minNormDual P.cone x := fun _ hx hx0 ↦
  minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hx hx0

private lemma affinePolytope_eq_coneSection (C : PointedCone ℝ E) :
    affinePolytope C = coneSection C (minNormDual C) := by
  rw [affinePolytope_def, affineHyperplane_def, coneSection_def]

private lemma isPolytope_affinePolytope_of_spherical {j : ℕ} (P : SphericalPolytope E j) :
    IsPolytope (affinePolytope P.cone) :=
  isPolytope_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg

private lemma affineDim_affinePolytope_eq {j : ℕ} (P : SphericalPolytope E j) :
    affineDim (affinePolytope P.cone) = j := by
  have h := affineDim_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg
  rw [P.finrank_span_cone] at h; omega

private lemma mem_topCells_affineModelSubdivision_iff {j : ℕ} {P : SphericalPolytope E (j + 1)}
    {s : Finset (SphericalPolytope E (j + 1))} (hs : IsSphericalSubdivision P s)
    {C : Set E} :
    C ∈ (affineModelSubdivision P s).filter
      (fun C ↦ affineDim C = affineDim (affinePolytope P.cone)) ↔
      ∃ R ∈ s, C = coneSection R.cone (minNormDual P.cone) := by
  let ℓ := minNormDual P.cone
  have hℓP := minNormDual_pos_of_mem_cone P
  rw [Finset.mem_filter, mem_affineModelSubdivision_iff, affineDim_affinePolytope_eq P]
  constructor
  · rintro ⟨⟨R, hRs, D, hDR, hDne, rfl⟩, hCdim⟩
    have hRP : R.cone ≤ P.cone := cone_le_of_subset (hs.subset_of_mem hRs)
    have hℓD : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hRP (hDR.le hx)) hx0
    have hCeq : (D : Set E) ∩ affineHyperplane P.cone = coneSection D ℓ := by
      rw [coneSection_def, affineHyperplane_def]
    have hDdim := affineDim_coneSection hDne (isFaceOf_fg' hDR R.cone_fg) ℓ hℓD
    rw [← hCeq, hCdim] at hDdim
    have hspan_eq : Submodule.span ℝ (D : Set E) = Submodule.span ℝ (R.cone : Set E) := by
      have _ : Module.Finite ℝ (Submodule.span ℝ (R.cone : Set E)) :=
        (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_cone_fg' R.cone_fg)
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hDR.le) ?_
      rw [R.finrank_span_cone]; omega
    exact ⟨R, hRs, by rw [hCeq, cone_eq_of_isFaceOf_of_span_eq hDR R.cone_fg hspan_eq]⟩
  · rintro ⟨R, hRs, rfl⟩
    have hRP : R.cone ≤ P.cone := cone_le_of_subset (hs.subset_of_mem hRs)
    have hℓR : ∀ x ∈ R.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hRP hx) hx0
    have hRdim := affineDim_coneSection R.cone_ne_bot R.cone_fg ℓ hℓR
    rw [R.finrank_span_cone] at hRdim
    dsimp only [ℓ] at hRdim
    refine ⟨⟨R, hRs, R.cone, PointedCone.IsFaceOf.refl _, R.cone_ne_bot, ?_⟩, by omega⟩
    rw [coneSection_def, affineHyperplane_def]

private lemma isSphericalSubdivision_restrict_facet {j : ℕ} {P : SphericalPolytope E (j + 1)}
    {s : Finset (SphericalPolytope E (j + 1))} (hs : IsSphericalSubdivision P s)
    {F : SphericalPolytope E j} (hF : F ∈ P.facetsFinset) :
    let ℓ := minNormDual P.cone
    let Faff := coneSection F.cone ℓ
    let 𝒴 := affineModelSubdivision P s
    let T_F := (subdivisionRestrict 𝒴 Faff).filter (fun D ↦ affineDim D = affineDim Faff)
    ∃ s_F : Finset (SphericalPolytope E j), IsSphericalSubdivision F s_F ∧
      ∑ D ∈ T_F, evalSphericalSet (j := j) D = ∑ G ∈ s_F, polyClass G := by
  classical
  let ℓ := minNormDual P.cone
  let Qaff := affinePolytope P.cone
  have hℓP := minNormDual_pos_of_mem_cone P
  have hQ_poly := isPolytope_affinePolytope_of_spherical P
  have hQ_eq : Qaff = coneSection P.cone ℓ := affinePolytope_eq_coneSection P.cone
  let 𝒴 := affineModelSubdivision P s
  have h𝒴 : IsPolyhedralSubdivision Qaff 𝒴 := isPolyhedralSubdivision_affineModelSubdivision hs
  have hFP_cone : F.cone ≤ P.cone := by
    have hf := (SphericalPolytope.mem_facetsFinset_iff.mp hF).2.cone_isFaceOf
    rw [← P.cone_def, ← F.cone_def] at hf; exact hf.le
  have hℓF : ∀ x ∈ F.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hFP_cone hx) hx0
  let Faff := coneSection F.cone ℓ
  have hFaff_fac : Faff ∈ facetsFinset Qaff := by
    rw [hQ_eq]; exact isFacet_coneSection_of_mem_facetsFinset hℓP hF
  have hFaff_face : IsFace Qaff Faff := ((mem_facetsFinset_iff hQ_poly).mp hFaff_fac).isFace
  have hFaff_dim : affineDim Faff = j := by
    have h := affineDim_coneSection F.cone_ne_bot F.cone_fg ℓ hℓF
    change affineDim Faff + 1 = Module.finrank ℝ (Submodule.span ℝ (F.cone : Set E)) at h
    rw [F.finrank_span_cone] at h; omega
  let T_F := (subdivisionRestrict 𝒴 Faff).filter (fun D ↦ affineDim D = affineDim Faff)
  have hD_lift : ∀ D ∈ T_F, ∃ G : SphericalPolytope E j,
      (G : Set E) ⊆ (F : Set E) ∧ coneSection G.cone ℓ = D := fun D hD ↦ by
    have hD_res := (Finset.mem_filter.mp hD).1
    have hD_dim : affineDim D = j := hFaff_dim ▸ (Finset.mem_filter.mp hD).2
    obtain ⟨R, hRs, C_D, hCR, hCne, rfl⟩ :=
      mem_affineModelSubdivision_iff.mp (h𝒴.subdivisionRestrict_subset hFaff_face hD_res)
    have hCeq : (C_D : Set E) ∩ affineHyperplane P.cone = coneSection C_D ℓ := by
      rw [coneSection_def, affineHyperplane_def]
    have hCF_sub : coneSection C_D ℓ ⊆ Faff := by
      rw [← hCeq]; rw [h𝒴.subdivisionRestrict_eq_filter hFaff_face, Finset.mem_filter] at hD_res
      exact hD_res.2
    have hCP_cone : C_D ≤ P.cone :=
      hCR.le.trans (cone_le_of_subset (hs.subset_of_mem hRs))
    have hℓC : ∀ x ∈ C_D, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦ hℓP x (hCP_cone hx) hx0
    have hCF_cone : C_D ≤ F.cone := by
      rw [← hull_coneSection_eq ℓ hℓC, ← hull_coneSection_eq ℓ hℓF]
      exact Submodule.span_mono hCF_sub
    have hCFG : C_D.FG := isFaceOf_fg' hCR R.cone_fg
    have hCdim : Module.finrank ℝ (Submodule.span ℝ (C_D : Set E)) = j + 1 := by
      have h := affineDim_coneSection hCne hCFG ℓ hℓC; rw [← hCeq, hD_dim] at h; exact h.symm
    let G : SphericalPolytope E j :=
      SphericalPolytope.ofCone C_D (P.cone_salient.anti hCP_cone) hCFG hCdim
    refine ⟨G, fun x hx ↦ ?_, by simpa [G] using hCeq.symm⟩
    rw [F.coe_eq_sphere_inter_cone]
    exact ⟨G.subset_sphere hx, hCF_cone (by simpa [G] using G.mem_cone_of_mem hx)⟩
  let S_F : Set (SphericalPolytope E j) :=
    {G | (G : Set E) ⊆ (F : Set E) ∧ coneSection G.cone ℓ ∈ T_F}
  have hS_inj : Set.InjOn (fun G : SphericalPolytope E j ↦ coneSection G.cone ℓ) S_F := by
    intro G₁ h₁ G₂ h₂ heq; dsimp only at heq
    have hℓ₁ : ∀ x ∈ G₁.cone, x ≠ 0 → 0 < ℓ x :=
      fun x hx hx0 ↦ hℓF x (cone_le_of_subset h₁.1 hx) hx0
    have hℓ₂ : ∀ x ∈ G₂.cone, x ≠ 0 → 0 < ℓ x :=
      fun x hx hx0 ↦ hℓF x (cone_le_of_subset h₂.1 hx) hx0
    have hcone : G₁.cone = G₂.cone := by
      rw [← hull_coneSection_eq ℓ hℓ₁, ← hull_coneSection_eq ℓ hℓ₂, heq]
    exact SetLike.coe_injective
      (by rw [G₁.coe_eq_sphere_inter_cone, G₂.coe_eq_sphere_inter_cone, hcone])
  have hS_fin : S_F.Finite := by
    refine (T_F.finite_toSet.subset ?_).of_finite_image hS_inj
    rintro D ⟨G, hG, rfl⟩; exact hG.2
  let s_F : Finset (SphericalPolytope E j) := hS_fin.toFinset
  have mem_sF {G : SphericalPolytope E j} :
      G ∈ s_F ↔ (G : Set E) ⊆ (F : Set E) ∧ coneSection G.cone ℓ ∈ T_F := by simp [s_F, S_F]
  have hfaces : ∀ G₁ ∈ s_F, ∀ G₂ ∈ s_F, ((G₁ : Set E) ∩ (G₂ : Set E)).Nonempty →
      IsSphericalFace (G₁ : Set E) ((G₁ : Set E) ∩ (G₂ : Set E)) ∧
        IsSphericalFace (G₂ : Set E) ((G₁ : Set E) ∩ (G₂ : Set E)) := by
    intro G₁ h₁ G₂ h₂ hne
    obtain ⟨hf₁, hf₂⟩ := h𝒴.2.2.2 _
      (h𝒴.subdivisionRestrict_subset hFaff_face (Finset.mem_filter.mp (mem_sF.mp h₁).2).1) _
      (h𝒴.subdivisionRestrict_subset hFaff_face (Finset.mem_filter.mp (mem_sF.mp h₂).2).1)
    have hℓ₁ : ∀ x ∈ G₁.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
      hℓF x (cone_le_of_subset (mem_sF.mp h₁).1 hx) hx0
    have hℓ₂ : ∀ x ∈ G₂.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
      hℓF x (cone_le_of_subset (mem_sF.mp h₂).1 hx) hx0
    have hinter_sec : coneSection G₁.cone ℓ ∩ coneSection G₂.cone ℓ =
        coneSection (G₁.cone ⊓ G₂.cone) ℓ := by
      ext x; simp only [mem_inter_iff, mem_coneSection_iff, Submodule.mem_inf]; tauto
    have hhull_inf : PointedCone.hull ℝ (coneSection G₁.cone ℓ ∩ coneSection G₂.cone ℓ) =
        G₁.cone ⊓ G₂.cone := by
      rw [hinter_sec]; exact hull_coneSection_eq ℓ fun x hx hx0 ↦ hℓ₁ x hx.1 hx0
    have hf₁_cone : (G₁.cone ⊓ G₂.cone).IsFaceOf G₁.cone := by
      rw [← hhull_inf]; exact isFaceOf_hull_of_isFace_coneSection ℓ hℓ₁ hf₁
    have hf₂_cone : (G₁.cone ⊓ G₂.cone).IsFaceOf G₂.cone := by
      rw [← hhull_inf, inter_comm]
      exact isFaceOf_hull_of_isFace_coneSection ℓ hℓ₂ (inter_comm (coneSection G₁.cone ℓ) _ ▸ hf₂)
    have hinter_sp : (G₁ : Set E) ∩ (G₂ : Set E) =
        Metric.sphere (0 : E) 1 ∩ ((G₁.cone ⊓ G₂.cone : PointedCone ℝ E) : Set E) := by
      rw [G₁.coe_eq_sphere_inter_cone, G₂.coe_eq_sphere_inter_cone]
      ext x; simp only [mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]; tauto
    have hne_inf : G₁.cone ⊓ G₂.cone ≠ ⊥ := by
      rw [← sphere_inter_cone_nonempty_iff, ← hinter_sp]; exact hne
    exact ⟨⟨G₁.cone ⊓ G₂.cone, G₁.cone_def ▸ hf₁_cone, hne_inf, hinter_sp⟩,
      ⟨G₁.cone ⊓ G₂.cone, G₂.cone_def ▸ hf₂_cone, hne_inf, hinter_sp⟩⟩
  refine ⟨s_F, ⟨?_, ?_, hfaces⟩, ?_⟩
  · refine Subset.antisymm (fun x hxF ↦ ?_) (iUnion₂_subset fun G hG ↦ (mem_sF.mp hG).1)
    have hℓx := hℓF x (F.mem_cone_of_mem hxF) (F.ne_zero_of_mem hxF)
    have hyF : (ℓ x)⁻¹ • x ∈ Faff := mem_coneSection_iff.mpr
      ⟨PointedCone.smul_mem F.cone (inv_nonneg.mpr hℓx.le) (F.mem_cone_of_mem hxF),
        by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
    dsimp only [Faff] at hyF
    rw [← (h𝒴.restrict hFaff_face).biUnion_topCells_eq (isPolytope_coneSection F.cone_fg ℓ hℓF)]
      at hyF
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp hyF
    obtain ⟨G, hGF, hGD⟩ := hD_lift D hD
    refine mem_iUnion₂.mpr ⟨G, mem_sF.mpr ⟨hGF, hGD.symm ▸ hD⟩, ?_⟩
    rw [G.coe_eq_sphere_inter_cone]
    have hyD' : (ℓ x)⁻¹ • x ∈ coneSection G.cone ℓ := hGD.symm ▸ hyD
    exact ⟨F.subset_sphere hxF, by
      simpa [smul_inv_smul₀ hℓx.ne'] using
        PointedCone.smul_mem G.cone hℓx.le (mem_coneSection_iff.mp hyD').1⟩
  · intro G₁ h₁ G₂ h₂ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have hx12 : x ∈ (G₁ : Set E) ∩ (G₂ : Set E) :=
        ⟨sphericalRelint_subset G₁.isSphericalPolytope hx₁,
         sphericalRelint_subset G₂.isSphericalPolytope hx₂⟩
      obtain ⟨hf₁, hf₂⟩ := hfaces G₁ h₁ G₂ h₂ ⟨x, hx12⟩
      exact SetLike.coe_injective
        ((hf₁.eq_of_inter_sphericalRelint_nonempty G₁.isSphericalPolytope ⟨x, hx12, hx₁⟩).symm.trans
         (hf₂.eq_of_inter_sphericalRelint_nonempty G₂.isSphericalPolytope ⟨x, hx12, hx₂⟩))
  · symm
    refine Finset.sum_bij (fun G _ ↦ coneSection G.cone ℓ)
      (fun G hG ↦ (mem_sF.mp hG).2)
      (fun G₁ h₁ G₂ h₂ heq ↦ hS_inj (mem_sF.mp h₁) (mem_sF.mp h₂) heq)
      (fun D hD ↦ let ⟨G, hGF, hGD⟩ := hD_lift D hD; ⟨G, mem_sF.mpr ⟨hGF, hGD.symm ▸ hD⟩, hGD⟩)
      (fun G hG ↦ (evalSphericalSet_coneSection G ℓ fun x hx hx0 ↦
        hℓF x (cone_le_of_subset (mem_sF.mp hG).1 hx) hx0).symm)

/-- Subdivision invariance of the facet boundary sum in `SphericalPolyChain E j`. -/
theorem sum_subdivision_facets_polyClass {j : ℕ} {P : SphericalPolytope E (j + 1)}
    {s : Finset (SphericalPolytope E (j + 1))} (hs : IsSphericalSubdivision P s) :
    ∑ F ∈ P.facetsFinset, polyClass F = ∑ R ∈ s, ∑ G ∈ R.facetsFinset, polyClass G := by
  classical
  let ℓ := minNormDual P.cone
  have hQ_poly := isPolytope_affinePolytope_of_spherical P
  let Qaff := affinePolytope P.cone
  let 𝒴 := affineModelSubdivision P s
  have h𝒴 : IsPolyhedralSubdivision Qaff 𝒴 := isPolyhedralSubdivision_affineModelSubdivision hs
  have hcancel := sum_subdivision_facets_of_add_self_eq_zero
    (fun m : SphericalPolyChain E j ↦ zmod2_add_self' m) hQ_poly h𝒴 (evalSphericalSet (j := j))
  have hLHS : ∑ R ∈ s, ∑ G ∈ R.facetsFinset, polyClass G =
      ∑ C ∈ 𝒴.filter (fun C ↦ affineDim C = affineDim Qaff),
        ∑ D ∈ facetsFinset C, evalSphericalSet (j := j) D := by
    refine Finset.sum_bij (fun R _ ↦ coneSection R.cone ℓ)
      (fun R hR ↦ (mem_topCells_affineModelSubdivision_iff hs).mpr ⟨R, hR, rfl⟩)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ ?_)
      (fun C hC ↦ let ⟨R, hR, hEq⟩ := (mem_topCells_affineModelSubdivision_iff hs).mp hC
        ⟨R, hR, hEq.symm⟩)
      (fun R hR ↦ ?_)
    · have h1 := hull_coneSection_eq ℓ fun x hx hx0 ↦
        minNormDual_pos_of_mem_cone P x (cone_le_of_subset (hs.subset_of_mem hR₁) hx) hx0
      have h2 := hull_coneSection_eq ℓ fun x hx hx0 ↦
        minNormDual_pos_of_mem_cone P x (cone_le_of_subset (hs.subset_of_mem hR₂) hx) hx0
      have hcone : R₁.cone = R₂.cone := by rw [← h1, ← h2, heq]
      exact SetLike.coe_injective
        (by rw [R₁.coe_eq_sphere_inter_cone, R₂.coe_eq_sphere_inter_cone, hcone])
    · have hℓR : ∀ x ∈ R.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
        minNormDual_pos_of_mem_cone P x (cone_le_of_subset (hs.subset_of_mem hR) hx) hx0
      refine sum_facetsFinset_coneSection R ℓ hℓR polyClass (evalSphericalSet (j := j))
        fun G hG ↦ ?_
      have hGR : G.cone ≤ R.cone := by
        have hf := (SphericalPolytope.mem_facetsFinset_iff.mp hG).2.cone_isFaceOf
        rw [← R.cone_def, ← G.cone_def] at hf; exact hf.le
      exact evalSphericalSet_coneSection G ℓ fun x hx hx0 ↦ hℓR x (hGR hx) hx0
  have hRHS : ∑ F ∈ P.facetsFinset, polyClass F =
      ∑ Faff ∈ facetsFinset Qaff,
        ∑ D ∈ (subdivisionRestrict 𝒴 Faff).filter (fun D ↦ affineDim D = affineDim Faff),
          evalSphericalSet (j := j) D := by
    have hP_top := sum_facetsFinset_coneSection P ℓ (minNormDual_pos_of_mem_cone P) polyClass
      (fun Faff ↦ ∑ D ∈ (subdivisionRestrict 𝒴 Faff).filter (fun D ↦ affineDim D = affineDim Faff),
        evalSphericalSet (j := j) D) fun F hF ↦ ?_
    · rwa [← affinePolytope_eq_coneSection P.cone] at hP_top
    obtain ⟨s_F, hs_F, hsum_F⟩ := isSphericalSubdivision_restrict_facet hs hF
    exact hsum_F.trans (polyClass_subdivision hs_F).symm
  exact hRHS.trans (hcancel.symm.trans hLHS.symm)

end Boundary

section BoundaryDef

/-- The polyhedral boundary operator `∂_{j+1}^{\mathrm{poly}} : C_{j+1}^{\mathrm{poly}} →
C_j^{\mathrm{poly}}`, mapping `[P]` to `∑ F ∈ P.facetsFinset, [F]`. -/
noncomputable def polyBoundary (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    SphericalPolyChain E (j + 1) →ₗ[ZMod 2] SphericalPolyChain E j :=
  polyQuotMapLift (fun P : SphericalPolytope E (j + 1) ↦ ∑ F ∈ P.facetsFinset, polyClass F)
    (fun _ _ hs ↦ sum_subdivision_facets_polyClass hs)

/-- Definitional unfolding of `Convex.polyBoundary`. -/
theorem polyBoundary_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    polyBoundary E j =
      polyQuotMapLift (fun P : SphericalPolytope E (j + 1) ↦ ∑ F ∈ P.facetsFinset, polyClass F)
        (fun _ _ hs ↦ sum_subdivision_facets_polyClass hs) := rfl

@[simp] theorem polyBoundary_polyClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) (P : SphericalPolytope E (j + 1)) :
    polyBoundary E j (polyClass P) = ∑ F ∈ P.facetsFinset, polyClass F := by
  rw [polyBoundary_def, polyQuotMapLift_polyClass]

/-- Consecutive polyhedral boundaries compose to zero:
`(polyBoundary E j).comp (polyBoundary E (j + 1)) = 0`. -/
theorem polyBoundary_comp_polyBoundary (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ) :
    (polyBoundary E j).comp (polyBoundary E (j + 1)) = 0 := by
  refine polyQuotMap_lhom_ext fun P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, polyBoundary_polyClass, map_sum]
  let ℓ := minNormDual P.cone
  have hQ_poly := isPolytope_affinePolytope_of_spherical P
  have hQ_dim : 2 ≤ affineDim (affinePolytope P.cone) := by
    rw [affineDim_affinePolytope_eq P]; omega
  have hdiam := sum_facet_facets_eq_zero_of_add_self_eq_zero
    (fun m : SphericalPolyChain E j ↦ zmod2_add_self' m) hQ_poly hQ_dim (evalSphericalSet (j := j))
  have hrewrite : ∑ F ∈ P.facetsFinset, polyBoundary E j (polyClass F) =
      ∑ Faff ∈ facetsFinset (affinePolytope P.cone),
        ∑ Gaff ∈ facetsFinset Faff, evalSphericalSet (j := j) Gaff := by
    rw [affinePolytope_eq_coneSection P.cone]
    refine sum_facetsFinset_coneSection P ℓ (minNormDual_pos_of_mem_cone P)
      (fun F ↦ polyBoundary E j (polyClass F))
      (fun Faff ↦ ∑ Gaff ∈ facetsFinset Faff, evalSphericalSet (j := j) Gaff) fun F hF ↦ ?_
    have hFP_cone : F.cone ≤ P.cone := by
      have hf := (SphericalPolytope.mem_facetsFinset_iff.mp hF).2.cone_isFaceOf
      rw [← P.cone_def, ← F.cone_def] at hf; exact hf.le
    have hℓF : ∀ x ∈ F.cone, x ≠ 0 → 0 < ℓ x := fun x hx hx0 ↦
      minNormDual_pos_of_mem_cone P x (hFP_cone hx) hx0
    rw [polyBoundary_polyClass]
    refine (sum_facetsFinset_coneSection F ℓ hℓF polyClass (evalSphericalSet (j := j))
      fun G hG ↦ ?_).symm
    have hGF_cone : G.cone ≤ F.cone := by
      have hf := (SphericalPolytope.mem_facetsFinset_iff.mp hG).2.cone_isFaceOf
      rw [← F.cone_def, ← G.cone_def] at hf; exact hf.le
    exact evalSphericalSet_coneSection G ℓ fun x hx hx0 ↦ hℓF x (hGF_cone hx) hx0
  exact hrewrite.trans hdiam

@[simp] theorem polyBoundary_polyBoundary_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {j : ℕ} (x : SphericalPolyChain E (j + 2)) :
    polyBoundary E j (polyBoundary E (j + 1) x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun (polyBoundary_comp_polyBoundary E j) x

end BoundaryDef

/-! ### 4. Polyhedral augmentation -/

section Augmentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sphericalPolytope_zero_subsingleton (P : SphericalPolytope E 0) :
    (P : Set E).Subsingleton := by
  obtain ⟨p, hp⟩ := P.nonempty
  have hp0 : p ≠ 0 := P.ne_zero_of_mem hp
  have hp1 : ‖p‖ = 1 := P.norm_eq_one_of_mem hp
  have _ : Module.Finite ℝ (Submodule.span ℝ (P.cone : Set E)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (submodule_fg_span_of_cone_fg' P.cone_fg)
  have hspan_eq : Submodule.span ℝ ({p} : Set E) = Submodule.span ℝ (P.cone : Set E) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr
        (singleton_subset_iff.mpr (Submodule.subset_span (P.mem_cone_of_mem hp)))) ?_
    rw [finrank_span_singleton hp0, P.finrank_span_cone]
  have hpt : ∀ x ∈ P, x = p := fun x hx ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan_eq ▸ Submodule.subset_span (P.mem_cone_of_mem hx))
    have hnorm : |c| = 1 := by
      have h1 : ‖c • p‖ = 1 := hc ▸ P.norm_eq_one_of_mem hx
      rwa [norm_smul, Real.norm_eq_abs, hp1, mul_one] at h1
    rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl
    · simpa using hc.symm
    · exfalso
      have hneg_mem : -p ∈ P.cone := by simpa [← hc] using P.mem_cone_of_mem hx
      exact P.cone_salient p (P.mem_cone_of_mem hp) hp0 hneg_mem
  intro x hx y hy; exact (hpt x hx).trans (hpt y hy).symm

/-- Every face-to-face spherical subdivision of a spherical `0`-polytope is trivial, so
`subdivisionSubmodule E 0 = ⊥`. -/
theorem subdivisionSubmodule_zero_eq_bot : subdivisionSubmodule E 0 = ⊥ := by
  rw [subdivisionSubmodule_def, eq_bot_iff, Submodule.span_le]
  rintro z ⟨P, s, hs, rfl⟩
  have hPsub := sphericalPolytope_zero_subsingleton P
  have hQeq : ∀ Q ∈ s, Q = P := fun Q hQ ↦ by
    obtain ⟨q, hq⟩ := Q.nonempty; obtain ⟨p, hp⟩ := P.nonempty
    have hqp : q = p := hPsub (hs.subset_of_mem hQ hq) hp
    exact SphericalPolytope.ext fun x ↦
      ⟨fun hx ↦ hs.subset_of_mem hQ hx, fun hx ↦ by rw [hPsub hx hp, ← hqp]; exact hq⟩
  obtain ⟨p, hp⟩ := P.nonempty
  obtain ⟨Q₀, hQ₀, -⟩ := mem_iUnion₂.mp (hs.1 ▸ hp)
  have hs_eq : s = {P} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hQeq Q₀ hQ₀ ▸ hQ₀, fun Q hQ ↦ hQeq Q hQ⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, subdivisionGen_def, hs_eq, Finset.sum_singleton,
    zmod2_add_self']

/-- Constant `1` on spherical `0`-polytopes is invariant under `IsSphericalSubdivision`. -/
theorem polyAug_subdivision_invariant {P : SphericalPolytope E 0}
    {s : Finset (SphericalPolytope E 0)} (hs : IsSphericalSubdivision P s) :
    (1 : ZMod 2) = ∑ _Q ∈ s, (1 : ZMod 2) := by
  have hmem := subdivisionGen_mem_subdivisionSubmodule hs
  rw [subdivisionSubmodule_zero_eq_bot, Submodule.mem_bot (R := ZMod 2)] at hmem
  have hsum : (Finsupp.linearCombination (ZMod 2)
      (fun _ : SphericalPolytope E 0 ↦ (1 : ZMod 2))) (subdivisionGen P s) = 0 := by
    rw [hmem, map_zero]
  rw [subdivisionGen_def, map_add, map_sum, Finsupp.linearCombination_single, one_smul] at hsum
  have hsum' : ∑ Q ∈ s, (Finsupp.linearCombination (ZMod 2)
      (fun _ : SphericalPolytope E 0 ↦ (1 : ZMod 2))) (Finsupp.single Q 1) =
      ∑ _Q ∈ s, (1 : ZMod 2) := Finset.sum_congr rfl fun Q _ ↦ by
    rw [Finsupp.linearCombination_single, one_smul]
  rw [hsum'] at hsum; exact zmod2_add_eq_zero_iff'.mp hsum

end Augmentation

section AugmentationDef

/-- The augmentation map `ϵ_{\mathrm{poly}} : C_0^{\mathrm{poly}}(S(E); \mathbb{F}_2) → ZMod 2`,
sending every `0`-polytope class `[P]` to `1`. -/
noncomputable def polyAug (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SphericalPolyChain E 0 →ₗ[ZMod 2] ZMod 2 :=
  polyQuotMapLift (fun _ : SphericalPolytope E 0 ↦ (1 : ZMod 2))
    (fun _ _ hs ↦ polyAug_subdivision_invariant hs)

/-- Definitional unfolding of `Convex.polyAug`. -/
theorem polyAug_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    polyAug E =
      polyQuotMapLift (fun _ : SphericalPolytope E 0 ↦ (1 : ZMod 2))
        (fun _ _ hs ↦ polyAug_subdivision_invariant hs) := rfl

@[simp] theorem polyAug_polyClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : SphericalPolytope E 0) :
    polyAug E (polyClass P) = 1 := by
  rw [polyAug_def, polyQuotMapLift_polyClass]

/-- Every spherical `1`-polytope has precisely two spherical facets (`0`-polytope endpoints),
proved via `Convex.ncard_faces_between_eq_two`. -/
theorem card_facetsFinset_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : SphericalPolytope E 1) : P.facetsFinset.card = 2 := by
  have hQ_poly := isPolytope_affinePolytope_of_spherical P
  have hQ_dim : affineDim (affinePolytope P.cone) = 1 := affineDim_affinePolytope_eq P
  have hbetween := ncard_faces_between_eq_two hQ_poly (isFace_empty _) (isFace_self _)
    (Set.empty_subset _) (Or.inr ⟨rfl, hQ_dim⟩)
  have hset_eq : {F : Set E | IsFace (affinePolytope P.cone) F ∧
      (∅ : Set E) ⊂ F ∧ F ⊂ affinePolytope P.cone} =
      {F : Set E | IsFacet (affinePolytope P.cone) F} := by
    ext F
    simp only [Set.mem_ofPred_eq, isFacet_iff, ssubset_iff_subset_ne, Set.empty_subset, true_and]
    constructor
    · rintro ⟨hFQ, hne_empty, _, hFQ_ne⟩
      have hFne : F.Nonempty := Set.ne_empty_iff_nonempty.mp (Ne.symm hne_empty)
      have hFlt := affineDim_lt_of_isFace_ne hQ_poly.convex hFQ hFne hFQ_ne
      exact ⟨hFQ, hFne, hFQ_ne, by omega⟩
    · rintro ⟨hFQ, hFne, hFQ_ne, _⟩
      exact ⟨hFQ, hFne.ne_empty.symm, hFQ.subset, hFQ_ne⟩
  rw [hset_eq, ← card_facetsFinset hQ_poly] at hbetween
  have hcard_eq : P.facetsFinset.card = (facetsFinset (affinePolytope P.cone)).card := by
    have hsum := sum_facetsFinset_coneSection P (minNormDual P.cone) (minNormDual_pos_of_mem_cone P)
      (fun _ : SphericalPolytope E 0 ↦ (1 : ℕ)) (fun _ : Set E ↦ (1 : ℕ)) fun _ _ ↦ rfl
    simpa [← affinePolytope_eq_coneSection P.cone] using hsum
  exact hcard_eq.trans hbetween

/-- The augmentation vanishes on the image of `polyBoundary E 0`. -/
theorem polyAug_comp_polyBoundary (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (polyAug E).comp (polyBoundary E 0) = 0 := by
  refine polyQuotMap_lhom_ext fun P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, polyBoundary_polyClass, map_sum]
  calc
    ∑ F ∈ P.facetsFinset, polyAug E (polyClass F)
      = ∑ _F ∈ P.facetsFinset, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun F _ ↦ polyAug_polyClass F
    _ = (P.facetsFinset.card : ZMod 2) := by simp
    _ = (2 : ZMod 2) := by rw [card_facetsFinset_one P]; norm_num
    _ = 0 := by decide

@[simp] theorem polyAug_polyBoundary_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : SphericalPolyChain E 1) :
    polyAug E (polyBoundary E 0 x) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun (polyAug_comp_polyBoundary E) x

end AugmentationDef

/-! ### 5. Antipodal involution, bundled complex, and norm exactness -/

section AntipodalAndComplex

/-- Subdivision invariance of `P ↦ polyClass P.neg`. -/
theorem polyAntipodalMap_subdivision_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} {P : SphericalPolytope E j}
    {s : Finset (SphericalPolytope E j)} (hs : IsSphericalSubdivision P s) :
    polyClass P.neg = ∑ Q ∈ s, polyClass Q.neg := by
  have h := polyClass_subdivision hs.neg; simpa using h

/-- The antipodal chain involution `(A)_# : C_j^{\mathrm{poly}} → C_j^{\mathrm{poly}}` induced by
`P ↦ P.neg`. -/
noncomputable def polyAntipodalMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) : SphericalPolyChain E j →ₗ[ZMod 2] SphericalPolyChain E j :=
  polyQuotMapLift (fun P : SphericalPolytope E j ↦ polyClass P.neg)
    (fun _ _ hs ↦ polyAntipodalMap_subdivision_invariant hs)

/-- Definitional unfolding of `Convex.polyAntipodalMap`. -/
theorem polyAntipodalMap_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) :
    polyAntipodalMap E j =
      polyQuotMapLift (fun P : SphericalPolytope E j ↦ polyClass P.neg)
        (fun _ _ hs ↦ polyAntipodalMap_subdivision_invariant hs) := rfl

@[simp] theorem polyAntipodalMap_polyClass {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} (P : SphericalPolytope E j) :
    polyAntipodalMap E j (polyClass P) = polyClass P.neg := by
  rw [polyAntipodalMap_def, polyQuotMapLift_polyClass]

@[simp] theorem polyAntipodalMap_comp_polyAntipodalMap (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (j : ℕ) :
    (polyAntipodalMap E j).comp (polyAntipodalMap E j) = LinearMap.id := by
  refine polyQuotMap_lhom_ext fun P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, polyAntipodalMap_polyClass,
    polyAntipodalMap_polyClass, SphericalPolytope.neg_neg]

@[simp] theorem polyAntipodalMap_polyAntipodalMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} (x : SphericalPolyChain E j) :
    polyAntipodalMap E j (polyAntipodalMap E j x) = x := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
    DFunLike.congr_fun (polyAntipodalMap_comp_polyAntipodalMap E j) x

/-- The polyhedral boundary commutes with the antipodal involution. -/
theorem polyBoundary_comp_polyAntipodalMap (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ) :
    (polyBoundary E j).comp (polyAntipodalMap E (j + 1)) =
      (polyAntipodalMap E j).comp (polyBoundary E j) := by
  refine polyQuotMap_lhom_ext fun P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, polyAntipodalMap_polyClass,
    polyBoundary_polyClass, polyBoundary_polyClass, map_sum, SphericalPolytope.facetsFinset_neg,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun F _ ↦ by simp [polyAntipodalMap_polyClass]

/-- The polyhedral augmentation is invariant under the antipodal involution. -/
@[simp] theorem polyAug_comp_polyAntipodalMap (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    (polyAug E).comp (polyAntipodalMap E 0) = polyAug E := by
  refine polyQuotMap_lhom_ext fun P ↦ ?_
  rw [LinearMap.comp_apply, polyAntipodalMap_polyClass, polyAug_polyClass, polyAug_polyClass]

@[simp] theorem polyAug_polyAntipodalMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : SphericalPolyChain E 0) :
    polyAug E (polyAntipodalMap E 0 x) = polyAug E x := by
  simpa only [LinearMap.comp_apply] using DFunLike.congr_fun (polyAug_comp_polyAntipodalMap E) x

/-- The bundled subdivision-invariant `ZMod 2`-augmented chain complex on `S(E)` with antipodal
involution, as an `AlgebraicTopology.ZModTwoAugComplex`. -/
noncomputable def sphericalPolyComplex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    AlgebraicTopology.ZModTwoAugComplex (SphericalPolyChain E) where
  d := polyBoundary E
  aug := polyAug E
  inv := polyAntipodalMap E
  d_comp_d := polyBoundary_comp_polyBoundary E
  aug_comp_d := polyAug_comp_polyBoundary E
  d_comp_inv := polyBoundary_comp_polyAntipodalMap E
  inv_comp_inv := polyAntipodalMap_comp_polyAntipodalMap E
  aug_comp_inv := polyAug_comp_polyAntipodalMap E

/-- Definitional differential of `Convex.sphericalPolyComplex`. -/
@[simp] theorem sphericalPolyComplex_d {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    (sphericalPolyComplex E).d j = polyBoundary E j := rfl

/-- Definitional augmentation of `Convex.sphericalPolyComplex`. -/
@[simp] theorem sphericalPolyComplex_aug {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (sphericalPolyComplex E).aug = polyAug E := rfl

/-- Definitional involution of `Convex.sphericalPolyComplex`. -/
@[simp] theorem sphericalPolyComplex_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ) :
    (sphericalPolyComplex E).inv j = polyAntipodalMap E j := rfl

/-- **Exactness of the antipodal norm operator**: in every degree `j : ℕ`,
`ker (ν_j) = range (ν_j)` on `sphericalPolyComplex E`, where `ν_j = id + (A)_#`. -/
theorem ker_normOp_sphericalPolyComplex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ) :
    LinearMap.ker ((sphericalPolyComplex E).normOp j) =
      LinearMap.range ((sphericalPolyComplex E).normOp j) := by
  classical
  rw [AlgebraicTopology.ZModTwoAugComplex.ker_normOp_eq_range_iff]
  intro Z hZ
  rw [AlgebraicTopology.ZModTwoAugComplex.normOp_apply, sphericalPolyComplex_inv] at hZ
  have hZ_inv : polyAntipodalMap E j Z = Z := (zmod2_add_eq_zero_iff'.mp hZ).symm
  obtain ⟨z, rfl⟩ := polyQuotMap_surjective E j Z
  let negEmb : SphericalPolytope E j ↪ SphericalPolytope E j :=
    ⟨SphericalPolytope.neg, SphericalPolytope.neg_injective⟩
  let zNeg : FreeSphericalChain E j := z.mapDomain negEmb
  have hzNeg_quot : polyQuotMap E j zNeg = polyAntipodalMap E j (polyQuotMap E j z) := by
    have hz_eq : z = ∑ P ∈ z.support, Finsupp.single P (z P) := by
      conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    dsimp only [zNeg]
    conv_lhs => rw [hz_eq, Finsupp.mapDomain_finsetSum, map_sum]
    conv_rhs => rw [hz_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finsupp.mapDomain_single, polyQuotMap_single, polyQuotMap_single, map_smul,
      polyAntipodalMap_polyClass]; rfl
  obtain ⟨K, hK, hsub, hKneg⟩ := exists_commonSphericalRefinement_of_chains z zNeg
  have hcoeff_eq : ∀ Q ∈ topCellsOfComplex K j, refinementCoeff z Q = refinementCoeff zNeg Q :=
    (polyQuotMap_eq_iff_refinementCoeff_eq hK hsub).mp (hzNeg_quot.trans hZ_inv).symm
  have hcoeff_neg (Q : SphericalPolytope E j) :
      refinementCoeff zNeg Q = refinementCoeff z Q.neg := by
    rw [refinementCoeff_def, refinementCoeff_def,
      Finsupp.support_mapDomain_embedding negEmb z, Finset.sum_map]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hzP : zNeg P.neg = z P :=
      Finsupp.mapDomain_apply_of_injective SphericalPolytope.neg_injective z P
    have hsub_iff : (Q : Set E) ⊆ (P.neg : Set E) ↔ (Q.neg : Set E) ⊆ (P : Set E) := by
      rw [SphericalPolytope.coe_neg, SphericalPolytope.coe_neg]
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · have hmx : -x ∈ -(P : Set E) := h (Set.mem_neg.mp hx)
        simpa using hmx
      · have hmx : -x ∈ -(Q : Set E) := Set.mem_neg.mpr (by simpa using hx)
        exact Set.mem_neg.mpr (h hmx)
    change (if (Q : Set E) ⊆ (P.neg : Set E) then zNeg P.neg else 0) =
      if (Q.neg : Set E) ⊆ (P : Set E) then z P else 0
    rw [hzP]
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h2 (hsub_iff.mp h1))
    · exact False.elim (h1 (hsub_iff.mpr h3))
    · rfl
  let T : Finset (SphericalPolytope E j) := topCellsOfComplex K j
  let pair : SphericalPolytope E j → Finset (SphericalPolytope E j) := fun Q ↦ {Q, Q.neg}
  have hpair_neg (Q : SphericalPolytope E j) : pair Q.neg = pair Q := by
    simp [pair, Finset.pair_comm, SphericalPolytope.neg_neg]
  have hpair_eq_of_mem {p : Finset (SphericalPolytope E j)} (hp : p ∈ T.image pair)
      {x : SphericalPolytope E j} (hx : x ∈ p) : pair x = p := by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · rfl
    · rw [Finset.mem_singleton.mp hx2, hpair_neg]
  let orbits : Finset (Finset (SphericalPolytope E j)) := T.image pair
  have horbit_ne : ∀ p ∈ orbits, p.Nonempty := fun p hp ↦ by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨Q, Finset.mem_insert_self _ _⟩
  have hmem_T : ∀ {p : Finset (SphericalPolytope E j)}, p ∈ orbits → ∀ Q ∈ p, Q ∈ T := by
    intro p hp Q hQp; obtain ⟨R, hRT, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hQp with rfl | hR2
    · exact hRT
    · rw [Finset.mem_singleton.mp hR2]
      exact mem_topCellsOfComplex_iff.mpr (hKneg (mem_topCellsOfComplex_iff.mp hRT))
  let rep : {p : Finset (SphericalPolytope E j) // p ∈ orbits} → SphericalPolytope E j :=
    fun p ↦ (horbit_ne p.val p.property).choose
  have hrep_mem (p : {p : Finset (SphericalPolytope E j) // p ∈ orbits}) : rep p ∈ p.val :=
    (horbit_ne p.val p.property).choose_spec
  refine ⟨∑ p ∈ orbits.attach, refinementCoeff z (rep p) • polyClass (rep p), ?_⟩
  rw [AlgebraicTopology.ZModTwoAugComplex.normOp_apply, sphericalPolyComplex_inv, map_sum,
    ← Finset.sum_add_distrib]
  have hpair_sum :
      (∑ p ∈ orbits.attach,
        (refinementCoeff z (rep p) • polyClass (rep p) +
          polyAntipodalMap E j (refinementCoeff z (rep p) • polyClass (rep p)))) =
      ∑ p ∈ orbits.attach, ∑ Q ∈ p.val, refinementCoeff z Q • polyClass Q := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, polyAntipodalMap_polyClass, ← hpair_eq_of_mem p.property (hrep_mem p),
      Finset.sum_pair (SphericalPolytope.neg_ne_self (rep p)).symm,
      (hcoeff_eq (rep p) (hmem_T p.property _ (hrep_mem p))).trans (hcoeff_neg (rep p))]
  have hdisj : (orbits : Set (Finset (SphericalPolytope E j))).PairwiseDisjoint id := by
    intro p₁ hp₁ p₂ hp₂ hne; dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne ((hpair_eq_of_mem hp₁ hx₁).symm.trans (hpair_eq_of_mem hp₂ hx₂))
  have hbiUnion : orbits.biUnion id = T := by
    ext Q; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image]
    refine ⟨?_, fun hQT ↦ ⟨pair Q, ⟨Q, hQT, rfl⟩, Finset.mem_insert_self _ _⟩⟩
    rintro ⟨p, ⟨R, hRT, hEq⟩, hQp⟩; subst hEq
    exact hmem_T (Finset.mem_image_of_mem _ hRT) Q hQp
  rw [hpair_sum, Finset.sum_attach orbits (fun p ↦ ∑ Q ∈ p, refinementCoeff z Q • polyClass Q),
    show (∑ p ∈ orbits, ∑ Q ∈ p, refinementCoeff z Q • polyClass Q) =
      ∑ p ∈ orbits, ∑ Q ∈ id p, refinementCoeff z Q • polyClass Q from rfl,
    ← Finset.sum_biUnion hdisj, hbiUnion]
  exact (polyQuotMap_eq_sum_topCellsOfComplex hK fun P hP ↦ hsub P (Or.inl hP)).symm

end AntipodalAndComplex

/-! ### 6. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The positive-orthant spherical `1`-polytope in `EuclideanSpace ℝ (Fin 2)` represents a nonzero
polyhedral `1`-chain class. -/
theorem polyClass_orthantSphericalPolytopeFinTwo_ne_zero :
    polyClass orthantSphericalPolytopeFinTwo ≠ 0 :=
  polyClass_ne_zero orthantSphericalPolytopeFinTwo

/-- The polyhedral boundary of any spherical `1`-polytope is nonzero in `SphericalPolyChain E 0`.
-/
theorem polyBoundary_zero_polyClass_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P : SphericalPolytope E 1) :
    polyBoundary E 0 (polyClass P) ≠ 0 := by
  classical
  rw [polyBoundary_polyClass]
  obtain ⟨F₁, F₂, hne, hset⟩ := Finset.card_eq_two.mp (card_facetsFinset_one P)
  rw [hset, Finset.sum_pair hne, polyClass_def, polyClass_def, ← map_add]
  intro h0
  have hmem := (polyQuotMap_eq_zero_iff (j := 0)).mp h0
  rw [subdivisionSubmodule_zero_eq_bot, Submodule.mem_bot] at hmem
  have heval := congrArg (fun z : FreeSphericalChain E 0 ↦ z F₁) hmem
  rw [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    zero_apply, add_zero] at heval
  exact one_ne_zero heval

/-- The polyhedral boundary of `orthantSphericalPolytopeFinTwo` is nonzero in degree `0`. -/
theorem polyBoundary_polyClass_orthantSphericalPolytopeFinTwo_ne_zero :
    polyBoundary (EuclideanSpace ℝ (Fin 2)) 0 (polyClass orthantSphericalPolytopeFinTwo) ≠ 0 :=
  polyBoundary_zero_polyClass_ne_zero orthantSphericalPolytopeFinTwo

/-- The augmentation of the boundary of `orthantSphericalPolytopeFinTwo` vanishes. -/
theorem polyAug_polyBoundary_orthantSphericalPolytopeFinTwo :
    polyAug (EuclideanSpace ℝ (Fin 2))
      (polyBoundary (EuclideanSpace ℝ (Fin 2)) 0 (polyClass orthantSphericalPolytopeFinTwo)) = 0 :=
  polyAug_polyBoundary_apply (polyClass orthantSphericalPolytopeFinTwo)

/-- On `EuclideanSpace ℝ (Fin 2)`, `SphericalPolyChain` is trivial in all degrees `2 ≤ j`. -/
theorem subsingleton_sphericalPolyChain_finTwo_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    Subsingleton (SphericalPolyChain (EuclideanSpace ℝ (Fin 2)) j) :=
  subsingleton_sphericalPolyChain_of_finrank_le
    (by simpa [finrank_euclideanSpace_fin] using hj)

end Witnesses

end Convex
